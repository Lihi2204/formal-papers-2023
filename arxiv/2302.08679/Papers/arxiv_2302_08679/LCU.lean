module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, James K. Freericks, "Efficient
   application of the factorized form of the unitary coupled-cluster ansatz for the variational
   quantum eigensolver algorithm by using linear combination of unitaries", arXiv:2302.08679,
   https://arxiv.org/abs/2302.08679, DOI: https://doi.org/10.3390/sym15071429. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.QuantumInformation.LinearCombinationUnitaries

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Combination of Unitaries and Oblivious Amplitude Amplification (Section 2.3)

This module formalizes Section 2.3 of Luogen Xu and James K. Freericks,
*Efficient application of the factorized form of the unitary coupled-cluster ansatz for the
variational quantum eigensolver algorithm by using linear combination of unitaries*
(`arXiv:2302.08679`, `main.tex`, lines 181–202).

## Main definitions

* `Papers.arxiv_2302_08679.ketBra`: the rank-1 computational-basis projector `|a₀⟩⟨a₀|`.
* `Papers.arxiv_2302_08679.ancillaProj`: the ancilla projection `Π = |a₀⟩⟨a₀| ⊗ 1`.
* `Papers.arxiv_2302_08679.lcuReflect`: the oblivious reflection `R = 1 - 2(|a₀⟩⟨a₀| ⊗ 1)`
  (`main.tex:199`).
* `Papers.arxiv_2302_08679.lcuSelectMatrix`: the block-diagonal `Select(U)` operator
  mapping `|a⟩ ⊗ |ψ⟩ ↦ |a⟩ ⊗ U_a |ψ⟩` via `PaperLib.QuantumInformation.lcuSelect`
  (Eq. (23), `main.tex:189`).
* `Papers.arxiv_2302_08679.lcuWalk`: the asymmetric LCU walk `(B_L† ⊗ 1) Select(U) (B_R ⊗ 1)`
  built on `PaperLib.QuantumInformation.lcuSelect`, specializing when `B_L = B_R = B` to
  `W = (B† ⊗ 1) Select(U) (B ⊗ 1)` (Eqs. (23), (25), `main.tex:189, 198`).
* `Papers.arxiv_2302_08679.paddingRotation`: the single-qubit rotation padding any
  subnormalization `0 < s ≤ 2` to exact `s' = 2` for one-step oblivious amplitude amplification.

## Main results

* `Papers.arxiv_2302_08679.lcuSelectMatrix_mem_unitaryGroup`: `Select(U)` is unitary whenever
  each `U_a` is unitary.
* `Papers.arxiv_2302_08679.lcuSelectMatrix_mulVec_ket`: exact action
  `Select(U)(|a⟩ ⊗ |ψ⟩) = |a⟩ ⊗ U_a |ψ⟩` (Eq. (23), `main.tex:189`).
* `Papers.arxiv_2302_08679.lcuWalk_blockEncode`: exact LCU block-encoding identity for general
  `(B_L, B_R)` and real-coefficient symmetric `B`.
* `Papers.arxiv_2302_08679.oaa_oneStep_matrix_eq` and `oaa_oneStep_mulVec_eq`: exact general
  one-step oblivious amplitude amplification identity
  `-W R W† R W (|a₀⟩ ⊗ ψ) = (3/s - 4/s^3)(|a₀⟩ ⊗ U ψ) + (1 - 4/s^2) Φ_⊥` for any `s ≠ 0`.
* `Papers.arxiv_2302_08679.oaa_oneStep_exact_of_eq_two`: exact Eq. (24) (`main.tex:194`) when
  `s = 2`.
* `Papers.arxiv_2302_08679.oaa_oneStep_literal_s_le_two_false`: counterexample at `s = 1`
  showing that the unpadded operator `-W R W† R W` does not equal `+U` when `s < 2`
  (`main.tex:192–195`; see `Papers/arxiv_2302_08679/README.md` `## Formalization Notes`).
* `Papers.arxiv_2302_08679.oaa_padded_oneStep_exact`: sharp repair via 1-qubit padding showing
  exact one-step oblivious amplitude amplification for every `0 < s ≤ 2`.
-/

public section

namespace Papers.arxiv_2302_08679

open Matrix
open scoped Kronecker

section Defs

variable {α β : Type*}

/-- The computational-basis rank-1 projector `|a₀⟩⟨a₀|` on `α`. -/
def ketBra [DecidableEq α] (a₀ : α) : Matrix α α ℂ :=
  Matrix.of fun a b ↦ if a = a₀ ∧ b = a₀ then 1 else 0

/-- The ancilla subspace projector `Π = |a₀⟩⟨a₀| ⊗ 1` on `α × β`. -/
def ancillaProj [DecidableEq α] [DecidableEq β] (a₀ : α) : Matrix (α × β) (α × β) ℂ :=
  ketBra a₀ ⊗ₖ (1 : Matrix β β ℂ)

/-- The oblivious amplitude amplification reflection `R = 1 - 2(|a₀⟩⟨a₀| ⊗ 1)` (`main.tex:199`). -/
def lcuReflect [DecidableEq α] [DecidableEq β] (a₀ : α) : Matrix (α × β) (α × β) ℂ :=
  (1 : Matrix (α × β) (α × β) ℂ) - (2 : ℂ) • ancillaProj (β := β) a₀

/-- The `Select(U)` operator on `α × β` acting as `|a⟩ ⊗ |ψ⟩ ↦ |a⟩ ⊗ U_a |ψ⟩`
(Eq. (23), `main.tex:189`), reusing `PaperLib.QuantumInformation.lcuSelect`. -/
abbrev lcuSelectMatrix [DecidableEq α] (U : α → Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  PaperLib.QuantumInformation.lcuSelect U

/-- The LCU walk operator `W = (B_L† ⊗ 1) Select(U) (B_R ⊗ 1)` on `α × β`, generalizing
Eq. (25) (`main.tex:198`) to allow separate left/right state-preparation unitaries for complex
LCU coefficients. -/
def lcuWalk [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B_L B_R : Matrix α α ℂ) (U : α → Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  (B_Lᴴ ⊗ₖ (1 : Matrix β β ℂ)) * lcuSelectMatrix U * (B_R ⊗ₖ (1 : Matrix β β ℂ))

/-- Product decomposition of `lcuWalk`. -/
theorem lcuWalk_eq_prod [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B_L B_R : Matrix α α ℂ) (U : α → Matrix β β ℂ) :
    lcuWalk B_L B_R U =
      (B_Lᴴ ⊗ₖ (1 : Matrix β β ℂ)) * lcuSelectMatrix U * (B_R ⊗ₖ (1 : Matrix β β ℂ)) := by rfl

/-- The tensor product vector `u ⊗ v` on `α × β`. -/
def kronVec (u : α → ℂ) (v : β → ℂ) : α × β → ℂ :=
  fun p ↦ u p.1 * v p.2

/-- Entry formula for `ketBra`. -/
theorem ketBra_apply [DecidableEq α] (a₀ a b : α) :
    ketBra a₀ a b = if a = a₀ ∧ b = a₀ then 1 else 0 := by rfl

@[simp]
theorem ketBra_conjTranspose [DecidableEq α] (a₀ : α) : (ketBra a₀)ᴴ = ketBra a₀ := by
  ext a b
  by_cases ha : a = a₀ <;> by_cases hb : b = a₀ <;>
    simp [ketBra, conjTranspose_apply, ha, hb]

@[simp]
theorem ketBra_mul_self [Fintype α] [DecidableEq α] (a₀ : α) :
    ketBra a₀ * ketBra a₀ = ketBra a₀ := by
  ext a b
  simp only [Matrix.mul_apply, ketBra_apply]
  rw [Finset.sum_eq_single a₀]
  · by_cases ha : a = a₀ <;> by_cases hb : b = a₀ <;> simp [ha, hb]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ a₀) h

@[simp]
theorem ancillaProj_conjTranspose [DecidableEq α] [DecidableEq β] (a₀ : α) :
    (ancillaProj (β := β) a₀)ᴴ = ancillaProj (β := β) a₀ := by
  simp [ancillaProj, conjTranspose_kronecker]

@[simp]
theorem ancillaProj_mul_self [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (a₀ : α) :
    ancillaProj (β := β) a₀ * ancillaProj (β := β) a₀ = ancillaProj (β := β) a₀ := by
  simp [ancillaProj, ← mul_kronecker_mul]

/-- The reflection `R = 1 - 2Π` is Hermitian. -/
theorem lcuReflect_isHermitian [DecidableEq α] [DecidableEq β] (a₀ : α) :
    (lcuReflect (β := β) a₀).IsHermitian := by
  rw [Matrix.IsHermitian, lcuReflect, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
    ancillaProj_conjTranspose]
  simp

/-- The reflection `R = 1 - 2Π` is involutive: `R * R = 1`. -/
theorem lcuReflect_mul_self [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (a₀ : α) :
    lcuReflect (β := β) a₀ * lcuReflect (β := β) a₀ = 1 := by
  have hP := ancillaProj_mul_self (β := β) a₀
  calc lcuReflect (β := β) a₀ * lcuReflect (β := β) a₀
      = 1 - (2 : ℂ) • ancillaProj (β := β) a₀ - (2 : ℂ) • ancillaProj (β := β) a₀ +
          (2 : ℂ) • (2 : ℂ) • (ancillaProj (β := β) a₀ * ancillaProj (β := β) a₀) := by
        simp only [lcuReflect, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        module
    _ = 1 := by rw [hP]; module

/-- The reflection `R = 1 - 2Π` is unitary. -/
theorem lcuReflect_mem_unitaryGroup [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (a₀ : α) : lcuReflect (β := β) a₀ ∈ Matrix.unitaryGroup (α × β) ℂ :=
  (lcuReflect_isHermitian a₀).mem_unitaryGroup_of_mul_self (lcuReflect_mul_self a₀)

/-- Entry formula for `lcuSelectMatrix`. -/
theorem lcuSelectMatrix_apply [DecidableEq α] (U : α → Matrix β β ℂ) (p q : α × β) :
    lcuSelectMatrix U p q = if p.1 = q.1 then U p.1 p.2 q.2 else 0 := by rfl

/-- `Select(U)` acts on computational basis states by `Select(U)(|a⟩ ⊗ ψ) = |a⟩ ⊗ U_a ψ`
(Eq. (23), `main.tex:189`). -/
theorem lcuSelectMatrix_mulVec_ket [Fintype α] [DecidableEq α] [Fintype β]
    (U : α → Matrix β β ℂ) (a : α) (ψ : β → ℂ) :
    lcuSelectMatrix U *ᵥ kronVec (Cslib.Quantum.ket a).ofLp ψ =
      kronVec (Cslib.Quantum.ket a).ofLp (U a *ᵥ ψ) := by
  ext ⟨a', y⟩
  simp only [mulVec, dotProduct, kronVec, Cslib.Quantum.ket_apply, lcuSelectMatrix_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · by_cases ha : a' = a
    · subst ha; simp
    · simp [ha]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- `Select(U)` acts on computational basis states by `Select(U)(|a⟩ ⊗ ψ) = |a⟩ ⊗ U_a ψ`
(alias for `lcuSelectMatrix_mulVec_ket`). -/
theorem lcuSelect_mulVec_ket [Fintype α] [DecidableEq α] [Fintype β]
    (U : α → Matrix β β ℂ) (a : α) (ψ : β → ℂ) :
    PaperLib.QuantumInformation.lcuSelect U *ᵥ kronVec (Cslib.Quantum.ket a).ofLp ψ =
      kronVec (Cslib.Quantum.ket a).ofLp (U a *ᵥ ψ) :=
  lcuSelectMatrix_mulVec_ket U a ψ

/-- Adjoint of `Select(U)` is `Select(a ↦ (U a)ᴴ)`. -/
theorem lcuSelectMatrix_conjTranspose [DecidableEq α] (U : α → Matrix β β ℂ) :
    (lcuSelectMatrix U)ᴴ = lcuSelectMatrix (fun a ↦ (U a)ᴴ) :=
  PaperLib.QuantumInformation.lcuSelect_conjTranspose U

/-- Multiplicativity of `Select`: `Select(U) * Select(V) = Select(a ↦ U a * V a)`. -/
theorem lcuSelectMatrix_mul [Fintype α] [DecidableEq α] [Fintype β]
    (U V : α → Matrix β β ℂ) :
    lcuSelectMatrix U * lcuSelectMatrix V = lcuSelectMatrix (fun a ↦ U a * V a) :=
  PaperLib.QuantumInformation.lcuSelect_mul U V

/-- `Select(U)` is unitary whenever each `U a` is unitary. -/
theorem lcuSelectMatrix_mem_unitaryGroup [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {U : α → Matrix β β ℂ} (hU : ∀ a, U a ∈ Matrix.unitaryGroup β ℂ) :
    lcuSelectMatrix U ∈ Matrix.unitaryGroup (α × β) ℂ :=
  PaperLib.QuantumInformation.lcuSelect_mem_unitaryGroup hU

/-- `lcuWalk B_L B_R U` is unitary whenever `B_L`, `B_R`, and all `U a` are unitary. -/
theorem lcuWalk_mem_unitaryGroup [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {B_L B_R : Matrix α α ℂ} {U : α → Matrix β β ℂ}
    (hL : B_L ∈ Matrix.unitaryGroup α ℂ) (hR : B_R ∈ Matrix.unitaryGroup α ℂ)
    (hU : ∀ a, U a ∈ Matrix.unitaryGroup β ℂ) :
    lcuWalk B_L B_R U ∈ Matrix.unitaryGroup (α × β) ℂ := by
  have hLstar : B_Lᴴ ∈ Matrix.unitaryGroup α ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hL
  have h1 : B_Lᴴ ⊗ₖ (1 : Matrix β β ℂ) ∈ Matrix.unitaryGroup (α × β) ℂ :=
    Matrix.kronecker_mem_unitary hLstar (one_mem _)
  have h2 : PaperLib.QuantumInformation.lcuSelect U ∈ Matrix.unitaryGroup (α × β) ℂ :=
    PaperLib.QuantumInformation.lcuSelect_mem_unitaryGroup hU
  have h3 : B_R ⊗ₖ (1 : Matrix β β ℂ) ∈ Matrix.unitaryGroup (α × β) ℂ :=
    Matrix.kronecker_mem_unitary hR (one_mem _)
  exact mul_mem (mul_mem h1 h2) h3

/-- **General LCU block-encoding theorem**: projecting `W = (B_L† ⊗ 1) Select(U) (B_R ⊗ 1)`
onto the `|a₀⟩` ancilla sector implements `∑ a, conj(B_L a a₀) * (B_R a a₀) • U a`. -/
theorem lcuWalk_blockEncode [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B_L B_R : Matrix α α ℂ) (U : α → Matrix β β ℂ) (a₀ : α) :
    ancillaProj (β := β) a₀ * lcuWalk B_L B_R U * ancillaProj (β := β) a₀ =
      ketBra a₀ ⊗ₖ (∑ a : α, (star (B_L a a₀) * B_R a a₀) • U a) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [ancillaProj, lcuWalk, Matrix.mul_apply, kroneckerMap_apply, ketBra_apply,
    Matrix.one_apply, conjTranspose_apply, PaperLib.QuantumInformation.lcuSelect_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases ha : a₁ = a₀ ∧ a₂ = a₀
  · obtain ⟨ha1, ha2⟩ := ha
    rw [ha1, ha2]
    simp only [and_self, ↓reduceIte, one_mul]
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single b₂]
      · simp only [and_self, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single a₀]
        · rw [Finset.sum_eq_single b₁]
          · simp only [and_self, ↓reduceIte, one_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single b₂]
            · simp only [↓reduceIte, mul_one]
              rw [Finset.sum_eq_single a]
              · rw [Finset.sum_eq_single b₁]
                · simp only [↓reduceIte, mul_one]; ring
                · intro y _ hy; simp [Ne.symm hy]
                · intro h; exact absurd (Finset.mem_univ b₁) h
              · intro c _ hc; simp [hc]
              · intro h; exact absurd (Finset.mem_univ a) h
            · intro y _ hy; simp [hy]
            · intro h; exact absurd (Finset.mem_univ b₂) h
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ b₁) h
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ b₂) h
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  · simp only [ha, ↓reduceIte, zero_mul]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases h₂ : a₂ = a₀
    · have h₁ : a₁ ≠ a₀ := fun h => ha ⟨h, h₂⟩
      have hleft : ∑ x₁ : α, ∑ x₂ : β,
          (if a₁ = a₀ ∧ x₁ = a₀ then (1 : ℂ) else 0) * (if b₁ = x₂ then 1 else 0) *
            (∑ x₃ : α, ∑ x₄ : β,
              (∑ x₅ : α, ∑ x₆ : β,
                star (B_L x₅ x₁) * (if x₂ = x₆ then 1 else 0) *
                  if x₅ = x₃ then U x₅ x₆ x₄ else 0) *
              (B_R x₃ c * if x₄ = y then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
        simp [h₁]
      rw [hleft, zero_mul]
    · simp [h₂]

/-- **Standard symmetric LCU block encoding** (Eq. (22),
`main.tex:184–190`): when `B |a₀⟩ = (1/√s) ∑_a √(c a) |a⟩` with `0 ≤ c a` and `0 < s`,
`Π W Π = |a₀⟩⟨a₀| ⊗ ((1/s) • ∑_a c a • U a)`. -/
theorem lcuWalk_symm_blockEncode [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {B : Matrix α α ℂ} {U : α → Matrix β β ℂ} {a₀ : α} {c : α → ℝ} {s : ℝ}
    (hc : ∀ a, 0 ≤ c a) (hs : 0 < s)
    (hB : ∀ a, B a a₀ = ((Real.sqrt (c a) / Real.sqrt s : ℝ) : ℂ)) :
    ancillaProj (β := β) a₀ * lcuWalk B B U * ancillaProj (β := β) a₀ =
      ketBra a₀ ⊗ₖ (((s⁻¹ : ℝ) : ℂ) • ∑ a : α, (c a : ℂ) • U a) := by
  rw [lcuWalk_blockEncode, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hB a, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, smul_smul,
    ← Complex.ofReal_mul]
  congr 1
  have hsq : (Real.sqrt (c a) / Real.sqrt s) * (Real.sqrt (c a) / Real.sqrt s) = s⁻¹ * c a := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (hc a), Real.mul_self_sqrt (le_of_lt hs),
      div_eq_inv_mul]
  exact congrArg Complex.ofReal hsq

end Defs

section ObliviousAmplitudeAmplification

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **General one-step oblivious amplitude amplification matrix identity** (generalizing Eq. (24),
`main.tex:194–200`): if `W` and `U` are unitary and `Π W Π = |a₀⟩⟨a₀| ⊗ (s⁻¹ • U)` with `s ≠ 0`,
then
`-W R W† R W Π = (3/s - 4/s³) • (|a₀⟩⟨a₀| ⊗ U) + (1 - 4/s²) • (1 - Π) W Π`. -/
theorem oaa_oneStep_matrix_eq {W : Matrix (α × β) (α × β) ℂ} {U : Matrix β β ℂ}
    {a₀ : α} {s : ℝ} (hW : W ∈ Matrix.unitaryGroup (α × β) ℂ)
    (hU : U ∈ Matrix.unitaryGroup β ℂ)
    (hblock : ancillaProj (β := β) a₀ * W * ancillaProj (β := β) a₀ =
      ((s⁻¹ : ℝ) : ℂ) • (ketBra a₀ ⊗ₖ U)) :
    -(W * lcuReflect (β := β) a₀ * Wᴴ * lcuReflect (β := β) a₀ * W * ancillaProj (β := β) a₀) =
      (((3 / s - 4 / s ^ 3 : ℝ) : ℂ)) • (ketBra a₀ ⊗ₖ U) +
        (((1 - 4 / s ^ 2 : ℝ) : ℂ)) •
          ((1 - ancillaProj (β := β) a₀) * W * ancillaProj (β := β) a₀) := by
  set P := ancillaProj (β := β) a₀ with hP_def
  set R := lcuReflect (β := β) a₀ with hR_def
  set T := ketBra a₀ ⊗ₖ U with hT_def
  set a : ℂ := ((s⁻¹ : ℝ) : ℂ)
  have hP2 : P * P = P := ancillaProj_mul_self a₀
  have hPh : Pᴴ = P := ancillaProj_conjTranspose a₀
  have hR_eq : R = 1 - (2 : ℂ) • P := by rw [hR_def, hP_def]; rfl
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hWhW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hPT : P * T = T := by simp [hP_def, hT_def, ancillaProj, ← mul_kronecker_mul]
  have hThT : Tᴴ * T = P := by
    simp [hP_def, hT_def, ancillaProj, conjTranspose_kronecker, ← mul_kronecker_mul, hUhU]
  have hPWhP : P * Wᴴ * P = a • Tᴴ := by
    have h := congrArg Matrix.conjTranspose hblock
    simp only [conjTranspose_mul, hPh, conjTranspose_smul, Complex.star_def, mul_assoc] at h
    simpa [a, hT_def, mul_assoc] using h
  have hPWhT : P * Wᴴ * T = a • P := by
    calc P * Wᴴ * T = P * Wᴴ * (P * T) := by rw [hPT]
      _ = (P * Wᴴ * P) * T := by simp [mul_assoc]
      _ = (a • Tᴴ) * T := by rw [hPWhP]
      _ = a • P := by rw [smul_mul_assoc, hThT]
  have hstep1 : R * W * P = W * P - (2 * a) • T := by
    calc R * W * P = (1 - (2 : ℂ) • P) * (W * P) := by rw [hR_eq, mul_assoc]
      _ = W * P - (2 : ℂ) • (P * W * P) := by
          simp [sub_mul, one_mul, mul_assoc]
      _ = W * P - (2 * a) • T := by rw [hblock, smul_smul]
  have hstep2 : Wᴴ * R * W * P = P - (2 * a) • (Wᴴ * T) := by
    calc Wᴴ * R * W * P = Wᴴ * (R * W * P) := by simp [mul_assoc]
      _ = Wᴴ * (W * P - (2 * a) • T) := by rw [hstep1]
      _ = (Wᴴ * W) * P - (2 * a) • (Wᴴ * T) := by simp [mul_sub, mul_assoc]
      _ = P - (2 * a) • (Wᴴ * T) := by rw [hWhW, one_mul]
  have hstep3 : R * Wᴴ * R * W * P = (4 * a ^ 2 - 1) • P - (2 * a) • (Wᴴ * T) := by
    calc R * Wᴴ * R * W * P
        = (1 - (2 : ℂ) • P) * (Wᴴ * R * W * P) := by rw [hR_eq]; simp [mul_assoc]
      _ = (1 - (2 : ℂ) • P) * (P - (2 * a) • (Wᴴ * T)) := by rw [hstep2]
      _ = (P - (2 : ℂ) • (P * P)) - (2 * a) • (Wᴴ * T) +
            ((2 : ℂ) * (2 * a)) • (P * Wᴴ * T) := by
          simp only [sub_mul, mul_sub, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
          module
      _ = (P - (2 : ℂ) • P) - (2 * a) • (Wᴴ * T) + ((2 : ℂ) * (2 * a) * a) • P := by
          rw [hP2, hPWhT, smul_smul]
      _ = (4 * a ^ 2 - 1) • P - (2 * a) • (Wᴴ * T) := by module
  have hstep4 : -(W * R * Wᴴ * R * W * P) = (1 - 4 * a ^ 2) • (W * P) + (2 * a) • T := by
    calc -(W * R * Wᴴ * R * W * P)
        = -(W * (R * Wᴴ * R * W * P)) := by simp [mul_assoc]
      _ = -(W * ((4 * a ^ 2 - 1) • P - (2 * a) • (Wᴴ * T))) := by rw [hstep3]
      _ = -((4 * a ^ 2 - 1) • (W * P) - (2 * a) • ((W * Wᴴ) * T)) := by
          simp [mul_sub, mul_assoc]
      _ = (1 - 4 * a ^ 2) • (W * P) + (2 * a) • T := by
          rw [hWW, one_mul]
          module
  have hdecomp : W * P = a • T + (1 - P) * W * P := by
    have h1 : (1 - P) * W * P = W * P - P * W * P := by simp [sub_mul, one_mul, mul_assoc]
    rw [h1, hblock]; abel
  have hc1 : (1 - 4 * a ^ 2) * a + 2 * a = ((3 / s - 4 / s ^ 3 : ℝ) : ℂ) := by
    simp only [a]; push_cast; ring
  have hc2 : (1 - 4 * a ^ 2 : ℂ) = ((1 - 4 / s ^ 2 : ℝ) : ℂ) := by
    simp only [a]; push_cast; ring
  rw [hstep4, hdecomp, smul_add, smul_smul, ← hc1, ← hc2]
  module

/-- Vector form of general one-step oblivious amplitude amplification acting on `|a₀⟩ ⊗ ψ`. -/
theorem oaa_oneStep_mulVec_eq {W : Matrix (α × β) (α × β) ℂ} {U : Matrix β β ℂ}
    {a₀ : α} {s : ℝ} (hW : W ∈ Matrix.unitaryGroup (α × β) ℂ)
    (hU : U ∈ Matrix.unitaryGroup β ℂ)
    (hblock : ancillaProj (β := β) a₀ * W * ancillaProj (β := β) a₀ =
      ((s⁻¹ : ℝ) : ℂ) • (ketBra a₀ ⊗ₖ U)) (ψ : β → ℂ) :
    (-(W * lcuReflect (β := β) a₀ * Wᴴ * lcuReflect (β := β) a₀ * W)) *ᵥ
        kronVec (Cslib.Quantum.ket a₀).ofLp ψ =
      (((3 / s - 4 / s ^ 3 : ℝ) : ℂ)) • kronVec (Cslib.Quantum.ket a₀).ofLp (U *ᵥ ψ) +
        (((1 - 4 / s ^ 2 : ℝ) : ℂ)) •
          (((1 - ancillaProj (β := β) a₀) * W) *ᵥ kronVec (Cslib.Quantum.ket a₀).ofLp ψ) := by
  have hPvec : ancillaProj (β := β) a₀ *ᵥ kronVec (Cslib.Quantum.ket a₀).ofLp ψ =
      kronVec (Cslib.Quantum.ket a₀).ofLp ψ := by
    ext ⟨a, y⟩
    simp only [ancillaProj, mulVec, dotProduct, kroneckerMap_apply, ketBra_apply, Matrix.one_apply,
      kronVec, Cslib.Quantum.ket_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single y]
      · by_cases ha : a = a₀ <;> simp [ha]
      · intro z _ hz; simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hTvec : (ketBra a₀ ⊗ₖ U) *ᵥ kronVec (Cslib.Quantum.ket a₀).ofLp ψ =
      kronVec (Cslib.Quantum.ket a₀).ofLp (U *ᵥ ψ) := by
    ext ⟨a, y⟩
    simp only [mulVec, dotProduct, kroneckerMap_apply, ketBra_apply, kronVec,
      Cslib.Quantum.ket_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₀]
    · by_cases ha : a = a₀
      · subst ha; simp [Finset.mul_sum]
      · simp [ha]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hM := congrArg (· *ᵥ kronVec (Cslib.Quantum.ket a₀).ofLp ψ)
    (oaa_oneStep_matrix_eq hW hU hblock)
  simp only [neg_mulVec, add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at hM
  rw [hPvec, hTvec] at hM
  simpa only [neg_mulVec, ← Matrix.mulVec_mulVec] using hM

/-- **Exact one-step oblivious amplitude amplification for `s = 2`** (Eq. (24), `main.tex:194`):
when `Π W Π = |a₀⟩⟨a₀| ⊗ ((1/2) • U)` with `W` and `U` unitary,
`-W R W† R W (|a₀⟩ ⊗ ψ) = |a₀⟩ ⊗ U ψ`. -/
theorem oaa_oneStep_exact_of_eq_two {W : Matrix (α × β) (α × β) ℂ} {U : Matrix β β ℂ}
    {a₀ : α} (hW : W ∈ Matrix.unitaryGroup (α × β) ℂ) (hU : U ∈ Matrix.unitaryGroup β ℂ)
    (hblock : ancillaProj (β := β) a₀ * W * ancillaProj (β := β) a₀ =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (ketBra a₀ ⊗ₖ U)) (ψ : β → ℂ) :
    (-(W * lcuReflect (β := β) a₀ * Wᴴ * lcuReflect (β := β) a₀ * W)) *ᵥ
        kronVec (Cslib.Quantum.ket a₀).ofLp ψ =
      kronVec (Cslib.Quantum.ket a₀).ofLp (U *ᵥ ψ) := by
  rw [oaa_oneStep_mulVec_eq hW hU hblock ψ]
  norm_num

/-- **Counterexample to unpadded `s ≤ 2` in Eq. (24)** (`main.tex:192–195`): for `s = 1 ≤ 2`,
the unpadded operator `-W R W† R W` applies `-U` rather than `+U` on `|0⟩ ⊗ |0⟩`. -/
theorem oaa_oneStep_literal_s_le_two_false :
    ∃ (W : Matrix (Bool × Bool) (Bool × Bool) ℂ) (U : Matrix Bool Bool ℂ) (s : ℝ)
      (ψ : Bool → ℂ),
      0 < s ∧ s ≤ 2 ∧
      W ∈ Matrix.unitaryGroup (Bool × Bool) ℂ ∧
      U ∈ Matrix.unitaryGroup Bool ℂ ∧
      ancillaProj (β := Bool) false * W * ancillaProj (β := Bool) false =
        ((s⁻¹ : ℝ) : ℂ) • (ketBra false ⊗ₖ U) ∧
      (-(W * lcuReflect (β := Bool) false * Wᴴ * lcuReflect (β := Bool) false * W)) *ᵥ
          kronVec (Cslib.Quantum.ket false).ofLp ψ ≠
        kronVec (Cslib.Quantum.ket false).ofLp (U *ᵥ ψ) := by
  refine ⟨1, 1, 1, (Cslib.Quantum.ket false).ofLp, by norm_num, by norm_num, one_mem _,
    one_mem _, ?_, ?_⟩
  · rw [mul_one, ancillaProj_mul_self]; simp [ancillaProj]
  · have hblock : ancillaProj (β := Bool) false * (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        ancillaProj (β := Bool) false =
        (((1 : ℝ)⁻¹ : ℝ) : ℂ) • (ketBra false ⊗ₖ (1 : Matrix Bool Bool ℂ)) := by
      rw [mul_one, ancillaProj_mul_self]; simp [ancillaProj]
    rw [oaa_oneStep_mulVec_eq (one_mem _) (one_mem _) hblock]
    have hP0 : ancillaProj (β := Bool) false *ᵥ
        kronVec (Cslib.Quantum.ket false).ofLp (Cslib.Quantum.ket false).ofLp =
        kronVec (Cslib.Quantum.ket false).ofLp (Cslib.Quantum.ket false).ofLp := by
      ext ⟨a, b⟩
      cases a <;> cases b <;>
        simp [ancillaProj, mulVec, dotProduct, ketBra_apply, kronVec, Fintype.sum_prod_type]
    intro heq
    have h0 := congrFun heq (false, false)
    simp only [mul_one, sub_mulVec, one_mulVec, hP0, sub_self, smul_zero, add_zero,
      Pi.smul_apply, smul_eq_mul, kronVec, Cslib.Quantum.ket_apply, ↓reduceIte, mul_one] at h0
    norm_num at h0

/-- Single-qubit real rotation matrix `[[s/2, -√(1 - (s/2)^2)], [√(1 - (s/2)^2), s/2]]`
mapping `|0⟩` to `(s/2)|0⟩ + √(1 - (s/2)^2)|1⟩` for `0 ≤ s ≤ 2`. -/
noncomputable def paddingRotation (s : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b = c then ((s / 2 : ℝ) : ℂ)
    else if b then ((Real.sqrt (1 - (s / 2) ^ 2) : ℝ) : ℂ)
    else -((Real.sqrt (1 - (s / 2) ^ 2) : ℝ) : ℂ)

/-- For `0 ≤ s ≤ 2`, `paddingRotation s` is unitary. -/
theorem paddingRotation_mem_unitaryGroup {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    paddingRotation s ∈ Matrix.unitaryGroup Bool ℂ := by
  have h1 : 0 ≤ 1 - (s / 2) ^ 2 := by nlinarith
  have hsq : (s / 2) ^ 2 + Real.sqrt (1 - (s / 2) ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt h1]; ring
  have hsqC : ((s / 2 : ℝ) : ℂ) ^ 2 + ((Real.sqrt (1 - (s / 2) ^ 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast hsq
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c
  · simp only [paddingRotation, Matrix.of_apply, star_eq_conjTranspose, conjTranspose_apply,
      Bool.false_eq_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply,
      map_neg]
    linear_combination hsqC
  · simp [paddingRotation]; ring
  · simp [paddingRotation]; ring
  · simp only [paddingRotation, Matrix.of_apply, star_eq_conjTranspose, conjTranspose_apply,
      Bool.true_eq_false, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
    linear_combination hsqC

/-- **Sharp repair of Eq. (24) for all `0 < s ≤ 2` via 1-qubit padding**: tensoring `W` with the
single-qubit rotation `paddingRotation s` produces a unitary `W_pad = paddingRotation s ⊗ W` on
`(Bool × α) × β` whose exact subnormalization is `2`, so a single step of oblivious amplitude
amplification applies `U` exactly. -/
theorem oaa_padded_oneStep_exact {W : Matrix (α × β) (α × β) ℂ} {U : Matrix β β ℂ}
    {a₀ : α} {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2)
    (hW : W ∈ Matrix.unitaryGroup (α × β) ℂ) (hU : U ∈ Matrix.unitaryGroup β ℂ)
    (hblock : ancillaProj (β := β) a₀ * W * ancillaProj (β := β) a₀ =
      ((s⁻¹ : ℝ) : ℂ) • (ketBra a₀ ⊗ₖ U)) (ψ : β → ℂ) :
    let e : (Bool × α) × β ≃ Bool × (α × β) := Equiv.prodAssoc Bool α β
    let Wpad : Matrix ((Bool × α) × β) ((Bool × α) × β) ℂ :=
      (paddingRotation s ⊗ₖ W).submatrix e e
    (-(Wpad * lcuReflect (β := β) (false, a₀) * Wpadᴴ * lcuReflect (β := β) (false, a₀) * Wpad))
        *ᵥ kronVec (Cslib.Quantum.ket (false, a₀)).ofLp ψ =
      kronVec (Cslib.Quantum.ket (false, a₀)).ofLp (U *ᵥ ψ) := by
  intro e Wpad
  have hWpad : Wpad ∈ Matrix.unitaryGroup ((Bool × α) × β) ℂ :=
    Matrix.submatrix_equiv_mem_unitary.mpr
      (Matrix.kronecker_mem_unitary (paddingRotation_mem_unitaryGroup (le_of_lt hs0) hs2) hW)
  have hpadBlock : ancillaProj (β := β) (false, a₀) * Wpad * ancillaProj (β := β) (false, a₀) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (ketBra (false, a₀) ⊗ₖ U) := by
    have hWentry : ∀ y x : β, W (a₀, y) (a₀, x) = ((s⁻¹ : ℝ) : ℂ) * U y x := by
      intro y x
      have h := congrFun (congrFun hblock (a₀, y)) (a₀, x)
      simp only [ancillaProj, Matrix.mul_apply, kroneckerMap_apply, ketBra_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type] at h
      rw [Finset.sum_eq_single a₀] at h
      · rw [Finset.sum_eq_single x] at h
        · rw [Finset.sum_eq_single a₀] at h
          · rw [Finset.sum_eq_single y] at h
            · simpa using h
            · intro z _ hz; simp [Ne.symm hz]
            · intro h'; exact absurd (Finset.mem_univ y) h'
          · intro c _ hc; simp [hc]
          · intro h'; exact absurd (Finset.mem_univ a₀) h'
        · intro z _ hz; simp [hz]
        · intro h'; exact absurd (Finset.mem_univ x) h'
      · intro c _ hc; simp [hc]
      · intro h'; exact absurd (Finset.mem_univ a₀) h'
    ext ⟨⟨b₁, a₁⟩, y₁⟩ ⟨⟨b₂, a₂⟩, y₂⟩
    simp only [ancillaProj, Wpad, e, Matrix.mul_apply, submatrix_apply, Equiv.prodAssoc_apply,
      kroneckerMap_apply, ketBra_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    by_cases h : (b₁, a₁) = (false, a₀) ∧ (b₂, a₂) = (false, a₀)
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨hb1, ha1⟩ := Prod.mk.inj h1
      obtain ⟨hb2, ha2⟩ := Prod.mk.inj h2
      rw [hb1, ha1, hb2, ha2]
      simp only [and_self, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single false]
      · rw [Finset.sum_eq_single a₀]
        · rw [Finset.sum_eq_single y₂]
          · rw [Finset.sum_eq_single false]
            · rw [Finset.sum_eq_single a₀]
              · rw [Finset.sum_eq_single y₁]
                · simp only [and_self, ↓reduceIte, one_mul, mul_one, paddingRotation,
                    Matrix.of_apply, hWentry]
                  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs0)
                  push_cast
                  field_simp [hs_ne]
                · intro z _ hz; simp [Ne.symm hz]
                · intro h'; exact absurd (Finset.mem_univ y₁) h'
              · intro c _ hc; simp [hc]
              · intro h'; exact absurd (Finset.mem_univ a₀) h'
            · intro b _ hb; simp [hb]
            · intro h'; exact absurd (Finset.mem_univ false) h'
          · intro z _ hz; simp [hz]
          · intro h'; exact absurd (Finset.mem_univ y₂) h'
        · intro c _ hc; simp [hc]
        · intro h'; exact absurd (Finset.mem_univ a₀) h'
      · intro b _ hb; simp [hb]
      · intro h'; exact absurd (Finset.mem_univ false) h'
    · simp only [h, ↓reduceIte, zero_mul, mul_zero]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun y _ => ?_
      by_cases h₂ : (b₂, a₂) = (false, a₀)
      · have h₁ : (b₁, a₁) ≠ (false, a₀) := fun h' => h ⟨h', h₂⟩
        have hleft : ∑ b' : Bool, ∑ a' : α, ∑ y' : β,
            ((if (b₁, a₁) = (false, a₀) ∧ (b', a') = (false, a₀) then (1 : ℂ) else 0) *
              (if y₁ = y' then 1 else 0)) * (paddingRotation s b' b * W (a', y') (a, y)) = 0 := by
          refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun a' _ =>
            Finset.sum_eq_zero fun y' _ => ?_
          simp [h₁]
        rw [hleft, zero_mul]
      · simp [h₂]
  exact oaa_oneStep_exact_of_eq_two hWpad hU hpadBlock ψ

end ObliviousAmplitudeAmplification

end Papers.arxiv_2302_08679
