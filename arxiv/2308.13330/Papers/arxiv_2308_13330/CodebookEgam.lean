module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qu Luo, Zilong Liu, Gaojie Chen, Pei Xiao,
   "Enhancing Signal Space Diversity for SCMA Over Rayleigh Fading Channels", arXiv:2308.13330
   (v1), https://arxiv.org/abs/2308.13330v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13330.SystemModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Constellation Superposition, Signature Matrix, E-GAM Mother Constellation, and AMI-CB1

This module formalizes the multidimensional SCMA codebook constructions of `arXiv:2308.13330v1`,
Section IV-A/B, Section V, and Appendix A:

1. **Power constraint, phase rotation, and constellation superposition (`Section V-A`)**:
   `SatisfiesPowerConstraint`, diagonal phase-rotation matrices `phaseRotMatrix`, user
   codebook generation `superpositionCodebook`, trace-energy preservation
   `superpositionCodebook_traceEnergy`, and the `(4 × 6)` signature matrix `signatureAngles4x6`
   / `signatureMatrix4x6` with `signature4x6_resource_angles`.
2. **E-GAM mother constellation, dimension switching, and row-energy repair (`Section V-B`)**:
   `goldenAngle`, `gamPoint`, `egamHalfMatrix`, `egamFullMatrix`, `egamMotherConstellation`,
   dimension switching `switchDimensions`, `egamUserCodebook`, `rowEnergy`, the literal Eq. (43)
   formula `paperEgamRowEnergy` and its counterexample `not_eq34_egamRowEnergy_literal`, the
   repaired row-energy theorem `egamMotherConstellation_rowEnergy`, consecutive dimension energy
   step `egamMotherConstellation_rowEnergy_succ_sub`, total energy and normalized power constraint
   `egamUserCodebook_satisfiesPowerConstraint`, and the resource-0 energy profile
   `factorGraph4x6_egam_resource0_energies`.
3. **Superimposed constellation distance and Appendix A `AMI-CB1` (`Section V-C`, `Appendix A`)**:
   `superimposedSumPoint`, `superimposedMinElemDist`, and the explicit `(4 × 6)` `4`-ary codebook
   `amiCB1Codebook` with centrosymmetry and positive pairwise distance theorems.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13330

open Real Set
open scoped BigOperators Matrix

/-! ### 1. Power Constraint, Phase Rotation, and Constellation Superposition -/

section Superposition

variable {K J N M : ℕ}

/-- Normalized codebook power constraint `∑_{j=1}^J Tr(X_j^H X_j) = M * J` (Eqs. (27a), (35b)). -/
def SatisfiesPowerConstraint (S : ScmaCodebookSystem K J N M) : Prop :=
  S.totalTraceEnergy = (M : ℝ) * (J : ℝ)

/-- Definitional unfolding of `SatisfiesPowerConstraint`. -/
theorem SatisfiesPowerConstraint_def (S : ScmaCodebookSystem K J N M) :
    SatisfiesPowerConstraint S ↔ S.totalTraceEnergy = (M : ℝ) * (J : ℝ) :=
  Iff.rfl

/-- Diagonal `N × N` unitary phase-rotation matrix `R_j = diag(e^{i θ_1}, ..., e^{i θ_N})`. -/
def phaseRotMatrix (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I)

/-- Definitional unfolding of `phaseRotMatrix`. -/
theorem phaseRotMatrix_def (θ : Fin N → ℝ) :
    phaseRotMatrix θ = Matrix.diagonal fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I) := by
  rfl

/-- Entrywise evaluation of `phaseRotMatrix`. -/
@[simp]
theorem phaseRotMatrix_apply (θ : Fin N → ℝ) (n n' : Fin N) :
    phaseRotMatrix θ n n' = if n = n' then Complex.exp ((θ n : ℂ) * Complex.I) else 0 := by
  simp [phaseRotMatrix_def, Matrix.diagonal_apply]

/-- Action of `phaseRotMatrix θ` on a complex `N`-vector. -/
@[simp]
theorem phaseRotMatrix_mulVec (θ : Fin N → ℝ) (c : Fin N → ℂ) (n : Fin N) :
    (phaseRotMatrix θ *ᵥ c) n = Complex.exp ((θ n : ℂ) * Complex.I) * c n := by
  simp [phaseRotMatrix_def, Matrix.mulVec_diagonal]

/-- `phaseRotMatrix θ` is unitary: `R_jᴴ * R_j = I_N`. -/
theorem phaseRotMatrix_conjTranspose_mul_self (θ : Fin N → ℝ) :
    (phaseRotMatrix θ)ᴴ * phaseRotMatrix θ = 1 := by
  ext n n'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseRotMatrix_apply, Matrix.one_apply]
  by_cases hnn : n = n'
  · subst hnn
    rw [Finset.sum_eq_single n]
    · simp [← Complex.exp_conj, ← Complex.exp_add]
    · intro k _ hk
      simp [hk]
    · intro hn
      exact absurd (Finset.mem_univ n) hn
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hnn)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkn : k = n
    · subst hkn
      simp [ite_eq_right_iff.mpr (fun h ↦ absurd h hnn)]
    · simp [hkn]

/-- User sparse codebooks `X_j = V_j R_j C_j` generated from `N × M` constellations `C j` and
user phase-rotation angles `θ j` over factor graph `G`. -/
def superpositionCodebook (G : ScmaFactorGraph K J N)
    (θ : Fin J → Fin N → ℝ) (C : Fin J → Fin N → Fin M → ℂ) :
    ScmaCodebookSystem K J N M where
  graph := G
  userCode j m n := Complex.exp ((θ j n : ℂ) * Complex.I) * C j n m

/-- Underlying factor graph of `superpositionCodebook`. -/
@[simp]
theorem superpositionCodebook_graph (G : ScmaFactorGraph K J N)
    (θ : Fin J → Fin N → ℝ) (C : Fin J → Fin N → Fin M → ℂ) :
    (superpositionCodebook G θ C).graph = G := by
  rfl

/-- Entrywise compact codeword of `superpositionCodebook`. -/
@[simp]
theorem superpositionCodebook_userCode_apply (G : ScmaFactorGraph K J N)
    (θ : Fin J → Fin N → ℝ) (C : Fin J → Fin N → Fin M → ℂ)
    (j : Fin J) (m : Fin M) (n : Fin N) :
    (superpositionCodebook G θ C).userCode j m n =
      Complex.exp ((θ j n : ℂ) * Complex.I) * C j n m := by
  rfl

/-- Matrix-vector form `R_j c_{j, m}` of `superpositionCodebook.userCode`. -/
theorem superpositionCodebook_userCode_eq_mulVec (G : ScmaFactorGraph K J N)
    (θ : Fin J → Fin N → ℝ) (C : Fin J → Fin N → Fin M → ℂ)
    (j : Fin J) (m : Fin M) :
    (superpositionCodebook G θ C).userCode j m =
      phaseRotMatrix (θ j) *ᵥ (fun n ↦ C j n m) := by
  ext n
  simp

/-- Unit-modulus phase rotations preserve total codebook trace energy. -/
theorem superpositionCodebook_traceEnergy (G : ScmaFactorGraph K J N)
    (θ : Fin J → Fin N → ℝ) (C : Fin J → Fin N → Fin M → ℂ) :
    (superpositionCodebook G θ C).totalTraceEnergy =
      ∑ j : Fin J, ∑ m : Fin M, ∑ n : Fin N, ‖C j n m‖ ^ 2 := by
  rw [ScmaCodebookSystem.totalTraceEnergy_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun n _ ↦ ?_
  rw [superpositionCodebook_userCode_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- If `C` has total squared norm `M * J`, then `superpositionCodebook G θ C` satisfies the
normalized power constraint `totalTraceEnergy = M * J`. -/
theorem superpositionCodebook_satisfiesPowerConstraint (G : ScmaFactorGraph K J N)
    (θ : Fin J → Fin N → ℝ) (C : Fin J → Fin N → Fin M → ℂ)
    (hE : ∑ j : Fin J, ∑ m : Fin M, ∑ n : Fin N, ‖C j n m‖ ^ 2 = (M : ℝ) * (J : ℝ)) :
    SatisfiesPowerConstraint (superpositionCodebook G θ C) := by
  rw [SatisfiesPowerConstraint_def, superpositionCodebook_traceEnergy, hE]

end Superposition

/-- User phase-rotation angles `(θ_{j, 0}, θ_{j, 1})` for the `(4 × 6)` signature matrix
`S_{4 × 6}` in Eq. (41). -/
def signatureAngles4x6 (θ₁ θ₂ θ₃ : ℝ) : Fin 6 → Fin 2 → ℝ
  | 0 => ![θ₂, θ₁]
  | 1 => ![θ₃, θ₂]
  | 2 => ![θ₁, θ₃]
  | 3 => ![θ₁, θ₂]
  | 4 => ![θ₂, θ₃]
  | 5 => ![θ₁, θ₃]

/-- Entrywise evaluation of `signatureAngles4x6`. -/
@[simp]
theorem signatureAngles4x6_apply (θ₁ θ₂ θ₃ : ℝ) (j : Fin 6) (n : Fin 2) :
    signatureAngles4x6 θ₁ θ₂ θ₃ j n =
      match j with
      | 0 => if n = 0 then θ₂ else θ₁
      | 1 => if n = 0 then θ₃ else θ₂
      | 2 => if n = 0 then θ₁ else θ₃
      | 3 => if n = 0 then θ₁ else θ₂
      | 4 => if n = 0 then θ₂ else θ₃
      | 5 => if n = 0 then θ₁ else θ₃ := by
  fin_cases j <;> fin_cases n <;> rfl

/-- The `(4 × 6)` complex signature matrix `S_{4 × 6}` in Eq. (41) combining `factorGraph4x6`
and `signatureAngles4x6 θ₁ θ₂ θ₃`. -/
def signatureMatrix4x6 (θ₁ θ₂ θ₃ : ℝ) : Matrix (Fin 4) (Fin 6) ℂ :=
  Matrix.of fun k j ↦
    ∑ n : Fin 2, if factorGraph4x6.supp j n = k then
      Complex.exp ((signatureAngles4x6 θ₁ θ₂ θ₃ j n : ℂ) * Complex.I) else 0

/-- Explicit matrix entries of `signatureMatrix4x6 θ₁ θ₂ θ₃` matching Eq. (41). -/
theorem signatureMatrix4x6_eq (θ₁ θ₂ θ₃ : ℝ) :
    signatureMatrix4x6 θ₁ θ₂ θ₃ = Matrix.of (fun k : Fin 4 ↦
      let e (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
      match k with
      | 0 => ![0, e θ₃, e θ₁, 0, e θ₂, 0]
      | 1 => ![e θ₂, 0, e θ₃, 0, 0, e θ₁]
      | 2 => ![0, e θ₂, 0, e θ₁, 0, e θ₃]
      | 3 => ![e θ₁, 0, 0, e θ₂, e θ₃, 0]) := by
  ext k j
  fin_cases k <;> fin_cases j <;> simp [signatureMatrix4x6, Fin.sum_univ_two]

private theorem finset_val_map_three {α β : Type*} [DecidableEq α] (f : α → β) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).val.map f = ({f a, f b, f c} : Multiset β) := by
  rw [Finset.insert_val_of_notMem (by simp [hab, hac]),
    Finset.insert_val_of_notMem (by simp [hbc]), Finset.singleton_val]
  rfl

/-- On every resource node `k : Fin 4`, the three colliding users in
`factorGraph4x6.resourceUsers k` carry the three rotation angles `θ₁, θ₂, θ₃`
(with multiplicity one each). -/
theorem signature4x6_resource_angles (θ₁ θ₂ θ₃ : ℝ) (k : Fin 4) :
    (factorGraph4x6.resourceUsers k).val.map
        (fun j ↦ ∑ n : Fin 2,
          if factorGraph4x6.supp j n = k then signatureAngles4x6 θ₁ θ₂ θ₃ j n else 0) =
      ({θ₁, θ₂, θ₃} : Multiset ℝ) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hf01 : (0 : Fin 4) ≠ 1 := by decide
  have hf02 : (0 : Fin 4) ≠ 2 := by decide
  have hf03 : (0 : Fin 4) ≠ 3 := by decide
  have hf12 : (1 : Fin 4) ≠ 2 := by decide
  have hf13 : (1 : Fin 4) ≠ 3 := by decide
  have hf23 : (2 : Fin 4) ≠ 3 := by decide
  have hsing : ∀ x : ℝ, ({x} : Multiset ℝ) = x ::ₘ 0 := fun _ ↦ rfl
  rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) k with
    rfl | rfl | rfl | rfl
  · have hset : factorGraph4x6.resourceUsers 0 = {1, 2, 4} := by
      ext j; fin_cases j <;> simp [Fin.exists_fin_two]
    rw [hset, finset_val_map_three _ 1 2 4 (by decide) (by decide) (by decide)]
    simp only [Fin.sum_univ_two, factorGraph4x6_supp_apply, signatureAngles4x6_apply,
      h10, hf02.symm, hf01.symm, hf03.symm, ↓reduceIte, add_zero]
    simp only [Multiset.insert_eq_cons, hsing]
    rw [Multiset.cons_swap θ₃ θ₁, Multiset.cons_swap θ₃ θ₂]
  · have hset : factorGraph4x6.resourceUsers 1 = {0, 2, 5} := by
      ext j; fin_cases j <;> simp [Fin.exists_fin_two]
    rw [hset, finset_val_map_three _ 0 2 5 (by decide) (by decide) (by decide)]
    simp only [Fin.sum_univ_two, factorGraph4x6_supp_apply, signatureAngles4x6_apply,
      h10, hf01, hf12.symm, hf13.symm, ↓reduceIte, zero_add, add_zero]
    simp only [Multiset.insert_eq_cons, hsing]
    rw [Multiset.cons_swap θ₃ θ₁, Multiset.cons_swap θ₂ θ₁]
  · have hset : factorGraph4x6.resourceUsers 2 = {1, 3, 5} := by
      ext j; fin_cases j <;> simp [Fin.exists_fin_two]
    rw [hset, finset_val_map_three _ 1 3 5 (by decide) (by decide) (by decide)]
    simp only [Fin.sum_univ_two, factorGraph4x6_supp_apply, signatureAngles4x6_apply,
      h10, hf02, hf12, hf23.symm, ↓reduceIte, zero_add, add_zero]
    simp only [Multiset.insert_eq_cons, hsing]
    rw [Multiset.cons_swap θ₂ θ₁]
  · have hset : factorGraph4x6.resourceUsers 3 = {0, 3, 4} := by
      ext j; fin_cases j <;> simp [Fin.exists_fin_two]
    rw [hset, finset_val_map_three _ 0 3 4 (by decide) (by decide) (by decide)]
    simp only [Fin.sum_univ_two, factorGraph4x6_supp_apply, signatureAngles4x6_apply,
      h10, hf13, hf23, hf03, ↓reduceIte, zero_add]

/-! ### 2. E-GAM Mother Constellation, Dimension Switching, and Row-Energy Repair -/

/-- Golden angle in radians `φ = (1 - √5) / 2` (`Section V-B`). -/
def goldenAngle : ℝ :=
  (1 - Real.sqrt 5) / 2

/-- Definitional unfolding of `goldenAngle`. -/
theorem goldenAngle_def : goldenAngle = (1 - Real.sqrt 5) / 2 := by
  rfl

/-- `0`-indexed `(ξ, ψ)`-GAM constellation point `a_{l+1}` (`Algorithm 1`, line 2):
`a_{l+1} = c_norm * √((l + 1) + ξ) * exp(i * 2π (φ + ψ) (l + 1))`. -/
def gamPoint (cNorm ξ ψ : ℝ) (l : ℕ) : ℂ :=
  ((cNorm * Real.sqrt ((l + 1 : ℝ) + ξ) : ℝ) : ℂ) *
    Complex.exp ((2 * Real.pi * (goldenAngle + ψ) * (l + 1 : ℝ) : ℝ) * Complex.I)

/-- Definitional unfolding of `gamPoint`. -/
theorem gamPoint_def (cNorm ξ ψ : ℝ) (l : ℕ) :
    gamPoint cNorm ξ ψ l =
      ((cNorm * Real.sqrt ((l + 1 : ℝ) + ξ) : ℝ) : ℂ) *
        Complex.exp ((2 * Real.pi * (goldenAngle + ψ) * (l + 1 : ℝ) : ℝ) * Complex.I) := by
  rfl

/-- Squared modulus of `gamPoint cNorm ξ ψ l` when `-1 ≤ ξ`. -/
theorem norm_sq_gamPoint {cNorm ξ : ℝ} (hξ : -1 ≤ ξ) (ψ : ℝ) (l : ℕ) :
    ‖gamPoint cNorm ξ ψ l‖ ^ 2 = cNorm ^ 2 * ((l + 1 : ℝ) + ξ) := by
  have hnonneg : 0 ≤ (l + 1 : ℝ) + ξ := by
    have hl : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    linarith
  rw [gamPoint_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs, mul_pow, Real.sq_sqrt hnonneg]

/-- Half-constellation matrix `A^{M/2} ∈ ℂ^{N × MHalf}` placing `a_{n + m N + 1}` in row `n` and
column `m` (`Algorithm 1`, lines 3–6). -/
def egamHalfMatrix (cNorm ξ ψ : ℝ) (N MHalf : ℕ) : Fin N → Fin MHalf → ℂ :=
  fun n m ↦ gamPoint cNorm ξ ψ (n.val + m.val * N)

/-- Definitional unfolding of `egamHalfMatrix`. -/
theorem egamHalfMatrix_def (cNorm ξ ψ : ℝ) (N MHalf : ℕ) (n : Fin N) (m : Fin MHalf) :
    egamHalfMatrix cNorm ξ ψ N MHalf n m = gamPoint cNorm ξ ψ (n.val + m.val * N) := by
  rfl

/-- Centrosymmetric full GAM matrix `A^M = (A^{M/2}, -A^{M/2}) ∈ ℂ^{N × (2 * MHalf)}`
(`Algorithm 1`, line 7). -/
def egamFullMatrix (cNorm ξ ψ : ℝ) (N MHalf : ℕ) : Fin N → Fin (2 * MHalf) → ℂ :=
  fun n m ↦
    if h : m.val < MHalf then
      egamHalfMatrix cNorm ξ ψ N MHalf n ⟨m.val, h⟩
    else
      -egamHalfMatrix cNorm ξ ψ N MHalf n ⟨m.val - MHalf, by omega⟩

/-- E-GAM mother constellation `C_{MC}` obtained by applying row permutations `perm n` to
`egamFullMatrix` (`Algorithm 1`, line 9, Eq. (42)). -/
def egamMotherConstellation (cNorm ξ ψ : ℝ) (N MHalf : ℕ)
    (perm : Fin N → Equiv.Perm (Fin (2 * MHalf))) : Fin N → Fin (2 * MHalf) → ℂ :=
  fun n m ↦ egamFullMatrix cNorm ξ ψ N MHalf n (perm n m)

/-- Definitional unfolding of `egamMotherConstellation`. -/
theorem egamMotherConstellation_def (cNorm ξ ψ : ℝ) (N MHalf : ℕ)
    (perm : Fin N → Equiv.Perm (Fin (2 * MHalf))) (n : Fin N) (m : Fin (2 * MHalf)) :
    egamMotherConstellation cNorm ξ ψ N MHalf perm n m =
      egamFullMatrix cNorm ξ ψ N MHalf n (perm n m) := by
  rfl

/-- Dimension switching `C'_{MC} = [c_N^T, ..., c_1^T]^T` reversing row order (Eq. (44)). -/
def switchDimensions {N M : ℕ} (C : Fin N → Fin M → ℂ) : Fin N → Fin M → ℂ :=
  fun n m ↦ C ⟨N - 1 - n.val, by omega⟩ m

/-- Entrywise evaluation of `switchDimensions`. -/
@[simp]
theorem switchDimensions_apply {N M : ℕ} (C : Fin N → Fin M → ℂ) (n : Fin N) (m : Fin M) :
    switchDimensions C n m = C ⟨N - 1 - n.val, by omega⟩ m := by
  rfl

/-- Dimension switching is an involution: `(C'_{MC})' = C_{MC}`. -/
@[simp]
theorem switchDimensions_switchDimensions {N M : ℕ} (C : Fin N → Fin M → ℂ) :
    switchDimensions (switchDimensions C) = C := by
  ext n m
  simp only [switchDimensions_apply]
  congr 1
  ext
  dsimp
  omega

/-- E-GAM user sparse codebook construction (Eq. (45)): 1-based odd users (`j.val % 2 = 0`) use
`C`, while 1-based even users (`j.val % 2 = 1`) use `switchDimensions C`. -/
def egamUserCodebook {K J N M : ℕ} (G : ScmaFactorGraph K J N)
    (θ : Fin J → Fin N → ℝ) (C : Fin N → Fin M → ℂ) : ScmaCodebookSystem K J N M :=
  superpositionCodebook G θ fun j ↦ if j.val % 2 = 0 then C else switchDimensions C

/-- Underlying factor graph of `egamUserCodebook`. -/
@[simp]
theorem egamUserCodebook_graph {K J N M : ℕ} (G : ScmaFactorGraph K J N)
    (θ : Fin J → Fin N → ℝ) (C : Fin N → Fin M → ℂ) :
    (egamUserCodebook G θ C).graph = G := by
  rfl

/-- Entrywise compact codeword of `egamUserCodebook`. -/
theorem egamUserCodebook_userCode_apply {K J N M : ℕ} (G : ScmaFactorGraph K J N)
    (θ : Fin J → Fin N → ℝ) (C : Fin N → Fin M → ℂ)
    (j : Fin J) (m : Fin M) (n : Fin N) :
    (egamUserCodebook G θ C).userCode j m n =
      Complex.exp ((θ j n : ℂ) * Complex.I) *
        (if j.val % 2 = 0 then C n m else switchDimensions C n m) := by
  by_cases hj : j.val % 2 = 0 <;> simp [egamUserCodebook, superpositionCodebook, hj]

/-- Total energy `E_{n+1} = ∑_{m=1}^M |c_{n, m}|^2` of row `n` of an `N × M` mother
constellation. -/
def rowEnergy {N M : ℕ} (C : Fin N → Fin M → ℂ) (n : Fin N) : ℝ :=
  ∑ m : Fin M, ‖C n m‖ ^ 2

/-- Definitional unfolding of `rowEnergy`. -/
theorem rowEnergy_def {N M : ℕ} (C : Fin N → Fin M → ℂ) (n : Fin N) :
    rowEnergy C n = ∑ m : Fin M, ‖C n m‖ ^ 2 := by
  rfl

/-- Row energy is nonnegative. -/
theorem rowEnergy_nonneg {N M : ℕ} (C : Fin N → Fin M → ℂ) (n : Fin N) :
    0 ≤ rowEnergy C n := by
  rw [rowEnergy_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Row energy of `switchDimensions C` at row `n` equals row energy of `C` at row `N - 1 - n`. -/
theorem rowEnergy_switchDimensions {N M : ℕ} (C : Fin N → Fin M → ℂ) (n : Fin N) :
    rowEnergy (switchDimensions C) n = rowEnergy C ⟨N - 1 - n.val, by omega⟩ := by
  rfl

/-- Total energy summed across all `N` rows is invariant under `switchDimensions`. -/
theorem sum_rowEnergy_switchDimensions {N M : ℕ} (C : Fin N → Fin M → ℂ) :
    ∑ n : Fin N, rowEnergy (switchDimensions C) n = ∑ n : Fin N, rowEnergy C n := by
  let σ : Fin N ≃ Fin N :=
    { toFun := fun n ↦ ⟨N - 1 - n.val, by omega⟩
      invFun := fun n ↦ ⟨N - 1 - n.val, by omega⟩
      left_inv := fun n ↦ by ext; dsimp; omega
      right_inv := fun n ↦ by ext; dsimp; omega }
  simpa [rowEnergy_switchDimensions, σ] using
    Equiv.sum_comp σ (fun n ↦ rowEnergy C n)

/-- Literal Eq. (43) from `main.tex:1039` (missing the factor `1 / 2` before `N * (M / 2 - 1)`). -/
def paperEgamRowEnergy (cNorm ξ : ℝ) (N M : ℕ) (n : ℕ) : ℝ :=
  cNorm ^ 2 * (M : ℝ) * (ξ + (n : ℝ) + (N : ℝ) * ((M : ℝ) / 2 - 1))

/-- Exact repaired row energy `E_n = c_norm^2 * M * (ξ + n + (N / 2) * (M / 2 - 1))` for 1-based
dimension index `n` (`Section V-B`, Eq. (43) repair). -/
def repairedEgamRowEnergy (cNorm ξ : ℝ) (N M : ℕ) (n : ℕ) : ℝ :=
  cNorm ^ 2 * (M : ℝ) * (ξ + (n : ℝ) + ((N : ℝ) / 2) * ((M : ℝ) / 2 - 1))

private theorem two_mul_sum_fin_val (k : ℕ) :
    2 * ∑ i : Fin k, (i.val : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    linarith [ih, show ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) = (k : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ) by
      ring]

/-- Exact row energy of `egamMotherConstellation` for every `N, MHalf`, any `-1 ≤ ξ`, and any
row-wise permutations `perm`. -/
theorem egamMotherConstellation_rowEnergy {cNorm ξ : ℝ} (hξ : -1 ≤ ξ) (ψ : ℝ)
    (N MHalf : ℕ) (perm : Fin N → Equiv.Perm (Fin (2 * MHalf))) (n₀ : Fin N) :
    rowEnergy (egamMotherConstellation cNorm ξ ψ N MHalf perm) n₀ =
      repairedEgamRowEnergy cNorm ξ N (2 * MHalf) (n₀.val + 1) := by
  rw [rowEnergy_def]
  have hperm :
      ∑ m : Fin (2 * MHalf), ‖egamMotherConstellation cNorm ξ ψ N MHalf perm n₀ m‖ ^ 2 =
        ∑ m : Fin (2 * MHalf), ‖egamFullMatrix cNorm ξ ψ N MHalf n₀ m‖ ^ 2 := by
    simpa [egamMotherConstellation_def] using
      Equiv.sum_comp (perm n₀) (fun m ↦ ‖egamFullMatrix cNorm ξ ψ N MHalf n₀ m‖ ^ 2)
  rw [hperm]
  have hsplit :
      ∑ m : Fin (2 * MHalf), ‖egamFullMatrix cNorm ξ ψ N MHalf n₀ m‖ ^ 2 =
        2 * ∑ m : Fin MHalf, ‖egamHalfMatrix cNorm ξ ψ N MHalf n₀ m‖ ^ 2 := by
    have htwo : 2 * MHalf = MHalf + MHalf := two_mul MHalf
    let e : Fin (MHalf + MHalf) ≃ Fin (2 * MHalf) := finCongr htwo.symm
    rw [← Equiv.sum_comp e (fun m ↦ ‖egamFullMatrix cNorm ξ ψ N MHalf n₀ m‖ ^ 2),
      Fin.sum_univ_add]
    have hleft :
        ∑ m : Fin MHalf, ‖egamFullMatrix cNorm ξ ψ N MHalf n₀ (e (Fin.castAdd MHalf m))‖ ^ 2 =
          ∑ m : Fin MHalf, ‖egamHalfMatrix cNorm ξ ψ N MHalf n₀ m‖ ^ 2 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm : (e (Fin.castAdd MHalf m)).val < MHalf := m.isLt
      dsimp only [egamFullMatrix]
      split_ifs
      have heq : (⟨(e (Fin.castAdd MHalf m)).val, hm⟩ : Fin MHalf) = m := Fin.ext rfl
      rw [heq]
    have hright :
        ∑ m : Fin MHalf, ‖egamFullMatrix cNorm ξ ψ N MHalf n₀ (e (Fin.natAdd MHalf m))‖ ^ 2 =
          ∑ m : Fin MHalf, ‖egamHalfMatrix cNorm ξ ψ N MHalf n₀ m‖ ^ 2 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm : ¬ (e (Fin.natAdd MHalf m)).val < MHalf := by
        simp [e]
      have hsub : (e (Fin.natAdd MHalf m)).val - MHalf = m.val := by
        simp [e]
      dsimp only [egamFullMatrix]
      split_ifs
      rw [norm_neg,
        show (⟨(e (Fin.natAdd MHalf m)).val - MHalf, by omega⟩ : Fin MHalf) = m from
          Fin.ext hsub]
    rw [hleft, hright, two_mul]
  rw [hsplit]
  have hhalf :
      ∑ m : Fin MHalf, ‖egamHalfMatrix cNorm ξ ψ N MHalf n₀ m‖ ^ 2 =
        ∑ m : Fin MHalf,
          cNorm ^ 2 * ((n₀.val : ℝ) + (m.val : ℝ) * (N : ℝ) + 1 + ξ) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [egamHalfMatrix_def, norm_sq_gamPoint hξ]
    simp only [Nat.cast_add, Nat.cast_mul]
  rw [hhalf]
  have hsum :
      ∑ m : Fin MHalf, cNorm ^ 2 * ((n₀.val : ℝ) + (m.val : ℝ) * (N : ℝ) + 1 + ξ) =
        cNorm ^ 2 * ((MHalf : ℝ) * ((n₀.val : ℝ) + 1 + ξ) +
          (N : ℝ) * ∑ m : Fin MHalf, (m.val : ℝ)) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
    ring
  rw [hsum, repairedEgamRowEnergy]
  have htri := two_mul_sum_fin_val MHalf
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  calc
    2 * (cNorm ^ 2 * ((MHalf : ℝ) * ((n₀.val : ℝ) + 1 + ξ) +
        (N : ℝ) * ∑ m : Fin MHalf, (m.val : ℝ)))
        = cNorm ^ 2 * (2 * (MHalf : ℝ) * ((n₀.val : ℝ) + 1 + ξ) +
            (N : ℝ) * (2 * ∑ m : Fin MHalf, (m.val : ℝ))) := by ring
    _ = cNorm ^ 2 * (2 * (MHalf : ℝ) * ((n₀.val : ℝ) + 1 + ξ) +
            (N : ℝ) * ((MHalf : ℝ) * ((MHalf : ℝ) - 1))) := by rw [htri]
    _ = cNorm ^ 2 * (2 * (MHalf : ℝ)) *
            (ξ + ((n₀.val : ℝ) + 1) + (N : ℝ) / 2 * (2 * (MHalf : ℝ) / 2 - 1)) := by ring

/-- Counterexample refuting the literal Eq. (43) formula `paperEgamRowEnergy` (`main.tex:1039`)
for `M = 4` (`MHalf = 2`), `N = 2`, `cNorm = 1`, `ξ = 0`, `ψ = 0`, and `n = 1` (`n₀ = 0`):
the true row energy is `8`, whereas literal Eq. (43) evaluates to `12`. -/
theorem not_eq34_egamRowEnergy_literal :
    rowEnergy (egamMotherConstellation 1 0 0 2 2 fun _ ↦ Equiv.refl _) 0 ≠
      paperEgamRowEnergy 1 0 2 4 1 := by
  rw [egamMotherConstellation_rowEnergy (by norm_num) 0 2 2 _ 0]
  norm_num [repairedEgamRowEnergy, paperEgamRowEnergy]

/-- Consecutive dimension energy step `E_{n+1} - E_n = c_norm^2 * M` (`Section V-B`). -/
theorem egamMotherConstellation_rowEnergy_succ_sub {cNorm ξ : ℝ} (hξ : -1 ≤ ξ) (ψ : ℝ)
    (N MHalf : ℕ) (perm : Fin N → Equiv.Perm (Fin (2 * MHalf)))
    (n₀ : Fin N) (h : n₀.val + 1 < N) :
    rowEnergy (egamMotherConstellation cNorm ξ ψ N MHalf perm) ⟨n₀.val + 1, h⟩ -
      rowEnergy (egamMotherConstellation cNorm ξ ψ N MHalf perm) n₀ =
        cNorm ^ 2 * (2 * MHalf : ℝ) := by
  rw [egamMotherConstellation_rowEnergy hξ ψ N MHalf perm ⟨n₀.val + 1, h⟩,
    egamMotherConstellation_rowEnergy hξ ψ N MHalf perm n₀]
  simp only [repairedEgamRowEnergy, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Total energy summed over all `N` dimensions of `egamMotherConstellation`. -/
theorem egamMotherConstellation_totalEnergy {cNorm ξ : ℝ} (hξ : -1 ≤ ξ) (ψ : ℝ)
    (N MHalf : ℕ) (perm : Fin N → Equiv.Perm (Fin (2 * MHalf))) :
    ∑ n₀ : Fin N, rowEnergy (egamMotherConstellation cNorm ξ ψ N MHalf perm) n₀ =
      cNorm ^ 2 * (2 * MHalf : ℝ) * (N : ℝ) * (ξ + ((N * MHalf : ℕ) + 1 : ℝ) / 2) := by
  simp_rw [egamMotherConstellation_rowEnergy hξ ψ N MHalf perm]
  have hsum :
      ∑ n₀ : Fin N, repairedEgamRowEnergy cNorm ξ N (2 * MHalf) (n₀.val + 1) =
        cNorm ^ 2 * (2 * MHalf : ℝ) *
          ((N : ℝ) * (ξ + 1 + ((N : ℝ) / 2) * ((2 * MHalf : ℝ) / 2 - 1)) +
            ∑ n₀ : Fin N, (n₀.val : ℝ)) := by
    simp only [repairedEgamRowEnergy, Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  rw [hsum]
  have htri := two_mul_sum_fin_val N
  simp only [Nat.cast_mul]
  calc
    cNorm ^ 2 * (2 * (MHalf : ℝ)) *
        ((N : ℝ) * (ξ + 1 + (N : ℝ) / 2 * (2 * (MHalf : ℝ) / 2 - 1)) +
          ∑ n₀ : Fin N, (n₀.val : ℝ))
        = cNorm ^ 2 * (MHalf : ℝ) *
            (2 * (N : ℝ) * (ξ + 1 + (N : ℝ) / 2 * (2 * (MHalf : ℝ) / 2 - 1)) +
              (2 * ∑ n₀ : Fin N, (n₀.val : ℝ))) := by ring
    _ = cNorm ^ 2 * (MHalf : ℝ) *
            (2 * (N : ℝ) * (ξ + 1 + (N : ℝ) / 2 * (2 * (MHalf : ℝ) / 2 - 1)) +
              (N : ℝ) * ((N : ℝ) - 1)) := by rw [htri]
    _ = cNorm ^ 2 * (2 * (MHalf : ℝ)) * (N : ℝ) *
            (ξ + ((N : ℝ) * (MHalf : ℝ) + 1) / 2) := by ring

/-- Total trace energy of `egamUserCodebook` equals `J` times the mother constellation energy. -/
theorem egamUserCodebook_totalTraceEnergy {K J N M : ℕ} (G : ScmaFactorGraph K J N)
    (θ : Fin J → Fin N → ℝ) (C : Fin N → Fin M → ℂ) :
    (egamUserCodebook G θ C).totalTraceEnergy = (J : ℝ) * ∑ n : Fin N, rowEnergy C n := by
  rw [egamUserCodebook, superpositionCodebook_traceEnergy]
  have huser : ∀ j : Fin J,
      ∑ m : Fin M, ∑ n : Fin N,
        ‖(if j.val % 2 = 0 then C else switchDimensions C) n m‖ ^ 2 =
          ∑ n : Fin N, rowEnergy C n := by
    intro j
    rw [Finset.sum_comm]
    split_ifs
    · rfl
    · exact sum_rowEnergy_switchDimensions C
  simp_rw [huser]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- With the normalized power constant `c_norm = √(2 / (N * (N * MHalf + 1)))` at `ξ = 0`,
`egamUserCodebook` satisfies `SatisfiesPowerConstraint` (`totalTraceEnergy = (2 * MHalf) * J`). -/
theorem egamUserCodebook_satisfiesPowerConstraint {K J N MHalf : ℕ} (hN : 1 ≤ N)
    (G : ScmaFactorGraph K J N) (θ : Fin J → Fin N → ℝ) (ψ : ℝ)
    (perm : Fin N → Equiv.Perm (Fin (2 * MHalf))) :
    let cNorm := Real.sqrt (2 * (N : ℝ)⁻¹ / ((N * MHalf : ℕ) + 1 : ℝ))
    SatisfiesPowerConstraint
      (egamUserCodebook G θ (egamMotherConstellation cNorm 0 ψ N MHalf perm)) := by
  intro cNorm
  rw [SatisfiesPowerConstraint_def, egamUserCodebook_totalTraceEnergy,
    egamMotherConstellation_totalEnergy (by norm_num) ψ N MHalf perm]
  have hc_nonneg : 0 ≤ 2 * (N : ℝ)⁻¹ / ((N * MHalf : ℕ) + 1 : ℝ) := by positivity
  have hcsq : cNorm ^ 2 = 2 * (N : ℝ)⁻¹ / ((N * MHalf : ℕ) + 1 : ℝ) :=
    Real.sq_sqrt hc_nonneg
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : ((N * MHalf : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  rw [hcsq]
  simp only [Nat.cast_mul, Nat.cast_ofNat, zero_add]
  have hden_ne' : (N : ℝ) * (MHalf : ℝ) + 1 ≠ 0 := by
    simpa [Nat.cast_mul] using hden_ne
  field_simp [hN_ne, hden_ne']

/-- Resource-0 user energy profile for `factorGraph4x6` (`N = 2`, `main.tex:1063`): the three
users colliding on resource `0` (`j = 1, 2, 4`, i.e., 1-based users `2, 3, 5`) contribute row
energies `(E_2, E_1, E_1)` respectively. -/
theorem factorGraph4x6_egam_resource0_energies {M : ℕ} (θ : Fin 6 → Fin 2 → ℝ)
    (C : Fin 2 → Fin M → ℂ) :
    (∑ m : Fin M, ‖(egamUserCodebook factorGraph4x6 θ C).sparseCodeword 1 m 0‖ ^ 2 =
        rowEnergy C 1) ∧
    (∑ m : Fin M, ‖(egamUserCodebook factorGraph4x6 θ C).sparseCodeword 2 m 0‖ ^ 2 =
        rowEnergy C 0) ∧
    (∑ m : Fin M, ‖(egamUserCodebook factorGraph4x6 θ C).sparseCodeword 4 m 0‖ ^ 2 =
        rowEnergy C 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hif : ∀ m : Fin M,
        (if (1 : Fin 6).val % 2 = 0 then C 0 m else switchDimensions C 0 m) = C 1 m :=
      fun m ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]; rfl
    simp_rw [show (0 : Fin 4) = (egamUserCodebook factorGraph4x6 θ C).graph.supp 1 0 by simp,
      ScmaCodebookSystem.sparseCodeword_supp, egamUserCodebook_userCode_apply, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, hif, rowEnergy_def]
  · have hif : ∀ m : Fin M,
        (if (2 : Fin 6).val % 2 = 0 then C 0 m else switchDimensions C 0 m) = C 0 m :=
      fun m ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (2 : Fin 6).val % 2 = 0) h)
    simp_rw [show (0 : Fin 4) = (egamUserCodebook factorGraph4x6 θ C).graph.supp 2 0 by simp,
      ScmaCodebookSystem.sparseCodeword_supp, egamUserCodebook_userCode_apply, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, hif, rowEnergy_def]
  · have hif : ∀ m : Fin M,
        (if (4 : Fin 6).val % 2 = 0 then C 0 m else switchDimensions C 0 m) = C 0 m :=
      fun m ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (4 : Fin 6).val % 2 = 0) h)
    simp_rw [show (0 : Fin 4) = (egamUserCodebook factorGraph4x6 θ C).graph.supp 4 0 by simp,
      ScmaCodebookSystem.sparseCodeword_supp, egamUserCodebook_userCode_apply, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, hif, rowEnergy_def]

/-! ### 3. Superimposed Constellation Distance and Appendix A `AMI-CB1` -/

/-- Superimposed constellation point `∑_{l=1}^{d_f} p_{v_l} e^{i θ_l}` on a resource node of
degree `d_f` from basic constellation `p : Fin M → ℂ` and rotation angles `θ : Fin df → ℝ`
(Eq. (51)). -/
def superimposedSumPoint {M df : ℕ} (p : Fin M → ℂ) (θ : Fin df → ℝ)
    (v : Fin df → Fin M) : ℂ :=
  ∑ l : Fin df, p (v l) * Complex.exp ((θ l : ℂ) * Complex.I)

/-- Definitional unfolding of `superimposedSumPoint`. -/
theorem superimposedSumPoint_def {M df : ℕ} (p : Fin M → ℂ) (θ : Fin df → ℝ)
    (v : Fin df → Fin M) :
    superimposedSumPoint p θ v =
      ∑ l : Fin df, p (v l) * Complex.exp ((θ l : ℂ) * Complex.I) := by
  rfl

/-- Minimum element-wise I/Q squared distance `τ_{min}` over distinct superimposed constellation
tuples `v ≠ v'` (Eq. (52)). -/
def superimposedMinElemDist {M df : ℕ} (p : Fin M → ℂ) (θ : Fin df → ℝ) : ℝ :=
  if h : (Finset.univ.offDiag : Finset ((Fin df → Fin M) × (Fin df → Fin M))).Nonempty then
    Finset.inf' Finset.univ.offDiag h fun q ↦
      min ((superimposedSumPoint p θ q.1 - superimposedSumPoint p θ q.2).re ^ 2)
          ((superimposedSumPoint p θ q.1 - superimposedSumPoint p θ q.2).im ^ 2)
  else
    0

/-- `superimposedMinElemDist` is always nonnegative. -/
theorem superimposedMinElemDist_nonneg {M df : ℕ} (p : Fin M → ℂ) (θ : Fin df → ℝ) :
    0 ≤ superimposedMinElemDist p θ := by
  unfold superimposedMinElemDist
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro q _
    exact le_min (sq_nonneg _) (sq_nonneg _)
  · exact le_rfl

/-- Any distinct pair `v₁ ≠ v₂` bounds `superimposedMinElemDist p θ` from above. -/
theorem superimposedMinElemDist_le {M df : ℕ} (p : Fin M → ℂ) (θ : Fin df → ℝ)
    {v₁ v₂ : Fin df → Fin M} (hv : v₁ ≠ v₂) :
    superimposedMinElemDist p θ ≤
      min ((superimposedSumPoint p θ v₁ - superimposedSumPoint p θ v₂).re ^ 2)
          ((superimposedSumPoint p θ v₁ - superimposedSumPoint p θ v₂).im ^ 2) := by
  have hmem : (v₁, v₂) ∈ (Finset.univ.offDiag :
      Finset ((Fin df → Fin M) × (Fin df → Fin M))) := by
    simp [hv]
  have hne : (Finset.univ.offDiag :
      Finset ((Fin df → Fin M) × (Fin df → Fin M))).Nonempty := ⟨(v₁, v₂), hmem⟩
  unfold superimposedMinElemDist
  split_ifs
  exact Finset.inf'_le _ hmem

/-- Lower-bound criterion for `superimposedMinElemDist p θ`. -/
theorem le_superimposedMinElemDist {M df : ℕ} (p : Fin M → ℂ) (θ : Fin df → ℝ) {r : ℝ}
    (hne : ∃ v₁ v₂ : Fin df → Fin M, v₁ ≠ v₂)
    (hr : ∀ v₁ v₂ : Fin df → Fin M, v₁ ≠ v₂ →
      r ≤ min ((superimposedSumPoint p θ v₁ - superimposedSumPoint p θ v₂).re ^ 2)
              ((superimposedSumPoint p θ v₁ - superimposedSumPoint p θ v₂).im ^ 2)) :
    r ≤ superimposedMinElemDist p θ := by
  rcases hne with ⟨v₁, v₂, hv⟩
  have hne' : (Finset.univ.offDiag :
      Finset ((Fin df → Fin M) × (Fin df → Fin M))).Nonempty := ⟨(v₁, v₂), by simp [hv]⟩
  unfold superimposedMinElemDist
  split_ifs
  rw [Finset.le_inf'_iff]
  intro q hq
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq
  exact hr q.1 q.2 hq

/-- Scaled integer `(re * 10^4, im * 10^4)` table for Appendix A codebook `AMI-CB1`. -/
@[expose] def amiCB1Int (j : Fin 6) (m : Fin 4) (n : Fin 2) : ℤ × ℤ :=
  match j, m with
  | 0, 0 => if n = 0 then (432, -7904) else (-5417, -2827)
  | 0, 1 => if n = 0 then (-1541, -3106) else (5097, 7873)
  | 0, 2 => if n = 0 then (1541, 3106) else (-5097, -7873)
  | 0, 3 => if n = 0 then (-432, 7904) else (5417, 2827)
  | 1, 0 => if n = 0 then (3884, -4718) else (432, -7904)
  | 1, 1 => if n = 0 then (-8755, 3364) else (-1541, -3106)
  | 1, 2 => if n = 0 then (8755, -3364) else (1541, 3106)
  | 1, 3 => if n = 0 then (-3884, 4718) else (-432, 7904)
  | 2, 0 => if n = 0 then (-5853, -5329) else (3884, -4718)
  | 2, 1 => if n = 0 then (-3382, -768) else (-8755, 3364)
  | 2, 2 => if n = 0 then (3382, 768) else (8755, -3364)
  | 2, 3 => if n = 0 then (5853, 5329) else (-3884, 4718)
  | 3, 0 => if n = 0 then (-5417, -2827) else (432, -7904)
  | 3, 1 => if n = 0 then (5097, 7873) else (-1541, -3106)
  | 3, 2 => if n = 0 then (-5097, -7873) else (1541, 3106)
  | 3, 3 => if n = 0 then (5417, 2827) else (-432, 7904)
  | 4, 0 => if n = 0 then (432, -7904) else (3884, -4718)
  | 4, 1 => if n = 0 then (-1541, -3106) else (-8755, 3364)
  | 4, 2 => if n = 0 then (1541, 3106) else (8755, -3364)
  | 4, 3 => if n = 0 then (-432, 7904) else (-3884, 4718)
  | 5, 0 => if n = 0 then (-5417, -2827) else (6422, -4628)
  | 5, 1 => if n = 0 then (5097, 7873) else (1449, -3150)
  | 5, 2 => if n = 0 then (-5097, -7873) else (-1449, 3150)
  | 5, 3 => if n = 0 then (5417, 2827) else (-6422, 4628)

/-- Convert a scaled `10^{-4}` integer pair `(a, b)` into the complex number `(a + b i) / 10^4`. -/
def intPairToComplex (z : ℤ × ℤ) : ℂ :=
  ⟨(z.1 : ℝ) / 10000, (z.2 : ℝ) / 10000⟩

/-- Real part of `intPairToComplex`. -/
@[simp]
theorem intPairToComplex_re (z : ℤ × ℤ) : (intPairToComplex z).re = (z.1 : ℝ) / 10000 := by
  rfl

/-- Imaginary part of `intPairToComplex`. -/
@[simp]
theorem intPairToComplex_im (z : ℤ × ℤ) : (intPairToComplex z).im = (z.2 : ℝ) / 10000 := by
  rfl

private theorem intPairToComplex_add (a b : ℤ × ℤ) :
    intPairToComplex (a.1 + b.1, a.2 + b.2) = intPairToComplex a + intPairToComplex b := by
  apply Complex.ext <;> simp [intPairToComplex, add_div]

private theorem intPairToComplex_inj : Function.Injective intPairToComplex := by
  intro a b h
  have hre : ((a.1 : ℝ) / 10000) = ((b.1 : ℝ) / 10000) := congrArg Complex.re h
  have him : ((a.2 : ℝ) / 10000) = ((b.2 : ℝ) / 10000) := congrArg Complex.im h
  have h1 : a.1 = b.1 := Int.cast_injective (α := ℝ) (by linarith)
  have h2 : a.2 = b.2 := Int.cast_injective (α := ℝ) (by linarith)
  exact Prod.ext h1 h2

/-- Proposed `(4 × 6)` `4`-ary codebook `AMI-CB1` from `Appendix A` (`main.tex:1598-1665`). -/
def amiCB1Codebook : ScmaCodebookSystem 4 6 2 4 where
  graph := factorGraph4x6
  userCode j m n := intPairToComplex (amiCB1Int j m n)

/-- Entrywise compact codeword of `amiCB1Codebook`. -/
@[simp]
theorem amiCB1Codebook_userCode_apply (j : Fin 6) (m : Fin 4) (n : Fin 2) :
    amiCB1Codebook.userCode j m n = intPairToComplex (amiCB1Int j m n) := by
  rfl

/-- Underlying factor graph of `amiCB1Codebook` is `factorGraph4x6`. -/
@[simp]
theorem amiCB1Codebook_graph : amiCB1Codebook.graph = factorGraph4x6 := by
  rfl

/-- Big-endian `2`-bit labels `00, 01, 10, 11` for `M = 4` (`Appendix A`, `main.tex:1517`). -/
def amiCB1BitLabel (m : Fin 4) (i : Fin 2) : Bool :=
  if i = 0 then m.val.testBit 1 else m.val.testBit 0

/-- `amiCB1BitLabel` is injective on `Fin 4`. -/
theorem amiCB1BitLabel_injective : Function.Injective amiCB1BitLabel := by
  intro m₁ m₂ h
  fin_cases m₁ <;> fin_cases m₂ <;> first | rfl | exact absurd (congr_fun h 0) (by decide) |
    exact absurd (congr_fun h 1) (by decide)

/-- Bit-labeled `AMI-CB1` codebook system (`Appendix A`). -/
def amiCB1BitCodebook : BitCodebookSystem 4 6 2 4 2 where
  toScmaCodebookSystem := amiCB1Codebook
  label _ m := amiCB1BitLabel m

/-- Centrosymmetry of `amiCB1Codebook` between codeword `3` (`11`) and codeword `0` (`00`). -/
theorem amiCB1Codebook_userCode_symm_03 (j : Fin 6) (n : Fin 2) :
    amiCB1Codebook.userCode j 3 n = -amiCB1Codebook.userCode j 0 n := by
  fin_cases j <;> fin_cases n <;>
    simp only [amiCB1Codebook, intPairToComplex, amiCB1Int] <;> apply Complex.ext <;> norm_num

/-- Centrosymmetry of `amiCB1Codebook` between codeword `2` (`10`) and codeword `1` (`01`). -/
theorem amiCB1Codebook_userCode_symm_12 (j : Fin 6) (n : Fin 2) :
    amiCB1Codebook.userCode j 2 n = -amiCB1Codebook.userCode j 1 n := by
  fin_cases j <;> fin_cases n <;>
    simp only [amiCB1Codebook, intPairToComplex, amiCB1Int] <;> apply Complex.ext <;> norm_num

/-- Every single user in `amiCB1Codebook` has distinct points on every active dimension and
strictly positive squared Euclidean codeword distance for distinct messages `m₁ ≠ m₂`. -/
theorem amiCB1Codebook_userCode_pairwise_pos (j : Fin 6) {m₁ m₂ : Fin 4} (hm : m₁ ≠ m₂) :
    0 < ∑ n : Fin 2, ‖amiCB1Codebook.userCode j m₁ n - amiCB1Codebook.userCode j m₂ n‖ ^ 2 := by
  have hne0 : amiCB1Codebook.userCode j m₁ 0 ≠ amiCB1Codebook.userCode j m₂ 0 := by
    intro h
    have hint : amiCB1Int j m₁ 0 = amiCB1Int j m₂ 0 := intPairToComplex_inj h
    clear h
    revert j m₁ m₂ hm hint
    decide
  rw [Fin.sum_univ_two]
  have hpos0 : 0 < ‖amiCB1Codebook.userCode j m₁ 0 - amiCB1Codebook.userCode j m₂ 0‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne0))
  linarith [sq_nonneg ‖amiCB1Codebook.userCode j m₁ 1 - amiCB1Codebook.userCode j m₂ 1‖]

private def res0IntSum (t : Fin 4 × Fin 4 × Fin 4) : ℤ × ℤ :=
  let a := amiCB1Int 1 t.1 0
  let b := amiCB1Int 2 t.2.1 0
  let c := amiCB1Int 4 t.2.2 0
  (a.1 + b.1 + c.1, a.2 + b.2 + c.2)

private def res1IntSum (t : Fin 4 × Fin 4 × Fin 4) : ℤ × ℤ :=
  let a := amiCB1Int 0 t.1 0
  let b := amiCB1Int 2 t.2.1 1
  let c := amiCB1Int 5 t.2.2 0
  (a.1 + b.1 + c.1, a.2 + b.2 + c.2)

private def res2IntSum (t : Fin 4 × Fin 4 × Fin 4) : ℤ × ℤ :=
  let a := amiCB1Int 1 t.1 1
  let b := amiCB1Int 3 t.2.1 0
  let c := amiCB1Int 5 t.2.2 1
  (a.1 + b.1 + c.1, a.2 + b.2 + c.2)

private theorem res0IntSum_inj : Function.Injective res0IntSum := by
  decide

private theorem res1IntSum_inj : Function.Injective res1IntSum := by
  decide

private theorem res2IntSum_inj : Function.Injective res2IntSum := by
  decide

/-- The multiuser superimposed complex mapping `amiCB1Codebook.superimposedComplex` is injective
across all `4^6 = 4096` message tuples. -/
theorem amiCB1Codebook_superimposedComplex_injective :
    Function.Injective amiCB1Codebook.superimposedComplex := by
  intro m₁ m₂ h
  have hk0 : amiCB1Codebook.superimposedComplex m₁ 0 = amiCB1Codebook.superimposedComplex m₂ 0 :=
    congr_fun h 0
  have hk1 : amiCB1Codebook.superimposedComplex m₁ 1 = amiCB1Codebook.superimposedComplex m₂ 1 :=
    congr_fun h 1
  have hk2 : amiCB1Codebook.superimposedComplex m₁ 2 = amiCB1Codebook.superimposedComplex m₂ 2 :=
    congr_fun h 2
  have hsum0 : ∀ m : Fin 6 → Fin 4,
      amiCB1Codebook.superimposedComplex m 0 =
        intPairToComplex (res0IntSum (m 1, m 2, m 4)) := by
    intro m
    rw [ScmaCodebookSystem.superimposedComplex_apply_eq_sum_resourceUsers]
    have hset : amiCB1Codebook.graph.resourceUsers 0 = {1, 2, 4} := by
      ext j; fin_cases j <;> simp [Fin.exists_fin_two]
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have s1 : amiCB1Codebook.sparseCodeword 1 (m 1) 0 = amiCB1Codebook.userCode 1 (m 1) 0 := by
      rw [show (0 : Fin 4) = amiCB1Codebook.graph.supp 1 0 by simp [amiCB1Codebook],
        ScmaCodebookSystem.sparseCodeword_supp]
    have s2 : amiCB1Codebook.sparseCodeword 2 (m 2) 0 = amiCB1Codebook.userCode 2 (m 2) 0 := by
      rw [show (0 : Fin 4) = amiCB1Codebook.graph.supp 2 0 by simp [amiCB1Codebook],
        ScmaCodebookSystem.sparseCodeword_supp]
    have s4 : amiCB1Codebook.sparseCodeword 4 (m 4) 0 = amiCB1Codebook.userCode 4 (m 4) 0 := by
      rw [show (0 : Fin 4) = amiCB1Codebook.graph.supp 4 0 by simp [amiCB1Codebook],
        ScmaCodebookSystem.sparseCodeword_supp]
    rw [s1, s2, s4]
    simp only [amiCB1Codebook, res0IntSum]
    rw [← add_assoc, ← intPairToComplex_add, ← intPairToComplex_add]
  have hsum1 : ∀ m : Fin 6 → Fin 4,
      amiCB1Codebook.superimposedComplex m 1 =
        intPairToComplex (res1IntSum (m 0, m 2, m 5)) := by
    intro m
    rw [ScmaCodebookSystem.superimposedComplex_apply_eq_sum_resourceUsers]
    have hset : amiCB1Codebook.graph.resourceUsers 1 = {0, 2, 5} := by
      ext j; fin_cases j <;> simp [Fin.exists_fin_two]
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have s0 : amiCB1Codebook.sparseCodeword 0 (m 0) 1 = amiCB1Codebook.userCode 0 (m 0) 0 := by
      rw [show (1 : Fin 4) = amiCB1Codebook.graph.supp 0 0 by simp [amiCB1Codebook],
        ScmaCodebookSystem.sparseCodeword_supp]
    have s2 : amiCB1Codebook.sparseCodeword 2 (m 2) 1 = amiCB1Codebook.userCode 2 (m 2) 1 := by
      rw [show (1 : Fin 4) = amiCB1Codebook.graph.supp 2 1 by simp [amiCB1Codebook],
        ScmaCodebookSystem.sparseCodeword_supp]
    have s5 : amiCB1Codebook.sparseCodeword 5 (m 5) 1 = amiCB1Codebook.userCode 5 (m 5) 0 := by
      rw [show (1 : Fin 4) = amiCB1Codebook.graph.supp 5 0 by simp [amiCB1Codebook],
        ScmaCodebookSystem.sparseCodeword_supp]
    rw [s0, s2, s5]
    simp only [amiCB1Codebook, res1IntSum]
    rw [← add_assoc, ← intPairToComplex_add, ← intPairToComplex_add]
  have hsum2 : ∀ m : Fin 6 → Fin 4,
      amiCB1Codebook.superimposedComplex m 2 =
        intPairToComplex (res2IntSum (m 1, m 3, m 5)) := by
    intro m
    rw [ScmaCodebookSystem.superimposedComplex_apply_eq_sum_resourceUsers]
    have hset : amiCB1Codebook.graph.resourceUsers 2 = {1, 3, 5} := by
      ext j; fin_cases j <;> simp [Fin.exists_fin_two]
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have s1 : amiCB1Codebook.sparseCodeword 1 (m 1) 2 = amiCB1Codebook.userCode 1 (m 1) 1 := by
      rw [show (2 : Fin 4) = amiCB1Codebook.graph.supp 1 1 by simp [amiCB1Codebook],
        ScmaCodebookSystem.sparseCodeword_supp]
    have s3 : amiCB1Codebook.sparseCodeword 3 (m 3) 2 = amiCB1Codebook.userCode 3 (m 3) 0 := by
      rw [show (2 : Fin 4) = amiCB1Codebook.graph.supp 3 0 by simp [amiCB1Codebook],
        ScmaCodebookSystem.sparseCodeword_supp]
    have s5 : amiCB1Codebook.sparseCodeword 5 (m 5) 2 = amiCB1Codebook.userCode 5 (m 5) 1 := by
      rw [show (2 : Fin 4) = amiCB1Codebook.graph.supp 5 1 by simp [amiCB1Codebook],
        ScmaCodebookSystem.sparseCodeword_supp]
    rw [s1, s3, s5]
    simp only [amiCB1Codebook, res2IntSum]
    rw [← add_assoc, ← intPairToComplex_add, ← intPairToComplex_add]
  rw [hsum0, hsum0] at hk0
  rw [hsum1, hsum1] at hk1
  rw [hsum2, hsum2] at hk2
  have ht0 := res0IntSum_inj (intPairToComplex_inj hk0)
  have ht1 := res1IntSum_inj (intPairToComplex_inj hk1)
  have ht2 := res2IntSum_inj (intPairToComplex_inj hk2)
  funext j
  fin_cases j
  · exact (Prod.mk.inj ht1).1
  · exact (Prod.mk.inj ht0).1
  · exact (Prod.mk.inj (Prod.mk.inj ht0).2).1
  · exact (Prod.mk.inj (Prod.mk.inj ht2).2).1
  · exact (Prod.mk.inj (Prod.mk.inj ht0).2).2
  · exact (Prod.mk.inj (Prod.mk.inj ht2).2).2

/-- Every pair of distinct multiuser messages `m₁ ≠ m₂` in `amiCB1Codebook` has strictly positive
squared I/Q Euclidean distance. -/
theorem amiCB1Codebook_superimposed_pairwise_pos {m₁ m₂ : Fin 6 → Fin 4} (hm : m₁ ≠ m₂) :
    0 < ∑ p : Fin 4 × Bool, (amiCB1Codebook.iqVec m₁ p - amiCB1Codebook.iqVec m₂ p) ^ 2 := by
  rw [amiCB1Codebook.sum_sq_sub_iqVec]
  have hne : amiCB1Codebook.superimposedComplex m₁ ≠ amiCB1Codebook.superimposedComplex m₂ :=
    fun h ↦ hm (amiCB1Codebook_superimposedComplex_injective h)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hkpos : 0 < ‖amiCB1Codebook.superimposedComplex m₁ k -
      amiCB1Codebook.superimposedComplex m₂ k‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hk))
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k, Finset.mem_univ k, hkpos⟩

end Papers.arxiv_2308_13330
