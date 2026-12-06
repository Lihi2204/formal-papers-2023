module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Viktor Linders, Mark Carpenter, and
Jan Nordström, "A superconvergent stencil-adaptive SBP-SAT finite difference scheme",
arXiv:2307.14034 (v1), https://arxiv.org/abs/2307.14034. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2307_14034.Stability

import Mathlib.Algebra.Order.Star.Real

/-!
# SBP(4,2) Diagonal Norm, 14-Parameter Stiffness Family, and Rank-Deficient Design Matrix

Formalization of uniform grids, the SBP(4,2) diagonal norm matrix `P`, the 14-parameter
skew-symmetric interior stiffness matrix family `Q(w)`, the linear least-squares rearrangement
`Q(w) u - P v = A(u) w - b(u, v)`, universal rank deficiency of `A(u) ∈ ℝ^{(N+1) × 14}`, and
explicit row-by-row stencil evaluation for `7 ≤ N`.

## Main declarations

- `Papers.arxiv_2307_14034`:
  - `uniformGrid`, `uniformGrid_def`, `uniformGrid_apply`, `uniformGrid_last_sub_zero`,
    `isClosedGrid_uniformGrid`, `gridSq`, `gridSq_def`, `gridSq_apply`.
  - `sbp42DiagWeights`, `sbp42DiagWeights_pos`, `sbp42NormMatrix`, `sbp42NormMatrix_posDef`,
    `sbp42NormMatrix_isSymm`, `one_dotProduct_sbp42NormMatrix_one`.
  - `sbp42UpperEntry`, `sbp42StiffnessMatrix`, `sbp42StiffnessMatrix_add_transpose`,
    `isSBPOperator_sbp42`, `isDiagSBPOperator_sbp42`.
  - `sbp42LinearPart`, `sbp42DesignMatrix`, `sbp42RhsVec`, `sbp42DesignMatrix_mulVec`,
    `sbp42StiffnessMatrix_mulVec_sub_eq`, `norm_sbp42Residual_eq`,
    `exists_ne_zero_sbp42DesignMatrix_mulVec_eq_zero`, `rank_sbp42DesignMatrix_lt`.
  - `sbp42StiffnessMatrix_mulVec_zero`, `sbp42StiffnessMatrix_mulVec_one_idx`,
    `sbp42StiffnessMatrix_mulVec_two`, `sbp42StiffnessMatrix_mulVec_three`,
    `sbp42StiffnessMatrix_mulVec_sub_three`, `sbp42StiffnessMatrix_mulVec_sub_two`,
    `sbp42StiffnessMatrix_mulVec_sub_one`, `sbp42StiffnessMatrix_mulVec_last`,
    `sbp42StiffnessMatrix_mulVec_interior`, `sbp42StiffnessMatrix_mulVec_apply`.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2307.14034v1`):
  - **Section 3 (lines 157–170)**: `sbp42DiagWeights`, `sbp42NormMatrix`, `sbp42UpperEntry`,
    `sbp42StiffnessMatrix`, `sbp42StiffnessMatrix_add_transpose`, `isSBPOperator_sbp42`.
  - **Section 3 (line 183)**: `sbp42DesignMatrix`, `sbp42RhsVec`,
    `sbp42StiffnessMatrix_mulVec_sub_eq`, `exists_ne_zero_sbp42DesignMatrix_mulVec_eq_zero`,
    `rank_sbp42DesignMatrix_lt` (rank deficiency of `A(u) ∈ ℝ^{(N+1) × 14}` for every `u`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_14034

open NumericalAnalysis.SummationByParts
open Matrix
open scoped Matrix

/-! ### Private Finset Summation Helpers -/

private lemma fin_mk_ne {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  Fin.ne_of_val_ne h

private lemma sum_four_finset {α : Type*} [DecidableEq α] (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (f : α → ℝ) :
    ∑ x ∈ ({a, b, c, d} : Finset α), f x = f a + f b + f c + f d := by
  have ha : a ∉ ({b, c, d} : Finset α) := by simp [hab, hac, had]
  have hb : b ∉ ({c, d} : Finset α) := by simp [hbc, hbd]
  have hc : c ∉ ({d} : Finset α) := by simp [hcd]
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc, Finset.sum_singleton]
  ring

private lemma sum_five_finset {α : Type*} [DecidableEq α] (a b c d e : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) (f : α → ℝ) :
    ∑ x ∈ ({a, b, c, d, e} : Finset α), f x = f a + f b + f c + f d + f e := by
  have ha : a ∉ ({b, c, d, e} : Finset α) := by simp [hab, hac, had, hae]
  rw [Finset.sum_insert ha, sum_four_finset b c d e hbc hbd hbe hcd hce hde]
  ring

private lemma sum_six_finset {α : Type*} [DecidableEq α] (a b c d e g : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hag : a ≠ g)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbg : b ≠ g)
    (hcd : c ≠ d) (hce : c ≠ e) (hcg : c ≠ g)
    (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g) (f : α → ℝ) :
    ∑ x ∈ ({a, b, c, d, e, g} : Finset α), f x = f a + f b + f c + f d + f e + f g := by
  have ha : a ∉ ({b, c, d, e, g} : Finset α) := by simp [hab, hac, had, hae, hag]
  rw [Finset.sum_insert ha, sum_five_finset b c d e g hbc hbd hbe hbg hcd hce hcg hde hdg heg]
  ring

/-! ### 1. Uniform Grids and Quadratic Grid Vectors -/

section UniformGrid

/-- Uniform grid `x_i = x₀ + i * dx` on `N + 1` nodes. -/
@[nolint defsWithUnderscore]
def uniformGrid (N : ℕ) (x₀ dx : ℝ) : Fin (N + 1) → ℝ :=
  fun i ↦ x₀ + (i.1 : ℝ) * dx

theorem uniformGrid_def (N : ℕ) (x₀ dx : ℝ) :
    uniformGrid N x₀ dx = fun i ↦ x₀ + (i.1 : ℝ) * dx := by rfl

@[simp, grind =]
theorem uniformGrid_apply (N : ℕ) (x₀ dx : ℝ) (i : Fin (N + 1)) :
    uniformGrid N x₀ dx i = x₀ + (i.1 : ℝ) * dx := by rfl

/-- Total span `x_N - x_0 = N * dx` of a uniform grid on `N + 1` nodes. -/
theorem uniformGrid_last_sub_zero (N : ℕ) (x₀ dx : ℝ) :
    uniformGrid N x₀ dx (Fin.last N) - uniformGrid N x₀ dx 0 = (N : ℝ) * dx := by
  simp [uniformGrid_apply]

/-- For `1 ≤ N` and `0 < dx`, `uniformGrid N x₀ dx` is a closed grid on `[x₀, x₀ + N * dx]`. -/
theorem isClosedGrid_uniformGrid {N : ℕ} (hN : 1 ≤ N) {x₀ dx : ℝ} (hdx : 0 < dx) :
    IsClosedGrid x₀ (x₀ + (N : ℝ) * dx) (uniformGrid N x₀ dx) := by
  rw [isClosedGrid_iff]
  refine ⟨by omega, fun i j hij ↦ ?_, by simp, by simp⟩
  simp only [uniformGrid_apply]
  have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
  nlinarith

/-- Pointwise square vector `x^2` on `Fin (N + 1)`. -/
@[nolint defsWithUnderscore]
def gridSq {N : ℕ} (x : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun i ↦ (x i) ^ 2

theorem gridSq_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    gridSq x = fun i ↦ (x i) ^ 2 := by rfl

@[simp, grind =]
theorem gridSq_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    gridSq x i = (x i) ^ 2 := by rfl

end UniformGrid

/-! ### 2. SBP(4,2) Diagonal Norm Matrix and 14-Parameter Stiffness Family -/

section SBP42Structure

/-- Diagonal norm weights `dx * (17/48, 59/48, 43/48, 49/48, 1, ..., 1, 49/48, 43/48, 59/48, 17/48)`
for the SBP(4,2) operator on `N + 1` nodes. -/
@[nolint defsWithUnderscore]
noncomputable def sbp42DiagWeights (N : ℕ) (dx : ℝ) : Fin (N + 1) → ℝ :=
  fun i ↦
    if i.1 = 0 then 17 / 48 * dx
    else if i.1 = 1 then 59 / 48 * dx
    else if i.1 = 2 then 43 / 48 * dx
    else if i.1 = 3 then 49 / 48 * dx
    else if i.1 = N then 17 / 48 * dx
    else if i.1 + 1 = N then 59 / 48 * dx
    else if i.1 + 2 = N then 43 / 48 * dx
    else if i.1 + 3 = N then 49 / 48 * dx
    else dx

theorem sbp42DiagWeights_def (N : ℕ) (dx : ℝ) :
    sbp42DiagWeights N dx = fun i : Fin (N + 1) ↦
      if i.1 = 0 then 17 / 48 * dx
      else if i.1 = 1 then 59 / 48 * dx
      else if i.1 = 2 then 43 / 48 * dx
      else if i.1 = 3 then 49 / 48 * dx
      else if i.1 = N then 17 / 48 * dx
      else if i.1 + 1 = N then 59 / 48 * dx
      else if i.1 + 2 = N then 43 / 48 * dx
      else if i.1 + 3 = N then 49 / 48 * dx
      else dx := by rfl

/-- Positivity of all SBP(4,2) diagonal norm weights whenever `0 < dx`. -/
theorem sbp42DiagWeights_pos (N : ℕ) {dx : ℝ} (hdx : 0 < dx) (i : Fin (N + 1)) :
    0 < sbp42DiagWeights N dx i := by
  simp only [sbp42DiagWeights_def]
  split_ifs <;> positivity

/-- Diagonal norm matrix `P = dx * diag(p₀, p₁, p₂, p₃, 1, ..., 1, p₃, p₂, p₁, p₀)` of SBP(4,2). -/
@[nolint defsWithUnderscore]
noncomputable def sbp42NormMatrix (N : ℕ) (dx : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (sbp42DiagWeights N dx)

theorem sbp42NormMatrix_def (N : ℕ) (dx : ℝ) :
    sbp42NormMatrix N dx = Matrix.diagonal (sbp42DiagWeights N dx) := by rfl

/-- `sbp42NormMatrix N dx` is symmetric for every `N` and `dx`. -/
theorem sbp42NormMatrix_isSymm (N : ℕ) (dx : ℝ) :
    (sbp42NormMatrix N dx).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `sbp42NormMatrix N dx` is symmetric positive definite whenever `0 < dx`. -/
theorem sbp42NormMatrix_posDef (N : ℕ) {dx : ℝ} (hdx : 0 < dx) :
    (sbp42NormMatrix N dx).PosDef :=
  Matrix.posDef_diagonal_iff.mpr (sbp42DiagWeights_pos N hdx)

private lemma sbp42DiagWeights_left {N : ℕ} (hN : 7 ≤ N) (dx : ℝ) (k : ℕ) (hk : k ≤ 3) :
    sbp42DiagWeights N dx ⟨k, by omega⟩ =
      if k = 0 then 17 / 48 * dx
      else if k = 1 then 59 / 48 * dx
      else if k = 2 then 43 / 48 * dx
      else 49 / 48 * dx := by
  simp only [sbp42DiagWeights_def]
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h1 : k = 1
    · simp [h1]
    · by_cases h2 : k = 2
      · simp [h2]
      · have h3 : k = 3 := by omega
        simp [h3]

private lemma sbp42DiagWeights_right {N : ℕ} (hN : 7 ≤ N) (dx : ℝ) (k : ℕ) (hk : k ≤ 3) :
    sbp42DiagWeights N dx ⟨N - k, by omega⟩ =
      if k = 0 then 17 / 48 * dx
      else if k = 1 then 59 / 48 * dx
      else if k = 2 then 43 / 48 * dx
      else 49 / 48 * dx := by
  simp only [sbp42DiagWeights_def]
  have hgt3 : ¬ N - k = 0 ∧ ¬ N - k = 1 ∧ ¬ N - k = 2 ∧ ¬ N - k = 3 := by omega
  simp only [hgt3.1, hgt3.2.1, hgt3.2.2.1, hgt3.2.2.2, ↓reduceIte]
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h1 : k = 1
    · have hne : ¬ N - 1 = N := by omega
      have heq : N - 1 + 1 = N := by omega
      simp [h1, hne, heq]
    · by_cases h2 : k = 2
      · have hne0 : ¬ N - 2 = N := by omega
        have hne1 : ¬ N - 2 + 1 = N := by omega
        have heq : N - 2 + 2 = N := by omega
        simp [h2, hne0, hne1, heq]
      · have h3 : k = 3 := by omega
        have hne0 : ¬ N - 3 = N := by omega
        have hne1 : ¬ N - 3 + 1 = N := by omega
        have hne2 : ¬ N - 3 + 2 = N := by omega
        have heq : N - 3 + 3 = N := by omega
        simp [h3, hne0, hne1, hne2, heq]

/-- Total quadrature weight sum `1ᵀ P 1 = N * dx` for `7 ≤ N`. -/
theorem one_dotProduct_sbp42NormMatrix_one {N : ℕ} (hN : 7 ≤ N) (dx : ℝ) :
    (1 : Fin (N + 1) → ℝ) ⬝ᵥ (sbp42NormMatrix N dx *ᵥ 1) = (N : ℝ) * dx := by
  simp only [sbp42NormMatrix_def, dotProduct, Matrix.mulVec_diagonal, Pi.one_apply, one_mul,
    mul_one]
  let L : Finset (Fin (N + 1)) := Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 ≤ 3)
  let M : Finset (Fin (N + 1)) :=
    Finset.univ.filter (fun i : Fin (N + 1) ↦ 4 ≤ i.1 ∧ i.1 ≤ N - 4)
  let R : Finset (Fin (N + 1)) := Finset.univ.filter (fun i : Fin (N + 1) ↦ N - 3 ≤ i.1)
  have hsplit :
      ∑ i : Fin (N + 1), sbp42DiagWeights N dx i =
        (∑ i ∈ L, sbp42DiagWeights N dx i) +
        (∑ i ∈ M, sbp42DiagWeights N dx i) +
        (∑ i ∈ R, sbp42DiagWeights N dx i) := by
    rw [add_assoc, ← Finset.sum_union, ← Finset.sum_union]
    · congr 1
      ext ⟨iv, hiv⟩
      dsimp only [L, M, R]
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    · dsimp only [L, M, R]
      rw [Finset.disjoint_union_right]
      refine ⟨?_, ?_⟩ <;>
        · rw [Finset.disjoint_filter]
          intro i _ h1 h2
          omega
    · dsimp only [M, R]
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      omega
  have hLeft : ∑ i ∈ L, sbp42DiagWeights N dx i = 7 / 2 * dx := by
    have hset : L = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
      ext ⟨iv, hiv⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset, sum_four_finset _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      sbp42DiagWeights_left hN dx 0 (by omega), sbp42DiagWeights_left hN dx 1 (by omega),
      sbp42DiagWeights_left hN dx 2 (by omega), sbp42DiagWeights_left hN dx 3 (by omega)]
    norm_num
    ring
  have hRight : ∑ i ∈ R, sbp42DiagWeights N dx i = 7 / 2 * dx := by
    have hset :
        R = {⟨N - 3, by omega⟩, ⟨N - 2, by omega⟩, ⟨N - 1, by omega⟩, ⟨N - 0, by omega⟩} := by
      ext ⟨iv, hiv⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset,
      sum_four_finset _ _ _ _
        (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
        (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)),
      sbp42DiagWeights_right hN dx 3 (by omega), sbp42DiagWeights_right hN dx 2 (by omega),
      sbp42DiagWeights_right hN dx 1 (by omega), sbp42DiagWeights_right hN dx 0 (by omega)]
    norm_num
    ring
  have hMid : ∑ i ∈ M, sbp42DiagWeights N dx i = ((N - 7 : ℕ) : ℝ) * dx := by
    have hconst : ∀ i ∈ M, sbp42DiagWeights N dx i = dx := by
      intro i hi
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [sbp42DiagWeights_def]
      split_ifs <;> first | omega | rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : M.card = N - 7 := by
      let f : Fin (N - 7) → Fin (N + 1) := fun k ↦ ⟨k.1 + 4, by omega⟩
      have hf : Function.Injective f := fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp [f] at this; omega)
      have himg : M = Finset.univ.image f := by
        ext ⟨iv, hiv⟩
        simp only [M, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Fin.ext_iff]
        refine ⟨fun hi ↦ ⟨⟨iv - 4, by omega⟩, by dsimp; omega⟩, ?_⟩
        rintro ⟨⟨kv, hkv⟩, hki⟩
        dsimp at hki
        omega
      rw [himg, Finset.card_image_of_injective _ hf, Finset.card_fin]
    rw [hcard]
  rw [hsplit, hLeft, hMid, hRight]
  have hcast : ((N - 7 : ℕ) : ℝ) = (N : ℝ) - 7 := Nat.cast_sub hN
  rw [hcast]
  ring

/-- Strictly upper-triangular `(i, j)` coefficient (`i < j`) of the 14-parameter SBP(4,2)
stiffness matrix `Q(w)` on `N + 1` nodes:
- `w 0 .. w 5`: left boundary `(q_{0,1}, q_{0,2}, q_{1,2}, q_{0,3}, q_{1,3}, q_{2,3})`,
- `w 6, w 7`: interior stencil coefficients `(a_1, a_2)`,
- `w 8 .. w 13`: right boundary
  `(q^R_{0,1}, q^R_{0,2}, q^R_{1,2}, q^R_{0,3}, q^R_{1,3}, q^R_{2,3})`. -/
@[nolint defsWithUnderscore]
noncomputable def sbp42UpperEntry (N : ℕ) (w : Fin 14 → ℝ) (i j : ℕ) : ℝ :=
  if j ≤ 3 then
    if i = 0 ∧ j = 1 then w 0
    else if i = 0 ∧ j = 2 then w 1
    else if i = 1 ∧ j = 2 then w 2
    else if i = 0 ∧ j = 3 then w 3
    else if i = 1 ∧ j = 3 then w 4
    else if i = 2 ∧ j = 3 then w 5
    else 0
  else if N - 3 ≤ i then
    if i + 1 = N ∧ j = N then w 8
    else if i + 2 = N ∧ j = N then w 9
    else if i + 2 = N ∧ j + 1 = N then w 10
    else if i + 3 = N ∧ j = N then w 11
    else if i + 3 = N ∧ j + 1 = N then w 12
    else if i + 3 = N ∧ j + 2 = N then w 13
    else 0
  else if j = i + 1 then w 6
  else if j = i + 2 then w 7
  else 0

theorem sbp42UpperEntry_def (N : ℕ) (w : Fin 14 → ℝ) (i j : ℕ) :
    sbp42UpperEntry N w i j =
      if j ≤ 3 then
        if i = 0 ∧ j = 1 then w 0
        else if i = 0 ∧ j = 2 then w 1
        else if i = 1 ∧ j = 2 then w 2
        else if i = 0 ∧ j = 3 then w 3
        else if i = 1 ∧ j = 3 then w 4
        else if i = 2 ∧ j = 3 then w 5
        else 0
      else if N - 3 ≤ i then
        if i + 1 = N ∧ j = N then w 8
        else if i + 2 = N ∧ j = N then w 9
        else if i + 2 = N ∧ j + 1 = N then w 10
        else if i + 3 = N ∧ j = N then w 11
        else if i + 3 = N ∧ j + 1 = N then w 12
        else if i + 3 = N ∧ j + 2 = N then w 13
        else 0
      else if j = i + 1 then w 6
      else if j = i + 2 then w 7
      else 0 := by rfl

private lemma sbp42UpperEntry_zero (N i j : ℕ) : sbp42UpperEntry N 0 i j = 0 := by
  simp only [sbp42UpperEntry_def, Pi.zero_apply]
  split_ifs <;> rfl

private lemma sbp42UpperEntry_add (N : ℕ) (w₁ w₂ : Fin 14 → ℝ) (i j : ℕ) :
    sbp42UpperEntry N (w₁ + w₂) i j =
      sbp42UpperEntry N w₁ i j + sbp42UpperEntry N w₂ i j := by
  simp only [sbp42UpperEntry_def, Pi.add_apply]
  split_ifs <;> ring

private lemma sbp42UpperEntry_smul (N : ℕ) (c : ℝ) (w : Fin 14 → ℝ) (i j : ℕ) :
    sbp42UpperEntry N (c • w) i j = c * sbp42UpperEntry N w i j := by
  simp only [sbp42UpperEntry_def, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Evaluation of `sbp42UpperEntry` in the left boundary block (`j ≤ 3`). -/
theorem sbp42UpperEntry_of_le_three (N : ℕ) (w : Fin 14 → ℝ) {i j : ℕ} (hj : j ≤ 3) :
    sbp42UpperEntry N w i j =
      if i = 0 ∧ j = 1 then w 0
      else if i = 0 ∧ j = 2 then w 1
      else if i = 1 ∧ j = 2 then w 2
      else if i = 0 ∧ j = 3 then w 3
      else if i = 1 ∧ j = 3 then w 4
      else if i = 2 ∧ j = 3 then w 5
      else 0 := by
  simp only [sbp42UpperEntry_def, hj, ↓reduceIte]

/-- Evaluation of `sbp42UpperEntry` in the right boundary block (`3 < j` and `N - 3 ≤ i`). -/
theorem sbp42UpperEntry_of_right (N : ℕ) (w : Fin 14 → ℝ) {i j : ℕ} (hj : 3 < j)
    (hi : N - 3 ≤ i) :
    sbp42UpperEntry N w i j =
      if i + 1 = N ∧ j = N then w 8
      else if i + 2 = N ∧ j = N then w 9
      else if i + 2 = N ∧ j + 1 = N then w 10
      else if i + 3 = N ∧ j = N then w 11
      else if i + 3 = N ∧ j + 1 = N then w 12
      else if i + 3 = N ∧ j + 2 = N then w 13
      else 0 := by
  simp only [sbp42UpperEntry_def, not_le.mpr hj, hi, ↓reduceIte]

/-- Evaluation of `sbp42UpperEntry` in the interior band (`3 < j` and `i < N - 3`). -/
theorem sbp42UpperEntry_of_interior (N : ℕ) (w : Fin 14 → ℝ) {i j : ℕ} (hj : 3 < j)
    (hi : i < N - 3) :
    sbp42UpperEntry N w i j =
      if j = i + 1 then w 6 else if j = i + 2 then w 7 else 0 := by
  simp only [sbp42UpperEntry_def, not_le.mpr hj, not_le.mpr hi, ↓reduceIte]

private lemma sbp42UpperEntry_eq_zero_of_gap {N i j : ℕ} (hj3 : 3 < j) (hiN : i < N - 3)
    (hj1 : j ≠ i + 1) (hj2 : j ≠ i + 2) (w : Fin 14 → ℝ) :
    sbp42UpperEntry N w i j = 0 := by
  rw [sbp42UpperEntry_of_interior N w hj3 hiN]
  simp only [hj1, hj2, ↓reduceIte]

/-- The 14-parameter SBP(4,2) stiffness matrix `Q(w)` on `N + 1` nodes. -/
@[nolint defsWithUnderscore]
noncomputable def sbp42StiffnessMatrix {N : ℕ} (w : Fin 14 → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      if i.1 = 0 then -(2⁻¹ : ℝ) else if i.1 = N then (2⁻¹ : ℝ) else 0
    else if i.1 < j.1 then
      sbp42UpperEntry N w i.1 j.1
    else
      -sbp42UpperEntry N w j.1 i.1

theorem sbp42StiffnessMatrix_def {N : ℕ} (w : Fin 14 → ℝ) :
    sbp42StiffnessMatrix w = Matrix.of fun i j : Fin (N + 1) ↦
      if i = j then
        if i.1 = 0 then -(2⁻¹ : ℝ) else if i.1 = N then (2⁻¹ : ℝ) else 0
      else if i.1 < j.1 then
        sbp42UpperEntry N w i.1 j.1
      else
        -sbp42UpperEntry N w j.1 i.1 := by rfl

/-- Diagonal entry of `sbp42StiffnessMatrix w`. -/
theorem sbp42StiffnessMatrix_diag {N : ℕ} (w : Fin 14 → ℝ) (i : Fin (N + 1)) :
    sbp42StiffnessMatrix w i i =
      if i.1 = 0 then -(2⁻¹ : ℝ) else if i.1 = N then (2⁻¹ : ℝ) else 0 := by
  simp only [sbp42StiffnessMatrix_def, Matrix.of_apply, ↓reduceIte]

/-- Strictly upper-triangular entry (`i.1 < j.1`) of `sbp42StiffnessMatrix w`. -/
theorem sbp42StiffnessMatrix_of_lt {N : ℕ} (w : Fin 14 → ℝ) {i j : Fin (N + 1)}
    (hlt : i.1 < j.1) :
    sbp42StiffnessMatrix w i j = sbp42UpperEntry N w i.1 j.1 := by
  have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
  simp only [sbp42StiffnessMatrix_def, Matrix.of_apply, hne, hlt, ↓reduceIte]

/-- Strictly lower-triangular entry (`j.1 < i.1`) of `sbp42StiffnessMatrix w`. -/
theorem sbp42StiffnessMatrix_of_gt {N : ℕ} (w : Fin 14 → ℝ) {i j : Fin (N + 1)}
    (hgt : j.1 < i.1) :
    sbp42StiffnessMatrix w i j = -sbp42UpperEntry N w j.1 i.1 := by
  have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
  have hnotlt : ¬ i.1 < j.1 := by omega
  simp only [sbp42StiffnessMatrix_def, Matrix.of_apply, hne, hnotlt, ↓reduceIte]

/-- Universal summation-by-parts identity `Q(w) + Q(w)ᵀ = diag(-1, 0, ..., 0, 1)` for every
parameter vector `w : Fin 14 → ℝ` whenever `1 ≤ N`. -/
theorem sbp42StiffnessMatrix_add_transpose {N : ℕ} (hN : 1 ≤ N) (w : Fin 14 → ℝ) :
    sbp42StiffnessMatrix w + (sbp42StiffnessMatrix w)ᵀ = sbpBoundaryOp (N + 1) := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply,
    sbpBoundaryOp_apply_of_two_le (N := N + 1) (by omega)]
  by_cases hij : i = j
  · subst hij
    rw [sbp42StiffnessMatrix_diag]
    simp only [↓reduceIte, Nat.add_sub_cancel]
    split_ifs <;> norm_num
  · simp only [hij, ↓reduceIte]
    by_cases hlt : i.1 < j.1
    · rw [sbp42StiffnessMatrix_of_lt w hlt, sbp42StiffnessMatrix_of_gt w hlt, add_neg_cancel]
    · have hgt : j.1 < i.1 := by
        have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        omega
      rw [sbp42StiffnessMatrix_of_gt w hgt, sbp42StiffnessMatrix_of_lt w hgt, neg_add_cancel]

/-- For every `1 ≤ N`, `0 < dx`, and arbitrary parameter vector `w : Fin 14 → ℝ`,
`(sbp42NormMatrix N dx, sbp42StiffnessMatrix w)` is an SBP operator. -/
theorem isSBPOperator_sbp42 {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx) (w : Fin 14 → ℝ) :
    IsSBPOperator (sbp42NormMatrix N dx) (sbp42StiffnessMatrix w) :=
  ⟨hN, sbp42NormMatrix_posDef N hdx, sbp42StiffnessMatrix_add_transpose hN w⟩

/-- Diagonal-norm specialization: `(sbp42DiagWeights N dx, sbp42StiffnessMatrix w)` is a
diagonal-norm SBP operator for every `w : Fin 14 → ℝ`. -/
theorem isDiagSBPOperator_sbp42 {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx) (w : Fin 14 → ℝ) :
    IsDiagSBPOperator (sbp42DiagWeights N dx) (sbp42StiffnessMatrix w) :=
  isSBPOperator_sbp42 hN hdx w

end SBP42Structure

/-! ### 3. Linear Least-Squares Rearrangement `Q(w) u - P v = A(u) w - b(u, v)` -/

section DesignMatrix

/-- Linear part `Q(w) - Q(0)` of the 14-parameter SBP(4,2) stiffness matrix. -/
@[nolint defsWithUnderscore]
noncomputable def sbp42LinearPart {N : ℕ} (w : Fin 14 → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  sbp42StiffnessMatrix w - sbp42StiffnessMatrix 0

theorem sbp42LinearPart_def {N : ℕ} (w : Fin 14 → ℝ) :
    (sbp42LinearPart w : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) =
      sbp42StiffnessMatrix w - sbp42StiffnessMatrix 0 := by rfl

private lemma sbp42LinearPart_apply {N : ℕ} (w : Fin 14 → ℝ) (i j : Fin (N + 1)) :
    sbp42LinearPart w i j =
      if i = j then 0
      else if i.1 < j.1 then sbp42UpperEntry N w i.1 j.1
      else -sbp42UpperEntry N w j.1 i.1 := by
  simp only [sbp42LinearPart_def, Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij
    simp [sbp42StiffnessMatrix_diag]
  · simp only [hij, ↓reduceIte]
    by_cases hlt : i.1 < j.1
    · rw [sbp42StiffnessMatrix_of_lt w hlt, sbp42StiffnessMatrix_of_lt 0 hlt,
        sbp42UpperEntry_zero, sub_zero, ite_eq_left hlt]
    · have hgt : j.1 < i.1 := by
        have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        omega
      rw [sbp42StiffnessMatrix_of_gt w hgt, sbp42StiffnessMatrix_of_gt 0 hgt,
        sbp42UpperEntry_zero, neg_zero, sub_zero, ite_eq_right]
      intro hlt'
      exact absurd hlt' hlt

private lemma sbp42LinearPart_zero {N : ℕ} :
    (sbp42LinearPart (N := N) 0) = 0 := by
  ext i j
  rw [sbp42LinearPart_apply]
  simp [sbp42UpperEntry_zero]

private lemma sbp42LinearPart_add {N : ℕ} (w₁ w₂ : Fin 14 → ℝ) :
    sbp42LinearPart (N := N) (w₁ + w₂) = sbp42LinearPart w₁ + sbp42LinearPart w₂ := by
  ext i j
  rw [Matrix.add_apply, sbp42LinearPart_apply, sbp42LinearPart_apply, sbp42LinearPart_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    by_cases hlt : i.1 < j.1
    · simp [hlt, sbp42UpperEntry_add]
    · simp only [hlt, ↓reduceIte, sbp42UpperEntry_add]
      ring

private lemma sbp42LinearPart_smul {N : ℕ} (c : ℝ) (w : Fin 14 → ℝ) :
    sbp42LinearPart (N := N) (c • w) = c • sbp42LinearPart w := by
  ext i j
  rw [Matrix.smul_apply, sbp42LinearPart_apply, sbp42LinearPart_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte, smul_eq_mul]
    by_cases hlt : i.1 < j.1
    · simp [hlt, sbp42UpperEntry_smul]
    · simp only [hlt, ↓reduceIte, sbp42UpperEntry_smul]
      ring

private lemma sbp42LinearPart_eq_sum {N : ℕ} (w : Fin 14 → ℝ) :
    sbp42LinearPart (N := N) w = ∑ r : Fin 14, w r • sbp42LinearPart (Pi.single r 1) := by
  have hw : w = ∑ r : Fin 14, w r • Pi.single r 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  have hgen : ∀ s : Finset (Fin 14),
      sbp42LinearPart (N := N) (∑ r ∈ s, w r • Pi.single r 1) =
        ∑ r ∈ s, w r • sbp42LinearPart (Pi.single r 1) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [sbp42LinearPart_zero]
    | @insert r s hr ih =>
      rw [Finset.sum_insert hr, Finset.sum_insert hr, sbp42LinearPart_add,
        sbp42LinearPart_smul, ih]
  exact hgen Finset.univ

/-- Design matrix `A(u) ∈ ℝ^{(N+1) × 14}` satisfying `A(u) w = (Q(w) - Q(0)) u`. -/
@[nolint defsWithUnderscore]
noncomputable def sbp42DesignMatrix {N : ℕ} (u : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin 14) ℝ :=
  Matrix.of fun i r ↦ (sbp42LinearPart (Pi.single r 1) *ᵥ u) i

theorem sbp42DesignMatrix_def {N : ℕ} (u : Fin (N + 1) → ℝ) :
    sbp42DesignMatrix u =
      Matrix.of fun i r ↦ (sbp42LinearPart (Pi.single r 1) *ᵥ u) i := by rfl

/-- Right-hand side vector `b(u, v) = P v - Q(0) u ∈ ℝ^{N+1}` of the stencil least-squares
rearrangement. -/
@[nolint defsWithUnderscore]
noncomputable def sbp42RhsVec {N : ℕ} (dx : ℝ) (u v : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  sbp42NormMatrix N dx *ᵥ v - sbp42StiffnessMatrix 0 *ᵥ u

theorem sbp42RhsVec_def {N : ℕ} (dx : ℝ) (u v : Fin (N + 1) → ℝ) :
    sbp42RhsVec dx u v = sbp42NormMatrix N dx *ᵥ v - sbp42StiffnessMatrix 0 *ᵥ u := by rfl

/-- Matrix-vector action of the design matrix: `A(u) *ᵥ w = (Q(w) - Q(0)) *ᵥ u`. -/
theorem sbp42DesignMatrix_mulVec {N : ℕ} (u : Fin (N + 1) → ℝ) (w : Fin 14 → ℝ) :
    sbp42DesignMatrix u *ᵥ w = sbp42LinearPart w *ᵥ u := by
  ext i
  rw [sbp42LinearPart_eq_sum w]
  simp only [sbp42DesignMatrix_def, mulVec, dotProduct, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact linear rearrangement `Q(w) u - P v = A(u) w - b(u, v)` for all `dx, u, v, w`. -/
theorem sbp42StiffnessMatrix_mulVec_sub_eq {N : ℕ} (dx : ℝ) (u v : Fin (N + 1) → ℝ)
    (w : Fin 14 → ℝ) :
    sbp42StiffnessMatrix w *ᵥ u - sbp42NormMatrix N dx *ᵥ v =
      sbp42DesignMatrix u *ᵥ w - sbp42RhsVec dx u v := by
  rw [sbp42DesignMatrix_mulVec, sbp42LinearPart_def, Matrix.sub_mulVec, sbp42RhsVec_def]
  ext i
  simp only [Pi.sub_apply]
  ring

/-- Euclidean residual norm identity `‖Q(w) u - P v‖₂ = ‖A(u) w - b(u, v)‖₂`. -/
theorem norm_sbp42Residual_eq {N : ℕ} (dx : ℝ) (u v : Fin (N + 1) → ℝ) (w : Fin 14 → ℝ) :
    ‖WithLp.toLp 2 (sbp42StiffnessMatrix w *ᵥ u - sbp42NormMatrix N dx *ᵥ v)‖ =
      ‖(sbp42DesignMatrix u).toEuclideanLin (WithLp.toLp 2 w) -
        WithLp.toLp 2 (sbp42RhsVec dx u v)‖ := by
  rw [sbp42StiffnessMatrix_mulVec_sub_eq, toEuclideanLin, toLpLin_toLp, toLin'_apply]
  rfl

private lemma sbp42UpperEntry_eq_zero_of_only_w012 {N : ℕ} (z : Fin 14 → ℝ)
    (hz : ∀ r : Fin 14, 3 ≤ r.1 → z r = 0) {a b : ℕ} (hb : 4 ≤ b) :
    sbp42UpperEntry N z a b = 0 := by
  have hnot3 : ¬ b ≤ 3 := by omega
  simp only [sbp42UpperEntry_def, hnot3, ↓reduceIte]
  by_cases haN : N - 3 ≤ a
  · simp only [haN, ↓reduceIte]
    have h8 : z 8 = 0 := hz 8 (by decide)
    have h9 : z 9 = 0 := hz 9 (by decide)
    have h10 : z 10 = 0 := hz 10 (by decide)
    have h11 : z 11 = 0 := hz 11 (by decide)
    have h12 : z 12 = 0 := hz 12 (by decide)
    have h13 : z 13 = 0 := hz 13 (by decide)
    split_ifs <;> simp [h8, h9, h10, h11, h12, h13]
  · simp only [haN, ↓reduceIte]
    have h6 : z 6 = 0 := hz 6 (by decide)
    have h7 : z 7 = 0 := hz 7 (by decide)
    split_ifs <;> simp [h6, h7]

/-- **Universal rank deficiency of the design matrix.** For every `2 ≤ N` and every grid vector
`u : Fin (N + 1) → ℝ`, the columns of `A(u) ∈ ℝ^{(N+1) × 14}` are linearly dependent: there
exists a nonzero parameter vector `z : Fin 14 → ℝ` such that `A(u) *ᵥ z = 0`. -/
theorem exists_ne_zero_sbp42DesignMatrix_mulVec_eq_zero {N : ℕ} (hN : 2 ≤ N)
    (u : Fin (N + 1) → ℝ) :
    ∃ z : Fin 14 → ℝ, z ≠ 0 ∧ sbp42DesignMatrix u *ᵥ z = 0 := by
  let i0 : Fin (N + 1) := ⟨0, by omega⟩
  let i1 : Fin (N + 1) := ⟨1, by omega⟩
  let i2 : Fin (N + 1) := ⟨2, by omega⟩
  let z : Fin 14 → ℝ := fun r ↦
    if u i0 = 0 ∧ u i1 = 0 then
      if r = 0 then 1 else 0
    else
      if r = 0 then u i2 else if r = 1 then -u i1 else if r = 2 then u i0 else 0
  have h10 : (1 : Fin 14) ≠ 0 := by decide
  have h20 : (2 : Fin 14) ≠ 0 := by decide
  have h21 : (2 : Fin 14) ≠ 1 := by decide
  have hz_tail : ∀ r : Fin 14, 3 ≤ r.1 → z r = 0 := by
    intro r hr
    dsimp [z]
    by_cases h01 : u i0 = 0 ∧ u i1 = 0
    · simp only [h01]
      have hr0 : r ≠ 0 := Fin.ne_of_val_ne (by omega)
      simp [hr0]
    · simp only [h01, ↓reduceIte]
      have hr0 : r ≠ 0 := Fin.ne_of_val_ne (by omega)
      have hr1 : r ≠ 1 := Fin.ne_of_val_ne (by omega)
      have hr2 : r ≠ 2 := Fin.ne_of_val_ne (by omega)
      simp [hr0, hr1, hr2]
  refine ⟨z, ?_, ?_⟩
  · intro hz
    by_cases hu01 : u i0 = 0 ∧ u i1 = 0
    · have h0 : z 0 = 0 := congr_fun hz 0
      simp [z, hu01] at h0
    · have h1 : z 1 = 0 := congr_fun hz 1
      have h2 : z 2 = 0 := congr_fun hz 2
      simp only [z, hu01, ↓reduceIte, h10, h20, h21, neg_eq_zero] at h1 h2
      exact hu01 ⟨h2, h1⟩
  · rw [sbp42DesignMatrix_mulVec]
    ext i
    simp only [mulVec, dotProduct, sbp42LinearPart_apply, Pi.zero_apply]
    by_cases hi4 : 4 ≤ i.1
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        by_cases hlt : i.1 < j.1
        · rw [ite_eq_left (by omega),
            sbp42UpperEntry_eq_zero_of_only_w012 z hz_tail (by omega), zero_mul]
        · rw [ite_eq_right (by omega),
            sbp42UpperEntry_eq_zero_of_only_w012 z hz_tail hi4, neg_zero, zero_mul]
    · let S4 : Finset (Fin (N + 1)) :=
        Finset.univ.filter (fun j : Fin (N + 1) ↦ j.1 ≤ 3)
      have hsplit :
          ∑ j : Fin (N + 1),
            (if i = j then 0
              else if i.1 < j.1 then sbp42UpperEntry N z i.1 j.1
              else -sbp42UpperEntry N z j.1 i.1) * u j =
            (∑ j ∈ S4,
              (if i = j then 0
                else if i.1 < j.1 then sbp42UpperEntry N z i.1 j.1
                else -sbp42UpperEntry N z j.1 i.1) * u j) +
            (∑ j ∈ Finset.univ \ S4,
              (if i = j then 0
                else if i.1 < j.1 then sbp42UpperEntry N z i.1 j.1
                else -sbp42UpperEntry N z j.1 i.1) * u j) :=
        (Finset.sum_sdiff (Finset.subset_univ S4)).symm.trans (add_comm _ _)
      rw [hsplit]
      have htail :
          ∑ j ∈ Finset.univ \ S4,
            (if i = j then 0
              else if i.1 < j.1 then sbp42UpperEntry N z i.1 j.1
              else -sbp42UpperEntry N z j.1 i.1) * u j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [S4, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hj
        have hj4 : 4 ≤ j.1 := by omega
        have hij : i ≠ j := by intro h; subst h; omega
        have hlt : i.1 < j.1 := by omega
        rw [ite_eq_right hij, ite_eq_left hlt,
          sbp42UpperEntry_eq_zero_of_only_w012 z hz_tail hj4, zero_mul]
      rw [htail, add_zero]
      have h01 : sbp42UpperEntry N z 0 1 = z 0 := by simp [sbp42UpperEntry_def]
      have h02 : sbp42UpperEntry N z 0 2 = z 1 := by simp [sbp42UpperEntry_def]
      have h12 : sbp42UpperEntry N z 1 2 = z 2 := by simp [sbp42UpperEntry_def]
      have h03 : sbp42UpperEntry N z 0 3 = 0 := by
        simp only [sbp42UpperEntry_def]
        split_ifs <;> first | omega | rfl | exact hz_tail _ (by decide)
      have h13 : sbp42UpperEntry N z 1 3 = 0 := by
        simp only [sbp42UpperEntry_def]
        split_ifs <;> first | omega | rfl | exact hz_tail _ (by decide)
      have h23 : sbp42UpperEntry N z 2 3 = 0 := by
        simp only [sbp42UpperEntry_def]
        split_ifs <;> first | omega | rfl | exact hz_tail _ (by decide)
      by_cases hN2 : N = 2
      · have hS4_eq : S4 = {i0, i1, i2} := by
          ext j
          simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, i0, i1, i2]
          omega
        rw [hS4_eq]
        have ha : i0 ∉ ({i1, i2} : Finset (Fin (N + 1))) := by
          simp [Fin.ext_iff, i0, i1, i2]
        have hb : i1 ∉ ({i2} : Finset (Fin (N + 1))) := by
          simp [Fin.ext_iff, i1, i2]
        rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
        have h01' : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
        have h02' : i0 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i0, i2]; omega)
        have h12' : i1 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i1, i2]; omega)
        have hi012 : i = i0 ∨ i = i1 ∨ i = i2 := by
          simp only [Fin.ext_iff, i0, i1, i2]; omega
        rcases hi012 with h | h | h
        · rw [h, ite_eq_left rfl, zero_mul, zero_add,
            ite_eq_right h01', ite_eq_left (by dsimp [i0, i1]; omega), h01,
            ite_eq_right h02', ite_eq_left (by dsimp [i0, i2]; omega), h02]
          dsimp [z]
          by_cases hu01 : u i0 = 0 ∧ u i1 = 0
          · simp only [hu01, and_self, ↓reduceIte]; ring
          · simp only [hu01, ↓reduceIte]; ring
        · rw [h, ite_eq_right h01'.symm, ite_eq_right (by dsimp [i0, i1]; omega), h01,
            ite_eq_left rfl, zero_mul, zero_add,
            ite_eq_right h12', ite_eq_left (by dsimp [i1, i2]; omega), h12]
          dsimp [z]
          by_cases hu01 : u i0 = 0 ∧ u i1 = 0
          · simp only [hu01, and_self, ↓reduceIte]; ring
          · simp only [hu01, ↓reduceIte]; ring
        · rw [h, ite_eq_right h02'.symm, ite_eq_right (by dsimp [i0, i2]; omega), h02,
            ite_eq_right h12'.symm, ite_eq_right (by dsimp [i1, i2]; omega), h12,
            ite_eq_left rfl, zero_mul, add_zero]
          dsimp [z]
          by_cases hu01 : u i0 = 0 ∧ u i1 = 0
          · simp only [hu01, and_self, ↓reduceIte]; ring
          · simp only [hu01, ↓reduceIte]; ring
      · have hN3 : 3 ≤ N := by omega
        let i3 : Fin (N + 1) := ⟨3, by omega⟩
        have hS4_eq : S4 = {i0, i1, i2, i3} := by
          ext j
          simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, i0, i1, i2, i3]
          omega
        rw [hS4_eq]
        have ha : i0 ∉ ({i1, i2, i3} : Finset (Fin (N + 1))) := by
          simp [Fin.ext_iff, i0, i1, i2, i3]
        have hb : i1 ∉ ({i2, i3} : Finset (Fin (N + 1))) := by
          simp [Fin.ext_iff, i1, i2, i3]
        have hc : i2 ∉ ({i3} : Finset (Fin (N + 1))) := by
          simp [Fin.ext_iff, i2, i3]
        rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc, Finset.sum_singleton]
        have h01' : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
        have h02' : i0 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i0, i2]; omega)
        have h03' : i0 ≠ i3 := Fin.ne_of_val_ne (by dsimp [i0, i3]; omega)
        have h12' : i1 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i1, i2]; omega)
        have h13' : i1 ≠ i3 := Fin.ne_of_val_ne (by dsimp [i1, i3]; omega)
        have h23' : i2 ≠ i3 := Fin.ne_of_val_ne (by dsimp [i2, i3]; omega)
        have hi0123 : i = i0 ∨ i = i1 ∨ i = i2 ∨ i = i3 := by
          simp only [Fin.ext_iff, i0, i1, i2, i3]; omega
        rcases hi0123 with h | h | h | h
        · rw [h, ite_eq_left rfl, zero_mul, zero_add,
            ite_eq_right h01', ite_eq_left (by dsimp [i0, i1]; omega), h01,
            ite_eq_right h02', ite_eq_left (by dsimp [i0, i2]; omega), h02,
            ite_eq_right h03', ite_eq_left (by dsimp [i0, i3]; omega), h03, zero_mul, add_zero]
          dsimp [z]
          by_cases hu01 : u i0 = 0 ∧ u i1 = 0
          · simp only [hu01, and_self, ↓reduceIte]; ring
          · simp only [hu01, ↓reduceIte]; ring
        · rw [h, ite_eq_right h01'.symm, ite_eq_right (by dsimp [i0, i1]; omega), h01,
            ite_eq_left rfl, zero_mul, zero_add,
            ite_eq_right h12', ite_eq_left (by dsimp [i1, i2]; omega), h12,
            ite_eq_right h13', ite_eq_left (by dsimp [i1, i3]; omega), h13, zero_mul, add_zero]
          dsimp [z]
          by_cases hu01 : u i0 = 0 ∧ u i1 = 0
          · simp only [hu01, and_self, ↓reduceIte]; ring
          · simp only [hu01, ↓reduceIte]; ring
        · rw [h, ite_eq_right h02'.symm, ite_eq_right (by dsimp [i0, i2]; omega), h02,
            ite_eq_right h12'.symm, ite_eq_right (by dsimp [i1, i2]; omega), h12,
            ite_eq_left rfl, zero_mul, zero_add,
            ite_eq_right h23', ite_eq_left (by dsimp [i2, i3]; omega), h23, zero_mul, add_zero]
          dsimp [z]
          by_cases hu01 : u i0 = 0 ∧ u i1 = 0
          · simp only [hu01, and_self, ↓reduceIte]; ring
          · simp only [hu01, ↓reduceIte]; ring
        · rw [h, ite_eq_right h03'.symm, ite_eq_right (by dsimp [i0, i3]; omega), h03,
            neg_zero, zero_mul, zero_add,
            ite_eq_right h13'.symm, ite_eq_right (by dsimp [i1, i3]; omega), h13,
            neg_zero, zero_mul, zero_add,
            ite_eq_right h23'.symm, ite_eq_right (by dsimp [i2, i3]; omega), h23,
            neg_zero, zero_mul, zero_add,
            ite_eq_left rfl, zero_mul]

/-- Rank deficiency of the design matrix: `(sbp42DesignMatrix u).rank < 14` for all `2 ≤ N` and
all `u : Fin (N + 1) → ℝ`. -/
theorem rank_sbp42DesignMatrix_lt {N : ℕ} (hN : 2 ≤ N) (u : Fin (N + 1) → ℝ) :
    (sbp42DesignMatrix u).rank < 14 := by
  obtain ⟨z, hz0, hAz⟩ := exists_ne_zero_sbp42DesignMatrix_mulVec_eq_zero hN u
  have hmem : z ∈ LinearMap.ker (Matrix.mulVecLin (sbp42DesignMatrix u)) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hAz
  have hnt : Nontrivial (LinearMap.ker (Matrix.mulVecLin (sbp42DesignMatrix u))) :=
    ⟨⟨⟨z, hmem⟩, 0, fun h ↦ hz0 (congr_arg Subtype.val h)⟩⟩
  have hnull : 0 < Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (sbp42DesignMatrix u))) :=
    Module.finrank_pos
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (sbp42DesignMatrix u))
  have hdom : Module.finrank ℝ (Fin 14 → ℝ) = 14 := Module.finrank_fin_fun ℝ
  dsimp only [Matrix.rank] at hrk ⊢
  omega

end DesignMatrix

/-! ### 4. Row-by-Row Evaluation of `sbp42StiffnessMatrix w *ᵥ f` for `7 ≤ N` -/

section StencilRows

private lemma sbp42Stiffness_entry_eq_zero_of_far {N : ℕ} (hN : 7 ≤ N) (w : Fin 14 → ℝ)
    {i j : Fin (N + 1)} (hij : i ≠ j)
    (h1 : 3 < i.1 ∨ 3 < j.1)
    (h2 : i.1 < N - 3 ∨ j.1 < N - 3)
    (h3 : ¬ (j.1 ≤ i.1 + 2 ∧ i.1 ≤ j.1 + 2)) :
    sbp42StiffnessMatrix w i j = 0 := by
  by_cases hlt : i.1 < j.1
  · rw [sbp42StiffnessMatrix_of_lt w hlt]
    exact sbp42UpperEntry_eq_zero_of_gap (by omega) (by omega) (by omega) (by omega) w
  · have hgt : j.1 < i.1 := by
      have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      omega
    rw [sbp42StiffnessMatrix_of_gt w hgt, neg_eq_zero]
    exact sbp42UpperEntry_eq_zero_of_gap (by omega) (by omega) (by omega) (by omega) w

private lemma sbp42StiffnessMatrix_mulVec_eq_sum {N : ℕ} (w : Fin 14 → ℝ)
    (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (S : Finset (Fin (N + 1)))
    (hS : ∀ j : Fin (N + 1), j ∉ S → sbp42StiffnessMatrix w i j = 0) :
    (sbp42StiffnessMatrix w *ᵥ f) i = ∑ j ∈ S, sbp42StiffnessMatrix w i j * f j := by
  simp only [mulVec, dotProduct]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
  rw [hS j hjS, zero_mul]

private lemma sbp42StiffnessMatrix_mulVec_eq_sum4 {N : ℕ} (hN : 7 ≤ N) (w : Fin 14 → ℝ)
    (f : Fin (N + 1) → ℝ) (i a b c d : Fin (N + 1))
    (hfar : ∀ jv : ℕ, jv < N + 1 → jv ≠ a.1 → jv ≠ b.1 → jv ≠ c.1 → jv ≠ d.1 →
      i.1 ≠ jv ∧ (3 < i.1 ∨ 3 < jv) ∧ (i.1 < N - 3 ∨ jv < N - 3) ∧
        ¬ (jv ≤ i.1 + 2 ∧ i.1 ≤ jv + 2)) :
    (sbp42StiffnessMatrix w *ᵥ f) i =
      ∑ j ∈ ({a, b, c, d} : Finset (Fin (N + 1))), sbp42StiffnessMatrix w i j * f j := by
  refine sbp42StiffnessMatrix_mulVec_eq_sum w f i _ fun ⟨jv, hjv⟩ hjS ↦ ?_
  simp only [Finset.mem_insert, Fin.ext_iff, Finset.mem_singleton, not_or] at hjS
  rcases hjS with ⟨ha, hb, hc, hd⟩
  rcases hfar jv hjv ha hb hc hd with ⟨hne, h1, h2, h3⟩
  exact sbp42Stiffness_entry_eq_zero_of_far hN w (Fin.ne_of_val_ne hne) h1 h2 h3

/-- Row `0` evaluation of `sbp42StiffnessMatrix w *ᵥ f` for `7 ≤ N`. -/
theorem sbp42StiffnessMatrix_mulVec_zero {N : ℕ} (hN : 7 ≤ N) (w : Fin 14 → ℝ)
    (f : Fin (N + 1) → ℝ) :
    (sbp42StiffnessMatrix w *ᵥ f) ⟨0, by omega⟩ =
      -(2⁻¹ : ℝ) * f ⟨0, by omega⟩ + w 0 * f ⟨1, by omega⟩ +
        w 1 * f ⟨2, by omega⟩ + w 3 * f ⟨3, by omega⟩ := by
  have hsum := sbp42StiffnessMatrix_mulVec_eq_sum4 hN w f ⟨0, by omega⟩
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    fun jv hjv ha hb hc hd ↦ by dsimp only at *; exact ⟨by omega, by omega, by omega, by omega⟩
  rw [hsum, sum_four_finset _ _ _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)),
    sbp42StiffnessMatrix_diag,
    sbp42StiffnessMatrix_of_lt w (by change 0 < 1; omega),
    sbp42UpperEntry_of_le_three N w (by change 1 ≤ 3; omega),
    sbp42StiffnessMatrix_of_lt w (by change 0 < 2; omega),
    sbp42UpperEntry_of_le_three N w (by change 2 ≤ 3; omega),
    sbp42StiffnessMatrix_of_lt w (by change 0 < 3; omega),
    sbp42UpperEntry_of_le_three N w (by change 3 ≤ 3; omega)]
  simp only [true_and, ↓reduceIte]
  split_ifs <;> first | contradiction | omega | ring

/-- Row `1` evaluation of `sbp42StiffnessMatrix w *ᵥ f` for `7 ≤ N`. -/
theorem sbp42StiffnessMatrix_mulVec_one_idx {N : ℕ} (hN : 7 ≤ N) (w : Fin 14 → ℝ)
    (f : Fin (N + 1) → ℝ) :
    (sbp42StiffnessMatrix w *ᵥ f) ⟨1, by omega⟩ =
      -w 0 * f ⟨0, by omega⟩ + w 2 * f ⟨2, by omega⟩ + w 4 * f ⟨3, by omega⟩ := by
  have hsum := sbp42StiffnessMatrix_mulVec_eq_sum4 hN w f ⟨1, by omega⟩
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    fun jv hjv ha hb hc hd ↦ by dsimp only at *; exact ⟨by omega, by omega, by omega, by omega⟩
  rw [hsum, sum_four_finset _ _ _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)),
    sbp42StiffnessMatrix_of_gt w (by change 0 < 1; omega),
    sbp42UpperEntry_of_le_three N w (by change 1 ≤ 3; omega),
    sbp42StiffnessMatrix_diag,
    sbp42StiffnessMatrix_of_lt w (by change 1 < 2; omega),
    sbp42UpperEntry_of_le_three N w (by change 2 ≤ 3; omega),
    sbp42StiffnessMatrix_of_lt w (by change 1 < 3; omega),
    sbp42UpperEntry_of_le_three N w (by change 3 ≤ 3; omega)]
  simp only [true_and, ↓reduceIte]
  split_ifs <;> first | contradiction | omega | ring

/-- Row `2` evaluation of `sbp42StiffnessMatrix w *ᵥ f` for `7 ≤ N`. -/
theorem sbp42StiffnessMatrix_mulVec_two {N : ℕ} (hN : 7 ≤ N) (w : Fin 14 → ℝ)
    (f : Fin (N + 1) → ℝ) :
    (sbp42StiffnessMatrix w *ᵥ f) ⟨2, by omega⟩ =
      -w 1 * f ⟨0, by omega⟩ - w 2 * f ⟨1, by omega⟩ +
        w 5 * f ⟨3, by omega⟩ + w 7 * f ⟨4, by omega⟩ := by
  let S : Finset (Fin (N + 1)) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}
  have hsum := sbp42StiffnessMatrix_mulVec_eq_sum w f ⟨2, by omega⟩ S fun ⟨jv, hjv⟩ hjS ↦ by
    simp only [S, Finset.mem_insert, Fin.ext_iff, Finset.mem_singleton] at hjS
    exact sbp42Stiffness_entry_eq_zero_of_far hN w (Fin.ne_of_val_ne (by dsimp only; omega))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  rw [hsum, sum_five_finset _ _ _ _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)),
    sbp42StiffnessMatrix_of_gt w (by change 0 < 2; omega),
    sbp42UpperEntry_of_le_three N w (by change 2 ≤ 3; omega),
    sbp42StiffnessMatrix_of_gt w (by change 1 < 2; omega),
    sbp42UpperEntry_of_le_three N w (by change 2 ≤ 3; omega),
    sbp42StiffnessMatrix_diag,
    sbp42StiffnessMatrix_of_lt w (by change 2 < 3; omega),
    sbp42UpperEntry_of_le_three N w (by change 3 ≤ 3; omega),
    sbp42StiffnessMatrix_of_lt w (by change 2 < 4; omega),
    sbp42UpperEntry_of_interior N w (by change 3 < 4; omega) (by change 2 < N - 3; omega)]
  simp only [true_and, ↓reduceIte]
  split_ifs <;> first | contradiction | omega | ring

/-- Row `3` evaluation of `sbp42StiffnessMatrix w *ᵥ f` for `7 ≤ N`. -/
theorem sbp42StiffnessMatrix_mulVec_three {N : ℕ} (hN : 7 ≤ N) (w : Fin 14 → ℝ)
    (f : Fin (N + 1) → ℝ) :
    (sbp42StiffnessMatrix w *ᵥ f) ⟨3, by omega⟩ =
      -w 3 * f ⟨0, by omega⟩ - w 4 * f ⟨1, by omega⟩ - w 5 * f ⟨2, by omega⟩ +
        w 6 * f ⟨4, by omega⟩ + w 7 * f ⟨5, by omega⟩ := by
  let S : Finset (Fin (N + 1)) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩}
  have hsum := sbp42StiffnessMatrix_mulVec_eq_sum w f ⟨3, by omega⟩ S fun ⟨jv, hjv⟩ hjS ↦ by
    simp only [S, Finset.mem_insert, Fin.ext_iff, Finset.mem_singleton] at hjS
    exact sbp42Stiffness_entry_eq_zero_of_far hN w (Fin.ne_of_val_ne (by dsimp only; omega))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  rw [hsum, sum_six_finset _ _ _ _ _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)),
    sbp42StiffnessMatrix_of_gt w (by change 0 < 3; omega),
    sbp42UpperEntry_of_le_three N w (by change 3 ≤ 3; omega),
    sbp42StiffnessMatrix_of_gt w (by change 1 < 3; omega),
    sbp42UpperEntry_of_le_three N w (by change 3 ≤ 3; omega),
    sbp42StiffnessMatrix_of_gt w (by change 2 < 3; omega),
    sbp42UpperEntry_of_le_three N w (by change 3 ≤ 3; omega),
    sbp42StiffnessMatrix_diag,
    sbp42StiffnessMatrix_of_lt w (by change 3 < 4; omega),
    sbp42UpperEntry_of_interior N w (by change 3 < 4; omega) (by change 3 < N - 3; omega),
    sbp42StiffnessMatrix_of_lt w (by change 3 < 5; omega),
    sbp42UpperEntry_of_interior N w (by change 3 < 5; omega) (by change 3 < N - 3; omega)]
  simp only [true_and, ↓reduceIte]
  split_ifs <;> first | contradiction | omega | ring

/-- Row `N - 3` evaluation of `sbp42StiffnessMatrix w *ᵥ f` for `7 ≤ N`. -/
theorem sbp42StiffnessMatrix_mulVec_sub_three {N : ℕ} (hN : 7 ≤ N) (w : Fin 14 → ℝ)
    (f : Fin (N + 1) → ℝ) :
    (sbp42StiffnessMatrix w *ᵥ f) ⟨N - 3, by omega⟩ =
      -w 7 * f ⟨N - 5, by omega⟩ - w 6 * f ⟨N - 4, by omega⟩ +
        w 13 * f ⟨N - 2, by omega⟩ + w 12 * f ⟨N - 1, by omega⟩ + w 11 * f ⟨N, by omega⟩ := by
  let S : Finset (Fin (N + 1)) :=
    {⟨N - 5, by omega⟩, ⟨N - 4, by omega⟩, ⟨N - 3, by omega⟩,
     ⟨N - 2, by omega⟩, ⟨N - 1, by omega⟩, ⟨N, by omega⟩}
  have hsum := sbp42StiffnessMatrix_mulVec_eq_sum w f ⟨N - 3, by omega⟩ S fun ⟨jv, hjv⟩ hjS ↦ by
    simp only [S, Finset.mem_insert, Fin.ext_iff, Finset.mem_singleton] at hjS
    exact sbp42Stiffness_entry_eq_zero_of_far hN w (Fin.ne_of_val_ne (by dsimp only; omega))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  rw [hsum, sum_six_finset _ _ _ _ _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)),
    sbp42StiffnessMatrix_of_gt w (show N - 5 < N - 3 by omega),
    sbp42UpperEntry_of_interior N w (show 3 < N - 3 by omega) (show N - 5 < N - 3 by omega),
    sbp42StiffnessMatrix_of_gt w (show N - 4 < N - 3 by omega),
    sbp42UpperEntry_of_interior N w (show 3 < N - 3 by omega) (show N - 4 < N - 3 by omega),
    sbp42StiffnessMatrix_diag,
    sbp42StiffnessMatrix_of_lt w (show N - 3 < N - 2 by omega),
    sbp42UpperEntry_of_right N w (show 3 < N - 2 by omega) le_rfl,
    sbp42StiffnessMatrix_of_lt w (show N - 3 < N - 1 by omega),
    sbp42UpperEntry_of_right N w (show 3 < N - 1 by omega) le_rfl,
    sbp42StiffnessMatrix_of_lt w (show N - 3 < N by omega),
    sbp42UpperEntry_of_right N w (show 3 < N by omega) le_rfl]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  ring

/-- Row `N - 2` evaluation of `sbp42StiffnessMatrix w *ᵥ f` for `7 ≤ N`. -/
theorem sbp42StiffnessMatrix_mulVec_sub_two {N : ℕ} (hN : 7 ≤ N) (w : Fin 14 → ℝ)
    (f : Fin (N + 1) → ℝ) :
    (sbp42StiffnessMatrix w *ᵥ f) ⟨N - 2, by omega⟩ =
      -w 7 * f ⟨N - 4, by omega⟩ - w 13 * f ⟨N - 3, by omega⟩ +
        w 10 * f ⟨N - 1, by omega⟩ + w 9 * f ⟨N, by omega⟩ := by
  let S : Finset (Fin (N + 1)) :=
    {⟨N - 4, by omega⟩, ⟨N - 3, by omega⟩, ⟨N - 2, by omega⟩, ⟨N - 1, by omega⟩, ⟨N, by omega⟩}
  have hsum := sbp42StiffnessMatrix_mulVec_eq_sum w f ⟨N - 2, by omega⟩ S fun ⟨jv, hjv⟩ hjS ↦ by
    simp only [S, Finset.mem_insert, Fin.ext_iff, Finset.mem_singleton] at hjS
    exact sbp42Stiffness_entry_eq_zero_of_far hN w (Fin.ne_of_val_ne (by dsimp only; omega))
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  rw [hsum, sum_five_finset _ _ _ _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)),
    sbp42StiffnessMatrix_of_gt w (show N - 4 < N - 2 by omega),
    sbp42UpperEntry_of_interior N w (show 3 < N - 2 by omega) (show N - 4 < N - 3 by omega),
    sbp42StiffnessMatrix_of_gt w (show N - 3 < N - 2 by omega),
    sbp42UpperEntry_of_right N w (show 3 < N - 2 by omega) le_rfl,
    sbp42StiffnessMatrix_diag,
    sbp42StiffnessMatrix_of_lt w (show N - 2 < N - 1 by omega),
    sbp42UpperEntry_of_right N w (show 3 < N - 1 by omega) (show N - 3 ≤ N - 2 by omega),
    sbp42StiffnessMatrix_of_lt w (show N - 2 < N by omega),
    sbp42UpperEntry_of_right N w (show 3 < N by omega) (show N - 3 ≤ N - 2 by omega)]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  ring

/-- Row `N - 1` evaluation of `sbp42StiffnessMatrix w *ᵥ f` for `7 ≤ N`. -/
theorem sbp42StiffnessMatrix_mulVec_sub_one {N : ℕ} (hN : 7 ≤ N) (w : Fin 14 → ℝ)
    (f : Fin (N + 1) → ℝ) :
    (sbp42StiffnessMatrix w *ᵥ f) ⟨N - 1, by omega⟩ =
      -w 12 * f ⟨N - 3, by omega⟩ - w 10 * f ⟨N - 2, by omega⟩ + w 8 * f ⟨N, by omega⟩ := by
  have hsum := sbp42StiffnessMatrix_mulVec_eq_sum4 hN w f ⟨N - 1, by omega⟩
    ⟨N - 3, by omega⟩ ⟨N - 2, by omega⟩ ⟨N - 1, by omega⟩ ⟨N, by omega⟩
    fun jv hjv ha hb hc hd ↦ by dsimp only at *; exact ⟨by omega, by omega, by omega, by omega⟩
  rw [hsum, sum_four_finset _ _ _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)),
    sbp42StiffnessMatrix_of_gt w (show N - 3 < N - 1 by omega),
    sbp42UpperEntry_of_right N w (show 3 < N - 1 by omega) le_rfl,
    sbp42StiffnessMatrix_of_gt w (show N - 2 < N - 1 by omega),
    sbp42UpperEntry_of_right N w (show 3 < N - 1 by omega) (show N - 3 ≤ N - 2 by omega),
    sbp42StiffnessMatrix_diag,
    sbp42StiffnessMatrix_of_lt w (show N - 1 < N by omega),
    sbp42UpperEntry_of_right N w (show 3 < N by omega) (show N - 3 ≤ N - 1 by omega)]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  ring

/-- Row `N` evaluation of `sbp42StiffnessMatrix w *ᵥ f` for `7 ≤ N`. -/
theorem sbp42StiffnessMatrix_mulVec_last {N : ℕ} (hN : 7 ≤ N) (w : Fin 14 → ℝ)
    (f : Fin (N + 1) → ℝ) :
    (sbp42StiffnessMatrix w *ᵥ f) ⟨N, by omega⟩ =
      -w 11 * f ⟨N - 3, by omega⟩ - w 9 * f ⟨N - 2, by omega⟩ -
        w 8 * f ⟨N - 1, by omega⟩ + (2⁻¹ : ℝ) * f ⟨N, by omega⟩ := by
  have hsum := sbp42StiffnessMatrix_mulVec_eq_sum4 hN w f ⟨N, by omega⟩
    ⟨N - 3, by omega⟩ ⟨N - 2, by omega⟩ ⟨N - 1, by omega⟩ ⟨N, by omega⟩
    fun jv hjv ha hb hc hd ↦ by dsimp only at *; exact ⟨by omega, by omega, by omega, by omega⟩
  rw [hsum, sum_four_finset _ _ _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)),
    sbp42StiffnessMatrix_of_gt w (show N - 3 < N by omega),
    sbp42UpperEntry_of_right N w (show 3 < N by omega) le_rfl,
    sbp42StiffnessMatrix_of_gt w (show N - 2 < N by omega),
    sbp42UpperEntry_of_right N w (show 3 < N by omega) (show N - 3 ≤ N - 2 by omega),
    sbp42StiffnessMatrix_of_gt w (show N - 1 < N by omega),
    sbp42UpperEntry_of_right N w (show 3 < N by omega) (show N - 3 ≤ N - 1 by omega),
    sbp42StiffnessMatrix_diag]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  ring

/-- Interior row (`4 ≤ i ≤ N - 4`) evaluation of `sbp42StiffnessMatrix w *ᵥ f` for `7 ≤ N`. -/
theorem sbp42StiffnessMatrix_mulVec_interior {N : ℕ} (hN : 7 ≤ N) (w : Fin 14 → ℝ)
    (f : Fin (N + 1) → ℝ) {i : Fin (N + 1)} (hiL : 4 ≤ i.1) (hiR : i.1 ≤ N - 4) :
    (sbp42StiffnessMatrix w *ᵥ f) i =
      -w 7 * f ⟨i.1 - 2, by omega⟩ - w 6 * f ⟨i.1 - 1, by omega⟩ +
        w 6 * f ⟨i.1 + 1, by omega⟩ + w 7 * f ⟨i.1 + 2, by omega⟩ := by
  let S : Finset (Fin (N + 1)) :=
    {⟨i.1 - 2, by omega⟩, ⟨i.1 - 1, by omega⟩, ⟨i.1, by omega⟩,
     ⟨i.1 + 1, by omega⟩, ⟨i.1 + 2, by omega⟩}
  have hsum : (sbp42StiffnessMatrix w *ᵥ f) i = ∑ j ∈ S, sbp42StiffnessMatrix w i j * f j := by
    simp only [mulVec, dotProduct]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
    simp only [S, Finset.mem_insert, Fin.ext_iff, Finset.mem_singleton] at hjS
    have hij : i ≠ j := by intro h; subst h; omega
    rw [sbp42Stiffness_entry_eq_zero_of_far hN w hij (by omega) (by omega) (by omega), zero_mul]
  rw [hsum, sum_five_finset _ _ _ _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)),
    sbp42StiffnessMatrix_of_gt w (show i.1 - 2 < i.1 by omega),
    sbp42UpperEntry_of_interior N w (show 3 < i.1 by omega) (show i.1 - 2 < N - 3 by omega),
    sbp42StiffnessMatrix_of_gt w (show i.1 - 1 < i.1 by omega),
    sbp42UpperEntry_of_interior N w (show 3 < i.1 by omega) (show i.1 - 1 < N - 3 by omega),
    sbp42StiffnessMatrix_diag,
    sbp42StiffnessMatrix_of_lt w (show i.1 < i.1 + 1 by omega),
    sbp42UpperEntry_of_interior N w (show 3 < i.1 + 1 by omega) (show i.1 < N - 3 by omega),
    sbp42StiffnessMatrix_of_lt w (show i.1 < i.1 + 2 by omega),
    sbp42UpperEntry_of_interior N w (show 3 < i.1 + 2 by omega) (show i.1 < N - 3 by omega)]
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  ring

/-- Uniform nine-region row evaluation of `sbp42StiffnessMatrix w *ᵥ f` for `7 ≤ N`. -/
theorem sbp42StiffnessMatrix_mulVec_apply {N : ℕ} (hN : 7 ≤ N) (w : Fin 14 → ℝ)
    (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (sbp42StiffnessMatrix w *ᵥ f) i =
      if _hi0 : i.1 = 0 then
        -(2⁻¹ : ℝ) * f ⟨0, by omega⟩ + w 0 * f ⟨1, by omega⟩ +
          w 1 * f ⟨2, by omega⟩ + w 3 * f ⟨3, by omega⟩
      else if _hi1 : i.1 = 1 then
        -w 0 * f ⟨0, by omega⟩ + w 2 * f ⟨2, by omega⟩ + w 4 * f ⟨3, by omega⟩
      else if _hi2 : i.1 = 2 then
        -w 1 * f ⟨0, by omega⟩ - w 2 * f ⟨1, by omega⟩ +
          w 5 * f ⟨3, by omega⟩ + w 7 * f ⟨4, by omega⟩
      else if _hi3 : i.1 = 3 then
        -w 3 * f ⟨0, by omega⟩ - w 4 * f ⟨1, by omega⟩ - w 5 * f ⟨2, by omega⟩ +
          w 6 * f ⟨4, by omega⟩ + w 7 * f ⟨5, by omega⟩
      else if hR3 : i.1 + 3 = N then
        -w 7 * f ⟨N - 5, by omega⟩ - w 6 * f ⟨N - 4, by omega⟩ +
          w 13 * f ⟨N - 2, by omega⟩ + w 12 * f ⟨N - 1, by omega⟩ + w 11 * f ⟨N, by omega⟩
      else if hR2 : i.1 + 2 = N then
        -w 7 * f ⟨N - 4, by omega⟩ - w 13 * f ⟨N - 3, by omega⟩ +
          w 10 * f ⟨N - 1, by omega⟩ + w 9 * f ⟨N, by omega⟩
      else if hR1 : i.1 + 1 = N then
        -w 12 * f ⟨N - 3, by omega⟩ - w 10 * f ⟨N - 2, by omega⟩ + w 8 * f ⟨N, by omega⟩
      else if hR0 : i.1 = N then
        -w 11 * f ⟨N - 3, by omega⟩ - w 9 * f ⟨N - 2, by omega⟩ -
          w 8 * f ⟨N - 1, by omega⟩ + (2⁻¹ : ℝ) * f ⟨N, by omega⟩
      else
        have hiN : i.1 ≤ N := Nat.lt_succ_iff.mp i.2;
        -w 7 * f ⟨i.1 - 2, by omega⟩ - w 6 * f ⟨i.1 - 1, by omega⟩ +
          w 6 * f ⟨i.1 + 1, by omega⟩ + w 7 * f ⟨i.1 + 2, by omega⟩ := by
  have hiN : i.1 ≤ N := Nat.lt_succ_iff.mp i.2
  by_cases hi0 : i.1 = 0
  · rw [dite_eq_left hi0]
    exact (congr_arg _ (Fin.ext hi0 : i = ⟨0, by omega⟩)).trans
      (sbp42StiffnessMatrix_mulVec_zero hN w f)
  · rw [dite_eq_right hi0]
    by_cases hi1 : i.1 = 1
    · rw [dite_eq_left hi1]
      exact (congr_arg _ (Fin.ext hi1 : i = ⟨1, by omega⟩)).trans
        (sbp42StiffnessMatrix_mulVec_one_idx hN w f)
    · rw [dite_eq_right hi1]
      by_cases hi2 : i.1 = 2
      · rw [dite_eq_left hi2]
        exact (congr_arg _ (Fin.ext hi2 : i = ⟨2, by omega⟩)).trans
          (sbp42StiffnessMatrix_mulVec_two hN w f)
      · rw [dite_eq_right hi2]
        by_cases hi3 : i.1 = 3
        · rw [dite_eq_left hi3]
          exact (congr_arg _ (Fin.ext hi3 : i = ⟨3, by omega⟩)).trans
            (sbp42StiffnessMatrix_mulVec_three hN w f)
        · rw [dite_eq_right hi3]
          by_cases hR3 : i.1 + 3 = N
          · rw [dite_eq_left hR3]
            have hi : i = ⟨N - 3, by omega⟩ := Fin.ext (by change i.1 = N - 3; omega)
            exact (congr_arg _ hi).trans (sbp42StiffnessMatrix_mulVec_sub_three hN w f)
          · rw [dite_eq_right hR3]
            by_cases hR2 : i.1 + 2 = N
            · rw [dite_eq_left hR2]
              have hi : i = ⟨N - 2, by omega⟩ := Fin.ext (by change i.1 = N - 2; omega)
              exact (congr_arg _ hi).trans (sbp42StiffnessMatrix_mulVec_sub_two hN w f)
            · rw [dite_eq_right hR2]
              by_cases hR1 : i.1 + 1 = N
              · rw [dite_eq_left hR1]
                have hi : i = ⟨N - 1, by omega⟩ := Fin.ext (by change i.1 = N - 1; omega)
                exact (congr_arg _ hi).trans (sbp42StiffnessMatrix_mulVec_sub_one hN w f)
              · rw [dite_eq_right hR1]
                by_cases hR0 : i.1 = N
                · rw [dite_eq_left hR0]
                  exact (congr_arg _ (Fin.ext hR0 : i = ⟨N, by omega⟩)).trans
                    (sbp42StiffnessMatrix_mulVec_last hN w f)
                · rw [dite_eq_right hR0]
                  exact sbp42StiffnessMatrix_mulVec_interior hN w f (by omega) (by omega)

end StencilRows

end Papers.arxiv_2307_14034
