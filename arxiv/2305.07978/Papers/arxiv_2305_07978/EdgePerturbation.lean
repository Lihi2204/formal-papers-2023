module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_07978.HarmonicEfficiency
public import Papers.arxiv_2305_07978.PowersVsTropical
public import Papers.arxiv_2305_07978.PowersVsTropicalExamples
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Papers.arxiv_2305_07978.BellmanFordAndGraphDist
import Mathlib.Tactic.FinCases

/-!
# Edge-Weight Perturbations, Monotonicity, and Diameter Reduction

This module formalizes the edge-weight perturbation operators, global monotonicity inequalities,
strict diameter reduction results, and the degree-1 diameter reduction underlying Example 6 of
Silvia Noschese and Lothar Reichel, *Network analysis with the aid of the path length matrix*
(`arXiv:2305.07978v1`), together with the Section 1 note (`lines 227–228`) that `A^{K,\star}` need
not satisfy the triangle inequality for `1 < K < n - 1` and the bridge characterization for
Example 3 (`\label{ex3}`, `graphG2_isBridge`):

1. **Directed and symmetric edge-weight perturbations**: `scaleEdge`, `halveEdge`, `scaleSymmEdge`,
   `halveSymmEdge`, exact rank-one and rank-two update formulas matching `\eqref{Atilde1}` and
   `\eqref{Atilde2}`, and preservation of `IsSimpleWeightMatrix`, `Matrix.IsSymm`, and
   `IsStronglyConnected`.
2. **Global monotonicity under edge-weight reduction**: reducing positive edge weights
   (`B x y ≤ A x y` with `0 < A x y → 0 < B x y`) decreases `pathLengthMatrix`, `graphDiam`, and
   `avgShortestPathLength`, and increases `reciprocalPathLengthMatrix`, `harmonicKOut`,
   `harmonicKIn`, and `globalKEfficiency`, together with `not_triangle_pathLengthMatrix_of_lt`
   witnessing the failure of the triangle inequality for `K = 2` on `pathGraph 4`.
3. **Strict diameter decrease and bridge edges**: `graphDiam_scaleEdge_lt`,
   `graphDiam_scaleSymmEdge_lt`, the degree-1 endpoint theorem
   `graphDiam_halveSymmEdge_of_degree_one`, and the bridge property `graphG2_isBridge`.

## Main declarations

- `scaleEdge`, `scaleEdge_def`, `scaleEdge_apply`, `scaleEdge_eq_add_vecMulVec`,
  `scaleEdge_transpose`
- `halveEdge`, `halveEdge_def`, `halveEdge_apply`, `halveEdge_eq_add_vecMulVec`
- `scaleSymmEdge`, `scaleSymmEdge_def`, `scaleSymmEdge_apply`, `scaleSymmEdge_transpose`,
  `isSymm_scaleSymmEdge`
- `halveSymmEdge`, `halveSymmEdge_def`, `halveSymmEdge_apply`, `isSymm_halveSymmEdge`,
  `halveSymmEdge_eq_add_vecMulVec`
- `isSimpleWeightMatrix_scaleEdge`, `isSimpleWeightMatrix_halveEdge`,
  `isSimpleWeightMatrix_scaleSymmEdge`, `isSimpleWeightMatrix_halveSymmEdge`
- `isStronglyConnected_scaleEdge`, `isStronglyConnected_halveEdge`,
  `isStronglyConnected_scaleSymmEdge`, `isStronglyConnected_halveSymmEdge`
- `pathLengthMatrix_le_of_le`, `reciprocalPathLengthMatrix_le_of_le`, `harmonicKOut_le_of_le`,
  `harmonicKIn_le_of_le`, `globalKEfficiency_le_of_le`, `globalEfficiency_le_of_le`,
  `graphDiamTop_le_of_le`, `graphDiam_le_of_le`, `avgShortestPathLength_le_of_le`,
  `globalKEfficiency_le_halveEdge`, `globalKEfficiency_le_halveSymmEdge`,
  `graphDiam_halveEdge_le`, `graphDiam_halveSymmEdge_le`, `not_triangle_pathLengthMatrix_of_lt`
- `arrowWalkUsesArc`, `arrowWalkUsesArc_nil`, `arrowWalkUsesArc_cons`, `graphDiam_scaleEdge_lt`,
  `graphDiam_scaleSymmEdge_lt`, `graphDiam_halveSymmEdge_of_degree_one`, `graphG2_isBridge`

## Source correspondence

- `main.tex`:
  - Section 1, lines 227–228: `not_triangle_pathLengthMatrix_of_lt`.
  - Section 4 intro (`\label{s4}`, lines 639–644): `graphDiam_scaleEdge_lt`,
    `graphDiam_scaleSymmEdge_lt`.
  - Example 3 (`\label{ex3}`, line 648): `graphG2_isBridge`.
  - Section 4.1.1 (`eKG1`, `\eqref{Atilde1}`, `\eqref{Atilde2}`, lines 694–716):
    `halveEdge`, `halveSymmEdge`, `halveEdge_eq_add_vecMulVec`, `halveSymmEdge_eq_add_vecMulVec`.
  - Section 5, Example 6 (lines 986–994): `graphDiam_halveSymmEdge_of_degree_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_07978

open Matrix SimpleGraph

/-! ### 1. Directed and symmetric edge-weight perturbations -/

section EdgePerturbations

variable {V : Type*} [DecidableEq V]

/-- Scales the single directed entry `(h₁, h₂)` of `A` by `α`. -/
def scaleEdge (A : Matrix V V ℝ) (h₁ h₂ : V) (α : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = h₁ ∧ j = h₂ then α * A h₁ h₂ else A i j

/-- Definitional unfolding of `scaleEdge`. -/
theorem scaleEdge_def (A : Matrix V V ℝ) (h₁ h₂ : V) (α : ℝ) :
    scaleEdge A h₁ h₂ α = Matrix.of fun i j ↦ if i = h₁ ∧ j = h₂ then α * A h₁ h₂ else A i j := by
  rfl

/-- Entrywise evaluation of `scaleEdge`. -/
@[simp, grind =]
theorem scaleEdge_apply (A : Matrix V V ℝ) (h₁ h₂ : V) (α : ℝ) (i j : V) :
    scaleEdge A h₁ h₂ α i j = if i = h₁ ∧ j = h₂ then α * A h₁ h₂ else A i j := by rfl

/-- Rank-one update representation of `scaleEdge`. -/
theorem scaleEdge_eq_add_vecMulVec (A : Matrix V V ℝ) (h₁ h₂ : V) (α : ℝ) :
    scaleEdge A h₁ h₂ α =
      A + ((α - 1) * A h₁ h₂) • vecMulVec (Pi.single h₁ 1) (Pi.single h₂ 1) := by
  ext i j
  rw [scaleEdge_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  by_cases hi : i = h₁ <;> by_cases hj : j = h₂
  · subst hi hj; simp; ring
  · subst hi; simp [hj]
  · subst hj; simp [hi]
  · simp [hi, hj]

/-- Transposing `A` commutes with scaling the swapped directed entry. -/
theorem scaleEdge_transpose (A : Matrix V V ℝ) (h₁ h₂ : V) (α : ℝ) :
    (scaleEdge A h₁ h₂ α)ᵀ = scaleEdge Aᵀ h₂ h₁ α := by
  ext i j
  simp [scaleEdge_apply, and_comm]

/-- Halves the single directed entry `(h₁, h₂)` of `A`, matching `\eqref{Atilde1}`. -/
noncomputable def halveEdge (A : Matrix V V ℝ) (h₁ h₂ : V) : Matrix V V ℝ :=
  scaleEdge A h₁ h₂ (1 / 2)

/-- Definitional unfolding of `halveEdge`. -/
theorem halveEdge_def (A : Matrix V V ℝ) (h₁ h₂ : V) :
    halveEdge A h₁ h₂ = scaleEdge A h₁ h₂ (1 / 2) := by rfl

/-- Entrywise evaluation of `halveEdge`. -/
@[simp, grind =]
theorem halveEdge_apply (A : Matrix V V ℝ) (h₁ h₂ : V) (i j : V) :
    halveEdge A h₁ h₂ i j = if i = h₁ ∧ j = h₂ then (1 / 2) * A h₁ h₂ else A i j := by rfl

/-- Rank-one update formula `\eqref{Atilde1}`:
`halveEdge A h₁ h₂ = A + (-A h₁ h₂ / 2) • (1_{h₁} 1_{h₂}ᵀ)`. -/
theorem halveEdge_eq_add_vecMulVec (A : Matrix V V ℝ) (h₁ h₂ : V) :
    halveEdge A h₁ h₂ =
      A + (-A h₁ h₂ / 2) • vecMulVec (Pi.single h₁ 1) (Pi.single h₂ 1) := by
  rw [halveEdge_def, scaleEdge_eq_add_vecMulVec]
  congr 2
  ring

/-- Symmetrically scales both directed entries `(h₁, h₂)` and `(h₂, h₁)` of `A` by `α`. -/
def scaleSymmEdge (A : Matrix V V ℝ) (h₁ h₂ : V) (α : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if (i = h₁ ∧ j = h₂) ∨ (i = h₂ ∧ j = h₁) then α * A i j else A i j

/-- Definitional unfolding of `scaleSymmEdge`. -/
theorem scaleSymmEdge_def (A : Matrix V V ℝ) (h₁ h₂ : V) (α : ℝ) :
    scaleSymmEdge A h₁ h₂ α =
      Matrix.of fun i j ↦ if (i = h₁ ∧ j = h₂) ∨ (i = h₂ ∧ j = h₁) then α * A i j else A i j := by
  rfl

/-- Entrywise evaluation of `scaleSymmEdge`. -/
@[simp, grind =]
theorem scaleSymmEdge_apply (A : Matrix V V ℝ) (h₁ h₂ : V) (α : ℝ) (i j : V) :
    scaleSymmEdge A h₁ h₂ α i j =
      if (i = h₁ ∧ j = h₂) ∨ (i = h₂ ∧ j = h₁) then α * A i j else A i j := by rfl

/-- Symmetric edge scaling commutes with transposition. -/
theorem scaleSymmEdge_transpose (A : Matrix V V ℝ) (h₁ h₂ : V) (α : ℝ) :
    (scaleSymmEdge A h₁ h₂ α)ᵀ = scaleSymmEdge Aᵀ h₁ h₂ α := by
  ext i j
  simp [scaleSymmEdge_apply, or_comm, and_comm]

/-- Symmetric edge scaling preserves matrix symmetry. -/
theorem isSymm_scaleSymmEdge {A : Matrix V V ℝ} (hA : A.IsSymm) (h₁ h₂ : V) (α : ℝ) :
    (scaleSymmEdge A h₁ h₂ α).IsSymm := by
  rw [Matrix.IsSymm, scaleSymmEdge_transpose, hA]

/-- Halves the undirected edge `{h₁, h₂}` (both `(h₁, h₂)` and `(h₂, h₁)`), matching
`\eqref{Atilde2}`. -/
noncomputable def halveSymmEdge (A : Matrix V V ℝ) (h₁ h₂ : V) : Matrix V V ℝ :=
  scaleSymmEdge A h₁ h₂ (1 / 2)

/-- Definitional unfolding of `halveSymmEdge`. -/
theorem halveSymmEdge_def (A : Matrix V V ℝ) (h₁ h₂ : V) :
    halveSymmEdge A h₁ h₂ = scaleSymmEdge A h₁ h₂ (1 / 2) := by rfl

/-- Entrywise evaluation of `halveSymmEdge`. -/
@[simp, grind =]
theorem halveSymmEdge_apply (A : Matrix V V ℝ) (h₁ h₂ : V) (i j : V) :
    halveSymmEdge A h₁ h₂ i j =
      if (i = h₁ ∧ j = h₂) ∨ (i = h₂ ∧ j = h₁) then (1 / 2) * A i j else A i j := by rfl

/-- Symmetric edge halving preserves matrix symmetry. -/
theorem isSymm_halveSymmEdge {A : Matrix V V ℝ} (hA : A.IsSymm) (h₁ h₂ : V) :
    (halveSymmEdge A h₁ h₂).IsSymm :=
  isSymm_scaleSymmEdge hA h₁ h₂ (1 / 2)

/-- Rank-two symmetric update formula `\eqref{Atilde2}`:
`halveSymmEdge A h₁ h₂ = A + (-A h₁ h₂ / 2) • (1_{h₁} 1_{h₂}ᵀ + 1_{h₂} 1_{h₁}ᵀ)`. -/
theorem halveSymmEdge_eq_add_vecMulVec {A : Matrix V V ℝ} (hA : A.IsSymm) {h₁ h₂ : V}
    (hdiag : h₁ ≠ h₂ ∨ A h₁ h₁ = 0) :
    halveSymmEdge A h₁ h₂ =
      A + (-A h₁ h₂ / 2) •
        (vecMulVec (Pi.single h₁ 1) (Pi.single h₂ 1) +
          vecMulVec (Pi.single h₂ 1) (Pi.single h₁ 1)) := by
  have hs : ∀ a b : V, (Pi.single a (1 : ℝ) : V → ℝ) b = if b = a then 1 else 0 :=
    fun a b ↦ Pi.single_apply a (1 : ℝ) b
  have haux : h₁ ≠ h₂ → ∀ i j : V,
      (if (i = h₁ ∧ j = h₂) ∨ (i = h₂ ∧ j = h₁) then (1 / 2) * A i j else A i j) =
        A i j + (-A h₁ h₂ / 2) *
          ((if i = h₁ then 1 else 0) * (if j = h₂ then 1 else 0) +
            (if i = h₂ then 1 else 0) * (if j = h₁ then 1 else 0)) := fun hne i j ↦ by
    by_cases hi1 : i = h₁
    · subst hi1
      have hi2 : i ≠ h₂ := hne
      by_cases hj2 : j = h₂
      · subst hj2; simp [hi2]; ring
      · simp [hi2, hj2]
    · by_cases hi2 : i = h₂
      · subst hi2
        by_cases hj1 : j = h₁
        · subst hj1
          have hsym_val : A i j = A j i := hA.apply j i
          simp [hi1, hsym_val]; ring
        · simp [hi1, hj1]
      · simp [hi1, hi2]
  ext i j
  rw [halveSymmEdge_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    vecMulVec_apply, vecMulVec_apply, hs, hs, hs, hs]
  rcases hdiag with hne | h0
  · exact haux hne i j
  · by_cases heq : h₁ = h₂
    · subst heq
      by_cases hi : i = h₁
      · subst hi
        by_cases hj : j = i
        · subst hj; simp [h0]
        · simp [hj]
      · simp [hi]
    · exact haux heq i j

/-- Scaling an edge by `0 ≤ α` preserves `IsSimpleWeightMatrix`. -/
theorem isSimpleWeightMatrix_scaleEdge {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (h₁ h₂ : V) {α : ℝ} (hα : 0 ≤ α) : IsSimpleWeightMatrix (scaleEdge A h₁ h₂ α) := by
  refine isSimpleWeightMatrix_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [scaleEdge_apply]; split_ifs
    · exact mul_nonneg hα (hA.nonneg h₁ h₂)
    · exact hA.nonneg i j
  · rw [scaleEdge_apply]; split_ifs
    · rcases ‹_› with ⟨rfl, rfl⟩; simp [hA.diag i]
    · exact hA.diag i

/-- Halving an edge preserves `IsSimpleWeightMatrix`. -/
theorem isSimpleWeightMatrix_halveEdge {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (h₁ h₂ : V) : IsSimpleWeightMatrix (halveEdge A h₁ h₂) :=
  isSimpleWeightMatrix_scaleEdge hA h₁ h₂ (by norm_num)

/-- Symmetric edge scaling by `0 ≤ α` preserves `IsSimpleWeightMatrix`. -/
theorem isSimpleWeightMatrix_scaleSymmEdge {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (h₁ h₂ : V) {α : ℝ} (hα : 0 ≤ α) : IsSimpleWeightMatrix (scaleSymmEdge A h₁ h₂ α) := by
  refine isSimpleWeightMatrix_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [scaleSymmEdge_apply]; split_ifs
    · exact mul_nonneg hα (hA.nonneg i j)
    · exact hA.nonneg i j
  · rw [scaleSymmEdge_apply]; split_ifs <;> simp [hA.diag i]

/-- Symmetric edge halving preserves `IsSimpleWeightMatrix`. -/
theorem isSimpleWeightMatrix_halveSymmEdge {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (h₁ h₂ : V) : IsSimpleWeightMatrix (halveSymmEdge A h₁ h₂) :=
  isSimpleWeightMatrix_scaleSymmEdge hA h₁ h₂ (by norm_num)

omit [DecidableEq V] in
private lemma reflTransGen_support_of_pos_imp {A B : Matrix V V ℝ}
    (hpos : ∀ x y, 0 < A x y → 0 < B x y) (hconn : A.IsStronglyConnected) :
    B.IsStronglyConnected := by
  rw [isStronglyConnected_iff] at hconn ⊢
  intro i j
  refine Relation.ReflTransGen.mono (fun x y h ↦ ?_) _ _ (hconn i j)
  rw [supportDigraph_adj] at h ⊢
  exact hpos x y h

/-- Scaling an edge by `0 < α` preserves strong connectivity. -/
theorem isStronglyConnected_scaleEdge {A : Matrix V V ℝ} (hconn : A.IsStronglyConnected)
    (h₁ h₂ : V) {α : ℝ} (hα : 0 < α) : (scaleEdge A h₁ h₂ α).IsStronglyConnected :=
  reflTransGen_support_of_pos_imp (fun x y h ↦ by
    rw [scaleEdge_apply]; split_ifs
    · rcases ‹_› with ⟨rfl, rfl⟩; exact mul_pos hα h
    · exact h) hconn

/-- Halving an edge preserves strong connectivity. -/
theorem isStronglyConnected_halveEdge {A : Matrix V V ℝ} (hconn : A.IsStronglyConnected)
    (h₁ h₂ : V) : (halveEdge A h₁ h₂).IsStronglyConnected :=
  isStronglyConnected_scaleEdge hconn h₁ h₂ (by norm_num)

/-- Symmetric edge scaling by `0 < α` preserves strong connectivity. -/
theorem isStronglyConnected_scaleSymmEdge {A : Matrix V V ℝ} (hconn : A.IsStronglyConnected)
    (h₁ h₂ : V) {α : ℝ} (hα : 0 < α) : (scaleSymmEdge A h₁ h₂ α).IsStronglyConnected :=
  reflTransGen_support_of_pos_imp (fun x y h ↦ by
    rw [scaleSymmEdge_apply]; split_ifs
    · exact mul_pos hα h
    · exact h) hconn

/-- Symmetric edge halving preserves strong connectivity. -/
theorem isStronglyConnected_halveSymmEdge {A : Matrix V V ℝ} (hconn : A.IsStronglyConnected)
    (h₁ h₂ : V) : (halveSymmEdge A h₁ h₂).IsStronglyConnected :=
  isStronglyConnected_scaleSymmEdge hconn h₁ h₂ (by norm_num)

end EdgePerturbations

/-! ### 2. Monotonicity under edge-weight reduction -/

section Monotonicity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Decreasing existing positive edge weights (`B x y ≤ A x y` and `0 < A x y → 0 < B x y`)
decreases every `k`-step min-plus path length entry
`pathLengthMatrix B k i j ≤ pathLengthMatrix A k i j`. -/
theorem pathLengthMatrix_le_of_le {A B : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hle : ∀ x y, B x y ≤ A x y) (hpos : ∀ x y, 0 < A x y → 0 < B x y) (k : ℕ) (i j : V) :
    pathLengthMatrix B k i j ≤ pathLengthMatrix A k i j := by
  induction k generalizing i j with
  | zero => rw [pathLengthMatrix_zero, pathLengthMatrix_zero]
  | succ k ih =>
    rw [pathLengthMatrix_succ_apply, pathLengthMatrix_succ_apply]
    refine Finset.le_inf fun h _ ↦ (Finset.inf_le (Finset.mem_univ h)).trans ?_
    refine add_le_add (ih i h) ?_
    by_cases hhj : h = j
    · subst hhj; rw [pathLengthMatrix_one_diag, pathLengthMatrix_one_diag]
    · rw [pathLengthMatrix_one_of_ne B hhj, pathLengthMatrix_one_of_ne A hhj]
      by_cases hA0 : A h j = 0
      · simp [hA0]
      · have hApos : 0 < A h j := lt_of_le_of_ne (hA.nonneg h j) (Ne.symm hA0)
        have hBpos : 0 < B h j := hpos h j hApos
        simp [hA0, hBpos.ne', WithTop.coe_le_coe.mpr (hle h j)]

/-- Decreasing existing positive edge weights increases every entry of
`reciprocalPathLengthMatrix`. -/
theorem reciprocalPathLengthMatrix_le_of_le {A B : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hB : IsSimpleWeightMatrix B) (hle : ∀ x y, B x y ≤ A x y)
    (hpos : ∀ x y, 0 < A x y → 0 < B x y) (k : ℕ) (i j : V) :
    reciprocalPathLengthMatrix A k i j ≤ reciprocalPathLengthMatrix B k i j := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases htop : pathLengthMatrix A k i j = ⊤
    · rw [reciprocalPathLengthMatrix_apply_of_top A k htop]
      exact reciprocalPathLengthMatrix_nonneg hB k i j
    · obtain ⟨r, hr_eq⟩ := WithTop.ne_top_iff_exists.mp htop
      have hA_pos_wt : 0 < r :=
        WithTop.coe_lt_coe.mp (hr_eq ▸ pathLengthMatrix_pos_of_ne hA k hij)
      have hBle : pathLengthMatrix B k i j ≤ (r : WithTop ℝ) :=
        hr_eq ▸ pathLengthMatrix_le_of_le hA hle hpos k i j
      obtain ⟨s, hs_eq⟩ :=
        WithTop.ne_top_iff_exists.mp (lt_of_le_of_lt hBle (WithTop.coe_lt_top r)).ne
      have hB_pos_wt : 0 < s :=
        WithTop.coe_lt_coe.mp (hs_eq ▸ pathLengthMatrix_pos_of_ne hB k hij)
      have hsr : s ≤ r := WithTop.coe_le_coe.mp (hs_eq ▸ hBle)
      rw [reciprocalPathLengthMatrix_apply_of_coe_pos A k hij hA_pos_wt hr_eq.symm,
        reciprocalPathLengthMatrix_apply_of_coe_pos B k hij hB_pos_wt hs_eq.symm]
      exact inv_anti₀ hB_pos_wt hsr

/-- Decreasing existing positive edge weights increases harmonic `K`-out-centrality. -/
theorem harmonicKOut_le_of_le {A B : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hB : IsSimpleWeightMatrix B) (hle : ∀ x y, B x y ≤ A x y)
    (hpos : ∀ x y, 0 < A x y → 0 < B x y) (K : ℕ) (i : V) :
    harmonicKOut A K i ≤ harmonicKOut B K i := by
  rw [harmonicKOut_def, harmonicKOut_def]
  exact Finset.sum_le_sum fun j _ ↦ reciprocalPathLengthMatrix_le_of_le hA hB hle hpos K i j

/-- Decreasing existing positive edge weights increases harmonic `K`-in-centrality. -/
theorem harmonicKIn_le_of_le {A B : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hB : IsSimpleWeightMatrix B) (hle : ∀ x y, B x y ≤ A x y)
    (hpos : ∀ x y, 0 < A x y → 0 < B x y) (K : ℕ) (j : V) :
    harmonicKIn A K j ≤ harmonicKIn B K j := by
  rw [harmonicKIn_def, harmonicKIn_def]
  exact Finset.sum_le_sum fun i _ ↦ reciprocalPathLengthMatrix_le_of_le hA hB hle hpos K i j

/-- Decreasing existing positive edge weights increases global `K`-efficiency. -/
theorem globalKEfficiency_le_of_le {A B : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hB : IsSimpleWeightMatrix B) (hle : ∀ x y, B x y ≤ A x y)
    (hpos : ∀ x y, 0 < A x y → 0 < B x y) (K : ℕ) :
    globalKEfficiency A K ≤ globalKEfficiency B K := by
  rw [globalKEfficiency_def, globalKEfficiency_def]
  refine div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      reciprocalPathLengthMatrix_le_of_le hA hB hle hpos K i j) ?_
  by_cases h0 : Fintype.card V = 0
  · simp [h0]
  · exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)))

/-- Decreasing existing positive edge weights increases global efficiency. -/
theorem globalEfficiency_le_of_le {A B : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hB : IsSimpleWeightMatrix B) (hle : ∀ x y, B x y ≤ A x y)
    (hpos : ∀ x y, 0 < A x y → 0 < B x y) :
    globalEfficiency A ≤ globalEfficiency B := by
  rw [globalEfficiency_def, globalEfficiency_def]
  exact globalKEfficiency_le_of_le hA hB hle hpos (Fintype.card V - 1)

/-- Decreasing existing positive edge weights decreases extended diameter. -/
theorem graphDiamTop_le_of_le [Nonempty V] {A B : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hle : ∀ x y, B x y ≤ A x y) (hpos : ∀ x y, 0 < A x y → 0 < B x y) :
    graphDiamTop B ≤ graphDiamTop A := by
  rw [graphDiamTop_def, graphDiamTop_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [eccentOutTop_def]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  calc pathLengthMatrix B (Fintype.card V - 1) i j
      ≤ pathLengthMatrix A (Fintype.card V - 1) i j :=
        pathLengthMatrix_le_of_le hA hle hpos _ i j
    _ ≤ eccentOutTop A i := by
        rw [eccentOutTop_def]; exact Finset.le_sup' _ (Finset.mem_univ j)
    _ ≤ Finset.univ.sup' Finset.univ_nonempty fun x ↦ eccentOutTop A x :=
        Finset.le_sup' _ (Finset.mem_univ i)

/-- Decreasing existing positive edge weights decreases real diameter under strong connectivity. -/
theorem graphDiam_le_of_le [Nonempty V] {A B : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hB : IsSimpleWeightMatrix B) (hconnA : A.IsStronglyConnected)
    (hle : ∀ x y, B x y ≤ A x y) (hpos : ∀ x y, 0 < A x y → 0 < B x y) :
    graphDiam B ≤ graphDiam A := by
  have hconnB : B.IsStronglyConnected := reflTransGen_support_of_pos_imp hpos hconnA
  rw [← WithTop.coe_le_coe, isStronglyConnected_coe_graphDiam hB hconnB,
    isStronglyConnected_coe_graphDiam hA hconnA]
  exact graphDiamTop_le_of_le hA hle hpos

/-- Decreasing existing positive edge weights decreases average shortest path length under strong
connectivity. -/
theorem avgShortestPathLength_le_of_le {A B : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hB : IsSimpleWeightMatrix B) (hconnA : A.IsStronglyConnected)
    (hle : ∀ x y, B x y ≤ A x y) (hpos : ∀ x y, 0 < A x y → 0 < B x y) :
    avgShortestPathLength B ≤ avgShortestPathLength A := by
  have hconnB : B.IsStronglyConnected := reflTransGen_support_of_pos_imp hpos hconnA
  rw [avgShortestPathLength_def, avgShortestPathLength_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) ?_
  · rw [← pathLengthMatrixReal_apply, ← pathLengthMatrixReal_apply, ← WithTop.coe_le_coe,
      isStronglyConnected_coe_pathLengthMatrixReal hB hconnB i j,
      isStronglyConnected_coe_pathLengthMatrixReal hA hconnA i j]
    exact pathLengthMatrix_le_of_le hA hle hpos _ i j
  · by_cases h0 : Fintype.card V = 0
    · simp [h0]
    · exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)))

/-- Halving a directed edge weight increases global `K`-efficiency. -/
theorem globalKEfficiency_le_halveEdge {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (h₁ h₂ : V) (K : ℕ) :
    globalKEfficiency A K ≤ globalKEfficiency (halveEdge A h₁ h₂) K :=
  globalKEfficiency_le_of_le hA (isSimpleWeightMatrix_halveEdge hA h₁ h₂)
    (fun x y ↦ by
      rw [halveEdge_apply]; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; linarith [hA.nonneg x y]
      · exact le_rfl)
    (fun x y h ↦ by
      rw [halveEdge_apply]; split_ifs with h'
      · rcases h' with ⟨rfl, rfl⟩; linarith
      · exact h) K

/-- Halving an undirected edge weight increases global `K`-efficiency. -/
theorem globalKEfficiency_le_halveSymmEdge {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (h₁ h₂ : V) (K : ℕ) :
    globalKEfficiency A K ≤ globalKEfficiency (halveSymmEdge A h₁ h₂) K :=
  globalKEfficiency_le_of_le hA (isSimpleWeightMatrix_halveSymmEdge hA h₁ h₂)
    (fun x y ↦ by rw [halveSymmEdge_apply]; split_ifs <;> linarith [hA.nonneg x y])
    (fun x y h ↦ by rw [halveSymmEdge_apply]; split_ifs <;> linarith) K

/-- Halving a directed edge weight decreases real diameter under strong connectivity. -/
theorem graphDiam_halveEdge_le [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hconn : A.IsStronglyConnected) (h₁ h₂ : V) :
    graphDiam (halveEdge A h₁ h₂) ≤ graphDiam A :=
  graphDiam_le_of_le hA (isSimpleWeightMatrix_halveEdge hA h₁ h₂) hconn
    (fun x y ↦ by
      rw [halveEdge_apply]; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; linarith [hA.nonneg x y]
      · exact le_rfl)
    (fun x y h ↦ by
      rw [halveEdge_apply]; split_ifs with h'
      · rcases h' with ⟨rfl, rfl⟩; linarith
      · exact h)

/-- Halving an undirected edge weight decreases real diameter under strong connectivity. -/
theorem graphDiam_halveSymmEdge_le [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hconn : A.IsStronglyConnected) (h₁ h₂ : V) :
    graphDiam (halveSymmEdge A h₁ h₂) ≤ graphDiam A :=
  graphDiam_le_of_le hA (isSimpleWeightMatrix_halveSymmEdge hA h₁ h₂) hconn
    (fun x y ↦ by rw [halveSymmEdge_apply]; split_ifs <;> linarith [hA.nonneg x y])
    (fun x y h ↦ by rw [halveSymmEdge_apply]; split_ifs <;> linarith)

/-- **Section 1 (lines 227–228)**: for `1 < K < n - 1`, `A^{K,\star}` need not satisfy the
triangle inequality. On `pathGraph 4` at `K = 2`, `a_{03}^{(2,\star)} = ⊤` exceeds
`a_{02}^{(2,\star)} + a_{23}^{(2,\star)} = 2 + 1 = 3`. -/
theorem not_triangle_pathLengthMatrix_of_lt :
    let A := (pathGraph 4).adjMatrix ℝ
    pathLengthMatrix A 2 0 2 + pathLengthMatrix A 2 2 3 < pathLengthMatrix A 2 0 3 := by
  intro A
  have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have h23_adj : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  have h02 : (pathGraph 4).edist 0 2 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by simp [pathGraph_adj],
      ⟨1, ((pathGraph 4).mem_commonNeighbors).mpr ⟨h01, h12.symm⟩⟩⟩
  have h23 : (pathGraph 4).edist 2 3 = 1 := edist_eq_one_iff_adj.mpr h23_adj
  have h03 : (2 : ℕ∞) < (pathGraph 4).edist 0 3 := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq2
    · have hle1 : (pathGraph 4).edist 0 3 ≤ 1 := Order.le_of_lt_add_one hlt
      rcases lt_or_eq_of_le hle1 with h0 | h1
      · have he0 : (pathGraph 4).edist 0 3 = 0 := by
          rw [← bot_eq_zero]; exact le_bot_iff.mp (Order.le_of_lt_add_one h0)
        exact (by decide : (0 : Fin 4) ≠ 3) (edist_eq_zero_iff.mp he0)
      · have hadj03 := edist_eq_one_iff_adj.mp h1
        simp [pathGraph_adj] at hadj03
    · obtain ⟨_, _, w, hw⟩ := edist_eq_two_iff.mp heq2
      rw [mem_commonNeighbors] at hw
      fin_cases w <;> simp [pathGraph_adj] at hw
  have hm02 : pathLengthMatrix A 2 0 2 = ((2 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_adjMatrix_eq_edist_of_le (pathGraph 4) (h02 ▸ le_rfl), h02]; rfl
  have hm23 : pathLengthMatrix A 2 2 3 = ((1 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_adjMatrix_eq_edist_of_le (pathGraph 4) (h23 ▸ by decide), h23]
    simp
  have hm03 : pathLengthMatrix A 2 0 3 = ⊤ :=
    pathLengthMatrix_adjMatrix_eq_top_of_lt (pathGraph 4) h03
  rw [hm02, hm23, hm03, ← WithTop.coe_add]
  exact WithTop.coe_lt_top _

end Monotonicity

/-! ### 3. Strict diameter decrease under edge perturbation (`\label{s4}` intro) -/

section StrictDiameterDecrease

variable {V : Type*}

/-- Predicate asserting that directed walk `p` traverses the arc `(u, v)`. -/
def arrowWalkUsesArc {Q : V → V → Type*} (u v : V) :
    ∀ {a b : V}, TauCeti.ArrowWalk Q a b → Prop
  | _, _, @Quiver.Path.nil _ .(_) _ => False
  | _, _, @Quiver.Path.cons _ .(_) _ x y p _ => (x = u ∧ y = v) ∨ arrowWalkUsesArc u v p

/-- The empty walk traverses no arc. -/
@[simp]
theorem arrowWalkUsesArc_nil {Q : V → V → Type*} (u v a : V) :
    arrowWalkUsesArc u v (@Quiver.Path.nil V ⟨Q⟩ a) ↔ False := by
  simp [arrowWalkUsesArc]

/-- A non-empty walk traverses `(u, v)` iff its final step is `(u, v)` or its prefix does. -/
@[simp]
theorem arrowWalkUsesArc_cons {Q : V → V → Type*} (u v : V) {a x y : V}
    (p : TauCeti.ArrowWalk Q a x) (e : Q x y) :
    arrowWalkUsesArc u v (@Quiver.Path.cons V ⟨Q⟩ a x y p e) ↔
      (x = u ∧ y = v) ∨ arrowWalkUsesArc u v p := by
  simp [arrowWalkUsesArc]

private def mapArrowWalk {A B : Matrix V V ℝ} (hpos : ∀ x y, 0 < A x y → 0 < B x y) {a : V} :
    ∀ {b : V}, TauCeti.ArrowWalk A.supportDigraph.AdjHom a b →
      TauCeti.ArrowWalk B.supportDigraph.AdjHom a b
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ x y p e =>
    TauCeti.ArrowWalk.cons (mapArrowWalk hpos p) ⟨hpos x y e.down⟩

private lemma length_mapArrowWalk {A B : Matrix V V ℝ} (hpos : ∀ x y, 0 < A x y → 0 < B x y)
    {a b : V} (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom a b) :
    (mapArrowWalk hpos p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons x y p e ih =>
    change TauCeti.ArrowWalk.length (mapArrowWalk hpos p) + 1 =
      TauCeti.ArrowWalk.length p + 1
    rw [ih]

private lemma arrowWalkWeight_mapArrowWalk_le {A B : Matrix V V ℝ}
    (hpos : ∀ x y, 0 < A x y → 0 < B x y) (hle : ∀ x y, B x y ≤ A x y) {a b : V}
    (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom a b) :
    arrowWalkWeight B (mapArrowWalk hpos p) ≤ arrowWalkWeight A p := by
  induction p with
  | nil => simp [mapArrowWalk]
  | @cons x y p e ih =>
    simp only [mapArrowWalk, arrowWalkWeight_cons]
    exact add_le_add ih (hle x y)

private lemma arrowWalkWeight_mapArrowWalk_scaleEdge_lt [DecidableEq V] {A : Matrix V V ℝ}
    {u v : V} (huv : 0 < A u v) {α : ℝ} (hαpos : 0 < α) (hα : α < 1) {a b : V}
    (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom a b) (hp : arrowWalkUsesArc u v p) :
    arrowWalkWeight (scaleEdge A u v α)
      (mapArrowWalk (fun x y h ↦ by
        rw [scaleEdge_apply]; split_ifs
        · rcases ‹_› with ⟨rfl, rfl⟩; exact mul_pos hαpos h
        · exact h) p) < arrowWalkWeight A p := by
  have hle : ∀ x y, scaleEdge A u v α x y ≤ A x y := fun x y ↦ by
    rw [scaleEdge_apply]; split_ifs
    · rcases ‹_› with ⟨rfl, rfl⟩; nlinarith
    · exact le_rfl
  induction p with
  | nil => exact (arrowWalkUsesArc_nil u v a |>.mp hp).elim
  | @cons x y p e ih =>
    simp only [mapArrowWalk, arrowWalkWeight_cons]
    rw [arrowWalkUsesArc_cons] at hp
    rcases hp with ⟨rfl, rfl⟩ | hp'
    · have hlt : scaleEdge A x y α x y < A x y := by rw [scaleEdge_apply]; simp; nlinarith
      exact add_lt_add_of_le_of_lt (arrowWalkWeight_mapArrowWalk_le _ hle p) hlt
    · exact add_lt_add_of_lt_of_le (ih hp') (hle x y)

private lemma arrowWalkWeight_mapArrowWalk_scaleSymmEdge_lt [DecidableEq V] {A : Matrix V V ℝ}
    (hAsym : A.IsSymm) {u v : V} (huv : 0 < A u v) {α : ℝ} (hαpos : 0 < α) (hα : α < 1)
    {a b : V} (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom a b)
    (hp : arrowWalkUsesArc u v p ∨ arrowWalkUsesArc v u p) :
    arrowWalkWeight (scaleSymmEdge A u v α)
      (mapArrowWalk (fun x y h ↦ by
        rw [scaleSymmEdge_apply]; split_ifs
        · exact mul_pos hαpos h
        · exact h) p) < arrowWalkWeight A p := by
  have hvu : 0 < A v u := by
    have hsym_uv : A v u = A u v := hAsym.apply u v
    linarith
  have hle : ∀ x y, scaleSymmEdge A u v α x y ≤ A x y := fun x y ↦ by
    rw [scaleSymmEdge_apply]; split_ifs with hcond
    · rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    · exact le_rfl
  induction p with
  | nil =>
    rcases hp with h | h <;> exact (arrowWalkUsesArc_nil _ _ a |>.mp h).elim
  | @cons x y p e ih =>
    simp only [mapArrowWalk, arrowWalkWeight_cons]
    rw [arrowWalkUsesArc_cons, arrowWalkUsesArc_cons] at hp
    have hstep : ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∨
        (arrowWalkUsesArc u v p ∨ arrowWalkUsesArc v u p) := by tauto
    rcases hstep with hcur | hp'
    · have hpos_xy : 0 < A x y := by
        rcases hcur with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact hvu
      have hlt : scaleSymmEdge A u v α x y < A x y := by
        rw [scaleSymmEdge_apply]; simp only [hcur, ↓reduceIte]; nlinarith
      exact add_lt_add_of_le_of_lt (arrowWalkWeight_mapArrowWalk_le _ hle p) hlt
    · exact add_lt_add_of_lt_of_le (ih hp') (hle x y)

/-- **Section 4 intro (lines 639–644)**: if `(u, v)` (`0 < A u v`) belongs to every simple
shortest path between every pair `(i, j)` attaining the diameter `graphDiam A`, then scaling
`A u v` by `α ∈ (0, 1)` strictly decreases the diameter. -/
theorem graphDiam_scaleEdge_lt [Fintype V] [DecidableEq V] [Nontrivial V] {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hconn : A.IsStronglyConnected) {u v : V} (huv : 0 < A u v)
    {α : ℝ} (hαpos : 0 < α) (hα : α < 1)
    (hcrit : ∀ i j : V, pathLengthMatrix A (Fintype.card V - 1) i j = graphDiamTop A →
      ∀ p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j,
        p.IsPath → (arrowWalkWeight A p : WithTop ℝ) = graphDiamTop A →
          arrowWalkUsesArc u v p) :
    graphDiam (scaleEdge A u v α) < graphDiam A := by
  have hB : IsSimpleWeightMatrix (scaleEdge A u v α) :=
    isSimpleWeightMatrix_scaleEdge hA u v hαpos.le
  have hconnB : (scaleEdge A u v α).IsStronglyConnected :=
    isStronglyConnected_scaleEdge hconn u v hαpos
  have hpos_imp : ∀ x y, 0 < A x y → 0 < scaleEdge A u v α x y := fun x y h ↦ by
    rw [scaleEdge_apply]; split_ifs with hc
    · rcases hc with ⟨rfl, rfl⟩; exact mul_pos hαpos h
    · exact h
  have hle_imp : ∀ x y, scaleEdge A u v α x y ≤ A x y := fun x y ↦ by
    rw [scaleEdge_apply]; split_ifs with hc
    · rcases hc with ⟨rfl, rfl⟩; nlinarith
    · exact le_rfl
  rw [← WithTop.coe_lt_coe, isStronglyConnected_coe_graphDiam hB hconnB,
    isStronglyConnected_coe_graphDiam hA hconn]
  rw [graphDiamTop_def]
  refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
  rw [eccentOutTop_def]
  refine (Finset.sup'_lt_iff ⟨i, Finset.mem_univ i⟩).mpr fun j _ ↦ ?_
  have hle_ecc : pathLengthMatrix A (Fintype.card V - 1) i j ≤ eccentOutTop A i := by
    rw [eccentOutTop_def]
    exact Finset.le_sup' (fun y ↦ pathLengthMatrix A (Fintype.card V - 1) i y) (Finset.mem_univ j)
  have hle_diam : pathLengthMatrix A (Fintype.card V - 1) i j ≤ graphDiamTop A := by
    rw [graphDiamTop_def]
    exact hle_ecc.trans (Finset.le_sup' (fun x ↦ eccentOutTop A x) (Finset.mem_univ i))
  rcases hle_diam.lt_or_eq with hlt | heq
  · exact (pathLengthMatrix_le_of_le hA hle_imp hpos_imp (Fintype.card V - 1) i j).trans_lt hlt
  · have hlt_top : pathLengthMatrix A (Fintype.card V - 1) i j < ⊤ :=
      isStronglyConnected_pathLengthMatrix_lt_top hA hconn i j
    obtain ⟨p, hp_path, hp_len, hp_wt⟩ :=
      exists_isPath_arrowWalkWeight_eq_pathLengthMatrix hA hlt_top
    have hp_wt' : (arrowWalkWeight A p : WithTop ℝ) = graphDiamTop A := hp_wt.trans heq
    have huses := hcrit i j heq p hp_path hp_wt'
    let pB := mapArrowWalk hpos_imp p
    have hpB_len : pB.length ≤ Fintype.card V - 1 := by
      rw [length_mapArrowWalk]; exact hp_len
    have hpB_lt : arrowWalkWeight (scaleEdge A u v α) pB < arrowWalkWeight A p :=
      arrowWalkWeight_mapArrowWalk_scaleEdge_lt huv hαpos hα p huses
    calc pathLengthMatrix (scaleEdge A u v α) (Fintype.card V - 1) i j
        ≤ (arrowWalkWeight (scaleEdge A u v α) pB : WithTop ℝ) :=
          pathLengthMatrix_le_arrowWalkWeight hB pB hpB_len
      _ < (arrowWalkWeight A p : WithTop ℝ) := WithTop.coe_lt_coe.mpr hpB_lt
      _ = graphDiamTop A := hp_wt'

/-- **Section 4 intro (symmetric version)**: if `A` is symmetric and every simple shortest path
between every diameter-attaining pair uses `(u, v)` or `(v, u)` (`0 < A u v`), then scaling
`{u, v}` by `α ∈ (0, 1)` strictly decreases `graphDiam`. -/
theorem graphDiam_scaleSymmEdge_lt [Fintype V] [DecidableEq V] [Nontrivial V] {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hsym : A.IsSymm) (hconn : A.IsStronglyConnected)
    {u v : V} (huv : 0 < A u v) {α : ℝ} (hαpos : 0 < α) (hα : α < 1)
    (hcrit : ∀ i j : V, pathLengthMatrix A (Fintype.card V - 1) i j = graphDiamTop A →
      ∀ p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j,
        p.IsPath → (arrowWalkWeight A p : WithTop ℝ) = graphDiamTop A →
          arrowWalkUsesArc u v p ∨ arrowWalkUsesArc v u p) :
    graphDiam (scaleSymmEdge A u v α) < graphDiam A := by
  have hB : IsSimpleWeightMatrix (scaleSymmEdge A u v α) :=
    isSimpleWeightMatrix_scaleSymmEdge hA u v hαpos.le
  have hconnB : (scaleSymmEdge A u v α).IsStronglyConnected :=
    isStronglyConnected_scaleSymmEdge hconn u v hαpos
  have hpos_imp : ∀ x y, 0 < A x y → 0 < scaleSymmEdge A u v α x y := fun x y h ↦ by
    rw [scaleSymmEdge_apply]; split_ifs
    · exact mul_pos hαpos h
    · exact h
  have hle_imp : ∀ x y, scaleSymmEdge A u v α x y ≤ A x y := fun x y ↦ by
    rw [scaleSymmEdge_apply]; split_ifs
    · nlinarith [hA.nonneg x y]
    · exact le_rfl
  rw [← WithTop.coe_lt_coe, isStronglyConnected_coe_graphDiam hB hconnB,
    isStronglyConnected_coe_graphDiam hA hconn]
  rw [graphDiamTop_def]
  refine (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
  rw [eccentOutTop_def]
  refine (Finset.sup'_lt_iff ⟨i, Finset.mem_univ i⟩).mpr fun j _ ↦ ?_
  have hle_ecc : pathLengthMatrix A (Fintype.card V - 1) i j ≤ eccentOutTop A i := by
    rw [eccentOutTop_def]
    exact Finset.le_sup' (fun y ↦ pathLengthMatrix A (Fintype.card V - 1) i y) (Finset.mem_univ j)
  have hle_diam : pathLengthMatrix A (Fintype.card V - 1) i j ≤ graphDiamTop A := by
    rw [graphDiamTop_def]
    exact hle_ecc.trans (Finset.le_sup' (fun x ↦ eccentOutTop A x) (Finset.mem_univ i))
  rcases hle_diam.lt_or_eq with hlt | heq
  · exact (pathLengthMatrix_le_of_le hA hle_imp hpos_imp (Fintype.card V - 1) i j).trans_lt hlt
  · have hlt_top : pathLengthMatrix A (Fintype.card V - 1) i j < ⊤ :=
      isStronglyConnected_pathLengthMatrix_lt_top hA hconn i j
    obtain ⟨p, hp_path, hp_len, hp_wt⟩ :=
      exists_isPath_arrowWalkWeight_eq_pathLengthMatrix hA hlt_top
    have hp_wt' : (arrowWalkWeight A p : WithTop ℝ) = graphDiamTop A := hp_wt.trans heq
    have huses := hcrit i j heq p hp_path hp_wt'
    let pB := mapArrowWalk hpos_imp p
    have hpB_len : pB.length ≤ Fintype.card V - 1 := by
      rw [length_mapArrowWalk]; exact hp_len
    have hpB_lt : arrowWalkWeight (scaleSymmEdge A u v α) pB < arrowWalkWeight A p :=
      arrowWalkWeight_mapArrowWalk_scaleSymmEdge_lt hsym huv hαpos hα p huses
    calc pathLengthMatrix (scaleSymmEdge A u v α) (Fintype.card V - 1) i j
        ≤ (arrowWalkWeight (scaleSymmEdge A u v α) pB : WithTop ℝ) :=
          pathLengthMatrix_le_arrowWalkWeight hB pB hpB_len
      _ < (arrowWalkWeight A p : WithTop ℝ) := WithTop.coe_lt_coe.mpr hpB_lt
      _ = graphDiamTop A := hp_wt'

private lemma arrowWalkUsesArc_of_unique_out {Q : V → V → Type*} {u v : V}
    (huniq : ∀ w, Q u w → w = v) :
    ∀ {b : V} (p : TauCeti.ArrowWalk Q u b), u ≠ b → arrowWalkUsesArc u v p := by
  intro b p hub
  induction p with
  | nil => exact (hub rfl).elim
  | @cons x y q e ih =>
    by_cases hux : u = x
    · subst hux
      rw [arrowWalkUsesArc_cons]
      exact Or.inl ⟨rfl, huniq y e⟩
    · rw [arrowWalkUsesArc_cons]
      exact Or.inr (ih hux)

private lemma arrowWalkUsesArc_of_unique_in {Q : V → V → Type*} {u v : V}
    (huniq : ∀ w, Q w u → w = v) {a : V}
    (p : TauCeti.ArrowWalk Q a u) (hau : a ≠ u) : arrowWalkUsesArc v u p := by
  cases p with
  | nil => exact (hau rfl).elim
  | @cons x _ _ e =>
    rw [arrowWalkUsesArc_cons]
    exact Or.inl ⟨huniq x e, rfl⟩

/-- **Section 5, Example 6 (lines 986–994)**: in an unweighted connected simple graph `G` with
`[Nontrivial V]`, if vertex `u` has degree `1` (`G.degree u = 1`, unique neighbor `v`) and every
pair `(i, j)` attaining `G.dist i j = G.diam` satisfies `i = u ∨ j = u`, then halving the edge
`{u, v}` strictly decreases the diameter
(`graphDiam (halveSymmEdge (G.adjMatrix ℝ) u v) < G.diam`). -/
theorem graphDiam_halveSymmEdge_of_degree_one [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {u v : V}
    (hdeg : G.degree u = 1) (hadj : G.Adj u v)
    (hpair : ∀ i j : V, G.dist i j = G.diam → i = u ∨ j = u) :
    graphDiam (halveSymmEdge (G.adjMatrix ℝ) u v) < (G.diam : ℝ) := by
  have hA : IsSimpleWeightMatrix (G.adjMatrix ℝ) := isSimpleWeightMatrix_adjMatrix G
  have hsym : (G.adjMatrix ℝ).IsSymm := isSymm_adjMatrix G
  have hconn : (G.adjMatrix ℝ).IsStronglyConnected := connected_isStronglyConnected_adjMatrix hG
  have huv : 0 < (G.adjMatrix ℝ) u v := by simp [SimpleGraph.adjMatrix_apply, hadj]
  have huniq : ∀ w : V, (G.adjMatrix ℝ).supportDigraph.AdjHom u w → w = v := fun w hw ↦ by
    have hadjw : G.Adj u w := by
      have hpos : 0 < (G.adjMatrix ℝ) u w := hw.down
      rw [SimpleGraph.adjMatrix_apply] at hpos
      by_contra hnot; simp [hnot] at hpos
    have hmem_v : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
    have hmem_w : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hadjw
    have hcard : (G.neighborFinset u).card = 1 := by
      rwa [← G.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    rw [hz] at hmem_v hmem_w
    simp_all
  have huniq_in : ∀ w : V, (G.adjMatrix ℝ).supportDigraph.AdjHom w u → w = v := fun w hw ↦ by
    have hadjwu : G.Adj w u := by
      have hpos : 0 < (G.adjMatrix ℝ) w u := hw.down
      rw [SimpleGraph.adjMatrix_apply] at hpos
      by_contra hnot; simp [hnot] at hpos
    have hadjuw : (G.adjMatrix ℝ).supportDigraph.AdjHom u w :=
      ⟨by rw [Matrix.supportDigraph_adj, SimpleGraph.adjMatrix_apply]; simp [hadjwu.symm]⟩
    exact huniq w hadjuw
  have hdiam_pos : 1 ≤ G.diam := by
    have hne : G.diam ≠ 0 := G.connected_iff_diam_ne_zero.mp hG
    omega
  rw [← graphDiam_adjMatrix G]
  refine graphDiam_scaleSymmEdge_lt hA hsym hconn huv (by norm_num) (by norm_num)
    fun i j hij p _ _ ↦ ?_
  have hdist_eq : (G.dist i j : ℝ) = (G.diam : ℝ) := by
    have h1 : (pathLengthMatrix (G.adjMatrix ℝ) (Fintype.card V - 1) i j) =
        ((G.dist i j : ℝ) : WithTop ℝ) := by
      rw [pathLengthMatrix_adjMatrix_eq_edist G le_rfl i j, ← (hG i j).coe_dist_eq_edist]; rfl
    have h2 : graphDiamTop (G.adjMatrix ℝ) = ((G.diam : ℝ) : WithTop ℝ) := by
      rw [← graphDiam_adjMatrix G, isStronglyConnected_coe_graphDiam hA hconn]
    exact WithTop.coe_eq_coe.mp (h1.symm.trans (hij.trans h2))
  have hdist_nat : G.dist i j = G.diam := Nat.cast_injective hdist_eq
  have hij_ne : i ≠ j := fun h ↦ by subst h; simp at hdist_nat; omega
  rcases hpair i j hdist_nat with rfl | rfl
  · exact Or.inl (arrowWalkUsesArc_of_unique_out huniq p hij_ne)
  · exact Or.inr (arrowWalkUsesArc_of_unique_in huniq_in p hij_ne)

/-- **Example 3 (`\label{ex3}`, line 648)**: the edge `1 ↔ 2` of `graphG2` (`P_3`) is a bridge;
removing it disconnects vertex `1` from vertex `0`. -/
theorem graphG2_isBridge :
    graphG2.IsBridge s(1, 2) ∧ ¬ (graphG2.deleteEdges {s(1, 2)}).Reachable 0 1 := by
  have hno : ∀ z : Fin 3, ¬ (graphG2.deleteEdges {s(1, 2)}).Adj 1 z := fun z hz ↦ by
    rw [deleteEdges_adj] at hz
    have h1z : graphG2.Adj 1 z := hz.1
    have hne : s(1, z) ≠ s(1, 2) := by simpa using hz.2
    fin_cases z
    · simp [graphG2_adj] at h1z
    · exact h1z.ne rfl
    · exact hne rfl
  refine ⟨isBridge_iff.mpr fun ⟨w⟩ ↦ ?_, fun ⟨w⟩ ↦ ?_⟩
  · cases w with
    | cons hadj _ => exact hno _ hadj
  · cases w.reverse with
    | cons hadj _ => exact hno _ hadj

end StrictDiameterDecrease

end Papers.arxiv_2305_07978
