module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazia'Ayn Babul, Renaud Lambiotte, "SHEEP:
   Signed Hamiltonian Eigenvector Embedding for Proximity", arXiv:2302.07129 (v1),
   https://arxiv.org/abs/2302.07129. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07129.StrongBalance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frustration Under Two-Edge Switching and Theorem 3

This module formalizes Theorem 3 (Section IV.A and Appendix A, Eqs. 12 and 30–38) of Babul and
Lambiotte (`arXiv:2302.07129v1`), proving that flipping a positive edge and a negative edge in a
strongly balanced `n`-complete signed graph strictly increases the ground state energy whenever
`|V₁|, |V₂| > 2` (hence `n > 4`), together with boundary sharpness on `Fin 3` and joint
non-vacuity on `Fin 6`.

## Main declarations

* `flipTwoEdges`, `switchPerturbationMatrix`, `repellingLaplacian_flipTwoEdges`: two-edge sign
  switching and its exact rank-two update to `repellingLaplacian` (Eq. 30).
* `theorem_three_frustrated_groundStateEnergy_gt`,
  `theorem_three_frustrated_groundStateEnergy_gt_right`: strict ground state energy increase
  `E⁰(G) < E⁰(flipTwoEdges G u₀ u₁ u₂ u₃)` when `|V₁|, |V₂| > 2` (Theorem 3, Eqs. 12 & 30–38).
* `exists_frustrated_switch_groundStateEnergy_eq_of_small`: boundary sharpness witness on `Fin 3`
  (`|V₁| = 2`, `|V₂| = 1`) where two-edge switching preserves `E⁰ = -3`.
* `exists_theorem_three_witness_fin_six`: joint non-vacuity witness on `Fin 6` (`|V₁| = |V₂| = 3`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.07129v1`):
* Section IV.A, Theorem 3 & Appendix A (Eqs. 12, 30–38): `flipTwoEdges`,
  `switchPerturbationMatrix`, `repellingLaplacian_flipTwoEdges`,
  `theorem_three_frustrated_groundStateEnergy_gt`,
  `theorem_three_frustrated_groundStateEnergy_gt_right`,
  `exists_frustrated_switch_groundStateEnergy_eq_of_small`,
  `exists_theorem_three_witness_fin_six`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2302_07129

/-! ### 4. Theorem 3: Frustration Strictly Increases Ground State Energy -/

section TheoremThree

variable {V : Type*}

/-- Signed graph obtained from `G` by flipping (negating) the signs of the two unordered pairs
`s(u₀, u₁)` and `s(u₂, u₃)`, leaving all other edges and diagonal loop weights unchanged. -/
@[expose] def flipTwoEdges [DecidableEq V] (G : SimpleGraph.LoopedSignedGraph V)
    (u₀ u₁ u₂ u₃ : V) : SimpleGraph.LoopedSignedGraph V where
  weight e :=
    if ¬ e.IsDiag ∧ (e = s(u₀, u₁) ∨ e = s(u₂, u₃)) then (G.weight e).map (-·) else G.weight e

/-- Definitional unfolding of `flipTwoEdges`. -/
lemma flipTwoEdges_def [DecidableEq V] (G : SimpleGraph.LoopedSignedGraph V) (u₀ u₁ u₂ u₃ : V) :
    flipTwoEdges G u₀ u₁ u₂ u₃ =
      ⟨fun e ↦
        if ¬ e.IsDiag ∧ (e = s(u₀, u₁) ∨ e = s(u₂, u₃)) then (G.weight e).map (-·)
        else G.weight e⟩ := rfl

private lemma matrixWeight_flipTwoEdges [DecidableEq V] (G : SimpleGraph.LoopedSignedGraph V)
    (u₀ u₁ u₂ u₃ a b : V) :
    (flipTwoEdges G u₀ u₁ u₂ u₃).matrixWeight a b =
      if a ≠ b ∧ (s(a, b) = s(u₀, u₁) ∨ s(a, b) = s(u₂, u₃)) then
        -G.matrixWeight a b
      else G.matrixWeight a b := by
  simp only [SimpleGraph.LoopedSignedGraph.matrixWeight_def, flipTwoEdges_def,
    Sym2.mk_isDiag_iff]
  split_ifs <;> simp

/-- Switching perturbation matrix `L^{switch} = -L^{shift}_{u₀,u₁} + L^{shift}_{u₂,u₃}`
(Eq. 30) associated with flipping a positive edge `(u₀, u₁)` and a negative edge `(u₂, u₃)`. -/
@[expose] def switchPerturbationMatrix [DecidableEq V] (u₀ u₁ u₂ u₃ : V) : Matrix V V ℝ :=
  -edgeFlipShiftMatrix u₀ u₁ + edgeFlipShiftMatrix u₂ u₃

/-- Definitional unfolding of `switchPerturbationMatrix`. -/
lemma switchPerturbationMatrix_def [DecidableEq V] (u₀ u₁ u₂ u₃ : V) :
    switchPerturbationMatrix u₀ u₁ u₂ u₃ =
      -edgeFlipShiftMatrix u₀ u₁ + edgeFlipShiftMatrix u₂ u₃ := rfl

private lemma sym2_mk_eq_mk_iff (a b c d : V) :
    s(a, b) = s(c, d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := Sym2.eq_iff

/-- Repelling Laplacian update under switching a positive edge `(u₀, u₁)` (`matrixWeight = 1`)
and a negative edge `(u₂, u₃)` (`matrixWeight = -1`) in a loopless signed graph (Eq. 30). -/
theorem repellingLaplacian_flipTwoEdges [Fintype V] [DecidableEq V]
    {G : SimpleGraph.LoopedSignedGraph V} (hloop : IsLoopless G)
    {u₀ u₁ u₂ u₃ : V} (hpos : G.matrixWeight u₀ u₁ = 1) (hneg : G.matrixWeight u₂ u₃ = -1) :
    repellingLaplacian (flipTwoEdges G u₀ u₁ u₂ u₃) =
      repellingLaplacian G + switchPerturbationMatrix u₀ u₁ u₂ u₃ := by
  have hu₀₁ : u₀ ≠ u₁ := by
    intro h; subst h; have h0 := hloop u₀; rw [SimpleGraph.LoopedSignedGraph.loopWeight_def] at h0
    omega
  have hu₂₃ : u₂ ≠ u₃ := by
    intro h; subst h; have h0 := hloop u₂; rw [SimpleGraph.LoopedSignedGraph.loopWeight_def] at h0
    omega
  have hne_pair : s(u₀, u₁) ≠ s(u₂, u₃) := by
    intro h
    have hmw : G.matrixWeight u₀ u₁ = G.matrixWeight u₂ u₃ := by
      simp [SimpleGraph.LoopedSignedGraph.matrixWeight_def, h]
    omega
  have hadj_diff : ∀ a b : V,
      adjMatrix (flipTwoEdges G u₀ u₁ u₂ u₃) a b - adjMatrix G a b =
        (if (a = u₀ ∧ b = u₁) ∨ (a = u₁ ∧ b = u₀) then (-2 : ℝ) else 0) +
          if (a = u₂ ∧ b = u₃) ∨ (a = u₃ ∧ b = u₂) then (2 : ℝ) else 0 := by
    intro a b; classical
    simp only [adjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply,
      matrixWeight_flipTwoEdges, sym2_mk_eq_mk_iff]
    by_cases hab : a = b
    · subst hab; have h0 : G.matrixWeight a a = 0 := hloop a
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, h0, Int.cast_zero, sub_self]
      by_cases h1 : (a = u₀ ∧ a = u₁) ∨ (a = u₁ ∧ a = u₀)
      · rcases h1 with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact absurd h hu₀₁
        · exact absurd h hu₀₁.symm
      · by_cases h2 : (a = u₂ ∧ a = u₃) ∨ (a = u₃ ∧ a = u₂)
        · rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact absurd h hu₂₃
          · exact absurd h hu₂₃.symm
        · simp [h1, h2]
    · by_cases h1 : (a = u₀ ∧ b = u₁) ∨ (a = u₁ ∧ b = u₀)
      · have h2 : ¬ ((a = u₂ ∧ b = u₃) ∨ (a = u₃ ∧ b = u₂)) := fun h2 ↦
          hne_pair (((sym2_mk_eq_mk_iff a b u₀ u₁).mpr h1).symm.trans
            ((sym2_mk_eq_mk_iff a b u₂ u₃).mpr h2))
        have hw : G.matrixWeight a b = 1 := by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hpos
          · rw [G.matrixWeight_symm]; exact hpos
        simp only [hab, ne_eq, not_false_eq_true, h1, h2, true_or, and_self, ↓reduceIte, hw,
          Int.cast_neg, Int.cast_one]; ring
      · by_cases h2 : (a = u₂ ∧ b = u₃) ∨ (a = u₃ ∧ b = u₂)
        · have hw : G.matrixWeight a b = -1 := by
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hneg
            · rw [G.matrixWeight_symm]; exact hneg
          simp only [hab, ne_eq, not_false_eq_true, h1, h2, or_true, and_self, ↓reduceIte, hw,
            Int.cast_neg, Int.cast_one, neg_neg]; ring
        · simp only [hab, ne_eq, not_false_eq_true, h1, h2, or_self, and_false, ↓reduceIte,
            sub_self, add_zero]
  ext a b
  rw [Matrix.add_apply, switchPerturbationMatrix_def, Matrix.add_apply, Matrix.neg_apply]
  by_cases hab : a = b
  · subst hab
    have hdiag_eq : ∀ H : SimpleGraph.LoopedSignedGraph V, IsLoopless H →
        repellingLaplacian H a a = ∑ j : V, adjMatrix H a j := fun H hH ↦ by
      have h0 : H.matrixWeight a a = 0 := hH a
      simp only [repellingLaplacian_apply, ↓reduceIte, posDegree_def, negDegree_def,
        adjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, h0,
        Int.cast_zero, sub_zero]
      rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [posAdjMatrix_apply, negAdjMatrix_apply,
        SimpleGraph.LoopedSignedGraph.interactionMatrix_apply]
      by_cases hadj : H.toSimpleGraph.Adj a j
      · have hw : H.matrixWeight a j = ↑(H.edgeSign s(a, j)) :=
          SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _ hadj
        rcases Int.units_eq_one_or (H.edgeSign s(a, j)) with h | h <;> simp [hw, h]
      · have hzero : H.matrixWeight a j = 0 := by
          by_cases haj : a = j
          · subst haj; exact h0
          · have hnot : ¬ (H.weight s(a, j)).isSome := fun hs ↦
              hadj ((SimpleGraph.LoopedSignedGraph.toSimpleGraph_adj H a j).mpr ⟨haj, hs⟩)
            cases hwt : H.weight s(a, j) with
            | none => simp [SimpleGraph.LoopedSignedGraph.matrixWeight_def, hwt]
            | some u => simp [hwt] at hnot
        simp [hzero]
    have hloop' : IsLoopless (flipTwoEdges G u₀ u₁ u₂ u₃) := fun v ↦ by
      simp only [SimpleGraph.LoopedSignedGraph.loopWeight_def, matrixWeight_flipTwoEdges,
        ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      exact hloop v
    rw [hdiag_eq _ hloop', hdiag_eq _ hloop, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    simp_rw [hadj_diff, Finset.sum_add_distrib]
    have hs1 : (∑ j : V, if (a = u₀ ∧ j = u₁) ∨ (a = u₁ ∧ j = u₀) then (-2 : ℝ) else 0) =
        -edgeFlipShiftMatrix u₀ u₁ a a := by
      rw [edgeFlipShiftMatrix_apply]
      by_cases ha0 : a = u₀
      · subst ha0; simp [hu₀₁]
      · by_cases ha1 : a = u₁
        · subst ha1; simp [Ne.symm hu₀₁]
        · simp [ha0, ha1]
    have hs2 : (∑ j : V, if (a = u₂ ∧ j = u₃) ∨ (a = u₃ ∧ j = u₂) then (2 : ℝ) else 0) =
        edgeFlipShiftMatrix u₂ u₃ a a := by
      rw [edgeFlipShiftMatrix_apply]
      by_cases ha2 : a = u₂
      · subst ha2; simp [hu₂₃]
      · by_cases ha3 : a = u₃
        · subst ha3; simp [Ne.symm hu₂₃]
        · simp [ha2, ha3]
    rw [hs1, hs2]
  · simp only [repellingLaplacian_apply, hab, ↓reduceIte, zero_sub]
    have he1 : -(if (a = u₀ ∧ b = u₁) ∨ (a = u₁ ∧ b = u₀) then (-2 : ℝ) else 0) =
        -edgeFlipShiftMatrix u₀ u₁ a b := by
      rw [edgeFlipShiftMatrix_apply]
      by_cases h1 : (a = u₀ ∧ b = u₁) ∨ (a = u₁ ∧ b = u₀)
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hu₀₁, Ne.symm hu₀₁]
      · simp only [h1, ↓reduceIte, neg_zero]
        by_cases ha0 : a = u₀ <;> by_cases ha1 : a = u₁ <;>
          by_cases hb0 : b = u₀ <;> by_cases hb1 : b = u₁ <;> simp_all
    have he2 : -(if (a = u₂ ∧ b = u₃) ∨ (a = u₃ ∧ b = u₂) then (2 : ℝ) else 0) =
        edgeFlipShiftMatrix u₂ u₃ a b := by
      rw [edgeFlipShiftMatrix_apply]
      by_cases h2 : (a = u₂ ∧ b = u₃) ∨ (a = u₃ ∧ b = u₂)
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hu₂₃, Ne.symm hu₂₃]
      · simp only [h2, ↓reduceIte, neg_zero]
        by_cases ha2 : a = u₂ <;> by_cases ha3 : a = u₃ <;>
          by_cases hb2 : b = u₂ <;> by_cases hb3 : b = u₃ <;> simp_all
    linarith [hadj_diff a b]

private noncomputable def switchMinEigvec [DecidableEq V] (u₀ u₁ : V) : V → ℝ :=
  fun i ↦ if i = u₀ then 1 / Real.sqrt 2 else if i = u₁ then -(1 / Real.sqrt 2) else 0

private lemma switchMinEigvec_dot_self [Fintype V] [DecidableEq V] {u₀ u₁ : V} (hu : u₀ ≠ u₁) :
    switchMinEigvec u₀ u₁ ⬝ᵥ switchMinEigvec u₀ u₁ = 1 := by
  simp only [dotProduct, switchMinEigvec]
  rw [Finset.sum_eq_add u₀ u₁ hu]
  · simp only [↓reduceIte, hu.symm]
    rw [div_mul_div_comm, neg_mul_neg, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  · intro x _ ⟨hx0, hx1⟩; simp [hx0, hx1]
  · intro h; exact absurd (Finset.mem_univ u₀) h
  · intro h; exact absurd (Finset.mem_univ u₁) h

private lemma dotProduct_switchMinEigvec [Fintype V] [DecidableEq V] {u₀ u₁ : V} (hu : u₀ ≠ u₁)
    (α : V → ℝ) : α ⬝ᵥ switchMinEigvec u₀ u₁ = (α u₀ - α u₁) / Real.sqrt 2 := by
  simp only [dotProduct, switchMinEigvec]
  rw [Finset.sum_eq_add u₀ u₁ hu]
  · simp only [↓reduceIte, hu.symm]; ring
  · intro x _ ⟨hx0, hx1⟩; simp [hx0, hx1]
  · intro h; exact absurd (Finset.mem_univ u₀) h
  · intro h; exact absurd (Finset.mem_univ u₁) h

private lemma quad_edgeFlipShiftMatrix [Fintype V] [DecidableEq V] {u₀ u₁ : V} (hu : u₀ ≠ u₁)
    (α : V → ℝ) : α ⬝ᵥ (edgeFlipShiftMatrix u₀ u₁ *ᵥ α) = 2 * (α u₀ - α u₁) ^ 2 := by
  let w : V → ℝ := fun a ↦ if a = u₀ then 1 else if a = u₁ then -1 else 0
  have hw : α ⬝ᵥ w = α u₀ - α u₁ := by
    simp only [dotProduct, w]
    rw [Finset.sum_eq_add u₀ u₁ hu]
    · simp [hu.symm]; ring
    · intro x _ ⟨hx0, hx1⟩; simp [hx0, hx1]
    · intro h; exact absurd (Finset.mem_univ u₀) h
    · intro h; exact absurd (Finset.mem_univ u₁) h
  have hq : α ⬝ᵥ (edgeFlipShiftMatrix u₀ u₁ *ᵥ α) = 2 * (α ⬝ᵥ w) ^ 2 := by
    have hentry : ∀ a b : V, edgeFlipShiftMatrix u₀ u₁ a b = 2 * w a * w b := fun a b ↦ by
      simp only [edgeFlipShiftMatrix_apply, w]; split_ifs <;> ring
    simp only [dotProduct, Matrix.mulVec, hentry, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
  rw [hq, hw]

private lemma quad_switchPerturbation_ge [Fintype V] [DecidableEq V] {u₀ u₁ : V} (hu : u₀ ≠ u₁)
    (u₂ u₃ : V) (α : V → ℝ) :
    -4 * (α ⬝ᵥ switchMinEigvec u₀ u₁) ^ 2 ≤
      α ⬝ᵥ (switchPerturbationMatrix u₀ u₁ u₂ u₃ *ᵥ α) := by
  have h2 : 0 ≤ α ⬝ᵥ (edgeFlipShiftMatrix u₂ u₃ *ᵥ α) :=
    (posSemidef_edgeFlipShiftMatrix u₂ u₃).dotProduct_mulVec_nonneg α
  have hsq : 4 * (α ⬝ᵥ switchMinEigvec u₀ u₁) ^ 2 = 2 * (α u₀ - α u₁) ^ 2 := by
    rw [dotProduct_switchMinEigvec hu, div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [switchPerturbationMatrix_def, Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add,
    dotProduct_neg, quad_edgeFlipShiftMatrix hu α]
  linarith

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hid : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hterm : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 :=
      fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
  linarith

private lemma cauchy_schwarz_dotProduct [Fintype V] (x y : V → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have hnonneg : 0 ≤ ∑ i : V, ∑ j : V, (x i * y j - x j * y i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hid : (∑ i : V, ∑ j : V, (x i * y j - x j * y i) ^ 2) =
      2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2) := by
    have hterm : ∀ i j : V, (x i * y j - x j * y i) ^ 2 =
        x i ^ 2 * y j ^ 2 - 2 * ((x i * y i) * (x j * y j)) + x j ^ 2 * y i ^ 2 :=
      fun i j ↦ by ring
    simp only [dotProduct]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sq]
    have hswap : (∑ i : V, (∑ j : V, x j * x j) * (y i * y i)) =
        (∑ i : V, x i * x i) * (∑ j : V, y j * y j) := by
      simp_rw [mul_comm (∑ j : V, x j * x j)]; rw [← Finset.sum_mul, mul_comm]
    rw [hswap]; ring
  linarith

private lemma quad_balanced_orth_ge [Fintype V] [DecidableEq V]
    {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G)
    {V₁ V₂ : Set V} (hbip : IsStronglyBalancedBipartition G V₁ V₂)
    [DecidablePred (· ∈ V₁)] {β : V → ℝ}
    (horth : (partTwoCard V₁ : ℝ) * (∑ i ∈ Finset.univ.filter (· ∈ V₁), β i) =
      (partOneCard V₁ : ℝ) * ∑ i ∈ Finset.univ.filter (· ∉ V₁), β i) :
    (-(Fintype.card V : ℝ) +
      2 * min (partOneCard V₁ : ℝ) (partTwoCard V₁ : ℝ)) * (β ⬝ᵥ β) ≤
      β ⬝ᵥ (repellingLaplacian G *ᵥ β) := by
  let n₁ : ℝ := partOneCard V₁
  let n₂ : ℝ := partTwoCard V₁
  let S₁ : ℝ := ∑ i ∈ Finset.univ.filter (· ∈ V₁), β i
  let S₂ : ℝ := ∑ i ∈ Finset.univ.filter (· ∉ V₁), β i
  let Q₁ : ℝ := ∑ i ∈ Finset.univ.filter (· ∈ V₁), β i ^ 2
  let Q₂ : ℝ := ∑ i ∈ Finset.univ.filter (· ∉ V₁), β i ^ 2
  have hn₁_pos : 0 < n₁ := by
    dsimp only [n₁]; rw [partOneCard_def]
    exact Nat.cast_pos.mpr ((Set.ncard_pos).mpr hbip.left_nonempty)
  have hn₂_pos : 0 < n₂ := by
    dsimp only [n₂]; rw [partTwoCard_def]
    rcases hbip.right_nonempty with ⟨v₂, hv₂⟩
    exact Nat.cast_pos.mpr ((Set.ncard_pos).mpr ⟨v₂, (hbip.mem_second_iff_not_mem_first v₂).mp hv₂⟩)
  have hQ_sum : β ⬝ᵥ β = Q₁ + Q₂ := by
    simp only [dotProduct, Q₁, Q₂, sq]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V₁) _).symm
  have hQ₁_nonneg : 0 ≤ Q₁ := Finset.sum_nonneg fun i _ ↦ sq_nonneg (β i)
  have hQ₂_nonneg : 0 ≤ Q₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg (β i)
  have hcard_eq : n₁ + n₂ = (Fintype.card V : ℝ) := by
    dsimp only [n₁, n₂]; exact_mod_cast partOneCard_add_partTwoCard V₁
  have hind1 : (∑ j : V, V₁.indicator β j) = S₁ := by
    simp only [S₁, Set.indicator, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr
  have hind2 : (∑ j : V, V₁ᶜ.indicator β j) = S₂ := by
    simp [S₂, Set.indicator, Finset.sum_filter]
  have hquad : β ⬝ᵥ (repellingLaplacian G *ᵥ β) =
      (n₁ - n₂) * Q₁ + (n₂ - n₁) * Q₂ - (S₁ - S₂) ^ 2 := by
    simp only [dotProduct]; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V₁)]
    have h1 : (∑ i ∈ Finset.univ.filter (· ∈ V₁), β i * (repellingLaplacian G *ᵥ β) i) =
        (n₁ - n₂) * Q₁ - S₁ ^ 2 + S₁ * S₂ := by
      have ht : ∀ i ∈ Finset.univ.filter (· ∈ V₁),
          β i * (repellingLaplacian G *ᵥ β) i =
            (n₁ - n₂) * β i ^ 2 - β i * S₁ + β i * S₂ := fun i hi ↦ by
        have hi1 : i ∈ V₁ := (Finset.mem_filter.mp hi).2
        rw [repellingLaplacian_mulVec_of_stronglyBalanced hcomp hbip β i,
          Set.indicator_of_mem hi1, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hi1),
          add_zero, hind1, hind2]
        dsimp only [n₁, n₂]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
      dsimp only [Q₁, S₁]; ring
    have h2 : (∑ i ∈ Finset.univ.filter (· ∉ V₁), β i * (repellingLaplacian G *ᵥ β) i) =
        (n₂ - n₁) * Q₂ - S₂ ^ 2 + S₂ * S₁ := by
      have ht : ∀ i ∈ Finset.univ.filter (· ∉ V₁),
          β i * (repellingLaplacian G *ᵥ β) i =
            (n₂ - n₁) * β i ^ 2 - β i * S₂ + β i * S₁ := fun i hi ↦ by
        have hi_not : i ∉ V₁ := (Finset.mem_filter.mp hi).2
        have hic : i ∈ V₁ᶜ := hi_not
        rw [repellingLaplacian_mulVec_of_stronglyBalanced hcomp hbip β i,
          Set.indicator_of_notMem hi_not, Set.indicator_of_mem hic, zero_add, hind1, hind2]
        dsimp only [n₁, n₂]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
      dsimp only [Q₂, S₂]; ring
    rw [h1, h2]; ring
  have hCS1 : S₁ ^ 2 ≤ n₁ * Q₁ := by
    dsimp only [S₁, n₁, Q₁]; rw [partOneCard_eq_card_filter]; exact sq_sum_le_card_mul_sum_sq _ β
  have hCS2 : S₂ ^ 2 ≤ n₂ * Q₂ := by
    dsimp only [S₂, n₂, Q₂]; rw [partTwoCard_eq_card_filter]; exact sq_sum_le_card_mul_sum_sq _ β
  have hdiff_bound : (S₁ - S₂) ^ 2 ≤
      2 * n₁ * Q₁ + 2 * n₂ * Q₂ - 2 * min n₁ n₂ * (Q₁ + Q₂) := by
    rcases le_total n₂ n₁ with h21 | h12
    · rw [min_eq_right h21]
      have hrel : n₁ * (S₁ - S₂) = (n₁ - n₂) * S₁ := by
        dsimp only [n₁, n₂, S₁, S₂]; linarith [horth]
      have hsq1 : n₁ * (n₁ * (S₁ - S₂) ^ 2) ≤ n₁ * ((n₁ - n₂) ^ 2 * Q₁) := by
        calc n₁ * (n₁ * (S₁ - S₂) ^ 2) = (n₁ * (S₁ - S₂)) ^ 2 := by ring
          _ = (n₁ - n₂) ^ 2 * S₁ ^ 2 := by rw [hrel]; ring
          _ ≤ (n₁ - n₂) ^ 2 * (n₁ * Q₁) := mul_le_mul_of_nonneg_left hCS1 (sq_nonneg _)
          _ = n₁ * ((n₁ - n₂) ^ 2 * Q₁) := by ring
      have hsq2 : n₁ * (S₁ - S₂) ^ 2 ≤ n₁ * (2 * (n₁ - n₂) * Q₁) := by
        have hsq3 : (n₁ - n₂) ^ 2 * Q₁ ≤ 2 * n₁ * (n₁ - n₂) * Q₁ :=
          mul_le_mul_of_nonneg_right (by nlinarith) hQ₁_nonneg
        linarith [le_of_mul_le_mul_left hsq1 hn₁_pos]
      have hstep : (S₁ - S₂) ^ 2 ≤ 2 * (n₁ - n₂) * Q₁ := le_of_mul_le_mul_left hsq2 hn₁_pos
      linarith
    · rw [min_eq_left h12]
      have hrel : n₂ * (S₁ - S₂) = (n₁ - n₂) * S₂ := by
        dsimp only [n₁, n₂, S₁, S₂]; linarith [horth]
      have hsq1 : n₂ * (n₂ * (S₁ - S₂) ^ 2) ≤ n₂ * ((n₂ - n₁) ^ 2 * Q₂) := by
        calc n₂ * (n₂ * (S₁ - S₂) ^ 2) = (n₂ * (S₁ - S₂)) ^ 2 := by ring
          _ = (n₁ - n₂) ^ 2 * S₂ ^ 2 := by rw [hrel]; ring
          _ ≤ (n₁ - n₂) ^ 2 * (n₂ * Q₂) := mul_le_mul_of_nonneg_left hCS2 (sq_nonneg _)
          _ = n₂ * ((n₂ - n₁) ^ 2 * Q₂) := by ring
      have hsq2 : n₂ * (S₁ - S₂) ^ 2 ≤ n₂ * (2 * (n₂ - n₁) * Q₂) := by
        have hsq3 : (n₂ - n₁) ^ 2 * Q₂ ≤ 2 * n₂ * (n₂ - n₁) * Q₂ :=
          mul_le_mul_of_nonneg_right (by nlinarith) hQ₂_nonneg
        linarith [le_of_mul_le_mul_left hsq1 hn₂_pos]
      have hstep : (S₁ - S₂) ^ 2 ≤ 2 * (n₂ - n₁) * Q₂ := le_of_mul_le_mul_left hsq2 hn₂_pos
      linarith
  rw [hquad, hQ_sum, ← hcard_eq]; dsimp only [n₁, n₂] at hdiff_bound ⊢; linarith

/-- **Theorem 3** (Section IV.A, Appendix A, Eqs. 30–38): for an `n`-complete strongly balanced
signed graph `G` with bipartition `(V₁, V₂)` satisfying `n > 4` and `|V₁|, |V₂| > 2`, switching
the signs of a positive edge `(u₀, u₁)` inside `V₁` and a negative edge `(u₂, u₃)` between `V₁`
and `V₂` strictly increases the ground state energy: `E⁰(G_frus) > E⁰(G) = -n`. -/
theorem theorem_three_frustrated_groundStateEnergy_gt [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G)
    {V₁ V₂ : Set V} (hbip : IsStronglyBalancedBipartition G V₁ V₂)
    (hn₁ : 2 < V₁.ncard) (hn₂ : 2 < V₂.ncard)
    {u₀ u₁ u₂ u₃ : V} (hu₀ : u₀ ∈ V₁) (hu₁ : u₁ ∈ V₁) (hu₀₁ : u₀ ≠ u₁)
    (hu₂ : u₂ ∈ V₁) (hu₃ : u₃ ∈ V₂) :
    groundStateEnergy G < groundStateEnergy (flipTwoEdges G u₀ u₁ u₂ u₃) := by
  classical
  rw [theorem_two_stronglyBalanced_groundStateEnergy_eq hcomp hbip]
  let n₁ : ℕ := partOneCard V₁
  let n₂ : ℕ := partTwoCard V₁
  have hn₁_gt : 2 < n₁ := hn₁
  have hn₂_gt : 2 < n₂ := by
    rw [show n₂ = partTwoCard V₁ from rfl, partTwoCard_eq_ncard_right hbip]
    exact hn₂
  have hn : 4 < Fintype.card V := by
    have hpart := partOneCard_add_partTwoCard V₁
    change n₁ + n₂ = Fintype.card V at hpart
    omega
  have hn₁_pos : (0 : ℝ) < n₁ := by exact_mod_cast (by omega : 0 < n₁)
  have hn₂_pos : (0 : ℝ) < n₂ := by exact_mod_cast (by omega : 0 < n₂)
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_eq : (n₁ : ℝ) + (n₂ : ℝ) = (Fintype.card V : ℝ) := by
    dsimp only [n₁, n₂]; exact_mod_cast partOneCard_add_partTwoCard V₁
  let normC : ℝ := 1 / Real.sqrt ((Fintype.card V : ℝ) * (n₁ : ℝ) * (n₂ : ℝ))
  have hprod_pos : 0 < (Fintype.card V : ℝ) * (n₁ : ℝ) * (n₂ : ℝ) := by positivity
  have hnormC_pos : 0 < normC := div_pos zero_lt_one (Real.sqrt_pos.mpr hprod_pos)
  let ν : V → ℝ := fun i ↦ normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ))
  have hν_dot_self : ν ⬝ᵥ ν = 1 := by
    simp only [dotProduct, ν]; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V₁)]
    have hs1 : (∑ i ∈ Finset.univ.filter (· ∈ V₁),
        (normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ))) *
          (normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ)))) =
        (n₁ : ℝ) * (normC ^ 2 * (n₂ : ℝ) ^ 2) := by
      have ht : ∀ i ∈ Finset.univ.filter (· ∈ V₁),
          (normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ))) *
            (normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ))) =
            normC ^ 2 * (n₂ : ℝ) ^ 2 := fun i hi ↦ by
        simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
      dsimp only [n₁]; rw [partOneCard_eq_card_filter]
    have hs2 : (∑ i ∈ Finset.univ.filter (· ∉ V₁),
        (normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ))) *
          (normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ)))) =
        (n₂ : ℝ) * (normC ^ 2 * (n₁ : ℝ) ^ 2) := by
      have ht : ∀ i ∈ Finset.univ.filter (· ∉ V₁),
          (normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ))) *
            (normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ))) =
            normC ^ 2 * (n₁ : ℝ) ^ 2 := fun i hi ↦ by
        simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
      dsimp only [n₂]; rw [partTwoCard_eq_card_filter]
    rw [hs1, hs2]
    have hnormC_sq : normC ^ 2 = 1 / ((Fintype.card V : ℝ) * (n₁ : ℝ) * (n₂ : ℝ)) := by
      simp only [normC, div_pow, one_pow, Real.sq_sqrt hprod_pos.le]
    calc (n₁ : ℝ) * (normC ^ 2 * (n₂ : ℝ) ^ 2) + (n₂ : ℝ) * (normC ^ 2 * (n₁ : ℝ) ^ 2)
        = normC ^ 2 * ((n₁ : ℝ) * (n₂ : ℝ) * ((n₁ : ℝ) + (n₂ : ℝ))) := by ring
      _ = (1 / ((Fintype.card V : ℝ) * (n₁ : ℝ) * (n₂ : ℝ))) *
            ((n₁ : ℝ) * (n₂ : ℝ) * (Fintype.card V : ℝ)) := by rw [hnormC_sq, hcard_eq]
      _ = 1 := by field_simp [hn_pos.ne', hn₁_pos.ne', hn₂_pos.ne']
  have hν_eig : repellingLaplacian G *ᵥ ν = (-(Fintype.card V : ℝ)) • ν := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, repellingLaplacian_mulVec_of_stronglyBalanced hcomp hbip ν i]
    have hind1 : (∑ j : V, V₁.indicator ν j) = ∑ j ∈ Finset.univ.filter (· ∈ V₁), ν j := by
      simp [Set.indicator, Finset.sum_filter]
    have hind2 : (∑ j : V, V₁ᶜ.indicator ν j) = ∑ j ∈ Finset.univ.filter (· ∉ V₁), ν j := by
      simp [Set.indicator, Finset.sum_filter]
    have hs1 : (∑ j ∈ Finset.univ.filter (· ∈ V₁), ν j) = normC * ((n₁ : ℝ) * (n₂ : ℝ)) := by
      have ht : ∀ j ∈ Finset.univ.filter (· ∈ V₁), ν j = normC * (n₂ : ℝ) := fun j hj ↦ by
        simp [ν, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
      dsimp only [n₁]; rw [partOneCard_eq_card_filter]; ring
    have hs2 : (∑ j ∈ Finset.univ.filter (· ∉ V₁), ν j) = -normC * ((n₂ : ℝ) * (n₁ : ℝ)) := by
      have ht : ∀ j ∈ Finset.univ.filter (· ∉ V₁), ν j = normC * (-(n₁ : ℝ)) := fun j hj ↦ by
        simp [ν, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
      dsimp only [n₂]; rw [partTwoCard_eq_card_filter]; ring
    rw [hind1, hind2, hs1, hs2]
    by_cases hi : i ∈ V₁
    · simp only [hi, Set.indicator_of_mem, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hi),
        add_zero, ↓reduceIte, ν]
      linear_combination -(normC * (n₂ : ℝ)) * hcard_eq
    · have hic : i ∈ V₁ᶜ := hi
      simp only [hi, hic, Set.indicator_of_notMem hi, Set.indicator_of_mem, zero_add, ↓reduceIte, ν]
      linear_combination (normC * (n₁ : ℝ)) * hcard_eq
  let μ : V → ℝ := switchMinEigvec u₀ u₁
  have hμ_dot_self : μ ⬝ᵥ μ = 1 := switchMinEigvec_dot_self hu₀₁
  have hν_dot_μ : ν ⬝ᵥ μ = 0 := by rw [dotProduct_switchMinEigvec hu₀₁]; simp [ν, hu₀, hu₁]
  let G' := flipTwoEdges G u₀ u₁ u₂ u₃
  have hpos_edge : G.matrixWeight u₀ u₁ = 1 := hbip.matrixWeight_same hu₀₁ (Or.inl ⟨hu₀, hu₁⟩)
  have hneg_edge : G.matrixWeight u₂ u₃ = -1 := hbip.matrixWeight_cross (Or.inl ⟨hu₂, hu₃⟩)
  have hL'_eq : repellingLaplacian G' =
      repellingLaplacian G + switchPerturbationMatrix u₀ u₁ u₂ u₃ :=
    repellingLaplacian_flipTwoEdges hcomp.1 hpos_edge hneg_edge
  let α : V → ℝ := (ascEigenbasis G' ⟨0, Fintype.card_pos⟩).ofLp
  have hα_dot_self : α ⬝ᵥ α = 1 := by
    have hnorm := (ascEigenbasis G').orthonormal.1 ⟨0, Fintype.card_pos⟩
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hnorm
    simpa only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self] using hnorm
  have hα_eig : repellingLaplacian G' *ᵥ α = groundStateEnergy G' • α := by
    rw [groundStateEnergy_def]
    exact repellingLaplacian_mulVec_ascEigenbasis G' ⟨0, Fintype.card_pos⟩
  have hE'_eq : groundStateEnergy G' = α ⬝ᵥ (repellingLaplacian G' *ᵥ α) := by
    rw [hα_eig, dotProduct_smul, smul_eq_mul, hα_dot_self, mul_one]
  let c : ℝ := α ⬝ᵥ ν
  let β : V → ℝ := α - c • ν
  have hβ_dot_ν : β ⬝ᵥ ν = 0 := by
    simp only [β, sub_dotProduct, smul_dotProduct, smul_eq_mul, hν_dot_self, c]; ring
  have hβ_dot_self : β ⬝ᵥ β = 1 - c ^ 2 := by
    have hα_decomp : α = c • ν + β := by simp [β]
    have h1 : α ⬝ᵥ α = c ^ 2 + β ⬝ᵥ β := by
      calc α ⬝ᵥ α = (c • ν + β) ⬝ᵥ (c • ν + β) := by rw [← hα_decomp]
        _ = c * (c * (ν ⬝ᵥ ν)) + c * (ν ⬝ᵥ β) + (β ⬝ᵥ ν) * c + β ⬝ᵥ β := by
            simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
            ring
        _ = c ^ 2 + β ⬝ᵥ β := by rw [hν_dot_self, dotProduct_comm ν β, hβ_dot_ν]; ring
    linarith [hα_dot_self]
  have hβ_orth : (partTwoCard V₁ : ℝ) * (∑ i ∈ Finset.univ.filter (· ∈ V₁), β i) =
      (partOneCard V₁ : ℝ) * ∑ i ∈ Finset.univ.filter (· ∉ V₁), β i := by
    have hdot : β ⬝ᵥ ν =
        normC * ((partTwoCard V₁ : ℝ) * (∑ i ∈ Finset.univ.filter (· ∈ V₁), β i) -
          (partOneCard V₁ : ℝ) * ∑ i ∈ Finset.univ.filter (· ∉ V₁), β i) := by
      simp only [dotProduct, ν]; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V₁)]
      have hs1 : (∑ i ∈ Finset.univ.filter (· ∈ V₁),
          β i * (normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ)))) =
          normC * ((n₂ : ℝ) * ∑ i ∈ Finset.univ.filter (· ∈ V₁), β i) := by
        have ht : ∀ i ∈ Finset.univ.filter (· ∈ V₁),
            β i * (normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ))) =
              normC * (n₂ : ℝ) * β i := fun i hi ↦ by
          simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]; ring
        rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, mul_assoc]
      have hs2 : (∑ i ∈ Finset.univ.filter (· ∉ V₁),
          β i * (normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ)))) =
          -normC * ((n₁ : ℝ) * ∑ i ∈ Finset.univ.filter (· ∉ V₁), β i) := by
        have ht : ∀ i ∈ Finset.univ.filter (· ∉ V₁),
            β i * (normC * (if i ∈ V₁ then (n₂ : ℝ) else -(n₁ : ℝ))) =
              -normC * (n₁ : ℝ) * β i := fun i hi ↦ by
          simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]; ring
        rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, mul_assoc]
      rw [hs1, hs2]; dsimp only [n₁, n₂]; ring
    rw [hβ_dot_ν] at hdot
    have hzero := (mul_eq_zero.mp hdot.symm).resolve_left hnormC_pos.ne'
    linarith
  have hα_dot_μ_sq : (α ⬝ᵥ μ) ^ 2 ≤ 1 - c ^ 2 := by
    have hα_decomp : α = c • ν + β := by simp [β]
    have hdot : α ⬝ᵥ μ = β ⬝ᵥ μ := by
      rw [hα_decomp, add_dotProduct, smul_dotProduct, smul_eq_mul, hν_dot_μ, mul_zero, zero_add]
    rw [hdot, ← hβ_dot_self]; simpa [hμ_dot_self] using cauchy_schwarz_dotProduct β μ
  have hquad_bal : -(Fintype.card V : ℝ) +
      2 * min (partOneCard V₁ : ℝ) (partTwoCard V₁ : ℝ) * (1 - c ^ 2) ≤
      α ⬝ᵥ (repellingLaplacian G *ᵥ α) := by
    have hα_decomp : α = c • ν + β := by simp [β]
    have hsym_dot : β ⬝ᵥ (repellingLaplacian G *ᵥ ν) = 0 := by
      rw [hν_eig, dotProduct_smul, smul_eq_mul, hβ_dot_ν, mul_zero]
    have hsym_dot' : ν ⬝ᵥ (repellingLaplacian G *ᵥ β) = 0 := by
      calc ν ⬝ᵥ (repellingLaplacian G *ᵥ β)
          = ((repellingLaplacian G)ᵀ *ᵥ ν) ⬝ᵥ β := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = (repellingLaplacian G *ᵥ ν) ⬝ᵥ β := by rw [(isSymm_repellingLaplacian G).eq]
        _ = β ⬝ᵥ (repellingLaplacian G *ᵥ ν) := dotProduct_comm _ _
        _ = 0 := hsym_dot
    have hmul_α : repellingLaplacian G *ᵥ α =
        c • (repellingLaplacian G *ᵥ ν) + repellingLaplacian G *ᵥ β := by
      calc repellingLaplacian G *ᵥ α = repellingLaplacian G *ᵥ (c • ν + β) := by rw [← hα_decomp]
        _ = c • (repellingLaplacian G *ᵥ ν) + repellingLaplacian G *ᵥ β := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hexp : α ⬝ᵥ (repellingLaplacian G *ᵥ α) =
        -(Fintype.card V : ℝ) * c ^ 2 + β ⬝ᵥ (repellingLaplacian G *ᵥ β) := by
      calc α ⬝ᵥ (repellingLaplacian G *ᵥ α)
          = (c • ν + β) ⬝ᵥ (c • (repellingLaplacian G *ᵥ ν) + repellingLaplacian G *ᵥ β) := by
              rw [hmul_α, ← hα_decomp]
        _ = c ^ 2 * (ν ⬝ᵥ (repellingLaplacian G *ᵥ ν)) + c * (ν ⬝ᵥ (repellingLaplacian G *ᵥ β)) +
              c * (β ⬝ᵥ (repellingLaplacian G *ᵥ ν)) + β ⬝ᵥ (repellingLaplacian G *ᵥ β) := by
              simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
              ring
        _ = -(Fintype.card V : ℝ) * c ^ 2 + β ⬝ᵥ (repellingLaplacian G *ᵥ β) := by
              rw [hsym_dot, hsym_dot', hν_eig, dotProduct_smul, smul_eq_mul, hν_dot_self]; ring
    have hβ_low := quad_balanced_orth_ge hcomp hbip hβ_orth
    rw [hβ_dot_self] at hβ_low; rw [hexp]; linarith
  have hquad_sw : -4 * (1 - c ^ 2) ≤ α ⬝ᵥ (switchPerturbationMatrix u₀ u₁ u₂ u₃ *ᵥ α) := by
    have hsw := quad_switchPerturbation_ge hu₀₁ u₂ u₃ α; linarith [hα_dot_μ_sq]
  have hgap : (2 : ℝ) ≤ 2 * min (partOneCard V₁ : ℝ) (partTwoCard V₁ : ℝ) - 4 := by
    have h3₁ : (3 : ℝ) ≤ partOneCard V₁ := by exact_mod_cast (by omega : 3 ≤ n₁)
    have h3₂ : (3 : ℝ) ≤ partTwoCard V₁ := by exact_mod_cast (by omega : 3 ≤ n₂)
    have hmin : (3 : ℝ) ≤ min (partOneCard V₁ : ℝ) (partTwoCard V₁ : ℝ) := le_min h3₁ h3₂
    linarith
  have hβ_nonneg : 0 ≤ 1 - c ^ 2 := by
    rw [← hβ_dot_self]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (β i)
  by_cases hc1 : 1 - c ^ 2 = 0
  · have hβ0 : β = 0 := by
      rw [hc1] at hβ_dot_self; ext i
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_self_nonneg (β j)).mp hβ_dot_self i (Finset.mem_univ i))
    have hα_eq : α = c • ν := by
      have hα_decomp : α = c • ν + β := by simp [β]
      rw [hα_decomp, hβ0, add_zero]
    have hc_sq : c ^ 2 = 1 := by linarith
    have hu₃_not : u₃ ∉ V₁ := (hbip.mem_second_iff_not_mem_first u₃).mp hu₃
    have hν_diff : ν u₂ ≠ ν u₃ := by
      simp only [ν, hu₂, hu₃_not, ↓reduceIte]
      intro heq
      have heq' : normC * ((n₂ : ℝ) + (n₁ : ℝ)) = 0 := by linarith
      have hzero := (mul_eq_zero.mp heq').resolve_left hnormC_pos.ne'
      linarith
    have h01 : ν ⬝ᵥ (edgeFlipShiftMatrix u₀ u₁ *ᵥ ν) = 0 := by
      rw [quad_edgeFlipShiftMatrix hu₀₁ ν]; simp [ν, hu₀, hu₁]
    have hu₂₃ : u₂ ≠ u₃ := fun h ↦ hu₃_not (h ▸ hu₂)
    have hsw_ν : ν ⬝ᵥ (switchPerturbationMatrix u₀ u₁ u₂ u₃ *ᵥ ν) = 2 * (ν u₂ - ν u₃) ^ 2 := by
      rw [switchPerturbationMatrix_def, Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add,
        dotProduct_neg, h01, quad_edgeFlipShiftMatrix hu₂₃ ν]; ring
    have hpos_sq : 0 < 2 * (ν u₂ - ν u₃) ^ 2 := by
      have : ν u₂ - ν u₃ ≠ 0 := sub_ne_zero.mpr hν_diff; positivity
    rw [hE'_eq, hL'_eq, Matrix.add_mulVec, dotProduct_add, hα_eq, Matrix.mulVec_smul,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hν_eig, dotProduct_smul, smul_eq_mul,
      hν_dot_self, hsw_ν]
    calc c * (c * (-(Fintype.card V : ℝ) * 1)) + c * (c * (2 * (ν u₂ - ν u₃) ^ 2))
        = c ^ 2 * (-(Fintype.card V : ℝ) + 2 * (ν u₂ - ν u₃) ^ 2) := by ring
      _ = -(Fintype.card V : ℝ) + 2 * (ν u₂ - ν u₃) ^ 2 := by rw [hc_sq, one_mul]
      _ > -(Fintype.card V : ℝ) := by linarith
  · have hβ_pos : 0 < 1 - c ^ 2 := lt_of_le_of_ne hβ_nonneg (Ne.symm hc1)
    have hstrict :
        (0 : ℝ) < (2 * min (partOneCard V₁ : ℝ) (partTwoCard V₁ : ℝ) - 4) * (1 - c ^ 2) :=
      mul_pos (by linarith) hβ_pos
    rw [hE'_eq, hL'_eq, Matrix.add_mulVec, dotProduct_add]; linarith

/-- Symmetric case of **Theorem 3** when the switched positive edge `(u₀, u₁)` lies in `V₂`
and the switched negative edge `(u₂, u₃)` joins `u₂ ∈ V₂` to `u₃ ∈ V₁`. -/
theorem theorem_three_frustrated_groundStateEnergy_gt_right [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G)
    {V₁ V₂ : Set V} (hbip : IsStronglyBalancedBipartition G V₁ V₂)
    (hn₁ : 2 < V₁.ncard) (hn₂ : 2 < V₂.ncard)
    {u₀ u₁ u₂ u₃ : V} (hu₀ : u₀ ∈ V₂) (hu₁ : u₁ ∈ V₂) (hu₀₁ : u₀ ≠ u₁)
    (hu₂ : u₂ ∈ V₂) (hu₃ : u₃ ∈ V₁) :
    groundStateEnergy G < groundStateEnergy (flipTwoEdges G u₀ u₁ u₂ u₃) :=
  theorem_three_frustrated_groundStateEnergy_gt hcomp hbip.symm hn₂ hn₁ hu₀ hu₁ hu₀₁ hu₂ hu₃

/-- **Theorem 3 (unified edge-pair formulation)** (Section IV.A, Eqs. 12 & 30–38): for any
`n`-complete strongly balanced signed graph `G` with bipartition `(V₁, V₂)` satisfying
`|V₁|, |V₂| > 2` (hence `n > 4`), switching the signs of *any* positive edge `(u₀, u₁)` and
*any* negative edge `(u₂, u₃)` strictly increases the ground state energy:
`E⁰(flipTwoEdges G u₀ u₁ u₂ u₃) > E⁰(G) = -n`. -/
theorem theorem_three_frustrated_groundStateEnergy_gt_of_edges [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G)
    {V₁ V₂ : Set V} (hbip : IsStronglyBalancedBipartition G V₁ V₂)
    (hn₁ : 2 < V₁.ncard) (hn₂ : 2 < V₂.ncard)
    {u₀ u₁ u₂ u₃ : V} (hpos : G.matrixWeight u₀ u₁ = 1) (hneg : G.matrixWeight u₂ u₃ = -1) :
    groundStateEnergy G < groundStateEnergy (flipTwoEdges G u₀ u₁ u₂ u₃) := by
  have hu₀₁ : u₀ ≠ u₁ := by
    intro h; subst h; have h0 := hcomp.1 u₀; rw [SimpleGraph.LoopedSignedGraph.loopWeight_def] at h0
    omega
  have hu₂₃ : u₂ ≠ u₃ := by
    intro h; subst h; have h0 := hcomp.1 u₂; rw [SimpleGraph.LoopedSignedGraph.loopWeight_def] at h0
    omega
  have hflip_swap : flipTwoEdges G u₀ u₁ u₂ u₃ = flipTwoEdges G u₀ u₁ u₃ u₂ := by
    ext e
    simp only [flipTwoEdges_def, Sym2.eq_swap]
  have hpos_same : (u₀ ∈ V₁ ∧ u₁ ∈ V₁) ∨ (u₀ ∈ V₂ ∧ u₁ ∈ V₂) := by
    by_cases hu₀ : u₀ ∈ V₁ <;> by_cases hu₁ : u₁ ∈ V₁
    · exact Or.inl ⟨hu₀, hu₁⟩
    · have hu₁' : u₁ ∈ V₂ := (hbip.mem_second_iff_not_mem_first u₁).mpr hu₁
      have hw := hbip.matrixWeight_cross (Or.inl ⟨hu₀, hu₁'⟩)
      omega
    · have hu₀' : u₀ ∈ V₂ := (hbip.mem_second_iff_not_mem_first u₀).mpr hu₀
      have hw := hbip.matrixWeight_cross (Or.inr ⟨hu₀', hu₁⟩)
      omega
    · exact Or.inr ⟨(hbip.mem_second_iff_not_mem_first u₀).mpr hu₀,
        (hbip.mem_second_iff_not_mem_first u₁).mpr hu₁⟩
  have hneg_cross : (u₂ ∈ V₁ ∧ u₃ ∈ V₂) ∨ (u₂ ∈ V₂ ∧ u₃ ∈ V₁) := by
    by_cases hu₂ : u₂ ∈ V₁ <;> by_cases hu₃ : u₃ ∈ V₁
    · have hw := hbip.matrixWeight_same hu₂₃ (Or.inl ⟨hu₂, hu₃⟩)
      omega
    · exact Or.inl ⟨hu₂, (hbip.mem_second_iff_not_mem_first u₃).mpr hu₃⟩
    · exact Or.inr ⟨(hbip.mem_second_iff_not_mem_first u₂).mpr hu₂, hu₃⟩
    · have hu₂' : u₂ ∈ V₂ := (hbip.mem_second_iff_not_mem_first u₂).mpr hu₂
      have hu₃' : u₃ ∈ V₂ := (hbip.mem_second_iff_not_mem_first u₃).mpr hu₃
      have hw := hbip.matrixWeight_same hu₂₃ (Or.inr ⟨hu₂', hu₃'⟩)
      omega
  rcases hpos_same with ⟨hu₀, hu₁⟩ | ⟨hu₀, hu₁⟩ <;>
    rcases hneg_cross with ⟨hu₂, hu₃⟩ | ⟨hu₂, hu₃⟩
  · exact theorem_three_frustrated_groundStateEnergy_gt hcomp hbip hn₁ hn₂ hu₀ hu₁ hu₀₁ hu₂ hu₃
  · rw [hflip_swap]
    exact theorem_three_frustrated_groundStateEnergy_gt hcomp hbip hn₁ hn₂ hu₀ hu₁ hu₀₁ hu₃ hu₂
  · rw [hflip_swap]
    exact theorem_three_frustrated_groundStateEnergy_gt_right
      hcomp hbip hn₁ hn₂ hu₀ hu₁ hu₀₁ hu₃ hu₂
  · exact theorem_three_frustrated_groundStateEnergy_gt_right
      hcomp hbip hn₁ hn₂ hu₀ hu₁ hu₀₁ hu₂ hu₃

/-- Switching one positive edge `(u₀, u₁)` and one negative edge `(u₂, u₃)` in a finite loopless
signed graph `G` preserves looplessness, the underlying graph, and the positive edge count, hence
produces a member of `signReshuffleEnsemble G` (Section IV, line 175). -/
theorem flipTwoEdges_mem_signReshuffleEnsemble [Finite V] [DecidableEq V]
    {G : SimpleGraph.LoopedSignedGraph V} (hloop : IsLoopless G)
    {u₀ u₁ u₂ u₃ : V} (hpos : G.matrixWeight u₀ u₁ = 1) (hneg : G.matrixWeight u₂ u₃ = -1) :
    flipTwoEdges G u₀ u₁ u₂ u₃ ∈ signReshuffleEnsemble G := by
  have hu₀₁ : u₀ ≠ u₁ := by
    intro h; subst h; have h0 := hloop u₀; rw [SimpleGraph.LoopedSignedGraph.loopWeight_def] at h0
    omega
  have hu₂₃ : u₂ ≠ u₃ := by
    intro h; subst h; have h0 := hloop u₂; rw [SimpleGraph.LoopedSignedGraph.loopWeight_def] at h0
    omega
  have hne_pair : s(u₀, u₁) ≠ s(u₂, u₃) := by
    intro h
    have hmw : G.matrixWeight u₀ u₁ = G.matrixWeight u₂ u₃ := by
      simp [SimpleGraph.LoopedSignedGraph.matrixWeight_def, h]
    omega
  have hadj_eq : (flipTwoEdges G u₀ u₁ u₂ u₃).toSimpleGraph = G.toSimpleGraph := by
    ext a b
    simp only [flipTwoEdges_def, SimpleGraph.LoopedSignedGraph.toSimpleGraph_adj,
      Sym2.mk_isDiag_iff]
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> simp
  refine ⟨fun v ↦ ?_, hadj_eq, ?_⟩
  · simp only [SimpleGraph.LoopedSignedGraph.loopWeight_def, matrixWeight_flipTwoEdges,
      ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    exact hloop v
  · have hadj01 : G.toSimpleGraph.Adj u₀ u₁ := by
      rw [SimpleGraph.LoopedSignedGraph.toSimpleGraph_adj]
      refine ⟨hu₀₁, ?_⟩
      cases hwt : G.weight s(u₀, u₁) with
      | none => simp [SimpleGraph.LoopedSignedGraph.matrixWeight_def, hwt] at hpos
      | some _ => rfl
    have hadj23 : G.toSimpleGraph.Adj u₂ u₃ := by
      rw [SimpleGraph.LoopedSignedGraph.toSimpleGraph_adj]
      refine ⟨hu₂₃, ?_⟩
      cases hwt : G.weight s(u₂, u₃) with
      | none => simp [SimpleGraph.LoopedSignedGraph.matrixWeight_def, hwt] at hneg
      | some _ => rfl
    have hmem01 : s(u₀, u₁) ∈ posEdgeSet G := by
      refine ⟨(G.mem_edgeSet_toSimpleGraph s(u₀, u₁)).mpr hadj01, ?_⟩
      have hw := SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj G hadj01
      rw [hpos] at hw
      exact Units.ext hw.symm
    have hnot23 : s(u₂, u₃) ∉ posEdgeSet G := by
      rintro ⟨_, hsign⟩
      have hw := SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj G hadj23
      rw [hneg, hsign] at hw
      norm_num at hw
    have hset : posEdgeSet (flipTwoEdges G u₀ u₁ u₂ u₃) =
        insert s(u₂, u₃) (posEdgeSet G \ {s(u₀, u₁)}) := by
      ext e
      simp only [posEdgeSet_def, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, hadj_eq]
      by_cases he01 : e = s(u₀, u₁)
      · subst he01
        have he23 : s(u₀, u₁) ≠ s(u₂, u₃) := hne_pair
        have h01_edge : s(u₀, u₁) ∈ G.toSimpleGraph.edgeSet :=
          (G.mem_edgeSet_toSimpleGraph s(u₀, u₁)).mpr hadj01
        have hmw' : (flipTwoEdges G u₀ u₁ u₂ u₃).matrixWeight u₀ u₁ = -1 := by
          rw [matrixWeight_flipTwoEdges]
          simp [hu₀₁, hpos]
        have hw' := SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj
          (flipTwoEdges G u₀ u₁ u₂ u₃) (hadj_eq ▸ hadj01)
        simp only [he23, h01_edge, true_and, not_true_eq_false, and_false, false_or, iff_false]
        intro hsign
        rw [hmw', hsign] at hw'
        norm_num at hw'
      · by_cases he23 : e = s(u₂, u₃)
        · subst he23
          have h23_edge : s(u₂, u₃) ∈ G.toSimpleGraph.edgeSet :=
            (G.mem_edgeSet_toSimpleGraph s(u₂, u₃)).mpr hadj23
          have hmw' : (flipTwoEdges G u₀ u₁ u₂ u₃).matrixWeight u₂ u₃ = 1 := by
            rw [matrixWeight_flipTwoEdges]
            simp [hu₂₃, hneg]
          have hw' := SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj
            (flipTwoEdges G u₀ u₁ u₂ u₃) (hadj_eq ▸ hadj23)
          have hsign' : (flipTwoEdges G u₀ u₁ u₂ u₃).edgeSign s(u₂, u₃) = 1 := by
            rw [hmw'] at hw'
            exact Units.ext hw'.symm
          simp [h23_edge, hsign']
        · simp only [he01, he23, not_false_eq_true, and_true, false_or]
          refine and_congr_right fun hedge ↦ ?_
          induction e using Sym2.ind with
          | _ a b =>
            have hadj : G.toSimpleGraph.Adj a b :=
              (G.mem_edgeSet_toSimpleGraph s(a, b)).mp hedge
            have hw1 := SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj G hadj
            have hw2 := SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj
              (flipTwoEdges G u₀ u₁ u₂ u₃) (hadj_eq ▸ hadj)
            have hmw' : (flipTwoEdges G u₀ u₁ u₂ u₃).matrixWeight a b = G.matrixWeight a b := by
              rw [matrixWeight_flipTwoEdges]
              simp [he01, he23]
            have hsign_eq : (flipTwoEdges G u₀ u₁ u₂ u₃).edgeSign s(a, b) = G.edgeSign s(a, b) :=
              Units.ext (by linarith)
            rw [hsign_eq]
    rw [hset, Set.ncard_insert_of_notMem (by simp [hnot23]),
      Set.ncard_sdiff_singleton_of_mem hmem01, Nat.sub_add_cancel ((Set.ncard_pos).mpr ⟨_, hmem01⟩)]

/-- Every two-edge frustration switch of a large strongly balanced `n`-complete graph lies in its
sign-reshuffling null ensemble and has strictly higher ground state energy than `G`. -/
theorem theorem_three_null_ensemble_strict_gt [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph.LoopedSignedGraph V} (hcomp : IsCompleteSignedGraph G)
    {V₁ V₂ : Set V} (hbip : IsStronglyBalancedBipartition G V₁ V₂)
    (hn₁ : 2 < V₁.ncard) (hn₂ : 2 < V₂.ncard)
    {u₀ u₁ u₂ u₃ : V} (hpos : G.matrixWeight u₀ u₁ = 1) (hneg : G.matrixWeight u₂ u₃ = -1) :
    flipTwoEdges G u₀ u₁ u₂ u₃ ∈ signReshuffleEnsemble G ∧
      groundStateEnergy G < groundStateEnergy (flipTwoEdges G u₀ u₁ u₂ u₃) :=
  ⟨flipTwoEdges_mem_signReshuffleEnsemble hcomp.1 hpos hneg,
    theorem_three_frustrated_groundStateEnergy_gt_of_edges hcomp hbip hn₁ hn₂ hpos hneg⟩

/-- **Boundary sharpness witness for Theorem 3** on `Fin 3` (`n = 3 ≤ 4`, `|V₁| = 2 ≤ 2`,
`|V₂| = 1 ≤ 2`): for the strongly balanced `3`-complete graph with `V₁ = {0, 1}` and `V₂ = {2}`,
switching the positive edge `(0, 1)` and negative edge `(1, 2)` yields another strongly balanced
`3`-complete graph with bipartition `({1, 2}, {0})`, so `E⁰(G_frus) = E⁰(G) = -3`. -/
theorem exists_frustrated_switch_groundStateEnergy_eq_of_small :
    ∃ (G : SimpleGraph.LoopedSignedGraph (Fin 3)) (V₁ V₂ : Set (Fin 3)) (u₀ u₁ u₂ u₃ : Fin 3),
      IsCompleteSignedGraph G ∧ IsStronglyBalancedBipartition G V₁ V₂ ∧
      u₀ ∈ V₁ ∧ u₁ ∈ V₁ ∧ u₀ ≠ u₁ ∧ u₂ ∈ V₁ ∧ u₃ ∈ V₂ ∧
      groundStateEnergy (flipTwoEdges G u₀ u₁ u₂ u₃) = groundStateEnergy G := by
  let V₁ : Set (Fin 3) := {0, 1}
  let V₂ : Set (Fin 3) := {2}
  let G : SimpleGraph.LoopedSignedGraph (Fin 3) :=
    SimpleGraph.LoopedSignedGraph.ofSimpleGraph ⊤
      (Sym2.lift ⟨fun i j : Fin 3 ↦ if (i ∈ V₁ ↔ j ∈ V₁) then (1 : ℤˣ) else (-1 : ℤˣ),
        fun i j ↦ by simp [iff_comm]⟩) (fun _ ↦ none)
  have hcomp : IsCompleteSignedGraph G := ⟨fun v ↦ by simp [G], by simp [G]⟩
  have hmw : ∀ i j : Fin 3,
      G.matrixWeight i j = if i = j then 0 else if (i ∈ V₁ ↔ j ∈ V₁) then 1 else -1 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simpa [SimpleGraph.LoopedSignedGraph.loopWeight_def] using hcomp.1 i
    · have hadj : G.toSimpleGraph.Adj i j := by rw [hcomp.2]; exact hij
      simp only [hij, ↓reduceIte]
      rw [SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _ hadj,
        SimpleGraph.LoopedSignedGraph.edgeSign_ofSimpleGraph_of_mem (by rw [← hcomp.2]; exact hadj)]
      simp only [Sym2.lift_mk]; split_ifs <;> rfl
  have hbip : IsStronglyBalancedBipartition G V₁ V₂ := by
    refine IsStronglyBalancedBipartition.mk ⟨0, by simp [V₁]⟩ ⟨2, by simp [V₂]⟩ ?_ ?_ ?_ ?_
    · ext x; fin_cases x <;> simp [V₁, V₂]
    · rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all [V₁, V₂]
    · intro i j hij h; rw [hmw i j]; simp only [hij, ↓reduceIte]
      fin_cases i <;> fin_cases j <;> simp_all [V₁, V₂]
    · intro i j h
      have hij : i ≠ j := by fin_cases i <;> fin_cases j <;> simp_all [V₁, V₂]
      rw [hmw i j]; simp only [hij, ↓reduceIte]; fin_cases i <;> fin_cases j <;> simp_all [V₁, V₂]
  let G' := flipTwoEdges G 0 1 1 2
  have hcomp' : IsCompleteSignedGraph G' := by
    refine ⟨fun v ↦ ?_, ?_⟩
    · simp only [G', SimpleGraph.LoopedSignedGraph.loopWeight_def, matrixWeight_flipTwoEdges]
      simpa [SimpleGraph.LoopedSignedGraph.loopWeight_def] using hcomp.1 v
    · ext i j
      simp only [G', flipTwoEdges_def, SimpleGraph.LoopedSignedGraph.toSimpleGraph_adj,
        Sym2.mk_isDiag_iff, SimpleGraph.top_adj]
      by_cases hij : i = j
      · simp [hij]
      · have hadj : G.toSimpleGraph.Adj i j := by rw [hcomp.2]; exact hij
        rw [SimpleGraph.LoopedSignedGraph.toSimpleGraph_adj] at hadj
        simp only [hij, ne_eq, not_false_eq_true, true_and] at hadj ⊢; split_ifs <;> simp [hadj]
  let W₁ : Set (Fin 3) := {1, 2}
  let W₂ : Set (Fin 3) := {0}
  have hbip' : IsStronglyBalancedBipartition G' W₁ W₂ := by
    classical
    refine IsStronglyBalancedBipartition.mk ⟨1, by simp [W₁]⟩ ⟨0, by simp [W₂]⟩ ?_ ?_ ?_ ?_
    · ext x; fin_cases x <;> simp [W₁, W₂]
    · rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all [W₁, W₂]
    · intro i j hij h; rw [matrixWeight_flipTwoEdges, hmw i j]; simp only [hij, ↓reduceIte]
      fin_cases i <;> fin_cases j <;> simp_all [V₁, W₁, W₂]
    · intro i j h
      have hij : i ≠ j := by fin_cases i <;> fin_cases j <;> simp_all [W₁, W₂]
      rw [matrixWeight_flipTwoEdges, hmw i j]; simp only [hij, ↓reduceIte]
      fin_cases i <;> fin_cases j <;> simp_all [V₁, W₁, W₂]
  refine ⟨G, V₁, V₂, 0, 1, 1, 2, hcomp, hbip, by simp [V₁], by simp [V₁], by decide,
    by simp [V₁], by simp [V₂], ?_⟩
  rw [theorem_two_stronglyBalanced_groundStateEnergy_eq hcomp' hbip',
    theorem_two_stronglyBalanced_groundStateEnergy_eq hcomp hbip]

/-- Joint non-vacuity witness for **Theorem 3** on `Fin 6` with bipartition `V₁ = {0, 1, 2}` and
`V₂ = {3, 4, 5}` (`|V₁| = |V₂| = 3 > 2`, `n = 6 > 4`). -/
theorem exists_theorem_three_witness_fin_six :
    ∃ (G : SimpleGraph.LoopedSignedGraph (Fin 6)) (V₁ V₂ : Set (Fin 6)) (u₀ u₁ u₂ u₃ : Fin 6),
      IsCompleteSignedGraph G ∧ IsStronglyBalancedBipartition G V₁ V₂ ∧
      u₀ ∈ V₁ ∧ u₁ ∈ V₁ ∧ u₀ ≠ u₁ ∧ u₂ ∈ V₁ ∧ u₃ ∈ V₂ ∧
      groundStateEnergy G = -6 ∧
      groundStateEnergy G < groundStateEnergy (flipTwoEdges G u₀ u₁ u₂ u₃) := by
  classical
  let V₁ : Set (Fin 6) := {i : Fin 6 | i.1 < 3}
  let V₂ : Set (Fin 6) := {i : Fin 6 | 3 ≤ i.1}
  let G : SimpleGraph.LoopedSignedGraph (Fin 6) :=
    SimpleGraph.LoopedSignedGraph.ofSimpleGraph ⊤
      (Sym2.lift ⟨fun i j : Fin 6 ↦ if (i ∈ V₁ ↔ j ∈ V₁) then (1 : ℤˣ) else (-1 : ℤˣ),
        fun i j ↦ by simp [iff_comm]⟩) (fun _ ↦ none)
  have hcomp : IsCompleteSignedGraph G := ⟨fun v ↦ by simp [G], by simp [G]⟩
  have hmw : ∀ i j : Fin 6,
      G.matrixWeight i j = if i = j then 0 else if (i ∈ V₁ ↔ j ∈ V₁) then 1 else -1 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simpa [SimpleGraph.LoopedSignedGraph.loopWeight_def] using hcomp.1 i
    · have hadj : G.toSimpleGraph.Adj i j := by rw [hcomp.2]; exact hij
      simp only [hij, ↓reduceIte]
      rw [SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _ hadj,
        SimpleGraph.LoopedSignedGraph.edgeSign_ofSimpleGraph_of_mem (by rw [← hcomp.2]; exact hadj)]
      simp only [Sym2.lift_mk]; split_ifs <;> rfl
  have hbip : IsStronglyBalancedBipartition G V₁ V₂ := by
    refine IsStronglyBalancedBipartition.mk ⟨0, by simp [V₁]⟩ ⟨3, by simp [V₂]⟩ ?_ ?_ ?_ ?_
    · ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, V₁, V₂]; omega
    · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq, V₁, V₂] at hx1 hx2
      omega
    · intro i j hij h; rw [hmw i j]; simp only [hij, ↓reduceIte]
      rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simp only [Set.mem_ofPred_eq, V₁] at hi hj; simp [V₁, hi, hj]
      · simp only [Set.mem_ofPred_eq, V₂] at hi hj
        have hi' : ¬ i ∈ V₁ := by simp only [Set.mem_ofPred_eq, V₁]; omega
        have hj' : ¬ j ∈ V₁ := by simp only [Set.mem_ofPred_eq, V₁]; omega
        simp [hi', hj']
    · intro i j h
      have hij : i ≠ j := by
        intro heq; subst heq
        rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
          (simp only [Set.mem_ofPred_eq, V₁, V₂] at hi hj; omega)
      rw [hmw i j]; simp only [hij, ↓reduceIte]
      rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simp only [Set.mem_ofPred_eq, V₁, V₂] at hi hj
        have hj' : ¬ j ∈ V₁ := by simp only [Set.mem_ofPred_eq, V₁]; omega
        simp [V₁, hi, hj']
      · simp only [Set.mem_ofPred_eq, V₁, V₂] at hi hj
        have hi' : ¬ i ∈ V₁ := by simp only [Set.mem_ofPred_eq, V₁]; omega
        simp [V₁, hi', hj]
  have hn₁ : 2 < V₁.ncard := by
    rw [← partOneCard_def, partOneCard_eq_card_filter]
    have hsub : ({0, 1, 2} : Finset (Fin 6)) ⊆ Finset.univ.filter (· ∈ V₁) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, V₁]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · decide
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · decide
        · rw [Finset.mem_singleton.mp hx]; decide
    have hc : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
    linarith [Finset.card_le_card hsub]
  have hn₂ : 2 < V₂.ncard := by
    rw [← partOneCard_def, partOneCard_eq_card_filter]
    have hsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ Finset.univ.filter (· ∈ V₂) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, V₂]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · decide
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · decide
        · rw [Finset.mem_singleton.mp hx]; decide
    have hc : ({3, 4, 5} : Finset (Fin 6)).card = 3 := by decide
    linarith [Finset.card_le_card hsub]
  refine ⟨G, V₁, V₂, 0, 1, 2, 3, hcomp, hbip, by simp [V₁], by simp [V₁], by decide,
    by simp [V₁], by simp [V₂], ?_, ?_⟩
  · simpa using theorem_two_stronglyBalanced_groundStateEnergy_eq hcomp hbip
  · exact theorem_three_frustrated_groundStateEnergy_gt hcomp hbip hn₁ hn₂
      (by simp [V₁]) (by simp [V₁]) (by decide) (by simp [V₁]) (by simp [V₂])

end TheoremThree

end Papers.arxiv_2302_07129
