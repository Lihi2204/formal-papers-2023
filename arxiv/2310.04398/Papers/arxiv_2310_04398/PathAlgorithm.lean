module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Johnson, Andrew Lavengood-Ryan,
   "Analysis and Algorithmic Construction of Self-Assembled DNA Complexes", arXiv:2310.04398 (v1),
   https://arxiv.org/abs/2310.04398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04398.Spectrum

import Mathlib.Tactic.Ring

/-!
# Path Algorithm and Connected Realization Sufficiency

This module formalizes Subsection 4.1 (`Algorithm.tex` lines 1--136) of Cory Johnson and Andrew
Lavengood-Ryan, *Analysis and Algorithmic Construction of Self-Assembled DNA Complexes*
(`arXiv:2310.04398v1`).

We construct explicit half-edge bijections implementing Steps 1--5 of the Path Algorithm on
`Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃` (`pathAlgorithmGraph`), prove looplessness, connectedness, alternating
spine-path existence on `2 * R₂ - 1` vertices, and pot realization with distribution
`![R₁, R₂, R₃]`, establish the general connected-realization sufficiency theorem whenever
`R₁ ≤ 1 + R₂ * (e₂ - 1)` (covering `R₂ ≤ R₁`, the swapped-role `R₁ < R₂` regime, and the degenerate
`R₂ = 0` and `e₁ = 1` boundary cases), and verify the order-$29$ benchmark example for
$P = \{\{a^4\}, \{\hat{a}^3\}, \{\hat{a}\}\}$ with distribution `(7, 3, 19)` as well as connected
order-$2$ and order-$6$ realizations for $P = \{\{a^3\}, \{\hat{a}^3\}, \{\hat{a}\}\}$.

## Main declarations

* `Papers.«arxiv-2310.04398».pathAlg_unmatched_a_step3`,
  `Papers.«arxiv-2310.04398».pathAlg_unmatched_ahat_step3`,
  `Papers.«arxiv-2310.04398».pathAlg_unmatched_diff`: arm-count identities after Step 3 of the Path
  Algorithm.
* `Papers.«arxiv-2310.04398».pathAlgorithmGraph`,
  `Papers.«arxiv-2310.04398».pathAlgorithmGraph_connected_and_realizes`: explicit multigraph
  constructed by the Path Algorithm and its correctness theorem.
* `Papers.«arxiv-2310.04398».pathAlgorithmGraph_four_three_props`: connected loopless order-$29$
  realization for `singleBondPot 4 3` with distribution `![7, 3, 19]`.
* `Papers.«arxiv-2310.04398».exists_connected_realizesWithDist_of_le_one_add_mul`,
  `Papers.«arxiv-2310.04398».exists_connected_realizes_of_le_one_add_mul`: connected realization
  sufficiency whenever `0 < e₁`, `1 < e₂`, `0 < R₁ + R₂ + R₃`, `e₁ * R₁ = e₂ * R₂ + R₃`, and
  `R₁ ≤ 1 + R₂ * (e₂ - 1)`.

## Source correspondence

Source files: `Algorithm.tex` (`\label{sec:Algorithms}`,
`\label{Alg:Path}`, lines 14--136) and `Results.tex` (lines
203--221):

* Path Algorithm and proof (`Algorithm.tex` lines 19--86):
  `pathAlg_unmatched_a_step3`, `pathAlg_unmatched_ahat_step3`, `pathAlg_unmatched_diff`,
  `pathAlgorithmGraph`, `pathAlgorithmGraph_connected_and_realizes`.
* Connected-realization theorem and swapped-role remark (`Algorithm.tex` lines 19, 121--125):
  `exists_connected_realizesWithDist_of_le_one_add_mul`,
  `exists_connected_realizes_of_le_one_add_mul`.
* Order-$29$ example (`Algorithm.tex` lines 127--136, `\label{fig:pathex}`) and connected order-$2$
  and order-$6$ realizations (`Results.tex` lines 203--221):
  `pathAlgorithmGraph_four_three_props`,
  `exists_connected_realizes_singleBondPot_three_three_two_six`.
-/

public section

namespace Papers.arxiv_2310_04398

open Set Graph
open scoped BigOperators Graph

/-! ### Path Algorithm Construction and Correctness -/

section PathAlgorithm

/-- Unmatched $a$-half-edges after Step 3 of the Path Algorithm: subtracting the `2 * (R₂ - 1)`
Step 1 half-edges and the `R₁ - (R₂ - 1)` Step 2--3 half-edges from `e₁ * R₁` leaves
`(e₁ - 1) * R₁ - R₂ + 1` unmatched $a$-half-edges. -/
theorem pathAlg_unmatched_a_step3 {e₁ R₁ R₂ : ℕ} (he₁ : 2 ≤ e₁) (hR₂ : 1 ≤ R₂) (hR₁₂ : R₂ ≤ R₁) :
    e₁ * R₁ - 2 * (R₂ - 1) - (R₁ - (R₂ - 1)) = (e₁ - 1) * R₁ - R₂ + 1 := by
  have hsub : (e₁ - 1) * R₁ = e₁ * R₁ - R₁ := by rw [Nat.sub_mul, one_mul]
  have hle : 2 * R₁ ≤ e₁ * R₁ := Nat.mul_le_mul_right R₁ he₁
  omega

/-- Unmatched $\hat{a}$-half-edges on $t_2$ after Step 3 of the Path Algorithm: subtracting the
`2 + 2 * (R₂ - 2)` Step 1 half-edges (for `2 ≤ R₂`) and the `R₁ - (R₂ - 1)` Step 2--3 half-edges
from `e₂ * R₂` leaves `1 + (e₂ - 1) * R₂ - R₁` unmatched $\hat{a}$-half-edges. -/
theorem pathAlg_unmatched_ahat_step3 {e₂ R₁ R₂ : ℕ} (he₂ : 1 < e₂) (hR₂ : 2 ≤ R₂)
    (hR₁₂ : R₂ ≤ R₁) (hle : R₁ ≤ 1 + R₂ * (e₂ - 1)) :
    e₂ * R₂ - (2 + 2 * (R₂ - 2)) - (R₁ - (R₂ - 1)) = 1 + (e₂ - 1) * R₂ - R₁ := by
  have hsub₁ : (e₂ - 1) * R₂ = e₂ * R₂ - R₂ := by rw [Nat.sub_mul, one_mul]
  have hsub₂ : R₂ * (e₂ - 1) = e₂ * R₂ - R₂ := by rw [Nat.mul_comm, hsub₁]
  have hle₂ : 2 * R₂ ≤ e₂ * R₂ := Nat.mul_le_mul_right R₂ he₂
  omega

/-- Difference between unmatched $a$-half-edges and unmatched $\hat{a}$-half-edges after Step 3 of
the Path Algorithm equals `e₁ * R₁ - e₂ * R₂` (`= R₃`). -/
theorem pathAlg_unmatched_diff {e₁ e₂ R₁ R₂ : ℕ} (he₁ : 2 ≤ e₁) (he₂ : 1 < e₂)
    (hR₂ : 1 ≤ R₂) (hR₁₂ : R₂ ≤ R₁) (hle : R₁ ≤ 1 + R₂ * (e₂ - 1))
    (hbal_le : e₂ * R₂ ≤ e₁ * R₁) :
    ((e₁ - 1) * R₁ - R₂ + 1) - (1 + (e₂ - 1) * R₂ - R₁) = e₁ * R₁ - e₂ * R₂ := by
  have hsub₁ : (e₁ - 1) * R₁ = e₁ * R₁ - R₁ := by rw [Nat.sub_mul, one_mul]
  have hsub₂ : (e₂ - 1) * R₂ = e₂ * R₂ - R₂ := by rw [Nat.sub_mul, one_mul]
  have hsub₃ : R₂ * (e₂ - 1) = e₂ * R₂ - R₂ := by rw [Nat.mul_comm, hsub₂]
  have hle₁ : 2 * R₁ ≤ e₁ * R₁ := Nat.mul_le_mul_right R₁ he₁
  have hle₂ : 2 * R₂ ≤ e₂ * R₂ := Nat.mul_le_mul_right R₂ he₂
  omega

private def pathOutPieces {e₁ R₁ k : ℕ} (he₁ : 2 ≤ e₁) (hk : k ≤ R₁) :
    Fin R₁ × Fin e₁ ≃
      (Fin k × Fin 2) ⊕
        (Fin (R₁ - k) ⊕ ((Fin k × Fin (e₁ - 2)) ⊕ (Fin (R₁ - k) × Fin (e₁ - 1)))) where
  toFun := fun ⟨i, p⟩ ↦
    if hi : i.1 < k then
      if hp : p.1 < 2 then .inl (⟨i.1, hi⟩, ⟨p.1, hp⟩)
      else .inr (.inr (.inl (⟨i.1, hi⟩, ⟨p.1 - 2, by omega⟩)))
    else
      if hp : p.1 = 0 then .inr (.inl ⟨i.1 - k, by omega⟩)
      else .inr (.inr (.inr (⟨i.1 - k, by omega⟩, ⟨p.1 - 1, by omega⟩)))
  invFun
    | .inl (m, b) => (⟨m.1, by omega⟩, ⟨b.1, by omega⟩)
    | .inr (.inl r) => (⟨k + r.1, by omega⟩, ⟨0, by omega⟩)
    | .inr (.inr (.inl (m, s))) => (⟨m.1, by omega⟩, ⟨2 + s.1, by omega⟩)
    | .inr (.inr (.inr (r, s))) => (⟨k + r.1, by omega⟩, ⟨1 + s.1, by omega⟩)
  left_inv := fun ⟨i, p⟩ ↦ by dsimp; split_ifs <;> ext <;> dsimp <;> omega
  right_inv := by
    rintro (⟨m, b⟩ | r | ⟨m, s⟩ | ⟨r, s⟩) <;> dsimp
    · split_ifs
      exacts [rfl, absurd b.2 ‹¬ b.1 < 2›, absurd m.2 ‹¬ m.1 < k›, absurd m.2 ‹¬ m.1 < k›]
    · split_ifs
      · exfalso; omega
      · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
    · split_ifs
      · exfalso; omega
      · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Prod.ext rfl (Fin.ext (by dsimp; omega)))
      · exact absurd m.2 ‹¬ m.1 < k›
      · exact absurd m.2 ‹¬ m.1 < k›
    · split_ifs
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · congr 1; congr 1; congr 1; ext <;> dsimp <;> omega

private def pathInT2Pieces {e₂ R₂ : ℕ} (he₂ : 1 < e₂) (hR₂ : 2 ≤ R₂) :
    Fin R₂ × Fin e₂ ≃
      (Fin (R₂ - 1) × Fin 2) ⊕
        (Fin (e₂ - 1) ⊕ ((Fin (R₂ - 2) × Fin (e₂ - 2)) ⊕ Fin (e₂ - 1))) where
  toFun := fun ⟨j, q⟩ ↦
    if hj0 : j.1 = 0 then
      if hq0 : q.1 = 0 then .inl (⟨0, by omega⟩, ⟨0, by decide⟩)
      else .inr (.inl ⟨q.1 - 1, by omega⟩)
    else if hjl : j.1 < R₂ - 1 then
      if hq0 : q.1 = 0 then .inl (⟨j.1 - 1, by omega⟩, ⟨1, by decide⟩)
      else if hq1 : q.1 = 1 then .inl (⟨j.1, hjl⟩, ⟨0, by decide⟩)
      else .inr (.inr (.inl (⟨j.1 - 1, by omega⟩, ⟨q.1 - 2, by omega⟩)))
    else
      if hq0 : q.1 = 0 then .inl (⟨R₂ - 2, by omega⟩, ⟨1, by decide⟩)
      else .inr (.inr (.inr ⟨q.1 - 1, by omega⟩))
  invFun
    | .inl (m, ⟨0, _⟩) =>
      if m.1 = 0 then (⟨0, by omega⟩, ⟨0, by omega⟩) else (⟨m.1, by omega⟩, ⟨1, he₂⟩)
    | .inl (m, ⟨1, _⟩) => (⟨m.1 + 1, by omega⟩, ⟨0, by omega⟩)
    | .inr (.inl s) => (⟨0, by omega⟩, ⟨1 + s.1, by omega⟩)
    | .inr (.inr (.inl (u, s))) => (⟨1 + u.1, by omega⟩, ⟨2 + s.1, by omega⟩)
    | .inr (.inr (.inr s)) => (⟨R₂ - 1, by omega⟩, ⟨1 + s.1, by omega⟩)
  left_inv := fun ⟨j, q⟩ ↦ by
    dsimp; by_cases hj0 : j.1 = 0
    · rw [dite_eq_left_of_eq_true (eq_true hj0)]; split_ifs <;> ext <;> dsimp <;> omega
    · rw [dite_eq_right_of_eq_false (eq_false hj0)]
      by_cases hjl : j.1 < R₂ - 1
      · rw [dite_eq_left_of_eq_true (eq_true hjl)]; split_ifs with hq0 hq1
        · ext <;> dsimp <;> omega
        · dsimp; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
          exact Prod.ext rfl (Fin.ext hq1.symm)
        · ext <;> dsimp <;> omega
      · rw [dite_eq_right_of_eq_false (eq_false hjl)]; split_ifs <;> ext <;> dsimp <;> omega
  right_inv := by
    rintro (⟨m, b⟩ | s | ⟨u, s⟩ | s)
    · fin_cases b
      · by_cases hm0 : m.1 = 0
        · simp only [hm0, ↓reduceIte]; exact congrArg Sum.inl (Prod.ext (Fin.ext hm0.symm) rfl)
        · simp only [hm0, ↓reduceIte, m.2, ↓reduceDIte, Nat.one_ne_zero]
      · dsimp; split_ifs
        exacts [rfl, congrArg Sum.inl (Prod.ext (Fin.ext (by have := m.2; dsimp; omega)) rfl)]
    · dsimp; split_ifs
      · exfalso; omega
      · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
    · dsimp; split_ifs
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
          (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
      · exfalso; have := u.2; omega
      · exfalso; have := u.2; omega
    · dsimp; split_ifs
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega))

private def pathInT2Split {e₂ R₂ : ℕ} (he₂ : 1 < e₂) (hR₂ : 1 ≤ R₂) :
    Fin R₂ × Fin e₂ ≃ (Fin (R₂ - 1) × Fin 2) ⊕ Fin (e₂ * R₂ - 2 * (R₂ - 1)) :=
  if h2 : 2 ≤ R₂ then
    have hcard : (e₂ - 1) + ((R₂ - 2) * (e₂ - 2) + (e₂ - 1)) = e₂ * R₂ - 2 * (R₂ - 1) := by
      have he₂' : 1 ≤ e₂ := by omega
      have he₂'' : 2 ≤ e₂ := by omega
      have hsum : 2 * (R₂ - 1) + ((e₂ - 1) + ((R₂ - 2) * (e₂ - 2) + (e₂ - 1))) = e₂ * R₂ := by
        calc 2 * (R₂ - 1) + ((e₂ - 1) + ((R₂ - 2) * (e₂ - 2) + (e₂ - 1)))
            = 2 * (1 + (e₂ - 1)) + (R₂ - 2) * (2 + (e₂ - 2)) := by
              have : R₂ - 1 = 1 + (R₂ - 2) := by omega
              rw [this]; ring
          _ = 2 * e₂ + (R₂ - 2) * e₂ := by rw [Nat.add_sub_of_le he₂', Nat.add_sub_of_le he₂'']
          _ = (2 + (R₂ - 2)) * e₂ := (Nat.add_mul _ _ _).symm
          _ = e₂ * R₂ := by rw [Nat.add_sub_of_le h2, Nat.mul_comm]
      omega
    (pathInT2Pieces he₂ h2).trans <|
      Equiv.sumCongr (Equiv.refl _) <|
        ((Equiv.sumCongr (Equiv.refl _)
            ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans
          finSumFinEquiv).trans (finCongr hcard)
  else
    have hR₂_eq : R₂ = 1 := by omega
    { toFun := fun ⟨_, q⟩ ↦ .inr ⟨q.1, by subst hR₂_eq; simp [q.2]⟩
      invFun := fun
        | .inl (m, _) => absurd m.2 (by omega)
        | .inr c => (⟨0, hR₂⟩, ⟨c.1, by subst hR₂_eq; simpa using c.2⟩)
      left_inv := fun ⟨j, q⟩ ↦ by
        have hj : j.1 = 0 := by have := j.2; omega
        ext <;> [exact hj.symm; rfl]
      right_inv := by
        rintro (⟨m, _⟩ | c)
        · exact absurd m.2 (by omega)
        · rfl }

private def pathHalfEdgeEquiv {e₁ e₂ R₁ R₂ R₃ : ℕ} (he₁ : 2 ≤ e₁) (he₂ : 1 < e₂)
    (hR₂ : 1 ≤ R₂) (hR₁₂ : R₂ ≤ R₁) (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃ :=
  let k := R₂ - 1
  have hk : k ≤ R₁ := by omega
  have hout_card : (R₁ - k) + (k * (e₁ - 2) + (R₁ - k) * (e₁ - 1)) = (e₂ * R₂ - 2 * k) + R₃ := by
    have he₁' : 1 ≤ e₁ := by omega
    have hsum : 2 * k + ((R₁ - k) + (k * (e₁ - 2) + (R₁ - k) * (e₁ - 1))) = e₁ * R₁ := by
      calc 2 * k + ((R₁ - k) + (k * (e₁ - 2) + (R₁ - k) * (e₁ - 1)))
          = k * (2 + (e₁ - 2)) + (R₁ - k) * (1 + (e₁ - 1)) := by ring
        _ = k * e₁ + (R₁ - k) * e₁ := by rw [Nat.add_sub_of_le he₁, Nat.add_sub_of_le he₁']
        _ = (k + (R₁ - k)) * e₁ := (Nat.add_mul _ _ _).symm
        _ = e₁ * R₁ := by rw [Nat.add_sub_of_le hk, Nat.mul_comm]
    have hle_t₂ : 2 * k ≤ e₂ * R₂ := by
      calc 2 * k ≤ 2 * R₂ := by omega
        _ ≤ e₂ * R₂ := Nat.mul_le_mul_right R₂ he₂
    omega
  let outFlat :
      Fin (R₁ - k) ⊕ ((Fin k × Fin (e₁ - 2)) ⊕ (Fin (R₁ - k) × Fin (e₁ - 1))) ≃
        Fin ((e₂ * R₂ - 2 * k) + R₃) :=
    ((Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv).trans (finCongr hout_card)
  ((pathOutPieces he₁ hk).trans
    (Equiv.sumCongr (Equiv.refl _) (outFlat.trans finSumFinEquiv.symm))).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans
      (Equiv.sumCongr (pathInT2Split he₂ hR₂).symm (Equiv.refl (Fin R₃)))

/-- Explicit multigraph constructed by the Path Algorithm on `Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃` with edge
set `Fin R₁ × Fin e₁` (`2 ≤ e₁`, `1 < e₂`, `1 ≤ R₂`, `R₂ ≤ R₁`, `e₁ * R₁ = e₂ * R₂ + R₃`;
totalized outside this regime with self-source fallback). -/
def pathAlgorithmGraph (e₁ e₂ R₁ R₂ R₃ : ℕ) :
    Graph (Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃) (Fin R₁ × Fin e₁) :=
  if h : 2 ≤ e₁ ∧ 1 < e₂ ∧ 1 ≤ R₂ ∧ R₂ ≤ R₁ ∧ e₁ * R₁ = e₂ * R₂ + R₃ then
    graphOfHalfEdgeEquiv (pathHalfEdgeEquiv h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else
    ofDirectedEdges (fun e ↦ .inl e.1) (fun e ↦ .inl e.1)

@[simp, grind =]
theorem vertexSet_pathAlgorithmGraph (e₁ e₂ R₁ R₂ R₃ : ℕ) :
    V(pathAlgorithmGraph e₁ e₂ R₁ R₂ R₃) = Set.univ := by
  unfold pathAlgorithmGraph; split_ifs <;> simp

@[simp, grind =]
theorem edgeSet_pathAlgorithmGraph (e₁ e₂ R₁ R₂ R₃ : ℕ) :
    E(pathAlgorithmGraph e₁ e₂ R₁ R₂ R₃) = Set.univ := by
  unfold pathAlgorithmGraph; split_ifs <;> simp

private theorem pathAlgorithmGraph_eq_graphOfHalfEdgeEquiv {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₁ : 2 ≤ e₁) (he₂ : 1 < e₂) (hR₂ : 1 ≤ R₂) (hR₁₂ : R₂ ≤ R₁)
    (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    pathAlgorithmGraph e₁ e₂ R₁ R₂ R₃ =
      graphOfHalfEdgeEquiv (pathHalfEdgeEquiv he₁ he₂ hR₂ hR₁₂ hbal) := by
  unfold pathAlgorithmGraph
  exact dite_eq_left_of_eq_true (eq_true ⟨he₁, he₂, hR₂, hR₁₂, hbal⟩)

private theorem pathInT2Split_symm_inl {e₂ R₂ : ℕ} (he₂ : 1 < e₂) (hR₂ : 1 ≤ R₂)
    (h2 : 2 ≤ R₂) (x : Fin (R₂ - 1) × Fin 2) :
    (pathInT2Split he₂ hR₂).symm (.inl x) = (pathInT2Pieces he₂ h2).symm (.inl x) := by
  unfold pathInT2Split; split_ifs; rfl

private theorem pathHalfEdgeEquiv_step1_zero {e₁ e₂ R₁ R₂ R₃ : ℕ} (he₁ : 2 ≤ e₁) (he₂ : 1 < e₂)
    (hR₂ : 1 ≤ R₂) (hR₁₂ : R₂ ≤ R₁) (hbal : e₁ * R₁ = e₂ * R₂ + R₃) {m : ℕ} (hm : m < R₂ - 1) :
    inHalfEdgeVertex (R₁ := R₁)
        (pathHalfEdgeEquiv he₁ he₂ hR₂ hR₁₂ hbal (⟨m, by omega⟩, ⟨0, by omega⟩)) =
      .inr (.inl ⟨m, by omega⟩) := by
  have h2 : 2 ≤ R₂ := by omega
  have hout : pathOutPieces he₁ (show R₂ - 1 ≤ R₁ by omega) (⟨m, by omega⟩, ⟨0, by omega⟩) =
      .inl (⟨m, hm⟩, ⟨0, by decide⟩) := by
    simp only [pathOutPieces, Equiv.coe_fn_mk]
    rw [dite_eq_left_of_eq_true (eq_true hm),
      dite_eq_left_of_eq_true (eq_true (show 0 < 2 by decide))]
  simp only [pathHalfEdgeEquiv, Equiv.trans_apply, hout, Equiv.sumCongr_apply, Equiv.refl_apply,
    Sum.map_inl, Equiv.sumAssoc_symm_apply_inl, pathInT2Split_symm_inl he₂ hR₂ h2,
    inHalfEdgeVertex_inl]
  simp only [pathInT2Pieces, Equiv.coe_fn_symm_mk]
  split_ifs with hm0
  · subst hm0; rfl
  · rfl

private theorem pathHalfEdgeEquiv_step1_one {e₁ e₂ R₁ R₂ R₃ : ℕ} (he₁ : 2 ≤ e₁) (he₂ : 1 < e₂)
    (hR₂ : 1 ≤ R₂) (hR₁₂ : R₂ ≤ R₁) (hbal : e₁ * R₁ = e₂ * R₂ + R₃) {m : ℕ} (hm : m < R₂ - 1) :
    inHalfEdgeVertex (R₁ := R₁)
        (pathHalfEdgeEquiv he₁ he₂ hR₂ hR₁₂ hbal (⟨m, by omega⟩, ⟨1, by omega⟩)) =
      .inr (.inl ⟨m + 1, by omega⟩) := by
  have h2 : 2 ≤ R₂ := by omega
  have hout : pathOutPieces he₁ (show R₂ - 1 ≤ R₁ by omega) (⟨m, by omega⟩, ⟨1, by omega⟩) =
      .inl (⟨m, hm⟩, ⟨1, by decide⟩) := by
    simp only [pathOutPieces, Equiv.coe_fn_mk]
    rw [dite_eq_left_of_eq_true (eq_true hm),
      dite_eq_left_of_eq_true (eq_true (show 1 < 2 by decide))]
  simp only [pathHalfEdgeEquiv, Equiv.trans_apply, hout, Equiv.sumCongr_apply, Equiv.refl_apply,
    Sum.map_inl, Equiv.sumAssoc_symm_apply_inl, pathInT2Split_symm_inl he₂ hR₂ h2,
    inHalfEdgeVertex_inl]
  rfl

private def pathSuffixWalk {e₁ e₂ R₁ R₂ R₃ : ℕ} (he₁ : 2 ≤ e₁) (he₂ : 1 < e₂)
    (hR₂ : 1 ≤ R₂) (hR₁₂ : R₂ ≤ R₁) (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    (m : ℕ) → (hm : m < R₂) →
      (graphOfHalfEdgeEquiv (pathHalfEdgeEquiv he₁ he₂ hR₂ hR₁₂ hbal)).Walk
        (.inr (.inl ⟨m, hm⟩)) (.inr (.inl ⟨R₂ - 1, by omega⟩))
  | m, hm =>
    if hlt : m < R₂ - 1 then
      have hlink₀ :
          (graphOfHalfEdgeEquiv (pathHalfEdgeEquiv he₁ he₂ hR₂ hR₁₂ hbal)).IsLink
            (⟨m, by omega⟩, ⟨0, by omega⟩) (.inr (.inl ⟨m, hm⟩)) (.inl ⟨m, by omega⟩) := by
        rw [graphOfHalfEdgeEquiv_isLink]
        exact .inr ⟨(pathHalfEdgeEquiv_step1_zero he₁ he₂ hR₂ hR₁₂ hbal hlt).symm, rfl⟩
      have hlink₁ :
          (graphOfHalfEdgeEquiv (pathHalfEdgeEquiv he₁ he₂ hR₂ hR₁₂ hbal)).IsLink
            (⟨m, by omega⟩, ⟨1, by omega⟩) (.inl ⟨m, by omega⟩)
            (.inr (.inl ⟨m + 1, by omega⟩)) := by
        rw [graphOfHalfEdgeEquiv_isLink]
        exact .inl ⟨rfl, (pathHalfEdgeEquiv_step1_one he₁ he₂ hR₂ hR₁₂ hbal hlt).symm⟩
      Walk.cons _ hlink₀ (Walk.cons _ hlink₁
        (pathSuffixWalk he₁ he₂ hR₂ hR₁₂ hbal (m + 1) (by omega)))
    else
      have heq : (⟨m, hm⟩ : Fin R₂) = ⟨R₂ - 1, by omega⟩ := Fin.ext (show m = R₂ - 1 by omega)
      heq ▸ Walk.nil
  termination_by m _ => R₂ - m

private theorem pathSuffixWalk_props {e₁ e₂ R₁ R₂ R₃ : ℕ} (he₁ : 2 ≤ e₁) (he₂ : 1 < e₂)
    (hR₂ : 1 ≤ R₂) (hR₁₂ : R₂ ≤ R₁) (hbal : e₁ * R₁ = e₂ * R₂ + R₃)
    (m : ℕ) (hm : m < R₂) :
    let w := pathSuffixWalk he₁ he₂ hR₂ hR₁₂ hbal m hm
    w.IsPath ∧ w.length = 2 * (R₂ - 1 - m) ∧
      (∀ v ∈ w.support,
        (∃ j : Fin R₂, m ≤ j.1 ∧ v = .inr (.inl j)) ∨
          (∃ i : Fin R₁, m ≤ i.1 ∧ v = .inl i)) ∧
      (∀ j : Fin R₂, m ≤ j.1 → .inr (.inl j) ∈ w.support) ∧
      (∀ i : Fin R₁, m ≤ i.1 → i.1 < R₂ - 1 → .inl i ∈ w.support) := by
  induction hk : R₂ - 1 - m generalizing m with
  | zero =>
    have hnlt : ¬ m < R₂ - 1 := by omega
    have hm_eq : m = R₂ - 1 := by omega
    subst hm_eq
    unfold pathSuffixWalk
    rw [dite_eq_right_of_eq_false (eq_false hnlt)]
    simp only [Walk.isPath_def, Walk.support_nil, List.nodup_singleton, Walk.length_nil,
      Nat.mul_zero, List.mem_singleton, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ rfl; exact .inl ⟨⟨R₂ - 1, hm⟩, le_rfl, rfl⟩
    · intro j hj; exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (show j.1 = R₂ - 1 by omega))
    · intro i hi₁ hi₂; omega
  | succ d ih =>
    have hlt : m < R₂ - 1 := by omega
    have hd : R₂ - 1 - (m + 1) = d := by omega
    obtain ⟨hpath', hlen', hmem', ht₂', ht₁'⟩ := ih (m + 1) (by omega) hd
    unfold pathSuffixWalk
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have hnot_t₁ : (.inl ⟨m, by omega⟩ : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃) ∉
        (pathSuffixWalk he₁ he₂ hR₂ hR₁₂ hbal (m + 1) (by omega)).support := by
      intro hin
      rcases hmem' _ hin with ⟨j, _, hj⟩ | ⟨i, hi, heq⟩
      · cases hj
      · injection heq with hi_eq; have : i.1 = m := congrArg Fin.val hi_eq.symm; omega
    have hnot_t₂ : (.inr (.inl ⟨m, hm⟩) : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃) ∉
        (pathSuffixWalk he₁ he₂ hR₂ hR₁₂ hbal (m + 1) (by omega)).support := by
      intro hin
      rcases hmem' _ hin with ⟨j, hj, heq⟩ | ⟨i, _, hi⟩
      · injection heq with heq'; injection heq' with hj_eq
        have : j.1 = m := congrArg Fin.val hj_eq.symm; omega
      · cases hi
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Walk.isPath_cons, Walk.isPath_cons]
      refine ⟨⟨hpath', hnot_t₁⟩, ?_⟩; simp [hnot_t₂]
    · simp only [Walk.length_cons, hlen']; omega
    · intro v hv
      simp only [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv'
      · exact .inl ⟨⟨m, hm⟩, le_rfl, rfl⟩
      · exact .inr ⟨⟨m, by omega⟩, le_rfl, rfl⟩
      · rcases hmem' v hv' with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
        · exact .inl ⟨j, by omega, rfl⟩
        · exact .inr ⟨i, by omega, rfl⟩
    · intro j hj
      simp only [Walk.support_cons, List.mem_cons]
      rcases eq_or_ne j.1 m with hjm | hjm
      · exact .inl (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hjm))
      · exact .inr (.inr (ht₂' j (by omega)))
    · intro i hi₁ hi₂
      simp only [Walk.support_cons, List.mem_cons]
      rcases eq_or_ne i.1 m with him | him
      · exact .inr (.inl (congrArg Sum.inl (Fin.ext him)))
      · exact .inr (.inr (ht₁' i (by omega) hi₂))

/-- Correctness of the Path Algorithm: when `2 ≤ e₁`, `1 < e₂`, `1 ≤ R₂`, `R₂ ≤ R₁`,
`R₁ ≤ 1 + R₂ * (e₂ - 1)`, and `e₁ * R₁ = e₂ * R₂ + R₃`, `pathAlgorithmGraph e₁ e₂ R₁ R₂ R₃` is
loopless, connected, has order `R₁ + R₂ + R₃`, contains an alternating simple path on `2 * R₂ - 1`
vertices from $t_2(0)$ to $t_2(R_2 - 1)$, and realizes `singleBondTiles e₁ e₂` with distribution
`![R₁, R₂, R₃]`. -/
theorem pathAlgorithmGraph_connected_and_realizes {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₁ : 2 ≤ e₁) (he₂ : 1 < e₂) (hR₂ : 1 ≤ R₂) (hR₁₂ : R₂ ≤ R₁)
    (hle : R₁ ≤ 1 + R₂ * (e₂ - 1)) (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    let G := pathAlgorithmGraph e₁ e₂ R₁ R₂ R₃
    G.Loopless ∧ G.Connected ∧ V(G).ncard = R₁ + R₂ + R₃ ∧
      (∃ p : G.Walk (.inr (.inl ⟨0, by omega⟩)) (.inr (.inl ⟨R₂ - 1, by omega⟩)),
        p.IsPath ∧ p.support.length = 2 * R₂ - 1) ∧
      RealizesWithDist (singleBondTiles e₁ e₂) G ![R₁, R₂, R₃] ∧
      Realizes (singleBondPot e₁ e₂) G := by
  intro G
  have hG : G = graphOfHalfEdgeEquiv (pathHalfEdgeEquiv he₁ he₂ hR₂ hR₁₂ hbal) :=
    pathAlgorithmGraph_eq_graphOfHalfEdgeEquiv he₁ he₂ hR₂ hR₁₂ hbal
  rw [hG]
  let π := pathHalfEdgeEquiv he₁ he₂ hR₂ hR₁₂ hbal
  obtain ⟨hloop, hcard, hdist, hreal⟩ :=
    realizesWithDist_of_halfEdgeEquiv (by omega) he₂ (by omega) π
  obtain ⟨hpath, hlen, -, ht₂_mem, ht₁_mem⟩ :=
    pathSuffixWalk_props he₁ he₂ hR₂ hR₁₂ hbal 0 (by omega)
  let spine := pathSuffixWalk he₁ he₂ hR₂ hR₁₂ hbal 0 (by omega)
  have hspine_len : spine.support.length = 2 * R₂ - 1 := by
    rw [Walk.length_support, hlen]; omega
  let v₀ : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃ := .inr (.inl ⟨0, by omega⟩)
  have hreach_spine : ∀ u ∈ spine.support, (graphOfHalfEdgeEquiv π).Reachable v₀ u :=
    fun u hu ↦ (spine.takeUntil u hu).reachable (by simp)
  have ht₂_reach : ∀ j : Fin R₂, (graphOfHalfEdgeEquiv π).Reachable v₀ (.inr (.inl j)) :=
    fun j ↦ hreach_spine _ (ht₂_mem j (Nat.zero_le _))
  have ht₁_reach : ∀ i : Fin R₁, (graphOfHalfEdgeEquiv π).Reachable v₀ (.inl i) := by
    intro i
    by_cases hi : i.1 < R₂ - 1
    · exact hreach_spine _ (ht₁_mem i (Nat.zero_le _) hi)
    · let e : Fin R₁ × Fin e₁ := (i, ⟨0, by omega⟩)
      have hout : pathOutPieces he₁ (show R₂ - 1 ≤ R₁ by omega) e =
          .inr (.inl ⟨i.1 - (R₂ - 1), by omega⟩) := by
        simp only [pathOutPieces, Equiv.coe_fn_mk, e]
        rw [dite_eq_right_of_eq_false (eq_false hi)]; simp
      have hlt_free : i.1 - (R₂ - 1) < e₂ * R₂ - 2 * (R₂ - 1) := by
        have hmul : R₂ * (e₂ - 1) = e₂ * R₂ - R₂ := by rw [Nat.mul_comm, Nat.sub_mul, one_mul]
        have hle₂ : 2 * R₂ ≤ e₂ * R₂ := Nat.mul_le_mul_right R₂ he₂
        have hi_lt : i.1 < R₁ := i.2
        omega
      let c₀ : Fin (e₂ * R₂ - 2 * (R₂ - 1)) := ⟨i.1 - (R₂ - 1), hlt_free⟩
      have hπe : π e = .inl ((pathInT2Split he₂ hR₂).symm (.inr c₀)) := by
        simp only [π, pathHalfEdgeEquiv, Equiv.trans_apply, hout, Equiv.sumCongr_apply,
          Equiv.refl_apply, Sum.map_inr, Sum.map_inl]
        have hcast : ∀ w : Fin ((e₂ * R₂ - 2 * (R₂ - 1)) + R₃), w.1 = c₀.1 →
            finSumFinEquiv.symm w = .inl c₀ := fun w hw ↦ by
          have : w = Fin.castAdd R₃ c₀ := Fin.ext hw
          rw [this, finSumFinEquiv_symm_apply_castAdd]
        rw [hcast _ rfl]; rfl
      let j : Fin R₂ := ((pathInT2Split he₂ hR₂).symm (.inr c₀)).1
      have hlink : (graphOfHalfEdgeEquiv π).IsLink e (.inl i) (.inr (.inl j)) := by
        rw [graphOfHalfEdgeEquiv_isLink]; exact .inl ⟨rfl, by rw [hπe, inHalfEdgeVertex_inl]⟩
      exact (ht₂_reach j).trans hlink.symm.reachable
  have hconn : (graphOfHalfEdgeEquiv π).Connected :=
    connected_graphOfHalfEdgeEquiv π v₀ ht₁_reach ht₂_reach
  exact ⟨hloop, hconn, hcard, ⟨spine, hpath, hspine_len⟩, hdist, hreal⟩

/-- For $P = \{\{a^4\}, \{\hat{a}^3\}, \{\hat{a}\}\}$ and tile distribution `(7, 3, 19)`,
`pathAlgorithmGraph 4 3 7 3 19` is a loopless connected multigraph of order `29` containing a
`5`-vertex alternating spine path and realized by `singleBondPot 4 3` with distribution
`![7, 3, 19]`. -/
theorem pathAlgorithmGraph_four_three_props :
    let G := pathAlgorithmGraph 4 3 7 3 19
    G.Loopless ∧ G.Connected ∧ V(G).ncard = 29 ∧
      (∃ p : G.Walk (.inr (.inl 0)) (.inr (.inl 2)),
        p.IsPath ∧ p.support.length = 5) ∧
      RealizesWithDist (singleBondTiles 4 3) G ![7, 3, 19] ∧
      Realizes (singleBondPot 4 3) G :=
  pathAlgorithmGraph_connected_and_realizes
    (e₁ := 4) (e₂ := 3) (R₁ := 7) (R₂ := 3) (R₃ := 19)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end PathAlgorithm

/-! ### Connected Realization Sufficiency Criterion -/

section ConnectedSufficiency

private def swappedPathHalfEdgeEquiv {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₁ : 2 ≤ e₁) (he₂ : 1 < e₂) (hR₁ : 1 ≤ R₁) (hR₁₂ : R₁ < R₂)
    (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃ :=
  let k := R₁ - 1
  have outSplit : Fin R₁ × Fin e₁ ≃ (Fin k × Fin 2) ⊕ Fin (e₁ * R₁ - 2 * k) :=
    pathInT2Split he₁ hR₁
  have hk₂ : k ≤ R₂ := by omega
  have hin_card :
      (R₂ - k) + (k * (e₂ - 2) + (R₂ - k) * (e₂ - 1)) = e₂ * R₂ - 2 * k := by
    have he₂' : 1 ≤ e₂ := by omega
    have he₂'' : 2 ≤ e₂ := by omega
    have hsum : 2 * k + ((R₂ - k) + (k * (e₂ - 2) + (R₂ - k) * (e₂ - 1))) = e₂ * R₂ := by
      calc 2 * k + ((R₂ - k) + (k * (e₂ - 2) + (R₂ - k) * (e₂ - 1)))
          = k * (2 + (e₂ - 2)) + (R₂ - k) * (1 + (e₂ - 1)) := by ring
        _ = k * e₂ + (R₂ - k) * e₂ := by rw [Nat.add_sub_of_le he₂'', Nat.add_sub_of_le he₂']
        _ = (k + (R₂ - k)) * e₂ := (Nat.add_mul _ _ _).symm
        _ = e₂ * R₂ := by rw [Nat.add_sub_of_le hk₂, Nat.mul_comm]
    omega
  let inT2 : Fin R₂ × Fin e₂ ≃ (Fin k × Fin 2) ⊕ Fin (e₂ * R₂ - 2 * k) :=
    (pathOutPieces he₂ hk₂).trans <|
      Equiv.sumCongr (Equiv.refl _) <|
        (((Equiv.sumCongr (Equiv.refl _)
            ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
          finSumFinEquiv).trans (finCongr hin_card))
  have hrest : e₁ * R₁ - 2 * k = (e₂ * R₂ - 2 * k) + R₃ := by
    have hle : 2 * k ≤ e₂ * R₂ := by
      calc 2 * k ≤ 2 * R₂ := by omega
        _ ≤ e₂ * R₂ := Nat.mul_le_mul_right R₂ he₂
    omega
  (outSplit.trans
    (Equiv.sumCongr (Equiv.refl _) ((finCongr hrest).trans finSumFinEquiv.symm))).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans
      (Equiv.sumCongr inT2.symm (Equiv.refl (Fin R₃)))

private theorem connected_swappedPath {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₁ : 2 ≤ e₁) (he₂ : 1 < e₂) (hR₁ : 1 ≤ R₁) (hR₁₂ : R₁ < R₂)
    (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    (graphOfHalfEdgeEquiv (swappedPathHalfEdgeEquiv he₁ he₂ hR₁ hR₁₂ hbal)).Connected := by
  let π := swappedPathHalfEdgeEquiv he₁ he₂ hR₁ hR₁₂ hbal
  let v₀ : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃ := .inl ⟨0, hR₁⟩
  have hstep1 : ∀ (m : ℕ) (hm : m < R₁ - 1),
      (graphOfHalfEdgeEquiv π).Reachable (.inl ⟨m, by omega⟩) (.inr (.inl ⟨m, by omega⟩)) ∧
      (graphOfHalfEdgeEquiv π).Reachable (.inr (.inl ⟨m, by omega⟩))
        (.inl ⟨m + 1, by omega⟩) := by
    intro m hm
    have h2 : 2 ≤ R₁ := by omega
    let e₀ := (pathInT2Pieces he₁ h2).symm (.inl (⟨m, hm⟩, ⟨0, by decide⟩))
    let e₁_edge := (pathInT2Pieces he₁ h2).symm (.inl (⟨m, hm⟩, ⟨1, by decide⟩))
    have he₀_fst : e₀.1 = ⟨m, by omega⟩ := by
      simp only [e₀, pathInT2Pieces, Equiv.coe_fn_symm_mk]
      split_ifs with hm0
      · exact Fin.ext hm0.symm
      · rfl
    have he₁_fst : e₁_edge.1 = ⟨m + 1, by omega⟩ := rfl
    have hout₀ : pathInT2Split he₁ hR₁ e₀ = .inl (⟨m, hm⟩, ⟨0, by decide⟩) :=
      (pathInT2Split he₁ hR₁).eq_symm_apply.mp
        (pathInT2Split_symm_inl he₁ hR₁ h2 (⟨m, hm⟩, ⟨0, by decide⟩)).symm
    have hout₁ : pathInT2Split he₁ hR₁ e₁_edge = .inl (⟨m, hm⟩, ⟨1, by decide⟩) :=
      (pathInT2Split he₁ hR₁).eq_symm_apply.mp
        (pathInT2Split_symm_inl he₁ hR₁ h2 (⟨m, hm⟩, ⟨1, by decide⟩)).symm
    have hπ₀ : π e₀ = .inl (⟨m, by omega⟩, ⟨0, by omega⟩) := by
      simp [π, swappedPathHalfEdgeEquiv, hout₀, pathOutPieces]
    have hπ₁ : π e₁_edge = .inl (⟨m, by omega⟩, ⟨1, he₂⟩) := by
      simp [π, swappedPathHalfEdgeEquiv, hout₁, pathOutPieces]
    have hlink₀ : (graphOfHalfEdgeEquiv π).IsLink e₀
        (.inl ⟨m, by omega⟩) (.inr (.inl ⟨m, by omega⟩)) := by
      rw [graphOfHalfEdgeEquiv_isLink]
      exact .inl ⟨congrArg Sum.inl he₀_fst.symm, by rw [hπ₀, inHalfEdgeVertex_inl]⟩
    have hlink₁ : (graphOfHalfEdgeEquiv π).IsLink e₁_edge
        (.inr (.inl ⟨m, by omega⟩)) (.inl ⟨m + 1, by omega⟩) := by
      rw [graphOfHalfEdgeEquiv_isLink]
      exact .inr ⟨by rw [hπ₁, inHalfEdgeVertex_inl], congrArg Sum.inl he₁_fst.symm⟩
    exact ⟨hlink₀.reachable, hlink₁.reachable⟩
  have ht₁_reach_nat : ∀ (m : ℕ) (hm : m < R₁),
      (graphOfHalfEdgeEquiv π).Reachable v₀ (.inl ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact Reachable.refl (by simp)
    | succ m ih =>
      intro hm
      have hstep := hstep1 m (by omega)
      exact (ih (by omega)).trans (hstep.1.trans hstep.2)
  have ht₁_reach : ∀ i : Fin R₁, (graphOfHalfEdgeEquiv π).Reachable v₀ (.inl i) :=
    fun ⟨m, hm⟩ ↦ ht₁_reach_nat m hm
  have ht₂_reach : ∀ j : Fin R₂, (graphOfHalfEdgeEquiv π).Reachable v₀ (.inr (.inl j)) := by
    intro j
    let e := π.symm (.inl (j, ⟨0, by omega⟩))
    have hlink : (graphOfHalfEdgeEquiv π).IsLink e (.inl e.1) (.inr (.inl j)) := by
      rw [graphOfHalfEdgeEquiv_isLink]; exact .inl ⟨rfl, by simp [e]⟩
    exact (ht₁_reach e.1).trans hlink.reachable
  exact connected_graphOfHalfEdgeEquiv π v₀ ht₁_reach ht₂_reach

/-- Sufficiency of $R_1 \le 1 + R_2 (e_2 - 1)$ for connected realization: for every `0 < e₁`,
`1 < e₂`, and tile distribution `(R₁, R₂, R₃)` with `0 < R₁ + R₂ + R₃`, `e₁ * R₁ = e₂ * R₂ + R₃`,
and `R₁ ≤ 1 + R₂ * (e₂ - 1)`, there exists a connected loopless multigraph `G` of order
`R₁ + R₂ + R₃` realizing `singleBondTiles e₁ e₂` with distribution `![R₁, R₂, R₃]` (and hence
realizing `singleBondPot e₁ e₂`). -/
theorem exists_connected_realizesWithDist_of_le_one_add_mul {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₁ : 0 < e₁) (he₂ : 1 < e₂) (hpos : 0 < R₁ + R₂ + R₃)
    (hbal : e₁ * R₁ = e₂ * R₂ + R₃) (hle : R₁ ≤ 1 + R₂ * (e₂ - 1)) :
    ∃ G : Graph (Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃) (Fin R₁ × Fin e₁),
      G.Loopless ∧ G.Connected ∧ V(G).ncard = R₁ + R₂ + R₃ ∧
        RealizesWithDist (singleBondTiles e₁ e₂) G ![R₁, R₂, R₃] ∧
        Realizes (singleBondPot e₁ e₂) G := by
  rcases eq_or_ne R₂ 0 with rfl | hR₂0
  · have hR₁_pos : 0 < R₁ := by
      rcases eq_or_ne R₁ 0 with rfl | hR₁0
      · simp at hbal; omega
      · omega
    have hR₁_eq : R₁ = 1 := by simp at hle; omega
    have hcard_eq : Fintype.card (Fin R₁ × Fin e₁) = Fintype.card ((Fin 0 × Fin e₂) ⊕ Fin R₃) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Nat.zero_mul, Nat.zero_add]
      rw [Nat.mul_comm]; omega
    let π : Fin R₁ × Fin e₁ ≃ (Fin 0 × Fin e₂) ⊕ Fin R₃ := Fintype.equivOfCardEq hcard_eq
    obtain ⟨hloop, hcard, hdist, hreal⟩ := realizesWithDist_of_halfEdgeEquiv he₁ he₂ hpos π
    have ht₁_reach : ∀ i : Fin R₁,
        (graphOfHalfEdgeEquiv π).Reachable (.inl ⟨0, hR₁_pos⟩) (.inl i) := fun i ↦ by
      have hi : i = ⟨0, hR₁_pos⟩ := Fin.ext (by have := i.2; omega)
      rw [hi]; exact Reachable.refl (by simp)
    exact ⟨graphOfHalfEdgeEquiv π, hloop,
      connected_graphOfHalfEdgeEquiv π (.inl ⟨0, hR₁_pos⟩) ht₁_reach (fun j ↦ Fin.elim0 j),
      hcard, hdist, hreal⟩
  · have hR₂ : 1 ≤ R₂ := by omega
    rcases eq_or_ne e₁ 1 with rfl | he₁1
    · have hmul : R₂ * (e₂ - 1) = e₂ * R₂ - R₂ := by rw [Nat.mul_comm, Nat.sub_mul, one_mul]
      have hle₂ : R₂ ≤ e₂ * R₂ := Nat.le_mul_of_pos_left R₂ (by omega)
      have hR₂_eq : R₂ = 1 := by omega
      have hcard_eq :
          Fintype.card (Fin R₁ × Fin 1) = Fintype.card ((Fin R₂ × Fin e₂) ⊕ Fin R₃) := by
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
        rw [Nat.mul_one, Nat.mul_comm R₂ e₂]; omega
      let π : Fin R₁ × Fin 1 ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃ := Fintype.equivOfCardEq hcard_eq
      obtain ⟨hloop, hcard, hdist, hreal⟩ := realizesWithDist_of_halfEdgeEquiv he₁ he₂ hpos π
      let v₀ : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃ := .inr (.inl ⟨0, hR₂⟩)
      have ht₂_reach : ∀ j : Fin R₂, (graphOfHalfEdgeEquiv π).Reachable v₀ (.inr (.inl j)) :=
        fun j ↦ by
          have hj : j = ⟨0, hR₂⟩ := Fin.ext (by have := j.2; omega)
          rw [hj]; exact Reachable.refl (by simp)
      have ht₁_reach : ∀ i : Fin R₁, (graphOfHalfEdgeEquiv π).Reachable v₀ (.inl i) := by
        intro i
        let e : Fin R₁ × Fin 1 := (i, ⟨0, Nat.zero_lt_one⟩)
        rcases hπ : π e with ⟨j, _⟩ | l
        · have hj : j = ⟨0, hR₂⟩ := Fin.ext (by have := j.2; omega)
          have hlink : (graphOfHalfEdgeEquiv π).IsLink e v₀ (.inl i) := by
            rw [graphOfHalfEdgeEquiv_isLink]; exact .inr ⟨by simp [v₀, hπ, hj], rfl⟩
          exact hlink.reachable
        · exact absurd l.2 (by omega)
      exact ⟨graphOfHalfEdgeEquiv π, hloop,
        connected_graphOfHalfEdgeEquiv π v₀ ht₁_reach ht₂_reach, hcard, hdist, hreal⟩
    · have he₁2 : 2 ≤ e₁ := by omega
      have hR₁_pos : 1 ≤ R₁ := by
        rcases eq_or_ne R₁ 0 with rfl | hR₁0
        · have : 0 < e₂ * R₂ := Nat.mul_pos (by omega) hR₂
          simp at hbal; omega
        · omega
      rcases le_or_gt R₂ R₁ with hR₁₂ | hR₁₂
      · obtain ⟨hloop, hconn, hcard, -, hdist, hreal⟩ :=
          pathAlgorithmGraph_connected_and_realizes he₁2 he₂ hR₂ hR₁₂ hle hbal
        exact ⟨pathAlgorithmGraph e₁ e₂ R₁ R₂ R₃, hloop, hconn, hcard, hdist, hreal⟩
      · let π := swappedPathHalfEdgeEquiv he₁2 he₂ hR₁_pos hR₁₂ hbal
        obtain ⟨hloop, hcard, hdist, hreal⟩ := realizesWithDist_of_halfEdgeEquiv he₁ he₂ hpos π
        exact ⟨graphOfHalfEdgeEquiv π, hloop,
          connected_swappedPath he₁2 he₂ hR₁_pos hR₁₂ hbal, hcard, hdist, hreal⟩

/-- Connected pot-realization corollary of `exists_connected_realizesWithDist_of_le_one_add_mul`:
whenever `0 < e₁`, `1 < e₂`, `0 < R₁ + R₂ + R₃`, `e₁ * R₁ = e₂ * R₂ + R₃`, and
`R₁ ≤ 1 + R₂ * (e₂ - 1)`, `singleBondPot e₁ e₂` realizes a connected loopless multigraph of order
`R₁ + R₂ + R₃`. -/
theorem exists_connected_realizes_of_le_one_add_mul {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₁ : 0 < e₁) (he₂ : 1 < e₂) (hpos : 0 < R₁ + R₂ + R₃)
    (hbal : e₁ * R₁ = e₂ * R₂ + R₃) (hle : R₁ ≤ 1 + R₂ * (e₂ - 1)) :
    ∃ G : Graph (Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃) (Fin R₁ × Fin e₁),
      G.Loopless ∧ G.Connected ∧ V(G).ncard = R₁ + R₂ + R₃ ∧
        Realizes (singleBondPot e₁ e₂) G := by
  obtain ⟨G, hloop, hconn, hcard, _, hreal⟩ :=
    exists_connected_realizesWithDist_of_le_one_add_mul he₁ he₂ hpos hbal hle
  exact ⟨G, hloop, hconn, hcard, hreal⟩

/-- Connected loopless multigraph realizations of orders `2` and `6` for
$P = \{\{a^3\}, \{\hat{a}^3\}, \{\hat{a}\}\}$ (`singleBondPot 3 3`). -/
theorem exists_connected_realizes_singleBondPot_three_three_two_six :
    (∃ (α β : Type) (G : Graph α β),
      G.Loopless ∧ G.Connected ∧ V(G).ncard = 2 ∧ Realizes (singleBondPot 3 3) G) ∧
    (∃ (α β : Type) (G : Graph α β),
      G.Loopless ∧ G.Connected ∧ V(G).ncard = 6 ∧ Realizes (singleBondPot 3 3) G) := by
  obtain ⟨G₂, hl₂, hc₂, hn₂, hr₂⟩ := exists_connected_realizes_of_le_one_add_mul
    (e₁ := 3) (e₂ := 3) (R₁ := 1) (R₂ := 1) (R₃ := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨G₆, hl₆, hc₆, hn₆, hr₆⟩ := exists_connected_realizes_of_le_one_add_mul
    (e₁ := 3) (e₂ := 3) (R₁ := 2) (R₂ := 1) (R₃ := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨_, _, G₂, hl₂, hc₂, hn₂, hr₂⟩, ⟨_, _, G₆, hl₆, hc₆, hn₆, hr₆⟩⟩

end ConnectedSufficiency

end Papers.arxiv_2310_04398
