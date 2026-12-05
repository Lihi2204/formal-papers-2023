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
# Cycle Algorithm for Connected DNA Complexes

This module formalizes Subsection 4.2 (`Algorithm.tex` lines 143--228) of Cory Johnson and Andrew
Lavengood-Ryan, *Analysis and Algorithmic Construction of Self-Assembled DNA Complexes*
(`arXiv:2310.04398v1`).

We construct explicit half-edge bijections implementing Steps 1--6 of the Cycle Algorithm on
`Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃` (`cycleAlgorithmGraph`) in the `1 ≤ R₁ ≤ R₂` regime, establish all
intermediate arm-count identities and capacity inequalities, prove looplessness, connectedness,
central alternating `2 * R₁`-cycle existence, and pot realization with distribution
`![R₁, R₂, R₃]`, and verify the order-$19$ benchmark example for
$P = \{\{a^6\}, \{\hat{a}^4\}, \{\hat{a}\}\}$ with distribution `(7, 10, 2)`.

## Main declarations

* `Papers.«arxiv-2310.04398».cycleAlg_unmatched_a_per_t1`,
  `Papers.«arxiv-2310.04398».cycleAlg_remaining_t2_lt_free_a`,
  `Papers.«arxiv-2310.04398».cycleAlg_remaining_t2_le_free_a`,
  `Papers.«arxiv-2310.04398».cycleAlg_step5_bound`,
  `Papers.«arxiv-2310.04398».cycleAlg_step6_eq`: arm-count identities and capacity bounds for Steps
  1--6 of the Cycle Algorithm.
* `Papers.«arxiv-2310.04398».cycleAlgorithmGraph`,
  `Papers.«arxiv-2310.04398».cycleAlgorithmGraph_connected_and_realizes`: explicit multigraph
  constructed by the Cycle Algorithm and its correctness theorem.
* `Papers.«arxiv-2310.04398».cycleAlgorithmGraph_six_four_props`: connected loopless order-$19$
  realization containing a central $14$-cycle for `singleBondPot 6 4` with distribution
  `![7, 10, 2]`.

## Source correspondence

Source file: `Algorithm.tex` (`\label{sec:Algorithms}`,
`\label{Alg:cycle}`, lines 143--228):

* Cycle Algorithm and proof (`Algorithm.tex` lines 151--216):
  `cycleAlg_unmatched_a_per_t1`, `cycleAlg_remaining_t2_lt_free_a`,
  `cycleAlg_remaining_t2_le_free_a`, `counterexample_cycleAlg_strict_ineq`,
  `cycleAlg_step5_bound`, `cycleAlg_step6_eq`, `cycleAlgorithmGraph`,
  `cycleAlgorithmGraph_connected_and_realizes`.
* Order-$19$ example (`Algorithm.tex` lines 218--227, `\label{fig:cycleex}`):
  `cycleAlgorithmGraph_six_four_props`.

## Formalization notes

* In the proof of the Cycle Algorithm (`Algorithm.tex` lines 186 and 193), under the regime
  $R_1 \le R_2$ (`Algorithm.tex` line 147), the proof asserts the strict inequalities
  $R_2 - R_1 < R_1(e_1 - e_2)$ and $e_2(R_2 - R_1) > R_2 - R_1$, which fail at equality
  $R_1 = R_2$ (e.g., $e_1 = e_2 = 3$, $R_1 = R_2 = 1$, $R_3 = 0$, where both sides equal $0$;
  `counterexample_cycleAlg_strict_ineq`). Non-strict inequality holds across the entire
  $R_1 \le R_2$ regime (`cycleAlg_remaining_t2_le_free_a`) and suffices for the algorithm
  (`cycleAlgorithmGraph_connected_and_realizes`).
-/

public section

namespace Papers.arxiv_2310_04398

open Set Graph
open scoped BigOperators Graph

/-! ### Cycle Algorithm Construction and Correctness -/

section CycleAlgorithm

/-- Unpaired $a$-half-edges per $t_1$ vertex after Steps 1 and 2 of the Cycle Algorithm:
subtracting the `2` cycle half-edges and the `(e₂ - 2) / 2` and `(e₂ - 1) / 2`
(`= ⌈(e₂ - 2) / 2⌉`) parallel half-edges from `e₁` leaves `e₁ - e₂` free $a$-half-edges on each
copy of $t_1$. -/
theorem cycleAlg_unmatched_a_per_t1 {e₁ e₂ : ℕ} (he₂ : 1 < e₂) :
    e₁ - ((e₂ - 2) / 2 + (e₂ - 1) / 2) - 2 = e₁ - e₂ := by
  omega

/-- Strict inequality in Steps 3--4 of the Cycle Algorithm when `R₁ < R₂`: there are strictly more
free $a$-half-edges `R₁ * (e₁ - e₂)` after Steps 1--2 than remaining copies `R₂ - R₁` of $t_2$. -/
theorem cycleAlg_remaining_t2_lt_free_a {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₂ : 1 < e₂) (hR₁₂ : R₁ < R₂) (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    R₂ - R₁ < R₁ * (e₁ - e₂) := by
  have hsub₁ : R₁ * (e₁ - e₂) = e₁ * R₁ - e₂ * R₁ := by
    rw [Nat.mul_sub, Nat.mul_comm e₁, Nat.mul_comm e₂]
  have hsub₂ : e₂ * (R₂ - R₁) = e₂ * R₂ - e₂ * R₁ := Nat.mul_sub _ _ _
  have hgt : 1 * (R₂ - R₁) < e₂ * (R₂ - R₁) := Nat.mul_lt_mul_of_pos_right he₂ (by omega)
  omega

/-- Non-strict form of the Steps 3--4 Cycle Algorithm bound holding for all `R₁ ≤ R₂` (including
`R₁ = R₂`). -/
theorem cycleAlg_remaining_t2_le_free_a {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₂ : 1 < e₂) (hR₁₂ : R₁ ≤ R₂) (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    R₂ - R₁ ≤ R₁ * (e₁ - e₂) := by
  rcases eq_or_lt_of_le hR₁₂ with rfl | hlt
  · simp
  · exact le_of_lt (cycleAlg_remaining_t2_lt_free_a he₂ hlt hbal)

/-- Counterexample to the strict inequality `R₂ - R₁ < R₁ * (e₁ - e₂)` (`e₂ * (R₂ - R₁) > R₂ - R₁`)
asserted in the Cycle Algorithm proof when `R₁ = R₂` is permitted (`Algorithm.tex` lines 186, 193):
at `e₁ = 3`, `e₂ = 3`, `R₁ = 1`, `R₂ = 1`, `R₃ = 0`, all standing hypotheses hold and the
algorithm succeeds (`cycleAlgorithmGraph_connected_and_realizes`), yet both sides equal `0`. -/
theorem counterexample_cycleAlg_strict_ineq :
    ∃ e₁ e₂ R₁ R₂ R₃ : ℕ,
      0 < e₁ ∧ 1 < e₂ ∧ e₂ ≤ e₁ ∧ 1 ≤ R₁ ∧ R₁ ≤ R₂ ∧
      e₁ * R₁ = e₂ * R₂ + R₃ ∧
      R₁ * (e₁ - e₂) = R₂ - R₁ ∧ e₂ * (R₂ - R₁) = R₂ - R₁ :=
  ⟨3, 3, 1, 1, 0, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

/-- Step 5 bound of the Cycle Algorithm: the `(R₂ - R₁) * (e₂ - 1)` remaining $\hat{a}$-half-edges
on the outer $t_2$ vertices do not exceed the `R₁ * (e₁ - e₂) - (R₂ - R₁)` free $a$-half-edges
remaining after Steps 3--4. -/
theorem cycleAlg_step5_bound {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₂ : 1 < e₂) (hR₁₂ : R₁ ≤ R₂) (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    (R₂ - R₁) * (e₂ - 1) ≤ R₁ * (e₁ - e₂) - (R₂ - R₁) := by
  have hsub₁ : R₁ * (e₁ - e₂) = e₁ * R₁ - e₂ * R₁ := by
    rw [Nat.mul_sub, Nat.mul_comm e₁, Nat.mul_comm e₂]
  have hsub₂ : (R₂ - R₁) * (e₂ - 1) = e₂ * (R₂ - R₁) - (R₂ - R₁) := by
    rw [Nat.mul_sub, mul_one, Nat.mul_comm]
  have hsub₃ : e₂ * (R₂ - R₁) = e₂ * R₂ - e₂ * R₁ := Nat.mul_sub _ _ _
  have hle : R₂ - R₁ ≤ e₂ * (R₂ - R₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hle_r : e₂ * R₁ ≤ e₂ * R₂ := Nat.mul_le_mul_left e₂ hR₁₂
  omega

/-- Step 6 identity of the Cycle Algorithm: after all `R₂` copies of $t_2$ have been fully matched,
the number `R₁ * (e₁ - e₂) - e₂ * (R₂ - R₁)` of remaining unmatched $a$-half-edges equals `R₃`. -/
theorem cycleAlg_step6_eq {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (hR₁₂ : R₁ ≤ R₂) (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    R₁ * (e₁ - e₂) - e₂ * (R₂ - R₁) = R₃ := by
  have hsub₁ : R₁ * (e₁ - e₂) = e₁ * R₁ - e₂ * R₁ := by
    rw [Nat.mul_sub, Nat.mul_comm e₁, Nat.mul_comm e₂]
  have hsub₂ : e₂ * (R₂ - R₁) = e₂ * R₂ - e₂ * R₁ := Nat.mul_sub _ _ _
  have hle_r : e₂ * R₁ ≤ e₂ * R₂ := Nat.mul_le_mul_left e₂ hR₁₂
  omega

private def cycleOutSplit {e₁ e₂ R₁ : ℕ} (he₁₂ : e₂ ≤ e₁) :
    Fin R₁ × Fin e₁ ≃ (Fin R₁ × Fin e₂) ⊕ (Fin R₁ × Fin (e₁ - e₂)) where
  toFun := fun ⟨i, p⟩ ↦
    if hp : p.1 < e₂ then .inl (i, ⟨p.1, hp⟩) else .inr (i, ⟨p.1 - e₂, by omega⟩)
  invFun
    | .inl (i, q) => (i, ⟨q.1, by omega⟩)
    | .inr (i, s) => (i, ⟨e₂ + s.1, by omega⟩)
  left_inv := fun ⟨i, p⟩ ↦ by
    dsimp; split_ifs with hp
    · rfl
    · exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  right_inv := by
    rintro (⟨i, q⟩ | ⟨i, s⟩) <;> dsimp
    · split_ifs
      · rfl
      · exfalso; exact ‹¬ q.1 < e₂› q.2
    · split_ifs
      · exfalso; omega
      · exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by dsimp; omega)))

private def finCyclePred {R₁ : ℕ} (hR₁ : 1 ≤ R₁) (i : Fin R₁) : Fin R₁ :=
  if hi : i.1 = 0 then ⟨R₁ - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩

private def finCycleSucc {R₁ : ℕ} (hR₁ : 1 ≤ R₁) (j : Fin R₁) : Fin R₁ :=
  if hj : j.1 + 1 < R₁ then ⟨j.1 + 1, hj⟩ else ⟨0, hR₁⟩

private theorem finCycleSucc_pred {R₁ : ℕ} (hR₁ : 1 ≤ R₁) (i : Fin R₁) :
    finCycleSucc hR₁ (finCyclePred hR₁ i) = i := by
  unfold finCyclePred finCycleSucc
  by_cases hi : i.1 = 0
  · rw [dite_eq_left_of_eq_true (eq_true hi)]; dsimp
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    exact Fin.ext hi.symm
  · rw [dite_eq_right_of_eq_false (eq_false hi)]; dsimp
    rw [dite_eq_left_of_eq_true (eq_true (show i.1 - 1 + 1 < R₁ by have := i.2; omega))]
    exact Fin.ext (by dsimp; omega)

private theorem finCyclePred_succ {R₁ : ℕ} (hR₁ : 1 ≤ R₁) (j : Fin R₁) :
    finCyclePred hR₁ (finCycleSucc hR₁ j) = j := by
  unfold finCycleSucc finCyclePred
  by_cases hj : j.1 + 1 < R₁
  · rw [dite_eq_left_of_eq_true (eq_true hj)]; exact Fin.ext rfl
  · rw [dite_eq_right_of_eq_false (eq_false hj)]; dsimp
    exact Fin.ext (by have := j.2; dsimp; omega)

private def cycleRingEquiv {e₂ R₁ : ℕ} (hR₁ : 1 ≤ R₁) :
    Fin R₁ × Fin e₂ ≃ Fin R₁ × Fin e₂ where
  toFun := fun ⟨i, q⟩ ↦
    if q.1 ≤ (e₂ - 2) / 2 then (i, q) else (finCyclePred hR₁ i, q)
  invFun := fun ⟨j, q⟩ ↦
    if q.1 ≤ (e₂ - 2) / 2 then (j, q) else (finCycleSucc hR₁ j, q)
  left_inv := fun ⟨i, q⟩ ↦ by
    dsimp; by_cases hq : q.1 ≤ (e₂ - 2) / 2 <;> simp [hq, finCycleSucc_pred]
  right_inv := fun ⟨j, q⟩ ↦ by
    dsimp; by_cases hq : q.1 ≤ (e₂ - 2) / 2 <;> simp [hq, finCyclePred_succ]

private def cycleInT2Split {e₂ R₁ R₂ : ℕ} (he₂ : 1 < e₂) (hR₁₂ : R₁ ≤ R₂) :
    Fin R₂ × Fin e₂ ≃
      (Fin R₁ × Fin e₂) ⊕ (Fin (R₂ - R₁) ⊕ (Fin (R₂ - R₁) × Fin (e₂ - 1))) where
  toFun := fun ⟨j, q⟩ ↦
    if hj : j.1 < R₁ then .inl (⟨j.1, hj⟩, q)
    else if hq : q.1 = 0 then .inr (.inl ⟨j.1 - R₁, by omega⟩)
    else .inr (.inr (⟨j.1 - R₁, by omega⟩, ⟨q.1 - 1, by omega⟩))
  invFun
    | .inl (i, q) => (⟨i.1, by omega⟩, q)
    | .inr (.inl r) => (⟨R₁ + r.1, by omega⟩, ⟨0, by omega⟩)
    | .inr (.inr (r, s)) => (⟨R₁ + r.1, by omega⟩, ⟨1 + s.1, by omega⟩)
  left_inv := fun ⟨j, q⟩ ↦ by dsimp; split_ifs <;> ext <;> dsimp <;> omega
  right_inv := by
    rintro (⟨i, q⟩ | r | ⟨r, s⟩) <;> dsimp
    · split_ifs
      · rfl
      · exfalso; exact ‹¬ i.1 < R₁› i.2
      · exfalso; exact ‹¬ i.1 < R₁› i.2
    · split_ifs
      · exfalso; omega
      · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
    · split_ifs
      · exfalso; omega
      · exfalso; omega
      · exact congrArg (Sum.inr ∘ Sum.inr)
          (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))

private def cycleHalfEdgeEquiv {e₁ e₂ R₁ R₂ R₃ : ℕ} (he₂ : 1 < e₂) (he₁₂ : e₂ ≤ e₁)
    (hR₁ : 1 ≤ R₁) (hR₁₂ : R₁ ≤ R₂) (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃ :=
  have hfree_card :
      R₁ * (e₁ - e₂) = ((R₂ - R₁) + (R₂ - R₁) * (e₂ - 1)) + R₃ := by
    have hmul₁ : R₁ * (e₁ - e₂) = e₁ * R₁ - e₂ * R₁ := by
      rw [Nat.mul_sub, Nat.mul_comm e₁, Nat.mul_comm e₂]
    have hmul₂ : (R₂ - R₁) + (R₂ - R₁) * (e₂ - 1) = e₂ * R₂ - e₂ * R₁ := by
      calc (R₂ - R₁) + (R₂ - R₁) * (e₂ - 1)
          = (R₂ - R₁) * (1 + (e₂ - 1)) := by ring
        _ = (R₂ - R₁) * e₂ := by rw [Nat.add_sub_of_le (show 1 ≤ e₂ by omega)]
        _ = e₂ * R₂ - e₂ * R₁ := by rw [Nat.mul_comm, Nat.mul_sub]
    have hle_r : e₂ * R₁ ≤ e₂ * R₂ := Nat.mul_le_mul_left e₂ hR₁₂
    omega
  let freeToOuter :
      Fin R₁ × Fin (e₁ - e₂) ≃
        (Fin (R₂ - R₁) ⊕ (Fin (R₂ - R₁) × Fin (e₂ - 1))) ⊕ Fin R₃ :=
    (finProdFinEquiv.trans (finCongr hfree_card)).trans <|
      finSumFinEquiv.symm.trans <|
        Equiv.sumCongr
          (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm))
          (Equiv.refl (Fin R₃))
  ((cycleOutSplit he₁₂).trans (Equiv.sumCongr (cycleRingEquiv hR₁) freeToOuter)).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans
      (Equiv.sumCongr (cycleInT2Split he₂ hR₁₂).symm (Equiv.refl (Fin R₃)))

/-- Explicit multigraph constructed by the Cycle Algorithm on `Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃` with edge
set `Fin R₁ × Fin e₁` (`1 < e₂`, `e₂ ≤ e₁`, `1 ≤ R₁`, `R₁ ≤ R₂`, `e₁ * R₁ = e₂ * R₂ + R₃`;
totalized outside this regime with self-source fallback). -/
def cycleAlgorithmGraph (e₁ e₂ R₁ R₂ R₃ : ℕ) :
    Graph (Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃) (Fin R₁ × Fin e₁) :=
  if h : 1 < e₂ ∧ e₂ ≤ e₁ ∧ 1 ≤ R₁ ∧ R₁ ≤ R₂ ∧ e₁ * R₁ = e₂ * R₂ + R₃ then
    graphOfHalfEdgeEquiv (cycleHalfEdgeEquiv h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else
    ofDirectedEdges (fun e ↦ .inl e.1) (fun e ↦ .inl e.1)

@[simp, grind =]
theorem vertexSet_cycleAlgorithmGraph (e₁ e₂ R₁ R₂ R₃ : ℕ) :
    V(cycleAlgorithmGraph e₁ e₂ R₁ R₂ R₃) = Set.univ := by
  unfold cycleAlgorithmGraph; split_ifs <;> simp

@[simp, grind =]
theorem edgeSet_cycleAlgorithmGraph (e₁ e₂ R₁ R₂ R₃ : ℕ) :
    E(cycleAlgorithmGraph e₁ e₂ R₁ R₂ R₃) = Set.univ := by
  unfold cycleAlgorithmGraph; split_ifs <;> simp

private theorem cycleAlgorithmGraph_eq_graphOfHalfEdgeEquiv {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₂ : 1 < e₂) (he₁₂ : e₂ ≤ e₁) (hR₁ : 1 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    cycleAlgorithmGraph e₁ e₂ R₁ R₂ R₃ =
      graphOfHalfEdgeEquiv (cycleHalfEdgeEquiv he₂ he₁₂ hR₁ hR₁₂ hbal) := by
  unfold cycleAlgorithmGraph
  exact dite_eq_left_of_eq_true (eq_true ⟨he₂, he₁₂, hR₁, hR₁₂, hbal⟩)

private theorem cycleHalfEdgeEquiv_step1_fwd {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₂ : 1 < e₂) (he₁₂ : e₂ ≤ e₁) (hR₁ : 1 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (hbal : e₁ * R₁ = e₂ * R₂ + R₃) (k : Fin R₁) :
    inHalfEdgeVertex (R₁ := R₁)
        (cycleHalfEdgeEquiv he₂ he₁₂ hR₁ hR₁₂ hbal (k, ⟨0, by omega⟩)) =
      .inr (.inl ⟨k.1, by omega⟩) := by
  have hout : cycleOutSplit he₁₂ (k, ⟨0, by omega⟩) = .inl (k, ⟨0, by omega⟩) := by
    simp only [cycleOutSplit, Equiv.coe_fn_mk]
    rw [dite_eq_left_of_eq_true (eq_true (show 0 < e₂ by omega))]
  have hring : cycleRingEquiv (e₂ := e₂) hR₁ (k, ⟨0, by omega⟩) = (k, ⟨0, by omega⟩) := by
    simp [cycleRingEquiv]
  simp only [cycleHalfEdgeEquiv, Equiv.trans_apply, hout, Equiv.sumCongr_apply, Sum.map_inl,
    hring, Equiv.sumAssoc_symm_apply_inl, inHalfEdgeVertex_inl]
  rfl

private theorem cycleHalfEdgeEquiv_step1_back {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₂ : 1 < e₂) (he₁₂ : e₂ ≤ e₁) (hR₁ : 1 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (hbal : e₁ * R₁ = e₂ * R₂ + R₃) (k : Fin R₁) :
    inHalfEdgeVertex (R₁ := R₁)
        (cycleHalfEdgeEquiv he₂ he₁₂ hR₁ hR₁₂ hbal (k, ⟨e₂ - 1, by omega⟩)) =
      .inr (.inl ⟨(finCyclePred hR₁ k).1, by omega⟩) := by
  have hout : cycleOutSplit he₁₂ (k, ⟨e₂ - 1, by omega⟩) = .inl (k, ⟨e₂ - 1, by omega⟩) := by
    simp only [cycleOutSplit, Equiv.coe_fn_mk]
    rw [dite_eq_left_of_eq_true (eq_true (show e₂ - 1 < e₂ by omega))]
  have hnotle : ¬ e₂ - 1 ≤ (e₂ - 2) / 2 := by omega
  have hring : cycleRingEquiv (e₂ := e₂) hR₁ (k, ⟨e₂ - 1, by omega⟩) =
      (finCyclePred hR₁ k, ⟨e₂ - 1, by omega⟩) := by
    simp only [cycleRingEquiv, Equiv.coe_fn_mk, hnotle, ↓reduceIte]
  simp only [cycleHalfEdgeEquiv, Equiv.trans_apply, hout, Equiv.sumCongr_apply, Sum.map_inl,
    hring, Equiv.sumAssoc_symm_apply_inl, inHalfEdgeVertex_inl]
  rfl

private def cycleRingWalkFrom {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₂ : 1 < e₂) (he₁₂ : e₂ ≤ e₁) (hR₁ : 1 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    (m : ℕ) → (hm : m < R₁) →
      (graphOfHalfEdgeEquiv (cycleHalfEdgeEquiv he₂ he₁₂ hR₁ hR₁₂ hbal)).Walk
        (.inl ⟨m, hm⟩) (.inl ⟨0, hR₁⟩)
  | m, hm =>
    have hlink₀ :
        (graphOfHalfEdgeEquiv (cycleHalfEdgeEquiv he₂ he₁₂ hR₁ hR₁₂ hbal)).IsLink
          (⟨m, hm⟩, ⟨0, by omega⟩) (.inl ⟨m, hm⟩) (.inr (.inl ⟨m, by omega⟩)) := by
      rw [graphOfHalfEdgeEquiv_isLink]
      exact .inl ⟨rfl, (cycleHalfEdgeEquiv_step1_fwd he₂ he₁₂ hR₁ hR₁₂ hbal ⟨m, hm⟩).symm⟩
    if hlt : m + 1 < R₁ then
      have hpred : (finCyclePred hR₁ ⟨m + 1, hlt⟩).1 = m := by simp [finCyclePred]
      have hlink₁ :
          (graphOfHalfEdgeEquiv (cycleHalfEdgeEquiv he₂ he₁₂ hR₁ hR₁₂ hbal)).IsLink
            (⟨m + 1, hlt⟩, ⟨e₂ - 1, by omega⟩)
            (.inr (.inl ⟨m, by omega⟩)) (.inl ⟨m + 1, hlt⟩) := by
        rw [graphOfHalfEdgeEquiv_isLink]
        refine .inr ⟨?_, rfl⟩
        rw [cycleHalfEdgeEquiv_step1_back he₂ he₁₂ hR₁ hR₁₂ hbal ⟨m + 1, hlt⟩]
        exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hpred.symm)
      Walk.cons _ hlink₀ (Walk.cons _ hlink₁
        (cycleRingWalkFrom he₂ he₁₂ hR₁ hR₁₂ hbal (m + 1) hlt))
    else
      have hpred₀ : (finCyclePred hR₁ ⟨0, hR₁⟩).1 = m := by
        simp only [finCyclePred, ↓reduceDIte]; omega
      have hlink₁ :
          (graphOfHalfEdgeEquiv (cycleHalfEdgeEquiv he₂ he₁₂ hR₁ hR₁₂ hbal)).IsLink
            (⟨0, hR₁⟩, ⟨e₂ - 1, by omega⟩)
            (.inr (.inl ⟨m, by omega⟩)) (.inl ⟨0, hR₁⟩) := by
        rw [graphOfHalfEdgeEquiv_isLink]
        refine .inr ⟨?_, rfl⟩
        rw [cycleHalfEdgeEquiv_step1_back he₂ he₁₂ hR₁ hR₁₂ hbal ⟨0, hR₁⟩]
        exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hpred₀.symm)
      Walk.cons _ hlink₀ (Walk.cons _ hlink₁ Walk.nil)
  termination_by m _ => R₁ - m

private theorem cycleRingWalkFrom_props {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₂ : 1 < e₂) (he₁₂ : e₂ ≤ e₁) (hR₁ : 1 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (hbal : e₁ * R₁ = e₂ * R₂ + R₃) (m : ℕ) (hm : m < R₁) :
    let w := cycleRingWalkFrom he₂ he₁₂ hR₁ hR₁₂ hbal m hm
    w.length = 2 * (R₁ - m) ∧ w.edges.Nodup ∧ w.support.dropLast.Nodup ∧
      (∀ e ∈ w.edges, (e.2.1 = 0 ∧ m ≤ e.1.1) ∨ (e.2.1 = e₂ - 1 ∧ (m + 1 ≤ e.1.1 ∨ e.1.1 = 0))) ∧
      (∀ v ∈ w.support.dropLast,
        (∃ i : Fin R₁, m ≤ i.1 ∧ v = .inl i) ∨
          (∃ j : Fin R₂, m ≤ j.1 ∧ j.1 < R₁ ∧ v = .inr (.inl j))) ∧
      (∀ i : Fin R₁, m ≤ i.1 → .inl i ∈ w.support) ∧
      (∀ j : Fin R₂, m ≤ j.1 → j.1 < R₁ → .inr (.inl j) ∈ w.support) := by
  induction hk : R₁ - 1 - m generalizing m with
  | zero =>
    have hnlt : ¬ m + 1 < R₁ := by omega
    unfold cycleRingWalkFrom
    rw [dite_eq_right_of_eq_false (eq_false hnlt)]
    have hne_edge :
        ((⟨m, hm⟩, ⟨0, by omega⟩) : Fin R₁ × Fin e₁) ≠ (⟨0, hR₁⟩, ⟨e₂ - 1, by omega⟩) := by
      intro heq
      have h2 := congrArg (fun x : Fin R₁ × Fin e₁ ↦ x.2.1) heq
      dsimp at h2; omega
    refine ⟨by simp; omega, by simp [hne_edge], by simp, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact .inl ⟨rfl, le_rfl⟩
      · exact .inr ⟨rfl, .inr rfl⟩
    · intro v hv
      dsimp only at hv
      rw [Walk.support_cons, Walk.support_cons, Walk.support_nil] at hv
      change v ∈ [.inl ⟨m, hm⟩, .inr (.inl ⟨m, by omega⟩)] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact .inl ⟨⟨m, hm⟩, le_rfl, rfl⟩
      · exact .inr ⟨⟨m, by omega⟩, le_rfl, hm, rfl⟩
    · intro i hi
      have him : i = ⟨m, hm⟩ := Fin.ext (show i.1 = m by have := i.2; omega)
      simp [him]
    · intro j hj₁ hj₂
      have hjm : j = ⟨m, by omega⟩ := Fin.ext (show j.1 = m by omega)
      simp [hjm]
  | succ d ih =>
    have hlt : m + 1 < R₁ := by omega
    have hd : R₁ - 1 - (m + 1) = d := by omega
    obtain ⟨hlen', hedges_nd, hdrop_nd, hedges_mem, hdrop_mem, ht₁_mem, ht₂_mem⟩ :=
      ih (m + 1) hlt hd
    let w' := cycleRingWalkFrom he₂ he₁₂ hR₁ hR₁₂ hbal (m + 1) hlt
    unfold cycleRingWalkFrom
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have he₀_not : ((⟨m, hm⟩, ⟨0, by omega⟩) : Fin R₁ × Fin e₁) ∉ w'.edges := by
      intro hin
      rcases hedges_mem _ hin with ⟨_, hge⟩ | ⟨hq, _⟩ <;> dsimp at * <;> omega
    have he₁_not : ((⟨m + 1, hlt⟩, ⟨e₂ - 1, by omega⟩) : Fin R₁ × Fin e₁) ∉ w'.edges := by
      intro hin
      rcases hedges_mem _ hin with ⟨hq, _⟩ | ⟨_, hge⟩ <;> dsimp at * <;> omega
    have he₀₁_ne :
        ((⟨m, hm⟩, ⟨0, by omega⟩) : Fin R₁ × Fin e₁) ≠ (⟨m + 1, hlt⟩, ⟨e₂ - 1, by omega⟩) := by
      intro heq
      have h2 := congrArg (fun x : Fin R₁ × Fin e₁ ↦ x.2.1) heq
      dsimp at h2; omega
    have hv₀_not : (.inl ⟨m, hm⟩ : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃) ∉ w'.support.dropLast := by
      intro hin
      rcases hdrop_mem _ hin with ⟨i, hi, heq⟩ | ⟨_, _, _, hj⟩
      · injection heq with hi_eq; have : i.1 = m := congrArg Fin.val hi_eq.symm; omega
      · cases hj
    have hv₁_not : (.inr (.inl ⟨m, by omega⟩) : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃) ∉
        w'.support.dropLast := by
      intro hin
      rcases hdrop_mem _ hin with ⟨_, _, hi⟩ | ⟨j, hj, _, heq⟩
      · cases hi
      · injection heq with heq'; injection heq' with hj_eq
        have : j.1 = m := congrArg Fin.val hj_eq.symm; omega
    refine ⟨by simp only [Walk.length_cons, hlen']; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨he₀₁_ne, he₀_not⟩, he₁_not, hedges_nd⟩
    · simp only [Walk.support_cons]
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.dropLast_cons_of_ne_nil w'.support_ne_nil, List.nodup_cons, List.nodup_cons]
      exact ⟨by simp [hv₀_not], hv₁_not, hdrop_nd⟩
    · intro e he
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he'
      · exact .inl ⟨rfl, le_rfl⟩
      · exact .inr ⟨rfl, .inl le_rfl⟩
      · rcases hedges_mem e he' with ⟨hq, hge⟩ | ⟨hq, hge⟩
        · exact .inl ⟨hq, by omega⟩
        · exact .inr ⟨hq, hge.imp (fun h ↦ by omega) id⟩
    · intro v hv
      simp only [Walk.support_cons] at hv
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.dropLast_cons_of_ne_nil w'.support_ne_nil, List.mem_cons, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv'
      · exact .inl ⟨⟨m, hm⟩, le_rfl, rfl⟩
      · exact .inr ⟨⟨m, by omega⟩, le_rfl, hm, rfl⟩
      · rcases hdrop_mem v hv' with ⟨i, hi, rfl⟩ | ⟨j, hj₁, hj₂, rfl⟩
        · exact .inl ⟨i, by omega, rfl⟩
        · exact .inr ⟨j, by omega, hj₂, rfl⟩
    · intro i hi
      simp only [Walk.support_cons, List.mem_cons]
      rcases eq_or_ne i.1 m with him | him
      · exact .inl (congrArg Sum.inl (Fin.ext him))
      · exact .inr (.inr (ht₁_mem i (by omega)))
    · intro j hj₁ hj₂
      simp only [Walk.support_cons, List.mem_cons]
      rcases eq_or_ne j.1 m with hjm | hjm
      · exact .inr (.inl (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hjm)))
      · exact .inr (.inr (ht₂_mem j (by omega) hj₂))

/-- Correctness of the Cycle Algorithm: when `1 < e₂`, `e₂ ≤ e₁`, `1 ≤ R₁`, `R₁ ≤ R₂`, and
`e₁ * R₁ = e₂ * R₂ + R₃`, `cycleAlgorithmGraph e₁ e₂ R₁ R₂ R₃` is loopless, connected, has order
`R₁ + R₂ + R₃`, contains a central alternating cycle of length `2 * R₁`, and realizes
`singleBondTiles e₁ e₂` with distribution `![R₁, R₂, R₃]`. -/
theorem cycleAlgorithmGraph_connected_and_realizes {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₂ : 1 < e₂) (he₁₂ : e₂ ≤ e₁) (hR₁ : 1 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (hbal : e₁ * R₁ = e₂ * R₂ + R₃) :
    let G := cycleAlgorithmGraph e₁ e₂ R₁ R₂ R₃
    G.Loopless ∧ G.Connected ∧ V(G).ncard = R₁ + R₂ + R₃ ∧
      (∃ c : G.Walk (.inl ⟨0, hR₁⟩) (.inl ⟨0, hR₁⟩),
        c.IsCycle ∧ c.length = 2 * R₁) ∧
      RealizesWithDist (singleBondTiles e₁ e₂) G ![R₁, R₂, R₃] ∧
      Realizes (singleBondPot e₁ e₂) G := by
  intro G
  have hG : G = graphOfHalfEdgeEquiv (cycleHalfEdgeEquiv he₂ he₁₂ hR₁ hR₁₂ hbal) :=
    cycleAlgorithmGraph_eq_graphOfHalfEdgeEquiv he₂ he₁₂ hR₁ hR₁₂ hbal
  rw [hG]
  let π := cycleHalfEdgeEquiv he₂ he₁₂ hR₁ hR₁₂ hbal
  obtain ⟨hloop, hcard, hdist, hreal⟩ :=
    realizesWithDist_of_halfEdgeEquiv (by omega) he₂ (by omega) π
  obtain ⟨hlen, hedges_nd, hdrop_nd, -, -, ht₁_mem, ht₂_ring_mem⟩ :=
    cycleRingWalkFrom_props he₂ he₁₂ hR₁ hR₁₂ hbal 0 hR₁
  let ringWalk := cycleRingWalkFrom he₂ he₁₂ hR₁ hR₁₂ hbal 0 hR₁
  have hring_len : ringWalk.length = 2 * R₁ := by omega
  have hring_cycle : ringWalk.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨fun hnil ↦ ?_, hedges_nd,
      (ringWalk.tail_support_perm_dropLast_support.nodup_iff).mpr hdrop_nd⟩
    have hz : ringWalk.length = 0 := by rw [hnil, Walk.length_nil]
    omega
  let v₀ : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃ := .inl ⟨0, hR₁⟩
  have hreach_ring : ∀ u ∈ ringWalk.support, (graphOfHalfEdgeEquiv π).Reachable v₀ u :=
    fun u hu ↦ (ringWalk.takeUntil u hu).reachable (by simp)
  have ht₁_reach : ∀ i : Fin R₁, (graphOfHalfEdgeEquiv π).Reachable v₀ (.inl i) :=
    fun i ↦ hreach_ring _ (ht₁_mem i (Nat.zero_le _))
  have ht₂_reach : ∀ j : Fin R₂, (graphOfHalfEdgeEquiv π).Reachable v₀ (.inr (.inl j)) := by
    intro j
    by_cases hj : j.1 < R₁
    · exact hreach_ring _ (ht₂_ring_mem j (Nat.zero_le _) hj)
    · let y : (Fin R₂ × Fin e₂) ⊕ Fin R₃ := .inl (j, ⟨0, by omega⟩)
      let e : Fin R₁ × Fin e₁ := π.symm y
      have hlink : (graphOfHalfEdgeEquiv π).IsLink e (.inl e.1) (.inr (.inl j)) := by
        rw [graphOfHalfEdgeEquiv_isLink]; exact .inl ⟨rfl, by simp [e, y]⟩
      exact (ht₁_reach e.1).trans hlink.reachable
  have hconn : (graphOfHalfEdgeEquiv π).Connected :=
    connected_graphOfHalfEdgeEquiv π v₀ ht₁_reach ht₂_reach
  exact ⟨hloop, hconn, hcard, ⟨ringWalk, hring_cycle, hring_len⟩, hdist, hreal⟩

/-- For $P = \{\{a^6\}, \{\hat{a}^4\}, \{\hat{a}\}\}$ and tile distribution `(7, 10, 2)`,
`cycleAlgorithmGraph 6 4 7 10 2` is a loopless connected multigraph of order `19` containing a
central `14`-cycle and realized by `singleBondPot 6 4` with distribution `![7, 10, 2]`. -/
theorem cycleAlgorithmGraph_six_four_props :
    let G := cycleAlgorithmGraph 6 4 7 10 2
    G.Loopless ∧ G.Connected ∧ V(G).ncard = 19 ∧
      (∃ c : G.Walk (.inl 0) (.inl 0), c.IsCycle ∧ c.length = 14) ∧
      RealizesWithDist (singleBondTiles 6 4) G ![7, 10, 2] ∧
      Realizes (singleBondPot 6 4) G :=
  cycleAlgorithmGraph_connected_and_realizes
    (e₁ := 6) (e₂ := 4) (R₁ := 7) (R₂ := 10) (R₃ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end CycleAlgorithm

end Papers.arxiv_2310_04398
