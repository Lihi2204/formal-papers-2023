module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dheer Noal Desai, "Spectral Turán problems
   for intersecting even cycles", arXiv:2303.15635, https://arxiv.org/abs/2303.15635, DOI:
   https://doi.org/10.1016/j.laa.2023.11.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Tauto

/-!
# Intersecting Cycles, Even Cycles, and Cycle–Path Hybrids (`arXiv:2303.15635`)

This module defines the intersecting cycle, intersecting even cycle, intersecting even cycle-path,
and non-center edge-deleted intersecting even cycle `SimpleGraph` families from Dheer Noal Desai,
*Spectral Turán problems for intersecting even cycles* (`main.tex`),
together with their bipartitions, vertex counts, complete-bipartite embeddings, connectedness, and
bipartition-size uniqueness under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_15635.kappaVal`: branch-excess sum `∑ i, (k i - 1)`.
- `Papers.arxiv_2303_15635.intersectingCycle`, `Papers.arxiv_2303_15635.intersectingEvenCycle`:
  cycles intersecting at a unique central vertex `none`.
- `Papers.arxiv_2303_15635.iecEvenPart`, `Papers.arxiv_2303_15635.iecOddPart`:
  canonical covering bipartition of `intersectingEvenCycle k` of sizes `κ + 1` and `κ + t`.
- `isContained_completeBipartiteGraph_of_isBipartiteWith`,
  `intersectingEvenCycle_isContained_completeBipartiteGraph`, and
  `isContained_completeBipartiteGraph_of_isContained_intersectingEvenCycle`.
- `Papers.arxiv_2303_15635.free_cycleGraph_four_intersectingEvenCycle`: `C_4`-freeness when
  `∀ i, 3 ≤ k i`.
- `Papers.arxiv_2303_15635.intersectingEvenCyclePath`: cycle-path hybrid family
  $\mathcal{CP}_{2k_1,\dots,2k_{t_1}; 2p_1,\dots,2p_{t_2}}$.
- `Papers.arxiv_2303_15635.iecDeleteNoncenterEdges`: connected spanning subgraphs obtained from
  `intersectingEvenCycle k` by deleting at most one non-central edge per constituent cycle, along
  with `connected_iecDeleteNoncenterEdges`, `isBipartiteWith_eq_or_eq_swap_of_connected`,
  `min_card_bipartition_of_connected_le_intersectingEvenCycle`, and
  `min_card_bipartition_iecDeleteNoncenterEdges`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (`lines 71–185`) and Section 3
(`lines 235–249`):
- `\label{intersectiong circuits in large complete bipartite graphs}`:
  `isContained_completeBipartiteGraph_of_isBipartiteWith`,
  `intersectingEvenCycle_isContained_completeBipartiteGraph`.
- `\label{remark for intersectiong circuits in large complete bipartite graphs}`:
  `isContained_completeBipartiteGraph_of_isContained_intersectingEvenCycle`.
- `\label{remark two on intersecting cycles and paths}`:
  `iecDeleteNoncenterEdges`, `connected_iecDeleteNoncenterEdges`,
  `isBipartiteWith_iecDeleteNoncenterEdges`, `min_card_bipartition_iecDeleteNoncenterEdges`.

## Formalization Notes

None in this module; source statement notes are documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2303_15635

open Finset SimpleGraph

/-! ### 1. Branch-Excess Parameter and Intersecting Cycles -/

section IntersectingCycles

/-- The branch-excess sum `κ := ∑ i : Fin t, (k i - 1)` associated with cycle half-lengths
`k : Fin t → ℕ`. -/
def kappaVal {t : ℕ} (k : Fin t → ℕ) : ℕ :=
  ∑ i : Fin t, (k i - 1)

theorem kappaVal_def {t : ℕ} (k : Fin t → ℕ) :
    kappaVal k = ∑ i : Fin t, (k i - 1) :=
  rfl

/-- For `k i = 2` everywhere, `kappaVal k = t`. -/
@[simp, grind =]
theorem kappaVal_const_two (t : ℕ) : kappaVal (fun _ : Fin t ↦ 2) = t := by
  simp [kappaVal]

/-- If `2 ≤ k i` for all `i`, then `t ≤ kappaVal k`. -/
theorem le_kappaVal_of_two_le {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) :
    t ≤ kappaVal k := by
  calc t = ∑ _i : Fin t, 1 := by simp
    _ ≤ ∑ i : Fin t, (k i - 1) := Finset.sum_le_sum fun i _ ↦ by have := hk i; omega

/-- Branch-excess sum across `Sum.elim k p ∘ finSumFinEquiv.symm` splits additively. -/
@[simp, grind =]
theorem kappaVal_sumElim_comp_finSumFinEquiv_symm {t₁ t₂ : ℕ} (k : Fin t₁ → ℕ)
    (p : Fin t₂ → ℕ) :
    kappaVal (Sum.elim k p ∘ finSumFinEquiv.symm) =
      (∑ i : Fin t₁, (k i - 1)) + (∑ j : Fin t₂, (p j - 1)) := by
  rw [kappaVal_def]
  have hcomp := Equiv.sum_comp finSumFinEquiv.symm (fun q : Fin t₁ ⊕ Fin t₂ ↦ Sum.elim k p q - 1)
  simpa [Fintype.sum_sum_type] using hcomp

/-- Adjacency relation for the intersecting cycle graph $C_{m_1, \dots, m_t}$ on
`Option (Σ i : Fin t, Fin (m i - 1))`, with `none` as the unique center vertex. -/
def intersectingCycleAdj {t : ℕ} (m : Fin t → ℕ) :
    Option (Σ i : Fin t, Fin (m i - 1)) → Option (Σ i : Fin t, Fin (m i - 1)) → Prop
  | none, some ⟨i, j⟩ => 3 ≤ m i ∧ (j.1 = 0 ∨ j.1 + 2 = m i)
  | some ⟨i, j⟩, none => 3 ≤ m i ∧ (j.1 = 0 ∨ j.1 + 2 = m i)
  | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ =>
      i₁ = i₂ ∧ 3 ≤ m i₁ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)
  | none, none => False

/-- The intersecting cycle graph $C_{m_1, \dots, m_t}$ obtained by joining `t` cycles of lengths
`m i` (`3 ≤ m i`) at the unique center vertex `none`. -/
def intersectingCycle {t : ℕ} (m : Fin t → ℕ) :
    SimpleGraph (Option (Σ i : Fin t, Fin (m i - 1))) where
  Adj := intersectingCycleAdj m
  symm.symm u v h := by
    cases u <;> cases v <;> simp only [intersectingCycleAdj] at h ⊢
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.1 ▸ h.2.1, h.2.2.symm⟩
  loopless.irrefl u h := by
    cases u with
    | none => exact h
    | some p => rcases h with ⟨_, _, h1 | h1⟩ <;> omega

theorem intersectingCycle_def {t : ℕ} (m : Fin t → ℕ) :
    (intersectingCycle m).Adj = intersectingCycleAdj m :=
  rfl

/-- Decidability of adjacency in `intersectingCycle`. -/
instance instDecidableRelIntersectingCycleAdj {t : ℕ} (m : Fin t → ℕ) :
    DecidableRel (intersectingCycle m).Adj
  | none, none => inferInstanceAs (Decidable False)
  | none, some ⟨i, j⟩ => inferInstanceAs (Decidable (3 ≤ m i ∧ (j.1 = 0 ∨ j.1 + 2 = m i)))
  | some ⟨i, j⟩, none => inferInstanceAs (Decidable (3 ≤ m i ∧ (j.1 = 0 ∨ j.1 + 2 = m i)))
  | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ =>
      inferInstanceAs (Decidable (i₁ = i₂ ∧ 3 ≤ m i₁ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)))

private lemma some_iec_eq {t : ℕ} {k : Fin t → ℕ} {i₁ i₂ : Fin t}
    {j₁ : Fin (2 * k i₁ - 1)} {j₂ : Fin (2 * k i₂ - 1)} (hi : i₁ = i₂) (hj : j₁.1 = j₂.1) :
    (some ⟨i₁, j₁⟩ : Option (Σ i : Fin t, Fin (2 * k i - 1))) = some ⟨i₂, j₂⟩ := by
  subst hi
  exact congrArg some (congrArg (Sigma.mk i₁) (Fin.ext hj))

theorem not_intersectingCycle_adj_none_none {t : ℕ} {m : Fin t → ℕ} :
    ¬ (intersectingCycle m).Adj none none := id

@[simp, grind =]
theorem intersectingCycle_adj_none_some {t : ℕ} {m : Fin t → ℕ} {i : Fin t}
    {j : Fin (m i - 1)} :
    (intersectingCycle m).Adj none (some ⟨i, j⟩) ↔ 3 ≤ m i ∧ (j.1 = 0 ∨ j.1 + 2 = m i) :=
  Iff.rfl

@[simp, grind =]
theorem intersectingCycle_adj_some_none {t : ℕ} {m : Fin t → ℕ} {i : Fin t}
    {j : Fin (m i - 1)} :
    (intersectingCycle m).Adj (some ⟨i, j⟩) none ↔ 3 ≤ m i ∧ (j.1 = 0 ∨ j.1 + 2 = m i) :=
  Iff.rfl

@[simp, grind =]
theorem intersectingCycle_adj_some_some {t : ℕ} {m : Fin t → ℕ} {i₁ i₂ : Fin t}
    {j₁ : Fin (m i₁ - 1)} {j₂ : Fin (m i₂ - 1)} :
    (intersectingCycle m).Adj (some ⟨i₁, j₁⟩) (some ⟨i₂, j₂⟩) ↔
      i₁ = i₂ ∧ 3 ≤ m i₁ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) :=
  Iff.rfl

private theorem card_intersectingCycle {t : ℕ} (m : Fin t → ℕ) :
    Fintype.card (Option (Σ i : Fin t, Fin (m i - 1))) = 1 + ∑ i : Fin t, (m i - 1) := by
  simp [Fintype.card_option, Fintype.card_sigma, Nat.add_comm]

/-! ### 2. Intersecting Even Cycles and Canonical Bipartitions -/

/-- The intersecting even cycle graph $C_{2k_1, \dots, 2k_t}$ obtained by intersecting `t` even
cycles of lengths `2 * k i` (`2 ≤ k i`) at the unique center vertex `none`. -/
def intersectingEvenCycle {t : ℕ} (k : Fin t → ℕ) :
    SimpleGraph (Option (Σ i : Fin t, Fin (2 * k i - 1))) :=
  intersectingCycle (fun i ↦ 2 * k i)

theorem intersectingEvenCycle_def {t : ℕ} (k : Fin t → ℕ) :
    intersectingEvenCycle k = intersectingCycle (fun i ↦ 2 * k i) :=
  rfl

/-- Decidability of adjacency in `intersectingEvenCycle`. -/
instance instDecidableRelIntersectingEvenCycleAdj {t : ℕ} (k : Fin t → ℕ) :
    DecidableRel (intersectingEvenCycle k).Adj :=
  instDecidableRelIntersectingCycleAdj (fun i ↦ 2 * k i)

theorem not_intersectingEvenCycle_adj_none_none {t : ℕ} {k : Fin t → ℕ} :
    ¬ (intersectingEvenCycle k).Adj none none :=
  id

@[simp, grind =]
theorem intersectingEvenCycle_adj_none_some {t : ℕ} {k : Fin t → ℕ} {i : Fin t}
    {j : Fin (2 * k i - 1)} :
    (intersectingEvenCycle k).Adj none (some ⟨i, j⟩) ↔
      2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i) := by
  rw [intersectingEvenCycle_def, intersectingCycle_adj_none_some]
  constructor <;> rintro ⟨hk, hj⟩ <;> exact ⟨by omega, hj⟩

@[simp, grind =]
theorem intersectingEvenCycle_adj_some_none {t : ℕ} {k : Fin t → ℕ} {i : Fin t}
    {j : Fin (2 * k i - 1)} :
    (intersectingEvenCycle k).Adj (some ⟨i, j⟩) none ↔
      2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i) := by
  rw [intersectingEvenCycle_def, intersectingCycle_adj_some_none]
  constructor <;> rintro ⟨hk, hj⟩ <;> exact ⟨by omega, hj⟩

@[simp, grind =]
theorem intersectingEvenCycle_adj_some_some {t : ℕ} {k : Fin t → ℕ} {i₁ i₂ : Fin t}
    {j₁ : Fin (2 * k i₁ - 1)} {j₂ : Fin (2 * k i₂ - 1)} :
    (intersectingEvenCycle k).Adj (some ⟨i₁, j₁⟩) (some ⟨i₂, j₂⟩) ↔
      i₁ = i₂ ∧ 2 ≤ k i₁ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) := by
  rw [intersectingEvenCycle_def, intersectingCycle_adj_some_some]
  constructor <;> rintro ⟨hi, hk, hj⟩ <;> exact ⟨hi, by omega, hj⟩

/-- Exact vertex count `2 * κ + t + 1` of `intersectingEvenCycle k` when `∀ i, 2 ≤ k i`. -/
theorem card_intersectingEvenCycle {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) :
    Fintype.card (Option (Σ i : Fin t, Fin (2 * k i - 1))) = 2 * kappaVal k + t + 1 := by
  rw [card_intersectingCycle, kappaVal_def]
  have hsum : ∑ i : Fin t, (2 * k i - 1) = ∑ i : Fin t, (2 * (k i - 1) + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by have := hk i; omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← Finset.mul_sum]
  omega

/-- Each branch cycle `cycleGraph (2 * k i)` embeds into `intersectingEvenCycle k` whenever
`2 ≤ k i`. -/
theorem cycleGraph_isContained_intersectingEvenCycle {t : ℕ} {k : Fin t → ℕ} (i : Fin t)
    (hi : 2 ≤ k i) :
    cycleGraph (2 * k i) ⊑ intersectingEvenCycle k := by
  let f : Fin (2 * k i) → Option (Σ j : Fin t, Fin (2 * k j - 1)) := fun a ↦
    if ha : a.1 = 0 then none else some ⟨i, ⟨a.1 - 1, by have := a.2; omega⟩⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp [f, ha, hb] at hab
    · simp [f, ha, hb] at hab
    · simp only [f, ha, hb, ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq,
        Fin.mk.injEq, true_and] at hab
      exact Fin.ext (by omega)
  refine ⟨⟨f, fun {a b} hab ↦ ?_⟩, hf_inj⟩
  have hne : a ≠ b := (cycleGraph (2 * k i)).ne_of_adj hab
  rw [cycleGraph_adj'] at hab
  by_cases ha : a.1 = 0
  · have hb0 : b.1 ≠ 0 := fun h ↦ hne (Fin.ext (ha.trans h.symm))
    have hble : a ≤ b := Fin.le_def.mpr (by rw [ha]; exact Nat.zero_le _)
    have hb_val : b.1 = 1 ∨ b.1 = 2 * k i - 1 := by
      rcases hab with hsub | hsub
      · have hlt : a < b := lt_of_le_of_ne hble hne
        rw [Fin.coe_sub_iff_lt.mpr hlt, ha, Nat.add_zero] at hsub
        have hbp : b.1 < 2 * k i := b.2
        omega
      · rw [Fin.sub_val_of_le hble, ha, Nat.sub_zero] at hsub
        exact Or.inl hsub
    simp only [f, ha, hb0, ↓reduceDIte, intersectingEvenCycle_adj_none_some]
    have hbp : b.1 < 2 * k i := b.2
    refine ⟨hi, ?_⟩
    rcases hb_val with hb1 | hb1 <;> [left; right] <;> omega
  · by_cases hb : b.1 = 0
    · have hale : b ≤ a := Fin.le_def.mpr (by rw [hb]; exact Nat.zero_le _)
      have ha_val : a.1 = 1 ∨ a.1 = 2 * k i - 1 := by
        rcases hab with hsub | hsub
        · rw [Fin.sub_val_of_le hale, hb, Nat.sub_zero] at hsub
          exact Or.inl hsub
        · have hlt : b < a := lt_of_le_of_ne hale hne.symm
          rw [Fin.coe_sub_iff_lt.mpr hlt, hb, Nat.add_zero] at hsub
          have hap : a.1 < 2 * k i := a.2
          omega
      simp only [f, ha, hb, ↓reduceDIte, intersectingEvenCycle_adj_some_none]
      have hap : a.1 < 2 * k i := a.2
      refine ⟨hi, ?_⟩
      rcases ha_val with ha1 | ha1 <;> [left; right] <;> omega
    · simp only [f, ha, hb, ↓reduceDIte, intersectingEvenCycle_adj_some_some]
      refine ⟨trivial, hi, ?_⟩
      rcases hab with hsub | hsub
      · have hgt : b < a := by
          by_contra! hle
          have hsub' : (2 * k i + a.1 - b.1) = 1 := by
            by_cases hlt : a < b
            · rw [Fin.coe_sub_iff_lt.mpr hlt] at hsub; exact hsub
            · have heq : a = b := le_antisymm hle (not_lt.mp hlt)
              exact absurd heq hne
          have hblt : b.1 < 2 * k i := b.2
          omega
        rw [Fin.sub_val_of_le hgt.le] at hsub
        have : b.1 < a.1 := hgt
        omega
      · have hgt : a < b := by
          by_contra! hle
          have hsub' : (2 * k i + b.1 - a.1) = 1 := by
            by_cases hlt : b < a
            · rw [Fin.coe_sub_iff_lt.mpr hlt] at hsub; exact hsub
            · have heq : a = b := le_antisymm (not_lt.mp hlt) hle
              exact absurd heq hne
          have halt : a.1 < 2 * k i := a.2
          omega
        rw [Fin.sub_val_of_le hgt.le] at hsub
        have : a.1 < b.1 := hgt
        omega

/-- Smaller color class of `intersectingEvenCycle k`: the center `none` together with odd-indexed
internal vertices `j.1 % 2 = 1` on each branch. -/
def iecEvenPart {t : ℕ} (k : Fin t → ℕ) :
    Finset (Option (Σ i : Fin t, Fin (2 * k i - 1))) :=
  Finset.univ.filter fun u ↦
    (match u with | none => true | some ⟨_, j⟩ => decide (j.1 % 2 = 1)) = true

/-- Larger color class of `intersectingEvenCycle k`: even-indexed internal vertices `j.1 % 2 = 0`
on each branch. -/
def iecOddPart {t : ℕ} (k : Fin t → ℕ) :
    Finset (Option (Σ i : Fin t, Fin (2 * k i - 1))) :=
  Finset.univ.filter fun u ↦
    (match u with | none => false | some ⟨_, j⟩ => decide (j.1 % 2 = 0)) = true

theorem iecEvenPart_def {t : ℕ} (k : Fin t → ℕ) :
    iecEvenPart k = Finset.univ.filter fun u ↦
      (match u with | none => true | some ⟨_, j⟩ => decide (j.1 % 2 = 1)) = true :=
  rfl

theorem iecOddPart_def {t : ℕ} (k : Fin t → ℕ) :
    iecOddPart k = Finset.univ.filter fun u ↦
      (match u with | none => false | some ⟨_, j⟩ => decide (j.1 % 2 = 0)) = true :=
  rfl

@[simp, grind =]
theorem mem_iecEvenPart {t : ℕ} {k : Fin t → ℕ}
    {u : Option (Σ i : Fin t, Fin (2 * k i - 1))} :
    u ∈ iecEvenPart k ↔ match u with | none => True | some ⟨_, j⟩ => j.1 % 2 = 1 := by
  cases u with
  | none => simp [iecEvenPart]
  | some p => rcases p with ⟨i, j⟩; simp [iecEvenPart]

@[simp, grind =]
theorem mem_iecOddPart {t : ℕ} {k : Fin t → ℕ}
    {u : Option (Σ i : Fin t, Fin (2 * k i - 1))} :
    u ∈ iecOddPart k ↔ match u with | none => False | some ⟨_, j⟩ => j.1 % 2 = 0 := by
  cases u with
  | none => simp [iecOddPart]
  | some p => rcases p with ⟨i, j⟩; simp [iecOddPart]

/-- `(iecEvenPart k, iecOddPart k)` is a valid bipartition covering all vertices of
`intersectingEvenCycle k`. -/
theorem isBipartiteWith_intersectingEvenCycle {t : ℕ} (k : Fin t → ℕ) :
    (intersectingEvenCycle k).IsBipartiteWith (iecEvenPart k : Set _) (iecOddPart k : Set _) ∧
      (iecEvenPart k : Set (Option (Σ i : Fin t, Fin (2 * k i - 1)))) ∪
        (iecOddPart k : Set _) = Set.univ := by
  have hdisj : Disjoint (iecEvenPart k) (iecOddPart k) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    cases u with
    | none => simp at hu2
    | some p =>
      rcases p with ⟨i, j⟩
      rw [mem_iecEvenPart] at hu1
      rw [mem_iecOddPart] at hu2
      omega
  refine ⟨⟨Finset.disjoint_coe.mpr hdisj, fun u v huv ↦ ?_⟩, ?_⟩
  · cases u with
    | none =>
      cases v with
      | none => exact False.elim huv
      | some p =>
        rcases p with ⟨i, j⟩
        rw [intersectingEvenCycle_adj_none_some] at huv
        left
        refine ⟨by simp, ?_⟩
        rw [Finset.mem_coe, mem_iecOddPart]
        rcases huv.2 with h0 | hlast <;> omega
    | some p =>
      rcases p with ⟨i₁, j₁⟩
      cases v with
      | none =>
        rw [intersectingEvenCycle_adj_some_none] at huv
        right
        refine ⟨?_, by simp⟩
        rw [Finset.mem_coe, mem_iecOddPart]
        rcases huv.2 with h0 | hlast <;> omega
      | some q =>
        rcases q with ⟨i₂, j₂⟩
        rw [intersectingEvenCycle_adj_some_some] at huv
        by_cases hj : j₁.1 % 2 = 1
        · left
          refine ⟨by simpa using hj, ?_⟩
          rw [Finset.mem_coe, mem_iecOddPart]
          omega
        · right
          refine ⟨by rw [Finset.mem_coe, mem_iecOddPart]; omega, ?_⟩
          rw [Finset.mem_coe, mem_iecEvenPart]
          omega
  · ext u
    cases u with
    | none => simp
    | some p =>
      rcases p with ⟨i, j⟩
      simp only [Set.mem_union, Finset.mem_coe, mem_iecEvenPart, mem_iecOddPart, Set.mem_univ,
        iff_true]
      omega

/-- Cardinality of `iecEvenPart k` is `kappaVal k + 1` when `2 ≤ k i` for all `i`. -/
theorem card_iecEvenPart {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) :
    #(iecEvenPart k) = kappaVal k + 1 := by
  classical
  have hsplit : iecEvenPart k = insert none
      ((Finset.univ : Finset (Σ i : Fin t, Fin (2 * k i - 1))).filter (fun p ↦ p.2.1 % 2 = 1)
        |>.image some) := by
    ext u
    cases u with
    | none => simp
    | some p => simp [Finset.mem_image]
  rw [hsplit, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective _)]
  have hfib : #(Finset.univ.filter fun p : Σ i : Fin t, Fin (2 * k i - 1) ↦ p.2.1 % 2 = 1) =
      ∑ i : Fin t, #(Finset.univ.filter fun j : Fin (2 * k i - 1) ↦ j.1 % 2 = 1) := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    simp_rw [Finset.card_filter]
  rw [hfib, kappaVal_def]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← Fintype.card_fin (k i - 1)]
  refine Finset.card_bij
    (fun j hj ↦ ⟨j.1 / 2, by
      have := (Finset.mem_filter.mp hj).2
      have := hk i
      have := j.2
      omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      have hv := congrArg Fin.val hEq
      dsimp only at hv
      exact Fin.ext (by omega))
    (fun m _ ↦ ⟨⟨2 * m.1 + 1, by have := hk i; have := m.2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩)

/-- Cardinality of `iecOddPart k` is `kappaVal k + t` when `2 ≤ k i` for all `i`. -/
theorem card_iecOddPart {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) :
    #(iecOddPart k) = kappaVal k + t := by
  have hdisj : Disjoint (iecEvenPart k) (iecOddPart k) :=
    Finset.disjoint_coe.mp (isBipartiteWith_intersectingEvenCycle k).1.disjoint
  have hunion : iecEvenPart k ∪ iecOddPart k = Finset.univ := by
    ext u
    have hu := Set.ext_iff.mp (isBipartiteWith_intersectingEvenCycle k).2 u
    simpa using hu
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, card_intersectingEvenCycle hk, card_iecEvenPart hk] at htot
  omega

/-- Every vertex in `iecOddPart k` has degree `2` in `intersectingEvenCycle k` when
`∀ i, 2 ≤ k i`. -/
theorem degree_intersectingEvenCycle_oddPart {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    {u : Option (Σ i : Fin t, Fin (2 * k i - 1))} (hu : u ∈ iecOddPart k) :
    (intersectingEvenCycle k).degree u = 2 := by
  cases u with
  | none => simp at hu
  | some p =>
    rcases p with ⟨i, j⟩
    rw [mem_iecOddPart] at hu
    have hk_i : 2 ≤ k i := hk i
    have hj_lt : j.1 < 2 * k i - 1 := j.2
    rw [← card_neighborFinset_eq_degree]
    by_cases hj0 : j.1 = 0
    · let n₁ : Option (Σ i' : Fin t, Fin (2 * k i' - 1)) := none
      let n₂ : Option (Σ i' : Fin t, Fin (2 * k i' - 1)) :=
        some ⟨i, ⟨1, by omega⟩⟩
      have hset : (intersectingEvenCycle k).neighborFinset (some ⟨i, j⟩) = {n₁, n₂} := by
        ext v
        rw [mem_neighborFinset]
        cases v with
        | none =>
          rw [intersectingEvenCycle_adj_some_none]
          simp [n₁, n₂, hk_i, hj0]
        | some q =>
          rcases q with ⟨i', j'⟩
          rw [intersectingEvenCycle_adj_some_some]
          simp only [Finset.mem_insert, Finset.mem_singleton, n₁, n₂, reduceCtorEq,
            Option.some.injEq, Sigma.mk.injEq, false_or]
          constructor
          · rintro ⟨rfl, _, h1 | h1⟩
            · exact ⟨rfl, heq_of_eq (Fin.ext (by dsimp only; omega))⟩
            · omega
          · rintro ⟨rfl, hEq⟩
            have hj'1 : j'.1 = 1 := by simpa [Fin.ext_iff] using eq_of_heq hEq
            exact ⟨rfl, hk_i, Or.inl (by omega)⟩
      rw [hset, Finset.card_pair (by simp [n₁, n₂])]
    · by_cases hjlast : j.1 + 2 = 2 * k i
      · let n₁ : Option (Σ i' : Fin t, Fin (2 * k i' - 1)) := none
        let n₂ : Option (Σ i' : Fin t, Fin (2 * k i' - 1)) :=
          some ⟨i, ⟨j.1 - 1, by omega⟩⟩
        have hset : (intersectingEvenCycle k).neighborFinset (some ⟨i, j⟩) = {n₁, n₂} := by
          ext v
          rw [mem_neighborFinset]
          cases v with
          | none =>
            rw [intersectingEvenCycle_adj_some_none]
            simp [n₁, n₂, hk_i, hjlast]
          | some q =>
            rcases q with ⟨i', j'⟩
            rw [intersectingEvenCycle_adj_some_some]
            simp only [Finset.mem_insert, Finset.mem_singleton, n₁, n₂, reduceCtorEq,
              Option.some.injEq, Sigma.mk.injEq, false_or]
            constructor
            · rintro ⟨rfl, _, h1 | h1⟩
              · omega
              · exact ⟨rfl, heq_of_eq (Fin.ext (by dsimp only; omega))⟩
            · rintro ⟨rfl, hEq⟩
              have hj' : j'.1 = j.1 - 1 := by simpa [Fin.ext_iff] using eq_of_heq hEq
              exact ⟨rfl, hk_i, Or.inr (by omega)⟩
        rw [hset, Finset.card_pair (by simp [n₁, n₂])]
      · let n₁ : Option (Σ i' : Fin t, Fin (2 * k i' - 1)) :=
          some ⟨i, ⟨j.1 - 1, by omega⟩⟩
        let n₂ : Option (Σ i' : Fin t, Fin (2 * k i' - 1)) :=
          some ⟨i, ⟨j.1 + 1, by omega⟩⟩
        have hset : (intersectingEvenCycle k).neighborFinset (some ⟨i, j⟩) = {n₁, n₂} := by
          ext v
          rw [mem_neighborFinset]
          cases v with
          | none =>
            rw [intersectingEvenCycle_adj_some_none]
            simp only [Finset.mem_insert, Finset.mem_singleton, n₁, n₂, reduceCtorEq, or_self,
              iff_false, not_and]
            intro _; exact not_or.mpr ⟨hj0, hjlast⟩
          | some q =>
            rcases q with ⟨i', j'⟩
            rw [intersectingEvenCycle_adj_some_some]
            simp only [Finset.mem_insert, Finset.mem_singleton, n₁, n₂, Option.some.injEq,
              Sigma.mk.injEq]
            constructor
            · rintro ⟨rfl, _, h1 | h1⟩
              · right; exact ⟨rfl, heq_of_eq (Fin.ext (by dsimp only; omega))⟩
              · left; exact ⟨rfl, heq_of_eq (Fin.ext (by dsimp only; omega))⟩
            · rintro (⟨rfl, hEq⟩ | ⟨rfl, hEq⟩)
              · have hj' : j'.1 = j.1 - 1 := by simpa [Fin.ext_iff] using eq_of_heq hEq
                exact ⟨rfl, hk_i, Or.inr (by omega)⟩
              · have hj' : j'.1 = j.1 + 1 := by simpa [Fin.ext_iff] using eq_of_heq hEq
                exact ⟨rfl, hk_i, Or.inl (by omega)⟩
        rw [hset, Finset.card_pair (by
          intro hEq
          have hval := congrArg
            (Option.map fun p : Σ i' : Fin t, Fin (2 * k i' - 1) ↦ p.2.1) hEq
          simp only [n₁, n₂, Option.map_some, Option.some.injEq] at hval
          omega)]

/-- Any bipartite graph whose color classes cover the vertex set and have sizes `#A, #B` embeds
into `completeBipartiteGraph (Fin #A) (Fin #B)`. -/
theorem isContained_completeBipartiteGraph_of_isBipartiteWith {W : Type*}
    {H : SimpleGraph W} {A B : Finset W}
    (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ) :
    H ⊑ completeBipartiteGraph (Fin #A) (Fin #B) := by
  classical
  let eA : A ≃ Fin #A := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eB : B ≃ Fin #B := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  have hmem : ∀ w : W, w ∈ A ∨ w ∈ B := fun w ↦ by
    have := hcov.symm ▸ Set.mem_univ w
    simpa using this
  let f : W → Fin #A ⊕ Fin #B := fun w ↦
    if hw : w ∈ A then Sum.inl (eA ⟨w, hw⟩)
    else Sum.inr (eB ⟨w, (hmem w).resolve_left hw⟩)
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · simp only [f, hu, hv, ↓reduceDIte, Sum.inl.injEq] at huv
      exact congrArg Subtype.val (eA.injective huv)
    · simp [f, hu, hv] at huv
    · simp [f, hu, hv] at huv
    · simp only [f, hu, hv, ↓reduceDIte, Sum.inr.injEq] at huv
      exact congrArg Subtype.val (eB.injective huv)
  refine ⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩
  rcases hBip.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · have hv_notA : v ∉ A := Set.disjoint_right.mp hBip.disjoint hvB
    have huA' : u ∈ A := Finset.mem_coe.mp huA
    simp [f, huA', hv_notA]
  · have hu_notA : u ∉ A := Set.disjoint_right.mp hBip.disjoint huB
    have hvA' : v ∈ A := Finset.mem_coe.mp hvA
    simp [f, hu_notA, hvA']

/-- For `∀ i, 2 ≤ k i`, `intersectingEvenCycle k` embeds into
`completeBipartiteGraph (Fin (kappaVal k + 1)) (Fin (kappaVal k + t))`. -/
theorem intersectingEvenCycle_isContained_completeBipartiteGraph {t : ℕ} {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) :
    intersectingEvenCycle k ⊑
      completeBipartiteGraph (Fin (kappaVal k + 1)) (Fin (kappaVal k + t)) := by
  have hbip := isBipartiteWith_intersectingEvenCycle k
  have h1 := isContained_completeBipartiteGraph_of_isBipartiteWith hbip.1 hbip.2
  rw [card_iecEvenPart hk, card_iecOddPart hk] at h1
  exact h1

/-- Any graph `H` contained in `intersectingEvenCycle k` (`∀ i, 2 ≤ k i`) embeds into
`completeBipartiteGraph (Fin (kappaVal k + 1)) (Fin (kappaVal k + t))`. -/
theorem isContained_completeBipartiteGraph_of_isContained_intersectingEvenCycle
    {W : Type*} {H : SimpleGraph W} {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    (hH : H ⊑ intersectingEvenCycle k) :
    H ⊑ completeBipartiteGraph (Fin (kappaVal k + 1)) (Fin (kappaVal k + t)) :=
  hH.trans (intersectingEvenCycle_isContained_completeBipartiteGraph hk)

/-- If every constituent even cycle has length at least `6` (`∀ i, 3 ≤ k i`), then
`intersectingEvenCycle k` is `C_4`-free. -/
theorem free_cycleGraph_four_intersectingEvenCycle {t : ℕ} {k : Fin t → ℕ}
    (hk : ∀ i, 3 ≤ k i) :
    (cycleGraph 4).Free (intersectingEvenCycle k) := by
  rintro ⟨f⟩
  have h01 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
  have h12 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2)
  have h23 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)
  have h30 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have hnone_left : ∀ {b c d : Option (Σ i : Fin t, Fin (2 * k i - 1))},
      (intersectingEvenCycle k).Adj none c → (intersectingEvenCycle k).Adj b c →
      (intersectingEvenCycle k).Adj none d → (intersectingEvenCycle k).Adj b d →
      none ≠ b → c ≠ d → False := by
    intro b c d hac hbc had hbd hab hcd
    rcases b with _ | ⟨ib, jb⟩; · exact hab rfl
    rcases c with _ | ⟨ic, jc⟩; · exact (intersectingEvenCycle k).loopless.irrefl none hac
    rcases d with _ | ⟨id', jd⟩; · exact (intersectingEvenCycle k).loopless.irrefl none had
    rw [intersectingEvenCycle_adj_none_some] at hac had
    rw [intersectingEvenCycle_adj_some_some] at hbc hbd
    rcases hbc with ⟨hibc, _, hbc1⟩
    rcases hbd with ⟨hibd, _, hbd1⟩
    have hkc : 3 ≤ k ic := hk ic
    have hkd : 3 ≤ k id' := hk id'
    have hkeq : k ic = k id' := congrArg k (hibc.symm.trans hibd)
    have hjc : jc.1 < 2 * k ic - 1 := jc.2
    have hjd : jd.1 < 2 * k id' - 1 := jd.2
    have hjc_eq : jc.1 = jd.1 := by omega
    exact hcd (some_iec_eq (hibc.symm.trans hibd) hjc_eq)
  have hkey : ∀ (a b c d : Option (Σ i : Fin t, Fin (2 * k i - 1))),
      (intersectingEvenCycle k).Adj a c → (intersectingEvenCycle k).Adj b c →
      (intersectingEvenCycle k).Adj a d → (intersectingEvenCycle k).Adj b d →
      a ≠ b → c ≠ d → False := by
    intro a b c d hac hbc had hbd hab hcd
    rcases a with _ | ⟨ia, ja⟩
    · exact hnone_left hac hbc had hbd hab hcd
    · rcases b with _ | ⟨ib, jb⟩
      · exact hnone_left hbc hac hbd had hab.symm hcd
      · rcases c with _ | ⟨ic, jc⟩
        · exact hnone_left hac.symm had.symm hbc.symm hbd.symm hcd hab
        · rcases d with _ | ⟨id', jd⟩
          · exact hnone_left had.symm hac.symm hbd.symm hbc.symm hcd.symm hab
          · rw [intersectingEvenCycle_adj_some_some] at hac hbc had hbd
            rcases hac with ⟨hiac, _, hac1⟩
            rcases hbc with ⟨hibc, _, hbc1⟩
            rcases had with ⟨hiad, _, had1⟩
            rcases hbd with ⟨hibd, _, hbd1⟩
            have hja_or : ja.1 = jb.1 ∨ jc.1 = jd.1 := by omega
            rcases hja_or with hja | hjc
            · exact hab (some_iec_eq (hiac.trans hibc.symm) hja)
            · exact hcd (some_iec_eq (hiac.symm.trans hiad) hjc)
  exact hkey (f 0) (f 2) (f 1) (f 3) h01 h12.symm h30.symm h23 h02 h13

/-! ### 3. Intersecting Even Cycles and Paths ($\mathcal{CP}$) -/

/-- Adjacency relation for the intersecting even cycles and paths graph
$\mathcal{CP}_{2k_1,\dots,2k_{t_1}; 2p_1,\dots,2p_{t_2}}$ on
`Option (Σ i : Fin t₁ ⊕ Fin t₂, Fin (2 * Sum.elim k p i - 1))`. -/
def intersectingEvenCyclePathAdj {t₁ t₂ : ℕ} (k : Fin t₁ → ℕ) (p : Fin t₂ → ℕ) :
    Option (Σ i : Fin t₁ ⊕ Fin t₂, Fin (2 * Sum.elim k p i - 1)) →
    Option (Σ i : Fin t₁ ⊕ Fin t₂, Fin (2 * Sum.elim k p i - 1)) → Prop
  | none, none => False
  | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ =>
      i₁ = i₂ ∧ 2 ≤ Sum.elim k p i₁ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)
  | none, some ⟨.inl i, j⟩ => 2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i)
  | some ⟨.inl i, j⟩, none => 2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i)
  | none, some ⟨.inr i, j⟩ => 2 ≤ p i ∧ j.1 = 0
  | some ⟨.inr i, j⟩, none => 2 ≤ p i ∧ j.1 = 0

/-- The intersecting even cycles and paths graph $\mathcal{CP}_{2k_1,\dots; 2p_1,\dots}$,
obtained from `intersectingEvenCycle` by deleting one edge incident to the center `none` on each
path branch `Fin t₂`. -/
def intersectingEvenCyclePath {t₁ t₂ : ℕ} (k : Fin t₁ → ℕ) (p : Fin t₂ → ℕ) :
    SimpleGraph (Option (Σ i : Fin t₁ ⊕ Fin t₂, Fin (2 * Sum.elim k p i - 1))) where
  Adj := intersectingEvenCyclePathAdj k p
  symm.symm u v h := by
    cases u with
    | none =>
      cases v with
      | none => exact h
      | some q => rcases q with ⟨i | i, j⟩ <;> exact h
    | some q₁ =>
      cases v with
      | none => rcases q₁ with ⟨i | i, j⟩ <;> exact h
      | some q₂ =>
        rcases q₁ with ⟨i₁, j₁⟩
        rcases q₂ with ⟨i₂, j₂⟩
        simp only [intersectingEvenCyclePathAdj] at h ⊢
        exact ⟨h.1.symm, h.1 ▸ h.2.1, h.2.2.symm⟩
  loopless.irrefl u h := by
    cases u with
    | none => exact h
    | some q =>
      rcases q with ⟨i, j⟩
      simp only [intersectingEvenCyclePathAdj] at h
      rcases h with ⟨_, _, h1 | h1⟩ <;> omega

theorem intersectingEvenCyclePath_def {t₁ t₂ : ℕ} (k : Fin t₁ → ℕ) (p : Fin t₂ → ℕ) :
    (intersectingEvenCyclePath k p).Adj = intersectingEvenCyclePathAdj k p :=
  rfl

/-- Decidability of adjacency in `intersectingEvenCyclePath`. -/
instance instDecidableRelIntersectingEvenCyclePathAdj {t₁ t₂ : ℕ} (k : Fin t₁ → ℕ)
    (p : Fin t₂ → ℕ) : DecidableRel (intersectingEvenCyclePath k p).Adj
  | none, none => inferInstanceAs (Decidable False)
  | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ =>
      inferInstanceAs (Decidable
        (i₁ = i₂ ∧ 2 ≤ Sum.elim k p i₁ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)))
  | none, some ⟨.inl i, j⟩ =>
      inferInstanceAs (Decidable (2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i)))
  | some ⟨.inl i, j⟩, none =>
      inferInstanceAs (Decidable (2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i)))
  | none, some ⟨.inr i, j⟩ => inferInstanceAs (Decidable (2 ≤ p i ∧ j.1 = 0))
  | some ⟨.inr i, j⟩, none => inferInstanceAs (Decidable (2 ≤ p i ∧ j.1 = 0))

theorem not_intersectingEvenCyclePath_adj_none_none {t₁ t₂ : ℕ} {k : Fin t₁ → ℕ}
    {p : Fin t₂ → ℕ} : ¬ (intersectingEvenCyclePath k p).Adj none none := id

@[simp, grind =]
theorem intersectingEvenCyclePath_adj_some_some {t₁ t₂ : ℕ} {k : Fin t₁ → ℕ}
    {p : Fin t₂ → ℕ} {i₁ i₂ : Fin t₁ ⊕ Fin t₂} {j₁ : Fin (2 * Sum.elim k p i₁ - 1)}
    {j₂ : Fin (2 * Sum.elim k p i₂ - 1)} :
    (intersectingEvenCyclePath k p).Adj (some ⟨i₁, j₁⟩) (some ⟨i₂, j₂⟩) ↔
      i₁ = i₂ ∧ 2 ≤ Sum.elim k p i₁ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) :=
  Iff.rfl

@[simp, grind =]
theorem intersectingEvenCyclePath_adj_none_some_inl {t₁ t₂ : ℕ} {k : Fin t₁ → ℕ}
    {p : Fin t₂ → ℕ} {i : Fin t₁} {j : Fin (2 * k i - 1)} :
    (intersectingEvenCyclePath k p).Adj none (some ⟨.inl i, j⟩) ↔
      2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i) :=
  Iff.rfl

@[simp, grind =]
theorem intersectingEvenCyclePath_adj_some_inl_none {t₁ t₂ : ℕ} {k : Fin t₁ → ℕ}
    {p : Fin t₂ → ℕ} {i : Fin t₁} {j : Fin (2 * k i - 1)} :
    (intersectingEvenCyclePath k p).Adj (some ⟨.inl i, j⟩) none ↔
      2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i) :=
  Iff.rfl

@[simp, grind =]
theorem intersectingEvenCyclePath_adj_none_some_inr {t₁ t₂ : ℕ} {k : Fin t₁ → ℕ}
    {p : Fin t₂ → ℕ} {i : Fin t₂} {j : Fin (2 * p i - 1)} :
    (intersectingEvenCyclePath k p).Adj none (some ⟨.inr i, j⟩) ↔ 2 ≤ p i ∧ j.1 = 0 :=
  Iff.rfl

@[simp, grind =]
theorem intersectingEvenCyclePath_adj_some_inr_none {t₁ t₂ : ℕ} {k : Fin t₁ → ℕ}
    {p : Fin t₂ → ℕ} {i : Fin t₂} {j : Fin (2 * p i - 1)} :
    (intersectingEvenCyclePath k p).Adj (some ⟨.inr i, j⟩) none ↔ 2 ≤ p i ∧ j.1 = 0 :=
  Iff.rfl

/-- `intersectingEvenCyclePath k p` embeds into
`intersectingEvenCycle (Sum.elim k p ∘ finSumFinEquiv.symm)`. -/
theorem intersectingEvenCyclePath_isContained_intersectingEvenCycle {t₁ t₂ : ℕ}
    (k : Fin t₁ → ℕ) (p : Fin t₂ → ℕ) :
    intersectingEvenCyclePath k p ⊑
      intersectingEvenCycle (Sum.elim k p ∘ finSumFinEquiv.symm) := by
  let f : Option (Σ i : Fin t₁ ⊕ Fin t₂, Fin (2 * Sum.elim k p i - 1)) →
      Option (Σ i : Fin (t₁ + t₂),
        Fin (2 * (Sum.elim k p ∘ finSumFinEquiv.symm) i - 1)) :=
    Option.map fun ⟨i, j⟩ ↦ ⟨finSumFinEquiv i, ⟨j.1, by simp [j.2]⟩⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | none => cases b <;> simp [f] at hab ⊢
    | some p₁ =>
      cases b with
      | none => simp [f] at hab
      | some p₂ =>
        rcases p₁ with ⟨i₁, j₁⟩
        rcases p₂ with ⟨i₂, j₂⟩
        simp only [f, Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hab
        have hi : i₁ = i₂ := finSumFinEquiv.injective hab.1
        subst hi
        have hj : j₁.1 = j₂.1 := by simpa using hab.2
        exact congrArg some (congrArg (Sigma.mk i₁) (Fin.ext hj))
  refine ⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩
  cases u with
  | none =>
    cases v with
    | none => exact False.elim huv
    | some q =>
      rcases q with ⟨i | i, j⟩
      · have huv' : 2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i) := huv
        simpa [f] using huv'
      · have huv' : 2 ≤ p i ∧ j.1 = 0 := huv
        simpa [f] using ⟨huv'.1, Or.inl huv'.2⟩
  | some q₁ =>
    cases v with
    | none =>
      rcases q₁ with ⟨i | i, j⟩
      · have huv' : 2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i) := huv
        simpa [f] using huv'
      · have huv' : 2 ≤ p i ∧ j.1 = 0 := huv
        simpa [f] using ⟨huv'.1, Or.inl huv'.2⟩
    | some q₂ =>
      rcases q₁ with ⟨i₁, j₁⟩
      rcases q₂ with ⟨i₂, j₂⟩
      rw [intersectingEvenCyclePath_adj_some_some] at huv
      rcases huv with ⟨rfl, h2, h1⟩
      simpa [f] using ⟨h2, h1⟩

/-- `intersectingEvenCyclePath k Fin.elim0` (zero path branches) embeds into
`intersectingEvenCycle k`. -/
theorem intersectingEvenCyclePath_zero_isContained_intersectingEvenCycle {t : ℕ}
    (k : Fin t → ℕ) :
    intersectingEvenCyclePath k Fin.elim0 ⊑ intersectingEvenCycle k := by
  let f : Option (Σ i : Fin t ⊕ Fin 0, Fin (2 * Sum.elim k Fin.elim0 i - 1)) →
      Option (Σ i : Fin t, Fin (2 * k i - 1)) :=
    Option.map fun ⟨i, j⟩ ↦ match i with | .inl i' => ⟨i', j⟩ | .inr z => z.elim0
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | none => cases b <;> simp [f] at hab ⊢
    | some p₁ =>
      cases b with
      | none => simp [f] at hab
      | some p₂ =>
        rcases p₁ with ⟨i₁ | z₁, j₁⟩
        · rcases p₂ with ⟨i₂ | z₂, j₂⟩
          · have h1 := Sigma.mk.inj (Option.some.inj hab)
            rcases h1 with ⟨rfl, hj⟩
            exact congrArg some (congrArg (Sigma.mk _) (eq_of_heq hj))
          · exact z₂.elim0
        · exact z₁.elim0
  refine ⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩
  cases u with
  | none =>
    cases v with
    | none => exact False.elim huv
    | some q =>
      rcases q with ⟨i | z, j⟩
      · exact intersectingEvenCycle_adj_none_some.mpr huv
      · exact z.elim0
  | some q₁ =>
    cases v with
    | none =>
      rcases q₁ with ⟨i | z, j⟩
      · exact intersectingEvenCycle_adj_some_none.mpr huv
      · exact z.elim0
    | some q₂ =>
      rcases q₁ with ⟨i₁ | z₁, j₁⟩
      · rcases q₂ with ⟨i₂ | z₂, j₂⟩
        · rcases huv with ⟨hEq, hk, hj⟩
          have hi : i₁ = i₂ := Sum.inl.inj hEq
          subst hi
          exact intersectingEvenCycle_adj_some_some.mpr ⟨rfl, hk, hj⟩
        · exact z₂.elim0
      · exact z₁.elim0

/-- Every branch vertex `some ⟨i, j⟩` of `intersectingEvenCycle k` has degree `2` when
`∀ i, 2 ≤ k i`. -/
theorem degree_intersectingEvenCycle_some {t : ℕ} {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (i : Fin t) (j : Fin (2 * k i - 1)) :
    (intersectingEvenCycle k).degree (some ⟨i, j⟩) = 2 := by
  by_cases hpar : j.1 % 2 = 0
  · exact degree_intersectingEvenCycle_oddPart hk (by simp [hpar])
  · let H := intersectingEvenCycle k
    rw [← H.card_neighborFinset_eq_degree]
    have hk_i : 2 ≤ k i := hk i
    have hj_lt : j.1 < 2 * k i - 1 := j.2
    let n₁ : Option (Σ i' : Fin t, Fin (2 * k i' - 1)) := some ⟨i, ⟨j.1 - 1, by omega⟩⟩
    let n₂ : Option (Σ i' : Fin t, Fin (2 * k i' - 1)) :=
      some ⟨i, ⟨j.1 + 1, by omega⟩⟩
    have hset : H.neighborFinset (some ⟨i, j⟩) = {n₁, n₂} := by
      ext w; rw [H.mem_neighborFinset]
      cases w with
      | none =>
        simp only [H, intersectingEvenCycle_adj_some_none, Finset.mem_insert,
          Finset.mem_singleton, reduceCtorEq, or_self, iff_false, not_and]
        intro _; omega
      | some q =>
        rcases q with ⟨i', j'⟩
        simp only [H, intersectingEvenCycle_adj_some_some, n₁, n₂, Finset.mem_insert,
          Finset.mem_singleton, Option.some.injEq, Sigma.mk.injEq]
        constructor
        · rintro ⟨rfl, _, hj1 | hj1⟩
          · right; exact ⟨rfl, heq_of_eq (Fin.ext (by dsimp only; omega))⟩
          · left; exact ⟨rfl, heq_of_eq (Fin.ext (by dsimp only; omega))⟩
        · rintro (⟨rfl, hEq⟩ | ⟨rfl, hEq⟩)
          · have hj' : j'.1 = j.1 - 1 := by
              have hv := congrArg Fin.val (eq_of_heq hEq); dsimp only at hv; omega
            exact ⟨rfl, hk_i, Or.inr (by omega)⟩
          · have hj' : j'.1 = j.1 + 1 := by
              have hv := congrArg Fin.val (eq_of_heq hEq); dsimp only at hv; omega
            exact ⟨rfl, hk_i, Or.inl (by omega)⟩
    rw [hset, Finset.card_pair (fun hEq ↦ by
      have hv := congrArg (Option.map fun p : Σ i' : Fin t, Fin (2 * k i' - 1) ↦ p.2.1) hEq
      simp only [n₁, n₂, Option.map_some, Option.some.injEq] at hv; omega)]

/-- The center vertex `none` of `intersectingEvenCycle k` has degree `2 * t` when `∀ i, 2 ≤ k i`.
-/
theorem degree_intersectingEvenCycle_none {t : ℕ} {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) :
    (intersectingEvenCycle k).degree none = 2 * t := by
  let H := intersectingEvenCycle k
  rw [← H.card_neighborFinset_eq_degree]
  have hset : H.neighborFinset none =
      ((Finset.univ : Finset (Fin t × Bool))).image fun ⟨i, b⟩ ↦
        some ⟨i, ⟨if b then 0 else 2 * k i - 2, by have := hk i; cases b <;> simp <;> omega⟩⟩ := by
    ext w; rw [H.mem_neighborFinset]
    cases w with
    | none => simp [H]
    | some p =>
      rcases p with ⟨i, j⟩
      simp only [H, intersectingEvenCycle_adj_none_some, Finset.mem_image, Finset.mem_univ,
        true_and, Prod.exists, Bool.exists_bool, Option.some.injEq, Sigma.mk.injEq]
      constructor
      · rintro ⟨_, h0 | hlast⟩
        · exact ⟨i, Or.inr ⟨rfl, heq_of_eq (Fin.ext (by simp [h0]))⟩⟩
        · exact ⟨i, Or.inl ⟨rfl, heq_of_eq (Fin.ext (by simp; omega))⟩⟩
      · rintro ⟨i', ⟨rfl, hEq⟩ | ⟨rfl, hEq⟩⟩
        · have hj' : j.1 = 2 * k i' - 2 := by
            have hv := congrArg Fin.val (eq_of_heq hEq); simpa using hv.symm
          exact ⟨hk i', Or.inr (by have := hk i'; omega)⟩
        · have hj' : j.1 = 0 := by
            have hv := congrArg Fin.val (eq_of_heq hEq); simpa using hv.symm
          exact ⟨hk i', Or.inl hj'⟩
  rw [hset, Finset.card_image_of_injective _ (fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hEq ↦ by
    simp only [Option.some.injEq, Sigma.mk.injEq] at hEq
    rcases hEq with ⟨rfl, hEq⟩
    have hval := congrArg Fin.val (eq_of_heq hEq)
    dsimp only at hval
    have hki := hk i₁
    cases b₁ <;> cases b₂ <;> simp at hval ⊢ <;> omega),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Total edge count `2 * κ + 2 * t` of `intersectingEvenCycle k` when `∀ i, 2 ≤ k i`. -/
theorem card_edgeFinset_intersectingEvenCycle {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) :
    #(intersectingEvenCycle k).edgeFinset = 2 * kappaVal k + 2 * t := by
  have hdeg_some := degree_intersectingEvenCycle_some hk
  have hdeg_none := degree_intersectingEvenCycle_none hk
  have hs := (intersectingEvenCycle k).sum_degrees_eq_twice_card_edges
  have hsum_deg : ∑ u : Option (Σ i : Fin t, Fin (2 * k i - 1)),
      (intersectingEvenCycle k).degree u = 2 * (2 * kappaVal k + 2 * t) := by
    rw [Fintype.sum_option, hdeg_none]
    have hsum_some : ∑ p : Σ i : Fin t, Fin (2 * k i - 1),
        (intersectingEvenCycle k).degree (some p) = 2 * (2 * kappaVal k + t) := by
      rw [Finset.sum_congr rfl fun p _ ↦ hdeg_some p.1 p.2, Finset.sum_const, Finset.card_univ,
        Fintype.card_sigma, smul_eq_mul, mul_comm]
      congr 1
      have hcard_i : ∀ i : Fin t, Fintype.card (Fin (2 * k i - 1)) = 2 * (k i - 1) + 1 :=
        fun i ↦ by rw [Fintype.card_fin]; have := hk i; omega
      rw [Finset.sum_congr rfl fun i _ ↦ hcard_i i, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← kappaVal_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  rw [hsum_deg] at hs
  omega

/-- Every non-center vertex `some q` of `intersectingEvenCyclePath k p` has degree at most `2`
when `∀ i, 2 ≤ k i` and `∀ j, 2 ≤ p j`. -/
theorem degree_intersectingEvenCyclePath_some_le {t₁ t₂ : ℕ} {k : Fin t₁ → ℕ} {p : Fin t₂ → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hp : ∀ j, 2 ≤ p j)
    (q : Σ i : Fin t₁ ⊕ Fin t₂, Fin (2 * Sum.elim k p i - 1)) :
    (intersectingEvenCyclePath k p).degree (some q) ≤ 2 := by
  let k' : Fin (t₁ + t₂) → ℕ := Sum.elim k p ∘ finSumFinEquiv.symm
  have hk' : ∀ m, 2 ≤ k' m := fun m ↦ by
    dsimp only [k', Function.comp_apply]
    rcases finSumFinEquiv.symm m with i | j
    · exact hk i
    · exact hp j
  let f : Option (Σ i : Fin t₁ ⊕ Fin t₂, Fin (2 * Sum.elim k p i - 1)) →
      Option (Σ m : Fin (t₁ + t₂), Fin (2 * k' m - 1)) :=
    Option.map fun ⟨i, j⟩ ↦ ⟨finSumFinEquiv i, ⟨j.1, by simp [k', j.2]⟩⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | none => cases b <;> simp [f] at hab ⊢
    | some p₁ =>
      cases b with
      | none => simp [f] at hab
      | some p₂ =>
        rcases p₁ with ⟨i₁, j₁⟩
        rcases p₂ with ⟨i₂, j₂⟩
        have h1 := Sigma.mk.inj (Option.some.inj hab)
        have hi : i₁ = i₂ := finSumFinEquiv.injective h1.1
        subst hi
        exact congrArg some (congrArg (Sigma.mk i₁) (Fin.ext (by simpa using eq_of_heq h1.2)))
  have hf_adj : ∀ {u v}, (intersectingEvenCyclePath k p).Adj u v →
      (intersectingEvenCycle k').Adj (f u) (f v) := by
    intro u v huv
    cases u with
    | none =>
      cases v with
      | none => exact False.elim huv
      | some r =>
        rcases r with ⟨i | i, j⟩
        · have h' : 2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i) := huv
          simpa [f, k'] using h'
        · have h' : 2 ≤ p i ∧ j.1 = 0 := huv
          simpa [f, k'] using ⟨h'.1, Or.inl h'.2⟩
    | some r₁ =>
      cases v with
      | none =>
        rcases r₁ with ⟨i | i, j⟩
        · have h' : 2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i) := huv
          simpa [f, k'] using h'
        · have h' : 2 ≤ p i ∧ j.1 = 0 := huv
          simpa [f, k'] using ⟨h'.1, Or.inl h'.2⟩
      | some r₂ =>
        rcases r₁ with ⟨i₁, j₁⟩
        rcases r₂ with ⟨i₂, j₂⟩
        rcases huv with ⟨rfl, h2, h1⟩
        simpa [f, k'] using ⟨h2, h1⟩
  calc (intersectingEvenCyclePath k p).degree (some q)
      = #((intersectingEvenCyclePath k p).neighborFinset (some q)) :=
        ((intersectingEvenCyclePath k p).card_neighborFinset_eq_degree _).symm
    _ ≤ #((intersectingEvenCycle k').neighborFinset (f (some q))) :=
        Finset.card_le_card_of_injOn f
          (fun x hx ↦ ((intersectingEvenCycle k').mem_neighborFinset _ _).mpr
            (hf_adj (((intersectingEvenCyclePath k p).mem_neighborFinset _ _).mp hx)))
          (fun _ _ _ _ h ↦ hf_inj h)
    _ = (intersectingEvenCycle k').degree
          (some ⟨finSumFinEquiv q.1, ⟨q.2.1, by simp [k', q.2.2]⟩⟩) :=
        (intersectingEvenCycle k').card_neighborFinset_eq_degree _
    _ = 2 := degree_intersectingEvenCycle_some hk' _ _

/-- Center vertex `none` of `intersectingEvenCyclePath k p` has degree `2 * t₁ + t₂` when
`∀ i, 2 ≤ k i` and `∀ j, 2 ≤ p j`. -/
theorem degree_intersectingEvenCyclePath_none {t₁ t₂ : ℕ} {k : Fin t₁ → ℕ} {p : Fin t₂ → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hp : ∀ j, 2 ≤ p j) :
    (intersectingEvenCyclePath k p).degree none = 2 * t₁ + t₂ := by
  classical
  let H := intersectingEvenCyclePath k p
  rw [← H.card_neighborFinset_eq_degree]
  let A₁ : Finset (Option (Σ q : Fin t₁ ⊕ Fin t₂, Fin (2 * Sum.elim k p q - 1))) :=
    (Finset.univ : Finset (Fin t₁ × Bool)).image fun ⟨i, b⟩ ↦
      some ⟨.inl i, ⟨if b then 0 else 2 * k i - 2, by have := hk i; cases b <;> simp <;> omega⟩⟩
  let A₂ : Finset (Option (Σ q : Fin t₁ ⊕ Fin t₂, Fin (2 * Sum.elim k p q - 1))) :=
    (Finset.univ : Finset (Fin t₂)).image fun j ↦
      some ⟨.inr j, ⟨0, by have := hp j; simp; omega⟩⟩
  have hset : H.neighborFinset none = A₁ ∪ A₂ := by
    ext w
    rw [H.mem_neighborFinset]
    cases w with
    | none => simp [H, A₁, A₂]
    | some q =>
      rcases q with ⟨i | j, m⟩
      · simp only [H, Finset.mem_union, A₁, A₂, Finset.mem_image, Finset.mem_univ, true_and,
          Prod.exists, Bool.exists_bool, Option.some.injEq, Sigma.mk.injEq, Sum.inl.injEq,
          reduceCtorEq, false_and, exists_false, or_false]
        constructor
        · rintro ⟨_, h0 | hlast⟩
          · exact ⟨i, Or.inr ⟨rfl, heq_of_eq (Fin.ext (by simp [h0]))⟩⟩
          · exact ⟨i, Or.inl ⟨rfl, heq_of_eq (Fin.ext (by simp; omega))⟩⟩
        · rintro ⟨i', ⟨rfl, hEq⟩ | ⟨rfl, hEq⟩⟩
          · have hm : m.1 = 2 * k i' - 2 := by
              have hv := congrArg Fin.val (eq_of_heq hEq); simpa using hv.symm
            exact ⟨hk i', Or.inr (by have := hk i'; omega)⟩
          · have hm : m.1 = 0 := by
              have hv := congrArg Fin.val (eq_of_heq hEq); simpa using hv.symm
            exact ⟨hk i', Or.inl hm⟩
      · simp only [H, Finset.mem_union, A₁, A₂, Finset.mem_image, Finset.mem_univ, true_and,
          Option.some.injEq, Sigma.mk.injEq, reduceCtorEq, false_and, exists_false,
          Sum.inr.injEq, false_or]
        constructor
        · rintro ⟨_, h0⟩
          exact ⟨j, rfl, heq_of_eq (Fin.ext (by simp [h0]))⟩
        · rintro ⟨j', rfl, hEq⟩
          have hm : m.1 = 0 := by
            have hv := congrArg Fin.val (eq_of_heq hEq); simpa using hv.symm
          exact ⟨hp j', hm⟩
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hw2
    exact nomatch (Sigma.mk.inj (Option.some.inj hEq)).1
  have hc₁ : #A₁ = 2 * t₁ := by
    rw [Finset.card_image_of_injective _ (fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hEq ↦ by
      simp only [Option.some.injEq, Sigma.mk.injEq, Sum.inl.injEq] at hEq
      rcases hEq with ⟨rfl, hEq⟩
      have hv := congrArg Fin.val (eq_of_heq hEq)
      dsimp only at hv
      have := hk i₁
      cases b₁ <;> cases b₂ <;> simp at hv ⊢ <;> omega),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hc₂ : #A₂ = t₂ := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ hEq ↦ by
      simp only [Option.some.injEq, Sigma.mk.injEq, Sum.inr.injEq] at hEq
      exact hEq.1), Finset.card_univ, Fintype.card_fin]
  rw [hset, Finset.card_union_of_disjoint hdisj, hc₁, hc₂]

/-! ### 4. Non-Central Edge Deletions and Connected Bipartition Uniqueness -/

/-- Adjacency relation for the graph obtained from `intersectingEvenCycle k` by deleting at most
one internal (non-center) edge `{r, r + 1}` on each constituent cycle `i`, specified by
`del i : Option (Fin (2 * k i - 2))`. -/
def iecDeleteNoncenterEdgesAdj {t : ℕ} (k : Fin t → ℕ)
    (del : ∀ i : Fin t, Option (Fin (2 * k i - 2))) :
    Option (Σ i : Fin t, Fin (2 * k i - 1)) →
    Option (Σ i : Fin t, Fin (2 * k i - 1)) → Prop
  | none, none => False
  | none, some ⟨i, j⟩ => 2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i)
  | some ⟨i, j⟩, none => 2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i)
  | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ =>
      i₁ = i₂ ∧ 2 ≤ k i₁ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) ∧
        (del i₁).map Fin.val ≠ some (min j₁.1 j₂.1)

/-- Graph obtained from `intersectingEvenCycle k` by deleting at most one edge not incident to the
center `none` from each constituent cycle `i`. -/
def iecDeleteNoncenterEdges {t : ℕ} (k : Fin t → ℕ)
    (del : ∀ i : Fin t, Option (Fin (2 * k i - 2))) :
    SimpleGraph (Option (Σ i : Fin t, Fin (2 * k i - 1))) where
  Adj := iecDeleteNoncenterEdgesAdj k del
  symm.symm u v h := by
    cases u with
    | none => cases v <;> exact h
    | some p =>
      cases v with
      | none => exact h
      | some q =>
        rcases p with ⟨i₁, j₁⟩
        rcases q with ⟨i₂, j₂⟩
        rcases h with ⟨rfl, hk, hj, hdel⟩
        exact ⟨rfl, hk, hj.symm, by rwa [Nat.min_comm]⟩
  loopless.irrefl u h := by
    cases u with
    | none => exact h
    | some p => rcases h with ⟨_, _, h1 | h1, _⟩ <;> omega

theorem iecDeleteNoncenterEdges_def {t : ℕ} (k : Fin t → ℕ)
    (del : ∀ i : Fin t, Option (Fin (2 * k i - 2))) :
    (iecDeleteNoncenterEdges k del).Adj = iecDeleteNoncenterEdgesAdj k del :=
  rfl

/-- Decidability of adjacency in `iecDeleteNoncenterEdges`. -/
instance instDecidableRelIecDeleteNoncenterEdgesAdj {t : ℕ} (k : Fin t → ℕ)
    (del : ∀ i : Fin t, Option (Fin (2 * k i - 2))) :
    DecidableRel (iecDeleteNoncenterEdges k del).Adj
  | none, none => inferInstanceAs (Decidable False)
  | none, some ⟨i, j⟩ => inferInstanceAs (Decidable (2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i)))
  | some ⟨i, j⟩, none => inferInstanceAs (Decidable (2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i)))
  | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ =>
      inferInstanceAs (Decidable
        (i₁ = i₂ ∧ 2 ≤ k i₁ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) ∧
          (del i₁).map Fin.val ≠ some (min j₁.1 j₂.1)))

theorem not_iecDeleteNoncenterEdges_adj_none_none {t : ℕ} {k : Fin t → ℕ}
    {del : ∀ i : Fin t, Option (Fin (2 * k i - 2))} :
    ¬ (iecDeleteNoncenterEdges k del).Adj none none :=
  id

@[simp, grind =]
theorem iecDeleteNoncenterEdges_adj_none_some {t : ℕ} {k : Fin t → ℕ}
    {del : ∀ i : Fin t, Option (Fin (2 * k i - 2))} {i : Fin t} {j : Fin (2 * k i - 1)} :
    (iecDeleteNoncenterEdges k del).Adj none (some ⟨i, j⟩) ↔
      2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i) :=
  Iff.rfl

@[simp, grind =]
theorem iecDeleteNoncenterEdges_adj_some_none {t : ℕ} {k : Fin t → ℕ}
    {del : ∀ i : Fin t, Option (Fin (2 * k i - 2))} {i : Fin t} {j : Fin (2 * k i - 1)} :
    (iecDeleteNoncenterEdges k del).Adj (some ⟨i, j⟩) none ↔
      2 ≤ k i ∧ (j.1 = 0 ∨ j.1 + 2 = 2 * k i) :=
  Iff.rfl

@[simp, grind =]
theorem iecDeleteNoncenterEdges_adj_some_some {t : ℕ} {k : Fin t → ℕ}
    {del : ∀ i : Fin t, Option (Fin (2 * k i - 2))} {i₁ i₂ : Fin t}
    {j₁ : Fin (2 * k i₁ - 1)} {j₂ : Fin (2 * k i₂ - 1)} :
    (iecDeleteNoncenterEdges k del).Adj (some ⟨i₁, j₁⟩) (some ⟨i₂, j₂⟩) ↔
      i₁ = i₂ ∧ 2 ≤ k i₁ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) ∧
        (del i₁).map Fin.val ≠ some (min j₁.1 j₂.1) :=
  Iff.rfl

/-- `iecDeleteNoncenterEdges k del` is a spanning subgraph of `intersectingEvenCycle k`. -/
theorem iecDeleteNoncenterEdges_le_intersectingEvenCycle {t : ℕ} (k : Fin t → ℕ)
    (del : ∀ i : Fin t, Option (Fin (2 * k i - 2))) :
    iecDeleteNoncenterEdges k del ≤ intersectingEvenCycle k := by
  intro u v huv
  cases u with
  | none =>
    cases v with
    | none => exact False.elim huv
    | some q => exact intersectingEvenCycle_adj_none_some.mpr huv
  | some p =>
    cases v with
    | none => exact intersectingEvenCycle_adj_some_none.mpr huv
    | some q =>
      rcases p with ⟨i₁, j₁⟩
      rcases q with ⟨i₂, j₂⟩
      rcases huv with ⟨hi, hk, hj, _⟩
      exact intersectingEvenCycle_adj_some_some.mpr ⟨hi, hk, hj⟩

/-- `iecDeleteNoncenterEdges k del` embeds into `intersectingEvenCycle k`. -/
theorem iecDeleteNoncenterEdges_isContained_intersectingEvenCycle {t : ℕ} (k : Fin t → ℕ)
    (del : ∀ i : Fin t, Option (Fin (2 * k i - 2))) :
    iecDeleteNoncenterEdges k del ⊑ intersectingEvenCycle k :=
  ⟨Hom.ofLE (iecDeleteNoncenterEdges_le_intersectingEvenCycle k del), Function.injective_id⟩

/-- Deleting at most one non-central edge per constituent cycle leaves `iecDeleteNoncenterEdges`
connected whenever `∀ i, 2 ≤ k i`. -/
theorem connected_iecDeleteNoncenterEdges {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    (del : ∀ i : Fin t, Option (Fin (2 * k i - 2))) :
    (iecDeleteNoncenterEdges k del).Connected := by
  let G := iecDeleteNoncenterEdges k del
  have hnone : ∀ v, G.Reachable none v := by
    intro v
    cases v with
    | none => exact Reachable.refl none
    | some p =>
      rcases p with ⟨i, j⟩
      have hk_i : 2 ≤ k i := hk i
      have hfwd : ∀ (m : ℕ) (hm : m < 2 * k i - 1),
          (∀ r, del i = some r → m ≤ r.1) → G.Reachable none (some ⟨i, ⟨m, hm⟩⟩) := by
        intro m
        induction m with
        | zero =>
          intro hm _
          exact Adj.reachable (iecDeleteNoncenterEdges_adj_none_some.mpr ⟨hk_i, Or.inl rfl⟩)
        | succ m ih =>
          intro hm hle
          have hprev := ih (by omega) fun r hr ↦ Nat.le_of_succ_le (hle r hr)
          have hadj : G.Adj (some ⟨i, ⟨m, by omega⟩⟩) (some ⟨i, ⟨m + 1, hm⟩⟩) := by
            rw [iecDeleteNoncenterEdges_adj_some_some]
            dsimp only
            refine ⟨rfl, hk_i, Or.inl rfl, ?_⟩
            cases hdi : del i with
            | none => simp
            | some r =>
              simp only [Option.map_some, ne_eq, Option.some.injEq]
              have := hle r hdi
              omega
          exact hprev.trans (Adj.reachable hadj)
      have hbwd : ∀ (d : ℕ) (hd : d ≤ 2 * k i - 2),
          (∀ r, del i = some r → r.1 < 2 * k i - 2 - d) →
          G.Reachable none (some ⟨i, ⟨2 * k i - 2 - d, by omega⟩⟩) := by
        intro d
        induction d with
        | zero =>
          intro _ _
          refine Adj.reachable (iecDeleteNoncenterEdges_adj_none_some.mpr ⟨hk_i, Or.inr ?_⟩)
          dsimp only
          omega
        | succ d ih =>
          intro hd hlt
          have hprev := ih (by omega) fun r hr ↦ by have := hlt r hr; omega
          have hadj : G.Adj (some ⟨i, ⟨2 * k i - 2 - d, by omega⟩⟩)
              (some ⟨i, ⟨2 * k i - 2 - (d + 1), by omega⟩⟩) := by
            rw [iecDeleteNoncenterEdges_adj_some_some]
            dsimp only
            refine ⟨rfl, hk_i, Or.inr (by omega), ?_⟩
            cases hdi : del i with
            | none => simp
            | some r =>
              simp only [Option.map_some, ne_eq, Option.some.injEq]
              have := hlt r hdi
              omega
          exact hprev.trans (Adj.reachable hadj)
      cases hdi : del i with
      | none =>
        simpa using hfwd j.1 j.2 (by simp [hdi])
      | some r =>
        by_cases hj : j.1 ≤ r.1
        · simpa using hfwd j.1 j.2 (fun r' hr' ↦ by
            rw [hdi, Option.some.injEq] at hr'; subst hr'; exact hj)
        · have hj_le : 2 * k i - 2 - j.1 ≤ 2 * k i - 2 := Nat.sub_le _ _
          have hreach := hbwd (2 * k i - 2 - j.1) hj_le (fun r' hr' ↦ by
            rw [hdi, Option.some.injEq] at hr'; subst hr'
            have := j.2; omega)
          have heq : 2 * k i - 2 - (2 * k i - 2 - j.1) = j.1 := by have := j.2; omega
          convert hreach using 2
          exact congrArg (Sigma.mk i) (Fin.ext (by dsimp only; exact heq.symm))
  exact ⟨fun u v ↦ (hnone u).symm.trans (hnone v)⟩

/-- `intersectingEvenCycle k` is connected whenever `∀ i, 2 ≤ k i`. -/
theorem connected_intersectingEvenCycle {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) :
    (intersectingEvenCycle k).Connected :=
  (connected_iecDeleteNoncenterEdges hk (fun _ ↦ none)).mono
    (iecDeleteNoncenterEdges_le_intersectingEvenCycle k _)

/-- `(iecEvenPart k, iecOddPart k)` is a covering bipartition of `iecDeleteNoncenterEdges k del`. -/
theorem isBipartiteWith_iecDeleteNoncenterEdges {t : ℕ} (k : Fin t → ℕ)
    (del : ∀ i : Fin t, Option (Fin (2 * k i - 2))) :
    (iecDeleteNoncenterEdges k del).IsBipartiteWith (iecEvenPart k : Set _)
      (iecOddPart k : Set _) ∧
      (iecEvenPart k : Set (Option (Σ i : Fin t, Fin (2 * k i - 1)))) ∪
        (iecOddPart k : Set _) = Set.univ := by
  have hbip := isBipartiteWith_intersectingEvenCycle k
  exact ⟨⟨hbip.1.disjoint, fun u v huv ↦
    hbip.1.mem_of_adj (iecDeleteNoncenterEdges_le_intersectingEvenCycle k del huv)⟩, hbip.2⟩

/-- In any connected graph, any two covering bipartitions agree up to swapping the two parts. -/
theorem isBipartiteWith_eq_or_eq_swap_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {A B X Y : Set V}
    (hAB : G.IsBipartiteWith A B) (hAB_cov : A ∪ B = Set.univ)
    (hXY : G.IsBipartiteWith X Y) (hXY_cov : X ∪ Y = Set.univ) :
    (X = A ∧ Y = B) ∨ (X = B ∧ Y = A) := by
  have hcompl : ∀ {P Q : Set V}, Disjoint P Q → P ∪ Q = Set.univ → ∀ v, v ∈ Q ↔ v ∉ P := by
    intro P Q hdisj hcov v
    refine ⟨fun hvQ ↦ Set.disjoint_right.mp hdisj hvQ, fun hvP ↦ ?_⟩
    have hv : v ∈ P ∪ Q := hcov.symm ▸ Set.mem_univ v
    exact hv.resolve_left hvP
  have hstep : ∀ {P Q : Set V}, G.IsBipartiteWith P Q → P ∪ Q = Set.univ →
      ∀ {u w}, G.Adj u w → (u ∈ P ↔ w ∉ P) := by
    intro P Q hPQ hcov u w hadj
    rcases hPQ.mem_of_adj hadj with ⟨huP, hwQ⟩ | ⟨huQ, hwP⟩
    · exact ⟨fun _ ↦ (hcompl hPQ.disjoint hcov w).mp hwQ, fun _ ↦ huP⟩
    · have hu_not : u ∉ P := (hcompl hPQ.disjoint hcov u).mp huQ
      exact ⟨fun huP ↦ absurd huP hu_not, fun hw_not ↦ absurd hwP hw_not⟩
  have hwalk : ∀ {u v : V} (p : G.Walk u v),
      ((u ∈ A ↔ u ∈ X) → (v ∈ A ↔ v ∈ X)) ∧ ((u ∈ A ↔ u ∉ X) → (v ∈ A ↔ v ∉ X)) := by
    intro u v p
    induction p with
    | nil => exact ⟨id, id⟩
    | @cons u w v hadj q ih =>
      have hA := hstep hAB hAB_cov hadj
      have hX := hstep hXY hXY_cov hadj
      exact ⟨fun hu ↦ ih.1 (by tauto), fun hu ↦ ih.2 (by tauto)⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  have hstart : (v₀ ∈ A ↔ v₀ ∈ X) ∨ (v₀ ∈ A ↔ v₀ ∉ X) := by tauto
  rcases hstart with hv₀ | hv₀
  · left
    have hXA : X = A := Set.ext fun v ↦ ((hwalk (hconn v₀ v).some).1 hv₀).symm
    refine ⟨hXA, Set.ext fun v ↦ ?_⟩
    rw [hcompl hXY.disjoint hXY_cov v, hcompl hAB.disjoint hAB_cov v, hXA]
  · right
    have hYA : Y = A := Set.ext fun v ↦ by
      rw [hcompl hXY.disjoint hXY_cov v]
      exact ((hwalk (hconn v₀ v).some).2 hv₀).symm
    refine ⟨Set.ext fun v ↦ ?_, hYA⟩
    have h1 := hcompl hXY.symm.disjoint (Set.union_comm X Y ▸ hXY_cov) v
    have h2 := hcompl hAB.disjoint hAB_cov v
    rw [h1, hYA, ← h2]

/-- Every covering bipartition `(X, Y)` of any connected spanning subgraph `H` of
`intersectingEvenCycle k` (`1 ≤ t`, `∀ i, 2 ≤ k i`) has smaller part of size `kappaVal k + 1`. -/
theorem min_card_bipartition_of_connected_le_intersectingEvenCycle {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    {H : SimpleGraph (Option (Σ i : Fin t, Fin (2 * k i - 1)))}
    (hconn : H.Connected) (hle : H ≤ intersectingEvenCycle k)
    (X Y : Finset (Option (Σ i : Fin t, Fin (2 * k i - 1))))
    (hbip : H.IsBipartiteWith (X : Set _) (Y : Set _))
    (hcov : (X : Set (Option (Σ i : Fin t, Fin (2 * k i - 1)))) ∪ (Y : Set _) = Set.univ) :
    min #X #Y = kappaVal k + 1 := by
  have hiec := isBipartiteWith_intersectingEvenCycle k
  have hH_iec : H.IsBipartiteWith (iecEvenPart k : Set _) (iecOddPart k : Set _) :=
    ⟨hiec.1.disjoint, fun u v huv ↦ hiec.1.mem_of_adj (hle huv)⟩
  rcases isBipartiteWith_eq_or_eq_swap_of_connected hconn hH_iec hiec.2 hbip hcov with
      ⟨hX, hY⟩ | ⟨hX, hY⟩
  · rw [Finset.coe_inj.mp hX, Finset.coe_inj.mp hY, card_iecEvenPart hk, card_iecOddPart hk]
    omega
  · rw [Finset.coe_inj.mp hX, Finset.coe_inj.mp hY, card_iecEvenPart hk, card_iecOddPart hk]
    omega

/-- Every covering bipartition `(X, Y)` of `iecDeleteNoncenterEdges k del` (`1 ≤ t`,
`∀ i, 2 ≤ k i`) has smaller part of size `kappaVal k + 1`. -/
theorem min_card_bipartition_iecDeleteNoncenterEdges {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (del : ∀ i : Fin t, Option (Fin (2 * k i - 2)))
    (X Y : Finset (Option (Σ i : Fin t, Fin (2 * k i - 1))))
    (hbip : (iecDeleteNoncenterEdges k del).IsBipartiteWith (X : Set _) (Y : Set _))
    (hcov : (X : Set (Option (Σ i : Fin t, Fin (2 * k i - 1)))) ∪ (Y : Set _) = Set.univ) :
    min #X #Y = kappaVal k + 1 :=
  min_card_bipartition_of_connected_le_intersectingEvenCycle ht hk
    (connected_iecDeleteNoncenterEdges hk del)
    (iecDeleteNoncenterEdges_le_intersectingEvenCycle k del) X Y hbip hcov

end IntersectingCycles

end Papers.arxiv_2303_15635
