module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joni Driessen, Joost de Kruijf, Joachim
   Arts, Geert-Jan van Houtum, "Optimal Design of Lines Replaceable Units", arXiv:2308.03388 (v1),
   https://arxiv.org/abs/2308.03388. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03388.Model

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LRU Cycles, Removal-Path Inclusions, and Additive Cycle Splitting

This module formalizes Definition 1 (`main4.tex:554–562`), the non-integral extreme-point remark
(`main4.tex:567`), Appendix D Lemma 5 (`\label{lem:removal_path}`, Figure 10,
`main4.tex:1691–1795`), and the repaired cycle-splitting Theorem 2
(`\label{thm:intersection_cycle}`, `main4.tex:690–765`) of Driessen, de Kruijff, Arts, and
van Houtum, *Optimal Design of Line Replaceable Units* (`arXiv:2308.03388v1`):

1. **Cyclic indexing and Definition 1 (`IsLRUCycle`)**: `cycNext`, `cycPrev`, and `IsLRUCycle`.
2. **Fractional extreme point containing an LRU cycle (`main4.tex:567`)**: `k3HalfVec`,
   `isLPMFeasible_k3HalfVec`, `k3HalfVec_mem_extremePoints_lpm`, and
   `not_isMasterFeasible_k3HalfVec`.
3. **Appendix D Lemma 5**: exact difference identity
   `extraDisassemblyEdges_inter_eq_sdiff` (`main4.tex:1790`), unconditional difference inclusions
   `disassemblyEdges_sdiff_diff_extra_subset`, repaired intersection inclusions
   `disassemblyEdges_inter_diff_extra_subset` assuming `Disjoint (C ∩ A) (A ∩ B)`, and the bundled
   repaired `removal_path`.
4. **Repaired Theorem 2**: additive split update
   `exists_lpmObj_lt_of_isLRUCycle_disjoint_at` eliminating a `cycleSplitWeight`-minimizing LRU
   whenever `Disjoint (Q (cycPrev i) ∩ Q i) (Q i ∩ Q (cycNext i))`, and its optimality corollary
   `no_disjoint_lruCycle_of_isLPMOptimal`.

## Main declarations

- `Papers.arxiv_2308_03388.cycNext`, `Papers.arxiv_2308_03388.cycPrev`,
  `Papers.arxiv_2308_03388.IsLRUCycle`
- `Papers.arxiv_2308_03388.k3HalfVec`, `Papers.arxiv_2308_03388.isLPMFeasible_k3HalfVec`,
  `Papers.arxiv_2308_03388.k3HalfVec_mem_extremePoints_lpm`,
  `Papers.arxiv_2308_03388.not_isMasterFeasible_k3HalfVec`
- `Papers.arxiv_2308_03388.extraDisassemblyEdges_inter_eq_sdiff`,
  `Papers.arxiv_2308_03388.disassemblyEdges_sdiff_diff_extra_subset`,
  `Papers.arxiv_2308_03388.disassemblyEdges_inter_diff_extra_subset`,
  `Papers.arxiv_2308_03388.removal_path`
- `Papers.arxiv_2308_03388.extraDisassemblyCost`, `Papers.arxiv_2308_03388.cycleSplitWeight`,
  `Papers.arxiv_2308_03388.exists_lpmObj_lt_of_isLRUCycle_disjoint_at`,
  `Papers.arxiv_2308_03388.no_disjoint_lruCycle_of_isLPMOptimal`

## Source correspondence

- `main4.tex` (`arXiv:2308.03388v1`):
  - Section 3.1 (`\label{sec:relationship_M_LPM}`, lines 554–765): Definition 1, Remark at line
    567, and Theorem 2.
  - Appendix D (`\label{app:lemma_removal_path}`, lines 1685–1795): Lemma 5
    (`\label{lem:removal_path}`, Figure 10 `\label{fig:illustrate_lemma2}`).

## Formalization Notes

- Appendix D Lemma 5 (`\label{lem:removal_path}`, `main4.tex:1691, 1774`, `arXiv:2308.03388v1`)
  asserts `Q_{i-1} ∩ Q_i ∩ Q_{i+1} = ∅` follows from minimality of `n`, which fails at `n = 3` and
  minimal `n = 4`; inclusions 2 and 4 hold unconditionally while inclusions 1 and 3 require
  `Disjoint (Q (cycPrev i) ∩ Q i) (Q i ∩ Q (cycNext i))`.
- Theorem 2 (`\label{thm:intersection_cycle}`, `main4.tex:690–694`, `arXiv:2308.03388v1`) is
  refuted globally under general superadditive `IsFailureRateFn` (`k13_optimal_has_lruCycle` in
  `ErrataCounterexamples.lean`) and requires the disjoint-overlap hypothesis
  `Disjoint (Q (cycPrev i) ∩ Q i) (Q i ∩ Q (cycNext i))`; in addition, the split construction at
  `main4.tex:714` must add `x_{Q_i}` to `x_{Q_i ∩ Q_{i±1}}` and `x_{Q_i \ Q_{i±1}}` rather than
  overwriting pre-existing nonzero entries.
-/

@[expose] public section

namespace Papers.arxiv_2308_03388

open Finset Relation

/-! ### Cyclic indexing and Definition 1 (`IsLRUCycle`) -/

section CyclicIndexing

/-- Next cyclic index `i + 1 mod n` on `Fin n`. -/
def cycNext {n : ℕ} (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩

/-- Previous cyclic index `i - 1 mod n` on `Fin n`. -/
def cycPrev {n : ℕ} (i : Fin n) : Fin n := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ i.pos⟩

/-- Definitional unfolding of `cycNext`. -/
lemma cycNext_def {n : ℕ} (i : Fin n) :
    cycNext i = ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ := rfl

/-- Definitional unfolding of `cycPrev`. -/
lemma cycPrev_def {n : ℕ} (i : Fin n) :
    cycPrev i = ⟨(i.1 + n - 1) % n, Nat.mod_lt _ i.pos⟩ := rfl

@[simp]
theorem cycNext_cycPrev {n : ℕ} (i : Fin n) : cycNext (cycPrev i) = i := by
  ext
  simp only [cycNext, cycPrev]
  have hi : i.1 < n := i.isLt
  rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
  · have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h0, zero_add, hmod, show n - 1 + 1 = n by omega, Nat.mod_self]
  · have h1 : i.1 + n - 1 = n + (i.1 - 1) := by omega
    have hmod : (i.1 - 1) % n = i.1 - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.add_mod_left, hmod, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

@[simp]
theorem cycPrev_cycNext {n : ℕ} (i : Fin n) : cycPrev (cycNext i) = i := by
  ext
  simp only [cycNext, cycPrev]
  have hi : i.1 < n := i.isLt
  by_cases hlast : i.1 + 1 = n
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hm : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm, show i.1 + 1 + n - 1 = n + i.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi]

/-- On `Fin n` with `2 ≤ n`, `cycNext i ≠ i`. -/
theorem cycNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext] at hv
  have hi : i.1 < n := i.isLt
  by_cases hlast : i.1 + 1 = n
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- On `Fin n` with `2 ≤ n`, `cycPrev i ≠ i`. -/
theorem cycPrev_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycPrev i ≠ i := fun h ↦
  cycNext_ne_self hn i (by conv_lhs => rw [← h, cycNext_cycPrev])

/-- On `Fin n` with `3 ≤ n`, `cycNext (cycNext i) ≠ i`. -/
theorem cycNext_cycNext_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : cycNext (cycNext i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext] at hv
  have hi : i.1 < n := i.isLt
  have hm : ((i.1 + 1) % n + 1) % n = (i.1 + 2) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hm] at hv
  by_cases hlt : i.1 + 2 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hmod : (i.1 + 2) % n = i.1 + 2 - n := by
      conv_lhs => rw [show i.1 + 2 = n + (i.1 + 2 - n) by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hv; omega

/-- On `Fin n` with `3 ≤ n`, `cycNext i ≠ cycPrev i`. -/
theorem cycNext_ne_cycPrev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : cycNext i ≠ cycPrev i := fun h ↦
  cycNext_cycNext_ne_self hn (cycPrev i) (by rw [cycNext_cycPrev, h])

@[simp]
theorem cycNext_eq_add_one {n : ℕ} [NeZero n] (i : Fin n) : cycNext i = i + 1 := by
  ext
  simp only [cycNext, Fin.val_add]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have h1lt : 1 < n := lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn1)
    have h1val : (1 : Fin n).1 = 1 := by simp [Nat.mod_eq_of_lt h1lt]
    rw [h1val]

@[simp]
theorem cycPrev_eq_sub_one {n : ℕ} [NeZero n] (i : Fin n) : cycPrev i = i - 1 := by
  apply_fun cycNext
  · rw [cycNext_cycPrev, cycNext_eq_add_one, sub_add_cancel]
  · intro a b h; rw [← cycPrev_cycNext a, ← cycPrev_cycNext b, h]

end CyclicIndexing

section LRUCycleDef

variable {V : Type*}

/-- An LRU cycle is a tuple `Q : Fin n → Finset V` of pairwise distinct induced-connected LRUs with
`3 ≤ n` satisfying, for every cyclic index `i`, nonempty consecutive overlaps
`Q i ∩ Q (cycNext i)` and strict mutual non-inclusion between consecutive overlaps
`(Q i ∩ Q (cycNext i)) \ (Q (cycNext i) ∩ Q (cycNext (cycNext i)))` and
`(Q (cycNext i) ∩ Q (cycNext (cycNext i))) \ (Q i ∩ Q (cycNext i))`. -/
structure IsLRUCycle [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (Q : Fin n → Finset V) : Prop where
  /-- A cycle consists of at least `3` LRUs. -/
  three_le : 3 ≤ n
  /-- The `n` LRUs in the cycle are pairwise distinct. -/
  injective : Function.Injective Q
  /-- Every LRU in the cycle induces a connected subgraph of `G`. -/
  connected : ∀ i : Fin n, (G.induce (Q i : Set V)).Connected
  /-- Adjacent LRUs along the cycle intersect. -/
  inter_nonempty : ∀ i : Fin n, (Q i ∩ Q (cycNext i)).Nonempty
  /-- Forward overlap does not contain the backward overlap. -/
  sdiff_next_nonempty : ∀ i : Fin n,
    ((Q i ∩ Q (cycNext i)) \ (Q (cycNext i) ∩ Q (cycNext (cycNext i)))).Nonempty
  /-- Backward overlap does not contain the forward overlap. -/
  sdiff_prev_nonempty : ∀ i : Fin n,
    ((Q (cycNext i) ∩ Q (cycNext (cycNext i))) \ (Q i ∩ Q (cycNext i))).Nonempty

/-- Definitional unfolding of `IsLRUCycle`. -/
lemma isLRUCycle_def [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (Q : Fin n → Finset V) :
    IsLRUCycle G Q =
      (3 ≤ n ∧
        Function.Injective Q ∧
        (∀ i : Fin n, (G.induce (Q i : Set V)).Connected) ∧
        (∀ i : Fin n, (Q i ∩ Q (cycNext i)).Nonempty) ∧
        (∀ i : Fin n,
          ((Q i ∩ Q (cycNext i)) \ (Q (cycNext i) ∩ Q (cycNext (cycNext i)))).Nonempty) ∧
        (∀ i : Fin n,
          ((Q (cycNext i) ∩ Q (cycNext (cycNext i))) \ (Q i ∩ Q (cycNext i))).Nonempty)) :=
  propext ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Every LRU in an `IsLRUCycle` intersects its cyclic predecessor. -/
theorem IsLRUCycle.inter_prev_nonempty [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {Q : Fin n → Finset V} (hC : IsLRUCycle G Q) (i : Fin n) :
    (Q i ∩ Q (cycPrev i)).Nonempty := by
  simpa [Finset.inter_comm, cycNext_cycPrev] using hC.inter_nonempty (cycPrev i)

/-- Every LRU in an `IsLRUCycle` has a vertex outside its cyclic successor. -/
theorem IsLRUCycle.sdiff_next_part_nonempty [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {Q : Fin n → Finset V} (hC : IsLRUCycle G Q) (i : Fin n) :
    (Q i \ Q (cycNext i)).Nonempty := by
  obtain ⟨v, hv⟩ := hC.sdiff_next_nonempty (cycPrev i)
  rw [cycNext_cycPrev, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_inter] at hv
  exact ⟨v, Finset.mem_sdiff.mpr ⟨hv.1.2, fun hvn ↦ hv.2 ⟨hv.1.2, hvn⟩⟩⟩

/-- Every LRU in an `IsLRUCycle` has a vertex outside its cyclic predecessor. -/
theorem IsLRUCycle.sdiff_prev_part_nonempty [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {Q : Fin n → Finset V} (hC : IsLRUCycle G Q) (i : Fin n) :
    (Q i \ Q (cycPrev i)).Nonempty := by
  obtain ⟨v, hv⟩ := hC.sdiff_prev_nonempty (cycPrev i)
  rw [cycNext_cycPrev, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_inter] at hv
  exact ⟨v, Finset.mem_sdiff.mpr ⟨hv.1.1, fun hvp ↦ hv.2 ⟨hvp, hv.1.1⟩⟩⟩

/-- The forward overlap `Q i ∩ Q (cycNext i)` is strictly smaller than `Q i`. -/
theorem IsLRUCycle.inter_next_ne_self [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {Q : Fin n → Finset V} (hC : IsLRUCycle G Q) (i : Fin n) :
    Q i ∩ Q (cycNext i) ≠ Q i := fun h ↦ by
  obtain ⟨v, hv⟩ := hC.sdiff_next_part_nonempty i
  exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp (h ▸ (Finset.mem_sdiff.mp hv).1)).2

/-- The forward difference `Q i \ Q (cycNext i)` is strictly smaller than `Q i`. -/
theorem IsLRUCycle.sdiff_next_ne_self [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {Q : Fin n → Finset V} (hC : IsLRUCycle G Q) (i : Fin n) :
    Q i \ Q (cycNext i) ≠ Q i := fun h ↦ by
  obtain ⟨v, hv⟩ := hC.inter_nonempty i
  exact (Finset.mem_sdiff.mp (h ▸ (Finset.mem_inter.mp hv).1)).2 (Finset.mem_inter.mp hv).2

/-- The backward overlap `Q i ∩ Q (cycPrev i)` is strictly smaller than `Q i`. -/
theorem IsLRUCycle.inter_prev_ne_self [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {Q : Fin n → Finset V} (hC : IsLRUCycle G Q) (i : Fin n) :
    Q i ∩ Q (cycPrev i) ≠ Q i := fun h ↦ by
  obtain ⟨v, hv⟩ := hC.sdiff_prev_part_nonempty i
  exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp (h ▸ (Finset.mem_sdiff.mp hv).1)).2

/-- The backward difference `Q i \ Q (cycPrev i)` is strictly smaller than `Q i`. -/
theorem IsLRUCycle.sdiff_prev_ne_self [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {Q : Fin n → Finset V} (hC : IsLRUCycle G Q) (i : Fin n) :
    Q i \ Q (cycPrev i) ≠ Q i := fun h ↦ by
  obtain ⟨v, hv⟩ := hC.inter_prev_nonempty i
  exact (Finset.mem_sdiff.mp (h ▸ (Finset.mem_inter.mp hv).1)).2 (Finset.mem_inter.mp hv).2

end LRUCycleDef

/-! ### Remark (`main4.tex:567`): Fractional Extreme Point Containing an LRU Cycle -/

section NonIntegralRemark

/-- Fractional vector on `Fin 3` assigning `1 / 2` to `{0, 1}`, `{1, 2}`, `{0, 2}` and `0`
elsewhere. -/
noncomputable def k3HalfVec : Finset (Fin 3) → ℝ := fun Q ↦
  if Q = {0, 1} ∨ Q = {1, 2} ∨ Q = {0, 2} then (1 / 2 : ℝ) else 0

/-- Definitional unfolding of `k3HalfVec`. -/
lemma k3HalfVec_def :
    k3HalfVec = fun Q : Finset (Fin 3) ↦
      if Q = {0, 1} ∨ Q = {1, 2} ∨ Q = {0, 2} then (1 / 2 : ℝ) else 0 := rfl

@[simp, grind =]
lemma k3HalfVec_apply (Q : Finset (Fin 3)) :
    k3HalfVec Q = if Q = {0, 1} ∨ Q = {1, 2} ∨ Q = {0, 2} then (1 / 2 : ℝ) else 0 := rfl

private lemma k3_pairs_ne :
    ({0, 1} : Finset (Fin 3)) ≠ {1, 2} ∧
    ({0, 1} : Finset (Fin 3)) ≠ {0, 2} ∧
    ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide

/-- `k3HalfVec` is feasible for `LPM` on `Fin 3`. -/
theorem isLPMFeasible_k3HalfVec : IsLPMFeasible k3HalfVec := by
  rw [isLPMFeasible_iff]
  obtain ⟨h12, h02, h23⟩ := k3_pairs_ne
  refine ⟨fun v ↦ ?_, fun Q ↦ ?_⟩
  · have hsub : ∀ Q ∈ (Finset.univ : Finset (Finset (Fin 3))),
        Q ∉ ({({0, 1} : Finset (Fin 3)), {1, 2}, {0, 2}} : Finset (Finset (Fin 3))) →
          (if v ∈ Q then k3HalfVec Q else 0) = 0 := by
      intro Q _ hQ
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hQ
      simp [k3HalfVec_apply, hQ.1, hQ.2.1, hQ.2.2]
    rw [← Finset.sum_subset (Finset.subset_univ
      ({({0, 1} : Finset (Fin 3)), {1, 2}, {0, 2}} : Finset (Finset (Fin 3)))) hsub,
      Finset.sum_insert (by simp [h12, h02]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    fin_cases v <;> simp [k3HalfVec_apply] <;> norm_num
  · simp only [k3HalfVec_apply]; split_ifs <;> norm_num

/-- `k3HalfVec` is an extreme point of the feasible polyhedron of `LPM` on `Fin 3`. -/
theorem k3HalfVec_mem_extremePoints_lpm :
    k3HalfVec ∈ Set.extremePoints ℝ {x : Finset (Fin 3) → ℝ | IsLPMFeasible x} := by
  refine ⟨isLPMFeasible_k3HalfVec, ?_⟩
  obtain ⟨h12, h02, h23⟩ := k3_pairs_ne
  rintro y hy z hz ⟨a, b, ha, hb, _, heq⟩
  have heq' : ∀ Q, a * y Q + b * z Q = k3HalfVec Q := fun Q ↦ by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun heq Q
  have hyz_zero : ∀ Q : Finset (Fin 3),
      Q ≠ {0, 1} → Q ≠ {1, 2} → Q ≠ {0, 2} → y Q = 0 ∧ z Q = 0 := by
    intro Q h1 h2 h3
    have hQ := heq' Q
    simp only [k3HalfVec_apply, h1, h2, h3, or_self, ↓reduceIte] at hQ
    have hy0 := (hy.2 Q).1
    have hz0 := (hz.2 Q).1
    exact ⟨by nlinarith, by nlinarith⟩
  have hpart_solve : ∀ w : Finset (Fin 3) → ℝ, IsLPMFeasible w →
      (∀ Q, Q ≠ {0, 1} → Q ≠ {1, 2} → Q ≠ {0, 2} → w Q = 0) → w = k3HalfVec := by
    intro w hw hw0
    have hsplit (v : Fin 3) :
        ∑ Q : Finset (Fin 3), (if v ∈ Q then w Q else 0) =
          ∑ Q ∈ ({({0, 1} : Finset (Fin 3)), {1, 2}, {0, 2}} : Finset (Finset (Fin 3))),
            if v ∈ Q then w Q else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun Q _ hQ ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hQ
      rw [hw0 Q hQ.1 hQ.2.1 hQ.2.2, ite_self]
    have hrow (v : Fin 3) :
        ∑ Q ∈ ({({0, 1} : Finset (Fin 3)), {1, 2}, {0, 2}} : Finset (Finset (Fin 3))),
          (if v ∈ Q then w Q else 0) = 1 := by
      have hv := hw.1 v
      rwa [hsplit v] at hv
    have hv0 := hrow 0
    have hv1 := hrow 1
    have hv2 := hrow 2
    rw [Finset.sum_insert (by simp [h12, h02]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at hv0 hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv0 hv1 hv2
    have e0 : w {0, 1} + w {0, 2} = 1 := by
      simpa [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide] using hv0
    have e1 : w {0, 1} + w {1, 2} = 1 := by
      simpa [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] using hv1
    have e2 : w {1, 2} + w {0, 2} = 1 := by
      simpa [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] using hv2
    ext Q
    by_cases h1 : Q = {0, 1}
    · subst h1; simp [k3HalfVec_apply]; linarith
    · by_cases h2 : Q = {1, 2}
      · subst h2; simp [k3HalfVec_apply]; linarith
      · by_cases h3 : Q = {0, 2}
        · subst h3; simp [k3HalfVec_apply]; linarith
        · simp [k3HalfVec_apply, h1, h2, h3, hw0 Q h1 h2 h3]
  exact hpart_solve y hy fun Q h1 h2 h3 ↦ (hyz_zero Q h1 h2 h3).1

/-- `k3HalfVec` is not integer (`¬ IsMasterFeasible k3HalfVec`), and on `⊤ : SimpleGraph (Fin 3)`
its support contains the 3-LRU cycle `![{0, 1}, {1, 2}, {0, 2}]`. -/
theorem not_isMasterFeasible_k3HalfVec :
    ¬ IsMasterFeasible k3HalfVec ∧
      ∃ Q : Fin 3 → Finset (Fin 3),
        IsLRUCycle (⊤ : SimpleGraph (Fin 3)) Q ∧ ∀ i, Q i ∈ lpmSupport k3HalfVec := by
  refine ⟨fun hm ↦ ?_, ![{0, 1}, {1, 2}, {0, 2}], ?_, fun i ↦ ?_⟩
  · rcases hm.2 {0, 1} with h | h <;> simp [k3HalfVec_apply] at h
  · have pair_conn : ∀ a b : Fin 3, a ≠ b →
        ((⊤ : SimpleGraph (Fin 3)).induce (({a, b} : Finset (Fin 3)) : Set (Fin 3))).Connected :=
      fun a b hab ↦
        { preconnected := fun ⟨u, _⟩ ⟨v, _⟩ ↦ by
            rcases eq_or_ne u v with rfl | huv
            · exact .refl _
            · exact SimpleGraph.Adj.reachable (by simp [huv])
          nonempty := ⟨⟨a, by simp⟩⟩ }
    have hinj : Function.Injective ![(({0, 1} : Finset (Fin 3))), {1, 2}, {0, 2}] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (by revert hab; decide)
    refine ⟨le_rfl, hinj, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact pair_conn 0 1 (by decide)
      · exact pair_conn 1 2 (by decide)
      · exact pair_conn 0 2 (by decide)
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> decide
  · rw [mem_lpmSupport_iff, k3HalfVec_apply]
    fin_cases i <;> simp

end NonIntegralRemark

/-! ### Appendix D: Disassembly Set Inclusions -/

section RemovalPathLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equality of relative disassembly edge sets $\mathcal{F}(A \cap B, A) =
\mathcal{F}(A \setminus B, A)$ for all subsets `A, B : Finset V`. -/
theorem extraDisassemblyEdges_inter_eq_sdiff (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (A B : Finset V) :
    extraDisassemblyEdges G D (A ∩ B) A = extraDisassemblyEdges G D (A \ B) A := by
  ext e
  simp only [mem_extraDisassemblyEdges_iff]
  have aux : ∀ (X Y : Finset V), (∀ x ∈ X, x ∈ A) → Disjoint X Y → X ∪ Y = A →
      ∀ b ∈ boundaryEdges G X, (∃ e', e' ∈ successorEdges D b ∧ e' ∉ disassemblyEdges G D A) →
        b ∈ boundaryEdges G Y := by
    intro X Y hXA hXY hXYA b hb ⟨e', he', he'not⟩
    obtain ⟨u, v, hbuv, huX, hvX⟩ := mem_boundaryEdges_iff.mp hb
    have huA : u ∈ A := hXA u huX
    have hvA : v ∈ A := by
      by_contra hvA
      exact he'not (mem_disassemblyEdges_iff.mpr
        ⟨b, mem_boundaryEdges_iff.mpr ⟨u, v, hbuv, huA, hvA⟩, he'⟩)
    have hvY : v ∈ Y := (Finset.mem_union.mp (hXYA ▸ hvA)).resolve_left hvX
    exact mem_boundaryEdges_iff.mpr
      ⟨v, u, hbuv.trans Sym2.eq_swap, hvY, fun huY ↦ Finset.disjoint_left.mp hXY huX huY⟩
  have h1 : Disjoint (A ∩ B) (A \ B) := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have h2 : (A ∩ B) ∪ (A \ B) = A := by ext x; simp
  have h2' : (A \ B) ∪ (A ∩ B) = A := by rw [Finset.union_comm]; exact h2
  constructor
  · rintro ⟨heAB, henot⟩
    obtain ⟨b, hb, heb⟩ := mem_disassemblyEdges_iff.mp heAB
    exact ⟨mem_disassemblyEdges_iff.mpr ⟨b, aux (A ∩ B) (A \ B)
      (fun _ hx ↦ (Finset.mem_inter.mp hx).1) h1 h2 b hb ⟨e, heb, henot⟩, heb⟩, henot⟩
  · rintro ⟨heAsB, henot⟩
    obtain ⟨b, hb, heb⟩ := mem_disassemblyEdges_iff.mp heAsB
    exact ⟨mem_disassemblyEdges_iff.mpr ⟨b, aux (A \ B) (A ∩ B)
      (fun _ hx ↦ (Finset.mem_sdiff.mp hx).1) h1.symm h2' b hb ⟨e, heb, henot⟩, heb⟩, henot⟩

/-- Under `IsAdjacentEdgePrecedence G D`, every edge in $\mathcal{F}(X \cap Y, Y)$ has both
endpoints in `Y`. -/
theorem mem_of_mem_extraDisassemblyEdges_inter {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (hadj : IsAdjacentEdgePrecedence G D) {X Y : Finset V} {e : G.edgeSet}
    (he : e ∈ extraDisassemblyEdges G D (X ∩ Y) Y) :
    ∀ v ∈ (e : Sym2 V), v ∈ Y := by
  intro v hv
  by_contra hvY
  rw [mem_extraDisassemblyEdges_iff, mem_disassemblyEdges_iff] at he
  obtain ⟨⟨b, hb, heb⟩, henot⟩ := he
  obtain ⟨u, w, hbuw, huXY, _⟩ := mem_boundaryEdges_iff.mp hb
  exact henot (mem_disassemblyEdges_of_reflTransGen_sep hadj (mem_successorEdges_iff.mp heb)
    (Or.inl ⟨⟨u, hbuw ▸ Sym2.mem_mk_left u w, (Finset.mem_inter.mp huXY).2⟩, ⟨v, hv, hvY⟩⟩))

/-- Every edge in $\mathcal{F}(A \cap C, C)$ belongs to $\Gamma(A)$. -/
theorem extraDisassemblyEdges_inter_subset_left (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (A C : Finset V) :
    extraDisassemblyEdges G D (A ∩ C) C ⊆ disassemblyEdges G D A := by
  intro e he
  obtain ⟨heAC, henotC⟩ := mem_extraDisassemblyEdges_iff.mp he
  obtain ⟨b, hb, heb⟩ := mem_disassemblyEdges_iff.mp heAC
  obtain ⟨u, v, hbuv, huAC, hvAC⟩ := mem_boundaryEdges_iff.mp hb
  have hvA : v ∉ A := fun hvA ↦
    henotC (mem_disassemblyEdges_iff.mpr ⟨b, mem_boundaryEdges_iff.mpr
      ⟨u, v, hbuv, (Finset.mem_inter.mp huAC).2, fun hvC ↦ hvAC (Finset.mem_inter.mpr ⟨hvA, hvC⟩)⟩,
      heb⟩)
  exact mem_disassemblyEdges_iff.mpr
    ⟨b, mem_boundaryEdges_iff.mpr ⟨u, v, hbuv, (Finset.mem_inter.mp huAC).1, hvA⟩, heb⟩

/-- Under `IsAdjacentEdgePrecedence G D`, the difference-set disassembly inclusion
$\Gamma(A \setminus B) \setminus \mathcal{F}(A \cap B, A) \subseteq \Gamma(A) \setminus
\mathcal{F}(A \cap B, B)$ holds unconditionally for all `A, B : Finset V`. -/
theorem disassemblyEdges_sdiff_diff_extra_subset {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (hadj : IsAdjacentEdgePrecedence G D) (A B : Finset V) :
    disassemblyEdges G D (A \ B) \ extraDisassemblyEdges G D (A ∩ B) A ⊆
      disassemblyEdges G D A \ extraDisassemblyEdges G D (A ∩ B) B := by
  intro e he
  rw [extraDisassemblyEdges_inter_eq_sdiff G D A B, Finset.mem_sdiff] at he
  have heA : e ∈ disassemblyEdges G D A := by
    by_contra hnot
    exact he.2 (mem_extraDisassemblyEdges_iff.mpr ⟨he.1, hnot⟩)
  refine Finset.mem_sdiff.mpr ⟨heA, fun heF ↦ ?_⟩
  obtain ⟨b, hb, heb⟩ := mem_disassemblyEdges_iff.mp he.1
  obtain ⟨u, w, hbuw, huAB, _⟩ := mem_boundaryEdges_iff.mp hb
  rcases e with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ p q =>
    have hp_mem : p ∈ (⟨s(p, q), hes⟩ : G.edgeSet).1 := Sym2.mem_mk_left p q
    have heB : (⟨s(p, q), hes⟩ : G.edgeSet) ∈ disassemblyEdges G D B :=
      mem_disassemblyEdges_of_reflTransGen_sep hadj (mem_successorEdges_iff.mp heb)
        (Or.inr ⟨⟨u, hbuw ▸ Sym2.mem_mk_left u w, (Finset.mem_sdiff.mp huAB).2⟩,
          ⟨p, hp_mem, mem_of_mem_extraDisassemblyEdges_inter hadj heF p hp_mem⟩⟩)
    exact (mem_extraDisassemblyEdges_iff.mp heF).2 heB

/-- Under `IsAdjacentEdgePrecedence G D` and `Disjoint (C ∩ A) (A ∩ B)`, the intersection-set
disassembly inclusion $\Gamma(A \cap B) \setminus \mathcal{F}(A \cap B, A) \subseteq
\Gamma(A) \setminus \mathcal{F}(A \cap C, C)$ holds. -/
theorem disassemblyEdges_inter_diff_extra_subset {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (hadj : IsAdjacentEdgePrecedence G D) {A B C : Finset V} (hdisj : Disjoint (C ∩ A) (A ∩ B)) :
    disassemblyEdges G D (A ∩ B) \ extraDisassemblyEdges G D (A ∩ B) A ⊆
      disassemblyEdges G D A \ extraDisassemblyEdges G D (A ∩ C) C := by
  intro e he
  rw [Finset.mem_sdiff] at he
  have heA : e ∈ disassemblyEdges G D A := by
    by_contra hnot
    exact he.2 (mem_extraDisassemblyEdges_iff.mpr ⟨he.1, hnot⟩)
  refine Finset.mem_sdiff.mpr ⟨heA, fun heF ↦ ?_⟩
  obtain ⟨b, hb, heb⟩ := mem_disassemblyEdges_iff.mp he.1
  obtain ⟨u, w, hbuw, huAB, _⟩ := mem_boundaryEdges_iff.mp hb
  have hu_notC : u ∉ C := fun huC ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_inter.mpr ⟨huC, (Finset.mem_inter.mp huAB).1⟩) huAB
  rcases e with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ p q =>
    have hp_mem : p ∈ (⟨s(p, q), hes⟩ : G.edgeSet).1 := Sym2.mem_mk_left p q
    have heC : (⟨s(p, q), hes⟩ : G.edgeSet) ∈ disassemblyEdges G D C :=
      mem_disassemblyEdges_of_reflTransGen_sep hadj (mem_successorEdges_iff.mp heb)
        (Or.inr ⟨⟨u, hbuw ▸ Sym2.mem_mk_left u w, hu_notC⟩,
          ⟨p, hp_mem, mem_of_mem_extraDisassemblyEdges_inter hadj heF p hp_mem⟩⟩)
    exact (mem_extraDisassemblyEdges_iff.mp heF).2 heC

/-- For a cyclic family `Q : Fin n → Finset V` at index `i` under `IsAdjacentEdgePrecedence G D`
and `Disjoint (Q (cycPrev i) ∩ Q i) (Q i ∩ Q (cycNext i))`, all four disassembly-edge inclusions
for `Q i ∩ Q (cycNext i)`, `Q i \ Q (cycNext i)`, `Q i ∩ Q (cycPrev i)`, and
`Q i \ Q (cycPrev i)` hold. -/
theorem removal_path {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (hadj : IsAdjacentEdgePrecedence G D) {n : ℕ} {Q : Fin n → Finset V}
    (i : Fin n) (hdisj : Disjoint (Q (cycPrev i) ∩ Q i) (Q i ∩ Q (cycNext i))) :
    (disassemblyEdges G D (Q i ∩ Q (cycNext i)) \
        extraDisassemblyEdges G D (Q i ∩ Q (cycNext i)) (Q i) ⊆
      disassemblyEdges G D (Q i) \
        extraDisassemblyEdges G D (Q i ∩ Q (cycPrev i)) (Q (cycPrev i))) ∧
    (disassemblyEdges G D (Q i \ Q (cycNext i)) \
        extraDisassemblyEdges G D (Q i ∩ Q (cycNext i)) (Q i) ⊆
      disassemblyEdges G D (Q i) \
        extraDisassemblyEdges G D (Q i ∩ Q (cycNext i)) (Q (cycNext i))) ∧
    (disassemblyEdges G D (Q i ∩ Q (cycPrev i)) \
        extraDisassemblyEdges G D (Q i ∩ Q (cycPrev i)) (Q i) ⊆
      disassemblyEdges G D (Q i) \
        extraDisassemblyEdges G D (Q i ∩ Q (cycNext i)) (Q (cycNext i))) ∧
    (disassemblyEdges G D (Q i \ Q (cycPrev i)) \
        extraDisassemblyEdges G D (Q i ∩ Q (cycPrev i)) (Q i) ⊆
      disassemblyEdges G D (Q i) \
        extraDisassemblyEdges G D (Q i ∩ Q (cycPrev i)) (Q (cycPrev i))) :=
  ⟨disassemblyEdges_inter_diff_extra_subset hadj hdisj,
    disassemblyEdges_sdiff_diff_extra_subset hadj (Q i) (Q (cycNext i)),
    disassemblyEdges_inter_diff_extra_subset hadj
      (by simpa [Finset.inter_comm] using hdisj.symm),
    disassemblyEdges_sdiff_diff_extra_subset hadj (Q i) (Q (cycPrev i))⟩

end RemovalPathLemma

/-! ### Repaired Theorem 2 -/

section IntersectionCycle

variable {V : Type*} [Fintype V]

/-- Extra edge-disassembly weight $\sum_{e \in \mathcal{F}(X, Y)} w(e)$. -/
noncomputable def extraDisassemblyCost (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (X Y : Finset V) : ℝ :=
  ∑ e ∈ extraDisassemblyEdges G D X Y, w e

/-- Definitional unfolding of `extraDisassemblyCost`. -/
lemma extraDisassemblyCost_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (X Y : Finset V) :
    extraDisassemblyCost G D w X Y = ∑ e ∈ extraDisassemblyEdges G D X Y, w e := rfl

section DecidableIntersectionCycle

variable [DecidableEq V]

/-- Cycle-splitting weight $W_j = \min\{\sum_{\mathcal{F}(Q_j \cap Q_{j+1}, Q_j)} w,
\sum_{\mathcal{F}(Q_j \cap Q_{j-1}, Q_j)} w\}$. -/
noncomputable def cycleSplitWeight (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) {n : ℕ} (Q : Fin n → Finset V) (j : Fin n) : ℝ :=
  min (extraDisassemblyCost G D w (Q j ∩ Q (cycNext j)) (Q j))
    (extraDisassemblyCost G D w (Q j ∩ Q (cycPrev j)) (Q j))

/-- Definitional unfolding of `cycleSplitWeight`. -/
lemma cycleSplitWeight_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) {n : ℕ} (Q : Fin n → Finset V) (j : Fin n) :
    cycleSplitWeight G D w Q j =
      min (extraDisassemblyCost G D w (Q j ∩ Q (cycNext j)) (Q j))
        (extraDisassemblyCost G D w (Q j ∩ Q (cycPrev j)) (Q j)) := rfl

private lemma disassemblyCost_le_of_split {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (hadj : IsAdjacentEdgePrecedence G D) {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e)
    {A B C : Finset V} (hdisj : Disjoint (C ∩ A) (A ∩ B))
    (hCA : extraDisassemblyCost G D w (A ∩ B) A ≤ extraDisassemblyCost G D w (A ∩ C) C)
    (hBA : extraDisassemblyCost G D w (A ∩ B) A ≤ extraDisassemblyCost G D w (A ∩ B) B) :
    disassemblyCost G D w (A ∩ B) ≤ disassemblyCost G D w A ∧
      disassemblyCost G D w (A \ B) ≤ disassemblyCost G D w A := by
  have extra_sub : ∀ X Y : Finset V, extraDisassemblyEdges G D X Y ⊆ disassemblyEdges G D X :=
    fun X Y _ he ↦ (mem_extraDisassemblyEdges_iff.mp he).1
  have split_eq : ∀ S T : Finset G.edgeSet, T ⊆ S →
      ∑ e ∈ S, w e = (∑ e ∈ T, w e) + ∑ e ∈ S \ T, w e := fun S T hTS ↦ by
    rw [← Finset.sum_sdiff hTS, add_comm]
  have h1_sub := disassemblyEdges_inter_diff_extra_subset hadj hdisj
  have h2_sub := disassemblyEdges_sdiff_diff_extra_subset hadj A B
  have hFA_inter : extraDisassemblyEdges G D (A ∩ B) A ⊆ disassemblyEdges G D (A \ B) := by
    rw [extraDisassemblyEdges_inter_eq_sdiff]; exact extra_sub (A \ B) A
  have hFC_A := extraDisassemblyEdges_inter_subset_left G D A C
  have hFB_A := extraDisassemblyEdges_inter_subset_left G D A B
  refine ⟨?_, ?_⟩
  · rw [disassemblyCost_def, disassemblyCost_def,
      split_eq _ _ (extra_sub (A ∩ B) A), split_eq _ _ hFC_A]
    exact add_le_add hCA (Finset.sum_le_sum_of_subset_of_nonneg h1_sub fun e _ _ ↦ hw e)
  · rw [disassemblyCost_def, disassemblyCost_def,
      split_eq _ _ hFA_inter, split_eq _ _ hFB_A]
    exact add_le_add hBA (Finset.sum_le_sum_of_subset_of_nonneg h2_sub fun e _ _ ↦ hw e)

private lemma lruCost_split_lt {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (hadj : IsAdjacentEdgePrecedence G D) {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e)
    {ell : V → ℝ} (hell : ∀ v, 0 < ell v) {lam : Finset V → ℝ} (hlam : IsFailureRateFn lam)
    {A B C : Finset V} (hAB_ne : (A ∩ B).Nonempty) (hAsB_ne : (A \ B).Nonempty)
    (hdisj : Disjoint (C ∩ A) (A ∩ B))
    (hCA : extraDisassemblyCost G D w (A ∩ B) A ≤ extraDisassemblyCost G D w (A ∩ C) C)
    (hBA : extraDisassemblyCost G D w (A ∩ B) A ≤ extraDisassemblyCost G D w (A ∩ B) B) :
    lruCost G D w ell lam (A ∩ B) + lruCost G D w ell lam (A \ B) <
      lruCost G D w ell lam A := by
  obtain ⟨hg1, hg2⟩ := disassemblyCost_le_of_split hadj hw hdisj hCA hBA
  have hdisj_AB : Disjoint (A ∩ B) (A \ B) := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunion : (A ∩ B) ∪ (A \ B) = A := by ext x; simp
  have hlam_sup : lam (A ∩ B) + lam (A \ B) ≤ lam A := by
    have hs := hlam.superadditive hdisj_AB
    rwa [hunion] at hs
  have hell1 : ∑ u ∈ A ∩ B, ell u < ∑ u ∈ A, ell u := by
    obtain ⟨v, hv⟩ := hAsB_ne
    exact Finset.sum_lt_sum_of_subset Finset.inter_subset_left (Finset.mem_sdiff.mp hv).1
      (fun hvi ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp hvi).2)
      (hell v) (fun u _ _ ↦ (hell u).le)
  have hell2 : ∑ u ∈ A \ B, ell u < ∑ u ∈ A, ell u := by
    obtain ⟨v, hv⟩ := hAB_ne
    exact Finset.sum_lt_sum_of_subset Finset.sdiff_subset (Finset.mem_inter.mp hv).1
      (fun hvs ↦ (Finset.mem_sdiff.mp hvs).2 (Finset.mem_inter.mp hv).2)
      (hell v) (fun u _ _ ↦ (hell u).le)
  have hc1 : lruCost G D w ell lam (A ∩ B) <
      lam (A ∩ B) * (disassemblyCost G D w A + ∑ u ∈ A, ell u) :=
    mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt hg1 hell1) (hlam.pos_of_nonempty hAB_ne)
  have hc2 : lruCost G D w ell lam (A \ B) <
      lam (A \ B) * (disassemblyCost G D w A + ∑ u ∈ A, ell u) :=
    mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt hg2 hell2) (hlam.pos_of_nonempty hAsB_ne)
  have htot : 0 ≤ disassemblyCost G D w A + ∑ u ∈ A, ell u :=
    add_nonneg (Finset.sum_nonneg fun e _ ↦ hw e) (Finset.sum_nonneg fun u _ ↦ (hell u).le)
  calc lruCost G D w ell lam (A ∩ B) + lruCost G D w ell lam (A \ B)
      < (lam (A ∩ B) + lam (A \ B)) * (disassemblyCost G D w A + ∑ u ∈ A, ell u) := by
        linarith
    _ ≤ lam A * (disassemblyCost G D w A + ∑ u ∈ A, ell u) :=
        mul_le_mul_of_nonneg_right hlam_sup htot
    _ = lruCost G D w ell lam A := rfl

private lemma lpm_split_update {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ}
    {x : Finset V → ℝ} (hx : IsLPMFeasible x) {A P₁ P₂ : Finset V}
    (hP₁_ne : P₁.Nonempty) (hP₂_ne : P₂.Nonempty)
    (hP₁_neA : P₁ ≠ A) (hP₂_neA : P₂ ≠ A) (hP₁₂ : P₁ ≠ P₂)
    (hdisj : Disjoint P₁ P₂) (hunion : P₁ ∪ P₂ = A)
    (hxA : 0 < x A) (hlt : lruCost G D w ell lam P₁ + lruCost G D w ell lam P₂ <
      lruCost G D w ell lam A) :
    ∃ x' : Finset V → ℝ, IsLPMFeasible x' ∧ x' A = 0 ∧
      lpmSupport x' ⊆ (lpmSupport x).erase A ∪ {P₁, P₂} ∧
      lpmObj G D w ell lam x' < lpmObj G D w ell lam x := by
  let x' : Finset V → ℝ := fun R ↦
    if R = A then 0 else x R + (if R = P₁ then x A else 0) + (if R = P₂ then x A else 0)
  have hx'0 : ∀ R, 0 ≤ x' R := fun R ↦ by
    dsimp only [x']; split_ifs <;> linarith [(hx.2 R).1, hxA]
  have hx'_row : ∀ v : V, ∑ R : Finset V, (if v ∈ R then x' R else 0) = 1 := fun v ↦ by
    have hsplit : ∀ R : Finset V, (if v ∈ R then x' R else 0) =
        (if v ∈ R then x R else 0) - (if R = A then (if v ∈ A then x A else 0) else 0) +
          (if R = P₁ then (if v ∈ P₁ then x A else 0) else 0) +
          (if R = P₂ then (if v ∈ P₂ then x A else 0) else 0) := fun R ↦ by
      dsimp only [x']
      by_cases hRA : R = A
      · simp [hRA, hP₁_neA.symm, hP₂_neA.symm]
      · by_cases hR1 : R = P₁
        · simp [hR1, hP₁_neA, hP₁₂]; split_ifs <;> simp
        · by_cases hR2 : R = P₂
          · simp [hR2, hP₂_neA, hP₁₂.symm]; split_ifs <;> simp
          · simp [hRA, hR1, hR2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hx.1 v]
    by_cases hvA : v ∈ A
    · have hv12 : v ∈ P₁ ∨ v ∈ P₂ := Finset.mem_union.mp (hunion ▸ hvA)
      rcases hv12 with hv1 | hv2
      · have hv2n : v ∉ P₂ := fun hv2 ↦ Finset.disjoint_left.mp hdisj hv1 hv2
        simp [hvA, hv1, hv2n]
      · have hv1n : v ∉ P₁ := fun hv1 ↦ Finset.disjoint_left.mp hdisj hv1 hv2
        simp [hvA, hv1n, hv2]
    · have hv1n : v ∉ P₁ := fun hv1 ↦ hvA (hunion ▸ Finset.mem_union_left P₂ hv1)
      have hv2n : v ∉ P₂ := fun hv2 ↦ hvA (hunion ▸ Finset.mem_union_right P₁ hv2)
      simp [hvA, hv1n, hv2n]
  have hx'_feas : IsLPMFeasible x' := by
    refine ⟨hx'_row, fun R ↦ ⟨hx'0 R, ?_⟩⟩
    rcases R.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · have hA_ne : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (hunion ▸ hP₁_ne.inl)
      have hx'emp : x' ∅ = x ∅ := by
        simp [x', hA_ne.symm, hP₁_ne.ne_empty.symm, hP₂_ne.ne_empty.symm]
      rw [hx'emp]; exact (hx.2 ∅).2
    · have hle : x' R ≤ ∑ T : Finset V, (if v ∈ T then x' T else 0) := by
        calc x' R = (if v ∈ R then x' R else 0) := by simp [hv]
          _ ≤ _ := Finset.single_le_sum
              (f := fun T : Finset V ↦ if v ∈ T then x' T else 0)
              (fun T _ ↦ by split_ifs <;> [exact hx'0 T; exact le_rfl])
              (Finset.mem_univ R)
      linarith [hx'_row v]
  have hobj_lt : lpmObj G D w ell lam x' < lpmObj G D w ell lam x := by
    simp only [lpmObj_def]
    have hsplit : ∀ R : Finset V, lruCost G D w ell lam R * x' R =
        lruCost G D w ell lam R * x R -
          (if R = A then lruCost G D w ell lam A * x A else 0) +
          (if R = P₁ then lruCost G D w ell lam P₁ * x A else 0) +
          (if R = P₂ then lruCost G D w ell lam P₂ * x A else 0) := fun R ↦ by
      dsimp only [x']
      by_cases hRA : R = A
      · simp [hRA, hP₁_neA.symm, hP₂_neA.symm]
      · by_cases hR1 : R = P₁
        · simp [hR1, hP₁_neA, hP₁₂]; ring
        · by_cases hR2 : R = P₂
          · simp [hR2, hP₂_neA, hP₁₂.symm]; ring
          · simp [hRA, hR1, hR2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    nlinarith
  have hsupp : lpmSupport x' ⊆ (lpmSupport x).erase A ∪ {P₁, P₂} := by
    intro R hR
    rw [mem_lpmSupport_iff] at hR
    simp only [x'] at hR
    by_cases hRA : R = A
    · subst hRA; simp at hR
    · by_cases hR1 : R = P₁
      · subst hR1; simp
      · by_cases hR2 : R = P₂
        · subst hR2; simp
        · simp only [hRA, hR1, hR2, ↓reduceIte, add_zero] at hR
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hRA, mem_lpmSupport_iff.mpr hR⟩)
  exact ⟨x', hx'_feas, by simp [x'], hsupp, hobj_lt⟩

/-- Given a feasible `LPM` solution `x` supporting an `IsLRUCycle` `Q : Fin n → Finset V`
such that at a `cycleSplitWeight`-minimizing index `i` the adjacent overlaps are disjoint
(`Disjoint (Q (cycPrev i) ∩ Q i) (Q i ∩ Q (cycNext i))`), splitting `Q i` additively into
`Q i ∩ Q (cycNext i)` and `Q i \ Q (cycNext i)` (or `cycPrev i`) yields a strictly cheaper
feasible `LPM` solution `x'` eliminating `Q i` from the support. -/
theorem exists_lpmObj_lt_of_isLRUCycle_disjoint_at {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (hadj : IsAdjacentEdgePrecedence G D) {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e)
    {ell : V → ℝ} (hell : ∀ v, 0 < ell v) {lam : Finset V → ℝ} (hlam : IsFailureRateFn lam)
    {x : Finset V → ℝ} (hx : IsLPMFeasible x) {n : ℕ} {Q : Fin n → Finset V}
    (hC : IsLRUCycle G Q) (hsupp : ∀ j : Fin n, Q j ∈ lpmSupport x)
    {i : Fin n} (hmin : ∀ j : Fin n, cycleSplitWeight G D w Q i ≤ cycleSplitWeight G D w Q j)
    (hdisj : Disjoint (Q (cycPrev i) ∩ Q i) (Q i ∩ Q (cycNext i))) :
    ∃ x' : Finset V → ℝ, IsLPMFeasible x' ∧ x' (Q i) = 0 ∧
      lpmObj G D w ell lam x' < lpmObj G D w ell lam x := by
  have hWi_prev : cycleSplitWeight G D w Q i ≤
      extraDisassemblyCost G D w (Q i ∩ Q (cycPrev i)) (Q (cycPrev i)) := by
    refine (hmin (cycPrev i)).trans ?_
    rw [cycleSplitWeight_def, cycNext_cycPrev, Finset.inter_comm (Q (cycPrev i)) (Q i)]
    exact min_le_left _ _
  have hWi_next : cycleSplitWeight G D w Q i ≤
      extraDisassemblyCost G D w (Q i ∩ Q (cycNext i)) (Q (cycNext i)) := by
    refine (hmin (cycNext i)).trans ?_
    rw [cycleSplitWeight_def, cycPrev_cycNext, Finset.inter_comm (Q (cycNext i)) (Q i)]
    exact min_le_right _ _
  have hQi_pos : 0 < x (Q i) := mem_lpmSupport_iff.mp (hsupp i)
  have hunion_split (A B : Finset V) : (A ∩ B) ∪ (A \ B) = A := by ext x; simp
  by_cases hdir :
      extraDisassemblyCost G D w (Q i ∩ Q (cycNext i)) (Q i) ≤
        extraDisassemblyCost G D w (Q i ∩ Q (cycPrev i)) (Q i)
  · have hW_eq : cycleSplitWeight G D w Q i =
        extraDisassemblyCost G D w (Q i ∩ Q (cycNext i)) (Q i) := by
      rw [cycleSplitWeight_def]; exact min_eq_left hdir
    have hlt := lruCost_split_lt hadj hw hell hlam (hC.inter_nonempty i)
      (hC.sdiff_next_part_nonempty i) hdisj (hW_eq ▸ hWi_prev) (hW_eq ▸ hWi_next)
    have hdisj_AB : Disjoint (Q i ∩ Q (cycNext i)) (Q i \ Q (cycNext i)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hne : Q i ∩ Q (cycNext i) ≠ Q i \ Q (cycNext i) := fun heq ↦ by
      obtain ⟨v, hv⟩ := hC.inter_nonempty i
      exact (Finset.mem_sdiff.mp (heq ▸ hv)).2 (Finset.mem_inter.mp hv).2
    obtain ⟨x', hx', hx'0, _, hobj⟩ := lpm_split_update hx (hC.inter_nonempty i)
      (hC.sdiff_next_part_nonempty i) (hC.inter_next_ne_self i) (hC.sdiff_next_ne_self i) hne
      hdisj_AB (hunion_split _ _) hQi_pos hlt
    exact ⟨x', hx', hx'0, hobj⟩
  · have hW_eq : cycleSplitWeight G D w Q i =
        extraDisassemblyCost G D w (Q i ∩ Q (cycPrev i)) (Q i) := by
      rw [cycleSplitWeight_def]; exact min_eq_right (le_of_not_ge hdir)
    have hlt := lruCost_split_lt hadj hw hell hlam (hC.inter_prev_nonempty i)
      (hC.sdiff_prev_part_nonempty i) (by simpa [Finset.inter_comm] using hdisj.symm)
      (hW_eq ▸ hWi_next) (hW_eq ▸ hWi_prev)
    have hdisj_AB : Disjoint (Q i ∩ Q (cycPrev i)) (Q i \ Q (cycPrev i)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hne : Q i ∩ Q (cycPrev i) ≠ Q i \ Q (cycPrev i) := fun heq ↦ by
      obtain ⟨v, hv⟩ := hC.inter_prev_nonempty i
      exact (Finset.mem_sdiff.mp (heq ▸ hv)).2 (Finset.mem_inter.mp hv).2
    obtain ⟨x', hx', hx'0, _, hobj⟩ := lpm_split_update hx (hC.inter_prev_nonempty i)
      (hC.sdiff_prev_part_nonempty i) (hC.inter_prev_ne_self i) (hC.sdiff_prev_ne_self i) hne
      hdisj_AB (hunion_split _ _) hQi_pos hlt
    exact ⟨x', hx', hx'0, hobj⟩

/-- An optimal solution `x` to `LPM` cannot contain in its support an `IsLRUCycle` `Q` whose
adjacent intersections satisfy `Disjoint (Q (cycPrev j) ∩ Q j) (Q j ∩ Q (cycNext j))` for all `j`.
-/
theorem no_disjoint_lruCycle_of_isLPMOptimal {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (hadj : IsAdjacentEdgePrecedence G D) {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e)
    {ell : V → ℝ} (hell : ∀ v, 0 < ell v) {lam : Finset V → ℝ} (hlam : IsFailureRateFn lam)
    {x : Finset V → ℝ} (hopt : IsLPMOptimal G D w ell lam x)
    {n : ℕ} {Q : Fin n → Finset V} (hC : IsLRUCycle G Q) (hsupp : ∀ j, Q j ∈ lpmSupport x)
    (hdisj : ∀ j : Fin n, Disjoint (Q (cycPrev j) ∩ Q j) (Q j ∩ Q (cycNext j))) : False := by
  have : Nonempty (Fin n) := ⟨⟨0, by have := hC.three_le; omega⟩⟩
  obtain ⟨i, -, hmin⟩ := Finset.exists_min_image Finset.univ (cycleSplitWeight G D w Q)
    Finset.univ_nonempty
  obtain ⟨x', hx', _, hlt⟩ := exists_lpmObj_lt_of_isLRUCycle_disjoint_at hadj hw hell hlam
    hopt.1 hC hsupp (fun j ↦ hmin j (Finset.mem_univ j)) (hdisj i)
  exact not_lt_of_ge (hopt.2 x' hx') hlt

end DecidableIntersectionCycle

end IntersectionCycle

end Papers.arxiv_2308_03388
