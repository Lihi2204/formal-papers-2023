module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Braida, Simon Martiel, Ioan Todinca,
   "Anti-crossings occurrence as exponentially closing gaps in Quantum Annealing",
   arXiv:2304.12872, https://arxiv.org/abs/2304.12872, DOI:
   https://doi.org/10.1103/PhysRevA.109.022415. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2304_12872.SpectralTransport

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.PrincipalRatio
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Appendix B.1 (`d = 2`): Even Cycles, Triangular Grids, and the `C_12` Boundary Note

This module formalizes Appendix B.1 of Braida–Martiel–Todinca
(`arXiv:2304.12872`): for every finite connected `2`-regular bipartite graph `G` (an even cycle
`C_n`, `n ≥ 4`), the local-minima graph `G_loc` is isomorphic to the triangular grid `T_{n - 1}`,
has `n(n - 1)/2` vertices, `d_avg = 4(n - 2)/n`, `d_max = 4` (`n ≥ 6`), `n - 1` neighbors of the
ground state, and `λ₀(G_loc) < 4 = n · α_T`.

We also prove a counterexample (`cycleGraph_twelve_lambdaLoc_gt_n_sub_one_alphaT`)
showing that on the symmetry-broken `(n - 1)`-qubit system of `C_12`,
`λ₀(G_loc) ≥ 594880 / 161733 > 11 / 3 = (12 - 1) · α_T`.

## Main definitions

* `Papers.arxiv_2304_12872.TriVert`, `Papers.arxiv_2304_12872.triangularGrid`: triangular grid
  `T_m` on `{(a, b) | 0 ≤ a ≤ b < m}`.
* `Papers.arxiv_2304_12872.cycleIntervalConfig`: interval MaxCut configurations on `C_n`.

## Main results

* `Papers.arxiv_2304_12872.adjSpectralRadius_triangularGrid_lt_four`: `ρ(T_m) < 4` for `m ≥ 3`.
* `Papers.arxiv_2304_12872.firstExcitedGap_cycleGraph_of_even`: `ΔH₁(C_n) = 2` for even `n ≥ 4`.
* `Papers.arxiv_2304_12872.maxCutLocGraphCycleGraphIsoTriangularGrid`:
  `G_loc(C_n) ≃g T_{n - 1}`.
* `Papers.arxiv_2304_12872.appendixB1_cycleGraph_loc_stats`: complete Appendix B.1 statistics.
* `Papers.arxiv_2304_12872.case_regular_two_no_ac`: `λ₀(G_loc) < 4 = n · α_T` for every finite
  connected `2`-regular bipartite graph.
* `Papers.arxiv_2304_12872.cycleGraph_twelve_lambdaLoc_gt_n_sub_one_alphaT` and
  `Papers.arxiv_2304_12872.cycleGraph_twelve_fixed_crossing_ac`: explicit Rayleigh
  witness on `C_12` for `(12 - 1) · α_T < λ₀(G_loc)` and the resulting `(12 - 1)`-qubit
  anti-crossing chain `0 < s_dl < s_dg < s_lg < 1`.
-/

public section

open Finset SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2304_12872

section TriangularGrid

/-- Vertex `(left, right)` of the triangular grid `T_m` with `0 ≤ left ≤ right < m`. -/
@[ext]
structure TriVert (m : ℕ) where
  /-- Left endpoint index (`0 ≤ left ≤ right < m`). -/
  left : Fin m
  /-- Right endpoint index (`0 ≤ left ≤ right < m`). -/
  right : Fin m
  /-- Endpoint ordering `left ≤ right`. -/
  le : left ≤ right
  deriving DecidableEq

/-- Equivalence between `TriVert m` and `Σ b : Fin m, Fin (b.1 + 1)`. -/
def triVertEquivSigma (m : ℕ) : TriVert m ≃ Σ b : Fin m, Fin (b.1 + 1) where
  toFun p := ⟨p.right, ⟨p.left.1, Nat.lt_succ_of_le p.le⟩⟩
  invFun s := ⟨⟨s.2.1, lt_of_lt_of_le s.2.2 (Nat.succ_le_of_lt s.1.2)⟩, s.1,
    Nat.le_of_lt_succ s.2.2⟩
  left_inv p := by ext <;> rfl
  right_inv s := by cases s; rfl

instance instFintypeTriVert (m : ℕ) : Fintype (TriVert m) :=
  Fintype.ofEquiv (Σ b : Fin m, Fin (b.1 + 1)) (triVertEquivSigma m).symm

/-- Cardinality of `TriVert m`: `m * (m + 1) / 2`. -/
theorem card_triVert (m : ℕ) : Fintype.card (TriVert m) = m * (m + 1) / 2 := by
  rw [Fintype.card_congr (triVertEquivSigma m), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h2 : ∀ k : ℕ, 2 * ∑ i : Fin k, (i.1 + 1) = k * (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  have := h2 m
  omega

/-- The triangular grid graph `T_m` on `TriVert m`, where two vertices are adjacent iff they share
one coordinate and differ by `1` in the other. -/
def triangularGrid (m : ℕ) : SimpleGraph (TriVert m) where
  Adj p q :=
    (p.left = q.left ∧ (p.right.1 + 1 = q.right.1 ∨ q.right.1 + 1 = p.right.1)) ∨
    (p.right = q.right ∧ (p.left.1 + 1 = q.left.1 ∨ q.left.1 + 1 = p.left.1))
  symm := ⟨by
    rintro p q (⟨hl, hr⟩ | ⟨hr, hl⟩)
    · exact Or.inl ⟨hl.symm, hr.symm⟩
    · exact Or.inr ⟨hr.symm, hl.symm⟩⟩
  loopless := ⟨by
    intro p h
    rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩

/-- Semantic adjacency characterization of `triangularGrid m`. -/
theorem triangularGrid_adj {m : ℕ} {p q : TriVert m} :
    (triangularGrid m).Adj p q ↔
      (p.left = q.left ∧ (p.right.1 + 1 = q.right.1 ∨ q.right.1 + 1 = p.right.1)) ∨
      (p.right = q.right ∧ (p.left.1 + 1 = q.left.1 ∨ q.left.1 + 1 = p.left.1)) := by rfl

instance instDecidableRelTriangularGrid (m : ℕ) : DecidableRel (triangularGrid m).Adj :=
  fun p q ↦ by
    rw [triangularGrid_adj]
    infer_instance

/-- Sum of any function over the neighbors of `p : TriVert m` in `triangularGrid m` decomposes into
at most four explicit coordinate-step neighbors. -/
theorem sum_neighborFinset_triangularGrid {m : ℕ} {M : Type*} [AddCommMonoid M]
    (p : TriVert m) (f : TriVert m → M) :
    ∑ q ∈ (triangularGrid m).neighborFinset p, f q =
      (if h : 0 < p.left.1 then
        f ⟨⟨p.left.1 - 1, by omega⟩, p.right,
          by have := p.le; change p.left.1 - 1 ≤ p.right.1; omega⟩
      else 0) +
      (if h : p.left.1 < p.right.1 then
        f ⟨⟨p.left.1 + 1, by have := p.right.2; omega⟩, p.right,
          by change p.left.1 + 1 ≤ p.right.1; omega⟩
      else 0) +
      (if h : p.left.1 < p.right.1 then
        f ⟨p.left, ⟨p.right.1 - 1, by omega⟩, by change p.left.1 ≤ p.right.1 - 1; omega⟩
      else 0) +
      (if h : p.right.1 + 1 < m then
        f ⟨p.left, ⟨p.right.1 + 1, h⟩,
          by have := p.le; change p.left.1 ≤ p.right.1 + 1; omega⟩
      else 0) := by
  let s₁ : Finset (TriVert m) :=
    if h : 0 < p.left.1 then
      {⟨⟨p.left.1 - 1, by omega⟩, p.right,
        by have := p.le; change p.left.1 - 1 ≤ p.right.1; omega⟩}
    else ∅
  let s₂ : Finset (TriVert m) :=
    if h : p.left.1 < p.right.1 then
      {⟨⟨p.left.1 + 1, by have := p.right.2; omega⟩, p.right,
        by change p.left.1 + 1 ≤ p.right.1; omega⟩}
    else ∅
  let s₃ : Finset (TriVert m) :=
    if h : p.left.1 < p.right.1 then
      {⟨p.left, ⟨p.right.1 - 1, by omega⟩, by change p.left.1 ≤ p.right.1 - 1; omega⟩}
    else ∅
  let s₄ : Finset (TriVert m) :=
    if h : p.right.1 + 1 < m then
      {⟨p.left, ⟨p.right.1 + 1, h⟩,
        by have := p.le; change p.left.1 ≤ p.right.1 + 1; omega⟩}
    else ∅
  have hmem_s₁ : ∀ q, q ∈ s₁ ↔ q.right = p.right ∧ q.left.1 + 1 = p.left.1 := by
    intro q
    by_cases h : 0 < p.left.1
    · simp only [s₁, h, ↓reduceDIte, mem_singleton, TriVert.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨hl, hr⟩; exact ⟨hr, by omega⟩
      · rintro ⟨hr, hl⟩; exact ⟨by omega, hr⟩
    · simp only [s₁, h, ↓reduceDIte, notMem_empty, false_iff]
      rintro ⟨_, hl⟩; omega
  have hmem_s₂ : ∀ q, q ∈ s₂ ↔ q.right = p.right ∧ p.left.1 + 1 = q.left.1 := by
    intro q
    by_cases h : p.left.1 < p.right.1
    · simp only [s₂, h, ↓reduceDIte, mem_singleton, TriVert.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨hl, hr⟩; exact ⟨hr, by omega⟩
      · rintro ⟨hr, hl⟩; exact ⟨by omega, hr⟩
    · simp only [s₂, h, ↓reduceDIte, notMem_empty, false_iff]
      rintro ⟨hr, hl⟩
      have hqle : q.left.1 ≤ q.right.1 := q.le
      have : q.right.1 = p.right.1 := congrArg Fin.val hr
      omega
  have hmem_s₃ : ∀ q, q ∈ s₃ ↔ q.left = p.left ∧ q.right.1 + 1 = p.right.1 := by
    intro q
    by_cases h : p.left.1 < p.right.1
    · simp only [s₃, h, ↓reduceDIte, mem_singleton, TriVert.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨hl, hr⟩; exact ⟨hl, by omega⟩
      · rintro ⟨hl, hr⟩; exact ⟨hl, by omega⟩
    · simp only [s₃, h, ↓reduceDIte, notMem_empty, false_iff]
      rintro ⟨hl, hr⟩
      have hqle : q.left.1 ≤ q.right.1 := q.le
      have : q.left.1 = p.left.1 := congrArg Fin.val hl
      omega
  have hmem_s₄ : ∀ q, q ∈ s₄ ↔ q.left = p.left ∧ p.right.1 + 1 = q.right.1 := by
    intro q
    by_cases h : p.right.1 + 1 < m
    · simp only [s₄, h, ↓reduceDIte, mem_singleton, TriVert.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨hl, hr⟩; exact ⟨hl, by omega⟩
      · rintro ⟨hl, hr⟩; exact ⟨hl, by omega⟩
    · simp only [s₄, h, ↓reduceDIte, notMem_empty, false_iff]
      rintro ⟨_, hr⟩
      have := q.right.2
      omega
  have hnb_eq : (triangularGrid m).neighborFinset p = ((s₁ ∪ s₂) ∪ s₃) ∪ s₄ := by
    ext q
    simp only [mem_neighborFinset, triangularGrid_adj, mem_union, hmem_s₁, hmem_s₂, hmem_s₃,
      hmem_s₄, eq_comm]
    tauto
  have hd12 : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have := (hmem_s₁ q).mp h1; have := (hmem_s₂ q).mp h2; omega
  have hd12_3 : Disjoint (s₁ ∪ s₂) s₃ := Finset.disjoint_left.mpr fun q h12 h3 ↦ by
    have h3' := (hmem_s₃ q).mp h3
    have hl : q.left.1 = p.left.1 := congrArg Fin.val h3'.1
    rcases mem_union.mp h12 with h1 | h2
    · have := (hmem_s₁ q).mp h1; omega
    · have := (hmem_s₂ q).mp h2; omega
  have hd123_4 : Disjoint ((s₁ ∪ s₂) ∪ s₃) s₄ := Finset.disjoint_left.mpr fun q h123 h4 ↦ by
    have h4' := (hmem_s₄ q).mp h4
    have hl : q.left.1 = p.left.1 := congrArg Fin.val h4'.1
    rcases mem_union.mp h123 with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · have := (hmem_s₁ q).mp h1; omega
      · have := (hmem_s₂ q).mp h2; omega
    · have := (hmem_s₃ q).mp h3; omega
  rw [hnb_eq, Finset.sum_union hd123_4, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hs1 : ∑ q ∈ s₁, f q = if h : 0 < p.left.1 then
      f ⟨⟨p.left.1 - 1, by omega⟩, p.right,
        by have := p.le; change p.left.1 - 1 ≤ p.right.1; omega⟩
      else 0 := by by_cases h : 0 < p.left.1 <;> simp [s₁, h]
  have hs2 : ∑ q ∈ s₂, f q = if h : p.left.1 < p.right.1 then
      f ⟨⟨p.left.1 + 1, by have := p.right.2; omega⟩, p.right,
        by change p.left.1 + 1 ≤ p.right.1; omega⟩
      else 0 := by by_cases h : p.left.1 < p.right.1 <;> simp [s₂, h]
  have hs3 : ∑ q ∈ s₃, f q = if h : p.left.1 < p.right.1 then
      f ⟨p.left, ⟨p.right.1 - 1, by omega⟩, by change p.left.1 ≤ p.right.1 - 1; omega⟩
      else 0 := by by_cases h : p.left.1 < p.right.1 <;> simp [s₃, h]
  have hs4 : ∑ q ∈ s₄, f q = if h : p.right.1 + 1 < m then
      f ⟨p.left, ⟨p.right.1 + 1, h⟩,
        by have := p.le; change p.left.1 ≤ p.right.1 + 1; omega⟩
      else 0 := by by_cases h : p.right.1 + 1 < m <;> simp [s₄, h]
  rw [hs1, hs2, hs3, hs4]

/-- Exact vertex degree in `triangularGrid m`. -/
theorem degree_triangularGrid {m : ℕ} (p : TriVert m) :
    (triangularGrid m).degree p =
      (if 0 < p.left.1 then 1 else 0) +
      (if p.left.1 < p.right.1 then 1 else 0) +
      (if p.left.1 < p.right.1 then 1 else 0) +
      (if p.right.1 + 1 < m then 1 else 0) := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
  simpa using sum_neighborFinset_triangularGrid p (fun _ ↦ (1 : ℕ))

/-- Every vertex of `triangularGrid m` has degree at most `4`. -/
theorem maxDegree_triangularGrid_le_four (m : ℕ) :
    (triangularGrid m).maxDegree ≤ 4 := by
  apply maxDegree_le_of_forall_degree_le
  intro p
  rw [degree_triangularGrid]
  split_ifs <;> omega

/-- For `5 ≤ m`, `triangularGrid m` has maximum degree exactly `4` (attained at `(1, 3)`). -/
theorem maxDegree_triangularGrid_eq_four {m : ℕ} (hm : 5 ≤ m) :
    (triangularGrid m).maxDegree = 4 := by
  apply le_antisymm (maxDegree_triangularGrid_le_four m)
  let p : TriVert m := ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by change 1 ≤ 3; omega⟩
  have hp : (triangularGrid m).degree p = 4 := by
    rw [degree_triangularGrid]
    change (if 0 < 1 then 1 else 0) + (if 1 < 3 then 1 else 0) +
      (if 1 < 3 then 1 else 0) + (if 3 + 1 < m then 1 else 0) = 4
    have : 3 + 1 < m := by omega
    simp [this]
  rw [← hp]
  exact (triangularGrid m).degree_le_maxDegree p

/-- Sum of degrees in `triangularGrid m`: `2 * m * (m - 1)`. -/
theorem sum_degree_triangularGrid (m : ℕ) :
    ∑ p : TriVert m, (triangularGrid m).degree p = 2 * m * (m - 1) := by
  have h1 : (Finset.univ.filter fun p : TriVert m ↦ 0 < p.left.1).card =
      m * (m - 1) / 2 := by
    cases m with
    | zero =>
      simp only [zero_mul, Nat.zero_div, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _; exact p.left.elim0
    | succ m =>
      have hbij : (Finset.univ.filter fun p : TriVert (m + 1) ↦ 0 < p.left.1).card =
          Fintype.card (TriVert m) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun p hp ↦
            ⟨⟨p.left.1 - 1, by have h0 := (mem_filter.mp hp).2; have := p.left.2; omega⟩,
             ⟨p.right.1 - 1, by
                have h0 := (mem_filter.mp hp).2
                have hle : p.left.1 ≤ p.right.1 := p.le
                have := p.right.2; omega⟩,
             by have hle : p.left.1 ≤ p.right.1 := p.le
                change p.left.1 - 1 ≤ p.right.1 - 1; omega⟩)
          ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1' : 0 < p₁.left.1 := (mem_filter.mp hp₁).2
          have h2' : 0 < p₂.left.1 := (mem_filter.mp hp₂).2
          have hl : p₁.left.1 - 1 = p₂.left.1 - 1 := congrArg (fun x : TriVert m ↦ x.left.1) heq
          have hr : p₁.right.1 - 1 = p₂.right.1 - 1 := congrArg (fun x : TriVert m ↦ x.right.1) heq
          have hle1 : p₁.left.1 ≤ p₁.right.1 := p₁.le
          have hle2 : p₂.left.1 ≤ p₂.right.1 := p₂.le
          ext <;> omega
        · intro q _
          refine ⟨⟨⟨q.left.1 + 1, by omega⟩, ⟨q.right.1 + 1, by omega⟩,
            by have hle : q.left.1 ≤ q.right.1 := q.le; change q.left.1 + 1 ≤ q.right.1 + 1; omega⟩,
            mem_filter.mpr ⟨mem_univ _, by change 0 < q.left.1 + 1; omega⟩, ?_⟩
          ext <;> simp
      rw [hbij, card_triVert, Nat.add_sub_cancel, mul_comm]
  have h2 : (Finset.univ.filter fun p : TriVert m ↦ p.left.1 < p.right.1).card =
      m * (m - 1) / 2 := by
    cases m with
    | zero =>
      simp only [zero_mul, Nat.zero_div, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _; exact p.left.elim0
    | succ m =>
      have hbij : (Finset.univ.filter fun p : TriVert (m + 1) ↦ p.left.1 < p.right.1).card =
          Fintype.card (TriVert m) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun p hp ↦ ⟨⟨p.left.1, by have := (mem_filter.mp hp).2; have := p.right.2; omega⟩,
            ⟨p.right.1 - 1, by have := (mem_filter.mp hp).2; have := p.right.2; omega⟩,
            by have := (mem_filter.mp hp).2; change p.left.1 ≤ p.right.1 - 1; omega⟩) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1' : p₁.left.1 < p₁.right.1 := (mem_filter.mp hp₁).2
          have h2' : p₂.left.1 < p₂.right.1 := (mem_filter.mp hp₂).2
          have hl : p₁.left.1 = p₂.left.1 := congrArg (fun x : TriVert m ↦ x.left.1) heq
          have hr : p₁.right.1 - 1 = p₂.right.1 - 1 := congrArg (fun x : TriVert m ↦ x.right.1) heq
          ext <;> omega
        · intro q _
          refine ⟨⟨⟨q.left.1, by omega⟩, ⟨q.right.1 + 1, by omega⟩,
            by have hle : q.left.1 ≤ q.right.1 := q.le; change q.left.1 ≤ q.right.1 + 1; omega⟩,
            mem_filter.mpr ⟨mem_univ _,
              by have hle : q.left.1 ≤ q.right.1 := q.le; change q.left.1 < q.right.1 + 1; omega⟩,
            ?_⟩
          ext <;> simp
      rw [hbij, card_triVert, Nat.add_sub_cancel, mul_comm]
  have h3 : (Finset.univ.filter fun p : TriVert m ↦ p.right.1 + 1 < m).card =
      m * (m - 1) / 2 := by
    cases m with
    | zero =>
      simp only [zero_mul, Nat.zero_div, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _; exact p.left.elim0
    | succ m =>
      have hbij : (Finset.univ.filter fun p : TriVert (m + 1) ↦ p.right.1 + 1 < m + 1).card =
          Fintype.card (TriVert m) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun p hp ↦
            ⟨⟨p.left.1, by
                have hle : p.left.1 ≤ p.right.1 := p.le
                have := (mem_filter.mp hp).2; omega⟩,
             ⟨p.right.1, by have := (mem_filter.mp hp).2; omega⟩, p.le⟩) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro p₁ _ p₂ _ heq
          have hl : p₁.left.1 = p₂.left.1 := congrArg (fun x : TriVert m ↦ x.left.1) heq
          have hr : p₁.right.1 = p₂.right.1 := congrArg (fun x : TriVert m ↦ x.right.1) heq
          ext <;> omega
        · intro q _
          refine ⟨⟨⟨q.left.1, by omega⟩, ⟨q.right.1, by omega⟩, q.le⟩,
            mem_filter.mpr ⟨mem_univ _, by have := q.right.2; change q.right.1 + 1 < m + 1; omega⟩,
            ?_⟩
          ext <;> simp
      rw [hbij, card_triVert, Nat.add_sub_cancel, mul_comm]
  simp_rw [degree_triangularGrid, Finset.sum_add_distrib, ← Finset.card_filter]
  rw [h1, h2, h3]
  have hdvd : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · exact ⟨(2 * r + 1) * r, by rw [Nat.add_sub_cancel]; ring⟩
  obtain ⟨q, hq⟩ := hdvd
  rw [mul_assoc, hq]
  omega

/-- For `1 ≤ m`, `triangularGrid m` is connected. -/
theorem connected_triangularGrid {m : ℕ} (hm : 1 ≤ m) :
    (triangularGrid m).Connected := by
  let origin : TriVert m := ⟨⟨0, hm⟩, ⟨0, hm⟩, le_rfl⟩
  have hreach_origin : ∀ p : TriVert m, (triangularGrid m).Reachable p origin := by
    have hleft_zero : ∀ (k : ℕ) (p : TriVert m), p.left.1 = k →
        (triangularGrid m).Reachable p ⟨⟨0, hm⟩, p.right, Nat.zero_le _⟩ := by
      intro k
      induction k with
      | zero =>
        intro p hp
        have : p = ⟨⟨0, hm⟩, p.right, Nat.zero_le _⟩ := by
          apply TriVert.ext
          · exact Fin.ext hp
          · rfl
        rw [this]
      | succ k ih =>
        intro p hp
        let q : TriVert m := ⟨⟨k, by omega⟩, p.right,
          by have hle : p.left.1 ≤ p.right.1 := p.le; change k ≤ p.right.1; omega⟩
        have hadj : (triangularGrid m).Adj p q :=
          Or.inr ⟨rfl, Or.inr (by change k + 1 = p.left.1; omega)⟩
        exact hadj.reachable.trans (ih q rfl)
    have hright_zero : ∀ (k : ℕ) (hk : k < m),
        (triangularGrid m).Reachable ⟨⟨0, hm⟩, ⟨k, hk⟩, Nat.zero_le _⟩ origin := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ih =>
        intro hk
        let q : TriVert m := ⟨⟨0, hm⟩, ⟨k, by omega⟩, Nat.zero_le _⟩
        have hadj : (triangularGrid m).Adj ⟨⟨0, hm⟩, ⟨k + 1, hk⟩, Nat.zero_le _⟩ q :=
          Or.inl ⟨rfl, Or.inr rfl⟩
        exact hadj.reachable.trans (ih (by omega))
    intro p
    exact (hleft_zero p.left.1 p rfl).trans (hright_zero p.right.1 p.right.2)
  exact
    { preconnected := fun p q ↦ (hreach_origin p).trans (hreach_origin q).symm
      nonempty := ⟨origin⟩ }

/-- For every `m ≥ 3`, the adjacency spectral radius of `triangularGrid m` is strictly less than
`4` (Appendix B.1, L526). -/
theorem adjSpectralRadius_triangularGrid_lt_four {m : ℕ} (hm : 3 ≤ m) :
    (triangularGrid m).adjSpectralRadius < 4 := by
  have hle_max : (triangularGrid m).adjSpectralRadius ≤ ((triangularGrid m).maxDegree : ℝ) :=
    adjSpectralRadius_le_maxDegree (triangularGrid m)
  have hmax_le4 : (triangularGrid m).maxDegree ≤ 4 := maxDegree_triangularGrid_le_four m
  by_cases hmax4 : (triangularGrid m).maxDegree = 4
  · have hconn := connected_triangularGrid (m := m) (by omega)
    have hne : (triangularGrid m).adjSpectralRadius ≠ 4 := by
      intro heq
      rw [← show ((triangularGrid m).maxDegree : ℝ) = 4 by exact_mod_cast hmax4] at heq
      obtain ⟨d, hd⟩ := hconn.adjSpectralRadius_eq_maxDegree_iff_isRegular.mp heq
      have h0 : (triangularGrid m).degree ⟨⟨0, by omega⟩, ⟨0, by omega⟩, le_rfl⟩ = 1 := by
        rw [degree_triangularGrid]
        change (if 0 < 0 then 1 else 0) + (if 0 < 0 then 1 else 0) +
          (if 0 < 0 then 1 else 0) + (if 0 + 1 < m then 1 else 0) = 1
        have : 1 < m := by omega
        simp [this]
      have hmid : (triangularGrid m).degree ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
          by change 0 ≤ 1; omega⟩ = 3 := by
        rw [degree_triangularGrid]
        change (if 0 < 0 then 1 else 0) + (if 0 < 1 then 1 else 0) +
          (if 0 < 1 then 1 else 0) + (if 1 + 1 < m then 1 else 0) = 3
        have : 2 < m := by omega
        simp [this]
      have h1 := hd ⟨⟨0, by omega⟩, ⟨0, by omega⟩, le_rfl⟩
      have h2 := hd ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by change 0 ≤ 1; omega⟩
      omega
    have hle4 : (triangularGrid m).adjSpectralRadius ≤ 4 := by
      rw [hmax4] at hle_max; simpa using hle_max
    exact lt_of_le_of_ne hle4 hne
  · have hlt4 : ((triangularGrid m).maxDegree : ℝ) < 4 := by
      exact_mod_cast (show (triangularGrid m).maxDegree < 4 by omega)
    linarith

end TriangularGrid

section EvenCycles

/-- Helper: in `cycleGraph n` (`4 ≤ n`, `Even n`), `uncutCard` equals the number of transition
indices `i : Fin n` where `z i ≠ z (i + 1)` with `z i = xor (x i) (decide (Odd i.1))`. -/
private lemma uncutCard_cycleGraph_eq_card_transitions {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (heven : Even n) (x : Fin n → Bool) :
    uncutCard (cycleGraph n) x =
      (Finset.univ.filter fun i : Fin n ↦
        xor (x i) (decide (Odd i.1)) ≠ xor (x (i + 1)) (decide (Odd (i + 1).1))).card := by
  classical
  have hval_one : (1 : Fin n).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have halt_adj : ∀ i : Fin n, decide (Odd i.1) ≠ decide (Odd (i + 1).1) := by
    intro i
    by_cases hi : i.1 + 1 < n
    · have hval : (i + 1 : Fin n).1 = i.1 + 1 := by
        rw [Fin.val_add, hval_one, Nat.mod_eq_of_lt hi]
      rw [hval]
      simp only [ne_eq, decide_eq_decide]
      rw [Nat.odd_add_one]
      exact fun h ↦ by tauto
    · have hi_eq : i.1 = n - 1 := by omega
      have hval : (i + 1 : Fin n).1 = 0 := by
        rw [Fin.val_add, hval_one, show i.1 + 1 = n by omega, Nat.mod_self]
      rw [hval, hi_eq]
      obtain ⟨m, rfl⟩ := heven
      have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
      simp [hodd]
  have hne_iff : ∀ i : Fin n,
      x i = x (i + 1) ↔
        xor (x i) (decide (Odd i.1)) ≠ xor (x (i + 1)) (decide (Odd (i + 1).1)) := by
    intro i
    have h := halt_adj i
    cases hx1 : x i <;> cases hx2 : x (i + 1) <;>
      cases ha1 : decide (Odd i.1) <;> cases ha2 : decide (Odd (i + 1).1) <;> simp_all
  have hadj_succ : ∀ i : Fin n, (cycleGraph n).Adj i (i + 1) := by
    intro i
    rw [cycleGraph_adj']
    right
    rw [add_sub_cancel_left]
    exact hval_one
  rw [uncutCard_eq]
  refine (Finset.card_bij (fun i _ ↦ s(i, i + 1)) ?_ ?_ ?_).symm
  · intro i hi
    rw [mem_filter] at hi
    rw [mem_uncutEdges_iff, mem_edgeFinset]
    exact ⟨hadj_succ i, (isCutEdge_eq_false_iff x i (i + 1)).mpr ((hne_iff i).mpr hi.2)⟩
  · intro i _ j _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact h
    · exfalso
      have h' : i + ((1 : Fin n) + 1) = i + 0 := by
        rw [← add_assoc, h2, ← h1, add_zero]
      have h2' : (1 : Fin n) + 1 = 0 := add_left_cancel h'
      have hval := congrArg Fin.val h2'
      rw [Fin.val_add, hval_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
      omega
  · intro e he
    rw [mem_uncutEdges_iff, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (cycleGraph n).Adj u v := he.1
      have hcut : x u = x v := (isCutEdge_eq_false_iff x u v).mp he.2
      rw [cycleGraph_adj'] at hadj
      rcases hadj with h | h
      · have huv : u = v + 1 := by
          rw [add_comm]
          exact eq_add_of_sub_eq (Fin.ext (by rw [h, hval_one]))
        refine ⟨v, mem_filter.mpr ⟨mem_univ _, (hne_iff v).mp (by rw [← huv]; exact hcut.symm)⟩, ?_⟩
        rw [huv, Sym2.eq_swap]
      · have hvu : v = u + 1 := by
          rw [add_comm]
          exact eq_add_of_sub_eq (Fin.ext (by rw [h, hval_one]))
        refine ⟨u, mem_filter.mpr ⟨mem_univ _, (hne_iff u).mp (by rw [← hvu]; exact hcut)⟩, ?_⟩
        rw [hvu]

/-- For any Boolean function `z : Fin n → Bool` (`[NeZero n]`), the number of cyclic transitions
`z i ≠ z (i + 1)` is even. -/
private lemma even_card_transitions {n : ℕ} [NeZero n] (z : Fin n → Bool) :
    Even (Finset.univ.filter fun i : Fin n ↦ z i ≠ z (i + 1)).card := by
  have hup_down :
      (Finset.univ.filter fun i : Fin n ↦ z i = false ∧ z (i + 1) = true).card =
      (Finset.univ.filter fun i : Fin n ↦ z i = true ∧ z (i + 1) = false).card := by
    have hsum : ∑ i : Fin n, ((if z (i + 1) then (1 : ℤ) else 0) - (if z i then 1 else 0)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hshift : ∑ i : Fin n, (if z (i + 1) then (1 : ℤ) else 0) =
          ∑ i : Fin n, (if z i then (1 : ℤ) else 0) :=
        Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ fun _ ↦ rfl
      linarith
    have hterm : ∀ i : Fin n,
        (if z (i + 1) then (1 : ℤ) else 0) - (if z i then 1 else 0) =
          (if z i = false ∧ z (i + 1) = true then (1 : ℤ) else 0) -
          (if z i = true ∧ z (i + 1) = false then (1 : ℤ) else 0) := by
      intro i
      cases z i <;> cases z (i + 1) <;> simp
    have h1 : (∑ i : Fin n, (if z i = false ∧ z (i + 1) = true then (1 : ℤ) else 0)) =
        ((Finset.univ.filter fun i : Fin n ↦ z i = false ∧ z (i + 1) = true).card : ℤ) := by
      rw [Finset.sum_boole]
    have h2 : (∑ i : Fin n, (if z i = true ∧ z (i + 1) = false then (1 : ℤ) else 0)) =
        ((Finset.univ.filter fun i : Fin n ↦ z i = true ∧ z (i + 1) = false).card : ℤ) := by
      rw [Finset.sum_boole]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, h1, h2] at hsum
    exact Nat.cast_injective (R := ℤ) (by linarith)
  have hpart : (Finset.univ.filter fun i : Fin n ↦ z i ≠ z (i + 1)) =
      (Finset.univ.filter fun i : Fin n ↦ z i = false ∧ z (i + 1) = true) ∪
      (Finset.univ.filter fun i : Fin n ↦ z i = true ∧ z (i + 1) = false) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    cases z i <;> cases z (i + 1) <;> simp
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n ↦ z i = false ∧ z (i + 1) = true)
      (Finset.univ.filter fun i : Fin n ↦ z i = true ∧ z (i + 1) = false) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; simp_all
  rw [hpart, Finset.card_union_of_disjoint hdisj, hup_down]
  exact ⟨_, rfl⟩

/-- For every even cycle `cycleGraph n` (`4 ≤ n`, `Even n`), the first excited gap is `2`. -/
theorem firstExcitedGap_cycleGraph_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    firstExcitedGap (cycleGraph n) = 2 := by
  have hbip : (cycleGraph n).IsBipartite := IsBipartite.cycleGraph_of_even heven
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hdeg : (cycleGraph (m + 3)).degree 0 = 2 := cycleGraph_degree_three_le
  have hle : firstExcitedGap (cycleGraph (m + 3)) ≤ 2 := by
    rw [← hdeg]
    exact firstExcitedGap_le_degree_of_bipartite hbip (by omega)
  have hE : 0 < (cycleGraph (m + 3)).edgeFinset.card := by
    have h2E := two_mul_card_edges_of_regular (G := cycleGraph (m + 3)) (d := 2)
      (fun _ ↦ cycleGraph_degree_three_le)
    simp only [Fintype.card_fin] at h2E
    omega
  obtain ⟨x, hx⟩ := exists_uncutCard_eq_firstExcitedGap hE
  have hpos : 0 < firstExcitedGap (cycleGraph (m + 3)) := firstExcitedGap_pos hE
  have hev : Even (uncutCard (cycleGraph (m + 3)) x) := by
    rw [uncutCard_cycleGraph_eq_card_transitions hn heven x]
    exact even_card_transitions _
  rw [hx] at hev
  obtain ⟨k, hk⟩ := hev
  omega

/-- Interval configuration on `Fin n` (`4 ≤ n`) associated to a triangular-grid vertex
`p : TriVert (n - 1)`, pinning `0 ↦ false` and flipping `alt` on `[p.left + 1, p.right + 1]`. -/
def cycleIntervalConfig {n : ℕ} (hn : 4 ≤ n) (p : TriVert (n - 1)) :
    FixedConfig (⟨0, by omega⟩ : Fin n) :=
  fun w ↦ xor (decide (p.left.1 + 1 ≤ w.1.1 ∧ w.1.1 ≤ p.right.1 + 1)) (decide (Odd w.1.1))

/-- **Appendix B.1 graph isomorphism**: for every even cycle `cycleGraph n` (`4 ≤ n`, `Even n`)
with vertex `0` pinned, `maxCutLocGraph (cycleGraph n) 0` is isomorphic to `triangularGrid (n - 1)`.
-/
noncomputable def maxCutLocGraphCycleGraphIsoTriangularGrid {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n) :
    maxCutLocGraph (cycleGraph n) ⟨0, by omega⟩ ≃g triangularGrid (n - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hval_one : (1 : Fin n).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  let v₀ : Fin n := ⟨0, by omega⟩
  have hgap : firstExcitedGap (cycleGraph n) = 2 := firstExcitedGap_cycleGraph_of_even hn heven
  let zOf : FixedConfig v₀ → Fin n → Bool := fun y i ↦
    xor (extendFixed v₀ y i) (decide (Odd i.1))
  have hzOf_zero : ∀ y : FixedConfig v₀, zOf y v₀ = false := by
    intro y
    dsimp only [zOf]
    rw [extendFixed_self]
    simp [v₀, Nat.not_odd_zero]
  have hzOf_interval : ∀ p : TriVert (n - 1), ∀ i : Fin n,
      zOf (cycleIntervalConfig hn p) i = decide (p.left.1 + 1 ≤ i.1 ∧ i.1 ≤ p.right.1 + 1) := by
    intro p i
    by_cases hi : i = v₀
    · subst hi
      rw [hzOf_zero]
      simp [v₀]
    · simp only [zOf, extendFixed_of_ne v₀ _ hi, cycleIntervalConfig]
      cases decide (p.left.1 + 1 ≤ i.1 ∧ i.1 ≤ p.right.1 + 1) <;>
        cases decide (Odd i.1) <;> rfl
  have htrans_interval : ∀ p : TriVert (n - 1),
      (Finset.univ.filter fun i : Fin n ↦
        zOf (cycleIntervalConfig hn p) i ≠ zOf (cycleIntervalConfig hn p) (i + 1)) =
      {⟨p.left.1, by have := p.left.2; omega⟩, ⟨p.right.1 + 1, by have := p.right.2; omega⟩} := by
    intro p
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hzOf_interval p,
      Fin.ext_iff]
    have hle : p.left.1 ≤ p.right.1 := p.le
    have hr_lt : p.right.1 < n - 1 := p.right.2
    by_cases hi : i.1 + 1 < n
    · have hval : (i + 1 : Fin n).1 = i.1 + 1 := by
        rw [Fin.val_add, hval_one, Nat.mod_eq_of_lt hi]
      rw [hval]
      simp only [ne_eq, decide_eq_decide]
      constructor
      · intro hne
        by_contra hnot
        push Not at hnot
        apply hne
        constructor <;> intro ⟨h1, h2⟩ <;> omega
      · rintro (h | h) <;> intro heq <;>
          (have := heq.mp; have := heq.mpr; omega)
    · have hi_eq : i.1 = n - 1 := by omega
      have hval : (i + 1 : Fin n).1 = 0 := by
        rw [Fin.val_add, hval_one, show i.1 + 1 = n by omega, Nat.mod_self]
      rw [hval, hi_eq]
      simp only [ne_eq, decide_eq_decide]
      constructor
      · intro hne
        right
        by_contra hnot
        apply hne
        constructor <;> intro ⟨h1, h2⟩ <;> omega
      · rintro (h | h)
        · omega
        · intro heq
          have := heq.mp ⟨by omega, by omega⟩
          omega
  have hp_mem : ∀ p : TriVert (n - 1),
      cycleIntervalConfig hn p ∈
        locSet (maxCutFixedEnergy (cycleGraph n) v₀) (maxCutFirstExcitedEnergy (cycleGraph n)) := by
    intro p
    rw [mem_maxCutLocSet_iff, hgap, uncutCard_cycleGraph_eq_card_transitions hn heven]
    change (Finset.univ.filter fun i : Fin n ↦
      zOf (cycleIntervalConfig hn p) i ≠ zOf (cycleIntervalConfig hn p) (i + 1)).card = 2
    rw [htrans_interval p, Finset.card_pair]
    intro heq
    have hval := congrArg Fin.val heq
    have hle : p.left.1 ≤ p.right.1 := p.le
    dsimp at hval; omega
  have hexists_interval : ∀ y : FixedConfig v₀,
      y ∈ locSet (maxCutFixedEnergy (cycleGraph n) v₀) (maxCutFirstExcitedEnergy (cycleGraph n)) →
        ∃! p : TriVert (n - 1), cycleIntervalConfig hn p = y := by
    intro y hy
    rw [mem_maxCutLocSet_iff, hgap, uncutCard_cycleGraph_eq_card_transitions hn heven] at hy
    change (Finset.univ.filter fun i : Fin n ↦ zOf y i ≠ zOf y (i + 1)).card = 2 at hy
    set T := Finset.univ.filter fun i : Fin n ↦ zOf y i ≠ zOf y (i + 1)
    obtain ⟨t₁, t₂, ht_ne, hT_eq⟩ := Finset.card_eq_two.mp hy
    wlog hlt : t₁.1 < t₂.1 generalizing t₁ t₂
    · exact this t₂ t₁ ht_ne.symm (by rw [hT_eq, Finset.pair_comm])
        (by have : t₁.1 ≠ t₂.1 := fun h ↦ ht_ne (Fin.ext h); omega)
    have ht1_lt : t₁.1 < n := t₁.2
    have ht2_lt : t₂.1 < n := t₂.2
    have hno_change : ∀ (k : ℕ) (hk : k < n - 1), k ≠ t₁.1 → k ≠ t₂.1 →
        zOf y ⟨k, by omega⟩ = zOf y ⟨k + 1, by omega⟩ := by
      intro k hk h1 h2
      by_contra hne
      have hmem : (⟨k, by omega⟩ : Fin n) ∈ T := by
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have hsucc : (⟨k, by omega⟩ : Fin n) + 1 = ⟨k + 1, by omega⟩ := by
          apply Fin.ext
          rw [Fin.val_add, hval_one, Nat.mod_eq_of_lt (by dsimp only; omega)]
        rwa [hsucc]
      rw [hT_eq, mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · exact h1 (congrArg Fin.val h)
      · exact h2 (congrArg Fin.val h)
    have hconst_le : ∀ (k : ℕ) (hk : k ≤ t₁.1), zOf y ⟨k, by omega⟩ = false := by
      intro k hk
      induction k with
      | zero => exact hzOf_zero y
      | succ k ih =>
        have hstep := hno_change k (by omega) (by omega) (by omega)
        rw [← hstep]
        exact ih (by omega)
    have ht1_change : zOf y t₁ ≠ zOf y (t₁ + 1) := by
      have : t₁ ∈ T := by rw [hT_eq]; simp
      exact (mem_filter.mp this).2
    have ht1_val : (t₁ + 1 : Fin n) = ⟨t₁.1 + 1, by omega⟩ := by
      apply Fin.ext
      rw [Fin.val_add, hval_one, Nat.mod_eq_of_lt (by omega)]
    have hz_t1_succ : zOf y ⟨t₁.1 + 1, by omega⟩ = true := by
      have h0 : zOf y t₁ = false := hconst_le t₁.1 le_rfl
      rw [ht1_val, h0] at ht1_change
      cases h : zOf y ⟨t₁.1 + 1, by omega⟩ <;> simp_all
    have hconst_mid : ∀ (k : ℕ) (hk1 : t₁.1 + 1 ≤ k) (hk2 : k ≤ t₂.1),
        zOf y ⟨k, by omega⟩ = true := by
      intro k hk1 hk2
      obtain ⟨d, rfl⟩ : ∃ d, k = t₁.1 + 1 + d := ⟨k - (t₁.1 + 1), by omega⟩
      induction d with
      | zero => simpa using hz_t1_succ
      | succ d ih =>
        have hstep := hno_change (t₁.1 + 1 + d) (by omega) (by omega) (by omega)
        have hfin : (⟨t₁.1 + 1 + (d + 1), by omega⟩ : Fin n) =
            ⟨(t₁.1 + 1 + d) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin, ← hstep]
        exact ih (by omega) (by omega)
    have ht2_change : zOf y t₂ ≠ zOf y (t₂ + 1) := by
      have : t₂ ∈ T := by rw [hT_eq]; simp
      exact (mem_filter.mp this).2
    have hconst_gt : ∀ (k : ℕ) (hk1 : t₂.1 + 1 ≤ k) (hk : k < n), zOf y ⟨k, hk⟩ = false := by
      intro k hk1 hk
      obtain ⟨d, rfl⟩ : ∃ d, k = t₂.1 + 1 + d := ⟨k - (t₂.1 + 1), by omega⟩
      induction d with
      | zero =>
        have ht2_lt' : t₂.1 + 1 < n := by omega
        have ht2_val : (t₂ + 1 : Fin n) = ⟨t₂.1 + 1, ht2_lt'⟩ := by
          apply Fin.ext
          rw [Fin.val_add, hval_one, Nat.mod_eq_of_lt ht2_lt']
        have ht2_true : zOf y t₂ = true := hconst_mid t₂.1 (by omega) le_rfl
        rw [ht2_val, ht2_true] at ht2_change
        cases h : zOf y ⟨t₂.1 + 1, ht2_lt'⟩ <;> simp_all
      | succ d ih =>
        have hstep := hno_change (t₂.1 + 1 + d) (by omega) (by omega) (by omega)
        have hfin : (⟨t₂.1 + 1 + (d + 1), hk⟩ : Fin n) =
            ⟨(t₂.1 + 1 + d) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin, ← hstep]
        exact ih (by omega) (by omega)
    let p : TriVert (n - 1) :=
      ⟨⟨t₁.1, by omega⟩, ⟨t₂.1 - 1, by omega⟩, by change t₁.1 ≤ t₂.1 - 1; omega⟩
    have hp_eq : cycleIntervalConfig hn p = y := by
      funext w
      have hz_eq : zOf (cycleIntervalConfig hn p) w.1 = zOf y w.1 := by
        rw [hzOf_interval p w.1]
        change decide (t₁.1 + 1 ≤ w.1.1 ∧ w.1.1 ≤ t₂.1 - 1 + 1) = zOf y w.1
        by_cases h1 : w.1.1 ≤ t₁.1
        · have hf : zOf y w.1 = false := hconst_le w.1.1 h1
          rw [hf]; simp; omega
        · by_cases h2 : w.1.1 ≤ t₂.1
          · have ht : zOf y w.1 = true := hconst_mid w.1.1 (by omega) h2
            rw [ht]; simp; omega
          · have hf : zOf y w.1 = false := hconst_gt w.1.1 (by omega) w.1.2
            rw [hf]; simp; omega
      have hx_eq : extendFixed v₀ (cycleIntervalConfig hn p) w.1 = extendFixed v₀ y w.1 := by
        simp only [zOf] at hz_eq
        cases ha : extendFixed v₀ (cycleIntervalConfig hn p) w.1 <;>
          cases hb : extendFixed v₀ y w.1 <;>
          cases hc : decide (Odd w.1.1) <;> simp_all
      simpa [extendFixed_of_ne v₀ _ w.2] using hx_eq
    refine ⟨p, hp_eq, fun q hq ↦ ?_⟩
    have htrans_eq :
        ({⟨q.left.1, by have := q.left.2; omega⟩,
          ⟨q.right.1 + 1, by have := q.right.2; omega⟩} : Finset (Fin n)) =
        ({⟨p.left.1, by have := p.left.2; omega⟩,
          ⟨p.right.1 + 1, by have := p.right.2; omega⟩} : Finset (Fin n)) := by
      rw [← htrans_interval q, ← htrans_interval p, hq, hp_eq]
    have hq_lt : q.left.1 < q.right.1 + 1 := Nat.lt_succ_of_le q.le
    have hp_lt : p.left.1 < p.right.1 + 1 := Nat.lt_succ_of_le p.le
    have hq1_mem : (⟨q.left.1, by have := q.left.2; omega⟩ : Fin n) ∈
        ({⟨p.left.1, by have := p.left.2; omega⟩,
          ⟨p.right.1 + 1, by have := p.right.2; omega⟩} : Finset (Fin n)) := by
      rw [← htrans_eq]; simp
    have hq2_mem : (⟨q.right.1 + 1, by have := q.right.2; omega⟩ : Fin n) ∈
        ({⟨p.left.1, by have := p.left.2; omega⟩,
          ⟨p.right.1 + 1, by have := p.right.2; omega⟩} : Finset (Fin n)) := by
      rw [← htrans_eq]; simp
    simp only [mem_insert, mem_singleton, Fin.ext_iff] at hq1_mem hq2_mem
    ext <;> omega
  have hadj_iff : ∀ p q : TriVert (n - 1),
      (indexedHypercubeGraph {w : Fin n // w ≠ v₀}).Adj
        (cycleIntervalConfig hn p) (cycleIntervalConfig hn q) ↔
      (triangularGrid (n - 1)).Adj p q := by
    intro p q
    have hdiff_eq : ∀ w : {w : Fin n // w ≠ v₀},
        cycleIntervalConfig hn p w ≠ cycleIntervalConfig hn q w ↔
          (p.left.1 + 1 ≤ w.1.1 ∧ w.1.1 ≤ p.right.1 + 1) ≠
            (q.left.1 + 1 ≤ w.1.1 ∧ w.1.1 ≤ q.right.1 + 1) := by
      intro w
      simp only [cycleIntervalConfig]
      have hxor : ∀ a b c : Bool, (xor a c ≠ xor b c) ↔ (a ≠ b) := by decide
      rw [hxor]
      simp only [ne_eq, decide_eq_decide]
      constructor
      · intro hne heq; exact hne (heq ▸ Iff.rfl)
      · intro hne hiff; exact hne (propext hiff)
    rw [indexedHypercubeGraph_adj_iff_exists_update_not, triangularGrid_adj]
    have hpl : p.left.1 ≤ p.right.1 := p.le
    have hql : q.left.1 ≤ q.right.1 := q.le
    constructor
    · rintro ⟨w, hw⟩
      have honly : ∀ u : Fin n, u ≠ v₀ →
          (((p.left.1 + 1 ≤ u.1 ∧ u.1 ≤ p.right.1 + 1) ↔
            (q.left.1 + 1 ≤ u.1 ∧ u.1 ≤ q.right.1 + 1)) ↔ u ≠ w.1) := by
        intro u hu
        have hdiff_u := hdiff_eq ⟨u, hu⟩
        have hupd : cycleIntervalConfig hn q ⟨u, hu⟩ =
            Function.update (cycleIntervalConfig hn p) w (!cycleIntervalConfig hn p w) ⟨u, hu⟩ :=
          congrFun hw ⟨u, hu⟩
        by_cases huw : u = w.1
        · have hsub : (⟨u, hu⟩ : {z : Fin n // z ≠ v₀}) = w := Subtype.ext huw
          rw [hsub, Function.update_self] at hupd
          have hneq : cycleIntervalConfig hn p ⟨u, hu⟩ ≠ cycleIntervalConfig hn q ⟨u, hu⟩ := by
            rw [hsub, hupd]; exact (Bool.not_ne_self _).symm
          have hne_prop := hdiff_u.mp hneq
          simp only [huw, ne_eq, not_true_eq_false, iff_false]
          intro hiff; exact hne_prop (propext (by simpa [huw] using hiff))
        · have hne : (⟨u, hu⟩ : {z : Fin n // z ≠ v₀}) ≠ w := fun h ↦ huw (congrArg Subtype.val h)
          rw [Function.update_of_ne hne] at hupd
          have heq_prop : ¬ ((p.left.1 + 1 ≤ u.1 ∧ u.1 ≤ p.right.1 + 1) ≠
              (q.left.1 + 1 ≤ u.1 ∧ u.1 ≤ q.right.1 + 1)) :=
            mt hdiff_u.mpr (not_not.mpr hupd.symm)
          rw [not_ne_iff] at heq_prop
          simp only [huw, ne_eq, not_false_eq_true, iff_true]
          rw [heq_prop]
      have hnat : ∀ k : ℕ, 1 ≤ k → k < n →
          (((p.left.1 + 1 ≤ k ∧ k ≤ p.right.1 + 1) ↔
            (q.left.1 + 1 ≤ k ∧ k ≤ q.right.1 + 1)) ↔ k ≠ w.1.1) := by
        intro k hk1 hkn
        have hne0 : (⟨k, hkn⟩ : Fin n) ≠ v₀ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [v₀] at this; omega
        simpa [Fin.ext_iff] using honly ⟨k, hkn⟩ hne0
      have hw1 : 1 ≤ w.1.1 := by
        have : w.1.1 ≠ 0 := fun h ↦ w.2 (Fin.ext h)
        omega
      have hw_lt : w.1.1 < n := w.1.2
      have hpr_lt : p.right.1 + 1 < n := by have := p.right.2; omega
      have hqr_lt : q.right.1 + 1 < n := by have := q.right.2; omega
      have hl_case : p.left.1 = q.left.1 ∨
          (p.left.1 + 1 = q.left.1 ∧ w.1.1 = p.left.1 + 1) ∨
          (q.left.1 + 1 = p.left.1 ∧ w.1.1 = q.left.1 + 1) := by
        by_cases h1 : p.left.1 < q.left.1
        · right; left
          have hdiff_p := (hnat (p.left.1 + 1) (by omega) (by omega)).not.mp
            (fun hiff ↦ by have := hiff.mp ⟨le_rfl, by omega⟩; omega)
          have hw_eq : w.1.1 = p.left.1 + 1 := by omega
          refine ⟨?_, hw_eq⟩
          by_contra hne
          have hdiff2 := (hnat (p.left.1 + 2) (by omega) (by omega)).not.mp
            (fun hiff ↦ by
              by_cases h2 : p.left.1 + 2 ≤ p.right.1 + 1
              · have := hiff.mp ⟨by omega, h2⟩; omega
              · have hdiff_q := (hnat (q.left.1 + 1) (by omega) (by omega)).not.mp
                  (fun hiff' ↦ by have := hiff'.mpr ⟨le_rfl, by omega⟩; omega)
                omega)
          omega
        · by_cases h2 : q.left.1 < p.left.1
          · right; right
            have hdiff_q := (hnat (q.left.1 + 1) (by omega) (by omega)).not.mp
              (fun hiff ↦ by have := hiff.mpr ⟨le_rfl, by omega⟩; omega)
            have hw_eq : w.1.1 = q.left.1 + 1 := by omega
            refine ⟨?_, hw_eq⟩
            by_contra hne
            have hdiff2 := (hnat (q.left.1 + 2) (by omega) (by omega)).not.mp
              (fun hiff ↦ by
                by_cases h3 : q.left.1 + 2 ≤ q.right.1 + 1
                · have := hiff.mpr ⟨by omega, h3⟩; omega
                · have hdiff_p := (hnat (p.left.1 + 1) (by omega) (by omega)).not.mp
                    (fun hiff' ↦ by have := hiff'.mp ⟨le_rfl, by omega⟩; omega)
                  omega)
            omega
          · left; omega
      have hr_case : p.right.1 = q.right.1 ∨
          (p.right.1 + 1 = q.right.1 ∧ w.1.1 = q.right.1 + 1) ∨
          (q.right.1 + 1 = p.right.1 ∧ w.1.1 = p.right.1 + 1) := by
        by_cases h1 : p.right.1 < q.right.1
        · right; left
          have hdiff_q := (hnat (q.right.1 + 1) (by omega) hqr_lt).not.mp
            (fun hiff ↦ by have := hiff.mpr ⟨by omega, le_rfl⟩; omega)
          have hw_eq : w.1.1 = q.right.1 + 1 := by omega
          refine ⟨?_, hw_eq⟩
          by_contra hne
          have hdiff2 := (hnat q.right.1 (by omega) (by omega)).not.mp
            (fun hiff ↦ by
              by_cases h2 : q.left.1 + 1 ≤ q.right.1
              · have := hiff.mpr ⟨h2, by omega⟩; omega
              · have hdiff_p := (hnat (p.right.1 + 1) (by omega) hpr_lt).not.mp
                  (fun hiff' ↦ by have := hiff'.mp ⟨by omega, le_rfl⟩; omega)
                omega)
          omega
        · by_cases h2 : q.right.1 < p.right.1
          · right; right
            have hdiff_p := (hnat (p.right.1 + 1) (by omega) hpr_lt).not.mp
              (fun hiff ↦ by have := hiff.mp ⟨by omega, le_rfl⟩; omega)
            have hw_eq : w.1.1 = p.right.1 + 1 := by omega
            refine ⟨?_, hw_eq⟩
            by_contra hne
            have hdiff2 := (hnat p.right.1 (by omega) (by omega)).not.mp
              (fun hiff ↦ by
                by_cases h3 : p.left.1 + 1 ≤ p.right.1
                · have := hiff.mp ⟨h3, by omega⟩; omega
                · have hdiff_q := (hnat (q.right.1 + 1) (by omega) hqr_lt).not.mp
                    (fun hiff' ↦ by have := hiff'.mpr ⟨by omega, le_rfl⟩; omega)
                  omega)
            omega
          · left; omega
      rcases hl_case with hl | ⟨hl, hw1'⟩ | ⟨hl, hw1'⟩ <;>
        rcases hr_case with hr | ⟨hr, hw2'⟩ | ⟨hr, hw2'⟩
      · exfalso
        have hpeq : p = q := by ext <;> assumption
        subst hpeq
        have := congrFun hw w
        rw [Function.update_self] at this
        exact Bool.not_ne_self _ this.symm
      · exact Or.inl ⟨Fin.ext hl, Or.inl hr⟩
      · exact Or.inl ⟨Fin.ext hl, Or.inr hr⟩
      · omega
      · omega
      · omega
      · exact Or.inr ⟨Fin.ext hr, Or.inr hl⟩
      · omega
      · omega
    · have hmk_upd : ∀ k : ℕ, 1 ≤ k → (hk : k < n) →
          (∀ u : ℕ, 1 ≤ u → u < n → u ≠ k →
            ((p.left.1 + 1 ≤ u ∧ u ≤ p.right.1 + 1) ↔
              (q.left.1 + 1 ≤ u ∧ u ≤ q.right.1 + 1))) →
          ¬ ((p.left.1 + 1 ≤ k ∧ k ≤ p.right.1 + 1) ↔
              (q.left.1 + 1 ≤ k ∧ k ≤ q.right.1 + 1)) →
          ∃ w : {z : Fin n // z ≠ v₀},
            cycleIntervalConfig hn q =
              Function.update (cycleIntervalConfig hn p) w (!cycleIntervalConfig hn p w) := by
        intro k hk1 hkn hsame hdiff
        let w : {z : Fin n // z ≠ v₀} := ⟨⟨k, hkn⟩, fun h ↦ by
          have := congrArg Fin.val h; dsimp [v₀] at this; omega⟩
        refine ⟨w, ?_⟩
        funext u
        by_cases hu : u = w
        · subst hu
          rw [Function.update_self]
          have hne : cycleIntervalConfig hn p w ≠ cycleIntervalConfig hn q w :=
            (hdiff_eq w).mpr fun heq ↦ hdiff (heq ▸ Iff.rfl)
          cases ha : cycleIntervalConfig hn p w <;> cases hb : cycleIntervalConfig hn q w <;>
            simp_all
        · rw [Function.update_of_ne hu]
          have hu1 : 1 ≤ u.1.1 := by
            have : u.1.1 ≠ 0 := fun h ↦ u.2 (Fin.ext h); omega
          have hunk : u.1.1 ≠ k := fun h ↦ hu (Subtype.ext (Fin.ext h))
          have hiff := hsame u.1.1 hu1 u.1.2 hunk
          by_contra hne
          exact (hdiff_eq u).mp (Ne.symm hne) (propext hiff)
      rintro (⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩)
      · have hlv : p.left.1 = q.left.1 := congrArg Fin.val hl
        exact hmk_upd (q.right.1 + 1) (by omega) (by have := q.right.2; omega)
          (fun u _ _ hu ↦ by constructor <;> intro ⟨a, b⟩ <;> omega)
          (fun hiff ↦ by have := hiff.mpr ⟨by omega, le_rfl⟩; omega)
      · have hlv : p.left.1 = q.left.1 := congrArg Fin.val hl
        exact hmk_upd (p.right.1 + 1) (by omega) (by have := p.right.2; omega)
          (fun u _ _ hu ↦ by constructor <;> intro ⟨a, b⟩ <;> omega)
          (fun hiff ↦ by have := hiff.mp ⟨by omega, le_rfl⟩; omega)
      · have hrv : p.right.1 = q.right.1 := congrArg Fin.val hr
        exact hmk_upd (p.left.1 + 1) (by omega) (by have := p.left.2; omega)
          (fun u _ _ hu ↦ by constructor <;> intro ⟨a, b⟩ <;> omega)
          (fun hiff ↦ by have := hiff.mp ⟨le_rfl, by omega⟩; omega)
      · have hrv : p.right.1 = q.right.1 := congrArg Fin.val hr
        exact hmk_upd (q.left.1 + 1) (by omega) (by have := q.left.2; omega)
          (fun u _ _ hu ↦ by constructor <;> intro ⟨a, b⟩ <;> omega)
          (fun hiff ↦ by have := hiff.mpr ⟨le_rfl, by omega⟩; omega)
  let toTri : locSet (maxCutFixedEnergy (cycleGraph n) v₀)
      (maxCutFirstExcitedEnergy (cycleGraph n)) → TriVert (n - 1) :=
    fun y ↦ Classical.choose (hexists_interval y.1 y.2)
  let fromTri : TriVert (n - 1) →
      locSet (maxCutFixedEnergy (cycleGraph n) v₀) (maxCutFirstExcitedEnergy (cycleGraph n)) :=
    fun p ↦ ⟨cycleIntervalConfig hn p, hp_mem p⟩
  have hleft_inv : ∀ y, fromTri (toTri y) = y := fun y ↦
    Subtype.ext (Classical.choose_spec (hexists_interval y.1 y.2)).1
  have hright_inv : ∀ p, toTri (fromTri p) = p := fun p ↦
    ((Classical.choose_spec (hexists_interval (fromTri p).1 (fromTri p).2)).2 p rfl).symm
  exact
    { toFun := toTri
      invFun := fromTri
      left_inv := hleft_inv
      right_inv := hright_inv
      map_rel_iff' := fun {y₁ y₂} ↦ by
        have h1 : y₁ = fromTri (toTri y₁) := (hleft_inv y₁).symm
        have h2 : y₂ = fromTri (toTri y₂) := (hleft_inv y₂).symm
        rw [maxCutLocGraph_adj]
        conv_rhs => rw [h1, h2]
        exact (hadj_iff (toTri y₁) (toTri y₂)).symm }

/-- **Appendix B.1 complete quantitative description** for even cycles
`cycleGraph n` (`4 ≤ n`, `Even n`) with vertex `0` pinned:
1. `|V(G_loc)| = n * (n - 1) / 2`.
2. `d_avg(G_loc) = 4 * (n - 2) / n`.
3. `d_max(G_loc) = 4` for `6 ≤ n`.
4. There are exactly `n - 1` states in `locSet` adjacent to `y_gs` in `Q_{n - 1}`.
5. `λ₀(G_loc) < 4 = n · α_T` (NO-AC regime). -/
theorem appendixB1_cycleGraph_loc_stats {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    {y_gs : FixedConfig (⟨0, by omega⟩ : Fin n)}
    (hgs : uncutCard (cycleGraph n) (extendFixed ⟨0, by omega⟩ y_gs) = 0) :
    let v₀ : Fin n := ⟨0, by omega⟩
    let E := maxCutFixedEnergy (cycleGraph n) v₀
    let E_fs := maxCutFirstExcitedEnergy (cycleGraph n)
    Nat.card (locSet E E_fs) = n * (n - 1) / 2 ∧
    locAvgDegree E E_fs = 4 * ((n : ℝ) - 2) / (n : ℝ) ∧
    (6 ≤ n → locMaxDegree E E_fs = 4) ∧
    Nat.card {y : FixedConfig v₀ //
      y ∈ locSet E E_fs ∧ (indexedHypercubeGraph {w : Fin n // w ≠ v₀}).Adj y_gs y} = n - 1 ∧
    lambdaLoc E E_fs < 4 ∧
    (n : ℝ) * alphaT E y_gs E_fs = 4 := by
  classical
  let v₀ : Fin n := ⟨0, by omega⟩
  let E := maxCutFixedEnergy (cycleGraph n) v₀
  let E_fs := maxCutFirstExcitedEnergy (cycleGraph n)
  let iso := maxCutLocGraphCycleGraphIsoTriangularGrid hn heven
  have hcard : Fintype.card (locSet E E_fs) = n * (n - 1) / 2 := by
    rw [Fintype.card_congr iso.toEquiv, card_triVert, Nat.sub_add_cancel (by omega), mul_comm]
  have hnat_card : Nat.card (locSet E E_fs) = n * (n - 1) / 2 := by
    rw [Nat.card_eq_fintype_card]; exact hcard
  have havg : locAvgDegree E E_fs = 4 * ((n : ℝ) - 2) / (n : ℝ) := by
    rw [locAvgDegree_eq_sum_degree_div]
    have hsum_eq : ∑ y : locSet E E_fs, ((maxCutLocGraph (cycleGraph n) v₀).degree y : ℝ) =
        ∑ p : TriVert (n - 1), ((triangularGrid (n - 1)).degree p : ℝ) :=
      Fintype.sum_equiv iso.toEquiv _ _ fun y ↦ by
        exact_mod_cast (iso.degree_eq y).symm
    rw [hsum_eq, ← Nat.cast_sum, sum_degree_triangularGrid (n - 1), hcard]
    have hdvd : 2 ∣ n * (n - 1) := by
      obtain ⟨m, rfl⟩ := heven; exact ⟨m * (m + m - 1), by ring⟩
    have hcard_R : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hmul : (n * (n - 1) / 2) * 2 = n * (n - 1) := Nat.div_mul_cancel hdvd
      have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
        have h1 : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast hmul
        rw [h1, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    rw [hcard_R]
    have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsub2 : ((n - 1 - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, hsub1]; ring
    push_cast
    rw [hsub1, hsub2]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [hn_ne, hn1_ne]
    ring
  have hmax6 : 6 ≤ n → locMaxDegree E E_fs = 4 := by
    intro hn6
    rw [locMaxDegree_eq_maxDegree]
    have hmax_eq : (maxCutLocGraph (cycleGraph n) v₀).maxDegree =
        (triangularGrid (n - 1)).maxDegree := by
      apply le_antisymm
      · apply maxDegree_le_of_forall_degree_le
        intro y; rw [← iso.degree_eq y]; exact (triangularGrid (n - 1)).degree_le_maxDegree _
      · apply maxDegree_le_of_forall_degree_le
        intro p
        have := iso.symm.degree_eq p
        rw [← this]
        exact (maxCutLocGraph (cycleGraph n) v₀).degree_le_maxDegree _
    rw [hmax_eq]
    exact maxDegree_triangularGrid_eq_four (by omega)
  have hgs_nbrs : Nat.card {y : FixedConfig v₀ //
      y ∈ locSet E E_fs ∧ (indexedHypercubeGraph {w : Fin n // w ≠ v₀}).Adj y_gs y} = n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
    have hgap := firstExcitedGap_cycleGraph_of_even hn heven
    have hcard_sub : Fintype.card {w : Fin (m + 3) // w ≠ v₀} = m + 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega
    rw [show m + 3 - 1 = m + 2 by omega, ← hcard_sub, ← Finset.card_univ]
    refine Finset.card_bij
      (fun y hy ↦ Classical.choose (indexedHypercubeGraph_adj_iff_exists_update_not.mp
        (mem_filter.mp hy).2.2)) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := Classical.choose_spec (indexedHypercubeGraph_adj_iff_exists_update_not.mp
        (mem_filter.mp hy₁).2.2)
      have h2 := Classical.choose_spec (indexedHypercubeGraph_adj_iff_exists_update_not.mp
        (mem_filter.mp hy₂).2.2)
      rw [h1, h2, heq]
    · intro w _
      let y : FixedConfig v₀ := Function.update y_gs w (!y_gs w)
      have huncut_y : uncutCard (cycleGraph (m + 3)) (extendFixed v₀ y) = 2 := by
        rw [show extendFixed v₀ y = Function.update (extendFixed v₀ y_gs) w.1
            (!(extendFixed v₀ y_gs w.1)) from extendFixed_update_not v₀ y_gs w]
        have hu := uncutCard_update_not (cycleGraph (m + 3)) (extendFixed v₀ y_gs) w.1
        have h0 : uncutDeg (cycleGraph (m + 3)) (extendFixed v₀ y_gs) w.1 = 0 := by
          rw [uncutDeg_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu'
          rw [mem_uncutNeighbors_iff] at hu'
          exact (uncutCard_eq_zero_iff _ _).mp hgs w.1 u hu'.1 hu'.2.symm
        have hc : cutDeg (cycleGraph (m + 3)) (extendFixed v₀ y_gs) w.1 = 2 := by
          have := uncutDeg_add_cutDeg (cycleGraph (m + 3)) (extendFixed v₀ y_gs) w.1
          have hd := hreg w.1
          omega
        have hgs' : uncutCard (cycleGraph (m + 3)) (extendFixed v₀ y_gs) = 0 := hgs
        omega
      have hy_mem : y ∈ locSet E E_fs := by
        rw [mem_maxCutLocSet_iff, hgap]; exact huncut_y
      have hy_adj : (indexedHypercubeGraph {w : Fin (m + 3) // w ≠ v₀}).Adj y_gs y :=
        indexedHypercubeGraph_adj_iff_exists_update_not.mpr ⟨w, rfl⟩
      refine ⟨y, mem_filter.mpr ⟨mem_univ _, hy_mem, hy_adj⟩, ?_⟩
      have hsp := Classical.choose_spec (indexedHypercubeGraph_adj_iff_exists_update_not.mp hy_adj)
      by_contra hne
      have hc := congrFun hsp w
      dsimp only [y] at hc
      rw [Function.update_self, Function.update_of_ne (Ne.symm hne)] at hc
      exact Bool.not_ne_self _ hc
  have hlam_lt : lambdaLoc E E_fs < 4 := by
    rw [lambdaLoc_eq_adjSpectralRadius, iso.adjSpectralRadius_eq]
    exact adjSpectralRadius_triangularGrid_lt_four (by omega)
  have hnaT : (n : ℝ) * alphaT E y_gs E_fs = 4 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
    have hconn : (cycleGraph (m + 3)).Connected := connected_cycleGraph_add_one
    have hbip : (cycleGraph (m + 3)).IsBipartite := IsBipartite.cycleGraph_of_even heven
    have ⟨_, _, h1⟩ := claim1_regular_bipartite_n_mul_alphaT (by omega) hconn hreg hbip v₀ hgs
    have hgap := firstExcitedGap_cycleGraph_of_even hn heven
    simp only [Fintype.card_fin] at h1
    rw [h1, hgap]
    norm_num
  exact ⟨hnat_card, havg, hmax6, hgs_nbrs, hlam_lt, hnaT⟩

/-- **Appendix B.1 general `d = 2` theorem**: for EVERY finite connected `2`-regular bipartite graph
`G` with pinned vertex `v₀` and unique ground state `y_gs`, `λ₀(G_loc) < 4 = n · α_T`. -/
theorem case_regular_two_no_ac {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2) (hbip : G.IsBipartite)
    (v₀ : V) {y_gs : FixedConfig v₀} (hgs : uncutCard G (extendFixed v₀ y_gs) = 0) :
    lambdaLoc (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) <
      (Fintype.card V : ℝ) *
        alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) ∧
    (Fintype.card V : ℝ) *
      alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) = 4 := by
  obtain ⟨hn3, e, he0⟩ := nonempty_iso_cycleGraph_of_connected_regular_two hconn hreg v₀
  have ⟨heven, h2d⟩ := even_card_and_two_mul_le_of_regular_bipartite (by omega) hreg hbip
  have hn4 : 4 ≤ Fintype.card V := h2d hconn.nonempty
  have hE : 0 < G.edgeFinset.card := by
    have h2E := two_mul_card_edges_of_regular hreg
    omega
  have hlam_eq : lambdaLoc (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) =
      lambdaLoc (maxCutFixedEnergy (cycleGraph (Fintype.card V)) ⟨0, by omega⟩)
        (maxCutFirstExcitedEnergy (cycleGraph (Fintype.card V))) := by
    have h0 := lambdaLoc_maxCutFixedEnergy_eq_of_iso e hE v₀
    rw [he0] at h0
    exact h0
  have hgap : firstExcitedGap G = 2 := by
    rw [firstExcitedGap_eq_of_iso e hE]
    exact firstExcitedGap_cycleGraph_of_even hn4 heven
  have ⟨_, _, h1⟩ := claim1_regular_bipartite_n_mul_alphaT (by omega) hconn hreg hbip v₀ hgs
  have hnaT : (Fintype.card V : ℝ) *
      alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) = 4 := by
    rw [h1, hgap]; norm_num
  have hgs_cyc : ∃ y₀ : FixedConfig (⟨0, by omega⟩ : Fin (Fintype.card V)),
      uncutCard (cycleGraph (Fintype.card V)) (extendFixed ⟨0, by omega⟩ y₀) = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
    have hconn_c : (cycleGraph (Fintype.card V)).Connected := by
      rw [hm]; exact connected_cycleGraph_add_one
    have hbip_c : (cycleGraph (Fintype.card V)).IsBipartite := IsBipartite.cycleGraph_of_even heven
    obtain ⟨y₀, hy₀, _⟩ := existsUnique_fixed_groundState hconn_c hbip_c ⟨0, by omega⟩
    exact ⟨y₀, hy₀⟩
  obtain ⟨y₀, hy₀⟩ := hgs_cyc
  have hlt4 := (appendixB1_cycleGraph_loc_stats hn4 heven hy₀).2.2.2.2.1
  rw [hnaT, hlam_eq]
  exact ⟨hlt4, rfl⟩

/-- Explicit integer trial vector `v(a, b) = (a + 1)(11 - b)(b - a + 1)` on `TriVert 11` witnessing
`λ₀(T_11) ≥ 594880 / 161733 > 11 / 3`. -/
private def c12TrialNat (p : TriVert 11) : ℕ :=
  (p.left.1 + 1) * (11 - p.right.1) * (p.right.1 - p.left.1 + 1)

private def c12NeighborSumNat (p : TriVert 11) : ℕ :=
  (if h : 0 < p.left.1 then
    c12TrialNat ⟨⟨p.left.1 - 1, by omega⟩, p.right,
      by have := p.le; change p.left.1 - 1 ≤ p.right.1; omega⟩ else 0) +
  (if h : p.left.1 < p.right.1 then
    c12TrialNat ⟨⟨p.left.1 + 1, by have := p.right.2; omega⟩, p.right,
      by change p.left.1 + 1 ≤ p.right.1; omega⟩ else 0) +
  (if h : p.left.1 < p.right.1 then
    c12TrialNat ⟨p.left, ⟨p.right.1 - 1, by omega⟩,
      by change p.left.1 ≤ p.right.1 - 1; omega⟩ else 0) +
  (if h : p.right.1 + 1 < 11 then
    c12TrialNat ⟨p.left, ⟨p.right.1 + 1, h⟩,
      by have := p.le; change p.left.1 ≤ p.right.1 + 1; omega⟩ else 0)

private lemma c12TrialNat_norm_sq :
    ∑ p : TriVert 11, c12TrialNat p * c12TrialNat p = 161733 := by decide

private lemma c12TrialNat_quad_form :
    ∑ p : TriVert 11, c12TrialNat p * c12NeighborSumNat p = 594880 := by decide

/-- **Formalization Note 1 (Discrepancy on `(n - 1) · α_T` after symmetry breaking for `C_12`)**:
Fixing any vertex `v₀ : Fin 12` of `C_12` leaves `n - 1 = 11` free qubits, for which Theorem 3.1
compares `λ₀(G_loc)` to `(n - 1) · α_T = 11 / 3`. Using the explicit Rayleigh trial vector
`v(a, b) = (a + 1)(11 - b)(b - a + 1)` on `G_loc(C_12) ≃g T_11`, we prove
`λ₀(G_loc(C_12)) ≥ 594880 / 161733 > 11 / 3 = (12 - 1) · α_T`, whereas
`λ₀(G_loc(C_12)) < 4 = 12 · α_T`. -/
theorem cycleGraph_twelve_lambdaLoc_gt_n_sub_one_alphaT
    (v₀ : Fin 12) {y_gs : FixedConfig v₀}
    (hgs : uncutCard (cycleGraph 12) (extendFixed v₀ y_gs) = 0) :
    ((12 - 1 : ℕ) : ℝ) *
      alphaT (maxCutFixedEnergy (cycleGraph 12) v₀) y_gs
        (maxCutFirstExcitedEnergy (cycleGraph 12)) <
      lambdaLoc (maxCutFixedEnergy (cycleGraph 12) v₀)
        (maxCutFirstExcitedEnergy (cycleGraph 12)) := by
  have heven : Even (12 : ℕ) := ⟨6, rfl⟩
  have hconn : (cycleGraph 12).Connected := connected_cycleGraph_add_one (n := 11)
  have hreg : (cycleGraph 12).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 9)
  have hbip : (cycleGraph 12).IsBipartite := IsBipartite.cycleGraph_of_even heven
  have hE : 0 < (cycleGraph 12).edgeFinset.card := by
    have h2E := two_mul_card_edges_of_regular hreg
    simp only [Fintype.card_fin] at h2E
    omega
  have hnaT := (case_regular_two_no_ac hconn hreg hbip v₀ hgs).2
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hnaT
  have halpha : alphaT (maxCutFixedEnergy (cycleGraph 12) v₀) y_gs
      (maxCutFirstExcitedEnergy (cycleGraph 12)) = 1 / 3 := by linarith
  have hthr : ((12 - 1 : ℕ) : ℝ) *
      alphaT (maxCutFixedEnergy (cycleGraph 12) v₀) y_gs
        (maxCutFirstExcitedEnergy (cycleGraph 12)) = 11 / 3 := by
    rw [halpha]; norm_num
  rw [hthr]
  obtain ⟨_, e, he0⟩ := nonempty_iso_cycleGraph_of_connected_regular_two hconn hreg v₀
  have hlam0 : lambdaLoc (maxCutFixedEnergy (cycleGraph 12) v₀)
      (maxCutFirstExcitedEnergy (cycleGraph 12)) =
      lambdaLoc (maxCutFixedEnergy (cycleGraph 12) ⟨0, by decide⟩)
        (maxCutFirstExcitedEnergy (cycleGraph 12)) := by
    have h1 := lambdaLoc_maxCutFixedEnergy_eq_of_iso e hE v₀
    rw [he0] at h1
    exact h1
  let iso := maxCutLocGraphCycleGraphIsoTriangularGrid (n := 12) (by decide) heven
  have hlam : lambdaLoc (maxCutFixedEnergy (cycleGraph 12) v₀)
      (maxCutFirstExcitedEnergy (cycleGraph 12)) = (triangularGrid 11).adjSpectralRadius := by
    classical
    rw [hlam0, lambdaLoc_eq_adjSpectralRadius, iso.adjSpectralRadius_eq]
  rw [hlam]
  let v : TriVert 11 → ℝ := fun p ↦ (c12TrialNat p : ℝ)
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨⟨0, by decide⟩, ⟨0, by decide⟩, le_rfl⟩
    simp [v, c12TrialNat] at h0
  have hvv : v ⬝ᵥ v = 161733 := by
    have hcast : ((∑ p : TriVert 11, c12TrialNat p * c12TrialNat p : ℕ) : ℝ) = (161733 : ℝ) := by
      exact_mod_cast c12TrialNat_norm_sq
    simpa [dotProduct, v, Nat.cast_sum, Nat.cast_mul] using hcast
  have hvAv : v ⬝ᵥ ((triangularGrid 11).adjMatrix ℝ *ᵥ v) = 594880 := by
    have hrow : ∀ p : TriVert 11,
        ((triangularGrid 11).adjMatrix ℝ *ᵥ v) p = (c12NeighborSumNat p : ℝ) := by
      intro p
      rw [Matrix.mulVec, dotProduct]
      classical
      simp_rw [adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      have hnb : ∑ q ∈ (triangularGrid 11).neighborFinset p, v q =
          (c12NeighborSumNat p : ℝ) := by
        rw [sum_neighborFinset_triangularGrid p v]
        simp only [c12NeighborSumNat, v, Nat.cast_add]
        congr 1 <;> [congr 1; skip] <;> [congr 1; skip; skip] <;> split_ifs <;> simp
      rw [← hnb]
      exact Finset.sum_congr (by ext q; simp [mem_neighborFinset]) fun _ _ ↦ rfl
    have hcast : ((∑ p : TriVert 11, c12TrialNat p * c12NeighborSumNat p : ℕ) : ℝ) =
        (594880 : ℝ) := by exact_mod_cast c12TrialNat_quad_form
    simpa [dotProduct, hrow, v, Nat.cast_sum, Nat.cast_mul] using hcast
  have hle : (594880 : ℝ) / 161733 ≤ (triangularGrid 11).adjSpectralRadius := by
    apply le_adjSpectralRadius_of_dotProduct_mulVec hv_ne
    rw [hvv, hvAv]
    norm_num
  linarith

/-- **Formalization Note 1 (Crossing-time consequence on `(n - 1)` qubits for `C_12`)**:
On `C_12` with any pinned vertex `v₀ : Fin 12` and unique ground state `y_gs`, the
`(12 - 1)`-qubit symmetry-broken MaxCut system satisfies `IsUniqueGroundAndFirstExcited`
and the Theorem 3.1 anti-crossing chain `0 < s_dl < s_dg < s_lg < 1` (in particular
`s_dg < s_lg`, refuting the `(n - 1)`-qubit NO-AC crossing conclusion for `d = 2`). -/
theorem cycleGraph_twelve_fixed_crossing_ac
    (v₀ : Fin 12) {y_gs : FixedConfig v₀}
    (hgs : uncutCard (cycleGraph 12) (extendFixed v₀ y_gs) = 0) :
    let E := maxCutFixedEnergy (cycleGraph 12) v₀
    let E_fs := maxCutFirstExcitedEnergy (cycleGraph 12)
    IsUniqueGroundAndFirstExcited E y_gs E_fs ∧
    0 < sDL E E_fs ∧
    sDL E E_fs < sDG E y_gs ∧
    sDG E y_gs < sLG E y_gs E_fs ∧
    sLG E y_gs E_fs < 1 := by
  classical
  let E := maxCutFixedEnergy (cycleGraph 12) v₀
  let E_fs := maxCutFirstExcitedEnergy (cycleGraph 12)
  have heven : Even (12 : ℕ) := ⟨6, rfl⟩
  have hconn : (cycleGraph 12).Connected := connected_cycleGraph_add_one (n := 11)
  have hreg : (cycleGraph 12).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 9)
  have hbip : (cycleGraph 12).IsBipartite := IsBipartite.cycleGraph_of_even heven
  have hgap : firstExcitedGap (cycleGraph 12) = 2 :=
    firstExcitedGap_cycleGraph_of_even (n := 12) (by decide) heven
  have hspec : IsUniqueGroundAndFirstExcited E y_gs E_fs := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [E, E_fs]
      rw [maxCutFixedEnergy_eq, maxCutEnergy_eq_uncut, hgs, maxCutFirstExcitedEnergy_eq, hgap]
      norm_num
    · intro y hy
      dsimp only [E, E_fs]
      rw [maxCutFixedEnergy_eq, maxCutEnergy_eq_uncut, maxCutFirstExcitedEnergy_eq]
      have hpos : 0 < uncutCard (cycleGraph 12) (extendFixed v₀ y) := by
        by_contra h0
        have hz : uncutCard (cycleGraph 12) (extendFixed v₀ y) = 0 := by omega
        have heq := existsUnique_fixed_groundState hconn hbip v₀
        exact hy (heq.unique hz hgs)
      have hle : (firstExcitedGap (cycleGraph 12) : ℝ) ≤
          (uncutCard (cycleGraph 12) (extendFixed v₀ y) : ℝ) := by
        exact_mod_cast firstExcitedGap_le_of_pos hpos
      linarith
    · have hv1 : (⟨(v₀.1 + 1) % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12) ≠ v₀ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hv2 : (⟨(v₀.1 + 2) % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12) ≠ v₀ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      let w1 : {w : Fin 12 // w ≠ v₀} := ⟨_, hv1⟩
      let w2 : {w : Fin 12 // w ≠ v₀} := ⟨_, hv2⟩
      let y1' : FixedConfig v₀ := Function.update y_gs w1 (!y_gs w1)
      let y2' : FixedConfig v₀ := Function.update y_gs w2 (!y_gs w2)
      have hflip_uncut : ∀ w : {w : Fin 12 // w ≠ v₀},
          uncutCard (cycleGraph 12) (extendFixed v₀ (Function.update y_gs w (!y_gs w))) = 2 := by
        intro w
        rw [extendFixed_update_not v₀ y_gs w]
        have hu := uncutCard_update_not (cycleGraph 12) (extendFixed v₀ y_gs) w.1
        have h0 : uncutDeg (cycleGraph 12) (extendFixed v₀ y_gs) w.1 = 0 := by
          rw [uncutDeg_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu'
          rw [mem_uncutNeighbors_iff] at hu'
          exact (uncutCard_eq_zero_iff _ _).mp hgs w.1 u hu'.1 hu'.2.symm
        have hc : cutDeg (cycleGraph 12) (extendFixed v₀ y_gs) w.1 = 2 := by
          have := uncutDeg_add_cutDeg (cycleGraph 12) (extendFixed v₀ y_gs) w.1
          have hd := hreg w.1
          omega
        omega
      refine ⟨y1', y2', ?_, ?_, ?_⟩
      · intro heq
        have hw12 : w1 ≠ w2 := by
          intro h
          have hv := congrArg (fun x : {w : Fin 12 // w ≠ v₀} ↦ x.1.1) h
          dsimp [w1, w2] at hv
          omega
        have hc := congrFun heq w1
        simp only [y1', y2', Function.update_self, Function.update_of_ne hw12] at hc
        exact Bool.not_ne_self _ hc
      · exact (mem_locSet_iff E E_fs y1').mp
          ((mem_maxCutLocSet_iff (cycleGraph 12) v₀ y1').mpr (hgap ▸ hflip_uncut w1))
      · exact (mem_locSet_iff E E_fs y2').mp
          ((mem_maxCutLocSet_iff (cycleGraph 12) v₀ y2').mpr (hgap ▸ hflip_uncut w2))
  have hcard_sub : Fintype.card {w : Fin 12 // w ≠ v₀} = 11 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hgt_sub : (Fintype.card {w : Fin 12 // w ≠ v₀} : ℝ) * alphaT E y_gs E_fs <
      lambdaLoc E E_fs := by
    rw [hcard_sub]
    simpa [E, E_fs] using cycleGraph_twelve_lambdaLoc_gt_n_sub_one_alphaT v₀ hgs
  have hmain := (theorem_main_crossing hspec).1.2.2.2 hgt_sub
  exact ⟨hspec, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1⟩

end EvenCycles

end Papers.arxiv_2304_12872
