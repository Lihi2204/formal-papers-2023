/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang-Eon Han, "Essential concepts of
   digital topology (digital k-connectivity and k-adjacencis for digital products)",
   arXiv:2309.01438 (v1), https://arxiv.org/abs/2309.01438. Dedicated to the public domain (2023)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Digital.Category

import Mathlib.Tactic.FinCases

/-!
# Allowable Cycle Lengths of Planar and Nearest-Neighbor Lattice Curves

This module formalizes the planar ($n = 2$) and nearest-neighbor ($t = 1$, $k = 2n$) simple closed
$k$-curve classifications of Section 2 of Sang-Eon Han, *"Essential concepts of digital topology
(digital $k$-connectivity and $k$-adjacencis for digital products)"* (`arXiv:2309.01438v1`),
together with isometric zero-padding and coordinate-reflection tools and sharp structural geometry
of planar $4$-cycles $SC_4^{2, 4}$ and $SC_8^{2, 4}$.

Specifically, we establish:
1. Isometric zero-padding `zeroPadLattice` and single-coordinate reflection
   `digitalGridFlipCoordIso` preserving simple closed curves across lattice dimensions.
2. Non-existence of $SC_4^{2, 6}$ and the complete characterization of allowable cycle lengths of
   $SC_4^{2, l}$ ($4 \le l$, $l$ even, $l \ne 6$) and $SC_{2n}^{n, l}$ for $n \ge 3$ ($4 \le l$
   and $l$ even).
3. Complete characterization of allowable cycle lengths of $SC_8^{2, l}$ ($4 \le l$ and $l \ne 5$).
4. Universal metric geometry of planar $4$-cycles: every $SC_4^{2, 4}$ possesses a non-adjacent
   diagonal at $\ell_\infty$-distance $1$ and $\ell_1$-distance $2$, and every edge of every
   $SC_8^{2, 4}$ has $\ell_1$-distance equal to $2$.

## Main declarations

* **Lattice zero-padding and coordinate reflection**:
  `Papers.«arxiv-2309.01438».zeroPadLattice`,
  `Papers.«arxiv-2309.01438».digitalGridGraph_adj_zeroPadLattice`,
  `Papers.«arxiv-2309.01438».isSimpleClosedCurve_zeroPadLattice`,
  `Papers.«arxiv-2309.01438».isSimpleClosedCurve_zeroPadLattice_of_max`,
  `Papers.«arxiv-2309.01438».digitalGridFlipCoordIso`,
  `Papers.«arxiv-2309.01438».isSimpleClosedCurve_comp_iso`.
* **Allowable lengths for $k = 4$ ($n = 2$) and $k = 2n$ ($n \ge 3$)**:
  `Papers.«arxiv-2309.01438».not_exists_isSimpleClosedCurve_digitalGridGraph_two_one_six`,
  `Papers.«arxiv-2309.01438».exists_isSimpleClosedCurve_digitalGridGraph_two_one_iff`,
  `Papers.«arxiv-2309.01438».exists_isSimpleClosedCurve_digitalGridGraph_one_iff`,
  `Papers.«arxiv-2309.01438».exists_close_nonAdj_of_isSimpleClosedCurve_two_one_four`.
* **Allowable lengths for $k = 8$ ($n = 2$) and $SC_8^{2, 4}$ edge geometry**:
  `Papers.«arxiv-2309.01438».exists_isSimpleClosedCurve_digitalGridGraph_two_two_iff`,
  `Papers.«arxiv-2309.01438».intL1Dist_eq_two_of_isSimpleClosedCurve_two_two_four`.

## Source correspondence

Corresponds to `arXiv:2309.01438v1` (`main.tex`, Section 2):
* `\label{s2}`, Equation (2.5) Case (1) ($k = 2n$, $n \ne 2$, lines 128–130):
  `exists_isSimpleClosedCurve_digitalGridGraph_one_iff`.
* `\label{s2}`, Equation (2.5) Case (2) ($k = 4$, $n = 2$, line 131):
  `not_exists_isSimpleClosedCurve_digitalGridGraph_two_one_six`,
  `exists_isSimpleClosedCurve_digitalGridGraph_two_one_iff`.
* `\label{s2}`, Equation (2.5) Case (3) ($k = 8$, $n = 2$, line 132):
  `exists_isSimpleClosedCurve_digitalGridGraph_two_two_iff`.
-/

public section

namespace Papers.arxiv_2309_01438

open DigitalTopology

/-! ### 1. Isometric Zero-Padding and Lattice Automorphism Transfers -/

section LatticeTransfers

/-- Isometric zero-padding of a lattice point `p : Fin m → ℤ` into `Fin n → ℤ`, extending
coordinates `j ≥ m` by `0`. -/
def zeroPadLattice {m n : ℕ} (p : Fin m → ℤ) : Fin n → ℤ :=
  fun j ↦ if hj : j.val < m then p ⟨j.val, hj⟩ else 0

lemma zeroPadLattice_def {m n : ℕ} (p : Fin m → ℤ) :
    zeroPadLattice (n := n) p = fun j ↦ if hj : j.val < m then p ⟨j.val, hj⟩ else 0 := by
  rfl

/-- Zero-padding from $\mathbb{Z}^m$ into $\mathbb{Z}^n$ is injective whenever $m \le n$. -/
lemma zeroPadLattice_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (zeroPadLattice (m := m) (n := n)) := by
  intro p q hpq
  ext i
  have hi := congr_fun hpq ⟨i.val, i.isLt.trans_le hmn⟩
  simpa [zeroPadLattice, i.isLt] using hi

private lemma intLInfDist_zeroPadLattice_le_iff {m n : ℕ} (hmn : m ≤ n) (p q : Fin m → ℤ)
    (r : ℕ) :
    Combinatorics.Grid.intLInfDist (zeroPadLattice (n := n) p) (zeroPadLattice (n := n) q) ≤ r ↔
      Combinatorics.Grid.intLInfDist p q ≤ r := by
  rw [Combinatorics.Grid.intLInfDist_le_iff, Combinatorics.Grid.intLInfDist_le_iff]
  constructor
  · intro h i
    have hi := h ⟨i.val, i.isLt.trans_le hmn⟩
    simpa [zeroPadLattice, i.isLt] using hi
  · intro h j
    by_cases hlt : j.val < m
    · simpa [zeroPadLattice, hlt] using h ⟨j.val, hlt⟩
    · simp [zeroPadLattice, hlt]

private lemma intL1Dist_zeroPadLattice {m n : ℕ} (hmn : m ≤ n) (p q : Fin m → ℤ) :
    Combinatorics.Grid.intL1Dist (zeroPadLattice (n := n) p) (zeroPadLattice (n := n) q) =
      Combinatorics.Grid.intL1Dist p q := by
  rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def,
    Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
  simp only [Pi.sub_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hmn))),
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [zeroPadLattice, i.isLt]
  · intro j _ hj
    by_cases hlt : j.val < m
    · exact False.elim (hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))
    · simp [zeroPadLattice, hlt]

/-- Zero-padding from $\mathbb{Z}^m$ into $\mathbb{Z}^n$ ($m \le n$) preserves and reflects
$k(t, \cdot)$-grid adjacency. -/
theorem digitalGridGraph_adj_zeroPadLattice {m n t : ℕ} (hmn : m ≤ n) (p q : Fin m → ℤ) :
    (SimpleGraph.digitalGridGraph n t).Adj (zeroPadLattice p) (zeroPadLattice q) ↔
      (SimpleGraph.digitalGridGraph m t).Adj p q := by
  rw [SimpleGraph.digitalGridGraph_adj, SimpleGraph.digitalGridGraph_adj,
    (zeroPadLattice_injective hmn).ne_iff, intLInfDist_zeroPadLattice_le_iff hmn,
    intL1Dist_zeroPadLattice hmn]

/-- Zero-padding transfers any simple closed curve in $(\mathbb{Z}^m, k(t, m))$ to a simple closed
curve of the same length in $(\mathbb{Z}^n, k(t, n))$ for $m \le n$. -/
theorem isSimpleClosedCurve_zeroPadLattice {m n t l : ℕ} (hmn : m ≤ n)
    {s : Fin l → (Fin m → ℤ)} (hs : (SimpleGraph.digitalGridGraph m t).IsSimpleClosedCurve l s) :
    (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l (zeroPadLattice ∘ s) := by
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hs ⊢
  refine ⟨hs.1, (zeroPadLattice_injective hmn).comp hs.2.1, fun i j ↦ ?_⟩
  simp only [Function.comp_apply, digitalGridGraph_adj_zeroPadLattice hmn, hs.2.2]

/-- Zero-padding transfers any simple closed curve in $(\mathbb{Z}^m, k(m, m))$ (maximal Chebyshev
adjacency) to $(\mathbb{Z}^n, k(t, n))$ whenever $m \le n$ and $m \le t$. -/
theorem isSimpleClosedCurve_zeroPadLattice_of_max {m n t l : ℕ} (hmn : m ≤ n) (hmt : m ≤ t)
    {s : Fin l → (Fin m → ℤ)} (hs : (SimpleGraph.digitalGridGraph m m).IsSimpleClosedCurve l s) :
    (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l (zeroPadLattice ∘ s) := by
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hs ⊢
  refine ⟨hs.1, (zeroPadLattice_injective hmn).comp hs.2.1, fun i j ↦ ?_⟩
  simp only [Function.comp_apply, ← hs.2.2]
  rw [SimpleGraph.digitalGridGraph_adj, SimpleGraph.digitalGridGraph_adj,
    (zeroPadLattice_injective hmn).ne_iff, intLInfDist_zeroPadLattice_le_iff hmn,
    intL1Dist_zeroPadLattice hmn]
  refine ⟨fun ⟨hne, hinf, _⟩ ↦ ⟨hne, hinf, ?_⟩,
    fun ⟨hne, hinf, hl1⟩ ↦ ⟨hne, hinf, hl1.trans hmt⟩⟩
  calc
    Combinatorics.Grid.intL1Dist (s i) (s j) ≤
        m * Combinatorics.Grid.intLInfDist (s i) (s j) :=
      Combinatorics.Grid.intL1Dist_le_mul_intLInfDist (s i) (s j)
    _ ≤ m * 1 := Nat.mul_le_mul_left m hinf
    _ = m := Nat.mul_one m

/-- Graph automorphism of `SimpleGraph.digitalGridGraph n t` negating coordinate `i : Fin n`. -/
def digitalGridFlipCoordIso {n : ℕ} (t : ℕ) (i : Fin n) :
    SimpleGraph.digitalGridGraph n t ≃g SimpleGraph.digitalGridGraph n t where
  toFun x := Function.update x i (-x i)
  invFun x := Function.update x i (-x i)
  left_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  map_rel_iff' {x y} := by
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    rw [SimpleGraph.digitalGridGraph_adj_iff_coords, SimpleGraph.digitalGridGraph_adj_iff_coords]
    have hpt : ∀ j : Fin n,
        (Function.update x i (-x i) j = Function.update y i (-y i) j ↔ x j = y j) ∧
        (|Function.update x i (-x i) j - Function.update y i (-y i) j| = 1 ↔
          |x j - y j| = 1) := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self, neg_inj, neg_sub_neg, abs_sub_comm]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · simp [hj]
    have hne : Function.update x i (-x i) ≠ Function.update y i (-y i) ↔ x ≠ y := by
      simp only [ne_eq, funext_iff]
      exact not_congr (forall_congr' fun j ↦ (hpt j).1)
    have hfilt : (Finset.univ.filter fun j : Fin n ↦
          Function.update x i (-x i) j ≠ Function.update y i (-y i) j) =
        Finset.univ.filter fun j : Fin n ↦ x j ≠ y j := by
      ext j
      simp [(hpt j).1]
    have hc : (∀ j : Fin n, Function.update x i (-x i) j = Function.update y i (-y i) j ∨
          |Function.update x i (-x i) j - Function.update y i (-y i) j| = 1) ↔
        (∀ j : Fin n, x j = y j ∨ |x j - y j| = 1) :=
      forall_congr' fun j ↦ or_congr (hpt j).1 (hpt j).2
    rw [hne, hfilt, hc]

@[simp, grind =]
lemma digitalGridFlipCoordIso_apply {n : ℕ} (t : ℕ) (i : Fin n) (x : Fin n → ℤ) :
    digitalGridFlipCoordIso t i x = Function.update x i (-x i) := by
  rfl

/-- Composing a simple closed curve with any graph isomorphism preserves
`SimpleGraph.IsSimpleClosedCurve`. -/
theorem isSimpleClosedCurve_comp_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) {l : ℕ} {s : Fin l → V} (hs : G₁.IsSimpleClosedCurve l s) :
    G₂.IsSimpleClosedCurve l (e ∘ s) := by
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hs ⊢
  refine ⟨hs.1, e.injective.comp hs.2.1, fun i j ↦ ?_⟩
  simp only [Function.comp_apply, e.map_adj_iff]
  exact hs.2.2 i j

private lemma isSimpleClosedCurve_cast_length {V : Type*} {G : SimpleGraph V} {l₁ l₂ : ℕ}
    (hl : l₁ = l₂) {s : Fin l₁ → V} (hs : G.IsSimpleClosedCurve l₁ s) :
    ∃ s' : Fin l₂ → V, G.IsSimpleClosedCurve l₂ s' := by
  subst hl
  exact ⟨s, hs⟩

private lemma cycleGraph_adj_of_lt {l : ℕ} (hl : 3 ≤ l) {i j : Fin l} (hij : i.val < j.val) :
    (SimpleGraph.cycleGraph l).Adj i j ↔
      j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = l - 1) := by
  rw [SimpleGraph.cycleGraph_adj', Fin.sub_def, Fin.sub_val_of_le hij.le]
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega : l - j.val + i.val < l)]
  omega

private lemma isSimpleClosedCurve_of_lt {V : Type*} {G : SimpleGraph V} {l : ℕ} (hl : 5 ≤ l)
    {s : Fin l → V}
    (hadj_lt : ∀ i j : Fin l, i.val < j.val →
      (G.Adj (s i) (s j) ↔ j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = l - 1))) :
    G.IsSimpleClosedCurve l s := by
  have hadj : ∀ i j : Fin l, G.Adj (s i) (s j) ↔ (SimpleGraph.cycleGraph l).Adj i j := by
    intro i j
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · rw [hadj_lt i j hij, cycleGraph_adj_of_lt (by omega) hij]
    · rw [Fin.ext hij]
      exact iff_of_false (G.loopless.irrefl _) ((SimpleGraph.cycleGraph l).loopless.irrefl _)
    · rw [G.adj_comm, (SimpleGraph.cycleGraph l).adj_comm, hadj_lt j i hji,
        cycleGraph_adj_of_lt (by omega) hji]
  rw [SimpleGraph.isSimpleClosedCurve_iff]
  exact ⟨by omega, SimpleGraph.injective_of_cycleGraph_adj_iff hl hadj, hadj⟩

private lemma digitalGridGraph_two_one_adj_iff {p q : Fin 2 → ℤ} :
    (SimpleGraph.digitalGridGraph 2 1).Adj p q ↔
      (p 0 - q 0 = 1 ∧ p 1 = q 1) ∨ (p 0 - q 0 = -1 ∧ p 1 = q 1) ∨
        (p 0 = q 0 ∧ p 1 - q 1 = 1) ∨ (p 0 = q 0 ∧ p 1 - q 1 = -1) := by
  rw [SimpleGraph.digitalGridGraph_one, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
    Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Fin.sum_univ_two]
  simp only [Fin.isValue, Pi.sub_apply]
  omega

private lemma digitalGridGraph_two_one_adj_bounds {p q : Fin 2 → ℤ}
    (h : (SimpleGraph.digitalGridGraph 2 1).Adj p q) :
    -1 ≤ (p 0 - q 0) + (p 1 - q 1) ∧ (p 0 - q 0) + (p 1 - q 1) ≤ 1 ∧
      -1 ≤ (p 0 - q 0) - (p 1 - q 1) ∧ (p 0 - q 0) - (p 1 - q 1) ≤ 1 := by
  rw [digitalGridGraph_two_one_adj_iff] at h
  omega

private lemma digitalGridGraph_two_one_not_adj_of_ne {p q : Fin 2 → ℤ} (hne : p ≠ q)
    (hna : ¬ (SimpleGraph.digitalGridGraph 2 1).Adj p q) :
    (p 0 - q 0) + (p 1 - q 1) ≤ -2 ∨ 2 ≤ (p 0 - q 0) + (p 1 - q 1) ∨
      (p 0 - q 0) - (p 1 - q 1) ≤ -2 ∨ 2 ≤ (p 0 - q 0) - (p 1 - q 1) := by
  rw [ne_eq, funext_iff, Fin.forall_fin_two] at hne
  rw [digitalGridGraph_two_one_adj_iff] at hna
  omega

private lemma digitalGridGraph_two_two_adj_iff {p q : Fin 2 → ℤ} :
    (SimpleGraph.digitalGridGraph 2 2).Adj p q ↔
      (p 0 ≠ q 0 ∨ p 1 ≠ q 1) ∧
        (-1 ≤ p 0 - q 0 ∧ p 0 - q 0 ≤ 1) ∧ (-1 ≤ p 1 - q 1 ∧ p 1 - q 1 ≤ 1) := by
  rw [SimpleGraph.digitalGridGraph_adj, Combinatorics.Grid.intLInfDist_le_iff, Fin.forall_fin_two]
  have hne : p ≠ q ↔ p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
    rw [ne_eq, funext_iff, Fin.forall_fin_two]
    tauto
  have hl1 : Combinatorics.Grid.intL1Dist p q =
      (p 0 - q 0).natAbs + (p 1 - q 1).natAbs := by
    rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Fin.sum_univ_two]
    rfl
  rw [hne, hl1]
  omega

end LatticeTransfers

/-! ### 2. Allowable Cycle Lengths for $t = 1$ ($k = 4$ and $k = 2n$) -/

section ParameterOneCycles

private lemma normalize_sc6_two_one {s : Fin 6 → (Fin 2 → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph 2 1).IsSimpleClosedCurve 6 s) :
    ∃ w : Fin 6 → (Fin 2 → ℤ),
      (SimpleGraph.digitalGridGraph 2 1).IsSimpleClosedCurve 6 w ∧ w 0 = 0 ∧ 0 < w 1 0 := by
  have hu : ∃ u : Fin 6 → (Fin 2 → ℤ),
      (SimpleGraph.digitalGridGraph 2 1).IsSimpleClosedCurve 6 u ∧ u 0 = 0 :=
    ⟨SimpleGraph.digitalGridTranslateIso 1 (-s 0) ∘ s,
      isSimpleClosedCurve_comp_iso (SimpleGraph.digitalGridTranslateIso 1 (-s 0)) hs, by simp⟩
  obtain ⟨u, hu_sc, hu0⟩ := hu
  have hv : ∃ v : Fin 6 → (Fin 2 → ℤ),
      (SimpleGraph.digitalGridGraph 2 1).IsSimpleClosedCurve 6 v ∧ v 0 = 0 ∧ v 1 0 ≠ 0 := by
    by_cases h : u 1 0 = 0
    · refine ⟨SimpleGraph.digitalGridSwapCoordIso 1 (Equiv.swap 0 1) ∘ u,
        isSimpleClosedCurve_comp_iso (SimpleGraph.digitalGridSwapCoordIso 1 (Equiv.swap 0 1)) hu_sc,
        by ext k; simp [hu0], ?_⟩
      have hadj : (SimpleGraph.digitalGridGraph 2 1).Adj (u 0) (u 1) :=
        ((SimpleGraph.isSimpleClosedCurve_iff.mp hu_sc).2.2 0 1).mpr (by decide)
      rw [digitalGridGraph_two_one_adj_iff, hu0] at hadj
      simp only [Fin.isValue, Pi.zero_apply, h, Function.comp_apply,
        SimpleGraph.digitalGridSwapCoordIso_apply, Equiv.symm_swap, Equiv.swap_apply_left]
        at hadj ⊢
      omega
    · exact ⟨u, hu_sc, hu0, h⟩
  obtain ⟨v, hv_sc, hv0, hv1_ne0⟩ := hv
  by_cases h : 0 ≤ v 1 0
  · exact ⟨v, hv_sc, hv0, by omega⟩
  · refine ⟨digitalGridFlipCoordIso 1 0 ∘ v,
      isSimpleClosedCurve_comp_iso (digitalGridFlipCoordIso 1 0) hv_sc, ?_, ?_⟩
    · ext k; by_cases hk : k = 0 <;> simp [hv0, hk]
    · simp only [Function.comp_apply, digitalGridFlipCoordIso_apply, Function.update_self]
      omega

/-- **Non-existence of $SC_4^{2, 6}$**: the planar $4$-adjacency graph
`SimpleGraph.digitalGridGraph 2 1` contains no simple closed $6$-curve. -/
theorem not_exists_isSimpleClosedCurve_digitalGridGraph_two_one_six :
    ¬ ∃ s : Fin 6 → (Fin 2 → ℤ), (SimpleGraph.digitalGridGraph 2 1).IsSimpleClosedCurve 6 s := by
  rintro ⟨s, hs⟩
  obtain ⟨w, hw, hw0, hw1_pos⟩ := normalize_sc6_two_one hs
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hw
  have hne02 : w 0 ≠ w 2 := fun h ↦ absurd (hw.2.1 h) (by decide)
  have hne03 : w 0 ≠ w 3 := fun h ↦ absurd (hw.2.1 h) (by decide)
  have hne04 : w 0 ≠ w 4 := fun h ↦ absurd (hw.2.1 h) (by decide)
  have hne14 : w 1 ≠ w 4 := fun h ↦ absurd (hw.2.1 h) (by decide)
  have hne15 : w 1 ≠ w 5 := fun h ↦ absurd (hw.2.1 h) (by decide)
  have hne25 : w 2 ≠ w 5 := fun h ↦ absurd (hw.2.1 h) (by decide)
  have hadj01 := digitalGridGraph_two_one_adj_iff.mp ((hw.2.2 0 1).mpr (by decide))
  have hadj05 := digitalGridGraph_two_one_adj_iff.mp ((hw.2.2 0 5).mpr (by decide))
  have hadj12 := digitalGridGraph_two_one_adj_iff.mp ((hw.2.2 1 2).mpr (by decide))
  have hadj45 := digitalGridGraph_two_one_adj_iff.mp ((hw.2.2 4 5).mpr (by decide))
  have hb23 := digitalGridGraph_two_one_adj_bounds ((hw.2.2 2 3).mpr (by decide))
  have hb34 := digitalGridGraph_two_one_adj_bounds ((hw.2.2 3 4).mpr (by decide))
  have hna03 := digitalGridGraph_two_one_not_adj_of_ne hne03 (by rw [hw.2.2 0 3]; decide)
  have hna14 := digitalGridGraph_two_one_not_adj_of_ne hne14 (by rw [hw.2.2 1 4]; decide)
  have hna25 := digitalGridGraph_two_one_not_adj_of_ne hne25 (by rw [hw.2.2 2 5]; decide)
  rw [ne_eq, funext_iff, Fin.forall_fin_two] at hne02 hne04 hne15
  simp only [Fin.isValue, hw0, Pi.zero_apply] at *
  omega

private def scRectCycle2D (a : ℕ) (i : Fin (2 * a + 4)) : Fin 2 → ℤ :=
  if i.val ≤ a then ![(i.val : ℤ), 0]
  else if i.val = a + 1 then ![(a : ℤ), 1]
  else if i.val ≤ 2 * a + 2 then ![(2 * a + 2 : ℤ) - (i.val : ℤ), 2]
  else ![0, 1]

private lemma scRectCycle2D_coords (a : ℕ) (i : Fin (2 * a + 4)) :
    (i.val ≤ a ∧ scRectCycle2D a i 0 = i.val ∧ scRectCycle2D a i 1 = 0) ∨
      (i.val = a + 1 ∧ scRectCycle2D a i 0 = a ∧ scRectCycle2D a i 1 = 1) ∨
      (a + 2 ≤ i.val ∧ i.val ≤ 2 * a + 2 ∧
        scRectCycle2D a i 0 = (2 * a + 2 : ℤ) - i.val ∧ scRectCycle2D a i 1 = 2) ∨
      (i.val = 2 * a + 3 ∧ scRectCycle2D a i 0 = 0 ∧ scRectCycle2D a i 1 = 1) := by
  have hi := i.isLt
  dsimp only [scRectCycle2D]
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl, rfl⟩))

private lemma isSimpleClosedCurve_scRectCycle2D {a : ℕ} (ha : 2 ≤ a) :
    (SimpleGraph.digitalGridGraph 2 1).IsSimpleClosedCurve (2 * a + 4) (scRectCycle2D a) := by
  refine isSimpleClosedCurve_of_lt (by omega) fun i j hij ↦ ?_
  rw [digitalGridGraph_two_one_adj_iff]
  rcases scRectCycle2D_coords a i with
      ⟨hi, hx0, hy0⟩ | ⟨hi, hx0, hy0⟩ | ⟨hi1, hi2, hx0, hy0⟩ | ⟨hi, hx0, hy0⟩ <;>
    rcases scRectCycle2D_coords a j with
      ⟨hj, hx1, hy1⟩ | ⟨hj, hx1, hy1⟩ | ⟨hj1, hj2, hx1, hy1⟩ | ⟨hj, hx1, hy1⟩ <;>
    rw [hx0, hy0, hx1, hy1] <;> omega

/-- **Allowable lengths of $SC_4^{2, l}$ in $(\mathbb{Z}^2, 4)$**: a simple closed $4$-curve of
length $l$ exists in `SimpleGraph.digitalGridGraph 2 1` if and only if $4 \le l$, $l$ is even,
and $l \ne 6$. -/
theorem exists_isSimpleClosedCurve_digitalGridGraph_two_one_iff (l : ℕ) :
    (∃ s : Fin l → (Fin 2 → ℤ), (SimpleGraph.digitalGridGraph 2 1).IsSimpleClosedCurve l s) ↔
      4 ≤ l ∧ Even l ∧ l ≠ 6 := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(SimpleGraph.isSimpleClosedCurve_iff.mp hs).1,
      even_length_of_isSimpleClosedCurve_digitalGridGraph_one hs, ?_⟩
    rintro rfl
    exact not_exists_isSimpleClosedCurve_digitalGridGraph_two_one_six ⟨s, hs⟩
  · rintro ⟨hl4, ⟨k, rfl⟩, hne6⟩
    rcases eq_or_ne k 2 with rfl | hk2
    · exact ⟨scFourCycle 2 1 (by decide) (by decide) (by decide),
        isSimpleClosedCurve_scFourCycle 2 1 (by decide) (by decide) (by decide)⟩
    · have hk4 : 4 ≤ k := by omega
      exact isSimpleClosedCurve_cast_length (by omega : 2 * (k - 2) + 4 = k + k)
        (isSimpleClosedCurve_scRectCycle2D (a := k - 2) (by omega))

private def scSixCycle3D6 : Fin 6 → (Fin 3 → ℤ)
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![1, 1, 0]
  | 3 => ![1, 1, 1]
  | 4 => ![0, 1, 1]
  | 5 => ![0, 0, 1]

private lemma isSimpleClosedCurve_scSixCycle3D6 :
    (SimpleGraph.digitalGridGraph 3 1).IsSimpleClosedCurve 6 scSixCycle3D6 := by
  rw [SimpleGraph.isSimpleClosedCurve_iff]
  refine ⟨by decide, fun i j h ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [scSixCycle3D6, funext_iff, Fin.forall_fin_succ]
  · fin_cases i <;> fin_cases j <;> decide

/-- **Allowable lengths of $SC_{2n}^{n, l}$ in $(\mathbb{Z}^n, 2n)$ for $n \ge 3$**: for every
dimension $n \ge 3$, a simple closed $2n$-curve of length $l$ exists in
`SimpleGraph.digitalGridGraph n 1` if and only if $4 \le l$ and $l$ is even. -/
theorem exists_isSimpleClosedCurve_digitalGridGraph_one_iff {n : ℕ} (hn : 3 ≤ n) (l : ℕ) :
    (∃ s : Fin l → (Fin n → ℤ), (SimpleGraph.digitalGridGraph n 1).IsSimpleClosedCurve l s) ↔
      4 ≤ l ∧ Even l := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨(SimpleGraph.isSimpleClosedCurve_iff.mp hs).1,
      even_length_of_isSimpleClosedCurve_digitalGridGraph_one hs⟩
  · rintro ⟨hl4, heven⟩
    rcases eq_or_ne l 6 with rfl | hne6
    · exact ⟨zeroPadLattice ∘ scSixCycle3D6,
        isSimpleClosedCurve_zeroPadLattice hn isSimpleClosedCurve_scSixCycle3D6⟩
    · obtain ⟨s, hs⟩ :=
        (exists_isSimpleClosedCurve_digitalGridGraph_two_one_iff l).mpr ⟨hl4, heven, hne6⟩
      exact ⟨zeroPadLattice ∘ s, isSimpleClosedCurve_zeroPadLattice (by omega : 2 ≤ n) hs⟩

/-- In every planar $4$-cycle $SC_4^{2, 4}$ (`s : Fin 4 → (Fin 2 → ℤ)`), the opposite vertices
`s 0` and `s 2` are distinct, non-adjacent in `SimpleGraph.digitalGridGraph 2 1`, and have
$\ell_\infty$-distance at most $1$ and $\ell_1$-distance equal to $2$. -/
theorem exists_close_nonAdj_of_isSimpleClosedCurve_two_one_four {s : Fin 4 → (Fin 2 → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph 2 1).IsSimpleClosedCurve 4 s) :
    s 0 ≠ s 2 ∧
      ¬ (SimpleGraph.digitalGridGraph 2 1).Adj (s 0) (s 2) ∧
      Combinatorics.Grid.intLInfDist (s 0) (s 2) ≤ 1 ∧
      Combinatorics.Grid.intL1Dist (s 0) (s 2) = 2 := by
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hs
  have hne02 : s 0 ≠ s 2 := hs.2.1.ne (by decide)
  have hne13 : s 1 ≠ s 3 := hs.2.1.ne (by decide)
  have hna02 : ¬ (SimpleGraph.digitalGridGraph 2 1).Adj (s 0) (s 2) := by
    rw [hs.2.2 0 2]; decide
  have hadj01 := digitalGridGraph_two_one_adj_iff.mp ((hs.2.2 0 1).mpr (by decide))
  have hadj12 := digitalGridGraph_two_one_adj_iff.mp ((hs.2.2 1 2).mpr (by decide))
  have hb23 := digitalGridGraph_two_one_adj_bounds ((hs.2.2 2 3).mpr (by decide))
  have hb30 := digitalGridGraph_two_one_adj_bounds ((hs.2.2 3 0).mpr (by decide))
  have hne02' : s 0 0 ≠ s 2 0 ∨ s 0 1 ≠ s 2 1 := by
    rw [ne_eq, funext_iff, Fin.forall_fin_two] at hne02
    tauto
  have hne13' : s 1 0 ≠ s 3 0 ∨ s 1 1 ≠ s 3 1 := by
    rw [ne_eq, funext_iff, Fin.forall_fin_two] at hne13
    tauto
  have hgeom :
      (-1 ≤ s 0 0 - s 2 0 ∧ s 0 0 - s 2 0 ≤ 1) ∧
      (-1 ≤ s 0 1 - s 2 1 ∧ s 0 1 - s 2 1 ≤ 1) ∧
      ((s 0 - s 2) 0).natAbs + ((s 0 - s 2) 1).natAbs = 2 := by
    simp only [Pi.sub_apply]
    rcases hadj01 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hadj12 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      omega
  refine ⟨hne02, hna02, ?_, ?_⟩
  · rw [Combinatorics.Grid.intLInfDist_le_iff, Fin.forall_fin_two]
    omega
  · rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Fin.sum_univ_two]
    exact hgeom.2.2

end ParameterOneCycles

/-! ### 3. Allowable Cycle Lengths for $k = 8$ ($n = 2$) and $SC_8^{2, 4}$ Edge Geometry -/

section PlanarEightAdjacencyCycles

private def scEvenCycle2D (m : ℕ) (i : Fin (2 * m)) : Fin 2 → ℤ :=
  if i.val = 0 then ![0, 0]
  else if i.val ≤ m - 1 then ![(i.val : ℤ), 1]
  else if i.val = m then ![(m : ℤ), 0]
  else ![(2 * m : ℤ) - (i.val : ℤ), -1]

private lemma scEvenCycle2D_coords {m : ℕ} (hm : 3 ≤ m) (i : Fin (2 * m)) :
    (i.val = 0 ∧ scEvenCycle2D m i 0 = 0 ∧ scEvenCycle2D m i 1 = 0) ∨
      (1 ≤ i.val ∧ i.val ≤ m - 1 ∧ scEvenCycle2D m i 0 = i.val ∧ scEvenCycle2D m i 1 = 1) ∨
      (i.val = m ∧ scEvenCycle2D m i 0 = m ∧ scEvenCycle2D m i 1 = 0) ∨
      (m + 1 ≤ i.val ∧ i.val ≤ 2 * m - 1 ∧
        scEvenCycle2D m i 0 = (2 * m : ℤ) - i.val ∧ scEvenCycle2D m i 1 = -1) := by
  have hi := i.isLt
  dsimp only [scEvenCycle2D]
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, h2, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl⟩))

private lemma isSimpleClosedCurve_scEvenCycle2D {m : ℕ} (hm : 3 ≤ m) :
    (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve (2 * m) (scEvenCycle2D m) := by
  refine isSimpleClosedCurve_of_lt (by omega) fun i j hij ↦ ?_
  rw [digitalGridGraph_two_two_adj_iff]
  rcases scEvenCycle2D_coords hm i with
      ⟨hi, hx0, hy0⟩ | ⟨hi1, hi2, hx0, hy0⟩ | ⟨hi, hx0, hy0⟩ | ⟨hi1, hi2, hx0, hy0⟩ <;>
    rcases scEvenCycle2D_coords hm j with
      ⟨hj, hx1, hy1⟩ | ⟨hj1, hj2, hx1, hy1⟩ | ⟨hj, hx1, hy1⟩ | ⟨hj1, hj2, hx1, hy1⟩ <;>
    rw [hx0, hy0, hx1, hy1] <;> omega

private def scOddCycle2D (m : ℕ) (i : Fin (2 * m + 1)) : Fin 2 → ℤ :=
  if i.val = 0 then ![0, 0]
  else if i.val ≤ m - 2 then ![(i.val : ℤ), 1]
  else if i.val = m - 1 then ![(m : ℤ) - 1, 2]
  else if i.val = m then ![(m : ℤ), 1]
  else if i.val = m + 1 then ![(m : ℤ), 0]
  else ![(2 * m + 1 : ℤ) - (i.val : ℤ), -1]

private lemma scOddCycle2D_coords {m : ℕ} (hm : 3 ≤ m) (i : Fin (2 * m + 1)) :
    (i.val = 0 ∧ scOddCycle2D m i 0 = 0 ∧ scOddCycle2D m i 1 = 0) ∨
      (1 ≤ i.val ∧ i.val ≤ m - 2 ∧ scOddCycle2D m i 0 = i.val ∧ scOddCycle2D m i 1 = 1) ∨
      (i.val = m - 1 ∧ scOddCycle2D m i 0 = (m : ℤ) - 1 ∧ scOddCycle2D m i 1 = 2) ∨
      (i.val = m ∧ scOddCycle2D m i 0 = m ∧ scOddCycle2D m i 1 = 1) ∨
      (i.val = m + 1 ∧ scOddCycle2D m i 0 = m ∧ scOddCycle2D m i 1 = 0) ∨
      (m + 2 ≤ i.val ∧ i.val ≤ 2 * m ∧
        scOddCycle2D m i 0 = (2 * m + 1 : ℤ) - i.val ∧ scOddCycle2D m i 1 = -1) := by
  have hi := i.isLt
  dsimp only [scOddCycle2D]
  split_ifs with h1 h2 h3 h4 h5
  · exact Or.inl ⟨h1, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, h2, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl⟩))))

private lemma isSimpleClosedCurve_scOddCycle2D {m : ℕ} (hm : 3 ≤ m) :
    (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve (2 * m + 1) (scOddCycle2D m) := by
  refine isSimpleClosedCurve_of_lt (by omega) fun i j hij ↦ ?_
  rw [digitalGridGraph_two_two_adj_iff]
  rcases scOddCycle2D_coords hm i with
      ⟨hi, hx0, hy0⟩ | ⟨hi1, hi2, hx0, hy0⟩ | ⟨hi, hx0, hy0⟩ |
        ⟨hi, hx0, hy0⟩ | ⟨hi, hx0, hy0⟩ | ⟨hi1, hi2, hx0, hy0⟩ <;>
    rcases scOddCycle2D_coords hm j with
      ⟨hj, hx1, hy1⟩ | ⟨hj1, hj2, hx1, hy1⟩ | ⟨hj, hx1, hy1⟩ |
        ⟨hj, hx1, hy1⟩ | ⟨hj, hx1, hy1⟩ | ⟨hj1, hj2, hx1, hy1⟩ <;>
    rw [hx0, hy0, hx1, hy1] <;> omega

/-- **Allowable lengths of $SC_8^{2, l}$ in $(\mathbb{Z}^2, 8)$**: a simple closed $8$-curve of
length $l$ exists in `SimpleGraph.digitalGridGraph 2 2` if and only if $4 \le l$ and $l \ne 5$. -/
theorem exists_isSimpleClosedCurve_digitalGridGraph_two_two_iff (l : ℕ) :
    (∃ s : Fin l → (Fin 2 → ℤ), (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve l s) ↔
      4 ≤ l ∧ l ≠ 5 := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(SimpleGraph.isSimpleClosedCurve_iff.mp hs).1, ?_⟩
    rintro rfl
    exact not_exists_isSimpleClosedCurve_digitalGridGraph_two_two_five ⟨s, hs⟩
  · rintro ⟨hl4, hne5⟩
    rcases eq_or_ne l 4 with rfl | hne4
    · exact ⟨scFourCycle 2 2 (by decide) (by decide) le_rfl,
        isSimpleClosedCurve_scFourCycle 2 2 (by decide) (by decide) le_rfl⟩
    · have hl6 : 6 ≤ l := by omega
      rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
      · exact isSimpleClosedCurve_cast_length rfl (isSimpleClosedCurve_scEvenCycle2D (by omega))
      · exact isSimpleClosedCurve_cast_length rfl (isSimpleClosedCurve_scOddCycle2D (by omega))

/-- Every edge of any planar $8$-adjacency $4$-cycle $SC_8^{2, 4}$ is strictly diagonal:
for any `s : Fin 4 → (Fin 2 → ℤ)` satisfying `IsSimpleClosedCurve 4 s` in
`SimpleGraph.digitalGridGraph 2 2`, any two distinct $\ell_\infty$-close points `s i ≠ s j`
satisfy `intL1Dist (s i) (s j) = 2`. -/
theorem intL1Dist_eq_two_of_isSimpleClosedCurve_two_two_four {s : Fin 4 → (Fin 2 → ℤ)}
    (hs : (SimpleGraph.digitalGridGraph 2 2).IsSimpleClosedCurve 4 s) {i j : Fin 4}
    (hne : s i ≠ s j) (hinf : Combinatorics.Grid.intLInfDist (s i) (s j) ≤ 1) :
    Combinatorics.Grid.intL1Dist (s i) (s j) = 2 := by
  have hadj_ij : (SimpleGraph.digitalGridGraph 2 2).Adj (s i) (s j) := by
    rw [SimpleGraph.digitalGridGraph_adj]
    exact ⟨hne, hinf, (Combinatorics.Grid.intL1Dist_le_mul_intLInfDist (s i) (s j)).trans
      (by omega)⟩
  rw [SimpleGraph.isSimpleClosedCurve_iff] at hs
  have hcyc : (SimpleGraph.cycleGraph 4).Adj i j := (hs.2.2 i j).mp hadj_ij
  have hadj01 := digitalGridGraph_two_two_adj_iff.mp ((hs.2.2 0 1).mpr (by decide))
  have hadj12 := digitalGridGraph_two_two_adj_iff.mp ((hs.2.2 1 2).mpr (by decide))
  have hadj23 := digitalGridGraph_two_two_adj_iff.mp ((hs.2.2 2 3).mpr (by decide))
  have hadj30 := digitalGridGraph_two_two_adj_iff.mp ((hs.2.2 3 0).mpr (by decide))
  have hne02 : s 0 0 ≠ s 2 0 ∨ s 0 1 ≠ s 2 1 := by
    have h := hs.2.1.ne (by decide : (0 : Fin 4) ≠ 2)
    rw [ne_eq, funext_iff, Fin.forall_fin_two] at h
    tauto
  have hne13 : s 1 0 ≠ s 3 0 ∨ s 1 1 ≠ s 3 1 := by
    have h := hs.2.1.ne (by decide : (1 : Fin 4) ≠ 3)
    rw [ne_eq, funext_iff, Fin.forall_fin_two] at h
    tauto
  have hna02 : ¬ (SimpleGraph.digitalGridGraph 2 2).Adj (s 0) (s 2) := by
    rw [hs.2.2 0 2]; decide
  have hna13 : ¬ (SimpleGraph.digitalGridGraph 2 2).Adj (s 1) (s 3) := by
    rw [hs.2.2 1 3]; decide
  rw [digitalGridGraph_two_two_adj_iff] at hna02 hna13
  have hall :
      Combinatorics.Grid.intL1Dist (s 0) (s 1) = 2 ∧
      Combinatorics.Grid.intL1Dist (s 1) (s 2) = 2 ∧
      Combinatorics.Grid.intL1Dist (s 2) (s 3) = 2 ∧
      Combinatorics.Grid.intL1Dist (s 3) (s 0) = 2 := by
    simp only [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def,
      Fin.sum_univ_two, Fin.isValue, Pi.sub_apply]
    omega
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd hcyc (by decide)
    | exact hall.1
    | exact (Combinatorics.Grid.intL1Dist_comm _ _).trans hall.1
    | exact hall.2.1
    | exact (Combinatorics.Grid.intL1Dist_comm _ _).trans hall.2.1
    | exact hall.2.2.1
    | exact (Combinatorics.Grid.intL1Dist_comm _ _).trans hall.2.2.1
    | exact hall.2.2.2
    | exact (Combinatorics.Grid.intL1Dist_comm _ _).trans hall.2.2.2

end PlanarEightAdjacencyCycles

end Papers.arxiv_2309_01438
