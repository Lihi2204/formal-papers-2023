module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09652.Defs
public import Papers.arxiv_2302_09652.BlackboardLowerBounds

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Layered Obstacle Graph for `+k`-Spanner Lower Bounds

This support module constructs the deterministic quadratic-weight layered obstacle graph
`AbboudV k d q` with bipartite `K_{M, M}` port-switching gadgets, proves pairwise disjointness of
all `(k + 1)^(2 d) * q^(4 d)` canonical bundles `abBundle p`, establishes exact canonical walk
length (`canonLen_eq`, `sqNormΔ_eq_sum`), 1D integer strict convexity, polynomial vertex count
`O_{k, d}(q^(3 d + 2))`, and simple-path compression into `MacroWalk` for
`Papers.arxiv_2302_09652.AbboudBodwin`.
-/

public section

namespace Papers.arxiv_2302_09652

open SimpleGraph

section AbboudBodwinConstruction

/-- Grid side length `R = 2 (k + 1) q`. -/
abbrev abR (k q : ℕ) : ℕ := 2 * (k + 1) * q

/-- `d`-dimensional grid point in `[R]^d`. -/
abbrev AbVec (d R : ℕ) : Type := Fin d → Fin R

/-- Squared Euclidean distance `‖u - v‖₂²` on `[R]^d` (as a natural number). -/
@[expose] def abSqDist {d R : ℕ} (u v : AbVec d R) : ℕ :=
  ∑ c : Fin d, ((u c : ℤ) - (v c : ℤ)).natAbs ^ 2

private lemma abSqDist_le {d R : ℕ} (u v : AbVec d R) :
    abSqDist u v ≤ d * R ^ 2 := by
  unfold abSqDist
  calc ∑ c : Fin d, ((u c : ℤ) - (v c : ℤ)).natAbs ^ 2
      ≤ ∑ _c : Fin d, R ^ 2 := Finset.sum_le_sum fun c _ ↦ by
        have h1 : ((u c : ℤ) - (v c : ℤ)).natAbs ≤ R := by
          have hu : (u c).1 < R := (u c).2
          have hv : (v c).1 < R := (v c).2
          omega
        exact Nat.pow_le_pow_left h1 2
    _ = d * R ^ 2 := by simp

/-- Sum representation of `abSqDist` with reversed difference orientation. -/
theorem abSqDist_eq_sum_sub {d R : ℕ} (u v : AbVec d R) :
    abSqDist u v = ∑ c : Fin d, (((v c).1 : ℤ) - ((u c).1 : ℤ)).natAbs ^ 2 := by
  unfold abSqDist
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Int.natAbs_neg]; congr 2; ring

/-- Base subdivision length `W₀ = 2 (k + 1)² d R² + 2 (k + 1) + k + 2`, large enough that taking
even one extra long edge (`2 k + 3` long edges) exceeds every canonical path length by `> k`. -/
@[expose] def abW0 (k d q : ℕ) : ℕ :=
  2 * (k + 1) * (k + 1) * d * (abR k q) ^ 2 + 2 * (k + 1) + k + 2

/-- Directed long-edge label `(s, x, y, z)` between layer `s` and layer `s + 1`.
When `s` is even, the edge moves `(x, y) → (z, y)`; when `s` is odd, it moves `(x, y) → (x, z)`. -/
abbrev LongEdge (k d q : ℕ) : Type :=
  Fin (2 * (k + 1)) × AbVec d (abR k q) × AbVec d (abR k q) × AbVec d (abR k q)

/-- Exact subdivision length of long edge `e`: `W₀ + (k + 1) * ‖Δ‖₂²`. -/
@[expose] def longWeight (k d q : ℕ) (e : LongEdge k d q) : ℕ :=
  abW0 k d q +
    (k + 1) * (if e.1.1 % 2 = 0 then abSqDist e.2.1 e.2.2.2 else abSqDist e.2.2.1 e.2.2.2)

/-- Weight of an even-layer long edge depends on the `x`-displacement. -/
theorem longWeight_of_even {k d q : ℕ} (e : LongEdge k d q) (h : e.1.1 % 2 = 0) :
    longWeight k d q e = abW0 k d q + (k + 1) * abSqDist e.2.1 e.2.2.2 := by
  simp [longWeight, h]

/-- Weight of an odd-layer long edge depends on the `y`-displacement. -/
theorem longWeight_of_odd {k d q : ℕ} (e : LongEdge k d q) (h : e.1.1 % 2 ≠ 0) :
    longWeight k d q e = abW0 k d q + (k + 1) * abSqDist e.2.2.1 e.2.2.2 := by
  simp [longWeight, h]

theorem abW0_le_longWeight (k d q : ℕ) (e : LongEdge k d q) :
    abW0 k d q ≤ longWeight k d q e := Nat.le_add_right _ _

private lemma four_le_longWeight (k d q : ℕ) (e : LongEdge k d q) :
    4 ≤ longWeight k d q e := by
  have h1 : 4 ≤ abW0 k d q := by unfold abW0; omega
  exact h1.trans (abW0_le_longWeight k d q e)

private lemma longWeight_le_max (k d q : ℕ) (e : LongEdge k d q) :
    longWeight k d q e ≤ abW0 k d q + (k + 1) * (d * (abR k q) ^ 2) := by
  unfold longWeight
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
  split_ifs
  · exact abSqDist_le _ _
  · exact abSqDist_le _ _

/-- Non-subdivision ("macro") vertices of the layered obstacle graph:
`mSrc` (layer `0`), `mDst` (layer `2(k+1)`), `mIn` and `mOut` (internal layers `1, …, 2k+1`). -/
abbrev MacroV (k d q : ℕ) : Type :=
  (AbVec d (abR k q) × AbVec d (abR k q)) ⊕
  (AbVec d (abR k q) × AbVec d (abR k q)) ⊕
  (Fin (2 * (k + 1) - 1) × AbVec d (abR k q) × AbVec d (abR k q) × AbVec d (abR k q)) ⊕
  (Fin (2 * (k + 1) - 1) × AbVec d (abR k q) × AbVec d (abR k q) × AbVec d (abR k q))

/-- Source-layer (layer `0`) macro-vertex labeled by coordinate pair `(x, y)`. -/
abbrev mSrc {k d q : ℕ} (x y : AbVec d (abR k q)) : MacroV k d q :=
  Sum.inl (x, y)

/-- Destination-layer (layer `2(k+1)`) macro-vertex labeled by coordinate pair `(x, y)`. -/
abbrev mDst {k d q : ℕ} (x y : AbVec d (abR k q)) : MacroV k d q :=
  Sum.inr (Sum.inl (x, y))

/-- Internal incoming port macro-vertex at layer `t + 1` with label `(x, y, a)`. -/
abbrev mIn {k d q : ℕ} (t : Fin (2 * (k + 1) - 1))
    (x y a : AbVec d (abR k q)) : MacroV k d q :=
  Sum.inr (Sum.inr (Sum.inl (t, x, y, a)))

/-- Internal outgoing port macro-vertex at layer `t + 1` with label `(x, y, b)`. -/
abbrev mOut {k d q : ℕ} (t : Fin (2 * (k + 1) - 1))
    (x y b : AbVec d (abR k q)) : MacroV k d q :=
  Sum.inr (Sum.inr (Sum.inr (t, x, y, b)))

/-- Layer index `0, 1, …, 2(k+1)` of a macro-vertex. -/
@[expose] def mLayer {k d q : ℕ} : MacroV k d q → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 2 * (k + 1)
  | Sum.inr (Sum.inr (Sum.inl (t, _, _, _))) => t.1 + 1
  | Sum.inr (Sum.inr (Sum.inr (t, _, _, _))) => t.1 + 1

/-- Source macro-vertices lie at layer `0`. -/
theorem mLayer_mSrc {k d q : ℕ} (x y : AbVec d (abR k q)) :
    mLayer (mSrc (k := k) (d := d) (q := q) x y) = 0 := rfl

/-- Destination macro-vertices lie at layer `2(k + 1)`. -/
theorem mLayer_mDst {k d q : ℕ} (x y : AbVec d (abR k q)) :
    mLayer (mDst (k := k) (d := d) (q := q) x y) = 2 * (k + 1) := rfl

/-- Destination macro-vertex constructor is injective in `(x, y)`. -/
theorem mDst_injective {k d q : ℕ} {x₁ y₁ x₂ y₂ : AbVec d (abR k q)}
    (h : mDst (k := k) (d := d) (q := q) x₁ y₁ = mDst x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  simpa [mDst] using h

/-- Start macro-vertex of long edge `e` (at layer `e.1.1`). -/
@[expose] def longStart {k d q : ℕ} (e : LongEdge k d q) : MacroV k d q :=
  if h0 : e.1.1 = 0 then mSrc e.2.1 e.2.2.1
  else mOut ⟨e.1.1 - 1, by omega⟩ e.2.1 e.2.2.1 e.2.2.2

/-- A long edge never starts at an incoming internal port `mIn`. -/
theorem longStart_ne_mIn {k d q : ℕ} (e : LongEdge k d q) (t : Fin (2 * (k + 1) - 1))
    (x y a : AbVec d (abR k q)) :
    longStart e ≠ mIn t x y a := by
  unfold longStart
  split_ifs <;> simp

/-- If `longStart e = mSrc x y`, then `e` starts at layer `0` with coordinates `(x, y)`. -/
theorem longStart_eq_mSrc {k d q : ℕ} {e : LongEdge k d q} {x y : AbVec d (abR k q)}
    (h : longStart e = mSrc x y) :
    e.1.1 = 0 ∧ e.2.1 = x ∧ e.2.2.1 = y := by
  unfold longStart at h
  by_cases h0 : e.1.1 = 0
  · simp only [h0, ↓reduceDIte, mSrc, Sum.inl.injEq, Prod.mk.injEq] at h
    exact ⟨h0, h.1, h.2⟩
  · simp [h0] at h

/-- If `longStart e = mOut t x y b`, then `e` starts at layer `t + 1` with label `(x, y, b)`. -/
theorem longStart_eq_mOut {k d q : ℕ} {e : LongEdge k d q} {t : Fin (2 * (k + 1) - 1)}
    {x y b : AbVec d (abR k q)} (h : longStart e = mOut t x y b) :
    e.1.1 = t.1 + 1 ∧ e.2.1 = x ∧ e.2.2.1 = y ∧ e.2.2.2 = b := by
  unfold longStart at h
  by_cases h0 : e.1.1 = 0
  · simp [h0] at h
  · simp only [h0, ↓reduceDIte, mOut, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨ht, hx, hy, hb⟩ := h
    have he1 : e.1.1 = t.1 + 1 := by
      have := congrArg Fin.val ht; dsimp only at this; omega
    exact ⟨he1, hx, hy, hb⟩

/-- End macro-vertex of long edge `e` (at layer `e.1.1 + 1`). -/
@[expose] def longEnd {k d q : ℕ} (e : LongEdge k d q) : MacroV k d q :=
  if he : e.1.1 + 1 = 2 * (k + 1) then mDst e.2.1 e.2.2.2
  else if e.1.1 % 2 = 0 then mIn ⟨e.1.1, by omega⟩ e.2.2.2 e.2.2.1 e.2.1
  else mIn ⟨e.1.1, by omega⟩ e.2.1 e.2.2.2 e.2.2.1

/-- A last-layer long edge ends at `mDst e.2.1 e.2.2.2`. -/
theorem longEnd_of_last {k d q : ℕ} {e : LongEdge k d q} (h : e.1.1 + 1 = 2 * (k + 1)) :
    longEnd e = mDst e.2.1 e.2.2.2 := by
  simp [longEnd, h]

/-- An interior even-layer long edge ends at `mIn ⟨e.1.1, _⟩ e.2.2.2 e.2.2.1 e.2.1`. -/
theorem longEnd_of_even {k d q : ℕ} {e : LongEdge k d q}
    (hlast : e.1.1 + 1 ≠ 2 * (k + 1)) (heven : e.1.1 % 2 = 0) :
    longEnd e = mIn ⟨e.1.1, by have := e.1.2; omega⟩ e.2.2.2 e.2.2.1 e.2.1 := by
  simp [longEnd, hlast, heven]

/-- An interior odd-layer long edge ends at `mIn ⟨e.1.1, _⟩ e.2.1 e.2.2.2 e.2.2.1`. -/
theorem longEnd_of_odd {k d q : ℕ} {e : LongEdge k d q}
    (hlast : e.1.1 + 1 ≠ 2 * (k + 1)) (hodd : e.1.1 % 2 ≠ 0) :
    longEnd e = mIn ⟨e.1.1, by have := e.1.2; omega⟩ e.2.1 e.2.2.2 e.2.2.1 := by
  simp [longEnd, hlast, hodd]

private lemma mLayer_longStart {k d q : ℕ} (e : LongEdge k d q) :
    mLayer (longStart e) = e.1.1 := by
  unfold longStart
  split_ifs with h0
  · simp [mLayer, h0]
  · simp only [mLayer]; omega

private lemma mLayer_longEnd {k d q : ℕ} (e : LongEdge k d q) :
    mLayer (longEnd e) = e.1.1 + 1 := by
  unfold longEnd
  split_ifs with he hpar
  · simp [mLayer, he]
  · simp [mLayer]
  · simp [mLayer]

private lemma longStart_ne_longEnd {k d q : ℕ} (e₁ e₂ : LongEdge k d q) :
    longStart e₁ ≠ longEnd e₂ := by
  unfold longStart longEnd
  split_ifs <;> simp

/-- Full vertex set of the deterministic obstacle graph: macro-vertices plus internal subdivision
vertices along every long edge `e`. -/
abbrev AbboudV (k d q : ℕ) : Type :=
  MacroV k d q ⊕ (Σ e : LongEdge k d q, Fin (longWeight k d q e - 1))

/-- Embed a macro-vertex into `AbboudV k d q`. -/
abbrev vMacro {k d q : ℕ} (u : MacroV k d q) : AbboudV k d q := Sum.inl u

/-- Embed an internal subdivision vertex along long edge `e` into `AbboudV k d q`. -/
abbrev vSub {k d q : ℕ} (e : LongEdge k d q) (i : Fin (longWeight k d q e - 1)) :
    AbboudV k d q := Sum.inr ⟨e, i⟩

/-- Vertices `0, 1, …, longWeight e` along the subdivided path of long edge `e`. -/
@[expose] def chainV {k d q : ℕ} (e : LongEdge k d q) (j : Fin (longWeight k d q e + 1)) :
    AbboudV k d q :=
  if h0 : j.1 = 0 then vMacro (longStart e)
  else if hw : j.1 = longWeight k d q e then vMacro (longEnd e)
  else vSub e ⟨j.1 - 1, by omega⟩

private lemma chainV_zero {k d q : ℕ} (e : LongEdge k d q) :
    chainV e ⟨0, Nat.succ_pos _⟩ = vMacro (longStart e) := by
  simp [chainV]

private lemma chainV_last {k d q : ℕ} (e : LongEdge k d q) :
    chainV e ⟨longWeight k d q e, Nat.lt_succ_self _⟩ = vMacro (longEnd e) := by
  have h4 := four_le_longWeight k d q e
  unfold chainV
  have hne : longWeight k d q e ≠ 0 := by omega
  simp [hne]

private lemma chainV_interior {k d q : ℕ} (e : LongEdge k d q)
    (i : Fin (longWeight k d q e - 1)) :
    chainV e ⟨i.1 + 1, by omega⟩ = vSub e i := by
  unfold chainV
  have hnew : i.1 + 1 ≠ longWeight k d q e := by omega
  simp [hnew]

private lemma chainV_injective {k d q : ℕ} (e : LongEdge k d q) :
    Function.Injective (chainV e) := by
  intro j₁ j₂ h
  have h4 := four_le_longWeight k d q e
  have hw0 : longWeight k d q e ≠ 0 := by omega
  unfold chainV at h
  by_cases h10 : j₁.1 = 0
  · by_cases h20 : j₂.1 = 0
    · exact Fin.ext (by omega)
    · by_cases h2w : j₂.1 = longWeight k d q e
      · simp only [h10, h2w, hw0, ↓reduceDIte, Sum.inl.injEq] at h
        exact absurd h (longStart_ne_longEnd e e)
      · simp only [h10, h20, h2w, ↓reduceDIte] at h
        exact absurd h (by simp)
  · by_cases h1w : j₁.1 = longWeight k d q e
    · by_cases h20 : j₂.1 = 0
      · simp only [h1w, h20, hw0, ↓reduceDIte, Sum.inl.injEq] at h
        exact absurd h.symm (longStart_ne_longEnd e e)
      · by_cases h2w : j₂.1 = longWeight k d q e
        · exact Fin.ext (by omega)
        · simp only [h1w, hw0, h20, h2w, ↓reduceDIte] at h
          exact absurd h (by simp)
    · by_cases h20 : j₂.1 = 0
      · simp only [h10, h1w, h20, ↓reduceDIte] at h
        exact absurd h (by simp)
      · by_cases h2w : j₂.1 = longWeight k d q e
        · simp only [h10, h1w, h2w, hw0, ↓reduceDIte] at h
          exact absurd h (by simp)
        · simp only [h10, h1w, h20, h2w, ↓reduceDIte, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq,
            true_and, Fin.mk.injEq] at h
          exact Fin.ext (by omega)

/-- Subdivided backbone graph `G₀` containing all subdivided long edges and zero short edges. -/
@[expose] def backboneGraph (k d q : ℕ) : SimpleGraph (AbboudV k d q) where
  Adj u v :=
    ∃ (e : LongEdge k d q) (j : Fin (longWeight k d q e)),
      (u = chainV e j.castSucc ∧ v = chainV e j.succ) ∨
      (u = chainV e j.succ ∧ v = chainV e j.castSucc)
  symm := ⟨fun _ _ ⟨e, j, h⟩ ↦
    ⟨e, j, h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨e, j, h⟩ ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (chainV_injective e (h1.symm.trans h2)) (by simp [Fin.ext_iff])
    · exact absurd (chainV_injective e (h1.symm.trans h2)) (by simp [Fin.ext_iff])⟩

/-- Canonical bundle index `p = (x₀, y₀, Δx, Δy)` with `x₀, y₀ ∈ [(k+1)q]^d` and `Δx, Δy ∈ [q]^d`.
There are `(k + 1)^{2 d} * q^{4 d}` bundles. -/
abbrev BundleIdx (k d q : ℕ) : Type :=
  (Fin d → Fin ((k + 1) * q)) × (Fin d → Fin ((k + 1) * q)) ×
  (Fin d → Fin q) × (Fin d → Fin q)

/-- Cardinality of `BundleIdx k d q` equals `(k + 1)^(2d) * q^(4d)`. -/
theorem card_bundleIdx (k d q : ℕ) :
    Fintype.card (BundleIdx k d q) = (k + 1) ^ (2 * d) * q ^ (4 * d) := by
  dsimp only [BundleIdx]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow]
  have h1 : (k + 1) ^ d * (k + 1) ^ d = (k + 1) ^ (2 * d) := by rw [← pow_add, two_mul]
  have h2 : q ^ d * q ^ d * q ^ d * q ^ d = q ^ (4 * d) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  calc (k + 1) ^ d * q ^ d * ((k + 1) ^ d * q ^ d * (q ^ d * q ^ d))
      = ((k + 1) ^ d * (k + 1) ^ d) * (q ^ d * q ^ d * q ^ d * q ^ d) := by ring
    _ = (k + 1) ^ (2 * d) * q ^ (4 * d) := by rw [h1, h2]

/-- `j`-th `x`-waypoint `x₀ + j * Δx` of bundle `p` (`0 ≤ j ≤ k + 1`). -/
@[expose] def wpX {k d q : ℕ} (p : BundleIdx k d q) (j : Fin (k + 2)) : AbVec d (abR k q) :=
  fun c ↦ ⟨(p.1 c).1 + j.1 * (p.2.2.1 c).1, by
    have hx : (p.1 c).1 < (k + 1) * q := (p.1 c).2
    have hΔ : (p.2.2.1 c).1 < q := (p.2.2.1 c).2
    have hj : j.1 ≤ k + 1 := by omega
    have hmul : j.1 * (p.2.2.1 c).1 ≤ (k + 1) * q := Nat.mul_le_mul hj hΔ.le
    have hR : abR k q = (k + 1) * q + (k + 1) * q := by unfold abR; ring
    omega⟩

/-- Coordinate value of `wpX`. -/
theorem wpX_val {k d q : ℕ} (p : BundleIdx k d q) (j : Fin (k + 2)) (c : Fin d) :
    (wpX p j c).1 = (p.1 c).1 + j.1 * (p.2.2.1 c).1 := rfl

/-- `j`-th `y`-waypoint `y₀ + j * Δy` of bundle `p` (`0 ≤ j ≤ k + 1`). -/
@[expose] def wpY {k d q : ℕ} (p : BundleIdx k d q) (j : Fin (k + 2)) : AbVec d (abR k q) :=
  fun c ↦ ⟨(p.2.1 c).1 + j.1 * (p.2.2.2 c).1, by
    have hy : (p.2.1 c).1 < (k + 1) * q := (p.2.1 c).2
    have hΔ : (p.2.2.2 c).1 < q := (p.2.2.2 c).2
    have hj : j.1 ≤ k + 1 := by omega
    have hmul : j.1 * (p.2.2.2 c).1 ≤ (k + 1) * q := Nat.mul_le_mul hj hΔ.le
    have hR : abR k q = (k + 1) * q + (k + 1) * q := by unfold abR; ring
    omega⟩

/-- Coordinate value of `wpY`. -/
theorem wpY_val {k d q : ℕ} (p : BundleIdx k d q) (j : Fin (k + 2)) (c : Fin d) :
    (wpY p j c).1 = (p.2.1 c).1 + j.1 * (p.2.2.2 c).1 := rfl

/-- IN-port traversed by bundle `p` at internal layer `t` (`0 ≤ t < 2(k+1) - 1`). -/
@[expose] def bIn {k d q : ℕ} (p : BundleIdx k d q) (t : Fin (2 * (k + 1) - 1)) : MacroV k d q :=
  if t.1 % 2 = 0 then
    mIn t (wpX p ⟨t.1 / 2 + 1, by omega⟩) (wpY p ⟨t.1 / 2, by omega⟩)
      (wpX p ⟨t.1 / 2, by omega⟩)
  else
    mIn t (wpX p ⟨t.1 / 2 + 1, by omega⟩) (wpY p ⟨t.1 / 2 + 1, by omega⟩)
      (wpY p ⟨t.1 / 2, by omega⟩)

/-- `bIn` at an even internal layer. -/
theorem bIn_of_even {k d q : ℕ} (p : BundleIdx k d q) (t : Fin (2 * (k + 1) - 1))
    (h : t.1 % 2 = 0) :
    bIn p t = mIn t (wpX p ⟨t.1 / 2 + 1, by omega⟩) (wpY p ⟨t.1 / 2, by omega⟩)
      (wpX p ⟨t.1 / 2, by omega⟩) := by
  simp [bIn, h]

/-- `bIn` at an odd internal layer. -/
theorem bIn_of_odd {k d q : ℕ} (p : BundleIdx k d q) (t : Fin (2 * (k + 1) - 1))
    (h : t.1 % 2 ≠ 0) :
    bIn p t = mIn t (wpX p ⟨t.1 / 2 + 1, by omega⟩) (wpY p ⟨t.1 / 2 + 1, by omega⟩)
      (wpY p ⟨t.1 / 2, by omega⟩) := by
  simp [bIn, h]

/-- OUT-port traversed by bundle `p` at internal layer `t` (`0 ≤ t < 2(k+1) - 1`). -/
@[expose] def bOut {k d q : ℕ} (p : BundleIdx k d q) (t : Fin (2 * (k + 1) - 1)) : MacroV k d q :=
  if hpar : t.1 % 2 = 0 then
    mOut t (wpX p ⟨t.1 / 2 + 1, by omega⟩) (wpY p ⟨t.1 / 2, by omega⟩)
      (wpY p ⟨t.1 / 2 + 1, by omega⟩)
  else
    mOut t (wpX p ⟨t.1 / 2 + 1, by omega⟩) (wpY p ⟨t.1 / 2 + 1, by omega⟩)
      (wpX p ⟨t.1 / 2 + 2, by omega⟩)

/-- `bOut` at an even internal layer. -/
theorem bOut_of_even {k d q : ℕ} (p : BundleIdx k d q) (t : Fin (2 * (k + 1) - 1))
    (h : t.1 % 2 = 0) :
    bOut p t = mOut t (wpX p ⟨t.1 / 2 + 1, by omega⟩) (wpY p ⟨t.1 / 2, by omega⟩)
      (wpY p ⟨t.1 / 2 + 1, by omega⟩) := by
  simp [bOut, h]

/-- `bOut` at an odd internal layer. -/
theorem bOut_of_odd {k d q : ℕ} (p : BundleIdx k d q) (t : Fin (2 * (k + 1) - 1))
    (h : t.1 % 2 ≠ 0) :
    bOut p t = mOut t (wpX p ⟨t.1 / 2 + 1, by omega⟩) (wpY p ⟨t.1 / 2 + 1, by omega⟩)
      (wpX p ⟨t.1 / 2 + 2, by omega⟩) := by
  simp [bOut, h]

private lemma bIn_ne_bOut {k d q : ℕ} (p₁ p₂ : BundleIdx k d q)
    (t₁ t₂ : Fin (2 * (k + 1) - 1)) : bIn p₁ t₁ ≠ bOut p₂ t₂ := by
  unfold bIn bOut; split_ifs <;> simp

/-- Bundle `B_p` consisting of the `2 k + 1` short `(bIn p t, bOut p t)` edges along the canonical
constant-velocity path of `p`. -/
@[expose] def abBundle {k d q : ℕ} (p : BundleIdx k d q) : SimpleGraph (AbboudV k d q) where
  Adj u v :=
    ∃ t : Fin (2 * (k + 1) - 1),
      (u = vMacro (bIn p t) ∧ v = vMacro (bOut p t)) ∨
      (u = vMacro (bOut p t) ∧ v = vMacro (bIn p t))
  symm := ⟨fun _ _ ⟨t, h⟩ ↦
    ⟨t, h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨t, h⟩ ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := h1.symm.trans h2; simp only [Sum.inl.injEq] at this; exact bIn_ne_bOut p p t t this
    · have := h1.symm.trans h2; simp only [Sum.inl.injEq] at this
      exact bIn_ne_bOut p p t t this.symm⟩

theorem backboneGraph_disjoint_abBundle {k d q : ℕ} (p : BundleIdx k d q) :
    Disjoint (backboneGraph k d q) (abBundle p) := by
  rw [disjoint_iff]
  ext u v
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
  rintro ⟨e, j, hback⟩ ⟨t, hbun⟩
  have hmacro : ∀ w : AbboudV k d q, (∃ m, w = vMacro m) → ¬ (∃ e' i, w = vSub e' i) := by
    rintro w ⟨m, rfl⟩ ⟨e', i, h⟩; simp at h
  have h4 := four_le_longWeight k d q e
  have hsub_end : (∃ e' i, chainV e j.castSucc = vSub e' i) ∨
      (∃ e' i, chainV e j.succ = vSub e' i) := by
    by_cases hj0 : j.1 = 0
    · right
      refine ⟨e, ⟨0, by omega⟩, ?_⟩
      rw [← chainV_interior e ⟨0, by omega⟩]
      congr 1; exact Fin.ext (by simp [hj0])
    · left
      refine ⟨e, ⟨j.1 - 1, by omega⟩, ?_⟩
      rw [← chainV_interior e ⟨j.1 - 1, by omega⟩]
      congr 1; exact Fin.ext (by simp; omega)
  have hu_m : ∃ m, u = vMacro m := by
    rcases hbun with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
  have hv_m : ∃ m, v = vMacro m := by
    rcases hbun with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, rfl⟩
  rcases hback with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hsub_end with h | h
    · exact hmacro _ hu_m h
    · exact hmacro _ hv_m h
  · rcases hsub_end with h | h
    · exact hmacro _ hv_m h
    · exact hmacro _ hu_m h

/-- Every short edge `(bIn p t, bOut p t)` uniquely determines `p`, so bundles are pairwise
edge-disjoint. -/
theorem abBundle_disjoint {k d q : ℕ} {p₁ p₂ : BundleIdx k d q} (hne : p₁ ≠ p₂) :
    Disjoint (abBundle p₁) (abBundle p₂) := by
  rw [disjoint_iff]
  ext u v
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
  rintro ⟨t₁, h1⟩ ⟨t₂, h2⟩
  have hpair : bIn p₁ t₁ = bIn p₂ t₂ ∧ bOut p₁ t₁ = bOut p₂ t₂ := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [Sum.inl.injEq] at ha hb; exact ⟨ha, hb⟩
    · simp only [Sum.inl.injEq] at ha; exact absurd ha (bIn_ne_bOut p₁ p₂ t₁ t₂)
    · simp only [Sum.inl.injEq] at ha; exact absurd ha.symm (bIn_ne_bOut p₂ p₁ t₂ t₁)
    · simp only [Sum.inl.injEq] at ha hb; exact ⟨hb, ha⟩
  obtain ⟨hin, hout⟩ := hpair
  -- First show `t₁ = t₂` by reading the `t` component of `bIn`.
  have ht_eq : t₁ = t₂ := by
    unfold bIn at hin
    split_ifs at hin <;>
      simp only [mIn, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hin <;>
      exact hin.1
  subst ht_eq
  -- Now recover `p₁ = p₂` coordinatewise from `(wpX, wpY)` at consecutive steps.
  have hp_eq : p₁ = p₂ := by
    unfold bIn at hin
    unfold bOut at hout
    by_cases hpar : t₁.1 % 2 = 0
    · simp only [hpar, ↓reduceIte, ↓reduceDIte, mIn, mOut, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq] at hin hout
      obtain ⟨_, hx1, hy0, hx0⟩ := hin
      obtain ⟨_, _, _, hy1⟩ := hout
      refine Prod.ext (funext fun c ↦ Fin.ext ?_) (Prod.ext (funext fun c ↦ Fin.ext ?_)
        (Prod.ext (funext fun c ↦ Fin.ext ?_) (funext fun c ↦ Fin.ext ?_)))
      · have a0 := congrArg Fin.val (congrFun hx0 c)
        have a1 := congrArg Fin.val (congrFun hx1 c)
        dsimp only [wpX] at a0 a1
        have hΔ : (p₁.2.2.1 c).1 = (p₂.2.2.1 c).1 := by
          have : (t₁.1 / 2 + 1) * (p₁.2.2.1 c).1 = t₁.1 / 2 * (p₁.2.2.1 c).1 + (p₁.2.2.1 c).1 := by
            ring
          have : (t₁.1 / 2 + 1) * (p₂.2.2.1 c).1 = t₁.1 / 2 * (p₂.2.2.1 c).1 + (p₂.2.2.1 c).1 := by
            ring
          omega
        rw [hΔ] at a0; omega
      · have b0 := congrArg Fin.val (congrFun hy0 c)
        have b1 := congrArg Fin.val (congrFun hy1 c)
        dsimp only [wpY] at b0 b1
        have hΔ : (p₁.2.2.2 c).1 = (p₂.2.2.2 c).1 := by
          have : (t₁.1 / 2 + 1) * (p₁.2.2.2 c).1 = t₁.1 / 2 * (p₁.2.2.2 c).1 + (p₁.2.2.2 c).1 := by
            ring
          have : (t₁.1 / 2 + 1) * (p₂.2.2.2 c).1 = t₁.1 / 2 * (p₂.2.2.2 c).1 + (p₂.2.2.2 c).1 := by
            ring
          omega
        rw [hΔ] at b0; omega
      · have a0 := congrArg Fin.val (congrFun hx0 c)
        have a1 := congrArg Fin.val (congrFun hx1 c)
        dsimp only [wpX] at a0 a1
        have : (t₁.1 / 2 + 1) * (p₁.2.2.1 c).1 = t₁.1 / 2 * (p₁.2.2.1 c).1 + (p₁.2.2.1 c).1 := by
          ring
        have : (t₁.1 / 2 + 1) * (p₂.2.2.1 c).1 = t₁.1 / 2 * (p₂.2.2.1 c).1 + (p₂.2.2.1 c).1 := by
          ring
        omega
      · have b0 := congrArg Fin.val (congrFun hy0 c)
        have b1 := congrArg Fin.val (congrFun hy1 c)
        dsimp only [wpY] at b0 b1
        have : (t₁.1 / 2 + 1) * (p₁.2.2.2 c).1 = t₁.1 / 2 * (p₁.2.2.2 c).1 + (p₁.2.2.2 c).1 := by
          ring
        have : (t₁.1 / 2 + 1) * (p₂.2.2.2 c).1 = t₁.1 / 2 * (p₂.2.2.2 c).1 + (p₂.2.2.2 c).1 := by
          ring
        omega
    · simp only [hpar, ↓reduceIte, ↓reduceDIte, mIn, mOut, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq] at hin hout
      obtain ⟨_, hx1, hy1, hy0⟩ := hin
      obtain ⟨_, _, _, hx2⟩ := hout
      refine Prod.ext (funext fun c ↦ Fin.ext ?_) (Prod.ext (funext fun c ↦ Fin.ext ?_)
        (Prod.ext (funext fun c ↦ Fin.ext ?_) (funext fun c ↦ Fin.ext ?_)))
      · have a1 := congrArg Fin.val (congrFun hx1 c)
        have a2 := congrArg Fin.val (congrFun hx2 c)
        dsimp only [wpX] at a1 a2
        have hΔ : (p₁.2.2.1 c).1 = (p₂.2.2.1 c).1 := by
          have : (t₁.1 / 2 + 2) * (p₁.2.2.1 c).1 =
              (t₁.1 / 2 + 1) * (p₁.2.2.1 c).1 + (p₁.2.2.1 c).1 := by ring
          have : (t₁.1 / 2 + 2) * (p₂.2.2.1 c).1 =
              (t₁.1 / 2 + 1) * (p₂.2.2.1 c).1 + (p₂.2.2.1 c).1 := by ring
          omega
        rw [hΔ] at a1; omega
      · have b0 := congrArg Fin.val (congrFun hy0 c)
        have b1 := congrArg Fin.val (congrFun hy1 c)
        dsimp only [wpY] at b0 b1
        have hΔ : (p₁.2.2.2 c).1 = (p₂.2.2.2 c).1 := by
          have : (t₁.1 / 2 + 1) * (p₁.2.2.2 c).1 = t₁.1 / 2 * (p₁.2.2.2 c).1 + (p₁.2.2.2 c).1 := by
            ring
          have : (t₁.1 / 2 + 1) * (p₂.2.2.2 c).1 = t₁.1 / 2 * (p₂.2.2.2 c).1 + (p₂.2.2.2 c).1 := by
            ring
          omega
        rw [hΔ] at b0; omega
      · have a1 := congrArg Fin.val (congrFun hx1 c)
        have a2 := congrArg Fin.val (congrFun hx2 c)
        dsimp only [wpX] at a1 a2
        have : (t₁.1 / 2 + 2) * (p₁.2.2.1 c).1 =
            (t₁.1 / 2 + 1) * (p₁.2.2.1 c).1 + (p₁.2.2.1 c).1 := by ring
        have : (t₁.1 / 2 + 2) * (p₂.2.2.1 c).1 =
            (t₁.1 / 2 + 1) * (p₂.2.2.1 c).1 + (p₂.2.2.1 c).1 := by ring
        omega
      · have b0 := congrArg Fin.val (congrFun hy0 c)
        have b1 := congrArg Fin.val (congrFun hy1 c)
        dsimp only [wpY] at b0 b1
        have : (t₁.1 / 2 + 1) * (p₁.2.2.2 c).1 = t₁.1 / 2 * (p₁.2.2.2 c).1 + (p₁.2.2.2 c).1 := by
          ring
        have : (t₁.1 / 2 + 1) * (p₂.2.2.2 c).1 = t₁.1 / 2 * (p₂.2.2.2 c).1 + (p₂.2.2.2 c).1 := by
          ring
        omega
  exact hne hp_eq

/-! ### 3. Canonical Walk Upper Bound and Exact Integer Strict Convexity -/

/-- Squared Euclidean norm of a displacement `Δ : Fin d → Fin q`. -/
@[expose] def sqNormΔ {d q : ℕ} (Δ : Fin d → Fin q) : ℕ :=
  ∑ c : Fin d, (Δ c).1 ^ 2

private lemma abSqDist_wpX_step {k d q : ℕ} (p : BundleIdx k d q) (i : Fin (k + 1)) :
    abSqDist (wpX p i.castSucc) (wpX p i.succ) = sqNormΔ p.2.2.1 := by
  unfold abSqDist sqNormΔ
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [wpX, Fin.val_castSucc, Fin.val_succ]
  have h1 : (((p.1 c).1 + i.1 * (p.2.2.1 c).1 : ℕ) : ℤ) -
      (((p.1 c).1 + (i.1 + 1) * (p.2.2.1 c).1 : ℕ) : ℤ) = -((p.2.2.1 c).1 : ℤ) := by
    push_cast; ring
  rw [h1, Int.natAbs_neg, Int.natAbs_natCast]

private lemma abSqDist_wpY_step {k d q : ℕ} (p : BundleIdx k d q) (i : Fin (k + 1)) :
    abSqDist (wpY p i.castSucc) (wpY p i.succ) = sqNormΔ p.2.2.2 := by
  unfold abSqDist sqNormΔ
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [wpY, Fin.val_castSucc, Fin.val_succ]
  have h1 : (((p.2.1 c).1 + i.1 * (p.2.2.2 c).1 : ℕ) : ℤ) -
      (((p.2.1 c).1 + (i.1 + 1) * (p.2.2.2 c).1 : ℕ) : ℤ) = -((p.2.2.2 c).1 : ℤ) := by
    push_cast; ring
  rw [h1, Int.natAbs_neg, Int.natAbs_natCast]

/-- Exact length of the canonical constant-velocity walk `π_p`. -/
@[expose] def canonLen {k d q : ℕ} (p : BundleIdx k d q) : ℕ :=
  2 * (k + 1) * abW0 k d q +
    (k + 1) * ((k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2)) + (2 * (k + 1) - 1)

/-- Sum representation of `sqNormΔ`. -/
theorem sqNormΔ_eq_sum {d q : ℕ} (δ : Fin d → Fin q) :
    sqNormΔ δ = ∑ c : Fin d, (δ c).1 ^ 2 := rfl

/-- Explicit decomposition of `canonLen`. -/
theorem canonLen_eq {k d q : ℕ} (p : BundleIdx k d q) :
    canonLen p = 2 * (k + 1) * abW0 k d q +
      (k + 1) * ((k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2)) + (2 * (k + 1) - 1) := rfl

theorem canonLen_add_k_lt_extra_long {k d q : ℕ} (p : BundleIdx k d q) :
    canonLen p + k < (2 * (k + 1) + 1) * abW0 k d q := by
  have hx : sqNormΔ p.2.2.1 ≤ d * (abR k q) ^ 2 := by
    rw [← abSqDist_wpX_step p ⟨0, Nat.succ_pos _⟩]
    exact abSqDist_le _ _
  have hy : sqNormΔ p.2.2.2 ≤ d * (abR k q) ^ 2 := by
    rw [← abSqDist_wpY_step p ⟨0, Nat.succ_pos _⟩]
    exact abSqDist_le _ _
  have hsum : (k + 1) * ((k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2)) ≤
      2 * (k + 1) * (k + 1) * d * (abR k q) ^ 2 := by
    have h1 : sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2 ≤ 2 * (d * (abR k q) ^ 2) := by omega
    calc (k + 1) * ((k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2))
        ≤ (k + 1) * ((k + 1) * (2 * (d * (abR k q) ^ 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = 2 * (k + 1) * (k + 1) * d * (abR k q) ^ 2 := by ring
  unfold canonLen abW0 at *
  have hexp : (2 * (k + 1) + 1) *
      (2 * (k + 1) * (k + 1) * d * (abR k q) ^ 2 + 2 * (k + 1) + k + 2) =
      2 * (k + 1) * (2 * (k + 1) * (k + 1) * d * (abR k q) ^ 2 + 2 * (k + 1) + k + 2) +
        (2 * (k + 1) * (k + 1) * d * (abR k q) ^ 2 + 2 * (k + 1) + k + 2) := by ring
  omega

/-- Subdivided chain walk in `backboneGraph` from `chainV e ⟨r, _⟩` to `chainV e ⟨longWeight e, _⟩`
of exact length `longWeight e - r`. -/
private def chainWalkFrom {k d q : ℕ} (e : LongEdge k d q) :
    ∀ (r : ℕ) (hr : r ≤ longWeight k d q e),
      {w : (backboneGraph k d q).Walk (chainV e ⟨r, by omega⟩) (vMacro (longEnd e)) //
        w.length = longWeight k d q e - r}
  | r, hr =>
    if hlt : r < longWeight k d q e then
      let step : (backboneGraph k d q).Adj (chainV e ⟨r, by omega⟩)
          (chainV e ⟨r + 1, by omega⟩) :=
        ⟨e, ⟨r, hlt⟩, Or.inl ⟨rfl, rfl⟩⟩
      let rest := chainWalkFrom e (r + 1) (by omega)
      ⟨Walk.cons step rest.1, by simp [rest.2]; omega⟩
    else
      have heq : r = longWeight k d q e := by omega
      ⟨Walk.nil.copy (by simp [heq, chainV_last]) rfl, by simp [heq]⟩
termination_by r _ => longWeight k d q e - r

private lemma exists_longWalk {k d q : ℕ} {G : SimpleGraph (AbboudV k d q)}
    (hG : backboneGraph k d q ≤ G) (e : LongEdge k d q) :
    ∃ w : G.Walk (vMacro (longStart e)) (vMacro (longEnd e)),
      w.length = longWeight k d q e := by
  let cw := chainWalkFrom e 0 (Nat.zero_le _)
  refine ⟨(cw.1.mapLe hG).copy (chainV_zero e) rfl, ?_⟩
  rw [Walk.length_copy, Walk.length_mapLe, cw.2]
  simp

/-- Canonical long edge `s` (`0 ≤ s < 2(k+1)`) of bundle `p`. -/
private def canonLongEdge {k d q : ℕ} (p : BundleIdx k d q) (s : Fin (2 * (k + 1))) :
    LongEdge k d q :=
  let i := s.1 / 2
  if s.1 % 2 = 0 then
    (s, wpX p ⟨i, by omega⟩, wpY p ⟨i, by omega⟩, wpX p ⟨i + 1, by omega⟩)
  else
    (s, wpX p ⟨i + 1, by omega⟩, wpY p ⟨i, by omega⟩, wpY p ⟨i + 1, by omega⟩)

private lemma longStart_canonLongEdge {k d q : ℕ} (p : BundleIdx k d q) (s : Fin (2 * (k + 1))) :
    longStart (canonLongEdge p s) =
      if h0 : s.1 = 0 then mSrc (wpX p ⟨0, by omega⟩) (wpY p ⟨0, by omega⟩)
      else bOut p ⟨s.1 - 1, by omega⟩ := by
  unfold canonLongEdge longStart bOut
  by_cases h0 : s.1 = 0
  · simp [h0]
  · simp only [h0, ↓reduceDIte]
    by_cases hpar : s.1 % 2 = 0
    · have hpar' : ¬ (s.1 - 1) % 2 = 0 := by omega
      have hdiv : (s.1 - 1) / 2 + 1 = s.1 / 2 := by omega
      have hdiv2 : (s.1 - 1) / 2 + 2 = s.1 / 2 + 1 := by omega
      simp only [hpar, hpar', h0, ↓reduceIte, ↓reduceDIte, hdiv, hdiv2]
    · have hpar' : (s.1 - 1) % 2 = 0 := by omega
      have hdiv : (s.1 - 1) / 2 = s.1 / 2 := by omega
      simp only [hpar, hpar', h0, ↓reduceIte, ↓reduceDIte, hdiv]

private lemma longEnd_canonLongEdge {k d q : ℕ} (p : BundleIdx k d q) (s : Fin (2 * (k + 1))) :
    longEnd (canonLongEdge p s) =
      if he : s.1 + 1 = 2 * (k + 1) then
        mDst (wpX p ⟨k + 1, by omega⟩) (wpY p ⟨k + 1, by omega⟩)
      else bIn p ⟨s.1, by omega⟩ := by
  unfold canonLongEdge longEnd bIn
  by_cases he : s.1 + 1 = 2 * (k + 1)
  · have hodd : ¬ s.1 % 2 = 0 := by omega
    have hdiv : s.1 / 2 + 1 = k + 1 := by omega
    simp only [he, hodd, ↓reduceIte, ↓reduceDIte, hdiv]
  · simp only [he, ↓reduceDIte]
    by_cases hpar : s.1 % 2 = 0
    · simp only [hpar, he, ↓reduceIte, ↓reduceDIte]
    · simp only [hpar, he, ↓reduceIte, ↓reduceDIte]

private lemma longWeight_canonLongEdge {k d q : ℕ} (p : BundleIdx k d q) (s : Fin (2 * (k + 1))) :
    longWeight k d q (canonLongEdge p s) =
      abW0 k d q + (k + 1) * (if s.1 % 2 = 0 then sqNormΔ p.2.2.1 else sqNormΔ p.2.2.2) := by
  unfold canonLongEdge longWeight
  by_cases hpar : s.1 % 2 = 0
  · simp only [hpar, ↓reduceIte]
    congr 2
    exact abSqDist_wpX_step p ⟨s.1 / 2, by omega⟩
  · simp only [hpar, ↓reduceIte]
    congr 2
    exact abSqDist_wpY_step p ⟨s.1 / 2, by omega⟩

/-- Existence of the canonical walk `π_p` of exact length `canonLen p` in any graph `G` containing
both `backboneGraph` and `abBundle p`. -/
theorem exists_canonWalk {k d q : ℕ} {G : SimpleGraph (AbboudV k d q)}
    (hback : backboneGraph k d q ≤ G) {p : BundleIdx k d q} (hbun : abBundle p ≤ G) :
    ∃ w : G.Walk (vMacro (mSrc (wpX p ⟨0, by omega⟩) (wpY p ⟨0, by omega⟩)))
      (vMacro (mDst (wpX p ⟨k + 1, by omega⟩) (wpY p ⟨k + 1, by omega⟩))),
      w.length = canonLen p := by
  -- Build the walk inductively by layer `s = 0, 1, …, 2(k+1)`.
  have hprefix : ∀ (r : ℕ) (hr : r < 2 * (k + 1)),
      ∃ w : G.Walk (vMacro (mSrc (wpX p ⟨0, by omega⟩) (wpY p ⟨0, by omega⟩)))
        (vMacro (longEnd (canonLongEdge p ⟨r, hr⟩))),
        w.length = (∑ s : Fin (r + 1), longWeight k d q (canonLongEdge p ⟨s.1, by omega⟩)) + r := by
    intro r
    induction r with
    | zero =>
        intro hr
        obtain ⟨w0, hw0⟩ := exists_longWalk hback (canonLongEdge p ⟨0, hr⟩)
        have hs0 : longStart (canonLongEdge p ⟨0, hr⟩) =
            mSrc (wpX p ⟨0, by omega⟩) (wpY p ⟨0, by omega⟩) := by
          rw [longStart_canonLongEdge]; simp
        refine ⟨w0.copy (by rw [hs0]) rfl, ?_⟩
        rw [Walk.length_copy, hw0]
        simp
    | succ r ih =>
        intro hr
        obtain ⟨w_prev, hw_prev⟩ := ih (by omega)
        have hend_prev : longEnd (canonLongEdge p ⟨r, by omega⟩) = bIn p ⟨r, by omega⟩ := by
          rw [longEnd_canonLongEdge]
          have hne : ¬ r + 1 = 2 * (k + 1) := by omega
          simp [hne]
        have hstart_next : longStart (canonLongEdge p ⟨r + 1, hr⟩) = bOut p ⟨r, by omega⟩ := by
          rw [longStart_canonLongEdge]
          simp
        have hadj_short : G.Adj (vMacro (bIn p ⟨r, by omega⟩)) (vMacro (bOut p ⟨r, by omega⟩)) :=
          hbun ⟨⟨r, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
        obtain ⟨w_next, hw_next⟩ := exists_longWalk hback (canonLongEdge p ⟨r + 1, hr⟩)
        let w1 : G.Walk (vMacro (mSrc (wpX p ⟨0, by omega⟩) (wpY p ⟨0, by omega⟩)))
            (vMacro (bIn p ⟨r, by omega⟩)) := w_prev.copy rfl (by rw [hend_prev])
        let w2 : G.Walk (vMacro (bOut p ⟨r, by omega⟩))
            (vMacro (longEnd (canonLongEdge p ⟨r + 1, hr⟩))) :=
          w_next.copy (by rw [hstart_next]) rfl
        refine ⟨w1.append (Walk.cons hadj_short w2), ?_⟩
        simp only [Walk.length_append, Walk.length_cons, w1, w2, Walk.length_copy, hw_prev, hw_next,
          Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
        omega
  obtain ⟨w, hw⟩ := hprefix (2 * (k + 1) - 1) (by omega)
  have hend_last : longEnd (canonLongEdge p ⟨2 * (k + 1) - 1, by omega⟩) =
      mDst (wpX p ⟨k + 1, by omega⟩) (wpY p ⟨k + 1, by omega⟩) := by
    rw [longEnd_canonLongEdge]
    have heq : (2 * (k + 1) - 1) + 1 = 2 * (k + 1) := by omega
    simp [heq]
  refine ⟨w.copy rfl (by rw [hend_last]), ?_⟩
  rw [Walk.length_copy, hw]
  have hsum_eq : (∑ s : Fin (2 * (k + 1) - 1 + 1),
        longWeight k d q (canonLongEdge p ⟨s.1, by omega⟩)) =
      2 * (k + 1) * abW0 k d q +
        (k + 1) * ((k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2)) := by
    have hidx : ∀ s : Fin (2 * (k + 1) - 1 + 1),
        longWeight k d q (canonLongEdge p ⟨s.1, by omega⟩) =
          abW0 k d q + (k + 1) * (if s.1 % 2 = 0 then sqNormΔ p.2.2.1 else sqNormΔ p.2.2.2) :=
      fun s ↦ longWeight_canonLongEdge p ⟨s.1, by omega⟩
    simp_rw [hidx, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcard : 2 * (k + 1) - 1 + 1 = 2 * (k + 1) := by omega
    have h1 : (∑ _s : Fin (2 * (k + 1) - 1 + 1), abW0 k d q) = 2 * (k + 1) * abW0 k d q := by
      simp [hcard]
    have h2 : (∑ s : Fin (2 * (k + 1) - 1 + 1),
        if s.1 % 2 = 0 then sqNormΔ p.2.2.1 else sqNormΔ p.2.2.2) =
        (k + 1) * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2) := by
      have hpair : ∀ m : ℕ,
          (∑ s : Fin (2 * m), if s.1 % 2 = 0 then sqNormΔ p.2.2.1 else sqNormΔ p.2.2.2) =
            m * (sqNormΔ p.2.2.1 + sqNormΔ p.2.2.2) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            have he1 : (∑ s : Fin (2 * (m + 1)),
                  if s.1 % 2 = 0 then sqNormΔ p.2.2.1 else sqNormΔ p.2.2.2) =
                (∑ s : Fin ((2 * m + 1) + 1),
                  if s.1 % 2 = 0 then sqNormΔ p.2.2.1 else sqNormΔ p.2.2.2) :=
              Fintype.sum_equiv (finCongr h2m) _ _ (fun s ↦ by simp)
            rw [he1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih]
            have hmod0 : (2 * m) % 2 = 0 := by omega
            have hmod1 : ¬ (2 * m + 1) % 2 = 0 := by omega
            simp only [hmod0, hmod1, ↓reduceIte]
            ring
      have he0 : (∑ s : Fin (2 * (k + 1) - 1 + 1),
            if s.1 % 2 = 0 then sqNormΔ p.2.2.1 else sqNormΔ p.2.2.2) =
          (∑ s : Fin (2 * (k + 1)),
            if s.1 % 2 = 0 then sqNormΔ p.2.2.1 else sqNormΔ p.2.2.2) :=
        Fintype.sum_equiv (finCongr hcard) _ _ (fun s ↦ by simp)
      rw [he0, hpair (k + 1)]
    rw [h1, h2]
  unfold canonLen
  omega

/-- Exact 1D integer strict convexity lemma: for any sequence `f : Fin (L + 1) → ℕ` with total
displacement `f L = f 0 + L * Δ`, the sum of squared step sizes is always `≥ L * Δ²`, and if `f`
deviates from the linear trajectory `f 0 + j * Δ` at ANY point `j`, the sum is `≥ L * Δ² + 2`. -/
theorem sum_sq_step_strict_convex {L : ℕ} (f : Fin (L + 1) → ℕ) (Δ : ℕ)
    (hend : f ⟨L, Nat.lt_succ_self L⟩ = f ⟨0, Nat.succ_pos L⟩ + L * Δ) :
    L * Δ ^ 2 ≤ ∑ i : Fin L, ((f i.succ : ℤ) - (f i.castSucc : ℤ)).natAbs ^ 2 ∧
      ((∃ j : Fin (L + 1), f j ≠ f ⟨0, Nat.succ_pos L⟩ + j.1 * Δ) →
        L * Δ ^ 2 + 2 ≤ ∑ i : Fin L, ((f i.succ : ℤ) - (f i.castSucc : ℤ)).natAbs ^ 2) := by
  let a : Fin L → ℤ := fun i ↦ (f i.succ : ℤ) - (f i.castSucc : ℤ)
  have htelesc : ∀ (m : ℕ) (hm : m ≤ L),
      ∑ i : Fin m, ((f ⟨i.1 + 1, by omega⟩ : ℤ) - (f ⟨i.1, by omega⟩ : ℤ)) =
        (f ⟨m, by omega⟩ : ℤ) - (f ⟨0, by omega⟩ : ℤ) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc]
        have hprev := ih (by omega)
        simp only [Fin.val_castSucc, Fin.val_last]
        linarith
  have hsum_a : ∑ i : Fin L, a i = (L : ℤ) * (Δ : ℤ) := by
    have h1 := htelesc L le_rfl
    have heq : ∑ i : Fin L, a i =
        ∑ i : Fin L, ((f ⟨i.1 + 1, by omega⟩ : ℤ) - (f ⟨i.1, by omega⟩ : ℤ)) :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [heq, h1, hend]
    push_cast; ring
  have hsum_dev : ∑ i : Fin L, (a i - (Δ : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_a, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_self]
  have hid : (∑ i : Fin L, (a i) ^ 2) =
      (L : ℤ) * (Δ : ℤ) ^ 2 + ∑ i : Fin L, (a i - (Δ : ℤ)) ^ 2 := by
    have hterm : ∀ i : Fin L,
        (a i) ^ 2 = (Δ : ℤ) ^ 2 + 2 * (Δ : ℤ) * (a i - (Δ : ℤ)) + (a i - (Δ : ℤ)) ^ 2 :=
      fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_dev, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hcast : ((∑ i : Fin L, (a i).natAbs ^ 2 : ℕ) : ℤ) = ∑ i : Fin L, (a i) ^ 2 := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sq_abs (a i)
  constructor
  · have hnn : (0 : ℤ) ≤ ∑ i : Fin L, (a i - (Δ : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hZ : ((L * Δ ^ 2 : ℕ) : ℤ) ≤ ((∑ i : Fin L, (a i).natAbs ^ 2 : ℕ) : ℤ) := by
      rw [hcast, hid]; push_cast; linarith
    exact Int.ofNat_le.mp hZ
  · rintro ⟨j, hj⟩
    -- Some step `i₀` must satisfy `a i₀ ≠ Δ`; otherwise telescoping forces `f j = f 0 + j * Δ`.
    have hex0 : ∃ i₀ : Fin L, a i₀ - (Δ : ℤ) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hstep : ∀ i : Fin L, a i = (Δ : ℤ) := fun i ↦ sub_eq_zero.mp (hall i)
      have hlin : (f j : ℤ) - (f ⟨0, Nat.succ_pos L⟩ : ℤ) = (j.1 : ℤ) * (Δ : ℤ) := by
        rw [← htelesc j.1 (by omega)]
        have hconst : ∀ i : Fin j.1,
            ((f ⟨i.1 + 1, by omega⟩ : ℤ) - (f ⟨i.1, by omega⟩ : ℤ)) = (Δ : ℤ) :=
          fun i ↦ hstep ⟨i.1, by omega⟩
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hj_eq : f j = f ⟨0, Nat.succ_pos L⟩ + j.1 * Δ := by omega
      exact hj hj_eq
    obtain ⟨i₀, hi₀⟩ := hex0
    -- Because the deviations sum to `0`, there must exist a SECOND index `i₁ ≠ i₀` with nonzero
    -- deviation.
    have hex1 : ∃ i₁ : Fin L, i₁ ≠ i₀ ∧ a i₁ - (Δ : ℤ) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsingle : ∑ i : Fin L, (a i - (Δ : ℤ)) = a i₀ - (Δ : ℤ) :=
        Finset.sum_eq_single i₀ (fun i _ hne ↦ hnone i hne) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      exact hi₀ (hsingle.symm.trans hsum_dev)
    obtain ⟨i₁, hne10, hi₁⟩ := hex1
    have hsq0 : (1 : ℤ) ≤ (a i₀ - (Δ : ℤ)) ^ 2 := by
      have hnat : 1 ≤ (a i₀ - (Δ : ℤ)).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi₀)
      have h1Z : (1 : ℤ) ≤ ((a i₀ - (Δ : ℤ)).natAbs : ℤ) := Int.ofNat_le.mpr hnat
      have h1 : (1 : ℤ) ≤ ((a i₀ - (Δ : ℤ)).natAbs : ℤ) ^ 2 := by nlinarith
      rwa [Int.natAbs_sq] at h1
    have hsq1 : (1 : ℤ) ≤ (a i₁ - (Δ : ℤ)) ^ 2 := by
      have hnat : 1 ≤ (a i₁ - (Δ : ℤ)).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi₁)
      have h1Z : (1 : ℤ) ≤ ((a i₁ - (Δ : ℤ)).natAbs : ℤ) := Int.ofNat_le.mpr hnat
      have h1 : (1 : ℤ) ≤ ((a i₁ - (Δ : ℤ)).natAbs : ℤ) ^ 2 := by nlinarith
      rwa [Int.natAbs_sq] at h1
    have hsum_ge2 : (2 : ℤ) ≤ ∑ i : Fin L, (a i - (Δ : ℤ)) ^ 2 := by
      have hpair_sub : ({i₀, i₁} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
        (fun i _ _ ↦ sq_nonneg (a i - (Δ : ℤ)))
      rw [Finset.sum_pair hne10.symm] at hsub
      linarith
    have hZ : ((L * Δ ^ 2 + 2 : ℕ) : ℤ) ≤ ((∑ i : Fin L, (a i).natAbs ^ 2 : ℕ) : ℤ) := by
      rw [hcast, hid]; push_cast; linarith
    exact Int.ofNat_le.mp hZ

/-! ### 4. Macro-Walk Compression & Criticality of Every Bundle `abBundle p` -/

/-- Supergraph containing `backboneGraph` and ALL possible bundles `abBundle p`. -/
@[expose] def fullAbboudGraph (k d q : ℕ) : SimpleGraph (AbboudV k d q) :=
  backboneGraph k d q ⊔ ⨆ p : BundleIdx k d q, abBundle p

/-- Any edge of `fullAbboudGraph` incident to a subdivision vertex `vSub e i` must be one of the
two chain edges along `e`. -/
private lemma fullAbboudGraph_adj_vSub {k d q : ℕ} {e : LongEdge k d q}
    {i : Fin (longWeight k d q e - 1)} {w : AbboudV k d q}
    (h : (fullAbboudGraph k d q).Adj (vSub e i) w) :
    w = chainV e ⟨i.1, by omega⟩ ∨ w = chainV e ⟨i.1 + 2, by omega⟩ := by
  rcases h with ⟨e', j, hback⟩ | hbun
  · have heq_sub : ∀ (r : Fin (longWeight k d q e' + 1)),
        vSub e i = chainV e' r → e' = e ∧ r.1 = i.1 + 1 := by
      intro r hr
      unfold chainV at hr
      by_cases h0 : r.1 = 0
      · simp [h0] at hr
      · by_cases hw : r.1 = longWeight k d q e'
        · have hw0' : longWeight k d q e' ≠ 0 := by have := four_le_longWeight k d q e'; omega
          simp only [hw, hw0', ↓reduceDIte] at hr; simp at hr
        · simp only [h0, hw, ↓reduceDIte, Sum.inr.injEq, Sigma.mk.injEq] at hr
          obtain ⟨rfl, hfin⟩ := hr
          have hfin' : i = ⟨r.1 - 1, by omega⟩ := eq_of_heq hfin
          have hv : i.1 = r.1 - 1 := congrArg Fin.val hfin'
          exact ⟨rfl, by omega⟩
    rcases hback with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨rfl, hr⟩ := heq_sub j.castSucc h1
      right; rw [h2]; congr 1; apply Fin.ext
      have : j.1 = i.1 + 1 := hr
      simp [this]
    · obtain ⟨rfl, hr⟩ := heq_sub j.succ h1
      left; rw [h2]; congr 1; apply Fin.ext
      have : j.1 + 1 = i.1 + 1 := hr
      simp; omega
  · rw [SimpleGraph.iSup_adj] at hbun
    obtain ⟨p, t, h1 | h1⟩ := hbun <;> simp at h1

/-- Any edge of `fullAbboudGraph` between two macro-vertices must be a short edge inside some
internal gadget `(t, x, y)` connecting `mIn` and `mOut`. -/
theorem fullAbboudGraph_adj_vMacro {k d q : ℕ} {u v : MacroV k d q}
    (h : (fullAbboudGraph k d q).Adj (vMacro u) (vMacro v)) :
    ∃ (t : Fin (2 * (k + 1) - 1)) (x y a b : AbVec d (abR k q)),
      (u = mIn t x y a ∧ v = mOut t x y b) ∨ (u = mOut t x y b ∧ v = mIn t x y a) := by
  rcases h with ⟨e, j, hback⟩ | hbun
  · have h4 := four_le_longWeight k d q e
    have hsub : (∃ i, chainV e j.castSucc = vSub e i) ∨ (∃ i, chainV e j.succ = vSub e i) := by
      by_cases hj0 : j.1 = 0
      · right; refine ⟨⟨0, by omega⟩, ?_⟩
        rw [← chainV_interior e ⟨0, by omega⟩]
        congr 1; exact Fin.ext (by simp [hj0])
      · left; refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
        rw [← chainV_interior e ⟨j.1 - 1, by omega⟩]
        congr 1; exact Fin.ext (by simp; omega)
    rcases hback with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hsub with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      first | (rw [hi] at h1; simp at h1) | (rw [hi] at h2; simp at h2)
  · rw [SimpleGraph.iSup_adj] at hbun
    obtain ⟨p, t, h1 | h1⟩ := hbun
    · obtain ⟨hu, hv⟩ := h1
      simp only [Sum.inl.injEq] at hu hv
      subst hu; subst hv
      unfold bIn bOut
      by_cases hpar : t.1 % 2 = 0
      · simp only [hpar, ↓reduceIte, ↓reduceDIte]
        exact ⟨t, _, _, _, _, Or.inl ⟨rfl, rfl⟩⟩
      · simp only [hpar, ↓reduceIte, ↓reduceDIte]
        exact ⟨t, _, _, _, _, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨hu, hv⟩ := h1
      simp only [Sum.inl.injEq] at hu hv
      subst hu; subst hv
      unfold bIn bOut
      by_cases hpar : t.1 % 2 = 0
      · simp only [hpar, ↓reduceIte, ↓reduceDIte]
        exact ⟨t, _, _, _, _, Or.inr ⟨rfl, rfl⟩⟩
      · simp only [hpar, ↓reduceIte, ↓reduceDIte]
        exact ⟨t, _, _, _, _, Or.inr ⟨rfl, rfl⟩⟩

/-- Compressed macro-walk between macro-vertices in `H ≤ fullAbboudGraph`: each step is either a
short edge, a forward traversal of a long edge `e`, or a backward traversal of a long edge `e`. -/
inductive MacroWalk {k d q : ℕ} (H : SimpleGraph (AbboudV k d q)) :
    MacroV k d q → MacroV k d q → Type
  | nil (u : MacroV k d q) : MacroWalk H u u
  | short {u v w : MacroV k d q} (h : H.Adj (vMacro u) (vMacro v))
      (rest : MacroWalk H v w) : MacroWalk H u w
  | fwd {e : LongEdge k d q} {w : MacroV k d q}
      (rest : MacroWalk H (longEnd e) w) : MacroWalk H (longStart e) w
  | bwd {e : LongEdge k d q} {w : MacroV k d q}
      (rest : MacroWalk H (longStart e) w) : MacroWalk H (longEnd e) w

/-- Total edge length (counting subdivision edges along long steps) of a `MacroWalk`. -/
@[expose] def MacroWalk.len {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)} :
    ∀ {u v : MacroV k d q}, MacroWalk H u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .short _ rest => 1 + rest.len
  | _, _, .fwd (e := e) rest => longWeight k d q e + rest.len
  | _, _, .bwd (e := e) rest => longWeight k d q e + rest.len

/-- Number of forward long-edge traversals in a `MacroWalk`. -/
@[expose] def MacroWalk.numFwd {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)} :
    ∀ {u v : MacroV k d q}, MacroWalk H u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .short _ rest => rest.numFwd
  | _, _, .fwd rest => 1 + rest.numFwd
  | _, _, .bwd rest => rest.numFwd

/-- Number of backward long-edge traversals in a `MacroWalk`. -/
@[expose] def MacroWalk.numBwd {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)} :
    ∀ {u v : MacroV k d q}, MacroWalk H u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .short _ rest => rest.numBwd
  | _, _, .fwd rest => rest.numBwd
  | _, _, .bwd rest => 1 + rest.numBwd

/-- Length of a `short`-step macro-walk adds `1`. -/
theorem MacroWalk.len_short {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)}
    {u v w : MacroV k d q} (h : H.Adj (vMacro u) (vMacro v)) (rest : MacroWalk H v w) :
    (MacroWalk.short h rest).len = 1 + rest.len := rfl

/-- Length of a `fwd`-step macro-walk adds `longWeight e`. -/
theorem MacroWalk.len_fwd {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)}
    {e : LongEdge k d q} {w : MacroV k d q} (rest : MacroWalk H (longEnd e) w) :
    (MacroWalk.fwd rest).len = longWeight k d q e + rest.len := rfl

/-- Forward step count of an empty macro-walk is `0`. -/
theorem MacroWalk.numFwd_nil {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)} (u : MacroV k d q) :
    (MacroWalk.nil (H := H) u).numFwd = 0 := rfl

/-- Forward step count of a `fwd`-step macro-walk adds `1`. -/
theorem MacroWalk.numFwd_fwd {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)}
    {e : LongEdge k d q} {w : MacroV k d q} (rest : MacroWalk H (longEnd e) w) :
    (MacroWalk.fwd rest).numFwd = 1 + rest.numFwd := rfl

/-- Backward step count of a `bwd`-step macro-walk adds `1`. -/
theorem MacroWalk.numBwd_bwd {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)}
    {e : LongEdge k d q} {w : MacroV k d q} (rest : MacroWalk H (longStart e) w) :
    (MacroWalk.bwd rest).numBwd = 1 + rest.numBwd := rfl

theorem MacroWalk.long_len_bound {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)} :
    ∀ {u v : MacroV k d q} (mw : MacroWalk H u v),
      (mw.numFwd + mw.numBwd) * abW0 k d q ≤ mw.len
  | _, _, .nil _ => by simp [MacroWalk.len, MacroWalk.numFwd, MacroWalk.numBwd]
  | _, _, .short _ rest => by
      have ih := rest.long_len_bound
      simp only [MacroWalk.len, MacroWalk.numFwd, MacroWalk.numBwd]
      omega
  | _, _, .fwd (e := e) rest => by
      have ih := rest.long_len_bound
      have hw := abW0_le_longWeight k d q e
      simp only [MacroWalk.len, MacroWalk.numFwd, MacroWalk.numBwd]
      have : (1 + rest.numFwd + rest.numBwd) * abW0 k d q =
          abW0 k d q + (rest.numFwd + rest.numBwd) * abW0 k d q := by ring
      omega
  | _, _, .bwd (e := e) rest => by
      have ih := rest.long_len_bound
      have hw := abW0_le_longWeight k d q e
      simp only [MacroWalk.len, MacroWalk.numFwd, MacroWalk.numBwd]
      have : (rest.numFwd + (1 + rest.numBwd)) * abW0 k d q =
          abW0 k d q + (rest.numFwd + rest.numBwd) * abW0 k d q := by ring
      omega

theorem MacroWalk.layer_balance {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)}
    (hH : H ≤ fullAbboudGraph k d q) :
    ∀ {u v : MacroV k d q} (mw : MacroWalk H u v),
      (mLayer v : ℤ) - (mLayer u : ℤ) = (mw.numFwd : ℤ) - (mw.numBwd : ℤ)
  | _, _, .nil _ => by simp [MacroWalk.numFwd, MacroWalk.numBwd]
  | _, _, .short h rest => by
      have ih := rest.layer_balance hH
      obtain ⟨t, x, y, a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := fullAbboudGraph_adj_vMacro (hH h) <;>
        simpa [MacroWalk.numFwd, MacroWalk.numBwd, mLayer] using ih
  | _, _, .fwd (e := e) rest => by
      have ih := rest.layer_balance hH
      rw [mLayer_longStart, mLayer_longEnd] at *
      simp only [MacroWalk.numFwd, MacroWalk.numBwd]
      push_cast at *; linarith
  | _, _, .bwd (e := e) rest => by
      have ih := rest.layer_balance hH
      rw [mLayer_longStart, mLayer_longEnd] at *
      simp only [MacroWalk.numFwd, MacroWalk.numBwd]
      push_cast at *; linarith

private lemma isPath_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V} {p : G.Walk u v}
    (hp : p.IsPath) (hu : u = u') (hv : v = v') : (p.copy hu hv).IsPath := by
  subst hu; subst hv; exact hp

/-- Following a simple path forward along the degree-2 subdivision chain of `e`: once at
`chainV e ⟨r, _⟩` (`1 ≤ r < longWeight e`) without revisiting `chainV e ⟨r - 1, _⟩`, the path must
exit at `vMacro (longEnd e)` after exactly `longWeight e - r` steps, leaving a simple suffix. -/
private lemma follow_chain_fwd {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)}
    (hH : H ≤ fullAbboudGraph k d q) (e : LongEdge k d q) (v : MacroV k d q) :
    ∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrw : r < longWeight k d q e) {u : AbboudV k d q}
      (p : H.Walk u (vMacro v)), u = chainV e ⟨r, by omega⟩ →
      p.IsPath → chainV e ⟨r - 1, by omega⟩ ∉ p.support →
      ∃ p' : H.Walk (vMacro (longEnd e)) (vMacro v),
        p'.IsPath ∧ p.length = (longWeight k d q e - r) + p'.length := by
  intro r _hr1 hrw u p hu hp havoid
  have hcur : u = vSub e ⟨r - 1, by omega⟩ := by
    rw [hu, ← chainV_interior e ⟨r - 1, by omega⟩]
    congr 1; exact Fin.ext (by simp; omega)
  cases p with
  | nil =>
      simp at hcur
  | @cons _ next _ hadj rest =>
      have hadj' : (fullAbboudGraph k d q).Adj (vSub e ⟨r - 1, by omega⟩) next :=
        hcur ▸ hH hadj
      rcases fullAbboudGraph_adj_vSub hadj' with hback | hfwd
      · exfalso
        have hmem : next ∈ (Walk.cons hadj rest).support := by
          simp [Walk.support_cons, Walk.start_mem_support]
        exact havoid (hback ▸ hmem)
      · have hnext_eq : next = chainV e ⟨r + 1, by omega⟩ := by
          rw [hfwd]; congr 1; exact Fin.ext (by simp; omega)
        have hrest_path : rest.IsPath := hp.of_cons
        have hnot_cur : chainV e ⟨r, by omega⟩ ∉ rest.support := by
          have hnd := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hu ▸ hnd.1
        by_cases hlast : r + 1 = longWeight k d q e
        · have hnext_end : next = vMacro (longEnd e) := by
            rw [hnext_eq, ← chainV_last e]
            congr 1; exact Fin.ext hlast
          refine ⟨rest.copy hnext_end rfl, isPath_copy hrest_path hnext_end rfl, ?_⟩
          simp only [Walk.length_cons, Walk.length_copy]; omega
        · have hrest_avoid : chainV e ⟨(r + 1) - 1, by omega⟩ ∉ rest.support := by
            have : (⟨(r + 1) - 1, by omega⟩ : Fin (longWeight k d q e + 1)) = ⟨r, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rwa [this]
          obtain ⟨p', hp', hlen'⟩ :=
            follow_chain_fwd hH e v (r + 1) (by omega) (by omega) rest hnext_eq hrest_path
              hrest_avoid
          refine ⟨p', hp', ?_⟩
          simp only [Walk.length_cons]; omega
termination_by r _ _ _ _ _ _ _ => longWeight k d q e - r

/-- Symmetrically, following a simple path backward along the degree-2 subdivision chain of `e`
from `chainV e ⟨r, _⟩` (`1 ≤ r < longWeight e`) without revisiting `chainV e ⟨r + 1, _⟩` forces
the path to exit at `vMacro (longStart e)` after `r` steps. -/
private lemma follow_chain_bwd {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)}
    (hH : H ≤ fullAbboudGraph k d q) (e : LongEdge k d q) (v : MacroV k d q) :
    ∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrw : r < longWeight k d q e) {u : AbboudV k d q}
      (p : H.Walk u (vMacro v)), u = chainV e ⟨r, by omega⟩ →
      p.IsPath → chainV e ⟨r + 1, by omega⟩ ∉ p.support →
      ∃ p' : H.Walk (vMacro (longStart e)) (vMacro v),
        p'.IsPath ∧ p.length = r + p'.length := by
  intro r _hr1 hrw u p hu hp havoid
  have hcur : u = vSub e ⟨r - 1, by omega⟩ := by
    rw [hu, ← chainV_interior e ⟨r - 1, by omega⟩]
    congr 1; exact Fin.ext (by simp; omega)
  cases p with
  | nil =>
      simp at hcur
  | @cons _ next _ hadj rest =>
      have hadj' : (fullAbboudGraph k d q).Adj (vSub e ⟨r - 1, by omega⟩) next :=
        hcur ▸ hH hadj
      rcases fullAbboudGraph_adj_vSub hadj' with hback | hfwd
      · have hrest_path : rest.IsPath := hp.of_cons
        have hnot_cur : chainV e ⟨r, by omega⟩ ∉ rest.support := by
          have hnd := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hu ▸ hnd.1
        by_cases hfirst : r = 1
        · have hnext_start : next = vMacro (longStart e) := by
            rw [hback, ← chainV_zero e]
            congr 1; exact Fin.ext (by simp; omega)
          refine ⟨rest.copy hnext_start rfl, isPath_copy hrest_path hnext_start rfl, ?_⟩
          simp only [Walk.length_cons, Walk.length_copy]; omega
        · have hrest_avoid : chainV e ⟨(r - 1) + 1, by omega⟩ ∉ rest.support := by
            have : (⟨(r - 1) + 1, by omega⟩ : Fin (longWeight k d q e + 1)) = ⟨r, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rwa [this]
          obtain ⟨p', hp', hlen'⟩ :=
            follow_chain_bwd hH e v (r - 1) (by omega) (by omega) rest hback hrest_path hrest_avoid
          refine ⟨p', hp', ?_⟩
          simp only [Walk.length_cons]; omega
      · exfalso
        have hmem : next ∈ (Walk.cons hadj rest).support := by
          simp [Walk.support_cons, Walk.start_mem_support]
        have hnext_eq : next = chainV e ⟨r + 1, by omega⟩ := by
          rw [hfwd]; congr 1; exact Fin.ext (by simp; omega)
        exact havoid (hnext_eq ▸ hmem)
termination_by r _ _ _ _ _ _ _ => r

/-- Compressing any simple path in `H ≤ fullAbboudGraph` between macro-vertices into a
`MacroWalk` of identical length. -/
theorem compress_path {k d q : ℕ} {H : SimpleGraph (AbboudV k d q)}
    (hH : H ≤ fullAbboudGraph k d q) :
    ∀ (len : ℕ) {u v : MacroV k d q} (p : H.Walk (vMacro u) (vMacro v)),
      p.IsPath → p.length ≤ len →
      Nonempty {mw : MacroWalk H u v // mw.len = p.length}
  | len, u, v, p, hp, hlen =>
    match p with
    | .nil => ⟨⟨.nil u, rfl⟩⟩
    | .cons (v := next) hadj rest => by
        have hlen_pos : 1 ≤ len := by simp only [Walk.length_cons] at hlen; omega
        cases next with
        | inl m =>
            have hrest_len : rest.length ≤ len - 1 := by
              simp only [Walk.length_cons] at hlen; omega
            obtain ⟨⟨mw_rest, hmw_len⟩⟩ :=
              compress_path hH (len - 1) rest hp.of_cons hrest_len
            exact ⟨⟨.short hadj mw_rest, by simp [MacroWalk.len, hmw_len]; omega⟩⟩
        | inr s =>
            obtain ⟨e, i⟩ := s
            have hfull : (fullAbboudGraph k d q).Adj (vSub e i) (vMacro u) := (hH hadj).symm
            have hnd := hp.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            have hnot_u : vMacro u ∉ rest.support := hnd.1
            have h4 := four_le_longWeight k d q e
            rcases fullAbboudGraph_adj_vSub hfull with h0 | hw
            · have hi0 : i.1 = 0 := by
                unfold chainV at h0
                by_cases hc0 : i.1 = 0
                · exact hc0
                · by_cases hcw : i.1 = longWeight k d q e
                  · omega
                  · simp [hc0, hcw] at h0
              have hu_eq : u = longStart e := by
                have h1 : chainV e ⟨i.1, by omega⟩ = vMacro (longStart e) := by
                  rw [← chainV_zero e]; congr 1; exact Fin.ext hi0
                rw [h1] at h0; simpa using h0
              subst hu_eq
              have hnext_eq : vSub e i = chainV e ⟨1, by omega⟩ := by
                rw [← chainV_interior e i]
                congr 1; exact Fin.ext (by simp [hi0])
              have hrest_avoid : chainV e ⟨1 - 1, by omega⟩ ∉ rest.support := by
                rw [chainV_zero]; exact hnot_u
              obtain ⟨p', hp', hplen⟩ :=
                follow_chain_fwd hH e v 1 le_rfl (by omega) rest hnext_eq hp.of_cons hrest_avoid
              have hp'_len : p'.length ≤ len - 1 := by
                simp only [Walk.length_cons] at hlen; omega
              obtain ⟨⟨mw_rest, hmw_len⟩⟩ := compress_path hH (len - 1) p' hp' hp'_len
              refine ⟨⟨.fwd (e := e) mw_rest, ?_⟩⟩
              simp only [MacroWalk.len, hmw_len, Walk.length_cons]
              omega
            · have hiw : i.1 + 2 = longWeight k d q e := by
                unfold chainV at hw
                by_cases hcw : i.1 + 2 = longWeight k d q e
                · exact hcw
                · simp only [hcw, ↓reduceDIte] at hw
                  have hne0 : ¬ i.1 + 2 = 0 := by omega
                  simp only [hne0, ↓reduceDIte] at hw
                  simp at hw
              have hu_eq : u = longEnd e := by
                have h1 : chainV e ⟨i.1 + 2, by omega⟩ = vMacro (longEnd e) := by
                  rw [← chainV_last e]; congr 1; exact Fin.ext hiw
                rw [h1] at hw; simpa using hw
              subst hu_eq
              have hnext_eq : vSub e i = chainV e ⟨longWeight k d q e - 1, by omega⟩ := by
                rw [← chainV_interior e i]
                congr 1; exact Fin.ext (by dsimp only; omega)
              have hrest_avoid :
                  chainV e ⟨longWeight k d q e - 1 + 1, by omega⟩ ∉ rest.support := by
                have : (⟨longWeight k d q e - 1 + 1, by omega⟩ : Fin (longWeight k d q e + 1)) =
                    ⟨longWeight k d q e, Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
                rw [this, chainV_last]; exact hnot_u
              obtain ⟨p', hp', hplen⟩ :=
                follow_chain_bwd hH e v (longWeight k d q e - 1) (by omega) (by omega) rest
                  hnext_eq hp.of_cons hrest_avoid
              have hp'_len : p'.length ≤ len - 1 := by
                simp only [Walk.length_cons] at hlen; omega
              obtain ⟨⟨mw_rest, hmw_len⟩⟩ := compress_path hH (len - 1) p' hp' hp'_len
              refine ⟨⟨.bwd (e := e) mw_rest, ?_⟩⟩
              simp only [MacroWalk.len, hmw_len, Walk.length_cons]
              omega
termination_by len _ _ _ _ _ => len


/-- Explicit vertex-count constant `C_N(k, d)` satisfying `|AbboudV k d q| ≤ C_N * q^{3d+2}` for
every `q ≥ 1`. -/
@[expose] def abCardConst (k d : ℕ) : ℕ :=
  let a := 2 * (k + 1)
  (2 * a ^ (2 * d) + 2 * a * a ^ (3 * d) +
    a * a ^ (3 * d) * (3 * a * (k + 1) * d * a ^ 2 + a + k + 2)) + 1

theorem card_abboudV_le (k d q : ℕ) (hq : 1 ≤ q) :
    Fintype.card (AbboudV k d q) ≤ abCardConst k d * q ^ (3 * d + 2) := by
  have hR_eq : abR k q = (2 * (k + 1)) * q := rfl
  set a := 2 * (k + 1)
  have hq1 : 1 ≤ q := hq
  have hq_pow_le : ∀ e₁ e₂ : ℕ, e₁ ≤ e₂ → q ^ e₁ ≤ q ^ e₂ :=
    fun e₁ e₂ h ↦ Nat.pow_le_pow_right hq1 h
  have hcard_vec : Fintype.card (AbVec d (abR k q)) = a ^ d * q ^ d := by
    simp [AbVec, hR_eq, mul_pow]
  have hcard_src :
      Fintype.card (AbVec d (abR k q) × AbVec d (abR k q)) = a ^ (2 * d) * q ^ (2 * d) := by
    rw [Fintype.card_prod, hcard_vec]
    have : a ^ d * q ^ d * (a ^ d * q ^ d) = (a ^ d * a ^ d) * (q ^ d * q ^ d) := by ring
    rw [this, ← pow_add, ← pow_add, two_mul]
  have hcard_port :
      Fintype.card (Fin (2 * (k + 1) - 1) × AbVec d (abR k q) × AbVec d (abR k q) ×
        AbVec d (abR k q)) ≤ a * a ^ (3 * d) * q ^ (3 * d) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hcard_vec]
    have hpow : a ^ d * q ^ d * (a ^ d * q ^ d * (a ^ d * q ^ d)) = a ^ (3 * d) * q ^ (3 * d) := by
      have : a ^ (3 * d) = a ^ d * a ^ d * a ^ d := by rw [← pow_add, ← pow_add]; congr 1; omega
      have : q ^ (3 * d) = q ^ d * q ^ d * q ^ d := by rw [← pow_add, ← pow_add]; congr 1; omega
      ring
    rw [hpow, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hcard_long : Fintype.card (LongEdge k d q) = a * a ^ (3 * d) * q ^ (3 * d) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hcard_vec]
    have hpow : a ^ d * q ^ d * (a ^ d * q ^ d * (a ^ d * q ^ d)) = a ^ (3 * d) * q ^ (3 * d) := by
      have : a ^ (3 * d) = a ^ d * a ^ d * a ^ d := by rw [← pow_add, ← pow_add]; congr 1; omega
      have : q ^ (3 * d) = q ^ d * q ^ d * q ^ d := by rw [← pow_add, ← pow_add]; congr 1; omega
      ring
    rw [hpow, ← mul_assoc]
  have hw_bound : ∀ e : LongEdge k d q,
      longWeight k d q e - 1 ≤ (3 * a * (k + 1) * d * a ^ 2 + a + k + 2) * q ^ 2 := by
    intro e
    have h1 := longWeight_le_max k d q e
    have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq1
    have hR2 : (abR k q) ^ 2 = a ^ 2 * q ^ 2 := by rw [hR_eq, mul_pow]
    unfold abW0 at h1
    rw [hR2] at h1
    have h2 : 2 * (k + 1) * (k + 1) * d * (a ^ 2 * q ^ 2) + (k + 1) * (d * (a ^ 2 * q ^ 2)) =
        (a + 1) * (k + 1) * d * a ^ 2 * q ^ 2 := by
      dsimp only [a]; ring
    have h3 : (a + 1) * (k + 1) * d * a ^ 2 ≤ 3 * a * (k + 1) * d * a ^ 2 := by
      have ha1 : a + 1 ≤ 3 * a := by dsimp only [a]; omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha1))
    have h4 : (a + k + 2) ≤ (a + k + 2) * q ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    have h5 : (3 * a * (k + 1) * d * a ^ 2 + a + k + 2) * q ^ 2 =
        3 * a * (k + 1) * d * a ^ 2 * q ^ 2 + (a + k + 2) * q ^ 2 := by ring
    have h6 : (a + 1) * (k + 1) * d * a ^ 2 * q ^ 2 ≤ 3 * a * (k + 1) * d * a ^ 2 * q ^ 2 :=
      Nat.mul_le_mul_right _ h3
    omega
  have hcard_sub : Fintype.card (Σ e : LongEdge k d q, Fin (longWeight k d q e - 1)) ≤
      a * a ^ (3 * d) * (3 * a * (k + 1) * d * a ^ 2 + a + k + 2) * q ^ (3 * d + 2) := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    calc ∑ e : LongEdge k d q, (longWeight k d q e - 1)
        ≤ ∑ _e : LongEdge k d q, (3 * a * (k + 1) * d * a ^ 2 + a + k + 2) * q ^ 2 :=
          Finset.sum_le_sum fun e _ ↦ hw_bound e
      _ = Fintype.card (LongEdge k d q) * ((3 * a * (k + 1) * d * a ^ 2 + a + k + 2) * q ^ 2) := by
          simp
      _ = a * a ^ (3 * d) * (3 * a * (k + 1) * d * a ^ 2 + a + k + 2) * (q ^ (3 * d) * q ^ 2) := by
          rw [hcard_long]; ring
      _ = a * a ^ (3 * d) * (3 * a * (k + 1) * d * a ^ 2 + a + k + 2) * q ^ (3 * d + 2) := by
          rw [pow_add]
  have hmacro : Fintype.card (MacroV k d q) ≤
      (2 * a ^ (2 * d) + 2 * a * a ^ (3 * d)) * q ^ (3 * d + 2) := by
    simp only [MacroV, Fintype.card_sum, hcard_src]
    have hq2d : q ^ (2 * d) ≤ q ^ (3 * d + 2) := hq_pow_le _ _ (by omega)
    have hq3d : q ^ (3 * d) ≤ q ^ (3 * d + 2) := hq_pow_le _ _ (by omega)
    have h1 : a ^ (2 * d) * q ^ (2 * d) ≤ a ^ (2 * d) * q ^ (3 * d + 2) :=
      Nat.mul_le_mul_left _ hq2d
    have h2 : a * a ^ (3 * d) * q ^ (3 * d) ≤ a * a ^ (3 * d) * q ^ (3 * d + 2) :=
      Nat.mul_le_mul_left _ hq3d
    calc a ^ (2 * d) * q ^ (2 * d) + (a ^ (2 * d) * q ^ (2 * d) +
            (Fintype.card (Fin (2 * (k + 1) - 1) × AbVec d (abR k q) × AbVec d (abR k q) ×
              AbVec d (abR k q)) +
             Fintype.card (Fin (2 * (k + 1) - 1) × AbVec d (abR k q) × AbVec d (abR k q) ×
              AbVec d (abR k q))))
        ≤ a ^ (2 * d) * q ^ (3 * d + 2) + (a ^ (2 * d) * q ^ (3 * d + 2) +
            (a * a ^ (3 * d) * q ^ (3 * d + 2) + a * a ^ (3 * d) * q ^ (3 * d + 2))) := by
          have := hcard_port.trans h2
          omega
      _ = (2 * a ^ (2 * d) + 2 * a * a ^ (3 * d)) * q ^ (3 * d + 2) := by ring
  rw [Fintype.card_sum]
  have hab_eq : abCardConst k d =
      (2 * a ^ (2 * d) + 2 * a * a ^ (3 * d) +
        a * a ^ (3 * d) * (3 * a * (k + 1) * d * a ^ 2 + a + k + 2)) + 1 := rfl
  rw [hab_eq]
  have hexp :
      ((2 * a ^ (2 * d) + 2 * a * a ^ (3 * d) +
          a * a ^ (3 * d) * (3 * a * (k + 1) * d * a ^ 2 + a + k + 2)) + 1) * q ^ (3 * d + 2) =
      (2 * a ^ (2 * d) + 2 * a * a ^ (3 * d)) * q ^ (3 * d + 2) +
        a * a ^ (3 * d) * (3 * a * (k + 1) * d * a ^ 2 + a + k + 2) * q ^ (3 * d + 2) +
        q ^ (3 * d + 2) := by ring
  omega


end AbboudBodwinConstruction

end Papers.arxiv_2302_09652
