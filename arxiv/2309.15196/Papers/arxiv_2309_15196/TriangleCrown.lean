module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, and
Ismael G. Yero, "Resolvability and convexity properties in the Sierpiński product of graphs",
arXiv:2309.15196 (v1), https://arxiv.org/abs/2309.15196. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The Triangle-Crown Graph Family $F_k$ and Its Metric Dimension

This module defines and analyzes the triangle-crown graph family `triangleCrownGraph` ($F_k$)
introduced in Section 3 of Henning, Klavžar, and Yero (`arXiv:2309.15196v1`)
on canonical `SimpleGraph` carriers under standard Lean axioms:

1. **Definition and adjacency API (`triangleCrownGraph`)**: `triangleCrownGraph k` is the graph on
   `Fin (2 * k) ⊕ Fin k` formed from the cycle `cycleGraph (2 * k)` ($v_0, \dots, v_{2k-1}$)
   together with $k$ pairwise non-adjacent apex vertices `Sum.inr i` ($u_{2i}$), each adjacent to
   `Sum.inl ⟨2 * i.1, _⟩` ($v_{2i}$) and `Sum.inl ⟨if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1, _⟩`
   ($v_{2i - 1} \bmod 2k$).
2. **Shift symmetry and exact distances**: establishes the vertex-transitive cycle rotation
   isomorphism `triangleCrownShiftIso`, proves connectedness for $k \ge 2$, and establishes exact
   closed-form distances from every apex vertex $u_{2s}$ via `triangleCrownZeroDist`.
3. **Metric dimension formula (Lemma 3.2)**: proves `metricDim_triangleCrownGraph`
   ($\dim(F_k) = 2$ for every $k \ge 3$) using the two-vertex resolving set
   $\{u_0, u_{2(\lceil k / 2 \rceil - 1)}\}$, together with the concrete evaluation
   `metricDim_triangleCrownGraph_five`.

## Main declarations

* `Papers.arxiv_2309_15196.triangleCrownGraph`,
  `Papers.arxiv_2309_15196.triangleCrownGraph_def`,
  `Papers.arxiv_2309_15196.triangleCrownGraph_adj_inl_inl`,
  `Papers.arxiv_2309_15196.triangleCrownGraph_adj_inr_inl`,
  `Papers.arxiv_2309_15196.triangleCrownGraph_adj_inl_inr`,
  `Papers.arxiv_2309_15196.triangleCrownGraph_adj_inr_inr`,
  `Papers.arxiv_2309_15196.instDecidableRelTriangleCrownGraphAdj`.
* `Papers.arxiv_2309_15196.metricDim_triangleCrownGraph`,
  `Papers.arxiv_2309_15196.metricDim_triangleCrownGraph_five`.

## Source correspondence

* Section 3, graph family $F_k$ and Lemma 3.2: `triangleCrownGraph` and
  `metricDim_triangleCrownGraph`.

## Formalization Notes

* Formalization notes: in the proof of Lemma 3.2 (`main.tex:419-446`), minor index-boundary
  slips appear in the intermediate partition $A_1 \cup A_2$ (writing $u_{2\lceil k/2 \rceil}$ in
  $A_1$ and $u_{2k - i}$ in Case 3); neither affects the lemma statement $\dim(F_k) = 2$ nor the
  claimed two-vertex metric basis $S = \{u_0, u_{2(\lceil k/2 \rceil - 1)}\}$, which resolves $F_k$
  for every $k \ge 3$ (`metricDim_triangleCrownGraph`).
-/

public section

namespace Papers.arxiv_2309_15196

open SimpleGraph

/-! ### 1. Definition and Adjacency API for $F_k$ (`triangleCrownGraph`) -/

section DefinitionAndAPI

/-- The **triangle-crown graph** `triangleCrownGraph k` ($F_k$), defined on
`Fin (2 * k) ⊕ Fin k` by taking `cycleGraph (2 * k)` on the left summand `Fin (2 * k)` ($v_0,
\dots, v_{2k - 1}$) together with `k` pairwise non-adjacent apex vertices `Sum.inr i` ($u_{2i}$,
`i : Fin k`), each adjacent to `Sum.inl a` when `a.1 = 2 * i.1` ($v_{2i}$) or
`a.1 = if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1` ($v_{2i - 1} \bmod 2k$). -/
@[expose, nolint defsWithUnderscore]
def triangleCrownGraph (k : ℕ) : SimpleGraph (Fin (2 * k) ⊕ Fin k) where
  Adj x y :=
    match x, y with
    | .inl a, .inl b => (cycleGraph (2 * k)).Adj a b
    | .inr i, .inl a => a.1 = 2 * i.1 ∨ a.1 = if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1
    | .inl a, .inr i => a.1 = 2 * i.1 ∨ a.1 = if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl a => exact (cycleGraph (2 * k)).loopless.irrefl a h
    | inr _ => exact h⟩

/-- Definitional unfolding of adjacency in `triangleCrownGraph`. -/
theorem triangleCrownGraph_def (k : ℕ) (x y : Fin (2 * k) ⊕ Fin k) :
    (triangleCrownGraph k).Adj x y =
      match x, y with
      | .inl a, .inl b => (cycleGraph (2 * k)).Adj a b
      | .inr i, .inl a => a.1 = 2 * i.1 ∨ a.1 = if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1
      | .inl a, .inr i => a.1 = 2 * i.1 ∨ a.1 = if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1
      | .inr _, .inr _ => False := rfl

@[simp, grind =]
theorem triangleCrownGraph_adj_inl_inl {k : ℕ} {a b : Fin (2 * k)} :
    (triangleCrownGraph k).Adj (.inl a) (.inl b) ↔ (cycleGraph (2 * k)).Adj a b := Iff.rfl

@[simp, grind =]
theorem triangleCrownGraph_adj_inr_inl {k : ℕ} {i : Fin k} {a : Fin (2 * k)} :
    (triangleCrownGraph k).Adj (.inr i) (.inl a) ↔
      a.1 = 2 * i.1 ∨ a.1 = (if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1) := Iff.rfl

@[simp, grind =]
theorem triangleCrownGraph_adj_inl_inr {k : ℕ} {a : Fin (2 * k)} {i : Fin k} :
    (triangleCrownGraph k).Adj (.inl a) (.inr i) ↔
      a.1 = 2 * i.1 ∨ a.1 = (if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1) := Iff.rfl

@[simp, grind =]
theorem triangleCrownGraph_adj_inr_inr {k : ℕ} {i j : Fin k} :
    (triangleCrownGraph k).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

/-- Adjacency in `triangleCrownGraph k` is decidable for every `k : ℕ`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableRelTriangleCrownGraphAdj (k : ℕ) :
    DecidableRel (triangleCrownGraph k).Adj := fun x y ↦
  match x, y with
  | .inl a, .inl b => inferInstanceAs (Decidable ((cycleGraph (2 * k)).Adj a b))
  | .inr i, .inl a =>
    inferInstanceAs
      (Decidable (a.1 = 2 * i.1 ∨ a.1 = if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1))
  | .inl a, .inr i =>
    inferInstanceAs
      (Decidable (a.1 = 2 * i.1 ∨ a.1 = if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1))
  | .inr _, .inr _ => isFalse id

end DefinitionAndAPI

/-! ### 2. Modular Cycle Helpers, Shift Automorphisms, and Distance Formulas -/

section DistancesAndMetricDim

private lemma fin_add_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (u : Fin m) :
    (u + 1).1 = if u.1 + 1 < m then u.1 + 1 else 0 := by
  have h1 : (1 : Fin m).val = 1 := Fin.val_one' m ▸ Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  by_cases hlt : u.1 + 1 < m
  · simp [hlt, Nat.mod_eq_of_lt hlt]
  · simp [show u.1 + 1 = m by omega]

private lemma fin_add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 ≠ i - 1 := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    have hsub : (i + 1) - (i - 1) = 0 := sub_eq_zero.mpr h
    rwa [show (i + 1) - (i - 1) = (1 : Fin n) + 1 by abel] at hsub
  have h1val : (1 : Fin n).val = 1 := Fin.val_one' n ▸ Nat.mod_eq_of_lt (by omega)
  have h2val : ((1 : Fin n) + 1).val = 2 := by
    rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : 2 < n)]
  have h0 : ((1 : Fin n) + 1).val = 0 := congrArg Fin.val h2
  omega

private lemma cycleGraph_adj_iff_eq_add_one_or_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (i j : Fin n) : (cycleGraph n).Adj i j ↔ j = i + 1 ∨ j = i - 1 := by
  refine ⟨fun hadj ↦ ?_, ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (add_sub_cancel_right j 1).symm
  · rintro (rfl | rfl)
    · exact TauCeti.cycleGraph_adj_add_one hn i
    · convert (TauCeti.cycleGraph_adj_add_one hn (i - 1)).symm using 2
      exact (sub_add_cancel i 1).symm

private def evenCycleVertex {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨2 * i.1, by omega⟩

private lemma evenCycleVertex_sub_one_val {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k) (i : Fin k) :
    (evenCycleVertex i - 1).1 = if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1 := by
  have h1val : (1 : Fin (2 * k)).val = 1 := Fin.val_one' (2 * k) ▸ Nat.mod_eq_of_lt (by omega)
  by_cases hi : i.1 = 0
  · have hev : evenCycleVertex i = 0 := Fin.ext (by simp [evenCycleVertex, hi])
    have h1ne0 : (1 : Fin (2 * k)) ≠ 0 := fun h ↦ by
      have h0 := congrArg Fin.val h; rw [h1val] at h0; exact Nat.one_ne_zero h0
    rw [hev, zero_sub, Fin.val_neg]; simp only [h1ne0, ↓reduceIte, hi]; rw [h1val]
  · have hle : (1 : Fin (2 * k)) ≤ evenCycleVertex i := by
      rw [Fin.le_def, h1val]; dsimp [evenCycleVertex]; omega
    rw [Fin.coe_sub_iff_le.mpr hle, h1val]; simp [evenCycleVertex, hi]

private lemma triangleCrownGraph_adj_inr_inl_iff_fin {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k)
    (i : Fin k) (a : Fin (2 * k)) :
    (triangleCrownGraph k).Adj (.inr i) (.inl a) ↔
      a = evenCycleVertex i ∨ a = evenCycleVertex i - 1 := by
  rw [triangleCrownGraph_adj_inr_inl, ← evenCycleVertex_sub_one_val hk i, Fin.ext_iff, Fin.ext_iff]
  rfl

private lemma evenCycleVertex_sub {k : ℕ} (j s : Fin k) :
    evenCycleVertex (j - s) = evenCycleVertex j - evenCycleVertex s := by
  ext
  by_cases hle : s ≤ j
  · have hle2 : evenCycleVertex s ≤ evenCycleVertex j := by
      rw [Fin.le_def] at hle ⊢; simp only [evenCycleVertex]; omega
    rw [Fin.coe_sub_iff_le.mpr hle2]; simp only [evenCycleVertex, Fin.coe_sub_iff_le.mpr hle]; omega
  · have hlt : j < s := not_le.mp hle
    have hlt2 : evenCycleVertex j < evenCycleVertex s := by
      rw [Fin.lt_def] at hlt ⊢; simp only [evenCycleVertex]; omega
    rw [Fin.coe_sub_iff_lt.mpr hlt2]; simp only [evenCycleVertex, Fin.coe_sub_iff_lt.mpr hlt]; omega

private lemma sub_eq_sub_add_iff {m : ℕ} [NeZero m] (a b c d : Fin m) :
    b - c = a - c + d ↔ b = a + d :=
  ⟨fun h ↦ by calc b = (b - c) + c := (sub_add_cancel b c).symm
    _ = (a - c + d) + c := by rw [h]
    _ = a + d := by abel, fun h ↦ by rw [h]; abel⟩

private lemma sub_eq_sub_sub_iff {m : ℕ} [NeZero m] (a b c d : Fin m) :
    b - c = a - c - d ↔ b = a - d :=
  ⟨fun h ↦ by calc b = (b - c) + c := (sub_add_cancel b c).symm
    _ = (a - c - d) + c := by rw [h]
    _ = a - d := by abel, fun h ↦ by rw [h]; abel⟩

private def triangleCrownShiftIso {k : ℕ} [NeZero k] [NeZero (2 * k)] (hk : 2 ≤ k) (s : Fin k) :
    triangleCrownGraph k ≃g triangleCrownGraph k where
  toEquiv :=
    { toFun := Sum.map (fun a ↦ a - evenCycleVertex s) (fun j ↦ j - s)
      invFun := Sum.map (fun a ↦ a + evenCycleVertex s) (fun j ↦ j + s)
      left_inv := fun x ↦ by cases x <;> simp
      right_inv := fun x ↦ by cases x <;> simp }
  map_rel_iff' {x y} := by
    have h2k : 3 ≤ 2 * k := by omega
    rcases x with a | i <;> rcases y with b | j
    · simp only [Equiv.coe_fn_mk, Sum.map_inl, triangleCrownGraph_adj_inl_inl,
        cycleGraph_adj_iff_eq_add_one_or_sub_one h2k, sub_eq_sub_add_iff, sub_eq_sub_sub_iff]
    · simp only [Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr,
        adj_comm (triangleCrownGraph k) (.inl _), triangleCrownGraph_adj_inr_inl_iff_fin hk,
        evenCycleVertex_sub, sub_left_inj, sub_eq_sub_sub_iff]
    · simp only [Equiv.coe_fn_mk, Sum.map_inr, Sum.map_inl,
        triangleCrownGraph_adj_inr_inl_iff_fin hk, evenCycleVertex_sub, sub_left_inj,
        sub_eq_sub_sub_iff]
    · simp

private lemma triangleCrownShiftIso_inl {k : ℕ} [NeZero k] [NeZero (2 * k)] (hk : 2 ≤ k)
    (s : Fin k) (a : Fin (2 * k)) :
    triangleCrownShiftIso hk s (.inl a) = .inl (a - evenCycleVertex s) := rfl

private lemma triangleCrownShiftIso_inr {k : ℕ} [NeZero k] [NeZero (2 * k)] (hk : 2 ≤ k)
    (s j : Fin k) : triangleCrownShiftIso hk s (.inr j) = .inr (j - s) := rfl

private def triangleCrownZeroDist (k : ℕ) : Fin (2 * k) ⊕ Fin k → ℕ
  | .inl a => 1 + min a.1 (2 * k - 1 - a.1)
  | .inr j => if j.1 = 0 then 0 else 2 + min (2 * j.1 - 1) (2 * k - 1 - 2 * j.1)

private lemma triangleCrownZeroDist_step_le {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k)
    {x y : Fin (2 * k) ⊕ Fin k} (hadj : (triangleCrownGraph k).Adj x y) :
    triangleCrownZeroDist k y ≤ triangleCrownZeroDist k x + 1 := by
  have h2k : 2 ≤ 2 * k := by omega
  rcases x with a | i <;> rcases y with b | j
  · rw [triangleCrownGraph_adj_inl_inl] at hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have := a.2; simp only [triangleCrownZeroDist, fin_add_one_val h2k a]; split_ifs <;> omega
    · have := b.2; simp only [triangleCrownZeroDist, fin_add_one_val h2k b]; split_ifs <;> omega
  · rw [triangleCrownGraph_adj_inl_inr] at hadj
    have := a.2; have := j.2; simp only [triangleCrownZeroDist]; split_ifs at hadj ⊢ <;> omega
  · rw [triangleCrownGraph_adj_inr_inl] at hadj
    have := b.2; have := i.2; simp only [triangleCrownZeroDist]; split_ifs at hadj ⊢ <;> omega
  · exact hadj.elim

private lemma triangleCrownZeroDist_le_walk_length {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k)
    {x y : Fin (2 * k) ⊕ Fin k} (p : (triangleCrownGraph k).Walk x y) :
    triangleCrownZeroDist k y ≤ triangleCrownZeroDist k x + p.length := by
  induction p with
  | nil => simp
  | @cons _ _ _ hadj _ ih =>
    have hstep := triangleCrownZeroDist_step_le hk hadj; rw [Walk.length_cons]; omega

private lemma exists_walk_triangleCrownGraph_from_zero {k : ℕ} (hk : 2 ≤ k)
    (x : Fin (2 * k) ⊕ Fin k) :
    ∃ p : (triangleCrownGraph k).Walk (.inr ⟨0, by omega⟩) x,
      p.length ≤ triangleCrownZeroDist k x := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have h2k : 3 ≤ 2 * k := by omega
  have h1val : (1 : Fin (2 * k)).val = 1 := Fin.val_one' (2 * k) ▸ Nat.mod_eq_of_lt (by omega)
  let u₀ : Fin k := ⟨0, by omega⟩
  have hfwd : ∀ (m : ℕ) (hm : m < 2 * k),
      ∃ p : (triangleCrownGraph k).Walk (.inr u₀) (.inl ⟨m, hm⟩), p.length = 1 + m := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨(triangleCrownGraph_adj_inr_inl.mpr (Or.inl rfl)).toWalk, rfl⟩
    | succ m ih =>
      intro hm; obtain ⟨p, hp⟩ := ih (by omega)
      have hadj : (triangleCrownGraph k).Adj (.inl ⟨m, by omega⟩) (.inl ⟨m + 1, hm⟩) := by
        rw [triangleCrownGraph_adj_inl_inl]
        convert TauCeti.cycleGraph_adj_add_one h2k ⟨m, by omega⟩ using 1
        ext; rw [Fin.val_add, h1val]; dsimp only; rw [Nat.mod_eq_of_lt hm]
      exact ⟨p.append hadj.toWalk, by rw [Walk.length_append, hp]; rfl⟩
  have hbwd : ∀ (m : ℕ) (hm : m < 2 * k),
      ∃ p : (triangleCrownGraph k).Walk (.inr u₀) (.inl ⟨2 * k - 1 - m, by omega⟩),
        p.length = 1 + m := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨(triangleCrownGraph_adj_inr_inl.mpr (Or.inr rfl)).toWalk, rfl⟩
    | succ m ih =>
      intro hm; obtain ⟨p, hp⟩ := ih (by omega)
      have hadj : (triangleCrownGraph k).Adj (.inl ⟨2 * k - 1 - m, by omega⟩)
          (.inl ⟨2 * k - 1 - (m + 1), by omega⟩) := by
        rw [triangleCrownGraph_adj_inl_inl]
        convert (TauCeti.cycleGraph_adj_add_one h2k
          ⟨2 * k - 1 - (m + 1), by omega⟩).symm using 1
        ext; rw [Fin.val_add, h1val]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact ⟨p.append hadj.toWalk, by rw [Walk.length_append, hp]; rfl⟩
  rcases x with a | j
  · by_cases hle : a.1 ≤ 2 * k - 1 - a.1
    · obtain ⟨p, hp⟩ := hfwd a.1 a.2; exact ⟨p, by simp only [triangleCrownZeroDist]; omega⟩
    · obtain ⟨p, hp⟩ := hbwd (2 * k - 1 - a.1) (by omega)
      have ha : (⟨2 * k - 1 - (2 * k - 1 - a.1), by omega⟩ : Fin (2 * k)) = a := by
        ext; dsimp; omega
      exact ⟨p.copy rfl (congrArg Sum.inl ha), by
        rw [Walk.length_copy, hp]; simp only [triangleCrownZeroDist]; omega⟩
  · by_cases hj0 : j.1 = 0
    · obtain rfl : j = u₀ := Fin.ext hj0; exact ⟨.nil, by simp [triangleCrownZeroDist, u₀]⟩
    · by_cases hle : 2 * j.1 - 1 ≤ 2 * k - 1 - 2 * j.1
      · obtain ⟨p, hp⟩ := hfwd (2 * j.1 - 1) (by omega)
        have hadj : (triangleCrownGraph k).Adj (.inl ⟨2 * j.1 - 1, by omega⟩) (.inr j) :=
          triangleCrownGraph_adj_inl_inr.mpr (Or.inr (by simp [hj0]))
        exact ⟨p.append hadj.toWalk, by
          rw [Walk.length_append, hp, show hadj.toWalk.length = 1 from rfl]
          simp only [triangleCrownZeroDist, hj0, ↓reduceIte]; omega⟩
      · obtain ⟨p, hp⟩ := hbwd (2 * k - 1 - 2 * j.1) (by omega)
        have ha : (⟨2 * k - 1 - (2 * k - 1 - 2 * j.1), by omega⟩ : Fin (2 * k)) =
            ⟨2 * j.1, by omega⟩ := by ext; dsimp; omega
        have hadj : (triangleCrownGraph k).Adj (.inl ⟨2 * j.1, by omega⟩) (.inr j) :=
          triangleCrownGraph_adj_inl_inr.mpr (Or.inl rfl)
        exact ⟨(p.copy rfl (congrArg Sum.inl ha)).append hadj.toWalk, by
          rw [Walk.length_append, Walk.length_copy, hp, show hadj.toWalk.length = 1 from rfl]
          simp only [triangleCrownZeroDist, hj0, ↓reduceIte]; omega⟩

private lemma connected_triangleCrownGraph {k : ℕ} (hk : 2 ≤ k) :
    (triangleCrownGraph k).Connected := by
  have : Nonempty (Fin (2 * k) ⊕ Fin k) := ⟨.inr ⟨0, by omega⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨px, -⟩ := exists_walk_triangleCrownGraph_from_zero hk x
  obtain ⟨py, -⟩ := exists_walk_triangleCrownGraph_from_zero hk y
  exact ⟨px.reverse.append py⟩

private lemma dist_triangleCrownGraph_inr_zero {k : ℕ} (hk : 2 ≤ k) (x : Fin (2 * k) ⊕ Fin k) :
    (triangleCrownGraph k).dist (.inr ⟨0, by omega⟩) x = triangleCrownZeroDist k x := by
  have : NeZero (2 * k) := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_walk_triangleCrownGraph_from_zero hk x; exact (dist_le p).trans hp
  · obtain ⟨p, hp⟩ :=
      (connected_triangleCrownGraph hk (.inr ⟨0, by omega⟩) x).exists_walk_length_eq_dist
    simpa [triangleCrownZeroDist, hp] using triangleCrownZeroDist_le_walk_length hk p

private lemma dist_triangleCrownGraph_inr {k : ℕ} [NeZero k] [NeZero (2 * k)] (hk : 2 ≤ k)
    (s : Fin k) (x : Fin (2 * k) ⊕ Fin k) :
    (triangleCrownGraph k).dist (.inr s) x =
      triangleCrownZeroDist k (triangleCrownShiftIso hk s x) := by
  have hshift := (triangleCrownShiftIso hk s).dist_eq (.inr s) x
  have hs0 : triangleCrownShiftIso hk s (.inr s) = .inr ⟨0, by omega⟩ := by
    rw [triangleCrownShiftIso_inr, sub_self]; rfl
  rw [hs0, dist_triangleCrownGraph_inr_zero hk] at hshift; exact hshift.symm

private lemma isNonLeaf_triangleCrownGraph {k : ℕ} (hk : 2 ≤ k) (v : Fin (2 * k) ⊕ Fin k) :
    (triangleCrownGraph k).IsNonLeaf v := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have h2k : 3 ≤ 2 * k := by omega
  rcases v with a | i
  · refine isNonLeaf_iff.mpr ⟨.inl (a + 1),
      triangleCrownGraph_adj_inl_inl.mpr (TauCeti.cycleGraph_adj_add_one h2k a), .inl (a - 1),
      triangleCrownGraph_adj_inl_inl.mpr
        ((cycleGraph_adj_iff_eq_add_one_or_sub_one h2k a (a - 1)).mpr (Or.inr rfl)),
      fun heq ↦ fin_add_one_ne_sub_one h2k a (Sum.inl.inj heq)⟩
  · refine isNonLeaf_iff.mpr ⟨.inl ⟨2 * i.1, by omega⟩,
      triangleCrownGraph_adj_inr_inl.mpr (Or.inl rfl),
      .inl ⟨if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1, by split_ifs <;> omega⟩,
      triangleCrownGraph_adj_inr_inl.mpr (Or.inr rfl), fun heq ↦ ?_⟩
    have hval := congrArg Fin.val (Sum.inl.inj heq)
    dsimp at hval; have := i.2; split_ifs at hval <;> omega

/-- For every `k ≥ 3`, the metric dimension of the triangle-crown graph `triangleCrownGraph k`
($F_k$) equals `2`: $\dim(F_k) = 2$. -/
theorem metricDim_triangleCrownGraph {k : ℕ} (hk : 3 ≤ k) :
    (triangleCrownGraph k).metricDim = 2 := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  have hk2 : 2 ≤ k := by omega
  have : Nontrivial (Fin (2 * k) ⊕ Fin k) :=
    ⟨.inl ⟨0, by omega⟩, .inr ⟨0, by omega⟩, Sum.inl_ne_inr⟩
  refine le_antisymm ?_ (two_le_metricDim_of_forall_isNonLeaf (isNonLeaf_triangleCrownGraph hk2))
  let u₀ : Fin k := ⟨0, by omega⟩
  let uₘ : Fin k := ⟨(k + 1) / 2 - 1, by omega⟩
  let S : Finset (Fin (2 * k) ⊕ Fin k) := {.inr u₀, .inr uₘ}
  refine (metricDim_le_of_isMetricGenerator (S := S) ?_).trans Finset.card_le_two
  rw [(connected_triangleCrownGraph hk2).isMetricGenerator_iff_dist]
  intro x y hxy
  by_contra hnot; push Not at hnot
  have h0 := hnot (.inr u₀) (by simp [S])
  have hm := hnot (.inr uₘ) (by simp [S])
  rw [dist_triangleCrownGraph_inr_zero hk2, dist_triangleCrownGraph_inr_zero hk2] at h0
  rw [dist_triangleCrownGraph_inr hk2 uₘ, dist_triangleCrownGraph_inr hk2 uₘ] at hm
  have hsub_inl : ∀ a : Fin (2 * k), (a - evenCycleVertex uₘ).1 =
      if 2 * ((k + 1) / 2 - 1) ≤ a.1 then a.1 - 2 * ((k + 1) / 2 - 1)
      else 2 * k + a.1 - 2 * ((k + 1) / 2 - 1) := fun a ↦ by
    by_cases hle : evenCycleVertex uₘ ≤ a
    · rw [Fin.coe_sub_iff_le.mpr hle]; rw [Fin.le_def] at hle
      dsimp [evenCycleVertex, uₘ] at hle ⊢; split_ifs; omega
    · have hlt : a < evenCycleVertex uₘ := not_le.mp hle
      rw [Fin.coe_sub_iff_lt.mpr hlt]; rw [Fin.lt_def] at hlt
      dsimp [evenCycleVertex, uₘ] at hlt ⊢; split_ifs <;> omega
  have hsub_inr : ∀ j : Fin k, (j - uₘ).1 =
      if (k + 1) / 2 - 1 ≤ j.1 then j.1 - ((k + 1) / 2 - 1)
      else k + j.1 - ((k + 1) / 2 - 1) := fun j ↦ by
    by_cases hle : uₘ ≤ j
    · rw [Fin.coe_sub_iff_le.mpr hle]; rw [Fin.le_def] at hle
      dsimp [uₘ] at hle ⊢; split_ifs; omega
    · have hlt : j < uₘ := not_le.mp hle
      rw [Fin.coe_sub_iff_lt.mpr hlt]; rw [Fin.lt_def] at hlt
      dsimp [uₘ] at hlt ⊢; split_ifs <;> omega
  rcases x with a | i <;> rcases y with b | j
  · have := a.2; have := b.2
    have hne : a.1 ≠ b.1 := fun h ↦ hxy (congrArg Sum.inl (Fin.ext h))
    rw [triangleCrownShiftIso_inl, triangleCrownShiftIso_inl] at hm
    dsimp only [triangleCrownZeroDist] at h0 hm
    rw [hsub_inl a, hsub_inl b] at hm; split_ifs at hm <;> omega
  · have := a.2; have := j.2
    rw [triangleCrownShiftIso_inl, triangleCrownShiftIso_inr] at hm
    dsimp only [triangleCrownZeroDist] at h0 hm
    rw [hsub_inl a, hsub_inr j] at hm; split_ifs at h0 hm <;> omega
  · have := i.2; have := b.2
    rw [triangleCrownShiftIso_inr, triangleCrownShiftIso_inl] at hm
    dsimp only [triangleCrownZeroDist] at h0 hm
    rw [hsub_inr i, hsub_inl b] at hm; split_ifs at h0 hm <;> omega
  · have := i.2; have := j.2
    have hne : i.1 ≠ j.1 := fun h ↦ hxy (congrArg Sum.inr (Fin.ext h))
    rw [triangleCrownShiftIso_inr, triangleCrownShiftIso_inr] at hm
    dsimp only [triangleCrownZeroDist] at h0 hm
    rw [hsub_inr i, hsub_inr j] at hm; split_ifs at h0 hm <;> omega

/-- Concrete evaluation of Lemma 3.2 on the `k = 5` triangle-crown graph:
`(triangleCrownGraph 5).metricDim = 2`. -/
theorem metricDim_triangleCrownGraph_five : (triangleCrownGraph 5).metricDim = 2 :=
  metricDim_triangleCrownGraph (by decide)

end DistancesAndMetricDim

end Papers.arxiv_2309_15196
