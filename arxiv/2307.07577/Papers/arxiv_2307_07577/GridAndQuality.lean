module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krish Matta, Xiaoyuan Liu, Ilya Safro,
   "Decomposition Based Refinement for the Network Interdiction Problem", arXiv:2307.07577,
   https://arxiv.org/abs/2307.07577. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2307_07577.Algorithm

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Grid Networks, Quality Metric, and Joint Non-Vacuity Witnesses

This module formalizes Section 5 (`main.tex:285-326`) of Matta, Liu, and Safro (`arXiv:2307.07577`):
the directed `h × w` grid networks with source `s` and sink `t` (`main.tex:285, 298`, Figure 1),
the arc-count identity `|A| = 2(|N| - 2)` for square `m × m` grids (`main.tex:298`), topological
acyclicity and shortest-path bounds for weights in `[1, 10]`, the solution quality metric
`q(r, f) = (r - f) / max(r, f)` (Eq. `(4)`, `eq:qual`, `main.tex:300-304`), and concrete
non-degenerate joint-hypothesis witnesses (`3 × 3` grid and 4-node diamond network) instantiating
every main theorem in the formalization.

## Main definitions

* `Papers.arxiv_2307_07577.GridVertex`, `GridAdj`, `GridArc`: `h × w` directed grid network
  with source `s`, sink `t`, forward horizontal arcs, and downward vertical arcs (`main.tex:285`).
* `Papers.arxiv_2307_07577.qualityMetric`: solution quality ratio `(r - f) / max(r, f)`
  (`eq:qual`, `main.tex:301-303`).
* `Papers.arxiv_2307_07577.grid3x3Instance` and `diamondInstance`: concrete non-degenerate SPNI
  instances (`3 × 3` grid from Figure 1 and 4-node diamond with strict interdiction gain).

## Main results

* `Papers.arxiv_2307_07577.card_gridVertex` and `card_gridArc`: `|N| = h * w + 2` and
  `|A| + w = 2 * h * w + h` for `1 ≤ h, 1 ≤ w`.
* `Papers.arxiv_2307_07577.card_gridArc_square` and `card_gridArc_eq_two_mul_iff`:
  for square `m × m` grids (`1 ≤ m`), `|A| = 2(|N| - 2)` (`main.tex:298`), and for general
  `h × w` grids (`1 ≤ h, 1 ≤ w`), `|A| = 2(|N| - 2) ↔ h = w`.
* `Papers.arxiv_2307_07577.grid_acyclic` and `grid_shortestPath_bounds`: directed grids are
  acyclic, reachable for `1 ≤ h, w`, and satisfy `w - 1 ≤ calcLength P ∅ ≤ 10 * (w - 1)` when
  terminal arcs have weight `0` and interior arcs have weights in `[1, 10]`.
* `Papers.arxiv_2307_07577.qualityMetric_pos_iff`, `qualityMetric_mem_Icc`,
  `qualityMetric_antisymm`, `qualityMetric_scale_inv`: complete algebraic and order properties of
  Eq. `(4)`.
* `Papers.arxiv_2307_07577.diamond_joint_nonvacuity` and `grid3x3_nonvacuity`: unconditional
  joint non-vacuity witnesses for all headline theorems on intended-domain networks.
-/

public section

namespace Papers.arxiv_2307_07577

open TauCeti

/-! ### Directed `h × w` Grid Networks (`main.tex:285-298`) -/

section GridNetwork

/-- Vertices of the generated `h × w` grid network (`main.tex:285`, Figure 1):
source `source`, sink `sink`, and grid cells `(r, c) ∈ Fin h × Fin w`. -/
inductive GridVertex (h w : ℕ) : Type
  | source : GridVertex h w
  | sink : GridVertex h w
  | cell : Fin h → Fin w → GridVertex h w
deriving DecidableEq

/-- Equivalence between `GridVertex h w` and `Unit ⊕ Unit ⊕ (Fin h × Fin w)`. -/
def gridVertexEquiv (h w : ℕ) : GridVertex h w ≃ Unit ⊕ Unit ⊕ (Fin h × Fin w) where
  toFun
    | .source => Sum.inl ()
    | .sink => Sum.inr (Sum.inl ())
    | .cell r c => Sum.inr (Sum.inr (r, c))
  invFun
    | Sum.inl () => .source
    | Sum.inr (Sum.inl ()) => .sink
    | Sum.inr (Sum.inr (r, c)) => .cell r c
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | (⟨⟩ | ⟨r, c⟩) <;> rfl

/-- `Fintype` instance on `GridVertex h w`. -/
instance instFintypeGridVertex (h w : ℕ) : Fintype (GridVertex h w) :=
  Fintype.ofEquiv _ (gridVertexEquiv h w).symm

/-- Number of nodes in an `h × w` grid network: `|N| = h * w + 2` (`main.tex:285, 298`). -/
theorem card_gridVertex (h w : ℕ) :
    Fintype.card (GridVertex h w) = h * w + 2 := by
  rw [Fintype.card_congr (gridVertexEquiv h w)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Directed adjacency relation of the `h × w` grid network (`main.tex:285`):
- `source` connects to all nodes in column `0`;
- all nodes in column `w - 1` connect to `sink`;
- horizontal arcs point forward `(r, c) → (r, c + 1)`;
- vertical arcs point down `(r, c) → (r + 1, c)`. -/
@[expose]
def GridAdj (h w : ℕ) : GridVertex h w → GridVertex h w → Prop
  | .source, .cell _ c => c.val = 0
  | .cell _ c, .sink => c.val + 1 = w
  | .cell r₁ c₁, .cell r₂ c₂ =>
      (r₁ = r₂ ∧ c₂.val = c₁.val + 1) ∨ (c₁ = c₂ ∧ r₂.val = r₁.val + 1)
  | _, _ => False

/-- Decidability of `GridAdj`. -/
instance instDecidableGridAdj (h w : ℕ) : DecidableRel (GridAdj h w)
  | .source, .cell _ c => show Decidable (c.val = 0) from inferInstance
  | .cell _ c, .sink => show Decidable (c.val + 1 = w) from inferInstance
  | .cell r₁ c₁, .cell r₂ c₂ =>
      show Decidable ((r₁ = r₂ ∧ c₂.val = c₁.val + 1) ∨ (c₁ = c₂ ∧ r₂.val = r₁.val + 1)) from
        inferInstance
  | .source, .source | .source, .sink | .sink, .source | .sink, .sink
  | .sink, .cell _ _ | .cell _ _, .source => show Decidable False from inferInstance

/-- Arrow family of the `h × w` directed grid network. -/
abbrev GridArc (h w : ℕ) (u v : GridVertex h w) : Type :=
  PLift (GridAdj h w u v)

/-- `DecidableEq` instance on `GridArc h w u v`. -/
instance instDecidableEqGridArc (h w : ℕ) (u v : GridVertex h w) :
    DecidableEq (GridArc h w u v) := fun a b ↦
  isTrue (by cases a; cases b; rfl)

/-- `Fintype` instance on `GridArc h w u v`. -/
instance instFintypeGridArc (h w : ℕ) (u v : GridVertex h w) :
    Fintype (GridArc h w u v) :=
  if hAdj : GridAdj h w u v then
    ⟨{PLift.up hAdj}, fun a ↦ by
      cases a
      exact Finset.mem_singleton_self _⟩
  else
    ⟨∅, fun a ↦ absurd a.down hAdj⟩

/-- Two arcs of `GridArc h w` with equal source and target vertices are equal. -/
private theorem arc_gridArc_ext {h w : ℕ} {a b : Arc (GridArc h w)}
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by
  rcases a with ⟨u₁, v₁, ⟨_⟩⟩
  rcases b with ⟨u₂, v₂, ⟨_⟩⟩
  dsimp only at h1 h2
  subst h1 h2
  rfl

/-- Explicit disjoint decomposition of the arcs of an `h × w` grid (`1 ≤ h`, `1 ≤ w`) into:
source arcs (`Fin h`), sink arcs (`Fin h`), horizontal arcs (`Fin h × Fin (w - 1)`), and
vertical arcs (`Fin (h - 1) × Fin w`). -/
def gridArcEquiv {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) :
    Arc (GridArc h w) ≃
      Fin h ⊕ Fin h ⊕ (Fin h × Fin (w - 1)) ⊕ (Fin (h - 1) × Fin w) where
  toFun a :=
    match a with
    | ⟨.source, .cell r _, _⟩ => Sum.inl r
    | ⟨.cell r _, .sink, _⟩ => Sum.inr (Sum.inl r)
    | ⟨.cell r₁ c₁, .cell r₂ c₂, ⟨hadj⟩⟩ =>
      if hhor : r₁ = r₂ ∧ c₂.val = c₁.val + 1 then
        Sum.inr (Sum.inr (Sum.inl (r₁, ⟨c₁.val, by omega⟩)))
      else
        Sum.inr (Sum.inr (Sum.inr (⟨r₁.val, by
          rcases hadj with h1 | h2
          · exact absurd h1 hhor
          · omega⟩, c₁)))
    | ⟨.source, .source, ⟨h⟩⟩ => False.elim h
    | ⟨.source, .sink, ⟨h⟩⟩ => False.elim h
    | ⟨.sink, .source, ⟨h⟩⟩ => False.elim h
    | ⟨.sink, .sink, ⟨h⟩⟩ => False.elim h
    | ⟨.sink, .cell _ _, ⟨h⟩⟩ => False.elim h
    | ⟨.cell _ _, .source, ⟨h⟩⟩ => False.elim h
  invFun
    | Sum.inl r => ⟨.source, .cell r ⟨0, by omega⟩, ⟨rfl⟩⟩
    | Sum.inr (Sum.inl r) => ⟨.cell r ⟨w - 1, by omega⟩, .sink, ⟨by simp [GridAdj]; omega⟩⟩
    | Sum.inr (Sum.inr (Sum.inl (r, c))) =>
      ⟨.cell r ⟨c.val, by omega⟩, .cell r ⟨c.val + 1, by omega⟩,
        ⟨Or.inl ⟨rfl, rfl⟩⟩⟩
    | Sum.inr (Sum.inr (Sum.inr (r, c))) =>
      ⟨.cell ⟨r.val, by omega⟩ c, .cell ⟨r.val + 1, by omega⟩ c,
        ⟨Or.inr ⟨rfl, rfl⟩⟩⟩
  left_inv a := by
    rcases a with ⟨u, v, ⟨hadj⟩⟩
    cases u with
    | source =>
      cases v with
      | source => exact False.elim hadj
      | sink => exact False.elim hadj
      | cell r c =>
        have hc0 : c.val = 0 := hadj
        exact arc_gridArc_ext rfl (by simp [Fin.ext_iff, hc0])
    | sink =>
      cases v with
      | source => exact False.elim hadj
      | sink => exact False.elim hadj
      | cell _ _ => exact False.elim hadj
    | cell r₁ c₁ =>
      cases v with
      | source => exact False.elim hadj
      | sink =>
        have hcw : c₁.val + 1 = w := hadj
        exact arc_gridArc_ext (by simp [Fin.ext_iff]; omega) rfl
      | cell r₂ c₂ =>
        rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
        · subst hr
          have hcond : r₁ = r₁ ∧ c₂.val = c₁.val + 1 := ⟨rfl, hc⟩
          dsimp only
          simp only [hcond]
          exact arc_gridArc_ext (by simp) (by simp [Fin.ext_iff, hc])
        · subst hc
          have hnot : ¬ (r₁ = r₂ ∧ c₁.val = c₁.val + 1) := by
            intro h
            omega
          dsimp only
          simp only [hnot, ↓reduceDIte]
          exact arc_gridArc_ext (by simp) (by simp [Fin.ext_iff, hr])
  right_inv x := by
    rcases x with r | (r | (⟨r, c⟩ | ⟨r, c⟩))
    · rfl
    · rfl
    · simp only [and_self, ↓reduceDIte, Fin.eta]
    · have hnot : ¬ ((⟨r.val, by omega⟩ : Fin h) = ⟨r.val + 1, by omega⟩ ∧ c.val = c.val + 1) :=
        by intro h; omega
      simp only [hnot, ↓reduceDIte, Fin.eta]

/-- Exact arc count of an `h × w` directed grid network (`1 ≤ h`, `1 ≤ w`):
`|A| = h + h + h * (w - 1) + (h - 1) * w`, equivalently `|A| + w = 2 * h * w + h`. -/
theorem card_gridArc {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) :
    Fintype.card (Arc (GridArc h w)) = h + h + h * (w - 1) + (h - 1) * w ∧
    Fintype.card (Arc (GridArc h w)) + w = 2 * h * w + h := by
  have hcard : Fintype.card (Arc (GridArc h w)) = h + h + h * (w - 1) + (h - 1) * w := by
    rw [Fintype.card_congr (gridArcEquiv hh hw)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  refine ⟨hcard, ?_⟩
  rw [hcard]
  have h1 : h * (w - 1) + h = h * w := by
    have : (w - 1) + 1 = w := Nat.sub_add_cancel hw
    calc
      h * (w - 1) + h = h * ((w - 1) + 1) := by ring
      _ = h * w := by rw [this]
  have h2 : (h - 1) * w + w = h * w := by
    have : (h - 1) + 1 = h := Nat.sub_add_cancel hh
    calc
      (h - 1) * w + w = ((h - 1) + 1) * w := by ring
      _ = h * w := by rw [this]
  linarith

/-- **Square Grid Arc-Count Identity (`main.tex:298`)**: for every `m × m` directed grid network
(`1 ≤ m`), `|A| = 2 * m^2 = 2 * (|N| - 2)`. -/
theorem card_gridArc_square {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (Arc (GridArc m m)) = 2 * (Fintype.card (GridVertex m m) - 2) := by
  have hA := (card_gridArc hm hm).2
  have hN := card_gridVertex m m
  have hmul : 2 * m * m = 2 * (m * m) := by ring
  omega

/-- **Exact Square Characterization**: for an `h × w` grid network (`1 ≤ h`, `1 ≤ w`), the paper's
identity `|A| = 2 * (|N| - 2)` holds if and only if the grid is square (`h = w`). -/
theorem card_gridArc_eq_two_mul_iff {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) :
    Fintype.card (Arc (GridArc h w)) = 2 * (Fintype.card (GridVertex h w) - 2) ↔ h = w := by
  have hA := (card_gridArc hh hw).2
  have hN := card_gridVertex h w
  have hmul : 2 * h * w = 2 * (h * w) := by ring
  omega

/-- Strict topological rank on `GridVertex h w`: `source ↦ 0`, `cell r c ↦ r + c + 1`,
`sink ↦ h + w`. -/
def gridRank {h w : ℕ} : GridVertex h w → ℕ
  | .source => 0
  | .cell r c => r.val + c.val + 1
  | .sink => h + w

/-- Every directed arc in `GridArc h w` strictly increases `gridRank`. -/
theorem gridRank_lt_of_arc {h w : ℕ} {u v : GridVertex h w} (e : GridArc h w u v) :
    gridRank u < gridRank v := by
  rcases e with ⟨hadj⟩
  cases u with
  | source =>
    cases v with
    | source => exact False.elim hadj
    | sink => exact False.elim hadj
    | cell r c =>
      simp only [gridRank]
      omega
  | sink =>
    cases v with
    | source => exact False.elim hadj
    | sink => exact False.elim hadj
    | cell _ _ => exact False.elim hadj
  | cell r₁ c₁ =>
    cases v with
    | source => exact False.elim hadj
    | sink =>
      simp only [gridRank]
      have hr : r₁.val < h := r₁.isLt
      have hc : c₁.val < w := c₁.isLt
      omega
    | cell r₂ c₂ =>
      simp only [gridRank]
      rcases hadj with ⟨rfl, hc⟩ | ⟨rfl, hr⟩ <;> omega

/-- Every walk increases `gridRank` by at least its length. -/
theorem gridRank_add_length_le {h w : ℕ} {u v : GridVertex h w}
    (p : ArrowWalk (GridArc h w) u v) :
    gridRank u + p.length ≤ gridRank v := by
  induction p with
  | nil => simp
  | cons p e ih =>
    have hlt := gridRank_lt_of_arc e
    have hlen : ArrowWalk.length (Q := GridArc h w) (ArrowWalk.cons (Q := GridArc h w) p e) =
        ArrowWalk.length (Q := GridArc h w) p + 1 := arrowWalk_length_cons p e
    change gridRank u + ArrowWalk.length (Q := GridArc h w) p ≤ gridRank _ at ih
    change gridRank u +
      ArrowWalk.length (Q := GridArc h w) (ArrowWalk.cons (Q := GridArc h w) p e) ≤
      gridRank _
    omega

/-- **Grid Acyclicity**: the `h × w` directed grid network is a DAG (every closed walk has length
`0`). -/
theorem grid_acyclic {h w : ℕ} (v : GridVertex h w) (c : ArrowWalk (GridArc h w) v v) :
    c.length = 0 := by
  have hle := gridRank_add_length_le c
  omega

/-- Helper constructing the horizontal walk `(r, 0) → (r, 1) → ... → (r, c)` in row `r`. -/
def gridHorizWalk {h w : ℕ} (r : Fin h) :
    ∀ (k : ℕ) (hk : k < w),
      ArrowWalk (GridArc h w) (.cell r ⟨0, by omega⟩) (.cell r ⟨k, hk⟩)
  | 0, _ => ArrowWalk.nil (GridVertex.cell r ⟨0, by omega⟩)
  | k + 1, hk =>
    (gridHorizWalk r k (by omega)).cons ⟨Or.inl ⟨rfl, rfl⟩⟩

/-- Canonical top-row `source`–`sink` directed walk in any `h × w` grid (`1 ≤ h`, `1 ≤ w`). -/
def gridTopRowWalk {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) :
    ArrowWalk (GridArc h w) .source .sink :=
  (((ArrowWalk.nil GridVertex.source).cons ⟨rfl⟩).comp
    (gridHorizWalk ⟨0, by omega⟩ (w - 1) (by omega))).cons
      ⟨by simp [GridAdj]; omega⟩

/-- Every `h × w` grid (`1 ≤ h`, `1 ≤ w`) has `sink` reachable from `source`. -/
theorem grid_reachable {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) :
    Nonempty (ArrowWalk (GridArc h w) .source .sink) :=
  ⟨gridTopRowWalk hh hw⟩

/-- Upper bound on the length of `gridHorizWalk` when every interior arc has weight `≤ U`. -/
private theorem walkLength_gridHorizWalk_le {h w : ℕ} {K : Type*}
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (wt : Assignment (GridArc h w) K) (U : K)
    (hU : ∀ (r₁ r₂ : Fin h) (c₁ c₂ : Fin w) (e : GridArc h w (.cell r₁ c₁) (.cell r₂ c₂)),
      wt e ≤ U) (r : Fin h) :
    ∀ (k : ℕ) (hk : k < w), walkLength wt (gridHorizWalk r k hk) ≤ k • U
  | 0, _ => by simp [gridHorizWalk]
  | k + 1, hk => by
    simp only [gridHorizWalk, walkLength_cons, succ_nsmul]
    exact add_le_add (walkLength_gridHorizWalk_le wt U hU r k (by omega)) (hU _ _ _ _ _)

/-- **Shortest-Path Bounds for Generated Grid Instances (`main.tex:285`)**: in an `h × w` grid
SPNI instance (`1 ≤ h`, `1 ≤ w`) where source/sink terminal arcs have length `0` and all interior
arcs have base lengths in `[L, U]` (`0 ≤ L`), the uninterdicted shortest `s`–`t` path length
satisfies `(w - 1) • L ≤ calcLength P ∅ ≤ (w - 1) • U` (for `[1, 10]` in `main.tex:285`,
`w - 1 ≤ calcLength P ∅ ≤ 10 * (w - 1)`). -/
theorem grid_shortestPath_bounds {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w)
    (P : SPNIInstance (GridArc h w) ℤ)
    (hsrc : P.source = .source) (hsink : P.sink = .sink)
    (hzero_src : ∀ (r : Fin h) (c : Fin w) (e : GridArc h w .source (.cell r c)),
      P.arcLength e = 0)
    (hzero_sink : ∀ (r : Fin h) (c : Fin w) (e : GridArc h w (.cell r c) .sink),
      P.arcLength e = 0)
    {L U : ℤ} (hL0 : 0 ≤ L)
    (hbounds : ∀ (r₁ r₂ : Fin h) (c₁ c₂ : Fin w) (e : GridArc h w (.cell r₁ c₁) (.cell r₂ c₂)),
      L ≤ P.arcLength e ∧ P.arcLength e ≤ U) :
    (((w - 1 : ℕ) * L : ℤ) : WithTop ℤ) ≤ calcLength P ∅ ∧
    calcLength P ∅ ≤ (((w - 1 : ℕ) * U : ℤ) : WithTop ℤ) := by
  constructor
  · -- Lower bound via dual potential `π(source) = 0`, `π(cell r c) = c * L`, `π(sink) = (w-1) * L`.
    let π : GridVertex h w → ℤ
      | .source => 0
      | .cell _ c => (c.val : ℤ) * L
      | .sink => ((w - 1 : ℕ) : ℤ) * L
    have hπ : IsDualFeasible P ∅ π := by
      rw [isDualFeasible_iff]
      refine ⟨by rw [hsrc], fun u v e ↦ ?_⟩
      rw [effectiveWeight_empty]
      rcases e with ⟨hadj⟩
      cases u with
      | source =>
        cases v with
        | source => exact False.elim hadj
        | sink => exact False.elim hadj
        | cell r c =>
          rw [hzero_src r c ⟨hadj⟩]
          have hc0 : c.val = 0 := hadj
          simp [π, hc0]
      | sink =>
        cases v with
        | source => exact False.elim hadj
        | sink => exact False.elim hadj
        | cell _ _ => exact False.elim hadj
      | cell r₁ c₁ =>
        cases v with
        | source => exact False.elim hadj
        | sink =>
          rw [hzero_sink r₁ c₁ ⟨hadj⟩]
          have hcw : c₁.val = w - 1 := by simp [GridAdj] at hadj; omega
          simp [π, hcw]
        | cell r₂ c₂ =>
          have hlow := (hbounds r₁ r₂ c₁ c₂ ⟨hadj⟩).1
          rcases hadj with ⟨_, hc⟩ | ⟨rfl, _⟩
          · simp only [π]
            have hcast : (c₂.val : ℤ) = (c₁.val : ℤ) + 1 := by exact_mod_cast hc
            rw [hcast]
            linarith
          · simp only [π, sub_self]
            exact hL0.trans hlow
    have hle := dual_sink_le_calcLength hπ
    simpa [hsink, π] using hle
  · -- Upper bound via `gridTopRowWalk`.
    rcases P with ⟨c, d, hc, hd, s, t, r0⟩
    dsimp only at hsrc hsink hzero_src hzero_sink hbounds ⊢
    subst hsrc hsink
    have hwalk_le : walkLength (effectiveWeight ⟨c, d, hc, hd, .source, .sink, r0⟩ ∅)
        (gridTopRowWalk hh hw) ≤ ((w - 1 : ℕ) : ℤ) * U := by
      rw [effectiveWeight_empty]
      change walkLength c (gridTopRowWalk hh hw) ≤ ((w - 1 : ℕ) : ℤ) * U
      unfold gridTopRowWalk
      simp only [walkLength_cons, walkLength_comp, walkLength_nil, zero_add]
      rw [hzero_src, hzero_sink, zero_add, add_zero]
      have hhz := walkLength_gridHorizWalk_le c U
        (fun r₁ r₂ c₁ c₂ e ↦ (hbounds r₁ r₂ c₁ c₂ e).2) ⟨0, by omega⟩ (w - 1) (by omega)
      simpa [nsmul_eq_mul] using hhz
    exact (calcLength_le_walkLength ⟨c, d, hc, hd, .source, .sink, r0⟩ ∅
      (gridTopRowWalk hh hw)).trans (WithTop.coe_le_coe.2 hwalk_le)

end GridNetwork

/-! ### Solution Quality Metric (`eq:qual`, `main.tex:300-304`) -/

section QualityMetric

/-- Solution quality metric comparing the refinement path length `r` to the full-problem solver
path length `f` (`eq:qual`, `main.tex:301-303`): `(r - f) / max(r, f)`. -/
noncomputable def qualityMetric (r f : ℝ) : ℝ :=
  (r - f) / max r f

/-- **Positive Quality Criterion (`main.tex:304`)**: when `0 < max r f`, quality is positive if
and only if the refinement solver strictly outperforms the full-problem solver (`f < r`). -/
theorem qualityMetric_pos_iff {r f : ℝ} (hpos : 0 < max r f) :
    0 < qualityMetric r f ↔ f < r := by
  unfold qualityMetric
  rw [div_pos_iff_of_pos_right hpos, sub_pos]

/-- Zero quality holds iff both solvers achieve equal shortest-path lengths (`0 < max r f`). -/
theorem qualityMetric_eq_zero_iff {r f : ℝ} (hpos : 0 < max r f) :
    qualityMetric r f = 0 ↔ r = f := by
  unfold qualityMetric
  rw [div_eq_zero_iff]
  simp [hpos.ne', sub_eq_zero]

/-- Negative quality holds iff the full-problem solver strictly beats refinement (`0 < max r f`).
-/
theorem qualityMetric_neg_iff {r f : ℝ} (hpos : 0 < max r f) :
    qualityMetric r f < 0 ↔ r < f := by
  unfold qualityMetric
  rw [div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inr ⟨by linarith, hpos⟩

/-- For nonnegative `r, f` with `0 < max r f`, `qualityMetric r f ∈ [-1, 1]`. -/
theorem qualityMetric_mem_Icc {r f : ℝ} (hr : 0 ≤ r) (hf : 0 ≤ f) (hpos : 0 < max r f) :
    -1 ≤ qualityMetric r f ∧ qualityMetric r f ≤ 1 := by
  unfold qualityMetric
  have hrm : r ≤ max r f := le_max_left r f
  have hfm : f ≤ max r f := le_max_right r f
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

/-- Antisymmetry: swapping `r` and `f` negates the quality metric. -/
theorem qualityMetric_antisymm (r f : ℝ) :
    qualityMetric r f = -qualityMetric f r := by
  unfold qualityMetric
  rw [max_comm, ← neg_div, neg_sub]

/-- Positive scale invariance: multiplying both lengths by `c > 0` preserves the quality metric. -/
theorem qualityMetric_scale_inv {c : ℝ} (hc : 0 < c) (r f : ℝ) :
    qualityMetric (c * r) (c * f) = qualityMetric r f := by
  unfold qualityMetric
  rw [← mul_max_of_nonneg r f hc.le, ← mul_sub, mul_div_mul_left _ _ hc.ne']

end QualityMetric

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

section NonVacuityWitnesses

/-- Concrete `3 × 3` grid SPNI instance (Figure 1, `main.tex:285-291`), with `|N| = 11`,
`|A| = 18 = 2(|N| - 2)`, terminal arc lengths `0`, interior base lengths in `[1, 10]`, and
budget `r_0 = 1`. -/
def grid3x3Instance : SPNIInstance (GridArc 3 3) ℤ where
  arcLength := fun u v _ ↦
    match u, v with
    | .cell _ _, .cell _ _ => 2
    | _, _ => 0
  interdictLength := fun u v _ ↦
    match u, v with
    | .cell _ _, .cell _ _ => 3
    | _, _ => 0
  arcLength_nonneg := fun u v _ ↦ by
    cases u <;> cases v <;> norm_num
  interdictLength_nonneg := fun u v _ ↦ by
    cases u <;> cases v <;> norm_num
  source := .source
  sink := .sink
  budget := 1

/-- **Non-Vacuity Witness on the `3 × 3` Grid (Figure 1)**:
verifies `|N| = 11`, `|A| = 18 = 2(|N| - 2)`, shortest-path bounds `2 ≤ calcLength ≤ 20`,
and a nontrivial proper connected partition `N_p = {(0,0), (0,1), (1,0)}` (`IsConnectedPartition`).
-/
theorem grid3x3_nonvacuity :
    Fintype.card (GridVertex 3 3) = 11 ∧
    Fintype.card (Arc (GridArc 3 3)) = 18 ∧
    ((2 : ℤ) : WithTop ℤ) ≤ calcLength grid3x3Instance ∅ ∧
    calcLength grid3x3Instance ∅ ≤ ((20 : ℤ) : WithTop ℤ) ∧
    IsConnectedPartition (GridArc 3 3)
      ({.cell 0 0, .cell 0 1, .cell 1 0} : Finset (GridVertex 3 3)) := by
  have hN : Fintype.card (GridVertex 3 3) = 11 := by
    rw [card_gridVertex]
  have hA : Fintype.card (Arc (GridArc 3 3)) = 18 := by
    have hsq := card_gridArc_square (m := 3) (by omega)
    rw [hN] at hsq
    exact hsq
  have hbounds := grid_shortestPath_bounds (h := 3) (w := 3) (by omega) (by omega)
    grid3x3Instance rfl rfl (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (L := 1) (U := 10)
    (by norm_num) (fun _ _ _ _ _ ↦ by simp [grid3x3Instance])
  refine ⟨hN, hA, ?_, ?_, ?_⟩
  · simpa using hbounds.1
  · simpa using hbounds.2
  · -- Prove weak connectivity of the induced subgraph on `{(0,0), (0,1), (1,0)}`.
    let S : Finset (GridVertex 3 3) := {.cell 0 0, .cell 0 1, .cell 1 0}
    have h00 : GridVertex.cell (h := 3) (w := 3) 0 0 ∈ (S : Set (GridVertex 3 3)) := by
      simp [S]
    have hadj01 : ((underlyingSimpleGraph (GridArc 3 3)).induce (S : Set _)).Adj
        ⟨.cell 0 0, h00⟩ ⟨.cell 0 1, by simp [S]⟩ := by
      change (underlyingSimpleGraph (GridArc 3 3)).Adj (.cell 0 0) (.cell 0 1)
      rw [underlyingSimpleGraph_adj]
      refine ⟨by decide, Or.inl ⟨⟨Or.inl ⟨rfl, by decide⟩⟩⟩⟩
    have hadj10 : ((underlyingSimpleGraph (GridArc 3 3)).induce (S : Set _)).Adj
        ⟨.cell 0 0, h00⟩ ⟨.cell 1 0, by simp [S]⟩ := by
      change (underlyingSimpleGraph (GridArc 3 3)).Adj (.cell 0 0) (.cell 1 0)
      rw [underlyingSimpleGraph_adj]
      refine ⟨by decide, Or.inl ⟨⟨Or.inr ⟨rfl, by decide⟩⟩⟩⟩
    have hreach0 : ∀ x : (S : Set (GridVertex 3 3)),
        ((underlyingSimpleGraph (GridArc 3 3)).induce (S : Set _)).Reachable ⟨.cell 0 0, h00⟩ x :=
      by
      rintro ⟨v, hv⟩
      have hv' : v = .cell 0 0 ∨ v = .cell 0 1 ∨ v = .cell 1 0 := by
        simpa [S] using hv
      rcases hv' with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact hadj01.reachable
      · exact hadj10.reachable
    rw [isConnectedPartition_iff]
    exact ⟨fun x y ↦ (hreach0 x).symm.trans (hreach0 y)⟩

/-- 4-node diamond network (`0 → 1 → 3` and `0 → 2 → 3`) for joint non-vacuity testing of all
SPNI formulations, QUBO exactness, Bellman–Ford, and refinement theorems. -/
inductive DiamondArc : Fin 4 → Fin 4 → Type
  | e01 : DiamondArc 0 1
  | e13 : DiamondArc 1 3
  | e02 : DiamondArc 0 2
  | e23 : DiamondArc 2 3
deriving DecidableEq

/-- `Fintype` instance on `DiamondArc`. -/
instance instFintypeDiamondArc : ∀ u v : Fin 4, Fintype (DiamondArc u v)
  | 0, 1 => ⟨{.e01}, fun | .e01 => Finset.mem_singleton_self _⟩
  | 1, 3 => ⟨{.e13}, fun | .e13 => Finset.mem_singleton_self _⟩
  | 0, 2 => ⟨{.e02}, fun | .e02 => Finset.mem_singleton_self _⟩
  | 2, 3 => ⟨{.e23}, fun | .e23 => Finset.mem_singleton_self _⟩
  | 0, 0 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    ⟨∅, fun e ↦ nomatch e⟩

/-- Concrete 4-node diamond SPNI instance (`s = 0`, `t = 3`, `budget = 1`):
upper path `0 → 1 → 3` has `c = (1, 1), d = (4, 4)`; lower path `0 → 2 → 3` has `c = (3, 1),
d = (2, 2)`. Uninterdicted shortest path has length `2`; optimal 1-arc interdiction `{e01}`
raises the shortest path to `4`. -/
def diamondInstance : SPNIInstance DiamondArc ℤ where
  arcLength := fun _ _ e ↦
    match e with
    | .e01 => 1
    | .e13 => 1
    | .e02 => 3
    | .e23 => 1
  interdictLength := fun _ _ e ↦
    match e with
    | .e01 => 4
    | .e13 => 4
    | .e02 => 2
    | .e23 => 2
  arcLength_nonneg := fun _ _ e ↦ by cases e <;> norm_num
  interdictLength_nonneg := fun _ _ e ↦ by cases e <;> norm_num
  source := 0
  sink := 3
  budget := 1

/-- Explicit adjacency list for `diamondInstance` under any interdiction set `A'`. -/
def diamondAdj (A' : InterdictionSet DiamondArc) : Fin 4 → List (Fin 4 × ℤ)
  | 0 => [(1, effectiveWeight diamondInstance A' DiamondArc.e01),
          (2, effectiveWeight diamondInstance A' DiamondArc.e02)]
  | 1 => [(3, effectiveWeight diamondInstance A' DiamondArc.e13)]
  | 2 => [(3, effectiveWeight diamondInstance A' DiamondArc.e23)]
  | 3 => []

/-- `diamondAdj A'` represents `(DiamondArc, effectiveWeight diamondInstance A')`. -/
theorem diamondAdj_represents (A' : InterdictionSet DiamondArc) :
    RepresentsWeightedGraph (effectiveWeight diamondInstance A') (diamondAdj A') := by
  rw [representsWeightedGraph_iff]
  intro u v k
  constructor
  · intro h
    fin_cases u
    · simp only [diamondAdj, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨DiamondArc.e01, rfl⟩
      · exact ⟨DiamondArc.e02, rfl⟩
    · simp only [diamondAdj, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨DiamondArc.e13, rfl⟩
    · simp only [diamondAdj, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨DiamondArc.e23, rfl⟩
    · simp [diamondAdj] at h
  · rintro ⟨e, rfl⟩
    cases e <;> simp [diamondAdj]

/-- **Joint Intended-Domain Non-Vacuity Witness**: on the 4-node diamond SPNI instance
(`budget = 1`, `penalty = 100`), all hypotheses of our main theorems are simultaneously
satisfied, with `calcLength ∅ = 2 < 4 = calcLength {e01} = spniOptimum`, a proper connected
partition `{0, 1}`, exact integer QUBO maximization (`maxPotentialBound < 100`), and verified
`CslibFrontier` Bellman–Ford agreement. -/
theorem diamond_joint_nonvacuity :
    diamondInstance.source ≠ diamondInstance.sink ∧
    calcLength diamondInstance ∅ = (2 : WithTop ℤ) ∧
    calcLength diamondInstance {⟨0, 1, DiamondArc.e01⟩} = (4 : WithTop ℤ) ∧
    spniOptimum diamondInstance = (4 : WithTop ℤ) ∧
    maxPotentialBound diamondInstance < 100 ∧
    IsConnectedPartition DiamondArc ({0, 1} : Finset (Fin 4)) ∧
    (∃ d : Fin 4 → WithTop ℤ,
      Cslib.Algorithms.Lean.BellmanFord.bellmanFord
        (diamondAdj {⟨0, 1, DiamondArc.e01⟩}) [0, 1, 2, 3] diamondInstance.source = some d ∧
      d diamondInstance.sink = (4 : WithTop ℤ)) := by
  let a01 : Arc DiamondArc := ⟨0, 1, DiamondArc.e01⟩
  let a13 : Arc DiamondArc := ⟨1, 3, DiamondArc.e13⟩
  let a02 : Arc DiamondArc := ⟨0, 2, DiamondArc.e02⟩
  let a23 : Arc DiamondArc := ⟨2, 3, DiamondArc.e23⟩
  let wTop : ArrowWalk DiamondArc 0 3 :=
    ((ArrowWalk.nil (0 : Fin 4)).cons DiamondArc.e01).cons DiamondArc.e13
  let wBot : ArrowWalk DiamondArc 0 3 :=
    ((ArrowWalk.nil (0 : Fin 4)).cons DiamondArc.e02).cons DiamondArc.e23
  have hcalc0 : calcLength diamondInstance ∅ = (2 : WithTop ℤ) := by
    apply le_antisymm
    · have hle : calcLength diamondInstance ∅ ≤
          ((walkLength (effectiveWeight diamondInstance ∅) wTop : ℤ) : WithTop ℤ) :=
        calcLength_le_walkLength diamondInstance ∅ wTop
      have hwl : walkLength (effectiveWeight diamondInstance ∅) wTop = 2 := by
        rw [effectiveWeight_empty]
        simp [wTop, diamondInstance]
      rw [hwl] at hle
      exact hle
    · let π : Fin 4 → ℤ := fun i ↦
        match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
      have hπ : IsDualFeasible diamondInstance ∅ π := by
        rw [isDualFeasible_iff]
        refine ⟨rfl, fun i j e ↦ ?_⟩
        rw [effectiveWeight_empty]
        cases e <;> simp [π, diamondInstance]
      exact dual_sink_le_calcLength hπ
  have hcalc01 : calcLength diamondInstance {a01} = (4 : WithTop ℤ) := by
    apply le_antisymm
    · have hle : calcLength diamondInstance {a01} ≤
          ((walkLength (effectiveWeight diamondInstance {a01}) wBot : ℤ) : WithTop ℤ) :=
        calcLength_le_walkLength diamondInstance {a01} wBot
      have h02 : a02 ∉ ({a01} : InterdictionSet DiamondArc) := by decide
      have h23 : a23 ∉ ({a01} : InterdictionSet DiamondArc) := by decide
      have hwl : walkLength (effectiveWeight diamondInstance {a01}) wBot = 4 := by
        simp only [wBot, walkLength_cons, walkLength_nil, zero_add]
        rw [effectiveWeight_apply_of_notMem h02, effectiveWeight_apply_of_notMem h23]
        simp [diamondInstance]
      rw [hwl] at hle
      exact hle
    · let π : Fin 4 → ℤ := fun i ↦
        match i with | 0 => 0 | 1 => 5 | 2 => 3 | 3 => 4
      have hπ : IsDualFeasible diamondInstance {a01} π := by
        rw [isDualFeasible_iff]
        refine ⟨rfl, fun i j e ↦ ?_⟩
        cases e
        · rw [effectiveWeight_apply_of_mem (Finset.mem_singleton_self a01)]
          simp [π, diamondInstance]
        · rw [effectiveWeight_apply_of_notMem (show a13 ∉ ({a01} : InterdictionSet DiamondArc) by
            decide)]
          simp [π, diamondInstance]
        · rw [effectiveWeight_apply_of_notMem (show a02 ∉ ({a01} : InterdictionSet DiamondArc) by
            decide)]
          simp [π, diamondInstance]
        · rw [effectiveWeight_apply_of_notMem (show a23 ∉ ({a01} : InterdictionSet DiamondArc) by
            decide)]
          simp [π, diamondInstance]
      exact dual_sink_le_calcLength hπ
  have hopt : spniOptimum diamondInstance = (4 : WithTop ℤ) := by
    apply le_antisymm
    · rw [spniOptimum_le_iff]
      intro A' hA'
      have hcard : A'.card ≤ 1 := isFeasibleInterdiction_iff.1 hA'
      by_cases h02 : a02 ∈ A'
      · have h01 : a01 ∉ A' := by
          intro h01
          have hpair : ({a01, a02} : InterdictionSet DiamondArc) ⊆ A' := by
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx2
            · exact h01
            · rw [Finset.mem_singleton.1 hx2]; exact h02
          have h2 : 2 ≤ A'.card := by
            have hne : a01 ≠ a02 := by decide
            have hcp : ({a01, a02} : InterdictionSet DiamondArc).card = 2 :=
              Finset.card_pair hne
            exact hcp ▸ Finset.card_le_card hpair
          omega
        have h13 : a13 ∉ A' := by
          intro h13
          have hpair : ({a13, a02} : InterdictionSet DiamondArc) ⊆ A' := by
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx2
            · exact h13
            · rw [Finset.mem_singleton.1 hx2]; exact h02
          have h2 : 2 ≤ A'.card := by
            have hne : a13 ≠ a02 := by decide
            have hcp : ({a13, a02} : InterdictionSet DiamondArc).card = 2 :=
              Finset.card_pair hne
            exact hcp ▸ Finset.card_le_card hpair
          omega
        have hle : calcLength diamondInstance A' ≤
            ((walkLength (effectiveWeight diamondInstance A') wTop : ℤ) : WithTop ℤ) :=
          calcLength_le_walkLength diamondInstance A' wTop
        have hwl : walkLength (effectiveWeight diamondInstance A') wTop = 2 := by
          simp only [wTop, walkLength_cons, walkLength_nil, zero_add]
          rw [effectiveWeight_apply_of_notMem h01, effectiveWeight_apply_of_notMem h13]
          simp [diamondInstance]
        rw [hwl] at hle
        exact hle.trans (WithTop.coe_le_coe.2 (by norm_num))
      · by_cases h23 : a23 ∈ A'
        · have h01 : a01 ∉ A' := by
            intro h01
            have hpair : ({a01, a23} : InterdictionSet DiamondArc) ⊆ A' := by
              intro x hx
              rcases Finset.mem_insert.1 hx with rfl | hx2
              · exact h01
              · rw [Finset.mem_singleton.1 hx2]; exact h23
            have h2 : 2 ≤ A'.card := by
              have hne : a01 ≠ a23 := by decide
              have hcp : ({a01, a23} : InterdictionSet DiamondArc).card = 2 :=
                Finset.card_pair hne
              exact hcp ▸ Finset.card_le_card hpair
            omega
          have h13 : a13 ∉ A' := by
            intro h13
            have hpair : ({a13, a23} : InterdictionSet DiamondArc) ⊆ A' := by
              intro x hx
              rcases Finset.mem_insert.1 hx with rfl | hx2
              · exact h13
              · rw [Finset.mem_singleton.1 hx2]; exact h23
            have h2 : 2 ≤ A'.card := by
              have hne : a13 ≠ a23 := by decide
              have hcp : ({a13, a23} : InterdictionSet DiamondArc).card = 2 :=
                Finset.card_pair hne
              exact hcp ▸ Finset.card_le_card hpair
            omega
          have hle : calcLength diamondInstance A' ≤
              ((walkLength (effectiveWeight diamondInstance A') wTop : ℤ) : WithTop ℤ) :=
            calcLength_le_walkLength diamondInstance A' wTop
          have hwl : walkLength (effectiveWeight diamondInstance A') wTop = 2 := by
            simp only [wTop, walkLength_cons, walkLength_nil, zero_add]
            rw [effectiveWeight_apply_of_notMem h01, effectiveWeight_apply_of_notMem h13]
            simp [diamondInstance]
          rw [hwl] at hle
          exact hle.trans (WithTop.coe_le_coe.2 (by norm_num))
        · have hle : calcLength diamondInstance A' ≤
              ((walkLength (effectiveWeight diamondInstance A') wBot : ℤ) : WithTop ℤ) :=
            calcLength_le_walkLength diamondInstance A' wBot
          have hwl : walkLength (effectiveWeight diamondInstance A') wBot = 4 := by
            simp only [wBot, walkLength_cons, walkLength_nil, zero_add]
            rw [effectiveWeight_apply_of_notMem h02, effectiveWeight_apply_of_notMem h23]
            simp [diamondInstance]
          rw [hwl] at hle
          exact hle
    · rw [← hcalc01]
      exact calcLength_le_spniOptimum (by rw [isFeasibleInterdiction_iff]; simp [diamondInstance])
  have hmaxPot : maxPotentialBound diamondInstance < 100 := by
    have hmaxArc : maxArcBound diamondInstance ≤ 5 := by
      rw [maxArcBound_le_iff]
      refine ⟨by norm_num, fun u v e ↦ ?_⟩
      cases e <;> simp [diamondInstance]
    have hsum := maxArcBound_add_pred_eq_maxPotentialBound diamondInstance
    rw [Fintype.card_fin] at hsum
    have h4 : maxPotentialBound diamondInstance = 4 * maxArcBound diamondInstance := by
      have : (4 - 1 : ℕ) • maxArcBound diamondInstance = 3 * maxArcBound diamondInstance := by
        simp
      linarith
    linarith
  have hconn : IsConnectedPartition DiamondArc ({0, 1} : Finset (Fin 4)) := by
    let S : Finset (Fin 4) := {0, 1}
    have h0 : (0 : Fin 4) ∈ (S : Set (Fin 4)) := by simp [S]
    have hadj : ((underlyingSimpleGraph DiamondArc).induce (S : Set _)).Adj
        ⟨0, h0⟩ ⟨1, by simp [S]⟩ := by
      change (underlyingSimpleGraph DiamondArc).Adj 0 1
      rw [underlyingSimpleGraph_adj]
      exact ⟨by decide, Or.inl ⟨DiamondArc.e01⟩⟩
    have hreach : ∀ x : (S : Set (Fin 4)),
        ((underlyingSimpleGraph DiamondArc).induce (S : Set _)).Reachable ⟨0, h0⟩ x := by
      rintro ⟨v, hv⟩
      have hv' : v = 0 ∨ v = 1 := by simpa [S] using hv
      rcases hv' with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact hadj.reachable
    rw [isConnectedPartition_iff]
    exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
  have hbf : ∃ d : Fin 4 → WithTop ℤ,
      Cslib.Algorithms.Lean.BellmanFord.bellmanFord
        (diamondAdj {a01}) [0, 1, 2, 3] diamondInstance.source = some d ∧
      d diamondInstance.sink = (4 : WithTop ℤ) := by
    have hvs : ∀ v : Fin 4, v ∈ ([0, 1, 2, 3] : List (Fin 4)) := fun v ↦ by
      fin_cases v <;> simp
    obtain ⟨d, h1, _, h3⟩ :=
      bellmanFord_eq_some_shortestDist diamondInstance {a01} (diamondAdj_represents {a01}) hvs
    exact ⟨d, h1, h3.trans hcalc01⟩
  exact ⟨by decide, hcalc0, hcalc01, hopt, hmaxPot, hconn, hbf⟩

end NonVacuityWitnesses

end Papers.arxiv_2307_07577
