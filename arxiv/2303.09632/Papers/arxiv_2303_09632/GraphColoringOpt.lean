module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Crombez, Guilherme D. da Fonseca,
   Florian Fontan, Yan Gerard, Aldo Gonzalez-Lorenzo, Pascal Lafourcade, Luc Libralesso,
   Benjamin Momège, Jack Spalding-Jamieson, Brandon Zhang, Da Wei Zheng, "Conflict Optimization
   for Binary CSP Applied to Minimum Partition into Plane Subgraphs and Graph Coloring",
   arXiv:2303.09632, https://arxiv.org/abs/2303.09632. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2303_09632.BinaryCSP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Conflict Optimization for Graph Coloring, Team Weight Variants, and Neighbourhoods

Formalizes Section 2 (Conflict Optimization for Graph Coloring, equation `(eq:score)`, and
Options (a)–(d)), Section 3.2 (TABUCOL and PARTIALCOL neighbourhoods), Section 4.2 (Gitastrophe's
conflict-minimization phase), and Section 5 (Shadoks' weight function $1 + q(u)^p$, infinite-weight
threshold $q_{\max}$, and clique freezing) of `arXiv:2303.09632`.

## Main definitions

* `Papers.arxiv_2303_09632.PartialColoring`: a valid partial vertex coloring with uncolored
  conflict set $S$ and independent color classes $C_j$.
* `Papers.arxiv_2303_09632.eliminateColorClass`: Step 1 color-class elimination reducing a valid
  $(k + 1)$-coloring to a valid partial $k$-coloring with $S = C_i$.
* `Papers.arxiv_2303_09632.PartialColoring.conflictScore` and `eConflictScore`: the conflict
  score $score(C_j) = f(C_j) \sum_{u \in C_j, (u,v) \in E(G')} w(u)$ in `ℝ` and in `ENNReal`.
* `Papers.arxiv_2303_09632.PartialColoring.insertVertex`: Step 3 update inserting $v$ into $C_j$
  and moving all adjacent vertices in $C_j$ into $S$.
* `Papers.arxiv_2303_09632.ColoringOptState`: stateful conflict-optimization loop tracking the
  partial coloring and removal counts $q(u)$.
* `Papers.arxiv_2303_09632.lasaWeight`, `gitastropheWeight`, `shadoksWeight`, and
  `shadoksExtendedWeight`: the team weight schedules from Sections 2, 4.2, and 5.
* `Papers.arxiv_2303_09632.conflictEdgeCount`: improper-coloring conflict count for TABUCOL.

## Main results

* `Papers.arxiv_2303_09632.partialColoringEquivValidPartial`: bijection with valid partial
  evaluations of `coloringCSP G α`.
* `Papers.arxiv_2303_09632.exists_smallestColorClass_card_le`: selecting the smallest color
  class yields $|S| \le |V| / (k + 1)$.
* `Papers.arxiv_2303_09632.PartialColoring.conflictScore_eq_zero_iff`: under positive `f` and
  `w`, zero conflict score characterizes conflict-free insertion.
* `Papers.arxiv_2303_09632.ColoringOptState.toColoring_of_run_conflictEmpty`: terminating with
  $S = \emptyset$ after eliminating a color class produces a valid $k$-coloring from a
  $(k + 1)$-coloring.
* `PartialColoring.insertVertex_preserves_frozen_of_eConflictScore_ne_top`: choosing a finite-score
  class never uncolors any infinite-weight vertex (frozen threshold or clique vertex).
* `Papers.arxiv_2303_09632.conflictEdgeCount_eq_zero_iff_valid`: zero TABUCOL conflicts iff the
  coloring is valid.
-/

public section

namespace Papers.arxiv_2303_09632

universe u v

section PartialColoringCore

variable {V : Type u} {α : Type v}

/-- A valid partial vertex coloring of a simple graph `G` with colors in `α` (`main.tex:200`):
uncolored vertices (`color v = none`) form the conflict set $S$, while colored vertices form a
valid coloring of $V(G) \setminus S$. -/
@[ext]
structure PartialColoring (G : SimpleGraph V) (α : Type v) where
  /-- Partial assignment of colors to vertices (`none` means in conflict set `S`). -/
  color : V → Option α
  /-- Adjacent vertices cannot receive the same color. -/
  valid : ∀ ⦃u v : V⦄ ⦃c : α⦄, G.Adj u v → color u = some c → color v ≠ some c

/-- The conflict set $S$ of uncolored vertices of a partial coloring (`main.tex:200`). -/
def PartialColoring.conflictSet {G : SimpleGraph V} (P : PartialColoring G α) : Set V :=
  {v | P.color v = none}

/-- Membership in `PartialColoring.conflictSet`. -/
@[simp]
theorem PartialColoring.mem_conflictSet {G : SimpleGraph V} (P : PartialColoring G α) (v : V) :
    v ∈ P.conflictSet ↔ P.color v = none :=
  Iff.rfl

/-- The conflict set $S$ as a `Finset V` on a finite graph. -/
def PartialColoring.conflictFinset [Fintype V] {G : SimpleGraph V}
    (P : PartialColoring G α) : Finset V :=
  Finset.univ.filter fun v ↦ (P.color v).isNone

/-- Membership in `PartialColoring.conflictFinset`. -/
@[simp]
theorem PartialColoring.mem_conflictFinset [Fintype V] {G : SimpleGraph V}
    (P : PartialColoring G α) (v : V) :
    v ∈ P.conflictFinset ↔ P.color v = none := by
  simp [PartialColoring.conflictFinset, Option.isNone_iff_eq_none]

/-- Coercion of `conflictFinset` equals `conflictSet`. -/
@[simp]
theorem PartialColoring.coe_conflictFinset [Fintype V] {G : SimpleGraph V}
    (P : PartialColoring G α) :
    (P.conflictFinset : Set V) = P.conflictSet := by
  ext v
  simp

/-- The color class $C_c$ of vertices currently assigned color `c` (`main.tex:192,200`). -/
def PartialColoring.colorClass {G : SimpleGraph V} (P : PartialColoring G α) (c : α) : Set V :=
  {v | P.color v = some c}

/-- Membership in `PartialColoring.colorClass`. -/
@[simp]
theorem PartialColoring.mem_colorClass {G : SimpleGraph V} (P : PartialColoring G α)
    (c : α) (v : V) :
    v ∈ P.colorClass c ↔ P.color v = some c :=
  Iff.rfl

/-- Every color class of a valid partial coloring is an independent set (`main.tex:193,200`). -/
theorem PartialColoring.isIndepSet_colorClass {G : SimpleGraph V} (P : PartialColoring G α)
    (c : α) :
    G.IsIndepSet (P.colorClass c) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro u hu v hv _ hadj
  exact P.valid hadj hu hv

/-- Distinct color classes are disjoint. -/
theorem PartialColoring.disjoint_colorClass {G : SimpleGraph V} (P : PartialColoring G α)
    {c₁ c₂ : α} (hne : c₁ ≠ c₂) :
    Disjoint (P.colorClass c₁) (P.colorClass c₂) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_colorClass] at hv₁ hv₂
  exact hne (Option.some.inj (hv₁.symm.trans hv₂))

/-- The union of all color classes is the complement of the conflict set $S$ (`main.tex:200`). -/
theorem PartialColoring.iUnion_colorClass_eq_compl_conflictSet {G : SimpleGraph V}
    (P : PartialColoring G α) :
    (⋃ c : α, P.colorClass c) = P.conflictSetᶜ := by
  ext v
  simp only [Set.mem_iUnion, mem_colorClass, Set.mem_compl_iff, mem_conflictSet]
  cases h : P.color v with
  | none => simp
  | some c => exact ⟨fun _ ↦ Option.some_ne_none c, fun _ ↦ ⟨c, rfl⟩⟩

/-- Finite color class $C_c$ as a `Finset V`. -/
def PartialColoring.colorClassFinset [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    (P : PartialColoring G α) (c : α) : Finset V :=
  Finset.univ.filter fun v ↦ P.color v = some c

/-- Membership in `PartialColoring.colorClassFinset`. -/
@[simp]
theorem PartialColoring.mem_colorClassFinset [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    (P : PartialColoring G α) (c : α) (v : V) :
    v ∈ P.colorClassFinset c ↔ P.color v = some c := by
  simp [PartialColoring.colorClassFinset]

/-- The finite set of vertices in color class $C_c$ adjacent to `v` (`main.tex:213,220`). -/
def PartialColoring.adjInColorClass [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PartialColoring G α) (v : V) (c : α) : Finset V :=
  (P.colorClassFinset c).filter fun u ↦ G.Adj u v

/-- Membership in `PartialColoring.adjInColorClass`. -/
theorem PartialColoring.mem_adjInColorClass_iff [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PartialColoring G α) (v : V) (c : α) (u : V) :
    u ∈ P.adjInColorClass v c ↔ P.color u = some c ∧ G.Adj u v := by
  simp [PartialColoring.adjInColorClass]

/-- Equivalence between `PartialColoring G α` and valid partial evaluations of `coloringCSP G α`
(`main.tex:153,200`). -/
def partialColoringEquivValidPartial (G : SimpleGraph V) (α : Type v) :
    PartialColoring G α ≃ {a : V → Option α // (coloringCSP G α).IsValidPartial a} where
  toFun P := ⟨P.color, (BinaryCSP.isValidPartial_iff _ _).mpr fun u v c₁ c₂ _ hu hv ↦
    (coloringCSP_allows G α u v c₁ c₂).mpr fun hadj heq ↦ P.valid hadj hu (heq ▸ hv)⟩
  invFun a :=
    { color := a.1
      valid := fun u v c hadj hu hv ↦
        ((coloringCSP_allows G α u v c c).mp
          ((BinaryCSP.isValidPartial_iff _ _).mp a.2 (G.ne_of_adj hadj) hu hv)) hadj rfl }
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl

/-- Converting a `PartialColoring` with empty conflict set $S = \emptyset$ to a total valid
coloring `G.Coloring α` (`main.tex:207,223`). -/
def PartialColoring.toColoring {G : SimpleGraph V} (P : PartialColoring G α)
    (hempty : P.conflictSet = ∅) : G.Coloring α :=
  have hisSome : ∀ v : V, (P.color v).isSome = true := fun v ↦ by
    rw [Option.isSome_iff_ne_none]
    intro hnone
    have hmem : v ∈ P.conflictSet := hnone
    rw [hempty] at hmem
    exact hmem
  SimpleGraph.Coloring.mk (fun v ↦ (P.color v).get (hisSome v))
    (fun {u v} hadj heq ↦ by
      have hu : P.color u = some ((P.color u).get (hisSome u)) := (Option.some_get (hisSome u)).symm
      have hv : P.color v = some ((P.color v).get (hisSome v)) := (Option.some_get (hisSome v)).symm
      exact P.valid hadj hu (heq ▸ hv))

/-- On every vertex, `P.toColoring hempty` agrees with `P.color`. -/
@[simp]
theorem PartialColoring.some_toColoring {G : SimpleGraph V} (P : PartialColoring G α)
    (hempty : P.conflictSet = ∅) (v : V) :
    some (P.toColoring hempty v) = P.color v := by
  dsimp [PartialColoring.toColoring]
  exact Option.some_get _

end PartialColoringCore

section ColorElimination

variable {V : Type u}

/-- Maps a color `c ≠ i` in `Fin (k + 1)` injectively into `Fin k` by closing the gap at `i`. -/
private def dropColor {k : ℕ} (i c : Fin (k + 1)) (hc : c ≠ i) : Fin k :=
  if h : c.val < i.val then
    ⟨c.val, by omega⟩
  else
    ⟨c.val - 1, by
      have hne : c.val ≠ i.val := fun heq ↦ hc (Fin.ext heq)
      omega⟩

private lemma dropColor_injective {k : ℕ} (i : Fin (k + 1)) {c₁ c₂ : Fin (k + 1)}
    (h₁ : c₁ ≠ i) (h₂ : c₂ ≠ i) (heq : dropColor i c₁ h₁ = dropColor i c₂ h₂) :
    c₁ = c₂ := by
  have hval := congrArg Fin.val heq
  have hne₁ : c₁.val ≠ i.val := fun h ↦ h₁ (Fin.ext h)
  have hne₂ : c₂.val ≠ i.val := fun h ↦ h₂ (Fin.ext h)
  dsimp [dropColor] at hval
  split_ifs at hval with hlt₁ hlt₂ hlt₂ <;> exact Fin.ext (by dsimp only at hval; omega)

/-- **Step 1 of Conflict Optimization** (`main.tex:204-207`): given a valid `(k + 1)`-coloring `C`
and a color class `i` to eliminate, uncolor all vertices of class `i` (forming $S = C_i$) and
reindex the remaining `k` color classes into `Fin k`. -/
def eliminateColorClass {G : SimpleGraph V} {k : ℕ}
    (C : G.Coloring (Fin (k + 1))) (i : Fin (k + 1)) : PartialColoring G (Fin k) where
  color v := if h : C v = i then none else some (dropColor i (C v) h)
  valid u v c hadj hu hv := by
    by_cases hcu : C u = i
    · simp only [hcu, ↓reduceDIte] at hu
      cases hu
    · by_cases hcv : C v = i
      · simp only [hcv, ↓reduceDIte] at hv
        cases hv
      · simp only [hcu, ↓reduceDIte] at hu
        simp only [hcv, ↓reduceDIte] at hv
        have heq : dropColor i (C u) hcu = dropColor i (C v) hcv :=
          Option.some.inj (hu.trans hv.symm)
        exact C.valid hadj (dropColor_injective i hcu hcv heq)

/-- After Step 1, the conflict set $S$ equals the eliminated color class $C_i$ (`main.tex:205`). -/
theorem eliminateColorClass_conflictSet {G : SimpleGraph V} {k : ℕ}
    (C : G.Coloring (Fin (k + 1))) (i : Fin (k + 1)) :
    (eliminateColorClass C i).conflictSet = C.colorClass i := by
  ext v
  simp only [PartialColoring.mem_conflictSet, eliminateColorClass, SimpleGraph.Coloring.colorClass,
    Set.mem_ofPred_eq]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- If the eliminated color class $C_i$ is already empty, Step 1 immediately produces a valid
`k`-coloring (`main.tex:207`). -/
def eliminateColorClassToColoringOfEmpty {G : SimpleGraph V} {k : ℕ}
    (C : G.Coloring (Fin (k + 1))) (i : Fin (k + 1)) (hempty : C.colorClass i = ∅) :
    G.Coloring (Fin k) :=
  (eliminateColorClass C i).toColoring (by rw [eliminateColorClass_conflictSet, hempty])

/-- **Option (a) smallest color class bound** (`main.tex:230`): in any `(k + 1)`-coloring of a
finite graph `G`, there exists a color class `i` of minimum size, and its cardinality satisfies
`(k + 1) * |C_i| ≤ |V|`. -/
theorem exists_smallestColorClass_card_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (C : G.Coloring (Fin (k + 1))) :
    ∃ i : Fin (k + 1),
      (∀ j : Fin (k + 1),
        (Finset.univ.filter fun v ↦ C v = i).card ≤ (Finset.univ.filter fun v ↦ C v = j).card) ∧
      (k + 1) * (Finset.univ.filter fun v ↦ C v = i).card ≤ Fintype.card V := by
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨i, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin (k + 1)))
      (fun j ↦ (Finset.univ.filter fun v ↦ C v = j).card) hne
  refine ⟨i, fun j ↦ hmin j (Finset.mem_univ j), ?_⟩
  have hsum :
      ∑ j : Fin (k + 1), (Finset.univ.filter fun v ↦ C v = j).card = Fintype.card V := by
    simpa [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise
        (f := fun v : V ↦ C v) (s := (Finset.univ : Finset V))
        (t := (Finset.univ : Finset (Fin (k + 1)))) (fun v _ ↦ Finset.mem_univ (C v))).symm
  calc (k + 1) * (Finset.univ.filter fun v ↦ C v = i).card
      = ∑ _j : Fin (k + 1), (Finset.univ.filter fun v ↦ C v = i).card := by
          simp
    _ ≤ ∑ j : Fin (k + 1), (Finset.univ.filter fun v ↦ C v = j).card :=
          Finset.sum_le_sum fun j _ ↦ hmin j (Finset.mem_univ j)
    _ = Fintype.card V := hsum

end ColorElimination

section ConflictScoreAndStep

variable {V : Type u} {α : Type v}

/-- **Conflict score** (`main.tex:213`, equation `eq:score`):
`score(C_j) = f(C_j) * ∑_{u ∈ C_j, (u, v) ∈ E(G')} w(u)`. -/
def PartialColoring.conflictScore [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PartialColoring G α)
    (f : α → ℝ) (w : V → ℝ) (v : V) (c : α) : ℝ :=
  f c * ∑ u ∈ P.adjInColorClass v c, w u

/-- Extended nonnegative-real conflict score supporting infinite weights $w(u) = \infty$ for
thresholded and frozen clique vertices (`main.tex:213,235,339,351`). -/
noncomputable def PartialColoring.eConflictScore [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PartialColoring G α)
    (f : α → ENNReal) (w : V → ENNReal) (v : V) (c : α) : ENNReal :=
  f c * ∑ u ∈ P.adjInColorClass v c, w u

/-- When `f = 1`, the graph-coloring conflict score equals the Binary CSP conflict weight of
`coloringCSP G α` (`main.tex:145,153,213`). -/
theorem PartialColoring.conflictScore_eq_csp_conflictWeight [Fintype V] [DecidableEq V]
    [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    [∀ u v c₁ c₂, Decidable ((coloringCSP G α).allows u v c₁ c₂)]
    (P : PartialColoring G α) (w : V → ℝ) (v : V) (c : α) :
    P.conflictScore (fun _ ↦ 1) w v c = (coloringCSP G α).conflictWeight P.color w v c := by
  rw [PartialColoring.conflictScore, one_mul, BinaryCSP.conflictWeight_eq_sum]
  congr 1
  ext u
  rw [PartialColoring.mem_adjInColorClass_iff, BinaryCSP.mem_conflictFinset_iff,
    coloringCSP_conflictSet_eq]
  simp [and_comm]

/-- Under strictly positive randomness multiplier `f c > 0` and strictly positive vertex weights
`w u > 0`, `conflictScore = 0` iff `v` has no neighbor in color class `c` (`main.tex:213`). -/
theorem PartialColoring.conflictScore_eq_zero_iff [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : PartialColoring G α)
    {f : α → ℝ} {w : V → ℝ} {c : α} (hf : 0 < f c) (hw : ∀ u, 0 < w u) (v : V) :
    P.conflictScore f w v c = 0 ↔ P.adjInColorClass v c = ∅ := by
  rw [PartialColoring.conflictScore, mul_eq_zero, or_iff_right hf.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ (hw u).le)]
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    exact (hw u).ne' (h u hu)
  · intro hempty u hu
    rw [hempty] at hu
    exact (Finset.notMem_empty u hu).elim

/-- **Step 3 of Conflict Optimization** (`main.tex:219-222`): insert vertex `v` into color class
`c` and uncolor every neighbor `u` of `v` currently in color class `c` (moving them into `S`). -/
def PartialColoring.insertVertex [DecidableEq V] [DecidableEq α] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PartialColoring G α) (v : V) (c : α) : PartialColoring G α where
  color u :=
    if u = v then
      some c
    else if G.Adj u v ∧ P.color u = some c then
      none
    else
      P.color u
  valid u₁ u₂ c' hadj hu₁ hu₂ := by
    by_cases h₁ : u₁ = v
    · subst h₁
      simp only [↓reduceIte] at hu₁
      have hc : c = c' := Option.some.inj hu₁
      subst hc
      have h₂ : u₂ ≠ u₁ := (G.ne_of_adj hadj).symm
      simp only [h₂, ↓reduceIte] at hu₂
      split_ifs at hu₂ with hcol
      exact hcol ⟨hadj.symm, hu₂⟩
    · by_cases h₂ : u₂ = v
      · subst h₂
        simp only [↓reduceIte] at hu₂
        have hc : c = c' := Option.some.inj hu₂
        subst hc
        simp only [h₁, ↓reduceIte] at hu₁
        split_ifs at hu₁ with hcol
        exact hcol ⟨hadj, hu₁⟩
      · simp only [h₁, h₂, ↓reduceIte] at hu₁ hu₂
        split_ifs at hu₁ with hc₁
        split_ifs at hu₂ with hc₂
        exact P.valid hadj hu₁ hu₂

/-- Inserting `v` into color `c` assigns `some c` to `v`. -/
@[simp]
theorem PartialColoring.insertVertex_self [DecidableEq V] [DecidableEq α] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PartialColoring G α) (v : V) (c : α) :
    (P.insertVertex v c).color v = some c := by
  simp [PartialColoring.insertVertex]

/-- Color of a vertex `u ≠ v` after `P.insertVertex v c`. -/
theorem PartialColoring.insertVertex_of_ne [DecidableEq V] [DecidableEq α] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PartialColoring G α) {u v : V} (huv : u ≠ v) (c : α) :
    (P.insertVertex v c).color u =
      if G.Adj u v ∧ P.color u = some c then none else P.color u := by
  simp [PartialColoring.insertVertex, huv]

/-- `insertVertex` coincides with the Binary CSP `assignAndUnassign` update on `coloringCSP G α`
(`main.tex:144-146,153,220-222`). -/
theorem PartialColoring.insertVertex_eq_csp_assignAndUnassign [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    [∀ u v c₁ c₂, Decidable ((coloringCSP G α).allows u v c₁ c₂)]
    (P : PartialColoring G α) (v : V) (c : α) :
    (P.insertVertex v c).color = (coloringCSP G α).assignAndUnassign P.color v c := by
  funext u
  by_cases huv : u = v
  · subst huv
    simp [PartialColoring.insertVertex]
  · rw [P.insertVertex_of_ne huv c,
      BinaryCSP.assignAndUnassign_of_ne (coloringCSP G α) P.color huv c]
    cases hpu : P.color u with
    | none => simp
    | some c' =>
      by_cases hadj : G.Adj u v
      · by_cases hcc : c' = c
        · subst hcc
          simp [hadj, hadj.symm]
        · simp [hadj, hadj.symm, hcc, Ne.symm hcc]
      · have hadj' : ¬ G.Adj v u := fun h ↦ hadj h.symm
        simp [hadj, hadj']

/-- Exact update of the conflict set $S$ under `PartialColoring.insertVertex` (`main.tex:220-222`):
`v` is removed from $S$ and the adjacent vertices of `v` in color class `c` are added to $S$. -/
theorem PartialColoring.conflictSet_insertVertex [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : PartialColoring G α) (v : V) (c : α) :
    (P.insertVertex v c).conflictSet =
      (P.conflictSet \ {v}) ∪ {u | G.Adj u v ∧ P.color u = some c} := by
  ext u
  simp only [mem_conflictSet, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  by_cases huv : u = v
  · subst huv
    simp
  · rw [P.insertVertex_of_ne huv c]
    split_ifs with hc
    · simp [hc]
    · simp [huv, hc]

/-- Finset version of `conflictSet_insertVertex`. -/
theorem PartialColoring.conflictFinset_insertVertex [Fintype V] [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : PartialColoring G α) (v : V) (c : α) :
    (P.insertVertex v c).conflictFinset =
      P.conflictFinset.erase v ∪ P.adjInColorClass v c := by
  ext u
  have h := Set.ext_iff.mp (P.conflictSet_insertVertex v c) u
  simpa [Finset.mem_erase, PartialColoring.mem_adjInColorClass_iff, and_comm] using h

/-- When `v ∈ S` has no neighbor in color class `c`, inserting `v` into `c` strictly decreases
`|S|` by `1` (`main.tex:220-223`). -/
theorem PartialColoring.card_conflictFinset_insertVertex_of_empty [Fintype V] [DecidableEq V]
    [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj] (P : PartialColoring G α)
    {v : V} (hv : P.color v = none) {c : α} (hfree : P.adjInColorClass v c = ∅) :
    (P.insertVertex v c).conflictFinset.card + 1 = P.conflictFinset.card := by
  rw [P.conflictFinset_insertVertex v c, hfree, Finset.union_empty]
  exact Finset.card_erase_add_one ((P.mem_conflictFinset v).mpr hv)

/-- Stateful loop of the Graph Coloring Conflict Optimizer (`main.tex:203-224`): maintains a
valid partial coloring and the vertex removal count $q(u)$ recording how many times $u$ has been
removed from the conflict set $S$. -/
@[ext]
structure ColoringOptState (G : SimpleGraph V) (α : Type v) where
  /-- Current valid partial coloring on $V(G) \setminus S$. -/
  coloring : PartialColoring G α
  /-- Counter $q(u)$ of how many times vertex $u$ has been removed from $S$ (`main.tex:216,232`). -/
  removalCount : V → ℕ

/-- Step 1 initialization of `ColoringOptState` from a valid `(k + 1)`-coloring `C` by
eliminating color class `i` (`main.tex:204-207`). -/
def ColoringOptState.ofColoring {G : SimpleGraph V} {k : ℕ}
    (C : G.Coloring (Fin (k + 1))) (i : Fin (k + 1)) : ColoringOptState G (Fin k) where
  coloring := eliminateColorClass C i
  removalCount := fun _ ↦ 0

/-- Steps 2–3 of the Graph Coloring Conflict Optimizer (`main.tex:209-222`): remove `v` from `S`
(incrementing `q(v)` when `v ∈ S`), insert `v` into color class `c`, and move conflicting
neighbors in `c` into `S`. -/
def ColoringOptState.step [DecidableEq V] [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    (s : ColoringOptState G α) (v : V) (c : α) : ColoringOptState G α where
  coloring := s.coloring.insertVertex v c
  removalCount := fun u ↦ if u = v then s.removalCount u + 1 else s.removalCount u

/-- Step 4: iterative execution of the Graph Coloring Conflict Optimizer along a sequence of
`(vertex, color)` moves (`main.tex:223`). -/
def ColoringOptState.run [DecidableEq V] [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    (s : ColoringOptState G α) : List (V × α) → ColoringOptState G α
  | [] => s
  | (v, c) :: rest => (s.step v c).run rest

/-- **Color-reduction soundness** (`main.tex:198,204-224`): starting from any valid
`(k + 1)`-coloring `C`, eliminating any color class `i`, and running Steps 2–4, whenever the
conflict set $S$ becomes empty, the resulting partial coloring defines a valid `k`-coloring of
`G` (one fewer color). -/
def ColoringOptState.toColoringOfRunEmpty [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (C : G.Coloring (Fin (k + 1))) (i : Fin (k + 1)) [DecidableRel G.Adj]
    (moves : List (V × Fin k))
    (hempty : ((ColoringOptState.ofColoring C i).run moves).coloring.conflictSet = ∅) :
    G.Coloring (Fin k) :=
  ((ColoringOptState.ofColoring C i).run moves).coloring.toColoring hempty

end ConflictScoreAndStep

section TeamWeightsAndFreezing

variable {V : Type u} {α : Type v}

/-- Lasa weight function $w(u) = 1 + q(u)$ (`main.tex:233`). -/
def lasaWeight (q : ℕ) : ℝ :=
  1 + (q : ℝ)

/-- Gitastrophe weight function $w(u) = 1 + q(u)^2$ (`main.tex:234`). -/
def gitastropheWeight (q : ℕ) : ℝ :=
  1 + (q : ℝ) ^ 2

/-- Shadoks finite weight function $w(u) = 1 + q(u)^p$ (`main.tex:235,329`). -/
noncomputable def shadoksWeight (p : ℝ) (q : ℕ) : ℝ :=
  1 + (q : ℝ) ^ p

/-- Lasa weights are strictly positive (`≥ 1`). -/
theorem lasaWeight_pos (q : ℕ) : 0 < lasaWeight q := by
  dsimp [lasaWeight]
  positivity

/-- Lasa weights are strictly increasing in `q`. -/
theorem lasaWeight_strictMono : StrictMono lasaWeight := by
  intro a b hab
  dsimp [lasaWeight]
  have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  linarith

/-- Gitastrophe weights are strictly positive (`≥ 1`). -/
theorem gitastropheWeight_pos (q : ℕ) : 0 < gitastropheWeight q := by
  dsimp [gitastropheWeight]
  positivity

/-- Gitastrophe weights are strictly increasing in `q`. -/
theorem gitastropheWeight_strictMono : StrictMono gitastropheWeight := by
  intro a b hab
  dsimp [gitastropheWeight]
  have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  nlinarith

/-- Shadoks weights $1 + q^p$ are strictly positive for all $p \ge 0$. -/
theorem shadoksWeight_pos {p : ℝ} (q : ℕ) : 0 < shadoksWeight p q := by
  dsimp [shadoksWeight]
  have hnn : 0 ≤ (q : ℝ) ^ p := Real.rpow_nonneg (Nat.cast_nonneg q) p
  linarith

/-- Shadoks weights $1 + q^p$ are strictly increasing in `q` for every $p > 0$
(in particular for $p \in [1, 2]$, `main.tex:148,235,329`). -/
theorem shadoksWeight_strictMono {p : ℝ} (hp : 0 < p) : StrictMono (shadoksWeight p) := by
  intro a b hab
  dsimp [shadoksWeight]
  have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  have hrpow : (a : ℝ) ^ p < (b : ℝ) ^ p := Real.rpow_lt_rpow (Nat.cast_nonneg a) hlt hp
  linarith

/-- Shadoks weight at $p = 1$ recovers Lasa's weight (`main.tex:233,235`). -/
theorem shadoksWeight_one (q : ℕ) : shadoksWeight 1 q = lasaWeight q := by
  simp [shadoksWeight, lasaWeight]

/-- Shadoks weight at $p = 2$ recovers Gitastrophe's weight (`main.tex:234,235`). -/
theorem shadoksWeight_two (q : ℕ) : shadoksWeight 2 q = gitastropheWeight q := by
  simp [shadoksWeight, gitastropheWeight]

/-- **Gitastrophe conflict-minimization phase** (`main.tex:314`): fixing $f(C_j) = 1$ and
$w(u) = 1$ yields `score(C_j) = |{u ∈ C_j : (u, v) ∈ E(G')}|`. -/
theorem PartialColoring.conflictScore_ones_eq_card [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : PartialColoring G α) (v : V) (c : α) :
    P.conflictScore (fun _ ↦ 1) (fun _ ↦ 1) v c = ((P.adjInColorClass v c).card : ℝ) := by
  simp [PartialColoring.conflictScore]

/-- Shadoks extended weight function (`main.tex:235,339,351`): returns `∞` (`⊤ : ENNReal`) when
`u` belongs to the frozen clique `frozen` or when `q(u) > qMax`, and `ENNReal.ofReal (1 + q(u)^p)`
otherwise. -/
noncomputable def shadoksExtendedWeight (p : ℝ) (qMax : ℕ) (frozen : Set V)
    [DecidablePred (· ∈ frozen)] (q : V → ℕ) (u : V) : ENNReal :=
  if u ∈ frozen ∨ qMax < q u then ⊤ else ENNReal.ofReal (shadoksWeight p (q u))

/-- Characterization of infinite extended conflict score (`main.tex:339`): for a positive finite
randomness factor `f c`, `eConflictScore = ⊤` iff `v` has at least one neighbor in color class `c`
with infinite weight. -/
theorem PartialColoring.eConflictScore_eq_top_iff [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : PartialColoring G α)
    {f : α → ENNReal} {w : V → ENNReal} {c : α} (hf0 : f c ≠ 0) (hftop : f c ≠ ⊤) (v : V) :
    P.eConflictScore f w v c = ⊤ ↔ ∃ u ∈ P.adjInColorClass v c, w u = ⊤ := by
  rw [PartialColoring.eConflictScore, ENNReal.mul_eq_top]
  constructor
  · rintro (⟨_, htop⟩ | ⟨htop, _⟩)
    · exact (ENNReal.sum_eq_top.mp htop).imp fun u ⟨hu, hw⟩ ↦ ⟨hu, hw⟩
    · exact (hftop htop).elim
  · rintro ⟨u, hu, hwu⟩
    exact Or.inl ⟨hf0, ENNReal.sum_eq_top.mpr ⟨u, hu, hwu⟩⟩

/-- **Infinite-weight / frozen-vertex preservation** (`main.tex:339,351`): if a move inserts a
non-infinite-weight vertex `v` into a color class `c` with finite extended conflict score
(`eConflictScore ≠ ⊤`, with `f c ≠ 0`), then every vertex `u` with `w u = ⊤` (in particular every
frozen clique vertex or vertex with `q(u) > qMax`) retains its exact color and never re-enters
the conflict set `S`. -/
theorem PartialColoring.insertVertex_preserves_frozen_of_eConflictScore_ne_top
    [Fintype V] [DecidableEq V] [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PartialColoring G α) {f : α → ENNReal} {w : V → ENNReal}
    {v : V} {c : α} (hf0 : f c ≠ 0) (hfin : P.eConflictScore f w v c ≠ ⊤)
    (hv : w v ≠ ⊤) {u : V} (hu : w u = ⊤) :
    (P.insertVertex v c).color u = P.color u := by
  have huv : u ≠ v := fun heq ↦ hv (heq ▸ hu)
  rw [P.insertVertex_of_ne huv c]
  split_ifs with hcond
  · exfalso
    have hmem : u ∈ P.adjInColorClass v c :=
      (P.mem_adjInColorClass_iff v c u).mpr ⟨hcond.2, hcond.1⟩
    have hsum : ∑ x ∈ P.adjInColorClass v c, w x = ⊤ :=
      ENNReal.sum_eq_top.mpr ⟨u, hmem, hu⟩
    have hscore : P.eConflictScore f w v c = ⊤ := by
      rw [PartialColoring.eConflictScore, hsum, ENNReal.mul_top hf0]
    exact hfin hscore
  · rfl

/-- **Shadoks restart trigger** (`main.tex:339`): if an uncolored vertex `v` is adjacent to an
infinite-weight vertex in every color class `c`, then every color class has extended conflict
score `∞` (provided `f c ≠ 0`). -/
theorem PartialColoring.eConflictScore_eq_top_all_classes [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : PartialColoring G α)
    {f : α → ENNReal} {w : V → ENNReal} (hf0 : ∀ c, f c ≠ 0) (v : V)
    (hblock : ∀ c : α, ∃ u ∈ P.colorClass c, G.Adj u v ∧ w u = ⊤) :
    ∀ c : α, P.eConflictScore f w v c = ⊤ := by
  intro c
  rcases hblock c with ⟨u, hu, hadj, hwu⟩
  have hmem : u ∈ P.adjInColorClass v c := (P.mem_adjInColorClass_iff v c u).mpr ⟨hu, hadj⟩
  rw [PartialColoring.eConflictScore, ENNReal.sum_eq_top.mpr ⟨u, hmem, hwu⟩,
    ENNReal.mul_top (hf0 c)]

end TeamWeightsAndFreezing

section TabucolNeighbourhood

variable {V : Type u} {α : Type v}

/-- Number of conflicting edges (adjacent pairs sharing a color) in a total (possibly improper)
vertex assignment `c : V → α` (`main.tex:273-279`, TABUCOL neighbourhood). -/
def conflictEdgeCount [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) : ℕ :=
  (G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (c u = c v), fun u v ↦ by simp [eq_comm]⟩ e).card

/-- **TABUCOL termination soundness** (`main.tex:279`): a total color assignment `c : V → α` has
zero conflicting edges if and only if it defines a valid vertex coloring of `G`. -/
theorem conflictEdgeCount_eq_zero_iff_valid [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → α) :
    conflictEdgeCount G c = 0 ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [conflictEdgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h u v hadj heq
    have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    have hnot := h hmem
    simp [heq] at hnot
  · intro h e he
    refine Sym2.ind (fun u v ↦ ?_) e he
    intro huv
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp huv
    simp [h hadj]

/-- Lifting a zero-conflict TABUCOL state to a valid `G.Coloring α` (`main.tex:279`). -/
def coloringOfConflictEdgeCountZero [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → α}
    (hzero : conflictEdgeCount G c = 0) : G.Coloring α :=
  SimpleGraph.Coloring.mk c fun {_ _} hadj ↦
    (conflictEdgeCount_eq_zero_iff_valid G c).mp hzero hadj

end TabucolNeighbourhood

section ConcreteWitness

/-- A suboptimal `3`-coloring of the `4`-cycle `C₄` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 0, 3 ↦ 2`). -/
def cycleFourSuboptimalColoring : (SimpleGraph.cycleGraph 4).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk ![0, 1, 0, 2] fun {u v} ↦ by
    fin_cases u <;> fin_cases v <;> decide

/-- **Concrete color-reduction witness**: starting from a suboptimal `3`-coloring of the
`4`-cycle `C₄` (assigning colors `0, 1, 0, 2`), eliminating color class `2` (putting vertex `3`
into $S$) and inserting vertex `3` into color class `1` (which has conflict score `0`) yields a
valid `2`-coloring of `C₄` in one step. -/
theorem graph_coloring_conflict_opt_witness :
    let G := SimpleGraph.cycleGraph 4
    let s₀ := ColoringOptState.ofColoring cycleFourSuboptimalColoring 2
    let s₁ := s₀.run [(3, 1)]
    s₀.coloring.conflictScore (fun _ ↦ 1) (fun u ↦ lasaWeight (s₀.removalCount u)) 3 1 = 0 ∧
    s₁.coloring.conflictSet = ∅ ∧
    ∃ C2 : G.Coloring (Fin 2), ∀ v : Fin 4, s₁.coloring.color v = some (C2 v) := by
  dsimp only
  let s₀ := ColoringOptState.ofColoring cycleFourSuboptimalColoring 2
  let s₁ := s₀.run [(3, 1)]
  have hscore :
      s₀.coloring.conflictScore (fun _ ↦ 1) (fun u ↦ lasaWeight (s₀.removalCount u)) 3 1 = 0 := by
    rw [PartialColoring.conflictScore_eq_zero_iff _ (by norm_num) (fun u ↦ lasaWeight_pos _)]
    ext u
    simp only [PartialColoring.mem_adjInColorClass_iff, Finset.notMem_empty, iff_false]
    fin_cases u <;> decide
  have hempty : s₁.coloring.conflictSet = ∅ := by
    ext v
    simp only [PartialColoring.mem_conflictSet, Set.mem_empty_iff_false, iff_false]
    fin_cases v <;> decide
  refine ⟨hscore, hempty, s₁.coloring.toColoring hempty, fun v ↦ ?_⟩
  exact (s₁.coloring.some_toColoring hempty v).symm

end ConcreteWitness

end Papers.arxiv_2303_09632
