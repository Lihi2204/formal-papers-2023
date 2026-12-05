module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuo Wu, Jun Yan, "Distribution of colours
   in rainbow H-free colourings", arXiv:2309.05606, https://arxiv.org/abs/2309.05606v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GallaiDecomposition
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standard and Simple Coloring Machine for Complete Graphs

This module formalizes the stepwise standard and simple edge-coloring machine for complete graphs
`K_n` on `Fin n` with `k` colors, together with its structural invariants and existence lemmas:

1. **Stepwise coloring states and transitions**: `ColoringState`, `StandardStep`, `SimpleStep`,
   `StepReachableOn`, `StepReachable`, `SimpleStepReachable`, `IsStandardColoring`, and
   `IsSimpleColoring`, together with part preservation and quota-conservation invariants.
2. **Rainbow cycle-freeness and degeneracy barrier**: every standard coloring of `K_n` is rainbow
   cycle-free (`isRainbowCycleFree_of_isStandardColoring`) and rainbow `H`-free for every finite
   graph `H` of degeneracy at least `2` (`isRainbowFree_of_isStandardColoring`).
3. **Cushion relation and stepwise reduction lemmas**: `sum_card_parts_choose_two_eq`,
   `ColoringState.cushion`, `exists_simpleStep_of_two_mul_le`, `exists_simpleSteps_reduce_to`,
   `exists_simpleSteps_of_cushion`, `exists_consecutive_standardStepsOn`,
   `exists_consecutive_standardSteps`, and `cr_strict_ineq_counterexample`.

## Main declarations

- `Papers.arxiv_2309_05606.ColoringState`, `Papers.arxiv_2309_05606.StandardStep`,
  `Papers.arxiv_2309_05606.SimpleStep`, `Papers.arxiv_2309_05606.StepReachableOn`,
  `Papers.arxiv_2309_05606.IsStandardColoring`, `Papers.arxiv_2309_05606.IsSimpleColoring`
- `Papers.arxiv_2309_05606.isRainbowCycleFree_of_isStandardColoring`,
  `Papers.arxiv_2309_05606.isRainbowFree_of_isStandardColoring`,
  `Papers.arxiv_2309_05606.sum_card_parts_choose_two_eq`,
  `Papers.arxiv_2309_05606.exists_simpleStep_of_two_mul_le`,
  `Papers.arxiv_2309_05606.exists_simpleSteps_of_cushion`,
  `Papers.arxiv_2309_05606.exists_consecutive_standardSteps`,
  `Papers.arxiv_2309_05606.cr_strict_ineq_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2309.05606v1`, Section 4 `\label{upper}`),
  under standard Lean axioms: `\label{standardhfree}`, `\label{cr}`.

## Formalization Notes

- `\label{cr}` requires `(m + 1) * t ≤ n` when `∑ e_i` is unbounded above
  (`cr_strict_ineq_counterexample`).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2309_05606

/-! ### 1. Coloring States, Steps, and Reachability -/

/-- State of the stepwise edge-coloring process on the complete graph `K_n` using `k` colors,
recording the current vertex partition, remaining edge quotas `rem`, partial edge coloring
`edgeColor`, and the invariant that an edge is colored if and only if its endpoints lie in
distinct parts of `partition`. -/
@[ext]
structure ColoringState (n k : ℕ) where
  /-- Current partition of the vertex set `Fin n` into uncolored complete subgraphs. -/
  partition : Finpartition (Finset.univ : Finset (Fin n))
  /-- Remaining number of edges to be assigned each color `i : Fin k`. -/
  rem : Fin k → ℕ
  /-- Partial assignment of colors to edges of `K_n`. -/
  edgeColor : (⊤ : SimpleGraph (Fin n)).edgeSet → Option (Fin k)
  /-- An edge has been assigned a color if and only if its endpoints lie in distinct parts. -/
  isSome_iff_part_ne : ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
    (edgeColor e).isSome ↔ ∃ u v : Fin n, s(u, v) = e.1 ∧ partition.part u ≠ partition.part v

/-- Initial coloring state on `n` vertices with color quota sequence `e : Fin k → ℕ` and no
colored edges. -/
def ColoringState.init (n k : ℕ) (e : Fin k → ℕ) : ColoringState n k where
  partition := if n = 0 then ⊥ else ⊤
  rem := e
  edgeColor := fun _ ↦ none
  isSome_iff_part_ne := by
    intro ⟨x, hx⟩
    induction x using Sym2.inductionOn with
    | _ a b =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro u v _
      by_cases hn : n = 0
      · subst hn; exact Fin.elim0 u
      · simp only [hn, ↓reduceIte]
        have hne : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
          rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
          exact ⟨u, Finset.mem_univ u⟩
        have htop_eq : (⊤ : Finpartition (Finset.univ : Finset (Fin n))) =
            Finpartition.indiscrete hne := by
          refine le_antisymm ?_ le_top
          intro b hb
          exact ⟨Finset.univ, Finset.mem_singleton_self _, Finpartition.le _ hb⟩
        have huniv : (Finset.univ : Finset (Fin n)) ∈
            (⊤ : Finpartition (Finset.univ : Finset (Fin n))).parts := by
          rw [htop_eq]
          simp
        rw [Finpartition.part_eq_of_mem _ huniv (Finset.mem_univ u),
          Finpartition.part_eq_of_mem _ huniv (Finset.mem_univ v)]
        simp

@[simp]
theorem ColoringState.init_rem (n k : ℕ) (e : Fin k → ℕ) :
    (ColoringState.init n k e).rem = e := rfl

@[simp]
theorem ColoringState.init_edgeColor (n k : ℕ) (e : Fin k → ℕ) :
    (ColoringState.init n k e).edgeColor = fun _ ↦ none := rfl

@[simp]
theorem ColoringState.init_partition_eq_top (n k : ℕ) (e : Fin k → ℕ) :
    (ColoringState.init n k e).partition = ⊤ := by
  dsimp [ColoringState.init]
  split_ifs with hn
  · subst hn
    have hbot : (Finset.univ : Finset (Fin 0)) = ⊥ := rfl
    rw [hbot]
    exact Subsingleton.elim _ _
  · rfl

theorem ColoringState.init_parts_of_pos {n : ℕ} (hn : 0 < n) (k : ℕ) (e : Fin k → ℕ) :
    (ColoringState.init n k e).partition.parts = {Finset.univ} := by
  rw [ColoringState.init_partition_eq_top]
  have hne : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
    rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have htop_eq : (⊤ : Finpartition (Finset.univ : Finset (Fin n))) =
      Finpartition.indiscrete hne := by
    refine le_antisymm ?_ le_top
    intro b hb
    exact ⟨Finset.univ, Finset.mem_singleton_self _, Finpartition.le _ hb⟩
  rw [htop_eq]
  rfl

/-- A standard coloring step from `s` to `s'` splits a part `A ∈ s.partition.parts` into two
nonempty disjoint parts `A₁` and `A₂` with `1 ≤ A₁.card ≤ A.card / 2` and colors all edges
between `A₁` and `A₂` with color `i`, deducting `A₁.card * A₂.card` from `s.rem i`. -/
def StandardStep {n k : ℕ} (s s' : ColoringState n k) (A A₁ A₂ : Finset (Fin n))
    (i : Fin k) : Prop :=
  A ∈ s.partition.parts ∧
  Disjoint A₁ A₂ ∧
  A₁ ∪ A₂ = A ∧
  1 ≤ A₁.card ∧
  A₁.card ≤ A.card / 2 ∧
  A₁.card * A₂.card ≤ s.rem i ∧
  s'.partition.parts = insert A₁ (insert A₂ (s.partition.parts.erase A)) ∧
  s'.rem = Function.update s.rem i (s.rem i - A₁.card * A₂.card) ∧
  (∀ e, (s.edgeColor e).isSome → s'.edgeColor e = s.edgeColor e) ∧
  (∀ u ∈ A₁, ∀ v ∈ A₂, ∀ huv : u ≠ v, s'.edgeColor ⟨s(u, v), huv⟩ = some i)

/-- A simple coloring step is a standard coloring step in which the split-off part `A₁` is a
singleton (`A₁.card = 1`). -/
def SimpleStep {n k : ℕ} (s s' : ColoringState n k) (A A₁ A₂ : Finset (Fin n))
    (i : Fin k) : Prop :=
  StandardStep s s' A A₁ A₂ i ∧ A₁.card = 1

/-- Reflexive-transitive closure of standard coloring steps restricted to splitting parts inside
`S`, using colors in `allowedColors`, and with split-off size bounded by `maxSize`. -/
inductive StepReachableOn {n k : ℕ} (S : Finset (Fin n)) (allowedColors : Finset (Fin k))
    (maxSize : Option ℕ) : ColoringState n k → ColoringState n k → Prop
  | refl (s : ColoringState n k) : StepReachableOn S allowedColors maxSize s s
  | tail {s₁ s₂ s₃ : ColoringState n k} {A A₁ A₂ : Finset (Fin n)} {i : Fin k} :
      StepReachableOn S allowedColors maxSize s₁ s₂ →
      StandardStep s₂ s₃ A A₁ A₂ i →
      A ⊆ S →
      i ∈ allowedColors →
      (∀ M, maxSize = some M → A₁.card ≤ M) →
      StepReachableOn S allowedColors maxSize s₁ s₃

/-- Unrestricted reachability via standard coloring steps. -/
def StepReachable {n k : ℕ} : ColoringState n k → ColoringState n k → Prop :=
  StepReachableOn Finset.univ Finset.univ none

/-- Unrestricted reachability via simple coloring steps. -/
def SimpleStepReachable {n k : ℕ} : ColoringState n k → ColoringState n k → Prop :=
  StepReachableOn Finset.univ Finset.univ (some 1)

/-- A coloring state is complete when every part of its vertex partition has size `1`. -/
def ColoringState.IsComplete {n k : ℕ} (s : ColoringState n k) : Prop :=
  ∀ B ∈ s.partition.parts, B.card = 1

/-- Extract a total edge labeling of `K_n` from a complete coloring state. -/
def ColoringState.toTopEdgeLabeling {n k : ℕ} (s : ColoringState n k) (hs : s.IsComplete) :
    SimpleGraph.TopEdgeLabeling (Fin n) (Fin k) :=
  fun e ↦ Option.get (s.edgeColor e) (by
    rcases e with ⟨x, hx⟩
    induction x using Sym2.inductionOn with
    | _ u v =>
      rw [s.isSome_iff_part_ne]
      refine ⟨u, v, rfl, fun heq ↦ hx ?_⟩
      have hmem : u ∈ s.partition.part u := s.partition.mem_part (Finset.mem_univ u)
      have hvmem : v ∈ s.partition.part u := heq ▸ s.partition.mem_part (Finset.mem_univ v)
      have hcard : (s.partition.part u).card = 1 :=
        hs _ (s.partition.part_mem.mpr (Finset.mem_univ u))
      exact Finset.card_le_one.mp hcard.le u hmem v hvmem)

@[simp]
theorem ColoringState.some_toTopEdgeLabeling {n k : ℕ} (s : ColoringState n k)
    (hs : s.IsComplete) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    some (s.toTopEdgeLabeling hs e) = s.edgeColor e :=
  Option.some_get _

theorem ColoringState.toTopEdgeLabeling_eq_iff {n k : ℕ} (s : ColoringState n k)
    (hs : s.IsComplete) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) (j : Fin k) :
    s.toTopEdgeLabeling hs e = j ↔ s.edgeColor e = some j := by
  constructor
  · intro h; rw [← h, s.some_toTopEdgeLabeling]
  · intro h; exact Option.some.inj ((s.some_toTopEdgeLabeling hs e).trans h)

/-- An edge labeling `c` of `K_n` is a standard coloring with respect to `e : Fin k → ℕ` if it
arises from a complete coloring state reachable from `ColoringState.init n k e`. -/
def IsStandardColoring {n k : ℕ} (c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k))
    (e : Fin k → ℕ) : Prop :=
  ∃ (s : ColoringState n k) (hs : s.IsComplete),
    StepReachable (ColoringState.init n k e) s ∧ s.toTopEdgeLabeling hs = c

/-- An edge labeling `c` of `K_n` is a simple coloring with respect to `e : Fin k → ℕ` if it
arises from a complete coloring state reachable from `ColoringState.init n k e` via simple
steps. -/
def IsSimpleColoring {n k : ℕ} (c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k))
    (e : Fin k → ℕ) : Prop :=
  ∃ (s : ColoringState n k) (hs : s.IsComplete),
    SimpleStepReachable (ColoringState.init n k e) s ∧ s.toTopEdgeLabeling hs = c

/-! ### 2. Step Construction, Transport, and Conservation Invariants -/

/-- Given a valid split `A = A₁ ∪ A₂` of a part `A ∈ s.partition.parts` and sufficient remaining
quota `A₁.card * A₂.card ≤ s.rem i`, there exists a successor state `s'` satisfying
`StandardStep s s' A A₁ A₂ i`. -/
theorem StandardStep.exists_next {n k : ℕ} (s : ColoringState n k) (A A₁ A₂ : Finset (Fin n))
    (i : Fin k) (hA : A ∈ s.partition.parts) (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A)
    (h1 : 1 ≤ A₁.card) (h2 : A₁.card ≤ A.card / 2) (hrem : A₁.card * A₂.card ≤ s.rem i) :
    ∃ s' : ColoringState n k, StandardStep s s' A A₁ A₂ i := by
  classical
  have hA_card : A.card = A₁.card + A₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h2_mul : 2 * A₁.card ≤ A.card := by
    have := Nat.mul_le_mul_left 2 h2
    omega
  have hA2_pos : 1 ≤ A₂.card := by omega
  have hA1_ne : A₁ ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
  have hA2_ne : A₂ ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
  have hA1_sub : A₁ ⊆ A := hunion ▸ Finset.subset_union_left
  have hA2_sub : A₂ ⊆ A := hunion ▸ Finset.subset_union_right
  have hdisj_erase : Disjoint A ((s.partition.parts.erase A).sup id) :=
    s.partition.supIndep (Finset.erase_subset _ _) hA (Finset.notMem_erase A _)
  let part' : Finpartition (Finset.univ : Finset (Fin n)) :=
    { parts := insert A₁ (insert A₂ (s.partition.parts.erase A))
      supIndep := by
        refine ((s.partition.supIndep.subset (Finset.erase_subset _ _)).insert
          (hdisj_erase.mono_left hA2_sub)).insert ?_
        rw [Finset.sup_insert, id_eq]
        exact disjoint_sup_right.mpr ⟨hdisj, hdisj_erase.mono_left hA1_sub⟩
      sup_parts := by
        rw [Finset.sup_insert, Finset.sup_insert, id_eq, id_eq, ← sup_assoc, hunion]
        have hsup : (insert A (s.partition.parts.erase A)).sup id =
            A ⊔ (s.partition.parts.erase A).sup id := Finset.sup_insert
        rw [← hsup, Finset.insert_erase hA, s.partition.sup_parts]
      bot_notMem := by
        rw [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase]
        rintro (rfl | rfl | ⟨_, hmem⟩)
        · exact hA1_ne rfl
        · exact hA2_ne rfl
        · exact s.partition.ne_empty hmem rfl }
  let cross : Finset (Sym2 (Fin n)) := (A₁ ×ˢ A₂).image fun p ↦ s(p.1, p.2)
  have mem_cross : ∀ x y : Fin n,
      s(x, y) ∈ cross ↔ (x ∈ A₁ ∧ y ∈ A₂) ∨ (y ∈ A₁ ∧ x ∈ A₂) := by
    intro x y
    simp only [cross, Finset.mem_image, Finset.mem_product, Sym2.eq_iff]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
    · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
      · exact ⟨(x, y), ⟨hx, hy⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(y, x), ⟨hy, hx⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hA1_mem : A₁ ∈ part'.parts := Finset.mem_insert_self _ _
  have hA2_mem : A₂ ∈ part'.parts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hpart'_not_mem : ∀ x : Fin n, x ∉ A → part'.part x = s.partition.part x := by
    intro x hxA
    have hx_part : s.partition.part x ∈ s.partition.parts :=
      s.partition.part_mem.mpr (Finset.mem_univ x)
    have hne : s.partition.part x ≠ A := fun heq ↦
      hxA (heq ▸ s.partition.mem_part (Finset.mem_univ x))
    have hmem' : s.partition.part x ∈ part'.parts :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hx_part⟩))
    exact part'.part_eq_of_mem hmem' (s.partition.mem_part (Finset.mem_univ x))
  have hpart'_mem_A : ∀ x : Fin n, x ∈ A → part'.part x ⊆ A := by
    intro x hxA
    rcases Finset.mem_union.mp (hunion ▸ hxA) with hx1 | hx2
    · rw [part'.part_eq_of_mem hA1_mem hx1]; exact hA1_sub
    · rw [part'.part_eq_of_mem hA2_mem hx2]; exact hA2_sub
  let ec' : (⊤ : SimpleGraph (Fin n)).edgeSet → Option (Fin k) := fun e ↦
    if (s.edgeColor e).isSome then s.edgeColor e
    else if e.1 ∈ cross then some i else none
  have hsome_cross : ∀ x y : Fin n, (x ∈ A₁ ∧ y ∈ A₂) ∨ (y ∈ A₁ ∧ x ∈ A₂) →
      ∀ hxy : x ≠ y, (s.edgeColor ⟨s(x, y), hxy⟩).isSome = false := by
    intro x y hxy_cross hxy
    cases h : (s.edgeColor ⟨s(x, y), hxy⟩).isSome
    · rfl
    · exfalso
      obtain ⟨u, v, huv, hne⟩ := (s.isSome_iff_part_ne ⟨s(x, y), hxy⟩).mp h
      have hxA : x ∈ A := by
        rcases hxy_cross with ⟨hx, _⟩ | ⟨_, hx⟩ <;> [exact hA1_sub hx; exact hA2_sub hx]
      have hyA : y ∈ A := by
        rcases hxy_cross with ⟨_, hy⟩ | ⟨hy, _⟩ <;> [exact hA2_sub hy; exact hA1_sub hy]
      have hpx : s.partition.part x = A := s.partition.part_eq_of_mem hA hxA
      have hpy : s.partition.part y = A := s.partition.part_eq_of_mem hA hyA
      rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (hpx.trans hpy.symm)
      · exact hne (hpy.trans hpx.symm)
  let s' : ColoringState n k :=
    { partition := part'
      rem := Function.update s.rem i (s.rem i - A₁.card * A₂.card)
      edgeColor := ec'
      isSome_iff_part_ne := by
        intro ⟨z, hz⟩
        induction z using Sym2.inductionOn with
        | _ x y =>
          have hrhs : (∃ u v : Fin n, s(u, v) = s(x, y) ∧ part'.part u ≠ part'.part v) ↔
              part'.part x ≠ part'.part y := by
            constructor
            · rintro ⟨u, v, huv, hne⟩ heq
              rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hne heq
              · exact hne heq.symm
            · intro hne; exact ⟨x, y, rfl, hne⟩
          rw [hrhs]
          have hlhs : (ec' ⟨s(x, y), hz⟩).isSome ↔
              (s.edgeColor ⟨s(x, y), hz⟩).isSome = true ∨ s(x, y) ∈ cross := by
            dsimp [ec']
            split_ifs with h1 h2 <;> simp [h1, h2]
          rw [hlhs]
          by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
          · have hs_false : (s.edgeColor ⟨s(x, y), hz⟩).isSome = false := by
              cases h : (s.edgeColor ⟨s(x, y), hz⟩).isSome
              · rfl
              · exfalso
                obtain ⟨u, v, huv, hne⟩ := (s.isSome_iff_part_ne ⟨s(x, y), hz⟩).mp h
                have hpx := s.partition.part_eq_of_mem hA hx
                have hpy := s.partition.part_eq_of_mem hA hy
                rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hne (hpx.trans hpy.symm)
                · exact hne (hpy.trans hpx.symm)
            rw [hs_false, mem_cross]
            simp only [Bool.false_eq_true, false_or]
            have hA12_ne : A₁ ≠ A₂ := fun heq ↦
              hA1_ne (Finset.eq_empty_of_forall_notMem fun z hz1 ↦
                Finset.disjoint_left.mp hdisj hz1 (heq ▸ hz1))
            rcases Finset.mem_union.mp (hunion ▸ hx) with hx1 | hx2 <;>
              rcases Finset.mem_union.mp (hunion ▸ hy) with hy1 | hy2
            · rw [part'.part_eq_of_mem hA1_mem hx1, part'.part_eq_of_mem hA1_mem hy1]
              exact ⟨fun h ↦ (h.elim (fun h' ↦ Finset.disjoint_left.mp hdisj hy1 h'.2)
                (fun h' ↦ Finset.disjoint_left.mp hdisj hx1 h'.2)).elim,
                fun h ↦ (h rfl).elim⟩
            · rw [part'.part_eq_of_mem hA1_mem hx1, part'.part_eq_of_mem hA2_mem hy2]
              exact ⟨fun _ ↦ hA12_ne, fun _ ↦ Or.inl ⟨hx1, hy2⟩⟩
            · rw [part'.part_eq_of_mem hA2_mem hx2, part'.part_eq_of_mem hA1_mem hy1]
              exact ⟨fun _ ↦ hA12_ne.symm, fun _ ↦ Or.inr ⟨hy1, hx2⟩⟩
            · rw [part'.part_eq_of_mem hA2_mem hx2, part'.part_eq_of_mem hA2_mem hy2]
              exact ⟨fun h ↦ (h.elim (fun h' ↦ Finset.disjoint_left.mp hdisj h'.1 hx2)
                (fun h' ↦ Finset.disjoint_left.mp hdisj h'.1 hy2)).elim,
                fun h ↦ (h rfl).elim⟩
          · have hs_true : (s.edgeColor ⟨s(x, y), hz⟩).isSome = true := by
              rw [s.isSome_iff_part_ne]
              refine ⟨x, y, rfl, fun heq ↦ hy ?_⟩
              rw [s.partition.part_eq_of_mem hA hx] at heq
              exact heq ▸ s.partition.mem_part (Finset.mem_univ y)
            have hp_ne : part'.part x ≠ part'.part y := by
              intro heq
              apply hy
              rw [hpart'_not_mem y hy] at heq
              exact hpart'_mem_A x hx (heq ▸ s.partition.mem_part (Finset.mem_univ y))
            simp [hs_true, hp_ne]
          · have hs_true : (s.edgeColor ⟨s(x, y), hz⟩).isSome = true := by
              rw [s.isSome_iff_part_ne]
              refine ⟨x, y, rfl, fun heq ↦ hx ?_⟩
              rw [s.partition.part_eq_of_mem hA hy] at heq
              exact heq ▸ s.partition.mem_part (Finset.mem_univ x)
            have hp_ne : part'.part x ≠ part'.part y := by
              intro heq
              apply hx
              rw [hpart'_not_mem x hx] at heq
              exact hpart'_mem_A y hy (heq.symm ▸ s.partition.mem_part (Finset.mem_univ x))
            simp [hs_true, hp_ne]
          · have hnot_cross : s(x, y) ∉ cross := by
              rw [mem_cross]
              rintro (⟨hx1, _⟩ | ⟨_, hx2⟩) <;> [exact hx (hA1_sub hx1); exact hx (hA2_sub hx2)]
            simp only [hnot_cross, or_false]
            rw [s.isSome_iff_part_ne, hpart'_not_mem x hx, hpart'_not_mem y hy]
            constructor
            · rintro ⟨u, v, huv, hne⟩ heq
              rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hne heq
              · exact hne heq.symm
            · intro hne; exact ⟨x, y, rfl, hne⟩ }
  refine ⟨s', hA, hdisj, hunion, h1, h2, hrem, rfl, rfl, ?_, ?_⟩
  · intro e he
    dsimp [s', ec']
    split_ifs
    rfl
  · intro u hu v hv huv
    dsimp [s', ec']
    have hnot : ¬ (s.edgeColor ⟨s(u, v), huv⟩).isSome = true := by
      rw [hsome_cross u v (Or.inl ⟨hu, hv⟩) huv]
      decide
    have hmem : s(u, v) ∈ cross := (mem_cross u v).mpr (Or.inl ⟨hu, hv⟩)
    split_ifs
    rfl

/-- Monotonicity of `StepReachableOn` under enlarging `S`, `allowedColors`, or loosening
`maxSize`. -/
theorem StepReachableOn.mono {n k : ℕ} {S₁ S₂ : Finset (Fin n)}
    {C₁ C₂ : Finset (Fin k)} {M₁ M₂ : Option ℕ} {s s' : ColoringState n k}
    (hS : S₁ ⊆ S₂) (hC : C₁ ⊆ C₂)
    (hM : ∀ m₂, M₂ = some m₂ → ∃ m₁, M₁ = some m₁ ∧ m₁ ≤ m₂)
    (h : StepReachableOn S₁ C₁ M₁ s s') :
    StepReachableOn S₂ C₂ M₂ s s' := by
  induction h with
  | refl => exact StepReachableOn.refl s
  | tail _ hstep hAS hiC hmax ih =>
    refine StepReachableOn.tail ih hstep (hAS.trans hS) (hC hiC) fun m₂ hm₂ ↦ ?_
    obtain ⟨m₁, hm₁, hmle⟩ := hM m₂ hm₂
    exact (hmax m₁ hm₁).trans hmle

/-- Transitivity of `StepReachableOn`. -/
theorem StepReachableOn.trans {n k : ℕ} {S : Finset (Fin n)} {C : Finset (Fin k)}
    {M : Option ℕ} {s₁ s₂ s₃ : ColoringState n k}
    (h₁₂ : StepReachableOn S C M s₁ s₂) (h₂₃ : StepReachableOn S C M s₂ s₃) :
    StepReachableOn S C M s₁ s₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | tail _ hstep hAS hiC hmax ih =>
    exact StepReachableOn.tail ih hstep hAS hiC hmax

/-- A single valid step induces `StepReachableOn`. -/
theorem StepReachableOn.single {n k : ℕ} {S : Finset (Fin n)} {C : Finset (Fin k)}
    {M : Option ℕ} {s s' : ColoringState n k} {A A₁ A₂ : Finset (Fin n)} {i : Fin k}
    (hstep : StandardStep s s' A A₁ A₂ i) (hAS : A ⊆ S) (hiC : i ∈ C)
    (hmax : ∀ m, M = some m → A₁.card ≤ m) :
    StepReachableOn S C M s s' :=
  StepReachableOn.tail (StepReachableOn.refl s) hstep hAS hiC hmax

/-- Any part of `s.partition` that is disjoint from `S` remains a part of `s'.partition`
along `StepReachableOn S C M s s'`. -/
theorem StepReachableOn.mem_parts_of_disjoint {n k : ℕ} {S : Finset (Fin n)}
    {C : Finset (Fin k)} {M : Option ℕ} {s s' : ColoringState n k} {B : Finset (Fin n)}
    (h : StepReachableOn S C M s s') (hB : B ∈ s.partition.parts) (hdisj : Disjoint B S) :
    B ∈ s'.partition.parts := by
  induction h with
  | refl => exact hB
  | tail _ hstep hAS _ _ ih =>
    rcases hstep with ⟨hA, _, _, hA1_pos, _, _, hparts, _, _, _⟩
    rw [hparts]
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ih⟩))
    rintro rfl
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    exact Finset.disjoint_left.mp hdisj hx (hAS hx)

/-- Every part of `s'.partition` reached via `StepReachableOn S C M s s'` was either already a
part of `s.partition` or is a subset of `S`. -/
theorem StepReachableOn.mem_parts_or_subset {n k : ℕ} {S : Finset (Fin n)}
    {C : Finset (Fin k)} {M : Option ℕ} {s s' : ColoringState n k} {B' : Finset (Fin n)}
    (h : StepReachableOn S C M s s') (hB' : B' ∈ s'.partition.parts) :
    B' ∈ s.partition.parts ∨ B' ⊆ S := by
  induction h with
  | refl => exact Or.inl hB'
  | tail _ hstep hAS _ _ ih =>
    rcases hstep with ⟨_, _, hunion, _, _, _, hparts, _, _, _⟩
    rw [hparts] at hB'
    rcases Finset.mem_insert.mp hB' with rfl | hB'
    · exact Or.inr ((hunion ▸ Finset.subset_union_left).trans hAS)
    · rcases Finset.mem_insert.mp hB' with rfl | hB'
      · exact Or.inr ((hunion ▸ Finset.subset_union_right).trans hAS)
      · exact ih (Finset.mem_of_mem_erase hB')

/-- When `A ∈ s.partition.parts` and `StepReachableOn A C M s s'`, every part
`B' ∈ s'.partition.parts` is either a part of `s.partition` disjoint from `A`, or a subset
of `A`. -/
theorem StepReachableOn.mem_parts_and_disjoint_or_subset {n k : ℕ} {A : Finset (Fin n)}
    {C : Finset (Fin k)} {M : Option ℕ} {s s' : ColoringState n k} {B' : Finset (Fin n)}
    (hA : A ∈ s.partition.parts) (h : StepReachableOn A C M s s')
    (hB' : B' ∈ s'.partition.parts) :
    (B' ∈ s.partition.parts ∧ Disjoint B' A) ∨ B' ⊆ A := by
  by_cases hsub : B' ⊆ A
  · exact Or.inr hsub
  · rcases h.mem_parts_or_subset hB' with hmem | hsub'
    · exact Or.inl ⟨hmem, s.partition.disjoint hmem hA fun heq ↦ hsub (heq ▸ Subset.rfl)⟩
    · exact (hsub hsub').elim

private lemma standardStep_edgeColor_cases {n k : ℕ} {s s' : ColoringState n k}
    {A A₁ A₂ : Finset (Fin n)} {i : Fin k} (hstep : StandardStep s s' A A₁ A₂ i) :
    ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
      (¬ (s.edgeColor e).isSome) →
      (¬ ∃ u ∈ A₁, ∃ v ∈ A₂, s(u, v) = e.1) →
      s'.edgeColor e = none := by
  rcases hstep with ⟨hA, hdisj, hunion, _, _, _, hparts, _, _, _⟩
  intro ⟨z, hz⟩ hnotSome hnotCross
  induction z using Sym2.inductionOn with
  | _ x y =>
    cases h : s'.edgeColor ⟨s(x, y), hz⟩
    · rfl
    · exfalso
      have hsome' : (s'.edgeColor ⟨s(x, y), hz⟩).isSome := by simp [h]
      obtain ⟨u, v, huv, hne'⟩ := (s'.isSome_iff_part_ne ⟨s(x, y), hz⟩).mp hsome'
      have hpart_eq : s.partition.part x = s.partition.part y := by
        by_contra hne
        exact hnotSome ((s.isSome_iff_part_ne ⟨s(x, y), hz⟩).mpr ⟨x, y, rfl, hne⟩)
      have hpart'_eq : s'.partition.part x = s'.partition.part y := by
        by_cases hxA : x ∈ A
        · have hyA : y ∈ A := by
            rw [s.partition.part_eq_of_mem hA hxA] at hpart_eq
            exact hpart_eq ▸ s.partition.mem_part (Finset.mem_univ y)
          have hA1_mem : A₁ ∈ s'.partition.parts := by rw [hparts]; simp
          have hA2_mem : A₂ ∈ s'.partition.parts := by rw [hparts]; simp
          rcases Finset.mem_union.mp (hunion ▸ hxA) with hx1 | hx2 <;>
            rcases Finset.mem_union.mp (hunion ▸ hyA) with hy1 | hy2
          · rw [s'.partition.part_eq_of_mem hA1_mem hx1, s'.partition.part_eq_of_mem hA1_mem hy1]
          · exact (hnotCross ⟨x, hx1, y, hy2, rfl⟩).elim
          · exact (hnotCross ⟨y, hy1, x, hx2, Sym2.eq_swap⟩).elim
          · rw [s'.partition.part_eq_of_mem hA2_mem hx2, s'.partition.part_eq_of_mem hA2_mem hy2]
        · have hpx_mem : s.partition.part x ∈ s.partition.parts :=
            s.partition.part_mem.mpr (Finset.mem_univ x)
          have hpx_ne : s.partition.part x ≠ A := fun heq ↦
            hxA (heq ▸ s.partition.mem_part (Finset.mem_univ x))
          have hpx_mem' : s.partition.part x ∈ s'.partition.parts := by
            rw [hparts]
            exact Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpx_ne, hpx_mem⟩))
          rw [s'.partition.part_eq_of_mem hpx_mem' (s.partition.mem_part (Finset.mem_univ x))]
          rw [s'.partition.part_eq_of_mem hpx_mem'
            (hpart_eq ▸ s.partition.mem_part (Finset.mem_univ y))]
      rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne' hpart'_eq
      · exact hne' hpart'_eq.symm

private lemma standardStep_filter_card_add_rem {n k : ℕ} {s s' : ColoringState n k}
    {A A₁ A₂ : Finset (Fin n)} {i : Fin k} (hstep : StandardStep s s' A A₁ A₂ i) (j : Fin k) :
    (Finset.univ.filter fun edge ↦ s'.edgeColor edge = some j).card + s'.rem j =
      (Finset.univ.filter fun edge ↦ s.edgeColor edge = some j).card + s.rem j := by
  classical
  have hnone := standardStep_edgeColor_cases hstep
  rcases hstep with ⟨hA, hdisj, hunion, _, _, hrem_le, _, hrem_eq, hpres, hnew⟩
  let E_old := Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
    s.edgeColor edge = some j
  let E_new := Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
    s'.edgeColor edge = some j
  have hcross_notSome : ∀ u ∈ A₁, ∀ v ∈ A₂, ∀ huv : u ≠ v,
      ¬ (s.edgeColor ⟨s(u, v), huv⟩).isSome := by
    intro u hu v hv huv hsome
    obtain ⟨x, y, hxy, hne⟩ := (s.isSome_iff_part_ne ⟨s(u, v), huv⟩).mp hsome
    have huA : u ∈ A := hunion ▸ Finset.mem_union_left A₂ hu
    have hvA : v ∈ A := hunion ▸ Finset.mem_union_right A₁ hv
    have hpu := s.partition.part_eq_of_mem hA huA
    have hpv := s.partition.part_eq_of_mem hA hvA
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (hpu.trans hpv.symm)
    · exact hne (hpv.trans hpu.symm)
  by_cases hji : j = i
  · subst hji
    let f : A₁ × A₂ → (⊤ : SimpleGraph (Fin n)).edgeSet := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦
      ⟨s(u, v), fun heq : u = v ↦ Finset.disjoint_left.mp hdisj hu (heq ▸ hv)⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ heq
      have heq1 : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp heq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (Finset.disjoint_left.mp hdisj hu₁ hv₂).elim
    let E_step : Finset (⊤ : SimpleGraph (Fin n)).edgeSet := Finset.univ.image f
    have hE_step_card : E_step.card = A₁.card * A₂.card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_coe]
    have hE_union : E_new = E_old ∪ E_step := by
      ext e
      simp only [E_new, E_old, E_step, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, Prod.exists, Subtype.exists]
      constructor
      · intro he'
        by_cases hsome : (s.edgeColor e).isSome
        · exact Or.inl ((hpres e hsome).symm.trans he')
        · refine Or.inr ?_
          by_contra hnotCross
          have hcross' : ¬ ∃ u ∈ A₁, ∃ v ∈ A₂, s(u, v) = e.1 := by
            rintro ⟨u, hu, v, hv, huv⟩
            exact hnotCross ⟨u, hu, v, hv, Subtype.ext huv⟩
          rw [hnone e hsome hcross'] at he'
          simp at he'
      · rintro (he | ⟨u, hu, v, hv, rfl⟩)
        · exact (hpres e (by simp [he])).trans he
        · exact hnew u hu v hv _
    have hE_disj : Disjoint E_old E_step := by
      rw [Finset.disjoint_left]
      rintro e he_old he_step
      simp only [E_step, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
        Subtype.exists] at he_step
      obtain ⟨u, hu, v, hv, rfl⟩ := he_step
      simp only [E_old, Finset.mem_filter, Finset.mem_univ, true_and] at he_old
      dsimp [f] at he_old
      exact hcross_notSome u hu v hv (fun heq : u = v ↦ Finset.disjoint_left.mp hdisj hu (heq ▸ hv))
        (by simp [he_old])
    change E_new.card + s'.rem j = E_old.card + s.rem j
    rw [hE_union, Finset.card_union_of_disjoint hE_disj, hE_step_card, hrem_eq,
      Function.update_self]
    omega
  · have hE_eq : E_new = E_old := by
      ext e
      simp only [E_new, E_old, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro he'
        by_cases hsome : (s.edgeColor e).isSome
        · exact (hpres e hsome).symm.trans he'
        · by_cases hcross : ∃ u ∈ A₁, ∃ v ∈ A₂, s(u, v) = e.1
          · obtain ⟨u, hu, v, hv, huv⟩ := hcross
            have huv_ne : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdisj hu (heq ▸ hv)
            have he_sub : e = (⟨s(u, v), huv_ne⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) :=
              Subtype.ext huv.symm
            rw [he_sub, hnew u hu v hv huv_ne] at he'
            exact (hji (Option.some.inj he').symm).elim
          · rw [hnone e hsome hcross] at he'
            simp at he'
      · intro he
        exact (hpres e (by simp [he])).trans he
    change E_new.card + s'.rem j = E_old.card + s.rem j
    rw [hE_eq, hrem_eq, Function.update_of_ne hji]

/-- Across any `StepReachableOn` sequence, the number of edges colored `j` plus the remaining
quota `rem j` is invariant for every color `j : Fin k`. -/
theorem StepReachableOn.filter_card_add_rem {n k : ℕ} {S : Finset (Fin n)}
    {C : Finset (Fin k)} {M : Option ℕ} {s s' : ColoringState n k}
    (h : StepReachableOn S C M s s') (j : Fin k) :
    (Finset.univ.filter fun edge ↦ s'.edgeColor edge = some j).card + s'.rem j =
      (Finset.univ.filter fun edge ↦ s.edgeColor edge = some j).card + s.rem j := by
  induction h with
  | refl => rfl
  | tail _ hstep _ _ _ ih =>
    exact (standardStep_filter_card_add_rem hstep j).trans ih

/-- On any complete coloring state reachable from `ColoringState.init n k e`, the number of
edges assigned color `j` plus `s.rem j` equals `e j`. -/
theorem ColoringState.toTopEdgeLabeling_filter_card_add_rem {n k : ℕ} {e : Fin k → ℕ}
    {s : ColoringState n k} (hs : s.IsComplete)
    (hreach : StepReachable (ColoringState.init n k e) s) (j : Fin k) :
    (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id (Fin k) (s.toTopEdgeLabeling hs edge) = j).card + s.rem j = e j := by
  classical
  have hinv := hreach.filter_card_add_rem j
  simp only [ColoringState.init_edgeColor, ColoringState.init_rem, reduceCtorEq,
    Finset.filter_false, Finset.card_empty, zero_add] at hinv
  have hfilt : (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
      @id (Fin k) (s.toTopEdgeLabeling hs edge) = j) =
      (Finset.univ.filter fun edge ↦ s.edgeColor edge = some j) := by
    ext edge
    simp [s.toTopEdgeLabeling_eq_iff hs edge j]
  rw [hfilt]
  exact hinv

/-- On any complete coloring state reachable from `ColoringState.init n k e` with
`∑ j, e j = n.choose 2`, the number of edges assigned color `j` equals `e j`. -/
theorem ColoringState.toTopEdgeLabeling_filter_card {n k : ℕ} {e : Fin k → ℕ}
    {s : ColoringState n k} (hs : s.IsComplete)
    (hreach : StepReachable (ColoringState.init n k e) s)
    (hsum : ∑ j : Fin k, e j = n.choose 2) (j : Fin k) :
    (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id (Fin k) (s.toTopEdgeLabeling hs edge) = j).card = e j := by
  classical
  have hadd : ∀ i : Fin k,
      (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id (Fin k) (s.toTopEdgeLabeling hs edge) = i).card + s.rem i = e i :=
    s.toTopEdgeLabeling_filter_card_add_rem hs hreach
  have hsum_add :
      (∑ i : Fin k, (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id (Fin k) (s.toTopEdgeLabeling hs edge) = i).card) +
        ∑ i : Fin k, s.rem i = ∑ i : Fin k, e i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hadd i
  have hsum_edges :
      (∑ i : Fin k, (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id (Fin k) (s.toTopEdgeLabeling hs edge) = i).card) = n.choose 2 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k))
        fun i ↦ Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id (Fin k) (s.toTopEdgeLabeling hs edge) = i := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro edge h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    have hunion : ((Finset.univ : Finset (Fin k)).biUnion
        fun i ↦ Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id (Fin k) (s.toTopEdgeLabeling hs edge) = i) = Finset.univ := by
      ext edge
      simp
    rw [hunion, Finset.card_univ, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hrem_zero : s.rem j = 0 := by
    have hsum_rem : ∑ i : Fin k, s.rem i = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp hsum_rem j (Finset.mem_univ j)
  have hj := hadd j
  rw [hrem_zero, add_zero] at hj
  exact hj

/-! ### 3. Rainbow Cycle-Freeness and Degeneracy Barrier -/

private lemma exists_cross_edge_of_mem_left_right {n : ℕ} {A₁ A₂ : Finset (Fin n)}
    (hdisj : Disjoint A₁ A₂) {a b : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk a b)
    (hp : ∀ v ∈ p.support, v ∈ A₁ ∪ A₂) (ha : a ∈ A₁) (hb : b ∈ A₂) :
    ∃ u ∈ A₁, ∃ v ∈ A₂, s(u, v) ∈ p.edges := by
  induction p with
  | nil =>
    exact (Finset.disjoint_left.mp hdisj ha hb).elim
  | @cons a c b _ q ih =>
    have hc_mem : c ∈ A₁ ∪ A₂ :=
      hp c (List.mem_cons_of_mem a q.start_mem_support)
    rcases Finset.mem_union.mp hc_mem with hc1 | hc2
    · obtain ⟨u, hu, v, hv, he⟩ :=
        ih (fun v hv ↦ hp v (List.mem_cons_of_mem a hv)) hc1 hb
      exact ⟨u, hu, v, hv, List.mem_cons_of_mem _ he⟩
    · exact ⟨a, ha, c, hc2, List.mem_cons_self⟩

private lemma exists_cross_edge_of_mem_right_left {n : ℕ} {A₁ A₂ : Finset (Fin n)}
    (hdisj : Disjoint A₁ A₂) {a b : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk a b)
    (hp : ∀ v ∈ p.support, v ∈ A₁ ∪ A₂) (ha : a ∈ A₂) (hb : b ∈ A₁) :
    ∃ u ∈ A₁, ∃ v ∈ A₂, s(u, v) ∈ p.edges := by
  induction p with
  | nil =>
    exact (Finset.disjoint_left.mp hdisj hb ha).elim
  | @cons a c b _ q ih =>
    have hc_mem : c ∈ A₁ ∪ A₂ :=
      hp c (List.mem_cons_of_mem a q.start_mem_support)
    rcases Finset.mem_union.mp hc_mem with hc1 | hc2
    · refine ⟨c, hc1, a, ha, ?_⟩
      rw [Sym2.eq_swap]
      exact List.mem_cons_self
    · obtain ⟨u, hu, v, hv, he⟩ :=
        ih (fun v hv ↦ hp v (List.mem_cons_of_mem a hv)) hc2 hb
      exact ⟨u, hu, v, hv, List.mem_cons_of_mem _ he⟩

private lemma exists_two_cross_edges_of_cycle_left {n : ℕ} {u : Fin n}
    {w : (⊤ : SimpleGraph (Fin n)).Walk u u} (hw : w.IsCycle)
    {A₁ A₂ : Finset (Fin n)} (hdisj : Disjoint A₁ A₂)
    (hsub : ∀ v ∈ w.support, v ∈ A₁ ∪ A₂)
    (hu1 : u ∈ A₁) (hy : ∃ y ∈ w.support, y ∈ A₂) :
    ∃ e₁ e₂ : (⊤ : SimpleGraph (Fin n)).edgeSet,
      e₁ ≠ e₂ ∧ e₁.1 ∈ w.edges ∧ e₂.1 ∈ w.edges ∧
      (∃ u₁ ∈ A₁, ∃ v₁ ∈ A₂, s(u₁, v₁) = e₁.1) ∧
      (∃ u₂ ∈ A₁, ∃ v₂ ∈ A₂, s(u₂, v₂) = e₂.1) := by
  obtain ⟨y, hy_supp, hy2⟩ := hy
  let p₁ := w.takeUntil y hy_supp
  let p₂ := w.dropUntil y hy_supp
  have hp₁_sub : ∀ v ∈ p₁.support, v ∈ A₁ ∪ A₂ := fun v hv ↦
    hsub v (w.support_takeUntil_subset_support hy_supp hv)
  have hp₂_sub : ∀ v ∈ p₂.support, v ∈ A₁ ∪ A₂ := fun v hv ↦
    hsub v (w.support_dropUntil_subset_support hy_supp hv)
  obtain ⟨u₁, hu₁, v₁, hv₁, he₁⟩ :=
    exists_cross_edge_of_mem_left_right hdisj p₁ hp₁_sub hu1 hy2
  obtain ⟨u₂, hu₂, v₂, hv₂, he₂⟩ :=
    exists_cross_edge_of_mem_right_left hdisj p₂ hp₂_sub hy2 hu1
  have hedges : w.edges = p₁.edges ++ p₂.edges := by
    have hspec : p₁.append p₂ = w := w.take_spec hy_supp
    rw [← hspec, SimpleGraph.Walk.edges_append]
  have hnodup : (p₁.edges ++ p₂.edges).Nodup := hedges ▸ hw.edges_nodup
  have hdisj_edges : p₁.edges.Disjoint p₂.edges := List.disjoint_of_nodup_append hnodup
  have huv₁ : (⊤ : SimpleGraph (Fin n)).Adj u₁ v₁ := p₁.edges_subset_edgeSet he₁
  have huv₂ : (⊤ : SimpleGraph (Fin n)).Adj u₂ v₂ := p₂.edges_subset_edgeSet he₂
  have he_ne : (⟨s(u₁, v₁), huv₁⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ≠
      ⟨s(u₂, v₂), huv₂⟩ := by
    intro heq
    have hval : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val heq
    exact hdisj_edges he₁ (hval ▸ he₂)
  refine ⟨⟨s(u₁, v₁), huv₁⟩, ⟨s(u₂, v₂), huv₂⟩, he_ne, ?_, ?_,
    ⟨u₁, hu₁, v₁, hv₁, rfl⟩, ⟨u₂, hu₂, v₂, hv₂, rfl⟩⟩
  · rw [hedges]; exact List.mem_append_left _ he₁
  · rw [hedges]; exact List.mem_append_right _ he₂

private lemma exists_two_cross_edges_of_cycle {n : ℕ} {u : Fin n}
    {w : (⊤ : SimpleGraph (Fin n)).Walk u u} (hw : w.IsCycle)
    {A₁ A₂ : Finset (Fin n)} (hdisj : Disjoint A₁ A₂)
    (hsub : ∀ v ∈ w.support, v ∈ A₁ ∪ A₂)
    (hx : ∃ x ∈ w.support, x ∈ A₁) (hy : ∃ y ∈ w.support, y ∈ A₂) :
    ∃ e₁ e₂ : (⊤ : SimpleGraph (Fin n)).edgeSet,
      e₁ ≠ e₂ ∧ e₁.1 ∈ w.edges ∧ e₂.1 ∈ w.edges ∧
      (∃ u₁ ∈ A₁, ∃ v₁ ∈ A₂, s(u₁, v₁) = e₁.1) ∧
      (∃ u₂ ∈ A₁, ∃ v₂ ∈ A₂, s(u₂, v₂) = e₂.1) := by
  classical
  rcases Finset.mem_union.mp (hsub u w.start_mem_support) with hu1 | hu2
  · exact exists_two_cross_edges_of_cycle_left hw hdisj hsub hu1 hy
  · have hsub' : ∀ v ∈ w.support, v ∈ A₂ ∪ A₁ := fun v hv ↦
      Finset.union_comm A₁ A₂ ▸ hsub v hv
    obtain ⟨e₁, e₂, he_ne, he1, he2, ⟨v₁, hv₁, u₁, hu₁, huv₁⟩, ⟨v₂, hv₂, u₂, hu₂, huv₂⟩⟩ :=
      exists_two_cross_edges_of_cycle_left hw hdisj.symm hsub' hu2 hx
    exact ⟨e₁, e₂, he_ne, he1, he2,
      ⟨u₁, hu₁, v₁, hv₁, Sym2.eq_swap.trans huv₁⟩,
      ⟨u₂, hu₂, v₂, hv₂, Sym2.eq_swap.trans huv₂⟩⟩

private lemma exists_same_edgeColor_of_cycle_aux {n k : ℕ} {S : Finset (Fin n)}
    {C : Finset (Fin k)} {M : Option ℕ} {s₀ s : ColoringState n k}
    (hreach : StepReachableOn S C M s₀ s) {u : Fin n}
    (w : (⊤ : SimpleGraph (Fin n)).Walk u u) (hw : w.IsCycle)
    (h0 : ∃ B₀ ∈ s₀.partition.parts, ∀ v ∈ w.support, v ∈ B₀)
    (hs : ¬ ∃ B ∈ s.partition.parts, ∀ v ∈ w.support, v ∈ B) :
    ∃ e₁ e₂ : (⊤ : SimpleGraph (Fin n)).edgeSet,
      e₁ ≠ e₂ ∧ e₁.1 ∈ w.edges ∧ e₂.1 ∈ w.edges ∧
      (s.edgeColor e₁).isSome ∧ s.edgeColor e₁ = s.edgeColor e₂ := by
  induction hreach
  case refl =>
    exact (hs h0).elim
  case tail s₂ s₃ A A₁ A₂ i _ hstep _ _ _ ih =>
    by_cases h2 : ∃ B₂ ∈ s₂.partition.parts, ∀ v ∈ w.support, v ∈ B₂
    · obtain ⟨B₂, hB₂, hsub⟩ := h2
      rcases hstep with ⟨hA, hdisj, hunion, _, _, _, hparts, _, _, hnew⟩
      have hB₂_eq : B₂ = A := by
        by_contra hne
        refine hs ⟨B₂, ?_, hsub⟩
        rw [hparts]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hB₂⟩))
      subst hB₂_eq
      have hsub_union : ∀ v ∈ w.support, v ∈ A₁ ∪ A₂ := fun v hv ↦ hunion ▸ hsub v hv
      have hA1_mem : A₁ ∈ s₃.partition.parts := by rw [hparts]; simp
      have hA2_mem : A₂ ∈ s₃.partition.parts := by rw [hparts]; simp
      have hx : ∃ x ∈ w.support, x ∈ A₁ := by
        by_contra hnot
        push Not at hnot
        refine hs ⟨A₂, hA2_mem, fun v hv ↦ ?_⟩
        exact (Finset.mem_union.mp (hsub_union v hv)).resolve_left (hnot v hv)
      have hy : ∃ y ∈ w.support, y ∈ A₂ := by
        by_contra hnot
        push Not at hnot
        refine hs ⟨A₁, hA1_mem, fun v hv ↦ ?_⟩
        exact (Finset.mem_union.mp (hsub_union v hv)).resolve_right (hnot v hv)
      obtain ⟨e₁, e₂, he_ne, he1, he2, ⟨u₁, hu₁, v₁, hv₁, huv₁⟩, ⟨u₂, hu₂, v₂, hv₂, huv₂⟩⟩ :=
        exists_two_cross_edges_of_cycle hw hdisj hsub_union hx hy
      have hu₁v₁ : u₁ ≠ v₁ := fun heq ↦ Finset.disjoint_left.mp hdisj hu₁ (heq ▸ hv₁)
      have hu₂v₂ : u₂ ≠ v₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hu₂ (heq ▸ hv₂)
      have he₁_eq : e₁ = ⟨s(u₁, v₁), hu₁v₁⟩ := Subtype.ext huv₁.symm
      have he₂_eq : e₂ = ⟨s(u₂, v₂), hu₂v₂⟩ := Subtype.ext huv₂.symm
      have hc1 : s₃.edgeColor e₁ = some i := by rw [he₁_eq]; exact hnew u₁ hu₁ v₁ hv₁ hu₁v₁
      have hc2 : s₃.edgeColor e₂ = some i := by rw [he₂_eq]; exact hnew u₂ hu₂ v₂ hv₂ hu₂v₂
      exact ⟨e₁, e₂, he_ne, he1, he2, by simp [hc1], hc1.trans hc2.symm⟩
    · obtain ⟨e₁, e₂, he_ne, he1, he2, hsome, heq⟩ := ih h2
      have hpres := hstep.2.2.2.2.2.2.2.2.1
      have hsome2 : (s₂.edgeColor e₂).isSome := heq ▸ hsome
      have h1 : s₃.edgeColor e₁ = s₂.edgeColor e₁ := hpres e₁ hsome
      have h2' : s₃.edgeColor e₂ = s₂.edgeColor e₂ := hpres e₂ hsome2
      exact ⟨e₁, e₂, he_ne, he1, he2, h1 ▸ hsome, h1.trans (heq.trans h2'.symm)⟩

/-- Every cycle in `K_n` has two distinct edges receiving the same color under any standard
coloring. -/
theorem exists_same_color_edges_of_isCycle_of_isStandardColoring {n k : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)} {e : Fin k → ℕ}
    (hc : IsStandardColoring c e) {u : Fin n}
    (w : (⊤ : SimpleGraph (Fin n)).Walk u u) (hw : w.IsCycle) :
    ∃ e₁ e₂ : (⊤ : SimpleGraph (Fin n)).edgeSet,
      e₁ ≠ e₂ ∧ e₁.1 ∈ w.edges ∧ e₂.1 ∈ w.edges ∧ c e₁ = c e₂ := by
  obtain ⟨s, hs, hreach, rfl⟩ := hc
  have hn : 0 < n := u.pos
  have h0 : ∃ B₀ ∈ (ColoringState.init n k e).partition.parts, ∀ v ∈ w.support, v ∈ B₀ := by
    refine ⟨Finset.univ, ?_, fun v _ ↦ Finset.mem_univ v⟩
    rw [ColoringState.init_parts_of_pos hn]
    exact Finset.mem_singleton_self _
  have hnot_s : ¬ ∃ B ∈ s.partition.parts, ∀ v ∈ w.support, v ∈ B := by
    rintro ⟨B, hB, hsub⟩
    have hcard : B.card = 1 := hs B hB
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj u w.snd := w.adj_snd hw.not_nil
    have huB : u ∈ B := hsub u w.start_mem_support
    have hsnd_supp : w.snd ∈ w.support := by simp
    have hsndB : w.snd ∈ B := hsub w.snd hsnd_supp
    exact hadj.ne (Finset.card_le_one.mp hcard.le u huB w.snd hsndB)
  obtain ⟨e₁, e₂, he_ne, he1, he2, _, heq⟩ :=
    exists_same_edgeColor_of_cycle_aux hreach w hw h0 hnot_s
  refine ⟨e₁, e₂, he_ne, he1, he2, ?_⟩
  rw [s.toTopEdgeLabeling_eq_iff hs e₁ (s.toTopEdgeLabeling hs e₂), heq,
    s.some_toTopEdgeLabeling hs e₂]

/-- Every standard coloring of `K_n` is rainbow cycle-free: the edge coloring map restricted to
the edges of any cycle is not injective. -/
theorem isRainbowCycleFree_of_isStandardColoring {n k : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)} {e : Fin k → ℕ}
    (hc : IsStandardColoring c e) {u : Fin n}
    (w : (⊤ : SimpleGraph (Fin n)).Walk u u) (hw : w.IsCycle) :
    ¬ Function.Injective (fun edge : {e // e ∈ w.edges} ↦
      c ⟨edge.1, w.edges_subset_edgeSet edge.2⟩) := by
  intro hinj
  obtain ⟨e₁, e₂, he_ne, he1, he2, heq⟩ :=
    exists_same_color_edges_of_isCycle_of_isStandardColoring hc w hw
  have hsub : (⟨e₁.1, he1⟩ : {e // e ∈ w.edges}) = ⟨e₂.1, he2⟩ := hinj heq
  exact he_ne (Subtype.ext (congrArg (Subtype.val : {e // e ∈ w.edges} → Sym2 (Fin n)) hsub))

/-- Every standard coloring of `K_n` is rainbow `H`-free for every finite graph `H` of
degeneracy at least `2`. -/
theorem isRainbowFree_of_isStandardColoring {n k : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)} {e : Fin k → ℕ}
    (hc : IsStandardColoring c e) {W : Type*} [Finite W] (H : SimpleGraph W)
    (hdeg : 2 ≤ H.degeneracy) :
    SimpleGraph.RainbowFree H c.labelGraph := by
  rw [SimpleGraph.rainbowFree_labelGraph_iff]
  intro f hinj
  have hnot_le : ¬ H.degeneracy ≤ 1 := by omega
  have hnot_acyc : ¬ H.IsAcyclic :=
    mt SimpleGraph.degeneracy_le_one_iff_isAcyclic.mpr hnot_le
  obtain ⟨u₀, w₀, hw₀⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
  let w : (⊤ : SimpleGraph (Fin n)).Walk (f u₀) (f u₀) := w₀.map f.toHom
  have hw : w.IsCycle := hw₀.map f.injective
  obtain ⟨e₁, e₂, he_ne, he1, he2, heq⟩ :=
    exists_same_color_edges_of_isCycle_of_isStandardColoring hc w hw
  have hedges : w.edges = w₀.edges.map (Sym2.map f) := SimpleGraph.Walk.edges_map f.toHom w₀
  rw [hedges, List.mem_map] at he1 he2
  obtain ⟨a₁, ha₁_mem, ha₁_eq⟩ := he1
  obtain ⟨a₂, ha₂_mem, ha₂_eq⟩ := he2
  have ha₁_edge : a₁ ∈ H.edgeSet := w₀.edges_subset_edgeSet ha₁_mem
  have ha₂_edge : a₂ ∈ H.edgeSet := w₀.edges_subset_edgeSet ha₂_mem
  have ha_ne : (⟨a₁, ha₁_edge⟩ : H.edgeSet) ≠ ⟨a₂, ha₂_edge⟩ := by
    intro hsub
    have ha_eq : a₁ = a₂ := congrArg Subtype.val hsub
    exact he_ne (Subtype.ext (ha₁_eq.symm.trans (ha_eq ▸ ha₂_eq)))
  have hpull1 : SimpleGraph.EdgeLabeling.pullback c f.toHom ⟨a₁, ha₁_edge⟩ = c e₁ := by
    simp only [SimpleGraph.EdgeLabeling.pullback_apply]
    congr 1
    exact Subtype.ext ha₁_eq
  have hpull2 : SimpleGraph.EdgeLabeling.pullback c f.toHom ⟨a₂, ha₂_edge⟩ = c e₂ := by
    simp only [SimpleGraph.EdgeLabeling.pullback_apply]
    congr 1
    exact Subtype.ext ha₂_eq
  exact ha_ne (hinj (hpull1.trans (heq.trans hpull2.symm)))

/-! ### 4. Cushion Relation -/

private lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h2 : Nat.succ 1 = 2 := rfl
    rw [← add_assoc, Nat.choose_succ_succ (a + b) 1, Nat.choose_one_right]
    rw [Nat.choose_succ_succ b 1, Nat.choose_one_right, h2]
    rw [ih, Nat.mul_add, Nat.mul_one]
    omega

private lemma standardStep_sum_card_parts_choose_two {n k : ℕ} {s s' : ColoringState n k}
    {A A₁ A₂ : Finset (Fin n)} {i : Fin k} (hstep : StandardStep s s' A A₁ A₂ i) :
    (∑ B ∈ s'.partition.parts, B.card.choose 2) + A₁.card * A₂.card =
      ∑ B ∈ s.partition.parts, B.card.choose 2 := by
  rcases hstep with ⟨hA, hdisj, hunion, h1, h2, _, hparts, _, _, _⟩
  have hA_card : A.card = A₁.card + A₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h2_mul : 2 * A₁.card ≤ A.card := by
    have := Nat.mul_le_mul_left 2 h2
    omega
  have hA2_pos : 1 ≤ A₂.card := by omega
  have hA1_sub : A₁ ⊆ A := hunion ▸ Finset.subset_union_left
  have hA2_sub : A₂ ⊆ A := hunion ▸ Finset.subset_union_right
  have hA1_not_erase : A₁ ∉ s.partition.parts.erase A := by
    intro hmem
    rw [Finset.mem_erase] at hmem
    have hdisjA : Disjoint A₁ A := s.partition.disjoint hmem.2 hA hmem.1
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A₁.card)
    exact Finset.disjoint_left.mp hdisjA hx (hA1_sub hx)
  have hA2_not_erase : A₂ ∉ s.partition.parts.erase A := by
    intro hmem
    rw [Finset.mem_erase] at hmem
    have hdisjA : Disjoint A₂ A := s.partition.disjoint hmem.2 hA hmem.1
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A₂.card)
    exact Finset.disjoint_left.mp hdisjA hx (hA2_sub hx)
  have hA1_ne_A2 : A₁ ≠ A₂ := by
    intro heq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A₁.card)
    exact Finset.disjoint_left.mp hdisj hx (heq ▸ hx)
  have hA1_not_mem : A₁ ∉ insert A₂ (s.partition.parts.erase A) := by
    rw [Finset.mem_insert]
    rintro (rfl | hmem)
    · exact hA1_ne_A2 rfl
    · exact hA1_not_erase hmem
  rw [hparts, Finset.sum_insert hA1_not_mem, Finset.sum_insert hA2_not_erase]
  rw [← Finset.add_sum_erase s.partition.parts (fun B ↦ B.card.choose 2) hA]
  rw [hA_card, choose_two_add]
  omega

private lemma standardStep_sum_rem {n k : ℕ} {s s' : ColoringState n k}
    {A A₁ A₂ : Finset (Fin n)} {i : Fin k} (hstep : StandardStep s s' A A₁ A₂ i) :
    (∑ j : Fin k, s'.rem j) + A₁.card * A₂.card = ∑ j : Fin k, s.rem j := by
  rcases hstep with ⟨_, _, _, _, _, hrem_le, _, hrem_eq, _, _⟩
  rw [hrem_eq, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  rw [← Finset.add_sum_erase Finset.univ s.rem (Finset.mem_univ i)]
  omega

private lemma stepReachableOn_sum_card_parts_choose_two_eq {n k : ℕ} {S : Finset (Fin n)}
    {C : Finset (Fin k)} {M : Option ℕ} {s₀ s : ColoringState n k}
    (hreach : StepReachableOn S C M s₀ s)
    (h0 : ∑ B ∈ s₀.partition.parts, B.card.choose 2 = ∑ j : Fin k, s₀.rem j) :
    ∑ B ∈ s.partition.parts, B.card.choose 2 = ∑ j : Fin k, s.rem j := by
  induction hreach with
  | refl => exact h0
  | tail _ hstep _ _ _ ih =>
    have hparts := standardStep_sum_card_parts_choose_two hstep
    have hrem := standardStep_sum_rem hstep
    omega

/-- Throughout any sequence of standard coloring steps starting from `ColoringState.init n k e`
with `∑ j, e j = n.choose 2`, the sum of `B.card.choose 2` over all current partition parts
equals the sum of remaining edge quotas `∑ j, s.rem j`. -/
theorem sum_card_parts_choose_two_eq {n k : ℕ} {e : Fin k → ℕ} {s : ColoringState n k}
    (hreach : StepReachable (ColoringState.init n k e) s)
    (hsum : ∑ j : Fin k, e j = n.choose 2) :
    ∑ B ∈ s.partition.parts, B.card.choose 2 = ∑ j : Fin k, s.rem j := by
  refine stepReachableOn_sum_card_parts_choose_two_eq hreach ?_
  rw [ColoringState.init_rem, hsum]
  by_cases hn : n = 0
  · subst hn
    have hempty : (ColoringState.init 0 k e).partition.parts = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro B hB
      have hsub := (ColoringState.init 0 k e).partition.le hB
      have hbot : (Finset.univ : Finset (Fin 0)) = ⊥ := rfl
      rw [hbot, Finset.bot_eq_empty, Finset.subset_empty] at hsub
      exact (ColoringState.init 0 k e).partition.ne_empty hB hsub
    rw [hempty, Finset.sum_empty]
    simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [ColoringState.init_parts_of_pos hpos, Finset.sum_singleton, Finset.card_univ,
      Fintype.card_fin]

/-- The cushion available for a vertex part `A` in state `s`, defined as
`(∑ j : Fin k, s.rem j) - A.card.choose 2`. -/
def ColoringState.cushion {n k : ℕ} (s : ColoringState n k) (A : Finset (Fin n)) : ℕ :=
  (∑ j : Fin k, s.rem j) - A.card.choose 2

/-- When `∑ B ∈ s.partition.parts, B.card.choose 2 = ∑ j : Fin k, s.rem j` and
`A ∈ s.partition.parts`, the cushion `s.cushion A` equals the sum of `B.card.choose 2` over
all other parts `B ∈ s.partition.parts.erase A`. -/
theorem ColoringState.cushion_eq_sum_erase {n k : ℕ} {s : ColoringState n k}
    (hrel : ∑ B ∈ s.partition.parts, B.card.choose 2 = ∑ j : Fin k, s.rem j)
    {A : Finset (Fin n)} (hA : A ∈ s.partition.parts) :
    s.cushion A = ∑ B ∈ s.partition.parts.erase A, B.card.choose 2 := by
  rw [ColoringState.cushion, ← hrel,
    ← Finset.add_sum_erase s.partition.parts (fun B ↦ B.card.choose 2) hA,
    Nat.add_sub_cancel_left]

/-! ### 5. Stepwise Simple and Consecutive Standard Reductions -/

private lemma exists_le_of_mul_le_sum {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (f : ι → ℕ) (M : ℕ) (h : J.card * M ≤ ∑ i ∈ J, f i) :
    ∃ i ∈ J, M ≤ f i := by
  by_contra hnot
  push Not at hnot
  have hlt : ∑ i ∈ J, f i < ∑ _i ∈ J, M := Finset.sum_lt_sum_of_nonempty hJ hnot
  rw [Finset.sum_const, smul_eq_mul] at hlt
  omega

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_pred_self m))

private lemma mul_pred_le_choose_two_add_div (m k : ℕ) :
    k * (m - 1) ≤ m.choose 2 + (k ^ 2 - k) / 2 := by
  have h2m : 2 * m.choose 2 = m * (m - 1) := two_mul_choose_two m
  have hk_eq : k ^ 2 - k = k * (k - 1) := by
    cases k with
    | zero => simp
    | succ k =>
      have hle1 : k + 1 ≤ (k + 1) ^ 2 := by nlinarith
      have hle2 : 1 ≤ k + 1 := by omega
      zify [hle1, hle2]
      ring
  have h2k : 2 * ((k ^ 2 - k) / 2) = k * (k - 1) := by
    rw [hk_eq]
    exact Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_pred_self k))
  suffices h : 2 * (k * (m - 1)) ≤ m * (m - 1) + k * (k - 1) by omega
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  zify [hm, hk]
  have hid : ((m : ℤ) - (k : ℤ)) * ((m : ℤ) - (k : ℤ) - 1) =
      (m : ℤ) * ((m : ℤ) - 1) + (k : ℤ) * ((k : ℤ) - 1) - 2 * (k : ℤ) * ((m : ℤ) - 1) := by
    ring
  have hnonneg : 0 ≤ ((m : ℤ) - (k : ℤ)) * ((m : ℤ) - (k : ℤ) - 1) := by
    rcases le_or_gt ((m : ℤ) - (k : ℤ)) 0 with hz | hz
    · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith

private lemma simpleStep_of_mul_pred_le {n k : ℕ} (s : ColoringState n k) (hk : 1 ≤ k)
    {A : Finset (Fin n)} (hA : A ∈ s.partition.parts) (hcard : 2 ≤ A.card)
    (hmul : k * (A.card - 1) ≤ ∑ j : Fin k, s.rem j) :
    ∃ (i : Fin k) (v : Fin n) (s' : ColoringState n k),
      v ∈ A ∧ SimpleStep s s' A {v} (A.erase v) i ∧
      A.erase v ∈ s'.partition.parts ∧ (A.erase v).card = A.card - 1 ∧
      StepReachableOn A {i} (some 1) s s' := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hdisj : Disjoint ({v} : Finset (Fin n)) (A.erase v) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v A)
  have hunion : ({v} : Finset (Fin n)) ∪ A.erase v = A := Finset.insert_erase hv
  have h1 : 1 ≤ ({v} : Finset (Fin n)).card := by simp
  have h2 : ({v} : Finset (Fin n)).card ≤ A.card / 2 := by
    simp only [Finset.card_singleton]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have herase_card : (A.erase v).card = A.card - 1 := Finset.card_erase_of_mem hv
  have hmul_le_sum : (Finset.univ : Finset (Fin k)).card * (A.card - 1) ≤
      ∑ j : Fin k, s.rem j := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hmul
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi_rem⟩ :=
    exists_le_of_mul_le_sum Finset.univ huniv_ne s.rem (A.card - 1) hmul_le_sum
  have hrem_prod : ({v} : Finset (Fin n)).card * (A.erase v).card ≤ s.rem i := by
    rw [Finset.card_singleton, one_mul, herase_card]
    exact hi_rem
  obtain ⟨s', hstep⟩ :=
    StandardStep.exists_next s A {v} (A.erase v) i hA hdisj hunion h1 h2 hrem_prod
  have herase_mem : A.erase v ∈ s'.partition.parts := by
    rw [hstep.2.2.2.2.2.2.1]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hreach : StepReachableOn A {i} (some 1) s s' :=
    StepReachableOn.single hstep Subset.rfl (Finset.mem_singleton_self i) fun m hm ↦ by
      cases hm
      simp
  exact ⟨i, v, s', hv, ⟨hstep, rfl⟩, herase_mem, herase_card, hreach⟩

/-- Whenever a part `A ∈ s.partition.parts` has size at least `2 * k` (with `1 ≤ k`) and
`∑ B ∈ s.partition.parts, B.card.choose 2 = ∑ j : Fin k, s.rem j`, there exist a color `i`,
a vertex `v ∈ A`, and a state `s'` reached by a single simple step splitting `A` into `{v}`
and `A.erase v` using color `i`. -/
theorem exists_simpleStep_of_two_mul_le {n k : ℕ} (s : ColoringState n k) (hk : 1 ≤ k)
    (hrel : ∑ B ∈ s.partition.parts, B.card.choose 2 = ∑ j : Fin k, s.rem j)
    {A : Finset (Fin n)} (hA : A ∈ s.partition.parts) (hcard : 2 * k ≤ A.card) :
    ∃ (i : Fin k) (v : Fin n) (s' : ColoringState n k),
      v ∈ A ∧ SimpleStep s s' A {v} (A.erase v) i ∧
      A.erase v ∈ s'.partition.parts ∧ (A.erase v).card = A.card - 1 ∧
      StepReachableOn A {i} (some 1) s s' := by
  have hle_sum : A.card.choose 2 ≤ ∑ j : Fin k, s.rem j := by
    rw [← hrel]
    exact Finset.single_le_sum (f := fun B : Finset (Fin n) ↦ B.card.choose 2)
      (fun _ _ ↦ Nat.zero_le _) hA
  have hmul_le_choose : k * (A.card - 1) ≤ A.card.choose 2 := by
    have h2c : 2 * A.card.choose 2 = A.card * (A.card - 1) := two_mul_choose_two A.card
    have h2m : 2 * (k * (A.card - 1)) ≤ A.card * (A.card - 1) := by
      calc 2 * (k * (A.card - 1))
          = (2 * k) * (A.card - 1) := by ring
        _ ≤ A.card * (A.card - 1) := Nat.mul_le_mul_right (A.card - 1) hcard
    omega
  exact simpleStep_of_mul_pred_le s hk hA (by omega) (hmul_le_choose.trans hle_sum)

/-- Iterating single-vertex peeling on a part `A ∈ s.partition.parts` reduces `A` to a sub-part
`A' ⊆ A` of any target size `target` with `2 * k ≤ target ≤ A.card`, leaving all other parts
inside `A` as singletons. -/
theorem exists_simpleSteps_reduce_to {n k : ℕ} (s : ColoringState n k) (hk : 1 ≤ k)
    (hrel : ∑ B ∈ s.partition.parts, B.card.choose 2 = ∑ j : Fin k, s.rem j)
    {A : Finset (Fin n)} (hA : A ∈ s.partition.parts) {target : ℕ}
    (htarget : 2 * k ≤ target) (hle : target ≤ A.card) :
    ∃ (s' : ColoringState n k) (A' : Finset (Fin n)),
      StepReachableOn A Finset.univ (some 1) s s' ∧
      A' ∈ s'.partition.parts ∧ A' ⊆ A ∧ A'.card = target ∧
      ∀ B ∈ s'.partition.parts, B ⊆ A → B ≠ A' → B.card = 1 := by
  obtain ⟨d, hd⟩ : ∃ d, A.card - target = d := ⟨_, rfl⟩
  induction d generalizing s A with
  | zero =>
    have hcard_eq : A.card = target := by omega
    refine ⟨s, A, StepReachableOn.refl s, hA, Subset.rfl, hcard_eq, ?_⟩
    intro B hB hBA hBne
    have hdisj := s.partition.disjoint hB hA hBne
    have hempty : B = ∅ := Finset.subset_empty.mp fun x hx ↦
      (Finset.disjoint_left.mp hdisj hx (hBA hx)).elim
    exact (s.partition.ne_empty hB hempty).elim
  | succ d ih =>
    have hlt : target < A.card := by omega
    obtain ⟨i, v, s₁, _, hsimple, herase_mem, herase_card, hreach₁⟩ :=
      exists_simpleStep_of_two_mul_le s hk hrel hA (by omega)
    have hreach₁' : StepReachableOn A Finset.univ (some 1) s s₁ :=
      hreach₁.mono Subset.rfl (Finset.subset_univ _) fun m hm ↦ ⟨1, rfl, by cases hm; exact le_rfl⟩
    have hrel₁ : ∑ B ∈ s₁.partition.parts, B.card.choose 2 = ∑ j : Fin k, s₁.rem j :=
      stepReachableOn_sum_card_parts_choose_two_eq hreach₁' hrel
    have herase_sub : A.erase v ⊆ A := Finset.erase_subset v A
    obtain ⟨s', A', hreach', hA', hA'_sub, hA'_card, hother'⟩ :=
      ih s₁ hrel₁ herase_mem (by omega) (by omega)
    have hreach_all : StepReachableOn A Finset.univ (some 1) s s' :=
      hreach₁'.trans (hreach'.mono herase_sub Subset.rfl fun m hm ↦
        ⟨1, rfl, by cases hm; exact le_rfl⟩)
    refine ⟨s', A', hreach_all, hA', hA'_sub.trans herase_sub, hA'_card, ?_⟩
    intro B hB hBA hBne
    rcases hreach'.mem_parts_or_subset hB with hB_s1 | hB_erase
    · rw [hsimple.1.2.2.2.2.2.2.1] at hB_s1
      rcases Finset.mem_insert.mp hB_s1 with rfl | hB_s1
      · simp
      · rcases Finset.mem_insert.mp hB_s1 with rfl | hB_s1
        · exact hother' (A.erase v) hB Subset.rfl hBne
        · rw [Finset.mem_erase] at hB_s1
          have hdisj := s.partition.disjoint hB_s1.2 hA hB_s1.1
          have hempty : B = ∅ := Finset.subset_empty.mp fun x hx ↦
            (Finset.disjoint_left.mp hdisj hx (hBA hx)).elim
          exact (s.partition.ne_empty hB_s1.2 hempty).elim
    · exact hother' B hB hB_erase hBne

/-- If a part `A ∈ s.partition.parts` has size at least `2` and its cushion satisfies
`min ((k ^ 2 - k) / 2) (k * A.card) ≤ s.cushion A`, then `A` can be completely partitioned into
singletons via simple coloring steps restricted to `A`. -/
theorem exists_simpleSteps_of_cushion {n k : ℕ} (s : ColoringState n k) (hk : 1 ≤ k)
    (hrel : ∑ B ∈ s.partition.parts, B.card.choose 2 = ∑ j : Fin k, s.rem j)
    {A : Finset (Fin n)} (hA : A ∈ s.partition.parts) (hcard : 2 ≤ A.card)
    (hcushion : min ((k ^ 2 - k) / 2) (k * A.card) ≤ s.cushion A) :
    ∃ s' : ColoringState n k,
      StepReachableOn A Finset.univ (some 1) s s' ∧
      ∀ B ∈ s'.partition.parts, B ⊆ A → B.card = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, A.card = m := ⟨_, rfl⟩
  induction m generalizing s A with
  | zero => omega
  | succ m ih =>
    have hle_sum : A.card.choose 2 ≤ ∑ j : Fin k, s.rem j := by
      rw [← hrel]
      exact Finset.single_le_sum (f := fun B : Finset (Fin n) ↦ B.card.choose 2)
        (fun _ _ ↦ Nat.zero_le _) hA
    have hmul_le_sum : k * (A.card - 1) ≤ ∑ j : Fin k, s.rem j := by
      rcases min_le_iff.mp hcushion with hmin1 | hmin2
      · have hle1 : A.card.choose 2 + (k ^ 2 - k) / 2 ≤ ∑ j : Fin k, s.rem j := by
          rw [ColoringState.cushion] at hmin1
          omega
        exact (mul_pred_le_choose_two_add_div A.card k).trans hle1
      · have hle1 : k * A.card ≤ ∑ j : Fin k, s.rem j := by
          rw [ColoringState.cushion] at hmin2
          omega
        exact (Nat.mul_le_mul_left k (Nat.sub_le A.card 1)).trans hle1
    obtain ⟨i, v, s₁, _, hsimple, herase_mem, herase_card, hreach₁⟩ :=
      simpleStep_of_mul_pred_le s hk hA hcard hmul_le_sum
    have hreach₁' : StepReachableOn A Finset.univ (some 1) s s₁ :=
      hreach₁.mono Subset.rfl (Finset.subset_univ _) fun m' hm' ↦
        ⟨1, rfl, by cases hm'; exact le_rfl⟩
    by_cases hm1 : m = 1
    · refine ⟨s₁, hreach₁', ?_⟩
      intro B hB hBA
      rw [hsimple.1.2.2.2.2.2.2.1] at hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · simp
      · rcases Finset.mem_insert.mp hB with rfl | hB
        · omega
        · rw [Finset.mem_erase] at hB
          have hdisjB := s.partition.disjoint hB.2 hA hB.1
          have hempty : B = ∅ := Finset.subset_empty.mp fun x hx ↦
            (Finset.disjoint_left.mp hdisjB hx (hBA hx)).elim
          exact (s.partition.ne_empty hB.2 hempty).elim
    · have hrel₁ : ∑ B ∈ s₁.partition.parts, B.card.choose 2 = ∑ j : Fin k, s₁.rem j :=
        stepReachableOn_sum_card_parts_choose_two_eq hreach₁' hrel
      have hchoose_step : A.card.choose 2 = (A.erase v).card.choose 2 + (A.card - 1) := by
        have hsucc : A.card = (A.card - 1) + 1 := by omega
        have h2_eq : Nat.succ 1 = 2 := rfl
        rw [hsucc, Nat.choose_succ_succ (A.card - 1) 1, Nat.choose_one_right, h2_eq,
          herase_card]
        omega
      have hsum_rem_step : (∑ j : Fin k, s₁.rem j) + (A.card - 1) = ∑ j : Fin k, s.rem j := by
        have hsr := standardStep_sum_rem hsimple.1
        rwa [hsimple.2, one_mul, herase_card] at hsr
      have hcushion_eq : s₁.cushion (A.erase v) = s.cushion A := by
        rw [ColoringState.cushion, ColoringState.cushion]
        omega
      have hcushion₁ : min ((k ^ 2 - k) / 2) (k * (A.erase v).card) ≤
          s₁.cushion (A.erase v) := by
        rw [hcushion_eq]
        have hmin_le : min ((k ^ 2 - k) / 2) (k * (A.erase v).card) ≤
            min ((k ^ 2 - k) / 2) (k * A.card) :=
          min_le_min le_rfl (Nat.mul_le_mul_left k (by rw [herase_card]; omega))
        exact hmin_le.trans hcushion
      obtain ⟨s', hreach', hother'⟩ :=
        ih s₁ hrel₁ herase_mem (by omega) hcushion₁ (by omega)
      have herase_sub : A.erase v ⊆ A := Finset.erase_subset v A
      have hreach_all : StepReachableOn A Finset.univ (some 1) s s' :=
        hreach₁'.trans (hreach'.mono herase_sub Subset.rfl fun m' hm' ↦
          ⟨1, rfl, by cases hm'; exact le_rfl⟩)
      refine ⟨s', hreach_all, ?_⟩
      intro B hB hBA
      rcases hreach'.mem_parts_or_subset hB with hB_s1 | hB_erase
      · rw [hsimple.1.2.2.2.2.2.2.1] at hB_s1
        rcases Finset.mem_insert.mp hB_s1 with rfl | hB_s1
        · simp
        · rcases Finset.mem_insert.mp hB_s1 with rfl | hB_s1
          · exact hother' (A.erase v) hB Subset.rfl
          · rw [Finset.mem_erase] at hB_s1
            have hdisjB := s.partition.disjoint hB_s1.2 hA hB_s1.1
            have hempty : B = ∅ := Finset.subset_empty.mp fun x hx ↦
              (Finset.disjoint_left.mp hdisjB hx (hBA hx)).elim
            exact (s.partition.ne_empty hB_s1.2 hempty).elim
      · exact hother' B hB hB_erase

/-- Starting from a part `A ∈ s.partition.parts` with `(m + 1) * t ≤ A.card` (`1 ≤ m`, `1 ≤ t`)
and `t * A.card * (m + J.card) < ∑ i ∈ J, s.rem i`, one can perform `m` consecutive standard
coloring steps inside `A` using colors in `J` to split off `m` pairwise disjoint parts of size
`t` and a remaining part `A_rem` of size `A.card - m * t`. -/
theorem exists_consecutive_standardStepsOn {n k : ℕ} (s : ColoringState n k)
    {A : Finset (Fin n)} (hA : A ∈ s.partition.parts) (J : Finset (Fin k))
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (hmt : (m + 1) * t ≤ A.card)
    (hsum : t * A.card * (m + J.card) < ∑ i ∈ J, s.rem i) :
    ∃ (s' : ColoringState n k) (partsC : Finset (Finset (Fin n))) (A_rem : Finset (Fin n)),
      StepReachableOn A J none s s' ∧
      partsC.card = m ∧
      (∀ C ∈ partsC, C ∈ s'.partition.parts ∧ C ⊆ A ∧ C.card = t) ∧
      A_rem ∈ s'.partition.parts ∧ A_rem ⊆ A ∧ A_rem.card = A.card - m * t ∧
      (∀ C ∈ partsC, Disjoint C A_rem) ∧
      ∀ B ∈ s'.partition.parts, B ⊆ A → B ∈ partsC ∨ B = A_rem := by
  induction m generalizing s A with
  | zero => omega
  | succ m ih =>
    have hJ_ne : J.Nonempty := by
      by_contra hnot
      rw [Finset.not_nonempty_iff_eq_empty] at hnot
      subst hnot
      simp at hsum
    have hmul_le : J.card * (t * A.card) ≤ ∑ i ∈ J, s.rem i := by
      calc J.card * (t * A.card)
          = t * A.card * J.card := by ring
        _ ≤ t * A.card * (m + 1 + J.card) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        _ ≤ ∑ i ∈ J, s.rem i := hsum.le
    obtain ⟨i, hiJ, hi_rem⟩ := exists_le_of_mul_le_sum J hJ_ne s.rem (t * A.card) hmul_le
    have h2t : 2 * t ≤ A.card := by
      calc 2 * t ≤ (m + 1 + 1) * t := Nat.mul_le_mul_right t (by omega)
        _ ≤ A.card := hmt
    have ht_le : t ≤ A.card := by omega
    obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq ht_le
    let A₂ := A \ A₁
    have hdisj : Disjoint A₁ A₂ := disjoint_sdiff_self_right
    have hunion : A₁ ∪ A₂ = A := Finset.union_sdiff_of_subset hA₁_sub
    have h1 : 1 ≤ A₁.card := hA₁_card ▸ ht
    have h2 : A₁.card ≤ A.card / 2 := by
      rw [hA₁_card]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h2t)
    have hA₂_card : A₂.card = A.card - t := by
      rw [Finset.card_sdiff_of_subset hA₁_sub, hA₁_card]
    have hrem_prod : A₁.card * A₂.card ≤ s.rem i := by
      rw [hA₁_card, hA₂_card]
      exact (Nat.mul_le_mul_left t (Nat.sub_le A.card t)).trans hi_rem
    obtain ⟨s₁, hstep⟩ := StandardStep.exists_next s A A₁ A₂ i hA hdisj hunion h1 h2 hrem_prod
    have hreach₁ : StepReachableOn A J none s s₁ :=
      StepReachableOn.single hstep Subset.rfl hiJ fun _ h ↦ by cases h
    have hA1_mem : A₁ ∈ s₁.partition.parts := by rw [hstep.2.2.2.2.2.2.1]; simp
    have hA2_mem : A₂ ∈ s₁.partition.parts := by rw [hstep.2.2.2.2.2.2.1]; simp
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨s₁, {A₁}, A₂, hreach₁, by simp, ?_, hA2_mem, Finset.sdiff_subset, ?_, ?_, ?_⟩
      · intro C hC
        rw [Finset.mem_singleton] at hC
        subst hC
        exact ⟨hA1_mem, hA₁_sub, hA₁_card⟩
      · simpa using hA₂_card
      · intro C hC
        rw [Finset.mem_singleton] at hC
        subst hC
        exact hdisj
      · intro B hB hBA
        rw [hstep.2.2.2.2.2.2.1] at hB
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact Or.inl (Finset.mem_singleton_self _)
        · rcases Finset.mem_insert.mp hB with rfl | hB
          · exact Or.inr rfl
          · rw [Finset.mem_erase] at hB
            have hdisjB := s.partition.disjoint hB.2 hA hB.1
            have hempty : B = ∅ := Finset.subset_empty.mp fun x hx ↦
              (Finset.disjoint_left.mp hdisjB hx (hBA hx)).elim
            exact (s.partition.ne_empty hB.2 hempty).elim
    · have hmt' : (m + 1) * t ≤ A₂.card := by
        have hsub_eq : (m + 1) * t + t = (m + 1 + 1) * t := by ring
        rw [hA₂_card]
        omega
      have hsum_rem1 : (∑ j ∈ J, s₁.rem j) + A₁.card * A₂.card = ∑ j ∈ J, s.rem j := by
        rw [hstep.2.2.2.2.2.2.2.1, Finset.sum_update_of_mem hiJ, Finset.sdiff_singleton_eq_erase]
        rw [← Finset.add_sum_erase J s.rem hiJ]
        omega
      have hsum' : t * A₂.card * (m + J.card) < ∑ j ∈ J, s₁.rem j := by
        have hle_prod : A₁.card * A₂.card ≤ t * A.card := by
          rw [hA₁_card, hA₂_card]
          exact Nat.mul_le_mul_left t (Nat.sub_le A.card t)
        have hle_left : t * A₂.card * (m + J.card) ≤ t * A.card * (m + J.card) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t (by rw [hA₂_card]; exact Nat.sub_le _ _))
        have hadd_eq : t * A.card * (m + J.card) + t * A.card =
            t * A.card * (m + 1 + J.card) := by ring
        omega
      obtain ⟨s', partsC', A_rem, hreach', hpartsC'_card, hpartsC', hA_rem_mem, hA_rem_sub,
          hA_rem_card, hdisj_rem, hcover'⟩ :=
        ih s₁ hA2_mem hm_pos hmt' hsum'
      have hA2_sub : A₂ ⊆ A := Finset.sdiff_subset
      have hreach_all : StepReachableOn A J none s s' :=
        hreach₁.trans (hreach'.mono hA2_sub Subset.rfl fun _ h ↦ by cases h)
      have hA1_mem' : A₁ ∈ s'.partition.parts :=
        hreach'.mem_parts_of_disjoint hA1_mem hdisj
      have hA1_not_mem : A₁ ∉ partsC' := by
        intro hmem
        have hsub2 : A₁ ⊆ A₂ := (hpartsC' A₁ hmem).2.1
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A₁.card)
        exact Finset.disjoint_left.mp hdisj hx (hsub2 hx)
      refine ⟨s', insert A₁ partsC', A_rem, hreach_all, ?_, ?_, hA_rem_mem,
        hA_rem_sub.trans hA2_sub, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hA1_not_mem, hpartsC'_card]
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC
        · exact ⟨hA1_mem', hA₁_sub, hA₁_card⟩
        · obtain ⟨hC1, hC2, hC3⟩ := hpartsC' C hC
          exact ⟨hC1, hC2.trans hA2_sub, hC3⟩
      · have hm_mul : (m + 1) * t = m * t + t := by ring
        rw [hA_rem_card, hA₂_card, Nat.sub_sub A.card t (m * t), add_comm t (m * t), hm_mul]
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC
        · exact hdisj.mono_right hA_rem_sub
        · exact hdisj_rem C hC
      · intro B hB hBA
        rcases hreach'.mem_parts_or_subset hB with hB_s1 | hB_A2
        · rw [hstep.2.2.2.2.2.2.1] at hB_s1
          rcases Finset.mem_insert.mp hB_s1 with rfl | hB_s1
          · exact Or.inl (Finset.mem_insert_self _ _)
          · rcases Finset.mem_insert.mp hB_s1 with rfl | hB_s1
            · rcases hcover' A₂ hB Subset.rfl with h1' | h2'
              · exact Or.inl (Finset.mem_insert_of_mem h1')
              · exact Or.inr h2'
            · rw [Finset.mem_erase] at hB_s1
              have hdisjB := s.partition.disjoint hB_s1.2 hA hB_s1.1
              have hempty : B = ∅ := Finset.subset_empty.mp fun x hx ↦
                (Finset.disjoint_left.mp hdisjB hx (hBA hx)).elim
              exact (s.partition.ne_empty hB_s1.2 hempty).elim
        · rcases hcover' B hB hB_A2 with h1' | h2'
          · exact Or.inl (Finset.mem_insert_of_mem h1')
          · exact Or.inr h2'

/-- Standalone `K_n` version of consecutive equal-size standard coloring steps: if `1 ≤ m`,
`1 ≤ t`, `(m + 1) * t ≤ n`, and `t * n * (m + k) < ∑ i : Fin k, e i`, then starting from
`ColoringState.init n k e`, one can perform `m` consecutive standard coloring steps splitting off
`m` pairwise disjoint parts of size `t` and a remaining part of size `n - m * t`. -/
theorem exists_consecutive_standardSteps {n m t k : ℕ} (e : Fin k → ℕ)
    (hm : 1 ≤ m) (ht : 1 ≤ t) (hmt : (m + 1) * t ≤ n)
    (hsum : t * n * (m + k) < ∑ i : Fin k, e i) :
    ∃ (s' : ColoringState n k) (partsC : Finset (Finset (Fin n))) (A_rem : Finset (Fin n)),
      StepReachable (ColoringState.init n k e) s' ∧
      partsC.card = m ∧
      (∀ C ∈ partsC, C ∈ s'.partition.parts ∧ C.card = t) ∧
      A_rem ∈ s'.partition.parts ∧ A_rem.card = n - m * t ∧
      (∀ C ∈ partsC, Disjoint C A_rem) ∧
      ∀ B ∈ s'.partition.parts, B ∈ partsC ∨ B = A_rem := by
  have hn_pos : 0 < n := by
    have h2 : 2 ≤ (m + 1) * t := by nlinarith
    omega
  have huniv_mem : (Finset.univ : Finset (Fin n)) ∈
      (ColoringState.init n k e).partition.parts := by
    rw [ColoringState.init_parts_of_pos hn_pos]
    exact Finset.mem_singleton_self _
  have huniv_card : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hk_card : (Finset.univ : Finset (Fin k)).card = k := by simp
  obtain ⟨s', partsC, A_rem, hreach, hpartsC_card, hpartsC, hA_rem_mem, _, hA_rem_card,
      hdisj, hcover⟩ :=
    exists_consecutive_standardStepsOn (ColoringState.init n k e) huniv_mem Finset.univ hm ht
      (by simpa [huniv_card]) (by simpa [huniv_card, hk_card])
  rw [huniv_card] at hA_rem_card
  exact ⟨s', partsC, A_rem, hreach, hpartsC_card, fun C hC ↦ ⟨(hpartsC C hC).1, (hpartsC C hC).2.2⟩,
    hA_rem_mem, hA_rem_card, hdisj, fun B hB ↦ hcover B hB (Finset.subset_univ B)⟩

/-- Counterexample showing that replacing `(m + 1) * t ≤ n` by `t * m < n` in the consecutive
standard coloring step lemma fails: for `(n, m, t, k) = (3, 1, 2, 1)` and `e = ![13]`, all
standing and local hypotheses of Lemma `\label{cr}` (`1 ≤ n, m, t, k`, `n.choose 2 ≤ ∑ i, e i`,
`t * m < n`, and `t * n * (m + k) < ∑ i, e i`) hold, yet no standard step of size `t` exists. -/
theorem cr_strict_ineq_counterexample :
    let n := 3
    let m := 1
    let t := 2
    let k := 1
    let e : Fin k → ℕ := ![13]
    1 ≤ n ∧ 1 ≤ m ∧ 1 ≤ t ∧ 1 ≤ k ∧ n.choose 2 ≤ ∑ i : Fin k, e i ∧
      t * m < n ∧ t * n * (m + k) < ∑ i : Fin k, e i ∧
      ¬ ∃ (s' : ColoringState n k) (A A₁ A₂ : Finset (Fin n)) (i : Fin k),
        StandardStep (ColoringState.init n k e) s' A A₁ A₂ i ∧ A₁.card = t := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨s', A, A₁, A₂, i, hstep, hcard⟩
  rcases hstep with ⟨hA, _, _, _, hle, _⟩
  rw [ColoringState.init_parts_of_pos (by decide : 0 < 3), Finset.mem_singleton] at hA
  subst hA
  simp at hle
  omega

end Papers.arxiv_2309_05606
