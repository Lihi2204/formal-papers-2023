module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro F. Ramírez, Santiago Saglietti,
   Lingyun Shao, "A non-oriented first passage percolation model and statistical invariance by
   time reversal", arXiv:2310.17123, https://arxiv.org/abs/2310.17123, DOI:
   https://doi.org/10.1016/j.spa.2024.104413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17123.ClosedLoop
public import Papers.arxiv_2310_17123.LayeredGraph

/-!
# Constrained Primal and Dual Return Walks on the Seven-Layer Digraph

Formalization of the constrained primal and dual return walks (`IsPrimalReturnWalk`,
`IsDualReturnWalk`), simple return walks avoiding intermediate revisits to $x^1_1$
(`IsSimplePrimalReturnWalk`, `IsSimpleDualReturnWalk`), walk-reversal bijections, Bellman
decompositions, length-$\le 20$ attainment, loop-erasure shortcutting, measurability, and
deterministic time-reversal balance on the 20-vertex seven-layer digraph from Section 5
(`\label{section-five}`, `\eqref{tthree}`, lines 668--690) of Alejandro F. Ramírez, Santiago
Saglietti, and Lingyun Shao, *A non-oriented first passage percolation model and statistical
invariance by time reversal* (`arXiv:2310.17123`,
`nofpp-submitted.tex`).

## Main declarations

- `IsPrimalReturnWalk`, `IsDualReturnWalk`, `PrimalReturnWalk`, `DualReturnWalk`,
  `reversePrimalReturnWalk`, `primalReturnTime`, `dualReturnTime`:
  constrained primal and dual return walks and return passage times $T_c(x^1_1, x^1_1)$.
- `IsSimplePrimalReturnWalk`, `IsSimpleDualReturnWalk`, `SimplePrimalReturnWalk`,
  `SimpleDualReturnWalk`, `reverseSimplePrimalReturnWalk`,
  `exists_isSimplePrimalReturnWalk_walkPassageTime_le`,
  `primalReturnTime_eq_sInf_isSimplePrimalReturnWalk`,
  `dualReturnTime_eq_sInf_isSimpleDualReturnWalk`, `simplePrimalAndDualReturnWalk_witness`:
  return walks avoiding intermediate revisits to $x^1_1$ and equality of their passage-time infima
  with `primalReturnTime` and `dualReturnTime`.
- `primalReturnTime_eq_inf'_firstPassageTime`, `dualReturnTime_eq_inf'_firstPassageTime`,
  `exists_primalReturnWalk_primalReturnTime_eq`, `exists_dualReturnWalk_dualReturnTime_eq`,
  `exists_simplePrimalReturnWalk_primalReturnTime_eq`,
  `exists_simpleDualReturnWalk_dualReturnTime_eq`, `shortPrimalReturnTime`, `shortDualReturnTime`,
  `aemeasurable_primalReturnTime_beEnvMeasure`, `aemeasurable_dualReturnTime_beEnvMeasure`,
  `primalReturnTime_eq_dualReturnTime_of_isTimeRevBalanced`, `primalAndDualReturnWalk_witness`:
  Bellman decompositions, finite-length attainment, measurability, and deterministic balance.

## Source correspondence

- Constrained return walks and `\eqref{tthree}` (`\label{section-five}`, lines 668--690):
  `IsPrimalReturnWalk`, `IsDualReturnWalk`, `IsSimplePrimalReturnWalk`, `IsSimpleDualReturnWalk`,
  `primalReturnTime`, `dualReturnTime`, `primalReturnTime_eq_sInf_isSimplePrimalReturnWalk`,
  `dualReturnTime_eq_sInf_isSimpleDualReturnWalk`,
  `primalReturnTime_eq_dualReturnTime_of_isTimeRevBalanced`.

-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped Digraph

namespace Papers.arxiv_2310_17123

/-! ### Constrained Return Walks, Attainment, Measurability, and Balance -/

section ConstrainedReturnWalks

/-- Primal constrained return walks: closed walks at `x1` in `layeredReturnDigraph` whose first jump
exits `x1` to `layer 0 j` (`j : Fin 3`) followed by a directed walk from `layer 0 j` to `x1`. -/
def IsPrimalReturnWalk (w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1) : Prop :=
  ∃ (j : Fin 3) (q : ArrowWalk layeredReturnDigraph.AdjHom (.layer 0 j) .x1),
    w = ((ArrowWalk.nil (Q := layeredReturnDigraph.AdjHom) .x1).cons ⟨adj_x1_layer0 j⟩).comp q
/-- Definitional unfolding of `IsPrimalReturnWalk`. -/
theorem isPrimalReturnWalk_def (w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1) :
    IsPrimalReturnWalk w ↔
      ∃ (j : Fin 3) (q : ArrowWalk layeredReturnDigraph.AdjHom (.layer 0 j) .x1),
        w = ((ArrowWalk.nil (Q := layeredReturnDigraph.AdjHom) .x1).cons
          ⟨adj_x1_layer0 j⟩).comp q := Iff.rfl
/-- Logical characterization of `IsPrimalReturnWalk`. -/
@[simp, grind =] theorem isPrimalReturnWalk_iff
    {w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1} :
    IsPrimalReturnWalk w ↔
      ∃ (j : Fin 3) (q : ArrowWalk layeredReturnDigraph.AdjHom (.layer 0 j) .x1),
        w = ((ArrowWalk.nil (Q := layeredReturnDigraph.AdjHom) .x1).cons
          ⟨adj_x1_layer0 j⟩).comp q := Iff.rfl

/-- Every primal constrained return walk re-enters `x1` from `{layer 5 0, layer 5 1, layer 5 2, y}`
on its final step. -/
theorem IsPrimalReturnWalk.last_step_mem
    {w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1} (hw : IsPrimalReturnWalk w) :
    ∃ u ∈ ({Section5Vertex.layer 5 0, .layer 5 1, .layer 5 2, .y} : Set Section5Vertex),
      ∃ (p : ArrowWalk layeredReturnDigraph.AdjHom .x1 u)
        (hadj : layeredReturnDigraph.Adj u .x1), w = p.cons ⟨hadj⟩ := by
  obtain ⟨j, q, rfl⟩ := hw
  cases q with
  | @cons u _ q₀ e =>
    have hu : u ∈ ({Section5Vertex.layer 5 0, .layer 5 1, .layer 5 2, .y} : Set Section5Vertex) :=
      by rcases (layeredReturnDigraph_adj_x1_right u).mp e.down with ⟨k, rfl⟩ | rfl
         · fin_cases k <;> simp
         · simp
    exact ⟨u, hu, ((ArrowWalk.nil (Q := layeredReturnDigraph.AdjHom) .x1).cons
      ⟨adj_x1_layer0 j⟩).comp q₀, e.down, rfl⟩

/-- Dual constrained return walks: closed walks at `x1` in `layeredReturnDigraph.reverse`
decomposing into a prefix walk `x1 →* layer 0 j` followed by the final step `layer 0 j → x1`. -/
def IsDualReturnWalk (wr : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1) : Prop :=
  ∃ (j : Fin 3) (p : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 (.layer 0 j)),
    wr = p.cons ⟨rev_adj_layer0_x1 j⟩
/-- Definitional unfolding of `IsDualReturnWalk`. -/
theorem isDualReturnWalk_def (wr : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1) :
    IsDualReturnWalk wr ↔
      ∃ (j : Fin 3) (p : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 (.layer 0 j)),
        wr = p.cons ⟨rev_adj_layer0_x1 j⟩ := Iff.rfl
/-- Logical characterization of `IsDualReturnWalk`. -/
@[simp, grind =] theorem isDualReturnWalk_iff
    {wr : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1} :
    IsDualReturnWalk wr ↔
      ∃ (j : Fin 3) (p : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 (.layer 0 j)),
        wr = p.cons ⟨rev_adj_layer0_x1 j⟩ := Iff.rfl

/-- Every dual constrained return walk exits `x1` on its first jump into
`{layer 5 0, layer 5 1, layer 5 2, y}`. -/
theorem IsDualReturnWalk.first_step_mem
    {wr : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1} (hwr : IsDualReturnWalk wr) :
    ∃ v ∈ ({Section5Vertex.layer 5 0, .layer 5 1, .layer 5 2, .y} : Set Section5Vertex),
      ∃ (hadj : layeredReturnDigraph.reverse.Adj .x1 v)
        (q : ArrowWalk layeredReturnDigraph.reverse.AdjHom v .x1),
        wr = ((ArrowWalk.nil (Q := layeredReturnDigraph.reverse.AdjHom) .x1).cons
          ⟨hadj⟩).comp q := by
  obtain ⟨j, p, rfl⟩ := hwr
  have hp_pos : 1 ≤ p.length := by
    by_contra! hlt
    exact Section5Vertex.noConfusion (@Quiver.Path.eq_of_length_zero Section5Vertex
      ⟨layeredReturnDigraph.reverse.AdjHom⟩ _ _ p (Nat.lt_one_iff.mp hlt))
  obtain ⟨er, q₀, hp_eq⟩ := nonemptyWalk_first_step (G := layeredReturnDigraph.reverse) ⟨p, hp_pos⟩
  dsimp only at hp_eq
  have hadj : layeredReturnDigraph.reverse.Adj .x1 er.1.1.2 := Digraph.OutEdge.adj_target er
  have hv_mem : er.1.1.2 ∈ ({Section5Vertex.layer 5 0, .layer 5 1, .layer 5 2, .y} :
      Set Section5Vertex) := by
    rcases (layeredReturnDigraph_adj_x1_right er.1.1.2).mp
        ((layeredReturnDigraph.reverse_adj _ _).mp hadj) with ⟨k, hk⟩ | hy
    · fin_cases k <;> simp [hk]
    · simp [hy]
  exact ⟨er.1.1.2, hv_mem, hadj, q₀.cons ⟨rev_adj_layer0_x1 j⟩, by rw [hp_eq]; rfl⟩

/-- Reversing `w` yields a dual constrained return walk iff `w` is a primal return walk. -/
@[grind =] theorem isDualReturnWalk_reverseArrowWalk_iff
    {w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1} :
    IsDualReturnWalk (reverseArrowWalk w) ↔ IsPrimalReturnWalk w := by
  refine ⟨fun ⟨j, p, hp⟩ ↦ ?_, fun ⟨j, q, hq⟩ ↦ ?_⟩
  · refine ⟨j, reverseArrowWalk (G := layeredReturnDigraph.reverse) p, ?_⟩
    have hinv := congrArg (reverseArrowWalk (G := layeredReturnDigraph.reverse)) hp
    rwa [reverseArrowWalk_reverseArrowWalk] at hinv
  · subst hq
    refine ⟨j, reverseArrowWalk q, ?_⟩
    rw [reverseArrowWalk_append, reverseArrowWalk_cons, reverseArrowWalk_nil]; rfl

/-- Reversing `wr` yields a primal constrained return walk iff `wr` is a dual return walk. -/
@[grind =] theorem isPrimalReturnWalk_reverseArrowWalk_iff
    {wr : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1} :
    IsPrimalReturnWalk (reverseArrowWalk (G := layeredReturnDigraph.reverse) wr) ↔
      IsDualReturnWalk wr := by
  let w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1 :=
    reverseArrowWalk (G := layeredReturnDigraph.reverse) wr
  have hw : reverseArrowWalk w = wr :=
    reverseArrowWalk_reverseArrowWalk (G := layeredReturnDigraph.reverse) wr
  exact (isDualReturnWalk_reverseArrowWalk_iff (w := w)).symm.trans (by rw [hw])

/-- Subtype carrier of primal constrained return walks in `layeredReturnDigraph`. -/
abbrev PrimalReturnWalk : Type :=
  {w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1 // IsPrimalReturnWalk w}

/-- Subtype carrier of dual constrained return walks in `layeredReturnDigraph.reverse`. -/
abbrev DualReturnWalk : Type :=
  {wr : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1 // IsDualReturnWalk wr}

/-- Involutive equivalence reversing primal constrained return walks into dual constrained return
walks. -/
def reversePrimalReturnWalk : PrimalReturnWalk ≃ DualReturnWalk where
  toFun w := ⟨reverseArrowWalk w.1, isDualReturnWalk_reverseArrowWalk_iff.mpr w.2⟩
  invFun wr := ⟨reverseArrowWalk (G := layeredReturnDigraph.reverse) wr.1,
    isPrimalReturnWalk_reverseArrowWalk_iff.mpr wr.2⟩
  left_inv w := Subtype.ext (reverseArrowWalk_reverseArrowWalk w.1)
  right_inv wr :=
    Subtype.ext (reverseArrowWalk_reverseArrowWalk (G := layeredReturnDigraph.reverse) wr.1)

/-- Coercion of `reversePrimalReturnWalk`. -/
@[simp, grind =] theorem reversePrimalReturnWalk_coe (w : PrimalReturnWalk) :
    (reversePrimalReturnWalk w : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1) =
      reverseArrowWalk w.1 := rfl
/-- Coercion of `reversePrimalReturnWalk.symm`. -/
@[simp, grind =] theorem reversePrimalReturnWalk_symm_coe (wr : DualReturnWalk) :
    (reversePrimalReturnWalk.symm wr : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1) =
      reverseArrowWalk (G := layeredReturnDigraph.reverse) wr.1 := rfl

/-- Explicit 7-step primal return walk `x1 → layer 0 0 → … → layer 5 0 → x1`. -/
def samplePrimalReturnWalk : PrimalReturnWalk :=
  let q : ArrowWalk layeredReturnDigraph.AdjHom (.layer 0 0) .x1 :=
    ((((((ArrowWalk.nil (Q := layeredReturnDigraph.AdjHom) (.layer 0 0)).cons
      ⟨adj_layer_castSucc_succ 0 0 0⟩).cons ⟨adj_layer_castSucc_succ 1 0 0⟩).cons
      ⟨adj_layer_castSucc_succ 2 0 0⟩).cons ⟨adj_layer_castSucc_succ 3 0 0⟩).cons
      ⟨adj_layer_castSucc_succ 4 0 0⟩).cons ⟨adj_layer5_x1 0⟩
  ⟨((ArrowWalk.nil (Q := layeredReturnDigraph.AdjHom) .x1).cons ⟨adj_x1_layer0 0⟩).comp q,
    ⟨0, q, rfl⟩⟩

/-- `samplePrimalReturnWalk` traverses `7` directed edges. -/
@[simp, grind =] theorem length_samplePrimalReturnWalk : samplePrimalReturnWalk.1.length = 7 := rfl

/-- `PrimalReturnWalk` is nonempty. -/
scoped instance instNonemptyPrimalReturnWalk : Nonempty PrimalReturnWalk := ⟨samplePrimalReturnWalk⟩
/-- `DualReturnWalk` is nonempty. -/
scoped instance instNonemptyDualReturnWalk : Nonempty DualReturnWalk :=
  ⟨reversePrimalReturnWalk samplePrimalReturnWalk⟩

/-- `[Nontrivial]` positive and negative witnesses for `IsPrimalReturnWalk` and `IsDualReturnWalk`:
`samplePrimalReturnWalk` satisfies `IsPrimalReturnWalk`, whereas the non-empty 2-step loop
`x1 → y → x1` violates `IsPrimalReturnWalk` (and its reversal violates `IsDualReturnWalk`). -/
theorem primalAndDualReturnWalk_witness :
    let loopY : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1 :=
      ((ArrowWalk.nil (Q := layeredReturnDigraph.AdjHom) .x1).cons ⟨adj_x1_y⟩).cons ⟨adj_y_x1⟩
    IsPrimalReturnWalk samplePrimalReturnWalk.1 ∧ 1 ≤ loopY.length ∧ ¬ IsPrimalReturnWalk loopY ∧
      IsDualReturnWalk (reversePrimalReturnWalk samplePrimalReturnWalk).1 ∧
      ¬ IsDualReturnWalk (reverseArrowWalk loopY) := by
  intro loopY
  have hnot : ¬ IsPrimalReturnWalk loopY := by
    rintro ⟨j, q, hq⟩
    have har := congrArg (fun w ↦ w.arrows.head?.map fun a ↦ a.2.1) hq
    simp only [loopY, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
      List.nil_append, List.cons_append, List.head?_cons, Option.map_some, Option.some.injEq] at har
    exact Section5Vertex.noConfusion har
  exact ⟨samplePrimalReturnWalk.2, by decide, hnot,
    (reversePrimalReturnWalk samplePrimalReturnWalk).2,
    mt isDualReturnWalk_reverseArrowWalk_iff.mp hnot⟩

/-- Reversing a directed walk reverses its list of visited vertices. -/
theorem vertices_reverseArrowWalk {V : Type*} {G : Digraph V} {u v : V}
    (w : ArrowWalk G.AdjHom u v) :
    (reverseArrowWalk w).vertices = w.vertices.reverse := by
  induction w with
  | nil => rfl
  | @cons b c p e ih =>
    rw [reverseArrowWalk_cons, ArrowWalk.vertices_nil_cons_comp, ih, ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- Reversing a directed walk reverses its list of intermediate vertices
`vertices.tail.dropLast`. -/
theorem tail_dropLast_vertices_reverseArrowWalk {V : Type*} {G : Digraph V} {u v : V}
    (w : ArrowWalk G.AdjHom u v) :
    (reverseArrowWalk w).vertices.tail.dropLast = w.vertices.tail.dropLast.reverse := by
  rw [vertices_reverseArrowWalk, List.tail_reverse, List.dropLast_reverse, List.tail_dropLast]

/-- Primal constrained return walks avoiding intermediate revisits to `x1`: closed walks at `x1`
in `layeredReturnDigraph` satisfying `IsPrimalReturnWalk w` and
`Section5Vertex.x1 ∉ w.vertices.tail.dropLast`. -/
def IsSimplePrimalReturnWalk (w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1) : Prop :=
  IsPrimalReturnWalk w ∧ Section5Vertex.x1 ∉ w.vertices.tail.dropLast
/-- Definitional unfolding of `IsSimplePrimalReturnWalk`. -/
theorem isSimplePrimalReturnWalk_def (w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1) :
    IsSimplePrimalReturnWalk w ↔
      IsPrimalReturnWalk w ∧ Section5Vertex.x1 ∉ w.vertices.tail.dropLast := Iff.rfl
/-- Logical characterization of `IsSimplePrimalReturnWalk`. -/
@[simp, grind =] theorem isSimplePrimalReturnWalk_iff
    {w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1} :
    IsSimplePrimalReturnWalk w ↔
      IsPrimalReturnWalk w ∧ Section5Vertex.x1 ∉ w.vertices.tail.dropLast := Iff.rfl

/-- Dual constrained return walks avoiding intermediate revisits to `x1`: closed walks at `x1` in
`layeredReturnDigraph.reverse` satisfying `IsDualReturnWalk wr` and
`Section5Vertex.x1 ∉ wr.vertices.tail.dropLast`. -/
def IsSimpleDualReturnWalk (wr : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1) : Prop :=
  IsDualReturnWalk wr ∧ Section5Vertex.x1 ∉ wr.vertices.tail.dropLast
/-- Definitional unfolding of `IsSimpleDualReturnWalk`. -/
theorem isSimpleDualReturnWalk_def
    (wr : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1) :
    IsSimpleDualReturnWalk wr ↔
      IsDualReturnWalk wr ∧ Section5Vertex.x1 ∉ wr.vertices.tail.dropLast := Iff.rfl
/-- Logical characterization of `IsSimpleDualReturnWalk`. -/
@[simp, grind =] theorem isSimpleDualReturnWalk_iff
    {wr : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1} :
    IsSimpleDualReturnWalk wr ↔
      IsDualReturnWalk wr ∧ Section5Vertex.x1 ∉ wr.vertices.tail.dropLast := Iff.rfl

/-- Reversing `w` yields a simple dual return walk iff `w` is a simple primal return walk. -/
@[grind =] theorem isSimpleDualReturnWalk_reverseArrowWalk_iff
    {w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1} :
    IsSimpleDualReturnWalk (reverseArrowWalk w) ↔ IsSimplePrimalReturnWalk w := by
  rw [isSimpleDualReturnWalk_iff, isSimplePrimalReturnWalk_iff,
    isDualReturnWalk_reverseArrowWalk_iff, tail_dropLast_vertices_reverseArrowWalk,
    List.mem_reverse]

/-- Walk reversal preserves avoiding internal `x1` revisits between primal and dual return walks. -/
theorem isSimplePrimalReturnWalk_iff_isSimpleDualReturnWalk_reverseArrowWalk
    {w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1} :
    IsSimplePrimalReturnWalk w ↔ IsSimpleDualReturnWalk (reverseArrowWalk w) :=
  isSimpleDualReturnWalk_reverseArrowWalk_iff.symm

/-- Reversing `wr` yields a simple primal return walk iff `wr` is a simple dual return walk. -/
@[grind =] theorem isSimplePrimalReturnWalk_reverseArrowWalk_iff
    {wr : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1} :
    IsSimplePrimalReturnWalk (reverseArrowWalk (G := layeredReturnDigraph.reverse) wr) ↔
      IsSimpleDualReturnWalk wr := by
  let w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1 :=
    reverseArrowWalk (G := layeredReturnDigraph.reverse) wr
  have hw : reverseArrowWalk w = wr :=
    reverseArrowWalk_reverseArrowWalk (G := layeredReturnDigraph.reverse) wr
  exact (isSimpleDualReturnWalk_reverseArrowWalk_iff (w := w)).symm.trans (by rw [hw])

/-- Subtype carrier of primal constrained return walks avoiding internal `x1` revisits. -/
abbrev SimplePrimalReturnWalk : Type :=
  {w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1 // IsSimplePrimalReturnWalk w}

/-- Subtype carrier of dual constrained return walks avoiding internal `x1` revisits. -/
abbrev SimpleDualReturnWalk : Type :=
  {wr : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1 // IsSimpleDualReturnWalk wr}

/-- Involutive equivalence reversing simple primal return walks into simple dual return walks. -/
def reverseSimplePrimalReturnWalk : SimplePrimalReturnWalk ≃ SimpleDualReturnWalk where
  toFun w := ⟨reverseArrowWalk w.1, isSimpleDualReturnWalk_reverseArrowWalk_iff.mpr w.2⟩
  invFun wr := ⟨reverseArrowWalk (G := layeredReturnDigraph.reverse) wr.1,
    isSimplePrimalReturnWalk_reverseArrowWalk_iff.mpr wr.2⟩
  left_inv w := Subtype.ext (reverseArrowWalk_reverseArrowWalk w.1)
  right_inv wr :=
    Subtype.ext (reverseArrowWalk_reverseArrowWalk (G := layeredReturnDigraph.reverse) wr.1)

/-- Coercion of `reverseSimplePrimalReturnWalk`. -/
@[simp, grind =] theorem reverseSimplePrimalReturnWalk_coe (w : SimplePrimalReturnWalk) :
    (reverseSimplePrimalReturnWalk w :
      ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1) = reverseArrowWalk w.1 := rfl
/-- Coercion of `reverseSimplePrimalReturnWalk.symm`. -/
@[simp, grind =] theorem reverseSimplePrimalReturnWalk_symm_coe (wr : SimpleDualReturnWalk) :
    (reverseSimplePrimalReturnWalk.symm wr : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1) =
      reverseArrowWalk (G := layeredReturnDigraph.reverse) wr.1 := rfl

/-- `samplePrimalReturnWalk` visits no intermediate copy of `x1`. -/
theorem isSimplePrimalReturnWalk_samplePrimalReturnWalk :
    IsSimplePrimalReturnWalk samplePrimalReturnWalk.1 :=
  ⟨samplePrimalReturnWalk.2, by decide⟩

/-- Explicit 7-step simple primal return walk `x1 → layer 0 0 → … → layer 5 0 → x1`. -/
def sampleSimplePrimalReturnWalk : SimplePrimalReturnWalk :=
  ⟨samplePrimalReturnWalk.1, isSimplePrimalReturnWalk_samplePrimalReturnWalk⟩

/-- `SimplePrimalReturnWalk` is nonempty. -/
scoped instance instNonemptySimplePrimalReturnWalk : Nonempty SimplePrimalReturnWalk :=
  ⟨sampleSimplePrimalReturnWalk⟩
/-- `SimpleDualReturnWalk` is nonempty. -/
scoped instance instNonemptySimpleDualReturnWalk : Nonempty SimpleDualReturnWalk :=
  ⟨reverseSimplePrimalReturnWalk sampleSimplePrimalReturnWalk⟩

/-- Public nonemptiness witness for `{w // IsSimplePrimalReturnWalk w}`. -/
theorem nonempty_isSimplePrimalReturnWalk :
    Nonempty {w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1 // IsSimplePrimalReturnWalk w} :=
  ⟨sampleSimplePrimalReturnWalk⟩

/-- Public nonemptiness witness for `{wr // IsSimpleDualReturnWalk wr}`. -/
theorem nonempty_isSimpleDualReturnWalk :
    Nonempty {wr : ArrowWalk layeredReturnDigraph.reverse.AdjHom .x1 .x1 //
      IsSimpleDualReturnWalk wr} :=
  ⟨reverseSimplePrimalReturnWalk sampleSimplePrimalReturnWalk⟩

/-- `[Nontrivial]` strict-refinement witness for `IsSimplePrimalReturnWalk` and
`IsSimpleDualReturnWalk`: `samplePrimalReturnWalk` avoids internal `x1` revisits, whereas its
two-fold concatenation satisfies `IsPrimalReturnWalk` yet revisits `x1` internally (and likewise
for their reversed dual walks). -/
theorem simplePrimalAndDualReturnWalk_witness :
    let doubleWalk : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1 :=
      samplePrimalReturnWalk.1.comp samplePrimalReturnWalk.1
    IsSimplePrimalReturnWalk samplePrimalReturnWalk.1 ∧
      IsPrimalReturnWalk doubleWalk ∧ ¬ IsSimplePrimalReturnWalk doubleWalk ∧
      IsSimpleDualReturnWalk (reverseArrowWalk samplePrimalReturnWalk.1) ∧
      IsDualReturnWalk (reverseArrowWalk doubleWalk) ∧
      ¬ IsSimpleDualReturnWalk (reverseArrowWalk doubleWalk) := by
  intro doubleWalk
  obtain ⟨j₀, q₀, hq₀⟩ := samplePrimalReturnWalk.2
  have hprimal : IsPrimalReturnWalk doubleWalk := ⟨j₀, q₀.comp samplePrimalReturnWalk.1, by
    dsimp [doubleWalk]
    nth_rw 1 [hq₀]
    exact @Quiver.Path.comp_assoc Section5Vertex ⟨layeredReturnDigraph.AdjHom⟩ _ _ _ _
      ((ArrowWalk.nil (Q := layeredReturnDigraph.AdjHom) .x1).cons ⟨adj_x1_layer0 j₀⟩) q₀
      samplePrimalReturnWalk.1⟩
  have hx1_mem : Section5Vertex.x1 ∈ doubleWalk.vertices.tail.dropLast := by decide
  have hnot_simple : ¬ IsSimplePrimalReturnWalk doubleWalk := fun h ↦ h.2 hx1_mem
  exact ⟨isSimplePrimalReturnWalk_samplePrimalReturnWalk, hprimal, hnot_simple,
    isSimpleDualReturnWalk_reverseArrowWalk_iff.mpr isSimplePrimalReturnWalk_samplePrimalReturnWalk,
    isDualReturnWalk_reverseArrowWalk_iff.mpr hprimal,
    mt isSimpleDualReturnWalk_reverseArrowWalk_iff.mp hnot_simple⟩

/-- Primal constrained return passage time over all walks in `PrimalReturnWalk`. -/
noncomputable def primalReturnTime (ω : Env layeredReturnDigraph) : ℝ :=
  sInf (Set.range fun w : PrimalReturnWalk ↦ walkPassageTime layeredReturnDigraph ω w.1)
/-- Definitional unfolding of `primalReturnTime`. -/
theorem primalReturnTime_def (ω : Env layeredReturnDigraph) :
    primalReturnTime ω =
      sInf (Set.range fun w : PrimalReturnWalk ↦ walkPassageTime layeredReturnDigraph ω w.1) := rfl

/-- Dual constrained return passage time over all walks in `DualReturnWalk`. -/
noncomputable def dualReturnTime (ωr : Env layeredReturnDigraph.reverse) : ℝ :=
  sInf (Set.range fun wr : DualReturnWalk ↦ walkPassageTime layeredReturnDigraph.reverse ωr wr.1)
/-- Definitional unfolding of `dualReturnTime`. -/
theorem dualReturnTime_def (ωr : Env layeredReturnDigraph.reverse) :
    dualReturnTime ωr =
      sInf (Set.range fun wr : DualReturnWalk ↦
        walkPassageTime layeredReturnDigraph.reverse ωr wr.1) := rfl

/-- **Deterministic closed-walk balance for constrained return times**: whenever closed walks at
`x1` preserve passage time upon reversal, `primalReturnTime ω = dualReturnTime ωr`. -/
theorem primalReturnTime_eq_dualReturnTime_of_walkPassageTime_eq
    {ω : Env layeredReturnDigraph} {ωr : Env layeredReturnDigraph.reverse}
    (hloop : ∀ w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1,
      walkPassageTime layeredReturnDigraph ω w =
        walkPassageTime layeredReturnDigraph.reverse ωr (reverseArrowWalk w)) :
    primalReturnTime ω = dualReturnTime ωr := by
  rw [primalReturnTime_def, dualReturnTime_def]
  congr 1; ext t; simp only [mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨reversePrimalReturnWalk w, ?_⟩,
    fun ⟨wr, hwr⟩ ↦ ⟨reversePrimalReturnWalk.symm wr, ?_⟩⟩
  · rw [← hw, reversePrimalReturnWalk_coe, ← hloop w.1]
  · rw [← hwr, hloop (reversePrimalReturnWalk.symm wr).1, reversePrimalReturnWalk_symm_coe]
    exact congrArg (walkPassageTime layeredReturnDigraph.reverse ωr)
      (reverseArrowWalk_reverseArrowWalk (G := layeredReturnDigraph.reverse) wr.1)

/-- **Deterministic time-reversal invariance of constrained return times**: if
`IsTimeRevBalanced layeredReturnDigraph ω ωr φ`, then `primalReturnTime ω = dualReturnTime ωr`. -/
theorem primalReturnTime_eq_dualReturnTime_of_isTimeRevBalanced
    {ω : Env layeredReturnDigraph} {ωr : Env layeredReturnDigraph.reverse}
    {φ : layeredReturnDigraph.Edge → ℝ} (h : IsTimeRevBalanced layeredReturnDigraph ω ωr φ) :
    primalReturnTime ω = dualReturnTime ωr :=
  primalReturnTime_eq_dualReturnTime_of_walkPassageTime_eq
    fun w ↦ (walkPassageTime_reverseArrowWalk_eq h w).symm

private noncomputable def revEnv (ωr : Env layeredReturnDigraph.reverse) :
    Env layeredReturnDigraph :=
  fun _ ↦ WithLp.toLp 2 fun e ↦ ωr e.1.1.2 ⟨layeredReturnDigraph.edgeRev e.1, rfl⟩

private lemma walkPassageTime_revEnv (ωr : Env layeredReturnDigraph.reverse)
    {u v : Section5Vertex} (w : ArrowWalk layeredReturnDigraph.AdjHom u v) :
    walkPassageTime layeredReturnDigraph (revEnv ωr) w =
      walkPassageTime layeredReturnDigraph.reverse ωr (reverseArrowWalk w) := by
  induction w with
  | nil => simp
  | cons p e ih =>
    rw [walkPassageTime_cons, ih, reverseArrowWalk_cons, walkPassageTime_append,
      walkPassageTime_cons, walkPassageTime_nil, zero_add, add_comm]
    rfl

private lemma dualReturnTime_eq_primalReturnTime_revEnv (ωr : Env layeredReturnDigraph.reverse) :
    dualReturnTime ωr = primalReturnTime (revEnv ωr) :=
  (primalReturnTime_eq_dualReturnTime_of_walkPassageTime_eq (walkPassageTime_revEnv ωr)).symm

private lemma firstPassageTime_revEnv (ωr : Env layeredReturnDigraph.reverse)
    (u v : Section5Vertex) :
    firstPassageTime layeredReturnDigraph (revEnv ωr) u v =
      firstPassageTime layeredReturnDigraph.reverse ωr v u := by
  rw [firstPassageTime_def, firstPassageTime_def]
  congr 1; ext t; simp only [mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨⟨reverseArrowWalk w.1, ?_⟩, ?_⟩, fun ⟨wr, hwr⟩ ↦ ?_⟩
  · rw [length_reverseArrowWalk]; exact w.2
  · rw [← hw, walkPassageTime_revEnv]
  · let w₀ : ArrowWalk layeredReturnDigraph.AdjHom u v :=
      reverseArrowWalk (G := layeredReturnDigraph.reverse) wr.1
    refine ⟨⟨w₀, (length_reverseArrowWalk (G := layeredReturnDigraph.reverse) wr.1).symm ▸ wr.2⟩,
      ?_⟩
    rw [← hwr, walkPassageTime_revEnv]
    exact congrArg (walkPassageTime layeredReturnDigraph.reverse ωr)
      (reverseArrowWalk_reverseArrowWalk (G := layeredReturnDigraph.reverse) wr.1)

private lemma isLeast_range_primalReturnWalk {ω : Env layeredReturnDigraph}
    (hω : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.OutEdge v), 0 ≤ ω v e) :
    IsLeast (Set.range fun w : PrimalReturnWalk ↦ walkPassageTime layeredReturnDigraph ω w.1)
      (Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦
        ω .x1 (outEdgeX1Layer0 j) + firstPassageTime layeredReturnDigraph ω (.layer 0 j) .x1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j : Fin 3 ↦
      ω .x1 (outEdgeX1Layer0 j) + firstPassageTime layeredReturnDigraph ω (.layer 0 j) .x1
    obtain ⟨q₀, -, hq₀⟩ := exists_nonemptyWalk_firstPassageTime_eq hω
      (transGen_layeredReturnDigraph (.layer 0 j₀) .x1)
    let w₀ : PrimalReturnWalk := ⟨((ArrowWalk.nil (Q := layeredReturnDigraph.AdjHom) .x1).cons
      ⟨adj_x1_layer0 j₀⟩).comp q₀.1, ⟨j₀, q₀.1, rfl⟩⟩
    exact ⟨w₀, by
      change walkPassageTime _ _ w₀.1 = _; rw [hj₀, ← hq₀]; simp [w₀, outEdgeX1Layer0_def]⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨j, q, hq⟩ := w.2
    have hq_pos : 1 ≤ q.length := by
      by_contra! hlt
      exact Section5Vertex.noConfusion (@Quiver.Path.eq_of_length_zero Section5Vertex
        ⟨layeredReturnDigraph.AdjHom⟩ _ _ q (Nat.lt_one_iff.mp hlt))
    change _ ≤ walkPassageTime layeredReturnDigraph ω w.1
    rw [hq, walkPassageTime_append, walkPassageTime_cons, walkPassageTime_nil, zero_add,
      ← outEdgeX1Layer0_def]
    exact (Finset.inf'_le (fun j' : Fin 3 ↦ ω .x1 (outEdgeX1Layer0 j') +
      firstPassageTime layeredReturnDigraph ω (.layer 0 j') .x1) (Finset.mem_univ j)).trans
      (add_le_add le_rfl (firstPassageTime_le_walkPassageTime hω ⟨q, hq_pos⟩))

/-- **First-step Bellman decomposition of `primalReturnTime`** for nonnegative `ω`. -/
theorem primalReturnTime_eq_inf'_firstPassageTime {ω : Env layeredReturnDigraph}
    (hω : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.OutEdge v), 0 ≤ ω v e) :
    primalReturnTime ω = Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦
      ω .x1 (outEdgeX1Layer0 j) + firstPassageTime layeredReturnDigraph ω (.layer 0 j) .x1 :=
  (isLeast_range_primalReturnWalk hω).csInf_eq

/-- **Last-step Bellman decomposition of `dualReturnTime`** for nonnegative `ωr`. -/
theorem dualReturnTime_eq_inf'_firstPassageTime {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e) :
    dualReturnTime ωr = Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦
      firstPassageTime layeredReturnDigraph.reverse ωr .x1 (.layer 0 j) +
        ωr (.layer 0 j) (revOutEdgeLayer0X1 j) := by
  rw [dualReturnTime_eq_primalReturnTime_revEnv,
    primalReturnTime_eq_inf'_firstPassageTime fun _ e ↦ hωr _ _]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  rw [firstPassageTime_revEnv, add_comm]; rfl

/-- Lower bound `primalReturnTime ω ≤ walkPassageTime layeredReturnDigraph ω w.1`. -/
theorem primalReturnTime_le_walkPassageTime {ω : Env layeredReturnDigraph}
    (hω : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.OutEdge v), 0 ≤ ω v e)
    (w : PrimalReturnWalk) : primalReturnTime ω ≤ walkPassageTime layeredReturnDigraph ω w.1 := by
  rw [primalReturnTime_eq_inf'_firstPassageTime hω]
  exact (isLeast_range_primalReturnWalk hω).2 ⟨w, rfl⟩

/-- Lower bound `dualReturnTime ωr ≤ walkPassageTime layeredReturnDigraph.reverse ωr wr.1`. -/
theorem dualReturnTime_le_walkPassageTime {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e)
    (wr : DualReturnWalk) :
    dualReturnTime ωr ≤ walkPassageTime layeredReturnDigraph.reverse ωr wr.1 := by
  rw [dualReturnTime_eq_primalReturnTime_revEnv]
  refine (primalReturnTime_le_walkPassageTime (fun _ _ ↦ hωr _ _)
    (reversePrimalReturnWalk.symm wr)).trans_eq ?_
  rw [walkPassageTime_revEnv, reversePrimalReturnWalk_symm_coe]
  exact congrArg (walkPassageTime layeredReturnDigraph.reverse ωr)
    (reverseArrowWalk_reverseArrowWalk (G := layeredReturnDigraph.reverse) wr.1)

/-- Greatest-lower-bound characterization of `primalReturnTime` for nonnegative `ω`. -/
theorem le_primalReturnTime_iff {ω : Env layeredReturnDigraph}
    (hω : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.OutEdge v), 0 ≤ ω v e) {c : ℝ} :
    c ≤ primalReturnTime ω ↔
      ∀ w : PrimalReturnWalk, c ≤ walkPassageTime layeredReturnDigraph ω w.1 := by
  refine ⟨fun hc w ↦ hc.trans (primalReturnTime_le_walkPassageTime hω w), fun hall ↦ ?_⟩
  obtain ⟨w₀, hw₀⟩ := (isLeast_range_primalReturnWalk hω).1
  rw [primalReturnTime_eq_inf'_firstPassageTime hω, ← hw₀]; exact hall w₀

/-- Greatest-lower-bound characterization of `dualReturnTime` for nonnegative `ωr`. -/
theorem le_dualReturnTime_iff {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e)
    {c : ℝ} :
    c ≤ dualReturnTime ωr ↔
      ∀ wr : DualReturnWalk, c ≤ walkPassageTime layeredReturnDigraph.reverse ωr wr.1 := by
  rw [dualReturnTime_eq_primalReturnTime_revEnv, le_primalReturnTime_iff fun _ _ ↦ hωr _ _]
  refine ⟨fun h wr ↦ ?_, fun h w ↦ ?_⟩
  · refine (h (reversePrimalReturnWalk.symm wr)).trans_eq ?_
    rw [walkPassageTime_revEnv, reversePrimalReturnWalk_symm_coe]
    exact congrArg (walkPassageTime layeredReturnDigraph.reverse ωr)
      (reverseArrowWalk_reverseArrowWalk (G := layeredReturnDigraph.reverse) wr.1)
  · rw [walkPassageTime_revEnv, ← reversePrimalReturnWalk_coe]; exact h (reversePrimalReturnWalk w)

/-- Nonnegativity of `primalReturnTime ω` for nonnegative `ω`. -/
theorem primalReturnTime_nonneg {ω : Env layeredReturnDigraph}
    (hω : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.OutEdge v), 0 ≤ ω v e) :
    0 ≤ primalReturnTime ω :=
  (le_primalReturnTime_iff hω).mpr fun w ↦ walkPassageTime_nonneg hω w.1

/-- Nonnegativity of `dualReturnTime ωr` for nonnegative `ωr`. -/
theorem dualReturnTime_nonneg {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e) :
    0 ≤ dualReturnTime ωr :=
  (le_dualReturnTime_iff hωr).mpr fun wr ↦ walkPassageTime_nonneg hωr wr.1

/-- **Loop-erasure shortcutting for primal constrained return walks**: in any nonnegative
environment `ω`, every primal constrained return walk `w` can be shortcut to a simple primal
return walk `w'` of length at most `20` avoiding intermediate revisits to `x1` and satisfying
`walkPassageTime layeredReturnDigraph ω w' ≤ walkPassageTime layeredReturnDigraph ω w`. -/
theorem exists_isSimplePrimalReturnWalk_walkPassageTime_le {ω : Env layeredReturnDigraph}
    (hω : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.OutEdge v), 0 ≤ ω v e)
    {w : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1} (hw : IsPrimalReturnWalk w) :
    ∃ w' : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1,
      IsSimplePrimalReturnWalk w' ∧ w'.length ≤ 20 ∧
        walkPassageTime layeredReturnDigraph ω w' ≤ walkPassageTime layeredReturnDigraph ω w := by
  have hnodup_le {α : Type} {c : α → ℝ} : ∀ {l₁ l₂ : List α}, l₁.Nodup → l₁ ⊆ l₂ →
      (∀ a ∈ l₂, 0 ≤ c a) → (l₁.map c).sum ≤ (l₂.map c).sum := by
    intro l₁; induction l₁ with
    | nil =>
      exact fun _ _ hc ↦ List.sum_nonneg (by
        intro r hr; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr; exact hc a ha)
    | cons a t ih =>
      intro l₂ hl₁ hsub hc; rw [List.nodup_cons] at hl₁
      obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem (hsub List.mem_cons_self)
      have hle := ih hl₁.2 (fun b hb ↦ by
          have hm := hsub (List.mem_cons_of_mem a hb); rw [List.mem_append, List.mem_cons] at hm
          exact hm.elim (List.mem_append_left _)
            (fun h ↦ h.elim (fun hba ↦ absurd (hba ▸ hb) hl₁.1) (List.mem_append_right _)))
        (fun b hb ↦ hc b (by
          rw [List.mem_append] at hb ⊢
          exact hb.elim Or.inl (fun h ↦ Or.inr (List.mem_cons_of_mem a h))))
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hle ⊢; linarith
  obtain ⟨j₀, q₀, rfl⟩ := hw
  obtain ⟨q', hq'_path, hsub⟩ := ArrowWalk.exists_isPath_arrows_subset q₀
  have hcard : q'.length + 1 ≤ 20 := by
    have hc := ((ArrowWalk.isPath_def q').mp hq'_path).length_le_card
    rwa [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      ArrowWalk.length_arrows, card_section5Vertex] at hc
  let step : ArrowWalk layeredReturnDigraph.AdjHom .x1 (.layer 0 j₀) :=
    (ArrowWalk.nil (Q := layeredReturnDigraph.AdjHom) .x1).cons ⟨adj_x1_layer0 j₀⟩
  let w' : ArrowWalk layeredReturnDigraph.AdjHom .x1 .x1 := step.comp q'
  have hx1_notMem : Section5Vertex.x1 ∉ w'.vertices.tail.dropLast := by
    have hnodup : (q'.vertices.dropLast.concat Section5Vertex.x1).Nodup := by
      rw [List.concat_eq_append,
        @Quiver.Path.dropLast_append_end_eq Section5Vertex ⟨layeredReturnDigraph.AdjHom⟩ _ _ q']
      exact (ArrowWalk.isPath_def q').mp hq'_path
    have hx1_q' : Section5Vertex.x1 ∉ q'.vertices.dropLast :=
      ((List.nodup_concat _ _).mp hnodup).1
    rwa [show w'.vertices = Section5Vertex.x1 :: q'.vertices from
      ArrowWalk.vertices_nil_cons_comp ⟨adj_x1_layer0 j₀⟩ q', List.tail_cons]
  have hlen : w'.length ≤ 20 := by
    rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_comp, List.length_append,
      ArrowWalk.length_arrows, ArrowWalk.length_arrows]
    change 1 + q'.length ≤ 20; omega
  have hle : walkPassageTime layeredReturnDigraph ω q' ≤
      walkPassageTime layeredReturnDigraph ω q₀ := by
    rw [walkPassageTime_eq_sum_arrows, walkPassageTime_eq_sum_arrows]
    exact hnodup_le hq'_path.nodup_arrows hsub fun a _ ↦ hω a.1 ⟨⟨(a.1, a.2.1), a.2.2.down⟩, rfl⟩
  refine ⟨w', ⟨⟨j₀, q', rfl⟩, hx1_notMem⟩, hlen, ?_⟩
  simp only [w', walkPassageTime_append]
  exact add_le_add le_rfl hle

/-- **Simple-walk attainment of `primalReturnTime`**: for nonnegative `ω`, some
`SimplePrimalReturnWalk` of length at most `20` (avoiding intermediate revisits to `x1`) achieves
`primalReturnTime ω`. -/
theorem exists_simplePrimalReturnWalk_primalReturnTime_eq {ω : Env layeredReturnDigraph}
    (hω : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.OutEdge v), 0 ≤ ω v e) :
    ∃ w : SimplePrimalReturnWalk,
      w.1.length ≤ 20 ∧ walkPassageTime layeredReturnDigraph ω w.1 = primalReturnTime ω := by
  obtain ⟨w₀, hw₀⟩ := (isLeast_range_primalReturnWalk hω).1
  rw [← primalReturnTime_eq_inf'_firstPassageTime hω] at hw₀
  obtain ⟨w', hw'_simple, hlen, hle⟩ := exists_isSimplePrimalReturnWalk_walkPassageTime_le hω w₀.2
  refine ⟨⟨w', hw'_simple⟩, hlen, le_antisymm (hle.trans_eq hw₀) ?_⟩
  exact primalReturnTime_le_walkPassageTime hω ⟨w', hw'_simple.1⟩

/-- **Finite-walk attainment of `primalReturnTime`**: for nonnegative `ω`, some `PrimalReturnWalk`
of length at most `20` achieves `primalReturnTime ω`. -/
theorem exists_primalReturnWalk_primalReturnTime_eq {ω : Env layeredReturnDigraph}
    (hω : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.OutEdge v), 0 ≤ ω v e) :
    ∃ w : PrimalReturnWalk,
      w.1.length ≤ 20 ∧ walkPassageTime layeredReturnDigraph ω w.1 = primalReturnTime ω := by
  obtain ⟨w, hlen, hw⟩ := exists_simplePrimalReturnWalk_primalReturnTime_eq hω
  exact ⟨⟨w.1, w.2.1⟩, hlen, hw⟩

/-- **Finite-walk attainment of `dualReturnTime`**: for nonnegative `ωr`, some `DualReturnWalk` of
length at most `20` achieves `dualReturnTime ωr`. -/
theorem exists_dualReturnWalk_dualReturnTime_eq {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e) :
    ∃ wr : DualReturnWalk, wr.1.length ≤ 20 ∧
      walkPassageTime layeredReturnDigraph.reverse ωr wr.1 = dualReturnTime ωr := by
  obtain ⟨w, hlen, hw⟩ :=
    exists_primalReturnWalk_primalReturnTime_eq (ω := revEnv ωr) fun _ _ ↦ hωr _ _
  refine ⟨reversePrimalReturnWalk w, ?_, ?_⟩
  · rwa [reversePrimalReturnWalk_coe, length_reverseArrowWalk]
  · rw [dualReturnTime_eq_primalReturnTime_revEnv, ← hw, reversePrimalReturnWalk_coe,
      walkPassageTime_revEnv]

/-- **Simple-walk attainment of `dualReturnTime`**: for nonnegative `ωr`, some
`SimpleDualReturnWalk` of length at most `20` (avoiding intermediate revisits to `x1`) achieves
`dualReturnTime ωr`. -/
theorem exists_simpleDualReturnWalk_dualReturnTime_eq {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e) :
    ∃ wr : SimpleDualReturnWalk,
      wr.1.length ≤ 20 ∧
        walkPassageTime layeredReturnDigraph.reverse ωr wr.1 = dualReturnTime ωr := by
  obtain ⟨w, hlen, hw⟩ :=
    exists_simplePrimalReturnWalk_primalReturnTime_eq (ω := revEnv ωr) fun _ _ ↦ hωr _ _
  refine ⟨reverseSimplePrimalReturnWalk w, ?_, ?_⟩
  · rwa [reverseSimplePrimalReturnWalk_coe, length_reverseArrowWalk]
  · rw [dualReturnTime_eq_primalReturnTime_revEnv, ← hw, reverseSimplePrimalReturnWalk_coe,
      walkPassageTime_revEnv]

/-- **Infimum characterization of `primalReturnTime` without revisiting `x1`**: for any
nonnegative environment `ω`, `primalReturnTime ω` coincides with the infimum over constrained
primal return walks that do not revisit `x1` at any intermediate step. -/
theorem primalReturnTime_eq_sInf_isSimplePrimalReturnWalk {ω : Env layeredReturnDigraph}
    (hω : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.OutEdge v), 0 ≤ ω v e) :
    primalReturnTime ω = sInf (Set.range fun w : {w // IsSimplePrimalReturnWalk w} ↦
      walkPassageTime layeredReturnDigraph ω w.1) := by
  suffices hleast : IsLeast (Set.range fun w : {w // IsSimplePrimalReturnWalk w} ↦
      walkPassageTime layeredReturnDigraph ω w.1) (primalReturnTime ω) from hleast.csInf_eq.symm
  refine ⟨?_, ?_⟩
  · obtain ⟨w, -, hw⟩ := exists_simplePrimalReturnWalk_primalReturnTime_eq hω
    exact ⟨w, hw⟩
  · rintro _ ⟨w, rfl⟩
    exact primalReturnTime_le_walkPassageTime hω ⟨w.1, w.2.1⟩

/-- **Infimum characterization of `dualReturnTime` without revisiting `x1`**: for any nonnegative
dual environment `ωr`, `dualReturnTime ωr` coincides with the infimum over constrained dual return
walks that do not revisit `x1` at any intermediate step. -/
theorem dualReturnTime_eq_sInf_isSimpleDualReturnWalk {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e) :
    dualReturnTime ωr = sInf (Set.range fun wr : {wr // IsSimpleDualReturnWalk wr} ↦
      walkPassageTime layeredReturnDigraph.reverse ωr wr.1) := by
  suffices hleast : IsLeast (Set.range fun wr : {wr // IsSimpleDualReturnWalk wr} ↦
      walkPassageTime layeredReturnDigraph.reverse ωr wr.1) (dualReturnTime ωr) from
    hleast.csInf_eq.symm
  refine ⟨?_, ?_⟩
  · obtain ⟨wr, -, hwr⟩ := exists_simpleDualReturnWalk_dualReturnTime_eq hωr
    exact ⟨wr, hwr⟩
  · rintro _ ⟨wr, rfl⟩
    exact dualReturnTime_le_walkPassageTime hωr ⟨wr.1, wr.2.1⟩

private lemma continuous_eval_env {V : Type*} {G : Digraph V} (v : V) (e : G.OutEdge v) :
    Continuous fun ω : Env G ↦ ω v e :=
  (PiLp.continuous_apply 2 (fun _ : G.OutEdge v ↦ ℝ) e).comp (continuous_apply v)

/-- Globally continuous finite-walk representative of `primalReturnTime`. -/
noncomputable def shortPrimalReturnTime (ω : Env layeredReturnDigraph) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦
    ω .x1 (outEdgeX1Layer0 j) + shortFirstPassageTime layeredReturnDigraph ω (.layer 0 j) .x1
/-- Definitional unfolding of `shortPrimalReturnTime`. -/
theorem shortPrimalReturnTime_def (ω : Env layeredReturnDigraph) :
    shortPrimalReturnTime ω = Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦
      ω .x1 (outEdgeX1Layer0 j) +
        shortFirstPassageTime layeredReturnDigraph ω (.layer 0 j) .x1 := rfl

/-- `shortPrimalReturnTime` is globally continuous on `Env layeredReturnDigraph`. -/
@[fun_prop] theorem continuous_shortPrimalReturnTime : Continuous shortPrimalReturnTime := by
  let term (j : Fin 3) (ω : Env layeredReturnDigraph) : ℝ :=
    ω .x1 (outEdgeX1Layer0 j) + shortFirstPassageTime layeredReturnDigraph ω (.layer 0 j) .x1
  rw [show shortPrimalReturnTime = Finset.univ.inf' Finset.univ_nonempty term from
    funext fun ω ↦ (Finset.inf'_apply Finset.univ_nonempty term ω).symm]
  exact Continuous.finset_inf' Finset.univ_nonempty fun j _ ↦
    (continuous_eval_env Section5Vertex.x1 (outEdgeX1Layer0 j)).add
      (continuous_shortFirstPassageTime layeredReturnDigraph (.layer 0 j) .x1)
/-- `shortPrimalReturnTime` is globally Borel measurable. -/
@[fun_prop] theorem measurable_shortPrimalReturnTime : Measurable shortPrimalReturnTime :=
  continuous_shortPrimalReturnTime.measurable

/-- On any nonnegative environment `ω`, `primalReturnTime ω = shortPrimalReturnTime ω`. -/
theorem primalReturnTime_eq_shortPrimalReturnTime_of_nonneg {ω : Env layeredReturnDigraph}
    (hω : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.OutEdge v), 0 ≤ ω v e) :
    primalReturnTime ω = shortPrimalReturnTime ω := by
  rw [primalReturnTime_eq_inf'_firstPassageTime hω, shortPrimalReturnTime_def]
  exact Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦
    congrArg (ω .x1 (outEdgeX1Layer0 j) + ·)
      (firstPassageTime_eq_shortFirstPassageTime_of_nonneg hω
        (transGen_layeredReturnDigraph (.layer 0 j) .x1))

/-- Almost-everywhere agreement of `primalReturnTime` and `shortPrimalReturnTime`. -/
theorem ae_primalReturnTime_eq_shortPrimalReturnTime_beEnvMeasure
    (a : layeredReturnDigraph.Edge → ℝ) :
    primalReturnTime =ᵐ[beEnvMeasure layeredReturnDigraph a] shortPrimalReturnTime := by
  filter_upwards [ae_nonneg_beEnvMeasure layeredReturnDigraph a] with ω hω
  exact primalReturnTime_eq_shortPrimalReturnTime_of_nonneg hω

/-- `primalReturnTime` is `AEMeasurable` under `beEnvMeasure layeredReturnDigraph a`. -/
theorem aemeasurable_primalReturnTime_beEnvMeasure (a : layeredReturnDigraph.Edge → ℝ) :
    AEMeasurable primalReturnTime (beEnvMeasure layeredReturnDigraph a) :=
  measurable_shortPrimalReturnTime.aemeasurable.congr
    (ae_primalReturnTime_eq_shortPrimalReturnTime_beEnvMeasure a).symm
/-- `primalReturnTime` is `AEStronglyMeasurable` under `beEnvMeasure`. -/
theorem aestronglyMeasurable_primalReturnTime_beEnvMeasure (a : layeredReturnDigraph.Edge → ℝ) :
    AEStronglyMeasurable primalReturnTime (beEnvMeasure layeredReturnDigraph a) :=
  continuous_shortPrimalReturnTime.aestronglyMeasurable.congr
    (ae_primalReturnTime_eq_shortPrimalReturnTime_beEnvMeasure a).symm

/-- Globally continuous finite-walk representative of `dualReturnTime`. -/
noncomputable def shortDualReturnTime (ωr : Env layeredReturnDigraph.reverse) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦
    shortFirstPassageTime layeredReturnDigraph.reverse ωr .x1 (.layer 0 j) +
      ωr (.layer 0 j) (revOutEdgeLayer0X1 j)
/-- Definitional unfolding of `shortDualReturnTime`. -/
theorem shortDualReturnTime_def (ωr : Env layeredReturnDigraph.reverse) :
    shortDualReturnTime ωr = Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦
      shortFirstPassageTime layeredReturnDigraph.reverse ωr .x1 (.layer 0 j) +
        ωr (.layer 0 j) (revOutEdgeLayer0X1 j) := rfl

/-- `shortDualReturnTime` is globally continuous on `Env layeredReturnDigraph.reverse`. -/
@[fun_prop] theorem continuous_shortDualReturnTime : Continuous shortDualReturnTime := by
  let term (j : Fin 3) (ωr : Env layeredReturnDigraph.reverse) : ℝ :=
    shortFirstPassageTime layeredReturnDigraph.reverse ωr .x1 (.layer 0 j) +
      ωr (.layer 0 j) (revOutEdgeLayer0X1 j)
  rw [show shortDualReturnTime = Finset.univ.inf' Finset.univ_nonempty term from
    funext fun ωr ↦ (Finset.inf'_apply Finset.univ_nonempty term ωr).symm]
  exact Continuous.finset_inf' Finset.univ_nonempty fun j _ ↦
    (continuous_shortFirstPassageTime layeredReturnDigraph.reverse .x1 (.layer 0 j)).add
      (continuous_eval_env (Section5Vertex.layer 0 j) (revOutEdgeLayer0X1 j))
/-- `shortDualReturnTime` is globally Borel measurable. -/
@[fun_prop] theorem measurable_shortDualReturnTime : Measurable shortDualReturnTime :=
  continuous_shortDualReturnTime.measurable

/-- On any nonnegative environment `ωr`, `dualReturnTime ωr = shortDualReturnTime ωr`. -/
theorem dualReturnTime_eq_shortDualReturnTime_of_nonneg {ωr : Env layeredReturnDigraph.reverse}
    (hωr : ∀ (v : Section5Vertex) (e : layeredReturnDigraph.reverse.OutEdge v), 0 ≤ ωr v e) :
    dualReturnTime ωr = shortDualReturnTime ωr := by
  have hconn := layeredReturnDigraph.forall_transGen_reverse_iff.mpr transGen_layeredReturnDigraph
  rw [dualReturnTime_eq_inf'_firstPassageTime hωr, shortDualReturnTime_def]
  exact Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦
    congrArg (· + ωr (.layer 0 j) (revOutEdgeLayer0X1 j))
      (firstPassageTime_eq_shortFirstPassageTime_of_nonneg hωr (hconn .x1 (.layer 0 j)))

/-- Almost-everywhere agreement of `dualReturnTime` and `shortDualReturnTime`. -/
theorem ae_dualReturnTime_eq_shortDualReturnTime_beEnvMeasure
    (ar : layeredReturnDigraph.reverse.Edge → ℝ) :
    dualReturnTime =ᵐ[beEnvMeasure layeredReturnDigraph.reverse ar] shortDualReturnTime := by
  filter_upwards [ae_nonneg_beEnvMeasure layeredReturnDigraph.reverse ar] with ωr hωr
  exact dualReturnTime_eq_shortDualReturnTime_of_nonneg hωr

/-- `dualReturnTime` is `AEMeasurable` under `beEnvMeasure layeredReturnDigraph.reverse`. -/
theorem aemeasurable_dualReturnTime_beEnvMeasure (ar : layeredReturnDigraph.reverse.Edge → ℝ) :
    AEMeasurable dualReturnTime (beEnvMeasure layeredReturnDigraph.reverse ar) :=
  measurable_shortDualReturnTime.aemeasurable.congr
    (ae_dualReturnTime_eq_shortDualReturnTime_beEnvMeasure ar).symm

end ConstrainedReturnWalks

end Papers.arxiv_2310_17123
