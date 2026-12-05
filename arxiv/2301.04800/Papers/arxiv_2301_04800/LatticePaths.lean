module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Minimum Weight
   Random Graphs with Edge Constraints", arXiv:2301.04800, https://arxiv.org/abs/2301.04800.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Edge-Constrained Minimum Passage Time Paths on the Integer Lattice

This module formalizes the lattice-graph path definitions and deterministic passage-time API for
Section 3 of Ghurumuruhan Ganesan, *Minimum Weight Random Graphs with Edge Constraints*
(`arXiv:2301.04800`), built directly on the nearest-neighbor integer lattice graph
`SimpleGraph.intLatticeGraph` from `PaperLib.Combinatorics.Grid.IntLattice`.

We define the horizontal axis endpoints $(n, \mathbf{0}) \in \mathbb{Z}^d$, the horizontal edges
$f_i$ joining $(i, \mathbf{0})$ and $(i + 1, \mathbf{0})$, explicit self-avoiding horizontal paths,
the additive walk passage time $T(\pi)$ and edge finset of a walk, finite edge boxes containing all
walks of length at most $k$ from the origin, finite sets of rooted self-avoiding paths and
$k$-constrained paths between $0$ and $(n, \mathbf{0})$, and the $k$-constrained, unconstrained,
and axis-to-axis minimum passage times $T_n(k)$, $T_n$, and $T_{m,n}$ together with their
monotonicity, convergence, subadditivity, and measurability properties.

## Main declarations

- **Axis points, horizontal edges, and horizontal paths**:
  `Papers.arxiv_2301_04800.axisTarget`, `Papers.arxiv_2301_04800.horizEdge`,
  `Papers.arxiv_2301_04800.horizEdge_injective`, `Papers.arxiv_2301_04800.horizPath`,
  `Papers.arxiv_2301_04800.horizPath_length`, `Papers.arxiv_2301_04800.horizPath_isPath`,
  `Papers.arxiv_2301_04800.horizPathFromOrigin`,
  `Papers.arxiv_2301_04800.horizPathFromOrigin_isPath`,
  `Papers.arxiv_2301_04800.horizPathFromOrigin_length`.
- **Walk passage time and edge finsets**:
  `Papers.arxiv_2301_04800.walkPassageTime`, `Papers.arxiv_2301_04800.walkPassageTime_append`,
  `Papers.arxiv_2301_04800.walkPassageTime_reverse`,
  `Papers.arxiv_2301_04800.walkPassageTime_nonneg`,
  `Papers.arxiv_2301_04800.walkPassageTime_mono`,
  `Papers.arxiv_2301_04800.walkPassageTime_horizPath`,
  `Papers.arxiv_2301_04800.walkPassageTime_horizPathFromOrigin`,
  `Papers.arxiv_2301_04800.walkPassageTime_toPath_le`,
  `Papers.arxiv_2301_04800.walkEdgeFinset`,
  `Papers.arxiv_2301_04800.card_walkEdgeFinset_of_isPath`,
  `Papers.arxiv_2301_04800.walkPassageTime_eq_sum_walkEdgeFinset`.
- **Finite boxes, rooted paths, and $k$-constrained paths**:
  `Papers.arxiv_2301_04800.countable_intLatticeEdgeSet`,
  `Papers.arxiv_2301_04800.nonempty_intLatticeEdgeSet`,
  `Papers.arxiv_2301_04800.boxEdgeFinset`,
  `Papers.arxiv_2301_04800.walkEdgeFinset_subset_boxEdgeFinset`,
  `Papers.arxiv_2301_04800.rootedPathFinset`, `Papers.arxiv_2301_04800.mem_rootedPathFinset`,
  `Papers.arxiv_2301_04800.card_rootedPathFinset_le`,
  `Papers.arxiv_2301_04800.constrainedPathFinset`,
  `Papers.arxiv_2301_04800.mem_constrainedPathFinset`,
  `Papers.arxiv_2301_04800.constrainedPathFinset_nonempty`,
  `Papers.arxiv_2301_04800.le_length_of_walk_axisTarget`,
  `Papers.arxiv_2301_04800.constrainedPathEdgeSets`,
  `Papers.arxiv_2301_04800.constrainedPathEdgeSets_nonempty`,
  `Papers.arxiv_2301_04800.mem_constrainedPathEdgeSets_iff`,
  `Papers.arxiv_2301_04800.exists_path_of_mem_constrainedPathEdgeSets`.
- **Constrained, unconstrained, and axis-to-axis passage times**:
  `Papers.arxiv_2301_04800.constrainedPassageTime`,
  `Papers.arxiv_2301_04800.unconstrainedPassageTime`,
  `Papers.arxiv_2301_04800.axisPassageTime`,
  `Papers.arxiv_2301_04800.constrainedPassageTime_eq_min'_edgeSets`,
  `Papers.arxiv_2301_04800.constrainedPassageTime_antitone`,
  `Papers.arxiv_2301_04800.unconstrainedPassageTime_eq_sInf_paths`,
  `Papers.arxiv_2301_04800.tendsto_constrainedPassageTime_atTop`,
  `Papers.arxiv_2301_04800.unconstrainedPassageTime_eq_constrainedPassageTime_of_forall_long_ge`,
  `Papers.arxiv_2301_04800.unconstrainedPassageTime_le_add_axisPassageTime`,
  `Papers.arxiv_2301_04800.axisPassageTime_symm`,
  `Papers.arxiv_2301_04800.abs_unconstrainedPassageTime_sub_le`,
  `Papers.arxiv_2301_04800.axisPassageTime_le_horizSum`,
  `Papers.arxiv_2301_04800.measurable_walkPassageTime`,
  `Papers.arxiv_2301_04800.measurable_constrainedPassageTime`,
  `Papers.arxiv_2301_04800.measurable_unconstrainedPassageTime`.

## Source correspondence

- `main.tex`:
  - Passage time $T(\pi)$ and self-avoiding paths (lines 320–326):
    `Papers.arxiv_2301_04800.walkPassageTime`, `Papers.arxiv_2301_04800.walkEdgeFinset`,
    `Papers.arxiv_2301_04800.card_walkEdgeFinset_of_isPath`,
    `Papers.arxiv_2301_04800.walkPassageTime_eq_sum_walkEdgeFinset`.
  - Constrained and unconstrained minimum passage times $T_n(k)$ and $T_n$ (lines 327–331):
    `Papers.arxiv_2301_04800.axisTarget`, `Papers.arxiv_2301_04800.horizEdge`,
    `Papers.arxiv_2301_04800.constrainedPathFinset`,
    `Papers.arxiv_2301_04800.constrainedPassageTime`,
    `Papers.arxiv_2301_04800.unconstrainedPassageTime`,
    `Papers.arxiv_2301_04800.tendsto_constrainedPassageTime_atTop`.
  - Rooted path count $(2d)^r$ (line 378): `Papers.arxiv_2301_04800.rootedPathFinset`,
    `Papers.arxiv_2301_04800.card_rootedPathFinset_le`.
  - Subadditivity of $T_n$ via $T_{m,n}$ (line 413): `Papers.arxiv_2301_04800.axisPassageTime`,
    `Papers.arxiv_2301_04800.unconstrainedPassageTime_le_add_axisPassageTime`,
    `Papers.arxiv_2301_04800.axisPassageTime_symm`,
    `Papers.arxiv_2301_04800.abs_unconstrainedPassageTime_sub_le`,
    `Papers.arxiv_2301_04800.axisPassageTime_le_horizSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04800

open Combinatorics.Grid SimpleGraph

/-! ### Section 1: Axis Endpoints, Horizontal Edges, and Horizontal Paths -/

section AxisAndHoriz

/-- The lattice point $(n, 0, \dots, 0) \in \mathbb{Z}^d$ on the first coordinate axis. -/
def axisTarget (d : ℕ) (hd : 0 < d) (n : ℕ) : Fin d → ℤ :=
  intAxisPoint d ⟨0, hd⟩ (n : ℤ)

/-- Definitional unfolding of `axisTarget`. -/
lemma axisTarget_def (d : ℕ) (hd : 0 < d) (n : ℕ) :
    axisTarget d hd n = intAxisPoint d ⟨0, hd⟩ (n : ℤ) := by rfl

/-- Coordinate evaluation of `axisTarget`. -/
@[simp, grind =]
lemma axisTarget_apply (d : ℕ) (hd : 0 < d) (n : ℕ) (j : Fin d) :
    axisTarget d hd n j = if j = ⟨0, hd⟩ then (n : ℤ) else 0 :=
  intAxisPoint_apply d ⟨0, hd⟩ (n : ℤ) j

/-- The axis target at $n = 0$ is the origin $0 \in \mathbb{Z}^d$. -/
@[simp, grind =]
lemma axisTarget_zero (d : ℕ) (hd : 0 < d) : axisTarget d hd 0 = 0 := by
  simp [axisTarget]

/-- Consecutive points $(i, \mathbf{0})$ and $(i + 1, \mathbf{0})$ on the first axis are adjacent
in `SimpleGraph.intLatticeGraph`. -/
lemma axisTarget_adj_succ (d : ℕ) (hd : 0 < d) (i : ℕ) :
    (intLatticeGraph d).Adj (axisTarget d hd i) (axisTarget d hd (i + 1)) := by
  rw [intLatticeGraph_adj_iff_exists_unique_coord]
  refine ⟨⟨0, hd⟩, fun j hj ↦ by simp [hj], ?_⟩
  simp

/-- The horizontal edge joining $(i, \mathbf{0})$ and $(i + 1, \mathbf{0})$ in
`SimpleGraph.intLatticeGraph`. -/
def horizEdge (d : ℕ) (hd : 0 < d) (i : ℕ) : (intLatticeGraph d).edgeSet :=
  ⟨s(axisTarget d hd i, axisTarget d hd (i + 1)),
    (intLatticeGraph d).mem_edgeSet.mpr (axisTarget_adj_succ d hd i)⟩

/-- Definitional unfolding of `horizEdge`. -/
lemma horizEdge_def (d : ℕ) (hd : 0 < d) (i : ℕ) :
    horizEdge d hd i =
      ⟨s(axisTarget d hd i, axisTarget d hd (i + 1)),
        (intLatticeGraph d).mem_edgeSet.mpr (axisTarget_adj_succ d hd i)⟩ := by rfl

/-- The underlying unordered pair of `horizEdge`. -/
@[simp, grind =]
lemma horizEdge_val (d : ℕ) (hd : 0 < d) (i : ℕ) :
    (horizEdge d hd i : Sym2 (Fin d → ℤ)) =
      s(axisTarget d hd i, axisTarget d hd (i + 1)) := by rfl

/-- Distinct indices $i \ne j$ yield distinct horizontal edges `horizEdge`. -/
theorem horizEdge_injective (d : ℕ) (hd : 0 < d) : Function.Injective (horizEdge d hd) := by
  intro i j h
  have hval : s(axisTarget d hd i, axisTarget d hd (i + 1)) =
      s(axisTarget d hd j, axisTarget d hd (j + 1)) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have := congr_fun h1 ⟨0, hd⟩
    simp only [axisTarget_apply, ↓reduceIte, Nat.cast_inj] at this
    exact this
  · have h1' := congr_fun h1 ⟨0, hd⟩
    have h2' := congr_fun h2 ⟨0, hd⟩
    simp only [axisTarget_apply, ↓reduceIte, Nat.cast_add, Nat.cast_one] at h1' h2'
    omega

/-- Auxiliary horizontal walk from $(m, \mathbf{0})$ to $(m + k, \mathbf{0})$ taking $k$ unit steps
along the positive first coordinate axis. -/
private def horizPathAux (d : ℕ) (hd : 0 < d) :
    (m k : ℕ) → (intLatticeGraph d).Walk (axisTarget d hd m) (axisTarget d hd (m + k))
  | _, 0 => Walk.nil
  | m, k + 1 =>
    Walk.cons (axisTarget_adj_succ d hd m)
      ((horizPathAux d hd (m + 1) k).copy rfl (by ring_nf))

private lemma horizPathAux_length (d : ℕ) (hd : 0 < d) (m k : ℕ) :
    (horizPathAux d hd m k).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [horizPathAux, Walk.length_cons, Walk.length_copy, ih]

private lemma mem_support_horizPathAux (d : ℕ) (hd : 0 < d) (m k : ℕ) {x : Fin d → ℤ}
    (hx : x ∈ (horizPathAux d hd m k).support) :
    (m : ℤ) ≤ x ⟨0, hd⟩ := by
  induction k generalizing m with
  | zero =>
    simp only [horizPathAux, Walk.support_nil, List.mem_singleton] at hx
    subst hx
    simp
  | succ k ih =>
    simp only [horizPathAux, Walk.support_cons, Walk.support_copy, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · have h := ih (m + 1) hx
      push_cast at h
      omega

private lemma horizPathAux_isPath (d : ℕ) (hd : 0 < d) (m k : ℕ) :
    (horizPathAux d hd m k).IsPath := by
  induction k generalizing m with
  | zero => exact Walk.IsPath.nil
  | succ k ih =>
    simp only [horizPathAux]
    refine (Walk.cons_isPath_iff _ _).mpr ⟨?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact ih (m + 1)
    · rw [Walk.support_copy]
      intro hmem
      have h := mem_support_horizPathAux d hd (m + 1) k hmem
      simp only [axisTarget_apply, ↓reduceIte, Nat.cast_add, Nat.cast_one] at h
      omega

/-- The explicit horizontal path from $(m, \mathbf{0})$ to $(n, \mathbf{0})$ along the first axis
for $m \le n$. -/
def horizPath (d : ℕ) (hd : 0 < d) (m n : ℕ) (hmn : m ≤ n) :
    (intLatticeGraph d).Walk (axisTarget d hd m) (axisTarget d hd n) :=
  (horizPathAux d hd m (n - m)).copy rfl (by rw [Nat.add_sub_of_le hmn])

/-- The horizontal path from $(m, \mathbf{0})$ to $(n, \mathbf{0})$ has length $n - m$. -/
@[simp, grind =]
lemma horizPath_length (d : ℕ) (hd : 0 < d) {m n : ℕ} (hmn : m ≤ n) :
    (horizPath d hd m n hmn).length = n - m := by
  simp [horizPath, horizPathAux_length]

/-- The horizontal path from $(m, \mathbf{0})$ to $(n, \mathbf{0})$ is self-avoiding (`IsPath`). -/
lemma horizPath_isPath (d : ℕ) (hd : 0 < d) {m n : ℕ} (hmn : m ≤ n) :
    (horizPath d hd m n hmn).IsPath := by
  rw [horizPath, Walk.isPath_copy]
  exact horizPathAux_isPath d hd m (n - m)

/-- The explicit horizontal path from the origin $0 \in \mathbb{Z}^d$ to $(n, \mathbf{0})$. -/
def horizPathFromOrigin (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (intLatticeGraph d).Walk 0 (axisTarget d hd n) :=
  (horizPath d hd 0 n (Nat.zero_le n)).copy (axisTarget_zero d hd) rfl

/-- Definitional unfolding of `horizPathFromOrigin`. -/
lemma horizPathFromOrigin_def (d : ℕ) (hd : 0 < d) (n : ℕ) :
    horizPathFromOrigin d hd n =
      (horizPath d hd 0 n (Nat.zero_le n)).copy (axisTarget_zero d hd) rfl := by rfl

/-- The horizontal path from the origin to $(n, \mathbf{0})$ is self-avoiding (`IsPath`). -/
lemma horizPathFromOrigin_isPath (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (horizPathFromOrigin d hd n).IsPath := by
  rw [horizPathFromOrigin_def, Walk.isPath_copy]
  exact horizPath_isPath d hd (Nat.zero_le n)

/-- The horizontal path from the origin to $(n, \mathbf{0})$ has length $n$. -/
@[simp, grind =]
lemma horizPathFromOrigin_length (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (horizPathFromOrigin d hd n).length = n := by
  simp [horizPathFromOrigin_def]

end AxisAndHoriz

/-! ### Section 2: Walk Passage Time and Edge Finsets -/

section WalkPassageTimeAndEdges

/-- The passage time $T(\pi) = \sum_{e \in \pi} t(e)$ of a walk $\pi$ in
`SimpleGraph.intLatticeGraph`, summing the edge weight function $t$ along the steps of $\pi$. -/
def walkPassageTime {d : ℕ} (t : (intLatticeGraph d).edgeSet → ℝ) :
    ∀ {u v : Fin d → ℤ}, (intLatticeGraph d).Walk u v → ℝ
  | _, _, Walk.nil => 0
  | u, _, Walk.cons h p =>
    t ⟨s(u, _), (intLatticeGraph d).mem_edgeSet.mpr h⟩ + walkPassageTime t p

/-- Definitional unfolding of `walkPassageTime`. -/
lemma walkPassageTime_def {d : ℕ} (t : (intLatticeGraph d).edgeSet → ℝ)
    {u v : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v) :
    walkPassageTime t p =
      match p with
      | Walk.nil => 0
      | Walk.cons h q =>
        t ⟨s(u, _), (intLatticeGraph d).mem_edgeSet.mpr h⟩ + walkPassageTime t q := by
  cases p <;> rfl

/-- The passage time of the empty walk is $0$. -/
@[simp, grind =]
lemma walkPassageTime_nil {d : ℕ} (t : (intLatticeGraph d).edgeSet → ℝ) (u : Fin d → ℤ) :
    walkPassageTime t (Walk.nil : (intLatticeGraph d).Walk u u) = 0 := by rfl

/-- Step-recursion equation for `walkPassageTime` along `Walk.cons`. -/
@[simp, grind =]
lemma walkPassageTime_cons {d : ℕ} (t : (intLatticeGraph d).edgeSet → ℝ)
    {u v w : Fin d → ℤ} (h : (intLatticeGraph d).Adj u v) (p : (intLatticeGraph d).Walk v w) :
    walkPassageTime t (Walk.cons h p) =
      t ⟨s(u, v), (intLatticeGraph d).mem_edgeSet.mpr h⟩ + walkPassageTime t p := by rfl

/-- Copying walk endpoints preserves `walkPassageTime`. -/
@[simp, grind =]
lemma walkPassageTime_copy {d : ℕ} (t : (intLatticeGraph d).edgeSet → ℝ)
    {u v u' v' : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v) (hu : u = u') (hv : v = v') :
    walkPassageTime t (p.copy hu hv) = walkPassageTime t p := by
  subst hu; subst hv; rfl

/-- Additivity of `walkPassageTime` under walk concatenation `Walk.append`. -/
@[simp, grind =]
lemma walkPassageTime_append {d : ℕ} (t : (intLatticeGraph d).edgeSet → ℝ)
    {u v w : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v) (q : (intLatticeGraph d).Walk v w) :
    walkPassageTime t (p.append q) = walkPassageTime t p + walkPassageTime t q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

/-- Reversing a walk preserves `walkPassageTime`. -/
@[simp, grind =]
lemma walkPassageTime_reverse {d : ℕ} (t : (intLatticeGraph d).edgeSet → ℝ)
    {u v : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v) :
    walkPassageTime t p.reverse = walkPassageTime t p := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [Walk.reverse_cons, walkPassageTime_append, ih, walkPassageTime_cons, walkPassageTime_nil,
      add_zero, add_comm]
    congr 1
    exact congrArg t (Subtype.ext (Sym2.eq_swap))

/-- Nonnegativity of `walkPassageTime` when all edge weights are nonnegative. -/
lemma walkPassageTime_nonneg {d : ℕ} {t : (intLatticeGraph d).edgeSet → ℝ}
    (ht : ∀ e, 0 ≤ t e) {u v : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v) :
    0 ≤ walkPassageTime t p := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih => exact add_nonneg (ht _) ih

/-- Pointwise monotonicity of `walkPassageTime` in the edge weight function. -/
lemma walkPassageTime_mono {d : ℕ} {t₁ t₂ : (intLatticeGraph d).edgeSet → ℝ}
    (hle : ∀ e, t₁ e ≤ t₂ e) {u v : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v) :
    walkPassageTime t₁ p ≤ walkPassageTime t₂ p := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih => exact add_le_add (hle _) ih

private lemma walkPassageTime_horizPathAux (d : ℕ) (hd : 0 < d)
    (t : (intLatticeGraph d).edgeSet → ℝ) (m k : ℕ) :
    walkPassageTime t (horizPathAux d hd m k) =
      ∑ i ∈ Finset.Ico m (m + k), t (horizEdge d hd i) := by
  induction k generalizing m with
  | zero => simp [horizPathAux]
  | succ k ih =>
    rw [horizPathAux, walkPassageTime_cons, walkPassageTime_copy, ih (m + 1)]
    have hmem : m ∈ Finset.Ico m (m + (k + 1)) := by simp
    have hsplit : Finset.Ico m (m + (k + 1)) =
        insert m (Finset.Ico (m + 1) (m + 1 + k)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    rfl

/-- The passage time along `horizPath` from $(m, \mathbf{0})$ to $(n, \mathbf{0})$ is
$\sum_{i=m}^{n-1} t(f_i)$. -/
lemma walkPassageTime_horizPath (d : ℕ) (hd : 0 < d) (t : (intLatticeGraph d).edgeSet → ℝ)
    {m n : ℕ} (hmn : m ≤ n) :
    walkPassageTime t (horizPath d hd m n hmn) = ∑ i ∈ Finset.Ico m n, t (horizEdge d hd i) := by
  rw [horizPath, walkPassageTime_copy, walkPassageTime_horizPathAux, Nat.add_sub_of_le hmn]

/-- The passage time along `horizPathFromOrigin` to $(n, \mathbf{0})$ is
$\sum_{i=0}^{n-1} t(f_i)$. -/
lemma walkPassageTime_horizPathFromOrigin (d : ℕ) (hd : 0 < d)
    (t : (intLatticeGraph d).edgeSet → ℝ) (n : ℕ) :
    walkPassageTime t (horizPathFromOrigin d hd n) =
      ∑ i ∈ Finset.range n, t (horizEdge d hd i) := by
  rw [horizPathFromOrigin_def, walkPassageTime_copy, walkPassageTime_horizPath,
    Nat.Ico_zero_eq_range]

private lemma walkPassageTime_dropUntil_le {d : ℕ} {t : (intLatticeGraph d).edgeSet → ℝ}
    (ht : ∀ e, 0 ≤ t e) {u v w : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v)
    (hw : w ∈ p.support) :
    walkPassageTime t (p.dropUntil w hw) ≤ walkPassageTime t p := by
  have hspec := congrArg (walkPassageTime t) (p.take_spec hw)
  rw [walkPassageTime_append] at hspec
  linarith [walkPassageTime_nonneg ht (p.takeUntil w hw)]

private lemma walkPassageTime_bypass_le {d : ℕ} {t : (intLatticeGraph d).edgeSet → ℝ}
    (ht : ∀ e, 0 ≤ t e) {u v : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v) :
    walkPassageTime t p.bypass ≤ walkPassageTime t p := by
  induction p with
  | nil => exact le_rfl
  | @cons a b c h q ih =>
    rw [Walk.bypass]
    split_ifs with ha
    · calc
        walkPassageTime t (q.bypass.dropUntil a ha) ≤ walkPassageTime t q.bypass :=
          walkPassageTime_dropUntil_le ht q.bypass ha
        _ ≤ walkPassageTime t q := ih
        _ ≤ t ⟨s(a, b), (intLatticeGraph d).mem_edgeSet.mpr h⟩ + walkPassageTime t q :=
          le_add_of_nonneg_left (ht _)
    · rw [walkPassageTime_cons, walkPassageTime_cons]
      linarith

/-- Passing to the loop-erased path `SimpleGraph.Walk.toPath` does not increase passage time when
all edge weights are nonnegative. -/
theorem walkPassageTime_toPath_le {d : ℕ} {t : (intLatticeGraph d).edgeSet → ℝ}
    (ht : ∀ e, 0 ≤ t e) {u v : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v) :
    walkPassageTime t p.toPath.1 ≤ walkPassageTime t p :=
  walkPassageTime_bypass_le ht p

/-- The finite set of edges traversed by a walk $p$ in `SimpleGraph.intLatticeGraph`, valued as a
`Finset` of `(intLatticeGraph d).edgeSet`. -/
def walkEdgeFinset {d : ℕ} :
    ∀ {u v : Fin d → ℤ}, (intLatticeGraph d).Walk u v → Finset (intLatticeGraph d).edgeSet
  | _, _, Walk.nil => ∅
  | u, _, Walk.cons h p =>
    insert ⟨s(u, _), (intLatticeGraph d).mem_edgeSet.mpr h⟩ (walkEdgeFinset p)

/-- Definitional unfolding of `walkEdgeFinset`. -/
lemma walkEdgeFinset_def {d : ℕ} {u v : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v) :
    walkEdgeFinset p =
      match p with
      | Walk.nil => ∅
      | Walk.cons h q =>
        insert ⟨s(u, _), (intLatticeGraph d).mem_edgeSet.mpr h⟩ (walkEdgeFinset q) := by
  cases p <;> rfl

/-- The edge finset of the empty walk is empty. -/
@[simp, grind =]
lemma walkEdgeFinset_nil {d : ℕ} (u : Fin d → ℤ) :
    walkEdgeFinset (Walk.nil : (intLatticeGraph d).Walk u u) = ∅ := by rfl

/-- Step-recursion equation for `walkEdgeFinset` along `Walk.cons`. -/
@[simp, grind =]
lemma walkEdgeFinset_cons {d : ℕ} {u v w : Fin d → ℤ}
    (h : (intLatticeGraph d).Adj u v) (p : (intLatticeGraph d).Walk v w) :
    walkEdgeFinset (Walk.cons h p) =
      insert ⟨s(u, v), (intLatticeGraph d).mem_edgeSet.mpr h⟩ (walkEdgeFinset p) := by rfl

/-- An edge $e$ belongs to `walkEdgeFinset p` if and only if its underlying unordered
pair belongs to `p.edges`. -/
@[simp, grind =]
lemma mem_walkEdgeFinset {d : ℕ} {u v : Fin d → ℤ} {p : (intLatticeGraph d).Walk u v}
    {e : (intLatticeGraph d).edgeSet} :
    e ∈ walkEdgeFinset p ↔ (e : Sym2 (Fin d → ℤ)) ∈ p.edges := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [walkEdgeFinset_cons, Finset.mem_insert, Walk.edges_cons, List.mem_cons,
      Subtype.ext_iff, ih]

/-- For a self-avoiding path $p$, the cardinality of `walkEdgeFinset p` equals
`p.length`. -/
theorem card_walkEdgeFinset_of_isPath {d : ℕ} {u v : Fin d → ℤ}
    {p : (intLatticeGraph d).Walk u v} (hp : p.IsPath) :
    (walkEdgeFinset p).card = p.length := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    have hnodup : (Walk.cons h q).edges.Nodup := hp.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnodup
    have hnotmem : ⟨s(a, b), (intLatticeGraph d).mem_edgeSet.mpr h⟩ ∉ walkEdgeFinset q := by
      rw [mem_walkEdgeFinset]
      exact hnodup.1
    rw [walkEdgeFinset_cons, Finset.card_insert_of_notMem hnotmem, Walk.length_cons,
      ih hp.of_cons]

/-- For a self-avoiding path $p$, `walkPassageTime t p` equals the `Finset` sum of $t$
over `walkEdgeFinset p`. -/
theorem walkPassageTime_eq_sum_walkEdgeFinset {d : ℕ} (t : (intLatticeGraph d).edgeSet → ℝ)
    {u v : Fin d → ℤ} {p : (intLatticeGraph d).Walk u v} (hp : p.IsPath) :
    walkPassageTime t p = ∑ e ∈ walkEdgeFinset p, t e := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    have hnodup : (Walk.cons h q).edges.Nodup := hp.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnodup
    have hnotmem : ⟨s(a, b), (intLatticeGraph d).mem_edgeSet.mpr h⟩ ∉ walkEdgeFinset q := by
      rw [mem_walkEdgeFinset]
      exact hnodup.1
    rw [walkPassageTime_cons, walkEdgeFinset_cons, Finset.sum_insert hnotmem, ih hp.of_cons]

end WalkPassageTimeAndEdges

/-! ### Section 3: Finite Edge Boxes, Rooted Path Finsets, and $k$-Constrained Paths -/

section BoxesAndConstrainedPaths

/-- The edge set of `SimpleGraph.intLatticeGraph d` is countable. -/
theorem countable_intLatticeEdgeSet (d : ℕ) : Countable (intLatticeGraph d).edgeSet := by
  have : Countable (Sym2 (Fin d → ℤ)) := (Sym2.mk_surjective (α := Fin d → ℤ)).countable
  exact Subtype.countable

/-- For $d > 0$, the edge set of `SimpleGraph.intLatticeGraph d` is nonempty. -/
theorem nonempty_intLatticeEdgeSet {d : ℕ} (hd : 0 < d) :
    Nonempty (intLatticeGraph d).edgeSet :=
  ⟨horizEdge d hd 0⟩

/-- The finite set of all edges of `SimpleGraph.intLatticeGraph d` incident to a vertex in the
origin-centered $\ell_1$ ball $B^1_k(0)$. Every walk from $0$ of length at most $k$ uses only
edges in `boxEdgeFinset d k`. -/
def boxEdgeFinset (d k : ℕ) : Finset (intLatticeGraph d).edgeSet :=
  (intL1Ball (0 : Fin d → ℤ) k).biUnion fun u ↦
    (intLatticeNeighbors u).attach.image fun v ↦
      ⟨s(u, v.1), (intLatticeGraph d).mem_edgeSet.mpr (mem_intLatticeNeighbors.mp v.2)⟩

/-- Definitional unfolding of `boxEdgeFinset`. -/
lemma boxEdgeFinset_def (d k : ℕ) :
    boxEdgeFinset d k =
      (intL1Ball (0 : Fin d → ℤ) k).biUnion fun u ↦
        (intLatticeNeighbors u).attach.image fun v ↦
          ⟨s(u, v.1), (intLatticeGraph d).mem_edgeSet.mpr (mem_intLatticeNeighbors.mp v.2)⟩ := by
  rfl

private lemma walkEdgeFinset_subset_boxEdgeFinset_aux {d k : ℕ} {u v : Fin d → ℤ}
    (p : (intLatticeGraph d).Walk u v) (h : intL1Dist 0 u + p.length ≤ k) :
    walkEdgeFinset p ⊆ boxEdgeFinset d k := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    intro e he
    rw [walkEdgeFinset_cons, Finset.mem_insert] at he
    rcases he with rfl | hq
    · rw [boxEdgeFinset_def, Finset.mem_biUnion]
      refine ⟨a, mem_intL1Ball.mpr (by omega), Finset.mem_image.mpr ?_⟩
      exact ⟨⟨b, mem_intLatticeNeighbors.mpr hadj⟩, Finset.mem_attach _ _, rfl⟩
    · refine ih ?_ hq
      have htri : intL1Dist 0 b ≤ intL1Dist 0 a + intL1Dist a b := intL1Dist_triangle 0 a b
      rw [intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj] at htri
      rw [Walk.length_cons] at h
      omega

/-- Every walk starting at the origin $0 \in \mathbb{Z}^d$ of length at most $k$ has all its edges
in `boxEdgeFinset d k`. -/
theorem walkEdgeFinset_subset_boxEdgeFinset {d k : ℕ} {v : Fin d → ℤ}
    (p : (intLatticeGraph d).Walk 0 v) (hp : p.length ≤ k) :
    walkEdgeFinset p ⊆ boxEdgeFinset d k :=
  walkEdgeFinset_subset_boxEdgeFinset_aux p (by simpa using hp)

/-- The finite set of all self-avoiding paths of length $r$ in `SimpleGraph.intLatticeGraph d`
starting at $u \in \mathbb{Z}^d$, bundled with their endpoints. -/
def rootedPathFinset (d : ℕ) (u : Fin d → ℤ) (r : ℕ) :
    Finset (Σ v : Fin d → ℤ, (intLatticeGraph d).Walk u v) :=
  ((intLatticeGraph d).finsetRootedWalkLength r u).filter fun p ↦ p.2.IsPath

/-- Definitional unfolding of `rootedPathFinset`. -/
lemma rootedPathFinset_def (d : ℕ) (u : Fin d → ℤ) (r : ℕ) :
    rootedPathFinset d u r =
      ((intLatticeGraph d).finsetRootedWalkLength r u).filter fun p ↦ p.2.IsPath := by rfl

/-- An endpoint-bundled walk starting at $u$ belongs to `rootedPathFinset d u r` if and
only if it is a self-avoiding path of length $r$. -/
@[simp, grind =]
lemma mem_rootedPathFinset {d : ℕ} {u : Fin d → ℤ} {r : ℕ}
    {p : Σ v : Fin d → ℤ, (intLatticeGraph d).Walk u v} :
    p ∈ rootedPathFinset d u r ↔ p.2.length = r ∧ p.2.IsPath := by
  rw [rootedPathFinset_def, Finset.mem_filter, mem_finsetRootedWalkLength]

/-- The number of self-avoiding paths of length $r$ starting at any vertex $u \in \mathbb{Z}^d$
is at most $(2d)^r$. -/
theorem card_rootedPathFinset_le (d : ℕ) (u : Fin d → ℤ) (r : ℕ) :
    (rootedPathFinset d u r).card ≤ (2 * d) ^ r :=
  (Finset.card_filter_le _ _).trans (card_finsetRootedWalkLength_intLatticeGraph_le d r u)

/-- The finite set of all self-avoiding paths in `SimpleGraph.intLatticeGraph d` from the origin
$0$ to $(n, \mathbf{0})$ of length at most $k$. -/
def constrainedPathFinset (d : ℕ) (hd : 0 < d) (n k : ℕ) :
    Finset ((intLatticeGraph d).Walk 0 (axisTarget d hd n)) :=
  ((Finset.range (k + 1)).biUnion fun r ↦ rootedPathFinset d 0 r).biUnion fun p ↦
    if h : p.1 = axisTarget d hd n then {p.2.copy rfl h} else ∅

/-- Definitional unfolding of `constrainedPathFinset`. -/
lemma constrainedPathFinset_def (d : ℕ) (hd : 0 < d) (n k : ℕ) :
    constrainedPathFinset d hd n k =
      ((Finset.range (k + 1)).biUnion fun r ↦ rootedPathFinset d 0 r).biUnion fun p ↦
        if h : p.1 = axisTarget d hd n then {p.2.copy rfl h} else ∅ := by rfl

/-- A walk from $0$ to $(n, \mathbf{0})$ belongs to `constrainedPathFinset d hd n k`
if and only if it is self-avoiding (`IsPath`) and has length at most $k$. -/
@[simp, grind =]
theorem mem_constrainedPathFinset {d : ℕ} {hd : 0 < d} {n k : ℕ}
    {p : (intLatticeGraph d).Walk 0 (axisTarget d hd n)} :
    p ∈ constrainedPathFinset d hd n k ↔ p.IsPath ∧ p.length ≤ k := by
  rw [constrainedPathFinset_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨v, q⟩, hq, hp⟩
    rw [Finset.mem_biUnion] at hq
    obtain ⟨r, hr, hqr⟩ := hq
    rw [Finset.mem_range] at hr
    rw [mem_rootedPathFinset] at hqr
    dsimp only at hp
    split_ifs at hp with hv
    · rw [Finset.mem_singleton] at hp
      subst hp
      refine ⟨?_, ?_⟩
      · rw [Walk.isPath_copy]
        exact hqr.2
      · rw [Walk.length_copy, hqr.1]
        omega
    · exact False.elim (Finset.notMem_empty p hp)
  · rintro ⟨hpath, hlen⟩
    refine ⟨⟨axisTarget d hd n, p⟩, ?_, ?_⟩
    · rw [Finset.mem_biUnion]
      exact ⟨p.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen),
        mem_rootedPathFinset.mpr ⟨rfl, hpath⟩⟩
    · simp

/-- Monotonicity of `constrainedPathFinset` in the length constraint $k$. -/
lemma constrainedPathFinset_mono {d : ℕ} {hd : 0 < d} {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    constrainedPathFinset d hd n k₁ ⊆ constrainedPathFinset d hd n k₂ := by
  intro p hp
  rw [mem_constrainedPathFinset] at hp ⊢
  exact ⟨hp.1, hp.2.trans h⟩

/-- For $n \le k$, `constrainedPathFinset d hd n k` is nonempty, witnessed by
`horizPathFromOrigin`. -/
theorem constrainedPathFinset_nonempty (d : ℕ) (hd : 0 < d) {n k : ℕ} (h : n ≤ k) :
    (constrainedPathFinset d hd n k).Nonempty :=
  ⟨horizPathFromOrigin d hd n, mem_constrainedPathFinset.mpr
    ⟨horizPathFromOrigin_isPath d hd n, by simpa using h⟩⟩

/-- Every walk from the origin $0$ to $(n, \mathbf{0})$ in `SimpleGraph.intLatticeGraph d` has
length at least $n$. -/
theorem le_length_of_walk_axisTarget {d : ℕ} {hd : 0 < d} {n : ℕ}
    (p : (intLatticeGraph d).Walk 0 (axisTarget d hd n)) :
    n ≤ p.length := by
  have h := intL1Dist_le_walk_length p
  simpa [axisTarget_def] using h

/-- The edge finset of a $k$-constrained path $p$, viewed as a `Finset` of subtypes of
`boxEdgeFinset d k`. -/
private def pathSubEdgeFinset {d k : ℕ} {v : Fin d → ℤ} (p : (intLatticeGraph d).Walk 0 v)
    (hp : p.length ≤ k) : Finset (boxEdgeFinset d k) :=
  (walkEdgeFinset p).attach.image fun e ↦
    ⟨e.1, walkEdgeFinset_subset_boxEdgeFinset p hp e.2⟩

private lemma mem_pathSubEdgeFinset {d k : ℕ} {v : Fin d → ℤ} (p : (intLatticeGraph d).Walk 0 v)
    (hp : p.length ≤ k) (e : boxEdgeFinset d k) :
    e ∈ pathSubEdgeFinset p hp ↔ e.1 ∈ walkEdgeFinset p := by
  simp only [pathSubEdgeFinset, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨a, hEq⟩
    have hval : a.1 = e.1 := congrArg (Subtype.val : boxEdgeFinset d k → _) hEq
    exact hval ▸ a.2
  · intro he
    exact ⟨⟨e.1, he⟩, Subtype.ext rfl⟩

private lemma card_pathSubEdgeFinset {d k : ℕ} {v : Fin d → ℤ} (p : (intLatticeGraph d).Walk 0 v)
    (hp : p.length ≤ k) :
    (pathSubEdgeFinset p hp).card = (walkEdgeFinset p).card := by
  rw [pathSubEdgeFinset, Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro a b hab
    exact Subtype.ext (congrArg (Subtype.val : boxEdgeFinset d k → _) hab)

private lemma sum_pathSubEdgeFinset {d k : ℕ} {v : Fin d → ℤ} (p : (intLatticeGraph d).Walk 0 v)
    (hp : p.length ≤ k) (t : (intLatticeGraph d).edgeSet → ℝ) :
    ∑ e ∈ pathSubEdgeFinset p hp, t e.1 = ∑ e ∈ walkEdgeFinset p, t e := by
  rw [pathSubEdgeFinset, Finset.sum_image]
  · exact Finset.sum_attach (walkEdgeFinset p) t
  · intro a _ b _ hab
    exact Subtype.ext (congrArg (Subtype.val : boxEdgeFinset d k → _) hab)

/-- The finite collection of edge subsets of `boxEdgeFinset d k` realized by
self-avoiding paths from $0$ to $(n, \mathbf{0})$ of length at most $k$. -/
def constrainedPathEdgeSets (d : ℕ) (hd : 0 < d) (n k : ℕ) :
    Finset (Finset (boxEdgeFinset d k)) :=
  (constrainedPathFinset d hd n k).attach.image fun p ↦
    pathSubEdgeFinset p.1 (mem_constrainedPathFinset.mp p.2).2

/-- Definitional unfolding of `constrainedPathEdgeSets`. -/
lemma constrainedPathEdgeSets_def (d : ℕ) (hd : 0 < d) (n k : ℕ) :
    constrainedPathEdgeSets d hd n k =
      (constrainedPathFinset d hd n k).attach.image fun p ↦
        (walkEdgeFinset p.1).attach.image fun e ↦
          ⟨e.1, walkEdgeFinset_subset_boxEdgeFinset p.1
            (mem_constrainedPathFinset.mp p.2).2 e.2⟩ := by rfl

/-- For $n \le k$, `constrainedPathEdgeSets d hd n k` is nonempty. -/
theorem constrainedPathEdgeSets_nonempty (d : ℕ) (hd : 0 < d) {n k : ℕ} (h : n ≤ k) :
    (constrainedPathEdgeSets d hd n k).Nonempty := by
  rw [constrainedPathEdgeSets]
  exact ((constrainedPathFinset_nonempty d hd h).attach).image _

/-- Membership characterization for `constrainedPathEdgeSets`: an edge subset
$S \subseteq \mathrm{boxEdgeFinset}(d, k)$ belongs to `constrainedPathEdgeSets d hd n k` if and
only if it equals the edge set of some path $p \in \mathrm{constrainedPathFinset}\;d\;hd\;n\;k$. -/
theorem mem_constrainedPathEdgeSets_iff {d : ℕ} {hd : 0 < d} {n k : ℕ}
    {S : Finset (boxEdgeFinset d k)} :
    S ∈ constrainedPathEdgeSets d hd n k ↔
      ∃ p ∈ constrainedPathFinset d hd n k,
        ∀ e : boxEdgeFinset d k, e ∈ S ↔ e.1 ∈ walkEdgeFinset p := by
  rw [constrainedPathEdgeSets, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp⟩, _, rfl⟩
    exact ⟨p, hp, fun e ↦ mem_pathSubEdgeFinset p _ e⟩
  · rintro ⟨p, hp, hiff⟩
    refine ⟨⟨p, hp⟩, Finset.mem_attach _ _, Finset.ext fun e ↦ ?_⟩
    rw [mem_pathSubEdgeFinset, hiff]

/-- Every edge set $S \in \mathrm{constrainedPathEdgeSets}\;d\;hd\;n\;k$ comes from a path
$p \in \mathrm{constrainedPathFinset}\;d\;hd\;n\;k$ with $|S| = p.\mathrm{length}$ and
$\sum_{e \in S} t(e) = T(p)$ for every edge weight function $t$. -/
theorem exists_path_of_mem_constrainedPathEdgeSets {d : ℕ} {hd : 0 < d} {n k : ℕ}
    {S : Finset (boxEdgeFinset d k)} (hS : S ∈ constrainedPathEdgeSets d hd n k) :
    ∃ p ∈ constrainedPathFinset d hd n k,
      S.card = p.length ∧
        ∀ t : (intLatticeGraph d).edgeSet → ℝ, ∑ e ∈ S, t e.1 = walkPassageTime t p := by
  rw [constrainedPathEdgeSets, Finset.mem_image] at hS
  rcases hS with ⟨⟨p, hp⟩, _, rfl⟩
  have hpath := (mem_constrainedPathFinset.mp hp).1
  have hlen := (mem_constrainedPathFinset.mp hp).2
  refine ⟨p, hp, ?_, fun t ↦ ?_⟩
  · rw [card_pathSubEdgeFinset p hlen, card_walkEdgeFinset_of_isPath hpath]
  · rw [sum_pathSubEdgeFinset p hlen t, walkPassageTime_eq_sum_walkEdgeFinset t hpath]

end BoxesAndConstrainedPaths

/-! ### Section 4: Constrained, Unconstrained, and Axis-to-Axis Passage Times -/

section PassageTimes

/-- The $k$-constrained minimum passage time $T_n(k) = \min_{\pi} T(\pi)$ over all self-avoiding
paths $\pi$ from $0$ to $(n, \mathbf{0})$ of length at most $k$ (and $0$ when $k < n$, where no
such path exists). -/
noncomputable def constrainedPassageTime (d : ℕ) (hd : 0 < d) (n k : ℕ)
    (t : (intLatticeGraph d).edgeSet → ℝ) : ℝ :=
  if h : n ≤ k then
    ((constrainedPathFinset d hd n k).image (walkPassageTime t)).min'
      ((constrainedPathFinset_nonempty d hd h).image _)
  else
    0

/-- Definitional unfolding of `constrainedPassageTime`. -/
lemma constrainedPassageTime_def (d : ℕ) (hd : 0 < d) (n k : ℕ)
    (t : (intLatticeGraph d).edgeSet → ℝ) :
    constrainedPassageTime d hd n k t =
      if h : n ≤ k then
        ((constrainedPathFinset d hd n k).image (walkPassageTime t)).min'
          ((constrainedPathFinset_nonempty d hd h).image _)
      else
        0 := by rfl

/-- For $n \le k$, `constrainedPassageTime` equals the finite minimum of
`walkPassageTime t` over `constrainedPathFinset d hd n k`. -/
lemma constrainedPassageTime_eq_min' (d : ℕ) (hd : 0 < d) {n k : ℕ} (h : n ≤ k)
    (t : (intLatticeGraph d).edgeSet → ℝ) :
    constrainedPassageTime d hd n k t =
      ((constrainedPathFinset d hd n k).image (walkPassageTime t)).min'
        ((constrainedPathFinset_nonempty d hd h).image _) := by
  simp [constrainedPassageTime_def, h]

/-- For $n \le k$, `constrainedPassageTime` equals the finite minimum of edge-set weight
sums over `constrainedPathEdgeSets d hd n k`. -/
theorem constrainedPassageTime_eq_min'_edgeSets (d : ℕ) (hd : 0 < d) {n k : ℕ} (h : n ≤ k)
    (t : (intLatticeGraph d).edgeSet → ℝ) :
    constrainedPassageTime d hd n k t =
      ((constrainedPathEdgeSets d hd n k).image (fun S ↦ ∑ e ∈ S, t e.1)).min'
        ((constrainedPathEdgeSets_nonempty d hd h).image _) := by
  rw [constrainedPassageTime_eq_min' d hd h t]
  have himg : (constrainedPathFinset d hd n k).image (walkPassageTime t) =
      (constrainedPathEdgeSets d hd n k).image (fun S ↦ ∑ e ∈ S, t e.1) := by
    ext r
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpath := (mem_constrainedPathFinset.mp hp).1
      have hlen := (mem_constrainedPathFinset.mp hp).2
      refine ⟨pathSubEdgeFinset p hlen, ?_, ?_⟩
      · rw [constrainedPathEdgeSets, Finset.mem_image]
        exact ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
      · rw [sum_pathSubEdgeFinset p hlen t, walkPassageTime_eq_sum_walkEdgeFinset t hpath]
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨p, hp, _, hsum⟩ := exists_path_of_mem_constrainedPathEdgeSets hS
      exact ⟨p, hp, (hsum t).symm⟩
  congr 1

/-- For any self-avoiding path $p$ from $0$ to $(n, \mathbf{0})$ of length at most $k$,
$T_n(k) \le T(p)$. -/
lemma constrainedPassageTime_le_walkPassageTime {d : ℕ} {hd : 0 < d} {n k : ℕ}
    (t : (intLatticeGraph d).edgeSet → ℝ) {p : (intLatticeGraph d).Walk 0 (axisTarget d hd n)}
    (hp : p.IsPath) (hlen : p.length ≤ k) :
    constrainedPassageTime d hd n k t ≤ walkPassageTime t p := by
  have hnk : n ≤ k := (le_length_of_walk_axisTarget p).trans hlen
  rw [constrainedPassageTime_eq_min' d hd hnk t]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, mem_constrainedPathFinset.mpr ⟨hp, hlen⟩, rfl⟩)

/-- For $n \le k$, $T_n(k) \le \sum_{i=0}^{n-1} t(f_i)$. -/
lemma constrainedPassageTime_le_horizSum (d : ℕ) (hd : 0 < d) {n k : ℕ} (h : n ≤ k)
    (t : (intLatticeGraph d).edgeSet → ℝ) :
    constrainedPassageTime d hd n k t ≤ ∑ i ∈ Finset.range n, t (horizEdge d hd i) := by
  rw [← walkPassageTime_horizPathFromOrigin d hd t n]
  exact constrainedPassageTime_le_walkPassageTime t (horizPathFromOrigin_isPath d hd n)
    (by simpa using h)

/-- For $n \le k$, there exists a self-avoiding path
$p \in \mathrm{constrainedPathFinset}\;d\;hd\;n\;k$ attaining $T_n(k) = T(p)$. -/
theorem exists_mem_constrainedPathFinset_eq (d : ℕ) (hd : 0 < d) {n k : ℕ} (h : n ≤ k)
    (t : (intLatticeGraph d).edgeSet → ℝ) :
    ∃ p ∈ constrainedPathFinset d hd n k,
      walkPassageTime t p = constrainedPassageTime d hd n k t := by
  rw [constrainedPassageTime_eq_min' d hd h t]
  have hmem := Finset.min'_mem ((constrainedPathFinset d hd n k).image (walkPassageTime t))
    ((constrainedPathFinset_nonempty d hd h).image _)
  exact Finset.mem_image.mp hmem

/-- For $n \le k_1 \le k_2$, the constrained minimum passage time is antitone in the constraint:
$T_n(k_2) \le T_n(k_1)$. -/
lemma constrainedPassageTime_antitone (d : ℕ) (hd : 0 < d) {n k₁ k₂ : ℕ}
    (hnk₁ : n ≤ k₁) (hk : k₁ ≤ k₂) (t : (intLatticeGraph d).edgeSet → ℝ) :
    constrainedPassageTime d hd n k₂ t ≤ constrainedPassageTime d hd n k₁ t := by
  obtain ⟨p, hp, hEq⟩ := exists_mem_constrainedPathFinset_eq d hd hnk₁ t
  rw [← hEq]
  have hp' := mem_constrainedPathFinset.mp hp
  exact constrainedPassageTime_le_walkPassageTime t hp'.1 (hp'.2.trans hk)

/-- Nonnegativity of `constrainedPassageTime` when all edge weights are nonnegative. -/
lemma constrainedPassageTime_nonneg (d : ℕ) (hd : 0 < d) (n k : ℕ)
    {t : (intLatticeGraph d).edgeSet → ℝ} (ht : ∀ e, 0 ≤ t e) :
    0 ≤ constrainedPassageTime d hd n k t := by
  by_cases h : n ≤ k
  · obtain ⟨p, _, hEq⟩ := exists_mem_constrainedPathFinset_eq d hd h t
    rw [← hEq]
    exact walkPassageTime_nonneg ht p
  · simp [constrainedPassageTime_def, h]

/-- The unconstrained minimum passage time $T_n = \inf_{k \ge 0} T_n(n + k)$ between the origin
and $(n, \mathbf{0})$. -/
noncomputable def unconstrainedPassageTime (d : ℕ) (hd : 0 < d) (n : ℕ)
    (t : (intLatticeGraph d).edgeSet → ℝ) : ℝ :=
  ⨅ k : ℕ, constrainedPassageTime d hd n (n + k) t

/-- Definitional unfolding of `unconstrainedPassageTime`. -/
lemma unconstrainedPassageTime_def (d : ℕ) (hd : 0 < d) (n : ℕ)
    (t : (intLatticeGraph d).edgeSet → ℝ) :
    unconstrainedPassageTime d hd n t = ⨅ k : ℕ, constrainedPassageTime d hd n (n + k) t := by
  rfl

/-- When all edge weights are nonnegative, `unconstrainedPassageTime` equals the
infimum of $T(p)$ over all self-avoiding paths $p$ from $0$ to $(n, \mathbf{0})$. -/
theorem unconstrainedPassageTime_eq_sInf_paths (d : ℕ) (hd : 0 < d) (n : ℕ)
    {t : (intLatticeGraph d).edgeSet → ℝ} (ht : ∀ e, 0 ≤ t e) :
    unconstrainedPassageTime d hd n t =
      sInf {r : ℝ | ∃ p : (intLatticeGraph d).Walk 0 (axisTarget d hd n),
        p.IsPath ∧ r = walkPassageTime t p} := by
  let S : Set ℝ := {r : ℝ | ∃ p : (intLatticeGraph d).Walk 0 (axisTarget d hd n),
    p.IsPath ∧ r = walkPassageTime t p}
  have hS_ne : S.Nonempty :=
    ⟨walkPassageTime t (horizPathFromOrigin d hd n), horizPathFromOrigin d hd n,
      horizPathFromOrigin_isPath d hd n, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro r ⟨p, _, rfl⟩; exact walkPassageTime_nonneg ht p⟩
  have hrange_bdd : BddBelow (Set.range fun k : ℕ ↦ constrainedPassageTime d hd n (n + k) t) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact constrainedPassageTime_nonneg d hd n (n + k) ht⟩
  apply le_antisymm
  · refine le_csInf hS_ne ?_
    rintro r ⟨p, hp, rfl⟩
    have hnk : n ≤ p.length := le_length_of_walk_axisTarget p
    have hle : constrainedPassageTime d hd n (n + (p.length - n)) t ≤ walkPassageTime t p :=
      constrainedPassageTime_le_walkPassageTime t hp (by omega)
    exact (ciInf_le hrange_bdd (p.length - n)).trans hle
  · rw [unconstrainedPassageTime_def]
    refine le_ciInf fun k ↦ ?_
    obtain ⟨p, hp, hEq⟩ := exists_mem_constrainedPathFinset_eq d hd (Nat.le_add_right n k) t
    rw [← hEq]
    exact csInf_le hS_bdd ⟨p, (mem_constrainedPathFinset.mp hp).1, rfl⟩

/-- For nonnegative edge weights and $n \le k$, $T_n \le T_n(k)$. -/
lemma unconstrainedPassageTime_le_constrainedPassageTime (d : ℕ) (hd : 0 < d) {n k : ℕ}
    (h : n ≤ k) {t : (intLatticeGraph d).edgeSet → ℝ} (ht : ∀ e, 0 ≤ t e) :
    unconstrainedPassageTime d hd n t ≤ constrainedPassageTime d hd n k t := by
  have hrange_bdd : BddBelow (Set.range fun m : ℕ ↦ constrainedPassageTime d hd n (n + m) t) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact constrainedPassageTime_nonneg d hd n (n + m) ht⟩
  have hEq : n + (k - n) = k := Nat.add_sub_of_le h
  simpa [unconstrainedPassageTime_def, hEq] using ciInf_le hrange_bdd (k - n)

/-- For nonnegative edge weights and any walk $p$ from $0$ to $(n, \mathbf{0})$ (not necessarily
self-avoiding), $T_n \le T(p)$. -/
lemma unconstrainedPassageTime_le_walkPassageTime {d : ℕ} {hd : 0 < d} {n : ℕ}
    {t : (intLatticeGraph d).edgeSet → ℝ} (ht : ∀ e, 0 ≤ t e)
    (p : (intLatticeGraph d).Walk 0 (axisTarget d hd n)) :
    unconstrainedPassageTime d hd n t ≤ walkPassageTime t p := by
  have hpath := p.toPath.2
  have hnk : n ≤ p.toPath.1.length := le_length_of_walk_axisTarget p.toPath.1
  calc
    unconstrainedPassageTime d hd n t ≤ constrainedPassageTime d hd n p.toPath.1.length t :=
      unconstrainedPassageTime_le_constrainedPassageTime d hd hnk ht
    _ ≤ walkPassageTime t p.toPath.1 :=
      constrainedPassageTime_le_walkPassageTime t hpath le_rfl
    _ ≤ walkPassageTime t p := walkPassageTime_toPath_le ht p

/-- For nonnegative edge weights, $T_n \le \sum_{i=0}^{n-1} t(f_i)$. -/
lemma unconstrainedPassageTime_le_horizSum (d : ℕ) (hd : 0 < d) (n : ℕ)
    {t : (intLatticeGraph d).edgeSet → ℝ} (ht : ∀ e, 0 ≤ t e) :
    unconstrainedPassageTime d hd n t ≤ ∑ i ∈ Finset.range n, t (horizEdge d hd i) := by
  rw [← walkPassageTime_horizPathFromOrigin d hd t n]
  exact unconstrainedPassageTime_le_walkPassageTime ht (horizPathFromOrigin d hd n)

/-- Nonnegativity of `unconstrainedPassageTime` when all edge weights are
nonnegative. -/
lemma unconstrainedPassageTime_nonneg (d : ℕ) (hd : 0 < d) (n : ℕ)
    {t : (intLatticeGraph d).edgeSet → ℝ} (ht : ∀ e, 0 ≤ t e) :
    0 ≤ unconstrainedPassageTime d hd n t := by
  rw [unconstrainedPassageTime_def]
  exact Real.iInf_nonneg fun k ↦ constrainedPassageTime_nonneg d hd n (n + k) ht

/-- Monotone convergence $T_n(k) \downarrow T_n$ as $k \to \infty$ for nonnegative edge weights. -/
theorem tendsto_constrainedPassageTime_atTop (d : ℕ) (hd : 0 < d) (n : ℕ)
    {t : (intLatticeGraph d).edgeSet → ℝ} (ht : ∀ e, 0 ≤ t e) :
    Filter.Tendsto (fun k : ℕ ↦ constrainedPassageTime d hd n k t) Filter.atTop
      (nhds (unconstrainedPassageTime d hd n t)) := by
  have hanti : Antitone (fun m : ℕ ↦ constrainedPassageTime d hd n (n + m) t) := fun a b hab ↦
    constrainedPassageTime_antitone d hd (Nat.le_add_right n a) (Nat.add_le_add_left hab n) t
  have hbdd : BddBelow (Set.range fun m : ℕ ↦ constrainedPassageTime d hd n (n + m) t) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact constrainedPassageTime_nonneg d hd n (n + m) ht⟩
  have hshift := tendsto_atTop_ciInf hanti hbdd
  rw [← Filter.tendsto_add_atTop_iff_nat n]
  have hEq : (fun m : ℕ ↦ constrainedPassageTime d hd n (m + n) t) =
      fun m : ℕ ↦ constrainedPassageTime d hd n (n + m) t := by
    funext m
    rw [add_comm]
  rw [hEq, unconstrainedPassageTime_def]
  exact hshift

/-- If $n \le k$ and every self-avoiding path from $0$ to $(n, \mathbf{0})$ of length greater than
$k$ has passage time at least $T_n(k)$, then $T_n = T_n(k)$. -/
theorem unconstrainedPassageTime_eq_constrainedPassageTime_of_forall_long_ge
    (d : ℕ) (hd : 0 < d) {n k : ℕ} (h : n ≤ k) {t : (intLatticeGraph d).edgeSet → ℝ}
    (ht : ∀ e, 0 ≤ t e)
    (hlong : ∀ p : (intLatticeGraph d).Walk 0 (axisTarget d hd n),
      p.IsPath → k < p.length → constrainedPassageTime d hd n k t ≤ walkPassageTime t p) :
    unconstrainedPassageTime d hd n t = constrainedPassageTime d hd n k t := by
  apply le_antisymm (unconstrainedPassageTime_le_constrainedPassageTime d hd h ht)
  rw [unconstrainedPassageTime_eq_sInf_paths d hd n ht]
  refine le_csInf ⟨walkPassageTime t (horizPathFromOrigin d hd n),
    horizPathFromOrigin d hd n, horizPathFromOrigin_isPath d hd n, rfl⟩ ?_
  rintro r ⟨p, hp, rfl⟩
  by_cases hlen : p.length ≤ k
  · exact constrainedPassageTime_le_walkPassageTime t hp hlen
  · exact hlong p hp (Nat.lt_of_not_ge hlen)

/-- If every self-avoiding path from $0$ to $(n, \mathbf{0})$ has passage time at least $c$, then
$c \le T_n$. -/
theorem le_unconstrainedPassageTime_of_forall_path_ge (d : ℕ) (hd : 0 < d) (n : ℕ)
    {t : (intLatticeGraph d).edgeSet → ℝ} (ht : ∀ e, 0 ≤ t e) {c : ℝ}
    (hge : ∀ p : (intLatticeGraph d).Walk 0 (axisTarget d hd n),
      p.IsPath → c ≤ walkPassageTime t p) :
    c ≤ unconstrainedPassageTime d hd n t := by
  rw [unconstrainedPassageTime_eq_sInf_paths d hd n ht]
  refine le_csInf ⟨walkPassageTime t (horizPathFromOrigin d hd n),
    horizPathFromOrigin d hd n, horizPathFromOrigin_isPath d hd n, rfl⟩ ?_
  rintro r ⟨p, hp, rfl⟩
  exact hge p hp

/-- The unconstrained minimum passage time $T_{m,n}$ between the axis points $(m, \mathbf{0})$ and
$(n, \mathbf{0})$ in `SimpleGraph.intLatticeGraph d`. -/
noncomputable def axisPassageTime (d : ℕ) (hd : 0 < d) (m n : ℕ)
    (t : (intLatticeGraph d).edgeSet → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p : (intLatticeGraph d).Walk (axisTarget d hd m) (axisTarget d hd n),
    p.IsPath ∧ r = walkPassageTime t p}

/-- Definitional unfolding of `axisPassageTime`. -/
lemma axisPassageTime_def (d : ℕ) (hd : 0 < d) (m n : ℕ)
    (t : (intLatticeGraph d).edgeSet → ℝ) :
    axisPassageTime d hd m n t =
      sInf {r : ℝ | ∃ p : (intLatticeGraph d).Walk (axisTarget d hd m) (axisTarget d hd n),
        p.IsPath ∧ r = walkPassageTime t p} := by rfl

/-- Symmetry of the axis-to-axis minimum passage time: $T_{m,n} = T_{n,m}$. -/
theorem axisPassageTime_symm (d : ℕ) (hd : 0 < d) (m n : ℕ)
    (t : (intLatticeGraph d).edgeSet → ℝ) :
    axisPassageTime d hd m n t = axisPassageTime d hd n m t := by
  rw [axisPassageTime_def, axisPassageTime_def]
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.reverse, Walk.IsPath.reverse hp, (walkPassageTime_reverse t p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.reverse, Walk.IsPath.reverse hp, (walkPassageTime_reverse t p).symm⟩

/-- Upper bound for $T_{m,n}$ along the horizontal axis segment when $m \le n$ and edge weights are
nonnegative: $T_{m,n} \le \sum_{i=m}^{n-1} t(f_i)$. -/
theorem axisPassageTime_le_horizSum (d : ℕ) (hd : 0 < d) {m n : ℕ} (hmn : m ≤ n)
    {t : (intLatticeGraph d).edgeSet → ℝ} (ht : ∀ e, 0 ≤ t e) :
    axisPassageTime d hd m n t ≤ ∑ i ∈ Finset.Ico m n, t (horizEdge d hd i) := by
  rw [axisPassageTime_def, ← walkPassageTime_horizPath d hd t hmn]
  refine csInf_le ⟨0, ?_⟩ ⟨horizPath d hd m n hmn, horizPath_isPath d hd hmn, rfl⟩
  rintro _ ⟨p, _, rfl⟩
  exact walkPassageTime_nonneg ht p

/-- Subadditivity of the unconstrained minimum passage time: for nonnegative edge weights,
$T_n \le T_m + T_{m,n}$. -/
theorem unconstrainedPassageTime_le_add_axisPassageTime (d : ℕ) (hd : 0 < d) (m n : ℕ)
    {t : (intLatticeGraph d).edgeSet → ℝ} (ht : ∀ e, 0 ≤ t e) :
    unconstrainedPassageTime d hd n t ≤
      unconstrainedPassageTime d hd m t + axisPassageTime d hd m n t := by
  let S₁ : Set ℝ := {r : ℝ | ∃ p : (intLatticeGraph d).Walk 0 (axisTarget d hd m),
    p.IsPath ∧ r = walkPassageTime t p}
  let S₂ : Set ℝ := {r : ℝ | ∃ q : (intLatticeGraph d).Walk (axisTarget d hd m) (axisTarget d hd n),
    q.IsPath ∧ r = walkPassageTime t q}
  have hS₁_ne : S₁.Nonempty :=
    ⟨walkPassageTime t (horizPathFromOrigin d hd m), horizPathFromOrigin d hd m,
      horizPathFromOrigin_isPath d hd m, rfl⟩
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨w⟩ := (connected_intLatticeGraph d) (axisTarget d hd m) (axisTarget d hd n)
    exact ⟨walkPassageTime t w.toPath.1, w.toPath.1, w.toPath.2, rfl⟩
  have hle_sum : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₂, unconstrainedPassageTime d hd n t ≤ r₁ + r₂ := by
    rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩
    calc
      unconstrainedPassageTime d hd n t ≤ walkPassageTime t (p.append q) :=
        unconstrainedPassageTime_le_walkPassageTime ht (p.append q)
      _ = walkPassageTime t p + walkPassageTime t q := walkPassageTime_append t p q
  have h1 : ∀ r₁ ∈ S₁, unconstrainedPassageTime d hd n t - r₁ ≤ axisPassageTime d hd m n t := by
    intro r₁ hr₁
    rw [axisPassageTime_def]
    refine le_csInf hS₂_ne fun r₂ hr₂ ↦ ?_
    linarith [hle_sum r₁ hr₁ r₂ hr₂]
  have h2 : unconstrainedPassageTime d hd n t - axisPassageTime d hd m n t ≤
      unconstrainedPassageTime d hd m t := by
    rw [unconstrainedPassageTime_eq_sInf_paths d hd m ht]
    refine le_csInf hS₁_ne fun r₁ hr₁ ↦ ?_
    linarith [h1 r₁ hr₁]
  linarith

/-- Symmetric subadditivity bound: for nonnegative edge weights, $|T_n - T_m| \le T_{m,n}$. -/
theorem abs_unconstrainedPassageTime_sub_le (d : ℕ) (hd : 0 < d) (m n : ℕ)
    {t : (intLatticeGraph d).edgeSet → ℝ} (ht : ∀ e, 0 ≤ t e) :
    |unconstrainedPassageTime d hd n t - unconstrainedPassageTime d hd m t| ≤
      axisPassageTime d hd m n t := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [unconstrainedPassageTime_le_add_axisPassageTime d hd m n ht]
  · have h := unconstrainedPassageTime_le_add_axisPassageTime d hd n m ht
    rw [axisPassageTime_symm d hd n m t] at h
    linarith

end PassageTimes

/-! ### Section 5: Measurability of Walk and Minimum Passage Times -/

section Measurability

/-- For any fixed walk $p$ in `SimpleGraph.intLatticeGraph d`, the map $t \mapsto T(p)$ is
measurable with respect to the product $\sigma$-algebra on `(intLatticeGraph d).edgeSet → ℝ`. -/
theorem measurable_walkPassageTime {d : ℕ} {u v : Fin d → ℤ} (p : (intLatticeGraph d).Walk u v) :
    Measurable (fun t : (intLatticeGraph d).edgeSet → ℝ ↦ walkPassageTime t p) := by
  induction p with
  | nil => exact measurable_const
  | cons h q ih =>
    simp only [walkPassageTime_cons]
    exact (measurable_pi_apply _).add ih

/-- The $k$-constrained minimum passage time $t \mapsto T_n(k)$ is measurable with respect to the
product $\sigma$-algebra on `(intLatticeGraph d).edgeSet → ℝ`. -/
theorem measurable_constrainedPassageTime (d : ℕ) (hd : 0 < d) (n k : ℕ) :
    Measurable (fun t : (intLatticeGraph d).edgeSet → ℝ ↦ constrainedPassageTime d hd n k t) := by
  by_cases h : n ≤ k
  · have hEq : (fun t : (intLatticeGraph d).edgeSet → ℝ ↦ constrainedPassageTime d hd n k t) =
        (constrainedPathFinset d hd n k).inf' (constrainedPathFinset_nonempty d hd h)
          (fun p t ↦ walkPassageTime t p) := by
      funext t
      rw [constrainedPassageTime_eq_min' d hd h t, Finset.min'_eq_inf', Finset.inf'_image,
        Finset.inf'_apply]
      rfl
    rw [hEq]
    exact Finset.inf'_induction (constrainedPathFinset_nonempty d hd h)
      (fun p t ↦ walkPassageTime t p) (fun _ hf _ hg ↦ hf.inf hg)
      (fun p _ ↦ measurable_walkPassageTime p)
  · simp [constrainedPassageTime_def, h, measurable_const]

/-- The unconstrained minimum passage time $t \mapsto T_n$ is measurable with respect to the
product $\sigma$-algebra on `(intLatticeGraph d).edgeSet → ℝ`. -/
theorem measurable_unconstrainedPassageTime (d : ℕ) (hd : 0 < d) (n : ℕ) :
    Measurable (fun t : (intLatticeGraph d).edgeSet → ℝ ↦ unconstrainedPassageTime d hd n t) :=
  Measurable.iInf fun k ↦ measurable_constrainedPassageTime d hd n (n + k)

end Measurability

end Papers.arxiv_2301_04800
