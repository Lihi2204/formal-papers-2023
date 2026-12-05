module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v1),
   https://arxiv.org/abs/2309.07964v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_07964.BlockGadget
public import Papers.arxiv_2309_07964.WalkPartitions

/-!
# Glued Multi-Block Lower-Bound Gadget (`arXiv:2309.07964v1`, Section 3)

Series-glued lower-bound graphs formed from `k` repaired block gadgets `H(m_j, M + 1)`
identified at spine endpoints, the canonical chord-avoiding spine replacement path
`gluedCanonicalWalk`, half-arc boundary indices `gluedHalfArcIdx`, and the half-arc fault
lower bound `\label{lem:halfarc}`.

## Main declarations

- `Papers.arxiv_2309_07964.gluedOffset` and `Papers.arxiv_2309_07964.GluedVert`: spine
  offsets and vertex type for `k` series-glued blocks.
- `Papers.arxiv_2309_07964.gluedGraph` and `Papers.arxiv_2309_07964.gluedChordSet`: the
  glued graph across `k` blocks and the global set of all chord faults.
- `Papers.arxiv_2309_07964.gluedCanonicalWalk`,
  `Papers.arxiv_2309_07964.gluedCanonicalWalk_isReplacementPath`, and
  `Papers.arxiv_2309_07964.gluedCanonicalWalk_isFaultReplacement`: the canonical spine walk
  avoiding `gluedChordSet` is an `f`-fault replacement path.
- `Papers.arxiv_2309_07964.gluedHalfArcIdx`: half-arc boundary indices along
  `gluedCanonicalWalk`.
- `Papers.arxiv_2309_07964.gluedHalfArc_faults_ge`: every replacement subwalk spanning a
  half-arc of block `j` with at most `M` faults must fault at least `ms j - 1` chords.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.07964v1`, Section 3):
- Section 3 multi-`k` glued construction and `\label{lem:halfarc}`: `gluedGraph`,
  `gluedCanonicalWalk`, `gluedHalfArcIdx`, `gluedHalfArc_faults_ge`.

## Formalization Notes

See `README.md#formalization-notes` for the indexing and spine-multiplicity repairs
inherited from `BlockGadget`.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section GluedGraph

private lemma pow_two_ge_of_le {a b : ℕ} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) hab

/-- Cumulative spine step offsets `offset j` across `k` series-glued blocks with chord counts
`ms : Fin k → ℕ`. -/
def gluedOffset {k : ℕ} (ms : Fin k → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => gluedOffset ms j + if hj : j < k then blockSpineLen (ms ⟨j, hj⟩) - 1 else 0

@[simp]
lemma gluedOffset_zero {k : ℕ} (ms : Fin k → ℕ) : gluedOffset ms 0 = 0 := rfl

lemma gluedOffset_succ {k : ℕ} (ms : Fin k → ℕ) (j : ℕ) (hj : j < k) :
    gluedOffset ms (j + 1) = gluedOffset ms j + (blockSpineLen (ms ⟨j, hj⟩) - 1) := by
  simp [gluedOffset, hj]

lemma gluedOffset_mono {k : ℕ} (ms : Fin k → ℕ) : ∀ a b : ℕ, a ≤ b →
    gluedOffset ms a ≤ gluedOffset ms b := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

/-- Vertex type of `k` series-glued block gadgets with `M` parallel midpoints per spine step:
`Sum.inl s` is the global spine vertex `s` (`0 ≤ s ≤ gluedOffset ms k`), and
`Sum.inr ⟨j, idx, r⟩` is the `r`-th midpoint of step `idx` in block `j`. -/
abbrev GluedVert {k : ℕ} (ms : Fin k → ℕ) (M : ℕ) : Type :=
  Fin (gluedOffset ms k + 1) ⊕
    (Σ j : Fin k, Fin (blockSpineLen (ms j) - 1) × Fin M)

/-- Spine index bound showing `toGluedVert` maps spine vertices of block `j` into
`Fin (gluedOffset ms k + 1)`. -/
lemma toGluedVert_lt {k : ℕ} (ms : Fin k → ℕ) (j : Fin k)
    (i : Fin (blockSpineLen (ms j))) :
    gluedOffset ms j.1 + i.1 < gluedOffset ms k + 1 := by
  have h1 : gluedOffset ms (j.1 + 1) ≤ gluedOffset ms k :=
    gluedOffset_mono ms (j.1 + 1) k j.2
  rw [gluedOffset_succ ms j.1 j.2, Fin.eta] at h1
  omega

/-- Map a vertex of block `j` into the glued graph vertex type. -/
def toGluedVert {k : ℕ} (ms : Fin k → ℕ) (M : ℕ) (j : Fin k) :
    BlockVert (ms j) M → GluedVert ms M
  | Sum.inl i => Sum.inl ⟨gluedOffset ms j.1 + i.1, toGluedVert_lt ms j i⟩
  | Sum.inr (i, r) => Sum.inr ⟨j, i, r⟩

@[simp]
lemma toGluedVert_inl {k : ℕ} (ms : Fin k → ℕ) (M : ℕ) (j : Fin k)
    (i : Fin (blockSpineLen (ms j))) :
    toGluedVert ms M j (Sum.inl i) =
      Sum.inl ⟨gluedOffset ms j.1 + i.1, toGluedVert_lt ms j i⟩ := rfl

@[simp]
lemma toGluedVert_inr {k : ℕ} (ms : Fin k → ℕ) (M : ℕ) (j : Fin k)
    (i : Fin (blockSpineLen (ms j) - 1)) (r : Fin M) :
    toGluedVert ms M j (Sum.inr (i, r)) = Sum.inr ⟨j, i, r⟩ := rfl

lemma toGluedVert_injective {k : ℕ} (ms : Fin k → ℕ) (M : ℕ) (j : Fin k) :
    Function.Injective (toGluedVert ms M j) := by
  intro x y h
  cases x with
  | inl ix =>
    cases y with
    | inl iy =>
      simp only [toGluedVert_inl, Sum.inl.injEq, Fin.ext_iff] at h
      exact congrArg Sum.inl (Fin.ext (by omega))
    | inr py =>
      rcases py with ⟨iy, ry⟩
      simp at h
  | inr px =>
    rcases px with ⟨ix, rx⟩
    cases y with
    | inl iy => simp at h
    | inr py =>
      rcases py with ⟨iy, ry⟩
      simp only [toGluedVert_inr, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
      rw [h.2.1, h.2.2]

/-- Map an edge of block `j` into the glued graph edge space. -/
def toGluedEdge {k : ℕ} (ms : Fin k → ℕ) (M : ℕ) (j : Fin k) :
    Sym2 (BlockVert (ms j) M) → Sym2 (GluedVert ms M) :=
  Sym2.map (toGluedVert ms M j)

lemma toGluedEdge_def {k : ℕ} (ms : Fin k → ℕ) (M : ℕ) (j : Fin k)
    (e : Sym2 (BlockVert (ms j) M)) :
    toGluedEdge ms M j e = Sym2.map (toGluedVert ms M j) e := rfl

lemma toGluedEdge_injective {k : ℕ} (ms : Fin k → ℕ) (M : ℕ) (j : Fin k) :
    Function.Injective (toGluedEdge ms M j) :=
  Sym2.map.injective (toGluedVert_injective ms M j)

/-- Adjacency predicate for the glued lower-bound graph across `k` blocks. -/
def gluedAdj {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ)
    (x y : GluedVert ms M) : Prop :=
  ∃ (j : Fin k) (u v : BlockVert (ms j) M),
    (blockGraph (ms j) M (hms j)).Adj u v ∧
      toGluedVert ms M j u = x ∧ toGluedVert ms M j v = y

lemma gluedAdj_def {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ)
    (x y : GluedVert ms M) :
    gluedAdj ms hms M x y =
      (∃ (j : Fin k) (u v : BlockVert (ms j) M),
        (blockGraph (ms j) M (hms j)).Adj u v ∧
          toGluedVert ms M j u = x ∧ toGluedVert ms M j v = y) := rfl

/-- Glued lower-bound graph obtained by identifying the right endpoint of block `j` with the
left endpoint of block `j + 1`, with `M + 1` parallel midpoints per spine step. -/
def gluedGraph {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ) :
    SimpleGraph (GluedVert ms (M + 1)) where
  Adj := gluedAdj ms hms (M + 1)
  symm := ⟨fun _ _ ⟨j, u, v, hadj, hx, hy⟩ ↦ ⟨j, v, u, hadj.symm, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨j, _, _, hadj, hx, hy⟩ ↦
    hadj.ne (toGluedVert_injective ms (M + 1) j (hx.trans hy.symm))⟩

@[simp, grind =]
lemma gluedGraph_adj {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ)
    (x y : GluedVert ms (M + 1)) :
    (gluedGraph ms hms M).Adj x y ↔ gluedAdj ms hms (M + 1) x y := Iff.rfl

/-- Pullback of a global fault set `F'` to block `j`. -/
def blockFaultPullback {k : ℕ} (ms : Fin k → ℕ) (M : ℕ) (j : Fin k)
    (F' : Finset (Sym2 (GluedVert ms (M + 1)))) :
    Finset (Sym2 (BlockVert (ms j) (M + 1))) := by
  classical
  exact Finset.univ.filter fun e ↦ toGluedEdge ms (M + 1) j e ∈ F'

lemma card_blockFaultPullback_le {k : ℕ} (ms : Fin k → ℕ) (M : ℕ) (j : Fin k)
    (F' : Finset (Sym2 (GluedVert ms (M + 1)))) :
    (blockFaultPullback ms M j F').card ≤ F'.card := by
  classical
  have hsub : (blockFaultPullback ms M j F').image (toGluedEdge ms (M + 1) j) ⊆ F' := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp he₀).2
  rw [← Finset.card_image_of_injective _ (toGluedEdge_injective ms (M + 1) j)]
  exact Finset.card_le_card hsub

/-- Lift a walk in `(blockGraph (ms j) (M + 1) _).deleteEdges (blockFaultPullback ms M j F')`
into `(gluedGraph ms hms M).deleteEdges F'`. -/
def liftBlockWalkAvoid {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ) (j : Fin k)
    (F' : Finset (Sym2 (GluedVert ms (M + 1)))) :
    ∀ {u v : BlockVert (ms j) (M + 1)},
      ((blockGraph (ms j) (M + 1) (hms j)).deleteEdges
        (blockFaultPullback ms M j F' : Set (Sym2 (BlockVert (ms j) (M + 1))))).Walk u v →
      ((gluedGraph ms hms M).deleteEdges (F' : Set (Sym2 (GluedVert ms (M + 1))))).Walk
        (toGluedVert ms (M + 1) j u) (toGluedVert ms (M + 1) j v)
  | _, _, .nil => .nil
  | u, _, .cons (v := z) hadj w =>
    let hadj' := SimpleGraph.deleteEdges_adj.mp hadj
    let hglued : (gluedGraph ms hms M).Adj
        (toGluedVert ms (M + 1) j u) (toGluedVert ms (M + 1) j z) :=
      ⟨j, u, z, hadj'.1, rfl, rfl⟩
    let hnot : s(toGluedVert ms (M + 1) j u, toGluedVert ms (M + 1) j z) ∉
        (F' : Set (Sym2 (GluedVert ms (M + 1)))) := fun hmem ↦ hadj'.2 (by
      rw [Finset.mem_coe, blockFaultPullback, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hmem⟩)
    .cons (SimpleGraph.deleteEdges_adj.mpr ⟨hglued, hnot⟩)
      (liftBlockWalkAvoid ms hms M j F' w)

@[simp]
lemma length_liftBlockWalkAvoid {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ)
    (j : Fin k) (F' : Finset (Sym2 (GluedVert ms (M + 1)))) :
    ∀ {u v : BlockVert (ms j) (M + 1)}
      (w : ((blockGraph (ms j) (M + 1) (hms j)).deleteEdges
        (blockFaultPullback ms M j F' : Set (Sym2 (BlockVert (ms j) (M + 1))))).Walk u v),
      (liftBlockWalkAvoid ms hms M j F' w).length = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => congrArg Nat.succ (length_liftBlockWalkAvoid ms hms M j F' w)

/-- Global fault set `F` of `gluedGraph ms hms M`, consisting of all chords across all
`k` blocks. -/
def gluedChordSet {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ) :
    Finset (Sym2 (GluedVert ms (M + 1))) :=
  (Finset.univ : Finset (Fin k)).biUnion fun j ↦
    (blockChordSet (ms j) (M + 1) (hms j)).image (toGluedEdge ms (M + 1) j)

lemma gluedChordSet_def {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ) :
    gluedChordSet ms hms M =
      (Finset.univ : Finset (Fin k)).biUnion fun j ↦
        (blockChordSet (ms j) (M + 1) (hms j)).image (toGluedEdge ms (M + 1) j) := rfl

lemma card_gluedChordSet_le {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ) :
    (gluedChordSet ms hms M).card ≤ ∑ j : Fin k, ms j := by
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ ?_)
  rw [Finset.card_image_of_injective _ (toGluedEdge_injective ms (M + 1) j),
    card_blockChordSet (ms j) (M + 1) (hms j)]

lemma gluedChordSet_subset_edgeSet {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ) :
    ∀ e ∈ gluedChordSet ms hms M, e ∈ (gluedGraph ms hms M).edgeSet := by
  intro e he
  obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hej
  rw [blockChordSet_def] at he₀
  obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp he₀
  exact ⟨j, _, _, blockGraph_adj_chord (hms j) idx, rfl, rfl⟩

/-- Potential function on `GluedVert ms (M + 1)` showing that every non-chord edge changes
potential by `±1`. -/
def gluedPotential {k : ℕ} (ms : Fin k → ℕ) (M : ℕ) : GluedVert ms (M + 1) → ℤ
  | Sum.inl s => 2 * (s.1 : ℤ)
  | Sum.inr ⟨j, idx, _⟩ => 2 * ((gluedOffset ms j.1 + idx.1 : ℕ) : ℤ) + 1

@[simp]
lemma gluedPotential_inl {k : ℕ} (ms : Fin k → ℕ) (M : ℕ) (s : Fin (gluedOffset ms k + 1)) :
    gluedPotential ms M (Sum.inl s) = 2 * (s.1 : ℤ) := rfl

@[simp]
lemma gluedPotential_inr {k : ℕ} (ms : Fin k → ℕ) (M : ℕ)
    (p : Σ j : Fin k, Fin (blockSpineLen (ms j) - 1) × Fin (M + 1)) :
    gluedPotential ms M (Sum.inr p) =
      2 * ((gluedOffset ms p.1.1 + p.2.1.1 : ℕ) : ℤ) + 1 := rfl

private lemma gluedPotential_nonChord_step {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j)
    (M : ℕ) {x y : GluedVert ms (M + 1)}
    (hadj : ((gluedGraph ms hms M).deleteEdges
      (gluedChordSet ms hms M : Set (Sym2 (GluedVert ms (M + 1))))).Adj x y) :
    gluedPotential ms M y - gluedPotential ms M x ≤ 1 := by
  obtain ⟨⟨j, u, v, hadj_uv, rfl, rfl⟩, hnot⟩ := SimpleGraph.deleteEdges_adj.mp hadj
  rcases hadj_uv with ⟨i, r, h1 | h2 | h3 | h4⟩ | ⟨idx, hchord⟩
  · rcases h1 with ⟨rfl, rfl⟩
    simp
  · rcases h2 with ⟨rfl, rfl⟩
    simp
  · rcases h3 with ⟨rfl, rfl⟩
    simp
    omega
  · rcases h4 with ⟨rfl, rfl⟩
    simp
    omega
  · exfalso
    apply hnot
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ?_⟩
    refine ⟨s(u, v), (blockChordSet_def (ms j) (M + 1) (hms j)).symm ▸
      Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, hchord.symm⟩, ?_⟩
    simp [toGluedEdge]

private lemma gluedPotential_walk_le {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ) :
    ∀ {x y : GluedVert ms (M + 1)}
      (w : ((gluedGraph ms hms M).deleteEdges
        (gluedChordSet ms hms M : Set (Sym2 (GluedVert ms (M + 1))))).Walk x y),
      gluedPotential ms M y - gluedPotential ms M x ≤ (w.length : ℤ)
  | _, _, .nil => by simp
  | _, _, .cons hadj w => by
    have h1 := gluedPotential_nonChord_step ms hms M hadj
    have h2 := gluedPotential_walk_le ms hms M w
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- Single chord-avoiding spine step walk of length `2` in block `j` of `gluedGraph`. -/
lemma exists_glued_step_walk_avoid_chords {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j)
    (M : ℕ) (j : Fin k) (i : Fin (blockSpineLen (ms j) - 1)) :
    ∃ w : ((gluedGraph ms hms M).deleteEdges
        (gluedChordSet ms hms M : Set (Sym2 (GluedVert ms (M + 1))))).Walk
        (toGluedVert ms (M + 1) j (Sum.inl ⟨i.1, by omega⟩))
        (toGluedVert ms (M + 1) j (Sum.inl ⟨i.1 + 1, by omega⟩)),
      w.length = 2 := by
  let u := toGluedVert ms (M + 1) j (Sum.inl ⟨i.1, by omega⟩)
  let m := toGluedVert ms (M + 1) j (Sum.inr (i, (0 : Fin (M + 1))))
  let v := toGluedVert ms (M + 1) j (Sum.inl ⟨i.1 + 1, by omega⟩)
  have hnot1 : s(u, m) ∉ (gluedChordSet ms hms M : Set (Sym2 (GluedVert ms (M + 1)))) := by
    intro hmem
    obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨e₀, he₀, heq⟩ := Finset.mem_image.mp hj'
    rw [blockChordSet_def] at he₀
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp he₀
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [m] at h
  have hnot2 : s(m, v) ∉ (gluedChordSet ms hms M : Set (Sym2 (GluedVert ms (M + 1)))) := by
    intro hmem
    obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨e₀, he₀, heq⟩ := Finset.mem_image.mp hj'
    rw [blockChordSet_def] at he₀
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp he₀
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> simp [m] at h
  have hadj1 : ((gluedGraph ms hms M).deleteEdges
      (gluedChordSet ms hms M : Set (Sym2 (GluedVert ms (M + 1))))).Adj u m :=
    SimpleGraph.deleteEdges_adj.mpr
      ⟨⟨j, _, _, blockGraph_adj_spine_left (hms j) i 0, rfl, rfl⟩, hnot1⟩
  have hadj2 : ((gluedGraph ms hms M).deleteEdges
      (gluedChordSet ms hms M : Set (Sym2 (GluedVert ms (M + 1))))).Adj m v :=
    SimpleGraph.deleteEdges_adj.mpr
      ⟨⟨j, _, _, blockGraph_adj_spine_right (hms j) i 0, rfl, rfl⟩, hnot2⟩
  exact ⟨Walk.cons hadj1 (Walk.cons hadj2 Walk.nil), rfl⟩

/-- Chord-avoiding spine walk of length `2 * (b - a)` within block `j` of `gluedGraph`. -/
lemma exists_glued_block_walk_avoid_chords {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j)
    (M : ℕ) (j : Fin k) :
    ∀ d a b : ℕ, b - a = d → (hab : a ≤ b) → (hb : b < blockSpineLen (ms j)) →
      ∃ w : ((gluedGraph ms hms M).deleteEdges
          (gluedChordSet ms hms M : Set (Sym2 (GluedVert ms (M + 1))))).Walk
          (toGluedVert ms (M + 1) j (Sum.inl ⟨a, by omega⟩))
          (toGluedVert ms (M + 1) j (Sum.inl ⟨b, hb⟩)),
        w.length = 2 * (b - a)
  | 0, a, b, hd, hab, hb => by
    have heq : a = b := by omega
    subst heq
    exact ⟨Walk.nil, by simp⟩
  | d + 1, a, b, hd, hab, hb => by
    have hab1 : a + 1 ≤ b := by omega
    obtain ⟨w₁, hw₁⟩ := exists_glued_step_walk_avoid_chords ms hms M j ⟨a, by omega⟩
    obtain ⟨w₂, hw₂⟩ := exists_glued_block_walk_avoid_chords ms hms M j d (a + 1) b
      (by omega) hab1 hb
    exact ⟨w₁.append w₂, by rw [Walk.length_append, hw₁, hw₂]; omega⟩

/-- Chord-avoiding spine prefix walk across the first `m` blocks of `gluedGraph`. -/
lemma exists_glued_prefix_walk_avoid_chords {k : ℕ} (ms : Fin k → ℕ)
    (hms : ∀ j, 2 ≤ ms j) (M : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k),
      ∃ w : ((gluedGraph ms hms M).deleteEdges
          (gluedChordSet ms hms M : Set (Sym2 (GluedVert ms (M + 1))))).Walk
          (Sum.inl ⟨0, Nat.zero_lt_succ _⟩)
          (Sum.inl ⟨gluedOffset ms m, Nat.lt_succ_of_le (gluedOffset_mono ms m k hm)⟩),
        w.length = 2 * gluedOffset ms m
  | 0, _ => ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | m + 1, hm => by
    let j : Fin k := ⟨m, hm⟩
    obtain ⟨w₁, hw₁⟩ := exists_glued_prefix_walk_avoid_chords ms hms M m (by omega)
    have hsp := seven_le_blockSpineLen (hms j)
    obtain ⟨w₂, hw₂⟩ := exists_glued_block_walk_avoid_chords ms hms M j
      (blockSpineLen (ms j) - 1) 0 (blockSpineLen (ms j) - 1) (by omega) (by omega) (by omega)
    have hs : toGluedVert ms (M + 1) j (Sum.inl ⟨0, by omega⟩) =
        Sum.inl ⟨gluedOffset ms m, Nat.lt_succ_of_le (gluedOffset_mono ms m k (by omega))⟩ := by
      simp [j]
    have ht : toGluedVert ms (M + 1) j (Sum.inl ⟨blockSpineLen (ms j) - 1, by omega⟩) =
        Sum.inl ⟨gluedOffset ms (m + 1),
          Nat.lt_succ_of_le (gluedOffset_mono ms (m + 1) k hm)⟩ := by
      simp only [toGluedVert_inl, Sum.inl.injEq, Fin.ext_iff, j]
      rw [gluedOffset_succ ms m hm]
    refine ⟨w₁.append (w₂.copy hs ht), ?_⟩
    rw [Walk.length_append, Walk.length_copy, hw₁, hw₂, gluedOffset_succ ms m hm]
    have hj_ms : ms ⟨m, hm⟩ = ms j := rfl
    rw [hj_ms]
    omega

/-- Global spine walk `π` in `gluedGraph ms hms M` avoiding `gluedChordSet ms hms M`. -/
noncomputable def gluedCanonicalWalk {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ) :
    (gluedGraph ms hms M).Walk
      (Sum.inl ⟨0, Nat.zero_lt_succ _⟩)
      (Sum.inl ⟨gluedOffset ms k, Nat.lt_succ_self _⟩) :=
  walkOfDeleteEdges (gluedChordSet ms hms M : Set (Sym2 (GluedVert ms (M + 1))))
    (Classical.choose (exists_glued_prefix_walk_avoid_chords ms hms M k le_rfl))

lemma length_gluedCanonicalWalk {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j) (M : ℕ) :
    (gluedCanonicalWalk ms hms M).length = 2 * gluedOffset ms k := by
  rw [gluedCanonicalWalk, length_walkOfDeleteEdges]
  exact Classical.choose_spec (exists_glued_prefix_walk_avoid_chords ms hms M k le_rfl)

/-- `gluedCanonicalWalk` is a replacement path avoiding `gluedChordSet`. -/
theorem gluedCanonicalWalk_isReplacementPath {k : ℕ} (ms : Fin k → ℕ)
    (hms : ∀ j, 2 ≤ ms j) (M : ℕ) :
    IsReplacementPathFor (gluedGraph ms hms M)
      (gluedChordSet ms hms M : Set (Sym2 (GluedVert ms (M + 1))))
      (gluedCanonicalWalk ms hms M) := by
  rw [isReplacementPathFor_iff_forall_le]
  refine ⟨walkOfDeleteEdges_avoids _ _, fun r hr ↦ ?_⟩
  have hpot := gluedPotential_walk_le ms hms M
    (walkToDeleteEdges (gluedChordSet ms hms M : Set (Sym2 (GluedVert ms (M + 1)))) r hr)
  rw [length_walkToDeleteEdges] at hpot
  simp only [gluedPotential_inl, Nat.cast_zero, mul_zero, sub_zero] at hpot
  rw [length_gluedCanonicalWalk]
  omega

/-- Whenever `∑ j, ms j ≤ f`, `gluedCanonicalWalk` is an `f`-fault replacement path. -/
theorem gluedCanonicalWalk_isFaultReplacement {k : ℕ} (ms : Fin k → ℕ)
    (hms : ∀ j, 2 ≤ ms j) {f M : ℕ} (hf : ∑ j : Fin k, ms j ≤ f) :
    IsFaultReplacementPath (gluedGraph ms hms M) f (gluedCanonicalWalk ms hms M) :=
  ⟨gluedChordSet ms hms M, (card_gluedChordSet_le ms hms M).trans hf,
    gluedChordSet_subset_edgeSet ms hms M, gluedCanonicalWalk_isReplacementPath ms hms M⟩

private lemma gluedPotential_getVert_eq {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j)
    (M : ℕ) (t : ℕ) (ht : t ≤ 2 * gluedOffset ms k) :
    gluedPotential ms M ((gluedCanonicalWalk ms hms M).getVert t) = (t : ℤ) := by
  let p' := Classical.choose (exists_glued_prefix_walk_avoid_chords ms hms M k le_rfl)
  have hp'_len : p'.length = 2 * gluedOffset ms k :=
    Classical.choose_spec (exists_glued_prefix_walk_avoid_chords ms hms M k le_rfl)
  have h1 : gluedPotential ms M (p'.getVert t) -
      gluedPotential ms M (Sum.inl ⟨0, Nat.zero_lt_succ _⟩) ≤
      ((walkTakePrefix p' t).length : ℤ) := gluedPotential_walk_le ms hms M (walkTakePrefix p' t)
  have h2 : gluedPotential ms M (Sum.inl ⟨gluedOffset ms k, Nat.lt_succ_self _⟩) -
      gluedPotential ms M (p'.getVert t) ≤
      ((walkDropPrefix p' t).length : ℤ) := gluedPotential_walk_le ms hms M (walkDropPrefix p' t)
  rw [length_walkTakePrefix, hp'_len, min_eq_left ht] at h1
  rw [length_walkDropPrefix, hp'_len] at h2
  simp only [gluedPotential_inl, Nat.cast_zero, mul_zero, sub_zero] at h1 h2
  have hget : (gluedCanonicalWalk ms hms M).getVert t = p'.getVert t := by
    rw [gluedCanonicalWalk, getVert_walkOfDeleteEdges]
  rw [hget]
  omega

private lemma gluedCanonicalWalk_getVert_even {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j)
    (M : ℕ) (s : ℕ) (hs : s ≤ gluedOffset ms k) :
    (gluedCanonicalWalk ms hms M).getVert (2 * s) = Sum.inl ⟨s, Nat.lt_succ_of_le hs⟩ := by
  have hpot := gluedPotential_getVert_eq ms hms M (2 * s) (by omega)
  cases hv : (gluedCanonicalWalk ms hms M).getVert (2 * s) with
  | inl s' =>
    rw [hv, gluedPotential_inl] at hpot
    exact congrArg Sum.inl (Fin.ext (show s'.1 = s by omega))
  | inr p =>
    rcases p with ⟨j, idx, r⟩
    rw [hv, gluedPotential_inr] at hpot
    omega

/-- Half-arc boundary indices `0 = H 0 < H 1 < ... < H (2 * k) = 2 * gluedOffset ms k` along
`gluedCanonicalWalk`. -/
def gluedHalfArcIdx {k : ℕ} (ms : Fin k → ℕ) (t : ℕ) : ℕ :=
  if h : t / 2 < k then
    if t % 2 = 0 then
      2 * gluedOffset ms (t / 2)
    else
      2 * (gluedOffset ms (t / 2) + blockMidIdx (ms ⟨t / 2, h⟩))
  else
    2 * gluedOffset ms k

lemma gluedHalfArcIdx_def {k : ℕ} (ms : Fin k → ℕ) (t : ℕ) :
    gluedHalfArcIdx ms t =
      if h : t / 2 < k then
        if t % 2 = 0 then
          2 * gluedOffset ms (t / 2)
        else
          2 * (gluedOffset ms (t / 2) + blockMidIdx (ms ⟨t / 2, h⟩))
      else
        2 * gluedOffset ms k := rfl

lemma gluedHalfArcIdx_zero {k : ℕ} (ms : Fin k → ℕ) (hk : 1 ≤ k) :
    gluedHalfArcIdx ms 0 = 0 := by
  have h0 : (0 : ℕ) / 2 < k := by omega
  simp [gluedHalfArcIdx, h0]

lemma gluedHalfArcIdx_two_mul {k : ℕ} (ms : Fin k → ℕ) :
    gluedHalfArcIdx ms (2 * k) = 2 * gluedOffset ms k := by
  simp [gluedHalfArcIdx]

lemma gluedHalfArcIdx_even {k : ℕ} (ms : Fin k → ℕ) (j : Fin k) :
    gluedHalfArcIdx ms (2 * j.1) = 2 * gluedOffset ms j.1 := by
  have hmod : (2 * j.1) % 2 = 0 := by omega
  have hdiv : (2 * j.1) / 2 = j.1 := by omega
  simp [gluedHalfArcIdx, hdiv, j.2, hmod]

lemma gluedHalfArcIdx_odd {k : ℕ} (ms : Fin k → ℕ) (j : Fin k) :
    gluedHalfArcIdx ms (2 * j.1 + 1) =
      2 * (gluedOffset ms j.1 + blockMidIdx (ms j)) := by
  have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
  simp [gluedHalfArcIdx, hdiv, j.2]

lemma gluedHalfArcIdx_strictMono {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j)
    (t : ℕ) (ht : t < 2 * k) :
    gluedHalfArcIdx ms t < gluedHalfArcIdx ms (t + 1) := by
  by_cases heven : t % 2 = 0
  · let j : Fin k := ⟨t / 2, by omega⟩
    have hj_val : j.1 = t / 2 := rfl
    have ht0 : t = 2 * j.1 := by rw [hj_val]; omega
    rw [ht0, gluedHalfArcIdx_even, gluedHalfArcIdx_odd, blockMidIdx_def]
    have hgt : 2 ≤ 2 ^ blockHeight (ms j) := by
      have := pow_two_ge_of_le (two_le_blockHeight (hms j))
      omega
    omega
  · let j : Fin k := ⟨t / 2, by omega⟩
    have hj_val : j.1 = t / 2 := rfl
    have ht1 : t = 2 * j.1 + 1 := by rw [hj_val]; omega
    have hsp := seven_le_blockSpineLen (hms j)
    have hmid := blockMidIdx_lt_blockSpineLen (ms j)
    have h2m := two_mul_blockMidIdx (ms j)
    by_cases hlast : j.1 + 1 < k
    · let j' : Fin k := ⟨j.1 + 1, hlast⟩
      have ht2 : t + 1 = 2 * j'.1 := by simp [j', ht1]; omega
      have hj'_val : j'.1 = j.1 + 1 := rfl
      rw [ht2, gluedHalfArcIdx_even, ht1, gluedHalfArcIdx_odd, hj'_val,
        gluedOffset_succ ms j.1 j.2, Fin.eta]
      omega
    · have hk_eq : t + 1 = 2 * k := by rw [ht1]; omega
      have hj_eq : j.1 + 1 = k := by omega
      have hgo : gluedOffset ms k = gluedOffset ms (j.1 + 1) :=
        congrArg (gluedOffset ms) hj_eq.symm
      rw [hk_eq, gluedHalfArcIdx_two_mul, ht1, gluedHalfArcIdx_odd, hgo,
        gluedOffset_succ ms j.1 j.2, Fin.eta]
      omega

/-- **Lemma**: In `gluedGraph ms hms M`, if a subwalk of
`gluedCanonicalWalk` spans a half-arc of block `j` and is a replacement path avoiding `F'` with
`F'.card ≤ M`, then `F'` must contain at least `ms j - 1` chords of block `j`. -/
theorem gluedHalfArc_faults_ge {k : ℕ} (ms : Fin k → ℕ) (hms : ∀ j, 2 ≤ ms j)
    {M : ℕ} (F' : Finset (Sym2 (GluedVert ms (M + 1)))) (hF'_le : F'.card ≤ M)
    {a b : ℕ} (hb : b ≤ 2 * gluedOffset ms k)
    (hrep : IsReplacementPathFor (gluedGraph ms hms M)
      (F' : Set (Sym2 (GluedVert ms (M + 1))))
      (walkSlice (gluedCanonicalWalk ms hms M) a b))
    (t : ℕ) (ht : t < 2 * k)
    (hat : a ≤ gluedHalfArcIdx ms t) (htb : gluedHalfArcIdx ms (t + 1) ≤ b) :
    ms ⟨t / 2, by omega⟩ - 1 ≤ F'.card := by
  let j : Fin k := ⟨t / 2, by omega⟩
  have hj_val : j.1 = t / 2 := rfl
  let Fj := blockFaultPullback ms M j F'
  have hFj_le : Fj.card ≤ F'.card := card_blockFaultPullback_le ms M j F'
  have hFj_lt : Fj.card < M + 1 := by omega
  suffices h : ms j - 1 ≤ (Fj ∩ blockChordSet (ms j) (M + 1) (hms j)).card from
    h.trans ((Finset.card_le_card Finset.inter_subset_left).trans hFj_le)
  by_cases heven : t % 2 = 0
  · have ht0 : t = 2 * j.1 := by rw [hj_val]; omega
    have ht1 : t + 1 = 2 * j.1 + 1 := by omega
    rw [ht0, gluedHalfArcIdx_even] at hat
    rw [ht1, gluedHalfArcIdx_odd] at htb
    let s₀ := gluedOffset ms j.1
    let s₁ := gluedOffset ms j.1 + blockMidIdx (ms j)
    have hs₀_le : s₀ ≤ gluedOffset ms k := gluedOffset_mono ms j.1 k j.2.le
    have hs₁_le : s₁ ≤ gluedOffset ms k := by
      have h1 := gluedOffset_mono ms (j.1 + 1) k j.2
      rw [gluedOffset_succ ms j.1 j.2, Fin.eta] at h1
      have hmid := blockMidIdx_lt_blockSpineLen (ms j)
      omega
    obtain ⟨hu, hv, hsub⟩ :=
      walkSlice_subwalk_of_le (gluedCanonicalWalk ms hms M) hat (by omega : 2 * s₀ ≤ 2 * s₁) htb
    have hslice_rep : IsReplacementPathFor (gluedGraph ms hms M)
        (F' : Set (Sym2 (GluedVert ms (M + 1))))
        (walkSlice (gluedCanonicalWalk ms hms M) (2 * s₀) (2 * s₁)) :=
      (isReplacementPathFor_copy _ hu hv _).mp (hrep.of_isSubwalk hsub)
    have hslice_len : (walkSlice (gluedCanonicalWalk ms hms M) (2 * s₀) (2 * s₁)).length =
        2 * blockMidIdx (ms j) := by
      rw [length_walkSlice (gluedCanonicalWalk ms hms M) (by omega)
        (by rw [length_gluedCanonicalWalk]; omega)]
      omega
    have hgv1 : (gluedCanonicalWalk ms hms M).getVert (2 * s₀ + (2 * s₁ - 2 * s₀)) =
        toGluedVert ms (M + 1) j
          (Sum.inl ⟨blockMidIdx (ms j), blockMidIdx_lt_blockSpineLen (ms j)⟩) := by
      rw [show 2 * s₀ + (2 * s₁ - 2 * s₀) = 2 * s₁ by omega,
        gluedCanonicalWalk_getVert_even ms hms M s₁ hs₁_le, toGluedVert_inl]
    refine block_left_faults_ge (hms j) Fj hFj_lt le_rfl (blockMidIdx_lt_blockSpineLen (ms j))
      fun w ↦ ?_
    let w' := liftBlockWalkAvoid ms hms M j F' w
    have hs_eq : toGluedVert ms (M + 1) j
        (Sum.inl ⟨0, by have := seven_le_blockSpineLen (hms j); omega⟩) =
        (gluedCanonicalWalk ms hms M).getVert (2 * s₀) := by
      rw [gluedCanonicalWalk_getVert_even ms hms M s₀ hs₀_le, toGluedVert_inl]
      exact congrArg Sum.inl (Fin.ext (by simp [s₀]))
    let w_glued := walkOfDeleteEdges (F' : Set (Sym2 (GluedVert ms (M + 1))))
      (w'.copy hs_eq hgv1.symm)
    have hle := (isReplacementPathFor_iff_forall_le _).mp hslice_rep |>.2 w_glued
      (walkOfDeleteEdges_avoids _ _)
    rw [length_walkOfDeleteEdges, Walk.length_copy, length_liftBlockWalkAvoid, hslice_len] at hle
    exact hle
  · have ht1 : t = 2 * j.1 + 1 := by rw [hj_val]; omega
    rw [ht1, gluedHalfArcIdx_odd] at hat
    have hmid := blockMidIdx_lt_blockSpineLen (ms j)
    have h2m := two_mul_blockMidIdx (ms j)
    let s₁ := gluedOffset ms j.1 + blockMidIdx (ms j)
    let s₂ := gluedOffset ms (j.1 + 1)
    have hs₂_eq : s₂ = gluedOffset ms j.1 + (blockSpineLen (ms j) - 1) := by
      dsimp only [s₂]
      rw [gluedOffset_succ ms j.1 j.2, Fin.eta]
    have htb' : 2 * s₂ ≤ b := by
      by_cases hlast : j.1 + 1 < k
      · let j' : Fin k := ⟨j.1 + 1, hlast⟩
        have ht2 : t + 1 = 2 * j'.1 := by simp [j', ht1]; omega
        rw [ht2, gluedHalfArcIdx_even] at htb
        exact htb
      · have hk_eq : t + 1 = 2 * k := by rw [ht1]; omega
        have hj_eq : j.1 + 1 = k := by omega
        rw [hk_eq, gluedHalfArcIdx_two_mul] at htb
        simpa [s₂, hj_eq] using htb
    have hs₂_le : s₂ ≤ gluedOffset ms k := gluedOffset_mono ms (j.1 + 1) k j.2
    have hs₁₂ : 2 * s₁ ≤ 2 * s₂ := by omega
    obtain ⟨hu, hv, hsub⟩ :=
      walkSlice_subwalk_of_le (gluedCanonicalWalk ms hms M) hat hs₁₂ htb'
    have hslice_rep : IsReplacementPathFor (gluedGraph ms hms M)
        (F' : Set (Sym2 (GluedVert ms (M + 1))))
        (walkSlice (gluedCanonicalWalk ms hms M) (2 * s₁) (2 * s₂)) :=
      (isReplacementPathFor_copy _ hu hv _).mp (hrep.of_isSubwalk hsub)
    have hslice_len : (walkSlice (gluedCanonicalWalk ms hms M) (2 * s₁) (2 * s₂)).length =
        2 * (blockSpineLen (ms j) - 1 - blockMidIdx (ms j)) := by
      rw [length_walkSlice (gluedCanonicalWalk ms hms M) hs₁₂
        (by rw [length_gluedCanonicalWalk]; omega)]
      omega
    have hgv1 : toGluedVert ms (M + 1) j
        (Sum.inl ⟨blockMidIdx (ms j), hmid⟩) =
        (gluedCanonicalWalk ms hms M).getVert (2 * s₁) := by
      rw [gluedCanonicalWalk_getVert_even ms hms M s₁ (by omega), toGluedVert_inl]
    have hgv2 : toGluedVert ms (M + 1) j
        (Sum.inl ⟨blockSpineLen (ms j) - 1, by have := seven_le_blockSpineLen (hms j); omega⟩) =
        (gluedCanonicalWalk ms hms M).getVert (2 * s₁ + (2 * s₂ - 2 * s₁)) := by
      rw [show 2 * s₁ + (2 * s₂ - 2 * s₁) = 2 * s₂ by omega,
        gluedCanonicalWalk_getVert_even ms hms M s₂ hs₂_le, toGluedVert_inl]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    refine block_right_faults_ge (hms j) Fj hFj_lt le_rfl fun w ↦ ?_
    let w' := liftBlockWalkAvoid ms hms M j F' w
    let w_glued := walkOfDeleteEdges (F' : Set (Sym2 (GluedVert ms (M + 1))))
      (w'.copy hgv1 hgv2)
    have hle := (isReplacementPathFor_iff_forall_le _).mp hslice_rep |>.2 w_glued
      (walkOfDeleteEdges_avoids _ _)
    rw [length_walkOfDeleteEdges, Walk.length_copy, length_liftBlockWalkAvoid, hslice_len] at hle
    exact hle

end GluedGraph

end

end Papers.arxiv_2309_07964
