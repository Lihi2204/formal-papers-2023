module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azer Akhmedov, "Big Tiles in Hyperbolic
   Groups", arXiv:2309.02607, https://arxiv.org/abs/2309.02607. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_02607/README.md.
-/

public import PaperLib.Geometry.Group.WordMetric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2309_02607.Permanence

/-!
# Cayley-Tree Tiles, Balls, Punctured Balls, Spheres, and Connected Sets in Free Groups

This module formalizes the free-group Cayley-graph tiling examples and tree-convexity tiling theorem
from Azer Akhmedov, *"Big tiles in hyperbolic groups"* (`arXiv:2309.02607`), in Lean with standard
axioms inside `Papers.arxiv_2309_02607`:

- **Canonical free-group Cayley graphs, balls, and spheres**: standard symmetric generating sets
  `freeGenSet α` on `FreeGroup α` and `freeStdGenSet k` on `FreeGroup (Fin k)`, associated
  undirected Cayley graphs `freeGraph α` and `freeCayleyGraph k`, closed balls `freeCayleyBall k r`,
  and spheres `freeCayleySphere k r`, together with connectedness (`connected_freeGraph`,
  `connected_freeCayleyGraph`) and shortest-path distance bridges (`dist_freeGraph`,
  `dist_freeCayleyGraph`, `edist_freeCayleyGraph`, `freeCayleyBall_eq_dist_le`,
  `freeCayleySphere_eq_dist_eq`).
- **Connected finite subsets of free groups are tiles** (Akhmedov–Fulghesu): every finite subset
  `F` of `FreeGroup α` (`[Finite α]`) of cardinality at least `2` inducing a connected subgraph of
  `freeGraph α` is a tile (`isTile_of_connected_freeGraph`), specialized to `FreeGroup (Fin k)` in
  `isTile_of_connected_freeCayleyGraph`.
- **Balls and punctured balls in `FreeGroup (Fin k)`**: for `1 ≤ k`, every ball
  `freeCayleyBall k r` (`1 ≤ r`) is a tile (`isTile_freeCayleyBall`, `isTile_freeCayleyBall_one`),
  the punctured unit ball `freeCayleyBall k 1 \ {1}` is a tile
  (`isTile_freeCayleyBall_one_sdiff_one`), and for `2 ≤ r` the punctured ball
  `freeCayleyBall k r \ {1}` is never a tile (`not_isTile_freeCayleyBall_sdiff_one`,
  `isTile_freeCayleyBall_sdiff_one_iff`).
- **Spheres in `FreeGroup (Fin k)`**: for rank `2 ≤ k`, the sphere `freeCayleySphere k r` is a tile
  if and only if `r = 1` (`isTile_freeCayleySphere_iff`), whereas in rank `k = 1` every positive
  sphere `freeCayleySphere 1 r` (`1 ≤ r`) is a two-element tile
  (`isTile_freeCayleySphere_rank_one`).

## Main declarations

- `Papers.arxiv_2309_02607.freeGenSet`, `Papers.arxiv_2309_02607.freeGraph`,
  `Papers.arxiv_2309_02607.connected_freeGraph`, `Papers.arxiv_2309_02607.dist_freeGraph`
- `Papers.arxiv_2309_02607.freeStdGenSet`, `Papers.arxiv_2309_02607.freeCayleyGraph`,
  `Papers.arxiv_2309_02607.connected_freeCayleyGraph`,
  `Papers.arxiv_2309_02607.dist_freeCayleyGraph`,
  `Papers.arxiv_2309_02607.edist_freeCayleyGraph`
- `Papers.arxiv_2309_02607.freeCayleyBall`, `Papers.arxiv_2309_02607.freeCayleyBall_eq_dist_le`,
  `Papers.arxiv_2309_02607.freeCayleySphere`,
  `Papers.arxiv_2309_02607.freeCayleySphere_eq_dist_eq`
- `Papers.arxiv_2309_02607.isLeftTile_of_connected_freeGraph`,
  `Papers.arxiv_2309_02607.isTile_of_connected_freeGraph`,
  `Papers.arxiv_2309_02607.isTile_of_connected_freeCayleyGraph`
- `Papers.arxiv_2309_02607.isTile_freeCayleyBall`,
  `Papers.arxiv_2309_02607.isTile_freeCayleyBall_one`,
  `Papers.arxiv_2309_02607.isTile_freeCayleyBall_one_sdiff_one`,
  `Papers.arxiv_2309_02607.not_isTile_freeCayleyBall_sdiff_one`,
  `Papers.arxiv_2309_02607.isTile_freeCayleyBall_sdiff_one_iff`
- `Papers.arxiv_2309_02607.isTile_freeCayleySphere_one`,
  `Papers.arxiv_2309_02607.isTile_freeCayleySphere_iff`,
  `Papers.arxiv_2309_02607.isTile_freeCayleySphere_rank_one`

## Source correspondence

In `Tnew.tex`:
- Lines 139–140 (Example 5 — balls `B_r`, `B_1`, `B_1 \ {1}`, and non-tiling of `B_r \ {1}` for
  `r ≥ 2` in `𝔽_k`): `freeCayleyBall`, `isTile_freeCayleyBall`, `isTile_freeCayleyBall_one`,
  `isTile_freeCayleyBall_one_sdiff_one`, `not_isTile_freeCayleyBall_sdiff_one`,
  `isTile_freeCayleyBall_sdiff_one_iff`.
- Line 144 (Example 6 — spheres `S_r` in `𝔽_k` for `k ≥ 2`, plus sharpness at `k = 1`):
  `freeCayleySphere`, `isTile_freeCayleySphere_one`, `isTile_freeCayleySphere_iff`,
  `isTile_freeCayleySphere_rank_one`.
- Lines 148 & 185 (Example 7 — connected finite subsets in the Cayley graph of `𝔽_k` are tiles,
  and geometric proof of Property `(P)` for finitely generated free groups via balls):
  `isLeftTile_of_connected_freeGraph`, `isTile_of_connected_freeGraph`,
  `isTile_of_connected_freeCayleyGraph`, `hasPropertyP_freeGroup_fin_via_balls`.

## Formalization Notes

None in this module (routine positive-rank and positive-radius bounds `1 ≤ k` and `1 ≤ r` ensuring
balls have cardinality at least `2` are made explicit in signatures; the degenerate cases `k = 0`
and `r = 0` are also characterized explicitly).
-/

@[expose] public section

open Function Set SimpleGraph
open scoped Pointwise

namespace Papers.arxiv_2309_02607

/-! ### 1. Canonical Free-Group Generating Sets, Cayley Graphs, Balls, and Spheres -/

section FreeCayleyDefs

/-- Symmetric standard generating set `(Set.range FreeGroup.of) ∪ (Set.range (FreeGroup.of ·)⁻¹)`
of `FreeGroup α`. -/
def freeGenSet (α : Type*) : Set (FreeGroup α) :=
  Set.range (FreeGroup.of : α → FreeGroup α) ∪ Set.range fun a : α ↦ (FreeGroup.of a)⁻¹

/-- Definitional unfolding of `freeGenSet`. -/
theorem freeGenSet_def (α : Type*) :
    freeGenSet α =
      Set.range (FreeGroup.of : α → FreeGroup α) ∪ Set.range fun a : α ↦ (FreeGroup.of a)⁻¹ :=
  rfl

@[simp, grind =]
theorem mem_freeGenSet_iff {α : Type*} {g : FreeGroup α} :
    g ∈ freeGenSet α ↔
      (∃ a : α, FreeGroup.of a = g) ∨ (∃ a : α, (FreeGroup.of a)⁻¹ = g) :=
  Iff.rfl

/-- Undirected Cayley graph of `FreeGroup α` with respect to the symmetric standard generating set
`freeGenSet α`. -/
def freeGraph (α : Type*) : SimpleGraph (FreeGroup α) :=
  SimpleGraph.mulCayley (freeGenSet α)

/-- Definitional unfolding of `freeGraph`. -/
theorem freeGraph_def (α : Type*) : freeGraph α = SimpleGraph.mulCayley (freeGenSet α) := rfl

/-- `freeGraph α` coincides with the generating-family Cayley graph of `FreeGroup.basisGenerators α`
because `SimpleGraph.mulCayley` symmetrizes the generator set automatically. -/
theorem freeGraph_eq_basisGenerators_mulCayley (α : Type*) :
    freeGraph α = (FreeGroup.basisGenerators α).mulCayley := by
  ext u v
  rw [freeGraph_def, (FreeGroup.basisGenerators α).mulCayley_def,
    SimpleGraph.mulCayley_adj, SimpleGraph.mulCayley_adj,
    FreeGroup.basisGenerators_val, freeGenSet_def]
  constructor
  · rintro ⟨hne, (h | ⟨a, ha⟩) | (h | ⟨a, ha⟩)⟩
    · exact ⟨hne, Or.inl h⟩
    · refine ⟨hne, Or.inr ⟨a, ?_⟩⟩
      change (FreeGroup.of a)⁻¹ = u⁻¹ * v at ha
      calc FreeGroup.of a = ((FreeGroup.of a)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (u⁻¹ * v)⁻¹ := by rw [ha]
        _ = v⁻¹ * u := by group
    · exact ⟨hne, Or.inr h⟩
    · refine ⟨hne, Or.inl ⟨a, ?_⟩⟩
      change (FreeGroup.of a)⁻¹ = v⁻¹ * u at ha
      calc FreeGroup.of a = ((FreeGroup.of a)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (v⁻¹ * u)⁻¹ := by rw [ha]
        _ = u⁻¹ * v := by group
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl (Or.inl h)⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩

/-- The standard Cayley graph `freeGraph α` of `FreeGroup α` is connected for every alphabet `α`. -/
theorem connected_freeGraph (α : Type*) : (freeGraph α).Connected := by
  rw [freeGraph_eq_basisGenerators_mulCayley]
  exact (FreeGroup.basisGenerators α).connected_mulCayley

/-- Extended shortest-walk distance in `freeGraph α` equals coerced reduced-word length
`FreeGroup.norm (u⁻¹ * v)`. -/
theorem edist_freeGraph {α : Type*} [DecidableEq α] (u v : FreeGroup α) :
    (freeGraph α).edist u v = FreeGroup.norm (u⁻¹ * v) := by
  rw [freeGraph_eq_basisGenerators_mulCayley, (FreeGroup.basisGenerators α).edist_mulCayley,
    FreeGroup.wordLength_basisGenerators]

/-- Integer shortest-walk distance in `freeGraph α` equals reduced-word length
`FreeGroup.norm (u⁻¹ * v)`. -/
@[simp, grind =]
theorem dist_freeGraph {α : Type*} [DecidableEq α] (u v : FreeGroup α) :
    (freeGraph α).dist u v = FreeGroup.norm (u⁻¹ * v) := by
  rw [freeGraph_eq_basisGenerators_mulCayley, (FreeGroup.basisGenerators α).dist_mulCayley,
    FreeGroup.wordLength_basisGenerators]

/-- Two vertices `u, v : FreeGroup α` are adjacent in `freeGraph α` if and only if
`FreeGroup.norm (u⁻¹ * v) = 1`. -/
theorem freeGraph_adj_iff_norm {α : Type*} [DecidableEq α] {u v : FreeGroup α} :
    (freeGraph α).Adj u v ↔ FreeGroup.norm (u⁻¹ * v) = 1 := by
  rw [← SimpleGraph.dist_eq_one_iff_adj, dist_freeGraph]

/-- Standard symmetric generating set `{a_1, ..., a_k} ∪ {a_1⁻¹, ..., a_k⁻¹}` of the rank-`k` free
group `FreeGroup (Fin k)`. -/
def freeStdGenSet (k : ℕ) : Set (FreeGroup (Fin k)) :=
  (Set.range FreeGroup.of) ∪ (Set.range fun i : Fin k ↦ (FreeGroup.of i)⁻¹)

/-- Definitional unfolding of `freeStdGenSet`. -/
theorem freeStdGenSet_def (k : ℕ) :
    freeStdGenSet k =
      (Set.range FreeGroup.of) ∪ (Set.range fun i : Fin k ↦ (FreeGroup.of i)⁻¹) :=
  rfl

/-- `freeStdGenSet k` is the specialization of `freeGenSet` to `Fin k`. -/
theorem freeStdGenSet_eq_freeGenSet (k : ℕ) : freeStdGenSet k = freeGenSet (Fin k) := rfl

@[simp, grind =]
theorem mem_freeStdGenSet_iff {k : ℕ} {g : FreeGroup (Fin k)} :
    g ∈ freeStdGenSet k ↔
      (∃ i : Fin k, FreeGroup.of i = g) ∨ (∃ i : Fin k, (FreeGroup.of i)⁻¹ = g) :=
  Iff.rfl

/-- Standard undirected Cayley graph of `FreeGroup (Fin k)` with respect to `freeStdGenSet k`. -/
def freeCayleyGraph (k : ℕ) : SimpleGraph (FreeGroup (Fin k)) :=
  SimpleGraph.mulCayley (freeStdGenSet k)

/-- Definitional unfolding of `freeCayleyGraph`. -/
theorem freeCayleyGraph_def (k : ℕ) :
    freeCayleyGraph k = SimpleGraph.mulCayley (freeStdGenSet k) := rfl

/-- `freeCayleyGraph k` is the specialization of `freeGraph` to `Fin k`. -/
theorem freeCayleyGraph_eq_freeGraph (k : ℕ) : freeCayleyGraph k = freeGraph (Fin k) := rfl

/-- The standard Cayley graph `freeCayleyGraph k` of `FreeGroup (Fin k)` is connected. -/
theorem connected_freeCayleyGraph (k : ℕ) : (freeCayleyGraph k).Connected :=
  connected_freeGraph (Fin k)

/-- Extended shortest-walk distance in `freeCayleyGraph k` equals coerced reduced-word length
`FreeGroup.norm (u⁻¹ * v)`. -/
theorem edist_freeCayleyGraph (k : ℕ) (u v : FreeGroup (Fin k)) :
    (freeCayleyGraph k).edist u v = FreeGroup.norm (u⁻¹ * v) :=
  edist_freeGraph u v

/-- Integer shortest-walk distance in `freeCayleyGraph k` equals reduced-word length
`FreeGroup.norm (u⁻¹ * v)`. -/
@[simp, grind =]
theorem dist_freeCayleyGraph (k : ℕ) (u v : FreeGroup (Fin k)) :
    (freeCayleyGraph k).dist u v = FreeGroup.norm (u⁻¹ * v) :=
  dist_freeGraph u v

/-- Adjacency in `freeCayleyGraph k` is equivalent to `FreeGroup.norm (u⁻¹ * v) = 1`. -/
theorem freeCayleyGraph_adj_iff_norm {k : ℕ} {u v : FreeGroup (Fin k)} :
    (freeCayleyGraph k).Adj u v ↔ FreeGroup.norm (u⁻¹ * v) = 1 :=
  freeGraph_adj_iff_norm

/-- Closed ball `B_r` of radius `r` centered at `1` in `FreeGroup (Fin k)` with respect to the
standard generating set. -/
def freeCayleyBall (k r : ℕ) : Set (FreeGroup (Fin k)) := {g | FreeGroup.norm g ≤ r}

/-- Definitional unfolding of `freeCayleyBall`. -/
theorem freeCayleyBall_def (k r : ℕ) : freeCayleyBall k r = {g | FreeGroup.norm g ≤ r} := rfl

@[simp, grind =]
theorem mem_freeCayleyBall_iff {k r : ℕ} {g : FreeGroup (Fin k)} :
    g ∈ freeCayleyBall k r ↔ FreeGroup.norm g ≤ r := Iff.rfl

/-- `freeCayleyBall k r` coincides with the closed shortest-path ball of radius `r` around `1` in
`freeCayleyGraph k`. -/
theorem freeCayleyBall_eq_dist_le (k r : ℕ) :
    freeCayleyBall k r = {g | (freeCayleyGraph k).dist 1 g ≤ r} := by
  ext g; simp [freeCayleyBall_def]

/-- `freeCayleyBall k r` coincides with `(FreeGroup.basisGenerators (Fin k)).closedWordBall r`. -/
theorem freeCayleyBall_eq_closedWordBall (k r : ℕ) :
    freeCayleyBall k r = (FreeGroup.basisGenerators (Fin k)).closedWordBall r := by
  ext g; simp [freeCayleyBall_def]

/-- Every closed ball `freeCayleyBall k r` in `FreeGroup (Fin k)` is finite. -/
theorem finite_freeCayleyBall (k r : ℕ) : (freeCayleyBall k r).Finite := by
  rw [freeCayleyBall_eq_closedWordBall]
  exact (FreeGroup.basisGenerators (Fin k)).finite_closedWordBall r

/-- The radius-`0` ball in `FreeGroup (Fin k)` is `{1}`. -/
theorem freeCayleyBall_zero (k : ℕ) : freeCayleyBall k 0 = {1} := by
  ext g; simp [freeCayleyBall_def]

/-- Sphere `S_r` of radius `r` centered at `1` in `FreeGroup (Fin k)` with respect to the standard
generating set. -/
def freeCayleySphere (k r : ℕ) : Set (FreeGroup (Fin k)) := {g | FreeGroup.norm g = r}

/-- Definitional unfolding of `freeCayleySphere`. -/
theorem freeCayleySphere_def (k r : ℕ) : freeCayleySphere k r = {g | FreeGroup.norm g = r} := rfl

@[simp, grind =]
theorem mem_freeCayleySphere_iff {k r : ℕ} {g : FreeGroup (Fin k)} :
    g ∈ freeCayleySphere k r ↔ FreeGroup.norm g = r := Iff.rfl

/-- `freeCayleySphere k r` coincides with the shortest-path sphere `{g | dist 1 g = r}` centered at
`1` in `freeCayleyGraph k`. -/
theorem freeCayleySphere_eq_dist_eq (k r : ℕ) :
    freeCayleySphere k r = {g | (freeCayleyGraph k).dist 1 g = r} := by
  ext g; simp [freeCayleySphere_def]

/-- Every sphere `freeCayleySphere k r` is contained in `freeCayleyBall k r`. -/
theorem freeCayleySphere_subset_ball (k r : ℕ) :
    freeCayleySphere k r ⊆ freeCayleyBall k r := fun _ hg ↦ hg.le

/-- Every sphere `freeCayleySphere k r` in `FreeGroup (Fin k)` is finite. -/
theorem finite_freeCayleySphere (k r : ℕ) : (freeCayleySphere k r).Finite :=
  (finite_freeCayleyBall k r).subset (freeCayleySphere_subset_ball k r)

/-- The radius-`0` sphere in `FreeGroup (Fin k)` is `{1}`. -/
theorem freeCayleySphere_zero (k : ℕ) : freeCayleySphere k 0 = {1} := by
  ext g; simp [freeCayleySphere_def]

/-- Removing the identity `1` from the unit ball `freeCayleyBall k 1` yields the unit sphere
`freeCayleySphere k 1`. -/
theorem freeCayleyBall_one_sdiff_one_eq_sphere (k : ℕ) :
    freeCayleyBall k 1 \ {1} = freeCayleySphere k 1 := by
  ext g
  simp only [Set.mem_sdiff, mem_freeCayleyBall_iff, Set.mem_singleton_iff,
    mem_freeCayleySphere_iff, ← FreeGroup.norm_eq_zero]
  omega

end FreeCayleyDefs

/-! ### 2. Reduced-Word Tree Geometry and Branch Separation on `freeGraph α` -/

section TreeHelpers

private def invLetter {α : Type*} (l : α × Bool) : α × Bool := (l.1, !l.2)

@[simp] private lemma invLetter_fst {α : Type*} (l : α × Bool) : (invLetter l).1 = l.1 := rfl
@[simp] private lemma invLetter_snd {α : Type*} (l : α × Bool) : (invLetter l).2 = !l.2 := rfl
@[simp] private lemma invLetter_mk {α : Type*} (a : α) (b : Bool) : invLetter (a, b) = (a, !b) :=
  rfl
@[simp] private lemma invLetter_invLetter {α : Type*} (l : α × Bool) :
    invLetter (invLetter l) = l := by rcases l with ⟨a, b⟩; cases b <;> rfl

private lemma letter_ne_invLetter {α : Type*} (l : α × Bool) : l ≠ invLetter l := fun h ↦ by
  have hs := congrArg Prod.snd h; rw [invLetter_snd] at hs; cases l.2 <;> simp at hs

private def signedGen {α : Type*} (l : α × Bool) : FreeGroup α :=
  if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹

@[simp] private lemma signedGen_invLetter {α : Type*} (l : α × Bool) :
    signedGen (invLetter l) = (signedGen l)⁻¹ := by
  rcases l with ⟨a, b⟩; cases b <;> simp [signedGen, invLetter]

private lemma signedGen_eq_mk {α : Type*} (l : α × Bool) : signedGen l = FreeGroup.mk [l] := by
  rcases l with ⟨a, b⟩; cases b <;> rfl

private lemma signedGen_toWord {α : Type*} [DecidableEq α] (l : α × Bool) :
    (signedGen l).toWord = [l] := by
  rw [signedGen_eq_mk, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]

private lemma norm_signedGen {α : Type*} [DecidableEq α] (l : α × Bool) :
    FreeGroup.norm (signedGen l) = 1 := by rw [FreeGroup.norm, signedGen_toWord]; rfl

private lemma signedGen_injective {α : Type*} :
    Function.Injective (signedGen : α × Bool → FreeGroup α) := by
  classical
  intro l₁ l₂ h
  have hw := congrArg FreeGroup.toWord h
  rw [signedGen_toWord, signedGen_toWord] at hw
  exact List.singleton_injective hw

private def freeSign (α : Type*) : FreeGroup α →* ℤˣ := FreeGroup.lift fun _ ↦ (-1 : ℤˣ)

@[simp] private lemma freeSign_signedGen {α : Type*} (l : α × Bool) :
    freeSign α (signedGen l) = -1 := by rcases l with ⟨a, b⟩; cases b <;> simp [signedGen, freeSign]

private lemma freeSign_eq_pow_norm {α : Type*} [DecidableEq α] (u : FreeGroup α) :
    freeSign α u = (-1 : ℤˣ) ^ FreeGroup.norm u := by
  have hmk : ∀ L : List (α × Bool), freeSign α (FreeGroup.mk L) = (-1 : ℤˣ) ^ L.length := by
    intro L; induction L with
    | nil => rfl
    | cons l tl ih =>
      rw [show FreeGroup.mk (l :: tl) = signedGen l * FreeGroup.mk tl by
        rw [signedGen_eq_mk, FreeGroup.mul_mk, List.singleton_append],
        map_mul, freeSign_signedGen, ih, List.length_cons, pow_succ']
  conv_lhs => rw [← FreeGroup.mk_toWord (x := u)]
  exact hmk u.toWord

private lemma freeGraph_adj_iff_signedGen {α : Type*} (u v : FreeGroup α) :
    (freeGraph α).Adj u v ↔ ∃ l : α × Bool, v = u * signedGen l := by
  rw [freeGraph_def, SimpleGraph.mulCayley_adj, freeGenSet_def]
  constructor
  · rintro ⟨-, (⟨a, ha⟩ | ⟨a, ha⟩) | (⟨a, ha⟩ | ⟨a, ha⟩)⟩
    · exact ⟨(a, true), eq_mul_of_inv_mul_eq ha.symm⟩
    · exact ⟨(a, false), eq_mul_of_inv_mul_eq ha.symm⟩
    · exact ⟨(a, false), by calc v = u * (v⁻¹ * u)⁻¹ := by group
        _ = u * (FreeGroup.of a)⁻¹ := by rw [← ha]⟩
    · exact ⟨(a, true), by calc v = u * (v⁻¹ * u)⁻¹ := by group
        _ = u * FreeGroup.of a := by rw [← ha, inv_inv]⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    have hne : u ≠ u * signedGen (a, b) := fun h ↦ by
      have hs := congrArg (freeSign α) (mul_left_cancel (h.symm.trans (mul_one u).symm))
      simp only [freeSign_signedGen, map_one] at hs
      exact absurd (congrArg Units.val hs) (by decide)
    refine ⟨hne, Or.inl ?_⟩
    cases b
    · exact Or.inr ⟨a, by simp [signedGen]⟩
    · exact Or.inl ⟨a, by simp [signedGen]⟩

private def wordDist {α : Type*} [DecidableEq α] (u v : FreeGroup α) : ℕ :=
  FreeGroup.norm (u⁻¹ * v)

@[simp] private lemma wordDist_self {α : Type*} [DecidableEq α] (u : FreeGroup α) :
    wordDist u u = 0 := by rw [wordDist, inv_mul_cancel, FreeGroup.norm_one]

private lemma wordDist_eq_zero {α : Type*} [DecidableEq α] {u v : FreeGroup α} :
    wordDist u v = 0 ↔ u = v := by rw [wordDist, FreeGroup.norm_eq_zero, inv_mul_eq_one, eq_comm]

private lemma wordDist_comm {α : Type*} [DecidableEq α] (u v : FreeGroup α) :
    wordDist u v = wordDist v u := by
  rw [wordDist, wordDist, ← FreeGroup.norm_inv_eq, mul_inv_rev, inv_inv]

private lemma wordDist_triangle {α : Type*} [DecidableEq α] (u v w : FreeGroup α) :
    wordDist u w ≤ wordDist u v + wordDist v w := by
  rw [wordDist, wordDist, wordDist, show u⁻¹ * w = (u⁻¹ * v) * (v⁻¹ * w) by group]
  exact FreeGroup.norm_mul_le _ _

@[simp] private lemma wordDist_mul_left {α : Type*} [DecidableEq α] (z u v : FreeGroup α) :
    wordDist (z * u) (z * v) = wordDist u v := by
  rw [wordDist, wordDist]; congr 1; group

@[simp] private lemma wordDist_one_left {α : Type*} [DecidableEq α] (u : FreeGroup α) :
    wordDist 1 u = FreeGroup.norm u := by rw [wordDist, inv_one, one_mul]

private lemma wordDist_eq_one_iff_adj {α : Type*} [DecidableEq α] {u v : FreeGroup α} :
    wordDist u v = 1 ↔ (freeGraph α).Adj u v := by rw [wordDist, freeGraph_adj_iff_norm]

private lemma wordDist_adj_diff_one {α : Type*} [DecidableEq α] {u w : FreeGroup α}
    (h : (freeGraph α).Adj u w) (x : FreeGroup α) :
    wordDist w x = wordDist u x + 1 ∨ wordDist u x = wordDist w x + 1 := by
  have h1 : wordDist u w = 1 := wordDist_eq_one_iff_adj.mpr h
  have hle1 : wordDist w x ≤ wordDist u x + 1 := by
    rw [wordDist_comm u w] at h1; exact (wordDist_triangle w u x).trans (by omega)
  have hle2 : wordDist u x ≤ wordDist w x + 1 := (wordDist_triangle u w x).trans (by omega)
  have hne : wordDist w x ≠ wordDist u x := by
    intro heq
    have hs : freeSign α (w⁻¹ * x) = freeSign α (u⁻¹ * x) := by
      rw [freeSign_eq_pow_norm, freeSign_eq_pow_norm]; exact congrArg _ heq
    obtain ⟨l, rfl⟩ := (freeGraph_adj_iff_signedGen u w).mp h
    rw [mul_inv_rev, mul_assoc, ← signedGen_invLetter, map_mul, freeSign_signedGen] at hs
    have hval := congrArg Units.val hs
    rcases Int.units_eq_one_or (freeSign α (u⁻¹ * x)) with hu | hu <;> simp [hu] at hval
  omega

private lemma toWord_signedGen_mul {α : Type*} [DecidableEq α] (l : α × Bool) (u : FreeGroup α) :
    (signedGen l * u).toWord =
      match u.toWord with
      | [] => [l]
      | hd :: tl => if l = invLetter hd then tl else l :: hd :: tl := by
  rw [FreeGroup.toWord_mul, signedGen_toWord, List.singleton_append, FreeGroup.reduce.cons,
    FreeGroup.reduce_toWord]
  cases hu : u.toWord with
  | nil => rfl
  | cons hd tl =>
    rcases l with ⟨a, sa⟩; rcases hd with ⟨b, sb⟩
    by_cases h : a = b ∧ sa = !sb <;> simp [h, invLetter]

private lemma toWord_inv_mul_signedGen {α : Type*} [DecidableEq α] (u : FreeGroup α)
    (l : α × Bool) :
    (u * signedGen l)⁻¹.toWord =
      match u⁻¹.toWord with
      | [] => [invLetter l]
      | hd :: tl => if hd = l then tl else invLetter l :: hd :: tl := by
  have hinv : (u * signedGen l)⁻¹ = signedGen (invLetter l) * u⁻¹ := by
    rw [mul_inv_rev, signedGen_invLetter]
  rw [hinv, toWord_signedGen_mul]
  cases hu : u⁻¹.toWord with
  | nil => rfl
  | cons hd tl =>
    have hiff : invLetter l = invLetter hd ↔ hd = l :=
      ⟨fun h ↦ by simpa using (congrArg invLetter h).symm, fun h ↦ h ▸ rfl⟩
    by_cases h : hd = l <;> simp [h, hiff]

private lemma toWord_signedGen_pow {α : Type*} [DecidableEq α] (l : α × Bool) (n : ℕ) :
    (signedGen l ^ n).toWord = List.replicate n l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', toWord_signedGen_mul, ih]
    cases n with
    | zero => rfl
    | succ m => simp [List.replicate_succ, letter_ne_invLetter l]

private lemma norm_signedGen_pow {α : Type*} [DecidableEq α] (l : α × Bool) (n : ℕ) :
    FreeGroup.norm (signedGen l ^ n) = n := by
  rw [FreeGroup.norm, toWord_signedGen_pow, List.length_replicate]

private def parentStep {α : Type*} [DecidableEq α] (u : FreeGroup α) (hu : u ≠ 1) : α × Bool :=
  u⁻¹.toWord.head (fun hnil ↦ hu (inv_eq_one.mp (FreeGroup.toWord_eq_nil_iff.mp hnil)))

private def parent {α : Type*} [DecidableEq α] (u : FreeGroup α) : FreeGroup α :=
  if hu : u = 1 then 1 else u * signedGen (parentStep u hu)

private lemma parent_of_ne_one {α : Type*} [DecidableEq α] {u : FreeGroup α} (hu : u ≠ 1) :
    parent u = u * signedGen (parentStep u hu) := by rw [parent]; simp [hu]

private lemma parent_mul_inv_parentStep {α : Type*} [DecidableEq α] {u : FreeGroup α}
    (hu : u ≠ 1) :
    parent u * signedGen (invLetter (parentStep u hu)) = u := by
  rw [parent_of_ne_one hu, mul_assoc, signedGen_invLetter, mul_inv_cancel, mul_one]

private lemma toWord_inv_parent_cons {α : Type*} [DecidableEq α] {u : FreeGroup α} (hu : u ≠ 1) :
    u⁻¹.toWord = parentStep u hu :: (parent u)⁻¹.toWord := by
  have hne : u⁻¹.toWord ≠ [] :=
    fun hnil ↦ hu (inv_eq_one.mp (FreeGroup.toWord_eq_nil_iff.mp hnil))
  rcases h : u⁻¹.toWord with _ | ⟨hd, tl⟩
  · exact absurd h hne
  · have hps : parentStep u hu = hd := by simp [parentStep, h]
    have hpar : (parent u)⁻¹.toWord = tl := by
      rw [parent_of_ne_one hu, toWord_inv_mul_signedGen, h, hps]; simp
    rw [hps, hpar]

private lemma norm_parent_add_one {α : Type*} [DecidableEq α] {u : FreeGroup α} (hu : u ≠ 1) :
    FreeGroup.norm (parent u) + 1 = FreeGroup.norm u := by
  rw [← FreeGroup.norm_inv_eq (x := u), ← FreeGroup.norm_inv_eq (x := parent u),
    FreeGroup.norm, FreeGroup.norm, toWord_inv_parent_cons hu, List.length_cons]

private lemma adj_parent {α : Type*} [DecidableEq α] {u : FreeGroup α} (hu : u ≠ 1) :
    (freeGraph α).Adj u (parent u) :=
  (freeGraph_adj_iff_signedGen u (parent u)).mpr ⟨parentStep u hu, parent_of_ne_one hu⟩

private lemma norm_mul_signedGen_of_ne_parentStep {α : Type*} [DecidableEq α] {u : FreeGroup α}
    (hu : u ≠ 1) {l : α × Bool} (hl : l ≠ parentStep u hu) :
    FreeGroup.norm (u * signedGen l) = FreeGroup.norm u + 1 := by
  rw [← FreeGroup.norm_inv_eq (x := u * signedGen l), ← FreeGroup.norm_inv_eq (x := u),
    FreeGroup.norm, FreeGroup.norm, toWord_inv_mul_signedGen, toWord_inv_parent_cons hu]
  simp [hl.symm]

private lemma norm_mul_signedGen_pow_of_ne_parentStep {α : Type*} [DecidableEq α]
    {u : FreeGroup α} (hu : u ≠ 1) {l : α × Bool} (hl : l ≠ parentStep u hu) (n : ℕ) :
    FreeGroup.norm (u * signedGen l ^ n) = FreeGroup.norm u + n := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    let u' : FreeGroup α := u * signedGen l
    have hnorm' : FreeGroup.norm u' = FreeGroup.norm u + 1 :=
      norm_mul_signedGen_of_ne_parentStep hu hl
    have hu' : u' ≠ 1 := fun h1 ↦ by rw [h1, FreeGroup.norm_one] at hnorm'; omega
    have hps' : parentStep u' hu' = invLetter l := by
      have hw1 := toWord_inv_parent_cons hu'
      have hw2 : u'⁻¹.toWord = invLetter l :: parentStep u hu :: (parent u)⁻¹.toWord := by
        rw [show u' = u * signedGen l from rfl, toWord_inv_mul_signedGen,
          toWord_inv_parent_cons hu]
        simp [hl.symm]
      exact (List.cons.inj (hw1.symm.trans hw2)).1
    have hl' : l ≠ parentStep u' hu' := hps' ▸ letter_ne_invLetter l
    calc FreeGroup.norm (u * signedGen l ^ (n + 1))
        = FreeGroup.norm (u' * signedGen l ^ n) := by rw [pow_succ', ← mul_assoc]
      _ = FreeGroup.norm u' + n := ih hu' hl'
      _ = FreeGroup.norm u + (n + 1) := by omega

private lemma exists_neighbor_dist_sub_one {α : Type*} [DecidableEq α] {a b : FreeGroup α}
    (hab : a ≠ b) :
    ∃ w : FreeGroup α, (freeGraph α).Adj b w ∧ wordDist a w + 1 = wordDist a b := by
  have hne : a⁻¹ * b ≠ 1 := fun h ↦ hab (eq_of_inv_mul_eq_one h)
  refine ⟨a * parent (a⁻¹ * b), ?_, ?_⟩
  · have hadj : (freeGraph α).Adj (a⁻¹ * b) (parent (a⁻¹ * b)) := adj_parent hne
    rw [freeGraph_def] at hadj ⊢
    simpa [SimpleGraph.mulCayleyLeftIso_apply] using
      (SimpleGraph.mulCayleyLeftIso _ a).map_rel_iff.mpr hadj
  · rw [wordDist, wordDist, inv_mul_cancel_left]
    exact norm_parent_add_one hne

private def firstLetter {α : Type*} [DecidableEq α] (u : FreeGroup α) (hu : u ≠ 1) : α × Bool :=
  u.toWord.head (mt FreeGroup.toWord_eq_nil_iff.mp hu)

private def firstStep {α : Type*} [DecidableEq α] (u : FreeGroup α) (hu : u ≠ 1) : FreeGroup α :=
  signedGen (firstLetter u hu)

private lemma adj_one_firstStep {α : Type*} [DecidableEq α] {u : FreeGroup α} (hu : u ≠ 1) :
    (freeGraph α).Adj 1 (firstStep u hu) :=
  (freeGraph_adj_iff_signedGen 1 _).mpr ⟨firstLetter u hu, (one_mul _).symm⟩

private lemma toWord_firstStep_inv_mul {α : Type*} [DecidableEq α] {u : FreeGroup α}
    (hu : u ≠ 1) :
    u.toWord = firstLetter u hu :: ((firstStep u hu)⁻¹ * u).toWord := by
  have hne : u.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hu
  rcases h : u.toWord with _ | ⟨hd, tl⟩
  · exact absurd h hne
  · have hfl : firstLetter u hu = hd := by simp [firstLetter, h]
    have hmul : ((firstStep u hu)⁻¹ * u).toWord = tl := by
      rw [firstStep, ← signedGen_invLetter, toWord_signedGen_mul, h, hfl]; simp
    rw [hfl, hmul]

private lemma wordDist_firstStep_add_one {α : Type*} [DecidableEq α] {u : FreeGroup α}
    (hu : u ≠ 1) :
    wordDist (firstStep u hu) u + 1 = FreeGroup.norm u := by
  rw [wordDist, FreeGroup.norm, FreeGroup.norm, toWord_firstStep_inv_mul hu, List.length_cons]

private lemma firstStep_unique {α : Type*} [DecidableEq α] {u w : FreeGroup α} (hu : u ≠ 1)
    (hw : (freeGraph α).Adj 1 w) (hlt : wordDist w u < FreeGroup.norm u) :
    w = firstStep u hu := by
  obtain ⟨l, rfl⟩ := (freeGraph_adj_iff_signedGen 1 w).mp hw
  rw [one_mul] at hlt ⊢
  have hinv : (signedGen l)⁻¹ * u = signedGen (invLetter l) * u := by rw [signedGen_invLetter]
  have hword := toWord_signedGen_mul (invLetter l) u
  rw [← hinv, toWord_firstStep_inv_mul hu] at hword
  by_cases hl : l = firstLetter u hu
  · rw [hl]; rfl
  · have hne : invLetter l ≠ invLetter (firstLetter u hu) := fun hc ↦
      hl (by simpa using congrArg invLetter hc)
    simp only [hne, ↓reduceIte] at hword
    have hlen : wordDist (signedGen l) u = FreeGroup.norm u + 1 := by
      rw [wordDist, FreeGroup.norm, hword, List.length_cons, List.length_cons]
      have := congrArg List.length (toWord_firstStep_inv_mul hu)
      rw [List.length_cons] at this
      rw [FreeGroup.norm, this]
    omega

private def inBranch {α : Type*} [DecidableEq α] (u w x : FreeGroup α) : Prop :=
  wordDist w x < wordDist u x

private lemma not_inBranch_base {α : Type*} [DecidableEq α] {u w : FreeGroup α} :
    ¬ inBranch u w u := by rw [inBranch, wordDist_self]; omega

private lemma inBranch_or_symm {α : Type*} [DecidableEq α] {u w : FreeGroup α}
    (h : (freeGraph α).Adj u w) (x : FreeGroup α) :
    inBranch u w x ∨ inBranch w u x := by
  rcases wordDist_adj_diff_one h x with h1 | h2
  · right; rw [inBranch]; omega
  · left; rw [inBranch]; omega

private lemma not_inBranch_and_symm {α : Type*} [DecidableEq α] {u w x : FreeGroup α} :
    ¬ (inBranch u w x ∧ inBranch w u x) := by
  rintro ⟨h1, h2⟩; rw [inBranch] at h1 h2; omega

private lemma inBranch_mul_left {α : Type*} [DecidableEq α] (z u w x : FreeGroup α) :
    inBranch (z * u) (z * w) (z * x) ↔ inBranch u w x := by
  simp only [inBranch, wordDist_mul_left]

private lemma inBranch_disjoint {α : Type*} [DecidableEq α] {u w₁ w₂ x : FreeGroup α}
    (h1 : (freeGraph α).Adj u w₁) (h2 : (freeGraph α).Adj u w₂) (hne : w₁ ≠ w₂) :
    ¬ (inBranch u w₁ x ∧ inBranch u w₂ x) := by
  rintro ⟨hb1, hb2⟩
  have h1' : (freeGraph α).Adj 1 (u⁻¹ * w₁) := by
    rw [freeGraph_def] at h1 ⊢
    simpa [SimpleGraph.mulCayleyLeftIso_apply] using
      (SimpleGraph.mulCayleyLeftIso _ u⁻¹).map_rel_iff.mpr h1
  have h2' : (freeGraph α).Adj 1 (u⁻¹ * w₂) := by
    rw [freeGraph_def] at h2 ⊢
    simpa [SimpleGraph.mulCayleyLeftIso_apply] using
      (SimpleGraph.mulCayleyLeftIso _ u⁻¹).map_rel_iff.mpr h2
  have hx : u⁻¹ * x ≠ 1 := fun hc ↦ not_inBranch_base (eq_of_inv_mul_eq_one hc ▸ hb1)
  have heq1 := firstStep_unique hx h1' (by rw [wordDist_mul_left]; exact hb1)
  have heq2 := firstStep_unique hx h2' (by rw [wordDist_mul_left]; exact hb2)
  exact hne (mul_left_cancel (heq1.trans heq2.symm))

private lemma eq_of_inBranch_adj {α : Type*} [DecidableEq α] {a b c d : FreeGroup α}
    (hab : (freeGraph α).Adj a b) (hcd : (freeGraph α).Adj c d)
    (hc : inBranch a b c) (hd : inBranch b a d) : c = b ∧ d = a := by
  have hbc_ac : wordDist b c + 1 = wordDist a c := by
    rcases wordDist_adj_diff_one hab c with h | h <;> rw [inBranch] at hc <;> omega
  have had_bd : wordDist a d + 1 = wordDist b d := by
    rcases wordDist_adj_diff_one hab d with h | h <;> rw [inBranch] at hd <;> omega
  have hcd1 : wordDist c d = 1 := wordDist_eq_one_iff_adj.mpr hcd
  have h1 : wordDist a c ≤ wordDist a d + 1 := by
    have := wordDist_triangle a d c; rw [wordDist_comm d c] at this; omega
  have h2 : wordDist b d ≤ wordDist b c + 1 := by have := wordDist_triangle b c d; omega
  have hbc_eq : wordDist b c = wordDist a d := by omega
  have hcb_eq : wordDist c b = 0 := by
    by_contra hne
    obtain ⟨w, hcw, hwb⟩ := exists_neighbor_dist_sub_one (fun h : b = c ↦ hne (by simp [h]))
    have hwd : w ≠ d := by rintro rfl; rw [wordDist_comm b c] at h2; omega
    have hab1 : wordDist a b = 1 := wordDist_eq_one_iff_adj.mpr hab
    have hwa : wordDist w a < wordDist c a := by
      have htri := wordDist_triangle w b a
      rw [wordDist_comm w b, wordDist_comm b a] at htri
      rw [wordDist_comm a c] at hbc_ac; omega
    have hda : wordDist d a < wordDist c a := by rw [wordDist_comm d a, wordDist_comm c a]; omega
    exact inBranch_disjoint hcw hcd hwd ⟨hwa, hda⟩
  have hcb : c = b := wordDist_eq_zero.mp hcb_eq
  exact ⟨hcb, (wordDist_eq_zero.mp (by rw [← hbc_eq, hcb, wordDist_self])).symm⟩

private lemma inBranch_adj_iff {α : Type*} [DecidableEq α] {a b c d : FreeGroup α}
    (hab : (freeGraph α).Adj a b) (hcd : (freeGraph α).Adj c d)
    (hne1 : ¬ (c = b ∧ d = a)) (hne2 : ¬ (c = a ∧ d = b)) :
    inBranch a b c ↔ inBranch a b d :=
  ⟨fun hc ↦ (inBranch_or_symm hab d).resolve_right fun hd ↦
      hne1 (eq_of_inBranch_adj hab hcd hc hd),
   fun hd ↦ (inBranch_or_symm hab c).resolve_right fun hc ↦
      hne2 ⟨(eq_of_inBranch_adj hab hcd.symm hd hc).2, (eq_of_inBranch_adj hab hcd.symm hd hc).1⟩⟩

private lemma inBranch_mono {α : Type*} [DecidableEq α] {a b c d z : FreeGroup α}
    (hab : (freeGraph α).Adj a b) (hcd : (freeGraph α).Adj c d)
    (hbc : inBranch b a c) (hdb : inBranch c d b) (hz : inBranch a b z) :
    inBranch c d z := by
  induction hn : wordDist b z generalizing z with
  | zero =>
    rw [← wordDist_eq_zero.mp hn]
    exact hdb
  | succ n ih =>
    have hbz : b ≠ z := by rintro rfl; rw [wordDist_self] at hn; omega
    obtain ⟨z', hzz', hbz'⟩ := exists_neighbor_dist_sub_one hbz
    have hz' : inBranch a b z' := (inBranch_adj_iff hab hzz'
      (fun ⟨h, _⟩ ↦ hbz h.symm) (fun ⟨h, _⟩ ↦ not_inBranch_base (h ▸ hz))).mp hz
    have hcd_z' : inBranch c d z' := ih hz' (by omega)
    refine (inBranch_adj_iff hcd hzz'.symm ?_ ?_).mp hcd_z'
    · rintro ⟨-, h⟩; exact not_inBranch_and_symm ⟨h ▸ hz, hbc⟩
    · rintro ⟨h, -⟩; exact not_inBranch_and_symm ⟨h ▸ hz', hbc⟩

private lemma wordDist_across_cut {α : Type*} [DecidableEq α] {u v x z : FreeGroup α}
    (hab : (freeGraph α).Adj u v) (hx : inBranch v u x) (hz : inBranch u v z) :
    wordDist x z = wordDist x u + 1 + wordDist v z := by
  induction hm : wordDist u x generalizing x with
  | zero =>
    rw [← wordDist_eq_zero.mp hm, wordDist_self]
    rcases wordDist_adj_diff_one hab z with h | h <;> rw [inBranch] at hz <;> omega
  | succ m ih =>
    have hux : u ≠ x := by rintro rfl; rw [wordDist_self] at hm; omega
    obtain ⟨w, hxw, huw⟩ := exists_neighbor_dist_sub_one hux
    have hw : inBranch v u w := (inBranch_adj_iff hab.symm hxw
      (fun ⟨h, _⟩ ↦ hux h.symm) (fun ⟨h, _⟩ ↦ not_inBranch_base (h ▸ hx))).mp hx
    have hwz : wordDist w z = wordDist w u + 1 + wordDist v z := ih hw (by omega)
    have hxwu : inBranch x w u := by rw [inBranch, wordDist_comm w u, wordDist_comm x u]; omega
    have hxwv : inBranch x w v := (inBranch_adj_iff hxw hab
      (fun ⟨_, h2⟩ ↦ not_inBranch_base (h2 ▸ hx)) (fun ⟨h, _⟩ ↦ hux h)).mp hxwu
    have hxwz : inBranch x w z := inBranch_mono hab hxw hx hxwv hz
    have hxz_wz : wordDist x z = wordDist w z + 1 := by
      rcases wordDist_adj_diff_one hxw z with h | h <;> rw [inBranch] at hxwz <;> omega
    rw [wordDist_comm u w, wordDist_comm u x] at huw
    rw [wordDist_comm u x] at hm
    omega

private lemma inBranch_symm_of_induce_connected {α : Type*} [DecidableEq α]
    {U : Set (FreeGroup α)} (hconn : ((freeGraph α).induce U).Connected)
    {u v : FreeGroup α} (hu : u ∈ U) (hv : v ∉ U) (hab : (freeGraph α).Adj u v)
    {x : FreeGroup α} (hx : x ∈ U) :
    inBranch v u x := by
  suffices hnot : ∀ (a b : U), ((freeGraph α).induce U).Walk a b →
      ¬ inBranch u v a.1 → ¬ inBranch u v b.1 by
    obtain ⟨p⟩ := hconn ⟨u, hu⟩ ⟨x, hx⟩
    exact (inBranch_or_symm hab x).resolve_left (hnot ⟨u, hu⟩ ⟨x, hx⟩ p not_inBranch_base)
  intro a b p ha
  induction p with
  | nil => exact ha
  | @cons a w b hadj q ih =>
    exact ih fun hw ↦ ha ((inBranch_adj_iff hab hadj
      (fun ⟨h, _⟩ ↦ hv (h ▸ a.2)) (fun ⟨_, h⟩ ↦ hv (h ▸ w.2))).mpr hw)

private lemma eq_of_mem_outward_branches {α : Type*} [DecidableEq α]
    {U : Set (FreeGroup α)} (hconn : ((freeGraph α).induce U).Connected)
    {u₁ v₁ u₂ v₂ z : FreeGroup α}
    (hu₁ : u₁ ∈ U) (hv₁ : v₁ ∉ U) (hab₁ : (freeGraph α).Adj u₁ v₁)
    (hu₂ : u₂ ∈ U) (hv₂ : v₂ ∉ U) (hab₂ : (freeGraph α).Adj u₂ v₂)
    (hz₁ : inBranch u₁ v₁ z) (hz₂ : inBranch u₂ v₂ z) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hd12 := wordDist_across_cut hab₁
    (inBranch_symm_of_induce_connected hconn hu₁ hv₁ hab₁ hu₂) hz₁
  have hd11 := wordDist_across_cut hab₁
    (inBranch_symm_of_induce_connected hconn hu₁ hv₁ hab₁ hu₁) hz₁
  have hd21 := wordDist_across_cut hab₂
    (inBranch_symm_of_induce_connected hconn hu₂ hv₂ hab₂ hu₁) hz₂
  have hd22 := wordDist_across_cut hab₂
    (inBranch_symm_of_induce_connected hconn hu₂ hv₂ hab₂ hu₂) hz₂
  rw [wordDist_self] at hd11 hd22
  have hu_eq : u₁ = u₂ := wordDist_eq_zero.mp (by have := wordDist_comm u₁ u₂; omega)
  subst hu_eq
  exact ⟨rfl, by_contra fun hne ↦ inBranch_disjoint hab₁ hab₂ hne ⟨hz₁, hz₂⟩⟩

private lemma induce_connected_smul {α : Type*} {F : Set (FreeGroup α)}
    (hconn : ((freeGraph α).induce F).Connected) (c : FreeGroup α) :
    ((freeGraph α).induce (c • F)).Connected := by
  obtain ⟨⟨x₀, hx₀⟩⟩ := hconn.nonempty
  have _ : Nonempty (c • F : Set (FreeGroup α)) := ⟨⟨c * x₀, smul_mem_smul_set hx₀⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
  obtain ⟨fx, hfx, rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨fy, hfy, rfl⟩ := Set.mem_smul_set.mp hy
  obtain ⟨p⟩ := hconn ⟨fx, hfx⟩ ⟨fy, hfy⟩
  let φ : (freeGraph α).induce F →g (freeGraph α).induce (c • F) :=
    { toFun := fun u ↦ ⟨c * u.1, smul_mem_smul_set u.2⟩
      map_rel' := fun huv ↦ by
        rw [freeGraph_def] at huv ⊢
        exact (SimpleGraph.mulCayleyLeftIso _ c).map_rel_iff.mpr huv }
  exact ⟨p.map φ⟩

private lemma induce_reachable_mono {V : Type*} {G : SimpleGraph V} {U W : Set V} (hUW : U ⊆ W)
    {x y : U} (h : (G.induce U).Reachable x y) :
    (G.induce W).Reachable ⟨x.1, hUW x.2⟩ ⟨y.1, hUW y.2⟩ :=
  h.map ({ toFun := fun u ↦ ⟨u.1, hUW u.2⟩, map_rel' := fun huv ↦ huv } :
    G.induce U →g G.induce W)

end TreeHelpers

/-! ### 3. Connected Finite Subsets of Free Groups Are Tiles (Akhmedov–Fulghesu) -/

section ConnectedSetsAreTiles

private lemma exists_boundary_mem_of_one_mem {α : Type*}
    {F : Set (FreeGroup α)} (hfin : F.Finite) (h1 : (1 : FreeGroup α) ∈ F) (l : α × Bool) :
    ∃ f ∈ F, f * signedGen (invLetter l) ∉ F := by
  classical
  let S : Set ℕ := {n : ℕ | signedGen (invLetter l) ^ n ∈ F}
  have hinj : Function.Injective (fun n : ℕ ↦ signedGen (invLetter l) ^ n) := fun m n hmn ↦ by
    simpa only [norm_signedGen_pow] using congrArg FreeGroup.norm hmn
  have hS_fin : S.Finite := hfin.preimage hinj.injOn
  have h0 : (0 : ℕ) ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr (by simpa [S] using h1)
  let N : ℕ := hS_fin.toFinset.max' ⟨0, h0⟩
  have hN : N ∈ S := hS_fin.mem_toFinset.mp (Finset.max'_mem _ _)
  have hN1 : N + 1 ∉ S := fun hmem ↦ by
    have := Finset.le_max' hS_fin.toFinset (N + 1) (hS_fin.mem_toFinset.mpr hmem); omega
  refine ⟨signedGen (invLetter l) ^ N, hN, ?_⟩
  simpa only [S, Set.mem_ofPred_eq, pow_succ] using hN1

private structure TreeLayerState {α : Type*} (F : Set (FreeGroup α)) where
  centers : Set (FreeGroup α)
  one_mem : (1 : FreeGroup α) ∈ centers
  finite_centers : centers.Finite
  pairwiseDisjoint : centers.PairwiseDisjoint (fun c ↦ c • F)
  connected_union : ((freeGraph α).induce (⋃ c ∈ centers, c • F)).Connected

private noncomputable def nextTreeLayerState {α : Type*} [Finite α] [DecidableEq α]
    {F : Set (FreeGroup α)} (hfin : F.Finite) (h1F : (1 : FreeGroup α) ∈ F)
    (hconnF : ((freeGraph α).induce F).Connected)
    (extF : (l : α × Bool) → FreeGroup α)
    (hext_mem : ∀ l, extF l ∈ F)
    (hext_out : ∀ l, extF l * signedGen (invLetter l) ∉ F)
    (S : TreeLayerState F) : TreeLayerState F := by
  let U : Set (FreeGroup α) := ⋃ c ∈ S.centers, c • F
  have hU_fin : U.Finite := S.finite_centers.biUnion fun c _ ↦ hfin.map _
  let B : Set (FreeGroup α × (α × Bool)) := {p | p.1 ∈ U ∧ p.1 * signedGen p.2 ∉ U}
  have hB_fin : B.Finite :=
    (hU_fin.prod Set.finite_univ).subset fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩
  let centerOf : FreeGroup α × (α × Bool) → FreeGroup α :=
    fun p ↦ p.1 * signedGen p.2 * (extF p.2)⁻¹
  have hsub_branch : ∀ p ∈ B, ∀ z ∈ centerOf p • F, inBranch p.1 (p.1 * signedGen p.2) z := by
    rintro ⟨u, l⟩ ⟨hu, huv⟩ z ⟨f, hf, rfl⟩
    have hadj_f : (freeGraph α).Adj (extF l) (extF l * signedGen (invLetter l)) :=
      (freeGraph_adj_iff_signedGen _ _).mpr ⟨invLetter l, rfl⟩
    have hbr_f : inBranch (extF l * signedGen (invLetter l)) (extF l) f :=
      inBranch_symm_of_induce_connected hconnF (hext_mem l) (hext_out l) hadj_f hf
    have hmul := (inBranch_mul_left (centerOf (u, l))
      (extF l * signedGen (invLetter l)) (extF l) f).mpr hbr_f
    have h1 : centerOf (u, l) * (extF l * signedGen (invLetter l)) = u := by
      simp only [centerOf, signedGen_invLetter]; group
    have h2 : centerOf (u, l) * extF l = u * signedGen l := by simp only [centerOf]; group
    rwa [h1, h2] at hmul
  have hdisj_U : ∀ p ∈ B, Disjoint U (centerOf p • F) := by
    rintro ⟨u, l⟩ hp
    rw [Set.disjoint_left]
    intro x hxU hxc
    have hadj : (freeGraph α).Adj u (u * signedGen l) :=
      (freeGraph_adj_iff_signedGen _ _).mpr ⟨l, rfl⟩
    exact not_inBranch_and_symm ⟨hsub_branch (u, l) hp x hxc,
      inBranch_symm_of_induce_connected S.connected_union hp.1 hp.2 hadj hxU⟩
  have hnew_disj : ∀ ⦃p₁⦄, p₁ ∈ B → ∀ ⦃p₂⦄, p₂ ∈ B →
      ¬ Disjoint (centerOf p₁ • F) (centerOf p₂ • F) → p₁ = p₂ := by
    rintro ⟨u₁, l₁⟩ hp₁ ⟨u₂, l₂⟩ hp₂ hnd
    obtain ⟨z, hz₁, hz₂⟩ := Set.not_disjoint_iff.mp hnd
    have hadj₁ : (freeGraph α).Adj u₁ (u₁ * signedGen l₁) :=
      (freeGraph_adj_iff_signedGen _ _).mpr ⟨l₁, rfl⟩
    have hadj₂ : (freeGraph α).Adj u₂ (u₂ * signedGen l₂) :=
      (freeGraph_adj_iff_signedGen _ _).mpr ⟨l₂, rfl⟩
    obtain ⟨rfl, hv_eq⟩ := eq_of_mem_outward_branches S.connected_union
      hp₁.1 hp₁.2 hadj₁ hp₂.1 hp₂.2 hadj₂
      (hsub_branch (u₁, l₁) hp₁ z hz₁) (hsub_branch (u₂, l₂) hp₂ z hz₂)
    exact Prod.ext rfl (signedGen_injective (mul_left_cancel hv_eq))
  let C' : Set (FreeGroup α) := S.centers ∪ centerOf '' B
  let U' : Set (FreeGroup α) := ⋃ c ∈ C', c • F
  have hUU' : U ⊆ U' := fun x hx ↦ by
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨c, Or.inl hc, hxc⟩
  have h1U : (1 : FreeGroup α) ∈ U :=
    Set.mem_iUnion₂.mpr ⟨1, S.one_mem, 1, h1F, one_mul 1⟩
  refine
    { centers := C'
      one_mem := Or.inl S.one_mem
      finite_centers := S.finite_centers.union (hB_fin.image centerOf)
      pairwiseDisjoint := ?_
      connected_union := ?_ }
  · intro c₁ hc₁ c₂ hc₂ hne
    rcases hc₁ with hc₁ | ⟨p₁, hp₁, rfl⟩ <;> rcases hc₂ with hc₂ | ⟨p₂, hp₂, rfl⟩
    · exact S.pairwiseDisjoint hc₁ hc₂ hne
    · exact (hdisj_U p₂ hp₂).mono_left fun x (hx : x ∈ c₁ • F) ↦
        Set.mem_iUnion₂.mpr ⟨c₁, hc₁, hx⟩
    · exact ((hdisj_U p₁ hp₁).mono_left fun x (hx : x ∈ c₂ • F) ↦
        Set.mem_iUnion₂.mpr ⟨c₂, hc₂, hx⟩).symm
    · by_contra hnd; exact hne (congrArg centerOf (hnew_disj hp₁ hp₂ hnd))
  · have _ : Nonempty U' := ⟨⟨1, hUU' h1U⟩⟩
    have hreach_one : ∀ z : U', ((freeGraph α).induce U').Reachable ⟨1, hUU' h1U⟩ z := by
      rintro ⟨z, hz⟩
      obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp hz
      rcases hc with hc | ⟨⟨u, l⟩, hp, rfl⟩
      · exact induce_reachable_mono hUU'
          (S.connected_union ⟨1, h1U⟩ ⟨z, Set.mem_iUnion₂.mpr ⟨c, hc, hzc⟩⟩)
      · have huU' : u ∈ U' := hUU' hp.1
        have hv_mem_cF : u * signedGen l ∈ centerOf (u, l) • F :=
          ⟨extF l, hext_mem l, by dsimp only; rw [smul_eq_mul]; simp only [centerOf]; group⟩
        have hcF_sub : centerOf (u, l) • F ⊆ U' := fun w hw ↦
          Set.mem_iUnion₂.mpr ⟨centerOf (u, l), Or.inr ⟨(u, l), hp, rfl⟩, hw⟩
        have hvU' : u * signedGen l ∈ U' := hcF_sub hv_mem_cF
        have hr1 : ((freeGraph α).induce U').Reachable ⟨1, hUU' h1U⟩ ⟨u, huU'⟩ :=
          induce_reachable_mono hUU' (S.connected_union ⟨1, h1U⟩ ⟨u, hp.1⟩)
        have hadj_uv : ((freeGraph α).induce U').Adj ⟨u, huU'⟩ ⟨u * signedGen l, hvU'⟩ :=
          (freeGraph_adj_iff_signedGen u (u * signedGen l)).mpr ⟨l, rfl⟩
        have hr2 : ((freeGraph α).induce U').Reachable ⟨u * signedGen l, hvU'⟩ ⟨z, hz⟩ :=
          induce_reachable_mono hcF_sub
            ((induce_connected_smul hconnF (centerOf (u, l)))
              ⟨u * signedGen l, hv_mem_cF⟩ ⟨z, hzc⟩)
        exact (hr1.trans hadj_uv.reachable).trans hr2
    exact SimpleGraph.Connected.mk fun x y ↦ (hreach_one x).symm.trans (hreach_one y)

private lemma mul_signedGen_mem_nextTreeLayerState_union {α : Type*} [Finite α] [DecidableEq α]
    {F : Set (FreeGroup α)} (hfin : F.Finite) (h1F : (1 : FreeGroup α) ∈ F)
    (hconnF : ((freeGraph α).induce F).Connected)
    (extF : (l : α × Bool) → FreeGroup α)
    (hext_mem : ∀ l, extF l ∈ F)
    (hext_out : ∀ l, extF l * signedGen (invLetter l) ∉ F)
    (S : TreeLayerState F) {u : FreeGroup α}
    (hu : u ∈ ⋃ c ∈ S.centers, c • F) (l : α × Bool) :
    u * signedGen l ∈
      ⋃ c ∈ (nextTreeLayerState hfin h1F hconnF extF hext_mem hext_out S).centers, c • F := by
  by_cases huv : u * signedGen l ∈ ⋃ c ∈ S.centers, c • F
  · obtain ⟨c, hc, hmem⟩ := Set.mem_iUnion₂.mp huv
    exact Set.mem_iUnion₂.mpr ⟨c, Or.inl hc, hmem⟩
  · refine Set.mem_iUnion₂.mpr ⟨u * signedGen l * (extF l)⁻¹,
      Or.inr ⟨(u, l), ⟨hu, huv⟩, rfl⟩, extF l, hext_mem l, ?_⟩
    dsimp only; rw [smul_eq_mul]; group

/-- Every finite nonempty subset `F ⊆ FreeGroup α` (`[Finite α]`) inducing a connected subgraph of
`freeGraph α` is a left tile (`Group.IsLeftTile F`). -/
theorem isLeftTile_of_connected_freeGraph {α : Type*} [Finite α] {F : Set (FreeGroup α)}
    (hfin : F.Finite) (hconn : ((freeGraph α).induce F).Connected) :
    Group.IsLeftTile F := by
  classical
  obtain ⟨⟨f₀, hf₀⟩⟩ := hconn.nonempty
  suffices h1 : ∀ (F' : Set (FreeGroup α)), F'.Finite → (1 : FreeGroup α) ∈ F' →
      ((freeGraph α).induce F').Connected → Group.IsLeftTile F' by
    have hsmul : Group.IsLeftTile (f₀⁻¹ • F) :=
      h1 (f₀⁻¹ • F) (hfin.map _) ⟨f₀, hf₀, inv_mul_cancel f₀⟩
        (induce_connected_smul hconn f₀⁻¹)
    simpa only [smul_inv_smul] using hsmul.smul f₀
  intro F' hfin' h1F' hconn'
  rw [← exists_isTilingCenterSet_iff_isLeftTile]
  choose extF hext_mem hext_out using exists_boundary_mem_of_one_mem hfin' h1F'
  let S₀ : TreeLayerState F' :=
    { centers := {1}
      one_mem := rfl
      finite_centers := Set.finite_singleton 1
      pairwiseDisjoint := Set.pairwiseDisjoint_singleton 1 _
      connected_union := by
        have heq : (⋃ c ∈ ({1} : Set (FreeGroup α)), c • F') = F' := by simp
        rwa [heq] }
  let step := nextTreeLayerState hfin' h1F' hconn' extF hext_mem hext_out
  let layer : ℕ → TreeLayerState F' := Nat.rec S₀ fun _ ↦ step
  have hmono : Monotone (fun n ↦ (layer n).centers) :=
    monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left
  have hball_sub : ∀ (n : ℕ) (g : FreeGroup α), FreeGroup.norm g ≤ n →
      g ∈ ⋃ c ∈ (layer n).centers, c • F' := by
    intro n
    induction n with
    | zero =>
      intro g hg
      have hg1 : g = 1 := FreeGroup.norm_eq_zero.mp (Nat.eq_zero_of_le_zero hg)
      subst hg1
      exact Set.mem_iUnion₂.mpr ⟨1, S₀.one_mem, 1, h1F', one_mul 1⟩
    | succ n ih =>
      intro g hg
      by_cases hg1 : g = 1
      · subst hg1
        exact Set.mem_iUnion₂.mpr ⟨1, (layer (n + 1)).one_mem, 1, h1F', one_mul 1⟩
      · have hnp := norm_parent_add_one hg1
        have hp_mem : parent g ∈ ⋃ c ∈ (layer n).centers, c • F' := ih (parent g) (by omega)
        have hmul := mul_signedGen_mem_nextTreeLayerState_union hfin' h1F' hconn'
          extF hext_mem hext_out (layer n) hp_mem (invLetter (parentStep g hg1))
        rwa [parent_mul_inv_parentStep hg1] at hmul
  refine ⟨⋃ n : ℕ, (layer n).centers,
    isTilingCenterSet_iff_iUnion_and_pairwiseDisjoint.mpr ⟨?_, ?_⟩⟩
  · refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    obtain ⟨c, hc, hgc⟩ := Set.mem_iUnion₂.mp (hball_sub (FreeGroup.norm g) g le_rfl)
    exact Set.mem_iUnion₂.mpr ⟨c, Set.mem_iUnion.mpr ⟨FreeGroup.norm g, hc⟩, hgc⟩
  · intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hc₁
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hc₂
    exact (layer (max n₁ n₂)).pairwiseDisjoint
      (hmono (le_max_left n₁ n₂) hn₁) (hmono (le_max_right n₁ n₂) hn₂) hne

/-- **Akhmedov–Fulghesu Connected-Set Tiling Theorem** (`FreeGroup α` form): every finite subset
`F ⊆ FreeGroup α` (`[Finite α]`) of cardinality at least `2` whose induced subgraph in `freeGraph α`
is connected is a tile of `FreeGroup α`. -/
theorem isTile_of_connected_freeGraph {α : Type*} [Finite α] {F : Set (FreeGroup α)}
    (hfin : F.Finite) (hcard : 2 ≤ F.ncard) (hconn : ((freeGraph α).induce F).Connected) :
    IsTile F :=
  isTile_iff_isLeftTile.mpr ⟨hfin, hcard, isLeftTile_of_connected_freeGraph hfin hconn⟩

/-- **Akhmedov–Fulghesu Connected-Set Tiling Theorem** (`FreeGroup (Fin k)` form): every finite
subset `F ⊆ FreeGroup (Fin k)` of cardinality at least `2` whose induced subgraph in
`freeCayleyGraph k` is connected is a tile of `FreeGroup (Fin k)`. -/
theorem isTile_of_connected_freeCayleyGraph {k : ℕ} {F : Set (FreeGroup (Fin k))}
    (hfin : F.Finite) (hcard : 2 ≤ F.ncard)
    (hconn : ((freeCayleyGraph k).induce F).Connected) :
    IsTile F :=
  isTile_of_connected_freeGraph hfin hcard hconn

end ConnectedSetsAreTiles

/-! ### 4. Balls and Punctured Balls in `FreeGroup (Fin k)` -/

section BallsAndPuncturedBalls

/-- Every ball `freeCayleyBall k r` in `FreeGroup (Fin k)` induces a connected subgraph of
`freeCayleyGraph k`. -/
theorem connected_induce_freeCayleyBall (k r : ℕ) :
    ((freeCayleyGraph k).induce (freeCayleyBall k r)).Connected := by
  rw [freeCayleyGraph_eq_freeGraph]
  have h1 : (1 : FreeGroup (Fin k)) ∈ freeCayleyBall k r := by simp
  have _ : Nonempty (freeCayleyBall k r) := ⟨⟨1, h1⟩⟩
  have hreach : ∀ (n : ℕ) (g : FreeGroup (Fin k)) (hg : g ∈ freeCayleyBall k r),
      FreeGroup.norm g = n →
      ((freeGraph (Fin k)).induce (freeCayleyBall k r)).Reachable ⟨1, h1⟩ ⟨g, hg⟩ := by
    intro n
    induction n with
    | zero =>
      intro g hg hn
      have hg1 : g = 1 := FreeGroup.norm_eq_zero.mp hn
      subst hg1; exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      intro g hg hn
      have hg_ne : g ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at hn; omega
      have hnp := norm_parent_add_one hg_ne
      have hp_mem : parent g ∈ freeCayleyBall k r := by
        rw [mem_freeCayleyBall_iff] at hg ⊢; omega
      have hadj : ((freeGraph (Fin k)).induce (freeCayleyBall k r)).Adj
          ⟨parent g, hp_mem⟩ ⟨g, hg⟩ := (adj_parent hg_ne).symm
      exact (ih (parent g) hp_mem (by omega)).trans hadj.reachable
  exact SimpleGraph.Connected.mk fun x y ↦
    (hreach _ x.1 x.2 rfl).symm.trans (hreach _ y.1 y.2 rfl)

/-- Every closed ball `freeCayleyBall k r` of positive radius `1 ≤ r` in `FreeGroup (Fin k)`
(`1 ≤ k`) is a tile. -/
theorem isTile_freeCayleyBall {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    IsTile (freeCayleyBall k r) := by
  refine isTile_of_connected_freeCayleyGraph (finite_freeCayleyBall k r) ?_
    (connected_induce_freeCayleyBall k r)
  let a₀ : FreeGroup (Fin k) := FreeGroup.of ⟨0, hk⟩
  have ha₀_norm : FreeGroup.norm a₀ = 1 := norm_signedGen (⟨0, hk⟩, true)
  have hne : (1 : FreeGroup (Fin k)) ≠ a₀ := fun h ↦ by
    have hn := congrArg FreeGroup.norm h
    rw [FreeGroup.norm_one, ha₀_norm] at hn; omega
  have hsub : ({1, a₀} : Set (FreeGroup (Fin k))) ⊆ freeCayleyBall k r := by
    rintro x (rfl | rfl)
    · simp
    · rw [mem_freeCayleyBall_iff, ha₀_norm]; exact hr
  calc 2 = ({1, a₀} : Set (FreeGroup (Fin k))).ncard := (Set.ncard_pair hne).symm
    _ ≤ (freeCayleyBall k r).ncard := Set.ncard_le_ncard hsub (finite_freeCayleyBall k r)

/-- In `FreeGroup (Fin k)` (`1 ≤ k`), the unit ball `freeCayleyBall k 1` is a tile. -/
theorem isTile_freeCayleyBall_one {k : ℕ} (hk : 1 ≤ k) : IsTile (freeCayleyBall k 1) :=
  isTile_freeCayleyBall hk le_rfl

/-- In rank `k = 0`, no ball `freeCayleyBall 0 r` is a tile (since `FreeGroup (Fin 0)` is
trivial). -/
theorem not_isTile_freeCayleyBall_zero_left (r : ℕ) : ¬ IsTile (freeCayleyBall 0 r) := by
  intro hTile
  have hsub : Subsingleton (FreeGroup (Fin 0)) :=
    ⟨fun x y ↦ by
      have hx : x.toWord = [] := by
        cases hw : x.toWord with
        | nil => rfl
        | cons hd _ => exact Fin.elim0 hd.1
      have hy : y.toWord = [] := by
        cases hw : y.toWord with
        | nil => rfl
        | cons hd _ => exact Fin.elim0 hd.1
      rw [← FreeGroup.mk_toWord (x := x), ← FreeGroup.mk_toWord (x := y), hx, hy]⟩
  have _ : Nontrivial (FreeGroup (Fin 0)) := hTile.nontrivial
  exact not_subsingleton (FreeGroup (Fin 0)) hsub

/-- The radius-`0` ball `freeCayleyBall k 0 = {1}` is never a tile. -/
theorem not_isTile_freeCayleyBall_zero_right (k : ℕ) : ¬ IsTile (freeCayleyBall k 0) := by
  rw [freeCayleyBall_zero]; exact not_isTile_singleton 1

private def chooseNonBacktrack {k : ℕ} (hk : 1 ≤ k) (a : Fin k × Bool) : Fin k × Bool :=
  if (⟨0, hk⟩, true) = invLetter a then (⟨0, hk⟩, false) else (⟨0, hk⟩, true)

private lemma chooseNonBacktrack_ne_invLetter {k : ℕ} (hk : 1 ≤ k) (a : Fin k × Bool) :
    chooseNonBacktrack hk a ≠ invLetter a := by
  unfold chooseNonBacktrack
  split_ifs with h
  · rw [← h]; intro heq; have hs := congrArg Prod.snd heq; simp at hs
  · exact h

private def inSphereOneCenterWord {k : ℕ} (hk : 1 ≤ k) : List (Fin k × Bool) → Bool
  | [] => false
  | [m] => decide (m = (⟨0, hk⟩, true))
  | m :: a :: tl => (!inSphereOneCenterWord hk tl) && decide (m = chooseNonBacktrack hk a)

private def sphereOneCenter {k : ℕ} (hk : 1 ≤ k) : Set (FreeGroup (Fin k)) :=
  {c | inSphereOneCenterWord hk c⁻¹.toWord = true}

private lemma existsUnique_mul_signedGen_mem_sphereOneCenter {k : ℕ} (hk : 1 ≤ k)
    (u : FreeGroup (Fin k)) :
    ∃! l : Fin k × Bool, u * signedGen l ∈ sphereOneCenter hk := by
  cases hw : u⁻¹.toWord with
  | nil =>
    refine ⟨((⟨0, hk⟩ : Fin k), false), ?_, fun l hl ↦ ?_⟩
    · change inSphereOneCenterWord hk (u * signedGen ((⟨0, hk⟩ : Fin k), false))⁻¹.toWord = true
      rw [toWord_inv_mul_signedGen, hw]; rfl
    · change inSphereOneCenterWord hk (u * signedGen l)⁻¹.toWord = true at hl
      rw [toWord_inv_mul_signedGen, hw, inSphereOneCenterWord, decide_eq_true_eq] at hl
      simpa using congrArg invLetter hl
  | cons a tl =>
    cases htl : inSphereOneCenterWord hk tl with
    | true =>
      refine ⟨a, ?_, fun l hl ↦ ?_⟩
      · change inSphereOneCenterWord hk (u * signedGen a)⁻¹.toWord = true
        rw [toWord_inv_mul_signedGen, hw]; simp [htl]
      · change inSphereOneCenterWord hk (u * signedGen l)⁻¹.toWord = true at hl
        rw [toWord_inv_mul_signedGen, hw] at hl
        by_cases hal : a = l
        · exact hal.symm
        · simp [hal, inSphereOneCenterWord, htl] at hl
    | false =>
      let l0 : Fin k × Bool := invLetter (chooseNonBacktrack hk a)
      have hal0 : a ≠ l0 := fun heq ↦ by
        have hinv := congrArg invLetter heq
        rw [invLetter_invLetter] at hinv
        exact chooseNonBacktrack_ne_invLetter hk a hinv.symm
      refine ⟨l0, ?_, fun l hl ↦ ?_⟩
      · change inSphereOneCenterWord hk (u * signedGen l0)⁻¹.toWord = true
        rw [toWord_inv_mul_signedGen, hw]; simp [hal0, inSphereOneCenterWord, htl, l0]
      · change inSphereOneCenterWord hk (u * signedGen l)⁻¹.toWord = true at hl
        rw [toWord_inv_mul_signedGen, hw] at hl
        by_cases hal : a = l
        · simp [hal, htl] at hl
        · simp only [hal, ↓reduceIte, inSphereOneCenterWord, htl, Bool.not_false, Bool.true_and,
            decide_eq_true_eq] at hl
          have hinv := congrArg invLetter hl
          rwa [invLetter_invLetter] at hinv

private lemma isTilingCenterSet_sphereOneCenter {k : ℕ} (hk : 1 ≤ k) :
    IsTilingCenterSet (freeCayleySphere k 1) (sphereOneCenter hk) := by
  rw [isTilingCenterSet_iff]
  refine ⟨fun u ↦ ?_, fun c₁ hc₁ s₁ hs₁ c₂ hc₂ s₂ hs₂ heq ↦ ?_⟩
  · obtain ⟨l, hl, -⟩ := existsUnique_mul_signedGen_mem_sphereOneCenter hk u
    refine ⟨u * signedGen l, hl, signedGen (invLetter l), norm_signedGen (invLetter l), ?_⟩
    rw [signedGen_invLetter, mul_assoc, mul_inv_cancel, mul_one]
  · have hs₁_adj : (freeGraph (Fin k)).Adj (c₂ * s₂) c₁ := by
      apply wordDist_eq_one_iff_adj.mp
      rw [wordDist_comm, wordDist, ← heq, inv_mul_cancel_left]
      exact hs₁
    have hs₂_adj : (freeGraph (Fin k)).Adj (c₂ * s₂) c₂ := by
      apply wordDist_eq_one_iff_adj.mp
      rw [wordDist_comm, wordDist, inv_mul_cancel_left]
      exact hs₂
    obtain ⟨l₁, hl₁⟩ := (freeGraph_adj_iff_signedGen (c₂ * s₂) c₁).mp hs₁_adj
    obtain ⟨l₂, hl₂⟩ := (freeGraph_adj_iff_signedGen (c₂ * s₂) c₂).mp hs₂_adj
    have hl_eq : l₁ = l₂ :=
      (existsUnique_mul_signedGen_mem_sphereOneCenter hk (c₂ * s₂)).unique
        (hl₁ ▸ hc₁) (hl₂ ▸ hc₂)
    have hc_eq : c₁ = c₂ := hl₁.trans (hl_eq ▸ hl₂.symm)
    subst hc_eq
    exact ⟨rfl, mul_left_cancel heq⟩

/-- In `FreeGroup (Fin k)` (`1 ≤ k`), the unit sphere `freeCayleySphere k 1` is a tile. -/
theorem isTile_freeCayleySphere_one {k : ℕ} (hk : 1 ≤ k) :
    IsTile (freeCayleySphere k 1) := by
  rw [isTile_def]
  refine ⟨finite_freeCayleySphere k 1, ?_, sphereOneCenter hk,
    isTilingCenterSet_sphereOneCenter hk⟩
  let aPos : FreeGroup (Fin k) := signedGen (⟨0, hk⟩, true)
  let aNeg : FreeGroup (Fin k) := signedGen (⟨0, hk⟩, false)
  have hne : aPos ≠ aNeg := fun h ↦ by have hinj := signedGen_injective h; simp at hinj
  have hsub : ({aPos, aNeg} : Set (FreeGroup (Fin k))) ⊆ freeCayleySphere k 1 := by
    rintro x (rfl | rfl) <;> exact norm_signedGen _
  calc 2 = ({aPos, aNeg} : Set (FreeGroup (Fin k))).ncard := (Set.ncard_pair hne).symm
    _ ≤ (freeCayleySphere k 1).ncard := Set.ncard_le_ncard hsub (finite_freeCayleySphere k 1)

/-- In `FreeGroup (Fin k)` (`1 ≤ k`), the punctured unit ball `freeCayleyBall k 1 \ {1}` is a
tile. -/
theorem isTile_freeCayleyBall_one_sdiff_one {k : ℕ} (hk : 1 ≤ k) :
    IsTile (freeCayleyBall k 1 \ {1}) := by
  rw [freeCayleyBall_one_sdiff_one_eq_sphere]
  exact isTile_freeCayleySphere_one hk

/-- For every radius `2 ≤ r` and rank `k`, the punctured ball `freeCayleyBall k r \ {1}` is never a
tile of `FreeGroup (Fin k)`. -/
theorem not_isTile_freeCayleyBall_sdiff_one {k r : ℕ} (hr : 2 ≤ r) :
    ¬ IsTile (freeCayleyBall k r \ {1}) := by
  intro hTile
  obtain ⟨_, _, C₀, hC₀⟩ := (isTile_def _).mp hTile
  obtain ⟨C, h1C, hC⟩ := hC₀.exists_one_mem
  obtain ⟨hex, huniq⟩ := isTilingCenterSet_iff.mp hC
  obtain ⟨c, hcC, f, ⟨hf_ball, hf_ne⟩, hcf⟩ := hex 1
  rw [mem_freeCayleyBall_iff] at hf_ball
  rw [Set.mem_singleton_iff] at hf_ne
  have hc_eq : c = f⁻¹ := eq_inv_of_mul_eq_one_left hcf
  have hc_ne : c ≠ 1 := by rw [hc_eq, inv_ne_one]; exact hf_ne
  have hc_norm_le : FreeGroup.norm c ≤ r := by rw [hc_eq, FreeGroup.norm_inv_eq]; exact hf_ball
  by_cases hc1 : FreeGroup.norm c = 1
  · have hc_adj : (freeGraph (Fin k)).Adj 1 c :=
      wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left, hc1])
    obtain ⟨l, hl⟩ := (freeGraph_adj_iff_signedGen 1 c).mp hc_adj
    rw [one_mul] at hl
    have hc_mem : c ∈ freeCayleyBall k r \ {1} := ⟨hc_norm_le, hc_ne⟩
    have hc2_norm : FreeGroup.norm (c ^ 2) = 2 := by rw [hl, norm_signedGen_pow]
    have hc2_mem : c ^ 2 ∈ freeCayleyBall k r \ {1} :=
      ⟨by rw [mem_freeCayleyBall_iff, hc2_norm]; exact hr,
       fun h1 ↦ by rw [Set.mem_singleton_iff.mp h1, FreeGroup.norm_one] at hc2_norm; omega⟩
    have heq : (1 : FreeGroup (Fin k)) * c ^ 2 = c * c := by rw [one_mul, sq]
    exact hc_ne (huniq h1C hc2_mem hcC hc_mem heq).1.symm
  · let u : FreeGroup (Fin k) := firstStep c hc_ne
    have hu_norm : FreeGroup.norm u = 1 := by
      rw [← wordDist_one_left]; exact wordDist_eq_one_iff_adj.mpr (adj_one_firstStep hc_ne)
    have hu_mem : u ∈ freeCayleyBall k r \ {1} :=
      ⟨by rw [mem_freeCayleyBall_iff, hu_norm]; omega,
       fun h1 ↦ by rw [Set.mem_singleton_iff.mp h1, FreeGroup.norm_one] at hu_norm; omega⟩
    have hcu_dist : FreeGroup.norm (c⁻¹ * u) + 1 = FreeGroup.norm c := by
      change wordDist c u + 1 = FreeGroup.norm c
      rw [wordDist_comm]; exact wordDist_firstStep_add_one hc_ne
    have hc_pos : 1 ≤ FreeGroup.norm c :=
      Nat.one_le_iff_ne_zero.mpr (mt FreeGroup.norm_eq_zero.mp hc_ne)
    have hcu_mem : c⁻¹ * u ∈ freeCayleyBall k r \ {1} :=
      ⟨by rw [mem_freeCayleyBall_iff]; omega,
       by rw [Set.mem_singleton_iff, ← FreeGroup.norm_eq_zero]; omega⟩
    have heq : (1 : FreeGroup (Fin k)) * u = c * (c⁻¹ * u) := by group
    exact hc_ne (huniq h1C hu_mem hcC hcu_mem heq).1.symm

/-- Exact characterization of punctured balls `freeCayleyBall k r \ {1}` (`1 ≤ k`):
`freeCayleyBall k r \ {1}` is a tile of `FreeGroup (Fin k)` if and only if `r = 1`. -/
theorem isTile_freeCayleyBall_sdiff_one_iff {k r : ℕ} (hk : 1 ≤ k) :
    IsTile (freeCayleyBall k r \ {1}) ↔ r = 1 := by
  constructor
  · intro hTile
    rcases r with _ | _ | n
    · rw [freeCayleyBall_zero, Set.sdiff_self] at hTile
      exact absurd hTile not_isTile_empty
    · rfl
    · exact absurd hTile (not_isTile_freeCayleyBall_sdiff_one (by omega))
  · rintro rfl
    exact isTile_freeCayleyBall_one_sdiff_one hk

/-- Geometric verification of Property `(P)` for non-abelian and rank-`1` finitely generated free
groups `FreeGroup (Fin k)` (`1 ≤ k`) directly via metric balls `freeCayleyBall k r`. -/
theorem hasPropertyP_freeGroup_fin_via_balls {k : ℕ} (hk : 1 ≤ k) :
    HasPropertyP (FreeGroup (Fin k)) := by
  classical
  rw [hasPropertyP_iff_finset]
  intro K
  let R : ℕ := (K.sup FreeGroup.norm) + 1
  refine ⟨(finite_freeCayleyBall k R).toFinset, fun g hg ↦ ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset, mem_freeCayleyBall_iff]
    have hle : FreeGroup.norm g ≤ K.sup FreeGroup.norm := Finset.le_sup hg
    omega
  · rw [Set.Finite.coe_toFinset]
    exact isTile_freeCayleyBall hk (by omega)

end BallsAndPuncturedBalls

/-! ### 5. Spheres in `FreeGroup (Fin k)`: Rank `k ≥ 2` vs Rank `k = 1` -/

section Spheres

private lemma exists_letter_ne_pair {k : ℕ} (hk : 2 ≤ k) (p₁ p₂ : Fin k × Bool) :
    ∃ l : Fin k × Bool, l ≠ p₁ ∧ l ≠ p₂ := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  by_cases h1 : p₁.1 = i₀
  · by_cases h2 : p₂.1 = i₀
    · refine ⟨(i₁, true), fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have := congrArg Fin.val ((congrArg Prod.fst heq).trans h1)
        simp [i₀, i₁] at this
      · have := congrArg Fin.val ((congrArg Prod.fst heq).trans h2)
        simp [i₀, i₁] at this
    · refine ⟨(i₀, !p₁.2), fun heq ↦ ?_, fun heq ↦ h2 (congrArg Prod.fst heq).symm⟩
      have hs := congrArg Prod.snd heq
      cases p₁.2 <;> simp at hs
  · refine ⟨(i₀, !p₂.2), fun heq ↦ h1 (congrArg Prod.fst heq).symm, fun heq ↦ ?_⟩
    have hs := congrArg Prod.snd heq
    cases p₂.2 <;> simp at hs

private lemma not_even_norm_mem_sphere_center {k r m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hmr : m + 1 ≤ r) {C : Set (FreeGroup (Fin k))}
    (hC : IsTilingCenterSet (freeCayleySphere k r) C) (h1C : (1 : FreeGroup (Fin k)) ∈ C)
    {c : FreeGroup (Fin k)} (hcC : c ∈ C) (hnorm : FreeGroup.norm c = 2 * m) :
    False := by
  let w₁ : List (Fin k × Bool) := c.toWord.take m
  let w₂ : List (Fin k × Bool) := c.toWord.drop m
  let u₁ : FreeGroup (Fin k) := FreeGroup.mk w₁
  let u₂ : FreeGroup (Fin k) := FreeGroup.mk w₂
  have hc_mul : u₁ * u₂ = c := by
    rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
  have hw_len : c.toWord.length = 2 * m := hnorm
  have hu₁_le : FreeGroup.norm u₁ ≤ m := FreeGroup.norm_mk_le.trans (by simp [w₁, hw_len])
  have hu₂_le : FreeGroup.norm u₂ ≤ m := FreeGroup.norm_mk_le.trans (by simp [w₂, hw_len]; omega)
  have hsum : 2 * m ≤ FreeGroup.norm u₁ + FreeGroup.norm u₂ := by
    rw [← hnorm, ← hc_mul]; exact FreeGroup.norm_mul_le u₁ u₂
  have hu₁_norm : FreeGroup.norm u₁ = m := by omega
  have hu₂_norm : FreeGroup.norm u₂⁻¹ = m := by rw [FreeGroup.norm_inv_eq]; omega
  have hu₁_ne : u₁ ≠ 1 := fun h1 ↦ by rw [h1, FreeGroup.norm_one] at hu₁_norm; omega
  have hu₂_ne : u₂⁻¹ ≠ 1 := fun h1 ↦ by rw [h1, FreeGroup.norm_one] at hu₂_norm; omega
  obtain ⟨l₃, hl₃_1, hl₃_2⟩ :=
    exists_letter_ne_pair hk (parentStep u₁ hu₁_ne) (parentStep u₂⁻¹ hu₂_ne)
  let z : FreeGroup (Fin k) := u₁ * signedGen l₃ ^ (r - m)
  have hz_norm : FreeGroup.norm z = r := by
    rw [norm_mul_signedGen_pow_of_ne_parentStep hu₁_ne hl₃_1, hu₁_norm]; omega
  have hcz_eq : c⁻¹ * z = u₂⁻¹ * signedGen l₃ ^ (r - m) := by simp only [z, ← hc_mul]; group
  have hcz_norm : FreeGroup.norm (c⁻¹ * z) = r := by
    rw [hcz_eq, norm_mul_signedGen_pow_of_ne_parentStep hu₂_ne hl₃_2, hu₂_norm]; omega
  obtain ⟨-, huniq⟩ := isTilingCenterSet_iff.mp hC
  have heq : (1 : FreeGroup (Fin k)) * z = c * (c⁻¹ * z) := by group
  have h1c : (1 : FreeGroup (Fin k)) = c := (huniq h1C hz_norm hcC hcz_norm heq).1
  rw [← h1c, FreeGroup.norm_one] at hnorm
  omega

/-- **Sphere Tiling Criterion in Non-Abelian Free Groups**: for `2 ≤ k`, the sphere
`freeCayleySphere k r` in `FreeGroup (Fin k)` is a tile if and only if `r = 1`. -/
theorem isTile_freeCayleySphere_iff {k r : ℕ} (hk : 2 ≤ k) :
    IsTile (freeCayleySphere k r) ↔ r = 1 := by
  constructor
  · intro hTile
    rcases r with _ | r'
    · rw [freeCayleySphere_zero] at hTile
      exact absurd hTile (not_isTile_singleton 1)
    · rcases r' with _ | n
      · rfl
      · set r := n + 2
        obtain ⟨_, _, C₀, hC₀⟩ := (isTile_def _).mp hTile
        obtain ⟨C, h1C, hC⟩ := hC₀.exists_one_mem
        obtain ⟨hex, -⟩ := isTilingCenterSet_iff.mp hC
        rcases Nat.even_or_odd r with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
        · obtain ⟨c, hcC, f, hfS, hcf⟩ := hex 1
          have hc_norm : FreeGroup.norm c = 2 * m := by
            have hc_inv : c = f⁻¹ := eq_inv_of_mul_eq_one_left hcf
            rw [hc_inv, FreeGroup.norm_inv_eq, mem_freeCayleySphere_iff.mp hfS, hm_eq]
            omega
          exact False.elim (not_even_norm_mem_sphere_center hk
            (by omega) (by omega) hC h1C hcC hc_norm)
        · let x : FreeGroup (Fin k) := signedGen (⟨0, by omega⟩, true)
          have hadj_x : (freeGraph (Fin k)).Adj 1 x :=
            (freeGraph_adj_iff_signedGen 1 x).mpr ⟨(⟨0, by omega⟩, true), (one_mul x).symm⟩
          obtain ⟨c, hcC, f, hfS, hcf⟩ := hex x
          have hdist_xc : wordDist x c = r := by
            rw [wordDist_comm, wordDist, ← hcf, inv_mul_cancel_left]
            exact hfS
          rcases wordDist_adj_diff_one hadj_x c with hdiff | hdiff
          · rw [wordDist_one_left, hdist_xc] at hdiff
            exact False.elim (not_even_norm_mem_sphere_center hk
              (by omega) (by omega) hC h1C hcC (m := m) (by omega))
          · rw [wordDist_one_left, hdist_xc] at hdiff
            exact False.elim (not_even_norm_mem_sphere_center hk
              (m := m + 1) (by omega) (by omega) hC h1C hcC (by omega))
  · rintro rfl
    exact isTile_freeCayleySphere_one (by omega)

private lemma eq_signedGen_pow_of_norm_fin_one {n : ℕ} (hn : 1 ≤ n)
    {g : FreeGroup (Fin 1)} (hg : FreeGroup.norm g = n) :
    ∃ b : Bool, g = signedGen (0, b) ^ n := by
  induction n generalizing g with
  | zero => omega
  | succ m ih =>
    have hg_ne : g ≠ 1 := by rintro rfl; rw [FreeGroup.norm_one] at hg; omega
    rcases m with _ | m'
    · have hadj : (freeGraph (Fin 1)).Adj 1 g :=
        wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left, hg])
      obtain ⟨⟨i, b⟩, hgb⟩ := (freeGraph_adj_iff_signedGen 1 g).mp hadj
      rw [Subsingleton.elim i 0, one_mul] at hgb
      exact ⟨b, by rw [hgb, pow_one]⟩
    · have hnp := norm_parent_add_one hg_ne
      obtain ⟨b, hb⟩ := ih (Nat.succ_pos m') (g := parent g) (by omega)
      let l : Fin 1 × Bool := invLetter (parentStep g hg_ne)
      have hl_zero : l.1 = 0 := Subsingleton.elim l.1 0
      have hmul := parent_mul_inv_parentStep hg_ne
      change parent g * signedGen l = g at hmul
      by_cases hbl : l.2 = b
      · refine ⟨b, ?_⟩
        rw [← hmul, hb, show l = (0, b) from Prod.ext hl_zero hbl, ← pow_succ]
      · exfalso
        have hl_inv : l = invLetter (0, b) :=
          Prod.ext hl_zero (by cases hb_val : l.2 <;> cases b <;> simp_all [invLetter])
        have hg_eq : g = signedGen (0, b) ^ m' := by
          rw [← hmul, hb, hl_inv, signedGen_invLetter, pow_succ, mul_inv_cancel_right]
        rw [hg_eq, norm_signedGen_pow] at hg
        omega

/-- Sharpness of the rank bound `2 ≤ k` for spheres: in rank `k = 1`, **every** positive-radius
sphere `freeCayleySphere 1 r` (`1 ≤ r`) is a two-element tile `{a ^ r, (a⁻¹) ^ r}` of
`FreeGroup (Fin 1)`. -/
theorem isTile_freeCayleySphere_rank_one {r : ℕ} (hr : 1 ≤ r) :
    IsTile (freeCayleySphere 1 r) := by
  let x : FreeGroup (Fin 1) := signedGen (0, true) ^ r
  let y : FreeGroup (Fin 1) := signedGen (0, false) ^ r
  have hsph_eq : freeCayleySphere 1 r = {x, y} := by
    ext g
    simp only [mem_freeCayleySphere_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hg
      obtain ⟨b, rfl⟩ := eq_signedGen_pow_of_norm_fin_one hr hg
      cases b
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl) <;> exact norm_signedGen_pow _ r
  have hxy_inv : x⁻¹ * y = signedGen (0, false) ^ (2 * r) := by
    have hx_inv : x⁻¹ = signedGen (0, false) ^ r := by
      simp only [x, ← inv_pow, ← signedGen_invLetter, invLetter_mk, Bool.not_true]
    rw [hx_inv, two_mul, pow_add]
  have hpow_norm : ∀ n : ℕ, FreeGroup.norm ((x⁻¹ * y) ^ n) = 2 * r * n := fun n ↦ by
    rw [hxy_inv, ← pow_mul, norm_signedGen_pow]
  have hxy : x ≠ y := fun heq ↦ by
    have h1 : (x⁻¹ * y) ^ 1 = 1 := by rw [pow_one, heq, inv_mul_cancel]
    have hn := hpow_norm 1
    rw [h1, FreeGroup.norm_one] at hn; omega
  rw [hsph_eq, isTile_pair_iff hxy]
  left
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn_pos, hpow⟩
  have hn := hpow_norm n
  rw [hpow, FreeGroup.norm_one] at hn
  rcases mul_eq_zero.mp hn.symm with h2r | hn0 <;> omega

end Spheres

end Papers.arxiv_2309_02607
