module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suresh Manjanath Hegde, Shashanka
   Kulamarva, "A Graph-Theoretic Model for a Generic Three-Jug Puzzle", arXiv:2308.13868 (v1),
   https://arxiv.org/abs/2308.13868. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Papers.arxiv_2308_13868.ModelEquivalence

/-!
# Solvability Characterization and Optimal Solutions

This module formalizes Corollary 2 and the optimal-solution existence
theorem of Section 4 of Hegde and Kulamarva (`arXiv:2308.13868v1`):

1. **Equal-halves equivalence**: `ThreeJugPuzzle.CanReachTarget`,
   `ThreeJugPuzzle.HasEqualHalvesSolution`, `canReachTarget_of_half_vol`, and
   `hasEqualHalvesSolution_iff_canReachTarget`, showing that reaching `(d / 2, d / 2, 0)` is
   equivalent to reaching any distribution in which some jug holds `d / 2` gallons.
2. **Solvability via directed paths**:
   `isDirectedPathFromTo_iff_exists_arrowWalk`, `canReachTarget_iff_reflTransGen`,
   `canReachTarget_iff_exists_isPath`, `hasEqualHalvesSolution_iff_exists_isPath`, and
   `hasEqualHalvesSolution_iff_isDirectedPathFromTo`.
3. **Optimal (minimum-pour) solutions (Section 4)**: `exists_shortest_pour_walk`, establishing
   that every solvable generic three-jug puzzle admits a shortest simple directed path in `jugGraph`
   whose lifted sequence of measurable pours achieves the minimum possible pour count
   `(jugGraph P.quad).edist (P.initCoord hP) (P.targetCoord hP)`.

## Main declarations

- `Papers.arxiv_2308_13868.ThreeJugPuzzle.CanReachTarget`
- `Papers.arxiv_2308_13868.ThreeJugPuzzle.HasEqualHalvesSolution`
- `Papers.arxiv_2308_13868.isDirectedPathFromTo_iff_exists_arrowWalk`
- `Papers.arxiv_2308_13868.hasEqualHalvesSolution_iff_canReachTarget`
- `Papers.arxiv_2308_13868.canReachTarget_iff_exists_isPath`
- `Papers.arxiv_2308_13868.hasEqualHalvesSolution_iff_exists_isPath`
- `Papers.arxiv_2308_13868.hasEqualHalvesSolution_iff_isDirectedPathFromTo`
- `Papers.arxiv_2308_13868.exists_shortest_pour_walk`

## Source correspondence

- `ThreeJug.tex` (`arXiv:2308.13868v1`):
  - Section 3, Corollary 2:
    `canReachTarget_iff_exists_isPath`, `hasEqualHalvesSolution_iff_exists_isPath`, and
    `hasEqualHalvesSolution_iff_isDirectedPathFromTo`.
  - Section 4 (minimum number of measurable pours): `exists_shortest_pour_walk`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_13868

open Relation TauCeti

/-! ### 1. Directed-Path Bridge -/

/-- A vertex list `L` is a `Digraph.IsDirectedPathFromTo` from `u` to `v` in `D` if and only if
`L` is the vertex sequence of a simple directed path `ArrowWalk D.AdjHom u v`. -/
theorem isDirectedPathFromTo_iff_exists_arrowWalk {V : Type*} {D : Digraph V}
    {L : List V} {u v : V} :
    D.IsDirectedPathFromTo L u v ↔
      ∃ p : ArrowWalk D.AdjHom u v, p.IsPath ∧ p.vertices = L := by
  constructor
  · intro h
    rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff] at h
    rcases h with ⟨⟨_, hnodup, hchain⟩, hhead, hlast⟩
    obtain ⟨p, hp⟩ := ArrowWalk.exists_vertices_eq_of_isChain (Q := D.AdjHom)
      (hchain.imp fun _ _ hadj ↦ ⟨⟨hadj⟩⟩) hhead hlast
    refine ⟨p, ?_, hp⟩
    rw [ArrowWalk.isPath_def, hp]
    exact hnodup
  · rintro ⟨p, hp, rfl⟩
    rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
    refine ⟨⟨@Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ u v p,
      (ArrowWalk.isPath_def p).mp hp, Digraph.isChain_vertices p⟩,
      @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ u v p, p.vertices_getLast?⟩

/-! ### 2. Solvability Definitions and Equal-Halves Equivalence -/

namespace ThreeJugPuzzle

/-- Reachability of the canonical target distribution `(d / 2, d / 2, 0)` from `P.initVols`
by a sequence of measurable pours. -/
def CanReachTarget (P : ThreeJugPuzzle) : Prop :=
  ReflTransGen (IsMeasurablePour P.quad) P.initVols P.targetVols

/-- Definitional unfolding of `ThreeJugPuzzle.CanReachTarget`. -/
lemma canReachTarget_def (P : ThreeJugPuzzle) :
    P.CanReachTarget = ReflTransGen (IsMeasurablePour P.quad) P.initVols P.targetVols := rfl

/-- Characterization of `ThreeJugPuzzle.CanReachTarget`. -/
@[simp, grind =] theorem canReachTarget_iff {P : ThreeJugPuzzle} :
    P.CanReachTarget ↔ ReflTransGen (IsMeasurablePour P.quad) P.initVols P.targetVols := .rfl

/-- Solvability in the sense of dividing `d` gallons into two equal halves: reaching some
distribution in which at least one jug holds `d / 2` gallons (so the other two hold `d / 2`). -/
def HasEqualHalvesSolution (P : ThreeJugPuzzle) : Prop :=
  ∃ w : JugVolumes, ReflTransGen (IsMeasurablePour P.quad) P.initVols w ∧
    (w.volA = P.d / 2 ∨ w.volB = P.d / 2 ∨ w.volC = P.d / 2)

/-- Definitional unfolding of `ThreeJugPuzzle.HasEqualHalvesSolution`. -/
lemma hasEqualHalvesSolution_def (P : ThreeJugPuzzle) :
    P.HasEqualHalvesSolution =
      (∃ w : JugVolumes, ReflTransGen (IsMeasurablePour P.quad) P.initVols w ∧
        (w.volA = P.d / 2 ∨ w.volB = P.d / 2 ∨ w.volC = P.d / 2)) := rfl

/-- Characterization of `ThreeJugPuzzle.HasEqualHalvesSolution`. -/
@[simp, grind =] theorem hasEqualHalvesSolution_iff {P : ThreeJugPuzzle} :
    P.HasEqualHalvesSolution ↔
      ∃ w : JugVolumes, ReflTransGen (IsMeasurablePour P.quad) P.initVols w ∧
        (w.volA = P.d / 2 ∨ w.volB = P.d / 2 ∨ w.volC = P.d / 2) := .rfl

end ThreeJugPuzzle

private lemma isDistribution_of_reflTransGen {Q : JugQuadruple} {w₀ w : JugVolumes}
    (hw₀ : Q.IsDistribution w₀) (hreach : ReflTransGen (IsMeasurablePour Q) w₀ w) :
    Q.IsDistribution w := by
  induction hreach with
  | refl => exact hw₀
  | tail _ hpour _ => exact hpour.isDistribution_right

/-- Any valid distribution in which at least one jug holds `P.d / 2` gallons can reach the
canonical target `(d / 2, d / 2, 0)` in at most two measurable pours. -/
theorem canReachTarget_of_half_vol {P : ThreeJugPuzzle} (hP : P.IsGeneric) {w : JugVolumes}
    (hw : P.quad.IsDistribution w)
    (hhalf : w.volA = P.d / 2 ∨ w.volB = P.d / 2 ∨ w.volC = P.d / 2) :
    ReflTransGen (IsMeasurablePour P.quad) w P.targetVols := by
  have hadm := hP.1
  have h2k : 2 * (P.d / 2) = P.d := hadm.two_mul_half
  have hkb : P.d / 2 ≤ P.b := hadm.half_le_b
  have hka : P.d / 2 < P.a := hadm.half_lt_a
  have hw_dist : P.quad.IsDistribution w := hw
  rcases hw with ⟨ha, hb, hc, hsum⟩
  simp only [ThreeJugPuzzle.quad_a, ThreeJugPuzzle.quad_b, ThreeJugPuzzle.quad_c,
    ThreeJugPuzzle.quad_d] at ha hb hc hsum
  rcases hhalf with ha_half | hb_half | hc_half
  · by_cases hc0 : w.volC = 0
    · have hweq : w = P.targetVols := by
        apply JugVolumes.ext <;> simp only [ThreeJugPuzzle.targetVols_def] <;> omega
      rw [hweq]
    · refine .single ⟨hw_dist, .C, .B, by decide, ?_, ?_, ?_⟩
      · simp only [JugVolumes.vol_C]; omega
      · simp only [JugVolumes.vol_B, JugQuadruple.capacity_B, ThreeJugPuzzle.quad_b]; omega
      · apply JugVolumes.ext <;>
          simp only [ThreeJugPuzzle.targetVols_def, pourStep_def, ThreeJugPuzzle.quad_b] <;> omega
  · by_cases hc0 : w.volC = 0
    · have hweq : w = P.targetVols := by
        apply JugVolumes.ext <;> simp only [ThreeJugPuzzle.targetVols_def] <;> omega
      rw [hweq]
    · refine .single ⟨hw_dist, .C, .A, by decide, ?_, ?_, ?_⟩
      · simp only [JugVolumes.vol_C]; omega
      · simp only [JugVolumes.vol_A, JugQuadruple.capacity_A, ThreeJugPuzzle.quad_a]; omega
      · apply JugVolumes.ext <;>
          simp only [ThreeJugPuzzle.targetVols_def, pourStep_def, ThreeJugPuzzle.quad_a] <;> omega
  · by_cases ha0 : w.volA = 0
    · refine .single ⟨hw_dist, .C, .A, by decide, ?_, ?_, ?_⟩
      · simp only [JugVolumes.vol_C]; rw [hc_half]; exact hadm.half_pos
      · simp only [JugVolumes.vol_A, JugQuadruple.capacity_A, ThreeJugPuzzle.quad_a]; omega
      · apply JugVolumes.ext <;>
          simp only [ThreeJugPuzzle.targetVols_def, pourStep_def, ThreeJugPuzzle.quad_a] <;> omega
    · let wmid : JugVolumes := ⟨0, P.d / 2, P.d / 2⟩
      have hp1 : IsMeasurablePour P.quad w wmid := by
        refine ⟨hw_dist, .A, .B, by decide, ?_, ?_, ?_⟩
        · simp only [JugVolumes.vol_A]; omega
        · simp only [JugVolumes.vol_B, JugQuadruple.capacity_B, ThreeJugPuzzle.quad_b]; omega
        · apply JugVolumes.ext <;>
            simp only [wmid, pourStep_def, ThreeJugPuzzle.quad_b] <;> omega
      have hp2 : IsMeasurablePour P.quad wmid P.targetVols := by
        refine ⟨hp1.isDistribution_right, .C, .A, by decide, ?_, ?_, ?_⟩
        · simp only [wmid, JugVolumes.vol_C]; exact hadm.half_pos
        · simp only [wmid, JugVolumes.vol_A, JugQuadruple.capacity_A, ThreeJugPuzzle.quad_a]; omega
        · apply JugVolumes.ext <;>
            simp only [wmid, ThreeJugPuzzle.targetVols_def, pourStep_def,
              ThreeJugPuzzle.quad_a] <;> omega
      exact (ReflTransGen.single hp1).tail hp2

/-- For any generic three-jug puzzle, reaching a distribution where one jug holds `d / 2` gallons
is equivalent to reaching `(d / 2, d / 2, 0)`. -/
theorem hasEqualHalvesSolution_iff_canReachTarget (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    P.HasEqualHalvesSolution ↔ P.CanReachTarget := by
  constructor
  · rintro ⟨w, hreach, hhalf⟩
    have hw : P.quad.IsDistribution w := isDistribution_of_reflTransGen hP.2 hreach
    exact hreach.trans (canReachTarget_of_half_vol hP hw hhalf)
  · intro hreach
    exact ⟨P.targetVols, hreach, .inr (.inl rfl)⟩

/-! ### 3. Corollary 2: Solvability via Directed Paths in `G_P` -/

/-- Reachability of `(d / 2, d / 2, 0)` is equivalent to reflexive-transitive reachability in `G_P`.
-/
theorem canReachTarget_iff_reflTransGen (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    P.CanReachTarget ↔
      ReflTransGen (jugGraph P.quad).Adj (P.initCoord hP) (P.targetCoord hP) := by
  have h := reflTransGen_pour_iff_jugGraph P.quad hP.2 (P.isDistribution_targetVols hP)
  rw [P.toGridVertex_targetVols hP] at h
  exact (ThreeJugPuzzle.canReachTarget_iff).trans h

/-- **Corollary 2, `CanReachTarget` form**: `P` reaches `(d / 2, 0)` by
measurable pours if and only if there exists a simple directed path from `(b', c')` to `(d / 2, 0)`
in `jugGraph P.quad`. -/
theorem canReachTarget_iff_exists_isPath (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    P.CanReachTarget ↔
      ∃ p : ArrowWalk (jugGraph P.quad).AdjHom (P.initCoord hP) (P.targetCoord hP), p.IsPath := by
  rw [canReachTarget_iff_reflTransGen P hP]
  constructor
  · intro hreach
    obtain ⟨p⟩ := (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := jugGraph P.quad)).mpr hreach
    obtain ⟨p', hp', _⟩ := ArrowWalk.exists_isPath_arrows_subset p
    exact ⟨p', hp'⟩
  · rintro ⟨p, _⟩
    exact (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := jugGraph P.quad)).mp ⟨p⟩

/-- **Corollary 2, `HasEqualHalvesSolution` form**: `P` has a solution if
and only if there exists a simple directed path from `(b', c')` to `(d / 2, 0)` in
`jugGraph P.quad`. -/
theorem hasEqualHalvesSolution_iff_exists_isPath (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    P.HasEqualHalvesSolution ↔
      ∃ p : ArrowWalk (jugGraph P.quad).AdjHom (P.initCoord hP) (P.targetCoord hP), p.IsPath :=
  (hasEqualHalvesSolution_iff_canReachTarget P hP).trans (canReachTarget_iff_exists_isPath P hP)

/-- **Corollary 2, vertex-list path form**: `P` has a solution if and
only if there is a `Digraph.IsDirectedPathFromTo` in `jugGraph P.quad` from `(b', c')` to
`(d / 2, 0)`. -/
theorem hasEqualHalvesSolution_iff_isDirectedPathFromTo (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    P.HasEqualHalvesSolution ↔
      ∃ L : List (GridVertex P.b P.c),
        (jugGraph P.quad).IsDirectedPathFromTo L (P.initCoord hP) (P.targetCoord hP) := by
  rw [hasEqualHalvesSolution_iff_exists_isPath P hP]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.vertices, isDirectedPathFromTo_iff_exists_arrowWalk.mpr ⟨p, hp, rfl⟩⟩
  · rintro ⟨L, hL⟩
    obtain ⟨p, hp, _⟩ := isDirectedPathFromTo_iff_exists_arrowWalk.mp hL
    exact ⟨p, hp⟩

/-! ### 4. Section 4: Optimal Solutions and Shortest Directed Paths -/

private lemma exists_lift_walk_of_eq {Q : JugQuadruple} {u v : GridVertex Q.b Q.c}
    {w₁ w₂ : JugVolumes} (hu : Q.IsFeasibleVertex u)
    (hw₁ : Q.toJugVolumes u = w₁) (hw₂ : Q.toJugVolumes v = w₂)
    {p : ArrowWalk (jugGraph Q).AdjHom u v} (hp : p.IsPath) :
    ∃ q : ArrowWalk (pourDigraph Q).AdjHom w₁ w₂, q.IsPath ∧ q.length = p.length := by
  subst hw₁ hw₂
  exact ⟨liftWalkFromGrid Q hu p, isPath_liftWalkFromGrid Q hu hp,
    length_liftWalkFromGrid Q hu p⟩

/-- **Section 4 Optimal Solution Theorem**: Whenever a generic three-jug puzzle `P` has a solution,
there exists a simple directed path `p` from `(b', c')` to `(d / 2, 0)` in `jugGraph P.quad` whose
lift `q` in `pourDigraph P.quad` achieves both the graph directed distance
`(jugGraph P.quad).edist (P.initCoord hP) (P.targetCoord hP)` and the minimum possible number of
measurable pours among all pour sequences solving `P`. -/
theorem exists_shortest_pour_walk (P : ThreeJugPuzzle) (hP : P.IsGeneric)
    (hsol : P.CanReachTarget) :
    ∃ (p : ArrowWalk (jugGraph P.quad).AdjHom (P.initCoord hP) (P.targetCoord hP))
      (q : ArrowWalk (pourDigraph P.quad).AdjHom P.initVols P.targetVols),
      p.IsPath ∧ q.IsPath ∧ q.length = p.length ∧
        (p.length : ℕ∞) = (jugGraph P.quad).edist (P.initCoord hP) (P.targetCoord hP) ∧
        ∀ q' : ArrowWalk (pourDigraph P.quad).AdjHom P.initVols P.targetVols,
          q.length ≤ q'.length := by
  have hreach : ReflTransGen (jugGraph P.quad).Adj (P.initCoord hP) (P.targetCoord hP) :=
    (canReachTarget_iff_reflTransGen P hP).mp hsol
  have hne_top : (jugGraph P.quad).edist (P.initCoord hP) (P.targetCoord hP) ≠ ⊤ :=
    Digraph.edist_ne_top_iff_reflTransGen.mpr hreach
  set n : ℕ := ((jugGraph P.quad).edist (P.initCoord hP) (P.targetCoord hP)).toNat
  have hn : (jugGraph P.quad).edist (P.initCoord hP) (P.targetCoord hP) = n :=
    (ENat.natCast_toNat hne_top).symm
  obtain ⟨p, hp_path, hp_len⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hn
  have hu_feas : P.quad.IsFeasibleVertex (P.initCoord hP) :=
    (P.quad.isDistribution_toJugVolumes_iff _).mp
      (by simpa [P.toJugVolumes_initCoord hP] using hP.2)
  obtain ⟨q, hq_path, hq_len⟩ :=
    exists_lift_walk_of_eq hu_feas (P.toJugVolumes_initCoord hP) (P.toJugVolumes_targetCoord hP)
      hp_path
  refine ⟨p, q, hp_path, hq_path, hq_len, by rw [hp_len, hn], fun q' ↦ ?_⟩
  let q'_grid := walkToGrid P.quad hP.2 (P.isDistribution_targetVols hP) q'
  have hq'_len : q'_grid.length = q'.length :=
    length_walkToGrid P.quad hP.2 (P.isDistribution_targetVols hP) q'
  have hle_edist : (jugGraph P.quad).edist (P.initCoord hP) (P.targetCoord hP) ≤ q'.length := by
    have hle := Digraph.edist_le_length q'_grid
    rw [hq'_len, P.toGridVertex_targetVols hP] at hle
    exact hle
  have hle_coe : ((q.length : ℕ) : ℕ∞) ≤ (q'.length : ℕ∞) := by
    rw [hq_len, hp_len, ← hn]
    exact hle_edist
  exact Nat.cast_le.mp hle_coe

end Papers.arxiv_2308_13868
