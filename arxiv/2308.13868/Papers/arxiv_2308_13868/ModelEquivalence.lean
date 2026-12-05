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

public import PaperLib.Combinatorics.Digraph.MetricGirth
public import Papers.arxiv_2308_13868.Defs

/-!
# Edge-Pour Equivalence and Walk Transport

This module proves Theorem 1 of Hegde and Kulamarva (`arXiv:2308.13868v1`,
Section 3) together with length-preserving walk and path transport between the measurable-pour
digraph `pourDigraph Q` and the model graph `jugGraph Q`:

1. **Forward direction (`isMeasurablePour_implies_jugGraph_adj`)**: every single measurable pour
   across the six ordered pairs `(A, B)`, `(B, A)`, `(A, C)`, `(C, A)`, `(B, C)`, `(C, B)` induces
   a directed edge in `jugGraph Q`.
2. **Converse direction (`jugGraph_adj_implies_isMeasurablePour`)**: every directed edge in
   `jugGraph Q` realizes a single measurable pour between the corresponding distributions, covering
   all twelve subcases of model conditions (1)--(3).
3. **Edge equivalence and walk transport**: `jugGraph_adj_iff_isMeasurablePour`,
   `jugGraph_adj_toGridVertex_iff`, length-preserving walk mappings `walkToGrid` /
   `liftWalkFromGrid`, path preservation `isPath_walkToGrid` / `isPath_liftWalkFromGrid`,
   reachability equivalence `reflTransGen_pour_iff_jugGraph`, and directed distance equality
   `edist_pourDigraph_eq_jugGraph`.

## Main declarations

- `Papers.arxiv_2308_13868.jugGraph_adj_iff_isMeasurablePour`
- `Papers.arxiv_2308_13868.jugGraph_adj_toGridVertex_iff`
- `Papers.arxiv_2308_13868.threeJugPuzzle_adj_iff`
- `Papers.arxiv_2308_13868.walkToGrid`, `Papers.arxiv_2308_13868.liftWalkFromGrid`
- `Papers.arxiv_2308_13868.reflTransGen_pour_iff_jugGraph`
- `Papers.arxiv_2308_13868.edist_pourDigraph_eq_jugGraph`

## Source correspondence

- `ThreeJug.tex` (`arXiv:2308.13868v1`):
  - Section 3, Theorem 1:
    `jugGraph_adj_iff_isMeasurablePour` and `threeJugPuzzle_adj_iff` (the equivalence holds for
    arbitrary `JugQuadruple`s without requiring `Q.IsAdmissible`, strictly generalizing the
    statement).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_13868

open Relation TauCeti

/-! ### 1. Forward Direction: Measurable Pour Implies Directed Edge -/

private lemma jugGraph_adj_of_distributions {Q : JugQuadruple} {w w' : JugVolumes}
    (hw : Q.IsDistribution w) (hw' : Q.IsDistribution w') (hne : w ≠ w')
    (hcond :
      (w'.volC = w.volC ∧
          ((w'.volB : ℤ) = 0 ∨ (w'.volB : ℤ) = Q.b ∨
            (w'.volB : ℤ) = (Q.d : ℤ) - w.volC ∨
            (w'.volB : ℤ) = (Q.d : ℤ) - Q.a - w.volC)) ∨
        (w'.volB = w.volB ∧
          ((w'.volC : ℤ) = 0 ∨ (w'.volC : ℤ) = Q.c ∨
            (w'.volC : ℤ) = (Q.d : ℤ) - w.volB ∨
            (w'.volC : ℤ) = (Q.d : ℤ) - Q.a - w.volB)) ∨
        (w.volB + w.volC = w'.volB + w'.volC ∧
          (w'.volB = 0 ∨ w'.volB = Q.b ∨ w'.volC = 0 ∨ w'.volC = Q.c))) :
    (jugGraph Q).Adj (Q.toGridVertex hw) (Q.toGridVertex hw') := by
  rw [jugGraph_adj, jugGraphAdj_def]
  refine ⟨fun h ↦ hne (Q.eq_of_toGridVertex_eq hw hw' h),
    (Q.isDistribution_toJugVolumes_iff _).mp (by simpa [Q.toJugVolumes_toGridVertex hw] using hw),
    (Q.isDistribution_toJugVolumes_iff _).mp (by simpa [Q.toJugVolumes_toGridVertex hw'] using hw'),
    ?_⟩
  simpa only [JugQuadruple.bVol_toGridVertex, JugQuadruple.cVol_toGridVertex] using hcond

private theorem isMeasurablePour_implies_jugGraph_adj {Q : JugQuadruple} {w w' : JugVolumes}
    (hw : Q.IsDistribution w) (hw' : Q.IsDistribution w') (hpour : IsMeasurablePour Q w w') :
    (jugGraph Q).Adj (Q.toGridVertex hw) (Q.toGridVertex hw') := by
  have hne := hpour.ne
  obtain ⟨_, X, Y, hXY, hpos, hlt, rfl⟩ := hpour
  rcases hw with ⟨ha, hb, hc, hsum⟩
  have hw0 : Q.IsDistribution w := ⟨ha, hb, hc, hsum⟩
  refine jugGraph_adj_of_distributions hw0 hw' hne ?_
  cases X <;> cases Y <;>
    simp only [JugVolumes.vol_A, JugVolumes.vol_B, JugVolumes.vol_C,
      JugQuadruple.capacity_A, JugQuadruple.capacity_B, JugQuadruple.capacity_C] at hpos hlt
  · exact (hXY rfl).elim
  · refine .inl ⟨rfl, ?_⟩
    simp only [pourStep_def]
    rcases le_or_gt w.volA (Q.b - w.volB) with _ | _ <;> omega
  · refine .inr (.inl ⟨rfl, ?_⟩)
    simp only [pourStep_def]
    rcases le_or_gt w.volA (Q.c - w.volC) with _ | _ <;> omega
  · refine .inl ⟨rfl, ?_⟩
    simp only [pourStep_def]
    rcases le_or_gt w.volB (Q.a - w.volA) with _ | _ <;> omega
  · exact (hXY rfl).elim
  · refine .inr (.inr ⟨?_, ?_⟩) <;> simp only [pourStep_def] <;> omega
  · refine .inr (.inl ⟨rfl, ?_⟩)
    simp only [pourStep_def]
    rcases le_or_gt w.volC (Q.a - w.volA) with _ | _ <;> omega
  · refine .inr (.inr ⟨?_, ?_⟩) <;> simp only [pourStep_def] <;> omega
  · exact (hXY rfl).elim

/-! ### 2. Converse Direction: Directed Edge Implies Measurable Pour -/

private lemma jugGraph_adj_cond1_pour {Q : JugQuadruple} {u v : GridVertex Q.b Q.c}
    (hne : u ≠ v) (hu : Q.IsDistribution (Q.toJugVolumes u))
    (hv : Q.IsDistribution (Q.toJugVolumes v)) (hjc : v.cVol = u.cVol)
    (hi : (v.bVol : ℤ) = 0 ∨ (v.bVol : ℤ) = Q.b ∨
      (v.bVol : ℤ) = (Q.d : ℤ) - u.cVol ∨
      (v.bVol : ℤ) = (Q.d : ℤ) - Q.a - u.cVol) :
    IsMeasurablePour Q (Q.toJugVolumes u) (Q.toJugVolumes v) := by
  have hib : u.bVol ≠ v.bVol := fun heq ↦ hne (GridVertex.ext_vols heq hjc.symm)
  rcases hu with ⟨hua, hub, _, husum⟩
  rcases hv with ⟨hva, hvb, _, hvsum⟩
  have hu_dist : Q.IsDistribution (Q.toJugVolumes u) := ⟨hua, hub, u.cVol_le, husum⟩
  simp only [JugQuadruple.toJugVolumes_volA, JugQuadruple.toJugVolumes_volB,
    JugQuadruple.toJugVolumes_volC] at hua hub husum hva hvb hvsum
  rcases hi with h0 | hb | hdj | hdaj
  · refine ⟨hu_dist, .B, .A, by decide, ?_, ?_, ?_⟩
    · simp only [JugVolumes.vol_B, JugQuadruple.toJugVolumes_volB]; omega
    · simp only [JugVolumes.vol_A, JugQuadruple.toJugVolumes_volA, JugQuadruple.capacity_A]; omega
    · apply JugVolumes.ext <;> simp only [JugQuadruple.toJugVolumes_def, pourStep_def] <;> omega
  · refine ⟨hu_dist, .A, .B, by decide, ?_, ?_, ?_⟩
    · simp only [JugVolumes.vol_A, JugQuadruple.toJugVolumes_volA]; omega
    · simp only [JugVolumes.vol_B, JugQuadruple.toJugVolumes_volB, JugQuadruple.capacity_B]; omega
    · apply JugVolumes.ext <;> simp only [JugQuadruple.toJugVolumes_def, pourStep_def] <;> omega
  · refine ⟨hu_dist, .A, .B, by decide, ?_, ?_, ?_⟩
    · simp only [JugVolumes.vol_A, JugQuadruple.toJugVolumes_volA]; omega
    · simp only [JugVolumes.vol_B, JugQuadruple.toJugVolumes_volB, JugQuadruple.capacity_B]; omega
    · apply JugVolumes.ext <;> simp only [JugQuadruple.toJugVolumes_def, pourStep_def] <;> omega
  · refine ⟨hu_dist, .B, .A, by decide, ?_, ?_, ?_⟩
    · simp only [JugVolumes.vol_B, JugQuadruple.toJugVolumes_volB]; omega
    · simp only [JugVolumes.vol_A, JugQuadruple.toJugVolumes_volA, JugQuadruple.capacity_A]; omega
    · apply JugVolumes.ext <;> simp only [JugQuadruple.toJugVolumes_def, pourStep_def] <;> omega

private lemma jugGraph_adj_cond2_pour {Q : JugQuadruple} {u v : GridVertex Q.b Q.c}
    (hne : u ≠ v) (hu : Q.IsDistribution (Q.toJugVolumes u))
    (hv : Q.IsDistribution (Q.toJugVolumes v)) (hib : v.bVol = u.bVol)
    (hj : (v.cVol : ℤ) = 0 ∨ (v.cVol : ℤ) = Q.c ∨
      (v.cVol : ℤ) = (Q.d : ℤ) - u.bVol ∨
      (v.cVol : ℤ) = (Q.d : ℤ) - Q.a - u.bVol) :
    IsMeasurablePour Q (Q.toJugVolumes u) (Q.toJugVolumes v) := by
  have hjc : u.cVol ≠ v.cVol := fun heq ↦ hne (GridVertex.ext_vols hib.symm heq)
  rcases hu with ⟨hua, _, huc, husum⟩
  rcases hv with ⟨hva, _, hvc, hvsum⟩
  have hu_dist : Q.IsDistribution (Q.toJugVolumes u) := ⟨hua, u.bVol_le, huc, husum⟩
  simp only [JugQuadruple.toJugVolumes_volA, JugQuadruple.toJugVolumes_volB,
    JugQuadruple.toJugVolumes_volC] at hua huc husum hva hvc hvsum
  rcases hj with h0 | hc | hdi | hdai
  · refine ⟨hu_dist, .C, .A, by decide, ?_, ?_, ?_⟩
    · simp only [JugVolumes.vol_C, JugQuadruple.toJugVolumes_volC]; omega
    · simp only [JugVolumes.vol_A, JugQuadruple.toJugVolumes_volA, JugQuadruple.capacity_A]; omega
    · apply JugVolumes.ext <;> simp only [JugQuadruple.toJugVolumes_def, pourStep_def] <;> omega
  · refine ⟨hu_dist, .A, .C, by decide, ?_, ?_, ?_⟩
    · simp only [JugVolumes.vol_A, JugQuadruple.toJugVolumes_volA]; omega
    · simp only [JugVolumes.vol_C, JugQuadruple.toJugVolumes_volC, JugQuadruple.capacity_C]; omega
    · apply JugVolumes.ext <;> simp only [JugQuadruple.toJugVolumes_def, pourStep_def] <;> omega
  · refine ⟨hu_dist, .A, .C, by decide, ?_, ?_, ?_⟩
    · simp only [JugVolumes.vol_A, JugQuadruple.toJugVolumes_volA]; omega
    · simp only [JugVolumes.vol_C, JugQuadruple.toJugVolumes_volC, JugQuadruple.capacity_C]; omega
    · apply JugVolumes.ext <;> simp only [JugQuadruple.toJugVolumes_def, pourStep_def] <;> omega
  · refine ⟨hu_dist, .C, .A, by decide, ?_, ?_, ?_⟩
    · simp only [JugVolumes.vol_C, JugQuadruple.toJugVolumes_volC]; omega
    · simp only [JugVolumes.vol_A, JugQuadruple.toJugVolumes_volA, JugQuadruple.capacity_A]; omega
    · apply JugVolumes.ext <;> simp only [JugQuadruple.toJugVolumes_def, pourStep_def] <;> omega

private lemma jugGraph_adj_cond3_pour {Q : JugQuadruple} {u v : GridVertex Q.b Q.c}
    (hne : u ≠ v) (hu : Q.IsDistribution (Q.toJugVolumes u))
    (hv : Q.IsDistribution (Q.toJugVolumes v)) (hsum : u.bVol + u.cVol = v.bVol + v.cVol)
    (hbnd : v.bVol = 0 ∨ v.bVol = Q.b ∨ v.cVol = 0 ∨ v.cVol = Q.c) :
    IsMeasurablePour Q (Q.toJugVolumes u) (Q.toJugVolumes v) := by
  have hne_coords : u.bVol ≠ v.bVol ∧ u.cVol ≠ v.cVol := by
    constructor
    · intro heq; apply hne; exact GridVertex.ext_vols heq (by omega)
    · intro heq; apply hne; exact GridVertex.ext_vols (by omega) heq
  rcases hu with ⟨hua, hub, huc, husum⟩
  rcases hv with ⟨hva, hvb, hvc, hvsum⟩
  have hu_dist : Q.IsDistribution (Q.toJugVolumes u) := ⟨hua, hub, huc, husum⟩
  simp only [JugQuadruple.toJugVolumes_volA, JugQuadruple.toJugVolumes_volB,
    JugQuadruple.toJugVolumes_volC] at hua hub huc husum hva hvb hvc hvsum
  rcases hbnd with hi0 | hib | hj0 | hjc
  · refine ⟨hu_dist, .B, .C, by decide, ?_, ?_, ?_⟩
    · simp only [JugVolumes.vol_B, JugQuadruple.toJugVolumes_volB]; omega
    · simp only [JugVolumes.vol_C, JugQuadruple.toJugVolumes_volC, JugQuadruple.capacity_C]; omega
    · apply JugVolumes.ext <;> simp only [JugQuadruple.toJugVolumes_def, pourStep_def] <;> omega
  · refine ⟨hu_dist, .C, .B, by decide, ?_, ?_, ?_⟩
    · simp only [JugVolumes.vol_C, JugQuadruple.toJugVolumes_volC]; omega
    · simp only [JugVolumes.vol_B, JugQuadruple.toJugVolumes_volB, JugQuadruple.capacity_B]; omega
    · apply JugVolumes.ext <;> simp only [JugQuadruple.toJugVolumes_def, pourStep_def] <;> omega
  · refine ⟨hu_dist, .C, .B, by decide, ?_, ?_, ?_⟩
    · simp only [JugVolumes.vol_C, JugQuadruple.toJugVolumes_volC]; omega
    · simp only [JugVolumes.vol_B, JugQuadruple.toJugVolumes_volB, JugQuadruple.capacity_B]; omega
    · apply JugVolumes.ext <;> simp only [JugQuadruple.toJugVolumes_def, pourStep_def] <;> omega
  · refine ⟨hu_dist, .B, .C, by decide, ?_, ?_, ?_⟩
    · simp only [JugVolumes.vol_B, JugQuadruple.toJugVolumes_volB]; omega
    · simp only [JugVolumes.vol_C, JugQuadruple.toJugVolumes_volC, JugQuadruple.capacity_C]; omega
    · apply JugVolumes.ext <;> simp only [JugQuadruple.toJugVolumes_def, pourStep_def] <;> omega

private theorem jugGraph_adj_implies_isMeasurablePour {Q : JugQuadruple}
    {u v : GridVertex Q.b Q.c} (hadj : (jugGraph Q).Adj u v) :
    IsMeasurablePour Q (Q.toJugVolumes u) (Q.toJugVolumes v) := by
  rw [jugGraph_adj, jugGraphAdj_def] at hadj
  rcases hadj with ⟨hne, hfu, hfv, hcond⟩
  have hu : Q.IsDistribution (Q.toJugVolumes u) :=
    (Q.isDistribution_toJugVolumes_iff u).mpr hfu
  have hv : Q.IsDistribution (Q.toJugVolumes v) :=
    (Q.isDistribution_toJugVolumes_iff v).mpr hfv
  rcases hcond with ⟨hjc, hi⟩ | ⟨hib, hj⟩ | ⟨hsum, hbnd⟩
  · exact jugGraph_adj_cond1_pour hne hu hv hjc hi
  · exact jugGraph_adj_cond2_pour hne hu hv hib hj
  · exact jugGraph_adj_cond3_pour hne hu hv hsum hbnd

/-! ### 3. Main Edge Equivalence Theorem (Theorem 1) -/

/-- **Theorem 1**: A directed edge from `(i, j)` to `(i', j')` exists in
`jugGraph Q` if and only if the distribution `(d - i' - j', i', j')` can be obtained from
`(d - i - j, i, j)` by a single measurable pour. -/
theorem jugGraph_adj_iff_isMeasurablePour (Q : JugQuadruple) (u v : GridVertex Q.b Q.c) :
    (jugGraph Q).Adj u v ↔
      IsMeasurablePour Q (Q.toJugVolumes u) (Q.toJugVolumes v) := by
  constructor
  · exact jugGraph_adj_implies_isMeasurablePour
  · intro hpour
    have hu := hpour.isDistribution_left
    have hv := hpour.isDistribution_right
    have hadj := isMeasurablePour_implies_jugGraph_adj hu hv hpour
    rwa [Q.toGridVertex_toJugVolumes hu, Q.toGridVertex_toJugVolumes hv] at hadj

/-- Edge equivalence formulated directly on valid `JugVolumes` distributions via `toGridVertex`.
-/
theorem jugGraph_adj_toGridVertex_iff (Q : JugQuadruple) {w w' : JugVolumes}
    (hw : Q.IsDistribution w) (hw' : Q.IsDistribution w') :
    (jugGraph Q).Adj (Q.toGridVertex hw) (Q.toGridVertex hw') ↔ IsMeasurablePour Q w w' := by
  rw [jugGraph_adj_iff_isMeasurablePour, Q.toJugVolumes_toGridVertex hw,
    Q.toJugVolumes_toGridVertex hw']

/-- **Theorem 1 on `ThreeJugPuzzle`**: directed edges in `G_P`
(`jugGraph P.quad`) coincide with single measurable pours between the corresponding distributions.
-/
theorem threeJugPuzzle_adj_iff (P : ThreeJugPuzzle) (u v : GridVertex P.b P.c) :
    (jugGraph P.quad).Adj u v ↔
      IsMeasurablePour P.quad (P.quad.toJugVolumes u) (P.quad.toJugVolumes v) :=
  jugGraph_adj_iff_isMeasurablePour P.quad u v

/-! ### 4. Length-Preserving Walk and Path Transport -/

/-- Map a sequence of measurable pours (a walk in `pourDigraph Q`) to a directed walk of the same
length in `jugGraph Q`. -/
def walkToGrid (Q : JugQuadruple) {w : JugVolumes} (hw : Q.IsDistribution w) :
    ∀ {w' : JugVolumes} (hw' : Q.IsDistribution w'),
      ArrowWalk (pourDigraph Q).AdjHom w w' →
        ArrowWalk (jugGraph Q).AdjHom (Q.toGridVertex hw) (Q.toGridVertex hw')
  | _, hw', .nil _ => ArrowWalk.nil (Q.toGridVertex hw')
  | _, hw', .cons p e =>
    have hy : Q.IsDistribution _ := e.down.isDistribution_left
    have hadj : (jugGraph Q).Adj (Q.toGridVertex hy) (Q.toGridVertex hw') :=
      (jugGraph_adj_toGridVertex_iff Q hy hw').mpr e.down
    (walkToGrid Q hw hy p).cons ⟨hadj⟩

/-- `walkToGrid` preserves walk length. -/
@[simp] theorem length_walkToGrid (Q : JugQuadruple) {w : JugVolumes} (hw : Q.IsDistribution w) :
    ∀ {w' : JugVolumes} (hw' : Q.IsDistribution w')
      (p : ArrowWalk (pourDigraph Q).AdjHom w w'),
      (walkToGrid Q hw hw' p).length = p.length
  | _, _, .nil _ => rfl
  | _, hw', .cons p e => by
    have hy : Q.IsDistribution _ := e.down.isDistribution_left
    change (walkToGrid Q hw hy p).length + 1 = p.length + 1
    rw [length_walkToGrid Q hw hy p]

private lemma vertices_walkToGrid (Q : JugQuadruple) {w : JugVolumes} (hw : Q.IsDistribution w) :
    ∀ {w' : JugVolumes} (hw' : Q.IsDistribution w')
      (p : ArrowWalk (pourDigraph Q).AdjHom w w'),
      (walkToGrid Q hw hw' p).vertices.map Q.toJugVolumes = p.vertices
  | _, hw', .nil _ => by
    simp [walkToGrid, Q.toJugVolumes_toGridVertex hw']
  | _, hw', .cons p e => by
    have hy : Q.IsDistribution _ := e.down.isDistribution_left
    have ih := vertices_walkToGrid Q hw hy p
    rw [walkToGrid, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
      List.concat_eq_append, List.map_append, ih, List.map_singleton,
      Q.toJugVolumes_toGridVertex hw']

/-- `walkToGrid` preserves simple directed paths (`ArrowWalk.IsPath`). -/
theorem isPath_walkToGrid (Q : JugQuadruple) {w w' : JugVolumes}
    (hw : Q.IsDistribution w) (hw' : Q.IsDistribution w')
    {p : ArrowWalk (pourDigraph Q).AdjHom w w'} (hp : p.IsPath) :
    (walkToGrid Q hw hw' p).IsPath := by
  rw [ArrowWalk.isPath_def] at hp ⊢
  rw [← vertices_walkToGrid Q hw hw' p] at hp
  exact List.Nodup.of_map Q.toJugVolumes hp

/-- Every vertex reached from a valid distribution along a walk in `jugGraph Q` is feasible. -/
theorem isFeasibleVertex_of_arrowWalk {Q : JugQuadruple} {u v : GridVertex Q.b Q.c}
    (hu : Q.IsFeasibleVertex u) (p : ArrowWalk (jugGraph Q).AdjHom u v) :
    Q.IsFeasibleVertex v := by
  cases p with
  | nil => exact hu
  | cons _ e =>
    have hadj := e.down
    rw [jugGraph_adj, jugGraphAdj_def] at hadj
    exact hadj.2.2.1

/-- Lift a directed walk in `jugGraph Q` starting from a feasible vertex to a measurable-pour walk
of the same length in `pourDigraph Q`. -/
def liftWalkFromGrid (Q : JugQuadruple) {u : GridVertex Q.b Q.c} (hu : Q.IsFeasibleVertex u) :
    ∀ {v : GridVertex Q.b Q.c}, ArrowWalk (jugGraph Q).AdjHom u v →
      ArrowWalk (pourDigraph Q).AdjHom (Q.toJugVolumes u) (Q.toJugVolumes v)
  | _, .nil _ => ArrowWalk.nil _
  | _, .cons p e =>
    have hpour : IsMeasurablePour Q (Q.toJugVolumes _) (Q.toJugVolumes _) :=
      (jugGraph_adj_iff_isMeasurablePour Q _ _).mp e.down
    (liftWalkFromGrid Q hu p).cons ⟨hpour⟩

/-- `liftWalkFromGrid` preserves walk length. -/
@[simp] theorem length_liftWalkFromGrid (Q : JugQuadruple) {u : GridVertex Q.b Q.c}
    (hu : Q.IsFeasibleVertex u) :
    ∀ {v : GridVertex Q.b Q.c} (p : ArrowWalk (jugGraph Q).AdjHom u v),
      (liftWalkFromGrid Q hu p).length = p.length
  | _, .nil _ => rfl
  | _, .cons p _ => by
    change (liftWalkFromGrid Q hu p).length + 1 = p.length + 1
    rw [length_liftWalkFromGrid Q hu p]

private lemma vertices_liftWalkFromGrid (Q : JugQuadruple) {u : GridVertex Q.b Q.c}
    (hu : Q.IsFeasibleVertex u) :
    ∀ {v : GridVertex Q.b Q.c} (p : ArrowWalk (jugGraph Q).AdjHom u v),
      (liftWalkFromGrid Q hu p).vertices = p.vertices.map Q.toJugVolumes
  | _, .nil _ => rfl
  | _, .cons p _ => by
    rw [liftWalkFromGrid, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
      List.concat_eq_append, List.concat_eq_append, List.map_append,
      vertices_liftWalkFromGrid Q hu p]
    rfl

/-- `liftWalkFromGrid` preserves simple directed paths (`ArrowWalk.IsPath`). -/
theorem isPath_liftWalkFromGrid (Q : JugQuadruple) {u v : GridVertex Q.b Q.c}
    (hu : Q.IsFeasibleVertex u) {p : ArrowWalk (jugGraph Q).AdjHom u v} (hp : p.IsPath) :
    (liftWalkFromGrid Q hu p).IsPath := by
  rw [ArrowWalk.isPath_def] at hp ⊢
  rw [vertices_liftWalkFromGrid Q hu p]
  refine List.Nodup.map ?_ hp
  intro x y hxy
  apply GridVertex.ext_vols
  · exact congrArg JugVolumes.volB hxy
  · exact congrArg JugVolumes.volC hxy

/-- Reachability by measurable pours is equivalent to reachability in `jugGraph Q`. -/
theorem reflTransGen_pour_iff_jugGraph (Q : JugQuadruple) {w w' : JugVolumes}
    (hw : Q.IsDistribution w) (hw' : Q.IsDistribution w') :
    ReflTransGen (IsMeasurablePour Q) w w' ↔
      ReflTransGen (jugGraph Q).Adj (Q.toGridVertex hw) (Q.toGridVertex hw') := by
  change ReflTransGen (pourDigraph Q).Adj w w' ↔ _
  rw [← Digraph.nonempty_arrowWalk_iff_reflTransGen (D := pourDigraph Q),
    ← Digraph.nonempty_arrowWalk_iff_reflTransGen (D := jugGraph Q)]
  constructor
  · rintro ⟨p⟩
    exact ⟨walkToGrid Q hw hw' p⟩
  · rintro ⟨p⟩
    have hu : Q.IsFeasibleVertex (Q.toGridVertex hw) :=
      (Q.isDistribution_toJugVolumes_iff _).mp (by simpa [Q.toJugVolumes_toGridVertex hw] using hw)
    have hlift := liftWalkFromGrid Q hu p
    rw [Q.toJugVolumes_toGridVertex hw, Q.toJugVolumes_toGridVertex hw'] at hlift
    exact ⟨hlift⟩

/-- Extended directed distance in `pourDigraph Q` agrees with extended directed distance in
`jugGraph Q`. -/
theorem edist_pourDigraph_eq_jugGraph (Q : JugQuadruple) {w w' : JugVolumes}
    (hw : Q.IsDistribution w) (hw' : Q.IsDistribution w') :
    (pourDigraph Q).edist w w' = (jugGraph Q).edist (Q.toGridVertex hw) (Q.toGridVertex hw') := by
  apply le_antisymm
  · rw [Digraph.edist_def]
    refine le_iInf fun p ↦ ?_
    rw [← Digraph.edist_def]
    have hu : Q.IsFeasibleVertex (Q.toGridVertex hw) :=
      (Q.isDistribution_toJugVolumes_iff _).mp (by simpa [Q.toJugVolumes_toGridVertex hw] using hw)
    have hlen : (liftWalkFromGrid Q hu p).length = p.length := length_liftWalkFromGrid Q hu p
    have hle := Digraph.edist_le_length (liftWalkFromGrid Q hu p)
    rw [hlen, Q.toJugVolumes_toGridVertex hw, Q.toJugVolumes_toGridVertex hw'] at hle
    exact hle
  · rw [Digraph.edist_def]
    refine le_iInf fun p ↦ ?_
    rw [← Digraph.edist_def]
    simpa [length_walkToGrid Q hw hw' p] using Digraph.edist_le_length (walkToGrid Q hw hw' p)

end Papers.arxiv_2308_13868
