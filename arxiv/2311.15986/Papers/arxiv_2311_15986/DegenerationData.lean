module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Xie, "On rank two theories with eight
   supercharges part II: Lefschetz pencils", arXiv:2311.15986 (v1),
   https://arxiv.org/abs/2311.15986. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LowDimTopology.Plumbing.HirzebruchJung
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Genus-Two Degeneration Data, Hirzebruch–Jung Chains, and Rational-Surface Constraints

Formalization under standard Lean axioms of the Matsumoto–Montesinos combinatorial classification
of genus-two Riemann surface degenerations and rational-surface Lefschetz fibration invariants:

* Admissible cut systems, the Deligne–Mumford condition `χ(Σ_{g,n}) = 2 - 2g - n < 0`, the pants
  bounds `V ≤ 2g - 2` and `C ≤ 3g - 3`, verification of all seven genus-two cut-system strata,
  and an exhaustive classification theorem for connected admissible genus-two cut systems.
* Periodic map valency data, Riemann–Hurwitz and Nielsen–Hurwitz integrality (and its divisibility
  equivalence), verification of all genus-one, genus-two, and bounded/cut-surface periodic maps.
* Hirzebruch–Jung dual-graph multiplicity chains `valencyChain` bridged directly to
  `TauCeti.hjExpand`, `TauCeti.minusContinuant`, `TauCeti.hjFraction`, and
  `TauCeti.linearPlumbing` (negative-definiteness and determinant `λ`), modular inverses
  `valencyDelta`, non-amphidrome (`K ≥ -1`) and amphidrome (`K ≥ 0`, `D`-type) tail gluings, and
  dual-graph chains for SCFT, non-abelian IR-free, and abelian degenerations.
* The rational-surface constraint `∑ d_x = 20` on `(I₁, Ĩ₁)` counts `(n, m)` (`n + 2m = 20`),
  characterizing all eleven admissible pairs.

## Source correspondence

Sections 2.1, 2.2, and 3.1 (Tables `rank1` and `periodicboun`, Figures `weightedgenustwo`,
`scft1`, `IRfree`, `abelian`, and `iib`) of Dan Xie, *On rank two theories with eight supercharges
part II: Lefschetz pencils*, `arXiv:2311.15986v1` (`lefchetz.tex`,
lines 246, 397–2276).

## Formalization Notes

* `printed_euler_ineq_counterexample`: `2 - 2g + n ≥ 0` fails on `(2, 0)` and admits `(0, 0)`.
* `table_rank1_n5_printed_not_nielsen`, `table_rank1_n5_repaired_valid`: the printed second
  `n = 5` pair `(1/5 + 1/5 + 2/5, 4/5 + 4/5 + 3/5)` violates Nielsen integrality; the repaired
  pair `(1/5 + 2/5 + 2/5, 4/5 + 3/5 + 3/5)` satisfies both Hurwitz and Nielsen integrality.
* `hyperelliptic_four_halves_fails_hurwitz`: four `1/2` terms describe genus one rather than
  genus two (which requires six `1/2` terms).
* `printed_delta_bound_counterexample`: `δ < λ - 1` admits no modular inverse at `σ = λ - 1`
  (e.g. `(2, 1)` or `(3, 2)`); the sharp bound is `0 ≤ δ < λ`.
* `printed_rational_surface_sum_counterexample`: `∑ d_x = 2` is a typo for `∑ d_x = 20`.
-/

public section

namespace Papers.arxiv_2311_15986

/-! ### Section 1: Admissible cut systems, Euler characteristic, and genus-two strata -/

/-- Euler characteristic `χ(Σ_{g,n}) = 2 - 2g - n` of a compact orientable surface of genus `g`
with `n` boundary components or punctures. -/
def surfaceEulerChar (g n : ℕ) : ℤ := 2 - 2 * (g : ℤ) - (n : ℤ)

/-- Unapplied definitional unfolding of `surfaceEulerChar`. -/
theorem surfaceEulerChar_def :
    surfaceEulerChar = fun g n : ℕ ↦ 2 - 2 * (g : ℤ) - (n : ℤ) := by rfl

/-- Evaluation of `surfaceEulerChar`. -/
@[simp]
theorem surfaceEulerChar_apply (g n : ℕ) :
    surfaceEulerChar g n = 2 - 2 * (g : ℤ) - (n : ℤ) := by rfl

/-- Deligne–Mumford / Matsumoto–Montesinos admissibility condition: a cut-surface component of
genus `g` with `n` boundary curves is admissible iff its Euler characteristic is negative. -/
def IsAdmissibleComponent (g n : ℕ) : Prop := surfaceEulerChar g n < 0

/-- Unapplied definitional unfolding of `IsAdmissibleComponent`. -/
theorem isAdmissibleComponent_def :
    IsAdmissibleComponent = fun g n : ℕ ↦ surfaceEulerChar g n < 0 := by rfl

/-- Admissibility is equivalent to the hyperbolic stability inequality `2 < 2g + n`. -/
@[simp]
theorem isAdmissibleComponent_iff (g n : ℕ) :
    IsAdmissibleComponent g n ↔ 2 < 2 * g + n := by
  rw [isAdmissibleComponent_def]; simp only [surfaceEulerChar_apply]; omega

/-- Counterexample showing that the sign-flipped inequality `2 - 2g + n ≥ 0` fails on a smooth
genus-two surface `(2, 0)` while admitting the unstable surfaces `(0, 0)`, `(0, 1)`, `(0, 2)`,
and `(1, 0)`. -/
theorem printed_euler_ineq_counterexample :
    (¬ (2 - 2 * (2 : ℤ) + (0 : ℤ) ≥ 0) ∧ IsAdmissibleComponent 2 0) ∧
    ((2 - 2 * (0 : ℤ) + (0 : ℤ) ≥ 0) ∧ ¬ IsAdmissibleComponent 0 0) ∧
    ((2 - 2 * (0 : ℤ) + (1 : ℤ) ≥ 0) ∧ ¬ IsAdmissibleComponent 0 1) ∧
    ((2 - 2 * (0 : ℤ) + (2 : ℤ) ≥ 0) ∧ ¬ IsAdmissibleComponent 0 2) ∧
    ((2 - 2 * (1 : ℤ) + (0 : ℤ) ≥ 0) ∧ ¬ IsAdmissibleComponent 1 0) := by
  simp

/-- The five irreducible component types arising in genus-two cut systems are admissible, whereas
the four unstable types `(0, 0)`, `(0, 1)`, `(0, 2)`, and `(1, 0)` are excluded. -/
theorem isAdmissibleComponent_genus_two_pieces :
    (IsAdmissibleComponent 2 0 ∧ IsAdmissibleComponent 1 1 ∧ IsAdmissibleComponent 1 2 ∧
      IsAdmissibleComponent 0 3 ∧ IsAdmissibleComponent 0 4) ∧
    (¬ IsAdmissibleComponent 0 0 ∧ ¬ IsAdmissibleComponent 0 1 ∧
      ¬ IsAdmissibleComponent 0 2 ∧ ¬ IsAdmissibleComponent 1 0) := by
  simp

/-- Vertex label of a topological cut-system graph: `cutGenus` is the component genus after
cutting internal curves, and `internalCuts` is the number of internal non-separating cuts. -/
structure CutVertex where
  /-- Genus of the cut component after opening all internal non-separating cuts. -/
  cutGenus : ℕ
  /-- Number of internal non-separating cut curves on this component. -/
  internalCuts : ℕ
  deriving DecidableEq, Repr

/-- Topological cut-system multigraph on `n` irreducible components with inter-component edges
`edges`. -/
structure CutSystem (n : ℕ) where
  /-- Genus and internal-cut counts for each irreducible component. -/
  vertex : Fin n → CutVertex
  /-- List of inter-component cut curves joining pairs of components. -/
  edges : List (Fin n × Fin n)

/-- External degree of vertex `v` in `G` (number of inter-component edge incidences at `v`). -/
def CutSystem.extDeg {n : ℕ} (G : CutSystem n) (v : Fin n) : ℕ :=
  G.edges.countP (fun e ↦ e.1 == v) + G.edges.countP (fun e ↦ e.2 == v)

/-- Evaluation of `CutSystem.extDeg`. -/
@[simp]
theorem CutSystem.extDeg_apply {n : ℕ} (G : CutSystem n) (v : Fin n) :
    G.extDeg v = G.edges.countP (fun e ↦ e.1 == v) + G.edges.countP (fun e ↦ e.2 == v) := by rfl

/-- Handshaking identity: the sum of external degrees equals twice the number of inter-component
edges. -/
theorem CutSystem.sum_extDeg {n : ℕ} (G : CutSystem n) :
    ∑ v : Fin n, G.extDeg v = 2 * G.edges.length := by
  rcases G with ⟨verts, es⟩
  simp only [CutSystem.extDeg_apply]
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.countP_cons, List.length_cons]
    have hsum : ∀ x : Fin n, (∑ v : Fin n, if (x == v) = true then 1 else 0) = 1 := fun x ↦ by
      simp only [beq_iff_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hsplit :
        (∑ v : Fin n,
          ((List.countP (fun e ↦ e.1 == v) es + if (e.1 == v) = true then 1 else 0) +
           (List.countP (fun e ↦ e.2 == v) es + if (e.2 == v) = true then 1 else 0))) =
        (∑ v : Fin n,
          (List.countP (fun e ↦ e.1 == v) es + List.countP (fun e ↦ e.2 == v) es)) +
        (∑ v : Fin n, if (e.1 == v) = true then 1 else 0) +
        (∑ v : Fin n, if (e.2 == v) = true then 1 else 0) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by omega
    rw [hsplit, ih, hsum e.1, hsum e.2]; omega

/-- Total number of boundary components of vertex `v` after cutting along all inter-component and
internal cut curves: `extDeg v + 2 * internalCuts v`. -/
def CutSystem.boundaryCount {n : ℕ} (G : CutSystem n) (v : Fin n) : ℕ :=
  G.extDeg v + 2 * (G.vertex v).internalCuts

/-- Evaluation of `CutSystem.boundaryCount`. -/
@[simp]
theorem CutSystem.boundaryCount_apply {n : ℕ} (G : CutSystem n) (v : Fin n) :
    G.boundaryCount v = G.extDeg v + 2 * (G.vertex v).internalCuts := by rfl

/-- Underlying simple graph of inter-component incidences in a cut system. -/
def CutSystem.toSimpleGraph {n : ℕ} (G : CutSystem n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ G.edges ∨ (v, u) ∈ G.edges)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency predicate of `CutSystem.toSimpleGraph`. -/
@[simp]
theorem CutSystem.toSimpleGraph_adj {n : ℕ} (G : CutSystem n) (u v : Fin n) :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ G.edges ∨ (v, u) ∈ G.edges) := by rfl

/-- Inter-component edges join distinct vertices (internal non-separating cuts are tracked
separately in `internalCuts`). -/
def CutSystem.NoSelfLoops {n : ℕ} (G : CutSystem n) : Prop :=
  ∀ e ∈ G.edges, e.1 ≠ e.2

/-- Characterization of `CutSystem.NoSelfLoops`. -/
@[simp]
theorem CutSystem.noSelfLoops_iff {n : ℕ} (G : CutSystem n) :
    G.NoSelfLoops ↔ ∀ e ∈ G.edges, e.1 ≠ e.2 := by rfl

/-- A cut system is admissible if its inter-component graph is connected, its inter-component
edges have distinct endpoints, and every component has negative Euler characteristic. -/
def CutSystem.IsAdmissible {n : ℕ} (G : CutSystem n) : Prop :=
  G.toSimpleGraph.Connected ∧ G.NoSelfLoops ∧
    ∀ v : Fin n, IsAdmissibleComponent (G.vertex v).cutGenus (G.boundaryCount v)

/-- Arithmetic total genus `(∑ g_v) + (∑ r_v) + (e_sep + 1 - v)` of a connected cut system. -/
def CutSystem.totalGenus {n : ℕ} (G : CutSystem n) : ℤ :=
  (∑ v : Fin n, ((G.vertex v).cutGenus : ℤ)) +
    (∑ v : Fin n, ((G.vertex v).internalCuts : ℤ)) +
    ((G.edges.length : ℤ) + 1 - (n : ℤ))

/-- Evaluation of `CutSystem.totalGenus`. -/
@[simp]
theorem CutSystem.totalGenus_apply {n : ℕ} (G : CutSystem n) :
    G.totalGenus =
      (∑ v : Fin n, ((G.vertex v).cutGenus : ℤ)) +
        (∑ v : Fin n, ((G.vertex v).internalCuts : ℤ)) +
        ((G.edges.length : ℤ) + 1 - (n : ℤ)) := by rfl

/-- Total number of cut curves `e_sep + ∑ r_v` in a cut system. -/
def CutSystem.totalCutCurves {n : ℕ} (G : CutSystem n) : ℕ :=
  G.edges.length + ∑ v : Fin n, (G.vertex v).internalCuts

/-- Evaluation of `CutSystem.totalCutCurves`. -/
@[simp]
theorem CutSystem.totalCutCurves_apply {n : ℕ} (G : CutSystem n) :
    G.totalCutCurves = G.edges.length + ∑ v : Fin n, (G.vertex v).internalCuts := by rfl

/-- Any connected cut system on `n` vertices has at least `n - 1` inter-component edges. -/
theorem CutSystem.card_le_edges_add_one {n : ℕ} (G : CutSystem n)
    (hconn : G.toSimpleGraph.Connected) : n ≤ G.edges.length + 1 := by
  classical
  obtain ⟨T, hTle, hT⟩ := hconn.exists_isTree_le
  have htree : T.edgeFinset.card + 1 = n := by
    simpa [Fintype.card_fin] using hT.card_edgeFinset
  have hsub : T.edgeFinset ⊆ (G.edges.map fun e ↦ s(e.1, e.2)).toFinset := by
    intro e he
    rcases e with ⟨u, v⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hGe : G.toSimpleGraph.Adj u v := hTle he
    rw [CutSystem.toSimpleGraph_adj] at hGe
    rw [List.mem_toFinset, List.mem_map]
    rcases hGe.2 with huv | hvu
    · exact ⟨(u, v), huv, rfl⟩
    · exact ⟨(v, u), hvu, Sym2.eq_swap⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 : (G.edges.map fun e ↦ s(e.1, e.2)).toFinset.card ≤ G.edges.length :=
    (List.toFinset_card_le _).trans (by simp)
  omega

/-- Deligne–Mumford Euler-characteristic additivity: the negated Euler characteristics of the
irreducible components sum to `2g - 2`. -/
theorem CutSystem.sum_neg_eulerChar {n : ℕ} (G : CutSystem n) :
    ∑ v : Fin n, (-surfaceEulerChar (G.vertex v).cutGenus (G.boundaryCount v)) =
      2 * G.totalGenus - 2 := by
  have hhand : (∑ v : Fin n, (G.extDeg v : ℤ)) = 2 * (G.edges.length : ℤ) := by
    exact_mod_cast G.sum_extDeg
  have h2n : (∑ _v : Fin n, (2 : ℤ)) = 2 * (n : ℤ) := by simp [Finset.sum_const, mul_comm]
  simp only [surfaceEulerChar_apply, CutSystem.boundaryCount_apply, CutSystem.totalGenus_apply,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  calc
    (∑ v : Fin n, -(2 - 2 * ((G.vertex v).cutGenus : ℤ) -
        ((G.extDeg v : ℤ) + 2 * ((G.vertex v).internalCuts : ℤ))))
        = ∑ v : Fin n, (2 * ((G.vertex v).cutGenus : ℤ) + (G.extDeg v : ℤ) +
            2 * ((G.vertex v).internalCuts : ℤ) - 2) :=
          Finset.sum_congr rfl fun v _ ↦ by ring
    _ = 2 * (∑ v : Fin n, ((G.vertex v).cutGenus : ℤ)) + (∑ v : Fin n, (G.extDeg v : ℤ)) +
          2 * (∑ v : Fin n, ((G.vertex v).internalCuts : ℤ)) - 2 * (n : ℤ) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h2n]
    _ = _ := by rw [hhand]; ring

/-- Deligne–Mumford component bound: an admissible cut system of genus `g` has at most `2g - 2`
irreducible components (and at least `1`). -/
theorem CutSystem.components_le_two_mul_genus_sub_two {n : ℕ} (G : CutSystem n) {g : ℕ}
    (hadm : G.IsAdmissible) (hg : G.totalGenus = (g : ℤ)) :
    1 ≤ n ∧ (n : ℤ) ≤ 2 * (g : ℤ) - 2 := by
  have hpos : 1 ≤ n := by
    have h := Fintype.card_pos_iff.mpr hadm.1.nonempty
    simp only [Fintype.card_fin] at h; omega
  have hle : (n : ℤ) ≤
      ∑ v : Fin n, (-surfaceEulerChar (G.vertex v).cutGenus (G.boundaryCount v)) := by
    rw [show (n : ℤ) = ∑ _v : Fin n, (1 : ℤ) by simp]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hv := hadm.2.2 v
    rw [isAdmissibleComponent_def] at hv; omega
  rw [G.sum_neg_eulerChar, hg] at hle
  exact ⟨hpos, hle⟩

/-- Pants-decomposition bound: an admissible cut system of genus `g` has at most `3g - 3` cut
curves. -/
theorem CutSystem.totalCutCurves_le_three_mul_genus_sub_three {n : ℕ} (G : CutSystem n) {g : ℕ}
    (hadm : G.IsAdmissible) (hg : G.totalGenus = (g : ℤ)) :
    (G.totalCutCurves : ℤ) ≤ 3 * (g : ℤ) - 3 := by
  have hcomp := (G.components_le_two_mul_genus_sub_two hadm hg).2
  have hsumg : (0 : ℤ) ≤ ∑ v : Fin n, ((G.vertex v).cutGenus : ℤ) :=
    Finset.sum_nonneg fun v _ ↦ Nat.cast_nonneg _
  rw [CutSystem.totalGenus_apply] at hg
  rw [CutSystem.totalCutCurves_apply]; push_cast; omega

/-- Every admissible genus-two cut system has at most `2` components and at most `3` cuts. -/
theorem CutSystem.genus_two_bounds {n : ℕ} (G : CutSystem n)
    (hadm : G.IsAdmissible) (hg : G.totalGenus = 2) :
    (n = 1 ∨ n = 2) ∧ G.totalCutCurves ≤ 3 := by
  have h1 := G.components_le_two_mul_genus_sub_two (g := 2) hadm hg
  have h2 := G.totalCutCurves_le_three_mul_genus_sub_three (g := 2) hadm hg
  omega

private lemma extDeg_two_of_noSelfLoops (es : List (Fin 2 × Fin 2))
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) :
    (es.countP (fun e ↦ e.1 == 0) + es.countP (fun e ↦ e.2 == 0) = es.length) ∧
    (es.countP (fun e ↦ e.1 == 1) + es.countP (fun e ↦ e.2 == 1) = es.length) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    have huv : u ≠ v := hloop (u, v) List.mem_cons_self
    have ih' := ih fun x hx ↦ hloop x (List.mem_cons_of_mem (u, v) hx)
    simp only [List.countP_cons, List.length_cons, beq_iff_eq]
    fin_cases u <;> fin_cases v <;> simp_all <;> omega

/-- Exhaustive topological classification of connected admissible genus-two cut systems into the
seven strata (Elliptic 1, Elliptic 2, Parabolic 3a/3b, Parabolic 4a/4b, Parabolic 5). -/
theorem genus_two_cutSystem_classification {n : ℕ} (G : CutSystem n)
    (hadm : G.IsAdmissible) (hg : G.totalGenus = 2) :
    (∃ hn : n = 1, G.edges = [] ∧
      G.vertex ⟨0, by omega⟩ ∈ ([⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 2⟩] : List CutVertex)) ∨
    (∃ hn : n = 2,
      (G.edges.length = 3 ∧
        G.vertex ⟨0, by omega⟩ = ⟨0, 0⟩ ∧ G.vertex ⟨1, by omega⟩ = ⟨0, 0⟩) ∨
      (G.edges.length = 1 ∧
        G.vertex ⟨0, by omega⟩ ∈ ([⟨1, 0⟩, ⟨0, 1⟩] : List CutVertex) ∧
        G.vertex ⟨1, by omega⟩ ∈ ([⟨1, 0⟩, ⟨0, 1⟩] : List CutVertex))) := by
  rcases (G.genus_two_bounds hadm hg).1 with rfl | rfl
  · left
    have hed : G.edges = [] := by
      cases he : G.edges with
      | nil => rfl
      | cons e es =>
        exfalso
        exact hadm.2.1 e (by rw [he]; exact List.mem_cons_self) (Subsingleton.elim _ _)
    refine ⟨rfl, hed, ?_⟩
    rw [CutSystem.totalGenus_apply, hed, Fin.sum_univ_one, Fin.sum_univ_one] at hg
    simp only [List.length_nil, Nat.cast_zero, Nat.cast_one] at hg
    change G.vertex 0 ∈ _
    rcases hv : G.vertex 0 with ⟨gv, rv⟩
    rw [hv] at hg; dsimp only at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, CutVertex.mk.injEq]
    omega
  · right
    refine ⟨rfl, ?_⟩
    have hdeg01 : G.extDeg 0 = G.edges.length ∧ G.extDeg 1 = G.edges.length :=
      extDeg_two_of_noSelfLoops G.edges hadm.2.1
    have hconn_e : 1 ≤ G.edges.length := by have := G.card_le_edges_add_one hadm.1; omega
    have hsum := G.sum_neg_eulerChar
    rw [hg, Fin.sum_univ_two] at hsum
    have ha0 := hadm.2.2 0
    have ha1 := hadm.2.2 1
    rw [isAdmissibleComponent_def] at ha0 ha1
    simp only [surfaceEulerChar_apply, CutSystem.boundaryCount_apply,
      hdeg01.1, hdeg01.2] at hsum ha0 ha1
    rcases hv0 : G.vertex 0 with ⟨g0, r0⟩
    rcases hv1 : G.vertex 1 with ⟨g1, r1⟩
    rw [hv0] at hsum ha0; rw [hv1] at hsum ha1
    dsimp only at hsum ha0 ha1
    have he_cases : G.edges.length = 3 ∨ G.edges.length = 1 := by omega
    rcases he_cases with he3 | he1
    · left
      refine ⟨he3, ?_, ?_⟩
      · change G.vertex 0 = _; rw [hv0]; simp only [CutVertex.mk.injEq]; omega
      · change G.vertex 1 = _; rw [hv1]; simp only [CutVertex.mk.injEq]; omega
    · right
      refine ⟨he1, ?_, ?_⟩
      · change G.vertex 0 ∈ _; rw [hv0]
        simp only [List.mem_cons, List.not_mem_nil, or_false, CutVertex.mk.injEq]; omega
      · change G.vertex 1 ∈ _; rw [hv1]
        simp only [List.mem_cons, List.not_mem_nil, or_false, CutVertex.mk.injEq]; omega

/-- Elliptic 1 cut system: smooth genus-two curve `(g = 2, r = 0)` with no cuts. -/
def elliptic1Cut : CutSystem 1 := ⟨fun _ ↦ ⟨2, 0⟩, []⟩

/-- Elliptic 2 cut system: two genus-one components joined by one separating cut. -/
def elliptic2Cut : CutSystem 2 := ⟨fun _ ↦ ⟨1, 0⟩, [(0, 1)]⟩

/-- Parabolic 3a cut system: one component of cut genus `1` with `1` internal cut. -/
def parabolic3aCut : CutSystem 1 := ⟨fun _ ↦ ⟨1, 1⟩, []⟩

/-- Parabolic 3b cut system: `(g = 0, r = 1)` and `(g = 1, r = 0)` joined by one edge. -/
def parabolic3bCut : CutSystem 2 := ⟨![⟨0, 1⟩, ⟨1, 0⟩], [(0, 1)]⟩

/-- Parabolic 4a cut system: genus-zero four-punctured sphere (`g = 0, r = 2`). -/
def parabolic4aCut : CutSystem 1 := ⟨fun _ ↦ ⟨0, 2⟩, []⟩

/-- Parabolic 4b cut system: two `(g = 0, r = 1)` components joined by one separating cut. -/
def parabolic4bCut : CutSystem 2 := ⟨fun _ ↦ ⟨0, 1⟩, [(0, 1)]⟩

/-- Parabolic 5 cut system: two three-punctured spheres `(g = 0, r = 0)` joined by three edges. -/
def parabolic5Cut : CutSystem 2 := ⟨fun _ ↦ ⟨0, 0⟩, [(0, 1), (0, 1), (0, 1)]⟩

private lemma connected_one_vertex (G : CutSystem 1) : G.toSimpleGraph.Connected :=
  ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩

private lemma connected_two_vertices_of_mem (G : CutSystem 2) (h : (0, 1) ∈ G.edges) :
    G.toSimpleGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : G.toSimpleGraph.Adj 0 1 := ⟨by decide, Or.inl h⟩
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl 1

/-- All seven genus-two cut-system strata are admissible and have total genus `2`. -/
theorem genus_two_strata_admissible :
    (elliptic1Cut.IsAdmissible ∧ elliptic1Cut.totalGenus = 2) ∧
    (elliptic2Cut.IsAdmissible ∧ elliptic2Cut.totalGenus = 2) ∧
    (parabolic3aCut.IsAdmissible ∧ parabolic3aCut.totalGenus = 2) ∧
    (parabolic3bCut.IsAdmissible ∧ parabolic3bCut.totalGenus = 2) ∧
    (parabolic4aCut.IsAdmissible ∧ parabolic4aCut.totalGenus = 2) ∧
    (parabolic4bCut.IsAdmissible ∧ parabolic4bCut.totalGenus = 2) ∧
    (parabolic5Cut.IsAdmissible ∧ parabolic5Cut.totalGenus = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨connected_one_vertex _, by simp [elliptic1Cut],
      fun v ↦ by fin_cases v; simp [elliptic1Cut]⟩, by simp [elliptic1Cut]⟩
  · exact ⟨⟨connected_two_vertices_of_mem _ (by simp [elliptic2Cut]), by simp [elliptic2Cut],
      fun v ↦ by fin_cases v <;> simp [elliptic2Cut]⟩, by simp [elliptic2Cut]⟩
  · exact ⟨⟨connected_one_vertex _, by simp [parabolic3aCut],
      fun v ↦ by fin_cases v; simp [parabolic3aCut]⟩, by simp [parabolic3aCut]⟩
  · exact ⟨⟨connected_two_vertices_of_mem _ (by simp [parabolic3bCut]), by simp [parabolic3bCut],
      fun v ↦ by fin_cases v <;> simp [parabolic3bCut]⟩,
      by simp [parabolic3bCut, Fin.sum_univ_two]⟩
  · exact ⟨⟨connected_one_vertex _, by simp [parabolic4aCut],
      fun v ↦ by fin_cases v; simp [parabolic4aCut]⟩, by simp [parabolic4aCut]⟩
  · exact ⟨⟨connected_two_vertices_of_mem _ (by simp [parabolic4bCut]), by simp [parabolic4bCut],
      fun v ↦ by fin_cases v <;> simp [parabolic4bCut]⟩, by simp [parabolic4bCut]⟩
  · exact ⟨⟨connected_two_vertices_of_mem _ (by simp [parabolic5Cut]), by simp [parabolic5Cut],
      fun v ↦ by fin_cases v <;> simp [parabolic5Cut]⟩, by simp [parabolic5Cut]⟩

/-! ### Section 2: Periodic map valency data, Riemann–Hurwitz, and Nielsen integrality -/

/-- A valency pair `σ / λ` for a branch point (`1 < λ`, `0 < σ < λ`, `gcd(σ, λ) = 1`) or a free
boundary/cut orbit (`σ = λ = 1`). -/
structure ValencyPair where
  /-- Monodromy rotation numerator `σ`. -/
  sigma : ℕ
  /-- Ramification index `λ`. -/
  lam : ℕ
  deriving DecidableEq, Repr

/-- Validity condition on a valency pair: either a free orbit `(1, 1)` or a reduced proper
fraction `0 < σ < λ` with `Nat.Coprime σ λ`. -/
def ValencyPair.IsValid (v : ValencyPair) : Prop :=
  (v.lam = 1 ∧ v.sigma = 1) ∨
    (1 < v.lam ∧ 0 < v.sigma ∧ v.sigma < v.lam ∧ Nat.Coprime v.sigma v.lam)

/-- Unfolding of `ValencyPair.IsValid`. -/
@[simp]
theorem ValencyPair.isValid_iff (v : ValencyPair) :
    v.IsValid ↔ (v.lam = 1 ∧ v.sigma = 1) ∨
      (1 < v.lam ∧ 0 < v.sigma ∧ v.sigma < v.lam ∧ Nat.Coprime v.sigma v.lam) := by rfl

/-- Combinatorial data `(n, g', σ₁/λ₁ + ⋯ + σ_s/λ_s)` of a periodic diffeomorphism of order `n`
on a surface with quotient genus `g'`. -/
structure PeriodicMapData where
  /-- Order `n` of the periodic map. -/
  order : ℕ
  /-- Genus `g'` of the quotient surface. -/
  baseGenus : ℕ
  /-- Valency data at branch points and marked boundary/cut orbits. -/
  valencies : List ValencyPair
  deriving DecidableEq, Repr

/-- Well-formedness of periodic map data: positive order, valid valency pairs, and each
ramification index dividing the map order. -/
def PeriodicMapData.IsWellFormed (d : PeriodicMapData) : Prop :=
  0 < d.order ∧ ∀ v ∈ d.valencies, v.IsValid ∧ v.lam ∣ d.order

/-- Right-hand side `n * (2g' - 2 + ∑ (1 - 1/λ_i))` of the Riemann–Hurwitz formula. -/
def PeriodicMapData.hurwitzRHS (d : PeriodicMapData) : ℚ :=
  (d.order : ℚ) * (2 * (d.baseGenus : ℚ) - 2 +
    (d.valencies.map fun v ↦ (1 : ℚ) - 1 / (v.lam : ℚ)).sum)

/-- Evaluation of `PeriodicMapData.hurwitzRHS`. -/
@[simp]
theorem PeriodicMapData.hurwitzRHS_apply (d : PeriodicMapData) :
    d.hurwitzRHS = (d.order : ℚ) * (2 * (d.baseGenus : ℚ) - 2 +
      (d.valencies.map fun v ↦ (1 : ℚ) - 1 / (v.lam : ℚ)).sum) := by rfl

/-- Riemann–Hurwitz condition `2g - 2 = n * (2g' - 2 + ∑ (1 - 1/λ_i))`. -/
def PeriodicMapData.satisfiesHurwitz (g : ℕ) (d : PeriodicMapData) : Prop :=
  2 * (g : ℚ) - 2 = d.hurwitzRHS

/-- Evaluation of `PeriodicMapData.satisfiesHurwitz`. -/
@[simp]
theorem PeriodicMapData.satisfiesHurwitz_iff (g : ℕ) (d : PeriodicMapData) :
    d.satisfiesHurwitz g ↔ 2 * (g : ℚ) - 2 = d.hurwitzRHS := by rfl

/-- Rational Nielsen monodromy sum `∑ σ_i / λ_i`. -/
def PeriodicMapData.nielsenSum (d : PeriodicMapData) : ℚ :=
  (d.valencies.map fun v ↦ (v.sigma : ℚ) / (v.lam : ℚ)).sum

/-- Evaluation of `PeriodicMapData.nielsenSum`. -/
@[simp]
theorem PeriodicMapData.nielsenSum_apply (d : PeriodicMapData) :
    d.nielsenSum = (d.valencies.map fun v ↦ (v.sigma : ℚ) / (v.lam : ℚ)).sum := by rfl

/-- Nielsen–Hurwitz integrality: the monodromy rotation sum `∑ σ_i / λ_i` is integral. -/
def PeriodicMapData.satisfiesNielsenSum (d : PeriodicMapData) : Prop :=
  ∃ k : ℤ, d.nielsenSum = (k : ℚ)

/-- Full arithmetic validity of periodic map data on a surface of genus `g`. -/
def PeriodicMapData.IsValidPeriodicMap (g : ℕ) (d : PeriodicMapData) : Prop :=
  d.IsWellFormed ∧ d.satisfiesHurwitz g ∧ d.satisfiesNielsenSum

/-- Equivalence between rational Nielsen integrality and exact divisibility
`n ∣ ∑ (n / λ_i) * σ_i` for well-formed periodic map data. -/
theorem PeriodicMapData.satisfiesNielsenSum_iff_dvd (d : PeriodicMapData)
    (hwf : d.IsWellFormed) :
    d.satisfiesNielsenSum ↔
      d.order ∣ (d.valencies.map fun v ↦ (d.order / v.lam) * v.sigma).sum := by
  have hord_pos : 0 < d.order := hwf.1
  have hord_ne : (d.order : ℚ) ≠ 0 := by exact_mod_cast hord_pos.ne'
  have hsum_eq :
      d.nielsenSum =
        (((d.valencies.map fun v ↦ (d.order / v.lam) * v.sigma).sum : ℕ) : ℚ) /
          (d.order : ℚ) := by
    have haux : ∀ l : List ValencyPair, (∀ v ∈ l, v.IsValid ∧ v.lam ∣ d.order) →
        (l.map fun v ↦ (v.sigma : ℚ) / (v.lam : ℚ)).sum =
          (((l.map fun v ↦ (d.order / v.lam) * v.sigma).sum : ℕ) : ℚ) / (d.order : ℚ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons v vs ih =>
        have hv := hl v List.mem_cons_self
        have hlam_pos : 0 < v.lam := by rcases hv.1 with ⟨h1, _⟩ | ⟨h1, _, _, _⟩ <;> omega
        have hlam_ne : (v.lam : ℚ) ≠ 0 := by exact_mod_cast hlam_pos.ne'
        have hq : ((d.order / v.lam : ℕ) : ℚ) * (v.lam : ℚ) = (d.order : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hv.2
        have hterm : (v.sigma : ℚ) / (v.lam : ℚ) =
            (((d.order / v.lam) * v.sigma : ℕ) : ℚ) / (d.order : ℚ) := by
          rw [div_eq_div_iff hlam_ne hord_ne]; push_cast
          calc
            (v.sigma : ℚ) * (d.order : ℚ)
                = (v.sigma : ℚ) * (((d.order / v.lam : ℕ) : ℚ) * (v.lam : ℚ)) := by rw [hq]
            _ = ((d.order / v.lam : ℕ) : ℚ) * (v.sigma : ℚ) * (v.lam : ℚ) := by ring
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        rw [hterm, ih (fun w hw ↦ hl w (List.mem_cons_of_mem v hw)), add_div]
    exact haux d.valencies hwf.2
  rw [PeriodicMapData.satisfiesNielsenSum, hsum_eq]
  set S : ℕ := (d.valencies.map fun v ↦ (d.order / v.lam) * v.sigma).sum
  constructor
  · rintro ⟨k, hk⟩
    have hmul : (S : ℚ) = (k : ℚ) * (d.order : ℚ) := (div_eq_iff hord_ne).mp hk
    have hint : (S : ℤ) = k * (d.order : ℤ) := by exact_mod_cast hmul
    have hk_nonneg : 0 ≤ k := by nlinarith
    refine ⟨k.toNat, ?_⟩
    have hS : (S : ℤ) = (d.order : ℤ) * (k.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hk_nonneg, mul_comm]; exact hint
    exact_mod_cast hS
  · rintro ⟨m, hm⟩
    refine ⟨(m : ℤ), ?_⟩
    rw [div_eq_iff hord_ne]; push_cast
    have hq : (S : ℚ) = (d.order : ℚ) * (m : ℚ) := by exact_mod_cast hm
    linarith

private lemma wellFormed_of_all (d : PeriodicMapData) (h1 : 0 < d.order)
    (h2 : d.valencies.all (fun v ↦
      ((v.lam == 1 && v.sigma == 1) ||
       (decide (1 < v.lam) && decide (0 < v.sigma) && decide (v.sigma < v.lam) &&
        (Nat.gcd v.sigma v.lam == 1))) && (d.order % v.lam == 0)) = true) :
    d.IsWellFormed := by
  refine ⟨h1, fun v hv ↦ ?_⟩
  have hmem := List.all_eq_true.mp h2 v hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hmem
  refine ⟨?_, Nat.dvd_of_mod_eq_zero hmem.2⟩
  rcases hmem.1 with ⟨hlam, hsig⟩ | ⟨⟨⟨h1l, h0s⟩, hsl⟩, hgcd⟩
  · exact Or.inl ⟨hlam, hsig⟩
  · exact Or.inr ⟨h1l, h0s, hsl, Nat.coprime_iff_gcd_eq_one.mpr hgcd⟩

private lemma valid_periodic_check (g : ℕ) (d : PeriodicMapData) (h1 : 0 < d.order)
    (h2 : d.valencies.all (fun v ↦
      ((v.lam == 1 && v.sigma == 1) ||
       (decide (1 < v.lam) && decide (0 < v.sigma) && decide (v.sigma < v.lam) &&
        (Nat.gcd v.sigma v.lam == 1))) && (d.order % v.lam == 0)) = true)
    (h3 : 2 * (g : ℚ) - 2 = (d.order : ℚ) * (2 * (d.baseGenus : ℚ) - 2 +
      (d.valencies.map fun v ↦ (1 : ℚ) - 1 / (v.lam : ℚ)).sum))
    (h4 : (d.valencies.map fun v ↦ (d.order / v.lam) * v.sigma).sum % d.order == 0) :
    d.IsValidPeriodicMap g := by
  have hwf := wellFormed_of_all d h1 h2
  exact ⟨hwf, h3,
    (d.satisfiesNielsenSum_iff_dvd hwf).mpr (Nat.dvd_of_mod_eq_zero (by simpa using h4))⟩

/-- The seven periodic maps of order greater than `1` on a genus-one surface. -/
def genusOnePeriodicMaps : List PeriodicMapData :=
  [ ⟨6, 0, [⟨1, 6⟩, ⟨1, 3⟩, ⟨1, 2⟩]⟩, ⟨6, 0, [⟨5, 6⟩, ⟨2, 3⟩, ⟨1, 2⟩]⟩,
    ⟨4, 0, [⟨1, 4⟩, ⟨1, 4⟩, ⟨1, 2⟩]⟩, ⟨4, 0, [⟨3, 4⟩, ⟨3, 4⟩, ⟨1, 2⟩]⟩,
    ⟨3, 0, [⟨1, 3⟩, ⟨1, 3⟩, ⟨1, 3⟩]⟩, ⟨3, 0, [⟨2, 3⟩, ⟨2, 3⟩, ⟨2, 3⟩]⟩,
    ⟨2, 0, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩]⟩ ]

/-- All seven genus-one periodic maps are well-formed and satisfy Riemann–Hurwitz and Nielsen
integrality. -/
theorem genusOnePeriodicMaps_valid :
    genusOnePeriodicMaps.length = 7 ∧
    ∀ d ∈ genusOnePeriodicMaps, d.IsValidPeriodicMap 1 := by
  refine ⟨by rfl, fun d hd ↦ ?_⟩
  simp only [genusOnePeriodicMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact valid_periodic_check 1 _ (by decide) (by decide) (by norm_num) (by decide)

/-- The seventeen valid periodic maps of order greater than `1` on a genus-two surface (including
the repaired order-five pair `(1/5 + 2/5 + 2/5, 4/5 + 3/5 + 3/5)`). -/
def genusTwoPeriodicMaps : List PeriodicMapData :=
  [ ⟨10, 0, [⟨1, 10⟩, ⟨2, 5⟩, ⟨1, 2⟩]⟩, ⟨10, 0, [⟨9, 10⟩, ⟨3, 5⟩, ⟨1, 2⟩]⟩,
    ⟨10, 0, [⟨3, 10⟩, ⟨1, 5⟩, ⟨1, 2⟩]⟩, ⟨10, 0, [⟨7, 10⟩, ⟨4, 5⟩, ⟨1, 2⟩]⟩,
    ⟨8, 0, [⟨1, 8⟩, ⟨3, 8⟩, ⟨1, 2⟩]⟩, ⟨8, 0, [⟨7, 8⟩, ⟨5, 8⟩, ⟨1, 2⟩]⟩,
    ⟨6, 0, [⟨1, 6⟩, ⟨1, 6⟩, ⟨2, 3⟩]⟩, ⟨6, 0, [⟨5, 6⟩, ⟨5, 6⟩, ⟨1, 3⟩]⟩,
    ⟨6, 0, [⟨1, 3⟩, ⟨2, 3⟩, ⟨1, 2⟩, ⟨1, 2⟩]⟩,
    ⟨5, 0, [⟨1, 5⟩, ⟨1, 5⟩, ⟨3, 5⟩]⟩, ⟨5, 0, [⟨4, 5⟩, ⟨4, 5⟩, ⟨2, 5⟩]⟩,
    ⟨5, 0, [⟨1, 5⟩, ⟨2, 5⟩, ⟨2, 5⟩]⟩, ⟨5, 0, [⟨4, 5⟩, ⟨3, 5⟩, ⟨3, 5⟩]⟩,
    ⟨4, 0, [⟨1, 4⟩, ⟨3, 4⟩, ⟨1, 2⟩, ⟨1, 2⟩]⟩,
    ⟨3, 0, [⟨1, 3⟩, ⟨1, 3⟩, ⟨2, 3⟩, ⟨2, 3⟩]⟩,
    ⟨2, 0, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩]⟩,
    ⟨2, 1, [⟨1, 2⟩, ⟨1, 2⟩]⟩ ]

/-- All seventeen genus-two periodic maps are well-formed and satisfy Riemann–Hurwitz and Nielsen
integrality. -/
theorem genusTwoPeriodicMaps_valid :
    genusTwoPeriodicMaps.length = 17 ∧
    ∀ d ∈ genusTwoPeriodicMaps, d.IsValidPeriodicMap 2 := by
  refine ⟨by rfl, fun d hd ↦ ?_⟩
  simp only [genusTwoPeriodicMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact valid_periodic_check 2 _ (by decide) (by decide) (by norm_num) (by decide)

/-- First printed order-five entry `1/5 + 1/5 + 2/5` (fails Nielsen integrality). -/
def printedN5DataA : PeriodicMapData := ⟨5, 0, [⟨1, 5⟩, ⟨1, 5⟩, ⟨2, 5⟩]⟩

/-- Second printed order-five entry `4/5 + 4/5 + 3/5` (fails Nielsen integrality). -/
def printedN5DataB : PeriodicMapData := ⟨5, 0, [⟨4, 5⟩, ⟨4, 5⟩, ⟨3, 5⟩]⟩

/-- First repaired order-five entry `1/5 + 2/5 + 2/5`. -/
def repairedN5DataA : PeriodicMapData := ⟨5, 0, [⟨1, 5⟩, ⟨2, 5⟩, ⟨2, 5⟩]⟩

/-- Second repaired order-five entry `4/5 + 3/5 + 3/5`. -/
def repairedN5DataB : PeriodicMapData := ⟨5, 0, [⟨4, 5⟩, ⟨3, 5⟩, ⟨3, 5⟩]⟩

/-- Counterexample showing that the printed second order-five pair `(1/5 + 1/5 + 2/5)` and
`(4/5 + 4/5 + 3/5)` violates Nielsen integrality (`4/5 ∉ ℤ`, `11/5 ∉ ℤ`) despite satisfying
Riemann–Hurwitz for genus two. -/
theorem table_rank1_n5_printed_not_nielsen :
    (printedN5DataA.IsWellFormed ∧ printedN5DataA.satisfiesHurwitz 2 ∧
      printedN5DataA.nielsenSum = 4 / 5 ∧ ¬ printedN5DataA.satisfiesNielsenSum) ∧
    (printedN5DataB.IsWellFormed ∧ printedN5DataB.satisfiesHurwitz 2 ∧
      printedN5DataB.nielsenSum = 11 / 5 ∧ ¬ printedN5DataB.satisfiesNielsenSum) := by
  have hwA : printedN5DataA.IsWellFormed := wellFormed_of_all _ (by decide) (by decide)
  have hwB : printedN5DataB.IsWellFormed := wellFormed_of_all _ (by decide) (by decide)
  refine ⟨⟨hwA, by norm_num [printedN5DataA], by norm_num [printedN5DataA], ?_⟩,
    ⟨hwB, by norm_num [printedN5DataB], by norm_num [printedN5DataB], ?_⟩⟩
  · rw [printedN5DataA.satisfiesNielsenSum_iff_dvd hwA]; decide
  · rw [printedN5DataB.satisfiesNielsenSum_iff_dvd hwB]; decide

/-- The repaired order-five pair `(1/5 + 2/5 + 2/5)` and `(4/5 + 3/5 + 3/5)` satisfies both
Riemann–Hurwitz and Nielsen integrality for genus two. -/
theorem table_rank1_n5_repaired_valid :
    repairedN5DataA.IsValidPeriodicMap 2 ∧ repairedN5DataB.IsValidPeriodicMap 2 :=
  ⟨valid_periodic_check 2 _ (by decide) (by decide) (by norm_num [repairedN5DataA]) (by decide),
   valid_periodic_check 2 _ (by decide) (by decide) (by norm_num [repairedN5DataB]) (by decide)⟩

/-- Four-term `1/2` valency data (genus-one elliptic involution, not genus-two). -/
def fourHalvesData : PeriodicMapData := ⟨2, 0, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩]⟩

/-- Six-term `1/2` valency data of the genus-two hyperelliptic involution. -/
def sixHalvesData : PeriodicMapData := ⟨2, 0, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩]⟩

/-- Counterexample showing that four `1/2` terms yield Hurwitz right-hand side `0 ≠ 2` (genus
one), while six `1/2` terms satisfy Riemann–Hurwitz for genus two. -/
theorem hyperelliptic_four_halves_fails_hurwitz :
    fourHalvesData.hurwitzRHS = 0 ∧ ¬ fourHalvesData.satisfiesHurwitz 2 ∧
    fourHalvesData.IsValidPeriodicMap 1 ∧ sixHalvesData.IsValidPeriodicMap 2 :=
  ⟨by norm_num [fourHalvesData], by norm_num [fourHalvesData],
   valid_periodic_check 1 _ (by decide) (by decide) (by norm_num [fourHalvesData]) (by decide),
   valid_periodic_check 2 _ (by decide) (by decide) (by norm_num [sixHalvesData]) (by decide)⟩

/-- The four valid genus-two periodic maps excluded by the mirror-quiver modification constraint
for four-dimensional superconformal field theories. -/
def badGenusTwoSCFTMaps : List PeriodicMapData :=
  [ ⟨10, 0, [⟨9, 10⟩, ⟨3, 5⟩, ⟨1, 2⟩]⟩, ⟨10, 0, [⟨3, 10⟩, ⟨1, 5⟩, ⟨1, 2⟩]⟩,
    ⟨6, 0, [⟨5, 6⟩, ⟨5, 6⟩, ⟨1, 3⟩]⟩, ⟨6, 0, [⟨1, 3⟩, ⟨2, 3⟩, ⟨1, 2⟩, ⟨1, 2⟩]⟩ ]

/-- Each of the four excluded superconformal periodic maps is a valid genus-two periodic map. -/
theorem badGenusTwoSCFTMaps_subset_valid :
    badGenusTwoSCFTMaps.length = 4 ∧
    ∀ d ∈ badGenusTwoSCFTMaps, d ∈ genusTwoPeriodicMaps ∧ d.IsValidPeriodicMap 2 := by
  refine ⟨by rfl, fun d hd ↦ ?_⟩
  have hmem : d ∈ genusTwoPeriodicMaps := by
    simp only [badGenusTwoSCFTMaps, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp [genusTwoPeriodicMaps]
  exact ⟨hmem, genusTwoPeriodicMaps_valid.2 d hmem⟩

/-- Periodic map data on a component `(g, k, r)` with pre-cut genus `g`, `k` external boundary
components, `r` internal cut curves, and distinguished boundary/cut orbit valencies. -/
structure BoundedPeriodicMapData where
  /-- Pre-internal-cut genus `g` of the component. -/
  preCutGenus : ℕ
  /-- Number `k` of external boundary components. -/
  extBoundaries : ℕ
  /-- Number `r` of internal non-separating cut curves. -/
  internalCuts : ℕ
  /-- Underlying periodic map data on the cut surface of genus `g - r`. -/
  mapData : PeriodicMapData
  /-- Sublist of valencies corresponding to external boundary and internal cut orbits. -/
  boundaryValencies : List ValencyPair
  deriving DecidableEq, Repr

/-- Validity of bounded/cut-surface periodic map data: `r ≤ g`, validity on the cut surface of
genus `g - r`, `boundaryValencies` is a sublist of `mapData.valencies`, and boundary orbit sizes
`n / λ_i` sum to `k + 2r`. -/
def BoundedPeriodicMapData.IsValid (b : BoundedPeriodicMapData) : Prop :=
  b.internalCuts ≤ b.preCutGenus ∧
    b.mapData.IsValidPeriodicMap (b.preCutGenus - b.internalCuts) ∧
    b.boundaryValencies.Sublist b.mapData.valencies ∧
    (b.boundaryValencies.map fun v ↦ b.mapData.order / v.lam).sum =
      b.extBoundaries + 2 * b.internalCuts

private lemma valid_bounded_check (b : BoundedPeriodicMapData)
    (hr : b.internalCuts ≤ b.preCutGenus) (h1 : 0 < b.mapData.order)
    (h2 : b.mapData.valencies.all (fun v ↦
      ((v.lam == 1 && v.sigma == 1) ||
       (decide (1 < v.lam) && decide (0 < v.sigma) && decide (v.sigma < v.lam) &&
        (Nat.gcd v.sigma v.lam == 1))) && (b.mapData.order % v.lam == 0)) = true)
    (h3 : 2 * ((b.preCutGenus - b.internalCuts : ℕ) : ℚ) - 2 =
      (b.mapData.order : ℚ) * (2 * (b.mapData.baseGenus : ℚ) - 2 +
        (b.mapData.valencies.map fun v ↦ (1 : ℚ) - 1 / (v.lam : ℚ)).sum))
    (h4 : (b.mapData.valencies.map fun v ↦
      (b.mapData.order / v.lam) * v.sigma).sum % b.mapData.order == 0)
    (hsub : b.boundaryValencies.Sublist b.mapData.valencies)
    (horb : (b.boundaryValencies.map fun v ↦ b.mapData.order / v.lam).sum =
      b.extBoundaries + 2 * b.internalCuts) : b.IsValid :=
  ⟨hr, valid_periodic_check _ _ h1 h2 h3 h4, hsub, horb⟩

/-- The five periodic maps on `(g = 2, k = 0, r = 2)` (four-punctured sphere after cutting two
non-separating curves), including the order-two swap `(C₁, C₂)` with data
`1/2 + 1/2 + (1) + (1)`. -/
def genusTwoTwoCutMaps : List BoundedPeriodicMapData :=
  [ ⟨2, 0, 2, ⟨1, 0, [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩]⟩, [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩]⟩,
    ⟨2, 0, 2, ⟨2, 0, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 1⟩]⟩, [⟨1, 1⟩, ⟨1, 1⟩]⟩,
    ⟨2, 0, 2, ⟨2, 0, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 1⟩]⟩, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 1⟩]⟩,
    ⟨2, 0, 2, ⟨2, 0, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 1⟩]⟩, [⟨1, 1⟩, ⟨1, 1⟩]⟩,
    ⟨2, 0, 2, ⟨4, 0, [⟨3, 4⟩, ⟨1, 4⟩, ⟨1, 1⟩]⟩, [⟨1, 1⟩]⟩ ]

/-- Complete table of twenty-nine periodic maps on curves with boundaries and internal cuts. -/
def periodicBoundaryTable : List BoundedPeriodicMapData :=
  [ ⟨1, 1, 0, ⟨1, 1, [⟨1, 1⟩]⟩, [⟨1, 1⟩]⟩,
    ⟨1, 1, 0, ⟨6, 0, [⟨5, 6⟩, ⟨2, 3⟩, ⟨1, 2⟩]⟩, [⟨5, 6⟩]⟩,
    ⟨1, 1, 0, ⟨6, 0, [⟨1, 6⟩, ⟨1, 3⟩, ⟨1, 2⟩]⟩, [⟨1, 6⟩]⟩,
    ⟨1, 1, 0, ⟨4, 0, [⟨1, 4⟩, ⟨1, 4⟩, ⟨1, 2⟩]⟩, [⟨1, 4⟩]⟩,
    ⟨1, 1, 0, ⟨4, 0, [⟨3, 4⟩, ⟨3, 4⟩, ⟨1, 2⟩]⟩, [⟨3, 4⟩]⟩,
    ⟨1, 1, 0, ⟨3, 0, [⟨1, 3⟩, ⟨1, 3⟩, ⟨1, 3⟩]⟩, [⟨1, 3⟩]⟩,
    ⟨1, 1, 0, ⟨3, 0, [⟨2, 3⟩, ⟨2, 3⟩, ⟨2, 3⟩]⟩, [⟨2, 3⟩]⟩,
    ⟨1, 1, 0, ⟨2, 0, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩]⟩, [⟨1, 2⟩]⟩,
    ⟨1, 1, 1, ⟨1, 0, [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩]⟩, [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩]⟩,
    ⟨1, 1, 1, ⟨2, 0, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 1⟩]⟩, [⟨1, 2⟩, ⟨1, 1⟩]⟩,
    ⟨2, 0, 1, ⟨1, 1, [⟨1, 1⟩, ⟨1, 1⟩]⟩, [⟨1, 1⟩, ⟨1, 1⟩]⟩,
    ⟨2, 0, 1, ⟨4, 0, [⟨1, 4⟩, ⟨1, 4⟩, ⟨1, 2⟩]⟩, [⟨1, 4⟩, ⟨1, 4⟩]⟩,
    ⟨2, 0, 1, ⟨4, 0, [⟨3, 4⟩, ⟨3, 4⟩, ⟨1, 2⟩]⟩, [⟨3, 4⟩, ⟨3, 4⟩]⟩,
    ⟨2, 0, 1, ⟨3, 0, [⟨1, 3⟩, ⟨1, 3⟩, ⟨1, 3⟩]⟩, [⟨1, 3⟩, ⟨1, 3⟩]⟩,
    ⟨2, 0, 1, ⟨3, 0, [⟨2, 3⟩, ⟨2, 3⟩, ⟨2, 3⟩]⟩, [⟨2, 3⟩, ⟨2, 3⟩]⟩,
    ⟨2, 0, 1, ⟨2, 0, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩]⟩, [⟨1, 2⟩, ⟨1, 2⟩]⟩,
    ⟨2, 0, 1, ⟨4, 0, [⟨1, 4⟩, ⟨1, 4⟩, ⟨1, 2⟩]⟩, [⟨1, 2⟩]⟩,
    ⟨2, 0, 1, ⟨4, 0, [⟨3, 4⟩, ⟨3, 4⟩, ⟨1, 2⟩]⟩, [⟨1, 2⟩]⟩,
    ⟨2, 0, 1, ⟨6, 0, [⟨5, 6⟩, ⟨2, 3⟩, ⟨1, 2⟩]⟩, [⟨2, 3⟩]⟩,
    ⟨2, 0, 1, ⟨6, 0, [⟨1, 6⟩, ⟨1, 3⟩, ⟨1, 2⟩]⟩, [⟨1, 3⟩]⟩,
    ⟨2, 0, 1, ⟨2, 0, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 1⟩]⟩, [⟨1, 1⟩]⟩ ] ++
  genusTwoTwoCutMaps ++
  [ ⟨0, 3, 0, ⟨1, 0, [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩]⟩, [⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩]⟩,
    ⟨0, 3, 0, ⟨2, 0, [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 1⟩]⟩, [⟨1, 2⟩, ⟨1, 1⟩]⟩,
    ⟨0, 3, 0, ⟨3, 0, [⟨1, 3⟩, ⟨2, 3⟩, ⟨1, 1⟩]⟩, [⟨1, 1⟩]⟩ ]

/-- All five `(g = 2, k = 0, r = 2)` periodic maps are valid on the four-punctured sphere. -/
theorem genusTwoTwoCutMaps_valid :
    genusTwoTwoCutMaps.length = 5 ∧ ∀ b ∈ genusTwoTwoCutMaps, b.IsValid := by
  refine ⟨by rfl, fun b hb ↦ ?_⟩
  simp only [genusTwoTwoCutMaps, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    exact valid_bounded_check _ (by decide) (by decide) (by decide) (by norm_num) (by decide)
      (by decide) (by decide)

/-- All twenty-nine bounded/cut-surface periodic maps satisfy cut-surface Riemann–Hurwitz,
Nielsen integrality, and boundary orbit count `∑ n / λ_i = k + 2r`. -/
theorem periodicBoundaryTable_valid :
    periodicBoundaryTable.length = 29 ∧ ∀ b ∈ periodicBoundaryTable, b.IsValid := by
  refine ⟨by rfl, fun b hb ↦ ?_⟩
  simp only [periodicBoundaryTable, List.mem_append] at hb
  rcases hb with (hb1 | hb2) | hb3
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb1
    rcases hb1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact valid_bounded_check _ (by decide) (by decide) (by decide) (by norm_num) (by decide)
        (by decide) (by decide)
  · exact genusTwoTwoCutMaps_valid.2 b hb2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb3
    rcases hb3 with rfl | rfl | rfl <;>
      exact valid_bounded_check _ (by decide) (by decide) (by decide) (by norm_num) (by decide)
        (by decide) (by decide)

/-! ### Section 3: Hirzebruch–Jung dual-graph chains, modular inverses, and tail gluing -/

/-- Multiplicity chain `a₀ > a₁ > ⋯ > a_s = 1` attached to `(λ, σ)` by the ceiling-Euclidean
recurrence `a_{i+1} = ⌈a_{i-1} / a_i⌉ * a_i - a_{i-1}` (and `[1]` when `λ = 1`). -/
def valencyChain (lam sigma : ℕ) : List ℕ :=
  if 0 < sigma ∧ sigma < lam then
    let q := (lam + sigma - 1) / sigma
    let r := q * sigma - lam
    if r = 0 then [lam, sigma] else lam :: valencyChain sigma r
  else if lam = 1 then [1] else []
termination_by sigma
decreasing_by
  have := Nat.div_mul_le_self (lam + sigma - 1) sigma
  omega

/-- For `λ = 1`, `valencyChain 1 σ = [1]`. -/
@[simp]
theorem valencyChain_one (sigma : ℕ) : valencyChain 1 sigma = [1] := by
  rw [valencyChain]
  have h : ¬ (0 < sigma ∧ sigma < 1) := by omega
  rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')]

/-- Unfolding step for `valencyChain` in the active domain `0 < σ < λ`. -/
theorem valencyChain_step {lam sigma : ℕ} (hs : 0 < sigma) (hsl : sigma < lam) :
    valencyChain lam sigma =
      let q := (lam + sigma - 1) / sigma
      let r := q * sigma - lam
      if r = 0 then [lam, sigma] else lam :: valencyChain sigma r := by
  rw [valencyChain, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hs, hsl⟩ h)]

/-- For `λ ≥ 2`, `valencyChain λ 1 = [λ, 1]`. -/
theorem valencyChain_one_right {lam : ℕ} (h : 2 ≤ lam) : valencyChain lam 1 = [lam, 1] := by
  rw [valencyChain_step (by omega) (by omega)]; simp

/-- Recursive step `valencyChain (n + 2) (n + 1) = (n + 2) :: valencyChain (n + 1) n` for `A`-type
chains. -/
theorem valencyChain_succ_self (n : ℕ) :
    valencyChain (n + 2) (n + 1) = (n + 2) :: valencyChain (n + 1) n := by
  rw [valencyChain_step (by omega) (by omega)]
  have hdiv : (n + 2 + (n + 1) - 1) / (n + 1) = 2 := by
    rw [show n + 2 + (n + 1) - 1 = 2 * (n + 1) by omega, Nat.mul_div_left 2 (by omega)]
  dsimp only; rw [hdiv]
  cases n with
  | zero => simp
  | succ k =>
    have hrem : 2 * (k + 2) - (k + 3) = k + 1 := by omega
    rw [hrem, ite_eq_right_iff.mpr (by omega)]

private lemma ceiling_step_aux {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    2 ≤ (p + q - 1) / q ∧ p ≤ ((p + q - 1) / q) * q ∧ ((p + q - 1) / q) * q - p < q := by
  have hmod : ((p + q - 1) / q) * q + (p + q - 1) % q = p + q - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (p + q - 1) q
  have hlt : (p + q - 1) % q < q := Nat.mod_lt (p + q - 1) hq
  exact ⟨(Nat.le_div_iff_mul_le hq).mpr (by omega), by omega, by omega⟩

/-- Direct bridge to `TauCeti.hjExpand` and `TauCeti.minusContinuant`: for coprime `0 < σ < λ`,
the multiplicities in `valencyChain λ σ` are precisely the suffix minus-continuants of
`TauCeti.hjExpand λ σ`. -/
theorem valencyChain_map_int_eq_minusContinuant_drop {lam sigma : ℕ}
    (hs : 0 < sigma) (hsl : sigma < lam) (hcop : Nat.Coprime lam sigma) :
    (valencyChain lam sigma).map Int.ofNat =
      (List.range ((TauCeti.hjExpand lam sigma).length + 1)).map
        (fun k ↦ TauCeti.minusContinuant ((TauCeti.hjExpand lam sigma).drop k)) := by
  induction sigma using Nat.strongRecOn generalizing lam with
  | ind sigma ih =>
    rw [valencyChain_step hs hsl, TauCeti.hjExpand_step hs hsl]; dsimp only
    obtain ⟨_, hple, hrlt⟩ := ceiling_step_aux hs hsl
    set q := (lam + sigma - 1) / sigma
    by_cases hr0 : q * sigma - lam = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h), ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h)]
      have hlam_eq : lam = q * sigma := by omega
      have hs1 : sigma = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop ⟨q, by rw [hlam_eq, mul_comm]⟩ (dvd_refl sigma)
      subst hs1; simp [hlam_eq, List.range_succ]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hr0)]
      set r := q * sigma - lam
      have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hpr : lam + r = q * sigma := by omega
      have hcop' : Nat.Coprime sigma r := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hgcd : Nat.gcd sigma r ∣ lam :=
          (Nat.dvd_add_iff_left (Nat.gcd_dvd_right sigma r)).mpr
            (hpr ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left sigma r) q)
        exact Nat.eq_one_of_dvd_coprimes hcop.symm (Nat.gcd_dvd_left sigma r) hgcd
      have hrec := ih r hrlt hrpos hrlt hcop'
      obtain ⟨b, rest, hbs⟩ :=
        List.exists_cons_of_ne_nil (TauCeti.hjExpand_ne_nil hrpos hrlt hcop')
      have hK0 : TauCeti.minusContinuant ((q : ℤ) :: TauCeti.hjExpand sigma r) = (lam : ℤ) := by
        have hK1 := TauCeti.minusContinuant_hjExpand hrpos hrlt hcop'
        have hK2 := TauCeti.minusContinuant_tail_hjExpand hrpos hrlt hcop'
        rw [hbs] at hK1 hK2 ⊢; simp only [List.tail_cons] at hK2
        rw [TauCeti.minusContinuant_cons_cons, hK1, hK2]; omega
      simp only [List.map_cons, List.length_cons, List.range_succ_eq_map, List.map_map,
        Function.comp_def, List.drop_zero, List.drop_succ_cons]
      rw [hK0, hrec, List.range_succ_eq_map]
      simp [Function.comp_def]

/-- The length of `valencyChain λ σ` equals `(TauCeti.hjExpand λ σ).length + 1`. -/
theorem valencyChain_length {lam sigma : ℕ} (hs : 0 < sigma) (hsl : sigma < lam)
    (hcop : Nat.Coprime lam sigma) :
    (valencyChain lam sigma).length = (TauCeti.hjExpand lam sigma).length + 1 := by
  simpa using congrArg List.length (valencyChain_map_int_eq_minusContinuant_drop hs hsl hcop)

/-- The `k`-th entry of `valencyChain λ σ` equals
`TauCeti.minusContinuant ((hjExpand λ σ).drop k)`. -/
theorem valencyChain_getElem_int {lam sigma k : ℕ} (hs : 0 < sigma) (hsl : sigma < lam)
    (hcop : Nat.Coprime lam sigma) (hk : k < (valencyChain lam sigma).length) :
    ((valencyChain lam sigma)[k] : ℤ) =
      TauCeti.minusContinuant ((TauCeti.hjExpand lam sigma).drop k) := by
  have hlen := valencyChain_length hs hsl hcop
  have heq := congrArg (fun l : List ℤ ↦ l[k]?)
    (valencyChain_map_int_eq_minusContinuant_drop hs hsl hcop)
  rw [List.getElem?_eq_getElem (by simpa using hk),
    List.getElem?_eq_getElem (by simp; omega)] at heq
  simp only [List.getElem_map, List.getElem_range, Option.some.injEq] at heq
  exact heq

/-- Initial, second, and terminal entries of `valencyChain λ σ` are `a₀ = λ`, `a₁ = σ`, and
`a_s = 1`. -/
theorem valencyChain_endpoints {lam sigma : ℕ} (hs : 0 < sigma) (hsl : sigma < lam)
    (hcop : Nat.Coprime lam sigma) :
    ∃ hlen : 2 ≤ (valencyChain lam sigma).length,
      (valencyChain lam sigma)[0] = lam ∧ (valencyChain lam sigma)[1] = sigma ∧
      (valencyChain lam sigma)[(valencyChain lam sigma).length - 1] = 1 := by
  have hlen_eq := valencyChain_length hs hsl hcop
  have hpos := List.length_pos_iff.mpr (TauCeti.hjExpand_ne_nil hs hsl hcop)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have h0 := valencyChain_getElem_int hs hsl hcop (k := 0) (by omega)
    rw [List.drop_zero, TauCeti.minusContinuant_hjExpand hs hsl hcop] at h0; exact_mod_cast h0
  · have h1 := valencyChain_getElem_int hs hsl hcop (k := 1) (by omega)
    rw [List.drop_one, TauCeti.minusContinuant_tail_hjExpand hs hsl hcop] at h1; exact_mod_cast h1
  · have hlast := valencyChain_getElem_int hs hsl hcop
      (k := (valencyChain lam sigma).length - 1) (by omega)
    rw [List.drop_eq_nil_iff.mpr (by omega), TauCeti.minusContinuant_nil] at hlast
    exact_mod_cast hlast

/-- The multiplicity chain `valencyChain λ σ` is strictly decreasing (`a₀ > a₁ > ⋯ > a_s = 1`). -/
theorem valencyChain_pairwise_gt {lam sigma : ℕ} (hs : 0 < sigma) (hsl : sigma < lam)
    (hcop : Nat.Coprime lam sigma) :
    (valencyChain lam sigma).Pairwise (· > ·) := by
  have htwo : ∀ x ∈ TauCeti.hjExpand lam sigma, 2 ≤ x :=
    fun x hx ↦ TauCeti.two_le_of_mem_hjExpand hs hsl hcop hx
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi_eq := valencyChain_getElem_int hs hsl hcop hi
  have hj_eq := valencyChain_getElem_int hs hsl hcop hj
  have hlen := valencyChain_length hs hsl hcop
  suffices hmono : ∀ a b : ℕ, a < b → b ≤ (TauCeti.hjExpand lam sigma).length →
      TauCeti.minusContinuant ((TauCeti.hjExpand lam sigma).drop b) <
        TauCeti.minusContinuant ((TauCeti.hjExpand lam sigma).drop a) by
    have := hmono i j hij (by omega); omega
  intro a b hab hb
  induction b with
  | zero => omega
  | succ m ih =>
    have hstep : TauCeti.minusContinuant ((TauCeti.hjExpand lam sigma).drop (m + 1)) <
        TauCeti.minusContinuant ((TauCeti.hjExpand lam sigma).drop m) := by
      rw [List.drop_eq_getElem_cons (i := m) (by omega)]
      exact TauCeti.minusContinuant_lt_cons (htwo _ (List.getElem_mem _))
        fun x hx ↦ htwo x (List.mem_of_mem_drop hx)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with ham | rfl
    · exact hstep.trans (ih ham (by omega))
    · exact hstep

/-- Exact three-term recurrence `a_{i-1} + a_{i+1} = λ_i * a_i`, where `λ_i` is the
`(i - 1)`-th entry of `TauCeti.hjExpand λ σ`. -/
theorem valencyChain_recurrence {lam sigma i : ℕ} (hs : 0 < sigma) (hsl : sigma < lam)
    (hcop : Nat.Coprime lam sigma) (hi0 : 0 < i) (hi1 : i + 1 < (valencyChain lam sigma).length) :
    ((valencyChain lam sigma)[i - 1] : ℤ) + ((valencyChain lam sigma)[i + 1] : ℤ) =
      (TauCeti.hjExpand lam sigma)[i - 1]'(by
        have := valencyChain_length hs hsl hcop; omega) *
      ((valencyChain lam sigma)[i] : ℤ) := by
  have hlen := valencyChain_length hs hsl hcop
  rw [valencyChain_getElem_int hs hsl hcop (k := i - 1) (by omega),
    valencyChain_getElem_int hs hsl hcop (k := i) (by omega),
    valencyChain_getElem_int hs hsl hcop (k := i + 1) (by omega)]
  have hd1 : (TauCeti.hjExpand lam sigma).drop (i - 1) =
      (TauCeti.hjExpand lam sigma)[i - 1]'(by omega) :: (TauCeti.hjExpand lam sigma).drop i := by
    have h := List.drop_eq_getElem_cons (l := TauCeti.hjExpand lam sigma) (i := i - 1) (by omega)
    simpa [show i - 1 + 1 = i by omega] using h
  rw [hd1, List.drop_eq_getElem_cons (by omega), TauCeti.minusContinuant_cons_cons]; ring

/-- Interior divisibility `a_i ∣ (a_{i-1} + a_{i+1})` along `valencyChain λ σ`. -/
theorem valencyChain_dvd {lam sigma i : ℕ} (hs : 0 < sigma) (hsl : sigma < lam)
    (hcop : Nat.Coprime lam sigma) (hi0 : 0 < i) (hi1 : i + 1 < (valencyChain lam sigma).length) :
    (valencyChain lam sigma)[i] ∣
      (valencyChain lam sigma)[i - 1] + (valencyChain lam sigma)[i + 1] := by
  have hrec := valencyChain_recurrence hs hsl hcop hi0 hi1
  set qz := (TauCeti.hjExpand lam sigma)[i - 1]'(by
    have := valencyChain_length hs hsl hcop; omega)
  have h2 : 2 ≤ qz := TauCeti.two_le_of_mem_hjExpand hs hsl hcop (List.getElem_mem _)
  refine ⟨qz.toNat, ?_⟩
  have hmul : (((valencyChain lam sigma)[i - 1] + (valencyChain lam sigma)[i + 1] : ℕ) : ℤ) =
      (((valencyChain lam sigma)[i] * qz.toNat : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg (by omega), mul_comm]; exact hrec
  exact_mod_cast hmul

/-- Uniqueness of the multiplicity chain: any strictly decreasing sequence starting with `λ, σ`,
ending at `1`, and satisfying `a_i ∣ (a_{i-1} + a_{i+1})` equals `valencyChain λ σ`. -/
theorem valencyChain_unique {lam sigma : ℕ} (hs : 0 < sigma) (hsl : sigma < lam)
    (hcop : Nat.Coprime lam sigma) {l : List ℕ} (hlen : 2 ≤ l.length)
    (h0 : l[0] = lam) (h1 : l[1] = sigma) (hlast : l[l.length - 1] = 1)
    (hdec : l.Pairwise (· > ·))
    (hdvd : ∀ i (hi0 : 0 < i) (hi1 : i + 1 < l.length), l[i] ∣ l[i - 1] + l[i + 1]) :
    l = valencyChain lam sigma := by
  induction l generalizing lam sigma with
  | nil => simp at hlen
  | cons a rest ih =>
    cases rest with
    | nil => simp at hlen
    | cons b tail =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
      subst h0 h1; rw [valencyChain_step hs hsl]; dsimp only
      obtain ⟨_, hple, hrlt⟩ := ceiling_step_aux hs hsl
      set q := (a + b - 1) / b
      cases tail with
      | nil =>
        have hb1 : b = 1 := by simpa using hlast
        subst hb1; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [q]) h)]
      | cons c tail' =>
        have hbc : b > c :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hdec).2).1 c List.mem_cons_self
        have hc_pos : 0 < c := by
          have hge1 : 1 ≤ c := by
            rcases Nat.lt_or_eq_of_le (show 2 ≤ (a :: b :: c :: tail').length - 1 by simp) with
              hgt | heq
            · have := List.pairwise_iff_getElem.mp hdec 2 ((a :: b :: c :: tail').length - 1)
                (by simp) (by simp) hgt
              simp only [List.getElem_cons_succ, List.getElem_cons_zero, hlast] at this; omega
            · have hlen' : (a :: b :: c :: tail').length - 1 = tail'.length + 2 := by simp
              have htnil : tail' = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst htnil; simp at hlast; omega
          omega
        have hdvd1 : b ∣ a + c := by
          have h := hdvd 1 (by omega) (by simp)
          simpa only [Nat.sub_self, List.getElem_cons_zero, List.getElem_cons_succ] using h
        obtain ⟨k, hk⟩ := hdvd1
        have h2 : a + b - 1 = b * k + (b - 1 - c) := by omega
        have hqk : q = k := by
          change (a + b - 1) / b = k
          rw [h2, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega), add_zero]
        have hc_eq : c = q * b - a := by rw [hqk, mul_comm]; omega
        have hr_ne : q * b - a ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr_ne)]
        have hpr : a + (q * b - a) = q * b := by omega
        have hcop' : Nat.Coprime b (q * b - a) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hgcd : Nat.gcd b (q * b - a) ∣ a :=
            (Nat.dvd_add_iff_left (Nat.gcd_dvd_right b (q * b - a))).mpr
              (by rw [hpr]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left b (q * b - a)) q)
          exact Nat.eq_one_of_dvd_coprimes hcop.symm (Nat.gcd_dvd_left b (q * b - a)) hgcd
        rw [ih (lam := b) (sigma := q * b - a) (by omega) (by omega) hcop'
          (by simp) (by simp) (by simp [hc_eq]) (by simpa using hlast)
          (List.pairwise_cons.mp hdec).2
          (fun i hi0 hi1 ↦ by
            have h := hdvd (i + 1) (by omega) (by simpa using hi1)
            rcases i with _ | j
            · omega
            · simpa using h)]

/-- Linear Hirzebruch–Jung plumbing graph attached to `(λ, σ)` with vertex weights given by the
negated entries of `TauCeti.hjExpand λ σ`. -/
def valencyPlumbing (lam sigma : ℕ) :
    TauCeti.PlumbingGraph (Fin (TauCeti.hjExpand lam sigma).length) :=
  TauCeti.linearPlumbing fun i ↦ -(TauCeti.hjExpand lam sigma)[i]

/-- Every valency Hirzebruch–Jung tail plumbing is negative definite. -/
theorem valencyPlumbing_isNegativeDefinite {lam sigma : ℕ} (hs : 0 < sigma) (hsl : sigma < lam)
    (hcop : Nat.Coprime lam sigma) :
    (valencyPlumbing lam sigma).IsNegativeDefinite := by
  refine TauCeti.linearPlumbing_isNegativeDefinite fun i ↦ ?_
  have h2 := TauCeti.two_le_of_mem_hjExpand hs hsl hcop (List.getElem_mem i.isLt)
  change -(TauCeti.hjExpand lam sigma)[i.val] ≤ -2; omega

/-- The negated intersection matrix of `valencyPlumbing λ σ` has determinant `λ`, and its
Hirzebruch–Jung continued fraction equals `λ / σ`. -/
theorem det_neg_valencyPlumbing {lam sigma : ℕ} (hs : 0 < sigma) (hsl : sigma < lam)
    (hcop : Nat.Coprime lam sigma) :
    (-(valencyPlumbing lam sigma).intersectionMatrix).det = (lam : ℤ) ∧
    TauCeti.hjFraction (TauCeti.hjExpand lam sigma) = (lam : ℚ) / (sigma : ℚ) := by
  refine ⟨?_, TauCeti.hjFraction_hjExpand hs hsl hcop⟩
  rw [valencyPlumbing, TauCeti.det_neg_linearPlumbing_intersectionMatrix]
  have hofFn : List.ofFn (fun i : Fin (TauCeti.hjExpand lam sigma).length ↦
      -(-(TauCeti.hjExpand lam sigma)[i])) = TauCeti.hjExpand lam sigma := by
    simp only [neg_neg]; exact List.ofFn_getElem
  rw [hofFn, TauCeti.minusContinuant_hjExpand hs hsl hcop]

/-- Scaled multiplicity chain `(m a₀, m a₁, …, m a_s)` of `(λ, σ)` with orbit size `m = n / λ`. -/
def scaledChain (m lam sigma : ℕ) : List ℕ := (valencyChain lam sigma).map (m * ·)

/-- Evaluation of `scaledChain`. -/
@[simp]
theorem scaledChain_apply (m lam sigma : ℕ) :
    scaledChain m lam sigma = (valencyChain lam sigma).map (m * ·) := by rfl

/-- Modular inverse `δ ∈ {0, …, λ - 1}` of `σ` modulo `λ` (and `0` when `λ ≤ 1`). -/
def valencyDelta (lam sigma : ℕ) : ℕ :=
  if lam ≤ 1 then 0 else ((Nat.gcdA sigma lam) % (lam : ℤ)).toNat

/-- When `λ ≤ 1`, `valencyDelta λ σ = 0`. -/
@[simp]
theorem valencyDelta_of_le_one {lam : ℕ} (h : lam ≤ 1) (sigma : ℕ) :
    valencyDelta lam sigma = 0 := by
  rw [valencyDelta, ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

/-- For every `λ ≥ 1`, `valencyDelta λ σ < λ`. -/
theorem valencyDelta_lt {lam : ℕ} (hlam : 1 ≤ lam) (sigma : ℕ) :
    valencyDelta lam sigma < lam := by
  rw [valencyDelta]
  split_ifs with h1
  · omega
  · have hlt := Int.emod_lt_of_pos (Nat.gcdA sigma lam) (show (0 : ℤ) < lam by omega)
    have hnn := Int.emod_nonneg (Nat.gcdA sigma lam) (show (lam : ℤ) ≠ 0 by omega)
    omega

/-- For `λ ≥ 2` and `Nat.Coprime σ λ`, `σ * valencyDelta λ σ ≡ 1 [MOD λ]`. -/
theorem valencyDelta_mul_modEq {lam sigma : ℕ} (hlam : 2 ≤ lam) (hcop : Nat.Coprime sigma lam) :
    sigma * valencyDelta lam sigma ≡ 1 [MOD lam] := by
  rw [valencyDelta, ite_eq_right_iff.mpr (by omega)]
  have hnn := Int.emod_nonneg (Nat.gcdA sigma lam) (show (lam : ℤ) ≠ 0 by omega)
  have hbez : (1 : ℤ) = (sigma : ℤ) * Nat.gcdA sigma lam + (lam : ℤ) * Nat.gcdB sigma lam := by
    have h := Nat.gcd_eq_gcd_ab sigma lam
    rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h
  rw [← Int.natCast_modEq_iff]; push_cast; rw [Int.toNat_of_nonneg hnn]
  exact (Int.ModEq.mul_left _ (Int.mod_modEq _ _)).trans
    (Int.modEq_iff_dvd.mpr ⟨Nat.gcdB sigma lam, by linarith⟩)

/-- Existence and uniqueness of `δ < λ` satisfying `σ * δ ≡ 1 [MOD λ]` for coprime `σ, λ` with
`λ ≥ 2`. -/
theorem valencyDelta_unique {lam sigma : ℕ} (hlam : 2 ≤ lam) (hcop : Nat.Coprime sigma lam) :
    ∃! d : ℕ, d < lam ∧ sigma * d ≡ 1 [MOD lam] := by
  refine ⟨valencyDelta lam sigma,
    ⟨valencyDelta_lt (by omega) sigma, valencyDelta_mul_modEq hlam hcop⟩, ?_⟩
  rintro d ⟨hdlt, hdmod⟩
  have h2 := Nat.ModEq.cancel_left_of_coprime hcop.symm
    (hdmod.trans (valencyDelta_mul_modEq hlam hcop).symm)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt (valencyDelta_lt (by omega) sigma)] at h2
  exact h2

/-- Characterization of `valencyDelta λ σ` by its modular inverse congruence. -/
theorem valencyDelta_eq_of_modEq {lam sigma d : ℕ} (hlam : 2 ≤ lam)
    (hcop : Nat.Coprime sigma lam) (hd : d < lam) (hmod : sigma * d ≡ 1 [MOD lam]) :
    valencyDelta lam sigma = d := by
  obtain ⟨_, _, huniq⟩ := valencyDelta_unique hlam hcop
  exact (huniq _ ⟨valencyDelta_lt (by omega) sigma, valencyDelta_mul_modEq hlam hcop⟩).trans
    (huniq d ⟨hd, hmod⟩).symm

/-- Counterexample showing that the strict upper bound `0 ≤ δ < λ - 1` admits no modular inverse
at `(λ, σ) = (2, 1)`, `(3, 2)`, or `(λ, λ - 1)` for any `λ ≥ 2`, whereas the sharp bound
`0 ≤ δ < λ` has the unique solution `δ = λ - 1`. -/
theorem printed_delta_bound_counterexample :
    (¬ ∃ d : ℕ, d < 2 - 1 ∧ 1 * d ≡ 1 [MOD 2]) ∧
    (¬ ∃ d : ℕ, d < 3 - 1 ∧ 2 * d ≡ 1 [MOD 3]) ∧
    (∀ lam : ℕ, 2 ≤ lam →
      Nat.Coprime (lam - 1) lam ∧
      (¬ ∃ d : ℕ, d < lam - 1 ∧ (lam - 1) * d ≡ 1 [MOD lam]) ∧
      valencyDelta lam (lam - 1) = lam - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨d, hd, hmod⟩
    have hd0 : d = 0 := by omega
    subst hd0; revert hmod; decide
  · rintro ⟨d, hd, hmod⟩; interval_cases d <;> revert hmod <;> decide
  · intro lam hlam
    have hcop : Nat.Coprime (lam - 1) lam := by
      rw [show lam = (lam - 1) + 1 by omega]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hsol : (lam - 1) * (lam - 1) ≡ 1 [MOD lam] := by
      rw [← Int.natCast_modEq_iff]; push_cast [Nat.cast_sub (by omega : 1 ≤ lam)]
      exact Int.modEq_iff_dvd.mpr ⟨-(lam : ℤ) + 2, by ring⟩
    refine ⟨hcop, ?_, valencyDelta_eq_of_modEq hlam hcop (by omega) hsol⟩
    rintro ⟨d, hd, hmod⟩
    obtain ⟨_, _, huniq⟩ := valencyDelta_unique hlam hcop
    have h1 := huniq d ⟨by omega, hmod⟩
    have h2 := huniq (lam - 1) ⟨by omega, hsol⟩
    omega

/-- Non-amphidrome gluing parameter `K = -s - δ⁽¹⁾ / λ⁽¹⁾ - δ⁽²⁾ / λ⁽²⁾`. -/
def nonAmphidromeK (s : ℚ) (lam₁ sigma₁ lam₂ sigma₂ : ℕ) : ℚ :=
  -s - (valencyDelta lam₁ sigma₁ : ℚ) / (lam₁ : ℚ) -
    (valencyDelta lam₂ sigma₂ : ℚ) / (lam₂ : ℚ)

/-- Evaluation of `nonAmphidromeK`. -/
@[simp]
theorem nonAmphidromeK_apply (s : ℚ) (lam₁ sigma₁ lam₂ sigma₂ : ℕ) :
    nonAmphidromeK s lam₁ sigma₁ lam₂ sigma₂ =
      -s - (valencyDelta lam₁ sigma₁ : ℚ) / (lam₁ : ℚ) -
        (valencyDelta lam₂ sigma₂ : ℚ) / (lam₂ : ℚ) := by rfl

private lemma valencyDelta_div_lt_one {lam : ℕ} (hlam : 1 ≤ lam) (sigma : ℕ) :
    (valencyDelta lam sigma : ℚ) / (lam : ℚ) < 1 := by
  rw [div_lt_one (by exact_mod_cast hlam : (0 : ℚ) < (lam : ℚ))]
  exact_mod_cast valencyDelta_lt hlam sigma

/-- For any negative screw number `s < 0` and `λ₁, λ₂ ≥ 1`, an integral non-amphidrome gluing
parameter satisfies `-1 ≤ K`. -/
theorem neg_one_le_nonAmphidromeK {s : ℚ} {lam₁ sigma₁ lam₂ sigma₂ : ℕ} {K : ℤ}
    (hs : s < 0) (h1 : 1 ≤ lam₁) (h2 : 1 ≤ lam₂)
    (hK : (K : ℚ) = nonAmphidromeK s lam₁ sigma₁ lam₂ sigma₂) : -1 ≤ K := by
  have hd1 := valencyDelta_div_lt_one h1 sigma₁
  have hd2 := valencyDelta_div_lt_one h2 sigma₂
  rw [nonAmphidromeK_apply] at hK
  have hgt_int : (-2 : ℤ) < K := by exact_mod_cast (show (-2 : ℚ) < (K : ℚ) by linarith)
  omega

/-- Glued multiplicity tail in the non-amphidrome `K ≥ 1` regime. -/
def nonAmphidromeGluedTailPos (m lam₁ sigma₁ lam₂ sigma₂ K : ℕ) : List ℕ :=
  scaledChain m lam₁ sigma₁ ++ List.replicate (K - 1) m ++ (scaledChain m lam₂ sigma₂).reverse

/-- Glued multiplicity tail in the non-amphidrome `K = 0` regime. -/
def nonAmphidromeGluedTailZero (m lam₁ sigma₁ lam₂ sigma₂ : ℕ) : List ℕ :=
  (scaledChain m lam₁ sigma₁).dropLast ++ [m] ++ (scaledChain m lam₂ sigma₂).dropLast.reverse

/-- Glued multiplicity tail in the non-amphidrome `K = -1` regime at matching indices `u₀, v₀`. -/
def nonAmphidromeGluedTailNegOne (m lam₁ sigma₁ lam₂ sigma₂ u₀ v₀ : ℕ) : List ℕ :=
  (scaledChain m lam₁ sigma₁).take (u₀ + 1) ++ ((scaledChain m lam₂ sigma₂).take v₀).reverse

/-- Matching condition for non-amphidrome `K = -1` gluing: `0 < u₀ < u`, `0 < v₀ < v`,
`a_{u₀} = b_{v₀}`, and `(a_{u₀ - 1} + b_{v₀ - 1}) / a_{u₀}` is an integer greater than `1`. -/
def IsValidNegOneGlue (lam₁ sigma₁ lam₂ sigma₂ u₀ v₀ : ℕ) : Prop :=
  let a := valencyChain lam₁ sigma₁
  let b := valencyChain lam₂ sigma₂
  ∃ (hu0 : 0 < u₀) (hu : u₀ + 1 < a.length) (hv0 : 0 < v₀) (hv : v₀ + 1 < b.length),
    a[u₀] = b[v₀] ∧ a[u₀] ∣ (a[u₀ - 1] + b[v₀ - 1]) ∧ 1 < (a[u₀ - 1] + b[v₀ - 1]) / a[u₀]

/-- Concrete realization of the non-amphidrome `K = -1` gluing regime: two `(3, 2)` chains with
`s = -1/3` satisfy `K = -1` and glue at `u₀ = v₀ = 1` into `[3, 2, 3]`. -/
theorem nonAmphidrome_negOne_example :
    nonAmphidromeK (-1 / 3) 3 2 3 2 = (-1 : ℤ) ∧
    IsValidNegOneGlue 3 2 3 2 1 1 ∧
    nonAmphidromeGluedTailNegOne 1 3 2 3 2 1 1 = [3, 2, 3] := by
  have hd32 : valencyDelta 3 2 = 2 :=
    valencyDelta_eq_of_modEq (by decide) (by decide) (by decide) (by decide)
  have hc32 : valencyChain 3 2 = [3, 2, 1] := by
    rw [valencyChain_succ_self 1, valencyChain_succ_self 0, valencyChain_one]
  refine ⟨by norm_num [nonAmphidromeK_apply, hd32], ?_,
    by simp [nonAmphidromeGluedTailNegOne, hc32]⟩
  refine ⟨by decide, by rw [hc32]; decide, by decide, by rw [hc32]; decide, ?_, ?_, ?_⟩ <;>
    simp [hc32]

/-- Amphidrome gluing parameter `K = -s / 2 - δ / λ`. -/
def amphidromeK (s : ℚ) (lam sigma : ℕ) : ℚ :=
  -s / 2 - (valencyDelta lam sigma : ℚ) / (lam : ℚ)

/-- Evaluation of `amphidromeK`. -/
@[simp]
theorem amphidromeK_apply (s : ℚ) (lam sigma : ℕ) :
    amphidromeK s lam sigma = -s / 2 - (valencyDelta lam sigma : ℚ) / (lam : ℚ) := by rfl

/-- For any negative screw number `s < 0` and `λ ≥ 1`, an integral amphidrome gluing parameter is
non-negative (`0 ≤ K`). -/
theorem zero_le_amphidromeK {s : ℚ} {lam sigma : ℕ} {K : ℤ}
    (hs : s < 0) (hlam : 1 ≤ lam) (hK : (K : ℚ) = amphidromeK s lam sigma) : 0 ≤ K := by
  have hd := valencyDelta_div_lt_one hlam sigma
  rw [amphidromeK_apply] at hK
  have hgt_int : (-1 : ℤ) < K := by exact_mod_cast (show (-1 : ℚ) < (K : ℚ) by linarith)
  omega

/-- Glued `D`-type multiplicity sequence `(2m a₀, …, 2m a_u, 2m, …, 2m, m, m)` for an amphidrome
cut curve. -/
def amphidromeGluedTail (m lam sigma K : ℕ) : List ℕ :=
  scaledChain (2 * m) lam sigma ++ List.replicate K (2 * m) ++ [m, m]

/-- Evaluation of `amphidromeGluedTail`. -/
@[simp]
theorem amphidromeGluedTail_apply (m lam sigma K : ℕ) :
    amphidromeGluedTail m lam sigma K =
      scaledChain (2 * m) lam sigma ++ List.replicate K (2 * m) ++ [m, m] := by rfl

/-- Total node count of an amphidrome `D`-type glued tail. -/
theorem amphidromeGluedTail_length (m lam sigma K : ℕ) :
    (amphidromeGluedTail m lam sigma K).length = (valencyChain lam sigma).length + K + 2 := by
  simp [amphidromeGluedTail_apply]; omega

/-- For coprime `0 < σ < λ` with Hirzebruch–Jung expansion length `u`, the amphidrome `D`-type
tail excluding the central node `2m a₀` has exactly `u + K + 2` spheres. -/
theorem amphidromeGluedTail_tail_length {lam sigma : ℕ} (hs : 0 < sigma) (hsl : sigma < lam)
    (hcop : Nat.Coprime lam sigma) (m K : ℕ) :
    (amphidromeGluedTail m lam sigma K).tail.length =
      (TauCeti.hjExpand lam sigma).length + K + 2 := by
  rw [List.length_tail, amphidromeGluedTail_length, valencyChain_length hs hsl hcop]; omega

private lemma vc_2_1 : valencyChain 2 1 = [2, 1] := valencyChain_one_right (by decide)
private lemma vc_3_1 : valencyChain 3 1 = [3, 1] := valencyChain_one_right (by decide)
private lemma vc_4_1 : valencyChain 4 1 = [4, 1] := valencyChain_one_right (by decide)
private lemma vc_5_1 : valencyChain 5 1 = [5, 1] := valencyChain_one_right (by decide)
private lemma vc_6_1 : valencyChain 6 1 = [6, 1] := valencyChain_one_right (by decide)
private lemma vc_3_2 : valencyChain 3 2 = [3, 2, 1] := by
  rw [valencyChain_succ_self 1, vc_2_1]
private lemma vc_4_3 : valencyChain 4 3 = [4, 3, 2, 1] := by
  rw [valencyChain_succ_self 2, vc_3_2]
private lemma vc_6_5 : valencyChain 6 5 = [6, 5, 4, 3, 2, 1] := by
  rw [valencyChain_succ_self 4, valencyChain_succ_self 3, vc_4_3]
private lemma vc_5_3 : valencyChain 5 3 = [5, 3, 1] := by
  rw [valencyChain_step (by decide) (by decide)]; simp [vc_3_1]
private lemma vc_10_3 : valencyChain 10 3 = [10, 3, 2, 1] := by
  rw [valencyChain_step (by decide) (by decide)]; simp [vc_3_2]
private lemma vc_10_9 : valencyChain 10 9 = [10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  rw [valencyChain_succ_self 8, valencyChain_succ_self 7, valencyChain_succ_self 6,
    valencyChain_succ_self 5, vc_6_5]

/-- Verification of the superconformal dual-graph multiplicity chains (weighted graphs 2b and 3a):
`5/6 + 2/3 + 1/2` (`n = 12`), `3/4 + 3/4 + 1/2` (`n = 8`), `1/6 + 1/3 + 1/2` (`n = 12`),
`3/4 + 3/4 + (1/2)` (`n = 4`), and `5/6 + 1/2 + (2/3)` (`n = 6`). -/
theorem scft_dual_graph_chains :
    (scaledChain 2 6 5 = [12, 10, 8, 6, 4, 2] ∧ scaledChain 4 3 2 = [12, 8, 4] ∧
      scaledChain 6 2 1 = [12, 6] ∧ amphidromeGluedTail 1 6 5 0 = [12, 10, 8, 6, 4, 2, 1, 1]) ∧
    (scaledChain 2 4 3 = [8, 6, 4, 2] ∧ scaledChain 4 2 1 = [8, 4] ∧
      amphidromeGluedTail 1 4 3 0 = [8, 6, 4, 2, 1, 1]) ∧
    (scaledChain 4 3 1 = [12, 4] ∧ scaledChain 6 2 1 = [12, 6] ∧
      amphidromeGluedTail 1 6 1 0 = [12, 2, 1, 1]) ∧
    (scaledChain 1 4 3 = [4, 3, 2, 1] ∧ amphidromeGluedTail 1 2 1 0 = [4, 2, 1, 1]) ∧
    (scaledChain 1 6 5 = [6, 5, 4, 3, 2, 1] ∧ scaledChain 3 2 1 = [6, 3] ∧
      amphidromeGluedTail 1 3 2 0 = [6, 4, 2, 1, 1]) := by
  simp [vc_2_1, vc_3_1, vc_3_2, vc_4_3, vc_6_1, vc_6_5]

/-- Verification of the non-abelian IR-free and abelian dual-graph chains (weighted graphs 3a,
4a, 5e, and 5c) for general linking parameters `K ≥ 1`. -/
theorem irfree_and_abelian_dual_graph_chains (K : ℕ) (hK : 1 ≤ K) :
    (scaledChain 1 4 1 = [4, 1] ∧
      amphidromeGluedTail 1 2 1 K = 4 :: List.replicate (K + 1) 2 ++ [1, 1]) ∧
    (scaledChain 1 6 1 = [6, 1] ∧ scaledChain 3 2 1 = [6, 3] ∧
      amphidromeGluedTail 1 3 1 K = 6 :: List.replicate (K + 1) 2 ++ [1, 1]) ∧
    (scaledChain 1 4 3 = [4, 3, 2, 1] ∧ scaledChain 1 4 1 = [4, 1] ∧
      amphidromeGluedTail 2 1 1 K = 4 :: List.replicate K 4 ++ [2, 2]) ∧
    (scaledChain 1 2 1 = [2, 1] ∧
      amphidromeGluedTail 1 1 1 K = 2 :: List.replicate K 2 ++ [1, 1]) ∧
    (scaledChain 1 3 2 = [3, 2, 1] ∧ scaledChain 1 3 1 = [3, 1] ∧
      nonAmphidromeGluedTailPos 3 1 1 1 1 K = List.replicate (K + 1) 3) ∧
    (nonAmphidromeGluedTailPos 1 2 1 2 1 K = 2 :: List.replicate (K + 1) 1 ++ [2] ∧
      nonAmphidromeGluedTailPos 2 1 1 1 1 K = List.replicate (K + 1) 2) := by
  have hrep : ∀ a : ℕ, [a] ++ List.replicate (K - 1) a ++ [a] = List.replicate (K + 1) a := by
    intro a
    rw [List.singleton_append, ← List.replicate_succ, show K - 1 + 1 = K by omega,
      List.replicate_succ']
  refine ⟨⟨by simp [vc_4_1], by simp [vc_2_1, List.replicate_succ]⟩,
    ⟨by simp [vc_6_1], by simp [vc_2_1], by simp [vc_3_1, List.replicate_succ]⟩,
    ⟨by simp [vc_4_3], by simp [vc_4_1], by simp⟩,
    ⟨by simp [vc_2_1], by simp⟩,
    ⟨by simp [vc_3_2], by simp [vc_3_1], ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [nonAmphidromeGluedTailPos] using hrep 3
  · simp only [nonAmphidromeGluedTailPos, scaledChain_apply, vc_2_1, List.map_cons, List.map_nil,
      one_mul, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    congr 1
    calc
      1 :: (List.replicate (K - 1) 1 ++ [1, 2])
          = (1 :: List.replicate (K - 1) 1 ++ [1]) ++ [2] := by simp
      _ = List.replicate (K + 1) 1 ++ [2] := by
          rw [← List.replicate_succ, show K - 1 + 1 = K by omega, ← List.replicate_succ']
  · simpa [nonAmphidromeGluedTailPos] using hrep 2

/-- Dual-graph chains of the four excluded genus-two periodic maps (showing the scaled tails of
the distinguished valency pairs `3/5`, `1/5`, `1/3`, and `1/3`). -/
theorem badGenusTwoSCFTMaps_chains :
    (scaledChain 1 10 9 = [10, 9, 8, 7, 6, 5, 4, 3, 2, 1] ∧
      scaledChain 2 5 3 = [10, 6, 2] ∧ scaledChain 5 2 1 = [10, 5]) ∧
    (scaledChain 1 10 3 = [10, 3, 2, 1] ∧
      scaledChain 2 5 1 = [10, 2] ∧ scaledChain 5 2 1 = [10, 5]) ∧
    (scaledChain 1 6 5 = [6, 5, 4, 3, 2, 1] ∧ scaledChain 2 3 1 = [6, 2]) ∧
    (scaledChain 2 3 2 = [6, 4, 2] ∧ scaledChain 2 3 1 = [6, 2] ∧
      scaledChain 3 2 1 = [6, 3]) := by
  simp [vc_2_1, vc_3_1, vc_3_2, vc_5_1, vc_5_3, vc_6_5, vc_10_3, vc_10_9]

/-! ### Section 4: Rational-surface Lefschetz fibration constraint (`∑ d_x = 20`) -/

/-- The two elementary singular fiber types in a generic genus-two Lefschetz fibration:
`I₁` (non-separating vanishing cycle) and `Ĩ₁` (separating vanishing cycle). -/
inductive ElementaryFiberType where
  /-- Non-separating nodal degeneration `I₁`. -/
  | I1
  /-- Separating nodal degeneration `Ĩ₁`. -/
  | I1Tilde
  deriving DecidableEq, Repr

/-- Topological invariants `(d_x, δ_x)` of a singular fiber in a genus-two fibration. -/
structure SingularFiberInvariants where
  /-- Holomorphic discriminant degree `d_x`. -/
  dx : ℕ
  /-- Topological Euler number contribution `δ_x`. -/
  deltax : ℕ
  deriving DecidableEq, Repr

/-- Topological invariants `(d_x, δ_x)` of `I₁` (`(1, 1)`) and `Ĩ₁` (`(2, 1)`). -/
def ElementaryFiberType.invariants : ElementaryFiberType → SingularFiberInvariants
  | .I1 => ⟨1, 1⟩
  | .I1Tilde => ⟨2, 1⟩

/-- Invariants of `I₁`. -/
@[simp]
theorem ElementaryFiberType.invariants_I1 : ElementaryFiberType.I1.invariants = ⟨1, 1⟩ := by rfl

/-- Invariants of `Ĩ₁`. -/
@[simp]
theorem ElementaryFiberType.invariants_I1Tilde :
    ElementaryFiberType.I1Tilde.invariants = ⟨2, 1⟩ := by rfl

/-- Total discriminant invariant `∑ d_x` for `n` fibers of type `I₁` and `m` of type `Ĩ₁`. -/
def totalDx (n m : ℕ) : ℕ :=
  n * ElementaryFiberType.I1.invariants.dx + m * ElementaryFiberType.I1Tilde.invariants.dx

/-- Total topological Euler invariant `∑ δ_x` for `n` fibers of type `I₁` and `m` of type `Ĩ₁`. -/
def totalDeltax (n m : ℕ) : ℕ :=
  n * ElementaryFiberType.I1.invariants.deltax + m * ElementaryFiberType.I1Tilde.invariants.deltax

/-- Evaluation of `totalDx`: `totalDx n m = n + 2m`. -/
@[simp]
theorem totalDx_apply (n m : ℕ) : totalDx n m = n + 2 * m := by simp [totalDx, mul_comm]

/-- Evaluation of `totalDeltax`: `totalDeltax n m = n + m`. -/
@[simp]
theorem totalDeltax_apply (n m : ℕ) : totalDeltax n m = n + m := by simp [totalDeltax]

/-- The difference `∑ d_x - ∑ δ_x` counts the number `m` of separating `Ĩ₁` singularities. -/
theorem totalDx_sub_totalDeltax (n m : ℕ) : totalDx n m - totalDeltax n m = m := by simp; omega

/-- Rational-surface total-space constraint `∑ d_x = 20` for a genus-two Lefschetz fibration. -/
def SatisfiesRationalSurfaceConstraint (n m : ℕ) : Prop := totalDx n m = 20

/-- Characterization of the rational-surface constraint: `n + 2m = 20` iff `m ≤ 10` and
`n = 20 - 2m`. -/
@[simp]
theorem satisfiesRationalSurfaceConstraint_iff (n m : ℕ) :
    SatisfiesRationalSurfaceConstraint n m ↔ m ≤ 10 ∧ n = 20 - 2 * m := by
  rw [SatisfiesRationalSurfaceConstraint, totalDx_apply]; omega

/-- Explicit list of all eleven admissible `(I₁, Ĩ₁)` multiplicity pairs `(n, m)` satisfying
`n + 2m = 20`. -/
def rationalSurfacePairs : List (ℕ × ℕ) :=
  (List.range 11).map fun m ↦ (20 - 2 * m, m)

/-- Exact classification of the eleven rational-surface `(I₁, Ĩ₁)` pairs, including `(20, 0)`,
`(18, 1)`, and `(16, 2)`. -/
theorem rationalSurfacePairs_classification :
    rationalSurfacePairs.length = 11 ∧
    rationalSurfacePairs.Nodup ∧
    (∀ n m : ℕ, (n, m) ∈ rationalSurfacePairs ↔ SatisfiesRationalSurfaceConstraint n m) ∧
    (SatisfiesRationalSurfaceConstraint 20 0 ∧
      SatisfiesRationalSurfaceConstraint 18 1 ∧
      SatisfiesRationalSurfaceConstraint 16 2) := by
  refine ⟨by rfl, ?_, fun n m ↦ ?_, by simp⟩
  · rw [show rationalSurfacePairs = (List.range 11).map fun m ↦ (20 - 2 * m, m) by rfl]; decide
  simp only [rationalSurfacePairs, List.mem_map, List.mem_range, Prod.mk.injEq,
    satisfiesRationalSurfaceConstraint_iff]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩; omega
  · rintro ⟨hm, rfl⟩; exact ⟨m, by omega, rfl, rfl⟩

/-- Counterexample showing that the printed constraint `∑ d_x = 2` fails on `(20, 0)`, `(18, 1)`,
`(16, 2)`, and every rational-surface pair, while `∑ d_x = 20` holds on all of them (and
`∑ d_x = 2` admits only `(2, 0)` and `(0, 1)`). -/
theorem printed_rational_surface_sum_counterexample :
    (totalDx 20 0 ≠ 2 ∧ totalDx 18 1 ≠ 2 ∧ totalDx 16 2 ≠ 2) ∧
    (∀ n m : ℕ, SatisfiesRationalSurfaceConstraint n m → totalDx n m ≠ 2) ∧
    (∀ n m : ℕ, totalDx n m = 2 ↔ (n = 2 ∧ m = 0) ∨ (n = 0 ∧ m = 1)) := by
  refine ⟨by simp, fun n m h ↦ ?_, fun n m ↦ ?_⟩
  · rw [SatisfiesRationalSurfaceConstraint] at h; omega
  · simp only [totalDx_apply]; omega

end Papers.arxiv_2311_15986
