module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Naryshkin, Andrea Vaccaro,
   "Hyperfiniteness and Borel asymptotic dimension of boundary actions of hyperbolic groups",
   arXiv:2306.02056, https://arxiv.org/abs/2306.02056, DOI:
   https://doi.org/10.1007/s00208-024-03075-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricHyperbolic.WordHyperbolic
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.CombGeodesicRay
public import PaperLib.SetTheory.Descriptive.AsymptoticDimension
public import PaperLib.Topology.MetricSpace.GromovBoundary.Borel

import PaperLib.SetTheory.Descriptive.BorelGraph

/-!
# Shared Definitions and Carrier Bridges for Boundary Actions of Hyperbolic Groups

This module establishes the shared definitions and canonical-carrier bridges for Petr Naryshkin and
Andrea Vaccaro, *Hyperfiniteness and Borel asymptotic dimension of boundary actions of hyperbolic
groups* (`arXiv:2306.02056`), working inside `namespace Papers.«arxiv-2306.02056»` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Finite symmetric generating sets and Cayley graphs**: `IsFinSymmGen` (not requiring `1 ∈ S`,
   accommodating reduced generating sets such as `{a, b, a⁻¹, b⁻¹}` on `FreeGroup (Fin 2)` while
   identifying `(SimpleGraph.mulCayley S)` with `Group.IsFiniteSymmGenSet (insert 1 S)`), exact
   equality of Cayley graph distance and word metric, local finiteness, and closed-ball finiteness.
2. **Real $\delta$-hyperbolic graphs and visual rays**: `IsGraphDeltaHyperbolic`, bridges to
   `SimpleGraph.IsRipsHyperbolicWith` and `TauCeti.IsWordHyperbolicGroup`, asymptoticity of
   combinatorial geodesic rays (`IsAsymptoticRay`), `VisualBoundary`, `visualCGRSet`, and edge-type
   maps (`rayType`, `rayOfType`) between `1`-based Cayley paths and `ℕ → S`.
3. **Schreier Borel graphs and Borel asymptotic dimension**: `schreierGraph`, equality of
   connected components with `MulAction.orbitRel`, degree and ball-cardinality bounds, the
   `ℕ∞`-valued `borelAsymptoticDim` and `actionBorelAsymptoticDim`, open-ball vs closed-ball
   characterization, and generating-set invariance (`actionBorelAsymptoticDim_eq_of_isFinSymmGen`).

## Main declarations

- `Papers.«arxiv-2306.02056».IsFinSymmGen`
- `Papers.«arxiv-2306.02056».IsGraphDeltaHyperbolic`
- `Papers.«arxiv-2306.02056».IsAsymptoticRay`, `Papers.«arxiv-2306.02056».VisualBoundary`,
  `Papers.«arxiv-2306.02056».visualCGRSet`
- `Papers.«arxiv-2306.02056».rayType`, `Papers.«arxiv-2306.02056».rayOfType`
- `Papers.«arxiv-2306.02056».schreierGraph`, `Papers.«arxiv-2306.02056».borelAsymptoticDim`,
  `Papers.«arxiv-2306.02056».actionBorelAsymptoticDim`,
  `Papers.«arxiv-2306.02056».actionBorelAsymptoticDim_eq_of_isFinSymmGen`

## Source correspondence

Corresponds to `main.tex`:
- Section 2 preliminaries (lines 213–247): `IsFinSymmGen`, `IsGraphDeltaHyperbolic`,
  `IsAsymptoticRay`, `VisualBoundary`, `visualCGRSet`.
- Section 3 ray types (lines 341–345): `rayType`, `rayOfType`.
- Section 4 preliminaries and `\label{def:Basdim}` (lines 423–494): `schreierGraph`,
  `borelAsymptoticDim`, `actionBorelAsymptoticDim`,
  `actionBorelAsymptoticDim_eq_of_isFinSymmGen`.

-/

public section

open Descriptive Filter Function MeasureTheory Set SimpleGraph Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2306_02056

/-! ### 1. Finite Symmetric Generating Sets and Cayley Graphs -/

section CayleyGraph

variable {G : Type*} [Group G]

/-- A subset `S ⊆ G` is a finite symmetric generating set if `S` is finite, symmetric (`S⁻¹ = S`),
and generates `G` as a subgroup (`Subgroup.closure S = ⊤`), without requiring `1 ∈ S`. -/
def IsFinSymmGen (S : Set G) : Prop :=
  S.Finite ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤

lemma isFinSymmGen_def (S : Set G) :
    IsFinSymmGen S = (S.Finite ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤) := by rfl

@[simp, grind =]
lemma isFinSymmGen_iff {S : Set G} :
    IsFinSymmGen S ↔ S.Finite ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤ := by rfl

lemma IsFinSymmGen.finite {S : Set G} (hS : IsFinSymmGen S) : S.Finite := hS.1

lemma IsFinSymmGen.inv_eq_self {S : Set G} (hS : IsFinSymmGen S) : S⁻¹ = S := hS.2.1

lemma IsFinSymmGen.closure_eq_top {S : Set G} (hS : IsFinSymmGen S) :
    Subgroup.closure S = ⊤ := hS.2.2

/-- Inserting `1` into `IsFinSymmGen S` yields `Group.IsFiniteSymmGenSet (insert 1 S)`. -/
lemma IsFinSymmGen.insert_one {S : Set G} (hS : IsFinSymmGen S) :
    Group.IsFiniteSymmGenSet (insert (1 : G) S) := by
  refine ⟨hS.finite.insert 1, Set.mem_insert 1 S, ?_, ?_⟩
  · rw [Set.insert_eq, Set.union_inv, Set.inv_singleton, inv_one, hS.inv_eq_self, ← Set.insert_eq]
  · rw [Set.insert_eq, Subgroup.closure_union, Subgroup.closure_singleton_one, bot_sup_eq,
      hS.closure_eq_top]

/-- Every `Group.IsFiniteSymmGenSet` satisfies `IsFinSymmGen`. -/
lemma IsFinSymmGen.of_isFiniteSymmGenSet {S : Set G} (hS : Group.IsFiniteSymmGenSet S) :
    IsFinSymmGen S :=
  ⟨hS.finite, hS.inv_eq_self, hS.closure_eq_top⟩

lemma IsFinSymmGen.fg {S : Set G} (hS : IsFinSymmGen S) : Group.FG G :=
  hS.insert_one.fg

/-- Any group admitting a finite symmetric generating set is countable. -/
lemma IsFinSymmGen.countable {S : Set G} (hS : IsFinSymmGen S) : Countable G := by
  have hcov : (Set.univ : Set G) = ⋃ n : ℕ, Group.cayleyBall (insert (1 : G) S) n := by
    ext g
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    exact hS.insert_one.exists_mem_cayleyBall g
  exact Set.countable_univ_iff.mp (hcov ▸
    Set.countable_iUnion fun n ↦ (Group.finite_cayleyBall hS.insert_one.finite n).countable)

/-- For symmetric `S`, adjacency in `SimpleGraph.mulCayley S` holds iff `g ≠ h ∧ g⁻¹ * h ∈ S`. -/
lemma mulCayley_adj_iff_mem {S : Set G} (hSymm : S⁻¹ = S) {g h : G} :
    (SimpleGraph.mulCayley S).Adj g h ↔ g ≠ h ∧ g⁻¹ * h ∈ S := by
  rw [SimpleGraph.mulCayley_adj]
  refine and_congr_right fun _ ↦ ⟨fun hor ↦ hor.elim id fun hmem ↦ ?_, Or.inl⟩
  have hinv : (h⁻¹ * g)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr hmem
  rwa [hSymm, mul_inv_rev, inv_inv] at hinv

/-- Connectedness of `SimpleGraph.mulCayley S` for `IsFinSymmGen S`. -/
lemma IsFinSymmGen.connected_mulCayley {S : Set G} (hS : IsFinSymmGen S) :
    (SimpleGraph.mulCayley S).Connected :=
  SimpleGraph.mulCayley_connected_iff.mpr hS.closure_eq_top

/-- Local finiteness of `SimpleGraph.mulCayley S` for finite symmetric `S`. -/
@[instance_reducible]
noncomputable def locallyFiniteMulCayley {S : Set G} (hFin : S.Finite) (hSymm : S⁻¹ = S) :
    (SimpleGraph.mulCayley S).LocallyFinite := fun g ↦ by
  have hsub : (SimpleGraph.mulCayley S).neighborSet g ⊆ (fun s : G ↦ g * s) '' S := by
    intro h hadj
    rw [SimpleGraph.mem_neighborSet, mulCayley_adj_iff_mem hSymm] at hadj
    exact ⟨g⁻¹ * h, hadj.2, mul_inv_cancel_left g h⟩
  exact ((hFin.image _).subset hsub).fintype

/-- Fineness of `SimpleGraph.mulCayley S` for finite symmetric `S`. -/
lemma isFine_mulCayley {S : Set G} (hFin : S.Finite) (hSymm : S⁻¹ = S) :
    (SimpleGraph.mulCayley S).IsFine := by
  let _ := locallyFiniteMulCayley hFin hSymm
  exact SimpleGraph.isFine_of_locallyFinite (SimpleGraph.mulCayley S)

/-- Left-translation invariance of graph distance in `SimpleGraph.mulCayley S`. -/
lemma dist_mulCayley_mul_left (S : Set G) (a g h : G) :
    (SimpleGraph.mulCayley S).dist (a * g) (a * h) = (SimpleGraph.mulCayley S).dist g h :=
  (SimpleGraph.mulCayleyLeftIso S a).dist_eq g h

private lemma walk_mem_cayleyBall_insert_one {S : Set G} (hSymm : S⁻¹ = S) {g h : G}
    (p : (SimpleGraph.mulCayley S).Walk g h) :
    g⁻¹ * h ∈ Group.cayleyBall (insert (1 : G) S) p.length := by
  induction p with
  | nil => simp [Group.cayleyBall_zero]
  | @cons u v w hadj q ih =>
    have huv : u⁻¹ * v ∈ insert (1 : G) S :=
      Set.mem_insert_of_mem 1 ((mulCayley_adj_iff_mem hSymm).mp hadj).2
    rw [SimpleGraph.Walk.length_cons, Nat.add_comm, Group.cayleyBall_add, Group.cayleyBall_one]
    exact ⟨u⁻¹ * v, huv, v⁻¹ * w, ih, by group⟩

private lemma dist_mulCayley_le_of_mem_cayleyBall {S : Set G} (hS : IsFinSymmGen S) :
    ∀ {n : ℕ} {g : G}, g ∈ Group.cayleyBall (insert (1 : G) S) n →
      (SimpleGraph.mulCayley S).dist 1 g ≤ n
  | 0, g, hg => by
    rw [Group.cayleyBall_zero, Set.mem_singleton_iff] at hg
    subst hg; simp
  | n + 1, g, hg => by
    rw [Group.cayleyBall_succ] at hg
    obtain ⟨a, ha, s, hs, rfl⟩ := Set.mem_mul.mp hg
    have ha_le := dist_mulCayley_le_of_mem_cayleyBall hS ha
    rcases Set.mem_insert_iff.mp hs with rfl | hsS
    · rw [mul_one]; exact ha_le.trans (Nat.le_succ n)
    · by_cases heq : a = a * s
      · rw [← heq]; exact ha_le.trans (Nat.le_succ n)
      · have hadj : (SimpleGraph.mulCayley S).Adj a (a * s) :=
          (SimpleGraph.mulCayley_adj S a (a * s)).mpr ⟨heq, Or.inl (by simpa using hsS)⟩
        obtain ⟨p, hp⟩ := (hS.connected_mulCayley 1 a).exists_walk_length_eq_dist
        exact (SimpleGraph.dist_le (p.append (.cons hadj .nil))).trans (by simp [hp]; omega)

/-- Exact agreement of Cayley graph distance `(SimpleGraph.mulCayley S).dist` with
`Group.cayleyWordDist (insert 1 S)` for any `IsFinSymmGen S`. -/
theorem dist_mulCayley_eq_cayleyWordDist {S : Set G} (hS : IsFinSymmGen S) (g h : G) :
    (SimpleGraph.mulCayley S).dist g h = Group.cayleyWordDist (insert (1 : G) S) g h := by
  apply le_antisymm
  · have h1 := dist_mulCayley_le_of_mem_cayleyBall hS
      (hS.insert_one.mem_cayleyBall_cayleyWordLength (g⁻¹ * h))
    have htr : (SimpleGraph.mulCayley S).dist g h =
        (SimpleGraph.mulCayley S).dist 1 (g⁻¹ * h) := by
      simpa [mul_inv_cancel_left] using dist_mulCayley_mul_left S g 1 (g⁻¹ * h)
    rw [htr, Group.cayleyWordDist_def]
    exact h1
  · rw [Group.cayleyWordDist_def]
    exact (Group.cayleyWordLength_le_of_mem
      (walk_mem_cayleyBall_insert_one hS.inv_eq_self
        (hS.connected_mulCayley.geodesicWalk g h))).trans_eq
      (hS.connected_mulCayley.geodesicWalk_length g h)

/-- Exact equality of `(hS.connected_mulCayley).metricSpace` and
`hS.insert_one.wordMetricSpace`. -/
theorem metricSpace_mulCayley_eq_wordMetricSpace {S : Set G} (hS : IsFinSymmGen S) :
    hS.connected_mulCayley.metricSpace = hS.insert_one.wordMetricSpace := by
  ext g h
  rw [SimpleGraph.Connected.metricSpace_dist_eq, Group.IsFiniteSymmGenSet.wordMetricSpace_dist,
    dist_mulCayley_eq_cayleyWordDist hS]

/-- Every closed ball in `SimpleGraph.mulCayley S` is finite. -/
lemma IsFinSymmGen.finite_closedBall_mulCayley {S : Set G} (hS : IsFinSymmGen S) (x : G) (r : ℝ) :
    {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ r}.Finite := by
  have heq : {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ r} =
      @Metric.closedBall G hS.insert_one.wordMetricSpace.toPseudoMetricSpace x r := by
    ext y
    rw [@Metric.mem_closedBall G hS.insert_one.wordMetricSpace.toPseudoMetricSpace,
      @dist_comm G hS.insert_one.wordMetricSpace.toPseudoMetricSpace]
    change ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ r ↔
      (Group.cayleyWordDist (insert (1 : G) S) x y : ℝ) ≤ r
    rw [dist_mulCayley_eq_cayleyWordDist hS]
  rw [heq]
  exact hS.insert_one.finite_closedBall_wordMetricSpace x r

/-- Any uniform bound `M` on the cardinality of closed balls of radius `R ≥ 0` in
`SimpleGraph.mulCayley S` satisfies `1 ≤ M`. -/
lemma IsFinSymmGen.one_le_ball_bound {S : Set G} (hS : IsFinSymmGen S) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ} (hM : ∀ x : G, {y : G | ((SimpleGraph.mulCayley S).dist x y : ℝ) ≤ R}.ncard ≤ M) :
    1 ≤ M := by
  have hpos : 0 < {y : G | ((SimpleGraph.mulCayley S).dist (1 : G) y : ℝ) ≤ R}.ncard :=
    (Set.ncard_pos (hS.finite_closedBall_mulCayley 1 R)).mpr ⟨1, by simp [hR]⟩
  exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos (hM 1))

end CayleyGraph

/-! ### 2. Real $\delta$-Hyperbolic Graphs, Visual Boundary, and Edge-Type Maps -/

section HyperbolicAndTypes

/-- A graph `Γ : SimpleGraph V` is $\delta$-hyperbolic (`δ > 0`) in the Rips thin-triangle sense if
every geodesic triangle in `Γ` has each side contained in the $\delta$-neighborhood of the union of
the other two sides. -/
def IsGraphDeltaHyperbolic {V : Type*} (Γ : SimpleGraph V) (δ : ℝ) : Prop :=
  0 < δ ∧
    ∀ ⦃x y z : V⦄ ⦃p₁ : Γ.Walk x y⦄ ⦃p₂ : Γ.Walk x z⦄ ⦃p₃ : Γ.Walk z y⦄,
      p₁.IsGeodesic → p₂.IsGeodesic → p₃.IsGeodesic →
      ∀ w ∈ p₁.support, ∃ u, (u ∈ p₂.support ∨ u ∈ p₃.support) ∧ (Γ.dist w u : ℝ) ≤ δ

lemma isGraphDeltaHyperbolic_def {V : Type*} (Γ : SimpleGraph V) (δ : ℝ) :
    IsGraphDeltaHyperbolic Γ δ =
      (0 < δ ∧
        ∀ ⦃x y z : V⦄ ⦃p₁ : Γ.Walk x y⦄ ⦃p₂ : Γ.Walk x z⦄ ⦃p₃ : Γ.Walk z y⦄,
          p₁.IsGeodesic → p₂.IsGeodesic → p₃.IsGeodesic →
          ∀ w ∈ p₁.support, ∃ u, (u ∈ p₂.support ∨ u ∈ p₃.support) ∧
            (Γ.dist w u : ℝ) ≤ δ) := by rfl

@[simp]
lemma isGraphDeltaHyperbolic_iff {V : Type*} {Γ : SimpleGraph V} {δ : ℝ} :
    IsGraphDeltaHyperbolic Γ δ ↔
      0 < δ ∧
        ∀ ⦃x y z : V⦄ ⦃p₁ : Γ.Walk x y⦄ ⦃p₂ : Γ.Walk x z⦄ ⦃p₃ : Γ.Walk z y⦄,
          p₁.IsGeodesic → p₂.IsGeodesic → p₃.IsGeodesic →
          ∀ w ∈ p₁.support, ∃ u, (u ∈ p₂.support ∨ u ∈ p₃.support) ∧
            (Γ.dist w u : ℝ) ≤ δ := by rfl

lemma IsGraphDeltaHyperbolic.pos {V : Type*} {Γ : SimpleGraph V} {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic Γ δ) : 0 < δ := hδ.1

/-- Connected $\delta$-hyperbolic graphs satisfy `SimpleGraph.IsRipsHyperbolicWith ⌊δ⌋₊`. -/
lemma IsGraphDeltaHyperbolic.isRipsHyperbolicWith_floor {V : Type*} {Γ : SimpleGraph V} {δ : ℝ}
    (hconn : Γ.Connected) (hδ : IsGraphDeltaHyperbolic Γ δ) :
    Γ.IsRipsHyperbolicWith ⌊δ⌋₊ := by
  rw [SimpleGraph.isRipsHyperbolicWith_iff]
  refine ⟨hconn, fun x y z p₁ p₂ p₃ hp₁ hp₂ hp₃ w hw ↦ ?_⟩
  obtain ⟨u, hu, hdist⟩ := hδ.2 hp₁ hp₂ hp₃ w hw
  exact ⟨u, hu, (Nat.le_floor_iff hδ.pos.le).mpr hdist⟩

/-- Every `ν`-Rips hyperbolic graph is `(δ : ℝ)`-hyperbolic for any `δ > 0` with `ν ≤ δ`. -/
lemma isGraphDeltaHyperbolic_of_isRipsHyperbolicWith {V : Type*} {Γ : SimpleGraph V} {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) {δ : ℝ} (hpos : 0 < δ) (hle : (ν : ℝ) ≤ δ) :
    IsGraphDeltaHyperbolic Γ δ := by
  rw [SimpleGraph.isRipsHyperbolicWith_iff] at hrips
  refine ⟨hpos, fun x y z p₁ p₂ p₃ hp₁ hp₂ hp₃ w hw ↦ ?_⟩
  obtain ⟨u, hu, hdu⟩ := hrips.2 hp₁ hp₂ hp₃ w hw
  exact ⟨u, hu, (Nat.cast_le.mpr hdu).trans hle⟩

/-- Equivalence between `TauCeti.IsWordHyperbolicGroup G` and existence of `δ > 0` such that
`SimpleGraph.mulCayley S` is $\delta$-hyperbolic, for any `IsFinSymmGen S`. -/
theorem exists_isGraphDeltaHyperbolic_mulCayley_iff {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) :
    (∃ δ : ℝ, IsGraphDeltaHyperbolic (SimpleGraph.mulCayley S) δ) ↔
      TauCeti.IsWordHyperbolicGroup G := by
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨hS.fg, insert (1 : G) S, hS.insert_one, ?_⟩
    rw [← metricSpace_mulCayley_eq_wordMetricSpace hS]
    exact (hδ.isRipsHyperbolicWith_floor hS.connected_mulCayley).isGromovHyperbolic
  · intro hG
    have hgh : @Metric.IsGromovHyperbolic G
        hS.connected_mulCayley.metricSpace.toPseudoMetricSpace := by
      rw [metricSpace_mulCayley_eq_wordMetricSpace hS]
      exact hG.isGromovHyperbolic hS.insert_one
    obtain ⟨ν, hrips⟩ := (hS.connected_mulCayley.isRipsHyperbolic_iff_isGromovHyperbolic).mpr hgh
    exact ⟨(ν : ℝ) + 1, isGraphDeltaHyperbolic_of_isRipsHyperbolicWith hrips
      (by positivity) (by linarith)⟩

/-- Two infinite vertex sequences `γ₀, γ₁ : ℕ → V` in `Γ` are asymptotic if their images lie at
finite Hausdorff distance in the extended graph metric `Γ.edist`. -/
def IsAsymptoticRay {V : Type*} (Γ : SimpleGraph V) (γ₀ γ₁ : ℕ → V) : Prop :=
  ∃ C : ℕ, (∀ n : ℕ, ∃ m : ℕ, Γ.edist (γ₀ n) (γ₁ m) ≤ C) ∧
    (∀ m : ℕ, ∃ n : ℕ, Γ.edist (γ₁ m) (γ₀ n) ≤ C)

lemma isAsymptoticRay_def {V : Type*} (Γ : SimpleGraph V) (γ₀ γ₁ : ℕ → V) :
    IsAsymptoticRay Γ γ₀ γ₁ =
      (∃ C : ℕ, (∀ n : ℕ, ∃ m : ℕ, Γ.edist (γ₀ n) (γ₁ m) ≤ C) ∧
        (∀ m : ℕ, ∃ n : ℕ, Γ.edist (γ₁ m) (γ₀ n) ≤ C)) := by rfl

@[simp]
lemma isAsymptoticRay_iff {V : Type*} {Γ : SimpleGraph V} {γ₀ γ₁ : ℕ → V} :
    IsAsymptoticRay Γ γ₀ γ₁ ↔
      ∃ C : ℕ, (∀ n : ℕ, ∃ m : ℕ, Γ.edist (γ₀ n) (γ₁ m) ≤ C) ∧
        (∀ m : ℕ, ∃ n : ℕ, Γ.edist (γ₁ m) (γ₀ n) ≤ C) := by rfl

lemma IsAsymptoticRay.refl {V : Type*} {Γ : SimpleGraph V} (γ : ℕ → V) :
    IsAsymptoticRay Γ γ γ :=
  ⟨0, fun n ↦ ⟨n, by simp⟩, fun m ↦ ⟨m, by simp⟩⟩

lemma IsAsymptoticRay.symm {V : Type*} {Γ : SimpleGraph V} {γ₀ γ₁ : ℕ → V}
    (h : IsAsymptoticRay Γ γ₀ γ₁) : IsAsymptoticRay Γ γ₁ γ₀ :=
  let ⟨C, h₁, h₂⟩ := h; ⟨C, h₂, h₁⟩

lemma IsAsymptoticRay.trans {V : Type*} {Γ : SimpleGraph V} {γ₀ γ₁ γ₂ : ℕ → V}
    (h₀₁ : IsAsymptoticRay Γ γ₀ γ₁) (h₁₂ : IsAsymptoticRay Γ γ₁ γ₂) :
    IsAsymptoticRay Γ γ₀ γ₂ := by
  obtain ⟨C₁, h₁a, h₁b⟩ := h₀₁
  obtain ⟨C₂, h₂a, h₂b⟩ := h₁₂
  refine ⟨C₁ + C₂, fun n ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h₁a n; obtain ⟨k, hk⟩ := h₂a m
    exact ⟨k, (Γ.edist_triangle).trans ((add_le_add hm hk).trans (by push_cast; rfl))⟩
  · obtain ⟨m, hm⟩ := h₂b k; obtain ⟨n, hn⟩ := h₁b m
    exact ⟨n, (Γ.edist_triangle).trans ((add_le_add hm hn).trans
      (by push_cast; rw [add_comm]))⟩

/-- Equivalence relation on `{γ : ℕ → V // Γ.IsCombGeodesicRay γ}` given by `IsAsymptoticRay`. -/
def cgrAsymptoticSetoid {V : Type*} (Γ : SimpleGraph V) :
    Setoid {γ : ℕ → V // Γ.IsCombGeodesicRay γ} where
  r a b := IsAsymptoticRay Γ a.1 b.1
  iseqv := ⟨fun a ↦ IsAsymptoticRay.refl a.1, IsAsymptoticRay.symm, IsAsymptoticRay.trans⟩

/-- The visual boundary $\partial X$ of a graph `Γ`, defined as the quotient of combinatorial
geodesic rays by `IsAsymptoticRay`. -/
def VisualBoundary {V : Type*} (Γ : SimpleGraph V) : Type _ :=
  Quotient (cgrAsymptoticSetoid Γ)

/-- Equivalence class in `VisualBoundary Γ` of a combinatorial geodesic ray `γ`. -/
def VisualBoundary.mk {V : Type*} {Γ : SimpleGraph V} (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ) :
    VisualBoundary Γ :=
  Quotient.mk (cgrAsymptoticSetoid Γ) ⟨γ, hγ⟩

@[simp]
lemma VisualBoundary.mk_eq_mk_iff {V : Type*} {Γ : SimpleGraph V} {γ₀ γ₁ : ℕ → V}
    (h₀ : Γ.IsCombGeodesicRay γ₀) (h₁ : Γ.IsCombGeodesicRay γ₁) :
    VisualBoundary.mk γ₀ h₀ = VisualBoundary.mk γ₁ h₁ ↔ IsAsymptoticRay Γ γ₀ γ₁ := by
  exact Quotient.eq

/-- The set $\mathrm{CGR}(x, \eta)$ of combinatorial geodesic rays starting at `x` and representing
`η : VisualBoundary Γ`. -/
def visualCGRSet {V : Type*} (Γ : SimpleGraph V) (x : V) (η : VisualBoundary Γ) : Set (ℕ → V) :=
  {γ : ℕ → V | ∃ hγ : Γ.IsCombGeodesicRay γ, γ 0 = x ∧ VisualBoundary.mk γ hγ = η}

lemma visualCGRSet_def {V : Type*} (Γ : SimpleGraph V) (x : V) (η : VisualBoundary Γ) :
    visualCGRSet Γ x η =
      {γ : ℕ → V | ∃ hγ : Γ.IsCombGeodesicRay γ, γ 0 = x ∧ VisualBoundary.mk γ hγ = η} := by rfl

@[simp]
lemma mem_visualCGRSet_iff {V : Type*} {Γ : SimpleGraph V} {x : V} {η : VisualBoundary Γ}
    {γ : ℕ → V} :
    γ ∈ visualCGRSet Γ x η ↔
      ∃ hγ : Γ.IsCombGeodesicRay γ, γ 0 = x ∧ VisualBoundary.mk γ hγ = η := by rfl

/-- Edge-type sequence $\mathrm{typ}(\Gamma) = (x_n^{-1} x_{n+1})_{n \in \mathbb{N}} \in
S^\mathbb{N}$ of an infinite path in `SimpleGraph.mulCayley S` (`S⁻¹ = S`). -/
def rayType {G : Type*} [Group G] {S : Set G} (hSymm : S⁻¹ = S) (γ : ℕ → G)
    (hadj : ∀ n : ℕ, (SimpleGraph.mulCayley S).Adj (γ n) (γ (n + 1))) : ℕ → S :=
  fun n ↦ ⟨(γ n)⁻¹ * γ (n + 1), ((mulCayley_adj_iff_mem hSymm).mp (hadj n)).2⟩

@[simp]
lemma rayType_coe_apply {G : Type*} [Group G] {S : Set G} (hSymm : S⁻¹ = S) (γ : ℕ → G)
    (hadj : ∀ n : ℕ, (SimpleGraph.mulCayley S).Adj (γ n) (γ (n + 1))) (n : ℕ) :
    ((rayType hSymm γ hadj n : S) : G) = (γ n)⁻¹ * γ (n + 1) := by rfl

/-- Reconstruction of the vertex sequence starting at `x : G` from a step sequence `σ : ℕ → S`. -/
def rayOfType {G : Type*} [Group G] {S : Set G} (x : G) (σ : ℕ → S) : ℕ → G
  | 0 => x
  | n + 1 => rayOfType x σ n * (σ n : G)

@[simp]
lemma rayOfType_zero {G : Type*} [Group G] {S : Set G} (x : G) (σ : ℕ → S) :
    rayOfType x σ 0 = x := by rfl

@[simp]
lemma rayOfType_succ {G : Type*} [Group G] {S : Set G} (x : G) (σ : ℕ → S) (n : ℕ) :
    rayOfType x σ (n + 1) = rayOfType x σ n * (σ n : G) := by rfl

lemma rayOfType_mul_left {G : Type*} [Group G] {S : Set G} (g x : G) (σ : ℕ → S) (n : ℕ) :
    rayOfType (g * x) σ n = g * rayOfType x σ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rayOfType_succ, ih, mul_assoc]

/-- Every path starting at `x` is uniquely recovered as `rayOfType x (rayType ...)`. -/
lemma rayOfType_rayType {G : Type*} [Group G] {S : Set G} (hSymm : S⁻¹ = S) (γ : ℕ → G)
    (hadj : ∀ n : ℕ, (SimpleGraph.mulCayley S).Adj (γ n) (γ (n + 1))) :
    rayOfType (γ 0) (rayType hSymm γ hadj) = γ := by
  ext n
  induction n with
  | zero => rfl
  | succ n ih => simp [rayOfType_succ, ih]

/-- Left multiplication by `g : G` preserves `rayType`. -/
lemma rayType_mul_left {G : Type*} [Group G] {S : Set G} (hSymm : S⁻¹ = S) (g : G) (γ : ℕ → G)
    (hadj : ∀ n : ℕ, (SimpleGraph.mulCayley S).Adj (γ n) (γ (n + 1))) :
    rayType hSymm (fun n ↦ g * γ n)
      (fun n ↦ SimpleGraph.mulCayley_adj_mul_iff_right.mpr (hadj n)) =
      rayType hSymm γ hadj := by
  ext n
  simp [rayType_coe_apply, mul_inv_rev, mul_assoc]

end HyperbolicAndTypes

/-! ### 3. Schreier Graphs and Borel Asymptotic Dimension -/

section SchreierAndAsdim

/-- The undirected loop-free Schreier graph on `X` associated to an action of `G` and subset
`S ⊆ G`: distinct vertices `x ≠ y` are adjacent iff `s • x = y` or `s • y = x` for some `s ∈ S`. -/
def schreierGraph {G : Type*} (S : Set G) (X : Type*) [SMul G X] : SimpleGraph X :=
  SimpleGraph.fromRel fun x y ↦ ∃ s ∈ S, s • x = y

lemma schreierGraph_def {G : Type*} (S : Set G) (X : Type*) [SMul G X] :
    schreierGraph S X = SimpleGraph.fromRel fun x y ↦ ∃ s ∈ S, s • x = y := by rfl

@[simp]
lemma schreierGraph_adj' {G : Type*} {S : Set G} {X : Type*} [SMul G X] {x y : X} :
    (schreierGraph S X).Adj x y ↔ x ≠ y ∧ ((∃ s ∈ S, s • x = y) ∨ ∃ s ∈ S, s • y = x) := by
  exact SimpleGraph.fromRel_adj _ _ _

/-- For symmetric `S⁻¹ = S` and a `MulAction G X`, adjacency in `schreierGraph S X` holds iff
`x ≠ y ∧ ∃ s ∈ S, s • x = y`. -/
lemma schreierGraph_adj {G : Type*} [Group G] {S : Set G} (hSymm : S⁻¹ = S) {X : Type*}
    [MulAction G X] {x y : X} :
    (schreierGraph S X).Adj x y ↔ x ≠ y ∧ ∃ s ∈ S, s • x = y := by
  rw [schreierGraph_adj']
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.elim id fun ⟨s, hs, hsy⟩ ↦ ?_, Or.inl⟩
  have hsinv : s⁻¹ ∈ S := by rw [← hSymm]; exact Set.inv_mem_inv.mpr hs
  exact ⟨s⁻¹, hsinv, by rw [← hsy, inv_smul_smul]⟩

/-- For finite symmetric `S`, `schreierGraph S X` has bounded degree `S.ncard`. -/
theorem hasBoundedDegree_schreierGraph {G : Type*} [Group G] {S : Set G} (hFin : S.Finite)
    (hSymm : S⁻¹ = S) (X : Type*) [MulAction G X] :
    (schreierGraph S X).HasBoundedDegree S.ncard := by
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le]
  intro x
  have hsub : (schreierGraph S X).neighborSet x ⊆ (fun s : G ↦ s • x) '' S := by
    intro y hy
    rw [SimpleGraph.mem_neighborSet, schreierGraph_adj hSymm] at hy
    exact hy.2
  exact ⟨(hFin.image _).subset hsub,
    (Set.ncard_le_ncard hsub (hFin.image _)).trans (Set.ncard_image_le hFin)⟩

/-- On a standard Borel space `X` with Borel action (`MeasurableConstSMul G X`), `schreierGraph S X`
is a Borel graph for any countable `S ⊆ G`. -/
theorem isBorelGraph_schreierGraph {G : Type*} [Group G] {S : Set G} (hCnt : S.Countable)
    (hSymm : S⁻¹ = S) (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    [MeasurableConstSMul G X] :
    (schreierGraph S X).IsBorelGraph := by
  rw [SimpleGraph.isBorelGraph_iff]
  have heq : {p : X × X | (schreierGraph S X).Adj p.1 p.2} =
      {p : X × X | p.1 = p.2}ᶜ ∩ ⋃ s : S, {p : X × X | (s : G) • p.1 = p.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
      schreierGraph_adj hSymm]
    exact ⟨fun ⟨hne, s, hs, hsy⟩ ↦ ⟨hne, ⟨s, hs⟩, hsy⟩,
      fun ⟨hne, ⟨s, hs⟩, hsy⟩ ↦ ⟨hne, s, hs, hsy⟩⟩
  have _ : Countable S := hCnt.to_subtype
  rw [heq]
  exact (Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd).compl.inter
    (MeasurableSet.iUnion fun s : S ↦
      Measurable.measurableSet_eq_of_standardBorel
        ((measurable_const_smul (s : G)).comp measurable_fst) measurable_snd)

/-- Connectedness in `schreierGraph S X` coincides with `MulAction.orbitRel G X` for any generating
symmetric set `S`. -/
theorem reachableSetoid_schreierGraph_eq_orbitRel {G : Type*} [Group G] {S : Set G}
    (hSymm : S⁻¹ = S) (hGen : Subgroup.closure S = ⊤) (X : Type*) [MulAction G X] :
    (schreierGraph S X).reachableSetoid = MulAction.orbitRel G X := by
  ext x y
  change (schreierGraph S X).Reachable x y ↔ ∃ g : G, g • y = x
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨1, one_smul G _⟩
    | @cons u v w hadj _ ih =>
      obtain ⟨s, _, rfl⟩ := ((schreierGraph_adj hSymm).mp hadj).2
      obtain ⟨g, hg⟩ := ih
      exact ⟨s⁻¹ * g, by rw [mul_smul, hg, inv_smul_smul]⟩
  · rintro ⟨g, rfl⟩
    have hsub : Subgroup.closure S ≤
        { carrier := {h : G | ∀ z : X, (schreierGraph S X).Reachable (h • z) z}
          one_mem' := fun z ↦ by simp
          mul_mem' := fun {a b} ha hb z ↦ by rw [mul_smul]; exact (ha (b • z)).trans (hb z)
          inv_mem' := fun {a} ha z ↦ by
            simpa [smul_inv_smul] using (ha (a⁻¹ • z)).symm } := by
      rw [Subgroup.closure_le]
      intro s hs z
      by_cases hsz : s • z = z
      · rw [hsz]
      · exact ((schreierGraph_adj hSymm).mpr ⟨Ne.symm hsz, s, hs, rfl⟩).symm.reachable
    exact hsub (hGen ▸ Subgroup.mem_top g) y

/-- Exact relationship between Schreier graph distance and Cayley word distance:
`(schreierGraph S X).edist x y ≤ n` iff there exists `g : G` with `g • x = y` and
`(SimpleGraph.mulCayley S).dist 1 g ≤ n`. -/
theorem edist_schreierGraph_le_iff {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    {X : Type*} [MulAction G X] {x y : X} {n : ℕ} :
    (schreierGraph S X).edist x y ≤ n ↔
      ∃ g : G, g • x = y ∧ (SimpleGraph.mulCayley S).dist 1 g ≤ n := by
  induction n generalizing x y with
  | zero =>
    simp only [ENat.natCast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
    refine ⟨fun h ↦ ⟨1, by simp [h]⟩, fun ⟨g, hgx, hd⟩ ↦ ?_⟩
    rw [dist_mulCayley_eq_cayleyWordDist hS, Group.cayleyWordDist_one_left,
      hS.insert_one.cayleyWordLength_eq_zero_iff] at hd
    subst hd
    exact (one_smul G x).symm.trans hgx
  | succ n ih =>
    rw [SimpleGraph.edist_le_add_one_iff]
    constructor
    · rintro (hle | ⟨z, hadj, hzy⟩)
      · obtain ⟨g, rfl, hg⟩ := ih.mp hle
        exact ⟨g, rfl, hg.trans (Nat.le_succ n)⟩
      · obtain ⟨s, hs, rfl⟩ := ((schreierGraph_adj hS.inv_eq_self).mp hadj).2
        obtain ⟨g, rfl, hg⟩ := ih.mp hzy
        refine ⟨g * s, mul_smul g s x, ?_⟩
        rw [dist_mulCayley_eq_cayleyWordDist hS, Group.cayleyWordDist_one_left] at hg ⊢
        refine (hS.insert_one.cayleyWordLength_mul_le g s).trans ?_
        have hs1 : Group.cayleyWordLength (insert (1 : G) S) s ≤ 1 :=
          Group.cayleyWordLength_le_of_mem
            (by rw [Group.cayleyBall_one]; exact Set.mem_insert_of_mem 1 hs)
        omega
    · rintro ⟨g, rfl, hg⟩
      rw [dist_mulCayley_eq_cayleyWordDist hS, Group.cayleyWordDist_one_left,
        hS.insert_one.cayleyWordLength_le_iff, Group.cayleyBall_succ] at hg
      obtain ⟨a, ha, s, hs, rfl⟩ := Set.mem_mul.mp hg
      have ha_le : (SimpleGraph.mulCayley S).dist 1 a ≤ n := by
        rw [dist_mulCayley_eq_cayleyWordDist hS, Group.cayleyWordDist_one_left]
        exact hS.insert_one.cayleyWordLength_le_iff.mpr ha
      rcases Set.mem_insert_iff.mp hs with rfl | hsS
      · rw [mul_one]
        exact Or.inl (ih.mpr ⟨a, rfl, ha_le⟩)
      · by_cases hsz : s • x = x
        · rw [mul_smul, hsz]
          exact Or.inl (ih.mpr ⟨a, rfl, ha_le⟩)
        · refine Or.inr ⟨s • x,
            (schreierGraph_adj hS.inv_eq_self).mpr ⟨Ne.symm hsz, s, hsS, rfl⟩,
            ih.mpr ⟨a, (mul_smul a s x).symm, ha_le⟩⟩

/-- If `ρ(x, y) < r` in `(schreierGraph S X).pathEDist` for `r : ℝ`, there exists `g : G` with
`g • x = y` and `((SimpleGraph.mulCayley S).dist 1 g : ℝ) < r`. -/
lemma exists_smul_eq_and_dist_lt_of_pathEDist_lt {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) {X : Type*} [MulAction G X] {x y : X} {r : ℝ}
    (hlt : (schreierGraph S X).pathEDist x y < ENNReal.ofReal r) :
    ∃ g : G, g • x = y ∧ ((SimpleGraph.mulCayley S).dist 1 g : ℝ) < r := by
  have hr_pos : 0 < r := by
    by_contra hle
    push Not at hle
    simp [ENNReal.ofReal_of_nonpos hle] at hlt
  cases hed : (schreierGraph S X).edist x y with
  | top =>
    simp [SimpleGraph.pathEDist_apply, hed] at hlt
  | coe n =>
    have hn_lt : (n : ℝ) < r := by
      rw [SimpleGraph.pathEDist_apply, hed, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_lt_ofReal_iff hr_pos] at hlt
      exact hlt
    obtain ⟨g, hgx, hgd⟩ := (edist_schreierGraph_le_iff hS).mp (by rw [hed])
    exact ⟨g, hgx, (Nat.cast_le.mpr hgd).trans_lt hn_lt⟩

/-- If `ρ(x, y) ≤ r` in `(schreierGraph S X).pathEDist` for `r ≥ 0`, there exists `g : G` with
`g • x = y` and `((SimpleGraph.mulCayley S).dist 1 g : ℝ) ≤ r`. -/
lemma exists_smul_eq_and_dist_le_of_pathEDist_le {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) {X : Type*} [MulAction G X] {x y : X} {r : ℝ} (hr : 0 ≤ r)
    (hle : (schreierGraph S X).pathEDist x y ≤ ENNReal.ofReal r) :
    ∃ g : G, g • x = y ∧ ((SimpleGraph.mulCayley S).dist 1 g : ℝ) ≤ r := by
  cases hed : (schreierGraph S X).edist x y with
  | top =>
    exfalso
    rw [SimpleGraph.pathEDist_apply, hed, ENat.toENNReal_top, top_le_iff] at hle
    exact ENNReal.ofReal_ne_top hle
  | coe n =>
    have hn_le : (n : ℝ) ≤ r := by
      rw [SimpleGraph.pathEDist_apply, hed, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff hr] at hle
      exact hle
    obtain ⟨g, hgx, hgd⟩ := (edist_schreierGraph_le_iff hS).mp (by rw [hed])
    exact ⟨g, hgx, (Nat.cast_le.mpr hgd).trans hn_le⟩

/-- The `ℕ∞`-valued Borel asymptotic dimension $\mathrm{asdim}_B(X, \rho)$ of a measurable space `X`
equipped with an extended metric `ρ : X → X → ℝ≥0∞` (`\label{def:Basdim}`): the least `d : ℕ`
satisfying `Descriptive.HasBorelAsymptoticDimLe ρ d`, or `⊤` (`∞`) if none exists. -/
noncomputable def borelAsymptoticDim {X : Type*} [MeasurableSpace X]
    (ρ : X → X → ℝ≥0∞) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧ Descriptive.HasBorelAsymptoticDimLe ρ n}

lemma borelAsymptoticDim_def {X : Type*} [MeasurableSpace X] (ρ : X → X → ℝ≥0∞) :
    borelAsymptoticDim ρ =
      sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧ Descriptive.HasBorelAsymptoticDimLe ρ n} := by rfl

/-- `borelAsymptoticDim ρ ≤ n` holds iff `Descriptive.HasBorelAsymptoticDimLe ρ n`. -/
@[simp]
theorem borelAsymptoticDim_le_nat_iff {X : Type*} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} {n : ℕ} :
    borelAsymptoticDim ρ ≤ (n : ℕ∞) ↔ Descriptive.HasBorelAsymptoticDimLe ρ n := by
  rw [borelAsymptoticDim_def]
  constructor
  · intro hle
    by_contra hnot
    have hlb : ∀ d ∈ {d : ℕ∞ | ∃ m : ℕ, d = m ∧ Descriptive.HasBorelAsymptoticDimLe ρ m},
        ((n + 1 : ℕ) : ℕ∞) ≤ d := by
      rintro _ ⟨m, rfl, hm⟩
      exact ENat.natCast_le_natCast.mpr (Nat.lt_of_not_ge fun hmn ↦ hnot (hm.mono hmn))
    have hge : ((n + 1 : ℕ) : ℕ∞) ≤ sInf _ := le_sInf hlb
    have hlt : (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)
    exact not_lt_of_ge (hge.trans hle) hlt
  · exact fun hn ↦ sInf_le ⟨n, rfl, hn⟩

/-- `borelAsymptoticDim ρ < ⊤` holds iff `Descriptive.HasFiniteBorelAsymptoticDim ρ`. -/
@[simp]
theorem borelAsymptoticDim_lt_top_iff {X : Type*} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} :
    borelAsymptoticDim ρ < ⊤ ↔ Descriptive.HasFiniteBorelAsymptoticDim ρ := by
  constructor
  · intro hlt
    cases hd : borelAsymptoticDim ρ with
    | top => rw [hd] at hlt; exact absurd hlt (lt_irrefl ⊤)
    | coe n => exact ⟨n, borelAsymptoticDim_le_nat_iff.mp (by rw [hd])⟩
  · rintro ⟨n, hn⟩
    exact lt_of_le_of_lt (borelAsymptoticDim_le_nat_iff.mpr hn) (WithTop.coe_lt_top n)

/-- Equivalence between `borelAsymptoticDim ρ ≤ d` and the open-ball formulation of
`\label{def:Basdim}` over all real radii `r > 0`. -/
theorem borelAsymptoticDim_le_iff_openBall {X : Type*} [MeasurableSpace X]
    {ρ : X → X → ℝ≥0∞} {d : ℕ} :
    borelAsymptoticDim ρ ≤ (d : ℕ∞) ↔
      ∀ r : ℝ, 0 < r →
        ∃ E : Setoid X, E.IsBorel ∧
          ∃ D : ℝ≥0∞, D < ⊤ ∧
            (∀ ⦃x y : X⦄, E x y → ρ x y ≤ D) ∧
            ∀ x : X,
              Descriptive.MeetsAtMostClasses E {y : X | ρ x y < ENNReal.ofReal r} (d + 1) := by
  rw [borelAsymptoticDim_le_nat_iff]
  constructor
  · intro hd r _
    obtain ⟨E, hE, D, hD, hdiam, hball⟩ := hd (ENNReal.ofReal r) ENNReal.ofReal_lt_top
    exact ⟨E, hE, D, hD, hdiam, fun x ↦ (hball x).subset
      fun _ hy ↦ Descriptive.mem_rhoBall_iff.mpr (le_of_lt hy)⟩
  · intro hd
    rw [Descriptive.hasBorelAsymptoticDimLe_iff_nat]
    intro k
    obtain ⟨E, hE, D, hD, hdiam, hball⟩ := hd ((k : ℝ) + 1) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_gt D.toNNReal
    refine ⟨E, hE, m, fun x y hxy ↦ ?_, fun x ↦ (hball x).subset fun y hy ↦ ?_⟩
    · calc ρ x y ≤ D := hdiam hxy
        _ = (D.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hD.ne).symm
        _ ≤ (m : ℝ≥0∞) := by exact_mod_cast hm.le
    · rw [Descriptive.mem_rhoBall_iff] at hy
      have hlt : (k : ℝ≥0∞) < ENNReal.ofReal ((k : ℝ) + 1) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        linarith
      exact lt_of_le_of_lt hy hlt

/-- The Borel asymptotic dimension $\mathrm{asdim}_B(G \curvearrowright X)$ of a Borel group action
equipped with generating set `S` (`\label{def:Basdim}`). -/
noncomputable def actionBorelAsymptoticDim {G : Type*} (S : Set G) (X : Type*) [SMul G X]
    [MeasurableSpace X] : ℕ∞ :=
  borelAsymptoticDim (schreierGraph S X).pathEDist

lemma actionBorelAsymptoticDim_def {G : Type*} (S : Set G) (X : Type*) [SMul G X]
    [MeasurableSpace X] :
    actionBorelAsymptoticDim S X = borelAsymptoticDim (schreierGraph S X).pathEDist := by rfl

@[simp]
lemma actionBorelAsymptoticDim_le_nat_iff {G : Type*} {S : Set G} {X : Type*} [SMul G X]
    [MeasurableSpace X] {n : ℕ} :
    actionBorelAsymptoticDim S X ≤ (n : ℕ∞) ↔ (schreierGraph S X).HasBorelAsymptoticDimLe n := by
  rw [actionBorelAsymptoticDim_def, borelAsymptoticDim_le_nat_iff,
    SimpleGraph.hasBorelAsymptoticDimLe_iff]

@[simp]
lemma actionBorelAsymptoticDim_lt_top_iff {G : Type*} {S : Set G} {X : Type*} [SMul G X]
    [MeasurableSpace X] :
    actionBorelAsymptoticDim S X < ⊤ ↔ (schreierGraph S X).HasFiniteBorelAsymptoticDim := by
  rw [actionBorelAsymptoticDim_def, borelAsymptoticDim_lt_top_iff,
    SimpleGraph.hasFiniteBorelAsymptoticDim_def]

private lemma pathEDist_schreierGraph_le_mul {G : Type*} [Group G] {S₁ S₂ : Set G}
    (hS₁ : IsFinSymmGen S₁) (hS₂ : IsFinSymmGen S₂) (X : Type*) [MulAction G X] :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ x y : X,
      (schreierGraph S₂ X).pathEDist x y ≤ (K : ℝ≥0∞) * (schreierGraph S₁ X).pathEDist x y := by
  classical
  let K : ℕ := max 1 (hS₁.finite.toFinset.sup fun s ↦ (SimpleGraph.mulCayley S₂).dist 1 s)
  have hK1 : 1 ≤ K := le_max_left _ _
  refine ⟨K, hK1, fun x y ↦ ?_⟩
  cases hed : (schreierGraph S₁ X).edist x y with
  | top =>
    have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [SimpleGraph.pathEDist_apply, hed, ENNReal.mul_top hK0]
  | coe n =>
    obtain ⟨g, rfl, hgn⟩ := (edist_schreierGraph_le_iff hS₁).mp (by rw [hed])
    have hstep : ∀ {m : ℕ} {a : G}, a ∈ Group.cayleyBall (insert (1 : G) S₁) m →
        (SimpleGraph.mulCayley S₂).dist 1 a ≤ K * m := by
      intro m
      induction m with
      | zero =>
        intro a ha
        rw [Group.cayleyBall_zero, Set.mem_singleton_iff] at ha
        subst ha; simp
      | succ m ih =>
        intro a ha
        rw [Group.cayleyBall_succ] at ha
        obtain ⟨b, hb, s, hs, rfl⟩ := Set.mem_mul.mp ha
        have hb_le := ih hb
        have hs_le : (SimpleGraph.mulCayley S₂).dist 1 s ≤ K := by
          rcases Set.mem_insert_iff.mp hs with rfl | hs₁
          · simp
          · exact (Finset.le_sup (f := fun t ↦ (SimpleGraph.mulCayley S₂).dist 1 t)
              (hS₁.finite.mem_toFinset.mpr hs₁)).trans (le_max_right _ _)
        have htri := hS₂.connected_mulCayley.dist_triangle (u := (1 : G)) (v := b) (w := b * s)
        have hbs : (SimpleGraph.mulCayley S₂).dist b (b * s) =
            (SimpleGraph.mulCayley S₂).dist 1 s := by
          simpa using dist_mulCayley_mul_left S₂ b 1 s
        rw [hbs] at htri
        rw [Nat.mul_succ]
        omega
    have hmem : g ∈ Group.cayleyBall (insert (1 : G) S₁) n := by
      rw [← hS₁.insert_one.cayleyWordLength_le_iff, ← Group.cayleyWordDist_one_left,
        ← dist_mulCayley_eq_cayleyWordDist hS₁]
      exact hgn
    have hg₂ : (SimpleGraph.mulCayley S₂).dist 1 g ≤ K * n := hstep hmem
    have hed₂ : (schreierGraph S₂ X).edist x (g • x) ≤ (K * n : ℕ) :=
      (edist_schreierGraph_le_iff hS₂).mpr ⟨g, rfl, hg₂⟩
    simp only [SimpleGraph.pathEDist_apply, hed, ENat.toENNReal_coe]
    exact_mod_cast hed₂

/-- Generating-set invariance of `actionBorelAsymptoticDim` (`[ConJacMarSewTuc20, Lemma 2.2]`):
any two finite symmetric generating sets `S₁, S₂` of `G` induce the exact same Borel asymptotic
dimension on `X`. -/
theorem actionBorelAsymptoticDim_eq_of_isFinSymmGen {G : Type*} [Group G] {S₁ S₂ : Set G}
    (hS₁ : IsFinSymmGen S₁) (hS₂ : IsFinSymmGen S₂) (X : Type*) [MulAction G X]
    [MeasurableSpace X] :
    actionBorelAsymptoticDim S₁ X = actionBorelAsymptoticDim S₂ X := by
  have transfer : ∀ {A B : Set G}, IsFinSymmGen A → IsFinSymmGen B →
      ∀ n : ℕ, (schreierGraph A X).HasBorelAsymptoticDimLe n →
        (schreierGraph B X).HasBorelAsymptoticDimLe n := by
    intro A B hA hB n hn
    rw [SimpleGraph.hasBorelAsymptoticDimLe_iff,
      Descriptive.hasBorelAsymptoticDimLe_iff_nat] at hn ⊢
    obtain ⟨K₁, _, hK₁⟩ := pathEDist_schreierGraph_le_mul hA hB X
    obtain ⟨K₂, _, hK₂⟩ := pathEDist_schreierGraph_le_mul hB hA X
    intro k
    obtain ⟨F, hF, D, hdiam, hball⟩ := hn (K₂ * k)
    refine ⟨F, hF, K₁ * D, fun x y hxy ↦ ?_, fun x ↦ (hball x).subset fun y hy ↦ ?_⟩
    · calc (schreierGraph B X).pathEDist x y
          ≤ (K₁ : ℝ≥0∞) * (schreierGraph A X).pathEDist x y := hK₁ x y
        _ ≤ (K₁ : ℝ≥0∞) * (D : ℝ≥0∞) := mul_le_mul_right (hdiam hxy) (K₁ : ℝ≥0∞)
        _ = ((K₁ * D : ℕ) : ℝ≥0∞) := by push_cast; rfl
    · rw [Descriptive.mem_rhoBall_iff] at hy ⊢
      calc (schreierGraph A X).pathEDist x y
          ≤ (K₂ : ℝ≥0∞) * (schreierGraph B X).pathEDist x y := hK₂ x y
        _ ≤ (K₂ : ℝ≥0∞) * (k : ℝ≥0∞) := mul_le_mul_right hy (K₂ : ℝ≥0∞)
        _ = ((K₂ * k : ℕ) : ℝ≥0∞) := by push_cast; rfl
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨n, rfl, hn⟩
    rw [← SimpleGraph.hasBorelAsymptoticDimLe_iff] at hn
    exact actionBorelAsymptoticDim_le_nat_iff.mpr (transfer hS₂ hS₁ n hn)
  · refine le_sInf ?_
    rintro _ ⟨n, rfl, hn⟩
    rw [← SimpleGraph.hasBorelAsymptoticDimLe_iff] at hn
    exact actionBorelAsymptoticDim_le_nat_iff.mpr (transfer hS₁ hS₂ n hn)

end SchreierAndAsdim

end Papers.arxiv_2306_02056
