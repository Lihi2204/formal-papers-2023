module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Berger, Paul Seymour, "Bounded diameter
   tree-decompositions", arXiv:2306.13282, https://arxiv.org/abs/2306.13282v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13282.CycleDecomposition
public import Papers.arxiv_2306_13282.Metric

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Source-Statement Counterexamples for Berger–Seymour (`arXiv:2306.13282`)

Standard Lean axioms formal counterexamples for three source-statement divergences in Eli Berger
and Paul Seymour's *Bounded-diameter tree-decompositions*
(`main.tex`):

1. **Source-Statement Divergence 1 (`main.tex:417–420`, `\label{mainthm3}` `⌊odw(G)/2⌋` clause
   at `odw(G) = ⊤`)**:
   `Papers.arxiv_2306_13282.infiniteCycleSumGraph` (disjoint union of `cycleGraph (n + 3)` over
   `n : ℕ`) is non-acyclic (`not_isAcyclic_infiniteCycleSumGraph`), has `odw = ⊤`
   (`odw_infiniteCycleSumGraph`) and `glc = ⊤` (`glc_infiniteCycleSumGraph`), while every simple
   cycle `C` and every cycle arc `P` of `C` has finite length strictly below
   `infiniteCycleSumGraph.odw = ⊤` (`mainthm3_infinite_odw_counterexample`), refuting any
   unguarded reading of `\label{mainthm3}` requiring a cycle containing two edge-disjoint paths
   of length `⌊odw(G)/2⌋`.
2. **Source-Statement Divergence 2 (`main.tex:245, 524, 648`, `\label{quasitobags}` &
   `\label{quasitobags0}`)**:
   The claimed bound `odw(G) ≤ L(L + C + 1) + C` omits a factor of `L` on `C` (the true bound is
   `L(L + C + 1) + L C = L(L + 2C + 1)`). We construct the `66`-vertex tree `starArmGraph 5 13`
   (`isTree_starArmGraph`) and a `(5, 21)`-quasi-isometry `cycleToStarArm` from `cycleGraph 471`
   onto it (`isGraphQuasiIsometry_cycleGraph_471`), while `157 ≤ (cycleGraph 471).odw`
   (`le_odw_cycleGraph_471`), giving `⌊5(5 + 21 + 1) + 21⌋ = 156 < 157 ≤ (cycleGraph 471).odw`
   (`quasitobags_missing_factor_counterexample`).
3. **Source-Statement Divergence 3 (`main.tex:667–672, 698–712`, `\label{manning2}` &
   `\label{tomanning}`)**:
   Both theorems omit `G.Connected`. `pathGraph 2 ⊕g pathGraph 2` is acyclic
   (`isAcyclic_twoEdges`), has `HasBottleneckConstantLe 0`, `bottleneckConstant = 0`
   (`bottleneckConstant_twoEdges`), and `odw = 1` (`odw_twoEdges`), yet is disconnected and admits
   no `(L, C)`-quasi-isometry to any tree (`manning_disconnected_counterexample`).

## Main declarations

- `Papers.arxiv_2306_13282.infiniteCycleSumGraph`,
  `Papers.arxiv_2306_13282.infiniteCycleEmbedding`,
  `Papers.arxiv_2306_13282.not_isAcyclic_infiniteCycleSumGraph`,
  `Papers.arxiv_2306_13282.odw_infiniteCycleSumGraph`,
  `Papers.arxiv_2306_13282.glc_infiniteCycleSumGraph`,
  `Papers.arxiv_2306_13282.mainthm3_infinite_odw_counterexample`.
- `Papers.arxiv_2306_13282.starArmGraph`, `Papers.arxiv_2306_13282.isTree_starArmGraph`,
  `Papers.arxiv_2306_13282.starArmGraph_five_thirteen_dist_le`,
  `Papers.arxiv_2306_13282.starArmGraph_five_thirteen_dist_tips`,
  `Papers.arxiv_2306_13282.starArmGraph_five_thirteen_cover`,
  `Papers.arxiv_2306_13282.cycleToStarArm`,
  `Papers.arxiv_2306_13282.cycleGraph_dist_add_le`,
  `Papers.arxiv_2306_13282.cycleGraph_471_dist_le_min`,
  `Papers.arxiv_2306_13282.cycleGraph_471_dist_le_235`,
  `Papers.arxiv_2306_13282.cycleGraph_471_dist_le_of_div_eq`,
  `Papers.arxiv_2306_13282.isGraphQuasiIsometry_cycleGraph_471`,
  `Papers.arxiv_2306_13282.le_odw_cycleGraph_471`,
  `Papers.arxiv_2306_13282.quasitobags_missing_factor_counterexample`.
- `Papers.arxiv_2306_13282.isAcyclic_twoEdges`,
  `Papers.arxiv_2306_13282.bottleneckConstant_twoEdges`,
  `Papers.arxiv_2306_13282.odw_twoEdges`,
  `Papers.arxiv_2306_13282.manning_disconnected_counterexample`.

## Source correspondence

- `main.tex:417–420`: `Papers.arxiv_2306_13282.infiniteCycleSumGraph`,
  `Papers.arxiv_2306_13282.not_isAcyclic_infiniteCycleSumGraph`,
  `Papers.arxiv_2306_13282.odw_infiniteCycleSumGraph`,
  `Papers.arxiv_2306_13282.glc_infiniteCycleSumGraph`,
  `Papers.arxiv_2306_13282.mainthm3_infinite_odw_counterexample`.
- `main.tex:245, 524, 648`:
  `Papers.arxiv_2306_13282.starArmGraph`, `Papers.arxiv_2306_13282.isTree_starArmGraph`,
  `Papers.arxiv_2306_13282.cycleToStarArm`,
  `Papers.arxiv_2306_13282.isGraphQuasiIsometry_cycleGraph_471`,
  `Papers.arxiv_2306_13282.le_odw_cycleGraph_471`,
  `Papers.arxiv_2306_13282.quasitobags_missing_factor_counterexample`.
- `main.tex:667–672, 698–712`:
  `Papers.arxiv_2306_13282.isAcyclic_twoEdges`,
  `Papers.arxiv_2306_13282.bottleneckConstant_twoEdges`,
  `Papers.arxiv_2306_13282.odw_twoEdges`,
  `Papers.arxiv_2306_13282.manning_disconnected_counterexample`.

## Formalization notes

- `main.tex:417–420`: `⌊odw(G)/2⌋` requires `G.odw ≠ ⊤` in any finite-path reading.
- `main.tex:245, 524, 648`: `L(L + C + 1) + C` omits the `L` factor on `C` (`L(L + 2C + 1)`).
- `main.tex:667–672, 698–712`: `manning2` and `tomanning` omit the `G.Connected` hypothesis.
-/

public section

namespace Papers.arxiv_2306_13282

open SimpleGraph

/-! ### 1. Source-Statement Divergence 1: Infinite Cycles and `odw = ⊤` -/

section InfiniteCycleSum

/-- Disjoint union of `cycleGraph (n + 3)` over all `n : ℕ` on `Σ n : ℕ, Fin (n + 3)`. -/
def infiniteCycleSumGraph : SimpleGraph (Σ n : ℕ, Fin (n + 3)) where
  Adj x y := ∃ h : x.1 = y.1, (cycleGraph (y.1 + 3)).Adj (h ▸ x.2) y.2
  symm := ⟨by
    rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ ⟨h, hadj⟩; dsimp at h hadj; subst h; exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro ⟨n, x⟩ ⟨_, hadj⟩; exact (cycleGraph (n + 3)).loopless.irrefl x hadj⟩

/-- Definitional expansion of `Papers.arxiv_2306_13282.infiniteCycleSumGraph`. -/
theorem infiniteCycleSumGraph_def :
    infiniteCycleSumGraph =
      { Adj := fun x y ↦ ∃ h : x.1 = y.1, (cycleGraph (y.1 + 3)).Adj (h ▸ x.2) y.2
        symm := ⟨by
          rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ ⟨h, hadj⟩; dsimp at h hadj; subst h; exact ⟨rfl, hadj.symm⟩⟩
        loopless := ⟨by
          rintro ⟨n, x⟩ ⟨_, hadj⟩; exact (cycleGraph (n + 3)).loopless.irrefl x hadj⟩ } := by
  unfold infiniteCycleSumGraph
  rfl

/-- Definitional expansion of `Papers.arxiv_2306_13282.infiniteCycleSumGraph` adjacency. -/
theorem infiniteCycleSumGraph_adj_def (x y : Σ n : ℕ, Fin (n + 3)) :
    infiniteCycleSumGraph.Adj x y =
      ∃ h : x.1 = y.1, (cycleGraph (y.1 + 3)).Adj (h ▸ x.2) y.2 := by
  unfold infiniteCycleSumGraph
  rfl

/-- Adjacency characterization for `Papers.arxiv_2306_13282.infiniteCycleSumGraph` on sigma
pairs. -/
@[simp, grind =]
theorem infiniteCycleSumGraph_adj_iff {n₁ n₂ : ℕ} {x₁ : Fin (n₁ + 3)} {x₂ : Fin (n₂ + 3)} :
    infiniteCycleSumGraph.Adj ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ ↔
      ∃ h : n₁ = n₂, (cycleGraph (n₂ + 3)).Adj (h ▸ x₁) x₂ := by
  unfold infiniteCycleSumGraph
  exact Iff.rfl

/-- Positive and negative adjacency witnesses on the `[Nontrivial]` graph
`infiniteCycleSumGraph`. -/
theorem infiniteCycleSumGraph_adj_witnesses :
    infiniteCycleSumGraph.Adj ⟨0, 0⟩ ⟨0, 1⟩ ∧ ¬ infiniteCycleSumGraph.Adj ⟨0, 0⟩ ⟨1, 0⟩ := by
  refine ⟨⟨rfl, by decide⟩, ?_⟩
  rintro ⟨h, _⟩
  exact absurd h (by decide)

/-- Canonical graph embedding of `cycleGraph (n + 3)` as the `n`-th component of
`infiniteCycleSumGraph`. -/
def infiniteCycleEmbedding (n : ℕ) : cycleGraph (n + 3) ↪g infiniteCycleSumGraph :=
  ⟨(⟨fun x ↦ (⟨n, x⟩ : Σ m : ℕ, Fin (m + 3)),
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ :
        Fin (n + 3) ↪ Σ m : ℕ, Fin (m + 3)),
    fun {_ _} ↦
      ⟨fun h ↦ let ⟨rfl, h'⟩ := infiniteCycleSumGraph_adj_iff.mp h; h',
       fun h ↦ infiniteCycleSumGraph_adj_iff.mpr ⟨rfl, h⟩⟩⟩

/-- Definitional expansion of `Papers.arxiv_2306_13282.infiniteCycleEmbedding`. -/
theorem infiniteCycleEmbedding_def (n : ℕ) :
    infiniteCycleEmbedding n =
      ⟨(⟨fun x ↦ (⟨n, x⟩ : Σ m : ℕ, Fin (m + 3)),
          fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ :
            Fin (n + 3) ↪ Σ m : ℕ, Fin (m + 3)),
        fun {_ _} ↦
          ⟨fun h ↦ let ⟨rfl, h'⟩ := infiniteCycleSumGraph_adj_iff.mp h; h',
           fun h ↦ infiniteCycleSumGraph_adj_iff.mpr ⟨rfl, h⟩⟩⟩ := by
  unfold infiniteCycleEmbedding
  rfl

/-- Evaluation of `Papers.arxiv_2306_13282.infiniteCycleEmbedding`. -/
@[simp, grind =]
theorem infiniteCycleEmbedding_apply (n : ℕ) (x : Fin (n + 3)) :
    infiniteCycleEmbedding n x = ⟨n, x⟩ := by
  unfold infiniteCycleEmbedding
  rfl

private lemma exists_walk_cycleGraph_of_infiniteCycleSumGraph
    {a b : Σ n : ℕ, Fin (n + 3)} (w : infiniteCycleSumGraph.Walk a b) :
    ∃ h : a.1 = b.1, ∃ q : (cycleGraph (b.1 + 3)).Walk (h ▸ a.2) b.2, q.length = w.length := by
  induction w with
  | nil => exact ⟨rfl, .nil, rfl⟩
  | @cons u v z hadj rest ih =>
    rcases u with ⟨n₁, x₁⟩; rcases v with ⟨n₂, x₂⟩; rcases z with ⟨n₃, x₃⟩
    obtain ⟨huv, hadj'⟩ := infiniteCycleSumGraph_adj_iff.mp hadj
    obtain ⟨hvz, q, hlen⟩ := ih
    dsimp only at huv hvz hadj'; subst huv hvz
    exact ⟨rfl, Walk.cons hadj' q, by simp [hlen]⟩

/-- Every component embedding `infiniteCycleEmbedding n` preserves extended graph distance. -/
theorem edist_infiniteCycleSumGraph_eq (n : ℕ) (u v : Fin (n + 3)) :
    (cycleGraph (n + 3)).edist u v = infiniteCycleSumGraph.edist ⟨n, u⟩ ⟨n, v⟩ := by
  refine le_antisymm ?_ ((infiniteCycleEmbedding n).toHom.edist_le u v)
  refine le_iInf fun w ↦ ?_
  obtain ⟨_, q, hlen⟩ := exists_walk_cycleGraph_of_infiniteCycleSumGraph w
  change (cycleGraph (n + 3)).Walk u v at q
  exact (edist_le q).trans_eq (congrArg Nat.cast hlen)

/-- `infiniteCycleSumGraph` is not acyclic (it contains `cycleGraph 3`). -/
theorem not_isAcyclic_infiniteCycleSumGraph : ¬ infiniteCycleSumGraph.IsAcyclic := fun h ↦
  (h.embedding (infiniteCycleEmbedding 0)) (cycleGraph.cycle 0) cycleGraph.isCycle_cycle

/-- `infiniteCycleSumGraph` has infinite outer diameter-width (`odw = ⊤`). -/
theorem odw_infiniteCycleSumGraph : infiniteCycleSumGraph.odw = ⊤ := by
  by_contra hne
  cases hd : infiniteCycleSumGraph.odw with
  | top => exact hne hd
  | coe d =>
    have hodw_sum : infiniteCycleSumGraph.HasOuterDiameterWidthLe d := odw_le_iff.mp hd.le
    let n : ℕ := 3 * d + 1
    have hodw_le : (cycleGraph (n + 3)).odw ≤ d := odw_le_iff.mpr <|
      HasOuterDiameterWidthLe.of_isometric_embedding (infiniteCycleEmbedding n)
        (edist_infiniteCycleSumGraph_eq n) hodw_sum
    let C := SimpleCycle.ofWalk (cycleGraph.cycle n) cycleGraph.isCycle_cycle
    have hlen : (C.length : ℕ∞) ≤ 3 * (cycleGraph (n + 3)).odw :=
      (isGeodesicCycle_cycleGraph_cycle n).length_le_three_mul_odw
    have hlen_eq : C.length = n + 3 := by
      simp only [C, SimpleCycle.length_ofWalk, cycleGraph.length_cycle]
    rw [hlen_eq] at hlen
    have hbound : ((n + 3 : ℕ) : ℕ∞) ≤ ((3 * d : ℕ) : ℕ∞) := by
      calc ((n + 3 : ℕ) : ℕ∞)
          ≤ 3 * (cycleGraph (n + 3)).odw := hlen
        _ ≤ 3 * (d : ℕ∞) := by gcongr
        _ = ((3 * d : ℕ) : ℕ∞) := by norm_cast
    rw [Nat.cast_le] at hbound; dsimp only [n] at hbound; omega

/-- `infiniteCycleSumGraph` has unbounded geodesic loaded cycle load (`glc = ⊤`). -/
theorem glc_infiniteCycleSumGraph : glc infiniteCycleSumGraph = ⊤ := by
  have hle_all : ∀ n : ℕ, ((n + 3 : ℕ) : ℕ∞) ≤ glc infiniteCycleSumGraph := by
    intro n
    let f := infiniteCycleEmbedding n
    let c₀ := cycleGraph.cycle n
    let C₀ : SimpleCycle (cycleGraph (n + 3)) := SimpleCycle.ofWalk c₀ cycleGraph.isCycle_cycle
    let C : SimpleCycle infiniteCycleSumGraph :=
      SimpleCycle.ofWalk (c₀.map f.toHom) (cycleGraph.isCycle_cycle.map f.injective)
    have hdist_eq : ∀ a b : Fin (n + 3),
        infiniteCycleSumGraph.dist (f a) (f b) = (cycleGraph (n + 3)).dist a b := fun a b ↦ by
      have hr₀ : (cycleGraph (n + 3)).Reachable a b := connected_cycleGraph_add_one a b
      have hr : infiniteCycleSumGraph.Reachable (f a) (f b) := hr₀.map f.toHom
      exact Nat.cast_injective <| by
        rw [hr.coe_dist_eq_edist, hr₀.coe_dist_eq_edist]
        exact (edist_infiniteCycleSumGraph_eq n a b).symm
    have hC_geo : IsGeodesicCycle C := by
      rw [isGeodesicCycle_iff]
      intro u hu v hv
      refine le_antisymm (dist_le_cycleDist hu hv) ?_
      rw [mem_cycleVerts_ofWalk_iff, Walk.support_map, List.mem_map] at hu hv
      obtain ⟨a, _, rfl⟩ := hu; obtain ⟨b, _, rfl⟩ := hv
      change cycleDist C (f a) (f b) ≤ infiniteCycleSumGraph.dist (f a) (f b)
      rw [hdist_eq a b]
      rcases eq_or_ne a b with rfl | hab
      · simp
      · have mem₀ : ∀ x : Fin (n + 3), x ∈ cycleVerts C₀ := fun x ↦
          (mem_cycleVerts_ofWalk_iff c₀ cycleGraph.isCycle_cycle).mpr
            (cycleGraph.mem_support_cycle x)
        obtain ⟨P, Q, hP, hQ, _, _, _, _, _, huniq⟩ :=
          exists_compl_arc C₀ (mem₀ a) (mem₀ b) hab
        have map_arc : ∀ {R : (cycleGraph (n + 3)).Walk a b}, IsCycleArc C₀ R →
            IsCycleArc C (R.map f.toHom) := fun hR ↦ by
          refine isCycleArc_iff.mpr ⟨hR.isPath.map f.injective, f.injective.ne hR.ne, ?_⟩
          intro e he; rw [Walk.edges_map, List.mem_map] at he
          obtain ⟨e', he'R, rfl⟩ := he
          rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map]
          exact List.mem_map_of_mem <|
            (SimpleCycle.mem_edges_ofWalk_iff c₀ cycleGraph.isCycle_cycle e').mp (hR.mem_edges he'R)
        have hP' : cycleDist C (f a) (f b) ≤ P.length :=
          (cycleDist_le_length_of_isCycleArc (map_arc hP)).trans_eq (Walk.length_map _ _)
        have hQ' : cycleDist C (f a) (f b) ≤ Q.length :=
          (cycleDist_le_length_of_isCycleArc (map_arc hQ)).trans_eq (Walk.length_map _ _)
        rw [isGeodesicCycle_iff.mp (isGeodesicCycle_cycleGraph_cycle n) a (mem₀ a) b (mem₀ b),
          cycleDist_eq_min_of_arcs C₀ hP hQ huniq]
        exact le_min hP' hQ'
    have hCF := (isGeodesicLoadedCycle_edges_iff C).mpr hC_geo
    have hcard : C.edges.card = n + 3 := by
      rw [← SimpleCycle.length_def, SimpleCycle.length_ofWalk, Walk.length_map,
        cycleGraph.length_cycle]
    simpa [hcard] using le_glc_of_isGeodesicLoadedCycle hCF
  by_contra hne
  cases hg : glc infiniteCycleSumGraph with
  | top => exact hne hg
  | coe k => have hk := hle_all k; rw [hg, Nat.cast_le] at hk; omega

/-- **Source-Statement Divergence 1 witness (`main.tex:417–420`)**:
`infiniteCycleSumGraph` has cycles and satisfies `odw = ⊤` and `glc = ⊤`, while every simple
cycle `C` and every cycle arc `P` of `C` has finite length strictly below
`infiniteCycleSumGraph.odw = ⊤`, refuting an unguarded `\label{mainthm3}` claim requiring a cycle
containing two edge-disjoint paths of length `⌊odw(G)/2⌋`. -/
theorem mainthm3_infinite_odw_counterexample :
    ¬ infiniteCycleSumGraph.IsAcyclic ∧
      infiniteCycleSumGraph.odw = ⊤ ∧
      glc infiniteCycleSumGraph = ⊤ ∧
      (∀ C : SimpleCycle infiniteCycleSumGraph,
        (C.length : ℕ∞) < infiniteCycleSumGraph.odw) ∧
      (∀ (C : SimpleCycle infiniteCycleSumGraph) (u p : Σ n : ℕ, Fin (n + 3))
        (P : infiniteCycleSumGraph.Walk u p),
        IsCycleArc C P → (P.length : ℕ∞) < infiniteCycleSumGraph.odw) :=
  ⟨not_isAcyclic_infiniteCycleSumGraph, odw_infiniteCycleSumGraph,
    glc_infiniteCycleSumGraph,
    fun C ↦ odw_infiniteCycleSumGraph ▸ ENat.natCast_lt_top C.length,
    fun _ _ _ P _ ↦ odw_infiniteCycleSumGraph ▸ ENat.natCast_lt_top P.length⟩

end InfiniteCycleSum

/-! ### 2. Source-Statement Divergence 2: Missing `L` Factor on `C` in `\label{quasitobags}` -/

section StarArmAndQuasiToBags

/-- Subdivided star graph on `Option (Fin k × Fin len)` with root center `none` adjacent to
`some (i, 0)` on each of the `k` arms and consecutive vertices along each arm adjacent. -/
def starArmGraph (k len : ℕ) : SimpleGraph (Option (Fin k × Fin len)) where
  Adj
    | none, none => False
    | none, some (_, j) => j.1 = 0
    | some (_, j), none => j.1 = 0
    | some (i₁, j₁), some (i₂, j₂) => i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)
  symm := ⟨fun x y h ↦ by
    rcases x with _ | ⟨i₁, j₁⟩ <;> rcases y with _ | ⟨i₂, j₂⟩ <;>
      first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with _ | ⟨i, j⟩ <;>
      [exact h; exact (by omega : ¬ (j.1 + 1 = j.1 ∨ j.1 + 1 = j.1)) h.2]⟩

/-- Definitional expansion of `Papers.arxiv_2306_13282.starArmGraph`. -/
theorem starArmGraph_def (k len : ℕ) :
    starArmGraph k len =
      { Adj := fun
          | none, none => False
          | none, some (_, j) => j.1 = 0
          | some (_, j), none => j.1 = 0
          | some (i₁, j₁), some (i₂, j₂) => i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)
        symm := ⟨fun x y h ↦ by
          rcases x with _ | ⟨i₁, j₁⟩ <;> rcases y with _ | ⟨i₂, j₂⟩ <;>
            first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun x h ↦ by
          rcases x with _ | ⟨i, j⟩ <;>
            [exact h; exact (by omega : ¬ (j.1 + 1 = j.1 ∨ j.1 + 1 = j.1)) h.2]⟩ } := by
  unfold starArmGraph
  rfl

/-- No self-loop at the center `none` of `starArmGraph k len`. -/
@[grind =]
theorem starArmGraph_adj_none_none (k len : ℕ) :
    (starArmGraph k len).Adj none none ↔ False := by
  unfold starArmGraph
  exact Iff.rfl

/-- Adjacency between the center `none` and an arm vertex `some (i, j)` in `starArmGraph k len`. -/
@[simp, grind =]
theorem starArmGraph_adj_none_some {k len : ℕ} (i : Fin k) (j : Fin len) :
    (starArmGraph k len).Adj none (some (i, j)) ↔ j.1 = 0 := by
  unfold starArmGraph
  exact Iff.rfl

/-- Adjacency between an arm vertex `some (i, j)` and the center `none` in
`starArmGraph k len`. -/
@[simp, grind =]
theorem starArmGraph_adj_some_none {k len : ℕ} (i : Fin k) (j : Fin len) :
    (starArmGraph k len).Adj (some (i, j)) none ↔ j.1 = 0 := by
  unfold starArmGraph
  exact Iff.rfl

/-- Adjacency between two arm vertices in `starArmGraph k len`. -/
@[simp, grind =]
theorem starArmGraph_adj_some_some {k len : ℕ} (i₁ i₂ : Fin k) (j₁ j₂ : Fin len) :
    (starArmGraph k len).Adj (some (i₁, j₁)) (some (i₂, j₂)) ↔
      i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) := by
  unfold starArmGraph
  exact Iff.rfl

/-- General adjacency characterization for `Papers.arxiv_2306_13282.starArmGraph`. -/
theorem starArmGraph_adj_iff {k len : ℕ} (x y : Option (Fin k × Fin len)) :
    (starArmGraph k len).Adj x y ↔
      (x = none ∧ ∃ i : Fin k, ∃ j : Fin len, y = some (i, j) ∧ j.1 = 0) ∨
      (y = none ∧ ∃ i : Fin k, ∃ j : Fin len, x = some (i, j) ∧ j.1 = 0) ∨
      (∃ i : Fin k, ∃ j₁ j₂ : Fin len, x = some (i, j₁) ∧ y = some (i, j₂) ∧
        (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)) := by
  rcases x with _ | ⟨i₁, j₁⟩ <;> rcases y with _ | ⟨i₂, j₂⟩
  · simp
  · simp
  · simp
  · simp only [starArmGraph_adj_some_some, reduceCtorEq, false_and, Option.some.injEq,
      Prod.mk.injEq, false_or]
    refine ⟨fun ⟨hi, hj⟩ ↦ ⟨i₁, j₁, j₂, ⟨rfl, rfl⟩, ⟨hi.symm, rfl⟩, hj⟩, ?_⟩
    rintro ⟨i, k₁, k₂, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hk⟩
    exact ⟨rfl, hk⟩

/-- Positive and negative adjacency witnesses on the `[Nontrivial]` tree `starArmGraph 5 13`. -/
theorem starArmGraph_adj_witnesses :
    (starArmGraph 5 13).Adj none (some (0, 0)) ∧
      ¬ (starArmGraph 5 13).Adj (some (0, 0)) (some (1, 0)) := by
  simp

private def starArmDepth {k len : ℕ} : Option (Fin k × Fin len) → ℕ
  | none => 0
  | some (_, j) => j.1 + 1

private lemma starArmDepth_unique_le {k len : ℕ} :
    ∀ ⦃v u w : Option (Fin k × Fin len)⦄,
      (starArmGraph k len).Adj v u → (starArmGraph k len).Adj v w →
      starArmDepth u ≤ starArmDepth v → starArmDepth w ≤ starArmDepth v → u = w := by
  intro v u w hvu hvw hu hv
  rcases v with _ | ⟨i, j⟩
  · rcases u with _ | ⟨iu, ju⟩
    · exact False.elim ((starArmGraph_adj_none_none k len).mp hvu)
    · simp only [starArmDepth] at hu; omega
  · rcases u with _ | ⟨iu, ju⟩ <;> rcases w with _ | ⟨iw, jw⟩
    · rfl
    · simp only [starArmGraph_adj_some_none] at hvu
      simp only [starArmGraph_adj_some_some] at hvw
      simp only [starArmDepth] at hv; omega
    · simp only [starArmGraph_adj_some_some] at hvu
      simp only [starArmGraph_adj_some_none] at hvw
      simp only [starArmDepth] at hu; omega
    · simp only [starArmGraph_adj_some_some] at hvu hvw
      simp only [starArmDepth] at hu hv
      have hju : ju = jw := Fin.ext (by omega)
      subst hju; rw [← hvu.1, ← hvw.1]

private def starArmToRootWalk {k len : ℕ} (i : Fin k) :
    ∀ (m : ℕ) (hm : m < len), (starArmGraph k len).Walk (some (i, ⟨m, hm⟩)) none
  | 0, _ => Walk.cons (by simp) Walk.nil
  | m + 1, hm =>
    have hm' : m < len := Nat.lt_of_succ_lt hm
    Walk.cons (by simp) (starArmToRootWalk i m hm')

private lemma starArmToRootWalk_length {k len : ℕ} (i : Fin k) (m : ℕ) (hm : m < len) :
    (starArmToRootWalk i m hm).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [starArmToRootWalk, ih]

private lemma connected_starArmGraph (k len : ℕ) : (starArmGraph k len).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  have to_root : ∀ z : Option (Fin k × Fin len), (starArmGraph k len).Reachable z none
    | none => .refl _
    | some (i, j) => ⟨starArmToRootWalk i j.1 j.2⟩
  exact (to_root x).trans (to_root y).symm

/-- For every `k` and `len`, `starArmGraph k len` is a tree. -/
theorem isTree_starArmGraph {k len : ℕ} :
    (starArmGraph k len).IsTree :=
  ⟨connected_starArmGraph k len,
    isAcyclic_of_forall_adj_le_eq starArmDepth starArmDepth_unique_le⟩

private lemma starArmDepth_le_add_one_of_adj {k len : ℕ} {a b : Option (Fin k × Fin len)}
    (hab : (starArmGraph k len).Adj a b) : starArmDepth a ≤ starArmDepth b + 1 := by
  rcases a with _ | ⟨ia, ja⟩ <;> rcases b with _ | ⟨ib, jb⟩ <;>
    simp_all [starArmDepth]; omega

private lemma starArmDepth_le_add_length {k len : ℕ} {u v : Option (Fin k × Fin len)}
    (w : (starArmGraph k len).Walk u v) : starArmDepth u ≤ starArmDepth v + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj rest ih =>
    have h1 := starArmDepth_le_add_one_of_adj hadj
    simp only [Walk.length_cons]
    omega

private lemma mem_support_none_of_ne_arm {k len : ℕ} {u v : Option (Fin k × Fin len)}
    (w : (starArmGraph k len).Walk u v) (hnone : none ∉ w.support) :
    ∀ {i₁ i₂ : Fin k} {j₁ j₂ : Fin len}, u = some (i₁, j₁) → v = some (i₂, j₂) → i₁ = i₂ := by
  induction w with
  | nil =>
    intro i₁ i₂ j₁ j₂ hu hv
    exact congrArg Prod.fst (Option.some.inj (hu.symm.trans hv))
  | @cons a b c hadj rest ih =>
    intro i₁ i₂ j₁ j₂ ha hc
    subst ha
    rcases b with _ | ⟨ib, jb⟩
    · exact absurd (List.mem_cons_of_mem _ rest.start_mem_support) hnone
    · exact ((starArmGraph_adj_some_some _ _ _ _).mp hadj).1.trans
        (ih (fun hm ↦ hnone (List.mem_cons_of_mem _ hm)) rfl hc)

private lemma starArmGraph_dist_root_le {k len : ℕ} (x : Option (Fin k × Fin len)) :
    (starArmGraph k len).dist x none ≤ starArmDepth x := by
  rcases x with _ | ⟨i, j⟩
  · simp [starArmDepth]
  · exact (dist_le (starArmToRootWalk i j.1 j.2)).trans_eq (starArmToRootWalk_length i j.1 j.2)

/-- In `starArmGraph 5 13`, any two vertices are at distance at most `26`. -/
theorem starArmGraph_five_thirteen_dist_le (x y : Option (Fin 5 × Fin 13)) :
    (starArmGraph 5 13).dist x y ≤ 26 := by
  have hdepth : ∀ z : Option (Fin 5 × Fin 13), starArmDepth z ≤ 13 := fun z ↦ by
    rcases z with _ | ⟨_, j⟩ <;> [simp [starArmDepth]; (simp only [starArmDepth]; omega)]
  have htri : (starArmGraph 5 13).dist x y ≤
      (starArmGraph 5 13).dist x none + (starArmGraph 5 13).dist none y :=
    (connected_starArmGraph 5 13).dist_triangle
  rw [dist_comm (G := starArmGraph 5 13) (u := none) (v := y)] at htri
  have hdx := starArmGraph_dist_root_le x; have hdy := starArmGraph_dist_root_le y
  have hx := hdepth x; have hy := hdepth y
  omega

/-- In `starArmGraph 5 13`, any two distinct arm tips lie at exact distance `26`. -/
theorem starArmGraph_five_thirteen_dist_tips {i₁ i₂ : Fin 5} (hne : i₁ ≠ i₂) :
    (starArmGraph 5 13).dist (some (i₁, ⟨12, by decide⟩)) (some (i₂, ⟨12, by decide⟩)) = 26 := by
  refine le_antisymm (starArmGraph_five_thirteen_dist_le _ _) ?_
  obtain ⟨w, hw⟩ := (connected_starArmGraph 5 13).exists_walk_length_eq_dist
    (some (i₁, ⟨12, by decide⟩)) (some (i₂, ⟨12, by decide⟩))
  have hnone : none ∈ w.support := by
    by_contra hno
    exact hne (mem_support_none_of_ne_arm w hno rfl rfl)
  have hlen : (w.takeUntil none hnone).length + (w.dropUntil none hnone).length = w.length := by
    rw [← Walk.length_append, w.take_spec hnone]
  have hw₁ := starArmDepth_le_add_length (w.takeUntil none hnone)
  have hw₂ := starArmDepth_le_add_length (w.dropUntil none hnone).reverse
  simp only [starArmDepth, Walk.length_reverse] at hw₁ hw₂
  omega

private def starArmDownWalk {k len : ℕ} (i : Fin k) :
    ∀ (m c : ℕ) (hm : m < len), c ≤ m →
      (starArmGraph k len).Walk (some (i, ⟨m, hm⟩)) (some (i, ⟨m - c, by omega⟩))
  | _, 0, _, _ => Walk.nil
  | m, c + 1, hm, hc =>
    have hm' : m - 1 < len := by omega
    have hadj : (starArmGraph k len).Adj (some (i, ⟨m, hm⟩)) (some (i, ⟨m - 1, hm'⟩)) := by
      rw [starArmGraph_adj_some_some]; refine ⟨rfl, Or.inr ?_⟩; dsimp only; omega
    Walk.cons hadj ((starArmDownWalk i (m - 1) c hm' (by omega)).copy rfl
      (congrArg (fun t : Fin len ↦ some (i, t)) (Fin.ext (by dsimp only; omega))))

private lemma starArmDownWalk_length {k len : ℕ} (i : Fin k) (m c : ℕ) (hm : m < len)
    (hc : c ≤ m) : (starArmDownWalk i m c hm hc).length = c := by
  induction c generalizing m with
  | zero => rfl
  | succ c ih => simp only [starArmDownWalk, Walk.length_cons, Walk.length_copy]; rw [ih]

/-- Coverage in `starArmGraph 5 13`: every vertex lies within distance `13` of some arm tip. -/
theorem starArmGraph_five_thirteen_cover (y : Option (Fin 5 × Fin 13)) :
    ∃ i : Fin 5, (starArmGraph 5 13).dist (some (i, ⟨12, by decide⟩)) y ≤ 13 := by
  rcases y with _ | ⟨i, ⟨jv, hj⟩⟩
  · refine ⟨0, ?_⟩
    exact (dist_le (starArmToRootWalk (k := 5) (len := 13) 0 12 (by decide))).trans_eq
      (starArmToRootWalk_length 0 12 (by decide))
  · refine ⟨i, ?_⟩
    let w : (starArmGraph 5 13).Walk
        (some (i, ⟨12, by decide⟩)) (some (i, ⟨jv, hj⟩)) :=
      (starArmDownWalk (k := 5) (len := 13) i 12 (12 - jv) (by decide) (by omega)).copy
        rfl (congrArg (fun t : Fin 13 ↦ some (i, t)) (Fin.ext (by dsimp only; omega)))
    have hw_len : w.length = 12 - jv := by
      dsimp only [w]; rw [Walk.length_copy, starArmDownWalk_length]
    exact (dist_le w).trans (by omega)

/-- Map from `cycleGraph 471` to `starArmGraph 5 13` sending `v` to the tip of arm `v.1 / 95`. -/
def cycleToStarArm (v : Fin 471) : Option (Fin 5 × Fin 13) :=
  some (⟨v.1 / 95, by omega⟩, ⟨12, by decide⟩)

/-- Definitional expansion of `Papers.arxiv_2306_13282.cycleToStarArm`. -/
theorem cycleToStarArm_def (v : Fin 471) :
    cycleToStarArm v = some (⟨v.1 / 95, by omega⟩, ⟨12, by decide⟩) := by
  unfold cycleToStarArm
  rfl

/-- Evaluation of `Papers.arxiv_2306_13282.cycleToStarArm`. -/
@[simp, grind =]
theorem cycleToStarArm_apply (v : Fin 471) :
    cycleToStarArm v = some (⟨v.1 / 95, by omega⟩, ⟨12, by decide⟩) := by
  unfold cycleToStarArm
  rfl

private def cycleForwardWalk (n : ℕ) (u : Fin (n + 3)) :
    ∀ k : ℕ, (cycleGraph (n + 3)).Walk u (u + ⟨k % (n + 3), Nat.mod_lt k (by omega)⟩)
  | 0 => Walk.nil.copy rfl (by apply Fin.ext; simp)
  | k + 1 =>
    (Walk.cons (TauCeti.cycleGraph_adj_add_one (by omega) u)
      (cycleForwardWalk n (u + 1) k)).copy rfl (by
        apply Fin.ext
        simp only [Fin.val_add]
        have h1 : (1 : Fin (n + 3)).val = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mod_mod]
        congr 1; omega)

private lemma cycleForwardWalk_length (n : ℕ) (u : Fin (n + 3)) (k : ℕ) :
    (cycleForwardWalk n u k).length = k := by
  induction k generalizing u with
  | zero => simp [cycleForwardWalk]
  | succ k ih => simp only [cycleForwardWalk, Walk.length_copy, Walk.length_cons]; rw [ih]

/-- Forward step distance bound along `cycleGraph (n + 3)`. -/
theorem cycleGraph_dist_add_le (n : ℕ) (u : Fin (n + 3)) (k : ℕ) :
    (cycleGraph (n + 3)).dist u (u + ⟨k % (n + 3), Nat.mod_lt k (by omega)⟩) ≤ k :=
  (dist_le (cycleForwardWalk n u k)).trans_eq (cycleForwardWalk_length n u k)

private lemma fin_add_sub_mod_eq {m : ℕ} (hm : 0 < m) (u v : Fin m) :
    u + ⟨(v.1 + m - u.1) % m, Nat.mod_lt _ hm⟩ = v := by
  apply Fin.ext
  rw [Fin.val_add, Nat.add_mod_mod]
  have hu : u.1 < m := u.2; have hv : v.1 < m := v.2
  rw [show u.1 + (v.1 + m - u.1) = v.1 + m by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt hv

/-- Analytic shortest-arc upper bound on `(cycleGraph 471).dist u v`. -/
theorem cycleGraph_471_dist_le_min (u v : Fin 471) :
    (cycleGraph 471).dist u v ≤ min ((v.1 + 471 - u.1) % 471) ((u.1 + 471 - v.1) % 471) := by
  have step : ∀ a b : Fin 471, (cycleGraph 471).dist a b ≤ (b.1 + 471 - a.1) % 471 := fun a b ↦ by
    have h := cycleGraph_dist_add_le 468 a ((b.1 + 471 - a.1) % 471)
    have heq : (⟨((b.1 + 471 - a.1) % 471) % 471, Nat.mod_lt _ (by omega)⟩ : Fin 471) =
        ⟨(b.1 + 471 - a.1) % 471, Nat.mod_lt _ (by omega)⟩ := Fin.ext (Nat.mod_mod _ _)
    rwa [heq, fin_add_sub_mod_eq (by omega) a b] at h
  exact le_min (step u v) (by rw [dist_comm]; exact step v u)

private lemma mod_sub_eq_sub_of_le {m a b : ℕ} (hab : a ≤ b) (hb : b < m) :
    (b + m - a) % m = b - a := by
  rw [show b + m - a = (b - a) + m by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Analytic diameter bound `(cycleGraph 471).dist u v ≤ 235` (zero `decide` on `Fin 471`). -/
theorem cycleGraph_471_dist_le_235 (u v : Fin 471) : (cycleGraph 471).dist u v ≤ 235 := by
  refine (cycleGraph_471_dist_le_min u v).trans ?_
  rcases lt_trichotomy u.1 v.1 with huv | huv | hvu
  · have h1 := mod_sub_eq_sub_of_le huv.le v.2
    have h2 : (u.1 + 471 - v.1) % 471 = 471 - (v.1 - u.1) := by
      rw [show u.1 + 471 - v.1 = 471 - (v.1 - u.1) by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  · have h1 := mod_sub_eq_sub_of_le huv.le v.2
    rw [h1]; omega
  · have h1 : (v.1 + 471 - u.1) % 471 = 471 - (u.1 - v.1) := by
      rw [show v.1 + 471 - u.1 = 471 - (u.1 - v.1) by omega]; exact Nat.mod_eq_of_lt (by omega)
    have h2 := mod_sub_eq_sub_of_le hvu.le u.2
    rw [h1, h2]; omega

/-- Analytic block-diameter bound: vertices in the same `95`-element fiber of `cycleToStarArm`
have distance at most `94` in `cycleGraph 471`. -/
theorem cycleGraph_471_dist_le_of_div_eq {u v : Fin 471} (hdiv : u.1 / 95 = v.1 / 95) :
    (cycleGraph 471).dist u v ≤ 94 := by
  refine (cycleGraph_471_dist_le_min u v).trans ?_
  rcases le_total u.1 v.1 with huv | hvu
  · have h1 := mod_sub_eq_sub_of_le huv v.2
    exact (min_le_left _ _).trans (h1 ▸ (by omega : v.1 - u.1 ≤ 94))
  · have h2 := mod_sub_eq_sub_of_le hvu u.2
    exact (min_le_right _ _).trans (h2 ▸ (by omega : u.1 - v.1 ≤ 94))

/-- `cycleToStarArm` is a `(5, 21)`-quasi-isometry from `cycleGraph 471` onto the tree
`starArmGraph 5 13`. -/
theorem isGraphQuasiIsometry_cycleGraph_471 :
    IsGraphQuasiIsometry (cycleGraph 471) (starArmGraph 5 13) 5 21 cycleToStarArm := by
  rw [isGraphQuasiIsometry_iff_of_connected
    (connected_cycleGraph_add_one : (cycleGraph 471).Connected) (connected_starArmGraph 5 13)]
  refine ⟨by norm_num, by norm_num, fun u v ↦ ?_, fun y ↦ ?_⟩
  · by_cases hdiv : u.1 / 95 = v.1 / 95
    · have htip : cycleToStarArm u = cycleToStarArm v := by
        simp only [cycleToStarArm_apply]
        rw [show (⟨u.1 / 95, by omega⟩ : Fin 5) = ⟨v.1 / 95, by omega⟩ from Fin.ext hdiv]
      have hdT : (starArmGraph 5 13).dist (cycleToStarArm u) (cycleToStarArm v) = 0 := by
        rw [htip, dist_self]
      have hdG : ((cycleGraph 471).dist u v : ℝ) ≤ 94 := by
        exact_mod_cast cycleGraph_471_dist_le_of_div_eq hdiv
      rw [hdT]; norm_num; exact ⟨by linarith, by positivity⟩
    · have hne_arm : (⟨u.1 / 95, by omega⟩ : Fin 5) ≠ ⟨v.1 / 95, by omega⟩ := fun h ↦
        hdiv (congrArg Fin.val h)
      have hdT : (starArmGraph 5 13).dist (cycleToStarArm u) (cycleToStarArm v) = 26 :=
        starArmGraph_five_thirteen_dist_tips hne_arm
      have huv_ne : u ≠ v := fun h ↦ hdiv (congrArg (fun x : Fin 471 ↦ x.1 / 95) h)
      have hdG_pos : (1 : ℝ) ≤ (cycleGraph 471).dist u v := by
        exact_mod_cast (connected_cycleGraph_add_one (n := 470)).pos_dist_of_ne huv_ne
      have hdG_le : ((cycleGraph 471).dist u v : ℝ) ≤ 235 := by
        exact_mod_cast cycleGraph_471_dist_le_235 u v
      rw [hdT]; norm_num; exact ⟨by linarith, by linarith⟩
  · obtain ⟨i, hi⟩ := starArmGraph_five_thirteen_cover y
    refine ⟨⟨95 * i.1, by omega⟩, ?_⟩
    have htip : cycleToStarArm ⟨95 * i.1, by omega⟩ = some (i, ⟨12, by decide⟩) := by
      simp only [cycleToStarArm_apply]
      rw [show (⟨(95 * i.1) / 95, by omega⟩ : Fin 5) = i from Fin.ext (by dsimp only; omega)]
    rw [htip]
    exact_mod_cast hi.trans (by omega : 13 ≤ 21)

/-- Lower bound on outer diameter-width of `cycleGraph 471`: `157 ≤ (cycleGraph 471).odw`. -/
theorem le_odw_cycleGraph_471 : (157 : ℕ∞) ≤ (cycleGraph 471).odw := by
  let C := SimpleCycle.ofWalk (cycleGraph.cycle 468) cycleGraph.isCycle_cycle
  have hlen : (C.length : ℕ∞) ≤ 3 * (cycleGraph 471).odw :=
    (isGeodesicCycle_cycleGraph_cycle 468).length_le_three_mul_odw
  have hlen_eq : C.length = 471 := by
    simp only [C, SimpleCycle.length_ofWalk, cycleGraph.length_cycle]
  rw [hlen_eq] at hlen
  cases h : (cycleGraph 471).odw with
  | top => simp
  | coe d =>
    rw [h] at hlen
    have hnat : 471 ≤ 3 * d := by exact_mod_cast hlen
    change ((157 : ℕ) : ℕ∞) ≤ (d : ℕ∞)
    rw [Nat.cast_le]; omega

/-- **Source-Statement Divergence 2 witness (`main.tex:245, 524, 648`, `\label{quasitobags}` &
`\label{quasitobags0}`)**: `cycleGraph 471` admits a `(5, 21)`-quasi-isometry onto the tree
`starArmGraph 5 13`, yet `⌊5(5 + 21 + 1) + 21⌋ = 156 < 157 ≤ (cycleGraph 471).odw`, refuting the
missing-`L` bound `odw(G) ≤ L(L + C + 1) + C`. -/
theorem quasitobags_missing_factor_counterexample :
    (starArmGraph 5 13).IsTree ∧
      IsGraphQuasiIsometry (cycleGraph 471) (starArmGraph 5 13) 5 21 cycleToStarArm ∧
      ((Nat.floor ((5 : ℝ) * (5 + 21 + 1) + 21) : ℕ) : ℕ∞) < (cycleGraph 471).odw := by
  refine ⟨isTree_starArmGraph, isGraphQuasiIsometry_cycleGraph_471, ?_⟩
  have hfloor : Nat.floor ((5 : ℝ) * (5 + 21 + 1) + 21) = 156 := by
    rw [show (5 : ℝ) * (5 + 21 + 1) + 21 = ((156 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  rw [hfloor]
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 156 < 157)) le_odw_cycleGraph_471

end StarArmAndQuasiToBags

/-! ### 3. Divergence 3: Disconnected Counterexample -/

section DisconnectedManning

universe v

private lemma exists_walk_inl_of_sum_walk {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} : ∀ {a b : V ⊕ W} (p : (G₁ ⊕g G₂).Walk a b) {x : V}
    (ha : a = .inl x), ∃ (y : V) (hb : b = .inl y),
      ∃ q : G₁.Walk x y,
        p = (q.map (Embedding.sumInl (G := G₁) (H := G₂)).toHom).copy ha.symm hb.symm := by
  intro a b p
  induction p with
  | nil => intro x ha; subst ha; exact ⟨x, rfl, .nil, rfl⟩
  | @cons u v z hadj rest ih =>
    intro x ha; subst ha
    rcases v with x' | y'
    · obtain ⟨y, hb, q, hq⟩ := ih rfl
      subst hb; refine ⟨y, rfl, Walk.cons (sum_adj_inl.mp hadj) q, ?_⟩; rw [hq]; rfl
    · exact absurd hadj (not_adj_sum_inl_inr x y')

private lemma isAcyclic_sum {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) : (G₁ ⊕g G₂).IsAcyclic := by
  intro v c hc
  rcases v with x | y
  · obtain ⟨x', hx', q, hq⟩ := exists_walk_inl_of_sum_walk c rfl
    obtain rfl : x' = x := Sum.inl.inj hx'.symm
    rw [hq] at hc; exact h₁ q (Walk.IsCycle.of_map ((Walk.isCycle_copy _ _).mp hc))
  · let c' : (G₂ ⊕g G₁).Walk (.inl y) (.inl y) := (c.map Iso.sumComm.toHom).copy rfl rfl
    have hc' : c'.IsCycle := (Walk.isCycle_copy _ _).mpr (hc.map Iso.sumComm.injective)
    obtain ⟨y', hy', q, hq⟩ := exists_walk_inl_of_sum_walk c' rfl
    obtain rfl : y' = y := Sum.inl.inj hy'.symm
    rw [hq] at hc'; exact h₂ q (Walk.IsCycle.of_map ((Walk.isCycle_copy _ _).mp hc'))

/-- The disconnected two-edge matching `pathGraph 2 ⊕g pathGraph 2` is acyclic. -/
theorem isAcyclic_twoEdges : (pathGraph 2 ⊕g pathGraph 2).IsAcyclic :=
  isAcyclic_sum (isAcyclic_pathGraph 2) (isAcyclic_pathGraph 2)

/-- `pathGraph 2 ⊕g pathGraph 2` has bottleneck constant `0`. -/
theorem bottleneckConstant_twoEdges : bottleneckConstant (pathGraph 2 ⊕g pathGraph 2) = 0 :=
  bottleneckConstant_eq_zero_of_isAcyclic isAcyclic_twoEdges

/-- `pathGraph 2 ⊕g pathGraph 2` has outer diameter-width `1`. -/
theorem odw_twoEdges : (pathGraph 2 ⊕g pathGraph 2).odw = 1 := by
  rw [odw_sum, (isTree_pathGraph_add_one 1).odw_eq_one, max_self]

/-- **Source-Statement Divergence 3 witness (`main.tex:667–672, 698–712`, `\label{manning2}` &
`\label{tomanning}`)**: `pathGraph 2 ⊕g pathGraph 2` has `HasBottleneckConstantLe 0`,
`bottleneckConstant = 0`, and `odw = 1`, yet is disconnected and admits no `(L, C)`-quasi-isometry
to any tree. -/
theorem manning_disconnected_counterexample :
    HasBottleneckConstantLe (pathGraph 2 ⊕g pathGraph 2) 0 ∧
      bottleneckConstant (pathGraph 2 ⊕g pathGraph 2) = 0 ∧
      (pathGraph 2 ⊕g pathGraph 2).odw = 1 ∧
      ¬ (pathGraph 2 ⊕g pathGraph 2).Connected ∧
      ∀ {W : Type v} (T : SimpleGraph W) (L C : ℝ) (ϕ : Fin 2 ⊕ Fin 2 → W),
        T.IsTree → ¬ IsGraphQuasiIsometry (pathGraph 2 ⊕g pathGraph 2) T L C ϕ :=
  ⟨hasBottleneckConstantLe_zero_of_isAcyclic isAcyclic_twoEdges, bottleneckConstant_twoEdges,
    odw_twoEdges, not_connected_sum,
    fun _ _ _ _ hT hQI ↦ not_connected_sum (hQI.connected_of_isTree hT)⟩

end DisconnectedManning

end Papers.arxiv_2306_13282
