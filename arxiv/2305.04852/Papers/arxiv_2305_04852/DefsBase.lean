module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Geometric, Graph, and Probabilistic Foundations for Isotonic Subgroup Selection

This module formalizes the geometric superlevel/hull infrastructure, finite weighted DAGs and
polyforests, local martingale `p`-values, and covariate-response distributional classes for
Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».supClosedBall`, `Papers.«arxiv-2305.04852».superLevelSet`:
  closed supremum-norm balls `\bar{B}_\infty(x, r)` on `Fin d → ℝ`, superlevel sets
  `\mathcal{X}_\tau(\eta)`, upper-hull characterization, and finite-hull/shadow measurability.
* `Papers.«arxiv-2305.04852».WeightedDigraph`, `Papers.«arxiv-2305.04852».IsDAG`,
  `Papers.«arxiv-2305.04852».IsPolyforest`, `Papers.«arxiv-2305.04852».IsPolyforestWeightedDAG`:
  finite weighted digraphs on `Fin m`, parents/children/leaves/roots, ancestor/descendant
  reachability, reverse topological orderings, polyforests, and `G`-lower / `G`-upper sets.
* `Papers.«arxiv-2305.04852».Sample`, `Papers.«arxiv-2305.04852».orderedLowerIndex`,
  `Papers.«arxiv-2305.04852».martingaleSum`, `Papers.«arxiv-2305.04852».pHat`:
  samples, nearest-neighbor index order, partial sums `S_k`, and local martingale `p`-values.

## Source correspondence

* Section 1 Notation (`ISS.tex` lines 365–373): `supClosedBall`, `superLevelSet`,
  `WeightedDigraph`, `IsDAG`, `IsReverseTopoOrder`, `IsPolyforest`, `IsPolyforestWeightedDAG`.
* Section 2 Methodology (`ISS.tex` lines 374–416): Definition 1 (`\label{defn:pValue}`, `pHat`),
  `orderedLowerIndex`, `martingaleSum`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

/-! ### Section 1: Euclidean / `\ell_\infty` Geometry, Upper Hulls & Superlevel Sets -/

/-- Closed supremum-norm ball `\bar{B}_\infty(x, r)` in `ℝ^d`, coinciding with
`Metric.closedBall x r` on `Fin d → ℝ`. -/
abbrev supClosedBall {d : ℕ} (x : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  Metric.closedBall x r

lemma supClosedBall_def {d : ℕ} (x : Fin d → ℝ) (r : ℝ) :
    supClosedBall x r = Metric.closedBall x r := by rfl

lemma mem_supClosedBall_iff {d : ℕ} {x z : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ supClosedBall x r ↔ ∀ j : Fin d, |z j - x j| ≤ r := by
  rw [supClosedBall, Metric.mem_closedBall, dist_pi_le_iff hr]; simp_rw [Real.dist_eq]

/-- The `\tau`-superlevel set `\mathcal{X}_\tau(\eta) = \{x \in \mathbb{R}^d : \eta(x) \ge \tau\}`.
-/
def superLevelSet {d : ℕ} (τ : ℝ) (η : (Fin d → ℝ) → ℝ) : Set (Fin d → ℝ) := {x | τ ≤ η x}

lemma superLevelSet_def {d : ℕ} (τ : ℝ) (η : (Fin d → ℝ) → ℝ) :
    superLevelSet τ η = {x | τ ≤ η x} := by rfl

@[simp]
lemma mem_superLevelSet_iff {d : ℕ} {τ : ℝ} {η : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} :
    x ∈ superLevelSet τ η ↔ τ ≤ η x := by rfl

lemma superLevelSet_antitone {d : ℕ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (η : (Fin d → ℝ) → ℝ) :
    superLevelSet τ₂ η ⊆ superLevelSet τ₁ η := fun _ hx ↦ le_trans hτ hx

lemma isUpperSet_superLevelSet_of_monotone {d : ℕ} {τ : ℝ} {η : (Fin d → ℝ) → ℝ}
    (hη : Monotone η) : IsUpperSet (superLevelSet τ η) := fun _ _ hxy hx ↦ le_trans hx (hη hxy)

lemma monotone_iff_forall_isUpperSet_superLevelSet {d : ℕ} {η : (Fin d → ℝ) → ℝ} :
    Monotone η ↔ ∀ τ : ℝ, IsUpperSet (superLevelSet τ η) :=
  ⟨fun hη _ ↦ isUpperSet_superLevelSet_of_monotone hη,
    fun h x _ hxy ↦ h (η x) hxy (mem_superLevelSet_iff.mpr le_rfl)⟩

lemma upperClosure_subset_superLevelSet_iff {d : ℕ} {τ : ℝ} {η : (Fin d → ℝ) → ℝ}
    {A : Set (Fin d → ℝ)} (hU : IsUpperSet (superLevelSet τ η)) :
    (upperClosure A : Set (Fin d → ℝ)) ⊆ superLevelSet τ η ↔ A ⊆ superLevelSet τ η :=
  ⟨fun h ↦ subset_upperClosure.trans h, fun h ↦ upperClosure_min h hU⟩

lemma isClosed_upperOrthant {d : ℕ} (z : Fin d → ℝ) : IsClosed {x : Fin d → ℝ | z ≤ x} := by
  have h_eq : {x : Fin d → ℝ | z ≤ x} = ⋂ j : Fin d, {x : Fin d → ℝ | z j ≤ x j} := by
    ext x; simp [Pi.le_def]
  rw [h_eq]; exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)

lemma isClosed_upperClosure_finset {d : ℕ} (S : Finset (Fin d → ℝ)) :
    IsClosed {x : Fin d → ℝ | ∃ z ∈ S, z ≤ x} := by
  have h_eq : {x : Fin d → ℝ | ∃ z ∈ S, z ≤ x} =
      ⋃ z ∈ (S : Set (Fin d → ℝ)), {x : Fin d → ℝ | z ≤ x} := by ext x; simp
  rw [h_eq]; exact S.finite_toSet.isClosed_biUnion fun z _ ↦ isClosed_upperOrthant z

lemma measurableSet_upperClosure_finite {d : ℕ} (S : Finset (Fin d → ℝ)) :
    MeasurableSet {x : Fin d → ℝ | ∃ z ∈ S, z ≤ x} :=
  (isClosed_upperClosure_finset S).measurableSet

lemma isClosed_lowerShadow_of_isCompact {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    IsClosed {z : Fin d → ℝ | ∃ x ∈ K, z ≤ x} := by
  rw [← isSeqClosed_iff_isClosed]; intro zn z hzn hz
  choose xn hxnK hzn_le using hzn
  obtain ⟨x, hxK, φ, hφ, hxn_lim⟩ := hK.tendsto_subseq hxnK
  exact ⟨x, hxK, fun j ↦ le_of_tendsto_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp
    (hz.comp hφ.tendsto_atTop)) ((continuous_apply j).continuousAt.tendsto.comp hxn_lim)
    (Filter.Eventually.of_forall fun k ↦ hzn_le (φ k) j)⟩

/-! ### Section 2: Finite Weighted Digraphs, DAGs, Polyforests & Reverse Topological Orderings -/

/-- A finite weighted directed graph on `Fin m`. -/
@[ext]
structure WeightedDigraph (m : ℕ) where
  /-- Directed edge set `E ⊆ Fin m × Fin m`. -/
  edges : Finset (Fin m × Fin m)
  /-- Edge weight function `w : Fin m × Fin m → ℝ`. -/
  weight : Fin m × Fin m → ℝ

instance {m : ℕ} : Inhabited (WeightedDigraph m) := ⟨⟨∅, fun _ ↦ 0⟩⟩

@[simp]
lemma WeightedDigraph.default_edges {m : ℕ} : (default : WeightedDigraph m).edges = ∅ := by rfl

@[simp]
lemma WeightedDigraph.default_weight {m : ℕ} (e : Fin m × Fin m) :
    (default : WeightedDigraph m).weight e = 0 := by rfl

/-- Parent set `\mathrm{pa}_G(i) = \{i' \in [m] : (i', i) \in E\}`. -/
def WeightedDigraph.parents {m : ℕ} (G : WeightedDigraph m) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun i' ↦ (i', i) ∈ G.edges

lemma WeightedDigraph.parents_def {m : ℕ} (G : WeightedDigraph m) (i : Fin m) :
    G.parents i = Finset.univ.filter (fun i' ↦ (i', i) ∈ G.edges) := by rfl

@[simp]
lemma WeightedDigraph.mem_parents_iff {m : ℕ} {G : WeightedDigraph m} {i i' : Fin m} :
    i' ∈ G.parents i ↔ (i', i) ∈ G.edges := by simp [WeightedDigraph.parents]

/-- Child set `\mathrm{ch}_G(i) = \{i' \in [m] : (i, i') \in E\}`. -/
def WeightedDigraph.children {m : ℕ} (G : WeightedDigraph m) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun i' ↦ (i, i') ∈ G.edges

lemma WeightedDigraph.children_def {m : ℕ} (G : WeightedDigraph m) (i : Fin m) :
    G.children i = Finset.univ.filter (fun i' ↦ (i, i') ∈ G.edges) := by rfl

@[simp]
lemma WeightedDigraph.mem_children_iff {m : ℕ} {G : WeightedDigraph m} {i i' : Fin m} :
    i' ∈ G.children i ↔ (i, i') ∈ G.edges := by simp [WeightedDigraph.children]

/-- Leaf node set `L(G) = \{i \in [m] : \mathrm{ch}_G(i) = \emptyset\}`. -/
def WeightedDigraph.leaves {m : ℕ} (G : WeightedDigraph m) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ G.children i = ∅

lemma WeightedDigraph.leaves_def {m : ℕ} (G : WeightedDigraph m) :
    G.leaves = Finset.univ.filter (fun i ↦ G.children i = ∅) := by rfl

@[simp]
lemma WeightedDigraph.mem_leaves_iff {m : ℕ} {G : WeightedDigraph m} {i : Fin m} :
    i ∈ G.leaves ↔ G.children i = ∅ := by simp [WeightedDigraph.leaves]

/-- Root node set `\{i \in [m] : \mathrm{pa}_G(i) = \emptyset\}`. -/
def WeightedDigraph.roots {m : ℕ} (G : WeightedDigraph m) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ G.parents i = ∅

lemma WeightedDigraph.roots_def {m : ℕ} (G : WeightedDigraph m) :
    G.roots = Finset.univ.filter (fun i ↦ G.parents i = ∅) := by rfl

@[simp]
lemma WeightedDigraph.mem_roots_iff {m : ℕ} {G : WeightedDigraph m} {i : Fin m} :
    i ∈ G.roots ↔ G.parents i = ∅ := by simp [WeightedDigraph.roots]

/-- `(k + 1)`-step ancestor set `\mathrm{an}^{k+1}_G(i)`. -/
def WeightedDigraph.ancestorsStep {m : ℕ} (G : WeightedDigraph m) : ℕ → Fin m → Finset (Fin m)
  | 0, i => G.parents i
  | k + 1, i => (WeightedDigraph.ancestorsStep G k i).biUnion G.parents

@[simp]
lemma WeightedDigraph.ancestorsStep_zero {m : ℕ} (G : WeightedDigraph m) (i : Fin m) :
    G.ancestorsStep 0 i = G.parents i := by rfl

@[simp]
lemma WeightedDigraph.ancestorsStep_succ {m : ℕ} (G : WeightedDigraph m) (k : ℕ) (i : Fin m) :
    G.ancestorsStep (k + 1) i = (G.ancestorsStep k i).biUnion G.parents := by rfl

lemma WeightedDigraph.mem_ancestorsStep_succ_iff {m : ℕ} {G : WeightedDigraph m} {k : ℕ}
    {i j : Fin m} :
    j ∈ G.ancestorsStep (k + 1) i ↔ ∃ u ∈ G.ancestorsStep k i, j ∈ G.parents u := by
  simp [WeightedDigraph.ancestorsStep]

lemma WeightedDigraph.ancestorsStep_add {m : ℕ} {G : WeightedDigraph m} {a b : ℕ}
    {i u j : Fin m} (hu : u ∈ G.ancestorsStep a i) (hj : j ∈ G.ancestorsStep b u) :
    j ∈ G.ancestorsStep (a + b + 1) i := by
  induction b generalizing j with
  | zero => rw [Nat.add_zero]; exact WeightedDigraph.mem_ancestorsStep_succ_iff.mpr ⟨u, hu, hj⟩
  | succ b ih =>
    obtain ⟨v, hv, hjv⟩ := WeightedDigraph.mem_ancestorsStep_succ_iff.mp hj
    rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega]
    exact WeightedDigraph.mem_ancestorsStep_succ_iff.mpr ⟨v, ih hv, hjv⟩

lemma WeightedDigraph.ancestorsStep_split {m : ℕ} {G : WeightedDigraph m} {a b : ℕ}
    {i j : Fin m} (hj : j ∈ G.ancestorsStep (a + b + 1) i) :
    ∃ u ∈ G.ancestorsStep a i, j ∈ G.ancestorsStep b u := by
  induction b generalizing j with
  | zero => rw [Nat.add_zero] at hj; exact WeightedDigraph.mem_ancestorsStep_succ_iff.mp hj
  | succ b ih =>
    rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega] at hj
    obtain ⟨v, hv, hjv⟩ := WeightedDigraph.mem_ancestorsStep_succ_iff.mp hj
    obtain ⟨u, hu, hvu⟩ := ih hv
    exact ⟨u, hu, WeightedDigraph.mem_ancestorsStep_succ_iff.mpr ⟨v, hvu, hjv⟩⟩

/-- Ancestor set `\mathrm{an}_G(i) = \bigcup_{k=0}^{m-1} \mathrm{an}^{k+1}_G(i)`. -/
def WeightedDigraph.ancestors {m : ℕ} (G : WeightedDigraph m) (i : Fin m) : Finset (Fin m) :=
  (Finset.range m).biUnion fun k ↦ G.ancestorsStep k i

lemma WeightedDigraph.ancestors_def {m : ℕ} (G : WeightedDigraph m) (i : Fin m) :
    G.ancestors i = (Finset.range m).biUnion (fun k ↦ G.ancestorsStep k i) := by rfl

lemma WeightedDigraph.mem_ancestors_iff_lt {m : ℕ} {G : WeightedDigraph m} {i j : Fin m} :
    j ∈ G.ancestors i ↔ ∃ k < m, j ∈ G.ancestorsStep k i := by simp [WeightedDigraph.ancestors]

private lemma ancestorsStep_iff_natWalk {m : ℕ} (G : WeightedDigraph m) (k : ℕ) (i j : Fin m) :
    j ∈ G.ancestorsStep k i ↔
      ∃ f : ℕ → Fin m, f 0 = i ∧ f (k + 1) = j ∧ ∀ t ≤ k, (f (t + 1), f t) ∈ G.edges := by
  induction k generalizing j with
  | zero =>
    constructor
    · intro hj
      exact ⟨fun t ↦ if t = 0 then i else j, rfl, rfl, fun t ht ↦ by
        obtain rfl := Nat.le_zero.mp ht; simpa using hj⟩
    · rintro ⟨f, hf0, hf1, hfe⟩
      have h0 := hfe 0 le_rfl; rw [hf0, hf1] at h0; exact WeightedDigraph.mem_parents_iff.mpr h0
  | succ k ih =>
    rw [WeightedDigraph.mem_ancestorsStep_succ_iff]
    constructor
    · rintro ⟨u, hu, hju⟩
      obtain ⟨g, hg0, hgk, hge⟩ := (ih u).mp hu
      refine ⟨fun t ↦ if t ≤ k + 1 then g t else j, by simp [hg0], by simp, fun t ht ↦ ?_⟩
      by_cases htk : t ≤ k
      · simp only [show t + 1 ≤ k + 1 by omega, ↓reduceIte, show t ≤ k + 1 by omega]
        exact hge t htk
      · obtain rfl : t = k + 1 := by omega
        simp only [show ¬(k + 1 + 1 ≤ k + 1) by omega, ↓reduceIte, le_refl, hgk]
        exact WeightedDigraph.mem_parents_iff.mp hju
    · rintro ⟨f, hf0, hfk, hfe⟩
      refine ⟨f (k + 1), (ih (f (k + 1))).mpr ⟨f, hf0, rfl, fun t ht ↦ hfe t (by omega)⟩, ?_⟩
      rw [WeightedDigraph.mem_parents_iff, ← hfk]; exact hfe (k + 1) le_rfl

/-- Equivalence between `j ∈ G.ancestors i` (bounded by `m` steps) and arbitrary-length
nonempty parent chains `∃ k, j ∈ G.ancestorsStep k i`. -/
lemma WeightedDigraph.mem_ancestors_iff_exists_step {m : ℕ} {G : WeightedDigraph m} {i j : Fin m} :
    j ∈ G.ancestors i ↔ ∃ k : ℕ, j ∈ G.ancestorsStep k i := by
  rw [WeightedDigraph.mem_ancestors_iff_lt]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hkm : k < m
    · exact ⟨k, hkm, hk⟩
    · obtain ⟨f, hf0, hfk, hfe⟩ := (ancestorsStep_iff_natWalk G k i j).mp hk
      obtain ⟨a, b, hab_ne, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun s : Fin (m + 1) ↦ f s.val) (by simp)
      wlog hab : a < b generalizing a b
      · exact this b a hab_ne.symm hfab.symm (lt_of_le_of_ne (le_of_not_gt hab) hab_ne.symm)
      let d_step : ℕ := b.val - a.val
      let k' : ℕ := k - d_step
      let g : ℕ → Fin m := fun s ↦ if s ≤ a.val then f s else f (s + d_step)
      have hstep' : j ∈ G.ancestorsStep k' i := by
        refine (ancestorsStep_iff_natWalk G k' i j).mpr ⟨g, by simp [g, hf0], ?_, fun t ht ↦ ?_⟩
        · simp only [g, show ¬(k' + 1 ≤ a.val) by omega, ↓reduceIte,
            show k' + 1 + d_step = k + 1 by omega, hfk]
        · simp only [g]
          by_cases ht1 : t + 1 ≤ a.val
          · simp only [ht1, ↓reduceIte, show t ≤ a.val by omega]; exact hfe t (by omega)
          · by_cases ht0 : t ≤ a.val
            · have hta : t = a.val := by omega
              simp only [ht1, ↓reduceIte, ht0]
              rw [hta, hfab, show a.val + 1 + d_step = b.val + 1 by omega]
              exact hfe b.val (by omega)
            · simp only [ht1, ↓reduceIte, ht0, show t + 1 + d_step = (t + d_step) + 1 by omega]
              exact hfe (t + d_step) (by omega)
      exact ih k' (by omega) hstep'

lemma WeightedDigraph.parents_subset_ancestors {m : ℕ} (G : WeightedDigraph m) (i : Fin m) :
    G.parents i ⊆ G.ancestors i :=
  fun _ hj ↦ WeightedDigraph.mem_ancestors_iff_exists_step.mpr ⟨0, hj⟩

lemma WeightedDigraph.ancestors_trans {m : ℕ} {G : WeightedDigraph m} {i u j : Fin m}
    (hu : u ∈ G.ancestors i) (hj : j ∈ G.ancestors u) : j ∈ G.ancestors i := by
  obtain ⟨a, ha⟩ := WeightedDigraph.mem_ancestors_iff_exists_step.mp hu
  obtain ⟨b, hb⟩ := WeightedDigraph.mem_ancestors_iff_exists_step.mp hj
  exact WeightedDigraph.mem_ancestors_iff_exists_step.mpr
    ⟨a + b + 1, WeightedDigraph.ancestorsStep_add ha hb⟩

lemma WeightedDigraph.mem_ancestors_iff_parent_or_exists {m : ℕ} {G : WeightedDigraph m}
    {i j : Fin m} :
    j ∈ G.ancestors i ↔ j ∈ G.parents i ∨ ∃ u ∈ G.parents i, j ∈ G.ancestors u := by
  constructor
  · intro hj
    obtain ⟨k, hk⟩ := WeightedDigraph.mem_ancestors_iff_exists_step.mp hj
    rcases k with _ | k
    · exact Or.inl hk
    · obtain ⟨u, hu, hju⟩ := WeightedDigraph.ancestorsStep_split (by simpa using hk :
        j ∈ G.ancestorsStep (0 + k + 1) i)
      exact Or.inr ⟨u, hu, WeightedDigraph.mem_ancestors_iff_exists_step.mpr ⟨k, hju⟩⟩
  · rintro (hj | ⟨u, hu, hju⟩)
    · exact G.parents_subset_ancestors i hj
    · exact WeightedDigraph.ancestors_trans (G.parents_subset_ancestors i hu) hju

private lemma ancestorsStep_mono_edges {m : ℕ} {G₁ G₂ : WeightedDigraph m}
    (h : G₁.edges ⊆ G₂.edges) (k : ℕ) (i : Fin m) :
    G₁.ancestorsStep k i ⊆ G₂.ancestorsStep k i := by
  induction k with
  | zero =>
    intro j hj
    exact WeightedDigraph.mem_parents_iff.mpr (h (WeightedDigraph.mem_parents_iff.mp hj))
  | succ k ih =>
    intro j hj
    obtain ⟨u, hu, hju⟩ := WeightedDigraph.mem_ancestorsStep_succ_iff.mp hj
    exact WeightedDigraph.mem_ancestorsStep_succ_iff.mpr
      ⟨u, ih hu, WeightedDigraph.mem_parents_iff.mpr (h (WeightedDigraph.mem_parents_iff.mp hju))⟩

lemma WeightedDigraph.ancestors_mono_edges {m : ℕ} {G₁ G₂ : WeightedDigraph m}
    (h : G₁.edges ⊆ G₂.edges) (i : Fin m) : G₁.ancestors i ⊆ G₂.ancestors i := by
  intro j hj
  obtain ⟨k, hk⟩ := WeightedDigraph.mem_ancestors_iff_exists_step.mp hj
  exact WeightedDigraph.mem_ancestors_iff_exists_step.mpr ⟨k, ancestorsStep_mono_edges h k i hk⟩

/-- Descendant set `\mathrm{de}_G(i) = \{i' \in [m] : i \in \mathrm{an}_G(i')\}`. -/
def WeightedDigraph.descendants {m : ℕ} (G : WeightedDigraph m) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun i' ↦ i ∈ G.ancestors i'

lemma WeightedDigraph.descendants_def {m : ℕ} (G : WeightedDigraph m) (i : Fin m) :
    G.descendants i = Finset.univ.filter (fun i' ↦ i ∈ G.ancestors i') := by rfl

@[simp]
lemma WeightedDigraph.mem_descendants_iff {m : ℕ} {G : WeightedDigraph m} {i i' : Fin m} :
    i' ∈ G.descendants i ↔ i ∈ G.ancestors i' := by simp [WeightedDigraph.descendants]

lemma WeightedDigraph.children_subset_descendants {m : ℕ} (G : WeightedDigraph m) (i : Fin m) :
    G.children i ⊆ G.descendants i := fun j hj ↦
  WeightedDigraph.mem_descendants_iff.mpr (G.parents_subset_ancestors j
    (WeightedDigraph.mem_parents_iff.mpr (WeightedDigraph.mem_children_iff.mp hj)))

lemma WeightedDigraph.descendants_trans {m : ℕ} {G : WeightedDigraph m} {i u j : Fin m}
    (hu : u ∈ G.descendants i) (hj : j ∈ G.descendants u) : j ∈ G.descendants i := by
  rw [WeightedDigraph.mem_descendants_iff] at hu hj ⊢
  exact WeightedDigraph.ancestors_trans hj hu

export WeightedDigraph (parents children leaves roots ancestorsStep ancestors descendants)

/-- `G` is a directed acyclic graph (DAG) if no vertex is an ancestor of itself. -/
def IsDAG {m : ℕ} (G : WeightedDigraph m) : Prop := ∀ i : Fin m, i ∉ G.ancestors i

lemma isDAG_def {m : ℕ} (G : WeightedDigraph m) :
    IsDAG G ↔ ∀ i : Fin m, i ∉ G.ancestors i := by rfl

lemma IsDAG.not_mem_ancestors_self {m : ℕ} {G : WeightedDigraph m} (hG : IsDAG G) (i : Fin m) :
    i ∉ G.ancestors i := hG i

lemma IsDAG.not_mem_descendants_self {m : ℕ} {G : WeightedDigraph m} (hG : IsDAG G) (i : Fin m) :
    i ∉ G.descendants i := by simpa using hG i

lemma IsDAG.ancestors_asymm {m : ℕ} {G : WeightedDigraph m} (hG : IsDAG G) {i j : Fin m}
    (hij : j ∈ G.ancestors i) : i ∉ G.ancestors j :=
  fun hji ↦ hG i (WeightedDigraph.ancestors_trans hij hji)

lemma IsDAG.mono_edges {m : ℕ} {G₁ G₂ : WeightedDigraph m} (hG₂ : IsDAG G₂)
    (hsub : G₁.edges ⊆ G₂.edges) : IsDAG G₁ :=
  fun i hi ↦ hG₂ i (WeightedDigraph.ancestors_mono_edges hsub i hi)

/-- Every nonempty vertex subset `S` of a DAG contains an `S`-sink having no descendants in `S`. -/
lemma IsDAG.exists_sink_in_finset {m : ℕ} {G : WeightedDigraph m} (hG : IsDAG G)
    {S : Finset (Fin m)} (hS : S.Nonempty) : ∃ l ∈ S, ∀ j ∈ S, j ∉ G.descendants l := by
  classical
  obtain ⟨l, hlS, hl_min⟩ := S.exists_min_image
    (fun u ↦ (S.filter fun j ↦ j ∈ G.descendants u).card) hS
  refine ⟨l, hlS, fun j hjS hjl ↦ Nat.not_lt.mpr (hl_min j hjS) (Finset.card_lt_card ?_)⟩
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hjl⟩,
      fun hm ↦ hG.not_mem_descendants_self j (Finset.mem_filter.mp hm).2⟩
  · intro w hw; rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, WeightedDigraph.descendants_trans hjl hw.2⟩

/-- Dual source existence: every nonempty subset `S` of a DAG contains an `S`-source. -/
lemma IsDAG.exists_source_in_finset {m : ℕ} {G : WeightedDigraph m} (hG : IsDAG G)
    {S : Finset (Fin m)} (hS : S.Nonempty) : ∃ r ∈ S, ∀ j ∈ S, j ∉ G.ancestors r := by
  classical
  obtain ⟨r, hrS, hr_min⟩ := S.exists_min_image
    (fun u ↦ (S.filter fun j ↦ j ∈ G.ancestors u).card) hS
  refine ⟨r, hrS, fun j hjS hjr ↦ Nat.not_lt.mpr (hr_min j hjS) (Finset.card_lt_card ?_)⟩
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hjr⟩,
      fun hm ↦ hG.not_mem_ancestors_self j (Finset.mem_filter.mp hm).2⟩
  · intro w hw; rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, WeightedDigraph.ancestors_trans hjr hw.2⟩

lemma IsDAG.leaves_nonempty {m : ℕ} {G : WeightedDigraph m} (hG : IsDAG G) (hm : 1 ≤ m) :
    G.leaves.Nonempty := by
  obtain ⟨l, _, hl⟩ := hG.exists_sink_in_finset ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨l, WeightedDigraph.mem_leaves_iff.mpr ?_⟩
  exact Finset.eq_empty_iff_forall_notMem.mpr
    fun j hj ↦ hl j (Finset.mem_univ j) (G.children_subset_descendants l hj)

/-- Every vertex `i` in a DAG `G` reaches at least one leaf:
`((insert i (G.descendants i)) ∩ G.leaves).Nonempty`. -/
lemma IsDAG.insert_descendants_inter_leaves_nonempty {m : ℕ} {G : WeightedDigraph m}
    (hG : IsDAG G) (i : Fin m) :
    ((insert i (G.descendants i)) ∩ G.leaves).Nonempty := by
  classical
  let S := insert i (G.descendants i)
  obtain ⟨l, hlS, hl_sink⟩ := hG.exists_sink_in_finset ⟨i, Finset.mem_insert_self i _⟩
  refine ⟨l, Finset.mem_inter.mpr ⟨hlS, WeightedDigraph.mem_leaves_iff.mpr
    (Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_)⟩⟩
  have hcl : c ∈ G.descendants l := G.children_subset_descendants l hc
  have hcS : c ∈ S := by
    rcases Finset.mem_insert.mp hlS with rfl | hli
    · exact Finset.mem_insert_of_mem hcl
    · exact Finset.mem_insert_of_mem (WeightedDigraph.descendants_trans hli hcl)
  exact hl_sink c hcS hcl

/-- `π : Equiv.Perm (Fin m)` is a reverse topological ordering of `G` if `i' ∈ G.ancestors i`
implies `π i < π i'`. -/
def IsReverseTopoOrder {m : ℕ} (G : WeightedDigraph m) (π : Equiv.Perm (Fin m)) : Prop :=
  ∀ i i' : Fin m, i' ∈ G.ancestors i → π i < π i'

lemma isReverseTopoOrder_def {m : ℕ} (G : WeightedDigraph m) (π : Equiv.Perm (Fin m)) :
    IsReverseTopoOrder G π ↔ ∀ i i' : Fin m, i' ∈ G.ancestors i → π i < π i' := by
  rfl

private lemma exists_revTopoList {m : ℕ} {G : WeightedDigraph m} (hG : IsDAG G) :
    ∀ (k : ℕ) (S : Finset (Fin m)), S.card = k →
      ∃ L : List (Fin m), L.Nodup ∧ L.toFinset = S ∧
        ∀ a b : Fin m, a ∈ S → b ∈ S → b ∈ G.ancestors a → L.idxOf a < L.idxOf b
  | 0, S, hcard => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    exact ⟨[], List.nodup_nil, by simp [hS], fun a _ ha ↦ by simp [hS] at ha⟩
  | k + 1, S, hcard => by
    have hne : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Nat.succ_pos k)
    obtain ⟨l, hlS, hl_sink⟩ := hG.exists_sink_in_finset hne
    have hcard' : (S.erase l).card = k := by
      have hsub := Finset.card_erase_add_one hlS
      omega
    obtain ⟨L', hnodup', htoFin', hord'⟩ := exists_revTopoList hG k (S.erase l) hcard'
    have hlL' : l ∉ L' := by rw [← List.mem_toFinset, htoFin']; exact Finset.notMem_erase l S
    refine ⟨l :: L', List.nodup_cons.mpr ⟨hlL', hnodup'⟩,
      by rw [List.toFinset_cons, htoFin', Finset.insert_erase hlS], fun a b haS hbS hba ↦ ?_⟩
    have hb_ne_l : b ≠ l := fun h ↦ by
      subst h; exact hl_sink a haS (WeightedDigraph.mem_descendants_iff.mpr hba)
    by_cases ha_eq : a = l
    · subst ha_eq; simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hb_ne_l.symm]
    · simp only [List.idxOf_cons_ne _ (Ne.symm ha_eq), List.idxOf_cons_ne _ (Ne.symm hb_ne_l)]
      exact Nat.succ_lt_succ (hord' a b (Finset.mem_erase.mpr ⟨ha_eq, haS⟩)
        (Finset.mem_erase.mpr ⟨hb_ne_l, hbS⟩) hba)

/-- Any finite directed graph is acyclic iff it admits a reverse topological ordering. -/
theorem isDAG_iff_exists_isReverseTopoOrder {m : ℕ} (G : WeightedDigraph m) :
    IsDAG G ↔ ∃ π : Equiv.Perm (Fin m), IsReverseTopoOrder G π := by
  constructor
  · intro hG
    obtain ⟨L, hnodup, htoFin, hord⟩ := exists_revTopoList hG m Finset.univ (by simp)
    have hmem : ∀ i : Fin m, i ∈ L := fun i ↦ by rw [← List.mem_toFinset, htoFin]; simp
    have hlen : L.length = m := by
      have h1 := List.toFinset_card_of_nodup hnodup
      rw [htoFin, Finset.card_univ, Fintype.card_fin] at h1; exact h1.symm
    let toF : Fin m → Fin m := fun i ↦
      ⟨L.idxOf i, lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (hmem i)) hlen⟩
    have hinj : Function.Injective toF := fun a b hab ↦ by
      have hidx : L.idxOf a = L.idxOf b := Fin.ext_iff.mp hab
      have ha := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem a))
      have hb := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem b))
      simpa [hidx, hb] using ha.symm
    refine ⟨Equiv.ofBijective toF (Finite.injective_iff_bijective.mp hinj), fun i i' hii' ↦ ?_⟩
    change toF i < toF i'; rw [Fin.lt_def]
    exact hord i i' (Finset.mem_univ i) (Finset.mem_univ i') hii'
  · rintro ⟨π, hπ⟩ i hi; exact lt_irrefl (π i) (hπ i i hi)

/-- Subgraph retaining edges with strictly positive weight. -/
noncomputable def WeightedDigraph.positiveSubgraph {m : ℕ} (G : WeightedDigraph m) :
    WeightedDigraph m where
  edges := G.edges.filter fun e ↦ 0 < G.weight e
  weight := G.weight

lemma WeightedDigraph.positiveSubgraph_def {m : ℕ} (G : WeightedDigraph m) :
    G.positiveSubgraph = ⟨G.edges.filter (fun e ↦ 0 < G.weight e), G.weight⟩ := by rfl

@[simp]
lemma WeightedDigraph.mem_positiveSubgraph_edges_iff {m : ℕ} {G : WeightedDigraph m}
    {e : Fin m × Fin m} : e ∈ G.positiveSubgraph.edges ↔ e ∈ G.edges ∧ 0 < G.weight e := by
  simp [WeightedDigraph.positiveSubgraph]

@[simp]
lemma WeightedDigraph.positiveSubgraph_weight {m : ℕ} (G : WeightedDigraph m)
    (e : Fin m × Fin m) : G.positiveSubgraph.weight e = G.weight e := by rfl

lemma WeightedDigraph.positiveSubgraph_edges_subset {m : ℕ} (G : WeightedDigraph m) :
    G.positiveSubgraph.edges ⊆ G.edges := Finset.filter_subset _ _

/-- Subgraph retaining edges with unit weight `w_e = 1`. -/
noncomputable def WeightedDigraph.unitSubgraph {m : ℕ} (G : WeightedDigraph m) :
    WeightedDigraph m where
  edges := G.edges.filter fun e ↦ G.weight e = 1
  weight := G.weight

lemma WeightedDigraph.unitSubgraph_def {m : ℕ} (G : WeightedDigraph m) :
    G.unitSubgraph = ⟨G.edges.filter (fun e ↦ G.weight e = 1), G.weight⟩ := by rfl

@[simp]
lemma WeightedDigraph.mem_unitSubgraph_edges_iff {m : ℕ} {G : WeightedDigraph m}
    {e : Fin m × Fin m} : e ∈ G.unitSubgraph.edges ↔ e ∈ G.edges ∧ G.weight e = 1 := by
  simp [WeightedDigraph.unitSubgraph]

@[simp]
lemma WeightedDigraph.unitSubgraph_weight {m : ℕ} (G : WeightedDigraph m) (e : Fin m × Fin m) :
    G.unitSubgraph.weight e = G.weight e := by rfl

lemma WeightedDigraph.unitSubgraph_edges_subset {m : ℕ} (G : WeightedDigraph m) :
    G.unitSubgraph.edges ⊆ G.edges := Finset.filter_subset _ _

lemma WeightedDigraph.unitSubgraph_edges_subset_positiveSubgraph {m : ℕ}
    (G : WeightedDigraph m) : G.unitSubgraph.edges ⊆ G.positiveSubgraph.edges := fun _ he ↦ by
  rw [WeightedDigraph.mem_unitSubgraph_edges_iff] at he
  exact WeightedDigraph.mem_positiveSubgraph_edges_iff.mpr ⟨he.1, he.2 ▸ zero_lt_one⟩

export WeightedDigraph (positiveSubgraph unitSubgraph)

/-- A graph `F` is a polyforest if it is a DAG with `|\mathrm{pa}_F(i)| \le 1` for all `i`. -/
def IsPolyforest {m : ℕ} (F : WeightedDigraph m) : Prop :=
  IsDAG F ∧ ∀ i : Fin m, (F.parents i).card ≤ 1

lemma isPolyforest_def {m : ℕ} (F : WeightedDigraph m) :
    IsPolyforest F ↔ IsDAG F ∧ ∀ i : Fin m, (F.parents i).card ≤ 1 := by rfl

lemma IsPolyforest.mono_edges {m : ℕ} {F₁ F₂ : WeightedDigraph m} (hF₂ : IsPolyforest F₂)
    (hsub : F₁.edges ⊆ F₂.edges) : IsPolyforest F₁ :=
  ⟨hF₂.1.mono_edges hsub, fun i ↦ (Finset.card_le_card fun _ hp ↦
    WeightedDigraph.mem_parents_iff.mpr (hsub (WeightedDigraph.mem_parents_iff.mp hp))).trans
    (hF₂.2 i)⟩

/-- `G` is a polyforest-weighted DAG if `G` is a DAG with nonnegative weights on `G.edges` and
`G.positiveSubgraph` is a polyforest. -/
def IsPolyforestWeightedDAG {m : ℕ} (G : WeightedDigraph m) : Prop :=
  IsDAG G ∧ (∀ e ∈ G.edges, 0 ≤ G.weight e) ∧ IsPolyforest G.positiveSubgraph

lemma isPolyforestWeightedDAG_def {m : ℕ} (G : WeightedDigraph m) :
    IsPolyforestWeightedDAG G ↔
      IsDAG G ∧ (∀ e ∈ G.edges, 0 ≤ G.weight e) ∧ IsPolyforest G.positiveSubgraph := by rfl

lemma IsPolyforestWeightedDAG.isPolyforest_unitSubgraph {m : ℕ} {G : WeightedDigraph m}
    (hG : IsPolyforestWeightedDAG G) : IsPolyforest G.unitSubgraph :=
  hG.2.2.mono_edges G.unitSubgraph_edges_subset_positiveSubgraph

lemma IsPolyforest.parents_subsingleton {m : ℕ} {F : WeightedDigraph m} (hF : IsPolyforest F)
    {u p₁ p₂ : Fin m} (hp₁ : p₁ ∈ F.parents u) (hp₂ : p₂ ∈ F.parents u) : p₁ = p₂ :=
  Finset.card_le_one_iff.mp (hF.2 u) hp₁ hp₂

private lemma IsPolyforest.ancestorsStep_subsingleton {m : ℕ} {F : WeightedDigraph m}
    (hF : IsPolyforest F) :
    ∀ {k : ℕ} {u a b : Fin m}, a ∈ F.ancestorsStep k u → b ∈ F.ancestorsStep k u → a = b
  | 0, _, _, _, ha, hb => hF.parents_subsingleton ha hb
  | _ + 1, _, _, _, ha, hb => by
    obtain ⟨v₁, hv₁, hav₁⟩ := WeightedDigraph.mem_ancestorsStep_succ_iff.mp ha
    obtain ⟨v₂, hv₂, hbv₂⟩ := WeightedDigraph.mem_ancestorsStep_succ_iff.mp hb
    obtain rfl := hF.ancestorsStep_subsingleton hv₁ hv₂
    exact hF.parents_subsingleton hav₁ hbv₂

/-- Any two ancestors of a common node in a polyforest are comparable. -/
lemma IsPolyforest.ancestors_trichotomy {m : ℕ} {F : WeightedDigraph m} (hF : IsPolyforest F)
    {u i j : Fin m} (hi : i ∈ F.ancestors u) (hj : j ∈ F.ancestors u) :
    i = j ∨ j ∈ F.ancestors i ∨ i ∈ F.ancestors j := by
  obtain ⟨a, ha⟩ := WeightedDigraph.mem_ancestors_iff_exists_step.mp hi
  obtain ⟨b, hb⟩ := WeightedDigraph.mem_ancestors_iff_exists_step.mp hj
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
    obtain ⟨w, hw, hjw⟩ := WeightedDigraph.ancestorsStep_split hb
    obtain rfl := hF.ancestorsStep_subsingleton ha hw
    exact Or.inr (Or.inl (WeightedDigraph.mem_ancestors_iff_exists_step.mpr ⟨d, hjw⟩))
  · exact Or.inl (hF.ancestorsStep_subsingleton ha hb)
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d + 1 := ⟨a - b - 1, by omega⟩
    obtain ⟨w, hw, hiw⟩ := WeightedDigraph.ancestorsStep_split ha
    obtain rfl := hF.ancestorsStep_subsingleton hb hw
    exact Or.inr (Or.inr (WeightedDigraph.mem_ancestors_iff_exists_step.mpr ⟨d, hiw⟩))

/-- Distinct elements `i ≠ j` of an antichain `S_C` in a polyforest `F` have disjoint closed
descendant cones `insert i (F.descendants i)` and `insert j (F.descendants j)`. -/
theorem IsPolyforest.disjoint_insert_descendants_of_antichain {m : ℕ} {F : WeightedDigraph m}
    (hF : IsPolyforest F) {S_C : Finset (Fin m)}
    (hanti : ∀ a ∈ S_C, ∀ b ∈ S_C, a ≠ b → b ∉ F.descendants a)
    {i j : Fin m} (hi : i ∈ S_C) (hj : j ∈ S_C) (hij : i ≠ j) :
    Disjoint (insert i (F.descendants i)) (insert j (F.descendants j)) := by
  rw [Finset.disjoint_left]
  intro u hui huj
  rcases Finset.mem_insert.mp hui with rfl | hui'
  · rcases Finset.mem_insert.mp huj with rfl | huj'
    · exact hij rfl
    · exact hanti j hj u hi hij.symm huj'
  · rcases Finset.mem_insert.mp huj with rfl | huj'
    · exact hanti i hi u hj hij hui'
    · rw [WeightedDigraph.mem_descendants_iff] at hui' huj'
      rcases hF.ancestors_trichotomy hui' huj' with rfl | hji | hij_anc
      · exact hij rfl
      · exact hanti j hj i hi hij.symm (WeightedDigraph.mem_descendants_iff.mpr hji)
      · exact hanti i hi j hj hij (WeightedDigraph.mem_descendants_iff.mpr hij_anc)

/-- `I₀` is `G`-lower if closed under descendants: `i ∈ I₀ → G.descendants i ⊆ I₀`. -/
def IsGLower {m : ℕ} (G : WeightedDigraph m) (I₀ : Finset (Fin m)) : Prop :=
  ∀ i ∈ I₀, G.descendants i ⊆ I₀

lemma isGLower_def {m : ℕ} (G : WeightedDigraph m) (I₀ : Finset (Fin m)) :
    IsGLower G I₀ ↔ ∀ i ∈ I₀, G.descendants i ⊆ I₀ := by rfl

/-- `I₀` is `G`-upper if its complement `Finset.univ \ I₀` is `G`-lower. -/
def IsGUpper {m : ℕ} (G : WeightedDigraph m) (I₀ : Finset (Fin m)) : Prop :=
  IsGLower G (Finset.univ \ I₀)

lemma isGUpper_def {m : ℕ} (G : WeightedDigraph m) (I₀ : Finset (Fin m)) :
    IsGUpper G I₀ ↔ IsGLower G (Finset.univ \ I₀) := by rfl

lemma isGUpper_iff {m : ℕ} {G : WeightedDigraph m} {I₀ : Finset (Fin m)} :
    IsGUpper G I₀ ↔ ∀ i ∈ I₀, G.ancestors i ⊆ I₀ := by
  constructor
  · intro h i hi j hji; by_contra hj
    exact (Finset.mem_sdiff.mp (h j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
      (WeightedDigraph.mem_descendants_iff.mpr hji))).2 hi
  · intro h j hj i hji
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hi ↦ (Finset.mem_sdiff.mp hj).2
      (h i hi (WeightedDigraph.mem_descendants_iff.mp hji))⟩

lemma IsGUpper.mono_edges {m : ℕ} {G₁ G₂ : WeightedDigraph m} {I₀ : Finset (Fin m)}
    (hI : IsGUpper G₂ I₀) (hsub : G₁.edges ⊆ G₂.edges) : IsGUpper G₁ I₀ := by
  rw [isGUpper_iff] at hI ⊢
  exact fun i hi j hji ↦ hI i hi (WeightedDigraph.ancestors_mono_edges hsub i hji)

lemma IsGLower.mono_edges {m : ℕ} {G₁ G₂ : WeightedDigraph m} {I₀ : Finset (Fin m)}
    (hI : IsGLower G₂ I₀) (hsub : G₁.edges ⊆ G₂.edges) : IsGLower G₁ I₀ := fun i hi j hji ↦
  hI i hi (WeightedDigraph.mem_descendants_iff.mpr
    (WeightedDigraph.ancestors_mono_edges hsub j (WeightedDigraph.mem_descendants_iff.mp hji)))

lemma IsDAG.leaves_inter_nonempty_of_isGLower {m : ℕ} {G : WeightedDigraph m}
    (hG : IsDAG G) {I₀ : Finset (Fin m)} (hI₀ : IsGLower G I₀) (hne : I₀.Nonempty) :
    (G.leaves ∩ I₀).Nonempty := by
  obtain ⟨l, hlI₀, hl_sink⟩ := hG.exists_sink_in_finset hne
  refine ⟨l, Finset.mem_inter.mpr ⟨WeightedDigraph.mem_leaves_iff.mpr
    (Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_), hlI₀⟩⟩
  have hcl := G.children_subset_descendants l hc
  exact hl_sink c (hI₀ l hlI₀ hcl) hcl

lemma antichain_candidates_of_isGUpper {m : ℕ} {F : WeightedDigraph m} {R : Finset (Fin m)}
    (hR : IsGUpper F R) :
    ∀ a ∈ Finset.univ.filter (fun i ↦ i ∉ R ∧ F.parents i ⊆ R),
      ∀ b ∈ Finset.univ.filter (fun i ↦ i ∉ R ∧ F.parents i ⊆ R),
        a ≠ b → b ∉ F.descendants a := by
  rw [isGUpper_iff] at hR
  intro a ha b hb _ hba
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  rw [WeightedDigraph.mem_descendants_iff, WeightedDigraph.mem_ancestors_iff_parent_or_exists]
    at hba
  rcases hba with hab_par | ⟨u, hu_par, hau⟩
  · exact ha.1 (hb.2 hab_par)
  · exact ha.1 (hR u (hb.2 hu_par) hau)

/-! ### Section 3: Local Martingale `p`-Value Construction (`\hat{p}_{\sigma,\tau}`) -/

/-- Sample of `n` covariate-response pairs `(X_i, Y_i) ∈ ℝ^d × ℝ`. -/
abbrev Sample (d n : ℕ) : Type := Fin n → (Fin d → ℝ) × ℝ

/-- Covariate vector `\mathcal{D}_X = (X_1, \dots, X_n)`. -/
def sampleCovariates {d n : ℕ} (𝒟 : Sample d n) : Fin n → (Fin d → ℝ) := fun i ↦ (𝒟 i).1

lemma sampleCovariates_def {d n : ℕ} (𝒟 : Sample d n) :
    sampleCovariates 𝒟 = fun i ↦ (𝒟 i).1 := by rfl

@[simp]
lemma sampleCovariates_apply {d n : ℕ} (𝒟 : Sample d n) (i : Fin n) :
    sampleCovariates 𝒟 i = (𝒟 i).1 := by rfl

@[simp]
lemma sampleCovariates_mk {d n : ℕ} (x : Fin n → (Fin d → ℝ)) (y : Fin n → ℝ) :
    sampleCovariates (fun i ↦ (x i, y i)) = x := by rfl

lemma measurable_sampleCovariates {d n : ℕ} :
    Measurable (sampleCovariates (d := d) (n := n)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)

/-- Dominated index set `\mathcal{I}(x, \mathcal{D}_X) = \{i \in [n] : X_i \preccurlyeq x\}`. -/
noncomputable def lowerIndices {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ X i ≤ x

lemma lowerIndices_def {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    lowerIndices x X = @Finset.filter (Fin n) (fun i ↦ X i ≤ x)
      (Classical.decPred _) Finset.univ := by
  classical ext i; simp [lowerIndices]

@[simp]
lemma mem_lowerIndices_iff {d n : ℕ} {x : Fin d → ℝ} {X : Fin n → (Fin d → ℝ)} {i : Fin n} :
    i ∈ lowerIndices x X ↔ X i ≤ x := by classical simp [lowerIndices]

/-- Number `n(x) = |\mathcal{I}(x, \mathcal{D}_X)|` of dominated sample covariates. -/
noncomputable def lowerCount {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) : ℕ :=
  (lowerIndices x X).card

lemma lowerCount_def {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    lowerCount x X = (lowerIndices x X).card := by rfl

lemma card_lowerIndices_eq {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    (lowerIndices x X).card = lowerCount x X := by rfl

/-- Dominated ball index set `\mathcal{I}_r(x, \mathcal{D}_X)`. -/
noncomputable def lowerBallIndices {d n : ℕ} (x : Fin d → ℝ) (r : ℝ)
    (X : Fin n → (Fin d → ℝ)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ X i ≤ x ∧ ‖X i - x‖ ≤ r

lemma lowerBallIndices_def {d n : ℕ} (x : Fin d → ℝ) (r : ℝ) (X : Fin n → (Fin d → ℝ)) :
    lowerBallIndices x r X = @Finset.filter (Fin n) (fun i ↦ X i ≤ x ∧ ‖X i - x‖ ≤ r)
      (Classical.decPred _) Finset.univ := by
  classical ext i; simp [lowerBallIndices]

@[simp]
lemma mem_lowerBallIndices_iff {d n : ℕ} {x : Fin d → ℝ} {r : ℝ} {X : Fin n → (Fin d → ℝ)}
    {i : Fin n} : i ∈ lowerBallIndices x r X ↔ X i ≤ x ∧ ‖X i - x‖ ≤ r := by
  classical simp [lowerBallIndices]

/-- Nearest-neighbor linear order on `Fin n` relative to `x` in supremum norm, breaking ties by
`i ≤ j`. -/
def nnDistOrder {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) (i j : Fin n) : Prop :=
  ‖X i - x‖ < ‖X j - x‖ ∨ (‖X i - x‖ = ‖X j - x‖ ∧ i ≤ j)

lemma nnDistOrder_def {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) (i j : Fin n) :
    nnDistOrder x X i j ↔ ‖X i - x‖ < ‖X j - x‖ ∨ (‖X i - x‖ = ‖X j - x‖ ∧ i ≤ j) := by rfl

noncomputable instance instDecidableRelNnDistOrder {d n : ℕ} (x : Fin d → ℝ)
    (X : Fin n → (Fin d → ℝ)) : DecidableRel (nnDistOrder x X) :=
  fun _ _ ↦ Classical.propDecidable _

instance instIsTransNnDistOrder {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    IsTrans (Fin n) (nnDistOrder x X) where
  trans _ _ _ hab hbc := by
    rcases hab with h | ⟨he, hl⟩ <;> rcases hbc with h' | ⟨he', hl'⟩
    · exact Or.inl (h.trans h')
    · exact Or.inl (h.trans_eq he')
    · exact Or.inl (he.trans_lt h')
    · exact Or.inr ⟨he.trans he', hl.trans hl'⟩

instance instAntisymmNnDistOrder {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    Std.Antisymm (nnDistOrder x X) where
  antisymm _ _ hab hba := by
    rcases hab with h | ⟨he, hl⟩ <;> rcases hba with h' | ⟨he', hl'⟩
    · exact absurd (h.trans h') (lt_irrefl _)
    · exact absurd (h.trans_eq he') (lt_irrefl _)
    · exact absurd (he.trans_lt h') (lt_irrefl _)
    · exact le_antisymm hl hl'

instance instTotalNnDistOrder {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    Std.Total (nnDistOrder x X) where
  total a b := by
    rcases lt_trichotomy ‖X a - x‖ ‖X b - x‖ with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)

instance instIsLinearOrderNnDistOrder {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    IsLinearOrder (Fin n) (nnDistOrder x X) where

/-- Dominated indices `lowerIndices x X` sorted by `nnDistOrder x X`. -/
noncomputable def orderedLowerIndex {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    List (Fin n) := (lowerIndices x X).sort (nnDistOrder x X)

lemma orderedLowerIndex_def {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    orderedLowerIndex x X = (lowerIndices x X).sort (nnDistOrder x X) := by rfl

@[simp]
lemma length_orderedLowerIndex {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    (orderedLowerIndex x X).length = lowerCount x X := by simp [orderedLowerIndex, lowerCount]

@[simp]
lemma nodup_orderedLowerIndex {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    (orderedLowerIndex x X).Nodup := Finset.sort_nodup _ _

@[simp]
lemma mem_orderedLowerIndex {d n : ℕ} {x : Fin d → ℝ} {X : Fin n → (Fin d → ℝ)} {i : Fin n} :
    i ∈ orderedLowerIndex x X ↔ X i ≤ x := by simp [orderedLowerIndex]

lemma pairwise_nnDistOrder_orderedLowerIndex {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    List.Pairwise (nnDistOrder x X) (orderedLowerIndex x X) := Finset.pairwise_sort _ _

@[simp]
lemma toFinset_orderedLowerIndex {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) :
    (orderedLowerIndex x X).toFinset = lowerIndices x X := Finset.sort_toFinset _ _

lemma toFinset_take_orderedLowerIndex_eq_lowerBallIndices {d n : ℕ} (x : Fin d → ℝ) (r : ℝ)
    (X : Fin n → (Fin d → ℝ)) :
    ((orderedLowerIndex x X).take (lowerBallIndices x r X).card).toFinset =
      lowerBallIndices x r X := by
  let L := orderedLowerIndex x X
  let B := lowerBallIndices x r X
  have hB_sub : B ⊆ lowerIndices x X :=
    fun i hi ↦ mem_lowerIndices_iff.mpr (mem_lowerBallIndices_iff.mp hi).1
  have hcard_le : B.card ≤ L.length := by
    rw [length_orderedLowerIndex, lowerCount]; exact Finset.card_le_card hB_sub
  have htake_card : ((L.take B.card).toFinset).card = B.card := by
    rw [List.toFinset_card_of_nodup ((nodup_orderedLowerIndex x X).take),
      List.length_take_of_le hcard_le]
  refine Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) htake_card.symm.le
  rw [List.mem_toFinset] at ha
  have hax : X a ≤ x := mem_orderedLowerIndex.mp (List.mem_of_mem_take ha)
  by_contra haB
  have hgt : r < ‖X a - x‖ := lt_of_not_ge fun hle ↦ haB (mem_lowerBallIndices_iff.mpr ⟨hax, hle⟩)
  obtain ⟨idx, hidx_take, hget_a⟩ := List.getElem_of_mem ha
  have hidx_B : idx < B.card := by rwa [List.length_take_of_le hcard_le] at hidx_take
  have hidx_L : idx < L.length := lt_of_lt_of_le hidx_B hcard_le
  have hgt' : r < ‖X (orderedLowerIndex x X)[idx] - x‖ := by
    have heq : (orderedLowerIndex x X)[idx] = a := by
      simpa [L, List.getElem_take] using hget_a
    simpa [heq] using hgt
  have hB_in_prefix : B ⊆ (L.take idx).toFinset := by
    intro b hb
    have hb_le : ‖X b - x‖ ≤ r := (mem_lowerBallIndices_iff.mp hb).2
    obtain ⟨j, hjL, hbj⟩ :=
      List.getElem_of_mem (mem_orderedLowerIndex.mpr (mem_lowerBallIndices_iff.mp hb).1)
    have hb_le' : ‖X (orderedLowerIndex x X)[j] - x‖ ≤ r := by simpa [L, hbj] using hb_le
    have hj_lt_idx : j < idx := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
      · exact (hb_le'.trans_lt hgt').false
      · rcases List.pairwise_iff_getElem.mp (pairwise_nnDistOrder_orderedLowerIndex x X)
            idx j hidx_L hjL hlt with h1 | ⟨h1, _⟩
        · exact (hb_le'.trans_lt (hgt'.trans h1)).false
        · exact (hb_le'.trans_lt (h1 ▸ hgt')).false
    rw [List.mem_toFinset, List.mem_take_iff_getElem]; exact ⟨j, by omega, hbj⟩
  have hcard_prefix : ((L.take idx).toFinset).card ≤ idx := by
    rw [List.toFinset_card_of_nodup ((nodup_orderedLowerIndex x X).take)]
    exact List.length_take_le idx L
  exact Nat.not_lt.mpr ((Finset.card_le_card hB_in_prefix).trans hcard_prefix) hidx_B

/-- The `(j + 1)`-th nearest neighbor covariate `X_{(j+1)}(x)`. -/
noncomputable def orderedCovariate {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ))
    (j : ℕ) : Fin d → ℝ := match (orderedLowerIndex x X)[j]? with | some i => X i | none => 0

lemma orderedCovariate_def {d n : ℕ} (x : Fin d → ℝ) (X : Fin n → (Fin d → ℝ)) (j : ℕ) :
    orderedCovariate x X j =
      match (orderedLowerIndex x X)[j]? with | some i => X i | none => 0 := by rfl

/-- The `(j + 1)`-th concomitant response `Y_{(j+1)}(x)`. -/
noncomputable def concomitantResponse {d n : ℕ} (x : Fin d → ℝ) (𝒟 : Sample d n) (j : ℕ) : ℝ :=
  match (orderedLowerIndex x (sampleCovariates 𝒟))[j]? with | some i => (𝒟 i).2 | none => 0

lemma concomitantResponse_def {d n : ℕ} (x : Fin d → ℝ) (𝒟 : Sample d n) (j : ℕ) :
    concomitantResponse x 𝒟 j =
      match (orderedLowerIndex x (sampleCovariates 𝒟))[j]? with
      | some i => (𝒟 i).2 | none => 0 := by rfl

/-- Scaled partial sum `S_k` of standardized responses over the `k` nearest dominated points. -/
noncomputable def martingaleSum {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) (𝒟 : Sample d n)
    (k : ℕ) : ℝ :=
  ∑ i ∈ ((orderedLowerIndex x (sampleCovariates 𝒟)).take k).toFinset, ((𝒟 i).2 - τ) / σ

lemma martingaleSum_def {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) (𝒟 : Sample d n) (k : ℕ) :
    martingaleSum x σ τ 𝒟 k =
      ∑ i ∈ ((orderedLowerIndex x (sampleCovariates 𝒟)).take k).toFinset,
        ((𝒟 i).2 - τ) / σ := by rfl

@[simp]
lemma martingaleSum_zero {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) (𝒟 : Sample d n) :
    martingaleSum x σ τ 𝒟 0 = 0 := by simp [martingaleSum]

lemma martingaleSum_eq_listSum {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) (𝒟 : Sample d n) (k : ℕ) :
    martingaleSum x σ τ 𝒟 k =
      (((orderedLowerIndex x (sampleCovariates 𝒟)).take k).map
        (fun i ↦ ((𝒟 i).2 - τ) / σ)).sum := by
  rw [martingaleSum, List.sum_toFinset _ (nodup_orderedLowerIndex x (sampleCovariates 𝒟)).take]

lemma martingaleSum_lowerBallIndices {d n : ℕ} (x : Fin d → ℝ) (r σ τ : ℝ) (𝒟 : Sample d n) :
    martingaleSum x σ τ 𝒟 (lowerBallIndices x r (sampleCovariates 𝒟)).card =
      ∑ i ∈ lowerBallIndices x r (sampleCovariates 𝒟), ((𝒟 i).2 - τ) / σ := by
  rw [martingaleSum, toFinset_take_orderedLowerIndex_eq_lowerBallIndices]

/-- Boundary inversion term at step `k` in the local martingale `p`-value. -/
noncomputable def pHatTerm {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) (𝒟 : Sample d n) (k : ℕ) : ℝ :=
  (52 / 10 : ℝ) * Real.exp (-(max (martingaleSum x σ τ 𝒟 k) 0) ^ 2 / ((20808 / 10000 : ℝ) * k) +
    Real.log (Real.log (2 * k)) / (72 / 100 : ℝ))

lemma pHatTerm_def {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) (𝒟 : Sample d n) (k : ℕ) :
    pHatTerm x σ τ 𝒟 k =
      (52 / 10 : ℝ) *
        Real.exp (-(max (martingaleSum x σ τ 𝒟 k) 0) ^ 2 / ((20808 / 10000 : ℝ) * k) +
          Real.log (Real.log (2 * k)) / (72 / 100 : ℝ)) := by rfl

lemma pHatTerm_pos {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) (𝒟 : Sample d n) (k : ℕ) :
    0 < pHatTerm x σ τ 𝒟 k := by rw [pHatTerm]; exact mul_pos (by norm_num) (Real.exp_pos _)

/-- Local martingale `p`-value `\hat{p}_{\sigma, \tau}(x, \mathcal{D})` for `H_0(x)`. -/
noncomputable def pHat {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) (𝒟 : Sample d n) : ℝ :=
  if h : lowerCount x (sampleCovariates 𝒟) = 0 then 1
  else
    ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
      (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h))
      (pHatTerm x σ τ 𝒟)) ⊓ 1

lemma pHat_def {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) (𝒟 : Sample d n) :
    pHat x σ τ 𝒟 =
      if h : lowerCount x (sampleCovariates 𝒟) = 0 then 1
      else
        ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
          (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr h))
          (pHatTerm x σ τ 𝒟)) ⊓ 1 := by rfl

@[simp]
lemma pHat_of_lowerCount_eq_zero {d n : ℕ} {x : Fin d → ℝ} {σ τ : ℝ} {𝒟 : Sample d n}
    (h : lowerCount x (sampleCovariates 𝒟) = 0) : pHat x σ τ 𝒟 = 1 := by simp [pHat, h]

lemma pHat_of_lowerCount_pos {d n : ℕ} {x : Fin d → ℝ} {σ τ : ℝ} {𝒟 : Sample d n}
    (h : 0 < lowerCount x (sampleCovariates 𝒟)) :
    pHat x σ τ 𝒟 =
      ((Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟))).inf'
        (Finset.nonempty_Icc.mpr h) (pHatTerm x σ τ 𝒟)) ⊓ 1 := by
  simp [pHat, Nat.pos_iff_ne_zero.mp h]

lemma pHat_le_pHatTerm {d n : ℕ} {x : Fin d → ℝ} {σ τ : ℝ} {𝒟 : Sample d n} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ lowerCount x (sampleCovariates 𝒟)) :
    pHat x σ τ 𝒟 ≤ pHatTerm x σ τ 𝒟 k := by
  rw [pHat_of_lowerCount_pos (lt_of_lt_of_le zero_lt_one (hk1.trans hk2))]
  exact inf_le_of_left_le (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))

lemma pHat_le_iff {d n : ℕ} {x : Fin d → ℝ} {σ τ α : ℝ} {𝒟 : Sample d n} (hα : α < 1) :
    pHat x σ τ 𝒟 ≤ α ↔
      ∃ k ∈ Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟)), pHatTerm x σ τ 𝒟 k ≤ α := by
  rw [pHat]; split_ifs with h
  · simp [h, not_le.mpr hα]
  · rw [inf_le_iff]; simp only [not_le.mpr hα, or_false, Finset.inf'_le_iff]

lemma pHat_mem_Ioc {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) (𝒟 : Sample d n) :
    pHat x σ τ 𝒟 ∈ Set.Ioc 0 1 := by
  rw [pHat]; split_ifs with h
  · exact ⟨zero_lt_one, le_rfl⟩
  · refine ⟨lt_inf_iff.mpr ⟨?_, zero_lt_one⟩, inf_le_right⟩
    rw [Finset.lt_inf'_iff]; exact fun k _ ↦ pHatTerm_pos x σ τ 𝒟 k

lemma pHat_pos {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) (𝒟 : Sample d n) : 0 < pHat x σ τ 𝒟 :=
  (pHat_mem_Ioc x σ τ 𝒟).1

lemma pHat_le_one {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) (𝒟 : Sample d n) : pHat x σ τ 𝒟 ≤ 1 :=
  (pHat_mem_Ioc x σ τ 𝒟).2

lemma pHat_eq_of_eq {d n : ℕ} {x₁ x₂ : Fin d → ℝ} (hx : x₁ = x₂) (σ τ : ℝ) (𝒟 : Sample d n) :
    pHat x₁ σ τ 𝒟 = pHat x₂ σ τ 𝒟 := by subst hx; rfl

private lemma orderedLowerIndex_eq_iff {d n : ℕ} {x : Fin d → ℝ} {X : Fin n → (Fin d → ℝ)}
    {L : List (Fin n)} :
    orderedLowerIndex x X = L ↔
      L.Nodup ∧ (∀ i : Fin n, i ∈ L ↔ X i ≤ x) ∧ List.Pairwise (nnDistOrder x X) L := by
  constructor
  · rintro rfl
    exact ⟨nodup_orderedLowerIndex x X, fun _ ↦ mem_orderedLowerIndex,
      pairwise_nnDistOrder_orderedLowerIndex x X⟩
  · rintro ⟨hnodup, hmem, hpair⟩
    have htoFin : L.toFinset = lowerIndices x X := by ext i; simp [hmem i]
    rw [orderedLowerIndex, ← htoFin]; exact (List.toFinset_sort (nnDistOrder x X) hnodup).mpr hpair

private lemma measurableSet_orderedLowerIndex_eq {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {fx : Ω → Fin d → ℝ} {fX : Ω → Fin n → (Fin d → ℝ)}
    (hfx : Measurable fx) (hfX : Measurable fX) (L : List (Fin n)) :
    MeasurableSet {ω : Ω | orderedLowerIndex (fx ω) (fX ω) = L} := by
  have h_eq : {ω : Ω | orderedLowerIndex (fx ω) (fX ω) = L} =
      ({ω : Ω | L.Nodup} ∩ ⋂ i : Fin n, {ω : Ω | i ∈ L ↔ fX ω i ≤ fx ω}) ∩
      {ω : Ω | List.Pairwise (nnDistOrder (fx ω) (fX ω)) L} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      orderedLowerIndex_eq_iff, and_assoc]
  rw [h_eq]
  refine ((MeasurableSet.const L.Nodup).inter (MeasurableSet.iInter fun i ↦ ?_)).inter ?_
  · have hle : MeasurableSet {ω : Ω | fX ω i ≤ fx ω} := by
      have hp : {ω : Ω | fX ω i ≤ fx ω} = ⋂ j : Fin d, {ω : Ω | fX ω i j ≤ fx ω j} := by
        ext ω; simp [Pi.le_def]
      rw [hp]
      exact MeasurableSet.iInter fun j ↦ measurableSet_le
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hfX))
        ((measurable_pi_apply j).comp hfx)
    by_cases hi : i ∈ L
    · simpa only [hi, true_iff] using hle
    · have hset : {ω : Ω | i ∈ L ↔ fX ω i ≤ fx ω} = ({ω : Ω | fX ω i ≤ fx ω})ᶜ := by
        ext ω; simp [hi]
      rw [hset]; exact hle.compl
  · suffices ∀ M : List (Fin n),
        MeasurableSet {ω : Ω | List.Pairwise (nnDistOrder (fx ω) (fX ω)) M} from this L
    intro M
    induction M with
    | nil => simp
    | cons a tl ih =>
      have hcons : {ω : Ω | List.Pairwise (nnDistOrder (fx ω) (fX ω)) (a :: tl)} =
          (⋂ b ∈ tl.toFinset, {ω : Ω | nnDistOrder (fx ω) (fX ω) a b}) ∩
          {ω : Ω | List.Pairwise (nnDistOrder (fx ω) (fX ω)) tl} := by
        ext ω; simp [List.pairwise_cons]
      rw [hcons]
      refine (MeasurableSet.biInter tl.toFinset.countable_toSet fun b _ ↦ ?_).inter ih
      have hna : Measurable fun ω : Ω ↦ ‖fX ω a - fx ω‖ :=
        continuous_norm.measurable.comp (((measurable_pi_apply a).comp hfX).sub hfx)
      have hnb : Measurable fun ω : Ω ↦ ‖fX ω b - fx ω‖ :=
        continuous_norm.measurable.comp (((measurable_pi_apply b).comp hfX).sub hfx)
      have hnn : {ω : Ω | nnDistOrder (fx ω) (fX ω) a b} =
          {ω : Ω | ‖fX ω a - fx ω‖ < ‖fX ω b - fx ω‖} ∪
          ({ω : Ω | ‖fX ω a - fx ω‖ = ‖fX ω b - fx ω‖} ∩ {ω : Ω | a ≤ b}) := by
        ext ω; simp [nnDistOrder]
      rw [hnn]
      exact (measurableSet_lt hna hnb).union
        ((measurableSet_eq_fun hna hnb).inter (MeasurableSet.const (a ≤ b)))

/-- General joint Borel measurability of `ω ↦ pHat (fx ω) σ τ (f𝒟 ω)`. -/
lemma measurable_pHat_comp {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {fx : Ω → Fin d → ℝ} {f𝒟 : Ω → Sample d n}
    (hfx : Measurable fx) (hf𝒟 : Measurable f𝒟) (σ τ : ℝ) :
    Measurable fun ω : Ω ↦ pHat (fx ω) σ τ (f𝒟 ω) := by
  classical
  let validLists : Finset (List (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).biUnion fun s ↦ s.toList.permutations.toFinset
  have hmem_valid : ∀ ω : Ω,
      orderedLowerIndex (fx ω) (sampleCovariates (f𝒟 ω)) ∈ validLists := fun ω ↦ by
    rw [Finset.mem_biUnion]
    exact ⟨lowerIndices (fx ω) (sampleCovariates (f𝒟 ω)), Finset.mem_univ _, by
      rw [List.mem_toFinset, List.mem_permutations]; exact Finset.sort_perm_toList _ _⟩
  let pieceVal (L : List (Fin n)) (𝒟 : Sample d n) : ℝ :=
    if hL : L.length = 0 then 1
    else
      ((Finset.Icc 1 L.length).inf' (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hL))
        (fun k ↦ (52 / 10 : ℝ) *
          Real.exp (-(max (∑ i ∈ (L.take k).toFinset, ((𝒟 i).2 - τ) / σ) 0) ^ 2 /
            ((20808 / 10000 : ℝ) * k) +
            Real.log (Real.log (2 * k)) / (72 / 100 : ℝ)))) ⊓ 1
  have hpiece_meas : ∀ L : List (Fin n), Measurable fun ω : Ω ↦ pieceVal L (f𝒟 ω) := by
    intro L; simp only [pieceVal]; split_ifs with hL
    · exact measurable_const
    · refine Measurable.inf ?_ measurable_const
      have hne : (Finset.Icc 1 L.length).Nonempty :=
        Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hL)
      have hind : ∀ (s : Finset ℕ) (hs : s.Nonempty) (g : ℕ → Ω → ℝ),
          (∀ k ∈ s, Measurable (g k)) → Measurable (fun ω ↦ s.inf' hs (fun k ↦ g k ω)) := by
        intro s hs g hg
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a => simpa using hg a (Finset.mem_singleton_self a)
        | cons a t _ hne' ih =>
          simp_rw [Finset.inf'_cons hne']
          exact (hg a (Finset.mem_cons_self a t)).inf
            (ih fun k hk ↦ hg k (Finset.mem_cons_of_mem hk))
      refine hind _ hne _ fun k _ ↦ ?_
      have hsum : Measurable fun ω : Ω ↦
          ∑ i ∈ (L.take k).toFinset, (((f𝒟 ω i).2 - τ) / σ) :=
        Finset.measurable_fun_sum _ fun i _ ↦
          ((measurable_snd.comp ((measurable_pi_apply i).comp hf𝒟)).sub
            measurable_const).div_const σ
      exact measurable_const.mul (Real.measurable_exp.comp
        ((((hsum.max measurable_const).pow_const 2).neg.div_const _).add measurable_const))
  have heq : (fun ω : Ω ↦ pHat (fx ω) σ τ (f𝒟 ω)) =
      fun ω : Ω ↦ ∑ L ∈ validLists,
        ({ω' : Ω | orderedLowerIndex (fx ω') (sampleCovariates (f𝒟 ω')) = L}).indicator
          (fun ω' ↦ pieceVal L (f𝒟 ω')) ω := by
    ext ω
    rw [Finset.sum_eq_single (orderedLowerIndex (fx ω) (sampleCovariates (f𝒟 ω)))]
    · rw [Set.indicator_of_mem (by simp)]
      simp only [pHat, pieceVal, length_orderedLowerIndex, martingaleSum, pHatTerm]
      rfl
    · intro L' _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
    · intro habs; exact absurd (hmem_valid ω) habs
  rw [heq]
  exact Finset.measurable_fun_sum validLists fun L _ ↦ (hpiece_meas L).indicator
    (measurableSet_orderedLowerIndex_eq hfx (measurable_sampleCovariates.comp hf𝒟) L)

lemma measurable_pHat {d n : ℕ} (x : Fin d → ℝ) (σ τ : ℝ) :
    Measurable fun 𝒟 : Sample d n ↦ pHat x σ τ 𝒟 :=
  measurable_pHat_comp measurable_const measurable_id σ τ

lemma measurable_pHat_samplePoint {d n : ℕ} (i : Fin n) (σ τ : ℝ) :
    Measurable fun 𝒟 : Sample d n ↦ pHat ((𝒟 i).1) σ τ 𝒟 :=
  measurable_pHat_comp (measurable_fst.comp (measurable_pi_apply i)) measurable_id σ τ

end Papers.arxiv_2305_04852
