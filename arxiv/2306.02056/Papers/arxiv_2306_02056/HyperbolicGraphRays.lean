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

public import Papers.arxiv_2306_02056.Defs

import all Papers.arxiv_2306_02056.Defs

/-!
# Combinatorial Geodesic Rays and Tubular Bounds in Hyperbolic Graphs

This module formalizes the geometric preliminaries and combinatorial geodesic ray lemmas on
$\delta$-hyperbolic graphs from Section 2 of Petr Naryshkin and Andrea Vaccaro, *Hyperfiniteness
and Borel asymptotic dimension of boundary actions of hyperbolic groups* (`arXiv:2306.02056`),
under standard Lean axioms inside `namespace Papers.«arxiv-2306.02056»`:

1. **Asymptotic rays and visual vs sequential Gromov boundary**: bounded pointwise-distance
   characterization of `IsAsymptoticRay`, representative existence (`VisualBoundary.exists_rep`),
   the canonical bijection `visualToGromovEquiv` between `VisualBoundary Γ` and
   `Metric.GromovBoundary` on connected locally finite hyperbolic graphs, agreement of
   `visualCGRSet` with `SimpleGraph.cgrSet`, and the subsequence product-topology characterization
   of Gromov boundary convergence (`tendsto_gromovBoundary_iff_subseq_cgrSet`).
2. **Tubular bounds for asymptotic combinatorial geodesic rays**: the $2\delta$ fellow-traveling
   bound for coterminal rays with common origin (`dist_le_two_mul_of_isAsymptoticRay`,
   `dist_le_two_mul_of_visualBoundary_mk_eq`, `dist_le_two_mul_of_mem_cgrSet_delta`) without
   unnecessary connectedness assumptions, and the quantitative shifted $5\delta$ tubular bound
   with both the sharpened strict shift bound `< 2 * (d(x₀, y₀) + 3δ + 1)`
   (`exists_tubular_shifts_strict`, `tubular_lemma_strict`, `tubular_lemma_cgrSet_strict`) and the
   stated bound `≤ 2 * (d(x₀, y₀) + 3δ + 2)` (`tubular_lemma_general`, `tubular_lemma_cgrSet`).
3. **Geodesic segment substitution in combinatorial geodesic rays**: `substituteRaySegment` and
   `substituteRayWalk`, preserving `SimpleGraph.IsCombGeodesicRay`, origin, eventual tail,
   `IsAsymptoticRay`, `VisualBoundary.mk`, `visualCGRSet`, and `SimpleGraph.cgrSet` on arbitrary
   graphs.

## Main declarations

- `Papers.«arxiv-2306.02056».VisualBoundary.exists_rep`,
  `Papers.«arxiv-2306.02056».visualToGromovEquiv`,
  `Papers.«arxiv-2306.02056».visualCGRSet_eq_cgrSet`,
  `Papers.«arxiv-2306.02056».tendsto_gromovBoundary_iff_subseq_cgrSet`
- `Papers.«arxiv-2306.02056».dist_le_two_mul_of_isAsymptoticRay`,
  `Papers.«arxiv-2306.02056».dist_le_two_mul_of_visualBoundary_mk_eq`,
  `Papers.«arxiv-2306.02056».dist_le_two_mul_of_mem_cgrSet_delta`
- `Papers.«arxiv-2306.02056».exists_tubular_shifts_strict`,
  `Papers.«arxiv-2306.02056».tubular_lemma_strict`,
  `Papers.«arxiv-2306.02056».tubular_lemma_general`,
  `Papers.«arxiv-2306.02056».tubular_lemma_cgrSet_strict`,
  `Papers.«arxiv-2306.02056».tubular_lemma_cgrSet`
- `Papers.«arxiv-2306.02056».substituteRaySegment`,
  `Papers.«arxiv-2306.02056».substituteRayWalk`,
  `Papers.«arxiv-2306.02056».isCombGeodesicRay_substituteRaySegment`,
  `Papers.«arxiv-2306.02056».isCombGeodesicRay_substituteRayWalk`

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{S.pre}`, lines
208–337):
- Gromov boundary via visual rays and sequential product convergence (lines 221–246):
  `visualToGromovEquiv`, `visualCGRSet_eq_cgrSet`, `tendsto_gromovBoundary_iff_subseq_cgrSet`.
- `\label{lemma:TubularLemma}` part `\label{lemma:item1}` (lines 249–256, 269):
  `dist_le_two_mul_floor_of_isAsymptoticRay`, `dist_le_two_mul_of_isAsymptoticRay`,
  `dist_le_two_mul_of_visualBoundary_mk_eq`, `dist_le_two_mul_of_mem_cgrSet_delta`.
- `\label{lemma:TubularLemma}` part (2) (lines 257–321): `exists_tubular_shifts_nat`,
  `exists_tubular_shifts_strict`, `tubular_lemma_strict`, `tubular_lemma_general`,
  `tubular_lemma_cgrSet_strict`, `tubular_lemma_cgrSet`.
- `\label{lemma:SubstitutionInCGR}` (lines 323–337): `substituteRaySegment`,
  `substituteRayWalk`, `isCombGeodesicRay_substituteRaySegment`,
  `isCombGeodesicRay_substituteRayWalk`, `mem_cgrSet_substituteRayWalk`.

-/

public section

open Filter Function Set SimpleGraph Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_02056

/-! ### 1. Reachability, Asymptotic Rays, and Visual vs Sequential Gromov Boundary -/

section AsymptoticAndBoundary

private lemma reachable_of_adj_succ {V : Type*} {Γ : SimpleGraph V} {γ : ℕ → V}
    (hadj : ∀ n : ℕ, Γ.Adj (γ n) (γ (n + 1))) :
    ∀ {a b : ℕ}, a ≤ b → Γ.Reachable (γ a) (γ b) ∧ Γ.dist (γ a) (γ b) ≤ b - a := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
  | succ d ih =>
    obtain ⟨hr, hd⟩ := ih (Nat.le_add_right a d)
    have hstep := hadj (a + d)
    rw [← Nat.add_assoc]
    refine ⟨hr.trans hstep.reachable, ?_⟩
    have htri := hr.dist_triangle_left (γ (a + d + 1))
    have h1 : Γ.dist (γ (a + d)) (γ (a + d + 1)) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hstep
    omega

private lemma reachable_ray {V : Type*} {Γ : SimpleGraph V} {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) (m n : ℕ) : Γ.Reachable (γ m) (γ n) := by
  have h0m := (reachable_of_adj_succ hγ.adj_succ (Nat.zero_le m)).1
  have h0n := (reachable_of_adj_succ hγ.adj_succ (Nat.zero_le n)).1
  exact h0m.symm.trans h0n

private lemma reachable_walk_getVert {V : Type*} {Γ : SimpleGraph V} {u v : V}
    (p : Γ.Walk u v) : ∀ i : ℕ, Γ.Reachable u (p.getVert i)
  | 0 => by rw [Walk.getVert_zero]
  | i + 1 => by
    by_cases hi : i < p.length
    · exact (reachable_walk_getVert p i).trans (p.adj_getVert_succ hi).reachable
    · rw [p.getVert_of_length_le (by omega)]
      exact p.reachable

private lemma reachable_of_mem_support {V : Type*} {Γ : SimpleGraph V} {u v w : V}
    {p : Γ.Walk u v} (hw : w ∈ p.support) : Γ.Reachable u w := by
  obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hw
  have hk_le : k ≤ p.length := by rw [Walk.length_support] at hk_lt; omega
  rw [← p.getVert_eq_support_getElem hk_le]
  exact reachable_walk_getVert p k

private lemma reachable_and_dist_le_of_edist_le {V : Type*} {Γ : SimpleGraph V} {u v : V}
    {C : ℕ} (h : Γ.edist u v ≤ C) : Γ.Reachable u v ∧ Γ.dist u v ≤ C := by
  have hne : Γ.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top C) h
  have hr : Γ.Reachable u v := SimpleGraph.reachable_of_edist_ne_top hne
  rw [← hr.coe_dist_eq_edist, ENat.natCast_le_natCast] at h
  exact ⟨hr, h⟩

private lemma bdd_dist_of_eventually_exists_dist_le {V : Type*} {Γ : SimpleGraph V}
    {γ₀ γ₁ : ℕ → V} (h₀ : Γ.IsCombGeodesicRay γ₀) (h₁ : Γ.IsCombGeodesicRay γ₁)
    (hreach : Γ.Reachable (γ₀ 0) (γ₁ 0)) {N₀ C : ℕ}
    (hev : ∀ n ≥ N₀, ∃ m : ℕ, Γ.dist (γ₀ n) (γ₁ m) ≤ C) :
    ∃ B : ℕ, ∀ n : ℕ, Γ.dist (γ₀ n) (γ₁ n) ≤ B := by
  let D : ℕ := Γ.dist (γ₀ 0) (γ₁ 0)
  have hr₀₁ : ∀ a b : ℕ, Γ.Reachable (γ₀ a) (γ₁ b) := fun a b ↦
    (reachable_ray h₀ a 0).trans (hreach.trans (reachable_ray h₁ 0 b))
  refine ⟨D + 2 * N₀ + 2 * C, fun n ↦ ?_⟩
  by_cases hn : n < N₀
  · have ht1 := (reachable_ray h₀ n 0).dist_triangle_left (γ₁ n)
    have ht2 := hreach.dist_triangle_left (γ₁ n)
    have hd0 : Γ.dist (γ₀ n) (γ₀ 0) = n := by
      rw [SimpleGraph.dist_comm, h₀.dist_of_le (Nat.zero_le n), Nat.sub_zero]
    have hd1 : Γ.dist (γ₁ 0) (γ₁ n) = n := by
      rw [h₁.dist_of_le (Nat.zero_le n), Nat.sub_zero]
    omega
  · obtain ⟨m, hm⟩ := hev n (Nat.le_of_not_lt hn)
    have ht_n1 := hreach.dist_triangle_left (γ₀ n)
    have ht_n2 := (reachable_ray h₁ 0 m).dist_triangle_left (γ₀ n)
    have ht_m1 := hreach.symm.dist_triangle_left (γ₁ m)
    have ht_m2 := (reachable_ray h₀ 0 n).dist_triangle_left (γ₁ m)
    have hd0 : Γ.dist (γ₀ 0) (γ₀ n) = n := by rw [h₀.dist_of_le (Nat.zero_le n), Nat.sub_zero]
    have hd1 : Γ.dist (γ₁ 0) (γ₁ m) = m := by rw [h₁.dist_of_le (Nat.zero_le m), Nat.sub_zero]
    have hcomm0 : Γ.dist (γ₁ 0) (γ₀ 0) = D := SimpleGraph.dist_comm
    have hcomm_mn : Γ.dist (γ₁ m) (γ₀ n) = Γ.dist (γ₀ n) (γ₁ m) := SimpleGraph.dist_comm
    have hmn_dist : Γ.dist (γ₁ m) (γ₁ n) = Nat.dist m n :=
      SimpleGraph.isCombGeodesicRay_iff.mp h₁ m n
    have ht_fin := (hr₀₁ n m).dist_triangle_left (γ₁ n)
    rcases le_total m n with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle] at hmn_dist; omega
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle] at hmn_dist; omega

private lemma isAsymptoticRay_of_eventually_exists_dist_le {V : Type*} {Γ : SimpleGraph V}
    {γ₀ γ₁ : ℕ → V} (h₀ : Γ.IsCombGeodesicRay γ₀) (h₁ : Γ.IsCombGeodesicRay γ₁)
    (hreach : Γ.Reachable (γ₀ 0) (γ₁ 0)) {N₀ C : ℕ}
    (hev : ∀ n ≥ N₀, ∃ m : ℕ, Γ.dist (γ₀ n) (γ₁ m) ≤ C) :
    IsAsymptoticRay Γ γ₀ γ₁ := by
  obtain ⟨B, hB⟩ := bdd_dist_of_eventually_exists_dist_le h₀ h₁ hreach hev
  have hr₀₁ : ∀ n : ℕ, Γ.Reachable (γ₀ n) (γ₁ n) := fun n ↦
    (reachable_ray h₀ n 0).trans (hreach.trans (reachable_ray h₁ 0 n))
  rw [isAsymptoticRay_iff]
  refine ⟨B, fun n ↦ ⟨n, ?_⟩, fun n ↦ ⟨n, ?_⟩⟩
  · rw [← (hr₀₁ n).coe_dist_eq_edist, ENat.natCast_le_natCast]; exact hB n
  · rw [SimpleGraph.edist_comm, ← (hr₀₁ n).coe_dist_eq_edist, ENat.natCast_le_natCast]
    exact hB n

/-- Two combinatorial geodesic rays `γ₀, γ₁` in a simple graph `Γ` satisfy `IsAsymptoticRay Γ γ₀ γ₁`
if and only if `γ₀ 0` reaches `γ₁ 0` and the pointwise graph distances `Γ.dist (γ₀ n) (γ₁ n)` are
uniformly bounded. -/
theorem isAsymptoticRay_iff_reachable_and_bdd_dist {V : Type*} {Γ : SimpleGraph V}
    {γ₀ γ₁ : ℕ → V} (h₀ : Γ.IsCombGeodesicRay γ₀) (h₁ : Γ.IsCombGeodesicRay γ₁) :
    IsAsymptoticRay Γ γ₀ γ₁ ↔
      Γ.Reachable (γ₀ 0) (γ₁ 0) ∧ ∃ B : ℕ, ∀ n : ℕ, Γ.dist (γ₀ n) (γ₁ n) ≤ B := by
  constructor
  · intro hasymp
    rw [isAsymptoticRay_iff] at hasymp
    obtain ⟨C, hC₁, _⟩ := hasymp
    obtain ⟨m₀, hm₀⟩ := hC₁ 0
    have hr0 : Γ.Reachable (γ₀ 0) (γ₁ 0) :=
      (reachable_and_dist_le_of_edist_le hm₀).1.trans (reachable_ray h₁ m₀ 0)
    refine ⟨hr0, bdd_dist_of_eventually_exists_dist_le h₀ h₁ hr0 (N₀ := 0) (C := C) fun n _ ↦ ?_⟩
    obtain ⟨m, hm⟩ := hC₁ n
    exact ⟨m, (reachable_and_dist_le_of_edist_le hm).2⟩
  · rintro ⟨hr0, B, hB⟩
    exact isAsymptoticRay_of_eventually_exists_dist_le h₀ h₁ hr0 (N₀ := 0) (C := B)
      fun n _ ↦ ⟨n, hB n⟩

/-- In a `ν`-Rips hyperbolic graph, two combinatorial geodesic rays are asymptotic if and only if
they converge to the same point of `Metric.GromovBoundary`. -/
theorem isAsymptoticRay_iff_limit_eq {V : Type*} {Γ : SimpleGraph V} {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o : V) {γ₀ γ₁ : ℕ → V}
    (h₀ : Γ.IsCombGeodesicRay γ₀) (h₁ : Γ.IsCombGeodesicRay γ₁) :
    IsAsymptoticRay Γ γ₀ γ₁ ↔ h₀.limit hrips o = h₁.limit hrips o := by
  rw [isAsymptoticRay_iff_reachable_and_bdd_dist h₀ h₁, h₀.limit_eq_iff_bdd_dist hrips o h₁]
  exact and_iff_right (hrips.connected (γ₀ 0) (γ₁ 0))

/-- Every point of `VisualBoundary Γ` is represented by a combinatorial geodesic ray. -/
theorem VisualBoundary.exists_rep {V : Type*} {Γ : SimpleGraph V} (η : VisualBoundary Γ) :
    ∃ (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ), VisualBoundary.mk γ hγ = η :=
  Quotient.ind (motive := fun ξ ↦ ∃ (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ),
    VisualBoundary.mk γ hγ = ξ) (fun q ↦ ⟨q.1, q.2, rfl⟩) η

/-- Elimination principle for predicates on `VisualBoundary Γ`. -/
theorem VisualBoundary.ind {V : Type*} {Γ : SimpleGraph V} {P : VisualBoundary Γ → Prop}
    (hmk : ∀ (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ), P (VisualBoundary.mk γ hγ))
    (η : VisualBoundary Γ) : P η := by
  obtain ⟨γ, hγ, rfl⟩ := η.exists_rep
  exact hmk γ hγ

/-- Canonical embedding of `VisualBoundary Γ` into `Metric.GromovBoundary` for any `ν`-Rips
hyperbolic graph `Γ`. -/
noncomputable def visualToGromovMap {V : Type*} {Γ : SimpleGraph V} {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o : V) (η : VisualBoundary Γ) :
    @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic :=
  η.exists_rep.choose_spec.choose.limit hrips o

@[simp]
theorem visualToGromovMap_mk {V : Type*} {Γ : SimpleGraph V} {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o : V) (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ) :
    visualToGromovMap hrips o (VisualBoundary.mk γ hγ) = hγ.limit hrips o := by
  let hrep := (VisualBoundary.mk γ hγ).exists_rep
  have heq : VisualBoundary.mk hrep.choose hrep.choose_spec.choose = VisualBoundary.mk γ hγ :=
    hrep.choose_spec.choose_spec
  rw [VisualBoundary.mk_eq_mk_iff, isAsymptoticRay_iff_limit_eq hrips o] at heq
  exact heq

theorem visualToGromovMap_injective {V : Type*} {Γ : SimpleGraph V} {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o : V) :
    Function.Injective (visualToGromovMap hrips o) := by
  intro η₁ η₂ h
  obtain ⟨γ₁, hγ₁, rfl⟩ := η₁.exists_rep
  obtain ⟨γ₂, hγ₂, rfl⟩ := η₂.exists_rep
  rw [visualToGromovMap_mk, visualToGromovMap_mk, ← isAsymptoticRay_iff_limit_eq hrips o,
    ← VisualBoundary.mk_eq_mk_iff] at h
  exact h

/-- Canonical bijection between `VisualBoundary Γ` and `Metric.GromovBoundary` on a connected
locally finite Rips-hyperbolic graph `Γ`, sending `VisualBoundary.mk γ hγ` to `hγ.limit hrips o`. -/
noncomputable def visualToGromovEquiv {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite] {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o : V) :
    VisualBoundary Γ ≃
      @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
        hrips.isGromovHyperbolic :=
  Equiv.ofBijective (visualToGromovMap hrips o) ⟨visualToGromovMap_injective hrips o, fun ξ ↦ by
    obtain ⟨γ, hγ, _, hlim⟩ :=
      SimpleGraph.nonempty_cgrSet_of_isFine hrips (SimpleGraph.isFine_of_locallyFinite Γ) o o ξ
    exact ⟨VisualBoundary.mk γ hγ, (visualToGromovMap_mk hrips o γ hγ).trans hlim⟩⟩

@[simp]
theorem visualToGromovEquiv_mk {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite] {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o : V) (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ) :
    visualToGromovEquiv hrips o (VisualBoundary.mk γ hγ) = hγ.limit hrips o :=
  visualToGromovMap_mk hrips o γ hγ

@[simp]
theorem visualToGromovEquiv_symm_limit {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite] {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o : V) (γ : ℕ → V) (hγ : Γ.IsCombGeodesicRay γ) :
    (visualToGromovEquiv hrips o).symm (hγ.limit hrips o) = VisualBoundary.mk γ hγ := by
  apply (visualToGromovEquiv hrips o).injective
  simp

/-- Exact agreement of `visualCGRSet` and `SimpleGraph.cgrSet` under `visualToGromovEquiv`. -/
theorem visualCGRSet_eq_cgrSet {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite] {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V) (η : VisualBoundary Γ) :
    visualCGRSet Γ x η = SimpleGraph.cgrSet hrips o x (visualToGromovEquiv hrips o η) := by
  ext γ
  rw [mem_visualCGRSet_iff, SimpleGraph.mem_cgrSet_iff]
  refine exists_congr fun hγ ↦ and_congr_right fun _ ↦ ?_
  rw [← (visualToGromovEquiv hrips o).apply_eq_iff_eq, visualToGromovEquiv_mk]

private lemma finite_walk_getVert_slice {V : Type*} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    (x₀ : V) : ∀ i : ℕ, {v : V | ∃ (w : V) (p : Γ.Walk x₀ w), p.getVert i = v}.Finite
  | 0 => (Set.finite_singleton x₀).subset fun _ ⟨_, p, hp⟩ ↦ by
      rw [Set.mem_singleton_iff, ← hp, Walk.getVert_zero]
  | i + 1 => by
    have hprev := finite_walk_getVert_slice Γ x₀ i
    refine (hprev.union (hprev.biUnion fun u _ ↦ Set.toFinite (Γ.neighborSet u))).subset ?_
    rintro v ⟨w, p, rfl⟩
    by_cases hi : i < p.length
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨p.getVert i, ⟨w, p, rfl⟩, p.adj_getVert_succ hi⟩)
    · rw [p.getVert_of_length_le (by omega)]
      exact Or.inl ⟨w, p, p.getVert_of_length_le (by omega)⟩

private noncomputable def konigSliceSeq {V : Type*} (f : ℕ → ℕ → V)
    (hstep : ∀ (i : ℕ) (S : Set ℕ), S.Infinite → ∃ v : V, (S ∩ {n | f n i = v}).Infinite) :
    ℕ → {q : V × Set ℕ // q.2.Infinite}
  | 0 =>
    let h := hstep 0 Set.univ Set.infinite_univ
    ⟨(h.choose, Set.univ ∩ {n | f n 0 = h.choose}), h.choose_spec⟩
  | i + 1 =>
    let prev := konigSliceSeq f hstep i
    let h := hstep (i + 1) prev.1.2 prev.2
    ⟨(h.choose, prev.1.2 ∩ {n | f n (i + 1) = h.choose}), h.choose_spec⟩

private lemma exists_konig_limit_of_finite_slices {V : Type*} (f : ℕ → ℕ → V)
    (hfin : ∀ i : ℕ, (Set.range fun n ↦ f n i).Finite) :
    ∃ (γ : ℕ → V) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ i k : ℕ, i ≤ k → f (ψ k) i = γ i := by
  classical
  have hstep : ∀ (i : ℕ) (S : Set ℕ), S.Infinite →
      ∃ v : V, (S ∩ {n : ℕ | f n i = v}).Infinite := fun i S hS ↦ by
    by_contra hall; push Not at hall
    exact hS (((hfin i).biUnion fun v _ ↦ hall v).subset fun n hn ↦
      Set.mem_iUnion₂.mpr ⟨f n i, ⟨n, rfl⟩, hn, rfl⟩)
  let B := konigSliceSeq f hstep
  let γ : ℕ → V := fun i ↦ (B i).1.1
  let S : ℕ → Set ℕ := fun i ↦ (B i).1.2
  have hS_inf : ∀ i, (S i).Infinite := fun i ↦ (B i).2
  have hS_sub : ∀ {i j : ℕ}, i ≤ j → S j ⊆ S i := fun {i j} hij ↦ by
    induction hij with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (Set.inter_subset_left : S (k + 1) ⊆ S k).trans ih
  have hS_eq : ∀ i n, n ∈ S i → f n i = γ i := fun i n hn ↦ by
    cases i with | zero => exact hn.2 | succ _ => exact hn.2
  let ψ : ℕ → ℕ := Nat.rec (hS_inf 0).nonempty.some fun k prev ↦
    ((hS_inf (k + 1)).exists_gt prev).choose
  have hψ_mem : ∀ k : ℕ, ψ k ∈ S k := fun k ↦ by
    cases k with
    | zero => exact (hS_inf 0).nonempty.some_mem
    | succ k => exact ((hS_inf (k + 1)).exists_gt (ψ k)).choose_spec.1
  have hψ_lt : ∀ k : ℕ, ψ k < ψ (k + 1) := fun k ↦
    ((hS_inf (k + 1)).exists_gt (ψ k)).choose_spec.2
  exact ⟨γ, ψ, strictMono_nat_of_lt_succ hψ_lt, fun i k hik ↦ hS_eq i (ψ k) (hS_sub hik (hψ_mem k))⟩

/-- Sequential convergence in `Metric.GromovBoundary` on a connected locally finite Rips-hyperbolic
graph characterized by $2\nu$-closeness of combinatorial geodesic rays starting at `x`. -/
theorem tendsto_gromovBoundary_iff_cgrSet_close_locallyFinite {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {ι : Type*} {l : Filter ι} {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    {ηs : ι → @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic} :
    let _ : MetricSpace V := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
    Tendsto ηs l (𝓝 η) ↔
      ∀ m : ℕ, ∀ᶠ i in l, ∃ γ ∈ SimpleGraph.cgrSet hrips o x (ηs i),
        ∃ ρ ∈ SimpleGraph.cgrSet hrips o x η, ∀ t ≤ m, Γ.dist (γ t) (ρ t) ≤ 2 * ν :=
  SimpleGraph.tendsto_gromovBoundary_iff_cgrSet_close hrips o x
    (SimpleGraph.nonempty_cgrSet_of_isFine hrips (SimpleGraph.isFine_of_locallyFinite Γ) o x)

/-- Subsequence characterization of sequential convergence in `Metric.GromovBoundary` on a
connected locally finite Rips-hyperbolic graph via pointwise convergence of combinatorial geodesic
rays in `ℕ → V` equipped with the product of the discrete topology on `V`. -/
theorem tendsto_gromovBoundary_iff_subseq_cgrSet {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {ν : ℕ} (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    {ηs : ℕ → @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic} :
    let _ : MetricSpace V := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
    Tendsto ηs atTop (𝓝 η) ↔
      ∃ Γs : ℕ → (ℕ → V), (∀ n : ℕ, Γs n ∈ SimpleGraph.cgrSet hrips o x (ηs n)) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∃ γ ∈ SimpleGraph.cgrSet hrips o x η, Tendsto (fun k ↦ Γs (φ (ψ k))) atTop (𝓝 γ) := by
  classical
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  have _ : DiscreteTopology V := hrips.connected.discreteTopology
  have hne := SimpleGraph.nonempty_cgrSet_of_isFine hrips
    (SimpleGraph.isFine_of_locallyFinite Γ) o x
  refine (SimpleGraph.tendsto_gromovBoundary_iff_cgrSet_close hrips o x hne).trans ⟨?_, ?_⟩
  · intro hclose
    let Γs : ℕ → (ℕ → V) := fun n ↦ (hne (ηs n)).choose
    have hΓs : ∀ n : ℕ, Γs n ∈ SimpleGraph.cgrSet hrips o x (ηs n) :=
      fun n ↦ (hne (ηs n)).choose_spec
    refine ⟨Γs, hΓs, fun φ hφ ↦ ?_⟩
    have hfin : ∀ i : ℕ, (Set.range fun k ↦ Γs (φ k) i).Finite := fun i ↦ by
      refine (finite_walk_getVert_slice Γ x i).subset ?_
      rintro v ⟨k, rfl⟩
      obtain ⟨hray, hx0, _⟩ := hΓs (φ k)
      refine ⟨Γs (φ k) (0 + i), (hray.walk 0 i).copy hx0 rfl, ?_⟩
      rw [Walk.getVert_copy, hray.walk_getVert 0 i le_rfl, Nat.zero_add]
    obtain ⟨γ, ψ, hψ, heq⟩ := exists_konig_limit_of_finite_slices (fun k i ↦ Γs (φ k) i) hfin
    have hγ0 : γ 0 = x := by rw [← heq 0 0 le_rfl]; exact (hΓs (φ (ψ 0))).choose_spec.1
    have hγ_ray : Γ.IsCombGeodesicRay γ := by
      rw [SimpleGraph.isCombGeodesicRay_iff]
      intro a b
      let K := max a b
      rw [← heq a K (le_max_left a b), ← heq b K (le_max_right a b)]
      exact SimpleGraph.isCombGeodesicRay_iff.mp (hΓs (φ (ψ K))).choose a b
    have htend : Tendsto (fun k ↦ Γs (φ (ψ k))) atTop (𝓝 γ) := by
      rw [tendsto_pi_nhds]
      intro i
      refine Tendsto.congr' (eventually_atTop.mpr ⟨i, fun k hik ↦ (heq i k hik).symm⟩)
        tendsto_const_nhds
    obtain ⟨ρ₀, hρ₀⟩ := hne η
    have ⟨hρ₀_ray, _, hρ₀_lim⟩ := hρ₀
    have hbdd : ∀ t : ℕ, Γ.dist (γ t) (ρ₀ t) ≤ 6 * ν := fun t ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hclose t)
      let K := max t N
      have hφψ : N ≤ φ (ψ K) := (le_max_right t N).trans ((hψ.id_le K).trans (hφ.id_le (ψ K)))
      obtain ⟨γ', hγ', ρ, hρ, hd'⟩ := hN (φ (ψ K)) hφψ
      have hd1 : Γ.dist (γ t) (γ' t) ≤ 2 * ν := by
        rw [← heq t K (le_max_left t N)]
        exact SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips o x (hΓs (φ (ψ K))) hγ' t
      have hd2 : Γ.dist (γ' t) (ρ t) ≤ 2 * ν := hd' t le_rfl
      have hd3 : Γ.dist (ρ t) (ρ₀ t) ≤ 2 * ν :=
        SimpleGraph.dist_le_two_mul_of_mem_cgrSet hrips o x hρ hρ₀ t
      have ht1 := hrips.connected.dist_triangle (u := γ t) (v := γ' t) (w := ρ₀ t)
      have ht2 := hrips.connected.dist_triangle (u := γ' t) (v := ρ t) (w := ρ₀ t)
      omega
    have hlim : hγ_ray.limit hrips o = η :=
      ((hγ_ray.limit_eq_iff_bdd_dist hrips o hρ₀_ray).mpr ⟨6 * ν, hbdd⟩).trans hρ₀_lim
    exact ⟨ψ, hψ, γ, ⟨hγ_ray, hγ0, hlim⟩, htend⟩
  · rintro ⟨Γs, hΓs, hsub⟩ m
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, ¬ (∃ γ ∈ SimpleGraph.cgrSet hrips o x (ηs n),
        ∃ ρ ∈ SimpleGraph.cgrSet hrips o x η, ∀ t ≤ m, Γ.dist (γ t) (ρ t) ≤ 2 * ν) := by
      rwa [Filter.not_eventually] at hnot
    have hinf : {n : ℕ | ¬ (∃ γ ∈ SimpleGraph.cgrSet hrips o x (ηs n),
        ∃ ρ ∈ SimpleGraph.cgrSet hrips o x η, ∀ t ≤ m, Γ.dist (γ t) (ρ t) ≤ 2 * ν)}.Infinite :=
      Nat.frequently_atTop_iff_infinite.mp hfreq
    let φ : ℕ → ℕ := Nat.rec hinf.nonempty.some fun _ prev ↦ (hinf.exists_gt prev).choose
    have hφ_mem : ∀ k : ℕ, φ k ∈ {n : ℕ | ¬ (∃ γ ∈ SimpleGraph.cgrSet hrips o x (ηs n),
        ∃ ρ ∈ SimpleGraph.cgrSet hrips o x η, ∀ t ≤ m, Γ.dist (γ t) (ρ t) ≤ 2 * ν)} := fun k ↦ by
      cases k with
      | zero => exact hinf.nonempty.some_mem
      | succ k => exact (hinf.exists_gt (φ k)).choose_spec.1
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hinf.exists_gt (φ k)).choose_spec.2
    obtain ⟨ψ, _, ρ, hρ, htend⟩ := hsub φ hφ
    have hall : ∀ᶠ k in atTop, ∀ t ∈ Finset.range (m + 1), Γs (φ (ψ k)) t = ρ t := by
      rw [Filter.eventually_all_finset]
      intro t _
      exact (tendsto_pi_nhds.mp htend t).eventually (isOpen_discrete {ρ t} |>.mem_nhds rfl)
    obtain ⟨K, hK⟩ := hall.exists
    exact hφ_mem (ψ K) ⟨Γs (φ (ψ K)), hΓs (φ (ψ K)), ρ, hρ, fun t ht ↦ by
      rw [hK t (Finset.mem_range.mpr (by omega)), SimpleGraph.dist_self]; omega⟩

end AsymptoticAndBoundary

/-! ### 2. Tubular Bounds for Asymptotic Combinatorial Geodesic Rays -/

section TubularBounds

private lemma dist_add_dist_eq_of_mem_geodesic_walk {V : Type*} {Γ : SimpleGraph V}
    {a b : V} {q : Γ.Walk a b} (hq : q.IsGeodesic) {u : V} (hu : u ∈ q.support) :
    Γ.dist a u + Γ.dist u b = Γ.dist a b := by
  obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hu
  have hk_le : k ≤ q.length := by rw [Walk.length_support] at hk_lt; omega
  rw [← q.getVert_eq_support_getElem hk_le]
  have h1 := hq.dist_getVert (Nat.zero_le k) hk_le
  have h2 := hq.dist_getVert hk_le le_rfl
  have hlen : q.length = Γ.dist a b := Walk.isGeodesic_iff.mp hq
  rw [Walk.getVert_zero, Nat.sub_zero] at h1
  rw [Walk.getVert_length, hlen] at h2
  omega

/-- Sharp integer $2\lfloor\delta\rfloor_+$-fellow-traveling bound for asymptotic combinatorial
geodesic rays starting at the same vertex in any $\delta$-hyperbolic graph, without requiring global
connectedness of `Γ`. -/
theorem dist_le_two_mul_floor_of_isAsymptoticRay {V : Type*} {Γ : SimpleGraph V} {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic Γ δ) {γ₀ γ₁ : ℕ → V}
    (h₀ : Γ.IsCombGeodesicRay γ₀) (h₁ : Γ.IsCombGeodesicRay γ₁)
    (hasymp : IsAsymptoticRay Γ γ₀ γ₁) (h0 : γ₀ 0 = γ₁ 0) (n : ℕ) :
    Γ.dist (γ₀ n) (γ₁ n) ≤ 2 * ⌊δ⌋₊ := by
  obtain ⟨_, B, hB⟩ := (isAsymptoticRay_iff_reachable_and_bdd_dist h₀ h₁).mp hasymp
  let ν : ℕ := ⌊δ⌋₊
  let M : ℕ := n + ν + B + 1
  have hnM : n ≤ M := by omega
  have hrM : Γ.Reachable (γ₁ M) (γ₀ M) :=
    (reachable_ray h₁ M 0).trans (h0 ▸ reachable_ray h₀ 0 M)
  obtain ⟨p₃, hp₃_len⟩ := hrM.exists_walk_length_eq_dist
  have hp₃ : p₃.IsGeodesic := Walk.isGeodesic_iff.mpr hp₃_len
  let p₁ : Γ.Walk (γ₀ 0) (γ₀ M) := (h₀.walk 0 M).copy rfl (congrArg γ₀ (Nat.zero_add M))
  let p₂ : Γ.Walk (γ₀ 0) (γ₁ M) := (h₁.walk 0 M).copy h0.symm (congrArg γ₁ (Nat.zero_add M))
  have hp₁ : p₁.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_copy, h₀.walk_length,
      h₀.dist_of_le (Nat.zero_le M), Nat.sub_zero]
  have hp₂ : p₂.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_copy, h₁.walk_length, h0,
      h₁.dist_of_le (Nat.zero_le M), Nat.sub_zero]
  have hw₁ : γ₀ n ∈ p₁.support := by
    rw [Walk.support_copy]; simpa using h₀.mem_support_walk 0 M hnM
  obtain ⟨u, hu, hdu_real⟩ := (isGraphDeltaHyperbolic_iff.mp hδ).2 hp₁ hp₂ hp₃ (γ₀ n) hw₁
  have hdu : Γ.dist (γ₀ n) u ≤ ν := (Nat.le_floor_iff hδ.pos.le).mpr hdu_real
  rcases hu with hu₂ | hu₃
  · rw [Walk.support_copy] at hu₂
    obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hu₂
    have hr_le : r ≤ M := by rw [Walk.length_support, h₁.walk_length] at hr_lt; omega
    rw [← (h₁.walk 0 M).getVert_eq_support_getElem (by rw [h₁.walk_length]; exact hr_le),
      h₁.walk_getVert 0 M hr_le, Nat.zero_add] at hdu
    have hru : Γ.Reachable (γ₀ n) (γ₁ r) :=
      (reachable_ray h₀ n 0).trans (h0 ▸ reachable_ray h₁ 0 r)
    have ht1 := (reachable_ray h₀ 0 n).dist_triangle_left (γ₁ r)
    have ht2 := (h0 ▸ reachable_ray h₁ 0 r : Γ.Reachable (γ₀ 0) (γ₁ r)).dist_triangle_left (γ₀ n)
    have hd0n : Γ.dist (γ₀ 0) (γ₀ n) = n := by rw [h₀.dist_of_le (Nat.zero_le n), Nat.sub_zero]
    have hd0r : Γ.dist (γ₀ 0) (γ₁ r) = r := by
      rw [h0, h₁.dist_of_le (Nat.zero_le r), Nat.sub_zero]
    have hcomm : Γ.dist (γ₁ r) (γ₀ n) = Γ.dist (γ₀ n) (γ₁ r) := SimpleGraph.dist_comm
    have h1rn : Γ.dist (γ₁ r) (γ₁ n) = Nat.dist r n :=
      SimpleGraph.isCombGeodesicRay_iff.mp h₁ r n
    have ht3 := hru.dist_triangle_left (γ₁ n)
    rcases le_total r n with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle] at h1rn; omega
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle] at h1rn; omega
  · exfalso
    have hru : Γ.Reachable (γ₀ n) u :=
      (reachable_ray h₀ n 0).trans
        ((h0 ▸ reachable_ray h₁ 0 M).trans (reachable_of_mem_support hu₃))
    have hsum := dist_add_dist_eq_of_mem_geodesic_walk hp₃ hu₃
    have hBM : Γ.dist (γ₁ M) (γ₀ M) ≤ B := by rw [SimpleGraph.dist_comm]; exact hB M
    have ht1 := hru.dist_triangle_left (γ₀ M)
    have ht2 := (reachable_ray h₀ 0 n).dist_triangle_left u
    have ht3 := ((reachable_ray h₀ 0 n).trans hru).dist_triangle_left (γ₁ M)
    have hdnM : Γ.dist (γ₀ n) (γ₀ M) = M - n := h₀.dist_of_le hnM
    have hd0n : Γ.dist (γ₀ 0) (γ₀ n) = n := by rw [h₀.dist_of_le (Nat.zero_le n), Nat.sub_zero]
    have hd0M : Γ.dist (γ₀ 0) (γ₁ M) = M := by
      rw [h0, h₁.dist_of_le (Nat.zero_le M), Nat.sub_zero]
    have hcomm_u : Γ.dist u (γ₁ M) = Γ.dist (γ₁ M) u := SimpleGraph.dist_comm
    omega

/-- Real $2\delta$-fellow-traveling bound for asymptotic combinatorial geodesic rays starting at the
same vertex in any $\delta$-hyperbolic graph. -/
theorem dist_le_two_mul_of_isAsymptoticRay {V : Type*} {Γ : SimpleGraph V} {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic Γ δ) {γ₀ γ₁ : ℕ → V}
    (h₀ : Γ.IsCombGeodesicRay γ₀) (h₁ : Γ.IsCombGeodesicRay γ₁)
    (hasymp : IsAsymptoticRay Γ γ₀ γ₁) (h0 : γ₀ 0 = γ₁ 0) (n : ℕ) :
    (Γ.dist (γ₀ n) (γ₁ n) : ℝ) ≤ 2 * δ := by
  have hnat := dist_le_two_mul_floor_of_isAsymptoticRay hδ h₀ h₁ hasymp h0 n
  have hfl : (⌊δ⌋₊ : ℝ) ≤ δ := Nat.floor_le hδ.pos.le
  calc (Γ.dist (γ₀ n) (γ₁ n) : ℝ)
      ≤ ((2 * ⌊δ⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = 2 * (⌊δ⌋₊ : ℝ) := by push_cast; ring
    _ ≤ 2 * δ := by linarith

/-- Any two combinatorial geodesic rays with the same starting vertex representing the same point
`η : VisualBoundary Γ` in a $\delta$-hyperbolic graph stay within distance $2\delta$ at all
times. -/
theorem dist_le_two_mul_of_visualBoundary_mk_eq {V : Type*} {Γ : SimpleGraph V} {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic Γ δ) {η : VisualBoundary Γ} {γ₀ γ₁ : ℕ → V}
    (h₀ : Γ.IsCombGeodesicRay γ₀) (h₁ : Γ.IsCombGeodesicRay γ₁)
    (hη₀ : VisualBoundary.mk γ₀ h₀ = η) (hη₁ : VisualBoundary.mk γ₁ h₁ = η)
    (h0 : γ₀ 0 = γ₁ 0) (n : ℕ) :
    (Γ.dist (γ₀ n) (γ₁ n) : ℝ) ≤ 2 * δ :=
  dist_le_two_mul_of_isAsymptoticRay hδ h₀ h₁
    ((VisualBoundary.mk_eq_mk_iff h₀ h₁).mp (hη₀.trans hη₁.symm)) h0 n

/-- Any two rays in `visualCGRSet Γ x η` in a $\delta$-hyperbolic graph stay within distance
$2\delta$ at every step `n`. -/
theorem dist_le_two_mul_of_mem_visualCGRSet {V : Type*} {Γ : SimpleGraph V} {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic Γ δ) {x : V} {η : VisualBoundary Γ} {γ₀ γ₁ : ℕ → V}
    (h₀ : γ₀ ∈ visualCGRSet Γ x η) (h₁ : γ₁ ∈ visualCGRSet Γ x η) (n : ℕ) :
    (Γ.dist (γ₀ n) (γ₁ n) : ℝ) ≤ 2 * δ := by
  rw [mem_visualCGRSet_iff] at h₀ h₁
  obtain ⟨hγ₀, hx₀, hη₀⟩ := h₀
  obtain ⟨hγ₁, hx₁, hη₁⟩ := h₁
  exact dist_le_two_mul_of_visualBoundary_mk_eq hδ hγ₀ hγ₁ hη₀ hη₁ (hx₀.trans hx₁.symm) n

/-- Specialization of the $2\delta$-fellow-traveling bound to `SimpleGraph.cgrSet` on connected
$\delta$-hyperbolic graphs. -/
theorem dist_le_two_mul_of_mem_cgrSet_delta {V : Type*} {Γ : SimpleGraph V} {δ : ℝ}
    (hconn : Γ.Connected) (hδ : IsGraphDeltaHyperbolic Γ δ) (o x : V)
    {η : @Metric.GromovBoundary V
      (hδ.isRipsHyperbolicWith_floor hconn).connected.metricSpace.toPseudoMetricSpace o
      (hδ.isRipsHyperbolicWith_floor hconn).isGromovHyperbolic}
    {γ₀ γ₁ : ℕ → V}
    (h₀ : γ₀ ∈ SimpleGraph.cgrSet (hδ.isRipsHyperbolicWith_floor hconn) o x η)
    (h₁ : γ₁ ∈ SimpleGraph.cgrSet (hδ.isRipsHyperbolicWith_floor hconn) o x η) (n : ℕ) :
    (Γ.dist (γ₀ n) (γ₁ n) : ℝ) ≤ 2 * δ := by
  have hnat := SimpleGraph.dist_le_two_mul_of_mem_cgrSet
    (hδ.isRipsHyperbolicWith_floor hconn) o x h₀ h₁ n
  have hfl : (⌊δ⌋₊ : ℝ) ≤ δ := Nat.floor_le hδ.pos.le
  calc (Γ.dist (γ₀ n) (γ₁ n) : ℝ)
      ≤ ((2 * ⌊δ⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = 2 * (⌊δ⌋₊ : ℝ) := by push_cast; ring
    _ ≤ 2 * δ := by linarith

/-- Quantitative integer tubular bound for asymptotic combinatorial geodesic rays in a locally
finite $\delta$-hyperbolic graph: there exist shifts `T₀, T₁ ≤ 2 * d(γ₀ 0, γ₁ 0) + 6 * ⌊δ⌋₊ + 1`
such that `d(γ₀(T₀ + n), γ₁(T₁ + n)) ≤ 5 * ⌊δ⌋₊` for all `n : ℕ`. -/
theorem exists_tubular_shifts_nat {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite] {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic Γ δ) {γ₀ γ₁ : ℕ → V}
    (h₀ : Γ.IsCombGeodesicRay γ₀) (h₁ : Γ.IsCombGeodesicRay γ₁)
    (hasymp : IsAsymptoticRay Γ γ₀ γ₁) :
    ∃ T₀ T₁ : ℕ,
      T₀ ≤ 2 * Γ.dist (γ₀ 0) (γ₁ 0) + 6 * ⌊δ⌋₊ + 1 ∧
      T₁ ≤ 2 * Γ.dist (γ₀ 0) (γ₁ 0) + 6 * ⌊δ⌋₊ + 1 ∧
      ∀ n : ℕ, Γ.dist (γ₀ (T₀ + n)) (γ₁ (T₁ + n)) ≤ 5 * ⌊δ⌋₊ := by
  classical
  let x₀ : V := γ₀ 0
  let y₀ : V := γ₁ 0
  let D : ℕ := Γ.dist x₀ y₀
  let ν : ℕ := ⌊δ⌋₊
  have hr₀ : Γ.Reachable x₀ y₀ := ((isAsymptoticRay_iff_reachable_and_bdd_dist h₀ h₁).mp hasymp).1
  have hr_k : ∀ k : ℕ, Γ.Reachable x₀ (γ₁ k) := fun k ↦ hr₀.trans (reachable_ray h₁ 0 k)
  let c : ∀ k : ℕ, Γ.Walk x₀ (γ₁ k) := fun k ↦ (hr_k k).exists_walk_length_eq_dist.choose
  have hc : ∀ k : ℕ, (c k).IsGeodesic := fun k ↦
    Walk.isGeodesic_iff.mpr (hr_k k).exists_walk_length_eq_dist.choose_spec
  have hc_len_ge : ∀ M k : ℕ, M + D ≤ k → M ≤ (c k).length := fun M k hk ↦ by
    rw [Walk.isGeodesic_iff.mp (hc k)]
    have ht := hr₀.symm.dist_triangle_left (γ₁ k)
    have hd1 : Γ.dist y₀ (γ₁ k) = k := by rw [h₁.dist_of_le (Nat.zero_le k), Nat.sub_zero]
    have hcomm : Γ.dist y₀ x₀ = D := SimpleGraph.dist_comm
    omega
  have hfin : ∀ i : ℕ, (Set.range fun k ↦ (c k).getVert i).Finite := fun i ↦ by
    refine (finite_walk_getVert_slice Γ x₀ i).subset ?_
    rintro v ⟨k, rfl⟩
    exact ⟨γ₁ k, c k, rfl⟩
  obtain ⟨γ, ψ, hψ, heq⟩ := exists_konig_limit_of_finite_slices (fun k i ↦ (c k).getVert i) hfin
  have hprefix : ∀ M : ℕ, ∃ k : ℕ, M ≤ (c k).length ∧ ∀ j ≤ M, (c k).getVert j = γ j := fun M ↦ by
    let K := M + D
    have hψK : M + D ≤ ψ K := hψ.id_le K
    exact ⟨ψ K, hc_len_ge M (ψ K) hψK, fun j hj ↦ heq j K (hj.trans (Nat.le_add_right M D))⟩
  have hγ0 : γ 0 = x₀ := by
    obtain ⟨k, _, hk⟩ := hprefix 0
    simpa [Walk.getVert_zero] using (hk 0 le_rfl).symm
  have hγ : Γ.IsCombGeodesicRay γ := by
    rw [SimpleGraph.isCombGeodesicRay_iff]
    intro a b
    obtain ⟨k, hk_len, hk⟩ := hprefix (max a b)
    rw [← hk a (le_max_left a b), ← hk b (le_max_right a b)]
    rcases le_total a b with hab | hba
    · rw [(hc k).dist_getVert hab ((le_max_right a b).trans hk_len), Nat.dist_eq_sub_of_le hab]
    · rw [SimpleGraph.dist_comm, (hc k).dist_getVert hba ((le_max_left a b).trans hk_len),
        Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
  have hr_γ_γ₁ : ∀ a b : ℕ, Γ.Reachable (γ a) (γ₁ b) := fun a b ↦
    (reachable_ray hγ a 0).trans (hγ0.symm ▸ hr_k b)
  have hclose_ray : ∀ m : ℕ, D + ν + 1 ≤ m → ∃ ℓ : ℕ, Γ.dist (γ m) (γ₁ ℓ) ≤ ν := fun m hm ↦ by
    obtain ⟨k, hk_len, hk⟩ := hprefix m
    let p₃ : Γ.Walk y₀ (γ₁ k) := (h₁.walk 0 k).copy rfl (congrArg γ₁ (Nat.zero_add k))
    have hp₃ : p₃.IsGeodesic := by
      rw [Walk.isGeodesic_iff, Walk.length_copy, h₁.walk_length,
        h₁.dist_of_le (Nat.zero_le k), Nat.sub_zero]
    have hwm : γ m ∈ (c k).support := by
      rw [← hk m le_rfl]; exact Walk.getVert_mem_support (c k) m
    obtain ⟨u, hu, hdu_real⟩ := (isGraphDeltaHyperbolic_iff.mp hδ).2 (hc k) (hc 0) hp₃ (γ m) hwm
    have hdu : Γ.dist (γ m) u ≤ ν := (Nat.le_floor_iff hδ.pos.le).mpr hdu_real
    rcases hu with hu₀ | hu₃
    · exfalso
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hu₀
      have hj_le : j ≤ (c 0).length := by rw [Walk.length_support] at hj_lt; omega
      rw [← (c 0).getVert_eq_support_getElem hj_le] at hdu
      have hlen0 : (c 0).length = D := Walk.isGeodesic_iff.mp (hc 0)
      have hdj : Γ.dist x₀ ((c 0).getVert j) = j := by
        simpa using (hc 0).dist_getVert (Nat.zero_le j) hj_le
      have hru : Γ.Reachable x₀ ((c 0).getVert j) := reachable_walk_getVert (c 0) j
      have ht := hru.dist_triangle_left (γ m)
      have hdm : Γ.dist x₀ (γ m) = m := by
        rw [← hγ0, hγ.dist_of_le (Nat.zero_le m), Nat.sub_zero]
      have hcomm : Γ.dist ((c 0).getVert j) (γ m) = Γ.dist (γ m) ((c 0).getVert j) :=
        SimpleGraph.dist_comm
      omega
    · rw [Walk.support_copy] at hu₃
      obtain ⟨ℓ, hℓ_lt, rfl⟩ := List.mem_iff_getElem.mp hu₃
      have hℓ_le : ℓ ≤ k := by rw [Walk.length_support, h₁.walk_length] at hℓ_lt; omega
      rw [← (h₁.walk 0 k).getVert_eq_support_getElem (by rw [h₁.walk_length]; exact hℓ_le),
        h₁.walk_getVert 0 k hℓ_le, Nat.zero_add] at hdu
      exact ⟨ℓ, hdu⟩
  have hasymp_γ_γ₁ : IsAsymptoticRay Γ γ γ₁ :=
    isAsymptoticRay_of_eventually_exists_dist_le hγ h₁ (hγ0.symm ▸ hr₀) hclose_ray
  have hasymp_γ₀_γ : IsAsymptoticRay Γ γ₀ γ := hasymp.trans hasymp_γ_γ₁.symm
  let R₀ : ℕ := D + ν + 1
  obtain ⟨R₁, hR₁_dist⟩ := hclose_ray R₀ le_rfl
  have hR₁_bound : R₁ ≤ 2 * D + 2 * ν + 1 := by
    have ht1 := hr₀.symm.dist_triangle_left (γ₁ R₁)
    have ht2 := (hγ0 ▸ reachable_ray hγ 0 R₀ : Γ.Reachable x₀ (γ R₀)).dist_triangle_left (γ₁ R₁)
    have hd1 : Γ.dist y₀ (γ₁ R₁) = R₁ := by rw [h₁.dist_of_le (Nat.zero_le R₁), Nat.sub_zero]
    have hd0 : Γ.dist x₀ (γ R₀) = R₀ := by
      rw [← hγ0, hγ.dist_of_le (Nat.zero_le R₀), Nat.sub_zero]
    have hcomm : Γ.dist y₀ x₀ = D := SimpleGraph.dist_comm
    omega
  have hex_K : ∃ K : ℕ, ∀ n ≥ K, ∃ n' : ℕ, Γ.dist (γ (R₀ + n)) (γ₁ (R₁ + n')) ≤ ν := by
    refine ⟨R₁ + 2 * ν + 1, fun n hn ↦ ?_⟩
    obtain ⟨ℓ, hℓ⟩ := hclose_ray (R₀ + n) (by omega)
    by_cases hle : R₁ ≤ ℓ
    · exact ⟨ℓ - R₁, by rwa [Nat.add_sub_of_le hle]⟩
    · exfalso
      have ht1 := (hr_γ_γ₁ R₀ R₁).dist_triangle_left (γ (R₀ + n))
      have ht2 := (reachable_ray h₁ R₁ ℓ).dist_triangle_left (γ (R₀ + n))
      have hdn : Γ.dist (γ R₀) (γ (R₀ + n)) = n := by
        rw [hγ.dist_of_le (Nat.le_add_right R₀ n), Nat.add_sub_cancel_left]
      have hdℓ : Γ.dist (γ₁ R₁) (γ₁ ℓ) = R₁ - ℓ := by
        rw [SimpleGraph.dist_comm, h₁.dist_of_le (by omega)]
      have hcomm : Γ.dist (γ₁ ℓ) (γ (R₀ + n)) = Γ.dist (γ (R₀ + n)) (γ₁ ℓ) :=
        SimpleGraph.dist_comm
      omega
  let k₀ : ℕ := Nat.find hex_K
  have hk₀_spec : ∀ n ≥ k₀, ∃ n' : ℕ, Γ.dist (γ (R₀ + n)) (γ₁ (R₁ + n')) ≤ ν :=
    Nat.find_spec hex_K
  have hk₀_le : k₀ ≤ 4 * ν := by
    rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
    · omega
    · have hmin := Nat.find_min hex_K (m := k₀ - 1) (by omega)
      obtain ⟨s, hs⟩ := hclose_ray (R₀ + (k₀ - 1)) (by omega)
      have hs_lt : s < R₁ := by
        by_contra hge
        have hge' : R₁ ≤ s := Nat.le_of_not_lt hge
        refine hmin fun n hn ↦ ?_
        rcases eq_or_lt_of_le hn with rfl | hlt
        · exact ⟨s - R₁, by rwa [Nat.add_sub_of_le hge']⟩
        · exact hk₀_spec n (by omega)
      obtain ⟨m, hm⟩ := hk₀_spec k₀ le_rfl
      have hstep_adj : Γ.dist (γ (R₀ + (k₀ - 1))) (γ (R₀ + k₀)) = 1 := by
        have heq_idx : R₀ + k₀ = R₀ + (k₀ - 1) + 1 := by omega
        rw [heq_idx, SimpleGraph.dist_eq_one_iff_adj]
        exact hγ.adj_succ (R₀ + (k₀ - 1))
      have ht_sm1 := (hr_γ_γ₁ (R₀ + (k₀ - 1)) s).symm.dist_triangle_left (γ₁ (R₁ + m))
      have ht_sm2 := (reachable_ray hγ (R₀ + (k₀ - 1)) (R₀ + k₀)).dist_triangle_left
        (γ₁ (R₁ + m))
      have hd_sm : Γ.dist (γ₁ s) (γ₁ (R₁ + m)) = R₁ + m - s :=
        h₁.dist_of_le (by omega)
      have hcomm_s : Γ.dist (γ₁ s) (γ (R₀ + (k₀ - 1))) = Γ.dist (γ (R₀ + (k₀ - 1))) (γ₁ s) :=
        SimpleGraph.dist_comm
      have hm_le : m ≤ 2 * ν := by omega
      have ht_k1 := (hr_γ_γ₁ R₀ R₁).dist_triangle_left (γ (R₀ + k₀))
      have ht_k2 := (reachable_ray h₁ R₁ (R₁ + m)).dist_triangle_left (γ (R₀ + k₀))
      have hd_k0 : Γ.dist (γ R₀) (γ (R₀ + k₀)) = k₀ := by
        rw [hγ.dist_of_le (Nat.le_add_right R₀ k₀), Nat.add_sub_cancel_left]
      have hd_m : Γ.dist (γ₁ R₁) (γ₁ (R₁ + m)) = m := by
        rw [h₁.dist_of_le (Nat.le_add_right R₁ m), Nat.add_sub_cancel_left]
      have hcomm_m : Γ.dist (γ₁ (R₁ + m)) (γ (R₀ + k₀)) =
          Γ.dist (γ (R₀ + k₀)) (γ₁ (R₁ + m)) := SimpleGraph.dist_comm
      omega
  let T₀ : ℕ := R₀ + k₀
  let T₁ : ℕ := R₁ + k₀
  have hD_def : D = Γ.dist (γ₀ 0) (γ₁ 0) := rfl
  have hγ0_eq : γ 0 = γ₀ 0 := hγ0
  refine ⟨T₀, T₁, by omega, by omega, fun n ↦ ?_⟩
  obtain ⟨n', hn'⟩ := hk₀_spec (k₀ + n) (Nat.le_add_right k₀ n)
  have ht_q1 := (hr_γ_γ₁ R₀ R₁).dist_triangle_left (γ (R₀ + (k₀ + n)))
  have ht_q2 := (reachable_ray h₁ R₁ (R₁ + n')).dist_triangle_left (γ (R₀ + (k₀ + n)))
  have ht_q3 := (hr_γ_γ₁ R₀ R₁).symm.dist_triangle_left (γ₁ (R₁ + n'))
  have ht_q4 := (reachable_ray hγ R₀ (R₀ + (k₀ + n))).dist_triangle_left (γ₁ (R₁ + n'))
  have hd_kn : Γ.dist (γ R₀) (γ (R₀ + (k₀ + n))) = k₀ + n := by
    rw [hγ.dist_of_le (Nat.le_add_right R₀ (k₀ + n)), Nat.add_sub_cancel_left]
  have hd_n' : Γ.dist (γ₁ R₁) (γ₁ (R₁ + n')) = n' := by
    rw [h₁.dist_of_le (Nat.le_add_right R₁ n'), Nat.add_sub_cancel_left]
  have hcomm_r0 : Γ.dist (γ₁ R₁) (γ R₀) = Γ.dist (γ R₀) (γ₁ R₁) := SimpleGraph.dist_comm
  have hcomm_n' : Γ.dist (γ₁ (R₁ + n')) (γ (R₀ + (k₀ + n))) =
      Γ.dist (γ (R₀ + (k₀ + n))) (γ₁ (R₁ + n')) := SimpleGraph.dist_comm
  have hd_diff : Γ.dist (γ₁ (R₁ + n')) (γ₁ (R₁ + (k₀ + n))) = Nat.dist n' (k₀ + n) := by
    rw [SimpleGraph.isCombGeodesicRay_iff.mp h₁, Nat.dist_add_add_left]
  have hdiff_le : Γ.dist (γ₁ (R₁ + n')) (γ₁ (R₁ + (k₀ + n))) ≤ 2 * ν := by
    rcases le_total n' (k₀ + n) with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle] at hd_diff; omega
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle] at hd_diff; omega
  have ht_3ν := (hr_γ_γ₁ (R₀ + (k₀ + n)) (R₁ + n')).dist_triangle_left (γ₁ (R₁ + (k₀ + n)))
  have hγ_3ν : Γ.dist (γ (T₀ + n)) (γ₁ (T₁ + n)) ≤ 3 * ν := by
    have ha0 : T₀ + n = R₀ + (k₀ + n) := by omega
    have ha1 : T₁ + n = R₁ + (k₀ + n) := by omega
    rw [ha0, ha1]; omega
  have hγ₀_2ν : Γ.dist (γ₀ (T₀ + n)) (γ (T₀ + n)) ≤ 2 * ν :=
    dist_le_two_mul_floor_of_isAsymptoticRay hδ h₀ hγ hasymp_γ₀_γ hγ0_eq.symm (T₀ + n)
  have hr_0_γ : Γ.Reachable (γ₀ (T₀ + n)) (γ (T₀ + n)) :=
    (reachable_ray h₀ (T₀ + n) 0).trans (hγ0_eq ▸ reachable_ray hγ 0 (T₀ + n))
  have ht_final := hr_0_γ.dist_triangle_left (γ₁ (T₁ + n))
  omega

/-- Sharpened real tubular shift bound (`< 2 * (d(γ₀ 0, γ₁ 0) + 3δ + 1)`) for asymptotic
combinatorial geodesic rays in a locally finite $\delta$-hyperbolic graph. -/
theorem exists_tubular_shifts_strict {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite] {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic Γ δ) {γ₀ γ₁ : ℕ → V}
    (h₀ : Γ.IsCombGeodesicRay γ₀) (h₁ : Γ.IsCombGeodesicRay γ₁)
    (hasymp : IsAsymptoticRay Γ γ₀ γ₁) :
    ∃ T₀ T₁ : ℕ,
      (T₀ : ℝ) < 2 * ((Γ.dist (γ₀ 0) (γ₁ 0) : ℝ) + 3 * δ + 1) ∧
      (T₁ : ℝ) < 2 * ((Γ.dist (γ₀ 0) (γ₁ 0) : ℝ) + 3 * δ + 1) ∧
      ∀ n : ℕ, (Γ.dist (γ₀ (T₀ + n)) (γ₁ (T₁ + n)) : ℝ) ≤ 5 * δ := by
  obtain ⟨T₀, T₁, hT₀, hT₁, hdist⟩ := exists_tubular_shifts_nat hδ h₀ h₁ hasymp
  have hfl : (⌊δ⌋₊ : ℝ) ≤ δ := Nat.floor_le hδ.pos.le
  have hT₀_real : (T₀ : ℝ) ≤ 2 * (Γ.dist (γ₀ 0) (γ₁ 0) : ℝ) + 6 * (⌊δ⌋₊ : ℝ) + 1 := by
    exact_mod_cast hT₀
  have hT₁_real : (T₁ : ℝ) ≤ 2 * (Γ.dist (γ₀ 0) (γ₁ 0) : ℝ) + 6 * (⌊δ⌋₊ : ℝ) + 1 := by
    exact_mod_cast hT₁
  refine ⟨T₀, T₁, by linarith, by linarith, fun n ↦ ?_⟩
  have hn : (Γ.dist (γ₀ (T₀ + n)) (γ₁ (T₁ + n)) : ℝ) ≤ 5 * (⌊δ⌋₊ : ℝ) := by
    exact_mod_cast hdist n
  linarith

/-- Sharpened strict tubular bound (`< 2 * (d(γ₀ 0, γ₁ 0) + 3δ + 1)`) for combinatorial geodesic
rays converging to the same `η : VisualBoundary Γ` in a locally finite $\delta$-hyperbolic graph. -/
theorem tubular_lemma_strict {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite] {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic Γ δ) {η : VisualBoundary Γ} {γ₀ γ₁ : ℕ → V}
    (h₀ : Γ.IsCombGeodesicRay γ₀) (h₁ : Γ.IsCombGeodesicRay γ₁)
    (hη₀ : VisualBoundary.mk γ₀ h₀ = η) (hη₁ : VisualBoundary.mk γ₁ h₁ = η) :
    ∃ T₀ T₁ : ℕ,
      (T₀ : ℝ) < 2 * ((Γ.dist (γ₀ 0) (γ₁ 0) : ℝ) + 3 * δ + 1) ∧
      (T₁ : ℝ) < 2 * ((Γ.dist (γ₀ 0) (γ₁ 0) : ℝ) + 3 * δ + 1) ∧
      ∀ n : ℕ, (Γ.dist (γ₀ (T₀ + n)) (γ₁ (T₁ + n)) : ℝ) ≤ 5 * δ :=
  exists_tubular_shifts_strict hδ h₀ h₁
    ((VisualBoundary.mk_eq_mk_iff h₀ h₁).mp (hη₀.trans hη₁.symm))

/-- Tubular bound (`≤ 2 * (d(γ₀ 0, γ₁ 0) + 3δ + 2)`) for combinatorial geodesic rays converging to
the same `η : VisualBoundary Γ` in a locally finite $\delta$-hyperbolic graph. -/
theorem tubular_lemma_general {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite] {δ : ℝ}
    (hδ : IsGraphDeltaHyperbolic Γ δ) {η : VisualBoundary Γ} {γ₀ γ₁ : ℕ → V}
    (h₀ : Γ.IsCombGeodesicRay γ₀) (h₁ : Γ.IsCombGeodesicRay γ₁)
    (hη₀ : VisualBoundary.mk γ₀ h₀ = η) (hη₁ : VisualBoundary.mk γ₁ h₁ = η) :
    ∃ T₀ T₁ : ℕ,
      (T₀ : ℝ) ≤ 2 * ((Γ.dist (γ₀ 0) (γ₁ 0) : ℝ) + 3 * δ + 2) ∧
      (T₁ : ℝ) ≤ 2 * ((Γ.dist (γ₀ 0) (γ₁ 0) : ℝ) + 3 * δ + 2) ∧
      ∀ n : ℕ, (Γ.dist (γ₀ (T₀ + n)) (γ₁ (T₁ + n)) : ℝ) ≤ 5 * δ := by
  obtain ⟨T₀, T₁, hT₀, hT₁, hdist⟩ := tubular_lemma_strict hδ h₀ h₁ hη₀ hη₁
  exact ⟨T₀, T₁, by linarith, by linarith, hdist⟩

/-- Sharpened strict tubular bound (`< 2 * (d(x₀, y₀) + 3δ + 1)`) for rays in `SimpleGraph.cgrSet`
on a connected locally finite $\delta$-hyperbolic graph. -/
theorem tubular_lemma_cgrSet_strict {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite] {δ : ℝ}
    (hconn : Γ.Connected) (hδ : IsGraphDeltaHyperbolic Γ δ) (o x₀ y₀ : V)
    {η : @Metric.GromovBoundary V
      (hδ.isRipsHyperbolicWith_floor hconn).connected.metricSpace.toPseudoMetricSpace o
      (hδ.isRipsHyperbolicWith_floor hconn).isGromovHyperbolic}
    {γ₀ γ₁ : ℕ → V}
    (h₀ : γ₀ ∈ SimpleGraph.cgrSet (hδ.isRipsHyperbolicWith_floor hconn) o x₀ η)
    (h₁ : γ₁ ∈ SimpleGraph.cgrSet (hδ.isRipsHyperbolicWith_floor hconn) o y₀ η) :
    ∃ T₀ T₁ : ℕ,
      (T₀ : ℝ) < 2 * ((Γ.dist x₀ y₀ : ℝ) + 3 * δ + 1) ∧
      (T₁ : ℝ) < 2 * ((Γ.dist x₀ y₀ : ℝ) + 3 * δ + 1) ∧
      ∀ n : ℕ, (Γ.dist (γ₀ (T₀ + n)) (γ₁ (T₁ + n)) : ℝ) ≤ 5 * δ := by
  rw [SimpleGraph.mem_cgrSet_iff] at h₀ h₁
  obtain ⟨hγ₀, rfl, hlim₀⟩ := h₀
  obtain ⟨hγ₁, rfl, hlim₁⟩ := h₁
  have hasymp : IsAsymptoticRay Γ γ₀ γ₁ :=
    (isAsymptoticRay_iff_limit_eq (hδ.isRipsHyperbolicWith_floor hconn) o hγ₀ hγ₁).mpr
      (hlim₀.trans hlim₁.symm)
  exact exists_tubular_shifts_strict hδ hγ₀ hγ₁ hasymp

/-- Tubular bound (`≤ 2 * (d(x₀, y₀) + 3δ + 2)`) for rays in `SimpleGraph.cgrSet` on a connected
locally finite $\delta$-hyperbolic graph. -/
theorem tubular_lemma_cgrSet {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite] {δ : ℝ}
    (hconn : Γ.Connected) (hδ : IsGraphDeltaHyperbolic Γ δ) (o x₀ y₀ : V)
    {η : @Metric.GromovBoundary V
      (hδ.isRipsHyperbolicWith_floor hconn).connected.metricSpace.toPseudoMetricSpace o
      (hδ.isRipsHyperbolicWith_floor hconn).isGromovHyperbolic}
    {γ₀ γ₁ : ℕ → V}
    (h₀ : γ₀ ∈ SimpleGraph.cgrSet (hδ.isRipsHyperbolicWith_floor hconn) o x₀ η)
    (h₁ : γ₁ ∈ SimpleGraph.cgrSet (hδ.isRipsHyperbolicWith_floor hconn) o y₀ η) :
    ∃ T₀ T₁ : ℕ,
      (T₀ : ℝ) ≤ 2 * ((Γ.dist x₀ y₀ : ℝ) + 3 * δ + 2) ∧
      (T₁ : ℝ) ≤ 2 * ((Γ.dist x₀ y₀ : ℝ) + 3 * δ + 2) ∧
      ∀ n : ℕ, (Γ.dist (γ₀ (T₀ + n)) (γ₁ (T₁ + n)) : ℝ) ≤ 5 * δ := by
  obtain ⟨T₀, T₁, hT₀, hT₁, hdist⟩ := tubular_lemma_cgrSet_strict hconn hδ o x₀ y₀ h₀ h₁
  exact ⟨T₀, T₁, by linarith, by linarith, hdist⟩

end TubularBounds

/-! ### 3. Geodesic Segment Substitution in Combinatorial Geodesic Rays -/

section SegmentSubstitution

/-- Replace the finite segment of `γ : ℕ → V` on `[n₀, n₁]` by `n ↦ p (n - n₀)`. -/
def substituteRaySegment {V : Type*} (γ : ℕ → V) (n₀ n₁ : ℕ) (p : ℕ → V) : ℕ → V :=
  fun n ↦ if n < n₀ then γ n else if n ≤ n₁ then p (n - n₀) else γ n

lemma substituteRaySegment_def {V : Type*} (γ : ℕ → V) (n₀ n₁ : ℕ) (p : ℕ → V) :
    substituteRaySegment γ n₀ n₁ p =
      fun n ↦ if n < n₀ then γ n else if n ≤ n₁ then p (n - n₀) else γ n := by rfl

@[simp, grind =]
lemma substituteRaySegment_apply {V : Type*} (γ : ℕ → V) (n₀ n₁ : ℕ) (p : ℕ → V) (n : ℕ) :
    substituteRaySegment γ n₀ n₁ p n =
      if n < n₀ then γ n else if n ≤ n₁ then p (n - n₀) else γ n := by rfl

/-- Replace the segment of `γ : ℕ → V` between `n₀` and `n₁` by the vertex sequence of a walk
`q : Γ.Walk (γ n₀) (γ n₁)`. -/
def substituteRayWalk {V : Type*} {Γ : SimpleGraph V} (γ : ℕ → V) (n₀ n₁ : ℕ)
    (q : Γ.Walk (γ n₀) (γ n₁)) : ℕ → V :=
  substituteRaySegment γ n₀ n₁ q.getVert

lemma substituteRayWalk_def {V : Type*} {Γ : SimpleGraph V} (γ : ℕ → V) (n₀ n₁ : ℕ)
    (q : Γ.Walk (γ n₀) (γ n₁)) :
    substituteRayWalk γ n₀ n₁ q = substituteRaySegment γ n₀ n₁ q.getVert := by rfl

@[simp, grind =]
lemma substituteRayWalk_apply {V : Type*} {Γ : SimpleGraph V} (γ : ℕ → V) (n₀ n₁ : ℕ)
    (q : Γ.Walk (γ n₀) (γ n₁)) (n : ℕ) :
    substituteRayWalk γ n₀ n₁ q n = substituteRaySegment γ n₀ n₁ q.getVert n := by rfl

lemma substituteRaySegment_zero {V : Type*} {γ : ℕ → V} {n₀ n₁ : ℕ} {p : ℕ → V}
    (hp0 : p 0 = γ n₀) :
    substituteRaySegment γ n₀ n₁ p 0 = γ 0 := by
  rw [substituteRaySegment_apply]
  split_ifs with hlt _
  · rfl
  · obtain rfl : n₀ = 0 := by omega
    simpa using hp0
  · rfl

lemma substituteRaySegment_eq_of_ge {V : Type*} {γ : ℕ → V} {n₀ n₁ : ℕ} {p : ℕ → V}
    (hn : n₀ ≤ n₁) (hp1 : p (n₁ - n₀) = γ n₁) {n : ℕ} (hge : n₁ ≤ n) :
    substituteRaySegment γ n₀ n₁ p n = γ n := by
  rw [substituteRaySegment_apply]
  split_ifs with hlt hle
  · omega
  · obtain rfl : n = n₁ := by omega
    exact hp1
  · rfl

/-- Replacing the segment `[n₀, n₁]` (`n₀ ≤ n₁`) of a combinatorial geodesic ray `γ` in an
arbitrary graph `Γ` by any path `p : ℕ → V` from `γ n₀` to `γ n₁` of length `n₁ - n₀` produces a
combinatorial geodesic ray. -/
theorem isCombGeodesicRay_substituteRaySegment {V : Type*} {Γ : SimpleGraph V} {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) {n₀ n₁ : ℕ} (hn : n₀ ≤ n₁) {p : ℕ → V}
    (hp0 : p 0 = γ n₀) (hp1 : p (n₁ - n₀) = γ n₁)
    (hadj_p : ∀ k < n₁ - n₀, Γ.Adj (p k) (p (k + 1))) :
    Γ.IsCombGeodesicRay (substituteRaySegment γ n₀ n₁ p) := by
  let γ' := substituteRaySegment γ n₀ n₁ p
  have hadj' : ∀ k : ℕ, Γ.Adj (γ' k) (γ' (k + 1)) := fun k ↦ by
    by_cases hk1 : k + 1 < n₀
    · have hk0 : k < n₀ := by omega
      simp only [γ', substituteRaySegment_apply, hk0, hk1, ↓reduceIte]
      exact hγ.adj_succ k
    · by_cases hk0 : k < n₀
      · obtain rfl : n₀ = k + 1 := by omega
        simp only [γ', substituteRaySegment_apply, hk0, lt_irrefl, hn, ↓reduceIte, Nat.sub_self,
          hp0]
        exact hγ.adj_succ k
      · by_cases hk_lt : k < n₁
        · have hle0 : k ≤ n₁ := by omega
          have hle1 : k + 1 ≤ n₁ := by omega
          have hlt_suc : ¬ k + 1 < n₀ := by omega
          simp only [γ', substituteRaySegment_apply, hk0, hlt_suc, hle0, hle1, ↓reduceIte]
          have hsub : k + 1 - n₀ = k - n₀ + 1 := by omega
          rw [hsub]
          exact hadj_p (k - n₀) (by omega)
        · rcases eq_or_lt_of_le (Nat.le_of_not_lt hk_lt) with hkn₁ | hgt
          · subst hkn₁
            have hlt_suc : ¬ n₁ + 1 < n₀ := by omega
            have hle_suc : ¬ n₁ + 1 ≤ n₁ := by omega
            simp only [γ', substituteRaySegment_apply, hk0, hlt_suc, le_rfl, hle_suc, ↓reduceIte,
              hp1]
            exact hγ.adj_succ n₁
          · have hlt_suc : ¬ k + 1 < n₀ := by omega
            have hle0 : ¬ k ≤ n₁ := by omega
            have hle1 : ¬ k + 1 ≤ n₁ := by omega
            simp only [γ', substituteRaySegment_apply, hk0, hlt_suc, hle0, hle1, ↓reduceIte]
            exact hγ.adj_succ k
  have hdist_le : ∀ a b : ℕ, a ≤ b → Γ.dist (γ' a) (γ' b) = b - a := fun a b hab ↦ by
    let M : ℕ := max b n₁
    have haM : a ≤ M := hab.trans (le_max_left b n₁)
    have hbM : b ≤ M := le_max_left b n₁
    obtain ⟨hr0a, hd0a⟩ := reachable_of_adj_succ hadj' (Nat.zero_le a)
    obtain ⟨hrab, hdab⟩ := reachable_of_adj_succ hadj' hab
    obtain ⟨_, hdbM⟩ := reachable_of_adj_succ hadj' hbM
    have h0_eq : γ' 0 = γ 0 := substituteRaySegment_zero hp0
    have hM_eq : γ' M = γ M := substituteRaySegment_eq_of_ge hn hp1 (le_max_right b n₁)
    have h0M : Γ.dist (γ' 0) (γ' M) = M := by
      rw [h0_eq, hM_eq, hγ.dist_of_le (Nat.zero_le M), Nat.sub_zero]
    have ht1 := hr0a.dist_triangle_left (γ' M)
    have ht2 := hrab.dist_triangle_left (γ' M)
    omega
  rw [SimpleGraph.isCombGeodesicRay_iff]
  intro a b
  rcases le_total a b with hab | hba
  · rw [hdist_le a b hab, Nat.dist_eq_sub_of_le hab]
  · rw [SimpleGraph.dist_comm, hdist_le b a hba, Nat.dist_comm, Nat.dist_eq_sub_of_le hba]

/-- Replacing the segment `[n₀, n₁]` (`n₀ ≤ n₁`) of a combinatorial geodesic ray `γ` in an
arbitrary graph `Γ` by any geodesic walk `q : Γ.Walk (γ n₀) (γ n₁)` produces a combinatorial
geodesic ray with the same starting point, same tail from `n₁` onward, and the same equivalence
class under `IsAsymptoticRay`. -/
theorem isCombGeodesicRay_substituteRayWalk {V : Type*} {Γ : SimpleGraph V} {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) {n₀ n₁ : ℕ} (hn : n₀ ≤ n₁)
    {q : Γ.Walk (γ n₀) (γ n₁)} (hq : q.IsGeodesic) :
    Γ.IsCombGeodesicRay (substituteRayWalk γ n₀ n₁ q) := by
  have hlen : q.length = n₁ - n₀ :=
    (Walk.isGeodesic_iff.mp hq).trans (hγ.dist_of_le hn)
  exact isCombGeodesicRay_substituteRaySegment hγ hn (Walk.getVert_zero q)
    (hlen ▸ Walk.getVert_length q) fun k hk ↦ q.adj_getVert_succ (hlen.symm ▸ hk)

theorem substituteRayWalk_zero {V : Type*} {Γ : SimpleGraph V} {γ : ℕ → V} {n₀ n₁ : ℕ}
    (q : Γ.Walk (γ n₀) (γ n₁)) :
    substituteRayWalk γ n₀ n₁ q 0 = γ 0 :=
  substituteRaySegment_zero (Walk.getVert_zero q)

theorem substituteRayWalk_eq_of_ge {V : Type*} {Γ : SimpleGraph V} {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) {n₀ n₁ : ℕ} (hn : n₀ ≤ n₁)
    {q : Γ.Walk (γ n₀) (γ n₁)} (hq : q.IsGeodesic) {n : ℕ} (hge : n₁ ≤ n) :
    substituteRayWalk γ n₀ n₁ q n = γ n := by
  have hlen : q.length = n₁ - n₀ :=
    (Walk.isGeodesic_iff.mp hq).trans (hγ.dist_of_le hn)
  exact substituteRaySegment_eq_of_ge hn (hlen ▸ Walk.getVert_length q) hge

/-- Segment substitution along a geodesic walk preserves `IsAsymptoticRay`. -/
theorem isAsymptoticRay_substituteRayWalk {V : Type*} {Γ : SimpleGraph V} {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) {n₀ n₁ : ℕ} (hn : n₀ ≤ n₁)
    {q : Γ.Walk (γ n₀) (γ n₁)} (hq : q.IsGeodesic) :
    IsAsymptoticRay Γ (substituteRayWalk γ n₀ n₁ q) γ := by
  have hγ' := isCombGeodesicRay_substituteRayWalk hγ hn hq
  refine isAsymptoticRay_of_eventually_exists_dist_le hγ' hγ
    (by rw [substituteRayWalk_zero]) (N₀ := n₁) (C := 0) fun n hge ↦ ⟨n, ?_⟩
  rw [substituteRayWalk_eq_of_ge hγ hn hq hge, SimpleGraph.dist_self]

theorem visualBoundary_mk_substituteRayWalk {V : Type*} {Γ : SimpleGraph V} {γ : ℕ → V}
    (hγ : Γ.IsCombGeodesicRay γ) {n₀ n₁ : ℕ} (hn : n₀ ≤ n₁)
    {q : Γ.Walk (γ n₀) (γ n₁)} (hq : q.IsGeodesic) :
    VisualBoundary.mk (substituteRayWalk γ n₀ n₁ q)
      (isCombGeodesicRay_substituteRayWalk hγ hn hq) = VisualBoundary.mk γ hγ :=
  (VisualBoundary.mk_eq_mk_iff _ _).mpr (isAsymptoticRay_substituteRayWalk hγ hn hq)

/-- Segment substitution along a geodesic walk preserves membership in `visualCGRSet`. -/
theorem mem_visualCGRSet_substituteRayWalk {V : Type*} {Γ : SimpleGraph V} {x : V}
    {η : VisualBoundary Γ} {γ : ℕ → V} (hmem : γ ∈ visualCGRSet Γ x η)
    {n₀ n₁ : ℕ} (hn : n₀ ≤ n₁) {q : Γ.Walk (γ n₀) (γ n₁)} (hq : q.IsGeodesic) :
    substituteRayWalk γ n₀ n₁ q ∈ visualCGRSet Γ x η := by
  rw [mem_visualCGRSet_iff] at hmem ⊢
  obtain ⟨hγ, hx, hη⟩ := hmem
  exact ⟨isCombGeodesicRay_substituteRayWalk hγ hn hq,
    (substituteRayWalk_zero q).trans hx,
    (visualBoundary_mk_substituteRayWalk hγ hn hq).trans hη⟩

/-- Segment substitution along a geodesic walk preserves membership in `SimpleGraph.cgrSet`. -/
theorem mem_cgrSet_substituteRayWalk {V : Type*} {Γ : SimpleGraph V} {ν : ℕ}
    (hrips : Γ.IsRipsHyperbolicWith ν) (o x : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {γ : ℕ → V} (hmem : γ ∈ SimpleGraph.cgrSet hrips o x η)
    {n₀ n₁ : ℕ} (hn : n₀ ≤ n₁) {q : Γ.Walk (γ n₀) (γ n₁)} (hq : q.IsGeodesic) :
    substituteRayWalk γ n₀ n₁ q ∈ SimpleGraph.cgrSet hrips o x η := by
  rw [SimpleGraph.mem_cgrSet_iff] at hmem ⊢
  obtain ⟨hγ, hx, hlim⟩ := hmem
  have hγ' := isCombGeodesicRay_substituteRayWalk hγ hn hq
  refine ⟨hγ', (substituteRayWalk_zero q).trans hx, ?_⟩
  exact ((isAsymptoticRay_iff_limit_eq hrips o hγ' hγ).mp
    (isAsymptoticRay_substituteRayWalk hγ hn hq)).trans hlim

end SegmentSubstitution

end Papers.arxiv_2306_02056
