/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Johnston, Michael Tait, "Extremal
   values for the spectral radius of the normalized distance Laplacian", arXiv:2302.11459v1,
   https://arxiv.org/abs/2302.11459v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.Barbell

/-!
# Section 4.1 Optimization Problems and Attainment for the Normalized Distance Laplacian

This module formalizes the four optimization problems `\mathcal{P}_0`, `\mathcal{P}_1`,
`\mathcal{P}_2`, and `\mathcal{P}_3` from Section 4.1 (`ll. 233–258`) of
`paper.tex`, together with sign partitions, geodesic sign
partitions, feasible vectors, and compactness-based attainment of global minima. The comparison
hierarchy (`\ref{optimization order lemma}`) is formalized in `OptimizationHierarchy.lean`.

## Main declarations

- **Sign partitions & geodesic partitions**: `IsSignPartition`, `IsSignPartition.card_add_card`,
  `IsSignPartition.union_eq_univ`, `IsGeodesicSignPartition`,
  `IsGeodesicSignPartition.card_add_card`, `Connected.exists_geodesicSignPartition`,
  `posSignSet`, `negSignSet`, `IsSignFeasible`,
  `Connected.exists_geodesicSignPartition_of_ne_zero`.
- **Optimization objectives & optimal values**: `obj0`, `obj1`, `obj2`, `obj3`, `obj3Guarded`,
  `optVal0`, `optVal1`, `optVal2`, `optVal3`, `optVal3Guarded`,
  `Connected.two_sub_spectralRadius_eq_optVal0`, `Connected.exists_isLeast_obj0`,
  `Connected.exists_isLeast_obj1`, `Connected.exists_isLeast_obj2`,
  `Connected.exists_isLeast_obj3`, `Connected.exists_isLeast_obj3Guarded`,
  `sum_ite_sq_add_eq_sum_sub`, and `sum_transmission_mul_sq_smul`.

## Source correspondence

Formalizes Section 4.1 (`ll. 233–258`) of `paper.tex`:
- `\mathcal{P}_0`–`\mathcal{P}_3`: `obj0`, `obj1`, `obj2`, `obj3`, `obj3Guarded`,
  `IsSignPartition`, `IsGeodesicSignPartition`, `IsSignFeasible`, `optVal0`–`optVal3Guarded`,
  `Connected.two_sub_spectralRadius_eq_optVal0`, and `Connected.exists_isLeast_obj*`.

## Formalization notes

- Note 1 (`paper.tex` ll. 236, 242, 247, 273–274): literal ordered pairs `∑_{i ≠ j}` and
  full products `P × P` / `N × N` differ from `2 - ∂_n^L` and `obj3` by a factor of `2`; under the
  unordered-pair normalization `2⁻¹ * ∑ u, ∑ v`, `2 - ∂_n^L = optVal0` holds with exact constants.
- Note 2 (`paper.tex` ll. 269, 285–288): when `|P'| = 1` or `|N'| = 1`,
  `∑_{j ∈ P'} d(v_i, v_j) ≥ |P'|^2 / 8` fails at `v_i ∈ P'` (`0 < 1 / 8`); the unconditionally
  valid objective is `obj3Guarded`, while `obj3` corresponds to the unguarded form.
-/

@[expose] public section

namespace Papers.arxiv_2302_11459

open SimpleGraph
open scoped Topology

/-! ### 1. Sign Partitions, Geodesic Sign Partitions, and Feasible Vectors -/

section Partitions

variable {V : Type*}

/-- A bipartition `(P, N)` of `V` into disjoint `Finset`s covering all vertices. -/
def IsSignPartition (P N : Finset V) : Prop :=
  Disjoint P N ∧ ∀ v : V, v ∈ P ∨ v ∈ N

theorem isSignPartition_def (P N : Finset V) :
    IsSignPartition P N = (Disjoint P N ∧ ∀ v : V, v ∈ P ∨ v ∈ N) := rfl

@[simp, grind =] theorem isSignPartition_iff (P N : Finset V) :
    IsSignPartition P N ↔ Disjoint P N ∧ ∀ v : V, v ∈ P ∨ v ∈ N := Iff.rfl

theorem isSignPartition_iff_union_eq_univ [Fintype V] [DecidableEq V] (P N : Finset V) :
    IsSignPartition P N ↔ Disjoint P N ∧ P ∪ N = Finset.univ := by
  rw [isSignPartition_iff, and_congr_right_iff]
  intro _
  refine ⟨fun h ↦ Finset.eq_univ_of_forall fun v ↦ Finset.mem_union.mpr (h v), fun h v ↦ ?_⟩
  simpa only [Finset.mem_union] using (h ▸ Finset.mem_univ v : v ∈ P ∪ N)

theorem IsSignPartition.symm {P N : Finset V} (h : IsSignPartition P N) :
    IsSignPartition N P :=
  ⟨h.1.symm, fun v ↦ (h.2 v).symm⟩

/-- In a finite vertex type, a sign partition covers `Finset.univ`. -/
theorem IsSignPartition.union_eq_univ [Fintype V] [DecidableEq V] {P N : Finset V}
    (h : IsSignPartition P N) : P ∪ N = Finset.univ :=
  ((isSignPartition_iff_union_eq_univ P N).mp h).2

/-- The cardinalities of a sign partition sum to `Fintype.card V`. -/
theorem IsSignPartition.card_add_card [Fintype V] {P N : Finset V} (h : IsSignPartition P N) :
    P.card + N.card = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint h.1, h.union_eq_univ, Finset.card_univ]

theorem IsSignPartition.sum_add_sum [Fintype V] {M : Type*} [AddCommMonoid M] {P N : Finset V}
    (h : IsSignPartition P N) (f : V → M) :
    (∑ v ∈ P, f v) + ∑ v ∈ N, f v = ∑ v : V, f v := by
  classical
  rw [← Finset.sum_union h.1, h.union_eq_univ]

/-- The nonnegativity sign-part finset `{v | 0 ≤ y v}` of a vector `y : V → ℝ`. -/
noncomputable def posSignSet [Fintype V] (y : V → ℝ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ 0 ≤ y v

/-- The strictly negative sign-part finset `{v | y v < 0}` of a vector `y : V → ℝ`. -/
noncomputable def negSignSet [Fintype V] (y : V → ℝ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ y v < 0

@[simp, grind =] theorem mem_posSignSet [Fintype V] {y : V → ℝ} {v : V} :
    v ∈ posSignSet y ↔ 0 ≤ y v := by
  classical simp [posSignSet]

@[simp, grind =] theorem mem_negSignSet [Fintype V] {y : V → ℝ} {v : V} :
    v ∈ negSignSet y ↔ y v < 0 := by
  classical simp [negSignSet]

theorem isSignPartition_posSignSet_negSignSet [Fintype V] (y : V → ℝ) :
    IsSignPartition (posSignSet y) (negSignSet y) := by
  refine ⟨Finset.disjoint_left.mpr fun v hvP hvN ↦ ?_, fun v ↦ ?_⟩
  · linarith [mem_posSignSet.mp hvP, mem_negSignSet.mp hvN]
  · rw [mem_posSignSet, mem_negSignSet]
    exact le_or_gt 0 (y v)

/-- A sign partition `(P, N)` together with subsets `P' ⊆ P` and `N' ⊆ N` covering the vertex
support of a shortest walk realizing `G.diam`. -/
def IsGeodesicSignPartition (G : SimpleGraph V) (P N P' N' : Finset V) : Prop :=
  IsSignPartition P N ∧ P' ⊆ P ∧ N' ⊆ N ∧
    ∃ u₀ v₀ : V, ∃ p : G.Walk u₀ v₀,
      p.length = G.dist u₀ v₀ ∧ p.length = G.diam ∧ ∀ x : V, (x ∈ P' ∨ x ∈ N') ↔ x ∈ p.support

theorem isGeodesicSignPartition_def (G : SimpleGraph V) (P N P' N' : Finset V) :
    IsGeodesicSignPartition G P N P' N' =
      (IsSignPartition P N ∧ P' ⊆ P ∧ N' ⊆ N ∧
        ∃ u₀ v₀ : V, ∃ p : G.Walk u₀ v₀,
          p.length = G.dist u₀ v₀ ∧ p.length = G.diam ∧
          ∀ x : V, (x ∈ P' ∨ x ∈ N') ↔ x ∈ p.support) := rfl

@[simp, grind =] theorem isGeodesicSignPartition_iff (G : SimpleGraph V)
    (P N P' N' : Finset V) :
    IsGeodesicSignPartition G P N P' N' ↔
      IsSignPartition P N ∧ P' ⊆ P ∧ N' ⊆ N ∧
        ∃ u₀ v₀ : V, ∃ p : G.Walk u₀ v₀,
          p.length = G.dist u₀ v₀ ∧ p.length = G.diam ∧
          ∀ x : V, (x ∈ P' ∨ x ∈ N') ↔ x ∈ p.support := Iff.rfl

theorem IsGeodesicSignPartition.symm {G : SimpleGraph V} {P N P' N' : Finset V}
    (h : IsGeodesicSignPartition G P N P' N') :
    IsGeodesicSignPartition G N P N' P' := by
  rcases h with ⟨hPN, hP', hN', u₀, v₀, p, hp_dist, hp_diam, hsupp⟩
  exact ⟨hPN.symm, hN', hP', u₀, v₀, p, hp_dist, hp_diam, fun x ↦ by rw [or_comm]; exact hsupp x⟩

theorem IsGeodesicSignPartition.disjoint {G : SimpleGraph V} {P N P' N' : Finset V}
    (h : IsGeodesicSignPartition G P N P' N') : Disjoint P' N' :=
  h.1.1.mono h.2.1 h.2.2.1

/-- The positive and negative geodesic subsets `P'` and `N'` satisfy `|P'| + |N'| = G.diam + 1`.
-/
theorem IsGeodesicSignPartition.card_add_card {G : SimpleGraph V}
    {P N P' N' : Finset V} (h : IsGeodesicSignPartition G P N P' N') :
    P'.card + N'.card = G.diam + 1 := by
  classical
  rcases h with ⟨hPN, hP', hN', u₀, v₀, p, hp_dist, hp_diam, hsupp⟩
  have hunion : P' ∪ N' = p.support.toFinset := by
    ext x; simp only [Finset.mem_union, List.mem_toFinset]; exact hsupp x
  rw [← Finset.card_union_of_disjoint (hPN.1.mono hP' hN'), hunion,
    List.toFinset_card_of_nodup (p.isPath_of_length_eq_dist hp_dist).support_nodup,
    Walk.length_support, hp_diam]

/-- Every connected graph admits a geodesic sign partition extending any given sign partition
`(P, N)`. -/
theorem Connected.exists_geodesicSignPartition {G : SimpleGraph V} (hG : G.Connected)
    {P N : Finset V} (hPN : IsSignPartition P N) :
    ∃ P' N' : Finset V, IsGeodesicSignPartition G P N P' N' := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨u₀, v₀, huv₀⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u₀ v₀
  refine ⟨P.filter (· ∈ p.support), N.filter (· ∈ p.support), hPN,
    Finset.filter_subset _ _, Finset.filter_subset _ _, u₀, v₀, p, hp, hp.trans huv₀, fun x ↦ ?_⟩
  simp only [Finset.mem_filter]
  refine ⟨by rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx, fun hx ↦ ?_⟩
  rcases hPN.2 x with hxP | hxN
  · exact Or.inl ⟨hxP, hx⟩
  · exact Or.inr ⟨hxN, hx⟩

/-- Feasibility predicate for optimizations `P_2` and `P_3`: nonzero vectors nonnegative on `P`
and nonpositive on `N`. -/
def IsSignFeasible (P N : Finset V) (y : V → ℝ) : Prop :=
  y ≠ 0 ∧ (∀ v ∈ P, 0 ≤ y v) ∧ (∀ v ∈ N, y v ≤ 0)

theorem isSignFeasible_def (P N : Finset V) (y : V → ℝ) :
    IsSignFeasible P N y = (y ≠ 0 ∧ (∀ v ∈ P, 0 ≤ y v) ∧ (∀ v ∈ N, y v ≤ 0)) := rfl

@[simp, grind =] theorem isSignFeasible_iff (P N : Finset V) (y : V → ℝ) :
    IsSignFeasible P N y ↔ y ≠ 0 ∧ (∀ v ∈ P, 0 ≤ y v) ∧ (∀ v ∈ N, y v ≤ 0) := Iff.rfl

theorem isSignFeasible_posSignSet_negSignSet [Fintype V] {y : V → ℝ} (hy : y ≠ 0) :
    IsSignFeasible (posSignSet y) (negSignSet y) y :=
  ⟨hy, fun _ hv ↦ mem_posSignSet.mp hv, fun _ hv ↦ (mem_negSignSet.mp hv).le⟩

theorem IsSignFeasible.smul {P N : Finset V} {y : V → ℝ} (hy : IsSignFeasible P N y)
    {c : ℝ} (hc : 0 < c) : IsSignFeasible P N (c • y) :=
  ⟨smul_ne_zero hc.ne' hy.1, fun v hv ↦ mul_nonneg hc.le (hy.2.1 v hv),
    fun v hv ↦ mul_nonpos_of_nonneg_of_nonpos hc.le (hy.2.2 v hv)⟩

theorem IsSignFeasible.neg_swap {P N : Finset V} {y : V → ℝ} (hy : IsSignFeasible P N y) :
    IsSignFeasible N P (-y) :=
  ⟨neg_ne_zero.mpr hy.1, fun v hv ↦ neg_nonneg.mpr (hy.2.2 v hv),
    fun v hv ↦ neg_nonpos.mpr (hy.2.1 v hv)⟩

theorem IsSignPartition.exists_isSignFeasible [Nonempty V] {P N : Finset V}
    (hPN : IsSignPartition P N) : ∃ y : V → ℝ, IsSignFeasible P N y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let y : V → ℝ := fun v ↦ if v = v₀ then (if v₀ ∈ P then 1 else -1) else 0
  refine ⟨y, fun h0 ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have h := congrFun h0 v₀
    dsimp only [y] at h; simp only [↓reduceIte] at h; split_ifs at h <;> norm_num at h
  · dsimp only [y]; split_ifs with h1 h2 <;> norm_num; exact h2 (h1 ▸ hv)
  · dsimp only [y]; split_ifs with h1 h2 <;> norm_num
    exact Finset.disjoint_left.mp hPN.1 h2 (h1 ▸ hv)

/-- Every connected finite graph and nonzero vector `y` admits a geodesic sign partition
`(P, N, P', N')` for which `y` is sign-feasible. -/
theorem Connected.exists_geodesicSignPartition_of_ne_zero [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0) :
    ∃ P N P' N' : Finset V, IsGeodesicSignPartition G P N P' N' ∧ IsSignFeasible P N y := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨P', N', hgeom⟩ :=
    Connected.exists_geodesicSignPartition hG (isSignPartition_posSignSet_negSignSet y)
  exact ⟨posSignSet y, negSignSet y, P', N', hgeom, isSignFeasible_posSignSet_negSignSet hy⟩

end Partitions

/-! ### 2. Optimization Objectives, Values, and Existence of Global Minima -/

section Objectives

private lemma exists_isLeast_on_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K : Set E} (hK_closed : IsClosed K)
    (hK_smul : ∀ {c : ℝ}, 0 < c → ∀ y ∈ K, c • y ∈ K)
    (hK_ne : ∃ y ∈ K, y ≠ 0) {num den : E → ℝ}
    (hnum : Continuous num) (hden : Continuous den)
    (hden_pos : ∀ y ∈ K, y ≠ 0 → 0 < den y)
    (hscale : ∀ {c : ℝ}, 0 < c → ∀ y ∈ K, y ≠ 0 → num (c • y) / den (c • y) = num y / den y) :
    ∃ y₀ ∈ K, y₀ ≠ 0 ∧
      IsLeast {r : ℝ | ∃ y ∈ K, y ≠ 0 ∧ num y / den y = r} (num y₀ / den y₀) := by
  let S : Set E := K ∩ Metric.sphere (0 : E) 1
  have hS_ne_zero : ∀ y ∈ S, y ≠ 0 := fun y hy h0 ↦ by
    have hmem := hy.2
    simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero, zero_ne_one] at hmem
  have hunit : ∀ y ∈ K, y ≠ 0 → ‖y‖⁻¹ • y ∈ S := fun y hy hy0 ↦ by
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    refine ⟨hK_smul (inv_pos.mpr hn) y hy, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hn).le, inv_mul_cancel₀ hn.ne']
  obtain ⟨y_wit, hyK, hy_ne⟩ := hK_ne
  obtain ⟨y₀, hy₀S, hy₀_min⟩ := ((isCompact_sphere (0 : E) 1).inter_left hK_closed).exists_isMinOn
    ⟨‖y_wit‖⁻¹ • y_wit, hunit y_wit hyK hy_ne⟩
    (hnum.continuousOn.div hden.continuousOn fun y hy ↦ (hden_pos y hy.1 (hS_ne_zero y hy)).ne')
  refine ⟨y₀, hy₀S.1, hS_ne_zero y₀ hy₀S, ⟨y₀, hy₀S.1, hS_ne_zero y₀ hy₀S, rfl⟩, ?_⟩
  rintro _ ⟨y, hy_in, hy0, rfl⟩
  have hle : num y₀ / den y₀ ≤ num (‖y‖⁻¹ • y) / den (‖y‖⁻¹ • y) := hy₀_min (hunit y hy_in hy0)
  rwa [hscale (inv_pos.mpr (norm_pos_iff.mpr hy0)) y hy_in hy0] at hle

private lemma isClosed_signCone {V : Type*} (P N : Finset V) :
    IsClosed {y : V → ℝ | (∀ v ∈ P, 0 ≤ y v) ∧ (∀ v ∈ N, y v ≤ 0)} := by
  have hP : {y : V → ℝ | ∀ v ∈ P, 0 ≤ y v} = ⋂ v ∈ P, {y : V → ℝ | 0 ≤ y v} := by ext; simp
  have hN : {y : V → ℝ | ∀ v ∈ N, y v ≤ 0} = ⋂ v ∈ N, {y : V → ℝ | y v ≤ 0} := by ext; simp
  change IsClosed ({y : V → ℝ | ∀ v ∈ P, 0 ≤ y v} ∩ {y : V → ℝ | ∀ v ∈ N, y v ≤ 0})
  rw [hP, hN]
  exact (isClosed_biInter fun v _ ↦ isClosed_le continuous_const (continuous_apply v)).inter
    (isClosed_biInter fun v _ ↦ isClosed_le (continuous_apply v) continuous_const)

variable {V : Type*} [Fintype V]

/-- Objective `\mathrm{OBJ}_0(y)` of problem `\mathcal{P}_0`, equal to the dual normalized
distance Laplacian Rayleigh quotient `G.normDistLapDualRayleigh y`. -/
noncomputable def obj0 (G : SimpleGraph V) (y : V → ℝ) : ℝ :=
  G.normDistLapDualRayleigh y

theorem obj0_def (G : SimpleGraph V) (y : V → ℝ) :
    obj0 G y = G.normDistLapDualRayleigh y := rfl

theorem obj0_eq (G : SimpleGraph V) (y : V → ℝ) :
    obj0 G y =
      (2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u + y v) ^ 2) /
        ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) :=
  G.normDistLapDualRayleigh_def y

theorem obj0_nonneg (G : SimpleGraph V) (y : V → ℝ) : 0 ≤ obj0 G y :=
  G.normDistLapDualRayleigh_nonneg y

theorem obj0_smul (G : SimpleGraph V) {c : ℝ} (hc : c ≠ 0) (y : V → ℝ) :
    obj0 G (c • y) = obj0 G y :=
  G.normDistLapDualRayleigh_smul hc y

/-- Objective `\mathrm{OBJ}_1(y)` of problem `\mathcal{P}_1` under the unordered-pair sum
`2⁻¹ ∑_{u ≠ v} (y_u + y_v)^2`. -/
noncomputable def obj1 (G : SimpleGraph V) (y : V → ℝ) : ℝ := by
  classical
  exact (2⁻¹ * ∑ u : V, ∑ v : V, if u = v then (0 : ℝ) else (y u + y v) ^ 2) /
    ((Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y v ^ 2)

theorem obj1_def [DecidableEq V] (G : SimpleGraph V) (y : V → ℝ) :
    obj1 G y =
      (2⁻¹ * ∑ u : V, ∑ v : V, if u = v then (0 : ℝ) else (y u + y v) ^ 2) /
        ((Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y v ^ 2) := by
  unfold obj1; congr 3; ext u; congr 1; ext v; by_cases huv : u = v <;> simp [huv]

theorem obj1_nonneg (G : SimpleGraph V) (y : V → ℝ) : 0 ≤ obj1 G y := by
  classical
  rw [obj1_def]
  exact div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)) (by positivity)

theorem obj1_smul (G : SimpleGraph V) {c : ℝ} (hc : c ≠ 0) (y : V → ℝ) :
    obj1 G (c • y) = obj1 G y := by
  classical
  rw [obj1_def, obj1_def]
  have hnum : 2⁻¹ * ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else ((c • y) u + (c • y) v) ^ 2) =
      c ^ 2 * (2⁻¹ * ∑ u : V, ∑ v : V, if u = v then (0 : ℝ) else (y u + y v) ^ 2) := by
    rw [mul_left_comm]; congr 1
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> [ring; (simp only [Pi.smul_apply, smul_eq_mul]; ring)]
  have hden : (Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, (c • y) v ^ 2 =
      c ^ 2 * ((Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y v ^ 2) := by
    rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Off-diagonal quadratic sum rewritten without explicit `u = v` conditionals. -/
theorem sum_ite_sq_add_eq_sum_sub [DecidableEq V] (y : V → ℝ) :
    (∑ u : V, ∑ v : V, if u = v then (0 : ℝ) else (y u + y v) ^ 2) =
      (∑ u : V, ∑ v : V, (y u + y v) ^ 2) - 4 * ∑ v : V, y v ^ 2 := by
  refine eq_sub_of_add_eq ?_
  have hdiag : 4 * ∑ v : V, y v ^ 2 =
      ∑ u : V, ∑ v : V, if u = v then (y u + y v) ^ 2 else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [Finset.sum_ite_eq]; ring
  simp_rw [hdiag, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

/-- Objective `\mathrm{OBJ}_2(y)` of problem `\mathcal{P}_2` keeping within-sign-class distances. -/
noncomputable def obj2 (G : SimpleGraph V) (P N : Finset V) (y : V → ℝ) : ℝ :=
  (2⁻¹ * (∑ u ∈ P, ∑ v ∈ P, (G.dist u v : ℝ) * (y u + y v) ^ 2 +
      ∑ u ∈ N, ∑ v ∈ N, (G.dist u v : ℝ) * (y u + y v) ^ 2)) /
    ∑ v : V, y v ^ 2 * (G.transmission v : ℝ)

theorem obj2_def (G : SimpleGraph V) (P N : Finset V) (y : V → ℝ) :
    obj2 G P N y =
      (2⁻¹ * (∑ u ∈ P, ∑ v ∈ P, (G.dist u v : ℝ) * (y u + y v) ^ 2 +
          ∑ u ∈ N, ∑ v ∈ N, (G.dist u v : ℝ) * (y u + y v) ^ 2)) /
        ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := rfl

theorem obj2_nonneg (G : SimpleGraph V) (P N : Finset V) (y : V → ℝ) :
    0 ≤ obj2 G P N y := by
  rw [obj2_def]
  exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)))
    (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Scaling a vector by `c` scales the transmission-weighted quadratic form by `c ^ 2`. -/
theorem sum_transmission_mul_sq_smul (G : SimpleGraph V) (c : ℝ) (y : V → ℝ) :
    ∑ v : V, (c • y) v ^ 2 * (G.transmission v : ℝ) =
      c ^ 2 * ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

omit [Fintype V] in
private lemma sum_dist_add_sq_smul (G : SimpleGraph V) (S : Finset V) (c : ℝ) (y : V → ℝ) :
    ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * ((c • y) u + (c • y) v) ^ 2 =
      c ^ 2 * ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * (y u + y v) ^ 2 := by
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem obj2_smul (G : SimpleGraph V) (P N : Finset V) {c : ℝ} (hc : c ≠ 0) (y : V → ℝ) :
    obj2 G P N (c • y) = obj2 G P N y := by
  rw [obj2_def, obj2_def, sum_transmission_mul_sq_smul, sum_dist_add_sq_smul,
    sum_dist_add_sq_smul, ← mul_add, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

omit [Fintype V] in
private lemma sum_const_mul_smul_sq (S : Finset V) (a c : ℝ) (y : V → ℝ) :
    ∑ u ∈ S, a * (c • y) u ^ 2 = c ^ 2 * ∑ u ∈ S, a * y u ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Literal objective `\mathrm{OBJ}_3(y)` of problem `\mathcal{P}_3`; comparing `obj3 ≤ obj2`
requires `P'.card ≠ 1` and `N'.card ≠ 1`. -/
noncomputable def obj3 (G : SimpleGraph V) (P N P' N' : Finset V) (y : V → ℝ) : ℝ :=
  (∑ u ∈ P, ((P'.card : ℝ) ^ 2 / 8) * y u ^ 2 + ∑ u ∈ N, ((N'.card : ℝ) ^ 2 / 8) * y u ^ 2) /
    ∑ v : V, y v ^ 2 * (G.transmission v : ℝ)

theorem obj3_def (G : SimpleGraph V) (P N P' N' : Finset V) (y : V → ℝ) :
    obj3 G P N P' N' y =
      (∑ u ∈ P, ((P'.card : ℝ) ^ 2 / 8) * y u ^ 2 +
          ∑ u ∈ N, ((N'.card : ℝ) ^ 2 / 8) * y u ^ 2) /
        ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := rfl

theorem obj3_nonneg (G : SimpleGraph V) (P N P' N' : Finset V) (y : V → ℝ) :
    0 ≤ obj3 G P N P' N' y := by
  rw [obj3_def]
  exact div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)) (Finset.sum_nonneg fun _ _ ↦ by positivity)

theorem obj3_smul (G : SimpleGraph V) (P N P' N' : Finset V) {c : ℝ} (hc : c ≠ 0) (y : V → ℝ) :
    obj3 G P N P' N' (c • y) = obj3 G P N P' N' y := by
  rw [obj3_def, obj3_def, sum_transmission_mul_sq_smul, sum_const_mul_smul_sq,
    sum_const_mul_smul_sq, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Unconditionally valid guarded form of `\mathrm{OBJ}_3`, replacing `1 / 8` by `0` when
`|P'| = 1` or `|N'| = 1`. -/
noncomputable def obj3Guarded (G : SimpleGraph V) (P N P' N' : Finset V) (y : V → ℝ) : ℝ :=
  (∑ u ∈ P, (if P'.card = 1 then (0 : ℝ) else (P'.card : ℝ) ^ 2 / 8) * y u ^ 2 +
      ∑ u ∈ N, (if N'.card = 1 then (0 : ℝ) else (N'.card : ℝ) ^ 2 / 8) * y u ^ 2) /
    ∑ v : V, y v ^ 2 * (G.transmission v : ℝ)

theorem obj3Guarded_def (G : SimpleGraph V) (P N P' N' : Finset V) (y : V → ℝ) :
    obj3Guarded G P N P' N' y =
      (∑ u ∈ P, (if P'.card = 1 then (0 : ℝ) else (P'.card : ℝ) ^ 2 / 8) * y u ^ 2 +
          ∑ u ∈ N, (if N'.card = 1 then (0 : ℝ) else (N'.card : ℝ) ^ 2 / 8) * y u ^ 2) /
        ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := rfl

theorem obj3Guarded_eq_obj3 {G : SimpleGraph V} {P N P' N' : Finset V} (hP' : P'.card ≠ 1)
    (hN' : N'.card ≠ 1) (y : V → ℝ) :
    obj3Guarded G P N P' N' y = obj3 G P N P' N' y := by
  simp [obj3Guarded_def, obj3_def, hP', hN']

theorem obj3Guarded_nonneg (G : SimpleGraph V) (P N P' N' : Finset V) (y : V → ℝ) :
    0 ≤ obj3Guarded G P N P' N' y := by
  rw [obj3Guarded_def]
  exact div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
    (Finset.sum_nonneg fun _ _ ↦ by positivity)

theorem obj3Guarded_smul (G : SimpleGraph V) (P N P' N' : Finset V) {c : ℝ} (hc : c ≠ 0)
    (y : V → ℝ) :
    obj3Guarded G P N P' N' (c • y) = obj3Guarded G P N P' N' y := by
  rw [obj3Guarded_def, obj3Guarded_def, sum_transmission_mul_sq_smul, sum_const_mul_smul_sq,
    sum_const_mul_smul_sq, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Optimal value `z_0` of optimization problem `\mathcal{P}_0`. -/
noncomputable def optVal0 (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ obj0 G y = r}

theorem optVal0_def (G : SimpleGraph V) :
    optVal0 G = sInf {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ obj0 G y = r} := rfl

/-- Optimal value `z_1` of optimization problem `\mathcal{P}_1`. -/
noncomputable def optVal1 (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ obj1 G y = r}

theorem optVal1_def (G : SimpleGraph V) :
    optVal1 G = sInf {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ obj1 G y = r} := rfl

/-- Optimal value `z_2` of optimization problem `\mathcal{P}_2`. -/
noncomputable def optVal2 (G : SimpleGraph V) (P N : Finset V) : ℝ :=
  sInf {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj2 G P N y = r}

theorem optVal2_def (G : SimpleGraph V) (P N : Finset V) :
    optVal2 G P N = sInf {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj2 G P N y = r} := rfl

/-- Optimal value `z_3` of optimization problem `\mathcal{P}_3`. -/
noncomputable def optVal3 (G : SimpleGraph V) (P N P' N' : Finset V) : ℝ :=
  sInf {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj3 G P N P' N' y = r}

theorem optVal3_def (G : SimpleGraph V) (P N P' N' : Finset V) :
    optVal3 G P N P' N' =
      sInf {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj3 G P N P' N' y = r} := rfl

/-- Optimal value of the guarded optimization problem corresponding to `\mathcal{P}_3`. -/
noncomputable def optVal3Guarded (G : SimpleGraph V) (P N P' N' : Finset V) : ℝ :=
  sInf {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj3Guarded G P N P' N' y = r}

theorem optVal3Guarded_def (G : SimpleGraph V) (P N P' N' : Finset V) :
    optVal3Guarded G P N P' N' =
      sInf {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj3Guarded G P N P' N' y = r} := rfl

theorem optVal3Guarded_eq_optVal3 {G : SimpleGraph V} {P N P' N' : Finset V}
    (hP' : P'.card ≠ 1) (hN' : N'.card ≠ 1) :
    optVal3Guarded G P N P' N' = optVal3 G P N P' N' := by
  simp only [optVal3Guarded_def, optVal3_def, obj3Guarded_eq_obj3 hP' hN']

/-- Variational link `2 - ∂_n^L(G) = optVal0 G` for connected graphs on `|V| ≥ 2` vertices. -/
theorem Connected.two_sub_spectralRadius_eq_optVal0 [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    2 - G.normDistLapSpectralRadius = optVal0 G :=
  hG.two_sub_normDistLapSpectralRadius_eq_sInf_dualRayleigh

private lemma continuous_sum_sq_mul_transmission (G : SimpleGraph V) :
    Continuous fun y : V → ℝ ↦ ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) :=
  continuous_finsetSum _ fun v _ ↦ ((continuous_apply v).pow 2).mul continuous_const

private lemma sum_sq_mul_transmission_pos' [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0) :
    0 < ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨v₀, Finset.mem_univ v₀,
    mul_pos (sq_pos_iff.mpr hv₀) (Nat.cast_pos.mpr (hG.transmission_pos v₀))⟩

private lemma exists_isLeast_signCone {G : SimpleGraph V} [Nontrivial V] (hG : G.Connected)
    {P N : Finset V} (hPN : IsSignPartition P N) {num : (V → ℝ) → ℝ} (hnum : Continuous num)
    (hscale : ∀ {c : ℝ}, 0 < c → ∀ y, num (c • y) = c ^ 2 * num y) :
    ∃ y₀ : V → ℝ, IsSignFeasible P N y₀ ∧
      IsLeast {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧
        num y / ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) = r}
        (num y₀ / ∑ v : V, y₀ v ^ 2 * (G.transmission v : ℝ)) := by
  have : Nonempty V := hG.nonempty
  obtain ⟨yw, hyw⟩ := hPN.exists_isSignFeasible
  obtain ⟨y₀, hy₀K, hy₀_ne, hleast⟩ := exists_isLeast_on_cone (isClosed_signCone P N)
    (fun hc y hy ↦ ⟨fun v hv ↦ mul_nonneg hc.le (hy.1 v hv),
      fun v hv ↦ mul_nonpos_of_nonneg_of_nonpos hc.le (hy.2 v hv)⟩)
    ⟨yw, ⟨hyw.2.1, hyw.2.2⟩, hyw.1⟩ hnum (continuous_sum_sq_mul_transmission G)
    (fun y _ hy ↦ sum_sq_mul_transmission_pos' hG hy)
    fun {c} hc y _ _ ↦ by
      rw [hscale hc y, sum_transmission_mul_sq_smul, mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]
  refine ⟨y₀, ⟨hy₀_ne, hy₀K.1, hy₀K.2⟩, ?_⟩
  simpa only [isSignFeasible_iff, Set.mem_ofPred_eq, and_comm, and_assoc] using hleast

private lemma exists_isLeast_univCone (hcard : 0 < Fintype.card V)
    {num den : (V → ℝ) → ℝ} (hnum : Continuous num) (hden : Continuous den)
    (hden_pos : ∀ y : V → ℝ, y ≠ 0 → 0 < den y)
    (hscale : ∀ {c : ℝ}, 0 < c → ∀ y : V → ℝ, y ≠ 0 → num (c • y) / den (c • y) = num y / den y) :
    ∃ y₀ : V → ℝ, y₀ ≠ 0 ∧
      IsLeast {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ num y / den y = r} (num y₀ / den y₀) := by
  obtain ⟨y₀, -, hy₀_ne, hleast⟩ := exists_isLeast_on_cone (E := V → ℝ) isClosed_univ
    (fun _ _ _ ↦ trivial) ⟨fun _ ↦ 1, trivial, fun h0 ↦ by
      have h := congrFun h0 (Fintype.card_pos_iff.mp hcard).some; norm_num at h⟩
    hnum hden (fun y _ hy ↦ hden_pos y hy) (fun hc y _ hy ↦ hscale hc y hy)
  refine ⟨y₀, hy₀_ne, ?_⟩
  simpa only [Set.mem_univ, true_and] using hleast

omit [Fintype V] in
private lemma continuous_sum_dist_add_sq (G : SimpleGraph V) (S : Finset V) :
    Continuous fun y : V → ℝ ↦ ∑ u ∈ S, ∑ v ∈ S, (G.dist u v : ℝ) * (y u + y v) ^ 2 :=
  continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun v _ ↦
    continuous_const.mul (((continuous_apply u).add (continuous_apply v)).pow 2)

/-- Optimization `\mathcal{P}_0` attains its global minimum `optVal0 G`. -/
theorem Connected.exists_isLeast_obj0 [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ y₀ : V → ℝ, y₀ ≠ 0 ∧ obj0 G y₀ = optVal0 G ∧
      IsLeast {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ obj0 G y = r} (optVal0 G) := by
  have hnum : Continuous fun y : V → ℝ ↦
      2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u + y v) ^ 2 :=
    continuous_const.mul (continuous_sum_dist_add_sq G Finset.univ)
  obtain ⟨y₀, hy₀_ne, hleast⟩ := exists_isLeast_univCone Fintype.card_pos hnum
    (continuous_sum_sq_mul_transmission G) (fun y hy ↦ sum_sq_mul_transmission_pos' hG hy)
    fun {c} hc y _ ↦ by
      simpa only [normDistLapDualRayleigh_def] using G.normDistLapDualRayleigh_smul hc.ne' y
  have hleast' : IsLeast {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ obj0 G y = r} (obj0 G y₀) := by
    simpa only [obj0_def, normDistLapDualRayleigh_def] using hleast
  exact ⟨y₀, hy₀_ne, by rw [optVal0_def, hleast'.csInf_eq],
    (by rw [optVal0_def, hleast'.csInf_eq] : obj0 G y₀ = optVal0 G) ▸ hleast'⟩

/-- Optimization `\mathcal{P}_1` attains its global minimum `optVal1 G`. -/
theorem Connected.exists_isLeast_obj1 [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ y₀ : V → ℝ, y₀ ≠ 0 ∧ obj1 G y₀ = optVal1 G ∧
      IsLeast {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ obj1 G y = r} (optVal1 G) := by
  classical
  have hnum : Continuous fun y : V → ℝ ↦
      2⁻¹ * ∑ u : V, ∑ v : V, if u = v then (0 : ℝ) else (y u + y v) ^ 2 :=
    continuous_const.mul <| continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun v _ ↦ by
      by_cases huv : u = v <;> simp only [huv, ↓reduceIte]
      exacts [continuous_const, ((continuous_apply u).add (continuous_apply v)).pow 2]
  have hden : Continuous fun y : V → ℝ ↦
      (Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y v ^ 2 :=
    continuous_const.mul (continuous_finsetSum _ fun v _ ↦ (continuous_apply v).pow 2)
  have hden_pos : ∀ y : V → ℝ, y ≠ 0 →
      0 < (Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y v ^ 2 := fun y hy ↦ by
    have : Nonempty V := hG.nonempty
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy
    have hsq : 0 < ∑ v : V, y v ^ 2 := lt_of_lt_of_le (sq_pos_iff.mpr hv₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v₀))
    have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hdiam : (0 : ℝ) < G.diam := Nat.cast_pos.mpr hG.diam_pos
    positivity
  obtain ⟨y₀, hy₀_ne, hleast⟩ := exists_isLeast_univCone Fintype.card_pos hnum hden hden_pos
    fun {c} hc y _ ↦ by simpa only [obj1_def] using obj1_smul G hc.ne' y
  have hleast' : IsLeast {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ obj1 G y = r} (obj1 G y₀) := by
    simpa only [obj1_def] using hleast
  exact ⟨y₀, hy₀_ne, by rw [optVal1_def, hleast'.csInf_eq],
    (by rw [optVal1_def, hleast'.csInf_eq] : obj1 G y₀ = optVal1 G) ▸ hleast'⟩

/-- Optimization `\mathcal{P}_2` attains its global minimum `optVal2 G P N`. -/
theorem Connected.exists_isLeast_obj2 [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {P N : Finset V} (hPN : IsSignPartition P N) :
    ∃ y₀ : V → ℝ, IsSignFeasible P N y₀ ∧ obj2 G P N y₀ = optVal2 G P N ∧
      IsLeast {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj2 G P N y = r} (optVal2 G P N) := by
  have hnum : Continuous fun y : V → ℝ ↦
      2⁻¹ * (∑ u ∈ P, ∑ v ∈ P, (G.dist u v : ℝ) * (y u + y v) ^ 2 +
        ∑ u ∈ N, ∑ v ∈ N, (G.dist u v : ℝ) * (y u + y v) ^ 2) :=
    continuous_const.mul ((continuous_sum_dist_add_sq G P).add (continuous_sum_dist_add_sq G N))
  obtain ⟨y₀, hy₀, hleast⟩ := exists_isLeast_signCone hG hPN hnum fun {c} _ y ↦ by
    rw [sum_dist_add_sq_smul, sum_dist_add_sq_smul, ← mul_add, mul_left_comm]
  have hleast' : IsLeast {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj2 G P N y = r}
      (obj2 G P N y₀) := by simpa only [obj2_def] using hleast
  exact ⟨y₀, hy₀, by rw [optVal2_def, hleast'.csInf_eq],
    (by rw [optVal2_def, hleast'.csInf_eq] : obj2 G P N y₀ = optVal2 G P N) ▸ hleast'⟩

private theorem exists_isLeast_weighted {G : SimpleGraph V} [Nontrivial V]
    (hG : G.Connected) {P N : Finset V} (hPN : IsSignPartition P N) (a b : ℝ) :
    let F : (V → ℝ) → ℝ := fun y ↦
      (∑ u ∈ P, a * y u ^ 2 + ∑ u ∈ N, b * y u ^ 2) / ∑ v : V, y v ^ 2 * (G.transmission v : ℝ)
    let z : ℝ := sInf {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ F y = r}
    ∃ y₀ : V → ℝ, IsSignFeasible P N y₀ ∧ F y₀ = z ∧
      IsLeast {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ F y = r} z := by
  intro F z
  have hnum : Continuous fun y : V → ℝ ↦ ∑ u ∈ P, a * y u ^ 2 + ∑ u ∈ N, b * y u ^ 2 :=
    (continuous_finsetSum _ fun u _ ↦ continuous_const.mul ((continuous_apply u).pow 2)).add
      (continuous_finsetSum _ fun u _ ↦ continuous_const.mul ((continuous_apply u).pow 2))
  obtain ⟨y₀, hy₀, hleast⟩ := exists_isLeast_signCone hG hPN hnum fun {c} _ y ↦ by
    rw [sum_const_mul_smul_sq, sum_const_mul_smul_sq, ← mul_add]
  have hz : F y₀ = z := hleast.csInf_eq.symm
  exact ⟨y₀, hy₀, hz, hz ▸ hleast⟩

/-- Optimization `\mathcal{P}_3` attains its global minimum `optVal3 G P N P' N'`. -/
theorem Connected.exists_isLeast_obj3 [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {P N : Finset V} (hPN : IsSignPartition P N) (P' N' : Finset V) :
    ∃ y₀ : V → ℝ, IsSignFeasible P N y₀ ∧ obj3 G P N P' N' y₀ = optVal3 G P N P' N' ∧
      IsLeast {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj3 G P N P' N' y = r}
        (optVal3 G P N P' N') :=
  exists_isLeast_weighted hG hPN ((P'.card : ℝ) ^ 2 / 8) ((N'.card : ℝ) ^ 2 / 8)

/-- The guarded variant of `\mathcal{P}_3` attains its global minimum `optVal3Guarded`. -/
theorem Connected.exists_isLeast_obj3Guarded [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {P N : Finset V} (hPN : IsSignPartition P N) (P' N' : Finset V) :
    ∃ y₀ : V → ℝ, IsSignFeasible P N y₀ ∧
      obj3Guarded G P N P' N' y₀ = optVal3Guarded G P N P' N' ∧
      IsLeast {r : ℝ | ∃ y : V → ℝ, IsSignFeasible P N y ∧ obj3Guarded G P N P' N' y = r}
        (optVal3Guarded G P N P' N') :=
  exists_isLeast_weighted hG hPN
    (if P'.card = 1 then (0 : ℝ) else (P'.card : ℝ) ^ 2 / 8)
    (if N'.card = 1 then (0 : ℝ) else (N'.card : ℝ) ^ 2 / 8)

end Objectives

end Papers.arxiv_2302_11459
