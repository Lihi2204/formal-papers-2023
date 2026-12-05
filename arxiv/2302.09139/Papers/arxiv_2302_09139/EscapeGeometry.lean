module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "A Class of Algorithms for
   Quadratic Minimization", arXiv:2302.09139, https://arxiv.org/abs/2302.09139v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Polyhedron.FaceLattice
public import PaperLib.Optimization.GameTheory.VariationalInequality

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Polyhedral Escape Geometry, $p$-Visibility, and Visible-Path Monotonicity

Polyhedral faces, nearest points, affine-hull orthogonal projections, escape directions,
$p$-visibility, $p$-visible paths, and visible-distance monotonicity from
Section 1 of Marc Stromberg, *A Class of Algorithms for Quadratic Minimization*
(`arXiv:2302.09139v1`, lines 158–189 and 227).

## Main declarations

- `IsNonemptyFace`, `IsProperNonemptyFace`, `IsNearestPoint`,
  `isNearestPoint_iff_inner_le_zero`, `IsNearestPoint.unique`,
  `isNearestPoint_iff_eq_hilbertProjection`, `existsUnique_isNearestPoint`,
  `existsUnique_isNearestPoint_of_isConvexPolyhedron`, `affineHullProj`, `eq_affineHullProj_iff`,
  `norm_sub_sq_eq_norm_sub_affineHullProj_sq_add`,
  `isNearestPoint_iff_isNearestPoint_affineHullProj`, `affineHullProj_congr_affineSpan`.
- `escapeStep`, `IsEscapeAlong`, `HasEscapeAlong`, `hasEscapeAlong_iff_exists_pos`,
  `IsEscapeAlong.norm_sub_lt`, `add_smul_affineHullProj_mem_iff_of_isFace`,
  `isEscapeAlong_iff_self_of_isFace`, `hasEscapeAlong_iff_self_of_isFace`,
  `hasEscapeAlong_iff_ne_of_mem_intrinsicInterior`,
  `not_hasEscapeAlong_iff_eq_of_mem_intrinsicInterior`.
- `IsVisibleFrom`, `isVisibleFrom_iff_not_hasEscapeAlong`, `exists_isFacet_of_isVisibleFrom`,
  `chordPoint`, `visiblePathParam`, `visiblePath`, `visibleDist`, `continuousOn_visiblePath`,
  `continuousOn_visibleDist`, `strictAntiOn_visibleDist`,
  `continuousOn_and_strictAntiOn_visibleDist`, `visiblePath_eq_chordPoint_of_notMem_affineSpan`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09139v1`, Section 1):
- `\label{de:qm1p1}` and `\label{eq:qm1p0}` (lines 164–167): `affineHullProj`, `escapeStep`,
  `IsEscapeAlong`, `HasEscapeAlong`.
- Visibility and facet membership (lines 172, 227): `IsVisibleFrom`,
  `isVisibleFrom_iff_not_hasEscapeAlong`, `exists_isFacet_of_isVisibleFrom`.
- `\label{le:qm1p1}` and path collapse (lines 174–189): `chordPoint`, `visiblePathParam`,
  `visiblePath`, `visibleDist`, `continuousOn_visibleDist`, `strictAntiOn_visibleDist`,
  `continuousOn_and_strictAntiOn_visibleDist`, `visiblePath_eq_chordPoint_of_notMem_affineSpan`.
-/

public section

namespace Papers.arxiv_2302_09139

open Convex Set Filter Topology

/-! ### Faces, nearest points, and affine-hull orthogonal projections -/

section Faces
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A **nonempty face** of `P`: an exposed face `IsFace P F` that is nonempty (`F ≤ P`). -/
@[expose] def IsNonemptyFace (P F : Set E) : Prop := IsFace P F ∧ F.Nonempty
theorem isNonemptyFace_def (P F : Set E) : IsNonemptyFace P F = (IsFace P F ∧ F.Nonempty) := rfl
@[simp, grind =] theorem isNonemptyFace_iff {P F : Set E} :
    IsNonemptyFace P F ↔ IsFace P F ∧ F.Nonempty := Iff.rfl
theorem IsNonemptyFace.isFace {P F : Set E} (h : IsNonemptyFace P F) : IsFace P F := h.1
theorem IsNonemptyFace.nonempty {P F : Set E} (h : IsNonemptyFace P F) : F.Nonempty := h.2
theorem IsNonemptyFace.subset {P F : Set E} (h : IsNonemptyFace P F) : F ⊆ P :=
  (isFace_iff.mp h.1).subset
theorem isNonemptyFace_self {P : Set E} (hP : P.Nonempty) : IsNonemptyFace P P :=
  ⟨isFace_self P, hP⟩

/-- A **proper nonempty face** of `P`: a nonempty exposed face strictly distinct from `P`. -/
@[expose] def IsProperNonemptyFace (P F : Set E) : Prop := IsFace P F ∧ F.Nonempty ∧ F ≠ P
theorem isProperNonemptyFace_def (P F : Set E) :
    IsProperNonemptyFace P F = (IsFace P F ∧ F.Nonempty ∧ F ≠ P) := rfl
@[simp, grind =] theorem isProperNonemptyFace_iff {P F : Set E} :
    IsProperNonemptyFace P F ↔ IsFace P F ∧ F.Nonempty ∧ F ≠ P := Iff.rfl
theorem IsProperNonemptyFace.isNonemptyFace {P F : Set E} (h : IsProperNonemptyFace P F) :
    IsNonemptyFace P F := ⟨h.1, h.2.1⟩
theorem IsProperNonemptyFace.isFace {P F : Set E} (h : IsProperNonemptyFace P F) : IsFace P F := h.1
theorem IsProperNonemptyFace.nonempty {P F : Set E} (h : IsProperNonemptyFace P F) :
    F.Nonempty := h.2.1
theorem IsProperNonemptyFace.ne {P F : Set E} (h : IsProperNonemptyFace P F) : F ≠ P := h.2.2
theorem IsProperNonemptyFace.ssubset {P F : Set E} (h : IsProperNonemptyFace P F) : F ⊂ P :=
  (isFace_iff.mp h.1).subset.ssubset_of_ne h.2.2
theorem IsFacet.isProperNonemptyFace {P F : Set E} (h : IsFacet P F) :
    IsProperNonemptyFace P F := by rw [isFacet_iff] at h; exact ⟨h.1, h.2.1, h.2.2.1⟩
end Faces

section NearestPointNormed
variable {E : Type*} [NormedAddCommGroup E]

/-- `e` is a **nearest point** of `P` to `p` if `e ∈ P` and `‖e - p‖ ≤ ‖y - p‖` for all `y ∈ P`. -/
@[expose] def IsNearestPoint (P : Set E) (p e : E) : Prop := e ∈ P ∧ ∀ y ∈ P, ‖e - p‖ ≤ ‖y - p‖
theorem isNearestPoint_def (P : Set E) (p e : E) :
    IsNearestPoint P p e = (e ∈ P ∧ ∀ y ∈ P, ‖e - p‖ ≤ ‖y - p‖) := rfl
@[simp, grind =] theorem isNearestPoint_iff {P : Set E} {p e : E} :
    IsNearestPoint P p e ↔ e ∈ P ∧ ∀ y ∈ P, ‖e - p‖ ≤ ‖y - p‖ := Iff.rfl
theorem IsNearestPoint.mem {P : Set E} {p e : E} (h : IsNearestPoint P p e) : e ∈ P := h.1
theorem IsNearestPoint.norm_sub_le {P : Set E} {p e : E} (h : IsNearestPoint P p e)
    {y : E} (hy : y ∈ P) : ‖e - p‖ ≤ ‖y - p‖ := h.2 y hy
theorem isNearestPoint_self_of_mem {P : Set E} {p : E} (hp : p ∈ P) : IsNearestPoint P p p :=
  ⟨hp, fun _ _ ↦ by simp⟩
end NearestPointNormed

section NearestPointInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Obtuse-angle variational characterization of `IsNearestPoint` on a convex set `P`. -/
theorem isNearestPoint_iff_inner_le_zero {P : Set E} (hP : Convex ℝ P) {p e : E} :
    IsNearestPoint P p e ↔ e ∈ P ∧ ∀ y ∈ P, inner ℝ (y - e) (p - e) ≤ 0 := by
  refine ⟨fun ⟨he, hmin⟩ ↦ ⟨he, fun y hy ↦ ?_⟩, fun ⟨he, hinner⟩ ↦ ⟨he, fun y hy ↦ ?_⟩⟩
  · by_cases hye : y = e
    · simp [hye]
    · by_contra hpos; push Not at hpos
      have hnorm_pos : 0 < ‖y - e‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hye) 2
      let t : ℝ := min (1 / 2) (inner ℝ (y - e) (p - e) / ‖y - e‖ ^ 2)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hpos hnorm_pos)
      have hmem := hP he hy (sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num)))
        ht_pos.le (sub_add_cancel 1 t)
      have hle_sq : ‖p - e‖ ^ 2 ≤ ‖((1 - t) • e + t • y) - p‖ ^ 2 := by
        rw [norm_sub_rev p e]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin _ hmem)
      have hexp : ‖((1 - t) • e + t • y) - p‖ ^ 2 =
          t ^ 2 * ‖y - e‖ ^ 2 - 2 * t * inner ℝ (y - e) (p - e) + ‖p - e‖ ^ 2 := by
        rw [show ((1 - t) • e + t • y) - p = t • (y - e) - (p - e) by module, norm_sub_sq_real,
          norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, inner_smul_left, RCLike.conj_to_real]
        ring
      have ht_bound : t * ‖y - e‖ ^ 2 ≤ inner ℝ (y - e) (p - e) :=
        (le_div_iff₀ hnorm_pos).mp (min_le_right _ _)
      rw [hexp] at hle_sq; nlinarith
  · have hsq : ‖e - p‖ ^ 2 ≤ ‖y - p‖ ^ 2 := by
      have hexp : ‖y - p‖ ^ 2 = ‖y - e‖ ^ 2 - 2 * inner ℝ (y - e) (p - e) + ‖p - e‖ ^ 2 := by
        rw [show y - p = (y - e) - (p - e) by abel, norm_sub_sq_real]
      rw [norm_sub_rev e p, hexp]; nlinarith [hinner y hy, sq_nonneg ‖y - e‖]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Uniqueness of the nearest point to `p` in a convex set `P`. -/
theorem IsNearestPoint.unique {P : Set E} (hP : Convex ℝ P) {p e₁ e₂ : E}
    (h₁ : IsNearestPoint P p e₁) (h₂ : IsNearestPoint P p e₂) : e₁ = e₂ := by
  have hi₁ := ((isNearestPoint_iff_inner_le_zero hP).mp h₁).2 e₂ h₂.1
  have hi₂ := ((isNearestPoint_iff_inner_le_zero hP).mp h₂).2 e₁ h₁.1
  have hself : inner ℝ (e₁ - e₂) (e₁ - e₂) ≤ 0 := by
    have hrew : inner ℝ (e₂ - e₁) (p - e₁) + inner ℝ (e₁ - e₂) (p - e₂) =
        inner ℝ (e₁ - e₂) (e₁ - e₂) := by
      rw [show e₂ - e₁ = -(e₁ - e₂) by abel, inner_neg_left, ← sub_eq_neg_add,
        ← inner_sub_right, show p - e₂ - (p - e₁) = e₁ - e₂ by abel]
    linarith
  exact sub_eq_zero.mp (real_inner_self_nonpos.mp hself)

/-- Equivalence between `IsNearestPoint` and `GameTheory.hilbertProjection`. -/
theorem isNearestPoint_iff_eq_hilbertProjection {P : Set E} (hne : P.Nonempty)
    (hcomp : IsComplete P) (hconv : Convex ℝ P) {p e : E} :
    IsNearestPoint P p e ↔ e = GameTheory.hilbertProjection P hne hcomp hconv p := by
  rw [isNearestPoint_iff_inner_le_zero hconv, GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
  exact and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ by rw [real_inner_comm]

/-- Every nonempty closed convex subset of a complete real inner product space admits a unique
nearest point to any `p : E`. -/
theorem existsUnique_isNearestPoint [CompleteSpace E] {P : Set E} (hne : P.Nonempty)
    (hcl : IsClosed P) (hconv : Convex ℝ P) (p : E) : ∃! e, IsNearestPoint P p e :=
  ⟨GameTheory.hilbertProjection P hne hcl.isComplete hconv p,
    (isNearestPoint_iff_eq_hilbertProjection hne hcl.isComplete hconv).mpr rfl,
    fun _ he ↦ (isNearestPoint_iff_eq_hilbertProjection hne hcl.isComplete hconv).mp he⟩

/-- Every nonempty convex polyhedron in a finite-dimensional real inner product space admits a
unique nearest point to any `p : E`. -/
theorem existsUnique_isNearestPoint_of_isConvexPolyhedron [FiniteDimensional ℝ E] {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) (p : E) :
    ∃! e, IsNearestPoint P p e := existsUnique_isNearestPoint hne hP.isClosed hP.convex p
end NearestPointInner

section AffineHullProj
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonal projection $\pi_X$ of `p : E` onto `affineSpan ℝ X` when `X` is nonempty (defaulting
to `p` when `X = ∅`). -/
noncomputable def affineHullProj (X : Set E) (p : E) : E := by
  classical
  exact if hX : X.Nonempty then
    hX.some + (affineSpan ℝ X).direction.starProjection (p - hX.some)
  else p

/-- For nonempty `X`, `affineHullProj X p` lies in `affineSpan ℝ X`. -/
theorem affineHullProj_mem_affineSpan {X : Set E} (hX : X.Nonempty) (p : E) :
    affineHullProj X p ∈ affineSpan ℝ X := by
  classical
  dsimp only [affineHullProj]; split_ifs
  have hv : (affineSpan ℝ X).direction.starProjection (p - hX.some) ∈ (affineSpan ℝ X).direction :=
    Submodule.starProjection_apply_mem _ _
  simpa [vadd_eq_add, add_comm] using
    AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ X hX.some_mem)

/-- Orthogonality of the residual `p - affineHullProj X p` to `affineSpan ℝ X`. -/
theorem inner_sub_affineHullProj_eq_zero {X : Set E} (hX : X.Nonempty) (p : E)
    {y : E} (hy : y ∈ affineSpan ℝ X) :
    inner ℝ (p - affineHullProj X p) (y - affineHullProj X p) = 0 := by
  classical
  have hmem := affineHullProj_mem_affineSpan hX p
  have hdir : y - affineHullProj X p ∈ (affineSpan ℝ X).direction :=
    AffineSubspace.vsub_mem_direction hy hmem
  have hres : p - affineHullProj X p =
      (p - hX.some) - (affineSpan ℝ X).direction.starProjection (p - hX.some) := by
    dsimp only [affineHullProj]; split_ifs; abel
  rw [hres]
  exact Submodule.inner_left_of_mem_orthogonal hdir
    (Submodule.sub_starProjection_mem_orthogonal (p - hX.some))

/-- Orthogonality characterization of `affineHullProj X p` for nonempty `X`. -/
theorem eq_affineHullProj_iff {X : Set E} (hX : X.Nonempty) {p x : E} :
    affineHullProj X p = x ↔
      x ∈ affineSpan ℝ X ∧ ∀ y ∈ affineSpan ℝ X, inner ℝ (p - x) (y - x) = 0 := by
  refine ⟨fun h ↦ h ▸ ⟨affineHullProj_mem_affineSpan hX p,
      fun y hy ↦ inner_sub_affineHullProj_eq_zero hX p hy⟩, fun ⟨hx, horth⟩ ↦ ?_⟩
  have h1 := inner_sub_affineHullProj_eq_zero hX p hx
  have h2 := horth (affineHullProj X p) (affineHullProj_mem_affineSpan hX p)
  have hself : inner ℝ (affineHullProj X p - x) (affineHullProj X p - x) = 0 := by
    have hrew : (p - x) - (p - affineHullProj X p) = affineHullProj X p - x := by abel
    calc inner ℝ (affineHullProj X p - x) (affineHullProj X p - x)
        = inner ℝ ((p - x) - (p - affineHullProj X p)) (affineHullProj X p - x) := by rw [hrew]
      _ = inner ℝ (p - x) (affineHullProj X p - x) -
            inner ℝ (p - affineHullProj X p) (affineHullProj X p - x) := inner_sub_left ..
      _ = 0 := by
          rw [h2, show affineHullProj X p - x = -(x - affineHullProj X p) by abel,
            inner_neg_right, h1, neg_zero, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- Any point `p ∈ affineSpan ℝ X` is fixed by `affineHullProj X`. -/
@[simp] theorem affineHullProj_eq_self_of_mem {X : Set E} {p : E} (hp : p ∈ affineSpan ℝ X) :
    affineHullProj X p = p :=
  (eq_affineHullProj_iff ((affineSpan_nonempty ℝ).mp ⟨p, hp⟩)).mpr ⟨hp, fun _ _ ↦ by simp⟩

/-- For nonempty `X`, `affineHullProj X p = p` if and only if `p ∈ affineSpan ℝ X`. -/
theorem affineHullProj_eq_self_iff {X : Set E} (hX : X.Nonempty) {p : E} :
    affineHullProj X p = p ↔ p ∈ affineSpan ℝ X :=
  ⟨fun h ↦ h ▸ affineHullProj_mem_affineSpan hX p, affineHullProj_eq_self_of_mem⟩

/-- Pythagorean identity for `affineHullProj` on `affineSpan ℝ X`. -/
theorem norm_sub_sq_eq_norm_sub_affineHullProj_sq_add {X : Set E} (hX : X.Nonempty) (p : E)
    {x : E} (hx : x ∈ affineSpan ℝ X) :
    ‖x - p‖ ^ 2 = ‖x - affineHullProj X p‖ ^ 2 + ‖affineHullProj X p - p‖ ^ 2 := by
  have horth : inner ℝ (x - affineHullProj X p) (affineHullProj X p - p) = 0 := by
    rw [show affineHullProj X p - p = -(p - affineHullProj X p) by abel, inner_neg_right,
      real_inner_comm, inner_sub_affineHullProj_eq_zero hX p hx, neg_zero]
  rw [show x - p = (x - affineHullProj X p) + (affineHullProj X p - p) by abel, sq, sq, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]

/-- If `S ⊆ affineSpan ℝ X` (`X` nonempty), nearest points of `S` to `p` and `affineHullProj X p`
coincide. -/
theorem isNearestPoint_iff_isNearestPoint_affineHullProj {X S : Set E} (hX : X.Nonempty)
    (hS : S ⊆ affineSpan ℝ X) {p e : E} :
    IsNearestPoint S p e ↔ IsNearestPoint S (affineHullProj X p) e := by
  refine and_congr_right fun he ↦ forall₂_congr fun y hy ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_eq_norm_sub_affineHullProj_sq_add hX p (hS he),
    norm_sub_sq_eq_norm_sub_affineHullProj_sq_add hX p (hS hy), add_le_add_iff_right]

/-- `affineHullProj` depends on `X` only through `affineSpan ℝ X`. -/
theorem affineHullProj_congr_affineSpan {X Y : Set E} (hX : X.Nonempty)
    (hspan : affineSpan ℝ X = affineSpan ℝ Y) (p : E) :
    affineHullProj X p = affineHullProj Y p := by
  have hY : Y.Nonempty := (affineSpan_nonempty ℝ).mp (hspan ▸ (affineSpan_nonempty ℝ).mpr hX)
  rw [eq_affineHullProj_iff hX]
  exact ⟨hspan ▸ affineHullProj_mem_affineSpan hY p,
    fun y hy ↦ inner_sub_affineHullProj_eq_zero hY p (hspan ▸ hy)⟩
end AffineHullProj

/-! ### Escapes along faces and affine spans -/

section Escape
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma add_scaled_mem_ball {e v : E} {ε s : ℝ} (hε : 0 < ε) (hs_pos : 0 < s)
    (hs_le : s ≤ (ε / 2) / (‖v‖ + 1)) : e + s • v ∈ Metric.ball e ε := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
  have h2 : s * (‖v‖ + 1) ≤ ε / 2 := (le_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp hs_le
  nlinarith [hs_pos, norm_nonneg v]

/-- Maximum step size in `[0, 1]` from `e` toward `affineHullProj F p` remaining inside `P`. -/
@[expose] noncomputable def escapeStep (P F : Set E) (e p : E) : ℝ :=
  sSup {t ∈ Icc (0 : ℝ) 1 | e + t • (affineHullProj F p - e) ∈ P}
theorem escapeStep_def (P F : Set E) (e p : E) :
    escapeStep P F e p = sSup {t ∈ Icc (0 : ℝ) 1 | e + t • (affineHullProj F p - e) ∈ P} := rfl

/-- An **escape** from `e` toward `p` along `F` inside `P`. -/
@[expose] def IsEscapeAlong (P F : Set E) (e p e' : E) : Prop :=
  F.Nonempty ∧ e' ≠ e ∧ ∃ t₀ ∈ Ioc (0 : ℝ) 1,
    IsGreatest {t ∈ Ioc (0 : ℝ) 1 | e + t • (affineHullProj F p - e) ∈ P} t₀ ∧
      e' = e + t₀ • (affineHullProj F p - e)
theorem isEscapeAlong_def (P F : Set E) (e p e' : E) :
    IsEscapeAlong P F e p e' = (F.Nonempty ∧ e' ≠ e ∧ ∃ t₀ ∈ Ioc (0 : ℝ) 1,
      IsGreatest {t ∈ Ioc (0 : ℝ) 1 | e + t • (affineHullProj F p - e) ∈ P} t₀ ∧
        e' = e + t₀ • (affineHullProj F p - e)) := rfl
@[simp, grind =] theorem isEscapeAlong_iff {P F : Set E} {e p e' : E} :
    IsEscapeAlong P F e p e' ↔ F.Nonempty ∧ e' ≠ e ∧ ∃ t₀ ∈ Ioc (0 : ℝ) 1,
      IsGreatest {t ∈ Ioc (0 : ℝ) 1 | e + t • (affineHullProj F p - e) ∈ P} t₀ ∧
        e' = e + t₀ • (affineHullProj F p - e) := Iff.rfl

/-- Existence of an escape from `e` toward `p` along `F` inside `P`. -/
@[expose] def HasEscapeAlong (P F : Set E) (e p : E) : Prop := ∃ e', IsEscapeAlong P F e p e'
theorem hasEscapeAlong_def (P F : Set E) (e p : E) :
    HasEscapeAlong P F e p = ∃ e', IsEscapeAlong P F e p e' := rfl
@[simp, grind =] theorem hasEscapeAlong_iff {P F : Set E} {e p : E} :
    HasEscapeAlong P F e p ↔ ∃ e', IsEscapeAlong P F e p e' := Iff.rfl
theorem IsEscapeAlong.mem {P F : Set E} {e p e' : E} (h : IsEscapeAlong P F e p e') : e' ∈ P := by
  obtain ⟨_, _, _, _, hmax, rfl⟩ := h; exact hmax.1.2
theorem IsEscapeAlong.unique {P F : Set E} {e p e₁ e₂ : E}
    (h₁ : IsEscapeAlong P F e p e₁) (h₂ : IsEscapeAlong P F e p e₂) : e₁ = e₂ := by
  obtain ⟨_, _, _, _, hmax₁, rfl⟩ := h₁; obtain ⟨_, _, _, _, hmax₂, rfl⟩ := h₂
  rw [hmax₁.unique hmax₂]

private lemma isGreatest_escapeStep {P : Set E} (hcl : IsClosed P) (F : Set E) {e : E}
    (he : e ∈ P) (p : E) :
    IsGreatest {t ∈ Icc (0 : ℝ) 1 | e + t • (affineHullProj F p - e) ∈ P} (escapeStep P F e p) := by
  let S := {t ∈ Icc (0 : ℝ) 1 | e + t • (affineHullProj F p - e) ∈ P}
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using he⟩
  have hScl : IsClosed S := isClosed_Icc.inter <|
    hcl.preimage (continuous_const.add (continuous_id.smul continuous_const))
  exact ⟨hScl.csSup_mem ⟨0, h0⟩ ⟨1, fun _ ht ↦ ht.1.2⟩, fun _ ht ↦ le_csSup ⟨1, fun _ h ↦ h.1.2⟩ ht⟩

/-- For `e ∈ P`, `escapeStep P F e p` lies in `[0, 1]`. -/
theorem escapeStep_mem_Icc {P : Set E} (F : Set E) {e : E} (he : e ∈ P) (p : E) :
    escapeStep P F e p ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ {t ∈ Icc (0 : ℝ) 1 | e + t • (affineHullProj F p - e) ∈ P} :=
    ⟨⟨le_rfl, zero_le_one⟩, by simpa using he⟩
  exact ⟨le_csSup ⟨1, fun _ h ↦ h.1.2⟩ h0, csSup_le ⟨0, h0⟩ fun _ h ↦ h.1.2⟩

/-- For closed `P` and `e ∈ P`, stepping by `escapeStep P F e p` stays in `P`. -/
theorem add_escapeStep_smul_mem {P : Set E} (hcl : IsClosed P) (F : Set E) {e : E} (he : e ∈ P)
    (p : E) : e + escapeStep P F e p • (affineHullProj F p - e) ∈ P :=
  (isGreatest_escapeStep hcl F he p).1.2

/-- Characterization of `HasEscapeAlong` on a closed set `P` by existence of a positive step. -/
theorem hasEscapeAlong_iff_exists_pos {P F : Set E} (hcl : IsClosed P) (hF : F.Nonempty)
    {e : E} (he : e ∈ P) {p : E} :
    HasEscapeAlong P F e p ↔
      affineHullProj F p ≠ e ∧ ∃ t ∈ Ioc (0 : ℝ) 1, e + t • (affineHullProj F p - e) ∈ P := by
  refine ⟨fun ⟨e', _, hne, t₀, ht₀, hmax, he'⟩ ↦ ⟨fun hπ ↦ hne (by simp [he', hπ]), t₀, ht₀,
    hmax.1.2⟩, fun ⟨hπ, t, ht, hmem⟩ ↦ ?_⟩
  have hmax := isGreatest_escapeStep hcl F he p; let t₀ := escapeStep P F e p
  have ht₀_ioc : t₀ ∈ Ioc (0 : ℝ) 1 := ⟨ht.1.trans_le (hmax.2 ⟨⟨ht.1.le, ht.2⟩, hmem⟩), hmax.1.1.2⟩
  refine ⟨e + t₀ • (affineHullProj F p - e), hF, fun heq ↦ ?_, t₀, ht₀_ioc,
    ⟨⟨ht₀_ioc, hmax.1.2⟩, fun s hs ↦ hmax.2 ⟨⟨hs.1.1.le, hs.1.2⟩, hs.2⟩⟩, rfl⟩
  have hzero : t₀ • (affineHullProj F p - e) = 0 := by
    simpa [add_sub_cancel_left] using congrArg (· - e) heq
  exact (smul_eq_zero.mp hzero).elim ht₀_ioc.1.ne' (fun h ↦ hπ (sub_eq_zero.mp h))

/-- Every escape from `e ∈ F` toward `p` along `F` strictly decreases the distance to `p`. -/
theorem IsEscapeAlong.norm_sub_lt {P F : Set E} {e p e' : E} (hesc : IsEscapeAlong P F e p e')
    (heF : e ∈ F) : ‖e' - p‖ < ‖e - p‖ := by
  obtain ⟨hF, hne, t₀, ht₀, _, rfl⟩ := hesc; set π := affineHullProj F p
  have heA : e ∈ affineSpan ℝ F := subset_affineSpan ℝ F heF
  have he'A : e + t₀ • (π - e) ∈ affineSpan ℝ F := by
    simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] using
      AffineMap.lineMap_mem t₀ heA (affineHullProj_mem_affineSpan hF p)
  have hpos : 0 < ‖e - π‖ := norm_sub_pos_iff.mpr fun h ↦ hne (by simp [h])
  have hlt_π : ‖e + t₀ • (π - e) - π‖ < ‖e - π‖ := by
    rw [show e + t₀ • (π - e) - π = (1 - t₀) • (e - π) by module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ht₀.2)]
    exact mul_lt_of_lt_one_left hpos (sub_lt_self 1 ht₀.1)
  have hsq : ‖e + t₀ • (π - e) - p‖ ^ 2 < ‖e - p‖ ^ 2 := by
    rw [norm_sub_sq_eq_norm_sub_affineHullProj_sq_add hF p he'A,
      norm_sub_sq_eq_norm_sub_affineHullProj_sq_add hF p heA]
    nlinarith [(sq_lt_sq₀ (norm_nonneg _) hpos.le).mpr hlt_π]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- For a face `F` of a convex polyhedron `P` with `e ∈ F`, ray points toward `affineHullProj F p`
lie in `P` iff they lie in `F`. -/
theorem add_smul_affineHullProj_mem_iff_of_isFace {P F : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    (hF : IsFace P F) {e : E} (heF : e ∈ F) (p : E) (t : ℝ) :
    e + t • (affineHullProj F p - e) ∈ P ↔ e + t • (affineHullProj F p - e) ∈ F := by
  have hFne : F.Nonempty := ⟨e, heF⟩
  have hmemA : e + t • (affineHullProj F p - e) ∈ affineSpan ℝ F := by
    simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] using
      AffineMap.lineMap_mem t (subset_affineSpan ℝ F heF) (affineHullProj_mem_affineSpan hFne p)
  refine ⟨fun hxP ↦ ?_, fun hxF ↦ (isFace_iff.mp hF).subset hxF⟩
  have hxInter : e + t • (affineHullProj F p - e) ∈ P ∩ (affineSpan ℝ F : Set E) := ⟨hxP, hmemA⟩
  rwa [hP.inter_affineSpan_eq_of_isFace hF hFne] at hxInter

/-- Face-invariance of `IsEscapeAlong` for faces of a convex polyhedron. -/
theorem isEscapeAlong_iff_self_of_isFace {P F : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    (hF : IsFace P F) {e : E} (heF : e ∈ F) {p e' : E} :
    IsEscapeAlong P F e p e' ↔ IsEscapeAlong F F e p e' := by
  have heq : {t ∈ Ioc (0 : ℝ) 1 | e + t • (affineHullProj F p - e) ∈ P} =
      {t ∈ Ioc (0 : ℝ) 1 | e + t • (affineHullProj F p - e) ∈ F} := by
    ext t; exact and_congr_right fun _ ↦ add_smul_affineHullProj_mem_iff_of_isFace hP hF heF p t
  simp only [isEscapeAlong_iff, heq]

/-- Face-invariance of `HasEscapeAlong` for faces of a convex polyhedron. -/
theorem hasEscapeAlong_iff_self_of_isFace {P F : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    (hF : IsFace P F) {e : E} (heF : e ∈ F) {p : E} :
    HasEscapeAlong P F e p ↔ HasEscapeAlong F F e p :=
  exists_congr fun _ ↦ isEscapeAlong_iff_self_of_isFace hP hF heF

/-- On `e ∈ intrinsicInterior ℝ K` (`K ⊆ P`, `P` closed), an escape along `K` exists iff
`affineHullProj K p ≠ e`. -/
theorem hasEscapeAlong_iff_ne_of_mem_intrinsicInterior {P K : Set E} (hcl : IsClosed P)
    (hKP : K ⊆ P) {e : E} (he : e ∈ intrinsicInterior ℝ K) {p : E} :
    HasEscapeAlong P K e p ↔ affineHullProj K p ≠ e := by
  have heK : e ∈ K := intrinsicInterior_subset he; have hKne : K.Nonempty := ⟨e, heK⟩
  rw [hasEscapeAlong_iff_exists_pos hcl hKne (hKP heK)]
  refine ⟨And.left, fun hne ↦ ⟨hne, ?_⟩⟩
  have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior he
    (AffineSubspace.vsub_mem_direction (affineHullProj_mem_affineSpan hKne p)
      (subset_affineSpan ℝ K heK))
  obtain ⟨t, hmemK, ht⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  exact ⟨t, ht, hKP hmemK⟩

/-- Negated form of `hasEscapeAlong_iff_ne_of_mem_intrinsicInterior`. -/
theorem not_hasEscapeAlong_iff_eq_of_mem_intrinsicInterior {P K : Set E} (hcl : IsClosed P)
    (hKP : K ⊆ P) {e : E} (he : e ∈ intrinsicInterior ℝ K) {p : E} :
    ¬ HasEscapeAlong P K e p ↔ affineHullProj K p = e := by
  rw [hasEscapeAlong_iff_ne_of_mem_intrinsicInterior hcl hKP he, not_ne_iff]
end Escape

/-! ### $p$-visibility, $p$-visible paths, and distance monotonicity -/

section VisibilityBasic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `e` is **$p$-visible** relative to `P` if `openSegment ℝ e p` is disjoint from `P`. -/
@[expose] def IsVisibleFrom (P : Set E) (p e : E) : Prop := Disjoint P (openSegment ℝ e p)
theorem isVisibleFrom_def (P : Set E) (p e : E) :
    IsVisibleFrom P p e = Disjoint P (openSegment ℝ e p) := rfl
@[simp, grind =] theorem isVisibleFrom_iff {P : Set E} {p e : E} :
    IsVisibleFrom P p e ↔ ∀ y ∈ openSegment ℝ e p, y ∉ P := Set.disjoint_right

/-- Point `(1 - t) • x + t • ν` along the chord from `x` to `ν`. -/
@[expose] def chordPoint (x ν : E) (t : ℝ) : E := (1 - t) • x + t • ν
theorem chordPoint_def (x ν : E) (t : ℝ) : chordPoint x ν t = (1 - t) • x + t • ν := rfl
@[simp, grind =] theorem chordPoint_zero (x ν : E) : chordPoint x ν 0 = x := by simp [chordPoint]
@[simp, grind =] theorem chordPoint_one (x ν : E) : chordPoint x ν 1 = ν := by simp [chordPoint]

/-- Maximum parameter `s ∈ [0, 1]` along the segment from `chordPoint x ν t` toward `p` in `P`. -/
noncomputable def visiblePathParam (P : Set E) (p x ν : E) (t : ℝ) : ℝ :=
  sSup {s ∈ Icc (0 : ℝ) 1 | (1 - s) • chordPoint x ν t + s • p ∈ P}
theorem visiblePathParam_def (P : Set E) (p x ν : E) (t : ℝ) :
    visiblePathParam P p x ν t =
      sSup {s ∈ Icc (0 : ℝ) 1 | (1 - s) • chordPoint x ν t + s • p ∈ P} := by rfl

/-- The **$p$-visible path** $\rho_{x, \nu}(t)$ from `x` to `ν` along `P`. -/
noncomputable def visiblePath (P : Set E) (p x ν : E) (t : ℝ) : E :=
  (1 - visiblePathParam P p x ν t) • chordPoint x ν t + visiblePathParam P p x ν t • p
theorem visiblePath_def (P : Set E) (p x ν : E) (t : ℝ) :
    visiblePath P p x ν t =
      (1 - visiblePathParam P p x ν t) • chordPoint x ν t + visiblePathParam P p x ν t • p := by
  rfl

/-- When `p ∉ affineSpan ℝ P` (`P` convex), the $p$-visible path collapses to `chordPoint x ν`. -/
theorem visiblePath_eq_chordPoint_of_notMem_affineSpan {P : Set E} (hconv : Convex ℝ P)
    {p x ν : E} (hp : p ∉ affineSpan ℝ P) (hx : x ∈ P) (hν : ν ∈ P) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : visiblePath P p x ν t = chordPoint x ν t := by
  have hcP : chordPoint x ν t ∈ P := hconv hx hν (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hS : {s ∈ Icc (0 : ℝ) 1 | (1 - s) • chordPoint x ν t + s • p ∈ P} = {0} := by
    refine Subset.antisymm (fun s ⟨_, hsP⟩ ↦ mem_singleton_iff.mpr (by_contra fun hs0 ↦ hp ?_))
      (singleton_subset_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, by simpa using hcP⟩)
    have hp_eq : AffineMap.lineMap (chordPoint x ν t) ((1 - s) • chordPoint x ν t + s • p) s⁻¹ =
        p := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      calc s⁻¹ • ((1 - s) • chordPoint x ν t + s • p - chordPoint x ν t) + chordPoint x ν t
          = s⁻¹ • (s • (p - chordPoint x ν t)) + chordPoint x ν t := by congr 1; module
        _ = p := by rw [inv_smul_smul₀ hs0, sub_add_cancel]
    exact hp_eq ▸ AffineMap.lineMap_mem s⁻¹ (subset_affineSpan ℝ P hcP) (subset_affineSpan ℝ P hsP)
  have hparam : visiblePathParam P p x ν t = 0 := by rw [visiblePathParam_def, hS, csSup_singleton]
  simp [visiblePath_def, hparam]
end VisibilityBasic

section VisibilityFacet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For closed `P`, `p ∈ affineSpan ℝ P \ P`, and `e ∈ P`, `e` is $p$-visible iff there is no
escape from `e` toward `p` along `P` itself. -/
theorem isVisibleFrom_iff_not_hasEscapeAlong {P : Set E} (hcl : IsClosed P)
    {p e : E} (hp : p ∈ (affineSpan ℝ P : Set E) \ P) (he : e ∈ P) :
    IsVisibleFrom P p e ↔ ¬ HasEscapeAlong P P e p := by
  rw [hasEscapeAlong_iff_exists_pos hcl ⟨e, he⟩ he, affineHullProj_eq_self_of_mem hp.1,
    isVisibleFrom_iff]
  refine ⟨fun hvis ⟨_, t, ht, hmem⟩ ↦ ?_, fun hno y ⟨a, b, ha, hb, hab, hy_eq⟩ hyP ↦
      hno ⟨fun h ↦ hp.2 (h ▸ he), b, ⟨hb, by linarith⟩, by
        rw [← hy_eq] at hyP; convert hyP using 1; rw [show a = 1 - b by linarith]; module⟩⟩
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 ↦ hp.2 (by simpa [h1] using hmem)
  exact hvis (e + t • (p - e)) ⟨1 - t, t, sub_pos.mpr ht_lt1, ht.1, sub_add_cancel 1 t, by module⟩
    hmem

/-- If `P` is a convex polyhedron, `p ∈ affineSpan ℝ P \ P`, and `e ∈ P` is $p$-visible, then `e`
belongs to some facet of `P`. -/
theorem exists_isFacet_of_isVisibleFrom_of_mem_affineSpan {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) {p e : E} (hp : p ∈ (affineSpan ℝ P : Set E) \ P)
    (he : e ∈ P) (hvis : IsVisibleFrom P p e) : ∃ H, IsFacet P H ∧ e ∈ H := by
  have hnot_int : e ∉ intrinsicInterior ℝ P := fun heint ↦ by
    have hv : p - e ∈ (affineSpan ℝ P).direction :=
      AffineSubspace.vsub_mem_direction hp.1 (subset_affineSpan ℝ P he)
    have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior heint hv
    obtain ⟨t, hmemP, ht⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
    exact isVisibleFrom_iff.mp hvis (e + t • (p - e))
      ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩ hmemP
  obtain ⟨H, hH, hsub⟩ := hP.exists_isFacet_superset (hP.isFace_minimalFace he)
    (minimalFace_nonempty P e) (fun hMP ↦ hnot_int (hMP ▸ hP.mem_intrinsicInterior_minimalFace he))
  exact ⟨H, hH, hsub (mem_minimalFace P e)⟩

/-- In a full-dimensional convex polyhedron (`(interior P).Nonempty`), every $p$-visible point
`e ∈ P` (`p ∉ P`) belongs to some facet of `P`. -/
theorem exists_isFacet_of_isVisibleFrom {P : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    (hint : (interior P).Nonempty) {p e : E} (hp : p ∉ P) (he : e ∈ P)
    (hvis : IsVisibleFrom P p e) : ∃ H, IsFacet P H ∧ e ∈ H := by
  obtain ⟨x₀, hx₀⟩ := hint; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let s : ℝ := (r / 2) / (‖p - x₀‖ + 1)
  have hs_pos : 0 < s := div_pos (half_pos hr) (by positivity)
  have hp_eq : AffineMap.lineMap x₀ (x₀ + s • (p - x₀)) s⁻¹ = p := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left,
      inv_smul_smul₀ hs_pos.ne', sub_add_cancel]
  exact exists_isFacet_of_isVisibleFrom_of_mem_affineSpan hP
    ⟨hp_eq ▸ AffineMap.lineMap_mem s⁻¹ (subset_affineSpan ℝ P (interior_subset hx₀))
      (subset_affineSpan ℝ P (interior_subset (hball (add_scaled_mem_ball hr hs_pos le_rfl)))), hp⟩
    he hvis
end VisibilityFacet

section VisibleDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Distance $\delta_{x, \nu}(t) = \|\rho_{x, \nu}(t) - p\|$ from the $p$-visible path to `p`. -/
noncomputable def visibleDist (P : Set E) (p x ν : E) (t : ℝ) : ℝ :=
  ‖visiblePath P p x ν t - p‖
theorem visibleDist_def (P : Set E) (p x ν : E) (t : ℝ) :
    visibleDist P p x ν t = ‖visiblePath P p x ν t - p‖ := by rfl

private lemma visibleRayScale_spec {P : Set E} (hcl : IsClosed P) (hconv : Convex ℝ P)
    {p x ν : E} (hp : p ∉ P) (hx : x ∈ P) (hν : ν ∈ P) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let lam := 1 - visiblePathParam P p x ν t
    lam ∈ Ioc (0 : ℝ) 1 ∧ p + lam • (chordPoint x ν t - p) ∈ P ∧
      ∀ r ∈ Icc (0 : ℝ) 1, p + r • (chordPoint x ν t - p) ∈ P → lam ≤ r := by
  let S := {s ∈ Icc (0 : ℝ) 1 | (1 - s) • chordPoint x ν t + s • p ∈ P}
  have hc : chordPoint x ν t ∈ P := hconv hx hν (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using hc⟩
  have hScl : IsClosed S := isClosed_Icc.inter <| hcl.preimage <|
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hmax : IsGreatest S (visiblePathParam P p x ν t) :=
    ⟨hScl.csSup_mem ⟨0, h0⟩ ⟨1, fun _ hs ↦ hs.1.2⟩, fun _ hs ↦ le_csSup ⟨1, fun _ h ↦ h.1.2⟩ hs⟩
  have hs₀_lt1 : visiblePathParam P p x ν t < 1 :=
    lt_of_le_of_ne hmax.1.1.2 fun h1 ↦ hp (by simpa [h1] using hmax.1.2)
  refine ⟨⟨sub_pos.mpr hs₀_lt1, sub_le_self 1 hmax.1.1.1⟩, by convert hmax.1.2 using 1; module,
    fun r hr hrmem ↦ ?_⟩
  have hle := hmax.2 ⟨⟨sub_nonneg.mpr hr.2, sub_le_self 1 hr.1⟩,
    by convert hrmem using 1; module⟩
  linarith

private lemma rayScale_convex_step {P : Set E} (hconv : Convex ℝ P)
    {p u v w : E} {lam α β : ℝ} (hlam_pos : 0 < lam) (hlam_le1 : lam ≤ 1)
    (hα_nn : 0 ≤ α) (hβ_pos : 0 < β) (hαβ : α + β = 1)
    (huP : p + lam • u ∈ P) (hvP : p + v ∈ P) (hw_eq : w = α • u + β • v) :
    let μ := α / lam + β
    1 ≤ μ ∧ p + μ⁻¹ • w ∈ P ∧ μ⁻¹ • w = (1 - β / μ) • (lam • u) + (β / μ) • v := by
  set μ := α / lam + β
  have hμ_ge1 : 1 ≤ μ := by have := le_div_self hα_nn hlam_pos hlam_le1; dsimp [μ]; linarith
  have hμ_pos : 0 < μ := zero_lt_one.trans_le hμ_ge1
  set θ := β / μ
  have hθ_le1 : θ ≤ 1 := div_le_one_of_le₀
    (by dsimp [μ]; linarith [div_nonneg hα_nn hlam_pos.le]) hμ_pos.le
  have h1θ : 1 - θ = α / (lam * μ) := by
    have : lam ≠ 0 := hlam_pos.ne'; have : μ ≠ 0 := hμ_pos.ne'; dsimp [θ, μ]; field_simp; ring
  have hvec : μ⁻¹ • w = (1 - θ) • (lam • u) + θ • v := by
    rw [hw_eq, h1θ, smul_add, smul_smul, smul_smul, smul_smul]
    have hc1 : μ⁻¹ * α = α / (lam * μ) * lam := by
      have : lam ≠ 0 := hlam_pos.ne'; have : μ ≠ 0 := hμ_pos.ne'; field_simp
    rw [hc1, show μ⁻¹ * β = θ by dsimp [θ]; rw [div_eq_inv_mul]]
  have hpt : p + μ⁻¹ • w ∈ P := by
    rw [show p + μ⁻¹ • w = (1 - θ) • (p + lam • u) + θ • (p + v) by rw [hvec]; module]
    exact hconv huP hvP (sub_nonneg.mpr hθ_le1) (div_pos hβ_pos hμ_pos).le (sub_add_cancel 1 θ)
  exact ⟨hμ_ge1, hpt, hvec⟩

private lemma rayScale_diff_le_beta {lam₁ lam₂ α β : ℝ} (h1 : lam₁ ∈ Ioc (0 : ℝ) 1)
    (h2_le : lam₂ ≤ 1) (hα_nn : 0 ≤ α) (hβ_pos : 0 < β) (hαβ : α + β = 1)
    (hle : lam₂ ≤ (α / lam₁ + β)⁻¹) : lam₂ - lam₁ ≤ β := by
  have hμ_eq : α / lam₁ + β = (α + β * lam₁) / lam₁ := by
    have : lam₁ ≠ 0 := h1.1.ne'; field_simp
  have hden_pos : 0 < α + β * lam₁ := by nlinarith [h1.1]
  rw [hμ_eq, inv_div] at hle
  have hmul : lam₂ * (α + β * lam₁) ≤ lam₁ := (le_div_iff₀ hden_pos).mp hle
  have hdiff : lam₂ - lam₁ ≤ β * lam₂ * (1 - lam₁) := by
    rw [show α = 1 - β by linarith] at hmul; linarith
  have hprod : β * lam₂ * (1 - lam₁) ≤ β := by
    have : lam₂ * (1 - lam₁) ≤ 1 := by nlinarith [h1.1, h1.2, h2_le]
    nlinarith
  exact hdiff.trans hprod

private lemma chord_split_right (x ν p : E) {t₁ t₂ : ℝ} (ht₁ : t₁ < 1) :
    chordPoint x ν t₂ - p =
      ((1 - t₂) / (1 - t₁)) • (chordPoint x ν t₁ - p) + ((t₂ - t₁) / (1 - t₁)) • (ν - p) := by
  have hne : 1 - t₁ ≠ 0 := (sub_pos.mpr ht₁).ne'
  simp only [chordPoint_def]
  have h1 : (1 - t₂) / (1 - t₁) * (1 - t₁) = 1 - t₂ := div_mul_cancel₀ _ hne
  have h2 : (1 - t₂) / (1 - t₁) * t₁ + (t₂ - t₁) / (1 - t₁) = t₂ := by field_simp; ring
  have h3 : (1 - t₂) / (1 - t₁) + (t₂ - t₁) / (1 - t₁) = 1 := by field_simp; ring
  calc (1 - t₂) • x + t₂ • ν - p
      = ((1 - t₂) / (1 - t₁) * (1 - t₁)) • x + ((1 - t₂) / (1 - t₁) * t₁ + (t₂ - t₁) / (1 - t₁)) • ν
          - ((1 - t₂) / (1 - t₁) + (t₂ - t₁) / (1 - t₁)) • p := by rw [h1, h2, h3, one_smul]
    _ = ((1 - t₂) / (1 - t₁)) • ((1 - t₁) • x + t₁ • ν - p) + ((t₂ - t₁) / (1 - t₁)) • (ν - p) := by
        module

private lemma chord_split_left (x ν p : E) {t₁ t₂ : ℝ} (ht₂ : 0 < t₂) :
    chordPoint x ν t₁ - p =
      (t₁ / t₂) • (chordPoint x ν t₂ - p) + ((t₂ - t₁) / t₂) • (x - p) := by
  have hne : t₂ ≠ 0 := ht₂.ne'
  simp only [chordPoint_def]
  have h1 : t₁ / t₂ * (1 - t₂) + (t₂ - t₁) / t₂ = 1 - t₁ := by field_simp; ring
  have h2 : t₁ / t₂ * t₂ = t₁ := div_mul_cancel₀ _ hne
  have h3 : t₁ / t₂ + (t₂ - t₁) / t₂ = 1 := by field_simp; ring
  calc (1 - t₁) • x + t₁ • ν - p
      = (t₁ / t₂ * (1 - t₂) + (t₂ - t₁) / t₂) • x + (t₁ / t₂ * t₂) • ν
          - (t₁ / t₂ + (t₂ - t₁) / t₂) • p := by rw [h1, h2, h3, one_smul]
    _ = (t₁ / t₂) • ((1 - t₂) • x + t₂ • ν - p) + ((t₂ - t₁) / t₂) • (x - p) := by module

/-- Strict antitonicity of the $p$-visible distance function `visibleDist P p x ν` on `[0, 1]`. -/
theorem strictAntiOn_visibleDist {P : Set E} (hcl : IsClosed P) (hconv : Convex ℝ P)
    {p x ν : E} (hp : p ∉ P) (hν : IsNearestPoint P p ν) (hx : x ∈ P) (hne : x ≠ ν)
    (hvis : IsVisibleFrom P p x) : StrictAntiOn (visibleDist P p x ν) (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  let q : ℝ → E := fun t ↦ chordPoint x ν t - p
  obtain ⟨hlam₁_ioc, hmem₁, _⟩ := visibleRayScale_spec hcl hconv hp hx hν.1 ht₁
  obtain ⟨hlam₂_ioc, _, hmin₂⟩ := visibleRayScale_spec hcl hconv hp hx hν.1 ht₂
  set lam₁ := 1 - visiblePathParam P p x ν t₁; set lam₂ := 1 - visiblePathParam P p x ν t₂
  set z₁ := lam₁ • q t₁; have ht₁_lt1 : t₁ < 1 := hlt.trans_le ht₂.2
  have hz₁_ne_ν₀ : z₁ ≠ ν - p := fun heq ↦ by
    have hden_pos : 0 < 1 - lam₁ * t₁ := by nlinarith [hlam₁_ioc.1, hlam₁_ioc.2, ht₁.1, ht₁_lt1]
    let γ : ℝ := (lam₁ * (1 - t₁)) / (1 - lam₁ * t₁)
    have hrel : (lam₁ * (1 - t₁)) • (x - p) = (1 - lam₁ * t₁) • (ν - p) := by
      have h1 : lam₁ • ((1 - t₁) • (x - p) + t₁ • (ν - p)) = ν - p := by
        simpa [z₁, q, chordPoint_def, show (1 - t₁) • x + t₁ • ν - p =
          (1 - t₁) • (x - p) + t₁ • (ν - p) by module] using heq
      calc (lam₁ * (1 - t₁)) • (x - p)
          = lam₁ • ((1 - t₁) • (x - p) + t₁ • (ν - p)) - (lam₁ * t₁) • (ν - p) := by module
        _ = (1 - lam₁ * t₁) • (ν - p) := by rw [h1]; module
    have hν₀_eq : ν - p = γ • (x - p) := by
      dsimp [γ]; rw [div_eq_inv_mul, mul_smul, hrel, inv_smul_smul₀ hden_pos.ne']
    rcases eq_or_lt_of_le hlam₁_ioc.2 with hlam1 | hlam_lt1
    · have hγ1 : γ = 1 := by
        dsimp [γ]; rw [hlam1, one_mul, one_mul, div_self (sub_pos.mpr ht₁_lt1).ne']
      rw [hγ1, one_smul] at hν₀_eq; exact hne (sub_left_inj.mp hν₀_eq.symm)
    · refine isVisibleFrom_iff.mp hvis ν ⟨γ, 1 - γ,
        div_pos (mul_pos hlam₁_ioc.1 (sub_pos.mpr ht₁_lt1)) hden_pos,
        sub_pos.mpr (by dsimp [γ]; rw [div_lt_one hden_pos]; linarith), add_sub_cancel γ 1, ?_⟩ hν.1
      calc γ • x + (1 - γ) • p = p + γ • (x - p) := by module
        _ = ν := by rw [← hν₀_eq, add_sub_cancel]
  have h1t₁_pos : 0 < 1 - t₁ := sub_pos.mpr ht₁_lt1
  let α := (1 - t₂) / (1 - t₁); let β := (t₂ - t₁) / (1 - t₁)
  have hα_nn : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht₂.2) h1t₁_pos.le
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hlt) h1t₁_pos
  have hαβ : α + β = 1 := by dsimp [α, β]; field_simp; ring
  obtain ⟨hμ_ge1, hpw_mem, hw_vec⟩ := rayScale_convex_step hconv hlam₁_ioc.1 hlam₁_ioc.2
    hα_nn hβ_pos hαβ hmem₁ (by simpa using hν.1) (chord_split_right x ν p ht₁_lt1)
  set μ := α / lam₁ + β; have hμ_pos : 0 < μ := zero_lt_one.trans_le hμ_ge1
  set θ := β / μ; have hθ_pos : 0 < θ := div_pos hβ_pos hμ_pos
  have hθ_le1 : θ ≤ 1 := div_le_one_of_le₀
    (by dsimp [μ]; linarith [div_nonneg hα_nn hlam₁_ioc.1.le]) hμ_pos.le
  have hlam₂_le : lam₂ ≤ μ⁻¹ :=
    hmin₂ μ⁻¹ ⟨inv_nonneg.mpr hμ_pos.le, inv_le_one_of_one_le₀ hμ_ge1⟩ hpw_mem
  have hv_path (t : ℝ) : visiblePath P p x ν t - p = (1 - visiblePathParam P p x ν t) • q t := by
    simp only [visiblePath_def, q]; module
  have hnorm_le : ‖lam₂ • q t₂‖ ≤ ‖μ⁻¹ • q t₂‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hlam₂_ioc.1.le,
      Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le)]
    exact mul_le_mul_of_nonneg_right hlam₂_le (norm_nonneg _)
  have hinner_ge : 0 ≤ inner ℝ (ν - p) (z₁ - (ν - p)) := by
    have hi := ((isNearestPoint_iff_inner_le_zero hconv).mp hν).2 (p + z₁) hmem₁
    rw [show (p + z₁) - ν = z₁ - (ν - p) by abel, show p - ν = -(ν - p) by abel,
      inner_neg_right, real_inner_comm] at hi; linarith
  have hw_lt : ‖μ⁻¹ • q t₂‖ < ‖z₁‖ := by
    set d := z₁ - (ν - p)
    have hd_pos : 0 < ‖d‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hz₁_ne_ν₀) 2
    have hsq_lt : ‖μ⁻¹ • q t₂‖ ^ 2 < ‖z₁‖ ^ 2 := by
      rw [show μ⁻¹ • q t₂ = (ν - p) + (1 - θ) • d by rw [hw_vec]; dsimp [d]; module,
        show z₁ = (ν - p) + d by dsimp [d]; abel, norm_add_sq_real, norm_add_sq_real, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hθ_le1), mul_pow, inner_smul_right]
      have : (1 - θ) ^ 2 < 1 := by nlinarith
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt
  rw [visibleDist_def, visibleDist_def, hv_path t₂, hv_path t₁]; exact hnorm_le.trans_lt hw_lt

private lemma continuousOn_visiblePathParam {P : Set E} (hcl : IsClosed P) (hconv : Convex ℝ P)
    {p x ν : E} (hp : p ∉ P) (hν : IsNearestPoint P p ν) (hx : x ∈ P)
    (hvis : IsVisibleFrom P p x) : ContinuousOn (visiblePathParam P p x ν) (Icc 0 1) := by
  let q : ℝ → E := fun t ↦ chordPoint x ν t - p
  have hq_cont : Continuous q := by
    rw [show q = fun t ↦ (1 - t) • (x - p) + t • (ν - p) from
      funext fun t ↦ by simp only [q, chordPoint_def]; module]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let lam : ℝ → ℝ := fun t ↦ 1 - visiblePathParam P p x ν t
  suffices hlam_cont : ContinuousOn lam (Icc 0 1) by
    rw [show visiblePathParam P p x ν = fun t ↦ 1 - lam t from
      funext fun t ↦ (sub_sub_cancel (1 : ℝ) (visiblePathParam P p x ν t)).symm]
    exact continuousOn_const.sub hlam_cont
  have hlam0 : lam 0 = 1 := by
    obtain ⟨h0_ioc, h0_mem, _⟩ := visibleRayScale_spec hcl hconv hp hx hν.1 ⟨le_rfl, zero_le_one⟩
    by_contra hne1
    exact isVisibleFrom_iff.mp hvis (p + lam 0 • q 0)
      ⟨lam 0, 1 - lam 0, h0_ioc.1, sub_pos.mpr (lt_of_le_of_ne h0_ioc.2 hne1),
        add_sub_cancel _ 1, by simp only [q, chordPoint_zero]; module⟩ h0_mem
  have hlam1 : lam 1 = 1 := by
    obtain ⟨h1_ioc, h1_mem, _⟩ := visibleRayScale_spec hcl hconv hp hx hν.1 ⟨zero_le_one, le_rfl⟩
    have hle := hν.norm_sub_le h1_mem
    have hnorm : ‖(p + lam 1 • (chordPoint x ν 1 - p)) - p‖ = lam 1 * ‖ν - p‖ := by
      rw [add_sub_cancel_left, chordPoint_one, norm_smul, Real.norm_of_nonneg h1_ioc.1.le]
    have hνp_pos : 0 < ‖ν - p‖ := norm_sub_pos_iff.mpr fun h ↦ hp (h ▸ hν.1)
    have hle' : ‖ν - p‖ ≤ lam 1 * ‖ν - p‖ := by rwa [hnorm] at hle
    nlinarith [h1_ioc.2]
  have hub_right {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
      (hlt : t₁ < t₂) : lam t₂ - lam t₁ ≤ (t₂ - t₁) / (1 - t₁) := by
    obtain ⟨h1, hmem₁, _⟩ := visibleRayScale_spec hcl hconv hp hx hν.1 ht₁
    obtain ⟨h2, _, hmin₂⟩ := visibleRayScale_spec hcl hconv hp hx hν.1 ht₂
    have h1t₁ : 0 < 1 - t₁ := sub_pos.mpr (hlt.trans_le ht₂.2)
    have hα_nn : 0 ≤ (1 - t₂) / (1 - t₁) := div_nonneg (sub_nonneg.mpr ht₂.2) h1t₁.le
    have hβ_pos : 0 < (t₂ - t₁) / (1 - t₁) := div_pos (sub_pos.mpr hlt) h1t₁
    have hαβ : (1 - t₂) / (1 - t₁) + (t₂ - t₁) / (1 - t₁) = 1 := by field_simp; ring
    obtain ⟨hμ, hmem_w, _⟩ := rayScale_convex_step hconv h1.1 h1.2 hα_nn hβ_pos hαβ
      hmem₁ (by simpa using hν.1) (chord_split_right x ν p (hlt.trans_le ht₂.2))
    exact rayScale_diff_le_beta h1 h2.2 hα_nn hβ_pos hαβ
      (hmin₂ _ ⟨inv_nonneg.mpr (zero_lt_one.trans_le hμ).le, inv_le_one_of_one_le₀ hμ⟩ hmem_w)
  have hub_left {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
      (hlt : t₁ < t₂) : lam t₁ - lam t₂ ≤ (t₂ - t₁) / t₂ := by
    obtain ⟨h1, _, hmin₁⟩ := visibleRayScale_spec hcl hconv hp hx hν.1 ht₁
    obtain ⟨h2, hmem₂, _⟩ := visibleRayScale_spec hcl hconv hp hx hν.1 ht₂
    have ht₂_pos : 0 < t₂ := ht₁.1.trans_lt hlt
    have hα_nn : 0 ≤ t₁ / t₂ := div_nonneg ht₁.1 ht₂_pos.le
    have hβ_pos : 0 < (t₂ - t₁) / t₂ := div_pos (sub_pos.mpr hlt) ht₂_pos
    have hαβ : t₁ / t₂ + (t₂ - t₁) / t₂ = 1 := by field_simp; ring
    obtain ⟨hμ, hmem_w, _⟩ := rayScale_convex_step hconv h2.1 h2.2 hα_nn hβ_pos hαβ
      hmem₂ (by simpa using hx) (chord_split_left x ν p ht₂_pos)
    exact rayScale_diff_le_beta h2 h1.2 hα_nn hβ_pos hαβ
      (hmin₁ _ ⟨inv_nonneg.mpr (zero_lt_one.trans_le hμ).le, inv_le_one_of_one_le₀ hμ⟩ hmem_w)
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨hlam₀_ioc, _, hmin₀⟩ := visibleRayScale_spec hcl hconv hp hx hν.1 ht₀
  have hlsc : ∃ δ₁ > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < δ₁ → lam t₀ - ε < lam t := by
    let c := lam t₀ - ε / 2
    by_cases hc : c < 0
    · exact ⟨1, zero_lt_one, fun t ht _ ↦ by
        have hpos : 0 < lam t := (visibleRayScale_spec hcl hconv hp hx hν.1 ht).1.1
        dsimp [c] at hc; linarith⟩
    · push Not at hc; let φ : ℝ × ℝ → E := fun tr ↦ p + tr.2 • q tr.1
      have hUopen : IsOpen (φ ⁻¹' Pᶜ) := hcl.isOpen_compl.preimage
        (continuous_const.add (continuous_snd.smul (hq_cont.comp continuous_fst)))
      have hsub : ({t₀} : Set ℝ) ×ˢ Icc (0 : ℝ) c ⊆ φ ⁻¹' Pᶜ := by
        rintro ⟨t, r⟩ ⟨ht_eq, hr⟩ hmemP
        have hle := hmin₀ r ⟨hr.1, hr.2.trans (by dsimp [c]; linarith [hlam₀_ioc.2])⟩
          (by rw [← mem_singleton_iff.mp ht_eq]; exact hmemP)
        dsimp [c] at hr; linarith [hr.2]
      obtain ⟨V, _, hVopen, _, ht₀V, hKc, hVW⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_Icc hUopen hsub
      obtain ⟨δ₁, hδ₁, hballV⟩ := Metric.isOpen_iff.mp hVopen t₀ (ht₀V (mem_singleton t₀))
      refine ⟨δ₁, hδ₁, fun t ht hdist ↦ ?_⟩
      obtain ⟨hlam_t_ioc, hmem_t, _⟩ := visibleRayScale_spec hcl hconv hp hx hν.1 ht
      have hnot_le : ¬ lam t ≤ c := fun hle ↦
        hVW (mk_mem_prod (hballV (by rwa [Metric.mem_ball, Real.dist_eq]))
          (hKc ⟨hlam_t_ioc.1.le, hle⟩)) (by simpa [φ, q, lam] using hmem_t)
      dsimp [c] at hnot_le; linarith
  have husc : ∃ δ₂ > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < δ₂ → lam t < lam t₀ + ε := by
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
    · exact ⟨1, zero_lt_one, fun t ht _ ↦ by
        have hle1 : lam t ≤ 1 := (visibleRayScale_spec hcl hconv hp hx hν.1 ht).1.2; linarith⟩
    · rcases eq_or_lt_of_le ht₀.2 with rfl | ht₀_lt1
      · exact ⟨1, zero_lt_one, fun t ht _ ↦ by
          have hle1 : lam t ≤ 1 := (visibleRayScale_spec hcl hconv hp hx hν.1 ht).1.2; linarith⟩
      · refine ⟨ε * min t₀ (1 - t₀), mul_pos hε (lt_min ht₀_pos (sub_pos.mpr ht₀_lt1)),
          fun t ht hdist ↦ ?_⟩
        rcases lt_trichotomy t t₀ with hlt | rfl | hgt
        · have hb := hub_left ht ht₀ hlt
          have hdiv : (t₀ - t) / t₀ < ε := (div_lt_iff₀ ht₀_pos).mpr <| by
            have : t₀ - t = |t - t₀| := by rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
            nlinarith [min_le_left t₀ (1 - t₀)]
          linarith
        · linarith
        · have hb := hub_right ht₀ ht hgt
          have hdiv : (t - t₀) / (1 - t₀) < ε := (div_lt_iff₀ (sub_pos.mpr ht₀_lt1)).mpr <| by
            have : t - t₀ = |t - t₀| := (abs_of_pos (sub_pos.mpr hgt)).symm
            nlinarith [min_le_right t₀ (1 - t₀)]
          linarith
  obtain ⟨δ₁, hδ₁, hlsc_spec⟩ := hlsc; obtain ⟨δ₂, hδ₂, husc_spec⟩ := husc
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢; rw [abs_lt]
  exact ⟨by linarith [hlsc_spec t ht (hdist.trans_le (min_le_left _ _))],
    by linarith [husc_spec t ht (hdist.trans_le (min_le_right _ _))]⟩

/-- Continuity of the $p$-visible path `visiblePath P p x ν` on `[0, 1]`. -/
theorem continuousOn_visiblePath {P : Set E} (hcl : IsClosed P) (hconv : Convex ℝ P)
    {p x ν : E} (hp : p ∉ P) (hν : IsNearestPoint P p ν) (hx : x ∈ P)
    (hvis : IsVisibleFrom P p x) : ContinuousOn (visiblePath P p x ν) (Icc 0 1) := by
  have hp_cont := continuousOn_visiblePathParam hcl hconv hp hν hx hvis
  exact ((continuousOn_const.sub hp_cont).smul
    (((continuousOn_const.sub continuousOn_id).smul continuousOn_const).add
      (continuousOn_id.smul continuousOn_const))).add (hp_cont.smul continuousOn_const)

/-- Continuity of the $p$-visible distance function `visibleDist P p x ν` on `[0, 1]`. -/
theorem continuousOn_visibleDist {P : Set E} (hcl : IsClosed P) (hconv : Convex ℝ P)
    {p x ν : E} (hp : p ∉ P) (hν : IsNearestPoint P p ν) (hx : x ∈ P)
    (hvis : IsVisibleFrom P p x) : ContinuousOn (visibleDist P p x ν) (Icc 0 1) :=
  ((continuousOn_visiblePath hcl hconv hp hν hx hvis).sub continuousOn_const).norm

/-- On any convex polyhedron `P`, `visibleDist P p x ν` is continuous and strictly decreasing on
`[0, 1]` whenever `p ∉ P`, `ν` is nearest to `p`, and `x ∈ P \ {ν}` is $p$-visible. -/
theorem continuousOn_and_strictAntiOn_visibleDist {P : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    {p x ν : E} (hp : p ∉ P) (hν : IsNearestPoint P p ν) (hx : x ∈ P) (hne : x ≠ ν)
    (hvis : IsVisibleFrom P p x) :
    ContinuousOn (visibleDist P p x ν) (Icc 0 1) ∧
      StrictAntiOn (visibleDist P p x ν) (Icc 0 1) :=
  ⟨continuousOn_visibleDist hP.isClosed hP.convex hp hν hx hvis,
   strictAntiOn_visibleDist hP.isClosed hP.convex hp hν hx hne hvis⟩
end VisibleDist

end Papers.arxiv_2302_09139
