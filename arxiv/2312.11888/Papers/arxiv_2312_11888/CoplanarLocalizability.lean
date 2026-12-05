module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Fang, Xiaolei Li, Lihua Xie,
   "Angle-Displacement Rigidity Theory with Application to Distributed Network Localization",
   arXiv:2312.11888 (v1), https://arxiv.org/abs/2312.11888, DOI:
   https://doi.org/10.1109/TAC.2020.3012630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11888.CoplanarRigidity

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coplanar Topological Localizability, Line Reflection, and 6-Node Construction

This module formalizes in-plane orthogonal line reflection in $\mathbb{R}^3$, the four-case
line-reflection invariance proof of Appendix C, Lemma 6 (non-coplanar-localizability when anchors
are collinear or at most two), Theorem 7 (sufficient topological condition for coplanar / 2-D
network localizability), and the explicit 6-node 2-D localizable network construction in Lean
with standard Lean axioms.

## Main declarations

- **In-plane line reflection and Lemma 6**: `lineProj`, `lineReflectInPlane`,
  `lineReflectConfig`, `case1_lineReflect`–`case4_lineReflect`,
  `coplanarDispVecEval_lineReflectConfig`, `isCoplanarDispConstraint_lineReflectInPlane`,
  `coplanarDispFun_lineReflectInPlane_eq_zero`, `not_isCoplanarLocalizable_of_collinear_anchors`,
  `not_isCoplanarLocalizable_of_le_two_anchors`,
  `not_collinear_and_three_le_anchors_of_isCoplanarLocalizable`.
- **Theorem 7**: `isCoplanarLocalizable_of_three_noncollinear_anchors`.
- **6-node 2-D construction**: `figMotiaaAnchors`, `figMotiaaPoints`, `figMotiaaEdge`,
  `figMotiaaGraph`, `figMotiaaDispWeights`, `figMotiaaPoints_anchors_not_collinear`,
  `figMotiaaPoints_isCoplanarNetwork`, `figMotiaaPoints_eq_lo1_lo3`, `figMotiaa_assump`,
  `figMotiaa_coplanarDispFun_eq_zero`, `figMotiaa_isCoplanarLocalizable`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section IV.B: Lemma 6, Theorem 7, Fig. 5 (`localizable.pdf`), and Eqs. (28)–(30).
- Appendix C: four-case line reflection invariance proof of Lemma 6.

## Formalization notes

Assumption 3's non-collocation and degree bounds imply existence of coplanar displacement
constraints in `CoplanarRigidity.lean`; once `(w, μ)` satisfies
`IsInfinitesimallyCoplanarAnchorAngleDispRigid`, Theorem 7 holds without extra unused hypotheses.
Note that because Eq. (9) (`angleTriples`) emits a single row per ordered anchor triangle,
`IsInfinitesimallyCoplanarAnchorAngleDispRigid` is vacuously false for `n_a = 3` and becomes
satisfiable for `n_a ≥ 4`; `figMotiaa_isCoplanarLocalizable` directly constructs a 3-anchor
6-node coplanar localizable network from the displacement equations.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2312_11888

/-! ### In-Plane Line Reflection, Appendix C (Four Cases), Lemma 6, and Theorem 7 -/

section LineReflectionAndLemma6

/-- Orthogonal projection onto the line through `q₀` in direction `d`. -/
noncomputable def lineProj (q₀ d x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  q₀ + (ℝ ∙ d).starProjection (x - q₀)

/-- Definitional unfolding of `lineProj`. -/
theorem lineProj_def (q₀ d x : EuclideanSpace ℝ (Fin 3)) :
    lineProj q₀ d x = q₀ + (ℝ ∙ d).starProjection (x - q₀) :=
  rfl

/-- `lineProj q₀ d x - q₀` lies in `ℝ ∙ d`. -/
theorem lineProj_sub_mem_span (q₀ d x : EuclideanSpace ℝ (Fin 3)) :
    lineProj q₀ d x - q₀ ∈ ℝ ∙ d := by
  rw [lineProj_def, add_sub_cancel_left]
  exact Submodule.starProjection_apply_mem (ℝ ∙ d) (x - q₀)

private lemma lineProj_sub_ne_zero_of_not_mem {q₀ d x : EuclideanSpace ℝ (Fin 3)}
    (hx : x - q₀ ∉ ℝ ∙ d) : lineProj q₀ d x - x ≠ 0 := fun h0 => hx <| by
  have hpx : lineProj q₀ d x = x := sub_eq_zero.mp h0
  rw [← hpx]
  exact lineProj_sub_mem_span q₀ d x

/-- `lineProj q₀ d x - x` lies in `(ℝ ∙ d)ᗮ`. -/
theorem lineProj_sub_self_mem_orthogonal (q₀ d x : EuclideanSpace ℝ (Fin 3)) :
    lineProj q₀ d x - x ∈ (ℝ ∙ d)ᗮ := by
  have hmem := Submodule.sub_starProjection_mem_orthogonal (K := ℝ ∙ d) (x - q₀)
  have heq : lineProj q₀ d x - x = -((x - q₀) - (ℝ ∙ d).starProjection (x - q₀)) := by
    rw [lineProj_def]
    abel
  rw [heq]
  exact (ℝ ∙ d)ᗮ.neg_mem hmem

/-- `lineProj q₀ d x` stays in `affinePlane b c` when `q₀ ∈ affinePlane b c` and `⟪d, b⟫_ℝ = 0`.
-/
theorem lineProj_mem_affinePlane {b : EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    {q₀ d : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ ∈ affinePlane b c) (hdb : ⟪d, b⟫_ℝ = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lineProj q₀ d x ∈ affinePlane b c := by
  rw [mem_affinePlane, lineProj_def, inner_add_left, (mem_affinePlane b c q₀).mp hq₀]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (Submodule.starProjection_apply_mem (ℝ ∙ d) (x - q₀))
  rw [← hr, real_inner_smul_left, hdb, mul_zero, add_zero]

/-- Reflection across the line through `q₀` with direction `d`, defined via Mathlib's
`(ℝ ∙ d).reflection`. When `q₀ ∈ affinePlane b c` and `⟪d, b⟫_ℝ = 0`, this is the in-plane
line reflection within `affinePlane b c`. -/
noncomputable def lineReflectInPlane (q₀ d x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (ℝ ∙ d).reflection (x - q₀) + q₀

/-- Definitional unfolding of `lineReflectInPlane`. -/
theorem lineReflectInPlane_def (q₀ d x : EuclideanSpace ℝ (Fin 3)) :
    lineReflectInPlane q₀ d x = (ℝ ∙ d).reflection (x - q₀) + q₀ :=
  rfl

/-- `lineReflectInPlane q₀ d x = 2 • lineProj q₀ d x - x`. -/
theorem lineReflectInPlane_eq_two_smul_lineProj_sub (q₀ d x : EuclideanSpace ℝ (Fin 3)) :
    lineReflectInPlane q₀ d x = 2 • lineProj q₀ d x - x := by
  rw [lineReflectInPlane_def, lineProj_def, Submodule.reflection_apply, two_smul]
  abel

/-- `lineReflectInPlane q₀ d` is involutive. -/
@[simp]
theorem lineReflectInPlane_involutive (q₀ d x : EuclideanSpace ℝ (Fin 3)) :
    lineReflectInPlane q₀ d (lineReflectInPlane q₀ d x) = x := by
  rw [lineReflectInPlane_def, lineReflectInPlane_def, add_sub_cancel_right,
    Submodule.reflection_reflection]
  abel

/-- Fixed points of `lineReflectInPlane q₀ d` are points on the line `q₀ + ℝ ∙ d`. -/
theorem lineReflectInPlane_eq_self_iff (q₀ d x : EuclideanSpace ℝ (Fin 3)) :
    lineReflectInPlane q₀ d x = x ↔ x - q₀ ∈ ℝ ∙ d := by
  rw [lineReflectInPlane_def, ← eq_sub_iff_add_eq, Submodule.reflection_eq_self_iff]

/-- `lineReflectInPlane q₀ d` preserves `affinePlane b c` when `q₀ ∈ affinePlane b c` and
`⟪d, b⟫_ℝ = 0`. -/
theorem lineReflectInPlane_mem_affinePlane {b : EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    {q₀ d x : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ ∈ affinePlane b c) (hdb : ⟪d, b⟫_ℝ = 0)
    (hx : x ∈ affinePlane b c) :
    lineReflectInPlane q₀ d x ∈ affinePlane b c := by
  rw [lineReflectInPlane_eq_two_smul_lineProj_sub, mem_affinePlane, inner_sub_left,
    two_smul, inner_add_left, (mem_affinePlane b c _).mp (lineProj_mem_affinePlane hq₀ hdb x),
    (mem_affinePlane b c x).mp hx]
  ring

/-- Difference under `lineReflectInPlane q₀ d` acts by `(ℝ ∙ d).reflection`. -/
theorem lineReflectInPlane_sub_eq_reflection (q₀ d x y : EuclideanSpace ℝ (Fin 3)) :
    lineReflectInPlane q₀ d y - lineReflectInPlane q₀ d x = (ℝ ∙ d).reflection (y - x) := by
  rw [lineReflectInPlane_def, lineReflectInPlane_def, add_sub_add_right_eq_sub, ← map_sub,
    sub_sub_sub_cancel_right]

/-- Configuration obtained by reflecting every node across the line `q₀ + ℝ ∙ d`. -/
noncomputable def lineReflectConfig {V : Type*} (q₀ d : EuclideanSpace ℝ (Fin 3))
    (p : V → EuclideanSpace ℝ (Fin 3)) : V → EuclideanSpace ℝ (Fin 3) :=
  fun v => lineReflectInPlane q₀ d (p v)

/-- Evaluation of `lineReflectConfig`. -/
@[simp, grind =]
theorem lineReflectConfig_apply {V : Type*} (q₀ d : EuclideanSpace ℝ (Fin 3))
    (p : V → EuclideanSpace ℝ (Fin 3)) (v : V) :
    lineReflectConfig q₀ d p v = lineReflectInPlane q₀ d (p v) :=
  rfl

private lemma lineProj_sub_inner_span (q₀ : EuclideanSpace ℝ (Fin 3))
    {d x y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ℝ ∙ d) :
    ⟪lineProj q₀ d x - x, y⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp (lineProj_sub_self_mem_orthogonal q₀ d x) y hy

private lemma lineProj_ratio_eq {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) {c : ℝ}
    {q₀ d x y : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0) (hq₀ : q₀ ∈ affinePlane b c)
    (hdb : ⟪d, b⟫_ℝ = 0) (hx : x ∈ affinePlane b c) (hy : y ∈ affinePlane b c)
    (hx_off : x - q₀ ∉ ℝ ∙ d) :
    ∃ lam : ℝ, y - lineProj q₀ d y = lam • (lineProj q₀ d x - x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ d)ᗮ ⊓ (ℝ ∙ b)ᗮ
  have hdb_le : ℝ ∙ d ≤ (ℝ ∙ b)ᗮ := (Submodule.span_singleton_le_iff_mem _ _).mpr
    ((Submodule.mem_orthogonal_singleton_iff_inner_left).mpr hdb)
  have hsum := Submodule.finrank_add_inf_finrank_orthogonal hdb_le
  have hW_dim : Module.finrank ℝ W = 1 := by
    rw [finrank_span_singleton hd, Submodule.finrank_orthogonal_span_singleton (n := 2) hb] at hsum
    change 1 + Module.finrank ℝ W = 2 at hsum
    omega
  have he_ne : lineProj q₀ d x - x ≠ 0 := lineProj_sub_ne_zero_of_not_mem hx_off
  have he_W : lineProj q₀ d x - x ∈ W := ⟨lineProj_sub_self_mem_orthogonal q₀ d x, by
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      (mem_affinePlane b c _).mp (lineProj_mem_affinePlane hq₀ hdb x),
      (mem_affinePlane b c x).mp hx, sub_self]⟩
  have hy_orth_d : y - lineProj q₀ d y ∈ (ℝ ∙ d)ᗮ := by
    have h := (ℝ ∙ d)ᗮ.neg_mem (lineProj_sub_self_mem_orthogonal q₀ d y)
    have heq : -(lineProj q₀ d y - y) = y - lineProj q₀ d y := by abel
    rwa [heq] at h
  have hy_W : y - lineProj q₀ d y ∈ W := ⟨hy_orth_d, by
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      (mem_affinePlane b c y).mp hy,
      (mem_affinePlane b c _).mp (lineProj_mem_affinePlane hq₀ hdb y), sub_self]⟩
  have hspan : ℝ ∙ (lineProj q₀ d x - x) = W := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr he_W
    · rw [finrank_span_singleton he_ne, hW_dim]
  rw [← hspan] at hy_W
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hy_W
  exact ⟨lam, hlam.symm⟩

private lemma lineReflect_coeff_zero_of_orth {e_iI v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (he : e_iI ≠ 0) (hv₀ : ⟪e_iI, v₀⟫_ℝ = 0) (hv₁ : ⟪e_iI, v₁⟫_ℝ = 0)
    (hv₂ : ⟪e_iI, v₂⟫_ℝ = 0) {a b₀ b₁ b₂ : ℝ}
    (hsum : a • e_iI + b₀ • v₀ + b₁ • v₁ + b₂ • v₂ = 0) :
    a = 0 ∧ (-a) • e_iI + b₀ • v₀ + b₁ • v₁ + b₂ • v₂ = 0 := by
  have h0 := congrArg (fun z => ⟪e_iI, z⟫_ℝ) hsum
  simp only [inner_zero_right, inner_add_right, real_inner_smul_right, hv₀, hv₁, hv₂,
    mul_zero, add_zero, real_inner_self_eq_norm_sq] at h0
  have ha : a = 0 := (mul_eq_zero.mp h0).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr he))
  refine ⟨ha, ?_⟩
  simpa [ha] using hsum

section AppendixCCases

variable {V : Type*} {q₀ d : EuclideanSpace ℝ (Fin 3)}

/-- Appendix C Case (i): one free node `i` off the line `q₀ + ℝ ∙ d` and three anchor nodes
`j, k, h` on the line. -/
theorem case1_lineReflect {p : V → EuclideanSpace ℝ (Fin 3)} {i j k h : V} {μ : Fin 3 → ℝ}
    (hi_off : p i - q₀ ∉ ℝ ∙ d) (hj : p j - q₀ ∈ ℝ ∙ d) (hk : p k - q₀ ∈ ℝ ∙ d)
    (hh : p h - q₀ ∈ ℝ ∙ d) (hdisp : IsCoplanarDispConstraint p i j k h μ) :
    let e_iI := lineProj q₀ d (p i) - p i
    e_iI ≠ 0 ∧ ⟪e_iI, p j - lineProj q₀ d (p i)⟫_ℝ = 0 ∧
      ⟪e_iI, p k - lineProj q₀ d (p i)⟫_ℝ = 0 ∧ ⟪e_iI, p h - lineProj q₀ d (p i)⟫_ℝ = 0 ∧
      μ 0 + μ 1 + μ 2 = 0 ∧ IsCoplanarDispConstraint (lineReflectConfig q₀ d p) i j k h μ := by
  intro e_iI
  have he : e_iI ≠ 0 := lineProj_sub_ne_zero_of_not_mem hi_off
  have hsub_span : ∀ v, p v - q₀ ∈ ℝ ∙ d → p v - lineProj q₀ d (p i) ∈ ℝ ∙ d := fun v hv => by
    have := (ℝ ∙ d).sub_mem hv (lineProj_sub_mem_span q₀ d (p i))
    rwa [sub_sub_sub_cancel_right] at this
  have hoj := lineProj_sub_inner_span q₀ (x := p i) (hsub_span j hj)
  have hok := lineProj_sub_inner_span q₀ (x := p i) (hsub_span k hk)
  have hoh := lineProj_sub_inner_span q₀ (x := p i) (hsub_span h hh)
  have hdecomp : (μ 0 + μ 1 + μ 2) • e_iI + μ 0 • (p j - lineProj q₀ d (p i)) +
      μ 1 • (p k - lineProj q₀ d (p i)) + μ 2 • (p h - lineProj q₀ d (p i)) = 0 := by
    calc
      _ = μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p h - p i) := by
          simp only [e_iI]; module
      _ = 0 := hdisp.1
  obtain ⟨hμsum, hneg⟩ := lineReflect_coeff_zero_of_orth he hoj hok hoh hdecomp
  refine ⟨he, hoj, hok, hoh, hμsum, ?_, hdisp.2⟩
  calc
    μ 0 • (lineReflectConfig q₀ d p j - lineReflectConfig q₀ d p i) +
        μ 1 • (lineReflectConfig q₀ d p k - lineReflectConfig q₀ d p i) +
        μ 2 • (lineReflectConfig q₀ d p h - lineReflectConfig q₀ d p i)
      = -(μ 0 + μ 1 + μ 2) • e_iI + μ 0 • (p j - lineProj q₀ d (p i)) +
          μ 1 • (p k - lineProj q₀ d (p i)) + μ 2 • (p h - lineProj q₀ d (p i)) := by
          simp only [lineReflectConfig_apply, (lineReflectInPlane_eq_self_iff q₀ d _).mpr hj,
            (lineReflectInPlane_eq_self_iff q₀ d _).mpr hk,
            (lineReflectInPlane_eq_self_iff q₀ d _).mpr hh,
            lineReflectInPlane_eq_two_smul_lineProj_sub, e_iI]
          module
    _ = 0 := hneg

/-- Appendix C Case (ii): two free nodes `i, m` (with `i` off the line `q₀ + ℝ ∙ d`) and two
anchor nodes `j, k` on the line, all in `affinePlane b c`. -/
theorem case2_lineReflect {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) {c : ℝ}
    (hd : d ≠ 0) (hq₀ : q₀ ∈ affinePlane b c) (hdb : ⟪d, b⟫_ℝ = 0)
    {p : V → EuclideanSpace ℝ (Fin 3)} {i j k m : V} {μ : Fin 3 → ℝ}
    (hplane : ∀ v, p v ∈ affinePlane b c) (hi_off : p i - q₀ ∉ ℝ ∙ d)
    (hj : p j - q₀ ∈ ℝ ∙ d) (hk : p k - q₀ ∈ ℝ ∙ d)
    (hdisp : IsCoplanarDispConstraint p i j k m μ) :
    let e_iI := lineProj q₀ d (p i) - p i
    ∃ lam : ℝ, p m - lineProj q₀ d (p m) = lam • e_iI ∧
      μ 0 + μ 1 + (1 + lam) * μ 2 = 0 ∧
      IsCoplanarDispConstraint (lineReflectConfig q₀ d p) i j k m μ := by
  intro e_iI
  have he : e_iI ≠ 0 := lineProj_sub_ne_zero_of_not_mem hi_off
  obtain ⟨lam, hm⟩ := lineProj_ratio_eq hb hd hq₀ hdb (hplane i) (hplane m) hi_off
  have hoj := lineProj_sub_inner_span q₀ (x := p i) (by
    have := (ℝ ∙ d).sub_mem hj (lineProj_sub_mem_span q₀ d (p i))
    rwa [sub_sub_sub_cancel_right] at this)
  have hok := lineProj_sub_inner_span q₀ (x := p i) (by
    have := (ℝ ∙ d).sub_mem hk (lineProj_sub_mem_span q₀ d (p i))
    rwa [sub_sub_sub_cancel_right] at this)
  have hom := lineProj_sub_inner_span q₀ (x := p i) (by
    have := (ℝ ∙ d).sub_mem (lineProj_sub_mem_span q₀ d (p m)) (lineProj_sub_mem_span q₀ d (p i))
    rwa [sub_sub_sub_cancel_right] at this)
  have hdecomp : (μ 0 + μ 1 + (1 + lam) * μ 2) • e_iI + μ 0 • (p j - lineProj q₀ d (p i)) +
      μ 1 • (p k - lineProj q₀ d (p i)) +
      μ 2 • (lineProj q₀ d (p m) - lineProj q₀ d (p i)) = 0 := by
    calc
      _ = μ 0 • (p j - p i) + μ 1 • (p k - p i) +
            μ 2 • (e_iI + (lineProj q₀ d (p m) - lineProj q₀ d (p i)) + lam • e_iI) := by module
      _ = μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p m - p i) := by
          rw [← hm]; simp only [e_iI]; module
      _ = 0 := hdisp.1
  obtain ⟨hμsum, hneg⟩ := lineReflect_coeff_zero_of_orth he hoj hok hom hdecomp
  refine ⟨lam, hm, hμsum, ?_, hdisp.2⟩
  calc
    μ 0 • (lineReflectConfig q₀ d p j - lineReflectConfig q₀ d p i) +
        μ 1 • (lineReflectConfig q₀ d p k - lineReflectConfig q₀ d p i) +
        μ 2 • (lineReflectConfig q₀ d p m - lineReflectConfig q₀ d p i)
      = -(μ 0 + μ 1 + (1 + lam) * μ 2) • e_iI + μ 0 • (p j - lineProj q₀ d (p i)) +
          μ 1 • (p k - lineProj q₀ d (p i)) +
          μ 2 • (lineProj q₀ d (p m) - lineProj q₀ d (p i)) := by
          simp only [lineReflectConfig_apply, (lineReflectInPlane_eq_self_iff q₀ d _).mpr hj,
            (lineReflectInPlane_eq_self_iff q₀ d _).mpr hk,
            lineReflectInPlane_eq_two_smul_lineProj_sub]
          have hpm : 2 • lineProj q₀ d (p m) - p m - (2 • lineProj q₀ d (p i) - p i) =
              -e_iI + (lineProj q₀ d (p m) - lineProj q₀ d (p i)) - lam • e_iI := by
            rw [← hm]; simp only [e_iI]; module
          rw [hpm]; simp only [e_iI]; module
    _ = 0 := hneg

/-- Appendix C Case (iii): three free nodes `i, m, n` (with `i` off the line) and one anchor
node `j` on the line, all in `affinePlane b c`. -/
theorem case3_lineReflect {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) {c : ℝ}
    (hd : d ≠ 0) (hq₀ : q₀ ∈ affinePlane b c) (hdb : ⟪d, b⟫_ℝ = 0)
    {p : V → EuclideanSpace ℝ (Fin 3)} {i j m n : V} {μ : Fin 3 → ℝ}
    (hplane : ∀ v, p v ∈ affinePlane b c) (hi_off : p i - q₀ ∉ ℝ ∙ d)
    (hj : p j - q₀ ∈ ℝ ∙ d) (hdisp : IsCoplanarDispConstraint p i j m n μ) :
    let e_iI := lineProj q₀ d (p i) - p i
    ∃ lam_m lam_n : ℝ,
      p m - lineProj q₀ d (p m) = lam_m • e_iI ∧
      p n - lineProj q₀ d (p n) = lam_n • e_iI ∧
      μ 0 + (1 + lam_m) * μ 1 + (1 + lam_n) * μ 2 = 0 ∧
      IsCoplanarDispConstraint (lineReflectConfig q₀ d p) i j m n μ := by
  intro e_iI
  have he : e_iI ≠ 0 := lineProj_sub_ne_zero_of_not_mem hi_off
  obtain ⟨lam_m, hm⟩ := lineProj_ratio_eq hb hd hq₀ hdb (hplane i) (hplane m) hi_off
  obtain ⟨lam_n, hn⟩ := lineProj_ratio_eq hb hd hq₀ hdb (hplane i) (hplane n) hi_off
  have hoj := lineProj_sub_inner_span q₀ (x := p i) (by
    have := (ℝ ∙ d).sub_mem hj (lineProj_sub_mem_span q₀ d (p i))
    rwa [sub_sub_sub_cancel_right] at this)
  have hom := lineProj_sub_inner_span q₀ (x := p i) (by
    have := (ℝ ∙ d).sub_mem (lineProj_sub_mem_span q₀ d (p m)) (lineProj_sub_mem_span q₀ d (p i))
    rwa [sub_sub_sub_cancel_right] at this)
  have hon := lineProj_sub_inner_span q₀ (x := p i) (by
    have := (ℝ ∙ d).sub_mem (lineProj_sub_mem_span q₀ d (p n)) (lineProj_sub_mem_span q₀ d (p i))
    rwa [sub_sub_sub_cancel_right] at this)
  have hdecomp : (μ 0 + (1 + lam_m) * μ 1 + (1 + lam_n) * μ 2) • e_iI +
      μ 0 • (p j - lineProj q₀ d (p i)) +
      μ 1 • (lineProj q₀ d (p m) - lineProj q₀ d (p i)) +
      μ 2 • (lineProj q₀ d (p n) - lineProj q₀ d (p i)) = 0 := by
    calc
      _ = μ 0 • (p j - p i) +
            μ 1 • (e_iI + (lineProj q₀ d (p m) - lineProj q₀ d (p i)) + lam_m • e_iI) +
            μ 2 • (e_iI + (lineProj q₀ d (p n) - lineProj q₀ d (p i)) + lam_n • e_iI) := by module
      _ = μ 0 • (p j - p i) + μ 1 • (p m - p i) + μ 2 • (p n - p i) := by
          rw [← hm, ← hn]; simp only [e_iI]; module
      _ = 0 := hdisp.1
  obtain ⟨hμsum, hneg⟩ := lineReflect_coeff_zero_of_orth he hoj hom hon hdecomp
  refine ⟨lam_m, lam_n, hm, hn, hμsum, ?_, hdisp.2⟩
  calc
    μ 0 • (lineReflectConfig q₀ d p j - lineReflectConfig q₀ d p i) +
        μ 1 • (lineReflectConfig q₀ d p m - lineReflectConfig q₀ d p i) +
        μ 2 • (lineReflectConfig q₀ d p n - lineReflectConfig q₀ d p i)
      = -(μ 0 + (1 + lam_m) * μ 1 + (1 + lam_n) * μ 2) • e_iI +
          μ 0 • (p j - lineProj q₀ d (p i)) +
          μ 1 • (lineProj q₀ d (p m) - lineProj q₀ d (p i)) +
          μ 2 • (lineProj q₀ d (p n) - lineProj q₀ d (p i)) := by
          simp only [lineReflectConfig_apply, (lineReflectInPlane_eq_self_iff q₀ d _).mpr hj,
            lineReflectInPlane_eq_two_smul_lineProj_sub]
          have hpm : 2 • lineProj q₀ d (p m) - p m - (2 • lineProj q₀ d (p i) - p i) =
              -e_iI + (lineProj q₀ d (p m) - lineProj q₀ d (p i)) - lam_m • e_iI := by
            rw [← hm]; simp only [e_iI]; module
          have hpn : 2 • lineProj q₀ d (p n) - p n - (2 • lineProj q₀ d (p i) - p i) =
              -e_iI + (lineProj q₀ d (p n) - lineProj q₀ d (p i)) - lam_n • e_iI := by
            rw [← hn]; simp only [e_iI]; module
          rw [hpm, hpn]; simp only [e_iI]; module
    _ = 0 := hneg

/-- Appendix C Case (iv): four free nodes `i, m, n, r` (with `i` off the line), all in
`affinePlane b c`. -/
theorem case4_lineReflect {b : EuclideanSpace ℝ (Fin 3)} (hb : b ≠ 0) {c : ℝ}
    (hd : d ≠ 0) (hq₀ : q₀ ∈ affinePlane b c) (hdb : ⟪d, b⟫_ℝ = 0)
    {p : V → EuclideanSpace ℝ (Fin 3)} {i m n r : V} {μ : Fin 3 → ℝ}
    (hplane : ∀ v, p v ∈ affinePlane b c) (hi_off : p i - q₀ ∉ ℝ ∙ d)
    (hdisp : IsCoplanarDispConstraint p i m n r μ) :
    let e_iI := lineProj q₀ d (p i) - p i
    ∃ lam_m lam_n lam_r : ℝ,
      p m - lineProj q₀ d (p m) = lam_m • e_iI ∧
      p n - lineProj q₀ d (p n) = lam_n • e_iI ∧
      p r - lineProj q₀ d (p r) = lam_r • e_iI ∧
      (1 + lam_m) * μ 0 + (1 + lam_n) * μ 1 + (1 + lam_r) * μ 2 = 0 ∧
      IsCoplanarDispConstraint (lineReflectConfig q₀ d p) i m n r μ := by
  intro e_iI
  have he : e_iI ≠ 0 := lineProj_sub_ne_zero_of_not_mem hi_off
  obtain ⟨lam_m, hm⟩ := lineProj_ratio_eq hb hd hq₀ hdb (hplane i) (hplane m) hi_off
  obtain ⟨lam_n, hn⟩ := lineProj_ratio_eq hb hd hq₀ hdb (hplane i) (hplane n) hi_off
  obtain ⟨lam_r, hr⟩ := lineProj_ratio_eq hb hd hq₀ hdb (hplane i) (hplane r) hi_off
  have hom := lineProj_sub_inner_span q₀ (x := p i) (by
    have := (ℝ ∙ d).sub_mem (lineProj_sub_mem_span q₀ d (p m)) (lineProj_sub_mem_span q₀ d (p i))
    rwa [sub_sub_sub_cancel_right] at this)
  have hon := lineProj_sub_inner_span q₀ (x := p i) (by
    have := (ℝ ∙ d).sub_mem (lineProj_sub_mem_span q₀ d (p n)) (lineProj_sub_mem_span q₀ d (p i))
    rwa [sub_sub_sub_cancel_right] at this)
  have hor := lineProj_sub_inner_span q₀ (x := p i) (by
    have := (ℝ ∙ d).sub_mem (lineProj_sub_mem_span q₀ d (p r)) (lineProj_sub_mem_span q₀ d (p i))
    rwa [sub_sub_sub_cancel_right] at this)
  have hdecomp : ((1 + lam_m) * μ 0 + (1 + lam_n) * μ 1 + (1 + lam_r) * μ 2) • e_iI +
      μ 0 • (lineProj q₀ d (p m) - lineProj q₀ d (p i)) +
      μ 1 • (lineProj q₀ d (p n) - lineProj q₀ d (p i)) +
      μ 2 • (lineProj q₀ d (p r) - lineProj q₀ d (p i)) = 0 := by
    calc
      _ = μ 0 • (e_iI + (lineProj q₀ d (p m) - lineProj q₀ d (p i)) + lam_m • e_iI) +
            μ 1 • (e_iI + (lineProj q₀ d (p n) - lineProj q₀ d (p i)) + lam_n • e_iI) +
            μ 2 • (e_iI + (lineProj q₀ d (p r) - lineProj q₀ d (p i)) + lam_r • e_iI) := by module
      _ = μ 0 • (p m - p i) + μ 1 • (p n - p i) + μ 2 • (p r - p i) := by
          rw [← hm, ← hn, ← hr]; simp only [e_iI]; module
      _ = 0 := hdisp.1
  obtain ⟨hμsum, hneg⟩ := lineReflect_coeff_zero_of_orth he hom hon hor hdecomp
  refine ⟨lam_m, lam_n, lam_r, hm, hn, hr, hμsum, ?_, hdisp.2⟩
  calc
    μ 0 • (lineReflectConfig q₀ d p m - lineReflectConfig q₀ d p i) +
        μ 1 • (lineReflectConfig q₀ d p n - lineReflectConfig q₀ d p i) +
        μ 2 • (lineReflectConfig q₀ d p r - lineReflectConfig q₀ d p i)
      = -((1 + lam_m) * μ 0 + (1 + lam_n) * μ 1 + (1 + lam_r) * μ 2) • e_iI +
          μ 0 • (lineProj q₀ d (p m) - lineProj q₀ d (p i)) +
          μ 1 • (lineProj q₀ d (p n) - lineProj q₀ d (p i)) +
          μ 2 • (lineProj q₀ d (p r) - lineProj q₀ d (p i)) := by
          simp only [lineReflectConfig_apply, lineReflectInPlane_eq_two_smul_lineProj_sub]
          have hpm : 2 • lineProj q₀ d (p m) - p m - (2 • lineProj q₀ d (p i) - p i) =
              -e_iI + (lineProj q₀ d (p m) - lineProj q₀ d (p i)) - lam_m • e_iI := by
            rw [← hm]; simp only [e_iI]; module
          have hpn : 2 • lineProj q₀ d (p n) - p n - (2 • lineProj q₀ d (p i) - p i) =
              -e_iI + (lineProj q₀ d (p n) - lineProj q₀ d (p i)) - lam_n • e_iI := by
            rw [← hn]; simp only [e_iI]; module
          have hpr : 2 • lineProj q₀ d (p r) - p r - (2 • lineProj q₀ d (p i) - p i) =
              -e_iI + (lineProj q₀ d (p r) - lineProj q₀ d (p i)) - lam_r • e_iI := by
            rw [← hr]; simp only [e_iI]; module
          rw [hpm, hpn, hpr]; simp only [e_iI]; module
    _ = 0 := hneg

end AppendixCCases

/-- `coplanarDispVecEval` commutes with `lineReflectConfig q₀ d`. -/
theorem coplanarDispVecEval_lineReflectConfig {V : Type*} (q₀ d : EuclideanSpace ℝ (Fin 3))
    (μ : Fin 3 → ℝ) (p : V → EuclideanSpace ℝ (Fin 3)) (t : V × V × V × V) :
    coplanarDispVecEval μ (lineReflectConfig q₀ d p) t =
      (ℝ ∙ d).reflection (coplanarDispVecEval μ p t) := by
  simp only [coplanarDispVecEval_def, lineReflectConfig_apply,
    lineReflectInPlane_sub_eq_reflection, map_add, map_smul]

/-- Every 4-node coplanar displacement constraint is preserved under `lineReflectConfig q₀ d`. -/
theorem isCoplanarDispConstraint_lineReflectInPlane {V : Type*} (q₀ d : EuclideanSpace ℝ (Fin 3))
    {p : V → EuclideanSpace ℝ (Fin 3)} {i j k h : V} {μ : Fin 3 → ℝ}
    (hp : IsCoplanarDispConstraint p i j k h μ) :
    IsCoplanarDispConstraint (lineReflectConfig q₀ d p) i j k h μ := by
  rw [isCoplanarDispConstraint_iff] at hp ⊢
  refine ⟨?_, hp.2⟩
  change coplanarDispVecEval μ (lineReflectConfig q₀ d p) (i, j, k, h) = 0
  rw [coplanarDispVecEval_lineReflectConfig,
    show coplanarDispVecEval μ p (i, j, k, h) = 0 from hp.1, map_zero]

/-- In-plane line reflection preserves the zero set of `coplanarDispFun G μ`. -/
theorem coplanarDispFun_lineReflectInPlane_eq_zero {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V × V × V × V → Fin 3 → ℝ)
    (q₀ d : EuclideanSpace ℝ (Fin 3)) {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : coplanarDispFun G μ p = 0) :
    coplanarDispFun G μ (lineReflectConfig q₀ d p) = 0 := by
  rw [coplanarDispFun_eq_zero_iff] at hp ⊢
  intro t ht
  rw [coplanarDispVecEval_lineReflectConfig, hp t ht, map_zero]

/-- Non-localizability of a coplanar non-collinear network with collinear anchor nodes (including
three collinear anchors). -/
theorem not_isCoplanarLocalizable_of_collinear_anchors {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V × V × V × V → Fin 3 → ℝ)
    (isAnchor : V → Prop) {p : V → EuclideanSpace ℝ (Fin 3)}
    (hcopl_net : IsCoplanarNetwork p) (hanc_col : Collinear ℝ (p '' {v | isAnchor v}))
    (hp : coplanarDispFun G μ p = 0) :
    ¬ IsCoplanarLocalizable G μ isAnchor p := by
  classical
  intro hloc
  obtain ⟨q₀, d, hline⟩ : ∃ q₀ d : EuclideanSpace ℝ (Fin 3),
      (∀ v, isAnchor v → p v - q₀ ∈ ℝ ∙ d) ∧ ∃ v₀, p v₀ - q₀ ∉ ℝ ∙ d := by
    obtain ⟨v_any, hv_any⟩ : ∃ v : V, True := by
      rcases isEmpty_or_nonempty V with hE | ⟨⟨v⟩⟩
      · exfalso
        apply hcopl_net.2
        rw [Set.range_eq_empty p]
        exact collinear_empty ℝ _
      · exact ⟨v, trivial⟩
    have hex_d : ∃ q₀ d : EuclideanSpace ℝ (Fin 3), ∀ v, isAnchor v → p v - q₀ ∈ ℝ ∙ d := by
      by_cases hne : ∃ v₁ v₂ : V, isAnchor v₁ ∧ isAnchor v₂ ∧ p v₁ ≠ p v₂
      · obtain ⟨v₁, v₂, hv₁, hv₂, h12⟩ := hne
        refine ⟨p v₁, p v₂ - p v₁, fun v hv => ?_⟩
        obtain ⟨u, hu⟩ := (collinear_iff_of_mem (Set.mem_image_of_mem p hv₁)).mp hanc_col
        obtain ⟨r₂, hr₂⟩ := hu (p v₂) (Set.mem_image_of_mem p hv₂)
        obtain ⟨r, hr⟩ := hu (p v) (Set.mem_image_of_mem p hv)
        have hr₂0 : r₂ ≠ 0 := by rintro rfl; simp at hr₂; exact h12 hr₂.symm
        have hdiff : p v₂ - p v₁ = r₂ • u := by rw [hr₂, vadd_eq_add, add_sub_cancel_right]
        have hdiffv : p v - p v₁ = r • u := by rw [hr, vadd_eq_add, add_sub_cancel_right]
        refine Submodule.mem_span_singleton.mpr ⟨r / r₂, ?_⟩
        rw [hdiff, hdiffv, smul_smul, div_mul_cancel₀ _ hr₂0]
      · push Not at hne
        by_cases ha : ∃ v₁ : V, isAnchor v₁
        · obtain ⟨v₁, hv₁⟩ := ha
          refine ⟨p v₁, 0, fun v hv => ?_⟩
          rw [hne v₁ v hv₁ hv, sub_self]
          exact Submodule.zero_mem _
        · push Not at ha
          exact ⟨p v_any, 0, fun v hv => absurd hv (ha v)⟩
    obtain ⟨q₀, d, hd⟩ := hex_d
    have hoff : ∃ v₀, p v₀ - q₀ ∉ ℝ ∙ d := by
      by_contra h
      push Not at h
      apply hcopl_net.2
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨q₀, d, ?_⟩
      rintro _ ⟨v, rfl⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (h v)
      exact ⟨r, by rw [vadd_eq_add, hr]; abel⟩
    exact ⟨q₀, d, hd, hoff⟩
  let p' := lineReflectConfig q₀ d p
  have hp'_sol : IsCoplanarProblem1Sol G μ isAnchor p p' := by
    refine ⟨coplanarDispFun_lineReflectInPlane_eq_zero G μ q₀ d hp, fun v hv => ?_⟩
    exact (lineReflectInPlane_eq_self_iff q₀ d (p v)).mpr (hline.1 v hv)
  have hpeq := ((isCoplanarLocalizable_iff_eq_of_sol G μ hp).mp hloc) p' hp'_sol
  obtain ⟨v₀, hv₀⟩ := hline.2
  have h0 := congrArg (fun f => f v₀) hpeq
  exact hv₀ ((lineReflectInPlane_eq_self_iff q₀ d (p v₀)).mp h0)

/-- Non-localizability with at most two anchors: a coplanar network with at most two anchor
nodes and `coplanarDispFun G μ p = 0` is not coplanarly localizable. -/
theorem not_isCoplanarLocalizable_of_le_two_anchors {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V × V × V × V → Fin 3 → ℝ)
    (isAnchor : V → Prop) [DecidablePred isAnchor] {p : V → EuclideanSpace ℝ (Fin 3)}
    (hcopl_net : IsCoplanarNetwork p) (hcard : Fintype.card {v : V // isAnchor v} ≤ 2)
    (hp : coplanarDispFun G μ p = 0) :
    ¬ IsCoplanarLocalizable G μ isAnchor p := by
  classical
  have hcol : Collinear ℝ (p '' {v | isAnchor v}) := by
    rw [Set.image_eq_range, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
      collinear_iff_finrank_le_one]
    set S : Finset (EuclideanSpace ℝ (Fin 3)) :=
      Finset.univ.image fun x : {v : V // isAnchor v} => p ↑x
    change Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 1
    rcases S.eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.coe_empty, vectorSpan_empty ℝ (EuclideanSpace ℝ (Fin 3)), finrank_bot]
      omega
    · have hScard : S.card ≤ 2 := Finset.card_image_le.trans (by simpa using hcard)
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr hne
      have hle := finrank_vectorSpan_image_finset_le ℝ id S (n := S.card - 1) (by omega)
      rw [Finset.coe_image, Set.image_id] at hle
      exact hle.trans (by omega)
  exact not_isCoplanarLocalizable_of_collinear_anchors G μ isAnchor hcopl_net hcol hp

/-- Any coplanarly localizable coplanar network with `coplanarDispFun G μ p = 0` has at least
three non-collinear anchor nodes. -/
theorem not_collinear_and_three_le_anchors_of_isCoplanarLocalizable {V : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V × V × V × V → Fin 3 → ℝ)
    (isAnchor : V → Prop) [DecidablePred isAnchor] {p : V → EuclideanSpace ℝ (Fin 3)}
    (hcopl_net : IsCoplanarNetwork p) (hp : coplanarDispFun G μ p = 0)
    (hloc : IsCoplanarLocalizable G μ isAnchor p) :
    ¬ Collinear ℝ (p '' {v | isAnchor v}) ∧ 3 ≤ Fintype.card {v : V // isAnchor v} :=
  ⟨fun hcol => not_isCoplanarLocalizable_of_collinear_anchors G μ isAnchor hcopl_net hcol hp hloc,
   by_contra fun hle => not_isCoplanarLocalizable_of_le_two_anchors G μ isAnchor hcopl_net
     (by omega) hp hloc⟩

/-- Topological condition for coplanar/2-D network localizability: a network with non-collinear
anchors (hence at least three anchors) that is infinitesimally coplanar
anchor-angle-displacement rigid is coplanarly localizable, and `coplanarInfoFF` is nonsingular
and positive definite. -/
theorem isCoplanarLocalizable_of_three_noncollinear_anchors {V : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V × V × V → ℝ × ℝ)
    (μ : V × V × V × V → Fin 3 → ℝ) (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hanc_nc : ¬ Collinear ℝ (p '' {v | isAnchor v}))
    (hrig : IsInfinitesimallyCoplanarAnchorAngleDispRigid G w μ isAnchor p) :
    IsCoplanarLocalizable G μ isAnchor p ∧ IsUnit (coplanarInfoFF G w μ isAnchor p) ∧
      (coplanarInfoFF G w μ isAnchor p).PosDef := by
  have hp_anch :=
    coplanarAnchorAngleDispFun_eq_zero_of_isInfinitesimallyCoplanarAnchorAngleDispRigid G hrig
  rw [coplanarAnchorAngleDispFun_eq_zero_iff] at hp_anch
  have hp_disp : coplanarDispFun G μ p = 0 := hp_anch.2
  have hloc : IsCoplanarLocalizable G μ isAnchor p := by
    rw [isCoplanarLocalizable_iff_forall_anchor_ne_zero_rigidityMap G w μ isAnchor hp_disp]
    intro δp hker hne
    by_contra hanc
    push Not at hanc
    rw [hrig.1] at hker
    exact hne (trivialMotionSubspace_eq_zero_on_anchors_of_not_collinear (Set.Subset.refl _)
      hanc_nc hker hanc)
  have hunit := (isCoplanarLocalizable_iff_isUnit_coplanarInfoFF G w μ isAnchor hp_disp).mp hloc
  exact ⟨hloc, hunit, coplanarInfoFF_posDef_of_isUnit G w μ isAnchor p hunit⟩

end LineReflectionAndLemma6

/-! ### Explicit 6-Node 2-D Localizable Network Construction (`localizable.pdf`) -/

section FigMotiaaConstruction

/-- Anchor predicate for the 6-node 2-D construction (`0, 1, 2` anchors, `3, 4, 5` free). -/
def figMotiaaAnchors (v : Fin 6) : Prop :=
  v.val < 3

/-- Decidability of `figMotiaaAnchors`. -/
instance instDecidablePredFigMotiaaAnchors : DecidablePred figMotiaaAnchors :=
  fun v => inferInstanceAs (Decidable (v.val < 3))

/-- Planar 6-node positions embedded in the $z = 0$ plane: `p₀=(1,0,0), p₁=(3,0,0),
p₂=(2,1,0), p₃=(3,1/2,0), p₄=(4,1/10,0), p₅=(19/5,7/25,0)`. -/
noncomputable def figMotiaaPoints : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![3, 0, 0]
  | 2 => WithLp.toLp 2 ![2, 1, 0]
  | 3 => WithLp.toLp 2 ![3, 1 / 2, 0]
  | 4 => WithLp.toLp 2 ![4, 1 / 10, 0]
  | 5 => WithLp.toLp 2 ![19 / 5, 7 / 25, 0]

/-- Boolean adjacency predicate for the 6-node 2-D network graph. -/
def figMotiaaEdge (u v : Fin 6) : Bool :=
  u != v &&
  ((u.val < 3 && v.val < 3) ||
   (u == 3 && v.val < 3) || (v == 3 && u.val < 3) ||
   (u == 4 && (v == 0 || v == 1 || v == 3)) || (v == 4 && (u == 0 || u == 1 || u == 3)) ||
   (u == 5 && (v == 1 || v == 3 || v == 4)) || (v == 5 && (u == 1 || u == 3 || u == 4)))

/-- Graph of the 6-node 2-D network: anchor triangle `{0, 1, 2}`, node `3` adjacent to
`{0, 1, 2}`, node `4` adjacent to `{0, 1, 3}`, and node `5` adjacent to `{1, 3, 4}`. -/
def figMotiaaGraph : SimpleGraph (Fin 6) where
  Adj u v := figMotiaaEdge u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

/-- Decidability of adjacency in `figMotiaaGraph`. -/
instance instDecidableRelFigMotiaaGraphAdj : DecidableRel figMotiaaGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (figMotiaaEdge u v = true))

/-- Every node of `figMotiaaPoints` lies in the $z = 0$ coordinate plane. -/
theorem figMotiaaPoints_mem_xyPlane (v : Fin 6) :
    figMotiaaPoints v ∈ affinePlane (EuclideanSpace.single 2 1) 0 := by
  rw [mem_affinePlane, EuclideanSpace.inner_single_right]
  fin_cases v <;> simp [figMotiaaPoints]

/-- Explicit coplanar displacement weights for `figMotiaaGraph`, assigning `(1, -3, -2)` to
`(3, 0, 1, 2)`, `(5, -13, -2)` to `(4, 0, 1, 3)`, and `(1, -2, -4)` to `(5, 1, 3, 4)`
(and valid canonical coplanar weights on all other tuples). -/
noncomputable def figMotiaaDispWeights (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) : Fin 3 → ℝ :=
  if t = (3, 0, 1, 2) then ![1, -3, -2]
  else if t = (4, 0, 1, 3) then ![5, -13, -2]
  else if t = (5, 1, 3, 4) then ![1, -2, -4]
  else Classical.choose (exists_isCoplanarDispConstraint_of_coplanar
    (p := figMotiaaPoints) (i := t.1) (j := t.2.1) (k := t.2.2.1) (h := t.2.2.2)
    (b := EuclideanSpace.single 2 1) (c := 0)
    (by intro h0; simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h0)
    (fun v _ => figMotiaaPoints_mem_xyPlane v))

/-- The three anchor nodes `{0, 1, 2}` of `figMotiaaPoints` are non-collinear. -/
theorem figMotiaaPoints_anchors_not_collinear :
    ¬ Collinear ℝ (figMotiaaPoints '' {v | figMotiaaAnchors v}) := by
  intro hcol
  have hcol3 : Collinear ℝ ({figMotiaaPoints 0, figMotiaaPoints 1,
      figMotiaaPoints 2} : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine hcol.subset ?_
    rintro _ (rfl | rfl | rfl) <;> refine ⟨_, ?_, rfl⟩ <;> simp [figMotiaaAnchors]
  obtain ⟨d, hd⟩ := (collinear_iff_of_mem (Set.mem_insert (figMotiaaPoints 0) _)).mp hcol3
  obtain ⟨r1, hr1⟩ := hd (figMotiaaPoints 1) (by simp)
  obtain ⟨r2, hr2⟩ := hd (figMotiaaPoints 2) (by simp)
  have h1x := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hr1
  have h1y := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hr1
  have h2x := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hr2
  have h2y := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hr2
  simp only [figMotiaaPoints, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    at h1x h1y h2x h2y
  rcases mul_eq_zero.mp h1y.symm with rfl | hd1
  · linarith
  · simp [hd1] at h2y

/-- `figMotiaaPoints` is a coplanar non-collinear network. -/
theorem figMotiaaPoints_isCoplanarNetwork : IsCoplanarNetwork figMotiaaPoints :=
  ⟨⟨EuclideanSpace.single 2 1,
    fun h0 => by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h0,
    0, by rintro _ ⟨v, rfl⟩; exact figMotiaaPoints_mem_xyPlane v⟩,
   fun hcol => figMotiaaPoints_anchors_not_collinear
    (hcol.subset (Set.image_subset_range _ _))⟩

/-- Equations `\eqref{lo1}`–`\eqref{lo3}` hold for `figMotiaaPoints`. -/
theorem figMotiaaPoints_eq_lo1_lo3 :
    figMotiaaPoints 3 = (-1 / 4 : ℝ) • figMotiaaPoints 0 + (3 / 4 : ℝ) • figMotiaaPoints 1 +
      (1 / 2 : ℝ) • figMotiaaPoints 2 ∧
    figMotiaaPoints 4 = (-1 / 2 : ℝ) • figMotiaaPoints 0 + (13 / 10 : ℝ) • figMotiaaPoints 1 +
      (1 / 5 : ℝ) • figMotiaaPoints 3 ∧
    figMotiaaPoints 5 = (-1 / 5 : ℝ) • figMotiaaPoints 1 + (2 / 5 : ℝ) • figMotiaaPoints 3 +
      (4 / 5 : ℝ) • figMotiaaPoints 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext a <;> fin_cases a <;> simp [figMotiaaPoints] <;> norm_num

private lemma two_le_card_pair {α : Type*} {s : Finset α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : 2 ≤ s.card := by
  classical
  have hsub : ({a, b} : Finset α) ⊆ s :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  simpa [Finset.card_pair hab] using Finset.card_le_card hsub

private lemma three_le_card_triple {α : Type*} {s : Finset α} {a b c : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ s.card := by
  classical
  have hsub : ({a, b, c} : Finset α) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset α).card = 3 := by
    simp [Finset.card_insert_of_notMem, hab, hac, hbc]
  exact hcard ▸ Finset.card_le_card hsub

/-- `figMotiaaGraph`, `figMotiaaAnchors`, and `figMotiaaPoints` satisfy Assumption 3. -/
theorem figMotiaa_assump :
    IsCoplanarLocNetworkAssump figMotiaaGraph figMotiaaAnchors figMotiaaPoints := by
  refine ⟨fun u v h => ?_, ?_, ?_⟩
  · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    fin_cases u <;> fin_cases v <;>
      simp only [figMotiaaPoints, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1 <;>
      first | rfl | (norm_num at h0; done) | norm_num at h1
  · intro i hi
    fin_cases i
    · exact two_le_card_pair (a := 1) (b := 2)
        (Finset.mem_filter.mpr ⟨(figMotiaaGraph.mem_neighborFinset 0 1).mpr (by decide), by decide⟩)
        (Finset.mem_filter.mpr ⟨(figMotiaaGraph.mem_neighborFinset 0 2).mpr (by decide), by decide⟩)
        (by decide)
    · exact two_le_card_pair (a := 0) (b := 2)
        (Finset.mem_filter.mpr ⟨(figMotiaaGraph.mem_neighborFinset 1 0).mpr (by decide), by decide⟩)
        (Finset.mem_filter.mpr ⟨(figMotiaaGraph.mem_neighborFinset 1 2).mpr (by decide), by decide⟩)
        (by decide)
    · exact two_le_card_pair (a := 0) (b := 1)
        (Finset.mem_filter.mpr ⟨(figMotiaaGraph.mem_neighborFinset 2 0).mpr (by decide), by decide⟩)
        (Finset.mem_filter.mpr ⟨(figMotiaaGraph.mem_neighborFinset 2 1).mpr (by decide), by decide⟩)
        (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  · intro i hi
    fin_cases i
    · exact absurd (by decide : figMotiaaAnchors 0) hi
    · exact absurd (by decide : figMotiaaAnchors 1) hi
    · exact absurd (by decide : figMotiaaAnchors 2) hi
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact three_le_card_triple (a := 0) (b := 1) (c := 2)
        ((figMotiaaGraph.mem_neighborFinset 3 0).mpr (by decide))
        ((figMotiaaGraph.mem_neighborFinset 3 1).mpr (by decide))
        ((figMotiaaGraph.mem_neighborFinset 3 2).mpr (by decide))
        (by decide) (by decide) (by decide)
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact three_le_card_triple (a := 0) (b := 1) (c := 3)
        ((figMotiaaGraph.mem_neighborFinset 4 0).mpr (by decide))
        ((figMotiaaGraph.mem_neighborFinset 4 1).mpr (by decide))
        ((figMotiaaGraph.mem_neighborFinset 4 3).mpr (by decide))
        (by decide) (by decide) (by decide)
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact three_le_card_triple (a := 1) (b := 3) (c := 4)
        ((figMotiaaGraph.mem_neighborFinset 5 1).mpr (by decide))
        ((figMotiaaGraph.mem_neighborFinset 5 3).mpr (by decide))
        ((figMotiaaGraph.mem_neighborFinset 5 4).mpr (by decide))
        (by decide) (by decide) (by decide)

/-- All tuples satisfy `IsCoplanarDispConstraint` under `figMotiaaDispWeights`, and
`coplanarDispFun figMotiaaGraph figMotiaaDispWeights figMotiaaPoints = 0`. -/
theorem figMotiaa_coplanarDispFun_eq_zero :
    (∀ t, IsCoplanarDispConstraint figMotiaaPoints t.1 t.2.1 t.2.2.1 t.2.2.2
        (figMotiaaDispWeights t)) ∧
      coplanarDispFun figMotiaaGraph figMotiaaDispWeights figMotiaaPoints = 0 := by
  have hall : ∀ t, IsCoplanarDispConstraint figMotiaaPoints t.1 t.2.1 t.2.2.1 t.2.2.2
      (figMotiaaDispWeights t) := by
    intro t
    dsimp only [figMotiaaDispWeights]
    split_ifs with h1 h2 h3
    · subst h1
      refine ⟨?_, fun h0 => by simpa using congrArg (· (0 : Fin 3)) h0⟩
      ext a; fin_cases a <;> simp [figMotiaaPoints] <;> norm_num
    · subst h2
      refine ⟨?_, fun h0 => by simpa using congrArg (· (0 : Fin 3)) h0⟩
      ext a; fin_cases a <;> simp [figMotiaaPoints] <;> norm_num
    · subst h3
      refine ⟨?_, fun h0 => by simpa using congrArg (· (0 : Fin 3)) h0⟩
      ext a; fin_cases a <;> simp [figMotiaaPoints] <;> norm_num
    · exact Classical.choose_spec (exists_isCoplanarDispConstraint_of_coplanar
        (p := figMotiaaPoints) (i := t.1) (j := t.2.1) (k := t.2.2.1) (h := t.2.2.2)
        (b := EuclideanSpace.single 2 1) (c := 0)
        (by intro h0; simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h0)
        (fun v _ => figMotiaaPoints_mem_xyPlane v))
  refine ⟨hall, ?_⟩
  rw [coplanarDispFun_eq_zero_iff]
  intro t _
  exact (hall t).1

/-- The 6-node 2-D network construction is coplanarly localizable (and `coplanarInfoFF` is
nonsingular and positive definite for any `w`). -/
theorem figMotiaa_isCoplanarLocalizable (w : Fin 6 × Fin 6 × Fin 6 → ℝ × ℝ) :
    IsCoplanarLocalizable figMotiaaGraph figMotiaaDispWeights figMotiaaAnchors figMotiaaPoints ∧
      IsUnit (coplanarInfoFF figMotiaaGraph w figMotiaaDispWeights
        figMotiaaAnchors figMotiaaPoints) ∧
      (coplanarInfoFF figMotiaaGraph w figMotiaaDispWeights
        figMotiaaAnchors figMotiaaPoints).PosDef := by
  have hdisp0 := figMotiaa_coplanarDispFun_eq_zero.2
  have hloc : IsCoplanarLocalizable figMotiaaGraph figMotiaaDispWeights figMotiaaAnchors
      figMotiaaPoints := by
    rw [isCoplanarLocalizable_iff_eq_of_sol _ _ hdisp0]
    intro pHat ⟨hp_disp, hp_anc⟩
    rw [coplanarDispFun_eq_zero_iff] at hp_disp
    have hmem3 : (3, 0, 1, 2) ∈ coplanarDispTupleFinset figMotiaaGraph := by
      rw [mem_coplanarDispTupleFinset]; decide
    have hmem4 : (4, 0, 1, 3) ∈ coplanarDispTupleFinset figMotiaaGraph := by
      rw [mem_coplanarDispTupleFinset]; decide
    have hmem5 : (5, 1, 3, 4) ∈ coplanarDispTupleFinset figMotiaaGraph := by
      rw [mem_coplanarDispTupleFinset]; decide
    have h3eq := hp_disp (3, 0, 1, 2) hmem3
    have h4eq := hp_disp (4, 0, 1, 3) hmem4
    have h5eq := hp_disp (5, 1, 3, 4) hmem5
    have hw3 : figMotiaaDispWeights (3, 0, 1, 2) = ![1, -3, -2] := by
      simp [figMotiaaDispWeights]
    have hw4 : figMotiaaDispWeights (4, 0, 1, 3) = ![5, -13, -2] := by
      simp [figMotiaaDispWeights]
    have hw5 : figMotiaaDispWeights (5, 1, 3, 4) = ![1, -2, -4] := by
      simp [figMotiaaDispWeights]
    rw [hw3] at h3eq
    rw [hw4] at h4eq
    rw [hw5] at h5eq
    have ha0 := hp_anc 0 (by simp [figMotiaaAnchors])
    have ha1 := hp_anc 1 (by simp [figMotiaaAnchors])
    have ha2 := hp_anc 2 (by simp [figMotiaaAnchors])
    have hp3 : pHat 3 = figMotiaaPoints 3 := by
      ext a
      have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x a) h3eq
      simp only [coplanarDispVecEval_def, ha0, ha1, ha2, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hc
      fin_cases a <;> simp [figMotiaaPoints, WithLp.ofLp_toLp] at hc ⊢ <;> linarith
    have hp4 : pHat 4 = figMotiaaPoints 4 := by
      ext a
      have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x a) h4eq
      simp only [coplanarDispVecEval_def, ha0, ha1, hp3, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hc
      fin_cases a <;> simp [figMotiaaPoints, WithLp.ofLp_toLp] at hc ⊢ <;> linarith
    have hp5 : pHat 5 = figMotiaaPoints 5 := by
      ext a
      have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x a) h5eq
      simp only [coplanarDispVecEval_def, ha1, hp3, hp4, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hc
      fin_cases a <;> simp [figMotiaaPoints, WithLp.ofLp_toLp] at hc ⊢ <;> linarith
    ext v a
    fin_cases v
    · exact congrArg (· a) ha0
    · exact congrArg (· a) ha1
    · exact congrArg (· a) ha2
    · exact congrArg (· a) hp3
    · exact congrArg (· a) hp4
    · exact congrArg (· a) hp5
  have hunit := (isCoplanarLocalizable_iff_isUnit_coplanarInfoFF figMotiaaGraph w
    figMotiaaDispWeights figMotiaaAnchors hdisp0).mp hloc
  exact ⟨hloc, hunit, coplanarInfoFF_posDef_of_isUnit figMotiaaGraph w figMotiaaDispWeights
    figMotiaaAnchors figMotiaaPoints hunit⟩

end FigMotiaaConstruction

end Papers.arxiv_2312_11888
