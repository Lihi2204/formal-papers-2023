/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bonorino, Giovanni Nunes, Álvaro
   Ramos, Jaime Ripoll, Lisandra Sauer, Miriam Telichevesky, "On the non-parabolicity of
   $Sol_3$", arXiv:2312.16302, https://arxiv.org/abs/2312.16302. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.HomogeneousPseudoRiemannian.IsometryAction
public import PaperLib.Geometry.Riemannian.BarrierParabolicity
public import Papers.arxiv_2312_16302.MetricClassification
public import Papers.arxiv_2312_16302.SubmersionLaplacian

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Non-Parabolicity of `Sol_3` and Main Theorem

This module proves Theorem 1 (`thmmain`) and the accompanying Kazdan positive-harmonic Liouville
remark from Bonorino--Nunes--Ramos--Ripoll--Sauer--Telichevesky (`arXiv:2312.16302`), using only
standard Lean axioms:

* `solHarmonicFn`: the explicit lift `u ∘ P` of the drift-harmonic function
  `driftHarmonicSolution` along `projHypGen a : SemidirectR2R (solMatrix a) → ℍ²`.
* `isHarmonic_solHarmonicFn`, `solHarmonicFn_pos`, `solHarmonicFn_nonconstant`: `solHarmonicFn a`
  is smooth (`C^∞` / `C²`), strictly positive, satisfies `Δ (solHarmonicFn a) = 0`, takes value
  `1` at `(0, 0, 0)` and strictly less than `1` at `(0, 0, -log 2)`, and hence is non-constant.
* `not_hasPositiveHarmonicLiouville_semidirectSolMatrix`, `not_isParabolic_semidirectSolMatrix`,
  `not_hasPositiveHarmonicLiouville_tauCetiSol`, `not_isParabolic_tauCetiSol`: both
  `SemidirectR2R (solMatrix a)` (for all `a : ℝ`) and canonical `TauCeti.Sol` fail the
  positive-harmonic Liouville property and are non-parabolic.
* `not_hasPositiveHarmonicLiouville_of_iso_semidirectSol`,
  `not_isParabolic_of_iso_semidirectSol`, `not_hasPositiveHarmonicLiouville_of_iso_tauCetiSol`,
  `not_isParabolic_of_iso_tauCetiSol` (**Theorem 1**): every metric Lie group `(G, g)`
  isomorphic as a Lie group to `Sol_3` (`SemidirectR2R (solMatrix 0)` or `TauCeti.Sol`) fails
  the positive-harmonic Liouville property and is non-parabolic.
* `semidirectZero_minkowskiIso`, `semidirectZero_minkowskiIsomHom`: explicit realization of
  `SemidirectR2R (solMatrix 0)` (and hence `TauCeti.Sol`) as a continuous faithful group
  homomorphism into the connected identity component of the isometry group of the Minkowski plane
  `(ℝ × ℝ, minkowskiPlaneMetric)` (acting transitively on `ℝ × ℝ` by area-preserving hyperbolic
  affine isometries), together with non-vacuity witnesses on `TauCeti.Sol` and
  `SemidirectR2R (solMatrix 1)`.
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2312_16302

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "J3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "H2" => TauCeti.UpperHalfSpace ℝ
local notation "P2" => WithLp 2 (ℝ × ℝ)
local notation "JH" => 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
local notation "JM" => 𝓘(ℝ, ℝ × ℝ)

/-! ### Part 1: The explicit positive non-constant harmonic function `ũ = u ∘ P` on `Sol_3` -/

/-- The lifted function `ũ = u ∘ P : SemidirectR2R (solMatrix a) → ℝ`, where `u` is
`driftHarmonicSolution` on `ℍ²` and `P(x, y, z) = (y, e^{-z})`. -/
def solHarmonicFn (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) : ℝ :=
  driftHarmonicSolution (projHypGen a p)

/-- Definitional formula for `solHarmonicFn`. -/
theorem solHarmonicFn_def (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    solHarmonicFn a p = driftHarmonicSolution (projHypGen a p) := by rfl

private lemma contMDiff_projHypGen (a : ℝ) : ContMDiff J3 JH ∞ (projHypGen a) := by
  refine TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.mp ?_
  let coord : E3 → P2 := fun v ↦ WithLp.toLp 2 (v 1, Real.exp (-v 2))
  have hcomp : TauCeti.UpperHalfSpace.coe ∘ projHypGen a =
      coord ∘ TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix a) := by
    funext p
    rw [Function.comp_apply, Function.comp_apply, TauCeti.SemidirectR2R.coe_toVecDiffeomorph,
      coe_projHypGen]
    change WithLp.toLp 2 (p.y, Real.exp (-p.z)) =
      WithLp.toLp 2 (TauCeti.SemidirectR2R.toVec (solMatrix a) p 1,
        Real.exp (-(TauCeti.SemidirectR2R.toVec (solMatrix a) p 2)))
    rw [← TauCeti.SemidirectR2R.mk_x_y_z p, TauCeti.SemidirectR2R.toVec_mk,
      TauCeti.SemidirectR2R.y_mk, TauCeti.SemidirectR2R.z_mk]
    rfl
  have hcoord : ContDiff ℝ ∞ coord := by
    let p1 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    let p2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    have hcd : ContDiff ℝ ∞ (fun v : E3 ↦ (p1 v, Real.exp (-p2 v))) :=
      p1.contDiff.prodMk (Real.contDiff_exp.comp p2.contDiff.neg)
    have hcomp_eq : coord =
        (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv ∘
          fun v : E3 ↦ (p1 v, Real.exp (-p2 v)) := rfl
    rw [hcomp_eq]
    exact ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hcd).of_le
      (by simp)
  rw [hcomp]
  exact hcoord.contMDiff.comp (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix a)).contMDiff

/-- The lifted function `solHarmonicFn a` is `C²` on `SemidirectR2R (solMatrix a)`. -/
theorem contMDiff_solHarmonicFn (a : ℝ) : ContMDiff J3 𝓘(ℝ) 2 (solHarmonicFn a) :=
  contMDiff_driftHarmonicSolution.comp ((contMDiff_projHypGen a).of_le (by simp))

/-- The lifted function `solHarmonicFn a` is strictly positive everywhere. -/
theorem solHarmonicFn_pos (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a)) :
    0 < solHarmonicFn a p :=
  driftHarmonicSolution_pos (projHypGen a p)

/-- Pointwise vanishing of the Laplace--Beltrami operator of `solHarmonicFn a`. -/
theorem laplaceBeltrami_solHarmonicFn_eq_zero (a : ℝ)
    (p : TauCeti.SemidirectR2R (solMatrix a)) :
    TauCeti.Manifold.laplaceBeltrami J3 (solHarmonicFn a) p = 0 := by
  have heq : solHarmonicFn a = driftHarmonicSolution ∘ projHypGen a := funext (solHarmonicFn_def a)
  rw [heq, laplaceBeltrami_liftGen_eq_driftOperator a contMDiff_driftHarmonicSolution p,
    driftOperator_driftHarmonicSolution]

/-- The lifted function `solHarmonicFn a` is harmonic on `SemidirectR2R (solMatrix a)` in the
canonical sense of `TauCeti.Manifold.IsHarmonic`. -/
theorem isHarmonic_solHarmonicFn (a : ℝ) :
    TauCeti.Manifold.IsHarmonic J3 (solHarmonicFn a) :=
  ⟨contMDiff_solHarmonicFn a, laplaceBeltrami_solHarmonicFn_eq_zero a⟩

/-- Value at the identity element `1 = (0, 0, 0)`: `solHarmonicFn a 1 = 1`. -/
theorem solHarmonicFn_origin (a : ℝ) :
    solHarmonicFn a (1 : TauCeti.SemidirectR2R (solMatrix a)) = 1 := by
  have hproj : projHypGen a (1 : TauCeti.SemidirectR2R (solMatrix a)) = hypOrigin := by
    apply TauCeti.UpperHalfSpace.ext_fst_height
    · rw [coe_projHypGen, coe_hypOrigin]
      simp [TauCeti.SemidirectR2R.y_one]
    · rw [height_projHypGen, height_hypOrigin]
      simp [TauCeti.SemidirectR2R.z_one]
  rw [solHarmonicFn_def, hproj, driftHarmonicSolution_origin]

/-- At `(0, 0, -log 2)`, which projects to `(0, 2) ∈ ℍ²`, `solHarmonicFn a` is strictly less
than `1`. -/
theorem solHarmonicFn_neg_log_two_lt_one (a : ℝ) :
    solHarmonicFn a (TauCeti.SemidirectR2R.mk 0 0 (-Real.log 2)) < 1 := by
  have hproj : projHypGen a (TauCeti.SemidirectR2R.mk 0 0 (-Real.log 2)) =
      hypMk 0 2 (by norm_num) := by
    apply TauCeti.UpperHalfSpace.ext_fst_height
    · rw [coe_projHypGen, coe_hypMk]
      simp
    · rw [height_projHypGen, height_hypMk]
      simp [Real.exp_log]
  rw [solHarmonicFn_def, hproj]
  exact driftHarmonicSolution_two_lt_one

/-- `solHarmonicFn a` is non-constant on `SemidirectR2R (solMatrix a)` for every `a : ℝ`. -/
theorem solHarmonicFn_nonconstant (a : ℝ) :
    ∃ p q : TauCeti.SemidirectR2R (solMatrix a), solHarmonicFn a p ≠ solHarmonicFn a q :=
  ⟨1, TauCeti.SemidirectR2R.mk 0 0 (-Real.log 2), by
    rw [solHarmonicFn_origin]
    exact ne_of_gt (solHarmonicFn_neg_log_two_lt_one a)⟩

/-! ### Part 2: Non-parabolicity of `SemidirectR2R (solMatrix a)`, `TauCeti.Sol`, and Theorem 1 -/

/-- `SemidirectR2R (solMatrix a)` endowed with its canonical left-invariant metric fails the
positive-harmonic Liouville property for every `a : ℝ`. -/
theorem not_hasPositiveHarmonicLiouville_semidirectSolMatrix (a : ℝ) :
    ¬ TauCeti.Manifold.HasPositiveHarmonicLiouville J3 (TauCeti.SemidirectR2R (solMatrix a)) :=
  TauCeti.Manifold.not_hasPositiveHarmonicLiouville_of_isHarmonic
    (isHarmonic_solHarmonicFn a) (solHarmonicFn_pos a) (solHarmonicFn_nonconstant a)

/-- `SemidirectR2R (solMatrix a)` endowed with its canonical left-invariant metric is non-parabolic
for every `a : ℝ`. -/
theorem not_isParabolic_semidirectSolMatrix (a : ℝ) :
    ¬ TauCeti.Manifold.IsParabolic J3 (TauCeti.SemidirectR2R (solMatrix a)) :=
  fun hpar ↦ not_hasPositiveHarmonicLiouville_semidirectSolMatrix a
    hpar.hasPositiveHarmonicLiouville

/-- Canonical `TauCeti.Sol` fails the positive-harmonic Liouville property. -/
theorem not_hasPositiveHarmonicLiouville_tauCetiSol :
    ¬ TauCeti.Manifold.HasPositiveHarmonicLiouville 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol := by
  rw [← TauCeti.Manifold.hasPositiveHarmonicLiouville_iff_of_riemannianIsometry
    semidirectZero_iso_tauCetiSol]
  exact not_hasPositiveHarmonicLiouville_semidirectSolMatrix 0

/-- Canonical `TauCeti.Sol` is non-parabolic. -/
theorem not_isParabolic_tauCetiSol :
    ¬ TauCeti.Manifold.IsParabolic 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol :=
  fun hpar ↦ not_hasPositiveHarmonicLiouville_tauCetiSol hpar.hasPositiveHarmonicLiouville

/-- **Theorem 1 (`thmmain`, Kazdan Liouville form)**: every metric Lie group `(G, g)` isomorphic as
a Lie group to `SemidirectR2R (solMatrix 0)` fails the positive-harmonic Liouville property. -/
theorem not_hasPositiveHarmonicLiouville_of_iso_semidirectSol
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup J ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun x : G ↦ TangentSpace J x)]
    (hLeft : ∀ (g x : G) (v w : TangentSpace J x),
      inner ℝ (mfderiv J J (g * ·) x v) (mfderiv J J (g * ·) x w) = inner ℝ v w)
    (Φ : TauCeti.SemidirectR2R (solMatrix 0) ≃ₘ^∞⟮J3, J⟯ G)
    (hΦ_mul : ∀ p q : TauCeti.SemidirectR2R (solMatrix 0), Φ (p * q) = Φ p * Φ q) :
    ¬ TauCeti.Manifold.HasPositiveHarmonicLiouville J G := by
  obtain ⟨a, c, Ψ, -, hc, -, hΨ_hom⟩ := sol3_leftInvariantMetric_classification hLeft Φ hΦ_mul
  rw [← TauCeti.Manifold.hasPositiveHarmonicLiouville_iff_of_homothety Ψ hc hΨ_hom]
  exact not_hasPositiveHarmonicLiouville_semidirectSolMatrix a

/-- **Theorem 1 (`thmmain`)**: every metric Lie group `(G, g)` isomorphic as a Lie group to
`SemidirectR2R (solMatrix 0)` is non-parabolic. -/
theorem not_isParabolic_of_iso_semidirectSol
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup J ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun x : G ↦ TangentSpace J x)]
    (hLeft : ∀ (g x : G) (v w : TangentSpace J x),
      inner ℝ (mfderiv J J (g * ·) x v) (mfderiv J J (g * ·) x w) = inner ℝ v w)
    (Φ : TauCeti.SemidirectR2R (solMatrix 0) ≃ₘ^∞⟮J3, J⟯ G)
    (hΦ_mul : ∀ p q : TauCeti.SemidirectR2R (solMatrix 0), Φ (p * q) = Φ p * Φ q) :
    ¬ TauCeti.Manifold.IsParabolic J G :=
  fun hpar ↦ not_hasPositiveHarmonicLiouville_of_iso_semidirectSol hLeft Φ hΦ_mul
    hpar.hasPositiveHarmonicLiouville

/-- **Theorem 1 (`thmmain`, Kazdan Liouville form, `TauCeti.Sol` form)**: every metric Lie group
`(G, g)` isomorphic as a Lie group to `TauCeti.Sol` fails the positive-harmonic Liouville
property. -/
theorem not_hasPositiveHarmonicLiouville_of_iso_tauCetiSol
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup J ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun x : G ↦ TangentSpace J x)]
    (hLeft : ∀ (g x : G) (v w : TangentSpace J x),
      inner ℝ (mfderiv J J (g * ·) x v) (mfderiv J J (g * ·) x w) = inner ℝ v w)
    (Φ : TauCeti.Sol ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), J⟯ G)
    (hΦ_mul : ∀ p q : TauCeti.Sol, Φ (p * q) = Φ p * Φ q) :
    ¬ TauCeti.Manifold.HasPositiveHarmonicLiouville J G := by
  obtain ⟨a, c, Ψ, -, hc, -, hΨ_hom⟩ :=
    tauCetiSol_leftInvariantMetric_classification hLeft Φ hΦ_mul
  rw [← TauCeti.Manifold.hasPositiveHarmonicLiouville_iff_of_homothety Ψ hc hΨ_hom]
  exact not_hasPositiveHarmonicLiouville_semidirectSolMatrix a

/-- **Theorem 1 (`thmmain`, `TauCeti.Sol` form)**: every metric Lie group `(G, g)` isomorphic as a
Lie group to `TauCeti.Sol` is non-parabolic. -/
theorem not_isParabolic_of_iso_tauCetiSol
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup J ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun x : G ↦ TangentSpace J x)]
    (hLeft : ∀ (g x : G) (v w : TangentSpace J x),
      inner ℝ (mfderiv J J (g * ·) x v) (mfderiv J J (g * ·) x w) = inner ℝ v w)
    (Φ : TauCeti.Sol ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), J⟯ G)
    (hΦ_mul : ∀ p q : TauCeti.Sol, Φ (p * q) = Φ p * Φ q) :
    ¬ TauCeti.Manifold.IsParabolic J G :=
  fun hpar ↦ not_hasPositiveHarmonicLiouville_of_iso_tauCetiSol hLeft Φ hΦ_mul
    hpar.hasPositiveHarmonicLiouville

/-! ### Part 3: Realization of `Sol_3` as the identity isometry group of the Minkowski plane -/

private def minkowskiActionMap (p : TauCeti.SemidirectR2R (solMatrix 0)) (w : ℝ × ℝ) :
    ℝ × ℝ :=
  let u := (w.1 + w.2) / 2
  let v := (w.1 - w.2) / 2
  let u' := Real.exp p.z * u + p.x
  let v' := Real.exp (-p.z) * v + p.y
  (u' + v', u' - v')

private lemma minkowskiActionMap_apply (p : TauCeti.SemidirectR2R (solMatrix 0)) (w : ℝ × ℝ) :
    minkowskiActionMap p w =
      (Real.cosh p.z * w.1 + Real.sinh p.z * w.2 + (p.x + p.y),
       Real.sinh p.z * w.1 + Real.cosh p.z * w.2 + (p.x - p.y)) := by
  dsimp only [minkowskiActionMap]
  have h1 : Real.exp p.z = Real.cosh p.z + Real.sinh p.z := (Real.cosh_add_sinh p.z).symm
  have h2 : Real.exp (-p.z) = Real.cosh p.z - Real.sinh p.z := (Real.cosh_sub_sinh p.z).symm
  ext <;> simp only [] <;> rw [h1, h2] <;> ring

private def minkowskiLinCLM (z : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (LinearMap.mk
    (AddHom.mk
      (fun w : ℝ × ℝ ↦ (Real.cosh z * w.1 + Real.sinh z * w.2,
        Real.sinh z * w.1 + Real.cosh z * w.2))
      (fun u v ↦ by ext <;> dsimp only [] <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring))
    (fun r u ↦ by
      ext <;> dsimp only [] <;>
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring)
    ).toContinuousLinearMap

private lemma minkowskiLinCLM_apply (z : ℝ) (w : ℝ × ℝ) :
    minkowskiLinCLM z w =
      (Real.cosh z * w.1 + Real.sinh z * w.2, Real.sinh z * w.1 + Real.cosh z * w.2) := rfl

private lemma minkowskiActionMap_eq_affine (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    minkowskiActionMap p = fun w : ℝ × ℝ ↦ minkowskiLinCLM p.z w + (p.x + p.y, p.x - p.y) :=
  funext fun w ↦ by rw [minkowskiActionMap_apply, minkowskiLinCLM_apply]; rfl

private lemma minkowskiActionMap_one (w : ℝ × ℝ) :
    minkowskiActionMap (1 : TauCeti.SemidirectR2R (solMatrix 0)) w = w := by
  rw [minkowskiActionMap_apply]
  simp [TauCeti.SemidirectR2R.x_one, TauCeti.SemidirectR2R.y_one, TauCeti.SemidirectR2R.z_one]

private lemma minkowskiActionMap_mul (p q : TauCeti.SemidirectR2R (solMatrix 0)) (w : ℝ × ℝ) :
    minkowskiActionMap (p * q) w = minkowskiActionMap p (minkowskiActionMap q w) := by
  dsimp only [minkowskiActionMap]
  simp only [solMatrix_mul_x, solMatrix_mul_y, solMatrix_mul_z, zero_mul, add_zero]
  have hadd : ∀ u v : ℝ, ((u + v) + (u - v)) / 2 = u := fun u v ↦ by ring
  have hsub : ∀ u v : ℝ, ((u + v) - (u - v)) / 2 = v := fun u v ↦ by ring
  rw [hadd, hsub, Real.exp_add, Real.exp_neg, Real.exp_add, Real.exp_neg, Real.exp_neg]
  ext <;> dsimp only [] <;> ring

private lemma contDiff_minkowskiActionMap (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    ContDiff ℝ ∞ (minkowskiActionMap p) := by
  rw [minkowskiActionMap_eq_affine]
  exact (((minkowskiLinCLM p.z).contDiff.add contDiff_const : ContDiff ℝ ω _)).of_le (by simp)

/-- Each element `p ∈ SemidirectR2R (solMatrix 0)` induces a smooth affine pseudo-Riemannian
isometry of the Minkowski plane `(ℝ × ℝ, minkowskiPlaneMetric)` acting by hyperbolic boost and
translation in light-cone coordinates. -/
def semidirectZero_minkowskiIso (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    TauCeti.Manifold.minkowskiPlaneMetric.PseudoIsom where
  toFun := minkowskiActionMap p
  invFun := minkowskiActionMap p⁻¹
  left_inv w := by rw [← minkowskiActionMap_mul, inv_mul_cancel, minkowskiActionMap_one]
  right_inv w := by rw [← minkowskiActionMap_mul, mul_inv_cancel, minkowskiActionMap_one]
  contMDiff_toFun := (contDiff_minkowskiActionMap p).contMDiff
  contMDiff_invFun := (contDiff_minkowskiActionMap p⁻¹).contMDiff
  apply_mfderiv' w u v := by
    let d : (ℝ × ℝ) ≃ₘ^∞⟮JM, JM⟯ (ℝ × ℝ) :=
      { toFun := minkowskiActionMap p
        invFun := minkowskiActionMap p⁻¹
        left_inv := fun z ↦ by
          rw [← minkowskiActionMap_mul, inv_mul_cancel, minkowskiActionMap_one]
        right_inv := fun z ↦ by
          rw [← minkowskiActionMap_mul, mul_inv_cancel, minkowskiActionMap_one]
        contMDiff_toFun := (contDiff_minkowskiActionMap p).contMDiff
        contMDiff_invFun := (contDiff_minkowskiActionMap p⁻¹).contMDiff }
    have hfd : HasFDerivAt (minkowskiActionMap p) (minkowskiLinCLM p.z) w := by
      rw [minkowskiActionMap_eq_affine]
      exact (minkowskiLinCLM p.z).hasFDerivAt.add_const (p.x + p.y, p.x - p.y)
    have hcoe_d : (d : (ℝ × ℝ) → (ℝ × ℝ)) = minkowskiActionMap p := rfl
    let u' : ℝ × ℝ := u
    let v' : ℝ × ℝ := v
    have hmf_eq : ∀ z : TangentSpace JM w,
        (mfderiv JM JM d w z : ℝ × ℝ) = minkowskiLinCLM p.z (z : ℝ × ℝ) := fun z ↦ by
      rw [hcoe_d, mfderiv_eq_fderiv]
      change fderiv ℝ (minkowskiActionMap p) w (z : ℝ × ℝ) = minkowskiLinCLM p.z (z : ℝ × ℝ)
      rw [hfd.fderiv]
    rw [TauCeti.Manifold.minkowskiPlaneMetric_apply, TauCeti.Manifold.minkowskiPlaneMetric_apply]
    have hu1 : (mfderiv JM JM d w u : ℝ × ℝ).1 = (minkowskiLinCLM p.z u').1 :=
      congrArg Prod.fst (hmf_eq u)
    have hu2 : (mfderiv JM JM d w u : ℝ × ℝ).2 = (minkowskiLinCLM p.z u').2 :=
      congrArg Prod.snd (hmf_eq u)
    have hv1 : (mfderiv JM JM d w v : ℝ × ℝ).1 = (minkowskiLinCLM p.z v').1 :=
      congrArg Prod.fst (hmf_eq v)
    have hv2 : (mfderiv JM JM d w v : ℝ × ℝ).2 = (minkowskiLinCLM p.z v').2 :=
      congrArg Prod.snd (hmf_eq v)
    have hm1 : ∀ (z : ℝ) (x : ℝ × ℝ),
        (minkowskiLinCLM z x).1 = Real.cosh z * x.1 + Real.sinh z * x.2 := fun _ _ ↦ rfl
    have hm2 : ∀ (z : ℝ) (x : ℝ × ℝ),
        (minkowskiLinCLM z x).2 = Real.sinh z * x.1 + Real.cosh z * x.2 := fun _ _ ↦ rfl
    change (mfderiv JM JM d w u : ℝ × ℝ).1 * (mfderiv JM JM d w v : ℝ × ℝ).1 -
        (mfderiv JM JM d w u : ℝ × ℝ).2 * (mfderiv JM JM d w v : ℝ × ℝ).2 =
      u'.1 * v'.1 - u'.2 * v'.2
    rw [hu1, hu2, hv1, hv2, hm1 p.z u', hm1 p.z v', hm2 p.z u', hm2 p.z v']
    have hcs : Real.cosh p.z ^ 2 - Real.sinh p.z ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq p.z
    linear_combination (u'.1 * v'.1 - u'.2 * v'.2) * hcs

/-- Explicit coordinate formula for the Minkowski-plane action `semidirectZero_minkowskiIso`. -/
@[simp] theorem semidirectZero_minkowskiIso_apply
    (p : TauCeti.SemidirectR2R (solMatrix 0)) (w : ℝ × ℝ) :
    semidirectZero_minkowskiIso p w =
      (Real.cosh p.z * w.1 + Real.sinh p.z * w.2 + (p.x + p.y),
       Real.sinh p.z * w.1 + Real.cosh p.z * w.2 + (p.x - p.y)) :=
  minkowskiActionMap_apply p w

/-- The group homomorphism from `SemidirectR2R (solMatrix 0)` into the connected identity
component of the isometry group of the Minkowski plane `(ℝ × ℝ, minkowskiPlaneMetric)`. -/
def semidirectZero_minkowskiIsomHom :
    TauCeti.SemidirectR2R (solMatrix 0) →*
      TauCeti.Manifold.minkowskiPlaneMetric.isomIdentityComponent :=
  let φ : TauCeti.SemidirectR2R (solMatrix 0) →*
      TauCeti.Manifold.minkowskiPlaneMetric.PseudoIsom :=
    { toFun := semidirectZero_minkowskiIso
      map_one' := TauCeti.Manifold.PseudoRiemannianIsometry.ext minkowskiActionMap_one
      map_mul' := fun p q ↦
        TauCeti.Manifold.PseudoRiemannianIsometry.ext (minkowskiActionMap_mul p q) }
  TauCeti.Manifold.ContMDiffNondegenerateMetric.liftIsomIdentityComponent φ (by
    refine TauCeti.Manifold.ContMDiffNondegenerateMetric.continuous_pseudoIsom_of_continuous_uncurry
      ?_
    have hcont : Continuous (fun q : TauCeti.SemidirectR2R (solMatrix 0) × (ℝ × ℝ) ↦
        (Real.cosh q.1.z * q.2.1 + Real.sinh q.1.z * q.2.2 + (q.1.x + q.1.y),
         Real.sinh q.1.z * q.2.1 + Real.cosh q.1.z * q.2.2 + (q.1.x - q.1.y))) := by
      have htv : Continuous (fun p : TauCeti.SemidirectR2R (solMatrix 0) ↦
          (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0) p : Fin 3 → ℝ)) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
          (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0)).continuous
      have hx : Continuous (fun p : TauCeti.SemidirectR2R (solMatrix 0) ↦ p.x) := by
        have hfn : (fun p : TauCeti.SemidirectR2R (solMatrix 0) ↦ p.x) =
            fun p ↦ (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0) p) 0 := by
          funext p
          rw [TauCeti.SemidirectR2R.coe_toVecDiffeomorph, ← TauCeti.SemidirectR2R.mk_x_y_z p,
            TauCeti.SemidirectR2R.toVec_mk]
          simp
        rw [hfn]
        exact (continuous_apply 0).comp htv
      have hy : Continuous (fun p : TauCeti.SemidirectR2R (solMatrix 0) ↦ p.y) := by
        have hfn : (fun p : TauCeti.SemidirectR2R (solMatrix 0) ↦ p.y) =
            fun p ↦ (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0) p) 1 := by
          funext p
          rw [TauCeti.SemidirectR2R.coe_toVecDiffeomorph, ← TauCeti.SemidirectR2R.mk_x_y_z p,
            TauCeti.SemidirectR2R.toVec_mk]
          simp
        rw [hfn]
        exact (continuous_apply 1).comp htv
      have hz : Continuous (fun p : TauCeti.SemidirectR2R (solMatrix 0) ↦ p.z) := by
        have hfn : (fun p : TauCeti.SemidirectR2R (solMatrix 0) ↦ p.z) =
            fun p ↦ (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0) p) 2 := by
          funext p
          rw [TauCeti.SemidirectR2R.coe_toVecDiffeomorph, ← TauCeti.SemidirectR2R.mk_x_y_z p,
            TauCeti.SemidirectR2R.toVec_mk]
          simp
        rw [hfn]
        exact (continuous_apply 2).comp htv
      have hx' : Continuous (fun q : TauCeti.SemidirectR2R (solMatrix 0) × (ℝ × ℝ) ↦ q.1.x) :=
        hx.comp continuous_fst
      have hy' : Continuous (fun q : TauCeti.SemidirectR2R (solMatrix 0) × (ℝ × ℝ) ↦ q.1.y) :=
        hy.comp continuous_fst
      have hz' : Continuous (fun q : TauCeti.SemidirectR2R (solMatrix 0) × (ℝ × ℝ) ↦ q.1.z) :=
        hz.comp continuous_fst
      have hw1 : Continuous (fun q : TauCeti.SemidirectR2R (solMatrix 0) × (ℝ × ℝ) ↦ q.2.1) :=
        continuous_fst.comp continuous_snd
      have hw2 : Continuous (fun q : TauCeti.SemidirectR2R (solMatrix 0) × (ℝ × ℝ) ↦ q.2.2) :=
        continuous_snd.comp continuous_snd
      refine Continuous.prodMk ?_ ?_
      · exact (((Real.continuous_cosh.comp hz').mul hw1).add
          ((Real.continuous_sinh.comp hz').mul hw2)).add (hx'.add hy')
      · exact (((Real.continuous_sinh.comp hz').mul hw1).add
          ((Real.continuous_cosh.comp hz').mul hw2)).add (hx'.sub hy')
    exact hcont.congr fun ⟨p, w⟩ ↦ (semidirectZero_minkowskiIso_apply p w).symm)

/-- The action of `SemidirectR2R (solMatrix 0)` on the Minkowski plane is faithful. -/
theorem injective_semidirectZero_minkowskiIsomHom :
    Function.Injective semidirectZero_minkowskiIsomHom := by
  intro p q hpq
  have hfn : ∀ w : ℝ × ℝ, semidirectZero_minkowskiIso p w = semidirectZero_minkowskiIso q w :=
    fun w ↦ by
      have h := congrArg
        (fun f : TauCeti.Manifold.minkowskiPlaneMetric.isomIdentityComponent ↦ f.1 w) hpq
      simpa [semidirectZero_minkowskiIsomHom,
        TauCeti.Manifold.ContMDiffNondegenerateMetric.coe_liftIsomIdentityComponent_apply] using h
  have h0 := hfn (0, 0)
  have h1 := hfn (1, 0)
  simp only [semidirectZero_minkowskiIso_apply, mul_zero, zero_add, add_zero, mul_one] at h0 h1
  have hpxy : p.x + p.y = q.x + q.y := congrArg Prod.fst h0
  have hpxmy : p.x - p.y = q.x - q.y := congrArg Prod.snd h0
  have hcosh : Real.cosh p.z = Real.cosh q.z := by
    have := congrArg Prod.fst h1; linarith
  have hsinh : Real.sinh p.z = Real.sinh q.z := by
    have := congrArg Prod.snd h1; linarith
  have hexp : Real.exp p.z = Real.exp q.z := by
    rw [← Real.cosh_add_sinh, ← Real.cosh_add_sinh, hcosh, hsinh]
  exact TauCeti.SemidirectR2R.ext (by linarith) (by linarith) (Real.exp_injective hexp)

/-- Every orientation- and time-preserving affine Lorentzian isometry of the Minkowski plane arises
from a unique element of `SemidirectR2R (solMatrix 0)` (in fact its translation-boost coordinates
parameterize all area-preserving affine Minkowski isometries in `Iso_0(ℝ^{1,1})`). -/
theorem exists_semidirectZero_minkowskiIso_eq (z₀ tx ty : ℝ) :
    ∃ p : TauCeti.SemidirectR2R (solMatrix 0), ∀ w : ℝ × ℝ,
      semidirectZero_minkowskiIso p w =
        (Real.cosh z₀ * w.1 + Real.sinh z₀ * w.2 + tx,
         Real.sinh z₀ * w.1 + Real.cosh z₀ * w.2 + ty) :=
  ⟨TauCeti.SemidirectR2R.mk ((tx + ty) / 2) ((tx - ty) / 2) z₀, fun w ↦ by
    rw [semidirectZero_minkowskiIso_apply]
    ext <;> simp <;> ring⟩

/-! ### Part 4: Concrete non-vacuity checks of Theorem 1 on domain metric Lie groups -/

/-- Non-vacuity check: `TauCeti.Sol` satisfies all hypotheses of
`not_isParabolic_of_iso_tauCetiSol` and `not_hasPositiveHarmonicLiouville_of_iso_tauCetiSol`,
confirming Theorem 1 applies non-vacuously. -/
theorem nonvacuity_thmmain_tauCetiSol :
    ¬ TauCeti.Manifold.IsParabolic 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol ∧
      ¬ TauCeti.Manifold.HasPositiveHarmonicLiouville 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol := by
  have _ : LieGroup J3 ∞ (TauCeti.SemidirectR2R (solMatrix 0)) := LieGroup.of_le (n := ω) (by simp)
  have _ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Sol := .of_le (n := ω) (by simp)
  let iso : TauCeti.SemidirectR2R (solMatrix 0) →* TauCeti.Sol :=
    { toFun := semidirectZero_iso_tauCetiSol
      map_one' := by
        have h1 := semidirectZero_iso_tauCetiSol_mul 1 1
        rw [mul_one] at h1
        exact mul_left_cancel (a := semidirectZero_iso_tauCetiSol 1) (by rw [← h1, mul_one])
      map_mul' := semidirectZero_iso_tauCetiSol_mul }
  have _ : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Sol :=
    semidirectZero_iso_tauCetiSol.toDiffeomorph.isLocalDiffeomorph.lieGroup iso
      fun y ↦ ⟨semidirectZero_iso_tauCetiSol.symm y,
        semidirectZero_iso_tauCetiSol.apply_symm_apply y⟩
  have hLeft : ∀ (g x : TauCeti.Sol) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x),
      inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (g * ·) x v)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (g * ·) x w) = inner ℝ v w :=
    fun g x v w ↦ by
      let Φg := TauCeti.Sol.toIsom g
      have hcoe : (Φg : TauCeti.Sol → TauCeti.Sol) = (g * ·) :=
        funext (TauCeti.Sol.toIsom_apply g)
      have hinner := Φg.inner_mfderiv x v w
      rwa [hcoe] at hinner
  let Φid : TauCeti.Sol ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ TauCeti.Sol :=
    Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol ∞
  refine
    ⟨not_isParabolic_of_iso_tauCetiSol hLeft Φid (fun _ _ ↦ rfl),
     not_hasPositiveHarmonicLiouville_of_iso_tauCetiSol hLeft Φid (fun _ _ ↦ rfl)⟩

private def semidirectZeroToOne :
    TauCeti.SemidirectR2R (solMatrix 0) ≃ₘ^∞⟮J3, J3⟯ TauCeti.SemidirectR2R (solMatrix 1) where
  toFun p := TauCeti.SemidirectR2R.mk (p.x - p.y / 2) p.y p.z
  invFun q := TauCeti.SemidirectR2R.mk (q.x + q.y / 2) q.y q.z
  left_inv p := by apply TauCeti.SemidirectR2R.ext <;> simp
  right_inv q := by apply TauCeti.SemidirectR2R.ext <;> simp
  contMDiff_toFun := by
    let L : E3 →L[ℝ] E3 :=
      { toLinearMap :=
          { toFun := fun v ↦ WithLp.toLp 2 ![v 0 - v 1 / 2, v 1, v 2]
            map_add' := fun u v ↦ by
              ext i; fin_cases i <;> simp [sub_eq_add_neg]; ring
            map_smul' := fun r v ↦ by
              ext i; fin_cases i <;> simp; ring }
        cont := by fun_prop }
    have hf : (fun p : TauCeti.SemidirectR2R (solMatrix 0) ↦
          TauCeti.SemidirectR2R.mk (A := solMatrix 1) (p.x - p.y / 2) p.y p.z) =
        (TauCeti.SemidirectR2R.toVec (solMatrix 1)).symm ∘ L ∘
          TauCeti.SemidirectR2R.toVec (solMatrix 0) := by
      funext p
      apply (TauCeti.SemidirectR2R.toVec (solMatrix 1)).injective
      have hp : TauCeti.SemidirectR2R.toVec (solMatrix 0) p = WithLp.toLp 2 ![p.x, p.y, p.z] := by
        have hmk := TauCeti.SemidirectR2R.toVec_mk (A := solMatrix 0) p.x p.y p.z
        rwa [TauCeti.SemidirectR2R.mk_x_y_z] at hmk
      rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply, hp,
        TauCeti.SemidirectR2R.toVec_mk]
      ext i; fin_cases i <;> simp [L]
    change ContMDiff J3 J3 ∞
      (fun p : TauCeti.SemidirectR2R (solMatrix 0) ↦
        TauCeti.SemidirectR2R.mk (A := solMatrix 1) (p.x - p.y / 2) p.y p.z)
    exact contMDiff_semidirect_of_toVec hf L.contDiff
  contMDiff_invFun := by
    let Linv : E3 →L[ℝ] E3 :=
      { toLinearMap :=
          { toFun := fun v ↦ WithLp.toLp 2 ![v 0 + v 1 / 2, v 1, v 2]
            map_add' := fun u v ↦ by
              ext i; fin_cases i <;> simp; ring
            map_smul' := fun r v ↦ by
              ext i; fin_cases i <;> simp; ring }
        cont := by fun_prop }
    have hg : (fun q : TauCeti.SemidirectR2R (solMatrix 1) ↦
          TauCeti.SemidirectR2R.mk (A := solMatrix 0) (q.x + q.y / 2) q.y q.z) =
        (TauCeti.SemidirectR2R.toVec (solMatrix 0)).symm ∘ Linv ∘
          TauCeti.SemidirectR2R.toVec (solMatrix 1) := by
      funext q
      apply (TauCeti.SemidirectR2R.toVec (solMatrix 0)).injective
      have hq : TauCeti.SemidirectR2R.toVec (solMatrix 1) q = WithLp.toLp 2 ![q.x, q.y, q.z] := by
        have hmk := TauCeti.SemidirectR2R.toVec_mk (A := solMatrix 1) q.x q.y q.z
        rwa [TauCeti.SemidirectR2R.mk_x_y_z] at hmk
      rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply, hq,
        TauCeti.SemidirectR2R.toVec_mk]
      ext i; fin_cases i <;> simp [Linv]
    change ContMDiff J3 J3 ∞
      (fun q : TauCeti.SemidirectR2R (solMatrix 1) ↦
        TauCeti.SemidirectR2R.mk (A := solMatrix 0) (q.x + q.y / 2) q.y q.z)
    exact contMDiff_semidirect_of_toVec hg Linv.contDiff

private lemma semidirectZeroToOne_apply (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    semidirectZeroToOne p = TauCeti.SemidirectR2R.mk (p.x - p.y / 2) p.y p.z := rfl

private lemma semidirectZeroToOne_mul (p q : TauCeti.SemidirectR2R (solMatrix 0)) :
    semidirectZeroToOne (p * q) = semidirectZeroToOne p * semidirectZeroToOne q := by
  apply TauCeti.SemidirectR2R.ext
  · simp only [semidirectZeroToOne_apply, solMatrix_mul_x, solMatrix_mul_y,
      TauCeti.SemidirectR2R.x_mk, TauCeti.SemidirectR2R.y_mk, TauCeti.SemidirectR2R.z_mk,
      zero_mul, add_zero, one_mul, Real.sinh_eq]
    ring
  · simp [semidirectZeroToOne_apply, solMatrix_mul_y]
  · simp [semidirectZeroToOne_apply]

/-- Non-vacuity check: `SemidirectR2R (solMatrix 1)` (with non-zero off-diagonal parameter `a = 1`)
satisfies all hypotheses of `not_isParabolic_of_iso_semidirectSol` and
`not_hasPositiveHarmonicLiouville_of_iso_semidirectSol`. -/
theorem nonvacuity_thmmain_semidirectOne :
    ¬ TauCeti.Manifold.IsParabolic J3 (TauCeti.SemidirectR2R (solMatrix 1)) ∧
      ¬ TauCeti.Manifold.HasPositiveHarmonicLiouville J3 (TauCeti.SemidirectR2R (solMatrix 1)) := by
  have _ : LieGroup J3 ∞ (TauCeti.SemidirectR2R (solMatrix 1)) := LieGroup.of_le (n := ω) (by simp)
  have hLeft : ∀ (g x : TauCeti.SemidirectR2R (solMatrix 1)) (v w : TangentSpace J3 x),
      inner ℝ (mfderiv J3 J3 (g * ·) x v) (mfderiv J3 J3 (g * ·) x w) = inner ℝ v w :=
    fun g x v w ↦ by
      let Φg := TauCeti.SemidirectR2R.mulLeftIsom (solMatrix 1) g
      have hcoe : (Φg : TauCeti.SemidirectR2R (solMatrix 1) →
          TauCeti.SemidirectR2R (solMatrix 1)) = (g * ·) :=
        funext (TauCeti.SemidirectR2R.mulLeftIsom_apply (solMatrix 1) g)
      have hinner := Φg.inner_mfderiv x v w
      rwa [hcoe] at hinner
  exact
    ⟨not_isParabolic_of_iso_semidirectSol hLeft semidirectZeroToOne semidirectZeroToOne_mul,
     not_hasPositiveHarmonicLiouville_of_iso_semidirectSol hLeft semidirectZeroToOne
       semidirectZeroToOne_mul⟩

end Papers.arxiv_2312_16302

end
