/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, "On the Scottish Book Problem
   155 by Mazur and Sternbach", arXiv:2308.03339 (v1), https://arxiv.org/abs/2308.03339.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2308_03339.BallRigidity

import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Separable Surjective Local Isometries and Scottish Book Problem 155

This module completes the formalization of Michiya Mori's note *On the Scottish Book Problem 155
by Mazur and Sternbach* (`main.tex`), establishing the affirmative
resolution in the separable Banach setting, the negative answer for sphere-boundary local
isometries (with a nontriviality disproof on the zero space), the three classical
Scottish Book corollaries (`U⁻¹` continuous, `dim Y < ∞`, and `Y` strictly convex), and
infinite-dimensional separable Hilbert witnesses on `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations (in `namespace Papers.arxiv_2308_03339`)

* `NormedSpace.exists_affineIsometryEquiv_of_surjective_local_isometry`,
  `NormedSpace.isometry_of_surjective_local_isometry`: a surjective locally isometric map
  `U : X → Y` between real Banach spaces with `X` separable extends to a unique affine surjective
  isometry `X ≃ᵃⁱ[ℝ] Y` and is in particular a global isometry.
* `NormedSpace.bijective_and_local_sphere_isometry_of_closedUnitBall`,
  `NormedSpace.exists_bijective_local_sphere_isometry_not_isometry`,
  `NormedSpace.erratum_remark_r_subsingleton_all_isometry`: formalization of Remark 4 on
  sphere-boundary local isometries and its disproof in the trivial space `{0}`.
* `NormedSpace.exists_affineIsometryEquiv_of_local_isometry_continuous_symm`,
  `NormedSpace.isometry_of_local_isometry_continuous_symm`: the Scottish Book corollary assuming
  `Continuous U.symm` (generalized to arbitrary real normed spaces).
* `NormedSpace.exists_affineIsometryEquiv_of_finiteDimensional_target`,
  `NormedSpace.isometry_of_surjective_local_isometry_finiteDimensional_target`,
  `NormedSpace.continuous_symm_of_bijective_local_isometry_finiteDimensional`: the Scottish Book
  corollary for finite-dimensional target `Y` (generalized without completeness of `X` or
  separability, and yielding continuity of `U.symm`).
* `NormedSpace.exists_affineIsometry_of_local_isometry_strictConvexSpace`,
  `NormedSpace.isometry_of_local_isometry_strictConvexSpace`,
  `NormedSpace.exists_affineIsometryEquiv_of_bijective_local_isometry_strictConvex`,
  `NormedSpace.continuous_symm_of_bijective_local_isometry_strictConvex`: the Scottish Book
  corollary for strictly convex target `Y` (generalized even without surjectivity or completeness,
  and yielding continuity of `U.symm` when `U : X ≃ Y`).
* `NormedSpace.exists_lpTwo_surjective_local_isometry_witness`,
  `NormedSpace.exists_lpTwo_bijective_local_sphere_isometry_not_isometry`: joint intended-domain
  witnesses on the infinite-dimensional separable real Banach space `lp (fun _ : ℕ ↦ ℝ) 2`.

## Source correspondence

* `main.tex`:
  - Theorem 3 (`lines 151–158`):
    `NormedSpace.exists_affineIsometryEquiv_of_surjective_local_isometry` and
    `Papers.arxiv_2308_03339.NormedSpace.isometry_of_surjective_local_isometry`.
  - Remark 4 (`lines 176–183`, with nontriviality clarification):
    `Papers.arxiv_2308_03339.NormedSpace.bijective_and_local_sphere_isometry_of_closedUnitBall`,
    `Papers.arxiv_2308_03339.NormedSpace.exists_bijective_local_sphere_isometry_not_isometry`, and
    `Papers.arxiv_2308_03339.NormedSpace.erratum_remark_r_subsingleton_all_isometry`.
  - Scottish Book remarks (`lines 184–189`):
    `NormedSpace.exists_affineIsometryEquiv_of_local_isometry_continuous_symm`,
    `Papers.arxiv_2308_03339.NormedSpace.isometry_of_local_isometry_continuous_symm`,
    `Papers.arxiv_2308_03339.NormedSpace.exists_affineIsometryEquiv_of_finiteDimensional_target`,
    `NormedSpace.isometry_of_surjective_local_isometry_finiteDimensional_target`,
    `NormedSpace.continuous_symm_of_bijective_local_isometry_finiteDimensional`,
    `Papers.arxiv_2308_03339.NormedSpace.exists_affineIsometry_of_local_isometry_strictConvexSpace`,
    `Papers.arxiv_2308_03339.NormedSpace.isometry_of_local_isometry_strictConvexSpace`,
    `NormedSpace.exists_affineIsometryEquiv_of_bijective_local_isometry_strictConvex`, and
    `Papers.arxiv_2308_03339.NormedSpace.continuous_symm_of_bijective_local_isometry_strictConvex`.
-/

public section

open Filter Function Metric Set TopologicalSpace

namespace Papers.arxiv_2308_03339

namespace NormedSpace

section ConnectedGlue

private lemma isOpen_localAgreement {X Y : Type*} [PseudoMetricSpace X] {U : X → Y}
    (g : X → Y) : IsOpen {w : X | ∃ ρ > 0, ∀ x ∈ closedBall w ρ, U x = g x} := by
  refine Metric.isOpen_iff.mpr fun w hw ↦ ?_
  obtain ⟨ρ, hρ, hUρ⟩ := hw
  refine ⟨ρ / 2, div_pos hρ zero_lt_two, fun u hu ↦
    ⟨ρ / 2, div_pos hρ zero_lt_two, fun x hx ↦ hUρ x ?_⟩⟩
  rw [mem_closedBall] at hx ⊢
  rw [mem_ball] at hu
  linarith [dist_triangle x u w]

private lemma glue_affineMap_of_local_agreement {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : X → Y}
    (g : X →ᵃ[ℝ] Y) {x₀ : X} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hinit : ∀ x ∈ closedBall x₀ ε₀, U x = g x)
    (hstep : ∀ z : X, z ∈ closure {w : X | ∃ ρ > 0, ∀ x ∈ closedBall w ρ, U x = g x} →
      ∃ r > 0, ∃ g₂ : X →ᵃ[ℝ] Y, ∀ x ∈ closedBall z r, U x = g₂ x) :
    ∀ x : X, U x = g x := by
  let D : Set X := {w : X | ∃ ρ > 0, ∀ x ∈ closedBall w ρ, U x = g x}
  have hD_open : IsOpen D := isOpen_localAgreement (U := U) g
  have hD_ne : D.Nonempty := ⟨x₀, ε₀, hε₀, hinit⟩
  have hD_univ : D = univ := by
    by_contra hne
    obtain ⟨z, hz_front⟩ := nonempty_frontier_iff.mpr ⟨hD_ne, hne⟩
    have hz_cl : z ∈ closure D := hz_front.1
    have hz_not : z ∉ D := by
      have hfd := hz_front
      rw [hD_open.frontier_eq] at hfd
      exact hfd.2
    obtain ⟨r, hr, g₂, hg₂⟩ := hstep z hz_cl
    obtain ⟨u, huD, hu_ball⟩ := Metric.mem_closure_iff.mp hz_cl r hr
    have hV_open : IsOpen (ball z r ∩ D) := isOpen_ball.inter hD_open
    have hV_ne : (ball z r ∩ D).Nonempty := ⟨u, mem_ball_comm.mp hu_ball, huD⟩
    have hEq : EqOn g₂ g (ball z r ∩ D) := fun x hx ↦ by
      have hx_closed : x ∈ closedBall z r := ball_subset_closedBall hx.1
      obtain ⟨ρ, hρ, hUρ⟩ := hx.2
      rw [← hg₂ x hx_closed, hUρ x (mem_closedBall_self hρ.le)]
    have hg_eq : g₂ = g := AffineMap.eq_of_eqOn_open hV_open hV_ne hEq
    exact hz_not ⟨r, hr, fun x hx ↦ by rw [hg₂ x hx, hg_eq]⟩
  intro x
  have hxD : x ∈ D := hD_univ.symm ▸ mem_univ x
  obtain ⟨ρ, hρ, hUρ⟩ := hxD
  exact hUρ x (mem_closedBall_self hρ.le)

private lemma exists_affineIsometryEquiv_of_local_isometry_of_interior {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : X → Y} (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1))
    {x₀ : X} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hf₀ : Isometry (fun x : closedBall x₀ ε₀ ↦ U x.1))
    (hint₀ : (interior (range (fun x : closedBall x₀ ε₀ ↦ U x.1))).Nonempty) :
    ∃ g : X ≃ᵃⁱ[ℝ] Y, ∀ x : X, U x = g x := by
  obtain ⟨g, hg_match, -⟩ := existsUnique_affineIsometryEquiv_of_closedBall hε₀ hf₀ hint₀
  refine ⟨g, glue_affineMap_of_local_agreement g.toAffineMap hε₀
    (fun x hx ↦ (hg_match ⟨x, hx⟩).symm) ?_⟩
  intro z hz_cl
  obtain ⟨r, hr, hfr⟩ := hloc z
  let D : Set X := {w : X | ∃ ρ > 0, ∀ x ∈ closedBall w ρ, U x = g x}
  have hD_open : IsOpen D := isOpen_localAgreement (U := U) g
  obtain ⟨u, huD, hu_ball⟩ := Metric.mem_closure_iff.mp hz_cl r hr
  have hV_open : IsOpen (ball z r ∩ D) := isOpen_ball.inter hD_open
  have hgu_mem : g u ∈ g '' (ball z r ∩ D) := mem_image_of_mem g ⟨mem_ball_comm.mp hu_ball, huD⟩
  have hopen_img : IsOpen (g '' (ball z r ∩ D)) := g.toHomeomorph.isOpenMap _ hV_open
  have hsub_range : g '' (ball z r ∩ D) ⊆ range (fun x : closedBall z r ↦ U x.1) := by
    rintro y ⟨x, ⟨hx_ball, hxD⟩, rfl⟩
    obtain ⟨ρ, hρ, hUρ⟩ := hxD
    exact ⟨⟨x, ball_subset_closedBall hx_ball⟩, hUρ x (mem_closedBall_self hρ.le)⟩
  have hint_z : (interior (range (fun x : closedBall z r ↦ U x.1))).Nonempty :=
    ⟨g u, mem_interior.mpr ⟨g '' (ball z r ∩ D), hsub_range, hopen_img, hgu_mem⟩⟩
  obtain ⟨g₂, hg₂_match, -⟩ := existsUnique_affineIsometryEquiv_of_closedBall hr hfr hint_z
  exact ⟨r, hr, g₂.toAffineMap, fun x hx ↦ (hg₂_match ⟨x, hx⟩).symm⟩

private noncomputable def affineIsometryEquiv_of_affineIsometry_of_equiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : X ≃ Y} (g : X →ᵃⁱ[ℝ] Y) (hU : ∀ x : X, U x = g x) :
    X ≃ᵃⁱ[ℝ] Y :=
  let hlin_surj : Surjective g.linearIsometry := fun y ↦ by
    refine ⟨U.symm (y + g 0), ?_⟩
    have hv := g.map_vsub (U.symm (y + g 0)) 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero, ← hU (U.symm (y + g 0)), U.apply_symm_apply,
      add_sub_cancel_right] at hv
    exact hv
  let Tlin : X ≃ₗ[ℝ] Y :=
    LinearEquiv.ofBijective g.linearIsometry.toLinearMap ⟨g.linearIsometry.injective, hlin_surj⟩
  let Tiso : X ≃ₗᵢ[ℝ] Y := { Tlin with norm_map' := g.norm_map }
  AffineIsometryEquiv.mk' g Tiso 0 fun p ↦ by
    change g p = g.linearIsometry (p -ᵥ 0) +ᵥ g 0
    rw [g.map_vsub p 0, vsub_vadd]

end ConnectedGlue

section MainTheorem

/-- **Surjective Local Isometries from Separable Banach Spaces**: if `X` and `Y` are real Banach
spaces with `X` separable, and `U : X → Y` is a surjective map that restricts to an isometry on a
closed ball of positive radius around every point of `X`, then `U` agrees globally with an affine
surjective isometry `g : X ≃ᵃⁱ[ℝ] Y`. -/
theorem exists_affineIsometryEquiv_of_surjective_local_isometry {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {U : X → Y} (hsurj : Surjective U)
    (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    ∃ g : X ≃ᵃⁱ[ℝ] Y, ∀ x : X, U x = g x := by
  classical
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hloc' := hloc
  choose! ε hε hU_iso using hloc'
  obtain ⟨xseq, hxseq⟩ := eq_open_union_nat (fun x : X ↦ ball x (ε x)) (fun _ ↦ isOpen_ball)
  have hcover_X : ⋃ n : ℕ, closedBall (xseq n) (ε (xseq n)) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    have hx_univ : x ∈ ⋃ c : X, ball c (ε c) := mem_iUnion.mpr ⟨x, mem_ball_self (hε x)⟩
    rw [← hxseq, mem_iUnion] at hx_univ
    obtain ⟨n, hn⟩ := hx_univ
    exact mem_iUnion.mpr ⟨n, ball_subset_closedBall hn⟩
  let C : ℕ → Set Y := fun n ↦ range (fun x : closedBall (xseq n) (ε (xseq n)) ↦ U x.1)
  have hclosed : ∀ n : ℕ, IsClosed (C n) := fun n ↦ by
    have : CompleteSpace (closedBall (xseq n) (ε (xseq n))) := isClosed_closedBall.completeSpace_coe
    exact (hU_iso (xseq n)).isClosedEmbedding.isClosed_range
  have hcover_Y : ⋃ n : ℕ, C n = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj y
    have hx_cov : x ∈ ⋃ n : ℕ, closedBall (xseq n) (ε (xseq n)) := hcover_X.symm ▸ mem_univ x
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx_cov
    exact mem_iUnion.mpr ⟨n, ⟨x, hn⟩, rfl⟩
  obtain ⟨m, hm⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover_Y
  exact exists_affineIsometryEquiv_of_local_isometry_of_interior hloc (hε (xseq m))
    (hU_iso (xseq m)) hm

/-- **Surjective Local Isometries (Isometry Form)**: every surjective locally isometric map from a
separable real Banach space onto a real Banach space is a global isometry. -/
theorem isometry_of_surjective_local_isometry {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {U : X → Y} (hsurj : Surjective U)
    (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    Isometry U := by
  obtain ⟨g, hg⟩ := exists_affineIsometryEquiv_of_surjective_local_isometry hsurj hloc
  exact Isometry.of_dist_eq fun x₁ x₂ ↦ by rw [hg x₁, hg x₂, g.dist_map]

end MainTheorem

section RemarkR

/-- **Wild Unit-Ball Bijections**: in any normed additive commutative group `X`, any self-map
`U : X → X` mapping `closedBall 0 1` bijectively onto itself and fixing `(closedBall 0 1)ᶜ` is a
global bijection that restricts to an isometry on a sphere around every `x₀ : X`. -/
theorem bijective_and_local_sphere_isometry_of_closedUnitBall {X : Type*}
    [NormedAddCommGroup X] {U : X → X}
    (hbij : BijOn U (closedBall (0 : X) 1) (closedBall (0 : X) 1))
    (hfix : ∀ x : X, x ∉ closedBall (0 : X) 1 → U x = x) :
    Bijective U ∧ ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : sphere x₀ ε ↦ U x.1) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x₁ x₂ hUx
    by_cases hx₁ : x₁ ∈ closedBall (0 : X) 1 <;> by_cases hx₂ : x₂ ∈ closedBall (0 : X) 1
    · exact hbij.injOn hx₁ hx₂ hUx
    · exfalso
      have h1 : U x₁ ∈ closedBall (0 : X) 1 := hbij.mapsTo hx₁
      have h2 : U x₂ = x₂ := hfix x₂ hx₂
      rw [hUx, h2] at h1
      exact hx₂ h1
    · exfalso
      have h1 : U x₁ = x₁ := hfix x₁ hx₁
      have h2 : U x₂ ∈ closedBall (0 : X) 1 := hbij.mapsTo hx₂
      rw [← hUx, h1] at h2
      exact hx₁ h2
    · rw [hfix x₁ hx₁, hfix x₂ hx₂] at hUx
      exact hUx
  · intro y
    by_cases hy : y ∈ closedBall (0 : X) 1
    · obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
      exact ⟨x, rfl⟩
    · exact ⟨y, hfix y hy⟩
  · intro x₀
    refine ⟨‖x₀‖ + 2, by positivity, Isometry.of_dist_eq fun x₁ x₂ ↦ ?_⟩
    have hx_out : ∀ x ∈ sphere x₀ (‖x₀‖ + 2), x ∉ closedBall (0 : X) 1 := fun x hx hx_ball ↦ by
      rw [mem_sphere_iff_norm] at hx
      rw [mem_closedBall_zero_iff] at hx_ball
      have htri : ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := by
        simpa only [sub_eq_add_neg, norm_neg] using norm_add_le x (-x₀)
      linarith
    change dist (U x₁.1) (U x₂.1) = dist x₁.1 x₂.1
    rw [hfix x₁.1 (hx_out x₁.1 x₁.2), hfix x₂.1 (hx_out x₂.1 x₂.2)]

/-- **Sphere-Local Bijective Non-Isometries**: in any nontrivial real normed space `X`, there
exists a bijection `U : X → X` that restricts to an isometry on a sphere around every point of `X`
yet fails to be a global isometry. -/
theorem exists_bijective_local_sphere_isometry_not_isometry (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    ∃ U : X → X, Bijective U ∧
      (∀ x₀ : X, ∃ ε > 0, Isometry (fun x : sphere x₀ ε ↦ U x.1)) ∧ ¬ Isometry U := by
  classical
  obtain ⟨w, hw⟩ := exists_ne (0 : X)
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : X := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le),
      inv_mul_cancel₀ hwn.ne']
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have h0_mem : (0 : X) ∈ closedBall (0 : X) 1 := mem_closedBall_self zero_le_one
  have hu_mem : u ∈ closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr hu_norm.le
  let U : X → X := Equiv.swap (0 : X) u
  have hmaps : MapsTo U (closedBall (0 : X) 1) (closedBall (0 : X) 1) := fun x hx ↦ by
    dsimp only [U]
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have hbij : BijOn U (closedBall (0 : X) 1) (closedBall (0 : X) 1) := by
    refine ⟨hmaps, fun x₁ _ x₂ _ h ↦ (Equiv.swap (0 : X) u).injective h, fun y hy ↦ ?_⟩
    exact ⟨U y, hmaps hy, by simp [U]⟩
  have hfix : ∀ x : X, x ∉ closedBall (0 : X) 1 → U x = x := fun x hx ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (h.symm ▸ h0_mem)) (fun h ↦ hx (h.symm ▸ hu_mem))
  obtain ⟨hU_bij, hU_sphere⟩ := bijective_and_local_sphere_isometry_of_closedUnitBall hbij hfix
  refine ⟨U, hU_bij, hU_sphere, fun hU_iso ↦ ?_⟩
  have h2u_mem : (2 : ℝ) • u ∉ closedBall (0 : X) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg zero_le_two, hu_norm]
    norm_num
  have hdist := hU_iso.dist_eq ((2 : ℝ) • u) 0
  rw [hfix ((2 : ℝ) • u) h2u_mem, show U (0 : X) = u from Equiv.swap_apply_left 0 u] at hdist
  have hleft : dist ((2 : ℝ) • u) u = 1 := by
    rw [dist_eq_norm, show (2 : ℝ) • u - u = u by module, hu_norm]
  have hright : dist ((2 : ℝ) • u) 0 = 2 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two, hu_norm, mul_one]
  linarith

/-- **Subsingleton Obstruction to Non-Isometric Sphere Bijections**: on the trivial real Banach
space `Fin 0 → ℝ`, every self-map is an isometry, refuting existence of a bijective sphere-local
non-isometry across arbitrary Banach spaces without nontriviality. -/
theorem erratum_remark_r_subsingleton_all_isometry :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      ∃ U : X → X, Bijective U ∧
        (∀ x₀ : X, ∃ ε > 0, Isometry (fun x : sphere x₀ ε ↦ U x.1)) ∧ ¬ Isometry U := by
  intro H
  obtain ⟨U, -, -, hnot⟩ := H (Fin 0 → ℝ)
  exact hnot isometry_subsingleton

end RemarkR

section ScottishBookCorollaries

/-- **Continuous-Inverse Locally Isometric Bijections**: for arbitrary real normed spaces `X, Y`
(without completeness or separability), any bijection `U : X ≃ Y` whose inverse is continuous and
which restricts to an isometry on a closed ball around every point extends to a unique affine
surjective isometry `X ≃ᵃⁱ[ℝ] Y`. -/
theorem exists_affineIsometryEquiv_of_local_isometry_continuous_symm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : X ≃ Y) (hcont : Continuous U.symm)
    (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    ∃ g : X ≃ᵃⁱ[ℝ] Y, ∀ x : X, U x = g x := by
  obtain ⟨ε₀, hε₀, hf₀⟩ := hloc 0
  have hopen : IsOpen (U.symm ⁻¹' ball (0 : X) ε₀) := isOpen_ball.preimage hcont
  have hsub : U.symm ⁻¹' ball (0 : X) ε₀ ⊆ range (fun x : closedBall (0 : X) ε₀ ↦ U x.1) := by
    intro y hy
    exact ⟨⟨U.symm y, ball_subset_closedBall hy⟩, U.apply_symm_apply y⟩
  have hmem : U 0 ∈ U.symm ⁻¹' ball (0 : X) ε₀ := by
    rw [mem_preimage, U.symm_apply_apply]
    exact mem_ball_self hε₀
  have hint : (interior (range (fun x : closedBall (0 : X) ε₀ ↦ U x.1))).Nonempty :=
    ⟨U 0, mem_interior.mpr ⟨U.symm ⁻¹' ball (0 : X) ε₀, hsub, hopen, hmem⟩⟩
  exact exists_affineIsometryEquiv_of_local_isometry_of_interior hloc hε₀ hf₀ hint

/-- **Continuous-Inverse Locally Isometric Bijections (Isometry Form)**: every locally isometric
bijection `U : X ≃ Y` between real normed spaces with continuous inverse is a global isometry. -/
theorem isometry_of_local_isometry_continuous_symm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : X ≃ Y) (hcont : Continuous U.symm)
    (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    Isometry U := by
  obtain ⟨g, hg⟩ := exists_affineIsometryEquiv_of_local_isometry_continuous_symm U hcont hloc
  exact Isometry.of_dist_eq fun x₁ x₂ ↦ by rw [hg x₁, hg x₂, g.dist_map]

private lemma finiteDimensional_domain_of_local_isometry {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {U : X → Y}
    (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    FiniteDimensional ℝ X := by
  obtain ⟨ε, hε, hf⟩ := hloc 0
  have hrange_sub : range (fun x : closedBall (0 : X) ε ↦ U x.1) ⊆ closedBall (U 0) ε := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    rw [mem_closedBall]
    change dist (U x) (U 0) ≤ ε
    rw [show U x = (fun z : closedBall (0 : X) ε ↦ U z.1) ⟨x, hx⟩ from rfl,
      show U 0 = (fun z : closedBall (0 : X) ε ↦ U z.1) ⟨0, mem_closedBall_self hε.le⟩ from rfl,
      hf.dist_eq, Subtype.dist_eq, dist_zero_right]
    exact mem_closedBall_zero_iff.mp hx
  have htb_Y : TotallyBounded (closedBall (U 0) ε) :=
    (isCompact_closedBall (U 0) ε).totallyBounded
  have htb_sub : TotallyBounded (univ : Set (closedBall (0 : X) ε)) := by
    have hpre := totallyBounded_preimage hf.isUniformInducing htb_Y
    refine hpre.subset fun x _ ↦ ?_
    exact hrange_sub ⟨x, rfl⟩
  have htb_X : TotallyBounded (closedBall (0 : X) ε) := by
    have himg := (totallyBounded_image_iff isometry_subtype_coe.isUniformInducing).mpr htb_sub
    simpa only [Subtype.coe_image_univ] using himg
  exact FiniteDimensional.of_totallyBounded_nhds_zero ℝ (Metric.closedBall_mem_nhds 0 hε) htb_X

/-- **Finite-Dimensional-Target Surjective Local Isometries**: if `Y` is finite-dimensional over
`ℝ`, every surjective local isometry `U : X → Y` from any real normed space `X` forces `X` to be
finite-dimensional and extends to an affine surjective isometry `X ≃ᵃⁱ[ℝ] Y`. -/
theorem exists_affineIsometryEquiv_of_finiteDimensional_target {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {U : X → Y} (hsurj : Surjective U)
    (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    ∃ g : X ≃ᵃⁱ[ℝ] Y, ∀ x : X, U x = g x := by
  have hfinX : FiniteDimensional ℝ X := finiteDimensional_domain_of_local_isometry hloc
  have hproperX : ProperSpace X := inferInstance
  have hproperY : ProperSpace Y := inferInstance
  have hcompX : CompleteSpace X := inferInstance
  have hcompY : CompleteSpace Y := inferInstance
  have hsecX : SecondCountableTopology X := inferInstance
  have hsepX : SeparableSpace X := inferInstance
  exact exists_affineIsometryEquiv_of_surjective_local_isometry hsurj hloc

/-- **Finite-Dimensional-Target Surjective Local Isometries (Isometry Form)**: any surjective
local isometry onto a finite-dimensional real normed space is a global isometry. -/
theorem isometry_of_surjective_local_isometry_finiteDimensional_target {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {U : X → Y} (hsurj : Surjective U)
    (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    Isometry U := by
  obtain ⟨g, hg⟩ := exists_affineIsometryEquiv_of_finiteDimensional_target hsurj hloc
  exact Isometry.of_dist_eq fun x₁ x₂ ↦ by rw [hg x₁, hg x₂, g.dist_map]

/-- **Automatic Inverse Continuity (Finite-Dimensional Target)**: any bijective local isometry
onto a finite-dimensional real normed space has continuous inverse. -/
theorem continuous_symm_of_bijective_local_isometry_finiteDimensional {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (U : X ≃ Y)
    (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    Continuous U.symm := by
  obtain ⟨g, hg⟩ := exists_affineIsometryEquiv_of_finiteDimensional_target U.surjective hloc
  have hsymm : (U.symm : Y → X) = g.symm := funext fun y ↦ by
    apply U.injective
    rw [U.apply_symm_apply, hg (g.symm y), g.apply_symm_apply]
  rw [hsymm]
  exact g.symm.continuous

private lemma pow_inv_two_norm_le {X : Type*} [SeminormedAddCommGroup X] {ε : ℝ}
    (hε : 0 < ε) (u : X) :
    ∃ n : ℕ, (2⁻¹ : ℝ) ^ n * ‖u‖ ≤ ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖u‖ / ε) one_lt_two
  refine ⟨n, ?_⟩
  rw [div_lt_iff₀ hε] at hn
  have hle : ‖u‖ ≤ (2 : ℝ) ^ n * ε := hn.le
  rw [inv_pow]
  calc
    ((2 : ℝ) ^ n)⁻¹ * ‖u‖ ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * ε) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (pow_nonneg zero_le_two n))
    _ = ε := by
      have hp : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
      field_simp [hp]

private lemma exists_affineIsometry_of_closedBall_strictConvex {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [StrictConvexSpace ℝ Y] {U : X → Y} {x₀ : X} {ε : ℝ} (hε : 0 < ε)
    (hf : Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    ∃ g : X →ᵃⁱ[ℝ] Y, ∀ x ∈ closedBall x₀ ε, U x = g x := by
  classical
  let f : closedBall (0 : X) ε → Y := fun v ↦ U (x₀ + v.1) - U x₀
  have hmem_add : ∀ v : X, v ∈ closedBall (0 : X) ε → x₀ + v ∈ closedBall x₀ ε := fun v hv ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.mp hv
  have hf_iso : Isometry f := Isometry.of_dist_eq fun v₁ v₂ ↦ by
    change dist (U (x₀ + v₁.1) - U x₀) (U (x₀ + v₂.1) - U x₀) = dist v₁.1 v₂.1
    rw [dist_sub_right]
    have h1 := hf.dist_eq ⟨x₀ + v₁.1, hmem_add v₁.1 v₁.2⟩ ⟨x₀ + v₂.1, hmem_add v₂.1 v₂.2⟩
    simpa only [Subtype.dist_eq, dist_add_left] using h1
  have hf0 : f ⟨0, mem_closedBall_self hε.le⟩ = 0 := by
    simp only [f, add_zero, sub_self]
  have hf_half : ∀ v : X, ∀ hv : v ∈ closedBall (0 : X) ε,
      ∀ hv2 : (2⁻¹ : ℝ) • v ∈ closedBall (0 : X) ε,
      f ⟨(2⁻¹ : ℝ) • v, hv2⟩ = (2⁻¹ : ℝ) • f ⟨v, hv⟩ := by
    intro v hv hv2
    have h1 : dist (f ⟨0, mem_closedBall_self hε.le⟩) (f ⟨(2⁻¹ : ℝ) • v, hv2⟩) =
        dist (f ⟨0, mem_closedBall_self hε.le⟩) (f ⟨v, hv⟩) / 2 := by
      rw [hf_iso.dist_eq, hf_iso.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
        dist_zero_left, dist_zero_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    have h2 : dist (f ⟨(2⁻¹ : ℝ) • v, hv2⟩) (f ⟨v, hv⟩) =
        dist (f ⟨0, mem_closedBall_self hε.le⟩) (f ⟨v, hv⟩) / 2 := by
      rw [hf_iso.dist_eq, hf_iso.dist_eq, Subtype.dist_eq, Subtype.dist_eq, dist_zero_left,
        dist_eq_norm, show (2⁻¹ : ℝ) • v - v = (-2⁻¹ : ℝ) • v by module, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      ring
    have hmid := eq_midpoint_of_dist_eq_half h1 h2
    rw [hf0] at hmid
    simpa only [midpoint_eq_smul_add, zero_add, invOf_eq_inv] using hmid
  have hf_pow : ∀ k : ℕ, ∀ v : X, ∀ hv : v ∈ closedBall (0 : X) ε,
      ∀ hvk : (2⁻¹ : ℝ) ^ k • v ∈ closedBall (0 : X) ε,
      f ⟨(2⁻¹ : ℝ) ^ k • v, hvk⟩ = (2⁻¹ : ℝ) ^ k • f ⟨v, hv⟩ := by
    intro k
    induction k with
    | zero =>
      intro v hv hvk
      simp only [pow_zero, one_smul]
    | succ k ih =>
      intro v hv hvk
      have hmid_mem : (2⁻¹ : ℝ) ^ k • v ∈ closedBall (0 : X) ε := by
        rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (pow_nonneg (by positivity) k)]
        have hp_le : (2⁻¹ : ℝ) ^ k ≤ 1 :=
          pow_le_one₀ (by positivity) (by norm_num)
        exact (mul_le_of_le_one_left (norm_nonneg v) hp_le).trans (mem_closedBall_zero_iff.mp hv)
      have hstep : f ⟨(2⁻¹ : ℝ) • ((2⁻¹ : ℝ) ^ k • v), by
          simpa only [pow_succ', mul_smul] using hvk⟩ =
          (2⁻¹ : ℝ) • f ⟨(2⁻¹ : ℝ) ^ k • v, hmid_mem⟩ :=
        hf_half ((2⁻¹ : ℝ) ^ k • v) hmid_mem _
      have harg : (⟨(2⁻¹ : ℝ) ^ (k + 1) • v, hvk⟩ : closedBall (0 : X) ε) =
          ⟨(2⁻¹ : ℝ) • ((2⁻¹ : ℝ) ^ k • v), by
            simpa only [pow_succ', mul_smul] using hvk⟩ :=
        Subtype.ext (by dsimp only; rw [pow_succ', mul_smul])
      rw [harg, hstep, ih v hv hmid_mem, smul_smul, ← pow_succ']
  let N : X → ℕ := fun u ↦ Nat.find (pow_inv_two_norm_le hε u)
  have hN_spec : ∀ u : X, (2⁻¹ : ℝ) ^ N u * ‖u‖ ≤ ε := fun u ↦
    Nat.find_spec (pow_inv_two_norm_le hε u)
  have hmem_pow : ∀ u : X, ∀ m : ℕ, (2⁻¹ : ℝ) ^ m * ‖u‖ ≤ ε →
      (2⁻¹ : ℝ) ^ m • u ∈ closedBall (0 : X) ε := fun u m hm ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (pow_nonneg (by positivity) m)]
    exact hm
  let T : X → Y := fun u ↦ (2 : ℝ) ^ N u • f ⟨(2⁻¹ : ℝ) ^ N u • u, hmem_pow u (N u) (hN_spec u)⟩
  have hT_mono : ∀ u : X, ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
      ∀ hm₁ : (2⁻¹ : ℝ) ^ m₁ * ‖u‖ ≤ ε, ∀ hm₂ : (2⁻¹ : ℝ) ^ m₂ * ‖u‖ ≤ ε,
      (2 : ℝ) ^ m₂ • f ⟨(2⁻¹ : ℝ) ^ m₂ • u, hmem_pow u m₂ hm₂⟩ =
        (2 : ℝ) ^ m₁ • f ⟨(2⁻¹ : ℝ) ^ m₁ • u, hmem_pow u m₁ hm₁⟩ := by
    intro u m₁ m₂ hle hm₁ hm₂
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hk_arg : (⟨(2⁻¹ : ℝ) ^ (m₁ + k) • u, hmem_pow u (m₁ + k) hm₂⟩ : closedBall (0 : X) ε) =
        ⟨(2⁻¹ : ℝ) ^ k • ((2⁻¹ : ℝ) ^ m₁ • u), by
          simpa only [add_comm m₁ k, pow_add, mul_smul] using hmem_pow u (m₁ + k) hm₂⟩ :=
      Subtype.ext (by dsimp only; rw [add_comm m₁ k, pow_add, mul_smul])
    rw [hk_arg, hf_pow k ((2⁻¹ : ℝ) ^ m₁ • u) (hmem_pow u m₁ hm₁), smul_smul, pow_add,
      mul_assoc, ← mul_pow, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_pow, mul_one]
  have hT_eq : ∀ u : X, ∀ m : ℕ, ∀ hm : (2⁻¹ : ℝ) ^ m * ‖u‖ ≤ ε,
      T u = (2 : ℝ) ^ m • f ⟨(2⁻¹ : ℝ) ^ m • u, hmem_pow u m hm⟩ := fun u m hm ↦ by
    rcases le_total (N u) m with hnm | hmn
    · exact (hT_mono u (N u) m hnm (hN_spec u) hm).symm
    · exact hT_mono u m (N u) hmn hm (hN_spec u)
  have hT_iso : Isometry T := Isometry.of_dist_eq fun u v ↦ by
    let M : ℕ := max (N u) (N v)
    have huM : (2⁻¹ : ℝ) ^ M * ‖u‖ ≤ ε :=
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left _ _))
        (norm_nonneg u)).trans (hN_spec u)
    have hvM : (2⁻¹ : ℝ) ^ M * ‖v‖ ≤ ε :=
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ _))
        (norm_nonneg v)).trans (hN_spec v)
    rw [hT_eq u M huM, hT_eq v M hvM, dist_smul₀,
      Real.norm_of_nonneg (pow_nonneg zero_le_two M), hf_iso.dist_eq, Subtype.dist_eq,
      dist_smul₀, Real.norm_of_nonneg (pow_nonneg (by positivity) M), ← mul_assoc, ← mul_pow,
      show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_pow, one_mul]
  let g₀ : X →ᵃⁱ[ℝ] Y := hT_iso.affineIsometryOfStrictConvexSpace
  let g : X →ᵃⁱ[ℝ] Y :=
    ((AffineIsometryEquiv.constVAdd ℝ Y (U x₀)).toAffineIsometry.comp g₀).comp
      (AffineIsometryEquiv.constVAdd ℝ X (-x₀)).toAffineIsometry
  refine ⟨g, fun x hx ↦ ?_⟩
  have hv_mem : x - x₀ ∈ closedBall (0 : X) ε := by
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact mem_closedBall.mp hx
  have hv_le : (2⁻¹ : ℝ) ^ 0 * ‖x - x₀‖ ≤ ε := by
    simpa only [pow_zero, one_mul] using mem_closedBall_zero_iff.mp hv_mem
  have hT_val : T (x - x₀) = U x - U x₀ := by
    rw [hT_eq (x - x₀) 0 hv_le]
    simp only [pow_zero, one_smul, f, add_sub_cancel]
  have hg_val : g x = U x₀ + T (x - x₀) := by
    change U x₀ +ᵥ g₀ (-x₀ +ᵥ x) = U x₀ + T (x - x₀)
    simp only [vadd_eq_add, neg_add_eq_sub, g₀, Isometry.affineIsometryOfStrictConvexSpace_apply]
  rw [hg_val, hT_val, add_sub_cancel]

/-- **Strictly-Convex-Target Local Isometries**: if `Y` is a strictly convex real normed space, then
any locally isometric map `U : X → Y` from any real normed space `X` (even without surjectivity,
completeness, or separability) agrees globally with an affine isometry `X →ᵃⁱ[ℝ] Y`. -/
theorem exists_affineIsometry_of_local_isometry_strictConvexSpace {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [StrictConvexSpace ℝ Y] {U : X → Y}
    (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    ∃ g : X →ᵃⁱ[ℝ] Y, ∀ x : X, U x = g x := by
  obtain ⟨ε₀, hε₀, hf₀⟩ := hloc 0
  obtain ⟨g, hg⟩ := exists_affineIsometry_of_closedBall_strictConvex hε₀ hf₀
  refine ⟨g, glue_affineMap_of_local_agreement g.toAffineMap hε₀ hg ?_⟩
  intro z _
  obtain ⟨r, hr, hfr⟩ := hloc z
  obtain ⟨g₂, hg₂⟩ := exists_affineIsometry_of_closedBall_strictConvex hr hfr
  exact ⟨r, hr, g₂.toAffineMap, hg₂⟩

/-- **Strictly-Convex-Target Local Isometries (Isometry Form)**: every locally isometric map into
a strictly convex real normed space is a global isometry. -/
theorem isometry_of_local_isometry_strictConvexSpace {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [StrictConvexSpace ℝ Y] {U : X → Y}
    (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    Isometry U := by
  obtain ⟨g, hg⟩ := exists_affineIsometry_of_local_isometry_strictConvexSpace hloc
  exact Isometry.of_dist_eq fun x₁ x₂ ↦ by rw [hg x₁, hg x₂, g.dist_map]

/-- **Strictly-Convex-Target Locally Isometric Bijections**: every bijective local isometry
`U : X ≃ Y` onto a strictly convex real normed space agrees globally with an affine surjective
isometry `X ≃ᵃⁱ[ℝ] Y`. -/
theorem exists_affineIsometryEquiv_of_bijective_local_isometry_strictConvex {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [StrictConvexSpace ℝ Y] (U : X ≃ Y)
    (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    ∃ g : X ≃ᵃⁱ[ℝ] Y, ∀ x : X, U x = g x := by
  obtain ⟨g, hg⟩ := exists_affineIsometry_of_local_isometry_strictConvexSpace (U := U) hloc
  exact ⟨affineIsometryEquiv_of_affineIsometry_of_equiv g hg, hg⟩

/-- **Automatic Inverse Continuity (Strictly Convex Target)**: any bijective local isometry onto a
strictly convex real normed space has continuous inverse. -/
theorem continuous_symm_of_bijective_local_isometry_strictConvex {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [StrictConvexSpace ℝ Y] (U : X ≃ Y)
    (hloc : ∀ x₀ : X, ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) :
    Continuous U.symm := by
  obtain ⟨g, hg⟩ := exists_affineIsometryEquiv_of_bijective_local_isometry_strictConvex U hloc
  have hsymm : (U.symm : Y → X) = g.symm := funext fun y ↦ by
    apply U.injective
    rw [U.apply_symm_apply, hg (g.symm y), g.apply_symm_apply]
  rw [hsymm]
  exact g.symm.continuous

end ScottishBookCorollaries

section Witnesses

/-- **Joint Intended-Domain Witness (Separable Surjective Local Isometries)**: the
infinite-dimensional separable real Banach space `lp (fun _ : ℕ ↦ ℝ) 2` is complete, separable,
and infinite-dimensional, and supports a concrete non-identity surjective local isometry
(`x ↦ lp.single 2 0 1 - x`) satisfying all hypotheses and conclusions of
`exists_affineIsometryEquiv_of_surjective_local_isometry`. -/
theorem exists_lpTwo_surjective_local_isometry_witness :
    CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ U : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2,
        U ≠ id ∧ Surjective U ∧
          (∀ x₀ : lp (fun _ : ℕ ↦ ℝ) 2,
            ∃ ε > 0, Isometry (fun x : closedBall x₀ ε ↦ U x.1)) ∧
          Isometry U ∧
          ∃ g : lp (fun _ : ℕ ↦ ℝ) 2 ≃ᵃⁱ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
            ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, U x = g x := by
  let e : lp (fun _ : ℕ ↦ ℝ) 2 ≃ᵃⁱ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (AffineIsometryEquiv.pointReflection ℝ (0 : lp (fun _ : ℕ ↦ ℝ) 2)).trans
      (AffineIsometryEquiv.constVAdd ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 0 (1 : ℝ)))
  have hsep : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  have hinf : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦
    @not_finite ℕ inferInstance
      (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite
  have hne : (⇑e : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) ≠ id := by
    intro h
    have h0 := congrFun h 0
    have he0 : e 0 = lp.single 2 0 (1 : ℝ) := by
      simp [e]
    have hv := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) (he0.symm.trans h0)
    simp [lp.single_apply] at hv
  exact ⟨inferInstance, hsep, hinf, e, hne, e.surjective,
    fun x₀ ↦ ⟨1, zero_lt_one, e.isometry.comp isometry_subtype_coe⟩,
    e.isometry, e, fun _ ↦ rfl⟩

/-- **Joint Intended-Domain Witness (Sphere-Local Bijection Counterexample)**: on the
infinite-dimensional separable real Banach space `lp (fun _ : ℕ ↦ ℝ) 2`, there exists a bijection
restricting to an isometry on a sphere around every point that is not globally isometric. -/
theorem exists_lpTwo_bijective_local_sphere_isometry_not_isometry :
    ∃ U : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2,
      Bijective U ∧
      (∀ x₀ : lp (fun _ : ℕ ↦ ℝ) 2,
        ∃ ε > 0, Isometry (fun x : sphere x₀ ε ↦ U x.1)) ∧
      ¬ Isometry U := by
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨⟨lp.single 2 0 (1 : ℝ), 0, fun h ↦ by
    have hv := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h
    simp [lp.single_apply] at hv⟩⟩
  exact @exists_bijective_local_sphere_isometry_not_isometry (lp (fun _ : ℕ ↦ ℝ) 2) _ _ hnt

end Witnesses

end NormedSpace

end Papers.arxiv_2308_03339
