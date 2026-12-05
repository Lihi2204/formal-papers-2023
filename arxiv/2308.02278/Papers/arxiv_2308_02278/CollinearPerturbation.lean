module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyu Lei, Jiayu Zhang, and Yinyu Ye,
   "Blessing of High-Order Dimensionality: from Non-Convex to Convex Optimization for Sensor
   Network Localization", arXiv:2308.02278v1 (v1), https://arxiv.org/abs/2308.02278v1. Original
   paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2308_02278.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr

/-!
# Collinear-Anchor Perturbations and Multiple Local Minimizers of SNL Loss Functions

Formalization of the collinear-anchor reflection symmetry and perturbation result for the Sensor
Network Localization (SNL) `(b, c)` loss function, together with a standing-assumption-compliant
counterexample when all sensors lie on the line of anchors.

## Main declarations

* **Orthogonal reflection across affine subspaces**:
  `Papers.arxiv_2308_02278.reflectAcrossAffine`,
  `Papers.arxiv_2308_02278.reflectAcrossAffine_of_mem`,
  `Papers.arxiv_2308_02278.reflectAcrossAffine_involutive`,
  `Papers.arxiv_2308_02278.norm_reflectAcrossAffine_sub`,
  `Papers.arxiv_2308_02278.reflectAcrossAffine_eq_self_iff`,
  `Papers.arxiv_2308_02278.reflectSensorsHomeomorph`,
  `Papers.arxiv_2308_02278.loss_reflectAcrossAffine_eq`,
  `Papers.arxiv_2308_02278.isSnlSolution_reflectAcrossAffine_iff`.
* **Persistence of two local minimizers under anchor perturbation**:
  `Papers.arxiv_2308_02278.exists_two_isLocalMin_of_collinear_anchors`,
  `Papers.arxiv_2308_02278.eventually_exists_two_isLocalMin_of_collinear_anchors`.
* **Sharpness when all sensors lie on the anchor line**:
  `Papers.arxiv_2308_02278.collinearSensorOnLineFramework`,
  `Papers.arxiv_2308_02278.collinearPerturbedAnchors`,
  `Papers.arxiv_2308_02278.isGloballyRigid_collinearSensorOnLine`,
  `Papers.arxiv_2308_02278.isLocallyRigid_collinearSensorOnLine`,
  `Papers.arxiv_2308_02278.collinear_anchorPos_collinearSensorOnLine`,
  `Papers.arxiv_2308_02278.injective_anchorPos_collinearSensorOnLine`,
  `Papers.arxiv_2308_02278.not_collinear_collinearPerturbedAnchors`,
  `Papers.arxiv_2308_02278.tendsto_collinearPerturbedAnchors`,
  `Papers.arxiv_2308_02278.unique_isLocalMin_collinearSensorOnLine_two_one`,
  `Papers.arxiv_2308_02278.unique_isLocalMin_collinearSensorOnLine_two_two`,
  `Papers.arxiv_2308_02278.not_exists_two_isLocalMin_collinearSensorOnLine_two_one`,
  `Papers.arxiv_2308_02278.not_exists_two_isLocalMin_collinearSensorOnLine_two_two`.
* **Concrete non-vacuity witness**:
  `Papers.arxiv_2308_02278.twoAnchorCollinearOffLineFramework`,
  `Papers.arxiv_2308_02278.isLocallyRigid_twoAnchorCollinearOffLine`,
  `Papers.arxiv_2308_02278.collinear_anchorPos_twoAnchorCollinearOffLine`,
  `Papers.arxiv_2308_02278.not_collinear_vertexPos_twoAnchorCollinearOffLine`,
  `Papers.arxiv_2308_02278.exists_two_isLocalMin_twoAnchorCollinearOffLine`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2308.02278v1`):

* Section 3.2 (`\label{qualitative_sufficient_two_local_minimizers}`, lines 633–657):
  `reflectAcrossAffine`, `loss_reflectAcrossAffine_eq`,
  `exists_two_isLocalMin_of_collinear_anchors`,
  `eventually_exists_two_isLocalMin_of_collinear_anchors`.
-/

@[expose] public section

namespace Papers.arxiv_2308_02278

/-! ### Orthogonal reflection across an affine subspace -/

/-- Every linear subspace of `EuclideanSpace ℝ (Fin d)` is finite-dimensional over `ℝ`, hence
complete, and therefore admits an orthogonal projection. -/
instance instHasOrthogonalProjectionEuclideanSubmodule {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : K.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (EuclideanSpace ℝ (Fin d)) _ _ _ K
    (FiniteDimensional.completeSpace ℝ K)

/-- Orthogonal reflection of a point across a nonempty affine subspace `L` of
`EuclideanSpace ℝ (Fin d)`, defined as `p₀ + L.direction.reflection (x - p₀)` for `p₀ ∈ L`. -/
noncomputable def reflectAcrossAffine {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  hL.some + L.direction.reflection (x - hL.some)

/-- Definitional unfolding of `Papers.arxiv_2308_02278.reflectAcrossAffine`. -/
theorem reflectAcrossAffine_def {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    reflectAcrossAffine L hL x = hL.some + L.direction.reflection (x - hL.some) :=
  rfl

/-- `reflectAcrossAffine L hL x` is independent of the basepoint `p₀ ∈ L`. -/
theorem reflectAcrossAffine_of_mem {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {p₀ : EuclideanSpace ℝ (Fin d)} (hp₀ : p₀ ∈ (L : Set (EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d)) :
    reflectAcrossAffine L hL x = p₀ + L.direction.reflection (x - p₀) := by
  rw [reflectAcrossAffine_def]
  have hmem : p₀ - hL.some ∈ L.direction := L.vsub_mem_direction hp₀ hL.some_mem
  have hrefl : L.direction.reflection (p₀ - hL.some) = p₀ - hL.some :=
    Submodule.reflection_mem_subspace_eq_self hmem
  have hsplit : x - hL.some = (x - p₀) + (p₀ - hL.some) := by abel
  rw [hsplit, map_add, hrefl]
  abel

/-- Orthogonal reflection across `L` is an involution. -/
@[simp]
theorem reflectAcrossAffine_involutive {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    reflectAcrossAffine L hL (reflectAcrossAffine L hL x) = x := by
  rw [reflectAcrossAffine_def, reflectAcrossAffine_def, add_sub_cancel_left,
    Submodule.reflection_reflection, add_sub_cancel]

/-- Orthogonal reflection across `L` preserves Euclidean distances. -/
@[simp]
theorem norm_reflectAcrossAffine_sub {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖reflectAcrossAffine L hL x - reflectAcrossAffine L hL y‖ = ‖x - y‖ := by
  rw [reflectAcrossAffine_def, reflectAcrossAffine_def, add_sub_add_left_eq_sub, ← map_sub,
    sub_sub_sub_cancel_right, LinearIsometryEquiv.norm_map]

/-- A point is fixed by `reflectAcrossAffine L hL` if and only if it belongs to `L`. -/
@[simp]
theorem reflectAcrossAffine_eq_self_iff {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    reflectAcrossAffine L hL x = x ↔ x ∈ (L : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [reflectAcrossAffine_def]
  constructor
  · intro h
    have hsub : L.direction.reflection (x - hL.some) = x - hL.some :=
      eq_sub_of_add_eq' h
    have hdir : x - hL.some ∈ L.direction :=
      (Submodule.reflection_eq_self_iff (x - hL.some)).mp hsub
    have hvadd : (x - hL.some) +ᵥ hL.some ∈ L :=
      AffineSubspace.vadd_mem_of_mem_direction hdir hL.some_mem
    simpa [vadd_eq_add] using hvadd
  · intro hx
    have hdir : x - hL.some ∈ L.direction := L.vsub_mem_direction hx hL.some_mem
    rw [Submodule.reflection_mem_subspace_eq_self hdir, add_sub_cancel]

/-- Every point of `L` is equidistant from `x` and `reflectAcrossAffine L hL x`. -/
theorem norm_sub_reflectAcrossAffine_of_mem {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ (L : Set (EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖a - reflectAcrossAffine L hL x‖ = ‖a - x‖ := by
  calc
    ‖a - reflectAcrossAffine L hL x‖
        = ‖reflectAcrossAffine L hL a - reflectAcrossAffine L hL x‖ := by
          rw [(reflectAcrossAffine_eq_self_iff L hL a).mpr ha]
    _ = ‖a - x‖ := norm_reflectAcrossAffine_sub L hL a x

/-- `reflectAcrossAffine L hL` is continuous. -/
theorem continuous_reflectAcrossAffine {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    Continuous (reflectAcrossAffine L hL) := by
  have hfun : reflectAcrossAffine L hL = fun x ↦ hL.some + L.direction.reflection (x - hL.some) :=
    rfl
  rw [hfun]
  exact continuous_const.add
    (L.direction.reflection.continuous.comp (continuous_id.sub continuous_const))

/-- Sensor-wise orthogonal reflection across `L` as a self-homeomorphism of configuration space
`Fin n → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def reflectSensorsHomeomorph {n d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    (Fin n → EuclideanSpace ℝ (Fin d)) ≃ₜ (Fin n → EuclideanSpace ℝ (Fin d)) where
  toFun x j := reflectAcrossAffine L hL (x j)
  invFun x j := reflectAcrossAffine L hL (x j)
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  continuous_toFun :=
    continuous_pi fun j ↦ (continuous_reflectAcrossAffine L hL).comp (continuous_apply j)
  continuous_invFun :=
    continuous_pi fun j ↦ (continuous_reflectAcrossAffine L hL).comp (continuous_apply j)

@[simp]
theorem reflectSensorsHomeomorph_apply {n d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    reflectSensorsHomeomorph L hL x j = reflectAcrossAffine L hL (x j) :=
  rfl

@[simp]
theorem reflectSensorsHomeomorph_symm {n d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    (reflectSensorsHomeomorph (n := n) L hL).symm = reflectSensorsHomeomorph L hL :=
  rfl

@[simp]
theorem sym2Dist_reflectAcrossAffine {n d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (e : Sym2 (Fin n)) :
    sym2Dist (fun j ↦ reflectAcrossAffine L hL (x j)) e = sym2Dist x e := by
  induction e using Sym2.ind with
  | _ i j => simp

/-- If all anchors of `ρ` lie in an affine subspace `L`, reflecting all sensors across `L`
preserves `ρ.loss b c` everywhere. -/
theorem loss_reflectAcrossAffine_eq {n m d : ℕ} (ρ : SnlFramework n m d)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (ha : ∀ i : Fin m, ρ.anchorPos i ∈ (L : Set (EuclideanSpace ℝ (Fin d))))
    (b c : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ρ.loss b c (fun j ↦ reflectAcrossAffine L hL (x j)) = ρ.loss b c x := by
  rw [SnlFramework.loss_def, SnlFramework.loss_def, SnlProblem.snlLoss_def, SnlProblem.snlLoss_def]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sym2Dist_reflectAcrossAffine]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [SnlFramework.toSnlProblem_anchorPos, norm_sub_reflectAcrossAffine_of_mem L hL (ha e.1)]

/-- If all anchors of `ρ` lie in an affine subspace `L`, reflecting all sensors across `L`
preserves solutions to `ρ.toSnlProblem`. -/
theorem isSnlSolution_reflectAcrossAffine_iff {n m d : ℕ} (ρ : SnlFramework n m d)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (ha : ∀ i : Fin m, ρ.anchorPos i ∈ (L : Set (EuclideanSpace ℝ (Fin d))))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ρ.toSnlProblem.IsSnlSolution (fun j ↦ reflectAcrossAffine L hL (x j)) ↔
      ρ.toSnlProblem.IsSnlSolution x := by
  rw [SnlProblem.isSnlSolution_def, SnlProblem.isSnlSolution_def]
  refine and_congr (forall₂_congr fun e _ ↦ ?_) (forall₂_congr fun e _ ↦ ?_)
  · rw [SnlFramework.toSnlProblem_anchorPos, norm_sub_reflectAcrossAffine_of_mem L hL (ha e.1)]
  · rw [sym2Dist_reflectAcrossAffine]

/-! ### Persistence of two local minimizers under anchor perturbation -/

/-- A locally rigid framework whose combined vertex set is not collinear has at least one anchor
(`Nonempty (Fin m)`), since an anchor-free framework with `n ≥ 1` sensors admits arbitrarily small
nonzero uniform translations preserving all sensor-sensor distances. -/
private lemma nonempty_fin_anchors_of_isLocallyRigid_of_not_collinear {n m d : ℕ}
    (ρ : SnlFramework n m d) (h_rigid : ρ.IsLocallyRigid) (hd : 0 < d)
    (h_noncol : ¬ Collinear ℝ (Set.range ρ.vertexPos)) : Nonempty (Fin m) := by
  by_contra hm
  rw [not_nonempty_iff] at hm
  have hn : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have hempty : IsEmpty (Fin n ⊕ Fin m) := inferInstance
    have hrange : Set.range ρ.vertexPos = ∅ := Set.range_eq_empty ρ.vertexPos
    rw [hrange] at h_noncol
    exact h_noncol (collinear_empty ℝ (EuclideanSpace ℝ (Fin d)))
  obtain ⟨j₀⟩ := hn
  let k₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨U, hU, huniq⟩ := ρ.isLocallyRigid_iff.mp h_rigid
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  let x' : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ ρ.sensorPos j + δ' • e₀
  have hx'_mem : x' ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro j
    rw [dist_eq_norm]
    have hsub : x' j - ρ.sensorPos j = δ' • e₀ := add_sub_cancel_left (ρ.sensorPos j) (δ' • e₀)
    rw [hsub, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos hδ'_pos]
    exact half_lt_self hδ_pos
  have hx'_sol : ρ.toSnlProblem.IsSnlSolution x' := by
    rw [SnlProblem.isSnlSolution_def]
    refine ⟨fun e _ ↦ hm.elim e.1, fun e _ ↦ ?_⟩
    induction e using Sym2.ind with
    | _ i j =>
      simp only [sym2Dist_mk, SnlFramework.toSnlProblem_sensorDist]
      have hdiff : x' i - x' j = ρ.sensorPos i - ρ.sensorPos j := by
        simp only [x']
        abel
      rw [hdiff]
  have heq : x' = ρ.sensorPos := huniq x' hx'_mem hx'_sol
  have hj₀ : ρ.sensorPos j₀ + δ' • e₀ = ρ.sensorPos j₀ := congrFun heq j₀
  have hzero : δ' • e₀ = 0 := add_eq_left.mp hj₀
  have hnorm_zero : ‖δ' • e₀‖ = 0 := by rw [hzero, norm_zero]
  rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos hδ'_pos] at hnorm_zero
  exact hδ'_pos.ne' hnorm_zero

/-- If the anchors are collinear while the combined vertex set is not collinear, at least one
sensor lies outside the affine span of the anchors. -/
private lemma exists_sensor_notMem_affineSpan_anchors {n m d : ℕ} (ρ : SnlFramework n m d)
    (h_col : Collinear ℝ (Set.range ρ.anchorPos))
    (h_noncol : ¬ Collinear ℝ (Set.range ρ.vertexPos)) :
    ∃ j : Fin n,
      ρ.sensorPos j ∉ (affineSpan ℝ (Set.range ρ.anchorPos) : Set (EuclideanSpace ℝ (Fin d))) := by
  by_contra h_all
  push Not at h_all
  apply h_noncol
  have hsub : Set.range ρ.vertexPos ⊆
      (affineSpan ℝ (Set.range ρ.anchorPos) : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨u | i, rfl⟩
    · exact h_all u
    · exact subset_affineSpan ℝ (Set.range ρ.anchorPos) ⟨i, rfl⟩
  have hvspan : vectorSpan ℝ (Set.range ρ.vertexPos) ≤
      vectorSpan ℝ (Set.range ρ.anchorPos) := by
    rw [← direction_affineSpan, ← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.mpr hsub)
  exact (Submodule.rank_mono hvspan).trans h_col

/-- Joint continuity of `(a', x) ↦ ({ ρ with anchorPos := a' }).loss b c x` for nonnegative
exponents `b` and `c`. -/
private lemma continuous_perturbed_loss {n m d : ℕ} (ρ : SnlFramework n m d) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Continuous (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      ({ ρ with anchorPos := p.1 } : SnlFramework n m d).loss b c p.2) := by
  have hfun : (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      ({ ρ with anchorPos := p.1 } : SnlFramework n m d).loss b c p.2) =
      fun p ↦ ∑ e ∈ sensorEdges ρ.graph, |sym2Dist p.2 e ^ b - sym2Dist ρ.sensorPos e ^ b| ^ c +
        ∑ e ∈ anchorEdges ρ.graph,
          |‖p.1 e.1 - p.2 e.2‖ ^ b - ‖p.1 e.1 - ρ.sensorPos e.2‖ ^ b| ^ c := by
    ext p
    rw [SnlFramework.loss_def, SnlProblem.snlLoss_def]
    rfl
  rw [hfun]
  have hsym : ∀ e : Sym2 (Fin n),
      Continuous (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
          (Fin n → EuclideanSpace ℝ (Fin d)) ↦ sym2Dist p.2 e) := by
    intro e
    induction e using Sym2.ind with
    | _ i j =>
      simpa [sym2Dist_mk] using
        (((continuous_apply i).comp continuous_snd).sub
          ((continuous_apply j).comp continuous_snd)).norm
  have h1 : Continuous (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      ∑ e ∈ sensorEdges ρ.graph, |sym2Dist p.2 e ^ b - sym2Dist ρ.sensorPos e ^ b| ^ c) := by
    refine continuous_finsetSum (sensorEdges ρ.graph) fun e _ ↦ ?_
    exact (Real.continuous_rpow_const hc).comp
      (((Real.continuous_rpow_const hb).comp (hsym e)).sub continuous_const).abs
  have h2 : Continuous (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      ∑ e ∈ anchorEdges ρ.graph,
        |‖p.1 e.1 - p.2 e.2‖ ^ b - ‖p.1 e.1 - ρ.sensorPos e.2‖ ^ b| ^ c) := by
    refine continuous_finsetSum (anchorEdges ρ.graph) fun e _ ↦ ?_
    have hn1 : Continuous (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦ ‖p.1 e.1 - p.2 e.2‖) :=
      (((continuous_apply e.1).comp continuous_fst).sub
        ((continuous_apply e.2).comp continuous_snd)).norm
    have hn2 : Continuous (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦ ‖p.1 e.1 - ρ.sensorPos e.2‖) :=
      (((continuous_apply e.1).comp continuous_fst).sub continuous_const).norm
    exact (Real.continuous_rpow_const hc).comp
      (((Real.continuous_rpow_const hb).comp hn1).sub
        ((Real.continuous_rpow_const hb).comp hn2)).abs
  exact h1.add h2

/-- Let `ρ` be a locally rigid planar sensor-anchor framework with collinear anchors whose combined
set of vertices is not collinear (so at least one sensor lies off the line of anchors). For any
positive loss exponents `b > 0` and `c > 0`, every sufficiently small perturbation `a'` of
`ρ.anchorPos` yields a framework whose `(b, c)` loss function possesses at least two distinct local
minimizers. -/
theorem exists_two_isLocalMin_of_collinear_anchors {n m : ℕ} (ρ : SnlFramework n m 2)
    (h_rigid : ρ.IsLocallyRigid) (h_col : Collinear ℝ (Set.range ρ.anchorPos))
    (h_noncol : ¬ Collinear ℝ (Set.range ρ.vertexPos))
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ ε > 0, ∀ a' : Fin m → EuclideanSpace ℝ (Fin 2), dist a' ρ.anchorPos < ε →
      ∃ y₁ y₂ : Fin n → EuclideanSpace ℝ (Fin 2), y₁ ≠ y₂ ∧
        IsLocalMin (({ ρ with anchorPos := a' } : SnlFramework n m 2).loss b c) y₁ ∧
        IsLocalMin (({ ρ with anchorPos := a' } : SnlFramework n m 2).loss b c) y₂ := by
  have hm : Nonempty (Fin m) :=
    nonempty_fin_anchors_of_isLocallyRigid_of_not_collinear ρ h_rigid (by decide) h_noncol
  obtain ⟨i₀⟩ := hm
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := affineSpan ℝ (Set.range ρ.anchorPos)
  have hL : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨ρ.anchorPos i₀, subset_affineSpan ℝ (Set.range ρ.anchorPos) ⟨i₀, rfl⟩⟩
  have haL : ∀ i : Fin m, ρ.anchorPos i ∈ (L : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun i ↦ subset_affineSpan ℝ (Set.range ρ.anchorPos) ⟨i, rfl⟩
  obtain ⟨j₀, hj₀⟩ := exists_sensor_notMem_affineSpan_anchors ρ h_col h_noncol
  have hn : Nonempty (Fin n) := ⟨j₀⟩
  let y₁ : Fin n → EuclideanSpace ℝ (Fin 2) := ρ.sensorPos
  let R := reflectSensorsHomeomorph (n := n) L hL
  let y₂ : Fin n → EuclideanSpace ℝ (Fin 2) := R y₁
  have hy₁₂ : y₁ ≠ y₂ := by
    intro heq
    have hj : reflectAcrossAffine L hL (ρ.sensorPos j₀) = ρ.sensorPos j₀ :=
      (congrFun heq j₀).symm
    exact hj₀ ((reflectAcrossAffine_eq_self_iff L hL (ρ.sensorPos j₀)).mp hj)
  have hdist_pos : 0 < dist y₁ y₂ := dist_pos.mpr hy₁₂
  -- Isolate y₂ via homeomorphism R and ρ.IsLocallyRigid
  obtain ⟨U, hU, huniq⟩ := ρ.isLocallyRigid_iff.mp h_rigid
  have hpre_nhds : R ⁻¹' U ∈ nhds y₂ := by
    have hy₂R : R y₂ = y₁ := by ext j; simp [R, y₂, y₁]
    exact R.continuous.continuousAt.preimage_mem_nhds (hy₂R.symm ▸ hU)
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  let r₀ : ℝ := min (r₁ / 2) (dist y₁ y₂ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁_pos) (half_pos hdist_pos)
  have hr₀_lt_r₁ : r₀ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
  have hy₁_notin_cball : y₁ ∉ Metric.closedBall y₂ r₀ := by
    rw [Metric.mem_closedBall, not_le]
    exact (min_le_right _ _).trans_lt (half_lt_self hdist_pos)
  -- On Metric.sphere y₂ r₀, ρ.loss b c is strictly positive
  have hsphere_pos : ∀ z ∈ Metric.sphere y₂ r₀, 0 < ρ.loss b c z := by
    intro z hz
    have hlt : 0 ≤ ρ.loss b c z := ρ.toSnlProblem.snlLoss_nonneg b c z
    refine lt_of_le_of_ne hlt fun hzero ↦ ?_
    have hz_sol : ρ.toSnlProblem.IsSnlSolution z :=
      (ρ.toSnlProblem.snlLoss_eq_zero_iff_isSnlSolution hb hc z).mp hzero.symm
    have hRz_sol : ρ.toSnlProblem.IsSnlSolution (R z) :=
      (isSnlSolution_reflectAcrossAffine_iff ρ L hL haL z).mpr hz_sol
    have hz_ball : z ∈ Metric.ball y₂ r₁ := by
      rw [Metric.mem_ball, Metric.mem_sphere.mp hz]
      exact hr₀_lt_r₁
    have hRz_mem : R z ∈ U := hr₁_ball hz_ball
    have hRz_eq : R z = y₁ := huniq (R z) hRz_mem hRz_sol
    have hz_eq : z = y₂ := by
      calc
        z = R (R z) := by ext j; simp [R]
        _ = R y₁ := by rw [hRz_eq]
        _ = y₂ := rfl
    have hr₀_zero : r₀ = 0 := by
      have hm_z := Metric.mem_sphere.mp hz
      rwa [hz_eq, dist_self, eq_comm] at hm_z
    exact hr₀_pos.ne' hr₀_zero
  -- Minimum μ of ρ.loss b c on the compact nonempty sphere Metric.sphere y₂ r₀
  have hsphere_compact : IsCompact (Metric.sphere y₂ r₀) := isCompact_sphere y₂ r₀
  have hsphere_nonempty : (Metric.sphere y₂ r₀).Nonempty :=
    NormedSpace.sphere_nonempty.mpr hr₀_pos.le
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    hsphere_compact.exists_isMinOn hsphere_nonempty
      (ρ.toSnlProblem.snlLoss_continuous hb.le hc.le).continuousOn
  let μ : ℝ := ρ.loss b c z₀
  have hμ_pos : 0 < μ := hsphere_pos z₀ hz₀_mem
  have hμ_le : ∀ z ∈ Metric.sphere y₂ r₀, μ ≤ ρ.loss b c z := fun z hz ↦ hz₀_min hz
  -- Uniform continuity of joint loss on closedBall a₀ 1 × closedBall y₂ r₀
  let F : (Fin m → EuclideanSpace ℝ (Fin 2)) × (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun p ↦ ({ ρ with anchorPos := p.1 } : SnlFramework n m 2).loss b c p.2
  have hF_cont : Continuous F := continuous_perturbed_loss ρ hb.le hc.le
  let K₁ : Set (Fin m → EuclideanSpace ℝ (Fin 2)) := Metric.closedBall ρ.anchorPos 1
  let K₂ : Set (Fin n → EuclideanSpace ℝ (Fin 2)) := Metric.closedBall y₂ r₀
  have hK_compact : IsCompact (K₁ ×ˢ K₂) :=
    (isCompact_closedBall ρ.anchorPos 1).prod (isCompact_closedBall y₂ r₀)
  have hF_ucont : UniformContinuousOn F (K₁ ×ˢ K₂) :=
    hK_compact.uniformContinuousOn_of_continuous hF_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hF_ucont (μ / 3) (by linarith)
  let ε : ℝ := min 1 δ
  refine ⟨ε, lt_min zero_lt_one hδ_pos, fun a' ha' ↦ ?_⟩
  have ha'_K₁ : a' ∈ K₁ := by
    rw [Metric.mem_closedBall]
    exact (ha'.trans_le (min_le_left 1 δ)).le
  have ha₀_K₁ : ρ.anchorPos ∈ K₁ := Metric.mem_closedBall_self zero_le_one
  have ha'_δ : dist a' ρ.anchorPos < δ := ha'.trans_le (min_le_right 1 δ)
  have hF_close : ∀ x ∈ K₂, |F (a', x) - ρ.loss b c x| < μ / 3 := by
    intro x hx
    have hdist_prod : dist (a', x) (ρ.anchorPos, x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact ha'_δ
    have h := hδ_uc (a', x) ⟨ha'_K₁, hx⟩ (ρ.anchorPos, x) ⟨ha₀_K₁, hx⟩ hdist_prod
    have hρ : F (ρ.anchorPos, x) = ρ.loss b c x := rfl
    rwa [Real.dist_eq, hρ] at h
  -- Evaluate F (a', y₂) < μ / 3 and F (a', z) > 2 * μ / 3 on sphere
  have hy₂_zero : ρ.loss b c y₂ = 0 := by
    rw [show y₂ = fun j ↦ reflectAcrossAffine L hL (y₁ j) from rfl,
      loss_reflectAcrossAffine_eq ρ L hL haL b c y₁]
    exact ρ.loss_sensorPos_eq_zero b hc
  have hy₂_K₂ : y₂ ∈ K₂ := Metric.mem_closedBall_self hr₀_pos.le
  have hFy₂ : F (a', y₂) < μ / 3 := by
    have h := (abs_lt.mp (hF_close y₂ hy₂_K₂)).2
    linarith
  have hFsphere : ∀ z ∈ Metric.sphere y₂ r₀, 2 * μ / 3 < F (a', z) := by
    intro z hz
    have hz_K₂ : z ∈ K₂ := Metric.sphere_subset_closedBall hz
    have h := (abs_lt.mp (hF_close z hz_K₂)).1
    have hμz := hμ_le z hz
    linarith
  -- Minimize perturbed loss τ.loss b c on K₂ = Metric.closedBall y₂ r₀
  let τ : SnlFramework n m 2 := { ρ with anchorPos := a' }
  have hτ_cont : Continuous (τ.loss b c) := τ.toSnlProblem.snlLoss_continuous hb.le hc.le
  obtain ⟨y₂', hy₂'_mem, hy₂'_min⟩ :=
    (isCompact_closedBall y₂ r₀).exists_isMinOn ⟨y₂, hy₂_K₂⟩ hτ_cont.continuousOn
  have hy₂'_not_sphere : y₂' ∉ Metric.sphere y₂ r₀ := by
    intro hsph
    have hgt : 2 * μ / 3 < τ.loss b c y₂' := hFsphere y₂' hsph
    have hle : τ.loss b c y₂' ≤ τ.loss b c y₂ := hy₂'_min hy₂_K₂
    have hlt : τ.loss b c y₂ < μ / 3 := hFy₂
    linarith
  have hy₂'_ball : y₂' ∈ Metric.ball y₂ r₀ := by
    rw [Metric.mem_ball]
    have hle : dist y₂' y₂ ≤ r₀ := Metric.mem_closedBall.mp hy₂'_mem
    have hne : dist y₂' y₂ ≠ r₀ := Metric.mem_sphere.not.mp hy₂'_not_sphere
    exact lt_of_le_of_ne hle hne
  have hy₂'_localMin : IsLocalMin (τ.loss b c) y₂' :=
    hy₂'_min.isLocalMin (Metric.closedBall_mem_nhds_of_mem hy₂'_ball)
  have hy₁_localMin : IsLocalMin (τ.loss b c) y₁ := τ.isLocalMin_loss_sensorPos b hc
  have hy₁_ne_y₂' : y₁ ≠ y₂' := by
    intro heq
    exact hy₁_notin_cball (heq ▸ hy₂'_mem)
  exact ⟨y₁, y₂', hy₁_ne_y₂', hy₁_localMin, hy₂'_localMin⟩

/-- Neighborhood-filter formulation of `exists_two_isLocalMin_of_collinear_anchors`: eventually in
`nhds ρ.anchorPos`, the perturbed framework possesses at least two distinct local minimizers of its
`(b, c)` loss function. -/
theorem eventually_exists_two_isLocalMin_of_collinear_anchors {n m : ℕ} (ρ : SnlFramework n m 2)
    (h_rigid : ρ.IsLocallyRigid) (h_col : Collinear ℝ (Set.range ρ.anchorPos))
    (h_noncol : ¬ Collinear ℝ (Set.range ρ.vertexPos))
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ a' in nhds ρ.anchorPos,
      ∃ y₁ y₂ : Fin n → EuclideanSpace ℝ (Fin 2), y₁ ≠ y₂ ∧
        IsLocalMin (({ ρ with anchorPos := a' } : SnlFramework n m 2).loss b c) y₁ ∧
        IsLocalMin (({ ρ with anchorPos := a' } : SnlFramework n m 2).loss b c) y₂ := by
  obtain ⟨ε, hε, hall⟩ :=
    exists_two_isLocalMin_of_collinear_anchors ρ h_rigid h_col h_noncol hb hc
  exact Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun a' ha' ↦ hall a' ha'⟩

/-! ### Sharpness when all sensors lie on the line of anchors -/

private lemma norm_sub_vec2_sq_collinear (v : EuclideanSpace ℝ (Fin 2)) (x₂ y₂ : ℝ) :
    ‖v - vec2 x₂ y₂‖ ^ 2 = (v 0 - x₂) ^ 2 + (v 1 - y₂) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma sensorEdges_completeBipartite_one (m : ℕ) :
    sensorEdges (completeBipartiteGraph (Fin 1) (Fin m)) = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ i j => simp

private lemma anchorEdges_completeBipartite_one (m : ℕ) :
    anchorEdges (completeBipartiteGraph (Fin 1) (Fin m)) = Finset.univ := by
  ext ⟨i, j⟩
  simp

/-- The 4-anchor, 1-sensor planar framework with complete sensor-anchor graph, sensor at `(0, 0)`,
and 4 distinct collinear anchors `(-1, 0), (1, 0), (-2, 0), (2, 0)` (active target distances
`1, 1, 2, 2 > 0`), whose sensor lies on the line of anchors. -/
noncomputable def collinearSensorOnLineFramework : SnlFramework 1 4 2 where
  graph := completeBipartiteGraph (Fin 1) (Fin 4)
  no_anchor_adj := isSensorAnchorGraph_iff.mpr (by simp)
  sensorPos := fun _ ↦ vec2 0 0
  anchorPos := ![vec2 (-1) 0, vec2 1 0, vec2 (-2) 0, vec2 2 0]

@[simp]
theorem collinearSensorOnLineFramework_graph :
    collinearSensorOnLineFramework.graph = completeBipartiteGraph (Fin 1) (Fin 4) := rfl

@[simp]
theorem collinearSensorOnLineFramework_sensorPos (j : Fin 1) :
    collinearSensorOnLineFramework.sensorPos j = vec2 0 0 := rfl

@[simp]
theorem collinearSensorOnLineFramework_anchorPos_zero :
    collinearSensorOnLineFramework.anchorPos 0 = vec2 (-1) 0 := rfl

@[simp]
theorem collinearSensorOnLineFramework_anchorPos_one :
    collinearSensorOnLineFramework.anchorPos 1 = vec2 1 0 := rfl

@[simp]
theorem collinearSensorOnLineFramework_anchorPos_two :
    collinearSensorOnLineFramework.anchorPos 2 = vec2 (-2) 0 := rfl

@[simp]
theorem collinearSensorOnLineFramework_anchorPos_three :
    collinearSensorOnLineFramework.anchorPos 3 = vec2 2 0 := rfl

/-- Perturbed anchor family `(-1, δ), (1, -δ), (-2, -δ), (2, δ)`, which is non-collinear for every
`δ ≠ 0` and converges to `collinearSensorOnLineFramework.anchorPos` as `δ → 0`. -/
def collinearPerturbedAnchors (δ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![vec2 (-1) δ, vec2 1 (-δ), vec2 (-2) (-δ), vec2 2 δ]

@[simp]
theorem collinearPerturbedAnchors_zero_idx (δ : ℝ) :
    collinearPerturbedAnchors δ 0 = vec2 (-1) δ := rfl

@[simp]
theorem collinearPerturbedAnchors_one_idx (δ : ℝ) :
    collinearPerturbedAnchors δ 1 = vec2 1 (-δ) := rfl

@[simp]
theorem collinearPerturbedAnchors_two_idx (δ : ℝ) :
    collinearPerturbedAnchors δ 2 = vec2 (-2) (-δ) := rfl

@[simp]
theorem collinearPerturbedAnchors_three_idx (δ : ℝ) :
    collinearPerturbedAnchors δ 3 = vec2 2 δ := rfl

@[simp]
theorem collinearPerturbedAnchors_at_zero :
    collinearPerturbedAnchors 0 = collinearSensorOnLineFramework.anchorPos := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp

/-- `collinearSensorOnLineFramework` is globally rigid. -/
theorem isGloballyRigid_collinearSensorOnLine :
    collinearSensorOnLineFramework.IsGloballyRigid := by
  rw [SnlFramework.isGloballyRigid_iff]
  intro x hx
  have hanc := (SnlProblem.isSnlSolution_def _ _).mp hx |>.1
  have h0 := hanc (0, 0) (by simp)
  have h1 := hanc (1, 0) (by simp)
  simp only [SnlFramework.toSnlProblem_anchorPos, SnlFramework.toSnlProblem_anchorDist,
    collinearSensorOnLineFramework_anchorPos_zero, collinearSensorOnLineFramework_anchorPos_one,
    collinearSensorOnLineFramework_sensorPos] at h0 h1
  have h0_sq : ‖vec2 (-1) 0 - x 0‖ ^ 2 = ‖vec2 (-1) 0 - vec2 0 0‖ ^ 2 := by rw [h0]
  have h1_sq : ‖vec2 1 0 - x 0‖ ^ 2 = ‖vec2 1 0 - vec2 0 0‖ ^ 2 := by rw [h1]
  rw [norm_sub_rev, norm_sub_vec2_sq_collinear, norm_vec2_sub_sq] at h0_sq h1_sq
  have hu : x 0 0 = 0 := by nlinarith
  have hv : x 0 1 = 0 := by nlinarith [sq_nonneg (x 0 1)]
  ext j k
  fin_cases j
  fin_cases k
  · simpa using hu
  · simpa using hv

/-- `collinearSensorOnLineFramework` is locally rigid. -/
theorem isLocallyRigid_collinearSensorOnLine :
    collinearSensorOnLineFramework.IsLocallyRigid :=
  isGloballyRigid_collinearSensorOnLine.isLocallyRigid

/-- All anchors of `collinearSensorOnLineFramework` are collinear. -/
theorem collinear_anchorPos_collinearSensorOnLine :
    Collinear ℝ (Set.range collinearSensorOnLineFramework.anchorPos) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨vec2 0 0, vec2 1 0, ?_⟩
  rintro p ⟨i, rfl⟩
  fin_cases i
  · exact ⟨-1, by ext k; fin_cases k <;> simp⟩
  · exact ⟨1, by ext k; fin_cases k <;> simp⟩
  · exact ⟨-2, by ext k; fin_cases k <;> simp⟩
  · exact ⟨2, by ext k; fin_cases k <;> simp⟩

/-- The four anchors of `collinearSensorOnLineFramework` are pairwise distinct. -/
theorem injective_anchorPos_collinearSensorOnLine :
    Function.Injective collinearSensorOnLineFramework.anchorPos := by
  intro i j hij
  have h0 : collinearSensorOnLineFramework.anchorPos i 0 =
      collinearSensorOnLineFramework.anchorPos j 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  fin_cases i <;> fin_cases j <;> simp at h0 <;> norm_num at h0 <;> rfl

/-- Helper: three planar points `(x₀, y₀), (x₁, y₁), (x₂, y₂)` with nonzero area determinant are
not collinear. -/
private lemma not_collinear_triple_of_det_ne_zero {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (hdet : (x₁ - x₀) * (y₂ - y₀) - (x₂ - x₀) * (y₁ - y₀) ≠ 0) :
    ¬ Collinear ℝ ({vec2 x₀ y₀, vec2 x₁ y₁, vec2 x₂ y₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  have hmem0 : vec2 x₀ y₀ ∈ ({vec2 x₀ y₀, vec2 x₁ y₁, vec2 x₂ y₂} :
      Set (EuclideanSpace ℝ (Fin 2))) := by simp
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hmem0).mp hcol
  obtain ⟨r₁, hr₁⟩ := hv (vec2 x₁ y₁) (by simp)
  obtain ⟨r₂, hr₂⟩ := hv (vec2 x₂ y₂) (by simp)
  have h10 : x₁ = r₁ * v 0 + x₀ := by
    simpa [vadd_eq_add] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hr₁
  have h11 : y₁ = r₁ * v 1 + y₀ := by
    simpa [vadd_eq_add] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hr₁
  have h20 : x₂ = r₂ * v 0 + x₀ := by
    simpa [vadd_eq_add] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hr₂
  have h21 : y₂ = r₂ * v 1 + y₀ := by
    simpa [vadd_eq_add] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hr₂
  apply hdet
  rw [h10, h11, h20, h21]
  ring

/-- For every `δ ≠ 0`, the perturbed anchors `collinearPerturbedAnchors δ` are not collinear. -/
theorem not_collinear_collinearPerturbedAnchors {δ : ℝ} (hδ : δ ≠ 0) :
    ¬ Collinear ℝ (Set.range (collinearPerturbedAnchors δ)) := by
  intro hcol
  have hsub : ({vec2 (-1) δ, vec2 1 (-δ), vec2 2 δ} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Set.range (collinearPerturbedAnchors δ) := by
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
  have h3 : Collinear ℝ ({vec2 (-1) δ, vec2 1 (-δ), vec2 2 δ} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hcol.subset hsub
  refine not_collinear_triple_of_det_ne_zero ?_ h3
  have hd : ((1 : ℝ) - (-1)) * (δ - δ) - (2 - (-1)) * (-δ - δ) = 6 * δ := by ring
  rw [hd]
  exact mul_ne_zero (by norm_num) hδ

/-- `collinearPerturbedAnchors δ` converges to `collinearSensorOnLineFramework.anchorPos` as
`δ → 0`. -/
theorem tendsto_collinearPerturbedAnchors :
    Filter.Tendsto collinearPerturbedAnchors (nhds 0)
      (nhds collinearSensorOnLineFramework.anchorPos) := by
  have hvec_cont : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
      Continuous (fun δ ↦ vec2 (f δ) (g δ)) := by
    intro f g hf hg
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
    fin_cases k
    · exact hf
    · exact hg
  have hcont : Continuous collinearPerturbedAnchors := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact hvec_cont continuous_const continuous_id
    · exact hvec_cont continuous_const continuous_neg
    · exact hvec_cont continuous_const continuous_neg
    · exact hvec_cont continuous_const continuous_id
  rw [← collinearPerturbedAnchors_at_zero]
  exact hcont.continuousAt.tendsto

/-- Antipodal-anchor `(2, 1)` pair identity:
`|‖a - x‖^2 - ‖a‖^2| + |‖(-a) - x‖^2 - ‖-a‖^2| = max (2 * ‖x‖^2) (4 * |inner ℝ a x|)`. -/
private lemma antipodal_pair_two_one (a x : EuclideanSpace ℝ (Fin 2)) :
    |‖a - x‖ ^ (2 : ℕ) - ‖a‖ ^ (2 : ℕ)| + |‖-a - x‖ ^ (2 : ℕ) - ‖-a‖ ^ (2 : ℕ)| =
      max (2 * ‖x‖ ^ (2 : ℕ)) (4 * |inner ℝ a x|) := by
  have h1 : ‖a - x‖ ^ (2 : ℕ) - ‖a‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) - 2 * inner ℝ a x := by
    rw [norm_sub_sq_real]
    ring
  have h2 : ‖-a - x‖ ^ (2 : ℕ) - ‖-a‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) + 2 * inner ℝ a x := by
    have heq : ‖-a - x‖ = ‖a + x‖ := by
      have hvec : -a - x = -(a + x) := by abel
      rw [hvec, norm_neg]
    rw [heq, norm_neg, norm_add_sq_real]
    ring
  rw [h1, h2]
  set A : ℝ := ‖x‖ ^ (2 : ℕ)
  set C : ℝ := inner ℝ a x
  have hA : 0 ≤ A := sq_nonneg ‖x‖
  rcases le_total 0 C with hC | hC
  · have hsum : 0 ≤ A + 2 * C := by linarith
    rw [abs_of_nonneg hsum, abs_of_nonneg hC]
    rcases le_total (2 * C) A with hCA | hAC
    · rw [abs_of_nonneg (by linarith : 0 ≤ A - 2 * C), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith : A - 2 * C ≤ 0), max_eq_right (by linarith)]
      ring
  · have hdiff : 0 ≤ A - 2 * C := by linarith
    rw [abs_of_nonneg hdiff, abs_of_nonpos hC]
    rcases le_total (-2 * C) A with hCA | hAC
    · rw [abs_of_nonneg (by linarith : 0 ≤ A + 2 * C), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith : A + 2 * C ≤ 0), max_eq_right (by linarith)]
      ring

/-- Antipodal-anchor `(2, 2)` pair identity:
`(‖a - x‖^2 - ‖a‖^2)^2 + (‖(-a) - x‖^2 - ‖-a‖^2)^2 = 2 * ‖x‖^4 + 8 * (inner ℝ a x)^2`. -/
private lemma antipodal_pair_two_two (a x : EuclideanSpace ℝ (Fin 2)) :
    |‖a - x‖ ^ (2 : ℝ) - ‖a‖ ^ (2 : ℝ)| ^ (2 : ℝ) +
        |‖-a - x‖ ^ (2 : ℝ) - ‖-a‖ ^ (2 : ℝ)| ^ (2 : ℝ) =
      2 * ‖x‖ ^ (4 : ℕ) + 8 * (inner ℝ a x) ^ (2 : ℕ) := by
  have hrpow : ∀ u : ℝ, |u| ^ (2 : ℝ) = u ^ (2 : ℕ) := fun u ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hnorm2 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ (2 : ℝ) = ‖v‖ ^ (2 : ℕ) := fun v ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow, hrpow, hnorm2, hnorm2, hnorm2, hnorm2]
  have h1 : ‖a - x‖ ^ (2 : ℕ) - ‖a‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) - 2 * inner ℝ a x := by
    rw [norm_sub_sq_real]
    ring
  have h2 : ‖-a - x‖ ^ (2 : ℕ) - ‖-a‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) + 2 * inner ℝ a x := by
    have heq : ‖-a - x‖ = ‖a + x‖ := by
      have hvec : -a - x = -(a + x) := by abel
      rw [hvec, norm_neg]
    rw [heq, norm_neg, norm_add_sq_real]
    ring
  rw [h1, h2]
  ring

private lemma neg_vec2 (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by
  ext k
  fin_cases k <;> simp

private lemma vec2_zero_zero : vec2 0 0 = 0 := by
  ext k
  fin_cases k <;> simp

private lemma loss_collinearPerturbed_sum (δ b c : ℝ) (y : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    ({ collinearSensorOnLineFramework with anchorPos := collinearPerturbedAnchors δ } :
      SnlFramework 1 4 2).loss b c y =
      (|‖vec2 (-1) δ - y 0‖ ^ b - ‖vec2 (-1) δ‖ ^ b| ^ c +
        |‖-vec2 (-1) δ - y 0‖ ^ b - ‖-vec2 (-1) δ‖ ^ b| ^ c) +
      (|‖vec2 (-2) (-δ) - y 0‖ ^ b - ‖vec2 (-2) (-δ)‖ ^ b| ^ c +
        |‖-vec2 (-2) (-δ) - y 0‖ ^ b - ‖-vec2 (-2) (-δ)‖ ^ b| ^ c) := by
  rw [SnlFramework.loss_def, SnlProblem.snlLoss_def]
  simp only [SnlFramework.toSnlProblem_graph, SnlFramework.toSnlProblem_anchorPos,
    SnlFramework.toSnlProblem_anchorDist, collinearSensorOnLineFramework_graph,
    collinearSensorOnLineFramework_sensorPos, sensorEdges_completeBipartite_one,
    anchorEdges_completeBipartite_one, Finset.sum_empty, zero_add]
  rw [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_one, Fin.sum_univ_one,
    Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [collinearPerturbedAnchors_zero_idx, collinearPerturbedAnchors_one_idx,
    collinearPerturbedAnchors_two_idx, collinearPerturbedAnchors_three_idx, vec2_zero_zero,
    sub_zero]
  have ha1 : vec2 1 (-δ) = -vec2 (-1) δ := by rw [neg_vec2]; norm_num
  have ha3 : vec2 2 δ = -vec2 (-2) (-δ) := by rw [neg_vec2]; norm_num
  rw [ha1, ha3, add_assoc (_ + _) _ _]

private lemma loss_collinearPerturbed_two_one (δ : ℝ) (y : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    ({ collinearSensorOnLineFramework with anchorPos := collinearPerturbedAnchors δ } :
      SnlFramework 1 4 2).loss 2 1 y =
      max (2 * ‖y 0‖ ^ (2 : ℕ)) (4 * |inner ℝ (vec2 (-1) δ) (y 0)|) +
      max (2 * ‖y 0‖ ^ (2 : ℕ)) (4 * |inner ℝ (vec2 (-2) (-δ)) (y 0)|) := by
  have hnorm2 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ (2 : ℝ) = ‖v‖ ^ (2 : ℕ) := fun v ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [loss_collinearPerturbed_sum]
  simp only [Real.rpow_one, hnorm2]
  rw [antipodal_pair_two_one, antipodal_pair_two_one]

private lemma loss_collinearPerturbed_two_two (δ : ℝ) (y : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    ({ collinearSensorOnLineFramework with anchorPos := collinearPerturbedAnchors δ } :
      SnlFramework 1 4 2).loss 2 2 y =
      4 * ‖y 0‖ ^ (4 : ℕ) + 8 * (inner ℝ (vec2 (-1) δ) (y 0)) ^ (2 : ℕ) +
        8 * (inner ℝ (vec2 (-2) (-δ)) (y 0)) ^ (2 : ℕ) := by
  rw [loss_collinearPerturbed_sum, antipodal_pair_two_two, antipodal_pair_two_two]
  ring

/-- General ray-contraction helper: if `f y` strictly decreases along `t • y` for every `t ∈ (0, 1)`
whenever `y ≠ 0`, then `0` is the only local minimizer of `f`. -/
private lemma eq_zero_of_isLocalMin_of_strict_ray {f : (Fin 1 → EuclideanSpace ℝ (Fin 2)) → ℝ}
    {y : Fin 1 → EuclideanSpace ℝ (Fin 2)} (hmin : IsLocalMin f y)
    (hstrict : y ≠ 0 → ∀ t : ℝ, 0 < t → t < 1 → f (t • y) < f y) :
    y = 0 := by
  by_contra hy
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hmin
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let t : ℝ := max (1 / 2) (1 - r / (2 * ‖y‖))
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
  have ht_lt_one : t < 1 := by
    have hstep : 0 < r / (2 * ‖y‖) := div_pos hr_pos (by positivity)
    exact max_lt (by norm_num) (by linarith)
  have ht_mem : t • y ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : t • y - y = (t - 1) • y := by rw [sub_smul, one_smul]
    have hle : 1 - r / (2 * ‖y‖) ≤ t := le_max_right _ _
    have h1t : 1 - t ≤ r / (2 * ‖y‖) := by linarith
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith : t - 1 < 0), neg_sub]
    calc
      (1 - t) * ‖y‖ ≤ (r / (2 * ‖y‖)) * ‖y‖ :=
        mul_le_mul_of_nonneg_right h1t hy_norm_pos.le
      _ = r / 2 := by field_simp [hy_norm_pos.ne']
      _ < r := half_lt_self hr_pos
  exact (hstrict hy t ht_pos ht_lt_one).not_ge (hball ht_mem)

/-- For every `δ : ℝ` and `(b, c) = (2, 1)`, the perturbed framework
`{ collinearSensorOnLineFramework with anchorPos := collinearPerturbedAnchors δ }` has
`fun _ ↦ vec2 0 0` as its unique local minimizer. -/
theorem unique_isLocalMin_collinearSensorOnLine_two_one (δ : ℝ)
    (y : Fin 1 → EuclideanSpace ℝ (Fin 2))
    (hy : IsLocalMin
      (({ collinearSensorOnLineFramework with anchorPos := collinearPerturbedAnchors δ } :
        SnlFramework 1 4 2).loss 2 1) y) :
    y = fun _ ↦ vec2 0 0 := by
  have hy0 : y = 0 := by
    refine eq_zero_of_isLocalMin_of_strict_ray hy fun hne t ht0 ht1 ↦ ?_
    rw [loss_collinearPerturbed_two_one, loss_collinearPerturbed_two_one]
    have hy0_ne : y 0 ≠ 0 := fun h0 ↦ hne (funext fun j ↦ by fin_cases j; exact h0)
    have hnorm_pos : 0 < ‖y 0‖ ^ (2 : ℕ) := sq_pos_of_pos (norm_pos_iff.mpr hy0_ne)
    have ht2_lt : t ^ (2 : ℕ) < 1 := by nlinarith
    have hblock : ∀ a : EuclideanSpace ℝ (Fin 2),
        max (2 * ‖(t • y) 0‖ ^ (2 : ℕ)) (4 * |inner ℝ a ((t • y) 0)|) <
          max (2 * ‖y 0‖ ^ (2 : ℕ)) (4 * |inner ℝ a (y 0)|) := by
      intro a
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow,
        inner_smul_right, abs_mul]
      have hleft : 2 * (t ^ (2 : ℕ) * ‖y 0‖ ^ (2 : ℕ)) < 2 * ‖y 0‖ ^ (2 : ℕ) := by nlinarith
      have h1 : 2 * (t ^ (2 : ℕ) * ‖y 0‖ ^ (2 : ℕ)) <
          max (2 * ‖y 0‖ ^ (2 : ℕ)) (4 * |inner ℝ a (y 0)|) :=
        hleft.trans_le (le_max_left _ _)
      have h2 : 4 * (t * |inner ℝ a (y 0)|) <
          max (2 * ‖y 0‖ ^ (2 : ℕ)) (4 * |inner ℝ a (y 0)|) := by
        rcases eq_or_lt_of_le (abs_nonneg (inner ℝ a (y 0))) with hzero | hpos
        · rw [← hzero, mul_zero, mul_zero]
          exact (by positivity : 0 < 2 * ‖y 0‖ ^ (2 : ℕ)).trans_le (le_max_left _ _)
        · have hright : 4 * (t * |inner ℝ a (y 0)|) < 4 * |inner ℝ a (y 0)| := by nlinarith
          exact hright.trans_le (le_max_right _ _)
      exact max_lt h1 h2
    exact add_lt_add (hblock (vec2 (-1) δ)) (hblock (vec2 (-2) (-δ)))
  rw [hy0]
  exact funext fun _ ↦ vec2_zero_zero.symm

/-- For every `δ : ℝ` and `(b, c) = (2, 2)`, the perturbed framework
`{ collinearSensorOnLineFramework with anchorPos := collinearPerturbedAnchors δ }` has
`fun _ ↦ vec2 0 0` as its unique local minimizer. -/
theorem unique_isLocalMin_collinearSensorOnLine_two_two (δ : ℝ)
    (y : Fin 1 → EuclideanSpace ℝ (Fin 2))
    (hy : IsLocalMin
      (({ collinearSensorOnLineFramework with anchorPos := collinearPerturbedAnchors δ } :
        SnlFramework 1 4 2).loss 2 2) y) :
    y = fun _ ↦ vec2 0 0 := by
  have hy0 : y = 0 := by
    refine eq_zero_of_isLocalMin_of_strict_ray hy fun hne t ht0 ht1 ↦ ?_
    rw [loss_collinearPerturbed_two_two, loss_collinearPerturbed_two_two]
    have hy0_ne : y 0 ≠ 0 := fun h0 ↦ hne (funext fun j ↦ by fin_cases j; exact h0)
    have hnorm_pos : 0 < ‖y 0‖ ^ (4 : ℕ) := pow_pos (norm_pos_iff.mpr hy0_ne) 4
    have ht2_le : t ^ (2 : ℕ) ≤ 1 := by nlinarith
    have ht4_lt : t ^ (4 : ℕ) < 1 := by
      have ht2_nonneg : 0 ≤ t ^ (2 : ℕ) := sq_nonneg t
      have ht2_lt : t ^ (2 : ℕ) < 1 := by nlinarith
      nlinarith
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow,
      inner_smul_right]
    have hterm1 : 4 * (t ^ (4 : ℕ) * ‖y 0‖ ^ (4 : ℕ)) < 4 * ‖y 0‖ ^ (4 : ℕ) := by nlinarith
    have hterm2 : 8 * (t ^ (2 : ℕ) * (inner ℝ (vec2 (-1) δ) (y 0)) ^ (2 : ℕ)) ≤
        8 * (inner ℝ (vec2 (-1) δ) (y 0)) ^ (2 : ℕ) := by
      nlinarith [sq_nonneg (inner ℝ (vec2 (-1) δ) (y 0))]
    have hterm3 : 8 * (t ^ (2 : ℕ) * (inner ℝ (vec2 (-2) (-δ)) (y 0)) ^ (2 : ℕ)) ≤
        8 * (inner ℝ (vec2 (-2) (-δ)) (y 0)) ^ (2 : ℕ) := by
      nlinarith [sq_nonneg (inner ℝ (vec2 (-2) (-δ)) (y 0))]
    linarith
  rw [hy0]
  exact funext fun _ ↦ vec2_zero_zero.symm

/-- Helper refuting `∃ ε > 0, ...` whenever every `collinearPerturbedAnchors δ` has a unique local
minimizer. -/
private lemma not_exists_two_isLocalMin_of_unique {b c : ℝ}
    (huniq : ∀ (δ : ℝ) (y : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      IsLocalMin
        (({ collinearSensorOnLineFramework with anchorPos := collinearPerturbedAnchors δ } :
          SnlFramework 1 4 2).loss b c) y → y = fun _ ↦ vec2 0 0) :
    ¬ ∃ ε > 0, ∀ a' : Fin 4 → EuclideanSpace ℝ (Fin 2),
      dist a' collinearSensorOnLineFramework.anchorPos < ε →
        ∃ y₁ y₂ : Fin 1 → EuclideanSpace ℝ (Fin 2), y₁ ≠ y₂ ∧
          IsLocalMin
            (({ collinearSensorOnLineFramework with anchorPos := a' } : SnlFramework 1 4 2).loss
              b c) y₁ ∧
          IsLocalMin
            (({ collinearSensorOnLineFramework with anchorPos := a' } : SnlFramework 1 4 2).loss
              b c) y₂ := by
  rintro ⟨ε, hε, hall⟩
  have hev : ∀ᶠ δ : ℝ in nhds 0,
      dist (collinearPerturbedAnchors δ) collinearSensorOnLineFramework.anchorPos < ε :=
    tendsto_collinearPerturbedAnchors.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hev
  have hδ_mem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos
  obtain ⟨y₁, y₂, hne, hmin₁, hmin₂⟩ := hall (collinearPerturbedAnchors (r / 2)) (hr_ball hδ_mem)
  exact hne ((huniq (r / 2) y₁ hmin₁).trans (huniq (r / 2) y₂ hmin₂).symm)

/-- Even for arbitrarily small non-collinear anchor perturbations (`δ ≠ 0`), the `(2, 1)` loss of
`collinearSensorOnLineFramework` fails to possess two distinct local minimizers. -/
theorem not_exists_two_isLocalMin_collinearSensorOnLine_two_one :
    ¬ ∃ ε > 0, ∀ a' : Fin 4 → EuclideanSpace ℝ (Fin 2),
      dist a' collinearSensorOnLineFramework.anchorPos < ε →
        ∃ y₁ y₂ : Fin 1 → EuclideanSpace ℝ (Fin 2), y₁ ≠ y₂ ∧
          IsLocalMin
            (({ collinearSensorOnLineFramework with anchorPos := a' } : SnlFramework 1 4 2).loss
              2 1) y₁ ∧
          IsLocalMin
            (({ collinearSensorOnLineFramework with anchorPos := a' } : SnlFramework 1 4 2).loss
              2 1) y₂ :=
  not_exists_two_isLocalMin_of_unique unique_isLocalMin_collinearSensorOnLine_two_one

/-- Even for arbitrarily small non-collinear anchor perturbations (`δ ≠ 0`), the `(2, 2)` loss of
`collinearSensorOnLineFramework` fails to possess two distinct local minimizers. -/
theorem not_exists_two_isLocalMin_collinearSensorOnLine_two_two :
    ¬ ∃ ε > 0, ∀ a' : Fin 4 → EuclideanSpace ℝ (Fin 2),
      dist a' collinearSensorOnLineFramework.anchorPos < ε →
        ∃ y₁ y₂ : Fin 1 → EuclideanSpace ℝ (Fin 2), y₁ ≠ y₂ ∧
          IsLocalMin
            (({ collinearSensorOnLineFramework with anchorPos := a' } : SnlFramework 1 4 2).loss
              2 2) y₁ ∧
          IsLocalMin
            (({ collinearSensorOnLineFramework with anchorPos := a' } : SnlFramework 1 4 2).loss
              2 2) y₂ :=
  not_exists_two_isLocalMin_of_unique unique_isLocalMin_collinearSensorOnLine_two_two

/-! ### Concrete intended-domain non-vacuity witness -/

/-- The 2-anchor, 1-sensor planar framework with complete sensor-anchor graph, collinear anchors
`(-1, 0), (1, 0)`, and off-line sensor `(0, 1)`. -/
noncomputable def twoAnchorCollinearOffLineFramework : SnlFramework 1 2 2 where
  graph := completeBipartiteGraph (Fin 1) (Fin 2)
  no_anchor_adj := isSensorAnchorGraph_iff.mpr (by simp)
  sensorPos := fun _ ↦ vec2 0 1
  anchorPos := ![vec2 (-1) 0, vec2 1 0]

@[simp]
theorem twoAnchorCollinearOffLineFramework_graph :
    twoAnchorCollinearOffLineFramework.graph = completeBipartiteGraph (Fin 1) (Fin 2) := rfl

@[simp]
theorem twoAnchorCollinearOffLineFramework_sensorPos (j : Fin 1) :
    twoAnchorCollinearOffLineFramework.sensorPos j = vec2 0 1 := rfl

@[simp]
theorem twoAnchorCollinearOffLineFramework_anchorPos_zero :
    twoAnchorCollinearOffLineFramework.anchorPos 0 = vec2 (-1) 0 := rfl

@[simp]
theorem twoAnchorCollinearOffLineFramework_anchorPos_one :
    twoAnchorCollinearOffLineFramework.anchorPos 1 = vec2 1 0 := rfl

/-- `twoAnchorCollinearOffLineFramework` is locally rigid (its two global solutions `(0, 1)` and
`(0, -1)` are separated in open balls of radius `1`). -/
theorem isLocallyRigid_twoAnchorCollinearOffLine :
    twoAnchorCollinearOffLineFramework.IsLocallyRigid := by
  rw [SnlFramework.isLocallyRigid_iff]
  refine ⟨Metric.ball twoAnchorCollinearOffLineFramework.sensorPos 1,
    Metric.ball_mem_nhds _ zero_lt_one, fun x hx hsol ↦ ?_⟩
  have hanc := (SnlProblem.isSnlSolution_def _ _).mp hsol |>.1
  have h0 := hanc (0, 0) (by simp)
  have h1 := hanc (1, 0) (by simp)
  simp only [SnlFramework.toSnlProblem_anchorPos, SnlFramework.toSnlProblem_anchorDist,
    twoAnchorCollinearOffLineFramework_anchorPos_zero,
    twoAnchorCollinearOffLineFramework_anchorPos_one,
    twoAnchorCollinearOffLineFramework_sensorPos] at h0 h1
  have h0_sq : ‖vec2 (-1) 0 - x 0‖ ^ 2 = ‖vec2 (-1) 0 - vec2 0 1‖ ^ 2 := by rw [h0]
  have h1_sq : ‖vec2 1 0 - x 0‖ ^ 2 = ‖vec2 1 0 - vec2 0 1‖ ^ 2 := by rw [h1]
  rw [norm_sub_rev, norm_sub_vec2_sq_collinear, norm_vec2_sub_sq] at h0_sq h1_sq
  have hu : x 0 0 = 0 := by nlinarith
  have hv_sq : (x 0 1) ^ 2 = 1 := by nlinarith
  rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_one] at hx
  have hx0 : dist (x 0) (vec2 0 1) < 1 := hx 0
  rw [dist_eq_norm] at hx0
  have hv_close : |x 0 1 - 1| < 1 := by
    have hcoord : ‖(x 0 - vec2 0 1) 1‖ ≤ ‖x 0 - vec2 0 1‖ := PiLp.norm_apply_le _ 1
    have hcoord' : |x 0 1 - 1| ≤ ‖x 0 - vec2 0 1‖ := by simpa using hcoord
    exact hcoord'.trans_lt hx0
  have hv_pos : 0 < x 0 1 := by linarith [(abs_lt.mp hv_close).1]
  have hv : x 0 1 = 1 := by nlinarith
  ext j k
  fin_cases j
  fin_cases k
  · simpa using hu
  · simpa using hv

/-- The anchors of `twoAnchorCollinearOffLineFramework` are collinear. -/
theorem collinear_anchorPos_twoAnchorCollinearOffLine :
    Collinear ℝ (Set.range twoAnchorCollinearOffLineFramework.anchorPos) := by
  have hpair : Set.range twoAnchorCollinearOffLineFramework.anchorPos =
      {vec2 (-1) 0, vec2 1 0} := by
    ext p
    simp only [Set.mem_range, Fin.exists_fin_two, twoAnchorCollinearOffLineFramework_anchorPos_zero,
      twoAnchorCollinearOffLineFramework_anchorPos_one, Set.mem_insert_iff,
      Set.mem_singleton_iff, eq_comm]
  rw [hpair]
  exact collinear_pair ℝ (vec2 (-1) 0) (vec2 1 0)

/-- The combined vertex set of `twoAnchorCollinearOffLineFramework` is not collinear. -/
theorem not_collinear_vertexPos_twoAnchorCollinearOffLine :
    ¬ Collinear ℝ (Set.range twoAnchorCollinearOffLineFramework.vertexPos) := by
  intro hcol
  have hsub : ({vec2 (-1) 0, vec2 1 0, vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Set.range twoAnchorCollinearOffLineFramework.vertexPos := by
    rintro p (rfl | rfl | rfl)
    · exact ⟨Sum.inr 0, rfl⟩
    · exact ⟨Sum.inr 1, rfl⟩
    · exact ⟨Sum.inl 0, rfl⟩
  refine not_collinear_triple_of_det_ne_zero (by norm_num) (hcol.subset hsub)

/-- Concrete instantiation of `exists_two_isLocalMin_of_collinear_anchors` on
`twoAnchorCollinearOffLineFramework`: for every `b > 0` and `c > 0`, every sufficiently small
perturbation of the two collinear anchors yields at least two distinct local minimizers. -/
theorem exists_two_isLocalMin_twoAnchorCollinearOffLine {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ ε > 0, ∀ a' : Fin 2 → EuclideanSpace ℝ (Fin 2),
      dist a' twoAnchorCollinearOffLineFramework.anchorPos < ε →
        ∃ y₁ y₂ : Fin 1 → EuclideanSpace ℝ (Fin 2), y₁ ≠ y₂ ∧
          IsLocalMin
            (({ twoAnchorCollinearOffLineFramework with anchorPos := a' } :
              SnlFramework 1 2 2).loss b c) y₁ ∧
          IsLocalMin
            (({ twoAnchorCollinearOffLineFramework with anchorPos := a' } :
              SnlFramework 1 2 2).loss b c) y₂ :=
  exists_two_isLocalMin_of_collinear_anchors twoAnchorCollinearOffLineFramework
    isLocallyRigid_twoAnchorCollinearOffLine collinear_anchorPos_twoAnchorCollinearOffLine
    not_collinear_vertexPos_twoAnchorCollinearOffLine hb hc

end Papers.arxiv_2308_02278
