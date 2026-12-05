module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.ConvexInequalities

/-!
# Small-Vertex Energy Maximizers (`n = 2, 3`) and Orthonormal Frame Embeddings

Formalization of the small-polygon energy maximizer classifications for `n = 2` and `n = 3`,
together with planar orthonormal frame affine isometries into `ℝ^d`, from Shiu-Yuen Cheng and
Zhongzi Wang, *Distributions of points on non-extensible closed curves in $\mathbb{R}^3$ realizing
maximum energies* (`arXiv:2306.10488`). All results are proved under standard Lean axioms.

## Main declarations

* Orthonormal frame affine isometries:
  - `Papers.«arxiv-2306.10488».frameAffineMap`,
    `Papers.«arxiv-2306.10488».frameAffineMap_apply`,
    `Papers.«arxiv-2306.10488».isometry_frameAffineMap`,
    `Papers.«arxiv-2306.10488».exists_unit_orth`.
* Small cases `n = 2` and `n = 3`:
  - `Papers.«arxiv-2306.10488».powerEnergyWithBot_two_le`,
    `Papers.«arxiv-2306.10488».powerEnergyWithBot_two_max_iff`,
    `Papers.«arxiv-2306.10488».powerEnergyWithBot_three_le`,
    `Papers.«arxiv-2306.10488».powerEnergyWithBot_three_max_iff`.

## Source correspondence

* Section 1.1 (`Cheng-Wang_4.tex`, lines 185–186): maximizers of `E^\alpha_2` and `E^\alpha_3`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Real RealInnerProductSpace

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Orthonormal Frame Isometries and Kernel Helpers -/

section Helpers

/-- Affine map from `ℝ²` to `ℝ^d` mapping an orthonormal frame `(u₀, u₁)` based at `a₀` to an
orthonormal frame `(e₀, e₁)` based at `p₀`. -/
noncomputable def frameAffineMap {d : ℕ}
    (a₀ u₀ u₁ : EuclideanSpace ℝ (Fin 2)) (p₀ e₀ e₁ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ ⟪v, u₀⟫ • e₀ + ⟪v, u₁⟫ • e₁
      map_add' := fun v w ↦ by simp only [inner_add_left, add_smul]; abel
      map_smul' := fun r v ↦ by
        simp only [inner_smul_left, starRingEnd_apply, star_trivial, RingHom.id_apply,
          smul_add, smul_smul] }
  { toFun := fun x ↦ p₀ + L (x - a₀)
    linear := L
    map_vadd' := fun p v ↦ by
      simp only [vadd_eq_add]
      rw [show v + p - a₀ = v + (p - a₀) by abel, map_add]
      abel }

/-- Explicit evaluation of `frameAffineMap`. -/
theorem frameAffineMap_apply {d : ℕ}
    (a₀ u₀ u₁ : EuclideanSpace ℝ (Fin 2)) (p₀ e₀ e₁ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin 2)) :
    frameAffineMap a₀ u₀ u₁ p₀ e₀ e₁ x = p₀ + (⟪x - a₀, u₀⟫ • e₀ + ⟪x - a₀, u₁⟫ • e₁) := by rfl

private lemma parseval_fin2 {u₀ u₁ : EuclideanSpace ℝ (Fin 2)}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (h01 : ⟪u₀, u₁⟫ = 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, u₀⟫ ^ 2 + ⟪v, u₁⟫ ^ 2 = ‖v‖ ^ 2 := by
  have hn0 : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu₀
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
  have hn1 : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu₁
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
  have hi01 : u₀ 0 * u₁ 0 + u₀ 1 * u₁ 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h01
    simpa [mul_comm] using h01
  have hdet : u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0 = 1 ∨ u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0 = -1 :=
    sq_eq_one_iff.mp (by nlinarith [hn0, hn1, hi01])
  have hinner : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := fun w ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  rw [hinner u₀, hinner u₁, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rcases hdet with hd | hd
  · have hsum : (u₁ 1 - u₀ 0) ^ 2 + (u₁ 0 + u₀ 1) ^ 2 = 0 := by nlinarith [hn0, hn1, hd]
    have h1 : u₁ 1 = u₀ 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (u₁ 1 - u₀ 0), sq_nonneg (u₁ 0 + u₀ 1)]))
    have h2 : u₁ 0 = -u₀ 1 := by
      have : (u₁ 0 + u₀ 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (u₁ 1 - u₀ 0), sq_nonneg (u₁ 0 + u₀ 1)]
      linarith [sq_eq_zero_iff.mp this]
    calc
      (v 0 * u₀ 0 + v 1 * u₀ 1) ^ 2 + (v 0 * u₁ 0 + v 1 * u₁ 1) ^ 2
          = (v 0 ^ 2 + v 1 ^ 2) * (u₀ 0 ^ 2 + u₀ 1 ^ 2) := by rw [h1, h2]; ring
      _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hn0, mul_one]
  · have hsum : (u₁ 1 + u₀ 0) ^ 2 + (u₁ 0 - u₀ 1) ^ 2 = 0 := by nlinarith [hn0, hn1, hd]
    have h1 : u₁ 1 = -u₀ 0 := by
      have : (u₁ 1 + u₀ 0) ^ 2 = 0 := by
        nlinarith [sq_nonneg (u₁ 1 + u₀ 0), sq_nonneg (u₁ 0 - u₀ 1)]
      linarith [sq_eq_zero_iff.mp this]
    have h2 : u₁ 0 = u₀ 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (u₁ 1 + u₀ 0), sq_nonneg (u₁ 0 - u₀ 1)]))
    calc
      (v 0 * u₀ 0 + v 1 * u₀ 1) ^ 2 + (v 0 * u₁ 0 + v 1 * u₁ 1) ^ 2
          = (v 0 ^ 2 + v 1 ^ 2) * (u₀ 0 ^ 2 + u₀ 1 ^ 2) := by rw [h1, h2]; ring
      _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hn0, mul_one]

/-- `frameAffineMap` is an isometry whenever both frames are orthonormal. -/
theorem isometry_frameAffineMap {d : ℕ}
    {a₀ u₀ u₁ : EuclideanSpace ℝ (Fin 2)} {p₀ e₀ e₁ : EuclideanSpace ℝ (Fin d)}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hu01 : ⟪u₀, u₁⟫ = 0)
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he01 : ⟪e₀, e₁⟫ = 0) :
    Isometry (frameAffineMap a₀ u₀ u₁ p₀ e₀ e₁) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsub : frameAffineMap a₀ u₀ u₁ p₀ e₀ e₁ x - frameAffineMap a₀ u₀ u₁ p₀ e₀ e₁ y =
      ⟪x - y, u₀⟫ • e₀ + ⟪x - y, u₁⟫ • e₁ := by
    simp only [frameAffineMap_apply]
    have h0 : ⟪x - a₀, u₀⟫ - ⟪y - a₀, u₀⟫ = ⟪x - y, u₀⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    have h1 : ⟪x - a₀, u₁⟫ - ⟪y - a₀, u₁⟫ = ⟪x - y, u₁⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [← h0, ← h1, sub_smul, sub_smul]; abel
  rw [hsub, norm_add_sq_real, norm_smul, norm_smul, he₀, he₁, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    he01, mul_zero, mul_zero, mul_zero, add_zero]
  exact parseval_fin2 hu₀ hu₁ hu01 (x - y)

/-- Existence of a unit vector orthogonal to a given vector `v` in `ℝ^d` (`2 ≤ d`). -/
theorem exists_unit_orth {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hbi : ∀ k : Fin d, ⟪v, b k⟫ = v k := fun k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Finset.sum_eq_single k (fun j _ hj ↦ by simp [b, EuclideanSpace.basisFun_apply, hj.symm])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp [b, EuclideanSpace.basisFun_apply]
  by_cases h0 : v i0 = 0 ∧ v i1 = 0
  · exact ⟨b i0, b.orthonormal.1 i0, by rw [hbi i0, h0.1]⟩
  · have hpos : 0 < v i0 ^ 2 + v i1 ^ 2 := by
      by_contra hle
      have hsq0 : v i0 ^ 2 + v i1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      exact h0 ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v i0), sq_nonneg (v i1)]),
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v i0), sq_nonneg (v i1)])⟩
    refine ⟨(Real.sqrt (v i0 ^ 2 + v i1 ^ 2))⁻¹ • ((-(v i1)) • b i0 + v i0 • b i1), ?_, ?_⟩
    · have hnorm : ‖(-(v i1)) • b i0 + v i0 • b i1‖ = Real.sqrt (v i0 ^ 2 + v i1 ^ 2) := by
        refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt hpos.le, norm_add_sq_real, norm_smul, norm_smul, b.orthonormal.1 i0,
          b.orthonormal.1 i1, inner_smul_left, inner_smul_right, b.orthonormal.2 h01]
        simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs, neg_sq]; ring
      rw [norm_smul, hnorm, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
    · rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, hbi i0, hbi i1]
      ring

private lemma evalIoiWithBot_powerKernel_le_of_le_one (α : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Polygon.evalIoiWithBot (powerKernel α) x ≤ (powerKernel α 1 : WithBot ℝ) ∧
      (Polygon.evalIoiWithBot (powerKernel α) x = (powerKernel α 1 : WithBot ℝ) ↔ x = 1) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rcases lt_or_ge 0 α with hα | hα
    · obtain ⟨hbdd, hinf⟩ := sInf_powerKernel_Ioi_of_pos hα
      rw [Polygon.evalIoiWithBot_of_nonpos_of_bddBelow _ le_rfl hbdd, hinf,
        powerKernel_pos α hα, Real.one_rpow]
      exact ⟨WithBot.coe_le_coe.mpr zero_le_one, by simp⟩
    · rw [Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow _ le_rfl
        (not_bddBelow_powerKernel_Ioi_of_nonpos hα)]
      exact ⟨bot_le, by simp⟩
  · rw [Polygon.evalIoiWithBot_of_pos _ hx_pos, WithBot.coe_le_coe, WithBot.coe_inj]
    exact ⟨(monotoneOn_powerKernel α) hx_pos zero_lt_one hx1,
      ⟨fun h ↦ (strictMonoOn_powerKernel α).injOn hx_pos zero_lt_one h, fun h ↦ by rw [h]⟩⟩

private lemma finRotate_iterate_val {n : ℕ} (k : ℕ) (i : Fin n) :
    ((finRotate n)^[k] i : ℕ) = (i.val + k) % n := by
  have h : (finRotate n)^[k] i = (finRotate n ^ k) i := by rw [Equiv.Perm.coe_pow]
  rw [h, Fin.coe_finRotate_pow]

private lemma rotate_iterate_apply {P : Type*} {n : ℕ} (s : ℕ) (poly : Polygon P n) (i : Fin n) :
    (Polygon.rotate^[s] poly) i = poly ((finRotate n)^[s] i) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Polygon.rotate_apply, ih, Function.iterate_succ_apply]

end Helpers

/-! ### Section 2: Small Cases `n = 2` and `n = 3` -/

section SmallCasesTwoThree

private lemma powerEnergyWithBot_two_eq {P : Type*} [PseudoMetricSpace P]
    (α : ℝ) (poly : Polygon P 2) :
    powerEnergyWithBot α poly =
      Polygon.evalIoiWithBot (powerKernel α) (dist (poly 0) (poly 1)) := by
  rw [powerEnergyWithBot_def, pairEnergyWithBot_def, Fin.sum_univ_two]
  have hI0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hI1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [hI0, hI1, Finset.sum_singleton, Finset.sum_empty, add_zero]

private lemma dist_two_eq_one_iff_isCongruentToDoubleArc
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 2} :
    dist (poly 0) (poly 1) = 1 ↔ IsCongruentToDoubleArc (m := 1) poly := by
  rw [isCongruentToDoubleArc_iff]
  constructor
  · intro hd
    set e₀ : EuclideanSpace ℝ (Fin 3) := poly 1 - poly 0
    have he₀ : ‖e₀‖ = 1 := by rw [← dist_eq_norm, dist_comm, hd]
    obtain ⟨e₁, he₁, he01⟩ := exists_unit_orth (by omega : 2 ≤ 3) e₀
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let τ := frameAffineMap 0 (b 0) (b 1) (poly 0) e₀ e₁
    have hτ : Isometry τ := isometry_frameAffineMap (b.orthonormal.1 0) (b.orthonormal.1 1)
      (b.orthonormal.2 (by decide)) he₀ he₁ he01
    have hb01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
    refine ⟨τ, 0, hτ, Polygon.ext fun i ↦ ?_⟩
    fin_cases i
    · simp [τ, frameAffineMap_apply, doubleStraightArc_apply]
    · simp only [Fin.mk_one, Fin.isValue]
      have h1 : doubleStraightArc 1 1 = (1 : ℝ) • b 0 := by
        simp [b, doubleStraightArc_apply]
      rw [Function.iterate_zero_apply, Polygon.map_apply, h1, frameAffineMap_apply]
      simp [hb01, e₀]
  · rintro ⟨τ, s, hτ, hrot⟩
    have hd_rot : dist ((Polygon.rotate^[s] poly) 0) ((Polygon.rotate^[s] poly) 1) = 1 := by
      have h0 := congrArg (fun p : Polygon _ 2 ↦ p 0) hrot
      have h1 := congrArg (fun p : Polygon _ 2 ↦ p 1) hrot
      rw [h0, h1, Polygon.map_apply, Polygon.map_apply, hτ.dist_eq]
      have hedge := edgeLength_doubleStraightArc (m := 1) le_rfl 0
      rwa [Polygon.edgeLength_def, show finRotate 2 0 = 1 by decide] at hedge
    rw [rotate_iterate_apply, rotate_iterate_apply] at hd_rot
    rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
    · have hi0 : (finRotate 2)^[2 * k] 0 = 0 := Fin.ext (by rw [finRotate_iterate_val]; omega)
      have hi1 : (finRotate 2)^[2 * k] 1 = 1 := Fin.ext (by rw [finRotate_iterate_val]; omega)
      rwa [hi0, hi1] at hd_rot
    · have hi0 : (finRotate 2)^[2 * k + 1] 0 = 1 :=
        Fin.ext (by rw [finRotate_iterate_val]; omega)
      have hi1 : (finRotate 2)^[2 * k + 1] 1 = 0 :=
        Fin.ext (by rw [finRotate_iterate_val]; omega)
      rw [hi0, hi1, dist_comm] at hd_rot; exact hd_rot

/-- For `n = 2` and any `α : ℝ`, every `2`-gon in `ℝ³` with unit-bounded edges has power energy at
most that of the double straight arc `doubleStraightArcSpace 1`. -/
theorem powerEnergyWithBot_two_le (α : ℝ) {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 2}
    (h : IsUnitBoundedEdges poly) :
    powerEnergyWithBot α poly ≤ powerEnergyWithBot α (doubleStraightArcSpace 1) := by
  have hd_le : dist (poly 0) (poly 1) ≤ 1 := by
    have hi := isUnitBoundedEdges_iff.mp h 0
    rwa [Polygon.edgeLength_def, show finRotate 2 0 = 1 by decide] at hi
  have hd_arc : dist (doubleStraightArcSpace 1 0) (doubleStraightArcSpace 1 1) = 1 := by
    have hi := edgeLength_doubleStraightArcSpace (m := 1) le_rfl 0
    rwa [Polygon.edgeLength_def, show finRotate 2 0 = 1 by decide] at hi
  rw [powerEnergyWithBot_two_eq, powerEnergyWithBot_two_eq, hd_arc,
    Polygon.evalIoiWithBot_of_pos _ zero_lt_one]
  exact (evalIoiWithBot_powerKernel_le_of_le_one α dist_nonneg hd_le).1

/-- For `n = 2` and any `α : ℝ`, a `2`-gon in `ℝ³` with unit-bounded edges attains the maximum
power energy if and only if it is congruent to the double straight arc. -/
theorem powerEnergyWithBot_two_max_iff (α : ℝ) {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 2}
    (h : IsUnitBoundedEdges poly) :
    powerEnergyWithBot α poly = powerEnergyWithBot α (doubleStraightArcSpace 1) ↔
      IsCongruentToDoubleArc (m := 1) poly := by
  have hd_le : dist (poly 0) (poly 1) ≤ 1 := by
    have hi := isUnitBoundedEdges_iff.mp h 0
    rwa [Polygon.edgeLength_def, show finRotate 2 0 = 1 by decide] at hi
  have hd_arc : dist (doubleStraightArcSpace 1 0) (doubleStraightArcSpace 1 1) = 1 := by
    have hi := edgeLength_doubleStraightArcSpace (m := 1) le_rfl 0
    rwa [Polygon.edgeLength_def, show finRotate 2 0 = 1 by decide] at hi
  rw [powerEnergyWithBot_two_eq, powerEnergyWithBot_two_eq, hd_arc,
    Polygon.evalIoiWithBot_of_pos _ zero_lt_one,
    (evalIoiWithBot_powerKernel_le_of_le_one α dist_nonneg hd_le).2,
    dist_two_eq_one_iff_isCongruentToDoubleArc]

private lemma powerEnergyWithBot_three_eq {P : Type*} [PseudoMetricSpace P]
    (α : ℝ) (poly : Polygon P 3) :
    powerEnergyWithBot α poly =
      Polygon.evalIoiWithBot (powerKernel α) (dist (poly 0) (poly 1)) +
        Polygon.evalIoiWithBot (powerKernel α) (dist (poly 0) (poly 2)) +
        Polygon.evalIoiWithBot (powerKernel α) (dist (poly 1) (poly 2)) := by
  rw [powerEnergyWithBot_def, pairEnergyWithBot_def, Fin.sum_univ_three]
  have hI0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have hI1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have hI2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [hI0, hI1, hI2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty, add_zero]

private lemma withBot_add3_eq_iff {a b c : WithBot ℝ} {r : ℝ}
    (ha : a ≤ (r : WithBot ℝ)) (hb : b ≤ (r : WithBot ℝ)) (hc : c ≤ (r : WithBot ℝ)) :
    a + b + c = (r : WithBot ℝ) + (r : WithBot ℝ) + (r : WithBot ℝ) ↔
      a = (r : WithBot ℝ) ∧ b = (r : WithBot ℝ) ∧ c = (r : WithBot ℝ) := by
  constructor
  · intro heq
    cases a with
    | bot => simp [← WithBot.coe_add] at heq
    | coe u =>
      cases b with
      | bot => simp [← WithBot.coe_add] at heq
      | coe v =>
        cases c with
        | bot => simp [← WithBot.coe_add] at heq
        | coe w =>
          rw [WithBot.coe_le_coe] at ha hb hc
          rw [← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,
            WithBot.coe_inj] at heq
          exact ⟨WithBot.coe_inj.mpr (by linarith), WithBot.coe_inj.mpr (by linarith),
            WithBot.coe_inj.mpr (by linarith)⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma unit_triangle_frame {d : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin d)) 3}
    (h01 : dist (poly 0) (poly 1) = 1) (h12 : dist (poly 1) (poly 2) = 1)
    (h02 : dist (poly 0) (poly 2) = 1) :
    let e₀ := poly 1 - poly 0
    let e₁ := (2 / Real.sqrt 3) • ((poly 2 - poly 0) - (1 / 2 : ℝ) • e₀)
    ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫ = 0 ∧
      poly 2 - poly 0 = (1 / 2 : ℝ) • e₀ + (Real.sqrt 3 / 2) • e₁ := by
  intro e₀ e₁
  have he₀ : ‖e₀‖ = 1 := by rw [← dist_eq_norm, dist_comm, h01]
  have hv₂ : ‖poly 2 - poly 0‖ = 1 := by rw [← dist_eq_norm, dist_comm, h02]
  have hv₁₂ : ‖(poly 2 - poly 0) - e₀‖ = 1 := by
    rw [show (poly 2 - poly 0) - e₀ = poly 2 - poly 1 by simp only [e₀]; abel,
      ← dist_eq_norm, dist_comm, h12]
  have hin : ⟪e₀, poly 2 - poly 0⟫ = 1 / 2 := by
    have hsq : ‖(poly 2 - poly 0) - e₀‖ ^ 2 = 1 := by rw [hv₁₂, one_pow]
    rw [norm_sub_sq_real, hv₂, he₀, real_inner_comm] at hsq; linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have he₁ : ‖e₁‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos (Real.sqrt_pos.mpr (by norm_num))),
      mul_pow, div_pow, hsq3, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), inner_smul_right, real_inner_comm, hin, hv₂, he₀]
    norm_num
  have he01 : ⟪e₀, e₁⟫ = 0 := by
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀, hin]
    ring
  refine ⟨he₀, he₁, he01, ?_⟩
  simp only [e₁, smul_smul]
  rw [show Real.sqrt 3 / 2 * (2 / Real.sqrt 3) = 1 by field_simp [hrt3], one_smul]; abel

private lemma dist_three_eq_one_iff_isCongruentToRegular
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 3} :
    (dist (poly 0) (poly 1) = 1 ∧ dist (poly 0) (poly 2) = 1 ∧ dist (poly 1) (poly 2) = 1) ↔
      IsCongruentToRegular poly := by
  rw [isCongruentToRegular_iff]
  let q := Polygon.unitRegular 3 0 0
  have hq01 : dist (q 0) (q 1) = 1 := by
    simpa [q, Polygon.edgeLength_def] using Polygon.edgeLength_unitRegular (by omega : 2 ≤ 3) 0 0 0
  have hq12 : dist (q 1) (q 2) = 1 := by
    simpa [q, Polygon.edgeLength_def] using Polygon.edgeLength_unitRegular (by omega : 2 ≤ 3) 0 0 1
  have hq02 : dist (q 0) (q 2) = 1 := by
    rw [dist_comm]
    simpa [q, Polygon.edgeLength_def] using Polygon.edgeLength_unitRegular (by omega : 2 ≤ 3) 0 0 2
  constructor
  · rintro ⟨h01, h02, h12⟩
    obtain ⟨hu₀, hu₁, hu01, hq2⟩ := unit_triangle_frame hq01 hq12 hq02
    obtain ⟨he₀, he₁, he01, hp2⟩ := unit_triangle_frame h01 h12 h02
    set u₀ := q 1 - q 0
    set u₁ := (2 / Real.sqrt 3) • ((q 2 - q 0) - (1 / 2 : ℝ) • u₀)
    set e₀ := poly 1 - poly 0
    set e₁ := (2 / Real.sqrt 3) • ((poly 2 - poly 0) - (1 / 2 : ℝ) • e₀)
    have hq2' : q 2 - q 0 = (1 / 2 : ℝ) • u₀ + (Real.sqrt 3 / 2) • u₁ := hq2
    have hp2' : poly 2 - poly 0 = (1 / 2 : ℝ) • e₀ + (Real.sqrt 3 / 2) • e₁ := hp2
    let τ := frameAffineMap (q 0) u₀ u₁ (poly 0) e₀ e₁
    have hu00 : ⟪u₀, u₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
    have hu11 : ⟪u₁, u₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
    have hu10 : ⟪u₁, u₀⟫ = 0 := by rw [real_inner_comm]; exact hu01
    have h_in : ∀ w : EuclideanSpace ℝ (Fin 2),
        ⟪q 2 - q 0, w⟫ = (1 / 2 : ℝ) * ⟪u₀, w⟫ + (Real.sqrt 3 / 2) * ⟪u₁, w⟫ := fun w ↦ by
      rw [hq2', inner_add_left, inner_smul_left, inner_smul_left]
      simp only [starRingEnd_apply, star_trivial]
    have hq2_u0 : ⟪q 2 - q 0, u₀⟫ = 1 / 2 := by rw [h_in, hu00, hu10]; ring
    have hq2_u1 : ⟪q 2 - q 0, u₁⟫ = Real.sqrt 3 / 2 := by rw [h_in, hu01, hu11]; ring
    refine ⟨τ, isometry_frameAffineMap hu₀ hu₁ hu01 he₀ he₁ he01, Polygon.ext fun i ↦ ?_⟩
    fin_cases i
    · simp [τ, q, frameAffineMap_apply]
    · simp only [Fin.mk_one, Fin.isValue, Polygon.map_apply]
      rw [frameAffineMap_apply, show q 1 - q 0 = u₀ from rfl, hu00, hu01, one_smul, zero_smul,
        add_zero]; simp only [e₀]; abel
    · simp only [Fin.reduceFinMk, Fin.isValue, Polygon.map_apply]
      rw [frameAffineMap_apply, hq2_u0, hq2_u1, ← hp2']; abel
  · rintro ⟨τ, hτ, rfl⟩
    simp only [Polygon.map_apply, hτ.dist_eq]
    exact ⟨hq01, hq02, hq12⟩

private lemma powerEnergyWithBot_unitRegularSpace_three (α : ℝ) :
    powerEnergyWithBot α (unitRegularSpace 3) =
      (powerKernel α 1 : WithBot ℝ) + (powerKernel α 1 : WithBot ℝ) +
        (powerKernel α 1 : WithBot ℝ) := by
  have hr01 : dist (unitRegularSpace 3 0) (unitRegularSpace 3 1) = 1 := by
    simpa [Polygon.edgeLength_def] using edgeLength_unitRegularSpace (by omega : 2 ≤ 3) 0
  have hr12 : dist (unitRegularSpace 3 1) (unitRegularSpace 3 2) = 1 := by
    simpa [Polygon.edgeLength_def] using edgeLength_unitRegularSpace (by omega : 2 ≤ 3) 1
  have hr02 : dist (unitRegularSpace 3 0) (unitRegularSpace 3 2) = 1 := by
    rw [dist_comm]
    simpa [Polygon.edgeLength_def] using edgeLength_unitRegularSpace (by omega : 2 ≤ 3) 2
  rw [powerEnergyWithBot_three_eq, hr01, hr02, hr12, Polygon.evalIoiWithBot_of_pos _ zero_lt_one]

/-- For `n = 3` and any `α : ℝ`, every `3`-gon in `ℝ³` with unit-bounded edges has power energy at
most that of the unit equilateral triangle `unitRegularSpace 3`. -/
theorem powerEnergyWithBot_three_le (α : ℝ) {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 3}
    (h : IsUnitBoundedEdges poly) :
    powerEnergyWithBot α poly ≤ powerEnergyWithBot α (unitRegularSpace 3) := by
  have h01 : dist (poly 0) (poly 1) ≤ 1 := by
    simpa [Polygon.edgeLength_def] using isUnitBoundedEdges_iff.mp h 0
  have h12 : dist (poly 1) (poly 2) ≤ 1 := by
    simpa [Polygon.edgeLength_def] using isUnitBoundedEdges_iff.mp h 1
  have h02 : dist (poly 0) (poly 2) ≤ 1 := by
    rw [dist_comm]; simpa [Polygon.edgeLength_def] using isUnitBoundedEdges_iff.mp h 2
  rw [powerEnergyWithBot_three_eq, powerEnergyWithBot_unitRegularSpace_three]
  exact add_le_add
    (add_le_add (evalIoiWithBot_powerKernel_le_of_le_one α dist_nonneg h01).1
      (evalIoiWithBot_powerKernel_le_of_le_one α dist_nonneg h02).1)
    (evalIoiWithBot_powerKernel_le_of_le_one α dist_nonneg h12).1

/-- For `n = 3` and any `α : ℝ`, a `3`-gon in `ℝ³` with unit-bounded edges attains the maximum
power energy if and only if it is congruent to the unit equilateral triangle. -/
theorem powerEnergyWithBot_three_max_iff (α : ℝ) {poly : Polygon (EuclideanSpace ℝ (Fin 3)) 3}
    (h : IsUnitBoundedEdges poly) :
    powerEnergyWithBot α poly = powerEnergyWithBot α (unitRegularSpace 3) ↔
      IsCongruentToRegular poly := by
  have h01 : dist (poly 0) (poly 1) ≤ 1 := by
    simpa [Polygon.edgeLength_def] using isUnitBoundedEdges_iff.mp h 0
  have h12 : dist (poly 1) (poly 2) ≤ 1 := by
    simpa [Polygon.edgeLength_def] using isUnitBoundedEdges_iff.mp h 1
  have h02 : dist (poly 0) (poly 2) ≤ 1 := by
    rw [dist_comm]; simpa [Polygon.edgeLength_def] using isUnitBoundedEdges_iff.mp h 2
  rw [powerEnergyWithBot_three_eq, powerEnergyWithBot_unitRegularSpace_three,
    withBot_add3_eq_iff (evalIoiWithBot_powerKernel_le_of_le_one α dist_nonneg h01).1
      (evalIoiWithBot_powerKernel_le_of_le_one α dist_nonneg h02).1
      (evalIoiWithBot_powerKernel_le_of_le_one α dist_nonneg h12).1,
    (evalIoiWithBot_powerKernel_le_of_le_one α dist_nonneg h01).2,
    (evalIoiWithBot_powerKernel_le_of_le_one α dist_nonneg h02).2,
    (evalIoiWithBot_powerKernel_le_of_le_one α dist_nonneg h12).2,
    dist_three_eq_one_iff_isCongruentToRegular]

end SmallCasesTwoThree

end Papers.arxiv_2306_10488
