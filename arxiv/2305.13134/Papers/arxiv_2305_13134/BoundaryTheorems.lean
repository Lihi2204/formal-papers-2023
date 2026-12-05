module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "The Minimizer of the Sum of Two Strongly Convex Functions", arXiv:2305.13134 (v1),
   https://arxiv.org/abs/2305.13134, DOI: https://doi.org/10.1080/02331934.2024.2402923.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13134.Defs
public import Papers.arxiv_2305_13134.Basic
public import Papers.arxiv_2305_13134.OuterLemmas
public import Papers.arxiv_2305_13134.OuterBoundaryLemmas
public import Papers.arxiv_2305_13134.QuadraticInner

/-!
# Boundary Characterizations of the Outer, Inner, and Potential Solution Regions

Formalizes Theorem 4.10 (`thm: up BD`), Theorem 5.4 (`thm: down BD`), Proposition 6.1
(`prop: M inclusion`), Theorem 6.2 (`thm: boundary M`), and Equation (36) (`eqn: final M`) of
`arXiv:2305.13134v1` (Kuwaranancharoen and Sundaram, *The Minimizer of the Sum of Two Strongly
Convex Functions*), together with disjointness lemmas for all boundary/interior decompositions and
concrete intended-domain non-vacuity witnesses matching Figures 1, 3, and 5.

## Main declarations

* Disjointness: `boundary_parts_disjoint_part1`, `boundary_parts_disjoint_part2`,
  `boundary_parts_disjoint_part3`, `interior_parts_disjoint_part2`,
  `interior_parts_disjoint_part3`.
* Theorem 4.10 (`thm: up BD`): `outerApprox_boundary_part1`, `outerApprox_boundary_part2`,
  `outerApprox_boundary_part3`, `outerApprox_eq_singleton_part4`, `outerApprox_eq_empty_part5`.
* Theorem 5.4 (`thm: down BD`): `innerApprox_boundary_part1`, `innerApprox_boundary_part2`,
  `innerApprox_boundary_part3`, `innerApprox_eq_singleton_part4`, `innerApprox_eq_empty_part5`.
* Proposition 6.1 (`prop: M inclusion`): `innerApprox_subset_solutionRegion_subset_outerApprox`.
* Theorem 6.2 (`thm: boundary M`): `interior_and_closure_solutionRegion_eq`,
  `frontier_solutionRegion_eq`.
* Equation (36) (`eqn: final M`): `solutionRegion_boundary_part1`,
  `solutionRegion_boundary_part2`, `solutionRegion_boundary_part3`,
  `solutionRegion_eq_singleton_part4`, `solutionRegion_eq_empty_part5`.
* Non-vacuity witness: `nonvacuity_figure_regimes`.

## Source correspondence

* `contents/sec-outer.tex`: Theorem 4.10 (`thm: up BD`).
* `contents/sec-inner.tex`, `contents/supp-inner.tex`:
  Theorem 5.4 (`thm: down BD`).
* `contents/sec-solution.tex`: Proposition 6.1, Theorem 6.2,
  Equation (36).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2305_13134

open Set Metric Filter Topology InnerProductGeometry
open scoped InnerProductSpace

section PrivateHelpers

private lemma frontier_and_interior_inter_eq_of_inter_eq {X : Type*} [TopologicalSpace X]
    {U S T : Set X} (hU : IsOpen U) (h : S ∩ U = T ∩ U) :
    frontier S ∩ U = frontier T ∩ U ∧ interior S ∩ U = interior T ∩ U := by
  have hint : interior S ∩ U = interior T ∩ U := by
    rw [← hU.interior_eq, ← interior_inter, h, interior_inter, hU.interior_eq]
  have hcl : closure S ∩ U = closure T ∩ U := by
    have aux : ∀ A : Set X, closure A ∩ U = closure (A ∩ U) ∩ U := fun A ↦
      Subset.antisymm (fun _ ⟨hx, hxU⟩ ↦ ⟨hU.closure_inter ⟨hx, hxU⟩, hxU⟩)
        (inter_subset_inter_left U (closure_mono inter_subset_left))
    rw [aux S, aux T, h]
  have hfr : ∀ A : Set X, frontier A ∩ U = (closure A ∩ U) \ (interior A ∩ U) := fun A ↦ by
    ext x; simp only [frontier, mem_inter_iff, Set.mem_sdiff]; tauto
  exact ⟨by rw [hfr S, hfr T, hcl, hint], hint⟩

private lemma nontrivial_euclideanSpace (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨0, unitVecE1 n, fun h ↦ by
    have h1 := norm_unitVecE1 n; rw [← h, norm_zero] at h1; norm_num at h1⟩⟩

private lemma isClosed_halfSpacePlus {n : ℕ} [NeZero n] (c : ℝ) :
    IsClosed (halfSpacePlus (n := n) c) :=
  isClosed_le continuous_const (PiLp.continuous_apply 2 _ (0 : Fin n))

private lemma isClosed_halfSpaceMinus {n : ℕ} [NeZero n] (c : ℝ) :
    IsClosed (halfSpaceMinus (n := n) c) :=
  isClosed_le (PiLp.continuous_apply 2 _ (0 : Fin n)) continuous_const

private lemma isOpen_strictAngleSet_inter_balls {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) :
    IsOpen (strictAngleSet (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∩
      (Metric.ball (canonicalX1 r) (L / σ₁) ∩ Metric.ball (canonicalX2 r) (L / σ₂))) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (Metric.ball (canonicalX1 r) (L / σ₁) ∩ Metric.ball (canonicalX2 r) (L / σ₂)) \
      {canonicalX1 r, canonicalX2 r}
  have hU_open : IsOpen U :=
    (isOpen_ball.inter isOpen_ball).sdiff (isClosed_singleton.union isClosed_singleton)
  have hU_sub : U ⊆ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
    fun _ ⟨⟨hb1, hb2⟩, hne⟩ ↦ ⟨⟨ball_subset_closedBall hb1, ball_subset_closedBall hb2⟩, hne⟩
  have hEq : strictAngleSet (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∩
      (Metric.ball (canonicalX1 r) (L / σ₁) ∩ Metric.ball (canonicalX2 r) (L / σ₂)) =
      U ∩ varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ⁻¹' Set.Ioi 0 := by
    ext x
    simp only [mem_inter_iff, mem_strictAngleSet_iff, mem_validDomain_iff, U, Set.mem_sdiff,
      mem_insert_iff, mem_singleton_iff, not_or, mem_preimage, mem_Ioi, varphiGap_def, sub_pos]
    exact ⟨fun ⟨⟨⟨_, hne⟩, hlt⟩, hb⟩ ↦ ⟨⟨hb, hne⟩, hlt⟩, fun ⟨⟨hb, hne⟩, hlt⟩ ↦
      ⟨⟨⟨⟨ball_subset_closedBall hb.1, ball_subset_closedBall hb.2⟩, hne⟩, hlt⟩, hb⟩⟩
  rw [hEq, isOpen_iff_mem_nhds]; intro x ⟨hxU, hxpos⟩
  exact Filter.inter_mem (hU_open.mem_nhds hxU)
    ((((continuousOn_varphiGap (canonicalX1_ne_canonicalX2 hr) σ₁ σ₂ L).mono hU_sub).continuousAt
      (hU_open.mem_nhds hxU)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hxpos))

private lemma not_mem_closure_outerApprox_of_varphiGap_neg {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)}
    (hxV : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)
    (hneg : varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x < 0) :
    x ∉ closure (outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) := by
  rcases mem_nhdsWithin.mp ((continuousOn_varphiGap (canonicalX1_ne_canonicalX2 hr) σ₁ σ₂ L x hxV)
    |>.preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hneg)) with ⟨U, hUopen, hxU, hUsub⟩
  rw [_root_.mem_closure_iff]; push Not
  refine ⟨U, hUopen, hxU, eq_empty_iff_forall_notMem.mpr fun y ⟨hyU, hyM⟩ ↦ ?_⟩
  have hy_neg : varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L y < 0 := hUsub ⟨hyU, hyM.1⟩
  rw [varphiGap_def] at hy_neg; linarith [hyM.2]

private lemma not_mem_closure_outerApprox_of_not_mem_closedBalls {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ Metric.closedBall (canonicalX1 r) (L / σ₁) ∩
      Metric.closedBall (canonicalX2 r) (L / σ₂)) :
    x ∉ closure (outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) :=
  fun hcl ↦ hx (closure_minimal
    (fun _ (hy : _ ∈ outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) ↦
      (mem_validDomain_iff.mp hy.1).1)
    (isClosed_closedBall.inter isClosed_closedBall) hcl)

private lemma innerApprox_eq_strictAngleSet_of_lt {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L =
      strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  ext x; simp only [mem_innerApprox_iff, mem_tangentSet_iff, or_iff_left_iff_imp]
  rintro ⟨hd, -, -⟩; rw [norm_canonicalX2_sub_canonicalX1 hr] at hd; linarith

private lemma neg_sub_x1 {n : ℕ} [NeZero n] (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    -x - canonicalX1 r = -(x - canonicalX2 r) := by
  rw [canonicalX1_def, canonicalX2_def, neg_smul]; abel

private lemma neg_sub_x2 {n : ℕ} [NeZero n] (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    -x - canonicalX2 r = -(x - canonicalX1 r) := by
  rw [canonicalX1_def, canonicalX2_def, neg_smul]; abel

private lemma validDomain_neg_iff'' {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    -x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₂ σ₁ L ↔
      x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  simp only [mem_validDomain_iff, mem_closedBall, dist_eq_norm, neg_sub_x1, neg_sub_x2, norm_neg]
  have h1 : -x ≠ canonicalX1 r ↔ x ≠ canonicalX2 r := by
    rw [ne_eq, ← neg_inj, neg_neg, canonicalX1_def, canonicalX2_def, neg_smul, neg_neg]
  have h2 : -x ≠ canonicalX2 r ↔ x ≠ canonicalX1 r := by
    rw [ne_eq, ← neg_inj, neg_neg, canonicalX1_def, canonicalX2_def, neg_smul]
  rw [h1, h2]; tauto

private lemma varphiGap_neg'' {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    varphiGap (canonicalX1 r) (canonicalX2 r) σ₂ σ₁ L (-x) =
      varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x := by
  simp only [varphiGap_def, phiTilde_def, psiAngle_def, alphaAngle_def, neg_sub_x1, neg_sub_x2,
    norm_neg, angle_neg_left]; ring

private lemma varphiGap_pos_of_tailVec_zero {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)} (hx1 : x ≠ canonicalX1 r) (hx2 : x ≠ canonicalX2 r)
    (hxB1 : x ∈ Metric.ball (canonicalX1 r) (L / σ₁))
    (hxB2 : x ∈ Metric.ball (canonicalX2 r) (L / σ₂))
    (ht : tailVec x = 0) (hlo : -r < x 0) (hhi : x 0 < r) :
    0 < varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x := by
  have htn : ‖tailVec x‖ = 0 := by rw [ht, norm_zero]
  have hd1 : ‖x - canonicalX1 r‖ = x 0 + r := by
    nlinarith [norm_sub_canonicalX1_sq r x, norm_nonneg (x - canonicalX1 r)]
  have hd2 : ‖x - canonicalX2 r‖ = r - x 0 := by
    nlinarith [norm_sub_canonicalX2_sq r x, norm_nonneg (x - canonicalX2 r)]
  have hpsi : psiAngle (canonicalX1 r) (canonicalX2 r) x = 0 :=
    Real.injOn_cos (psiAngle_mem_Icc (canonicalX1_ne_canonicalX2 hr) hx1 hx2)
      ⟨le_rfl, Real.pi_pos.le⟩ (by
        rw [cos_psiAngle_canonical hr hx1 hx2, norm_sq_eq_first_sq_add_tailVec_sq, htn, hd1, hd2,
          Real.cos_zero]
        have h1 : x 0 + r ≠ 0 := by linarith
        have h2 : r - x 0 ≠ 0 := by linarith
        field_simp [h1, h2]; ring)
  have h1 : σ₁ / L * (L / σ₁) = 1 := by field_simp [hσ₁.ne', hL.ne']
  have h2 : σ₂ / L * (L / σ₂) = 1 := by field_simp [hσ₂.ne', hL.ne']
  have hφ1 : 0 < phiTilde (canonicalX1 r) σ₁ L x := by
    rw [phiTilde_def, Real.arccos_pos]
    exact h1 ▸ mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_eq_norm] using hxB1)
      (div_pos hσ₁ hL)
  have hφ2 : 0 < phiTilde (canonicalX2 r) σ₂ L x := by
    rw [phiTilde_def, Real.arccos_pos]
    exact h2 ▸ mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_eq_norm] using hxB2)
      (div_pos hσ₂ hL)
  rw [varphiGap_def, hpsi]; linarith

private lemma mem_strictAngleSet_inter_balls_of_eq_lambda1 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂))
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lambda1 r σ₁ σ₂ L)
    (ht : ‖tailVec x‖ < nu1 r σ₁ σ₂ L) :
    x ∈ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
      (Metric.ball (canonicalX1 r) (L / σ₁) ∩ Metric.ball (canonicalX2 r) (L / σ₂)) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  obtain ⟨hlo, _, hhi⟩ := lambda1_bounds hσ₁ hσ₂ hL hr_lo hr_hi
  have hxB1 := (mem_ball1_of_eq_lambda1_iff hσ₁ hσ₂ hL hr_lo.le hr_hi.le hx0).mpr ht
  have hxH : x ∈ halfSpacePlus (lambda1 r σ₁ σ₂ L) := by rw [mem_halfSpacePlus_iff, hx0]
  have hxB2 := closedBall1_inter_halfSpacePlus_subset_ball2 hσ₁ hσ₂ hL hr_lo hr_hi
    ⟨ball_subset_closedBall hxB1, hxH⟩
  have hxV := closedBall1_inter_halfSpacePlus_subset_validDomain hσ₁ hσ₂ hL hr_lo hr_hi
    ⟨ball_subset_closedBall hxB1, hxH⟩
  have hφ : 0 < varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x := by
    by_cases hn : n = 1
    · subst hn
      exact varphiGap_pos_of_tailVec_zero hr hσ₁ hσ₂ hL (mem_validDomain_iff.mp hxV).2.1
        (mem_validDomain_iff.mp hxV).2.2 hxB1 hxB2 (by ext i; rw [Subsingleton.elim i 0]; simp)
        (by linarith) (by linarith)
    · have hn1 : 1 < n := by have := NeZero.ne n; omega
      have h10 : (⟨1, hn1⟩ : Fin n) ≠ 0 := by intro h; simp [Fin.ext_iff] at h
      let e₂ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, hn1⟩ 1
      let y : EuclideanSpace ℝ (Fin n) := (lambda1 r σ₁ σ₂ L) • unitVecE1 n +
        (nu1 r σ₁ σ₂ L) • e₂
      have hy0 : y 0 = lambda1 r σ₁ σ₂ L := by simp [y, e₂, h10.symm]
      have hty_norm : ‖tailVec y‖ = nu1 r σ₁ σ₂ L := by
        have hty : tailVec y = (nu1 r σ₁ σ₂ L) • e₂ := by
          ext i; by_cases hi : i = 0
          · subst hi; simp [e₂, h10.symm]
          · simp [y, hi]
        rw [hty, norm_smul, Real.norm_of_nonneg (nu1_nonneg hr hσ₁ hσ₂)]; simp [e₂]
      have hyT : y ∈ algBoundarySet r σ₁ σ₂ L :=
        ((algBoundarySet_inter_sphere1_eq_seamSet1 (n := n) hσ₁ hσ₂ hL hr_lo hr_hi.le).symm.subset
          ⟨hy0, hty_norm⟩).1
      rw [algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL] at hyT
      rcases varphiGap_pos_of_norm_tailVec_lt (x := y) (y := x) hr hσ₁ hσ₂ hL hyT.1
          (by rw [hy0]; linarith) (by rw [hy0]; linarith) (by rw [hy0, hx0])
          (by rw [hty_norm]; exact ht) hyT.2.ge with h1 | h2 | ⟨_, _, _, hpos⟩
      · exact False.elim ((mem_validDomain_iff.mp hxV).2.1 h1)
      · exact False.elim ((mem_validDomain_iff.mp hxV).2.2 h2)
      · exact hpos
  exact ⟨⟨hxV, by rw [varphiGap_def] at hφ; linarith⟩, hxB1, hxB2⟩

private lemma mem_strictAngleSet_inter_balls_of_eq_lambda2 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂))
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lambda2 r σ₁ σ₂ L)
    (ht : ‖tailVec x‖ < nu2 r σ₁ σ₂ L) :
    x ∈ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
      (Metric.ball (canonicalX1 r) (L / σ₁) ∩ Metric.ball (canonicalX2 r) (L / σ₂)) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  have hneg0 : (-x) 0 = lambda1 r σ₂ σ₁ L := by
    have hlam : lambda2 r σ₁ σ₂ L = -lambda1 r σ₂ σ₁ L := by
      simp only [lambda1_def, lambda2_def, betaParam_def, gammaParam_def]
      have h1 : σ₁ + 2 * σ₂ ≠ 0 := by positivity
      have h2 : 2 * σ₁ + σ₂ ≠ 0 := by positivity
      field_simp [hσ₁.ne', hσ₂.ne', hr.ne', h1, h2]; ring
    change -(x 0) = _; rw [hx0, hlam, neg_neg]
  have hnegt : ‖tailVec (-x)‖ < nu1 r σ₂ σ₁ L := by
    have hnu : nu2 r σ₁ σ₂ L = nu1 r σ₂ σ₁ L := by
      simp only [nu1_def, nu2_def, betaParam_def, gammaParam_def]
      have hrad : -((L ^ 2 / σ₂ ^ 2 / r ^ 2 - 4) *
          ((1 + σ₁ / σ₂) ^ 2 * (L ^ 2 / σ₂ ^ 2 / r ^ 2) - 4 * (σ₁ / σ₂) ^ 2)) =
          (σ₁ / σ₂) ^ 2 * (-((L ^ 2 / σ₂ ^ 2 / r ^ 2 - 4) *
            ((1 + σ₂ / σ₁) ^ 2 * (L ^ 2 / σ₂ ^ 2 / r ^ 2) - 4))) := by
        field_simp [hσ₁.ne', hσ₂.ne', hr.ne']; ring
      rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hσ₁.le hσ₂.le)]
      have h1 : 2 * σ₁ + σ₂ ≠ 0 := by positivity
      field_simp [hσ₁.ne', hσ₂.ne', h1]; ring
    have hteq : tailVec (-x) = -tailVec x := by ext i; by_cases hi : i = 0 <;> simp [hi]
    rw [hteq, norm_neg, ← hnu]; exact ht
  obtain ⟨⟨hV, hlt⟩, hB1, hB2⟩ := mem_strictAngleSet_inter_balls_of_eq_lambda1 hσ₂ hσ₁ hL hr_lo
    (by rwa [add_comm]) hneg0 hnegt
  have hgap : 0 < varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x := by
    rw [← varphiGap_neg'' x, varphiGap_def]; linarith
  refine ⟨⟨validDomain_neg_iff''.mp hV, by rw [varphiGap_def] at hgap; linarith⟩, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, ← norm_neg, ← neg_sub_x2]; exact hB2
  · rw [mem_ball, dist_eq_norm, ← norm_neg, ← neg_sub_x1]; exact hB1

private lemma sphere1_neg_or_x2_of_le {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr1 : r ≤ L / (2 * σ₁)) {x : EuclideanSpace ℝ (Fin n)}
    (hxS : x ∈ Metric.sphere (canonicalX1 r) (L / σ₁))
    (hxB2 : x ∈ Metric.closedBall (canonicalX2 r) (L / σ₂)) :
    x = canonicalX2 r ∨
      (x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∧
        varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x < 0) := by
  by_cases hx2 : x = canonicalX2 r; · exact Or.inl hx2
  right
  have hx1 : x ≠ canonicalX1 r := fun h ↦
    (div_pos hL hσ₁).ne (by simpa [mem_sphere, dist_eq_norm, h] using hxS)
  have hxV : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
    mem_validDomain_iff.mpr ⟨⟨sphere_subset_closedBall hxS, hxB2⟩, hx1, hx2⟩
  refine ⟨hxV, (varphiGap_lt_zero_iff_of_mem_sphere1 hr hσ₁ hσ₂ hL hxV hxS).mpr ?_⟩
  have hsq : (x 0 + r) ^ 2 + ‖tailVec x‖ ^ 2 = (L / σ₁) ^ 2 := by
    rw [← norm_sub_canonicalX1_sq, show ‖x - canonicalX1 r‖ = L / σ₁ by
      simpa [mem_sphere, dist_eq_norm] using hxS]
  have hx0_le : x 0 ≤ L / σ₁ - r := by nlinarith [sq_nonneg ‖tailVec x‖, div_pos hL hσ₁]
  obtain ⟨hlam_ge, hlam_eq⟩ := lambda1_ge_of_le hr hσ₁ hσ₂ hL hr1
  refine lt_of_le_of_ne (le_trans hx0_le hlam_ge) fun hEq ↦ hx2 ?_
  have hR : L / σ₁ = 2 * r := by
    rw [hlam_eq.mp (le_antisymm (hEq ▸ hx0_le) hlam_ge)]; field_simp [hσ₁.ne']
  have hx0_r : x 0 = r := by linarith
  have htail0 : tailVec x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
  ext i; by_cases hi : i = 0
  · subst hi; simp [hx0_r]
  · have hti : tailVec x i = 0 := by rw [htail0]; simp
    simpa [hi] using hti

private lemma sphere2_neg_or_x1_of_le {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr2 : r ≤ L / (2 * σ₂)) {x : EuclideanSpace ℝ (Fin n)}
    (hxB1 : x ∈ Metric.closedBall (canonicalX1 r) (L / σ₁))
    (hxS : x ∈ Metric.sphere (canonicalX2 r) (L / σ₂)) :
    x = canonicalX1 r ∨
      (x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∧
        varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x < 0) := by
  have hxS' : -x ∈ Metric.sphere (canonicalX1 (n := n) r) (L / σ₂) := by
    rw [mem_sphere, dist_eq_norm, neg_sub_x1, norm_neg]; exact hxS
  have hxB' : -x ∈ Metric.closedBall (canonicalX2 (n := n) r) (L / σ₁) := by
    rw [mem_closedBall, dist_eq_norm, neg_sub_x2, norm_neg]; exact hxB1
  rcases sphere1_neg_or_x2_of_le hr hσ₂ hσ₁ hL hr2 hxS' hxB' with h | ⟨hV, hneg⟩
  · left; rw [← neg_neg x, h, canonicalX2_def, canonicalX1_def, neg_smul]
  · right; exact ⟨validDomain_neg_iff''.mp hV, by rwa [varphiGap_neg''] at hneg⟩

private lemma r_lt_sum_of_le_half2 {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hL : 0 < L)
    (hr2 : r ≤ L / (2 * σ₂)) : r < (L / 2) * (1 / σ₁ + 1 / σ₂) := by
  have hpos : 0 < L / (2 * σ₁) := div_pos hL (by positivity)
  have heq : (L / 2) * (1 / σ₁ + 1 / σ₂) = L / (2 * σ₁) + L / (2 * σ₂) := by ring
  linarith

end PrivateHelpers

section PrivateSandwich

private lemma sandwich_on_regular_point {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_lo : strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ⊆ S)
    (hS_hi : S ⊆ outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)
    {x : EuclideanSpace ℝ (Fin n)} (hx1 : x ≠ canonicalX1 r) (hx2 : x ≠ canonicalX2 r)
    (hS1 : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L →
      x ∈ Metric.sphere (canonicalX1 r) (L / σ₁) →
      varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x < 0)
    (hS2 : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L →
      x ∈ Metric.sphere (canonicalX2 r) (L / σ₂) →
      varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x < 0) :
    (x ∈ frontier S ↔ x ∈ algBoundarySet r σ₁ σ₂ L) ∧
      (x ∈ interior S ↔ x ∈ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) := by
  have hneg_case : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L →
      varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x < 0 →
      (x ∈ frontier S ↔ x ∈ algBoundarySet r σ₁ σ₂ L) ∧
        (x ∈ interior S ↔ x ∈ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) :=
    fun hxV hneg ↦ by
      have hns : x ∉ closure S := fun h ↦
        not_mem_closure_outerApprox_of_varphiGap_neg hr hxV hneg (closure_mono hS_hi h)
      refine ⟨iff_of_false (fun h ↦ hns h.1) ?_,
        iff_of_false (fun h ↦ hns (subset_closure (interior_subset h))) ?_⟩
      · rw [algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL]; rintro ⟨_, h0⟩; linarith
      · rintro ⟨_, hpos⟩; rw [varphiGap_def] at hneg; linarith
  by_cases hB : x ∈ Metric.closedBall (canonicalX1 r) (L / σ₁) ∩
      Metric.closedBall (canonicalX2 r) (L / σ₂)
  · have hxV : x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
      mem_validDomain_iff.mpr ⟨hB, hx1, hx2⟩
    by_cases hs1 : x ∈ Metric.sphere (canonicalX1 r) (L / σ₁); · exact hneg_case hxV (hS1 hxV hs1)
    by_cases hs2 : x ∈ Metric.sphere (canonicalX2 r) (L / σ₂); · exact hneg_case hxV (hS2 hxV hs2)
    have hb1 : x ∈ Metric.ball (canonicalX1 r) (L / σ₁) :=
      lt_of_le_of_ne hB.1 (by simpa [mem_sphere] using hs1)
    have hb2 : x ∈ Metric.ball (canonicalX2 r) (L / σ₂) :=
      lt_of_le_of_ne hB.2 (by simpa [mem_sphere] using hs2)
    rcases lt_trichotomy (varphiGap (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L x) 0 with
      hlt | heq | hgt
    · exact hneg_case hxV hlt
    · have hxT : x ∈ algBoundarySet r σ₁ σ₂ L := by
        rw [algBoundarySet_eq_varphiGap_zero hr hσ₁ hσ₂ hL]; exact ⟨hxV, heq⟩
      have h1 := algBoundarySet_subset_frontier_innerApprox hr hσ₁ hσ₂ hL hr_hi hxT
      have h2 := algBoundarySet_subset_frontier_outerApprox hr hσ₁ hσ₂ hL hr_hi hxT
      rw [innerApprox_eq_strictAngleSet_of_lt hr hr_hi] at h1
      have hni : x ∉ interior S := fun h ↦ h2.2 (interior_mono hS_hi h)
      exact ⟨iff_of_true ⟨closure_mono hS_lo h1.1, hni⟩ hxT, iff_of_false hni
        (Set.disjoint_left.mp (disjoint_algBoundarySet_strictAngleSet hr hσ₁ hσ₂ hL) hxT)⟩
    · have hxS : x ∈ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
        ⟨hxV, by rw [varphiGap_def] at hgt; linarith⟩
      have hi : x ∈ interior S := mem_interior.mpr
        ⟨_, inter_subset_left.trans hS_lo, isOpen_strictAngleSet_inter_balls hr, hxS, hb1, hb2⟩
      exact ⟨iff_of_false (fun hf ↦ hf.2 hi)
        (Set.disjoint_right.mp (disjoint_algBoundarySet_strictAngleSet hr hσ₁ hσ₂ hL) hxS),
        iff_of_true hi hxS⟩
  · have hns : x ∉ closure S :=
      fun h ↦ not_mem_closure_outerApprox_of_not_mem_closedBalls hB (closure_mono hS_hi h)
    exact ⟨iff_of_false (fun h ↦ hns h.1) (fun h ↦ hB (mem_validDomain_iff.mp h.1).1),
      iff_of_false (fun h ↦ hns (subset_closure (interior_subset h)))
        (fun h ↦ hB (mem_validDomain_iff.mp h.1).1)⟩

private lemma sandwich_on_compl_halfSpaceMinus {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂))
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_lo : strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ⊆ S)
    (hS_hi : S ⊆ outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) :
    S ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ =
      Metric.closedBall (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ ∧
    frontier S ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ =
      Metric.sphere (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ ∧
    interior S ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ =
      Metric.ball (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ := by
  have := nontrivial_euclideanSpace n
  have hEq : S ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ =
      Metric.closedBall (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ :=
    Subset.antisymm (by rw [← outerApprox_inter_compl_halfSpaceMinus_eq hσ₁ hσ₂ hL hr_lo hr_hi]
                        exact inter_subset_inter_left _ hS_hi)
      (fun _ hx ↦ ⟨hS_lo (varphiGap_pos_on_closedBall1_inter_compl_halfSpaceMinus
        hσ₁ hσ₂ hL hr_lo hr_hi hx), hx.2⟩)
  obtain ⟨hfr, hint⟩ := frontier_and_interior_inter_eq_of_inter_eq
    (isClosed_halfSpaceMinus (n := n) (lambda1 r σ₁ σ₂ L)).isOpen_compl hEq
  have hfc : frontier (Metric.closedBall (canonicalX1 (n := n) r) (L / σ₁)) =
      Metric.sphere (canonicalX1 r) (L / σ₁) := by
    rw [frontier, isClosed_closedBall.closure_eq, interior_closedBall _ (div_pos hL hσ₁).ne',
      closedBall_sdiff_ball]
  rw [hfc] at hfr; rw [interior_closedBall _ (div_pos hL hσ₁).ne'] at hint
  exact ⟨hEq, hfr, hint⟩

private lemma sandwich_on_compl_halfSpacePlus {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂))
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_lo : strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ⊆ S)
    (hS_hi : S ⊆ outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) :
    S ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ =
      Metric.closedBall (canonicalX2 r) (L / σ₂) ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ ∧
    frontier S ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ =
      Metric.sphere (canonicalX2 r) (L / σ₂) ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ ∧
    interior S ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ =
      Metric.ball (canonicalX2 r) (L / σ₂) ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ := by
  have := nontrivial_euclideanSpace n
  have hEq : S ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ =
      Metric.closedBall (canonicalX2 r) (L / σ₂) ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ :=
    Subset.antisymm (by rw [← outerApprox_inter_compl_halfSpacePlus_eq hσ₁ hσ₂ hL hr_lo hr_hi]
                        exact inter_subset_inter_left _ hS_hi)
      (fun _ hx ↦ ⟨hS_lo (varphiGap_pos_on_closedBall2_inter_compl_halfSpacePlus
        hσ₁ hσ₂ hL hr_lo hr_hi hx), hx.2⟩)
  obtain ⟨hfr, hint⟩ := frontier_and_interior_inter_eq_of_inter_eq
    (isClosed_halfSpacePlus (n := n) (lambda2 r σ₁ σ₂ L)).isOpen_compl hEq
  have hfc : frontier (Metric.closedBall (canonicalX2 (n := n) r) (L / σ₂)) =
      Metric.sphere (canonicalX2 r) (L / σ₂) := by
    rw [frontier, isClosed_closedBall.closure_eq, interior_closedBall _ (div_pos hL hσ₂).ne',
      closedBall_sdiff_ball]
  rw [hfc] at hfr; rw [interior_closedBall _ (div_pos hL hσ₂).ne'] at hint
  exact ⟨hEq, hfr, hint⟩

private lemma sandwich_on_eq_lambda1 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂))
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_lo : strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ⊆ S)
    (hS_hi : S ⊆ outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lambda1 r σ₁ σ₂ L) :
    (x ∈ frontier S ↔ x ∈ algBoundarySet r σ₁ σ₂ L) ∧
      (x ∈ interior S ↔ x ∈ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) ∧
      (x ∈ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ↔
        ‖tailVec x‖ < nu1 r σ₁ σ₂ L) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  rcases lt_trichotomy ‖tailVec x‖ (nu1 r σ₁ σ₂ L) with hlt | heq | hgt
  · have hm := mem_strictAngleSet_inter_balls_of_eq_lambda1 hσ₁ hσ₂ hL hr_lo hr_hi hx0 hlt
    have hi : x ∈ interior S := mem_interior.mpr
      ⟨_, inter_subset_left.trans hS_lo, isOpen_strictAngleSet_inter_balls hr, hm⟩
    exact ⟨iff_of_false (fun hf ↦ hf.2 hi) (Set.disjoint_right.mp
      (disjoint_algBoundarySet_strictAngleSet hr hσ₁ hσ₂ hL) hm.1),
      iff_of_true hi hm.1, iff_of_true hm.1 hlt⟩
  · have hxT : x ∈ algBoundarySet r σ₁ σ₂ L :=
      ((algBoundarySet_inter_sphere1_eq_seamSet1 (n := n) hσ₁ hσ₂ hL hr_lo hr_hi.le).symm.subset
        ⟨hx0, heq⟩).1
    have h1 := algBoundarySet_subset_frontier_innerApprox hr hσ₁ hσ₂ hL hr_hi hxT
    have h2 := algBoundarySet_subset_frontier_outerApprox hr hσ₁ hσ₂ hL hr_hi hxT
    rw [innerApprox_eq_strictAngleSet_of_lt hr hr_hi] at h1
    have hni : x ∉ interior S := fun h ↦ h2.2 (interior_mono hS_hi h)
    have hnS := Set.disjoint_left.mp (disjoint_algBoundarySet_strictAngleSet hr hσ₁ hσ₂ hL) hxT
    exact ⟨iff_of_true ⟨closure_mono hS_lo h1.1, hni⟩ hxT, iff_of_false hni hnS,
      iff_of_false hnS (by linarith)⟩
  · have hnb : x ∉ Metric.closedBall (canonicalX1 r) (L / σ₁) := by
      rw [mem_closedBall1_of_eq_lambda1_iff hσ₁ hσ₂ hL hr_lo.le hr_hi.le hx0]; linarith
    have hns : x ∉ closure S := fun h ↦
      not_mem_closure_outerApprox_of_not_mem_closedBalls (fun hb ↦ hnb hb.1) (closure_mono hS_hi h)
    have hnS : x ∉ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
      fun h ↦ hnb (mem_validDomain_iff.mp h.1).1.1
    exact ⟨iff_of_false (fun h ↦ hns h.1) (fun h ↦ hnb (mem_validDomain_iff.mp h.1).1.1),
      iff_of_false (fun h ↦ hns (subset_closure (interior_subset h))) hnS,
      iff_of_false hnS (by linarith)⟩

private lemma sandwich_on_eq_lambda2 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂))
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_lo : strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ⊆ S)
    (hS_hi : S ⊆ outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x 0 = lambda2 r σ₁ σ₂ L) :
    (x ∈ frontier S ↔ x ∈ algBoundarySet r σ₁ σ₂ L) ∧
      (x ∈ interior S ↔ x ∈ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) ∧
      (x ∈ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ↔
        ‖tailVec x‖ < nu2 r σ₁ σ₂ L) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  rcases lt_trichotomy ‖tailVec x‖ (nu2 r σ₁ σ₂ L) with hlt | heq | hgt
  · have hm := mem_strictAngleSet_inter_balls_of_eq_lambda2 hσ₁ hσ₂ hL hr_lo hr_hi hx0 hlt
    have hi : x ∈ interior S := mem_interior.mpr
      ⟨_, inter_subset_left.trans hS_lo, isOpen_strictAngleSet_inter_balls hr, hm⟩
    exact ⟨iff_of_false (fun hf ↦ hf.2 hi) (Set.disjoint_right.mp
      (disjoint_algBoundarySet_strictAngleSet hr hσ₁ hσ₂ hL) hm.1),
      iff_of_true hi hm.1, iff_of_true hm.1 hlt⟩
  · have hxT : x ∈ algBoundarySet r σ₁ σ₂ L :=
      ((algBoundarySet_inter_sphere2_eq_seamSet2 (n := n) hσ₁ hσ₂ hL hr_lo hr_hi.le).symm.subset
        ⟨hx0, heq⟩).1
    have h1 := algBoundarySet_subset_frontier_innerApprox hr hσ₁ hσ₂ hL hr_hi hxT
    have h2 := algBoundarySet_subset_frontier_outerApprox hr hσ₁ hσ₂ hL hr_hi hxT
    rw [innerApprox_eq_strictAngleSet_of_lt hr hr_hi] at h1
    have hni : x ∉ interior S := fun h ↦ h2.2 (interior_mono hS_hi h)
    have hnS := Set.disjoint_left.mp (disjoint_algBoundarySet_strictAngleSet hr hσ₁ hσ₂ hL) hxT
    exact ⟨iff_of_true ⟨closure_mono hS_lo h1.1, hni⟩ hxT, iff_of_false hni hnS,
      iff_of_false hnS (by linarith)⟩
  · have hnb : x ∉ Metric.closedBall (canonicalX2 r) (L / σ₂) := by
      rw [mem_closedBall2_of_eq_lambda2_iff hσ₁ hσ₂ hL hr_lo.le hr_hi.le hx0]; linarith
    have hns : x ∉ closure S := fun h ↦
      not_mem_closure_outerApprox_of_not_mem_closedBalls (fun hb ↦ hnb hb.2) (closure_mono hS_hi h)
    have hnS : x ∉ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
      fun h ↦ hnb (mem_validDomain_iff.mp h.1).1.2
    exact ⟨iff_of_false (fun h ↦ hns h.1) (fun h ↦ hnb (mem_validDomain_iff.mp h.1).1.2),
      iff_of_false (fun h ↦ hns (subset_closure (interior_subset h))) hnS,
      iff_of_false hnS (by linarith)⟩

private lemma sandwich_part1 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) (hσ : σ₂ ≤ σ₁)
    (hr1 : r ≤ L / (2 * σ₁)) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_lo : strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ⊆ S)
    (hS_hi : S ⊆ outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) :
    frontier S = algBoundarySet r σ₁ σ₂ L ∪ {canonicalX1 r, canonicalX2 r} ∧
      interior S = strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  have hr2 : r ≤ L / (2 * σ₂) :=
    le_trans hr1 (div_le_div_of_nonneg_left hL.le (by positivity) (by linarith))
  have hr_hi := r_lt_sum_of_le_half2 hσ₁ hL hr2
  have hpt : ∀ x, (x ∈ frontier S ↔ x ∈ algBoundarySet r σ₁ σ₂ L ∪ {canonicalX1 r, canonicalX2 r}) ∧
      (x ∈ interior S ↔ x ∈ strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) := by
    intro x
    by_cases h1 : x = canonicalX1 r
    · subst h1
      have h1i := canonicalX1_mem_frontier_innerApprox (n := n) hr hσ₁ hσ₂ hL hr2
      have h1o := canonicalX1_mem_frontier_outerApprox (n := n) hr hσ₁ hσ₂ hL hr2
      rw [innerApprox_eq_strictAngleSet_of_lt hr hr_hi] at h1i
      have hni : canonicalX1 (n := n) r ∉ interior S := fun h ↦ h1o.2 (interior_mono hS_hi h)
      exact ⟨iff_of_true ⟨closure_mono hS_lo h1i.1, hni⟩ (Or.inr (Or.inl rfl)),
        iff_of_false hni (fun h ↦ (mem_validDomain_iff.mp h.1).2.1 rfl)⟩
    by_cases h2 : x = canonicalX2 r
    · subst h2
      have h2i := canonicalX2_mem_frontier_innerApprox (n := n) hr hσ₁ hσ₂ hL hr1
      have h2o := canonicalX2_mem_frontier_outerApprox (n := n) hr hσ₁ hσ₂ hL hr1
      rw [innerApprox_eq_strictAngleSet_of_lt hr hr_hi] at h2i
      have hni : canonicalX2 (n := n) r ∉ interior S := fun h ↦ h2o.2 (interior_mono hS_hi h)
      exact ⟨iff_of_true ⟨closure_mono hS_lo h2i.1, hni⟩ (Or.inr (Or.inr rfl)),
        iff_of_false hni (fun h ↦ (mem_validDomain_iff.mp h.1).2.2 rfl)⟩
    obtain ⟨hf, hi⟩ := sandwich_on_regular_point hr hσ₁ hσ₂ hL hr_hi hS_lo hS_hi h1 h2
      (fun hxV hs1 ↦ (sphere1_neg_or_x2_of_le hr hσ₁ hσ₂ hL hr1 hs1
        (mem_validDomain_iff.mp hxV).1.2).resolve_left h2 |>.2)
      (fun hxV hs2 ↦ (sphere2_neg_or_x1_of_le hr hσ₁ hσ₂ hL hr2
        (mem_validDomain_iff.mp hxV).1.1 hs2).resolve_left h1 |>.2)
    exact ⟨by simp only [mem_union, mem_insert_iff, mem_singleton_iff, h1, h2, or_false]; exact hf,
      hi⟩
  exact ⟨Set.ext fun x ↦ (hpt x).1, Set.ext fun x ↦ (hpt x).2⟩

private lemma sandwich_part2 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi2 : r ≤ L / (2 * σ₂))
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_lo : strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ⊆ S)
    (hS_hi : S ⊆ outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) :
    frontier S = (Metric.sphere (canonicalX1 r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪ algBoundarySet r σ₁ σ₂ L ∪ {canonicalX1 r} ∧
      interior S = (Metric.ball (canonicalX1 r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
        (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
          halfSpaceMinus (lambda1 r σ₁ σ₂ L)) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  have hr_hi := r_lt_sum_of_le_half2 hσ₁ hL hr_hi2
  obtain ⟨hlam_lo, _, hlam_hi⟩ := lambda1_bounds hσ₁ hσ₂ hL hr_lo hr_hi
  obtain ⟨_, hfr1, hint1⟩ := sandwich_on_compl_halfSpaceMinus hσ₁ hσ₂ hL hr_lo hr_hi hS_lo hS_hi
  have hTe1 := algBoundarySet_inter_compl_halfSpaceMinus_eq_empty (n := n) hσ₁ hσ₂ hL hr_lo hr_hi
  have hpt : ∀ x, (x ∈ frontier S ↔ x ∈ (Metric.sphere (canonicalX1 r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪ algBoundarySet r σ₁ σ₂ L ∪ {canonicalX1 r}) ∧
      (x ∈ interior S ↔ x ∈ (Metric.ball (canonicalX1 r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
        (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
          halfSpaceMinus (lambda1 r σ₁ σ₂ L))) := by
    intro x
    rcases lt_trichotomy (x 0) (lambda1 r σ₁ σ₂ L) with hlt | heq | hgt
    · have hnHc : x ∉ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ := by
        simp only [mem_compl_iff, mem_halfSpaceMinus_iff, not_not]; exact hlt.le
      have hxH : x ∈ halfSpaceMinus (lambda1 r σ₁ σ₂ L) := hlt.le
      have hx2 : x ≠ canonicalX2 r := fun h ↦ by
        have h0 : x 0 = r := by simp [h]
        linarith
      by_cases h1 : x = canonicalX1 r
      · subst h1
        have h1i := canonicalX1_mem_frontier_innerApprox (n := n) hr hσ₁ hσ₂ hL hr_hi2
        have h1o := canonicalX1_mem_frontier_outerApprox (n := n) hr hσ₁ hσ₂ hL hr_hi2
        rw [innerApprox_eq_strictAngleSet_of_lt hr hr_hi] at h1i
        have hni : canonicalX1 (n := n) r ∉ interior S := fun h ↦ h1o.2 (interior_mono hS_hi h)
        have hnS : canonicalX1 (n := n) r ∉
            strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
          fun h ↦ (mem_validDomain_iff.mp h.1).2.1 rfl
        exact ⟨iff_of_true ⟨closure_mono hS_lo h1i.1, hni⟩ (Or.inr rfl),
          iff_of_false hni (by simp [hnHc, hnS])⟩
      · obtain ⟨hf, hi⟩ := sandwich_on_regular_point hr hσ₁ hσ₂ hL hr_hi hS_lo hS_hi h1 hx2
          (fun hxV hs1 ↦ (varphiGap_lt_zero_iff_of_mem_sphere1 hr hσ₁ hσ₂ hL hxV hs1).mpr hlt)
          (fun hxV hs2 ↦ (sphere2_neg_or_x1_of_le hr hσ₁ hσ₂ hL hr_hi2
            (mem_validDomain_iff.mp hxV).1.1 hs2).resolve_left h1 |>.2)
        exact ⟨by simpa [hnHc, h1] using hf, by simpa [hnHc, hxH] using hi⟩
    · have hnHc : x ∉ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ := by
        simp only [mem_compl_iff, mem_halfSpaceMinus_iff, not_not]; exact heq.le
      have hxH : x ∈ halfSpaceMinus (lambda1 r σ₁ σ₂ L) := heq.le
      have hx1 : x ≠ canonicalX1 r := fun h ↦ by
        have h0 : x 0 = -r := by simp [h]
        linarith
      obtain ⟨hf, hi, _⟩ := sandwich_on_eq_lambda1 hσ₁ hσ₂ hL hr_lo hr_hi hS_lo hS_hi heq
      exact ⟨by simpa [hnHc, hx1] using hf, by simpa [hnHc, hxH] using hi⟩
    · have hxHc : x ∈ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ := by
        simp only [mem_compl_iff, mem_halfSpaceMinus_iff, not_le]; exact hgt
      have hnH : x ∉ halfSpaceMinus (lambda1 r σ₁ σ₂ L) := fun h ↦ hxHc h
      have hx1 : x ≠ canonicalX1 r := fun h ↦ by
        have h0 : x 0 = -r := by simp [h]
        linarith
      have hnT : x ∉ algBoundarySet r σ₁ σ₂ L := fun hT ↦ hTe1.subset ⟨hT, hxHc⟩
      exact ⟨by simpa [hxHc, hnT, hx1] using Set.ext_iff.mp hfr1 x,
        by simpa [hxHc, hnH] using Set.ext_iff.mp hint1 x⟩
  exact ⟨Set.ext fun x ↦ (hpt x).1, Set.ext fun x ↦ (hpt x).2⟩

private lemma sandwich_part3 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) (hσ : σ₂ ≤ σ₁)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂))
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_lo : strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ⊆ S)
    (hS_hi : S ⊆ outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) :
    frontier S = (Metric.sphere (canonicalX1 r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
        (Metric.sphere (canonicalX2 r) (L / σ₂) ∩
        (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ) ∪ algBoundarySet r σ₁ σ₂ L ∧
      interior S = (Metric.ball (canonicalX1 r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
        (Metric.ball (canonicalX2 r) (L / σ₂) ∩
        (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ) ∪
        (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
          (halfSpaceMinus (lambda1 r σ₁ σ₂ L) ∩ halfSpacePlus (lambda2 r σ₁ σ₂ L))) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  have hr_lo1 : L / (2 * σ₁) < r :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left hL.le (by positivity) (by linarith)) hr_lo
  have hlam12 := lambda2_lt_lambda1 hr hσ₁ hσ₂ hL hr_hi
  obtain ⟨_, _, hlam1_hi⟩ := lambda1_bounds hσ₁ hσ₂ hL hr_lo1 hr_hi
  obtain ⟨hlam2_lo, _, _⟩ := lambda2_bounds hσ₁ hσ₂ hL hr_lo hr_hi
  obtain ⟨_, hfr1, hint1⟩ := sandwich_on_compl_halfSpaceMinus hσ₁ hσ₂ hL hr_lo1 hr_hi hS_lo hS_hi
  obtain ⟨_, hfr2, hint2⟩ := sandwich_on_compl_halfSpacePlus hσ₁ hσ₂ hL hr_lo hr_hi hS_lo hS_hi
  have hTe1 := algBoundarySet_inter_compl_halfSpaceMinus_eq_empty (n := n) hσ₁ hσ₂ hL hr_lo1 hr_hi
  have hTe2 := algBoundarySet_inter_compl_halfSpacePlus_eq_empty (n := n) hσ₁ hσ₂ hL hr_lo hr_hi
  have hpt : ∀ x, (x ∈ frontier S ↔ x ∈ (Metric.sphere (canonicalX1 r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
        (Metric.sphere (canonicalX2 r) (L / σ₂) ∩
        (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ) ∪ algBoundarySet r σ₁ σ₂ L) ∧
      (x ∈ interior S ↔ x ∈ (Metric.ball (canonicalX1 r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
        (Metric.ball (canonicalX2 r) (L / σ₂) ∩
        (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ) ∪
        (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
          (halfSpaceMinus (lambda1 r σ₁ σ₂ L) ∩ halfSpacePlus (lambda2 r σ₁ σ₂ L)))) := by
    intro x
    rcases lt_trichotomy (x 0) (lambda1 r σ₁ σ₂ L) with hlt1 | heq1 | hgt1
    · have hnHc1 : x ∉ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ := by
        simp only [mem_compl_iff, mem_halfSpaceMinus_iff, not_not]; exact hlt1.le
      rcases lt_trichotomy (x 0) (lambda2 r σ₁ σ₂ L) with hlt2 | heq2 | hgt2
      · have hxHc2 : x ∈ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ := by
          simp only [mem_compl_iff, mem_halfSpacePlus_iff, not_le]; exact hlt2
        have hnH2 : x ∉ halfSpacePlus (lambda2 r σ₁ σ₂ L) := fun h ↦ hxHc2 h
        have hnT : x ∉ algBoundarySet r σ₁ σ₂ L := fun hT ↦ hTe2.subset ⟨hT, hxHc2⟩
        exact ⟨by simpa [hnHc1, hxHc2, hnT] using Set.ext_iff.mp hfr2 x,
          by simpa [hnHc1, hxHc2, hnH2] using Set.ext_iff.mp hint2 x⟩
      · have hnHc2 : x ∉ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ := by
          simp only [mem_compl_iff, mem_halfSpacePlus_iff, not_not]; exact heq2.ge
        have hxH : x ∈ halfSpaceMinus (lambda1 r σ₁ σ₂ L) ∩ halfSpacePlus (lambda2 r σ₁ σ₂ L) :=
          ⟨hlt1.le, heq2.ge⟩
        obtain ⟨hf, hi, _⟩ := sandwich_on_eq_lambda2 hσ₁ hσ₂ hL hr_lo hr_hi hS_lo hS_hi heq2
        exact ⟨by simpa [hnHc1, hnHc2] using hf, by simpa [hnHc1, hnHc2, hxH] using hi⟩
      · have hnHc2 : x ∉ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ := by
          simp only [mem_compl_iff, mem_halfSpacePlus_iff, not_not]; exact hgt2.le
        have hxH : x ∈ halfSpaceMinus (lambda1 r σ₁ σ₂ L) ∩ halfSpacePlus (lambda2 r σ₁ σ₂ L) :=
          ⟨hlt1.le, hgt2.le⟩
        have hx1 : x ≠ canonicalX1 r := fun h ↦ by
          have h0 : x 0 = -r := by simp [h]
          linarith
        have hx2 : x ≠ canonicalX2 r := fun h ↦ by
          have h0 : x 0 = r := by simp [h]
          linarith
        obtain ⟨hf, hi⟩ := sandwich_on_regular_point hr hσ₁ hσ₂ hL hr_hi hS_lo hS_hi hx1 hx2
          (fun hxV hs1 ↦ (varphiGap_lt_zero_iff_of_mem_sphere1 hr hσ₁ hσ₂ hL hxV hs1).mpr hlt1)
          (fun hxV hs2 ↦ (varphiGap_lt_zero_iff_of_mem_sphere2 hr hσ₁ hσ₂ hL hxV hs2).mpr hgt2)
        exact ⟨by simpa [hnHc1, hnHc2] using hf, by simpa [hnHc1, hnHc2, hxH] using hi⟩
    · have hnHc1 : x ∉ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ := by
        simp only [mem_compl_iff, mem_halfSpaceMinus_iff, not_not]; exact heq1.le
      have hnHc2 : x ∉ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ := by
        simp only [mem_compl_iff, mem_halfSpacePlus_iff, not_not]; linarith
      have hxH : x ∈ halfSpaceMinus (lambda1 r σ₁ σ₂ L) ∩ halfSpacePlus (lambda2 r σ₁ σ₂ L) :=
        ⟨heq1.le, by rw [mem_halfSpacePlus_iff]; linarith⟩
      obtain ⟨hf, hi, _⟩ := sandwich_on_eq_lambda1 hσ₁ hσ₂ hL hr_lo1 hr_hi hS_lo hS_hi heq1
      exact ⟨by simpa [hnHc1, hnHc2] using hf, by simpa [hnHc1, hnHc2, hxH] using hi⟩
    · have hxHc1 : x ∈ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ := by
        simp only [mem_compl_iff, mem_halfSpaceMinus_iff, not_le]; exact hgt1
      have hnHc2 : x ∉ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ := by
        simp only [mem_compl_iff, mem_halfSpacePlus_iff, not_not]; linarith
      have hnH1 : x ∉ halfSpaceMinus (lambda1 r σ₁ σ₂ L) := fun h ↦ hxHc1 h
      have hnT : x ∉ algBoundarySet r σ₁ σ₂ L := fun hT ↦ hTe1.subset ⟨hT, hxHc1⟩
      exact ⟨by simpa [hxHc1, hnHc2, hnT] using Set.ext_iff.mp hfr1 x,
        by simpa [hxHc1, hnHc2, hnH1] using Set.ext_iff.mp hint1 x⟩
  exact ⟨Set.ext fun x ↦ (hpt x).1, Set.ext fun x ↦ (hpt x).2⟩

private lemma part4_closedBalls_and_tangent {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr : r = (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Metric.closedBall (canonicalX1 (n := n) r) (L / σ₁) ∩
        Metric.closedBall (canonicalX2 r) (L / σ₂) =
      {((L / 2) * (1 / σ₁ - 1 / σ₂)) • unitVecE1 n} ∧
    ((L / 2) * (1 / σ₁ - 1 / σ₂)) • unitVecE1 n ∈
      tangentSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  have hr_pos : 0 < r := by rw [hr]; positivity
  set p : EuclideanSpace ℝ (Fin n) := ((L / 2) * (1 / σ₁ - 1 / σ₂)) • unitVecE1 n
  have hp1 : ‖p - canonicalX1 r‖ = L / σ₁ := by
    have hs : p - canonicalX1 r = (L / σ₁) • unitVecE1 n := by
      rw [canonicalX1_def, neg_smul, sub_neg_eq_add, ← add_smul, hr]; congr 1; ring
    rw [hs, norm_smul, norm_unitVecE1, mul_one, Real.norm_of_nonneg (div_nonneg hL.le hσ₁.le)]
  have hp2 : ‖p - canonicalX2 r‖ = L / σ₂ := by
    have hs : p - canonicalX2 r = (-(L / σ₂)) • unitVecE1 n := by
      rw [canonicalX2_def, ← sub_smul, hr]; congr 1; ring
    rw [hs, norm_smul, norm_unitVecE1, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hL.le hσ₂.le)]
  refine ⟨?_, ?_⟩
  · ext x; simp only [mem_inter_iff, mem_closedBall, dist_eq_norm, mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h ▸ ⟨hp1.le, hp2.le⟩⟩
    have hsq1 : (x 0 + r) ^ 2 + ‖tailVec x‖ ^ 2 ≤ (L / σ₁) ^ 2 := by
      rw [← norm_sub_canonicalX1_sq]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq2 : (x 0 - r) ^ 2 + ‖tailVec x‖ ^ 2 ≤ (L / σ₂) ^ 2 := by
      rw [← norm_sub_canonicalX2_sq]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hl1 : x 0 + r ≤ L / σ₁ := by nlinarith [sq_nonneg ‖tailVec x‖, div_pos hL hσ₁]
    have hl2 : r - x 0 ≤ L / σ₂ := by nlinarith [sq_nonneg ‖tailVec x‖, div_pos hL hσ₂]
    have hsum : 2 * r = L / σ₁ + L / σ₂ := by rw [hr]; ring
    have hdiff : (L / 2) * (1 / σ₁ - 1 / σ₂) = (L / σ₁ - L / σ₂) / 2 := by ring
    have hxeq : x 0 + r = L / σ₁ := by linarith
    have hx0 : x 0 = (L / 2) * (1 / σ₁ - 1 / σ₂) := by linarith
    rw [hxeq] at hsq1
    have htail0 : tailVec x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg ‖tailVec x‖]))
    ext i; by_cases hi : i = 0
    · subst hi; simp [p, hx0]
    · have hti : tailVec x i = 0 := by rw [htail0]; simp
      simpa [p, hi] using hti
  · rw [mem_tangentSet_iff, norm_canonicalX2_sub_canonicalX1 hr_pos]
    exact ⟨by rw [hr]; ring, hp1, hp2⟩

private lemma closedBalls_inter_eq_empty_part5 {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr : (L / 2) * (1 / σ₁ + 1 / σ₂) < r) :
    Metric.closedBall (canonicalX1 (n := n) r) (L / σ₁) ∩
      Metric.closedBall (canonicalX2 r) (L / σ₂) = ∅ := by
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  ext x; simp only [mem_inter_iff, mem_closedBall, dist_eq_norm, mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  have htri : ‖canonicalX2 (n := n) r - canonicalX1 r‖ ≤
      ‖x - canonicalX1 r‖ + ‖x - canonicalX2 r‖ := by
    rw [show canonicalX2 (n := n) r - canonicalX1 r = (x - canonicalX1 r) - (x - canonicalX2 r) by
      abel]
    exact norm_sub_le _ _
  rw [norm_canonicalX2_sub_canonicalX1 hr_pos] at htri
  have hsum : L / σ₁ + L / σ₂ = 2 * ((L / 2) * (1 / σ₁ + 1 / σ₂)) := by ring
  linarith

end PrivateSandwich

section Disjointness

/-- Pairwise disjointness for the boundary decomposition in Part (i) of Theorems 4.10 and 5.4. -/
theorem boundary_parts_disjoint_part1 {n : ℕ} [NeZero n] (r σ₁ σ₂ L : ℝ) :
    Disjoint (algBoundarySet (n := n) r σ₁ σ₂ L) {canonicalX1 r, canonicalX2 r} :=
  Set.disjoint_left.mpr fun _ hxT hx ↦ by
    rcases mem_validDomain_iff.mp hxT.1 with ⟨_, hx1, hx2⟩
    rcases hx with rfl | rfl <;> contradiction

/-- Pairwise disjointness for the boundary decomposition in Part (ii) of Theorems 4.10 and 5.4. -/
theorem boundary_parts_disjoint_part2 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Disjoint (Metric.sphere (canonicalX1 (n := n) r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) (algBoundarySet r σ₁ σ₂ L) ∧
      Disjoint (Metric.sphere (canonicalX1 (n := n) r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) {canonicalX1 r} ∧
      Disjoint (algBoundarySet (n := n) r σ₁ σ₂ L) {canonicalX1 r} := by
  have hTe := algBoundarySet_inter_compl_halfSpaceMinus_eq_empty (n := n) hσ₁ hσ₂ hL hr_lo hr_hi
  obtain ⟨hlo, _, _⟩ := lambda1_bounds hσ₁ hσ₂ hL hr_lo hr_hi
  refine ⟨Set.disjoint_left.mpr fun _ ⟨_, hc⟩ hT ↦ hTe.subset ⟨hT, hc⟩,
    Set.disjoint_left.mpr fun _ ⟨_, hc⟩ h1 ↦ ?_,
    Set.disjoint_left.mpr fun _ hT h1 ↦ (mem_validDomain_iff.mp hT.1).2.1 h1⟩
  rw [mem_singleton_iff] at h1; subst h1
  simp only [mem_compl_iff, mem_halfSpaceMinus_iff, canonicalX1_apply, ↓reduceIte] at hc; linarith

/-- Pairwise disjointness for the boundary decomposition in Part (iii) of Theorems 4.10 and 5.4. -/
theorem boundary_parts_disjoint_part3 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) (hσ : σ₂ ≤ σ₁)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Disjoint (Metric.sphere (canonicalX1 (n := n) r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ)
      (Metric.sphere (canonicalX2 r) (L / σ₂) ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ) ∧
    Disjoint (Metric.sphere (canonicalX1 (n := n) r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) (algBoundarySet r σ₁ σ₂ L) ∧
    Disjoint (Metric.sphere (canonicalX2 (n := n) r) (L / σ₂) ∩
        (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ) (algBoundarySet r σ₁ σ₂ L) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  have hr_lo1 : L / (2 * σ₁) < r :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left hL.le (by positivity) (by linarith)) hr_lo
  have h12 := lambda2_lt_lambda1 hr hσ₁ hσ₂ hL hr_hi
  have hTe1 := algBoundarySet_inter_compl_halfSpaceMinus_eq_empty (n := n) hσ₁ hσ₂ hL hr_lo1 hr_hi
  have hTe2 := algBoundarySet_inter_compl_halfSpacePlus_eq_empty (n := n) hσ₁ hσ₂ hL hr_lo hr_hi
  refine ⟨Set.disjoint_left.mpr fun _ ⟨_, hc1⟩ ⟨_, hc2⟩ ↦ ?_,
    Set.disjoint_left.mpr fun _ ⟨_, hc1⟩ hT ↦ hTe1.subset ⟨hT, hc1⟩,
    Set.disjoint_left.mpr fun _ ⟨_, hc2⟩ hT ↦ hTe2.subset ⟨hT, hc2⟩⟩
  simp only [mem_compl_iff, mem_halfSpaceMinus_iff, mem_halfSpacePlus_iff, not_le] at hc1 hc2
  linarith

/-- Pairwise disjointness for the interior decomposition in Part (ii) of Theorems 4.10 and 5.4. -/
theorem interior_parts_disjoint_part2 {n : ℕ} [NeZero n] (r σ₁ σ₂ L : ℝ) :
    Disjoint (Metric.ball (canonicalX1 (n := n) r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ)
      (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
        halfSpaceMinus (lambda1 r σ₁ σ₂ L)) :=
  Set.disjoint_left.mpr fun _ ⟨_, hc⟩ ⟨_, hH⟩ ↦ hc hH

/-- Pairwise disjointness for the interior decomposition in Part (iii) of Theorems 4.10 and 5.4. -/
theorem interior_parts_disjoint_part3 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    Disjoint (Metric.ball (canonicalX1 (n := n) r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ)
      (Metric.ball (canonicalX2 r) (L / σ₂) ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ) ∧
    Disjoint (Metric.ball (canonicalX1 (n := n) r) (L / σ₁) ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ)
      (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L) ∩ halfSpacePlus (lambda2 r σ₁ σ₂ L))) ∧
    Disjoint (Metric.ball (canonicalX2 (n := n) r) (L / σ₂) ∩
        (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ)
      (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
        (halfSpaceMinus (lambda1 r σ₁ σ₂ L) ∩ halfSpacePlus (lambda2 r σ₁ σ₂ L))) := by
  have h12 := lambda2_lt_lambda1 hr hσ₁ hσ₂ hL hr_hi
  refine ⟨Set.disjoint_left.mpr fun _ ⟨_, hc1⟩ ⟨_, hc2⟩ ↦ ?_,
    Set.disjoint_left.mpr fun _ ⟨_, hc1⟩ ⟨_, hH1, _⟩ ↦ hc1 hH1,
    Set.disjoint_left.mpr fun _ ⟨_, hc2⟩ ⟨_, _, hH2⟩ ↦ hc2 hH2⟩
  simp only [mem_compl_iff, mem_halfSpaceMinus_iff, mem_halfSpacePlus_iff, not_le] at hc1 hc2
  linarith

end Disjointness

section Theorem4_10

private lemma isClosed_union_of_frontier_subset {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hB : IsClosed B) (hf : frontier A ⊆ A ∪ B) : IsClosed (A ∪ B) := by
  classical
  rw [← closure_subset_iff_isClosed, closure_union, hB.closure_eq]
  exact union_subset (fun x hx ↦ if hi : x ∈ interior A then Or.inl (interior_subset hi)
    else hf ⟨hx, hi⟩) subset_union_right

/-- Theorem 4.10 (`thm: up BD`, part (i)): for $0 < r \le \frac{L}{2\sigma_1}$ with
$\sigma_2 \le \sigma_1$, $\mathcal{M}^\uparrow \cup \{x_1^*, x_2^*\}$ is closed,
$\partial \mathcal{M}^\uparrow = \mathcal{T} \sqcup \{x_1^*, x_2^*\}$, and
$(\mathcal{M}^\uparrow)^\circ = \widetilde{\mathcal{T}}$. -/
theorem outerApprox_boundary_part1 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) (hσ : σ₂ ≤ σ₁)
    (hr1 : r ≤ L / (2 * σ₁)) :
    IsClosed (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∪
        {canonicalX1 r, canonicalX2 r}) ∧
      frontier (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        algBoundarySet r σ₁ σ₂ L ∪ {canonicalX1 r, canonicalX2 r} ∧
      Disjoint (algBoundarySet (n := n) r σ₁ σ₂ L) {canonicalX1 r, canonicalX2 r} ∧
      interior (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  obtain ⟨hf, hi⟩ := sandwich_part1 (S := outerApprox (canonicalX1 (n := n) r) (canonicalX2 r)
    σ₁ σ₂ L) hr hσ₁ hσ₂ hL hσ hr1 (fun _ h ↦ ⟨h.1, h.2.le⟩) Subset.rfl
  exact ⟨isClosed_union_of_frontier_subset (isClosed_singleton.union isClosed_singleton)
      (hf ▸ union_subset_union_left _ (algBoundarySet_subset_outerApprox hr hσ₁ hσ₂ hL)),
    hf, boundary_parts_disjoint_part1 r σ₁ σ₂ L, hi⟩

/-- Theorem 4.10 (`thm: up BD`, part (ii)): for $\frac{L}{2\sigma_1} < r \le \frac{L}{2\sigma_2}$,
$\mathcal{M}^\uparrow \cup \{x_1^*\}$ is closed,
$\partial \mathcal{M}^\uparrow = (\partial \mathcal{B}_1 \cap (\mathcal{H}_1^-)^c) \sqcup
\mathcal{T} \sqcup \{x_1^*\}$, and
$(\mathcal{M}^\uparrow)^\circ = (\mathcal{B}_1 \cap (\mathcal{H}_1^-)^c) \sqcup
(\widetilde{\mathcal{T}} \cap \mathcal{H}_1^-)$. -/
theorem outerApprox_boundary_part2 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r ≤ L / (2 * σ₂)) :
    IsClosed (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∪ {canonicalX1 r}) ∧
      frontier (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        (Metric.sphere (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
          algBoundarySet r σ₁ σ₂ L ∪ {canonicalX1 r} ∧
      interior (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        (Metric.ball (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
          (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
            halfSpaceMinus (lambda1 r σ₁ σ₂ L)) ∧
      Disjoint (Metric.sphere (canonicalX1 (n := n) r) (L / σ₁) ∩
          (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) (algBoundarySet r σ₁ σ₂ L) ∧
      Disjoint ((Metric.sphere (canonicalX1 (n := n) r) (L / σ₁) ∩
          (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪ algBoundarySet r σ₁ σ₂ L) {canonicalX1 r} ∧
      Disjoint (Metric.ball (canonicalX1 (n := n) r) (L / σ₁) ∩
          (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ)
        (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
          halfSpaceMinus (lambda1 r σ₁ σ₂ L)) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  have hr_sum := r_lt_sum_of_le_half2 hσ₁ hL hr_hi
  obtain ⟨hf, hi⟩ := sandwich_part2 (S := outerApprox (canonicalX1 (n := n) r) (canonicalX2 r)
    σ₁ σ₂ L) hσ₁ hσ₂ hL hr_lo hr_hi (fun _ h ↦ ⟨h.1, h.2.le⟩) Subset.rfl
  obtain ⟨hd1, hd2, hd3⟩ := boundary_parts_disjoint_part2 (n := n) hσ₁ hσ₂ hL hr_lo hr_sum
  refine ⟨isClosed_union_of_frontier_subset isClosed_singleton (hf ▸ union_subset_union_left _
    (union_subset (fun _ ⟨hxS, hxHc⟩ ↦
      let hS := varphiGap_pos_on_closedBall1_inter_compl_halfSpaceMinus hσ₁ hσ₂ hL hr_lo hr_sum
        ⟨sphere_subset_closedBall hxS, hxHc⟩
      ⟨hS.1, hS.2.le⟩)
      (algBoundarySet_subset_outerApprox hr hσ₁ hσ₂ hL))),
    hf, hi, hd1, Disjoint.union_left hd2 hd3, interior_parts_disjoint_part2 r σ₁ σ₂ L⟩

/-- Theorem 4.10 (`thm: up BD`, part (iii)): for
$\frac{L}{2\sigma_2} < r < \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$ with
$\sigma_2 \le \sigma_1$, $\mathcal{M}^\uparrow$ is closed,
$\partial \mathcal{M}^\uparrow = (\partial \mathcal{B}_1 \cap (\mathcal{H}_1^-)^c) \sqcup
(\partial \mathcal{B}_2 \cap (\mathcal{H}_2^+)^c) \sqcup \mathcal{T}$, and
$(\mathcal{M}^\uparrow)^\circ = (\mathcal{B}_1 \cap (\mathcal{H}_1^-)^c) \sqcup
(\mathcal{B}_2 \cap (\mathcal{H}_2^+)^c) \sqcup
(\widetilde{\mathcal{T}} \cap (\mathcal{H}_1^- \cap \mathcal{H}_2^+))$. -/
theorem outerApprox_boundary_part3 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) (hσ : σ₂ ≤ σ₁)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    IsClosed (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) ∧
      frontier (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        (Metric.sphere (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
          (Metric.sphere (canonicalX2 r) (L / σ₂) ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ) ∪
          algBoundarySet r σ₁ σ₂ L ∧
      interior (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        (Metric.ball (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
          (Metric.ball (canonicalX2 r) (L / σ₂) ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ) ∪
          (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
            (halfSpaceMinus (lambda1 r σ₁ σ₂ L) ∩ halfSpacePlus (lambda2 r σ₁ σ₂ L))) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  have hr_lo1 : L / (2 * σ₁) < r :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left hL.le (by positivity) (by linarith)) hr_lo
  obtain ⟨hf, hi⟩ := sandwich_part3 (S := outerApprox (canonicalX1 (n := n) r) (canonicalX2 r)
    σ₁ σ₂ L) hσ₁ hσ₂ hL hσ hr_lo hr_hi (fun _ h ↦ ⟨h.1, h.2.le⟩) Subset.rfl
  have hcl : IsClosed (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) := by
    have h := isClosed_union_of_frontier_subset (B := (∅ : Set (EuclideanSpace ℝ (Fin n))))
      isClosed_empty (by
        rw [union_empty, hf]
        refine union_subset (union_subset ?_ ?_) (algBoundarySet_subset_outerApprox hr hσ₁ hσ₂ hL)
        · intro _ ⟨hxS, hxHc⟩
          have hS := varphiGap_pos_on_closedBall1_inter_compl_halfSpaceMinus hσ₁ hσ₂ hL hr_lo1 hr_hi
            ⟨sphere_subset_closedBall hxS, hxHc⟩
          exact ⟨hS.1, hS.2.le⟩
        · intro _ ⟨hxS, hxHc⟩
          have hS := varphiGap_pos_on_closedBall2_inter_compl_halfSpacePlus hσ₁ hσ₂ hL hr_lo hr_hi
            ⟨sphere_subset_closedBall hxS, hxHc⟩
          exact ⟨hS.1, hS.2.le⟩)
    rwa [union_empty] at h
  exact ⟨hcl, hf, hi⟩

/-- Theorem 4.10 (`thm: up BD`, part (iv)): if
$r = \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$, then
$\mathcal{M}^\uparrow = \{(\frac{L}{2}(\frac{1}{\sigma_1} - \frac{1}{\sigma_2}), \mathbf{0})\}$. -/
theorem outerApprox_eq_singleton_part4 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr : r = (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L =
      {((L / 2) * (1 / σ₁ - 1 / σ₂)) • unitVecE1 n} := by
  have hr_pos : 0 < r := by rw [hr]; positivity
  obtain ⟨hB, htan⟩ := part4_closedBalls_and_tangent (n := n) hσ₁ hσ₂ hL hr
  exact Subset.antisymm (fun _ hx ↦ hB ▸ (mem_validDomain_iff.mp hx.1).1)
    (singleton_subset_iff.mpr (solutionRegion_subset_outerApprox
      (canonicalX1_ne_canonicalX2 hr_pos) hσ₁ hσ₂ hL (innerApprox_subset_solutionRegion
        (canonicalX1_ne_canonicalX2 hr_pos) hσ₁ hσ₂ hL (Or.inr htan))))

/-- Theorem 4.10 (`thm: up BD`, part (v)): if
$r > \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$, then
$\mathcal{M}^\uparrow = \emptyset$. -/
theorem outerApprox_eq_empty_part5 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr : (L / 2) * (1 / σ₁ + 1 / σ₂) < r) :
    outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L = ∅ :=
  eq_empty_of_subset_empty (closedBalls_inter_eq_empty_part5 (n := n) hσ₁ hσ₂ hL hr ▸
    fun _ hx ↦ (mem_validDomain_iff.mp hx.1).1)

end Theorem4_10

section Theorem5_4

private lemma innerApprox_union_seamSet1_inter_eq {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∪ seamSet1 r σ₁ σ₂ L) ∩
        halfSpacePlus (lambda1 r σ₁ σ₂ L) =
      Metric.closedBall (canonicalX1 r) (L / σ₁) ∩ halfSpacePlus (lambda1 r σ₁ σ₂ L) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  rw [innerApprox_eq_strictAngleSet_of_lt hr hr_hi]
  have hS := (sandwich_on_compl_halfSpaceMinus (n := n) hσ₁ hσ₂ hL hr_lo hr_hi
    Subset.rfl (fun _ h ↦ ⟨h.1, h.2.le⟩)).1
  ext x; simp only [mem_inter_iff, mem_union, mem_halfSpacePlus_iff]
  refine ⟨fun ⟨hx, hxH⟩ ↦ ⟨hx.elim (fun h ↦ (mem_validDomain_iff.mp h.1).1.1)
    (fun h ↦ (mem_closedBall1_of_eq_lambda1_iff hσ₁ hσ₂ hL hr_lo.le hr_hi.le h.1).mpr h.2.le), hxH⟩,
    fun ⟨hxB, hxH⟩ ↦ ⟨?_, hxH⟩⟩
  rcases eq_or_lt_of_le hxH with heq | hlt
  · rcases eq_or_lt_of_le
      ((mem_closedBall1_of_eq_lambda1_iff hσ₁ hσ₂ hL hr_lo.le hr_hi.le heq.symm).mp hxB) with
        hteq | htlt
    · exact Or.inr ⟨heq.symm, hteq⟩
    · exact Or.inl ((sandwich_on_eq_lambda1 hσ₁ hσ₂ hL hr_lo hr_hi Subset.rfl
        (fun _ h ↦ ⟨h.1, h.2.le⟩) heq.symm).2.2.mpr htlt)
  · have hxHc : x ∈ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ := by
      simp only [mem_compl_iff, mem_halfSpaceMinus_iff, not_le]; exact hlt
    exact Or.inl ((Set.ext_iff.mp hS x).mpr ⟨hxB, hxHc⟩).1

private lemma innerApprox_union_seamSet2_inter_eq {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∪ seamSet2 r σ₁ σ₂ L) ∩
        halfSpaceMinus (lambda2 r σ₁ σ₂ L) =
      Metric.closedBall (canonicalX2 r) (L / σ₂) ∩ halfSpaceMinus (lambda2 r σ₁ σ₂ L) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  rw [innerApprox_eq_strictAngleSet_of_lt hr hr_hi]
  have hS := (sandwich_on_compl_halfSpacePlus (n := n) hσ₁ hσ₂ hL hr_lo hr_hi
    Subset.rfl (fun _ h ↦ ⟨h.1, h.2.le⟩)).1
  ext x; simp only [mem_inter_iff, mem_union, mem_halfSpaceMinus_iff]
  refine ⟨fun ⟨hx, hxH⟩ ↦ ⟨hx.elim (fun h ↦ (mem_validDomain_iff.mp h.1).1.2)
    (fun h ↦ (mem_closedBall2_of_eq_lambda2_iff hσ₁ hσ₂ hL hr_lo.le hr_hi.le h.1).mpr h.2.le), hxH⟩,
    fun ⟨hxB, hxH⟩ ↦ ⟨?_, hxH⟩⟩
  rcases eq_or_lt_of_le hxH with heq | hlt
  · rcases eq_or_lt_of_le
      ((mem_closedBall2_of_eq_lambda2_iff hσ₁ hσ₂ hL hr_lo.le hr_hi.le heq).mp hxB) with
        hteq | htlt
    · exact Or.inr ⟨heq, hteq⟩
    · exact Or.inl ((sandwich_on_eq_lambda2 hσ₁ hσ₂ hL hr_lo hr_hi Subset.rfl
        (fun _ h ↦ ⟨h.1, h.2.le⟩) heq).2.2.mpr htlt)
  · have hxHc : x ∈ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ := by
      simp only [mem_compl_iff, mem_halfSpacePlus_iff, not_le]; exact hlt
    exact Or.inl ((Set.ext_iff.mp hS x).mpr ⟨hxB, hxHc⟩).1

private lemma innerApprox_sandwich_of_lt {n : ℕ} [NeZero n]
    {r σ₁ σ₂ L : ℝ} (hr : 0 < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L =
        strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∧
      strictAngleSet (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ⊆
        innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∧
      innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ⊆
        outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  have heq := innerApprox_eq_strictAngleSet_of_lt (n := n) hr hr_hi
  exact ⟨heq, by rw [heq], by rw [heq]; exact fun _ h ↦ ⟨h.1, h.2.le⟩⟩

/-- Theorem 5.4 (`thm: down BD`, part (i)): for $0 < r \le \frac{L}{2\sigma_1}$ with
$\sigma_2 \le \sigma_1$, $\mathcal{M}_\downarrow$ is open,
$\partial \mathcal{M}_\downarrow = \mathcal{T} \sqcup \{x_1^*, x_2^*\}$, and
$(\mathcal{M}_\downarrow)^\circ = \widetilde{\mathcal{T}}$. -/
theorem innerApprox_boundary_part1 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) (hσ : σ₂ ≤ σ₁)
    (hr1 : r ≤ L / (2 * σ₁)) :
    IsOpen (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) ∧
      frontier (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        algBoundarySet r σ₁ σ₂ L ∪ {canonicalX1 r, canonicalX2 r} ∧
      interior (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  have hr2 : r ≤ L / (2 * σ₂) :=
    le_trans hr1 (div_le_div_of_nonneg_left hL.le (by positivity) (by linarith))
  obtain ⟨heq, hlo, hhi⟩ := innerApprox_sandwich_of_lt (n := n) hr
    (r_lt_sum_of_le_half2 hσ₁ hL hr2)
  obtain ⟨hf, hi⟩ := sandwich_part1 hr hσ₁ hσ₂ hL hσ hr1 hlo hhi
  exact ⟨interior_eq_iff_isOpen.mp (hi.trans heq.symm), hf, hi⟩

/-- Theorem 5.4 (`thm: down BD`, part (ii)): for $\frac{L}{2\sigma_1} < r \le \frac{L}{2\sigma_2}$,
$(\mathcal{M}_\downarrow \cup \mathcal{C}_1) \cap \mathcal{H}_1^+$ is closed,
$\mathcal{M}_\downarrow \cap (\mathcal{H}_1^+)^c$ is open, and
$\partial \mathcal{M}_\downarrow$ and $(\mathcal{M}_\downarrow)^\circ$ coincide with
$\partial \mathcal{M}^\uparrow$ and $(\mathcal{M}^\uparrow)^\circ$. -/
theorem innerApprox_boundary_part2 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r ≤ L / (2 * σ₂)) :
    IsClosed ((innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∪
        seamSet1 r σ₁ σ₂ L) ∩ halfSpacePlus (lambda1 r σ₁ σ₂ L)) ∧
      IsOpen (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∩
        (halfSpacePlus (lambda1 r σ₁ σ₂ L))ᶜ) ∧
      frontier (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        (Metric.sphere (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
          algBoundarySet r σ₁ σ₂ L ∪ {canonicalX1 r} ∧
      interior (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        (Metric.ball (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
          (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
            halfSpaceMinus (lambda1 r σ₁ σ₂ L)) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  have hr_sum := r_lt_sum_of_le_half2 hσ₁ hL hr_hi
  obtain ⟨heq, hlo, hhi⟩ := innerApprox_sandwich_of_lt (n := n) hr hr_sum
  obtain ⟨hf, hi⟩ := sandwich_part2 hσ₁ hσ₂ hL hr_lo hr_hi hlo hhi
  refine ⟨by rw [innerApprox_union_seamSet1_inter_eq hσ₁ hσ₂ hL hr_lo hr_sum]
             exact isClosed_closedBall.inter (isClosed_halfSpacePlus _),
    ?_, hf, hi⟩
  have hEq : innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∩
      (halfSpacePlus (lambda1 r σ₁ σ₂ L))ᶜ =
      interior (innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) ∩
        (halfSpacePlus (lambda1 r σ₁ σ₂ L))ᶜ := by
    rw [hi, heq]; ext x; simp only [mem_inter_iff, mem_union, mem_compl_iff, mem_halfSpacePlus_iff,
      mem_halfSpaceMinus_iff, not_le]
    exact ⟨fun ⟨hS, hlt⟩ ↦ ⟨Or.inr ⟨hS, hlt.le⟩, hlt⟩,
      fun ⟨h, hlt⟩ ↦ ⟨h.elim (fun ⟨_, hgt⟩ ↦ by linarith) And.left, hlt⟩⟩
  rw [hEq]; exact isOpen_interior.inter (isClosed_halfSpacePlus _).isOpen_compl

/-- Theorem 5.4 (`thm: down BD`, part (iii)): for
$\frac{L}{2\sigma_2} < r < \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$ with
$\sigma_2 \le \sigma_1$, $(\mathcal{M}_\downarrow \cup \mathcal{C}_1) \cap \mathcal{H}_1^+$ and
$(\mathcal{M}_\downarrow \cup \mathcal{C}_2) \cap \mathcal{H}_2^-$ are closed,
$\mathcal{M}_\downarrow \cap (\mathcal{H}_1^+ \cup \mathcal{H}_2^-)^c$ is open, and
$\partial \mathcal{M}_\downarrow$ and $(\mathcal{M}_\downarrow)^\circ$ coincide with
$\partial \mathcal{M}^\uparrow$ and $(\mathcal{M}^\uparrow)^\circ$. -/
theorem innerApprox_boundary_part3 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) (hσ : σ₂ ≤ σ₁)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    IsClosed ((innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∪
        seamSet1 r σ₁ σ₂ L) ∩ halfSpacePlus (lambda1 r σ₁ σ₂ L)) ∧
      IsClosed ((innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∪
        seamSet2 r σ₁ σ₂ L) ∩ halfSpaceMinus (lambda2 r σ₁ σ₂ L)) ∧
      IsOpen (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∩
        (halfSpacePlus (lambda1 r σ₁ σ₂ L) ∪ halfSpaceMinus (lambda2 r σ₁ σ₂ L))ᶜ) ∧
      frontier (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        (Metric.sphere (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
          (Metric.sphere (canonicalX2 r) (L / σ₂) ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ) ∪
          algBoundarySet r σ₁ σ₂ L ∧
      interior (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        (Metric.ball (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
          (Metric.ball (canonicalX2 r) (L / σ₂) ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ) ∪
          (strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∩
            (halfSpaceMinus (lambda1 r σ₁ σ₂ L) ∩ halfSpacePlus (lambda2 r σ₁ σ₂ L))) := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  have hr_lo1 : L / (2 * σ₁) < r :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left hL.le (by positivity) (by linarith)) hr_lo
  obtain ⟨heq, hlo, hhi⟩ := innerApprox_sandwich_of_lt (n := n) hr hr_hi
  obtain ⟨hf, hi⟩ := sandwich_part3 hσ₁ hσ₂ hL hσ hr_lo hr_hi hlo hhi
  refine ⟨by rw [innerApprox_union_seamSet1_inter_eq hσ₁ hσ₂ hL hr_lo1 hr_hi]
             exact isClosed_closedBall.inter (isClosed_halfSpacePlus _),
    by rw [innerApprox_union_seamSet2_inter_eq hσ₁ hσ₂ hL hr_lo hr_hi]
       exact isClosed_closedBall.inter (isClosed_halfSpaceMinus _), ?_, hf, hi⟩
  have hEq : innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∩
      (halfSpacePlus (lambda1 r σ₁ σ₂ L) ∪ halfSpaceMinus (lambda2 r σ₁ σ₂ L))ᶜ =
      interior (innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L) ∩
        (halfSpacePlus (lambda1 r σ₁ σ₂ L) ∪ halfSpaceMinus (lambda2 r σ₁ σ₂ L))ᶜ := by
    rw [hi, heq]; ext x; simp only [mem_inter_iff, mem_union, mem_compl_iff, mem_halfSpacePlus_iff,
      mem_halfSpaceMinus_iff, not_or, not_le]
    exact ⟨fun ⟨hS, hlt1, hgt2⟩ ↦ ⟨Or.inr ⟨hS, hlt1.le, hgt2.le⟩, hlt1, hgt2⟩,
      fun ⟨h, hlt1, hgt2⟩ ↦ ⟨h.elim (fun h' ↦ h'.elim (fun ⟨_, hgt1⟩ ↦ by linarith)
        (fun ⟨_, hlt2⟩ ↦ by linarith)) And.left, hlt1, hgt2⟩⟩
  rw [hEq]
  exact isOpen_interior.inter
    ((isClosed_halfSpacePlus _).union (isClosed_halfSpaceMinus _)).isOpen_compl

/-- Theorem 5.4 (`thm: down BD`, part (iv)): if
$r = \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$, then
$\mathcal{M}_\downarrow$ equals $\{(\frac{L}{2}(\frac{1}{\sigma_1} - \frac{1}{\sigma_2}),
\mathbf{0})\}$. -/
theorem innerApprox_eq_singleton_part4 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr : r = (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L =
      {((L / 2) * (1 / σ₁ - 1 / σ₂)) • unitVecE1 n} := by
  have hr_pos : 0 < r := by rw [hr]; positivity
  obtain ⟨_, htan⟩ := part4_closedBalls_and_tangent (n := n) hσ₁ hσ₂ hL hr
  exact Subset.antisymm (outerApprox_eq_singleton_part4 (n := n) hσ₁ hσ₂ hL hr ▸
    (innerApprox_subset_solutionRegion (canonicalX1_ne_canonicalX2 hr_pos) hσ₁ hσ₂ hL).trans
      (solutionRegion_subset_outerApprox (canonicalX1_ne_canonicalX2 hr_pos) hσ₁ hσ₂ hL))
    (singleton_subset_iff.mpr (Or.inr htan))

/-- Theorem 5.4 (`thm: down BD`, part (v)): if
$r > \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$, then
$\mathcal{M}_\downarrow = \emptyset$. -/
theorem innerApprox_eq_empty_part5 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr : (L / 2) * (1 / σ₁ + 1 / σ₂) < r) :
    innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L = ∅ := by
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  exact eq_empty_of_subset_empty (outerApprox_eq_empty_part5 (n := n) hσ₁ hσ₂ hL hr ▸
    (innerApprox_subset_solutionRegion (canonicalX1_ne_canonicalX2 hr_pos) hσ₁ hσ₂ hL).trans
      (solutionRegion_subset_outerApprox (canonicalX1_ne_canonicalX2 hr_pos) hσ₁ hσ₂ hL))

end Theorem5_4

section Section6SolutionRegion

/-- Proposition 6.1 (`prop: M inclusion`): the potential solution region is sandwiched between
the inner and outer approximations, $\mathcal{M}_\downarrow \subseteq \mathcal{M} \subseteq
\mathcal{M}^\uparrow$. -/
theorem innerApprox_subset_solutionRegion_subset_outerApprox {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    innerApprox x₁Star x₂Star σ₁ σ₂ L ⊆ solutionRegion x₁Star x₂Star σ₁ σ₂ L ∧
      solutionRegion x₁Star x₂Star σ₁ σ₂ L ⊆ outerApprox x₁Star x₂Star σ₁ σ₂ L :=
  ⟨innerApprox_subset_solutionRegion hne hσ₁ hσ₂ hL,
    solutionRegion_subset_outerApprox hne hσ₁ hσ₂ hL⟩

private lemma closure_eq_interior_union_frontier' {X : Type*} [TopologicalSpace X] (s : Set X) :
    closure s = interior s ∪ frontier s := by
  classical
  ext x; simp only [mem_union, frontier, Set.mem_sdiff]
  exact ⟨fun h ↦ if hi : x ∈ interior s then Or.inl hi else Or.inr ⟨h, hi⟩,
    fun h ↦ h.elim (fun hi ↦ subset_closure (interior_subset hi)) And.left⟩

private lemma interior_and_closure_canonical {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) (hσ : σ₂ ≤ σ₁) :
    interior (solutionRegion (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        interior (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) ∧
      interior (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        interior (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) ∧
      closure (solutionRegion (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        closure (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) ∧
      closure (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        closure (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) := by
  obtain ⟨hlo, hhi⟩ := innerApprox_subset_solutionRegion_subset_outerApprox
    (canonicalX1_ne_canonicalX2 (n := n) hr) hσ₁ hσ₂ hL
  have from_eqs :
      interior (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        interior (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) →
      frontier (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        frontier (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) →
      interior (solutionRegion (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
          interior (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) ∧
        interior (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
          interior (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) ∧
        closure (solutionRegion (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
          closure (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) ∧
        closure (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
          closure (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) := fun hi hf ↦ by
    have hcl_oi : closure (outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
        closure (innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) := by
      rw [closure_eq_interior_union_frontier', closure_eq_interior_union_frontier', hi, hf]
    exact ⟨Subset.antisymm (interior_mono hhi) (hi ▸ interior_mono hlo), hi,
      Subset.antisymm (closure_mono hhi) (hcl_oi ▸ closure_mono hlo), hcl_oi⟩
  by_cases h1 : r ≤ L / (2 * σ₁)
  · obtain ⟨_, hfo, _, hio⟩ := outerApprox_boundary_part1 (n := n) hr hσ₁ hσ₂ hL hσ h1
    obtain ⟨_, hfi, hii⟩ := innerApprox_boundary_part1 (n := n) hr hσ₁ hσ₂ hL hσ h1
    exact from_eqs (hio.trans hii.symm) (hfo.trans hfi.symm)
  push Not at h1
  by_cases h2 : r ≤ L / (2 * σ₂)
  · obtain ⟨_, hfo, hio, _⟩ := outerApprox_boundary_part2 (n := n) hσ₁ hσ₂ hL h1 h2
    obtain ⟨_, _, hfi, hii⟩ := innerApprox_boundary_part2 (n := n) hσ₁ hσ₂ hL h1 h2
    exact from_eqs (hio.trans hii.symm) (hfo.trans hfi.symm)
  push Not at h2
  rcases lt_trichotomy r ((L / 2) * (1 / σ₁ + 1 / σ₂)) with h3 | h4 | h5
  · obtain ⟨_, hfo, hio⟩ := outerApprox_boundary_part3 (n := n) hσ₁ hσ₂ hL hσ h2 h3
    obtain ⟨_, _, _, hfi, hii⟩ := innerApprox_boundary_part3 (n := n) hσ₁ hσ₂ hL hσ h2 h3
    exact from_eqs (hio.trans hii.symm) (hfo.trans hfi.symm)
  · have hEq : innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L =
        outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L := by
      rw [innerApprox_eq_singleton_part4 hσ₁ hσ₂ hL h4,
        outerApprox_eq_singleton_part4 hσ₁ hσ₂ hL h4]
    rw [Subset.antisymm hhi (hEq ▸ hlo), hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
  · have hEq : innerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L =
        outerApprox (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L := by
      rw [innerApprox_eq_empty_part5 hσ₁ hσ₂ hL h5, outerApprox_eq_empty_part5 hσ₁ hσ₂ hL h5]
    rw [Subset.antisymm hhi (hEq ▸ hlo), hEq]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 6.2 (`thm: boundary M`, interiors and closures): for any distinct $x_1^*, x_2^* \in
\mathbb{R}^n$ and $\sigma_1, \sigma_2, L > 0$, the interiors and closures of $\mathcal{M}$,
$\mathcal{M}^\uparrow$, and $\mathcal{M}_\downarrow$ all coincide. -/
theorem interior_and_closure_solutionRegion_eq {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    interior (solutionRegion x₁Star x₂Star σ₁ σ₂ L) =
        interior (outerApprox x₁Star x₂Star σ₁ σ₂ L) ∧
      interior (outerApprox x₁Star x₂Star σ₁ σ₂ L) =
        interior (innerApprox x₁Star x₂Star σ₁ σ₂ L) ∧
      closure (solutionRegion x₁Star x₂Star σ₁ σ₂ L) =
        closure (outerApprox x₁Star x₂Star σ₁ σ₂ L) ∧
      closure (outerApprox x₁Star x₂Star σ₁ σ₂ L) =
        closure (innerApprox x₁Star x₂Star σ₁ σ₂ L) := by
  have : NeZero n := ⟨fun h ↦ by subst h; exact hne (Subsingleton.elim _ _)⟩
  have reduce : ∀ {a b : EuclideanSpace ℝ (Fin n)} {s₁ s₂ : ℝ},
      a ≠ b → 0 < s₁ → 0 < s₂ → s₂ ≤ s₁ →
      interior (solutionRegion a b s₁ s₂ L) = interior (outerApprox a b s₁ s₂ L) ∧
      interior (outerApprox a b s₁ s₂ L) = interior (innerApprox a b s₁ s₂ L) ∧
      closure (solutionRegion a b s₁ s₂ L) = closure (outerApprox a b s₁ s₂ L) ∧
      closure (outerApprox a b s₁ s₂ L) = closure (innerApprox a b s₁ s₂ L) := by
    intro a b s₁ s₂ hab hs₁ hs₂ hs
    obtain ⟨hr, U, v, hU1, hU2⟩ := exists_affine_isometry_to_canonical hab
    generalize ‖b - a‖ / 2 = r at hr hU1 hU2
    let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      U.toHomeomorph.trans (Homeomorph.addRight v)
    have he : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun y ↦ U y + v := rfl
    have hM := (he ▸ solutionRegion_comp_isometry U v (canonicalX1 r) (canonicalX2 r) s₁ s₂ L)
    have hO := (he ▸ outerApprox_comp_isometry U v (canonicalX1 r) (canonicalX2 r) s₁ s₂ L)
    have hI := (he ▸ innerApprox_comp_isometry U v (canonicalX1 r) (canonicalX2 r) s₁ s₂ L)
    rw [hU1, hU2] at hM hO hI
    obtain ⟨hi1, hi2, hc1, hc2⟩ := interior_and_closure_canonical (n := n) hr hs₁ hs₂ hL hs
    exact ⟨by rw [← hM, ← hO, ← e.image_interior, ← e.image_interior, hi1],
      by rw [← hO, ← hI, ← e.image_interior, ← e.image_interior, hi2],
      by rw [← hM, ← hO, ← e.image_closure, ← e.image_closure, hc1],
      by rw [← hO, ← hI, ← e.image_closure, ← e.image_closure, hc2]⟩
  rcases le_total σ₂ σ₁ with hle | hle
  · exact reduce hne hσ₁ hσ₂ hle
  · rw [solutionRegion_swap, outerApprox_swap, innerApprox_swap]
    exact reduce hne.symm hσ₂ hσ₁ hle

/-- Theorem 6.2 (`thm: boundary M`): for any distinct $x_1^*, x_2^* \in \mathbb{R}^n$ and
$\sigma_1, \sigma_2, L > 0$, $\partial \mathcal{M} = \partial \mathcal{M}^\uparrow =
\partial \mathcal{M}_\downarrow$. -/
theorem frontier_solutionRegion_eq {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    frontier (solutionRegion x₁Star x₂Star σ₁ σ₂ L) =
        frontier (outerApprox x₁Star x₂Star σ₁ σ₂ L) ∧
      frontier (outerApprox x₁Star x₂Star σ₁ σ₂ L) =
        frontier (innerApprox x₁Star x₂Star σ₁ σ₂ L) := by
  obtain ⟨hi1, hi2, hc1, hc2⟩ := interior_and_closure_solutionRegion_eq hne hσ₁ hσ₂ hL
  exact ⟨by rw [frontier, frontier, hc1, hi1], by rw [frontier, frontier, hc2, hi2]⟩

/-- Equation (36) (`eqn: final M`, part (i)): for $0 < r \le \frac{L}{2\sigma_1}$ with
$\sigma_2 \le \sigma_1$, $\partial \mathcal{M} = \mathcal{T} \sqcup \{x_1^*, x_2^*\}$. -/
theorem solutionRegion_boundary_part1 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) (hσ : σ₂ ≤ σ₁)
    (hr1 : r ≤ L / (2 * σ₁)) :
    frontier (solutionRegion (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
      algBoundarySet r σ₁ σ₂ L ∪ {canonicalX1 r, canonicalX2 r} := by
  rw [(frontier_solutionRegion_eq (canonicalX1_ne_canonicalX2 hr) hσ₁ hσ₂ hL).1]
  exact (outerApprox_boundary_part1 hr hσ₁ hσ₂ hL hσ hr1).2.1

/-- Equation (36) (`eqn: final M`, part (ii)): for $\frac{L}{2\sigma_1} < r \le
\frac{L}{2\sigma_2}$, $\partial \mathcal{M} = (\partial \mathcal{B}_1 \cap (\mathcal{H}_1^-)^c)
\sqcup \mathcal{T} \sqcup \{x_1^*\}$. -/
theorem solutionRegion_boundary_part2 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr_lo : L / (2 * σ₁) < r) (hr_hi : r ≤ L / (2 * σ₂)) :
    frontier (solutionRegion (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
      (Metric.sphere (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
        algBoundarySet r σ₁ σ₂ L ∪ {canonicalX1 r} := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  rw [(frontier_solutionRegion_eq (canonicalX1_ne_canonicalX2 hr) hσ₁ hσ₂ hL).1]
  exact (outerApprox_boundary_part2 hσ₁ hσ₂ hL hr_lo hr_hi).2.1

/-- Equation (36) (`eqn: final M`, part (iii)): for
$\frac{L}{2\sigma_2} < r < \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$ with
$\sigma_2 \le \sigma_1$, $\partial \mathcal{M} =
(\partial \mathcal{B}_1 \cap (\mathcal{H}_1^-)^c) \sqcup
(\partial \mathcal{B}_2 \cap (\mathcal{H}_2^+)^c) \sqcup \mathcal{T}$. -/
theorem solutionRegion_boundary_part3 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) (hσ : σ₂ ≤ σ₁)
    (hr_lo : L / (2 * σ₂) < r) (hr_hi : r < (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    frontier (solutionRegion (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) =
      (Metric.sphere (canonicalX1 r) (L / σ₁) ∩ (halfSpaceMinus (lambda1 r σ₁ σ₂ L))ᶜ) ∪
        (Metric.sphere (canonicalX2 r) (L / σ₂) ∩ (halfSpacePlus (lambda2 r σ₁ σ₂ L))ᶜ) ∪
        algBoundarySet r σ₁ σ₂ L := by
  have hr : 0 < r := lt_trans (div_pos hL (by positivity)) hr_lo
  rw [(frontier_solutionRegion_eq (canonicalX1_ne_canonicalX2 hr) hσ₁ hσ₂ hL).1]
  exact (outerApprox_boundary_part3 hσ₁ hσ₂ hL hσ hr_lo hr_hi).2.1

/-- Equation (36) (`eqn: final M`, part (iv)): if
$r = \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$, then
$\mathcal{M} = \{(\frac{L}{2}(\frac{1}{\sigma_1} - \frac{1}{\sigma_2}), \mathbf{0})\}$. -/
theorem solutionRegion_eq_singleton_part4 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr : r = (L / 2) * (1 / σ₁ + 1 / σ₂)) :
    solutionRegion (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L =
      {((L / 2) * (1 / σ₁ - 1 / σ₂)) • unitVecE1 n} := by
  have hr_pos : 0 < r := by rw [hr]; positivity
  obtain ⟨hlo, hhi⟩ := innerApprox_subset_solutionRegion_subset_outerApprox
    (canonicalX1_ne_canonicalX2 (n := n) hr_pos) hσ₁ hσ₂ hL
  rw [innerApprox_eq_singleton_part4 hσ₁ hσ₂ hL hr] at hlo
  rw [outerApprox_eq_singleton_part4 hσ₁ hσ₂ hL hr] at hhi
  exact Subset.antisymm hhi hlo

/-- Equation (36) (`eqn: final M`, part (v)): if
$r > \frac{L}{2}(\frac{1}{\sigma_1} + \frac{1}{\sigma_2})$, then
$\mathcal{M} = \emptyset$. -/
theorem solutionRegion_eq_empty_part5 {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr : (L / 2) * (1 / σ₁ + 1 / σ₂) < r) :
    solutionRegion (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L = ∅ := by
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  exact eq_empty_of_subset_empty (outerApprox_eq_empty_part5 (n := n) hσ₁ hσ₂ hL hr ▸
    solutionRegion_subset_outerApprox (canonicalX1_ne_canonicalX2 hr_pos) hσ₁ hσ₂ hL)

end Section6SolutionRegion

section NonVacuity

private lemma zero_mem_interior_solutionRegion {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    (hr : 0 < r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hr1 : r < L / σ₁) (hr2 : r < L / σ₂) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (solutionRegion (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L) := by
  have hd1 : ‖(0 : EuclideanSpace ℝ (Fin n)) - canonicalX1 r‖ = r := by
    rw [zero_sub, norm_neg, canonicalX1_def, norm_smul, norm_unitVecE1, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos hr]
  have hd2 : ‖(0 : EuclideanSpace ℝ (Fin n)) - canonicalX2 r‖ = r := by
    rw [zero_sub, norm_neg, canonicalX2_def, norm_smul, norm_unitVecE1, mul_one,
      Real.norm_of_nonneg hr.le]
  have hb1 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (canonicalX1 r) (L / σ₁) := by
    rw [mem_ball, dist_eq_norm, hd1]; exact hr1
  have hb2 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (canonicalX2 r) (L / σ₂) := by
    rw [mem_ball, dist_eq_norm, hd2]; exact hr2
  have hne1 : (0 : EuclideanSpace ℝ (Fin n)) ≠ canonicalX1 r := fun h ↦ by
    rw [h, sub_self, norm_zero] at hd1; linarith
  have hne2 : (0 : EuclideanSpace ℝ (Fin n)) ≠ canonicalX2 r := fun h ↦ by
    rw [h, sub_self, norm_zero] at hd2; linarith
  have hφ := varphiGap_pos_of_tailVec_zero hr hσ₁ hσ₂ hL hne1 hne2 hb1 hb2 tailVec_zero
    (by simp only [PiLp.zero_apply, Left.neg_neg_iff]; exact hr)
    (by simp only [PiLp.zero_apply]; exact hr)
  have hS : (0 : EuclideanSpace ℝ (Fin n)) ∈
      strictAngleSet (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
    ⟨mem_validDomain_iff.mpr ⟨⟨ball_subset_closedBall hb1, ball_subset_closedBall hb2⟩,
      hne1, hne2⟩, by rw [varphiGap_def] at hφ; linarith⟩
  have hsub : strictAngleSet (canonicalX1 (n := n) r) (canonicalX2 r) σ₁ σ₂ L ∩
      (Metric.ball (canonicalX1 r) (L / σ₁) ∩ Metric.ball (canonicalX2 r) (L / σ₂)) ⊆
      solutionRegion (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L :=
    fun _ hx ↦ innerApprox_subset_solutionRegion (canonicalX1_ne_canonicalX2 hr) hσ₁ hσ₂ hL
      (Or.inl hx.1)
  exact mem_interior.mpr ⟨_, hsub, isOpen_strictAngleSet_inter_balls hr, hS, hb1, hb2⟩

/-- Intended-domain non-vacuity witness matching Figures 1, 3, and 5 ($\sigma_1 = 3/2$,
$\sigma_2 = 1$, $L = 10$ in $\mathbb{R}^2$) across all five $r$-regimes. -/
theorem nonvacuity_figure_regimes :
    (frontier (solutionRegion (canonicalX1 (n := 2) 2) (canonicalX2 2) (3 / 2) 1 10) =
        algBoundarySet 2 (3 / 2) 1 10 ∪ {canonicalX1 2, canonicalX2 2} ∧
      (interior (solutionRegion (canonicalX1 (n := 2) 2) (canonicalX2 2) (3 / 2) 1 10)).Nonempty) ∧
    (frontier (solutionRegion (canonicalX1 (n := 2) 4) (canonicalX2 4) (3 / 2) 1 10) =
        (Metric.sphere (canonicalX1 4) (10 / (3 / 2)) ∩
          (halfSpaceMinus (lambda1 4 (3 / 2) 1 10))ᶜ) ∪
          algBoundarySet 4 (3 / 2) 1 10 ∪ {canonicalX1 4} ∧
      (interior (solutionRegion (canonicalX1 (n := 2) 4) (canonicalX2 4) (3 / 2) 1 10)).Nonempty) ∧
    (frontier (solutionRegion (canonicalX1 (n := 2) 6) (canonicalX2 6) (3 / 2) 1 10) =
        (Metric.sphere (canonicalX1 6) (10 / (3 / 2)) ∩
          (halfSpaceMinus (lambda1 6 (3 / 2) 1 10))ᶜ) ∪
          (Metric.sphere (canonicalX2 6) (10 / 1) ∩
            (halfSpacePlus (lambda2 6 (3 / 2) 1 10))ᶜ) ∪
          algBoundarySet 6 (3 / 2) 1 10 ∧
      (interior (solutionRegion (canonicalX1 (n := 2) 6) (canonicalX2 6) (3 / 2) 1 10)).Nonempty) ∧
    solutionRegion (canonicalX1 (n := 2) (25 / 3)) (canonicalX2 (25 / 3)) (3 / 2) 1 10 =
      {(-5 / 3 : ℝ) • unitVecE1 2} ∧
    solutionRegion (canonicalX1 (n := 2) 10) (canonicalX2 10) (3 / 2) 1 10 = ∅ := by
  refine ⟨⟨solutionRegion_boundary_part1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
      ⟨0, zero_mem_interior_solutionRegion (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)⟩⟩,
    ⟨solutionRegion_boundary_part2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
      ⟨0, zero_mem_interior_solutionRegion (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)⟩⟩,
    ⟨solutionRegion_boundary_part3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
      ⟨0, zero_mem_interior_solutionRegion (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)⟩⟩,
    ?_, solutionRegion_eq_empty_part5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have h4 := solutionRegion_eq_singleton_part4 (n := 2) (r := 25 / 3) (σ₁ := 3 / 2) (σ₂ := 1)
    (L := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hval : (10 / 2 : ℝ) * (1 / (3 / 2) - 1 / 1) = -5 / 3 := by norm_num
  rw [hval] at h4; exact h4

end NonVacuity

end Papers.arxiv_2305_13134
