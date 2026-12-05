module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "A method for finding a
   solution to the nonsmooth differential inclusion of a special structure", arXiv:2305.01781,
   https://arxiv.org/abs/2305.01781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2305_01781.InclusionProblem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Support Functions, Variational Reduction, and Trajectory Reconstruction

Sliding-mode control motivation (Section 3), support-function and interval characterizations
(Sections 4 and 6), Euclidean distance formula and sphere-maximizer uniqueness (Remark 4.1 and
Section 5), and variational reduction and trajectory reconstruction (Section 4) for
`arXiv:2305.01781v1`.

## Main declarations

* `Papers.arxiv_2305_01781.slidingControlSet_eq_Icc`,
  `Papers.arxiv_2305_01781.slidingSystem_mem_rhsSpecialSet`: sliding-mode controls.
* `Papers.arxiv_2305_01781.rhsSpecialCoordSet_eq_Icc`,
  `Papers.arxiv_2305_01781.supportFun_rhsSpecialCoordSet`,
  `Papers.arxiv_2305_01781.contDiffAt_supportFun_rhsSpecialCoordSet`,
  `Papers.arxiv_2305_01781.rhsGeneralCoordSet_eq_Icc`,
  `Papers.arxiv_2305_01781.supportFun_rhsGeneralCoordSet`,
  `Papers.arxiv_2305_01781.supportFun_convexHull_three_coords`: compact intervals, support
  functions, $C^1$ regularity, and three-coordinate convex hull.
* `Papers.arxiv_2305_01781.hGeneralCoord_eq_infDist`,
  `Papers.arxiv_2305_01781.hSpecialCoord_eq_infDist`,
  `Papers.arxiv_2305_01781.existsUnique_sphere_maximizer_of_hGeneralCoord_pos`,
  `Papers.arxiv_2305_01781.eventually_sphere_maximizer_of_hGeneralCoord_pos`: Remark 4.1
  distance formula and unique locally constant $S_1$ maximizer when $h_i(x, z) > 0$.
* `Papers.arxiv_2305_01781.totalGeneral_eq_zero_iff_isGeneralBVPSolution`,
  `Papers.arxiv_2305_01781.totalSpecial_eq_zero_iff_isSpecialBVPSolution`,
  `Papers.arxiv_2305_01781.isGeneralBVPSolution_reconstruct_of_totalGeneral_eq_zero`,
  `Papers.arxiv_2305_01781.isSpecialBVPSolution_reconstruct_of_totalSpecial_eq_zero`: variational
  equivalence and trajectory reconstruction (`\label{3.11''}`–`\label{3.16}`).

## Source correspondence & errata

* `template.tex:173–220`, `227–339`, `398`, `448–458`. Source discrepancies: None in this module.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

/-! ### Sliding-mode control motivation and support-function characterizations -/

private lemma supportFun_Icc {a b : ℝ} (hab : a ≤ b) (ψ : ℝ) :
    Convex.supportFun (Icc a b) ψ = max (a * ψ) (b * ψ) := by
  have hne := nonempty_Icc.mpr hab; have hbdd := Metric.isBounded_Icc a b
  refine le_antisymm ((Convex.supportFun_le_iff hne hbdd).mpr fun y hy ↦ ?_) (max_le ?_ ?_)
  · change ψ * y ≤ max (a * ψ) (b * ψ)
    rcases le_or_gt 0 ψ with hψ | hψ
    · exact (by nlinarith [hy.2] : ψ * y ≤ b * ψ).trans (le_max_right _ _)
    · exact (by nlinarith [hy.1] : ψ * y ≤ a * ψ).trans (le_max_left _ _)
  · simpa [mul_comm] using Convex.inner_le_supportFun hbdd (left_mem_Icc.mpr hab) ψ
  · simpa [mul_comm] using Convex.inner_le_supportFun hbdd (right_mem_Icc.mpr hab) ψ

section SpecialSupport
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ) (i : Fin n)

/-- Closed-interval form of $F_i(x)$ when $0 \le \overline a_i$ (`template.tex:234–243`). -/
theorem rhsSpecialCoordSet_eq_Icc (ha : 0 ≤ aBar i) (x : PhaseVec n) :
    rhsSpecialCoordSet A aBar i x = Icc (matrixRowDot A i x - aBar i * phaseL1Norm x)
      (matrixRowDot A i x + aBar i * phaseL1Norm x) := by
  have hL := phaseL1Norm_nonneg x; rw [rhsSpecialCoordSet_def]; ext y
  refine ⟨fun ⟨u, ⟨hu₁, hu₂⟩, hy⟩ ↦ hy ▸ ⟨by nlinarith, by nlinarith⟩, fun ⟨hy₁, hy₂⟩ ↦ ?_⟩
  rcases hL.eq_or_lt with hL0 | hLpos
  · rw [← hL0] at hy₁ hy₂ ⊢; exact ⟨0, ⟨by linarith, by linarith⟩, by linarith⟩
  · refine ⟨(y - matrixRowDot A i x) / phaseL1Norm x,
      ⟨(le_div_iff₀ hLpos).mpr (by linarith), (div_le_iff₀ hLpos).mpr (by linarith)⟩, ?_⟩
    rw [div_mul_cancel₀ _ hLpos.ne']; ring

theorem nonempty_rhsSpecialCoordSet (ha : 0 ≤ aBar i) (x : PhaseVec n) :
    (rhsSpecialCoordSet A aBar i x).Nonempty := by
  rw [rhsSpecialCoordSet_eq_Icc A aBar i ha x]
  exact nonempty_Icc.mpr (by nlinarith [phaseL1Norm_nonneg x])

theorem isCompact_rhsSpecialCoordSet (ha : 0 ≤ aBar i) (x : PhaseVec n) :
    IsCompact (rhsSpecialCoordSet A aBar i x) :=
  (rhsSpecialCoordSet_eq_Icc A aBar i ha x) ▸ isCompact_Icc

theorem convex_rhsSpecialCoordSet (ha : 0 ≤ aBar i) (x : PhaseVec n) :
    Convex ℝ (rhsSpecialCoordSet A aBar i x) :=
  (rhsSpecialCoordSet_eq_Icc A aBar i ha x) ▸ convex_Icc _ _

/-- Support function $c(F_i(x), \psi) = \psi A_i x + \overline a_i |x| |\psi|$
(`template.tex:249`). -/
theorem supportFun_rhsSpecialCoordSet (ha : 0 ≤ aBar i) (x : PhaseVec n) (ψ : ℝ) :
    Convex.supportFun (rhsSpecialCoordSet A aBar i x) ψ =
      ψ * matrixRowDot A i x + aBar i * phaseL1Norm x * |ψ| := by
  have hr : 0 ≤ aBar i * phaseL1Norm x := mul_nonneg ha (phaseL1Norm_nonneg x)
  rw [rhsSpecialCoordSet_eq_Icc A aBar i ha x, supportFun_Icc (by linarith)]
  rcases le_or_gt 0 ψ with hψ | hψ
  · rw [abs_of_nonneg hψ, max_eq_right (by nlinarith)]; ring
  · rw [abs_of_neg hψ, max_eq_left (by nlinarith)]; ring

/-- $C^1$ regularity of $y \mapsto c(F_i(y), \psi)$ away from $x_j = 0$ (`template.tex:260`). -/
theorem contDiffAt_supportFun_rhsSpecialCoordSet (ha : 0 ≤ aBar i) {x : PhaseVec n}
    (hx : ∀ j : Fin n, x j ≠ 0) (ψ : ℝ) :
    ContDiffAt ℝ 1
      (fun y : PhaseVec n ↦ Convex.supportFun (rhsSpecialCoordSet A aBar i y) ψ) x := by
  let L : Fin n → PhaseVec n →L[ℝ] ℝ := fun j ↦ EuclideanSpace.proj j
  have hfun : (fun y : PhaseVec n ↦ Convex.supportFun (rhsSpecialCoordSet A aBar i y) ψ) =
      fun y ↦ ψ * (∑ j : Fin n, A i j * L j y) + aBar i * (∑ j : Fin n, |y j|) * |ψ| := by
    ext y; rw [supportFun_rhsSpecialCoordSet A aBar i ha y ψ, matrixRowDot_def, phaseL1Norm_def]
    rfl
  have habs : ∀ j : Fin n, ContDiffAt ℝ 1 (fun y : PhaseVec n ↦ |y j|) x := fun j ↦ by
    rcases lt_trichotomy (x j) 0 with hlt | heq | hgt
    · exact (L j).contDiff.contDiffAt.neg.congr_of_eventuallyEq <| by
        filter_upwards [(L j).continuous.tendsto x (gt_mem_nhds hlt)] with y hy using abs_of_neg hy
    · exact absurd heq (hx j)
    · exact (L j).contDiff.contDiffAt.congr_of_eventuallyEq <| by
        filter_upwards [(L j).continuous.tendsto x (lt_mem_nhds hgt)] with y hy using abs_of_pos hy
  rw [hfun]; exact (contDiffAt_const.mul (ContDiffAt.sum fun j _ ↦
      contDiffAt_const.mul (L j).contDiff.contDiffAt)).add
    ((contDiffAt_const.mul (ContDiffAt.sum fun j _ ↦ habs j)).mul contDiffAt_const)

end SpecialSupport

/-- Convexified control set $U_i(x) = [-\overline a_i |x|, \overline a_i |x|]$
(`template.tex:217`). -/
theorem slidingControlSet_eq_Icc {n m : ℕ} (aBar : Fin m → ℝ) (i : Fin m)
    (ha : 0 ≤ aBar i) (x : PhaseVec n) :
    slidingControlSet aBar i x = Icc (-aBar i * phaseL1Norm x) (aBar i * phaseL1Norm x) := by
  rw [slidingControlSet_def, convexHull_pair, segment_eq_Icc (by nlinarith [phaseL1Norm_nonneg x])]

private lemma sum_slidingInputMatrix_mul {n m : ℕ} (u : Fin m → ℝ) (i : Fin n) :
    (∑ j : Fin m, slidingInputMatrix n m i j * u j) =
      if hi : (i : ℕ) < m then u ⟨i, hi⟩ else 0 := by
  split_ifs with hi
  · refine (Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj ↦ ?_)
      fun h ↦ absurd (Finset.mem_univ _) h).trans (by simp [slidingInputMatrix_apply])
    simp [slidingInputMatrix_apply, show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [slidingInputMatrix_apply, show (i : ℕ) ≠ j by omega]

/-- Velocities of under gain or convexified controls belong to
`rhsSpecialSet A aBar x` (`template.tex:173–220`). -/
theorem slidingSystem_mem_rhsSpecialSet {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aLow aBar : Fin n → ℝ) (ha : ∀ i : Fin n, 0 ≤ aLow i ∧ aLow i ≤ aBar i)
    (ha_tail : ∀ i : Fin n, m ≤ (i : ℕ) → aBar i = 0) (x : PhaseVec n) (u : Fin m → ℝ)
    (hu : ∀ j : Fin m,
      (∃ α ∈ Icc (aLow ⟨j, j.2.trans_le hm⟩) (aBar ⟨j, j.2.trans_le hm⟩),
        ∃ σ ∈ Icc (-1 : ℝ) 1, u j = -α * phaseL1Norm x * σ) ∨
      u j ∈ slidingControlSet (fun q : Fin m ↦ aBar ⟨q, q.2.trans_le hm⟩) j x) :
    (WithLp.toLp 2 fun i : Fin n ↦
      matrixRowDot A i x + ∑ j : Fin m, slidingInputMatrix n m i j * u j) ∈
      rhsSpecialSet A aBar x := by
  have haBar : ∀ i : Fin n, 0 ≤ aBar i := fun i ↦ (ha i).1.trans (ha i).2
  rw [rhsSpecialSet_def]; intro i; rw [rhsSpecialCoordSet_eq_Icc A aBar i (haBar i) x]
  change matrixRowDot A i x + (∑ j : Fin m, slidingInputMatrix n m i j * u j) ∈ _
  rw [sum_slidingInputMatrix_mul u i]; split_ifs with hi
  · rcases hu ⟨i, hi⟩ with ⟨α, ⟨hα₁, hα₂⟩, σ, ⟨hσ₁, hσ₂⟩, huj⟩ | huj
    · rw [huj]; have hL := phaseL1Norm_nonneg x
      have h1 := mul_nonneg ((ha i).1.trans hα₁) hL
      have h2 := mul_le_mul_of_nonneg_right hα₂ hL
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [slidingControlSet_eq_Icc (fun q : Fin m ↦ aBar ⟨q, q.2.trans_le hm⟩) ⟨i, hi⟩
        (haBar i) x] at huj
      exact ⟨by linarith [huj.1], by linarith [huj.2]⟩
  · simp [ha_tail i (not_lt.mp hi)]

/-! ### General Section 6 support functions, distance formula, and unique sphere maximizer -/

private lemma infDist_Icc_eq {a b y : ℝ} (hab : a ≤ b) :
    Metric.infDist y (Icc a b) = max 0 (max (y - b) (a - y)) := by
  refine le_antisymm ?_ ?_
  · rcases lt_or_ge y a with hya | hay
    · refine (Metric.infDist_le_dist_of_mem (left_mem_Icc.mpr hab)).trans ?_
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_right 0 (max (y - b) (a - y)), le_max_right (y - b) (a - y)]
    · rcases lt_or_ge b y with hby | hyb
      · refine (Metric.infDist_le_dist_of_mem (right_mem_Icc.mpr hab)).trans ?_
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [le_max_right 0 (max (y - b) (a - y)), le_max_left (y - b) (a - y)]
      · exact (Metric.infDist_le_dist_of_mem (s := Icc a b) ⟨hay, hyb⟩).trans
          (by rw [dist_self]; exact le_max_left _ _)
  · obtain ⟨w, ⟨hwa, hwb⟩, hw_eq⟩ :=
      isCompact_Icc.exists_infDist_eq_dist (nonempty_Icc.mpr hab) y
    rw [hw_eq, Real.dist_eq]; exact max_le (abs_nonneg _)
      (max_le (by linarith [le_abs_self (y - w)]) (by linarith [neg_le_abs (y - w)]))

private lemma continuousAt_finset_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} {a : α} (hg : ∀ i ∈ s, ContinuousAt (g i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, g i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hg i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

section GeneralCoord
variable {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
  (aBar : Fin n → Fin r → ℝ) (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)

/-- Closed-interval form of `rhsGeneralCoordSet` (`template.tex:450–454`). -/
theorem rhsGeneralCoordSet_eq_Icc (i : Fin n) (x : PhaseVec n) :
    rhsGeneralCoordSet A k aBar f i x =
      Icc (-generalSupportCoord A k aBar f i x (-1)) (generalSupportCoord A k aBar f i x 1) := by
  ext y; rw [rhsGeneralCoordSet_def, mem_ofPred_eq, unitSphere_real_eq]
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

theorem generalSupportCoord_add_neg_one_nonneg (i : Fin n) (ha : ∀ j : Fin r, 0 ≤ aBar i j)
    (x : PhaseVec n) :
    0 ≤ generalSupportCoord A k aBar f i x 1 + generalSupportCoord A k aBar f i x (-1) := by
  rw [generalSupportCoord_def, generalSupportCoord_def]
  have hsum : 0 ≤ ∑ j : Fin r, (aBar i j *
      (Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ f i j p x * 1) +
      aBar i j * Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ f i j p x * (-1)) :=
    Finset.sum_nonneg fun j _ ↦ by
      rw [← mul_add]; refine mul_nonneg (ha j) ?_
      linarith [Finset.le_sup' (f := fun p : Fin (k j) ↦ f i j p x * 1) (Finset.mem_univ 0),
        Finset.le_sup' (f := fun p : Fin (k j) ↦ f i j p x * (-1)) (Finset.mem_univ 0)]
  rw [Finset.sum_add_distrib] at hsum; linarith

theorem nonempty_rhsGeneralCoordSet (i : Fin n) (ha : ∀ j : Fin r, 0 ≤ aBar i j) (x : PhaseVec n) :
    (rhsGeneralCoordSet A k aBar f i x).Nonempty := by
  rw [rhsGeneralCoordSet_eq_Icc]
  exact nonempty_Icc.mpr (by linarith [generalSupportCoord_add_neg_one_nonneg A k aBar f i ha x])

theorem isCompact_rhsGeneralCoordSet (i : Fin n) (x : PhaseVec n) :
    IsCompact (rhsGeneralCoordSet A k aBar f i x) :=
  (rhsGeneralCoordSet_eq_Icc A k aBar f i x) ▸ isCompact_Icc

theorem convex_rhsGeneralCoordSet (i : Fin n) (x : PhaseVec n) :
    Convex ℝ (rhsGeneralCoordSet A k aBar f i x) :=
  (rhsGeneralCoordSet_eq_Icc A k aBar f i x) ▸ convex_Icc _ _

private lemma generalSupportCoord_mul_nonneg (i : Fin n) (x : PhaseVec n) {c : ℝ} (hc : 0 ≤ c)
    (ψ : ℝ) :
    generalSupportCoord A k aBar f i x (c * ψ) = c * generalSupportCoord A k aBar f i x ψ := by
  rw [generalSupportCoord_def, generalSupportCoord_def, mul_add, Finset.mul_sum]
  congr 1; · ring
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ f i j p x * (c * ψ)) =
      c * Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ f i j p x * ψ := by
    refine le_antisymm (Finset.sup'_le _ _ fun p hp ↦ ?_) ?_
    · exact (by ring : f i j p x * (c * ψ) = c * (f i j p x * ψ)).trans_le
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun q ↦ f i j q x * ψ) hp) hc)
    · obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun q : Fin (k j) ↦ f i j q x * ψ)
      exact hp₀_eq ▸ (by ring : c * (f i j p₀ x * ψ) = f i j p₀ x * (c * ψ)).trans_le
        (Finset.le_sup' (f := fun q ↦ f i j q x * (c * ψ)) hp₀)
  rw [hsup]; ring

/-- Support-function recovery for `rhsGeneralCoordSet` (`template.tex:450–454`). -/
theorem supportFun_rhsGeneralCoordSet (i : Fin n) (ha : ∀ j : Fin r, 0 ≤ aBar i j)
    (x : PhaseVec n) (ψ : ℝ) :
    Convex.supportFun (rhsGeneralCoordSet A k aBar f i x) ψ =
      generalSupportCoord A k aBar f i x ψ := by
  have hsum := generalSupportCoord_add_neg_one_nonneg A k aBar f i ha x
  rw [rhsGeneralCoordSet_eq_Icc, supportFun_Icc (by linarith)]
  rcases le_or_gt 0 ψ with hψ | hψ
  · rw [max_eq_right (by nlinarith)]
    simpa [mul_comm] using (generalSupportCoord_mul_nonneg A k aBar f i x hψ 1).symm
  · rw [max_eq_left (by nlinarith)]
    simpa [show (-ψ) * (-1 : ℝ) = ψ by ring, mul_comm] using
      (generalSupportCoord_mul_nonneg A k aBar f i x (by linarith : 0 ≤ -ψ) (-1)).symm

private lemma mem_rhsGeneralCoordSet_iff_hGeneralCoord_zero_raw (i : Fin n) (x z : PhaseVec n) :
    z i ∈ rhsGeneralCoordSet A k aBar f i x ↔ hGeneralCoord A k aBar f i x z = 0 := by
  rw [rhsGeneralCoordSet_def, mem_ofPred_eq, unitSphere_real_eq, hGeneralCoord_def]
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, ellGeneral_def]
  set e1 := z i * 1 - generalSupportCoord A k aBar f i x 1
  set e2 := z i * (-1) - generalSupportCoord A k aBar f i x (-1)
  refine ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (max_le le_rfl (max_le (by linarith) (by linarith)))
    (le_max_left _ _), fun h0 ↦ ?_⟩
  have hle : max e1 e2 ≤ 0 := by linarith [le_max_right 0 (max e1 e2)]
  exact ⟨by linarith [le_max_right e1 e2], by linarith [le_max_left e1 e2]⟩

/-- Sphere support-function and $h_i(x, z) = 0$ characterizations of `rhsGeneralCoordSet`
(`template.tex:231`, `283`, `450`). -/
theorem mem_rhsGeneralCoordSet_iff_hGeneralCoord_eq_zero (i : Fin n)
    (ha : ∀ j : Fin r, 0 ≤ aBar i j) (x z : PhaseVec n) :
    (z i ∈ rhsGeneralCoordSet A k aBar f i x ↔
        ∀ ψ ∈ Metric.sphere (0 : ℝ) 1,
          z i * ψ ≤ Convex.supportFun (rhsGeneralCoordSet A k aBar f i x) ψ) ∧
      (z i ∈ rhsGeneralCoordSet A k aBar f i x ↔ hGeneralCoord A k aBar f i x z = 0) := by
  refine ⟨?_, mem_rhsGeneralCoordSet_iff_hGeneralCoord_zero_raw A k aBar f i x z⟩
  simp_rw [supportFun_rhsGeneralCoordSet A k aBar f i ha x]
  rw [rhsGeneralCoordSet_def, mem_ofPred_eq]

/-- Remark 4.1 (`template.tex:335–339`) in the general setting:
$h_i(x, z) = \mathrm{dist}(z_i, F_i(x))$. -/
theorem hGeneralCoord_eq_infDist (i : Fin n) (ha : ∀ j : Fin r, 0 ≤ aBar i j) (x z : PhaseVec n) :
    hGeneralCoord A k aBar f i x z = Metric.infDist (z i) (rhsGeneralCoordSet A k aBar f i x) := by
  have hsum := generalSupportCoord_add_neg_one_nonneg A k aBar f i ha x
  rw [rhsGeneralCoordSet_eq_Icc, infDist_Icc_eq (by linarith), hGeneralCoord_def, ellGeneral_def,
    ellGeneral_def]
  congr 2 <;> ring

private lemma ellGeneral_add_neg (i : Fin n) (ha : ∀ j : Fin r, 0 ≤ aBar i j) (x z : PhaseVec n)
    {ψ : ℝ} (hψ : ψ ∈ Metric.sphere (0 : ℝ) 1) :
    ellGeneral A k aBar f i ψ x z + ellGeneral A k aBar f i (-ψ) x z ≤ 0 := by
  have hsum := generalSupportCoord_add_neg_one_nonneg A k aBar f i ha x
  rw [unitSphere_real_eq] at hψ
  rcases hψ with rfl | rfl <;> simp only [ellGeneral_def, neg_neg] <;> linarith

/-- Unique sphere maximizer $\psi^* \in S_1$ with $\ell_i(-\psi^*, x, z) < 0$ when
$h_i(x, z) > 0$ (`template.tex:398`). -/
theorem existsUnique_sphere_maximizer_of_hGeneralCoord_pos (i : Fin n)
    (ha : ∀ j : Fin r, 0 ≤ aBar i j) {x z : PhaseVec n}
    (hpos : 0 < hGeneralCoord A k aBar f i x z) :
    (∃! ψ : ℝ, ψ ∈ Metric.sphere (0 : ℝ) 1 ∧
        ellGeneral A k aBar f i ψ x z = hGeneralCoord A k aBar f i x z) ∧
      ∀ ψ ∈ Metric.sphere (0 : ℝ) 1,
        ellGeneral A k aBar f i ψ x z = hGeneralCoord A k aBar f i x z →
          ellGeneral A k aBar f i (-ψ) x z < 0 := by
  set e1 := ellGeneral A k aBar f i 1 x z; set em1 := ellGeneral A k aBar f i (-1) x z
  have hanti := ellGeneral_add_neg A k aBar f i ha x z (by simp [unitSphere_real_eq] : (1 : ℝ) ∈ _)
  have hmax_pos : 0 < max e1 em1 := by
    by_contra! hle; rw [hGeneralCoord_def, max_eq_left hle] at hpos; exact lt_irrefl 0 hpos
  refine ⟨?_, fun ψ hψ heq ↦ by linarith [ellGeneral_add_neg A k aBar f i ha x z hψ]⟩
  rcases lt_max_iff.mp hmax_pos with h1 | hm1
  · have hmax_eq : hGeneralCoord A k aBar f i x z = e1 := by
      rw [hGeneralCoord_def]; change max 0 (max e1 em1) = e1
      rw [max_eq_right hmax_pos.le, max_eq_left (by linarith)]
    refine ⟨1, ⟨by simp [unitSphere_real_eq], hmax_eq.symm⟩, fun ψ ⟨hψ, heq⟩ ↦ ?_⟩
    rw [unitSphere_real_eq] at hψ; rcases hψ with rfl | rfl <;> [linarith; rfl]
  · have hmax_eq : hGeneralCoord A k aBar f i x z = em1 := by
      rw [hGeneralCoord_def]; change max 0 (max e1 em1) = em1
      rw [max_eq_right hmax_pos.le, max_eq_right (by linarith)]
    refine ⟨-1, ⟨by simp [unitSphere_real_eq], hmax_eq.symm⟩, fun ψ ⟨hψ, heq⟩ ↦ ?_⟩
    rw [unitSphere_real_eq] at hψ; rcases hψ with rfl | rfl <;> [rfl; linarith]

private lemma continuousAt_ellGeneral (i : Fin n) {x : PhaseVec n}
    (hf : ∀ j p, ContinuousAt (f i j p) x) (ψ : ℝ) (z : PhaseVec n) :
    ContinuousAt (fun q : PhaseVec n × PhaseVec n ↦ ellGeneral A k aBar f i ψ q.1 q.2) (x, z) := by
  simp_rw [ellGeneral_def, generalSupportCoord_def, matrixRowDot_def]
  have hz : ContinuousAt (fun q : PhaseVec n × PhaseVec n ↦ q.2 i * ψ) (x, z) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).mul
      continuous_const).continuousAt
  have hrow : ContinuousAt (fun q : PhaseVec n × PhaseVec n ↦
      ψ * ∑ j : Fin n, A i j * q.1 j) (x, z) :=
    continuousAt_const.mul <| continuousAt_finset_sum _ fun j _ ↦ continuousAt_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst).continuousAt
  refine hz.sub (hrow.add (continuousAt_finset_sum _ fun j _ ↦ continuousAt_const.mul ?_))
  have hsup : ∀ (s : Finset (Fin (k j))) (hs : s.Nonempty),
      ContinuousAt (fun q : PhaseVec n × PhaseVec n ↦
        s.sup' hs fun p ↦ f i j p q.1 * ψ) (x, z) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton p =>
      simp only [Finset.sup'_singleton]
      exact (ContinuousAt.comp (hf j p) continuous_fst.continuousAt).mul continuousAt_const
    | cons p s _ hs ih =>
      simp_rw [Finset.sup'_cons hs]
      exact ((ContinuousAt.comp (hf j p) continuous_fst.continuousAt).mul continuousAt_const).max ih
  exact hsup Finset.univ Finset.univ_nonempty

/-- Local constancy of the unique sphere maximizer $\psi^* \in S_1$ near $(x, z)$
(`template.tex:398`). -/
theorem eventually_sphere_maximizer_of_hGeneralCoord_pos (i : Fin n)
    (ha : ∀ j : Fin r, 0 ≤ aBar i j) {x z : PhaseVec n} (hf : ∀ j p, ContinuousAt (f i j p) x)
    (hpos : 0 < hGeneralCoord A k aBar f i x z) {ψ : ℝ} (hψ : ψ ∈ Metric.sphere (0 : ℝ) 1)
    (hmax : ellGeneral A k aBar f i ψ x z = hGeneralCoord A k aBar f i x z) :
    ∀ᶠ q : PhaseVec n × PhaseVec n in 𝓝 (x, z),
      0 < hGeneralCoord A k aBar f i q.1 q.2 ∧
      ellGeneral A k aBar f i ψ q.1 q.2 = hGeneralCoord A k aBar f i q.1 q.2 ∧
      ellGeneral A k aBar f i (-ψ) q.1 q.2 < 0 ∧
      ∀ φ ∈ Metric.sphere (0 : ℝ) 1,
        ellGeneral A k aBar f i φ q.1 q.2 = hGeneralCoord A k aBar f i q.1 q.2 → φ = ψ := by
  filter_upwards [(continuousAt_ellGeneral A k aBar f i hf ψ z).eventually
    (lt_mem_nhds (hmax.symm ▸ hpos))] with q hq_pos
  have hneg : ellGeneral A k aBar f i (-ψ) q.1 q.2 < 0 := by
    linarith [ellGeneral_add_neg A k aBar f i ha q.1 q.2 hψ]
  have heq : ellGeneral A k aBar f i ψ q.1 q.2 = hGeneralCoord A k aBar f i q.1 q.2 := by
    have hψ_c := hψ; rw [unitSphere_real_eq] at hψ_c; rcases hψ_c with rfl | rfl
    · simp only [neg_neg] at hneg
      have hm : max (ellGeneral A k aBar f i 1 q.1 q.2) (ellGeneral A k aBar f i (-1) q.1 q.2) =
          ellGeneral A k aBar f i (-1) q.1 q.2 := max_eq_right (by linarith)
      rw [hGeneralCoord_def, hm, max_eq_right hq_pos.le]
    · have hm : max (ellGeneral A k aBar f i 1 q.1 q.2) (ellGeneral A k aBar f i (-1) q.1 q.2) =
          ellGeneral A k aBar f i 1 q.1 q.2 := max_eq_left (by linarith)
      rw [hGeneralCoord_def, hm, max_eq_right hq_pos.le]
  exact ⟨heq ▸ hq_pos, heq, hneg, fun φ hφ hφ_eq ↦
    (existsUnique_sphere_maximizer_of_hGeneralCoord_pos A k aBar f i ha (heq ▸ hq_pos)).1.unique
      ⟨hφ, hφ_eq⟩ ⟨hψ, heq⟩⟩

end GeneralCoord

/-- Three-coordinate convex-hull interval and support function (`template.tex:457`). -/
theorem supportFun_convexHull_three_coords (x : PhaseVec 3) (ψ : ℝ) :
    convexHull ℝ ({x 0, x 1, x 2} : Set ℝ) =
        Icc (min (x 0) (min (x 1) (x 2))) (max (x 0) (max (x 1) (x 2))) ∧
      Convex.supportFun (convexHull ℝ ({x 0, x 1, x 2} : Set ℝ)) ψ =
        max (x 0 * ψ) (max (x 1 * ψ) (x 2 * ψ)) := by
  let S : Set ℝ := {x 0, x 1, x 2}
  let m := min (x 0) (min (x 1) (x 2))
  let M := max (x 0) (max (x 1) (x 2))
  have hmS : m ∈ S := by
    dsimp only [m]
    rcases min_choice (x 0) (min (x 1) (x 2)) with h | h; · rw [h]; exact Or.inl rfl
    rcases min_choice (x 1) (x 2) with h' | h' <;> rw [h, h']
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hMS : M ∈ S := by
    dsimp only [M]
    rcases max_choice (x 0) (max (x 1) (x 2)) with h | h; · rw [h]; exact Or.inl rfl
    rcases max_choice (x 1) (x 2) with h' | h' <;> rw [h, h']
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hsub : S ⊆ Icc m M := by
    rintro y (rfl | rfl | rfl)
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (min_le_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
  have hconv : convexHull ℝ S = Icc m M := Subset.antisymm (convexHull_min hsub (convex_Icc _ _))
    (by rw [← segment_eq_Icc ((hsub (Or.inl rfl)).1.trans (hsub (Or.inl rfl)).2), ← convexHull_pair]
        exact convexHull_mono (pair_subset hmS hMS))
  refine ⟨hconv, ?_⟩; rw [hconv, supportFun_Icc ((hsub (Or.inl rfl)).1.trans (hsub (Or.inl rfl)).2)]
  have hle : ∀ y ∈ S, y * ψ ≤ max (x 0 * ψ) (max (x 1 * ψ) (x 2 * ψ)) := by
    rintro y (rfl | rfl | rfl)
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hge : ∀ y ∈ Icc m M, y * ψ ≤ max (m * ψ) (M * ψ) := fun y hy ↦ by
    rcases le_or_gt 0 ψ with hψ | hψ
    · exact (mul_le_mul_of_nonneg_right hy.2 hψ).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hy.1 hψ.le).trans (le_max_left _ _)
  exact le_antisymm (max_le (hle m hmS) (hle M hMS)) (max_le (hge _ (hsub (Or.inl rfl)))
    (max_le (hge _ (hsub (Or.inr (Or.inl rfl)))) (hge _ (hsub (Or.inr (Or.inr rfl))))))

section SpecialEmbed
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)

theorem rhsGeneralCoordSet_specialBranchFun (i : Fin n) (ha : 0 ≤ aBar i) (x : PhaseVec n) :
    rhsGeneralCoordSet A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i)
        (fun _ ↦ specialBranchFun n) i x = rhsSpecialCoordSet A aBar i x := by
  rw [rhsGeneralCoordSet_eq_Icc, rhsSpecialCoordSet_eq_Icc A aBar i ha x,
    generalSupportCoord_specialBranchFun, generalSupportCoord_specialBranchFun, abs_neg, abs_one]
  congr 1 <;> ring

theorem rhsGeneralSet_specialBranchFun (ha : ∀ i : Fin n, 0 ≤ aBar i) (x : PhaseVec n) :
    rhsGeneralSet A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i) (fun _ ↦ specialBranchFun n) x =
      rhsSpecialSet A aBar x := by
  ext v; rw [rhsGeneralSet_def, rhsSpecialSet_def]
  simp [rhsGeneralCoordSet_specialBranchFun A aBar _ (ha _) x]

/-- Sphere support-function and $h_i(x, z) = 0$ characterizations of `rhsSpecialCoordSet`
(`template.tex:231`, `283`). -/
theorem mem_rhsSpecialCoordSet_iff_hSpecialCoord_eq_zero (i : Fin n) (ha : 0 ≤ aBar i)
    (x z : PhaseVec n) :
    (z i ∈ rhsSpecialCoordSet A aBar i x ↔
        ∀ ψ ∈ Metric.sphere (0 : ℝ) 1,
          z i * ψ ≤ Convex.supportFun (rhsSpecialCoordSet A aBar i x) ψ) ∧
      (z i ∈ rhsSpecialCoordSet A aBar i x ↔ hSpecialCoord A aBar i x z = 0) := by
  rw [← rhsGeneralCoordSet_specialBranchFun A aBar i ha x,
    ← hGeneralCoord_specialBranchFun A aBar i x z]
  exact mem_rhsGeneralCoordSet_iff_hGeneralCoord_eq_zero A _ _ _ i (fun _ ↦ ha) x z

/-- Remark 4.1 (`template.tex:335–339`) in the special setting:
$h_i(x, z) = \mathrm{dist}(z_i, F_i(x))$. -/
theorem hSpecialCoord_eq_infDist (i : Fin n) (ha : 0 ≤ aBar i) (x z : PhaseVec n) :
    hSpecialCoord A aBar i x z = Metric.infDist (z i) (rhsSpecialCoordSet A aBar i x) := by
  rw [← hGeneralCoord_specialBranchFun, ← rhsGeneralCoordSet_specialBranchFun A aBar i ha x]
  exact hGeneralCoord_eq_infDist A _ _ _ i (fun _ ↦ ha) x z

end SpecialEmbed

/-! ### Variational penalty nonnegativity, zero-value equivalences, and reconstruction -/

theorem upsilonFunctional_nonneg {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x₀ : PhaseVec n)
    (x z : ℝ → PhaseVec n) : 0 ≤ upsilonFunctional T x₀ x z :=
  upsilonFunctional_def T x₀ x z ▸ mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

theorem phiSpecial_nonneg {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x z : ℝ → PhaseVec n) : 0 ≤ phiSpecial T A aBar x z :=
  phiSpecial_def T A aBar x z ▸ mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

theorem phiGeneral_nonneg {n r : ℕ} {T : ℝ} (hT : 0 ≤ T) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ) (x z : ℝ → PhaseVec n) :
    0 ≤ phiGeneral T A k aBar f x z :=
  phiGeneral_def T A k aBar f x z ▸ mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

theorem chiFunctional_nonneg {n : ℕ} (T : ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) (z : ℝ → PhaseVec n) : 0 ≤ chiFunctional T x₀ J xT z :=
  chiFunctional_def T x₀ J xT z ▸ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem omegaFunctional_nonneg {n m : ℕ} {T : ℝ} (hT : 0 ≤ T) (s : PhaseVec n → PhaseVec m)
    (x : ℝ → PhaseVec n) : 0 ≤ omegaFunctional T s x :=
  omegaFunctional_def T s x ▸ mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

theorem totalSpecial_nonneg {n m : ℕ} {T : ℝ} (hT : 0 ≤ T) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) :
    0 ≤ totalSpecial T A aBar x₀ J xT s x z := by
  rw [totalSpecial_def]; linarith [phiSpecial_nonneg hT A aBar x z,
    chiFunctional_nonneg T x₀ J xT z, omegaFunctional_nonneg hT s x,
    upsilonFunctional_nonneg hT x₀ x z]

theorem totalGeneral_nonneg {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) :
    0 ≤ totalGeneral T A k aBar f x₀ J xT s x z := by
  rw [totalGeneral_def]; linarith [phiGeneral_nonneg hT A k aBar f x z,
    chiFunctional_nonneg T x₀ J xT z, omegaFunctional_nonneg hT s x,
    upsilonFunctional_nonneg hT x₀ x z]

private lemma intervalIntegral_eq_zero_iff_forall_Icc_of_continuousOn {T : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ g t) :
    (∫ t in (0 : ℝ)..T, g t) = 0 ↔ ∀ t ∈ Icc 0 T, g t = 0 := by
  refine ⟨fun hint ↦ ?_, fun h0 ↦ ?_⟩
  · have hae : ∀ᵐ t ∂volume.restrict (Ioc 0 T), g t = 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hnonneg t (Ioc_subset_Icc_self ht))
        (hg.intervalIntegrable_of_Icc hT.le)).mp hint
    by_contra! hnot; rcases hnot with ⟨t₀, ht₀, hne⟩
    have hgt₀ : 0 < g t₀ := lt_of_le_of_ne (hnonneg t₀ ht₀) (Ne.symm hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hg t₀ ht₀ (g t₀ / 2) (half_pos hgt₀)
    have ha'b' : max 0 (t₀ - δ) < min T (t₀ + δ) :=
      max_lt (lt_min hT (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith))
    have hsub : Ioo (max 0 (t₀ - δ)) (min T (t₀ + δ)) ⊆ {t | g t ≠ 0} ∩ Ioc 0 T := fun t ht ↦ by
      have htIoc : t ∈ Ioc 0 T :=
        ⟨(le_max_left 0 _).trans_lt ht.1, (ht.2.trans_le (min_le_left T _)).le⟩
      have hc := hball t (Ioc_subset_Icc_self htIoc) (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(le_max_right 0 (t₀ - δ)).trans_lt ht.1],
          by linarith [ht.2.trans_le (min_le_right T (t₀ + δ))]⟩)
      rw [Real.dist_eq, abs_lt] at hc; exact ⟨fun h0 ↦ by linarith [hc.1], htIoc⟩
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hae
    exact (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr ha'b'))
      (Real.volume_Ioo ▸ measure_mono_null hsub hae)
  · rw [intervalIntegral.integral_of_le hT.le]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ h0 t (Ioc_subset_Icc_self ht)

/-- Integral coupling characterization (`template.tex:270–273`). -/
theorem upsilonFunctional_eq_zero_iff {n : ℕ} {T : ℝ} (hT : 0 < T) (x₀ : PhaseVec n)
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T) :
    upsilonFunctional T x₀ x z = 0 ↔ ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, z τ := by
  have hprim : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, z τ) (Icc 0 T) := by
    simpa [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval'
      (hz.intervalIntegrable hT.le) (a := 0) (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
  have hcont : ContinuousOn (fun t ↦ ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2) (Icc 0 T) :=
    ((continuous_pow 2).comp continuous_norm).comp_continuousOn
      ((hx.sub continuousOn_const).sub hprim)
  simp only [upsilonFunctional_def, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [intervalIntegral_eq_zero_iff_forall_Icc_of_continuousOn hT hcont (fun _ _ ↦ sq_nonneg _)]
  exact forall₂_congr fun _ _ ↦ by rw [sq_eq_zero_iff, norm_eq_zero, sub_sub, sub_eq_zero]

theorem eq_init_of_upsilonFunctional_eq_zero {n : ℕ} {T : ℝ} (hT : 0 < T) (x₀ : PhaseVec n)
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T)
    (hups : upsilonFunctional T x₀ x z = 0) : x 0 = x₀ := by
  simpa using (upsilonFunctional_eq_zero_iff hT x₀ hx hz).mp hups 0 ⟨le_rfl, hT.le⟩

/-- Right-endpoint penalty characterization (`template.tex:316`). -/
theorem chiFunctional_eq_zero_iff {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) {x z : ℝ → PhaseVec n}
    (hz : IsPiecewiseContinuousOn z 0 T)
    (hx : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, z τ) :
    chiFunctional T x₀ J xT z = 0 ↔ ∀ j ∈ J, x T j = xT j := by
  simp only [chiFunctional_def, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall₂_congr fun j _ ↦ ?_
  let proj : PhaseVec n →L[ℝ] ℝ := EuclideanSpace.proj j
  have hproj : (∫ t in (0 : ℝ)..T, z t j) = (∫ t in (0 : ℝ)..T, z t) j :=
    proj.intervalIntegral_comp_comm (hz.intervalIntegrable hT)
  have hxTj : x T j = x₀ j + ∫ t in (0 : ℝ)..T, z t j := by rw [hproj, hx T ⟨hT, le_rfl⟩]; rfl
  rw [sq_eq_zero_iff, ← hxTj, sub_eq_zero]

/-- Surface penalty characterization (`template.tex:324`). -/
theorem omegaFunctional_eq_zero_iff {n m : ℕ} {T : ℝ} (hT : 0 < T)
    {s : PhaseVec n → PhaseVec m} (hs : Continuous s) {x : ℝ → PhaseVec n}
    (hx : ContinuousOn x (Icc 0 T)) :
    omegaFunctional T s x = 0 ↔ ∀ t ∈ Icc 0 T, s (x t) = 0 := by
  have hcont : ContinuousOn (fun t ↦ ‖s (x t)‖ ^ 2) (Icc 0 T) :=
    ((continuous_pow 2).comp continuous_norm).comp_continuousOn (hs.comp_continuousOn hx)
  simp only [omegaFunctional_def, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [intervalIntegral_eq_zero_iff_forall_Icc_of_continuousOn hT hcont (fun _ _ ↦ sq_nonneg _)]
  exact forall₂_congr fun _ _ ↦ by rw [sq_eq_zero_iff, norm_eq_zero]

private lemma specialBranchFun_continuous (n : ℕ) (j : Fin n) (p : Fin 2) :
    Continuous (specialBranchFun n j p) := by
  rw [specialBranchFun_def]; split_ifs
  · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.neg

private lemma isPiecewiseC1Traj_primitive {n : ℕ} {T : ℝ} (hT : 0 < T) (x₀ : PhaseVec n)
    {z : ℝ → PhaseVec n} (hz : IsPiecewiseContinuousOn z 0 T) :
    let x_rec : ℝ → PhaseVec n := fun t ↦ x₀ + ∫ τ in (0 : ℝ)..t, z τ
    IsPiecewiseC1Traj T x_rec ∧
      (∃ S' : Finset ℝ, ∀ t ∈ Icc 0 T \ (S' : Set ℝ), oneSidedDeriv T x_rec t = z t) := by
  classical
  intro x_rec; have hint_0T := hz.intervalIntegrable hT.le
  have hfull := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hint_0T
  have hx_cont : ContinuousOn x_rec (Icc 0 T) := continuousOn_const.add <| by
    simpa [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval' hint_0T
      (a := 0) (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
  have hrderiv_lim : ∀ t ∈ Ico 0 T, ∀ v : PhaseVec n, Tendsto z (𝓝[>] t) (𝓝 v) →
      HasDerivWithinAt x_rec v (Ici t) t ∧ oneSidedDeriv T x_rec t = v := fun t ht v hv ↦ by
    have hd : HasDerivWithinAt x_rec v (Ici t) t := by
      simpa [x_rec] using (intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hfull.mono_set (Icc_subset_Icc le_rfl ht.2.le)))
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hz.aestronglyMeasurable
          (mem_of_superset (Ioo_mem_nhdsGT ht.2) fun u hu ↦ ⟨ht.1.trans hu.1.le, hu.2.le⟩))
        (hv.mono_left inf_le_left)).const_add x₀
    refine ⟨hd, ?_⟩
    simp only [oneSidedDeriv_def, ht.2, ↓reduceIte]; exact hd.derivWithin (uniqueDiffWithinAt_Ici t)
  obtain ⟨vT, hvT⟩ := hz.tendsto_left ⟨hT, le_rfl⟩
  have hlderiv_lim : HasDerivWithinAt x_rec vT (Iic T) T ∧ oneSidedDeriv T x_rec T = vT := by
    have hle_filt : 𝓝[≤] T ⊓ ae volume ≤ 𝓝[<] T := fun U hU ↦ by
      rcases mem_nhdsWithin.mp hU with ⟨V, hVo, hTV, hVU⟩
      exact Filter.mem_inf_of_inter (mem_nhdsWithin.mpr ⟨V, hVo, hTV, Subset.rfl⟩)
        (compl_mem_ae_iff.mpr (measure_singleton T))
        fun u ⟨⟨huV, huT⟩, hne⟩ ↦ hVU ⟨huV, lt_of_le_of_ne huT hne⟩
    have hd : HasDerivWithinAt x_rec vT (Iic T) T := by
      simpa [x_rec] using (intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right hint_0T
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hz.aestronglyMeasurable
          (mem_of_superset (Ioc_mem_nhdsLE hT) Ioc_subset_Icc_self))
        (hvT.mono_left hle_filt)).const_add x₀
    refine ⟨hd, ?_⟩; simp only [oneSidedDeriv_def, lt_irrefl, ↓reduceIte]
    exact hd.derivWithin (uniqueDiffWithinAt_Iic T)
  obtain ⟨M, _, hM⟩ := hz.exists_norm_le
  obtain ⟨S, hzc⟩ := hz.exists_finset_continuousOn
  let S' : Finset ℝ := S ∪ {0, T}
  have hsub1 : Ioo 0 T \ (S : Set ℝ) ⊆ Icc 0 T \ (S : Set ℝ) :=
    fun _ hu ↦ ⟨Ioo_subset_Icc_self hu.1, hu.2⟩
  have heq_off : ∀ t ∈ Icc 0 T \ (S' : Set ℝ), oneSidedDeriv T x_rec t = z t := by
    rintro t ⟨htI, htS'⟩
    have ht0 : 0 < t := lt_of_le_of_ne htI.1 (Ne.symm fun h ↦ htS' (by simp [S', h]))
    have htT : t < T := lt_of_le_of_ne htI.2 (fun h ↦ htS' (by simp [S', h]))
    have hc := (hzc.mono hsub1).continuousAt
      ((isOpen_Ioo.sdiff S.isClosed).mem_nhds ⟨⟨ht0, htT⟩, fun h ↦ htS' (by simp [S', h])⟩)
    exact (hrderiv_lim t ⟨htI.1, htT⟩ (z t) (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto)).2
  have hbdd_rec : Bornology.IsBounded (oneSidedDeriv T x_rec '' Icc 0 T) := by
    refine Metric.isBounded_iff_subset_closedBall (0 : PhaseVec n) |>.mpr ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    rcases ht.2.lt_or_eq with htT | ht_eq
    · obtain ⟨v, hv⟩ := hz.tendsto_right ⟨ht.1, htT⟩; rw [(hrderiv_lim t ⟨ht.1, htT⟩ v hv).2]
      refine le_of_tendsto ((continuous_norm.tendsto v).comp hv) ?_
      filter_upwards [Ioo_mem_nhdsGT htT] with u (hu : u ∈ Ioo t T)
      exact hM u ⟨ht.1.trans hu.1.le, hu.2.le⟩
    · rw [ht_eq, hlderiv_lim.2]; refine le_of_tendsto ((continuous_norm.tendsto vT).comp hvT) ?_
      filter_upwards [Ioo_mem_nhdsLT hT] with u (hu : u ∈ Ioo 0 T) using hM u ⟨hu.1.le, hu.2.le⟩
  have hderiv_pc : IsPiecewiseContinuousOn (oneSidedDeriv T x_rec) 0 T :=
    hz.congr_of_sdiff_finite hbdd_rec S' heq_off
  refine ⟨?_, S', heq_off⟩; rw [isPiecewiseC1Traj_def]
  refine ⟨hx_cont, fun t ht ↦ ?_, hlderiv_lim.2 ▸ hlderiv_lim.1, hderiv_pc, fun t ht ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hz.tendsto_right ht
    exact (hrderiv_lim t ht v hv).2 ▸ (hrderiv_lim t ht v hv).1
  · simp only [x_rec, intervalIntegral.integral_same, add_zero]; congr 1
    refine (intervalIntegral.integral_congr_ae ?_).symm
    filter_upwards [compl_mem_ae_iff.mpr (S'.measure_zero volume)] with τ hτ hτIoc
    rw [uIoc_of_le ht.1] at hτIoc
    exact heq_off τ ⟨⟨(Ioc_subset_Icc_self hτIoc).1, (Ioc_subset_Icc_self hτIoc).2.trans ht.2⟩, hτ⟩

section GeneralInclusionZero
variable {n m r : ℕ} {T : ℝ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
  (aBar : Fin n → Fin r → ℝ) (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)

/-- Almost-everywhere inclusion characterization (`template.tex:290–308`). -/
theorem phiGeneral_eq_zero_iff_ae (hT : 0 ≤ T) (hf : ∀ i j p, Continuous (f i j p))
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T) :
    phiGeneral T A k aBar f x z = 0 ↔
      ∀ᵐ t ∂volume.restrict (Icc 0 T), z t ∈ rhsGeneralSet A k aBar f (x t) := by
  let F : PhaseVec n × PhaseVec n → ℝ :=
    fun q ↦ ∑ i : Fin n, hGeneralCoord A k aBar f i q.1 q.2 ^ 2
  have hF_eq : ∀ q1 q2 : PhaseVec n, ‖hGeneralVec A k aBar f q1 q2‖ ^ 2 = F (q1, q2) :=
    fun q1 q2 ↦ by simp [F, PiLp.norm_sq_eq_of_L2]
  have hcont_F : Continuous F :=
    continuous_iff_continuousAt.mpr fun q ↦ continuousAt_finset_sum _ fun i _ ↦ by
      simp_rw [hGeneralCoord_def]
      exact (continuousAt_const.max ((continuousAt_ellGeneral A k aBar f i
        (fun j p ↦ (hf i j p).continuousAt) 1 q.2).max (continuousAt_ellGeneral A k aBar f i
        (fun j p ↦ (hf i j p).continuousAt) (-1) q.2))).pow 2
  let g : ℝ → ℝ := F ∘ fun t ↦ (x t, z t)
  have hpc : IsPiecewiseContinuousOn g 0 T :=
    ((isPiecewiseContinuousOn_of_continuousOn hx).prodMk hz).comp_continuous hcont_F
  have hpt : ∀ t : ℝ, g t = 0 ↔ z t ∈ rhsGeneralSet A k aBar f (x t) := fun t ↦ by
    change (∑ i : Fin n, hGeneralCoord A k aBar f i (x t) (z t) ^ 2) = 0 ↔ _
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, rhsGeneralSet_def, mem_ofPred_eq]
    simp [mem_rhsGeneralCoordSet_iff_hGeneralCoord_zero_raw]
  have hint_iff : (∫ t in (0 : ℝ)..T, g t) = 0 ↔ g =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
    intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (hpc.intervalIntegrable hT)
  have hphi_iff : phiGeneral T A k aBar f x z = 0 ↔ (∫ t in (0 : ℝ)..T, g t) = 0 := by
    rw [phiGeneral_def]; simp_rw [hF_eq]
    simp only [mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]; rfl
  rw [hphi_iff, hint_iff]; refine ⟨fun hae ↦ ?_, fun hae ↦ ?_⟩
  · have hae' : ∀ᵐ t ∂volume.restrict (Ioc 0 T), g t = 0 := hae
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae'; exact hae'.mono fun t ht ↦ (hpt t).mp ht
  · have hae' : ∀ᵐ t ∂volume.restrict (Icc 0 T), g t = 0 := hae.mono fun t ht ↦ (hpt t).mpr ht
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae'

/-- Everywhere inclusion characterization for a piecewise-$C^1$ trajectory
(`template.tex:300–308`). -/
theorem phiGeneral_oneSidedDeriv_eq_zero_iff (hT : 0 < T) (hf : ∀ i j p, Continuous (f i j p))
    {x : ℝ → PhaseVec n} (hx : IsPiecewiseC1Traj T x) :
    phiGeneral T A k aBar f x (oneSidedDeriv T x) = 0 ↔
      ∀ t ∈ Icc 0 T, oneSidedDeriv T x t ∈ rhsGeneralSet A k aBar f (x t) := by
  rw [isPiecewiseC1Traj_def] at hx; rcases hx with ⟨hx_cont, hx_rderiv, hx_lderiv, hz_pc, hx_int⟩
  set z := oneSidedDeriv T x; rw [phiGeneral_eq_zero_iff_ae A k aBar f hT.le hf hx_cont hz_pc]
  refine ⟨fun hae t ht ↦ ?_, ae_restrict_of_forall_mem measurableSet_Icc⟩
  rw [rhsGeneralSet_def]; intro i; rw [rhsGeneralCoordSet_def]; intro ψ hψ
  let proj : PhaseVec n →L[ℝ] ℝ := EuclideanSpace.proj i
  let c : ℝ → ℝ := fun u ↦ generalSupportCoord A k aBar f i (x u) ψ
  have hc_cont : ContinuousOn c (Icc 0 T) := by
    have h1 : Continuous fun q : PhaseVec n × PhaseVec n ↦ ellGeneral A k aBar f i ψ q.1 q.2 :=
      continuous_iff_continuousAt.mpr fun q ↦
        continuousAt_ellGeneral A k aBar f i (fun j p ↦ (hf i j p).continuousAt) ψ q.2
    have h2 : Continuous fun y : PhaseVec n ↦ generalSupportCoord A k aBar f i y ψ := by
      have heq : (fun y : PhaseVec n ↦ generalSupportCoord A k aBar f i y ψ) =
          fun y ↦ -ellGeneral A k aBar f i ψ y 0 := by ext y; simp [ellGeneral_def]
      rw [heq]; exact (h1.comp (continuous_id.prodMk continuous_const)).neg
    exact h2.comp_continuousOn hx_cont
  have hz_iψ : IsPiecewiseContinuousOn (fun τ ↦ z τ i * ψ) 0 T :=
    hz_pc.comp_continuous (proj.continuous.mul continuous_const)
  have hae_le : ∀ᵐ τ ∂volume.restrict (Icc 0 T), z τ i * ψ ≤ c τ := hae.mono fun τ hτ ↦ by
    rw [rhsGeneralSet_def] at hτ; have hτi := hτ i; rw [rhsGeneralCoordSet_def] at hτi
    exact hτi ψ hψ
  have hfull := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
    (hz_pc.intervalIntegrable hT.le)
  have hfull_iψ := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
    (hz_iψ.intervalIntegrable hT.le)
  have havg_le : ∀ a b M : ℝ, a ∈ Icc 0 T → b ∈ Icc 0 T → a < b →
      (∀ τ ∈ Icc a b, c τ ≤ M) → (b - a)⁻¹ * (x b i - x a i) * ψ ≤ M := by
    intro a b M ha' hb' hab hM
    have hint0a := (intervalIntegrable_iff_integrableOn_Icc_of_le ha'.1).mpr
      (hfull.mono_set (Icc_subset_Icc le_rfl ha'.2))
    have hintab := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (hfull.mono_set (Icc_subset_Icc ha'.1 hb'.2))
    have hintab_iψ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (hfull_iψ.mono_set (Icc_subset_Icc ha'.1 hb'.2))
    have hvec : x b - x a = ∫ τ in a..b, z τ := by
      rw [hx_int b hb', hx_int a ha',
        ← intervalIntegral.integral_add_adjacent_intervals hint0a hintab]; abel
    have hproj : (∫ τ in a..b, z τ i) = (∫ τ in a..b, z τ) i :=
      proj.intervalIntegral_comp_comm hintab
    have hdiff : (x b i - x a i) * ψ = ∫ τ in a..b, z τ i * ψ := by
      have hc_eq : x b i - x a i = ∫ τ in a..b, z τ i := by rw [hproj, ← hvec]; rfl
      rw [hc_eq, ← intervalIntegral.integral_mul_const]
    have hae_ab : (fun τ ↦ z τ i * ψ) ≤ᵐ[volume.restrict (Icc a b)] fun _ ↦ M := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha'.1 hb'.2) hae_le,
        ae_restrict_mem measurableSet_Icc] with τ hτ hτm using hτ.trans (hM τ hτm)
    have hint_le := intervalIntegral.integral_mono_ae_restrict hab.le hintab_iψ
      intervalIntegrable_const hae_ab
    rw [← hdiff, intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hpos := sub_pos.mpr hab
    calc (b - a)⁻¹ * (x b i - x a i) * ψ = (b - a)⁻¹ * ((x b i - x a i) * ψ) := by ring
      _ ≤ (b - a)⁻¹ * ((b - a) * M) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpos.le)
      _ = M := inv_mul_cancel_left₀ hpos.ne' M
  by_contra! hlt; set ε := (z t i * ψ - c t) / 2
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hc_cont t ht ε (half_pos (sub_pos.mpr hlt))
  rcases ht.2.lt_or_eq with htT | ht_eq
  · have hd := (proj.hasFDerivAt.comp_hasDerivWithinAt t (hx_rderiv t ⟨ht.1, htT⟩)).mono
      Ioi_subset_Ici_self
    have hslope : Tendsto (fun u ↦ (u - t)⁻¹ * (x u i - x t i) * ψ) (𝓝[>] t) (𝓝 (z t i * ψ)) :=
      (((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hd).mul_const ψ).congr fun u ↦ by
        simp [slope_def_field, div_eq_inv_mul, proj]
    have hev : ∀ᶠ u in 𝓝[>] t, (u - t)⁻¹ * (x u i - x t i) * ψ ≤ c t + ε := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min htT (by linarith : t < t + δ / 2))] with u hu
      refine havg_le t u (c t + ε) ht ⟨ht.1.trans hu.1.le, hu.2.le.trans (min_le_left _ _)⟩
        hu.1 fun τ hτ ↦ ?_
      have hcτ := hball τ ⟨ht.1.trans hτ.1, hτ.2.trans (hu.2.le.trans (min_le_left _ _))⟩ (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
        linarith [hτ.2, hu.2.le.trans (min_le_right T (t + δ / 2))])
      rw [Real.dist_eq, abs_lt] at hcτ; linarith
    linarith [le_of_tendsto hslope hev, show c t + ε < z t i * ψ by simp [ε]; linarith]
  · have hd := (proj.hasFDerivAt.comp_hasDerivWithinAt T hx_lderiv).mono Iio_subset_Iic_self
    have hslope : Tendsto (fun u ↦ (T - u)⁻¹ * (x T i - x u i) * ψ) (𝓝[<] T) (𝓝 (z T i * ψ)) :=
      (((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hd).mul_const ψ).congr fun u ↦ by
        simp only [slope_def_field, Function.comp_apply, proj]
        change ((x u i - x T i) / (u - T)) * ψ = (T - u)⁻¹ * (x T i - x u i) * ψ
        by_cases h : u = T; · subst h; simp
        field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]; ring
    have hev : ∀ᶠ u in 𝓝[<] T, (T - u)⁻¹ * (x T i - x u i) * ψ ≤ c T + ε := by
      filter_upwards [Ioo_mem_nhdsLT (max_lt hT (by linarith : T - δ / 2 < T))] with u hu
      refine havg_le u T (c T + ε) ⟨(le_max_left 0 _).trans hu.1.le, hu.2.le⟩ ⟨hT.le, le_rfl⟩
        hu.2 fun τ hτ ↦ ?_
      have hcτ := hball τ ⟨((le_max_left 0 _).trans hu.1.le).trans hτ.1, hτ.2⟩ (by
        rw [ht_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.2)]
        linarith [hτ.1, (le_max_right 0 (T - δ / 2)).trans_lt hu.1])
      rw [ht_eq, Real.dist_eq, abs_lt] at hcτ; linarith
    have hlim := le_of_tendsto hslope hev
    have hεT : ε = (z T i * ψ - c T) / 2 := by simp [ε, ht_eq]
    rw [ht_eq] at hlt; linarith

/-- Variational equivalence $I(x, \dot x) = 0 \iff \text{BVP solution}$. -/
theorem totalGeneral_eq_zero_iff_isGeneralBVPSolution (hT : 0 < T)
    (hf : ∀ i j p, Continuous (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m} (hs : Continuous s)
    {x : ℝ → PhaseVec n} (hx : IsPiecewiseC1Traj T x) :
    totalGeneral T A k aBar f x₀ J xT s x (oneSidedDeriv T x) = 0 ↔
      IsGeneralBVPSolution T A k aBar f x₀ J xT s x := by
  have hx' := hx; rw [isPiecewiseC1Traj_def] at hx'; rcases hx' with ⟨hx_cont, _, _, hz_pc, hx_int⟩
  have h1 := phiGeneral_nonneg hT.le A k aBar f x (oneSidedDeriv T x)
  have h2 := chiFunctional_nonneg T x₀ J xT (oneSidedDeriv T x)
  have h3 := omegaFunctional_nonneg hT.le s x
  have h4 := upsilonFunctional_nonneg hT.le x₀ x (oneSidedDeriv T x)
  rw [isGeneralBVPSolution_def]; refine ⟨fun htot ↦ ?_, ?_⟩
  · rw [totalGeneral_def] at htot
    have hups : upsilonFunctional T x₀ x (oneSidedDeriv T x) = 0 := by linarith
    have hx_eq := (upsilonFunctional_eq_zero_iff hT x₀ hx_cont hz_pc).mp hups
    exact ⟨hx, eq_init_of_upsilonFunctional_eq_zero hT x₀ hx_cont hz_pc hups,
      (chiFunctional_eq_zero_iff hT.le x₀ J xT hz_pc hx_eq).mp (by linarith),
      (omegaFunctional_eq_zero_iff hT hs hx_cont).mp (by linarith),
      (phiGeneral_oneSidedDeriv_eq_zero_iff A k aBar f hT hf hx).mp (by linarith)⟩
  · rintro ⟨_, hx0, hxT_eq, hs_eq, hincl⟩
    have hx_eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, oneSidedDeriv T x τ :=
      fun t ht ↦ hx0 ▸ hx_int t ht
    rw [totalGeneral_def, (phiGeneral_oneSidedDeriv_eq_zero_iff A k aBar f hT hf hx).mpr hincl,
      (chiFunctional_eq_zero_iff hT.le x₀ J xT hz_pc hx_eq).mpr hxT_eq,
      (omegaFunctional_eq_zero_iff hT hs hx_cont).mpr hs_eq,
      (upsilonFunctional_eq_zero_iff hT x₀ hx_cont hz_pc).mpr hx_eq]; ring

/-- Trajectory reconstruction (`template.tex:332–333`). -/
theorem isGeneralBVPSolution_reconstruct_of_totalGeneral_eq_zero (hT : 0 < T)
    (hf : ∀ i j p, Continuous (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m} (hs : Continuous s)
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T)
    (htot : totalGeneral T A k aBar f x₀ J xT s x z = 0) :
    IsGeneralBVPSolution T A k aBar f x₀ J xT s (fun t ↦ x₀ + ∫ τ in (0 : ℝ)..t, z τ) := by
  set x_rec : ℝ → PhaseVec n := fun t ↦ x₀ + ∫ τ in (0 : ℝ)..t, z τ
  obtain ⟨hx_c1, S', heq_off⟩ := isPiecewiseC1Traj_primitive hT x₀ hz
  have h1 := phiGeneral_nonneg hT.le A k aBar f x z
  have h2 := chiFunctional_nonneg T x₀ J xT z
  have h3 := omegaFunctional_nonneg hT.le s x
  have h4 := upsilonFunctional_nonneg hT.le x₀ x z
  rw [totalGeneral_def] at htot
  have hx_eq := (upsilonFunctional_eq_zero_iff hT x₀ hx hz).mp (by linarith)
  have hphi_rec : phiGeneral T A k aBar f x_rec (oneSidedDeriv T x_rec) = 0 := by
    have hphi : phiGeneral T A k aBar f x z = 0 := by linarith
    rw [phiGeneral_def] at hphi ⊢; convert hphi using 2
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (S'.measure_zero volume)] with t htS' htIoc
    have htIcc := Ioc_subset_Icc_self ((uIoc_of_le hT.le) ▸ htIoc)
    rw [heq_off t ⟨htIcc, htS'⟩, hx_eq t htIcc]
  rw [isGeneralBVPSolution_def]
  refine ⟨hx_c1, by simp [x_rec], fun j hj ↦ ?_, fun t ht ↦ ?_,
    (phiGeneral_oneSidedDeriv_eq_zero_iff A k aBar f hT hf hx_c1).mp hphi_rec⟩
  · rw [show x_rec T = x T from (hx_eq T ⟨hT.le, le_rfl⟩).symm]
    exact (chiFunctional_eq_zero_iff hT.le x₀ J xT hz hx_eq).mp (by linarith) j hj
  · rw [show x_rec t = x t from (hx_eq t ht).symm]
    exact (omegaFunctional_eq_zero_iff hT hs hx).mp (by linarith) t ht

/-- Global-minimizer trajectory reconstruction (`template.tex:332–333`). -/
theorem isGeneralBVPSolution_reconstruct_of_isMin (hT : 0 < T)
    (hf : ∀ i j p, Continuous (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m} (hs : Continuous s)
    (hsol : ∃ x_sol : ℝ → PhaseVec n, IsGeneralBVPSolution T A k aBar f x₀ J xT s x_sol)
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T)
    (hmin : ∀ x' z' : ℝ → PhaseVec n, ContinuousOn x' (Icc 0 T) →
      IsPiecewiseContinuousOn z' 0 T →
      totalGeneral T A k aBar f x₀ J xT s x z ≤ totalGeneral T A k aBar f x₀ J xT s x' z') :
    IsGeneralBVPSolution T A k aBar f x₀ J xT s (fun t ↦ x₀ + ∫ τ in (0 : ℝ)..t, z τ) := by
  obtain ⟨x_sol, hx_sol⟩ := hsol
  have hx_sol' := hx_sol; rw [isGeneralBVPSolution_def] at hx_sol'
  have hx_c1' := hx_sol'.1; rw [isPiecewiseC1Traj_def] at hx_c1'
  have hsol_0 := (totalGeneral_eq_zero_iff_isGeneralBVPSolution A k aBar f hT hf x₀ J xT hs
    hx_sol'.1).mpr hx_sol
  exact isGeneralBVPSolution_reconstruct_of_totalGeneral_eq_zero A k aBar f hT hf x₀ J xT hs
    hx hz (le_antisymm
      (hsol_0 ▸ hmin x_sol (oneSidedDeriv T x_sol) hx_c1'.1 hx_c1'.2.2.2.1)
      (totalGeneral_nonneg hT.le A k aBar f x₀ J xT s x z))

end GeneralInclusionZero

section SpecialInclusionZero
variable {n m : ℕ} {T : ℝ} (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ)

theorem phiSpecial_eq_zero_iff_ae (hT : 0 ≤ T) (ha : ∀ i : Fin n, 0 ≤ aBar i)
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T) :
    phiSpecial T A aBar x z = 0 ↔
      ∀ᵐ t ∂volume.restrict (Icc 0 T), z t ∈ rhsSpecialSet A aBar (x t) := by
  rw [← phiGeneral_specialBranchFun,
    phiGeneral_eq_zero_iff_ae A _ _ _ hT (fun _ ↦ specialBranchFun_continuous n) hx hz]
  simp_rw [rhsGeneralSet_specialBranchFun A aBar ha]

theorem phiSpecial_oneSidedDeriv_eq_zero_iff (hT : 0 < T) (ha : ∀ i : Fin n, 0 ≤ aBar i)
    {x : ℝ → PhaseVec n} (hx : IsPiecewiseC1Traj T x) :
    phiSpecial T A aBar x (oneSidedDeriv T x) = 0 ↔
      ∀ t ∈ Icc 0 T, oneSidedDeriv T x t ∈ rhsSpecialSet A aBar (x t) := by
  rw [← phiGeneral_specialBranchFun,
    phiGeneral_oneSidedDeriv_eq_zero_iff A _ _ _ hT (fun _ ↦ specialBranchFun_continuous n) hx]
  simp_rw [rhsGeneralSet_specialBranchFun A aBar ha]

theorem totalSpecial_eq_zero_iff_isSpecialBVPSolution (hT : 0 < T) (ha : ∀ i : Fin n, 0 ≤ aBar i)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m}
    (hs : Continuous s) {x : ℝ → PhaseVec n} (hx : IsPiecewiseC1Traj T x) :
    totalSpecial T A aBar x₀ J xT s x (oneSidedDeriv T x) = 0 ↔
      IsSpecialBVPSolution T A aBar x₀ J xT s x := by
  rw [← totalGeneral_specialBranchFun, totalGeneral_eq_zero_iff_isGeneralBVPSolution A _ _ _ hT
    (fun _ ↦ specialBranchFun_continuous n) x₀ J xT hs hx, isGeneralBVPSolution_def,
    isSpecialBVPSolution_def]
  simp only [rhsGeneralSet_specialBranchFun A aBar ha]

/-- Trajectory reconstruction in the special Section 3–4 setting (`template.tex:332–333`). -/
theorem isSpecialBVPSolution_reconstruct_of_totalSpecial_eq_zero (hT : 0 < T)
    (ha : ∀ i : Fin n, 0 ≤ aBar i) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : Continuous s) {x z : ℝ → PhaseVec n}
    (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T)
    (htot : totalSpecial T A aBar x₀ J xT s x z = 0) :
    IsSpecialBVPSolution T A aBar x₀ J xT s (fun t ↦ x₀ + ∫ τ in (0 : ℝ)..t, z τ) := by
  rw [← totalGeneral_specialBranchFun] at htot
  have hgen := isGeneralBVPSolution_reconstruct_of_totalGeneral_eq_zero A _ _ _ hT
    (fun _ ↦ specialBranchFun_continuous n) x₀ J xT hs hx hz htot
  rw [isGeneralBVPSolution_def] at hgen; rw [isSpecialBVPSolution_def]
  simpa only [rhsGeneralSet_specialBranchFun A aBar ha] using hgen

/-- Global-minimizer trajectory reconstruction in the special Section 3–4 setting
(`template.tex:332–333`). -/
theorem isSpecialBVPSolution_reconstruct_of_isMin (hT : 0 < T) (ha : ∀ i : Fin n, 0 ≤ aBar i)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m}
    (hs : Continuous s)
    (hsol : ∃ x_sol : ℝ → PhaseVec n, IsSpecialBVPSolution T A aBar x₀ J xT s x_sol)
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T)
    (hmin : ∀ x' z' : ℝ → PhaseVec n, ContinuousOn x' (Icc 0 T) →
      IsPiecewiseContinuousOn z' 0 T →
      totalSpecial T A aBar x₀ J xT s x z ≤ totalSpecial T A aBar x₀ J xT s x' z') :
    IsSpecialBVPSolution T A aBar x₀ J xT s (fun t ↦ x₀ + ∫ τ in (0 : ℝ)..t, z τ) := by
  obtain ⟨x_sol, hx_sol⟩ := hsol
  have hx_sol' := hx_sol; rw [isSpecialBVPSolution_def] at hx_sol'
  have hx_c1' := hx_sol'.1; rw [isPiecewiseC1Traj_def] at hx_c1'
  have hsol_0 := (totalSpecial_eq_zero_iff_isSpecialBVPSolution A aBar hT ha x₀ J xT hs
    hx_sol'.1).mpr hx_sol
  exact isSpecialBVPSolution_reconstruct_of_totalSpecial_eq_zero A aBar hT ha x₀ J xT hs
    hx hz (le_antisymm
      (hsol_0 ▸ hmin x_sol (oneSidedDeriv T x_sol) hx_c1'.1 hx_c1'.2.2.2.1)
      (totalSpecial_nonneg hT.le A aBar x₀ J xT s x z))

end SpecialInclusionZero

end Papers.arxiv_2305_01781
