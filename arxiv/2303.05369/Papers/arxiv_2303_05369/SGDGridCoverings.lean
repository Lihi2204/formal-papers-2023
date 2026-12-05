module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi,
   "Data-Dependent Generalization Bounds via Variable-Size Compressibility", arXiv:2303.05369,
   https://arxiv.org/abs/2303.05369, DOI: https://doi.org/10.1109/tit.2024.3414266. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05369.GeneralTailBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Appendix B Preliminaries: Euclidean Grid Coverings and Sigma-Algebra M-Coupling

Formalization of Euclidean grid coverings ($\mathcal{N}_\epsilon$, $\mathcal{N}_\epsilon(s|u)$,
$N_\epsilon(s|u)$), internal covering-number comparisons, infinite-sample prefix projections, the
$\sigma$-algebras $\mathfrak{F}, \mathfrak{G}$, Assumption `\label{a:M}` (`HasSGDMCoupling` and
its integral decoupling inequality), and trajectory supremum generalization distortion bounds
(`sec:HausdorffSGD`, `main.tex` ll. 587–626) under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2303.05369».sgdGridCenter`, `sgdGridCenter_def`, `sgdGridCenter_apply`,
  `sgdGridCenter_injective`, `sgdGridIndices`, `sgdGridIndices_def`, `mem_sgdGridIndices_iff`,
  `sgdGridCover`, `sgdGridCover_def`, `mem_sgdGridCover_iff`, `sgdGridCoverCard`,
  `sgdGridCoverCard_def`, `sgdGridCover_ncard_eq`, `exists_mem_sgdGridIndices_dist_le`,
  `sgdGridIndices_finite_of_isBounded`, `isBounded_iff_sgdGridIndices_finite`,
  `sgdGridIndices_ncard_le_mul_coveringNumber`, `sgdGridCount`, `sgdGridCount_def`,
  `sgdGridCount_eq_of_finite`, `sgdGridCount_eq_top_of_infinite`, `sgdGridCount_lt_top_iff`,
  `sgdGridCount_pos_iff`, `sgdGridCount_toReal_eq`, `measurable_sgdGridCount_of_meas`:
  Euclidean grid coverings $\mathcal{N}_\epsilon$ and $\mathcal{N}_\epsilon(A)$, their
  $\varepsilon / 2$ covering-number bound, and extended-nonnegative cardinality count.
* `Papers.«arxiv-2303.05369».sgdPrefix`, `sgdPrefix_def`, `measurable_sgdPrefix`,
  `map_sgdPrefix_infinitePi`, `sgdEmpRiskSigma`, `sgdGridSigma`, `sgdGridSigma_def`,
  `HasSGDMCoupling`, `hasSGDMCoupling_def`, `hasSGDMCoupling_iff`,
  `HasSGDMCoupling.lintegral_mul_le`:
  infinite-sample prefix projection, $\sigma$-algebras $\mathfrak{F}$ and $\mathfrak{G}$, and
  Assumption `a:M`.
* `Papers.«arxiv-2303.05369».supTrajAbsGenError`, `supTrajAbsGenError_def`,
  `supTrajAbsGenError_empty`, `supTrajAbsGenError_nonneg`, `supTrajAbsGenError_le_one`,
  `supTrajAbsGenError_sq_le_of_sgdGridIndices`: trajectory supremum absolute generalization error
  and discretization distortion bound (`main.tex`, l. 624).

## Source correspondence

* `\label{sec:HausdorffSGD}` (`main.tex`, ll. 587–591): `sgdGridCenter`, `sgdGridIndices`,
  `sgdGridCover`, `sgdGridCoverCard`, `supTrajAbsGenError`.
* Assumption `\label{a:M}` (`main.tex`, ll. 592–595): `sgdPrefix`, `sgdEmpRiskSigma`,
  `sgdGridSigma`, `HasSGDMCoupling`, `HasSGDMCoupling.lintegral_mul_le`.
* Discretization step (`main.tex`, ll. 622–625): `supTrajAbsGenError_sq_le_of_sgdGridIndices`.

## Source notes

* Line 593 of `main.tex` prints `\delta \in \mathbb{Q}_{>0}` in the index of $\mathfrak{G}$ where
  the grid radius is `\epsilon \in \mathbb{Q}_{>0}`; `sgdGridSigma` indexes over positive
  rationals `ε : ℚ`.
-/

public section

namespace Papers.arxiv_2303_05369

open MeasureTheory InformationTheory ProbabilityTheory Set Bornology
open scoped ENNReal NNReal Topology

section GridCoverings

/-- Grid center $c_j \in \mathbb{R}^d$ with coordinates $\frac{(2 j_i + 1) \epsilon}{2\sqrt{d}}$
(`main.tex`, l. 589). -/
noncomputable def sgdGridCenter (d : ℕ) (ε : ℝ) (j : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ ((2 * (j i : ℝ) + 1) * ε) / (2 * Real.sqrt d)

/-- Definitional unfolding of `sgdGridCenter`. -/
theorem sgdGridCenter_def (d : ℕ) (ε : ℝ) (j : Fin d → ℤ) :
    sgdGridCenter d ε j =
      (EuclideanSpace.equiv (Fin d) ℝ).symm
        fun i ↦ ((2 * (j i : ℝ) + 1) * ε) / (2 * Real.sqrt d) := by rfl

/-- Coordinate evaluation of `sgdGridCenter`. -/
@[simp]
theorem sgdGridCenter_apply (d : ℕ) (ε : ℝ) (j : Fin d → ℤ) (i : Fin d) :
    sgdGridCenter d ε j i = ((2 * (j i : ℝ) + 1) * ε) / (2 * Real.sqrt d) := by
  rw [sgdGridCenter_def]
  rfl

/-- Injectivity of `sgdGridCenter d ε` for `1 ≤ d` and `0 < ε`. -/
theorem sgdGridCenter_injective {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (sgdGridCenter d ε) := by
  intro j k hjk
  ext i
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hjk
  simp only [sgdGridCenter_apply] at hcoord
  have hsd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have h2 : (2 * (j i : ℝ) + 1) * ε = (2 * (k i : ℝ) + 1) * ε :=
    (div_left_inj₀ (mul_pos two_pos hsd_pos).ne').mp hcoord
  have h3 : 2 * (j i : ℝ) + 1 = 2 * (k i : ℝ) + 1 := (mul_left_inj' hε.ne').mp h2
  have h4 : (j i : ℝ) = (k i : ℝ) := by linarith
  exact Int.cast_injective h4

/-- Grid index set $\{j \in \mathbb{Z}^d \mid \overline{B}_d(c_j, \epsilon) \cap A \neq \emptyset\}$
(`main.tex`, l. 591). -/
def sgdGridIndices (d : ℕ) (ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) : Set (Fin d → ℤ) :=
  {j : Fin d → ℤ | (Metric.closedBall (sgdGridCenter d ε j) ε ∩ A).Nonempty}

/-- Definitional unfolding of `sgdGridIndices`. -/
theorem sgdGridIndices_def (d : ℕ) (ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    sgdGridIndices d ε A =
      {j : Fin d → ℤ | (Metric.closedBall (sgdGridCenter d ε j) ε ∩ A).Nonempty} := by rfl

/-- Membership characterization for `sgdGridIndices`. -/
@[simp]
theorem mem_sgdGridIndices_iff (d : ℕ) (ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (j : Fin d → ℤ) :
    j ∈ sgdGridIndices d ε A ↔ (Metric.closedBall (sgdGridCenter d ε j) ε ∩ A).Nonempty :=
  Iff.rfl

/-- Active grid center cover $\mathcal{N}_\epsilon(A) \subseteq \mathcal{N}_\epsilon$
(`main.tex`, l. 591). -/
noncomputable def sgdGridCover (d : ℕ) (ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  sgdGridCenter d ε '' sgdGridIndices d ε A

/-- Definitional unfolding of `sgdGridCover`. -/
theorem sgdGridCover_def (d : ℕ) (ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    sgdGridCover d ε A = sgdGridCenter d ε '' sgdGridIndices d ε A := by rfl

/-- Membership characterization for `sgdGridCover`. -/
theorem mem_sgdGridCover_iff {d : ℕ} {ε : ℝ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ sgdGridCover d ε A ↔ ∃ j ∈ sgdGridIndices d ε A, sgdGridCenter d ε j = x :=
  Iff.rfl

/-- Cardinality $N_\epsilon(A) = |\mathcal{N}_\epsilon(A)|$ (`main.tex`, l. 605). -/
noncomputable def sgdGridCoverCard (d : ℕ) (ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  (sgdGridIndices d ε A).ncard

/-- Definitional unfolding of `sgdGridCoverCard`. -/
theorem sgdGridCoverCard_def (d : ℕ) (ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    sgdGridCoverCard d ε A = (sgdGridIndices d ε A).ncard := by rfl

/-- When `1 ≤ d` and `0 < ε`, `(sgdGridCover d ε A).ncard` coincides with `sgdGridCoverCard d ε A`.
-/
theorem sgdGridCover_ncard_eq {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    (sgdGridCover d ε A).ncard = sgdGridCoverCard d ε A :=
  Set.ncard_image_of_injective (sgdGridIndices d ε A) (sgdGridCenter_injective hd hε)

/-- Monotonicity of `sgdGridIndices` with respect to set inclusion. -/
theorem sgdGridIndices_mono_set {d : ℕ} {ε : ℝ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hAB : A ⊆ B) : sgdGridIndices d ε A ⊆ sgdGridIndices d ε B :=
  fun _ ⟨w, hw_ball, hwA⟩ ↦ ⟨w, hw_ball, hAB hwA⟩

/-- Monotonicity of `sgdGridCoverCard` under subset inclusion when the larger index set is finite.
-/
theorem sgdGridCoverCard_mono {d : ℕ} {ε : ℝ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hAB : A ⊆ B) (hB : (sgdGridIndices d ε B).Finite) :
    sgdGridCoverCard d ε A ≤ sgdGridCoverCard d ε B :=
  Set.ncard_le_ncard (sgdGridIndices_mono_set hAB) hB

/-- Every `w ∈ A` lies within distance `ε / 2` (and hence `ε`) of an active grid center
`sgdGridCenter d ε j` with `j ∈ sgdGridIndices d ε A`. -/
theorem exists_mem_sgdGridIndices_dist_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {A : Set (EuclideanSpace ℝ (Fin d))} {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ A) :
    ∃ j ∈ sgdGridIndices d ε A, dist w (sgdGridCenter d ε j) ≤ ε / 2 := by
  have hsd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let j : Fin d → ℤ := fun i ↦ ⌊w i * Real.sqrt d / ε⌋
  have hdist_le_half : dist w (sgdGridCenter d ε j) ≤ ε / 2 := by
    have hcoord : ∀ i : Fin d, dist (w.ofLp i) ((sgdGridCenter d ε j).ofLp i) ≤
        ε / (2 * Real.sqrt d) := by
      intro i
      have hj_lo : (j i : ℝ) ≤ w i * Real.sqrt d / ε := Int.floor_le _
      have hj_hi : w i * Real.sqrt d / ε < (j i : ℝ) + 1 := Int.lt_floor_add_one _
      have hscale : (0 : ℝ) < ε / Real.sqrt d := div_pos hε hsd_pos
      have hw_lo : (j i : ℝ) * (ε / Real.sqrt d) ≤ w i := by
        have := mul_le_mul_of_nonneg_right hj_lo hscale.le
        rwa [div_mul_div_cancel₀ hε.ne', mul_div_cancel_right₀ _ hsd_pos.ne'] at this
      have hw_hi : w i ≤ ((j i : ℝ) + 1) * (ε / Real.sqrt d) := by
        have := mul_le_mul_of_nonneg_right hj_hi.le hscale.le
        rwa [div_mul_div_cancel₀ hε.ne', mul_div_cancel_right₀ _ hsd_pos.ne'] at this
      have hc_eq : (sgdGridCenter d ε j).ofLp i =
          ((j i : ℝ) + 1 / 2) * (ε / Real.sqrt d) := by
        rw [sgdGridCenter_apply]; ring
      rw [Real.dist_eq, hc_eq, abs_le]
      have hhalf_eq : ε / (2 * Real.sqrt d) = (1 / 2 : ℝ) * (ε / Real.sqrt d) := by ring
      rw [hhalf_eq]
      exact ⟨by linarith, by linarith⟩
    rw [EuclideanSpace.dist_eq]
    have hsum_sq : ∑ i : Fin d, dist (w.ofLp i) ((sgdGridCenter d ε j).ofLp i) ^ 2 ≤
        (ε / 2) ^ 2 := by
      calc ∑ i : Fin d, dist (w.ofLp i) ((sgdGridCenter d ε j).ofLp i) ^ 2
          ≤ ∑ _i : Fin d, (ε / (2 * Real.sqrt d)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (hcoord i) 2
        _ = (d : ℝ) * (ε / (2 * Real.sqrt d)) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (ε / 2) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
            have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
            field_simp [hd_ne]
    exact Real.sqrt_le_iff.mpr ⟨(half_pos hε).le, hsum_sq⟩
  refine ⟨j, ?_, hdist_le_half⟩
  refine ⟨w, ?_, hw⟩
  exact Metric.mem_closedBall.mpr (hdist_le_half.trans (half_le_self hε.le))

/-- For `1 ≤ d` and `0 < ε`, nonemptiness of `A` yields nonemptiness of `sgdGridIndices d ε A`.
-/
theorem sgdGridIndices_nonempty {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : A.Nonempty) :
    (sgdGridIndices d ε A).Nonempty :=
  let ⟨_, hwA⟩ := hA
  let ⟨j, hj, _⟩ := exists_mem_sgdGridIndices_dist_le hd hε hwA
  ⟨j, hj⟩

/-- Helper bounding integer coordinates inside `[a, b]` with `b ≤ a + L`. -/
private lemma int_mem_range_image_of_Icc {a b L : ℝ} (hb : b ≤ a + L) {k : ℤ}
    (hak : a ≤ (k : ℝ)) (hkb : (k : ℝ) ≤ b) :
    k ∈ (Finset.range (Nat.ceil L + 1)).image (fun t : ℕ ↦ ⌈a⌉ + (t : ℤ)) := by
  have hk_ge : ⌈a⌉ ≤ k := Int.ceil_le.mpr hak
  have hle_ceil : (k : ℝ) ≤ (⌈a⌉ : ℝ) + (Nat.ceil L : ℝ) := by
    have ha_ceil : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
    have hL_ceil : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    linarith
  have hk_le : k ≤ ⌈a⌉ + (Nat.ceil L : ℤ) := by
    have : ((k : ℤ) : ℝ) ≤ ((⌈a⌉ + (Nat.ceil L : ℤ) : ℤ) : ℝ) := by
      push_cast; exact hle_ceil
    exact Int.cast_le.mp this
  refine Finset.mem_image.mpr ⟨(k - ⌈a⌉).toNat, Finset.mem_range.mpr ?_, ?_⟩
  · have hsub : 0 ≤ k - ⌈a⌉ := sub_nonneg.mpr hk_ge
    omega
  · have hsub : 0 ≤ k - ⌈a⌉ := sub_nonneg.mpr hk_ge
    rw [Int.toNat_of_nonneg hsub]; omega

/-- Bounded subsets `A ⊆ ℝ^d` have finite active grid index sets `sgdGridIndices d ε A`. -/
theorem sgdGridIndices_finite_of_isBounded {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) :
    (sgdGridIndices d ε A).Finite := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [sgdGridIndices]
  obtain ⟨R, hR_sub⟩ := hA.subset_closedBall 0
  have hsd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let B : ℝ := (ε + max R 0) * Real.sqrt d / ε
  have hB : 0 ≤ B := by positivity
  let S_i : Finset ℤ :=
    (Finset.range (Nat.ceil (2 * B) + 1)).image (fun t : ℕ ↦ ⌈-B - 1 / 2⌉ + (t : ℤ))
  have hsub :
      sgdGridIndices d ε A ⊆ (Fintype.piFinset fun _ : Fin d ↦ S_i : Set (Fin d → ℤ)) := by
    intro j hj
    obtain ⟨w, hw_ball, hwA⟩ := hj
    have hw_R : dist w 0 ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hR_sub hwA)).trans (le_max_left _ _)
    have hj_w : dist (sgdGridCenter d ε j) w ≤ ε := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp hw_ball
    have hj_zero : ‖sgdGridCenter d ε j‖ ≤ ε + max R 0 := by
      rw [← dist_zero_right]
      exact (dist_triangle _ w 0).trans (add_le_add hj_w hw_R)
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have hcoord : |sgdGridCenter d ε j i| ≤ ε + max R 0 := by
      have h1 := PiLp.norm_apply_le (sgdGridCenter d ε j) i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans hj_zero
    rw [sgdGridCenter_apply, abs_le] at hcoord
    have hmul : (0 : ℝ) < Real.sqrt d / ε := div_pos hsd_pos hε
    have h1 := mul_le_mul_of_nonneg_right hcoord.1 hmul.le
    have h2 := mul_le_mul_of_nonneg_right hcoord.2 hmul.le
    have hid : (((2 * (j i : ℝ) + 1) * ε) / (2 * Real.sqrt d)) * (Real.sqrt d / ε) =
        (j i : ℝ) + 1 / 2 := by
      field_simp [hε.ne', hsd_pos.ne']
    have hB_eq : (ε + max R 0) * (Real.sqrt d / ε) = B := by dsimp [B]; ring
    have hB_neg : -(ε + max R 0) * (Real.sqrt d / ε) = -B := by dsimp [B]; ring
    rw [hid] at h1 h2
    rw [hB_neg] at h1
    rw [hB_eq] at h2
    have hlo : -B - 1 / 2 ≤ (j i : ℝ) := by linarith
    have hhi : (j i : ℝ) ≤ B - 1 / 2 := by linarith
    exact int_mem_range_image_of_Icc (a := -B - 1 / 2) (b := B - 1 / 2) (L := 2 * B)
      (by linarith) hlo hhi
  exact (Fintype.piFinset fun _ : Fin d ↦ S_i).finite_toSet.subset hsub

/-- Characterization: `A` is bounded iff `sgdGridIndices d ε A` is finite (`1 ≤ d`, `0 < ε`). -/
theorem isBounded_iff_sgdGridIndices_finite {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {A : Set (EuclideanSpace ℝ (Fin d))} :
    Bornology.IsBounded A ↔ (sgdGridIndices d ε A).Finite := by
  refine ⟨sgdGridIndices_finite_of_isBounded hd hε, fun hfin ↦ ?_⟩
  have hcov : A ⊆ ⋃ j ∈ sgdGridIndices d ε A, Metric.closedBall (sgdGridCenter d ε j) ε := by
    intro w hwA
    obtain ⟨j, hj, hdist⟩ := exists_mem_sgdGridIndices_dist_le hd hε hwA
    exact mem_iUnion₂.mpr ⟨j, hj, Metric.mem_closedBall.mpr (hdist.trans (half_le_self hε.le))⟩
  exact ((Bornology.isBounded_biUnion hfin).mpr fun _ _ ↦ Metric.isBounded_closedBall).subset hcov

/-- Positive cardinality `1 ≤ sgdGridCoverCard d ε A` for nonempty bounded `A`. -/
theorem sgdGridCoverCard_pos_of_nonempty {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) :
    1 ≤ sgdGridCoverCard d ε A :=
  Nat.succ_le_of_lt ((Set.ncard_pos (sgdGridIndices_finite_of_isBounded hd hε hAbdd)).mpr
    (sgdGridIndices_nonempty hd hε hAne))

/-- Grid covering cardinality bound in terms of internal `(ε / 2)`-covering number:
if `Metric.coveringNumber (Real.toNNReal (ε / 2)) A ≠ ⊤`, then `sgdGridIndices d ε A` is finite and
`sgdGridCoverCard d ε A ≤ (Nat.ceil (3 * Real.sqrt d) + 1) ^ d * (coveringNumber (ε / 2) A).toNat`.
-/
theorem sgdGridIndices_ncard_le_mul_coveringNumber {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hcov : Metric.coveringNumber (Real.toNNReal (ε / 2)) A ≠ ⊤) :
    (sgdGridIndices d ε A).Finite ∧
      sgdGridCoverCard d ε A ≤
        (Nat.ceil (3 * Real.sqrt d) + 1) ^ d *
          (Metric.coveringNumber (Real.toNNReal (ε / 2)) A).toNat := by
  obtain ⟨C, -, hCfin, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber hcov
  let C_fin : Finset (EuclideanSpace ℝ (Fin d)) := hCfin.toFinset
  have hsd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let L : ℝ := 3 * Real.sqrt d
  let boxCoord (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) : Finset ℤ :=
    (Finset.range (Nat.ceil L + 1)).image
      (fun t : ℕ ↦ ⌈y i * Real.sqrt d / ε - 1 / 2 - L / 2⌉ + (t : ℤ))
  let boxFin (y : EuclideanSpace ℝ (Fin d)) : Finset (Fin d → ℤ) :=
    Fintype.piFinset (boxCoord y)
  have hsub :
      sgdGridIndices d ε A ⊆ ((C_fin.biUnion boxFin : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
    intro j hj
    obtain ⟨w, hw_ball, hwA⟩ := hj
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hCcov
    rcases mem_iUnion₂.mp (hCcov hwA) with ⟨y, hyC, hwy⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal _ (half_pos hε).le] at hwy
    have hj_w : dist (sgdGridCenter d ε j) w ≤ ε := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp hw_ball
    have hj_y : dist (sgdGridCenter d ε j) y ≤ 3 * ε / 2 := by
      have htri := dist_triangle (sgdGridCenter d ε j) w y
      linarith
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, hCfin.mem_toFinset.mpr hyC, ?_⟩)
    rw [Fintype.mem_piFinset]
    intro i
    have hcoord_diff : |sgdGridCenter d ε j i - y i| ≤ 3 * ε / 2 := by
      have h1 := PiLp.norm_apply_le (sgdGridCenter d ε j - y) i
      rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
      exact h1.trans hj_y
    rw [sgdGridCenter_apply, abs_le] at hcoord_diff
    have hmul : (0 : ℝ) < Real.sqrt d / ε := div_pos hsd_pos hε
    have h1 := mul_le_mul_of_nonneg_right hcoord_diff.1 hmul.le
    have h2 := mul_le_mul_of_nonneg_right hcoord_diff.2 hmul.le
    have hid : ((((2 * (j i : ℝ) + 1) * ε) / (2 * Real.sqrt d) - y i) * (Real.sqrt d / ε)) =
        ((j i : ℝ) + 1 / 2) - y i * Real.sqrt d / ε := by
      field_simp [hε.ne', hsd_pos.ne']
    have h32 : (-(3 * ε / 2)) * (Real.sqrt d / ε) = -(L / 2) := by
      dsimp [L]; field_simp [hε.ne']
    have h32' : (3 * ε / 2) * (Real.sqrt d / ε) = L / 2 := by
      dsimp [L]; field_simp [hε.ne']
    rw [hid, h32] at h1
    rw [hid, h32'] at h2
    let a : ℝ := y i * Real.sqrt d / ε - 1 / 2 - L / 2
    let b : ℝ := y i * Real.sqrt d / ε - 1 / 2 + L / 2
    have hba : b ≤ a + L := by dsimp [a, b]; linarith
    have hak : a ≤ (j i : ℝ) := by dsimp [a]; linarith
    have hkb : (j i : ℝ) ≤ b := by dsimp [b]; linarith
    exact int_mem_range_image_of_Icc hba hak hkb
  have hfin : (sgdGridIndices d ε A).Finite := (C_fin.biUnion boxFin).finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have hncard_le : sgdGridCoverCard d ε A ≤ (C_fin.biUnion boxFin).card := by
    rw [sgdGridCoverCard_def, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have hbi_le : (C_fin.biUnion boxFin).card ≤ ∑ y ∈ C_fin, (boxFin y).card :=
    Finset.card_biUnion_le
  have hbox_le : ∀ y, (boxFin y).card ≤ (Nat.ceil L + 1) ^ d := fun y ↦ by
    calc (boxFin y).card = ∏ i : Fin d, (boxCoord y i).card := Fintype.card_piFinset _
      _ ≤ ∏ _i : Fin d, (Nat.ceil L + 1) :=
          Finset.prod_le_prod fun i _ ↦ Finset.card_image_le.trans_eq (Finset.card_range _)
      _ = (Nat.ceil L + 1) ^ d := by simp
  have hC_card : C_fin.card = (Metric.coveringNumber (Real.toNNReal (ε / 2)) A).toNat := by
    rw [← ENat.toNat_natCast C_fin.card, ← Set.encard_coe_eq_coe_finsetCard, hCfin.coe_toFinset,
      hCcard]
  calc sgdGridCoverCard d ε A
      ≤ ∑ y ∈ C_fin, (boxFin y).card := hncard_le.trans hbi_le
    _ ≤ ∑ _y ∈ C_fin, (Nat.ceil L + 1) ^ d := Finset.sum_le_sum fun y _ ↦ hbox_le y
    _ = C_fin.card * (Nat.ceil L + 1) ^ d := by simp [Finset.sum_const]
    _ = (Nat.ceil (3 * Real.sqrt d) + 1) ^ d *
          (Metric.coveringNumber (Real.toNNReal (ε / 2)) A).toNat := by
        rw [hC_card, mul_comm]

/-- Extended-nonnegative grid cover count $\sum_{j \in \mathbb{Z}^d} \mathbf{1}_{j \in
\mathcal{N}_\epsilon(A)} \in [0, \infty]$ of a subset `A ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sgdGridCount (d : ℕ) (ε : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ∑' j : Fin d → ℤ, (sgdGridIndices d ε A).indicator (fun _ ↦ (1 : ℝ≥0∞)) j

/-- Definitional unfolding of `sgdGridCount`. -/
theorem sgdGridCount_def (d : ℕ) (ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    sgdGridCount d ε A =
      ∑' j : Fin d → ℤ, (sgdGridIndices d ε A).indicator (fun _ ↦ (1 : ℝ≥0∞)) j := by
  rfl

/-- When `sgdGridIndices d ε A` is finite, `sgdGridCount d ε A` equals its finite cardinality. -/
theorem sgdGridCount_eq_of_finite {d : ℕ} {ε : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hfin : (sgdGridIndices d ε A).Finite) :
    sgdGridCount d ε A = (hfin.toFinset.card : ℝ≥0∞) := by
  rw [sgdGridCount, tsum_eq_sum (s := hfin.toFinset)]
  · calc ∑ j ∈ hfin.toFinset, (sgdGridIndices d ε A).indicator (fun _ ↦ (1 : ℝ≥0∞)) j
        = ∑ _j ∈ hfin.toFinset, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun j hj ↦ Set.indicator_of_mem (hfin.mem_toFinset.mp hj) _
      _ = (hfin.toFinset.card : ℝ≥0∞) := by simp
  · intro j hj
    have hnot : j ∉ sgdGridIndices d ε A := fun h ↦ hj (hfin.mem_toFinset.mpr h)
    exact Set.indicator_of_notMem hnot _

/-- When `sgdGridIndices d ε A` is infinite, `sgdGridCount d ε A = ⊤`. -/
theorem sgdGridCount_eq_top_of_infinite {d : ℕ} {ε : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hinf : ¬ (sgdGridIndices d ε A).Finite) :
    sgdGridCount d ε A = ⊤ := by
  by_contra hne
  let N : ℕ := Nat.ceil (sgdGridCount d ε A).toReal + 1
  have hlt : sgdGridCount d ε A < N := by
    have hreal : (sgdGridCount d ε A).toReal < (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.le_ceil (sgdGridCount d ε A).toReal]
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr hreal
  have hInf : (sgdGridIndices d ε A).Infinite := hinf
  obtain ⟨F, hFA, hFcard⟩ := hInf.exists_subset_card_eq N
  have hsum : (N : ℝ≥0∞) ≤ sgdGridCount d ε A := by
    rw [sgdGridCount]
    calc (N : ℝ≥0∞) = (F.card : ℝ≥0∞) := by rw [hFcard]
      _ = ∑ _j ∈ F, (1 : ℝ≥0∞) := by simp
      _ = ∑ j ∈ F, (sgdGridIndices d ε A).indicator (fun _ ↦ (1 : ℝ≥0∞)) j :=
          Finset.sum_congr rfl fun j hj ↦
            (Set.indicator_of_mem (hFA hj) (fun _ ↦ (1 : ℝ≥0∞))).symm
      _ ≤ ∑' j : Fin d → ℤ, (sgdGridIndices d ε A).indicator (fun _ ↦ (1 : ℝ≥0∞)) j :=
          sum_le_tsum F
  exact absurd (hsum.trans_lt hlt) (lt_irrefl _)

/-- `sgdGridCount d ε A < ⊤` if and only if `sgdGridIndices d ε A` is finite. -/
theorem sgdGridCount_lt_top_iff {d : ℕ} {ε : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} :
    sgdGridCount d ε A < ⊤ ↔ (sgdGridIndices d ε A).Finite := by
  constructor
  · intro hlt
    by_contra hinf
    exact absurd hlt (not_lt_of_ge (sgdGridCount_eq_top_of_infinite hinf).ge)
  · intro hfin
    rw [sgdGridCount_eq_of_finite hfin]
    exact ENNReal.natCast_lt_top _

/-- `0 < sgdGridCount d ε A` if and only if `sgdGridIndices d ε A` is nonempty. -/
theorem sgdGridCount_pos_iff {d : ℕ} {ε : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} :
    0 < sgdGridCount d ε A ↔ (sgdGridIndices d ε A).Nonempty := by
  constructor
  · intro hpos
    by_contra hempty
    have h0 : sgdGridIndices d ε A = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    have heq : sgdGridCount d ε A = 0 := by
      simp [sgdGridCount, h0]
    exact absurd (heq ▸ hpos) (lt_irrefl 0)
  · rintro ⟨j, hj⟩
    have h1 : (1 : ℝ≥0∞) ≤ sgdGridCount d ε A := by
      rw [sgdGridCount]
      have hterm : (1 : ℝ≥0∞) = (sgdGridIndices d ε A).indicator (fun _ ↦ (1 : ℝ≥0∞)) j :=
        (Set.indicator_of_mem hj (fun _ ↦ (1 : ℝ≥0∞))).symm
      exact hterm.le.trans
        (le_tsum (fun k ↦ (sgdGridIndices d ε A).indicator (fun _ ↦ (1 : ℝ≥0∞)) k) j)
    exact zero_lt_one.trans_le h1

/-- When `sgdGridIndices d ε A` is finite, `(sgdGridCount d ε A).toReal` equals
`(sgdGridCoverCard d ε A : ℝ)`. -/
theorem sgdGridCount_toReal_eq {d : ℕ} {ε : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hfin : (sgdGridIndices d ε A).Finite) :
    (sgdGridCount d ε A).toReal = (sgdGridCoverCard d ε A : ℝ) := by
  rw [sgdGridCount_eq_of_finite hfin, ENNReal.toReal_natCast, sgdGridCoverCard_def,
    ← Set.ncard_coe_finset, hfin.coe_toFinset]

/-- Measurability of `x ↦ sgdGridCount d ε (W_set x)` with respect to an arbitrary $\sigma$-algebra
`mΩ` whenever all grid-membership events `{x | j ∈ sgdGridIndices d ε (W_set x)}` are
`mΩ`-measurable. -/
theorem measurable_sgdGridCount_of_meas {Ω : Type*} (mΩ : MeasurableSpace Ω)
    {d : ℕ} {ε : ℝ} {W_set : Ω → Set (EuclideanSpace ℝ (Fin d))}
    (hW : ∀ j : Fin d → ℤ, MeasurableSet[mΩ] {x : Ω | j ∈ sgdGridIndices d ε (W_set x)}) :
    @Measurable Ω ℝ≥0∞ mΩ _ (fun x ↦ sgdGridCount d ε (W_set x)) := by
  let : MeasurableSpace Ω := mΩ
  exact Measurable.tsum fun j ↦ measurable_const.indicator (hW j)

end GridCoverings

section CouplingSigmaAlgebras

/-- Finite-sample prefix projection `sgdPrefix n ω = (ω 0, ..., ω (n - 1))` from `ℕ → Z` to
`Fin n → Z`. -/
def sgdPrefix {Z : Type*} (n : ℕ) (ω : ℕ → Z) : Fin n → Z :=
  fun i ↦ ω i.1

/-- Definitional unfolding of `sgdPrefix`. -/
theorem sgdPrefix_def {Z : Type*} (n : ℕ) (ω : ℕ → Z) :
    sgdPrefix n ω = fun i : Fin n ↦ ω i.1 := by rfl

/-- Measurability of `sgdPrefix n : (ℕ → Z) → (Fin n → Z)`. -/
theorem measurable_sgdPrefix {Z : Type*} [MeasurableSpace Z] (n : ℕ) :
    Measurable (sgdPrefix n : (ℕ → Z) → (Fin n → Z)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

/-- Pushing forward the countable i.i.d. product measure `Measure.infinitePi (fun _ ↦ μ)` along
`sgdPrefix n` recovers `Measure.pi (fun _ : Fin n ↦ μ)`. -/
theorem map_sgdPrefix_infinitePi {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ) :
    Measure.map (sgdPrefix n) (Measure.infinitePi fun _ : ℕ ↦ μ) =
      Measure.pi fun _ : Fin n ↦ μ := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_sgdPrefix n) (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set Z := fun k ↦ if h : k < n then s ⟨k, h⟩ else Set.univ
  have ht_meas : ∀ k ∈ Finset.range n, MeasurableSet (t k) := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    simpa [t, hk_lt] using hs ⟨k, hk_lt⟩
  have hpre : sgdPrefix n ⁻¹' Set.pi Set.univ s = Set.pi (Finset.range n : Set ℕ) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Finset.mem_coe, Finset.mem_range,
      sgdPrefix_def, t, true_implies]
    constructor
    · intro h k hk
      simpa [hk] using h ⟨k, hk⟩
    · intro h i
      simpa [i.isLt] using h i.1 i.isLt
  rw [hpre, Measure.infinitePi_pi _ ht_meas]
  have hprod : ∏ k ∈ Finset.range n, μ (t k) = ∏ i : Fin n, μ (s i) := by
    rw [← Fin.prod_univ_eq_prod_range (fun k ↦ μ (t k)) n]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [t, i.isLt]
  exact hprod

/-- Empirical-risk $\sigma$-algebra $\mathfrak{F}$ on $\mathcal{Z}^\infty$ (`main.tex`, l. 593),
generated by $\{\omega \mapsto \hat{\mathcal{L}}(\mathrm{prefix}_n(\omega), w) \mid
n \ge 1, w \in \mathbb{R}^d\}$. -/
@[instance_reducible]
noncomputable def sgdEmpRiskSigma {Z : Type*} {d : ℕ}
    (ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ) : MeasurableSpace (ℕ → Z) :=
  ⨆ (n : ℕ) (_ : 1 ≤ n) (w : EuclideanSpace ℝ (Fin d)),
    MeasurableSpace.comap (fun ω ↦ empRisk ℓ (sgdPrefix n ω) w) inferInstance

/-- Grid-membership $\sigma$-algebra $\mathfrak{G}$ on $\mathcal{Z}^\infty$ (`main.tex`, l. 593)
for fixed algorithm randomness $u \in \mathcal{U}$, generated by the events
$\{j \in \mathcal{N}_\epsilon(\mathrm{prefix}_n(\omega) \mid u)\}$ for `n ≥ 1`, rational
`ε > 0`, and `j : Fin d → ℤ`. -/
@[instance_reducible]
def sgdGridSigma {Z : Type*} {d : ℕ}
    (W_set : (n : ℕ) → (Fin n → Z) → Set (EuclideanSpace ℝ (Fin d))) :
    MeasurableSpace (ℕ → Z) :=
  MeasurableSpace.generateFrom
    {A : Set (ℕ → Z) | ∃ (n : ℕ) (_ : 1 ≤ n) (ε : ℚ) (_ : 0 < ε) (j : Fin d → ℤ),
      A = {ω : ℕ → Z | j ∈ sgdGridIndices d (ε : ℝ) (W_set n (sgdPrefix n ω))}}

/-- Definitional unfolding of `sgdGridSigma`. -/
theorem sgdGridSigma_def {Z : Type*} {d : ℕ}
    (W_set : (n : ℕ) → (Fin n → Z) → Set (EuclideanSpace ℝ (Fin d))) :
    sgdGridSigma W_set = MeasurableSpace.generateFrom
      {A : Set (ℕ → Z) | ∃ (n : ℕ) (_ : 1 ≤ n) (ε : ℚ) (_ : 0 < ε) (j : Fin d → ℤ),
        A = {ω : ℕ → Z | j ∈ sgdGridIndices d (ε : ℝ) (W_set n (sgdPrefix n ω))}} := by rfl

/-- Generator membership in `sgdGridSigma`. -/
theorem measurableSet_sgdGridSigma_mem {Z : Type*} {d : ℕ}
    (W_set : (n : ℕ) → (Fin n → Z) → Set (EuclideanSpace ℝ (Fin d)))
    {n : ℕ} (hn : 1 ≤ n) {ε : ℚ} (hε : 0 < ε) (j : Fin d → ℤ) :
    MeasurableSet[sgdGridSigma W_set]
      {ω : ℕ → Z | j ∈ sgdGridIndices d (ε : ℝ) (W_set n (sgdPrefix n ω))} :=
  MeasurableSpace.measurableSet_generateFrom ⟨n, hn, ε, hε, j, rfl⟩

/-- `sgdEmpRiskSigma ℓ` is a sub-$\sigma$-algebra of the product $\sigma$-algebra on `ℕ → Z`
whenever `z ↦ ℓ z w` is measurable for every `w`. -/
theorem sgdEmpRiskSigma_le {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    {ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : ∀ w, Measurable fun z ↦ ℓ z w) :
    sgdEmpRiskSigma ℓ ≤ (inferInstance : MeasurableSpace (ℕ → Z)) := by
  refine iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun w ↦ ?_
  exact ((measurable_empRisk (hℓ w)).comp (measurable_sgdPrefix n)).comap_le

/-- `sgdGridSigma W_set` is a sub-$\sigma$-algebra of the product $\sigma$-algebra on `ℕ → Z`
whenever every grid-membership event is product-measurable. -/
theorem sgdGridSigma_le {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    {W_set : (n : ℕ) → (Fin n → Z) → Set (EuclideanSpace ℝ (Fin d))}
    (hgrid : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℚ), 0 < ε → ∀ (j : Fin d → ℤ),
      MeasurableSet {ω : ℕ → Z | j ∈ sgdGridIndices d (ε : ℝ) (W_set n (sgdPrefix n ω))}) :
    sgdGridSigma W_set ≤ (inferInstance : MeasurableSpace (ℕ → Z)) := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro A ⟨n, hn, ε, hε, j, rfl⟩
  exact hgrid n hn ε hε j

/-- Measurability of `ω ↦ ENNReal.ofReal (Real.exp (lam * genError μ ℓ (sgdPrefix n ω) w ^ 2))`
with respect to `sgdEmpRiskSigma ℓ`. -/
theorem measurable_exp_genError_sgdEmpRiskSigma {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    (μ : Measure Z) {ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    @Measurable (ℕ → Z) ℝ≥0∞ (sgdEmpRiskSigma ℓ) _
      (fun ω ↦ ENNReal.ofReal (Real.exp (lam * genError μ ℓ (sgdPrefix n ω) w ^ 2))) := by
  have hemp : @Measurable (ℕ → Z) ℝ (sgdEmpRiskSigma ℓ) _
      (fun ω ↦ empRisk ℓ (sgdPrefix n ω) w) := by
    rw [measurable_iff_comap_le]
    exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le w le_rfl))
  let mF : MeasurableSpace (ℕ → Z) := sgdEmpRiskSigma ℓ
  let : MeasurableSpace (ℕ → Z) := mF
  have hgen : @Measurable (ℕ → Z) ℝ mF _ (fun ω ↦ genError μ ℓ (sgdPrefix n ω) w) := by
    simp only [genError_def]
    exact (@measurable_const ℝ (ℕ → Z) _ mF (popRisk μ ℓ w)).sub hemp
  exact (((hgen.pow_const 2).const_mul lam).exp).ennreal_ofReal

/-- **$\sigma$-algebra $M$-coupling assumption** (`a:M`, `main.tex`, ll. 592–595):
for sub-$\sigma$-algebras `F, G ≤ mΩ`, `1 ≤ M` and
`P (A ∩ B) ≤ M * P A * P B` for all `F`-measurable `A` and `G`-measurable `B`. -/
def HasSGDMCoupling {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    (F G : MeasurableSpace Ω) (M : ℝ) : Prop :=
  1 ≤ M ∧ ∀ ⦃A B : Set Ω⦄, MeasurableSet[F] A → MeasurableSet[G] B →
    P (A ∩ B) ≤ ENNReal.ofReal M * P A * P B

/-- Definitional unfolding of `HasSGDMCoupling`. -/
theorem hasSGDMCoupling_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    (F G : MeasurableSpace Ω) (M : ℝ) :
    HasSGDMCoupling P F G M =
      (1 ≤ M ∧ ∀ ⦃A B : Set Ω⦄, MeasurableSet[F] A → MeasurableSet[G] B →
        P (A ∩ B) ≤ ENNReal.ofReal M * P A * P B) := by rfl

/-- Logical equivalence characterizing `HasSGDMCoupling`. -/
theorem hasSGDMCoupling_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    (F G : MeasurableSpace Ω) (M : ℝ) :
    HasSGDMCoupling P F G M ↔
      1 ≤ M ∧ ∀ ⦃A B : Set Ω⦄, MeasurableSet[F] A → MeasurableSet[G] B →
        P (A ∩ B) ≤ ENNReal.ofReal M * P A * P B :=
  Iff.rfl

private lemma exists_monotone_simpleFunc_approx {Ω : Type*} (H mΩ : MeasurableSpace Ω)
    (hH : H ≤ mΩ) {g : Ω → ℝ≥0∞} (hg : @Measurable Ω ℝ≥0∞ H _ g) :
    ∃ ψ : ℕ → @SimpleFunc Ω H ℝ≥0∞,
      Monotone (fun k ω ↦ (ψ k : Ω → ℝ≥0∞) ω) ∧
      (∀ ω, g ω = ⨆ k, (ψ k : Ω → ℝ≥0∞) ω) ∧
      ∀ k, @Measurable Ω ℝ≥0∞ mΩ _ (ψ k : Ω → ℝ≥0∞) := by
  let : MeasurableSpace Ω := H
  exact ⟨SimpleFunc.eapprox g, fun _ _ hmn ω ↦ SimpleFunc.monotone_eapprox g hmn ω,
    fun ω ↦ (SimpleFunc.iSup_eapprox_apply hg ω).symm,
    fun k ↦ (SimpleFunc.eapprox g k).measurable.mono hH le_rfl⟩

private lemma simpleFunc_piecewise_const_apply {Ω : Type*} (H : MeasurableSpace Ω)
    (B : Set Ω) (hB : MeasurableSet[H] B) (c : ℝ≥0∞) (ω : Ω) :
    (@SimpleFunc.piecewise Ω ℝ≥0∞ H B hB
      (@SimpleFunc.const Ω ℝ≥0∞ H c) (@SimpleFunc.const Ω ℝ≥0∞ H 0)) ω =
      B.indicator (fun _ ↦ c) ω := by
  let : MeasurableSpace Ω := H
  change (SimpleFunc.piecewise B hB (SimpleFunc.const Ω c) (SimpleFunc.const Ω 0)) ω = _
  rw [SimpleFunc.coe_piecewise]
  by_cases hb : ω ∈ B <;> simp [hb]

private lemma simpleFunc_measurable_mono {Ω : Type*} {H mΩ : MeasurableSpace Ω}
    (hH : H ≤ mΩ) (ψ : @SimpleFunc Ω H ℝ≥0∞) :
    @Measurable Ω ℝ≥0∞ mΩ _ (ψ : Ω → ℝ≥0∞) := by
  let : MeasurableSpace Ω := H
  exact ψ.measurable.mono hH le_rfl

/-- Decoupling Lebesgue integral inequality from `HasSGDMCoupling`:
for nonnegative `F`-measurable `f` and `G`-measurable `g`,
`∫⁻ ω, f ω * g ω ∂P ≤ M * (∫⁻ ω, f ω ∂P) * (∫⁻ ω, g ω ∂P)`. -/
theorem HasSGDMCoupling.lintegral_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {F G : MeasurableSpace Ω} {M : ℝ} (hC : HasSGDMCoupling P F G M)
    (hF : F ≤ mΩ) (hG : G ≤ mΩ) {f g : Ω → ℝ≥0∞}
    (hf : @Measurable Ω ℝ≥0∞ F _ f) (hg : @Measurable Ω ℝ≥0∞ G _ g) :
    ∫⁻ ω, f ω * g ω ∂P ≤ ENNReal.ofReal M * (∫⁻ ω, f ω ∂P) * (∫⁻ ω, g ω ∂P) := by
  let : MeasurableSpace Ω := mΩ
  have h_set_sfG : ∀ (A : Set Ω), MeasurableSet[F] A →
      ∀ (ψ : @SimpleFunc Ω G ℝ≥0∞),
        ∫⁻ ω, A.indicator 1 ω * ψ ω ∂P ≤
          ENNReal.ofReal M * (∫⁻ ω, A.indicator 1 ω ∂P) * (∫⁻ ω, ψ ω ∂P) := by
    intro A hA ψ
    refine @SimpleFunc.induction Ω ℝ≥0∞ G _ (fun ψ ↦
      ∫⁻ ω, A.indicator 1 ω * ψ ω ∂P ≤
        ENNReal.ofReal M * (∫⁻ ω, A.indicator 1 ω ∂P) * (∫⁻ ω, ψ ω ∂P)) ?_ ?_ ψ
    · intro c B hB
      have hA' : MeasurableSet[mΩ] A := hF A hA
      have hB' : MeasurableSet[mΩ] B := hG B hB
      have hpcw := simpleFunc_piecewise_const_apply G B hB c
      have hLHS : ∫⁻ ω, A.indicator 1 ω * (@SimpleFunc.piecewise Ω ℝ≥0∞ G B hB
          (@SimpleFunc.const Ω ℝ≥0∞ G c) (@SimpleFunc.const Ω ℝ≥0∞ G 0)) ω ∂P =
          c * P (A ∩ B) := by
        have hfun : (fun ω ↦ A.indicator 1 ω * (@SimpleFunc.piecewise Ω ℝ≥0∞ G B hB
            (@SimpleFunc.const Ω ℝ≥0∞ G c) (@SimpleFunc.const Ω ℝ≥0∞ G 0)) ω) =
            (A ∩ B).indicator (fun _ ↦ c) := by
          ext ω; rw [hpcw ω]
          by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
        rw [hfun, lintegral_indicator (hA'.inter hB'), setLIntegral_const]
      have hRHS_A : ∫⁻ ω, A.indicator 1 ω ∂P = P A := by
        rw [lintegral_indicator hA']
        simp only [Pi.one_apply, setLIntegral_const, one_mul]
      have hRHS_B : ∫⁻ ω, (@SimpleFunc.piecewise Ω ℝ≥0∞ G B hB
          (@SimpleFunc.const Ω ℝ≥0∞ G c) (@SimpleFunc.const Ω ℝ≥0∞ G 0)) ω ∂P =
          c * P B := by
        have hfun : (fun ω ↦ (@SimpleFunc.piecewise Ω ℝ≥0∞ G B hB
            (@SimpleFunc.const Ω ℝ≥0∞ G c) (@SimpleFunc.const Ω ℝ≥0∞ G 0)) ω) =
            B.indicator (fun _ ↦ c) := funext hpcw
        rw [hfun, lintegral_indicator hB', setLIntegral_const]
      rw [hLHS, hRHS_A, hRHS_B]
      calc c * P (A ∩ B)
          ≤ c * (ENNReal.ofReal M * P A * P B) := by gcongr; exact hC.2 hA hB
        _ = ENNReal.ofReal M * P A * (c * P B) := by ring
    · intro ψ₁ ψ₂ _ h1 h2
      have hψ₁ : Measurable (ψ₁ : Ω → ℝ≥0∞) := simpleFunc_measurable_mono hG ψ₁
      have hψ₂ : Measurable (ψ₂ : Ω → ℝ≥0∞) := simpleFunc_measurable_mono hG ψ₂
      have hAind : Measurable (A.indicator (1 : Ω → ℝ≥0∞)) :=
        measurable_const.indicator (hF A hA)
      calc ∫⁻ ω, A.indicator 1 ω * (ψ₁ + ψ₂) ω ∂P
          = ∫⁻ ω, (A.indicator 1 ω * ψ₁ ω + A.indicator 1 ω * ψ₂ ω) ∂P := by
              refine lintegral_congr fun ω ↦ ?_
              simp [mul_add]
        _ = ∫⁻ ω, A.indicator 1 ω * ψ₁ ω ∂P + ∫⁻ ω, A.indicator 1 ω * ψ₂ ω ∂P :=
            lintegral_add_left (hAind.mul hψ₁) _
        _ ≤ ENNReal.ofReal M * (∫⁻ ω, A.indicator 1 ω ∂P) * (∫⁻ ω, ψ₁ ω ∂P) +
              ENNReal.ofReal M * (∫⁻ ω, A.indicator 1 ω ∂P) * (∫⁻ ω, ψ₂ ω ∂P) := add_le_add h1 h2
        _ = ENNReal.ofReal M * (∫⁻ ω, A.indicator 1 ω ∂P) *
              (∫⁻ ω, (ψ₁ + ψ₂) ω ∂P) := by
            rw [← mul_add, ← lintegral_add_left hψ₁]
            rfl
  have h_set_g : ∀ (A : Set Ω), MeasurableSet[F] A →
      ∫⁻ ω, A.indicator 1 ω * g ω ∂P ≤
        ENNReal.ofReal M * (∫⁻ ω, A.indicator 1 ω ∂P) * (∫⁻ ω, g ω ∂P) := by
    intro A hA
    have hAind : Measurable (A.indicator (1 : Ω → ℝ≥0∞)) :=
      measurable_const.indicator (hF A hA)
    obtain ⟨ψk, hmono, hsup, hψ_meas⟩ := exists_monotone_simpleFunc_approx G mΩ hG hg
    have hsup_mul : (fun ω ↦ A.indicator 1 ω * g ω) =
        fun ω ↦ ⨆ k, A.indicator 1 ω * (ψk k : Ω → ℝ≥0∞) ω := by
      ext ω; rw [hsup ω, ENNReal.mul_iSup]
    have hm_prod : ∀ k, Measurable (fun ω ↦ A.indicator 1 ω * (ψk k : Ω → ℝ≥0∞) ω) :=
      fun k ↦ hAind.mul (hψ_meas k)
    have hmono_prod : Monotone fun k ω ↦ A.indicator 1 ω * (ψk k : Ω → ℝ≥0∞) ω :=
      fun _ _ hmn ω ↦ by dsimp; gcongr; exact hmono hmn ω
    rw [hsup_mul, lintegral_iSup hm_prod hmono_prod]
    have hg_int : ∫⁻ ω, g ω ∂P = ⨆ k, ∫⁻ ω, (ψk k : Ω → ℝ≥0∞) ω ∂P := by
      rw [← lintegral_iSup hψ_meas hmono]
      exact lintegral_congr fun ω ↦ hsup ω
    rw [hg_int, ENNReal.mul_iSup]
    exact iSup_mono fun k ↦ h_set_sfG A hA (ψk k)
  have h_sfF_g : ∀ (φ : @SimpleFunc Ω F ℝ≥0∞),
      ∫⁻ ω, φ ω * g ω ∂P ≤
        ENNReal.ofReal M * (∫⁻ ω, φ ω ∂P) * (∫⁻ ω, g ω ∂P) := by
    intro φ
    refine @SimpleFunc.induction Ω ℝ≥0∞ F _ (fun φ ↦
      ∫⁻ ω, φ ω * g ω ∂P ≤
        ENNReal.ofReal M * (∫⁻ ω, φ ω ∂P) * (∫⁻ ω, g ω ∂P)) ?_ ?_ φ
    · intro c A hA
      have hpcw := simpleFunc_piecewise_const_apply F A hA c
      have h1 : (fun ω ↦ (@SimpleFunc.piecewise Ω ℝ≥0∞ F A hA
          (@SimpleFunc.const Ω ℝ≥0∞ F c) (@SimpleFunc.const Ω ℝ≥0∞ F 0)) ω * g ω) =
          fun ω ↦ c * (A.indicator 1 ω * g ω) := by
        ext ω; rw [hpcw ω]
        by_cases ha : ω ∈ A <;> simp [ha]
      have h2 : (fun ω ↦ (@SimpleFunc.piecewise Ω ℝ≥0∞ F A hA
          (@SimpleFunc.const Ω ℝ≥0∞ F c) (@SimpleFunc.const Ω ℝ≥0∞ F 0)) ω) =
          fun ω ↦ c * A.indicator 1 ω := by
        ext ω; rw [hpcw ω]
        by_cases ha : ω ∈ A <;> simp [ha]
      have hAind : Measurable (A.indicator (1 : Ω → ℝ≥0∞)) :=
        measurable_const.indicator (hF A hA)
      have hg' : Measurable g := hg.mono hG le_rfl
      have hprod_m : Measurable (fun ω ↦ A.indicator 1 ω * g ω) := hAind.mul hg'
      rw [h1, h2, lintegral_const_mul c hprod_m, lintegral_const_mul c hAind]
      calc c * ∫⁻ ω, A.indicator 1 ω * g ω ∂P
          ≤ c * (ENNReal.ofReal M * (∫⁻ ω, A.indicator 1 ω ∂P) * (∫⁻ ω, g ω ∂P)) := by
            gcongr; exact h_set_g A hA
        _ = ENNReal.ofReal M * (c * ∫⁻ ω, A.indicator 1 ω ∂P) * (∫⁻ ω, g ω ∂P) := by ring
    · intro φ₁ φ₂ _ h1 h2
      have hφ₁ : Measurable (φ₁ : Ω → ℝ≥0∞) := simpleFunc_measurable_mono hF φ₁
      have hφ₂ : Measurable (φ₂ : Ω → ℝ≥0∞) := simpleFunc_measurable_mono hF φ₂
      have hg' : Measurable g := hg.mono hG le_rfl
      calc ∫⁻ ω, (φ₁ + φ₂) ω * g ω ∂P
          = ∫⁻ ω, (φ₁ ω * g ω + φ₂ ω * g ω) ∂P := by
              refine lintegral_congr fun ω ↦ ?_
              simp [add_mul]
        _ = ∫⁻ ω, φ₁ ω * g ω ∂P + ∫⁻ ω, φ₂ ω * g ω ∂P :=
            lintegral_add_left (hφ₁.mul hg') _
        _ ≤ ENNReal.ofReal M * (∫⁻ ω, φ₁ ω ∂P) * (∫⁻ ω, g ω ∂P) +
              ENNReal.ofReal M * (∫⁻ ω, φ₂ ω ∂P) * (∫⁻ ω, g ω ∂P) := add_le_add h1 h2
        _ = ENNReal.ofReal M * (∫⁻ ω, (φ₁ + φ₂) ω ∂P) * (∫⁻ ω, g ω ∂P) := by
            have hd : ENNReal.ofReal M * (∫⁻ ω, φ₁ ω ∂P) * (∫⁻ ω, g ω ∂P) +
                ENNReal.ofReal M * (∫⁻ ω, φ₂ ω ∂P) * (∫⁻ ω, g ω ∂P) =
                ENNReal.ofReal M * (∫⁻ ω, φ₁ ω ∂P + ∫⁻ ω, φ₂ ω ∂P) * (∫⁻ ω, g ω ∂P) := by ring
            rw [hd, ← lintegral_add_left hφ₁]
            rfl
  obtain ⟨φk, hmono, hsup, hφ_meas⟩ := exists_monotone_simpleFunc_approx F mΩ hF hf
  have hg' : Measurable g := hg.mono hG le_rfl
  have hsup_mul : (fun ω ↦ f ω * g ω) = fun ω ↦ ⨆ k, (φk k : Ω → ℝ≥0∞) ω * g ω := by
    ext ω; rw [hsup ω, ENNReal.iSup_mul]
  have hm_prod : ∀ k, Measurable (fun ω ↦ (φk k : Ω → ℝ≥0∞) ω * g ω) :=
    fun k ↦ (hφ_meas k).mul hg'
  have hmono_prod : Monotone fun k ω ↦ (φk k : Ω → ℝ≥0∞) ω * g ω :=
    fun _ _ hmn ω ↦ by dsimp; gcongr; exact hmono hmn ω
  rw [hsup_mul, lintegral_iSup hm_prod hmono_prod]
  have hf_int : ∫⁻ ω, f ω ∂P = ⨆ k, ∫⁻ ω, (φk k : Ω → ℝ≥0∞) ω ∂P := by
    rw [← lintegral_iSup hφ_meas hmono]
    exact lintegral_congr fun ω ↦ hsup ω
  rw [hf_int, ENNReal.mul_iSup, ENNReal.iSup_mul]
  exact iSup_mono fun k ↦ h_sfF_g (φk k)

end CouplingSigmaAlgebras

section TrajectorySupError

/-- Trajectory supremum absolute generalization error
$\sup_{w \in \mathcal{W}} |\mathrm{gen}(s, w)|$ (`main.tex`, l. 600). -/
noncomputable def supTrajAbsGenError {Z : Type*} [MeasurableSpace Z] {n d : ℕ}
    (μ : Measure Z) (ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin n → Z)
    (W_set : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun w ↦ |genError μ ℓ s w|) '' W_set)

/-- Definitional unfolding of `supTrajAbsGenError`. -/
theorem supTrajAbsGenError_def {Z : Type*} [MeasurableSpace Z] {n d : ℕ}
    (μ : Measure Z) (ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin n → Z)
    (W_set : Set (EuclideanSpace ℝ (Fin d))) :
    supTrajAbsGenError μ ℓ s W_set = sSup ((fun w ↦ |genError μ ℓ s w|) '' W_set) := by rfl

/-- Over the empty trajectory set, `supTrajAbsGenError` is `0`. -/
@[simp]
theorem supTrajAbsGenError_empty {Z : Type*} [MeasurableSpace Z] {n d : ℕ}
    (μ : Measure Z) (ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin n → Z) :
    supTrajAbsGenError μ ℓ s ∅ = 0 := by
  simp [supTrajAbsGenError_def]

/-- Nonnegativity of `supTrajAbsGenError`. -/
theorem supTrajAbsGenError_nonneg {Z : Type*} [MeasurableSpace Z] {n d : ℕ}
    (μ : Measure Z) (ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin n → Z)
    (W_set : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ supTrajAbsGenError μ ℓ s W_set := by
  rcases W_set.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp
  · by_cases hbdd : BddAbove ((fun w ↦ |genError μ ℓ s w|) '' W_set)
    · exact (abs_nonneg _).trans (le_csSup hbdd (Set.mem_image_of_mem _ hw))
    · simp [supTrajAbsGenError_def, Real.sSup_of_not_bddAbove hbdd]

/-- When `ℓ z w ∈ [0, 1]`, `supTrajAbsGenError μ ℓ s W_set ≤ 1`. -/
theorem supTrajAbsGenError_le_one {Z : Type*} [MeasurableSpace Z] {n d : ℕ}
    (hn : 1 ≤ n) (μ : Measure Z) [IsProbabilityMeasure μ]
    {ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    (s : Fin n → Z) (W_set : Set (EuclideanSpace ℝ (Fin d))) :
    supTrajAbsGenError μ ℓ s W_set ≤ 1 := by
  rcases W_set.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine csSup_le (Set.Nonempty.image _ hne) ?_
    rintro _ ⟨w, _, rfl⟩
    have h := abs_genError_le_of_mem_Icc (μ := μ) hn
      (hℓ.comp measurable_prodMk_right).aemeasurable
      (ae_of_all _ fun z ↦ hℓ01 z w) (fun i ↦ hℓ01 (s i) w)
    linarith

/-- Discretization distortion bound (`main.tex`, l. 624):
for any `j* ∈ sgdGridIndices d ε W_set` maximizing `j ↦ genError μ ℓ s (sgdGridCenter d ε j) ^ 2`,
`supTrajAbsGenError μ ℓ s W_set ^ 2 ≤ genError μ ℓ s (sgdGridCenter d ε j*) ^ 2 + 4 * 𝔏 * ε`. -/
theorem supTrajAbsGenError_sq_le_of_sgdGridIndices {Z : Type*} [MeasurableSpace Z] {n d : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (μ : Measure Z) [IsProbabilityMeasure μ]
    {ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ z w, ℓ z w ∈ Set.Icc (0 : ℝ) 1)
    {𝔏 : ℝ} (h𝔏 : 0 ≤ 𝔏) (hLip : ∀ z w wh, |ℓ z w - ℓ z wh| ≤ 𝔏 * dist w wh)
    {ε : ℝ} (hε : 0 < ε) (s : Fin n → Z) {W_set : Set (EuclideanSpace ℝ (Fin d))}
    (hWne : W_set.Nonempty)
    {j_star : Fin d → ℤ} (hj_max : ∀ j ∈ sgdGridIndices d ε W_set,
      genError μ ℓ s (sgdGridCenter d ε j) ^ 2 ≤
        genError μ ℓ s (sgdGridCenter d ε j_star) ^ 2) :
    supTrajAbsGenError μ ℓ s W_set ^ 2 ≤
      genError μ ℓ s (sgdGridCenter d ε j_star) ^ 2 + 4 * 𝔏 * ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgen_diff : ∀ w wh : EuclideanSpace ℝ (Fin d),
      |genError μ ℓ s w - genError μ ℓ s wh| ≤ 2 * 𝔏 * dist w wh := by
    intro w wh
    have hi1 : Integrable (fun z ↦ ℓ z w) μ :=
      Integrable.of_mem_Icc 0 1 (hℓ.comp measurable_prodMk_right).aemeasurable
        (ae_of_all _ fun z ↦ hℓ01 z w)
    have hi2 : Integrable (fun z ↦ ℓ z wh) μ :=
      Integrable.of_mem_Icc 0 1 (hℓ.comp measurable_prodMk_right).aemeasurable
        (ae_of_all _ fun z ↦ hℓ01 z wh)
    have hpop : |popRisk μ ℓ w - popRisk μ ℓ wh| ≤ 𝔏 * dist w wh := by
      rw [popRisk_def, popRisk_def, ← integral_sub hi1 hi2]
      calc |∫ z, (ℓ z w - ℓ z wh) ∂μ|
          ≤ ∫ z, |ℓ z w - ℓ z wh| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _, 𝔏 * dist w wh ∂μ :=
            integral_mono_ae (hi1.sub hi2).abs (integrable_const _)
              (ae_of_all _ fun z ↦ hLip z w wh)
        _ = 𝔏 * dist w wh := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hemp : |empRisk ℓ s w - empRisk ℓ s wh| ≤ 𝔏 * dist w wh := by
      rw [empRisk_def, empRisk_def, ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hn_pos.le), ← Finset.sum_sub_distrib]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, (ℓ (s i) w - ℓ (s i) wh)|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |ℓ (s i) w - ℓ (s i) wh| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (𝔏 * dist w wh) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ hLip (s i) w wh) (inv_nonneg.mpr hn_pos.le)
        _ = 𝔏 * dist w wh := by
            simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
    rw [genError_def, genError_def]
    calc |(popRisk μ ℓ w - empRisk ℓ s w) - (popRisk μ ℓ wh - empRisk ℓ s wh)|
        = |(popRisk μ ℓ w - popRisk μ ℓ wh) - (empRisk ℓ s w - empRisk ℓ s wh)| := by ring_nf
      _ ≤ |popRisk μ ℓ w - popRisk μ ℓ wh| + |empRisk ℓ s w - empRisk ℓ s wh| := abs_sub _ _
      _ ≤ 𝔏 * dist w wh + 𝔏 * dist w wh := add_le_add hpop hemp
      _ = 2 * 𝔏 * dist w wh := by ring
  let M_rhs : ℝ := genError μ ℓ s (sgdGridCenter d ε j_star) ^ 2 + 4 * 𝔏 * ε
  have hM_nonneg : 0 ≤ M_rhs := by dsimp [M_rhs]; positivity
  have hsup_le : supTrajAbsGenError μ ℓ s W_set ≤ Real.sqrt M_rhs := by
    refine csSup_le (Set.Nonempty.image _ hWne) ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨j, hj, hdist⟩ := exists_mem_sgdGridIndices_dist_le hd hε hw
    have habs_w : |genError μ ℓ s w| ≤ 1 := by
      have h := abs_genError_le_of_mem_Icc (μ := μ) hn
        (hℓ.comp measurable_prodMk_right).aemeasurable
        (ae_of_all _ fun z ↦ hℓ01 z w) (fun i ↦ hℓ01 (s i) w)
      linarith
    have habs_j : |genError μ ℓ s (sgdGridCenter d ε j)| ≤ 1 := by
      have h := abs_genError_le_of_mem_Icc (μ := μ) hn
        (hℓ.comp measurable_prodMk_right).aemeasurable
        (ae_of_all _ fun z ↦ hℓ01 z (sgdGridCenter d ε j))
        (fun i ↦ hℓ01 (s i) (sgdGridCenter d ε j))
      linarith
    have hdiff_j := hgen_diff w (sgdGridCenter d ε j)
    have hsum_le : |genError μ ℓ s w + genError μ ℓ s (sgdGridCenter d ε j)| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith)
    have hsq_diff : genError μ ℓ s w ^ 2 - genError μ ℓ s (sgdGridCenter d ε j) ^ 2 ≤
        4 * 𝔏 * ε := by
      have hid : genError μ ℓ s w ^ 2 - genError μ ℓ s (sgdGridCenter d ε j) ^ 2 =
          (genError μ ℓ s w - genError μ ℓ s (sgdGridCenter d ε j)) *
            (genError μ ℓ s w + genError μ ℓ s (sgdGridCenter d ε j)) := by ring
      calc genError μ ℓ s w ^ 2 - genError μ ℓ s (sgdGridCenter d ε j) ^ 2
          ≤ |genError μ ℓ s w ^ 2 - genError μ ℓ s (sgdGridCenter d ε j) ^ 2| := le_abs_self _
        _ = |genError μ ℓ s w - genError μ ℓ s (sgdGridCenter d ε j)| *
              |genError μ ℓ s w + genError μ ℓ s (sgdGridCenter d ε j)| := by
            rw [hid, abs_mul]
        _ ≤ (2 * 𝔏 * dist w (sgdGridCenter d ε j)) * 2 :=
            mul_le_mul hdiff_j hsum_le (abs_nonneg _) (by positivity)
        _ ≤ (2 * 𝔏 * (ε / 2)) * 2 := by
            gcongr
        _ = 2 * 𝔏 * ε := by ring
        _ ≤ 4 * 𝔏 * ε := by nlinarith
    have hsq_le : |genError μ ℓ s w| ^ 2 ≤ M_rhs := by
      rw [sq_abs]
      linarith [hj_max j hj]
    exact Real.le_sqrt_of_sq_le hsq_le
  have hnonneg := supTrajAbsGenError_nonneg μ ℓ s W_set
  calc supTrajAbsGenError μ ℓ s W_set ^ 2
      ≤ Real.sqrt M_rhs ^ 2 := pow_le_pow_left₀ hnonneg hsup_le 2
    _ = M_rhs := Real.sq_sqrt hM_nonneg

end TrajectorySupError

end Papers.arxiv_2303_05369
