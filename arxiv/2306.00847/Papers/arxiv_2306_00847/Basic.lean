module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2 (v1: 2023-06-01), https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Core Definitions and Diophantine Classifications for `arXiv:2306.00847v2`

This module formalizes the foundational definitions, torus–cube Hausdorff measure bridge,
and Diophantine matrix classifications from Sections 1–2 of Taehyeong Kim, *On a Kurzweil type
theorem via ubiquity* (`arXiv:2306.00847v2`).

## Main declarations

* `torusProj`, `distIntVec`: canonical projection `ℝᵐ → (ℝ ⧸ ℤ)ᵐ` and supremum distance to `ℤᵐ`.
* `torusMeasure`, `torusMeasure_ball`, `torusMeasure_closedBall`: normalized product Haar
  measure on `(ℝ ⧸ ℤ)ᵐ` and exact volumes of small open and closed supremum-norm balls.
* `IsDecreasingWeight`, `IsNonnegDecreasingWeight`, `psiApproximableSet`,
  `torusPsiApproximableSet`: approximation weights and sets of `ψ`-approximable target vectors
  in `[0, 1]ᵐ` and `(ℝ ⧸ ℤ)ᵐ`.
* `hausdorffMeasure_Icc_eq_torus`, `hausdorffMeasure_psiApproximableSet_eq_torus`: comparison
  of `s`-dimensional Hausdorff measure between `[0, 1]ᵐ` and `(ℝ ⧸ ℤ)ᵐ`.
* `IsBadlyApproximableMatrix`, `IsSingularMatrix`, `IsNonSingularMatrix`, `returnSet`,
  `returnSeq`: matrix Diophantine classes, `ε`-return sets and sequences, and their dyadic
  characterizations (`isSingularMatrix_iff_dyadic`,
  `isNonSingularMatrix_iff_exists_infinite_returnSet`,
  `isBadlyApproximableMatrix_iff_exists_returnSet_eq_Ici`).
* `badApproxWeight`, `badApproxSetDelta`, `badApproxSet`, `badApproxSet_eq_iUnion_nat`:
  inhomogeneous badly approximable target sets.
-/

@[expose] public section

namespace Papers.arxiv_2306_00847

open scoped ENNReal Matrix NNReal Topology
open Filter Function MeasureTheory Set

noncomputable section

/-! ### Torus projection and supremum distance to the integer lattice -/

/-- The canonical coordinatewise quotient projection from `ℝᵐ` onto `(ℝ ⧸ ℤ)ᵐ`. -/
def torusProj {m : ℕ} (x : Fin m → ℝ) : UnitAddTorus (Fin m) :=
  fun i ↦ (x i : UnitAddCircle)

@[simp]
theorem torusProj_apply {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    torusProj x i = (x i : UnitAddCircle) :=
  rfl

@[simp] theorem torusProj_zero {m : ℕ} : torusProj (0 : Fin m → ℝ) = 0 := by
  ext i; simp [torusProj]

@[simp] theorem torusProj_add {m : ℕ} (x y : Fin m → ℝ) :
    torusProj (x + y) = torusProj x + torusProj y := by
  ext i; simp [torusProj]

@[simp] theorem torusProj_sub {m : ℕ} (x y : Fin m → ℝ) :
    torusProj (x - y) = torusProj x - torusProj y := by
  ext i; simp [torusProj]

@[simp] theorem torusProj_neg {m : ℕ} (x : Fin m → ℝ) :
    torusProj (-x) = -torusProj x := by
  ext i; simp [torusProj]

@[simp] theorem torusProj_intCast {m : ℕ} (k : Fin m → ℤ) :
    torusProj (fun i ↦ (k i : ℝ)) = 0 := by
  ext i; simp [torusProj, QuotientAddGroup.eq_zero_iff]

/-- The supremum distance `‖x‖_ℤ` from `x ∈ ℝᵐ` to the integer lattice `ℤᵐ`. -/
def distIntVec {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  ‖torusProj x‖

theorem distIntVec_def {m : ℕ} (x : Fin m → ℝ) : distIntVec x = ‖torusProj x‖ := rfl

/-- Expression of `distIntVec x` as the supremum of coordinate norms in `ℝ ⧸ ℤ`. -/
theorem distIntVec_eq_sup {m : ℕ} (x : Fin m → ℝ) :
    distIntVec x = ((Finset.univ.sup fun i ↦ ‖(x i : UnitAddCircle)‖₊ : ℝ≥0) : ℝ) :=
  rfl

theorem distIntVec_le_iff {m : ℕ} {x : Fin m → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    distIntVec x ≤ r ↔ ∀ i, ‖(x i : UnitAddCircle)‖ ≤ r :=
  pi_norm_le_iff_of_nonneg hr

theorem distIntVec_lt_iff {m : ℕ} {x : Fin m → ℝ} {r : ℝ} (hr : 0 < r) :
    distIntVec x < r ↔ ∀ i, ‖(x i : UnitAddCircle)‖ < r :=
  pi_norm_lt_iff hr

/-- For `1 ≤ m`, `distIntVec x` is the maximum of `|x i - round (x i)|` over `i : Fin m`. -/
theorem distIntVec_eq_sup' {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    distIntVec x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i - round (x i)|) := by
  refine le_antisymm ?_ ?_
  · have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i - round (x i)|) :=
      le_trans (abs_nonneg _)
        (Finset.le_sup' (fun j ↦ |x j - round (x j)|) (Finset.mem_univ (Classical.arbitrary _)))
    rw [distIntVec_le_iff hnonneg]
    intro i
    rw [UnitAddCircle.norm_eq]
    exact Finset.le_sup' (fun j ↦ |x j - round (x j)|) (Finset.mem_univ i)
  · have hle : ∀ i ∈ Finset.univ, |x i - round (x i)| ≤ distIntVec x := by
      intro i _
      rw [← UnitAddCircle.norm_eq]
      exact norm_le_pi_norm (torusProj x) i
    exact Finset.sup'_le Finset.univ_nonempty _ hle

@[simp] theorem distIntVec_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ distIntVec x := norm_nonneg _

theorem distIntVec_le_half {m : ℕ} (x : Fin m → ℝ) : distIntVec x ≤ 1 / 2 := by
  rw [distIntVec_le_iff (by norm_num)]
  intro i
  simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := (x i : UnitAddCircle))

@[simp] theorem distIntVec_add_intCast {m : ℕ} (x : Fin m → ℝ) (k : Fin m → ℤ) :
    distIntVec (x + fun i ↦ (k i : ℝ)) = distIntVec x := by simp [distIntVec]

@[simp] theorem distIntVec_sub_intCast {m : ℕ} (x : Fin m → ℝ) (k : Fin m → ℤ) :
    distIntVec (x - fun i ↦ (k i : ℝ)) = distIntVec x := by simp [distIntVec]

theorem distIntVec_le_norm {m : ℕ} (x : Fin m → ℝ) : distIntVec x ≤ ‖x‖ := by
  rw [distIntVec_le_iff (norm_nonneg x)]
  intro i
  rw [UnitAddCircle.norm_eq]
  have h1 : |x i - round (x i)| ≤ |x i - (0 : ℤ)| := round_le (x i) 0
  have h2 : |x i - (0 : ℤ)| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  exact h1.trans h2

theorem distIntVec_sub_le {m : ℕ} (x y : Fin m → ℝ) : distIntVec (x - y) ≤ ‖x - y‖ :=
  distIntVec_le_norm (x - y)

@[simp] theorem distIntVec_neg {m : ℕ} (x : Fin m → ℝ) :
    distIntVec (-x) = distIntVec x := by simp [distIntVec]

theorem dist_torusProj_eq {m : ℕ} (x y : Fin m → ℝ) :
    dist (torusProj x) (torusProj y) = distIntVec (x - y) := by
  rw [dist_eq_norm, ← torusProj_sub, distIntVec_def]

theorem lipschitzWith_torusProj {m : ℕ} : LipschitzWith 1 (@torusProj m) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_torusProj_eq, dist_eq_norm]
  exact distIntVec_sub_le x y

/-! ### Normalized Haar measure on `(ℝ ⧸ ℤ)ᵐ` and volumes of small balls -/

/-- The normalized Haar probability measure on `(ℝ ⧸ ℤ)ᵐ`. -/
def torusMeasure (m : ℕ) : Measure (UnitAddTorus (Fin m)) :=
  Measure.pi (fun _ : Fin m ↦ AddCircle.haarAddCircle)

theorem torusMeasure_def (m : ℕ) :
    torusMeasure m = Measure.pi (fun _ : Fin m ↦ AddCircle.haarAddCircle) :=
  rfl

instance instIsProbabilityMeasureTorusMeasure (m : ℕ) :
    IsProbabilityMeasure (torusMeasure m) := by
  unfold torusMeasure
  infer_instance

private lemma haarAddCircle_closedBall_zero {r : ℝ} (hrhalf : r < 1 / 2) :
    AddCircle.haarAddCircle (Metric.closedBall (0 : UnitAddCircle) r) = ENNReal.ofReal (2 * r) := by
  have hmp := AddCircle.measurePreserving_mk (1 : ℝ) (-(1 / 2 : ℝ))
  have hmeas : MeasurableSet (Metric.closedBall (0 : UnitAddCircle) r) :=
    Metric.isClosed_closedBall.measurableSet
  have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  have h1 : AddCircle.haarAddCircle (Metric.closedBall (0 : UnitAddCircle) r) =
      (volume.restrict (Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)))
        (QuotientAddGroup.mk ⁻¹' Metric.closedBall ((0 : ℝ) : UnitAddCircle) r) := by
    rw [← hvol_eq, ← hmp.map_eq, Measure.map_apply AddCircle.measurable_mk' hmeas]
    rfl
  have hpre_meas : MeasurableSet
      (QuotientAddGroup.mk ⁻¹' Metric.closedBall ((0 : ℝ) : UnitAddCircle) r) :=
    AddCircle.measurable_mk' hmeas
  rw [Measure.restrict_apply hpre_meas] at h1
  have hsub : Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) ⊆
      Metric.closedBall (0 : ℝ) (|(1 : ℝ)| / 2) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_one, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have hinter := AddCircle.coe_real_preimage_closedBall_inter_eq (1 : ℝ)
    (x := (0 : ℝ)) (ε := r) (Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) hsub
  have hlt : r < |(1 : ℝ)| / 2 := by simpa [abs_one] using hrhalf
  rw [ite_eq_left hlt] at hinter
  have hcb_sub : Metric.closedBall (0 : ℝ) r ⊆ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hy
    constructor <;> linarith [hy.1, hy.2]
  rw [inter_eq_left.mpr hcb_sub] at hinter
  rw [h1, hinter, Real.closedBall_eq_Icc, zero_sub, zero_add, Real.volume_Icc]
  congr 1
  ring

private lemma haarAddCircle_ball_zero {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    AddCircle.haarAddCircle (Metric.ball (0 : UnitAddCircle) r) = ENNReal.ofReal (2 * r) := by
  refine le_antisymm ?_ ?_
  · calc
      AddCircle.haarAddCircle (Metric.ball (0 : UnitAddCircle) r) ≤
          AddCircle.haarAddCircle (Metric.closedBall (0 : UnitAddCircle) r) :=
        measure_mono Metric.ball_subset_closedBall
      _ = ENNReal.ofReal (2 * r) := haarAddCircle_closedBall_zero hrhalf
  · let rk : ℕ → ℝ := fun k ↦ r - r / ((k : ℝ) + 2)
    have hrk_pos : ∀ k : ℕ, 0 < rk k := by
      intro k
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : r / ((k : ℝ) + 2) < r := div_lt_self hr0 hk
      dsimp [rk]
      linarith
    have hrk_lt : ∀ k : ℕ, rk k < r := by
      intro k
      have hdiv : 0 < r / ((k : ℝ) + 2) := by positivity
      dsimp [rk]
      linarith
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 * rk k)) atTop
        (𝓝 (ENNReal.ofReal (2 * r))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hdiv : Tendsto (fun k : ℕ ↦ r / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa [rk] using tendsto_const_nhds.mul (tendsto_const_nhds.sub hdiv)
    refine le_of_tendsto_of_tendsto' htend tendsto_const_nhds fun k ↦ ?_
    rw [← haarAddCircle_closedBall_zero ((hrk_lt k).trans hrhalf)]
    exact measure_mono (Metric.closedBall_subset_ball (hrk_lt k))

/-- Every closed ball of radius `r < 1 / 2` in `ℝ ⧸ ℤ` has Haar measure `2 * r`. -/
theorem haarAddCircle_closedBall (u : UnitAddCircle) {r : ℝ} (hrhalf : r < 1 / 2) :
    AddCircle.haarAddCircle (Metric.closedBall u r) = ENNReal.ofReal (2 * r) := by
  have hpre : (fun t : UnitAddCircle ↦ -u + t) ⁻¹' Metric.closedBall (0 : UnitAddCircle) r =
      Metric.closedBall u r := by
    ext t
    simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm]
  rw [← hpre, measure_preimage_add AddCircle.haarAddCircle (-u),
    haarAddCircle_closedBall_zero hrhalf]

/-- Every open ball of radius `0 < r < 1 / 2` in `ℝ ⧸ ℤ` has Haar measure `2 * r`. -/
theorem haarAddCircle_ball (u : UnitAddCircle) {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    AddCircle.haarAddCircle (Metric.ball u r) = ENNReal.ofReal (2 * r) := by
  have hpre : (fun t : UnitAddCircle ↦ -u + t) ⁻¹' Metric.ball (0 : UnitAddCircle) r =
      Metric.ball u r := by
    ext t
    simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_comm]
  rw [← hpre, measure_preimage_add AddCircle.haarAddCircle (-u),
    haarAddCircle_ball_zero hr0 hrhalf]

/-- Every closed supremum-norm ball of radius `0 < r < 1 / 2` in `(ℝ ⧸ ℤ)ᵐ` has measure
`(2 * r) ^ m`. -/
theorem torusMeasure_closedBall {m : ℕ} (z : UnitAddTorus (Fin m)) {r : ℝ}
    (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    torusMeasure m (Metric.closedBall z r) = ENNReal.ofReal ((2 * r) ^ m) := by
  unfold torusMeasure
  rw [Measure.pi_closedBall _ z hr0.le]
  simp only [haarAddCircle_closedBall _ hrhalf, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r)]

/-- Every open supremum-norm ball of radius `0 < r < 1 / 2` in `(ℝ ⧸ ℤ)ᵐ` has measure
`(2 * r) ^ m`. -/
theorem torusMeasure_ball {m : ℕ} (z : UnitAddTorus (Fin m)) {r : ℝ}
    (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    torusMeasure m (Metric.ball z r) = ENNReal.ofReal ((2 * r) ^ m) := by
  unfold torusMeasure
  rw [Measure.pi_ball _ z hr0]
  simp only [haarAddCircle_ball _ hr0 hrhalf, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r)]

/-! ### Approximation weights and `ψ`-approximable target sets -/

/-- A strictly positive decreasing approximation function `ψ : (0, ∞) → (0, ∞)`. -/
def IsDecreasingWeight (ψ : ℝ → ℝ) : Prop :=
  AntitoneOn ψ (Set.Ioi 0) ∧ ∀ r > 0, 0 < ψ r

/-- A nonnegative decreasing approximation function `ψ : (0, ∞) → [0, ∞)`. -/
def IsNonnegDecreasingWeight (ψ : ℝ → ℝ) : Prop :=
  AntitoneOn ψ (Set.Ioi 0) ∧ ∀ r > 0, 0 ≤ ψ r

theorem IsDecreasingWeight.toIsNonnegDecreasingWeight {ψ : ℝ → ℝ} (hψ : IsDecreasingWeight ψ) :
    IsNonnegDecreasingWeight ψ :=
  ⟨hψ.1, fun r hr ↦ (hψ.2 r hr).le⟩

/-- The set `W_A(ψ)` of `ψ`-approximable target vectors `b ∈ [0, 1]ᵐ` for `A ∈ M_{m,n}(ℝ)`. -/
def psiApproximableSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℝ → ℝ) :
    Set (Fin m → ℝ) :=
  {b ∈ Set.Icc (0 : Fin m → ℝ) 1 |
    {q : Fin n → ℤ | distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) < ψ ‖q‖}.Infinite}

/-- The set of `ψ`-approximable points on the torus `(ℝ ⧸ ℤ)ᵐ` for `A ∈ M_{m,n}(ℝ)`. -/
def torusPsiApproximableSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℝ → ℝ) :
    Set (UnitAddTorus (Fin m)) :=
  {x : UnitAddTorus (Fin m) |
    {q : Fin n → ℤ | dist (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) x < ψ ‖q‖}.Infinite}

theorem torusPsiApproximableSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℝ → ℝ) :
    torusPsiApproximableSet A ψ =
      {x : UnitAddTorus (Fin m) |
        {q : Fin n → ℤ | dist (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))) x < ψ ‖q‖}.Infinite} :=
  rfl

theorem psiApproximableSet_eq_Icc_inter_preimage {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℝ → ℝ) :
    psiApproximableSet A ψ =
      Set.Icc (0 : Fin m → ℝ) 1 ∩ torusProj ⁻¹' (torusPsiApproximableSet A ψ) := by
  ext b
  simp only [psiApproximableSet, torusPsiApproximableSet, mem_ofPred_eq, mem_inter_iff,
    mem_preimage, dist_torusProj_eq]

theorem psiApproximableSet_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ : ∀ r ≥ 0, ψ₁ r ≤ ψ₂ r) :
    psiApproximableSet A ψ₁ ⊆ psiApproximableSet A ψ₂ := by
  intro b ⟨hb0, hb⟩
  refine ⟨hb0, hb.mono fun q hq ↦ lt_of_lt_of_le hq (hψ ‖q‖ (norm_nonneg q))⟩

theorem torusPsiApproximableSet_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ : ∀ r ≥ 0, ψ₁ r ≤ ψ₂ r) :
    torusPsiApproximableSet A ψ₁ ⊆ torusPsiApproximableSet A ψ₂ := by
  intro x hx
  exact hx.mono fun q hq ↦ lt_of_lt_of_le hq (hψ ‖q‖ (norm_nonneg q))

/-! ### Hausdorff measure bridge between `[0, 1]ᵐ` and `(ℝ ⧸ ℤ)ᵐ` -/

private def halfCube {m : ℕ} (ε : Fin m → Bool) : Set (Fin m → ℝ) :=
  {x | ∀ i, x i ∈ if ε i then Set.Ioc 0 (1 / 2) else Set.Ioc (1 / 2) 1}

private def closedHalfCube {m : ℕ} (ε : Fin m → Bool) : Set (Fin m → ℝ) :=
  {x | ∀ i, x i ∈ if ε i then Set.Icc 0 (1 / 2) else Set.Icc (1 / 2) 1}

private def unitHalfOpenCube (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1)

private lemma measurableSet_halfCube {m : ℕ} (ε : Fin m → Bool) :
    MeasurableSet (halfCube ε) := by
  have h : halfCube ε = Set.pi Set.univ
      (fun i ↦ if ε i then Set.Ioc (0 : ℝ) (1 / 2) else Set.Ioc (1 / 2) 1) := by
    ext x
    simp [halfCube]
  rw [h]
  refine MeasurableSet.univ_pi fun i ↦ ?_
  split_ifs <;> exact measurableSet_Ioc

private lemma halfCube_subset_unitHalfOpenCube {m : ℕ} (ε : Fin m → Bool) :
    halfCube ε ⊆ unitHalfOpenCube m := by
  intro x hx i _
  have hxi := hx i
  split_ifs at hxi with hε
  · exact ⟨hxi.1, hxi.2.trans (by norm_num)⟩
  · exact ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hxi.1, hxi.2⟩

private lemma unitHalfOpenCube_subset_Icc {m : ℕ} :
    unitHalfOpenCube m ⊆ Set.Icc (0 : Fin m → ℝ) 1 := by
  intro x hx
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · exact le_of_lt (hx i trivial).1
  · exact (hx i trivial).2

private lemma iUnion_halfCube_eq {m : ℕ} :
    (⋃ ε : Fin m → Bool, halfCube ε) = unitHalfOpenCube m := by
  refine subset_antisymm (iUnion_subset fun ε ↦ halfCube_subset_unitHalfOpenCube ε) ?_
  intro x hx
  refine mem_iUnion.2 ⟨fun i ↦ decide (x i ≤ 1 / 2), fun i ↦ ?_⟩
  dsimp only
  split_ifs with hdec
  · exact ⟨(hx i trivial).1, of_decide_eq_true hdec⟩
  · have hgt : 1 / 2 < x i := not_le.mp (of_decide_eq_false (Bool.not_eq_true _ ▸ hdec))
    exact ⟨hgt, (hx i trivial).2⟩

private lemma pairwiseDisjoint_halfCube {m : ℕ} :
    Pairwise (Disjoint on (@halfCube m)) := by
  intro ε₁ ε₂ hne
  change Disjoint (halfCube ε₁) (halfCube ε₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  cases hε₁ : ε₁ i <;> cases hε₂ : ε₂ i
  · rfl
  · simp [hε₁] at h1
    simp [hε₂] at h2
    linarith [h1.1, h2.2]
  · simp [hε₁] at h1
    simp [hε₂] at h2
    linarith [h1.2, h2.1]
  · rfl

private lemma iUnion_closedHalfCube_eq {m : ℕ} :
    (⋃ ε : Fin m → Bool, closedHalfCube ε) = Set.Icc (0 : Fin m → ℝ) 1 := by
  refine subset_antisymm (iUnion_subset fun ε x hx ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩) ?_
  · have hxi := hx i
    change (0 : ℝ) ≤ x i
    split_ifs at hxi with hε
    · exact hxi.1
    · linarith [hxi.1]
  · have hxi := hx i
    change x i ≤ (1 : ℝ)
    split_ifs at hxi with hε
    · linarith [hxi.2]
    · exact hxi.2
  · intro x hx
    refine mem_iUnion.2 ⟨fun i ↦ decide (x i ≤ 1 / 2), fun i ↦ ?_⟩
    dsimp only
    split_ifs with hdec
    · exact ⟨hx.1 i, of_decide_eq_true hdec⟩
    · have hgt : 1 / 2 < x i := not_le.mp (of_decide_eq_false (Bool.not_eq_true _ ▸ hdec))
      exact ⟨hgt.le, hx.2 i⟩

private lemma isometry_torusProj_closedHalfCube {m : ℕ} (ε : Fin m → Bool) :
    Isometry (fun x : closedHalfCube ε ↦ torusProj x.1) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  change dist (torusProj x.1) (torusProj y.1) = dist x.1 y.1
  rw [dist_torusProj_eq, dist_eq_norm, Pi.norm_def, distIntVec_eq_sup]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm]
  change ‖((x.1 i - y.1 i : ℝ) : UnitAddCircle)‖ = ‖x.1 i - y.1 i‖
  rw [Real.norm_eq_abs, AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero, abs_one]
  have hx := x.2 i
  have hy := y.2 i
  split_ifs at hx hy with hε <;> rw [abs_le] <;>
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma isometry_torusProj_halfCube {m : ℕ} (ε : Fin m → Bool) :
    Isometry (fun x : halfCube ε ↦ torusProj x.1) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  have hsub : halfCube ε ⊆ closedHalfCube ε := by
    intro z hz i
    have hzi := hz i
    split_ifs at hzi ⊢ <;> exact Ioc_subset_Icc_self hzi
  exact (isometry_torusProj_closedHalfCube ε).dist_eq ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩

private lemma bijOn_torusProj_unitHalfOpenCube (m : ℕ) :
    BijOn (@torusProj m) (unitHalfOpenCube m) univ := by
  let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin m ↦ (0 : ℝ))
  refine ⟨fun _ _ ↦ trivial, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : x ∈ {z : Fin m → ℝ | ∀ i, z i ∈ Ioc (0 : ℝ) (0 + 1)} := by
      simpa [unitHalfOpenCube] using hx
    have hy' : y ∈ {z : Fin m → ℝ | ∀ i, z i ∈ Ioc (0 : ℝ) (0 + 1)} := by
      simpa [unitHalfOpenCube] using hy
    have h1 : e.symm ⟨x, hx'⟩ = e.symm ⟨y, hy'⟩ := by
      ext i
      exact congr_fun hxy i
    exact congr_arg Subtype.val (e.symm.injective h1)
  · intro u _
    refine ⟨(e u).1, ?_, ?_⟩
    · intro i _
      simpa using (e u).2 i
    · ext i
      exact congr_fun (e.symm_apply_apply u) i

private lemma measure_inter_biUnion_finset {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (M : ι → Set α) (hM_meas : ∀ i, MeasurableSet (M i))
    (hM_disj : Pairwise (Disjoint on M)) (F : Finset ι) :
    μ (S ∩ ⋃ i ∈ F, M i) = ∑ i ∈ F, μ (S ∩ M i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.sum_insert ha, ← ih, Finset.set_biUnion_insert,
      ← measure_inter_add_sdiff (S ∩ (M a ∪ ⋃ i ∈ F, M i)) (hM_meas a)]
    congr 1
    · congr 1
      ext x
      simp only [mem_inter_iff, mem_union]
      tauto
    · congr 1
      ext x
      simp only [Set.mem_sdiff, mem_inter_iff, mem_union, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨hxS, hxa | ⟨i, hiF, hxi⟩⟩, hnot⟩
        · exact absurd hxa hnot
        · exact ⟨hxS, i, hiF, hxi⟩
      · rintro ⟨hxS, i, hiF, hxi⟩
        refine ⟨⟨hxS, Or.inr ⟨i, hiF, hxi⟩⟩, fun hxa ↦ ?_⟩
        have hne : a ≠ i := fun heq ↦ ha (heq ▸ hiF)
        exact Set.disjoint_left.1 (hM_disj hne) hxa hxi

private lemma hausdorffMeasure_preimage_inter_unitHalfOpenCube {m : ℕ}
    {s : ℝ} (hs : 0 ≤ s) (T : Set (UnitAddTorus (Fin m))) :
    μH[s] (torusProj ⁻¹' T ∩ unitHalfOpenCube m) = μH[s] T := by
  let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin m ↦ (0 : ℝ))
  have hbij := bijOn_torusProj_unitHalfOpenCube m
  let E : (Fin m → Bool) → Set (UnitAddTorus (Fin m)) := fun ε ↦ torusProj '' halfCube ε
  have hE_meas : ∀ ε, MeasurableSet (E ε) := by
    intro ε
    have hpre : E ε = e ⁻¹' {y : {x : Fin m → ℝ // ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)} |
        y.1 ∈ halfCube ε} := by
      ext u
      simp only [E, mem_image, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ {z : Fin m → ℝ | ∀ i, z i ∈ Ioc (0 : ℝ) (0 + 1)} := by
          simpa [unitHalfOpenCube] using halfCube_subset_unitHalfOpenCube ε hx
        have heq : e (torusProj x) = ⟨x, hx'⟩ := by
          apply e.symm.injective
          ext i
          simp [e, torusProj]
        rw [heq]
        exact hx
      · intro hu
        refine ⟨(e u).1, hu, ?_⟩
        ext i
        exact congr_fun (e.symm_apply_apply u) i
    rw [hpre]
    exact e.measurable (measurable_subtype_coe (measurableSet_halfCube ε))
  have hE_disj : Pairwise (Disjoint on E) := by
    intro ε₁ ε₂ hne
    change Disjoint (E ε₁) (E ε₂)
    rw [Set.disjoint_left]
    rintro u ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hxeq⟩
    have hx12 := hbij.injOn (halfCube_subset_unitHalfOpenCube ε₁ hx₁)
      (halfCube_subset_unitHalfOpenCube ε₂ hx₂) hxeq.symm
    subst hx12
    exact Set.disjoint_left.1 (pairwiseDisjoint_halfCube hne) hx₁ hx₂
  have hE_union : (⋃ ε : Fin m → Bool, E ε) = univ := by
    rw [← image_iUnion, iUnion_halfCube_eq]
    exact hbij.image_eq
  have hpiece : ∀ ε : Fin m → Bool,
      μH[s] (torusProj ⁻¹' T ∩ halfCube ε) = μH[s] (T ∩ E ε) := by
    intro ε
    have himg : torusProj '' (torusProj ⁻¹' T ∩ halfCube ε) = T ∩ E ε := by
      ext u
      simp only [E, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨x, ⟨hxT, hxε⟩, rfl⟩
        exact ⟨hxT, x, hxε, rfl⟩
      · rintro ⟨huT, x, hxε, rfl⟩
        exact ⟨x, ⟨huT, hxε⟩, rfl⟩
    have hsub_img : (Subtype.val : halfCube ε → Fin m → ℝ) ''
        {x : halfCube ε | x.1 ∈ torusProj ⁻¹' T} = torusProj ⁻¹' T ∩ halfCube ε := by
      ext x
      simp [and_comm]
    have htor_img : (fun x : halfCube ε ↦ torusProj x.1) ''
        {x : halfCube ε | x.1 ∈ torusProj ⁻¹' T} = T ∩ E ε := by
      rw [← himg]
      ext u
      simp [and_comm]
    have hiso_sub : Isometry (Subtype.val : halfCube ε → Fin m → ℝ) :=
      Isometry.of_dist_eq fun _ _ ↦ rfl
    conv_lhs => rw [← hsub_img, Isometry.hausdorffMeasure_image hiso_sub (Or.inl hs)]
    conv_rhs => rw [← htor_img,
      Isometry.hausdorffMeasure_image (isometry_torusProj_halfCube ε) (Or.inl hs)]
  have hL_eq : torusProj ⁻¹' T ∩ unitHalfOpenCube m =
      torusProj ⁻¹' T ∩ ⋃ ε ∈ (Finset.univ : Finset (Fin m → Bool)), halfCube ε := by
    rw [← iUnion_halfCube_eq]
    simp
  have hR_eq : T = T ∩ ⋃ ε ∈ (Finset.univ : Finset (Fin m → Bool)), E ε := by
    have hE_fin : (⋃ ε ∈ (Finset.univ : Finset (Fin m → Bool)), E ε) = univ := by
      simp only [Finset.mem_univ, iUnion_true]
      exact hE_union
    rw [hE_fin, inter_univ]
  conv_lhs =>
    rw [hL_eq, measure_inter_biUnion_finset μH[s] (torusProj ⁻¹' T) halfCube measurableSet_halfCube
      pairwiseDisjoint_halfCube Finset.univ]
  conv_rhs =>
    rw [hR_eq, measure_inter_biUnion_finset μH[s] T E hE_meas hE_disj Finset.univ]
  exact Finset.sum_congr rfl fun i _ ↦ hpiece i

/-- The `m`-dimensional Hausdorff measure of `[0, 1]ᵐ` equals `1`. -/
theorem hausdorffMeasure_Icc_eq_one (m : ℕ) :
    μH[(m : ℝ)] (Set.Icc (0 : Fin m → ℝ) 1) = 1 := by
  have hcard : ((Fintype.card (Fin m) : ℕ) : ℝ) = (m : ℝ) := by simp
  rw [← hcard, MeasureTheory.hausdorffMeasure_pi_real, Real.volume_Icc_pi]
  simp

/-- The `m`-dimensional Hausdorff measure of `(ℝ ⧸ ℤ)ᵐ` equals `1`. -/
theorem hausdorffMeasure_torus_univ_eq_one (m : ℕ) :
    μH[(m : ℝ)] (Set.univ : Set (UnitAddTorus (Fin m))) = 1 := by
  rw [← hausdorffMeasure_preimage_inter_unitHalfOpenCube (Nat.cast_nonneg m) univ,
    preimage_univ, univ_inter]
  have hcard : ((Fintype.card (Fin m) : ℕ) : ℝ) = (m : ℝ) := by simp
  rw [← hcard, MeasureTheory.hausdorffMeasure_pi_real, unitHalfOpenCube, volume_pi_pi]
  simp

/-- For all `0 ≤ s ≤ m`, `[0, 1]ᵐ` and `(ℝ ⧸ ℤ)ᵐ` have the same `s`-dimensional Hausdorff
measure (`⊤` for `0 ≤ s < m`, and `1` for `s = m`). -/
theorem hausdorffMeasure_Icc_eq_torus {m : ℕ} {s : ℝ} (hsm : s ≤ (m : ℝ)) :
    μH[s] (Set.Icc (0 : Fin m → ℝ) 1) =
      μH[s] (Set.univ : Set (UnitAddTorus (Fin m))) := by
  rcases hsm.eq_or_lt with rfl | hlt
  · rw [hausdorffMeasure_Icc_eq_one, hausdorffMeasure_torus_univ_eq_one]
  · have h1 : μH[(m : ℝ)] (Set.Icc (0 : Fin m → ℝ) 1) ≠ 0 := by
      rw [hausdorffMeasure_Icc_eq_one]
      exact one_ne_zero
    have h2 : μH[(m : ℝ)] (Set.univ : Set (UnitAddTorus (Fin m))) ≠ 0 := by
      rw [hausdorffMeasure_torus_univ_eq_one]
      exact one_ne_zero
    have htop1 := (MeasureTheory.Measure.hausdorffMeasure_zero_or_top hlt
      (Set.Icc (0 : Fin m → ℝ) 1)).resolve_left h1
    have htop2 := (MeasureTheory.Measure.hausdorffMeasure_zero_or_top hlt
      (Set.univ : Set (UnitAddTorus (Fin m)))).resolve_left h2
    rw [htop1, htop2]

/-- The `s`-dimensional Hausdorff measure of `torusPsiApproximableSet A ψ` is at most that of
`psiApproximableSet A ψ`. -/
theorem hausdorffMeasure_torusPsiApproximableSet_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    μH[s] (torusPsiApproximableSet A ψ) ≤ μH[s] (psiApproximableSet A ψ) := by
  rw [← hausdorffMeasure_preimage_inter_unitHalfOpenCube hs,
    psiApproximableSet_eq_Icc_inter_preimage, inter_comm]
  exact measure_mono (inter_subset_inter_left _ unitHalfOpenCube_subset_Icc)

/-- The `s`-dimensional Hausdorff measure of `psiApproximableSet A ψ` is at most `2 ^ m` times
that of `torusPsiApproximableSet A ψ`. -/
theorem hausdorffMeasure_psiApproximableSet_le_two_pow_mul {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    μH[s] (psiApproximableSet A ψ) ≤
      (2 : ℝ≥0∞) ^ m * μH[s] (torusPsiApproximableSet A ψ) := by
  have hsub : psiApproximableSet A ψ ⊆
      ⋃ ε : Fin m → Bool, (psiApproximableSet A ψ ∩ closedHalfCube ε) := by
    intro b hb
    have hb' := hb.1
    rw [← iUnion_closedHalfCube_eq, mem_iUnion] at hb'
    rcases hb' with ⟨ε, hε⟩
    exact mem_iUnion.2 ⟨ε, hb, hε⟩
  calc
    μH[s] (psiApproximableSet A ψ) ≤
        μH[s] (⋃ ε : Fin m → Bool, (psiApproximableSet A ψ ∩ closedHalfCube ε)) :=
      measure_mono hsub
    _ ≤ ∑ ε : Fin m → Bool, μH[s] (psiApproximableSet A ψ ∩ closedHalfCube ε) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin m → Bool, μH[s] (torusPsiApproximableSet A ψ) := by
      refine Finset.sum_le_sum fun ε _ ↦ ?_
      have hsub_img : (Subtype.val : closedHalfCube ε → Fin m → ℝ) ''
          {x : closedHalfCube ε | x.1 ∈ psiApproximableSet A ψ} =
          psiApproximableSet A ψ ∩ closedHalfCube ε := by
        ext x
        simp [and_comm]
      have hiso_sub : Isometry (Subtype.val : closedHalfCube ε → Fin m → ℝ) :=
        Isometry.of_dist_eq fun _ _ ↦ rfl
      rw [← hsub_img, Isometry.hausdorffMeasure_image hiso_sub (Or.inl hs),
        ← Isometry.hausdorffMeasure_image (isometry_torusProj_closedHalfCube ε) (Or.inl hs)]
      refine measure_mono ?_
      rintro u ⟨x, hx, rfl⟩
      rw [mem_ofPred_eq, psiApproximableSet_eq_Icc_inter_preimage] at hx
      exact hx.2
    _ = (2 : ℝ≥0∞) ^ m * μH[s] (torusPsiApproximableSet A ψ) := by
      simp [Finset.sum_const, Fintype.card_fin]

/-- For every `s ≥ 0`, `psiApproximableSet A ψ` has zero `s`-dimensional Hausdorff measure if and
only if `torusPsiApproximableSet A ψ` does. -/
theorem hausdorffMeasure_psiApproximableSet_eq_zero_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    μH[s] (psiApproximableSet A ψ) = 0 ↔ μH[s] (torusPsiApproximableSet A ψ) = 0 := by
  constructor
  · intro h
    exact nonpos_iff_eq_zero.1 ((hausdorffMeasure_torusPsiApproximableSet_le A ψ hs).trans h.le)
  · intro h
    have h1 := hausdorffMeasure_psiApproximableSet_le_two_pow_mul A ψ hs
    rw [h, mul_zero] at h1
    exact nonpos_iff_eq_zero.1 h1

/-- In full dimension `s = m`, `psiApproximableSet A ψ` and `torusPsiApproximableSet A ψ` always
have equal `m`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_psiApproximableSet_eq_torus_of_dim {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℝ → ℝ) :
    μH[(m : ℝ)] (psiApproximableSet A ψ) = μH[(m : ℝ)] (torusPsiApproximableSet A ψ) := by
  refine le_antisymm ?_ (hausdorffMeasure_torusPsiApproximableSet_le A ψ (Nat.cast_nonneg m))
  have hsub : psiApproximableSet A ψ ⊆
      (torusProj ⁻¹' (torusPsiApproximableSet A ψ) ∩ unitHalfOpenCube m) ∪
        (Set.Icc (0 : Fin m → ℝ) 1 \ unitHalfOpenCube m) := by
    intro x hx
    rw [psiApproximableSet_eq_Icc_inter_preimage] at hx
    by_cases hxu : x ∈ unitHalfOpenCube m
    · exact Or.inl ⟨hx.2, hxu⟩
    · exact Or.inr ⟨hx.1, hxu⟩
  have hbound_zero : μH[(m : ℝ)] (Set.Icc (0 : Fin m → ℝ) 1 \ unitHalfOpenCube m) = 0 := by
    have hcard : ((Fintype.card (Fin m) : ℕ) : ℝ) = (m : ℝ) := by simp
    rw [← hcard, MeasureTheory.hausdorffMeasure_pi_real]
    let faceBox : Fin m → Set (Fin m → ℝ) := fun i ↦
      Set.pi Set.univ (fun j : Fin m ↦ if j = i then ({0} : Set ℝ) else Set.Icc (0 : ℝ) 1)
    have hsub_faces : Set.Icc (0 : Fin m → ℝ) 1 \ unitHalfOpenCube m ⊆
        ⋃ i : Fin m, faceBox i := by
      intro x ⟨hxIcc, hxu⟩
      rw [unitHalfOpenCube, Set.mem_pi] at hxu
      push Not at hxu
      rcases hxu with ⟨i, _, hxi⟩
      refine mem_iUnion.2 ⟨i, fun j _ ↦ ?_⟩
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hxi
      dsimp only
      by_cases hji : j = i
      · subst hji
        simp only [ite_true, mem_singleton_iff]
        rcases hxi with hle | hgt
        · exact le_antisymm hle (hxIcc.1 j)
        · exact absurd (hxIcc.2 j) (not_le.mpr hgt)
      · simp only [hji, ite_false, mem_Icc]
        exact ⟨hxIcc.1 j, hxIcc.2 j⟩
    refine nonpos_iff_eq_zero.1 ((measure_mono hsub_faces).trans ?_)
    refine (measure_iUnion_fintype_le _ _).trans_eq ?_
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp [faceBox]
    rw [volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  calc
    μH[(m : ℝ)] (psiApproximableSet A ψ) ≤
        μH[(m : ℝ)] ((torusProj ⁻¹' (torusPsiApproximableSet A ψ) ∩ unitHalfOpenCube m) ∪
          (Set.Icc (0 : Fin m → ℝ) 1 \ unitHalfOpenCube m)) :=
      measure_mono hsub
    _ ≤ μH[(m : ℝ)] (torusProj ⁻¹' (torusPsiApproximableSet A ψ) ∩ unitHalfOpenCube m) +
          μH[(m : ℝ)] (Set.Icc (0 : Fin m → ℝ) 1 \ unitHalfOpenCube m) :=
      measure_union_le _ _
    _ = μH[(m : ℝ)] (torusPsiApproximableSet A ψ) := by
      rw [hausdorffMeasure_preimage_inter_unitHalfOpenCube (Nat.cast_nonneg m),
        hbound_zero, add_zero]

/-- If `torusPsiApproximableSet A ψ` has full `s`-dimensional Hausdorff measure on `(ℝ ⧸ ℤ)ᵐ`,
then `psiApproximableSet A ψ` has full `s`-dimensional Hausdorff measure on `[0, 1]ᵐ` and equals
`μH[s] (torusPsiApproximableSet A ψ)`. -/
theorem hausdorffMeasure_psiApproximableSet_eq_torus_of_full {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℝ → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ (m : ℝ))
    (hfull : μH[s] (torusPsiApproximableSet A ψ) =
      μH[s] (Set.univ : Set (UnitAddTorus (Fin m)))) :
    μH[s] (psiApproximableSet A ψ) = μH[s] (torusPsiApproximableSet A ψ) := by
  refine le_antisymm ?_ (hausdorffMeasure_torusPsiApproximableSet_le A ψ hs0)
  calc
    μH[s] (psiApproximableSet A ψ) ≤ μH[s] (Set.Icc (0 : Fin m → ℝ) 1) := by
      rw [psiApproximableSet_eq_Icc_inter_preimage]
      exact measure_mono inter_subset_left
    _ = μH[s] (Set.univ : Set (UnitAddTorus (Fin m))) :=
      hausdorffMeasure_Icc_eq_torus hsm
    _ = μH[s] (torusPsiApproximableSet A ψ) := hfull.symm

/-- Bridge theorem relating `μH[s] (psiApproximableSet A ψ)` and
`μH[s] (torusPsiApproximableSet A ψ)` for `0 ≤ s ≤ m` whenever `s = m`,
`μH[s] (torusPsiApproximableSet A ψ) = 0`, or `torusPsiApproximableSet A ψ` has full measure. -/
theorem hausdorffMeasure_psiApproximableSet_eq_torus {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℝ → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ (m : ℝ))
    (hcase : s = (m : ℝ) ∨ μH[s] (torusPsiApproximableSet A ψ) = 0 ∨
      μH[s] (torusPsiApproximableSet A ψ) =
        μH[s] (Set.univ : Set (UnitAddTorus (Fin m)))) :
    μH[s] (psiApproximableSet A ψ) = μH[s] (torusPsiApproximableSet A ψ) := by
  rcases hcase with rfl | hzero | hfull
  · exact hausdorffMeasure_psiApproximableSet_eq_torus_of_dim A ψ
  · rw [hzero, (hausdorffMeasure_psiApproximableSet_eq_zero_iff A ψ hs0).2 hzero]
  · exact hausdorffMeasure_psiApproximableSet_eq_torus_of_full A ψ hs0 hsm hfull

/-! ### Matrix Diophantine classes and return sequences -/

/-- A matrix `A ∈ M_{m,n}(ℝ)` is badly approximable if `‖q‖^(n/m) ‖A q‖_ℤ` is bounded away from
zero over all nonzero integer vectors `q ∈ ℤⁿ`. -/
def IsBadlyApproximableMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ c > 0, ∀ q : Fin n → ℤ, q ≠ 0 →
    c ≤ ‖q‖ ^ ((n : ℝ) / (m : ℝ)) * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)))

/-- A matrix `A ∈ M_{m,n}(ℝ)` is singular if for every `ε > 0` and every sufficiently large
`X ≥ 1`, there exists a nonzero `q ∈ ℤⁿ` with `‖q‖ < X` and `‖A q‖_ℤ < ε X^(-n/m)`. -/
def IsSingularMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ ε > 0, ∃ X₀ : ℝ, ∀ X ≥ X₀, 1 ≤ X →
    ∃ q : Fin n → ℤ, q ≠ 0 ∧ ‖q‖ < X ∧
      distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) < ε * X ^ (-(n : ℝ) / (m : ℝ))

/-- A matrix `A ∈ M_{m,n}(ℝ)` is non-singular (or regular) if it is not singular. -/
def IsNonSingularMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ¬IsSingularMatrix A

/-- The `ε`-return set `L(ε) ⊆ ℤ_{≥ 1}` of dyadic scales `ℓ ≥ 1` at which `‖q‖ < 2^ℓ` has no
nonzero solution to `‖A q‖_ℤ < ε 2^(-(n/m)ℓ)`. -/
def returnSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) : Set ℕ :=
  {ℓ : ℕ | 1 ≤ ℓ ∧ ∀ q : Fin n → ℤ, q ≠ 0 → ‖q‖ < (2 : ℝ) ^ ℓ →
    ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) ≤
      distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)))}

/-- The increasing enumeration `{ℓ_i}_{i ≥ 0}` of the `ε`-return set `L(ε)`. -/
def returnSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) : ℕ → ℕ :=
  Nat.nth (· ∈ returnSet A ε)

theorem returnSeq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    returnSeq A ε = Nat.nth (· ∈ returnSet A ε) :=
  rfl

theorem returnSeq_strictMono {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hinf : (returnSet A ε).Infinite) :
    StrictMono (returnSeq A ε) :=
  Nat.nth_strictMono hinf

theorem returnSeq_mem {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hinf : (returnSet A ε).Infinite) (k : ℕ) :
    returnSeq A ε k ∈ returnSet A ε :=
  Nat.nth_mem_of_infinite hinf k

theorem one_le_returnSeq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hinf : (returnSet A ε).Infinite) (k : ℕ) :
    1 ≤ returnSeq A ε k :=
  (returnSeq_mem hinf k).1

theorem returnSeq_ge_succ {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hinf : (returnSet A ε).Infinite) (k : ℕ) :
    k + 1 ≤ returnSeq A ε k := by
  induction k with
  | zero => exact one_le_returnSeq hinf 0
  | succ k ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (returnSeq_strictMono hinf (Nat.lt_succ_self k)))

theorem tendsto_returnSeq_atTop {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (hinf : (returnSet A ε).Infinite) :
    Tendsto (returnSeq A ε) atTop atTop :=
  (returnSeq_strictMono hinf).tendsto_atTop

private lemma exists_nat_two_pow_le_lt {X : ℝ} (hX : 1 ≤ X) :
    ∃ ℓ : ℕ, (2 : ℝ) ^ ℓ ≤ X ∧ X < (2 : ℝ) ^ (ℓ + 1) := by
  classical
  have hex : ∃ k : ℕ, X < (2 : ℝ) ^ k := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
  set k : ℕ := Nat.find hex
  have hk_gt : X < (2 : ℝ) ^ k := Nat.find_spec hex
  have hk_ne : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk_gt
    linarith
  obtain ⟨ℓ, hℓ⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  refine ⟨ℓ, ?_, by simpa [hℓ] using hk_gt⟩
  have hlt : ℓ < k := by omega
  have hnot := Nat.find_min hex hlt
  push Not at hnot
  exact hnot

/-- A matrix `A` is singular if and only if for every `ε > 0` and all sufficiently large
integers `ℓ ≥ 1`, there exists `q ∈ ℤⁿ \ {0}` with `‖q‖ < 2^ℓ` and `‖A q‖_ℤ < ε 2^(-(n/m)ℓ)`. -/
theorem isSingularMatrix_iff_dyadic {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsSingularMatrix A ↔ ∀ ε > 0, ∃ L₀ : ℕ, ∀ ℓ ≥ L₀, 1 ≤ ℓ →
      ∃ q : Fin n → ℤ, q ≠ 0 ∧ ‖q‖ < (2 : ℝ) ^ ℓ ∧
        distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) <
          ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) := by
  constructor
  · intro hsing ε hε
    rcases hsing ε hε with ⟨X₀, hX₀⟩
    obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt X₀ (by norm_num : (1 : ℝ) < 2)
    refine ⟨L₀, fun ℓ hℓ hℓ1 ↦ ?_⟩
    have hpow_ge : (2 : ℝ) ^ L₀ ≤ (2 : ℝ) ^ ℓ :=
      pow_le_pow_right₀ (by norm_num) hℓ
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    rcases hX₀ ((2 : ℝ) ^ ℓ) (hL₀.le.trans hpow_ge) h1 with ⟨q, hq0, hqn, hqd⟩
    refine ⟨q, hq0, hqn, ?_⟩
    have hexp : ((2 : ℝ) ^ ℓ) ^ (-(n : ℝ) / (m : ℝ)) =
        (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_mul (by norm_num), mul_comm]
    rwa [hexp] at hqd
  · intro hdyad ε hε
    set α : ℝ := -(n : ℝ) / (m : ℝ)
    have hα : α ≤ 0 := by
      dsimp [α]
      rw [neg_div, neg_nonpos]
      positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    rcases hdyad (ε * (2 : ℝ) ^ α) (mul_pos hε h2pos) with ⟨L₀, hL₀⟩
    refine ⟨(2 : ℝ) ^ (max L₀ 1), fun X hX hX1 ↦ ?_⟩
    rcases exists_nat_two_pow_le_lt hX1 with ⟨ℓ, hℓ_le, hℓ_gt⟩
    have hmax_lt : max L₀ 1 < ℓ + 1 := by
      by_contra hle
      push Not at hle
      have hpow : (2 : ℝ) ^ (ℓ + 1) ≤ (2 : ℝ) ^ (max L₀ 1) :=
        pow_le_pow_right₀ (by norm_num) hle
      linarith
    have hℓ_L₀ : L₀ ≤ ℓ := by omega
    have hℓ_one : 1 ≤ ℓ := by omega
    rcases hL₀ ℓ hℓ_L₀ hℓ_one with ⟨q, hq0, hqn, hqd⟩
    refine ⟨q, hq0, hqn.trans_le hℓ_le, ?_⟩
    have hpow_cmp : ((2 : ℝ) ^ (ℓ + 1)) ^ α ≤ X ^ α :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hX1) hℓ_gt.le hα
    have hpow_eq : ((2 : ℝ) ^ (ℓ + 1)) ^ α = (2 : ℝ) ^ α * (2 : ℝ) ^ (α * (ℓ : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (ℓ + 1), ← Real.rpow_mul (by norm_num), Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm, Real.rpow_add (by norm_num), mul_comm α (ℓ : ℝ)]
    calc
      distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) <
          ε * (2 : ℝ) ^ α * (2 : ℝ) ^ (α * (ℓ : ℝ)) := hqd
      _ = ε * ((2 : ℝ) ^ (ℓ + 1)) ^ α := by rw [hpow_eq, mul_assoc]
      _ ≤ ε * X ^ α := mul_le_mul_of_nonneg_left hpow_cmp hε.le

/-- A matrix `A` is non-singular if and only if there exists `ε > 0` whose return set `L(ε)` is
infinite. -/
theorem isNonSingularMatrix_iff_exists_infinite_returnSet {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsNonSingularMatrix A ↔ ∃ ε > 0, (returnSet A ε).Infinite := by
  rw [IsNonSingularMatrix, isSingularMatrix_iff_dyadic]
  push Not
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h L₀
    rcases h (max (L₀ + 1) 1) with ⟨ℓ, hℓ, hℓ1, hq⟩
    exact ⟨ℓ, ⟨hℓ1, fun q hq0 hqn ↦ hq q hq0 hqn⟩, by omega⟩
  · intro h L₀
    rcases h L₀ with ⟨ℓ, ⟨hℓ1, hq⟩, hgt⟩
    exact ⟨ℓ, hgt.le, hℓ1, hq⟩

private lemma one_le_norm_intVec {n : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0) :
    (1 : ℝ) ≤ ‖q‖ := by
  rw [Function.ne_iff] at hq
  rcases hq with ⟨j, hj⟩
  have h1 : (1 : ℝ) ≤ ‖q j‖ := by
    rw [Int.norm_eq_abs]
    have : (1 : ℤ) ≤ |q j| := Int.one_le_abs hj
    exact_mod_cast this
  exact h1.trans (norm_le_pi_norm q j)

/-- A matrix `A` is badly approximable if and only if `L(ε) = ℤ_{≥ 1}` for some `ε > 0`. -/
theorem isBadlyApproximableMatrix_iff_exists_returnSet_eq_Ici {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsBadlyApproximableMatrix A ↔ ∃ ε > 0, returnSet A ε = Set.Ici 1 := by
  set α : ℝ := (n : ℝ) / (m : ℝ)
  have hα : 0 ≤ α := by positivity
  constructor
  · rintro ⟨c, hc, hbad⟩
    refine ⟨c, hc, subset_antisymm (fun ℓ hℓ ↦ hℓ.1) fun ℓ hℓ ↦ ⟨hℓ, fun q hq0 hqn ↦ ?_⟩⟩
    have hq1 : 0 < ‖q‖ := zero_lt_one.trans_le (one_le_norm_intVec hq0)
    have hpow : ‖q‖ ^ α ≤ ((2 : ℝ) ^ ℓ) ^ α :=
      Real.rpow_le_rpow hq1.le hqn.le hα
    have hpow_eq : ((2 : ℝ) ^ ℓ) ^ α = (2 : ℝ) ^ (α * (ℓ : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_mul (by norm_num), mul_comm]
    have hc_le : c ≤ (2 : ℝ) ^ (α * (ℓ : ℝ)) * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) := by
      calc
        c ≤ ‖q‖ ^ α * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) := hbad q hq0
        _ ≤ ((2 : ℝ) ^ ℓ) ^ α * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) :=
          mul_le_mul_of_nonneg_right hpow (distIntVec_nonneg _)
        _ = (2 : ℝ) ^ (α * (ℓ : ℝ)) * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) := by rw [hpow_eq]
    have hneg_pow : (2 : ℝ) ^ (-α * (ℓ : ℝ)) * (2 : ℝ) ^ (α * (ℓ : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      have hexp : -α * (ℓ : ℝ) + α * (ℓ : ℝ) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_left hc_le
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-α * (ℓ : ℝ)))
    have hgoal : c * (2 : ℝ) ^ (-α * (ℓ : ℝ)) ≤ distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) := by
      calc
        c * (2 : ℝ) ^ (-α * (ℓ : ℝ)) =
            (2 : ℝ) ^ (-α * (ℓ : ℝ)) * c := mul_comm _ _
        _ ≤ (2 : ℝ) ^ (-α * (ℓ : ℝ)) *
              ((2 : ℝ) ^ (α * (ℓ : ℝ)) * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)))) := hmul
        _ = ((2 : ℝ) ^ (-α * (ℓ : ℝ)) * (2 : ℝ) ^ (α * (ℓ : ℝ))) *
              distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) := by ring
        _ = distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) := by rw [hneg_pow, one_mul]
    simpa [α, neg_div] using hgoal
  · rintro ⟨ε, hε, hret⟩
    refine ⟨ε * (2 : ℝ) ^ (-α), mul_pos hε (Real.rpow_pos_of_pos (by norm_num) (-α)),
      fun q hq0 ↦ ?_⟩
    rcases exists_nat_two_pow_le_lt (one_le_norm_intVec hq0) with ⟨ℓ, hℓ_le, hℓ_gt⟩
    have hmem : ℓ + 1 ∈ returnSet A ε := by
      rw [hret]
      exact Nat.le_add_left 1 ℓ
    have hdist := hmem.2 q hq0 hℓ_gt
    have hpow_le : (2 : ℝ) ^ (ℓ + 1) ≤ 2 * ‖q‖ := by
      rw [pow_succ']
      linarith
    have hpow_rpow : ((2 : ℝ) ^ (ℓ + 1)) ^ α ≤ (2 * ‖q‖) ^ α :=
      Real.rpow_le_rpow (by positivity) hpow_le hα
    have hmul_rpow : (2 * ‖q‖) ^ α = (2 : ℝ) ^ α * ‖q‖ ^ α :=
      Real.mul_rpow (by norm_num) (norm_nonneg q)
    have hpow_eq : ((2 : ℝ) ^ (ℓ + 1)) ^ α = (2 : ℝ) ^ (α * ((ℓ + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (ℓ + 1), ← Real.rpow_mul (by norm_num), mul_comm]
    have hcancel : (2 : ℝ) ^ (-α) *
        ((2 : ℝ) ^ (-α * ((ℓ + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (α * ((ℓ + 1 : ℕ) : ℝ))) =
        (2 : ℝ) ^ (-α) := by
      rw [← Real.rpow_add (by norm_num)]
      have hexp : -α * ((ℓ + 1 : ℕ) : ℝ) + α * ((ℓ + 1 : ℕ) : ℝ) = 0 := by ring
      rw [hexp, Real.rpow_zero, mul_one]
    have hcancel2 : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1 := by
      rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    calc
      ε * (2 : ℝ) ^ (-α) =
          ε * ((2 : ℝ) ^ (-α) *
            ((2 : ℝ) ^ (-α * ((ℓ + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (α * ((ℓ + 1 : ℕ) : ℝ)))) := by
        rw [hcancel]
      _ = (ε * (2 : ℝ) ^ (-α * ((ℓ + 1 : ℕ) : ℝ))) *
            ((2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (ℓ + 1)) ^ α) := by
        rw [hpow_eq]
        ring
      _ ≤ distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) *
            ((2 : ℝ) ^ (-α) * ((2 : ℝ) ^ α * ‖q‖ ^ α)) := by
        refine mul_le_mul (by simpa [α, neg_div] using hdist) ?_ (by positivity)
          (distIntVec_nonneg _)
        rw [← hmul_rpow]
        exact mul_le_mul_of_nonneg_left hpow_rpow (Real.rpow_nonneg (by norm_num) (-α))
      _ = (distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) * ((2 : ℝ) ^ (-α) * (2 : ℝ) ^ α)) *
            ‖q‖ ^ α := by ring
      _ = ‖q‖ ^ α * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) := by
        rw [hcancel2, mul_one, mul_comm]

theorem IsBadlyApproximableMatrix.isNonSingularMatrix {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsBadlyApproximableMatrix A) :
    IsNonSingularMatrix A := by
  rw [isNonSingularMatrix_iff_exists_infinite_returnSet]
  rcases (isBadlyApproximableMatrix_iff_exists_returnSet_eq_Ici A).1 hA with ⟨ε, hε, hret⟩
  refine ⟨ε, hε, ?_⟩
  rw [hret]
  exact Set.Ici_infinite 1

/-! ### Inhomogeneous badly approximable target sets -/

/-- The critical weight function `ψ_δ(r) = δ r^(-n/m)`. -/
def badApproxWeight (m n : ℕ) (δ r : ℝ) : ℝ :=
  δ * r ^ (-(n : ℝ) / (m : ℝ))

theorem badApproxWeight_apply (m n : ℕ) (δ r : ℝ) :
    badApproxWeight m n δ r = δ * r ^ (-(n : ℝ) / (m : ℝ)) :=
  rfl

theorem isDecreasingWeight_badApproxWeight (m n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IsDecreasingWeight (badApproxWeight m n δ) := by
  refine ⟨fun r₁ hr₁ r₂ hr₂ hle ↦ ?_, fun r hr ↦ ?_⟩
  · dsimp [badApproxWeight]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    refine Real.rpow_le_rpow_of_nonpos hr₁ hle ?_
    rw [neg_div, neg_nonpos]
    positivity
  · dsimp [badApproxWeight]
    exact mul_pos hδ (Real.rpow_pos_of_pos hr _)

/-- The set `Bad_A(δ) = [0, 1]ᵐ \ W_A(ψ_δ)` of `δ`-badly approximable targets for `A`. -/
def badApproxSetDelta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    Set (Fin m → ℝ) :=
  Set.Icc (0 : Fin m → ℝ) 1 \ psiApproximableSet A (badApproxWeight m n δ)

theorem badApproxSetDelta_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    badApproxSetDelta A δ =
      Set.Icc (0 : Fin m → ℝ) 1 \ psiApproximableSet A (badApproxWeight m n δ) :=
  rfl

/-- The set `Bad_A = ⋃_{δ > 0} Bad_A(δ)` of inhomogeneous badly approximable targets for `A`. -/
def badApproxSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Set (Fin m → ℝ) :=
  ⋃ δ > (0 : ℝ), badApproxSetDelta A δ

theorem badApproxSetDelta_antitoneOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    AntitoneOn (badApproxSetDelta A) (Set.Ioi 0) := by
  intro δ₁ _ δ₂ _ hle
  refine Set.sdiff_subset_sdiff_right (psiApproximableSet_mono A fun r hr ↦ ?_)
  dsimp [badApproxWeight]
  exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr _)

/-- Countable union representation `Bad_A = ⋃ k : ℕ, Bad_A(1 / (k + 1))`. -/
theorem badApproxSet_eq_iUnion_nat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    badApproxSet A = ⋃ k : ℕ, badApproxSetDelta A (1 / ((k : ℝ) + 1)) := by
  refine subset_antisymm ?_ ?_
  · refine iUnion₂_subset fun δ hδ ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    exact (badApproxSetDelta_antitoneOn A hpos hδ hk.le).trans
      (subset_iUnion (fun j : ℕ ↦ badApproxSetDelta A (1 / ((j : ℝ) + 1))) k)
  · refine iUnion_subset fun k x hx ↦ ?_
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    exact mem_iUnion₂.2 ⟨1 / ((k : ℝ) + 1), hpos, hx⟩

end

end Papers.arxiv_2306_00847
