module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Khan, Martin Saveski, Johan Ugander,
   "Off-policy evaluation beyond overlap: partial identification through smoothness",
   arXiv:2305.11812 (v1), https://arxiv.org/abs/2305.11812. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11812.IntervalAndManski
public import Papers.arxiv_2305_11812.LipschitzLP
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Moments.Variance

/-!
# Upper-Bound Rate Definitions and Overlap Cone Regularity

Core geometric and estimation definitions for convergence-rate upper bounds in Khan, Saveski,
and Ugander (2023), "Off-policy evaluation beyond overlap: partial identification through
smoothness" (`arXiv:2305.11812v1`), together with overlap-cone verification on uniform cubes.

## Main declarations

- `Papers.«arxiv-2305.11812».unitBallVol`, `euclideanSpace_volumeReal_ball`,
  `euclideanSpace_volumeReal_closedBall`: volume $c_d$ of the Euclidean unit ball in $\mathbb{R}^d$.
- `Papers.«arxiv-2305.11812».nnOverlapDistSq`, `OverlapConeLowerBound`, `supOverlapErr`,
  `mcShaneOracleVar`: nearest-overlap-neighbor squared distance, overlap cone regularity,
  supremum estimation error on overlap, and oracle McShane variance.
- `Papers.«arxiv-2305.11812».overlapConeLowerBound_of_density_on_ball_sector`,
  `unitCube`, `halfCubePolicy`, `unifCube_overlapConeLowerBound`: density-to-cone criteria and
  concrete $[0, 1]^d$ witness.

## Source correspondence

- `contents/rates.tex`: Section 5.1 (`\label{eq:mse_decomp}`).
- `contents/proofs.tex`: Appendix A.5 (`\label{lem:expected_dist}`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2305_11812

public section

/-! ### Unit ball volume, nearest-overlap distance, and MSE quantities -/

section CoreDefs

/-- Volume $c_d$ of the Euclidean unit ball in $\mathbb{R}^d$. -/
noncomputable def unitBallVol (d : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)

/-- Definitional unfolding of `unitBallVol`. -/
theorem unitBallVol_def (d : ℕ) :
    unitBallVol d = (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by
  rfl

/-- Gamma-function formula for `unitBallVol d` when $d \ge 1$. -/
theorem unitBallVol_eq_gamma (d : ℕ) [NeZero d] :
    unitBallVol d = √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rw [unitBallVol_def, measureReal_def, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have hGamma : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  exact ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hGamma.le)

/-- Strict positivity of `unitBallVol d` for every $d : \mathbb{N}$. -/
theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  by_cases hd : d = 0
  · subst hd
    rw [unitBallVol_def, measureReal_def, volume_euclideanSpace_eq_dirac,
      Measure.dirac_apply' _ measurableSet_ball,
      Set.indicator_of_mem (Metric.mem_ball_self zero_lt_one), Pi.one_apply, ENNReal.toReal_one]
    exact zero_lt_one
  · have : NeZero d := ⟨hd⟩
    rw [unitBallVol_eq_gamma]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
      (Real.Gamma_pos_of_pos (by positivity))

/-- In one dimension, `unitBallVol 1 = 2`. -/
@[simp]
theorem unitBallVol_one : unitBallVol 1 = 2 := by
  rw [unitBallVol_eq_gamma]
  have hG : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [Nat.cast_one, pow_one, hG]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

/-- In two dimensions, `unitBallVol 2 = Real.pi`. -/
@[simp]
theorem unitBallVol_two : unitBallVol 2 = Real.pi := by
  rw [unitBallVol_def, measureReal_def, EuclideanSpace.volume_ball_fin_two]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal Real.pi_pos.le

/-- Lebesgue measure of an open Euclidean ball of radius $r \ge 0$ in $\mathbb{R}^d$. -/
theorem euclideanSpace_volumeReal_ball {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball x r) =
      unitBallVol d * r ^ d := by
  have hGamma : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
    ← ENNReal.ofReal_pow hr, ENNReal.toReal_ofReal (pow_nonneg hr _),
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hGamma.le),
    unitBallVol_eq_gamma, mul_comm]

/-- Lebesgue measure of a closed Euclidean ball of radius $r \ge 0$ in $\mathbb{R}^d$. -/
theorem euclideanSpace_volumeReal_closedBall {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall x r) =
      unitBallVol d * r ^ d := by
  have hGamma : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [measureReal_def, EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.toReal_mul,
    ← ENNReal.ofReal_pow hr, ENNReal.toReal_ofReal (pow_nonneg hr _),
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hGamma.le),
    unitBallVol_eq_gamma, mul_comm]

/-- Squared distance from `x` to the nearest observed overlap sample point in `X`, returning
`fallback ^ 2` when no sample point lies in the overlap region `{y | 0 < π_b y}`. -/
noncomputable def nnOverlapDistSq {𝒳 : Type*} [PseudoMetricSpace 𝒳] (π_b : 𝒳 → ℝ)
    {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (fallback : ℝ) : ℝ := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ 0 < π_b (X j)
  exact if hS : S.Nonempty then
    S.inf' hS (fun j ↦ dist x (X j) ^ 2)
  else
    fallback ^ 2

/-- Nonnegativity of `nnOverlapDistSq`. -/
theorem nnOverlapDistSq_nonneg {𝒳 : Type*} [PseudoMetricSpace 𝒳] (π_b : 𝒳 → ℝ)
    {n : ℕ} (X : Fin n → 𝒳) (x : 𝒳) (fallback : ℝ) :
    0 ≤ nnOverlapDistSq π_b X x fallback := by
  classical
  dsimp only [nnOverlapDistSq]
  split_ifs with hS
  · rcases Finset.exists_mem_eq_inf' hS (fun j ↦ dist x (X j) ^ 2) with ⟨j, _, hj⟩
    rw [hj]
    exact sq_nonneg _
  · exact sq_nonneg _

/-- Any observed overlap sample point upper-bounds `nnOverlapDistSq`. -/
theorem nnOverlapDistSq_le_sq_of_mem {𝒳 : Type*} [PseudoMetricSpace 𝒳] (π_b : 𝒳 → ℝ)
    {n : ℕ} {X : Fin n → 𝒳} {x : 𝒳} {fallback : ℝ} {j : Fin n} (hj : 0 < π_b (X j)) :
    nnOverlapDistSq π_b X x fallback ≤ dist x (X j) ^ 2 := by
  classical
  dsimp only [nnOverlapDistSq]
  split_ifs with hS
  · exact Finset.inf'_le (fun k ↦ dist x (X k) ^ 2) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  · exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ hS

/-- Evaluation of `nnOverlapDistSq` when no sample point lies in the overlap region. -/
theorem nnOverlapDistSq_eq_fallback_sq {𝒳 : Type*} [PseudoMetricSpace 𝒳] (π_b : 𝒳 → ℝ)
    {n : ℕ} {X : Fin n → 𝒳} (x : 𝒳) (fallback : ℝ) (hno : ∀ j : Fin n, ¬ 0 < π_b (X j)) :
    nnOverlapDistSq π_b X x fallback = fallback ^ 2 := by
  classical
  dsimp only [nnOverlapDistSq]
  split_ifs with hS
  · rcases hS with ⟨j, hj⟩
    exact absurd (Finset.mem_filter.mp hj).2 (hno j)
  · rfl

/-- Attainment of `nnOverlapDistSq` by an observed overlap index when one exists. -/
theorem exists_dist_sq_eq_nnOverlapDistSq {𝒳 : Type*} [PseudoMetricSpace 𝒳] (π_b : 𝒳 → ℝ)
    {n : ℕ} {X : Fin n → 𝒳} (x : 𝒳) (fallback : ℝ) (hov : ∃ j : Fin n, 0 < π_b (X j)) :
    ∃ j : Fin n, 0 < π_b (X j) ∧ dist x (X j) ^ 2 = nnOverlapDistSq π_b X x fallback := by
  classical
  rcases hov with ⟨j₀, hj₀⟩
  dsimp only [nnOverlapDistSq]
  split_ifs with hS
  · rcases Finset.exists_mem_eq_inf' hS (fun k ↦ dist x (X k) ^ 2) with ⟨j, hjS, hj_eq⟩
    exact ⟨j, (Finset.mem_filter.mp hjS).2, hj_eq.symm⟩
  · exact absurd ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩ hS

/-- Strict threshold characterization for `nnOverlapDistSq` below `fallback ^ 2`. -/
theorem lt_nnOverlapDistSq_iff {𝒳 : Type*} [PseudoMetricSpace 𝒳] {π_b : 𝒳 → ℝ}
    {n : ℕ} {X : Fin n → 𝒳} {x : 𝒳} {fallback t : ℝ} (ht : t < fallback ^ 2) :
    t < nnOverlapDistSq π_b X x fallback ↔ ∀ j : Fin n, 0 < π_b (X j) → t < dist x (X j) ^ 2 := by
  classical
  dsimp only [nnOverlapDistSq]
  split_ifs with hS
  · rw [Finset.lt_inf'_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · refine ⟨fun _ j hj ↦ absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ hS,
      fun _ ↦ ht⟩

private lemma measurable_finset_inf_distSq {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]
    [OpensMeasurableSpace 𝒳] (n : ℕ) (x : 𝒳) :
    ∀ (T : Finset (Fin n)) (hT : T.Nonempty),
      Measurable (fun X : Fin n → 𝒳 ↦ T.inf' hT (fun j ↦ dist x (X j) ^ 2)) := by
  intro T hT
  induction hT using Finset.Nonempty.cons_induction with
  | singleton j =>
    simp only [Finset.inf'_singleton]
    exact ((continuous_const.dist continuous_id).measurable.pow_const 2).comp
      (measurable_pi_apply j)
  | cons j T hj hT ih =>
    have hmin : (fun X : Fin n → 𝒳 ↦ (Finset.cons j T hj).inf'
        (Finset.cons_nonempty hj) (fun k ↦ dist x (X k) ^ 2)) =
        fun X ↦ min (dist x (X j) ^ 2) (T.inf' hT (fun k ↦ dist x (X k) ^ 2)) := by
      ext X
      exact Finset.inf'_cons hT (f := fun k ↦ dist x (X k) ^ 2)
    rw [hmin]
    exact (((continuous_const.dist continuous_id).measurable.pow_const 2).comp
      (measurable_pi_apply j)).min ih

/-- Measurability of `nnOverlapDistSq` in the sample vector `X`. -/
theorem measurable_nnOverlapDistSq {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]
    [OpensMeasurableSpace 𝒳] {π_b : 𝒳 → ℝ} (hπb : Measurable π_b) (n : ℕ) (x : 𝒳)
    (fallback : ℝ) :
    Measurable (fun X : Fin n → 𝒳 ↦ nnOverlapDistSq π_b X x fallback) := by
  classical
  let A : Finset (Fin n) → Set (Fin n → 𝒳) :=
    fun T ↦ {X | Finset.univ.filter (fun j ↦ 0 < π_b (X j)) = T}
  let g : Finset (Fin n) → (Fin n → 𝒳) → ℝ := fun T X ↦
    if hT : T.Nonempty then T.inf' hT (fun j ↦ dist x (X j) ^ 2) else fallback ^ 2
  have hA_meas (T : Finset (Fin n)) : MeasurableSet (A T) := by
    have hset : A T = ⋂ j : Fin n,
        if j ∈ T then {X | 0 < π_b (X j)} else {X | ¬ 0 < π_b (X j)} := by
      ext X
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine forall_congr' fun j ↦ ?_
      split_ifs with hj
      · exact ⟨fun h ↦ h.mpr hj, fun h ↦ ⟨fun _ ↦ hj, fun _ ↦ h⟩⟩
      · exact ⟨fun h hpos ↦ hj (h.mp hpos),
          fun h ↦ ⟨fun hpos ↦ absurd hpos h, fun hj' ↦ absurd hj' hj⟩⟩
    rw [hset]
    refine MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact measurableSet_lt measurable_const (hπb.comp (measurable_pi_apply j))
    · exact (measurableSet_lt measurable_const (hπb.comp (measurable_pi_apply j))).compl
  have hg_meas (T : Finset (Fin n)) : Measurable (g T) := by
    dsimp only [g]
    split_ifs with hT
    · exact measurable_finset_inf_distSq n x T hT
    · exact measurable_const
  have heq : (fun X : Fin n → 𝒳 ↦ nnOverlapDistSq π_b X x fallback) =
      fun X ↦ ∑ T : Finset (Fin n), (A T).indicator (g T) X := by
    ext X
    let T₀ : Finset (Fin n) := Finset.univ.filter fun j ↦ 0 < π_b (X j)
    have hX : X ∈ A T₀ := rfl
    have hsum : ∑ T : Finset (Fin n), (A T).indicator (g T) X = (A T₀).indicator (g T₀) X :=
      Finset.sum_eq_single T₀ (fun T _ hne ↦ Set.indicator_of_notMem
        (fun hmem : X ∈ A T ↦ hne hmem.symm) _)
        (fun hmem ↦ absurd (Finset.mem_univ T₀) hmem)
    rw [hsum, Set.indicator_of_mem hX]
    dsimp only [nnOverlapDistSq, g]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun T _ ↦ (hg_meas T).indicator (hA_meas T)

/-- Overlap cone lower-bound regularity at $x \in \mathbb{R}^d$: for all radii
$r \in [0, r_0]$, the covariate probability mass in the overlap closed ball
$\{y : d(x, y) \le r \land \pi_b(y) > 0\}$ is at least $\alpha c_d b r^d$. -/
def OverlapConeLowerBound {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (π_b : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (α b r₀ : ℝ) : Prop :=
  ∀ r ∈ Set.Icc 0 r₀,
    α * unitBallVol d * b * r ^ d ≤ P_X.real {y | dist x y ≤ r ∧ 0 < π_b y}

/-- Definitional unfolding of `OverlapConeLowerBound`. -/
theorem overlapConeLowerBound_def {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (π_b : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (α b r₀ : ℝ) :
    OverlapConeLowerBound P_X π_b x α b r₀ =
      ∀ r ∈ Set.Icc 0 r₀,
        α * unitBallVol d * b * r ^ d ≤ P_X.real {y | dist x y ≤ r ∧ 0 < π_b y} := by
  rfl

/-- Equivalence characterization for `OverlapConeLowerBound`. -/
@[simp]
theorem overlapConeLowerBound_iff {d : ℕ} {P_X : Measure (EuclideanSpace ℝ (Fin d))}
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {α b r₀ : ℝ} :
    OverlapConeLowerBound P_X π_b x α b r₀ ↔
      ∀ r ∈ Set.Icc 0 r₀,
        α * unitBallVol d * b * r ^ d ≤ P_X.real {y | dist x y ≤ r ∧ 0 < π_b y} := by
  rfl

/-- Supremum estimation error on the overlap region
$\|(\hat{\mu} - \mu_0)\mathbf{1}\{\pi_b > 0\}\|_\infty$. -/
noncomputable def supOverlapErr {𝒳 : Type*} (π_b μ_hat μ₀ : 𝒳 → ℝ) : ℝ :=
  sSup ((fun x ↦ |μ_hat x - μ₀ x|) '' overlapSet π_b)

/-- Definitional unfolding of `supOverlapErr`. -/
theorem supOverlapErr_def {𝒳 : Type*} (π_b μ_hat μ₀ : 𝒳 → ℝ) :
    supOverlapErr π_b μ_hat μ₀ = sSup ((fun x ↦ |μ_hat x - μ₀ x|) '' overlapSet π_b) := by
  rfl

/-- Variance of the oracle McShane summand
$\pi_e(X) \left(\sup_{x : \pi_b(x) > 0} (\mu_0(x) - L d(X, x))\right)\mathbf{1}\{\pi_b(X) = 0\}$. -/
noncomputable def mcShaneOracleVar {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]
    (P₀ : Measure (𝒳 × ℝ)) (π_b π_e μ₀ : 𝒳 → ℝ) (L : ℝ) : ℝ :=
  Var[fun z : 𝒳 × ℝ ↦ π_e z.1 * mcShaneLower π_b μ₀ L z.1 * noOverlapInd π_b z.1; P₀]

/-- Definitional unfolding of `mcShaneOracleVar`. -/
theorem mcShaneOracleVar_def {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]
    (P₀ : Measure (𝒳 × ℝ)) (π_b π_e μ₀ : 𝒳 → ℝ) (L : ℝ) :
    mcShaneOracleVar P₀ π_b π_e μ₀ L =
      Var[fun z : 𝒳 × ℝ ↦ π_e z.1 * mcShaneLower π_b μ₀ L z.1 * noOverlapInd π_b z.1; P₀] := by
  rfl

end CoreDefs

/-! ### Density-to-cone verification, uniform cube witness, and law projections -/

section ConeVerification

/-- General density-to-cone criterion: if `P_X` has Lebesgue density at least `b` on
`closedBall x r₀ ∩ overlapSet π_b` and the overlap-ball volume has cone factor `α`, then
`OverlapConeLowerBound P_X π_b x α b r₀` holds. -/
theorem overlapConeLowerBound_of_density_on_ball_sector {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {π_b : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {α b r₀ : ℝ}
    (hb : 0 ≤ b) (hπb : Measurable π_b) [IsFiniteMeasure P_X]
    (hdens : ∀ s : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet s →
      s ⊆ Metric.closedBall x r₀ ∩ overlapSet π_b → ENNReal.ofReal b * volume s ≤ P_X s)
    (hvol : ∀ r ∈ Set.Icc 0 r₀,
      α * unitBallVol d * r ^ d ≤ volume.real {y | dist x y ≤ r ∧ 0 < π_b y}) :
    OverlapConeLowerBound P_X π_b x α b r₀ := by
  intro r hr
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y | dist x y ≤ r ∧ 0 < π_b y}
  have hS_eq : S = Metric.closedBall x r ∩ overlapSet π_b := by
    ext y
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_closedBall, dist_comm,
      mem_overlapSet_iff]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact measurableSet_closedBall.inter (measurableSet_overlapSet hπb)
  have hS_sub : S ⊆ Metric.closedBall x r₀ ∩ overlapSet π_b := by
    rw [hS_eq]
    exact Set.inter_subset_inter_left _ (Metric.closedBall_subset_closedBall hr.2)
  have hS_ball : S ⊆ Metric.closedBall x r₀ := fun _ hy ↦ (hS_sub hy).1
  have hvol_lt : volume S < ⊤ :=
    (measure_mono hS_ball).trans_lt measure_closedBall_lt_top
  have hP_lt : P_X S < ⊤ := measure_lt_top P_X S
  have hle_real : b * volume.real S ≤ P_X.real S := by
    have h1 := ENNReal.toReal_mono hP_lt.ne (hdens S hS_meas hS_sub)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb, ← measureReal_def, ← measureReal_def] at h1
  calc α * unitBallVol d * b * r ^ d
      = b * (α * unitBallVol d * r ^ d) := by ring
    _ ≤ b * volume.real S := mul_le_mul_of_nonneg_left (hvol r hr) hb
    _ ≤ P_X.real S := hle_real

/-- Closed unit cube $[0, 1]^d$ in $\mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Membership characterization for `unitCube`. -/
@[simp]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Measurability of `unitCube d`. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have h : unitCube d = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i ∈ Set.Icc 0 1} := by
    ext x; simp
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

/-- Lebesgue volume of `unitCube d` equals `1`. -/
@[simp]
theorem volume_unitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) = 1 := by
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' unitCube d =
      Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext v
    simp only [Set.mem_preimage, mem_unitCube_iff, Set.mem_pi, Set.mem_univ, true_implies]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_unitCube d).nullMeasurableSet, hpre, volume_pi_pi]
  simp

/-- Uniform probability measure on `unitCube d` is a probability measure. -/
theorem isProbabilityMeasure_volume_restrict_unitCube (d : ℕ) :
    IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩

/-- Half-cube partial-overlap behavior policy equal to `1` on $[0, 1/2] \times [0, 1]^{d-1}$
and `0` elsewhere. -/
noncomputable def halfCubePolicy (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) ∧ x 0 ≤ 1 / 2 then 1 else 0

/-- Definitional unfolding of `halfCubePolicy`. -/
theorem halfCubePolicy_def (d : ℕ) [NeZero d] :
    halfCubePolicy d = fun x ↦
      if (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) ∧ x 0 ≤ 1 / 2 then 1 else 0 := by rfl

/-- Pointwise evaluation of `halfCubePolicy`. -/
@[simp]
theorem halfCubePolicy_apply (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    halfCubePolicy d x =
      if (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) ∧ x 0 ≤ 1 / 2 then 1 else 0 := by rfl

/-- Measurability of `halfCubePolicy d`. -/
theorem measurable_halfCubePolicy (d : ℕ) [NeZero d] : Measurable (halfCubePolicy d) := by
  have hset : MeasurableSet
      {x : EuclideanSpace ℝ (Fin d) | (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) ∧ x 0 ≤ 1 / 2} :=
    (measurableSet_unitCube d).inter
      (measurableSet_Iic.preimage (PiLp.continuous_apply 2 _ (0 : Fin d)).measurable)
  exact Measurable.ite hset measurable_const measurable_const

/-- `halfCubePolicy d` takes values in `[0, 1]`. -/
theorem halfCubePolicy_mem_Icc (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    halfCubePolicy d x ∈ Set.Icc 0 1 := by
  dsimp only [halfCubePolicy]
  split_ifs <;> constructor <;> norm_num

/-- On `unitCube d` with uniform density `b = 1` and behavior policy `halfCubePolicy d`,
`OverlapConeLowerBound` holds uniformly across the entire overlap region with explicit
cone constant `α = (unitBallVol d)⁻¹ * ((2 * √d) ^ d)⁻¹` and radius `r₀ = 1 / 2`. -/
theorem unifCube_overlapConeLowerBound (d : ℕ) [NeZero d]
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ overlapSet (halfCubePolicy d)) :
    OverlapConeLowerBound ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d))
      (halfCubePolicy d) x ((unitBallVol d)⁻¹ * ((2 * √(d : ℝ)) ^ d)⁻¹) 1 (1 / 2) := by
  have hx_cond : (∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1) ∧ x 0 ≤ 1 / 2 := by
    by_contra h
    have hx' : 0 < halfCubePolicy d x := mem_overlapSet_iff.mp hx
    dsimp only [halfCubePolicy] at hx'
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h] at hx'
    exact lt_irrefl 0 hx'
  have : IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d)) :=
    isProbabilityMeasure_volume_restrict_unitCube d
  refine overlapConeLowerBound_of_density_on_ball_sector zero_le_one (measurable_halfCubePolicy d)
    (fun s hs hsub ↦ ?_) (fun r hr ↦ ?_)
  · rw [ENNReal.ofReal_one, one_mul, Measure.restrict_apply hs]
    have hs_cube : s ⊆ unitCube d := fun y hy ↦ by
      have hy_ov : 0 < halfCubePolicy d y := mem_overlapSet_iff.mp (hsub hy).2
      by_contra hnot
      dsimp only [halfCubePolicy] at hy_ov
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hnot] at hy_ov
      exact lt_irrefl 0 hy_ov
    rw [Set.inter_eq_left.mpr hs_cube]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hsqrt_ge : (1 : ℝ) ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (NeZero.pos d))
    have hsqrt_pos : 0 < √(d : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt_ge
    let s : ℝ := r / (2 * √(d : ℝ))
    have hs_nonneg : 0 ≤ s := div_nonneg hr.1 (by positivity)
    have hs_le : s ≤ 1 / 4 := by
      have hden : (2 : ℝ) ≤ 2 * √(d : ℝ) := by linarith
      calc s = r / (2 * √(d : ℝ)) := rfl
        _ ≤ r / 2 := div_le_div_of_nonneg_left hr.1 zero_lt_two hden
        _ ≤ (1 / 2) / 2 := div_le_div_of_nonneg_right hr.2 zero_le_two
        _ = 1 / 4 := by norm_num
    let seg : Fin d → Set ℝ := fun i ↦
      if i = 0 then
        if x 0 ≤ 1 / 4 then Set.Icc (x 0) (x 0 + s) else Set.Icc (x 0 - s) (x 0)
      else
        if x i ≤ 1 / 2 then Set.Icc (x i) (x i + s) else Set.Icc (x i - s) (x i)
    let box : Set (EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 '' (Set.univ.pi seg)
    have hbox_sub :
        box ⊆ {y : EuclideanSpace ℝ (Fin d) | dist x y ≤ r ∧ 0 < halfCubePolicy d y} := by
      rintro _ ⟨v, hv, rfl⟩
      have hv_cube : ∀ i : Fin d, v i ∈ Set.Icc (0 : ℝ) 1 ∧ |x i - v i| ≤ s := by
        intro i
        have hvi := hv i (Set.mem_univ i)
        dsimp only [seg] at hvi
        by_cases hi0 : i = 0
        · subst hi0
          rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at hvi
          split_ifs at hvi with hq
          · refine ⟨⟨(hx_cond.1 0).1.trans hvi.1,
              hvi.2.trans (by linarith)⟩, abs_le.mpr ⟨by linarith [hvi.2], by linarith [hvi.1]⟩⟩
          · refine ⟨⟨by linarith [hvi.1], hvi.2.trans (hx_cond.1 0).2⟩,
              abs_le.mpr ⟨by linarith [hvi.2], by linarith [hvi.1]⟩⟩
        · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hi0] at hvi
          split_ifs at hvi with hh
          · refine ⟨⟨(hx_cond.1 i).1.trans hvi.1,
              hvi.2.trans (by linarith)⟩, abs_le.mpr ⟨by linarith [hvi.2], by linarith [hvi.1]⟩⟩
          · refine ⟨⟨by linarith [hvi.1], hvi.2.trans (hx_cond.1 i).2⟩,
              abs_le.mpr ⟨by linarith [hvi.2], by linarith [hvi.1]⟩⟩
      have hv0_le : v 0 ≤ 1 / 2 := by
        have hv0 := hv 0 (Set.mem_univ 0)
        dsimp only [seg] at hv0
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at hv0
        split_ifs at hv0 with hq
        · linarith [hv0.2]
        · exact hv0.2.trans hx_cond.2
      have hdist : dist x (WithLp.toLp 2 v) ≤ r := by
        rw [PiLp.dist_eq_of_L2]
        calc √(∑ i : Fin d, dist (x i) (v i) ^ 2)
            ≤ √(∑ _ : Fin d, s ^ 2) := by
              refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [Real.dist_eq]
              exact pow_le_pow_left₀ (abs_nonneg _) (hv_cube i).2 2
          _ = √((d : ℝ) * s ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = √((r / 2) ^ 2) := by
              congr 1
              have hsq : √(d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
              dsimp only [s]
              field_simp [hsqrt_pos.ne']
              nlinarith [hsq]
          _ = r / 2 := Real.sqrt_sq (by linarith [hr.1])
          _ ≤ r := by linarith [hr.1]
      have hpol : 0 < halfCubePolicy d (WithLp.toLp 2 v) := by
        dsimp only [halfCubePolicy]
        rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc ⟨fun i ↦ (hv_cube i).1, hv0_le⟩)]
        exact zero_lt_one
      exact ⟨hdist, hpol⟩
    have hbox_pre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' box = Set.univ.pi seg := by
      ext v
      simp only [Set.mem_preimage, box, Set.mem_image]
      exact ⟨fun ⟨w, hw, hwv⟩ ↦ (WithLp.toLp.inj hwv) ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
    have hbox_meas : MeasurableSet box := by
      have hpi : MeasurableSet (Set.univ.pi seg) := MeasurableSet.univ_pi fun i ↦ by
        dsimp only [seg]; split_ifs <;> exact measurableSet_Icc
      rw [show box = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi seg) by
        ext y
        refine ⟨fun ⟨v, hv, hvy⟩ ↦ ?_, fun hy ↦ ⟨y.ofLp, hy, by rfl⟩⟩
        rw [← hvy]
        exact hv]
      exact hpi.preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    have hvol_box : volume box = ENNReal.ofReal s ^ d := by
      rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hbox_meas.nullMeasurableSet,
        hbox_pre, volume_pi_pi]
      calc ∏ i : Fin d, volume (seg i)
          = ∏ _ : Fin d, ENNReal.ofReal s := Finset.prod_congr rfl fun i _ ↦ by
              dsimp only [seg]
              split_ifs <;> rw [Real.volume_Icc] <;> congr 1 <;> ring
        _ = ENNReal.ofReal s ^ d := by simp
    have hvol_real : volume.real box = ((2 * √(d : ℝ)) ^ d)⁻¹ * r ^ d := by
      rw [measureReal_def, hvol_box, ← ENNReal.ofReal_pow hs_nonneg,
        ENNReal.toReal_ofReal (pow_nonneg hs_nonneg _)]
      dsimp only [s]
      rw [div_pow, div_eq_mul_inv, mul_comm (r ^ d)]
    have hsub_ball : {y : EuclideanSpace ℝ (Fin d) | dist x y ≤ r ∧ 0 < halfCubePolicy d y} ⊆
        Metric.closedBall x r := fun y hy ↦ by
      simpa [Metric.mem_closedBall, dist_comm] using hy.1
    have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d)))
        {y | dist x y ≤ r ∧ 0 < halfCubePolicy d y} ≠ ⊤ :=
      ((measure_mono hsub_ball).trans_lt measure_closedBall_lt_top).ne
    calc (unitBallVol d)⁻¹ * ((2 * √(d : ℝ)) ^ d)⁻¹ * unitBallVol d * r ^ d
        = ((2 * √(d : ℝ)) ^ d)⁻¹ * r ^ d := by
          have hvol_ne : unitBallVol d ≠ 0 := (unitBallVol_pos d).ne'
          field_simp [hvol_ne]
      _ = volume.real box := hvol_real.symm
      _ ≤ volume.real {y | dist x y ≤ r ∧ 0 < halfCubePolicy d y} :=
          measureReal_mono hbox_sub hfin

end ConeVerification

end

end Papers.arxiv_2305_11812
