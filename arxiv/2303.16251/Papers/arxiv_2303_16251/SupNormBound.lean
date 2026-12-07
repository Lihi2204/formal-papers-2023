module

/- Source paper attribution (adapted work):
   Title: Function Approximation with Randomly Initialized Neural Networks for Approximate
          Model Reference Adaptive Control
   Creators: Tyler Lekang, Andrew Lamperski
   Source: arXiv:2303.16251 (v1, 2023-03-28), https://arxiv.org/abs/2303.16251
   Copyright: Copyright © 2023 Tyler Lekang, Andrew Lamperski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2303_16251.Background
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Convex.Measure

/-!
# Extending Uniform `L²` Error Bounds to `L∞` on Convex Compact Sets

Section VI.A (`application.tex:10–111`) and Appendix E (`appendix.tex:1002–1297`) of
`arXiv:2303.16251v1` under standard Lean axioms.

## Main declarations

* Network regularity constants: `baseApproxLipConst`, `abs_baseApprox_sub_le_of_isLipschitzActOn`,
  `baseApproxOscConst`, `abs_baseApprox_sub_le_of_isBoundedOscOn`,
  `abs_baseApprox_le_of_isBoundedOscOn_zero`, `exists_counterexample_baseApprox_abs_gt_oscConst`.
* Convex centroid geometry and optimal balancing: `centroidInradius`, `barycenter_mem_interior`,
  `centroidInradius_pos`, `closedBall_barycenter_centroidInradius_subset`, `conicRadiusFactor`,
  `ball_subset_inter_closedBall`, `conicRadiusFactor_mul_div_pow_le_uniformProb_real`,
  `opt_d_factor_le_of_one_lt`, `opt_d_factor_le_two`, `supNormGeomFactor`.
* `L²(K, μ̄_K)`-to-`L∞(K)` extension bounds and Taylor specialization:
  `abs_affineShift_sub_le_of_lipschitz`, `sSup_abs_affineShift_sub_le_of_lipschitz`,
  `sSup_abs_affineShift_sub_le_of_lipschitz_of_eps_le`, `sSup_abs_taylorShift_sub_le_of_lipschitz`,
  `abs_affineShift_sub_le_of_boundedOsc`, `sSup_abs_affineShift_sub_le_of_boundedOsc`,
  `sSup_abs_affineShift_sub_le_of_boundedOsc_of_eps_le`, `sSup_abs_affineShift_sub_le_of_abs_le`,
  `sSup_abs_affineShift_sub_le_of_abs_le_of_eps_le`.
* Genuine-carrier counterexamples: `exists_counterexample_extLinf_lipschitz_unconditional`,
  `exists_counterexample_extLinf_bounded_unamended`.

## Source correspondence

* Eq. (23), Eq. (24), Eq. (25) (`application.tex:38–64`):
  `baseApproxLipConst`, `baseApproxOscConst`, and `affineShift`.
* Figure 4, Figure 5, and Appendix E (`appendix.tex:1002–1297`): `centroidInradius`,
  `conicRadiusFactor`, `ball_subset_inter_closedBall`, `opt_d_factor_le_of_one_lt`,
  `opt_d_factor_le_two`.
* Lemma 2 and Eq. (26) (`application.tex:67–103`):
  `sSup_abs_affineShift_sub_le_of_lipschitz`, `sSup_abs_taylorShift_sub_le_of_lipschitz`,
  `sSup_abs_affineShift_sub_le_of_boundedOsc`, `sSup_abs_affineShift_sub_le_of_abs_le`.

## Formalization notes

* In Lemma 2 (`application.tex:86–100`) and Appendix E (`appendix.tex:1258–1296`), the
  single-branch conic bound requires `ε_N ≤ (2 / n) * M * r * (r / D) ^ (n / 2)` (otherwise
  `B(c_K, r) ⊆ S_d` yields the global branch `((n + 2) / 2) * (D / r) ^ (n / 2) * ε_N`);
  `exists_counterexample_extLinf_lipschitz_unconditional` refutes the unconditional single-branch
  statement.
* In Eq. (26) (`application.tex:88–95`), adding `D̂` inside the geometric prefactor
  `supNormGeomFactor` fails on small-diameter convex sets `K` where `supNormGeomFactor < 1`;
  `exists_counterexample_extLinf_bounded_unamended` refutes the unamended formula, while
  `sSup_abs_affineShift_sub_le_of_boundedOsc` proves the sharp bound with `D̂` added outside.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace Pointwise
namespace Papers.arxiv_2303_16251
section NetworkLipOsc
variable {n N : ℕ} {σ : ℝ → ℝ} {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
  {K : Set (EuclideanSpace ℝ (Fin n))} {Lσ Dσ : ℝ} {θ : Fin N → ℝ}
  {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))} {x y : EuclideanSpace ℝ (Fin n)}
/-- Lipschitz constant `Lσ * ∑ i, |θ i| * ‖paramWeight (γ i)‖` of `baseApprox σ θ γ`. -/
def baseApproxLipConst (Lσ : ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) : ℝ := Lσ * ∑ i, |θ i| * ‖paramWeight (γ i)‖
/-- Definitional expansion of `baseApproxLipConst`. -/
theorem baseApproxLipConst_def (Lσ : ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    baseApproxLipConst Lσ θ γ = Lσ * ∑ i, |θ i| * ‖paramWeight (γ i)‖ := by rfl
/-- `baseApproxLipConst Lσ θ γ` is nonnegative whenever `0 ≤ Lσ`. -/
theorem baseApproxLipConst_nonneg (hLσ : 0 ≤ Lσ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) : 0 ≤ baseApproxLipConst Lσ θ γ :=
  mul_nonneg hLσ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
/-- On `K`, `baseApprox σ θ γ` with `Lσ`-Lipschitz `σ` is `baseApproxLipConst`-Lipschitz. -/
theorem abs_baseApprox_sub_le_of_isLipschitzActOn
    (hσ : IsLipschitzActOn σ (feasibleInputSet Υ K) Lσ) (hγ : ∀ i, γ i ∈ Υ) (hx : x ∈ K)
    (hy : y ∈ K) :
    |baseApprox σ θ γ x - baseApprox σ θ γ y| ≤ baseApproxLipConst Lσ θ γ * ‖x - y‖ := by
  rw [baseApprox_apply, baseApprox_apply, ← Finset.sum_sub_distrib, baseApproxLipConst_def,
    mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hlip := (isLipschitzActOn_iff.mp hσ).2 _ (inner_augInput_mem_feasibleInputSet (hγ i) hx)
    _ (inner_augInput_mem_feasibleInputSet (hγ i) hy)
  rw [← mul_sub, abs_mul]; rw [inner_augInput_sub] at hlip
  exact (mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm
    _ _) (isLipschitzActOn_iff.mp hσ).1.le)) (abs_nonneg _)).trans_eq (by ring)
/-- Oscillation constant `Dσ * ∑ i, |θ i|` of `baseApprox σ θ γ`. -/
def baseApproxOscConst (Dσ : ℝ) (θ : Fin N → ℝ) : ℝ := Dσ * ∑ i : Fin N, |θ i|
/-- Definitional expansion of `baseApproxOscConst`. -/
theorem baseApproxOscConst_def (Dσ : ℝ) (θ : Fin N → ℝ) :
    baseApproxOscConst Dσ θ = Dσ * ∑ i : Fin N, |θ i| := by rfl
/-- `baseApproxOscConst Dσ θ` is nonnegative whenever `0 ≤ Dσ`. -/
theorem baseApproxOscConst_nonneg (hDσ : 0 ≤ Dσ) (θ : Fin N → ℝ) : 0 ≤ baseApproxOscConst Dσ θ :=
  mul_nonneg hDσ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- On `K`, `baseApprox σ θ γ` with `Dσ`-oscillation activation has `baseApproxOscConst` bound. -/
theorem abs_baseApprox_sub_le_of_isBoundedOscOn (hσ : IsBoundedOscOn σ (feasibleInputSet Υ K) Dσ)
    (hγ : ∀ i, γ i ∈ Υ) (hx : x ∈ K) (hy : y ∈ K) :
    |baseApprox σ θ γ x - baseApprox σ θ γ y| ≤ baseApproxOscConst Dσ θ := by
  rw [baseApprox_apply, baseApprox_apply, ← Finset.sum_sub_distrib, baseApproxOscConst_def,
    Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sub, abs_mul, mul_comm Dσ]; exact mul_le_mul_of_nonneg_left
    ((isBoundedOscOn_iff.mp hσ).2 _ (inner_augInput_mem_feasibleInputSet (hγ i) hx) _
      (inner_augInput_mem_feasibleInputSet (hγ i) hy)) (abs_nonneg _)
/-- When `σ 0 = 0`, `|baseApprox σ θ γ x|` on `K` is bounded by `baseApproxOscConst Dσ θ`. -/
theorem abs_baseApprox_le_of_isBoundedOscOn_zero
    (hσ : IsBoundedOscOn σ (insert 0 (feasibleInputSet Υ K)) Dσ) (hσ0 : σ 0 = 0)
    (hγ : ∀ i, γ i ∈ Υ) (hx : x ∈ K) : |baseApprox σ θ γ x| ≤ baseApproxOscConst Dσ θ := by
  rw [baseApprox_apply, baseApproxOscConst_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hosc := (isBoundedOscOn_iff.mp hσ).2 _
    (Or.inr (inner_augInput_mem_feasibleInputSet (hγ i) hx)) 0 (Or.inl rfl)
  rw [hσ0, sub_zero] at hosc; rw [abs_mul, mul_comm Dσ]
  exact mul_le_mul_of_nonneg_left hosc (abs_nonneg _)
/-- Without `σ 0 = 0`, bounded oscillation of `σ` need not bound `|baseApprox σ θ γ 0|`. -/
theorem exists_counterexample_baseApprox_abs_gt_oscConst :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1))) (Υ : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ → ℝ)
      (θ : Fin 1 → ℝ) (γ : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      Convex ℝ K ∧ IsCompact K ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ K ∧ IsAdmissibleParamSet Υ ∧
      IsNonlinearAct σ ∧ (∀ᵐ y ∂volume, ContinuousAt σ y) ∧ IsBoundedOscOn σ Set.univ 1 ∧
      (∀ i, γ i ∈ Υ) ∧ baseApproxOscConst 1 θ < |baseApprox σ θ γ 0| := by
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]; let γ₀ := paramVec w₀ 0
  refine ⟨Metric.closedBall 0 1, {γ₀}, fun y ↦ scaledStep 1 y + 2, ![1], fun _ ↦ γ₀,
    convex_closedBall 0 1, isCompact_closedBall 0 1, Metric.mem_closedBall_self zero_le_one,
    isAdmissibleParamSet_iff.mpr ⟨(Set.finite_singleton γ₀).isBounded, fun v hv hw ↦ ?_⟩,
    isNonlinearAct_iff.mpr fun ⟨m, c, h⟩ ↦ isNonlinearAct_iff.mp
      (isNonlinearAct_scaledStep (c := 1) one_ne_zero) ⟨m, c - 2, fun y ↦ by linarith [h y]⟩,
    (ae_continuousAt_scaledStep 1).mono fun _ hy ↦ hy.add continuousAt_const,
    isBoundedOscOn_iff.mpr ⟨zero_lt_one, fun u hu v hv ↦ by
      simpa using (isBoundedOscOn_iff.mp (isBoundedOscOn_scaledStep zero_lt_one _)).2 u hu v hv⟩,
    fun _ ↦ rfl, by simp [baseApproxOscConst_def, baseApprox_apply, γ₀]⟩
  rw [Set.mem_singleton_iff.mp hv, paramWeight_paramVec] at hw
  exact absurd (congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hw) (by simp [w₀])
end NetworkLipOsc
section CentroidGeometry
variable {n : ℕ} {K S : Set (EuclideanSpace ℝ (Fin n))} {c xHat z : EuclideanSpace ℝ (Fin n)}
/-- Radius of the largest closed Euclidean ball centered at `Convex.barycenter K` inside `K`. -/
def centroidInradius (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ Metric.closedBall (Convex.barycenter K) r ⊆ K}
/-- Definitional expansion of `centroidInradius`. -/
theorem centroidInradius_def (K : Set (EuclideanSpace ℝ (Fin n))) : centroidInradius K =
    sSup {r | 0 ≤ r ∧ Metric.closedBall (Convex.barycenter K) r ⊆ K} := by rfl
/-- Any convex subset `K` with positive Lebesgue volume has nonempty interior. -/
theorem interior_nonempty_of_convex_volume_pos (hK_conv : Convex ℝ K) (hvol : 0 < volume K) :
    (interior K).Nonempty := (Convex.addHaar_pos_iff_interior_nonempty hK_conv).mp hvol
/-- For convex compact `K` of positive volume, `Convex.barycenter K ∈ interior K`. -/
theorem barycenter_mem_interior (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hvol : 0 < volume K) : Convex.barycenter K ∈ interior K := by
  set b := Convex.barycenter K
  obtain ⟨x₀, hx₀⟩ := interior_nonempty_of_convex_volume_pos hK_conv hvol
  have hbar0 := Convex.barycenter_vadd_neg_barycenter (ENNReal.toReal_pos hvol.ne'
    hK_comp.isBounded.measure_lt_top.ne) (continuousOn_id.integrableOn_compact hK_comp)
  obtain ⟨y, hy, hy_eq⟩ := interior_vadd (-b) K ▸ Convex.zero_mem_interior_of_barycenter_eq_zero
    (hK_conv.vadd (-b)) (hK_comp.vadd (-b)) (interior_vadd (-b) K ▸ ⟨-b + x₀, x₀, hx₀, rfl⟩) hbar0
  exact (neg_add_eq_zero.mp hy_eq : b = y) ▸ hy
private theorem nontrivial_euclideanSpace_of_pos (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h⟩
private theorem two_mul_le_diam_of_closedBall_subset (hn : 0 < n) (hK_bd : Bornology.IsBounded K)
    {r : ℝ} (hr : 0 ≤ r) (hsub : Metric.closedBall (Convex.barycenter K) r ⊆ K) :
    2 * r ≤ Metric.diam K := by have := nontrivial_euclideanSpace_of_pos hn; exact
  (Metric.diam_closedBall_eq _ hr).symm.trans_le (Metric.diam_mono hsub hK_bd)
/-- For `0 < n` and bounded `K`, the set of centroid-inscribed ball radii is `BddAbove`. -/
theorem bddAbove_inradiusSet (hn : 0 < n) (hK_bd : Bornology.IsBounded K) :
    BddAbove {r : ℝ | 0 ≤ r ∧ Metric.closedBall (Convex.barycenter K) r ⊆ K} :=
  ⟨Metric.diam K / 2, fun _ hr ↦ by
    linarith [two_mul_le_diam_of_closedBall_subset hn hK_bd hr.1 hr.2]⟩
/-- For `0 < n`, any convex compact `K` of positive volume has `0 < centroidInradius K`. -/
theorem centroidInradius_pos (hn : 0 < n) (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hvol : 0 < volume K) : 0 < centroidInradius K := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (barycenter_mem_interior hK_conv hK_comp hvol))
  exact lt_of_lt_of_le (half_pos hε) (le_csSup (bddAbove_inradiusSet hn hK_comp.isBounded)
    ⟨by positivity, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩)
/-- The closed ball of radius `centroidInradius K` around `Convex.barycenter K` lies in `K`. -/
theorem closedBall_barycenter_centroidInradius_subset (hn : 0 < n) (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (hvol : 0 < volume K) :
    Metric.closedBall (Convex.barycenter K) (centroidInradius K) ⊆ K := by
  set b := Convex.barycenter K; set Rset := {r : ℝ | 0 ≤ r ∧ Metric.closedBall b r ⊆ K}
  have hb : b ∈ K := interior_subset (barycenter_mem_interior hK_conv hK_comp hvol)
  have hne : Rset.Nonempty := ⟨0, le_rfl, by simpa [Metric.closedBall_zero] using hb⟩
  intro y hy; rw [centroidInradius_def, Metric.mem_closedBall, dist_eq_norm] at hy
  rw [← hK_comp.isClosed.closure_eq, Metric.mem_closure_iff]; intro ε hε
  by_cases hyb : ‖y - b‖ < ε
  · exact ⟨b, hb, by simpa [dist_eq_norm] using hyb⟩
  · have hyb_pos : 0 < ‖y - b‖ := lt_of_lt_of_le hε (not_lt.mp hyb)
    let t : ℝ := 1 - ε / (2 * ‖y - b‖); have ht_nn : 0 ≤ t := sub_nonneg.mpr <|
      (div_le_one (by positivity)).mpr (by linarith [not_lt.mp hyb])
    obtain ⟨r', hr'S, hr'⟩ := (lt_csSup_iff (bddAbove_inradiusSet hn hK_comp.isBounded) hne).mp
      ((mul_lt_mul_of_pos_right (sub_lt_self 1 (by positivity)) hyb_pos).trans_le
        (by rw [one_mul]; exact hy) : t * ‖y - b‖ < sSup Rset)
    refine ⟨b + t • (y - b), hr'S.2 (by rw [Metric.mem_closedBall, dist_eq_norm,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nn]; exact hr'.le), ?_⟩
    rw [dist_eq_norm, show y - (b + t • (y - b)) = (ε / (2 * ‖y - b‖)) • (y - b) by
      simp only [t, sub_smul, one_smul]; abel, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [show ε / (2 * ‖y - b‖) * ‖y - b‖ = ε / 2 by field_simp [hyb_pos.ne']]
/-- The centroid inradius of `K` is bounded by `Metric.diam K`. -/
theorem centroidInradius_le_diam (hn : 0 < n) (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hvol : 0 < volume K) : centroidInradius K ≤ Metric.diam K := by
  have hpos := centroidInradius_pos hn hK_conv hK_comp hvol; linarith
    [two_mul_le_diam_of_closedBall_subset hn hK_comp.isBounded hpos.le
      (closedBall_barycenter_centroidInradius_subset hn hK_conv hK_comp hvol)]
private theorem centroidInradius_closedBall_zero (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    centroidInradius (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) = R := by
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  have := nontrivial_euclideanSpace_of_pos hn
  have hbar : Convex.barycenter B = 0 := Convex.barycenter_eq_zero_of_neg_eq
    (by ext x; simp [B, Metric.mem_closedBall, dist_zero_right])
  have hle : R ≤ centroidInradius B := centroidInradius_def B ▸
    le_csSup (bddAbove_inradiusSet hn Metric.isBounded_closedBall) ⟨hR.le, by rw [hbar]⟩
  have hB_pos := Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin n)) hR
  linarith [show 2 * centroidInradius B ≤ 2 * R by
    simpa [B, Metric.diam_closedBall_eq (0 : EuclideanSpace ℝ (Fin n)) hR.le] using
      two_mul_le_diam_of_closedBall_subset hn Metric.isBounded_closedBall
        (centroidInradius_pos hn (convex_closedBall 0 R) (isCompact_closedBall 0 R) hB_pos).le
        (closedBall_barycenter_centroidInradius_subset hn (convex_closedBall 0 R)
          (isCompact_closedBall 0 R) hB_pos)]
/-- Conic inscribed-ball radius factor `r / (r + √(r² + l²))`. -/
def conicRadiusFactor (r l : ℝ) : ℝ := r / (r + Real.sqrt (r ^ 2 + l ^ 2))
/-- Definitional expansion of `conicRadiusFactor`. -/
theorem conicRadiusFactor_def (r l : ℝ) :
    conicRadiusFactor r l = r / (r + Real.sqrt (r ^ 2 + l ^ 2)) := by rfl
/-- `conicRadiusFactor r l` is strictly positive whenever `0 < r`. -/
theorem conicRadiusFactor_pos {r : ℝ} (hr : 0 < r) (l : ℝ) : 0 < conicRadiusFactor r l :=
  div_pos hr (add_pos_of_pos_of_nonneg hr (Real.sqrt_nonneg _))
/-- Conic inscribed-ball radius identity when `dscr * (1 + sin (arctan (r / l))) = R_ball`. -/
theorem dscr_mul_sin_arctan_eq {r l dscr R_ball : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hdscr : dscr * (1 + Real.sin (Real.arctan (r / l))) = R_ball) :
    dscr * Real.sin (Real.arctan (r / l)) = conicRadiusFactor r l * R_ball := by
  have hS := Real.sqrt_pos.mpr (by positivity : 0 < r ^ 2 + l ^ 2); have hden := add_pos hr hS
  rw [← hdscr, Real.sin_arctan, show 1 + (r / l) ^ 2 = (r ^ 2 + l ^ 2) / l ^ 2 by
    rw [div_pow, one_add_div (pow_ne_zero 2 hl.ne'), add_comm], Real.sqrt_div (by positivity),
    Real.sqrt_sq hl.le, conicRadiusFactor_def]; field_simp [hl.ne', hS.ne', hden.ne']; ring
/-- `conicRadiusFactor r l` is antitone in `l ≥ 0` for `0 < r`. -/
theorem conicRadiusFactor_anti_right {r l₁ l₂ : ℝ} (hr : 0 < r) (hl₁ : 0 ≤ l₁) (hl : l₁ ≤ l₂) :
    conicRadiusFactor r l₂ ≤ conicRadiusFactor r l₁ := by
  rw [conicRadiusFactor_def, conicRadiusFactor_def]; gcongr
/-- For `0 < r ≤ l`, `conicRadiusFactor r l ≤ 1 / (1 + √2)`. -/
theorem conicRadiusFactor_le_inv_one_add_sqrt_two {r l : ℝ} (hr : 0 < r) (hrl : r ≤ l) :
    conicRadiusFactor r l ≤ 1 / (1 + Real.sqrt 2) := by
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  refine (conicRadiusFactor_anti_right hr hr.le hrl).trans_eq ?_
  rw [conicRadiusFactor_def, show r ^ 2 + r ^ 2 = 2 * r ^ 2 by ring, Real.sqrt_mul zero_le_two,
    Real.sqrt_sq hr.le]; field_simp [hr.ne', hpos.ne']
/-- Homothetic inscribed-ball containment inside `K ∩ Metric.closedBall xHat R_ball`. -/
theorem ball_subset_inter_closedBall {r D R_ball : ℝ} (hK_conv : Convex ℝ K)
    (hc_ball : Metric.closedBall c r ⊆ K) (hr : 0 < r) (hxHat : xHat ∈ K)
    (hdist : ‖xHat - c‖ ≤ D) (hR_pos : 0 < R_ball) (hR_le : R_ball ≤ r + ‖xHat - c‖) :
    Metric.ball ((1 - R_ball / (r + ‖xHat - c‖)) • xHat + (R_ball / (r + ‖xHat - c‖)) • c)
        (conicRadiusFactor r D * R_ball) ⊆ K ∩ Metric.closedBall xHat R_ball := by
  have hl_le : ‖xHat - c‖ ≤ Real.sqrt (r ^ 2 + D ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    |>.trans_le (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (xHat - c), sq_nonneg r]))
  intro y hy; set l := ‖xHat - c‖; have hrl_pos : 0 < r + l := add_pos_of_pos_of_nonneg hr
    (norm_nonneg _); set t := R_ball / (r + l); have ht_pos : 0 < t := div_pos hR_pos hrl_pos
  set p := (1 - t) • xHat + t • c; have hyp : ‖y - p‖ ≤ t * r := (Metric.mem_ball.mp hy).le.trans
    (conicRadiusFactor_def r D ▸ (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hr.le hrl_pos (add_le_add_right hl_le r)) hR_pos.le).trans_eq
      (by dsimp only [t]; ring))
  refine ⟨?_, ?_⟩
  · have hw_mem : c + t⁻¹ • (y - p) ∈ K := hc_ball <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]; exact (mul_le_mul_of_nonneg_left hyp
        (inv_nonneg.mpr ht_pos.le)).trans_eq (inv_mul_cancel_left₀ ht_pos.ne' r)
    exact (show (1 - t) • xHat + t • (c + t⁻¹ • (y - p)) = y by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; simp only [p]; abel) ▸
      hK_conv hxHat hw_mem (sub_nonneg.mpr ((div_le_one hrl_pos).mpr hR_le)) ht_pos.le
        (sub_add_cancel 1 t)
  · rw [Metric.mem_closedBall, dist_eq_norm, show y - xHat = (y - p) + t • (c - xHat) by
      simp only [p, sub_smul, one_smul, smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg ht_pos.le,
      norm_sub_rev c xHat]; linarith [show t * r + t * l = R_ball by
      rw [show t * r + t * l = t * (r + l) by ring, div_mul_cancel₀ _ hrl_pos.ne']]
/-- Lower bound `(rad / ρ) ^ n ≤ (uniformProb K).real S` when `Metric.ball z rad ⊆ S ⊆ K`. -/
theorem div_pow_le_uniformProb_real_of_ball_subset (hn : 0 < n) {ρ rad : ℝ}
    (hK_comp : IsCompact K) (hvol : 0 < volume K) (hK_sub : K ⊆ Metric.closedBall 0 ρ)
    (hρ : 0 < ρ) (hSK : S ⊆ K) (hrad : 0 ≤ rad) (hball : Metric.ball z rad ⊆ S) :
    (rad / ρ) ^ n ≤ (uniformProb K).real S := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have hK_fin : volume K ≠ ⊤ :=
    hK_comp.isBounded.measure_lt_top.ne
  set ω : ℝ := Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1); have hω_pos : 0 < ω :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n) (Real.Gamma_pos_of_pos (by positivity))
  have hvolS_ge : rad ^ n * ω ≤ volume.real S := (show volume.real (Metric.ball z rad) = _ by
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hrad,
      ENNReal.toReal_ofReal hω_pos.le]).symm.trans_le
    (measureReal_mono hball (ne_top_of_le_ne_top hK_fin (measure_mono hSK)))
  have hvolK_le : volume.real K ≤ ρ ^ n * ω := (measureReal_mono hK_sub
    Metric.isBounded_closedBall.measure_lt_top.ne).trans_eq <| by
      rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_closedBall, Fintype.card_fin,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le,
        ENNReal.toReal_ofReal hω_pos.le]
  rw [uniformProb_def, MeasureTheory.measureReal_def, ProbabilityTheory.cond_apply
    hK_comp.isClosed.measurableSet volume S, Set.inter_eq_self_of_subset_right hSK,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← MeasureTheory.measureReal_def,
    ← MeasureTheory.measureReal_def, div_pow, ← mul_div_mul_right (rad ^ n) (ρ ^ n) hω_pos.ne']
  exact (div_le_div_of_nonneg_right hvolS_ge (by positivity)).trans
    (div_le_div_of_nonneg_left measureReal_nonneg (ENNReal.toReal_pos hvol.ne' hK_fin) hvolK_le)
/-- Uniform-probability lower bound for `K ∩ Metric.closedBall xHat R_ball`. -/
theorem conicRadiusFactor_mul_div_pow_le_uniformProb_real (hn : 0 < n) {r ρ D R_ball : ℝ}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hvol : 0 < volume K)
    (hc_ball : Metric.closedBall c r ⊆ K) (hr : 0 < r) (hK_sub : K ⊆ Metric.closedBall 0 ρ)
    (hρ : 0 < ρ) (hρD : ρ ≤ D) (hxHat : xHat ∈ K) (hdist : ‖xHat - c‖ ≤ D) (hR_pos : 0 < R_ball)
    (hR_le : R_ball ≤ r + ‖xHat - c‖) : (conicRadiusFactor r D * R_ball / D) ^ n ≤
      (uniformProb K).real (K ∩ Metric.closedBall xHat R_ball) := by
  have hrad := mul_nonneg (conicRadiusFactor_pos hr D).le hR_pos.le; exact (pow_le_pow_left₀
    (div_nonneg hrad (lt_of_lt_of_le hρ hρD).le) (div_le_div_of_nonneg_left hrad hρ hρD) n).trans
    (div_pow_le_uniformProb_real_of_ball_subset hn hK_comp hvol hK_sub hρ Set.inter_subset_left
      hrad (ball_subset_inter_closedBall hK_conv hc_ball hr hxHat hdist hR_pos hR_le))
/-- Second-moment Markov/Chebyshev inequality under `uniformProb K`. -/
theorem uniformProb_real_abs_ge_mul_sq_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hint : Integrable (fun x ↦ (g x) ^ 2) (uniformProb K)) :
    (uniformProb K).real {x ∈ K | τ ≤ |g x|} * τ ^ 2 ≤ (l2UnifNorm K g) ^ 2 := by
  rw [l2UnifNorm_sq, mul_comm]; have hsub : {x ∈ K | τ ≤ |g x|} ⊆ {x | τ ^ 2 ≤ (g x) ^ 2} :=
    fun x ⟨_, hx⟩ ↦ by change τ ^ 2 ≤ _; rw [← sq_abs (g x)]; exact pow_le_pow_left₀ hτ hx 2
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
    (sq_nonneg τ)).trans (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint _)
/-- Global optimality of `d = (n + 2) / n` minimizing `d / (d - 1) ^ (2 / (n + 2))` on `1 < d`. -/
theorem opt_d_factor_le_of_one_lt (hn : 0 < n) {d : ℝ} (hd : 1 < d) :
    ((n + 2 : ℝ) / n) / ((2 : ℝ) / n) ^ ((2 : ℝ) / (n + 2 : ℝ)) ≤
      d / (d - 1) ^ ((2 : ℝ) / (n + 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hd1 : 0 < d - 1 := sub_pos.mpr hd
  set e : ℝ := (2 : ℝ) / (n + 2 : ℝ); have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := e) (w₂ := (n : ℝ) / (n + 2 : ℝ)) (p₁ := (d - 1) / ((2 : ℝ) / n)) (p₂ := 1)
    (by positivity) (by positivity) (by positivity) zero_le_one (by dsimp [e]; field_simp; ring)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hd1.le (by positivity),
    show e * ((d - 1) / ((2 : ℝ) / n)) + (n : ℝ) / (n + 2 : ℝ) = d / ((n + 2 : ℝ) / n) by
      simp only [e]; field_simp [hn_pos.ne']; ring] at hamgm
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hamgm ⊢; linarith
private theorem add_two_sq_le_two_pow_succ : ∀ k : ℕ, (k + 7) ^ 2 ≤ 2 ^ (k + 6)
  | 0 => by decide
  | k + 1 => (by have := Nat.zero_le (k ^ 2); ring_nf; omega : (k + 1 + 7) ^ 2 ≤ 2 * (k + 7) ^ 2)
      |>.trans ((Nat.mul_le_mul_left 2 (add_two_sq_le_two_pow_succ k)).trans_eq (by ring))
private theorem opt_d_pow_le_two_pow (hn : 0 < n) :
    ((n + 2 : ℝ) / n) ^ (n + 2) / ((2 : ℝ) / n) ^ 2 ≤ (2 : ℝ) ^ (n + 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  suffices hnat : (n + 2 : ℝ) ^ (n + 2) ≤ (2 : ℝ) ^ (n + 4) * (n : ℝ) ^ n by
    rw [div_pow, div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact hnat.trans_eq (by rw [pow_add (n : ℝ) n 2]; field_simp [hn_pos.ne']; ring)
  by_cases h5 : n < 5
  · interval_cases n <;> norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h5)
    have h1 : 1 + 2 / ((k + 5 : ℕ) : ℝ) ≤ Real.exp (2 / ((k + 5 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (2 / ((k + 5 : ℕ) : ℝ))]
    have hexp : (1 + 2 / ((k + 5 : ℕ) : ℝ)) ^ (k + 5) ≤ 8 := (pow_le_pow_left₀ (by positivity)
      h1 (k + 5)).trans <| by rw [← Real.exp_nat_mul, show ((k + 5 : ℕ) : ℝ) *
        (2 / ((k + 5 : ℕ) : ℝ)) = 1 + 1 by field_simp [hn_pos.ne']; ring, Real.exp_add]; nlinarith
        [Real.exp_one_lt_d9, (Real.exp_pos 1).le]
    have hsq : (k + 5 + 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 5 + 1) := by simpa [Nat.cast_add] using
      (by exact_mod_cast add_two_sq_le_two_pow_succ k : ((k + 5 + 2 : ℕ) : ℝ) ^ 2 ≤ _)
    have hsplit : (k + 5 + 2 : ℝ) ^ (k + 5 + 2) = (1 + 2 / ((k + 5 : ℕ) : ℝ)) ^ (k + 5) *
        ((k + 5 + 2 : ℝ) ^ 2 * ((k + 5 : ℕ) : ℝ) ^ (k + 5)) := by
      rw [pow_add _ (k + 5) 2, ← show (1 + 2 / ((k + 5 : ℕ) : ℝ)) * ((k + 5 : ℕ) : ℝ) =
        (k + 5 + 2 : ℝ) by field_simp [hn_pos.ne']; push_cast; ring, mul_pow]; ring
    have hmain := hsplit ▸ mul_le_mul hexp (mul_le_mul_of_nonneg_right hsq (by positivity))
      (by positivity) (by norm_num)
    simpa [Nat.cast_add, ← mul_assoc, show (8 : ℝ) * (2 : ℝ) ^ (k + 5 + 1) = (2 : ℝ) ^ (k + 5 + 4)
      by ring] using hmain
/-- For every dimension `0 < n`, `((n + 2 : ℝ) / n) / ((2 : ℝ) / n) ^ (2 / (n + 2)) ≤ 2`. -/
theorem opt_d_factor_le_two (hn : 0 < n) :
    ((n + 2 : ℝ) / n) / ((2 : ℝ) / n) ^ ((2 : ℝ) / (n + 2 : ℝ)) ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine le_of_pow_le_pow_left₀ (by positivity : n + 2 ≠ 0) zero_le_two ?_; rw [div_pow,
    ← Real.rpow_natCast (_ ^ _) (n + 2), ← Real.rpow_mul (by positivity),
    show (2 : ℝ) / (n + 2 : ℝ) * ((n + 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by push_cast; field_simp,
    Real.rpow_natCast]; exact opt_d_pow_le_two_pow hn
end CentroidGeometry
section SupNormBounds
/-- Geometric prefactor `2 * (r / (D * (r + √(r² + D²)))) ^ (-n / (n + 2))`. -/
def supNormGeomFactor (n : ℕ) (r D : ℝ) : ℝ :=
  2 * (r / (D * (r + Real.sqrt (r ^ 2 + D ^ 2)))) ^ (-(n : ℝ) / (n + 2 : ℝ))
/-- Definitional expansion of `supNormGeomFactor`. -/
theorem supNormGeomFactor_def (n : ℕ) (r D : ℝ) : supNormGeomFactor n r D =
    2 * (r / (D * (r + Real.sqrt (r ^ 2 + D ^ 2)))) ^ (-(n : ℝ) / (n + 2 : ℝ)) := by rfl
/-- Positive-exponent form of `supNormGeomFactor` in terms of `D / conicRadiusFactor r D`. -/
theorem supNormGeomFactor_eq_div_conicRadiusFactor (n : ℕ) {r D : ℝ} (hr : 0 < r) (hD : 0 < D) :
    supNormGeomFactor n r D = 2 * (D / conicRadiusFactor r D) ^ ((n : ℝ) / (n + 2 : ℝ)) := by
  have hcf : 0 < conicRadiusFactor r D := conicRadiusFactor_pos hr D
  rw [supNormGeomFactor_def, show r / (D * (r + Real.sqrt (r ^ 2 + D ^ 2))) =
    (D / conicRadiusFactor r D)⁻¹ by rw [conicRadiusFactor_def]; field_simp [hr.ne', hD.ne'],
    neg_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
/-- `supNormGeomFactor n r D` is strictly positive whenever `0 < r` and `0 < D`. -/
theorem supNormGeomFactor_pos (n : ℕ) {r D : ℝ} (hr : 0 < r) (hD : 0 < D) :
    0 < supNormGeomFactor n r D := supNormGeomFactor_eq_div_conicRadiusFactor n hr hD ▸
  mul_pos zero_lt_two (Real.rpow_pos_of_pos (div_pos hD (conicRadiusFactor_pos hr D)) _)
private abbrev conicBranch {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (M εN : ℝ) : ℝ :=
  supNormGeomFactor n (centroidInradius K) (Metric.diam K) * (M ^ n * εN ^ 2) ^ (1 / (n + 2 : ℝ))
private abbrev globalBranch {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (εN : ℝ) : ℝ :=
  ((n + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^ ((n : ℝ) / 2) * εN
private abbrev conicThresh {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (M : ℝ) : ℝ :=
  (2 / (n : ℝ)) * M * centroidInradius K * (centroidInradius K / Metric.diam K) ^ ((n : ℝ) / 2)
section DomainBounds
variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ}
  (hn : 0 < n) (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hvol : 0 < volume K)
  (hK_sub : K ⊆ Metric.closedBall 0 ρ) (hρ : 0 < ρ) (hρD : ρ ≤ Metric.diam K)
  {f fHat err g : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
  {b L Lhat Ltilde Dhat M_lip M_osc εN B : ℝ}
private theorem continuousOn_of_abs_sub_le (hL : 0 ≤ L)
    (hg : ∀ x ∈ K, ∀ y ∈ K, |g x - g y| ≤ L * ‖x - y‖) : ContinuousOn g K :=
  (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun x hx y hy ↦ by
    simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL] using hg x hx y hy).continuousOn
private theorem memLp_of_continuousOn (hK_comp : IsCompact K) (hg : ContinuousOn g K) :
    MemLp g 2 (uniformProb K) := by
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hg
  exact memLp_uniformProb_of_abs_le hK_comp.isClosed.measurableSet
    (uniformProb_def K ▸ (hg.aestronglyMeasurable hK_comp.isClosed.measurableSet).smul_measure _)
    fun x hx ↦ by simpa [Real.norm_eq_abs] using hC x hx
private theorem nonempty_of_volume_pos (hvol : 0 < volume K) : K.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hvol
private theorem sSup_abs_image_le (hvol : 0 < volume K) (h : ∀ x ∈ K, |g x| ≤ B) :
    sSup ((fun x ↦ |g x|) '' K) ≤ B :=
  csSup_le ((nonempty_of_volume_pos hvol).image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
private theorem abs_affineShift_sub_fHat_lip (hf : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ L * ‖x - y‖)
    (hfHat : ∀ x ∈ K, ∀ y ∈ K, |fHat x - fHat y| ≤ Lhat * ‖x - y‖) :
    ∀ u ∈ K, ∀ v ∈ K, |(affineShift f a b u - fHat u) - (affineShift f a b v - fHat v)| ≤
      (L + ‖a‖ + Lhat) * ‖u - v‖ := fun u hu v hv ↦ by
  rw [show (affineShift f a b u - fHat u) - (affineShift f a b v - fHat v) =
    (affineShift f a b u - affineShift f a b v) - (fHat u - fHat v) by ring]
  exact (abs_sub _ _).trans ((add_le_add (abs_affineShift_sub_le (hf u hu v hv))
    (hfHat u hu v hv)).trans_eq (by ring))
include hn hK_conv hK_comp hvol hK_sub hρ hρD
private theorem lip_osc_l2UnifNorm_bounds (hM_lip : 0 ≤ M_lip)
    (herr_int : Integrable (fun x ↦ (err x) ^ 2) (uniformProb K))
    (herr_osc : ∀ x ∈ K, ∀ y ∈ K, |err x - err y| ≤ M_lip * ‖x - y‖ + M_osc)
    (hεN : 0 < εN) (herr_l2 : l2UnifNorm K err ≤ εN) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    (|err x| ≤ max (conicBranch K M_lip εN) (globalBranch K εN) + M_osc) ∧
    (εN ≤ conicThresh K M_lip → |err x| ≤ conicBranch K M_lip εN + M_osc) := by
  set r := centroidInradius K; set D := Metric.diam K; set c := Convex.barycenter K
  have hr : 0 < r := centroidInradius_pos hn hK_conv hK_comp hvol
  have hrD : r ≤ D := centroidInradius_le_diam hn hK_conv hK_comp hvol
  have hD : 0 < D := lt_of_lt_of_le hr hrD; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set B1 := conicBranch K M_lip εN; set B2 := globalBranch K εN
  have hB1_nn : 0 ≤ B1 := mul_nonneg (supNormGeomFactor_pos n hr hD).le (by positivity)
  have hB2_pos : 0 < B2 := by positivity
  by_cases hh : |err x| ≤ M_osc
  · exact ⟨by linarith [le_max_right B1 B2], fun _ ↦ by linarith⟩
  · set h' := |err x| - M_osc; have hh' : 0 < h' := sub_pos.mpr (not_le.mp hh)
    rcases eq_or_lt_of_le hM_lip with rfl | hM_pos
    · refine ⟨?_, fun heps ↦ absurd (heps.trans_eq (by dsimp [conicThresh]; ring))
        (not_le_of_gt hεN)⟩
      have hsubK : K ⊆ {y ∈ K | h' ≤ |err y|} := fun y hy ↦
        ⟨hy, by linarith [herr_osc x hx y hy, abs_sub_abs_le_abs_sub (err x) (err y)]⟩
      have hprob1 : (uniformProb K).real K = 1 := by
        rw [uniformProb_def, MeasureTheory.measureReal_def, ProbabilityTheory.cond_apply_self
          hvol.ne' hK_comp.isBounded.measure_lt_top.ne, ENNReal.toReal_one]
      have h1_le : 1 * h' ^ 2 ≤ εN ^ 2 := hprob1 ▸ (mul_le_mul_of_nonneg_right
        (measureReal_mono hsubK (measure_ne_top _ _)) (sq_nonneg _)).trans
        ((uniformProb_real_abs_ge_mul_sq_le hh'.le herr_int).trans
          (pow_le_pow_left₀ (l2UnifNorm_nonneg K err) herr_l2 2))
      have h1_Dr := Real.one_le_rpow ((one_le_div hr).mpr hrD) (by positivity : 0 ≤ (n : ℝ) / 2)
      have hε_B2 : εN ≤ B2 := (by ring : εN = 1 * 1 * εN).trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) h1_Dr zero_le_one (by linarith)) hεN.le)
      linarith [le_of_sq_le_sq (a := h') (by linarith) hεN.le, le_max_right B1 B2]
    · set d : ℝ := (n + 2 : ℝ) / n; have hd_pos : 0 < d := by positivity
      set R_ball : ℝ := h' / (d * M_lip); have hR_pos : 0 < R_ball := by positivity
      set S_d : Set (EuclideanSpace ℝ (Fin n)) := K ∩ Metric.closedBall x R_ball
      set τ : ℝ := (2 / (n + 2 : ℝ)) * h'; have hτ_pos : 0 < τ := by positivity
      have hS_sub : S_d ⊆ {y ∈ K | τ ≤ |err y|} := fun y ⟨hyK, hyB⟩ ↦ ⟨hyK, by
        have hxy : ‖x - y‖ ≤ R_ball := dist_eq_norm x y ▸ dist_comm x y ▸
          Metric.mem_closedBall.mp hyB
        have hmul : M_lip * ‖x - y‖ ≤ h' / d := (mul_le_mul_of_nonneg_left hxy hM_pos.le).trans_eq
          (by dsimp only [R_ball]; field_simp [hd_pos.ne', hM_pos.ne'])
        have htau_eq : h' - h' / d = τ := by dsimp only [d, τ]; field_simp [hn_pos.ne']; ring
        linarith [herr_osc x hx y hyK, abs_sub_abs_le_abs_sub (err x) (err y),
          show |err x| = h' + M_osc by dsimp only [h']; ring]⟩
      have hprob_tau : (uniformProb K).real S_d * τ ^ 2 ≤ εN ^ 2 := (mul_le_mul_of_nonneg_right
        (measureReal_mono hS_sub (measure_ne_top _ _)) (sq_nonneg _)).trans
        ((uniformProb_real_abs_ge_mul_sq_le hτ_pos.le herr_int).trans
          (pow_le_pow_left₀ (l2UnifNorm_nonneg K err) herr_l2 2))
      have hc_ball : Metric.closedBall c r ⊆ K :=
        closedBall_barycenter_centroidInradius_subset hn hK_conv hK_comp hvol
      by_cases hcase : R_ball ≤ r + ‖x - c‖
      · have hB1 : h' ≤ B1 := le_of_pow_le_pow_left₀ (by positivity : n + 2 ≠ 0) hB1_nn <| by
          have hdist : ‖x - c‖ ≤ D := dist_eq_norm x c ▸ Metric.dist_le_diam_of_mem
            hK_comp.isBounded hx (interior_subset (barycenter_mem_interior hK_conv hK_comp hvol))
          have hcf_pos := conicRadiusFactor_pos hr D; have hcomb := (mul_le_mul_of_nonneg_right
            (conicRadiusFactor_mul_div_pow_le_uniformProb_real hn hK_conv hK_comp hvol hc_ball hr
              hK_sub hρ hρD hx hdist hR_pos hcase) (sq_nonneg _)).trans hprob_tau
          have htau_d : τ = ((2 : ℝ) / n / d) * h' := by dsimp [d, τ]; field_simp [hn_pos.ne']
          have hrew : h' ^ (n + 2) = (d ^ (n + 2) / ((2 : ℝ) / n) ^ 2) *
              (D / conicRadiusFactor r D) ^ n *
              (M_lip ^ n * ((conicRadiusFactor r D * R_ball / D) ^ n * τ ^ 2)) := by
            rw [htau_d, show conicRadiusFactor r D * R_ball / D = conicRadiusFactor r D * h' /
              (D * d * M_lip) by dsimp [R_ball]; rw [mul_div_assoc', div_div, mul_comm _ D,
                mul_assoc]]
            dsimp only [d]; rw [pow_add h' n 2]; (repeat rw [div_pow]); repeat rw [mul_pow]
            rw [div_pow, pow_add (n : ℝ) n 2, pow_add ((n : ℝ) + 2) n 2]
            field_simp [hM_pos.ne', hn_pos.ne', hcf_pos.ne', hD.ne']
          have hB1_pow : B1 ^ (n + 2) = (2 : ℝ) ^ (n + 2) * (D / conicRadiusFactor r D) ^ n *
              (M_lip ^ n * εN ^ 2) := by
            dsimp only [B1, conicBranch]; rw [supNormGeomFactor_eq_div_conicRadiusFactor n hr hD,
              mul_pow, mul_pow, ← Real.rpow_natCast ((D / conicRadiusFactor r D) ^ _) (n + 2),
              ← Real.rpow_mul (by positivity), show (n : ℝ) / (n + 2 : ℝ) * ((n + 2 : ℕ) : ℝ) = n
                by push_cast; exact div_mul_cancel₀ _ (by positivity), Real.rpow_natCast,
              ← Real.rpow_natCast ((M_lip ^ n * εN ^ 2) ^ _) (n + 2), ← Real.rpow_mul
                (by positivity), show (1 : ℝ) / (n + 2 : ℝ) * ((n + 2 : ℕ) : ℝ) = 1 by
                push_cast; exact div_mul_cancel₀ _ (by positivity), Real.rpow_one]
          rw [hB1_pow, hrew]; exact (by gcongr : _ ≤ (d ^ (n + 2) / ((2 : ℝ) / n) ^ 2) *
            (D / conicRadiusFactor r D) ^ n * (M_lip ^ n * εN ^ 2)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (opt_d_pow_le_two_pow hn)
              (by positivity)) (by positivity))
        exact ⟨by linarith [le_max_left B1 B2], fun _ ↦ by linarith⟩
      · have hball_sub : Metric.ball c r ⊆ S_d := fun y hy ↦
          ⟨hc_ball (Metric.ball_subset_closedBall hy), Metric.mem_closedBall.mpr <| by
            have hcx : dist c x = ‖x - c‖ := dist_comm c x ▸ dist_eq_norm x c
            linarith [Metric.mem_ball.mp hy, dist_triangle y c x, not_le.mp hcase]⟩
        have hcomb := (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hr.le hρ hρD) n).trans
          (div_pow_le_uniformProb_real_of_ball_subset hn hK_comp hvol hK_sub hρ
            Set.inter_subset_left hr.le hball_sub)) (sq_nonneg _)).trans hprob_tau
        have hB2 : h' ≤ B2 := le_of_sq_le_sq (by
          have hDr_sq : ((D / r) ^ ((n : ℝ) / 2)) ^ 2 = (D / r) ^ n := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
              show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n by push_cast; ring, Real.rpow_natCast]
          have htau_sq : h' ^ 2 = ((n + 2) / 2) ^ 2 * (D / r) ^ n * ((r / D) ^ n * τ ^ 2) := by
            dsimp only [τ]; rw [mul_pow, div_pow, div_pow, div_pow]; field_simp [hr.ne', hD.ne']
          dsimp only [B2, globalBranch]; rw [mul_pow, mul_pow, hDr_sq, htau_sq]
          exact mul_le_mul_of_nonneg_left hcomb (by positivity)) hB2_pos.le
        refine ⟨by linarith [le_max_right B1 B2], fun heps ↦ False.elim ?_⟩
        have hr_lt : r < h' / (d * M_lip) := by linarith [not_le.mp hcase, norm_nonneg (x - c)]
        have hgt : d * M_lip * r < h' := by rwa [lt_div_iff₀ (by positivity), mul_comm r] at hr_lt
        have hB2_le : B2 ≤ d * M_lip * r := (mul_le_mul_of_nonneg_left heps
          (by positivity : 0 ≤ ((n + 2 : ℝ) / 2) * (D / r) ^ ((n : ℝ) / 2))).trans_eq <| by
            dsimp only [conicThresh]; rw [show ((n + 2 : ℝ) / 2) * (D / r) ^ ((n : ℝ) / 2) *
              ((2 / (n : ℝ)) * M_lip * r * (r / D) ^ ((n : ℝ) / 2)) =
              ((n + 2 : ℝ) / 2) * (2 / (n : ℝ)) * M_lip * r *
              ((D / r) ^ ((n : ℝ) / 2) * (r / D) ^ ((n : ℝ) / 2)) by ring,
              ← Real.mul_rpow (by positivity) (by positivity),
              show D / r * (r / D) = 1 by field_simp [hr.ne', hD.ne'], Real.one_rpow]
            dsimp only [d]; field_simp [hn_pos.ne']
        linarith
/-- Unconditional pointwise `L∞` bound for any `Ltilde`-Lipschitz `err` with `l2UnifNorm ≤ εN`. -/
theorem abs_le_max_of_lipschitz_l2UnifNorm_le (hLtilde : 0 ≤ Ltilde)
    (herr_lip : ∀ x ∈ K, ∀ y ∈ K, |err x - err y| ≤ Ltilde * ‖x - y‖) (hεN : 0 < εN)
    (herr_l2 : l2UnifNorm K err ≤ εN) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    |err x| ≤ max (supNormGeomFactor n (centroidInradius K) (Metric.diam K) *
      (Ltilde ^ n * εN ^ 2) ^ (1 / (n + 2 : ℝ))) (((n + 2 : ℝ) / 2) *
      (Metric.diam K / centroidInradius K) ^ ((n : ℝ) / 2) * εN) := by
  simpa only [add_zero] using (lip_osc_l2UnifNorm_bounds hn hK_conv hK_comp hvol hK_sub hρ hρD
    hLtilde (M_osc := 0) (memLp_of_continuousOn hK_comp (continuousOn_of_abs_sub_le hLtilde
      herr_lip)).integrable_sq (fun u hu v hv ↦ by simpa using herr_lip u hu v hv) hεN
    herr_l2 hx).1
/-- Small-`εN` pointwise `L∞` bound for any `Ltilde`-Lipschitz function `err` on `K`. -/
theorem abs_le_of_lipschitz_l2UnifNorm_le_of_eps_le (hLtilde : 0 ≤ Ltilde)
    (herr_lip : ∀ x ∈ K, ∀ y ∈ K, |err x - err y| ≤ Ltilde * ‖x - y‖) (hεN : 0 < εN)
    (heps : εN ≤ (2 / (n : ℝ)) * Ltilde * centroidInradius K *
      (centroidInradius K / Metric.diam K) ^ ((n : ℝ) / 2)) (herr_l2 : l2UnifNorm K err ≤ εN)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) : |err x| ≤ supNormGeomFactor n
      (centroidInradius K) (Metric.diam K) * (Ltilde ^ n * εN ^ 2) ^ (1 / (n + 2 : ℝ)) := by
  simpa only [add_zero] using (lip_osc_l2UnifNorm_bounds hn hK_conv hK_comp hvol hK_sub hρ hρD
    hLtilde (M_osc := 0) (memLp_of_continuousOn hK_comp (continuousOn_of_abs_sub_le hLtilde
      herr_lip)).integrable_sq (fun u hu v hv ↦ by simpa using herr_lip u hu v hv) hεN
    herr_l2 hx).2 heps
section TargetLip
variable (hL : 0 ≤ L) (hf : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ L * ‖x - y‖) (hεN : 0 < εN)
include hL hf hεN
/-- Pointwise unconditional `L∞` bound for `L`-Lipschitz `f` and `Lhat`-Lipschitz `fHat`. -/
theorem abs_affineShift_sub_le_of_lipschitz (hLhat : 0 ≤ Lhat)
    (hfHat : ∀ x ∈ K, ∀ y ∈ K, |fHat x - fHat y| ≤ Lhat * ‖x - y‖)
    (herr : l2UnifNorm K (fun x ↦ affineShift f a b x - fHat x) ≤ εN)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) : |affineShift f a b x - fHat x| ≤
      max (supNormGeomFactor n (centroidInradius K) (Metric.diam K) *
        ((L + ‖a‖ + Lhat) ^ n * εN ^ 2) ^ (1 / (n + 2 : ℝ)))
      (((n + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^ ((n : ℝ) / 2) * εN) :=
  abs_le_max_of_lipschitz_l2UnifNorm_le hn hK_conv hK_comp hvol hK_sub hρ hρD (by positivity)
    (abs_affineShift_sub_fHat_lip hf hfHat) hεN herr hx
/-- Unconditional `L∞(K)` supremum bound for `L`-Lipschitz `f` and `Lhat`-Lipschitz `fHat`. -/
theorem sSup_abs_affineShift_sub_le_of_lipschitz (hLhat : 0 ≤ Lhat)
    (hfHat : ∀ x ∈ K, ∀ y ∈ K, |fHat x - fHat y| ≤ Lhat * ‖x - y‖)
    (herr : l2UnifNorm K (fun x ↦ affineShift f a b x - fHat x) ≤ εN) :
    sSup ((fun x ↦ |affineShift f a b x - fHat x|) '' K) ≤ max (supNormGeomFactor n
      (centroidInradius K) (Metric.diam K) * ((L + ‖a‖ + Lhat) ^ n * εN ^ 2) ^ (1 / (n + 2 : ℝ)))
      (((n + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^ ((n : ℝ) / 2) * εN) :=
  sSup_abs_image_le hvol fun _ hx ↦ abs_affineShift_sub_le_of_lipschitz hn hK_conv hK_comp hvol
    hK_sub hρ hρD hL hf hεN hLhat hfHat herr hx
/-- Small-`εN` `L∞(K)` supremum bound for `L`-Lipschitz `f` and `Lhat`-Lipschitz `fHat`. -/
theorem sSup_abs_affineShift_sub_le_of_lipschitz_of_eps_le (hLhat : 0 ≤ Lhat)
    (hfHat : ∀ x ∈ K, ∀ y ∈ K, |fHat x - fHat y| ≤ Lhat * ‖x - y‖)
    (heps : εN ≤ (2 / (n : ℝ)) * (L + ‖a‖ + Lhat) * centroidInradius K *
      (centroidInradius K / Metric.diam K) ^ ((n : ℝ) / 2))
    (herr : l2UnifNorm K (fun x ↦ affineShift f a b x - fHat x) ≤ εN) :
    sSup ((fun x ↦ |affineShift f a b x - fHat x|) '' K) ≤
      supNormGeomFactor n (centroidInradius K) (Metric.diam K) *
        ((L + ‖a‖ + Lhat) ^ n * εN ^ 2) ^ (1 / (n + 2 : ℝ)) :=
  sSup_abs_image_le hvol fun _ hx ↦ abs_le_of_lipschitz_l2UnifNorm_le_of_eps_le hn hK_conv hK_comp
    hvol hK_sub hρ hρD (by positivity) (abs_affineShift_sub_fHat_lip hf hfHat) hεN heps herr hx
/-- Taylor-shift specialization (`a = gradient f 0`, `b = f 0`) for `f` differentiable at `0`. -/
theorem sSup_abs_taylorShift_sub_le_of_lipschitz (h0 : 0 ∈ K) (hf0 : DifferentiableAt ℝ f 0)
    (hLhat : 0 ≤ Lhat) (hfHat : ∀ x ∈ K, ∀ y ∈ K, |fHat x - fHat y| ≤ Lhat * ‖x - y‖)
    (herr : l2UnifNorm K (fun x ↦ affineShift f (gradient f 0) (f 0) x - fHat x) ≤ εN) :
    HasGradientAt (affineShift f (gradient f 0) (f 0)) 0 0 ∧
      |fHat 0| ≤ sSup ((fun x ↦ |affineShift f (gradient f 0) (f 0) x - fHat x|) '' K) ∧
      sSup ((fun x ↦ |affineShift f (gradient f 0) (f 0) x - fHat x|) '' K) ≤
        max (supNormGeomFactor n (centroidInradius K) (Metric.diam K) *
          ((L + ‖gradient f 0‖ + Lhat) ^ n * εN ^ 2) ^ (1 / (n + 2 : ℝ)))
        (((n + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^ ((n : ℝ) / 2) * εN) := by
  have hpt := fun x (hx : x ∈ K) ↦ abs_affineShift_sub_le_of_lipschitz hn hK_conv hK_comp hvol
    hK_sub hρ hρD hL hf hεN hLhat hfHat herr hx
  refine ⟨?_, le_csSup ⟨_, fun _ ⟨x, hx, hEq⟩ ↦ hEq.symm.trans_le (hpt x hx)⟩
    ⟨0, h0, by simp [affineShift_apply]⟩, sSup_abs_image_le hvol hpt⟩
  rw [hasGradientAt_iff_hasFDerivAt, map_zero, affineShift_def]
  let L0 := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f 0)
  have hlin : HasFDerivAt (fun x ↦ ⟪gradient f 0, x⟫_ℝ) L0 0 :=
    (show ⇑L0 = fun x ↦ ⟪gradient f 0, x⟫_ℝ from funext fun _ ↦
      InnerProductSpace.toDual_apply_apply) ▸ L0.hasFDerivAt
  have hsub := (hf0.hasGradientAt.hasFDerivAt.sub hlin).sub (hasFDerivAt_const (f 0) 0)
  dsimp only [L0] at hsub; simp only [sub_self] at hsub; exact hsub
section BoundedOsc
variable (hfHat_meas : AEStronglyMeasurable fHat (uniformProb K))
include hfHat_meas
private theorem boundedOsc_err_bounds (hfHat_osc : ∀ x ∈ K, ∀ y ∈ K, |fHat x - fHat y| ≤ Dhat)
    (herr : l2UnifNorm K (fun x ↦ affineShift f a b x - fHat x) ≤ εN)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) : (|affineShift f a b x - fHat x| ≤
      max (conicBranch K (L + ‖a‖) εN) (globalBranch K εN) + Dhat) ∧
    (εN ≤ conicThresh K (L + ‖a‖) →
      |affineShift f a b x - fHat x| ≤ conicBranch K (L + ‖a‖) εN + Dhat) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_volume_pos hvol
  have hmem_aff : MemLp (affineShift f a b) 2 (uniformProb K) := memLp_of_continuousOn hK_comp
    (continuousOn_of_abs_sub_le (by positivity) fun u hu v hv ↦ abs_affineShift_sub_le
      (hf u hu v hv))
  have hmem_hat := memLp_uniformProb_of_abs_le (C := Dhat + |fHat x₀|)
    hK_comp.isClosed.measurableSet hfHat_meas fun u hu ↦ by
      linarith [hfHat_osc u hu x₀ hx₀, abs_sub_abs_le_abs_sub (fHat u) (fHat x₀)]
  refine lip_osc_l2UnifNorm_bounds hn hK_conv hK_comp hvol hK_sub hρ hρD (by positivity)
    (hmem_aff.sub hmem_hat).integrable_sq (fun u hu v hv ↦ ?_) hεN herr hx
  dsimp only [Pi.sub_apply]; rw [show (affineShift f a b u - fHat u) -
    (affineShift f a b v - fHat v) = (affineShift f a b u - affineShift f a b v) -
    (fHat u - fHat v) by ring]; exact (abs_sub _ _).trans
    (add_le_add (abs_affineShift_sub_le (hf u hu v hv)) (hfHat_osc u hu v hv))
/-- Pointwise unconditional `L∞` bound for `L`-Lipschitz `f` and `Dhat`-oscillation `fHat`. -/
theorem abs_affineShift_sub_le_of_boundedOsc
    (hfHat_osc : ∀ x ∈ K, ∀ y ∈ K, |fHat x - fHat y| ≤ Dhat)
    (herr : l2UnifNorm K (fun x ↦ affineShift f a b x - fHat x) ≤ εN)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) : |affineShift f a b x - fHat x| ≤ max
      (supNormGeomFactor n (centroidInradius K) (Metric.diam K) * ((L + ‖a‖) ^ n * εN ^ 2) ^
        (1 / (n + 2 : ℝ))) (((n + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^
        ((n : ℝ) / 2) * εN) + Dhat := (boundedOsc_err_bounds hn hK_conv hK_comp hvol hK_sub hρ hρD
  hL hf hεN hfHat_meas hfHat_osc herr hx).1
/-- Unconditional `L∞(K)` supremum bound for `L`-Lipschitz `f` and `Dhat`-oscillation `fHat`. -/
theorem sSup_abs_affineShift_sub_le_of_boundedOsc
    (hfHat_osc : ∀ x ∈ K, ∀ y ∈ K, |fHat x - fHat y| ≤ Dhat)
    (herr : l2UnifNorm K (fun x ↦ affineShift f a b x - fHat x) ≤ εN) :
    sSup ((fun x ↦ |affineShift f a b x - fHat x|) '' K) ≤ max (supNormGeomFactor n
      (centroidInradius K) (Metric.diam K) * ((L + ‖a‖) ^ n * εN ^ 2) ^ (1 / (n + 2 : ℝ)))
      (((n + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^ ((n : ℝ) / 2) * εN) + Dhat :=
  sSup_abs_image_le hvol fun _ hx ↦ abs_affineShift_sub_le_of_boundedOsc hn hK_conv hK_comp hvol
    hK_sub hρ hρD hL hf hεN hfHat_meas hfHat_osc herr hx
/-- Small-`εN` `L∞(K)` supremum bound for `L`-Lipschitz `f` and `Dhat`-oscillation `fHat`. -/
theorem sSup_abs_affineShift_sub_le_of_boundedOsc_of_eps_le
    (hfHat_osc : ∀ x ∈ K, ∀ y ∈ K, |fHat x - fHat y| ≤ Dhat)
    (heps : εN ≤ (2 / (n : ℝ)) * (L + ‖a‖) * centroidInradius K *
      (centroidInradius K / Metric.diam K) ^ ((n : ℝ) / 2))
    (herr : l2UnifNorm K (fun x ↦ affineShift f a b x - fHat x) ≤ εN) :
    sSup ((fun x ↦ |affineShift f a b x - fHat x|) '' K) ≤
      supNormGeomFactor n (centroidInradius K) (Metric.diam K) *
        ((L + ‖a‖) ^ n * εN ^ 2) ^ (1 / (n + 2 : ℝ)) + Dhat :=
  sSup_abs_image_le hvol fun _ hx ↦ (boundedOsc_err_bounds hn hK_conv hK_comp hvol hK_sub hρ hρD
    hL hf hεN hfHat_meas hfHat_osc herr hx).2 heps
/-- Unconditional `L∞(K)` supremum bound for `L`-Lipschitz `f` and `|fHat x| ≤ Dhat` on `K`. -/
theorem sSup_abs_affineShift_sub_le_of_abs_le (hfHat_bd : ∀ x ∈ K, |fHat x| ≤ Dhat)
    (herr : l2UnifNorm K (fun x ↦ affineShift f a b x - fHat x) ≤ εN) :
    sSup ((fun x ↦ |affineShift f a b x - fHat x|) '' K) ≤ max (supNormGeomFactor n
      (centroidInradius K) (Metric.diam K) * ((L + ‖a‖) ^ n * εN ^ 2) ^ (1 / (n + 2 : ℝ)))
      (((n + 2 : ℝ) / 2) * (Metric.diam K / centroidInradius K) ^ ((n : ℝ) / 2) * εN) +
      2 * Dhat :=
  sSup_abs_affineShift_sub_le_of_boundedOsc hn hK_conv hK_comp hvol hK_sub hρ hρD hL hf hεN
    hfHat_meas (fun x hx y hy ↦ by
      linarith [abs_sub (fHat x) (fHat y), hfHat_bd x hx, hfHat_bd y hy]) herr
/-- Small-`εN` `L∞(K)` supremum bound for `L`-Lipschitz `f` and `|fHat x| ≤ Dhat` on `K`. -/
theorem sSup_abs_affineShift_sub_le_of_abs_le_of_eps_le (hfHat_bd : ∀ x ∈ K, |fHat x| ≤ Dhat)
    (heps : εN ≤ (2 / (n : ℝ)) * (L + ‖a‖) * centroidInradius K *
      (centroidInradius K / Metric.diam K) ^ ((n : ℝ) / 2))
    (herr : l2UnifNorm K (fun x ↦ affineShift f a b x - fHat x) ≤ εN) :
    sSup ((fun x ↦ |affineShift f a b x - fHat x|) '' K) ≤
      supNormGeomFactor n (centroidInradius K) (Metric.diam K) *
        ((L + ‖a‖) ^ n * εN ^ 2) ^ (1 / (n + 2 : ℝ)) + 2 * Dhat :=
  sSup_abs_affineShift_sub_le_of_boundedOsc_of_eps_le hn hK_conv hK_comp hvol hK_sub hρ hρD hL hf
    hεN hfHat_meas (fun x hx y hy ↦ by
      linarith [abs_sub (fHat x) (fHat y), hfHat_bd x hx, hfHat_bd y hy]) heps herr
end BoundedOsc
end TargetLip
end DomainBounds
end SupNormBounds
section Counterexamples
private theorem closedBall_one_geom {R : ℝ} (hR : 0 < R) :
    let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R
    Metric.diam B = 2 * R ∧ centroidInradius B = R ∧
      supNormGeomFactor 1 (centroidInradius B) (Metric.diam B) < 2 * (8 * R) ^ (1 / 3 : ℝ) := by
  have := nontrivial_euclideanSpace_of_pos Nat.one_pos
  have hd := Metric.diam_closedBall_eq (0 : EuclideanSpace ℝ (Fin 1)) hR.le
  have hr := centroidInradius_closedBall_zero Nat.one_pos hR; refine ⟨hd, hr, ?_⟩
  rw [hr, hd, supNormGeomFactor_eq_div_conicRadiusFactor 1 hR (by positivity),
    show ((1 : ℕ) : ℝ) / ((1 : ℕ) + 2 : ℝ) = 1 / 3 by norm_num]
  have hcf : 1 / 4 < conicRadiusFactor R (2 * R) := by
    rw [conicRadiusFactor_def, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hsqrt := (Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hR] :
      R ^ 2 + (2 * R) ^ 2 < (3 * R) ^ 2)).trans_eq (Real.sqrt_sq (by positivity)); linarith
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity)
    ((div_lt_iff₀ (conicRadiusFactor_pos hR _)).mpr (by nlinarith)) (by norm_num)) zero_lt_two
/-- Without the small-`εN` threshold, the single-branch Lipschitz `L∞` formula can fail on `K`. -/
theorem exists_counterexample_extLinf_lipschitz_unconditional :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1))) (f fHat : EuclideanSpace ℝ (Fin 1) → ℝ)
      (a : EuclideanSpace ℝ (Fin 1)) (b : ℝ), Convex ℝ K ∧ IsCompact K ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ K ∧ 0 < volume K ∧ K ⊆ Metric.closedBall 0 (1 / 2) ∧
      (1 / 2 : ℝ) ≤ Metric.diam K ∧ DifferentiableAt ℝ f 0 ∧ a = gradient f 0 ∧ b = f 0 ∧
      (∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ (1 / 1000) * ‖x - y‖) ∧
      (∀ x ∈ K, ∀ y ∈ K, |fHat x - fHat y| ≤ (1 / 1000) * ‖x - y‖) ∧
      l2UnifNorm K (fun x ↦ affineShift f a b x - fHat x) ≤ 2 ∧ supNormGeomFactor 1
        (centroidInradius K) (Metric.diam K) * ((1 / 1000 + ‖a‖ + 1 / 1000) ^ 1 * (2 : ℝ) ^ 2) ^
        (1 / (1 + 2 : ℝ)) < sSup ((fun x ↦ |affineShift f a b x - fHat x|) '' K) := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2); let f :
    EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0; let w₀ : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 ![1 / 1000]; let γ₀ := paramVec w₀ 1
  let fHat : EuclideanSpace ℝ (Fin 1) → ℝ := baseApprox Real.relu ![1] ![γ₀]
  have h0K : (0 : EuclideanSpace ℝ (Fin 1)) ∈ K := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨hdiam, _, hgeom⟩ := closedBall_one_geom (R := 1 / 2) (by norm_num)
  have hgrad0 : gradient f 0 = 0 := (hasGradientAt_const 0 0).gradient
  have hw₀ : ‖w₀‖ = 1 / 1000 := by rw [EuclideanSpace.norm_eq]; simp [w₀]
  have hfHat_lip : ∀ x ∈ K, ∀ y ∈ K, |fHat x - fHat y| ≤ (1 / 1000) * ‖x - y‖ :=
      fun x hx y hy ↦ by
    simpa [fHat, baseApproxLipConst_def, γ₀, hw₀] using abs_baseApprox_sub_le_of_isLipschitzActOn
      (isLipschitzActOn_relu (feasibleInputSet {γ₀} K)) (θ := ![1]) (γ := ![γ₀])
      (fun i ↦ by fin_cases i; rfl) hx hy
  have herr_bd : ∀ x ∈ K, |affineShift f (gradient f 0) (f 0) x - fHat x| ≤ 2 := fun x hx ↦ by
    have hx_norm : ‖x‖ ≤ 1 / 2 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
    have hinner : |⟪w₀, x⟫_ℝ| ≤ (1 / 1000) * (1 / 2) := (abs_real_inner_le_norm w₀ x).trans
      (by rw [hw₀]; gcongr); have hu_le : |⟪w₀, x⟫_ℝ + 1| ≤ 2 :=
      (abs_add_le ⟪w₀, x⟫_ℝ 1).trans (by norm_num; linarith)
    have hrelu_le : |Real.relu (⟪w₀, x⟫_ℝ + 1)| ≤ 2 := by
      rw [relu_eq_ite]; split_ifs <;> [norm_num; linarith [abs_le.mp hu_le]]
    simpa [f, hgrad0, fHat, baseApprox_apply, γ₀, affineShift_apply] using hrelu_le
  have hmeas : Measurable (fun x ↦ affineShift f (gradient f 0) (f 0) x - fHat x) := by
    have h1 : Measurable (fun x ↦ affineShift f (gradient f 0) (f 0) x) := by
      simp only [affineShift_apply, f, hgrad0, inner_zero_left, sub_zero]
      exact measurable_const
    exact h1.sub (measurable_baseApprox measurable_relu ![1] ![γ₀])
  refine ⟨K, f, fHat, gradient f 0, f 0, convex_closedBall 0 _, isCompact_closedBall 0 _, h0K,
    Metric.measure_closedBall_pos volume 0 (by norm_num), subset_rfl, by linarith,
    differentiableAt_const 0, rfl, rfl, fun _ _ _ _ ↦ by simp [f], hfHat_lip,
    l2UnifNorm_le_of_abs_le measurableSet_closedBall (by norm_num) hmeas.aestronglyMeasurable
      herr_bd,
    lt_of_lt_of_le (b := 1) ?_ (le_csSup ⟨2, fun _ ⟨x, hx, hEq⟩ ↦
      hEq.symm.trans_le (herr_bd x hx)⟩ ⟨0, h0K, by
        simp [f, hgrad0, fHat, baseApprox_apply, γ₀, affineShift_apply, relu_eq_ite]; norm_num⟩)⟩
  rw [hgrad0, norm_zero, show ((1 : ℝ) / (1 + 2 : ℝ)) = 1 / 3 by norm_num,
    show ((1 / 1000 + 0 + 1 / 1000 : ℝ) ^ 1 * 2 ^ 2) = 1 / 125 by norm_num]
  have hmul := mul_lt_mul_of_pos_right hgeom (by positivity : 0 < (1 / 125 : ℝ) ^ (1 / 3 : ℝ))
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)] at hmul
  have hrpow : (8 * (1 / 2) * (1 / 125 : ℝ)) ^ (1 / 3 : ℝ) < 2 / 5 := (Real.rpow_lt_rpow
    (by norm_num) (by norm_num : 8 * (1 / 2) * (1 / 125 : ℝ) < (2 / 5) ^ 3)
      (by norm_num)).trans_eq (by
        rw [← Real.rpow_natCast (2 / 5 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num); linarith
/-- Multiplying `Dhat` by `supNormGeomFactor` fails on small-diameter sets even for small `εN`. -/
theorem exists_counterexample_extLinf_bounded_unamended :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1))) (f fHat : EuclideanSpace ℝ (Fin 1) → ℝ)
      (a : EuclideanSpace ℝ (Fin 1)) (b : ℝ), Convex ℝ K ∧ IsCompact K ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ K ∧ 0 < volume K ∧ K ⊆ Metric.closedBall 0 (1 / 1000) ∧
      (1 / 1000 : ℝ) ≤ Metric.diam K ∧ DifferentiableAt ℝ f 0 ∧ a = gradient f 0 ∧ b = f 0 ∧
      (∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ 1 * ‖x - y‖) ∧ AEStronglyMeasurable fHat (uniformProb K) ∧
      (∀ x, |fHat x| ≤ 1) ∧ (∀ x ∈ K, ∀ y ∈ K, |fHat x - fHat y| ≤ 1) ∧
      (1 / 1000 : ℝ) ≤ (2 / (1 : ℝ)) * (1 + ‖a‖) * centroidInradius K *
        (centroidInradius K / Metric.diam K) ^ ((1 : ℝ) / 2) ∧
      l2UnifNorm K (fun x ↦ affineShift f a b x - fHat x) ≤ 1 / 1000 ∧ supNormGeomFactor 1
        (centroidInradius K) (Metric.diam K) * (((1 + ‖a‖) ^ 1 * (1 / 1000 : ℝ) ^ 2) ^
        (1 / (1 + 2 : ℝ)) + 1) < sSup ((fun x ↦ |affineShift f a b x - fHat x|) '' K) := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 1000); let f :
    EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0; let w₀ := WithLp.toLp 2 (![1] : Fin 1 → ℝ)
  let fHat := baseApprox (scaledStep 1) ![-1, -1, 1]
    ![paramVec w₀ 0, paramVec (-w₀) 0, paramVec w₀ 1]
  have h0K : (0 : EuclideanSpace ℝ (Fin 1)) ∈ K := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨hdiam, hrad, hgeom⟩ := closedBall_one_geom (R := 1 / 1000) (by norm_num)
  have hgrad0 : gradient f 0 = 0 := (hasGradientAt_const 0 0).gradient
  have hfHat_eq : ∀ x, fHat x = -scaledStep 1 (x 0) - scaledStep 1 (-x 0) +
      scaledStep 1 (x 0 + 1) := fun x ↦ by
    simp only [fHat, baseApprox_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, inner_paramVec_augInput, inner_neg_left]
    simp [w₀, PiLp.inner_apply]; ring
  have hfHat_abs : ∀ x, |fHat x| ≤ 1 := fun x ↦ by
    rw [hfHat_eq x]; (repeat rw [scaledStep_def]); split_ifs <;> norm_num; linarith
  have hfHat_K : ∀ x ∈ K, fHat x = if x = 0 then 1 else 0 := fun x hx ↦ by
    have hx_norm : |x 0| ≤ 1 / 1000 := by simpa [K, Metric.mem_closedBall, dist_zero_right,
      EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hx
    rw [hfHat_eq x, scaledStep_of_pos (by linarith [abs_le.mp hx_norm] : 0 < x 0 + 1)]
    have hx0_iff : x = 0 ↔ x 0 = 0 := ⟨fun h ↦ by simp [h], fun h ↦ by ext i; fin_cases i; simpa⟩
    rcases lt_trichotomy (x 0) 0 with hlt | h0 | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hx0_iff.mp h) hlt.ne, scaledStep_of_nonpos hlt.le,
        scaledStep_of_pos (by linarith)]; ring
    · rw [hx0_iff.mpr h0]; simp [scaledStep_of_nonpos]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hx0_iff.mp h) hgt.ne', scaledStep_of_pos hgt,
        scaledStep_of_nonpos (by linarith)]; ring
  have hl2 : l2UnifNorm K (fun x ↦ affineShift f (gradient f 0) (f 0) x - fHat x) ≤ 1 / 1000 := by
    have hnull : (uniformProb K) (Kᶜ ∪ {0}) = 0 := by
      have h0 : volume (K ∩ (Kᶜ ∪ {0})) = 0 := measure_mono_null
        (fun _ ⟨hxK, hx⟩ ↦ hx.elim (absurd hxK) id) (measure_singleton 0)
      rw [uniformProb_def, ProbabilityTheory.cond_apply measurableSet_closedBall volume, h0,
        mul_zero]
    have hae : (fun x ↦ affineShift f (gradient f 0) (f 0) x - fHat x) =ᵐ[uniformProb K]
        fun _ ↦ 0 := ae_iff.mpr <| measure_mono_null (fun x hx ↦ (em (x ∈ K)).symm.imp id
      fun hxK ↦ Set.mem_singleton_iff.mpr <| by_contra fun hx0 ↦ hx <| by
        simp [f, hgrad0, affineShift_apply, hfHat_K x hxK, hx0]) hnull
    rw [l2UnifNorm_congr_ae hae, l2UnifNorm_const (Metric.measure_closedBall_pos volume 0
      (by norm_num)).ne' Metric.isBounded_closedBall.measure_lt_top.ne 0]; norm_num
  have heps : (1 / 1000 : ℝ) ≤ (2 / (1 : ℝ)) * (1 + ‖gradient f 0‖) * centroidInradius K *
      (centroidInradius K / Metric.diam K) ^ ((1 : ℝ) / 2) := by
    rw [hgrad0, norm_zero, hrad, hdiam, show (1 / 1000 : ℝ) / (2 * (1 / 1000) : ℝ) = 1 / 2 by
      norm_num]; linarith [Real.sqrt_eq_rpow (1 / 2) ▸ Real.le_sqrt_of_sq_le
      (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2)]
  refine ⟨K, f, fHat, gradient f 0, f 0, convex_closedBall 0 _, isCompact_closedBall 0 _, h0K,
    Metric.measure_closedBall_pos volume 0 (by norm_num), subset_rfl, by linarith,
    differentiableAt_const 0, rfl, rfl, fun _ _ _ _ ↦ by simp [f],
    (measurable_baseApprox (measurable_scaledStep 1) _ _).aestronglyMeasurable, hfHat_abs,
    fun x hx y hy ↦ by rw [hfHat_K x hx, hfHat_K y hy]; split_ifs <;> norm_num, heps, hl2,
    lt_of_lt_of_le (b := 1) ?_ (le_csSup ⟨1, fun _ ⟨x, _, hEq⟩ ↦ hEq.symm.trans_le
      (by simpa [f, hgrad0, affineShift_apply] using hfHat_abs x)⟩
      ⟨0, h0K, by simp [f, hgrad0, affineShift_apply, hfHat_K 0 h0K]⟩)⟩
  have hgeom2 : supNormGeomFactor 1 (centroidInradius K) (Metric.diam K) < 2 / 5 :=
    hgeom.trans_eq <| by rw [show (8 * (1 / 1000 : ℝ)) = (1 / 5) ^ 3 by norm_num,
      ← Real.rpow_natCast (1 / 5 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have hterm : (((1 + 0 : ℝ) ^ 1 * (1 / 1000 : ℝ) ^ 2) ^ (1 / (1 + 2 : ℝ))) + 1 = 101 / 100 := by
    rw [show ((1 + 0 : ℝ) ^ 1 * (1 / 1000 : ℝ) ^ 2) = (1 / 100 : ℝ) ^ 3 by norm_num, show
      (1 / (1 + 2 : ℝ)) = 1 / 3 by norm_num, ← Real.rpow_natCast (1 / 100 : ℝ) 3,
      ← Real.rpow_mul (by norm_num)]; norm_num
  rw [hgrad0, norm_zero, hterm]; nlinarith
end Counterexamples
end Papers.arxiv_2303_16251
