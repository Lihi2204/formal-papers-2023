module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.DiscreteCounter

/-!
# Certified Discrete $k = 14$ Barycentric Bounds and Example 16 at Exact $D_{14}$

This module builds on `DiscreteCounter.lean` and `NumericalBounds.lean` to certify the discrete
$k = 14$ barycentric spherical values and Example 16 evaluations at the exact discrete maximizer
$D_{14}$ from Marta Llorente, María Eugenia Mera, and Manuel Morán, *"On the Centred Hausdorff
Measure of the Sierpinski Gasket"* (`arXiv:2301.08298`):

1. **Exact $k = 14$ barycentric maximizer (`barySphericalPoint14`, `barySphericalRadius14`)**:
   $D_{14} = \sqrt{58343673} / 24576 \in [0.310803, 0.310804]$.
2. **Exact $\mu_{14}$ ball measures at $D_{14}$ and $D_{14} \pm 2^{-14}$**:
   $\mu_{14}(B(x_b, D_{14})) = 2612892 / 3^{14} \in [0.546290, 0.546291]$,
   $\mu_{14}(B(x_b, D_{14} - 2^{-14})) = 2612004 / 3^{14} \in [0.546105, 0.546106]$,
   $\mu_{14}(B(x_b, D_{14} + 2^{-14})) = 2613636 / 3^{14} \in [0.546446, 0.546447]$.
3. **Section 3 discrete $k = 14$ density bounds**:
   $1.160630 \le C_{\mathrm{sph}}^{14}(x_b) \le 1.160631$,
   $1.160235 \le \underline{C}_{\mathrm{sph}}^{14}(x_b, D_{14}) \le 1.160236$, and
   $1.161407 \le \overline{C}_{\mathrm{sph}}^{14}(x_b) \le 1.161408$.
4. **Example 16 at exact $D_{14}$**:
   $\mu^*(B(x_b, D_{14})) \in [0.546184, 0.546436]$,
   $C^s\lfloor_S(B(x_b, D_{14})) \le 0.549513$, and the conditional lower bound
   $1.003109 \le C^s(S) \implies 0.547803 \le C^s\lfloor_S(B(x_b, D_{14}))$.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Metric
open scoped ENNReal

section BarycentricSphericalK14

/-- Concrete $k = 14$ lattice vertex
$x_{14}^{\mathrm{sph}} = f_{w_{14}}(z_0) = \mathrm{triPt}(56/8192, 3011/8192) \in A_{14}$
attaining the discrete maximum $C_{\mathrm{sph}}^{14}(x_b)$. -/
@[expose]
noncomputable def barySphericalPoint14 : EuclideanSpace ℝ (Fin 2) :=
  wordMap sierpinskiSim [0, 2, 0, 2, 2, 2, 2, 1, 1, 1, 0, 2, 2] (sierpinskiVertex 0)

/-- Exact discrete maximizing radius $D_{14} = |x_{14}^{\mathrm{sph}} - x_b|$ for Eq. (33). -/
@[expose]
noncomputable def barySphericalRadius14 : ℝ :=
  dist barySphericalPoint14 sierpinskiBarycenter

lemma barySphericalPoint14_eq_triPt :
    barySphericalPoint14 = triPt (56 / 8192) (3011 / 8192) := by
  have hwc : wordCoord [0, 2, 0, 2, 2, 2, 2, 1, 1, 1, 0, 2, 2] = (56, 3011) := rfl
  have hlen : ([0, 2, 0, 2, 2, 2, 2, 1, 1, 1, 0, 2, 2] : Word (Fin 3)).length = 13 := rfl
  rw [barySphericalPoint14, ← triPt_zero_zero, wordMap_triPt, hwc, hlen]
  norm_num

theorem barySphericalPoint14_mem_approxSet :
    barySphericalPoint14 ∈ sierpinskiApproxSet 14 := by
  rw [barySphericalPoint14, sierpinskiApproxSet_eq_iUnion_wordMap (by norm_num : 1 ≤ 14),
    Set.mem_iUnion₂]
  refine ⟨[0, 2, 0, 2, 2, 2, 2, 1, 1, 1, 0, 2, 2], ?_, sierpinskiVertex 0, ⟨0, rfl⟩, rfl⟩
  rw [mem_sierpinskiWordsFinset_iff]
  rfl

theorem barySphericalRadius14_mem_candidates :
    barySphericalRadius14 ∈ discreteBarycentricSphericalCandidates 14 := by
  rw [discreteBarycentricSphericalCandidates_def, Finset.mem_image]
  exact ⟨barySphericalPoint14, Finset.mem_coe.mp barySphericalPoint14_mem_approxSet, rfl⟩

theorem barySphericalRadius14_sq :
    barySphericalRadius14 ^ 2 = (58343673 : ℝ) / 603979776 := by
  dsimp [barySphericalRadius14]
  rw [barySphericalPoint14_eq_triPt, sierpinskiBarycenter_eq_triPt, dist_sq_triPt]
  norm_num

theorem barySphericalRadius14_bounds :
    (310803 / 1000000 : ℝ) ≤ barySphericalRadius14 ∧
      barySphericalRadius14 ≤ (310804 / 1000000 : ℝ) := by
  have hsq : barySphericalRadius14 ^ 2 = (58343673 : ℝ) / 603979776 := barySphericalRadius14_sq
  have hd0 : 0 ≤ barySphericalRadius14 := dist_nonneg
  constructor
  · refine le_of_sq_le_sq ?_ hd0
    rw [hsq]; norm_num
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [hsq]; norm_num

private lemma approxTipCountSq_D14_val :
    approxTipCountSq 1 1 3 58343673 603979776 310804 1000000 11 0 2 4 = 435482 := rfl

private lemma approxTipCountSq_D14_sub_lo_val :
    approxTipCountSq 1 1 3 (3107423 * 3107423) (10000000 * 10000000)
      3107423 10000000 11 0 2 4 = 435334 := rfl

private lemma approxTipCountSq_D14_sub_hi_val :
    approxTipCountSq 1 1 3 (3107424 * 3107424) (10000000 * 10000000)
      3107424 10000000 11 0 2 4 = 435334 := rfl

private lemma approxTipCountSq_D14_add_lo_val :
    approxTipCountSq 1 1 3 (3108643 * 3108643) (10000000 * 10000000)
      3108643 10000000 11 0 2 4 = 435606 := rfl

private lemma approxTipCountSq_D14_add_hi_val :
    approxTipCountSq 1 1 3 (3108644 * 3108644) (10000000 * 10000000)
      3108644 10000000 11 0 2 4 = 435606 := rfl

/-- Exact $\mu_{14}$-measure of $B(x_b, D_{14})$ (Example 16):
$\mu_{14}(B(x_b, D_{14})) = 2612892 / 3^{14} \approx 0.5462908$. -/
theorem sierpinskiApproxMeasure_14_closedBall_D14 :
    sierpinskiApproxMeasure 14 (Metric.closedBall sierpinskiBarycenter barySphericalRadius14) =
      ENNReal.ofReal ((2612892 : ℝ) * (1 / 3 : ℝ) ^ 14) := by
  have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hr_lt : barySphericalRadius14 < 5 * Real.sqrt 3 / 24 := by
    linarith [barySphericalRadius14_bounds.2]
  rw [show (14 : ℕ) = 11 + 3 from rfl,
    sierpinskiApproxMeasure_closedBall_barycenter_eq_six_mul hr_lt]
  have hcnt := approxTipCountSq_eq_wordTipSum (cu := 1) (cv := 1) (cd := 3)
    (r := barySphericalRadius14) (rSqN := 58343673) (rSqD := 603979776)
    (rHiN := 310804) (rHiD := 1000000) (by decide) (by decide) (by decide)
    dist_nonneg (by norm_cast; exact barySphericalRadius14_sq)
    (by norm_cast; exact barySphericalRadius14_bounds.2) 11 [2, 0]
  have hwc : wordCoord [2, 0] = (0, 2) := rfl
  have hlen : ([2, 0] : Word (Fin 3)).length = 2 := rfl
  have hxb : sierpinskiBarycenter =
      triPt (((1 : ℕ) : ℝ) / (3 : ℕ)) (((1 : ℕ) : ℝ) / (3 : ℕ)) := by
    simpa using sierpinskiBarycenter_eq_triPt
  rw [hwc, hlen, ← hxb] at hcnt
  norm_num only at hcnt
  rw [approxTipCountSq_D14_val] at hcnt
  rw [← hcnt]
  norm_num

/-- Example 16 measure bounds at exact $D_{14}$:
$0.546290 \le \mu_{14}(B(x_b, D_{14})) \le 0.546291$. -/
theorem sierpinskiApproxMeasure_14_closedBall_D14_bounds :
    (546290 / 1000000 : ℝ) ≤
        (sierpinskiApproxMeasure 14
          (Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal ∧
      (sierpinskiApproxMeasure 14
        (Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal ≤
        (546291 / 1000000 : ℝ) := by
  rw [sierpinskiApproxMeasure_14_closedBall_D14, ENNReal.toReal_ofReal (by positivity)]
  constructor <;> norm_num

private lemma sierpinskiApproxMeasure_14_closedBall_rat_general {rn rd : ℕ} (hrd : 0 < rd)
    (hr_lt : (rn : ℝ) / rd < 5 * Real.sqrt 3 / 24) :
    sierpinskiApproxMeasure 14
        (Metric.closedBall sierpinskiBarycenter ((rn : ℝ) / rd)) =
      ENNReal.ofReal
        ((6 * approxTipCountSq 1 1 3 (rn * rn) (rd * rd) rn rd 11 0 2 4 : ℕ) *
          (1 / 3 : ℝ) ^ 14) := by
  rw [show (14 : ℕ) = 11 + 3 from rfl,
    sierpinskiApproxMeasure_closedBall_barycenter_eq_six_mul hr_lt]
  have hcnt := approxTipCountSq_eq_wordTipSum (cu := 1) (cv := 1) (cd := 3)
    (r := (rn : ℝ) / rd) (rSqN := rn * rn) (rSqD := rd * rd)
    (rHiN := rn) (rHiD := rd) (by decide) (by positivity) hrd (by positivity)
    (by push_cast; ring) (le_rfl) 11 [2, 0]
  have hwc : wordCoord [2, 0] = (0, 2) := rfl
  have hlen : ([2, 0] : Word (Fin 3)).length = 2 := rfl
  have h2sq : (2 : ℕ) ^ 2 = 4 := rfl
  have hxb : sierpinskiBarycenter =
      triPt (((1 : ℕ) : ℝ) / (3 : ℕ)) (((1 : ℕ) : ℝ) / (3 : ℕ)) := by
    simpa using sierpinskiBarycenter_eq_triPt
  rw [hwc, hlen, h2sq, ← hxb] at hcnt
  rw [← hcnt, show (11 + 3 : ℕ) = 14 from rfl]

/-- Exact $\mu_{14}$-measure of $B(x_b, D_{14} - 2^{-14})$ (Example 16):
$\mu_{14}(B(x_b, D_{14} - 2^{-14})) = 2612004 / 3^{14} \approx 0.5461051$. -/
theorem sierpinskiApproxMeasure_14_closedBall_D14_sub :
    sierpinskiApproxMeasure 14
        (Metric.closedBall sierpinskiBarycenter
          (barySphericalRadius14 - (1 / 2 : ℝ) ^ 14)) =
      ENNReal.ofReal ((2612004 : ℝ) * (1 / 3 : ℝ) ^ 14) := by
  have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hsq : barySphericalRadius14 ^ 2 = (58343673 : ℝ) / 603979776 := barySphericalRadius14_sq
  have hlo : (3107423 : ℝ) / 10000000 ≤ barySphericalRadius14 - (1 / 2 : ℝ) ^ 14 := by
    have hD_ge : (3107423 : ℝ) / 10000000 + (1 / 2 : ℝ) ^ 14 ≤ barySphericalRadius14 :=
      le_of_sq_le_sq (by rw [hsq]; norm_num) dist_nonneg
    linarith
  have hhi : barySphericalRadius14 - (1 / 2 : ℝ) ^ 14 ≤ (3107424 : ℝ) / 10000000 := by
    have hD_le : barySphericalRadius14 ≤ (3107424 : ℝ) / 10000000 + (1 / 2 : ℝ) ^ 14 :=
      le_of_sq_le_sq (by rw [hsq]; norm_num) (by positivity)
    linarith
  have hm_lo := sierpinskiApproxMeasure_14_closedBall_rat_general (rn := 3107423) (rd := 10000000)
    (by decide) (by push_cast; linarith)
  have hm_hi := sierpinskiApproxMeasure_14_closedBall_rat_general (rn := 3107424) (rd := 10000000)
    (by decide) (by push_cast; linarith)
  rw [approxTipCountSq_D14_sub_lo_val] at hm_lo
  rw [approxTipCountSq_D14_sub_hi_val] at hm_hi
  have hca_lo : ((3107423 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ) = (3107423 / 10000000 : ℝ) := by norm_num
  have hca_hi : ((3107424 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ) = (3107424 / 10000000 : ℝ) := by norm_num
  rw [hca_lo] at hm_lo
  rw [hca_hi] at hm_hi
  have hle1 : sierpinskiApproxMeasure 14
      (Metric.closedBall sierpinskiBarycenter (3107423 / 10000000)) ≤
      sierpinskiApproxMeasure 14
        (Metric.closedBall sierpinskiBarycenter
          (barySphericalRadius14 - (1 / 2 : ℝ) ^ 14)) :=
    measure_mono (Metric.closedBall_subset_closedBall hlo)
  have hle2 : sierpinskiApproxMeasure 14
      (Metric.closedBall sierpinskiBarycenter
        (barySphericalRadius14 - (1 / 2 : ℝ) ^ 14)) ≤
      sierpinskiApproxMeasure 14
        (Metric.closedBall sierpinskiBarycenter (3107424 / 10000000)) :=
    measure_mono (Metric.closedBall_subset_closedBall hhi)
  rw [hm_lo] at hle1
  rw [hm_hi] at hle2
  have heq : ((6 * 435334 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 14 = (2612004 : ℝ) * (1 / 3 : ℝ) ^ 14 := by
    norm_num
  rw [heq] at hle1 hle2
  exact le_antisymm hle2 hle1

/-- Example 16 bounds on $\mu_{14}(B(x_b, D_{14} - 2^{-14}))$:
$0.546105 \le \mu_{14}(B(x_b, D_{14} - 2^{-14})) \le 0.546106$. -/
theorem sierpinskiApproxMeasure_14_closedBall_D14_sub_bounds :
    (546105 / 1000000 : ℝ) ≤
        (sierpinskiApproxMeasure 14
          (Metric.closedBall sierpinskiBarycenter
            (barySphericalRadius14 - (1 / 2 : ℝ) ^ 14))).toReal ∧
      (sierpinskiApproxMeasure 14
        (Metric.closedBall sierpinskiBarycenter
          (barySphericalRadius14 - (1 / 2 : ℝ) ^ 14))).toReal ≤
        (546106 / 1000000 : ℝ) := by
  rw [sierpinskiApproxMeasure_14_closedBall_D14_sub, ENNReal.toReal_ofReal (by positivity)]
  constructor <;> norm_num

/-- Exact $\mu_{14}$-measure of $B(x_b, D_{14} + 2^{-14})$ (Example 16):
$\mu_{14}(B(x_b, D_{14} + 2^{-14})) = 2613636 / 3^{14} \approx 0.5464464$. -/
theorem sierpinskiApproxMeasure_14_closedBall_D14_add :
    sierpinskiApproxMeasure 14
        (Metric.closedBall sierpinskiBarycenter
          (barySphericalRadius14 + (1 / 2 : ℝ) ^ 14)) =
      ENNReal.ofReal ((2613636 : ℝ) * (1 / 3 : ℝ) ^ 14) := by
  have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hsq : barySphericalRadius14 ^ 2 = (58343673 : ℝ) / 603979776 := barySphericalRadius14_sq
  have hlo : (3108643 : ℝ) / 10000000 ≤ barySphericalRadius14 + (1 / 2 : ℝ) ^ 14 := by
    have hD_ge : (3108643 : ℝ) / 10000000 - (1 / 2 : ℝ) ^ 14 ≤ barySphericalRadius14 :=
      le_of_sq_le_sq (by rw [hsq]; norm_num) dist_nonneg
    linarith
  have hhi : barySphericalRadius14 + (1 / 2 : ℝ) ^ 14 ≤ (3108644 : ℝ) / 10000000 := by
    have hD_le : barySphericalRadius14 ≤ (3108644 : ℝ) / 10000000 - (1 / 2 : ℝ) ^ 14 :=
      le_of_sq_le_sq (by rw [hsq]; norm_num) (by positivity)
    linarith
  have hm_lo := sierpinskiApproxMeasure_14_closedBall_rat_general (rn := 3108643) (rd := 10000000)
    (by decide) (by push_cast; linarith)
  have hm_hi := sierpinskiApproxMeasure_14_closedBall_rat_general (rn := 3108644) (rd := 10000000)
    (by decide) (by push_cast; linarith)
  rw [approxTipCountSq_D14_add_lo_val] at hm_lo
  rw [approxTipCountSq_D14_add_hi_val] at hm_hi
  have hca_lo : ((3108643 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ) = (3108643 / 10000000 : ℝ) := by norm_num
  have hca_hi : ((3108644 : ℕ) : ℝ) / ((10000000 : ℕ) : ℝ) = (3108644 / 10000000 : ℝ) := by norm_num
  rw [hca_lo] at hm_lo
  rw [hca_hi] at hm_hi
  have hle1 : sierpinskiApproxMeasure 14
      (Metric.closedBall sierpinskiBarycenter (3108643 / 10000000)) ≤
      sierpinskiApproxMeasure 14
        (Metric.closedBall sierpinskiBarycenter
          (barySphericalRadius14 + (1 / 2 : ℝ) ^ 14)) :=
    measure_mono (Metric.closedBall_subset_closedBall hlo)
  have hle2 : sierpinskiApproxMeasure 14
      (Metric.closedBall sierpinskiBarycenter
        (barySphericalRadius14 + (1 / 2 : ℝ) ^ 14)) ≤
      sierpinskiApproxMeasure 14
        (Metric.closedBall sierpinskiBarycenter (3108644 / 10000000)) :=
    measure_mono (Metric.closedBall_subset_closedBall hhi)
  rw [hm_lo] at hle1
  rw [hm_hi] at hle2
  have heq : ((6 * 435606 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 14 = (2613636 : ℝ) * (1 / 3 : ℝ) ^ 14 := by
    norm_num
  rw [heq] at hle1 hle2
  exact le_antisymm hle2 hle1

/-- Example 16 bounds on $\mu_{14}(B(x_b, D_{14} + 2^{-14}))$:
$0.546446 \le \mu_{14}(B(x_b, D_{14} + 2^{-14})) \le 0.546447$. -/
theorem sierpinskiApproxMeasure_14_closedBall_D14_add_bounds :
    (546446 / 1000000 : ℝ) ≤
        (sierpinskiApproxMeasure 14
          (Metric.closedBall sierpinskiBarycenter
            (barySphericalRadius14 + (1 / 2 : ℝ) ^ 14))).toReal ∧
      (sierpinskiApproxMeasure 14
        (Metric.closedBall sierpinskiBarycenter
          (barySphericalRadius14 + (1 / 2 : ℝ) ^ 14))).toReal ≤
        (546447 / 1000000 : ℝ) := by
  rw [sierpinskiApproxMeasure_14_closedBall_D14_add, ENNReal.toReal_ofReal (by positivity)]
  constructor <;> norm_num

/-- Lower bound on the discrete $k = 14$ density at $D_{14}$:
$1.160630 \le \theta_{\mu_{14}}^s(x_b, D_{14})$. -/
theorem barySphericalRadius14_density_ge :
    (1160630 / 1000000 : ℝ) ≤
      (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
        sierpinskiBarycenter barySphericalRadius14).toReal := by
  have hd_pos : 0 < barySphericalRadius14 := by linarith [barySphericalRadius14_bounds.1]
  have h2d_pos : 0 < 2 * barySphericalRadius14 := by positivity
  have h2d_lt : 2 * barySphericalRadius14 < 1 := by linarith [barySphericalRadius14_bounds.2]
  have hrpow_le : (2 * barySphericalRadius14) ^ sierpinskiDim ≤
      (2 * barySphericalRadius14) ^ (50508 / 31867 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge h2d_pos h2d_lt.le sierpinskiDim_gt_50508_31867.le
  have hsq : barySphericalRadius14 ^ 2 = (58343673 : ℝ) / 603979776 := barySphericalRadius14_sq
  have h2d_sq : (2 * barySphericalRadius14) ^ 2 = (58343673 : ℝ) / 150994944 := by
    rw [mul_pow, hsq]; norm_num
  have hrpow_rat : (2 * barySphericalRadius14) ^ (50508 / 31867 : ℝ) ≤
      ((1000000 / 1160630 : ℝ) * ((2612892 : ℝ) * (1 / 3 : ℝ) ^ 14)) := by
    have hpow : (2 * barySphericalRadius14) ^ (50508 : ℕ) ≤
        ((1000000 / 1160630 : ℝ) * ((2612892 : ℝ) * (1 / 3 : ℝ) ^ 14)) ^ (31867 : ℕ) := by
      have hev : (2 * barySphericalRadius14) ^ (50508 : ℕ) =
          ((2 * barySphericalRadius14) ^ 2) ^ (25254 : ℕ) := by
        rw [show (50508 : ℕ) = 2 * 25254 from rfl, pow_mul]
      have hnat : natPowAux 58343673 16 25254 *
          natPowAux (1160630 * 3 ^ 14) 16 31867 ≤
          natPowAux (1000000 * 2612892) 16 31867 *
          natPowAux 150994944 16 25254 := by decide
      rw [natPowAux_eq_pow _ 16 25254 (by decide), natPowAux_eq_pow _ 16 31867 (by decide),
        natPowAux_eq_pow _ 16 31867 (by decide), natPowAux_eq_pow _ 16 25254 (by decide)] at hnat
      have hR : (58343673 : ℝ) ^ 25254 * (1160630 * (3 : ℝ) ^ 14) ^ 31867 ≤
          (1000000 * 2612892 : ℝ) ^ 31867 * (150994944 : ℝ) ^ 25254 := by
        exact_mod_cast hnat
      have hrhs_eq : (1000000 / 1160630 : ℝ) * ((2612892 : ℝ) * (1 / 3 : ℝ) ^ 14) =
          (1000000 * 2612892 : ℝ) / (1160630 * (3 : ℝ) ^ 14) := by
        rw [one_div, inv_pow]; ring
      rw [hev, h2d_sq, hrhs_eq, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact rpow_le_rat_of_nat h2d_pos (by decide) (by positivity) hpow
  rw [closedBallDensity_def, ENNReal.toReal_div, ENNReal.ofReal_rpow_of_pos h2d_pos,
    ENNReal.toReal_ofReal (by positivity), sierpinskiApproxMeasure_14_closedBall_D14,
    ENNReal.toReal_ofReal (by positivity), le_div_iff₀ (Real.rpow_pos_of_pos h2d_pos _)]
  calc (1160630 / 1000000 : ℝ) * (2 * barySphericalRadius14) ^ sierpinskiDim
      ≤ (1160630 / 1000000 : ℝ) *
          ((1000000 / 1160630 : ℝ) * ((2612892 : ℝ) * (1 / 3 : ℝ) ^ 14)) := by
        gcongr; exact hrpow_le.trans hrpow_rat
    _ = (2612892 : ℝ) * (1 / 3 : ℝ) ^ 14 := by norm_num

/-- Lower bound on the discrete $k = 14$ barycentric spherical maximum density (Section 3):
$1.160630 \le C_{\mathrm{sph}}^{14}(x_b)$. -/
theorem discreteBarycentricSphericalMaxDensity_14_ge :
    (1160630 / 1000000 : ℝ) ≤ discreteBarycentricSphericalMaxDensity 14 := by
  have hne : (discreteBarycentricSphericalCandidates 14).Nonempty :=
    ⟨barySphericalRadius14, barySphericalRadius14_mem_candidates⟩
  have hle : (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
      sierpinskiBarycenter barySphericalRadius14).toReal ≤
      discreteBarycentricSphericalMaxDensity 14 := by
    rw [discreteBarycentricSphericalMaxDensity_def, dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.le_sup'
      (fun d ↦ (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
        sierpinskiBarycenter d).toReal)
      barySphericalRadius14_mem_candidates
  exact barySphericalRadius14_density_ge.trans hle

private lemma sierpinskiApproxMeasure_14_le_cylUpper_of_bary (hiN fuel : ℕ)
    (hfuel2 : 2 ≤ fuel) (hfuel14 : fuel ≤ 14) :
    (sierpinskiApproxMeasure 14
        (Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000))).toReal ≤
      ((if hiN ≤ 36084 then 6 * cylUpper 1 1 3 hiN 100000 (fuel - 2) 0 2 4
        else cylUpper 1 1 3 hiN 100000 fuel 0 0 1 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ fuel := by
  have hxb : sierpinskiBarycenter =
      triPt (((1 : ℕ) : ℝ) / (3 : ℕ)) (((1 : ℕ) : ℝ) / (3 : ℕ)) := by
    simpa using sierpinskiBarycenter_eq_triPt
  by_cases h36 : hiN ≤ 36084
  · simp only [h36, ↓reduceIte]
    have h36R : (hiN : ℝ) / 100000 < 5 * Real.sqrt 3 / 24 := by
      have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
      have hle : (hiN : ℝ) ≤ 36084 := by exact_mod_cast h36
      linarith
    rw [show (14 : ℕ) = 11 + 3 from rfl,
      sierpinskiApproxMeasure_closedBall_barycenter_eq_six_mul h36R,
      ENNReal.toReal_ofReal (by positivity)]
    have hle := wordTipSum_le_cylUpper (cu := 1) (cv := 1) (cd := 3) (rn := hiN) (rd := 100000)
      (by decide) (by decide) (fuel - 2) 11 (by omega) [2, 0]
    have hwc : wordCoord [2, 0] = (0, 2) := rfl
    have hlen : ([2, 0] : Word (Fin 3)).length = 2 := rfl
    rw [hwc, hlen, ← hxb] at hle
    have hfl : (1 / 3 : ℝ) ^ (11 + 3 : ℕ) = (1 / 3 : ℝ) ^ (11 + 1 : ℕ) * (1 / 3) ^ 2 := by ring
    have hfl2 : (1 / 3 : ℝ) ^ fuel = (1 / 3 : ℝ) ^ (fuel - 2) * (1 / 3) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    push_cast
    rw [hfl, hfl2]
    linarith
  · simp only [h36, ↓reduceIte]
    rw [show (14 : ℕ) = 13 + 1 from rfl,
      sierpinskiApproxMeasure_eq_wordTipSum 13 Metric.isClosed_closedBall.measurableSet,
      ENNReal.toReal_ofReal (by positivity)]
    have hle := wordTipSum_le_cylUpper (cu := 1) (cv := 1) (cd := 3) (rn := hiN) (rd := 100000)
      (by decide) (by decide) fuel 13 (by omega) []
    simp only [wordCoord_nil, List.length_nil, pow_zero, ← hxb] at hle
    exact hle

private def bary14CheckCylInterval (loN hiN fuel : ℕ) : Bool :=
  loN < hiN && 2 ≤ fuel && fuel ≤ 14 &&
  let D := 100000
  let cnt := if hiN ≤ 36084 then 6 * cylUpper 1 1 3 hiN D (fuel - 2) 0 2 4
    else cylUpper 1 1 3 hiN D fuel 0 0 1
  if 2 * loN < D then
    (cnt * 100000000) ^ 147 * D ^ 233 ≤ (116063000 * 3 ^ fuel) ^ 147 * (2 * loN) ^ 233
  else
    (cnt * 100000000) ^ 12 * D ^ 19 ≤ (116063000 * 3 ^ fuel) ^ 12 * (2 * loN) ^ 19

private def bary14CheckCylRange (cur target : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (target ≤ cur)
  | (hiN, fuel) :: rest =>
    if bary14CheckCylInterval cur hiN fuel then bary14CheckCylRange hiN target rest else false

private def bary14LoCert : List (ℕ × ℕ) :=
  [ (19244, 6), (22305, 6), (24784, 6), (26227, 6), (27305, 6), (27515, 6), (28663, 8),
    (29137, 8), (29415, 8), (29836, 10), (30078, 10), (30327, 14), (30494, 14), (30627, 14),
    (30725, 14), (30792, 14), (30840, 14), (30879, 14), (30910, 14), (30937, 14), (30950, 13) ]

private def bary14HiCert1 : List (ℕ × ℕ) :=
  [ (31206, 14), (31214, 14), (31224, 14), (31236, 14), (31252, 14), (31275, 14), (31316, 14),
    (31380, 14), (31465, 14), (31559, 14), (31679, 14), (31817, 14), (31996, 14), (32255, 14),
    (32536, 14), (32784, 10), (33056, 10), (33364, 10), (33726, 10), (34115, 10) ]

private def bary14HiCert2 : List (ℕ × ℕ) :=
  [ (34474, 8), (35240, 8), (35621, 6), (36084, 6), (36719, 8), (37158, 8), (37452, 8),
    (37747, 8), (38054, 8), (38439, 8), (38820, 8), (39309, 8), (39942, 8), (41328, 8),
    (42140, 6), (44533, 6), (50783, 6), (57736, 6) ]

private lemma bary14LoCert_valid : bary14CheckCylRange 14433 30950 bary14LoCert = true := rfl

private lemma bary14HiCert1_valid : bary14CheckCylRange 31200 34115 bary14HiCert1 = true := rfl

private lemma bary14HiCert2_valid : bary14CheckCylRange 34115 57736 bary14HiCert2 = true := rfl

private lemma bary14_closedBallDensity_le_of_rpow {boundN loN D cnt fuel : ℕ} {e : ℝ}
    (hlo_pos : 0 < loN) (hD_pos : 0 < D) {d : ℝ} (hd_lo : (loN : ℝ) / D ≤ d)
    (hμ_ub :
      (sierpinskiApproxMeasure 14 (Metric.closedBall sierpinskiBarycenter d)).toReal ≤
        (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel)
    (hr : (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel ≤
      ((boundN : ℝ) / 100000000 : ℝ) * (2 * ((loN : ℝ) / D)) ^ e)
    (hrpow : (2 * ((loN : ℝ) / D)) ^ e ≤ (2 * ((loN : ℝ) / D)) ^ sierpinskiDim) :
    (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim sierpinskiBarycenter d).toReal ≤
      ((boundN : ℝ) / 100000000 : ℝ) := by
  have := isProbabilityMeasure_sierpinskiApproxMeasure (by decide : 1 ≤ 14)
  have hlo_R : (0 : ℝ) < (loN : ℝ) / D := by positivity
  have hd_pos : 0 < d := lt_of_lt_of_le hlo_R hd_lo
  have h2d_pos : 0 < 2 * d := by positivity
  have h2lo_pos : 0 < 2 * ((loN : ℝ) / D) := by positivity
  have h2d_pow : (2 * ((loN : ℝ) / D)) ^ sierpinskiDim ≤ (2 * d) ^ sierpinskiDim :=
    Real.rpow_le_rpow h2lo_pos.le (by linarith) sierpinskiDim_pos.le
  rw [closedBallDensity_def, ENNReal.toReal_div,
    ENNReal.ofReal_rpow_of_pos h2d_pos, ENNReal.toReal_ofReal (by positivity),
    div_le_iff₀ (Real.rpow_pos_of_pos h2d_pos _)]
  calc (sierpinskiApproxMeasure 14 (Metric.closedBall sierpinskiBarycenter d)).toReal
      ≤ (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel := hμ_ub
    _ ≤ ((boundN : ℝ) / 100000000 : ℝ) * (2 * ((loN : ℝ) / D)) ^ e := hr
    _ ≤ ((boundN : ℝ) / 100000000 : ℝ) * (2 * d) ^ sierpinskiDim := by
        gcongr; exact hrpow.trans h2d_pow

private lemma bary14_mul_pow_le_of_ineq {boundN loN D cnt fuel p q : ℕ}
    (hlo_pos : 0 < loN) (hD_pos : 0 < D) (hq : 0 < q)
    (h_ineq : (cnt * 100000000) ^ q * D ^ p ≤ (boundN * 3 ^ fuel) ^ q * (2 * loN) ^ p) :
    (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel ≤
      ((boundN : ℝ) / 100000000 : ℝ) * (2 * ((loN : ℝ) / D)) ^ ((p : ℝ) / q) := by
  have h2lo_pos : 0 < 2 * ((loN : ℝ) / D) := by positivity
  have h_ineqR : ((cnt * 100000000 : ℝ)) ^ q * (D : ℝ) ^ p ≤
      (((boundN : ℝ) * (3 : ℝ) ^ fuel)) ^ q * ((2 * (loN : ℝ)) ^ p) := by
    exact_mod_cast h_ineq
  have hpow : ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) ^ q ≤
      (((boundN : ℝ) / 100000000 : ℝ) * (2 * ((loN : ℝ) / D)) ^ ((p : ℝ) / q)) ^ q := by
    have hpq : (((2 * ((loN : ℝ) / D)) ^ ((p : ℝ) / q)) ^ (q : ℕ)) =
        (2 * ((loN : ℝ) / D)) ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2lo_pos.le,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
    have h1 : (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel = (cnt : ℝ) / (3 : ℝ) ^ fuel := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [h1, div_pow, mul_pow, div_pow, hpq]
    have h2eq : (2 * ((loN : ℝ) / D)) ^ p = (2 * (loN : ℝ)) ^ p / (D : ℝ) ^ p := by
      rw [← mul_div_assoc, div_pow]
    rw [h2eq, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (cnt : ℝ) ^ q * ((100000000 : ℝ) ^ q * (D : ℝ) ^ p)
        = (cnt * 100000000 : ℝ) ^ q * (D : ℝ) ^ p := by rw [← mul_assoc, ← mul_pow]
      _ ≤ ((boundN : ℝ) * (3 : ℝ) ^ fuel) ^ q * (2 * (loN : ℝ)) ^ p := h_ineqR
      _ = (boundN : ℝ) ^ q * (2 * (loN : ℝ)) ^ p * ((3 : ℝ) ^ fuel) ^ q := by
          rw [mul_pow, mul_right_comm]
  exact le_of_pow_le_pow_left₀ hq.ne' (by positivity) hpow

private lemma bary14CheckCylInterval_sound {loN hiN fuel : ℕ} (hlo_pos : 0 < loN)
    (hchk : bary14CheckCylInterval loN hiN fuel = true) {d : ℝ}
    (hd_lo : (loN : ℝ) / 100000 ≤ d) (hd_hi : d ≤ (hiN : ℝ) / 100000) :
    (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim sierpinskiBarycenter d).toReal ≤
      (116063000 / 100000000 : ℝ) := by
  dsimp [bary14CheckCylInterval] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨_, hfuel2⟩, hfuel14⟩, h_ineq⟩
  let cnt : ℕ := if hiN ≤ 36084 then 6 * cylUpper 1 1 3 hiN 100000 (fuel - 2) 0 2 4
    else cylUpper 1 1 3 hiN 100000 fuel 0 0 1
  have := isProbabilityMeasure_sierpinskiApproxMeasure (by decide : 1 ≤ 14)
  have hμ_ub :
      (sierpinskiApproxMeasure 14 (Metric.closedBall sierpinskiBarycenter d)).toReal ≤
        (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel := by
    have hmono : sierpinskiApproxMeasure 14 (Metric.closedBall sierpinskiBarycenter d) ≤
        sierpinskiApproxMeasure 14
          (Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / 100000)) :=
      measure_mono (Metric.closedBall_subset_closedBall hd_hi)
    have hmonoR := ENNReal.toReal_mono (measure_ne_top _ _) hmono
    exact hmonoR.trans (sierpinskiApproxMeasure_14_le_cylUpper_of_bary hiN fuel hfuel2 hfuel14)
  have h2lo_pos : 0 < 2 * ((loN : ℝ) / 100000) := by positivity
  by_cases h2lo : 2 * loN < 100000
  · simp only [h2lo, ↓reduceIte, decide_eq_true_eq] at h_ineq
    have h2lo_lt : 2 * ((loN : ℝ) / 100000) < 1 := by
      have : (2 * loN : ℝ) < 100000 := by exact_mod_cast h2lo
      linarith
    exact bary14_closedBallDensity_le_of_rpow hlo_pos (by decide) hd_lo hμ_ub
      (bary14_mul_pow_le_of_ineq hlo_pos (by decide) (by decide) h_ineq)
      (Real.rpow_le_rpow_of_exponent_ge h2lo_pos h2lo_lt.le sierpinskiDim_rational_bounds.2.le)
  · simp only [h2lo, ↓reduceIte, decide_eq_true_eq] at h_ineq
    have h2lo_ge : 1 ≤ 2 * ((loN : ℝ) / 100000) := by
      have : (100000 : ℝ) ≤ 2 * loN := by exact_mod_cast Nat.le_of_not_lt h2lo
      linarith
    exact bary14_closedBallDensity_le_of_rpow hlo_pos (by decide) hd_lo hμ_ub
      (bary14_mul_pow_le_of_ineq hlo_pos (by decide) (by decide) h_ineq)
      (Real.rpow_le_rpow_of_exponent_le h2lo_ge sierpinskiDim_tight_bounds.1.le)

private lemma bary14CheckCylRange_sound (target : ℕ) :
    ∀ (xs : List (ℕ × ℕ)) (cur : ℕ), 1 ≤ cur → bary14CheckCylRange cur target xs = true →
      ∀ {d : ℝ}, (cur : ℝ) / 100000 ≤ d → d < (target : ℝ) / 100000 →
        (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
          sierpinskiBarycenter d).toReal ≤ (116063000 / 100000000 : ℝ)
  | [], cur, _, hchk, d, hd_lo, hd_hi => by
    dsimp [bary14CheckCylRange] at hchk
    have hge : (target : ℝ) ≤ cur := by exact_mod_cast of_decide_eq_true hchk
    linarith
  | (hiN, fuel) :: rest, cur, hcur, hchk, d, hd_lo, hd_hi => by
    dsimp [bary14CheckCylRange] at hchk
    split_ifs at hchk with hint
    by_cases hle : d ≤ (hiN : ℝ) / 100000
    · exact bary14CheckCylInterval_sound hcur hint hd_lo hle
    · have hlt_cur : cur < hiN := by
        dsimp [bary14CheckCylInterval] at hint
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hint
        exact hint.1.1.1
      exact bary14CheckCylRange_sound target rest hiN (by omega) hchk (le_of_not_ge hle) hd_hi

private def bary14CheckMidInterval (p q loN hiN : ℕ) : Bool :=
  loN < hiN && 2 * loN < 100000000 && hiN ≤ 32000000 && p < 4096 && q < 4096 &&
  let D := 100000000
  let cnt := 6 * approxTipCountSq 1 1 3 (hiN * hiN) (D * D) hiN D 11 0 2 4
  natPowAux (cnt * 100000000) 12 q * natPowAux D 12 p ≤
    natPowAux (116063000 * 3 ^ 14) 12 q * natPowAux (2 * loN) 12 p

private def bary14CheckMidRange (p q cur target : ℕ) : List ℕ → Bool
  | [] => decide (target ≤ cur)
  | hiN :: rest =>
    if bary14CheckMidInterval p q cur hiN then bary14CheckMidRange p q hiN target rest else false

private def bary14MidCert1a : List ℕ :=
  [ 30975943, 30997249, 31012928, 31024206, 31032713, 31038813, 31043698, 31047379,
    31050323, 31052687, 31055093, 31057082, 31058425, 31059865, 31060045 ]

private def bary14MidCert1b : List ℕ :=
  [ 31061225, 31062328, 31063422, 31064449, 31065485, 31066173, 31066904, 31067497,
    31067912, 31068142, 31068960, 31069677, 31070437, 31071077 ]

private def bary14MidCert1c : List ℕ :=
  [ 31071828, 31072489, 31073142, 31073511, 31073743, 31074271, 31074762, 31075113,
    31075853, 31076354, 31077100, 31077791, 31078000 ]

private def bary14MidCert2a : List ℕ :=
  [ 31078325, 31078862, 31079449, 31079855, 31080063, 31080130, 31080255, 31080265,
    31080334 ]

private def bary14MidCert2b : List ℕ :=
  [ 31080610, 31081070, 31081600, 31082453, 31083000 ]

private def bary14MidCert3a : List ℕ :=
  [ 31083671, 31084244, 31084735, 31085358, 31085833, 31086398, 31086650, 31086950,
    31087141, 31087772, 31088330, 31088769, 31089267, 31089852 ]

private def bary14MidCert3b : List ℕ :=
  [ 31090477, 31091287, 31091824, 31092438, 31093341, 31093650, 31094263, 31094939,
    31095682, 31096497, 31097436, 31098557, 31099314, 31100349, 31100586 ]

private def bary14MidCert3c : List ℕ :=
  [ 31101791, 31103185, 31104766, 31106021, 31107411, 31109097, 31110749, 31112670,
    31114782, 31117696, 31120140, 31122918, 31125546, 31126479 ]

private def bary14MidCert3d : List ℕ :=
  [ 31130051, 31133169, 31136474, 31140240, 31144166, 31148194, 31152555, 31157330,
    31163392, 31170307, 31178223, 31187582, 31198483, 31200000 ]

private lemma bary14MidCert1a_valid :
    bary14CheckMidRange 485 306 30950000 31060045 bary14MidCert1a = true := rfl

private lemma bary14MidCert1b_valid :
    bary14CheckMidRange 485 306 31060045 31071077 bary14MidCert1b = true := rfl

private lemma bary14MidCert1c_valid :
    bary14CheckMidRange 485 306 31071077 31078000 bary14MidCert1c = true := rfl

private lemma bary14MidCert2a_valid :
    bary14CheckMidRange 1539 971 31078000 31080334 bary14MidCert2a = true := rfl

private lemma bary14MidCert2b_valid :
    bary14CheckMidRange 1539 971 31080360 31083000 bary14MidCert2b = true := rfl

private lemma bary14MidCert3a_valid :
    bary14CheckMidRange 485 306 31083000 31089852 bary14MidCert3a = true := rfl

private lemma bary14MidCert3b_valid :
    bary14CheckMidRange 485 306 31089852 31100586 bary14MidCert3b = true := rfl

private lemma bary14MidCert3c_valid :
    bary14CheckMidRange 485 306 31100586 31126479 bary14MidCert3c = true := rfl

private lemma bary14MidCert3d_valid :
    bary14CheckMidRange 485 306 31126479 31200000 bary14MidCert3d = true := rfl

private lemma bary14_mid_sound_of_tip {boundN p q loN hiN D tipCnt k : ℕ}
    (hq : 0 < q) (hp_lt : p < 2 ^ k) (hq_lt : q < 2 ^ k) (hD_pos : 0 < D)
    (hs_ub : sierpinskiDim < (p : ℝ) / q) (hlo_pos : 0 < loN) (h2lo : 2 * loN < D)
    (hhi_lt : (hiN : ℝ) / D < 5 * Real.sqrt 3 / 24)
    (htip : approxTipCountSq 1 1 3 (hiN * hiN) (D * D) hiN D 11 0 2 4 = tipCnt)
    (h_ineq : natPowAux ((6 * tipCnt) * 100000000) k q * natPowAux D k p ≤
      natPowAux (boundN * 3 ^ 14) k q * natPowAux (2 * loN) k p)
    {d : ℝ} (hd_lo : (loN : ℝ) / D ≤ d) (hd_hi : d ≤ (hiN : ℝ) / D) :
    (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim sierpinskiBarycenter d).toReal ≤
      ((boundN : ℝ) / 100000000 : ℝ) := by
  have := isProbabilityMeasure_sierpinskiApproxMeasure (by decide : 1 ≤ 14)
  have hμ_ub :
      (sierpinskiApproxMeasure 14 (Metric.closedBall sierpinskiBarycenter d)).toReal ≤
        ((6 * tipCnt : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 14 := by
    have hmono : sierpinskiApproxMeasure 14 (Metric.closedBall sierpinskiBarycenter d) ≤
        sierpinskiApproxMeasure 14 (Metric.closedBall sierpinskiBarycenter ((hiN : ℝ) / D)) :=
      measure_mono (Metric.closedBall_subset_closedBall hd_hi)
    have hmonoR := ENNReal.toReal_mono (measure_ne_top _ _) hmono
    refine hmonoR.trans ?_
    rw [sierpinskiApproxMeasure_14_closedBall_rat_general hD_pos hhi_lt, htip,
      ENNReal.toReal_ofReal (by positivity)]
  rw [natPowAux_eq_pow _ k q hq_lt, natPowAux_eq_pow _ k p hp_lt,
    natPowAux_eq_pow _ k q hq_lt, natPowAux_eq_pow _ k p hp_lt] at h_ineq
  have h2lo_pos : 0 < 2 * ((loN : ℝ) / D) := by positivity
  have h2lo_lt : 2 * ((loN : ℝ) / D) < 1 := by
    have : (2 * loN : ℝ) < D := by exact_mod_cast h2lo
    rw [← mul_div_assoc, div_lt_one (by exact_mod_cast hD_pos)]
    exact this
  exact bary14_closedBallDensity_le_of_rpow hlo_pos hD_pos hd_lo hμ_ub
    (bary14_mul_pow_le_of_ineq hlo_pos hD_pos hq h_ineq)
    (Real.rpow_le_rpow_of_exponent_ge h2lo_pos h2lo_lt.le hs_ub.le)

private lemma bary14CheckMidInterval_sound {p q loN hiN : ℕ} (hq : 0 < q)
    (hs_ub : sierpinskiDim < (p : ℝ) / q) (hlo_pos : 0 < loN)
    (hchk : bary14CheckMidInterval p q loN hiN = true) {d : ℝ}
    (hd_lo : (loN : ℝ) / 100000000 ≤ d) (hd_hi : d ≤ (hiN : ℝ) / 100000000) :
    (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim sierpinskiBarycenter d).toReal ≤
      (116063000 / 100000000 : ℝ) := by
  dsimp [bary14CheckMidInterval] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, h2lo⟩, hhi32⟩, hp_lt⟩, hq_lt⟩, h_ineq⟩
  have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hhi_lt : (hiN : ℝ) / (100000000 : ℕ) < 5 * Real.sqrt 3 / 24 := by
    have hle : (hiN : ℝ) ≤ 32000000 := by exact_mod_cast hhi32
    norm_num; linarith
  exact bary14_mid_sound_of_tip hq hp_lt hq_lt (by decide) hs_ub hlo_pos h2lo hhi_lt rfl h_ineq
    (by simpa only [Nat.cast_ofNat] using hd_lo) (by simpa only [Nat.cast_ofNat] using hd_hi)

private lemma bary14CheckMidRange_sound (p q : ℕ) (hq : 0 < q)
    (hs_ub : sierpinskiDim < (p : ℝ) / q) (target : ℕ) :
    ∀ (xs : List ℕ) (cur : ℕ), 1 ≤ cur → bary14CheckMidRange p q cur target xs = true →
      ∀ {d : ℝ}, (cur : ℝ) / 100000000 ≤ d → d < (target : ℝ) / 100000000 →
        (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
          sierpinskiBarycenter d).toReal ≤ (116063000 / 100000000 : ℝ)
  | [], cur, _, hchk, d, hd_lo, hd_hi => by
    dsimp [bary14CheckMidRange] at hchk
    have hge : (target : ℝ) ≤ cur := by exact_mod_cast of_decide_eq_true hchk
    linarith
  | hiN :: rest, cur, hcur, hchk, d, hd_lo, hd_hi => by
    dsimp [bary14CheckMidRange] at hchk
    split_ifs at hchk with hint
    by_cases hle : d ≤ (hiN : ℝ) / 100000000
    · exact bary14CheckMidInterval_sound hq hs_ub hcur hint hd_lo hle
    · have hlt_cur : cur < hiN := by
        dsimp [bary14CheckMidInterval] at hint
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hint
        exact hint.1.1.1.1.1
      exact bary14CheckMidRange_sound p q hq hs_ub target rest hiN (by omega) hchk
        (le_of_not_ge hle) hd_hi

private lemma bary14CheckMid10_sound {boundN p q loN hiN tipCnt : ℕ} (hq : 0 < q)
    (hp_lt : p < 32768) (hq_lt : q < 32768)
    (hs_ub : sierpinskiDim < (p : ℝ) / q) (hlo_pos : 0 < loN)
    (h2lo : 2 * loN < 10000000000) (hhi32 : hiN ≤ 3200000000)
    (htip : approxTipCountSq 1 1 3 (hiN * hiN) (10000000000 * 10000000000)
      hiN 10000000000 11 0 2 4 = tipCnt)
    (h_ineq : natPowAux ((6 * tipCnt) * 100000000) 15 q * natPowAux 10000000000 15 p ≤
      natPowAux (boundN * 3 ^ 14) 15 q * natPowAux (2 * loN) 15 p)
    {d : ℝ} (hd_lo : (loN : ℝ) / 10000000000 ≤ d) (hd_hi : d ≤ (hiN : ℝ) / 10000000000) :
    (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim sierpinskiBarycenter d).toReal ≤
      ((boundN : ℝ) / 100000000 : ℝ) := by
  have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hhi_lt : (hiN : ℝ) / (10000000000 : ℕ) < 5 * Real.sqrt 3 / 24 := by
    have hle : (hiN : ℝ) ≤ 3200000000 := by exact_mod_cast hhi32
    norm_num; linarith
  exact bary14_mid_sound_of_tip hq hp_lt hq_lt (by decide) hs_ub hlo_pos h2lo hhi_lt htip h_ineq
    (by simpa only [Nat.cast_ofNat] using hd_lo) (by simpa only [Nat.cast_ofNat] using hd_hi)

private lemma bary14_gap1_tip :
    approxTipCountSq 1 1 3 (3108033454 * 3108033454) (10000000000 * 10000000000)
      3108033454 10000000000 11 0 2 4 = 435480 := rfl

private lemma bary14_gap2_tip :
    approxTipCountSq 1 1 3 (3108036000 * 3108036000) (10000000000 * 10000000000)
      3108036000 10000000000 11 0 2 4 = 435482 := rfl

private lemma bary14_gap1_ineq :
    natPowAux ((6 * 435480) * 100000000) 15 306 * natPowAux 10000000000 15 485 ≤
      natPowAux (116063000 * 3 ^ 14) 15 306 * natPowAux (2 * 3108033400) 15 485 := by decide

private lemma bary14_gap2_ineq :
    natPowAux ((6 * 435482) * 100000000) 15 15601 * natPowAux 10000000000 15 24727 ≤
      natPowAux (116063002 * 3 ^ 14) 15 15601 * natPowAux (2 * 3108033454) 15 24727 := by decide

private lemma bary14_density_le_116063000_of_outside {d : ℝ}
    (hd_Icc : d ∈ Set.Icc (Real.sqrt 3 / 12) (Real.sqrt 3 / 3))
    (h_out : d ≤ (3108033454 : ℝ) / 10000000000 ∨ (3108036000 : ℝ) / 10000000000 < d) :
    (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim sierpinskiBarycenter d).toReal ≤
      (116063000 / 100000000 : ℝ) := by
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hD_lo : ((14433 : ℕ) : ℝ) / 100000 ≤ d := by
    have := hd_Icc.1; norm_num; linarith
  have hD_hi : d < (57736 : ℝ) / 100000 := by
    have := hd_Icc.2; linarith
  by_cases h1 : d < (30950 : ℝ) / 100000
  · exact bary14CheckCylRange_sound 30950 bary14LoCert 14433 (by decide) bary14LoCert_valid
      hD_lo h1
  · by_cases h2 : d < (31200 : ℝ) / 100000
    · have hD_lo' : ((30950000 : ℕ) : ℝ) / 100000000 ≤ d := by
        have := le_of_not_gt h1; norm_num at this ⊢; linarith
      have hD_hi' : d < (31200000 : ℝ) / 100000000 := by norm_num at h2 ⊢; linarith
      by_cases ha : d < (31060045 : ℝ) / 100000000
      · exact bary14CheckMidRange_sound 485 306 (by decide) sierpinskiDim_lt_485_306 31060045
          bary14MidCert1a 30950000 (by decide) bary14MidCert1a_valid hD_lo' ha
      · by_cases hb : d < (31071077 : ℝ) / 100000000
        · exact bary14CheckMidRange_sound 485 306 (by decide) sierpinskiDim_lt_485_306 31071077
            bary14MidCert1b 31060045 (by decide) bary14MidCert1b_valid (le_of_not_gt ha) hb
        · by_cases hc : d < (31078000 : ℝ) / 100000000
          · exact bary14CheckMidRange_sound 485 306 (by decide) sierpinskiDim_lt_485_306 31078000
              bary14MidCert1c 31071077 (by decide) bary14MidCert1c_valid (le_of_not_gt hb) hc
          · by_cases hd1 : d < (31080334 : ℝ) / 100000000
            · exact bary14CheckMidRange_sound 1539 971 (by decide) sierpinskiDim_lt_1539_971
                31080334 bary14MidCert2a 31078000 (by decide) bary14MidCert2a_valid
                (le_of_not_gt hc) hd1
            · by_cases hgap1 : d ≤ (3108033454 : ℝ) / 10000000000
              · have hlo_g1 : ((3108033400 : ℕ) : ℝ) / 10000000000 ≤ d := by
                  have := le_of_not_gt hd1; norm_num at this ⊢; linarith
                simpa only [Nat.cast_ofNat] using
                  bary14CheckMid10_sound (boundN := 116063000) (by decide) (by decide) (by decide)
                    sierpinskiDim_lt_485_306 (by decide) (by decide) (by decide)
                    bary14_gap1_tip bary14_gap1_ineq hlo_g1 hgap1
              · have hgt_g2 : (3108036000 : ℝ) / 10000000000 < d :=
                  h_out.resolve_left hgap1
                by_cases hd2 : d < (31083000 : ℝ) / 100000000
                · have hlo_2b : ((31080360 : ℕ) : ℝ) / 100000000 ≤ d := by
                    norm_num at hgt_g2 ⊢; linarith
                  exact bary14CheckMidRange_sound 1539 971 (by decide) sierpinskiDim_lt_1539_971
                    31083000 bary14MidCert2b 31080360 (by decide) bary14MidCert2b_valid
                    hlo_2b hd2
                · by_cases he : d < (31089852 : ℝ) / 100000000
                  · exact bary14CheckMidRange_sound 485 306 (by decide) sierpinskiDim_lt_485_306
                      31089852 bary14MidCert3a 31083000 (by decide) bary14MidCert3a_valid
                      (le_of_not_gt hd2) he
                  · by_cases hf : d < (31100586 : ℝ) / 100000000
                    · exact bary14CheckMidRange_sound 485 306 (by decide)
                        sierpinskiDim_lt_485_306 31100586 bary14MidCert3b 31089852
                        (by decide) bary14MidCert3b_valid (le_of_not_gt he) hf
                    · by_cases hg : d < (31126479 : ℝ) / 100000000
                      · exact bary14CheckMidRange_sound 485 306 (by decide)
                          sierpinskiDim_lt_485_306 31126479 bary14MidCert3c 31100586
                          (by decide) bary14MidCert3c_valid (le_of_not_gt hf) hg
                      · exact bary14CheckMidRange_sound 485 306 (by decide)
                          sierpinskiDim_lt_485_306 31200000 bary14MidCert3d 31126479
                          (by decide) bary14MidCert3d_valid (le_of_not_gt hg) hD_hi'
    · by_cases hmid_hi : d < (34115 : ℝ) / 100000
      · exact bary14CheckCylRange_sound 34115 bary14HiCert1 31200 (by decide) bary14HiCert1_valid
          (le_of_not_gt h2) hmid_hi
      · exact bary14CheckCylRange_sound 57736 bary14HiCert2 34115 (by decide) bary14HiCert2_valid
          (le_of_not_gt hmid_hi) hD_hi

private lemma mem_sierpinskiApproxSet_triPt_local {m : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiApproxSet (m + 1)) :
    ∃ a b : ℕ, x = triPt ((a : ℝ) / (2 : ℝ) ^ m) ((b : ℝ) / (2 : ℝ) ^ m) := by
  rw [sierpinskiApproxSet_eq_iUnion_wordMap (by omega : 1 ≤ m + 1)] at hx
  rcases Set.mem_iUnion₂.mp hx with ⟨w, hw, _, ⟨j, rfl⟩, rfl⟩
  have hlen : w.length = m := mem_sierpinskiWordsFinset_iff.mp hw
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · refine ⟨(wordCoord w).1, (wordCoord w).2, ?_⟩
    rw [← triPt_zero_zero, wordMap_triPt, hlen]; simp
  · refine ⟨(wordCoord w).1 + 1, (wordCoord w).2, ?_⟩
    rw [← triPt_one_zero, wordMap_triPt, hlen]; simp
  · refine ⟨(wordCoord w).1, (wordCoord w).2 + 1, ?_⟩
    rw [← triPt_zero_one, wordMap_triPt, hlen]; simp

private lemma candidate14_sq_mul_eq_nat {d : ℝ}
    (hd : d ∈ discreteBarycentricSphericalCandidates 14) :
    ∃ q : ℕ, 603979776 * d ^ 2 = (q : ℝ) := by
  rw [discreteBarycentricSphericalCandidates_def, Finset.mem_image] at hd
  rcases hd with ⟨x, hx, rfl⟩
  have hxS : x ∈ sierpinskiApproxSet 14 := Finset.mem_coe.mp hx
  obtain ⟨a, b, rfl⟩ := mem_sierpinskiApproxSet_triPt_local hxS
  rw [sierpinskiBarycenter_eq_triPt, dist_sq_triPt]
  let du : ℤ := 3 * (a : ℤ) - 8192
  let dv : ℤ := 3 * (b : ℤ) - 8192
  have hnn : 0 ≤ du * du + du * dv + dv * dv := by
    nlinarith [sq_nonneg (2 * du + dv), sq_nonneg dv]
  refine ⟨(du * du + du * dv + dv * dv).toNat, ?_⟩
  have hcast : (((du * du + du * dv + dv * dv).toNat : ℕ) : ℝ) =
      ((du * du + du * dv + dv * dv : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  rw [hcast]
  dsimp [du, dv]
  push_cast
  norm_num
  ring

/-- Exact attainment of the discrete $k = 14$ barycentric spherical maximum density at
$D_{14} = \text{barySphericalRadius14}$ (Section 3):
$C_{\mathrm{sph}}^{14}(x_b) = \theta_{\mu_{14}}^s(x_b, D_{14})$. -/
theorem discreteBarycentricSphericalMaxDensity_14_eq :
    discreteBarycentricSphericalMaxDensity 14 =
      (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
        sierpinskiBarycenter barySphericalRadius14).toReal := by
  have hne : (discreteBarycentricSphericalCandidates 14).Nonempty :=
    ⟨barySphericalRadius14, barySphericalRadius14_mem_candidates⟩
  have hle : (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
      sierpinskiBarycenter barySphericalRadius14).toReal ≤
      discreteBarycentricSphericalMaxDensity 14 := by
    rw [discreteBarycentricSphericalMaxDensity_def, dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.le_sup'
      (fun d ↦ (closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
        sierpinskiBarycenter d).toReal)
      barySphericalRadius14_mem_candidates
  refine le_antisymm ?_ hle
  obtain ⟨D14, hD14_mem, hD14_val⟩ :=
    exists_discreteBarycentricSphericalMaximizer (k := 14) (by norm_num)
  rw [← hD14_val]
  have hIcc := discreteBarycentricSphericalCandidates_subset_Icc (k := 14) (by norm_num)
    D14 hD14_mem
  by_cases h_out : D14 ≤ (3108033454 : ℝ) / 10000000000 ∨
      (3108036000 : ℝ) / 10000000000 < D14
  · refine (bary14_density_le_116063000_of_outside hIcc h_out).trans ?_
    have := barySphericalRadius14_density_ge
    linarith
  · push Not at h_out
    have hD14_ge : barySphericalRadius14 ≤ D14 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨q, hq⟩ := candidate14_sq_mul_eq_nat hD14_mem
      have hD14_nonneg : 0 ≤ D14 := by linarith [h_out.1]
      have hsq_lt : D14 ^ 2 < barySphericalRadius14 ^ 2 := by
        nlinarith [barySphericalRadius14_bounds.1]
      have hq_lt : (q : ℝ) < 58343673 := by
        rw [← hq]
        have := barySphericalRadius14_sq
        nlinarith
      have hq_le : q ≤ 58343672 := by
        have : q < 58343673 := by exact_mod_cast hq_lt
        omega
      have hq_leR : (q : ℝ) ≤ 58343672 := by exact_mod_cast hq_le
      have hsq_le : D14 ^ 2 ≤ (58343672 : ℝ) / 603979776 := by linarith
      have h_contra : ((3108033454 : ℝ) / 10000000000) ^ 2 < D14 ^ 2 := by
        nlinarith [h_out.1]
      linarith
    have hμ_le : sierpinskiApproxMeasure 14 (Metric.closedBall sierpinskiBarycenter D14) ≤
        sierpinskiApproxMeasure 14
          (Metric.closedBall sierpinskiBarycenter barySphericalRadius14) := by
      have h1 : sierpinskiApproxMeasure 14 (Metric.closedBall sierpinskiBarycenter D14) ≤
          sierpinskiApproxMeasure 14
            (Metric.closedBall sierpinskiBarycenter ((3108036000 : ℝ) / 10000000000)) :=
        measure_mono (Metric.closedBall_subset_closedBall h_out.2)
      have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
      have hlt_53 : ((3108036000 : ℕ) : ℝ) / (10000000000 : ℕ) < 5 * Real.sqrt 3 / 24 := by
        norm_num; linarith
      have h2 := sierpinskiApproxMeasure_14_closedBall_rat_general
        (rn := 3108036000) (rd := 10000000000) (by decide) hlt_53
      rw [bary14_gap2_tip, show ((6 * 435482 : ℕ) : ℝ) = (2612892 : ℝ) by norm_num,
        show (((3108036000 : ℕ) : ℝ) / (10000000000 : ℕ)) =
          (3108036000 : ℝ) / 10000000000 by norm_num] at h2
      rw [sierpinskiApproxMeasure_14_closedBall_D14]
      exact h1.trans_eq h2
    have hprob := isProbabilityMeasure_sierpinskiApproxMeasure (by decide : 1 ≤ 14)
    have hD_pos : 0 < barySphericalRadius14 := by linarith [barySphericalRadius14_bounds.1]
    have hD14_pos : 0 < D14 := lt_of_lt_of_le hD_pos hD14_ge
    have h2D_pos : 0 < 2 * barySphericalRadius14 := by positivity
    have h2D14_pos : 0 < 2 * D14 := by positivity
    rw [closedBallDensity_def, closedBallDensity_def, ENNReal.toReal_div, ENNReal.toReal_div,
      ENNReal.ofReal_rpow_of_pos h2D14_pos, ENNReal.ofReal_rpow_of_pos h2D_pos,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have hμ_leR :
        (sierpinskiApproxMeasure 14 (Metric.closedBall sierpinskiBarycenter D14)).toReal ≤
          (sierpinskiApproxMeasure 14
            (Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) hμ_le
    have hpow_le : (2 * barySphericalRadius14) ^ sierpinskiDim ≤ (2 * D14) ^ sierpinskiDim :=
      Real.rpow_le_rpow h2D_pos.le (by linarith) sierpinskiDim_pos.le
    exact div_le_div₀ (by positivity) hμ_leR (Real.rpow_pos_of_pos h2D_pos _) hpow_le

/-- Tight upper bound on the discrete $k = 14$ barycentric spherical maximum density:
$C_{\mathrm{sph}}^{14}(x_b) \le 1.16063002$. -/
theorem discreteBarycentricSphericalMaxDensity_14_le_tight :
    discreteBarycentricSphericalMaxDensity 14 ≤ (116063002 / 100000000 : ℝ) := by
  obtain ⟨D14, hD14_mem, hD14_val⟩ :=
    exists_discreteBarycentricSphericalMaximizer (k := 14) (by norm_num)
  rw [← hD14_val]
  have hIcc := discreteBarycentricSphericalCandidates_subset_Icc (k := 14) (by norm_num)
    D14 hD14_mem
  by_cases h_out : D14 ≤ (3108033454 : ℝ) / 10000000000 ∨
      (3108036000 : ℝ) / 10000000000 < D14
  · exact (bary14_density_le_116063000_of_outside hIcc h_out).trans (by norm_num)
  · push Not at h_out
    simpa only [Nat.cast_ofNat] using
      bary14CheckMid10_sound (boundN := 116063002) (by decide) (by decide) (by decide)
        sierpinskiDim_lt_24727_15601 (by decide) (by decide) (by decide)
        bary14_gap2_tip bary14_gap2_ineq h_out.1.le h_out.2

/-- Lemma 14 instantiated at $k = 14$ and the exact discrete maximizer $D_{14}$:
$\underline{C}_{\mathrm{sph}}^{14}(x_b, D_{14}) \le C_{\mathrm{sph}}(x_b) \le
\overline{C}_{\mathrm{sph}}^{14}(x_b)$. -/
theorem barycentricSphericalDensity_bounds_14 :
    discreteBarycentricSphericalLowerBound 14 barySphericalRadius14 ≤
        barycentricSphericalMaxDensity ∧
      barycentricSphericalMaxDensity ≤ discreteBarycentricSphericalUpperBound 14 :=
  barycentricSphericalDensity_bounds (k := 14) (by decide) barySphericalRadius14_mem_candidates
    discreteBarycentricSphericalMaxDensity_14_eq.symm

/-- Upper bound on the discrete $k = 14$ barycentric spherical maximum density (Section 3):
$C_{\mathrm{sph}}^{14}(x_b) \le 1.160631$. -/
theorem discreteBarycentricSphericalMaxDensity_14_le :
    discreteBarycentricSphericalMaxDensity 14 ≤ (1160631 / 1000000 : ℝ) := by
  linarith [discreteBarycentricSphericalMaxDensity_14_le_tight]

private lemma inv_density_D14_sub_bounds_of_sq {r : ℝ}
    (hr_sq : r ^ 2 = (58343673 : ℝ) / 603979776)
    (hr_lo : (3108033 / 10000000 : ℝ) ≤ r) (hr_hi : r ≤ (3108034 / 10000000 : ℝ)) :
    (1160235 / 1000000 : ℝ) ≤
        ((2612004 : ℝ) * (1 / 3 : ℝ) ^ 14) / (2 * r) ^ sierpinskiDim ∧
      ((2612004 : ℝ) * (1 / 3 : ℝ) ^ 14) / (2 * r) ^ sierpinskiDim ≤
        (1160236 / 1000000 : ℝ) := by
  have h2d_pos : 0 < 2 * r := by linarith
  have h2d_lt : 2 * r < 1 := by linarith
  have h2d_sq : (2 * r) ^ 2 = (58343673 : ℝ) / 150994944 := by
    rw [mul_pow, hr_sq]; norm_num
  have hpow_ub : (2 * r) ^ sierpinskiDim ≤
      ((2612004 : ℝ) * (1 / 3 : ℝ) ^ 14) / (1160235 / 1000000 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge h2d_pos h2d_lt.le sierpinskiDim_gt_1054_665.le
    have h2 : (2 * r) ^ (1054 : ℕ) ≤
        (((2612004 : ℝ) * (1 / 3 : ℝ) ^ 14) / (1160235 / 1000000 : ℝ)) ^ (665 : ℕ) := by
      have hev : (2 * r) ^ (1054 : ℕ) = ((2 * r) ^ 2) ^ (527 : ℕ) := by
        rw [show (1054 : ℕ) = 2 * 527 from rfl, pow_mul]
      have hnat : natPowAux 58343673 11 527 *
          natPowAux (1160235 * 3 ^ 14) 11 665 ≤
          natPowAux (2612004 * 1000000) 11 665 *
          natPowAux 150994944 11 527 := by decide
      rw [natPowAux_eq_pow _ 11 527 (by decide), natPowAux_eq_pow _ 11 665 (by decide),
        natPowAux_eq_pow _ 11 665 (by decide), natPowAux_eq_pow _ 11 527 (by decide)] at hnat
      have hR : (58343673 : ℝ) ^ 527 * (1160235 * (3 : ℝ) ^ 14) ^ 665 ≤
          (2612004 * 1000000 : ℝ) ^ 665 * (150994944 : ℝ) ^ 527 := by
        exact_mod_cast hnat
      have hrhs_eq : ((2612004 : ℝ) * (1 / 3 : ℝ) ^ 14) / (1160235 / 1000000 : ℝ) =
          (2612004 * 1000000 : ℝ) / (1160235 * (3 : ℝ) ^ 14) := by
        rw [one_div, inv_pow]; ring
      rw [hev, h2d_sq, hrhs_eq, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact h1.trans (rpow_le_rat_of_nat h2d_pos (by decide) (by positivity) h2)
  have hpow_lb : ((2612004 : ℝ) * (1 / 3 : ℝ) ^ 14) / (1160236 / 1000000 : ℝ) ≤
      (2 * r) ^ sierpinskiDim := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge h2d_pos h2d_lt.le sierpinskiDim_lt_24727_15601.le
    have h2 : (((2612004 : ℝ) * (1 / 3 : ℝ) ^ 14) / (1160236 / 1000000 : ℝ)) ^ (15601 : ℕ) ≤
        (2 * r) ^ (24727 : ℕ) := by
      have hev : (2 * r) ^ (24727 : ℕ) = ((2 * r) ^ 2) ^ (12363 : ℕ) * (2 * r) := by
        rw [show (24727 : ℕ) = 2 * 12363 + 1 from rfl, pow_add, pow_mul, pow_one]
      have h2d_ge : (621606 / 1000000 : ℝ) ≤ 2 * r := by linarith
      have hnat : natPowAux (2612004 * 1000000) 15 15601 *
          natPowAux 150994944 15 12363 * 1000000 ≤
          natPowAux 58343673 15 12363 * 621606 *
          natPowAux (1160236 * 3 ^ 14) 15 15601 := by decide
      rw [natPowAux_eq_pow _ 15 15601 (by decide), natPowAux_eq_pow _ 15 12363 (by decide),
        natPowAux_eq_pow _ 15 12363 (by decide), natPowAux_eq_pow _ 15 15601 (by decide)] at hnat
      have hR : (2612004 * 1000000 : ℝ) ^ 15601 * (150994944 : ℝ) ^ 12363 * 1000000 ≤
          (58343673 : ℝ) ^ 12363 * 621606 * (1160236 * (3 : ℝ) ^ 14) ^ 15601 := by
        exact_mod_cast hnat
      have hlhs_eq : ((2612004 : ℝ) * (1 / 3 : ℝ) ^ 14) / (1160236 / 1000000 : ℝ) =
          (2612004 * 1000000 : ℝ) / (1160236 * (3 : ℝ) ^ 14) := by
        rw [one_div, inv_pow]; ring
      have hq : (((2612004 : ℝ) * (1 / 3 : ℝ) ^ 14) / (1160236 / 1000000 : ℝ)) ^ (15601 : ℕ) ≤
          ((58343673 : ℝ) / 150994944) ^ (12363 : ℕ) * (621606 / 1000000 : ℝ) := by
        rw [hlhs_eq, div_pow, div_pow, div_mul_div_comm,
          div_le_div_iff₀ (by positivity) (by positivity)]
        simpa only [mul_assoc] using hR
      calc (((2612004 : ℝ) * (1 / 3 : ℝ) ^ 14) / (1160236 / 1000000 : ℝ)) ^ (15601 : ℕ)
          ≤ ((58343673 : ℝ) / 150994944) ^ (12363 : ℕ) * (621606 / 1000000 : ℝ) := hq
        _ ≤ ((58343673 : ℝ) / 150994944) ^ (12363 : ℕ) * (2 * r) := by gcongr
        _ = (2 * r) ^ (24727 : ℕ) := by rw [hev, h2d_sq]
    exact (rat_le_rpow_of_nat (by decide) h2d_pos h2).trans h1
  have hden_pos : 0 < (2 * r) ^ sierpinskiDim := Real.rpow_pos_of_pos h2d_pos _
  constructor
  · rw [le_div_iff₀ hden_pos]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1160235 / 1000000)] at hpow_ub
    linarith
  · rw [div_le_iff₀ hden_pos]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1160236 / 1000000)] at hpow_lb
    linarith

/-- Certified bounds on the discrete $k = 14$ lower bound $\underline{C}_{\mathrm{sph}}^{14}(x_b)$
at $D_{14}$ (Section 3): $1.160235 \le \underline{C}_{\mathrm{sph}}^{14}(x_b) \le 1.160236$. -/
theorem discreteBarycentricSphericalLowerBound_14_bounds :
    (1160235 / 1000000 : ℝ) ≤
        discreteBarycentricSphericalLowerBound 14 barySphericalRadius14 ∧
      discreteBarycentricSphericalLowerBound 14 barySphericalRadius14 ≤
        (1160236 / 1000000 : ℝ) := by
  have hr_lo : (3108033 / 10000000 : ℝ) ≤ barySphericalRadius14 :=
    le_of_sq_le_sq (by rw [barySphericalRadius14_sq]; norm_num) dist_nonneg
  have hr_hi : barySphericalRadius14 ≤ (3108034 / 10000000 : ℝ) :=
    le_of_sq_le_sq (by rw [barySphericalRadius14_sq]; norm_num) (by positivity)
  rw [discreteBarycentricSphericalLowerBound_def, sierpinskiApproxMeasure_14_closedBall_D14_sub,
    ENNReal.toReal_ofReal (by positivity)]
  exact inv_density_D14_sub_bounds_of_sq barySphericalRadius14_sq hr_lo hr_hi

/-- Certified bounds on the discrete $k = 14$ upper bound $\overline{C}_{\mathrm{sph}}^{14}(x_b)$
(Section 3): $1.161407 \le \overline{C}_{\mathrm{sph}}^{14}(x_b) \le 1.161408$. -/
theorem discreteBarycentricSphericalUpperBound_14_bounds :
    (1161407 / 1000000 : ℝ) ≤ discreteBarycentricSphericalUpperBound 14 ∧
      discreteBarycentricSphericalUpperBound 14 ≤ (1161408 / 1000000 : ℝ) := by
  rw [discreteBarycentricSphericalUpperBound_def, discreteBarycentricSphericalScaleFactor_def,
    show (14 : ℕ) - 2 = 12 from rfl]
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hbase_gt1 : 1 < 1 + (1 / 2 : ℝ) ^ 12 * Real.sqrt 3 :=
    lt_add_of_pos_right 1 (by positivity)
  have hK_lo : (1 + (1 / 2 : ℝ) ^ 12 * (17320508 / 10000000 : ℝ)) ^ (84 / 53 : ℝ) ≤
      (1 + (1 / 2 : ℝ) ^ 12 * Real.sqrt 3) ^ sierpinskiDim := by
    have h1 : (1 + (1 / 2 : ℝ) ^ 12 * (17320508 / 10000000 : ℝ)) ^ (84 / 53 : ℝ) ≤
        (1 + (1 / 2 : ℝ) ^ 12 * Real.sqrt 3) ^ (84 / 53 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
    have h2 : (1 + (1 / 2 : ℝ) ^ 12 * Real.sqrt 3) ^ (84 / 53 : ℝ) ≤
        (1 + (1 / 2 : ℝ) ^ 12 * Real.sqrt 3) ^ sierpinskiDim :=
      Real.rpow_le_rpow_of_exponent_le hbase_gt1.le sierpinskiDim_rational_bounds.1.le
    exact h1.trans h2
  have hK_hi : (1 + (1 / 2 : ℝ) ^ 12 * Real.sqrt 3) ^ sierpinskiDim ≤
      (1 + (1 / 2 : ℝ) ^ 12 * (17320509 / 10000000 : ℝ)) ^ (1539 / 971 : ℝ) := by
    have h1 : (1 + (1 / 2 : ℝ) ^ 12 * Real.sqrt 3) ^ sierpinskiDim ≤
        (1 + (1 / 2 : ℝ) ^ 12 * Real.sqrt 3) ^ (1539 / 971 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase_gt1.le sierpinskiDim_lt_1539_971.le
    have h2 : (1 + (1 / 2 : ℝ) ^ 12 * Real.sqrt 3) ^ (1539 / 971 : ℝ) ≤
        (1 + (1 / 2 : ℝ) ^ 12 * (17320509 / 10000000 : ℝ)) ^ (1539 / 971 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
    exact h1.trans h2
  have hK_lo_rat : (100067028 / 100000000 : ℝ) ≤
      (1 + (1 / 2 : ℝ) ^ 12 * (17320508 / 10000000 : ℝ)) ^ (84 / 53 : ℝ) := by
    have hpow : (100067028 / 100000000 : ℝ) ^ (53 : ℕ) ≤
        (1 + (1 / 2 : ℝ) ^ 12 * (17320508 / 10000000 : ℝ)) ^ (84 : ℕ) := by norm_num
    exact rat_le_rpow_of_nat (by decide) (by positivity) hpow
  have hK_hi_rat : (1 + (1 / 2 : ℝ) ^ 12 * (17320509 / 10000000 : ℝ)) ^ (1539 / 971 : ℝ) ≤
      (1000670308 / 1000000000 : ℝ) := by
    have hnat : natPowAux 40977320509 11 1539 * natPowAux 1000000000 11 971 ≤
        natPowAux 1000670308 11 971 * natPowAux 40960000000 11 1539 := by decide
    rw [natPowAux_eq_pow _ 11 1539 (by decide), natPowAux_eq_pow _ 11 971 (by decide),
      natPowAux_eq_pow _ 11 971 (by decide), natPowAux_eq_pow _ 11 1539 (by decide)] at hnat
    have hR : (40977320509 : ℝ) ^ 1539 * (1000000000 : ℝ) ^ 971 ≤
        (1000670308 : ℝ) ^ 971 * (40960000000 : ℝ) ^ 1539 := by
      exact_mod_cast hnat
    have hpow : (1 + (1 / 2 : ℝ) ^ 12 * (17320509 / 10000000 : ℝ)) ^ (1539 : ℕ) ≤
        (1000670308 / 1000000000 : ℝ) ^ (971 : ℕ) := by
      have hlhs : (1 + (1 / 2 : ℝ) ^ 12 * (17320509 / 10000000 : ℝ)) =
          (40977320509 : ℝ) / (40960000000 : ℝ) := by norm_num
      rw [hlhs, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact rpow_le_rat_of_nat (by positivity) (by decide) (by positivity) hpow
  have hC_lo := discreteBarycentricSphericalMaxDensity_14_ge
  have hC_hi := discreteBarycentricSphericalMaxDensity_14_le_tight
  constructor
  · calc (1161407 / 1000000 : ℝ)
        ≤ (100067028 / 100000000 : ℝ) * (1160630 / 1000000 : ℝ) := by norm_num
      _ ≤ (1 + (1 / 2 : ℝ) ^ 12 * Real.sqrt 3) ^ sierpinskiDim *
            discreteBarycentricSphericalMaxDensity 14 :=
          mul_le_mul (hK_lo_rat.trans hK_lo) hC_lo (by positivity) (by positivity)
  · calc (1 + (1 / 2 : ℝ) ^ 12 * Real.sqrt 3) ^ sierpinskiDim *
          discreteBarycentricSphericalMaxDensity 14
        ≤ (1000670308 / 1000000000 : ℝ) * (116063002 / 100000000 : ℝ) :=
          mul_le_mul (hK_hi.trans hK_hi_rat) hC_hi (by positivity) (by positivity)
      _ ≤ (1161408 / 1000000 : ℝ) := by norm_num

private lemma cylLower_D14_lo_val :
    cylLower 1 1 3 3108033 10000000 12 0 2 4 = 435408 := rfl

private lemma cylUpper_D14_hi_val :
    cylUpper 1 1 3 3108034 10000000 13 0 2 4 = 1306610 := rfl

/-- Certified bounds on $\mu^*(B(x_b, D_{14}))$ at the exact discrete maximizer $D_{14}$
(Example 16): $0.546184 \le \mu^*(B(x_b, D_{14})) \le 0.546436$. -/
theorem sierpinskiMeasure_closedBall_barycenter_D14_bounds :
    (546184 / 1000000 : ℝ) ≤
        (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal ∧
      (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal ≤
        (546436 / 1000000 : ℝ) := by
  have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hsq : barySphericalRadius14 ^ 2 = (58343673 : ℝ) / 603979776 := barySphericalRadius14_sq
  have hD_lo : (3108033 / 10000000 : ℝ) ≤ barySphericalRadius14 :=
    le_of_sq_le_sq (by rw [hsq]; norm_num) dist_nonneg
  have hD_hi : barySphericalRadius14 ≤ (3108034 / 10000000 : ℝ) :=
    le_of_sq_le_sq (by rw [hsq]; norm_num) (by positivity)
  have hr_lo_lt : (3108033 / 10000000 : ℝ) < 5 * Real.sqrt 3 / 24 := by linarith
  have hr_hi_lt : (3108034 / 10000000 : ℝ) < 5 * Real.sqrt 3 / 24 := by linarith
  have hxb : sierpinskiBarycenter =
      triPt (((1 : ℕ) : ℝ) / (3 : ℕ)) (((1 : ℕ) : ℝ) / (3 : ℕ)) := by
    simpa using sierpinskiBarycenter_eq_triPt
  have hwc : wordCoord [2, 0] = (0, 2) := rfl
  have hlen : ([2, 0] : Word (Fin 3)).length = 2 := rfl
  have hlo := cylLower_le_sierpinskiMeasure (cu := 1) (cv := 1) (cd := 3)
    (rn := 3108033) (rd := 10000000) (by decide) (by decide) 12 [2, 0]
  have hhi := sierpinskiMeasure_le_cylUpper (cu := 1) (cv := 1) (cd := 3)
    (rn := 3108034) (rd := 10000000) (by decide) (by decide) 13 [2, 0]
  rw [hwc, hlen] at hlo hhi
  change ENNReal.ofReal ((cylLower 1 1 3 3108033 10000000 12 0 2 4 : ℝ) *
    (1 / 3 : ℝ) ^ 14) ≤ _ at hlo
  change _ ≤ ENNReal.ofReal ((cylUpper 1 1 3 3108034 10000000 13 0 2 4 : ℝ) *
    (1 / 3 : ℝ) ^ 15) at hhi
  rw [cylLower_D14_lo_val, ← hxb] at hlo
  rw [cylUpper_D14_hi_val, ← hxb] at hhi
  rw [show (((3108033 : ℕ) : ℝ) / (10000000 : ℕ)) = (3108033 / 10000000 : ℝ) by norm_num] at hlo
  rw [show (((3108034 : ℕ) : ℝ) / (10000000 : ℕ)) = (3108034 / 10000000 : ℝ) by norm_num] at hhi
  have hsym_lo := sierpinskiMeasure_closedBall_barycenter_eq_six_mul hr_lo_lt
  have hsym_hi := sierpinskiMeasure_closedBall_barycenter_eq_six_mul hr_hi_lt
  have hne_lo : sierpinskiMeasure (sierpinskiCylinder [2, 0] ∩
      Metric.closedBall sierpinskiBarycenter (3108033 / 10000000 : ℝ)) ≠ ⊤ := measure_ne_top _ _
  have hloR : 6 * ((435408 : ℝ) * (1 / 3 : ℝ) ^ 14) ≤
      (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter
        (3108033 / 10000000 : ℝ))).toReal := by
    have h6 : (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter
          (3108033 / 10000000 : ℝ))).toReal =
        6 * (sierpinskiMeasure (sierpinskiCylinder [2, 0] ∩
          Metric.closedBall sierpinskiBarycenter (3108033 / 10000000 : ℝ))).toReal := by
      rw [hsym_lo, ENNReal.toReal_mul]; norm_num
    rw [h6]
    have h' := ENNReal.toReal_mono hne_lo hlo
    rw [ENNReal.toReal_ofReal (by positivity)] at h'
    linarith
  have hhiR : (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter
        (3108034 / 10000000 : ℝ))).toReal ≤
      6 * ((1306610 : ℝ) * (1 / 3 : ℝ) ^ 15) := by
    have h6 : (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter
          (3108034 / 10000000 : ℝ))).toReal =
        6 * (sierpinskiMeasure (sierpinskiCylinder [2, 0] ∩
          Metric.closedBall sierpinskiBarycenter (3108034 / 10000000 : ℝ))).toReal := by
      rw [hsym_hi, ENNReal.toReal_mul]; norm_num
    rw [h6]
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
    rw [ENNReal.toReal_ofReal (by positivity)] at h'
    linarith
  have hmono1 : (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter
        (3108033 / 10000000 : ℝ))).toReal ≤
      (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Metric.closedBall_subset_closedBall hD_lo))
  have hmono2 : (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter
        barySphericalRadius14)).toReal ≤
      (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter
        (3108034 / 10000000 : ℝ))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Metric.closedBall_subset_closedBall hD_hi))
  constructor
  · linarith [show (546184 / 1000000 : ℝ) ≤ 6 * ((435408 : ℝ) * (1 / 3 : ℝ) ^ 14) by norm_num]
  · linarith [show 6 * ((1306610 : ℝ) * (1 / 3 : ℝ) ^ 15) ≤ (546436 / 1000000 : ℝ) by norm_num]

/-- Example 16 at exact $D_{14}$ (unconditional upper bound):
$C^s\lfloor_S(B(x_b, D_{14})) \le 0.549513$. -/
theorem centeredHausdorffMeasure_restrict_closedBall_barycenter_D14_le :
    (centeredHausdorffMeasure sierpinskiDim
      (sierpinskiGasket ∩ Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal ≤
      (549513 / 1000000 : ℝ) := by
  rw [centeredHausdorffMeasure_restrict_closedBall_eq, ENNReal.toReal_mul]
  have hCs := centeredHausdorffMeasure_sierpinskiGasket_le_1005611
  have hμ := sierpinskiMeasure_closedBall_barycenter_D14_bounds.2
  calc (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal *
        (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal
      ≤ (1005611 / 1000000 : ℝ) * (546436 / 1000000 : ℝ) :=
        mul_le_mul hCs hμ ENNReal.toReal_nonneg (by positivity)
    _ ≤ 549513 / 1000000 := by norm_num

/-- Example 16 at exact $D_{14}$ (lower bound from $C_{14}^{\inf} = 1.003109 \le C^s(S)$):
if $1.003109 \le C^s(S)$, then $0.547803 \le C^s\lfloor_S(B(x_b, D_{14}))$. -/
theorem centeredHausdorffMeasure_restrict_closedBall_barycenter_D14_ge_of_lower
    (hCs_ge : (1003109 / 1000000 : ℝ) ≤
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal) :
    (547803 / 1000000 : ℝ) ≤
      (centeredHausdorffMeasure sierpinskiDim
        (sierpinskiGasket ∩ Metric.closedBall sierpinskiBarycenter
          barySphericalRadius14)).toReal := by
  rw [centeredHausdorffMeasure_restrict_closedBall_eq, ENNReal.toReal_mul]
  have hμ := sierpinskiMeasure_closedBall_barycenter_D14_bounds.1
  calc (547803 / 1000000 : ℝ)
      ≤ (1003109 / 1000000 : ℝ) * (546184 / 1000000 : ℝ) := by norm_num
    _ ≤ (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal *
          (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter
            barySphericalRadius14)).toReal :=
        mul_le_mul hCs_ge hμ (by positivity) ENNReal.toReal_nonneg

end BarycentricSphericalK14

end Papers.arxiv_2301_08298

