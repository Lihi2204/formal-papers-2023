module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Douzal and Ferdinand Jacobé de
   Naurois, "Continuous Convexity Measures", arXiv:2306.02041 (v2),
   https://arxiv.org/abs/2306.02041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2306_02041.Measures

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Study of $\ell^p(\mathbb{R}^2)$ Unit Balls: Geometry, Area, and `cihi`/`env`/`maxdist`/`ce`

This module formalizes Section 4.2 and Table 1 (monotonicity row) of Abel Douzal and Ferdinand
Jacobé de Naurois, *Continuous Convexity Measures* (arXiv:2306.02041v2) for the $\ell^p$ unit
balls $L_p = \{(x, y) \in \mathbb{R}^2 : |x|^p + |y|^p \le 1\}$, covering the carrier, basic
planar geometry, exact Beta/Gamma area, and the four measures $m_{\mathrm{cihi}}$,
$m_{\mathrm{env}}$, $m_{\mathrm{maxdist}}$, and $m_{\mathrm{CE}}$ (with $m_{\mathrm{CI}}$
treated in `Papers.arxiv-2306.02041.LpBallsExtremal` and $m_{\mathrm{prob}}$ treated in
`Papers.arxiv-2306.02041.LpBallsProb`).

## Main declarations

- **Carrier & basic geometry**:
  - `ConvexityMeasure.lpBall`, `ConvexityMeasure.lpBall_def`, `ConvexityMeasure.coe_lpBall`,
    `ConvexityMeasure.mem_lpBall`
  - `ConvexityMeasure.convex_lpBall_iff`, `ConvexityMeasure.lpBall_mono`,
    `ConvexityMeasure.convexHull_lpBall_eq_lpBall_one`, `ConvexityMeasure.diam_lpBall`
- **Area via Beta/Gamma**:
  - `ConvexityMeasure.volumeReal_lpBall`, `ConvexityMeasure.volumeReal_lpBall_one`,
    `ConvexityMeasure.volumeReal_lpBall_half`, `ConvexityMeasure.volumeReal_lpBall_third`
- **Measures `cihi`, `env`, `maxdist`, `ce`**:
  - `ConvexityMeasure.cihi_lpBall_mono`, `ConvexityMeasure.six_div_seven_le_cihi_lpBall`,
    `ConvexityMeasure.erratum_cihi_lpBall_witness`
  - `ConvexityMeasure.env_lpBall`, `ConvexityMeasure.env_lpBall_strictMono`,
    `ConvexityMeasure.tendsto_env_lpBall_zero`, `ConvexityMeasure.erratum_env_lpBall_witness`
  - `ConvexityMeasure.maxdist_lpBall_mono`, `ConvexityMeasure.two_div_three_le_maxdist_lpBall`,
    `ConvexityMeasure.erratum_maxdist_lpBall_witness`
  - `ConvexityMeasure.ce_lpBall`, `ConvexityMeasure.ce_lpBall_strictAnti`,
    `ConvexityMeasure.tendsto_ce_lpBall_zero`, `ConvexityMeasure.erratum_ce_lpBall_witness`

## Source correspondence

References to arXiv:2306.02041v2 (`main_eng.tex`):
- Section 4.2 (lines 316–368): $\ell^p(\mathbb{R}^2)$ balls, convexity for $p \ge 1$, area,
  monotonicity, $p \to 0^+$ behavior, and explicit formulas.
- Table 1 (line 426): monotonicity on the $\ell^p$-balls for $m_{\mathrm{cihi}}$,
  $m_{\mathrm{env}}$, $m_{\mathrm{maxdist}}$, and $m_{\mathrm{CE}}$.

## Formalization Notes

- Section 4.2 (lines 363–366): formalized counterexamples for the printed formulas for
  $m_{\mathrm{cihi}}$, $m_{\mathrm{CE}}$, $m_{\mathrm{maxdist}}$, and $m_{\mathrm{env}}$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace ProbabilityTheory
open scoped TopologicalSpace.NonemptyCompacts ENNReal NNReal Pointwise RealInnerProductSpace
open scoped TopologicalSpace.NonemptyCompacts
    Topology

namespace Papers.arxiv_2306_02041

namespace ConvexityMeasure

/-! ### Part 1: Carrier `lpBall` and Basic Planar Geometry -/

private lemma coord_abs_le_one_of_mem_lpBallSet {p : ℝ} (hp : 0 < p)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : |x 0| ^ p + |x 1| ^ p ≤ 1) (i : Fin 2) : |x i| ≤ 1 := by
  have hpow : |x i| ^ p ≤ 1 := by
    fin_cases i
    · exact le_trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) p)) hx
    · exact le_trans (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)) hx
  by_contra! hgt
  have h1 : 1 < |x i| ^ p := Real.one_lt_rpow hgt hp
  linarith

/-- The $\ell^p$ unit ball $L_p = \{x \in \mathbb{R}^2 : |x_0|^p + |x_1|^p \le 1\}$ for `0 < p`,
packaged as a non-point compact subset of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lpBall (p : ℝ) (hp : 0 < p) :
    NontrivialCompacts (EuclideanSpace ℝ (Fin 2)) :=
  have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 2) | |x 0| ^ p + |x 1| ^ p ≤ 1} := by
    refine isClosed_le ?_ continuous_const
    have hc (i : Fin 2) : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x i| ^ p) :=
      (continuous_abs.comp (PiLp.continuous_apply 2 _ i)).rpow_const fun _ ↦ Or.inr hp.le
    exact (hc 0).add (hc 1)
  have hbdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 2) | |x 0| ^ p + |x 1| ^ p ≤ 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    have h0 := coord_abs_le_one_of_mem_lpBallSet hp hx 0
    have h1 := coord_abs_le_one_of_mem_lpBallSet hp hx 1
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← sq_abs (x 0), ← sq_abs (x 1)]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    exact le_of_sq_le_sq hsq (by positivity)
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| ^ p + |x 1| ^ p ≤ 1} := by
    simp [hp.ne']
  have he0 : EuclideanSpace.single 0 (1 : ℝ) ∈
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| ^ p + |x 1| ^ p ≤ 1} := by
    simp [hp.ne']
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 0 (1 : ℝ) := fun h ↦ by
    have hval := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp at hval
  ⟨⟨⟨{x : EuclideanSpace ℝ (Fin 2) | |x 0| ^ p + |x 1| ^ p ≤ 1},
      isCompact_of_isClosed_isBounded hcl hbdd⟩, ⟨0, h0⟩⟩,
    ⟨0, h0, EuclideanSpace.single 0 (1 : ℝ), he0, hne⟩⟩

/-- Definitional unfolding of `ConvexityMeasure.lpBall`. -/
theorem lpBall_def (p : ℝ) (hp : 0 < p) :
    ((lpBall p hp).1 : Set (EuclideanSpace ℝ (Fin 2))) = {x | |x 0| ^ p + |x 1| ^ p ≤ 1} := rfl

/-- The underlying set of `lpBall p hp` is `{x | |x 0| ^ p + |x 1| ^ p ≤ 1}`. -/
theorem coe_lpBall (p : ℝ) (hp : 0 < p) :
    (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) = {x | |x 0| ^ p + |x 1| ^ p ≤ 1} := rfl

/-- Membership characterization for `lpBall p hp`. -/
@[simp, grind =]
theorem mem_lpBall {p : ℝ} {hp : 0 < p} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (lpBall p hp).1 ↔ |x 0| ^ p + |x 1| ^ p ≤ 1 := Iff.rfl

private lemma axis_mem_lpBall {p : ℝ} (hp : 0 < p) (i : Fin 2) (s : ℝ) (hs : |s| = 1) :
    EuclideanSpace.single i s ∈ (lpBall p hp).1 := by
  fin_cases i <;> simp [mem_lpBall, hs, hp.ne']

/-- The $\ell^p$ unit ball in $\mathbb{R}^2$ is convex if and only if `1 ≤ p`. -/
theorem convex_lpBall_iff (p : ℝ) (hp : 0 < p) :
    Convex ℝ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) ↔ 1 ≤ p := by
  constructor
  · intro hconv
    by_contra! hp1
    have ha : EuclideanSpace.single 0 (1 : ℝ) ∈ (lpBall p hp).1 :=
      axis_mem_lpBall hp 0 1 abs_one
    have hb : EuclideanSpace.single 1 (1 : ℝ) ∈ (lpBall p hp).1 :=
      axis_mem_lpBall hp 1 1 abs_one
    have hmid : (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
        (1 / 2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) ∈ (lpBall p hp).1 :=
      hconv ha hb (by positivity) (by positivity) (by norm_num)
    rw [mem_lpBall] at hmid
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero, zero_add,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)] at hmid
    have hlt : 1 < (1 / 2 : ℝ) ^ p + (1 / 2 : ℝ) ^ p := by
      have h2 : (1 / 2 : ℝ) ^ p + (1 / 2 : ℝ) ^ p = 2 ^ (1 - p) := by
        rw [← two_mul, one_div, Real.inv_rpow zero_le_two, ← div_eq_mul_inv,
          Real.rpow_sub two_pos, Real.rpow_one]
      rw [h2]
      exact Real.one_lt_rpow one_lt_two (sub_pos.mpr hp1)
    linarith
  · intro hp1 x hx y hy a b ha hb hab
    rw [SetLike.mem_coe, mem_lpBall] at hx hy ⊢
    have hcoord (i : Fin 2) :
        |(a • x + b • y) i| ^ p ≤ a * |x i| ^ p + b * |y i| ^ p := by
      have hconv_pow := (convexOn_rpow hp1).2 (Set.mem_Ici.mpr (abs_nonneg (x i)))
        (Set.mem_Ici.mpr (abs_nonneg (y i))) ha hb hab
      have habs : |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
        calc |(a • x + b • y) i| = |a * x i + b * y i| := by simp
          _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact (Real.rpow_le_rpow (abs_nonneg _) habs hp.le).trans
        (by simpa only [smul_eq_mul] using hconv_pow)
    calc |(a • x + b • y) 0| ^ p + |(a • x + b • y) 1| ^ p
        ≤ (a * |x 0| ^ p + b * |y 0| ^ p) + (a * |x 1| ^ p + b * |y 1| ^ p) :=
          add_le_add (hcoord 0) (hcoord 1)
      _ = a * (|x 0| ^ p + |x 1| ^ p) + b * (|y 0| ^ p + |y 1| ^ p) := by ring
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith

/-- Monotonicity of $\ell^p$ unit balls: for `0 < p₁ ≤ p₂`, `lpBall p₁ hp₁ ⊆ lpBall p₂ ...`. -/
theorem lpBall_mono {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) :
    (lpBall p₁ hp₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (lpBall p₂ (hp₁.trans_le hp₁₂) : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  rw [SetLike.mem_coe, mem_lpBall] at hx ⊢
  have h0 := coord_abs_le_one_of_mem_lpBallSet hp₁ hx 0
  have h1 := coord_abs_le_one_of_mem_lpBallSet hp₁ hx 1
  have hp0 := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x 0)) h0 hp₁.le hp₁₂
  have hp1 := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x 1)) h1 hp₁.le hp₁₂
  linarith

/-- For `0 < p ≤ 1`, the convex hull of `lpBall p hp` is the $\ell^1$ unit diamond `lpBall 1`. -/
theorem convexHull_lpBall_eq_lpBall_one {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    convexHull ℝ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) =
      (lpBall 1 one_pos : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine le_antisymm ?_ ?_
  · exact convexHull_min (lpBall_mono hp hp1) ((convex_lpBall_iff 1 one_pos).mpr le_rfl)
  · intro x hx
    rw [SetLike.mem_coe, mem_lpBall, Real.rpow_one, Real.rpow_one] at hx
    let s0 : ℝ := if 0 ≤ x 0 then 1 else -1
    let s1 : ℝ := if 0 ≤ x 1 then 1 else -1
    let v0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 s0
    let v1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 s1
    let v2 : EuclideanSpace ℝ (Fin 2) := 0
    have hv0 : v0 ∈ convexHull ℝ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (axis_mem_lpBall hp 0 s0 (by dsimp [s0]; split_ifs <;> norm_num))
    have hv1 : v1 ∈ convexHull ℝ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (axis_mem_lpBall hp 1 s1 (by dsimp [s1]; split_ifs <;> norm_num))
    have hv2 : v2 ∈ convexHull ℝ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (by simp [v2, mem_lpBall, hp.ne'])
    have hx_eq : x = |x 0| • v0 + |x 1| • v1 + (1 - |x 0| - |x 1|) • v2 := by
      ext i
      fin_cases i <;> dsimp
      · simp only [v0, v1, v2, PiLp.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
          mul_zero, add_zero, PiLp.zero_apply]
        dsimp only [s0]
        split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg (not_le.mp h)]; ring
      · simp only [v0, v1, v2, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_zero, add_zero, PiLp.zero_apply]
        dsimp only [s1]
        split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg (not_le.mp h)]; ring
    have hx01 : |x 0| + |x 1| ≤ 1 := hx
    by_cases hr : |x 0| + |x 1| = 0
    · have h0 : x 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
      have h1 : x 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
      have hxv : x = v2 := by ext i; fin_cases i <;> simp [v2, h0, h1]
      rwa [hxv]
    · have hr_pos : 0 < |x 0| + |x 1| :=
        lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hr)
      let r : ℝ := |x 0| + |x 1|
      let w : EuclideanSpace ℝ (Fin 2) := (|x 0| / r) • v0 + (|x 1| / r) • v1
      have hw : w ∈ convexHull ℝ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) :=
        (convex_convexHull ℝ _) hv0 hv1 (div_nonneg (abs_nonneg _) hr_pos.le)
          (div_nonneg (abs_nonneg _) hr_pos.le) (by simp [r, ← add_div, hr_pos.ne'])
      have hxw : x = r • w + (1 - r) • v2 := by
        simp only [w, smul_add, smul_smul, mul_div_cancel₀ _ hr_pos.ne', r]
        simpa [v2] using hx_eq
      rw [hxw]
      exact (convex_convexHull ℝ _) hw hv2 hr_pos.le (sub_nonneg.mpr hx01) (by ring)

/-- For `0 < p ≤ 1`, the Euclidean diameter of `lpBall p hp` is `2`. -/
theorem diam_lpBall {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Metric.diam (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_two fun x hx y hy ↦ ?_
    have hnorm (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ (lpBall p hp : Set _)) : ‖z‖ ≤ 1 := by
      have hz1 := lpBall_mono hp hp1 hz
      rw [SetLike.mem_coe, mem_lpBall, Real.rpow_one, Real.rpow_one] at hz1
      have hsq : ‖z‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_abs (z 0), sq_abs (z 1), abs_nonneg (z 0), abs_nonneg (z 1)]
      exact le_of_sq_le_sq hsq zero_le_one
    calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add (hnorm x hx) (hnorm y hy)
      _ = 2 := by norm_num
  · have hp_pos : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ (lpBall p hp : Set _) :=
      axis_mem_lpBall hp 0 1 abs_one
    have hp_neg : EuclideanSpace.single (0 : Fin 2) (-1 : ℝ) ∈ (lpBall p hp : Set _) :=
      axis_mem_lpBall hp 0 (-1) (by norm_num)
    have hdist : dist (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (-1 : ℝ)) = 2 := by
      have hsq : dist (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (EuclideanSpace.single (0 : Fin 2) (-1 : ℝ)) ^ 2 = 2 ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp [Real.dist_eq]
        norm_num
      exact (sq_eq_sq₀ dist_nonneg zero_le_two).mp hsq
    exact hdist ▸ Metric.dist_le_diam_of_mem (lpBall p hp).isCompact.isBounded hp_pos hp_neg

/-! ### Part 2: Exact Area via Beta/Gamma -/

private noncomputable def lpEquivProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_lpEquivProd :
    MeasurePreserving lpEquivProd volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma preimage_lpEquivProd_lpBall (p : ℝ) (hp : 0 < p) :
    lpEquivProd ⁻¹' {z : ℝ × ℝ | |z.1| ^ p + |z.2| ^ p ≤ 1} =
      (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x
  simp [lpEquivProd, mem_lpBall]

private lemma isClosed_prodLpSet {p : ℝ} (hp : 0 < p) :
    IsClosed {z : ℝ × ℝ | |z.1| ^ p + |z.2| ^ p ≤ 1} := by
  refine isClosed_le ?_ continuous_const
  exact ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hp.le).add
    ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hp.le)

private lemma volume_lpBall_slice {p : ℝ} (hp : 0 < p) (x : ℝ) :
    volume {y : ℝ | |x| ^ p + |y| ^ p ≤ 1} =
      if x ∈ Ioo (-1 : ℝ) 1 then ENNReal.ofReal (2 * (1 - |x| ^ p) ^ (1 / p)) else 0 := by
  split_ifs with hx
  · have hxa : |x| < 1 := abs_lt.mpr hx
    have hxp : |x| ^ p < 1 := Real.rpow_lt_one (abs_nonneg x) hxa hp
    let R : ℝ := (1 - |x| ^ p) ^ (1 / p)
    have hR : 0 ≤ R := Real.rpow_nonneg (sub_nonneg.mpr hxp.le) _
    have hset : {y : ℝ | |x| ^ p + |y| ^ p ≤ 1} = Icc (-R) R := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_Icc, R]
      have h1 : |x| ^ p + |y| ^ p ≤ 1 ↔ |y| ^ p ≤ 1 - |x| ^ p := le_sub_iff_add_le'.symm
      rw [h1, ← abs_le]
      constructor
      · intro hy
        have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg y) p) hy
          (one_div_pos.mpr hp).le
        rwa [← Real.rpow_mul (abs_nonneg y), mul_one_div_cancel hp.ne', Real.rpow_one] at hrp
      · intro hy
        have hrp := Real.rpow_le_rpow (abs_nonneg y) hy hp.le
        rwa [← Real.rpow_mul (sub_nonneg.mpr hxp.le), one_div_mul_cancel hp.ne',
          Real.rpow_one] at hrp
    rw [hset, Real.volume_Icc]
    congr 1
    ring
  · have hge : 1 ≤ |x| := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rcases hx with h | h
      · exact le_trans (by linarith) (neg_le_abs x)
      · exact le_trans h (le_abs_self x)
    rcases eq_or_lt_of_le hge with h1 | h1
    · have hset : {y : ℝ | |x| ^ p + |y| ^ p ≤ 1} = {0} := by
        ext y
        simp only [Set.mem_ofPred_eq, mem_singleton_iff, ← h1, Real.one_rpow]
        constructor
        · intro hy
          have hy0 : |y| ^ p = 0 := le_antisymm (by linarith) (Real.rpow_nonneg (abs_nonneg y) p)
          exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg y) hp.ne').mp hy0)
        · rintro rfl; simp [hp.ne']
      rw [hset, measure_singleton]
    · have hxp : 1 < |x| ^ p := Real.one_lt_rpow h1 hp
      have hset : {y : ℝ | |x| ^ p + |y| ^ p ≤ 1} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        linarith [Real.rpow_nonneg (abs_nonneg y) p]
      rw [hset, measure_empty]

/-- Exact Lebesgue area of `lpBall p hp` in $\mathbb{R}^2$ in terms of the Gamma function. -/
theorem volumeReal_lpBall {p : ℝ} (hp : 0 < p) :
    volume.real (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) =
      2 * Real.Gamma (1 / p) ^ 2 / (p * Real.Gamma (2 / p)) := by
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | |z.1| ^ p + |z.2| ^ p ≤ 1}
  have hS_meas : MeasurableSet S := (isClosed_prodLpSet hp).measurableSet
  have hvol_eq : volume (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) = volume S := by
    rw [← preimage_lpEquivProd_lpBall p hp]
    exact measurePreserving_lpEquivProd.measure_preimage hS_meas.nullMeasurableSet
  have hprod : volume S = ∫⁻ x : ℝ, volume {y : ℝ | |x| ^ p + |y| ^ p ≤ 1} := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS_meas]
    rfl
  let f : ℝ → ℝ := fun x ↦ 2 * (1 - |x| ^ p) ^ (1 / p)
  have hf_cont : ContinuousOn f (Icc (-1) 1) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (by positivity))
    exact continuousOn_const.sub (continuous_abs.continuousOn.rpow_const fun _ _ ↦ Or.inr hp.le)
  have hf_int : IntegrableOn f (Ioo (-1) 1) :=
    (hf_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hlint : volume S = ∫⁻ x in Ioo (-1 : ℝ) 1, ENNReal.ofReal (f x) := by
    rw [hprod, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x ↦ ?_
    rw [volume_lpBall_slice hp x]
    split_ifs with hx
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
  have hreal_eq : volume.real (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) =
      ∫ x in Ioo (-1 : ℝ) 1, f x := by
    have hf_nn : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 ≤ f x := fun x hx ↦
      mul_nonneg zero_le_two (Real.rpow_nonneg
        (sub_nonneg.mpr (Real.rpow_le_one (abs_nonneg x)
          (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) hp.le)) _)
    rw [Measure.real, hvol_eq, hlint, ← ofReal_integral_eq_lintegral_ofReal hf_int]
    · rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo hf_nn)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hf_nn x hx
  have hint_Ioc : IntervalIntegrable f volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hf_cont.integrableOn_Icc
  have hint_left : IntervalIntegrable f volume (-1) 0 :=
    hint_Ioc.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
  have hint_right : IntervalIntegrable f volume 0 1 :=
    hint_Ioc.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
  have hsym : (∫ x in (-1 : ℝ)..0, f x) = ∫ x in (0 : ℝ)..1, f x := by
    simpa only [neg_zero, f, abs_neg] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f).symm
  have hpow : (∫ x in (0 : ℝ)..1, f x) = 2 * ∫ x in (0 : ℝ)..1, (1 - x ^ p) ^ (1 / p) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    dsimp only [f]
    rw [abs_of_nonneg hx.1]
  have hbeta : (∫ x in (0 : ℝ)..1, (1 - x ^ p) ^ (1 / p)) =
      ProbabilityTheory.beta p⁻¹ (1 + 1 / p) / p := by
    simpa [add_sub_cancel_left] using
      TauCeti.integral_one_sub_rpow_rpow hp (by positivity : 0 < 1 + 1 / p)
  rw [hreal_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right, hsym, hpow, hbeta]
  rw [ProbabilityTheory.beta, one_div]
  have h1p : p⁻¹ ≠ 0 := inv_ne_zero hp.ne'
  have h2p : 2 / p ≠ 0 := (div_pos two_pos hp).ne'
  have hsum : p⁻¹ + (p⁻¹ + 1) = 2 / p + 1 := by ring
  have hΓ : Real.Gamma (2 / p) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos two_pos hp)).ne'
  rw [add_comm 1 p⁻¹, Real.Gamma_add_one h1p, hsum, Real.Gamma_add_one h2p]
  field_simp [hΓ]
  ring

/-- Exact area of the $\ell^1$ unit ball `lpBall 1`: `volume.real (lpBall 1 one_pos : Set _) = 2`.
-/
theorem volumeReal_lpBall_one :
    volume.real (lpBall 1 one_pos : Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
  rw [volumeReal_lpBall one_pos]
  norm_num

/-- Exact area of the $\ell^{1/2}$ unit ball: `volume.real (lpBall (1/2) ...) = 2 / 3`. -/
theorem volumeReal_lpBall_half :
    volume.real (lpBall (1 / 2) (by norm_num) : Set (EuclideanSpace ℝ (Fin 2))) = 2 / 3 := by
  rw [volumeReal_lpBall (by norm_num)]
  have h4 : (2 : ℝ) / (1 / 2) = (3 : ℕ) + 1 := by norm_num
  have h2 : (1 : ℝ) / (1 / 2) = (1 : ℕ) + 1 := by norm_num
  rw [h2, h4, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  norm_num

/-- Exact area of the $\ell^{1/3}$ unit ball: `volume.real (lpBall (1/3) ...) = 1 / 5`. -/
theorem volumeReal_lpBall_third :
    volume.real (lpBall (1 / 3) (by norm_num) : Set (EuclideanSpace ℝ (Fin 2))) = 1 / 5 := by
  rw [volumeReal_lpBall (by norm_num)]
  have h6 : (2 : ℝ) / (1 / 3) = (5 : ℕ) + 1 := by norm_num
  have h3 : (1 : ℝ) / (1 / 3) = (2 : ℕ) + 1 := by norm_num
  rw [h3, h6, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  norm_num

/-! ### Part 3: `cihi` on `lpBall` -/

private lemma distToConvex_anti_of_subset_convexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : NonemptyCompacts E} (hAB : (A : Set E) ⊆ B)
    (hBA : (B : Set E) ⊆ convexHull ℝ (A : Set E)) :
    distToConvex B ≤ distToConvex A := by
  rw [distToConvex_def, distToConvex_def]
  refine (Metric.le_infDist ⟨{(0 : E)}, by simp [convex_singleton]⟩).mpr fun C hC ↦ ?_
  refine (Metric.infDist_le_dist_of_mem hC).trans ?_
  refine (NonemptyCompacts.dist_le_iff dist_nonneg).mpr ⟨fun b hb ↦ ?_, fun c hc ↦ ?_⟩
  · let S : Set E := {z : E | Metric.infDist z (C : Set E) ≤ dist A C}
    have hS_conv : Convex ℝ S := by
      intro u hu v hv α β hα hβ hαβ
      obtain ⟨u', hu', du⟩ := C.isCompact.exists_infDist_eq_dist C.nonempty u
      obtain ⟨v', hv', dv⟩ := C.isCompact.exists_infDist_eq_dist C.nonempty v
      refine (Metric.infDist_le_dist_of_mem (hC hu' hv' hα hβ hαβ)).trans ?_
      calc dist (α • u + β • v) (α • u' + β • v')
          = ‖α • (u - u') + β • (v - v')‖ := by
            rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
        _ ≤ ‖α • (u - u')‖ + ‖β • (v - v')‖ := norm_add_le _ _
        _ = α * Metric.infDist u (C : Set E) + β * Metric.infDist v (C : Set E) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ,
              ← dist_eq_norm, ← dist_eq_norm, ← du, ← dv]
        _ ≤ α * dist A C + β * dist A C := by gcongr; exacts [hu, hv]
        _ = dist A C := by linear_combination dist A C * hαβ
    have hAS : (A : Set E) ⊆ S := fun a ha ↦
      Metric.infDist_le_hausdorffDist_of_mem ha (NonemptyCompacts.hausdorffEDist_ne_top A C)
    exact convexHull_min hAS hS_conv (hBA hb)
  · calc Metric.infDist c (B : Set E)
        ≤ Metric.infDist c (A : Set E) := Metric.infDist_le_infDist_of_subset hAB A.nonempty
      _ ≤ dist C A :=
          Metric.infDist_le_hausdorffDist_of_mem hc (NonemptyCompacts.hausdorffEDist_ne_top C A)
      _ = dist A C := dist_comm C A

private lemma exists_axis_mem_lpBall_dist_le {p : ℝ} (hp : 0 < p) {r : ℝ} (hr1 : r ≤ 1)
    (y : EuclideanSpace ℝ (Fin 2)) (hy : |y 0| + |y 1| ≤ r) :
    ∃ a ∈ (lpBall p hp).1, dist a y ≤ r / 2 := by
  rcases le_total |y 0| |y 1| with h01 | h10
  · have hy0 : |y 0| ≤ r / 2 := by linarith
    have hy1 : |y 1| ≤ 1 := by linarith [abs_nonneg (y 0)]
    let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (y 1)
    refine ⟨a, ?_, ?_⟩
    · rw [mem_lpBall]
      simpa [a, hp.ne'] using Real.rpow_le_one (abs_nonneg _) hy1 hp.le
    · have hsq : dist a y ^ 2 = |y 0| ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp [a, Real.dist_eq, sq_abs]
      exact le_of_sq_le_sq (by rw [hsq]; nlinarith [abs_nonneg (y 0)])
        (by linarith [abs_nonneg (y 0)])
  · have hy1 : |y 1| ≤ r / 2 := by linarith
    have hy0 : |y 0| ≤ 1 := by linarith [abs_nonneg (y 1)]
    let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (y 0)
    refine ⟨a, ?_, ?_⟩
    · rw [mem_lpBall]
      simpa [a, hp.ne'] using Real.rpow_le_one (abs_nonneg _) hy0 hp.le
    · have hsq : dist a y ^ 2 = |y 1| ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp [a, Real.dist_eq, sq_abs]
      exact le_of_sq_le_sq (by rw [hsq]; nlinarith [abs_nonneg (y 1)])
        (by linarith [abs_nonneg (y 1)])

/-- Monotonicity of `cihi` on `lpBall p hp` for `0 < p₁ ≤ p₂ ≤ 1`. -/
theorem cihi_lpBall_mono {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    cihi (lpBall p₁ hp₁) ≤ cihi (lpBall p₂ (hp₁.trans_le hp₁₂)) := by
  have h1 : p₁ ≤ 1 := hp₁₂.trans hp₂
  have hd1 := diam_lpBall hp₁ h1
  have hd2 := diam_lpBall (hp₁.trans_le hp₁₂) hp₂
  have hsub : (lpBall p₁ hp₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (lpBall p₂ (hp₁.trans_le hp₁₂) : Set (EuclideanSpace ℝ (Fin 2))) :=
    lpBall_mono hp₁ hp₁₂
  have hhull : (lpBall p₂ (hp₁.trans_le hp₁₂) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ (lpBall p₁ hp₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [convexHull_lpBall_eq_lpBall_one hp₁ h1]
    exact lpBall_mono (hp₁.trans_le hp₁₂) hp₂
  have hdtc := distToConvex_anti_of_subset_convexHull
    (A := (lpBall p₁ hp₁).1) (B := (lpBall p₂ (hp₁.trans_le hp₁₂)).1) hsub hhull
  rw [cihi_def, cihi_def, hd1, hd2]
  have hpos2 : 0 < 2 + distToConvex (lpBall p₂ (hp₁.trans_le hp₁₂)).1 :=
    add_pos_of_pos_of_nonneg zero_lt_two (distToConvex_nonneg _)
  exact div_le_div_of_nonneg_left zero_le_two hpos2 (by linarith)

/-- Universal `6 / 7` lower bound for `cihi` on `lpBall p hp` (`0 < p ≤ 1`). -/
theorem six_div_seven_le_cihi_lpBall {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (6 : ℝ) / 7 ≤ cihi (lpBall p hp) := by
  let C : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) := ((2 : ℝ) / 3) • (lpBall 1 one_pos).1
  have hC_conv : Convex ℝ (C : Set (EuclideanSpace ℝ (Fin 2))) :=
    ((convex_lpBall_iff 1 one_pos).mpr le_rfl).smul ((2 : ℝ) / 3)
  have hdist : dist (lpBall p hp).1 C ≤ 1 / 3 := by
    refine (NonemptyCompacts.dist_le_iff_exists (by positivity)).mpr ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
    · refine ⟨((2 : ℝ) / 3) • a, Set.smul_mem_smul_set (lpBall_mono hp hp1 ha), ?_⟩
      have ha1 := lpBall_mono hp hp1 ha
      rw [SetLike.mem_coe, mem_lpBall, Real.rpow_one, Real.rpow_one] at ha1
      have hna : ‖a‖ ≤ 1 := by
        have hsq : ‖a‖ ^ 2 ≤ 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← sq_abs (a 0), ← sq_abs (a 1)]
          nlinarith [abs_nonneg (a 0), abs_nonneg (a 1)]
        exact le_of_sq_le_sq hsq zero_le_one
      rw [dist_eq_norm, show a - ((2 : ℝ) / 3) • a = ((1 : ℝ) / 3) • a by module, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · rcases Set.mem_smul_set.mp hc with ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, mem_lpBall, Real.rpow_one, Real.rpow_one] at hy
      have hc01 : |((2 / 3 : ℝ) • y) 0| + |((2 / 3 : ℝ) • y) 1| ≤ 2 / 3 := by
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 / 3)]
        linarith
      obtain ⟨a, ha, had⟩ := exists_axis_mem_lpBall_dist_le hp (by norm_num) ((2 / 3 : ℝ) • y) hc01
      exact ⟨a, ha, had.trans (le_of_eq (by norm_num))⟩
  have hdtc : distToConvex (lpBall p hp).1 ≤ 1 / 3 :=
    (Metric.infDist_le_dist_of_mem hC_conv).trans hdist
  rw [cihi_def, diam_lpBall hp hp1]
  have hpos : 0 < 2 + distToConvex (lpBall p hp).1 :=
    add_pos_of_pos_of_nonneg zero_lt_two (distToConvex_nonneg _)
  exact le_trans (by norm_num : (6 : ℝ) / 7 ≤ 2 / (2 + 1 / 3))
    (div_le_div_of_nonneg_left zero_le_two hpos (by linarith))

/-- Counterexample refuting the printed `m_cihi(L_p)` formula at `p = 1 / 4`. -/
theorem erratum_cihi_lpBall_witness :
    cihi (lpBall (1 / 4 : ℝ) (by norm_num)) ≠
      (√2 + 1) / (√2 + 3 / 2 - (1 / 2) ^ (1 / (1 / 4 : ℝ))) := by
  have hcihi := six_div_seven_le_cihi_lpBall (p := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hpow : (1 / 2 : ℝ) ^ (1 / (1 / 4 : ℝ)) = 1 / 16 := by norm_num
  have hden : 0 < √2 + 3 / 2 - 1 / 16 := by linarith [Real.sqrt_nonneg 2]
  have hlt : (√2 + 1) / (√2 + 3 / 2 - (1 / 2) ^ (1 / (1 / 4 : ℝ))) < 6 / 7 := by
    rw [hpow, div_lt_div_iff₀ hden (by norm_num)]
    have hsq : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith [Real.sqrt_nonneg 2]
  exact ne_of_gt (hlt.trans_le hcihi)

/-! ### Part 4: `env` on `lpBall` -/

/-- Exact value of `env` on `lpBall p hp` for `0 < p ≤ 1`. -/
theorem env_lpBall {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    env (lpBall p hp).1 = Real.Gamma (1 / p) ^ 2 / (p * Real.Gamma (2 / p)) := by
  rw [env_def, convexHull_lpBall_eq_lpBall_one hp hp1, volumeReal_lpBall hp, volumeReal_lpBall_one]
  ring

/-- Strict monotonicity of `env` on `lpBall p hp` for `0 < p₁ < p₂ ≤ 1`. -/
theorem env_lpBall_strictMono {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ ≤ 1) :
    env (lpBall p₁ hp₁).1 < env (lpBall p₂ (hp₁.trans hp₁₂)).1 := by
  have hp₁1 : p₁ ≤ 1 := hp₁₂.le.trans hp₂
  have hp₂_pos : 0 < p₂ := hp₁.trans hp₁₂
  rw [env_def, env_def, convexHull_lpBall_eq_lpBall_one hp₁ hp₁1,
    convexHull_lpBall_eq_lpBall_one hp₂_pos hp₂, volumeReal_lpBall_one]
  refine div_lt_div_of_pos_right ?_ zero_lt_two
  rw [Measure.real, Measure.real]
  refine ENNReal.toReal_strict_mono (lpBall p₂ hp₂_pos).isCompact.measure_lt_top.ne ?_
  let t : ℝ := ((2 : ℝ) ^ (-1 / p₁) + (2 : ℝ) ^ (-1 / p₂)) / 2
  have hexp : -1 / p₁ < -1 / p₂ := by
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt hp₁ hp₁₂
  have h2pow : (2 : ℝ) ^ (-1 / p₁) < (2 : ℝ) ^ (-1 / p₂) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
  have ht1 : (2 : ℝ) ^ (-1 / p₁) < t := by dsimp [t]; linarith
  have ht2 : t < (2 : ℝ) ^ (-1 / p₂) := by dsimp [t]; linarith
  have ht_pos : 0 < t := lt_trans (Real.rpow_pos_of_pos two_pos _) ht1
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t]
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | |x 0| ^ p₂ + |x 1| ^ p₂ < 1} ∩ (lpBall p₁ hp₁ : Set _)ᶜ
  have hU_open : IsOpen U := by
    refine IsOpen.inter (isOpen_lt ?_ continuous_const)
      (lpBall p₁ hp₁).isCompact.isClosed.isOpen_compl
    have hc (i : Fin 2) : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x i| ^ p₂) :=
      (continuous_abs.comp (PiLp.continuous_apply 2 _ i)).rpow_const fun _ ↦ Or.inr hp₂_pos.le
    exact (hc 0).add (hc 1)
  have hwU : w ∈ U := by
    refine ⟨?_, ?_⟩
    · have hlt : t ^ p₂ < 1 / 2 := by
        calc t ^ p₂ < ((2 : ℝ) ^ (-1 / p₂)) ^ p₂ := Real.rpow_lt_rpow ht_pos.le ht2 hp₂_pos
          _ = 2 ^ (-1 : ℝ) := by
            rw [← Real.rpow_mul zero_le_two, neg_div, one_div, neg_mul, inv_mul_cancel₀ hp₂_pos.ne']
          _ = 1 / 2 := by norm_num
      simp only [Set.mem_ofPred_eq, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_of_pos ht_pos]
      linarith
    · rw [Set.mem_compl_iff, SetLike.mem_coe, mem_lpBall, not_le]
      have hgt : 1 / 2 < t ^ p₁ := by
        calc (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by norm_num
          _ = ((2 : ℝ) ^ (-1 / p₁)) ^ p₁ := by
            rw [← Real.rpow_mul zero_le_two, neg_div, one_div, neg_mul, inv_mul_cancel₀ hp₁.ne']
          _ < t ^ p₁ := Real.rpow_lt_rpow (Real.rpow_pos_of_pos two_pos _).le ht1 hp₁
      simp only [w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_of_pos ht_pos]
      linarith
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨w, hwU⟩
  have hU_sub : U ⊆ (lpBall p₂ hp₂_pos : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
    rw [SetLike.mem_coe, mem_lpBall]; exact hx.1.le
  have hdisj : Disjoint (lpBall p₁ hp₁ : Set (EuclideanSpace ℝ (Fin 2))) U :=
    disjoint_compl_right.mono_right fun _ h ↦ h.2
  have hunion : volume (lpBall p₁ hp₁ : Set (EuclideanSpace ℝ (Fin 2))) + volume U ≤
      volume (lpBall p₂ hp₂_pos : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← measure_union hdisj hU_open.measurableSet]
    exact measure_mono (Set.union_subset (lpBall_mono hp₁ hp₁₂.le) hU_sub)
  calc volume (lpBall p₁ hp₁ : Set (EuclideanSpace ℝ (Fin 2)))
      < volume (lpBall p₁ hp₁ : Set (EuclideanSpace ℝ (Fin 2))) + volume U :=
        ENNReal.lt_add_right (lpBall p₁ hp₁).isCompact.measure_lt_top.ne hU_pos.ne'
    _ ≤ volume (lpBall p₂ hp₂_pos : Set (EuclideanSpace ℝ (Fin 2))) := hunion

/-- Limit `env (lpBall p) → 0` as `p → 0⁺`. -/
theorem tendsto_env_lpBall_zero :
    Tendsto (fun p : ℝ ↦ if hp : 0 < p then env (lpBall p hp).1 else 0) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun p : ℝ ↦ 4 * (1 / 2 : ℝ) ^ (1 / p)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun p : ℝ ↦ ((2 : ℝ) ^ (p⁻¹))⁻¹) (𝓝[>] 0) (𝓝 0) :=
      ((tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp
        tendsto_inv_nhdsGT_zero).inv_tendsto_atTop
    have hpow : Tendsto (fun p : ℝ ↦ (1 / 2 : ℝ) ^ (1 / p)) (𝓝[>] 0) (𝓝 0) := by
      refine h2.congr fun p ↦ ?_
      rw [one_div (2 : ℝ), one_div p, Real.inv_rpow zero_le_two]
    simpa using hpow.const_mul 4
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with p
    split_ifs with hp
    · exact env_nonneg _
    · exact le_rfl
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p ⟨hp, hp1⟩
    simp only [hp, ↓reduceDIte, env_def, convexHull_lpBall_eq_lpBall_one hp hp1.le,
      volumeReal_lpBall_one]
    have hvol_le : volume.real (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) ≤
        8 * (1 / 2 : ℝ) ^ (1 / p) := by
      let r : ℝ := (1 / 2 : ℝ) ^ (1 / p)
      have hr : 0 ≤ r := by positivity
      let A : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-1) 1
      let B : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-r) r
      have hsub : (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) ⊆ lpEquivProd ⁻¹' (A ∪ B) := by
        intro x hx
        rw [SetLike.mem_coe, mem_lpBall] at hx
        have h0 := coord_abs_le_one_of_mem_lpBallSet hp hx 0
        have h1 := coord_abs_le_one_of_mem_lpBallSet hp hx 1
        have hmin : |x 0| ≤ r ∨ |x 1| ≤ r := by
          by_contra! hgt
          have hp0 : 1 / 2 < |x 0| ^ p := by
            have := Real.rpow_lt_rpow hr hgt.1 hp
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at this
          have hp1' : 1 / 2 < |x 1| ^ p := by
            have := Real.rpow_lt_rpow hr hgt.2 hp
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at this
          linarith
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, mem_Icc, ← abs_le, A, B,
          lpEquivProd, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp_symm,
          MeasurableEquiv.finTwoArrow_apply]
        rcases hmin with h | h
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h0, h⟩
      have hmA : volume A = ENNReal.ofReal (4 * r) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring
      have hmB : volume B = ENNReal.ofReal (4 * r) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring
      have hm_le :
          volume (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) ≤ ENNReal.ofReal (8 * r) := by
        calc volume (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2)))
            ≤ volume (lpEquivProd ⁻¹' (A ∪ B)) := measure_mono hsub
          _ = volume (A ∪ B) :=
              measurePreserving_lpEquivProd.measure_preimage
                ((measurableSet_Icc.prod measurableSet_Icc).union
                  (measurableSet_Icc.prod measurableSet_Icc)).nullMeasurableSet
          _ ≤ volume A + volume B := measure_union_le A B
          _ = ENNReal.ofReal (8 * r) := by
              rw [hmA, hmB, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    linarith

/-- Counterexample refuting the printed `m_env(L_p)` formula at `p = 1 / 3`. -/
theorem erratum_env_lpBall_witness :
    env (lpBall (1 / 3 : ℝ) (by norm_num)).1 ≠ 1 / (2 ^ (1 / (1 / 3 : ℝ)) - 1) := by
  rw [env_def, convexHull_lpBall_eq_lpBall_one (by norm_num) (by norm_num),
    volumeReal_lpBall_third, volumeReal_lpBall_one]
  norm_num

/-! ### Part 5: `maxdist` on `lpBall` -/

/-- Monotonicity of `maxdist` on `lpBall p hp` for `0 < p₁ ≤ p₂ ≤ 1`. -/
theorem maxdist_lpBall_mono {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    maxdist (lpBall p₁ hp₁).1 ≤ maxdist (lpBall p₂ (hp₁.trans_le hp₁₂)).1 := by
  have hp₁1 : p₁ ≤ 1 := hp₁₂.trans hp₂
  have hp₂_pos : 0 < p₂ := hp₁.trans_le hp₁₂
  have hhull : CompactsOps.convexHullCompacts (lpBall p₂ hp₂_pos).1 =
      CompactsOps.convexHullCompacts (lpBall p₁ hp₁).1 := by
    apply NonemptyCompacts.ext
    rw [CompactsOps.coe_convexHullCompacts, CompactsOps.coe_convexHullCompacts,
      convexHull_lpBall_eq_lpBall_one hp₂_pos hp₂, convexHull_lpBall_eq_lpBall_one hp₁ hp₁1]
  have hdist : dist (lpBall p₂ hp₂_pos).1 (CompactsOps.convexHullCompacts (lpBall p₂ hp₂_pos).1) ≤
      dist (lpBall p₁ hp₁).1 (CompactsOps.convexHullCompacts (lpBall p₁ hp₁).1) := by
    rw [hhull]
    refine (NonemptyCompacts.dist_le_iff_exists dist_nonneg).mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · refine ⟨a, ?_, by simp⟩
      rw [CompactsOps.mem_convexHullCompacts, convexHull_lpBall_eq_lpBall_one hp₁ hp₁1]
      exact lpBall_mono hp₂_pos hp₂ ha
    · obtain ⟨a, ha, hab⟩ := (CompactsOps.convexHullCompacts (lpBall p₁ hp₁).1).exists_mem_dist_le
        (lpBall p₁ hp₁).1 hb
      rw [dist_comm (CompactsOps.convexHullCompacts (lpBall p₁ hp₁).1)] at hab
      exact ⟨a, lpBall_mono hp₁ hp₁₂ ha, by rwa [dist_comm]⟩
  rw [maxdist_def, maxdist_def]
  exact div_le_div_of_nonneg_left zero_le_one
    (add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg) (by linarith)

/-- Universal `2 / 3` lower bound for `maxdist` on `lpBall p hp` (`0 < p ≤ 1`). -/
theorem two_div_three_le_maxdist_lpBall {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (2 : ℝ) / 3 ≤ maxdist (lpBall p hp).1 := by
  have hdist : dist (lpBall p hp).1 (CompactsOps.convexHullCompacts (lpBall p hp).1) ≤ 1 / 2 := by
    refine (NonemptyCompacts.dist_le_iff_exists (by positivity)).mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact ⟨a, subset_convexHull ℝ _ ha, by simp⟩
    · rw [CompactsOps.mem_convexHullCompacts, convexHull_lpBall_eq_lpBall_one hp hp1,
        SetLike.mem_coe, mem_lpBall, Real.rpow_one, Real.rpow_one] at hb
      obtain ⟨a, ha, had⟩ := exists_axis_mem_lpBall_dist_le hp le_rfl b hb
      exact ⟨a, ha, had⟩
  rw [maxdist_def]
  exact le_trans (by norm_num : (2 : ℝ) / 3 ≤ 1 / (1 + 1 / 2))
    (div_le_div_of_nonneg_left zero_le_one
      (add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg) (by linarith))

/-- Counterexample refuting the printed `m_maxdist(L_p)` formula at `p = 1 / 2`. -/
theorem erratum_maxdist_lpBall_witness :
    maxdist (lpBall (1 / 2 : ℝ) (by norm_num)).1 ≠ (4 : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) := by
  have hle := two_div_three_le_maxdist_lpBall (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hval : (4 : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) = 1 / 4 := by
    rw [show (1 : ℝ) - 1 / (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  linarith

/-! ### Part 6: `ce` on `lpBall` -/

private def signBool (b : Bool) : ℝ := if b then 1 else -1

private lemma abs_signBool (b : Bool) : |signBool b| = 1 := by
  cases b <;> simp [signBool]

private lemma signBool_mul_self (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> simp [signBool]

private lemma signBool_decide_mul_pos {t : ℝ} (ht : t ≠ 0) :
    0 < signBool (decide (0 < t)) * t := by
  by_cases h : 0 < t
  · simp [signBool, h]
  · have hneg : t < 0 := lt_of_le_of_ne (not_lt.mp h) ht
    simp [signBool, h, hneg]

private noncomputable def quadFlip (a b : Bool) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![signBool a * x 0, signBool b * x 1]
  invFun x := WithLp.toLp 2 ![signBool a * x 0, signBool b * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> dsimp <;> ring
  left_inv x := by
    ext i; fin_cases i <;> dsimp <;>
      simp [← mul_assoc, signBool_mul_self]
  right_inv x := by
    ext i; fin_cases i <;> dsimp <;>
      simp [← mul_assoc, signBool_mul_self]
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 ![signBool a * x 0, signBool b * x 1]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      dsimp [signBool]; split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma mem_lpBall_quadFlip {p : ℝ} {hp : 0 < p} (a b : Bool)
    {x : EuclideanSpace ℝ (Fin 2)} :
    quadFlip a b x ∈ (lpBall p hp).1 ↔ x ∈ (lpBall p hp).1 := by
  change |signBool a * x 0| ^ p + |signBool b * x 1| ^ p ≤ 1 ↔ |x 0| ^ p + |x 1| ^ p ≤ 1
  rw [abs_mul, abs_mul, abs_signBool, abs_signBool, one_mul, one_mul]

private noncomputable def ceDiff (p : ℝ) (hp : 0 < p) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (lpBall 1 one_pos : Set _) \ (lpBall p hp : Set _)

private def quadSector (a b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < signBool a * x 0 ∧ 0 < signBool b * x 1}

private lemma ceDiff_coord_ne_zero {p : ℝ} (hp : 0 < p) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ceDiff p hp) : x 0 ≠ 0 ∧ x 1 ≠ 0 := by
  rcases hx with ⟨hx1, hxp⟩
  rw [SetLike.mem_coe, mem_lpBall, Real.rpow_one, Real.rpow_one] at hx1
  rw [SetLike.mem_coe, mem_lpBall, not_le] at hxp
  constructor
  · intro h0
    have h1 : |x 1| ≤ 1 := by simpa [h0] using hx1
    have hp1' := Real.rpow_le_one (abs_nonneg _) h1 hp.le
    simp [h0, hp.ne'] at hxp
    linarith
  · intro h1
    have h0 : |x 0| ≤ 1 := by simpa [h1] using hx1
    have hp0' := Real.rpow_le_one (abs_nonneg _) h0 hp.le
    simp [h1, hp.ne'] at hxp
    linarith

private lemma subset_quadSector_of_convex_subset_ceDiff {p : ℝ} (hp : 0 < p)
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : Convex ℝ E) (hED : E ⊆ ceDiff p hp)
    (hE_ne : E.Nonempty) : ∃ a b : Bool, E ⊆ ceDiff p hp ∩ quadSector a b := by
  rcases hE_ne with ⟨x₀, hx₀⟩
  obtain ⟨hx₀0, hx₀1⟩ := ceDiff_coord_ne_zero hp (hED hx₀)
  refine ⟨decide (0 < x₀ 0), decide (0 < x₀ 1), fun y hy ↦ ⟨hED hy, ?_⟩⟩
  obtain ⟨hy0, hy1⟩ := ceDiff_coord_ne_zero hp (hED hy)
  have hsame (i : Fin 2) (hx0i : x₀ i ≠ 0) (hyi : y i ≠ 0) : 0 < x₀ i * y i := by
    by_contra! hle
    have hneg : x₀ i * y i < 0 := lt_of_le_of_ne hle (mul_ne_zero hx0i hyi)
    let t : ℝ := |x₀ i| / (|x₀ i| + |y i|)
    have hden : 0 < |x₀ i| + |y i| := add_pos (abs_pos.mpr hx0i) (abs_pos.mpr hyi)
    have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (le_add_of_nonneg_right (abs_nonneg _))
    let z : EuclideanSpace ℝ (Fin 2) := (1 - t) • x₀ + t • y
    have hzE : z ∈ E := hE hx₀ hy (sub_nonneg.mpr ht1) ht0 (by ring)
    have hz0 : z i = 0 := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
      rcases lt_or_gt_of_ne hx0i with hxn | hxp
      · have hyp : 0 < y i := by nlinarith
        rw [abs_of_neg hxn, abs_of_pos hyp]
        field_simp [show -x₀ i + y i ≠ 0 by linarith]
        ring
      · have hyn : y i < 0 := by nlinarith
        rw [abs_of_pos hxp, abs_of_neg hyn]
        field_simp [show x₀ i + -y i ≠ 0 by linarith]
        ring
    fin_cases i
    · exact (ceDiff_coord_ne_zero hp (hED hzE)).1 hz0
    · exact (ceDiff_coord_ne_zero hp (hED hzE)).2 hz0
  have hcoord (i : Fin 2) (hx0i : x₀ i ≠ 0) (hyi : y i ≠ 0) :
      0 < signBool (decide (0 < x₀ i)) * y i := by
    dsimp [signBool]
    split_ifs with h
    · rw [decide_eq_true_iff] at h; nlinarith [hsame i hx0i hyi]
    · rw [decide_eq_true_iff, not_lt] at h
      have hlt : x₀ i < 0 := lt_of_le_of_ne h hx0i
      nlinarith [hsame i hx0i hyi]
  exact ⟨hcoord 0 hx₀0 hy0, hcoord 1 hx₀1 hy1⟩

private lemma convex_ceDiff_inter_quadSector {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Convex ℝ (ceDiff p hp ∩ quadSector true true) := by
  intro x hx y hy α β hα hβ hαβ
  rcases hx with ⟨⟨hx1, hxp⟩, hxQ⟩
  rcases hy with ⟨⟨hy1, hyp⟩, hyQ⟩
  simp only [quadSector, signBool, ↓reduceIte, one_mul, Set.mem_ofPred_eq] at hxQ hyQ ⊢
  rw [SetLike.mem_coe, mem_lpBall, Real.rpow_one, Real.rpow_one] at hx1 hy1
  rw [SetLike.mem_coe, mem_lpBall, not_le] at hxp hyp
  have hpos_coord (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < α * a + β * b := by
    rcases eq_or_lt_of_le hα with rfl | hα'
    · have hβ1 : β = 1 := by linarith
      simp [hβ1, hb]
    · exact add_pos_of_pos_of_nonneg (mul_pos hα' ha) (mul_nonneg hβ hb.le)
  have hz0 : 0 < (α • x + β • y) 0 := hpos_coord (x 0) (y 0) hxQ.1 hyQ.1
  have hz1 : 0 < (α • x + β • y) 1 := hpos_coord (x 1) (y 1) hxQ.2 hyQ.2
  refine ⟨⟨?_, ?_⟩, hz0, hz1⟩
  · rw [SetLike.mem_coe, mem_lpBall, Real.rpow_one, Real.rpow_one, abs_of_pos hz0, abs_of_pos hz1]
    rw [abs_of_pos hxQ.1, abs_of_pos hxQ.2] at hx1
    rw [abs_of_pos hyQ.1, abs_of_pos hyQ.2] at hy1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · rw [SetLike.mem_coe, mem_lpBall, not_le, abs_of_pos hz0, abs_of_pos hz1]
    rw [abs_of_pos hxQ.1, abs_of_pos hxQ.2] at hxp
    rw [abs_of_pos hyQ.1, abs_of_pos hyQ.2] at hyp
    have hconc := Real.concaveOn_rpow hp.le hp1
    have h0 := hconc.2 (Set.mem_Ici.mpr hxQ.1.le) (Set.mem_Ici.mpr hyQ.1.le) hα hβ hαβ
    have h1 := hconc.2 (Set.mem_Ici.mpr hxQ.2.le) (Set.mem_Ici.mpr hyQ.2.le) hα hβ hαβ
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 ⊢
    have hsum : α * 1 + β * 1 < α * (x 0 ^ p + x 1 ^ p) + β * (y 0 ^ p + y 1 ^ p) := by
      rcases eq_or_lt_of_le hα with rfl | hα'
      · have hβ1 : β = 1 := by linarith
        simpa [hβ1] using hyp
      · have h1' := mul_lt_mul_of_pos_left hxp hα'
        have h2' := mul_le_mul_of_nonneg_left hyp.le hβ
        linarith
    linarith

private lemma volume_ceDiff_inter_quadSector {p : ℝ} (hp : 0 < p) (a b : Bool) :
    volume (ceDiff p hp ∩ quadSector a b) = volume (ceDiff p hp ∩ quadSector true true) := by
  have himg : (quadFlip a b) '' (ceDiff p hp ∩ quadSector true true) =
      ceDiff p hp ∩ quadSector a b := by
    ext z
    refine ⟨?_, fun ⟨hzD, hzQ⟩ ↦ ⟨(quadFlip a b).symm z, ?_, by simp⟩⟩
    · rintro ⟨w, ⟨⟨hw1, hwp⟩, hwQ⟩, rfl⟩
      refine ⟨⟨(mem_lpBall_quadFlip a b).mpr hw1, mt (mem_lpBall_quadFlip a b).mp hwp⟩, ?_⟩
      simp only [quadSector, signBool, ↓reduceIte, one_mul, Set.mem_ofPred_eq] at hwQ
      change 0 < signBool a * (signBool a * w 0) ∧ 0 < signBool b * (signBool b * w 1)
      simpa [← mul_assoc, signBool_mul_self] using hwQ
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hsymm : (quadFlip a b).symm z = quadFlip a b z := rfl
        rw [hsymm, SetLike.mem_coe, mem_lpBall_quadFlip]
        exact hzD.1
      · have hsymm : (quadFlip a b).symm z = quadFlip a b z := rfl
        rw [hsymm]
        exact mt (mem_lpBall_quadFlip a b).mp hzD.2
      · change 0 < 1 * (signBool a * z 0) ∧ 0 < 1 * (signBool b * z 1)
        simpa only [one_mul] using ⟨hzQ.1, hzQ.2⟩
  rw [← himg]
  exact isometry_volume_image (quadFlip a b).isometry (ceDiff p hp ∩ quadSector true true)

/-- Exact value of `ce` on `lpBall p hp` for `0 < p ≤ 1`. -/
theorem ce_lpBall {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ce (lpBall p hp).1 = (1 - Real.Gamma (1 / p) ^ 2 / (p * Real.Gamma (2 / p))) / 4 := by
  rcases eq_or_lt_of_le hp1 with rfl | _
  · rw [ce_eq_zero_of_convex ((convex_lpBall_iff 1 one_pos).mpr le_rfl)]
    norm_num
  have hD_meas : MeasurableSet (ceDiff p hp) :=
    (lpBall 1 one_pos).isCompact.isClosed.measurableSet.diff
      (lpBall p hp).isCompact.isClosed.measurableSet
  have hQ_meas (a b : Bool) : MeasurableSet (quadSector a b) := by
    have h0 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 < signBool a * x 0} :=
      (isOpen_lt continuous_const
        (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).measurableSet
    have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 < signBool b * x 1} :=
      (isOpen_lt continuous_const
        (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).measurableSet
    exact h0.inter h1
  have hD_union : ceDiff p hp = ⋃ pab : Bool × Bool, ceDiff p hp ∩ quadSector pab.1 pab.2 := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨hx0, hx1⟩ := ceDiff_coord_ne_zero hp hx
      refine Set.mem_iUnion.mpr ⟨(decide (0 < x 0), decide (0 < x 1)), hx, ?_⟩
      exact ⟨signBool_decide_mul_pos hx0, signBool_decide_mul_pos hx1⟩
    · rcases Set.mem_iUnion.mp hx with ⟨_, hxD, _⟩
      exact hxD
  have hdisj : Pairwise (fun p1 p2 : Bool × Bool ↦
      Disjoint (ceDiff p hp ∩ quadSector p1.1 p1.2) (ceDiff p hp ∩ quadSector p2.1 p2.2)) := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ hne
    rw [Set.disjoint_left]
    intro x ⟨_, hx1⟩ ⟨_, hx2⟩
    apply hne
    have hsame_b (c1 c2 : Bool) (t : ℝ) (ht1 : 0 < signBool c1 * t) (ht2 : 0 < signBool c2 * t) :
        c1 = c2 := by
      cases c1 <;> cases c2 <;> dsimp [signBool] at ht1 ht2 <;> first | rfl | linarith
    ext <;> simp only []
    · exact hsame_b a1 a2 (x 0) hx1.1 hx2.1
    · exact hsame_b b1 b2 (x 1) hx1.2 hx2.2
  have hvol_sum : volume (ceDiff p hp) = 4 * volume (ceDiff p hp ∩ quadSector true true) := by
    conv_lhs => rw [hD_union]
    rw [measure_iUnion hdisj fun pab ↦ hD_meas.inter (hQ_meas pab.1 pab.2)]
    simp only [volume_ceDiff_inter_quadSector hp, tsum_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  have hvol_D : volume.real (ceDiff p hp) =
      2 - volume.real (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Measure.real, ceDiff, measure_sdiff (lpBall_mono hp hp1)
      (lpBall p hp).isCompact.isClosed.nullMeasurableSet
      (lpBall p hp).isCompact.measure_lt_top.ne, ENNReal.toReal_sub_of_le
      (measure_mono (lpBall_mono hp hp1)) (lpBall 1 one_pos).isCompact.measure_lt_top.ne]
    rw [← Measure.real, ← Measure.real, volumeReal_lpBall_one]
  have hvol_Q : volume.real (ceDiff p hp ∩ quadSector true true) =
      (2 - volume.real (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2)))) / 4 := by
    have hr : volume.real (ceDiff p hp) = 4 * volume.real (ceDiff p hp ∩ quadSector true true) := by
      simp [Measure.real, hvol_sum]
    linarith
  have hsup : sSup ((fun S : Set (EuclideanSpace ℝ (Fin 2)) ↦ volume.real S) ''
      {S | Convex ℝ S ∧ S ⊆ convexHull ℝ (lpBall p hp : Set _) \ (lpBall p hp : Set _)}) =
      volume.real (ceDiff p hp ∩ quadSector true true) := by
    refine le_antisymm (csSup_le (ce_num_nonempty _) ?_) ?_
    · rw [convexHull_lpBall_eq_lpBall_one hp hp1]
      rintro _ ⟨E, ⟨hE_conv, hE_sub⟩, rfl⟩
      rcases E.eq_empty_or_nonempty with rfl | hE_ne
      · simp
      · obtain ⟨a, b, ha⟩ := subset_quadSector_of_convex_subset_ceDiff hp hE_conv hE_sub hE_ne
        have hfin : volume (ceDiff p hp ∩ quadSector a b) ≠ ⊤ :=
          ((measure_mono Set.inter_subset_left).trans_lt
            ((measure_mono Set.sdiff_subset).trans_lt
              ((lpBall 1 one_pos).isCompact.measure_lt_top (μ := volume)))).ne
        have hle := measureReal_mono ha hfin
        rwa [Measure.real, Measure.real, volume_ceDiff_inter_quadSector hp a b] at hle
    · refine le_csSup (ce_num_bddAbove (E := EuclideanSpace ℝ (Fin 2)) (lpBall p hp).1) ?_
      rw [convexHull_lpBall_eq_lpBall_one hp hp1]
      exact ⟨ceDiff p hp ∩ quadSector true true,
        ⟨convex_ceDiff_inter_quadSector hp hp1, Set.inter_subset_left⟩, rfl⟩
  rw [ce_def, hsup, hvol_Q, convexHull_lpBall_eq_lpBall_one hp hp1, volumeReal_lpBall_one,
    volumeReal_lpBall hp]
  ring

/-- Strict antitonicity of `ce` on `lpBall p hp` for `0 < p₁ < p₂ ≤ 1`. -/
theorem ce_lpBall_strictAnti {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ ≤ 1) :
    ce (lpBall p₂ (hp₁.trans hp₁₂)).1 < ce (lpBall p₁ hp₁).1 := by
  have hp₁1 : p₁ ≤ 1 := hp₁₂.le.trans hp₂
  have hp₂_pos : 0 < p₂ := hp₁.trans hp₁₂
  rw [ce_lpBall hp₁ hp₁1, ce_lpBall hp₂_pos hp₂, ← env_lpBall hp₁ hp₁1, ← env_lpBall hp₂_pos hp₂]
  linarith [env_lpBall_strictMono hp₁ hp₁₂ hp₂]

/-- Limit `ce (lpBall p) → 1 / 4` as `p → 0⁺`. -/
theorem tendsto_ce_lpBall_zero :
    Tendsto (fun p : ℝ ↦ if hp : 0 < p then ce (lpBall p hp).1 else 0) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have h1 : Tendsto (fun p : ℝ ↦ (1 - (if hp : 0 < p then env (lpBall p hp).1 else 0)) / 4)
      (𝓝[>] 0) (𝓝 ((1 - 0) / 4)) :=
    (tendsto_const_nhds.sub tendsto_env_lpBall_zero).div_const 4
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p ⟨hp, hp1⟩
  simp only [hp, ↓reduceDIte, ce_lpBall hp hp1.le, env_lpBall hp hp1.le]

/-- Counterexample refuting the printed `m_CE(L_p)` formula at `p = 1` and `p = 1 / 3`. -/
theorem erratum_ce_lpBall_witness :
    ce (lpBall 1 one_pos).1 ≠ Real.Gamma (1 / 1) ^ 2 / Real.Gamma (2 / 1) ∧
      ce (lpBall (1 / 3 : ℝ) (by norm_num)).1 ≠
        Real.Gamma (1 / (1 / 3 : ℝ)) ^ 2 / Real.Gamma (2 / (1 / 3 : ℝ)) := by
  constructor
  · rw [ce_eq_zero_of_convex ((convex_lpBall_iff 1 one_pos).mpr le_rfl)]
    norm_num
  · rw [ce_lpBall (by norm_num) (by norm_num)]
    have h6 : (2 : ℝ) / (1 / 3) = (5 : ℕ) + 1 := by norm_num
    have h3 : (1 : ℝ) / (1 / 3) = (2 : ℕ) + 1 := by norm_num
    rw [h3, h6, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
    norm_num

end ConvexityMeasure

end Papers.arxiv_2306_02041

end
