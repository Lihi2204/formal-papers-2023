module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Douzal and Ferdinand Jacobé de
   Naurois, "Continuous Convexity Measures", arXiv:2306.02041 (v1),
   https://arxiv.org/abs/2306.02041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02041.LpBallsExtremal

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Segment-Containment Probability `prob` on $\ell^p(\mathbb{R}^2)$ Unit Balls

This companion module to `Papers.arxiv-2306.02041.LpBalls` and
`Papers.arxiv-2306.02041.LpBallsExtremal` formalizes the segment-containment probability
$m_{\mathrm{prob}}$ from Section 4.2 and Table 1 of Abel Douzal and Ferdinand Jacobé de Naurois,
*Continuous Convexity Measures* (arXiv:2306.02041v1) on the $\ell^p(\mathbb{R}^2)$ unit balls
$L_p = \{(x, y) \in \mathbb{R}^2 : |x|^p + |y|^p \le 1\}$.

## Main declarations

- `ConvexityMeasure.prob_lpBall_one`: $m_{\mathrm{prob}}(L_1) = 1$.
- `ConvexityMeasure.prob_lpBall_lt_one`: $m_{\mathrm{prob}}(L_p) < 1$ for $0 < p < 1$.
- `ConvexityMeasure.tendsto_prob_lpBall_zero`: $m_{\mathrm{prob}}(L_p) \to 0$ as $p \to 0^+$.
- `ConvexityMeasure.erratum_prob_lpBall_limit_witness`: refutes the claimed limit
  $\lim_{p \to 0^+} m_{\mathrm{prob}}(L_p) = 1/2$.

## Source correspondence

References to arXiv:2306.02041v1 (`main_eng.tex`):
- Section 4.2 (line 329) and Table 1 (line 426): behavior and non-monotonicity of
  $m_{\mathrm{prob}}$ on $\ell^p$-balls.

## Formalization Notes

- Section 4.2 (line 329): counterexample refuting $\lim_{p \to 0^+} m_{\mathrm{prob}}(L_p) = 1/2$
  by proving $m_{\mathrm{prob}}(L_p) \to 0$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace ProbabilityTheory
open scoped TopologicalSpace.NonemptyCompacts ENNReal NNReal Pointwise Topology
open scoped TopologicalSpace.NonemptyCompacts

namespace Papers.arxiv_2306_02041

namespace ConvexityMeasure

private noncomputable def lpEquivProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_lpEquivProd :
    MeasurePreserving lpEquivProd volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-! ### Part 8: `prob` on `lpBall` -/

/-- Exact value `prob (lpBall 1 one_pos).1 = 1` from convexity. -/
theorem prob_lpBall_one :
    prob (lpBall 1 one_pos).1 = 1 :=
  prob_eq_one_of_convex ((convex_lpBall_iff 1 one_pos).mpr le_rfl)
    (by rw [volumeReal_lpBall_one]; positivity)

/-- Strict upper bound `prob (lpBall p hp).1 < 1` for `0 < p < 1`. -/
theorem prob_lpBall_lt_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    prob (lpBall p hp).1 < 1 := by
  let L : Set (EuclideanSpace ℝ (Fin 2)) := (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2)))
  have h1p : 1 < 1 / p := one_lt_one_div hp hp1
  have hhalf_lt : (1 / 2 : ℝ) ^ (1 / p) < 1 / 2 :=
    (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h1p).trans_eq (by norm_num)
  let r : ℝ := (1 + 2 * (1 / 2 : ℝ) ^ (1 / p)) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hr_half : (1 / 2 : ℝ) ^ (1 / p) < r / 2 := by dsimp [r]; linarith
  let w0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 r
  let w1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 r
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ^ p + |x 1| ^ p < 1}
  have hV_open : IsOpen V := by
    refine isOpen_lt ?_ continuous_const
    have hc (i : Fin 2) : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x i| ^ p) :=
      (continuous_abs.comp (PiLp.continuous_apply 2 _ i)).rpow_const fun _ ↦ Or.inr hp.le
    exact (hc 0).add (hc 1)
  have hVL : V ⊆ L := fun _ hx ↦ by rw [SetLike.mem_coe, mem_lpBall]; exact hx.le
  let U : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (V ×ˢ V) \ segmentPairSet L
  have hU_open : IsOpen U :=
    (hV_open.prod hV_open).sdiff (isClosed_segmentPairSet (lpBall p hp).isCompact.isClosed)
  have hwU : (w0, w1) ∈ U := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [V, Set.mem_ofPred_eq, w0, PiLp.single_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, abs_zero, Real.zero_rpow hp.ne', add_zero, abs_of_pos hr_pos]
      exact Real.rpow_lt_one hr_pos.le hr_lt hp
    · simp only [V, Set.mem_ofPred_eq, w1, PiLp.single_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, abs_zero, Real.zero_rpow hp.ne', zero_add, abs_of_pos hr_pos]
      exact Real.rpow_lt_one hr_pos.le hr_lt hp
    · intro hseg
      rw [mem_segmentPairSet] at hseg
      have hmid : (1 / 2 : ℝ) • w0 + (1 / 2 : ℝ) • w1 ∈ L :=
        hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      rw [SetLike.mem_coe, mem_lpBall] at hmid
      have h0 : ((1 / 2 : ℝ) • w0 + (1 / 2 : ℝ) • w1) 0 = r / 2 := by simp [w0, w1]; ring
      have h1 : ((1 / 2 : ℝ) • w0 + (1 / 2 : ℝ) • w1) 1 = r / 2 := by simp [w0, w1]; ring
      rw [h0, h1, abs_of_pos (by positivity : 0 < r / 2)] at hmid
      have hgt : 1 / 2 < (r / 2) ^ p := by
        calc (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp.ne', Real.rpow_one]
          _ < (r / 2) ^ p := Real.rpow_lt_rpow (by positivity) hr_half hp
      linarith
  have hU_sub : U ⊆ L ×ˢ L := fun _ h ↦ ⟨hVL h.1.1, hVL h.1.2⟩
  let μ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (volume.restrict L).prod (volume.restrict L)
  have hμU : 0 < μ U := by
    rw [show μ = (volume.prod volume).restrict (L ×ˢ L) from Measure.prod_restrict L L,
      Measure.restrict_apply hU_open.measurableSet, inter_eq_self_of_subset_left hU_sub]
    exact hU_open.measure_pos (volume.prod volume) ⟨(w0, w1), hwU⟩
  have hμ_univ : μ Set.univ = volume L * volume L := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
  have hμ_top : μ Set.univ < ⊤ := by
    rw [hμ_univ]
    exact ENNReal.mul_lt_top (lpBall p hp).isCompact.measure_lt_top
      (lpBall p hp).isCompact.measure_lt_top
  have hμ_lt : μ (segmentPairSet L) < μ Set.univ := by
    calc μ (segmentPairSet L) < μ (segmentPairSet L) + μ U :=
          ENNReal.lt_add_right (ne_top_of_le_ne_top hμ_top.ne (measure_mono (Set.subset_univ _)))
            hμU.ne'
      _ ≤ μ Set.univ := by
          rw [← measure_union disjoint_sdiff_self_right hU_open.measurableSet]
          exact measure_mono (Set.subset_univ _)
  have hvol_pos : 0 < volume.real L := by
    have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨0, by simp [V, hp.ne']⟩
    exact ENNReal.toReal_pos (hV_pos.trans_le (measure_mono hVL)).ne'
      (lpBall p hp).isCompact.measure_lt_top.ne
  rw [prob_def, div_lt_one (pow_pos hvol_pos 2)]
  change (μ (segmentPairSet L)).toReal < (volume.real L) ^ 2
  have hμ_univ_real : (μ Set.univ).toReal = (volume.real L) ^ 2 := by
    rw [hμ_univ, ENNReal.toReal_mul, ← Measure.real, sq]
  rw [← hμ_univ_real]
  exact ENNReal.toReal_strict_mono hμ_top.ne hμ_lt

private lemma abs_mul_le_two_rpow_neg {p : ℝ} (hp : 0 < p) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2)))) :
    |z 0| * |z 1| ≤ 2 ^ (-2 / p) := by
  rw [SetLike.mem_coe, mem_lpBall] at hz
  have hsum_sq : (|z 0| ^ p + |z 1| ^ p) ^ 2 ≤ 1 := by
    nlinarith [hz, Real.rpow_nonneg (abs_nonneg (z 0)) p, Real.rpow_nonneg (abs_nonneg (z 1)) p]
  have h4prod : 4 * (|z 0| * |z 1|) ^ p ≤ 1 := by
    rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    nlinarith [sq_nonneg (|z 0| ^ p - |z 1| ^ p), hsum_sq]
  have hpow : (|z 0| * |z 1|) ^ p ≤ 1 / 4 := by linarith
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow (one_div_pos.mpr hp).le
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one] at hr
  refine hr.trans_eq ?_
  rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
  congr 1; ring

private lemma abs_lin_comb_lt {u v c₁ c₂ d₁ d₂ M t : ℝ}
    (hc : c₁ + c₂ ≤ 7) (hu : |u| < M / 10) (hv : |v| < M / 10)
    (heq : d₁ * u + d₂ * v = t) (hd₁ : |d₁| = c₁) (hd₂ : |d₂| = c₂) :
    |t| < (7 : ℝ) / 10 * M := by
  have hc₁ : 0 ≤ c₁ := hd₁ ▸ abs_nonneg d₁
  have hc₂ : 0 ≤ c₂ := hd₂ ▸ abs_nonneg d₂
  rw [← heq]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, hd₁, hd₂]
  have h1 : c₁ * |u| + c₂ * |v| ≤ (c₁ + c₂) * max |u| |v| := by
    have hmax : |u| ≤ max |u| |v| ∧ |v| ≤ max |u| |v| := ⟨le_max_left _ _, le_max_right _ _⟩
    nlinarith
  have h2 : max |u| |v| < M / 10 := max_lt hu hv
  have h3 : (c₁ + c₂) * max |u| |v| ≤ 7 * max |u| |v| :=
    mul_le_mul_of_nonneg_right hc (le_max_of_le_left (abs_nonneg u))
  linarith

private lemma three_point_not_both_small (a b : ℝ) :
    ¬ (|(1 - 1 / 5 : ℝ) * a + (1 / 5) * b| < max |a| |b| / 10 ∧
       |(1 - 2 / 5 : ℝ) * a + (2 / 5) * b| < max |a| |b| / 10) ∧
    ¬ (|(1 - 1 / 5 : ℝ) * a + (1 / 5) * b| < max |a| |b| / 10 ∧
       |(1 - 3 / 5 : ℝ) * a + (3 / 5) * b| < max |a| |b| / 10) ∧
    ¬ (|(1 - 2 / 5 : ℝ) * a + (2 / 5) * b| < max |a| |b| / 10 ∧
       |(1 - 3 / 5 : ℝ) * a + (3 / 5) * b| < max |a| |b| / 10) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h3⟩ ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩
  · have ha := abs_lin_comb_lt (c₁ := 2) (c₂ := 1) (by norm_num) h1 h2
      (by ring : 2 * ((1 - 1 / 5 : ℝ) * a + 1 / 5 * b) +
        (-1) * ((1 - 2 / 5 : ℝ) * a + 2 / 5 * b) = a) (by norm_num) (by norm_num)
    have hb := abs_lin_comb_lt (c₁ := 3) (c₂ := 4) (by norm_num) h1 h2
      (by ring : (-3) * ((1 - 1 / 5 : ℝ) * a + 1 / 5 * b) +
        4 * ((1 - 2 / 5 : ℝ) * a + 2 / 5 * b) = b) (by norm_num) (by norm_num)
    have : max |a| |b| < 7 / 10 * max |a| |b| := max_lt ha hb
    nlinarith [le_max_left |a| |b|, abs_nonneg a]
  · have ha := abs_lin_comb_lt (c₁ := 3 / 2) (c₂ := 1 / 2) (by norm_num) h1 h3
      (by ring : (3 / 2 : ℝ) * ((1 - 1 / 5 : ℝ) * a + 1 / 5 * b) +
        (-(1 / 2)) * ((1 - 3 / 5 : ℝ) * a + 3 / 5 * b) = a) (by norm_num) (by norm_num)
    have hb := abs_lin_comb_lt (c₁ := 1) (c₂ := 2) (by norm_num) h1 h3
      (by ring : (-1 : ℝ) * ((1 - 1 / 5 : ℝ) * a + 1 / 5 * b) +
        2 * ((1 - 3 / 5 : ℝ) * a + 3 / 5 * b) = b) (by norm_num) (by norm_num)
    have : max |a| |b| < 7 / 10 * max |a| |b| := max_lt ha hb
    nlinarith [le_max_left |a| |b|, abs_nonneg a]
  · have ha := abs_lin_comb_lt (c₁ := 3) (c₂ := 2) (by norm_num) h2 h3
      (by ring : 3 * ((1 - 2 / 5 : ℝ) * a + 2 / 5 * b) +
        (-2) * ((1 - 3 / 5 : ℝ) * a + 3 / 5 * b) = a) (by norm_num) (by norm_num)
    have hb := abs_lin_comb_lt (c₁ := 2) (c₂ := 3) (by norm_num) h2 h3
      (by ring : (-2 : ℝ) * ((1 - 2 / 5 : ℝ) * a + 2 / 5 * b) +
        3 * ((1 - 3 / 5 : ℝ) * a + 3 / 5 * b) = b) (by norm_num) (by norm_num)
    have : max |a| |b| < 7 / 10 * max |a| |b| := max_lt ha hb
    nlinarith [le_max_left |a| |b|, abs_nonneg a]

private lemma prob_three_point_coord_bound {p : ℝ} (hp : 0 < p)
    {x y : EuclideanSpace ℝ (Fin 2)} (hseg : (x, y) ∈ segmentPairSet (lpBall p hp : Set _)) :
    |x 0| * |y 1| ≤ 100 * 2 ^ (-2 / p) ∧ |x 1| * |y 0| ≤ 100 * 2 ^ (-2 / p) := by
  rw [mem_segmentPairSet] at hseg
  let good0 (t : ℝ) : Prop := max |x 0| |y 0| / 10 ≤ |(1 - t) * x 0 + t * y 0|
  let good1 (t : ℝ) : Prop := max |x 1| |y 1| / 10 ≤ |(1 - t) * x 1 + t * y 1|
  have hpair0 := three_point_not_both_small (x 0) (y 0)
  have hpair1 := three_point_not_both_small (x 1) (y 1)
  have hex : ∃ t ∈ ({1 / 5, 2 / 5, 3 / 5} : Set ℝ), good0 t ∧ good1 t := by
    by_cases h1 : good0 (1 / 5) ∧ good1 (1 / 5)
    · exact ⟨1 / 5, by simp, h1⟩
    by_cases h2 : good0 (2 / 5) ∧ good1 (2 / 5)
    · exact ⟨2 / 5, by simp, h2⟩
    refine ⟨3 / 5, by simp, ?_, ?_⟩
    · by_contra g3
      have g01 : good0 (1 / 5) := by
        by_contra ng; exact hpair0.2.1 ⟨not_le.mp ng, not_le.mp g3⟩
      have g02 : good0 (2 / 5) := by
        by_contra ng; exact hpair0.2.2 ⟨not_le.mp ng, not_le.mp g3⟩
      exact hpair1.1 ⟨not_le.mp fun hb1 ↦ h1 ⟨g01, hb1⟩, not_le.mp fun hb2 ↦ h2 ⟨g02, hb2⟩⟩
    · by_contra g3
      have g11 : good1 (1 / 5) := by
        by_contra ng; exact hpair1.2.1 ⟨not_le.mp ng, not_le.mp g3⟩
      have g12 : good1 (2 / 5) := by
        by_contra ng; exact hpair1.2.2 ⟨not_le.mp ng, not_le.mp g3⟩
      exact hpair0.1 ⟨not_le.mp fun ha1 ↦ h1 ⟨ha1, g11⟩, not_le.mp fun ha2 ↦ h2 ⟨ha2, g12⟩⟩
  rcases hex with ⟨t, ht, h0, h1⟩
  have ht01 : 0 ≤ t ∧ t ≤ 1 := by rcases ht with rfl | rfl | rfl <;> norm_num
  have hzL : (1 - t) • x + t • y ∈ (lpBall p hp : Set _) :=
    hseg ⟨1 - t, t, sub_nonneg.mpr ht01.2, ht01.1, by ring, rfl⟩
  have hz := abs_mul_le_two_rpow_neg hp hzL
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz
  have hx0 : |x 0| / 10 ≤ |(1 - t) * x 0 + t * y 0| :=
    le_trans (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)) h0
  have hy0 : |y 0| / 10 ≤ |(1 - t) * x 0 + t * y 0| :=
    le_trans (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)) h0
  have hx1 : |x 1| / 10 ≤ |(1 - t) * x 1 + t * y 1| :=
    le_trans (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)) h1
  have hy1 : |y 1| / 10 ≤ |(1 - t) * x 1 + t * y 1| :=
    le_trans (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)) h1
  constructor
  · have hprod : (|x 0| / 10) * (|y 1| / 10) ≤ 2 ^ (-2 / p) :=
      (mul_le_mul hx0 hy1 (by positivity) (abs_nonneg _)).trans hz
    linarith
  · have hprod : (|y 0| / 10) * (|x 1| / 10) ≤ 2 ^ (-2 / p) :=
      (mul_le_mul hy0 hx1 (by positivity) (abs_nonneg _)).trans hz
    linarith

private lemma lpBall_prod_slice_Icc {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    {y : ℝ | |x| ^ p + |y| ^ p ≤ 1} =
      Icc (-((1 - |x| ^ p) ^ (1 / p))) ((1 - |x| ^ p) ^ (1 / p)) := by
  have hx1p : |x| ^ p < 1 := Real.rpow_lt_one (abs_nonneg x) (abs_lt.mpr hx) hp
  ext y; simp only [Set.mem_ofPred_eq, mem_Icc]
  rw [← le_sub_iff_add_le', ← abs_le]
  constructor
  · intro hy
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg y) p) hy (one_div_pos.mpr hp).le
    rwa [← Real.rpow_mul (abs_nonneg y), mul_one_div_cancel hp.ne', Real.rpow_one] at hrp
  · intro hy
    have hrp := Real.rpow_le_rpow (abs_nonneg y) hy hp.le
    rwa [← Real.rpow_mul (sub_nonneg.mpr hx1p.le), one_div_mul_cancel hp.ne',
      Real.rpow_one] at hrp

private lemma volume_lpBall_prod_slice_outer {p : ℝ} (hp : 0 < p) {x : ℝ}
    (hx : x ∉ Ioo (-1 : ℝ) 1) : volume {y : ℝ | |x| ^ p + |y| ^ p ≤ 1} = 0 := by
  have hge : 1 ≤ |x| := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with h | h
    · exact le_trans (by linarith) (neg_le_abs x)
    · exact le_trans h (le_abs_self x)
  rcases eq_or_lt_of_le hge with h1 | h1
  · refine measure_mono_null (fun y hy ↦ ?_) (measure_singleton (0 : ℝ))
    simp only [Set.mem_ofPred_eq, ← h1, Real.one_rpow] at hy
    have hy0 : |y| ^ p = 0 := le_antisymm (by linarith) (Real.rpow_nonneg (abs_nonneg y) p)
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg y) hp.ne').mp hy0)
  · have hxp : 1 < |x| ^ p := Real.one_lt_rpow h1 hp
    have hemp : {y : ℝ | |x| ^ p + |y| ^ p ≤ 1} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [Real.rpow_nonneg (abs_nonneg y) p]
    rw [hemp, measure_empty]

private lemma volume_lpBall_thin {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    volume {x ∈ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) |
        |x 1| ≤ ε * (1 - |x 0| ^ p) ^ (1 / p)} =
      ENNReal.ofReal ε * volume (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) := by
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | |z.1| ^ p + |z.2| ^ p ≤ 1}
  let B : Set (ℝ × ℝ) := {z ∈ S | |z.2| ≤ ε * (1 - |z.1| ^ p) ^ (1 / p)}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hp.le).add
      ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hp.le))
      continuous_const).measurableSet
  have hB_meas : MeasurableSet B := hS_meas.inter (isClosed_le (continuous_abs.comp continuous_snd)
    (continuous_const.mul (Continuous.rpow_const (continuous_const.sub
      ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hp.le))
      fun _ ↦ Or.inr (by positivity)))).measurableSet
  have hpreS : lpEquivProd ⁻¹' S = (lpBall p hp : Set _) := by
    ext x; simp [lpEquivProd, S, mem_lpBall]
  have hpreB : lpEquivProd ⁻¹' B =
      {x ∈ (lpBall p hp : Set _) | |x 1| ≤ ε * (1 - |x 0| ^ p) ^ (1 / p)} := by
    ext x; simp [lpEquivProd, B, S, mem_lpBall]
  rw [← hpreB, ← hpreS, measurePreserving_lpEquivProd.measure_preimage hB_meas.nullMeasurableSet,
    measurePreserving_lpEquivProd.measure_preimage hS_meas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hB_meas, Measure.prod_apply hS_meas,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hS_meas)]
  refine lintegral_congr fun x ↦ ?_
  change volume {y : ℝ | (x, y) ∈ B} = ENNReal.ofReal ε * volume {y : ℝ | (x, y) ∈ S}
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · have hS_slice := lpBall_prod_slice_Icc hp hx
    have hR : 0 ≤ (1 - |x| ^ p) ^ (1 / p) := Real.rpow_nonneg (sub_nonneg.mpr
      (Real.rpow_le_one (abs_nonneg x) (abs_lt.mpr hx).le hp.le)) _
    have hB_slice : {y : ℝ | (x, y) ∈ B} =
        Icc (-(ε * (1 - |x| ^ p) ^ (1 / p))) (ε * (1 - |x| ^ p) ^ (1 / p)) := by
      ext y; simp only [B, Set.mem_ofPred_eq, mem_Icc, ← abs_le]
      refine ⟨fun h ↦ h.2, fun hy ↦ ⟨?_, hy⟩⟩
      change y ∈ {y' : ℝ | |x| ^ p + |y'| ^ p ≤ 1}
      rw [hS_slice, mem_Icc, ← abs_le]
      exact hy.trans (mul_le_of_le_one_left hR hε1)
    rw [hB_slice, show {y : ℝ | (x, y) ∈ S} = {y : ℝ | |x| ^ p + |y| ^ p ≤ 1} from rfl,
      hS_slice, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul hε]
    congr 1; ring
  · have hS0 : volume {y : ℝ | (x, y) ∈ S} = 0 := volume_lpBall_prod_slice_outer hp hx
    rw [measure_mono_null (fun _ h ↦ And.left h) hS0, hS0, mul_zero]

private lemma integral_Ioo_one_sub_rpow_eq {p : ℝ} (hp : 0 < p) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (_hr₂ : r₂ ≤ 1) :
    ∫ x in Ioo (r₁ ^ (1 / p)) (r₂ ^ (1 / p)), (1 - x ^ p) ^ (1 / p) =
      (1 / p) * ∫ u in Ioo r₁ r₂, u ^ (1 / p - 1) * (1 - u) ^ (1 / p) := by
  have himg : (· ^ p) '' Ioo (r₁ ^ (1 / p)) (r₂ ^ (1 / p)) = Ioo r₁ r₂ := by
    ext u; constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hx0 : 0 < x := lt_of_le_of_lt (Real.rpow_nonneg hr₁ _) hx1
      refine ⟨?_, ?_⟩
      · calc r₁ = (r₁ ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul hr₁, one_div_mul_cancel hp.ne', Real.rpow_one]
          _ < x ^ p := Real.rpow_lt_rpow (Real.rpow_nonneg hr₁ _) hx1 hp
      · calc x ^ p < (r₂ ^ (1 / p)) ^ p := Real.rpow_lt_rpow hx0.le hx2 hp
          _ = r₂ := by
              rw [← Real.rpow_mul (hr₁.trans hr₁₂), one_div_mul_cancel hp.ne', Real.rpow_one]
    · rintro ⟨hu1, hu2⟩
      have hu0 : 0 < u := lt_of_le_of_lt hr₁ hu1
      refine ⟨u ^ (1 / p), ⟨Real.rpow_lt_rpow hr₁ hu1 (one_div_pos.mpr hp),
        Real.rpow_lt_rpow hu0.le hu2 (one_div_pos.mpr hp)⟩, ?_⟩
      change (u ^ (1 / p)) ^ p = u
      rw [← Real.rpow_mul hu0.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hderiv : ∀ x ∈ Ioo (r₁ ^ (1 / p)) (r₂ ^ (1 / p)),
      HasDerivWithinAt (· ^ p) (p * x ^ (p - 1)) (Ioo (r₁ ^ (1 / p)) (r₂ ^ (1 / p))) x :=
    fun x hx ↦ by
      have hx0 : 0 < x := lt_of_le_of_lt (Real.rpow_nonneg hr₁ _) hx.1
      simpa using (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).hasDerivWithinAt
  have hinj : Set.InjOn (· ^ p) (Ioo (r₁ ^ (1 / p)) (r₂ ^ (1 / p))) :=
    fun x hx y hy hxy ↦ by
      have hx0 : 0 ≤ x := (lt_of_le_of_lt (Real.rpow_nonneg hr₁ _) hx.1).le
      have hy0 : 0 ≤ y := (lt_of_le_of_lt (Real.rpow_nonneg hr₁ _) hy.1).le
      have h := congrArg (· ^ (1 / p)) hxy
      change (x ^ p) ^ (1 / p) = (y ^ p) ^ (1 / p) at h
      rwa [← Real.rpow_mul hx0, ← Real.rpow_mul hy0, mul_one_div_cancel hp.ne',
        Real.rpow_one, Real.rpow_one] at h
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hderiv hinj (fun u : ℝ ↦ u ^ (1 / p - 1) * (1 - u) ^ (1 / p))
  rw [himg] at hchg
  have hcongr : ∫ x in Ioo (r₁ ^ (1 / p)) (r₂ ^ (1 / p)),
      |p * x ^ (p - 1)| • ((x ^ p) ^ (1 / p - 1) * (1 - x ^ p) ^ (1 / p)) =
      p * ∫ x in Ioo (r₁ ^ (1 / p)) (r₂ ^ (1 / p)), (1 - x ^ p) ^ (1 / p) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : 0 < x := lt_of_le_of_lt (Real.rpow_nonneg hr₁ _) hx.1
    rw [smul_eq_mul, abs_of_pos (mul_pos hp (Real.rpow_pos_of_pos hx0 _)),
      ← Real.rpow_mul hx0.le, show p * (1 / p - 1) = 1 - p by field_simp]
    calc (p * x ^ (p - 1)) * (x ^ (1 - p) * (1 - x ^ p) ^ (1 / p))
        = p * ((x ^ (p - 1) * x ^ (1 - p)) * (1 - x ^ p) ^ (1 / p)) := by ring
      _ = p * (1 * (1 - x ^ p) ^ (1 / p)) := by
          rw [← Real.rpow_add hx0, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero]
      _ = p * (1 - x ^ p) ^ (1 / p) := by ring
  rw [hcongr] at hchg
  have hdiv := congrArg ((1 / p) * ·) hchg.symm
  change (1 / p) * (p * ∫ x in Ioo (r₁ ^ (1 / p)) (r₂ ^ (1 / p)), (1 - x ^ p) ^ (1 / p)) =
    (1 / p) * ∫ u in Ioo r₁ r₂, u ^ (1 / p - 1) * (1 - u) ^ (1 / p) at hdiv
  rwa [← mul_assoc, one_div_mul_cancel hp.ne', one_mul] at hdiv

private lemma prod_rpow_exp_bound {a δ u C : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hu0 : 0 < u)
    (hu1 : u < 1) (huC : u ^ (-1 : ℝ) ≤ C) (hdist : δ ≤ |u - 1 / 2|) :
    u ^ (a - 1) * (1 - u) ^ a ≤ C * (4 : ℝ) ^ (-a) * Real.exp (-4 * a * δ * |u - 1 / 2|) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hprod_le : u * (1 - u) ≤ (1 / 4 : ℝ) * Real.exp (-4 * δ * |u - 1 / 2|) := by
    have hid : u * (1 - u) = (1 / 4 : ℝ) * (1 - 4 * |u - 1 / 2| ^ 2) := by
      rw [sq_abs]; ring
    have hexp1 : 1 - 4 * |u - 1 / 2| ^ 2 ≤ Real.exp (-4 * |u - 1 / 2| ^ 2) := by
      linarith [Real.add_one_le_exp (-4 * |u - 1 / 2| ^ 2)]
    have hexp2 : Real.exp (-4 * |u - 1 / 2| ^ 2) ≤ Real.exp (-4 * δ * |u - 1 / 2|) := by
      rw [Real.exp_le_exp]
      have hsq_ge : δ * |u - 1 / 2| ≤ |u - 1 / 2| ^ 2 := by nlinarith [abs_nonneg (u - 1 / 2)]
      nlinarith
    rw [hid]
    exact mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by positivity)
  have hrpow_le : (u * (1 - u)) ^ a ≤ (4 : ℝ) ^ (-a) * Real.exp (-4 * a * δ * |u - 1 / 2|) := by
    calc (u * (1 - u)) ^ a
        ≤ ((1 / 4 : ℝ) * Real.exp (-4 * δ * |u - 1 / 2|)) ^ a :=
          Real.rpow_le_rpow (mul_nonneg hu0.le h1u.le) hprod_le ha.le
      _ = (4 : ℝ) ^ (-a) * Real.exp (-4 * a * δ * |u - 1 / 2|) := by
          rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
            show (1 / 4 : ℝ) ^ a = (4 : ℝ) ^ (-a) by
              rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)],
            ← Real.exp_mul]
          congr 2; ring
  have hsplit : u ^ (a - 1) * (1 - u) ^ a = u ^ (-1 : ℝ) * (u * (1 - u)) ^ a := by
    rw [Real.mul_rpow hu0.le h1u.le, ← mul_assoc, ← Real.rpow_add hu0,
      show -1 + a = a - 1 by ring]
  rw [hsplit]
  calc u ^ (-1 : ℝ) * (u * (1 - u)) ^ a
      ≤ C * ((4 : ℝ) ^ (-a) * Real.exp (-4 * a * δ * |u - 1 / 2|)) :=
        mul_le_mul huC hrpow_le (Real.rpow_nonneg (mul_nonneg hu0.le h1u.le) _)
          (le_trans (Real.rpow_nonneg hu0.le _) huC)
    _ = C * (4 : ℝ) ^ (-a) * Real.exp (-4 * a * δ * |u - 1 / 2|) := by ring

private lemma integral_tail_beta_le {a δ : ℝ} (ha4 : 4 ≤ a) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    (∫ u in Ioo 0 (1 / 2 - δ), u ^ (a - 1) * (1 - u) ^ a) +
      (∫ u in Ioo (1 / 2 + δ) 1, u ^ (a - 1) * (1 - u) ^ a) ≤
      (5 / (4 * a) + 3 / (2 * a * δ)) * (4 : ℝ) ^ (-a) := by
  have ha_pos : 0 < a := by linarith
  have hg_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ a) volume 0 1 := by
    have h := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := a) (b := a + 1)
      ha_pos (by linarith) (u := 0) (v := 1) (by simp) (by simp)
    simpa [add_sub_cancel_right] using h
  have hlo14 : (1 / 4 : ℝ) ≤ 1 / 2 - δ := by linarith
  have hhi34 : (1 / 2 : ℝ) + δ ≤ 3 / 4 := by linarith
  have hint_sub {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hr12 : r₁ ≤ r₂) (hr2 : r₂ ≤ 1) :
      IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ a) volume r₁ r₂ :=
    hg_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact ⟨hr1, hr12.trans hr2⟩)
      (by rw [uIcc_of_le zero_le_one]; exact ⟨hr1.trans hr12, hr2⟩))
  have h1 : ∫ u in (0 : ℝ)..(1 / 4), u ^ (a - 1) * (1 - u) ^ a ≤ (1 / a) * (4 : ℝ) ^ (-a) := by
    have hle : ∫ u in (0 : ℝ)..(1 / 4), u ^ (a - 1) * (1 - u) ^ a ≤
        ∫ u in (0 : ℝ)..(1 / 4), u ^ (a - 1) :=
      intervalIntegral.integral_mono_on (by norm_num) (hint_sub le_rfl (by norm_num) (by norm_num))
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun u ⟨hu0, hu14⟩ ↦
          mul_le_of_le_one_right (Real.rpow_nonneg hu0 _)
            (Real.rpow_le_one (by linarith) (by linarith) ha_pos.le)
    refine hle.trans_eq ?_
    rw [integral_rpow (Or.inl (by linarith)), show a - 1 + 1 = a by ring,
      Real.zero_rpow ha_pos.ne', sub_zero,
      show (1 / 4 : ℝ) ^ a = (4 : ℝ) ^ (-a) by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]]
    ring
  have h2 : ∫ u in (1 / 4 : ℝ)..(1 / 2 - δ), u ^ (a - 1) * (1 - u) ^ a ≤
      (1 / (a * δ)) * (4 : ℝ) ^ (-a) := by
    have hle : ∫ u in (1 / 4 : ℝ)..(1 / 2 - δ), u ^ (a - 1) * (1 - u) ^ a ≤
        ∫ u in (1 / 4 : ℝ)..(1 / 2 - δ),
          4 * (4 : ℝ) ^ (-a) * Real.exp (-4 * a * δ * (1 / 2 - u)) := by
      refine intervalIntegral.integral_mono_on hlo14 (hint_sub (by norm_num) hlo14 (by linarith))
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u ⟨hu1, hu2⟩ ↦ ?_
      have hu_pos : 0 < u := by linarith
      have hu_lt1 : u < 1 := by linarith
      have hu_inv : u ^ (-1 : ℝ) ≤ 4 := by
        rw [Real.rpow_neg_one]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have hdist : δ ≤ |u - 1 / 2| := by rw [abs_of_neg (by linarith)]; linarith
      have hbd := prod_rpow_exp_bound ha_pos hδ hu_pos hu_lt1 hu_inv hdist
      rwa [abs_of_neg (by linarith), neg_sub] at hbd
    have hderiv : ∀ t ∈ uIcc (1 / 4 : ℝ) (1 / 2 - δ),
        HasDerivAt (fun s ↦ 1 / (4 * a * δ) * Real.exp (-(4 * a * δ) * (1 / 2 - s)))
          (Real.exp (-(4 * a * δ) * (1 / 2 - t))) t := fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ -(4 * a * δ) * (1 / 2 - s)) (4 * a * δ) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
        convert h1.const_mul (-(4 * a * δ)) using 1; ring
      have hcomp := (Real.hasDerivAt_exp (-(4 * a * δ) * (1 / 2 - t))).comp t hd
      have hmuld := hcomp.const_mul (1 / (4 * a * δ))
      have hne : 4 * a * δ ≠ 0 := by positivity
      have hval : 1 / (4 * a * δ) * (Real.exp (-(4 * a * δ) * (1 / 2 - t)) * (4 * a * δ)) =
          Real.exp (-(4 * a * δ) * (1 / 2 - t)) := by field_simp [hne]
      rw [hval] at hmuld
      exact hmuld
    have hexp_int : ∫ u in (1 / 4 : ℝ)..(1 / 2 - δ), Real.exp (-(4 * a * δ) * (1 / 2 - u)) ≤
        1 / (4 * a * δ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hexp1 : Real.exp (-(4 * a * δ) * (1 / 2 - (1 / 2 - δ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [mul_pos ha_pos hδ]
      have hnn : 0 ≤ 1 / (4 * a * δ) * Real.exp (-(4 * a * δ) * (1 / 2 - 1 / 4)) := by positivity
      calc 1 / (4 * a * δ) * Real.exp (-(4 * a * δ) * (1 / 2 - (1 / 2 - δ))) -
            1 / (4 * a * δ) * Real.exp (-(4 * a * δ) * (1 / 2 - 1 / 4))
          ≤ 1 / (4 * a * δ) * 1 - 0 :=
            sub_le_sub (mul_le_mul_of_nonneg_left hexp1 (by positivity)) hnn
        _ = 1 / (4 * a * δ) := by ring
    have hmul : ∫ u in (1 / 4 : ℝ)..(1 / 2 - δ),
        4 * (4 : ℝ) ^ (-a) * Real.exp (-4 * a * δ * (1 / 2 - u)) =
        (4 * (4 : ℝ) ^ (-a)) * ∫ u in (1 / 4 : ℝ)..(1 / 2 - δ),
          Real.exp (-(4 * a * δ) * (1 / 2 - u)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show -4 * a * δ * (1 / 2 - u) = -(4 * a * δ) * (1 / 2 - u) by ring]
    rw [hmul] at hle
    calc ∫ u in (1 / 4 : ℝ)..(1 / 2 - δ), u ^ (a - 1) * (1 - u) ^ a
        ≤ (4 * (4 : ℝ) ^ (-a)) * (1 / (4 * a * δ)) :=
          hle.trans (mul_le_mul_of_nonneg_left hexp_int (by positivity))
      _ = (1 / (a * δ)) * (4 : ℝ) ^ (-a) := by field_simp
  have h3 : ∫ u in (1 / 2 + δ)..(3 / 4 : ℝ), u ^ (a - 1) * (1 - u) ^ a ≤
      (1 / (2 * a * δ)) * (4 : ℝ) ^ (-a) := by
    have hle : ∫ u in (1 / 2 + δ)..(3 / 4 : ℝ), u ^ (a - 1) * (1 - u) ^ a ≤
        ∫ u in (1 / 2 + δ)..(3 / 4 : ℝ),
          2 * (4 : ℝ) ^ (-a) * Real.exp (-4 * a * δ * (u - 1 / 2)) := by
      refine intervalIntegral.integral_mono_on hhi34 (hint_sub (by linarith) hhi34 (by norm_num))
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u ⟨hu1, hu2⟩ ↦ ?_
      have hu_pos : 0 < u := by linarith
      have hu_lt1 : u < 1 := by linarith
      have hu_inv : u ^ (-1 : ℝ) ≤ 2 := by
        rw [Real.rpow_neg_one]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have hdist : δ ≤ |u - 1 / 2| := by rw [abs_of_nonneg (by linarith)]; linarith
      have hbd := prod_rpow_exp_bound ha_pos hδ hu_pos hu_lt1 hu_inv hdist
      rwa [abs_of_nonneg (by linarith)] at hbd
    have hderiv : ∀ t ∈ uIcc (1 / 2 + δ) (3 / 4 : ℝ),
        HasDerivAt (fun s ↦ -(1 / (4 * a * δ)) * Real.exp (-(4 * a * δ) * (s - 1 / 2)))
          (Real.exp (-(4 * a * δ) * (t - 1 / 2))) t := fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ -(4 * a * δ) * (s - 1 / 2)) (-(4 * a * δ)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s - (1 / 2 : ℝ)) 1 t := by
          simpa using (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
        convert h1.const_mul (-(4 * a * δ)) using 1; ring
      have hcomp := (Real.hasDerivAt_exp (-(4 * a * δ) * (t - 1 / 2))).comp t hd
      have hmuld := hcomp.const_mul (-(1 / (4 * a * δ)))
      have hne : 4 * a * δ ≠ 0 := by positivity
      have hval : -(1 / (4 * a * δ)) * (Real.exp (-(4 * a * δ) * (t - 1 / 2)) * -(4 * a * δ)) =
          Real.exp (-(4 * a * δ) * (t - 1 / 2)) := by field_simp [hne]
      rw [hval] at hmuld
      exact hmuld
    have hexp_int : ∫ u in (1 / 2 + δ)..(3 / 4 : ℝ), Real.exp (-(4 * a * δ) * (u - 1 / 2)) ≤
        1 / (4 * a * δ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hexp1 : Real.exp (-(4 * a * δ) * (1 / 2 + δ - 1 / 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [mul_pos ha_pos hδ]
      have hnn : 0 ≤ 1 / (4 * a * δ) * Real.exp (-(4 * a * δ) * (3 / 4 - 1 / 2)) := by positivity
      calc -(1 / (4 * a * δ)) * Real.exp (-(4 * a * δ) * (3 / 4 - 1 / 2)) -
            -(1 / (4 * a * δ)) * Real.exp (-(4 * a * δ) * (1 / 2 + δ - 1 / 2))
          = 1 / (4 * a * δ) * Real.exp (-(4 * a * δ) * (1 / 2 + δ - 1 / 2)) -
              1 / (4 * a * δ) * Real.exp (-(4 * a * δ) * (3 / 4 - 1 / 2)) := by ring
        _ ≤ 1 / (4 * a * δ) * 1 - 0 :=
            sub_le_sub (mul_le_mul_of_nonneg_left hexp1 (by positivity)) hnn
        _ = 1 / (4 * a * δ) := by ring
    have hmul : ∫ u in (1 / 2 + δ)..(3 / 4 : ℝ),
        2 * (4 : ℝ) ^ (-a) * Real.exp (-4 * a * δ * (u - 1 / 2)) =
        (2 * (4 : ℝ) ^ (-a)) * ∫ u in (1 / 2 + δ)..(3 / 4 : ℝ),
          Real.exp (-(4 * a * δ) * (u - 1 / 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show -4 * a * δ * (u - 1 / 2) = -(4 * a * δ) * (u - 1 / 2) by ring]
    rw [hmul] at hle
    calc ∫ u in (1 / 2 + δ)..(3 / 4 : ℝ), u ^ (a - 1) * (1 - u) ^ a
        ≤ (2 * (4 : ℝ) ^ (-a)) * (1 / (4 * a * δ)) :=
          hle.trans (mul_le_mul_of_nonneg_left hexp_int (by positivity))
      _ = (1 / (2 * a * δ)) * (4 : ℝ) ^ (-a) := by field_simp; norm_num
  have h4 : ∫ u in (3 / 4 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ a ≤ (1 / (4 * a)) * (4 : ℝ) ^ (-a) := by
    have hle : ∫ u in (3 / 4 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ a ≤
        ∫ u in (3 / 4 : ℝ)..1, (1 - u) ^ a :=
      intervalIntegral.integral_mono_on (by norm_num) (hint_sub (by norm_num) (by norm_num) le_rfl)
        (Continuous.intervalIntegrable
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr ha_pos.le) _ _)
          fun u ⟨hu34, hu1⟩ ↦ mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_le_one (by linarith) hu1 (by linarith))
    have hderiv : ∀ u ∈ uIcc (3 / 4 : ℝ) 1,
        HasDerivAt (fun s ↦ -(1 / (a + 1)) * (1 - s) ^ (a + 1)) ((1 - u) ^ a) u := fun u _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hp := (Real.hasDerivAt_rpow_const (p := a + 1) (Or.inr (by linarith))).comp u hd
      have hmuld := hp.const_mul (-(1 / (a + 1)))
      have ha1 : a + 1 ≠ 0 := by linarith
      have hval : -(1 / (a + 1)) * ((a + 1) * (1 - u) ^ (a + 1 - 1) * -1) = (1 - u) ^ a := by
        rw [show a + 1 - 1 = a by ring]; field_simp [ha1]
      rw [hval] at hmuld
      exact hmuld
    have heval : ∫ u in (3 / 4 : ℝ)..1, (1 - u) ^ a = (1 / (a + 1)) * (1 / 4 : ℝ) ^ (a + 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr ha_pos.le) _ _),
        sub_self, Real.zero_rpow (by linarith)]
      ring_nf
    rw [heval, Real.rpow_add (by norm_num), Real.rpow_one,
      show (1 / 4 : ℝ) ^ a = (4 : ℝ) ^ (-a) by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]] at hle
    have hdiv : 1 / (a + 1) ≤ 1 / a := one_div_le_one_div_of_le ha_pos (by linarith)
    calc ∫ u in (3 / 4 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ a
        ≤ (1 / (a + 1)) * ((4 : ℝ) ^ (-a) * (1 / 4)) := hle
      _ ≤ (1 / a) * ((4 : ℝ) ^ (-a) * (1 / 4)) := by gcongr
      _ = (1 / (4 * a)) * (4 : ℝ) ^ (-a) := by ring
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 1 / 2 - δ),
    ← intervalIntegral.integral_of_le (by linarith : 1 / 2 + δ ≤ (1 : ℝ)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_sub le_rfl (by norm_num) (by norm_num))
      (hint_sub (by norm_num) hlo14 (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_sub (by linarith) hhi34 (by norm_num))
      (hint_sub (by norm_num) (by norm_num) le_rfl)]
  calc ((∫ u in (0 : ℝ)..(1 / 4), u ^ (a - 1) * (1 - u) ^ a) +
        ∫ u in (1 / 4 : ℝ)..(1 / 2 - δ), u ^ (a - 1) * (1 - u) ^ a) +
      ((∫ u in (1 / 2 + δ)..(3 / 4 : ℝ), u ^ (a - 1) * (1 - u) ^ a) +
        ∫ u in (3 / 4 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ a)
      ≤ (1 / a * (4 : ℝ) ^ (-a) + 1 / (a * δ) * (4 : ℝ) ^ (-a)) +
        (1 / (2 * a * δ) * (4 : ℝ) ^ (-a) + 1 / (4 * a) * (4 : ℝ) ^ (-a)) := by gcongr
    _ = (5 / (4 * a) + 3 / (2 * a * δ)) * (4 : ℝ) ^ (-a) := by ring

private lemma volumeReal_lpBall_tail_le {p : ℝ} (hp : 0 < p) (hp4 : p ≤ 1 / 4)
    {c : ℝ} (hc : 0 < c) (hδ4 : c * √p ≤ 1 / 4) :
    volume.real {x ∈ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) |
        |x 0| ^ p ≤ 1 / 2 - c * √p ∨ 1 / 2 + c * √p ≤ |x 0| ^ p} ≤
      (6 / c + 5 * √p) * volume.real (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) := by
  let a : ℝ := 1 / p
  have ha4 : 4 ≤ a := by rw [le_div_iff₀ hp]; linarith
  have ha_pos : 0 < a := by linarith
  let δ : ℝ := c * √p
  have hδ_pos : 0 < δ := by positivity
  have hδ_eq : δ = c / √a := by
    dsimp [δ, a]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, div_inv_eq_mul]
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | |z.1| ^ p + |z.2| ^ p ≤ 1}
  let T : Set (ℝ × ℝ) := {z ∈ S | |z.1| ^ p ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ |z.1| ^ p}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hp.le).add
      ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hp.le))
      continuous_const).measurableSet
  have hT_meas : MeasurableSet T := hS_meas.inter ((isClosed_le ((continuous_abs.comp
    continuous_fst).rpow_const fun _ ↦ Or.inr hp.le) continuous_const).union (isClosed_le
      continuous_const ((continuous_abs.comp continuous_fst).rpow_const
        fun _ ↦ Or.inr hp.le))).measurableSet
  have hpreT : lpEquivProd ⁻¹' T =
      {x ∈ (lpBall p hp : Set _) | |x 0| ^ p ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ |x 0| ^ p} := by
    ext x; simp [lpEquivProd, T, S, mem_lpBall, and_or_left]
  let f : ℝ → ℝ := fun x ↦ 2 * (1 - |x| ^ p) ^ a
  let u_lo : ℝ := (1 / 2 - δ) ^ a
  let u_hi : ℝ := (1 / 2 + δ) ^ a
  have hlo0 : 0 ≤ 1 / 2 - δ := by linarith
  have hu_lo_pos : 0 < u_lo := Real.rpow_pos_of_pos (by linarith) _
  have hu_lo_lt_hi : u_lo < u_hi := Real.rpow_lt_rpow hlo0 (by linarith) ha_pos
  have hu_hi_pos : 0 < u_hi := Real.rpow_pos_of_pos (by linarith) _
  have hu_hi_lt : u_hi < 1 := Real.rpow_lt_one (by linarith) (by linarith) ha_pos
  let Iset : Set ℝ := Icc (-1) (-u_hi) ∪ Icc (-u_lo) u_lo ∪ Icc u_hi 1
  have hI_meas : MeasurableSet Iset :=
    (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc
  have hvol_T : volume T ≤ ∫⁻ x in Iset, ENNReal.ofReal (f x) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hT_meas, ← lintegral_indicator hI_meas]
    refine lintegral_mono fun x ↦ ?_
    change volume {y : ℝ | (x, y) ∈ T} ≤ Iset.indicator (fun t ↦ ENNReal.ofReal (f t)) x
    by_cases hxI : x ∈ Ioo (-1 : ℝ) 1
    · have hS_slice := lpBall_prod_slice_Icc hp hxI
      by_cases hcond : |x| ^ p ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ |x| ^ p
      · have hx_mem : x ∈ Iset := by
          rcases hcond with hle | hge
          · have habs : |x| ≤ u_lo := by
              have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg x) p) hle ha_pos.le
              rwa [← Real.rpow_mul (abs_nonneg x), show p * a = 1 by dsimp [a]; field_simp,
                Real.rpow_one] at hrp
            exact Or.inl (Or.inr (abs_le.mp habs))
          · have habs : u_hi ≤ |x| := by
              have hrp := Real.rpow_le_rpow (by linarith) hge ha_pos.le
              rwa [← Real.rpow_mul (abs_nonneg x), show p * a = 1 by dsimp [a]; field_simp,
                Real.rpow_one] at hrp
            rcases le_total 0 x with hx0 | hx0
            · exact Or.inr ⟨by rwa [abs_of_nonneg hx0] at habs, hxI.2.le⟩
            · exact Or.inl (Or.inl ⟨hxI.1.le, by rw [abs_of_neg (lt_of_le_of_ne hx0 (by
                intro h0; subst h0; simp at habs; linarith))] at habs; linarith⟩)
        rw [indicator_of_mem hx_mem]
        have hsubT : {y : ℝ | (x, y) ∈ T} ⊆ {y : ℝ | |x| ^ p + |y| ^ p ≤ 1} := fun _ hy ↦ hy.1
        refine (measure_mono hsubT).trans_eq ?_
        rw [hS_slice, Real.volume_Icc]
        congr 1; dsimp [f, a]; ring
      · have hemp : {y : ℝ | (x, y) ∈ T} = ∅ := by
          ext y; simp only [T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h ↦ hcond h.2
        rw [hemp, measure_empty]; exact bot_le
    · have hS0 : volume {y : ℝ | (x, y) ∈ S} = 0 := volume_lpBall_prod_slice_outer hp hxI
      have hsubT : {y : ℝ | (x, y) ∈ T} ⊆ {y : ℝ | (x, y) ∈ S} := fun _ h ↦ h.1
      rw [measure_mono_null hsubT hS0]; exact bot_le
  have hf_int : IntegrableOn f (Icc (-1) 1) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.sub
      (continuous_abs.continuousOn.rpow_const fun _ _ ↦ Or.inr hp.le))
      fun _ _ ↦ Or.inr ha_pos.le)).integrableOn_Icc
  have hI_sub : Iset ⊆ Icc (-1) 1 := by
    rintro x ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans (by linarith)⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, h2⟩
  have hvol_real_le : volume.real {x ∈ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) |
      |x 0| ^ p ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ |x 0| ^ p} ≤ ∫ x in Iset, f x := by
    rw [Measure.real, ← hpreT,
      measurePreserving_lpEquivProd.measure_preimage hT_meas.nullMeasurableSet]
    have hf_nn : ∀ x ∈ Iset, 0 ≤ f x := fun x hx ↦
      mul_nonneg zero_le_two (Real.rpow_nonneg (sub_nonneg.mpr
        (Real.rpow_le_one (abs_nonneg x) (abs_le.mpr (hI_sub hx)) hp.le)) _)
    have hofReal : ∫⁻ x in Iset, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in Iset, f x) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hf_int.mono_set hI_sub)]
      filter_upwards [ae_restrict_mem hI_meas] with x hx
      exact hf_nn x hx
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvol_T.trans_eq hofReal)).trans_eq
      (ENNReal.toReal_ofReal (setIntegral_nonneg hI_meas hf_nn))
  have hIset_ae :
      Iset =ᵐ[volume] ((Ioo (-1) (-u_hi) ∪ Ioo (-u_lo) 0 ∪ Ioo 0 u_lo) ∪ Ioo u_hi 1 : Set ℝ) := by
    have h2 : (Icc (-u_lo) u_lo : Set ℝ) =ᵐ[volume] Ioo (-u_lo) 0 ∪ Ioo 0 u_lo :=
      (by rw [← Icc_union_Icc_eq_Icc (by linarith) hu_lo_pos.le] :
        (Icc (-u_lo) u_lo : Set ℝ) =ᵐ[volume] Icc (-u_lo) 0 ∪ Icc 0 u_lo).trans
        (Ioo_ae_eq_Icc.symm.union Ioo_ae_eq_Icc.symm)
    have hu1 : (Icc (-1) (-u_hi) ∪ Icc (-u_lo) u_lo : Set ℝ) =ᵐ[volume]
        Ioo (-1) (-u_hi) ∪ (Ioo (-u_lo) 0 ∪ Ioo 0 u_lo) := Ioo_ae_eq_Icc.symm.union h2
    have hu1' : (Icc (-1) (-u_hi) ∪ Icc (-u_lo) u_lo : Set ℝ) =ᵐ[volume]
        Ioo (-1) (-u_hi) ∪ Ioo (-u_lo) 0 ∪ Ioo 0 u_lo := by
      simpa [Set.union_assoc] using hu1
    exact hu1'.union Ioo_ae_eq_Icc.symm
  have hf_int_sub (s : Set ℝ) (hs : s ⊆ Icc (-1) 1) : IntegrableOn f s := hf_int.mono_set hs
  have hsplit : ∫ x in Iset, f x = 2 * ((∫ x in Ioo 0 u_lo, f x) + (∫ x in Ioo u_hi 1, f x)) := by
    rw [setIntegral_congr_set hIset_ae]
    have hd1 : Disjoint (Ioo (-1) (-u_hi)) (Ioo (-u_lo) 0) :=
      Set.disjoint_left.2 fun z ⟨_, hz1⟩ ⟨hz2, _⟩ ↦ by linarith
    have hd2 : Disjoint (Ioo (-1) (-u_hi) ∪ Ioo (-u_lo) 0) (Ioo 0 u_lo) :=
      Set.disjoint_left.2 fun z hz ⟨hz2, _⟩ ↦ by rcases hz with h | h <;> linarith [h.2]
    have hd3 : Disjoint (Ioo (-1) (-u_hi) ∪ Ioo (-u_lo) 0 ∪ Ioo 0 u_lo) (Ioo u_hi 1) :=
      Set.disjoint_left.2 fun z hz ⟨hz2, _⟩ ↦ by
        rcases hz with (h | h) | h <;> linarith [h.2, hu_lo_lt_hi]
    rw [setIntegral_union hd3 measurableSet_Ioo (hf_int_sub _ fun x hx ↦ by
        rcases hx with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
        · exact ⟨h1.le, h2.le.trans (by linarith)⟩
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩)
        (hf_int_sub _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) le_rfl))),
      setIntegral_union hd2 measurableSet_Ioo (hf_int_sub _ fun x hx ↦ by
        rcases hx with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩)
        (hf_int_sub _ fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩),
      setIntegral_union hd1 measurableSet_Ioo
        (hf_int_sub _ fun x hx ↦ ⟨hx.1.le, by linarith [hx.2]⟩)
        (hf_int_sub _ fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
    have hneg1 : ∫ x in Ioo (-1) (-u_hi), f x = ∫ x in Ioo u_hi 1, f x := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le hu_hi_lt.le]
      simpa only [f, abs_neg] using
        (intervalIntegral.integral_comp_neg (a := u_hi) (b := 1) f).symm
    have hneg2 : ∫ x in Ioo (-u_lo) 0, f x = ∫ x in Ioo 0 u_lo, f x := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le hu_lo_pos.le]
      simpa only [neg_zero, f, abs_neg] using
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := u_lo) f).symm
    rw [hneg1, hneg2]
    ring
  have hchg (r₁ r₂ : ℝ) (hr1 : 0 ≤ r₁) (hr12 : r₁ ≤ r₂) (hr2 : r₂ ≤ 1) :
      ∫ x in Ioo (r₁ ^ a) (r₂ ^ a), f x =
        2 * a * ∫ u in Ioo r₁ r₂, u ^ (a - 1) * (1 - u) ^ a := by
    have hf0 : ∫ x in Ioo (r₁ ^ a) (r₂ ^ a), f x =
        2 * ∫ x in Ioo (r₁ ^ a) (r₂ ^ a), (1 - x ^ p) ^ a := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx0 : 0 ≤ x := (Real.rpow_nonneg hr1 _).trans hx.1.le
      dsimp only [f]; rw [abs_of_nonneg hx0]
    rw [hf0]
    have hsub := congrArg (2 * ·) (integral_Ioo_one_sub_rpow_eq hp hr1 hr12 hr2)
    change 2 * ∫ x in Ioo (r₁ ^ (1 / p)) (r₂ ^ (1 / p)), (1 - x ^ p) ^ (1 / p) =
      2 * ((1 / p) * ∫ u in Ioo r₁ r₂, u ^ (1 / p - 1) * (1 - u) ^ (1 / p)) at hsub
    change 2 * ∫ x in Ioo (r₁ ^ a) (r₂ ^ a), (1 - x ^ p) ^ a =
      2 * a * ∫ u in Ioo r₁ r₂, u ^ (a - 1) * (1 - u) ^ a
    simpa only [a, mul_assoc] using hsub
  have h0a : (0 : ℝ) ^ a = 0 := Real.zero_rpow ha_pos.ne'
  have h1a : (1 : ℝ) ^ a = 1 := Real.one_rpow a
  have hchg1 : ∫ x in Ioo 0 u_lo, f x =
      2 * a * ∫ u in Ioo 0 (1 / 2 - δ), u ^ (a - 1) * (1 - u) ^ a := by
    have h := hchg 0 (1 / 2 - δ) le_rfl (by linarith) (by linarith)
    rwa [h0a] at h
  have hchg2 : ∫ x in Ioo u_hi 1, f x =
      2 * a * ∫ u in Ioo (1 / 2 + δ) 1, u ^ (a - 1) * (1 - u) ^ a := by
    have h := hchg (1 / 2 + δ) 1 (by linarith) (by linarith) le_rfl
    rwa [h1a] at h
  have htail := integral_tail_beta_le ha4 hδ_pos hδ4
  have h4pow : (4 : ℝ) ^ (-a) = (2 : ℝ) ^ (-2 / p) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    congr 1; dsimp [a]; ring
  have hvol_ge := volumeReal_lpBall_ge_sqrt hp hp4
  have hbound : 2 * (2 * a * ((5 / (4 * a) + 3 / (2 * a * δ)) * (4 : ℝ) ^ (-a))) =
      (6 / c + 5 * √p) * ((1 / √p) * (2 : ℝ) ^ (-2 / p)) := by
    rw [h4pow, hδ_eq, show √a = 1 / √p by dsimp [a]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    have hsp := (Real.sqrt_pos.mpr hp).ne'
    dsimp [a]; field_simp [hsp, hp.ne', hc.ne']
    nlinarith [Real.sq_sqrt hp.le]
  have hsum_eq : ∫ x in Iset, f x =
      2 * (2 * a * ((∫ u in Ioo 0 (1 / 2 - δ), u ^ (a - 1) * (1 - u) ^ a) +
        (∫ u in Ioo (1 / 2 + δ) 1, u ^ (a - 1) * (1 - u) ^ a))) := by
    calc ∫ x in Iset, f x
        = 2 * ((∫ x in Ioo 0 u_lo, f x) + (∫ x in Ioo u_hi 1, f x)) := hsplit
      _ = 2 * (2 * a * (∫ u in Ioo 0 (1 / 2 - δ), u ^ (a - 1) * (1 - u) ^ a) +
            2 * a * (∫ u in Ioo (1 / 2 + δ) 1, u ^ (a - 1) * (1 - u) ^ a)) := by rw [hchg1, hchg2]
      _ = _ := by ring
  calc volume.real {x ∈ (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) |
        |x 0| ^ p ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ |x 0| ^ p}
      ≤ ∫ x in Iset, f x := hvol_real_le
    _ = 2 * (2 * a * ((∫ u in Ioo 0 (1 / 2 - δ), u ^ (a - 1) * (1 - u) ^ a) +
          (∫ u in Ioo (1 / 2 + δ) 1, u ^ (a - 1) * (1 - u) ^ a))) := hsum_eq
    _ ≤ 2 * (2 * a * ((5 / (4 * a) + 3 / (2 * a * δ)) * (4 : ℝ) ^ (-a))) := by gcongr
    _ = (6 / c + 5 * √p) * ((1 / √p) * (2 : ℝ) ^ (-2 / p)) := hbound
    _ ≤ (6 / c + 5 * √p) * volume.real (lpBall p hp : Set (EuclideanSpace ℝ (Fin 2))) :=
        mul_le_mul_of_nonneg_left hvol_ge (by positivity)

private lemma exp_neg_mul_le_one_sub_rpow {c p : ℝ} (hp : 0 < p) (hp8 : 8 * c ^ 2 * p ≤ 1) :
    Real.exp (-8 * c ^ 2) ≤ (1 - 4 * (c * √p) ^ 2) ^ (1 / p) := by
  let a : ℝ := 1 / p
  let x : ℝ := 4 * (c * √p) ^ 2
  have hxp : x = 4 * c ^ 2 * p := by dsimp [x]; rw [mul_pow, Real.sq_sqrt hp.le]; ring
  have h1x_pos : 0 < 1 - x := by rw [hxp]; linarith
  have hinv_le : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    have h1 : (1 - x)⁻¹ = 1 + x / (1 - x) := by field_simp [h1x_pos.ne']; ring
    have h2 : x / (1 - x) ≤ 2 * x := by
      rw [div_le_iff₀ h1x_pos]
      have hx2 : x ≤ 1 / 2 := by rw [hxp]; linarith
      have hx0 : 0 ≤ x := by positivity
      nlinarith
    exact (h1 ▸ by linarith : (1 - x)⁻¹ ≤ 1 + 2 * x).trans
      (by linarith [Real.add_one_le_exp (2 * x)])
  have ha_pos : 0 < a := one_div_pos.mpr hp
  have hpow_inv : (1 - x) ^ (-a) ≤ Real.exp (8 * c ^ 2) := by
    calc (1 - x) ^ (-a) = ((1 - x)⁻¹) ^ a := by
          rw [Real.rpow_neg h1x_pos.le, Real.inv_rpow h1x_pos.le]
      _ ≤ (Real.exp (2 * x)) ^ a := Real.rpow_le_rpow (inv_pos.mpr h1x_pos).le hinv_le ha_pos.le
      _ = Real.exp (2 * x * a) := by rw [← Real.exp_mul]
      _ = Real.exp (8 * c ^ 2) := by congr 1; rw [hxp]; dsimp [a]; field_simp; ring
  calc Real.exp (-8 * c ^ 2) = Real.exp (-(8 * c ^ 2)) := by ring_nf
    _ = (Real.exp (8 * c ^ 2))⁻¹ := Real.exp_neg (8 * c ^ 2)
    _ ≤ ((1 - x) ^ (-a))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos h1x_pos _) hpow_inv
    _ = (1 - x) ^ a := by rw [← Real.rpow_neg h1x_pos.le, neg_neg]

private lemma prob_lpBall_le_of_eps {p ε : ℝ} (hp : 0 < p) (hp4 : p ≤ 1 / 4)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ4 : (6 / ε) * √p ≤ 1 / 4) (hp8 : 8 * (6 / ε) ^ 2 * p ≤ 1) :
    prob (lpBall p hp).1 ≤ 2 * ε + (5 + 40000 * Real.exp (8 * (6 / ε) ^ 2) / ε) * √p := by
  let L : Set (EuclideanSpace ℝ (Fin 2)) := (lpBall p hp : Set _)
  let c : ℝ := 6 / ε
  let δ : ℝ := c * √p
  have hδ_pos : 0 < δ := by positivity
  let B1 : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ L | |x 1| ≤ ε * (1 - |x 0| ^ p) ^ (1 / p)}
  let B2 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ L | |x 0| ^ p ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ |x 0| ^ p}
  let B := B1 ∪ B2
  let G := L \ B
  have hL_vol : volume.real L > 0 :=
    lt_of_lt_of_le (by positivity) (volumeReal_lpBall_ge_sqrt hp hp4)
  have hB1_vol : volume.real B1 = ε * volume.real L := by
    rw [Measure.real, volume_lpBall_thin hp hε.le hε1, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hε.le, ← Measure.real]
  have hB2_vol : volume.real B2 ≤ (ε + 5 * √p) * volume.real L := by
    have := volumeReal_lpBall_tail_le hp hp4 (c := c) (by positivity) hδ4
    rwa [show (6 : ℝ) / c = ε by dsimp [c]; field_simp] at this
  have hB_vol : volume.real B ≤ (2 * ε + 5 * √p) * volume.real L := by
    calc volume.real B ≤ volume.real B1 + volume.real B2 := measureReal_union_le B1 B2
      _ ≤ ε * volume.real L + (ε + 5 * √p) * volume.real L := add_le_add hB1_vol.le hB2_vol
      _ = (2 * ε + 5 * √p) * volume.real L := by ring
  let C_eps : ℝ := 40000 * Real.exp (8 * c ^ 2) / ε
  have hC_pos : 0 < C_eps := by positivity
  have hslice_G : ∀ x ∈ G,
      volume {y ∈ L | (x, y) ∈ segmentPairSet L} ≤ ENNReal.ofReal (C_eps * √p * volume.real L) := by
    intro x ⟨hxL, hxB⟩
    have hx1 : ε * (1 - |x 0| ^ p) ^ (1 / p) < |x 1| := by
      by_contra! h; exact hxB (Or.inl ⟨hxL, h⟩)
    have hx0_mid : 1 / 2 - δ < |x 0| ^ p ∧ |x 0| ^ p < 1 / 2 + δ := by
      by_contra! h
      refine hxB (Or.inr ⟨hxL, ?_⟩)
      rcases le_or_gt (|x 0| ^ p) (1 / 2 - δ) with hle | hgt
      · exact Or.inl hle
      · exact Or.inr (h hgt)
    have hδsq : δ ^ 2 ≤ 1 / 16 := by nlinarith [hδ4]
    have hprod_p : (1 / 4 : ℝ) * (1 - 4 * δ ^ 2) ≤ |x 0| ^ p * (1 - |x 0| ^ p) := by
      have hid : |x 0| ^ p * (1 - |x 0| ^ p) = 1 / 4 - (|x 0| ^ p - 1 / 2) ^ 2 := by ring
      have hsq : (|x 0| ^ p - 1 / 2) ^ 2 ≤ δ ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg hδ_pos.le, abs_le]
        exact ⟨by linarith, by linarith⟩
      linarith
    have h14_nonneg : 0 ≤ 1 - 4 * δ ^ 2 := by linarith
    have hxp_lb : ε * Real.exp (-8 * c ^ 2) * (2 : ℝ) ^ (-2 / p) ≤ |x 0| * |x 1| := by
      have hpow_ge : ε ^ p * (1 / 4 * (1 - 4 * δ ^ 2)) ≤ |x 0| ^ p * |x 1| ^ p := by
        have hx1p : ε ^ p * (1 - |x 0| ^ p) ≤ |x 1| ^ p := by
          have hsub0 : 0 ≤ 1 - |x 0| ^ p := by linarith
          have h1 : (ε * (1 - |x 0| ^ p) ^ (1 / p)) ^ p ≤ |x 1| ^ p :=
            Real.rpow_le_rpow (mul_nonneg hε.le (Real.rpow_nonneg hsub0 _)) hx1.le hp.le
          rwa [Real.mul_rpow hε.le (Real.rpow_nonneg hsub0 _),
            ← Real.rpow_mul hsub0, one_div_mul_cancel hp.ne', Real.rpow_one] at h1
        calc ε ^ p * (1 / 4 * (1 - 4 * δ ^ 2))
            ≤ ε ^ p * (|x 0| ^ p * (1 - |x 0| ^ p)) := by gcongr
          _ = |x 0| ^ p * (ε ^ p * (1 - |x 0| ^ p)) := by ring
          _ ≤ |x 0| ^ p * |x 1| ^ p := by gcongr
      have hrp : (ε ^ p * (1 / 4 * (1 - 4 * δ ^ 2))) ^ (1 / p) ≤ |x 0| * |x 1| := by
        have h := Real.rpow_le_rpow (by positivity) hpow_ge (one_div_pos.mpr hp).le
        rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hp.ne', Real.rpow_one] at h
        exact h
      refine le_trans ?_ hrp
      rw [Real.mul_rpow (Real.rpow_nonneg hε.le p) (by positivity),
        Real.mul_rpow (by norm_num) h14_nonneg, ← Real.rpow_mul hε.le,
        mul_one_div_cancel hp.ne', Real.rpow_one,
        show (1 / 4 : ℝ) ^ (1 / p) = (2 : ℝ) ^ (-2 / p) by
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
          congr 1; ring]
      have hexp := exp_neg_mul_le_one_sub_rpow hp hp8
      calc ε * Real.exp (-8 * c ^ 2) * (2 : ℝ) ^ (-2 / p)
          = ε * ((2 : ℝ) ^ (-2 / p) * Real.exp (-8 * c ^ 2)) := by ring
        _ ≤ ε * ((2 : ℝ) ^ (-2 / p) * (1 - 4 * δ ^ 2) ^ (1 / p)) := by gcongr
    have hx_pos : 0 < |x 0| ∧ 0 < |x 1| := by
      have hpos : 0 < |x 0| * |x 1| := lt_of_lt_of_le (by positivity) hxp_lb
      exact mul_pos_iff.mp hpos |>.elim id fun h ↦ absurd h.1 (not_lt_of_ge (abs_nonneg _))
    let A : ℝ := 100 * (2 : ℝ) ^ (-2 / p) / |x 1|
    let B_bound : ℝ := 100 * (2 : ℝ) ^ (-2 / p) / |x 0|
    have hsub : {y ∈ L | (x, y) ∈ segmentPairSet L} ⊆
        lpEquivProd ⁻¹' (Icc (-A) A ×ˢ Icc (-B_bound) B_bound) := by
      intro y ⟨_, hseg⟩
      obtain ⟨hb1, hb2⟩ := prob_three_point_coord_bound hp hseg
      simp only [Set.mem_preimage, Set.mem_prod, mem_Icc, ← abs_le, lpEquivProd,
        MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp_symm,
        MeasurableEquiv.finTwoArrow_apply]
      rw [mul_comm |x 0| |y 1|] at hb1
      exact ⟨(le_div_iff₀ hx_pos.2).mpr (by linarith), (le_div_iff₀ hx_pos.1).mpr hb1⟩
    have hm_rect : volume (Icc (-A) A ×ˢ Icc (-B_bound) B_bound) =
        ENNReal.ofReal (4 * A * B_bound) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith [show 0 ≤ A by positivity])]
      congr 1; ring
    have h4AB : 4 * A * B_bound ≤ C_eps * √p * volume.real L := by
      have hratio : (2 : ℝ) ^ (-2 / p) / (|x 0| * |x 1|) ≤ 1 / (ε * Real.exp (-8 * c ^ 2)) := by
        rw [div_le_div_iff₀ (mul_pos hx_pos.1 hx_pos.2) (by positivity)]
        linarith [mul_le_mul_of_nonneg_left hxp_lb (Real.rpow_nonneg zero_le_two (-2 / p))]
      have hvol_ge := volumeReal_lpBall_ge_sqrt hp hp4
      calc 4 * A * B_bound
          = 40000 * (2 : ℝ) ^ (-2 / p) * ((2 : ℝ) ^ (-2 / p) / (|x 0| * |x 1|)) := by
            dsimp [A, B_bound]; ring
        _ ≤ 40000 * (2 : ℝ) ^ (-2 / p) * (1 / (ε * Real.exp (-8 * c ^ 2))) := by gcongr
        _ = C_eps * ((2 : ℝ) ^ (-2 / p)) := by
            dsimp [C_eps]
            rw [show Real.exp (-8 * c ^ 2) = (Real.exp (8 * c ^ 2))⁻¹ from by
              rw [show (-8 * c ^ 2 : ℝ) = -(8 * c ^ 2) by ring, Real.exp_neg]]
            field_simp
        _ = C_eps * √p * ((1 / √p) * (2 : ℝ) ^ (-2 / p)) := by
            field_simp [(Real.sqrt_pos.mpr hp).ne']
        _ ≤ C_eps * √p * volume.real L := by gcongr
    calc volume {y ∈ L | (x, y) ∈ segmentPairSet L}
        ≤ volume (lpEquivProd ⁻¹' (Icc (-A) A ×ˢ Icc (-B_bound) B_bound)) := measure_mono hsub
      _ = volume (Icc (-A) A ×ˢ Icc (-B_bound) B_bound) :=
          measurePreserving_lpEquivProd.measure_preimage
            (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
      _ = ENNReal.ofReal (4 * A * B_bound) := hm_rect
      _ ≤ ENNReal.ofReal (C_eps * √p * volume.real L) := ENNReal.ofReal_le_ofReal h4AB
  have hseg_meas : MeasurableSet (segmentPairSet L) :=
    measurableSet_segmentPairSet (lpBall p hp).isCompact.isClosed
  have hprod : ((volume.restrict L).prod (volume.restrict L)) (segmentPairSet L) ≤
      ENNReal.ofReal (2 * ε + 5 * √p) * (volume L) ^ 2 +
        ENNReal.ofReal (C_eps * √p) * (volume L) ^ 2 := by
    rw [Measure.prod_apply hseg_meas]
    have hL_meas : MeasurableSet L := (lpBall p hp).isCompact.isClosed.measurableSet
    have hB_meas : MeasurableSet B := by
      have hB1 : MeasurableSet B1 := hL_meas.inter (isClosed_le (continuous_abs.comp
        (PiLp.continuous_apply 2 _ 1)) (continuous_const.mul (Continuous.rpow_const
          (continuous_const.sub ((continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).rpow_const
            fun _ ↦ Or.inr hp.le)) fun _ ↦ Or.inr (by positivity)))).measurableSet
      have hB2 : MeasurableSet B2 := hL_meas.inter ((isClosed_le ((continuous_abs.comp
        (PiLp.continuous_apply 2 _ 0)).rpow_const fun _ ↦ Or.inr hp.le) continuous_const).union
          (isClosed_le continuous_const ((continuous_abs.comp
            (PiLp.continuous_apply 2 _ 0)).rpow_const fun _ ↦ Or.inr hp.le))).measurableSet
      exact hB1.union hB2
    have hG_meas : MeasurableSet G := hL_meas.diff hB_meas
    have hsplit_int :
        ∫⁻ x, volume.restrict L (Prod.mk x ⁻¹' segmentPairSet L) ∂volume.restrict L =
        (∫⁻ x in L ∩ B, volume.restrict L (Prod.mk x ⁻¹' segmentPairSet L)) +
        (∫⁻ x in G, volume.restrict L (Prod.mk x ⁻¹' segmentPairSet L)) := by
      have h_disj : Disjoint (L ∩ B) G := disjoint_sdiff_self_right.mono_left Set.inter_subset_right
      have h_union : (L ∩ B) ∪ G = L := by
        ext x; simp only [G, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
      let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
        fun x ↦ volume.restrict L (Prod.mk x ⁻¹' segmentPairSet L)
      change ∫⁻ x, g x ∂volume.restrict L = (∫⁻ x in L ∩ B, g x) + ∫⁻ x in G, g x
      conv_lhs => rw [← h_union, Measure.restrict_union h_disj hG_meas]
      exact lintegral_add_measure g (volume.restrict (L ∩ B)) (volume.restrict G)
    change ∫⁻ x, (volume.restrict L) (Prod.mk x ⁻¹' segmentPairSet L) ∂volume.restrict L ≤ _
    rw [hsplit_int]
    have hterm1 : ∫⁻ x in L ∩ B, volume.restrict L (Prod.mk x ⁻¹' segmentPairSet L) ≤
        ENNReal.ofReal (2 * ε + 5 * √p) * (volume L) ^ 2 := by
      have hle : ∫⁻ x in L ∩ B, volume.restrict L (Prod.mk x ⁻¹' segmentPairSet L) ≤
          ∫⁻ _ in B, volume L :=
        (setLIntegral_mono' (hL_meas.inter hB_meas) fun x _ ↦ by
          rw [Measure.restrict_apply' hL_meas]; exact measure_mono Set.inter_subset_right).trans
          (lintegral_mono_set Set.inter_subset_right)
      refine hle.trans ?_
      rw [setLIntegral_const, sq, mul_comm (volume L) (volume B), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (zero_le : 0 ≤ volume L)
      have hBL : B ⊆ L := Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)
      have hB_lt : volume B < ⊤ :=
        (measure_mono hBL).trans_lt (lpBall p hp).isCompact.measure_lt_top
      rw [← ENNReal.ofReal_toReal hB_lt.ne,
        ← ENNReal.ofReal_toReal (lpBall p hp).isCompact.measure_lt_top.ne,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hB_vol
    have hterm2 : ∫⁻ x in G, volume.restrict L (Prod.mk x ⁻¹' segmentPairSet L) ≤
        ENNReal.ofReal (C_eps * √p) * (volume L) ^ 2 := by
      have hle : ∫⁻ x in G, volume.restrict L (Prod.mk x ⁻¹' segmentPairSet L) ≤
          ∫⁻ _ in G, ENNReal.ofReal (C_eps * √p * volume.real L) := by
        refine setLIntegral_mono' hG_meas fun x hxG ↦ ?_
        rw [Measure.restrict_apply' hL_meas]
        change volume ({y | (x, y) ∈ segmentPairSet L} ∩ L) ≤ _
        rw [Set.inter_comm]
        exact hslice_G x hxG
      refine hle.trans ?_
      rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity)]
      change ENNReal.ofReal (C_eps * √p) * ENNReal.ofReal (volume L).toReal * volume G ≤ _
      rw [ENNReal.ofReal_toReal (lpBall p hp).isCompact.measure_lt_top.ne, mul_assoc, sq]
      gcongr
      exact Set.sdiff_subset
    exact add_le_add hterm1 hterm2
  have htop2 : (volume L) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (lpBall p hp).isCompact.measure_lt_top.ne
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop2,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop2⟩) hprod
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop2)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop2),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [prob_def, Measure.real, div_le_iff₀ (pow_pos hL_vol 2)]
  refine hreal.trans_eq ?_
  change (2 * ε + 5 * √p) * (volume.real L) ^ 2 + C_eps * √p * (volume.real L) ^ 2 = _
  ring

/-- Limit `prob (lpBall p) → 0` as `p → 0⁺`. -/
theorem tendsto_prob_lpBall_zero :
    Tendsto (fun p : ℝ ↦ if hp : 0 < p then prob (lpBall p hp).1 else 0) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  let ε : ℝ := min (1 / 8) (η / 4)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let c : ℝ := 6 / ε
  have hc_pos : 0 < c := by positivity
  let C : ℝ := 5 + 40000 * Real.exp (8 * c ^ 2) / ε
  have hC : 0 < C := by positivity
  let p0 : ℝ :=
    min (1 / 4) (min (1 / (16 * c ^ 2)) (min (1 / (8 * c ^ 2)) (η ^ 2 / (16 * C ^ 2))))
  have hp0 : 0 < p0 := by positivity
  refine ⟨p0, hp0, fun {p} hp_mem hdist ↦ ?_⟩
  rw [Set.mem_Ioi] at hp_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hp_mem] at hdist
  have hp4 : p ≤ 1 / 4 := (hdist.trans_le (min_le_left _ _)).le
  have h16 : p ≤ 1 / (16 * c ^ 2) :=
    (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have h8 : p ≤ 1 / (8 * c ^ 2) :=
    (hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
  have hC_bound : p < η ^ 2 / (16 * C ^ 2) :=
    hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ4 : c * √p ≤ 1 / 4 := by
    have hsq : (c * √p) ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp_mem.le]
      refine (mul_le_mul_of_nonneg_left h16 (sq_nonneg c)).trans_eq ?_
      field_simp [hc_pos.ne']; norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hp8 : 8 * c ^ 2 * p ≤ 1 := by
    calc 8 * c ^ 2 * p ≤ 8 * c ^ 2 * (1 / (8 * c ^ 2)) := by gcongr
      _ = 1 := by field_simp [hc_pos.ne']
  have hC_lt : C * √p < η / 4 := by
    have hsq : (C * √p) ^ 2 < (η / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp_mem.le]
      calc C ^ 2 * p < C ^ 2 * (η ^ 2 / (16 * C ^ 2)) := by gcongr
        _ = (η / 4) ^ 2 := by field_simp; ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hprob := prob_lpBall_le_of_eps hp_mem hp4 hε hε1 hδ4 hp8
  simp only [hp_mem, ↓reduceDIte, Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg _)]
  calc prob (lpBall p hp_mem).1
      ≤ 2 * ε + C * √p := hprob
    _ < 2 * (η / 4) + η / 4 := by linarith [min_le_right (1 / 8 : ℝ) (η / 4)]
    _ < η := by linarith

/-- Counterexample refuting the claimed limit `m_prob(L_p) → 1 / 2` as `p → 0⁺`. -/
theorem erratum_prob_lpBall_limit_witness :
    ¬ Tendsto (fun p : ℝ ↦ if hp : 0 < p then prob (lpBall p hp).1 else 0)
      (𝓝[>] 0) (𝓝 (1 / 2)) :=
  fun h ↦ absurd (tendsto_nhds_unique tendsto_prob_lpBall_zero h) (by norm_num)

end ConvexityMeasure

end Papers.arxiv_2306_02041

end
