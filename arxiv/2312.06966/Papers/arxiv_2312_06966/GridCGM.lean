module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoli Xu, Yong Zeng, "How Much Data is
   Needed for Channel Knowledge Map Construction?", arXiv:2312.06966 (v1),
   https://arxiv.org/abs/2312.06966. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_06966/README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Grid Channel Gain Map Nearest-Neighbor Distribution and Average MSE

This module formalizes the grid Channel Gain Map (CGM) analysis from Section III-C and Appendix B
of Xu and Zeng, *How Much Data is Needed for Channel Knowledge Map Construction?*
(`arXiv:2312.06966v1`), under standard Lean axioms.

## Main declarations

* `gridVoronoi_origin_nearest`, `gridVoronoi_dist_le_sqrt_two_div_two`: Voronoi cell $[-d/2, d/2]^2$
  nearest-neighbor reduction and maximum distance bound $\sqrt{2} d / 2$.
* `gridNearestDistPdf`, `tendsto_ring_area_ratio_grid`, `tendsto_clipped_ring_area_ratio_grid`:
  nearest-neighbor distance PDF $P_g(x)$ and Appendix B ring-area differential limits.
* `gridNearestDistCdf`, `integral_gridNearestDistPdf`: cumulative distribution function $F_g(d, x)$
  and normalization $\int_0^{\sqrt{2} d / 2} P_g(x)\,dx = 1$.
* `psiGrid`, `zetaGrid`, `zetaGridIntegral`, `zetaGridIntegral_eq_zetaGrid`,
  `integral_mse_grid_k1_eq_amseGridK1`: auxiliary integral $\Psi(x)$, grid correlation factor
  $\zeta_g(d, \beta)$, and unconditional proof of the $k = 1$ grid CGM AMSE.
* `zetaGridPrintedSplit`, `zetaGridPrintedSplit_sub_zetaGrid`,
  `zetaGridPrintedSplit_ne_zetaGrid_one_one`, `zetaGridPrintedSplit_ne_zetaGrid_one_ten`: exact
  difference identity and counterexamples for the intermediate two-integral split in Section III-C.
* `amseGridApprox`, `tendsto_amseGridApprox_zero`, `tendsto_amseGridApprox_atTop`: general-$k$
  grid CGM approximate AMSE, tightness at $k = 1$, monotonicity in $k$, and limits as $d \to 0^+$
  and $d \to \infty$.

## Source correspondence

* Section III-C: grid nearest-neighbor PDF $P_g(x)$, $k = 1$ and general-$k$ grid CGM AMSE, and
  asymptotic limits as $d \to 0^+$ and $d \to \infty$.
* Appendix B: Voronoi cell reduction to $[-d/2, d/2]^2$ and ring-area limit derivation of $P_g(x)$.

## Formalization Notes

* In the displayed equation for $\zeta_g(d)$ in Section III-C, the intermediate sum of two
  integrals writes $+\int_{d/2}^{\sqrt{2}d/2} \frac{8x}{d^2} e^{-2x/\beta}\arccos(d/(2x))\,dx$ in
  place of
  $\int_{d/2}^{\sqrt{2}d/2} \frac{4x}{d^2}(\frac{\pi}{2} - 2\arccos(d/(2x))) e^{-2x/\beta}\,dx$.
  The subsequent closed-form line equals $\int_0^{\sqrt{2}d/2} e^{-2x/\beta} P_g(x)\,dx$.
-/

public section

open scoped Real
open MeasureTheory intervalIntegral Filter Topology
namespace Papers.arxiv_2312_06966

/-! ### Section 1: Grid Voronoi Cell and Nearest-Neighbor Distance Bounds (Appendix B) -/
private lemma one_lt_sqrt_two : (1 : ℝ) < √2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
private lemma sqrt_two_pos : (0 : ℝ) < √2 := lt_trans zero_lt_one one_lt_sqrt_two
private lemma half_lt_sqrt_two_div_two {d : ℝ} (hd : 0 < d) : d / 2 < √2 * d / 2 := by
  linarith [mul_lt_mul_of_pos_right one_lt_sqrt_two hd]
private lemma half_le_sqrt_two_div_two {d : ℝ} (hd : 0 ≤ d) : d / 2 ≤ √2 * d / 2 := by
  linarith [mul_le_mul_of_nonneg_right (le_of_lt one_lt_sqrt_two) hd]
private lemma sq_le_sub_int_mul_sq {u d : ℝ} (hu : |u| ≤ d / 2) (hd : 0 ≤ d) (m : ℤ) :
    u ^ 2 ≤ (u - (m : ℝ) * d) ^ 2 := by
  have h_abs := abs_le.mp hu
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    have hmd : (m : ℝ) * d ≤ -d := by nlinarith
    linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : (m : ℝ) * d ≤ 0)
      (by linarith : (m : ℝ) * d - 2 * u ≤ 0)]
  · simp
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmd : d ≤ (m : ℝ) * d := by nlinarith
    linarith [mul_nonneg (by linarith : 0 ≤ (m : ℝ) * d) (by linarith : 0 ≤ (m : ℝ) * d - 2 * u)]
private lemma sq_lt_sub_int_mul_sq {u d : ℝ} (hu : |u| < d / 2) (hd : 0 < d) {m : ℤ}
    (hm : m ≠ 0) : u ^ 2 < (u - (m : ℝ) * d) ^ 2 := by
  have h_abs := abs_lt.mp hu
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have hmd : (m : ℝ) * d ≤ -d := by nlinarith
    linarith [mul_pos_of_neg_of_neg (by linarith : (m : ℝ) * d < 0)
      (by linarith : (m : ℝ) * d - 2 * u < 0)]
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
    have hmd : d ≤ (m : ℝ) * d := by nlinarith
    linarith [mul_pos (by linarith : 0 < (m : ℝ) * d) (by linarith : 0 < (m : ℝ) * d - 2 * u)]
/-- Any target location $(u, v)$ in $[-d/2, d/2]^2$ is at least as close to $(0, 0)$ as to any
grid lattice point $(m d, n d)$ with $(m, n) \in \mathbb{Z}^2$. -/
theorem gridVoronoi_origin_nearest {u v d : ℝ} (hu : |u| ≤ d / 2) (hv : |v| ≤ d / 2)
    (hd : 0 ≤ d) (m n : ℤ) : u ^ 2 + v ^ 2 ≤ (u - (m : ℝ) * d) ^ 2 + (v - (n : ℝ) * d) ^ 2 :=
  add_le_add (sq_le_sub_int_mul_sq hu hd m) (sq_le_sub_int_mul_sq hv hd n)
/-- Any target location $(u, v)$ strictly inside $(-d/2, d/2)^2$ is strictly closer to $(0, 0)$
than to any non-origin grid point $(m d, n d)$ with $(m, n) \ne (0, 0)$. -/
theorem gridVoronoi_origin_strict_nearest {u v d : ℝ} (hu : |u| < d / 2) (hv : |v| < d / 2)
    (hd : 0 < d) {m n : ℤ} (hmn : m ≠ 0 ∨ n ≠ 0) :
    u ^ 2 + v ^ 2 < (u - (m : ℝ) * d) ^ 2 + (v - (n : ℝ) * d) ^ 2 := by
  rcases hmn with hm | hn
  · exact add_lt_add_of_lt_of_le (sq_lt_sub_int_mul_sq hu hd hm)
      (sq_le_sub_int_mul_sq (le_of_lt hv) (le_of_lt hd) n)
  · exact add_lt_add_of_le_of_lt (sq_le_sub_int_mul_sq (le_of_lt hu) (le_of_lt hd) m)
      (sq_lt_sub_int_mul_sq hv hd hn)
/-- For any point $(u, v)$ in the Voronoi cell $[-d/2, d/2]^2$, $u^2 + v^2 \le d^2 / 2$. -/
theorem gridVoronoi_sq_dist_le {u v d : ℝ} (hu : |u| ≤ d / 2) (hv : |v| ≤ d / 2) :
    u ^ 2 + v ^ 2 ≤ d ^ 2 / 2 := by
  have hu2 : u ^ 2 ≤ (d / 2) ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hv2 : v ^ 2 ≤ (d / 2) ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hv 2
  linarith
/-- For any point $(u, v)$ in $[-d/2, d/2]^2$, $\sqrt{u^2 + v^2} \le \sqrt{2} d / 2$. -/
theorem gridVoronoi_dist_le_sqrt_two_div_two {u v d : ℝ} (hu : |u| ≤ d / 2) (hv : |v| ≤ d / 2)
    (hd : 0 ≤ d) : √(u ^ 2 + v ^ 2) ≤ √2 * d / 2 := by
  rw [Real.sqrt_le_left (by positivity)]
  have hsq : (√2 * d / 2) ^ 2 = d ^ 2 / 2 := by
    calc (√2 * d / 2) ^ 2 = (√2) ^ 2 * d ^ 2 / 4 := by ring
    _ = 2 * d ^ 2 / 4 := by rw [Real.sq_sqrt (by norm_num)]
    _ = d ^ 2 / 2 := by ring
  rw [hsq]; exact gridVoronoi_sq_dist_le hu hv

/-! ### Section 2: Nearest-Neighbor Distance PDF $P_g(x)$ and Appendix B Limits -/
/-- The nearest-neighbor distance PDF $P_g(x)$ for a grid CGM with separation $d$. -/
noncomputable def gridNearestDistPdf (d x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x ≤ d / 2 then 2 * Real.pi * x / d ^ 2
  else if x ≤ √2 * d / 2 then (4 * x / d ^ 2) * (Real.pi / 2 - 2 * Real.arccos (d / (2 * x)))
  else 0
theorem gridNearestDistPdf_def (d x : ℝ) : gridNearestDistPdf d x =
      if x < 0 then 0
      else if x ≤ d / 2 then 2 * Real.pi * x / d ^ 2
      else if x ≤ √2 * d / 2 then (4 * x / d ^ 2) * (Real.pi / 2 - 2 * Real.arccos (d / (2 * x)))
      else 0 := by rfl
@[simp, grind =]
theorem gridNearestDistPdf_of_lt_zero {d x : ℝ} (hx : x < 0) :
    gridNearestDistPdf d x = 0 := by simp [gridNearestDistPdf, hx]
@[simp, grind =]
theorem gridNearestDistPdf_zero (d : ℝ) :
    gridNearestDistPdf d 0 = 0 := by unfold gridNearestDistPdf; split_ifs <;> ring
theorem gridNearestDistPdf_of_nonpos {d x : ℝ} (hx : x ≤ 0) : gridNearestDistPdf d x = 0 := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact gridNearestDistPdf_of_lt_zero hlt
  · exact gridNearestDistPdf_zero d
theorem gridNearestDistPdf_of_le_half {d x : ℝ} (hx0 : 0 ≤ x) (hxd : x ≤ d / 2) :
    gridNearestDistPdf d x = 2 * Real.pi * x / d ^ 2 := by
  simp [gridNearestDistPdf, not_lt.mpr hx0, hxd]
theorem gridNearestDistPdf_of_half_lt {d x : ℝ} (hd : 0 ≤ d) (hdx : d / 2 < x)
    (hx2 : x ≤ √2 * d / 2) : gridNearestDistPdf d x =
      (4 * x / d ^ 2) * (Real.pi / 2 - 2 * Real.arccos (d / (2 * x))) := by
  simp [gridNearestDistPdf, not_lt.mpr (by linarith : 0 ≤ x), not_le.mpr hdx, hx2]
theorem gridNearestDistPdf_of_half_le {d x : ℝ} (hd : 0 < d) (hdx : d / 2 ≤ x)
    (hx2 : x ≤ √2 * d / 2) : gridNearestDistPdf d x =
      (4 * x / d ^ 2) * (Real.pi / 2 - 2 * Real.arccos (d / (2 * x))) := by
  rcases eq_or_lt_of_le hdx with rfl | hlt
  · rw [gridNearestDistPdf_of_le_half (by positivity) le_rfl,
      show d / (2 * (d / 2)) = 1 by field_simp [ne_of_gt hd], Real.arccos_one]; ring
  · exact gridNearestDistPdf_of_half_lt (le_of_lt hd) hlt hx2
/-- On $[d/2, \sqrt{2}d/2]$, $P_g(x) = \frac{2\pi x}{d^2} - \frac{8x}{d^2}\arccos(d / (2x))$. -/
theorem gridNearestDistPdf_of_half_le_eq_sub {d x : ℝ} (hd : 0 < d) (hdx : d / 2 ≤ x)
    (hx2 : x ≤ √2 * d / 2) : gridNearestDistPdf d x =
      2 * Real.pi * x / d ^ 2 - (8 * x / d ^ 2) * Real.arccos (d / (2 * x)) := by
  rw [gridNearestDistPdf_of_half_le hd hdx hx2]; ring
@[simp, grind =]
theorem gridNearestDistPdf_half {d : ℝ} (hd : 0 < d) :
    gridNearestDistPdf d (d / 2) = Real.pi / d := by
  rw [gridNearestDistPdf_of_le_half (by positivity) le_rfl]; field_simp [ne_of_gt hd]
private lemma arccos_inv_sqrt_two : Real.arccos (1 / √2) = Real.pi / 4 := by
  have hcos : Real.cos (Real.pi / 4) = 1 / √2 := by
    rw [Real.cos_pi_div_four, div_eq_div_iff (by norm_num) (ne_of_gt sqrt_two_pos)]
    calc √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    _ = 1 * 2 := by ring
  rw [← hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
@[simp, grind =]
theorem gridNearestDistPdf_sqrt_two_half {d : ℝ} (hd : 0 < d) :
    gridNearestDistPdf d (√2 * d / 2) = 0 := by
  rw [gridNearestDistPdf_of_half_le hd (half_le_sqrt_two_div_two (le_of_lt hd)) le_rfl]
  have hdiv : d / (2 * (√2 * d / 2)) = 1 / √2 := by
    have hd_ne : d ≠ 0 := ne_of_gt hd; have h2_ne : (√2 : ℝ) ≠ 0 := ne_of_gt sqrt_two_pos
    field_simp
  rw [hdiv, arccos_inv_sqrt_two]; ring
theorem gridNearestDistPdf_of_gt {d x : ℝ} (hd : 0 < d) (hx : √2 * d / 2 < x) :
    gridNearestDistPdf d x = 0 := by
  have h1 : ¬ x < 0 := not_lt.mpr (le_trans (by positivity) (le_of_lt hx))
  have h2 : ¬ x ≤ d / 2 := not_le.mpr (lt_trans (half_lt_sqrt_two_div_two hd) hx)
  simp [gridNearestDistPdf, h1, h2, not_le.mpr hx]
/-- The grid nearest-neighbor distance PDF $P_g(x)$ is nonnegative for all $x \in \mathbb{R}$. -/
theorem gridNearestDistPdf_nonneg {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 ≤ gridNearestDistPdf d x := by
  by_cases hx0 : x < 0
  · rw [gridNearestDistPdf_of_lt_zero hx0]
  · push Not at hx0
    by_cases hxd : x ≤ d / 2
    · rw [gridNearestDistPdf_of_le_half hx0 hxd]; positivity
    · push Not at hxd
      by_cases hx2 : x ≤ √2 * d / 2
      · rw [gridNearestDistPdf_of_half_lt (le_of_lt hd) hxd hx2]
        have hx_pos : 0 < x := lt_trans (by positivity) hxd
        have h_ratio_ge : 1 / √2 ≤ d / (2 * x) := by
          rw [div_le_div_iff₀ sqrt_two_pos (by positivity)]; linarith
        have h_arccos : Real.arccos (d / (2 * x)) ≤ Real.pi / 4 := by
          rw [← arccos_inv_sqrt_two]; exact Real.arccos_le_arccos h_ratio_ge
        have h_factor : 0 ≤ Real.pi / 2 - 2 * Real.arccos (d / (2 * x)) := by linarith
        positivity
      · push Not at hx2; rw [gridNearestDistPdf_of_gt hd hx2]
/-- Continuity of the grid nearest-neighbor distance PDF $P_g(x)$ across the entire real line. -/
theorem continuous_gridNearestDistPdf {d : ℝ} (hd : 0 < d) : Continuous (gridNearestDistPdf d) := by
  let f1 : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 2 * Real.pi * x / d ^ 2
  have hf1 : Continuous f1 :=
    Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const
      (fun x hx ↦ by simp [hx])
  let g : ℝ → ℝ := fun x ↦
    (4 * x / d ^ 2) * (Real.pi / 2 - 2 * Real.arccos (d / (2 * max (d / 2) x)))
  have hg : Continuous g := by
    refine Continuous.mul (by fun_prop) (Continuous.sub continuous_const
      (Continuous.mul continuous_const (Real.continuous_arccos.comp ?_)))
    refine Continuous.div continuous_const (by fun_prop) fun x ↦ ?_
    linarith [show (0 : ℝ) < d / 2 by positivity, le_max_left (d / 2) x]
  let f2 : ℝ → ℝ := fun x ↦ if x ≤ d / 2 then f1 x else g x
  have hf2 : Continuous f2 := by
    refine Continuous.if_le hf1 hg continuous_id continuous_const fun x hx ↦ ?_
    dsimp [f1, g]; subst hx; have hnotle : ¬ d / 2 ≤ 0 := not_le.mpr (by positivity)
    have hdiv : d / (2 * (d / 2)) = 1 := by field_simp [ne_of_gt hd]
    simp only [hnotle, ↓reduceIte, max_self, hdiv, Real.arccos_one]; ring
  let f3 : ℝ → ℝ := fun x ↦ if x ≤ √2 * d / 2 then f2 x else 0
  have hf3 : Continuous f3 := by
    refine Continuous.if_le hf2 continuous_const continuous_id continuous_const fun x hx ↦ ?_
    dsimp [f2, g]; subst hx; have hlt : d / 2 < √2 * d / 2 := half_lt_sqrt_two_div_two hd
    have hdiv : d / (2 * (√2 * d / 2)) = 1 / √2 := by
      have hd_ne : d ≠ 0 := ne_of_gt hd; have h2_ne : (√2 : ℝ) ≠ 0 := ne_of_gt sqrt_two_pos
      field_simp
    simp only [not_le.mpr hlt, ↓reduceIte, max_eq_right (le_of_lt hlt), hdiv, arccos_inv_sqrt_two]
    ring
  have h_eq : gridNearestDistPdf d = f3 := by
    ext x; dsimp [f3, f2, f1, g, gridNearestDistPdf]
    by_cases hx0 : x < 0
    · have hled : x ≤ d / 2 := by linarith
      simp [hx0, le_of_lt hx0, hled, le_trans hled (half_le_sqrt_two_div_two (le_of_lt hd))]
    · push Not at hx0
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · simp [show (0 : ℝ) ≤ d / 2 by positivity, show (0 : ℝ) ≤ √2 * d / 2 by positivity]
      · by_cases hxd : x ≤ d / 2
        · simp [not_lt.mpr hx0, not_le.mpr hx_pos, hxd,
            le_trans hxd (half_le_sqrt_two_div_two (le_of_lt hd))]
        · push Not at hxd
          simp [not_lt.mpr hx0, not_le.mpr hxd, max_eq_right (le_of_lt hxd)]
  rwa [h_eq]
/-- Appendix B ring-area limit for $0 \le x \le d / 2$. -/
theorem tendsto_ring_area_ratio_grid {d : ℝ} (hd : d ≠ 0) (x : ℝ) :
    Tendsto (fun eps : ℝ ↦ (Real.pi * (x + eps) ^ 2 - Real.pi * x ^ 2) / (eps * d ^ 2))
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * Real.pi * x / d ^ 2)) := by
  have h_cont : Continuous (fun eps : ℝ ↦ (2 * Real.pi * x + Real.pi * eps) / d ^ 2) := by fun_prop
  have h_lim : Tendsto (fun eps : ℝ ↦ (2 * Real.pi * x + Real.pi * eps) / d ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * Real.pi * x / d ^ 2)) := by
    simpa using h_cont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  refine h_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  have heps0 : eps ≠ 0 := heps; field_simp [heps0, hd]; ring
/-- Appendix B clipped-ring-area limit for $d / 2 < x < \sqrt{2} d / 2$. -/
theorem tendsto_clipped_ring_area_ratio_grid {d : ℝ} (hd : d ≠ 0) (x : ℝ) : Tendsto
      (fun eps : ℝ ↦
        4 * x * eps * (Real.pi / 2 - 2 * Real.arccos (d / (2 * x))) / (eps * d ^ 2))
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((4 * x / d ^ 2) * (Real.pi / 2 - 2 * Real.arccos (d / (2 * x))))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  have heps0 : eps ≠ 0 := heps; field_simp [heps0, hd]

/-! ### Section 3: Antiderivative of $u \arccos(1/u)$, CDF $F_g(x)$, and PDF Normalization -/
private noncomputable def arccosMulAntideriv (u : ℝ) : ℝ :=
  (1 / 2) * u ^ 2 * Real.arccos (1 / u) - (1 / 2) * √(u ^ 2 - 1)
private lemma arccosMulAntideriv_one : arccosMulAntideriv 1 = 0 := by simp [arccosMulAntideriv]
private lemma arccosMulAntideriv_sqrt_two : arccosMulAntideriv √2 = Real.pi / 4 - 1 / 2 := by
  unfold arccosMulAntideriv; rw [Real.sq_sqrt (by norm_num), arccos_inv_sqrt_two]; norm_num
private lemma continuousOn_arccosMulAntideriv : ContinuousOn arccosMulAntideriv (Set.Ici 1) := by
  unfold arccosMulAntideriv
  refine ContinuousOn.sub ?_ (by fun_prop)
  refine ContinuousOn.mul (by fun_prop) (Real.continuous_arccos.comp_continuousOn ?_)
  refine ContinuousOn.div continuousOn_const continuousOn_id fun u hu ↦ ?_
  have : (1 : ℝ) ≤ u := hu; linarith
private lemma hasDerivAt_arccosMulAntideriv {u : ℝ} (hu : 1 < u) :
    HasDerivAt arccosMulAntideriv (u * Real.arccos (1 / u)) u := by
  unfold arccosMulAntideriv; have hu0 : u ≠ 0 := by linarith
  have hu_pos : 0 < u := by linarith
  have hu2_sub_pos : 0 < u ^ 2 - 1 := by nlinarith
  have h_inv_sq : 1 - (1 / u) ^ 2 = (u ^ 2 - 1) / u ^ 2 := by field_simp
  have h_inv_ne_neg1 : (1 / u : ℝ) ≠ -1 := by
    linarith [show (0 : ℝ) < 1 / u by positivity]
  have h_inv_ne_1 : (1 / u : ℝ) ≠ 1 := fun h ↦ by
    have : 1 = u := (div_eq_one_iff_eq hu0).mp h; linarith
  have h_deriv_inv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(u ^ 2)⁻¹) u := by
    simpa only [one_div] using hasDerivAt_inv hu0
  have h_deriv_arccos : HasDerivAt (fun x : ℝ ↦ Real.arccos (1 / x))
        (-(1 / √(1 - (1 / u) ^ 2)) * -(u ^ 2)⁻¹) u :=
    (Real.hasDerivAt_arccos h_inv_ne_neg1 h_inv_ne_1).comp u h_deriv_inv
  have h_quad : HasDerivAt (fun x : ℝ ↦ (1 / 2) * x ^ 2) u u := by
    convert (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ) using 1; ring
  have h_inner : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).sub_const 1
  convert (h_quad.mul h_deriv_arccos).sub
    ((HasDerivAt.sqrt h_inner (ne_of_gt hu2_sub_pos)).const_mul (1 / 2 : ℝ)) using 1
  have h_sqrt_div : √(1 - (1 / u) ^ 2) = √(u ^ 2 - 1) / u := by
    rw [h_inv_sq, Real.sqrt_div (le_of_lt hu2_sub_pos), Real.sqrt_sq (le_of_lt hu_pos)]
  rw [h_sqrt_div]; have h_sqrt_ne : √(u ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu2_sub_pos)
  field_simp [hu0, h_sqrt_ne]; ring
/-- The cumulative distribution function $F_g(d, x) = \int_0^x P_g(t)\,dt$ of the nearest-neighbor
distance in a grid CGM with separation $d$. -/
noncomputable def gridNearestDistCdf (d x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x ≤ d / 2 then Real.pi * x ^ 2 / d ^ 2
  else if x ≤ √2 * d / 2 then
    Real.pi * x ^ 2 / d ^ 2 - (4 * x ^ 2 / d ^ 2) * Real.arccos (d / (2 * x)) +
      (2 / d) * √(x ^ 2 - d ^ 2 / 4)
  else 1
@[simp, grind =]
theorem gridNearestDistCdf_zero {d : ℝ} (hd : 0 ≤ d) : gridNearestDistCdf d 0 = 0 := by
  simp [gridNearestDistCdf, show (0 : ℝ) ≤ d / 2 by positivity]
@[simp, grind =]
theorem gridNearestDistCdf_half {d : ℝ} (hd : 0 < d) :
    gridNearestDistCdf d (d / 2) = Real.pi / 4 := by
  have h1 : ¬ d / 2 < 0 := not_lt.mpr (by positivity)
  simp only [gridNearestDistCdf, h1, ↓reduceIte, le_refl]; field_simp [ne_of_gt hd]; ring
@[simp, grind =]
theorem gridNearestDistCdf_sqrt_two_half {d : ℝ} (hd : 0 < d) :
    gridNearestDistCdf d (√2 * d / 2) = 1 := by
  have h1 : ¬ √2 * d / 2 < 0 := not_lt.mpr (by positivity)
  have h2 : ¬ √2 * d / 2 ≤ d / 2 := not_le.mpr (half_lt_sqrt_two_div_two hd)
  simp only [gridNearestDistCdf, h1, h2, ↓reduceIte, le_refl]
  have h_sq : (√2 * d / 2) ^ 2 = d ^ 2 / 2 := by
    calc (√2 * d / 2) ^ 2 = (√2) ^ 2 * d ^ 2 / 4 := by ring
    _ = 2 * d ^ 2 / 4 := by rw [Real.sq_sqrt (by norm_num)]
    _ = d ^ 2 / 2 := by ring
  have h_div : d / (2 * (√2 * d / 2)) = 1 / √2 := by
    have hd_ne : d ≠ 0 := ne_of_gt hd; have h2_ne : (√2 : ℝ) ≠ 0 := ne_of_gt sqrt_two_pos
    field_simp
  rw [h_sq, h_div, arccos_inv_sqrt_two, show d ^ 2 / 2 - d ^ 2 / 4 = (d / 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  field_simp [ne_of_gt hd]; ring
private lemma gridNearestDistCdf_eq_sub_arccosMulAntideriv {d x : ℝ} (hd : 0 < d)
    (hdx : d / 2 ≤ x) (hx2 : x ≤ √2 * d / 2) :
    gridNearestDistCdf d x = Real.pi * x ^ 2 / d ^ 2 - 2 * arccosMulAntideriv (2 * x / d) := by
  rcases eq_or_lt_of_le hdx with rfl | hlt
  · rw [gridNearestDistCdf_half hd, show 2 * (d / 2) / d = 1 by field_simp [ne_of_gt hd],
      arccosMulAntideriv_one]
    field_simp [ne_of_gt hd]; ring
  · have hx0 : ¬ x < 0 := not_lt.mpr (by linarith)
    simp only [gridNearestDistCdf, arccosMulAntideriv, hx0, not_le.mpr hlt, hx2, ↓reduceIte]
    have h_sqrt : (2 * x / d) ^ 2 - 1 = (2 / d) ^ 2 * (x ^ 2 - d ^ 2 / 4) := by
      field_simp [ne_of_gt hd]; ring
    rw [one_div_div (2 * x) d, h_sqrt, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
/-- On $0 < x < d / 2$, the derivative of $F_g(d, x)$ is $P_g(x) = \frac{2\pi x}{d^2}$. -/
theorem hasDerivAt_gridNearestDistCdf_lower {d x : ℝ} (hx0 : 0 < x) (hxd : x < d / 2) :
    HasDerivAt (gridNearestDistCdf d) (gridNearestDistPdf d x) x := by
  rw [gridNearestDistPdf_of_le_half (le_of_lt hx0) (le_of_lt hxd)]
  have h_deriv : HasDerivAt (fun y : ℝ ↦ Real.pi * y ^ 2 / d ^ 2) (2 * Real.pi * x / d ^ 2) x := by
    convert ((hasDerivAt_pow 2 x).const_mul Real.pi).div_const (d ^ 2) using 1; ring
  refine h_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx0 hxd] with y hy
  simp [gridNearestDistCdf, not_lt.mpr (le_of_lt hy.1), le_of_lt hy.2]
/-- On $d / 2 < x < \sqrt{2} d / 2$, the derivative of $F_g(d, x)$ is $P_g(x)$. -/
theorem hasDerivAt_gridNearestDistCdf_upper {d x : ℝ} (hd : 0 < d) (hdx : d / 2 < x)
    (hx2 : x < √2 * d / 2) : HasDerivAt (gridNearestDistCdf d) (gridNearestDistPdf d x) x := by
  rw [gridNearestDistPdf_of_half_le_eq_sub hd (le_of_lt hdx) (le_of_lt hx2)]
  have hu_gt : 1 < 2 * x / d := by rw [one_lt_div hd]; linarith
  have h_quad : HasDerivAt (fun y : ℝ ↦ Real.pi * y ^ 2 / d ^ 2) (2 * Real.pi * x / d ^ 2) x := by
    convert ((hasDerivAt_pow 2 x).const_mul Real.pi).div_const (d ^ 2) using 1; ring
  have h_lin : HasDerivAt (fun y : ℝ ↦ 2 * y / d) (2 / d) x :=
    (((hasDerivAt_id x).const_mul 2).div_const d).congr_deriv (by ring)
  have h_comp : HasDerivAt (fun y : ℝ ↦ 2 * arccosMulAntideriv (2 * y / d))
        ((8 * x / d ^ 2) * Real.arccos (d / (2 * x))) x := by
    refine ((HasDerivAt.comp x (hasDerivAt_arccosMulAntideriv hu_gt) h_lin).const_mul 2).congr_deriv
      ?_
    rw [one_div_div (2 * x) d]; ring
  refine (h_quad.sub h_comp).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hdx hx2] with y hy
  exact gridNearestDistCdf_eq_sub_arccosMulAntideriv hd (le_of_lt hy.1) (le_of_lt hy.2)
/-- The integral of $P_g(x)$ over $[0, d / 2]$ is $\pi / 4$. -/
theorem integral_gridNearestDistPdf_zero_to_half {d : ℝ} (hd : 0 < d) :
    (∫ x in (0 : ℝ)..(d / 2), gridNearestDistPdf d x) = Real.pi / 4 := by
  have h_cont : ContinuousOn (gridNearestDistCdf d) (Set.Icc 0 (d / 2)) := by
    have h_eq : Set.EqOn (fun x : ℝ ↦ Real.pi * x ^ 2 / d ^ 2) (gridNearestDistCdf d)
        (Set.Icc 0 (d / 2)) := fun x hx ↦ by simp [gridNearestDistCdf, not_lt.mpr hx.1, hx.2]
    exact (by fun_prop : ContinuousOn (fun x : ℝ ↦ Real.pi * x ^ 2 / d ^ 2) _).congr h_eq.symm
  rw [integral_eq_sub_of_hasDerivAt_of_le (by positivity) h_cont
    (fun x hx ↦ hasDerivAt_gridNearestDistCdf_lower hx.1 hx.2)
    ((continuous_gridNearestDistPdf hd).intervalIntegrable _ _),
    gridNearestDistCdf_half hd, gridNearestDistCdf_zero (le_of_lt hd), sub_zero]
/-- The integral of $P_g(x)$ over $[d / 2, \sqrt{2} d / 2]$ is $1 - \pi / 4$. -/
theorem integral_gridNearestDistPdf_half_to_sqrt_two_half {d : ℝ} (hd : 0 < d) :
    (∫ x in (d / 2)..(√2 * d / 2), gridNearestDistPdf d x) = 1 - Real.pi / 4 := by
  have h_cont : ContinuousOn (gridNearestDistCdf d) (Set.Icc (d / 2) (√2 * d / 2)) := by
    have h_eq : Set.EqOn
          (fun x : ℝ ↦ Real.pi * x ^ 2 / d ^ 2 - 2 * arccosMulAntideriv (2 * x / d))
          (gridNearestDistCdf d) (Set.Icc (d / 2) (√2 * d / 2)) :=
      fun x hx ↦ (gridNearestDistCdf_eq_sub_arccosMulAntideriv hd hx.1 hx.2).symm
    refine ContinuousOn.congr ?_ h_eq.symm
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.mul continuousOn_const ?_)
    refine continuousOn_arccosMulAntideriv.comp (by fun_prop) fun x hx ↦ ?_
    change 1 ≤ 2 * x / d; rw [le_div_iff₀ hd]; linarith [hx.1]
  rw [integral_eq_sub_of_hasDerivAt_of_le (half_le_sqrt_two_div_two (le_of_lt hd)) h_cont
    (fun x hx ↦ hasDerivAt_gridNearestDistCdf_upper hd hx.1 hx.2)
    ((continuous_gridNearestDistPdf hd).intervalIntegrable _ _),
    gridNearestDistCdf_sqrt_two_half hd, gridNearestDistCdf_half hd]
/-- The nearest-neighbor distance PDF $P_g(x)$ integrates to $1$ over $[0, \sqrt{2} d / 2]$. -/
theorem integral_gridNearestDistPdf {d : ℝ} (hd : 0 < d) :
    (∫ x in (0 : ℝ)..(√2 * d / 2), gridNearestDistPdf d x) = 1 := by
  rw [← integral_add_adjacent_intervals
    ((continuous_gridNearestDistPdf hd).intervalIntegrable 0 (d / 2))
    ((continuous_gridNearestDistPdf hd).intervalIntegrable (d / 2) (√2 * d / 2)),
    integral_gridNearestDistPdf_zero_to_half hd,
    integral_gridNearestDistPdf_half_to_sqrt_two_half hd]
  ring

/-! ### Section 4: Auxiliary Integral $\Psi(x)$, Factor $\zeta_g(d)$, and $k = 1$ AMSE -/
/-- The auxiliary integral $\Psi(x) = \int_1^{\sqrt{2}} u e^{-u x} \arccos(1 / u)\,du$. -/
noncomputable def psiGrid (x : ℝ) : ℝ :=
  ∫ u in (1 : ℝ)..√2, u * Real.exp (-u * x) * Real.arccos (1 / u)
/-- The polynomial-exponential approximation
$\Psi_{\mathrm{approx}}(x) = (0.2854 - 0.0725 x + 0.0108 x^2) e^{-x}$ from Section III-C. -/
noncomputable def psiGridPolyApprox (x : ℝ) : ℝ :=
  (0.2854 - 0.0725 * x + 0.0108 * x ^ 2) * Real.exp (-x)
theorem psiGrid_def (x : ℝ) :
    psiGrid x = ∫ u in (1 : ℝ)..√2, u * Real.exp (-u * x) * Real.arccos (1 / u) := by rfl
private lemma continuousOn_psiGrid_integrand (x : ℝ) :
    ContinuousOn (fun u : ℝ ↦ u * Real.exp (-u * x) * Real.arccos (1 / u)) (Set.Icc 1 √2) := by
  refine ContinuousOn.mul (by fun_prop) (Real.continuous_arccos.comp_continuousOn ?_)
  exact ContinuousOn.div continuousOn_const continuousOn_id fun u hu ↦ by linarith [hu.1]
private lemma continuousOn_u_arccos :
    ContinuousOn (fun u : ℝ ↦ u * Real.arccos (1 / u)) (Set.Icc 1 √2) := by
  refine ContinuousOn.mul continuousOn_id (Real.continuous_arccos.comp_continuousOn ?_)
  exact ContinuousOn.div continuousOn_const continuousOn_id fun u hu ↦ by linarith [hu.1]
private lemma integral_u_arccos :
    (∫ u in (1 : ℝ)..√2, u * Real.arccos (1 / u)) = Real.pi / 4 - 1 / 2 := by
  rw [integral_eq_sub_of_hasDerivAt_of_le (le_of_lt one_lt_sqrt_two)
    (continuousOn_arccosMulAntideriv.mono fun u hu ↦ hu.1)
    (fun u hu ↦ hasDerivAt_arccosMulAntideriv hu.1)
    (continuousOn_u_arccos.intervalIntegrable_of_Icc (le_of_lt one_lt_sqrt_two)),
    arccosMulAntideriv_sqrt_two, arccosMulAntideriv_one, sub_zero]
/-- At $x = 0$, $\Psi(0) = \int_1^{\sqrt{2}} u \arccos(1/u)\,du = \frac{\pi}{4} - \frac{1}{2}$. -/
@[simp, grind =]
theorem psiGrid_zero : psiGrid 0 = Real.pi / 4 - 1 / 2 := by
  unfold psiGrid; rw [integral_congr (g := fun u : ℝ ↦ u * Real.arccos (1 / u)) (fun u _ ↦ by simp),
    integral_u_arccos]
/-- For $x \ge 0$, $\Psi(x) \ge e^{-\sqrt{2} x} (\pi / 4 - 1 / 2)$. -/
theorem exp_mul_pi_div_four_sub_half_le_psiGrid {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-√2 * x) * (Real.pi / 4 - 1 / 2) ≤ psiGrid x := by
  rw [← integral_u_arccos, psiGrid_def, ← intervalIntegral.integral_const_mul]
  refine integral_mono_on (le_of_lt one_lt_sqrt_two)
    ((continuousOn_u_arccos.const_mul _).intervalIntegrable_of_Icc (le_of_lt one_lt_sqrt_two))
    ((continuousOn_psiGrid_integrand x).intervalIntegrable_of_Icc (le_of_lt one_lt_sqrt_two))
    fun u hu ↦ ?_
  have hu_pos : 0 ≤ u := by linarith [hu.1]
  have h_exp : Real.exp (-√2 * x) ≤ Real.exp (-u * x) := Real.exp_le_exp.mpr (by nlinarith [hu.2])
  calc Real.exp (-√2 * x) * (u * Real.arccos (1 / u))
      = u * Real.exp (-√2 * x) * Real.arccos (1 / u) := by ring
    _ ≤ u * Real.exp (-u * x) * Real.arccos (1 / u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_exp hu_pos)
        (Real.arccos_nonneg (1 / u))
/-- For $x \ge 0$, $\Psi(x) \le e^{-x} (\pi / 4 - 1 / 2)$. -/
theorem psiGrid_le_exp_mul_pi_div_four_sub_half {x : ℝ} (hx : 0 ≤ x) :
    psiGrid x ≤ Real.exp (-x) * (Real.pi / 4 - 1 / 2) := by
  rw [← integral_u_arccos, psiGrid_def, ← intervalIntegral.integral_const_mul]
  refine integral_mono_on (le_of_lt one_lt_sqrt_two)
    ((continuousOn_psiGrid_integrand x).intervalIntegrable_of_Icc (le_of_lt one_lt_sqrt_two))
    ((continuousOn_u_arccos.const_mul _).intervalIntegrable_of_Icc (le_of_lt one_lt_sqrt_two))
    fun u hu ↦ ?_
  have hu_pos : 0 ≤ u := by linarith [hu.1]
  have h_exp : Real.exp (-u * x) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by nlinarith [hu.1])
  calc u * Real.exp (-u * x) * Real.arccos (1 / u)
      ≤ u * Real.exp (-x) * Real.arccos (1 / u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_exp hu_pos)
          (Real.arccos_nonneg (1 / u))
    _ = Real.exp (-x) * (u * Real.arccos (1 / u)) := by ring
/-- The auxiliary integral $\Psi(x)$ is strictly positive for all $x \ge 0$. -/
theorem psiGrid_pos {x : ℝ} (hx : 0 ≤ x) : 0 < psiGrid x := by
  have hpi : 0 < Real.pi / 4 - 1 / 2 := by linarith [Real.pi_gt_three]
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpi) (exp_mul_pi_div_four_sub_half_le_psiGrid hx)
theorem psiGrid_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ psiGrid x := le_of_lt (psiGrid_pos hx)
/-- The closed-form grid CGM correlation factor $\zeta_g(d, \beta)$ from Section III-C. -/
noncomputable def zetaGrid (d beta : ℝ) : ℝ :=
  (Real.pi * beta ^ 2 / (2 * d ^ 2)) *
      (1 - (1 + √2 * d / beta) * Real.exp (-√2 * d / beta)) -
    2 * psiGrid (d / beta)
/-- The integral definition $\int_0^{\sqrt{2} d / 2} e^{-2x/\beta} P_g(x)\,dx$ of $\zeta_g$. -/
noncomputable def zetaGridIntegral (d beta : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(√2 * d / 2), Real.exp (-2 * x / beta) * gridNearestDistPdf d x
theorem zetaGrid_def (d beta : ℝ) : zetaGrid d beta =
      (Real.pi * beta ^ 2 / (2 * d ^ 2)) *
          (1 - (1 + √2 * d / beta) * Real.exp (-√2 * d / beta)) -
        2 * psiGrid (d / beta) := by rfl
theorem zetaGridIntegral_def (d beta : ℝ) : zetaGridIntegral d beta =
      ∫ x in (0 : ℝ)..(√2 * d / 2), Real.exp (-2 * x / beta) * gridNearestDistPdf d x := by rfl
/-- Closed-form evaluation of $\int_0^b \frac{2\pi x}{d^2} e^{-2x/\beta}\,dx$ for $\beta \ne 0$. -/
theorem integral_two_pi_mul_exp_grid {d beta : ℝ} (hbeta : beta ≠ 0) (b : ℝ) :
    (∫ x in (0 : ℝ)..b, (2 * Real.pi * x / d ^ 2) * Real.exp (-2 * x / beta)) =
      (Real.pi * beta ^ 2 / (2 * d ^ 2)) *
        (1 - (1 + 2 * b / beta) * Real.exp (-2 * b / beta)) := by
  let F : ℝ → ℝ := fun x ↦
    -(Real.pi * beta / (2 * d ^ 2)) * (2 * x + beta) * Real.exp (-2 * x / beta)
  have hderiv : ∀ x ∈ Set.uIcc 0 b,
      HasDerivAt F ((2 * Real.pi * x / d ^ 2) * Real.exp (-2 * x / beta)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -(Real.pi * beta / (2 * d ^ 2)) * (2 * y + beta))
        (-(Real.pi * beta / (2 * d ^ 2)) * 2) x :=
      (((hasDerivAt_id x).const_mul 2).add_const beta).const_mul _ |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * y / beta))
        (Real.exp (-2 * x / beta) * (-2 / beta)) x :=
      ((((hasDerivAt_id x).const_mul (-2)).div_const beta).congr_deriv (by ring)).exp
    convert h1.mul h2 using 1; field_simp [hbeta]; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 b)]
  dsimp [F]; simp only [mul_zero, zero_div, Real.exp_zero, zero_add, mul_one]
  field_simp [hbeta]; ring
/-- Substitution identity relating the corner-cap integral on $[d/2, \sqrt{2}d/2]$ to
$\Psi(d/\beta)$. -/
theorem integral_arccos_exp_eq_two_mul_psiGrid {d beta : ℝ} (hd : 0 < d) :
    (∫ x in (d / 2)..(√2 * d / 2),
      (8 * x / d ^ 2) * Real.exp (-2 * x / beta) * Real.arccos (d / (2 * x))) =
      2 * psiGrid (d / beta) := by
  have hd_ne : d ≠ 0 := ne_of_gt hd
  let g : ℝ → ℝ := fun u ↦ (4 / d) * (u * Real.exp (-u * (d / beta)) * Real.arccos (1 / u))
  have h_congr : (∫ x in (d / 2)..(√2 * d / 2),
        (8 * x / d ^ 2) * Real.exp (-2 * x / beta) * Real.arccos (d / (2 * x))) =
      ∫ x in (d / 2)..(√2 * d / 2), g ((2 / d) * x) := by
    refine integral_congr fun x _ ↦ ?_
    dsimp [g]; have h1 : (4 / d) * ((2 / d) * x) = 8 * x / d ^ 2 := by ring
    have h2 : -((2 / d) * x) * (d / beta) = -2 * x / beta := by field_simp [hd_ne]
    have h3 : 1 / ((2 / d) * x) = d / (2 * x) := by field_simp [hd_ne]
    rw [← mul_assoc, ← mul_assoc, h1, h2, h3]
  rw [h_congr, integral_comp_mul_left g (div_ne_zero two_ne_zero hd_ne),
    show (2 / d) * (d / 2) = 1 by field_simp [hd_ne],
    show (2 / d) * (√2 * d / 2) = √2 by field_simp [hd_ne]]
  dsimp [g]; rw [intervalIntegral.integral_const_mul, ← psiGrid_def]
  simp only [inv_div]; field_simp [hd_ne]; ring
/-- Exact evaluation of the grid CGM correlation expectation for all $d > 0$ and $\beta > 0$. -/
theorem zetaGridIntegral_eq_zetaGrid {d beta : ℝ} (hd : 0 < d) (hbeta : 0 < beta) :
    zetaGridIntegral d beta = zetaGrid d beta := by
  unfold zetaGridIntegral
  have h_cont : Continuous (fun x : ℝ ↦ Real.exp (-2 * x / beta) * gridNearestDistPdf d x) :=
    Continuous.mul (by fun_prop) (continuous_gridNearestDistPdf hd)
  rw [← integral_add_adjacent_intervals (h_cont.intervalIntegrable 0 (d / 2))
    (h_cont.intervalIntegrable (d / 2) (√2 * d / 2))]
  have h_lower : (∫ x in (0 : ℝ)..(d / 2), Real.exp (-2 * x / beta) * gridNearestDistPdf d x) =
      ∫ x in (0 : ℝ)..(d / 2), (2 * Real.pi * x / d ^ 2) * Real.exp (-2 * x / beta) := by
    refine integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ d / 2)] at hx
    rw [gridNearestDistPdf_of_le_half hx.1 hx.2, mul_comm]
  have h_upper : (∫ x in (d / 2)..(√2 * d / 2), Real.exp (-2 * x / beta) * gridNearestDistPdf d x) =
      (∫ x in (d / 2)..(√2 * d / 2), (2 * Real.pi * x / d ^ 2) * Real.exp (-2 * x / beta)) -
      (∫ x in (d / 2)..(√2 * d / 2),
        (8 * x / d ^ 2) * Real.exp (-2 * x / beta) * Real.arccos (d / (2 * x))) := by
    have h_congr :
        (∫ x in (d / 2)..(√2 * d / 2), Real.exp (-2 * x / beta) * gridNearestDistPdf d x) =
        ∫ x in (d / 2)..(√2 * d / 2),
          ((2 * Real.pi * x / d ^ 2) * Real.exp (-2 * x / beta) -
            (8 * x / d ^ 2) * Real.exp (-2 * x / beta) * Real.arccos (d / (2 * x))) := by
      refine integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (half_le_sqrt_two_div_two (le_of_lt hd))] at hx
      rw [gridNearestDistPdf_of_half_le_eq_sub hd hx.1 hx.2]; ring
    rw [h_congr, intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (half_le_sqrt_two_div_two (le_of_lt hd))]
    refine ContinuousOn.mul (by fun_prop) (Real.continuous_arccos.comp_continuousOn ?_)
    exact ContinuousOn.div continuousOn_const (by fun_prop) fun x hx ↦ by linarith [hx.1]
  rw [h_lower, h_upper, ← add_sub_assoc,
    integral_add_adjacent_intervals
      ((by fun_prop : Continuous _).intervalIntegrable 0 (d / 2))
      ((by fun_prop : Continuous _).intervalIntegrable (d / 2) (√2 * d / 2)),
    integral_two_pi_mul_exp_grid (ne_of_gt hbeta),
    integral_arccos_exp_eq_two_mul_psiGrid hd]
  unfold zetaGrid; rw [show 2 * (√2 * d / 2) / beta = √2 * d / beta by ring,
    show -2 * (√2 * d / 2) / beta = -√2 * d / beta by ring]
/-- The $k = 1$ grid CGM average mean squared error (AMSE) from Section III-C. -/
noncomputable def amseGridK1 (alpha beta sigmaSq d : ℝ) : ℝ :=
  alpha + sigmaSq - (alpha ^ 2 / (alpha + sigmaSq)) * zetaGrid d beta
theorem amseGridK1_def (alpha beta sigmaSq d : ℝ) : amseGridK1 alpha beta sigmaSq d =
      alpha + sigmaSq - (alpha ^ 2 / (alpha + sigmaSq)) * zetaGrid d beta := by rfl
/-- The expectation of the $k = 1$ conditional MSE with respect to $P_g(x)$ equals `amseGridK1`. -/
theorem integral_mse_grid_k1_eq_amseGridK1 {alpha beta sigmaSq d : ℝ}
    (hd : 0 < d) (hbeta : 0 < beta) : (∫ x in (0 : ℝ)..(√2 * d / 2),
      (alpha + sigmaSq - (alpha ^ 2 / (alpha + sigmaSq)) * Real.exp (-2 * x / beta)) *
        gridNearestDistPdf d x) =
      amseGridK1 alpha beta sigmaSq d := by
  have h_pdf_int : IntervalIntegrable (gridNearestDistPdf d) volume 0 (√2 * d / 2) :=
    (continuous_gridNearestDistPdf hd).intervalIntegrable _ _
  have h_exp_int : IntervalIntegrable
        (fun x : ℝ ↦ Real.exp (-2 * x / beta) * gridNearestDistPdf d x)
        volume 0 (√2 * d / 2) :=
    (Continuous.mul (by fun_prop) (continuous_gridNearestDistPdf hd)).intervalIntegrable _ _
  have h_congr : (∫ x in (0 : ℝ)..(√2 * d / 2),
        (alpha + sigmaSq - (alpha ^ 2 / (alpha + sigmaSq)) * Real.exp (-2 * x / beta)) *
          gridNearestDistPdf d x) =
      ∫ x in (0 : ℝ)..(√2 * d / 2),
        ((alpha + sigmaSq) * gridNearestDistPdf d x -
          (alpha ^ 2 / (alpha + sigmaSq)) *
            (Real.exp (-2 * x / beta) * gridNearestDistPdf d x)) := integral_congr fun x _ ↦ by ring
  rw [h_congr, intervalIntegral.integral_sub (h_pdf_int.const_mul _) (h_exp_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_gridNearestDistPdf hd, mul_one, ← zetaGridIntegral_def,
    zetaGridIntegral_eq_zetaGrid hd hbeta, amseGridK1_def]

/-! ### Section 5: Discrepancy in the Intermediate Integral Split of $\zeta_g(d)$ -/
/-- The intermediate two-integral sum printed in the first line of the $\zeta_g(d)$ display in
Section III-C. -/
noncomputable def zetaGridPrintedSplit (d beta : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(d / 2), (2 * Real.pi * x / d ^ 2) * Real.exp (-2 * x / beta)) +
    (∫ x in (d / 2)..(√2 * d / 2),
      (8 * x / d ^ 2) * Real.exp (-2 * x / beta) * Real.arccos (d / (2 * x)))
/-- Exact closed-form evaluation of `zetaGridPrintedSplit d beta` in terms of $\Psi(d / \beta)$. -/
theorem zetaGridPrintedSplit_eq {d beta : ℝ} (hd : 0 < d) (hbeta : 0 < beta) :
    zetaGridPrintedSplit d beta =
      (Real.pi * beta ^ 2 / (2 * d ^ 2)) *
        (1 - (1 + d / beta) * Real.exp (-d / beta)) +
      2 * psiGrid (d / beta) := by
  unfold zetaGridPrintedSplit; rw [integral_two_pi_mul_exp_grid (ne_of_gt hbeta),
    integral_arccos_exp_eq_two_mul_psiGrid hd,
    show 2 * (d / 2) / beta = d / beta by ring,
    show -2 * (d / 2) / beta = -d / beta by ring]
/-- Exact difference between `zetaGridPrintedSplit d beta` and `zetaGrid d beta`. -/
theorem zetaGridPrintedSplit_sub_zetaGrid {d beta : ℝ} (hd : 0 < d) (hbeta : 0 < beta) :
    zetaGridPrintedSplit d beta - zetaGrid d beta =
      4 * psiGrid (d / beta) -
        ∫ x in (d / 2)..(√2 * d / 2), (2 * Real.pi * x / d ^ 2) * Real.exp (-2 * x / beta) := by
  have h_adj : (∫ x in (0 : ℝ)..(d / 2), (2 * Real.pi * x / d ^ 2) * Real.exp (-2 * x / beta)) +
      (∫ x in (d / 2)..(√2 * d / 2), (2 * Real.pi * x / d ^ 2) * Real.exp (-2 * x / beta)) =
      ∫ x in (0 : ℝ)..(√2 * d / 2), (2 * Real.pi * x / d ^ 2) * Real.exp (-2 * x / beta) :=
    integral_add_adjacent_intervals
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  unfold zetaGridPrintedSplit zetaGrid; rw [integral_arccos_exp_eq_two_mul_psiGrid hd]
  have h_full := integral_two_pi_mul_exp_grid (d := d) (ne_of_gt hbeta) (√2 * d / 2)
  rw [show 2 * (√2 * d / 2) / beta = √2 * d / beta by ring,
    show -2 * (√2 * d / 2) / beta = -√2 * d / beta by ring] at h_full
  linarith
/-- For all $d > 0$ and $\beta > 0$,
$\zeta_g^{\mathrm{split}}(d, \beta) \ge e^{-\sqrt{2} d / \beta} (\frac{3\pi}{4} - 1)$. -/
theorem exp_mul_three_pi_div_four_sub_one_le_zetaGridPrintedSplit {d beta : ℝ}
    (hd : 0 < d) (hbeta : 0 < beta) :
    Real.exp (-√2 * (d / beta)) * (3 * Real.pi / 4 - 1) ≤ zetaGridPrintedSplit d beta := by
  unfold zetaGridPrintedSplit; rw [integral_arccos_exp_eq_two_mul_psiGrid hd]
  have h_psi := exp_mul_pi_div_four_sub_half_le_psiGrid (by positivity : 0 ≤ d / beta)
  have h_first : Real.exp (-√2 * (d / beta)) * (Real.pi / 4) ≤
        ∫ x in (0 : ℝ)..(d / 2), (2 * Real.pi * x / d ^ 2) * Real.exp (-2 * x / beta) := by
    have h_base : (∫ x in (0 : ℝ)..(d / 2), 2 * Real.pi * x / d ^ 2) = Real.pi / 4 := by
      rw [← integral_gridNearestDistPdf_zero_to_half hd]
      refine integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ d / 2)] at hx
      exact (gridNearestDistPdf_of_le_half hx.1 hx.2).symm
    rw [← h_base, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on (by positivity : (0 : ℝ) ≤ d / 2)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun x hx ↦ ?_
    have h_nonneg : 0 ≤ 2 * Real.pi * x / d ^ 2 := by have : 0 ≤ x := hx.1; positivity
    have h_le : -√2 * (d / beta) ≤ -2 * x / beta := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hbeta)
      have : 1 * d ≤ √2 * d :=
        mul_le_mul_of_nonneg_right (le_of_lt one_lt_sqrt_two) (le_of_lt hd)
      linarith [hx.2]
    calc Real.exp (-√2 * (d / beta)) * (2 * Real.pi * x / d ^ 2)
        = (2 * Real.pi * x / d ^ 2) * Real.exp (-√2 * (d / beta)) := by ring
      _ ≤ (2 * Real.pi * x / d ^ 2) * Real.exp (-2 * x / beta) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_le) h_nonneg
  linarith

/-! ### Section 6: Bounds on $\zeta_g(d, \beta)$, Counterexamples, and General-$k$ Grid AMSE -/
/-- For all $d > 0$ and $\beta > 0$, $e^{-\sqrt{2} d / \beta} \le \zeta_g(d, \beta)$. -/
theorem exp_neg_sqrt_two_mul_div_le_zetaGrid {d beta : ℝ} (hd : 0 < d) (hbeta : 0 < beta) :
    Real.exp (-√2 * d / beta) ≤ zetaGrid d beta := by
  rw [← zetaGridIntegral_eq_zetaGrid hd hbeta, zetaGridIntegral_def]
  have h_lhs : Real.exp (-√2 * d / beta) =
        ∫ x in (0 : ℝ)..(√2 * d / 2), Real.exp (-√2 * d / beta) * gridNearestDistPdf d x := by
    rw [intervalIntegral.integral_const_mul, integral_gridNearestDistPdf hd, mul_one]
  rw [h_lhs]
  refine integral_mono_on (by positivity)
    (((continuous_gridNearestDistPdf hd).const_mul _).intervalIntegrable _ _)
    ((Continuous.mul (by fun_prop) (continuous_gridNearestDistPdf hd)).intervalIntegrable _ _)
    fun x hx ↦ ?_
  have h_exp : Real.exp (-√2 * d / beta) ≤ Real.exp (-2 * x / beta) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hx.2]) (le_of_lt hbeta))
  exact mul_le_mul_of_nonneg_right h_exp (gridNearestDistPdf_nonneg hd x)
/-- For all $d > 0$ and $\beta > 0$, $\zeta_g(d, \beta) > 0$. -/
theorem zetaGrid_pos {d beta : ℝ} (hd : 0 < d) (hbeta : 0 < beta) : 0 < zetaGrid d beta :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_sqrt_two_mul_div_le_zetaGrid hd hbeta)
theorem zetaGrid_nonneg {d beta : ℝ} (hd : 0 < d) (hbeta : 0 < beta) : 0 ≤ zetaGrid d beta :=
  le_of_lt (zetaGrid_pos hd hbeta)
/-- For all $d > 0$ and $\beta > 0$, $\zeta_g(d, \beta) \le 1$. -/
theorem zetaGrid_le_one {d beta : ℝ} (hd : 0 < d) (hbeta : 0 < beta) : zetaGrid d beta ≤ 1 := by
  rw [← zetaGridIntegral_eq_zetaGrid hd hbeta, zetaGridIntegral_def,
    ← integral_gridNearestDistPdf hd]
  refine integral_mono_on (by positivity)
    ((Continuous.mul (by fun_prop) (continuous_gridNearestDistPdf hd)).intervalIntegrable _ _)
    ((continuous_gridNearestDistPdf hd).intervalIntegrable _ _) fun x hx ↦ ?_
  have h_exp : Real.exp (-2 * x / beta) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) (le_of_lt hbeta))
  simpa using mul_le_mul_of_nonneg_right h_exp (gridNearestDistPdf_nonneg hd x)
/-- For all $d > 0$ and $\beta > 0$, $\zeta_g(d, \beta) \le \frac{\pi \beta^2}{2 d^2}$. -/
theorem zetaGrid_le_pi_mul_sq_div {d beta : ℝ} (hd : 0 < d) (hbeta : 0 < beta) :
    zetaGrid d beta ≤ Real.pi * beta ^ 2 / (2 * d ^ 2) := by
  unfold zetaGrid; have h1 : 0 ≤ psiGrid (d / beta) := psiGrid_nonneg (by positivity)
  have h2 : 0 ≤ (Real.pi * beta ^ 2 / (2 * d ^ 2)) *
      ((1 + √2 * d / beta) * Real.exp (-√2 * d / beta)) := by positivity
  linarith
/-- Concrete counterexample at $d = 1, \beta = 10$: `1 < zetaGridPrintedSplit 1 10`. -/
theorem one_lt_zetaGridPrintedSplit_one_ten : 1 < zetaGridPrintedSplit 1 10 := by
  have h_low := exp_mul_three_pi_div_four_sub_one_le_zetaGridPrintedSplit
    (d := 1) (beta := 10) zero_lt_one (by norm_num)
  have h_sqrt2 : (√2 : ℝ) < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_exp : (17 / 20 : ℝ) ≤ Real.exp (-√2 * (1 / 10)) :=
    le_trans (by linarith) (Real.add_one_le_exp (-√2 * (1 / 10)))
  have h_pi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2; exact lt_of_lt_of_le (by nlinarith) h_low
/-- Standing-assumption counterexample at $(d, \beta) = (1, 10)$:
`zetaGridPrintedSplit 1 10 ≠ zetaGrid 1 10`. -/
theorem zetaGridPrintedSplit_ne_zetaGrid_one_ten : zetaGridPrintedSplit 1 10 ≠ zetaGrid 1 10 := by
  linarith [one_lt_zetaGridPrintedSplit_one_ten,
    zetaGrid_le_one (d := 1) (beta := 10) zero_lt_one (by norm_num)]
/-- Standing-assumption counterexample at $(d, \beta) = (1, 10)$:
`zetaGridPrintedSplit 1 10 ≠ zetaGridIntegral 1 10`. -/
theorem zetaGridPrintedSplit_ne_zetaGridIntegral_one_ten :
    zetaGridPrintedSplit 1 10 ≠ zetaGridIntegral 1 10 := by
  rw [zetaGridIntegral_eq_zetaGrid zero_lt_one (by norm_num)]
  exact zetaGridPrintedSplit_ne_zetaGrid_one_ten
/-- Standing-assumption counterexample at $(d, \beta) = (1, 1)$:
`zetaGrid 1 1 < zetaGridPrintedSplit 1 1`. -/
theorem zetaGrid_lt_zetaGridPrintedSplit_one_one : zetaGrid 1 1 < zetaGridPrintedSplit 1 1 := by
  have h_diff := zetaGridPrintedSplit_sub_zetaGrid (d := 1) (beta := 1) zero_lt_one zero_lt_one
  have h_psi := exp_mul_pi_div_four_sub_half_le_psiGrid (x := 1 / 1) (by norm_num)
  have h_cont : Continuous (fun x : ℝ ↦ (2 * Real.pi * x / 1 ^ 2) * Real.exp (-2 * x / 1)) := by
    fun_prop
  have h_int :
      (∫ x in (1 / 2 : ℝ)..(√2 * 1 / 2), (2 * Real.pi * x / 1 ^ 2) * Real.exp (-2 * x / 1)) =
        (Real.pi / 2) * (2 * Real.exp (-1) - (1 + √2) * Real.exp (-√2)) := by
    have h_adj := integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := 1 / 2) (c := √2 * 1 / 2)
      (h_cont.intervalIntegrable _ _) (h_cont.intervalIntegrable _ _)
    have h_half := integral_two_pi_mul_exp_grid (d := 1) (beta := 1) one_ne_zero (1 / 2)
    have h_full := integral_two_pi_mul_exp_grid (d := 1) (beta := 1) one_ne_zero (√2 * 1 / 2)
    rw [show 2 * (1 / 2 : ℝ) / 1 = 1 by ring, show -2 * (1 / 2 : ℝ) / 1 = -1 by ring] at h_half
    rw [show 2 * (√2 * 1 / 2) / 1 = √2 by ring, show -2 * (√2 * 1 / 2) / 1 = -√2 by ring] at h_full
    linarith
  have h_sqrt2_lt : (√2 : ℝ) < 17 / 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 12)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_sqrt2_gt : (7 / 5 : ℝ) < √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_exp_step : (91 / 96 : ℝ) ≤ Real.exp (-(√2 - 1) / 8) :=
    le_trans (by linarith) (Real.add_one_le_exp (-(√2 - 1) / 8))
  have h_exp_pow : ((91 / 96 : ℝ) ^ 8) ≤ Real.exp (-(√2 - 1)) := by
    calc ((91 / 96 : ℝ) ^ 8)
        ≤ (Real.exp (-(√2 - 1) / 8)) ^ 8 := pow_le_pow_left₀ (by norm_num) h_exp_step 8
      _ = Real.exp (8 * (-(√2 - 1) / 8)) := (Real.exp_nat_mul _ 8).symm
      _ = Real.exp (-(√2 - 1)) := by ring_nf
  have h_exp_rel : Real.exp (-1) ≤ (96 / 91 : ℝ) ^ 8 * Real.exp (-√2) := by
    have h_prod : Real.exp (-1) * Real.exp (-(√2 - 1)) = Real.exp (-√2) := by
      rw [← Real.exp_add]; ring_nf
    have h_le : Real.exp (-1) * ((91 / 96 : ℝ) ^ 8) ≤ Real.exp (-√2) := by
      rw [← h_prod]; exact mul_le_mul_of_nonneg_left h_exp_pow (le_of_lt (Real.exp_pos _))
    calc Real.exp (-1) = (96 / 91 : ℝ) ^ 8 * (Real.exp (-1) * (91 / 96 : ℝ) ^ 8) := by ring
      _ ≤ (96 / 91 : ℝ) ^ 8 * Real.exp (-√2) := mul_le_mul_of_nonneg_left h_le (by norm_num)
  have h_pi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h_pi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h_pos_exp : 0 < Real.exp (-√2) := Real.exp_pos _
  have h_inner_le : 2 * Real.exp (-1) - (1 + √2) * Real.exp (-√2) ≤
        (2 * (96 / 91 : ℝ) ^ 8 - 12 / 5) * Real.exp (-√2) := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (12 / 5 : ℝ) ≤ 1 + √2) (le_of_lt h_pos_exp)]
  have h_lhs_le : (Real.pi / 2) * (2 * Real.exp (-1) - (1 + √2) * Real.exp (-√2)) ≤
        (3.15 / 2) * ((2 * (96 / 91 : ℝ) ^ 8 - 12 / 5) * Real.exp (-√2)) :=
    le_trans (mul_le_mul_of_nonneg_left h_inner_le (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (by norm_num) (le_of_lt h_pos_exp)))
  have h_rhs_ge : (3.14 - 2) * Real.exp (-√2) ≤
        4 * (Real.exp (-√2 * (1 / 1)) * (Real.pi / 4 - 1 / 2)) := by
    rw [show Real.exp (-√2 * (1 / 1)) = Real.exp (-√2) by ring_nf]
    calc (3.14 - 2) * Real.exp (-√2)
        ≤ (4 * (Real.pi / 4 - 1 / 2)) * Real.exp (-√2) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h_pos_exp)
      _ = 4 * (Real.exp (-√2) * (Real.pi / 4 - 1 / 2)) := by ring
  have h_num : (3.15 / 2) * ((2 * (96 / 91 : ℝ) ^ 8 - 12 / 5) * Real.exp (-√2)) <
        (3.14 - 2) * Real.exp (-√2) := by
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (by norm_num) h_pos_exp
  linarith
/-- Standing-assumption counterexample at $(d, \beta) = (1, 1)$:
`zetaGridPrintedSplit 1 1 ≠ zetaGrid 1 1`. -/
theorem zetaGridPrintedSplit_ne_zetaGrid_one_one : zetaGridPrintedSplit 1 1 ≠ zetaGrid 1 1 :=
  ne_of_gt zetaGrid_lt_zetaGridPrintedSplit_one_one
/-- Standing-assumption counterexample at $(d, \beta) = (1, 1)$:
`zetaGridPrintedSplit 1 1 ≠ zetaGridIntegral 1 1`. -/
theorem zetaGridPrintedSplit_ne_zetaGridIntegral_one_one :
    zetaGridPrintedSplit 1 1 ≠ zetaGridIntegral 1 1 := by
  rw [zetaGridIntegral_eq_zetaGrid zero_lt_one zero_lt_one]
  exact zetaGridPrintedSplit_ne_zetaGrid_one_one

/-! ### Section 7: General-$k$ Grid CGM Approximate AMSE and Asymptotic Limits -/
/-- As the grid spacing $d \to 0^+$, $\zeta_g(d, \beta) \to 1$. -/
theorem tendsto_zetaGrid_zero {beta : ℝ} (hbeta : 0 < beta) :
    Tendsto (fun d ↦ zetaGrid d beta) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h_low :
      Tendsto (fun d : ℝ ↦ Real.exp (-√2 * d / beta)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h_cont : Continuous (fun d : ℝ ↦ Real.exp (-√2 * d / beta)) := by fun_prop
    have h0 : Real.exp (-√2 * 0 / beta) = 1 := by simp
    rw [← h0]; exact (h_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact exp_neg_sqrt_two_mul_div_le_zetaGrid hd hbeta
  · filter_upwards [self_mem_nhdsWithin] with d hd using zetaGrid_le_one hd hbeta
/-- As the grid spacing $d \to \infty$, $\zeta_g(d, \beta) \to 0$. -/
theorem tendsto_zetaGrid_atTop {beta : ℝ} (hbeta : 0 < beta) :
    Tendsto (fun d ↦ zetaGrid d beta) atTop (nhds 0) := by
  have h_high : Tendsto (fun d : ℝ ↦ Real.pi * beta ^ 2 / (2 * d ^ 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_high ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd using zetaGrid_nonneg hd hbeta
  · filter_upwards [eventually_gt_atTop 0] with d hd using zetaGrid_le_pi_mul_sq_div hd hbeta
/-- The general-$k$ grid CGM approximate average mean squared error (AMSE) from Section III-C. -/
noncomputable def amseGridApprox (alpha beta sigmaSq : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  alpha + sigmaSq - ((k : ℝ) * alpha ^ 2 / ((k : ℝ) * alpha + sigmaSq)) * zetaGrid d beta
theorem amseGridApprox_def (alpha beta sigmaSq : ℝ) (k : ℕ) (d : ℝ) :
    amseGridApprox alpha beta sigmaSq k d =
      alpha + sigmaSq - ((k : ℝ) * alpha ^ 2 / ((k : ℝ) * alpha + sigmaSq)) * zetaGrid d beta := by
  rfl
/-- At $k = 0$, the grid CGM AMSE equals the prior variance $\alpha + \sigma^2$. -/
@[simp, grind =]
theorem amseGridApprox_zero (alpha beta sigmaSq d : ℝ) :
    amseGridApprox alpha beta sigmaSq 0 d = alpha + sigmaSq := by simp [amseGridApprox]
/-- At $k = 1$, `amseGridApprox` coincides with `amseGridK1`. -/
@[simp, grind =]
theorem amseGridApprox_one (alpha beta sigmaSq d : ℝ) :
    amseGridApprox alpha beta sigmaSq 1 d = amseGridK1 alpha beta sigmaSq d := by
  simp [amseGridApprox, amseGridK1]
/-- As $d \to 0^+$, the general-$k$ grid CGM AMSE converges to
$\alpha + \sigma^2 - \frac{k \alpha^2}{k \alpha + \sigma^2}$. -/
theorem tendsto_amseGridApprox_zero {alpha beta sigmaSq : ℝ} (hbeta : 0 < beta) (k : ℕ) :
    Tendsto (fun d ↦ amseGridApprox alpha beta sigmaSq k d)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (alpha + sigmaSq - (k : ℝ) * alpha ^ 2 / ((k : ℝ) * alpha + sigmaSq))) := by
  unfold amseGridApprox; have h := (tendsto_zetaGrid_zero hbeta).const_mul
    ((k : ℝ) * alpha ^ 2 / ((k : ℝ) * alpha + sigmaSq))
  rw [mul_one] at h; exact tendsto_const_nhds.sub h
/-- As $d \to \infty$, the general-$k$ grid CGM AMSE converges to $\alpha + \sigma^2$. -/
theorem tendsto_amseGridApprox_atTop {alpha beta sigmaSq : ℝ} (hbeta : 0 < beta) (k : ℕ) :
    Tendsto (fun d ↦ amseGridApprox alpha beta sigmaSq k d)
      atTop (nhds (alpha + sigmaSq)) := by
  unfold amseGridApprox; have h := (tendsto_zetaGrid_atTop hbeta).const_mul
    ((k : ℝ) * alpha ^ 2 / ((k : ℝ) * alpha + sigmaSq))
  rw [mul_zero] at h; simpa using tendsto_const_nhds.sub h
/-- For $\alpha \ge 0$, $\sigma^2 > 0$, $d > 0$, $\beta > 0$, `amseGridApprox` is antitone in
$k$. -/
theorem amseGridApprox_antitone {alpha beta sigmaSq d : ℝ}
    (halpha : 0 ≤ alpha) (hsigma : 0 < sigmaSq) (hd : 0 < d) (hbeta : 0 < beta) :
    Antitone (fun k : ℕ ↦ amseGridApprox alpha beta sigmaSq k d) := by
  intro k₁ k₂ hk; unfold amseGridApprox
  have hk_le : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  have h_denom1 : 0 < (k₁ : ℝ) * alpha + sigmaSq := by positivity
  have h_denom2 : 0 < (k₂ : ℝ) * alpha + sigmaSq := by positivity
  have h_frac : (k₁ : ℝ) * alpha ^ 2 / ((k₁ : ℝ) * alpha + sigmaSq) ≤
        (k₂ : ℝ) * alpha ^ 2 / ((k₂ : ℝ) * alpha + sigmaSq) := by
    rw [div_le_div_iff₀ h_denom1 h_denom2]
    have h_diff : 0 ≤ ((k₂ : ℝ) - (k₁ : ℝ)) * (alpha ^ 2 * sigmaSq) := by
      have : 0 ≤ (k₂ : ℝ) - (k₁ : ℝ) := sub_nonneg.mpr hk_le; positivity
    linarith
  linarith [mul_le_mul_of_nonneg_right h_frac (zetaGrid_nonneg hd hbeta)]
/-- For $\alpha > 0$, $\sigma^2 > 0$, $d > 0$, $\beta > 0$, `amseGridApprox` is strictly decreasing
in $k$. -/
theorem amseGridApprox_strictAnti {alpha beta sigmaSq d : ℝ}
    (halpha : 0 < alpha) (hsigma : 0 < sigmaSq) (hd : 0 < d) (hbeta : 0 < beta) :
    StrictAnti (fun k : ℕ ↦ amseGridApprox alpha beta sigmaSq k d) := by
  intro k₁ k₂ hk; unfold amseGridApprox
  have hk_lt : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk
  have h_denom1 : 0 < (k₁ : ℝ) * alpha + sigmaSq := by positivity
  have h_denom2 : 0 < (k₂ : ℝ) * alpha + sigmaSq := by positivity
  have h_frac : (k₁ : ℝ) * alpha ^ 2 / ((k₁ : ℝ) * alpha + sigmaSq) <
        (k₂ : ℝ) * alpha ^ 2 / ((k₂ : ℝ) * alpha + sigmaSq) := by
    rw [div_lt_div_iff₀ h_denom1 h_denom2]
    have h_diff : 0 < ((k₂ : ℝ) - (k₁ : ℝ)) * (alpha ^ 2 * sigmaSq) := by
      have : 0 < (k₂ : ℝ) - (k₁ : ℝ) := sub_pos.mpr hk_lt; positivity
    linarith
  linarith [mul_lt_mul_of_pos_right h_frac (zetaGrid_pos hd hbeta)]
/-- For $\alpha > 0$, $\sigma^2 > 0$, $d > 0$, $\beta > 0$, `amseGridApprox` is strictly bounded
below by the multipath fading variance $\sigma^2$. -/
theorem sigmaSq_lt_amseGridApprox {alpha beta sigmaSq d : ℝ}
    (halpha : 0 < alpha) (hsigma : 0 < sigmaSq) (hd : 0 < d) (hbeta : 0 < beta) (k : ℕ) :
    sigmaSq < amseGridApprox alpha beta sigmaSq k d := by
  unfold amseGridApprox; have h_denom : 0 < (k : ℝ) * alpha + sigmaSq := by positivity
  have h_frac_nonneg : 0 ≤ (k : ℝ) * alpha ^ 2 / ((k : ℝ) * alpha + sigmaSq) := by positivity
  have h_mul := mul_le_of_le_one_right h_frac_nonneg (zetaGrid_le_one hd hbeta)
  have h_strict : (k : ℝ) * alpha ^ 2 / ((k : ℝ) * alpha + sigmaSq) < alpha := by
    rw [div_lt_iff₀ h_denom]; nlinarith
  linarith
end Papers.arxiv_2312_06966
