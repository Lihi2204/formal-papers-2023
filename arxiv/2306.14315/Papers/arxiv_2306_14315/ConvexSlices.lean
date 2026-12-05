module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Yu. Glazyrina, Yu. S. Goryacheva, Sz.
   Gy. Révész, "The growth order of the optimal constants in Tur\'{a}n-Er\H{o}d type
   inequalities in $L^q(K,\mu)$", arXiv:2306.14315, https://arxiv.org/abs/2306.14315. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2306_14315.Defs

import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Papers.arxiv_2306_14315.Geometry
import TauCeti.Geometry.Euclidean.Volume.Measure
import Mathlib.Tactic

/-!
# Convex Slice Estimates for Boundary Arc Length and Area (`arXiv:2306.14315`)

Geometric slice-to-total measure lower bounds for compact convex sets $K \subset \mathbb{C}$ of
positive width $w(K) > 0$, supporting Corollaries 1 and 2 of `arXiv:2306.14315`:
- Affine scaling laws for $1$-dimensional Hausdorff measure and $2$-dimensional Lebesgue measure.
- Interior line-segment existence across $K_\delta$, projection lower bound
  $\mathcal{H}^1(\partial K \cap K_\delta) \ge 4\delta$, and bounding-rectangle perimeter upper
  bound $\mathcal{H}^1(\partial K) \le 8$ after normalization $d(K) = 2$.
- Area upper bound $\lambda(K) \le 4 w(K)$ and triangle/trapezoid lower bound
  $\lambda(K_\delta) \ge w(K)\delta$ after normalization $d(K) = 2$.
- Unnormalized slice ratios $\theta = \delta / 2$ (arc length) and $\theta = \delta / 4$ (area).

## Main declarations

- `Papers.«arxiv-2306.14315».hausdorffMeasure_one_image_affineMap`,
  `Papers.«arxiv-2306.14315».volume_image_affineMap`: affine scaling laws.
- `Papers.«arxiv-2306.14315».nonempty_interior_of_width_pos`: nonempty interior for normalized
  compact convex sets of positive width.
- `Papers.«arxiv-2306.14315».hausdorffMeasure_one_frontier_inter_kSlice_ge`,
  `Papers.«arxiv-2306.14315».hausdorffMeasure_one_frontier_le_eight`,
  `Papers.«arxiv-2306.14315».arcLength_kSlice_bounds`: arc-length slice bounds.
- `Papers.«arxiv-2306.14315».volume_le_four_mul_width`,
  `Papers.«arxiv-2306.14315».volume_kSlice_ge`,
  `Papers.«arxiv-2306.14315».volume_kSlice_bounds`: area slice bounds.

## Source correspondence

Source paper: `arXiv:2306.14315`, `main.tex`:
- Section 6 (`Proof of the Corollaries`, lines 1002–1050).

## Formalization notes

In `main.tex:1011`, the proof of Corollary 1 writes `μ(K) ≤ 4(1 + w) ≤ 8`; while `4(1 + w) ≤ 8`
fails when `w > 1` (e.g. `w = 2` on a disk), the bound `μ(∂K) ≤ 8` itself remains valid via the
diameter-bounded rectangle `[-1, 1] × [y_min, y_max]` (`y_max - y_min ≤ d = 2`).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2306_14315

/-! ### 1. Affine scaling of `μH[1]` and `volume` on `ℂ` -/

private noncomputable def unitMulRot {u : ℂ} (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := u⁻¹ * z
  map_add' _ _ := mul_add _ _ _
  map_smul' c z := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  left_inv z := by
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  right_inv z := by
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
  norm_map' z := by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul]

private lemma affineMap_eq_smul_rot_sub {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) :
    ∃ e : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ s : Set ℂ,
      affineMap κ z₀ '' s = ‖κ‖ • (e '' ((fun z : ℂ ↦ z - z₀) '' s)) := by
  let u : ℂ := κ / (‖κ‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg κ),
      div_self (norm_ne_zero_iff.mpr hκ)]
  have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hnorm_ne : (‖κ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
  refine ⟨unitMulRot hu, fun s ↦ ?_⟩
  have hpt : ∀ z : ℂ, affineMap κ z₀ z = ‖κ‖ • unitMulRot hu (z - z₀) := fun z ↦ by
    have hrot : unitMulRot hu (z - z₀) = u * (z - z₀) := rfl
    rw [affineMap_apply, Complex.real_smul, hrot, ← mul_assoc]
    congr 1
    exact (mul_div_cancel₀ κ hnorm_ne).symm
  ext w; simp only [mem_image, mem_smul_set]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨unitMulRot hu (z - z₀), ⟨z - z₀, ⟨z, hz, rfl⟩, rfl⟩, (hpt z).symm⟩
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨z, hz, hpt z⟩

/-- Scaling of $1$-dimensional Hausdorff measure on $\mathbb{C}$ under `affineMap κ z₀`. -/
theorem hausdorffMeasure_one_image_affineMap {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) (s : Set ℂ) :
    μH[1] (affineMap κ z₀ '' s) = ENNReal.ofReal ‖κ‖ * μH[1] s := by
  obtain ⟨e, he⟩ := affineMap_eq_smul_rot_sub hκ z₀
  have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hisom_sub : Isometry (fun z : ℂ ↦ z - z₀) :=
    Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]
  have hrot_meas : μH[1] (e '' ((fun z : ℂ ↦ z - z₀) '' s)) =
      μH[1] ((fun z : ℂ ↦ z - z₀) '' s) :=
    e.toIsometryEquiv.hausdorffMeasure_image 1 _
  rw [he s, Measure.hausdorffMeasure_smul₀ zero_le_one hκ_pos.ne', hrot_meas,
    hisom_sub.hausdorffMeasure_image (Or.inl zero_le_one), NNReal.rpow_one, ENNReal.smul_def,
    smul_eq_mul]
  congr 1
  rw [ENNReal.ofReal]; congr 1; ext; simp

/-- Scaling of $2$-dimensional Lebesgue area measure on $\mathbb{C}$ under `affineMap κ z₀`. -/
theorem volume_image_affineMap {κ : ℂ} (hκ : κ ≠ 0) (z₀ : ℂ) (s : Set ℂ) :
    volume (affineMap κ z₀ '' s) = ENNReal.ofReal (‖κ‖ ^ 2) * volume s := by
  obtain ⟨e, he⟩ := affineMap_eq_smul_rot_sub hκ z₀
  have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hrot_vol : volume (e '' ((fun z : ℂ ↦ z - z₀) '' s)) =
      volume ((fun z : ℂ ↦ z - z₀) '' s) := by
    have hpre : e '' ((fun z : ℂ ↦ z - z₀) '' s) =
        e.toMeasurableEquiv.symm ⁻¹' ((fun z : ℂ ↦ z - z₀) '' s) := by
      ext w; simp only [mem_image, mem_preimage, LinearIsometryEquiv.coe_symm_toMeasurableEquiv]
      exact ⟨fun ⟨y, hy, hyw⟩ ↦ by rw [← hyw, e.symm_apply_apply]; exact hy,
        fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩⟩
    have hmp : MeasurePreserving e.toMeasurableEquiv volume volume := e.measurePreserving
    rw [hpre, hmp.symm.measure_preimage_equiv]
  have hsub_vol : volume ((fun z : ℂ ↦ z - z₀) '' s) = volume s := by
    have hpre : (fun z : ℂ ↦ z - z₀) '' s = (fun z : ℂ ↦ z + z₀) ⁻¹' s := by
      ext w; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨y, hy, hyw⟩ ↦ by rw [← hyw, sub_add_cancel]; exact hy,
        fun hw ↦ ⟨w + z₀, hw, add_sub_cancel_right w z₀⟩⟩
    rw [hpre, MeasureTheory.measure_preimage_add_right]
  rw [he s, Measure.addHaar_smul_of_nonneg volume hκ_pos.le,
    Complex.finrank_real_complex, hrot_vol, hsub_vol]

/-! ### 2. Interior structure of normalized convex bodies -/

private lemma exp_I_neg_pi_div_two :
    Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  simp [neg_div]

private lemma exists_im_ne_zero_of_width_pos {K : Set ℂ} (hK : Bornology.IsBounded K)
    (hw : 0 < width K) : ∃ z₀ ∈ K, z₀.im ≠ 0 := by
  by_contra h
  push Not at h
  have hdir0 : dirWidth K (-Real.pi / 2) = 0 := by
    have hexp := exp_I_neg_pi_div_two
    have himg : (fun z : ℂ ↦ (z * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ))).re) '' K ⊆
        {(0 : ℝ)} := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hexp]
      simp [h z hz]
    rcases K.eq_empty_or_nonempty with rfl | ⟨z₁, hz₁⟩
    · simp [dirWidth_def]
    · have hne :
          ((fun z : ℂ ↦ (z * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ))).re) ''
            K).Nonempty := ⟨_, z₁, hz₁, rfl⟩
      have heq :
          (fun z : ℂ ↦ (z * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ))).re) '' K = {0} :=
        Set.Subset.antisymm himg (Set.singleton_subset_iff.mpr <| by
          obtain ⟨r, hr_mem⟩ := hne
          rwa [← mem_singleton_iff.mp (himg hr_mem)])
      rw [dirWidth_def, heq, csSup_singleton, csInf_singleton, sub_self]
  linarith [width_le_dirWidth hK (-Real.pi / 2)]

/-- A bounded convex set `K ⊂ ℂ` with `diam K = 2`, `0 < width K`, and `-1, 1 ∈ K` has nonempty
interior; moreover `∃ c ∈ interior K, |c.re| ≤ 1 / 3`. -/
theorem nonempty_interior_of_width_pos {K : Set ℂ} (hK : Bornology.IsBounded K)
    (hKconv : Convex ℝ K) (hd : diam K = 2) (hw : 0 < width K)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) :
    ∃ c ∈ interior K, |c.re| ≤ 1 / 3 := by
  obtain ⟨z₀, hz₀, hz₀_im⟩ := exists_im_ne_zero_of_width_pos hK hw
  have hz₀_re : |z₀.re| ≤ 1 :=
    abs_le.mpr (mem_closedBall_of_diam_two hK hd.le hneg hpos hz₀).2.2
  let c : ℂ := (1 / 3 : ℝ) • z₀
  let r : ℝ := min (1 / 6) (|z₀.im| / 6)
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos (abs_pos.mpr hz₀_im) (by norm_num))
  have hball : ball c r ⊆ K := by
    intro w hw_mem
    let d : ℂ := w - c
    have hd_norm : ‖d‖ < r := by simpa [d, dist_eq_norm] using hw_mem
    have hd_re : |d.re| < 1 / 6 :=
      (Complex.abs_re_le_norm d).trans_lt (hd_norm.trans_le (min_le_left _ _))
    have hd_im : |d.im| < |z₀.im| / 6 :=
      (Complex.abs_im_le_norm d).trans_lt (hd_norm.trans_le (min_le_right _ _))
    have hd_div : |d.im / z₀.im| < 1 / 6 := by
      rw [abs_div, div_lt_iff₀ (abs_pos.mpr hz₀_im)]; linarith
    obtain ⟨hd_div_lo, hd_div_hi⟩ := abs_lt.mp hd_div
    let t₃ : ℝ := 1 / 3 + d.im / z₀.im
    let d₁₂ : ℝ := d.re - (d.im / z₀.im) * z₀.re
    let t₁ : ℝ := (1 - t₃ - d₁₂) / 2
    let t₂ : ℝ := (1 - t₃ + d₁₂) / 2
    have ht₃_lo : 1 / 6 < t₃ := by dsimp [t₃]; linarith
    have ht₃_hi : t₃ < 1 / 2 := by dsimp [t₃]; linarith
    have hd₁₂_abs : |d₁₂| < 1 / 3 := by
      have h1 : |(d.im / z₀.im) * z₀.re| ≤ |d.im / z₀.im| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz₀_re
      calc |d₁₂| ≤ |d.re| + |d.im / z₀.im * z₀.re| := abs_sub _ _
        _ < 1 / 6 + 1 / 6 := by linarith
        _ = 1 / 3 := by norm_num
    obtain ⟨hd₁₂_lo, hd₁₂_hi⟩ := abs_lt.mp hd₁₂_abs
    have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith
    have ht₂_pos : 0 < t₂ := by dsimp [t₂]; linarith
    have ht₁₂_pos : 0 < t₁ + t₂ := by linarith
    have hw_eq : w = (t₁ + t₂) • ((t₁ / (t₁ + t₂)) • (-1 : ℂ) + (t₂ / (t₁ + t₂)) • (1 : ℂ)) +
        t₃ • z₀ := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re, Complex.one_re]
        have hsum : (t₁ + t₂) * (t₁ / (t₁ + t₂) * -1 + t₂ / (t₁ + t₂) * 1) = d₁₂ := by
          field_simp [ht₁₂_pos.ne']; dsimp [t₁, t₂]; ring
        rw [hsum]; dsimp [t₃, d₁₂, c, d]; simp; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, zero_add, Complex.neg_im, Complex.one_im, neg_zero,
          mul_zero, add_zero]
        dsimp [t₃, c, d]; simp; field_simp [hz₀_im]; ring
    rw [hw_eq]
    refine hKconv ?_ hz₀ (by positivity) (by linarith : 0 ≤ t₃) (by dsimp [t₁, t₂]; ring)
    exact hKconv hneg hpos (div_nonneg ht₁_pos.le ht₁₂_pos.le)
      (div_nonneg ht₂_pos.le ht₁₂_pos.le) (by field_simp [ht₁₂_pos.ne'])
  refine ⟨c, mem_interior.mpr ⟨ball c r, hball, isOpen_ball, mem_ball_self hr_pos⟩, ?_⟩
  rw [show c.re = (1 / 3 : ℝ) * z₀.re by simp [c], abs_mul, abs_of_nonneg (by norm_num)]
  linarith

private lemma interior_combo_left {K : Set ℂ} (hKconv : Convex ℝ K) {p c : ℂ} (hp : p ∈ K)
    (hc : c ∈ interior K) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • p + t • c ∈ interior K := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  refine mem_interior.mpr ⟨ball ((1 - t) • p + t • c) (t * r), ?_, isOpen_ball,
    mem_ball_self (mul_pos ht0 hr)⟩
  intro y hy
  have hmem : c + t⁻¹ • (y - ((1 - t) • p + t • c)) ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr ht0).le]
    rw [mem_ball, dist_eq_norm] at hy
    calc t⁻¹ * ‖y - ((1 - t) • p + t • c)‖ < t⁻¹ * (t * r) :=
          mul_lt_mul_of_pos_left hy (inv_pos.mpr ht0)
      _ = r := by field_simp [ht0.ne']
  have hy_eq : y = (1 - t) • p + t • (c + t⁻¹ • (y - ((1 - t) • p + t • c))) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel
  rw [hy_eq]
  exact hKconv hp (interior_subset (hball hmem)) (sub_nonneg.mpr ht1) ht0.le (by ring)

private lemma exists_interior_segment_across_slice {K : Set ℂ} (hK : Bornology.IsBounded K)
    (hKconv : Convex ℝ K) (hd : diam K = 2) (hw : 0 < width K)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ q₁ q₂ : ℂ, q₁.re = -δ ∧ q₂.re = δ ∧
      ∀ x ∈ Set.Icc (-δ) δ,
        ((x : ℂ) + ((q₁.im + (x + δ) / (2 * δ) * (q₂.im - q₁.im) : ℝ) : ℂ) * Complex.I) ∈
          interior K := by
  obtain ⟨c, hc_int, hcre⟩ := nonempty_interior_of_width_pos hK hKconv hd hw hneg hpos
  obtain ⟨hδ0, hδ1⟩ := hδ
  let ε : ℝ := (1 - δ) / 4
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε ≤ 1 := by dsimp [ε]; linarith
  let a : ℂ := (1 - ε) • (-1 : ℂ) + ε • c
  let b : ℂ := (1 - ε) • (1 : ℂ) + ε • c
  have ha_int : a ∈ interior K := interior_combo_left hKconv hneg hc_int hε0 hε1
  have hb_int : b ∈ interior K := interior_combo_left hKconv hpos hc_int hε0 hε1
  obtain ⟨hc_lo, hc_hi⟩ := abs_le.mp hcre
  have hare : a.re < -δ := by
    have heq : a.re = -(1 - ε) + ε * c.re := by simp [a, Complex.real_smul]
    have h1 : ε * c.re ≤ ε / 3 := by nlinarith
    have h2 : a.re ≤ -1 + (4 / 3) * ε := by linarith
    dsimp [ε] at h2
    linarith
  have hbre : δ < b.re := by
    have heq : b.re = (1 - ε) + ε * c.re := by simp [b, Complex.real_smul]
    have h1 : -(ε / 3) ≤ ε * c.re := by nlinarith
    have h2 : 1 - (4 / 3) * ε ≤ b.re := by linarith
    dsimp [ε] at h2
    linarith
  have hba : 0 < b.re - a.re := by linarith
  let t₁ : ℝ := (-δ - a.re) / (b.re - a.re)
  let t₂ : ℝ := (δ - a.re) / (b.re - a.re)
  have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hba.le, (div_le_one hba).mpr (by linarith)⟩
  have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hba.le, (div_le_one hba).mpr (by linarith)⟩
  let q₁ : ℂ := (1 - t₁) • a + t₁ • b
  let q₂ : ℂ := (1 - t₂) • a + t₂ • b
  have hq₁_int : q₁ ∈ interior K :=
    hKconv.interior ha_int hb_int (sub_nonneg.mpr ht₁_mem.2) ht₁_mem.1 (by ring)
  have hq₂_int : q₂ ∈ interior K :=
    hKconv.interior ha_int hb_int (sub_nonneg.mpr ht₂_mem.2) ht₂_mem.1 (by ring)
  have hq₁_re : q₁.re = -δ := by
    simp only [q₁, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    dsimp [t₁]; field_simp [hba.ne']; ring
  have hq₂_re : q₂.re = δ := by
    simp only [q₂, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    dsimp [t₂]; field_simp [hba.ne']; ring
  refine ⟨q₁, q₂, hq₁_re, hq₂_re, fun x hx ↦ ?_⟩
  let s : ℝ := (x + δ) / (2 * δ)
  have hs0 : 0 ≤ s := div_nonneg (by linarith [hx.1]) (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hx.2])
  have hpt : (1 - s) • q₁ + s • q₂ =
      ((x : ℂ) + ((q₁.im + s * (q₂.im - q₁.im) : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.I_re, Complex.I_im, mul_zero,
        add_zero, hq₁_re, hq₂_re]
      dsimp [s]; field_simp [hδ0.ne']; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, zero_add, Complex.I_re, Complex.I_im, mul_one]
      ring
  rw [← hpt]
  exact hKconv.interior hq₁_int hq₂_int (sub_nonneg.mpr hs1) hs0 (by ring)

/-! ### 3. Boundary arc-length bounds (`Corollary 1`) -/

private lemma exists_frontier_above_and_below {K : Set ℂ} (hK : IsCompact K) {x y₀ : ℝ}
    (hint : ((x : ℂ) + (y₀ : ℂ) * Complex.I) ∈ interior K) :
    (∃ z ∈ frontier K, z.re = x ∧ y₀ < z.im) ∧
      (∃ z ∈ frontier K, z.re = x ∧ z.im < y₀) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  have hit_pos : ((x : ℂ) + ((y₀ + r / 2 : ℝ) : ℂ) * Complex.I) ∈ K :=
    interior_subset <| hball <| by
      rw [mem_ball, dist_eq_norm]
      have hdiff : ((x : ℂ) + ((y₀ + r / 2 : ℝ) : ℂ) * Complex.I) -
          ((x : ℂ) + (y₀ : ℂ) * Complex.I) = ((r / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
  have hit_neg : ((x : ℂ) + ((y₀ - r / 2 : ℝ) : ℂ) * Complex.I) ∈ K :=
    interior_subset <| hball <| by
      rw [mem_ball, dist_eq_norm]
      have hdiff : ((x : ℂ) + ((y₀ - r / 2 : ℝ) : ℂ) * Complex.I) -
          ((x : ℂ) + (y₀ : ℂ) * Complex.I) = ((-r / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_div,
        abs_neg, abs_of_pos hr, abs_of_pos zero_lt_two]
      exact half_lt_self hr
  let φ : ℝ → ℂ := fun t ↦ (x : ℂ) + (t : ℂ) * Complex.I
  have hφ_cont : Continuous φ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hφ_bdd : Bornology.IsBounded (φ ⁻¹' K) := by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun t ht ↦ ?_⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have him : |t| ≤ ‖φ t‖ := by
      simpa [φ] using Complex.abs_im_le_norm (φ t)
    exact him.trans (hR (φ t) ht)
  have hK_im : IsCompact (φ ⁻¹' K) :=
    isCompact_of_isClosed_isBounded (hK.isClosed.preimage hφ_cont) hφ_bdd
  have hne : (φ ⁻¹' K).Nonempty := ⟨y₀, show φ y₀ ∈ K by simpa [φ] using interior_subset hint⟩
  refine ⟨?_, ?_⟩
  · let y_top : ℝ := sSup (φ ⁻¹' K)
    have hy_mem : y_top ∈ φ ⁻¹' K := hK_im.isClosed.csSup_mem hne hK_im.bddAbove
    have hy_gt : y₀ < y_top :=
      lt_of_lt_of_le (by linarith) (le_csSup hK_im.bddAbove hit_pos)
    refine ⟨φ y_top, ⟨subset_closure hy_mem, fun hint_top ↦ ?_⟩, by simp [φ], by simpa [φ]⟩
    obtain ⟨ε, hε, hball_top⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint_top
    have hmem' : (y_top + ε / 2) ∈ φ ⁻¹' K :=
      show φ (y_top + ε / 2) ∈ K from interior_subset <| hball_top <| by
        rw [mem_ball, dist_eq_norm]
        have hdiff : φ (y_top + ε / 2) - φ y_top = ((ε / 2 : ℝ) : ℂ) * Complex.I := by
          simp [φ]; ring
        rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (half_pos hε).le]
        exact half_lt_self hε
    linarith [le_csSup hK_im.bddAbove hmem']
  · let y_bot : ℝ := sInf (φ ⁻¹' K)
    have hy_mem : y_bot ∈ φ ⁻¹' K := hK_im.isClosed.csInf_mem hne hK_im.bddBelow
    have hy_lt : y_bot < y₀ :=
      lt_of_le_of_lt (csInf_le hK_im.bddBelow hit_neg) (by linarith)
    refine ⟨φ y_bot, ⟨subset_closure hy_mem, fun hint_bot ↦ ?_⟩, by simp [φ], by simpa [φ]⟩
    obtain ⟨ε, hε, hball_bot⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint_bot
    have hmem' : (y_bot - ε / 2) ∈ φ ⁻¹' K :=
      show φ (y_bot - ε / 2) ∈ K from interior_subset <| hball_bot <| by
        rw [mem_ball, dist_eq_norm]
        have hdiff : φ (y_bot - ε / 2) - φ y_bot = ((-ε / 2 : ℝ) : ℂ) * Complex.I := by
          simp [φ]; ring
        rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_div,
          abs_neg, abs_of_pos hε, abs_of_pos zero_lt_two]
        exact half_lt_self hε
    linarith [csInf_le hK_im.bddBelow hmem']

/-- For a normalized compact convex set $K \subset \mathbb{C}$ ($\mathrm{diam}(K) = 2$,
$-1, 1 \in K$) with $w(K) > 0$ and $\delta \in (0, 1)$, the central $\delta$-slice of $\partial K$
has $1$-dimensional Hausdorff measure at least $4\delta$. -/
theorem hausdorffMeasure_one_frontier_inter_kSlice_ge {K : Set ℂ} (hK : IsCompact K)
    (hKconv : Convex ℝ K) (hd : diam K = 2) (hw : 0 < width K)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (4 * δ) ≤ μH[1] (frontier K ∩ kSlice K (-1) 1 δ) := by
  obtain ⟨q₁, q₂, _, _, hseg⟩ := exists_interior_segment_across_slice hK.isBounded hKconv hd hw
    hneg hpos hδ
  let L : ℝ → ℝ := fun x ↦ q₁.im + (x + δ) / (2 * δ) * (q₂.im - q₁.im)
  let S : Set ℂ := frontier K ∩ kSlice K (-1) 1 δ
  let Bpos : Set ℂ := {z ∈ S | L z.re < z.im}
  let Bneg : Set ℂ := {z ∈ S | z.im < L z.re}
  have hL_cont : Continuous fun z : ℂ ↦ L z.re :=
    (continuous_const.add ((Complex.continuous_re.add continuous_const).div_const _ |>.mul
      continuous_const))
  have hS_closed : IsClosed S := by
    rw [show S = frontier K ∩ kSlice K (-1) 1 δ from rfl, kSlice_neg_one_one]
    exact isClosed_frontier.inter
      (hK.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re))
  have hBpos_meas : MeasurableSet Bpos :=
    hS_closed.measurableSet.inter (isOpen_lt hL_cont Complex.continuous_im).measurableSet
  have hBneg_meas : MeasurableSet Bneg :=
    hS_closed.measurableSet.inter (isOpen_lt Complex.continuous_im hL_cont).measurableSet
  have hdisj : Disjoint Bpos Bneg := Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2
  have himgPos : Complex.re '' Bpos = Set.Icc (-δ) δ := by
    ext x; simp only [mem_image, mem_sep_iff, Bpos, S, mem_inter_iff, kSlice_neg_one_one,
      Set.mem_Icc]
    constructor
    · rintro ⟨z, ⟨⟨_, _, hx⟩, _⟩, rfl⟩; exact hx
    · intro hx
      obtain ⟨⟨z, hz_front, hz_re, hz_gt⟩, _⟩ := exists_frontier_above_and_below hK (hseg x hx)
      have hzK : z ∈ K := hK.isClosed.closure_eq ▸ hz_front.1
      refine ⟨z, ⟨⟨hz_front, hzK, ?_⟩, ?_⟩, hz_re⟩
      · simpa [hz_re] using hx
      · simpa [hz_re] using hz_gt
  have himgNeg : Complex.re '' Bneg = Set.Icc (-δ) δ := by
    ext x; simp only [mem_image, mem_sep_iff, Bneg, S, mem_inter_iff, kSlice_neg_one_one,
      Set.mem_Icc]
    constructor
    · rintro ⟨z, ⟨⟨_, _, hx⟩, _⟩, rfl⟩; exact hx
    · intro hx
      obtain ⟨_, ⟨z, hz_front, hz_re, hz_lt⟩⟩ := exists_frontier_above_and_below hK (hseg x hx)
      have hzK : z ∈ K := hK.isClosed.closure_eq ▸ hz_front.1
      refine ⟨z, ⟨⟨hz_front, hzK, ?_⟩, ?_⟩, hz_re⟩
      · simpa [hz_re] using hx
      · simpa [hz_re] using hz_lt
  have hre_lip : LipschitzWith 1 Complex.re :=
    LipschitzWith.mk_one fun z w ↦ by
      simpa [Real.dist_eq, Complex.dist_eq] using Complex.abs_re_le_norm (z - w)
  have hIcc_vol : μH[1] (Set.Icc (-δ) δ) = ENNReal.ofReal (2 * δ) := by
    rw [hausdorffMeasure_real, Real.volume_Icc]; congr 1; ring
  have hpos_ge : ENNReal.ofReal (2 * δ) ≤ μH[1] Bpos := by
    have hle := hre_lip.hausdorffMeasure_image_le zero_le_one Bpos
    rw [himgPos, hIcc_vol] at hle
    simpa using hle
  have hneg_ge : ENNReal.ofReal (2 * δ) ≤ μH[1] Bneg := by
    have hle := hre_lip.hausdorffMeasure_image_le zero_le_one Bneg
    rw [himgNeg, hIcc_vol] at hle
    simpa using hle
  have hunion : μH[1] (Bpos ∪ Bneg) = μH[1] Bpos + μH[1] Bneg := measure_union hdisj hBneg_meas
  have hsub : Bpos ∪ Bneg ⊆ S := Set.union_subset (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.1)
  calc ENNReal.ofReal (4 * δ)
      = ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 * δ) := by
        rw [← ENNReal.ofReal_add (by linarith [hδ.1]) (by linarith [hδ.1])]; congr 1; ring
    _ ≤ μH[1] Bpos + μH[1] Bneg := add_le_add hpos_ge hneg_ge
    _ = μH[1] (Bpos ∪ Bneg) := hunion.symm
    _ ≤ μH[1] S := measure_mono hsub

private lemma isometry_finTwo_col (a : ℝ) :
    Isometry (fun t : ℝ ↦ WithLp.toLp 2 ![a, t]) := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq]
  simp [Real.dist_eq, sq_abs]

private lemma isometry_finTwo_row (b : ℝ) :
    Isometry (fun t : ℝ ↦ WithLp.toLp 2 ![t, b]) := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq]
  simp [Real.dist_eq, sq_abs]

private lemma rect_convex_isBounded (y_min y_max : ℝ) :
    Convex ℝ {v : EuclideanSpace ℝ (Fin 2) |
      v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc y_min y_max} ∧
    Bornology.IsBounded {v : EuclideanSpace ℝ (Fin 2) |
      v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc y_min y_max} := by
  refine ⟨fun u hu v hv a b ha hb hab ↦ ?_, ?_⟩
  · have h0 : (a • u + b • v) 0 = a * u 0 + b * v 0 := by simp
    have h1 : (a • u + b • v) 1 = a * u 1 + b * v 1 := by simp
    have h0_lo : -1 ≤ a * u 0 + b * v 0 := by
      calc -1 = (a + b) * (-1) := by rw [hab, one_mul]
        _ = a * (-1) + b * (-1) := by ring
        _ ≤ a * u 0 + b * v 0 := add_le_add (mul_le_mul_of_nonneg_left hu.1.1 ha)
            (mul_le_mul_of_nonneg_left hv.1.1 hb)
    have h0_hi : a * u 0 + b * v 0 ≤ 1 := by
      calc a * u 0 + b * v 0 ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hu.1.2 ha)
            (mul_le_mul_of_nonneg_left hv.1.2 hb)
        _ = 1 := by linarith
    have h1_lo : y_min ≤ a * u 1 + b * v 1 := by
      calc y_min = (a + b) * y_min := by rw [hab, one_mul]
        _ = a * y_min + b * y_min := by ring
        _ ≤ a * u 1 + b * v 1 := add_le_add (mul_le_mul_of_nonneg_left hu.2.1 ha)
            (mul_le_mul_of_nonneg_left hv.2.1 hb)
    have h1_hi : a * u 1 + b * v 1 ≤ y_max := by
      calc a * u 1 + b * v 1 ≤ a * y_max + b * y_max :=
            add_le_add (mul_le_mul_of_nonneg_left hu.2.2 ha) (mul_le_mul_of_nonneg_left hv.2.2 hb)
        _ = (a + b) * y_max := by ring
        _ = y_max := by rw [hab, one_mul]
    exact ⟨⟨h0.symm ▸ h0_lo, h0.symm ▸ h0_hi⟩, ⟨h1.symm ▸ h1_lo, h1.symm ▸ h1_hi⟩⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨1 + max |y_min| |y_max|, fun v hv ↦ ?_⟩
    have hv0 : |v 0| ≤ 1 := abs_le.mpr hv.1
    have hv1 : |v 1| ≤ max |y_min| |y_max| := by
      rw [abs_le]
      exact ⟨by linarith [le_max_left |y_min| |y_max|, neg_abs_le y_min, hv.2.1],
        by linarith [le_max_right |y_min| |y_max|, le_abs_self y_max, hv.2.2]⟩
    have hnorm : ‖v‖ ≤ |v 0| + |v 1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : ‖v 0‖ ^ 2 = |v 0| ^ 2 := by rw [Real.norm_eq_abs]
      have h1 : ‖v 1‖ ^ 2 = |v 1| ^ 2 := by rw [Real.norm_eq_abs]
      have hsq : Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤ Real.sqrt ((|v 0| + |v 1|) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [h0, h1]
        have ha0 := abs_nonneg (v 0)
        have ha1 := abs_nonneg (v 1)
        nlinarith
      exact hsq.trans_eq (Real.sqrt_sq (by positivity))
    linarith

private lemma frontier_rect_hausdorff_le_eight {y_min y_max : ℝ} (hy : y_max - y_min ≤ 2) :
    μH[1] (frontier {v : EuclideanSpace ℝ (Fin 2) |
      v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc y_min y_max}) ≤ 8 := by
  let R₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {v | v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc y_min y_max}
  have hR₂_closed : IsClosed R₂ :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hR₂_open : IsOpen {v : EuclideanSpace ℝ (Fin 2) |
      v 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ v 1 ∈ Set.Ioo y_min y_max} :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  let E_L := (fun t : ℝ ↦ WithLp.toLp 2 ![(-1 : ℝ), t]) '' Set.Icc y_min y_max
  let E_R := (fun t : ℝ ↦ WithLp.toLp 2 ![(1 : ℝ), t]) '' Set.Icc y_min y_max
  let E_B := (fun t : ℝ ↦ WithLp.toLp 2 ![t, y_min]) '' Set.Icc (-1 : ℝ) 1
  let E_T := (fun t : ℝ ↦ WithLp.toLp 2 ![t, y_max]) '' Set.Icc (-1 : ℝ) 1
  have hfront_sub : frontier R₂ ⊆ E_L ∪ E_R ∪ E_B ∪ E_T := by
    intro v ⟨hv_cl, hv_int⟩
    have hvR : v ∈ R₂ := hR₂_closed.closure_eq ▸ hv_cl
    have hsub_R₂ : {w : EuclideanSpace ℝ (Fin 2) |
        w 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ w 1 ∈ Set.Ioo y_min y_max} ⊆ R₂ :=
      fun _ hw' ↦ ⟨Ioo_subset_Icc_self hw'.1, Ioo_subset_Icc_self hw'.2⟩
    have hv_not_open : ¬ (v 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ v 1 ∈ Set.Ioo y_min y_max) := fun h ↦
      hv_int (interior_maximal hsub_R₂ hR₂_open h)
    rcases hvR.1.1.eq_or_lt with h0 | h0
    · refine Or.inl <| Or.inl <| Or.inl ⟨v 1, hvR.2, ?_⟩
      ext i; fin_cases i <;> simp [h0]
    · rcases hvR.1.2.eq_or_lt with h1 | h1
      · refine Or.inl <| Or.inl <| Or.inr ⟨v 1, hvR.2, ?_⟩
        ext i; fin_cases i <;> simp [h1]
      · rcases hvR.2.1.eq_or_lt with h2 | h2
        · refine Or.inl <| Or.inr ⟨v 0, hvR.1, ?_⟩
          ext i; fin_cases i <;> simp [h2]
        · rcases hvR.2.2.eq_or_lt with h3 | h3
          · refine Or.inr ⟨v 0, hvR.1, ?_⟩
            ext i; fin_cases i <;> simp [h3]
          · exact False.elim (hv_not_open ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩)
  have hL : μH[1] E_L ≤ 2 := by
    rw [show E_L = (fun t : ℝ ↦ WithLp.toLp 2 ![(-1 : ℝ), t]) '' Set.Icc y_min y_max from rfl,
      (isometry_finTwo_col (-1)).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]
    exact (ENNReal.ofReal_le_ofReal hy).trans_eq (by norm_num)
  have hR : μH[1] E_R ≤ 2 := by
    rw [show E_R = (fun t : ℝ ↦ WithLp.toLp 2 ![(1 : ℝ), t]) '' Set.Icc y_min y_max from rfl,
      (isometry_finTwo_col 1).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]
    exact (ENNReal.ofReal_le_ofReal hy).trans_eq (by norm_num)
  have hB : μH[1] E_B ≤ 2 := by
    rw [show E_B = (fun t : ℝ ↦ WithLp.toLp 2 ![t, y_min]) '' Set.Icc (-1 : ℝ) 1 from rfl,
      (isometry_finTwo_row y_min).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  have hT : μH[1] E_T ≤ 2 := by
    rw [show E_T = (fun t : ℝ ↦ WithLp.toLp 2 ![t, y_max]) '' Set.Icc (-1 : ℝ) 1 from rfl,
      (isometry_finTwo_row y_max).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  exact (measure_mono hfront_sub).trans <|
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add hL hR)) hB)) hT)).trans_eq
      (by norm_num)

/-- For a normalized compact convex set $K \subset \mathbb{C}$ ($\mathrm{diam}(K) = 2$,
$-1, 1 \in K$) with $w(K) > 0$, the $1$-dimensional Hausdorff measure of $\partial K$ is at
most $8$. -/
theorem hausdorffMeasure_one_frontier_le_eight {K : Set ℂ} (hK : IsCompact K)
    (hKconv : Convex ℝ K) (hd : diam K = 2) (hw : 0 < width K)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) :
    μH[1] (frontier K) ≤ 8 := by
  let eL : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵢ ℂ := eL.toIsometryEquiv
  have he_re : ∀ v : EuclideanSpace ℝ (Fin 2), (e v).re = v 0 := fun v ↦ by
    change (Complex.orthonormalBasisOneI.repr.symm v).re = v 0
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]; simp
  have he_im : ∀ v : EuclideanSpace ℝ (Fin 2), (e v).im = v 1 := fun v ↦ by
    change (Complex.orthonormalBasisOneI.repr.symm v).im = v 1
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]; simp
  let K₂ : Set (EuclideanSpace ℝ (Fin 2)) := e ⁻¹' K
  have hK₂_conv : Convex ℝ K₂ := fun u hu v hv a b ha hb hab ↦ by
    change eL (a • u + b • v) ∈ K
    rw [eL.map_add, eL.map_smul, eL.map_smul]
    exact hKconv hu hv ha hb hab
  obtain ⟨c, hc_int, _⟩ := nonempty_interior_of_width_pos hK.isBounded hKconv hd hw hneg hpos
  have hK₂_int : (interior K₂).Nonempty := by
    refine ⟨e.symm c, ?_⟩
    rw [show K₂ = e.toHomeomorph ⁻¹' K from rfl, ← e.toHomeomorph.preimage_interior]
    simpa using hc_int
  have hne_im : (Complex.im '' K).Nonempty := ⟨0, -1, hneg, by simp⟩
  have hK_im : IsCompact (Complex.im '' K) := hK.image Complex.continuous_im
  obtain ⟨y_min, ⟨z_min, hz_min, hz_min_im⟩, hy_min⟩ :=
    hK_im.exists_isMinOn hne_im continuousOn_id
  obtain ⟨y_max, ⟨z_max, hz_max, hz_max_im⟩, hy_max⟩ :=
    hK_im.exists_isMaxOn hne_im continuousOn_id
  have hy_sub_le : y_max - y_min ≤ 2 := by
    have hdiff : y_max - y_min = |z_max.im - z_min.im| := by
      have hle : y_min ≤ y_max := hy_min ⟨z_max, hz_max, hz_max_im⟩
      rw [← hz_max_im, ← hz_min_im, abs_of_nonneg (by linarith)]
    calc y_max - y_min = |z_max.im - z_min.im| := hdiff
      _ = |(z_max - z_min).im| := by simp
      _ ≤ ‖z_max - z_min‖ := Complex.abs_im_le_norm _
      _ = dist z_max z_min := (dist_eq_norm _ _).symm
      _ ≤ Metric.diam K := Metric.dist_le_diam_of_mem hK.isBounded hz_max hz_min
      _ = 2 := by rw [← diam_def, hd]
  let R₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {v | v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc y_min y_max}
  have hK₂_sub : K₂ ⊆ R₂ := fun v hv ↦ by
    have hv' : e v ∈ K := hv
    have hre : v 0 ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [← he_re v]
      exact (mem_closedBall_of_diam_two hK.isBounded hd.le hneg hpos hv').2.2
    have him : v 1 ∈ Set.Icc y_min y_max := by
      rw [← he_im v]
      exact ⟨hy_min ⟨e v, hv', rfl⟩, hy_max ⟨e v, hv', rfl⟩⟩
    exact ⟨hre, him⟩
  obtain ⟨hR₂_conv, hR₂_bdd⟩ := rect_convex_isBounded y_min y_max
  have hR₂_le : μH[1] (frontier R₂) ≤ 8 := frontier_rect_hausdorff_le_eight hy_sub_le
  have hmono := hK₂_conv.euclideanHausdorffMeasure_frontier_le_of_subset hR₂_conv hK₂_int
    hR₂_bdd hK₂_sub
  rw [finrank_euclideanSpace_fin] at hmono
  have hfront_eq : frontier K = e '' frontier K₂ := by
    have hpre : K₂ = e.toHomeomorph ⁻¹' K := rfl
    rw [hpre, ← e.toHomeomorph.preimage_frontier]
    exact (Set.image_preimage_eq (frontier K) e.surjective).symm
  calc μH[1] (frontier K)
      = μH[1] (e '' frontier K₂) := by rw [hfront_eq]
    _ = μH[1] (frontier K₂) := e.hausdorffMeasure_image 1 (frontier K₂)
    _ = μHE[1] (frontier K₂) := by rw [Measure.euclideanHausdorffMeasure_one]
    _ ≤ μHE[1] (frontier R₂) := hmono
    _ = μH[1] (frontier R₂) := by rw [Measure.euclideanHausdorffMeasure_one]
    _ ≤ 8 := hR₂_le

/-- Arc-length boundary slice ratio on any compact convex set $K \subset \mathbb{C}$ with
$w(K) > 0$: $\partial K$ has positive finite $1$-dimensional Hausdorff measure and
$\theta = \delta / 2$ is admissible in the main slice estimate. -/
theorem arcLength_kSlice_bounds {K : Set ℂ} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hw : 0 < width K) {A B : ℂ} (hA : A ∈ K) (hB : B ∈ K) (hAB : dist A B = diam K)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    0 < μH[1] (frontier K) ∧ μH[1] (frontier K) ≠ ⊤ ∧
      ENNReal.ofReal (δ / 2) * μH[1] (frontier K) ≤
        μH[1] (frontier K ∩ kSlice K A B δ) := by
  have hd_pos : 0 < diam K := lt_of_lt_of_le hw (width_le_diam hK.isBounded)
  have hAB_ne : A ≠ B := fun h ↦ hd_pos.ne' (by rw [← hAB, h, dist_self])
  obtain ⟨κ, z₀, hκ, hκ_norm, hφA, hφB, hneg1, hpos1⟩ :=
    exists_affineMap_normalize hA hB hAB_ne
  rw [hAB] at hκ_norm
  set φ : ℂ → ℂ := affineMap κ z₀
  let K' : Set ℂ := φ '' K
  let eφ : ℂ ≃ₜ ℂ :=
    { toEquiv := ⟨φ, affineInv κ z₀, affineInv_affineMap hκ z₀, affineMap_affineInv hκ z₀⟩
      continuous_toFun := by
        dsimp only [φ]
        rw [affineMap_def]
        exact continuous_const.mul (continuous_id.sub continuous_const)
      continuous_invFun := by
        rw [affineInv_def]
        exact (continuous_id.div_const κ).add continuous_const }
  have hK' : IsCompact K' := hK.image eφ.continuous
  have hK'conv : Convex ℝ K' := by
    intro u hu v hv a b ha hb hab
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    refine ⟨a • x + b • y, hKconv hx hy ha hb hab, ?_⟩
    simp only [φ, affineMap_apply, Complex.real_smul]
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    calc κ * (↑a * x + ↑b * y - z₀)
        = κ * (↑a * x + ↑b * y) - κ * z₀ * (↑a + ↑b) := by rw [habC, mul_one]; ring
      _ = ↑a * (κ * (x - z₀)) + ↑b * (κ * (y - z₀)) := by ring
  have hdiam' : diam K' = 2 := by
    rw [show K' = affineMap κ z₀ '' K from rfl, diam_image_affineMap hκ z₀ K, hκ_norm,
      div_mul_cancel₀ _ hd_pos.ne']
  have hw' : 0 < width K' := by
    rw [show K' = affineMap κ z₀ '' K from rfl, width_image_affineMap hκ z₀ hK.isBounded, hκ_norm]
    exact mul_pos (div_pos zero_lt_two hd_pos) hw
  have hfront_eq : φ '' frontier K = frontier K' := eφ.image_frontier K
  have hkSlice_eq : φ '' kSlice K A B δ = kSlice K' (-1) 1 δ := by
    have h := image_affineMap_kSlice hκ z₀ K A B δ
    change φ '' kSlice K A B δ = kSlice K' (φ A) (φ B) δ at h
    rwa [hφA, hφB] at h
  have hinter_eq : φ '' (frontier K ∩ kSlice K A B δ) = frontier K' ∩ kSlice K' (-1) 1 δ := by
    rw [Set.image_inter (affineMap_injective hκ z₀), hfront_eq, hkSlice_eq]
  have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hsc_front : μH[1] (frontier K') = ENNReal.ofReal ‖κ‖ * μH[1] (frontier K) := by
    rw [← hfront_eq, hausdorffMeasure_one_image_affineMap hκ z₀ (frontier K)]
  have hsc_inter : μH[1] (frontier K' ∩ kSlice K' (-1) 1 δ) =
      ENNReal.ofReal ‖κ‖ * μH[1] (frontier K ∩ kSlice K A B δ) := by
    rw [← hinter_eq, hausdorffMeasure_one_image_affineMap hκ z₀ _]
  have hlo' : ENNReal.ofReal (4 * δ) ≤ μH[1] (frontier K' ∩ kSlice K' (-1) 1 δ) :=
    hausdorffMeasure_one_frontier_inter_kSlice_ge hK' hK'conv hdiam' hw' hneg1 hpos1 hδ
  have hhi' : μH[1] (frontier K') ≤ 8 :=
    hausdorffMeasure_one_frontier_le_eight hK' hK'conv hdiam' hw' hneg1 hpos1
  have hκ_enn0 : ENNReal.ofReal ‖κ‖ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hκ_pos
  have hκ_enntop : ENNReal.ofReal ‖κ‖ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpos_front' : 0 < μH[1] (frontier K') :=
    (ENNReal.ofReal_pos.mpr (by linarith [hδ.1])).trans_le
      (hlo'.trans (measure_mono inter_subset_left))
  have hpos_front : 0 < μH[1] (frontier K) := by
    by_contra h0
    have h0' : μH[1] (frontier K) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [h0', mul_zero] at hsc_front
    exact hpos_front'.ne' hsc_front
  have htop_front : μH[1] (frontier K) ≠ ⊤ := by
    intro htop
    have h1 : μH[1] (frontier K') = ⊤ := by
      rw [hsc_front, htop, ENNReal.mul_top hκ_enn0]
    exact (lt_top_iff_ne_top.mp (hhi'.trans_lt (by norm_num : (8 : ℝ≥0∞) < ⊤))) h1
  refine ⟨hpos_front, htop_front, ?_⟩
  have hratio' : ENNReal.ofReal (δ / 2) * μH[1] (frontier K') ≤
      μH[1] (frontier K' ∩ kSlice K' (-1) 1 δ) := by
    calc ENNReal.ofReal (δ / 2) * μH[1] (frontier K')
        ≤ ENNReal.ofReal (δ / 2) * 8 := mul_le_mul_of_nonneg_left hhi' (by positivity)
      _ = ENNReal.ofReal (δ / 2 * 8) := by
          rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
            ← ENNReal.ofReal_mul (half_pos hδ.1).le]
      _ = ENNReal.ofReal (4 * δ) := by congr 1; ring
      _ ≤ μH[1] (frontier K' ∩ kSlice K' (-1) 1 δ) := hlo'
  rw [hsc_front, hsc_inter, mul_left_comm] at hratio'
  exact (ENNReal.mul_le_mul_iff_right hκ_enn0 hκ_enntop).mp hratio'

/-! ### 4. Area slice bounds (`Corollary 2`) -/

private lemma measurableSet_prod_equiv_image {s : Set ℂ} (hs : IsClosed s) :
    MeasurableSet (Complex.measurableEquivRealProd.symm ⁻¹' s) :=
  (hs.preimage Complex.equivRealProdCLM.symm.continuous).measurableSet

private lemma real_combo_re (s : ℝ) (a b : ℂ) :
    ((1 - s) • a + s • b).re = (1 - s) * a.re + s * b.re := by
  simp [Complex.real_smul]

private lemma real_combo_im (s : ℝ) (a b : ℂ) :
    ((1 - s) • a + s • b).im = (1 - s) * a.im + s * b.im := by
  simp [Complex.real_smul]

private lemma ofReal_add_ofReal_mul_I_re (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp

private lemma ofReal_add_ofReal_mul_I_im (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

private lemma integral_affine (a b m c : ℝ) :
    ∫ x in a..b, (m * x + c) = m * ((b ^ 2 - a ^ 2) / 2) + c * (b - a) := by
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ m * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b :=
    continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    _root_.integral_id, intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) c]

/-- For a bounded set $K \subset \mathbb{C}$ with $\mathrm{diam}(K) = 2$ and $-1, 1 \in K$,
$\mathrm{volume}(K) \le 4 w(K)$. -/
theorem volume_le_four_mul_width {K : Set ℂ} (hK : Bornology.IsBounded K) (hd : diam K = 2)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) :
    volume K ≤ ENNReal.ofReal (4 * width K) := by
  let R : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-width K) (width K)
  have hsub : K ⊆ Complex.measurableEquivRealProd ⁻¹' R := fun z hz ↦ by
    have hrect := lemma1_subset_rectangle hK hd hneg hpos hz
    exact ⟨hrect.1, hrect.2⟩
  have hvolR : volume R = ENNReal.ofReal (4 * width K) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc volume K ≤ volume (Complex.measurableEquivRealProd ⁻¹' R) := measure_mono hsub
    _ = volume R := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv R
    _ = ENNReal.ofReal (4 * width K) := hvolR

private lemma ofReal_mem_of_mem_Icc {K : Set ℂ} (hKconv : Convex ℝ K)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (x : ℂ) ∈ K := by
  let t : ℝ := (x + 1) / 2
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.1]) zero_le_two
  have ht1 : t ≤ 1 := (div_le_one zero_lt_two).mpr (by linarith [hx.2])
  have hpt : (1 - t) • (-1 : ℂ) + t • (1 : ℂ) = (x : ℂ) := by
    apply Complex.ext
    · rw [real_combo_re]; dsimp [t]; simp; ring
    · rw [real_combo_im]; simp
  rw [← hpt]; exact hKconv hneg hpos (sub_nonneg.mpr ht1) ht0 (by ring)

private lemma mem_upper_slice_prod {K : Set ℂ} (hKconv : Convex ℝ K)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    {x y y_top : ℝ} (hx_mem : x ∈ Set.Icc (-δ) δ)
    (htop : ((x : ℂ) + (y_top : ℂ) * Complex.I) ∈ K) (hy0 : 0 ≤ y) (hy_top : y ≤ y_top) :
    (x, y) ∈ Complex.measurableEquivRealProd.symm ⁻¹'
      {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im} := by
  have hreal_mem : (x : ℂ) ∈ K := ofReal_mem_of_mem_Icc hKconv hneg hpos
    ⟨by linarith [hx_mem.1, hδ.2], by linarith [hx_mem.2, hδ.2]⟩
  have hxy_mem : ((x : ℂ) + (y : ℂ) * Complex.I) ∈ K := by
    rcases eq_or_lt_of_le (hy0.trans hy_top) with hy_top0 | hy_top_pos
    · have hy' : y = 0 := le_antisymm (hy_top.trans_eq hy_top0.symm) hy0
      simpa [hy'] using hreal_mem
    · let s : ℝ := y / y_top
      have hs0 : 0 ≤ s := div_nonneg hy0 hy_top_pos.le
      have hs1 : s ≤ 1 := (div_le_one hy_top_pos).mpr hy_top
      have hpt : (1 - s) • (x : ℂ) + s • ((x : ℂ) + (y_top : ℂ) * Complex.I) =
          ((x : ℂ) + (y : ℂ) * Complex.I) := by
        apply Complex.ext
        · rw [real_combo_re, ofReal_add_ofReal_mul_I_re, ofReal_add_ofReal_mul_I_re]
          simp; ring
        · rw [real_combo_im, ofReal_add_ofReal_mul_I_im, ofReal_add_ofReal_mul_I_im]
          dsimp [s]; simp; field_simp [hy_top_pos.ne']
      rw [← hpt]; exact hKconv hreal_mem htop (sub_nonneg.mpr hs1) hs0 (by ring)
  have hsymm : Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  change Complex.measurableEquivRealProd.symm (x, y) ∈
    {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im}
  rw [hsymm]
  exact ⟨hxy_mem, by simpa using hx_mem, by simpa using hy0⟩

private lemma lintegral_ofReal_Ioc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hf_nn : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have hint : IntegrableOn f (Set.Ioc a b) :=
    (hf_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hf_nn x (Ioc_subset_Icc_self hx)
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hint hnn]

private lemma volume_upper_triangle_ge_right {K : Set ℂ} (hKconv : Convex ℝ K)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ K) (hz_re_hi : z.re ≤ 1)
    (hpos_im : 0 < z.im) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hR : δ ≤ z.re) :
    ENNReal.ofReal (z.im * δ) ≤ ∫⁻ x : ℝ, volume {y : ℝ | (x, y) ∈
      Complex.measurableEquivRealProd.symm ⁻¹' {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im}} := by
  let T : Set (ℝ × ℝ) :=
    Complex.measurableEquivRealProd.symm ⁻¹' {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im}
  have hpts : ∀ x ∈ Set.Icc (-δ) δ, ENNReal.ofReal ((x + 1) / 2 * z.im) ≤
      volume {y : ℝ | (x, y) ∈ T} := by
    intro x hx
    let s : ℝ := (x + 1) / (z.re + 1)
    have hz1 : 0 < z.re + 1 := by linarith [hδ.1]
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hx.1, hδ.2]) hz1.le
    have hs1 : s ≤ 1 := (div_le_one hz1).mpr (by linarith [hx.2])
    have htop : ((x : ℂ) + ((s * z.im : ℝ) : ℂ) * Complex.I) ∈ K := by
      have hpt : (1 - s) • (-1 : ℂ) + s • z =
          ((x : ℂ) + ((s * z.im : ℝ) : ℂ) * Complex.I) := by
        apply Complex.ext
        · rw [real_combo_re, ofReal_add_ofReal_mul_I_re, Complex.neg_re, Complex.one_re]
          dsimp [s]; field_simp [hz1.ne']; ring
        · rw [real_combo_im, ofReal_add_ofReal_mul_I_im, Complex.neg_im, Complex.one_im]
          ring
      rw [← hpt]; exact hKconv hneg hz (sub_nonneg.mpr hs1) hs0 (by ring)
    have hy_le : (x + 1) / 2 * z.im ≤ s * z.im := by
      have hdiv : (x + 1) / 2 ≤ (x + 1) / (z.re + 1) :=
        div_le_div_of_nonneg_left (by linarith [hx.1, hδ.2]) hz1 (by linarith [hz_re_hi])
      exact mul_le_mul_of_nonneg_right hdiv hpos_im.le
    have hIcc_sub : Set.Icc 0 ((x + 1) / 2 * z.im) ⊆ {y : ℝ | (x, y) ∈ T} := fun y hy ↦
      mem_upper_slice_prod hKconv hneg hpos hδ hx htop hy.1 (hy.2.trans hy_le)
    calc ENNReal.ofReal ((x + 1) / 2 * z.im)
        = volume (Set.Icc 0 ((x + 1) / 2 * z.im)) := by rw [Real.volume_Icc, sub_zero]
      _ ≤ volume {y : ℝ | (x, y) ∈ T} := measure_mono hIcc_sub
  have hint_eq : ∫ x in (-δ)..δ, (x + 1) / 2 * z.im = z.im * δ := by
    have hlin : (fun x : ℝ ↦ (x + 1) / 2 * z.im) =
        fun x : ℝ ↦ (z.im / 2) * x + (z.im / 2) := by ext x; ring
    rw [hlin, integral_affine]
    ring
  calc ENNReal.ofReal (z.im * δ)
      = ∫⁻ x in Set.Ioc (-δ) δ, ENNReal.ofReal ((x + 1) / 2 * z.im) := by
        rw [lintegral_ofReal_Ioc (by linarith [hδ.1]) (by fun_prop)
          (fun x hx ↦ mul_nonneg (div_nonneg (by linarith [hx.1, hδ.2]) zero_le_two)
            hpos_im.le), hint_eq]
    _ ≤ ∫⁻ x in Set.Ioc (-δ) δ, volume {y : ℝ | (x, y) ∈ T} :=
        setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun x hx ↦
          hpts x (Ioc_subset_Icc_self hx))
    _ ≤ ∫⁻ x : ℝ, volume {y : ℝ | (x, y) ∈ T} := setLIntegral_le_lintegral _ _

private lemma volume_upper_triangle_ge_left {K : Set ℂ} (hKconv : Convex ℝ K)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ K) (hz_re_lo : -1 ≤ z.re)
    (hpos_im : 0 < z.im) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hL : z.re ≤ -δ) :
    ENNReal.ofReal (z.im * δ) ≤ ∫⁻ x : ℝ, volume {y : ℝ | (x, y) ∈
      Complex.measurableEquivRealProd.symm ⁻¹' {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im}} := by
  let T : Set (ℝ × ℝ) :=
    Complex.measurableEquivRealProd.symm ⁻¹' {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im}
  have hpts : ∀ x ∈ Set.Icc (-δ) δ, ENNReal.ofReal ((1 - x) / 2 * z.im) ≤
      volume {y : ℝ | (x, y) ∈ T} := by
    intro x hx
    let s : ℝ := (1 - x) / (1 - z.re)
    have hz1 : 0 < 1 - z.re := by linarith [hδ.1]
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hx.2, hδ.2]) hz1.le
    have hs1 : s ≤ 1 := (div_le_one hz1).mpr (by linarith [hx.1])
    have htop : ((x : ℂ) + ((s * z.im : ℝ) : ℂ) * Complex.I) ∈ K := by
      have hpt : (1 - s) • (1 : ℂ) + s • z =
          ((x : ℂ) + ((s * z.im : ℝ) : ℂ) * Complex.I) := by
        apply Complex.ext
        · rw [real_combo_re, ofReal_add_ofReal_mul_I_re, Complex.one_re]
          dsimp [s]; field_simp [hz1.ne']; ring
        · rw [real_combo_im, ofReal_add_ofReal_mul_I_im, Complex.one_im]
          ring
      rw [← hpt]; exact hKconv hpos hz (sub_nonneg.mpr hs1) hs0 (by ring)
    have hy_le : (1 - x) / 2 * z.im ≤ s * z.im := by
      have hdiv : (1 - x) / 2 ≤ (1 - x) / (1 - z.re) :=
        div_le_div_of_nonneg_left (by linarith [hx.2, hδ.2]) hz1 (by linarith [hz_re_lo])
      exact mul_le_mul_of_nonneg_right hdiv hpos_im.le
    have hIcc_sub : Set.Icc 0 ((1 - x) / 2 * z.im) ⊆ {y : ℝ | (x, y) ∈ T} := fun y hy ↦
      mem_upper_slice_prod hKconv hneg hpos hδ hx htop hy.1 (hy.2.trans hy_le)
    calc ENNReal.ofReal ((1 - x) / 2 * z.im)
        = volume (Set.Icc 0 ((1 - x) / 2 * z.im)) := by rw [Real.volume_Icc, sub_zero]
      _ ≤ volume {y : ℝ | (x, y) ∈ T} := measure_mono hIcc_sub
  have hint_eq : ∫ x in (-δ)..δ, (1 - x) / 2 * z.im = z.im * δ := by
    have hlin : (fun x : ℝ ↦ (1 - x) / 2 * z.im) =
        fun x : ℝ ↦ (-(z.im / 2)) * x + (z.im / 2) := by ext x; ring
    rw [hlin, integral_affine]
    ring
  calc ENNReal.ofReal (z.im * δ)
      = ∫⁻ x in Set.Ioc (-δ) δ, ENNReal.ofReal ((1 - x) / 2 * z.im) := by
        rw [lintegral_ofReal_Ioc (by linarith [hδ.1]) (by fun_prop)
          (fun x hx ↦ mul_nonneg (div_nonneg (by linarith [hx.2, hδ.2]) zero_le_two)
            hpos_im.le), hint_eq]
    _ ≤ ∫⁻ x in Set.Ioc (-δ) δ, volume {y : ℝ | (x, y) ∈ T} :=
        setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun x hx ↦
          hpts x (Ioc_subset_Icc_self hx))
    _ ≤ ∫⁻ x : ℝ, volume {y : ℝ | (x, y) ∈ T} := setLIntegral_le_lintegral _ _

private lemma volume_upper_triangle_ge_mid {K : Set ℂ} (hKconv : Convex ℝ K)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ K)
    (hpos_im : 0 < z.im) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hgt_L : -δ < z.re)
    (hlt_R : z.re < δ) :
    ENNReal.ofReal (z.im * δ) ≤ ∫⁻ x : ℝ, volume {y : ℝ | (x, y) ∈
      Complex.measurableEquivRealProd.symm ⁻¹' {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im}} := by
  let T : Set (ℝ × ℝ) :=
    Complex.measurableEquivRealProd.symm ⁻¹' {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im}
  have hδ1_mem : (-δ : ℂ) ∈ K := by
    simpa using ofReal_mem_of_mem_Icc hKconv hneg hpos (x := -δ)
      ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hδ2_mem : (δ : ℂ) ∈ K :=
    ofReal_mem_of_mem_Icc hKconv hneg hpos ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hdenL : 0 < z.re + δ := by linarith
  have hdenR : 0 < δ - z.re := by linarith
  have hptsL : ∀ x ∈ Set.Icc (-δ) z.re, ENNReal.ofReal ((x + δ) / (z.re + δ) * z.im) ≤
      volume {y : ℝ | (x, y) ∈ T} := by
    intro x hx
    let s : ℝ := (x + δ) / (z.re + δ)
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hx.1]) hdenL.le
    have hs1 : s ≤ 1 := (div_le_one hdenL).mpr (by linarith [hx.2])
    have htop : ((x : ℂ) + ((s * z.im : ℝ) : ℂ) * Complex.I) ∈ K := by
      have hpt : (1 - s) • (-δ : ℂ) + s • z =
          ((x : ℂ) + ((s * z.im : ℝ) : ℂ) * Complex.I) := by
        apply Complex.ext
        · rw [real_combo_re, ofReal_add_ofReal_mul_I_re, Complex.neg_re, Complex.ofReal_re]
          dsimp [s]; field_simp [hdenL.ne']; ring
        · rw [real_combo_im, ofReal_add_ofReal_mul_I_im, Complex.neg_im, Complex.ofReal_im]
          ring
      rw [← hpt]; exact hKconv hδ1_mem hz (sub_nonneg.mpr hs1) hs0 (by ring)
    have hIcc_sub : Set.Icc 0 (s * z.im) ⊆ {y : ℝ | (x, y) ∈ T} := fun y hy ↦
      mem_upper_slice_prod hKconv hneg hpos hδ ⟨hx.1, hx.2.trans hlt_R.le⟩ htop hy.1 hy.2
    calc ENNReal.ofReal ((x + δ) / (z.re + δ) * z.im)
        = volume (Set.Icc 0 (s * z.im)) := by rw [Real.volume_Icc, sub_zero]
      _ ≤ volume {y : ℝ | (x, y) ∈ T} := measure_mono hIcc_sub
  have hptsR : ∀ x ∈ Set.Icc z.re δ, ENNReal.ofReal ((δ - x) / (δ - z.re) * z.im) ≤
      volume {y : ℝ | (x, y) ∈ T} := by
    intro x hx
    let s : ℝ := (δ - x) / (δ - z.re)
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hx.2]) hdenR.le
    have hs1 : s ≤ 1 := (div_le_one hdenR).mpr (by linarith [hx.1])
    have htop : ((x : ℂ) + ((s * z.im : ℝ) : ℂ) * Complex.I) ∈ K := by
      have hpt : (1 - s) • (δ : ℂ) + s • z =
          ((x : ℂ) + ((s * z.im : ℝ) : ℂ) * Complex.I) := by
        apply Complex.ext
        · rw [real_combo_re, ofReal_add_ofReal_mul_I_re, Complex.ofReal_re]
          dsimp [s]; field_simp [hdenR.ne']; ring
        · rw [real_combo_im, ofReal_add_ofReal_mul_I_im, Complex.ofReal_im]
          ring
      rw [← hpt]; exact hKconv hδ2_mem hz (sub_nonneg.mpr hs1) hs0 (by ring)
    have hIcc_sub : Set.Icc 0 (s * z.im) ⊆ {y : ℝ | (x, y) ∈ T} := fun y hy ↦
      mem_upper_slice_prod hKconv hneg hpos hδ ⟨hgt_L.le.trans hx.1, hx.2⟩ htop hy.1 hy.2
    calc ENNReal.ofReal ((δ - x) / (δ - z.re) * z.im)
        = volume (Set.Icc 0 (s * z.im)) := by rw [Real.volume_Icc, sub_zero]
      _ ≤ volume {y : ℝ | (x, y) ∈ T} := measure_mono hIcc_sub
  have hintL : ∫ x in (-δ)..z.re, (x + δ) / (z.re + δ) * z.im =
      (z.re + δ) / 2 * z.im := by
    have hlin : (fun x : ℝ ↦ (x + δ) / (z.re + δ) * z.im) =
        fun x : ℝ ↦ (z.im / (z.re + δ)) * x + (z.im * δ / (z.re + δ)) := by
      ext x; ring
    rw [hlin, integral_affine]
    field_simp [hdenL.ne']; ring
  have hintR : ∫ x in z.re..δ, (δ - x) / (δ - z.re) * z.im =
      (δ - z.re) / 2 * z.im := by
    have hlin : (fun x : ℝ ↦ (δ - x) / (δ - z.re) * z.im) =
        fun x : ℝ ↦ (-(z.im / (δ - z.re))) * x + (z.im * δ / (δ - z.re)) := by
      ext x; ring
    rw [hlin, integral_affine]
    field_simp [hdenR.ne']; ring
  have hdisj : Disjoint (Set.Ioc (-δ) z.re) (Set.Ioc z.re δ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.2
  have hL_eq : ∫⁻ x in Set.Ioc (-δ) z.re, ENNReal.ofReal ((x + δ) / (z.re + δ) * z.im) =
      ENNReal.ofReal ((z.re + δ) / 2 * z.im) := by
    rw [lintegral_ofReal_Ioc hgt_L.le (by fun_prop)
      (fun x hx ↦ mul_nonneg (div_nonneg (by linarith [hx.1]) hdenL.le) hpos_im.le), hintL]
  have hR_eq : ∫⁻ x in Set.Ioc z.re δ, ENNReal.ofReal ((δ - x) / (δ - z.re) * z.im) =
      ENNReal.ofReal ((δ - z.re) / 2 * z.im) := by
    rw [lintegral_ofReal_Ioc hlt_R.le (by fun_prop)
      (fun x hx ↦ mul_nonneg (div_nonneg (by linarith [hx.2]) hdenR.le) hpos_im.le), hintR]
  have h1 : ENNReal.ofReal ((z.re + δ) / 2 * z.im) ≤
      ∫⁻ x in Set.Ioc (-δ) z.re, volume {y : ℝ | (x, y) ∈ T} := by
    rw [← hL_eq]
    exact setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun x hx ↦
      hptsL x (Ioc_subset_Icc_self hx))
  have h2 : ENNReal.ofReal ((δ - z.re) / 2 * z.im) ≤
      ∫⁻ x in Set.Ioc z.re δ, volume {y : ℝ | (x, y) ∈ T} := by
    rw [← hR_eq]
    exact setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun x hx ↦
      hptsR x (Ioc_subset_Icc_self hx))
  calc ENNReal.ofReal (z.im * δ)
      = ENNReal.ofReal ((z.re + δ) / 2 * z.im + (δ - z.re) / 2 * z.im) := by congr 1; ring
    _ = ENNReal.ofReal ((z.re + δ) / 2 * z.im) + ENNReal.ofReal ((δ - z.re) / 2 * z.im) :=
        ENNReal.ofReal_add (by positivity) (by positivity)
    _ ≤ (∫⁻ x in Set.Ioc (-δ) z.re, volume {y : ℝ | (x, y) ∈ T}) +
          ∫⁻ x in Set.Ioc z.re δ, volume {y : ℝ | (x, y) ∈ T} := add_le_add h1 h2
    _ = ∫⁻ x in Set.Ioc (-δ) z.re ∪ Set.Ioc z.re δ, volume {y : ℝ | (x, y) ∈ T} :=
        (lintegral_union measurableSet_Ioc hdisj).symm
    _ ≤ ∫⁻ x : ℝ, volume {y : ℝ | (x, y) ∈ T} := setLIntegral_le_lintegral _ _

private lemma volume_upper_triangle_ge {K : Set ℂ} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ K)
    (hz_re : z.re ∈ Set.Icc (-1 : ℝ) 1) (hz_im : 0 ≤ z.im) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (z.im * δ) ≤ volume {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im} := by
  rcases hz_im.eq_or_lt with h0 | hpos_im
  · rw [← h0, zero_mul, ENNReal.ofReal_zero]; exact bot_le
  let S : Set ℂ := {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im}
  have hS_closed : IsClosed S := by
    have hS_eq : S = K ∩ (Complex.re ⁻¹' Set.Icc (-δ) δ) ∩ (Complex.im ⁻¹' Set.Ici (0 : ℝ)) := by
      ext w; simp only [S, mem_sep_iff, mem_inter_iff, mem_preimage, mem_Ici, and_assoc]
    rw [hS_eq]
    exact (hK.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)).inter
      (isClosed_Ici.preimage Complex.continuous_im)
  let T : Set (ℝ × ℝ) := Complex.measurableEquivRealProd.symm ⁻¹' S
  have hT_meas : MeasurableSet T := measurableSet_prod_equiv_image hS_closed
  have hvol_eq : volume S = ∫⁻ x : ℝ, volume {y : ℝ | (x, y) ∈ T} := by
    have hpre : volume S = volume T :=
      (Complex.volume_preserving_equiv_real_prod.symm.measure_preimage_equiv S).symm
    rw [hpre, Measure.volume_eq_prod, Measure.prod_apply hT_meas]
    rfl
  rw [show volume {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im} = volume S from rfl, hvol_eq]
  rcases le_or_gt δ z.re with hR | hlt_R
  · exact volume_upper_triangle_ge_right hKconv hneg hpos hz hz_re.2 hpos_im hδ hR
  · rcases le_or_gt z.re (-δ) with hL | hgt_L
    · exact volume_upper_triangle_ge_left hKconv hneg hpos hz hz_re.1 hpos_im hδ hL
    · exact volume_upper_triangle_ge_mid hKconv hneg hpos hz hpos_im hδ hgt_L hlt_R

private lemma exists_kSlice_top_bot_points {K : Set ℂ} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hd : diam K = 2) (hw : 0 < width K) (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1,
      (∃ zt ∈ K, zt.re ∈ Set.Icc (-1 : ℝ) 1 ∧ zt.im = α * width K) ∧
      (∃ zb ∈ K, zb.re ∈ Set.Icc (-1 : ℝ) 1 ∧ zb.im = -(1 - α) * width K) := by
  have hne_im : (Complex.im '' K).Nonempty := ⟨0, -1, hneg, by simp⟩
  have hK_im : IsCompact (Complex.im '' K) := hK.image Complex.continuous_im
  obtain ⟨y_min, ⟨z_min, hz_min, hz_min_im⟩, hy_min⟩ :=
    hK_im.exists_isMinOn hne_im continuousOn_id
  obtain ⟨y_max, ⟨z_max, hz_max, hz_max_im⟩, hy_max⟩ :=
    hK_im.exists_isMaxOn hne_im continuousOn_id
  have hy_min_nonpos : y_min ≤ 0 := hy_min ⟨-1, hneg, by simp⟩
  have hy_max_nonneg : 0 ≤ y_max := hy_max ⟨1, hpos, by simp⟩
  have hdir_vert : dirWidth K (-Real.pi / 2) = y_max - y_min := by
    have hre_z : ∀ z : ℂ,
        (z * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ))).re = z.im := fun z ↦ by
      rw [exp_I_neg_pi_div_two]; simp
    have himg : (fun z : ℂ ↦ (z * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ))).re) '' K =
        Complex.im '' K := by
      ext r; simp only [mem_image, hre_z]
    have hsSup : sSup (Complex.im '' K) = y_max :=
      le_antisymm (csSup_le hne_im fun _ hy ↦ hy_max hy)
        (le_csSup hK_im.bddAbove ⟨z_max, hz_max, hz_max_im⟩)
    have hsInf : sInf (Complex.im '' K) = y_min :=
      le_antisymm (csInf_le hK_im.bddBelow ⟨z_min, hz_min, hz_min_im⟩)
        (le_csInf hne_im fun _ hy ↦ hy_min hy)
    rw [dirWidth_def]
    change sSup ((fun z : ℂ ↦ (z * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ))).re) '' K) -
        sInf ((fun z : ℂ ↦ (z * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ))).re) '' K) =
      y_max - y_min
    rw [himg, hsSup, hsInf]
  have hw_le_diff : width K ≤ y_max - y_min := hdir_vert ▸ width_le_dirWidth hK.isBounded _
  let α : ℝ := min 1 (y_max / width K)
  have hα0 : 0 ≤ α := le_min zero_le_one (div_nonneg hy_max_nonneg hw.le)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hα_hi : α * width K ≤ y_max := by
    calc α * width K ≤ (y_max / width K) * width K :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hw.le
      _ = y_max := div_mul_cancel₀ _ hw.ne'
  have h1α_hi : (1 - α) * width K ≤ -y_min := by
    dsimp only [α]
    rcases le_or_gt (y_max / width K) 1 with hle | hgt
    · rw [min_eq_right hle, sub_mul, one_mul, div_mul_cancel₀ _ hw.ne']
      linarith
    · rw [min_eq_left hgt.le, sub_self, zero_mul]; linarith
  have hzTop : ∃ zt ∈ K, zt.re ∈ Set.Icc (-1 : ℝ) 1 ∧ zt.im = α * width K := by
    rcases hy_max_nonneg.eq_or_lt with hy0 | hy_pos
    · have hα0' : α = 0 := by simp [α, ← hy0]
      exact ⟨1, hpos, by norm_num, by simp [hα0']⟩
    · let t : ℝ := α * width K / y_max
      have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hα0 hw.le) hy_pos.le
      have ht1 : t ≤ 1 := (div_le_one hy_pos).mpr hα_hi
      let zt : ℂ := (1 - t) • (-1 : ℂ) + t • z_max
      have hzt_mem : zt ∈ K := hKconv hneg hz_max (sub_nonneg.mpr ht1) ht0 (by ring)
      have hzt_re := (mem_closedBall_of_diam_two hK.isBounded hd.le hneg hpos hzt_mem).2.2
      have hzt_im : zt.im = α * width K := by
        rw [real_combo_im, Complex.neg_im, Complex.one_im, hz_max_im, neg_zero, mul_zero,
          zero_add]
        dsimp [t]; field_simp [hy_pos.ne']
      exact ⟨zt, hzt_mem, hzt_re, hzt_im⟩
  have hzBot : ∃ zb ∈ K, zb.re ∈ Set.Icc (-1 : ℝ) 1 ∧ zb.im = -(1 - α) * width K := by
    rcases hy_min_nonpos.eq_or_lt with hy0 | hy_neg
    · have h1α0 : (1 - α) * width K = 0 := by
        have hle : (1 - α) * width K ≤ 0 := by linarith
        exact le_antisymm hle (mul_nonneg (sub_nonneg.mpr hα1) hw.le)
      refine ⟨1, hpos, by norm_num, ?_⟩
      rw [Complex.one_im, neg_mul, h1α0, neg_zero]
    · have hy_pos : 0 < -y_min := by linarith
      let t : ℝ := (1 - α) * width K / (-y_min)
      have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hw.le) hy_pos.le
      have ht1 : t ≤ 1 := (div_le_one hy_pos).mpr h1α_hi
      let zb : ℂ := (1 - t) • (-1 : ℂ) + t • z_min
      have hzb_mem : zb ∈ K := hKconv hneg hz_min (sub_nonneg.mpr ht1) ht0 (by ring)
      have hzb_re := (mem_closedBall_of_diam_two hK.isBounded hd.le hneg hpos hzb_mem).2.2
      have hzb_im : zb.im = -(1 - α) * width K := by
        rw [real_combo_im, Complex.neg_im, Complex.one_im, hz_min_im, neg_zero, mul_zero,
          zero_add]
        have hne : -y_min ≠ 0 := hy_pos.ne'
        calc t * y_min = ((1 - α) * width K / (-y_min)) * y_min := rfl
          _ = -(((1 - α) * width K / (-y_min)) * (-y_min)) := by ring
          _ = -((1 - α) * width K) := by rw [div_mul_cancel₀ _ hne]
          _ = -(1 - α) * width K := by ring
      exact ⟨zb, hzb_mem, hzb_re, hzb_im⟩
  exact ⟨α, ⟨hα0, hα1⟩, hzTop, hzBot⟩

/-- For a normalized compact convex set $K \subset \mathbb{C}$ ($\mathrm{diam}(K) = 2$,
$-1, 1 \in K$) with $w(K) > 0$ and $\delta \in (0, 1)$, $\mathrm{volume}(K_\delta) \ge w(K)\delta$.
-/
theorem volume_kSlice_ge {K : Set ℂ} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hd : diam K = 2) (hw : 0 < width K) (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (width K * δ) ≤ volume (kSlice K (-1) 1 δ) := by
  obtain ⟨α, ⟨hα0, hα1⟩, ⟨zt, hzt_mem, hzt_re, hzt_im⟩, ⟨zb, hzb_mem, hzb_re, hzb_im⟩⟩ :=
    exists_kSlice_top_bot_points hK hKconv hd hw hneg hpos
  let Spos : Set ℂ := {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im}
  let Sneg : Set ℂ := {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ w.im ≤ 0}
  let Sneg' : Set ℂ := {w ∈ K | w.re ∈ Set.Icc (-δ) δ ∧ w.im < 0}
  have hup := volume_upper_triangle_ge hK hKconv hneg hpos hzt_mem hzt_re
    (hzt_im ▸ mul_nonneg hα0 hw.le) hδ
  rw [hzt_im] at hup
  let Kstar : Set ℂ := star '' K
  have hKstar_cpt : IsCompact Kstar := hK.image Complex.continuous_conj
  have hKstar_conv : Convex ℝ Kstar := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    refine ⟨a • u + b • v, hKconv hu hv ha hb hab, ?_⟩
    simp only [Complex.real_smul]
    change (starRingEnd ℂ) (a * u + b * v) = a * (starRingEnd ℂ) u + b * (starRingEnd ℂ) v
    simp
  have hneg_star : (-1 : ℂ) ∈ Kstar := ⟨-1, hneg, by simp⟩
  have hpos_star : (1 : ℂ) ∈ Kstar := ⟨1, hpos, by simp⟩
  have hzb_star : star zb ∈ Kstar := ⟨zb, hzb_mem, rfl⟩
  have hzb_star_im : (star zb).im = (1 - α) * width K := by
    change -zb.im = _; rw [hzb_im]; ring
  have hdown_star := volume_upper_triangle_ge hKstar_cpt hKstar_conv hneg_star hpos_star hzb_star
    (by simpa using hzb_re) (hzb_star_im ▸ mul_nonneg (sub_nonneg.mpr hα1) hw.le) hδ
  rw [hzb_star_im] at hdown_star
  have hSneg_vol : volume Sneg = volume {w ∈ Kstar | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im} := by
    have hpre : Sneg = Complex.conjLIE.toMeasurableEquiv ⁻¹'
        {w ∈ Kstar | w.re ∈ Set.Icc (-δ) δ ∧ 0 ≤ w.im} := by
      ext w
      have hmem : star w ∈ Kstar ↔ w ∈ K :=
        ⟨fun ⟨z, hz, hzw⟩ ↦ star_inj.mp hzw ▸ hz, fun hw ↦ ⟨w, hw, rfl⟩⟩
      simp only [Sneg, mem_preimage, mem_sep_iff]
      change w ∈ K ∧ w.re ∈ Set.Icc (-δ) δ ∧ w.im ≤ 0 ↔
        star w ∈ Kstar ∧ (star w).re ∈ Set.Icc (-δ) δ ∧ 0 ≤ (star w).im
      rw [hmem]
      simp [Complex.conj_re, Complex.conj_im]
    have hmp : MeasurePreserving Complex.conjLIE.toMeasurableEquiv volume volume :=
      Complex.conjLIE.measurePreserving
    rw [hpre, hmp.measure_preimage_equiv]
  have hline0 : volume {w : ℂ | w.im = 0} = 0 := by
    have hpre : {w : ℂ | w.im = 0} = Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ {0}) := by
      ext w; simp
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hSneg'_eq : volume Sneg' = volume Sneg := by
    refine le_antisymm (measure_mono fun _ hw ↦ ⟨hw.1, hw.2.1, hw.2.2.le⟩) ?_
    have hsub : Sneg ⊆ Sneg' ∪ {w : ℂ | w.im = 0} := fun w hw ↦
      (lt_or_eq_of_le hw.2.2).imp (fun h ↦ ⟨hw.1, hw.2.1, h⟩) fun h ↦ h
    calc volume Sneg ≤ volume (Sneg' ∪ {w : ℂ | w.im = 0}) := measure_mono hsub
      _ ≤ volume Sneg' + volume {w : ℂ | w.im = 0} := measure_union_le _ _
      _ = volume Sneg' := by rw [hline0, add_zero]
  have hSneg'_meas : MeasurableSet Sneg' := by
    have hS_eq : Sneg' =
        K ∩ (Complex.re ⁻¹' Set.Icc (-δ) δ) ∩ (Complex.im ⁻¹' Set.Iio (0 : ℝ)) := by
      ext w; simp only [Sneg', mem_sep_iff, mem_inter_iff, mem_preimage, mem_Iio, and_assoc]
    rw [hS_eq]
    exact (hK.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)).measurableSet.inter
      (isOpen_Iio.preimage Complex.continuous_im).measurableSet
  have hdisj : Disjoint Spos Sneg' := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2.2 h2.2.2
  have hunion_sub : Spos ∪ Sneg' ⊆ kSlice K (-1) 1 δ := by
    rw [kSlice_neg_one_one]
    rintro w (hw | hw) <;> exact ⟨hw.1, hw.2.1⟩
  have hnn1 : 0 ≤ α * width K * δ := mul_nonneg (mul_nonneg hα0 hw.le) hδ.1.le
  have hnn2 : 0 ≤ (1 - α) * width K * δ :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hw.le) hδ.1.le
  calc ENNReal.ofReal (width K * δ)
      = ENNReal.ofReal (α * width K * δ + (1 - α) * width K * δ) := by congr 1; ring
    _ = ENNReal.ofReal (α * width K * δ) + ENNReal.ofReal ((1 - α) * width K * δ) :=
        ENNReal.ofReal_add hnn1 hnn2
    _ ≤ volume Spos + volume Sneg' :=
        add_le_add hup (by rw [hSneg'_eq, hSneg_vol]; exact hdown_star)
    _ = volume (Spos ∪ Sneg') := (measure_union hdisj hSneg'_meas).symm
    _ ≤ volume (kSlice K (-1) 1 δ) := measure_mono hunion_sub

/-- Area slice ratio on any compact convex set $K \subset \mathbb{C}$ with $w(K) > 0$:
$K$ has finite area and $\theta = \delta / 4$ is admissible in the main slice estimate. -/
theorem volume_kSlice_bounds {K : Set ℂ} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hw : 0 < width K) {A B : ℂ} (hA : A ∈ K) (hB : B ∈ K) (hAB : dist A B = diam K)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    volume K ≠ ⊤ ∧ ENNReal.ofReal (δ / 4) * volume K ≤ volume (kSlice K A B δ) := by
  have hd_pos : 0 < diam K := lt_of_lt_of_le hw (width_le_diam hK.isBounded)
  have hAB_ne : A ≠ B := fun h ↦ hd_pos.ne' (by rw [← hAB, h, dist_self])
  obtain ⟨κ, z₀, hκ, hκ_norm, hφA, hφB, hneg1, hpos1⟩ :=
    exists_affineMap_normalize hA hB hAB_ne
  rw [hAB] at hκ_norm
  set φ : ℂ → ℂ := affineMap κ z₀
  let K' : Set ℂ := φ '' K
  have hcont : Continuous φ := by
    rw [show φ = affineMap κ z₀ from rfl, affineMap_def]
    exact continuous_const.mul (continuous_id.sub continuous_const)
  have hK' : IsCompact K' := hK.image hcont
  have hK'conv : Convex ℝ K' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hKconv hx hy ha hb hab, ?_⟩
    simp only [φ, affineMap_apply, Complex.real_smul]
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    calc κ * (↑a * x + ↑b * y - z₀)
        = κ * (↑a * x + ↑b * y) - κ * z₀ * (↑a + ↑b) := by rw [habC, mul_one]; ring
      _ = ↑a * (κ * (x - z₀)) + ↑b * (κ * (y - z₀)) := by ring
  have hdiam' : diam K' = 2 := by
    rw [show K' = affineMap κ z₀ '' K from rfl, diam_image_affineMap hκ z₀ K, hκ_norm,
      div_mul_cancel₀ _ hd_pos.ne']
  have hw' : 0 < width K' := by
    rw [show K' = affineMap κ z₀ '' K from rfl, width_image_affineMap hκ z₀ hK.isBounded, hκ_norm]
    exact mul_pos (div_pos zero_lt_two hd_pos) hw
  have hkSlice_eq : φ '' kSlice K A B δ = kSlice K' (-1) 1 δ := by
    have h := image_affineMap_kSlice hκ z₀ K A B δ
    change φ '' kSlice K A B δ = kSlice K' (φ A) (φ B) δ at h
    rwa [hφA, hφB] at h
  have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hsc_K : volume K' = ENNReal.ofReal (‖κ‖ ^ 2) * volume K :=
    volume_image_affineMap hκ z₀ K
  have hsc_slice : volume (kSlice K' (-1) 1 δ) =
      ENNReal.ofReal (‖κ‖ ^ 2) * volume (kSlice K A B δ) := by
    rw [← hkSlice_eq, volume_image_affineMap hκ z₀ _]
  have hκ2_enn0 : ENNReal.ofReal (‖κ‖ ^ 2) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_ne_zero hκ_pos.ne')
  have hκ2_enntop : ENNReal.ofReal (‖κ‖ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨hK.measure_lt_top.ne, ?_⟩
  have hup' := volume_le_four_mul_width hK'.isBounded hdiam' hneg1 hpos1
  have hlo' := volume_kSlice_ge hK' hK'conv hdiam' hw' hneg1 hpos1 hδ
  have hratio' : ENNReal.ofReal (δ / 4) * volume K' ≤ volume (kSlice K' (-1) 1 δ) := by
    calc ENNReal.ofReal (δ / 4) * volume K'
        ≤ ENNReal.ofReal (δ / 4) * ENNReal.ofReal (4 * width K') :=
          mul_le_mul_of_nonneg_left hup' (by positivity)
      _ = ENNReal.ofReal (width K' * δ) := by
          rw [← ENNReal.ofReal_mul (div_pos hδ.1 zero_lt_four).le]; congr 1; ring
      _ ≤ volume (kSlice K' (-1) 1 δ) := hlo'
  rw [hsc_K, hsc_slice, mul_left_comm] at hratio'
  exact (ENNReal.mul_le_mul_iff_right hκ2_enn0 hκ2_enntop).mp hratio'

end Papers.arxiv_2306_14315
