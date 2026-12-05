module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushik Mohanta, Jagmohan Tyagi, "Improved
   Hardy inequalities on Riemannian Manifolds", arXiv:2308.10303,
   https://arxiv.org/abs/2308.10303v1, DOI: https://doi.org/10.1080/17476933.2023.2247998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10303.HalfSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Test-Function and Volume Helpers for Errata Disproofs

Shared 1D measure-preserving coordinate bridge, cubic Hermite $C^1$ step/bump test functions,
and $\mathbb{R}^2$ annulus volume identities used across the formal counterexamples in
`ErrataPart1.lean` and `ErrataPart2.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_10303

open Bundle FiberBundle Filter MeasureTheory Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff Distributions ENNReal Manifold Topology

/-! ### 1D Euclidean coordinate bridge -/

/-- Measure-preserving equivalence `EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ` mapping `x ↦ x 0`. -/
def equivFin1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

@[simp]
theorem equivFin1_apply (x : EuclideanSpace ℝ (Fin 1)) : equivFin1 x = x 0 := by rfl

theorem measurePreserving_equivFin1 :
    MeasurePreserving equivFin1 (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1))

theorem setIntegral_euclidean1 (s : Set ℝ) (f : ℝ → ℝ) :
    ∫ x in equivFin1 ⁻¹' s, f (x 0) ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))) =
      ∫ t in s, f t ∂volume := by
  have h := measurePreserving_equivFin1.setIntegral_preimage_emb equivFin1.measurableEmbedding f s
  simpa only [Function.comp_def, equivFin1_apply] using h

theorem gradient_comp_coord0 {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x =
      deriv f (x 0) • lastBasisVec 1 (le_refl 1) := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hfd := hf.hasDerivAt.comp_hasFDerivAt x hproj
  rw [gradient, show (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) = f ∘ (fun y ↦ y 0) from rfl,
    hfd.fderiv]
  apply ext_inner_right ℝ; intro v
  rw [InnerProductSpace.toDual_symm_apply, real_inner_smul_left, lastBasisVec_def,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

theorem norm_gradient_comp_coord0 {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    ‖gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x‖ = |deriv f (x 0)| := by
  have h1 : ‖lastBasisVec 1 (le_refl 1)‖ = 1 := by
    rw [lastBasisVec_def]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  rw [gradient_comp_coord0 hf, norm_smul, Real.norm_eq_abs, h1, mul_one]

/-! ### Cubic Hermite $C^1$ step and bump functions -/

/-- Cubic Hermite smooth step function: `0` on `(-∞, 0]`, `3 t^2 - 2 t^3` on `(0, 1)`, and
`1` on `[1, ∞)`. -/
def hermiteStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1

theorem hermiteStep_def (t : ℝ) :
    hermiteStep t = if t ≤ 0 then 0 else if t < 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1 := by rfl

theorem hermiteStep_of_nonpos {t : ℝ} (ht : t ≤ 0) : hermiteStep t = 0 := by
  simp [hermiteStep_def, ht]

theorem hermiteStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : hermiteStep t = 1 := by
  have h1 : ¬ t ≤ 0 := by linarith
  have h2 : ¬ t < 1 := by linarith
  simp [hermiteStep_def, h1, h2]

theorem hermiteStep_symm (t : ℝ) : hermiteStep (1 - t) = 1 - hermiteStep t := by
  rw [hermiteStep_def, hermiteStep_def]
  by_cases h0 : t ≤ 0
  · by_cases h1 : 1 - t ≤ 0
    · linarith
    · have h2 : ¬ 1 - t < 1 := by linarith
      simp [h0, h1, h2]
  · push Not at h0
    by_cases h1 : t < 1
    · have ha : ¬ 1 - t ≤ 0 := by linarith
      have hb : 1 - t < 1 := by linarith
      simp only [h0.not_ge, h1, ha, hb, ↓reduceIte]; ring
    · push Not at h1
      have ha : 1 - t ≤ 0 := by linarith
      simp [h0.not_ge, h1.not_gt, ha]

theorem hermiteStep_nonneg (t : ℝ) : 0 ≤ hermiteStep t := by
  rw [hermiteStep_def]
  split_ifs with h1 h2
  · exact le_refl 0
  · push Not at h1; nlinarith [sq_nonneg t]
  · exact zero_le_one

theorem hermiteStep_le_one (t : ℝ) : hermiteStep t ≤ 1 := by
  have h := hermiteStep_nonneg (1 - t)
  rw [hermiteStep_symm] at h
  linarith

private theorem hasDerivAt_hermiteStep_zero : HasDerivAt hermiteStep 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  refine Filter.eventually_of_mem
    (Metric.ball_mem_nhds 0 (lt_min one_pos (show 0 < c / 3 by positivity))) fun h hh ↦ ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  have h1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have h2 : |h| < c / 3 := lt_of_lt_of_le hh (min_le_right _ _)
  simp only [zero_add, hermiteStep_of_nonpos (le_refl 0), sub_zero, smul_zero, Real.norm_eq_abs]
  by_cases hle : h ≤ 0
  · rw [hermiteStep_of_nonpos hle, abs_zero]
    exact mul_nonneg hc.le (abs_nonneg h)
  · push Not at hle
    have hlt1 : h < 1 := by rw [abs_of_pos hle] at h1; exact h1
    have hval_h : hermiteStep h = 3 * h ^ 2 - 2 * h ^ 3 := by
      simp [hermiteStep_def, hle.not_ge, hlt1]
    rw [hval_h, abs_of_nonneg (by nlinarith [sq_nonneg h]), abs_of_pos hle]
    rw [abs_of_pos hle] at h2
    nlinarith [sq_nonneg h]

theorem hasDerivAt_hermiteStep (t : ℝ) :
    HasDerivAt hermiteStep (6 * max 0 (min 1 t) * (1 - max 0 (min 1 t))) t := by
  by_cases h0 : t < 0
  · have hev : hermiteStep =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds h0) fun s hs ↦ hermiteStep_of_nonpos (le_of_lt hs)
    have hval : 6 * max 0 (min 1 t) * (1 - max 0 (min 1 t)) = 0 := by
      rw [min_eq_right (by linarith), max_eq_left h0.le]; ring
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h0eq : t = 0
    · subst h0eq
      have hval : 6 * max 0 (min 1 (0 : ℝ)) * (1 - max 0 (min 1 (0 : ℝ))) = 0 := by norm_num
      rw [hval]
      exact hasDerivAt_hermiteStep_zero
    · have h0pos : 0 < t := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0eq)
      by_cases h1 : t < 1
      · have hev : hermiteStep =ᶠ[𝓝 t] fun s ↦ 3 * s ^ 2 - 2 * s ^ 3 :=
          Filter.eventually_of_mem (Ioo_mem_nhds h0pos h1) fun s hs ↦ by
            simp [hermiteStep_def, hs.1.not_ge, hs.2]
        have hval : 6 * max 0 (min 1 t) * (1 - max 0 (min 1 t)) = 6 * t - 6 * t ^ 2 := by
          rw [min_eq_right h1.le, max_eq_right h0pos.le]; ring
        rw [hval]
        have hd : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (6 * t - 6 * t ^ 2) t := by
          have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
            have h := (hasDerivAt_id t).mul (hasDerivAt_id t)
            convert h using 1
            · ext s; simp [sq]
            · simp only [id_eq]; ring
          have hp3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
            have h := hp2.mul (hasDerivAt_id t)
            convert h using 1
            · ext s; simp [pow_succ]
            · simp only [id_eq]; ring
          have d1 := (hp2.const_mul (3 : ℝ)).sub (hp3.const_mul (2 : ℝ))
          convert d1 using 1; ring
        exact hd.congr_of_eventuallyEq hev
      · by_cases h1eq : t = 1
        · subst h1eq
          have hval : 6 * max 0 (min 1 (1 : ℝ)) * (1 - max 0 (min 1 (1 : ℝ))) = 0 := by norm_num
          rw [hval]
          have hsub : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1 : ℝ) (1 : ℝ) :=
            (hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)
          have hcomp : HasDerivAt (fun s : ℝ ↦ 1 - hermiteStep (1 - s)) 0 (1 : ℝ) := by
            have h0d : HasDerivAt hermiteStep 0 ((1 : ℝ) - 1) := by
              simpa only [sub_self] using hasDerivAt_hermiteStep_zero
            simpa only [Function.comp_def, mul_neg, mul_one, neg_zero] using
              (h0d.comp (1 : ℝ) hsub).const_sub (1 : ℝ)
          exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
            dsimp only; rw [hermiteStep_symm]; ring)
        · have h1gt : 1 < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1eq)
          have hev : hermiteStep =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds h1gt) fun s hs ↦ hermiteStep_of_one_le hs.le
          have hval : 6 * max 0 (min 1 t) * (1 - max 0 (min 1 t)) = 0 := by
            rw [min_eq_left h1gt.le, max_eq_right zero_le_one]; ring
          rw [hval]
          exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

theorem contDiff_hermiteStep : ContDiff ℝ 1 hermiteStep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_hermiteStep t).differentiableAt, ?_⟩
  have heq : deriv hermiteStep = fun t ↦ 6 * max 0 (min 1 t) * (1 - max 0 (min 1 t)) :=
    funext fun t ↦ (hasDerivAt_hermiteStep t).deriv
  rw [heq]
  fun_prop

theorem abs_deriv_hermiteStep_le (t : ℝ) : |deriv hermiteStep t| ≤ 3 / 2 := by
  rw [(hasDerivAt_hermiteStep t).deriv]
  set u : ℝ := max 0 (min 1 t)
  have hu0 : 0 ≤ u := le_max_left _ _
  have hu1 : u ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith [sq_nonneg (u - 1 / 2)]

/-- `C^1` bump supported in `[a, d]` and equal to `1` on `[b, c]` (`a < b ≤ c < d`). -/
def hermiteBump (a b c d t : ℝ) : ℝ :=
  hermiteStep ((t - a) / (b - a)) * hermiteStep ((d - t) / (d - c))

theorem hermiteBump_def (a b c d t : ℝ) :
    hermiteBump a b c d t =
      hermiteStep ((t - a) / (b - a)) * hermiteStep ((d - t) / (d - c)) := by rfl

theorem contDiff_hermiteBump (a b c d : ℝ) : ContDiff ℝ 1 (hermiteBump a b c d) := by
  unfold hermiteBump
  exact (contDiff_hermiteStep.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (contDiff_hermiteStep.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem hermiteBump_nonneg (a b c d t : ℝ) : 0 ≤ hermiteBump a b c d t :=
  mul_nonneg (hermiteStep_nonneg _) (hermiteStep_nonneg _)

theorem hermiteBump_le_one (a b c d t : ℝ) : hermiteBump a b c d t ≤ 1 := by
  rw [hermiteBump_def]
  nlinarith [hermiteStep_nonneg ((t - a) / (b - a)), hermiteStep_le_one ((t - a) / (b - a)),
    hermiteStep_nonneg ((d - t) / (d - c)), hermiteStep_le_one ((d - t) / (d - c))]

theorem hermiteBump_eq_zero_of_le {a b c d t : ℝ} (hab : a < b) (ht : t ≤ a) :
    hermiteBump a b c d t = 0 := by
  have h0 : hermiteStep ((t - a) / (b - a)) = 0 :=
    hermiteStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [hermiteBump_def, h0, zero_mul]

theorem hermiteBump_eq_zero_of_ge {a b c d t : ℝ} (hcd : c < d) (ht : d ≤ t) :
    hermiteBump a b c d t = 0 := by
  have h0 : hermiteStep ((d - t) / (d - c)) = 0 :=
    hermiteStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [hermiteBump_def, h0, mul_zero]

theorem hermiteBump_eq_one {a b c d t : ℝ} (hab : a < b) (hcd : c < d)
    (hlo : b ≤ t) (hhi : t ≤ c) :
    hermiteBump a b c d t = 1 := by
  rw [hermiteBump_def]
  have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
  have h2 : 1 ≤ (d - t) / (d - c) := (one_le_div (by linarith)).mpr (by linarith)
  rw [hermiteStep_of_one_le h1, hermiteStep_of_one_le h2, mul_one]

/-- Derivative bound for a symmetric-width bump `hermiteBump a b c d` with `b - a = d - c = w > 0`
and `b ≤ c`: `|deriv (hermiteBump a b c d) t| ≤ (3 / 2) / w` everywhere. -/
theorem abs_deriv_hermiteBump_le {a b c d w : ℝ} (hw : 0 < w) (hba : b - a = w) (hdc : d - c = w)
    (hbc : b ≤ c) (t : ℝ) :
    |deriv (hermiteBump a b c d) t| ≤ (3 / 2) / w := by
  have hfn : hermiteBump a b c d =
      (fun s : ℝ ↦ hermiteStep ((s - a) / w)) * (fun s : ℝ ↦ hermiteStep ((d - s) / w)) := by
    ext s; simp only [Pi.mul_apply, hermiteBump_def, hba, hdc]
  have hd1 : HasDerivAt (fun s : ℝ ↦ hermiteStep ((s - a) / w))
      (deriv hermiteStep ((t - a) / w) * (1 / w)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - a) / w) (1 / w) t :=
      ((hasDerivAt_id t).sub_const a).div_const w
    have h2 := (hasDerivAt_hermiteStep ((t - a) / w)).comp t hlin
    rw [← (hasDerivAt_hermiteStep _).deriv] at h2
    exact h2
  have hd2 : HasDerivAt (fun s : ℝ ↦ hermiteStep ((d - s) / w))
      (deriv hermiteStep ((d - t) / w) * (-1 / w)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (d - s) / w) (-1 / w) t := by
      have h1 := ((hasDerivAt_id t).const_sub d).div_const w
      exact h1
    have h2 := (hasDerivAt_hermiteStep ((d - t) / w)).comp t hlin
    rw [← (hasDerivAt_hermiteStep _).deriv] at h2
    exact h2
  have hmul := hd1.mul hd2
  rw [hfn, hmul.deriv]
  by_cases htb : t ≤ b
  · have hge1 : 1 ≤ (d - t) / w := (one_le_div hw).mpr (by linarith)
    have hzero : deriv hermiteStep ((d - t) / w) = 0 := by
      rw [(hasDerivAt_hermiteStep _).deriv, min_eq_left hge1, max_eq_right zero_le_one]; ring
    rw [hzero, zero_mul, mul_zero, add_zero, hermiteStep_of_one_le hge1, mul_one,
      abs_mul, abs_of_pos (one_div_pos.mpr hw)]
    have hle := abs_deriv_hermiteStep_le ((t - a) / w)
    calc |deriv hermiteStep ((t - a) / w)| * (1 / w)
        ≤ (3 / 2) * (1 / w) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (3 / 2) / w := by ring
  · push Not at htb
    have hge1 : 1 ≤ (t - a) / w := (one_le_div hw).mpr (by linarith)
    have hzero : deriv hermiteStep ((t - a) / w) = 0 := by
      rw [(hasDerivAt_hermiteStep _).deriv, min_eq_left hge1, max_eq_right zero_le_one]; ring
    rw [hzero, zero_mul, zero_mul, zero_add, hermiteStep_of_one_le hge1, one_mul, abs_mul,
      show |(-1 / w : ℝ)| = 1 / w by
        rw [neg_div, abs_neg, abs_of_pos (one_div_pos.mpr hw)]]
    have hle := abs_deriv_hermiteStep_le ((d - t) / w)
    calc |deriv hermiteStep ((d - t) / w)| * (1 / w)
        ≤ (3 / 2) * (1 / w) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (3 / 2) / w := by ring

theorem tsupport_hermiteBump_subset {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    tsupport (hermiteBump a b c d) ⊆ Icc a d := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · exact ht (hermiteBump_eq_zero_of_le hab hlt.le)
  · exact ht (hermiteBump_eq_zero_of_ge hcd hgt.le)

theorem isCc1On_coord0_hermiteBump {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hsub : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ∈ Icc a d → x ∈ Ω) :
    IsCc1On (𝓡 1) Ω (fun x : EuclideanSpace ℝ (Fin 1) ↦ hermiteBump a b c d (x 0)) := by
  rw [isCc1On_euclidean_iff]
  have hcd1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ hermiteBump a b c d (x 0)) :=
    (contDiff_hermiteBump a b c d).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hts : tsupport (fun x : EuclideanSpace ℝ (Fin 1) ↦ hermiteBump a b c d (x 0)) ⊆
      equivFin1 ⁻¹' Icc a d := by
    refine closure_minimal (fun x hx ↦ ?_)
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)
    exact tsupport_hermiteBump_subset hab hcd (subset_tsupport _ hx)
  have hcomp : IsCompact (equivFin1 ⁻¹' Icc a d) := by
    have hbdd : Bornology.IsBounded (equivFin1 ⁻¹' Icc a d) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
      refine ⟨max |a| |d|, fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      have hx' : a ≤ x 0 ∧ x 0 ≤ d := hx
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |d|],
        by linarith [le_abs_self d, le_max_right |a| |d|]⟩
    exact Metric.isCompact_of_isClosed_isBounded
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous) hbdd
  refine ⟨hcd1, hcomp.of_isClosed_subset (isClosed_tsupport _) hts,
    fun x hx ↦ hsub x (hts hx)⟩

/-! ### $\mathbb{R}^2$ annulus volume identities -/

/-- Volume of an open annulus `B(0, R) \ closedBall(0, r)` in `ℝ^2` for `0 ≤ r < R`. -/
theorem volume_openAnnulus_fin2 {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (Metric.ball 0 R \ Metric.closedBall 0 r) =
      ENNReal.ofReal (R ^ 2 - r ^ 2) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hrR
  rw [measure_sdiff hsub Metric.isClosed_closedBall.nullMeasurableSet
      (measure_closedBall_lt_top.ne),
    Measure.addHaar_closedBall_eq_addHaar_ball,
    Measure.addHaar_ball (μ := volume) (0 : EuclideanSpace ℝ (Fin 2)) (hr.trans hrR.le),
    Measure.addHaar_ball (μ := volume) (0 : EuclideanSpace ℝ (Fin 2)) hr,
    finrank_euclideanSpace_fin, ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
    ← ENNReal.ofReal_sub _ (by positivity)]

/-- Volume of a closed annulus `closedBall(0, R) \ ball(0, r)` in `ℝ^2` for `0 ≤ r ≤ R`. -/
theorem volume_closedAnnulus_fin2 {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (Metric.closedBall 0 R \ Metric.ball 0 r) =
      ENNReal.ofReal (R ^ 2 - r ^ 2) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ Metric.closedBall 0 R :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR)
  rw [measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_closedBall_eq_addHaar_ball,
    Measure.addHaar_ball (μ := volume) (0 : EuclideanSpace ℝ (Fin 2)) (hr.trans hrR),
    Measure.addHaar_ball (μ := volume) (0 : EuclideanSpace ℝ (Fin 2)) hr,
    finrank_euclideanSpace_fin, ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
    ← ENNReal.ofReal_sub _ (by positivity)]

end Papers.arxiv_2308_10303
