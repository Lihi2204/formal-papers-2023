module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.LinearizationLemma

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Six-Point Large-`a` Numerical Enclosures and Interval-Certificate Toolkit

Shared elementary numerical enclosures (`Real.pi`, `Real.sqrt 2`, `Real.sqrt 3`, trigonometric and
exponential Taylor bounds, and inverse-cosine rational enclosures) together with the
`a = 96 / 10` interval-certificate machinery supporting the Appendix D.5.3–D.5.6 six-point
estimates in Hardin and Tenpas, *Universally Optimal Periodic Configurations in the Plane*
(`arXiv:2307.15822v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.pi_bounds_d4`, `Papers.arxiv_2307_15822.sqrt_two_bounds`,
  `Papers.arxiv_2307_15822.sqrt_three_bounds_d4`,
  `Papers.arxiv_2307_15822.coeff_pi_sqrt3_bounds`: 4-digit rational enclosures for `π`, `√2`,
  `√3`, `1 / (√3 π)`, and `√3 / π`.
* `Papers.arxiv_2307_15822.sin_taylor_bounds`, `Papers.arxiv_2307_15822.cosLb`,
  `Papers.arxiv_2307_15822.cosUb`, `Papers.arxiv_2307_15822.cos_two_pi_bounds`,
  `Papers.arxiv_2307_15822.arccos_div_two_pi_enclosure`: trigonometric Taylor enclosures and
  exact/rational `arccos t / (2π)` evaluations.
* `Papers.arxiv_2307_15822.expLb`, `Papers.arxiv_2307_15822.expUb`,
  `Papers.arxiv_2307_15822.exp_third_mul_neg_third`,
  `Papers.arxiv_2307_15822.expLb_le_exp`, `Papers.arxiv_2307_15822.exp_le_expUb`:
  Taylor enclosures and exponential cancellation bounds for `Real.exp` on `[-8, 2]`.
* `Papers.arxiv_2307_15822.ftValLb`, `Papers.arxiv_2307_15822.ftDerLb`,
  `Papers.arxiv_2307_15822.ft_box_bounds`, `Papers.arxiv_2307_15822.coverList`,
  `Papers.arxiv_2307_15822.cover_steps`: `x`-monotone box enclosures and list-partition induction
  for the truncated potential `tildeFT6` at `a = 96 / 10`.
-/

public section

namespace Papers.arxiv_2307_15822

noncomputable section

/-! ### 1. Basic Numerical Enclosures and Exponential Identities -/

/-- Four-digit rational bounds `3.1415 < π < 3.1416`. -/
theorem pi_bounds_d4 :
    (31415 / 10000 : ℝ) < Real.pi ∧ Real.pi < 31416 / 10000 :=
  ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩

/-- Four-digit rational bounds `1.4142 < √2 < 1.4143`. -/
theorem sqrt_two_bounds :
    (14142 / 10000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 14143 / 10000 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith⟩

/-- Four-digit rational bounds `1.7320 < √3 < 1.7321`. -/
theorem sqrt_three_bounds_d4 :
    (17320 / 10000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 17321 / 10000 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  exact ⟨by nlinarith, by nlinarith⟩

/-- Derived 4-digit rational enclosures for `1 / (√3 * π)` and `√3 / π`. -/
theorem coeff_pi_sqrt3_bounds :
    let pi_lo : ℝ := 31415 / 10000; let pi_hi : ℝ := 31416 / 10000
    let s3_lo : ℝ := 17320 / 10000; let s3_hi : ℝ := 17321 / 10000
    (1 / (s3_hi * pi_hi) ≤ 1 / (Real.sqrt 3 * Real.pi)) ∧
      (1 / (Real.sqrt 3 * Real.pi) ≤ 1 / (s3_lo * pi_lo)) ∧
      (s3_lo / pi_hi ≤ Real.sqrt 3 / Real.pi) ∧
      (Real.sqrt 3 / Real.pi ≤ s3_hi / pi_lo) := by
  dsimp only
  have hpi := pi_bounds_d4; have hs3 := sqrt_three_bounds_d4
  exact ⟨(one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul'' hs3.2 hpi.2 (by positivity) Real.pi_pos.le)).le,
    (one_div_lt_one_div_of_lt (by norm_num)
      (mul_lt_mul'' hs3.1 hpi.1 (by norm_num) (by norm_num))).le,
    ((div_lt_div_iff₀ (by norm_num) Real.pi_pos).mpr (by nlinarith)).le,
    ((div_lt_div_iff₀ Real.pi_pos (by norm_num)).mpr (by nlinarith)).le⟩

/-- Cancellation identity `e^{a / 3} * (e^{-a / 3} * x) = x`. -/
theorem exp_third_mul_neg_third (a x : ℝ) :
    Real.exp (a / 3) * (Real.exp (-a / 3) * x) = x := by
  rw [← mul_assoc, ← Real.exp_add, show a / 3 + -a / 3 = 0 by ring, Real.exp_zero, one_mul]

/-- Positivity on `[0, ∞)` from vanishing at `0` and nonnegative derivative. -/
theorem nonneg_of_deriv_nonneg_Ici {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0) (hnn : ∀ t ≥ 0, 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [(hf t).deriv]; exact hnn t (interior_subset ht)
  have h := hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  rwa [hf0] at h

/-- Positivity on `(-∞, 0]` from vanishing at `0` and nonpositive derivative. -/
theorem nonneg_of_deriv_nonpos_Iic {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0) (hnp : ∀ t ≤ 0, f' t ≤ 0) {x : ℝ} (hx : x ≤ 0) : 0 ≤ f x := by
  have hm := antitoneOn_of_deriv_nonpos (convex_Iic 0)
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [(hf t).deriv]; exact hnp t (interior_subset ht)
  have h := hm hx (le_rfl : (0 : ℝ) ∈ Set.Iic 0) hx
  rwa [hf0] at h

/-- Derivative of `s ↦ s ^ (k + 1) / d`. -/
theorem hasDerivAt_pow_div (k : ℕ) (d : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / d) ((k + 1 : ℝ) * t ^ k / d) t :=
  ((hasDerivAt_pow (k + 1) t).div_const d).congr_deriv (by push_cast; ring)

private lemma hd_p2 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
  (hasDerivAt_pow_div 1 2 t).congr_deriv (by ring)

private lemma hd_p3 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t :=
  (hasDerivAt_pow_div 2 6 t).congr_deriv (by ring)

private lemma hd_p4 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t :=
  (hasDerivAt_pow_div 3 24 t).congr_deriv (by ring)

private lemma hd_p5 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 120) (t ^ 4 / 24) t :=
  (hasDerivAt_pow_div 4 120 t).congr_deriv (by ring)

private lemma hd_p6 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 6 / 720) (t ^ 5 / 120) t :=
  (hasDerivAt_pow_div 5 720 t).congr_deriv (by ring)

private lemma hd_p7 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 7 / 5040) (t ^ 6 / 720) t :=
  (hasDerivAt_pow_div 6 5040 t).congr_deriv (by ring)

/-! ### 2. Trigonometric and Exponential Taylor Enclosures -/

/-- Alternating Taylor polynomial bounds for `Real.sin` and `Real.cos` on `[0, ∞)`. -/
theorem sin_taylor_bounds {θ : ℝ} (hθ : 0 ≤ θ) :
    (θ - θ ^ 3 / 6 ≤ Real.sin θ) ∧ (Real.sin θ ≤ θ) ∧
      (Real.sin θ ≤ θ - θ ^ 3 / 6 + θ ^ 5 / 120) ∧
      (θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 ≤ Real.sin θ) ∧
      (Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24) := by
  have hs1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x := fun x hx ↦ nonneg_of_deriv_nonneg_Ici
    (fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (by simp) (fun t _ ↦ by linarith [Real.cos_le_one t]) hx
  have hc2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := fun x hx ↦ nonneg_of_deriv_nonneg_Ici
    (fun t ↦ (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t 1).sub (hd_p2 t)))
    (by simp) (fun t ht ↦ by linarith [hs1 t ht]) hx
  have hs3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) := fun x hx ↦ nonneg_of_deriv_nonneg_Ici
    (fun t ↦ (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub (hd_p3 t)))
    (by simp) (fun t ht ↦ by linarith [hc2 t ht]) hx
  have hc4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := fun x hx ↦
    nonneg_of_deriv_nonneg_Ici
      (fun t ↦ (((hasDerivAt_const t 1).sub (hd_p2 t)).add (hd_p4 t)).sub (Real.hasDerivAt_cos t))
      (by simp) (fun t ht ↦ by linarith [hs3 t ht]) hx
  have hs5 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := fun x hx ↦
    nonneg_of_deriv_nonneg_Ici
      (fun t ↦ (((hasDerivAt_id t).sub (hd_p3 t)).add (hd_p5 t)).sub (Real.hasDerivAt_sin t))
      (by simp) (fun t ht ↦ by linarith [hc4 t ht]) hx
  have hc6 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := fun x hx ↦
    nonneg_of_deriv_nonneg_Ici (fun t ↦ (Real.hasDerivAt_cos t).sub
      ((((hasDerivAt_const t 1).sub (hd_p2 t)).add (hd_p4 t)).sub (hd_p6 t)))
      (by simp) (fun t ht ↦ by linarith [hs5 t ht]) hx
  have hs7 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := fun x hx ↦
    nonneg_of_deriv_nonneg_Ici (fun t ↦ (Real.hasDerivAt_sin t).sub
      ((((hasDerivAt_id t).sub (hd_p3 t)).add (hd_p5 t)).sub (hd_p7 t)))
      (by simp) (fun t ht ↦ by linarith [hc6 t ht]) hx
  exact ⟨by linarith [hs3 θ hθ], by linarith [hs1 θ hθ], by linarith [hs5 θ hθ],
    by linarith [hs7 θ hθ], by linarith [hc4 θ hθ]⟩

/-- Rational upper envelope for `Real.cos (2π z)` on `[1 / 6, 1 / 2]`. -/
def cosUb (z : ℝ) : ℝ :=
  if z ≤ 1 / 4 then let th := 2 * (31416 / 10000) * (1 / 4 - z); th - th ^ 3 / 6 + th ^ 5 / 120
  else let th := 2 * (31415 / 10000) * (z - 1 / 4)
    0 - (th - th ^ 3 / 6 + th ^ 5 / 120 - th ^ 7 / 5040)

/-- Unapplied definitional unfolding of `cosUb`. -/
theorem cosUb_def : cosUb = fun z ↦
    if z ≤ 1 / 4 then let th := 2 * (31416 / 10000) * (1 / 4 - z); th - th ^ 3 / 6 + th ^ 5 / 120
    else let th := 2 * (31415 / 10000) * (z - 1 / 4)
      0 - (th - th ^ 3 / 6 + th ^ 5 / 120 - th ^ 7 / 5040) := by rfl

@[simp] theorem cosUb_apply (z : ℝ) :
    cosUb z =
      if z ≤ 1 / 4 then let th := 2 * (31416 / 10000) * (1 / 4 - z); th - th ^ 3 / 6 + th ^ 5 / 120
      else let th := 2 * (31415 / 10000) * (z - 1 / 4)
        0 - (th - th ^ 3 / 6 + th ^ 5 / 120 - th ^ 7 / 5040) := by rfl

/-- Rational lower envelope for `Real.cos (2π z)` on `[1 / 6, 1 / 2]`. -/
def cosLb (z : ℝ) : ℝ :=
  if z ≤ 1 / 4 then let th := 2 * (31415 / 10000) * (1 / 4 - z); th - th ^ 3 / 6
  else let th := 2 * (31416 / 10000) * (z - 1 / 4); 0 - (th - th ^ 3 / 6 + th ^ 5 / 120)

/-- Unapplied definitional unfolding of `cosLb`. -/
theorem cosLb_def : cosLb = fun z ↦
    if z ≤ 1 / 4 then let th := 2 * (31415 / 10000) * (1 / 4 - z); th - th ^ 3 / 6
    else let th := 2 * (31416 / 10000) * (z - 1 / 4); 0 - (th - th ^ 3 / 6 + th ^ 5 / 120) := by rfl

@[simp] theorem cosLb_apply (z : ℝ) :
    cosLb z =
      if z ≤ 1 / 4 then let th := 2 * (31415 / 10000) * (1 / 4 - z); th - th ^ 3 / 6
      else let th := 2 * (31416 / 10000) * (z - 1 / 4);
        0 - (th - th ^ 3 / 6 + th ^ 5 / 120) := by rfl

private lemma sin_mono_Icc_zero_pi_div_two : MonotoneOn Real.sin (Set.Icc 0 (Real.pi / 2)) :=
  Real.strictMonoOn_sin.monotoneOn.mono fun _ hx ↦ ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩

/-- Rigorous enclosure `cosLb z ≤ Real.cos (2π z) ≤ cosUb z` for `z ∈ [1 / 6, 1 / 2]`. -/
theorem cos_two_pi_bounds {z : ℝ} (hz : z ∈ Set.Icc (1 / 6 : ℝ) (1 / 2)) :
    cosLb z ≤ Real.cos (2 * Real.pi * z) ∧ Real.cos (2 * Real.pi * z) ≤ cosUb z := by
  have hpi := pi_bounds_d4
  have hcos_eq : Real.cos (2 * Real.pi * z) = Real.sin (2 * Real.pi * (1 / 4 - z)) := by
    rw [show 2 * Real.pi * (1 / 4 - z) = Real.pi / 2 - 2 * Real.pi * z by ring,
      Real.sin_pi_div_two_sub]
  rw [cosLb_apply, cosUb_apply]
  split_ifs with hz4
  · set th_lo := 2 * (31415 / 10000 : ℝ) * (1 / 4 - z)
    set th_ex := 2 * Real.pi * (1 / 4 - z)
    set th_hi := 2 * (31416 / 10000 : ℝ) * (1 / 4 - z)
    have hsub_nn : 0 ≤ 1 / 4 - z := by linarith
    have hlo_nn : 0 ≤ th_lo := by positivity
    have hlo_ex : th_lo ≤ th_ex := mul_le_mul_of_nonneg_right (by linarith [hpi.1]) hsub_nn
    have hex_hi : th_ex ≤ th_hi := mul_le_mul_of_nonneg_right (by linarith [hpi.2]) hsub_nn
    have hhi_pi2 : th_hi ≤ Real.pi / 2 := by
      have : 1 / 4 - z ≤ 1 / 12 := by linarith [hz.1]
      dsimp only [th_hi]; linarith [hpi.1]
    rw [hcos_eq]
    exact ⟨le_trans (sin_taylor_bounds hlo_nn).1
        (sin_mono_Icc_zero_pi_div_two ⟨hlo_nn, by linarith⟩ ⟨by linarith, by linarith⟩ hlo_ex),
      le_trans (sin_mono_Icc_zero_pi_div_two ⟨by linarith, by linarith⟩ ⟨by linarith, hhi_pi2⟩
        hex_hi) (sin_taylor_bounds (by linarith)).2.2.1⟩
  · push Not at hz4
    set th_lo := 2 * (31415 / 10000 : ℝ) * (z - 1 / 4)
    set th_ex := 2 * Real.pi * (z - 1 / 4)
    set th_hi := 2 * (31416 / 10000 : ℝ) * (z - 1 / 4)
    have hsub_pos : 0 ≤ z - 1 / 4 := by linarith
    have hsub_le : z - 1 / 4 ≤ 1 / 4 := by linarith [hz.2]
    have hlo_nn : 0 ≤ th_lo := by positivity
    have hlo_ex : th_lo ≤ th_ex := mul_le_mul_of_nonneg_right (by linarith [hpi.1]) hsub_pos
    have hex_pi2 : th_ex ≤ Real.pi / 2 := by dsimp only [th_ex]; nlinarith [Real.pi_pos, hsub_le]
    have hcos_neg : Real.cos (2 * Real.pi * z) = -Real.sin th_ex := by
      rw [hcos_eq, show 2 * Real.pi * (1 / 4 - z) = -th_ex by dsimp [th_ex]; ring, Real.sin_neg]
    rw [hcos_neg, zero_sub, zero_sub]
    refine ⟨?_, ?_⟩
    · have hhi_nn : 0 ≤ th_hi := by positivity
      by_cases hhi_le : th_hi ≤ Real.pi / 2
      · have hex_hi : th_ex ≤ th_hi := mul_le_mul_of_nonneg_right (by linarith [hpi.2]) hsub_pos
        exact neg_le_neg (le_trans
          (sin_mono_Icc_zero_pi_div_two ⟨by linarith, hex_pi2⟩ ⟨hhi_nn, hhi_le⟩ hex_hi)
          (sin_taylor_bounds hhi_nn).2.2.1)
      · push Not at hhi_le
        have hgt : (31415 / 20000 : ℝ) < th_hi := lt_trans (by linarith [hpi.1]) hhi_le
        have hle_max : th_hi ≤ 31416 / 20000 := by dsimp only [th_hi]; linarith [hsub_le]
        have hder_p : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120)
            (1 - s ^ 2 / 2 + s ^ 4 / 24) s := fun s ↦
          ((hasDerivAt_id s).sub (hd_p3 s)).add (hd_p5 s)
        have hm := monotoneOn_of_deriv_nonneg (convex_Icc (31415 / 20000 : ℝ) (31416 / 20000))
          (fun s _ ↦ (hder_p s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hder_p s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
            rw [(hder_p s).deriv]
            have hmem := interior_subset hs
            have hs2_lo : (31415 / 20000 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith [hmem.1]
            have hs2_hi : s ^ 2 ≤ (31416 / 20000 : ℝ) ^ 2 := by nlinarith [hmem.1, hmem.2]
            rw [show s ^ 4 = (s ^ 2) ^ 2 by ring]; nlinarith
        have hval := hm ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hle_max⟩ hgt.le
        have hbase : (1 : ℝ) ≤ (31415 / 20000) - (31415 / 20000) ^ 3 / 6 +
            (31415 / 20000) ^ 5 / 120 := by norm_num
        exact neg_le_neg (le_trans (Real.sin_le_one th_ex) (le_trans hbase hval))
    · exact neg_le_neg (le_trans (sin_taylor_bounds hlo_nn).2.2.2.1
        (sin_mono_Icc_zero_pi_div_two ⟨hlo_nn, by linarith⟩ ⟨by linarith, hex_pi2⟩ hlo_ex))

/-- Exact `arccos t / (2π) = z` from `z ∈ [0, 1 / 2]` and `cos (2π z) = t`. -/
theorem arccos_div_two_pi_eq_of_cos {t z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hcos : Real.cos (2 * Real.pi * z) = t) : Real.arccos t / (2 * Real.pi) = z := by
  rw [← hcos, Real.arccos_cos (mul_nonneg (by positivity) hz.1) (by nlinarith [hz.2, Real.pi_pos])]
  field_simp [Real.pi_ne_zero]

theorem arccos_half_div_two_pi : Real.arccos (1 / 2) / (2 * Real.pi) = 1 / 6 :=
  arccos_div_two_pi_eq_of_cos ⟨by norm_num, by norm_num⟩
    (by rw [show 2 * Real.pi * (1 / 6 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three])

theorem arccos_zero_div_two_pi : Real.arccos 0 / (2 * Real.pi) = 1 / 4 :=
  arccos_div_two_pi_eq_of_cos ⟨by norm_num, by norm_num⟩
    (by rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two])

theorem arccos_neg_half_div_two_pi : Real.arccos (-1 / 2) / (2 * Real.pi) = 1 / 3 :=
  arccos_div_two_pi_eq_of_cos ⟨by norm_num, by norm_num⟩ (by
    rw [show 2 * Real.pi * (1 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring)

theorem arccos_neg_one_div_two_pi : Real.arccos (-1) / (2 * Real.pi) = 1 / 2 :=
  arccos_div_two_pi_eq_of_cos ⟨by norm_num, by norm_num⟩
    (by rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi])

theorem arccos_neg_sqrt2_div_two_pi :
    Real.arccos (-Real.sqrt 2 / 2) / (2 * Real.pi) = 3 / 8 :=
  arccos_div_two_pi_eq_of_cos ⟨by norm_num, by norm_num⟩ (by
    rw [show 2 * Real.pi * (3 / 8 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]; ring)

/-- Enclosure of `arccos t / (2π)` into `[z_lo, z_hi]` via `cosLb` and `cosUb`. -/
theorem arccos_div_two_pi_enclosure {t z_lo z_hi : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (hz_lo : z_lo ∈ Set.Icc (1 / 6 : ℝ) (1 / 2)) (hz_hi : z_hi ∈ Set.Icc (1 / 6 : ℝ) (1 / 2))
    (hlo : t ≤ cosLb z_lo) (hhi : cosUb z_hi ≤ t) :
    Real.arccos t / (2 * Real.pi) ∈ Set.Icc z_lo z_hi := by
  have hc_lo : Real.cos (Real.arccos t) ≤ Real.cos (2 * Real.pi * z_lo) := by
    rw [Real.cos_arccos ht.1 ht.2]; exact le_trans hlo (cos_two_pi_bounds hz_lo).1
  have hc_hi : Real.cos (2 * Real.pi * z_hi) ≤ Real.cos (Real.arccos t) := by
    rw [Real.cos_arccos ht.1 ht.2]; exact le_trans (cos_two_pi_bounds hz_hi).2 hhi
  have harc_mem : Real.arccos t ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩
  have h1 : 2 * Real.pi * z_lo ≤ Real.arccos t := by
    by_contra hlt; push Not at hlt
    exact (Real.strictAntiOn_cos harc_mem
      ⟨mul_nonneg (by positivity) (by linarith [hz_lo.1]), by nlinarith [hz_lo.2, Real.pi_pos]⟩
      hlt).not_ge hc_lo
  have h2 : Real.arccos t ≤ 2 * Real.pi * z_hi := by
    by_contra hlt; push Not at hlt
    exact (Real.strictAntiOn_cos
      ⟨mul_nonneg (by positivity) (by linarith [hz_hi.1]), by nlinarith [hz_hi.2, Real.pi_pos]⟩
      harc_mem hlt).not_ge hc_hi
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Upper bound `t ≤ cosUb z_lo` deduced from `z_lo ≤ arccos t / (2π)`. -/
theorem cos_le_cosUb_of_arccos_ge {t z_lo : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (hz_lo : z_lo ∈ Set.Icc (1 / 6 : ℝ) (1 / 2))
    (hge : z_lo ≤ Real.arccos t / (2 * Real.pi)) : t ≤ cosUb z_lo := by
  have harc_ge : 2 * Real.pi * z_lo ≤ Real.arccos t := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hge; linarith
  have hcos_le := Real.strictAntiOn_cos.antitoneOn
    ⟨mul_nonneg (by positivity) (by linarith [hz_lo.1]), by nlinarith [hz_lo.2, Real.pi_pos]⟩
    ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩ harc_ge
  rw [Real.cos_arccos ht.1 ht.2] at hcos_le
  exact le_trans hcos_le (cos_two_pi_bounds hz_lo).2

/-- Antitonicity of `t ↦ arccos t / (2π)` on `[-1, 1]`. -/
theorem arccos_div_two_pi_antitone {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hs₂ : s₂ ∈ Set.Icc (-1 : ℝ) 1) (hle : s₁ ≤ s₂) :
    Real.arccos s₂ / (2 * Real.pi) ≤ Real.arccos s₁ / (2 * Real.pi) :=
  div_le_div_of_nonneg_right (Real.strictAntiOn_arccos.antitoneOn hs₁ hs₂ hle) (by positivity)

/-- Piecewise degree-4/degree-5 lower bound for `Real.exp w`. -/
def expLb (w : ℝ) : ℝ :=
  if 0 ≤ w then 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24
  else let s := w / 4; (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120) ^ 4

/-- Unapplied definitional unfolding of `expLb`. -/
theorem expLb_def : expLb = fun w ↦
    if 0 ≤ w then 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24
    else let s := w / 4; (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120) ^ 4 := by rfl

@[simp] theorem expLb_apply (w : ℝ) :
    expLb w =
      if 0 ≤ w then 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24
      else let s := w / 4;
        (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120) ^ 4 := by rfl

/-- Reciprocal Taylor upper bound for `Real.exp w`. -/
def expUb (w : ℝ) : ℝ :=
  if w ≤ 0 then 1 / (1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24)
  else 1 / (1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 - w ^ 5 / 120)

/-- Unapplied definitional unfolding of `expUb`. -/
theorem expUb_def : expUb = fun w ↦
    if w ≤ 0 then 1 / (1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24)
    else 1 / (1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 - w ^ 5 / 120) := by rfl

@[simp] theorem expUb_apply (w : ℝ) :
    expUb w =
      if w ≤ 0 then 1 / (1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24)
      else 1 / (1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 - w ^ 5 / 120) := by rfl

/-- Degree-5 alternating Taylor lower bound for `Real.exp s` on `[-2, 0]`. -/
theorem exp_poly5_neg_bounds {s : ℝ} (hs_lo : -2 ≤ s) (hs_hi : s ≤ 0) :
    0 < 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 ∧
      1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 ≤ Real.exp s := by
  have h1 : ∀ t ≤ 0, 0 ≤ Real.exp t - (1 + t) := fun t _ ↦ by linarith [Real.add_one_le_exp t]
  have h2 : ∀ t ≤ 0, 0 ≤ (1 + t + t ^ 2 / 2) - Real.exp t := fun t ht ↦
    nonneg_of_deriv_nonpos_Iic
      (fun u ↦ (((hasDerivAt_const u 1).add (hasDerivAt_id u)).add (hd_p2 u)).sub
        (Real.hasDerivAt_exp u))
      (by simp) (fun u hu ↦ by linarith [h1 u hu]) ht
  have h3 : ∀ t ≤ 0, 0 ≤ Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6) := fun t ht ↦
    nonneg_of_deriv_nonpos_Iic
      (fun u ↦ (Real.hasDerivAt_exp u).sub
        ((((hasDerivAt_const u 1).add (hasDerivAt_id u)).add (hd_p2 u)).add (hd_p3 u)))
      (by simp) (fun u hu ↦ by linarith [h2 u hu]) ht
  have h4 : ∀ t ≤ 0, 0 ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) - Real.exp t := fun t ht ↦
    nonneg_of_deriv_nonpos_Iic (fun u ↦
      (((((hasDerivAt_const u 1).add (hasDerivAt_id u)).add (hd_p2 u)).add (hd_p3 u)).add
        (hd_p4 u)).sub (Real.hasDerivAt_exp u))
      (by simp) (fun u hu ↦ by linarith [h3 u hu]) ht
  have h5 : ∀ t ≤ 0,
      0 ≤ Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) := fun t ht ↦
    nonneg_of_deriv_nonpos_Iic (fun u ↦ (Real.hasDerivAt_exp u).sub
      ((((((hasDerivAt_const u 1).add (hasDerivAt_id u)).add (hd_p2 u)).add (hd_p3 u)).add
        (hd_p4 u)).add (hd_p5 u)))
      (by simp) (fun u hu ↦ by linarith [h4 u hu]) ht
  have hder5 : ∀ u : ℝ, HasDerivAt
      (fun v : ℝ ↦ 1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 120)
      (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) u := fun u ↦
    ((((((hasDerivAt_const u 1).add (hasDerivAt_id u)).add (hd_p2 u)).add (hd_p3 u)).add
      (hd_p4 u)).add (hd_p5 u)).congr_deriv (by ring)
  have hmono : MonotoneOn (fun u : ℝ ↦ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120)
      (Set.Icc (-2) 0) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u _ ↦ (hder5 u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hder5 u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
        rw [(hder5 u).deriv]; linarith [h4 u (interior_subset hu).2, Real.exp_pos u]
  have hpos_left : (0 : ℝ) <
      1 + (-2) + (-2) ^ 2 / 2 + (-2) ^ 3 / 6 + (-2) ^ 4 / 24 + (-2) ^ 5 / 120 := by norm_num
  exact ⟨lt_of_lt_of_le hpos_left (hmono ⟨le_rfl, by norm_num⟩ ⟨hs_lo, hs_hi⟩ hs_lo),
    by linarith [h5 s hs_hi]⟩

/-- Rigorous lower bound `expLb w ≤ Real.exp w` for `-8 ≤ w`. -/
theorem expLb_le_exp {w : ℝ} (hw : -8 ≤ w) : expLb w ≤ Real.exp w := by
  rw [expLb_apply]; split_ifs with h0
  · have h := Real.sum_le_exp_of_nonneg h0 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    linarith
  · push Not at h0
    obtain ⟨hpos, hle⟩ := exp_poly5_neg_bounds (s := w / 4) (by linarith) (by linarith)
    calc (1 + w / 4 + (w / 4) ^ 2 / 2 + (w / 4) ^ 3 / 6 + (w / 4) ^ 4 / 24 +
            (w / 4) ^ 5 / 120) ^ 4
        ≤ Real.exp (w / 4) ^ 4 := pow_le_pow_left₀ hpos.le hle 4
      _ = Real.exp w := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Rigorous upper bound `Real.exp w ≤ expUb w` for `w ≤ 2`. -/
theorem exp_le_expUb {w : ℝ} (hw : w ≤ 2) : Real.exp w ≤ expUb w := by
  rw [expUb_apply]; split_ifs with h0
  · have hz_nn : 0 ≤ -w := by linarith
    have h := Real.sum_le_exp_of_nonneg hz_nn 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    have hpoly : 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 ≤ Real.exp (-w) := by
      have hid : 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 =
          ((-w) ^ 0 / 1 + (-w) ^ 1 / 1 + (-w) ^ 2 / 2 + (-w) ^ 3 / 6 + (-w) ^ 4 / 24) := by ring
      linarith
    have hpos : 0 < 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 := by
      have : 0 ≤ w ^ 2 / 2 + (-w) * (1 + w ^ 2 / 6) + w ^ 4 / 24 := by positivity
      linarith
    rw [show Real.exp w = 1 / Real.exp (-w) by rw [Real.exp_neg, one_div, inv_inv]]
    exact one_div_le_one_div_of_le hpos hpoly
  · push Not at h0
    obtain ⟨hpos, hle⟩ := exp_poly5_neg_bounds (s := -w) (by linarith) (by linarith)
    have hid : 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 - w ^ 5 / 120 =
        1 + -w + (-w) ^ 2 / 2 + (-w) ^ 3 / 6 + (-w) ^ 4 / 24 + (-w) ^ 5 / 120 := by ring
    rw [hid, show Real.exp w = 1 / Real.exp (-w) by rw [Real.exp_neg, one_div, inv_inv]]
    exact one_div_le_one_div_of_le hpos hle

/-! ### 3. Antitonicity in `x` and Rational Interval-Certificate Engine -/

private lemma hasDerivAt_quad_arg (c u x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 / 3 - (s - c) ^ 2 - 3 * u ^ 2) (-2 * (x - c)) x := by
  have h := (((hasDerivAt_const x (1 / 3 : ℝ)).sub
    (((hasDerivAt_id x).sub (hasDerivAt_const x c)).pow 2)).sub
    (hasDerivAt_const x (3 * u ^ 2)))
  exact h.congr_deriv (by simp)

private lemma ft_val_antitone_x {u : ℝ} :
    AntitoneOn (fun x : ℝ ↦
      Real.exp ((96 / 10) * (1 / 3 - x ^ 2 - 3 * u ^ 2)) +
        Real.exp ((96 / 10) * (1 / 3 - (x - 1) ^ 2 - 3 * u ^ 2)))
      (Set.Icc (1 / 4) (1 / 2)) := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun s : ℝ ↦ Real.exp ((96 / 10) * (1 / 3 - s ^ 2 - 3 * u ^ 2)) +
        Real.exp ((96 / 10) * (1 / 3 - (s - 1) ^ 2 - 3 * u ^ 2)))
      (-(96 / 5) * Real.exp ((96 / 10) * (1 / 3 - x ^ 2 - 3 * u ^ 2)) *
        (x - (1 - x) * Real.exp (-(96 / 10) * (1 - 2 * x)))) x := fun x ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ 1 / 3 - s ^ 2 - 3 * u ^ 2) (-2 * x) x :=
      ((hasDerivAt_quad_arg 0 u x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp)).congr_deriv (by ring)
    have h1 := (Real.hasDerivAt_exp _).comp x (h0.const_mul (96 / 10))
    have h2 := (Real.hasDerivAt_exp _).comp x ((hasDerivAt_quad_arg 1 u x).const_mul (96 / 10))
    refine (h1.add h2).congr_deriv ?_
    rw [show Real.exp ((96 / 10) * (1 / 3 - (x - 1) ^ 2 - 3 * u ^ 2)) =
      Real.exp ((96 / 10) * (1 / 3 - x ^ 2 - 3 * u ^ 2)) *
        Real.exp (-(96 / 10) * (1 - 2 * x)) by rw [← Real.exp_add]; congr 1; ring]
    ring
  exact antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [(hd x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le)
        (basicderivs_lower_num_nonneg (le_rfl : (96 / 10 : ℝ) ≤ 96 / 10) (interior_subset hx))

private lemma ft_der_antitone_x {u x_hi : ℝ} (hx_hi : x_hi ≤ 1 / 2)
    (hsum : x_hi ^ 2 + 3 * u ^ 2 ≤ 7 / 16) :
    AntitoneOn (fun x : ℝ ↦
      (1 / 3 - x ^ 2 - 3 * u ^ 2) * Real.exp ((96 / 10) * (1 / 3 - x ^ 2 - 3 * u ^ 2)) +
        (1 / 3 - (x - 1) ^ 2 - 3 * u ^ 2) *
          Real.exp ((96 / 10) * (1 / 3 - (x - 1) ^ 2 - 3 * u ^ 2)))
      (Set.Icc (1 / 4) x_hi) := by
  have hd_term : ∀ (c x : ℝ), HasDerivAt
      (fun s : ℝ ↦ (1 / 3 - (s - c) ^ 2 - 3 * u ^ 2) *
        Real.exp ((96 / 10) * (1 / 3 - (s - c) ^ 2 - 3 * u ^ 2)))
      (-2 * (x - c) * (1 + (96 / 10) * (1 / 3 - (x - c) ^ 2 - 3 * u ^ 2)) *
        Real.exp ((96 / 10) * (1 / 3 - (x - c) ^ 2 - 3 * u ^ 2))) x := fun c x ↦ by
    have hq := hasDerivAt_quad_arg c u x
    exact (hq.mul ((Real.hasDerivAt_exp _).comp x (hq.const_mul (96 / 10)))).congr_deriv
      (by dsimp only [Function.comp_def]; ring)
  have hd : ∀ x : ℝ, HasDerivAt
      (fun s : ℝ ↦ (1 / 3 - s ^ 2 - 3 * u ^ 2) *
          Real.exp ((96 / 10) * (1 / 3 - s ^ 2 - 3 * u ^ 2)) +
        (1 / 3 - (s - 1) ^ 2 - 3 * u ^ 2) *
          Real.exp ((96 / 10) * (1 / 3 - (s - 1) ^ 2 - 3 * u ^ 2)))
      (-2 * Real.exp ((96 / 10) * (1 / 3 - x ^ 2 - 3 * u ^ 2)) *
        (x * (1 + (96 / 10) * (1 / 3 - x ^ 2 - 3 * u ^ 2)) -
          (1 - x) * (1 + (96 / 10) * (1 / 3 - (x - 1) ^ 2 - 3 * u ^ 2)) *
            Real.exp (-(96 / 10) * (1 - 2 * x)))) x := fun x ↦ by
    have h0 : HasDerivAt
        (fun s : ℝ ↦ (1 / 3 - s ^ 2 - 3 * u ^ 2) *
          Real.exp ((96 / 10) * (1 / 3 - s ^ 2 - 3 * u ^ 2)))
        (-2 * (x - 0) * (1 + (96 / 10) * (1 / 3 - (x - 0) ^ 2 - 3 * u ^ 2)) *
          Real.exp ((96 / 10) * (1 / 3 - (x - 0) ^ 2 - 3 * u ^ 2))) x :=
      (hd_term 0 x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)
    refine (h0.add (hd_term 1 x)).congr_deriv ?_
    rw [sub_zero, show Real.exp ((96 / 10) * (1 / 3 - (x - 1) ^ 2 - 3 * u ^ 2)) =
      Real.exp ((96 / 10) * (1 / 3 - x ^ 2 - 3 * u ^ 2)) *
        Real.exp (-(96 / 10) * (1 - 2 * x)) by rw [← Real.exp_add]; congr 1; ring]
    ring
  exact antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [(hd x).deriv]
      have hx_mem := interior_subset hx
      have hx_le_half : x ≤ 1 / 2 := le_trans hx_mem.2 hx_hi
      have hx_sq_le : x ^ 2 ≤ x_hi ^ 2 := by nlinarith [hx_mem.1, hx_mem.2]
      have hr1_nn : 0 ≤ 1 + (96 / 10) * (1 / 3 - x ^ 2 - 3 * u ^ 2) := by linarith
      have hr2_le : 1 + (96 / 10) * (1 / 3 - (x - 1) ^ 2 - 3 * u ^ 2) ≤
          1 + (96 / 10) * (1 / 3 - x ^ 2 - 3 * u ^ 2) := by nlinarith
      have hnum := basicderivs_lower_num_nonneg (le_rfl : (96 / 10 : ℝ) ≤ 96 / 10)
        ⟨hx_mem.1, hx_le_half⟩
      have hstep1 := mul_le_mul_of_nonneg_left hr2_le
        (show 0 ≤ (1 - x) * Real.exp (-(96 / 10) * (1 - 2 * x)) from
          mul_nonneg (by linarith) (Real.exp_pos _).le)
      have hstep2 := mul_le_mul_of_nonneg_right (by linarith :
        (1 - x) * Real.exp (-(96 / 10) * (1 - 2 * x)) ≤ x) hr1_nn
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le) (by linarith)

/-- Rational lower bound for `e^{9.6/3} tildeFT6 (9.6) p` on box `[x_lo, x_hi] × [u_lo, u_hi]`.
-/
def ftValLb (x_hi u_hi : ℝ) : ℝ :=
  expLb ((96 / 10) * (1 / 3 - x_hi ^ 2 - 3 * u_hi ^ 2)) +
    expLb ((96 / 10) * (1 / 3 - (x_hi - 1) ^ 2 - 3 * u_hi ^ 2))

/-- Unapplied definitional unfolding of `ftValLb`. -/
theorem ftValLb_def : ftValLb = fun x_hi u_hi ↦
    expLb ((96 / 10) * (1 / 3 - x_hi ^ 2 - 3 * u_hi ^ 2)) +
      expLb ((96 / 10) * (1 / 3 - (x_hi - 1) ^ 2 - 3 * u_hi ^ 2)) := by rfl

@[simp] theorem ftValLb_apply (x_hi u_hi : ℝ) :
    ftValLb x_hi u_hi =
      expLb ((96 / 10) * (1 / 3 - x_hi ^ 2 - 3 * u_hi ^ 2)) +
        expLb ((96 / 10) * (1 / 3 - (x_hi - 1) ^ 2 - 3 * u_hi ^ 2)) := by rfl

/-- Rational lower bound for `∂_a (e^{a/3} tildeFT6 a p)` at `a = 96 / 10` on box
`[x_lo, x_hi] × [u_lo, u_hi]`. -/
def ftDerLb (x_hi u_lo u_hi : ℝ) : ℝ :=
  let r1_lo := 1 / 3 - x_hi ^ 2 - 3 * u_hi ^ 2
  let r1_hi := 1 / 3 - x_hi ^ 2 - 3 * u_lo ^ 2
  let r2_lo := 1 / 3 - (x_hi - 1) ^ 2 - 3 * u_hi ^ 2
  let r2_hi := 1 / 3 - (x_hi - 1) ^ 2 - 3 * u_lo ^ 2
  (if 0 ≤ r1_lo then r1_lo * expLb ((96 / 10) * r1_lo) else r1_lo * expUb ((96 / 10) * r1_hi)) +
    (if 0 ≤ r2_lo then r2_lo * expLb ((96 / 10) * r2_lo) else r2_lo * expUb ((96 / 10) * r2_hi))

/-- Unapplied definitional unfolding of `ftDerLb`. -/
theorem ftDerLb_def : ftDerLb = fun x_hi u_lo u_hi ↦
    let r1_lo := 1 / 3 - x_hi ^ 2 - 3 * u_hi ^ 2
    let r1_hi := 1 / 3 - x_hi ^ 2 - 3 * u_lo ^ 2
    let r2_lo := 1 / 3 - (x_hi - 1) ^ 2 - 3 * u_hi ^ 2
    let r2_hi := 1 / 3 - (x_hi - 1) ^ 2 - 3 * u_lo ^ 2
    (if 0 ≤ r1_lo then r1_lo * expLb ((96 / 10) * r1_lo)
      else r1_lo * expUb ((96 / 10) * r1_hi)) +
      (if 0 ≤ r2_lo then r2_lo * expLb ((96 / 10) * r2_lo)
      else r2_lo * expUb ((96 / 10) * r2_hi)) := by rfl

@[simp] theorem ftDerLb_apply (x_hi u_lo u_hi : ℝ) :
    ftDerLb x_hi u_lo u_hi =
      let r1_lo := 1 / 3 - x_hi ^ 2 - 3 * u_hi ^ 2
      let r1_hi := 1 / 3 - x_hi ^ 2 - 3 * u_lo ^ 2
      let r2_lo := 1 / 3 - (x_hi - 1) ^ 2 - 3 * u_hi ^ 2
      let r2_hi := 1 / 3 - (x_hi - 1) ^ 2 - 3 * u_lo ^ 2
      (if 0 ≤ r1_lo then r1_lo * expLb ((96 / 10) * r1_lo)
        else r1_lo * expUb ((96 / 10) * r1_hi)) +
        (if 0 ≤ r2_lo then r2_lo * expLb ((96 / 10) * r2_lo)
        else r2_lo * expUb ((96 / 10) * r2_hi)) := by rfl

private lemma mul_exp_box_lb {r r_lo r_hi : ℝ} (hlo : r_lo ≤ r) (hhi : r ≤ r_hi)
    (hw_lo : -8 ≤ (96 / 10) * r_lo) (hw_hi : (96 / 10) * r_hi ≤ 2) :
    (if 0 ≤ r_lo then r_lo * expLb ((96 / 10) * r_lo) else r_lo * expUb ((96 / 10) * r_hi)) ≤
      r * Real.exp ((96 / 10) * r) := by
  split_ifs with h0
  · exact le_trans (mul_le_mul_of_nonneg_left
        (le_trans (expLb_le_exp hw_lo) (Real.exp_le_exp.mpr (by linarith))) h0)
      (mul_le_mul_of_nonneg_right hlo (Real.exp_pos _).le)
  · push Not at h0
    have hexp_ub : Real.exp ((96 / 10) * r) ≤ expUb ((96 / 10) * r_hi) :=
      le_trans (Real.exp_le_exp.mpr (by linarith)) (exp_le_expUb hw_hi)
    rcases le_or_gt 0 r with hr_nn | hr_neg
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h0.le (le_trans (Real.exp_pos _).le hexp_ub))
        (mul_nonneg hr_nn (Real.exp_pos _).le)
    · exact le_trans (mul_le_mul_of_nonpos_left hexp_ub h0.le)
        (mul_le_mul_of_nonneg_right hlo (Real.exp_pos _).le)

/-- Rigorous box lower bounds on both value and `a`-derivative of `e^{a/3} tildeFT6 a p` at
`a = 96 / 10`. -/
theorem ft_box_bounds {x x_lo x_hi u u_lo u_hi : ℝ}
    (hx_sub : x_lo ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) (hx_hi_le : x_hi ≤ 1 / 2)
    (hx : x ∈ Set.Icc x_lo x_hi) (hu_lo_ge : 1 / 6 ≤ u_lo) (hu_hi_le : u_hi ≤ 3 / 10)
    (hu : u ∈ Set.Icc u_lo u_hi) (hsum : x_hi ^ 2 + 3 * u_hi ^ 2 ≤ 7 / 16) :
    ftValLb x_hi u_hi ≤
        Real.exp ((96 / 10) * (1 / 3 - x ^ 2 - 3 * u ^ 2)) +
          Real.exp ((96 / 10) * (1 / 3 - (x - 1) ^ 2 - 3 * u ^ 2)) ∧
      ftDerLb x_hi u_lo u_hi ≤
        (1 / 3 - x ^ 2 - 3 * u ^ 2) * Real.exp ((96 / 10) * (1 / 3 - x ^ 2 - 3 * u ^ 2)) +
          (1 / 3 - (x - 1) ^ 2 - 3 * u ^ 2) *
            Real.exp ((96 / 10) * (1 / 3 - (x - 1) ^ 2 - 3 * u ^ 2)) := by
  have hx_quarter : 1 / 4 ≤ x := le_trans hx_sub.1 hx.1
  have hx_hi_quarter : 1 / 4 ≤ x_hi := le_trans hx_quarter hx.2
  have hu_hi_nn : 0 ≤ u_hi := le_trans (by linarith) (le_trans hu.1 hu.2)
  have hu_sq_lo : u_lo ^ 2 ≤ u ^ 2 := by nlinarith [hu.1]
  have hu_sq_hi : u ^ 2 ≤ u_hi ^ 2 := by nlinarith [hu.1, hu.2]
  have hulo_sq : 1 / 36 ≤ u_lo ^ 2 := by nlinarith
  have huhi_sq : u_hi ^ 2 ≤ 9 / 100 := by nlinarith
  have hxhi_sq : 1 / 16 ≤ x_hi ^ 2 ∧ x_hi ^ 2 ≤ 1 / 4 := ⟨by nlinarith, by nlinarith⟩
  have hxhi1_sq : 1 / 4 ≤ (x_hi - 1) ^ 2 ∧ (x_hi - 1) ^ 2 ≤ 9 / 16 := ⟨by nlinarith, by nlinarith⟩
  refine ⟨?_, ?_⟩
  · have h1 := ft_val_antitone_x (u := u) ⟨hx_quarter, le_trans hx.2 hx_hi_le⟩
      ⟨hx_hi_quarter, hx_hi_le⟩ hx.2
    have h2 := add_le_add
      (Real.exp_le_exp.mpr (show (96 / 10) * (1 / 3 - x_hi ^ 2 - 3 * u_hi ^ 2) ≤
        (96 / 10) * (1 / 3 - x_hi ^ 2 - 3 * u ^ 2) by linarith))
      (Real.exp_le_exp.mpr (show (96 / 10) * (1 / 3 - (x_hi - 1) ^ 2 - 3 * u_hi ^ 2) ≤
        (96 / 10) * (1 / 3 - (x_hi - 1) ^ 2 - 3 * u ^ 2) by linarith))
    rw [ftValLb_apply]
    exact le_trans (add_le_add (expLb_le_exp (by linarith)) (expLb_le_exp (by linarith)))
      (le_trans h2 h1)
  · have h1 := ft_der_antitone_x hx_hi_le (by linarith : x_hi ^ 2 + 3 * u ^ 2 ≤ 7 / 16)
      ⟨hx_quarter, hx.2⟩ ⟨hx_hi_quarter, le_rfl⟩ hx.2
    rw [ftDerLb_apply]
    exact le_trans (add_le_add
      (mul_exp_box_lb (by linarith) (by linarith) (by linarith) (by linarith))
      (mul_exp_box_lb (by linarith) (by linarith) (by linarith) (by linarith))) h1

/-- Chained partition predicate over an ordered list of grid breakpoints. -/
@[expose] def coverList (R : ℝ → ℝ → Prop) : ℝ → List ℝ → Prop
  | _, [] => True
  | a, b :: rest => R a b ∧ coverList R b rest

/-- Definitional equation for `coverList` on an empty breakpoint tail. -/
@[simp] theorem coverList_nil (R : ℝ → ℝ → Prop) (a : ℝ) : coverList R a [] = True := rfl

/-- Definitional equation for `coverList` on a nonempty breakpoint tail. -/
@[simp] theorem coverList_cons (R : ℝ → ℝ → Prop) (a b : ℝ) (rest : List ℝ) :
    coverList R a (b :: rest) = (R a b ∧ coverList R b rest) := rfl

/-- Reduction of an interval goal `z ∈ [q₀, β] → P` to pairwise adjacent breakpoint steps. -/
theorem cover_steps {z : ℝ} {P : Prop} :
    ∀ (q₀ q₁ : ℝ) (rest : List ℝ) (β : ℝ),
      (q₁ :: rest).getLast (List.cons_ne_nil _ _) = β →
      coverList (fun a b ↦ z ∈ Set.Icc a b → P) q₀ (q₁ :: rest) → z ∈ Set.Icc q₀ β → P
  | _, q₁, [], _, hlast, ⟨hstep, _⟩, hz => by
    simp only [List.getLast_singleton] at hlast; exact hstep ⟨hz.1, hlast ▸ hz.2⟩
  | _, q₁, q₂ :: tail, β, hlast, ⟨hstep, hrest⟩, hz => by
    by_cases hle : z ≤ q₁
    · exact hstep ⟨hz.1, hle⟩
    · push Not at hle
      exact cover_steps q₁ q₂ tail β
        (by simpa only [List.getLast_cons_cons] using hlast) hrest ⟨hle.le, hz.2⟩

end

end Papers.arxiv_2307_15822
