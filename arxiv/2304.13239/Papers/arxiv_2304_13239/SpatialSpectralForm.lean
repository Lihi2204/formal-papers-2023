module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.AddCircle.Basic
public import PaperLib.Analysis.Sobolev.AddCircle.Algebra

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Fourier Embedding and Spatial-Spectral Quadratic Variation on `AddCircle 1`

This module extracts the Fourier sequence embedding and spatial-spectral quadratic variation
identities for Rimerman and Strawn, *Numerical Approximation of Andrews Plots with Optimal
Spatial-Spectral Smoothing* (`arXiv:2304.13239`, `numericalAndrews.tex`), using standard Lean
axioms:

1. **`fourierSeqCLM`**: the `ℝ`-linear isometric embedding `AddCircle.Sobolev 1 0 →ₗᵢ[ℝ] ℓ²(ℤ; ℂ)`
   mapping a real periodic `L²` function to its complex Fourier coefficients `(u.coeff k)_{k ∈ ℤ}`
   (`inner_fourierSeqCLM`, `summable_lp_norm_sq_z`).
2. **`spatialSpectralQuadForm`**: the spatial-spectral quadratic variation functional
   `(α / (4π²)) ‖Df‖_{L²}² + ∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖²` on `AddCircle.Sobolev 1 1`,
   positivity, the spatial-integral identity `tsum_fourierDiff_sq_eq_integral` against
   `2 * ∫ t in 0..1, (1 - cos (2π t)) f(t)² dt`, and `spatialSpectralQuadForm_eq_h1Energy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13239

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace Real

local instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

section SpatialSpectralForm

/-- Real-linear isometric embedding `AddCircle.Sobolev 1 0 →ₗᵢ[ℝ] ℓ²(ℤ; ℂ)` sending `u` to its
complex Fourier sequence `(u.coeff k)_{k ∈ ℤ}`. -/
def fourierSeqCLM : AddCircle.Sobolev 1 0 →ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun u :=
    ⟨u.coeff, by
      change Memℓp u.coeff 2
      rw [memℓp_gen_iff (by norm_num)]
      have h := AddCircle.Sobolev.hasSum_norm_sq u
      simp only [AddCircle.Sobolev.derivWeightSq_zero_order, mul_one, one_mul] at h
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h.summable⟩
  map_add' u v := by ext k; exact AddCircle.Sobolev.coeff_add u v k
  map_smul' r u := by ext k; exact AddCircle.Sobolev.coeff_smul r u k
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    have h1 := AddCircle.Sobolev.norm_sq_eq_tsum u
    simp only [AddCircle.Sobolev.derivWeightSq_zero_order, mul_one, one_mul] at h1
    rw [lp.norm_eq_tsum_rpow (by norm_num)]
    have hsq : ∀ t : ℝ, 0 ≤ t → (t ^ ((1 : ℝ) / (2 : ℝ≥0∞).toReal)) ^ 2 = t := fun t ht ↦ by
      simp only [ENNReal.toReal_ofNat]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
    change ((∑' k : ℤ, ‖u.coeff k‖ ^ (2 : ℝ≥0∞).toReal) ^
        ((1 : ℝ) / (2 : ℝ≥0∞).toReal)) ^ 2 = _
    rw [hsq _ (tsum_nonneg fun _ ↦ by positivity)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h1.symm

@[simp]
theorem fourierSeqCLM_apply (u : AddCircle.Sobolev 1 0) (k : ℤ) :
    fourierSeqCLM u k = u.coeff k := by
  unfold fourierSeqCLM; rfl

theorem fourierSeqCLM_neg (u : AddCircle.Sobolev 1 0) (k : ℤ) :
    fourierSeqCLM u (-k) = star (fourierSeqCLM u k) :=
  u.coeff_neg_index k

theorem inner_fourierSeqCLM_im (u v : AddCircle.Sobolev 1 0) :
    (⟪fourierSeqCLM u, fourierSeqCLM v⟫_ℂ).im = 0 := by
  have hconj :
      star ⟪fourierSeqCLM u, fourierSeqCLM v⟫_ℂ = ⟪fourierSeqCLM u, fourierSeqCLM v⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    change Complex.conjCLE (∑' k : ℤ, ⟪fourierSeqCLM u k, fourierSeqCLM v k⟫_ℂ) = _
    rw [Complex.conjCLE.map_tsum]
    have hcongr :
        (∑' k : ℤ, Complex.conjCLE ⟪fourierSeqCLM u k, fourierSeqCLM v k⟫_ℂ) =
          ∑' k : ℤ, ⟪fourierSeqCLM u (-k), fourierSeqCLM v (-k)⟫_ℂ := by
      refine tsum_congr fun k ↦ ?_
      simp only [fourierSeqCLM_apply, Complex.conjCLE_apply, RCLike.inner_apply, map_mul,
        Complex.conj_conj, u.coeff_neg_index, v.coeff_neg_index, RCLike.star_def]
    exact hcongr.trans ((Equiv.neg ℤ).tsum_eq fun k ↦ ⟪fourierSeqCLM u k, fourierSeqCLM v k⟫_ℂ)
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

theorem inner_fourierSeqCLM_re (u v : AddCircle.Sobolev 1 0) :
    (⟪fourierSeqCLM u, fourierSeqCLM v⟫_ℂ).re = ⟪u, v⟫_ℝ := by
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner (fourierSeqCLM u) (fourierSeqCLM v)),
    AddCircle.Sobolev.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [AddCircle.Sobolev.derivWeightSq_zero_order, mul_one, one_mul, fourierSeqCLM_apply,
    RCLike.inner_apply]
  have hstar := Complex.conj_re (v.coeff k * (starRingEnd ℂ) (u.coeff k))
  rw [map_mul, Complex.conj_conj, mul_comm] at hstar
  simpa only [RCLike.star_def] using hstar.symm

theorem inner_fourierSeqCLM (u v : AddCircle.Sobolev 1 0) :
    ⟪fourierSeqCLM u, fourierSeqCLM v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) :=
  Complex.ext (inner_fourierSeqCLM_re u v) (inner_fourierSeqCLM_im u v)

/-- The spatial-spectral quadratic variation functional
`(α / (4π²)) ‖Df‖_{L²}² + ∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖²` on `H^1(AddCircle 1)`. -/
def spatialSpectralQuadForm (α : ℝ) (f : AddCircle.Sobolev 1 1) : ℝ :=
  (α / (4 * Real.pi ^ 2)) *
      ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 f)‖ ^ 2 +
    ∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖ ^ 2

/-- Definitional expansion of `spatialSpectralQuadForm`. -/
theorem spatialSpectralQuadForm_def (α : ℝ) (f : AddCircle.Sobolev 1 1) :
    spatialSpectralQuadForm α f =
      (α / (4 * Real.pi ^ 2)) *
          ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 f)‖ ^ 2 +
        ∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖ ^ 2 := by
  unfold spatialSpectralQuadForm; rfl

theorem summable_lp_norm_sq_z (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    Summable (fun k : ℤ ↦ ‖ψ k‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff (by norm_num)).mp ψ.2

theorem summable_lp_diff_sq (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    Summable (fun k : ℤ ↦ ‖ψ (k + 1) - ψ k‖ ^ 2) := by
  have h0 := summable_lp_norm_sq_z ψ
  have h1 : Summable (fun k : ℤ ↦ ‖ψ (k + 1)‖ ^ 2) := (Equiv.addRight (1 : ℤ)).summable_iff.mpr h0
  refine ((h1.add h0).mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hsq : ‖ψ (k + 1) - ψ k‖ ^ 2 ≤ (‖ψ (k + 1)‖ + ‖ψ k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  nlinarith [sq_nonneg (‖ψ (k + 1)‖ - ‖ψ k‖)]

theorem summable_fourierDiff_sq {m : ℕ} (f : AddCircle.Sobolev 1 m) :
    Summable (fun k : ℤ ↦ ‖f.coeff (k + 1) - f.coeff k‖ ^ 2) := by
  simpa only [fourierSeqCLM_apply, AddCircle.Sobolev.coeff_inclusion] using
    summable_lp_diff_sq (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le m) f))

theorem spatialSpectralQuadForm_nonneg {α : ℝ} (hα : 0 ≤ α) (f : AddCircle.Sobolev 1 1) :
    0 ≤ spatialSpectralQuadForm α f := by
  rw [spatialSpectralQuadForm_def]
  exact add_nonneg (mul_nonneg (div_nonneg hα (by positivity)) (sq_nonneg _))
    (tsum_nonneg fun _ ↦ sq_nonneg _)

theorem spatialSpectralQuadForm_pos {α : ℝ} (hα : 0 < α) {f : AddCircle.Sobolev 1 1}
    (hf : f ≠ 0) : 0 < spatialSpectralQuadForm α f := by
  refine lt_of_le_of_ne (spatialSpectralQuadForm_nonneg hα.le f) (fun h0 ↦ hf ?_)
  rw [spatialSpectralQuadForm_def] at h0
  have hsum_nn : 0 ≤ ∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  have ht1 : (α / (4 * Real.pi ^ 2)) *
      ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 f)‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (by positivity)
  have ht2 : ∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖ ^ 2 = 0 := by linarith
  have hdiff : ∀ k : ℤ, f.coeff (k + 1) = f.coeff k := fun k ↦ by
    have hzk : ‖f.coeff (k + 1) - f.coeff k‖ ^ 2 = 0 :=
      le_antisymm (ht2 ▸ (summable_fourierDiff_sq f).le_tsum k fun _ _ ↦ sq_nonneg _)
        (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzk))
  have hconst : ∀ k : ℤ, f.coeff k = f.coeff 0 := fun k ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (hdiff n).trans ih
    | pred n ih =>
      have h := hdiff (-(n : ℤ) - 1)
      rw [sub_add_cancel] at h
      exact h.symm.trans ih
  have hcoeff_ne : ∃ k : ℤ, f.coeff k ≠ 0 := by
    by_contra! hzero; exact hf (AddCircle.Sobolev.ext_coeff hzero)
  obtain ⟨k, hk⟩ := hcoeff_ne
  have hc0 : f.coeff 0 ≠ 0 := fun h ↦ hk ((hconst k).trans h)
  have h1 : f.coeff 1 = 0 := by
    have hpi : 0 < α / (4 * Real.pi ^ 2) := div_pos hα (by positivity)
    have hnorm : AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 f) = 0 := by
      have hsq : ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 f)‖ ^ 2 = 0 :=
        (mul_eq_zero.mp ht1).resolve_left hpi.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hderiv0 : AddCircle.Sobolev.derivCLM 1 f = 0 := by
      rw [AddCircle.Sobolev.toLp_zero] at hnorm
      exact (AddCircle.Sobolev.equivLpZero 1).injective (by simpa using hnorm)
    have hc1 := congrArg (fun u : AddCircle.Sobolev 1 0 ↦ u.coeff 1) hderiv0
    rw [AddCircle.Sobolev.coeff_derivCLM, AddCircle.Sobolev.coeff_zero] at hc1
    have hne : (2 * Real.pi * Complex.I * (1 : ℤ) / (1 : ℝ) : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact (mul_eq_zero.mp hc1).resolve_left hne
  exact absurd ((hconst 1).symm.trans h1) hc0

theorem summable_laplacian_z (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    Summable (fun k : ℤ ↦ star (ψ k) * (-ψ (k + 1) + 2 * ψ k - ψ (k - 1))) := by
  have h0 := summable_lp_norm_sq_z ψ
  have h1 : Summable (fun k : ℤ ↦ ‖ψ (k + 1)‖ ^ 2) := (Equiv.addRight (1 : ℤ)).summable_iff.mpr h0
  have hm1 : Summable (fun k : ℤ ↦ ‖ψ (k - 1)‖ ^ 2) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr h0
  refine Summable.of_norm (((h1.add (h0.mul_left 4)).add hm1).of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦ ?_)
  rw [norm_mul, norm_star]
  have hle : ‖-ψ (k + 1) + 2 * ψ k - ψ (k - 1)‖ ≤ ‖ψ (k + 1)‖ + 2 * ‖ψ k‖ + ‖ψ (k - 1)‖ := by
    calc ‖-ψ (k + 1) + 2 * ψ k - ψ (k - 1)‖
        ≤ ‖-ψ (k + 1) + 2 * ψ k‖ + ‖ψ (k - 1)‖ := norm_sub_le _ _
      _ ≤ ‖-ψ (k + 1)‖ + ‖2 * ψ k‖ + ‖ψ (k - 1)‖ := by gcongr; exact norm_add_le _ _
      _ = ‖ψ (k + 1)‖ + 2 * ‖ψ k‖ + ‖ψ (k - 1)‖ := by simp [norm_neg]
  refine (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans ?_
  nlinarith [sq_nonneg (‖ψ (k + 1)‖ - ‖ψ k‖), sq_nonneg (‖ψ (k - 1)‖ - ‖ψ k‖)]

theorem tsum_lp_diff_sq_eq (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ((∑' k : ℤ, ‖ψ (k + 1) - ψ k‖ ^ 2 : ℝ) : ℂ) =
      ∑' k : ℤ, star (ψ k) * (-ψ (k + 1) + 2 * ψ k - ψ (k - 1)) := by
  have h0 := summable_lp_norm_sq_z ψ
  have h1 : Summable (fun k : ℤ ↦ ‖ψ (k + 1)‖ ^ 2) := (Equiv.addRight (1 : ℤ)).summable_iff.mpr h0
  have hm1 : Summable (fun k : ℤ ↦ ‖ψ (k - 1)‖ ^ 2) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr h0
  have ha : Summable (fun k : ℤ ↦ star (ψ (k + 1)) * (ψ (k + 1) - ψ k)) := by
    refine Summable.of_norm (((h1.add h0).mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity)
      fun k ↦ ?_)
    rw [norm_mul, norm_star]
    have hle : ‖ψ (k + 1) - ψ k‖ ≤ ‖ψ (k + 1)‖ + ‖ψ k‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (ψ (k + 1)), norm_nonneg (ψ k),
      sq_nonneg (‖ψ (k + 1)‖ - ‖ψ k‖)]
  have hb : Summable (fun k : ℤ ↦ star (ψ k) * (ψ k - ψ (k + 1))) := by
    refine Summable.of_norm (((h1.add h0).mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity)
      fun k ↦ ?_)
    rw [norm_mul, norm_star]
    have hle : ‖ψ k - ψ (k + 1)‖ ≤ ‖ψ k‖ + ‖ψ (k + 1)‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (ψ k), norm_nonneg (ψ (k + 1)),
      sq_nonneg (‖ψ k‖ - ‖ψ (k + 1)‖)]
  have ha_shift :
      (∑' k : ℤ, star (ψ (k + 1)) * (ψ (k + 1) - ψ k)) =
        ∑' k : ℤ, star (ψ k) * (ψ k - ψ (k - 1)) := by
    have h := (Equiv.subRight (1 : ℤ)).tsum_eq
      (fun k : ℤ ↦ star (ψ (k + 1)) * (ψ (k + 1) - ψ k))
    exact h.symm.trans (tsum_congr fun k ↦ by simp [Equiv.subRight_apply])
  have ha' : Summable (fun k : ℤ ↦ star (ψ k) * (ψ k - ψ (k - 1))) := by
    refine Summable.of_norm (((h0.add hm1).mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity)
      fun k ↦ ?_)
    rw [norm_mul, norm_star]
    have hle : ‖ψ k - ψ (k - 1)‖ ≤ ‖ψ k‖ + ‖ψ (k - 1)‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (ψ k), norm_nonneg (ψ (k - 1)),
      sq_nonneg (‖ψ k‖ - ‖ψ (k - 1)‖)]
  have hsplit :
      (∑' k : ℤ, ((‖ψ (k + 1) - ψ k‖ ^ 2 : ℝ) : ℂ)) =
        (∑' k : ℤ, star (ψ (k + 1)) * (ψ (k + 1) - ψ k)) +
          ∑' k : ℤ, star (ψ k) * (ψ k - ψ (k + 1)) := by
    rw [← ha.tsum_add hb]
    refine tsum_congr fun k ↦ ?_
    have hsq : ((‖ψ (k + 1) - ψ k‖ ^ 2 : ℝ) : ℂ) =
        star (ψ (k + 1) - ψ k) * (ψ (k + 1) - ψ k) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hsq, star_sub]
    ring
  rw [Complex.ofReal_tsum, hsplit, ha_shift, ← ha'.tsum_add hb]
  refine tsum_congr fun k ↦ ?_; ring

private lemma fourierDiff_sq_eq_inner_mul (f : AddCircle.Sobolev 1 1) :
    ∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖ ^ 2 =
      2 * ⟪AddCircle.Sobolev.inclusion (Nat.zero_le 1)
          (AddCircle.Sobolev.mulCLM 1 le_rfl
            (AddCircle.Sobolev.constCLM 1 1 1 - AddCircle.Sobolev.cosMode 1 1 1) f),
        AddCircle.Sobolev.inclusion (Nat.zero_le 1) f⟫_ℝ := by
  let w : AddCircle.Sobolev 1 1 :=
    AddCircle.Sobolev.constCLM 1 1 1 - AddCircle.Sobolev.cosMode 1 1 1
  let wf : AddCircle.Sobolev 1 1 := AddCircle.Sobolev.mulCLM 1 le_rfl w f
  have hwf_coeff : ∀ k : ℤ,
      2 * wf.coeff k = -f.coeff (k - 1) + 2 * f.coeff k - f.coeff (k + 1) := fun k ↦ by
    have hm := AddCircle.Sobolev.coeff_mulCLM 1 le_rfl w f k
    have hsupp : ∀ j : ℤ,
        j ∉ ({k - 1, k, k + 1} : Finset ℤ) → w.coeff (k - j) * f.coeff j = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hwj : w.coeff (k - j) = 0 := by
        simp only [w, AddCircle.Sobolev.coeff_sub, AddCircle.Sobolev.coeff_constCLM,
          AddCircle.Sobolev.coeff_cosMode]
        have h0 : k - j ≠ 0 := by omega
        have h1 : k - j ≠ (1 : ℤ) := by omega
        have hm1 : k - j ≠ (-1 : ℤ) := by omega
        simp [h0, h1, hm1]
      rw [hwj, zero_mul]
    rw [show wf.coeff k = ∑' j : ℤ, w.coeff (k - j) * f.coeff j from hm, tsum_eq_sum hsupp]
    have h12 : k - 1 ≠ k := by omega
    have h13 : k - 1 ≠ k + 1 := by omega
    have h23 : k ≠ k + 1 := by omega
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    have hw1 : w.coeff (k - (k - 1)) = -(1 / 2 : ℂ) := by
      simp [w, AddCircle.Sobolev.coeff_sub, AddCircle.Sobolev.coeff_constCLM,
        AddCircle.Sobolev.coeff_cosMode]
    have hw0 : w.coeff (k - k) = 1 := by
      simp [w, AddCircle.Sobolev.coeff_sub, AddCircle.Sobolev.coeff_constCLM,
        AddCircle.Sobolev.coeff_cosMode]
    have hwm1 : w.coeff (k - (k + 1)) = -(1 / 2 : ℂ) := by
      simp only [w, AddCircle.Sobolev.coeff_sub, AddCircle.Sobolev.coeff_constCLM,
        AddCircle.Sobolev.coeff_cosMode, sub_add_cancel_left]
      norm_num
    rw [hw1, hw0, hwm1]
    ring
  have hinner :
      2 * ⟪AddCircle.Sobolev.inclusion (Nat.zero_le 1) wf,
          AddCircle.Sobolev.inclusion (Nat.zero_le 1) f⟫_ℝ =
        ∑' k : ℤ,
          ((-f.coeff (k - 1) + 2 * f.coeff k - f.coeff (k + 1)) * star (f.coeff k)).re := by
    rw [AddCircle.Sobolev.inner_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [AddCircle.Sobolev.derivWeightSq_zero_order, mul_one, one_mul,
      AddCircle.Sobolev.coeff_inclusion]
    rw [← Complex.re_ofReal_mul (2 : ℝ), Complex.ofReal_ofNat, ← mul_assoc, hwf_coeff k]
  rw [hinner]
  let ψ := fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)
  have htsum := congrArg Complex.re (tsum_lp_diff_sq_eq ψ)
  rw [Complex.ofReal_re, Complex.re_tsum (summable_laplacian_z ψ)] at htsum
  simp only [ψ, fourierSeqCLM_apply, AddCircle.Sobolev.coeff_inclusion] at htsum
  refine htsum.trans (tsum_congr fun k ↦ ?_)
  congr 1; ring

theorem tsum_fourierDiff_sq_eq_addCircle_continuous_integral (f : AddCircle.Sobolev 1 1) :
    ∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖ ^ 2 =
      2 * ∫ s : AddCircle 1,
        AddCircle.Sobolev.toContinuousMap 1 le_rfl
            (AddCircle.Sobolev.constCLM 1 1 1 - AddCircle.Sobolev.cosMode 1 1 1) s *
          (AddCircle.Sobolev.toContinuousMap 1 le_rfl f s) ^ 2 := by
  let w : AddCircle.Sobolev 1 1 :=
    AddCircle.Sobolev.constCLM 1 1 1 - AddCircle.Sobolev.cosMode 1 1 1
  let wf : AddCircle.Sobolev 1 1 := AddCircle.Sobolev.mulCLM 1 le_rfl w f
  rw [fourierDiff_sq_eq_inner_mul f]
  congr 1
  rw [← (AddCircle.Sobolev.equivLpZero 1).inner_map_map]
  simp only [← AddCircle.Sobolev.toLp_zero 1,
    AddCircle.Sobolev.toLp_inclusion 1 (Nat.zero_le 1)]
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  have hwf := AddCircle.Sobolev.ae_toLp_eq_toContinuousMap 1 le_rfl wf
  have hf := AddCircle.Sobolev.ae_toLp_eq_toContinuousMap 1 le_rfl f
  filter_upwards [hwf, hf] with s hws hfs
  rw [RCLike.inner_apply, conj_trivial, mul_comm, hws, hfs,
    AddCircle.Sobolev.toContinuousMap_mulCLM_apply 1 le_rfl, sq]
  ring

theorem tsum_fourierDiff_sq_eq_addCircle_integral (f : AddCircle.Sobolev 1 1) :
    ∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖ ^ 2 =
      2 * ∫ s : AddCircle 1,
        AddCircle.Sobolev.toContinuousMap 1 le_rfl
            (AddCircle.Sobolev.constCLM 1 1 1 - AddCircle.Sobolev.cosMode 1 1 1) s *
          (AddCircle.Sobolev.toLp 1 1 f s) ^ 2 := by
  rw [tsum_fourierDiff_sq_eq_addCircle_continuous_integral f]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [AddCircle.Sobolev.ae_toLp_eq_toContinuousMap 1 le_rfl f] with s hs
  rw [hs]

theorem tsum_fourierDiff_sq_eq_integral (f : AddCircle.Sobolev 1 1) :
    ∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖ ^ 2 =
      2 * ∫ t in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * t)) *
        (AddCircle.Sobolev.toContinuousMap 1 le_rfl f (t : AddCircle (1 : ℝ))) ^ 2 := by
  rw [tsum_fourierDiff_sq_eq_addCircle_continuous_integral f]
  congr 1
  have hint := AddCircle.intervalIntegral_preimage (1 : ℝ) (0 : ℝ)
    (fun s : AddCircle (1 : ℝ) ↦
      AddCircle.Sobolev.toContinuousMap 1 le_rfl
          (AddCircle.Sobolev.constCLM 1 1 1 - AddCircle.Sobolev.cosMode 1 1 1) s *
        (AddCircle.Sobolev.toContinuousMap 1 le_rfl f s) ^ 2)
  rw [zero_add] at hint
  rw [← hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [map_sub, ContinuousMap.sub_apply, AddCircle.Sobolev.toContinuousMap_constCLM_apply,
    AddCircle.Sobolev.toContinuousMap_cosMode_apply, Nat.cast_one, mul_one, div_one]

theorem integral_eq_tsum_fourierDiff_sq (f : AddCircle.Sobolev 1 1) :
    2 * ∫ t in (0 : ℝ)..1, (1 - Real.cos (2 * Real.pi * t)) *
        (AddCircle.Sobolev.toContinuousMap 1 le_rfl f (t : AddCircle (1 : ℝ))) ^ 2 =
      ∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖ ^ 2 :=
  (tsum_fourierDiff_sq_eq_integral f).symm

theorem spatialSpectralQuadForm_eq_h1Energy (α : ℝ) (f : AddCircle.Sobolev 1 1) :
    spatialSpectralQuadForm α f =
      ∑' k : ℤ, α * (k : ℝ) ^ 2 * ‖f.coeff k‖ ^ 2 +
        ∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖ ^ 2 := by
  rw [spatialSpectralQuadForm_def]
  congr 1
  have htoLp : ‖AddCircle.Sobolev.toLp 1 0 (AddCircle.Sobolev.derivCLM 1 f)‖ =
      ‖AddCircle.Sobolev.derivCLM 1 f‖ := by
    rw [AddCircle.Sobolev.toLp_zero, (AddCircle.Sobolev.equivLpZero 1).norm_map]
  rw [htoLp, AddCircle.Sobolev.norm_sq_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  simp only [AddCircle.Sobolev.derivWeightSq_zero_order, mul_one, one_mul,
    AddCircle.Sobolev.coeff_derivCLM, Complex.ofReal_one, div_one]
  have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_sq :
      ‖2 * (Real.pi : ℂ) * Complex.I * (k : ℤ)‖ ^ 2 = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
    rw [norm_mul, norm_mul, h2pi, Complex.norm_I, mul_one, Complex.norm_intCast, mul_pow,
      sq_abs]
    ring
  rw [norm_mul, mul_pow, hnorm_sq]
  have hpi0 : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hpi0]

end SpatialSpectralForm

end Papers.arxiv_2304_13239
