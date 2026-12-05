module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arne Bouillon, Giovanni Samaey, and Karl Meerbergen, "On Generalized Preconditioners for
Time-Parallel Parabolic Optimal Control", arXiv:2302.06406, https://arxiv.org/abs/2302.06406
(published in SIAM J. Sci. Comput., 2024, https://doi.org/10.1137/23m1553194). Original paper
copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_06406/README.md. -/

public import Papers.arxiv_2302_06406.SemiDiskApproximation

/-!
# Explicit Forward Exterior Conformal Map of the Right Half-Disk

This module formalizes the five-stage forward exterior Riemann mapping
`semiDiskExteriorMap : ℂ \ rightHalfDisk → {ζ : ℂ | 1 < ‖ζ‖}` of the right half-disk
`rightHalfDisk = {z ∈ ℂ | 1/2 ≤ z.re ∧ ‖z - 1/2‖ ≤ 1/2}`, proving holomorphy on `rightHalfDiskᶜ`,
two-sided inverse identities with `semiDiskExteriorInv`, conformal bijectivity in both directions,
evaluation `semiDiskExteriorMap 0 = -2` at the pole `z = 0`, and positive normalization
`w'(∞) = (3 * √3) / 2` at infinity.

## Main declarations

- **Five-step forward conformal map**: `semiDiskFwdW1`, `semiDiskFwdW2`, `semiDiskFwdW3`,
  `semiDiskFwdW4`, `semiDiskExteriorMap`.
- **Holomorphy, inverse laws, and bijectivity**: `differentiableOn_semiDiskExteriorMap`,
  `mapsTo_semiDiskExteriorMap_compl_rightHalfDisk`, `semiDiskExteriorMap_leftInv`,
  `semiDiskExteriorMap_rightInv`, `semiDiskExteriorMap_zero`,
  `mapsTo_semiDiskExteriorInv_exterior`, `injOn_semiDiskExteriorInv_exterior`,
  `surjOn_semiDiskExteriorInv_exterior`, `bijOn_semiDiskExteriorInv_exterior`,
  `bijOn_semiDiskExteriorMap_compl_rightHalfDisk`.
- **Asymptotics at infinity**: `tendsto_semiDiskExteriorMap_div_id`,
  `tendsto_deriv_semiDiskExteriorMap`.

## Source correspondence

Corresponds to `arXiv:2302.06406`:
- `src/apdx-pdta.tex` (`\label{fig:apdx-proof:pd-track:conform}` and proof of
  `\label{lmm:apdx-proof:pd-track:polappr}`): five-step exterior conformal map
  `w = w_5 ∘ w_4 ∘ w_3 ∘ w_2 ∘ w_1`, `w(0) = -2`, and `w'(∞) = (3√3)/2 > 0`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2302_06406

/-! ### Five-step forward exterior conformal map -/

/-- First affine stage `w₁(z) = 2z - 1 + i` translating the lower corner `(1 - i)/2` of
`rightHalfDisk` to `0` and scaling by `2`. -/
noncomputable def semiDiskFwdW1 (z : ℂ) : ℂ :=
  2 * z - 1 + Complex.I

/-- Unfolding identity for `semiDiskFwdW1`. -/
theorem semiDiskFwdW1_def (z : ℂ) :
    semiDiskFwdW1 z = 2 * z - 1 + Complex.I := by rfl

/-- Second reciprocal stage `w₂(z) = w₁(z)⁻¹ + i / 2` mapping `rightHalfDiskᶜ` onto the
three-quadrant domain `{w₂ : ℂ | ¬ (0 ≤ w₂.re ∧ w₂.im ≤ 0)}` minus `i / 2`. -/
noncomputable def semiDiskFwdW2 (z : ℂ) : ℂ :=
  (semiDiskFwdW1 z)⁻¹ + Complex.I / 2

/-- Unfolding identity for `semiDiskFwdW2`. -/
theorem semiDiskFwdW2_def (z : ℂ) :
    semiDiskFwdW2 z = (semiDiskFwdW1 z)⁻¹ + Complex.I / 2 := by rfl

/-- Third fractional-power stage `w₃(z) = exp(i π / 3) * (-i * w₂(z)) ^ (2 / 3)`, selecting the
holomorphic `(2/3)`-power branch that collapses `{w₂ : ℂ | ¬ (0 ≤ w₂.re ∧ w₂.im ≤ 0)}` onto the
open upper half-plane `{w₃ : ℂ | 0 < w₃.im}` by placing the branch cut along the negative
imaginary-times-real ray in the fourth quadrant. -/
noncomputable def semiDiskFwdW3 (z : ℂ) : ℂ :=
  Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) * (-Complex.I * semiDiskFwdW2 z) ^ (2 / 3 : ℂ)

/-- Unfolding identity for `semiDiskFwdW3`. -/
theorem semiDiskFwdW3_def (z : ℂ) :
    semiDiskFwdW3 z =
      Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) *
        (-Complex.I * semiDiskFwdW2 z) ^ (2 / 3 : ℂ) := by rfl

/-- Fourth Cayley-type Möbius stage `w₄(z) = (w₃(z) - conj β) / (w₃(z) - β)` mapping the upper
half-plane minus `β = (i / 2)^(2/3)` onto the exterior `{w₄ : ℂ | 1 < ‖w₄‖} \ {1}`. -/
noncomputable def semiDiskFwdW4 (z : ℂ) : ℂ :=
  (semiDiskFwdW3 z - starRingEnd ℂ semiDiskBeta) / (semiDiskFwdW3 z - semiDiskBeta)

/-- Unfolding identity for `semiDiskFwdW4`. -/
theorem semiDiskFwdW4_def (z : ℂ) :
    semiDiskFwdW4 z =
      (semiDiskFwdW3 z - starRingEnd ℂ semiDiskBeta) / (semiDiskFwdW3 z - semiDiskBeta) := by rfl

/-- Forward exterior Riemann map `w(z) = exp(-2πi / 3) * w₄(z)` sending `ℂ \ rightHalfDisk`
conformally onto `{ζ : ℂ | 1 < ‖ζ‖}` with `w(∞) = ∞` and `w'(∞) = (3√3)/2 > 0`. -/
noncomputable def semiDiskExteriorMap (z : ℂ) : ℂ :=
  Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) * semiDiskFwdW4 z

/-- Unfolding identity for `semiDiskExteriorMap`. -/
theorem semiDiskExteriorMap_def (z : ℂ) :
    semiDiskExteriorMap z =
      Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) * semiDiskFwdW4 z := by rfl

/-! ### Stage-by-stage domain and branch lemmas -/

private lemma cpow_ofReal_of_polar (p : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ₁ : -Real.pi < θ) (hθ₂ : θ ≤ Real.pi) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (p : ℂ) =
      ((r ^ p : ℝ) : ℂ) * Complex.exp (((p * θ : ℝ) : ℂ) * Complex.I) := by
  have hne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hexp : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  have him₁ : -Real.pi < ((Real.log r : ℂ) + (θ : ℂ) * Complex.I).im := by simpa using hθ₁
  have him₂ : ((Real.log r : ℂ) + (θ : ℂ) * Complex.I).im ≤ Real.pi := by simpa using hθ₂
  rw [Complex.cpow_def_of_ne_zero hne, hexp, Complex.log_exp him₁ him₂]
  have hsplit : ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) * (p : ℂ) =
      ((Real.log r * p : ℝ) : ℂ) + ((p * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr]

private lemma semiDiskBeta_im_pos_aux : 0 < semiDiskBeta.im := by
  rw [semiDiskBeta_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)

private lemma semiDiskBeta_sub_conj_eq :
    semiDiskBeta - starRingEnd ℂ semiDiskBeta =
      (((2 : ℝ) ^ (-(2 : ℝ) / 3) * Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
  have hre : semiDiskBeta.re = (2 : ℝ) ^ (-(2 : ℝ) / 3) * (1 / 2) := by
    rw [semiDiskBeta_def, Complex.exp_ofReal_mul_I, Real.cos_pi_div_three]; simp
  have him : semiDiskBeta.im = (2 : ℝ) ^ (-(2 : ℝ) / 3) * (Real.sqrt 3 / 2) := by
    rw [semiDiskBeta_def, Complex.exp_ofReal_mul_I, Real.sin_pi_div_three]; simp
  apply Complex.ext
  · simp [hre]
  · simp [him]; ring

private lemma semiDiskBeta_sub_conj_ne_zero_aux :
    semiDiskBeta - starRingEnd ℂ semiDiskBeta ≠ 0 := by
  rw [semiDiskBeta_sub_conj_eq]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
  exact (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)).ne'

private lemma semiDiskBeta_cpow_three_div_two_eq :
    semiDiskBeta ^ (3 / 2 : ℂ) = Complex.I / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc₀ : (0 : ℝ) < (2 : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  rw [semiDiskBeta_def, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
    cpow_ofReal_of_polar (3 / 2) hc₀ (by linarith) (by linarith),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hangle : (3 / 2 * (Real.pi / 3) : ℝ) = Real.pi / 2 := by ring
  rw [hangle, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num; ring

private lemma semiDiskFwdW1_ne_zero_of_notMem {z : ℂ} (hz : z ∉ rightHalfDisk) :
    semiDiskFwdW1 z ≠ 0 := by
  intro h0
  apply hz
  have hz_eq : z = (1 - Complex.I) / 2 := by
    rw [semiDiskFwdW1_def] at h0
    linear_combination h0 / 2
  rw [hz_eq, mem_rightHalfDisk]
  refine ⟨by simp, ?_⟩
  have hsub : (1 - Complex.I) / 2 - (1 / 2 : ℂ) = -(1 / 2 : ℂ) * Complex.I := by ring
  rw [hsub, norm_mul, Complex.norm_I]
  norm_num

private lemma not_fourthQuadrant_semiDiskFwdW2 {z : ℂ} (hz : z ∉ rightHalfDisk) :
    ¬ (0 ≤ (semiDiskFwdW2 z).re ∧ (semiDiskFwdW2 z).im ≤ 0) := by
  rintro ⟨hre₂, him₂⟩
  apply hz
  set w₁ := semiDiskFwdW1 z
  have hw₁_ne : w₁ ≠ 0 := semiDiskFwdW1_ne_zero_of_notMem hz
  have hnsq_pos : 0 < Complex.normSq w₁ := Complex.normSq_pos.mpr hw₁_ne
  have hz_eq : z = (w₁ + 1 - Complex.I) / 2 := by
    dsimp [w₁]; rw [semiDiskFwdW1_def]; ring
  rw [semiDiskFwdW2_def] at hre₂ him₂
  change 0 ≤ (w₁⁻¹ + Complex.I / 2).re at hre₂
  change (w₁⁻¹ + Complex.I / 2).im ≤ 0 at him₂
  simp only [Complex.add_re, Complex.inv_re, Complex.div_ofNat_re, Complex.I_re, zero_div,
    add_zero, Complex.add_im, Complex.inv_im, Complex.div_ofNat_im, Complex.I_im] at hre₂ him₂
  have hw₁_re : 0 ≤ w₁.re := by
    have hmul := mul_nonneg hre₂ hnsq_pos.le
    rwa [div_mul_cancel₀ _ hnsq_pos.ne'] at hmul
  have hw₁_sq : Complex.normSq w₁ ≤ 2 * w₁.im := by
    have hmul := mul_nonpos_of_nonpos_of_nonneg him₂ (mul_pos two_pos hnsq_pos).le
    have hsimp : (-w₁.im / Complex.normSq w₁ + 1 / 2) * (2 * Complex.normSq w₁) =
        Complex.normSq w₁ - 2 * w₁.im := by
      have hne0 : Complex.normSq w₁ ≠ 0 := hnsq_pos.ne'
      field_simp; ring
    linarith
  rw [mem_rightHalfDisk]
  constructor
  · have hre_z : z.re = (w₁.re + 1) / 2 := by rw [hz_eq]; simp
    linarith
  · have hsub : z - (1 / 2 : ℂ) = (w₁ - Complex.I) / 2 := by rw [hz_eq]; ring
    have hnsq_sub : Complex.normSq (w₁ - Complex.I) ≤ 1 := by
      rw [Complex.normSq_apply] at hw₁_sq ⊢
      simp only [Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im]
      nlinarith
    have hnorm_sub : ‖w₁ - Complex.I‖ ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq] at hnsq_sub
      nlinarith [norm_nonneg (w₁ - Complex.I)]
    rw [hsub, norm_div, Complex.norm_ofNat]
    linarith

private lemma neg_I_mul_mem_slitPlane_of_not_fourthQuadrant {w₂ : ℂ}
    (hw₂ : ¬ (0 ≤ w₂.re ∧ w₂.im ≤ 0)) :
    -Complex.I * w₂ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  have hre : (-Complex.I * w₂).re = w₂.im := by simp
  have him : (-Complex.I * w₂).im = -w₂.re := by simp
  rw [hre, him] at hnot
  exact hw₂ ⟨by linarith [hnot.2], hnot.1⟩

private lemma arg_neg_I_mul_bounds_of_not_fourthQuadrant {w₂ : ℂ}
    (hw₂ : ¬ (0 ≤ w₂.re ∧ w₂.im ≤ 0)) :
    -Real.pi / 2 < (-Complex.I * w₂).arg ∧ (-Complex.I * w₂).arg < Real.pi := by
  set u := -Complex.I * w₂
  have hslit : u ∈ Complex.slitPlane := neg_I_mul_mem_slitPlane_of_not_fourthQuadrant hw₂
  have hu_re : u.re = w₂.im := by dsimp [u]; simp
  have hu_im : u.im = -w₂.re := by dsimp [u]; simp
  have hlt_pi : u.arg < Real.pi := by
    rw [Complex.arg_lt_pi_iff]
    rw [Complex.mem_slitPlane_iff] at hslit
    rcases hslit with hpos | hne
    · exact Or.inl (by linarith)
    · exact Or.inr hne
  refine ⟨?_, hlt_pi⟩
  by_contra hle
  push Not at hle
  have harg_gt : -Real.pi < u.arg := Complex.neg_pi_lt_arg u
  have harg_neg : u.arg < 0 := by linarith [Real.pi_pos]
  have him_neg : u.im < 0 := Complex.arg_neg_iff.mp harg_neg
  have hcos_nonpos : Real.cos u.arg ≤ 0 := by
    rw [← Real.cos_neg]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
  have hre_eq : u.re = ‖u‖ * Real.cos u.arg := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hre_nonpos : u.re ≤ 0 := by
    rw [hre_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg u) hcos_nonpos
  exact hw₂ ⟨by linarith [hu_im], by linarith [hu_re]⟩

private lemma branch_two_div_three_im_pos_and_cpow {w₂ : ℂ}
    (hw₂ : ¬ (0 ≤ w₂.re ∧ w₂.im ≤ 0)) :
    let w₃ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) * (-Complex.I * w₂) ^ (2 / 3 : ℂ)
    0 < w₃.im ∧ w₃ ^ (3 / 2 : ℂ) = w₂ := by
  intro w₃
  set u := -Complex.I * w₂
  have hslit : u ∈ Complex.slitPlane := neg_I_mul_mem_slitPlane_of_not_fourthQuadrant hw₂
  have hu_ne : u ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hr_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  obtain ⟨ha₁, ha₂⟩ := arg_neg_I_mul_bounds_of_not_fourthQuadrant hw₂
  have hu_polar : u = (‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I u).symm
  set α : ℝ := 2 / 3 * u.arg + Real.pi / 3
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt_pi : α < Real.pi := by dsimp [α]; linarith
  have hw₃_polar : w₃ = ((‖u‖ ^ (2 / 3 : ℝ) : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    change Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) * u ^ (2 / 3 : ℂ) = _
    conv_lhs => rw [hu_polar]
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
      cpow_ofReal_of_polar (2 / 3) hr_pos (Complex.neg_pi_lt_arg u) (Complex.arg_le_pi u),
      mul_left_comm, ← Complex.exp_add]
    congr 2; dsimp [α]; push_cast; ring
  have hr23_pos : 0 < ‖u‖ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hr_pos _
  refine ⟨?_, ?_⟩
  · rw [hw₃_polar, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos hr23_pos (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi)
  · rw [hw₃_polar, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
      cpow_ofReal_of_polar (3 / 2) hr23_pos (by linarith [Real.pi_pos]) hα_lt_pi.le,
      ← Real.rpow_mul hr_pos.le]
    have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hexp_mul : ((3 / 2 : ℝ) * α : ℝ) = u.arg + Real.pi / 2 := by dsimp [α]; ring
    have hexp_I : Complex.exp ((((3 / 2 : ℝ) * α : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((u.arg : ℂ) * Complex.I) * Complex.I := by
      rw [hexp_mul, show ((u.arg + Real.pi / 2 : ℝ) : ℂ) * Complex.I =
          (u.arg : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, hpi2]
    have hr_one : ((2 / 3 : ℝ) * (3 / 2 : ℝ)) = 1 := by norm_num
    rw [hexp_I, hr_one, Real.rpow_one, ← mul_assoc, ← hu_polar]
    dsimp [u]
    calc (-Complex.I * w₂) * Complex.I = -(Complex.I ^ 2) * w₂ := by ring
      _ = w₂ := by rw [Complex.I_sq]; ring

private lemma branch_two_div_three_of_cpow_three_div_two {w₃ : ℂ} (hw₃ : 0 < w₃.im) :
    Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) *
        (-Complex.I * (w₃ ^ (3 / 2 : ℂ))) ^ (2 / 3 : ℂ) = w₃ := by
  have hw₃_ne : w₃ ≠ 0 := fun h ↦ by simp [h] at hw₃
  have hr_pos : 0 < ‖w₃‖ := norm_pos_iff.mpr hw₃_ne
  have ha₀ : 0 ≤ w₃.arg := Complex.arg_nonneg_iff.mpr hw₃.le
  have ha_ne : w₃.arg ≠ 0 := fun h ↦ hw₃.ne' (Complex.arg_eq_zero_iff.mp h).2
  have ha_pos : 0 < w₃.arg := lt_of_le_of_ne ha₀ ha_ne.symm
  have ha_lt : w₃.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hw₃.ne')
  have hw₃_polar : w₃ = (‖w₃‖ : ℂ) * Complex.exp ((w₃.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w₃).symm
  have hw₂_polar : -Complex.I * (w₃ ^ (3 / 2 : ℂ)) =
      ((‖w₃‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (((3 / 2 * w₃.arg - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hw₃_polar]
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
      cpow_ofReal_of_polar (3 / 2) hr_pos (by linarith [Real.pi_pos]) ha_lt.le]
    have hnegI : (-Complex.I : ℂ) = Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) := by
      rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      simp
    rw [hnegI, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hr32_pos : 0 < ‖w₃‖ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr_pos _
  have hr_one : ((3 / 2 : ℝ) * (2 / 3 : ℝ)) = 1 := by norm_num
  have hangle : (((Real.pi / 3 : ℝ) : ℂ) * Complex.I +
      (((2 / 3 : ℝ) * (3 / 2 * w₃.arg - Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
      (w₃.arg : ℂ) * Complex.I := by push_cast; ring
  rw [hw₂_polar, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
    cpow_ofReal_of_polar (2 / 3) hr32_pos (by linarith [Real.pi_pos]) (by linarith),
    ← Real.rpow_mul hr_pos.le, hr_one, Real.rpow_one, mul_left_comm, ← Complex.exp_add,
    hangle, ← hw₃_polar]

/-- Outside `rightHalfDisk`, the third forward stage `semiDiskFwdW3 z` lies in the open upper
half-plane `{w₃ : ℂ | 0 < w₃.im}`. -/
theorem im_semiDiskFwdW3_pos {z : ℂ} (hz : z ∉ rightHalfDisk) :
    0 < (semiDiskFwdW3 z).im := by
  rw [semiDiskFwdW3_def]
  exact (branch_two_div_three_im_pos_and_cpow (not_fourthQuadrant_semiDiskFwdW2 hz)).1

/-- Outside `rightHalfDisk`, raising `semiDiskFwdW3 z` to the principal `(3/2)`-power recovers
`semiDiskFwdW2 z`. -/
theorem semiDiskFwdW3_cpow_three_div_two {z : ℂ} (hz : z ∉ rightHalfDisk) :
    semiDiskFwdW3 z ^ (3 / 2 : ℂ) = semiDiskFwdW2 z := by
  rw [semiDiskFwdW3_def]
  exact (branch_two_div_three_im_pos_and_cpow (not_fourthQuadrant_semiDiskFwdW2 hz)).2

/-- Algebraic `(2/3)`-power identity `(semiDiskFwdW3 z) ^ 3 = (semiDiskFwdW2 z) ^ 2`. -/
theorem semiDiskFwdW3_pow_three (z : ℂ) :
    (semiDiskFwdW3 z) ^ 3 = (semiDiskFwdW2 z) ^ 2 := by
  rw [semiDiskFwdW3_def, mul_pow]
  by_cases hw2 : semiDiskFwdW2 z = 0
  · rw [hw2, mul_zero, Complex.zero_cpow (by norm_num), zero_pow (by norm_num), mul_zero,
      zero_pow (by norm_num)]
  · set u := -Complex.I * semiDiskFwdW2 z
    have hu : u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw2
    have hω : (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) ^ (3 : ℕ) = -1 := by
      rw [← Complex.exp_nat_mul,
        show ((3 : ℕ) : ℂ) * (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I
          by push_cast; ring,
        Complex.exp_pi_mul_I]
    have hu3 : (u ^ (2 / 3 : ℂ)) ^ (3 : ℕ) = u ^ (2 : ℕ) := by
      rw [Complex.cpow_def_of_ne_zero hu, ← Complex.exp_nat_mul,
        show ((3 : ℕ) : ℂ) * (Complex.log u * (2 / 3 : ℂ)) = ((2 : ℕ) : ℂ) * Complex.log u
          by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_log hu]
    rw [hω, hu3]
    dsimp [u]
    calc (-1 : ℂ) * (-Complex.I * semiDiskFwdW2 z) ^ 2
        = -(Complex.I ^ 2) * (semiDiskFwdW2 z) ^ 2 := by ring
      _ = (semiDiskFwdW2 z) ^ 2 := by rw [Complex.I_sq]; ring

private lemma semiDiskFwdW3_ne_semiDiskBeta {z : ℂ} (hz : z ∉ rightHalfDisk) :
    semiDiskFwdW3 z ≠ semiDiskBeta := by
  intro h
  have hpow := congrArg (fun w : ℂ ↦ w ^ (3 / 2 : ℂ)) h
  rw [semiDiskFwdW3_cpow_three_div_two hz, semiDiskBeta_cpow_three_div_two_eq,
    semiDiskFwdW2_def] at hpow
  have hinv0 : (semiDiskFwdW1 z)⁻¹ = 0 := by linear_combination hpow
  exact inv_ne_zero (semiDiskFwdW1_ne_zero_of_notMem hz) hinv0

private lemma semiDiskFwdW4_eq_one_add_div {z : ℂ} (hne : semiDiskFwdW3 z ≠ semiDiskBeta) :
    semiDiskFwdW4 z =
      1 + (semiDiskBeta - starRingEnd ℂ semiDiskBeta) / (semiDiskFwdW3 z - semiDiskBeta) := by
  have hsub : semiDiskFwdW3 z - semiDiskBeta ≠ 0 := sub_ne_zero.mpr hne
  rw [semiDiskFwdW4_def]
  field_simp; ring

/-! ### Differentiability, exterior-mapping property, and two-sided inverse laws -/

/-- Every point outside `rightHalfDisk` is mapped by `semiDiskExteriorMap` into the open exterior
`{ζ : ℂ | 1 < ‖ζ‖}` of the closed unit disk. -/
theorem mapsTo_semiDiskExteriorMap_compl_rightHalfDisk :
    MapsTo semiDiskExteriorMap rightHalfDiskᶜ {ζ : ℂ | 1 < ‖ζ‖} := by
  intro z hz
  rw [mem_compl_iff] at hz
  rw [mem_ofPred_eq, semiDiskExteriorMap_def, norm_mul,
    show (-(2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I = (((-(2 * Real.pi / 3)) : ℝ) : ℂ) * Complex.I
      by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, semiDiskFwdW4_def, norm_div]
  set w₃ := semiDiskFwdW3 z
  have hw₃_im : 0 < w₃.im := im_semiDiskFwdW3_pos hz
  have hβ_im : 0 < semiDiskBeta.im := semiDiskBeta_im_pos_aux
  have hden_pos : 0 < ‖w₃ - semiDiskBeta‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (semiDiskFwdW3_ne_semiDiskBeta hz))
  rw [one_lt_div hden_pos]
  have hdiff : ‖w₃ - starRingEnd ℂ semiDiskBeta‖ ^ 2 - ‖w₃ - semiDiskBeta‖ ^ 2 =
      4 * w₃.im * semiDiskBeta.im := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.conj_re, Complex.sub_im, Complex.conj_im]
    ring
  have hpos : 0 < 4 * w₃.im * semiDiskBeta.im := by positivity
  nlinarith [norm_nonneg (w₃ - starRingEnd ℂ semiDiskBeta)]

private lemma hasDerivAt_semiDiskExteriorMap {z : ℂ} (hz : z ∉ rightHalfDisk) :
    HasDerivAt semiDiskExteriorMap
      (Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) *
        (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta) *
          (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) *
            ((2 / 3 : ℂ) * (-Complex.I * semiDiskFwdW2 z) ^ ((2 / 3 : ℂ) - 1) *
              (2 * Complex.I / (semiDiskFwdW1 z) ^ 2))) /
          (semiDiskFwdW3 z - semiDiskBeta) ^ 2)) z := by
  let ω₃ : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
  let ω_inv : ℂ := Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I)
  have hopen : IsOpen rightHalfDiskᶜ := isCompact_rightHalfDisk.isClosed.isOpen_compl
  have hne1 : semiDiskFwdW1 z ≠ 0 := semiDiskFwdW1_ne_zero_of_notMem hz
  have hslit : -Complex.I * semiDiskFwdW2 z ∈ Complex.slitPlane :=
    neg_I_mul_mem_slitPlane_of_not_fourthQuadrant (not_fourthQuadrant_semiDiskFwdW2 hz)
  have hne3 : semiDiskFwdW3 z - semiDiskBeta ≠ 0 :=
    sub_ne_zero.mpr (semiDiskFwdW3_ne_semiDiskBeta hz)
  have hd1 : HasDerivAt semiDiskFwdW1 2 z := by
    rw [show semiDiskFwdW1 = fun w ↦ 2 * w - 1 + Complex.I from funext semiDiskFwdW1_def]
    simpa [mul_one] using (((hasDerivAt_id z).const_mul (2 : ℂ)).sub_const 1).add_const Complex.I
  have hd2 : HasDerivAt semiDiskFwdW2 (-2 / (semiDiskFwdW1 z) ^ 2) z := by
    rw [show semiDiskFwdW2 = fun w ↦ (semiDiskFwdW1 w)⁻¹ + Complex.I / 2 from
      funext semiDiskFwdW2_def]
    exact ((hd1.inv hne1).add_const (Complex.I / 2)).congr_deriv (by ring)
  have hdg : HasDerivAt (fun w ↦ -Complex.I * semiDiskFwdW2 w)
      (2 * Complex.I / (semiDiskFwdW1 z) ^ 2) z :=
    (hd2.const_mul (-Complex.I)).congr_deriv (by ring)
  have hd3 : HasDerivAt semiDiskFwdW3
      (ω₃ * ((2 / 3 : ℂ) * (-Complex.I * semiDiskFwdW2 z) ^ ((2 / 3 : ℂ) - 1) *
        (2 * Complex.I / (semiDiskFwdW1 z) ^ 2))) z := by
    rw [show semiDiskFwdW3 = fun w ↦ ω₃ * (-Complex.I * semiDiskFwdW2 w) ^ (2 / 3 : ℂ) from
      funext semiDiskFwdW3_def]
    have hcp := (hdg.hasFDerivAt.cpow (hasDerivAt_const z (2 / 3 : ℂ)).hasFDerivAt hslit).hasDerivAt
    refine (hcp.const_mul ω₃).congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_zero, add_zero, one_mul]
  have hd4_aux : HasDerivAt
      (fun w ↦ 1 + (semiDiskBeta - starRingEnd ℂ semiDiskBeta) * (semiDiskFwdW3 w - semiDiskBeta)⁻¹)
      (0 + (semiDiskBeta - starRingEnd ℂ semiDiskBeta) *
        (-(ω₃ * ((2 / 3 : ℂ) * (-Complex.I * semiDiskFwdW2 z) ^ ((2 / 3 : ℂ) - 1) *
          (2 * Complex.I / (semiDiskFwdW1 z) ^ 2))) / (semiDiskFwdW3 z - semiDiskBeta) ^ 2)) z :=
    (hasDerivAt_const z (1 : ℂ)).add
      (((hd3.sub_const semiDiskBeta).inv hne3).const_mul
        (semiDiskBeta - starRingEnd ℂ semiDiskBeta))
  have hd4 : HasDerivAt semiDiskFwdW4
      (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta) *
        (ω₃ * ((2 / 3 : ℂ) * (-Complex.I * semiDiskFwdW2 z) ^ ((2 / 3 : ℂ) - 1) *
          (2 * Complex.I / (semiDiskFwdW1 z) ^ 2))) /
        (semiDiskFwdW3 z - semiDiskBeta) ^ 2) z := by
    refine (hd4_aux.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [hopen.mem_nhds hz] with w hw
    rw [semiDiskFwdW4_eq_one_add_div (semiDiskFwdW3_ne_semiDiskBeta hw), div_eq_mul_inv]
  rw [show semiDiskExteriorMap = fun w ↦ ω_inv * semiDiskFwdW4 w from
    funext semiDiskExteriorMap_def]
  exact hd4.const_mul ω_inv

/-- The forward exterior conformal map `semiDiskExteriorMap` is complex differentiable on
`rightHalfDiskᶜ`. -/
theorem differentiableOn_semiDiskExteriorMap :
    DifferentiableOn ℂ semiDiskExteriorMap rightHalfDiskᶜ := fun _ hz ↦
  (hasDerivAt_semiDiskExteriorMap hz).differentiableAt.differentiableWithinAt

/-- Left-inverse identity: for every `ζ` with `1 < ‖ζ‖`,
`semiDiskExteriorMap (semiDiskExteriorInv ζ) = ζ`. -/
theorem semiDiskExteriorMap_leftInv {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    semiDiskExteriorMap (semiDiskExteriorInv ζ) = ζ := by
  have hz : semiDiskExteriorInv ζ ∉ rightHalfDisk := semiDiskExteriorInv_notMem_rightHalfDisk hζ
  have hw4_ne1 : semiDiskW4 ζ - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hn := congrArg norm h
    rw [norm_semiDiskW4, norm_one] at hn; linarith
  have hw3_im : 0 < (semiDiskW3 ζ).im := by
    rw [im_semiDiskW3]
    exact div_pos (mul_pos (by nlinarith) semiDiskBeta_im_pos_aux)
      (sq_pos_of_pos (norm_pos_iff.mpr hw4_ne1))
  have hw2_ne : semiDiskW2 ζ - Complex.I / 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hinv0 : semiDiskW1 ζ = 0 := by rw [semiDiskW1_def, h, sub_self, inv_zero]
    have h0 : semiDiskExteriorInv ζ = (1 - Complex.I) / 2 := by
      rw [semiDiskExteriorInv_def, hinv0]; ring
    apply hz
    rw [h0, mem_rightHalfDisk]
    refine ⟨by simp, ?_⟩
    have hsub : (1 - Complex.I) / 2 - (1 / 2 : ℂ) = -(1 / 2 : ℂ) * Complex.I := by ring
    rw [hsub, norm_mul, Complex.norm_I]; norm_num
  have hw1_eq : semiDiskFwdW1 (semiDiskExteriorInv ζ) = semiDiskW1 ζ := by
    rw [semiDiskFwdW1_def, semiDiskExteriorInv_def]; ring
  have hw2_eq : semiDiskFwdW2 (semiDiskExteriorInv ζ) = semiDiskW2 ζ := by
    rw [semiDiskFwdW2_def, hw1_eq, semiDiskW1_def, inv_inv]; ring
  have hw3_eq : semiDiskFwdW3 (semiDiskExteriorInv ζ) = semiDiskW3 ζ := by
    rw [semiDiskFwdW3_def, hw2_eq, semiDiskW2_def]
    exact branch_two_div_three_of_cpow_three_div_two hw3_im
  have hw4_eq : semiDiskFwdW4 (semiDiskExteriorInv ζ) = semiDiskW4 ζ := by
    have hβ_ne : semiDiskBeta - starRingEnd ℂ semiDiskBeta ≠ 0 := semiDiskBeta_sub_conj_ne_zero_aux
    rw [semiDiskFwdW4_def, hw3_eq, semiDiskW3_def]
    have hnum : (semiDiskW4 ζ * semiDiskBeta - starRingEnd ℂ semiDiskBeta) / (semiDiskW4 ζ - 1) -
        starRingEnd ℂ semiDiskBeta =
        semiDiskW4 ζ * (semiDiskBeta - starRingEnd ℂ semiDiskBeta) / (semiDiskW4 ζ - 1) := by
      field_simp; ring
    have hden : (semiDiskW4 ζ * semiDiskBeta - starRingEnd ℂ semiDiskBeta) / (semiDiskW4 ζ - 1) -
        semiDiskBeta =
        (semiDiskBeta - starRingEnd ℂ semiDiskBeta) / (semiDiskW4 ζ - 1) := by
      field_simp; ring
    rw [hnum, hden]
    field_simp
  rw [semiDiskExteriorMap_def, hw4_eq, semiDiskW4_def, ← mul_assoc, ← Complex.exp_add,
    show (-(2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I + ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I = 0
      by push_cast; ring,
    Complex.exp_zero, one_mul]

/-- Right-inverse identity: for every `z ∉ rightHalfDisk`,
`semiDiskExteriorInv (semiDiskExteriorMap z) = z`. -/
theorem semiDiskExteriorMap_rightInv {z : ℂ} (hz : z ∉ rightHalfDisk) :
    semiDiskExteriorInv (semiDiskExteriorMap z) = z := by
  have hw3_ne : semiDiskFwdW3 z - semiDiskBeta ≠ 0 :=
    sub_ne_zero.mpr (semiDiskFwdW3_ne_semiDiskBeta hz)
  have hβ_ne : semiDiskBeta - starRingEnd ℂ semiDiskBeta ≠ 0 := semiDiskBeta_sub_conj_ne_zero_aux
  have hw4_eq : semiDiskW4 (semiDiskExteriorMap z) = semiDiskFwdW4 z := by
    rw [semiDiskW4_def, semiDiskExteriorMap_def, ← mul_assoc, ← Complex.exp_add,
      show ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I + (-(2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I = 0
        by push_cast; ring,
      Complex.exp_zero, one_mul]
  have hw3_eq : semiDiskW3 (semiDiskExteriorMap z) = semiDiskFwdW3 z := by
    rw [semiDiskW3_def, hw4_eq, semiDiskFwdW4_def]
    have hnum : (semiDiskFwdW3 z - starRingEnd ℂ semiDiskBeta) / (semiDiskFwdW3 z - semiDiskBeta) *
        semiDiskBeta - starRingEnd ℂ semiDiskBeta =
        semiDiskFwdW3 z * (semiDiskBeta - starRingEnd ℂ semiDiskBeta) /
          (semiDiskFwdW3 z - semiDiskBeta) := by
      field_simp; ring
    have hden : (semiDiskFwdW3 z - starRingEnd ℂ semiDiskBeta) / (semiDiskFwdW3 z - semiDiskBeta) -
        1 = (semiDiskBeta - starRingEnd ℂ semiDiskBeta) / (semiDiskFwdW3 z - semiDiskBeta) := by
      field_simp; ring
    rw [hnum, hden]
    field_simp
  have hw2_eq : semiDiskW2 (semiDiskExteriorMap z) = semiDiskFwdW2 z := by
    rw [semiDiskW2_def, hw3_eq, semiDiskFwdW3_cpow_three_div_two hz]
  have hw1_eq : semiDiskW1 (semiDiskExteriorMap z) = semiDiskFwdW1 z := by
    rw [semiDiskW1_def, hw2_eq, semiDiskFwdW2_def, add_sub_cancel_right, inv_inv]
  rw [semiDiskExteriorInv_def, hw1_eq, semiDiskFwdW1_def]
  ring

/-- The forward conformal map `semiDiskExteriorMap` sends the pole `z = 0` to `-2`. -/
@[simp, grind =]
theorem semiDiskExteriorMap_zero : semiDiskExteriorMap 0 = -2 := by
  have h2 : 1 < ‖(-2 : ℂ)‖ := by norm_num
  rw [← semiDiskExteriorInv_neg_two, semiDiskExteriorMap_leftInv h2]

/-- `semiDiskExteriorInv` maps `{ζ : ℂ | 1 < ‖ζ‖}` into `rightHalfDiskᶜ`. -/
theorem mapsTo_semiDiskExteriorInv_exterior :
    MapsTo semiDiskExteriorInv {ζ : ℂ | 1 < ‖ζ‖} rightHalfDiskᶜ :=
  fun _ hζ ↦ semiDiskExteriorInv_notMem_rightHalfDisk hζ

/-- `semiDiskExteriorInv` is injective on `{ζ : ℂ | 1 < ‖ζ‖}`. -/
theorem injOn_semiDiskExteriorInv_exterior :
    InjOn semiDiskExteriorInv {ζ : ℂ | 1 < ‖ζ‖} := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ heq
  have h := congrArg semiDiskExteriorMap heq
  rwa [semiDiskExteriorMap_leftInv hζ₁, semiDiskExteriorMap_leftInv hζ₂] at h

/-- `semiDiskExteriorInv` maps `{ζ : ℂ | 1 < ‖ζ‖}` surjectively onto `rightHalfDiskᶜ`. -/
theorem surjOn_semiDiskExteriorInv_exterior :
    SurjOn semiDiskExteriorInv {ζ : ℂ | 1 < ‖ζ‖} rightHalfDiskᶜ := by
  intro z hz
  exact ⟨semiDiskExteriorMap z, mapsTo_semiDiskExteriorMap_compl_rightHalfDisk hz,
    semiDiskExteriorMap_rightInv hz⟩

/-- `semiDiskExteriorInv` is a bijection from `{ζ : ℂ | 1 < ‖ζ‖}` onto `rightHalfDiskᶜ`. -/
theorem bijOn_semiDiskExteriorInv_exterior :
    BijOn semiDiskExteriorInv {ζ : ℂ | 1 < ‖ζ‖} rightHalfDiskᶜ :=
  ⟨mapsTo_semiDiskExteriorInv_exterior, injOn_semiDiskExteriorInv_exterior,
    surjOn_semiDiskExteriorInv_exterior⟩

/-- `semiDiskExteriorMap` is a bijection from `rightHalfDiskᶜ` onto `{ζ : ℂ | 1 < ‖ζ‖}`. -/
theorem bijOn_semiDiskExteriorMap_compl_rightHalfDisk :
    BijOn semiDiskExteriorMap rightHalfDiskᶜ {ζ : ℂ | 1 < ‖ζ‖} := by
  refine ⟨mapsTo_semiDiskExteriorMap_compl_rightHalfDisk, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have h := congrArg semiDiskExteriorInv heq
    rwa [semiDiskExteriorMap_rightInv hz₁, semiDiskExteriorMap_rightInv hz₂] at h
  · intro ζ hζ
    exact ⟨semiDiskExteriorInv ζ, mapsTo_semiDiskExteriorInv_exterior hζ,
      semiDiskExteriorMap_leftInv hζ⟩

/-! ### Asymptotic normalization at infinity -/

private lemma eventually_cocompact_notMem_rightHalfDisk :
    ∀ᶠ z : ℂ in cocompact ℂ, z ∉ rightHalfDisk :=
  Filter.eventually_of_mem
    (Filter.mem_cocompact.mpr ⟨rightHalfDisk, isCompact_rightHalfDisk, Subset.rfl⟩)
    fun _ hz ↦ hz

private lemma eventually_cocompact_norm_gt_fwd (R : ℝ) :
    ∀ᶠ z : ℂ in cocompact ℂ, R < ‖z‖ := by
  refine Filter.eventually_of_mem
    (Filter.mem_cocompact.mpr ⟨closedBall (0 : ℂ) R, isCompact_closedBall 0 R, Subset.rfl⟩) ?_
  intro z hz
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  exact hz

private lemma tendsto_inv_cocompact_zero_fwd :
    Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

private lemma half_cpow_two_div_three :
    (1 / 2 : ℂ) ^ (2 / 3 : ℂ) = (((2 : ℝ) ^ (-(2 : ℝ) / 3) : ℝ) : ℂ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h12 : (1 / 2 : ℂ) =
      (((2 : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
    simp; norm_num
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [h12, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
    cpow_ofReal_of_polar (2 / 3) hr_pos (by linarith) (by linarith),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp; norm_num

private lemma fwd_limit_const_identity :
    Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) *
        (semiDiskBeta - starRingEnd ℂ semiDiskBeta) /
        (-(2 / 3 : ℂ) * Complex.I * semiDiskBeta) =
      ((3 * Real.sqrt 3 / 2 : ℝ) : ℂ) := by
  let c₀ : ℝ := (2 : ℝ) ^ (-(2 : ℝ) / 3)
  have hc₀_ne : (c₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have hexp_ne : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hratio : Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) / semiDiskBeta = -(c₀ : ℂ)⁻¹ := by
    rw [semiDiskBeta_def]
    dsimp only [c₀]
    have hmul : Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) *
        (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I))⁻¹ = -1 := by
      rw [← Complex.exp_neg, ← Complex.exp_add,
        show (-(2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I + -(((Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
          -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    calc Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) /
          ((c₀ : ℂ) * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I))
        = (c₀ : ℂ)⁻¹ * (Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) *
            (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I))⁻¹) := by field_simp
      _ = -(c₀ : ℂ)⁻¹ := by rw [hmul]; ring
  rw [semiDiskBeta_sub_conj_eq]
  dsimp only [c₀] at hratio ⊢
  calc Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) *
        ((((c₀ * Real.sqrt 3 : ℝ) : ℂ) * Complex.I)) /
        (-(2 / 3 : ℂ) * Complex.I * semiDiskBeta)
      = (Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) / semiDiskBeta) *
          ((((c₀ * Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / (-(2 / 3 : ℂ) * Complex.I)) := by ring
    _ = (-(c₀ : ℂ)⁻¹) * ((((c₀ * Real.sqrt 3 : ℝ) : ℂ) * Complex.I) /
          (-(2 / 3 : ℂ) * Complex.I)) := by rw [hratio]
    _ = ((3 * Real.sqrt 3 / 2 : ℝ) : ℂ) := by
        push_cast; field_simp

private lemma tendsto_mul_inv_semiDiskFwdW1_cocompact :
    Tendsto (fun z : ℂ ↦ z * (semiDiskFwdW1 z)⁻¹) (cocompact ℂ) (𝓝 (1 / 2 : ℂ)) := by
  have hden : Tendsto (fun z : ℂ ↦ (2 : ℂ) + (-1 + Complex.I) * z⁻¹) (cocompact ℂ) (𝓝 2) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_cocompact_zero_fwd.const_mul (-1 + Complex.I))
  refine (hden.inv₀ (by norm_num)).congr' (by
    filter_upwards [eventually_cocompact_notMem_rightHalfDisk,
      eventually_cocompact_norm_gt_fwd 1] with z hz hnorm
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hne1 : semiDiskFwdW1 z ≠ 0 := semiDiskFwdW1_ne_zero_of_notMem hz
    have hden_ne : (2 : ℂ) + (-1 + Complex.I) * z⁻¹ ≠ 0 := by
      intro h
      apply hne1
      rw [semiDiskFwdW1_def]
      have hmul := congrArg (· * z) h
      rw [add_mul, mul_assoc, inv_mul_cancel₀ hz0, mul_one, zero_mul] at hmul
      linear_combination hmul
    change ((2 : ℂ) + (-1 + Complex.I) * z⁻¹)⁻¹ = z * (semiDiskFwdW1 z)⁻¹
    rw [semiDiskFwdW1_def]
    field_simp; ring) |>.trans (by norm_num)

private lemma tendsto_mul_semiDiskFwdW3_sub_cocompact :
    Tendsto (fun z : ℂ ↦ z * (semiDiskFwdW3 z - semiDiskBeta)) (cocompact ℂ)
      (𝓝 (-(2 / 3 : ℂ) * Complex.I * semiDiskBeta)) := by
  let ω₃ : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
  let u : ℂ → ℂ := fun z ↦ -Complex.I * semiDiskFwdW2 z
  have hu_sub : Tendsto (fun z : ℂ ↦ z * (u z - (1 / 2 : ℂ))) (cocompact ℂ)
      (𝓝 (-Complex.I / 2)) := by
    have h := tendsto_mul_inv_semiDiskFwdW1_cocompact.const_mul (-Complex.I)
    rw [show -Complex.I * (1 / 2 : ℂ) = -Complex.I / 2 by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_cocompact_notMem_rightHalfDisk] with z _
    change -Complex.I * (z * (semiDiskFwdW1 z)⁻¹) = z * (-Complex.I * semiDiskFwdW2 z - 1 / 2)
    rw [semiDiskFwdW2_def]
    linear_combination -z * (-1 / 2) * Complex.I_sq
  have hu_lim : Tendsto u (cocompact ℂ) (𝓝 (1 / 2 : ℂ)) := by
    have hsub0 : Tendsto (fun z : ℂ ↦ u z - (1 / 2 : ℂ)) (cocompact ℂ) (𝓝 0) := by
      have hp := hu_sub.mul tendsto_inv_cocompact_zero_fwd
      rw [mul_zero] at hp
      refine hp.congr' ?_
      filter_upwards [eventually_cocompact_norm_gt_fwd 1] with z hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
      field_simp
    simpa using hsub0.add_const (1 / 2 : ℂ)
  have hu_ne : ∀ᶠ z : ℂ in cocompact ℂ, u z ≠ (1 / 2 : ℂ) := by
    filter_upwards [eventually_cocompact_notMem_rightHalfDisk] with z hz h_eq
    dsimp [u] at h_eq
    rw [semiDiskFwdW2_def] at h_eq
    have hinv0 : (semiDiskFwdW1 z)⁻¹ = 0 := by
      have hmul := congrArg (Complex.I * ·) h_eq
      linear_combination hmul + ((semiDiskFwdW1 z)⁻¹ + Complex.I / 2) * Complex.I_sq
    exact inv_ne_zero (semiDiskFwdW1_ne_zero_of_notMem hz) hinv0
  have hu_nhdsNE : Tendsto u (cocompact ℂ) (𝓝[≠] (1 / 2 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu_ne⟩
  have hslit_half : (1 / 2 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have hd_half : HasDerivAt (fun w : ℂ ↦ ω₃ * w ^ (2 / 3 : ℂ))
      (ω₃ * ((2 / 3 : ℂ) * (1 / 2 : ℂ) ^ ((2 / 3 : ℂ) - 1))) (1 / 2 : ℂ) := by
    have hcp := ((hasDerivAt_id (1 / 2 : ℂ)).hasFDerivAt.cpow
      (hasDerivAt_const (1 / 2 : ℂ) (2 / 3 : ℂ)).hasFDerivAt hslit_half).hasDerivAt
    refine (hcp.const_mul ω₃).congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_zero, add_zero, id_eq, mul_one]
  have hval_beta : ω₃ * (1 / 2 : ℂ) ^ (2 / 3 : ℂ) = semiDiskBeta := by
    rw [half_cpow_two_div_three, semiDiskBeta_def]; dsimp [ω₃]; ring
  have hderiv_beta : ω₃ * ((2 / 3 : ℂ) * (1 / 2 : ℂ) ^ ((2 / 3 : ℂ) - 1)) =
      (4 / 3 : ℂ) * semiDiskBeta := by
    rw [Complex.cpow_sub _ _ (by norm_num), Complex.cpow_one, half_cpow_two_div_three,
      semiDiskBeta_def]
    dsimp [ω₃]; ring
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd_half).comp hu_nhdsNE
  have hprod := hslope.mul hu_sub
  rw [hderiv_beta, show ((4 / 3 : ℂ) * semiDiskBeta) * (-Complex.I / 2) =
      -(2 / 3 : ℂ) * Complex.I * semiDiskBeta by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [hu_ne] with z hne
  have hsub_ne : u z - (1 / 2 : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  dsimp only [Function.comp_def, slope, vsub_eq_sub]
  rw [hval_beta, show ω₃ * (u z) ^ (2 / 3 : ℂ) = semiDiskFwdW3 z from (semiDiskFwdW3_def z).symm,
    smul_eq_mul, inv_mul_eq_div]
  calc (semiDiskFwdW3 z - semiDiskBeta) / (u z - 1 / 2) * (z * (u z - 1 / 2))
      = z * (semiDiskFwdW3 z - semiDiskBeta) * (u z - 1 / 2) / (u z - 1 / 2) := by ring
    _ = z * (semiDiskFwdW3 z - semiDiskBeta) := mul_div_cancel_right₀ _ hsub_ne

/-- As `z → ∞`, the ratio `semiDiskExteriorMap z / z` tends to `(3 * √3) / 2`. -/
theorem tendsto_semiDiskExteriorMap_div_id :
    Tendsto (fun z : ℂ ↦ semiDiskExteriorMap z / z) (cocompact ℂ)
      (𝓝 ((3 * Real.sqrt 3 / 2 : ℝ) : ℂ)) := by
  let ω_inv : ℂ := Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I)
  have hβ_ne : semiDiskBeta ≠ 0 := fun h ↦ by
    have := semiDiskBeta_im_pos_aux; simp [h] at this
  have hlim_den_ne : -(2 / 3 : ℂ) * Complex.I * semiDiskBeta ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hβ_ne
  have hterm1 : Tendsto (fun z : ℂ ↦ ω_inv * z⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa using tendsto_inv_cocompact_zero_fwd.const_mul ω_inv
  have hterm2 := (tendsto_const_nhds
    (x := ω_inv * (semiDiskBeta - starRingEnd ℂ semiDiskBeta))).div
    tendsto_mul_semiDiskFwdW3_sub_cocompact hlim_den_ne
  have hsum := hterm1.add hterm2
  rw [zero_add, show ω_inv = Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) from rfl,
    fwd_limit_const_identity] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_cocompact_notMem_rightHalfDisk,
    eventually_cocompact_norm_gt_fwd 1] with z hz hnorm
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hne3 : semiDiskFwdW3 z - semiDiskBeta ≠ 0 :=
    sub_ne_zero.mpr (semiDiskFwdW3_ne_semiDiskBeta hz)
  change ω_inv * z⁻¹ +
      ω_inv * (semiDiskBeta - starRingEnd ℂ semiDiskBeta) /
        (z * (semiDiskFwdW3 z - semiDiskBeta)) =
    semiDiskExteriorMap z / z
  rw [semiDiskExteriorMap_def, show Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I) = ω_inv
    from rfl, semiDiskFwdW4_eq_one_add_div (semiDiskFwdW3_ne_semiDiskBeta hz)]
  field_simp

/-- As `z → ∞`, the derivative `deriv semiDiskExteriorMap z` tends to `(3 * √3) / 2 > 0`. -/
theorem tendsto_deriv_semiDiskExteriorMap :
    Tendsto (deriv semiDiskExteriorMap) (cocompact ℂ)
      (𝓝 ((3 * Real.sqrt 3 / 2 : ℝ) : ℂ)) := by
  let ω₃ : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
  let ω_inv : ℂ := Complex.exp (-(2 * Real.pi / 3 : ℝ) * Complex.I)
  have hβ_ne : semiDiskBeta ≠ 0 := fun h ↦ by
    have := semiDiskBeta_im_pos_aux; simp [h] at this
  have hlim_den_ne : -(2 / 3 : ℂ) * Complex.I * semiDiskBeta ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hβ_ne
  have hu_lim : Tendsto (fun z : ℂ ↦ -Complex.I * semiDiskFwdW2 z) (cocompact ℂ)
      (𝓝 (1 / 2 : ℂ)) := by
    have hinv0 : Tendsto (fun z : ℂ ↦ (semiDiskFwdW1 z)⁻¹) (cocompact ℂ) (𝓝 0) := by
      have hp := tendsto_mul_inv_semiDiskFwdW1_cocompact.mul tendsto_inv_cocompact_zero_fwd
      rw [mul_zero] at hp
      refine hp.congr' ?_
      filter_upwards [eventually_cocompact_norm_gt_fwd 1] with z hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
      field_simp
    have hw2_lim : Tendsto semiDiskFwdW2 (cocompact ℂ) (𝓝 (Complex.I / 2)) := by
      rw [show semiDiskFwdW2 = fun z ↦ (semiDiskFwdW1 z)⁻¹ + Complex.I / 2 from
        funext semiDiskFwdW2_def]
      simpa using hinv0.add_const (Complex.I / 2)
    have h := hw2_lim.const_mul (-Complex.I)
    rwa [show -Complex.I * (Complex.I / 2) = -(Complex.I ^ 2) / 2 by ring, Complex.I_sq,
      show -(-1 : ℂ) / 2 = (1 / 2 : ℂ) by norm_num] at h
  have hw3_lim : Tendsto semiDiskFwdW3 (cocompact ℂ) (𝓝 semiDiskBeta) := by
    have hsub0 : Tendsto (fun z : ℂ ↦ semiDiskFwdW3 z - semiDiskBeta) (cocompact ℂ) (𝓝 0) := by
      have hp := tendsto_mul_semiDiskFwdW3_sub_cocompact.mul tendsto_inv_cocompact_zero_fwd
      rw [mul_zero] at hp
      refine hp.congr' ?_
      filter_upwards [eventually_cocompact_norm_gt_fwd 1] with z hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
      field_simp
    simpa using hsub0.add_const semiDiskBeta
  have hcpow_lim : Tendsto
      (fun z : ℂ ↦ ω₃ * ((2 / 3 : ℂ) * (-Complex.I * semiDiskFwdW2 z) ^ ((2 / 3 : ℂ) - 1)))
      (cocompact ℂ) (𝓝 ((4 / 3 : ℂ) * semiDiskBeta)) := by
    have hq := (hw3_lim.div hu_lim (by norm_num)).const_mul (2 / 3 : ℂ)
    rw [show (2 / 3 : ℂ) * (semiDiskBeta / (1 / 2 : ℂ)) = (4 / 3 : ℂ) * semiDiskBeta by ring] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_cocompact_notMem_rightHalfDisk] with z hz
    have hu_ne : -Complex.I * semiDiskFwdW2 z ≠ 0 := Complex.slitPlane_ne_zero
      (neg_I_mul_mem_slitPlane_of_not_fourthQuadrant (not_fourthQuadrant_semiDiskFwdW2 hz))
    change (2 / 3 : ℂ) * (semiDiskFwdW3 z / (-Complex.I * semiDiskFwdW2 z)) =
      ω₃ * ((2 / 3 : ℂ) * (-Complex.I * semiDiskFwdW2 z) ^ ((2 / 3 : ℂ) - 1))
    rw [Complex.cpow_sub _ _ hu_ne, Complex.cpow_one, semiDiskFwdW3_def,
      show Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) = ω₃ from rfl]
    ring
  have hsq1 : Tendsto (fun z : ℂ ↦ 2 * Complex.I * (z * (semiDiskFwdW1 z)⁻¹) ^ 2)
      (cocompact ℂ) (𝓝 (Complex.I / 2)) := by
    have hp := (tendsto_mul_inv_semiDiskFwdW1_cocompact.pow 2).const_mul (2 * Complex.I)
    rwa [show 2 * Complex.I * (1 / 2 : ℂ) ^ 2 = Complex.I / 2 by ring] at hp
  have hnum := (hcpow_lim.mul hsq1).const_mul
    (ω_inv * (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta)))
  have hden := tendsto_mul_semiDiskFwdW3_sub_cocompact.pow 2
  have hquot := hnum.div hden (pow_ne_zero 2 hlim_den_ne)
  have hconst : (ω_inv * -(semiDiskBeta - starRingEnd ℂ semiDiskBeta) *
      (((4 / 3 : ℂ) * semiDiskBeta) * (Complex.I / 2))) /
      (-(2 / 3 : ℂ) * Complex.I * semiDiskBeta) ^ 2 =
      ((3 * Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    have hsimp : (ω_inv * -(semiDiskBeta - starRingEnd ℂ semiDiskBeta) *
        (((4 / 3 : ℂ) * semiDiskBeta) * (Complex.I / 2))) /
        (-(2 / 3 : ℂ) * Complex.I * semiDiskBeta) ^ 2 =
        ω_inv * (semiDiskBeta - starRingEnd ℂ semiDiskBeta) /
          (-(2 / 3 : ℂ) * Complex.I * semiDiskBeta) := by
      have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp; ring
    rw [hsimp]
    exact fwd_limit_const_identity
  rw [hconst] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_cocompact_notMem_rightHalfDisk,
    eventually_cocompact_norm_gt_fwd 1] with z hz hnorm
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hne1 : semiDiskFwdW1 z ≠ 0 := semiDiskFwdW1_ne_zero_of_notMem hz
  have hne3 : semiDiskFwdW3 z - semiDiskBeta ≠ 0 :=
    sub_ne_zero.mpr (semiDiskFwdW3_ne_semiDiskBeta hz)
  rw [(hasDerivAt_semiDiskExteriorMap hz).deriv]
  change (ω_inv * -(semiDiskBeta - starRingEnd ℂ semiDiskBeta) *
      ((ω₃ * ((2 / 3 : ℂ) * (-Complex.I * semiDiskFwdW2 z) ^ ((2 / 3 : ℂ) - 1))) *
        (2 * Complex.I * (z * (semiDiskFwdW1 z)⁻¹) ^ 2))) /
      (z * (semiDiskFwdW3 z - semiDiskBeta)) ^ 2 = _
  dsimp only [ω₃, ω_inv]
  field_simp

end Papers.arxiv_2302_06406
