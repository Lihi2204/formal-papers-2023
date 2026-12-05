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

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Polynomial Approximation of `1 / z` on the Right Half-Disk

This module formalizes the geometric polynomial approximation rates on the right half-disk
`rightHalfDisk = {z ∈ ℂ | 1/2 ≤ z.re ∧ ‖z - 1/2‖ ≤ 1/2}` via the explicit inverse exterior
conformal mapping `semiDiskExteriorInv` and its Faber polynomials `semiDiskFaberPoly`.

## Main declarations

* `rightHalfDisk`, `openRightHalfDisk`: the closed and open right halves of the disk centered at
  `1/2` with radius `1/2`.
* `semiDiskBeta`, `semiDiskW4`, `semiDiskW3`, `semiDiskW2`, `semiDiskW1`, `semiDiskExteriorInv`:
  the five-step inverse exterior Riemann map from `{ζ : ℂ | 1 < ‖ζ‖}` to `ℂ \ rightHalfDisk`.
* `differentiableOn_semiDiskExteriorInv`, `semiDiskExteriorInv_notMem_rightHalfDisk`,
  `semiDiskExteriorInv_eq_zero_iff`, `deriv_semiDiskExteriorInv_neg_two_ne_zero`,
  `tendsto_semiDiskExteriorInv_div_id`, `tendsto_deriv_semiDiskExteriorInv`: holomorphy,
  exterior-mapping property, unique zero at `ζ = -2`, simple-zero derivative condition, and
  asymptotics at infinity of `semiDiskExteriorInv`.
* `semiDiskFaberCoeff`, `semiDiskFaberPoly`: the Faber coefficients and Faber polynomials
  associated with `semiDiskExteriorInv`.
* `exists_residualPoly_bound_rightHalfDisk`: existence of residual polynomials `p` (`p(0) = 1`,
  `deg p ≤ k`) bounded by `κ * ρ ^ (-k)` on `rightHalfDisk` for every `0 < ρ < 2`.
* `exists_poly_approx_inv_rightHalfDisk`: polynomial approximation of `z⁻¹` on `rightHalfDisk`
  with uniform error `O(ρ ^ (-k))` for every `0 < ρ < 2` under standard Lean axioms.

## Source correspondence

* `\label{lmm:apdx-proof:pd-track:polappr}` (`arXiv:2302.06406`, `src/apdx-pdta.tex`) —
  `exists_poly_approx_inv_rightHalfDisk` and `exists_residualPoly_bound_rightHalfDisk`.
* `\label{fig:apdx-proof:pd-track:conform}` (`arXiv:2302.06406`, `src/apdx-pdta.tex`) —
  `semiDiskBeta`, `semiDiskW4`, `semiDiskW3`, `semiDiskW2`, `semiDiskW1`, `semiDiskExteriorInv`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2302_06406

/-! ### The right half-disk -/

/-- The right half of the closed disk centered at `1/2` with radius `1/2`:
`D_{0.5,+} = {z ∈ ℂ | 1/2 ≤ z.re ∧ ‖z - 1/2‖ ≤ 1/2}`. -/
def rightHalfDisk : Set ℂ :=
  {z : ℂ | (1 / 2 : ℝ) ≤ z.re ∧ ‖z - (1 / 2 : ℂ)‖ ≤ 1 / 2}

/-- Unfolding identity for `rightHalfDisk`. -/
theorem rightHalfDisk_def :
    rightHalfDisk = {z : ℂ | (1 / 2 : ℝ) ≤ z.re ∧ ‖z - (1 / 2 : ℂ)‖ ≤ 1 / 2} := by rfl

/-- Membership characterization for `rightHalfDisk`. -/
@[simp, grind =] theorem mem_rightHalfDisk {z : ℂ} :
    z ∈ rightHalfDisk ↔ (1 / 2 : ℝ) ≤ z.re ∧ ‖z - (1 / 2 : ℂ)‖ ≤ 1 / 2 := by rfl

/-- The open right half-disk `{z ∈ ℂ | 1/2 < z.re ∧ ‖z - 1/2‖ < 1/2}`. -/
def openRightHalfDisk : Set ℂ :=
  {z : ℂ | (1 / 2 : ℝ) < z.re ∧ ‖z - (1 / 2 : ℂ)‖ < 1 / 2}

/-- Unfolding identity for `openRightHalfDisk`. -/
theorem openRightHalfDisk_def :
    openRightHalfDisk = {z : ℂ | (1 / 2 : ℝ) < z.re ∧ ‖z - (1 / 2 : ℂ)‖ < 1 / 2} := by rfl

/-- Membership characterization for `openRightHalfDisk`. -/
@[simp, grind =] theorem mem_openRightHalfDisk {z : ℂ} :
    z ∈ openRightHalfDisk ↔ (1 / 2 : ℝ) < z.re ∧ ‖z - (1 / 2 : ℂ)‖ < 1 / 2 := by rfl

/-- Every point of `openRightHalfDisk` belongs to `rightHalfDisk`. -/
theorem openRightHalfDisk_subset_rightHalfDisk :
    openRightHalfDisk ⊆ rightHalfDisk := fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩

/-- The center `1/2` belongs to `rightHalfDisk`. -/
theorem half_mem_rightHalfDisk : (1 / 2 : ℂ) ∈ rightHalfDisk := by
  simp [mem_rightHalfDisk]

/-- Every element of `rightHalfDisk` has norm at least `1/2`. -/
theorem half_le_norm_of_mem_rightHalfDisk {z : ℂ} (hz : z ∈ rightHalfDisk) :
    (1 / 2 : ℝ) ≤ ‖z‖ :=
  hz.1.trans (Complex.re_le_norm z)

/-- The origin does not lie in `rightHalfDisk`. -/
theorem zero_notMem_rightHalfDisk : (0 : ℂ) ∉ rightHalfDisk := by
  intro h
  have := half_le_norm_of_mem_rightHalfDisk h
  norm_num at this

/-- The right half-disk `rightHalfDisk` is compact. -/
theorem isCompact_rightHalfDisk : IsCompact rightHalfDisk := by
  have hsub : rightHalfDisk ⊆ closedBall (1 / 2 : ℂ) (1 / 2) := fun z hz ↦ by
    simpa [mem_closedBall, dist_eq_norm] using hz.2
  have hclosed : IsClosed rightHalfDisk :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  exact (isCompact_closedBall (1 / 2 : ℂ) (1 / 2)).of_isClosed_subset hclosed hsub

/-! ### Explicit inverse exterior conformal mapping -/

/-- The Möbius pole parameter `β = 2^(-2/3) * exp(i π / 3) = (i / 2)^(2/3)` of the exterior
conformal map of `rightHalfDisk`. -/
noncomputable def semiDiskBeta : ℂ :=
  ((2 : ℝ) ^ (-(2 : ℝ) / 3) : ℝ) * Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)

/-- Unfolding identity for `semiDiskBeta`. -/
theorem semiDiskBeta_def :
    semiDiskBeta =
      ((2 : ℝ) ^ (-(2 : ℝ) / 3) : ℝ) * Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  rfl

/-- Inverse rotation `w₄(ζ) = exp(2πi / 3) * ζ`. -/
noncomputable def semiDiskW4 (ζ : ℂ) : ℂ :=
  Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) * ζ

/-- Unfolding identity for `semiDiskW4`. -/
theorem semiDiskW4_def (ζ : ℂ) :
    semiDiskW4 ζ = Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) * ζ := by
  rfl

/-- The rotation `semiDiskW4` preserves complex norms. -/
@[simp, grind =]
theorem norm_semiDiskW4 (ζ : ℂ) : ‖semiDiskW4 ζ‖ = ‖ζ‖ := by
  rw [semiDiskW4_def, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Inverse Cayley-type Möbius map `w₃(ζ) = (w₄(ζ) * β - conj β) / (w₄(ζ) - 1)` from the exterior
of the unit disk onto the open upper half-plane. -/
noncomputable def semiDiskW3 (ζ : ℂ) : ℂ :=
  (semiDiskW4 ζ * semiDiskBeta - starRingEnd ℂ semiDiskBeta) / (semiDiskW4 ζ - 1)

/-- Unfolding identity for `semiDiskW3`. -/
theorem semiDiskW3_def (ζ : ℂ) :
    semiDiskW3 ζ =
      (semiDiskW4 ζ * semiDiskBeta - starRingEnd ℂ semiDiskBeta) / (semiDiskW4 ζ - 1) := by
  rfl

/-- Principal fractional power `w₂(ζ) = w₃(ζ) ^ (3/2)` unfolding the upper half-plane onto the
complement of the closed fourth quadrant. -/
noncomputable def semiDiskW2 (ζ : ℂ) : ℂ :=
  semiDiskW3 ζ ^ (3 / 2 : ℂ)

/-- Unfolding identity for `semiDiskW2`. -/
theorem semiDiskW2_def (ζ : ℂ) : semiDiskW2 ζ = semiDiskW3 ζ ^ (3 / 2 : ℂ) := by
  rfl

/-- Shifted reciprocal `w₁(ζ) = (w₂(ζ) - i / 2)⁻¹`. -/
noncomputable def semiDiskW1 (ζ : ℂ) : ℂ :=
  (semiDiskW2 ζ - Complex.I / 2)⁻¹

/-- Unfolding identity for `semiDiskW1`. -/
theorem semiDiskW1_def (ζ : ℂ) : semiDiskW1 ζ = (semiDiskW2 ζ - Complex.I / 2)⁻¹ := by
  rfl

/-- The explicit inverse exterior Riemann map `ψ(ζ) = (w₁(ζ) + 1 - i) / 2` sending
`{ζ : ℂ | 1 < ‖ζ‖}` into `ℂ \ rightHalfDisk`. -/
noncomputable def semiDiskExteriorInv (ζ : ℂ) : ℂ :=
  (semiDiskW1 ζ + 1 - Complex.I) / 2

/-- Unfolding identity for `semiDiskExteriorInv`. -/
theorem semiDiskExteriorInv_def (ζ : ℂ) :
    semiDiskExteriorInv ζ = (semiDiskW1 ζ + 1 - Complex.I) / 2 := by
  rfl

/-! ### Algebraic and branch lemmas for `semiDiskExteriorInv` -/

private lemma two_rpow_neg_two_div_three_pos : (0 : ℝ) < (2 : ℝ) ^ (-(2 : ℝ) / 3) :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma two_rpow_neg_two_div_three_rpow_three_div_two :
    ((2 : ℝ) ^ (-(2 : ℝ) / 3)) ^ (3 / 2 : ℝ) = 1 / 2 := by
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma cpow_three_div_two_of_polar {r θ : ℝ} (hr : 0 < r)
    (hθ₁ : -Real.pi < θ) (hθ₂ : θ ≤ Real.pi) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (3 / 2 : ℂ) =
      ((r ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (((3 * θ / 2 : ℝ) : ℂ) * Complex.I) := by
  have hne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hexp : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  have him₁ : -Real.pi < ((Real.log r : ℂ) + (θ : ℂ) * Complex.I).im := by
    simpa using hθ₁
  have him₂ : ((Real.log r : ℂ) + (θ : ℂ) * Complex.I).im ≤ Real.pi := by
    simpa using hθ₂
  rw [Complex.cpow_def_of_ne_zero hne, hexp, Complex.log_exp him₁ him₂]
  have hsplit : ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) * (3 / 2 : ℂ) =
      ((Real.log r * (3 / 2 : ℝ) : ℝ) : ℂ) + ((3 * θ / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr]

private lemma arg_pos_and_lt_pi_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    0 < w.arg ∧ w.arg < Real.pi := by
  have h0 : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw.le
  have hne : w.arg ≠ 0 := fun h ↦ hw.ne' (Complex.arg_eq_zero_iff.mp h).2
  exact ⟨lt_of_le_of_ne h0 hne.symm, Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')⟩

private lemma cpow_three_div_two_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    w ^ (3 / 2 : ℂ) =
      ((‖w‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (((3 * w.arg / 2 : ℝ) : ℂ) * Complex.I) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  obtain ⟨_, hargπ⟩ := arg_pos_and_lt_pi_of_im_pos hw
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  exact cpow_three_div_two_of_polar hnorm (by linarith [Real.pi_pos]) hargπ.le

private lemma injOn_cpow_three_div_two_upperHalfPlane :
    InjOn (fun w : ℂ ↦ w ^ (3 / 2 : ℂ)) {w : ℂ | 0 < w.im} := by
  intro w₁ hw₁ w₂ hw₂ heq
  rw [mem_ofPred_eq] at hw₁ hw₂
  dsimp only at heq
  have hw₁0 : 0 < ‖w₁‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hw₁
  have hw₂0 : 0 < ‖w₂‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hw₂
  rw [cpow_three_div_two_of_im_pos hw₁, cpow_three_div_two_of_im_pos hw₂] at heq
  have hnorm_pow : ‖w₁‖ ^ (3 / 2 : ℝ) = ‖w₂‖ ^ (3 / 2 : ℝ) := by
    have hn := congr_arg norm heq
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hn
    exact hn
  have hnorm : ‖w₁‖ = ‖w₂‖ := by
    have h := congr_arg (fun t : ℝ ↦ t ^ (2 / 3 : ℝ)) hnorm_pow
    rw [← Real.rpow_mul hw₁0.le, ← Real.rpow_mul hw₂0.le] at h
    norm_num at h
    exact h
  have hr_ne : (((‖w₁‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hw₁0 _).ne'
  rw [← hnorm] at heq
  have hexp : Complex.exp (((3 * w₁.arg / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((3 * w₂.arg / 2 : ℝ) : ℂ) * Complex.I) :=
    mul_left_cancel₀ hr_ne heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : 3 * w₁.arg / 2 = 3 * w₂.arg / 2 + (k : ℝ) * (2 * Real.pi) := by
    simpa using congr_arg Complex.im hk
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨ha₁, hb₁⟩ := arg_pos_and_lt_pi_of_im_pos hw₁
  obtain ⟨ha₂, hb₂⟩ := arg_pos_and_lt_pi_of_im_pos hw₂
  have hk_lt : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := by
    constructor <;> nlinarith
  have hk0 : k = 0 := by
    have h₁ : (-1 : ℤ) < k := by exact_mod_cast hk_lt.1
    have h₂ : k < (1 : ℤ) := by exact_mod_cast hk_lt.2
    omega
  subst hk0
  have harg : w₁.arg = w₂.arg := by linarith
  exact Complex.ext_norm_arg_iff.mpr ⟨hnorm, harg⟩

private lemma not_fourthQuadrant_cpow_three_div_two {w : ℂ} (hw : 0 < w.im) :
    ¬ (0 ≤ (w ^ (3 / 2 : ℂ)).re ∧ (w ^ (3 / 2 : ℂ)).im ≤ 0) := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hw
  have hr : 0 < ‖w‖ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hw0 _
  obtain ⟨ha, hb⟩ := arg_pos_and_lt_pi_of_im_pos hw
  set φ : ℝ := 3 * w.arg / 2
  have hφ0 : 0 < φ := by positivity
  have hφ3 : φ < 3 * Real.pi / 2 := by dsimp [φ]; linarith
  have hre_eq : (w ^ (3 / 2 : ℂ)).re = ‖w‖ ^ (3 / 2 : ℝ) * Real.cos φ := by
    rw [cpow_three_div_two_of_im_pos hw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him_eq : (w ^ (3 / 2 : ℂ)).im = ‖w‖ ^ (3 / 2 : ℝ) * Real.sin φ := by
    rw [cpow_three_div_two_of_im_pos hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rintro ⟨hre, him⟩
  rw [hre_eq] at hre
  rw [him_eq] at him
  rcases lt_or_ge φ Real.pi with hlt | hge
  · have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hlt
    linarith [mul_pos hr hsin]
  · have hcos_pos : 0 < Real.cos (φ - Real.pi) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]
    have hcos_neg : Real.cos φ < 0 := by
      have heq : φ = (φ - Real.pi) + Real.pi := by ring
      rw [heq, Real.cos_add_pi]
      linarith
    nlinarith [mul_neg_of_pos_of_neg hr hcos_neg]

private lemma semiDiskBeta_re_im :
    semiDiskBeta.re = (2 : ℝ) ^ (-(2 : ℝ) / 3) * (1 / 2) ∧
      semiDiskBeta.im = (2 : ℝ) ^ (-(2 : ℝ) / 3) * (Real.sqrt 3 / 2) := by
  rw [semiDiskBeta_def, Complex.exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]
  constructor <;> simp

private lemma semiDiskBeta_im_pos : 0 < semiDiskBeta.im := by
  rw [semiDiskBeta_re_im.2]
  exact mul_pos two_rpow_neg_two_div_three_pos (by positivity)

private lemma semiDiskBeta_mem_slitPlane : semiDiskBeta ∈ Complex.slitPlane :=
  Or.inr semiDiskBeta_im_pos.ne'

private lemma semiDiskBeta_ne_zero : semiDiskBeta ≠ 0 :=
  Complex.slitPlane_ne_zero semiDiskBeta_mem_slitPlane

private lemma semiDiskBeta_sub_conj :
    semiDiskBeta - starRingEnd ℂ semiDiskBeta =
      (((2 : ℝ) ^ (-(2 : ℝ) / 3) * Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [semiDiskBeta_re_im.1]
  · simp [semiDiskBeta_re_im.2]
    ring

private lemma semiDiskBeta_sub_conj_ne_zero :
    semiDiskBeta - starRingEnd ℂ semiDiskBeta ≠ 0 := by
  rw [semiDiskBeta_sub_conj]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
  exact (mul_pos two_rpow_neg_two_div_three_pos (by positivity)).ne'

private lemma semiDiskBeta_cpow_three_div_two :
    semiDiskBeta ^ (3 / 2 : ℂ) = Complex.I / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [semiDiskBeta_def,
    cpow_three_div_two_of_polar two_rpow_neg_two_div_three_pos (by linarith) (by linarith),
    two_rpow_neg_two_div_three_rpow_three_div_two]
  have hangle : (3 * (Real.pi / 3) / 2 : ℝ) = Real.pi / 2 := by ring
  rw [hangle, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num
  ring

private lemma semiDiskBeta_mul_omega :
    semiDiskBeta * Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) =
      -(((2 : ℝ) ^ (-(2 : ℝ) / 3) : ℝ) : ℂ) := by
  rw [semiDiskBeta_def, mul_assoc, ← Complex.exp_add]
  have hsum : ((Real.pi / 3 : ℝ) : ℂ) * Complex.I + ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsum, Complex.exp_pi_mul_I]
  ring

private lemma semiDiskW4_ne_one_of_one_lt_norm {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    semiDiskW4 ζ ≠ 1 := by
  intro h
  have hn := congr_arg norm h
  rw [norm_semiDiskW4, norm_one] at hn
  linarith

private lemma semiDiskW3_eq_add_div {ζ : ℂ} (hne : semiDiskW4 ζ ≠ 1) :
    semiDiskW3 ζ =
      semiDiskBeta + (semiDiskBeta - starRingEnd ℂ semiDiskBeta) / (semiDiskW4 ζ - 1) := by
  have hsub : semiDiskW4 ζ - 1 ≠ 0 := sub_ne_zero.mpr hne
  rw [semiDiskW3_def]
  field_simp
  ring

private lemma semiDiskW3_ne_semiDiskBeta {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    semiDiskW3 ζ ≠ semiDiskBeta := by
  have hne := semiDiskW4_ne_one_of_one_lt_norm hζ
  rw [semiDiskW3_eq_add_div hne]
  intro h
  have h0 : (semiDiskBeta - starRingEnd ℂ semiDiskBeta) / (semiDiskW4 ζ - 1) = 0 := by
    linear_combination h
  exact div_ne_zero semiDiskBeta_sub_conj_ne_zero (sub_ne_zero.mpr hne) h0

/-- Imaginary part of `semiDiskW3 ζ` in terms of `‖ζ‖ ^ 2 - 1`. -/
theorem im_semiDiskW3 (ζ : ℂ) :
    (semiDiskW3 ζ).im = (‖ζ‖ ^ 2 - 1) * semiDiskBeta.im / ‖semiDiskW4 ζ - 1‖ ^ 2 := by
  set u := semiDiskW4 ζ
  have hu_sq : u.re ^ 2 + u.im ^ 2 = ‖ζ‖ ^ 2 := by
    have hns := Complex.normSq_eq_norm_sq u
    rw [Complex.normSq_apply, norm_semiDiskW4] at hns
    linear_combination hns
  rw [semiDiskW3_def, Complex.div_im, Complex.normSq_eq_norm_sq]
  have hnum : (u * semiDiskBeta - starRingEnd ℂ semiDiskBeta).im * (u - 1).re -
      (u * semiDiskBeta - starRingEnd ℂ semiDiskBeta).re * (u - 1).im =
        (u.re ^ 2 + u.im ^ 2 - 1) * semiDiskBeta.im := by
    simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  rw [← sub_div, hnum, hu_sq]

private lemma im_semiDiskW3_pos {ζ : ℂ} (hζ : 1 < ‖ζ‖) : 0 < (semiDiskW3 ζ).im := by
  rw [im_semiDiskW3]
  have hnum : 0 < ‖ζ‖ ^ 2 - 1 := by nlinarith
  have hden : 0 < ‖semiDiskW4 ζ - 1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (semiDiskW4_ne_one_of_one_lt_norm hζ)))
  exact div_pos (mul_pos hnum semiDiskBeta_im_pos) hden

private lemma semiDiskW3_mem_slitPlane {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    semiDiskW3 ζ ∈ Complex.slitPlane :=
  Or.inr (im_semiDiskW3_pos hζ).ne'

private lemma semiDiskW2_ne_I_div_two {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    semiDiskW2 ζ ≠ Complex.I / 2 := by
  rw [semiDiskW2_def, ← semiDiskBeta_cpow_three_div_two]
  intro h
  exact semiDiskW3_ne_semiDiskBeta hζ
    (injOn_cpow_three_div_two_upperHalfPlane (im_semiDiskW3_pos hζ) semiDiskBeta_im_pos h)

/-! ### Main conformal-map properties -/

private lemma hasDerivAt_semiDiskExteriorInv {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    HasDerivAt semiDiskExteriorInv
      (-((semiDiskW2 ζ - Complex.I / 2) ^ 2)⁻¹ *
        ((3 / 2 : ℂ) * semiDiskW3 ζ ^ ((3 / 2 : ℂ) - 1) *
          (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta) *
            Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) /
              (semiDiskW4 ζ - 1) ^ 2)) / 2) ζ := by
  let ω : ℂ := Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)
  have hne4 : semiDiskW4 ζ - 1 ≠ 0 := sub_ne_zero.mpr (semiDiskW4_ne_one_of_one_lt_norm hζ)
  have hd4 : HasDerivAt semiDiskW4 ω ζ := by
    rw [show semiDiskW4 = fun z ↦ ω * z from funext semiDiskW4_def]
    simpa [mul_one] using (hasDerivAt_id ζ).const_mul ω
  have hopen4 : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hd3_aux : HasDerivAt
      (fun z ↦ semiDiskBeta + (semiDiskBeta - starRingEnd ℂ semiDiskBeta) * (semiDiskW4 z - 1)⁻¹)
      (0 + (semiDiskBeta - starRingEnd ℂ semiDiskBeta) * (-ω / (semiDiskW4 ζ - 1) ^ 2)) ζ :=
    (hasDerivAt_const ζ semiDiskBeta).add
      (((hd4.sub_const 1).inv hne4).const_mul (semiDiskBeta - starRingEnd ℂ semiDiskBeta))
  have hd3 : HasDerivAt semiDiskW3
      (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta) * ω / (semiDiskW4 ζ - 1) ^ 2) ζ := by
    refine (hd3_aux.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [hopen4.mem_nhds hζ] with z hz
    rw [semiDiskW3_eq_add_div (semiDiskW4_ne_one_of_one_lt_norm hz), div_eq_mul_inv]
  have hd2 : HasDerivAt semiDiskW2
      ((3 / 2 : ℂ) * semiDiskW3 ζ ^ ((3 / 2 : ℂ) - 1) *
        (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta) * ω / (semiDiskW4 ζ - 1) ^ 2)) ζ := by
    rw [show semiDiskW2 = fun z ↦ semiDiskW3 z ^ (3 / 2 : ℂ) from funext semiDiskW2_def]
    have hcp := (hd3.hasFDerivAt.cpow (hasDerivAt_const ζ (3 / 2 : ℂ)).hasFDerivAt
      (semiDiskW3_mem_slitPlane hζ)).hasDerivAt
    refine hcp.congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_zero, add_zero, one_mul]
  have hne2 : semiDiskW2 ζ - Complex.I / 2 ≠ 0 := sub_ne_zero.mpr (semiDiskW2_ne_I_div_two hζ)
  have hd1 : HasDerivAt semiDiskW1
      (-((semiDiskW2 ζ - Complex.I / 2) ^ 2)⁻¹ *
        ((3 / 2 : ℂ) * semiDiskW3 ζ ^ ((3 / 2 : ℂ) - 1) *
          (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta) * ω / (semiDiskW4 ζ - 1) ^ 2))) ζ := by
    rw [show semiDiskW1 = fun z ↦ (semiDiskW2 z - Complex.I / 2)⁻¹ from funext semiDiskW1_def]
    have hinv := (hd2.sub_const (Complex.I / 2)).inv hne2
    refine hinv.congr_deriv ?_
    field_simp
  rw [show semiDiskExteriorInv = fun z ↦ (semiDiskW1 z + 1 - Complex.I) / 2 from
    funext semiDiskExteriorInv_def]
  exact ((hd1.add_const 1).sub_const Complex.I).div_const 2

/-- The inverse exterior conformal map `semiDiskExteriorInv` is complex differentiable on the
exterior `{ζ : ℂ | 1 < ‖ζ‖}` of the closed unit disk. -/
theorem differentiableOn_semiDiskExteriorInv :
    DifferentiableOn ℂ semiDiskExteriorInv {ζ : ℂ | 1 < ‖ζ‖} := fun _ hζ ↦
  (hasDerivAt_semiDiskExteriorInv hζ).differentiableAt.differentiableWithinAt

/-- Every point in `{ζ : ℂ | 1 < ‖ζ‖}` is mapped by `semiDiskExteriorInv` outside
`rightHalfDisk`. -/
theorem semiDiskExteriorInv_notMem_rightHalfDisk {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    semiDiskExteriorInv ζ ∉ rightHalfDisk := by
  intro hz
  rw [mem_rightHalfDisk] at hz
  set w₂ := semiDiskW2 ζ
  set w₁ := semiDiskW1 ζ
  have hw₂_ne : w₂ - Complex.I / 2 ≠ 0 := sub_ne_zero.mpr (semiDiskW2_ne_I_div_two hζ)
  have hw₁_def : w₁ = (w₂ - Complex.I / 2)⁻¹ := semiDiskW1_def ζ
  have hw₁_ne : w₁ ≠ 0 := by
    rw [hw₁_def]
    exact inv_ne_zero hw₂_ne
  have hw₂_eq : w₂ = w₁⁻¹ + Complex.I / 2 := by
    rw [hw₁_def, inv_inv]
    ring
  have hw₁_z : w₁ = 2 * semiDiskExteriorInv ζ - 1 + Complex.I := by
    rw [semiDiskExteriorInv_def]
    ring
  have hre₁ : 0 ≤ w₁.re := by
    have h : w₁.re = 2 * (semiDiskExteriorInv ζ).re - 1 := by
      rw [hw₁_z]
      simp
    linarith [hz.1]
  have hnorm₁ : ‖w₁ - Complex.I‖ ≤ 1 := by
    have hsub : w₁ - Complex.I = 2 * (semiDiskExteriorInv ζ - (1 / 2 : ℂ)) := by
      rw [hw₁_z]
      ring
    rw [hsub, norm_mul, Complex.norm_ofNat]
    linarith [hz.2]
  have hsq₁ : w₁.re ^ 2 + w₁.im ^ 2 ≤ 2 * w₁.im := by
    have hnsq : Complex.normSq (w₁ - Complex.I) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (w₁ - Complex.I)]
    rw [Complex.normSq_apply] at hnsq
    simp only [Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im] at hnsq
    nlinarith
  have hnsq_pos : 0 < Complex.normSq w₁ := Complex.normSq_pos.mpr hw₁_ne
  have hnsq_def : Complex.normSq w₁ = w₁.re ^ 2 + w₁.im ^ 2 := by
    rw [Complex.normSq_apply, sq, sq]
  have hw₂_re : 0 ≤ w₂.re := by
    rw [hw₂_eq]
    simp only [Complex.add_re, Complex.inv_re, Complex.div_ofNat_re, Complex.I_re, zero_div,
      add_zero]
    exact div_nonneg hre₁ hnsq_pos.le
  have hw₂_im : w₂.im ≤ 0 := by
    rw [hw₂_eq]
    simp only [Complex.add_im, Complex.inv_im, Complex.div_ofNat_im, Complex.I_im]
    have hcomb : -w₁.im / Complex.normSq w₁ + 1 / 2 =
        (Complex.normSq w₁ - 2 * w₁.im) / (2 * Complex.normSq w₁) := by
      have hne0 : Complex.normSq w₁ ≠ 0 := hnsq_pos.ne'
      field_simp
      ring
    rw [hcomb]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact not_fourthQuadrant_cpow_three_div_two (im_semiDiskW3_pos hζ) ⟨hw₂_re, hw₂_im⟩

/-- On `{ζ : ℂ | 1 < ‖ζ‖}`, `semiDiskExteriorInv ζ = 0` holds if and only if `ζ = -2`. -/
theorem semiDiskExteriorInv_eq_zero_iff {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    semiDiskExteriorInv ζ = 0 ↔ ζ = -2 := by
  let c₀ : ℝ := (2 : ℝ) ^ (-(2 : ℝ) / 3)
  let ω : ℂ := Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)
  let γ : ℂ := (c₀ : ℂ) * ω
  have hc₀_pos : 0 < c₀ := two_rpow_neg_two_div_three_pos
  have hω_val : ω = (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    have hangle : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    dsimp only [ω]
    rw [hangle, Complex.exp_ofReal_mul_I, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  have hγ_val : γ = (c₀ : ℂ) * ((-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [γ]
    rw [hω_val]
  have hγ_im : 0 < γ.im := by
    rw [hγ_val]
    have him : (((c₀ : ℂ) * ((-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I))).im =
        c₀ * (Real.sqrt 3 / 2) := by
      simp
    rw [him]
    exact mul_pos hc₀_pos (by positivity)
  have hγ_cpow : γ ^ (3 / 2 : ℂ) = (-1 / 2 : ℂ) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [γ, ω]
    rw [cpow_three_div_two_of_polar hc₀_pos (by linarith) (by linarith),
      two_rpow_neg_two_div_three_rpow_three_div_two]
    have hangle : (3 * (2 * Real.pi / 3) / 2 : ℝ) = Real.pi := by ring
    rw [hangle, Complex.exp_pi_mul_I]
    norm_num
  have hγ_sub : γ - semiDiskBeta = -(c₀ : ℂ) := by
    have hβ_val : semiDiskBeta =
        (c₀ : ℂ) * ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [semiDiskBeta_def, Complex.exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]
      dsimp only [c₀]
      push_cast
      ring
    rw [hγ_val, hβ_val]
    ring
  have hstep1 : semiDiskExteriorInv ζ = 0 ↔ semiDiskW2 ζ = -1 / 2 := by
    rw [semiDiskExteriorInv_def, semiDiskW1_def]
    have hne : semiDiskW2 ζ - Complex.I / 2 ≠ 0 := sub_ne_zero.mpr (semiDiskW2_ne_I_div_two hζ)
    constructor
    · intro h
      have h1 : (semiDiskW2 ζ - Complex.I / 2)⁻¹ = -1 + Complex.I := by linear_combination 2 * h
      have h2 : (semiDiskW2 ζ - Complex.I / 2)⁻¹ * (semiDiskW2 ζ - Complex.I / 2) =
          (-1 + Complex.I) * (semiDiskW2 ζ - Complex.I / 2) :=
        congr_arg (fun z : ℂ ↦ z * (semiDiskW2 ζ - Complex.I / 2)) h1
      rw [inv_mul_cancel₀ hne] at h2
      have h3 : (-1 - Complex.I) * 1 =
          (-1 - Complex.I) * ((-1 + Complex.I) * (semiDiskW2 ζ - Complex.I / 2)) :=
        congr_arg (fun z : ℂ ↦ (-1 - Complex.I) * z) h2
      have hI : (-1 - Complex.I) * (-1 + Complex.I) = (2 : ℂ) := by
        calc (-1 - Complex.I) * (-1 + Complex.I) = 1 - Complex.I ^ 2 := by ring
          _ = 2 := by rw [Complex.I_sq]; norm_num
      rw [← mul_assoc, hI] at h3
      linear_combination -h3 / 2
    · intro h
      rw [h]
      have hcalc : (-1 / 2 - Complex.I / 2 : ℂ)⁻¹ = -1 + Complex.I := by
        have hmul : (-1 / 2 - Complex.I / 2 : ℂ) * (-1 + Complex.I) = 1 := by
          calc (-1 / 2 - Complex.I / 2 : ℂ) * (-1 + Complex.I)
              = (1 - Complex.I ^ 2) / 2 := by ring
            _ = 1 := by rw [Complex.I_sq]; norm_num
        exact inv_eq_of_mul_eq_one_right hmul
      rw [hcalc]
      ring
  have hstep2 : semiDiskW2 ζ = -1 / 2 ↔ semiDiskW3 ζ = γ := by
    rw [semiDiskW2_def, ← hγ_cpow]
    exact ⟨fun h ↦ injOn_cpow_three_div_two_upperHalfPlane (im_semiDiskW3_pos hζ) hγ_im h,
      fun h ↦ by rw [h]⟩
  have hstep3 : semiDiskW3 ζ = γ ↔ ζ = -2 := by
    have hne4 : semiDiskW4 ζ - 1 ≠ 0 := sub_ne_zero.mpr (semiDiskW4_ne_one_of_one_lt_norm hζ)
    have hc₀_ne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀_pos.ne'
    have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
    rw [semiDiskW3_eq_add_div (semiDiskW4_ne_one_of_one_lt_norm hζ)]
    constructor
    · intro h
      have hdiv : (semiDiskBeta - starRingEnd ℂ semiDiskBeta) / (semiDiskW4 ζ - 1) =
          γ - semiDiskBeta := by linear_combination h
      rw [hγ_sub, semiDiskBeta_sub_conj, div_eq_iff hne4] at hdiv
      have hmul : (c₀ : ℂ) * (semiDiskW4 ζ - 1 + (Real.sqrt 3 : ℂ) * Complex.I) = 0 := by
        dsimp only [c₀] at hdiv ⊢
        push_cast at hdiv
        linear_combination hdiv
      have hw4 : semiDiskW4 ζ = 1 - (Real.sqrt 3 : ℂ) * Complex.I := by
        have := (mul_eq_zero.mp hmul).resolve_left hc₀_ne
        linear_combination this
      have hw4_neg2 : ω * (-2 : ℂ) = 1 - (Real.sqrt 3 : ℂ) * Complex.I := by
        rw [hω_val]
        push_cast
        ring
      rw [semiDiskW4_def, show Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) = ω from rfl,
        ← hw4_neg2] at hw4
      exact mul_left_cancel₀ hω_ne hw4
    · rintro rfl
      have hw4_neg2 : semiDiskW4 (-2) - 1 = -(Real.sqrt 3 : ℂ) * Complex.I := by
        rw [semiDiskW4_def, show Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) = ω from rfl,
          hω_val]
        push_cast
        ring
      have hsqrt_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
      rw [hw4_neg2, semiDiskBeta_sub_conj]
      have hquot : (((c₀ * Real.sqrt 3 : ℝ) : ℂ) * Complex.I) /
          (-(Real.sqrt 3 : ℂ) * Complex.I) = -(c₀ : ℂ) := by
        push_cast
        field_simp
      dsimp only [c₀] at hquot
      rw [hquot]
      linear_combination -hγ_sub
  exact hstep1.trans (hstep2.trans hstep3)

/-- The point `ζ = -2` maps to the origin under `semiDiskExteriorInv`. -/
@[simp, grind =]
theorem semiDiskExteriorInv_neg_two : semiDiskExteriorInv (-2) = 0 :=
  (semiDiskExteriorInv_eq_zero_iff (by norm_num)).mpr rfl

/-- The derivative of `semiDiskExteriorInv` at its simple zero `ζ = -2` is nonzero. -/
theorem deriv_semiDiskExteriorInv_neg_two_ne_zero :
    deriv semiDiskExteriorInv (-2) ≠ 0 := by
  have hnorm : 1 < ‖(-2 : ℂ)‖ := by norm_num
  rw [(hasDerivAt_semiDiskExteriorInv hnorm).deriv]
  have hne2 : semiDiskW2 (-2) - Complex.I / 2 ≠ 0 := sub_ne_zero.mpr (semiDiskW2_ne_I_div_two hnorm)
  have hne4 : semiDiskW4 (-2) - 1 ≠ 0 := sub_ne_zero.mpr (semiDiskW4_ne_one_of_one_lt_norm hnorm)
  have hw3_ne : semiDiskW3 (-2) ≠ 0 := Complex.slitPlane_ne_zero (semiDiskW3_mem_slitPlane hnorm)
  have hcpow_ne : semiDiskW3 (-2) ^ ((3 / 2 : ℂ) - 1) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hw3_ne]
    exact Complex.exp_ne_zero _
  refine div_ne_zero (mul_ne_zero ?_ (mul_ne_zero ?_ ?_)) (by norm_num)
  · exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hne2))
  · exact mul_ne_zero (by norm_num) hcpow_ne
  · exact div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr semiDiskBeta_sub_conj_ne_zero) (Complex.exp_ne_zero _))
      (pow_ne_zero 2 hne4)

/-! ### Asymptotics at infinity -/

private lemma eventually_cocompact_norm_gt (R : ℝ) :
    ∀ᶠ ζ : ℂ in cocompact ℂ, R < ‖ζ‖ := by
  refine Filter.eventually_of_mem
    (Filter.mem_cocompact.mpr ⟨closedBall (0 : ℂ) R, isCompact_closedBall 0 R, Subset.rfl⟩) ?_
  intro ζ hζ
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hζ
  exact hζ

private lemma tendsto_inv_cocompact_zero :
    Tendsto (fun ζ : ℂ ↦ ζ⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

private lemma limit_const_identity :
    (3 / 2 : ℂ) * semiDiskBeta ^ ((3 / 2 : ℂ) - 1) *
      ((semiDiskBeta - starRingEnd ℂ semiDiskBeta) /
        Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)) =
      ((3 * Real.sqrt 3 / 4 : ℝ) : ℂ) := by
  let c₀ : ℝ := (2 : ℝ) ^ (-(2 : ℝ) / 3)
  let ω : ℂ := Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)
  have hc₀_ne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr two_rpow_neg_two_div_three_pos.ne'
  have hβ_ne : semiDiskBeta ≠ 0 := semiDiskBeta_ne_zero
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  rw [Complex.cpow_sub _ _ hβ_ne, Complex.cpow_one, semiDiskBeta_cpow_three_div_two,
    semiDiskBeta_sub_conj]
  have hmul : semiDiskBeta * ω = -(c₀ : ℂ) := semiDiskBeta_mul_omega
  calc (3 / 2 : ℂ) * (Complex.I / 2 / semiDiskBeta) *
        ((((c₀ * Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / ω)
      = (3 * ((c₀ : ℂ) * (Real.sqrt 3 : ℂ)) * Complex.I ^ 2) / (4 * (semiDiskBeta * ω)) := by
        push_cast
        field_simp
        ring
    _ = (-3 * (c₀ : ℂ) * (Real.sqrt 3 : ℂ)) / (-4 * (c₀ : ℂ)) := by
        rw [Complex.I_sq, hmul]
        ring
    _ = ((3 * Real.sqrt 3 / 4 : ℝ) : ℂ) := by
        push_cast
        field_simp

private lemma tendsto_mul_semiDiskW3_sub_cocompact :
    Tendsto (fun ζ : ℂ ↦ ζ * (semiDiskW3 ζ - semiDiskBeta)) (cocompact ℂ)
      (𝓝 ((semiDiskBeta - starRingEnd ℂ semiDiskBeta) /
        Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I))) := by
  let ω : ℂ := Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)
  have hden : Tendsto (fun ζ : ℂ ↦ ω - ζ⁻¹) (cocompact ℂ) (𝓝 ω) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_cocompact_zero
  have hlim := (tendsto_const_nhds (x := semiDiskBeta - starRingEnd ℂ semiDiskBeta)).div
    hden (Complex.exp_ne_zero _)
  refine hlim.congr' ?_
  filter_upwards [eventually_cocompact_norm_gt 1] with ζ hζ
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hne4 : semiDiskW4 ζ - 1 ≠ 0 := sub_ne_zero.mpr (semiDiskW4_ne_one_of_one_lt_norm hζ)
  have hden_ne : ω - ζ⁻¹ ≠ 0 := by
    intro h
    apply hne4
    rw [semiDiskW4_def, show Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) = ω from rfl,
      sub_eq_zero.mp h, inv_mul_cancel₀ hζ0, sub_self]
  change (semiDiskBeta - starRingEnd ℂ semiDiskBeta) / (ω - ζ⁻¹) =
    ζ * (semiDiskW3 ζ - semiDiskBeta)
  rw [semiDiskW3_eq_add_div (semiDiskW4_ne_one_of_one_lt_norm hζ), add_sub_cancel_left,
    semiDiskW4_def, show Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) = ω from rfl]
  field_simp

private lemma tendsto_semiDiskW3_cocompact :
    Tendsto semiDiskW3 (cocompact ℂ) (𝓝 semiDiskBeta) := by
  have hsub : Tendsto (fun ζ : ℂ ↦ semiDiskW3 ζ - semiDiskBeta) (cocompact ℂ) (𝓝 0) := by
    have hprod := tendsto_mul_semiDiskW3_sub_cocompact.mul tendsto_inv_cocompact_zero
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_cocompact_norm_gt 1] with ζ hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    field_simp
  simpa using hsub.add_const semiDiskBeta

private lemma tendsto_mul_semiDiskW2_sub_cocompact :
    Tendsto (fun ζ : ℂ ↦ ζ * (semiDiskW2 ζ - Complex.I / 2)) (cocompact ℂ)
      (𝓝 ((3 * Real.sqrt 3 / 4 : ℝ) : ℂ)) := by
  have hnhdsNE : Tendsto semiDiskW3 (cocompact ℂ) (𝓝[≠] semiDiskBeta) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_semiDiskW3_cocompact,
      (eventually_cocompact_norm_gt 1).mono fun _ hζ ↦ semiDiskW3_ne_semiDiskBeta hζ⟩
  have hd_beta : HasDerivAt (fun w : ℂ ↦ w ^ (3 / 2 : ℂ))
      ((3 / 2 : ℂ) * semiDiskBeta ^ ((3 / 2 : ℂ) - 1)) semiDiskBeta := by
    simpa [smul_eq_mul, mul_comm] using
      ((hasDerivAt_id semiDiskBeta).hasFDerivAt.cpow
        (hasDerivAt_const semiDiskBeta (3 / 2 : ℂ)).hasFDerivAt
        semiDiskBeta_mem_slitPlane).hasDerivAt
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd_beta).comp hnhdsNE
  have hprod := hslope.mul tendsto_mul_semiDiskW3_sub_cocompact
  rw [limit_const_identity] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_cocompact_norm_gt 1] with ζ hζ
  have hne : semiDiskW3 ζ - semiDiskBeta ≠ 0 := sub_ne_zero.mpr (semiDiskW3_ne_semiDiskBeta hζ)
  dsimp only [Function.comp_def, slope, vsub_eq_sub]
  rw [semiDiskBeta_cpow_three_div_two, ← semiDiskW2_def, smul_eq_mul]
  field_simp

/-- As `ζ → ∞`, the ratio `semiDiskExteriorInv ζ / ζ` tends to `2 / (3 * √3)`. -/
theorem tendsto_semiDiskExteriorInv_div_id :
    Tendsto (fun ζ ↦ semiDiskExteriorInv ζ / ζ) (cocompact ℂ)
      (𝓝 ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ)) := by
  have hpos : (0 : ℝ) < 3 * Real.sqrt 3 / 4 := by positivity
  have hne : (((3 * Real.sqrt 3 / 4 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hw1 : Tendsto (fun ζ : ℂ ↦ semiDiskW1 ζ / ζ) (cocompact ℂ)
      (𝓝 (((3 * Real.sqrt 3 / 4 : ℝ) : ℂ))⁻¹) := by
    refine (tendsto_mul_semiDiskW2_sub_cocompact.inv₀ hne).congr' ?_
    filter_upwards [eventually_cocompact_norm_gt 1] with ζ _
    rw [semiDiskW1_def, mul_inv, mul_comm, ← div_eq_mul_inv]
  have hrem : Tendsto (fun ζ : ℂ ↦ (1 - Complex.I) * ζ⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa using tendsto_inv_cocompact_zero.const_mul (1 - Complex.I)
  have hcomb := (hw1.add hrem).div_const (2 : ℂ)
  have hval : ((((3 * Real.sqrt 3 / 4 : ℝ) : ℂ))⁻¹ + 0) / 2 =
      ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) := by
    have hsqrt_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp
    ring
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_cocompact_norm_gt 1] with ζ hζ
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [semiDiskExteriorInv_def]
  field_simp
  ring

/-- As `ζ → ∞`, the derivative `deriv semiDiskExteriorInv ζ` tends to `2 / (3 * √3)`. -/
theorem tendsto_deriv_semiDiskExteriorInv :
    Tendsto (deriv semiDiskExteriorInv) (cocompact ℂ)
      (𝓝 ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ)) := by
  let ω : ℂ := Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hw2_lim : Tendsto semiDiskW2 (cocompact ℂ) (𝓝 (Complex.I / 2)) := by
    have hsub : Tendsto (fun ζ : ℂ ↦ semiDiskW2 ζ - Complex.I / 2) (cocompact ℂ) (𝓝 0) := by
      have hp := tendsto_mul_semiDiskW2_sub_cocompact.mul tendsto_inv_cocompact_zero
      rw [mul_zero] at hp
      refine hp.congr' ?_
      filter_upwards [eventually_cocompact_norm_gt 1] with ζ hζ
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
      field_simp
    simpa using hsub.add_const (Complex.I / 2)
  have hcpow_lim : Tendsto (fun ζ : ℂ ↦ semiDiskW3 ζ ^ ((3 / 2 : ℂ) - 1)) (cocompact ℂ)
      (𝓝 (semiDiskBeta ^ ((3 / 2 : ℂ) - 1))) := by
    have hq := hw2_lim.div tendsto_semiDiskW3_cocompact semiDiskBeta_ne_zero
    have hval : (Complex.I / 2) / semiDiskBeta = semiDiskBeta ^ ((3 / 2 : ℂ) - 1) := by
      rw [Complex.cpow_sub _ _ semiDiskBeta_ne_zero, Complex.cpow_one,
        semiDiskBeta_cpow_three_div_two]
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_cocompact_norm_gt 1] with ζ hζ
    have hw3_ne : semiDiskW3 ζ ≠ 0 := Complex.slitPlane_ne_zero (semiDiskW3_mem_slitPlane hζ)
    change semiDiskW2 ζ / semiDiskW3 ζ = semiDiskW3 ζ ^ ((3 / 2 : ℂ) - 1)
    rw [Complex.cpow_sub _ _ hw3_ne, Complex.cpow_one, semiDiskW2_def]
  have hden4 : Tendsto (fun ζ : ℂ ↦ (ω - ζ⁻¹) ^ 2) (cocompact ℂ) (𝓝 (ω ^ 2)) := by
    simpa using (tendsto_const_nhds.sub tendsto_inv_cocompact_zero).pow 2
  have hsq_w3 : Tendsto
      (fun ζ : ℂ ↦ ζ ^ 2 * (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta) * ω /
        (semiDiskW4 ζ - 1) ^ 2))
      (cocompact ℂ)
      (𝓝 (-((semiDiskBeta - starRingEnd ℂ semiDiskBeta) / ω))) := by
    have hq := (tendsto_const_nhds
      (x := -(semiDiskBeta - starRingEnd ℂ semiDiskBeta) * ω)).div hden4 (pow_ne_zero 2 hω_ne)
    have hval : (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta) * ω) / ω ^ 2 =
        -((semiDiskBeta - starRingEnd ℂ semiDiskBeta) / ω) := by
      field_simp
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_cocompact_norm_gt 1] with ζ hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hne4 : semiDiskW4 ζ - 1 ≠ 0 := sub_ne_zero.mpr (semiDiskW4_ne_one_of_one_lt_norm hζ)
    have hden_ne : ω - ζ⁻¹ ≠ 0 := by
      intro h
      apply hne4
      rw [semiDiskW4_def, show Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) = ω from rfl,
        sub_eq_zero.mp h, inv_mul_cancel₀ hζ0, sub_self]
    change (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta) * ω) / (ω - ζ⁻¹) ^ 2 =
      ζ ^ 2 * (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta) * ω / (semiDiskW4 ζ - 1) ^ 2)
    rw [semiDiskW4_def, show Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) = ω from rfl]
    field_simp
  have hnum_lim : Tendsto
      (fun ζ : ℂ ↦ ζ ^ 2 * ((3 / 2 : ℂ) * semiDiskW3 ζ ^ ((3 / 2 : ℂ) - 1) *
        (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta) * ω / (semiDiskW4 ζ - 1) ^ 2)))
      (cocompact ℂ)
      (𝓝 (-(((3 * Real.sqrt 3 / 4 : ℝ) : ℂ)))) := by
    have hp := ((tendsto_const_nhds (x := (3 / 2 : ℂ))).mul hcpow_lim).mul hsq_w3
    have hval : (3 / 2 : ℂ) * semiDiskBeta ^ ((3 / 2 : ℂ) - 1) *
        (-((semiDiskBeta - starRingEnd ℂ semiDiskBeta) / ω)) =
        -(((3 * Real.sqrt 3 / 4 : ℝ) : ℂ)) := by
      rw [mul_neg, limit_const_identity]
    rw [hval] at hp
    refine hp.congr' ?_
    filter_upwards [eventually_cocompact_norm_gt 1] with ζ _
    ring
  have hpos : (0 : ℝ) < 3 * Real.sqrt 3 / 4 := by positivity
  have hc_ne : (((3 * Real.sqrt 3 / 4 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hden2 : Tendsto (fun ζ : ℂ ↦ (ζ * (semiDiskW2 ζ - Complex.I / 2)) ^ 2) (cocompact ℂ)
      (𝓝 ((((3 * Real.sqrt 3 / 4 : ℝ) : ℂ)) ^ 2)) :=
    tendsto_mul_semiDiskW2_sub_cocompact.pow 2
  have htot := (hnum_lim.neg.div hden2 (pow_ne_zero 2 hc_ne)).div_const (2 : ℂ)
  have hval : -(-(((3 * Real.sqrt 3 / 4 : ℝ) : ℂ))) /
      (((3 * Real.sqrt 3 / 4 : ℝ) : ℂ)) ^ 2 / 2 =
      ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) := by
    have hsqrt_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp
    ring
  rw [hval] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_cocompact_norm_gt 1] with ζ hζ
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hne2 : semiDiskW2 ζ - Complex.I / 2 ≠ 0 := sub_ne_zero.mpr (semiDiskW2_ne_I_div_two hζ)
  change -(ζ ^ 2 * ((3 / 2 : ℂ) * semiDiskW3 ζ ^ ((3 / 2 : ℂ) - 1) *
      (-(semiDiskBeta - starRingEnd ℂ semiDiskBeta) * ω / (semiDiskW4 ζ - 1) ^ 2))) /
    (ζ * (semiDiskW2 ζ - Complex.I / 2)) ^ 2 / 2 = deriv semiDiskExteriorInv ζ
  rw [(hasDerivAt_semiDiskExteriorInv hζ).deriv]
  dsimp only [ω]
  field_simp

/-! ### Faber polynomials and contour integral estimates -/

/-- The `(n, m)`-th Faber contour coefficient associated with `semiDiskExteriorInv`. -/
noncomputable def semiDiskFaberCoeff (n m : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∮ ζ in C(0, (3 : ℝ)),
      ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ ^ (m + 1)

/-- Unfolding identity for `semiDiskFaberCoeff`. -/
theorem semiDiskFaberCoeff_def (n m : ℕ) :
    semiDiskFaberCoeff n m =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ζ in C(0, (3 : ℝ)),
          ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ ^ (m + 1) := by
  rfl

/-- The `n`-th Faber polynomial associated with `semiDiskExteriorInv` on `rightHalfDisk`. -/
noncomputable def semiDiskFaberPoly (n : ℕ) : Polynomial ℂ :=
  ∑ m ∈ Finset.range (n + 1), Polynomial.C (semiDiskFaberCoeff n m) * Polynomial.X ^ m

/-- Unfolding identity for `semiDiskFaberPoly`. -/
theorem semiDiskFaberPoly_def (n : ℕ) :
    semiDiskFaberPoly n =
      ∑ m ∈ Finset.range (n + 1), Polynomial.C (semiDiskFaberCoeff n m) * Polynomial.X ^ m := by
  rfl

/-- The degree of `semiDiskFaberPoly n` is at most `n`. -/
theorem natDegree_semiDiskFaberPoly_le (n : ℕ) :
    (semiDiskFaberPoly n).natDegree ≤ n := by
  rw [semiDiskFaberPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  simp only [Finset.fold_max_le, Nat.zero_le, true_and, Finset.mem_range]
  intro m hm
  exact (Polynomial.natDegree_C_mul_X_pow_le (semiDiskFaberCoeff n m) m).trans
    (Nat.lt_succ_iff.mp hm)

/-- Evaluating `semiDiskFaberPoly n` at `0` recovers its constant coefficient
`semiDiskFaberCoeff n 0`. -/
@[simp, grind =]
theorem eval_zero_semiDiskFaberPoly (n : ℕ) :
    (semiDiskFaberPoly n).eval 0 = semiDiskFaberCoeff n 0 := by
  rw [semiDiskFaberPoly_def, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_range_succ']
  simp

private lemma isOpen_norm_gt (r₀ : ℝ) : IsOpen {ζ : ℂ | r₀ < ‖ζ‖} :=
  isOpen_lt continuous_const continuous_norm

private lemma differentiableOn_deriv_semiDiskExteriorInv :
    DifferentiableOn ℂ (deriv semiDiskExteriorInv) {ζ : ℂ | 1 < ‖ζ‖} :=
  differentiableOn_semiDiskExteriorInv.deriv (isOpen_norm_gt 1)

private lemma semiDiskExteriorInv_ne_zero_of_ne_neg_two {ζ : ℂ} (hζ : 1 < ‖ζ‖) (hne : ζ ≠ -2) :
    semiDiskExteriorInv ζ ≠ 0 :=
  mt (semiDiskExteriorInv_eq_zero_iff hζ).mp hne

private lemma circleIntegral_eq_of_differentiableOn_norm_gt {f : ℂ → ℂ} {r₀ r₁ r₂ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < r₁) (hle : r₁ ≤ r₂)
    (hf : DifferentiableOn ℂ f {ζ : ℂ | r₀ < ‖ζ‖}) :
    (∮ ζ in C(0, r₂), f ζ) = ∮ ζ in C(0, r₁), f ζ := by
  have hpos : 0 < r₁ := hr₀.trans_lt hr₁
  have hopen : IsOpen {ζ : ℂ | r₀ < ‖ζ‖} := isOpen_norm_gt r₀
  have hsub : closedBall (0 : ℂ) r₂ \ ball 0 r₁ ⊆ {ζ : ℂ | r₀ < ‖ζ‖} := fun ζ hζ ↦ by
    rw [mem_ofPred_eq]
    exact hr₁.trans_le (by simpa [mem_ball_zero_iff] using hζ.2)
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hpos hle countable_empty (hf.continuousOn.mono hsub) fun ζ hζ ↦ ?_
  have hmem : ζ ∈ {ζ : ℂ | r₀ < ‖ζ‖} :=
    hsub ⟨ball_subset_closedBall hζ.1.1, fun h ↦ hζ.1.2 (ball_subset_closedBall h)⟩
  exact (hf ζ hmem).differentiableAt (hopen.mem_nhds hmem)

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {t : Set ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun ζ ↦ ∑ i ∈ s, f i ζ) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    refine ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun ζ _ ↦ ?_
    exact Finset.sum_insert ha

private lemma circleIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (hf : ∀ i ∈ s, ContinuousOn (f i) (sphere c R)) :
    (∮ ζ in C(c, R), ∑ i ∈ s, f i ζ) = ∑ i ∈ s, ∮ ζ in C(c, R), f i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert a s ha ih =>
    have ha_cont := hf a (Finset.mem_insert_self a s)
    have hs_cont := continuousOn_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : (∮ ζ in C(c, R), ∑ i ∈ insert a s, f i ζ) =
        ∮ ζ in C(c, R), (f a ζ + ∑ i ∈ s, f i ζ) :=
      circleIntegral.integral_congr hR fun _ _ ↦ Finset.sum_insert ha
    rw [hcongr, circleIntegral.integral_add (ha_cont.circleIntegrable hR)
      (hs_cont.circleIntegrable hR), ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

private lemma exists_radius_of_eventually_cocompact {P : ℂ → Prop}
    (hP : ∀ᶠ ζ in cocompact ℂ, P ζ) :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∀ ζ : ℂ, R₀ ≤ ‖ζ‖ → P ζ := by
  obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp hP
  obtain ⟨R₁, hR₁⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max 3 (R₁ + 1), le_max_left _ _, fun ζ hζ ↦ hsub fun hmem ↦ ?_⟩
  have hle : ‖ζ‖ ≤ R₁ := by simpa [mem_closedBall_zero_iff] using hR₁ hmem
  linarith [le_max_right 3 (R₁ + 1)]

private lemma exists_large_norm_bounds_semiDiskExteriorInv :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∃ c₀ > (0 : ℝ), ∃ M₀ > (0 : ℝ),
      ∀ ζ : ℂ, R₀ ≤ ‖ζ‖ →
        c₀ * ‖ζ‖ ≤ ‖semiDiskExteriorInv ζ‖ ∧ ‖deriv semiDiskExteriorInv ζ‖ ≤ M₀ := by
  let L : ℝ := 2 / (3 * Real.sqrt 3)
  have hL : 0 < L := by positivity
  have hev₁ := tendsto_semiDiskExteriorInv_div_id.eventually (ball_mem_nhds (L : ℂ) (half_pos hL))
  have hev₂ := tendsto_deriv_semiDiskExteriorInv.eventually (ball_mem_nhds (L : ℂ) hL)
  obtain ⟨R₀, hR₀, hbound⟩ := exists_radius_of_eventually_cocompact (hev₁.and hev₂)
  refine ⟨R₀, hR₀, L / 2, half_pos hL, 2 * L, by positivity, fun ζ hζ ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hbound ζ hζ
  rw [dist_eq_norm] at h₁ h₂
  have hζ_pos : 0 < ‖ζ‖ := by linarith
  have hL_norm : ‖(L : ℂ)‖ = L := by rw [Complex.norm_real, Real.norm_of_nonneg hL.le]
  constructor
  · have hrev : ‖(L : ℂ)‖ - ‖semiDiskExteriorInv ζ / ζ‖ ≤ ‖semiDiskExteriorInv ζ / ζ - (L : ℂ)‖ :=
      by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    rw [hL_norm, norm_div] at hrev
    exact (le_div_iff₀ hζ_pos).mp (by linarith)
  · have htri :
        ‖deriv semiDiskExteriorInv ζ‖ ≤ ‖deriv semiDiskExteriorInv ζ - (L : ℂ)‖ + ‖(L : ℂ)‖ := by
      simpa using norm_add_le (deriv semiDiskExteriorInv ζ - (L : ℂ)) (L : ℂ)
    linarith [hL_norm]

private lemma semiDiskFaberCoeff_eq_of_ge_three {n m : ℕ} {R : ℝ} (hR : 3 ≤ R) :
    semiDiskFaberCoeff n m =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ζ in C(0, R),
          ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ ^ (m + 1) := by
  rw [semiDiskFaberCoeff_def]
  congr 1
  refine (circleIntegral_eq_of_differentiableOn_norm_gt (r₀ := 2) (by norm_num) (by norm_num) hR
    ?_).symm
  intro ζ hζ
  rw [mem_ofPred_eq] at hζ
  have hζ1 : 1 < ‖ζ‖ := by linarith
  have hne2 : ζ ≠ -2 := fun h ↦ by rw [h] at hζ; norm_num at hζ
  have hopen := isOpen_norm_gt 1
  have hd_psi := (differentiableOn_semiDiskExteriorInv ζ hζ1).differentiableAt (hopen.mem_nhds hζ1)
  have hd_dpsi :=
    (differentiableOn_deriv_semiDiskExteriorInv ζ hζ1).differentiableAt (hopen.mem_nhds hζ1)
  have hpow_ne := pow_ne_zero (m + 1) (semiDiskExteriorInv_ne_zero_of_ne_neg_two hζ1 hne2)
  exact (((differentiableAt_id.pow n).mul hd_dpsi).div
    (hd_psi.pow (m + 1)) hpow_ne).differentiableWithinAt

private lemma semiDiskFaberCoeff_eq_zero_of_lt {n m : ℕ} (hnm : n < m) :
    semiDiskFaberCoeff n m = 0 := by
  obtain ⟨R₀, hR₀, c₀, hc₀, M₀, hM₀, hbound⟩ := exists_large_norm_bounds_semiDiskExteriorInv
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  let C : ℝ := M₀ / c₀ ^ (m + 1)
  have hC : 0 < C := by positivity
  let R : ℝ := max R₀ (C / ε + 1)
  have hR_ge_R₀ : R₀ ≤ R := le_max_left _ _
  have hR_ge_3 : 3 ≤ R := hR₀.trans hR_ge_R₀
  have hR_pos : 0 < R := by linarith
  have hR_ge_1 : 1 ≤ R := by linarith
  have hR_large : C / ε < R := by linarith [le_max_right R₀ (C / ε + 1)]
  rw [semiDiskFaberCoeff_eq_of_ge_three hR_ge_3]
  have hsmul : ‖(2 * Real.pi * Complex.I)⁻¹ *
      ∮ ζ in C(0, R),
        ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ ^ (m + 1)‖ ≤
      R * (C / R ^ 2) := by
    rw [← smul_eq_mul]
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR_pos.le
      fun ζ hζ ↦ ?_
    have hζ_norm : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    obtain ⟨hpsi, hdpsi⟩ := hbound ζ (hζ_norm ▸ hR_ge_R₀)
    rw [hζ_norm] at hpsi
    have hcR_pos : 0 < c₀ * R := mul_pos hc₀ hR_pos
    have hpow_le : R ^ n ≤ R ^ (m - 1) := pow_le_pow_right₀ hR_ge_1 (by omega)
    have hpow_eq : R ^ (m + 1) = R ^ (m - 1) * R ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [norm_div, norm_mul, norm_pow, norm_pow, hζ_norm]
    calc R ^ n * ‖deriv semiDiskExteriorInv ζ‖ / ‖semiDiskExteriorInv ζ‖ ^ (m + 1)
        ≤ R ^ (m - 1) * M₀ / (c₀ * R) ^ (m + 1) := by gcongr
      _ = C / R ^ 2 := by dsimp only [C]; rw [mul_pow, hpow_eq]; field_simp
  have hR_simp : R * (C / R ^ 2) = C / R := by field_simp
  rw [hR_simp] at hsmul
  exact hsmul.trans ((div_le_iff₀ hR_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hR_large]))

private lemma geom_cauchy_rem {a ψ z : ℂ} (hψ : ψ ≠ 0) (hsub : ψ - z ≠ 0) (N : ℕ) :
    a / (ψ - z) - ∑ m ∈ Finset.range N, (a / ψ ^ (m + 1)) * z ^ m =
      (a / (ψ - z)) * (z / ψ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, div_pow, div_pow, pow_succ, pow_succ]
    field_simp
    ring

private lemma eval_semiDiskFaberPoly_eq_circleIntegral_large (n : ℕ) (z : ℂ) (r₁ : ℝ) :
    ∃ R : ℝ, max 3 r₁ ≤ R ∧
      (∀ ζ ∈ sphere (0 : ℂ) R, ‖z‖ < ‖semiDiskExteriorInv ζ‖) ∧
      (semiDiskFaberPoly n).eval z =
        (2 * Real.pi * Complex.I)⁻¹ *
          ∮ ζ in C(0, R),
            ζ ^ n * deriv semiDiskExteriorInv ζ / (semiDiskExteriorInv ζ - z) := by
  obtain ⟨R₀, hR₀, c₀, hc₀, M₀, hM₀, hbound⟩ := exists_large_norm_bounds_semiDiskExteriorInv
  let R : ℝ := max (max R₀ r₁) ((2 * ‖z‖ + 2) / c₀)
  have hR_R₀ : R₀ ≤ R := (le_max_left R₀ r₁).trans (le_max_left _ _)
  have hR_r₁ : r₁ ≤ R := (le_max_right R₀ r₁).trans (le_max_left _ _)
  have hR_3 : 3 ≤ R := hR₀.trans hR_R₀
  have hR_pos : 0 < R := by linarith
  have hR_z : 2 * ‖z‖ + 2 ≤ c₀ * R := by
    have hle : (2 * ‖z‖ + 2) / c₀ ≤ R := le_max_right _ _
    linarith [(div_le_iff₀ hc₀).mp hle]
  have hsphere_psi : ∀ ζ ∈ sphere (0 : ℂ) R, 2 * ‖z‖ + 2 ≤ ‖semiDiskExteriorInv ζ‖ := by
    intro ζ hζ
    have hζR : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    have hb := (hbound ζ (hζR ▸ hR_R₀)).1
    rw [hζR] at hb
    exact hR_z.trans hb
  refine ⟨R, max_le hR_3 hR_r₁, fun ζ hζ ↦ by linarith [hsphere_psi ζ hζ, norm_nonneg z], ?_⟩
  suffices hdiff : ‖(2 * Real.pi * Complex.I)⁻¹ *
      (∮ ζ in C(0, R),
        ζ ^ n * deriv semiDiskExteriorInv ζ / (semiDiskExteriorInv ζ - z)) -
      (semiDiskFaberPoly n).eval z‖ ≤ 0 by
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hdiff)).symm
  have hsphere_sub : sphere (0 : ℂ) R ⊆ {w : ℂ | 1 < ‖w‖} := fun ζ hζ ↦ by
    rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.mp hζ]; linarith
  have hcont_psi : ContinuousOn semiDiskExteriorInv (sphere 0 R) :=
    differentiableOn_semiDiskExteriorInv.continuousOn.mono hsphere_sub
  have hcont_dpsi : ContinuousOn (deriv semiDiskExteriorInv) (sphere 0 R) :=
    differentiableOn_deriv_semiDiskExteriorInv.continuousOn.mono hsphere_sub
  have hcont_term : ∀ m : ℕ, ContinuousOn
      (fun ζ ↦ (ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ ^ (m + 1)) * z ^ m)
      (sphere 0 R) := fun m ↦
    (((continuousOn_id.pow n).mul hcont_dpsi).div (hcont_psi.pow (m + 1)) fun ζ hζ ↦
      pow_ne_zero (m + 1) (norm_pos_iff.mp (by linarith [hsphere_psi ζ hζ, norm_nonneg z]))).mul
      continuousOn_const
  have hbound_N : ∀ N : ℕ, n + 1 ≤ N →
      ‖(2 * Real.pi * Complex.I)⁻¹ *
          (∮ ζ in C(0, R),
            ζ ^ n * deriv semiDiskExteriorInv ζ / (semiDiskExteriorInv ζ - z)) -
        (semiDiskFaberPoly n).eval z‖ ≤
        R * (R ^ n * M₀ * (1 / 2 : ℝ) ^ N) := by
    intro N hN
    have heval_N : (semiDiskFaberPoly n).eval z =
        ∑ m ∈ Finset.range N, semiDiskFaberCoeff n m * z ^ m := by
      rw [semiDiskFaberPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_subset (Finset.range_mono hN) fun m _ hmn ↦ ?_
      rw [Finset.mem_range, not_lt] at hmn
      rw [semiDiskFaberCoeff_eq_zero_of_lt (Nat.lt_of_succ_le hmn), zero_mul]
    have hsum_int : ∑ m ∈ Finset.range N, semiDiskFaberCoeff n m * z ^ m =
        (2 * Real.pi * Complex.I)⁻¹ *
          ∮ ζ in C(0, R), ∑ m ∈ Finset.range N,
            (ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ ^ (m + 1)) * z ^ m := by
      have hterm : ∀ m ∈ Finset.range N, semiDiskFaberCoeff n m * z ^ m =
          (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, R),
            (ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ ^ (m + 1)) * z ^ m := by
        intro m _
        rw [semiDiskFaberCoeff_eq_of_ge_three hR_3, mul_assoc]
        congr 1
        simp [mul_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        circleIntegral_finset_sum _ hR_pos.le fun m _ ↦ hcont_term m]
    rw [heval_N, hsum_int, ← mul_sub]
    have hint₁ : CircleIntegrable
        (fun ζ ↦ ζ ^ n * deriv semiDiskExteriorInv ζ / (semiDiskExteriorInv ζ - z)) 0 R := by
      refine (((continuousOn_id.pow n).mul hcont_dpsi).div (hcont_psi.sub continuousOn_const)
        fun ζ hζ h0 ↦ ?_).circleIntegrable hR_pos.le
      have heq : semiDiskExteriorInv ζ = z := sub_eq_zero.mp h0
      have hb := hsphere_psi ζ hζ
      rw [heq] at hb
      linarith [norm_nonneg z]
    have hint₂ : CircleIntegrable
        (fun ζ ↦ ∑ m ∈ Finset.range N,
          (ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ ^ (m + 1)) * z ^ m) 0 R :=
      (continuousOn_sum _ fun m _ ↦ hcont_term m).circleIntegrable hR_pos.le
    rw [← circleIntegral.integral_sub hint₁ hint₂, ← smul_eq_mul]
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR_pos.le
      fun ζ hζ ↦ ?_
    have hζR : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    have hpsi_ge : 2 * ‖z‖ + 2 ≤ ‖semiDiskExteriorInv ζ‖ := hsphere_psi ζ hζ
    have hpsi_pos : 0 < ‖semiDiskExteriorInv ζ‖ := by linarith [norm_nonneg z]
    have hpsi_ne : semiDiskExteriorInv ζ ≠ 0 := norm_pos_iff.mp hpsi_pos
    have hsub_ge : 1 ≤ ‖semiDiskExteriorInv ζ - z‖ := by
      linarith [norm_sub_norm_le (semiDiskExteriorInv ζ) z, norm_nonneg z]
    have hsub_ne : semiDiskExteriorInv ζ - z ≠ 0 :=
      norm_pos_iff.mp (zero_lt_one.trans_le hsub_ge)
    rw [geom_cauchy_rem hpsi_ne hsub_ne N, norm_mul, norm_div, norm_mul, norm_pow, norm_pow,
      norm_div, hζR]
    have hdpsi : ‖deriv semiDiskExteriorInv ζ‖ ≤ M₀ := (hbound ζ (hζR ▸ hR_R₀)).2
    have hrat_le : ‖z‖ / ‖semiDiskExteriorInv ζ‖ ≤ 1 / 2 :=
      (div_le_iff₀ hpsi_pos).mpr (by linarith)
    have hdiv_le : R ^ n * ‖deriv semiDiskExteriorInv ζ‖ / ‖semiDiskExteriorInv ζ - z‖ ≤
        R ^ n * M₀ := by
      calc R ^ n * ‖deriv semiDiskExteriorInv ζ‖ / ‖semiDiskExteriorInv ζ - z‖
          ≤ R ^ n * M₀ / 1 := by gcongr
        _ = R ^ n * M₀ := div_one _
    exact mul_le_mul hdiv_le (pow_le_pow_left₀ (by positivity) hrat_le N)
      (by positivity) (by positivity)
  have hlim : Tendsto (fun k : ℕ ↦ R * (R ^ n * M₀ * (1 / 2 : ℝ) ^ (k + (n + 1))))
      atTop (𝓝 0) := by
    have hp : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + (n + 1))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat (n + 1))
    simpa using (hp.const_mul (R ^ n * M₀)).const_mul R
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall fun k ↦ hbound_N (k + (n + 1)) (by omega))

private lemma eval_semiDiskFaberPoly_eq_circleIntegral_of_mem_rightHalfDisk
    {n : ℕ} {z : ℂ} (hz : z ∈ rightHalfDisk) {r : ℝ} (hr : 1 < r) :
    (semiDiskFaberPoly n).eval z =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ζ in C(0, r),
          ζ ^ n * deriv semiDiskExteriorInv ζ / (semiDiskExteriorInv ζ - z) := by
  obtain ⟨R, hR_max, _, heval⟩ := eval_semiDiskFaberPoly_eq_circleIntegral_large n z r
  rw [heval]
  congr 1
  refine circleIntegral_eq_of_differentiableOn_norm_gt (r₀ := 1) zero_le_one hr
    ((le_max_right 3 r).trans hR_max) ?_
  intro ζ hζ
  rw [mem_ofPred_eq] at hζ
  have hopen := isOpen_norm_gt 1
  have hd_psi := (differentiableOn_semiDiskExteriorInv ζ hζ).differentiableAt (hopen.mem_nhds hζ)
  have hd_dpsi :=
    (differentiableOn_deriv_semiDiskExteriorInv ζ hζ).differentiableAt (hopen.mem_nhds hζ)
  have hne : semiDiskExteriorInv ζ - z ≠ 0 := fun h0 ↦
    semiDiskExteriorInv_notMem_rightHalfDisk hζ (sub_eq_zero.mp h0 ▸ hz)
  exact (((differentiableAt_id.pow n).mul hd_dpsi).div
    (hd_psi.sub (differentiableAt_const z)) hne).differentiableWithinAt

private lemma exists_bound_semiDiskFaberPoly_rightHalfDisk {r : ℝ} (hr : 1 < r) :
    ∃ C₁ > (0 : ℝ), ∀ n : ℕ, ∀ z ∈ rightHalfDisk,
      ‖(semiDiskFaberPoly n).eval z‖ ≤ C₁ * r ^ n := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hsphere_sub : sphere (0 : ℂ) r ⊆ {w : ℂ | 1 < ‖w‖} := fun ζ hζ ↦ by
    rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.mp hζ]; exact hr
  have hcont_dpsi : ContinuousOn (deriv semiDiskExteriorInv) (sphere (0 : ℂ) r) :=
    differentiableOn_deriv_semiDiskExteriorInv.continuousOn.mono hsphere_sub
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hcont_dpsi
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_max_of_lt_right zero_lt_one
  let K : Set (ℂ × ℂ) := sphere (0 : ℂ) r ×ˢ rightHalfDisk
  have hK_compact : IsCompact K := (isCompact_sphere 0 r).prod isCompact_rightHalfDisk
  have hK_nonempty : K.Nonempty :=
    ⟨((r : ℂ), (1 / 2 : ℂ)), ⟨by simp [abs_of_pos hr_pos], half_mem_rightHalfDisk⟩⟩
  have hK_cont : ContinuousOn (fun p : ℂ × ℂ ↦ ‖semiDiskExteriorInv p.1 - p.2‖) K := fun p hp ↦
    (((differentiableOn_semiDiskExteriorInv.continuousOn.continuousAt
      ((isOpen_norm_gt 1).mem_nhds (hsphere_sub hp.1))).comp
        continuousAt_fst).sub continuousAt_snd).norm.continuousWithinAt
  obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK_compact.exists_isMinOn hK_nonempty hK_cont
  have hp₀_le : ∀ ζ ∈ sphere (0 : ℂ) r, ∀ z ∈ rightHalfDisk,
      ‖semiDiskExteriorInv p₀.1 - p₀.2‖ ≤ ‖semiDiskExteriorInv ζ - z‖ :=
    fun ζ hζ z hz ↦ isMinOn_iff.mp hp₀_min (ζ, z) ⟨hζ, hz⟩
  set δ : ℝ := ‖semiDiskExteriorInv p₀.1 - p₀.2‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
    semiDiskExteriorInv_notMem_rightHalfDisk (hsphere_sub hp₀K.1) (h ▸ hp₀K.2))
  refine ⟨r * M' / δ, by positivity, fun n z hz ↦ ?_⟩
  rw [eval_semiDiskFaberPoly_eq_circleIntegral_of_mem_rightHalfDisk hz hr, ← smul_eq_mul]
  calc ‖(2 * Real.pi * Complex.I)⁻¹ •
        ∮ ζ in C(0, r), ζ ^ n * deriv semiDiskExteriorInv ζ / (semiDiskExteriorInv ζ - z)‖
      ≤ r * (r ^ n * M' / δ) := by
        refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr_pos.le
          fun ζ hζ ↦ ?_
        have hζr : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
        have hd_le : ‖deriv semiDiskExteriorInv ζ‖ ≤ M' := (hM ζ hζ).trans (le_max_left M 1)
        have hmin_le : δ ≤ ‖semiDiskExteriorInv ζ - z‖ := hp₀_le ζ hζ z hz
        rw [norm_div, norm_mul, norm_pow, hζr]
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hd_le (pow_nonneg hr_pos.le n)) hδ_pos hmin_le
    _ = r * M' / δ * r ^ n := by ring

private lemma eval_zero_semiDiskFaberPoly_sub_neg_two_pow
    {n : ℕ} {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    (semiDiskFaberPoly n).eval 0 - (-2 : ℂ) ^ n =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ζ in C(0, r),
          ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ := by
  let U : Set ℂ := {ζ : ℂ | 1 < ‖ζ‖}
  have hU_open : IsOpen U := isOpen_norm_gt 1
  have hneg2_U : (-2 : ℂ) ∈ U := by rw [mem_ofPred_eq]; norm_num
  let D : ℂ → ℂ := dslope semiDiskExteriorInv (-2)
  have hD_diff : DifferentiableOn ℂ D U :=
    (Complex.differentiableOn_dslope (hU_open.mem_nhds hneg2_U)).mpr
      differentiableOn_semiDiskExteriorInv
  have hD_ne : ∀ ζ ∈ U, D ζ ≠ 0 := fun ζ hζ ↦ by
    rcases eq_or_ne ζ (-2) with rfl | hne
    · simpa [D, dslope_same] using deriv_semiDiskExteriorInv_neg_two_ne_zero
    · simpa [D, dslope_of_ne _ hne, slope, vsub_eq_sub, smul_eq_mul] using
        mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hne))
          (semiDiskExteriorInv_ne_zero_of_ne_neg_two hζ hne)
  let F : ℂ → ℂ := fun ζ ↦ ζ ^ n * deriv semiDiskExteriorInv ζ - (-2 : ℂ) ^ n * D ζ
  have hF_diff : DifferentiableOn ℂ F U :=
    ((differentiableOn_id.pow n).mul differentiableOn_deriv_semiDiskExteriorInv).sub
      (hD_diff.const_mul ((-2 : ℂ) ^ n))
  have hF_neg2 : F (-2) = 0 := by simp [F, D, dslope_same]
  let G : ℂ → ℂ := fun ζ ↦ dslope F (-2) ζ / D ζ
  have hG_diff : DifferentiableOn ℂ G U :=
    ((Complex.differentiableOn_dslope (hU_open.mem_nhds hneg2_U)).mpr hF_diff).div hD_diff hD_ne
  have hG_eq : ∀ ζ ∈ U, ζ ≠ -2 →
      G ζ = ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ -
        (-2 : ℂ) ^ n * (ζ - (-2 : ℂ))⁻¹ := by
    intro ζ hζ hne
    have hsub : ζ - (-2 : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    have hpsi : semiDiskExteriorInv ζ ≠ 0 := semiDiskExteriorInv_ne_zero_of_ne_neg_two hζ hne
    have hD_val : D ζ = (ζ - (-2 : ℂ))⁻¹ * semiDiskExteriorInv ζ := by
      simp [D, dslope_of_ne _ hne, slope, vsub_eq_sub, smul_eq_mul]
    have hdF_val : dslope F (-2) ζ =
        (ζ - (-2 : ℂ))⁻¹ * (ζ ^ n * deriv semiDiskExteriorInv ζ - (-2 : ℂ) ^ n * D ζ) := by
      simp [dslope_of_ne _ hne, slope, vsub_eq_sub, smul_eq_mul, F, hF_neg2]
    dsimp only [G]
    rw [hdF_val, hD_val]
    field_simp
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hann : (∮ ζ in C(0, 3), G ζ) = ∮ ζ in C(0, r), G ζ :=
    circleIntegral_eq_of_differentiableOn_norm_gt (r₀ := 1) zero_le_one hr1 (by linarith) hG_diff
  have split_sphere : ∀ {R : ℝ} (hR1 : 1 < R) (hR2 : R ≠ 2),
      (∮ ζ in C(0, R), G ζ) =
        (∮ ζ in C(0, R), ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ) -
          (-2 : ℂ) ^ n * ∮ ζ in C(0, R), (ζ - (-2 : ℂ))⁻¹ := by
    intro R hR1 hR2
    have hR_pos : 0 < R := zero_lt_one.trans hR1
    have hsphere_U : sphere (0 : ℂ) R ⊆ U := fun ζ hζ ↦ by
      rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.mp hζ]; exact hR1
    have hsphere_ne : ∀ ζ ∈ sphere (0 : ℂ) R, ζ ≠ -2 := fun ζ hζ h ↦ by
      have hn := mem_sphere_zero_iff_norm.mp hζ
      rw [h] at hn; norm_num at hn; exact hR2 hn.symm
    have hcongr : (∮ ζ in C(0, R), G ζ) =
        ∮ ζ in C(0, R), (ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ -
          (-2 : ℂ) ^ n * (ζ - (-2 : ℂ))⁻¹) :=
      circleIntegral.integral_congr hR_pos.le fun ζ hζ ↦
        hG_eq ζ (hsphere_U hζ) (hsphere_ne ζ hζ)
    have hint₁ : CircleIntegrable
        (fun ζ ↦ ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ) 0 R :=
      (((continuousOn_id.pow n).mul
        (differentiableOn_deriv_semiDiskExteriorInv.continuousOn.mono hsphere_U)).div
        (differentiableOn_semiDiskExteriorInv.continuousOn.mono hsphere_U) fun ζ hζ ↦
          semiDiskExteriorInv_ne_zero_of_ne_neg_two
            (hsphere_U hζ) (hsphere_ne ζ hζ)).circleIntegrable hR_pos.le
    have hint₂ : CircleIntegrable (fun ζ ↦ (-2 : ℂ) ^ n * (ζ - (-2 : ℂ))⁻¹) 0 R :=
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦
        sub_ne_zero.mpr (hsphere_ne ζ hζ))).circleIntegrable hR_pos.le
    rw [hcongr, circleIntegral.integral_sub hint₁ hint₂, circleIntegral.integral_const_mul]
  rw [split_sphere (by norm_num) (by norm_num), split_sphere hr1 hr2.ne] at hann
  have hint_3 : (∮ ζ in C(0, (3 : ℝ)), (ζ - (-2 : ℂ))⁻¹) = 2 * Real.pi * Complex.I :=
    circleIntegral.integral_sub_inv_of_mem_ball (by rw [mem_ball, dist_zero_right]; norm_num)
  have hint_r : (∮ ζ in C(0, r), (ζ - (-2 : ℂ))⁻¹) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr_pos.le
      countable_empty ?_ ?_
    · refine (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ h0 ↦ ?_
      have hn : ‖ζ‖ ≤ r := mem_closedBall_zero_iff.mp hζ
      have heq : ζ = -2 := sub_eq_zero.mp h0
      rw [heq] at hn; norm_num at hn; linarith
    · intro ζ hζ
      refine (differentiableAt_id.sub_const (-2 : ℂ)).inv fun h0 ↦ ?_
      have hn : ‖ζ‖ < r := mem_ball_zero_iff.mp hζ.1
      have heq : ζ = -2 := sub_eq_zero.mp h0
      rw [heq] at hn; norm_num at hn; linarith
  rw [hint_3, hint_r, mul_zero, sub_zero] at hann
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have heq : (∮ ζ in C(0, 3), ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ) =
      (∮ ζ in C(0, r), ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ) +
        (-2 : ℂ) ^ n * (2 * Real.pi * Complex.I) :=
    sub_eq_iff_eq_add.mp hann
  rw [eval_zero_semiDiskFaberPoly, semiDiskFaberCoeff_def]
  simp only [zero_add, pow_one]
  rw [heq]
  field_simp
  ring

private lemma exists_bound_eval_zero_semiDiskFaberPoly {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    ∃ C₂ > (0 : ℝ), ∀ n : ℕ,
      ‖(semiDiskFaberPoly n).eval 0 - (-2 : ℂ) ^ n‖ ≤ C₂ * r ^ n := by
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hsphere_U : sphere (0 : ℂ) r ⊆ {w : ℂ | 1 < ‖w‖} := fun ζ hζ ↦ by
    rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.mp hζ]; exact hr1
  have hsphere_ne : ∀ ζ ∈ sphere (0 : ℂ) r, semiDiskExteriorInv ζ ≠ 0 := fun ζ hζ ↦
    semiDiskExteriorInv_ne_zero_of_ne_neg_two (hsphere_U hζ) fun h ↦ by
      have hn := mem_sphere_zero_iff_norm.mp hζ
      rw [h] at hn; norm_num at hn; linarith
  have hcont_quot : ContinuousOn
      (fun ζ : ℂ ↦ deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ) (sphere (0 : ℂ) r) :=
    (differentiableOn_deriv_semiDiskExteriorInv.continuousOn.mono hsphere_U).div
      (differentiableOn_semiDiskExteriorInv.continuousOn.mono hsphere_U) hsphere_ne
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hcont_quot
  let K' : ℝ := max K 1
  have hK'_pos : 0 < K' := lt_max_of_lt_right zero_lt_one
  refine ⟨r * K', mul_pos hr_pos hK'_pos, fun n ↦ ?_⟩
  rw [eval_zero_semiDiskFaberPoly_sub_neg_two_pow hr1 hr2, ← smul_eq_mul]
  calc ‖(2 * Real.pi * Complex.I)⁻¹ •
        ∮ ζ in C(0, r), ζ ^ n * deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ‖
      ≤ r * (r ^ n * K') := by
        refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr_pos.le
          fun ζ hζ ↦ ?_
        have hζr : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
        have hq_le : ‖deriv semiDiskExteriorInv ζ / semiDiskExteriorInv ζ‖ ≤ K' :=
          (hK ζ hζ).trans (le_max_left K 1)
        rw [mul_div_assoc, norm_mul, norm_pow, hζr]
        gcongr
    _ = r * K' * r ^ n := by ring

/-! ### Main polynomial approximation theorems -/

/-- For every `0 < ρ < 2`, there exist `κ > 0` and residual polynomials `p` of degree at most `k`
with `p(0) = 1` and `‖p(z)‖ ≤ κ * ρ ^ (-k)` uniformly on `rightHalfDisk`. -/
theorem exists_residualPoly_bound_rightHalfDisk {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 2) :
    ∃ κ > 0, ∀ k : ℕ, ∃ p : Polynomial ℂ,
      p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      ∀ z ∈ rightHalfDisk, ‖p.eval z‖ ≤ κ * ρ ^ (-(k : ℤ)) := by
  let r : ℝ := min (3 / 2) (2 / ρ)
  have hr1 : 1 < r := lt_min (by norm_num) ((one_lt_div hρ0).mpr hρ2)
  have hr2 : r < 2 := (min_le_left (3 / 2) (2 / ρ)).trans_lt (by norm_num)
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hr_div_le : r / 2 ≤ ρ⁻¹ := by
    have hle : r ≤ 2 / ρ := min_le_right _ _
    rw [div_eq_mul_inv] at hle; linarith
  obtain ⟨C₁, hC₁, hbound₁⟩ := exists_bound_semiDiskFaberPoly_rightHalfDisk hr1
  obtain ⟨C₂, hC₂, hbound₂⟩ := exists_bound_eval_zero_semiDiskFaberPoly hr1 hr2
  have hlim : Tendsto (fun n : ℕ ↦ C₂ * (r / 2) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by norm_num)).mpr hr2)).const_mul C₂
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_nhds.mp hlim (Iio (1 / 2 : ℝ)) (by norm_num) isOpen_Iio
  let κ : ℝ := max (2 * C₁) ((max 1 ρ) ^ N₀)
  have hκ_pos : 0 < κ := lt_max_of_lt_left (by positivity)
  refine ⟨κ, hκ_pos, fun k ↦ ?_⟩
  rcases lt_or_ge k N₀ with hk | hk
  · refine ⟨1, by simp, by simp, fun z _ ↦ ?_⟩
    simp only [Polynomial.eval_one, norm_one]
    have hρ_le : ρ ^ k ≤ (max 1 ρ) ^ N₀ :=
      (pow_le_pow_left₀ hρ0.le (le_max_right 1 ρ) k).trans
        (pow_le_pow_right₀ (le_max_left 1 ρ) hk.le)
    have h1 : 1 ≤ (max 1 ρ) ^ N₀ * ρ ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos hρ0 k)]
      exact hρ_le
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_nonneg hρ0.le _))
  · have hsmall : C₂ * (r / 2) ^ k < 1 / 2 := hN₀ k hk
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hC₂_rk : C₂ * r ^ k ≤ (1 / 2) * (2 : ℝ) ^ k := by
      have hmul := mul_le_mul_of_nonneg_right hsmall.le h2k_pos.le
      have heq : C₂ * (r / 2) ^ k * (2 : ℝ) ^ k = C₂ * r ^ k := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ h2k_pos.ne']
      linarith
    have hnorm_neg2 : ‖(-2 : ℂ) ^ k‖ = (2 : ℝ) ^ k := by rw [norm_pow]; norm_num
    have hF0_ge : (1 / 2) * (2 : ℝ) ^ k ≤ ‖(semiDiskFaberPoly k).eval 0‖ := by
      have htri : ‖(-2 : ℂ) ^ k‖ - ‖(semiDiskFaberPoly k).eval 0‖ ≤
          ‖(semiDiskFaberPoly k).eval 0 - (-2 : ℂ) ^ k‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      linarith [hbound₂ k, hnorm_neg2]
    have hF0_pos : 0 < ‖(semiDiskFaberPoly k).eval 0‖ := lt_of_lt_of_le (by positivity) hF0_ge
    have hF0_ne : (semiDiskFaberPoly k).eval 0 ≠ 0 := norm_pos_iff.mp hF0_pos
    let p : Polynomial ℂ := Polynomial.C ((semiDiskFaberPoly k).eval 0)⁻¹ * semiDiskFaberPoly k
    refine ⟨p, (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_semiDiskFaberPoly_le k),
      by rw [Polynomial.eval_mul, Polynomial.eval_C, inv_mul_cancel₀ hF0_ne], fun z hz ↦ ?_⟩
    simp only [p, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_inv]
    have hquot : ‖(semiDiskFaberPoly k).eval 0‖⁻¹ * ‖(semiDiskFaberPoly k).eval z‖ ≤
        2 * C₁ * (r / 2) ^ k := by
      rw [inv_mul_eq_div, div_le_iff₀ hF0_pos]
      calc ‖(semiDiskFaberPoly k).eval z‖
          ≤ C₁ * r ^ k := hbound₁ k z hz
        _ = 2 * C₁ * (r / 2) ^ k * ((1 / 2) * (2 : ℝ) ^ k) := by
            rw [div_pow]; field_simp
        _ ≤ 2 * C₁ * (r / 2) ^ k * ‖(semiDiskFaberPoly k).eval 0‖ :=
            mul_le_mul_of_nonneg_left hF0_ge (by positivity)
    have hzpow : (ρ⁻¹) ^ k = ρ ^ (-(k : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
    calc ‖(semiDiskFaberPoly k).eval 0‖⁻¹ * ‖(semiDiskFaberPoly k).eval z‖
        ≤ 2 * C₁ * (r / 2) ^ k := hquot
      _ ≤ κ * (ρ⁻¹) ^ k :=
          mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hr_div_le k)
            (by positivity) hκ_pos.le
      _ = κ * ρ ^ (-(k : ℤ)) := by rw [hzpow]

/-- Uniform polynomial approximation of `z⁻¹` on `rightHalfDisk`: for every `0 < ρ < 2`, there
exists `κ > 0` such that for each `k : ℕ`, some polynomial `q` of degree at most `k` satisfies
`‖z⁻¹ - q(z)‖ ≤ κ * ρ ^ (-k)` for all `z ∈ rightHalfDisk`. -/
theorem exists_poly_approx_inv_rightHalfDisk {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 2) :
    ∃ κ > 0, ∀ k : ℕ, ∃ q : Polynomial ℂ,
      q.natDegree ≤ k ∧
      ∀ z ∈ rightHalfDisk, ‖z⁻¹ - q.eval z‖ ≤ κ * ρ ^ (-(k : ℤ)) := by
  obtain ⟨κ₀, hκ₀, hres⟩ := exists_residualPoly_bound_rightHalfDisk hρ0 hρ2
  refine ⟨2 * κ₀ / ρ, by positivity, fun k ↦ ?_⟩
  obtain ⟨p, hp_deg, hp_zero, hp_bound⟩ := hres (k + 1)
  let q : Polynomial ℂ := Polynomial.divX (1 - p)
  have hcoeff0 : (1 - p).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, Polynomial.eval_one, hp_zero,
      sub_self]
  have hXq : Polynomial.X * q = 1 - p := by
    have h := Polynomial.X_mul_divX_add (1 - p)
    rwa [hcoeff0, map_zero, add_zero] at h
  refine ⟨q, ?_, fun z hz ↦ ?_⟩
  · rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
    have hdeg1 : (1 - p).natDegree ≤ k + 1 :=
      (Polynomial.natDegree_sub_le 1 p).trans (by simpa using hp_deg)
    omega
  · have hz_norm : (1 / 2 : ℝ) ≤ ‖z‖ := half_le_norm_of_mem_rightHalfDisk hz
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have heval : z * q.eval z = 1 - p.eval z := by simpa using congr_arg (Polynomial.eval z) hXq
    have herr : z⁻¹ - q.eval z = z⁻¹ * p.eval z := by field_simp; linear_combination -heval
    have hinv_le : ‖z⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      exact (inv_le_iff_one_le_mul₀ hz_pos).mpr (by linarith)
    have hzpow : ρ ^ (-((k + 1 : ℕ) : ℤ)) = ρ⁻¹ * ρ ^ (-(k : ℤ)) := by
      rw [show -((k + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(k : ℤ) by omega, zpow_add₀ hρ0.ne', zpow_neg_one]
    rw [herr, norm_mul]
    calc ‖z⁻¹‖ * ‖p.eval z‖
        ≤ 2 * (κ₀ * ρ ^ (-((k + 1 : ℕ) : ℤ))) :=
          mul_le_mul hinv_le (hp_bound z hz) (norm_nonneg _) (by positivity)
      _ = 2 * κ₀ / ρ * ρ ^ (-(k : ℤ)) := by rw [hzpow, div_eq_mul_inv]; ring

end Papers.arxiv_2302_06406
