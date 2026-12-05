module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import Papers.arxiv_2306_08180.EvenCosine
public import Papers.arxiv_2306_08180.GeneralizedAbel
public import Papers.arxiv_2306_08180.RadonDefs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier-Radon Kernels and Slab Measure Bounds (`n = 2` and `3 ≤ n`)

This module formalizes the Fourier-Radon kernels `ellipsoidFourierKernelTwo` ($n = 2$) and
`ellipsoidFourierKernelHigh` ($n \ge 3$) from Section 4.1
of `arXiv:2306.08180v1`, proves their diagonal nonvanishing and Volterra regularity
(`hasContinuousFstDerivOnVolterra_ellipsoidFourierKernelTwo`,
`hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh`), and establishes the `ENNReal` Tonelli
bounds and measurable representative bridges (`lintegral_radon_two_le`,
`lintegral_radon_ge_three_le`, `radon_congr_ae_of_slab`) used in the Fourier-slice reduction.

## Main declarations

* `Papers.arxiv_2306_08180.ellipsoidFourierKernelTwo`,
  `Papers.arxiv_2306_08180.ellipsoidFourierKernelTwo_diag`,
  `Papers.arxiv_2306_08180.ellipsoidFourierKernelTwo_diag_ne_zero`,
  `Papers.arxiv_2306_08180.hasContinuousFstDerivOnVolterra_ellipsoidFourierKernelTwo`.
* `Papers.arxiv_2306_08180.ellipsoidFourierKernelHigh`,
  `Papers.arxiv_2306_08180.ellipsoidFourierKernelHigh_diag`,
  `Papers.arxiv_2306_08180.ellipsoidFourierKernelHigh_diag_ne_zero`,
  `Papers.arxiv_2306_08180.hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh`.
* `Papers.arxiv_2306_08180.slabInd`, `Papers.arxiv_2306_08180.lintegral_radon_two_le`,
  `Papers.arxiv_2306_08180.lintegral_radon_ge_three_le`,
  `Papers.arxiv_2306_08180.exists_measurable_slab_rep`,
  `Papers.arxiv_2306_08180.radon_congr_ae_of_slab`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`, Section 4.1):
  `\label{volt}`, `\label{volty_2}`.

## Formalization Notes

* In `paper_5.tex`, L650 prints $H_j(\xi, p, p) = \sqrt{s/2}\,p$ instead of $\sqrt{sp/2}$
  (`ellipsoidFourierKernelTwo_diag`).
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Kernel regularity bridge and Fourier-Radon kernels -/

private lemma contDiffOn_pair_open {j : ℕ} (s : ℝ) :
    IsOpen {q : ℝ × ℝ |
      0 < q.1 + q.2 ∧ 0 < (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2} :=
  (isOpen_Ioi.preimage (continuous_fst.add continuous_snd)).inter (isOpen_Ioi.preimage
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦
      (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2))

private lemma volterraTriangle_subset_pair_open {j : ℕ} (hj : j = 0 ∨ j = 1) {s a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) :
    volterraTriangle j a b ⊆ {q : ℝ × ℝ |
      0 < q.1 + q.2 ∧ 0 < (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2} := by
  rintro ⟨p, ω⟩ hq
  have hpω := volterraTriangle_subset_Icc_prod hj a b hq
  have hω_pos : 0 < ω := lt_of_lt_of_le ha hpω.2.1
  have hsum : 0 < p + ω := add_pos (lt_of_lt_of_le ha hpω.1.1) hω_pos
  have hdiff : 0 ≤ (-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2) := by
    rw [show (-1 : ℝ) ^ j * (p ^ 2 - ω ^ 2) = ((-1 : ℝ) ^ j * (p - ω)) * (p + ω) by ring]
    exact mul_nonneg (nonneg_signed_sub_of_mem_volterraTriangle hj hq) hsum.le
  exact ⟨hsum, add_pos_of_nonneg_of_pos hdiff (mul_pos hs (sq_pos_of_pos hω_pos))⟩

private lemma hasSmoothVolterraDerivs_of_contDiffOn_open {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b : ℝ} (m : ℕ) {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hTU : volterraTriangle j a b ⊆ U) {K : ℝ × ℝ → ℝ} (hK : ContDiffOn ℝ ⊤ K U) :
    HasSmoothVolterraDerivs j a b m K := by
  let D : ℕ → ℝ × ℝ → ℝ := Nat.rec K (fun _ f q ↦ fderiv ℝ f q (1, 0))
  have hD : ∀ i : ℕ, ContDiffOn ℝ ⊤ (D i) U := Nat.rec hK fun _ ih ↦
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (ih.fderiv_of_isOpen hU_open le_top)
  refine HasSmoothVolterraDerivs.of_hasDerivWithinAt_seq hj D (fun _ ↦ rfl)
    (fun i _ ↦ (hD i).continuousOn.mono hTU) fun i _ p ω hpω ↦ ?_
  exact (((hD i).differentiableOn (by simp)).differentiableAt
    (hU_open.mem_nhds (hTU (mem_volterraOffDiag.mp hpω).1))).hasFDerivAt.comp_hasDerivAt p
      (HasDerivAt.prodMk (hasDerivAt_id p) (hasDerivAt_const p ω)) |>.hasDerivWithinAt

/-- Smooth kernel factor `H_j(η, p, ω)` for the `n = 2` weakly singular Volterra equation. -/
def ellipsoidFourierKernelTwo (j : ℕ) (s η : ℝ) (q : ℝ × ℝ) : ℝ :=
  evenCos (s * η ^ 2 * (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2)) *
    Real.sqrt (((-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2) / (q.1 + q.2))

/-- Definitional unfolding of `ellipsoidFourierKernelTwo`. -/
theorem ellipsoidFourierKernelTwo_def (j : ℕ) (s η : ℝ) :
    ellipsoidFourierKernelTwo j s η = fun q : ℝ × ℝ ↦
      evenCos (s * η ^ 2 * (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2)) *
        Real.sqrt (((-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2) / (q.1 + q.2)) := by
  rfl

/-- Evaluation formula for `ellipsoidFourierKernelTwo`. -/
@[simp, grind =]
theorem ellipsoidFourierKernelTwo_apply (j : ℕ) (s η : ℝ) (q : ℝ × ℝ) :
    ellipsoidFourierKernelTwo j s η q =
      evenCos (s * η ^ 2 * (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2)) *
        Real.sqrt (((-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2) / (q.1 + q.2)) := by
  rfl

/-- Diagonal evaluation `H_j(η, p, p) = √(s * p / 2)` for `0 < p`. -/
theorem ellipsoidFourierKernelTwo_diag (j : ℕ) {s p : ℝ} (η : ℝ) (hp : 0 < p) :
    ellipsoidFourierKernelTwo j s η (p, p) = Real.sqrt (s * p / 2) := by
  simp only [ellipsoidFourierKernelTwo_apply, sub_self, mul_zero, evenCos_zero, zero_add, one_mul]
  congr 1; field_simp [hp.ne']; ring

/-- Nonvanishing on the diagonal `[a, b]` (`0 < a`, `0 < s`) for `ellipsoidFourierKernelTwo`. -/
theorem ellipsoidFourierKernelTwo_diag_ne_zero (j : ℕ) {s a b p : ℝ} (hs : 0 < s) (ha : 0 < a)
    (η : ℝ) (hp : p ∈ Icc a b) : ellipsoidFourierKernelTwo j s η (p, p) ≠ 0 := by
  rw [ellipsoidFourierKernelTwo_diag j η (lt_of_lt_of_le ha hp.1)]
  exact (Real.sqrt_pos.mpr (div_pos (mul_pos hs (lt_of_lt_of_le ha hp.1)) two_pos)).ne'

/-- `ellipsoidFourierKernelTwo j s η` satisfies `HasContinuousFstDerivOnVolterra j a b`. -/
theorem hasContinuousFstDerivOnVolterra_ellipsoidFourierKernelTwo {j : ℕ} (hj : j = 0 ∨ j = 1)
    {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (η : ℝ) :
    HasContinuousFstDerivOnVolterra j a b (ellipsoidFourierKernelTwo j s η) := by
  let U := {q : ℝ × ℝ | 0 < q.1 + q.2 ∧ 0 < (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2}
  have h_even : ContDiffOn ℝ ⊤
      (fun q : ℝ × ℝ ↦ evenCos (s * η ^ 2 * (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2))) U :=
    contDiff_evenCos.comp_contDiffOn
      (contDiff_const.mul ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2))).contDiffOn
  have h_num : ContDiffOn ℝ ⊤
      (fun q : ℝ × ℝ ↦ (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2) U :=
    ((contDiff_const.mul ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2))).add
      (contDiff_const.mul (contDiff_snd.pow 2))).contDiffOn
  have h_sqrt : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦
      Real.sqrt (((-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2) / (q.1 + q.2))) U :=
    (h_num.div (contDiff_fst.add contDiff_snd).contDiffOn fun _ hq ↦ hq.1.ne').sqrt
      fun _ hq ↦ div_ne_zero hq.2.ne' hq.1.ne'
  rw [ellipsoidFourierKernelTwo_def]
  exact (hasGeneralizedAbelKernel_zero_iff hj a b _).mp
    (hasSmoothVolterraDerivs_of_contDiffOn_open hj (a := a) (b := b) 0
      (contDiffOn_pair_open s) (volterraTriangle_subset_pair_open hj hs ha)
      (h_even.mul h_sqrt)).toHasGeneralizedAbelKernel

/-- Smooth kernel factor `K(p, ω) = K₁(p, ω) K₂(p, ω) K₃(p, ω)` for the `3 ≤ n` generalized Abel
equation. -/
def ellipsoidFourierKernelHigh (n j : ℕ) (s η : ℝ) (q : ℝ × ℝ) : ℝ :=
  (MvPolynomial.sphereSurfaceArea (n - 2) *
    ∫ φ in (0 : ℝ)..Real.pi,
      evenCos (s * η ^ 2 * (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) * (Real.cos φ) ^ 2) *
        (Real.sin φ) ^ (n - 3)) *
    ((q.1 + q.2) ^ (((n : ℝ) - 3) / 2) *
      Real.sqrt ((-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2))

/-- Definitional unfolding of `ellipsoidFourierKernelHigh`. -/
theorem ellipsoidFourierKernelHigh_def (n j : ℕ) (s η : ℝ) :
    ellipsoidFourierKernelHigh n j s η = fun q : ℝ × ℝ ↦
      (MvPolynomial.sphereSurfaceArea (n - 2) * ∫ φ in (0 : ℝ)..Real.pi,
        evenCos (s * η ^ 2 * (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) * (Real.cos φ) ^ 2) *
          (Real.sin φ) ^ (n - 3)) *
        ((q.1 + q.2) ^ (((n : ℝ) - 3) / 2) *
          Real.sqrt ((-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2)) := by
  rfl

/-- Evaluation formula for `ellipsoidFourierKernelHigh`. -/
@[simp, grind =]
theorem ellipsoidFourierKernelHigh_apply (n j : ℕ) (s η : ℝ) (q : ℝ × ℝ) :
    ellipsoidFourierKernelHigh n j s η q =
      (MvPolynomial.sphereSurfaceArea (n - 2) * ∫ φ in (0 : ℝ)..Real.pi,
        evenCos (s * η ^ 2 * (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) * (Real.cos φ) ^ 2) *
          (Real.sin φ) ^ (n - 3)) *
        ((q.1 + q.2) ^ (((n : ℝ) - 3) / 2) *
          Real.sqrt ((-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2)) := by
  rfl

/-- Diagonal evaluation of `ellipsoidFourierKernelHigh` for `0 ≤ p` and `0 ≤ s`. -/
theorem ellipsoidFourierKernelHigh_diag (n j : ℕ) {s p : ℝ} (hs : 0 ≤ s) (η : ℝ) (hp : 0 ≤ p) :
    ellipsoidFourierKernelHigh n j s η (p, p) =
      (MvPolynomial.sphereSurfaceArea (n - 2) * ∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (n - 3)) *
        ((2 * p) ^ (((n : ℝ) - 3) / 2) * (p * Real.sqrt s)) := by
  simp only [ellipsoidFourierKernelHigh_apply, sub_self, mul_zero, zero_mul,
    evenCos_zero, one_mul, zero_add, ← two_mul]
  rw [Real.sqrt_mul hs, Real.sqrt_sq hp, mul_comm (Real.sqrt s) p]

/-- Nonvanishing on the diagonal `[a, b]` (`3 ≤ n`, `0 < a`, `0 < s`) for
`ellipsoidFourierKernelHigh`. -/
theorem ellipsoidFourierKernelHigh_diag_ne_zero {n : ℕ} (hn : 3 ≤ n) (j : ℕ) {s a b p : ℝ}
    (hs : 0 < s) (ha : 0 < a) (η : ℝ) (hp : p ∈ Icc a b) :
    ellipsoidFourierKernelHigh n j s η (p, p) ≠ 0 := by
  have hp_pos : 0 < p := lt_of_lt_of_le ha hp.1
  rw [ellipsoidFourierKernelHigh_diag n j hs.le η hp_pos.le]
  have hsin_pos : 0 < ∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (n - 3) :=
    intervalIntegral.integral_pos Real.pi_pos (Real.continuous_sin.pow (n - 3)).continuousOn
      (fun φ hφ ↦ pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hφ.1.le, hφ.2⟩) _)
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        by simp [Real.sin_pi_div_two]⟩
  exact mul_ne_zero (mul_ne_zero (MvPolynomial.sphereSurfaceArea_pos (by omega)).ne' hsin_pos.ne')
    (mul_ne_zero (Real.rpow_pos_of_pos (by linarith) _).ne'
      (mul_pos hp_pos (Real.sqrt_pos.mpr hs)).ne')

/-- `ellipsoidFourierKernelHigh n j s η` satisfies `HasSmoothVolterraDerivs j a b m` for every
order `m : ℕ`. -/
theorem hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh (n : ℕ) {j : ℕ} (hj : j = 0 ∨ j = 1)
    {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (m : ℕ) (η : ℝ) :
    HasSmoothVolterraDerivs j a b m (ellipsoidFourierKernelHigh n j s η) := by
  let U := {q : ℝ × ℝ | 0 < q.1 + q.2 ∧ 0 < (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2}
  have hK1 : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ MvPolynomial.sphereSurfaceArea (n - 2) *
      ∫ φ in (0 : ℝ)..Real.pi,
        evenCos (s * η ^ 2 * (-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) * (Real.cos φ) ^ 2) *
          (Real.sin φ) ^ (n - 3)) U :=
    contDiffOn_const.mul <| contDiffOn_integral_evenCos_mul_cos_sq Real.pi_pos.le
      (Real.continuous_sin.pow (n - 3)).continuousOn
      (contDiff_const.mul ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2))).contDiffOn
  have hK2 : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ (q.1 + q.2) ^ (((n : ℝ) - 3) / 2)) U :=
    (contDiff_fst.add contDiff_snd).contDiffOn.rpow_const_of_ne fun _ hq ↦ hq.1.ne'
  have hK3 : ContDiffOn ℝ ⊤
      (fun q : ℝ × ℝ ↦ Real.sqrt ((-1 : ℝ) ^ j * (q.1 ^ 2 - q.2 ^ 2) + s * q.2 ^ 2)) U :=
    (((contDiff_const.mul ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2))).add
      (contDiff_const.mul (contDiff_snd.pow 2))).contDiffOn).sqrt fun _ hq ↦ hq.2.ne'
  rw [ellipsoidFourierKernelHigh_def]
  exact hasSmoothVolterraDerivs_of_contDiffOn_open hj (a := a) (b := b) m (contDiffOn_pair_open s)
    (volterraTriangle_subset_pair_open hj hs ha) (hK1.mul (hK2.mul hK3))

/-! ### 2. Slab `ENNReal` Tonelli bounds and measurable representative bridges -/

/-- Joint measurability of `{(p, x₁) | x₁ ∈ radonEllipsoidDomain j (s * p ^ 2)}`. -/
theorem measurableSet_radonEllipsoidDomainProd (j : ℕ) (s : ℝ) :
    MeasurableSet {q : ℝ × ℝ | q.2 ∈ radonEllipsoidDomain j (s * q.1 ^ 2)} := by
  by_cases hj0 : j = 0
  · subst hj0; simp only [radonEllipsoidDomain_zero, mem_Icc]
    exact (isClosed_le (by fun_prop : Continuous fun q : ℝ × ℝ ↦ -Real.sqrt (s * q.1 ^ 2))
      continuous_snd).measurableSet.inter (isClosed_le continuous_snd
        (by fun_prop : Continuous fun q : ℝ × ℝ ↦ Real.sqrt (s * q.1 ^ 2))).measurableSet
  · simp [radonEllipsoidDomain_def, hj0]

/-- Joint measurability of `{(p, r) | r ∈ radonEllipsoidRadiusDomain j (s * p ^ 2)}`. -/
theorem measurableSet_radonEllipsoidRadiusDomainProd (j : ℕ) (s : ℝ) :
    MeasurableSet {q : ℝ × ℝ | q.2 ∈ radonEllipsoidRadiusDomain j (s * q.1 ^ 2)} := by
  by_cases hj0 : j = 0
  · subst hj0; simp only [radonEllipsoidRadiusDomain_zero, mem_Icc]
    exact (isClosed_le continuous_const continuous_snd).measurableSet.inter (isClosed_le
      continuous_snd (by fun_prop : Continuous fun q : ℝ × ℝ ↦ Real.sqrt (s * q.1 ^ 2))
      ).measurableSet
  · simp only [radonEllipsoidRadiusDomain_def, hj0, ↓reduceIte, mem_Ici]
    exact (isClosed_le continuous_const continuous_snd).measurableSet

/-- Square identity `ω^2 = p^2 + (-1)^(j+1) * r^2 / s` when `0 < ω`. -/
theorem height_sq_of_pos {j : ℕ} {s p r : ℝ} (hs : 0 < s)
    (hω : 0 < ellipsoidHyperboloidHeight j s (s * p ^ 2) r) :
    (ellipsoidHyperboloidHeight j s (s * p ^ 2) r) ^ 2 =
      p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2 / s := by
  have harg : 0 < (s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2) / s := by
    by_contra hle; rw [ellipsoidHyperboloidHeight_def,
      Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)] at hω; exact lt_irrefl 0 hω
  rw [ellipsoidHyperboloidHeight_def, Real.sq_sqrt harg.le]; field_simp [hs.ne']

/-- Radius confinement `r ∈ [-b √s, b √s]` whenever `p ∈ [a, b]` and the slice height lies in
`[a, b]`. -/
theorem radius_mem_Icc_of_height_mem {j : ℕ} (hj : j = 0 ∨ j = 1) {s a b p r : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hp : p ∈ Icc a b)
    (hω : ellipsoidHyperboloidHeight j s (s * p ^ 2) r ∈ Icc a b) :
    r ∈ Icc (-(b * Real.sqrt s)) (b * Real.sqrt s) := by
  have hsq : r ^ 2 / s =
      (-1 : ℝ) ^ j * (p ^ 2 - (ellipsoidHyperboloidHeight j s (s * p ^ 2) r) ^ 2) := by
    rw [height_sq_of_pos hs (lt_of_lt_of_le ha hω.1)]; rcases hj with rfl | rfl <;> simp; ring
  have hb_nn : 0 ≤ b := (lt_of_lt_of_le ha hp.1).le.trans hp.2
  have hle_b : r ^ 2 / s ≤ b ^ 2 := by
    rcases hj with rfl | rfl
    · have := sq_le_sq' (by linarith [ha, hp.1, hb_nn]) hp.2
      simp only [pow_zero, one_mul] at hsq
      nlinarith [sq_nonneg (ellipsoidHyperboloidHeight 0 s (s * p ^ 2) r)]
    · have := sq_le_sq' (by linarith [ha, hω.1, hb_nn]) hω.2
      simp only [pow_one, neg_one_mul, neg_sub] at hsq; nlinarith [sq_nonneg p]
  have hr2 : r ^ 2 ≤ (b * Real.sqrt s) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs.le]; exact (div_le_iff₀ hs).mp hle_b
  exact abs_le.mp ((sq_le_sq.mp hr2).trans_eq
    (abs_of_nonneg (mul_nonneg hb_nn (Real.sqrt_nonneg s))))

/-- Uniform upper bound on `ellipsoidHyperboloidWeight` over the slab `[a, b]`. -/
theorem weight_nonneg_and_le {j : ℕ} (hj : j = 0 ∨ j = 1) {s a b p r : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hp : p ∈ Icc a b)
    (hω : ellipsoidHyperboloidHeight j s (s * p ^ 2) r ∈ Icc a b) :
    0 ≤ ellipsoidHyperboloidWeight j s (s * p ^ 2) r ∧
      ellipsoidHyperboloidWeight j s (s * p ^ 2) r ≤
        b * Real.sqrt (s + 1) / (a * Real.sqrt s) := by
  let ω := ellipsoidHyperboloidHeight j s (s * p ^ 2) r
  have hω_sq := height_sq_of_pos hs (lt_of_lt_of_le ha hω.1)
  have hb_nn : 0 ≤ b := (lt_of_lt_of_le ha hp.1).le.trans hp.2
  have hr2 : r ^ 2 ≤ s * b ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg r)
      (abs_le.mpr (radius_mem_Icc_of_height_mem hj hs ha hp hω)) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hs.le] at h; linarith
  have hden_eq : s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2 = s * ω ^ 2 := by
    have h1 : ω ^ 2 = p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2 / s := hω_sq
    rw [h1]; field_simp [hs.ne']
  have hden_lb : a * Real.sqrt s ≤ Real.sqrt (s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2) := by
    rw [hden_eq, Real.sqrt_mul hs.le, Real.sqrt_sq (lt_of_lt_of_le ha hω.1).le, mul_comm a]
    exact mul_le_mul_of_nonneg_left hω.1 (Real.sqrt_nonneg s)
  have hnum_ub : s * p ^ 2 + (1 / s + (-1 : ℝ) ^ (j + 1)) * r ^ 2 ≤ (s + 1) * b ^ 2 := by
    have hω_ub : ω ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [ha, hω.1, hb_nn]) hω.2
    rw [show s * p ^ 2 + (1 / s + (-1 : ℝ) ^ (j + 1)) * r ^ 2 = s * ω ^ 2 + r ^ 2 / s by
      rw [← hden_eq]; ring]
    nlinarith [(div_le_iff₀ hs).mpr (by linarith : r ^ 2 ≤ b ^ 2 * s)]
  have hnum_sqrt : Real.sqrt (s * p ^ 2 + (1 / s + (-1 : ℝ) ^ (j + 1)) * r ^ 2) ≤
      b * Real.sqrt (s + 1) :=
    (Real.sqrt_le_sqrt hnum_ub).trans_eq
      (by rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hb_nn, mul_comm])
  rw [ellipsoidHyperboloidWeight_def]
  exact ⟨div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    div_le_div₀ (mul_nonneg hb_nn (Real.sqrt_nonneg _)) hnum_sqrt
      (mul_pos ha (Real.sqrt_pos.mpr hs)) hden_lb⟩

/-- Joint continuity of `(p, r) ↦ ellipsoidHyperboloidHeight j s (s * p ^ 2) r`. -/
theorem continuous_height_prod (j : ℕ) (s : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ ellipsoidHyperboloidHeight j s (s * q.1 ^ 2) q.2) := by
  simp_rw [ellipsoidHyperboloidHeight_def]; fun_prop

/-- Indicator integrand over a slice fiber for Tonelli `ENNReal` Radon-slab domination. -/
def slabInd {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (s : ℝ) (D : ℝ → Set ℝ) {β : Type*}
    (r_of : β → ℝ) (v_of : β → EuclideanSpace ℝ (Fin (n - 1)))
    (G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (p : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1)))
    (q : β) : ℝ≥0∞ :=
  (D (s * p ^ 2)).indicator (fun r ↦ G (snocVec hn (v_of q + y)
    (ellipsoidHyperboloidHeight j s (s * p ^ 2) r))) (r_of q)

/-- Definitional unfolding of `slabInd`. -/
theorem slabInd_def {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (s : ℝ) (D : ℝ → Set ℝ) {β : Type*}
    (r_of : β → ℝ) (v_of : β → EuclideanSpace ℝ (Fin (n - 1)))
    (G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    slabInd hn j s D r_of v_of G = fun p y q ↦
      (D (s * p ^ 2)).indicator (fun r ↦ G (snocVec hn (v_of q + y)
        (ellipsoidHyperboloidHeight j s (s * p ^ 2) r))) (r_of q) := by
  rfl

/-- Evaluation formula for `slabInd`. -/
@[simp, grind =]
theorem slabInd_apply {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (s : ℝ) (D : ℝ → Set ℝ) {β : Type*}
    (r_of : β → ℝ) (v_of : β → EuclideanSpace ℝ (Fin (n - 1)))
    (G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (p : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1)))
    (q : β) :
    slabInd hn j s D r_of v_of G p y q =
      (D (s * p ^ 2)).indicator (fun r ↦ G (snocVec hn (v_of q + y)
        (ellipsoidHyperboloidHeight j s (s * p ^ 2) r))) (r_of q) := by
  rfl

/-- Joint measurability of `slabInd` on `(ℝ × ℝ^{n-1}) × β`. -/
theorem measurable_slabInd {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (s : ℝ) {D : ℝ → Set ℝ}
    (hD : MeasurableSet {q : ℝ × ℝ | q.2 ∈ D (s * q.1 ^ 2)}) {β : Type*} [MeasurableSpace β]
    {r_of : β → ℝ} {v_of : β → EuclideanSpace ℝ (Fin (n - 1))} (hr : Measurable r_of)
    (hv : Measurable v_of) {G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun z : (ℝ × EuclideanSpace ℝ (Fin (n - 1))) × β ↦
      slabInd hn j s D r_of v_of G z.1.1 z.1.2 z.2) := by
  classical
  have hmap : Measurable fun z : (ℝ × EuclideanSpace ℝ (Fin (n - 1))) × β ↦
      snocVec hn (v_of z.2 + z.1.2)
        (ellipsoidHyperboloidHeight j s (s * z.1.1 ^ 2) (r_of z.2)) :=
    (continuous_snocVec hn).measurable.comp (((hv.comp measurable_snd).add
      (measurable_snd.comp measurable_fst)).prodMk ((continuous_height_prod j s).measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk (hr.comp measurable_snd))))
  exact Measurable.ite (hD.preimage ((measurable_fst.comp measurable_fst).prodMk
    (hr.comp measurable_snd))) (hG.comp hmap) measurable_const

private def heightSlabSet (j : ℕ) (s a b lo hi : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.2 ∈ Icc lo hi ∧ q.1 ∈ Icc a b ∧
    ellipsoidHyperboloidHeight j s (s * q.1 ^ 2) q.2 ∈ Icc a b}

private lemma measurableSet_heightSlabSet (j : ℕ) (s a b lo hi : ℝ) :
    MeasurableSet (heightSlabSet j s a b lo hi) :=
  (measurableSet_Icc.preimage measurable_snd).inter ((measurableSet_Icc.preimage
    measurable_fst).inter (measurableSet_Icc.preimage (continuous_height_prod j s).measurable))

private lemma lintegral_height_comp_p_le {j : ℕ} {s a b r : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hab : a < b) (H : ℝ → ℝ≥0∞) :
    ∫⁻ p in {p ∈ Icc a b | ellipsoidHyperboloidHeight j s (s * p ^ 2) r ∈ Icc a b},
        H (ellipsoidHyperboloidHeight j s (s * p ^ 2) r) ≤
      ENNReal.ofReal (b / a) * ∫⁻ ω : ℝ, H ω := by
  let P : Set ℝ := {p ∈ Icc a b | ellipsoidHyperboloidHeight j s (s * p ^ 2) r ∈ Icc a b}
  let φ : ℝ → ℝ := fun p ↦ ellipsoidHyperboloidHeight j s (s * p ^ 2) r
  have hP_meas : MeasurableSet P := measurableSet_Icc.inter (measurableSet_Icc.preimage
    ((continuous_height_prod j s).comp (continuous_id.prodMk continuous_const)).measurable)
  have hφ_deriv : ∀ p ∈ P, HasDerivWithinAt φ (p / φ p) P p := fun p hp ↦ by
    have hω_pos : 0 < φ p := lt_of_lt_of_le ha hp.2.1
    have harg_ne : (s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2) / s ≠ 0 := fun h0 ↦ by
      rw [show φ p = ellipsoidHyperboloidHeight j s (s * p ^ 2) r from rfl,
        ellipsoidHyperboloidHeight_def, h0, Real.sqrt_zero] at hω_pos; exact lt_irrefl 0 hω_pos
    have hin : HasDerivAt (fun u : ℝ ↦ (s * u ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2) / s)
        (2 * p) p := by
      convert (((hasDerivAt_pow 2 p).const_mul s).add_const
        ((-1 : ℝ) ^ (j + 1) * r ^ 2)).div_const s using 1; field_simp [hs.ne']; ring
    simp_rw [φ, ellipsoidHyperboloidHeight_def]
    refine (hin.sqrt harg_ne).hasDerivWithinAt.congr_deriv ?_
    have hne : Real.sqrt ((s * p ^ 2 + (-1 : ℝ) ^ (j + 1) * r ^ 2) / s) ≠ 0 := by
      rw [← ellipsoidHyperboloidHeight_def]; exact hω_pos.ne'
    field_simp [hne]
  have hφ_inj : Set.InjOn φ P := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hsq : p₁ ^ 2 = p₂ ^ 2 := by
      have h := congrArg (· ^ 2) heq; dsimp only [φ] at h
      rw [height_sq_of_pos hs (lt_of_lt_of_le ha hp₁.2.1),
        height_sq_of_pos hs (lt_of_lt_of_le ha hp₂.2.1)] at h; linarith
    exact (Real.sqrt_sq (lt_of_lt_of_le ha hp₁.1.1).le).symm.trans
      ((congrArg Real.sqrt hsq).trans (Real.sqrt_sq (lt_of_lt_of_le ha hp₂.1.1).le))
  have hle_left : ENNReal.ofReal (a / b) * ∫⁻ p in P, H (φ p) ≤
      ∫⁻ p in P, ENNReal.ofReal |p / φ p| * H (φ p) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hP_meas fun p hp ↦ mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal ?_) bot_le
    have hp_pos : 0 < p := lt_of_lt_of_le ha hp.1.1
    have hω_pos : 0 < φ p := lt_of_lt_of_le ha hp.2.1
    rw [abs_of_pos (div_pos hp_pos hω_pos)]; exact div_le_div₀ hp_pos.le hp.1.1 hω_pos hp.2.2
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hP_meas hφ_deriv hφ_inj H
  have hmul : ENNReal.ofReal (b / a) * (ENNReal.ofReal (a / b) * ∫⁻ p in P, H (φ p)) ≤
      ENNReal.ofReal (b / a) * ∫⁻ ω : ℝ, H ω := by
    gcongr; exact hle_left.trans (hchg ▸ setLIntegral_le_lintegral (φ '' P) H)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (div_pos (ha.trans hab) ha).le,
    show (b / a) * (a / b) = 1 by field_simp [ha.ne', (ha.trans hab).ne'],
    ENNReal.ofReal_one, one_mul] at hmul

private lemma lintegral_snocVec_eq {n : ℕ} (hn : 1 ≤ n)
    {G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), G (snocVec hn y ω) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), G x := by
  have hmp := (measurePreserving_splitLastCLE_symm hn).lintegral_comp hG
  have hswap := MeasureTheory.lintegral_prod_symm (μ := volume) (ν := volume)
    (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ G (snocVec hn p.1 p.2))
    (hG.comp (continuous_snocVec hn).measurable).aemeasurable
  rw [← hswap, ← Measure.volume_eq_prod]
  simpa only [Function.comp_def, splitLastCLE_symm_apply] using hmp

private lemma lintegral_slab_pair_le {n j : ℕ} (hn : 1 ≤ n) {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [SFinite ν] {s a b lo hi : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b)
    {G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hG : Measurable G) (r_of : β → ℝ)
    (v_of : β → EuclideanSpace ℝ (Fin (n - 1))) (hr_m : Measurable r_of)
    (hv_m : Measurable v_of) :
    (∫⁻ p in Icc a b, ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), ∫⁻ q : β,
        (heightSlabSet j s a b lo hi).indicator (fun w ↦
          G (snocVec hn (v_of q + y) (ellipsoidHyperboloidHeight j s (s * w.1 ^ 2) w.2)))
          (p, r_of q) ∂ν) ≤
      ∫⁻ q : β, (Icc lo hi).indicator (fun _ ↦ ENNReal.ofReal (b / a) * ∫⁻ x, G x) (r_of q)
        ∂ν := by
  let H : (ℝ × EuclideanSpace ℝ (Fin (n - 1))) × β → ℝ≥0∞ := fun z ↦
    (heightSlabSet j s a b lo hi).indicator (fun w ↦
      G (snocVec hn (v_of z.2 + z.1.2) (ellipsoidHyperboloidHeight j s (s * w.1 ^ 2) w.2)))
      (z.1.1, r_of z.2)
  have hH_m : Measurable H := by
    classical
    have hmap : Measurable fun z : (ℝ × EuclideanSpace ℝ (Fin (n - 1))) × β ↦
        snocVec hn (v_of z.2 + z.1.2)
          (ellipsoidHyperboloidHeight j s (s * z.1.1 ^ 2) (r_of z.2)) :=
      (continuous_snocVec hn).measurable.comp ((hv_m.comp measurable_snd).add
        (measurable_snd.comp measurable_fst) |>.prodMk ((continuous_height_prod j s).measurable.comp
          ((measurable_fst.comp measurable_fst).prodMk (hr_m.comp measurable_snd))))
    exact Measurable.ite ((measurableSet_heightSlabSet j s a b lo hi).preimage
      ((measurable_fst.comp measurable_fst).prodMk (hr_m.comp measurable_snd)))
      (hG.comp hmap) measurable_const
  have hpy : ∀ p : ℝ, (∫⁻ y, ∫⁻ q, H ((p, y), q) ∂ν) = ∫⁻ q, (∫⁻ y, H ((p, y), q)) ∂ν :=
    fun p ↦ MeasureTheory.lintegral_lintegral_swap (f := fun y q ↦ H ((p, y), q))
      (hH_m.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
  have hswap : (∫⁻ p in Icc a b, ∫⁻ y, ∫⁻ q, H ((p, y), q) ∂ν) =
      ∫⁻ q, (∫⁻ p in Icc a b, ∫⁻ y, H ((p, y), q)) ∂ν := by
    simp_rw [hpy]
    exact MeasureTheory.lintegral_lintegral_swap (f := fun p q ↦ ∫⁻ y, H ((p, y), q))
      (hH_m.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))).lintegral_prod_right'.aemeasurable
  refine hswap.trans_le (lintegral_mono fun q ↦ ?_)
  by_cases hq : r_of q ∈ Icc lo hi
  · rw [indicator_of_mem hq]
    let P : Set ℝ :=
      {p ∈ Icc a b | ellipsoidHyperboloidHeight j s (s * p ^ 2) (r_of q) ∈ Icc a b}
    have hP_m : MeasurableSet P := measurableSet_Icc.inter (measurableSet_Icc.preimage
      ((continuous_height_prod j s).comp (continuous_id.prodMk continuous_const)).measurable)
    have hrew : (∫⁻ p in Icc a b, ∫⁻ y, H ((p, y), q)) = ∫⁻ p in P, ∫⁻ y,
        G (snocVec hn y (ellipsoidHyperboloidHeight j s (s * p ^ 2) (r_of q))) := by
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator hP_m]
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : p ∈ Icc a b
      · by_cases hω : ellipsoidHyperboloidHeight j s (s * p ^ 2) (r_of q) ∈ Icc a b
        · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ P from ⟨hp, hω⟩)]
          have hpS : (p, r_of q) ∈ heightSlabSet j s a b lo hi := ⟨hq, hp, hω⟩
          simp_rw [H, indicator_of_mem hpS, add_comm (v_of q)]
          exact MeasureTheory.lintegral_add_right_eq_self
            (fun y ↦ G (snocVec hn y (ellipsoidHyperboloidHeight j s (s * p ^ 2) (r_of q)))) _
        · rw [indicator_of_mem hp, indicator_of_notMem (fun h : p ∈ P ↦ hω h.2)]
          simp [H, show (p, r_of q) ∉ heightSlabSet j s a b lo hi from fun h ↦ hω h.2.2]
      · rw [indicator_of_notMem hp, indicator_of_notMem (fun h : p ∈ P ↦ hp h.1)]
    rw [hrew, ← lintegral_snocVec_eq hn hG]
    exact lintegral_height_comp_p_le hs ha hab
      (fun ω ↦ ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)), G (snocVec hn y ω))
  · rw [indicator_of_notMem hq, setLIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ 0)
      fun p _ ↦ by simp [H, show (p, r_of q) ∉ heightSlabSet j s a b lo hi from fun h ↦ hq h.1],
      lintegral_zero]

private lemma lintegral_slabInd_le {n j : ℕ} (hn : 1 ≤ n) {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [SFinite ν] {s a b lo hi : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b)
    {D : ℝ → Set ℝ} (r_of : β → ℝ) (v_of : β → EuclideanSpace ℝ (Fin (n - 1)))
    (hr_m : Measurable r_of) (hv_m : Measurable v_of)
    (hdom : ∀ {p q}, p ∈ Icc a b → r_of q ∈ D (s * p ^ 2) →
      ellipsoidHyperboloidHeight j s (s * p ^ 2) (r_of q) ∈ Icc a b → r_of q ∈ Icc lo hi)
    {G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hG_m : Measurable G)
    (hG_supp : ∀ x ∉ slabSet hn a b, G x = 0) :
    (∫⁻ p in Icc a b, ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)),
        ∫⁻ q : β, slabInd hn j s D r_of v_of G p y q ∂ν) ≤
      ∫⁻ q : β, (Icc lo hi).indicator (fun _ ↦ ENNReal.ofReal (b / a) * ∫⁻ x, G x) (r_of q)
        ∂ν := by
  refine (setLIntegral_mono' measurableSet_Icc fun p hp ↦ lintegral_mono fun y ↦
    lintegral_mono fun q ↦ ?_).trans (lintegral_slab_pair_le (j := j) hn ν hs ha hab hG_m r_of
      v_of hr_m hv_m)
  dsimp only [slabInd]
  by_cases hd : r_of q ∈ D (s * p ^ 2)
  · by_cases hS : (p, r_of q) ∈ heightSlabSet j s a b lo hi
    · rw [indicator_of_mem hd, indicator_of_mem hS]
    · rw [indicator_of_mem hd, indicator_of_notMem hS]
      by_cases hω : ellipsoidHyperboloidHeight j s (s * p ^ 2) (r_of q) ∈ Icc a b
      · exact False.elim (hS ⟨hdom hp hd hω, hp, hω⟩)
      · exact le_of_eq (hG_supp _ (by rwa [mem_slabSet_iff, lastCoord_snocVec]))
  · simp [hd]

/-- `ENNReal` Tonelli domination of the `n = 2` ellipsoid/hyperboloid Radon integration fibers
over `p ∈ [a, b]`. -/
theorem lintegral_radon_two_le {j : ℕ} (hj : j = 0 ∨ j = 1) {s a b : ℝ} (hs : 0 < s)
    (ha : 0 < a) (hab : a < b) {G : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hG_m : Measurable G)
    (hG_supp : ∀ x ∉ slabSet (by norm_num : 1 ≤ 2) a b, G x = 0) :
    ∫⁻ p in Icc a b, ∫⁻ y : EuclideanSpace ℝ (Fin 1), ∫⁻ x₁ : ℝ,
        slabInd (by norm_num : 1 ≤ 2) j s (radonEllipsoidDomain j) id finOneEquivReal.symm
          G p y x₁ ≤
      ENNReal.ofReal (2 * b * Real.sqrt s * (b / a)) * ∫⁻ x : EuclideanSpace ℝ (Fin 2), G x := by
  let R₀ := b * Real.sqrt s
  have hbd := lintegral_slabInd_le (by norm_num : 1 ≤ 2) volume hs ha hab (lo := -R₀) (hi := R₀)
    (D := radonEllipsoidDomain j) id finOneEquivReal.symm measurable_id
    finOneEquivReal.symm.continuous.measurable (fun hp _ hω ↦ radius_mem_Icc_of_height_mem hj hs ha
      hp hω) hG_m hG_supp
  have hR₀_nn : 0 ≤ R₀ := mul_nonneg (ha.trans hab).le (Real.sqrt_nonneg s)
  refine hbd.trans_eq ?_
  simp only [id_eq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
  rw [mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith),
    show (R₀ - -R₀) * (b / a) = 2 * b * Real.sqrt s * (b / a) by dsimp only [R₀]; ring]

/-- `ENNReal` Tonelli domination of the `3 ≤ n` ellipsoid/hyperboloid Radon integration fibers
over `p ∈ [a, b]`. -/
theorem lintegral_radon_ge_three_le {n j : ℕ} (hn : 3 ≤ n) (hj : j = 0 ∨ j = 1)
    {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b) {G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hG_m : Measurable G) (hG_supp : ∀ x ∉ slabSet (by omega) a b, G x = 0) :
    ∫⁻ p in Icc a b, ∫⁻ y : EuclideanSpace ℝ (Fin (n - 1)),
        ∫⁻ q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
          slabInd (by omega : 1 ≤ n) j s (radonEllipsoidRadiusDomain j) Prod.fst
            (fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
              q.1 • (q.2 : EuclideanSpace ℝ (Fin (n - 1)))) G p y q
            ∂(volume.prod volume.toSphere) ≤
      ENNReal.ofReal (b * Real.sqrt s * MvPolynomial.sphereSurfaceArea (n - 1) * (b / a)) *
        ∫⁻ x : EuclideanSpace ℝ (Fin n), G x := by
  let R₀ := b * Real.sqrt s
  have hbd := lintegral_slabInd_le (by omega : 1 ≤ n) (volume.prod volume.toSphere) hs ha hab
    (lo := 0) (hi := R₀) (D := radonEllipsoidRadiusDomain j) Prod.fst
    (fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
      q.1 • (q.2 : EuclideanSpace ℝ (Fin (n - 1))))
    measurable_fst (measurable_fst.smul (continuous_subtype_val.measurable.comp measurable_snd))
    (fun hp hd hω ↦ ⟨by rcases hj with rfl | rfl <;> simp_all,
      (radius_mem_Icc_of_height_mem hj hs ha hp hω).2⟩) hG_m hG_supp
  have hR₀_nn : 0 ≤ R₀ := mul_nonneg (ha.trans hab).le (Real.sqrt_nonneg s)
  have harea_nn : 0 ≤ MvPolynomial.sphereSurfaceArea (n - 1) :=
    (MvPolynomial.sphereSurfaceArea_pos (by omega : 1 ≤ n - 1)).le
  refine hbd.trans_eq ?_
  rw [MeasureTheory.lintegral_prod
      (fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
        (Icc 0 R₀).indicator (fun _ ↦ ENNReal.ofReal (b / a) * ∫⁻ x, G x) q.1)
    ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).aemeasurable]
  simp only [lintegral_const, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    ← MvPolynomial.sphereSurfaceArea_def]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Icc,
    setLIntegral_const, Real.volume_Icc, sub_zero,
    show (ENNReal.ofReal (b / a) * ∫⁻ x, G x) * ENNReal.ofReal R₀ *
        ENNReal.ofReal (MvPolynomial.sphereSurfaceArea (n - 1)) = (ENNReal.ofReal R₀ *
        ENNReal.ofReal (MvPolynomial.sphereSurfaceArea (n - 1)) * ENNReal.ofReal (b / a)) *
        ∫⁻ x, G x by ring,
    ← ENNReal.ofReal_mul hR₀_nn, ← ENNReal.ofReal_mul (mul_nonneg hR₀_nn harea_nn)]

/-- Negation stability for `IsL2CompactSupportOn`. -/
theorem isL2CompactSupportOn_neg {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn S f) :
    IsL2CompactSupportOn S (-f) :=
  (isL2CompactSupportOn_iff _ _).mpr ⟨hf.memLp.neg, hf.hasCompactSupport.neg, fun _ hx ↦
    hf.support_subset (Function.mem_support.mpr (neg_ne_zero.mp (Function.mem_support.mp hx)))⟩

/-- Indicator restriction stability for `IsL2CompactSupportOn`. -/
theorem isL2CompactSupportOn_indicator {n : ℕ} {S T : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn T f) :
    IsL2CompactSupportOn (S ∩ T) (S.indicator f) :=
  (isL2CompactSupportOn_iff _ _).mpr ⟨hf.memLp.indicator hS.nullMeasurableSet,
    hf.hasCompactSupport.mono' fun _ hx ↦ subset_tsupport f fun h0 ↦ hx (by simp [h0]),
    fun _ hx ↦ ⟨support_indicator_subset hx, hf.support_subset fun h0 ↦ hx (by simp [h0])⟩⟩

/-- Existence of a strictly measurable representative `f₀` in `L^2_c(slabSet a b)` agreeing a.e.
with `f`. -/
theorem exists_measurable_slab_rep {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn (slabSet hn a b) f) :
    ∃ f₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable f₀ ∧ IsL2CompactSupportOn (slabSet hn a b) f₀ ∧ f₀ =ᵐ[volume] f := by
  obtain ⟨R, _, hR_sub⟩ := hf.exists_closedBall_support
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R ∩ slabSet hn a b
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator (hf.memLp.aestronglyMeasurable.mk f)
  have hf_ae : f₀ =ᵐ[volume] f := by
    have hK_f : K.indicator f = f := by
      ext x; by_cases hxK : x ∈ K <;> [simp [hxK]; simp [hxK, by_contra fun hne ↦ hxK
        ⟨hR_sub (Function.mem_support.mpr hne), hf.support_subset (Function.mem_support.mpr hne)⟩]]
    exact hK_f ▸ hf.memLp.aestronglyMeasurable.ae_eq_mk.symm.mono fun x hx ↦ by
      by_cases hxK : x ∈ K <;> simp [f₀, hxK, hx]
  exact ⟨f₀, hf.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator
      (Metric.isClosed_closedBall.measurableSet.inter (measurableSet_slabSet hn a b)),
    (isL2CompactSupportOn_iff _ _).mpr ⟨hf.memLp.ae_eq hf_ae.symm,
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦
        by_contra fun hxB ↦ absurd (by simp [f₀, show x ∉ K from fun h ↦ hxB h.1])
          (Function.mem_support.mp hx),
      fun x hx ↦ by_contra fun hslab ↦ absurd (by simp [f₀, show x ∉ K from fun h ↦ hslab h.2])
        (Function.mem_support.mp hx)⟩, hf_ae⟩

/-- Unit `enorm` of the complex Fourier character `exp (-i ⟪y, ξ⟫)`. -/
theorem enorm_cexp_neg_inner_mul_I {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y ξ : E) : ‖Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))‖ₑ = 1 := by
  rw [← neg_mul, show -(⟪y, ξ⟫_ℝ : ℂ) = ((-⟪y, ξ⟫_ℝ : ℝ) : ℂ) by push_cast; ring]
  exact Complex.eNorm_exp_ofReal_mul_I (-⟪y, ξ⟫_ℝ)

/-- Almost every point of `[a, b]` lies in `(a, b)`. -/
theorem ae_mem_Ioo_of_Icc (a b : ℝ) : ∀ᵐ p ∂(volume.restrict (Icc a b)), p ∈ Ioo a b := by
  have hne : ∀ c : ℝ, ∀ᵐ p ∂(volume.restrict (Icc a b)), p ≠ c :=
    fun c ↦ ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne a, hne b] with p hp hpa hpb
  exact ⟨lt_of_le_of_ne hp.1 hpa.symm, lt_of_le_of_ne hp.2 hpb⟩

/-- A.e.-invariance of `radonEllipsoidHyperboloid` over `(p, y)` under a.e.-equality on
`slabSet a b`. -/
theorem radon_congr_ae_of_slab {n j : ℕ} (hn : 2 ≤ n) (hj : j = 0 ∨ j = 1) {s a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hab : a < b) {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : IsL2CompactSupportOn (slabSet (by omega) a b) g₁)
    (hg₂ : IsL2CompactSupportOn (slabSet (by omega) a b) g₂) (hae : g₁ =ᵐ[volume] g₂) :
    ∀ᵐ p ∂(volume.restrict (Icc a b)), ∀ᵐ y : EuclideanSpace ℝ (Fin (n - 1)),
      radonEllipsoidHyperboloid hn j s g₁ (s * p ^ 2) y =
        radonEllipsoidHyperboloid hn j s g₂ (s * p ^ 2) y := by
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_vol⟩ :=
    MeasureTheory.exists_measurable_superset_of_null (ae_iff.mp hae)
  let N := N₀ ∩ slabSet (by omega : 1 ≤ n) a b
  have hN_meas : MeasurableSet N := hN₀_meas.inter (measurableSet_slabSet (by omega) a b)
  have hN_vol : volume N = 0 :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq hN₀_vol) bot_le
  have hge : ∀ x ∉ N, g₁ x = g₂ x := fun x hx ↦ by
    by_cases hslab : x ∈ slabSet (by omega : 1 ≤ n) a b
    · by_contra hne; exact hx ⟨hN₀_sub hne, hslab⟩
    · rw [by_contra fun hne ↦ hslab (hg₁.support_subset (Function.mem_support.mpr hne)),
        by_contra fun hne ↦ hslab (hg₂.support_subset (Function.mem_support.mpr hne))]
  let indN : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := N.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN_meas
  have hN_int : ∫⁻ x, indN x = 0 := by simp [indN, lintegral_indicator_one hN_meas, hN_vol]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hΦ_m := measurable_slabInd (by norm_num : 1 ≤ 2) j s
      (measurableSet_radonEllipsoidDomainProd j s) measurable_id
      finOneEquivReal.symm.continuous.measurable hindN
    have hle := lintegral_radon_two_le hj hs ha hab hindN
      fun x hx ↦ indicator_of_notMem (fun hxN ↦ hx (inter_subset_right hxN)) _
    rw [hN_int, mul_zero] at hle
    filter_upwards [(lintegral_eq_zero_iff
      hΦ_m.lintegral_prod_right'.lintegral_prod_right').mp (le_antisymm hle bot_le)] with p hp
    filter_upwards [(lintegral_eq_zero_iff
      (hΦ_m.lintegral_prod_right'.comp (measurable_const.prodMk measurable_id))).mp hp] with y hy
    rw [radonEllipsoidHyperboloid_two, radonEllipsoidHyperboloid_two]
    refine setIntegral_congr_ae (measurableSet_radonEllipsoidDomain j (s * p ^ 2)) ?_
    filter_upwards [(lintegral_eq_zero_iff
      (hΦ_m.comp (measurable_const.prodMk measurable_id))).mp hy] with x₁ hx₁ hdom
    have hxN : snocVec (by norm_num : 1 ≤ 2) (y + finOneEquivReal.symm x₁)
        (ellipsoidHyperboloidHeight j s (s * p ^ 2) x₁) ∉ N := by
      intro hmem; rw [add_comm] at hmem; simp [slabInd, indN, hdom, hmem] at hx₁
    rw [hge _ hxN]
  · let v_of : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 →
        EuclideanSpace ℝ (Fin (n - 1)) := fun q ↦ q.1 • (q.2 : EuclideanSpace ℝ (Fin (n - 1)))
    have hv_m : Measurable v_of :=
      measurable_fst.smul (continuous_subtype_val.measurable.comp measurable_snd)
    have hΦ_m := measurable_slabInd (by omega : 1 ≤ n) j s
      (measurableSet_radonEllipsoidRadiusDomainProd j s) measurable_fst hv_m hindN
    have hle := lintegral_radon_ge_three_le hn3 hj hs ha hab hindN
      fun x hx ↦ indicator_of_notMem (fun hxN ↦ hx (inter_subset_right hxN)) _
    rw [hN_int, mul_zero] at hle
    filter_upwards [(lintegral_eq_zero_iff
      hΦ_m.lintegral_prod_right'.lintegral_prod_right').mp (le_antisymm hle bot_le)] with p hp
    filter_upwards [(lintegral_eq_zero_iff
      (hΦ_m.lintegral_prod_right'.comp (measurable_const.prodMk measurable_id))).mp hp] with y hy
    rw [radonEllipsoidHyperboloid_of_three_le hn3, radonEllipsoidHyperboloid_of_three_le hn3]
    have hΦ_py : Measurable (fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 ↦
        slabInd (by omega : 1 ≤ n) j s (radonEllipsoidRadiusDomain j) Prod.fst v_of indN p y q) :=
      hΦ_m.comp ((measurable_const (a := (p, y))).prodMk measurable_id)
    simp only [Function.comp_apply, id_eq, Pi.zero_apply] at hy
    rw [MeasureTheory.lintegral_prod _ hΦ_py.aemeasurable] at hy
    refine setIntegral_congr_ae (measurableSet_radonEllipsoidRadiusDomain j (s * p ^ 2)) ?_
    filter_upwards [(lintegral_eq_zero_iff hΦ_py.lintegral_prod_right').mp hy] with r hr hdom
    refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [(lintegral_eq_zero_iff
      (hΦ_py.comp ((measurable_const (a := r)).prodMk measurable_id))).mp hr] with Θ hΘ
    have hxN : snocVec (by omega) (r • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y)
        (ellipsoidHyperboloidHeight j s (s * p ^ 2) r) ∉ N := by
      intro hmem; simp [slabInd, v_of, indN, hdom, hmem] at hΘ
    rw [hge _ hxN]

end Papers.arxiv_2306_08180

end
end
