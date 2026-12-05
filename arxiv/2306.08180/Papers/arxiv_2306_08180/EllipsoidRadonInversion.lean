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

public import Papers.arxiv_2306_08180.EllipsoidFourierBridge

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Translation-Invariant Ellipsoid and Hyperboloid Radon Transform Inversion

Formalizes the main theorems of Section 4.1 of `arXiv:2306.08180v1`:

* Theorem 4.1: `radonEllipsoidHyperboloid_injective_ae`,
  `radonEllipsoidHyperboloid_injective`, `ellipsoidHighOrder_split`, and Neumann-series recovery
  (`partialFourierSlice_re_eq_neumann_tsum_two`, `partialFourierSlice_im_eq_neumann_tsum_two`,
  `partialFourierSlice_re_eq_neumann_tsum_ge_three`,
  `partialFourierSlice_im_eq_neumann_tsum_ge_three`).
* Remark 4.2: `radonEllipsoidHyperboloid_cube_vanish`,
  `radonEllipsoidHyperboloid_cube_support`.
* Corollary 4.3: `odd_ae_of_twoSidedRadon_eq_zero`,
  `twoSidedRadon_eq_zero_of_pointwise_odd`, `twoSidedRadon_nullSpace_odd`.

## Main declarations

* `Papers.arxiv_2306_08180.ellipsoidHighOrder_split`,
  `Papers.arxiv_2306_08180.radonEllipsoidHyperboloid_injective_ae`,
  `Papers.arxiv_2306_08180.radonEllipsoidHyperboloid_injective`.
* `Papers.arxiv_2306_08180.partialFourierSlice_re_eq_neumann_tsum_two`,
  `Papers.arxiv_2306_08180.partialFourierSlice_im_eq_neumann_tsum_two`,
  `Papers.arxiv_2306_08180.partialFourierSlice_re_eq_neumann_tsum_ge_three`,
  `Papers.arxiv_2306_08180.partialFourierSlice_im_eq_neumann_tsum_ge_three`.
* `Papers.arxiv_2306_08180.radonEllipsoidHyperboloid_cube_vanish`,
  `Papers.arxiv_2306_08180.radonEllipsoidHyperboloid_cube_support`,
  `Papers.arxiv_2306_08180.twoSidedRadon_nullSpace_odd`,
  `Papers.arxiv_2306_08180.odd_ae_of_twoSidedRadon_eq_zero`,
  `Papers.arxiv_2306_08180.twoSidedRadon_eq_zero_of_pointwise_odd`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`, Section 4.1):
  `\label{trans_inv_thm}`, Remark 4.2, `\label{corr_null}`.

## Formalization Notes

None (see `EllipsoidFourierKernels.lean` and `EllipsoidFourierBridge.lean` for Section 4.1 display
errata).
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Main results: Theorem 4.1, Neumann-series recovery, Remark 4.2, and Corollary 4.3 -/

private lemma partialFourierSlice_sub_ae {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn S f₁) (hf₂ : IsL2CompactSupportOn S f₂)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    ∀ᵐ ω ∂volume, partialFourierSlice hn (f₁ - f₂) ξ ω =
      partialFourierSlice hn f₁ ξ ω - partialFourierSlice hn f₂ ξ ω := by
  filter_upwards [integrable_slice_ae hn hf₁, integrable_slice_ae hn hf₂] with ω h1 h2
  have hint : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Integrable (fun y ↦ g (snocVec hn y ω)) volume →
      Integrable (fun y ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * (g (snocVec hn y ω) : ℂ))
        volume := fun g hg ↦ hg.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable))
    (.of_forall fun y ↦ by
      rw [norm_mul, show ‖Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 by
        simpa [← neg_mul] using Complex.norm_exp_ofReal_mul_I (-⟪y, ξ⟫_ℝ),
        one_mul, Complex.norm_real])
  simp only [partialFourierSlice_def, Pi.sub_apply, Complex.ofReal_sub, mul_sub]
  exact integral_sub (hint f₁ h1.1) (hint f₂ h2.1)

/-- Parity split `(n - 3) / 2 = m - β` with `m : ℕ` and `β ∈ [0, 1)` for `3 ≤ n`. -/
theorem ellipsoidHighOrder_split {n : ℕ} (hn : 3 ≤ n) :
    let m : ℕ := if n % 2 = 0 then (n - 2) / 2 else (n - 3) / 2
    let β : ℝ := if n % 2 = 0 then (1 / 2 : ℝ) else 0
    0 ≤ β ∧ β < 1 ∧ (m : ℝ) - β = ((n : ℝ) - 3) / 2 := by
  dsimp only; by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte]
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have : (2 : ℝ) * (((n - 2) / 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [← Nat.cast_two, ← Nat.cast_mul, show 2 * ((n - 2) / 2) = n - 2 by omega,
        Nat.cast_sub (by omega), Nat.cast_ofNat]
    linarith
  · refine ⟨le_rfl, zero_lt_one, ?_⟩
    have : (2 : ℝ) * (((n - 3) / 2 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [← Nat.cast_two, ← Nat.cast_mul, show 2 * ((n - 3) / 2) = n - 3 by omega,
        Nat.cast_sub (by omega), Nat.cast_ofNat]
    linarith

/-- **Theorem 4.1 (`\label{trans_inv_thm}`, a.e. injectivity)**: for `2 ≤ n`, `j = 0` or `j = 1`,
`0 < s`, `0 < a < b`, if `f₁, f₂ ∈ L^2_c({a ≤ x_n ≤ b})` have equal `\mathcal{R}_j f_i (s p^2, y)`
for almost every `p ∈ [a, b]` and almost every `y ∈ ℝ^{n-1}`, then `f₁ = f₂` a.e. on `ℝ^n`. -/
theorem radonEllipsoidHyperboloid_injective_ae {n j : ℕ} (hn : 2 ≤ n) (hj : j = 0 ∨ j = 1)
    {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ᵐ p ∂(volume.restrict (Icc a b)), ∀ᵐ y : EuclideanSpace ℝ (Fin (n - 1)),
      radonEllipsoidHyperboloid hn j s f₁ (s * p ^ 2) y =
        radonEllipsoidHyperboloid hn j s f₂ (s * p ^ 2) y) :
    f₁ =ᵐ[volume] f₂ := by
  have hslice : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)),
      (∀ᵐ ω ∂(volume.restrict (Icc a b)), (partialFourierSlice (by omega) (f₁ - f₂) ξ ω).re = 0) ∧
      (∀ᵐ ω ∂(volume.restrict (Icc a b)),
        (partialFourierSlice (by omega) (f₁ - f₂) ξ ω).im = 0) := fun ξ ↦ by
    have hf_eq : (fun p ↦ ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
          Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
            (radonEllipsoidHyperboloid hn j s f₁ (s * p ^ 2) y : ℂ))
          =ᵐ[volume.restrict (Icc a b)] fun p ↦ ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
          Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
            (radonEllipsoidHyperboloid hn j s f₂ (s * p ^ 2) y : ℂ) :=
      heq.mono fun _ hp ↦ integral_congr_ae (hp.mono fun _ hy ↦ by dsimp only; rw [hy])
    have hre_im :
        (fun ω ↦ (partialFourierSlice (by omega : 1 ≤ n) f₁ ξ ω).re)
          =ᵐ[volume.restrict (Icc a b)]
            (fun ω ↦ (partialFourierSlice (by omega : 1 ≤ n) f₂ ξ ω).re) ∧
        (fun ω ↦ (partialFourierSlice (by omega : 1 ≤ n) f₁ ξ ω).im)
          =ᵐ[volume.restrict (Icc a b)]
            (fun ω ↦ (partialFourierSlice (by omega : 1 ≤ n) f₂ ξ ω).im) := by
      rcases eq_or_lt_of_le hn with rfl | hn3
      · obtain ⟨h1r, h1i⟩ := partialFourier_radonEllipsoidHyperboloid_two hj hs ha hab hf₁ ξ
        obtain ⟨h2r, h2i⟩ := partialFourier_radonEllipsoidHyperboloid_two hj hs ha hab hf₂ ξ
        have hK :=
          hasContinuousFstDerivOnVolterra_ellipsoidFourierKernelTwo hj (b := b) hs ha (ξ 0)
        refine ⟨weaklySingularVolterra_injective_ae (β := 1 / 2) hj hab.le (by norm_num)
            (by norm_num) hK (fun p hp ↦ ellipsoidFourierKernelTwo_diag_ne_zero j hs ha (ξ 0) hp)
            (memLp_partialFourierSlice_re (by omega) a b hf₁ ξ)
            (memLp_partialFourierSlice_re (by omega) a b hf₂ ξ)
            (by filter_upwards [h1r, h2r, hf_eq] with _ h1 h2 he
                exact mul_left_cancel₀ two_ne_zero
                  (h1.symm.trans ((congrArg Complex.re he).trans h2))),
          weaklySingularVolterra_injective_ae (β := 1 / 2) hj hab.le (by norm_num)
            (by norm_num) hK (fun p hp ↦ ellipsoidFourierKernelTwo_diag_ne_zero j hs ha (ξ 0) hp)
            (memLp_partialFourierSlice_im (by omega) a b hf₁ ξ)
            (memLp_partialFourierSlice_im (by omega) a b hf₂ ξ)
            (by filter_upwards [h1i, h2i, hf_eq] with _ h1 h2 he
                exact mul_left_cancel₀ two_ne_zero
                  (h1.symm.trans ((congrArg Complex.im he).trans h2)))⟩
      · obtain ⟨hβ0, hβ1, hmβ⟩ := ellipsoidHighOrder_split hn3
        let m : ℕ := if n % 2 = 0 then (n - 2) / 2 else (n - 3) / 2
        obtain ⟨h1r, h1i⟩ :=
          partialFourier_radonEllipsoidHyperboloid_ge_three hn3 hj hs ha hab hf₁ ξ
        obtain ⟨h2r, h2i⟩ :=
          partialFourier_radonEllipsoidHyperboloid_ge_three hn3 hj hs ha hab hf₂ ξ
        have hK := hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh n hj hs ha m (b := b) ‖ξ‖
        have hdiag : ∀ p ∈ Icc a b, ellipsoidFourierKernelHigh n j s ‖ξ‖ (p, p) ≠ 0 :=
          fun p hp ↦ ellipsoidFourierKernelHigh_diag_ne_zero hn3 j hs ha ‖ξ‖ hp
        have hs_ne : s ^ (((n : ℝ) - 2) / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
        refine ⟨generalizedAbel_injective_ae_of_smooth hj hab.le hβ0 hβ1 hK hdiag
            (memLp_partialFourierSlice_re (by omega) a b hf₁ ξ)
            (memLp_partialFourierSlice_re (by omega) a b hf₂ ξ)
            (by rw [hmβ]; filter_upwards [h1r, h2r, hf_eq] with _ h1 h2 he
                exact mul_left_cancel₀ hs_ne (h1.symm.trans ((congrArg Complex.re he).trans h2))),
          generalizedAbel_injective_ae_of_smooth hj hab.le hβ0 hβ1 hK hdiag
            (memLp_partialFourierSlice_im (by omega) a b hf₁ ξ)
            (memLp_partialFourierSlice_im (by omega) a b hf₂ ξ)
            (by rw [hmβ]; filter_upwards [h1i, h2i, hf_eq] with _ h1 h2 he
                exact mul_left_cancel₀ hs_ne (h1.symm.trans ((congrArg Complex.im he).trans h2)))⟩
    have hsub := ae_restrict_of_ae (s := Icc a b) (partialFourierSlice_sub_ae (by omega) hf₁ hf₂ ξ)
    exact ⟨by filter_upwards [hsub, hre_im.1] with ω h1 h2; rw [h1, Complex.sub_re, h2, sub_self],
      by filter_upwards [hsub, hre_im.2] with ω h1 h2; rw [h1, Complex.sub_im, h2, sub_self]⟩
  exact (ae_eq_zero_of_forall_partialFourierSlice_re_im_ae_eq_zero (by omega) (hf₁.sub hf₂)
    (fun ξ ↦ (hslice ξ).1) (fun ξ ↦ (hslice ξ).2)).mono fun x hx ↦ sub_eq_zero.mp hx

/-- **Theorem 4.1**: `\mathcal{R}_j` (`j = 0, 1`) is injective on
`L^2_c({a ≤ x_n ≤ b})` for `2 ≤ n`, `0 < s`, and `0 < a < b`. -/
theorem radonEllipsoidHyperboloid_injective {n j : ℕ} (hn : 2 ≤ n) (hj : j = 0 ∨ j = 1)
    {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn (slabSet (by omega) a b) f₁)
    (hf₂ : IsL2CompactSupportOn (slabSet (by omega) a b) f₂)
    (heq : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      radonEllipsoidHyperboloid hn j s f₁ (s * p ^ 2) y =
        radonEllipsoidHyperboloid hn j s f₂ (s * p ^ 2) y) :
    f₁ =ᵐ[volume] f₂ :=
  radonEllipsoidHyperboloid_injective_ae hn hj hs ha hab hf₁ hf₂
    ((ae_restrict_mem measurableSet_Icc).mono fun p hp ↦ .of_forall fun y ↦ heq p hp y)

/-- **Neumann-series recovery (`n = 2`, real part)**: recovers `(partialFourierSlice f ξ ·).re`
in `L^2([a, b])` via Tricomi's alternating Neumann series for `ellipsoidFourierKernelTwo`. -/
theorem partialFourierSlice_re_eq_neumann_tsum_two {j : ℕ} (hj : j = 0 ∨ j = 1) {s a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hab : a < b) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsL2CompactSupportOn (slabSet (by norm_num : 1 ≤ 2) a b) f)
    (ξ : EuclideanSpace ℝ (Fin 1)) {rhs : ℝ → ℝ} (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hantideriv : abelTransform j a b (1 / 2) (fun p ↦ (1 / 2 : ℝ) *
        (∫ y : EuclideanSpace ℝ (Fin 1), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (radonEllipsoidHyperboloid (le_refl 2) j s f (s * p ^ 2) y : ℂ)).re)
        =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p,
        abelTransformKernel (1 / 2) (ellipsoidFourierKernelTwo j s (ξ 0)) (r, r) * rhs r) :
    (memLp_partialFourierSlice_re (by norm_num : 1 ≤ 2) a b hf ξ).toLp
        (fun ω ↦ (partialFourierSlice (by norm_num : 1 ≤ 2) f ξ ω).re) =
      ∑' m : ℕ, (-1 : ℝ) ^ m • ((volterraTriangleIntegralCLM hj a b
        (continuousVolterraKernelL2 j a b
          (normalizedVolterraKernel j (1 / 2) (ellipsoidFourierKernelTwo j s (ξ 0))
            (volterraFstDeriv j a b (ellipsoidFourierKernelTwo j s (ξ 0))
              (hasContinuousFstDerivOnVolterra_ellipsoidFourierKernelTwo hj hs ha (ξ 0))))
          (continuousOn_normalizedVolterraKernel hj (by norm_num) (by norm_num)
            (hasContinuousFstDerivOnVolterra_ellipsoidFourierKernelTwo hj hs ha (ξ 0))
            (fun p hp ↦ ellipsoidFourierKernelTwo_diag_ne_zero j hs ha (ξ 0) hp)))) ^ m)
        (hrhs.toLp rhs) :=
  weaklySingularVolterra_eq_neumann_tsum hj hab.le (by norm_num) (by norm_num)
    (hasContinuousFstDerivOnVolterra_ellipsoidFourierKernelTwo hj hs ha (ξ 0))
    (fun p hp ↦ ellipsoidFourierKernelTwo_diag_ne_zero j hs ha (ξ 0) hp)
    (memLp_partialFourierSlice_re (by norm_num : 1 ≤ 2) a b hf ξ) hrhs
    (g := fun p ↦ (1 / 2 : ℝ) * (∫ y : EuclideanSpace ℝ (Fin 1),
      Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
        (radonEllipsoidHyperboloid (le_refl 2) j s f (s * p ^ 2) y : ℂ)).re)
    ((partialFourier_radonEllipsoidHyperboloid_two hj hs ha hab hf ξ).1.mono fun _ h ↦ by
      dsimp only at h ⊢; rw [h]; ring)
    (by simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]; exact hantideriv)

/-- **Neumann-series recovery (`n = 2`, imaginary part)**: recovers
`(partialFourierSlice f ξ ·).im` in `L^2([a, b])` via Tricomi's alternating Neumann series. -/
theorem partialFourierSlice_im_eq_neumann_tsum_two {j : ℕ} (hj : j = 0 ∨ j = 1) {s a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hab : a < b) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsL2CompactSupportOn (slabSet (by norm_num : 1 ≤ 2) a b) f)
    (ξ : EuclideanSpace ℝ (Fin 1)) {rhs : ℝ → ℝ} (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hantideriv : abelTransform j a b (1 / 2) (fun p ↦ (1 / 2 : ℝ) *
        (∫ y : EuclideanSpace ℝ (Fin 1), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (radonEllipsoidHyperboloid (le_refl 2) j s f (s * p ^ 2) y : ℂ)).im)
        =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p,
        abelTransformKernel (1 / 2) (ellipsoidFourierKernelTwo j s (ξ 0)) (r, r) * rhs r) :
    (memLp_partialFourierSlice_im (by norm_num : 1 ≤ 2) a b hf ξ).toLp
        (fun ω ↦ (partialFourierSlice (by norm_num : 1 ≤ 2) f ξ ω).im) =
      ∑' m : ℕ, (-1 : ℝ) ^ m • ((volterraTriangleIntegralCLM hj a b
        (continuousVolterraKernelL2 j a b
          (normalizedVolterraKernel j (1 / 2) (ellipsoidFourierKernelTwo j s (ξ 0))
            (volterraFstDeriv j a b (ellipsoidFourierKernelTwo j s (ξ 0))
              (hasContinuousFstDerivOnVolterra_ellipsoidFourierKernelTwo hj hs ha (ξ 0))))
          (continuousOn_normalizedVolterraKernel hj (by norm_num) (by norm_num)
            (hasContinuousFstDerivOnVolterra_ellipsoidFourierKernelTwo hj hs ha (ξ 0))
          (fun p hp ↦ ellipsoidFourierKernelTwo_diag_ne_zero j hs ha (ξ 0) hp)))) ^ m)
        (hrhs.toLp rhs) :=
  weaklySingularVolterra_eq_neumann_tsum hj hab.le (by norm_num) (by norm_num)
    (hasContinuousFstDerivOnVolterra_ellipsoidFourierKernelTwo hj hs ha (ξ 0))
    (fun p hp ↦ ellipsoidFourierKernelTwo_diag_ne_zero j hs ha (ξ 0) hp)
    (memLp_partialFourierSlice_im (by norm_num : 1 ≤ 2) a b hf ξ) hrhs
    (g := fun p ↦ (1 / 2 : ℝ) * (∫ y : EuclideanSpace ℝ (Fin 1),
      Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
        (radonEllipsoidHyperboloid (le_refl 2) j s f (s * p ^ 2) y : ℂ)).im)
    ((partialFourier_radonEllipsoidHyperboloid_two hj hs ha hab hf ξ).2.mono fun _ h ↦ by
      dsimp only at h ⊢; rw [h]; ring)
    (by simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]; exact hantideriv)

/-- **Neumann-series recovery (`3 ≤ n`, real part)**: recovers `(partialFourierSlice f ξ ·).re`
in `L^2([a, b])` via Tricomi's alternating Neumann series for `ellipsoidFourierKernelHigh`. -/
theorem partialFourierSlice_re_eq_neumann_tsum_ge_three {n j : ℕ} (hn : 3 ≤ n)
    (hj : j = 0 ∨ j = 1) {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn (slabSet (by omega) a b) f)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) {m : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hmβ : (m : ℝ) - β = ((n : ℝ) - 3) / 2) {g₀ rhs : ℝ → ℝ}
    (hg₀ : MemLp g₀ 2 (volume.restrict (Icc a b)))
    (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hg : iteratedVolterraAntideriv j a b m g₀ =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ s ^ (-(((n : ℝ) - 2) / 2)) *
        (∫ y : EuclideanSpace ℝ (Fin (n - 1)), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (radonEllipsoidHyperboloid (by omega) j s f (s * p ^ 2) y : ℂ)).re)
    (hantideriv : (if β = 0 then g₀ else abelTransform j a b β g₀) =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p,
        (if β = 0 then generalizedAbelReducedKernel j a b m β
            (ellipsoidFourierKernelHigh n j s ‖ξ‖)
            (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
              n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel (r, r)
          else abelTransformKernel β (generalizedAbelReducedKernel j a b m β
            (ellipsoidFourierKernelHigh n j s ‖ξ‖)
            (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
              n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel) (r, r)) * rhs r) :
    (memLp_partialFourierSlice_re (by omega) a b hf ξ).toLp
        (fun ω ↦ (partialFourierSlice (by omega) f ξ ω).re) =
      ∑' k : ℕ, (-1 : ℝ) ^ k • ((volterraTriangleIntegralCLM hj a b
        (continuousVolterraKernelL2 j a b
          (normalizedVolterraKernel j β (generalizedAbelReducedKernel j a b m β
            (ellipsoidFourierKernelHigh n j s ‖ξ‖)
            (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
              n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel)
            (volterraFstDeriv j a b (generalizedAbelReducedKernel j a b m β
              (ellipsoidFourierKernelHigh n j s ‖ξ‖)
              (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
                n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel)
              (hasContinuousFstDerivOnVolterra_generalizedAbelReducedKernel hj β
                (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
                  n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel)))
          (continuousOn_normalizedVolterraKernel hj hβ0 hβ1
            (hasContinuousFstDerivOnVolterra_generalizedAbelReducedKernel hj β
              (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
                n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel)
            (fun p hp ↦ generalizedAbelReducedKernel_diag_ne_zero j a b m hβ1
              (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
                n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel
              (ellipsoidFourierKernelHigh_diag_ne_zero hn j hs ha ‖ξ‖ hp))))) ^ k)
        (hrhs.toLp rhs) := by
  have hK := (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh n hj hs ha m
    (b := b) ‖ξ‖).toHasGeneralizedAbelKernel
  refine generalizedAbel_eq_neumann_tsum hj hab.le hβ0 hβ1 hK
    (fun p hp ↦ ellipsoidFourierKernelHigh_diag_ne_zero hn j hs ha ‖ξ‖ hp)
    (memLp_partialFourierSlice_re (by omega) a b hf ξ) hg₀ hrhs ?_ hantideriv
  filter_upwards [hg, (partialFourier_radonEllipsoidHyperboloid_ge_three hn hj hs ha hab hf ξ).1]
    with p h1 h2
  rw [h1, h2, hmβ, ← mul_assoc, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul]

/-- **Neumann-series recovery (`3 ≤ n`, imaginary part)**: recovers
`(partialFourierSlice f ξ ·).im` in `L^2([a, b])` via Tricomi's alternating Neumann series. -/
theorem partialFourierSlice_im_eq_neumann_tsum_ge_three {n j : ℕ} (hn : 3 ≤ n)
    (hj : j = 0 ∨ j = 1) {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn (slabSet (by omega) a b) f)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) {m : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hmβ : (m : ℝ) - β = ((n : ℝ) - 3) / 2) {g₀ rhs : ℝ → ℝ}
    (hg₀ : MemLp g₀ 2 (volume.restrict (Icc a b)))
    (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hg : iteratedVolterraAntideriv j a b m g₀ =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ s ^ (-(((n : ℝ) - 2) / 2)) *
        (∫ y : EuclideanSpace ℝ (Fin (n - 1)), Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (radonEllipsoidHyperboloid (by omega) j s f (s * p ^ 2) y : ℂ)).im)
    (hantideriv : (if β = 0 then g₀ else abelTransform j a b β g₀) =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p,
        (if β = 0 then generalizedAbelReducedKernel j a b m β
            (ellipsoidFourierKernelHigh n j s ‖ξ‖)
            (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
              n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel (r, r)
          else abelTransformKernel β (generalizedAbelReducedKernel j a b m β
            (ellipsoidFourierKernelHigh n j s ‖ξ‖)
            (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
              n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel) (r, r)) * rhs r) :
    (memLp_partialFourierSlice_im (by omega) a b hf ξ).toLp
        (fun ω ↦ (partialFourierSlice (by omega) f ξ ω).im) =
      ∑' k : ℕ, (-1 : ℝ) ^ k • ((volterraTriangleIntegralCLM hj a b
        (continuousVolterraKernelL2 j a b
          (normalizedVolterraKernel j β (generalizedAbelReducedKernel j a b m β
            (ellipsoidFourierKernelHigh n j s ‖ξ‖)
            (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
              n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel)
            (volterraFstDeriv j a b (generalizedAbelReducedKernel j a b m β
              (ellipsoidFourierKernelHigh n j s ‖ξ‖)
              (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
                n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel)
            (hasContinuousFstDerivOnVolterra_generalizedAbelReducedKernel hj β
              (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
                n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel)))
        (continuousOn_normalizedVolterraKernel hj hβ0 hβ1
          (hasContinuousFstDerivOnVolterra_generalizedAbelReducedKernel hj β
            (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
              n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel)
          (fun p hp ↦ generalizedAbelReducedKernel_diag_ne_zero j a b m hβ1
            (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh
              n hj hs ha m ‖ξ‖).toHasGeneralizedAbelKernel
            (ellipsoidFourierKernelHigh_diag_ne_zero hn j hs ha ‖ξ‖ hp))))) ^ k)
        (hrhs.toLp rhs) := by
  have hK := (hasSmoothVolterraDerivs_ellipsoidFourierKernelHigh n hj hs ha m
    (b := b) ‖ξ‖).toHasGeneralizedAbelKernel
  refine generalizedAbel_eq_neumann_tsum hj hab.le hβ0 hβ1 hK
    (fun p hp ↦ ellipsoidFourierKernelHigh_diag_ne_zero hn j hs ha ‖ξ‖ hp)
    (memLp_partialFourierSlice_im (by omega) a b hf ξ) hg₀ hrhs ?_ hantideriv
  filter_upwards [hg, (partialFourier_radonEllipsoidHyperboloid_ge_three hn hj hs ha hab hf ξ).2]
    with p h1 h2
  rw [h1, h2, hmβ, ← mul_assoc, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul]

/-- **Remark 4.2 (vanishing outside `[-(c+b), c+b]^{n-1}`)**: if `f ∈ L^2_c([-c, c]^{n-1} × [a, b])`
and `s = 1`, `j = 0`, then `\mathcal{R}_0 f (t, y) = 0` whenever `√t ∈ [a, b]` and
`y ∉ [-(c + b), c + b]^{n-1}`. -/
theorem radonEllipsoidHyperboloid_cube_vanish {n : ℕ} (hn : 2 ≤ n) {c a b t : ℝ} (_hc : 0 < c)
    (ha : 0 < a) (hab : a < b) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsL2CompactSupportOn {x : EuclideanSpace ℝ (Fin n) |
      (∀ i : Fin (n - 1), x ⟨i.1, by omega⟩ ∈ Icc (-c) c) ∧ lastCoord (by omega) x ∈ Icc a b} f)
    (ht : Real.sqrt t ∈ Icc a b) {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : ∃ i : Fin (n - 1), c + b < |y i|) :
    radonEllipsoidHyperboloid hn 0 1 f t y = 0 := by
  obtain ⟨i, hi⟩ := hy
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [radonEllipsoidHyperboloid_two, radonEllipsoidDomain_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x₁ hx₁ ↦ ?_
    have hgt : c < |y i + x₁| := by
      have htri := abs_sub_abs_le_abs_sub (y i) (-x₁)
      rw [sub_neg_eq_add, abs_neg] at htri; linarith [(abs_le.mpr hx₁).trans ht.2]
    have h0 : f (snocVec (by omega : 1 ≤ 2) (y + finOneEquivReal.symm x₁)
        (ellipsoidHyperboloidHeight 0 1 t x₁)) = 0 := by
      by_contra hne
      have hm := (hf.support_subset (Function.mem_support.mpr hne)).1 i
      simp only [snocVec_apply, show i.1 < 2 - 1 by omega, ↓reduceDIte, PiLp.add_apply,
        finOneEquivReal_symm_apply, mem_Icc, Fin.eta] at hm
      exact absurd (abs_le.mpr hm) (not_le.mpr (Fin.eq_zero i ▸ hgt))
    simp [h0]
  · rw [radonEllipsoidHyperboloid_of_three_le hn3, radonEllipsoidRadiusDomain_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    have hΘ_zero : ∀ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
        ellipsoidHyperboloidWeight 0 1 t r * f (snocVec (by omega)
          (r • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y)
          (ellipsoidHyperboloidHeight 0 1 t r)) = 0 := fun Θ ↦ by
      have hΘi : |((Θ : EuclideanSpace ℝ (Fin (n - 1))) i)| ≤ 1 := by
        simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere Θ] using
          PiLp.norm_apply_le (Θ : EuclideanSpace ℝ (Fin (n - 1))) i
      have hri : |r * (Θ : EuclideanSpace ℝ (Fin (n - 1))) i| ≤ b := by
        rw [abs_mul, abs_of_nonneg hr.1]
        exact (mul_le_mul (hr.2.trans ht.2) hΘi (abs_nonneg _)
          (ha.trans hab).le).trans_eq (mul_one b)
      have hgt : c < |r * (Θ : EuclideanSpace ℝ (Fin (n - 1))) i + y i| := by
        have htri := abs_sub_abs_le_abs_sub (y i) (-(r * (Θ : EuclideanSpace ℝ (Fin (n - 1))) i))
        rw [sub_neg_eq_add, add_comm, abs_neg] at htri; linarith
      have h0 : f (snocVec (by omega) (r • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y)
          (ellipsoidHyperboloidHeight 0 1 t r)) = 0 := by
        by_contra hne
        have hm := (hf.support_subset (Function.mem_support.mpr hne)).1 i
        simp only [snocVec_apply, show i.1 < n - 1 by omega, ↓reduceDIte, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, mem_Icc, Fin.eta] at hm
        exact absurd (abs_le.mpr hm) (not_le.mpr hgt)
      simp [h0]
    simp [hΘ_zero]

/-- **Remark 4.2 (restricted-center sphere inversion)**: if `f₁, f₂ ∈ L^2_c([-c, c]^{n-1} × [a, b])`
(`c > 0`, `0 < a < b`) have equal spherical Radon transforms `\mathcal{R}_0 f_i (t, y)` (`s = 1`)
for all `√t ∈ [a, b]` and all `y ∈ [-(c + b), c + b]^{n-1}`, then `f₁ = f₂` a.e. on `ℝ^n`. -/
theorem radonEllipsoidHyperboloid_cube_support {n : ℕ} (hn : 2 ≤ n) {c a b : ℝ} (hc : 0 < c)
    (ha : 0 < a) (hab : a < b) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : IsL2CompactSupportOn {x : EuclideanSpace ℝ (Fin n) |
      (∀ i : Fin (n - 1), x ⟨i.1, by omega⟩ ∈ Icc (-c) c) ∧ lastCoord (by omega) x ∈ Icc a b} f₁)
    (hf₂ : IsL2CompactSupportOn {x : EuclideanSpace ℝ (Fin n) |
      (∀ i : Fin (n - 1), x ⟨i.1, by omega⟩ ∈ Icc (-c) c) ∧ lastCoord (by omega) x ∈ Icc a b} f₂)
    (heq : ∀ t : ℝ, 0 ≤ t → Real.sqrt t ∈ Icc a b → ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      (∀ i : Fin (n - 1), |y i| ≤ c + b) →
      radonEllipsoidHyperboloid hn 0 1 f₁ t y = radonEllipsoidHyperboloid hn 0 1 f₂ t y) :
    f₁ =ᵐ[volume] f₂ := by
  refine radonEllipsoidHyperboloid_injective hn (Or.inl rfl) zero_lt_one ha hab
    (hf₁.mono (by rintro _ ⟨_, h2⟩; exact (mem_slabSet_iff _).mpr h2))
    (hf₂.mono (by rintro _ ⟨_, h2⟩; exact (mem_slabSet_iff _).mpr h2)) fun p hp y ↦ ?_
  have hp_sq : Real.sqrt (1 * p ^ 2) ∈ Icc a b := by
    rwa [one_mul, Real.sqrt_sq (ha.le.trans hp.1)]
  by_cases hy : ∀ i : Fin (n - 1), |y i| ≤ c + b
  · exact heq (1 * p ^ 2) (by positivity) hp_sq y hy
  · push Not at hy
    rw [radonEllipsoidHyperboloid_cube_vanish hn hc ha hab hf₁ hp_sq hy,
      radonEllipsoidHyperboloid_cube_vanish hn hc ha hab hf₂ hp_sq hy]

private lemma radonEllipsoidHyperboloid_neg {n j : ℕ} (hn : 2 ≤ n) (s : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    radonEllipsoidHyperboloid hn j s (-g) t y = -radonEllipsoidHyperboloid hn j s g t y := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp only [radonEllipsoidHyperboloid_two, Pi.neg_apply, mul_neg, integral_neg]
  · simp only [radonEllipsoidHyperboloid_of_three_le hn3, Pi.neg_apply, mul_neg, integral_neg]

private lemma radonEllipsoidHyperboloid_congr_nonneg_last {n j : ℕ} (hn : 2 ≤ n) (s : ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hge : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ lastCoord (by omega) x → g₁ x = g₂ x)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    radonEllipsoidHyperboloid hn j s g₁ t y = radonEllipsoidHyperboloid hn j s g₂ t y := by
  have hlast : ∀ (z : EuclideanSpace ℝ (Fin (n - 1))) (r : ℝ), 0 ≤ lastCoord (by omega)
      (snocVec (by omega : 1 ≤ n) z (ellipsoidHyperboloidHeight j s t r)) := by
    intro _ _; rw [lastCoord_snocVec, ellipsoidHyperboloidHeight_def]; exact Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [radonEllipsoidHyperboloid_two, radonEllipsoidHyperboloid_two]
    exact setIntegral_congr_fun (measurableSet_radonEllipsoidDomain j t) fun _ _ ↦
      congrArg _ (hge _ (hlast _ _))
  · rw [radonEllipsoidHyperboloid_of_three_le hn3, radonEllipsoidHyperboloid_of_three_le hn3]
    exact setIntegral_congr_fun (measurableSet_radonEllipsoidRadiusDomain j t) fun _ _ ↦
      congrArg _ (integral_congr_ae (.of_forall fun _ ↦ congrArg _ (hge _ (hlast _ _))))

/-- **Corollary 4.3 (`\label{corr_null}`, null-space characterization)**: on `L^2_c(Δ_{a,b})`
(`2 ≤ n`, `j = 0, 1`, `0 < s`, `0 < a < b`), `\mathcal{E}_j f (s p^2, y) = 0` for almost every
`p ∈ [a, b]` and almost every `y ∈ ℝ^{n-1}` if and only if `f` is almost everywhere odd in `x_n`. -/
theorem twoSidedRadon_nullSpace_odd {n j : ℕ} (hn : 2 ≤ n) (hj : j = 0 ∨ j = 1) {s a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hab : a < b) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsL2CompactSupportOn (doubleSlabSet (by omega) a b) f) :
    (∀ᵐ p ∂(volume.restrict (Icc a b)), ∀ᵐ y : EuclideanSpace ℝ (Fin (n - 1)),
        twoSidedRadon hn j s f (s * p ^ 2) y = 0) ↔
      (fun x ↦ f (reflectLast (by omega) x)) =ᵐ[volume] (fun x ↦ -f x) := by
  let Spos := slabSet (by omega : 1 ≤ n) a b
  let Sneg := slabSet (by omega : 1 ≤ n) (-b) (-a)
  let f₁ := Spos.indicator f; let f₂ := Sneg.indicator f
  let f₂t : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f₂ (reflectLast (by omega) x)
  have hf₁ : IsL2CompactSupportOn Spos f₁ :=
    (isL2CompactSupportOn_indicator (measurableSet_slabSet (by omega) a b) hf).mono
      inter_subset_left
  have hf₂ : IsL2CompactSupportOn Sneg f₂ := (isL2CompactSupportOn_indicator
    (measurableSet_slabSet (by omega) (-b) (-a)) hf).mono inter_subset_left
  have hf₂t : IsL2CompactSupportOn Spos f₂t := by
    refine (hf₂.reflect (by omega : 1 ≤ n)).mono ?_
    rw [reflectLast_preimage_slabSet, neg_neg, neg_neg]
  have hf_split : ∀ x, f x = f₁ x + f₂ x := fun x ↦ by
    by_cases hx1 : x ∈ Spos
    · have hx2 : x ∉ Sneg := fun h ↦ by rw [mem_slabSet_iff] at hx1 h; linarith [hx1.1, h.2]
      simp [f₁, f₂, hx1, hx2]
    · by_cases hx2 : x ∈ Sneg
      · simp [f₁, f₂, hx1, hx2]
      · have hfx : f x = 0 := by
          by_contra hne
          rcases (mem_doubleSlabSet_iff (by omega : 1 ≤ n)).mp
              (hf.support_subset (Function.mem_support.mpr hne)) with h | h
          · exact hx1 ((mem_slabSet_iff _).mpr h)
          · exact hx2 ((mem_slabSet_iff _).mpr h)
        simp [f₁, f₂, hx1, hx2, hfx]
  have hR_pos : ∀ t y, radonEllipsoidHyperboloid hn j s f t y =
      radonEllipsoidHyperboloid hn j s f₁ t y := fun t y ↦
    radonEllipsoidHyperboloid_congr_nonneg_last hn s (fun x _ ↦ by
      by_cases hx1 : x ∈ Spos
      · simp [f₁, hx1]
      · have hx2 : x ∉ Sneg := fun h ↦ by rw [mem_slabSet_iff] at h; linarith [h.2]
        rw [hf_split x]; simp [f₁, f₂, hx1, hx2]) t y
  have hR_neg : ∀ t y, radonEllipsoidHyperboloid hn j s (fun x ↦ f (reflectLast (by omega) x)) t y =
      radonEllipsoidHyperboloid hn j s f₂t t y := fun t y ↦
    radonEllipsoidHyperboloid_congr_nonneg_last hn s (fun x hx ↦ by
      have href : reflectLast (by omega) x ∉ Spos := fun h ↦ by
        rw [mem_slabSet_iff, lastCoord_reflectLast, mem_Icc] at h; linarith [h.1, ha, hx]
      rw [hf_split (reflectLast (by omega) x)]; dsimp only [f₁, f₂t]
      rw [indicator_of_notMem href, zero_add]) t y
  constructor
  · intro h
    have h_ae1 : f₁ =ᵐ[volume] -f₂t :=
      radonEllipsoidHyperboloid_injective_ae hn hj hs ha hab hf₁ (isL2CompactSupportOn_neg hf₂t)
        (h.mono fun _ hp ↦ hp.mono fun _ hy ↦ by
          rw [twoSidedRadon_eq_radon_add_reflect, hR_pos, hR_neg] at hy
          rw [radonEllipsoidHyperboloid_neg]; exact eq_neg_of_add_eq_zero_left hy)
    have h_ae2 : (fun x ↦ f₁ (reflectLast (by omega) x)) =ᵐ[volume]
        (fun x ↦ -f₂t (reflectLast (by omega) x)) :=
      (measurePreserving_reflectLast (by omega : 1 ≤ n)).quasiMeasurePreserving.ae_eq_comp h_ae1
    filter_upwards [h_ae1, h_ae2] with x hx1 hx2
    have hx1' : f₁ x = -f₂ (reflectLast (by omega) x) := hx1
    have hx2' : f₂ x = -f₁ (reflectLast (by omega) x) := by
      dsimp only [f₂t] at hx2; rw [reflectLast_reflectLast] at hx2; linarith
    rw [hf_split (reflectLast (by omega) x), hf_split x, hx1', hx2']; ring
  · intro h
    have hswap : ∀ x, reflectLast (by omega) x ∈ Sneg ↔ x ∈ Spos := fun x ↦ by
      rw [← mem_preimage, reflectLast_preimage_slabSet, neg_neg, neg_neg]
    have h_ae : f₁ =ᵐ[volume] -f₂t := h.mono fun x hx ↦ by
      dsimp only [f₁, f₂t, f₂]
      by_cases hx1 : x ∈ Spos
      · simp [hx1, (hswap x).mpr hx1, hx]
      · simp [hx1, mt (hswap x).mp hx1]
    filter_upwards [radon_congr_ae_of_slab hn hj hs ha hab hf₁
      (isL2CompactSupportOn_neg hf₂t) h_ae] with p hp
    filter_upwards [hp] with y hy
    rw [twoSidedRadon_eq_radon_add_reflect, hR_pos, hR_neg, hy,
      radonEllipsoidHyperboloid_neg, neg_add_cancel]

/-- Pointwise-to-a.e. form of Corollary 4.3: if
`\mathcal{E}_j f (s p^2, y) = 0` for all `p ∈ [a, b]` and all `y ∈ ℝ^{n-1}`, then `f` is a.e.
odd in `x_n`. -/
theorem odd_ae_of_twoSidedRadon_eq_zero {n j : ℕ} (hn : 2 ≤ n) (hj : j = 0 ∨ j = 1) {s a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hab : a < b) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsL2CompactSupportOn (doubleSlabSet (by omega) a b) f)
    (hzero : ∀ p ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      twoSidedRadon hn j s f (s * p ^ 2) y = 0) :
    (fun x ↦ f (reflectLast (by omega) x)) =ᵐ[volume] (fun x ↦ -f x) :=
  (twoSidedRadon_nullSpace_odd hn hj hs ha hab hf).mp
    ((ae_restrict_mem measurableSet_Icc).mono fun p hp ↦ .of_forall fun y ↦ hzero p hp y)

/-- Pointwise odd functions in `x_n` lie in the kernel of `\mathcal{E}_j`. -/
theorem twoSidedRadon_eq_zero_of_pointwise_odd {n j : ℕ} (hn : 2 ≤ n) (s : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hodd : ∀ x, f (reflectLast (by omega) x) = -f x)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    twoSidedRadon hn j s f t y = 0 := by
  rw [twoSidedRadon_eq_radon_add_reflect,
    show (fun x ↦ f (reflectLast (by omega) x)) = -f from funext hodd,
    radonEllipsoidHyperboloid_neg, add_neg_cancel]

end Papers.arxiv_2306_08180

end
end
