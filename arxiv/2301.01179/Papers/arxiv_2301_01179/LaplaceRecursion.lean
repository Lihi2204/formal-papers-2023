module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Michael J. Carley, "A Fast Multipole Method for axisymmetric
domains", arXiv:2301.01179 (2023), https://arxiv.org/abs/2301.01179v1. Original
paper copyright (c) 2023 Michael J. Carley, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2301_01179.Derivatives

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Cylindrical Laplace Equation and Arbitrary-Order Radial Recursions for Modal Green's Functions

This module formalizes the remainder of Appendix A (, lines 1162–1200) of
Michael J. Carley, "A Fast Multipole Method for axisymmetric domains" (`arXiv:2301.01179`).
Specifically, it proves:

1. **Cylindrical Laplace PDE for `modalGreens`**:
   Away from source-field collision (`0 < r`, `0 < r₁`, `0 < (r - r₁)² + x²`), the azimuthal
   Fourier mode `G^{(n)}(r, r₁, x)` satisfies
   `(1 / r) ∂_r (r ∂_r G^{(n)}) - (n² / r²) G^{(n)} + ∂_x² G^{(n)} = 0`.
2. **Higher-order Leibniz recursions for `gijk` and `gnbar`**:
   Differentiating the cylindrical Laplace equation `j` times in `r₁`, `k` times in `x`, and `i`
   times in `r` yields explicit finite-sum recursions expressing `g^{(n)}_{i+2, j, k}` and
   `\bar{g}^{(n)}_{i+2, j, k}` in terms of lower-order radial derivatives and
   `\bar{g}^{(n)}_{i, j, k+2}`.
3. **Radial-swap recursion in `r₁`**:
   Exchanging `(r, i)` and `(r₁, j)` via `gnbar_swap_r` gives the corresponding recursion for
   `\bar{g}^{(n)}_{i, j+2, k}`.
4. **Formalization note counterexample for **:
   Demonstrates at `(n, i, j, k, r, r₁, x) = (0, 0, 0, 0, 1, 1, 3)` that omitting the axial
   second-derivative term `- ((k + 1)(k + 2) / ((i + 1)(i + 2))) \bar{g}^{(n)}_{i, j, k+2}`
   from the printed display on lines 1182–1195 yields an unequal quantity.

## Main declarations

* `Papers.arxiv_2301_01179.modalGreens_cylindrical_laplace`,
  `Papers.arxiv_2301_01179.modalGreens_cylindrical_laplace_op`: cylindrical Laplace equation for
  `modalGreens` in expanded and divergence forms.
* `Papers.arxiv_2301_01179.gijk_cylindrical_laplace_multi`,
  `Papers.arxiv_2301_01179.gijk_cylindrical_laplace_deriv`,
  `Papers.arxiv_2301_01179.gijk_add_two_left`: higher-order partial derivatives of the cylindrical
  Laplace equation and radial recurrence for `gijk`.
* `Papers.arxiv_2301_01179.gnbar_add_two_left`,
  `Papers.arxiv_2301_01179.gnbar_add_two_mid`: repaired radial and source-radial recursions for
  normalized Taylor coefficients `gnbar`.
* `Papers.arxiv_2301_01179.gnbarLaplaceRecursionUnrepaired`,
  `Papers.arxiv_2301_01179.gnbar_add_two_left_unrepaired_ne_witness`: concrete refutation of the
  unrepaired formula printed on lines 1182–1195 of `carley2023.tex`.

## Source correspondence

* `carley2023.tex` (`arXiv:2301.01179`, Appendix A,
  , lines 1162–1200):
  -  (lines 1166–1177):
    `Papers.arxiv_2301_01179.modalGreens_cylindrical_laplace`,
    `Papers.arxiv_2301_01179.modalGreens_cylindrical_laplace_op`.
  -  (lines 1181–1196):
    `Papers.arxiv_2301_01179.gijk_cylindrical_laplace_deriv`,
    `Papers.arxiv_2301_01179.gijk_add_two_left`,
    `Papers.arxiv_2301_01179.gnbar_add_two_left`.
  - Lines 1198–1200: `Papers.arxiv_2301_01179.gnbar_add_two_mid`.

## Formalization notes

* In `carley2023.tex` (`arXiv:2301.01179`), the display
  (lines 1181–1196) omits the `- ((k + 1)(k + 2) / ((i + 1)(i + 2))) \bar{g}^{(n)}_{i, j, k+2}`
  term originating from `\partial_x^2 G^{(n)}` in .
  `Papers.arxiv_2301_01179.gnbar_add_two_left` establishes the complete recursion, and
  `Papers.arxiv_2301_01179.gnbar_add_two_left_unrepaired_ne_witness` proves inequality of the
  printed formula at `(n, i, j, k, r, r₁, x) = (0, 0, 0, 0, 1, 1, 3)`.
-/

@[expose] public section

namespace Papers.arxiv_2301_01179

open scoped ContDiff Topology Interval
open MeasureTheory intervalIntegral

/-! ### Kernel derivatives and differentiation under the integral sign -/

private noncomputable def cylRadicand (r r₁ x θ₁ : ℝ) : ℝ :=
  r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2

private lemma cylRadicand_pos {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) (θ₁ : ℝ) :
    0 < cylRadicand r r₁ x θ₁ := by
  have hcos : 0 ≤ 2 * r * r₁ * (1 - Real.cos θ₁) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ₁))
  unfold cylRadicand
  linarith [show r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2 =
    (r - r₁) ^ 2 + x ^ 2 + 2 * r * r₁ * (1 - Real.cos θ₁) by ring]

private noncomputable def cylKernel (r r₁ x θ₁ : ℝ) : ℝ :=
  (4 * Real.pi * Real.sqrt (cylRadicand r r₁ x θ₁))⁻¹

private noncomputable def cylKernelR (r r₁ x θ₁ : ℝ) : ℝ :=
  -(r - r₁ * Real.cos θ₁) /
    (4 * Real.pi * cylRadicand r r₁ x θ₁ * Real.sqrt (cylRadicand r r₁ x θ₁))

private noncomputable def cylKernelRR (r r₁ x θ₁ : ℝ) : ℝ :=
  (3 * (r - r₁ * Real.cos θ₁) ^ 2 - cylRadicand r r₁ x θ₁) /
    (4 * Real.pi * cylRadicand r r₁ x θ₁ ^ 2 * Real.sqrt (cylRadicand r r₁ x θ₁))

private noncomputable def cylKernelX (r r₁ x θ₁ : ℝ) : ℝ :=
  -x / (4 * Real.pi * cylRadicand r r₁ x θ₁ * Real.sqrt (cylRadicand r r₁ x θ₁))

private noncomputable def cylKernelXX (r r₁ x θ₁ : ℝ) : ℝ :=
  (3 * x ^ 2 - cylRadicand r r₁ x θ₁) /
    (4 * Real.pi * cylRadicand r r₁ x θ₁ ^ 2 * Real.sqrt (cylRadicand r r₁ x θ₁))

private noncomputable def cylKernelTheta (r r₁ x θ₁ : ℝ) : ℝ :=
  -(r * r₁ * Real.sin θ₁) /
    (4 * Real.pi * cylRadicand r r₁ x θ₁ * Real.sqrt (cylRadicand r r₁ x θ₁))

private noncomputable def cylKernelThetaTheta (r r₁ x θ₁ : ℝ) : ℝ :=
  (3 * (r * r₁ * Real.sin θ₁) ^ 2 - r * r₁ * Real.cos θ₁ * cylRadicand r r₁ x θ₁) /
    (4 * Real.pi * cylRadicand r r₁ x θ₁ ^ 2 * Real.sqrt (cylRadicand r r₁ x θ₁))

private lemma hasDerivAt_inv_sqrt_chain {f : ℝ → ℝ} {t f' f'' : ℝ} (hf_pos : 0 < f t)
    (hf1 : HasDerivAt f f' t) (hf2 : HasDerivAt (fun s ↦ deriv f s) f'' t) :
    HasDerivAt (fun s ↦ (4 * Real.pi * Real.sqrt (f s))⁻¹)
      (-f' / (8 * Real.pi * f t * Real.sqrt (f t))) t ∧
      HasDerivAt (fun s ↦ -deriv f s / (8 * Real.pi * f s * Real.sqrt (f s)))
        ((3 * f' ^ 2 - 2 * f t * f'') /
          (16 * Real.pi * f t ^ 2 * Real.sqrt (f t))) t := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs_pos : 0 < Real.sqrt (f t) := Real.sqrt_pos.mpr hf_pos
  have hs_ne : Real.sqrt (f t) ≠ 0 := hs_pos.ne'
  have hsq : Real.sqrt (f t) ^ 2 = f t := Real.sq_sqrt hf_pos.le
  have hs_d : HasDerivAt (fun s ↦ Real.sqrt (f s)) (f' / (2 * Real.sqrt (f t))) t :=
    ((Real.hasDerivAt_sqrt hf_pos.ne').comp t hf1).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun s ↦ 4 * Real.pi * Real.sqrt (f s))
      (4 * Real.pi * (f' / (2 * Real.sqrt (f t)))) t := hs_d.const_mul (4 * Real.pi)
  have h1 : HasDerivAt (fun s ↦ (4 * Real.pi * Real.sqrt (f s))⁻¹)
      (-f' / (8 * Real.pi * f t * Real.sqrt (f t))) t := by
    refine (hden_d.inv (by positivity)).congr_deriv ?_
    field_simp
    simp only [hsq]
    ring
  have hden2_d : HasDerivAt (fun s ↦ 8 * Real.pi * f s * Real.sqrt (f s))
      (8 * Real.pi * (f' * Real.sqrt (f t) + f t * (f' / (2 * Real.sqrt (f t))))) t := by
    simpa [mul_assoc] using (hf1.mul hs_d).const_mul (8 * Real.pi)
  have h2 : HasDerivAt (fun s ↦ -deriv f s / (8 * Real.pi * f s * Real.sqrt (f s)))
      ((3 * f' ^ 2 - 2 * f t * f'') / (16 * Real.pi * f t ^ 2 * Real.sqrt (f t))) t := by
    refine (hf2.neg.div hden2_d (by positivity)).congr_deriv ?_
    simp only [Pi.neg_apply, hf1.deriv]
    field_simp
    ring_nf
    simp only [hsq]
    ring
  exact ⟨h1, h2⟩

private lemma hasDerivAt_cylKernel_r {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) (θ₁ : ℝ) :
    HasDerivAt (fun t ↦ cylKernel t r₁ x θ₁) (cylKernelR r r₁ x θ₁) r ∧
      HasDerivAt (fun t ↦ cylKernelR t r₁ x θ₁) (cylKernelRR r r₁ x θ₁) r := by
  have hf_d (t : ℝ) :
      HasDerivAt (fun s ↦ cylRadicand s r₁ x θ₁) (2 * (t - r₁ * Real.cos θ₁)) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + r₁ ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (r₁ ^ 2)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * (2 * r₁ * Real.cos θ₁)) (2 * r₁ * Real.cos θ₁) t := by
      simpa using (hasDerivAt_id t).mul_const (2 * r₁ * Real.cos θ₁)
    convert (hd1.sub hd2).add_const (x ^ 2) using 1
    · ext s; unfold cylRadicand; simp only [Pi.sub_apply]; ring
    · ring
  have hf2 : HasDerivAt (fun t ↦ deriv (fun s ↦ cylRadicand s r₁ x θ₁) t) 2 r := by
    rw [show (fun t ↦ deriv (fun s ↦ cylRadicand s r₁ x θ₁) t) =
      fun t ↦ 2 * t - 2 * r₁ * Real.cos θ₁ from funext fun t ↦ by rw [(hf_d t).deriv]; ring]
    simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).sub_const (2 * r₁ * Real.cos θ₁)
  have hchain := hasDerivAt_inv_sqrt_chain (f := fun t ↦ cylRadicand t r₁ x θ₁)
    (cylRadicand_pos hr hr₁ hsep θ₁) (hf_d r) hf2
  have heqR : (fun t ↦ -deriv (fun s ↦ cylRadicand s r₁ x θ₁) t /
      (8 * Real.pi * cylRadicand t r₁ x θ₁ * Real.sqrt (cylRadicand t r₁ x θ₁))) =
      fun t ↦ cylKernelR t r₁ x θ₁ := by
    ext t; rw [(hf_d t).deriv]; unfold cylKernelR; ring
  refine ⟨hchain.1.congr_deriv (by unfold cylKernelR; ring), ?_⟩
  rw [← heqR]
  exact hchain.2.congr_deriv (by unfold cylKernelRR; ring)

private lemma hasDerivAt_cylKernel_x {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) (θ₁ : ℝ) :
    HasDerivAt (fun t ↦ cylKernel r r₁ t θ₁) (cylKernelX r r₁ x θ₁) x ∧
      HasDerivAt (fun t ↦ cylKernelX r r₁ t θ₁) (cylKernelXX r r₁ x θ₁) x := by
  have hf_d (t : ℝ) : HasDerivAt (fun s ↦ cylRadicand r r₁ s θ₁) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).const_add (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁) using 1
    · ext s; unfold cylRadicand; ring
    · ring
  have hf2 : HasDerivAt (fun t ↦ deriv (fun s ↦ cylRadicand r r₁ s θ₁) t) 2 x := by
    rw [show (fun t ↦ deriv (fun s ↦ cylRadicand r r₁ s θ₁) t) = fun t ↦ 2 * t from
      funext fun t ↦ (hf_d t).deriv]
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hchain := hasDerivAt_inv_sqrt_chain (f := fun t ↦ cylRadicand r r₁ t θ₁)
    (cylRadicand_pos hr hr₁ hsep θ₁) (hf_d x) hf2
  have heqX : (fun t ↦ -deriv (fun s ↦ cylRadicand r r₁ s θ₁) t /
      (8 * Real.pi * cylRadicand r r₁ t θ₁ * Real.sqrt (cylRadicand r r₁ t θ₁))) =
      fun t ↦ cylKernelX r r₁ t θ₁ := by
    ext t; rw [(hf_d t).deriv]; unfold cylKernelX; ring
  refine ⟨hchain.1.congr_deriv (by unfold cylKernelX; ring), ?_⟩
  rw [← heqX]
  exact hchain.2.congr_deriv (by unfold cylKernelXX; ring)

private lemma hasDerivAt_cylKernel_theta {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) (θ₁ : ℝ) :
    HasDerivAt (fun θ ↦ cylKernel r r₁ x θ) (cylKernelTheta r r₁ x θ₁) θ₁ ∧
      HasDerivAt (fun θ ↦ cylKernelTheta r r₁ x θ) (cylKernelThetaTheta r r₁ x θ₁) θ₁ := by
  have hf_d (θ : ℝ) : HasDerivAt (cylRadicand r r₁ x) (2 * r * r₁ * Real.sin θ) θ := by
    have hd1 := (Real.hasDerivAt_cos θ).const_mul (2 * r * r₁)
    convert ((hd1.const_sub (r ^ 2 + r₁ ^ 2)).add_const (x ^ 2)) using 1
    · ext s; unfold cylRadicand; ring
    · ring
  have hf2 : HasDerivAt (fun θ ↦ deriv (cylRadicand r r₁ x) θ) (2 * r * r₁ * Real.cos θ₁) θ₁ := by
    rw [show (fun θ ↦ deriv (cylRadicand r r₁ x) θ) = fun θ ↦ 2 * r * r₁ * Real.sin θ from
      funext fun θ ↦ (hf_d θ).deriv]
    exact (Real.hasDerivAt_sin θ₁).const_mul (2 * r * r₁)
  have hchain := hasDerivAt_inv_sqrt_chain (f := cylRadicand r r₁ x)
    (cylRadicand_pos hr hr₁ hsep θ₁) (hf_d θ₁) hf2
  have heqT : (fun θ ↦ -deriv (cylRadicand r r₁ x) θ /
      (8 * Real.pi * cylRadicand r r₁ x θ * Real.sqrt (cylRadicand r r₁ x θ))) =
      fun θ ↦ cylKernelTheta r r₁ x θ := by
    ext θ; rw [(hf_d θ).deriv]; unfold cylKernelTheta; ring
  refine ⟨hchain.1.congr_deriv (by unfold cylKernelTheta; ring), ?_⟩
  rw [← heqT]
  exact hchain.2.congr_deriv (by unfold cylKernelThetaTheta; ring)

private lemma cylKernel_laplace_pointwise {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) (θ₁ : ℝ) :
    cylKernelRR r r₁ x θ₁ + (1 / r) * cylKernelR r r₁ x θ₁ +
      (1 / r ^ 2) * cylKernelThetaTheta r r₁ x θ₁ + cylKernelXX r r₁ x θ₁ = 0 := by
  have hD_pos : 0 < cylRadicand r r₁ x θ₁ := cylRadicand_pos hr hr₁ hsep θ₁
  have hs_pos : 0 < Real.sqrt (cylRadicand r r₁ x θ₁) := Real.sqrt_pos.mpr hD_pos
  have hr_ne : r ≠ 0 := hr.ne'
  have hD_ne : cylRadicand r r₁ x θ₁ ≠ 0 := hD_pos.ne'
  have hs_ne : Real.sqrt (cylRadicand r r₁ x θ₁) ≠ 0 := hs_pos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold cylKernelRR cylKernelR cylKernelThetaTheta cylKernelXX
  field_simp
  have htrig : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  unfold cylRadicand
  linear_combination 3 * r * r₁ ^ 2 * htrig

private lemma hasDerivAt_intervalIntegral_of_continuousOn
    {F F' : ℝ → ℝ → ℝ} {t₀ : ℝ} {U : Set ℝ} (hU : IsOpen U) (ht₀ : t₀ ∈ U)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (U ×ˢ [[0, 2 * Real.pi]]))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (U ×ˢ [[0, 2 * Real.pi]]))
    (hderiv : ∀ t ∈ U, ∀ θ ∈ [[0, 2 * Real.pi]], HasDerivAt (fun s ↦ F s θ) (F' t θ) t) :
    HasDerivAt (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F t θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F' t₀ θ) t₀ := by
  rcases Metric.isOpen_iff.mp hU t₀ ht₀ with ⟨ε, hε, hball⟩
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hcb_sub : Metric.closedBall t₀ δ ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hcomp : IsCompact (Metric.closedBall t₀ δ ×ˢ [[0, 2 * Real.pi]]) :=
    (isCompact_closedBall t₀ δ).prod isCompact_uIcc
  rcases hcomp.exists_bound_of_continuousOn
      (hF'_cont.mono (Set.prod_mono_left hcb_sub)) with ⟨C, hC⟩
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (F t) (volume.restrict (Ι 0 (2 * Real.pi))) := by
    filter_upwards [hU.mem_nhds ht₀] with t ht
    have hc : ContinuousOn (F t) [[0, 2 * Real.pi]] :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨ht, hθ⟩
    exact hc.aestronglyMeasurable_of_isCompact isCompact_uIcc
      measurableSet_uIcc |>.mono_measure (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl)
  have hF_int : IntervalIntegrable (F t₀) volume 0 (2 * Real.pi) :=
    (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun θ hθ ↦ ⟨ht₀, hθ⟩).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Ι 0 (2 * Real.pi))) := by
    have hc : ContinuousOn (F' t₀) [[0, 2 * Real.pi]] :=
      hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨ht₀, hθ⟩
    exact hc.aestronglyMeasurable_of_isCompact isCompact_uIcc
      measurableSet_uIcc |>.mono_measure (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds t₀ hδ) hF_meas hF_int hF'_meas
    (Filter.Eventually.of_forall fun θ hθ t ht ↦ hC (t, θ) ⟨ht, Set.uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ hθ t ht ↦
      hderiv t (hcb_sub ht) θ (Set.uIoc_subset_uIcc hθ))).2

private lemma gijk_r_integrals (n : ℤ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n 1 0 0 r r₁ x =
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernelR r r₁ x θ₁ ∧
      gijk n 2 0 0 r r₁ x =
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernelRR r r₁ x θ₁ := by
  let U : Set ℝ := {t : ℝ | 0 < t ∧ 0 < (t - r₁) ^ 2 + x ^ 2}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_const (((continuous_id.sub continuous_const).pow 2).add continuous_const))
  have hrU : r ∈ U := ⟨hr, hsep⟩
  have hD_pos : ∀ p ∈ U ×ˢ [[0, 2 * Real.pi]], cylRadicand p.1 r₁ x p.2 ≠ 0 :=
    fun p hp ↦ (cylRadicand_pos hp.1.1 hr₁ hp.1.2 p.2).ne'
  have hs_pos : ∀ p ∈ U ×ˢ [[0, 2 * Real.pi]], Real.sqrt (cylRadicand p.1 r₁ x p.2) ≠ 0 :=
    fun p hp ↦ (Real.sqrt_pos.mpr (cylRadicand_pos hp.1.1 hr₁ hp.1.2 p.2)).ne'
  have hD_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cylRadicand p.1 r₁ x p.2)
      (U ×ˢ [[0, 2 * Real.pi]]) := by unfold cylRadicand; fun_prop
  have hs_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (cylRadicand p.1 r₁ x p.2))
      (U ×ˢ [[0, 2 * Real.pi]]) := hD_cont.sqrt
  have hF0_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos ((n : ℝ) * p.2) * cylKernel p.1 r₁ x p.2)
      (U ×ˢ [[0, 2 * Real.pi]]) := by
    unfold cylKernel
    exact (Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_const.mul hs_cont).inv₀ fun p hp ↦ mul_ne_zero (by positivity) (hs_pos p hp))
  have hF1_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos ((n : ℝ) * p.2) * cylKernelR p.1 r₁ x p.2)
      (U ×ˢ [[0, 2 * Real.pi]]) := by
    unfold cylKernelR
    exact (Continuous.continuousOn (by fun_prop)).mul ((Continuous.continuousOn (by fun_prop)).div
      ((continuousOn_const.mul hD_cont).mul hs_cont) fun p hp ↦
      mul_ne_zero (mul_ne_zero (by positivity) (hD_pos p hp)) (hs_pos p hp))
  have hF2_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.cos ((n : ℝ) * p.2) * cylKernelRR p.1 r₁ x p.2)
      (U ×ˢ [[0, 2 * Real.pi]]) := by
    unfold cylKernelRR
    exact (Continuous.continuousOn (by fun_prop)).mul (((Continuous.continuousOn (by fun_prop)).sub
      hD_cont).div ((continuousOn_const.mul (hD_cont.pow 2)).mul hs_cont) fun p hp ↦
      mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 (hD_pos p hp))) (hs_pos p hp))
  have hd1 (t : ℝ) (ht : t ∈ U) : HasDerivAt (fun s ↦ modalGreens n s r₁ x)
      (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernelR t r₁ x θ₁) t := by
    have heq : (fun s ↦ modalGreens n s r₁ x) =
        fun s ↦ ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernel s r₁ x θ₁ := by
      ext s; rw [modalGreens_def]; congr 1 with θ₁
    rw [heq]
    exact hasDerivAt_intervalIntegral_of_continuousOn hU ht hF0_cont hF1_cont fun s hs θ₁ _ ↦
      (hasDerivAt_cylKernel_r hs.1 hr₁ hs.2 θ₁).1.const_mul _
  have h1_ev : ∀ t ∈ U, gijk n 1 0 0 t r₁ x =
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernelR t r₁ x θ₁ := by
    intro t ht; rw [gijk_succ_r n 0 0 0 ht.1 hr₁ ht.2]
    simpa [gijk_zero_zero_zero] using (hd1 t ht).deriv
  have hd2 : HasDerivAt (fun s ↦ gijk n 1 0 0 s r₁ x)
      (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernelRR r r₁ x θ₁) r :=
    (hasDerivAt_intervalIntegral_of_continuousOn hU hrU hF1_cont hF2_cont fun s hs θ₁ _ ↦
      (hasDerivAt_cylKernel_r hs.1 hr₁ hs.2 θ₁).2.const_mul _).congr_of_eventuallyEq
      (Filter.Eventually.mono (hU.mem_nhds hrU) h1_ev)
  exact ⟨h1_ev r hrU, by rw [gijk_succ_r n 1 0 0 hr hr₁ hsep, hd2.deriv]⟩

private lemma gijk_x_integrals (n : ℤ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n 0 0 1 r r₁ x =
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernelX r r₁ x θ₁ ∧
      gijk n 0 0 2 r r₁ x =
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernelXX r r₁ x θ₁ := by
  let U : Set ℝ := {t : ℝ | 0 < (r - r₁) ^ 2 + t ^ 2}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.add (continuous_id.pow 2))
  have hxU : x ∈ U := hsep
  have hD_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cylRadicand r r₁ p.1 p.2)
      (U ×ˢ [[0, 2 * Real.pi]]) := by unfold cylRadicand; fun_prop
  have hD_pos : ∀ p ∈ U ×ˢ [[0, 2 * Real.pi]], cylRadicand r r₁ p.1 p.2 ≠ 0 :=
    fun p hp ↦ (cylRadicand_pos hr hr₁ hp.1 p.2).ne'
  have hs_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (cylRadicand r r₁ p.1 p.2))
      (U ×ˢ [[0, 2 * Real.pi]]) := hD_cont.sqrt
  have hs_pos : ∀ p ∈ U ×ˢ [[0, 2 * Real.pi]], Real.sqrt (cylRadicand r r₁ p.1 p.2) ≠ 0 :=
    fun p hp ↦ (Real.sqrt_pos.mpr (cylRadicand_pos hr hr₁ hp.1 p.2)).ne'
  have hF0_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos ((n : ℝ) * p.2) * cylKernel r r₁ p.1 p.2)
      (U ×ˢ [[0, 2 * Real.pi]]) := by
    unfold cylKernel
    exact (Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_const.mul hs_cont).inv₀ fun p hp ↦ mul_ne_zero (by positivity) (hs_pos p hp))
  have hF1_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos ((n : ℝ) * p.2) * cylKernelX r r₁ p.1 p.2)
      (U ×ˢ [[0, 2 * Real.pi]]) := by
    unfold cylKernelX
    exact (Continuous.continuousOn (by fun_prop)).mul ((Continuous.continuousOn (by fun_prop)).div
      ((continuousOn_const.mul hD_cont).mul hs_cont) fun p hp ↦
      mul_ne_zero (mul_ne_zero (by positivity) (hD_pos p hp)) (hs_pos p hp))
  have hF2_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.cos ((n : ℝ) * p.2) * cylKernelXX r r₁ p.1 p.2)
      (U ×ˢ [[0, 2 * Real.pi]]) := by
    unfold cylKernelXX
    exact (Continuous.continuousOn (by fun_prop)).mul (((Continuous.continuousOn (by fun_prop)).sub
      hD_cont).div ((continuousOn_const.mul (hD_cont.pow 2)).mul hs_cont) fun p hp ↦
      mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 (hD_pos p hp))) (hs_pos p hp))
  have hd1 (t : ℝ) (ht : t ∈ U) : HasDerivAt (fun s ↦ modalGreens n r r₁ s)
      (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernelX r r₁ t θ₁) t := by
    have heq : (fun s ↦ modalGreens n r r₁ s) =
        fun s ↦ ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernel r r₁ s θ₁ := by
      ext s; rw [modalGreens_def]; congr 1 with θ₁
    rw [heq]
    exact hasDerivAt_intervalIntegral_of_continuousOn hU ht hF0_cont hF1_cont fun s hs θ₁ _ ↦
      (hasDerivAt_cylKernel_x hr hr₁ hs θ₁).1.const_mul _
  have h1_ev : ∀ t ∈ U, gijk n 0 0 1 r r₁ t =
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernelX r r₁ t θ₁ := by
    intro t ht; rw [gijk_succ_x n 0 0 0 hr hr₁ ht]
    simpa [gijk_zero_zero_zero] using (hd1 t ht).deriv
  have hd2 : HasDerivAt (fun s ↦ gijk n 0 0 1 r r₁ s)
      (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernelXX r r₁ x θ₁) x :=
    (hasDerivAt_intervalIntegral_of_continuousOn hU hxU hF1_cont hF2_cont fun s hs θ₁ _ ↦
      (hasDerivAt_cylKernel_x hr hr₁ hs θ₁).2.const_mul _).congr_of_eventuallyEq
      (Filter.Eventually.mono (hU.mem_nhds hxU) h1_ev)
  exact ⟨h1_ev x hxU, by rw [gijk_succ_x n 0 0 1 hr hr₁ hsep, hd2.deriv]⟩

private lemma integral_cos_mul_cylKernelThetaTheta (n : ℤ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ₁) * cylKernelThetaTheta r r₁ x θ₁) =
      -((n : ℝ) ^ 2) * modalGreens n r r₁ x := by
  have hD_ne : ∀ θ₁ : ℝ, cylRadicand r r₁ x θ₁ ≠ 0 :=
    fun θ₁ ↦ (cylRadicand_pos hr hr₁ hsep θ₁).ne'
  have hs_ne : ∀ θ₁ : ℝ, Real.sqrt (cylRadicand r r₁ x θ₁) ≠ 0 :=
    fun θ₁ ↦ (Real.sqrt_pos.mpr (cylRadicand_pos hr hr₁ hsep θ₁)).ne'
  have hKT_cont : Continuous fun θ₁ : ℝ ↦ cylKernelTheta r r₁ x θ₁ := by
    unfold cylKernelTheta cylRadicand
    exact Continuous.div (by fun_prop) (by fun_prop) fun θ₁ ↦
      mul_ne_zero (mul_ne_zero (by positivity) (hD_ne θ₁)) (hs_ne θ₁)
  have hK_cont : Continuous fun θ₁ : ℝ ↦ cylKernel r r₁ x θ₁ := by
    unfold cylKernel cylRadicand
    exact Continuous.inv₀ (by fun_prop) fun θ₁ ↦ mul_ne_zero (by positivity) (hs_ne θ₁)
  have hKTT_cont : Continuous fun θ₁ : ℝ ↦ cylKernelThetaTheta r r₁ x θ₁ := by
    unfold cylKernelThetaTheta cylRadicand
    exact Continuous.div (by fun_prop) (by fun_prop) fun θ₁ ↦
      mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 (hD_ne θ₁))) (hs_ne θ₁)
  have hcos_d (θ₁ : ℝ) : HasDerivAt (fun θ ↦ Real.cos ((n : ℝ) * θ))
      (-(n : ℝ) * Real.sin ((n : ℝ) * θ₁)) θ₁ :=
    ((Real.hasDerivAt_cos ((n : ℝ) * θ₁)).comp θ₁
      ((hasDerivAt_id θ₁).const_mul (n : ℝ))).congr_deriv (by ring)
  have hsin_d (θ₁ : ℝ) : HasDerivAt (fun θ ↦ Real.sin ((n : ℝ) * θ))
      ((n : ℝ) * Real.cos ((n : ℝ) * θ₁)) θ₁ :=
    ((Real.hasDerivAt_sin ((n : ℝ) * θ₁)).comp θ₁
      ((hasDerivAt_id θ₁).const_mul (n : ℝ))).congr_deriv (by ring)
  have hibp1 := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := 2 * Real.pi)
    (u := fun θ ↦ Real.cos ((n : ℝ) * θ)) (v := fun θ ↦ cylKernelTheta r r₁ x θ)
    (u' := fun θ ↦ -(n : ℝ) * Real.sin ((n : ℝ) * θ))
    (v' := fun θ ↦ cylKernelThetaTheta r r₁ x θ)
    (fun θ _ ↦ hcos_d θ) (fun θ _ ↦ (hasDerivAt_cylKernel_theta hr hr₁ hsep θ).2)
    ((by fun_prop : Continuous fun θ ↦ -(n : ℝ) * Real.sin ((n : ℝ) * θ)).intervalIntegrable _ _)
    (hKTT_cont.intervalIntegrable _ _)
  have hibp2 := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := 2 * Real.pi)
    (u := fun θ ↦ Real.sin ((n : ℝ) * θ)) (v := fun θ ↦ cylKernel r r₁ x θ)
    (u' := fun θ ↦ (n : ℝ) * Real.cos ((n : ℝ) * θ))
    (v' := fun θ ↦ cylKernelTheta r r₁ x θ)
    (fun θ _ ↦ hsin_d θ) (fun θ _ ↦ (hasDerivAt_cylKernel_theta hr hr₁ hsep θ).1)
    ((by fun_prop : Continuous fun θ ↦ (n : ℝ) * Real.cos ((n : ℝ) * θ)).intervalIntegrable _ _)
    (hKT_cont.intervalIntegrable _ _)
  have hKT0 : cylKernelTheta r r₁ x 0 = 0 := by simp [cylKernelTheta]
  have hKT2 : cylKernelTheta r r₁ x (2 * Real.pi) = 0 := by simp [cylKernelTheta, Real.sin_two_pi]
  have hsin2 : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  have h_eq1 : (∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((n : ℝ) * θ₁) * cylKernelThetaTheta r r₁ x θ₁) =
      (n : ℝ) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((n : ℝ) * θ₁) * cylKernelTheta r r₁ x θ₁ := by
    have hmul : (∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
        (-(n : ℝ) * Real.sin ((n : ℝ) * θ₁)) * cylKernelTheta r r₁ x θ₁) =
        -(n : ℝ) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
          Real.sin ((n : ℝ) * θ₁) * cylKernelTheta r r₁ x θ₁ := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
    have h1_int : IntervalIntegrable
        (fun θ ↦ -(n : ℝ) * Real.sin ((n : ℝ) * θ) * cylKernelTheta r r₁ x θ)
        volume 0 (2 * Real.pi) :=
      ((by fun_prop : Continuous fun θ ↦ -(n : ℝ) * Real.sin ((n : ℝ) * θ)).mul
        hKT_cont).intervalIntegrable _ _
    have h2_int : IntervalIntegrable
        (fun θ ↦ Real.cos ((n : ℝ) * θ) * cylKernelThetaTheta r r₁ x θ)
        volume 0 (2 * Real.pi) :=
      ((by fun_prop : Continuous fun θ ↦ Real.cos ((n : ℝ) * θ)).mul
        hKTT_cont).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1_int h2_int, hKT0, hKT2, hmul] at hibp1
    linarith
  have h_eq2 : (∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
      Real.sin ((n : ℝ) * θ₁) * cylKernelTheta r r₁ x θ₁) =
      -(n : ℝ) * modalGreens n r r₁ x := by
    have hmul : (∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
        ((n : ℝ) * Real.cos ((n : ℝ) * θ₁)) * cylKernel r r₁ x θ₁) =
        (n : ℝ) * modalGreens n r r₁ x := by
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      rfl
    have h3_int : IntervalIntegrable
        (fun θ ↦ (n : ℝ) * Real.cos ((n : ℝ) * θ) * cylKernel r r₁ x θ)
        volume 0 (2 * Real.pi) :=
      ((by fun_prop : Continuous fun θ ↦ (n : ℝ) * Real.cos ((n : ℝ) * θ)).mul
        hK_cont).intervalIntegrable _ _
    have h4_int : IntervalIntegrable
        (fun θ ↦ Real.sin ((n : ℝ) * θ) * cylKernelTheta r r₁ x θ)
        volume 0 (2 * Real.pi) :=
      ((by fun_prop : Continuous fun θ ↦ Real.sin ((n : ℝ) * θ)).mul
        hKT_cont).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h3_int h4_int, hmul] at hibp2
    simp only [mul_zero, Real.sin_zero, zero_mul, hsin2, sub_self] at hibp2
    linarith
  rw [h_eq1, h_eq2]
  ring

/-! ### Cylindrical Laplace equation for `modalGreens` -/

/-- Cylindrical Laplace equation for `modalGreens`:
`g^{(n)}_{2,0,0} + (1 / r) g^{(n)}_{1,0,0} - (n² / r²) g^{(n)}_{0,0,0} + g^{(n)}_{0,0,2} = 0`
away from source-field collision (`0 < r`, `0 < r₁`, `0 < (r - r₁)² + x²`). -/
theorem modalGreens_cylindrical_laplace (n : ℤ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n 2 0 0 r r₁ x + (1 / r) * gijk n 1 0 0 r r₁ x -
        ((n : ℝ) ^ 2 / r ^ 2) * gijk n 0 0 0 r r₁ x + gijk n 0 0 2 r r₁ x = 0 := by
  obtain ⟨hr1_int, hr2_int⟩ := gijk_r_integrals n hr hr₁ hsep
  obtain ⟨_, hx2_int⟩ := gijk_x_integrals n hr hr₁ hsep
  have hθ2_int := integral_cos_mul_cylKernelThetaTheta n hr hr₁ hsep
  have hD_ne : ∀ θ₁ : ℝ, cylRadicand r r₁ x θ₁ ≠ 0 :=
    fun θ₁ ↦ (cylRadicand_pos hr hr₁ hsep θ₁).ne'
  have hs_ne : ∀ θ₁ : ℝ, Real.sqrt (cylRadicand r r₁ x θ₁) ≠ 0 :=
    fun θ₁ ↦ (Real.sqrt_pos.mpr (cylRadicand_pos hr hr₁ hsep θ₁)).ne'
  have hc_r1 : IntervalIntegrable
      (fun θ₁ ↦ Real.cos ((n : ℝ) * θ₁) * cylKernelR r r₁ x θ₁) volume 0 (2 * Real.pi) := by
    unfold cylKernelR cylRadicand
    refine (Continuous.mul (by fun_prop)
      (Continuous.div (by fun_prop) (by fun_prop) ?_)).intervalIntegrable _ _
    intro θ₁; exact mul_ne_zero (mul_ne_zero (by positivity) (hD_ne θ₁)) (hs_ne θ₁)
  have hc_r2 : IntervalIntegrable
      (fun θ₁ ↦ Real.cos ((n : ℝ) * θ₁) * cylKernelRR r r₁ x θ₁) volume 0 (2 * Real.pi) := by
    unfold cylKernelRR cylRadicand
    refine (Continuous.mul (by fun_prop)
      (Continuous.div (by fun_prop) (by fun_prop) ?_)).intervalIntegrable _ _
    intro θ₁; exact mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 (hD_ne θ₁))) (hs_ne θ₁)
  have hc_θ2 : IntervalIntegrable
      (fun θ₁ ↦ Real.cos ((n : ℝ) * θ₁) * cylKernelThetaTheta r r₁ x θ₁)
      volume 0 (2 * Real.pi) := by
    unfold cylKernelThetaTheta cylRadicand
    refine (Continuous.mul (by fun_prop)
      (Continuous.div (by fun_prop) (by fun_prop) ?_)).intervalIntegrable _ _
    intro θ₁; exact mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 (hD_ne θ₁))) (hs_ne θ₁)
  have hc_x2 : IntervalIntegrable
      (fun θ₁ ↦ Real.cos ((n : ℝ) * θ₁) * cylKernelXX r r₁ x θ₁) volume 0 (2 * Real.pi) := by
    unfold cylKernelXX cylRadicand
    refine (Continuous.mul (by fun_prop)
      (Continuous.div (by fun_prop) (by fun_prop) ?_)).intervalIntegrable _ _
    intro θ₁; exact mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 (hD_ne θ₁))) (hs_ne θ₁)
  rw [gijk_zero_zero_zero, hr2_int, hr1_int, hx2_int, sub_eq_add_neg,
    show -(((n : ℝ) ^ 2 / r ^ 2) * modalGreens n r r₁ x) =
      (1 / r ^ 2) * (-((n : ℝ) ^ 2) * modalGreens n r r₁ x) by ring,
    ← hθ2_int, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hc_r2 (hc_r1.const_mul _),
    ← intervalIntegral.integral_add (hc_r2.add (hc_r1.const_mul _)) (hc_θ2.const_mul _),
    ← intervalIntegral.integral_add
      ((hc_r2.add (hc_r1.const_mul _)).add (hc_θ2.const_mul _)) hc_x2]
  have hzero : (fun θ₁ : ℝ ↦
      Real.cos ((n : ℝ) * θ₁) * cylKernelRR r r₁ x θ₁ +
        (1 / r) * (Real.cos ((n : ℝ) * θ₁) * cylKernelR r r₁ x θ₁) +
        (1 / r ^ 2) * (Real.cos ((n : ℝ) * θ₁) * cylKernelThetaTheta r r₁ x θ₁) +
        Real.cos ((n : ℝ) * θ₁) * cylKernelXX r r₁ x θ₁) = fun _ ↦ 0 := by
    ext θ₁
    have hpt := cylKernel_laplace_pointwise hr hr₁ hsep θ₁
    linear_combination Real.cos ((n : ℝ) * θ₁) * hpt
  rw [hzero, intervalIntegral.integral_zero]

/-- Divergence-operator form of the cylindrical Laplace equation:
`(1 / r) ∂_r (r ∂_r G^{(n)}) - (n² / r²) G^{(n)} + ∂_x² G^{(n)} = 0` away from collision. -/
theorem modalGreens_cylindrical_laplace_op (n : ℤ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    deriv (fun t ↦ t * gijk n 1 0 0 t r₁ x) r / r -
        ((n : ℝ) ^ 2 / r ^ 2) * modalGreens n r r₁ x + gijk n 0 0 2 r r₁ x = 0 := by
  have hd : HasDerivAt (fun t ↦ t * gijk n 1 0 0 t r₁ x)
      (1 * gijk n 1 0 0 r r₁ x + r * gijk n 2 0 0 r r₁ x) r :=
    (hasDerivAt_id r).mul (hasDerivAt_gijk_r n 1 0 0 hr hr₁ hsep)
  have hr_ne : r ≠ 0 := hr.ne'
  rw [hd.deriv]
  have hdiv : (1 * gijk n 1 0 0 r r₁ x + r * gijk n 2 0 0 r r₁ x) / r =
      gijk n 2 0 0 r r₁ x + (1 / r) * gijk n 1 0 0 r r₁ x := by
    field_simp; ring
  rw [hdiv, ← gijk_zero_zero_zero n r r₁ x]
  exact modalGreens_cylindrical_laplace n hr hr₁ hsep

/-! ### Higher-order partial derivatives and Leibniz recursion for `gijk` -/

private lemma gijk_cylindrical_laplace_r1 (n : ℤ) (j : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n 2 j 0 r r₁ x + (1 / r) * gijk n 1 j 0 r r₁ x -
        ((n : ℝ) ^ 2 / r ^ 2) * gijk n 0 j 0 r r₁ x + gijk n 0 j 2 r r₁ x = 0 := by
  induction j generalizing r₁ with
  | zero => exact modalGreens_cylindrical_laplace n hr hr₁ hsep
  | succ j ih =>
    have hopen : IsOpen {t : ℝ | 0 < t ∧ 0 < (r - t) ^ 2 + x ^ 2} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (((continuous_const.sub continuous_id).pow 2).add
          continuous_const))
    have hev : (fun t ↦ gijk n 2 j 0 r t x + (1 / r) * gijk n 1 j 0 r t x -
        ((n : ℝ) ^ 2 / r ^ 2) * gijk n 0 j 0 r t x + gijk n 0 j 2 r t x) =ᶠ[𝓝 r₁] fun _ ↦ 0 :=
      Filter.Eventually.mono (hopen.mem_nhds ⟨hr₁, hsep⟩) fun _ ht ↦ ih ht.1 ht.2
    have hd : HasDerivAt (fun t ↦ gijk n 2 j 0 r t x + (1 / r) * gijk n 1 j 0 r t x -
        ((n : ℝ) ^ 2 / r ^ 2) * gijk n 0 j 0 r t x + gijk n 0 j 2 r t x)
        (gijk n 2 (j + 1) 0 r r₁ x + (1 / r) * gijk n 1 (j + 1) 0 r r₁ x -
          ((n : ℝ) ^ 2 / r ^ 2) * gijk n 0 (j + 1) 0 r r₁ x + gijk n 0 (j + 1) 2 r r₁ x) r₁ :=
      (((hasDerivAt_gijk_r1 n 2 j 0 hr hr₁ hsep).add
        ((hasDerivAt_gijk_r1 n 1 j 0 hr hr₁ hsep).const_mul (1 / r))).sub
        ((hasDerivAt_gijk_r1 n 0 j 0 hr hr₁ hsep).const_mul ((n : ℝ) ^ 2 / r ^ 2))).add
        (hasDerivAt_gijk_r1 n 0 j 2 hr hr₁ hsep)
    have h0 : deriv (fun t ↦ gijk n 2 j 0 r t x + (1 / r) * gijk n 1 j 0 r t x -
        ((n : ℝ) ^ 2 / r ^ 2) * gijk n 0 j 0 r t x + gijk n 0 j 2 r t x) r₁ = 0 := by
      rw [hev.deriv_eq]; simp
    rw [hd.deriv] at h0
    exact h0

/-- Mixed `(j, k)`-order partial derivative of the cylindrical Laplace equation in `(r₁, x)` away
from collision:
`g^{(n)}_{2,j,k} + (1 / r) g^{(n)}_{1,j,k} - (n² / r²) g^{(n)}_{0,j,k} + g^{(n)}_{0,j,k+2} = 0`. -/
theorem gijk_cylindrical_laplace_multi (n : ℤ) (j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n 2 j k r r₁ x + (1 / r) * gijk n 1 j k r r₁ x -
        ((n : ℝ) ^ 2 / r ^ 2) * gijk n 0 j k r r₁ x + gijk n 0 j (k + 2) r r₁ x = 0 := by
  induction k generalizing x with
  | zero => exact gijk_cylindrical_laplace_r1 n j hr hr₁ hsep
  | succ k ih =>
    have hopen : IsOpen {t : ℝ | 0 < (r - r₁) ^ 2 + t ^ 2} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_id.pow 2))
    have hev : (fun t ↦ gijk n 2 j k r r₁ t + (1 / r) * gijk n 1 j k r r₁ t -
        ((n : ℝ) ^ 2 / r ^ 2) * gijk n 0 j k r r₁ t + gijk n 0 j (k + 2) r r₁ t) =ᶠ[𝓝 x]
        fun _ ↦ 0 :=
      Filter.Eventually.mono (hopen.mem_nhds hsep) fun _ ht ↦ ih ht
    have hd : HasDerivAt (fun t ↦ gijk n 2 j k r r₁ t + (1 / r) * gijk n 1 j k r r₁ t -
        ((n : ℝ) ^ 2 / r ^ 2) * gijk n 0 j k r r₁ t + gijk n 0 j (k + 2) r r₁ t)
        (gijk n 2 j (k + 1) r r₁ x + (1 / r) * gijk n 1 j (k + 1) r r₁ x -
          ((n : ℝ) ^ 2 / r ^ 2) * gijk n 0 j (k + 1) r r₁ x + gijk n 0 j (k + 3) r r₁ x) x :=
      (((hasDerivAt_gijk_x n 2 j k hr hr₁ hsep).add
        ((hasDerivAt_gijk_x n 1 j k hr hr₁ hsep).const_mul (1 / r))).sub
        ((hasDerivAt_gijk_x n 0 j k hr hr₁ hsep).const_mul ((n : ℝ) ^ 2 / r ^ 2))).add
        (hasDerivAt_gijk_x n 0 j (k + 2) hr hr₁ hsep)
    have h0 : deriv (fun t ↦ gijk n 2 j k r r₁ t + (1 / r) * gijk n 1 j k r r₁ t -
        ((n : ℝ) ^ 2 / r ^ 2) * gijk n 0 j k r r₁ t + gijk n 0 j (k + 2) r r₁ t) x = 0 := by
      rw [hev.deriv_eq]; simp
    rw [hd.deriv] at h0
    exact h0

private lemma contDiffAt_gijk_r (n : ℤ) (a j k : ℕ) (m : ℕ∞) {r r₁ x : ℝ} (hr : 0 < r)
    (hr₁ : 0 < r₁) (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    ContDiffAt ℝ m (fun t ↦ gijk n a j k t r₁ x) r := by
  have hp : WithLp.toLp 2 ![r, r₁, x] ∈ greensDomain := ⟨hr, hr₁, hsep⟩
  have hslice :
      ContDiff ℝ m (fun t : ℝ ↦ (WithLp.toLp 2 ![t, r₁, x] : EuclideanSpace ℝ (Fin 3))) := by
    have hfun : (fun t : ℝ ↦ (WithLp.toLp 2 ![t, r₁, x] : EuclideanSpace ℝ (Fin 3))) =
        fun t ↦ t • EuclideanSpace.single 0 1 +
          (r₁ • EuclideanSpace.single 1 1 + x • EuclideanSpace.single 2 1) := by
      ext t idx; fin_cases idx <;> simp
    rw [hfun]
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  exact ((contDiffOn_gijkVec n a j k m).contDiffAt (isOpen_greensDomain.mem_nhds hp)).comp r
    hslice.contDiffAt

private lemma gijk_add_eq_iteratedDeriv_r (n : ℤ) (a m j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r)
    (hr₁ : 0 < r₁) (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n (a + m) j k r r₁ x = iteratedDeriv m (fun t ↦ gijk n a j k t r₁ x) r := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    have hopen : IsOpen {t : ℝ | 0 < t ∧ 0 < (t - r₁) ^ 2 + x ^ 2} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (((continuous_id.sub continuous_const).pow 2).add
          continuous_const))
    have hev : (fun t ↦ gijk n (a + m) j k t r₁ x) =ᶠ[𝓝 r]
        iteratedDeriv m (fun s ↦ gijk n a j k s r₁ x) :=
      Filter.Eventually.mono (hopen.mem_nhds ⟨hr, hsep⟩) fun _ ht ↦ ih ht.1 ht.2
    rw [← Nat.add_assoc, gijk_succ_r n (a + m) j k hr hr₁ hsep, hev.deriv_eq,
      ← iteratedDeriv_succ]

private lemma iteratedDeriv_inv_eq (u : ℕ) {r : ℝ} (hr : r ≠ 0) :
    iteratedDeriv u (fun t : ℝ ↦ t⁻¹) r = (-1 : ℝ) ^ u * (u.factorial : ℝ) / r ^ (u + 1) := by
  induction u generalizing r with
  | zero => simp
  | succ u ih =>
    have hev : iteratedDeriv u (fun t : ℝ ↦ t⁻¹) =ᶠ[𝓝 r]
        fun t : ℝ ↦ ((-1 : ℝ) ^ u * (u.factorial : ℝ)) * (t ^ (u + 1))⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hr] with t ht
      rw [ih ht, div_eq_mul_inv]
    have hd : HasDerivAt (fun t : ℝ ↦ (t ^ (u + 1))⁻¹)
        (-(((u + 1 : ℕ) : ℝ) * r ^ u) / (r ^ (u + 1)) ^ 2) r :=
      (hasDerivAt_pow (u + 1) r).inv (pow_ne_zero (u + 1) hr)
    rw [iteratedDeriv_succ, hev.deriv_eq, (hd.const_mul _).deriv, Nat.factorial_succ]
    push_cast
    field_simp [hr]
    ring

private lemma iteratedDeriv_inv_sq_eq (u : ℕ) {r : ℝ} (hr : r ≠ 0) :
    iteratedDeriv u (fun t : ℝ ↦ (t ^ 2)⁻¹) r =
      (-1 : ℝ) ^ u * ((u + 1).factorial : ℝ) / r ^ (u + 2) := by
  induction u generalizing r with
  | zero => simp
  | succ u ih =>
    have hev : iteratedDeriv u (fun t : ℝ ↦ (t ^ 2)⁻¹) =ᶠ[𝓝 r]
        fun t : ℝ ↦ ((-1 : ℝ) ^ u * ((u + 1).factorial : ℝ)) * (t ^ (u + 2))⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hr] with t ht
      rw [ih ht, div_eq_mul_inv]
    have hd : HasDerivAt (fun t : ℝ ↦ (t ^ (u + 2))⁻¹)
        (-(((u + 2 : ℕ) : ℝ) * r ^ (u + 1)) / (r ^ (u + 2)) ^ 2) r :=
      (hasDerivAt_pow (u + 2) r).inv (pow_ne_zero (u + 2) hr)
    rw [iteratedDeriv_succ, hev.deriv_eq, (hd.const_mul _).deriv, Nat.factorial_succ (u + 1)]
    push_cast
    field_simp [hr]
    ring

/-- Higher-order radial derivative of the cylindrical Laplace equation away from collision:
differentiating `g^{(n)}_{2,j,k} + (1 / r) g^{(n)}_{1,j,k} - (n² / r²) g^{(n)}_{0,j,k} +
g^{(n)}_{0,j,k+2} = 0` `i` times in `r` via Leibniz's rule. -/
theorem gijk_cylindrical_laplace_deriv (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n (i + 2) j k r r₁ x +
        (∑ u ∈ Finset.range (i + 1),
          (Nat.choose i u : ℝ) * (-1 : ℝ) ^ u * ((u.factorial : ℝ) / r ^ (u + 1)) *
            gijk n (i - u + 1) j k r r₁ x) -
        (∑ u ∈ Finset.range (i + 1),
          (Nat.choose i u : ℝ) * (-1 : ℝ) ^ u * (((u + 1).factorial : ℝ) / r ^ (u + 2)) *
            (n : ℝ) ^ 2 * gijk n (i - u) j k r r₁ x) +
        gijk n i j (k + 2) r r₁ x = 0 := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hopen : IsOpen {t : ℝ | 0 < t ∧ 0 < (t - r₁) ^ 2 + x ^ 2} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_const (((continuous_id.sub continuous_const).pow 2).add
        continuous_const))
  have hev : (fun t ↦ gijk n 2 j k t r₁ x + (1 / t) * gijk n 1 j k t r₁ x -
      ((n : ℝ) ^ 2 / t ^ 2) * gijk n 0 j k t r₁ x + gijk n 0 j (k + 2) t r₁ x) =ᶠ[𝓝 r]
      fun _ ↦ 0 :=
    Filter.Eventually.mono (hopen.mem_nhds ⟨hr, hsep⟩) fun _ ht ↦
      gijk_cylindrical_laplace_multi n j k ht.1 hr₁ ht.2
  have hg2 := contDiffAt_gijk_r n 2 j k i hr hr₁ hsep
  have hg1 := contDiffAt_gijk_r n 1 j k i hr hr₁ hsep
  have hg0 := contDiffAt_gijk_r n 0 j k i hr hr₁ hsep
  have hgk2 := contDiffAt_gijk_r n 0 j (k + 2) i hr hr₁ hsep
  have hinv1 : ContDiffAt ℝ (i : ℕ∞) (fun t : ℝ ↦ t⁻¹) r := contDiffAt_id.inv hr_ne
  have hinv2 : ContDiffAt ℝ (i : ℕ∞) (fun t : ℝ ↦ (t ^ 2)⁻¹) r :=
    (contDiffAt_id.pow 2).inv (pow_ne_zero 2 hr_ne)
  have h0 : iteratedDeriv i (fun t ↦ gijk n 2 j k t r₁ x + (1 / t) * gijk n 1 j k t r₁ x -
      ((n : ℝ) ^ 2 / t ^ 2) * gijk n 0 j k t r₁ x + gijk n 0 j (k + 2) t r₁ x) r = 0 := by
    rw [hev.iteratedDeriv_eq i]
    cases i <;> simp
  have hfun : (fun t ↦ gijk n 2 j k t r₁ x + (1 / t) * gijk n 1 j k t r₁ x -
      ((n : ℝ) ^ 2 / t ^ 2) * gijk n 0 j k t r₁ x + gijk n 0 j (k + 2) t r₁ x) =
      fun t ↦ gijk n 2 j k t r₁ x + t⁻¹ * gijk n 1 j k t r₁ x -
        (n : ℝ) ^ 2 * ((t ^ 2)⁻¹ * gijk n 0 j k t r₁ x) + gijk n 0 j (k + 2) t r₁ x := by
    ext t; ring
  rw [hfun,
    iteratedDeriv_fun_add
      ((hg2.add (hinv1.mul hg1)).sub (contDiffAt_const.mul (hinv2.mul hg0))) hgk2,
    iteratedDeriv_fun_sub (hg2.add (hinv1.mul hg1)) (contDiffAt_const.mul (hinv2.mul hg0)),
    iteratedDeriv_fun_add hg2 (hinv1.mul hg1),
    iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul hinv1 hg1,
    iteratedDeriv_fun_mul hinv2 hg0,
    ← gijk_add_eq_iteratedDeriv_r n 2 i j k hr hr₁ hsep,
    ← gijk_add_eq_iteratedDeriv_r n 0 i j (k + 2) hr hr₁ hsep,
    Nat.add_comm 2 i, Nat.zero_add i, Finset.mul_sum] at h0
  have hsum1 : (∑ u ∈ Finset.range (i + 1),
      (Nat.choose i u : ℝ) * iteratedDeriv u (fun t : ℝ ↦ t⁻¹) r *
        iteratedDeriv (i - u) (fun t ↦ gijk n 1 j k t r₁ x) r) =
      ∑ u ∈ Finset.range (i + 1),
        (Nat.choose i u : ℝ) * (-1 : ℝ) ^ u * ((u.factorial : ℝ) / r ^ (u + 1)) *
          gijk n (i - u + 1) j k r r₁ x := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [iteratedDeriv_inv_eq u hr_ne, ← gijk_add_eq_iteratedDeriv_r n 1 (i - u) j k hr hr₁ hsep,
      Nat.add_comm 1 (i - u)]
    ring
  have hsum2 : (∑ u ∈ Finset.range (i + 1),
      (n : ℝ) ^ 2 * ((Nat.choose i u : ℝ) * iteratedDeriv u (fun t : ℝ ↦ (t ^ 2)⁻¹) r *
        iteratedDeriv (i - u) (fun t ↦ gijk n 0 j k t r₁ x) r)) =
      ∑ u ∈ Finset.range (i + 1),
        (Nat.choose i u : ℝ) * (-1 : ℝ) ^ u * (((u + 1).factorial : ℝ) / r ^ (u + 2)) *
          (n : ℝ) ^ 2 * gijk n (i - u) j k r r₁ x := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [iteratedDeriv_inv_sq_eq u hr_ne, ← gijk_add_eq_iteratedDeriv_r n 0 (i - u) j k hr hr₁ hsep,
      Nat.zero_add (i - u)]
    ring
  rw [hsum1, hsum2] at h0
  exact h0

/-- Explicit radial recursion for raw partial derivatives `g^{(n)}_{i+2, j, k}` away from
collision (`0 < r`, `0 < r₁`, `0 < (r - r₁)² + x²`). -/
theorem gijk_add_two_left (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gijk n (i + 2) j k r r₁ x =
      (∑ u ∈ Finset.range (i + 1),
          (Nat.choose i u : ℝ) * (-1 : ℝ) ^ u * (((u + 1).factorial : ℝ) / r ^ (u + 2)) *
            (n : ℝ) ^ 2 * gijk n (i - u) j k r r₁ x) -
        (∑ u ∈ Finset.range (i + 1),
          (Nat.choose i u : ℝ) * (-1 : ℝ) ^ u * ((u.factorial : ℝ) / r ^ (u + 1)) *
            gijk n (i - u + 1) j k r r₁ x) -
        gijk n i j (k + 2) r r₁ x := by
  have h := gijk_cylindrical_laplace_deriv n i j k hr hr₁ hsep
  linarith

/-! ### Normalized Taylor recursions for `gnbar` -/

private lemma gijk_eq_factorial_mul_gnbar (n : ℤ) (a b c : ℕ) (r r₁ x : ℝ) :
    gijk n a b c r r₁ x =
      ((a.factorial * b.factorial * c.factorial : ℕ) : ℝ) * gnbar n a b c r r₁ x := by
  have hfac : ((a.factorial * b.factorial * c.factorial : ℕ) : ℝ) ≠ 0 := by
    have : 0 < a.factorial * b.factorial * c.factorial := by positivity
    exact Nat.cast_ne_zero.mpr this.ne'
  rw [gnbar_def]
  field_simp [hfac]

/-- Repaired radial recursion for normalized Taylor
coefficients `\bar{g}^{(n)}_{i+2, j, k}` away from collision (`0 < r`, `0 < r₁`,
`0 < (r - r₁)² + x²`), including the `- ((k + 1)(k + 2) / ((i + 1)(i + 2))) \bar{g}^{(n)}_{i,j,k+2}`
axial-derivative term required by the cylindrical Laplace equation. -/
theorem gnbar_add_two_left (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gnbar n (i + 2) j k r r₁ x =
      (∑ u ∈ Finset.range (i + 1),
          ((-1 : ℝ) ^ u / r ^ (u + 1)) * (1 / (((i + 1) * (i + 2) : ℕ) : ℝ)) *
            ((((u + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / r) * gnbar n (i - u) j k r r₁ x -
              ((i - u + 1 : ℕ) : ℝ) * gnbar n (i - u + 1) j k r r₁ x)) -
        (((k + 1) * (k + 2) : ℕ) : ℝ) / (((i + 1) * (i + 2) : ℕ) : ℝ) *
          gnbar n i j (k + 2) r r₁ x := by
  have hg := gijk_add_two_left n i j k hr hr₁ hsep
  have hr_ne : r ≠ 0 := hr.ne'
  have hj_ne : ((j.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hi12_ne : (((i + 1) * (i + 2) : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac_i2 : (((i + 2).factorial : ℕ) : ℝ) =
      (((i + 1) * (i + 2) : ℕ) : ℝ) * (i.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [gnbar_def, hg, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hui : u ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    have hchoose : (i.choose u : ℝ) * (u.factorial : ℝ) * ((i - u).factorial : ℝ) =
        (i.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hui
    have huf : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
    have hiuf : ((i - u).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - u))
    have hfac_u1 : (((u + 1).factorial : ℕ) : ℝ) = ((u + 1 : ℕ) : ℝ) * (u.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_iu1 : (((i - u + 1).factorial : ℕ) : ℝ) =
        ((i - u + 1 : ℕ) : ℝ) * ((i - u).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hchoose_val : (i.choose u : ℝ) =
        (i.factorial : ℝ) / ((u.factorial : ℝ) * ((i - u).factorial : ℝ)) := by
      field_simp [huf, hiuf]; linarith
    rw [gijk_eq_factorial_mul_gnbar n (i - u) j k r r₁ x,
      gijk_eq_factorial_mul_gnbar n (i - u + 1) j k r r₁ x]
    simp only [Nat.cast_mul, hfac_u1, hfac_iu1, hfac_i2, hchoose_val]
    field_simp [hr_ne, huf, hiuf, hif, hj_ne, hk_ne, hi12_ne]
    ring
  · have hfac_k2 : (((k + 2).factorial : ℕ) : ℝ) =
        (((k + 1) * (k + 2) : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [gijk_eq_factorial_mul_gnbar n i j (k + 2) r r₁ x]
    simp only [Nat.cast_mul, hfac_i2, hfac_k2]
    field_simp [hif, hj_ne, hk_ne, hi12_ne]

/-- Source-radial recursion for normalized Taylor coefficients `\bar{g}^{(n)}_{i, j+2, k}`
away from collision (`0 < r`, `0 < r₁`, `0 < (r - r₁)² + x²`), obtained by switching `(r, i)` and
`(r₁, j)` in `gnbar_add_two_left` via `gnbar_swap_r`. -/
theorem gnbar_add_two_mid (n : ℤ) (i j k : ℕ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    gnbar n i (j + 2) k r r₁ x =
      (∑ u ∈ Finset.range (j + 1),
          ((-1 : ℝ) ^ u / r₁ ^ (u + 1)) * (1 / (((j + 1) * (j + 2) : ℕ) : ℝ)) *
            ((((u + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / r₁) * gnbar n i (j - u) k r r₁ x -
              ((j - u + 1 : ℕ) : ℝ) * gnbar n i (j - u + 1) k r r₁ x)) -
        (((k + 1) * (k + 2) : ℕ) : ℝ) / (((j + 1) * (j + 2) : ℕ) : ℝ) *
          gnbar n i j (k + 2) r r₁ x := by
  have hsep' : 0 < (r₁ - r) ^ 2 + x ^ 2 := by
    linarith [show (r₁ - r) ^ 2 + x ^ 2 = (r - r₁) ^ 2 + x ^ 2 by ring]
  rw [← gnbar_swap_r n i (j + 2) k hr hr₁ hsep]
  conv_lhs => rw [gnbar_add_two_left n j i k hr₁ hr hsep']
  rw [gnbar_swap_r n i j (k + 2) hr hr₁ hsep]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [gnbar_swap_r n i (j - u) k hr hr₁ hsep, gnbar_swap_r n i (j - u + 1) k hr hr₁ hsep]

/-! ### Source erratum witness for  -/

/-- Unrepaired right-hand side printed in
(`carley2023.tex`, lines 1182–1195), omitting the axial second-derivative term
`- ((k + 1)(k + 2) / ((i + 1)(i + 2))) \bar{g}^{(n)}_{i, j, k+2}`. -/
noncomputable def gnbarLaplaceRecursionUnrepaired (n : ℤ) (i j k : ℕ) (r r₁ x : ℝ) : ℝ :=
  ∑ u ∈ Finset.range (i + 1),
    ((-1 : ℝ) ^ u / r ^ (u + 1)) * (1 / (((i + 1) * (i + 2) : ℕ) : ℝ)) *
      ((((u + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / r) * gnbar n (i - u) j k r r₁ x -
        ((i - u + 1 : ℕ) : ℝ) * gnbar n (i - u + 1) j k r r₁ x)

/-- Unfolding identity for `Papers.arxiv_2301_01179.gnbarLaplaceRecursionUnrepaired`. -/
theorem gnbarLaplaceRecursionUnrepaired_def (n : ℤ) (i j k : ℕ) (r r₁ x : ℝ) :
    gnbarLaplaceRecursionUnrepaired n i j k r r₁ x =
      ∑ u ∈ Finset.range (i + 1),
        ((-1 : ℝ) ^ u / r ^ (u + 1)) * (1 / (((i + 1) * (i + 2) : ℕ) : ℝ)) *
          ((((u + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / r) * gnbar n (i - u) j k r r₁ x -
            ((i - u + 1 : ℕ) : ℝ) * gnbar n (i - u + 1) j k r r₁ x) :=
  rfl

/-- Concrete refutation witness for the unrepaired display
(`carley2023.tex`, lines 1182–1195): at `(n, i, j, k, r, r₁, x) = (0, 0, 0, 0, 1, 1, 3)`, the
omitted term `- \bar{g}^{(0)}_{0, 0, 2}(1, 1, 3)` is strictly negative
(`\bar{g}^{(0)}_{0, 0, 2} > 0` because the axial second derivative of the axisymmetric kernel
is strictly positive on `[0, 2π]`), so
`gnbar 0 2 0 0 1 1 3 ≠ gnbarLaplaceRecursionUnrepaired 0 0 0 0 1 1 3`. -/
theorem gnbar_add_two_left_unrepaired_ne_witness :
    gnbar 0 2 0 0 1 1 3 ≠ gnbarLaplaceRecursionUnrepaired 0 0 0 0 1 1 3 := by
  have hr : (0 : ℝ) < 1 := zero_lt_one
  have hsep : (0 : ℝ) < (1 - 1 : ℝ) ^ 2 + 3 ^ 2 := by norm_num
  have hrec := gnbar_add_two_left 0 0 0 0 hr hr hsep
  have hrec' : gnbar 0 2 0 0 1 1 3 =
      gnbarLaplaceRecursionUnrepaired 0 0 0 0 1 1 3 - gnbar 0 0 0 2 1 1 3 := by
    rw [hrec, gnbarLaplaceRecursionUnrepaired_def]
    norm_num
  have hx2_eq : gijk 0 0 0 2 1 1 3 =
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), cylKernelXX 1 1 3 θ₁ := by
    have h := (gijk_x_integrals 0 hr hr hsep).2
    simpa using h
  have hKXX_pos : ∀ θ₁ : ℝ, 0 < cylKernelXX 1 1 3 θ₁ := by
    intro θ₁
    have hD_pos : 0 < cylRadicand 1 1 3 θ₁ := cylRadicand_pos hr hr hsep θ₁
    have hs_pos : 0 < Real.sqrt (cylRadicand 1 1 3 θ₁) := Real.sqrt_pos.mpr hD_pos
    have hnum_pos : 0 < 3 * (3 : ℝ) ^ 2 - cylRadicand 1 1 3 θ₁ := by
      have hcos : -1 ≤ Real.cos θ₁ := Real.neg_one_le_cos θ₁
      unfold cylRadicand
      linarith
    unfold cylKernelXX
    positivity
  have hKXX_cont : Continuous fun θ₁ : ℝ ↦ cylKernelXX 1 1 3 θ₁ := by
    have hD_ne : ∀ θ₁ : ℝ, cylRadicand 1 1 3 θ₁ ≠ 0 :=
      fun θ₁ ↦ (cylRadicand_pos hr hr hsep θ₁).ne'
    have hs_ne : ∀ θ₁ : ℝ, Real.sqrt (cylRadicand 1 1 3 θ₁) ≠ 0 :=
      fun θ₁ ↦ (Real.sqrt_pos.mpr (cylRadicand_pos hr hr hsep θ₁)).ne'
    unfold cylKernelXX cylRadicand
    exact Continuous.div (by fun_prop) (by fun_prop) fun θ₁ ↦
      mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 (hD_ne θ₁))) (hs_ne θ₁)
  have hint_pos : 0 < ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), cylKernelXX 1 1 3 θ₁ :=
    intervalIntegral.integral_pos (by positivity) hKXX_cont.continuousOn
      (fun θ₁ _ ↦ (hKXX_pos θ₁).le)
      ⟨0, Set.left_mem_Icc.mpr (by positivity), hKXX_pos 0⟩
  have hgnbar_pos : 0 < gnbar 0 0 0 2 1 1 3 := by
    rw [gnbar_def, hx2_eq]
    norm_num
    exact hint_pos
  linarith

end Papers.arxiv_2301_01179
