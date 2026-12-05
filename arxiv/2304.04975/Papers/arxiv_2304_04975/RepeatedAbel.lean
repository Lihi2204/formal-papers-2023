module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Noah
   Palmer, "Inverse problem for the nonlinear long wave runup on a plane sloping beach",
   arXiv:2304.04975 (v1), https://arxiv.org/abs/2304.04975v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04975.AbelInversion
public import Papers.arxiv_2304_04975.EllipticKernels

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Repeated Abel Transform Identities

This module formalizes the repeated Abel transform identities and supporting integrability,
continuity, and domination lemmas from Section 3 of Rybkin, Pelinovsky, and Palmer
(`arXiv:2304.04975v1`), proved under standard Lean axioms:

1. Swapping the order of integration in the iterated Abel transform yields
   $(\mathcal{A}^2(s\varphi_0))(\sigma) = \int_0^\sigma s\varphi_0(s) K_0(\sigma, s)\,ds$.
2. Expanding $\mathcal{A}^{-1}\varphi_0$ and swapping the order of integration yields
   $$\mathcal{A}\bigl(\tau \mapsto \tau (\mathcal{A}^{-1}\varphi_0)(\tau)\bigr)(\sigma) =
   \frac{2}{\pi}\left[\sigma\varphi_0(0) + \int_0^\sigma K_2(\sigma, s)\varphi_0'(s)\,ds\right].$$
3. Integration by parts against $K_2^{\mathrm{reg}}(\sigma, s)$ (and equivalently $K_2(\sigma, s)$)
   gives
   $$\mathcal{A}\bigl(\tau \mapsto \tau (\mathcal{A}^{-1}\varphi_0)(\tau)\bigr)(\sigma) =
   \sigma\varphi_0(\sigma) - \frac{2}{\pi}\int_0^\sigma \partial_s K_2(\sigma, s)\varphi_0(s)\,ds.$$
4. An explicit counterexample on $\varphi_0(s) = 1$ shows that dropping the $\frac{2}{\pi}$
   prefactor in the second repeated Abel transform fails for every $\sigma > 0$.

## Main declarations

* `intervalIntegrable_deriv_ellipticKernel2Reg_mul`, `intervalIntegrable_ellipticKernel_zero_mul`,
  `continuousOn_integral_sin`, `continuousOn_abelInvTransform_Ioo`, `abs_abelInvTransform_le`,
  `integrableOn_const_mul_inv_sqrt`: regularity and integrability helpers for downstream shoreline
  and inverse-problem proofs.
* `abelTransform_sq_mul_identity`: first repeated Abel transform identity.
* `abelTransform_mul_abelInvTransform`: second repeated Abel transform identity with exact
  $\frac{2}{\pi}$ prefactor.
* `abelTransform_mul_abelInvTransform_ibp`, `abelTransform_mul_abelInvTransform_ibp_kernel`:
  integration-by-parts forms for `ellipticKernel2Reg` and `ellipticKernel 2`.
* `unadjusted_repeated_abel_counterexample`: explicit counterexample on $\varphi_0 \equiv 1$
  refuting the unadjusted display without the $\frac{2}{\pi}$ prefactor.

## Source correspondence

* `RybkinetalAML2023.tex` (`arXiv:2304.04975v1`, Section 3):
  * Unnumbered display (line 305): `abelTransform_sq_mul_identity`.
  * Unnumbered display (line 309): `abelTransform_mul_abelInvTransform`,
    `abelTransform_mul_abelInvTransform_ibp`, `abelTransform_mul_abelInvTransform_ibp_kernel`,
    `unadjusted_repeated_abel_counterexample`.

## Formalization Notes

In `RybkinetalAML2023.tex` (Section 3, line 309), the factor $\frac{2}{\pi}$ from
$(\mathcal{A}^{-1}\varphi_0)(\tau) = \frac{2}{\pi}(\varphi_0(0) +
\tau\mathcal{A}(\varphi_0')(\tau))$
is dropped in $\mathcal{A}(\tau(\mathcal{A}^{-1}\varphi_0))(\sigma)$, and the subsequent
integration by parts omits the nonzero upper boundary value $K_2(\sigma, \sigma^-) =
\frac{\pi}{2}\sigma$. The exact factor and boundary term are restored here, and
`unadjusted_repeated_abel_counterexample` exhibits $\varphi_0 \equiv 1$ violating the unadjusted
line-309 display for every $\sigma > 0$.
-/

public section

namespace Papers.arxiv_2304_04975

open MeasureTheory Set

/-! ### Regularity, Domination, and Integrability Helpers -/

section RepeatedAbel

private lemma sin_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin θ :=
  Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩

private lemma sin_lt_one_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : Real.sin θ < 1 := by
  calc Real.sin θ < Real.sin (Real.pi / 2) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos]) le_rfl hθ.2
    _ = 1 := Real.sin_pi_div_two

private lemma cos_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

/-- Interval integrability of $s \mapsto \partial_s K_2^{\mathrm{reg}}(\sigma, s) f(s)$ on
$[0, \sigma]$ for any continuous function $f$ on $[0, \sigma]$ and $\sigma > 0$. -/
theorem intervalIntegrable_deriv_ellipticKernel2Reg_mul {f : ℝ → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hf : ContinuousOn f (Icc 0 σ)) :
    IntervalIntegrable (fun s ↦ deriv (ellipticKernel2Reg σ) s * f s) volume 0 σ := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM0_nn : 0 ≤ M0 := le_trans (norm_nonneg _) (hM0 0 ⟨le_rfl, hσ.le⟩)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.le, integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := 2 * Real.pi * M0)).mono' ?_
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  · exact (continuousOn_deriv_ellipticKernel2Reg.mul
      (hf.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  · rw [norm_mul, Real.norm_of_nonneg (deriv_ellipticKernel2Reg_nonneg hs.1 hs.2)]
    exact mul_le_mul (deriv_ellipticKernel2Reg_le hs.1 hs.2)
      (hM0 s (Ioo_subset_Icc_self hs)) (norm_nonneg _) (by positivity)

/-- Interval integrability of $s \mapsto s f(s) K_0(\sigma, s)$ on $[0, \sigma]$ for any
continuous function $f$ on $[0, \sigma]$ and $\sigma > 0$. -/
theorem intervalIntegrable_ellipticKernel_zero_mul {f : ℝ → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hf : ContinuousOn f (Icc 0 σ)) :
    IntervalIntegrable (fun s ↦ s * f s * ellipticKernel 0 σ s) volume 0 σ := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM0_nn : 0 ≤ M0 := le_trans (norm_nonneg _) (hM0 0 ⟨le_rfl, hσ.le⟩)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.le, integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (Real.pi / 2) * M0)).mono' ?_
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  · exact (((continuousOn_id.mul (hf.mono Ioo_subset_Icc_self)).mul
      continuousOn_ellipticKernel_zero).aestronglyMeasurable measurableSet_Ioo)
  · have hrew : s * f s * ellipticKernel 0 σ s = (s * ellipticKernel 0 σ s) * f s := by ring
    rw [hrew, norm_mul, Real.norm_of_nonneg (ellipticKernel_zero_mul_nonneg hs.1 hs.2)]
    exact mul_le_mul (ellipticKernel_zero_mul_le hs.1 hs.2)
      (hM0 s (Ioo_subset_Icc_self hs)) (norm_nonneg _) (by positivity)

/-- Continuity on $[0, \sigma]$ of the sine-parameterized Abel integral
$u \mapsto \int_0^{\pi/2} h(u \sin\theta)\,d\theta$ for $h$ continuous on $[0, \sigma]$. -/
theorem continuousOn_integral_sin {h : ℝ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hh : ContinuousOn h (Icc 0 σ)) :
    ContinuousOn (fun u ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), h (u * Real.sin θ)) (Icc 0 σ) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hσ⟩)
  have hmem : ∀ u ∈ Icc 0 σ, ∀ θ ∈ Icc 0 (Real.pi / 2), u * Real.sin θ ∈ Icc 0 σ := by
    intro u hu θ hθ
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
      (hθ.2.trans (by linarith [Real.pi_pos]))
    exact ⟨mul_nonneg hu.1 hsin_nn, by nlinarith [hu.1, hu.2, hsin_nn, Real.sin_le_one θ]⟩
  have heq : EqOn
      (fun u ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), h (u * Real.sin θ))
      (fun u ↦ ∫ θ in Ioc 0 (Real.pi / 2), h (u * Real.sin θ)) (Icc 0 σ) := fun u _ ↦
    intervalIntegral.integral_of_le (by positivity)
  refine ContinuousOn.congr ?_ heq
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun _ : ℝ ↦ M) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · intro u hu
    have hcont_θ : ContinuousOn (fun θ ↦ h (u * Real.sin θ)) (Icc 0 (Real.pi / 2)) :=
      hh.comp (continuous_const.mul Real.continuous_sin).continuousOn
        fun θ hθ ↦ hmem u hu θ hθ
    exact (hcont_θ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro u hu
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ ?_
    exact hM _ (hmem u hu θ (Ioc_subset_Icc_self hθ))
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ u₀ hu₀ ↦ ?_
    have h_u_cont : ContinuousOn (fun u ↦ h (u * Real.sin θ)) (Icc 0 σ) :=
      hh.comp (continuous_id.mul continuous_const).continuousOn
        fun u hu ↦ hmem u hu θ (Ioc_subset_Icc_self hθ)
    exact h_u_cont u₀ hu₀

/-- Continuity of the inverse Abel transform $\mathcal{A}^{-1} f$ on $(0, \sigma)$ for
$f \in C^1([0, R])$ with $0 < \sigma < R$. -/
theorem continuousOn_abelInvTransform_Ioo {f : ℝ → ℝ} {σ R : ℝ}
    (hσ0 : 0 < σ) (hσR : σ < R) (hf : ContDiffOn ℝ 1 f (Icc 0 R)) :
    ContinuousOn (abelInvTransform f) (Ioo 0 σ) := by
  have hR : 0 < R := hσ0.trans hσR
  set g : ℝ → ℝ := derivWithin f (Icc 0 R)
  have hg_cont : ContinuousOn g (Icc 0 R) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
  have heq : EqOn (abelInvTransform f)
      (fun u ↦ (2 / Real.pi) * (f 0 +
        u * ∫ θ in (0 : ℝ)..(Real.pi / 2), g (u * Real.sin θ))) (Ioo 0 σ) := by
    intro u hu
    rw [abelInvTransform_eq_of_contDiff hu.1 (hu.2.trans hσR) hf,
      abelTransform_eq_integral_sin hu.1]
    congr 3
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
      (hθ.2.le.trans (by linarith [Real.pi_pos]))
    have hmem : u * Real.sin θ ∈ Ioo 0 R :=
      ⟨mul_pos hu.1 (sin_pos_Ioo hθ), by nlinarith [hu.1, hu.2, hsin_nn, Real.sin_le_one θ]⟩
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hmem.2)).symm
  have hcont_int : ContinuousOn
      (fun u ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), g (u * Real.sin θ)) (Icc 0 σ) :=
    continuousOn_integral_sin hσ0.le (hg_cont.mono (Icc_subset_Icc_right hσR.le))
  exact ((continuousOn_const.mul (continuousOn_const.add
    (continuousOn_id.mul hcont_int))).mono Ioo_subset_Icc_self).congr heq

/-- Uniform pointwise bound on $|\mathcal{A}^{-1} f(\tau)|$ for $\tau \in (0, \sigma)$ in terms of
$|f(0)|$ and a uniform bound $M$ on $|f'|$ over $[0, R]$. -/
theorem abs_abelInvTransform_le {f : ℝ → ℝ} {σ R M : ℝ}
    (hσ0 : 0 < σ) (hσR : σ < R) (hf : ContDiffOn ℝ 1 f (Icc 0 R))
    (hM : ∀ x ∈ Icc 0 R, ‖derivWithin f (Icc 0 R) x‖ ≤ M)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 σ) :
    |abelInvTransform f τ| ≤ (2 / Real.pi) * (|f 0| + σ * (M * (Real.pi / 2))) := by
  rw [abelInvTransform_eq_of_contDiff hτ.1 (hτ.2.trans hσR) hf, abs_mul,
    abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_right ?_ _)) (by positivity)
  rw [abs_mul, abs_of_pos hτ.1, ← Real.norm_eq_abs, abelTransform_eq_integral_sin hτ.1]
  have h_in : ‖∫ θ in (0 : ℝ)..(Real.pi / 2), deriv f (τ * Real.sin θ)‖ ≤ M * (Real.pi / 2) := by
    calc ‖∫ θ in (0 : ℝ)..(Real.pi / 2), deriv f (τ * Real.sin θ)‖
        ≤ M * |Real.pi / 2 - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
          rw [uIoc_of_le (by positivity)] at hθ
          have hsin_pos : 0 < Real.sin θ :=
            Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_lt (by linarith [Real.pi_pos]))
          have hmem : τ * Real.sin θ ∈ Ioo 0 R :=
            ⟨mul_pos hτ.1 hsin_pos, by nlinarith [hτ.1, hτ.2, hsin_pos.le, Real.sin_le_one θ]⟩
          rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hmem.2)]
          exact hM _ (Ioo_subset_Icc_self hmem)
      _ = M * (Real.pi / 2) := by rw [sub_zero, abs_of_pos (by positivity)]
  exact mul_le_mul hτ.2.le h_in (norm_nonneg _) hσ0.le

/-- Integrability of $s \mapsto c / \sqrt{a^2 - s^2}$ on $(0, a)$ for $a > 0$. -/
theorem integrableOn_const_mul_inv_sqrt {a c : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s ↦ c * (1 / Real.sqrt (a ^ 2 - s ^ 2))) (Ioo 0 a) := by
  let g : ℝ → ℝ := fun θ ↦ a * Real.sin θ
  have hg_deriv : ∀ θ ∈ Ioo 0 (Real.pi / 2),
      HasDerivWithinAt g (a * Real.cos θ) (Ioo 0 (Real.pi / 2)) θ := fun θ _ ↦
    ((Real.hasDerivAt_sin θ).const_mul a).hasDerivWithinAt
  have hg_inj : InjOn g (Ioo 0 (Real.pi / 2)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ h_eq
    have hs_eq : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ ha.ne' h_eq
    exact Real.injOn_sin ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩
      ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2.le⟩ hs_eq
  have hg_img : g '' (Ioo 0 (Real.pi / 2)) = Ioo 0 a := by
    ext s
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨mul_pos ha (sin_pos_Ioo hθ), by nlinarith [sin_lt_one_Ioo hθ]⟩
    · rintro ⟨hs0, hsa⟩
      have hmem : s / a ∈ Icc (-1) 1 := ⟨by linarith [div_nonneg hs0.le ha.le],
        (div_le_one ha).mpr hsa.le⟩
      refine ⟨Real.arcsin (s / a), ⟨?_, ?_⟩, ?_⟩
      · exact Real.arcsin_pos.mpr (div_pos hs0 ha)
      · exact Real.arcsin_lt_pi_div_two.mpr ((div_lt_one ha).mpr hsa)
      · dsimp [g]; rw [Real.sin_arcsin hmem.1 hmem.2, mul_div_cancel₀ _ ha.ne']
  rw [← hg_img,
    MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hg_deriv
      hg_inj]
  have hcongr : EqOn
      (fun θ ↦ |a * Real.cos θ| • (c * (1 / Real.sqrt (a ^ 2 - (g θ) ^ 2))))
      (fun _ : ℝ ↦ c) (Ioo 0 (Real.pi / 2)) := by
    intro θ hθ
    have hcos_pos := cos_pos_Ioo hθ
    have hsc := Real.sin_sq_add_cos_sq θ
    have hdiff : a ^ 2 - (g θ) ^ 2 = (a * Real.cos θ) ^ 2 := by
      dsimp [g]
      calc a ^ 2 - (a * Real.sin θ) ^ 2 = a ^ 2 * (1 - Real.sin θ ^ 2) := by ring
        _ = a ^ 2 * Real.cos θ ^ 2 := by
            rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 from (eq_sub_of_add_eq' hsc).symm]
        _ = (a * Real.cos θ) ^ 2 := by ring
    dsimp only
    rw [smul_eq_mul, abs_of_pos (mul_pos ha hcos_pos), hdiff,
      Real.sqrt_sq (mul_nonneg ha.le hcos_pos.le), ← mul_assoc,
      mul_comm (a * Real.cos θ) c, mul_assoc,
      mul_one_div_cancel (mul_pos ha hcos_pos).ne', mul_one]
  exact (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := c)).congr_fun
    hcongr.symm measurableSet_Ioo

/-! ### Fubini Kernel Swap and Repeated Abel Identities -/

private lemma triangle_abel_fubini {p w : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hp : ContinuousOn p (Icc 0 σ)) (hw : ContinuousOn w (Icc 0 σ)) :
    abelTransform (fun t ↦ p t * abelTransform w t) σ =
      ∫ s in (0 : ℝ)..σ, w s * ∫ t in s..σ,
        p t / Real.sqrt ((t ^ 2 - s ^ 2) * (σ ^ 2 - t ^ 2)) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
  let F : ℝ × ℝ → ℝ := S.indicator fun q ↦
    p q.1 * w q.2 / Real.sqrt ((q.1 ^ 2 - q.2 ^ 2) * (σ ^ 2 - q.1 ^ 2))
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  obtain ⟨Cw, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hCp0 : 0 ≤ Cp := le_trans (norm_nonneg _) (hCp 0 ⟨le_rfl, hσ.le⟩)
  let C : ℝ := Cp * Cw
  have hF_meas : AEStronglyMeasurable F
      ((volume.restrict (Ioo 0 σ)).prod (volume.restrict (Ioo 0 σ))) := by
    rw [Measure.prod_restrict]
    let S_open : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1 ∧ q.1 ∈ Ioo 0 σ ∧ q.2 ∈ Ioo 0 σ}
    have hS_open : IsOpen S_open :=
      (isOpen_lt continuous_snd continuous_fst).inter
        ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd))
    have h_eq_ind : EqOn F
        (S_open.indicator fun q ↦
          p q.1 * w q.2 / Real.sqrt ((q.1 ^ 2 - q.2 ^ 2) * (σ ^ 2 - q.1 ^ 2)))
        (Ioo 0 σ ×ˢ Ioo 0 σ) := by
      intro q hq
      by_cases hlt : q.2 < q.1
      · have h1 : q ∈ S := hlt
        have h2 : q ∈ S_open := ⟨hlt, hq.1, hq.2⟩
        simp [F, indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : q ∉ S := hlt
        have h2 : q ∉ S_open := fun h ↦ hlt h.1
        simp [F, indicator_of_notMem h1, indicator_of_notMem h2]
    refine AEStronglyMeasurable.congr ?_
      ((ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
        (Filter.Eventually.of_forall fun q hq ↦ (h_eq_ind hq).symm))
    have hsub : S_open ⊆ Ioo 0 σ ×ˢ Ioo 0 σ := fun _ hq ↦ hq.2
    rw [aestronglyMeasurable_indicator_iff hS_open.measurableSet,
      Measure.restrict_restrict hS_open.measurableSet, inter_eq_left.mpr hsub]
    have hmap1 : MapsTo (fun q : ℝ × ℝ ↦ q.1) S_open (Icc 0 σ) :=
      fun _ hq ↦ Ioo_subset_Icc_self hq.2.1
    have hmap2 : MapsTo (fun q : ℝ × ℝ ↦ q.2) S_open (Icc 0 σ) :=
      fun _ hq ↦ Ioo_subset_Icc_self hq.2.2
    have hnum_c : ContinuousOn (fun q : ℝ × ℝ ↦ p q.1 * w q.2) S_open :=
      (hp.comp continuous_fst.continuousOn hmap1).mul (hw.comp continuous_snd.continuousOn hmap2)
    have hden_c : ContinuousOn
        (fun q : ℝ × ℝ ↦ Real.sqrt ((q.1 ^ 2 - q.2 ^ 2) * (σ ^ 2 - q.1 ^ 2))) S_open :=
      (Real.continuous_sqrt.comp
        (((continuous_fst.pow 2).sub (continuous_snd.pow 2)).mul
          (continuous_const.sub (continuous_fst.pow 2)))).continuousOn
    have hdiv_c : ContinuousOn
        (fun q : ℝ × ℝ ↦ p q.1 * w q.2 / Real.sqrt ((q.1 ^ 2 - q.2 ^ 2) * (σ ^ 2 - q.1 ^ 2)))
        S_open := by
      refine hnum_c.div hden_c fun q hq ↦ ?_
      have h1 : 0 < q.1 ^ 2 - q.2 ^ 2 := by nlinarith [hq.1, hq.2.2.1]
      have h2 : 0 < σ ^ 2 - q.1 ^ 2 := by nlinarith [hq.2.1.1, hq.2.1.2]
      exact (Real.sqrt_pos.mpr (mul_pos h1 h2)).ne'
    exact hdiv_c.aestronglyMeasurable hS_open.measurableSet
  have h_row_int : ∀ t ∈ Ioo 0 σ,
      IntegrableOn (fun s ↦ F (t, s)) (Ioo 0 σ) ∧
      (∫ s in Ioo 0 σ, F (t, s)) =
        p t * abelTransform w t / Real.sqrt (σ ^ 2 - t ^ 2) ∧
      (∫ s in Ioo 0 σ, ‖F (t, s)‖) ≤
        (C * (Real.pi / 2)) * (1 / Real.sqrt (σ ^ 2 - t ^ 2)) := by
    intro t ht
    have hσt_pos : 0 < σ ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsqrt_σt : 0 < Real.sqrt (σ ^ 2 - t ^ 2) := Real.sqrt_pos.mpr hσt_pos
    have h_dom_t : IntegrableOn
        (fun s ↦ (C / Real.sqrt (σ ^ 2 - t ^ 2)) * (1 / Real.sqrt (t ^ 2 - s ^ 2)))
        (Ioo 0 t) :=
      integrableOn_const_mul_inv_sqrt ht.1
    have h_dom_ind : IntegrableOn
        ((Ioo 0 t).indicator
          (fun s ↦ (C / Real.sqrt (σ ^ 2 - t ^ 2)) * (1 / Real.sqrt (t ^ 2 - s ^ 2))))
        (Ioo 0 σ) := by
      rw [integrableOn_indicator_iff (measurableSet_Ioo (a := (0 : ℝ)) (b := t)).nullMeasurableSet,
        inter_eq_left.mpr (Ioo_subset_Ioo_right ht.2.le)]
      exact h_dom_t
    have h_norm_le : ∀ s ∈ Ioo 0 σ,
        ‖F (t, s)‖ ≤ (Ioo 0 t).indicator
          (fun s ↦ (C / Real.sqrt (σ ^ 2 - t ^ 2)) * (1 / Real.sqrt (t ^ 2 - s ^ 2))) s := by
      intro s hs
      by_cases hst : s < t
      · have hs_mem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
        have hS_mem : (t, s) ∈ S := hst
        have hts_pos : 0 < t ^ 2 - s ^ 2 := by nlinarith [hs.1]
        have hsqrt_ts : 0 < Real.sqrt (t ^ 2 - s ^ 2) := Real.sqrt_pos.mpr hts_pos
        simp only [F, indicator_of_mem hS_mem, indicator_of_mem hs_mem, Real.norm_eq_abs,
          abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [Real.sqrt_mul hts_pos.le,
          show |p t| * |w s| / (Real.sqrt (t ^ 2 - s ^ 2) * Real.sqrt (σ ^ 2 - t ^ 2)) =
            (|p t| * |w s| / Real.sqrt (σ ^ 2 - t ^ 2)) * (1 / Real.sqrt (t ^ 2 - s ^ 2)) by
            field_simp [hsqrt_ts.ne', hsqrt_σt.ne']]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine div_le_div_of_nonneg_right ?_ hsqrt_σt.le
        calc |p t| * |w s| = ‖p t‖ * ‖w s‖ := by simp [Real.norm_eq_abs]
          _ ≤ Cp * Cw := mul_le_mul (hCp t (Ioo_subset_Icc_self ht))
              (hCw s (Ioo_subset_Icc_self hs)) (norm_nonneg _) hCp0
          _ = C := rfl
      · have hS_nmem : (t, s) ∉ S := hst
        have hs_nmem : s ∉ Ioo 0 t := fun h ↦ hst h.2
        simp [F, indicator_of_notMem hS_nmem, indicator_of_notMem hs_nmem]
    have hF_t_meas : AEStronglyMeasurable (fun s ↦ F (t, s)) (volume.restrict (Ioo 0 σ)) := by
      have h_eq_s : EqOn (fun s ↦ F (t, s))
          ((Ioo 0 t).indicator
            (fun s ↦ p t * w s / Real.sqrt ((t ^ 2 - s ^ 2) * (σ ^ 2 - t ^ 2))))
          (Ioo 0 σ) := by
        intro s hs
        by_cases hst : s < t
        · have h1 : (t, s) ∈ S := hst
          have h2 : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
          simp [F, indicator_of_mem h1, indicator_of_mem h2]
        · have h1 : (t, s) ∉ S := hst
          have h2 : s ∉ Ioo 0 t := fun h ↦ hst h.2
          simp [F, indicator_of_notMem h1, indicator_of_notMem h2]
      refine AEStronglyMeasurable.congr ?_
        ((ae_restrict_iff' measurableSet_Ioo).mpr
          (Filter.Eventually.of_forall fun s hs ↦ (h_eq_s hs).symm))
      rw [aestronglyMeasurable_indicator_iff (measurableSet_Ioo (a := (0 : ℝ)) (b := t)),
        Measure.restrict_restrict (measurableSet_Ioo (a := (0 : ℝ)) (b := t)),
        inter_eq_left.mpr (Ioo_subset_Ioo_right ht.2.le)]
      have hmap : MapsTo (fun s : ℝ ↦ s) (Ioo 0 t) (Icc 0 σ) :=
        fun _ hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
      have hnum_c : ContinuousOn (fun s ↦ p t * w s) (Ioo 0 t) :=
        continuousOn_const.mul (hw.comp continuous_id.continuousOn hmap)
      have hden_c : ContinuousOn
          (fun s ↦ Real.sqrt ((t ^ 2 - s ^ 2) * (σ ^ 2 - t ^ 2))) (Ioo 0 t) :=
        (Real.continuous_sqrt.comp
          ((continuous_const.sub (continuous_id.pow 2)).mul continuous_const)).continuousOn
      have hdiv_c : ContinuousOn
          (fun s ↦ p t * w s / Real.sqrt ((t ^ 2 - s ^ 2) * (σ ^ 2 - t ^ 2))) (Ioo 0 t) := by
        refine hnum_c.div hden_c fun s hs ↦ ?_
        have hts_pos : 0 < t ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
        exact (Real.sqrt_pos.mpr (mul_pos hts_pos hσt_pos)).ne'
      exact hdiv_c.aestronglyMeasurable (measurableSet_Ioo (a := (0 : ℝ)) (b := t))
    have hF_t_int : IntegrableOn (fun s ↦ F (t, s)) (Ioo 0 σ) :=
      h_dom_ind.mono' hF_t_meas (ae_restrict_of_forall_mem measurableSet_Ioo h_norm_le)
    refine ⟨hF_t_int, ?_, ?_⟩
    · have hcongr : EqOn (fun s ↦ F (t, s))
          ((Ioo 0 t).indicator
            (fun s ↦ p t / Real.sqrt (σ ^ 2 - t ^ 2) * (w s / Real.sqrt (t ^ 2 - s ^ 2))))
          (Ioo 0 σ) := by
        intro s hs
        by_cases hst : s < t
        · have hs_mem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
          have hS_mem : (t, s) ∈ S := hst
          have hts_pos : 0 < t ^ 2 - s ^ 2 := by nlinarith [hs.1]
          simp only [F, indicator_of_mem hS_mem, indicator_of_mem hs_mem,
            Real.sqrt_mul hts_pos.le]
          field_simp [(Real.sqrt_pos.mpr hts_pos).ne', hsqrt_σt.ne']
        · have hS_nmem : (t, s) ∉ S := hst
          have hs_nmem : s ∉ Ioo 0 t := fun h ↦ hst h.2
          simp [F, indicator_of_notMem hS_nmem, indicator_of_notMem hs_nmem]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_right ht.2.le),
        integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1.le, ← abelTransform_def]
      ring
    · calc ∫ s in Ioo 0 σ, ‖F (t, s)‖
          ≤ ∫ s in Ioo 0 σ, (Ioo 0 t).indicator
              (fun s ↦ (C / Real.sqrt (σ ^ 2 - t ^ 2)) * (1 / Real.sqrt (t ^ 2 - s ^ 2))) s :=
            setIntegral_mono_on hF_t_int.norm h_dom_ind measurableSet_Ioo h_norm_le
        _ = (C / Real.sqrt (σ ^ 2 - t ^ 2)) * ∫ s in Ioo 0 t, 1 / Real.sqrt (t ^ 2 - s ^ 2) := by
            rw [setIntegral_indicator measurableSet_Ioo,
              inter_eq_right.mpr (Ioo_subset_Ioo_right ht.2.le), integral_const_mul]
        _ = (C / Real.sqrt (σ ^ 2 - t ^ 2)) * (Real.pi / 2) := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
              ← abelTransform_def, abelTransform_const ht.1, one_mul]
        _ = (C * (Real.pi / 2)) * (1 / Real.sqrt (σ ^ 2 - t ^ 2)) := by ring
  have hF_int : Integrable F ((volume.restrict (Ioo 0 σ)).prod (volume.restrict (Ioo 0 σ))) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (h_row_int t ht).1, ?_⟩
    have h_outer_dom : IntegrableOn
        (fun t ↦ (C * (Real.pi / 2)) * (1 / Real.sqrt (σ ^ 2 - t ^ 2))) (Ioo 0 σ) :=
      integrableOn_const_mul_inv_sqrt hσ
    refine h_outer_dom.mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    · exact hF_meas.norm.integral_prod_right'
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (h_row_int t ht).2.2
  rw [abelTransform_def, intervalIntegral.integral_of_le hσ.le, integral_Ioc_eq_integral_Ioo]
  have h_lhs :
      (∫ t in Ioo 0 σ, p t * abelTransform w t / Real.sqrt (σ ^ 2 - t ^ 2)) =
      ∫ t in Ioo 0 σ, ∫ s in Ioo 0 σ, F (t, s) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    exact (h_row_int t ht).2.1.symm
  rw [h_lhs, MeasureTheory.integral_integral_swap (f := fun t s ↦ F (t, s)) hF_int,
    intervalIntegral.integral_of_le hσ.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hcongr_s : EqOn (fun t ↦ F (t, s))
      ((Ioo s σ).indicator
        (fun t ↦ w s * (p t / Real.sqrt ((t ^ 2 - s ^ 2) * (σ ^ 2 - t ^ 2)))))
      (Ioo 0 σ) := by
    intro t ht
    by_cases hst : s < t
    · have ht_mem : t ∈ Ioo s σ := ⟨hst, ht.2⟩
      have hS_mem : (t, s) ∈ S := hst
      simp only [F, indicator_of_mem hS_mem, indicator_of_mem ht_mem]
      ring
    · have hS_nmem : (t, s) ∉ S := hst
      have ht_nmem : t ∉ Ioo s σ := fun h ↦ hst h.1
      simp [F, indicator_of_notMem hS_nmem, indicator_of_notMem ht_nmem]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr_s,
    setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (Ioo_subset_Ioo_left hs.1.le),
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs.2.le]

private lemma abelTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (σ : ℝ) :
    abelTransform (fun τ ↦ c * f τ) σ = c * abelTransform f σ :=
  abelTransform_smul c f σ

/-- First repeated Abel transform identity:
$$(\mathcal{A}^2(s\varphi_0))(\sigma) = \int_0^\sigma s\varphi_0(s) K_0(\sigma, s)\,ds$$
for $\sigma > 0$ and $\varphi_0$ continuous on $[0, \sigma]$. -/
theorem abelTransform_sq_mul_identity {φ₀ : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hφ₀ : ContinuousOn φ₀ (Icc 0 σ)) :
    abelTransform (abelTransform (fun s ↦ s * φ₀ s)) σ =
      ∫ s in (0 : ℝ)..σ, s * φ₀ s * ellipticKernel 0 σ s := by
  have h1 : abelTransform (abelTransform (fun s ↦ s * φ₀ s)) σ =
      abelTransform (fun t ↦ 1 * abelTransform (fun s ↦ s * φ₀ s) t) σ := by
    congr 1 with t; ring
  have hw_cont : ContinuousOn (fun s ↦ s * φ₀ s) (Icc 0 σ) := continuousOn_id.mul hφ₀
  rw [h1, triangle_abel_fubini hσ continuousOn_const hw_cont]
  simp [ellipticKernel_def]

/-- Second repeated Abel transform identity with the exact $\frac{2}{\pi}$ prefactor from
$\mathcal{A}^{-1}$:
$$\mathcal{A}\bigl(\tau \mapsto \tau (\mathcal{A}^{-1}\varphi_0)(\tau)\bigr)(\sigma) =
\frac{2}{\pi}\left[\sigma\varphi_0(0) + \int_0^\sigma K_2(\sigma, s)\varphi_0'(s)\,ds\right]$$
for $0 < \sigma < R$ and $\varphi_0 \in C^1([0, R])$. -/
theorem abelTransform_mul_abelInvTransform {φ₀ : ℝ → ℝ} {σ R : ℝ}
    (hσ0 : 0 < σ) (hσR : σ < R) (hφ₀ : ContDiffOn ℝ 1 φ₀ (Icc 0 R)) :
    abelTransform (fun τ ↦ τ * abelInvTransform φ₀ τ) σ =
      (2 / Real.pi) * (σ * φ₀ 0 + ∫ s in (0 : ℝ)..σ, ellipticKernel 2 σ s * deriv φ₀ s) := by
  have hR : 0 < R := hσ0.trans hσR
  set g : ℝ → ℝ := derivWithin φ₀ (Icc 0 R)
  have hg_cont : ContinuousOn g (Icc 0 R) :=
    hφ₀.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
  have hg_eq : ∀ u ∈ Ioo 0 R, g u = deriv φ₀ u := fun u hu ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)
  have hcongr : EqOn (fun τ ↦ τ * abelInvTransform φ₀ τ)
      (fun τ ↦ (2 / Real.pi) * (φ₀ 0 * τ + τ ^ 2 * abelTransform g τ))
      (Ioo 0 σ) := by
    intro τ hτ
    dsimp only
    rw [abelInvTransform_eq_of_contDiff hτ.1 (hτ.2.trans hσR) hφ₀]
    have hab_eq : abelTransform (deriv φ₀) τ = abelTransform g τ := by
      rw [abelTransform_def, abelTransform_def,
        intervalIntegral.integral_of_le hτ.1.le, intervalIntegral.integral_of_le hτ.1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [hg_eq u ⟨hu.1, hu.2.trans (hτ.2.trans hσR)⟩]
    rw [hab_eq]; ring
  rw [abelTransform_def, intervalIntegral.integral_of_le hσ0.le, integral_Ioc_eq_integral_Ioo]
  have hcongr_div : EqOn
      (fun τ ↦ τ * abelInvTransform φ₀ τ / Real.sqrt (σ ^ 2 - τ ^ 2))
      (fun τ ↦ ((2 / Real.pi) * (φ₀ 0 * τ + τ ^ 2 * abelTransform g τ)) /
        Real.sqrt (σ ^ 2 - τ ^ 2))
      (Ioo 0 σ) := fun τ hτ ↦ by
    have h1 := hcongr hτ
    dsimp only at h1 ⊢
    rw [h1]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr_div,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hσ0.le,
    ← abelTransform_def, abelTransform_const_mul]
  have h_lin_cont : ContinuousOn (fun τ ↦ φ₀ 0 * τ) (Icc 0 σ) :=
    continuousOn_const.mul continuousOn_id
  have h_quad_cont : ContinuousOn (fun τ ↦ τ ^ 2 * abelTransform g τ) (Icc 0 σ) := by
    have heq : EqOn (fun τ ↦ τ ^ 2 * abelTransform g τ)
        (fun u ↦ u ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), g (u * Real.sin θ)) (Icc 0 σ) := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp
      · change u ^ 2 * abelTransform g u =
          u ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), g (u * Real.sin θ)
        rw [abelTransform_eq_integral_sin hu0]
    exact ((continuousOn_id.pow 2).mul (continuousOn_integral_sin hσ0.le
      (hg_cont.mono (Icc_subset_Icc_right hσR.le)))).congr heq
  change (2 / Real.pi) *
      abelTransform ((fun τ ↦ φ₀ 0 * τ) + (fun τ ↦ τ ^ 2 * abelTransform g τ)) σ = _
  rw [abelTransform_add hσ0.le h_lin_cont h_quad_cont,
    show (fun τ ↦ φ₀ 0 * τ) = φ₀ 0 • id from rfl,
    abelTransform_smul (φ₀ 0) id σ, abelTransform_id hσ0.le,
    triangle_abel_fubini (p := fun τ : ℝ ↦ τ ^ 2) hσ0 (continuousOn_id.pow 2)
      (hg_cont.mono (Icc_subset_Icc_right hσR.le))]
  congr 1
  rw [mul_comm (φ₀ 0) σ]
  congr 1
  rw [intervalIntegral.integral_of_le hσ0.le, intervalIntegral.integral_of_le hσ0.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [ellipticKernel_def, hg_eq s ⟨hs.1, hs.2.trans hσR⟩, mul_comm (deriv φ₀ s)]

/-- Integration-by-parts form of the second repeated Abel transform in terms of
$\partial_s K_2^{\mathrm{reg}}(\sigma, s)$:
$$\mathcal{A}\bigl(\tau \mapsto \tau (\mathcal{A}^{-1}\varphi_0)(\tau)\bigr)(\sigma) =
\sigma\varphi_0(\sigma) - \frac{2}{\pi}\int_0^\sigma
\partial_s K_2^{\mathrm{reg}}(\sigma, s)\varphi_0(s)\,ds$$
for $0 < \sigma < R$ and $\varphi_0 \in C^1([0, R])$. -/
theorem abelTransform_mul_abelInvTransform_ibp {φ₀ : ℝ → ℝ} {σ R : ℝ}
    (hσ0 : 0 < σ) (hσR : σ < R) (hφ₀ : ContDiffOn ℝ 1 φ₀ (Icc 0 R)) :
    abelTransform (fun τ ↦ τ * abelInvTransform φ₀ τ) σ =
      σ * φ₀ σ - (2 / Real.pi) * ∫ s in (0 : ℝ)..σ, deriv (ellipticKernel2Reg σ) s * φ₀ s := by
  have hR : 0 < R := hσ0.trans hσR
  have hφ₀_σ : ContDiffOn ℝ 1 φ₀ (Icc 0 σ) := hφ₀.mono (Icc_subset_Icc_right hσR.le)
  have hu_cont : ContinuousOn (ellipticKernel2Reg σ) (uIcc 0 σ) := by
    rw [uIcc_of_le hσ0.le]; exact continuousOn_ellipticKernel2Reg
  have hv_cont : ContinuousOn φ₀ (uIcc 0 σ) := by
    rw [uIcc_of_le hσ0.le]; exact hφ₀_σ.continuousOn
  have hu_deriv : ∀ s ∈ Ioo (min 0 σ) (max 0 σ),
      HasDerivAt (ellipticKernel2Reg σ) (deriv (ellipticKernel2Reg σ) s) s := by
    intro s hs
    rw [min_eq_left hσ0.le, max_eq_right hσ0.le] at hs
    exact (hasDerivAt_ellipticKernel2Reg hs.1 hs.2).differentiableAt.hasDerivAt
  have hv_deriv : ∀ s ∈ Ioo (min 0 σ) (max 0 σ), HasDerivAt φ₀ (deriv φ₀ s) s := by
    intro s hs
    rw [min_eq_left hσ0.le, max_eq_right hσ0.le] at hs
    have hd : DifferentiableAt ℝ φ₀ s :=
      (hφ₀_σ.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).differentiableAt
        (Icc_mem_nhds hs.1 hs.2)
    exact hd.hasDerivAt
  have hu'_int : IntervalIntegrable (deriv (ellipticKernel2Reg σ)) volume 0 σ := by
    have h1 := intervalIntegrable_deriv_ellipticKernel2Reg_mul hσ0
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 σ))
    convert h1 using 1
    ext s; simp
  have hv'_int : IntervalIntegrable (deriv φ₀) volume 0 σ := by
    set g : ℝ → ℝ := derivWithin φ₀ (Icc 0 R)
    have hg_int : IntervalIntegrable g volume 0 σ :=
      ((hφ₀.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl).mono
        (by rw [uIcc_of_le hσ0.le]; exact Icc_subset_Icc_right hσR.le)).intervalIntegrable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ0.le,
      integrableOn_Ioc_iff_integrableOn_Ioo] at hg_int ⊢
    refine hg_int.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans hσR))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hcongr_k2 : EqOn (fun s ↦ ellipticKernel2Reg σ s * deriv φ₀ s)
      (fun s ↦ ellipticKernel 2 σ s * deriv φ₀ s) (Ioo 0 σ) :=
    fun s hs ↦ by dsimp only; rw [ellipticKernel_two_eq_reg hs.1 hs.2]
  have h_int_eq : (∫ s in (0 : ℝ)..σ, ellipticKernel 2 σ s * deriv φ₀ s) =
      ∫ s in (0 : ℝ)..σ, ellipticKernel2Reg σ s * deriv φ₀ s := by
    rw [intervalIntegral.integral_of_le hσ0.le, intervalIntegral.integral_of_le hσ0.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr_k2.symm
  rw [abelTransform_mul_abelInvTransform hσ0 hσR hφ₀, h_int_eq, hibp,
    ellipticKernel2Reg_self, ellipticKernel2Reg_zero hσ0]
  field_simp [Real.pi_ne_zero]
  ring

/-- Integration-by-parts form of the second repeated Abel transform directly in terms of
$\partial_s K_2(\sigma, s)$:
$$\mathcal{A}\bigl(\tau \mapsto \tau (\mathcal{A}^{-1}\varphi_0)(\tau)\bigr)(\sigma) =
\sigma\varphi_0(\sigma) - \frac{2}{\pi}\int_0^\sigma
\partial_s K_2(\sigma, s)\varphi_0(s)\,ds$$
for $0 < \sigma < R$ and $\varphi_0 \in C^1([0, R])$. -/
theorem abelTransform_mul_abelInvTransform_ibp_kernel {φ₀ : ℝ → ℝ} {σ R : ℝ}
    (hσ0 : 0 < σ) (hσR : σ < R) (hφ₀ : ContDiffOn ℝ 1 φ₀ (Icc 0 R)) :
    abelTransform (fun τ ↦ τ * abelInvTransform φ₀ τ) σ =
      σ * φ₀ σ - (2 / Real.pi) * ∫ s in (0 : ℝ)..σ, deriv (ellipticKernel 2 σ) s * φ₀ s := by
  rw [abelTransform_mul_abelInvTransform_ibp hσ0 hσR hφ₀]
  congr 2
  rw [intervalIntegral.integral_of_le hσ0.le, intervalIntegral.integral_of_le hσ0.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [(hasDerivAt_ellipticKernel2Reg hs.1 hs.2).deriv,
    (hasDerivAt_ellipticKernel_two hs.1 hs.2).deriv]

/-- Explicit counterexample on the smooth constant profile $\varphi_0(s) = 1$ showing that the
unadjusted repeated Abel transform display
$\sigma\varphi_0(0) + \int_0^\sigma K_2(\sigma, s)\varphi_0'(s)\,ds = \sigma$ differs from
$\mathcal{A}(\tau \mapsto \tau(\mathcal{A}^{-1}\varphi_0)(\tau))(\sigma) = \frac{2}{\pi}\sigma$
for every $\sigma > 0$. -/
theorem unadjusted_repeated_abel_counterexample {σ : ℝ} (hσ : 0 < σ) :
    let φ₀ : ℝ → ℝ := fun _ ↦ 1
    ContDiff ℝ (⊤ : ℕ∞) φ₀ ∧
      abelTransform (fun τ ↦ τ * abelInvTransform φ₀ τ) σ = (2 / Real.pi) * σ ∧
      σ * φ₀ 0 + ∫ s in (0 : ℝ)..σ, ellipticKernel 2 σ s * deriv φ₀ s = σ ∧
      abelTransform (fun τ ↦ τ * abelInvTransform φ₀ τ) σ ≠
        σ * φ₀ 0 + ∫ s in (0 : ℝ)..σ, ellipticKernel 2 σ s * deriv φ₀ s := by
  intro φ₀
  have h_int : ∫ s in (0 : ℝ)..σ, ellipticKernel 2 σ s * deriv φ₀ s = 0 := by
    have hzero : (fun s ↦ ellipticKernel 2 σ s * deriv φ₀ s) = fun _ ↦ 0 := by
      ext s
      simp [φ₀]
    rw [hzero, intervalIntegral.integral_zero]
  have h_rhs : σ * φ₀ 0 + ∫ s in (0 : ℝ)..σ, ellipticKernel 2 σ s * deriv φ₀ s = σ := by
    rw [h_int]; simp [φ₀]
  have h_lhs : abelTransform (fun τ ↦ τ * abelInvTransform φ₀ τ) σ = (2 / Real.pi) * σ := by
    rw [abelTransform_mul_abelInvTransform (R := σ + 1) hσ (lt_add_one σ) contDiffOn_const, h_rhs]
  refine ⟨contDiff_const, h_lhs, h_rhs, ?_⟩
  rw [h_lhs, h_rhs]
  intro heq
  have h1 : 2 / Real.pi = 1 := mul_right_cancel₀ hσ.ne' (by simpa using heq)
  have h2 : Real.pi = 2 := by
    have := (div_eq_one_iff_eq Real.pi_ne_zero).mp h1
    exact this.symm
  linarith [Real.pi_gt_three]

end RepeatedAbel

end Papers.arxiv_2304_04975
