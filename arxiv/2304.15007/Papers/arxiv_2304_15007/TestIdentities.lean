module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Mainini and Danilo Percivale,
   "Newton's second law as limit of variational problems", arXiv:2304.15007,
   https://arxiv.org/abs/2304.15007v1, Advances in Continuous and Discrete Models (2023), 20:2023,
   doi:10.1186/s13662-023-03766-4.
   Original paper copyright (c) 2023 Edoardo Mainini and Danilo Percivale, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_15007.EulerLagrange

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Distributional Test Identities for Physical Minimizers (`\eqref{ultima}`)

This module establishes the second-order and integrated-by-parts third-order distributional test
identities (`\eqref{ultima}`) for the time-rescaled minimizers
$\overline{\mathbf{y}}_h(t) := \overline{\mathbf{u}}_h(ht)$ of Mainini and Percivale
(`arXiv:2304.15007`) by testing the Euler–Lagrange optimality condition (`\eqref{est10}`) against
$\boldsymbol{\varphi}_h(t) := e^{ht} \boldsymbol{\xi}(t)$ for compactly supported test functions
$\boldsymbol{\xi} \in C_c^\infty((0, T); \mathbb{R}^N)$.

## Main declarations

* `Papers.arxiv_2304_15007.physicalMinimizer_secondDeriv_test_identity`: second-order
  distributional test identity for $\overline{\mathbf{y}}_h''$.
* `Papers.arxiv_2304_15007.physicalMinimizer_test_identity`: integrated-by-parts third-order
  distributional test identity for $\overline{\mathbf{y}}_h'$ (`\eqref{ultima}`).

## Source correspondence

* `main.tex` (`\eqref{ultima}`, lines 680–686).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2304_15007

variable {N : ℕ}

/-! ### Test-function identities (`\eqref{ultima}`) -/

section TestIdentity

private lemma hasDerivAt_exp_smul {h : ℝ} {ξ : ℝ → EuclideanSpace ℝ (Fin N)}
    (ξ' : ℝ → EuclideanSpace ℝ (Fin N)) {t : ℝ} (hξ : HasDerivAt ξ (ξ' t) t) :
    HasDerivAt (fun s ↦ Real.exp (h * s) • ξ s)
      (Real.exp (h * t) • (h • ξ t + ξ' t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (h * s)) (Real.exp (h * t) * h) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul h).exp
  refine (hexp.smul hξ).congr_deriv ?_
  rw [mul_comm (Real.exp (h * t)) h, mul_smul, smul_add, smul_comm h (Real.exp (h * t)) (ξ t),
    add_comm]

/-- **Second-order test identity for $\overline{\mathbf{y}}_h''$ derived from `\eqref{est10}`.**
For any `T > 0` and any `ξ : ℝ → EuclideanSpace ℝ (Fin N)` of class `C²` with compact support
contained in `(0, T)`, testing `\eqref{est10}` against `φ_h(t) := e^{ht} ξ(t)` yields
`m ∫₀^T ⟪y_h''(t), ξ(t) + 2 h⁻¹ ξ'(t) + h⁻² ξ''(t)⟫ dt = ∫₀^T ⟪f_h(t), ξ(t)⟫ dt`. -/
theorem physicalMinimizer_secondDeriv_test_identity {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+)
    {T : ℝ} (hT : 0 < T) {ξ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hξc : ContDiff ℝ 2 ξ) (hξs : tsupport ξ ⊆ Ioo 0 T) :
    m * ∫ t in Ioo (0 : ℝ) T,
        ⟪w21SecondDeriv (physicalMinimizer m hm u₀ v₀ hf_h h) t,
          ξ t + (2 * (h : ℝ)⁻¹) • deriv ξ t + ((h : ℝ) ^ 2)⁻¹ • iteratedDeriv 2 ξ t⟫_ℝ =
      ∫ t in Ioo (0 : ℝ) T, ⟪f_h t, ξ t⟫_ℝ := by
  have hb : (0 : ℝ) < h := by positivity
  have hhne : (h : ℝ) ≠ 0 := hb.ne'
  have hξ_supp : HasCompactSupport ξ :=
    HasCompactSupport.of_support_subset_isCompact (uIcc_of_le hT.le ▸ isCompact_uIcc)
      (subset_tsupport ξ |>.trans (hξs.trans Ioo_subset_Icc_self))
  let φ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ Real.exp ((h : ℝ) * t) • ξ t
  have hφ_cont : Continuous φ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hξc.continuous
  have hφ_supp : HasCompactSupport φ :=
    hξ_supp.mono' fun t ht ↦ subset_tsupport ξ (by
      rw [Function.mem_support] at ht ⊢
      intro hξ0
      exact ht (by simp [φ, hξ0]))
  have hξ1 : ContDiff ℝ 1 (deriv ξ) := hξc.deriv'
  have hξ2 : ContDiff ℝ 0 (deriv (deriv ξ)) := hξ1.deriv'
  have hd0 : ∀ t : ℝ, HasDerivAt ξ (deriv ξ t) t := fun t ↦
    (hξc.differentiable (by decide)).differentiableAt.hasDerivAt
  have hd1 : ∀ t : ℝ, HasDerivAt (deriv ξ) (iteratedDeriv 2 ξ t) t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hξ1.differentiable (by decide)).differentiableAt.hasDerivAt
  let φ₁ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦
    Real.exp ((h : ℝ) * t) • ((h : ℝ) • ξ t + deriv ξ t)
  let φ₂ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦
    Real.exp ((h : ℝ) * t) • ((h : ℝ) ^ 2 • ξ t + (2 * (h : ℝ)) • deriv ξ t + iteratedDeriv 2 ξ t)
  have hφ_d1 : ∀ t : ℝ, HasDerivAt φ (φ₁ t) t := fun t ↦
    hasDerivAt_exp_smul (deriv ξ) (hd0 t)
  have hφ_d2 : ∀ t : ℝ, HasDerivAt φ₁ (φ₂ t) t := fun t ↦ by
    have hsum : HasDerivAt (fun s ↦ (h : ℝ) • ξ s + deriv ξ s)
        ((h : ℝ) • deriv ξ t + iteratedDeriv 2 ξ t) t :=
      ((hd0 t).const_smul (h : ℝ)).add (hd1 t)
    refine (hasDerivAt_exp_smul
      (fun r ↦ (h : ℝ) • deriv ξ r + iteratedDeriv 2 ξ r) hsum).congr_deriv ?_
    congr 1
    simp only [smul_add, smul_smul]
    module
  have hc0 : Continuous ξ := hξc.continuous
  have hc1 : Continuous (deriv ξ) := hξ1.continuous
  have hc2 : Continuous (iteratedDeriv 2 ξ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hξ2.continuous
  have hφ₁_cont : Continuous φ₁ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((hc0.const_smul (h : ℝ)).add hc1)
  have hφ₂_cont : Continuous φ₂ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (((hc0.const_smul ((h : ℝ) ^ 2)).add (hc1.const_smul (2 * (h : ℝ)))).add hc2)
  have hφ₂_loc : ∀ S : ℝ, 0 < S → IntegrableOn φ₂ (Ioo 0 S) volume := fun _ _ ↦
    (hφ₂_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hφ₁_int_eq : ∀ s : ℝ, φ₁ 0 + ∫ r in (0 : ℝ)..s, φ₂ r = φ₁ s := fun s ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hφ_d2 r)
      (hφ₂_cont.intervalIntegrable 0 s), add_sub_cancel]
  have hφ_from_eq : w21FromSecondDeriv (φ 0) (φ₁ 0) φ₂ = φ := by
    funext t
    rw [w21FromSecondDeriv_def]
    have h1_ext : (fun s ↦ φ₁ 0 + ∫ r in (0 : ℝ)..s, φ₂ r) = φ₁ := funext hφ₁_int_eq
    rw [h1_ext, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hφ_d1 r)
      (hφ₁_cont.intervalIntegrable 0 t), add_sub_cancel]
  have hφ_deriv : HasW21LocDeriv φ (fun t ↦ φ₁ 0 + ∫ r in (0 : ℝ)..t, φ₂ r) φ₂ :=
    hφ_from_eq ▸ hasW21LocDeriv_w21FromSecondDeriv (φ 0) (φ₁ 0) hφ₂_loc
  have hφ_w21 : IsW21Loc φ := hφ_deriv.isW21Loc
  have hξ_zero_of_notMem :
      ∀ t : ℝ, t ∉ Ioo 0 T → ξ t = 0 ∧ deriv ξ t = 0 ∧ iteratedDeriv 2 ξ t = 0 := by
    intro t ht
    have hnot : t ∉ tsupport ξ := fun hmem ↦ ht (hξs hmem)
    have h0 : ξ t = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hev : ξ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have h1 : deriv ξ t = 0 := by simpa using hev.deriv_eq
    have h2 : iteratedDeriv 2 ξ t = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simpa using hev.deriv.deriv_eq
    exact ⟨h0, h1, h2⟩
  have hφ0 : w21TraceZero φ = 0 := by
    have h0 : φ 0 = 0 := by
      simp [φ, (hξ_zero_of_notMem 0 (by simp)).1]
    rw [← w21Rep_zero, ← h0]
    exact (eqOn_w21Rep_of_continuousOn hφ_w21 hφ_cont.continuousOn EventuallyEq.rfl le_rfl).symm
  have hφ1 : w21DerivTraceZero φ = 0 := by
    have hd_ae : φ₁ =ᵐ[volume.restrict (Ioi 0)] w21FirstDeriv φ :=
      EventuallyEq.trans (Eventually.of_forall fun t ↦ (hφ₁_int_eq t).symm)
        hφ_deriv.ae_eq_w21FirstDeriv
    have h0 : φ₁ 0 = 0 := by
      obtain ⟨hz0, hz1, _⟩ := hξ_zero_of_notMem 0 (by simp)
      simp [φ₁, hz0, hz1]
    rw [← h0]
    have heq0 := eqOn_w21FirstDerivRep_of_continuousOn hφ_w21 hφ₁_cont.continuousOn hd_ae le_rfl
    simpa only [w21FirstDerivRep_zero] using heq0.symm
  have hφ_sec : w21SecondDeriv φ =ᵐ[volume.restrict (Ioi 0)] φ₂ :=
    hφ_deriv.ae_eq_w21SecondDeriv.symm
  have hφ_adm : IsAdmissibleAt (h : ℝ) φ := by
    rw [isAdmissibleAt_iff]
    refine ⟨hφ_w21, ?_⟩
    have hsupp2 : HasCompactSupport (fun t ↦ ‖φ₂ t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) :=
      hξ_supp.mono' fun t ht ↦ by
        by_contra hnot
        have h0_eq : ξ t = 0 := image_eq_zero_of_notMem_tsupport hnot
        have hev : ξ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hd0_eq : deriv ξ t = 0 := by simpa using hev.deriv_eq
        have hd1_eq : iteratedDeriv 2 ξ t = 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          simpa using hev.deriv.deriv_eq
        rw [Function.mem_support] at ht
        exact ht (by simp [φ₂, h0_eq, hd0_eq, hd1_eq])
    have hmem : MemLp φ₂ 2 (expWeightMeasure (h : ℝ)) := by
      refine (memLp_two_expWeightMeasure_iff (h : ℝ) hφ₂_cont.aestronglyMeasurable).2 ?_
      have h_int : Integrable (fun t ↦ ‖φ₂ t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) volume :=
        ((hφ₂_cont.norm.pow 2).mul
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
          hsupp2
      exact h_int.integrableOn
    exact hmem.ae_eq (ae_expWeightMeasure_iff.2 hφ_sec.symm)
  have hel := physicalMinimizer_eulerLagrange (u₀ := u₀) (v₀ := v₀) hm hf_h hφ_adm hφ0 hφ1
  obtain ⟨y_h, hy_eq⟩ : ∃ y_h, y_h = physicalMinimizer m hm u₀ v₀ hf_h h := ⟨_, rfl⟩
  rw [← hy_eq] at hel ⊢
  have hset_eq : ∀ {F : ℝ → ℝ}, (∀ t : ℝ, t ∉ Ioo 0 T → F t = 0) →
      ∫ t in Ioi (0 : ℝ), F t = ∫ t in Ioo (0 : ℝ) T, F t := by
    intro F hF0
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext t
    by_cases ht : t ∈ Ioo 0 T
    · simp [ht, Ioo_subset_Ioi_self ht]
    · simp [ht, hF0 t ht]
  have hL_eq :
      (m / (h : ℝ) ^ 2) *
          ∫ t in Ioi (0 : ℝ),
            ⟪w21SecondDeriv y_h t, w21SecondDeriv φ t⟫_ℝ * Real.exp (-(h : ℝ) * t) =
        m * ∫ t in Ioo (0 : ℝ) T,
          ⟪w21SecondDeriv y_h t,
            ξ t + (2 * (h : ℝ)⁻¹) • deriv ξ t + ((h : ℝ) ^ 2)⁻¹ • iteratedDeriv 2 ξ t⟫_ℝ := by
    rw [← integral_const_mul]
    have hae :
        ∫ t in Ioi (0 : ℝ),
            (m / (h : ℝ) ^ 2) *
              (⟪w21SecondDeriv y_h t, w21SecondDeriv φ t⟫_ℝ * Real.exp (-(h : ℝ) * t)) =
          ∫ t in Ioi (0 : ℝ),
            m * ⟪w21SecondDeriv y_h t,
              ξ t + (2 * (h : ℝ)⁻¹) • deriv ξ t + ((h : ℝ) ^ 2)⁻¹ • iteratedDeriv 2 ξ t⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_sec] with t ht
      rw [ht]
      simp only [φ₂, inner_smul_right, inner_add_right]
      have hexp : Real.exp ((h : ℝ) * t) * Real.exp (-(h : ℝ) * t) = 1 := by
        rw [← Real.exp_add, show (h : ℝ) * t + -(h : ℝ) * t = 0 by ring, Real.exp_zero]
      have hh2 : ((h : ℝ) ^ 2)⁻¹ * ((h : ℝ) ^ 2) = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hhne)
      have hh2_2h : ((h : ℝ) ^ 2)⁻¹ * (2 * (h : ℝ)) = 2 * (h : ℝ)⁻¹ := by
        rw [sq, mul_inv, mul_comm (h : ℝ)⁻¹ (h : ℝ)⁻¹, ← mul_assoc,
          mul_right_comm (h : ℝ)⁻¹ (h : ℝ)⁻¹ 2, mul_assoc ((h : ℝ)⁻¹ * 2),
          inv_mul_cancel₀ hhne, mul_one, mul_comm]
      calc (m / (h : ℝ) ^ 2) *
            (Real.exp ((h : ℝ) * t) *
                ((h : ℝ) ^ 2 * ⟪w21SecondDeriv y_h t, ξ t⟫_ℝ +
                  2 * (h : ℝ) * ⟪w21SecondDeriv y_h t, deriv ξ t⟫_ℝ +
                  ⟪w21SecondDeriv y_h t, iteratedDeriv 2 ξ t⟫_ℝ) *
              Real.exp (-(h : ℝ) * t))
          = (Real.exp ((h : ℝ) * t) * Real.exp (-(h : ℝ) * t)) * m *
              (((h : ℝ) ^ 2)⁻¹ * (h : ℝ) ^ 2 * ⟪w21SecondDeriv y_h t, ξ t⟫_ℝ +
                ((h : ℝ) ^ 2)⁻¹ * (2 * (h : ℝ)) * ⟪w21SecondDeriv y_h t, deriv ξ t⟫_ℝ +
                ((h : ℝ) ^ 2)⁻¹ * ⟪w21SecondDeriv y_h t, iteratedDeriv 2 ξ t⟫_ℝ) := by
            rw [div_eq_mul_inv]
            ring
        _ = m * (⟪w21SecondDeriv y_h t, ξ t⟫_ℝ +
              2 * (h : ℝ)⁻¹ * ⟪w21SecondDeriv y_h t, deriv ξ t⟫_ℝ +
              ((h : ℝ) ^ 2)⁻¹ * ⟪w21SecondDeriv y_h t, iteratedDeriv 2 ξ t⟫_ℝ) := by
            rw [hexp, one_mul, hh2, one_mul, hh2_2h]
    rw [hae, hset_eq, integral_const_mul]
    intro t ht
    obtain ⟨hz0, hz1, hz2⟩ := hξ_zero_of_notMem t ht
    simp [hz0, hz1, hz2]
  have hR_eq :
      ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep φ t⟫_ℝ * Real.exp (-(h : ℝ) * t) =
        ∫ t in Ioo (0 : ℝ) T, ⟪f_h t, ξ t⟫_ℝ := by
    have hae :
        ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep φ t⟫_ℝ * Real.exp (-(h : ℝ) * t) =
          ∫ t in Ioi (0 : ℝ), ⟪f_h t, ξ t⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hrep_t : w21Rep φ t = φ t :=
        (eqOn_w21Rep_of_continuousOn hφ_w21 hφ_cont.continuousOn EventuallyEq.rfl
          (mem_Ioi.mp ht).le).symm
      rw [hrep_t]
      simp only [φ, inner_smul_right]
      have hexp : Real.exp ((h : ℝ) * t) * Real.exp (-(h : ℝ) * t) = 1 := by
        rw [← Real.exp_add, show (h : ℝ) * t + -(h : ℝ) * t = 0 by ring, Real.exp_zero]
      calc Real.exp ((h : ℝ) * t) * ⟪f_h t, ξ t⟫_ℝ * Real.exp (-(h : ℝ) * t)
          = (Real.exp ((h : ℝ) * t) * Real.exp (-(h : ℝ) * t)) * ⟪f_h t, ξ t⟫_ℝ := by ring
        _ = ⟪f_h t, ξ t⟫_ℝ := by rw [hexp, one_mul]
    rw [hae, hset_eq]
    intro t ht
    simp [(hξ_zero_of_notMem t ht).1]
  rw [← hL_eq, ← hR_eq]
  exact hel

private lemma integral_inner_secondDeriv_eq_neg_firstDerivRep
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsW21Loc y) {T : ℝ} (hT : 0 < T)
    {g : ℝ → EuclideanSpace ℝ (Fin N)} (hg : ContDiff ℝ 1 g) (hg0 : g 0 = 0) (hgT : g T = 0) :
    ∫ t in Ioo (0 : ℝ) T, ⟪w21SecondDeriv y t, g t⟫_ℝ =
      -∫ t in Ioo (0 : ℝ) T, ⟪w21FirstDerivRep y t, deriv g t⟫_ℝ := by
  let v : ℝ → EuclideanSpace ℝ (Fin N) := w21FirstDerivRep y
  let g' : ℝ → EuclideanSpace ℝ (Fin N) := deriv g
  have hg'_cont : Continuous g' := (hg.deriv' : ContDiff ℝ 0 (deriv g)).continuous
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
    (hg.differentiable (by decide)).differentiableAt.hasDerivAt
  have hsec_int : IntegrableOn (w21SecondDeriv y) (Ioo 0 T) volume :=
    hy.hasW21LocDeriv.integrableOn_Ioo hT
  have hv_ac : AbsolutelyContinuousOnInterval v 0 T :=
    absolutelyContinuousOnInterval_w21FirstDerivRep hy hT.le
  obtain ⟨Kg, hKg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont.continuousOn
  have hg_lip : LipschitzOnWith (Real.toNNReal (max Kg 0)) g (Icc 0 T) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    have hmv := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
      (fun t ht ↦ (hKg t ht).trans (le_max_left Kg 0)) hy hx
    simpa [Real.coe_toNNReal _ (le_max_right Kg 0)] using hmv
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T := by
    rw [← uIcc_of_le hT.le] at hg_lip
    exact hg_lip.absolutelyContinuousOnInterval
  have hinner_ac : AbsolutelyContinuousOnInterval (fun t ↦ ⟪v t, g t⟫_ℝ) 0 T :=
    (AbsolutelyContinuousOnInterval.prodMk hv_ac hg_ac).comp_of_contDiffAt
      (φ := fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ ⟪p.1, p.2⟫_ℝ)
      fun _ _ ↦ (contDiff_inner (𝕜 := ℝ)).contDiffAt
  have hae_d : ∀ᵐ t, t ∈ uIoc 0 T →
      HasDerivAt (fun s ↦ ⟪v s, g s⟫_ℝ) (⟪w21SecondDeriv y t, g t⟫_ℝ + ⟪v t, g' t⟫_ℝ) t := by
    rw [uIoc_of_le hT.le]
    have hae_v := (ae_restrict_iff' measurableSet_Icc).1 (ae_hasDerivAt_w21FirstDerivRep hy hT.le)
    filter_upwards [hae_v] with t hv ht
    exact (HasDerivAt.inner (𝕜 := ℝ) (hv (Ioc_subset_Icc_self ht)) (hg_deriv t)).congr_deriv
      (add_comm _ _)
  have hftc := hinner_ac.integral_eq_sub_of_ae_hasDerivAt hae_d
  rw [hg0, hgT, inner_zero_right, inner_zero_right, sub_zero] at hftc
  have hi1 : IntervalIntegrable (fun t ↦ ⟪w21SecondDeriv y t, g t⟫_ℝ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
    refine (hsec_int.norm.mul_const (max M_g 0)).mono'
      (continuous_inner.comp_aestronglyMeasurable
        (hsec_int.aestronglyMeasurable.prodMk hg.continuous.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (w21SecondDeriv y t) (g t)).trans
      (mul_le_mul_of_nonneg_left ((hMg t (Ioo_subset_Icc_self ht)).trans (le_max_left M_g 0))
        (norm_nonneg _))
  have hi2 : IntervalIntegrable (fun t ↦ ⟪v t, g' t⟫_ℝ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      ((((continuousOn_w21FirstDerivRep hy).mono Icc_subset_Ici_self).inner (𝕜 := ℝ)
        hg'_cont.continuousOn).integrableOn_compact isCompact_Icc)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hftc
  linarith

/-- **Integrated-by-parts test identity for $\overline{\mathbf{y}}_h'$ (`\eqref{ultima}`).**
For any `T > 0` and any `ξ : ℝ → EuclideanSpace ℝ (Fin N)` of class `C³` with compact support
contained in `(0, T)`, integrating `physicalMinimizer_secondDeriv_test_identity` by parts yields
`- m ∫₀^T ⟪y_h'(t), ξ'(t) + 2 h⁻¹ ξ''(t) + h⁻² ξ'''(t)⟫ dt = ∫₀^T ⟪f_h(t), ξ(t)⟫ dt`. -/
theorem physicalMinimizer_test_identity {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+)
    {T : ℝ} (hT : 0 < T) {ξ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hξc : ContDiff ℝ 3 ξ) (hξs : tsupport ξ ⊆ Ioo 0 T) :
    -m * ∫ t in Ioo (0 : ℝ) T,
        ⟪w21FirstDerivRep (physicalMinimizer m hm u₀ v₀ hf_h h) t,
          deriv ξ t + (2 * (h : ℝ)⁻¹) • iteratedDeriv 2 ξ t +
            ((h : ℝ) ^ 2)⁻¹ • iteratedDeriv 3 ξ t⟫_ℝ =
      ∫ t in Ioo (0 : ℝ) T, ⟪f_h t, ξ t⟫_ℝ := by
  have h2 := physicalMinimizer_secondDeriv_test_identity hm u₀ v₀ hf_h h hT
    (hξc.of_le (by decide)) hξs
  obtain ⟨y_h, hy_eq⟩ : ∃ y_h, y_h = physicalMinimizer m hm u₀ v₀ hf_h h := ⟨_, rfl⟩
  rw [← hy_eq] at h2 ⊢
  have hy_w21 : IsW21Loc y_h :=
    hy_eq ▸ (mem_physicalAdmissibleSet_iff.mp (physicalMinimizer_mem m hm u₀ v₀ hf_h h)).1.isW21Loc
  have hξ_zero : ∀ t : ℝ, t ∉ Ioo 0 T →
      ξ t = 0 ∧ deriv ξ t = 0 ∧ iteratedDeriv 2 ξ t = 0 := by
    intro t ht
    have hnot : t ∉ tsupport ξ := fun hmem ↦ ht (hξs hmem)
    have h0 : ξ t = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hev : ξ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have h1 : deriv ξ t = 0 := by simpa using hev.deriv_eq
    have h2' : iteratedDeriv 2 ξ t = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simpa using hev.deriv.deriv_eq
    exact ⟨h0, h1, h2'⟩
  have h0_mem : (0 : ℝ) ∉ Ioo 0 T := by simp
  have hT_mem : T ∉ Ioo 0 T := by simp
  have hd1_cd : ContDiff ℝ 2 (deriv ξ) := hξc.deriv'
  have hd2_cd : ContDiff ℝ 1 (iteratedDeriv 2 ξ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hd1_cd.deriv'
  have hd3_cd : ContDiff ℝ 0 (iteratedDeriv 3 ξ) := by
    rw [iteratedDeriv_succ]
    exact hd2_cd.deriv'
  have hibp0 := integral_inner_secondDeriv_eq_neg_firstDerivRep hy_w21 hT
    (hξc.of_le (by decide)) (hξ_zero 0 h0_mem).1 (hξ_zero T hT_mem).1
  have hibp1 := integral_inner_secondDeriv_eq_neg_firstDerivRep hy_w21 hT
    (hd1_cd.of_le (by decide)) (hξ_zero 0 h0_mem).2.1 (hξ_zero T hT_mem).2.1
  have hibp2 := integral_inner_secondDeriv_eq_neg_firstDerivRep hy_w21 hT
    hd2_cd (hξ_zero 0 h0_mem).2.2 (hξ_zero T hT_mem).2.2
  rw [← iteratedDeriv_one (f := ξ), ← iteratedDeriv_succ] at hibp1
  simp only [iteratedDeriv_one] at hibp1
  rw [← iteratedDeriv_succ] at hibp2
  have hsec_int : IntegrableOn (w21SecondDeriv y_h) (Ioo 0 T) volume :=
    hy_w21.hasW21LocDeriv.integrableOn_Ioo hT
  have hcont_bdd : ∀ {g : ℝ → EuclideanSpace ℝ (Fin N)}, Continuous g →
      IntegrableOn (fun t ↦ ⟪w21SecondDeriv y_h t, g t⟫_ℝ) (Ioo 0 T) volume := by
    intro g hgc
    obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc.continuousOn
    refine (hsec_int.norm.mul_const (max M_g 0)).mono'
      (continuous_inner.comp_aestronglyMeasurable
        (hsec_int.aestronglyMeasurable.prodMk hgc.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (w21SecondDeriv y_h t) (g t)).trans
      (mul_le_mul_of_nonneg_left ((hMg t (Ioo_subset_Icc_self ht)).trans (le_max_left M_g 0))
        (norm_nonneg _))
  have hc0 : Continuous ξ := hξc.continuous
  have hc1 : Continuous (deriv ξ) := hd1_cd.continuous
  have hc2 : Continuous (iteratedDeriv 2 ξ) := hd2_cd.continuous
  have hc3 : Continuous (iteratedDeriv 3 ξ) := hd3_cd.continuous
  have hf1 : ∀ {g : ℝ → EuclideanSpace ℝ (Fin N)}, Continuous g →
      IntegrableOn (fun t ↦ ⟪w21FirstDerivRep y_h t, g t⟫_ℝ) (Ioo 0 T) volume := by
    intro g hgc
    exact ((((continuousOn_w21FirstDerivRep hy_w21).mono Icc_subset_Ici_self).inner (𝕜 := ℝ)
      hgc.continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hsplit_lhs :
      ∫ t in Ioo (0 : ℝ) T,
          ⟪w21SecondDeriv y_h t,
            ξ t + (2 * (h : ℝ)⁻¹) • deriv ξ t + ((h : ℝ) ^ 2)⁻¹ • iteratedDeriv 2 ξ t⟫_ℝ =
        (∫ t in Ioo (0 : ℝ) T, ⟪w21SecondDeriv y_h t, ξ t⟫_ℝ) +
          (2 * (h : ℝ)⁻¹) * (∫ t in Ioo (0 : ℝ) T, ⟪w21SecondDeriv y_h t, deriv ξ t⟫_ℝ) +
          ((h : ℝ) ^ 2)⁻¹ *
            (∫ t in Ioo (0 : ℝ) T, ⟪w21SecondDeriv y_h t, iteratedDeriv 2 ξ t⟫_ℝ) := by
    set u₁ : ℝ → ℝ := fun t ↦ ⟪w21SecondDeriv y_h t, ξ t⟫_ℝ
    set u₂ : ℝ → ℝ := fun t ↦ (2 * (h : ℝ)⁻¹) * ⟪w21SecondDeriv y_h t, deriv ξ t⟫_ℝ
    set u₃ : ℝ → ℝ := fun t ↦ ((h : ℝ) ^ 2)⁻¹ * ⟪w21SecondDeriv y_h t, iteratedDeriv 2 ξ t⟫_ℝ
    have heq :
        (fun t ↦ ⟪w21SecondDeriv y_h t,
            ξ t + (2 * (h : ℝ)⁻¹) • deriv ξ t + ((h : ℝ) ^ 2)⁻¹ • iteratedDeriv 2 ξ t⟫_ℝ) =
          fun t ↦ (u₁ t + u₂ t) + u₃ t := by
      ext t
      simp only [u₁, u₂, u₃, inner_add_right, real_inner_smul_right]
    rw [heq, integral_add (f := fun t ↦ u₁ t + u₂ t) (g := u₃)
        ((hcont_bdd hc0).add ((hcont_bdd hc1).const_mul _)) ((hcont_bdd hc2).const_mul _),
      integral_add (f := u₁) (g := u₂) (hcont_bdd hc0) ((hcont_bdd hc1).const_mul _),
      integral_const_mul, integral_const_mul]
  have hsplit_rhs :
      ∫ t in Ioo (0 : ℝ) T,
          ⟪w21FirstDerivRep y_h t,
            deriv ξ t + (2 * (h : ℝ)⁻¹) • iteratedDeriv 2 ξ t +
              ((h : ℝ) ^ 2)⁻¹ • iteratedDeriv 3 ξ t⟫_ℝ =
        (∫ t in Ioo (0 : ℝ) T, ⟪w21FirstDerivRep y_h t, deriv ξ t⟫_ℝ) +
          (2 * (h : ℝ)⁻¹) *
            (∫ t in Ioo (0 : ℝ) T, ⟪w21FirstDerivRep y_h t, iteratedDeriv 2 ξ t⟫_ℝ) +
          ((h : ℝ) ^ 2)⁻¹ *
            (∫ t in Ioo (0 : ℝ) T, ⟪w21FirstDerivRep y_h t, iteratedDeriv 3 ξ t⟫_ℝ) := by
    set w₁ : ℝ → ℝ := fun t ↦ ⟪w21FirstDerivRep y_h t, deriv ξ t⟫_ℝ
    set w₂ : ℝ → ℝ := fun t ↦ (2 * (h : ℝ)⁻¹) * ⟪w21FirstDerivRep y_h t, iteratedDeriv 2 ξ t⟫_ℝ
    set w₃ : ℝ → ℝ := fun t ↦ ((h : ℝ) ^ 2)⁻¹ * ⟪w21FirstDerivRep y_h t, iteratedDeriv 3 ξ t⟫_ℝ
    have heq :
        (fun t ↦ ⟪w21FirstDerivRep y_h t,
            deriv ξ t + (2 * (h : ℝ)⁻¹) • iteratedDeriv 2 ξ t +
              ((h : ℝ) ^ 2)⁻¹ • iteratedDeriv 3 ξ t⟫_ℝ) =
          fun t ↦ (w₁ t + w₂ t) + w₃ t := by
      ext t
      simp only [w₁, w₂, w₃, inner_add_right, real_inner_smul_right]
    rw [heq, integral_add (f := fun t ↦ w₁ t + w₂ t) (g := w₃)
        ((hf1 hc1).add ((hf1 hc2).const_mul _)) ((hf1 hc3).const_mul _),
      integral_add (f := w₁) (g := w₂) (hf1 hc1) ((hf1 hc2).const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit_lhs, hibp0, hibp1, hibp2] at h2
  rw [hsplit_rhs]
  linarith

end TestIdentity

end Papers.arxiv_2304_15007
