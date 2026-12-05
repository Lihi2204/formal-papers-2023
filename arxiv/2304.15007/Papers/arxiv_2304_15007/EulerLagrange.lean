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

public import Papers.arxiv_2304_15007.VariationalProblems

import Mathlib.MeasureTheory.Function.L2Space

/-!
# First-Order Euler–Lagrange Condition for Physical Minimizers

This module establishes the first-order Euler–Lagrange optimality condition (`\eqref{est10}`)
satisfied by minimizers $\overline{\mathbf{y}}_h$ of the physical weighted inertia-energy
functional $\mathcal{F}_h$ over $\mathcal{A}_h$.

## Main declarations

* `Papers.arxiv_2304_15007.isMinOn_physicalEnergyVal_eulerLagrange`,
  `Papers.arxiv_2304_15007.physicalMinimizer_eulerLagrange`: first-order Euler–Lagrange
  optimality condition (`\eqref{est10}`).

## Source correspondence

* `main.tex` (`\eqref{est10}`, lines 620–623).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2304_15007

variable {N : ℕ}

/-! ### First-order Euler–Lagrange condition (`\eqref{est10}`) -/

section EulerLagrange

private lemma integrable_inner_of_memLp_two {μ : Measure ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin N)} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun t ↦ ⟪u t, v t⟫_ℝ) μ := by
  have hm : AEStronglyMeasurable (fun t ↦ ⟪u t, v t⟫_ℝ) μ :=
    hu.aestronglyMeasurable.inner hv.aestronglyMeasurable
  have hprod : Integrable (fun t ↦ ‖u t‖ * ‖v t‖) μ := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (hu.norm.toLp (fun t ↦ ‖u t‖))
      (hv.norm.toLp (fun t ↦ ‖v t‖))
    refine h1.congr ?_
    filter_upwards [hu.norm.coeFn_toLp, hv.norm.coeFn_toLp] with t ht1 ht2
    simp [ht1, ht2, mul_comm]
  refine hprod.mono' hm (Eventually.of_forall fun t ↦ ?_)
  exact (abs_real_inner_le_norm (u t) (v t)).trans (by simp)

private lemma integrableOn_secondDeriv_inner_exp {h : ℕ+}
    {y ψ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy : IsAdmissibleAt (h : ℝ) y) (hψ : IsAdmissibleAt (h : ℝ) ψ) :
    IntegrableOn (fun t ↦ ⟪w21SecondDeriv y t, w21SecondDeriv ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t))
      (Ioi 0) volume := by
  have hint := integrable_inner_of_memLp_two hy.memLp_secondDeriv hψ.memLp_secondDeriv
  refine ((integrable_expWeightMeasure_iff (h : ℝ)).1 hint).congr (Eventually.of_forall fun t ↦ ?_)
  simp [smul_eq_mul, mul_comm]

private lemma integrableOn_forcing_inner_rep_exp {h : ℕ+}
    {f_h ψ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (hψ : IsAdmissibleAt (h : ℝ) ψ) :
    IntegrableOn (fun t ↦ ⟪f_h t, w21Rep ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t))
      (Ioi 0) volume := by
  have hb : (0 : ℝ) < h := by positivity
  let u : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ ψ ((h : ℝ)⁻¹ * t)
  have hu_adm : IsAdmissible u := hψ.scale_inv_isAdmissible hb
  have hu_mem : MemLp (w21Rep u) 2 (expWeightMeasure 1) := hu_adm.memLp_w21Rep
  have hrep_scale : ∀ t ∈ Ioi (0 : ℝ), w21Rep ψ t = w21Rep u ((h : ℝ) * t) := fun t ht ↦ by
    have h1 := w21Rep_scale hψ.isW21Loc (inv_pos.mpr hb) (mul_nonneg hb.le (mem_Ioi.mp ht).le)
    rw [inv_mul_cancel_left₀ hb.ne'] at h1
    exact h1.symm
  have hψ_mem : MemLp (w21Rep ψ) 2 (expWeightMeasure (h : ℝ)) := by
    have hcomp : MemLp (fun t ↦ w21Rep u ((h : ℝ) * t)) 2 (expWeightMeasure (h : ℝ)) := by
      simpa only [one_mul] using
        (memLp_two_expWeightMeasure_scale_iff (w21Rep u) (a := 1) hb).2 hu_mem
    refine hcomp.ae_eq (ae_expWeightMeasure_iff.2 ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hrep_scale t ht).symm
  have hf_exp : MemLp f_h 2 (expWeightMeasure (h : ℝ)) := by
    have : IsFiniteMeasure (expWeightMeasure (h : ℝ)) := isFiniteMeasure_expWeightMeasure hb
    have hm1 : AEStronglyMeasurable f_h (expWeightMeasure (h : ℝ)) :=
      (aestronglyMeasurable_expWeightMeasure_iff (h : ℝ)).2 hf_h.aestronglyMeasurable
    have he : eLpNorm f_h ∞ (expWeightMeasure (h : ℝ)) ≤
        eLpNorm f_h ∞ (volume.restrict (Ioi 0)) := by
      rw [eLpNorm_exponent_top hm1, eLpNorm_exponent_top hf_h.aestronglyMeasurable]
      exact essSup_le_of_ae_le _ (ae_expWeightMeasure_iff.2 ae_le_eLpNormEssSup)
    have htop : MemLp f_h ∞ (expWeightMeasure (h : ℝ)) := by
      rw [memLp_iff]; exact he.trans_lt hf_h.eLpNorm_lt_top
    exact htop.mono_exponent le_top
  have hint := integrable_inner_of_memLp_two hf_exp hψ_mem
  refine ((integrable_expWeightMeasure_iff (h : ℝ)).1 hint).congr (Eventually.of_forall fun t ↦ ?_)
  simp [smul_eq_mul, mul_comm]

private lemma w21Rep_add_smul_ae_eq {y ψ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy : IsW21Loc y) (hψ : IsW21Loc ψ) (ε : ℝ) :
    w21Rep (y + ε • ψ) =ᵐ[volume.restrict (Ioi 0)] fun t ↦ w21Rep y t + ε • w21Rep ψ t := by
  have h1 := ae_eq_w21Rep (hy.add (hψ.smul ε))
  have h2 := ae_eq_w21Rep hy
  have h3 := ae_eq_w21Rep hψ
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
  exact ht1.symm.trans (by simp [ht2, ht3])

private lemma physicalEnergyVal_add_smul {m : ℝ} {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) {h : ℕ+}
    {y ψ : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsAdmissibleAt (h : ℝ) y)
    (hψ : IsAdmissibleAt (h : ℝ) ψ) (ε : ℝ) :
    physicalEnergyVal m f_h h (y + ε • ψ) - physicalEnergyVal m f_h h y =
      ε ^ 2 * ((m / (2 * (h : ℝ) ^ 2)) *
        ∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv ψ t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) +
      ε * ((m / (h : ℝ) ^ 2) *
        (∫ t in Ioi (0 : ℝ), ⟪w21SecondDeriv y t, w21SecondDeriv ψ t⟫_ℝ *
          Real.exp (-(h : ℝ) * t)) -
        ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t)) := by
  have hyy := hy.integrableOn_sq_norm_secondDeriv_mul_exp
  have hψψ := hψ.integrableOn_sq_norm_secondDeriv_mul_exp
  have hyψ := integrableOn_secondDeriv_inner_exp hy hψ
  have hfy := integrableOn_forcing_inner_rep_exp hf_h hy
  have hfψ := integrableOn_forcing_inner_rep_exp hf_h hψ
  have hae2 : w21SecondDeriv (y + ε • ψ) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ w21SecondDeriv y t + ε • w21SecondDeriv ψ t := by
    refine (w21SecondDeriv_ae_eq_add hy.isW21Loc (hψ.isW21Loc.smul ε)).trans ?_
    filter_upwards [w21SecondDeriv_ae_eq_smul hψ.isW21Loc ε] with t ht
    simp [ht]
  have hsq_eq :
      ∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv (y + ε • ψ) t‖ ^ 2 * Real.exp (-(h : ℝ) * t) =
        (∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv y t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) +
        (2 * ε) * (∫ t in Ioi (0 : ℝ), ⟪w21SecondDeriv y t, w21SecondDeriv ψ t⟫_ℝ *
          Real.exp (-(h : ℝ) * t)) +
        ε ^ 2 * (∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv ψ t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) := by
    calc ∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv (y + ε • ψ) t‖ ^ 2 * Real.exp (-(h : ℝ) * t)
        = ∫ t in Ioi (0 : ℝ),
            ((‖w21SecondDeriv y t‖ ^ 2 * Real.exp (-(h : ℝ) * t) +
              (2 * ε) * (⟪w21SecondDeriv y t, w21SecondDeriv ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t))) +
              ε ^ 2 * (‖w21SecondDeriv ψ t‖ ^ 2 * Real.exp (-(h : ℝ) * t))) := by
          refine integral_congr_ae ?_
          filter_upwards [hae2] with t ht
          rw [ht, norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow,
            sq_abs]
          ring
      _ = (∫ t in Ioi (0 : ℝ),
            (‖w21SecondDeriv y t‖ ^ 2 * Real.exp (-(h : ℝ) * t) +
              (2 * ε) * (⟪w21SecondDeriv y t, w21SecondDeriv ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t)))) +
            ∫ t in Ioi (0 : ℝ), ε ^ 2 * (‖w21SecondDeriv ψ t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) := by
          have hyy' : Integrable (fun t ↦ ‖w21SecondDeriv y t‖ ^ 2 * Real.exp (-(h : ℝ) * t))
              (volume.restrict (Ioi 0)) := hyy
          have hyψ' : Integrable (fun t ↦
              (2 * ε) * (⟪w21SecondDeriv y t, w21SecondDeriv ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t)))
              (volume.restrict (Ioi 0)) := hyψ.const_mul (2 * ε)
          exact integral_add (hyy'.add hyψ') (hψψ.const_mul (ε ^ 2))
      _ = (∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv y t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) +
            (2 * ε) * (∫ t in Ioi (0 : ℝ), ⟪w21SecondDeriv y t, w21SecondDeriv ψ t⟫_ℝ *
              Real.exp (-(h : ℝ) * t)) +
            ε ^ 2 * (∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv ψ t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) := by
          rw [integral_add hyy (hyψ.const_mul (2 * ε)), integral_const_mul, integral_const_mul]
  have hlin_eq :
      ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep (y + ε • ψ) t⟫_ℝ * Real.exp (-(h : ℝ) * t) =
        (∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep y t⟫_ℝ * Real.exp (-(h : ℝ) * t)) +
        ε * (∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t)) := by
    calc ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep (y + ε • ψ) t⟫_ℝ * Real.exp (-(h : ℝ) * t)
        = ∫ t in Ioi (0 : ℝ),
            (⟪f_h t, w21Rep y t⟫_ℝ * Real.exp (-(h : ℝ) * t) +
              ε * (⟪f_h t, w21Rep ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t))) := by
          refine integral_congr_ae ?_
          filter_upwards [w21Rep_add_smul_ae_eq hy.isW21Loc hψ.isW21Loc ε] with t ht
          rw [ht, inner_add_right, inner_smul_right]
          ring
      _ = (∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep y t⟫_ℝ * Real.exp (-(h : ℝ) * t)) +
            ε * (∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t)) := by
          rw [integral_add hfy (hfψ.const_mul ε), integral_const_mul]
  rw [physicalEnergyVal_def, physicalEnergyVal_def, hsq_eq, hlin_eq]
  ring

private lemma linear_eq_zero_of_quad_nonneg {A B : ℝ} (hA : 0 ≤ A)
    (hquad : ∀ ε : ℝ, 0 ≤ ε ^ 2 * A + ε * B) : B = 0 := by
  by_contra hB
  set c : ℝ := A + 1
  have hc : 0 < c := by linarith
  set ε : ℝ := -B / (2 * c)
  have h0 := hquad ε
  have hle : ε ^ 2 * A + ε * B ≤ ε ^ 2 * c + ε * B := by
    gcongr; linarith
  have hval : ε ^ 2 * c + ε * B = -(B ^ 2) / (4 * c) := by
    simp only [ε]
    field_simp [hc.ne']
    ring
  have hneg : -(B ^ 2) / (4 * c) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hB)) (by positivity)
  linarith

/-- **First-order Euler–Lagrange optimality condition (`\eqref{est10}`).** Any minimizer
`y ∈ physicalAdmissibleSet u₀ v₀ h` of `physicalEnergyVal m f_h h` satisfies
`m h⁻² ∫₀^∞ ⟪y''(t), ψ''(t)⟫ e^{-ht} dt = ∫₀^∞ ⟪f_h(t), ψ(t)⟫ e^{-ht} dt` for every variation
`ψ ∈ IsAdmissibleAt h` with `ψ(0) = ψ'(0) = 0`. -/
theorem isMinOn_physicalEnergyVal_eulerLagrange {m : ℝ} (hm : 0 < m)
    {u₀ v₀ : EuclideanSpace ℝ (Fin N)} {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) {h : ℕ+}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : y ∈ physicalAdmissibleSet u₀ v₀ h)
    (hmin : IsMinOn (physicalEnergyVal m f_h h) (physicalAdmissibleSet u₀ v₀ h) y)
    {ψ : ℝ → EuclideanSpace ℝ (Fin N)} (hψ : IsAdmissibleAt (h : ℝ) ψ)
    (hψ0 : w21TraceZero ψ = 0) (hψ1 : w21DerivTraceZero ψ = 0) :
    (m / (h : ℝ) ^ 2) *
        ∫ t in Ioi (0 : ℝ), ⟪w21SecondDeriv y t, w21SecondDeriv ψ t⟫_ℝ *
          Real.exp (-(h : ℝ) * t) =
      ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t) := by
  have hy_mem := mem_physicalAdmissibleSet_iff.mp hy
  have hA : 0 ≤ (m / (2 * (h : ℝ) ^ 2)) *
      ∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv ψ t‖ ^ 2 * Real.exp (-(h : ℝ) * t) :=
    mul_nonneg (by positivity)
      (integral_nonneg fun t ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hquad : ∀ ε : ℝ, 0 ≤ ε ^ 2 * ((m / (2 * (h : ℝ) ^ 2)) *
        ∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv ψ t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) +
      ε * ((m / (h : ℝ) ^ 2) *
        (∫ t in Ioi (0 : ℝ), ⟪w21SecondDeriv y t, w21SecondDeriv ψ t⟫_ℝ *
          Real.exp (-(h : ℝ) * t)) -
        ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t)) := by
    intro ε
    rw [← physicalEnergyVal_add_smul hf_h hy_mem.1 hψ ε]
    have hadm : y + ε • ψ ∈ physicalAdmissibleSet u₀ v₀ h := by
      rw [mem_physicalAdmissibleSet_iff]
      exact ⟨hy_mem.1.add (hψ.smul ε),
        by rw [w21TraceZero_add hy_mem.1.isW21Loc (hψ.isW21Loc.smul ε),
          w21TraceZero_smul hψ.isW21Loc ε, hy_mem.2.1, hψ0, smul_zero, add_zero],
        by rw [w21DerivTraceZero_add hy_mem.1.isW21Loc (hψ.isW21Loc.smul ε),
          w21DerivTraceZero_smul hψ.isW21Loc ε, hy_mem.2.2, hψ1, smul_zero, add_zero]⟩
    exact sub_nonneg.mpr (hmin hadm)
  exact sub_eq_zero.mp (linear_eq_zero_of_quad_nonneg hA hquad)

/-- First-order Euler–Lagrange optimality condition (`\eqref{est10}`) specialized to
`physicalMinimizer`. -/
theorem physicalMinimizer_eulerLagrange {m : ℝ} (hm : 0 < m)
    {u₀ v₀ : EuclideanSpace ℝ (Fin N)} {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) {h : ℕ+}
    {ψ : ℝ → EuclideanSpace ℝ (Fin N)} (hψ : IsAdmissibleAt (h : ℝ) ψ)
    (hψ0 : w21TraceZero ψ = 0) (hψ1 : w21DerivTraceZero ψ = 0) :
    (m / (h : ℝ) ^ 2) *
        ∫ t in Ioi (0 : ℝ), ⟪w21SecondDeriv (physicalMinimizer m hm u₀ v₀ hf_h h) t,
          w21SecondDeriv ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t) =
      ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t) :=
  isMinOn_physicalEnergyVal_eulerLagrange hm hf_h (physicalMinimizer_mem m hm u₀ v₀ hf_h h)
    (physicalMinimizer_isMinOn m hm u₀ v₀ hf_h h) hψ hψ0 hψ1

end EulerLagrange

end Papers.arxiv_2304_15007
