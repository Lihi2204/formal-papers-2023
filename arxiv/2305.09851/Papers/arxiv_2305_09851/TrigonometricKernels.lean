module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Domingos Djinja, Sergei Silvestrov, and Alex Behakanira Tumwesigye, "Convergence of commutator of
linear integral operators with separable kernel representing monomial covariance type commutation
relations in L_p", arXiv:2305.09851 (v1), https://arxiv.org/abs/2305.09851. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2305.09851/README.md.
-/

public import Papers.arxiv_2305_09851.TrigonometricIntegrals

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Algebraic Structure and Norm Convergence of Trigonometric Separable-Kernel Operators

Algebraic composition (`trigKernelCLM_mul`), commutator formulas (`trigKernelCLM_commutator`,
`coeFn_trigKernelCLM_commutator`), vanishing/commutativity criteria (`trigKernelCLM_eq_zero_iff`,
`trigKernelCLM_commute_iff`), Hölder scaling (`trigNormScale`), sharp operator-norm bounds
(`norm_trigKernelCLM_le`, `norm_trigKernelCLM_apply_le`, `norm_trigKernelCLM_le_schur`), and
coefficient-wise norm convergence (`tendsto_trigKernelCLM`) on `Lp ℝ p (volume : Measure ℝ)`
(`1 ≤ p ≤ ∞`) for Djinja, Silvestrov, and Tumwesigye (`arXiv:2305.09851v1`, Proposition 2 and
Remark 4).
-/

public section

namespace Papers.arxiv_2305_09851

open Filter MeasureTheory
open scoped ENNReal Topology

/-! ### Section 1: Multiplication, commutator, and commutativity characterization -/

section TrigAlgebra

private theorem integralPairing_trig_right_of_subset {α β α₁ β₁ ω r : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0) :
    (integralPairing volume (Set.Icc α₁ β₁) (fun s ↦ r * Real.cos (ω * s))
        (fun s ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) s * Real.sin (ω * s)) = 0) ∧
      (integralPairing volume (Set.Icc α₁ β₁) (fun s ↦ r * Real.sin (ω * s))
        (fun s ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) s * Real.sin (ω * s)) =
        r * trigSigma1 α₁ β₁ ω) ∧
      (integralPairing volume (Set.Icc α₁ β₁) (fun s ↦ r * Real.cos (ω * s))
        (fun s ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) s * Real.cos (ω * s)) =
        r * trigSigma2 α₁ β₁ ω) ∧
      (integralPairing volume (Set.Icc α₁ β₁) (fun s ↦ r * Real.sin (ω * s))
        (fun s ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) s * Real.cos (ω * s)) = 0) := by
  have hind : ∀ s ∈ Set.Icc α₁ β₁, (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) s = 1 :=
    fun s hs ↦ Set.indicator_of_mem (Set.Icc_subset_Icc hα hβ hs) _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [integralPairing_def]
  · rw [setIntegral_congr_fun measurableSet_Icc (g :=
    fun s ↦ r * (Real.sin (ω * s) * Real.cos (ω * s)))
        fun s hs ↦ by simp only [hind s hs]; ring,
      integral_const_mul, h_orth, mul_zero]
  · rw [trigSigma1_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by simp only [hind s hs]; ring
  · rw [trigSigma2_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by simp only [hind s hs]; ring
  · rw [setIntegral_congr_fun measurableSet_Icc (g :=
    fun s ↦ r * (Real.sin (ω * s) * Real.cos (ω * s)))
        fun s hs ↦ by simp only [hind s hs]; ring,
      integral_const_mul, h_orth, mul_zero]

/-- Exact composition formula for two `trigKernelCLM` operators when `[α₁, β₁] ⊆ [α, β]` and
`sin (ω * ·)` is orthogonal to `cos (ω * ·)` on `[α₁, β₁]`. -/
theorem trigKernelCLM_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    trigKernelCLM p α β α₁ β₁ ω a₁ a₂ a₃ a₄ * trigKernelCLM p α β α₁ β₁ ω b₁ b₂ b₃ b₄ =
      trigKernelCLM p α β α₁ β₁ ω
        (a₃ * b₁ * trigSigma1 α₁ β₁ ω + a₁ * b₂ * trigSigma2 α₁ β₁ ω)
        (a₄ * b₁ * trigSigma1 α₁ β₁ ω + a₂ * b₂ * trigSigma2 α₁ β₁ ω)
        (a₃ * b₃ * trigSigma1 α₁ β₁ ω + a₁ * b₄ * trigSigma2 α₁ β₁ ω)
        (a₄ * b₃ * trigSigma1 α₁ β₁ ω + a₂ * b₄ * trigSigma2 α₁ β₁ ω) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [trigKernelCLM_def, trigKernelCLM_def, trigKernelCLM_def,
    separableKernelCLM_mul_apply measurableSet_Icc measurableSet_Icc
      (memLp_trigKernelLeft p α β ω) (memLp_trigKernelRight p α₁ β₁ ω a₁ a₂ a₃ a₄)
      (memLp_trigKernelLeft p α β ω) (memLp_trigKernelRight p α₁ β₁ ω b₁ b₂ b₃ b₄) x,
    separableKernelCLM_apply]
  have hQ_cos : ∀ r : ℝ,
      integralPairing volume (Set.Icc α₁ β₁) (fun s ↦ r * Real.cos (ω * s)) x =
        r * integralPairing volume (Set.Icc α₁ β₁) (fun s ↦ Real.cos (ω * s)) x :=
    fun r ↦ integralPairing_smul_left volume (Set.Icc α₁ β₁) r _ _
  have hQ_sin : ∀ r : ℝ,
      integralPairing volume (Set.Icc α₁ β₁) (fun s ↦ r * Real.sin (ω * s)) x =
        r * integralPairing volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (ω * s)) x :=
    fun r ↦ integralPairing_smul_left volume (Set.Icc α₁ β₁) r _ _
  have ha02 : (memLp_trigKernelLeft p α β ω 2).toLp _ =
      (memLp_trigKernelLeft p α β ω 0).toLp _ :=
    Lp.ext ((MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _).symm)
  have ha13 : (memLp_trigKernelLeft p α β ω 3).toLp _ =
      (memLp_trigKernelLeft p α β ω 1).toLp _ :=
    Lp.ext ((MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _).symm)
  simp only [Fin.sum_univ_four, Fin.isValue]
  rw [ha02, ha13]
  generalize (memLp_trigKernelLeft p α β ω 0).toLp _ = vSin
  generalize (memLp_trigKernelLeft p α β ω 1).toLp _ = vCos
  have hp := fun r ↦ integralPairing_trig_right_of_subset (ω := ω) (r := r) hα hβ h_orth
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    (hp _).1, (hp _).2.1, (hp _).2.2.1, (hp _).2.2.2,
    hQ_cos, hQ_sin, zero_mul, zero_smul, zero_add, add_zero]
  module

/-- Commutator formula for two `trigKernelCLM` operators under `[α₁, β₁] ⊆ [α, β]` and
orthogonality on `[α₁, β₁]`. -/
theorem trigKernelCLM_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    trigKernelCLM p α β α₁ β₁ ω a₁ a₂ a₃ a₄ * trigKernelCLM p α β α₁ β₁ ω b₁ b₂ b₃ b₄ -
        trigKernelCLM p α β α₁ β₁ ω b₁ b₂ b₃ b₄ * trigKernelCLM p α β α₁ β₁ ω a₁ a₂ a₃ a₄ =
      trigKernelCLM p α β α₁ β₁ ω
        (a₃ * b₁ * trigSigma1 α₁ β₁ ω - b₃ * a₁ * trigSigma1 α₁ β₁ ω +
          a₁ * b₂ * trigSigma2 α₁ β₁ ω - b₁ * a₂ * trigSigma2 α₁ β₁ ω)
        ((b₁ * a₄ - a₁ * b₄) * trigSigma1 α₁ β₁ ω)
        ((a₁ * b₄ - b₁ * a₄) * trigSigma2 α₁ β₁ ω)
        (a₄ * b₃ * trigSigma1 α₁ β₁ ω - b₄ * a₃ * trigSigma1 α₁ β₁ ω +
          a₂ * b₄ * trigSigma2 α₁ β₁ ω - b₂ * a₄ * trigSigma2 α₁ β₁ ω) := by
  rw [trigKernelCLM_mul hα hβ h_orth, trigKernelCLM_mul hα hβ h_orth, ← trigKernelCLM_sub]
  congr 1 <;> ring

/-- Almost-everywhere integral representation of the commutator of two `trigKernelCLM` operators. -/
theorem coeFn_trigKernelCLM_commutator {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (trigKernelCLM p α β α₁ β₁ ω a₁ a₂ a₃ a₄ *
          trigKernelCLM p α β α₁ β₁ ω b₁ b₂ b₃ b₄ -
        trigKernelCLM p α β α₁ β₁ ω b₁ b₂ b₃ b₄ *
          trigKernelCLM p α β α₁ β₁ ω a₁ a₂ a₃ a₄) x =ᵐ[volume]
      fun t ↦ ∫ s in Set.Icc α₁ β₁, (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
        ((a₃ * b₁ * trigSigma1 α₁ β₁ ω - b₃ * a₁ * trigSigma1 α₁ β₁ ω +
            a₁ * b₂ * trigSigma2 α₁ β₁ ω - b₁ * a₂ * trigSigma2 α₁ β₁ ω) *
            Real.sin (ω * t) * Real.cos (ω * s) +
          ((b₁ * a₄ - a₁ * b₄) * trigSigma1 α₁ β₁ ω) * Real.cos (ω * t) * Real.cos (ω * s) +
          ((a₁ * b₄ - b₁ * a₄) * trigSigma2 α₁ β₁ ω) * Real.sin (ω * t) * Real.sin (ω * s) +
          (a₄ * b₃ * trigSigma1 α₁ β₁ ω - b₄ * a₃ * trigSigma1 α₁ β₁ ω +
            a₂ * b₄ * trigSigma2 α₁ β₁ ω - b₂ * a₄ * trigSigma2 α₁ β₁ ω) *
            Real.cos (ω * t) * Real.sin (ω * s)) * x s := by
  rw [trigKernelCLM_commutator hα hβ h_orth]
  exact coeFn_trigKernelCLM x

private theorem ae_zero_trig_linear_combo {α₁ β₁ ω u v : ℝ}
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc α₁ β₁),
      u * Real.sin (ω * t) + v * Real.cos (ω * t) = 0) :
    u = 0 ∧ v = 0 := by
  have hsin : Continuous (fun t ↦ Real.sin (ω * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcos : Continuous (fun t ↦ Real.cos (ω * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_int : IntegrableOn (fun t ↦ Real.sin (ω * t) ^ 2) (Set.Icc α₁ β₁) volume :=
    (hsin.pow 2).integrableOn_Icc
  have hcos_int : IntegrableOn (fun t ↦ Real.cos (ω * t) ^ 2) (Set.Icc α₁ β₁) volume :=
    (hcos.pow 2).integrableOn_Icc
  have hsc_int : IntegrableOn (fun t ↦ Real.sin (ω * t) * Real.cos (ω * t)) (Set.Icc α₁ β₁)
      volume := (hsin.mul hcos).integrableOn_Icc
  have hu : u * trigSigma1 α₁ β₁ ω = 0 := by
    have h0 := integral_eq_zero_of_ae (hae.mono fun t ht ↦
      show (u * Real.sin (ω * t) + v * Real.cos (ω * t)) * Real.sin (ω * t) = 0 by simp [ht])
    rw [show (fun t ↦ (u * Real.sin (ω * t) + v * Real.cos (ω * t)) * Real.sin (ω * t)) =
        fun t ↦ u * Real.sin (ω * t) ^ 2 + v * (Real.sin (ω * t) * Real.cos (ω * t)) from
          funext fun t ↦ by ring,
      integral_add (hsin_int.const_mul u) (hsc_int.const_mul v),
      integral_const_mul, integral_const_mul, ← trigSigma1_def, h_orth, mul_zero, add_zero] at h0
    exact h0
  have hv : v * trigSigma2 α₁ β₁ ω = 0 := by
    have h0 := integral_eq_zero_of_ae (hae.mono fun t ht ↦
      show (u * Real.sin (ω * t) + v * Real.cos (ω * t)) * Real.cos (ω * t) = 0 by simp [ht])
    rw [show (fun t ↦ (u * Real.sin (ω * t) + v * Real.cos (ω * t)) * Real.cos (ω * t)) =
        fun t ↦ u * (Real.sin (ω * t) * Real.cos (ω * t)) + v * Real.cos (ω * t) ^ 2 from
          funext fun t ↦ by ring,
      integral_add (hsc_int.const_mul u) (hcos_int.const_mul v),
      integral_const_mul, integral_const_mul, ← trigSigma2_def, h_orth, mul_zero, zero_add] at h0
    exact h0
  exact ⟨(mul_eq_zero.1 hu).resolve_right hσ₁, (mul_eq_zero.1 hv).resolve_right hσ₂⟩

private theorem trigKernelCLM_eq_zero_eval_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ : ℝ} (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (g : ℝ → ℝ) (hg : Continuous g) (hg_bdd : ∀ s, |g s| ≤ 1)
    (hT : trigKernelCLM p α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ = 0) :
    ∀ᵐ t ∂volume.restrict (Set.Icc α₁ β₁),
      (θ₁ * Real.sin (ω * t) + θ₂ * Real.cos (ω * t)) *
          (∫ s in Set.Icc α₁ β₁, Real.cos (ω * s) * g s) +
        (θ₃ * Real.sin (ω * t) + θ₄ * Real.cos (ω * t)) *
          (∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * g s) = 0 := by
  have h1 : MemLp ((Set.Icc α₁ β₁).indicator (fun _ ↦ (1 : ℝ))) p volume :=
    memLp_indicator_const p measurableSet_Icc.nullMeasurableSet 1
      (.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hg_mem : MemLp ((Set.Icc α₁ β₁).indicator g) p volume :=
    h1.mono' (hg.measurable.indicator measurableSet_Icc).aestronglyMeasurable
      (.of_forall fun s ↦ by by_cases hs : s ∈ Set.Icc α₁ β₁ <;> simp [hs, hg_bdd s])
  let u := hg_mem.toLp ((Set.Icc α₁ β₁).indicator g)
  have hu0 : ∀ᵐ t ∂volume, (trigKernelCLM p α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ u) t = 0 := by
    rw [hT, zero_apply]; exact Lp.coeFn_zero ℝ p volume
  have hu_eq : ∀ᵐ s ∂volume.restrict (Set.Icc α₁ β₁), u s = g s := by
    filter_upwards [ae_restrict_of_ae hg_mem.coeFn_toLp,
      ae_restrict_mem measurableSet_Icc] with s hs hmem
    rw [hs, Set.indicator_of_mem hmem]
  have hcg : IntegrableOn (fun s ↦ Real.cos (ω * s) * g s) (Set.Icc α₁ β₁) volume :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hg).integrableOn_Icc
  have hsg : IntegrableOn (fun s ↦ Real.sin (ω * s) * g s) (Set.Icc α₁ β₁) volume :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hg).integrableOn_Icc
  filter_upwards [ae_restrict_of_ae (coeFn_trigKernelCLM u), ae_restrict_of_ae hu0,
    ae_restrict_mem measurableSet_Icc] with t ht h0 hmem
  rw [← h0, ht]
  have hind : (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t = 1 :=
    Set.indicator_of_mem (Set.Icc_subset_Icc hα hβ hmem) _
  symm
  calc ∫ s in Set.Icc α₁ β₁, (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
        (θ₁ * Real.sin (ω * t) * Real.cos (ω * s) + θ₂ * Real.cos (ω * t) * Real.cos (ω * s) +
         θ₃ * Real.sin (ω * t) * Real.sin (ω * s) + θ₄ * Real.cos (ω * t) * Real.sin (ω * s)) *
        u s
      = ∫ s in Set.Icc α₁ β₁,
          ((θ₁ * Real.sin (ω * t) + θ₂ * Real.cos (ω * t)) * (Real.cos (ω * s) * g s) +
           (θ₃ * Real.sin (ω * t) + θ₄ * Real.cos (ω * t)) * (Real.sin (ω * s) * g s)) := by
        refine integral_congr_ae (hu_eq.mono fun s hs ↦ ?_)
        dsimp only; rw [hs, hind]; ring
    _ = (θ₁ * Real.sin (ω * t) + θ₂ * Real.cos (ω * t)) *
            (∫ s in Set.Icc α₁ β₁, Real.cos (ω * s) * g s) +
          (θ₃ * Real.sin (ω * t) + θ₄ * Real.cos (ω * t)) *
            (∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * g s) := by
        rw [integral_add (hcg.const_mul _) (hsg.const_mul _),
          integral_const_mul, integral_const_mul]

/-- Vanishing criterion: when `[α₁, β₁] ⊆ [α, β]`, `sin(ω·)` and `cos(ω·)` are orthogonal on
`[α₁, β₁]`, and `σ₁ ≠ 0`, `σ₂ ≠ 0`, a `trigKernelCLM` operator vanishes if and only if all four
coefficients vanish. -/
theorem trigKernelCLM_eq_zero_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) :
    trigKernelCLM p α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ = 0 ↔
      θ₁ = 0 ∧ θ₂ = 0 ∧ θ₃ = 0 ∧ θ₄ = 0 := by
  constructor
  · intro hT
    have hcos_ae := trigKernelCLM_eq_zero_eval_ae hα hβ (fun s ↦ Real.cos (ω * s))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      (fun _ ↦ Real.abs_cos_le_one _) hT
    have hsin_ae := trigKernelCLM_eq_zero_eval_ae hα hβ (fun s ↦ Real.sin (ω * s))
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      (fun _ ↦ Real.abs_sin_le_one _) hT
    have hcc : ∫ s in Set.Icc α₁ β₁, Real.cos (ω * s) * Real.cos (ω * s) = trigSigma2 α₁ β₁ ω := by
      rw [trigSigma2_def]; simp_rw [sq]
    have hss : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.sin (ω * s) = trigSigma1 α₁ β₁ ω := by
      rw [trigSigma1_def]; simp_rw [sq]
    have hae12 : ∀ᵐ t ∂volume.restrict (Set.Icc α₁ β₁),
        (θ₁ * trigSigma2 α₁ β₁ ω) * Real.sin (ω * t) +
          (θ₂ * trigSigma2 α₁ β₁ ω) * Real.cos (ω * t) = 0 := by
      filter_upwards [hcos_ae] with t ht
      rw [hcc, h_orth, mul_zero, add_zero] at ht; linarith
    have hae34 : ∀ᵐ t ∂volume.restrict (Set.Icc α₁ β₁),
        (θ₃ * trigSigma1 α₁ β₁ ω) * Real.sin (ω * t) +
          (θ₄ * trigSigma1 α₁ β₁ ω) * Real.cos (ω * t) = 0 := by
      filter_upwards [hsin_ae] with t ht
      have hcs : ∫ s in Set.Icc α₁ β₁, Real.cos (ω * s) * Real.sin (ω * s) = 0 := by
        simpa only [mul_comm] using h_orth
      rw [hcs, hss, mul_zero, zero_add] at ht; linarith
    obtain ⟨h12_1, h12_2⟩ := ae_zero_trig_linear_combo h_orth hσ₁ hσ₂ hae12
    obtain ⟨h34_1, h34_2⟩ := ae_zero_trig_linear_combo h_orth hσ₁ hσ₂ hae34
    exact ⟨(mul_eq_zero.1 h12_1).resolve_right hσ₂, (mul_eq_zero.1 h12_2).resolve_right hσ₂,
      (mul_eq_zero.1 h34_1).resolve_right hσ₁, (mul_eq_zero.1 h34_2).resolve_right hσ₁⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact trigKernelCLM_zero

/-- Necessary and sufficient condition for two `trigKernelCLM` operators to commute when
`[α₁, β₁] ⊆ [α, β]`, `sin(ω·)` and `cos(ω·)` are orthogonal on `[α₁, β₁]`, and `σ₁ ≠ 0`,
`σ₂ ≠ 0`. -/
theorem trigKernelCLM_commute_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (h_orth : ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0)
    (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    trigKernelCLM p α β α₁ β₁ ω a₁ a₂ a₃ a₄ * trigKernelCLM p α β α₁ β₁ ω b₁ b₂ b₃ b₄ =
        trigKernelCLM p α β α₁ β₁ ω b₁ b₂ b₃ b₄ * trigKernelCLM p α β α₁ β₁ ω a₁ a₂ a₃ a₄ ↔
      (a₃ * b₁ * trigSigma1 α₁ β₁ ω - b₃ * a₁ * trigSigma1 α₁ β₁ ω =
          b₁ * a₂ * trigSigma2 α₁ β₁ ω - a₁ * b₂ * trigSigma2 α₁ β₁ ω) ∧
        (a₄ * b₁ = b₄ * a₁) ∧
        (a₄ * b₃ * trigSigma1 α₁ β₁ ω - b₄ * a₃ * trigSigma1 α₁ β₁ ω =
          b₂ * a₄ * trigSigma2 α₁ β₁ ω - a₂ * b₄ * trigSigma2 α₁ β₁ ω) := by
  rw [← sub_eq_zero, trigKernelCLM_commutator hα hβ h_orth,
    trigKernelCLM_eq_zero_iff hα hβ h_orth hσ₁ hσ₂]
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    refine ⟨by linarith, ?_, by linarith⟩
    have h2' : b₁ * a₄ - a₁ * b₄ = 0 := (mul_eq_zero.1 h2).resolve_right hσ₁
    linarith
  · rintro ⟨h1, h2, h4⟩
    refine ⟨by linarith, ?_, ?_, by linarith⟩
    · rw [show b₁ * a₄ - a₁ * b₄ = a₄ * b₁ - b₄ * a₁ by ring, h2, sub_self, zero_mul]
    · rw [show a₁ * b₄ - b₁ * a₄ = b₄ * a₁ - a₄ * b₁ by ring, h2, sub_self, zero_mul]

end TrigAlgebra

/-! ### Section 2: Sharp Hölder operator-norm bounds, Schur bound, and convergence -/

section TrigNormBounds

/-- Exponent-dependent interval-length scaling factor in the Hölder operator-norm bound for
`trigKernelCLM`: `|β - α|` at `p = 1`, `|β₁ - α₁|` at `p = ∞`, and
`|β - α| ^ p⁻¹ * |β₁ - α₁| ^ (1 - p⁻¹)` for `1 < p < ∞`. -/
@[expose]
noncomputable def trigNormScale (p : ℝ≥0∞) (α β α₁ β₁ : ℝ) : ℝ :=
  if p = 1 then |β - α|
  else if p = ∞ then |β₁ - α₁|
  else |β - α| ^ p.toReal⁻¹ * |β₁ - α₁| ^ (1 - p.toReal⁻¹)

theorem trigNormScale_def (p : ℝ≥0∞) (α β α₁ β₁ : ℝ) :
    trigNormScale p α β α₁ β₁ =
      if p = 1 then |β - α|
      else if p = ∞ then |β₁ - α₁|
      else |β - α| ^ p.toReal⁻¹ * |β₁ - α₁| ^ (1 - p.toReal⁻¹) := rfl

@[simp]
theorem trigNormScale_one (α β α₁ β₁ : ℝ) :
    trigNormScale 1 α β α₁ β₁ = |β - α| := by
  simp [trigNormScale_def]

@[simp]
theorem trigNormScale_top (α β α₁ β₁ : ℝ) :
    trigNormScale ∞ α β α₁ β₁ = |β₁ - α₁| := by
  simp [trigNormScale_def]

/-- Expression for `trigNormScale` in terms of the Hölder conjugate `q` when `1 < p < ∞`. -/
theorem trigNormScale_of_one_lt_of_ne_top {p q : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p ≠ ∞)
    [p.HolderConjugate q] (α β α₁ β₁ : ℝ) :
    trigNormScale p α β α₁ β₁ = |β - α| ^ p.toReal⁻¹ * |β₁ - α₁| ^ q.toReal⁻¹ := by
  have hp_ne_one : p ≠ 1 := hp₁.ne'
  rw [trigNormScale_def, ite_eq_right hp_ne_one, ite_eq_right hp_top]
  have hp_real : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp₁
  have hpq_real : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hp_real
  have hexp : 1 - p.toReal⁻¹ = q.toReal⁻¹ := by
    linarith [hpq_real.inv_add_inv_eq_one]
  rw [hexp]

/-- Nonnegativity of `trigNormScale`. -/
theorem trigNormScale_nonneg (p : ℝ≥0∞) (α β α₁ β₁ : ℝ) :
    0 ≤ trigNormScale p α β α₁ β₁ := by
  rw [trigNormScale_def]
  split_ifs <;> positivity

private theorem continuous_and_abs_le_one_trig (ω : ℝ) (isSin : Bool) :
    Continuous (fun t ↦ if isSin then Real.sin (ω * t) else Real.cos (ω * t)) ∧
      ∀ t, |if isSin then Real.sin (ω * t) else Real.cos (ω * t)| ≤ 1 := by
  cases isSin
  · exact ⟨Real.continuous_cos.comp (continuous_const.mul continuous_id),
      fun _ ↦ Real.abs_cos_le_one _⟩
  · exact ⟨Real.continuous_sin.comp (continuous_const.mul continuous_id),
      fun _ ↦ Real.abs_sin_le_one _⟩

private theorem eLpNorm_trigKernelLeft_le {p : ℝ≥0∞} {α β ω : ℝ} (i : Fin 4) :
    eLpNorm
      (![fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.sin (ω * t),
         fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.cos (ω * t),
         fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.sin (ω * t),
         fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.cos (ω * t)] i)
      p volume ≤ ENNReal.ofReal (β - α) ^ p.toReal⁻¹ := by
  have hle : ∀ g : ℝ → ℝ, Continuous g → (∀ t, |g t| ≤ 1) →
      eLpNorm (fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * g t) p volume ≤
        ENNReal.ofReal (β - α) ^ p.toReal⁻¹ := by
    intro g hg hg_bdd
    have hmeas : AEStronglyMeasurable
        (fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * g t) volume :=
      ((measurable_const.indicator measurableSet_Icc).mul hg.measurable).aestronglyMeasurable
    have hmono := eLpNorm_mono (p := p) hmeas (g := (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)))
      fun t ↦ by by_cases ht : t ∈ Set.Icc α β <;> simp [ht, hg_bdd t]
    refine hmono.trans ((eLpNorm_indicator_const_le (1 : ℝ) p
      measurableSet_Icc.nullMeasurableSet).trans_eq ?_)
    rw [eNorm_one, one_mul, Real.volume_Icc, one_div]
  obtain ⟨hsin_c, hsin_b⟩ := continuous_and_abs_le_one_trig ω true
  obtain ⟨hcos_c, hcos_b⟩ := continuous_and_abs_le_one_trig ω false
  fin_cases i <;> first | exact hle _ hsin_c hsin_b | exact hle _ hcos_c hcos_b

private theorem eLpNorm_trigKernelRight_le {p : ℝ≥0∞} {α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ : ℝ}
    (i : Fin 4) :
    eLpNorm
      (![fun s ↦ θ₁ * Real.cos (ω * s),
         fun s ↦ θ₂ * Real.cos (ω * s),
         fun s ↦ θ₃ * Real.sin (ω * s),
         fun s ↦ θ₄ * Real.sin (ω * s)] i)
      p.conjExponent (volume.restrict (Set.Icc α₁ β₁)) ≤
        ENNReal.ofReal (β₁ - α₁) ^ p.conjExponent.toReal⁻¹ *
          ENNReal.ofReal (![|θ₁|, |θ₂|, |θ₃|, |θ₄|] i) := by
  have hle : ∀ θ : ℝ, ∀ g : ℝ → ℝ, Continuous g → (∀ s, |g s| ≤ 1) →
      eLpNorm (fun s ↦ θ * g s) p.conjExponent (volume.restrict (Set.Icc α₁ β₁)) ≤
        ENNReal.ofReal (β₁ - α₁) ^ p.conjExponent.toReal⁻¹ * ENNReal.ofReal |θ| := by
    intro θ g hg hg_bdd
    have hmeas : AEStronglyMeasurable (fun s ↦ θ * g s) (volume.restrict (Set.Icc α₁ β₁)) :=
      (continuous_const.mul hg).aestronglyMeasurable
    refine (eLpNorm_le_of_ae_bound (C := |θ|) hmeas (.of_forall fun s ↦ ?_)).trans_eq ?_
    · simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_left (hg_bdd s) (abs_nonneg θ)
    · rw [Measure.restrict_apply_univ, Real.volume_Icc]
  obtain ⟨hsin_c, hsin_b⟩ := continuous_and_abs_le_one_trig ω true
  obtain ⟨hcos_c, hcos_b⟩ := continuous_and_abs_le_one_trig ω false
  fin_cases i <;> first | exact hle _ _ hcos_c hcos_b | exact hle _ _ hsin_c hsin_b

/-- Unified Hölder operator-norm bound for `trigKernelCLM` on `L^p(ℝ)` (`1 ≤ p ≤ ∞`). -/
theorem norm_trigKernelCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) {ω θ₁ θ₂ θ₃ θ₄ : ℝ} :
    ‖trigKernelCLM p α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄‖ ≤
      (|θ₁| + |θ₂| + |θ₃| + |θ₄|) * trigNormScale p α β α₁ β₁ := by
  rw [trigKernelCLM_def]
  have hsep := norm_separableKernelCLM_le measurableSet_Icc
    (memLp_trigKernelLeft p α β ω) (memLp_trigKernelRight p α₁ β₁ ω θ₁ θ₂ θ₃ θ₄)
  refine hsep.trans ((Finset.sum_le_sum (g := fun i ↦
      ![|θ₁|, |θ₂|, |θ₃|, |θ₄|] i * trigNormScale p α β α₁ β₁) fun i _ ↦ ?_).trans_eq ?_)
  · have hL := eLpNorm_trigKernelLeft_le (p := p) (α := α) (β := β) (ω := ω) i
    have hR := eLpNorm_trigKernelRight_le (p := p) (α₁ := α₁) (β₁ := β₁) (ω := ω)
      (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₄ := θ₄) i
    refine (ENNReal.toReal_mono ?_ (mul_le_mul' hL hR)).trans_eq ?_
    · exact ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top)
    · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (sub_nonneg.2 hαβ), ENNReal.toReal_ofReal (sub_nonneg.2 hα₁β₁),
        ENNReal.toReal_ofReal (by fin_cases i <;> exact abs_nonneg _),
        ← abs_of_nonneg (sub_nonneg.2 hαβ), ← abs_of_nonneg (sub_nonneg.2 hα₁β₁)]
      rcases eq_or_ne p 1 with rfl | hp1
      · have hconj : (1 : ℝ≥0∞).conjExponent = ∞ := ENNReal.HolderConjugate.conjExponent_eq
        rw [trigNormScale_one, hconj, ENNReal.toReal_one, ENNReal.toReal_top, inv_one, inv_zero,
          Real.rpow_one, Real.rpow_zero, one_mul]; ring
      · rcases eq_or_ne p ∞ with rfl | hp_top
        · have hconj : (∞ : ℝ≥0∞).conjExponent = 1 := ENNReal.HolderConjugate.conjExponent_eq
          rw [trigNormScale_top, hconj, ENNReal.toReal_top, ENNReal.toReal_one, inv_zero, inv_one,
            Real.rpow_zero, Real.rpow_one, one_mul]; ring
        · have hp₁ : 1 < p := lt_of_le_of_ne Fact.out hp1.symm
          rw [trigNormScale_of_one_lt_of_ne_top (q := p.conjExponent) hp₁ hp_top]; ring
  · simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

/-- Pointwise `L^p(ℝ)` norm bound for `trigKernelCLM` applied to `x : Lp ℝ p volume`. -/
theorem norm_trigKernelCLM_apply_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) {ω θ₁ θ₂ θ₃ θ₄ : ℝ}
    (x : Lp ℝ p (volume : Measure ℝ)) :
    ‖trigKernelCLM p α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ x‖ ≤
      (|θ₁| + |θ₂| + |θ₃| + |θ₄|) * trigNormScale p α β α₁ β₁ * ‖x‖ :=
  (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right (norm_trigKernelCLM_le hαβ hα₁β₁) (norm_nonneg x))

/-- Schur operator-norm bound for `trigKernelCLM` on `L^p(ℝ)` (`1 ≤ p ≤ ∞`). -/
theorem norm_trigKernelCLM_le_schur {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ : ℝ}
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) {ω θ₁ θ₂ θ₃ θ₄ : ℝ} :
    ‖trigKernelCLM p α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄‖ ≤
      max (|β₁ - α₁| * (|θ₁| + |θ₂| + |θ₃| + |θ₄|))
        (|β - α| * (|θ₁| + |θ₂| + |θ₃| + |θ₄|)) := by
  have hS : trigNormScale p α β α₁ β₁ ≤ max |β₁ - α₁| |β - α| := by
    rcases eq_or_ne p 1 with rfl | hp1
    · rw [trigNormScale_one]; exact le_max_right _ _
    · rcases eq_or_ne p ∞ with rfl | hp_top
      · rw [trigNormScale_top]; exact le_max_left _ _
      · have hp₁ : 1 < p := lt_of_le_of_ne Fact.out hp1.symm
        have hp_real : 1 < p.toReal := by
          simpa only [ENNReal.toReal_one] using
            (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp₁
        have hr_pos : 0 < p.toReal⁻¹ := inv_pos.2 (zero_lt_one.trans hp_real)
        have h1r_pos : 0 < 1 - p.toReal⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hp_real)
        rw [trigNormScale_def, ite_eq_right hp1, ite_eq_right hp_top]
        let M : ℝ := max |β₁ - α₁| |β - α|
        have hM_nonneg : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
        have hA : |β - α| ^ p.toReal⁻¹ ≤ M ^ p.toReal⁻¹ :=
          Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) hr_pos.le
        have hB : |β₁ - α₁| ^ (1 - p.toReal⁻¹) ≤ M ^ (1 - p.toReal⁻¹) :=
          Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) h1r_pos.le
        refine (mul_le_mul hA hB (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg hM_nonneg _)).trans_eq ?_
        rcases eq_or_lt_of_le hM_nonneg with hM0 | hMpos
        · rw [← hM0, Real.zero_rpow hr_pos.ne', zero_mul, hM0]
        · rw [← Real.rpow_add hMpos, add_sub_cancel, Real.rpow_one]
  refine (norm_trigKernelCLM_le hαβ hα₁β₁).trans ?_
  rw [mul_comm, ← max_mul_of_nonneg _ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right hS (by positivity)

/-- Operator-norm convergence of `trigKernelCLM` from convergence of its four scalar
coefficients when `α ≤ β` and `α₁ ≤ β₁`. -/
theorem tendsto_trigKernelCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    {θ₁ θ₂ θ₃ θ₄ : ℕ → ℝ} {θ₁₀ θ₂₀ θ₃₀ θ₄₀ : ℝ}
    (h₁ : Tendsto θ₁ atTop (𝓝 θ₁₀)) (h₂ : Tendsto θ₂ atTop (𝓝 θ₂₀))
    (h₃ : Tendsto θ₃ atTop (𝓝 θ₃₀)) (h₄ : Tendsto θ₄ atTop (𝓝 θ₄₀))
    (hαβ : α ≤ β) (hα₁β₁ : α₁ ≤ β₁) :
    Tendsto (fun n ↦ trigKernelCLM p α β α₁ β₁ ω (θ₁ n) (θ₂ n) (θ₃ n) (θ₄ n)) atTop
      (𝓝 (trigKernelCLM p α β α₁ β₁ ω θ₁₀ θ₂₀ θ₃₀ θ₄₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have habs : ∀ {f : ℕ → ℝ} {a : ℝ},
      Tendsto f atTop (𝓝 a) → Tendsto (fun n ↦ |f n - a|) atTop (𝓝 0) :=
    fun h ↦ by simpa only [abs_zero] using (tendsto_sub_nhds_zero_iff.2 h).abs
  have hlim : Tendsto
      (fun n ↦ (|θ₁ n - θ₁₀| + |θ₂ n - θ₂₀| + |θ₃ n - θ₃₀| + |θ₄ n - θ₄₀|) *
        trigNormScale p α β α₁ β₁) atTop (𝓝 0) := by
    simpa only [add_zero, zero_mul] using
      (((habs h₁).add (habs h₂)).add (habs h₃)).add (habs h₄) |>.mul_const
        (trigNormScale p α β α₁ β₁)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  rw [← trigKernelCLM_sub]
  exact norm_trigKernelCLM_le hαβ hα₁β₁

end TrigNormBounds

end Papers.arxiv_2305_09851
