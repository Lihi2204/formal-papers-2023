module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.Defs

import PaperLib.Analysis.PDE.IntervalHeat.Modes
import PaperLib.Analysis.PDE.NeumannEvolution.Parabolic
import PaperLib.Analysis.Sobolev.IntervalEmbedding
import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Difference Energy and Tested Entropy Identities for Uniqueness (`arXiv:2303.12522`)

This module proves the weak-form momentum energy identity and the self-tested entropy identity for
the difference of two `IsWeakSolution1D` solutions sharing initial data `(u₀, v₀, θ₀)`, needed for
the Section 5 uniqueness theorem of Bies and Cieślak (`arXiv:2303.12522`).

## Main declarations

* `Papers.«arxiv-2303.12522».momentum_diff_energy_identity`: integrated kinetic/elastic energy
  identity for `(u₁ - u₂, u_t₁ - u_t₂)`.
* `Papers.«arxiv-2303.12522».entropy_diff_tested_ae`: self-tested entropy identity obtained by
  testing the difference entropy equation against `θ₁(s) - θ₂(s)` via Neumann cosine expansion.

## Source correspondence

* `main.tex`:
  * Section 5, proof of Theorem 5.1 (identities preceding `\eqref{uniin2}` and `\eqref{uniin1}`).

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma isFiniteMeasure_Ioo_uh (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma intervalIntegral_eq_setIntegral_Ioo_uh {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma inner_lp_eq_intervalIntegral_uh {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo_uh hab]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma wkp_iteratedGradient_inner_w1p0_uh {a b : ℝ} (hab : a < b)
    (U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in a..b, Wkp.iteratedGradient 1 U x 1 * (W1p.value v.1 : ℝ → ℝ) x =
      -⟪W1p.gradient v.1, W1p.gradient (Wkp.firstOrder 1 U)⟫_ℝ := by
  let dU : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.derivW1pL a b 2 U
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab dU v.1
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab v.2
  have ht1 : (W1p.intervalTraceL hab v.1).1 = 0 := congrArg Prod.fst htr
  have ht2 : (W1p.intervalTraceL hab v.1).2 = 0 := congrArg Prod.snd htr
  rw [ht1, ht2, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have h1 : ∫ x in a..b, W1p.intervalRepresentativeL hab dU (projIcc a b hab.le x) *
      (W1p.gradient v.1 : ℝ → ℝ) x =
      ⟪W1p.gradient v.1, W1p.gradient (Wkp.firstOrder 1 U)⟫_ℝ := by
    rw [real_inner_comm, inner_lp_eq_intervalIntegral_uh hab.le,
      intervalIntegral_eq_setIntegral_Ioo_uh hab.le,
      intervalIntegral_eq_setIntegral_Ioo_uh hab.le]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab dU] with x hx
    have hv_eq : W1p.value dU = W1p.gradient (Wkp.firstOrder 1 U) := by
      dsimp only [dU]
      rw [Wkp.value_derivW1pL, Wkp.firstOrder_one]
    rw [← hx, hv_eq]
  have h2 : ∫ x in a..b, (W1p.gradient dU : ℝ → ℝ) x *
      W1p.intervalRepresentativeL hab v.1 (projIcc a b hab.le x) =
      ∫ x in a..b, Wkp.iteratedGradient 1 U x 1 * (W1p.value v.1 : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_uh hab.le,
      intervalIntegral_eq_setIntegral_Ioo_uh hab.le]
    refine integral_congr_ae ?_
    filter_upwards [Wkp.gradient_derivW1pL_ae U,
      W1p.value_ae_eq_intervalRepresentativeL hab v.1] with x hgx hvx
    rw [hgx, hvx]
  linarith [hibp, h1, h2]

private lemma momentum_diff_inner_at {a b μ : ℝ} (hab : a < b)
    (u₁ u₂ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (u_t : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (u_tt₁ u_tt₂ : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (θ₁ θ₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hs₁ : ∀ᵐ x ∂volume.restrict (Ioo a b),
      (u_tt₁ : ℝ → ℝ) x - Wkp.iteratedGradient 1 u₁ x 1 = μ * (W1p.gradient θ₁ : ℝ → ℝ) x)
    (hs₂ : ∀ᵐ x ∂volume.restrict (Ioo a b),
      (u_tt₂ : ℝ → ℝ) x - Wkp.iteratedGradient 1 u₂ x 1 = μ * (W1p.gradient θ₂ : ℝ → ℝ) x) :
    ⟪u_tt₁ - u_tt₂, W1p.value u_t.1⟫_ℝ +
      ⟪W1p.gradient u_t.1, W1p.gradient (Wkp.firstOrder 1 (u₁ - u₂))⟫_ℝ =
      μ * ⟪W1p.gradient (θ₁ - θ₂), W1p.value u_t.1⟫_ℝ := by
  let u := u₁ - u₂
  let u_tt := u_tt₁ - u_tt₂
  let θ := θ₁ - θ₂
  have higs : Wkp.iteratedGradient 1 u =
      Wkp.iteratedGradient 1 u₁ - Wkp.iteratedGradient 1 u₂ := by
    dsimp only [u]
    rw [← Wkp.iteratedGradientL_apply, map_sub,
      Wkp.iteratedGradientL_apply, Wkp.iteratedGradientL_apply]
  have hgs : W1p.gradient θ = W1p.gradient θ₁ - W1p.gradient θ₂ := by
    dsimp only [θ]
    rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
  have hdiff_x : ∀ᵐ x ∂volume.restrict (Ioo a b),
      (u_tt : ℝ → ℝ) x - Wkp.iteratedGradient 1 u x 1 = μ * (W1p.gradient θ : ℝ → ℝ) x := by
    filter_upwards [hs₁, hs₂, Lp.coeFn_sub u_tt₁ u_tt₂,
      Lp.coeFn_sub (Wkp.iteratedGradient 1 u₁) (Wkp.iteratedGradient 1 u₂),
      Lp.coeFn_sub (W1p.gradient θ₁) (W1p.gradient θ₂)] with
      x hx₁ hx₂ htt_sub hig_sub hg_sub
    dsimp only [u_tt] at htt_sub ⊢
    rw [htt_sub, Pi.sub_apply, higs, hig_sub, Pi.sub_apply, sub_apply,
      hgs, hg_sub, Pi.sub_apply]
    linarith
  let f2 : Lp ℝ 2 (volume.restrict (Ioo a b)) := W1p.gradient (Wkp.derivW1pL a b 2 u)
  have hf2_ae : (f2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 1 u x 1 :=
    Wkp.gradient_derivW1pL_ae u
  have hi1 : Integrable (fun x ↦ (u_tt : ℝ → ℝ) x * (W1p.value u_t.1 : ℝ → ℝ) x)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp u_tt).integrable_mul (Lp.memLp (W1p.value u_t.1))
  have hi2 : Integrable (fun x ↦ Wkp.iteratedGradient 1 u x 1 * (W1p.value u_t.1 : ℝ → ℝ) x)
      (volume.restrict (Ioo a b)) :=
    ((Lp.memLp f2).integrable_mul (Lp.memLp (W1p.value u_t.1))).congr
      (hf2_ae.mono fun x hx ↦ by dsimp only; rw [Pi.mul_apply, hx])
  have hint_eq : (∫ x in a..b, (u_tt : ℝ → ℝ) x * (W1p.value u_t.1 : ℝ → ℝ) x) -
      (∫ x in a..b, Wkp.iteratedGradient 1 u x 1 * (W1p.value u_t.1 : ℝ → ℝ) x) =
      ∫ x in a..b, μ * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value u_t.1 : ℝ → ℝ) x := by
    simp_rw [intervalIntegral_eq_setIntegral_Ioo_uh hab.le]
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (hdiff_x.mono fun x hx ↦ ?_)
    dsimp only [Pi.sub_apply]
    calc (u_tt : ℝ → ℝ) x * (W1p.value u_t.1 : ℝ → ℝ) x -
          Wkp.iteratedGradient 1 u x 1 * (W1p.value u_t.1 : ℝ → ℝ) x
        = ((u_tt : ℝ → ℝ) x - Wkp.iteratedGradient 1 u x 1) * (W1p.value u_t.1 : ℝ → ℝ) x := by
          ring
      _ = μ * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value u_t.1 : ℝ → ℝ) x := by rw [hx]
  rw [← inner_lp_eq_intervalIntegral_uh hab.le u_tt (W1p.value u_t.1),
    wkp_iteratedGradient_inner_w1p0_uh hab u u_t] at hint_eq
  have hrhs : ∫ x in a..b, μ * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value u_t.1 : ℝ → ℝ) x =
      μ * ⟪W1p.gradient θ, W1p.value u_t.1⟫_ℝ := by
    rw [inner_lp_eq_intervalIntegral_uh hab.le]
    have hmul : (fun x ↦ μ * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value u_t.1 : ℝ → ℝ) x) =
        fun x ↦ μ * ((W1p.gradient θ : ℝ → ℝ) x * (W1p.value u_t.1 : ℝ → ℝ) x) :=
      funext fun _ ↦ by ring
    rw [hmul, intervalIntegral.integral_const_mul]
  linarith [hint_eq, hrhs]

/-- Integrated energy identity for the difference of the weak momentum equations of two
`IsWeakSolution1D` solutions sharing initial data `(u₀, v₀, θ₀)`. -/
theorem momentum_diff_energy_identity {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u₁ u₂ : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {u_t₁ u_t₂ : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u_tt₁ u_tt₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ₁ θ₂ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_t₁ θ_t₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (h₁ : IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u₁ u_t₁ u_tt₁ θ₁ θ_t₁)
    (h₂ : IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u₂ u_t₂ u_tt₂ θ₂ θ_t₂) :
    ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * (‖W1p.value (u_t₁ t - u_t₂ t).1‖ ^ 2 +
        ‖W1p.gradient (Wkp.firstOrder 1 (u₁ t - u₂ t))‖ ^ 2) =
      ∫ s in (0 : ℝ)..t,
        μ * ⟪W1p.gradient (θ₁ s - θ₂ s), W1p.value (u_t₁ s - u_t₂ s).1⟫_ℝ := by
  rcases h₁ with ⟨_, hu₁_lp, hut₁_lp, hutt₁_lp, _, _,
    hu₁_ftc, hut₁_ftc, _, hmom₁, _, _, _, _, _, _, _, _⟩
  rcases h₂ with ⟨_, hu₂_lp, hut₂_lp, hutt₂_lp, _, _,
    hu₂_ftc, hut₂_ftc, _, hmom₂, _, _, _, _, _, _, _, _⟩
  have := isFiniteMeasure_Ioo_uh a b
  have := isFiniteMeasure_Ioo_uh 0 T
  intro t ht
  let u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := fun s ↦ u₁ s - u₂ s
  let u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun s ↦ u_t₁ s - u_t₂ s
  let u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun s ↦ u_tt₁ s - u_tt₂ s
  let subL : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ]
      W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).subtypeL
  have hut₁_sub_mem : MemLp (fun s ↦ (u_t₁ s).1) 2 (volume.restrict (Ioo 0 T)) :=
    subL.comp_memLp' (hut₁_lp.mono_exponent le_top)
  have hut₂_sub_mem : MemLp (fun s ↦ (u_t₂ s).1) 2 (volume.restrict (Ioo 0 T)) :=
    subL.comp_memLp' (hut₂_lp.mono_exponent le_top)
  have hut_mem : MemLp (fun s ↦ (u_t s).1) 2 (volume.restrict (Ioo 0 T)) :=
    subL.comp_memLp' ((hut₁_lp.sub hut₂_lp).mono_exponent le_top)
  have hgrad_ut_mem : MemLp (fun s ↦ W1p.gradient (u_t s).1) 2
      (volume.restrict (Ioo 0 T)) :=
    ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).comp_memLp' hut_mem).ae_eq (.of_forall fun _ ↦ W1p.gradientL_apply _)
  have hutt_mem : MemLp u_tt 2 (volume.restrict (Ioo 0 T)) :=
    (hutt₁_lp.sub hutt₂_lp).mono_exponent le_top
  let foL := Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1
  have hu_ftc : ∀ s ∈ Icc 0 T,
      W1p.gradient (Wkp.firstOrder 1 (u s)) =
        (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) +
          ∫ r in (0 : ℝ)..s, W1p.gradient (u_t r).1 := by
    intro s hs
    have hi1 : IntervalIntegrable (fun r ↦ (u_t₁ r).1) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
        ((hut₁_sub_mem.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2) le_rfl))
    have hi2 : IntervalIntegrable (fun r ↦ (u_t₂ r).1) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
        ((hut₂_sub_mem.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2) le_rfl))
    have hfo : Wkp.firstOrder 1 (u s) = ∫ r in (0 : ℝ)..s, (u_t r).1 := by
      dsimp only [u, u_t]
      rw [← Wkp.firstOrderL_apply, map_sub, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply,
        hu₁_ftc s hs, hu₂_ftc s hs, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hi1 hi2]
      rfl
    have hi_ut : IntervalIntegrable (fun r ↦ (u_t r).1) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
        ((hut_mem.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2) le_rfl))
    have hcomm := (W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).intervalIntegral_comp_comm hi_ut
    rw [zero_add, hfo, ← W1p.gradientL_apply, ← hcomm]
    exact intervalIntegral.integral_congr_ae
      (.of_forall fun r _ ↦ W1p.gradientL_apply _)
  have hut_ftc : ∀ s ∈ Icc 0 T,
      W1p.value (u_t s).1 = (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) +
        ∫ r in (0 : ℝ)..s, u_tt r := by
    intro s hs
    have hi1 : IntervalIntegrable u_tt₁ volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
        (((hutt₁_lp.mono_exponent le_top).integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2) le_rfl))
    have hi2 : IntervalIntegrable u_tt₂ volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
        (((hutt₂_lp.mono_exponent le_top).integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2) le_rfl))
    have hv_sub : W1p.value (u_t s).1 = W1p.value (u_t₁ s).1 - W1p.value (u_t₂ s).1 := by
      dsimp only [u_t]
      rw [AddSubgroupClass.coe_sub, ← W1p.valueL_apply, map_sub,
        W1p.valueL_apply, W1p.valueL_apply]
    rw [zero_add, hv_sub, hut₁_ftc s hs, hut₂_ftc s hs,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
  have hn1 := half_norm_sq_bochner_primitive_eq hT.le 0 hutt_mem ht
  rw [← hut_ftc t ht, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hn1
  have hn2 := half_norm_sq_bochner_primitive_eq hT.le 0 hgrad_ut_mem ht
  rw [← hu_ftc t ht, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hn2
  have h1_eq : ∫ s in (0 : ℝ)..t, ⟪u_tt s, (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) +
      ∫ r in (0 : ℝ)..s, u_tt r⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪u_tt s, W1p.value (u_t s).1⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs
    rw [hut_ftc s ⟨hs.1.le, hs.2.trans ht.2⟩]
  have h2_eq : ∫ s in (0 : ℝ)..t, ⟪W1p.gradient (u_t s).1,
      (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) +
        ∫ r in (0 : ℝ)..s, W1p.gradient (u_t r).1⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪W1p.gradient (u_t s).1, W1p.gradient (Wkp.firstOrder 1 (u s))⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs
    rw [hu_ftc s ⟨hs.1.le, hs.2.trans ht.2⟩]
  rw [h1_eq] at hn1
  rw [h2_eq] at hn2
  have hut_val_mem : MemLp (fun s ↦ W1p.value (u_t s).1) 2 (volume.restrict (Ioo 0 T)) :=
    ((W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).comp_memLp' hut_mem).ae_eq (.of_forall fun _ ↦ W1p.valueL_apply _)
  have hu_grad_mem : MemLp (fun s ↦ W1p.gradient (Wkp.firstOrder 1 (u s))) 2
      (volume.restrict (Ioo 0 T)) := by
    have hu_mem : MemLp u 2 (volume.restrict (Ioo 0 T)) :=
      (hu₁_lp.sub hu₂_lp).mono_exponent le_top
    refine ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).comp foL |>.comp_memLp' hu_mem).ae_eq (.of_forall fun s ↦ ?_)
    change W1p.gradientL (foL (u s)) = W1p.gradient (Wkp.firstOrder 1 (u s))
    rw [Wkp.firstOrderL_apply, W1p.gradientL_apply]
  have hi_a : IntervalIntegrable (fun s ↦ ⟪u_tt s, W1p.value (u_t s).1⟫_ℝ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hutt_mem.integrable_inner hut_val_mem).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hi_b : IntervalIntegrable
      (fun s ↦ ⟪W1p.gradient (u_t s).1, W1p.gradient (Wkp.firstOrder 1 (u s))⟫_ℝ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hgrad_ut_mem.integrable_inner hu_grad_mem).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hmom_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ⟪u_tt s, W1p.value (u_t s).1⟫_ℝ +
        ⟪W1p.gradient (u_t s).1, W1p.gradient (Wkp.firstOrder 1 (u s))⟫_ℝ =
      μ * ⟪W1p.gradient (θ₁ s - θ₂ s), W1p.value (u_t s).1⟫_ℝ := by
    filter_upwards [hmom₁, hmom₂] with s hs₁ hs₂
    exact momentum_diff_inner_at hab (u₁ s) (u₂ s) (u_t s) (u_tt₁ s) (u_tt₂ s)
      (θ₁ s) (θ₂ s) hs₁ hs₂
  have hadd : (1 / 2 : ℝ) * (‖W1p.value (u_t t).1‖ ^ 2 +
      ‖W1p.gradient (Wkp.firstOrder 1 (u t))‖ ^ 2) =
      ∫ s in (0 : ℝ)..t, (⟪u_tt s, W1p.value (u_t s).1⟫_ℝ +
        ⟪W1p.gradient (u_t s).1, W1p.gradient (Wkp.firstOrder 1 (u s))⟫_ℝ) := by
    rw [intervalIntegral.integral_add hi_a hi_b]; linarith [hn1, hn2]
  rw [hadd, intervalIntegral_eq_setIntegral_Ioo_uh ht.1,
    intervalIntegral_eq_setIntegral_Ioo_uh ht.1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hmom_ae)

private lemma integrable_mul_w1p_of_integrable {a b : ℝ} (hab : a < b) {R : ℝ → ℝ}
    (hR_int : Integrable R (volume.restrict (Ioo a b)))
    (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    Integrable (fun x ↦ R x * (W1p.value v : ℝ → ℝ) x) (volume.restrict (Ioo a b)) := by
  refine (hR_int.norm.const_mul (sobolevIntervalConst (b - a) * ‖v‖)).mono'
    (hR_int.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (W1p.value v))) ?_
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab v] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (sobolevIntervalConst (b - a) * ‖v‖),
    hx]
  exact mul_le_mul_of_nonneg_left
    (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab v (projIcc a b hab.le x))
    (abs_nonneg _)

private def entropyDiffJ {a b : ℝ} (hab : a < b) {R : ℝ → ℝ}
    (hR_int : Integrable R (volume.restrict (Ioo a b))) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x in Ioo a b, R x * (W1p.value v : ℝ → ℝ) x
      map_add' := fun v w ↦ by
        have hae : (fun x ↦ R x * (W1p.value (v + w) : ℝ → ℝ) x) =ᵐ[volume.restrict (Ioo a b)]
            fun x ↦ R x * (W1p.value v : ℝ → ℝ) x + R x * (W1p.value w : ℝ → ℝ) x := by
          have hv : W1p.value (v + w) = W1p.value v + W1p.value w := by
            rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
          filter_upwards [hv ▸ Lp.coeFn_add (W1p.value v) (W1p.value w)] with x hx
          rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae,
          integral_add (integrable_mul_w1p_of_integrable hab hR_int v)
            (integrable_mul_w1p_of_integrable hab hR_int w)]
      map_smul' := fun r v ↦ by
        have hae : (fun x ↦ R x * (W1p.value (r • v) : ℝ → ℝ) x) =ᵐ[volume.restrict (Ioo a b)]
            fun x ↦ r * (R x * (W1p.value v : ℝ → ℝ) x) := by
          have hv : W1p.value (r • v) = r • W1p.value v := by
            rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
          filter_upwards [hv ▸ Lp.coeFn_smul r (W1p.value v)] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, MeasureTheory.integral_const_mul, RingHom.id_apply,
          smul_eq_mul] }
    (sobolevIntervalConst (b - a) * ∫ x in Ioo a b, |R x|)
    (fun v ↦ by
      have hbd_int : Integrable (fun x ↦ |R x| * (sobolevIntervalConst (b - a) * ‖v‖))
          (volume.restrict (Ioo a b)) :=
        hR_int.abs.mul_const _
      have h1 : |∫ x in Ioo a b, R x * (W1p.value v : ℝ → ℝ) x| ≤
          ∫ x in Ioo a b, |R x| * (sobolevIntervalConst (b - a) * ‖v‖) := by
        refine abs_integral_le_integral_abs.trans
          (integral_mono_ae (integrable_mul_w1p_of_integrable hab hR_int v).abs hbd_int ?_)
        filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab v] with x hx
        rw [abs_mul, hx]
        exact mul_le_mul_of_nonneg_left
          (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab v (projIcc a b hab.le x))
          (abs_nonneg _)
      rw [MeasureTheory.integral_mul_const] at h1
      exact h1.trans_eq (by ring))

private lemma entropyDiffJ_apply {a b : ℝ} (hab : a < b) {R : ℝ → ℝ}
    (hR_int : Integrable R (volume.restrict (Ioo a b)))
    (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    entropyDiffJ hab hR_int v = ∫ x in Ioo a b, R x * (W1p.value v : ℝ → ℝ) x :=
  rfl

private lemma clm_eq_zero_of_intervalCosineW1p {a b : ℝ} (hab : a < b)
    (Φ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] ℝ)
    (hΦ_k : ∀ k : ℕ, Φ (intervalCosineW1p hab k) = 0)
    (θ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : Φ θ = 0 := by
  let w : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun n ↦
    ∑ k ∈ Finset.range n,
      ((intervalCosineW1pHilbertBasis hab).repr θ k) • intervalCosineW1pHilbertBasis hab k
  have hw_tend : Tendsto w atTop (𝓝 θ) :=
    ((intervalCosineW1pHilbertBasis hab).hasSum_repr θ).tendsto_sum_nat
  have hΦ_basis : ∀ k : ℕ, Φ (intervalCosineW1pHilbertBasis hab k) = 0 := fun k ↦ by
    rw [intervalCosineW1pHilbertBasis_apply, map_smul, hΦ_k k, smul_zero]
  have hΦ_w : ∀ n, Φ (w n) = 0 := fun n ↦ by
    dsimp only [w]
    rw [map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [map_smul, hΦ_basis k, smul_zero]
  exact tendsto_nhds_unique ((Φ.continuous.continuousAt.tendsto.comp hw_tend).congr fun n ↦ hΦ_w n)
    tendsto_const_nhds

private lemma entropy_tested_mode_zero {a b μ : ℝ} (hab : a < b)
    (u_t₁ u_t₂ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ₁ θ₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_t₁ θ_t₂ : Lp ℝ 2 (volume.restrict (Ioo a b)))
    {R : ℝ → ℝ}
    (hR_eq : R = fun x ↦
      (W1p.value θ₁ : ℝ → ℝ) x * (W1p.gradient u_t₁.1 : ℝ → ℝ) x -
        (W1p.value θ₂ : ℝ → ℝ) x * (W1p.gradient u_t₂.1 : ℝ → ℝ) x)
    (hR_int : Integrable R (volume.restrict (Ioo a b)))
    (k : ℕ)
    (hk1 : (∫ x in a..b, (θ_t₁ : ℝ → ℝ) x * intervalCosineMode a b k x) +
        (∫ x in a..b, (W1p.gradient θ₁ : ℝ → ℝ) x * deriv (intervalCosineMode a b k) x) =
      μ * ∫ x in a..b, (W1p.value θ₁ : ℝ → ℝ) x * (W1p.gradient u_t₁.1 : ℝ → ℝ) x *
        intervalCosineMode a b k x)
    (hk2 : (∫ x in a..b, (θ_t₂ : ℝ → ℝ) x * intervalCosineMode a b k x) +
        (∫ x in a..b, (W1p.gradient θ₂ : ℝ → ℝ) x * deriv (intervalCosineMode a b k) x) =
      μ * ∫ x in a..b, (W1p.value θ₂ : ℝ → ℝ) x * (W1p.gradient u_t₂.1 : ℝ → ℝ) x *
        intervalCosineMode a b k x) :
    ⟪θ_t₁ - θ_t₂, W1p.value (intervalCosineW1p hab k)⟫_ℝ +
      ⟪W1p.gradient (θ₁ - θ₂), W1p.gradient (intervalCosineW1p hab k)⟫_ℝ -
      μ * entropyDiffJ hab hR_int (intervalCosineW1p hab k) = 0 := by
  let ek := intervalCosineW1p hab k
  have hgrad_sub : W1p.gradient (θ₁ - θ₂) = W1p.gradient θ₁ - W1p.gradient θ₂ := by
    rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
  have h1_a : ⟪θ_t₁, W1p.value ek⟫_ℝ =
      ∫ x in a..b, (θ_t₁ : ℝ → ℝ) x * intervalCosineMode a b k x := by
    rw [inner_lp_eq_intervalIntegral_uh hab.le, intervalIntegral_eq_setIntegral_Ioo_uh hab.le,
      intervalIntegral_eq_setIntegral_Ioo_uh hab.le]
    exact integral_congr_ae ((value_intervalCosineW1p_ae hab k).mono fun x hx ↦ by
      dsimp only [ek] at hx ⊢; rw [hx])
  have h1_b : ⟪W1p.gradient θ₁, W1p.gradient ek⟫_ℝ =
      ∫ x in a..b, (W1p.gradient θ₁ : ℝ → ℝ) x * deriv (intervalCosineMode a b k) x := by
    rw [inner_lp_eq_intervalIntegral_uh hab.le, intervalIntegral_eq_setIntegral_Ioo_uh hab.le,
      intervalIntegral_eq_setIntegral_Ioo_uh hab.le]
    exact integral_congr_ae ((gradient_intervalCosineW1p_ae hab k).mono fun x hx ↦ by
      dsimp only [ek] at hx ⊢; rw [hx])
  have h2_a : ⟪θ_t₂, W1p.value ek⟫_ℝ =
      ∫ x in a..b, (θ_t₂ : ℝ → ℝ) x * intervalCosineMode a b k x := by
    rw [inner_lp_eq_intervalIntegral_uh hab.le, intervalIntegral_eq_setIntegral_Ioo_uh hab.le,
      intervalIntegral_eq_setIntegral_Ioo_uh hab.le]
    exact integral_congr_ae ((value_intervalCosineW1p_ae hab k).mono fun x hx ↦ by
      dsimp only [ek] at hx ⊢; rw [hx])
  have h2_b : ⟪W1p.gradient θ₂, W1p.gradient ek⟫_ℝ =
      ∫ x in a..b, (W1p.gradient θ₂ : ℝ → ℝ) x * deriv (intervalCosineMode a b k) x := by
    rw [inner_lp_eq_intervalIntegral_uh hab.le, intervalIntegral_eq_setIntegral_Ioo_uh hab.le,
      intervalIntegral_eq_setIntegral_Ioo_uh hab.le]
    exact integral_congr_ae ((gradient_intervalCosineW1p_ae hab k).mono fun x hx ↦ by
      dsimp only [ek] at hx ⊢; rw [hx])
  have hR1 : ∫ x in a..b, (W1p.value θ₁ : ℝ → ℝ) x *
      (W1p.gradient u_t₁.1 : ℝ → ℝ) x * intervalCosineMode a b k x =
      ∫ x in Ioo a b, (W1p.value θ₁ : ℝ → ℝ) x * (W1p.gradient u_t₁.1 : ℝ → ℝ) x *
        (W1p.value ek : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_uh hab.le]
    exact integral_congr_ae ((value_intervalCosineW1p_ae hab k).mono fun x hx ↦ by
      dsimp only [ek] at hx ⊢; rw [hx])
  have hR2 : ∫ x in a..b, (W1p.value θ₂ : ℝ → ℝ) x *
      (W1p.gradient u_t₂.1 : ℝ → ℝ) x * intervalCosineMode a b k x =
      ∫ x in Ioo a b, (W1p.value θ₂ : ℝ → ℝ) x * (W1p.gradient u_t₂.1 : ℝ → ℝ) x *
        (W1p.value ek : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_uh hab.le]
    exact integral_congr_ae ((value_intervalCosineW1p_ae hab k).mono fun x hx ↦ by
      dsimp only [ek] at hx ⊢; rw [hx])
  have hJ_ek : entropyDiffJ hab hR_int ek =
      (∫ x in Ioo a b, (W1p.value θ₁ : ℝ → ℝ) x * (W1p.gradient u_t₁.1 : ℝ → ℝ) x *
        (W1p.value ek : ℝ → ℝ) x) -
      (∫ x in Ioo a b, (W1p.value θ₂ : ℝ → ℝ) x * (W1p.gradient u_t₂.1 : ℝ → ℝ) x *
        (W1p.value ek : ℝ → ℝ) x) := by
    have hi1 : Integrable (fun x ↦ (W1p.value θ₁ : ℝ → ℝ) x *
        (W1p.gradient u_t₁.1 : ℝ → ℝ) x * (W1p.value ek : ℝ → ℝ) x)
        (volume.restrict (Ioo a b)) :=
      integrable_mul_w1p_of_integrable hab
        ((Lp.memLp (W1p.value θ₁)).integrable_mul (Lp.memLp (W1p.gradient u_t₁.1))) ek
    have hi2 : Integrable (fun x ↦ (W1p.value θ₂ : ℝ → ℝ) x *
        (W1p.gradient u_t₂.1 : ℝ → ℝ) x * (W1p.value ek : ℝ → ℝ) x)
        (volume.restrict (Ioo a b)) :=
      integrable_mul_w1p_of_integrable hab
        ((Lp.memLp (W1p.value θ₂)).integrable_mul (Lp.memLp (W1p.gradient u_t₂.1))) ek
    rw [entropyDiffJ_apply, ← integral_sub hi1 hi2]
    exact integral_congr_ae (.of_forall fun x ↦ by rw [hR_eq]; dsimp only; ring)
  change ⟪θ_t₁ - θ_t₂, W1p.value ek⟫_ℝ + ⟪W1p.gradient (θ₁ - θ₂), W1p.gradient ek⟫_ℝ -
    μ * entropyDiffJ hab hR_int ek = 0
  rw [hgrad_sub, inner_sub_left, inner_sub_left, h1_a, h1_b, h2_a, h2_b, hJ_ek, ← hR1, ← hR2]
  linarith

private lemma entropyDiffJ_split {a b : ℝ} (hab : a < b)
    (u_t₁ u_t₂ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ₁ θ₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {R : ℝ → ℝ}
    (hR_eq : R = fun x ↦
      (W1p.value θ₁ : ℝ → ℝ) x * (W1p.gradient u_t₁.1 : ℝ → ℝ) x -
        (W1p.value θ₂ : ℝ → ℝ) x * (W1p.gradient u_t₂.1 : ℝ → ℝ) x)
    (hR_int : Integrable R (volume.restrict (Ioo a b))) :
    entropyDiffJ hab hR_int (θ₁ - θ₂) =
      (∫ x in a..b, (W1p.value (θ₁ - θ₂) : ℝ → ℝ) x ^ 2 * (W1p.gradient u_t₁.1 : ℝ → ℝ) x) +
      (∫ x in a..b, (W1p.value θ₂ : ℝ → ℝ) x * (W1p.value (θ₁ - θ₂) : ℝ → ℝ) x *
        (W1p.gradient (u_t₁ - u_t₂).1 : ℝ → ℝ) x) := by
  let u_t := u_t₁ - u_t₂
  let θ := θ₁ - θ₂
  have := isFiniteMeasure_Ioo_uh a b
  have hθ_val : W1p.value θ = W1p.value θ₁ - W1p.value θ₂ := by
    dsimp only [θ]; rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
  have hut_grad : W1p.gradient u_t.1 = W1p.gradient u_t₁.1 - W1p.gradient u_t₂.1 := by
    dsimp only [u_t]; rw [AddSubgroupClass.coe_sub, ← W1p.gradientL_apply, map_sub,
      W1p.gradientL_apply, W1p.gradientL_apply]
  have hi_t1 : Integrable (fun x ↦
      (W1p.value θ : ℝ → ℝ) x ^ 2 * (W1p.gradient u_t₁.1 : ℝ → ℝ) x)
      (volume.restrict (Ioo a b)) := by
    let Mθ : ℝ := sobolevIntervalConst (b - a) * ‖θ‖
    refine (((Lp.memLp (W1p.gradient u_t₁.1)).integrable one_le_two).norm.const_mul
        (Mθ ^ 2)).mono'
      (((Lp.aestronglyMeasurable (W1p.value θ)).pow 2).mul
        (Lp.aestronglyMeasurable (W1p.gradient u_t₁.1))) ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_eq_abs, hx]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _)
        (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab θ (projIcc a b hab.le x)) 2)
      (abs_nonneg _)
  have hi_t2 : Integrable (fun x ↦
      (W1p.value θ₂ : ℝ → ℝ) x * (W1p.value θ : ℝ → ℝ) x * (W1p.gradient u_t.1 : ℝ → ℝ) x)
      (volume.restrict (Ioo a b)) := by
    let Mθ₂ : ℝ := sobolevIntervalConst (b - a) * ‖θ₂‖
    refine (((Lp.memLp (W1p.value θ)).integrable_mul
        (Lp.memLp (W1p.gradient u_t.1))).norm.const_mul Mθ₂).mono'
      ((((Lp.aestronglyMeasurable (W1p.value θ₂)).mul
        (Lp.aestronglyMeasurable (W1p.value θ))).mul
          (Lp.aestronglyMeasurable (W1p.gradient u_t.1)))) ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab θ₂] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_mul, abs_mul, hx, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab θ₂ (projIcc a b hab.le x))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [entropyDiffJ_apply, intervalIntegral_eq_setIntegral_Ioo_uh hab.le,
    intervalIntegral_eq_setIntegral_Ioo_uh hab.le, ← integral_add hi_t1 hi_t2]
  refine integral_congr_ae ?_
  filter_upwards [hθ_val ▸ Lp.coeFn_sub (W1p.value θ₁) (W1p.value θ₂),
    hut_grad ▸ Lp.coeFn_sub (W1p.gradient u_t₁.1) (W1p.gradient u_t₂.1)] with x hxv hxu
  rw [hR_eq]
  dsimp only [Pi.add_apply, Pi.sub_apply] at hxv hxu ⊢
  have h1 : (W1p.value θ₁ : ℝ → ℝ) x =
      (W1p.value θ : ℝ → ℝ) x + (W1p.value θ₂ : ℝ → ℝ) x := by linarith
  have h2 : (W1p.gradient u_t₁.1 : ℝ → ℝ) x =
      (W1p.gradient u_t.1 : ℝ → ℝ) x + (W1p.gradient u_t₂.1 : ℝ → ℝ) x := by linarith
  rw [h1, h2]; ring

private lemma entropy_tested_at_time {a b μ : ℝ} (hab : a < b)
    (u_t₁ u_t₂ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ₁ θ₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_t₁ θ_t₂ : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hs₁ : ∀ k : ℕ,
      (∫ x in a..b, (θ_t₁ : ℝ → ℝ) x * intervalCosineMode a b k x) +
        (∫ x in a..b, (W1p.gradient θ₁ : ℝ → ℝ) x * deriv (intervalCosineMode a b k) x) =
      μ * ∫ x in a..b, (W1p.value θ₁ : ℝ → ℝ) x * (W1p.gradient u_t₁.1 : ℝ → ℝ) x *
        intervalCosineMode a b k x)
    (hs₂ : ∀ k : ℕ,
      (∫ x in a..b, (θ_t₂ : ℝ → ℝ) x * intervalCosineMode a b k x) +
        (∫ x in a..b, (W1p.gradient θ₂ : ℝ → ℝ) x * deriv (intervalCosineMode a b k) x) =
      μ * ∫ x in a..b, (W1p.value θ₂ : ℝ → ℝ) x * (W1p.gradient u_t₂.1 : ℝ → ℝ) x *
        intervalCosineMode a b k x) :
    ⟪θ_t₁ - θ_t₂, W1p.value (θ₁ - θ₂)⟫_ℝ + ‖W1p.gradient (θ₁ - θ₂)‖ ^ 2 =
      μ * (∫ x in a..b,
        (W1p.value (θ₁ - θ₂) : ℝ → ℝ) x ^ 2 * (W1p.gradient u_t₁.1 : ℝ → ℝ) x) +
      μ * (∫ x in a..b,
        (W1p.value θ₂ : ℝ → ℝ) x * (W1p.value (θ₁ - θ₂) : ℝ → ℝ) x *
          (W1p.gradient (u_t₁ - u_t₂).1 : ℝ → ℝ) x) := by
  have := isFiniteMeasure_Ioo_uh a b
  let R : ℝ → ℝ := fun x ↦
    (W1p.value θ₁ : ℝ → ℝ) x * (W1p.gradient u_t₁.1 : ℝ → ℝ) x -
      (W1p.value θ₂ : ℝ → ℝ) x * (W1p.gradient u_t₂.1 : ℝ → ℝ) x
  have hR_int : Integrable R (volume.restrict (Ioo a b)) :=
    ((Lp.memLp (W1p.value θ₁)).integrable_mul (Lp.memLp (W1p.gradient u_t₁.1))).sub
      ((Lp.memLp (W1p.value θ₂)).integrable_mul (Lp.memLp (W1p.gradient u_t₂.1)))
  let Φ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
    ((innerSL ℝ (θ_t₁ - θ_t₂)).comp W1p.valueL) +
      ((innerSL ℝ (W1p.gradient (θ₁ - θ₂))).comp W1p.gradientL) - μ • entropyDiffJ hab hR_int
  have hΦ_eval : ∀ v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Φ v = ⟪θ_t₁ - θ_t₂, W1p.value v⟫_ℝ + ⟪W1p.gradient (θ₁ - θ₂), W1p.gradient v⟫_ℝ -
        μ * entropyDiffJ hab hR_int v := fun v ↦ by
    dsimp only [Φ]
    rw [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
      W1p.valueL_apply, W1p.gradientL_apply, smul_eq_mul]
  have hΦ_k : ∀ k : ℕ, Φ (intervalCosineW1p hab k) = 0 := fun k ↦ by
    rw [hΦ_eval]
    exact entropy_tested_mode_zero hab u_t₁ u_t₂ θ₁ θ₂ θ_t₁ θ_t₂ rfl hR_int k (hs₁ k) (hs₂ k)
  have hΦ_lim : Φ (θ₁ - θ₂) = 0 := clm_eq_zero_of_intervalCosineW1p hab Φ hΦ_k (θ₁ - θ₂)
  rw [hΦ_eval (θ₁ - θ₂), real_inner_self_eq_norm_sq,
    entropyDiffJ_split hab u_t₁ u_t₂ θ₁ θ₂ rfl hR_int] at hΦ_lim
  linarith [hΦ_lim]

/-- Self-tested entropy identity for the difference of two `IsWeakSolution1D` solutions at almost
every `s ∈ (0, T)`. -/
theorem entropy_diff_tested_ae {a b T μ : ℝ} (hab : a < b)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u₁ u₂ : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {u_t₁ u_t₂ : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u_tt₁ u_tt₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ₁ θ₂ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_t₁ θ_t₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (h₁ : IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u₁ u_t₁ u_tt₁ θ₁ θ_t₁)
    (h₂ : IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u₂ u_t₂ u_tt₂ θ₂ θ_t₂) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ⟪θ_t₁ s - θ_t₂ s, W1p.value (θ₁ s - θ₂ s)⟫_ℝ + ‖W1p.gradient (θ₁ s - θ₂ s)‖ ^ 2 =
        μ * (∫ x in a..b,
          (W1p.value (θ₁ s - θ₂ s) : ℝ → ℝ) x ^ 2 * (W1p.gradient (u_t₁ s).1 : ℝ → ℝ) x) +
        μ * (∫ x in a..b,
          (W1p.value (θ₂ s) : ℝ → ℝ) x * (W1p.value (θ₁ s - θ₂ s) : ℝ → ℝ) x *
            (W1p.gradient (u_t₁ s - u_t₂ s).1 : ℝ → ℝ) x) := by
  rcases h₁ with ⟨_, _, _, _, _, _, _, _, _, _, hent₁, _, _, _, _, _, _, _⟩
  rcases h₂ with ⟨_, _, _, _, _, _, _, _, _, _, hent₂, _, _, _, _, _, _, _⟩
  have hk₁ : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ k : ℕ,
      (∫ x in a..b, (θ_t₁ s : ℝ → ℝ) x * intervalCosineMode a b k x) +
        (∫ x in a..b, (W1p.gradient (θ₁ s) : ℝ → ℝ) x * deriv (intervalCosineMode a b k) x) =
      μ * ∫ x in a..b,
        (W1p.value (θ₁ s) : ℝ → ℝ) x * (W1p.gradient (u_t₁ s).1 : ℝ → ℝ) x *
          intervalCosineMode a b k x :=
    ae_all_iff.mpr fun k ↦ hent₁ (intervalCosineMode a b k) (contDiff_intervalCosineMode a b k)
  have hk₂ : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ k : ℕ,
      (∫ x in a..b, (θ_t₂ s : ℝ → ℝ) x * intervalCosineMode a b k x) +
        (∫ x in a..b, (W1p.gradient (θ₂ s) : ℝ → ℝ) x * deriv (intervalCosineMode a b k) x) =
      μ * ∫ x in a..b,
        (W1p.value (θ₂ s) : ℝ → ℝ) x * (W1p.gradient (u_t₂ s).1 : ℝ → ℝ) x *
          intervalCosineMode a b k x :=
    ae_all_iff.mpr fun k ↦ hent₂ (intervalCosineMode a b k) (contDiff_intervalCosineMode a b k)
  filter_upwards [hk₁, hk₂] with s hs₁ hs₂
  exact entropy_tested_at_time hab (u_t₁ s) (u_t₂ s) (θ₁ s) (θ₂ s) (θ_t₁ s) (θ_t₂ s) hs₁ hs₂

end Papers.arxiv_2303_12522
