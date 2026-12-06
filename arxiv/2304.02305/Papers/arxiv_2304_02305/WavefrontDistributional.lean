module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "The role of convection in the existence of wavefronts for biased movements",
   arXiv:2304.02305, https://arxiv.org/abs/2304.02305. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02305.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2304_02305.ModelBasic
import Papers.arxiv_2304_02305.ModelConcave

/-!
# Distributional Characterization of Wavefront Profiles

Defines the literal distributional formulation `IsDistributionalWavefront` of decreasing wavefront
profiles for `(D(φ) φ')' + (c - f'(φ)) φ' + g(φ) = 0` from `BCM5-arxiv-april2023.tex`
(lines 172--176) over standard smooth compactly supported test functions `ψ ∈ C_c^∞(ℝ)`
(`ContDiff ℝ (⊤ : ℕ∞) ψ` with `HasCompactSupport ψ`), and proves full equivalences
`isDistributionalWavefront_iff_isWavefront`, `isWavefront_iff_distributional`, and
`isDistributionalWavefront_iff_c1` with `IsWavefront` and the `C_c^1(ℝ)` test-function formulation
under `IsForwardBackwardBistable`.

## Main declarations

- `IsDistributionalWavefront`: regular monotone distributional wavefront profile definition over
  `C_c^∞(ℝ)` test functions.
- `IsWavefront.isDistributionalWavefront`: forward implication via `IsWavefront.distributional_ode`.
- `IsDistributionalWavefront.isWavefront`: converse implication via smooth mollification (`C_c^∞`
  test functions constructed from `ContDiffBump`) and sign analysis of `D` across its interior zeros
  `α` and `β`.
- `isDistributionalWavefront_iff_isWavefront`, `isWavefront_iff_distributional`: full equivalences
  between `IsDistributionalWavefront D f g c φ` and `IsWavefront f D g c φ` under
  `IsForwardBackwardBistable α γ β f D g`.
- `isDistributionalWavefront_iff_c1`: equivalence between the `C_c^∞(ℝ)` definition
  `IsDistributionalWavefront` and the corresponding `C_c^1(ℝ)` test-function formulation.
- `exists_wavefront_distributional_witness`: concrete non-degenerate joint witness on `modelF`,
  `modelD`, `modelG`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_02305

open ContinuousLinearMap Filter intervalIntegral MeasureTheory Metric Set Topology
open scoped Convolution

/-! ## Section 1: Distributional Wavefront Definition and Forward Implication -/

/-- Distributional wavefront profile `φ : ℝ → ℝ` with wave speed `c` for
`(D(φ) φ')' + (c - f'(φ)) φ' + g(φ) = 0`: `φ` is continuous, antitone, takes values in
`[0, 1]`, satisfies `φ(-∞) = 1` and `φ(+∞) = 0`, is `C²` on every open interval where `D(φ)`
does not vanish, and solves the reaction-diffusion-convection ODE against all smooth compactly
supported test functions `ψ ∈ C_c^∞(ℝ)` (`ContDiff ℝ (⊤ : ℕ∞) ψ`, `HasCompactSupport ψ`). -/
@[nolint defsWithUnderscore]
def IsDistributionalWavefront (D f g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧
  Antitone φ ∧
  (∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1) ∧
  Tendsto φ atBot (𝓝 1) ∧
  Tendsto φ atTop (𝓝 0) ∧
  (∀ ⦃a b : ℝ⦄, a < b → (∀ ξ ∈ Ioo a b, D (φ ξ) ≠ 0) → ContDiffOn ℝ 2 φ (Ioo a b)) ∧
  (∀ ⦃ψ : ℝ → ℝ⦄, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∫ ξ, (-(D (φ ξ) * deriv φ ξ) - c * φ ξ + f (φ ξ)) * deriv ψ ξ + g (φ ξ) * ψ ξ = 0)

/-- Definitional unfolding of `IsDistributionalWavefront`. -/
lemma isDistributionalWavefront_def {D f g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsDistributionalWavefront D f g c φ =
      (Continuous φ ∧
        Antitone φ ∧
        (∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1) ∧
        Tendsto φ atBot (𝓝 1) ∧
        Tendsto φ atTop (𝓝 0) ∧
        (∀ ⦃a b : ℝ⦄, a < b → (∀ ξ ∈ Ioo a b, D (φ ξ) ≠ 0) → ContDiffOn ℝ 2 φ (Ioo a b)) ∧
        (∀ ⦃ψ : ℝ → ℝ⦄, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          ∫ ξ, (-(D (φ ξ) * deriv φ ξ) - c * φ ξ + f (φ ξ)) * deriv ψ ξ +
            g (φ ξ) * ψ ξ = 0)) := by
  rfl

@[simp, grind =]
lemma isDistributionalWavefront_iff {D f g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsDistributionalWavefront D f g c φ ↔
      Continuous φ ∧
      Antitone φ ∧
      (∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1) ∧
      Tendsto φ atBot (𝓝 1) ∧
      Tendsto φ atTop (𝓝 0) ∧
      (∀ ⦃a b : ℝ⦄, a < b → (∀ ξ ∈ Ioo a b, D (φ ξ) ≠ 0) → ContDiffOn ℝ 2 φ (Ioo a b)) ∧
      (∀ ⦃ψ : ℝ → ℝ⦄, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        ∫ ξ, (-(D (φ ξ) * deriv φ ξ) - c * φ ξ + f (φ ξ)) * deriv ψ ξ +
          g (φ ξ) * ψ ξ = 0) :=
  Iff.rfl

/-- Every wavefront solution in the sense of `IsWavefront` is a distributional wavefront
profile whenever `g` is continuous on `[0, 1]`. -/
theorem IsWavefront.isDistributionalWavefront
    {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsWavefront f D g c φ) (hg : ContinuousOn g (Icc 0 1)) :
    IsDistributionalWavefront D f g c φ := by
  rcases isWavefront_iff.mp hφ with ⟨hcont, hanti, hrange, hbot, htop, hreg, _, _⟩
  refine ⟨hcont, hanti, hrange, hbot, htop, ?_, fun ψ hψ hsupp ↦ ?_⟩
  · intro a b _ hD ξ hξ
    exact (hreg ξ (hD ξ hξ)).contDiffWithinAt
  · exact hφ.distributional_ode hg (hψ.of_le (mod_cast le_top)) hsupp

/-! ## Section 2: Private Helpers for Local Integrability and Mollification -/

private lemma locallyIntegrable_of_intervalIntegrable {F : ℝ → ℝ}
    (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b) :
    LocallyIntegrable F volume := by
  intro x
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
    (hF (x - 1) (x + 1))).mono_set Ioo_subset_Ioc_self

private lemma locallyIntegrable_flux {D φ : ℝ → ℝ}
    (hcont : Continuous φ) (hanti : Antitone φ) (hrange : ∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1)
    (hD : ContinuousOn D (Icc 0 1)) :
    LocallyIntegrable (fun ξ ↦ D (φ ξ) * deriv φ ξ) volume := by
  refine locallyIntegrable_of_intervalIntegrable fun a b ↦ ?_
  have hneg : (fun ξ ↦ - deriv (-φ) ξ) = deriv φ := by
    funext ξ
    simp
  have hd_int : IntervalIntegrable (deriv φ) volume a b := by
    rw [← hneg]
    exact (hanti.neg.monotoneOn _).intervalIntegrable_deriv.neg
  have hD_cont : Continuous (fun ξ ↦ D (φ ξ)) := hD.comp_continuous hcont hrange
  exact hd_int.continuousOn_mul hD_cont.continuousOn

private lemma compactSupport_vanish_outside_ball {ψ : ℝ → ℝ}
    (hsupp : HasCompactSupport ψ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, R < |x| → ψ x = 0 ∧ deriv ψ x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right R₀ 0
  have hR : tsupport ψ ⊆ closedBall (0 : ℝ) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  refine ⟨R, hR0, fun x hx ↦ ?_⟩
  have hzero : ∀ y : ℝ, R < |y| → ψ y = 0 := by
    intro y hy
    by_contra hne
    have hle : |y| ≤ R := by
      have := hR (subset_tsupport ψ hne)
      rwa [mem_closedBall, dist_zero_right] at this
    linarith
  have hev : ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact hzero y hy
  exact ⟨hzero x hx, by simpa using hev.deriv_eq⟩

private lemma integral_eq_intervalIntegral_of_vanish {F : ℝ → ℝ} {A B : ℝ}
    (hAB : A ≤ B) (hzero : ∀ x : ℝ, x ∉ Ioc A B → F x = 0) :
    ∫ x, F x = ∫ x in A..B, F x := by
  rw [intervalIntegral.integral_of_le hAB, ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1
  funext x
  by_cases hx : x ∈ Ioc A B
  · simp [hx]
  · simp [hx, hzero x hx]

private lemma integrable_mul_of_locallyIntegrable_of_vanish {W g : ℝ → ℝ} {A B : ℝ}
    (hW : LocallyIntegrable W volume) (hg_cont : Continuous g)
    (hg_zero : ∀ x : ℝ, x ∉ Icc A B → g x = 0) :
    Integrable (fun x ↦ W x * g x) volume := by
  have hsupp : Function.support (fun x ↦ W x * g x) ⊆ Icc A B := by
    intro x hx
    by_contra hx'
    exact hx (by simp [hg_zero x hx'])
  refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
  exact (hW.integrableOn_isCompact isCompact_Icc).mul_continuousOn
    hg_cont.continuousOn isCompact_Icc

private lemma integral_mul_deriv_eq_zero_of_distributional
    {D f g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hanti : Antitone φ) (hrange : ∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1)
    (hD : ContinuousOn D (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1))
    (hdist : ∀ ⦃ψ : ℝ → ℝ⦄, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ ξ, (-(D (φ ξ) * deriv φ ξ) - c * φ ξ + f (φ ξ)) * deriv ψ ξ + g (φ ξ) * ψ ξ = 0) :
    LocallyIntegrable
      (fun ξ ↦ D (φ ξ) * deriv φ ξ + c * φ ξ - f (φ ξ) + ∫ t in (0 : ℝ)..ξ, g (φ t)) volume ∧
    (∀ ⦃ψ : ℝ → ℝ⦄, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ ξ, (D (φ ξ) * deriv φ ξ + c * φ ξ - f (φ ξ) + ∫ t in (0 : ℝ)..ξ, g (φ t)) *
        deriv ψ ξ = 0) := by
  have hfc : Continuous (fun ξ ↦ f (φ ξ)) := hf.comp_continuous hcont hrange
  have hgc : Continuous (fun ξ ↦ g (φ ξ)) := hg.comp_continuous hcont hrange
  let G : ℝ → ℝ := fun ξ ↦ ∫ t in (0 : ℝ)..ξ, g (φ t)
  have hG_deriv : ∀ ξ : ℝ, HasDerivAt G (g (φ ξ)) ξ :=
    fun ξ ↦ (hgc.integral_hasStrictDerivAt 0 ξ).hasDerivAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun ξ ↦ (hG_deriv ξ).continuousAt
  let W : ℝ → ℝ := fun ξ ↦ D (φ ξ) * deriv φ ξ + c * φ ξ - f (φ ξ) + G ξ
  have hW_loc : LocallyIntegrable W volume := by
    have h1 := locallyIntegrable_flux hcont hanti hrange hD
    have h2 : LocallyIntegrable (fun ξ ↦ c * φ ξ) volume :=
      (continuous_const.mul hcont).locallyIntegrable
    have h3 : LocallyIntegrable (fun ξ ↦ f (φ ξ)) volume := hfc.locallyIntegrable
    have h4 : LocallyIntegrable G volume := hG_cont.locallyIntegrable
    exact ((h1.add h2).sub h3).add h4
  refine ⟨hW_loc, fun ψ hψ hsupp ↦ ?_⟩
  obtain ⟨R, hR0, hvanish⟩ := compactSupport_vanish_outside_ball hsupp
  set A : ℝ := -(R + 1)
  set B : ℝ := R + 1
  have hAB : A ≤ B := by linarith
  have h_out : ∀ x : ℝ, x ∉ Ioo A B → ψ x = 0 ∧ deriv ψ x = 0 := by
    intro x hx
    refine hvanish x ?_
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
      by_contra hle
      exact hx ⟨by linarith, by linarith⟩
    · rw [abs_of_neg hx0]
      by_contra hle
      exact hx ⟨by linarith, by linarith⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (mod_cast le_top)
  have hψc : Continuous ψ := hψ1.continuous
  have hψ'c : Continuous (deriv ψ) := hψ1.continuous_deriv le_rfl
  let P₁ : ℝ → ℝ := fun ξ ↦ G ξ * deriv ψ ξ + g (φ ξ) * ψ ξ
  let P₂ : ℝ → ℝ := fun ξ ↦ W ξ * deriv ψ ξ
  have hP₁_zero : ∀ x : ℝ, x ∉ Ioc A B → P₁ x = 0 := by
    intro x hx
    have hx' : x ∉ Ioo A B := fun h ↦ hx ⟨h.1, h.2.le⟩
    simp [P₁, (h_out x hx').1, (h_out x hx').2]
  have hP₁_supp : HasCompactSupport P₁ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := A) (b := B))
      fun x hx ↦ ?_
    by_contra hx'
    exact hx (hP₁_zero x fun h ↦ hx' ⟨h.1.le, h.2⟩)
  have hP₁_cont : Continuous P₁ := (hG_cont.mul hψ'c).add (hgc.mul hψc)
  have hP₁_int : Integrable P₁ volume := hP₁_cont.integrable_of_hasCompactSupport hP₁_supp
  have hP₂_int : Integrable P₂ volume :=
    integrable_mul_of_locallyIntegrable_of_vanish hW_loc hψ'c
      (fun x hx ↦ (h_out x fun h ↦ hx ⟨h.1.le, h.2.le⟩).2)
  have hP₁_eq_zero : ∫ ξ, P₁ ξ = 0 := by
    rw [integral_eq_intervalIntegral_of_vanish hAB hP₁_zero]
    have hψ_deriv : ∀ ξ ∈ uIcc A B, HasDerivAt ψ (deriv ψ ξ) ξ :=
      fun ξ _ ↦ (hψ1.differentiable one_ne_zero ξ).hasDerivAt
    have hibp : ∫ ξ in A..B, G ξ * deriv ψ ξ =
        G B * ψ B - G A * ψ A - ∫ ξ in A..B, g (φ ξ) * ψ ξ :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun ξ _ ↦ hG_deriv ξ) hψ_deriv
        (hgc.intervalIntegrable A B) (hψ'c.intervalIntegrable A B)
    have hψA : ψ A = 0 := (h_out A (fun h ↦ lt_irrefl A h.1)).1
    have hψB : ψ B = 0 := (h_out B (fun h ↦ lt_irrefl B h.2)).1
    dsimp only [P₁]
    rw [intervalIntegral.integral_add (f := fun ξ ↦ G ξ * deriv ψ ξ)
      (g := fun ξ ↦ g (φ ξ) * ψ ξ) ((hG_cont.mul hψ'c).intervalIntegrable A B)
      ((hgc.mul hψc).intervalIntegrable A B), hibp, hψA, hψB]
    ring
  have hdiff_eq : (fun ξ ↦ P₁ ξ - P₂ ξ) =
      fun ξ ↦ (-(D (φ ξ) * deriv φ ξ) - c * φ ξ + f (φ ξ)) * deriv ψ ξ + g (φ ξ) * ψ ξ := by
    funext ξ
    dsimp only [P₁, P₂, W]
    ring
  have hsub := integral_sub hP₁_int hP₂_int
  have h0 : ∫ ξ, (P₁ ξ - P₂ ξ) = 0 := by
    rw [hdiff_eq]
    exact hdist hψ hsupp
  linarith

private lemma convolution_const_of_integral_mul_deriv_eq_zero
    {W : ℝ → ℝ} (hW_loc : LocallyIntegrable W volume)
    (hW_dist : ∀ ⦃ψ : ℝ → ℝ⦄, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ ξ, W ξ * deriv ψ ξ = 0)
    (b : ContDiffBump (0 : ℝ)) (x y : ℝ) :
    ((b.normed volume ⋆[lsmul ℝ ℝ, volume] W : ℝ → ℝ) x) =
      ((b.normed volume ⋆[lsmul ℝ ℝ, volume] W : ℝ → ℝ) y) := by
  let ρ : ℝ → ℝ := b.normed volume
  have hρ_contDiff : ContDiff ℝ (⊤ : ℕ∞) ρ := b.contDiff_normed
  have hρ_cont : Continuous ρ := b.continuous_normed
  have hρ_out : ∀ w : ℝ, b.rOut < |w| → ρ w = 0 := by
    intro w hw
    apply image_eq_zero_of_notMem_tsupport
    rw [b.tsupport_normed_eq, mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    linarith
  set R : ℝ := max |x| |y| + b.rOut + 1
  set A : ℝ := -R
  set B : ℝ := R
  have hAB : A ≤ B := by
    have h0 : 0 ≤ max |x| |y| := le_trans (abs_nonneg x) (le_max_left _ _)
    linarith [b.rOut_pos]
  have hρ_vanish : ∀ z : ℝ, |z| ≤ max |x| |y| → ∀ s : ℝ, s ∉ Ioo A B → ρ (z - s) = 0 := by
    intro z hz s hs
    apply hρ_out
    rcases not_and_or.mp hs with h1 | h2
    · have hsA : s ≤ A := le_of_not_gt h1
      have hpos : 0 < z - s := by
        have := (abs_le.mp hz).1
        linarith [b.rOut_pos]
      rw [abs_of_pos hpos]
      have := (abs_le.mp hz).1
      linarith
    · have hBs : B ≤ s := le_of_not_gt h2
      have hneg : z - s < 0 := by
        have := (abs_le.mp hz).2
        linarith [b.rOut_pos]
      rw [abs_of_neg hneg]
      have := (abs_le.mp hz).2
      linarith
  have hρx_cont : Continuous (fun s ↦ ρ (x - s)) :=
    hρ_cont.comp (continuous_const.sub continuous_id)
  have hρy_cont : Continuous (fun s ↦ ρ (y - s)) :=
    hρ_cont.comp (continuous_const.sub continuous_id)
  have hdiff_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ ρ (x - s) - ρ (y - s)) :=
    (hρ_contDiff.comp (contDiff_const.sub contDiff_id)).sub
      (hρ_contDiff.comp (contDiff_const.sub contDiff_id))
  have hdiff_cont : Continuous (fun s ↦ ρ (x - s) - ρ (y - s)) := hρx_cont.sub hρy_cont
  let ψ : ℝ → ℝ := fun u ↦ ∫ s in A..u, (ρ (x - s) - ρ (y - s))
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (ρ (x - u) - ρ (y - u)) u :=
    fun u ↦ (hdiff_cont.integral_hasStrictDerivAt A u).hasDerivAt
  have hderiv_eq : deriv ψ = fun u ↦ ρ (x - u) - ρ (y - u) :=
    funext fun u ↦ (hψ_deriv u).deriv
  have hψ_Cinfty : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun u ↦ (hψ_deriv u).differentiableAt, by rw [hderiv_eq]; exact hdiff_contDiff⟩
  have hψ_AB : ∫ s in A..B, (ρ (x - s) - ρ (y - s)) = 0 := by
    rw [intervalIntegral.integral_sub (hρx_cont.intervalIntegrable A B)
      (hρy_cont.intervalIntegrable A B)]
    have hx_eq : ∫ s in A..B, ρ (x - s) = ∫ t, ρ t := by
      rw [← integral_eq_intervalIntegral_of_vanish hAB
        (fun s hs ↦ hρ_vanish x (le_max_left _ _) s (fun h ↦ hs ⟨h.1, h.2.le⟩))]
      exact integral_sub_left_eq_self ρ volume x
    have hy_eq : ∫ s in A..B, ρ (y - s) = ∫ t, ρ t := by
      rw [← integral_eq_intervalIntegral_of_vanish hAB
        (fun s hs ↦ hρ_vanish y (le_max_right _ _) s (fun h ↦ hs ⟨h.1, h.2.le⟩))]
      exact integral_sub_left_eq_self ρ volume y
    linarith
  have hψ_supp : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := A) (b := B))
      fun u hu ↦ ?_
    by_contra hu'
    apply hu
    rcases not_and_or.mp hu' with h1 | h2
    · have huA : u < A := lt_of_not_ge h1
      dsimp only [ψ]
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_ge huA.le] at hs
      have hs_out : s ∉ Ioo A B := fun h ↦ hs.2.not_gt h.1
      rw [hρ_vanish x (le_max_left _ _) s hs_out, hρ_vanish y (le_max_right _ _) s hs_out,
        sub_self]
    · have hBu : B < u := lt_of_not_ge h2
      dsimp only [ψ]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hdiff_cont.intervalIntegrable A B)
        (hdiff_cont.intervalIntegrable B u), hψ_AB, zero_add,
        intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le hBu.le] at hs
      have hs_out : s ∉ Ioo A B := fun h ↦ hs.1.not_gt h.2
      rw [hρ_vanish x (le_max_left _ _) s hs_out, hρ_vanish y (le_max_right _ _) s hs_out,
        sub_self]
  have hint_x : Integrable (fun u ↦ W u * ρ (x - u)) volume :=
    integrable_mul_of_locallyIntegrable_of_vanish hW_loc hρx_cont
      (fun u hu ↦ hρ_vanish x (le_max_left _ _) u (fun h ↦ hu ⟨h.1.le, h.2.le⟩))
  have hint_y : Integrable (fun u ↦ W u * ρ (y - u)) volume :=
    integrable_mul_of_locallyIntegrable_of_vanish hW_loc hρy_cont
      (fun u hu ↦ hρ_vanish y (le_max_right _ _) u (fun h ↦ hu ⟨h.1.le, h.2.le⟩))
  have hmul_eq : (fun u ↦ W u * deriv ψ u) = fun u ↦ W u * ρ (x - u) - W u * ρ (y - u) := by
    funext u
    rw [hderiv_eq]
    ring
  have hW_xy : ∫ u, W u * ρ (x - u) = ∫ u, W u * ρ (y - u) := by
    have h0 := hW_dist hψ_Cinfty hψ_supp
    rw [hmul_eq, integral_sub hint_x hint_y] at h0
    linarith
  have hconv_eq : ∀ z : ℝ,
      ((b.normed volume ⋆[lsmul ℝ ℝ, volume] W : ℝ → ℝ) z) = ∫ u, W u * ρ (z - u) := by
    intro z
    rw [convolution_def]
    simp only [lsmul_apply, smul_eq_mul, ρ]
    have hsub : ∫ t, b.normed volume t * W (z - t) =
        ∫ u, b.normed volume (z - u) * W u := by
      simpa only [sub_sub_cancel] using
        integral_sub_left_eq_self (fun u ↦ b.normed volume (z - u) * W u) volume z
    rw [hsub]
    congr 1
    funext u
    ring
  rw [hconv_eq x, hconv_eq y, hW_xy]

private lemma eq_of_continuousAt_of_integral_mul_deriv_eq_zero
    {W : ℝ → ℝ} (hW_loc : LocallyIntegrable W volume)
    (hW_dist : ∀ ⦃ψ : ℝ → ℝ⦄, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ ξ, W ξ * deriv ψ ξ = 0)
    {x y : ℝ} (hx : ContinuousAt W x) (hy : ContinuousAt W y) :
    W x = W y := by
  let b : ℕ → ContDiffBump (0 : ℝ) := fun n ↦
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact div_lt_div_of_pos_left one_pos hn (by linarith) }
  have hb_tendsto : Tendsto (fun n ↦ (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_lim :
      Tendsto (fun n ↦ ((b n).normed volume ⋆[lsmul ℝ ℝ, volume] W : ℝ → ℝ) x) atTop (𝓝 (W x)) :=
    ContDiffBump.convolution_tendsto_right hb_tendsto
      (Eventually.of_forall fun _ ↦ hW_loc.aestronglyMeasurable)
      (hx.tendsto.comp tendsto_snd) tendsto_const_nhds
  have hy_lim :
      Tendsto (fun n ↦ ((b n).normed volume ⋆[lsmul ℝ ℝ, volume] W : ℝ → ℝ) y) atTop (𝓝 (W y)) :=
    ContDiffBump.convolution_tendsto_right hb_tendsto
      (Eventually.of_forall fun _ ↦ hW_loc.aestronglyMeasurable)
      (hy.tendsto.comp tendsto_snd) tendsto_const_nhds
  have heq : (fun n ↦ ((b n).normed volume ⋆[lsmul ℝ ℝ, volume] W : ℝ → ℝ) x) =
      fun n ↦ ((b n).normed volume ⋆[lsmul ℝ ℝ, volume] W : ℝ → ℝ) y :=
    funext fun n ↦ convolution_const_of_integral_mul_deriv_eq_zero hW_loc hW_dist (b n) x y
  rw [heq] at hx_lim
  exact tendsto_nhds_unique hx_lim hy_lim

/-! ## Section 3: Sign Analysis at Degenerate Zeros and Converse Theorem -/

private lemma eq_alpha_or_beta_of_D_eq_zero {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) {u : ℝ} (hu : u ∈ Icc 0 1) (hDu : D u = 0) :
    u = α ∨ u = β := by
  rcases isForwardBackwardBistable_iff.mp hfb with
    ⟨h0α, hαγ, hγβ, hβ1, _, _, hDpos1, hDneg, hDpos2, _⟩
  rcases lt_trichotomy u α with hlt | rfl | hgt
  · exact False.elim ((hDpos1 u ⟨hu.1, hlt⟩).ne' hDu)
  · exact Or.inl rfl
  · rcases lt_trichotomy u β with hlt2 | rfl | hgt2
    · exact False.elim ((hDneg u ⟨hgt, hlt2⟩).ne hDu)
    · exact Or.inr rfl
    · exact False.elim ((hDpos2 u ⟨hgt2, hu.2⟩).ne' hDu)

private lemma exists_D_ne_zero_point {α γ β : ℝ} {f D g : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hanti : Antitone φ)
    (hbot : Tendsto φ atBot (𝓝 1)) (htop : Tendsto φ atTop (𝓝 0)) :
    ∃ x₀ : ℝ, D (φ x₀) ≠ 0 := by
  rcases isForwardBackwardBistable_iff.mp hfb with
    ⟨h0α, hαγ, hγβ, hβ1, _, _, hDpos1, _⟩
  have hα1 : α < 1 := hαγ.trans (hγβ.trans hβ1)
  set u₀ : ℝ := α / 2
  have hu₀_pos : 0 < u₀ := half_pos h0α
  have hu₀_lt_α : u₀ < α := half_lt_self h0α
  have hu₀_lt_1 : u₀ < 1 := hu₀_lt_α.trans hα1
  obtain ⟨M, hM⟩ := eventually_atBot.mp (hbot (Ioi_mem_nhds hu₀_lt_1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htop (Iio_mem_nhds hu₀_pos))
  have hφM : u₀ < φ M := hM M le_rfl
  have hφN : φ N < u₀ := hN N le_rfl
  have hMN : M ≤ N := by
    by_contra! hNM
    have := hanti hNM.le
    linarith
  obtain ⟨x₀, _, hx₀⟩ :=
    intermediate_value_Icc' hMN hcont.continuousOn ⟨hφN.le, hφM.le⟩
  refine ⟨x₀, ?_⟩
  rw [hx₀]
  exact (hDpos1 u₀ ⟨hu₀_pos.le, hu₀_lt_α⟩).ne'

private lemma levelSet_eq_Icc {φ : ℝ → ℝ} {u₀ : ℝ}
    (hcont : Continuous φ) (hanti : Antitone φ)
    (hbot : Tendsto φ atBot (𝓝 1)) (htop : Tendsto φ atTop (𝓝 0))
    (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ ξ₁ ξ₂ : ℝ, ξ₁ ≤ ξ₂ ∧
      (∀ ξ : ℝ, ξ < ξ₁ → u₀ < φ ξ) ∧
      (∀ ξ : ℝ, ξ₂ < ξ → φ ξ < u₀) ∧
      {ξ : ℝ | φ ξ = u₀} = Icc ξ₁ ξ₂ := by
  let Sgt : Set ℝ := {ξ | u₀ < φ ξ}
  let Slt : Set ℝ := {ξ | φ ξ < u₀}
  have hgt_ne : Sgt.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atBot.mp (hbot (Ioi_mem_nhds hu₀.2))
    exact ⟨M, hM M le_rfl⟩
  have hlt_ne : Slt.Nonempty := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htop (Iio_mem_nhds hu₀.1))
    exact ⟨N, hN N le_rfl⟩
  have hgt_lt_hlt : ∀ x ∈ Sgt, ∀ y ∈ Slt, x < y := by
    intro x hx y hy
    by_contra! hyx
    have := hanti hyx
    linarith [show u₀ < φ x from hx, show φ y < u₀ from hy]
  obtain ⟨y₀, hy₀⟩ := hlt_ne
  obtain ⟨x₀, hx₀⟩ := hgt_ne
  have hgt_bdd : BddAbove Sgt := ⟨y₀, fun x hx ↦ (hgt_lt_hlt x hx y₀ hy₀).le⟩
  have hlt_bdd : BddBelow Slt := ⟨x₀, fun y hy ↦ (hgt_lt_hlt x₀ hx₀ y hy).le⟩
  set ξ₁ : ℝ := sSup Sgt
  set ξ₂ : ℝ := sInf Slt
  have hξ12 : ξ₁ ≤ ξ₂ := le_csInf ⟨y₀, hy₀⟩ fun y hy ↦ csSup_le ⟨x₀, hx₀⟩ fun x hx ↦
    (hgt_lt_hlt x hx y hy).le
  have hlt1 : ∀ ξ : ℝ, ξ < ξ₁ → u₀ < φ ξ := by
    intro ξ hξ
    obtain ⟨x, hx, hξx⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hξ
    exact lt_of_lt_of_le hx (hanti hξx.le)
  have hgt2 : ∀ ξ : ℝ, ξ₂ < ξ → φ ξ < u₀ := by
    intro ξ hξ
    obtain ⟨y, hy, hyξ⟩ := exists_lt_of_csInf_lt ⟨y₀, hy₀⟩ hξ
    exact lt_of_le_of_lt (hanti hyξ.le) hy
  have hopen_gt : IsOpen Sgt := isOpen_Ioi.preimage hcont
  have hopen_lt : IsOpen Slt := isOpen_Iio.preimage hcont
  have hφ1 : φ ξ₁ = u₀ := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_gt ξ₁ hlt
      have hmem : ξ₁ + δ / 2 ∈ Sgt := hball (by
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith)
      linarith [le_csSup hgt_bdd hmem]
    · by_contra! hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_lt ξ₁ hgt
      have hmem : ξ₁ - δ / 2 ∈ Slt := hball (by
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith)
      have h1 := hlt1 (ξ₁ - δ / 2) (by linarith)
      linarith [show φ (ξ₁ - δ / 2) < u₀ from hmem]
  have hφ2 : φ ξ₂ = u₀ := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_gt ξ₂ hlt
      have hmem : ξ₂ + δ / 2 ∈ Sgt := hball (by
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith)
      have h2 := hgt2 (ξ₂ + δ / 2) (by linarith)
      linarith [show u₀ < φ (ξ₂ + δ / 2) from hmem]
    · by_contra! hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_lt ξ₂ hgt
      have hmem : ξ₂ - δ / 2 ∈ Slt := hball (by
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith)
      linarith [csInf_le hlt_bdd hmem]
  refine ⟨ξ₁, ξ₂, hξ12, hlt1, hgt2, ?_⟩
  ext ξ
  simp only [mem_ofPred_eq, mem_Icc]
  refine ⟨fun hξ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · by_contra! hlt
    linarith [hlt1 ξ hlt]
  · by_contra! hgt
    linarith [hgt2 ξ hgt]
  · exact le_antisymm (hφ1 ▸ hanti h1) (hφ2 ▸ hanti h2)

private lemma nonneg_at_of_continuousAt_left {H : ℝ → ℝ} {ξ₀ δ : ℝ}
    (hH : ContinuousAt H ξ₀) (hδ : 0 < δ)
    (hnonneg : ∀ ξ ∈ Ioo (ξ₀ - δ) ξ₀, 0 ≤ H ξ) :
    0 ≤ H ξ₀ := by
  by_contra! hlt
  obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp hH (-H ξ₀) (neg_pos.mpr hlt)
  set m : ℝ := min δ δ'
  have hm : 0 < m := lt_min hδ hδ'
  have hm1 : m ≤ δ := min_le_left δ δ'
  have hm2 : m ≤ δ' := min_le_right δ δ'
  set ξ : ℝ := ξ₀ - m / 2
  have h1 : ξ ∈ Ioo (ξ₀ - δ) ξ₀ := ⟨by dsimp [ξ]; linarith, by dsimp [ξ]; linarith⟩
  have h2 : dist ξ ξ₀ < δ' := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> (dsimp [ξ]; linarith)
  have h3 := abs_lt.mp (Real.dist_eq (H ξ) (H ξ₀) ▸ hball h2)
  linarith [hnonneg ξ h1]

private lemma nonpos_at_of_continuousAt_left {H : ℝ → ℝ} {ξ₀ δ : ℝ}
    (hH : ContinuousAt H ξ₀) (hδ : 0 < δ)
    (hnonpos : ∀ ξ ∈ Ioo (ξ₀ - δ) ξ₀, H ξ ≤ 0) :
    H ξ₀ ≤ 0 := by
  have h := nonneg_at_of_continuousAt_left hH.neg hδ (fun ξ hξ ↦ neg_nonneg.mpr (hnonpos ξ hξ))
  exact neg_nonneg.mp h

private lemma nonneg_at_of_continuousAt_right {H : ℝ → ℝ} {ξ₀ δ : ℝ}
    (hH : ContinuousAt H ξ₀) (hδ : 0 < δ)
    (hnonneg : ∀ ξ ∈ Ioo ξ₀ (ξ₀ + δ), 0 ≤ H ξ) :
    0 ≤ H ξ₀ := by
  by_contra! hlt
  obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp hH (-H ξ₀) (neg_pos.mpr hlt)
  set m : ℝ := min δ δ'
  have hm : 0 < m := lt_min hδ hδ'
  have hm1 : m ≤ δ := min_le_left δ δ'
  have hm2 : m ≤ δ' := min_le_right δ δ'
  set ξ : ℝ := ξ₀ + m / 2
  have h1 : ξ ∈ Ioo ξ₀ (ξ₀ + δ) := ⟨by dsimp [ξ]; linarith, by dsimp [ξ]; linarith⟩
  have h2 : dist ξ ξ₀ < δ' := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> (dsimp [ξ]; linarith)
  have h3 := abs_lt.mp (Real.dist_eq (H ξ) (H ξ₀) ▸ hball h2)
  linarith [hnonneg ξ h1]

private lemma nonpos_at_of_continuousAt_right {H : ℝ → ℝ} {ξ₀ δ : ℝ}
    (hH : ContinuousAt H ξ₀) (hδ : 0 < δ)
    (hnonpos : ∀ ξ ∈ Ioo ξ₀ (ξ₀ + δ), H ξ ≤ 0) :
    H ξ₀ ≤ 0 := by
  have h := nonneg_at_of_continuousAt_right hH.neg hδ (fun ξ hξ ↦ neg_nonneg.mpr (hnonpos ξ hξ))
  exact neg_nonneg.mp h

private lemma contDiffAt_and_continuousAt_W_of_D_ne_zero
    {D f g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hrange : ∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1)
    (hD : ContinuousOn D (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1))
    (hreg : ∀ ⦃a b : ℝ⦄, a < b → (∀ ξ ∈ Ioo a b, D (φ ξ) ≠ 0) → ContDiffOn ℝ 2 φ (Ioo a b))
    {x : ℝ} (hDx : D (φ x) ≠ 0) :
    ContDiffAt ℝ 2 φ x ∧
      ContinuousAt
        (fun ξ ↦ D (φ ξ) * deriv φ ξ + c * φ ξ - f (φ ξ) + ∫ t in (0 : ℝ)..ξ, g (φ t)) x := by
  have hDφ : Continuous (fun ξ ↦ D (φ ξ)) := hD.comp_continuous hcont hrange
  have hopen : IsOpen {ξ : ℝ | D (φ ξ) ≠ 0} := isOpen_ne.preimage hDφ
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hDx
  have hD_on : ∀ ξ ∈ Ioo (x - δ) (x + δ), D (φ ξ) ≠ 0 := by
    intro ξ hξ
    apply hball
    rw [Real.ball_eq_Ioo]
    exact hξ
  have hC2 : ContDiffOn ℝ 2 φ (Ioo (x - δ) (x + δ)) := hreg (by linarith) hD_on
  have hnhds : Ioo (x - δ) (x + δ) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  refine ⟨hC2.contDiffAt hnhds, ?_⟩
  have hderiv_cont : ContinuousAt (deriv φ) x :=
    (hC2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).continuousAt hnhds
  have hfc : Continuous (fun ξ ↦ f (φ ξ)) := hf.comp_continuous hcont hrange
  have hgc : Continuous (fun ξ ↦ g (φ ξ)) := hg.comp_continuous hcont hrange
  have hGc : Continuous (fun ξ ↦ ∫ t in (0 : ℝ)..ξ, g (φ t)) :=
    continuous_iff_continuousAt.mpr fun ξ ↦
      (hgc.integral_hasStrictDerivAt 0 ξ).hasDerivAt.continuousAt
  exact (((hDφ.continuousAt.mul hderiv_cont).add
    (continuous_const.mul hcont).continuousAt).sub hfc.continuousAt).add hGc.continuousAt

private lemma W_eq_of_D_eq_zero
    {α γ β : ℝ} {f D g : ℝ → ℝ} {c C₀ : ℝ} {φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hcont : Continuous φ) (hanti : Antitone φ) (hrange : ∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1)
    (hbot : Tendsto φ atBot (𝓝 1)) (htop : Tendsto φ atTop (𝓝 0))
    (hW_cont : ∀ ξ : ℝ,
      ContinuousAt
        (fun t ↦ D (φ t) * deriv φ t + c * φ t - f (φ t) + ∫ s in (0 : ℝ)..t, g (φ s)) ξ →
      D (φ ξ) * deriv φ ξ + c * φ ξ - f (φ ξ) + ∫ s in (0 : ℝ)..ξ, g (φ s) = C₀)
    (hW_Dne : ∀ ξ : ℝ, D (φ ξ) ≠ 0 →
      D (φ ξ) * deriv φ ξ + c * φ ξ - f (φ ξ) + ∫ s in (0 : ℝ)..ξ, g (φ s) = C₀)
    {ξ₀ : ℝ} (hD0 : D (φ ξ₀) = 0) :
    D (φ ξ₀) * deriv φ ξ₀ + c * φ ξ₀ - f (φ ξ₀) + ∫ s in (0 : ℝ)..ξ₀, g (φ s) = C₀ := by
  have hfb' := isForwardBackwardBistable_iff.mp hfb
  rcases hfb' with ⟨h0α, hαγ, hγβ, hβ1, hf, hD, hDpos1, hDneg, hDpos2, hg, _⟩
  have hfc : Continuous (fun ξ ↦ f (φ ξ)) := hf.continuousOn.comp_continuous hcont hrange
  have hgc : Continuous (fun ξ ↦ g (φ ξ)) := hg.continuousOn.comp_continuous hcont hrange
  have hGc : Continuous (fun ξ ↦ ∫ s in (0 : ℝ)..ξ, g (φ s)) :=
    continuous_iff_continuousAt.mpr fun ξ ↦
      (hgc.integral_hasStrictDerivAt 0 ξ).hasDerivAt.continuousAt
  set u₀ : ℝ := φ ξ₀
  have hu₀_ab : u₀ = α ∨ u₀ = β := eq_alpha_or_beta_of_D_eq_zero hfb (hrange ξ₀) hD0
  have hu₀_ioo : u₀ ∈ Ioo (0 : ℝ) 1 := by
    rcases hu₀_ab with hα | hβ
    · rw [hα]; exact ⟨h0α, hαγ.trans (hγβ.trans hβ1)⟩
    · rw [hβ]; exact ⟨h0α.trans (hαγ.trans hγβ), hβ1⟩
  obtain ⟨ξ₁, ξ₂, hξ12, hlt1, hgt2, hlevel⟩ :=
    levelSet_eq_Icc hcont hanti hbot htop hu₀_ioo
  have hξ₀_mem : ξ₀ ∈ Icc ξ₁ ξ₂ := by
    rw [← hlevel]
    rfl
  rcases lt_or_eq_of_le hξ12 with hlt12 | rfl
  · let Wflat : ℝ → ℝ := fun ξ ↦ c * u₀ - f u₀ + ∫ s in (0 : ℝ)..ξ, g (φ s)
    have hWflat_cont : Continuous Wflat :=
      (continuous_const.sub continuous_const).add hGc
    have hWflat_eq_Icc : ∀ ξ ∈ Icc ξ₁ ξ₂,
        D (φ ξ) * deriv φ ξ + c * φ ξ - f (φ ξ) + ∫ s in (0 : ℝ)..ξ, g (φ s) = Wflat ξ := by
      intro ξ hξ
      have hφξ : φ ξ = u₀ := hlevel.symm.subset hξ
      rw [hφξ, show D u₀ = 0 from hD0]
      simp [Wflat]
    have hWflat_C0 : ∀ ξ ∈ Ioo ξ₁ ξ₂, Wflat ξ = C₀ := by
      intro ξ hξ
      rw [← hWflat_eq_Icc ξ (Ioo_subset_Icc_self hξ)]
      apply hW_cont ξ
      have hnhds : Ioo ξ₁ ξ₂ ∈ 𝓝 ξ := Ioo_mem_nhds hξ.1 hξ.2
      have hev : φ =ᶠ[𝓝 ξ] fun _ ↦ u₀ := by
        filter_upwards [hnhds] with y hy
        exact hlevel.symm.subset (Ioo_subset_Icc_self hy)
      have hderiv_cont : ContinuousAt (deriv φ) ξ := by
        have hev_deriv : deriv φ =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [eventually_eventuallyEq_nhds.mpr hev] with y hy
          simpa using hy.deriv_eq
        exact (continuous_const (y := (0 : ℝ))).continuousAt.congr hev_deriv.symm
      have hDφ : Continuous (fun t ↦ D (φ t)) := hD.continuousOn.comp_continuous hcont hrange
      exact (((hDφ.continuousAt.mul hderiv_cont).add
        (continuous_const.mul hcont).continuousAt).sub hfc.continuousAt).add hGc.continuousAt
    rw [hWflat_eq_Icc ξ₀ hξ₀_mem]
    by_contra! hne
    have hpos : 0 < |Wflat ξ₀ - C₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hWflat_cont.continuousAt
      (|Wflat ξ₀ - C₀| / 2) (half_pos hpos)
    have hclos : ξ₀ ∈ closure (Ioo ξ₁ ξ₂) := by
      rw [closure_Ioo hlt12.ne]
      exact hξ₀_mem
    obtain ⟨ξ, hξ_ioo, hdist⟩ := Metric.mem_closure_iff.mp hclos δ hδ
    have h1 := Real.dist_eq (Wflat ξ) (Wflat ξ₀) ▸ hball (dist_comm ξ₀ ξ ▸ hdist)
    rw [hWflat_C0 ξ hξ_ioo, abs_sub_comm] at h1
    linarith
  · have hξ₀_eq : ξ₀ = ξ₁ := le_antisymm hξ₀_mem.2 hξ₀_mem.1
    rw [hξ₀_eq]
    have hD_ξ₁ : D (φ ξ₁) = 0 := by
      rw [← hξ₀_eq]
      exact hD0
    let H : ℝ → ℝ := fun ξ ↦ C₀ - c * φ ξ + f (φ ξ) - ∫ s in (0 : ℝ)..ξ, g (φ s)
    have hH_cont : Continuous H :=
      ((continuous_const.sub (continuous_const.mul hcont)).add hfc).sub hGc
    have hH_eq : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → H ξ = D (φ ξ) * deriv φ ξ := by
      intro ξ hDne
      have hW := hW_Dne ξ hDne
      dsimp only [H]
      linarith
    have hH_zero_iff :
        D (φ ξ₁) * deriv φ ξ₁ + c * φ ξ₁ - f (φ ξ₁) + ∫ s in (0 : ℝ)..ξ₁, g (φ s) = C₀ ↔
          H ξ₁ = 0 := by
      rw [hD_ξ₁, zero_mul, zero_add]
      dsimp only [H]
      constructor <;> intro h <;> linarith
    have hu₀_eq : φ ξ₁ = u₀ := by
      rw [← hξ₀_eq]
    rw [← hu₀_eq, hH_zero_iff]
    rcases hu₀_ab with hα | hβ
    · have hφ1_α : φ ξ₁ = α := hu₀_eq.trans hα
      have hnonneg : 0 ≤ H ξ₁ := by
        obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
          (β - α) (sub_pos.mpr (hαγ.trans hγβ))
        refine nonneg_at_of_continuousAt_left hH_cont.continuousAt hδ₁ fun ξ hξ ↦ ?_
        have hlt_α : α < φ ξ := hα ▸ hlt1 ξ hξ.2
        have hlt_β : φ ξ < β := by
          have hd : dist ξ ξ₁ < δ₁ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hξ.1, hξ.2]
          have h1 := abs_lt.mp (Real.dist_eq (φ ξ) (φ ξ₁) ▸ hball₁ hd)
          linarith
        have hD_neg : D (φ ξ) < 0 := hDneg (φ ξ) ⟨hlt_α, hlt_β⟩
        rw [hH_eq ξ hD_neg.ne]
        exact mul_nonneg_of_nonpos_of_nonpos hD_neg.le (hanti.deriv_nonpos)
      have hnonpos : H ξ₁ ≤ 0 := by
        obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont.continuousAt α h0α
        refine nonpos_at_of_continuousAt_right hH_cont.continuousAt hδ₂ fun ξ hξ ↦ ?_
        have hlt_α : φ ξ < α := hα ▸ hgt2 ξ hξ.1
        have hpos_φ : 0 < φ ξ := by
          have hd : dist ξ ξ₁ < δ₂ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hξ.1, hξ.2]
          have h1 := abs_lt.mp (Real.dist_eq (φ ξ) (φ ξ₁) ▸ hball₂ hd)
          linarith
        have hD_pos : 0 < D (φ ξ) := hDpos1 (φ ξ) ⟨hpos_φ.le, hlt_α⟩
        rw [hH_eq ξ hD_pos.ne']
        exact mul_nonpos_of_nonneg_of_nonpos hD_pos.le (hanti.deriv_nonpos)
      exact le_antisymm hnonpos hnonneg
    · have hφ1_β : φ ξ₁ = β := hu₀_eq.trans hβ
      have hnonpos : H ξ₁ ≤ 0 := by
        obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
          (1 - β) (sub_pos.mpr hβ1)
        refine nonpos_at_of_continuousAt_left hH_cont.continuousAt hδ₁ fun ξ hξ ↦ ?_
        have hgt_β : β < φ ξ := hβ ▸ hlt1 ξ hξ.2
        have hlt_1 : φ ξ < 1 := by
          have hd : dist ξ ξ₁ < δ₁ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hξ.1, hξ.2]
          have h1 := abs_lt.mp (Real.dist_eq (φ ξ) (φ ξ₁) ▸ hball₁ hd)
          linarith
        have hD_pos : 0 < D (φ ξ) := hDpos2 (φ ξ) ⟨hgt_β, hlt_1.le⟩
        rw [hH_eq ξ hD_pos.ne']
        exact mul_nonpos_of_nonneg_of_nonpos hD_pos.le (hanti.deriv_nonpos)
      have hnonneg : 0 ≤ H ξ₁ := by
        obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
          (β - α) (sub_pos.mpr (hαγ.trans hγβ))
        refine nonneg_at_of_continuousAt_right hH_cont.continuousAt hδ₂ fun ξ hξ ↦ ?_
        have hlt_β : φ ξ < β := hβ ▸ hgt2 ξ hξ.1
        have hgt_α : α < φ ξ := by
          have hd : dist ξ ξ₁ < δ₂ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hξ.1, hξ.2]
          have h1 := abs_lt.mp (Real.dist_eq (φ ξ) (φ ξ₁) ▸ hball₂ hd)
          linarith
        have hD_neg : D (φ ξ) < 0 := hDneg (φ ξ) ⟨hgt_α, hlt_β⟩
        rw [hH_eq ξ hD_neg.ne]
        exact mul_nonneg_of_nonpos_of_nonpos hD_neg.le (hanti.deriv_nonpos)
      exact le_antisymm hnonpos hnonneg

/-- Every distributional wavefront profile under `IsForwardBackwardBistable` is a wavefront
solution in the sense of `IsWavefront`. -/
theorem IsDistributionalWavefront.isWavefront
    {α γ β : ℝ} {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsDistributionalWavefront D f g c φ)
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    IsWavefront f D g c φ := by
  rcases isDistributionalWavefront_iff.mp hφ with
    ⟨hcont, hanti, hrange, hbot, htop, hreg, hdist⟩
  have hfc : ContinuousOn f (Icc 0 1) := hfb.continuousOn_f
  have hDc : ContinuousOn D (Icc 0 1) := hfb.continuousOn_D
  have hgc : ContinuousOn g (Icc 0 1) := hfb.continuousOn_g
  obtain ⟨hW_loc, hW_dist⟩ :=
    integral_mul_deriv_eq_zero_of_distributional hcont hanti hrange hDc hfc hgc hdist
  obtain ⟨x_ref, hDx_ref⟩ := exists_D_ne_zero_point hfb hcont hanti hbot htop
  have hx_ref_cont :
      ContinuousAt
        (fun ξ ↦ D (φ ξ) * deriv φ ξ + c * φ ξ - f (φ ξ) + ∫ t in (0 : ℝ)..ξ, g (φ t)) x_ref :=
    (contDiffAt_and_continuousAt_W_of_D_ne_zero hcont hrange hDc hfc hgc hreg hDx_ref).2
  set C₀ : ℝ :=
    D (φ x_ref) * deriv φ x_ref + c * φ x_ref - f (φ x_ref) + ∫ t in (0 : ℝ)..x_ref, g (φ t)
  have hW_cont : ∀ ξ : ℝ,
      ContinuousAt
        (fun t ↦ D (φ t) * deriv φ t + c * φ t - f (φ t) + ∫ s in (0 : ℝ)..t, g (φ s)) ξ →
      D (φ ξ) * deriv φ ξ + c * φ ξ - f (φ ξ) + ∫ s in (0 : ℝ)..ξ, g (φ s) = C₀ :=
    fun ξ hξ ↦ eq_of_continuousAt_of_integral_mul_deriv_eq_zero hW_loc hW_dist hξ hx_ref_cont
  have hW_Dne : ∀ ξ : ℝ, D (φ ξ) ≠ 0 →
      D (φ ξ) * deriv φ ξ + c * φ ξ - f (φ ξ) + ∫ s in (0 : ℝ)..ξ, g (φ s) = C₀ :=
    fun ξ hDne ↦ hW_cont ξ
      (contDiffAt_and_continuousAt_W_of_D_ne_zero hcont hrange hDc hfc hgc hreg hDne).2
  have hW_all : ∀ ξ : ℝ,
      D (φ ξ) * deriv φ ξ + c * φ ξ - f (φ ξ) + ∫ s in (0 : ℝ)..ξ, g (φ s) = C₀ := by
    intro ξ
    by_cases hDne : D (φ ξ) = 0
    · exact W_eq_of_D_eq_zero hfb hcont hanti hrange hbot htop hW_cont hW_Dne hDne
    · exact hW_Dne ξ hDne
  have hcont_fφ : Continuous (fun ξ ↦ f (φ ξ)) := hfc.comp_continuous hcont hrange
  have hcont_gφ : Continuous (fun ξ ↦ g (φ ξ)) := hgc.comp_continuous hcont hrange
  have hcont_G : Continuous (fun ξ ↦ ∫ s in (0 : ℝ)..ξ, g (φ s)) :=
    continuous_iff_continuousAt.mpr fun ξ ↦
      (hcont_gφ.integral_hasStrictDerivAt 0 ξ).hasDerivAt.continuousAt
  have hflux_eq : (fun ξ ↦ D (φ ξ) * deriv φ ξ) =
      fun ξ ↦ C₀ - c * φ ξ + f (φ ξ) - ∫ s in (0 : ℝ)..ξ, g (φ s) := by
    funext ξ
    linarith [hW_all ξ]
  have hflux_cont : Continuous (fun ξ ↦ D (φ ξ) * deriv φ ξ) := by
    rw [hflux_eq]
    exact ((continuous_const.sub (continuous_const.mul hcont)).add hcont_fφ).sub hcont_G
  refine isWavefront_iff.mpr ⟨hcont, hanti, hrange, hbot, htop, ?_, hflux_cont, fun a b ↦ ?_⟩
  · intro ξ hDne
    exact (contDiffAt_and_continuousAt_W_of_D_ne_zero
      (c := c) hcont hrange hDc hfc hgc hreg hDne).1
  · have ha := hW_all a
    have hb := hW_all b
    have hint_sub :
        (∫ s in (0 : ℝ)..b, g (φ s)) - ∫ s in (0 : ℝ)..a, g (φ s) = ∫ s in a..b, g (φ s) :=
      intervalIntegral.integral_interval_sub_left (μ := volume)
        (hcont_gφ.intervalIntegrable 0 b) (hcont_gφ.intervalIntegrable 0 a)
    linarith

/-! ## Section 4: Equivalence and Concrete Non-Degenerate Witness -/

/-- Under `IsForwardBackwardBistable`, a profile `φ : ℝ → ℝ` with wave speed `c` is a wavefront
in the sense of `IsWavefront` if and only if it satisfies `IsDistributionalWavefront`. -/
theorem isWavefront_iff_distributional
    {α γ β : ℝ} {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    IsWavefront f D g c φ ↔ IsDistributionalWavefront D f g c φ :=
  ⟨fun hφ ↦ hφ.isDistributionalWavefront hfb.continuousOn_g, fun hφ ↦ hφ.isWavefront hfb⟩

/-- Under `IsForwardBackwardBistable`, `IsDistributionalWavefront` (defined over `C_c^∞(ℝ)` test
functions) is equivalent to `IsWavefront`. -/
theorem isDistributionalWavefront_iff_isWavefront
    {α γ β : ℝ} {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    IsDistributionalWavefront D f g c φ ↔ IsWavefront f D g c φ :=
  (isWavefront_iff_distributional hfb).symm

/-- Under `IsForwardBackwardBistable`, the `C_c^∞(ℝ)` distributional wavefront characterization
`IsDistributionalWavefront` is equivalent to testing against all `C_c^1(ℝ)` functions. -/
theorem isDistributionalWavefront_iff_c1
    {α γ β : ℝ} {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g) :
    IsDistributionalWavefront D f g c φ ↔
      Continuous φ ∧
      Antitone φ ∧
      (∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1) ∧
      Tendsto φ atBot (𝓝 1) ∧
      Tendsto φ atTop (𝓝 0) ∧
      (∀ ⦃a b : ℝ⦄, a < b → (∀ ξ ∈ Ioo a b, D (φ ξ) ≠ 0) → ContDiffOn ℝ 2 φ (Ioo a b)) ∧
      (∀ ⦃ψ : ℝ → ℝ⦄, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        ∫ ξ, (-(D (φ ξ) * deriv φ ξ) - c * φ ξ + f (φ ξ)) * deriv ψ ξ +
          g (φ ξ) * ψ ξ = 0) := by
  constructor
  · intro hφ
    have hw : IsWavefront f D g c φ := hφ.isWavefront hfb
    rcases isDistributionalWavefront_iff.mp hφ with
      ⟨hcont, hanti, hrange, hbot, htop, hreg, _⟩
    exact ⟨hcont, hanti, hrange, hbot, htop, hreg,
      fun ψ hψ hsupp ↦ hw.distributional_ode hfb.continuousOn_g hψ hsupp⟩
  · rintro ⟨hcont, hanti, hrange, hbot, htop, hreg, hdist⟩
    exact isDistributionalWavefront_iff.mpr
      ⟨hcont, hanti, hrange, hbot, htop, hreg,
        fun ψ hψ hsupp ↦ hdist (hψ.of_le (mod_cast le_top)) hsupp⟩

/-- Non-degenerate joint witness showing that `IsForwardBackwardBistable`, `IsWavefront`, and
`IsDistributionalWavefront` are jointly satisfiable on concrete biological model coefficients. -/
theorem exists_wavefront_distributional_witness :
    ∃ (α γ β c : ℝ) (φ : ℝ → ℝ),
      IsForwardBackwardBistable α γ β
        (modelF 20 (-100) 5 1) (modelD 5 1) (modelG 0 1 2 0) ∧
      IsWavefront (modelF 20 (-100) 5 1) (modelD 5 1) (modelG 0 1 2 0) c φ ∧
      IsDistributionalWavefront (modelD 5 1) (modelF 20 (-100) 5 1) (modelG 0 1 2 0) c φ := by
  have hrt : Real.sqrt (((5 : ℝ) / 1 - 4) / (5 / 1 - 1)) = 1 / 2 := by
    rw [show (((5 : ℝ) / 1 - 4) / (5 / 1 - 1)) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have htri : (modelRi 2 0, (1 : ℝ)) ∈ triangleTg (-100) 1 (modelRatioD 5 1) := by
    rw [mem_triangleTg_def, modelRi_def, modelRatioD_def, hrt]
    norm_num
  have hsd0 : 0 ≤ modelS 20 (-100) * modelRatioD 5 1 := by
    rw [modelS_def, modelRatioD_def]; norm_num
  have hsd1 : modelS 20 (-100) * modelRatioD 5 1 ≤ 3 / 2 := by
    rw [modelS_def, modelRatioD_def]; norm_num
  obtain ⟨hadm, hne⟩ :=
    rem_specific1 (by norm_num) (by norm_num) (by norm_num) rfl hsd0 hsd1 htri
  obtain ⟨c, hc⟩ := hne
  obtain ⟨φ, hφ⟩ := mem_admissibleSpeeds.mp hc
  have hfb := hadm.isForwardBackwardBistable
  exact ⟨modelAlpha 5 1, modelGamma (modelRi 2 0) 1, modelBeta 5 1, c, φ,
    hfb, hφ, (isWavefront_iff_distributional hfb).mp hφ⟩

end Papers.arxiv_2304_02305

end
