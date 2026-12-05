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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_02305.AlgebraicLemmas

/-! # Basic Properties of the Biased-Movement Model

Foundational parameter characterizations, drift and movement-velocity regimes, and upper estimates
for the reaction-diffusion integral mean difference quotients in the two-group biased-movement
model.

## Main declarations

- `modelD_satisfies_D_iff`, `modelD_zeros_eq`: characterization of the forward-backward-forward
  diffusivity condition `(D)` and uniqueness of its interior zeros `α`, `β`.
- `modelG_satisfies_g_iff`, `modelG_zero_eq`: characterization of the bistable reaction condition
  `(g)` and uniqueness of the Allee threshold `γ`.
- `modelGamma_mem_Ioo_iff`, `modelGamma_mem_Ioo_iff_mu`: parameter equivalences for `γ ∈ (α, β)`
  in terms of `λ_g / r_i` and `μ = r_i / λ_g`.
- `isForwardBackwardBistable_model`, `IsModelAdmissible.isForwardBackwardBistable`: verification
  of the general forward-backward-forward bistable framework for the biological model.
- `deriv_modelF_zero`, `deriv_modelF_one`, `modelVelocity`, `modelF_eq_mul_modelVelocity`,
  `modelVelocity_one`, `modelVelocity_case1`, `modelVelocity_case2`, `modelVelocity_case3`:
  endpoint drift formulas and qualitative regimes of the movement velocity `v(u)`.
- `model_sSup_sqrt_intMeanDiffQuot_alpha_le`, `model_sSup_sqrt_intMeanDiffQuot_beta_le`,
  `lemma_stimaDx`: upper bounds for `2 sup √Δ(D g, α)`, `2 sup √Δ(D g, β)`, and their sum.
- `lemma_stimaDx_literal_counterexample`: admissible parameter counterexample showing that the
  prefactor `√(D_g / λ_g)` in the printed statement of `\label{l:stimaDx}` fails in general.

## Source correspondence

Formalizes Section 2.2 and the opening of Section 4 of `BCM5-arxiv-april2023.tex`
(`arXiv:2304.02305`):
- Lemma `\ref{l:la}` and `\eqref{e:restr1-3-mu}`: `modelD_satisfies_D_iff`, `modelD_zeros_eq`,
  `modelG_satisfies_g_iff`, `modelG_zero_eq`, `modelGamma_mem_Ioo_iff`,
  `modelGamma_mem_Ioo_iff_mu`, `isForwardBackwardBistable_model`,
  `IsModelAdmissible.isForwardBackwardBistable`.
- Section 4 remarks on endpoint drift and movement velocity `v(u)`: `deriv_modelF_zero`,
  `deriv_modelF_one`, `modelVelocity`, `modelF_eq_mul_modelVelocity`, `modelVelocity_one`,
  `modelVelocity_case1`, `modelVelocity_case2`, `modelVelocity_case3`.
- Lemma `\ref{l:stimaDx}` (`\eqref{e:dx1}`, `\eqref{e:dx2}`, and combined bound):
  `model_sSup_sqrt_intMeanDiffQuot_alpha_le`, `model_sSup_sqrt_intMeanDiffQuot_beta_le`,
  `lemma_stimaDx`.

## Formalization notes

- In Lemma `\ref{l:stimaDx}` (`arXiv:2304.02305`, `BCM5-arxiv-april2023.tex`), the printed
  prefactor `√(D_g / λ_g)` has `λ_g` in the denominator rather than the numerator. Combining the
  intermediate bounds `\eqref{e:dx1}` and `\eqref{e:dx2}` yields the prefactor `√(D_g λ_g)`
  (proved in `lemma_stimaDx`). The literal bound with `√(D_g / λ_g)` fails on admissible
  parameters (counterexample in `lemma_stimaDx_literal_counterexample`).
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2304_02305

/-! ### Private analytic helpers -/

private lemma eq_zero_of_pos_left_neg_right {F : ℝ → ℝ} {a x b : ℝ}
    (hcont : Continuous F) (hax : a < x) (hxb : x < b)
    (hleft : ∀ u ∈ Ioo a x, 0 < F u) (hright : ∀ u ∈ Ioo x b, F u < 0) :
    F x = 0 := by
  have hle : F x ≤ 0 :=
    le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hxb) fun u hu ↦ (hright u hu).le)
  have hge : 0 ≤ F x :=
    ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hax) fun u hu ↦ (hleft u hu).le)
  exact le_antisymm hle hge

private lemma eq_zero_of_neg_left_pos_right {F : ℝ → ℝ} {a x b : ℝ}
    (hcont : Continuous F) (hax : a < x) (hxb : x < b)
    (hleft : ∀ u ∈ Ioo a x, F u < 0) (hright : ∀ u ∈ Ioo x b, 0 < F u) :
    F x = 0 := by
  have hneg : (fun u ↦ -F u) x = 0 :=
    eq_zero_of_pos_left_neg_right (F := fun u ↦ -F u) hcont.neg hax hxb
      (fun u hu ↦ neg_pos.mpr (hleft u hu)) (fun u hu ↦ neg_lt_zero.mpr (hright u hu))
  dsimp only at hneg
  linarith

private lemma diffQuot_mul_sub {P : ℝ → ℝ} (hP : Differentiable ℝ P) (c φ : ℝ) :
    diffQuot (fun u ↦ (u - c) * P u) c φ = P φ := by
  by_cases h : φ = c
  · subst h
    rw [diffQuot_self]
    have hd : HasDerivAt (fun u ↦ (u - φ) * P u) (1 * P φ + (φ - φ) * deriv P φ) φ :=
      ((hasDerivAt_id φ).sub_const φ).mul (hP φ).hasDerivAt
    rw [hd.deriv]
    ring
  · rw [diffQuot_of_ne _ h]
    have hne : φ - c ≠ 0 := sub_ne_zero.mpr h
    field_simp [hne]
    ring

/-! ## Section 1: Parameter Characterizations for `(D)`, `(g)`, and `γ ∈ (α, β)` -/

/-- The model diffusivity `modelD Di Dg` satisfies the forward-backward-forward sign condition
with interior zeros `0 < α < β < 1` if and only if `0 < Dg` and `4 * Dg < Di`. -/
theorem modelD_satisfies_D_iff (Di Dg : ℝ) :
    (∃ α β : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧
      ContDiffOn ℝ 1 (modelD Di Dg) (Icc 0 1) ∧
      (∀ u ∈ Ico 0 α, 0 < modelD Di Dg u) ∧
      (∀ u ∈ Ioo α β, modelD Di Dg u < 0) ∧
      (∀ u ∈ Ioc β 1, 0 < modelD Di Dg u)) ↔
    0 < Dg ∧ 4 * Dg < Di := by
  constructor
  · rintro ⟨α, β, h0α, hαβ, hβ1, _, hpos1, hneg, hpos2⟩
    have hDg : 0 < Dg := by
      have h1 := hpos2 1 ⟨hβ1, le_rfl⟩
      rw [modelD_def] at h1
      linarith
    have hDi : 0 < Di := by
      have h0 := hpos1 0 ⟨le_rfl, h0α⟩
      rw [modelD_def] at h0
      linarith
    set u : ℝ := (α + β) / 2 with hu
    have hu_neg : modelD Di Dg u < 0 := hneg u ⟨by linarith [hu], by linarith [hu]⟩
    have hu0 : 0 < u := by linarith [hu]
    have hu1 : u < 1 := by linarith [hu]
    have hDg_lt_Di : Dg < Di := by
      by_contra hle
      push Not at hle
      have hrew : modelD Di Dg u = (1 - u) * Di + u * Dg - 3 * (Di - Dg) * u * (1 - u) := by
        rw [modelD_def]
        ring
      have h1 : 0 < (1 - u) * Di + u * Dg := by nlinarith
      have hprod : 0 < u * (1 - u) := mul_pos hu0 (by linarith)
      have h2 : 0 ≤ -(3 * (Di - Dg) * (u * (1 - u))) := by nlinarith
      linarith
    have hcomp : modelD Di Dg u = 3 * (Di - Dg) * (u - 2 / 3) ^ 2 + (4 * Dg - Di) / 3 := by
      rw [modelD_def]
      ring
    have hsq : 0 ≤ 3 * (Di - Dg) * (u - 2 / 3) ^ 2 := by positivity
    exact ⟨hDg, by linarith⟩
  · rintro ⟨hDg, hDi⟩
    have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
    have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
    refine ⟨modelAlpha Di Dg, modelBeta Di Dg, ?_, ?_, ?_, (contDiff_modelD Di Dg).contDiffOn,
      ?_, ?_, ?_⟩
    · rw [modelAlpha_def]; linarith
    · rw [modelAlpha_def, modelBeta_def]; linarith
    · rw [modelBeta_def]; linarith
    · intro u hu
      rw [modelD_factored hDg hDi]
      have hαβ : modelAlpha Di Dg < modelBeta Di Dg := by
        rw [modelAlpha_def, modelBeta_def]; linarith
      have h1 : u - modelAlpha Di Dg < 0 := by linarith [hu.2]
      have h2 : u - modelBeta Di Dg < 0 := by linarith [hu.2]
      have h12 : 0 < (u - modelAlpha Di Dg) * (u - modelBeta Di Dg) :=
        mul_pos_of_neg_of_neg h1 h2
      nlinarith
    · intro u hu
      rw [modelD_factored hDg hDi]
      have h1 : 0 < u - modelAlpha Di Dg := by linarith [hu.1]
      have h2 : u - modelBeta Di Dg < 0 := by linarith [hu.2]
      have h12 : (u - modelAlpha Di Dg) * (u - modelBeta Di Dg) < 0 :=
        mul_neg_of_pos_of_neg h1 h2
      nlinarith
    · intro u hu
      rw [modelD_factored hDg hDi]
      have hαβ : modelAlpha Di Dg < modelBeta Di Dg := by
        rw [modelAlpha_def, modelBeta_def]; linarith
      have h1 : 0 < u - modelAlpha Di Dg := by linarith [hu.1]
      have h2 : 0 < u - modelBeta Di Dg := by linarith [hu.1]
      have h12 : 0 < (u - modelAlpha Di Dg) * (u - modelBeta Di Dg) := mul_pos h1 h2
      nlinarith

/-- Any pair `0 < α < β < 1` witnessing the forward-backward-forward sign pattern of
`modelD Di Dg` coincides with `(modelAlpha Di Dg, modelBeta Di Dg)`. -/
theorem modelD_zeros_eq {Di Dg α β : ℝ}
    (h0α : 0 < α) (hαβ : α < β) (hβ1 : β < 1)
    (hpos1 : ∀ u ∈ Ico 0 α, 0 < modelD Di Dg u)
    (hneg : ∀ u ∈ Ioo α β, modelD Di Dg u < 0)
    (hpos2 : ∀ u ∈ Ioc β 1, 0 < modelD Di Dg u) :
    α = modelAlpha Di Dg ∧ β = modelBeta Di Dg := by
  have ⟨hDg, hDi⟩ := (modelD_satisfies_D_iff Di Dg).mp
    ⟨α, β, h0α, hαβ, hβ1, (contDiff_modelD Di Dg).contDiffOn, hpos1, hneg, hpos2⟩
  have hcont : Continuous (modelD Di Dg) := (contDiff_modelD Di Dg (n := 1)).continuous
  have hDα : modelD Di Dg α = 0 :=
    eq_zero_of_pos_left_neg_right hcont h0α hαβ (fun u hu ↦ hpos1 u ⟨hu.1.le, hu.2⟩) hneg
  have hDβ : modelD Di Dg β = 0 :=
    eq_zero_of_neg_left_pos_right hcont hαβ hβ1 hneg (fun u hu ↦ hpos2 u ⟨hu.1, hu.2.le⟩)
  rw [modelD_factored hDg hDi] at hDα hDβ
  have hcoeff : 3 * (Di - Dg) ≠ 0 := by linarith
  have hα_root : α = modelAlpha Di Dg ∨ α = modelBeta Di Dg := by
    rcases mul_eq_zero.mp hDα with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · exact False.elim (hcoeff h3)
      · exact Or.inl (sub_eq_zero.mp h4)
    · exact Or.inr (sub_eq_zero.mp h2)
  have hβ_root : β = modelAlpha Di Dg ∨ β = modelBeta Di Dg := by
    rcases mul_eq_zero.mp hDβ with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · exact False.elim (hcoeff h3)
      · exact Or.inl (sub_eq_zero.mp h4)
    · exact Or.inr (sub_eq_zero.mp h2)
  have hmαβ : modelAlpha Di Dg < modelBeta Di Dg := by
    have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
    rw [modelAlpha_def, modelBeta_def]
    linarith
  rcases hα_root with rfl | rfl <;> rcases hβ_root with rfl | rfl
  · exact False.elim (lt_irrefl _ hαβ)
  · exact ⟨rfl, rfl⟩
  · exact False.elim (lt_asymm hmαβ hαβ)
  · exact False.elim (lt_irrefl _ hαβ)

/-- The model reaction function `modelG lamI lamG kI kG` satisfies the bistable reaction condition
with interior zero `γ ∈ (0, 1)` if and only if `kG = 0`, `0 < lamG`, and `0 < modelRi kI lamI`. -/
theorem modelG_satisfies_g_iff (lamI lamG kI kG : ℝ) :
    (∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ContDiffOn ℝ 1 (modelG lamI lamG kI kG) (Icc 0 1) ∧
      (∀ u ∈ Ioo 0 γ, modelG lamI lamG kI kG u < 0) ∧
      (∀ u ∈ Ioo γ 1, 0 < modelG lamI lamG kI kG u) ∧
      modelG lamI lamG kI kG 0 = 0 ∧ modelG lamI lamG kI kG γ = 0 ∧
      modelG lamI lamG kI kG 1 = 0) ↔
    kG = 0 ∧ 0 < lamG ∧ 0 < modelRi kI lamI := by
  constructor
  · rintro ⟨γ, h0γ, hγ1, _, _, hgpos, _, hgγ, hg1⟩
    have hkG : kG = 0 := by
      rw [modelG_def] at hg1
      linarith
    subst hkG
    have hform : ∀ u : ℝ,
        modelG lamI lamG kI 0 u =
          u * (1 - u) * ((modelRi kI lamI + lamG) * u - modelRi kI lamI) := by
      intro u
      rw [modelG_def, modelRi_def]
      ring
    have hγ_eq : (modelRi kI lamI + lamG) * γ = modelRi kI lamI := by
      rw [hform] at hgγ
      have hγ_ne : γ * (1 - γ) ≠ 0 := mul_ne_zero h0γ.ne' (sub_ne_zero.mpr hγ1.ne')
      rcases mul_eq_zero.mp hgγ with h1 | h2
      · exact False.elim (hγ_ne h1)
      · linarith
    set u : ℝ := (γ + 1) / 2 with hu
    have hu_pos : 0 < modelG lamI lamG kI 0 u := hgpos u ⟨by linarith [hu], by linarith [hu]⟩
    rw [hform] at hu_pos
    have hrew : (modelRi kI lamI + lamG) * u - modelRi kI lamI =
        (modelRi kI lamI + lamG) * (u - γ) := by
      linarith
    rw [hrew] at hu_pos
    have hsum_pos : 0 < modelRi kI lamI + lamG := by
      have hfac : 0 < u * (1 - u) * (u - γ) :=
        mul_pos (mul_pos (by linarith [hu]) (by linarith [hu])) (by linarith [hu])
      nlinarith
    have hrI_pos : 0 < modelRi kI lamI := by nlinarith
    have hlamG_pos : 0 < lamG := by nlinarith
    exact ⟨rfl, hlamG_pos, hrI_pos⟩
  · rintro ⟨rfl, hlamG, hrI⟩
    have hsum : 0 < modelRi kI lamI + lamG := by linarith
    refine ⟨modelGamma (modelRi kI lamI) lamG, ?_, ?_, (contDiff_modelG lamI lamG kI 0).contDiffOn,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [modelGamma_def]
      exact div_pos hrI hsum
    · rw [modelGamma_def, div_lt_one hsum]
      linarith
    · intro u hu
      rw [modelG_factored hsum.ne']
      have h1 : 0 < u * (1 - u) := mul_pos hu.1 (by
        have hlt : modelGamma (modelRi kI lamI) lamG < 1 := by
          rw [modelGamma_def, div_lt_one hsum]; linarith
        linarith [hu.2])
      have h2 : u - modelGamma (modelRi kI lamI) lamG < 0 := by linarith [hu.2]
      have h3 : u * (1 - u) * (u - modelGamma (modelRi kI lamI) lamG) < 0 :=
        mul_neg_of_pos_of_neg h1 h2
      nlinarith
    · intro u hu
      rw [modelG_factored hsum.ne']
      have hpos : 0 < modelGamma (modelRi kI lamI) lamG := by
        rw [modelGamma_def]; exact div_pos hrI hsum
      have h1 : 0 < u * (1 - u) := mul_pos (by linarith [hu.1]) (by linarith [hu.2])
      have h2 : 0 < u - modelGamma (modelRi kI lamI) lamG := by linarith [hu.1]
      have h3 : 0 < u * (1 - u) * (u - modelGamma (modelRi kI lamI) lamG) := mul_pos h1 h2
      nlinarith
    · rw [modelG_factored hsum.ne']; ring
    · rw [modelG_factored hsum.ne']; ring
    · rw [modelG_factored hsum.ne']; ring

/-- Any `γ ∈ (0, 1)` witnessing the bistable sign change of `modelG lamI lamG kI kG` with
`modelG lamI lamG kI kG 1 = 0` coincides with `modelGamma (modelRi kI lamI) lamG`. -/
theorem modelG_zero_eq {lamI lamG kI kG γ : ℝ}
    (h0γ : 0 < γ) (hγ1 : γ < 1)
    (hgneg : ∀ u ∈ Ioo 0 γ, modelG lamI lamG kI kG u < 0)
    (hgpos : ∀ u ∈ Ioo γ 1, 0 < modelG lamI lamG kI kG u)
    (hg1 : modelG lamI lamG kI kG 1 = 0) :
    γ = modelGamma (modelRi kI lamI) lamG := by
  have hcont : Continuous (modelG lamI lamG kI kG) :=
    (contDiff_modelG lamI lamG kI kG (n := 1)).continuous
  have hgγ : modelG lamI lamG kI kG γ = 0 :=
    eq_zero_of_neg_left_pos_right hcont h0γ hγ1 hgneg hgpos
  have hg0 : modelG lamI lamG kI kG 0 = 0 := by rw [modelG_def]; ring
  have ⟨hkG, hlamG, hrI⟩ := (modelG_satisfies_g_iff lamI lamG kI kG).mp
    ⟨γ, h0γ, hγ1, (contDiff_modelG lamI lamG kI kG).contDiffOn, hgneg, hgpos, hg0, hgγ, hg1⟩
  subst hkG
  have hsum : 0 < modelRi kI lamI + lamG := by linarith
  rw [modelG_factored hsum.ne'] at hgγ
  have hfac : (modelRi kI lamI + lamG) * γ * (1 - γ) ≠ 0 :=
    (mul_pos (mul_pos hsum h0γ) (by linarith)).ne'
  rcases mul_eq_zero.mp hgγ with h1 | h2
  · exact False.elim (hfac h1)
  · exact sub_eq_zero.mp h2

/-- Equivalence between `γ ∈ (α, β)` and the parameter bounds on `λ_g / r_i`. -/
theorem modelGamma_mem_Ioo_iff {Di Dg rI lamG : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < rI) (hlamG : 0 < lamG) :
    modelGamma rI lamG ∈ Ioo (modelAlpha Di Dg) (modelBeta Di Dg) ↔
      (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / rI ∧
      lamG / rI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg) := by
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
  have hsum : 0 < rI + lamG := by linarith
  have h2p : 0 < 2 + modelOmega Di Dg := by linarith
  have h2m : 0 < 2 - modelOmega Di Dg := by linarith
  simp only [mem_Ioo, modelAlpha_def, modelBeta_def, modelGamma_def]
  rw [div_lt_div_iff₀ h2p hrI, div_lt_div_iff₀ hrI h2m, lt_div_iff₀ hsum, div_lt_iff₀ hsum]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Equivalence between `γ ∈ (α, β)` and the dimensionless bounds on `μ = r_i / λ_g`. -/
theorem modelGamma_mem_Ioo_iff_mu {Di Dg rI lamG : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < rI) (hlamG : 0 < lamG) :
    modelGamma rI lamG ∈ Ioo (modelAlpha Di Dg) (modelBeta Di Dg) ↔
      (2 - modelOmega Di Dg) / (1 + modelOmega Di Dg) < modelMu rI lamG ∧
      modelMu rI lamG < (2 + modelOmega Di Dg) / (1 - modelOmega Di Dg) := by
  rw [modelGamma_mem_Ioo_iff hDg hDi hrI hlamG, modelMu_def]
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
  have h1p : 0 < 1 + modelOmega Di Dg := by linarith
  have h1m : 0 < 1 - modelOmega Di Dg := by linarith
  have h2p : 0 < 2 + modelOmega Di Dg := by linarith
  have h2m : 0 < 2 - modelOmega Di Dg := by linarith
  rw [div_lt_div_iff₀ h2p hrI, div_lt_div_iff₀ hrI h2m,
    div_lt_div_iff₀ h1p hlamG, div_lt_div_iff₀ hlamG h1m]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Verification of the forward-backward-forward bistable assumptions for the biological model
without assuming a sign on `C_g`. -/
theorem isForwardBackwardBistable_model {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < modelRi kI lamI)
    (hkG : kG = 0) (hlamG : 0 < lamG)
    (hγ_lo : (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI)
    (hγ_hi : lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg)) :
    IsForwardBackwardBistable (modelAlpha Di Dg) (modelGamma (modelRi kI lamI) lamG)
      (modelBeta Di Dg) (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) := by
  obtain ⟨α, β, h0α, hαβ, hβ1, hDcd, hDpos1, hDneg, hDpos2⟩ :=
    (modelD_satisfies_D_iff Di Dg).mpr ⟨hDg, hDi⟩
  obtain ⟨rfl, rfl⟩ := modelD_zeros_eq h0α hαβ hβ1 hDpos1 hDneg hDpos2
  obtain ⟨γ, h0γ, hγ1, hGcd, hGneg, hGpos, hG0, hGγ, hG1⟩ :=
    (modelG_satisfies_g_iff lamI lamG kI kG).mpr ⟨hkG, hlamG, hrI⟩
  obtain rfl := modelG_zero_eq h0γ hγ1 hGneg hGpos hG1
  have hγ_mem := (modelGamma_mem_Ioo_iff hDg hDi hrI hlamG).mpr ⟨hγ_lo, hγ_hi⟩
  rw [isForwardBackwardBistable_iff]
  exact ⟨h0α, hγ_mem.1, hγ_mem.2, hβ1, (contDiff_modelF Ci Cg Di Dg).contDiffOn,
    hDcd, hDpos1, hDneg, hDpos2, hGcd, hGneg, hGpos, hG0, hGγ, hG1⟩

/-- Every admissible parameter tuple for the biological model satisfies the general
forward-backward-forward bistable assumptions. -/
theorem IsModelAdmissible.isForwardBackwardBistable {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (h : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG) :
    IsForwardBackwardBistable (modelAlpha Di Dg) (modelGamma (modelRi kI lamI) lamG)
      (modelBeta Di Dg) (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG) := by
  rcases isModelAdmissible_iff.mp h with ⟨_, hDg, hDi, hrI, hkG, hlamG, hγ_lo, hγ_hi⟩
  exact isForwardBackwardBistable_model hDg hDi hrI hkG hlamG hγ_lo hγ_hi

/-! ## Section 2: Endpoint Drift and Movement Velocity Regimes -/

/-- Drift of the convective flux at zero density: `f'(0) = -(p + q)`. -/
theorem deriv_modelF_zero (Ci Cg Di Dg : ℝ) :
    deriv (modelF Ci Cg Di Dg) 0 = -(modelP Ci Cg Di Dg + modelQ Cg Dg) := by
  rw [(hasDerivAt_modelF Ci Cg Di Dg 0).deriv, modelP_def, modelQ_def]
  ring

/-- Drift of the convective flux at maximum density: `f'(1) = q`. -/
theorem deriv_modelF_one (Ci Cg Di Dg : ℝ) :
    deriv (modelF Ci Cg Di Dg) 1 = modelQ Cg Dg := by
  rw [(hasDerivAt_modelF Ci Cg Di Dg 1).deriv, modelQ_def]
  ring

/-- Movement velocity `v(u) = (1 - u) (p u - (p + q))` of the two-group biased-movement model,
satisfying `f(u) = u v(u)`. -/
def modelVelocity (Ci Cg Di Dg u : ℝ) : ℝ :=
  (1 - u) * (modelP Ci Cg Di Dg * u - (modelP Ci Cg Di Dg + modelQ Cg Dg))

/-- Definitional unfolding of `modelVelocity`. -/
lemma modelVelocity_def (Ci Cg Di Dg u : ℝ) :
    modelVelocity Ci Cg Di Dg u =
      (1 - u) * (modelP Ci Cg Di Dg * u - (modelP Ci Cg Di Dg + modelQ Cg Dg)) := by
  rfl

/-- Factorization `f(u) = u v(u)` expressing the convective flux in terms of movement velocity. -/
theorem modelF_eq_mul_modelVelocity (Ci Cg Di Dg u : ℝ) :
    modelF Ci Cg Di Dg u = u * modelVelocity Ci Cg Di Dg u := by
  rw [modelF_def, modelVelocity_def, modelP_def, modelQ_def]
  ring

/-- The movement velocity vanishes at maximum density `u = 1`. -/
@[simp, grind =]
lemma modelVelocity_one (Ci Cg Di Dg : ℝ) :
    modelVelocity Ci Cg Di Dg 1 = 0 := by
  rw [modelVelocity_def]
  ring

private lemma modelVelocity_convex_comb_sub (Ci Cg Di Dg x y a b : ℝ) (hab : a + b = 1) :
    modelVelocity Ci Cg Di Dg (a * x + b * y) -
      (a * modelVelocity Ci Cg Di Dg x + b * modelVelocity Ci Cg Di Dg y) =
      modelP Ci Cg Di Dg * a * b * (x - y) ^ 2 := by
  rw [modelVelocity_def, modelVelocity_def, modelVelocity_def]
  have h1 : b = 1 - a := by linarith
  subst h1
  ring

private lemma strictConcaveOn_modelVelocity_of_pos {Ci Cg Di Dg : ℝ}
    (hp : 0 < modelP Ci Cg Di Dg) :
    StrictConcaveOn ℝ univ (modelVelocity Ci Cg Di Dg) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff := modelVelocity_convex_comb_sub Ci Cg Di Dg x y a b hab
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hpos : 0 < modelP Ci Cg Di Dg * a * b * (x - y) ^ 2 := by positivity
  linarith

private lemma strictConvexOn_modelVelocity_of_neg {Ci Cg Di Dg : ℝ}
    (hp : modelP Ci Cg Di Dg < 0) :
    StrictConvexOn ℝ univ (modelVelocity Ci Cg Di Dg) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff := modelVelocity_convex_comb_sub Ci Cg Di Dg x y a b hab
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have habsq : 0 < a * b * (x - y) ^ 2 := by positivity
  have hneg : modelP Ci Cg Di Dg * a * b * (x - y) ^ 2 < 0 := by nlinarith
  linarith

/-- Qualitative velocity regime 1: when `q < 0` and `0 < p + q`, the movement velocity `v` is
strictly concave on `ℝ`, vanishes at `u₀ = (p + q) / p ∈ (0, 1)`, is strictly negative on
`[0, u₀)`, and is strictly positive on `(u₀, 1)`. -/
theorem modelVelocity_case1 {Ci Cg Di Dg : ℝ}
    (hq : modelQ Cg Dg < 0) (hpq : 0 < modelP Ci Cg Di Dg + modelQ Cg Dg) :
    let u₀ := (modelP Ci Cg Di Dg + modelQ Cg Dg) / modelP Ci Cg Di Dg
    StrictConcaveOn ℝ univ (modelVelocity Ci Cg Di Dg) ∧
    u₀ ∈ Ioo 0 1 ∧
    modelVelocity Ci Cg Di Dg u₀ = 0 ∧
    (∀ u ∈ Ico 0 u₀, modelVelocity Ci Cg Di Dg u < 0) ∧
    (∀ u ∈ Ioo u₀ 1, 0 < modelVelocity Ci Cg Di Dg u) := by
  dsimp only
  have hp : 0 < modelP Ci Cg Di Dg := by linarith
  set u₀ : ℝ := (modelP Ci Cg Di Dg + modelQ Cg Dg) / modelP Ci Cg Di Dg
  have hu0_pos : 0 < u₀ := div_pos hpq hp
  have hu0_lt1 : u₀ < 1 := (div_lt_one hp).mpr (by linarith)
  have hpu0 : modelP Ci Cg Di Dg * u₀ = modelP Ci Cg Di Dg + modelQ Cg Dg :=
    mul_div_cancel₀ _ hp.ne'
  refine ⟨strictConcaveOn_modelVelocity_of_pos hp, ⟨hu0_pos, hu0_lt1⟩, ?_, ?_, ?_⟩
  · rw [modelVelocity_def, hpu0]
    ring
  · intro u hu
    rw [modelVelocity_def]
    have h1 : 0 < 1 - u := by linarith [hu.2]
    have h2 : modelP Ci Cg Di Dg * u - (modelP Ci Cg Di Dg + modelQ Cg Dg) < 0 := by
      have : modelP Ci Cg Di Dg * u < modelP Ci Cg Di Dg * u₀ :=
        mul_lt_mul_of_pos_left hu.2 hp
      linarith
    exact mul_neg_of_pos_of_neg h1 h2
  · intro u hu
    rw [modelVelocity_def]
    have h1 : 0 < 1 - u := by linarith [hu.2]
    have h2 : 0 < modelP Ci Cg Di Dg * u - (modelP Ci Cg Di Dg + modelQ Cg Dg) := by
      have : modelP Ci Cg Di Dg * u₀ < modelP Ci Cg Di Dg * u :=
        mul_lt_mul_of_pos_left hu.1 hp
      linarith
    exact mul_pos h1 h2

/-- Qualitative velocity regime 2: when `p + q < 0` and `0 < p`, the movement velocity `v` is
strictly concave on `ℝ` and strictly positive on `[0, 1)`. -/
theorem modelVelocity_case2 {Ci Cg Di Dg : ℝ}
    (hpq : modelP Ci Cg Di Dg + modelQ Cg Dg < 0) (hp : 0 < modelP Ci Cg Di Dg) :
    StrictConcaveOn ℝ univ (modelVelocity Ci Cg Di Dg) ∧
    (∀ u ∈ Ico 0 1, 0 < modelVelocity Ci Cg Di Dg u) := by
  refine ⟨strictConcaveOn_modelVelocity_of_pos hp, fun u hu ↦ ?_⟩
  rw [modelVelocity_def]
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have h2 : 0 < modelP Ci Cg Di Dg * u - (modelP Ci Cg Di Dg + modelQ Cg Dg) := by nlinarith [hu.1]
  exact mul_pos h1 h2

/-- Qualitative velocity regime 3: when `p < 0` and `q < 0`, the movement velocity `v` is
strictly convex on `ℝ` and strictly positive on `[0, 1)`. -/
theorem modelVelocity_case3 {Ci Cg Di Dg : ℝ}
    (hp : modelP Ci Cg Di Dg < 0) (hq : modelQ Cg Dg < 0) :
    StrictConvexOn ℝ univ (modelVelocity Ci Cg Di Dg) ∧
    (∀ u ∈ Ico 0 1, 0 < modelVelocity Ci Cg Di Dg u) := by
  refine ⟨strictConvexOn_modelVelocity_of_neg hp, fun u hu ↦ ?_⟩
  rw [modelVelocity_def]
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have h2 : 0 < modelP Ci Cg Di Dg * u - (modelP Ci Cg Di Dg + modelQ Cg Dg) := by
    have : modelP Ci Cg Di Dg * u - (modelP Ci Cg Di Dg + modelQ Cg Dg) =
        -modelP Ci Cg Di Dg * (1 - u) - modelQ Cg Dg := by ring
    nlinarith
  exact mul_pos h1 h2

/-! ## Section 3: Upper Estimates on `√Δ(D g, α)` and `√Δ(D g, β)` -/

private lemma diffQuot_modelD_mul_modelG_alpha {Di Dg lamI lamG kI : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hsum : modelRi kI lamI + lamG ≠ 0) (φ : ℝ) :
    diffQuot (fun u ↦ modelD Di Dg u * modelG lamI lamG kI 0 u) (modelAlpha Di Dg) φ =
      3 * (Di - Dg) * (modelRi kI lamI + lamG) * φ *
        (φ - modelGamma (modelRi kI lamI) lamG) * (φ - modelBeta Di Dg) * (1 - φ) := by
  let P : ℝ → ℝ := fun u ↦
    3 * (Di - Dg) * (modelRi kI lamI + lamG) * u *
      (u - modelGamma (modelRi kI lamI) lamG) * (u - modelBeta Di Dg) * (1 - u)
  have hP : Differentiable ℝ P := by
    dsimp only [P]
    exact (((((differentiable_const _).mul differentiable_id).mul
      (differentiable_id.sub_const _)).mul (differentiable_id.sub_const _)).mul
        ((differentiable_const _).sub differentiable_id))
  have hfun : (fun u ↦ modelD Di Dg u * modelG lamI lamG kI 0 u) =
      fun u ↦ (u - modelAlpha Di Dg) * P u := by
    funext u
    dsimp only [P]
    rw [modelD_factored hDg hDi u, modelG_factored hsum u]
    ring
  rw [hfun, diffQuot_mul_sub hP]

private lemma diffQuot_modelD_mul_modelG_beta {Di Dg lamI lamG kI : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hsum : modelRi kI lamI + lamG ≠ 0) (φ : ℝ) :
    diffQuot (fun u ↦ modelD Di Dg u * modelG lamI lamG kI 0 u) (modelBeta Di Dg) φ =
      3 * (Di - Dg) * (modelRi kI lamI + lamG) * φ *
        (φ - modelAlpha Di Dg) * (φ - modelGamma (modelRi kI lamI) lamG) * (1 - φ) := by
  let P : ℝ → ℝ := fun u ↦
    3 * (Di - Dg) * (modelRi kI lamI + lamG) * u *
      (u - modelAlpha Di Dg) * (u - modelGamma (modelRi kI lamI) lamG) * (1 - u)
  have hP : Differentiable ℝ P := by
    dsimp only [P]
    exact (((((differentiable_const _).mul differentiable_id).mul
      (differentiable_id.sub_const _)).mul (differentiable_id.sub_const _)).mul
        ((differentiable_const _).sub differentiable_id))
  have hfun : (fun u ↦ modelD Di Dg u * modelG lamI lamG kI 0 u) =
      fun u ↦ (u - modelBeta Di Dg) * P u := by
    funext u
    dsimp only [P]
    rw [modelD_factored hDg hDi u, modelG_factored hsum u]
    ring
  rw [hfun, diffQuot_mul_sub hP]

/-- Upper bound for `2 sup_{[0, γ]} √Δ(D g, α)` in the two-group biological model. -/
theorem model_sSup_sqrt_intMeanDiffQuot_alpha_le {Di Dg lamI lamG kI kG : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < modelRi kI lamI)
    (hkG : kG = 0) (hlamG : 0 < lamG)
    (hγ_lo : (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI)
    (hγ_hi : lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg)) :
    2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot
        (fun u ↦ modelD Di Dg u * modelG lamI lamG kI kG u) (modelAlpha Di Dg) φ)) ''
        Icc 0 (modelGamma (modelRi kI lamI) lamG)) ≤
      Real.sqrt Dg * Real.sqrt (modelRi kI lamI * (modelRatioD Di Dg - 1) *
        (2 + modelOmega Di Dg)) := by
  subst hkG
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
  have hγ_mem := (modelGamma_mem_Ioo_iff hDg hDi hrI hlamG).mpr ⟨hγ_lo, hγ_hi⟩
  have h0α : 0 < modelAlpha Di Dg := by rw [modelAlpha_def]; linarith
  have hsum : 0 < modelRi kI lamI + lamG := by linarith
  have hF_cd : ContDiffOn ℝ 1 (fun u ↦ modelD Di Dg u * modelG lamI lamG kI 0 u)
      (Icc 0 (modelGamma (modelRi kI lamI) lamG)) :=
    ((contDiff_modelD Di Dg).mul (contDiff_modelG lamI lamG kI 0)).contDiffOn
  have hstep1 := sSup_sqrt_intMeanDiffQuot_le_sSup_sqrt_diffQuot hF_cd ⟨h0α, hγ_mem.1⟩
  have hstep2 :
      sSup ((fun φ ↦ Real.sqrt (diffQuot
          (fun u ↦ modelD Di Dg u * modelG lamI lamG kI 0 u) (modelAlpha Di Dg) φ)) ''
          Icc 0 (modelGamma (modelRi kI lamI) lamG)) ≤
        Real.sqrt (1 / 4 * modelRi kI lamI * (Di - Dg) * (2 + modelOmega Di Dg)) := by
    refine csSup_le ⟨_, modelAlpha Di Dg, ⟨h0α.le, hγ_mem.1.le⟩, rfl⟩ ?_
    rintro y ⟨φ, hφ, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    rw [diffQuot_modelD_mul_modelG_alpha hDg hDi hsum.ne' φ]
    have hβ_eq : modelBeta Di Dg = (2 + modelOmega Di Dg) / 3 := by rw [modelBeta_def]; ring
    rw [hβ_eq]
    exact dg_div_sub_alpha_le hDg hDi hrI hlamG hω0 hω1 (modelGamma_def (modelRi kI lamI) lamG)
      (by linarith [hγ_mem.2, hβ_eq]) hφ.1 hφ.2
  have hrhs :
      2 * Real.sqrt (1 / 4 * modelRi kI lamI * (Di - Dg) * (2 + modelOmega Di Dg)) =
        Real.sqrt Dg * Real.sqrt (modelRi kI lamI * (modelRatioD Di Dg - 1) *
          (2 + modelOmega Di Dg)) := by
    have hrew : 1 / 4 * modelRi kI lamI * (Di - Dg) * (2 + modelOmega Di Dg) =
        (1 / 4) * (Dg * (modelRi kI lamI * (modelRatioD Di Dg - 1) *
          (2 + modelOmega Di Dg))) := by
      rw [modelRatioD_def]
      field_simp [hDg.ne']
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrew, Real.sqrt_mul (by norm_num), Real.sqrt_mul hDg.le, h14]
    ring
  linarith

/-- Upper bound for `2 sup_{[γ, 1]} √Δ(D g, β)` in the two-group biological model. -/
theorem model_sSup_sqrt_intMeanDiffQuot_beta_le {Di Dg lamI lamG kI kG : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < modelRi kI lamI)
    (hkG : kG = 0) (hlamG : 0 < lamG)
    (hγ_lo : (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI)
    (hγ_hi : lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg)) :
    2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot
        (fun u ↦ modelD Di Dg u * modelG lamI lamG kI kG u) (modelBeta Di Dg) φ)) ''
        Icc (modelGamma (modelRi kI lamI) lamG) 1) ≤
      Real.sqrt Dg * Real.sqrt (lamG * (modelRatioD Di Dg - 1) *
        (1 + modelOmega Di Dg)) := by
  subst hkG
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
  have hγ_mem := (modelGamma_mem_Ioo_iff hDg hDi hrI hlamG).mpr ⟨hγ_lo, hγ_hi⟩
  have hβ1 : modelBeta Di Dg < 1 := by rw [modelBeta_def]; linarith
  have hsum : 0 < modelRi kI lamI + lamG := by linarith
  have hF_cd : ContDiffOn ℝ 1 (fun u ↦ modelD Di Dg u * modelG lamI lamG kI 0 u)
      (Icc (modelGamma (modelRi kI lamI) lamG) 1) :=
    ((contDiff_modelD Di Dg).mul (contDiff_modelG lamI lamG kI 0)).contDiffOn
  have hstep1 := sSup_sqrt_intMeanDiffQuot_le_sSup_sqrt_diffQuot hF_cd ⟨hγ_mem.2, hβ1⟩
  have hstep2 :
      sSup ((fun φ ↦ Real.sqrt (diffQuot
          (fun u ↦ modelD Di Dg u * modelG lamI lamG kI 0 u) (modelBeta Di Dg) φ)) ''
          Icc (modelGamma (modelRi kI lamI) lamG) 1) ≤
        Real.sqrt (1 / 4 * lamG * (Di - Dg) * (1 + modelOmega Di Dg)) := by
    refine csSup_le ⟨_, modelBeta Di Dg, ⟨hγ_mem.2.le, hβ1.le⟩, rfl⟩ ?_
    rintro y ⟨φ, hφ, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    rw [diffQuot_modelD_mul_modelG_beta hDg hDi hsum.ne' φ]
    have hα_eq : modelAlpha Di Dg = (2 - modelOmega Di Dg) / 3 := by rw [modelAlpha_def]; ring
    rw [hα_eq]
    exact dg_div_sub_beta_le hDg hDi hrI hlamG hω0 hω1 (modelGamma_def (modelRi kI lamI) lamG)
      (by linarith [hγ_mem.1, hα_eq]) hφ.1 hφ.2
  have hrhs :
      2 * Real.sqrt (1 / 4 * lamG * (Di - Dg) * (1 + modelOmega Di Dg)) =
        Real.sqrt Dg * Real.sqrt (lamG * (modelRatioD Di Dg - 1) * (1 + modelOmega Di Dg)) := by
    have hrew : 1 / 4 * lamG * (Di - Dg) * (1 + modelOmega Di Dg) =
        (1 / 4) * (Dg * (lamG * (modelRatioD Di Dg - 1) * (1 + modelOmega Di Dg))) := by
      rw [modelRatioD_def]
      field_simp [hDg.ne']
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrew, Real.sqrt_mul (by norm_num), Real.sqrt_mul hDg.le, h14]
    ring
  linarith

/-- Combined upper bound for `2 sup_{[0, γ]} √Δ(D g, α) + 2 sup_{[γ, 1]} √Δ(D g, β)` with the
corrected prefactor `√(D_g λ_g)`. -/
theorem lemma_stimaDx {Di Dg lamI lamG kI kG : ℝ}
    (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (hrI : 0 < modelRi kI lamI)
    (hkG : kG = 0) (hlamG : 0 < lamG)
    (hγ_lo : (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI)
    (hγ_hi : lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg)) :
    2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot
        (fun u ↦ modelD Di Dg u * modelG lamI lamG kI kG u) (modelAlpha Di Dg) φ)) ''
        Icc 0 (modelGamma (modelRi kI lamI) lamG)) +
      2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot
        (fun u ↦ modelD Di Dg u * modelG lamI lamG kI kG u) (modelBeta Di Dg) φ)) ''
        Icc (modelGamma (modelRi kI lamI) lamG) 1) ≤
      Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1) *
        (Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
          Real.sqrt (1 + modelOmega Di Dg)) := by
  have h1 := model_sSup_sqrt_intMeanDiffQuot_alpha_le hDg hDi hrI hkG hlamG hγ_lo hγ_hi
  have h2 := model_sSup_sqrt_intMeanDiffQuot_beta_le hDg hDi hrI hkG hlamG hγ_lo hγ_hi
  have hd1 : 0 ≤ modelRatioD Di Dg - 1 := by
    rw [modelRatioD_def]
    have : 4 < Di / Dg := (lt_div_iff₀ hDg).mpr (by linarith)
    linarith
  have hterm1 :
      Real.sqrt Dg * Real.sqrt (modelRi kI lamI * (modelRatioD Di Dg - 1) *
        (2 + modelOmega Di Dg)) =
        Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1) *
          Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) := by
    have hrew : modelRi kI lamI * (modelRatioD Di Dg - 1) * (2 + modelOmega Di Dg) =
        lamG * ((modelRatioD Di Dg - 1) *
          (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg))) := by
      rw [modelMu_def]
      field_simp [hlamG.ne']
    rw [hrew, Real.sqrt_mul hlamG.le, Real.sqrt_mul hd1, Real.sqrt_mul hDg.le]
    ring
  have hterm2 :
      Real.sqrt Dg * Real.sqrt (lamG * (modelRatioD Di Dg - 1) * (1 + modelOmega Di Dg)) =
        Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1) *
          Real.sqrt (1 + modelOmega Di Dg) := by
    have hrew : lamG * (modelRatioD Di Dg - 1) * (1 + modelOmega Di Dg) =
        lamG * ((modelRatioD Di Dg - 1) * (1 + modelOmega Di Dg)) := by ring
    rw [hrew, Real.sqrt_mul hlamG.le, Real.sqrt_mul hd1, Real.sqrt_mul hDg.le]
    ring
  linarith

/-- Counterexample on admissible biological model parameters showing that replacing `√(D_g λ_g)`
by `√(D_g / λ_g)` violates the combined upper bound for the integral mean difference quotients. -/
theorem lemma_stimaDx_literal_counterexample :
    ∃ Ci Cg Di Dg lamI lamG kI kG : ℝ,
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ∧
      Real.sqrt (Dg / lamG) * Real.sqrt (modelRatioD Di Dg - 1) *
        (Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
          Real.sqrt (1 + modelOmega Di Dg)) <
      2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot
        (fun u ↦ modelD Di Dg u * modelG lamI lamG kI kG u) (modelAlpha Di Dg) φ)) ''
        Icc 0 (modelGamma (modelRi kI lamI) lamG)) +
      2 * sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot
        (fun u ↦ modelD Di Dg u * modelG lamI lamG kI kG u) (modelBeta Di Dg) φ)) ''
        Icc (modelGamma (modelRi kI lamI) lamG) 1) := by
  refine ⟨0, -1, 5, 1, 0, 100, 200, 0, ?_, ?_⟩
  · have hω : modelOmega 5 1 = 1 / 2 := by
      rw [modelOmega_def, show ((5 : ℝ) - 4 * 1) / (5 - 1) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hrI : modelRi 200 0 = 200 := by rw [modelRi_def]; norm_num
    rw [isModelAdmissible_iff, hω, hrI]
    norm_num
  · have hω : modelOmega 5 1 = 1 / 2 := by
      rw [modelOmega_def, show ((5 : ℝ) - 4 * 1) / (5 - 1) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hrI : modelRi 200 0 = 200 := by rw [modelRi_def]; norm_num
    have hd : modelRatioD 5 1 = 5 := by rw [modelRatioD_def]; norm_num
    have hμ : modelMu 200 100 = 2 := by rw [modelMu_def]; norm_num
    have hα : modelAlpha 5 1 = 1 / 2 := by rw [modelAlpha_def, hω]; norm_num
    have hβ : modelBeta 5 1 = 5 / 6 := by rw [modelBeta_def, hω]; norm_num
    have hγ : modelGamma 200 100 = 2 / 3 := by rw [modelGamma_def]; norm_num
    set F : ℝ → ℝ := fun u ↦ modelD 5 1 u * modelG 0 100 200 0 u
    have hF_cd : ContDiff ℝ 1 F := (contDiff_modelD 5 1).mul (contDiff_modelG 0 100 200 0)
    have hα_mem : modelAlpha 5 1 ∈ Ioo 0 (modelGamma (modelRi 200 0) 100) := by
      rw [hα, hrI, hγ]; norm_num
    have hβ_mem : modelBeta 5 1 ∈ Ioo (modelGamma (modelRi 200 0) 100) 1 := by
      rw [hβ, hrI, hγ]; norm_num
    have hbdd_α : BddAbove ((fun φ ↦ Real.sqrt (intMeanDiffQuot F (modelAlpha 5 1) φ)) ''
        Icc 0 (modelGamma (modelRi 200 0) 100)) :=
      (isCompact_Icc.image_of_continuousOn
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_intMeanDiffQuot hF_cd.contDiffOn hα_mem))).bddAbove
    have hbdd_β : BddAbove ((fun φ ↦ Real.sqrt (intMeanDiffQuot F (modelBeta 5 1) φ)) ''
        Icc (modelGamma (modelRi 200 0) 100) 1) :=
      (isCompact_Icc.image_of_continuousOn
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_intMeanDiffQuot hF_cd.contDiffOn hβ_mem))).bddAbove
    have hval_α : intMeanDiffQuot F (modelAlpha 5 1) (modelAlpha 5 1) = 50 := by
      rw [intMeanDiffQuot_self, ← diffQuot_self]
      have hdq := diffQuot_modelD_mul_modelG_alpha (Di := 5) (Dg := 1) (lamI := 0) (lamG := 100)
        (kI := 200) (by norm_num) (by norm_num) (by rw [hrI]; norm_num) (modelAlpha 5 1)
      rw [hdq, hrI, hα, hβ, hγ]
      norm_num
    have hsSup_α : 7 < sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot F (modelAlpha 5 1) φ)) ''
        Icc 0 (modelGamma (modelRi 200 0) 100)) := by
      have hmem : modelAlpha 5 1 ∈ Icc 0 (modelGamma (modelRi 200 0) 100) := by
        rw [hα, hrI, hγ]; norm_num
      have hle : Real.sqrt 50 ≤ sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot F (modelAlpha 5 1) φ)) ''
          Icc 0 (modelGamma (modelRi 200 0) 100)) := by
        rw [← hval_α]
        exact le_csSup hbdd_α ⟨modelAlpha 5 1, hmem, rfl⟩
      have h7 : (7 : ℝ) < Real.sqrt 50 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      linarith
    have hsSup_β : 0 ≤ sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot F (modelBeta 5 1) φ)) ''
        Icc (modelGamma (modelRi 200 0) 100) 1) := by
      have hmem : modelBeta 5 1 ∈ Icc (modelGamma (modelRi 200 0) 100) 1 := by
        rw [hβ, hrI, hγ]; norm_num
      exact (Real.sqrt_nonneg _).trans (le_csSup hbdd_β ⟨modelBeta 5 1, hmem, rfl⟩)
    have hlit :
        Real.sqrt ((1 : ℝ) / 100) * Real.sqrt (modelRatioD 5 1 - 1) *
          (Real.sqrt (modelMu (modelRi 200 0) 100 * (2 + modelOmega 5 1)) +
            Real.sqrt (1 + modelOmega 5 1)) < 1 := by
      rw [hrI, hd, hμ, hω]
      have h1 : Real.sqrt ((1 : ℝ) / 100) = 1 / 10 := by
        rw [show (1 : ℝ) / 100 = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h2 : Real.sqrt ((5 : ℝ) - 1) = 2 := by
        rw [show (5 : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h3 : Real.sqrt ((2 : ℝ) * (2 + 1 / 2)) < 3 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have h4 : Real.sqrt ((1 : ℝ) + 1 / 2) < 2 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      rw [h1, h2]
      linarith
    linarith

end Papers.arxiv_2304_02305

end
