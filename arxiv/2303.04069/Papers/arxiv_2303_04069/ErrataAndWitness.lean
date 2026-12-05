module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Bonnet, Hélène Leman, "Site
   frequency spectrum of a rescued population under rare resistant mutations", arXiv:2303.04069,
   https://arxiv.org/abs/2303.04069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04069.MainTheorems

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Source-Discrepancy Disproofs, All-`i` Integrability, and Section 5 Joint Parameter Witness

This module formalizes the remaining Section 5 identities, formalization-note disproofs for
Theorem 2.1 and Theorem 2.2, all-frequency integrability
including `i = 0`, and a joint non-vacuity witness using the Section 5 reference parameters of
Bonnet & Leman (`arXiv:2303.04069v1`, `2023-03-07`) under standard Lean axioms:

* `eq_decomposition` & `cor_eq_decomposition`: Section 5 product decomposition
  `\label{eq:decomposition}` (`main.tex:847-850`).
* `theorem_mainth_zero_t_disproof` & `theorem_mainth2_zero_t_disproof`: refutation of the
  boundary `t = 0` claims in Theorems 2.1 and 2.2 (`main.tex:162, 179, 183`), where the SFS is
  almost surely `0` for all `N` while the stated asymptotic RHS is strictly positive.
* `theorem_mainth2_K_literal_disproof` & `theorem_mainth2_K_literal_negative_sign`: refutation of
  Theorem 2.2 (`main.tex:186`) when paired with the literal signed `\label{def:K}` integral
  (`main.tex:190`), together with an explicit parameter witness making `K_lit + L` negative.
* `integrable_popSFS_all` (valid for all `i : ℕ`, including `i = 0`),
  `theorem_mainth_zero_i_disproof` (disproving Theorem 2.1 at `i = 0` for any constant `C : ℝ`
  whenever `λ₁ t < α`), and `theorem_mainth_zero_i_reference_disproof` on the paper's Section 5
  reference parameters.
* `section5_reference_parameters_nonvacuous`: joint non-vacuity witness on the Section 5 reference
  parameters (`main.tex:825-828`) instantiating the main theorems and repaired appendix results.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Set ProbabilityTheory Asymptotics
open scoped ENNReal MeasureTheory Topology Asymptotics

/-! ### 1. Section 5 decomposition (`eq:decomposition`) -/

/-- Section 5 product decomposition `\label{eq:decomposition}` (`main.tex:847-850`). -/
theorem eq_decomposition {b₀ d₀ b₁ d₁ ω γ α t : ℝ} (hd₀ : b₀ < d₀) (hb₁ : d₁ < b₁)
    (i : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (2 * b₀ * γ / lambda0 b₀ d₀ * (N : ℝ) ^ (1 - α)) *
        (ω * lambda0 b₀ d₀ / (lambda1 b₁ d₁ + lambda0 b₀ d₀) * sfsShapeIntegral b₁ d₁ i *
          (N : ℝ) ^ (lambda1 b₁ d₁ * t)) =
      sfsShapeIntegral b₁ d₁ i * (2 * b₀ * γ * ω / (lambda1 b₁ d₁ + lambda0 b₀ d₀)) *
        (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α) := by
  have hlam0 := lambda0_pos hd₀; have hlam1 := lambda1_pos hb₁
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpow : (N : ℝ) ^ (1 - α) * (N : ℝ) ^ (lambda1 b₁ d₁ * t) =
      (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  calc (2 * b₀ * γ / lambda0 b₀ d₀ * (N : ℝ) ^ (1 - α)) *
          (ω * lambda0 b₀ d₀ / (lambda1 b₁ d₁ + lambda0 b₀ d₀) * sfsShapeIntegral b₁ d₁ i *
            (N : ℝ) ^ (lambda1 b₁ d₁ * t))
      = ((2 * b₀ * γ / lambda0 b₀ d₀) *
          (ω * lambda0 b₀ d₀ / (lambda1 b₁ d₁ + lambda0 b₀ d₀) * sfsShapeIntegral b₁ d₁ i)) *
          ((N : ℝ) ^ (1 - α) * (N : ℝ) ^ (lambda1 b₁ d₁ * t)) := by ring
    _ = (sfsShapeIntegral b₁ d₁ i * (2 * b₀ * γ * ω / (lambda1 b₁ d₁ + lambda0 b₀ d₀))) *
          (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α) := by
        rw [hpow]; congr 1; field_simp [hlam0.ne', (add_pos hlam1 hlam0).ne']
    _ = _ := by ring

/-- Asymptotic product decomposition `\label{eq:decomposition}` (`main.tex:847-850`). -/
theorem cor_eq_decomposition {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α)
    {t : ℝ} (ht : 0 < t) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2)
    {i : ℕ} (hi : 1 ≤ i) :
    (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig, (popSFSResistant ωs i (timeScale t N) : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ (2 * b₀ * γ / lambda0 b₀ d₀ * (N : ℝ) ^ (1 - α)) *
        (ω * lambda0 b₀ d₀ / (lambda1 b₁ d₁ + lambda0 b₀ d₀) * sfsShapeIntegral b₁ d₁ i *
          (N : ℝ) ^ (lambda1 b₁ d₁ * t)) := by
  refine (lemma_Sbieq hb₀ hd₀ hd₁ hb₁ hω hγ hα ht ν hν_int hν_mean hi).congr_right
    (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  dsimp only
  rw [eq_decomposition hd₀ hb₁ i hN]
  congr 2; ring

/-! ### 2. Boundary `t = 0` disproofs for Theorems 2.1 and 2.2 -/

private lemma ae_pos_root_sensHoldingTime {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (γ_N : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∀ᵐ η ∂sensTreeMeasure b₀ d₀ γ_N ν, 0 < sensHoldingTime η [] := by
  have hden : 0 < b₀ + d₀ := by linarith
  have hprob_exp : IsProbabilityMeasure
      (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1) := by
    simp only [hden, ↓reduceIte]; exact isProbabilityMeasure_expMeasure hden
  have hmap : (sensTreeMeasure b₀ d₀ γ_N ν).map (fun η : SensTreeConfig ↦ (η []).1) =
      expMeasure (b₀ + d₀) := by
    have hm1 : Measurable fun η : SensTreeConfig ↦ η [] := measurable_pi_apply []
    rw [show (fun η : SensTreeConfig ↦ (η []).1) = Prod.fst ∘ fun η ↦ η [] from rfl,
      ← Measure.map_map measurable_fst hm1, sensTreeMeasure_def,
      Measure.infinitePi_map_eval _ [], sensVertexMeasure_def, Measure.map_fst_prod,
      measure_univ, one_smul]
    simp [hden]
  have hm : Measurable (fun η : SensTreeConfig ↦ (η []).1) :=
    measurable_fst.comp (measurable_pi_apply [])
  have hae : ∀ᵐ η ∂sensTreeMeasure b₀ d₀ γ_N ν, 0 < (η []).1 := by
    rw [ae_iff, show {η : SensTreeConfig | ¬ 0 < (η []).1} =
        (fun η : SensTreeConfig ↦ (η []).1) ⁻¹' (Set.Ioi 0)ᶜ by ext η; simp,
      ← Measure.map_apply hm measurableSet_Ioi.compl, hmap,
      show (Set.Ioi (0 : ℝ))ᶜ = {x | ¬ 0 < x} from rfl, ← ae_iff]
    exact TauCeti.Probability.ae_pos_expMeasure (b₀ + d₀)
  exact hae.mono fun η hη ↦ by rw [sensHoldingTime_def, max_eq_right hη.le]; exact hη

private lemma ctNeutralSFS_of_neg {ω : List ℕ → ℝ × Bool × ℕ} {i : ℕ} {T : ℝ} (hT : T < 0) :
    ctNeutralSFS ω i T = 0 := by
  by_cases hfin : (ctBornSet ω T).Finite
  · rw [ctNeutralSFS_of_finite hfin]; refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_ctBornSet_iff] at hv
    linarith [ctBirthTime_nonneg ω v]
  · exact ctNeutralSFS_of_infinite hfin i

private lemma sfs_zero_at_zero_of_pos_root {ω : RescueConfig} (hpos : 0 < sensHoldingTime ω.1 [])
    (i : ℕ) : sfsResistantCell ω i 0 = 0 ∧ sfsSensitiveCell ω i 0 = 0 := by
  have hbirth : ∀ {u : List ℕ}, u ≠ [] → 0 < sensBirthTime ω.1 u := by
    intro u hne; cases u with
    | nil => exact absurd rfl hne
    | cons j w => rw [sensBirthTime_cons]; linarith [sensBirthTime_nonneg (sensShift [j] ω.1) w]
  constructor
  · by_cases hfin : (ancestralResistantSet ω.1).Finite
    · rw [sfsResistantCell_of_finite hfin]; refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : u ≠ [] := by
        intro h0; subst h0
        have hm := hfin.mem_toFinset.mp hu
        rw [mem_ancestralResistantSet_iff, ancestralResistant_nil] at hm; simp at hm
      exact ctNeutralSFS_of_neg (sub_neg.mpr (hbirth hne))
    · exact sfsResistantCell_of_infinite hfin i 0
  · by_cases hfin : (sensBranchSet ω.1).Finite
    · rw [sfsSensitiveCell_of_finite hfin]; refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [Finset.mem_filter] at hw
      have hle := hw.2.2.1
      exfalso; linarith [hbirth hw.2.1]
    · exact sfsSensitiveCell_of_infinite hfin i 0

private lemma ae_popSFS_all_zero_at_zero {b₀ d₀ b₁ d₁ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (N : ℕ) :
    ∀ᵐ ωs : Fin N → RescueConfig ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N,
      ∀ i : ℕ, popSFS ωs i (timeScale 0 N) = 0 := by
  have hcell : ∀ᵐ ω_c : RescueConfig ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν,
      0 < sensHoldingTime ω_c.1 [] := by
    have hmp : MeasurePreserving (Prod.fst : RescueConfig → SensTreeConfig)
        (rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) (sensTreeMeasure b₀ d₀ γ_N ν) :=
      ⟨measurable_fst, by rw [rescueCellMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩
    exact hmp.quasiMeasurePreserving.ae (ae_pos_root_sensHoldingTime hb₀ hd₀ γ_N ν)
  have hpop : ∀ᵐ ωs : Fin N → RescueConfig ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N,
      ∀ j : Fin N, 0 < sensHoldingTime (ωs j).1 [] := ae_all_iff.mpr fun j ↦ by
    have hmp : MeasurePreserving (fun ωs : Fin N → RescueConfig ↦ ωs j)
        (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) (rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) := by
      rw [rescuePopMeasure_def]; exact measurePreserving_eval _ j
    exact hmp.quasiMeasurePreserving.ae hcell
  refine hpop.mono fun ωs h i ↦ ?_
  rw [timeScale_apply, zero_mul, popSFS_apply, popSFSResistant_apply, popSFSSensitive_apply,
    Finset.sum_eq_zero fun k _ ↦ (sfs_zero_at_zero_of_pos_root (h k) i).1,
    Finset.sum_eq_zero fun k _ ↦ (sfs_zero_at_zero_of_pos_root (h k) i).2, zero_add]

private lemma not_isEquivalent_zero_of_pos_mul_rpow {C e : ℝ} (hC : 0 < C) :
    ¬ ((fun _ : ℕ ↦ (0 : ℝ)) ~[atTop] fun N : ℕ ↦ C * (N : ℝ) ^ e) := by
  intro heq
  have hne : ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ e ≠ 0 :=
    (eventually_ge_atTop 1).mono fun N hN ↦
      (mul_pos hC (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) e)).ne'
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  simp only [Pi.div_def, zero_div] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Errata disproof for Theorem 2.1 (`\label{mainth}`, `main.tex:162`) at `t = 0`:
`popSFS ωs i (timeScale 0 N) = 0` almost surely (so its expectation is `0` for all `N`),
whereas the right-hand side `I(i) (2 b₀ γ ω / (λ₁ + λ₀)) N^{1 - α}` has a positive prefactor. -/
theorem theorem_mainth_zero_t_disproof {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {i : ℕ} (hi : 1 ≤ i) :
    ¬ ((fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig, (popSFS ωs i (timeScale 0 N) : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
        fun N : ℕ ↦ sfsShapeIntegral b₁ d₁ i *
          (2 * b₀ * γ * ω / (lambda1 b₁ d₁ + lambda0 b₀ d₀)) *
          (N : ℝ) ^ (lambda1 b₁ d₁ * 0 + 1 - α)) := by
  have hlam0 := lambda0_pos hd₀; have hlam1 := lambda1_pos hb₁
  have hI := sfsShapeIntegral_pos hd₁ hb₁ hi
  have hC : 0 < sfsShapeIntegral b₁ d₁ i * (2 * b₀ * γ * ω / (lambda1 b₁ d₁ + lambda0 b₀ d₀)) := by
    positivity
  have hzero : (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig, (popSFS ωs i (timeScale 0 N) : ℝ)
      ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) = fun _ ↦ (0 : ℝ) := funext fun N ↦ by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_popSFS_all_zero_at_zero hb₀ hd₀ ν N] with ωs h0
    have hi0 := h0 i
    rw [timeScale_apply, zero_mul] at hi0 ⊢
    rw [hi0, Nat.cast_zero, Pi.zero_apply]
  rw [hzero]
  exact not_isEquivalent_zero_of_pos_mul_rpow hC

/-- Errata disproof for Theorem 2.2 (`\label{mainth2}`, `main.tex:179, 183`) at `t = 0`:
`popSFSInterval ωs (lambda1 b₁ d₁) (timeScale 0 N) x₁ x₂ = 0` almost surely (so its expectation is
`0` for all `N`), whereas the asymptotic coefficient `b₀ γ ω λ₁ (J(x₁) - J(x₂))` is positive. -/
theorem theorem_mainth2_zero_t_disproof {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ¬ ((fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
          (popSFSInterval ωs (lambda1 b₁ d₁) (timeScale 0 N) x₁ x₂ : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
        fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ *
          (totalLargeKernelENN b₀ d₀ b₁ d₁ x₁ - totalLargeKernelENN b₀ d₀ b₁ d₁ x₂) *
          (N : ℝ) ^ (1 - α)) := by
  have hlam1 := lambda1_pos hb₁
  have hJ := totalLargeKernelENN_sub_pos hb₀ hd₀ hd₁ hb₁ hx₁ hx₁₂
  have hC : 0 < b₀ * γ * ω * lambda1 b₁ d₁ *
      (totalLargeKernelENN b₀ d₀ b₁ d₁ x₁ - totalLargeKernelENN b₀ d₀ b₁ d₁ x₂) := by positivity
  have hzero : (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
      (popSFSInterval ωs (lambda1 b₁ d₁) (timeScale 0 N) x₁ x₂ : ℝ)
      ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) = fun _ ↦ (0 : ℝ) := funext fun N ↦ by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_popSFS_all_zero_at_zero hb₀ hd₀ ν N] with ωs h0
    have hzero' : ∀ i, popSFS ωs i 0 = 0 := fun i ↦ by
      have hi := h0 i; rwa [timeScale_apply, zero_mul] at hi
    rw [timeScale_apply, zero_mul, popSFSInterval_apply]
    simp only [hzero', ite_self, tsum_zero, Nat.cast_zero, Pi.zero_apply]
  rw [hzero]
  exact not_isEquivalent_zero_of_pos_mul_rpow hC

/-! ### 3. Literal `K` sign erratum in Theorem 2.2 (`main.tex:186, 190`) -/

/-- Errata disproof for Theorem 2.2 (`\label{mainth2}`, `main.tex:186`) when `J(x)` is evaluated
with the literal signed `\label{def:K}` integral (`main.tex:190`) instead of `resistantLargeKernel`:
because `K_lit = -K`, the literal prefactor strictly disagrees with the repaired prefactor under
all standing hypotheses. -/
theorem theorem_mainth2_K_literal_disproof {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α)
    {t : ℝ} (ht : 0 < t) {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) :
    ¬ ((fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
          (popSFSInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
        fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ *
          ((resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x₁ +
              sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₁) -
            (resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x₂ +
              sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₂)) * (N : ℝ) ^ (1 - α)) := by
  intro h_lit
  have h_true := theorem_mainth2 hb₀ hd₀ hd₁ hb₁ hω hγ hα ht hx₁ hx₁₂ ν hν_int hν_mean
  have hlam1 := lambda1_pos hb₁
  have hKdiff := resistantLargeKernelENN_sub_pos hd₀ hd₁ hb₁ hx₁ hx₁₂
  have hJdiff := totalLargeKernelENN_sub_pos hb₀ hd₀ hd₁ hb₁ hx₁ hx₁₂
  let C_true := b₀ * γ * ω * lambda1 b₁ d₁ *
    (totalLargeKernelENN b₀ d₀ b₁ d₁ x₁ - totalLargeKernelENN b₀ d₀ b₁ d₁ x₂)
  let C_lit := b₀ * γ * ω * lambda1 b₁ d₁ *
    ((resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x₁ + sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₁) -
      (resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x₂ + sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₂))
  have hCtrue : 0 < C_true := by dsimp [C_true]; positivity
  have heq : (fun N : ℕ ↦ C_lit * (N : ℝ) ^ (1 - α)) ~[atTop]
      fun N : ℕ ↦ C_true * (N : ℝ) ^ (1 - α) := h_lit.symm.trans h_true
  have hne : ∀ᶠ N : ℕ in atTop, C_true * (N : ℝ) ^ (1 - α) ≠ 0 :=
    (eventually_ge_atTop 1).mono fun N hN ↦
      (mul_pos hCtrue (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)).ne'
  have htend : Tendsto (fun _ : ℕ ↦ C_lit / C_true) atTop (𝓝 1) := by
    refine ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hpow : (N : ℝ) ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).ne'
    dsimp only [Pi.div_apply]; field_simp [hpow, hCtrue.ne']
  have hCeq : C_lit = C_true :=
    div_eq_one_iff_eq hCtrue.ne' |>.mp (tendsto_nhds_unique tendsto_const_nhds htend)
  have hdiff_pos : 0 < C_true - C_lit := by
    rw [show C_true - C_lit = 2 * b₀ * γ * ω * lambda1 b₁ d₁ *
        (resistantLargeKernelENN b₀ d₀ b₁ d₁ x₁ - resistantLargeKernelENN b₀ d₀ b₁ d₁ x₂) by
      dsimp only [C_true, C_lit]
      rw [totalLargeKernelENN_eq_add, totalLargeKernelENN_eq_add,
        resistantLargeKernelLiteralENN_eq_neg, resistantLargeKernelLiteralENN_eq_neg]; ring]
    positivity
  linarith

private lemma integral_exp_mul_exp_neg_mul_exp {x : ℝ} (hx : 0 < x) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (10 * s) * Real.exp (-x * Real.exp (10 * s)) =
      Real.exp (-x) / (10 * x) := by
  let g : ℝ → ℝ := fun s ↦ -(1 / (10 * x)) * Real.exp (-x * Real.exp (10 * s))
  have hd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (Real.exp (10 * s) * Real.exp (-x * Real.exp (10 * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ -x * Real.exp (10 * u)) (-10 * x * Real.exp (10 * s)) s := by
      have he : HasDerivAt (fun u : ℝ ↦ Real.exp (10 * u)) (10 * Real.exp (10 * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (10 : ℝ)).exp
      convert he.const_mul (-x) using 1; ring
    convert (h1.exp.const_mul (-(1 / (10 * x)))) using 1
    field_simp [hx.ne']
  have hpos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (10 * s) * Real.exp (-x * Real.exp (10 * s)) :=
    fun _ _ ↦ by positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have htop : Tendsto (fun s : ℝ ↦ x * Real.exp (10 * s)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 10))).const_mul_atTop hx
    have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop).const_mul (-(1 / (10 * x)))
    rw [mul_zero] at h0
    refine h0.congr fun s ↦ by dsimp [g]; ring_nf
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim
  simpa [g, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hres

private lemma sensitiveLargeKernel_witness_le :
    sensitiveLargeKernel (1 / 2) (3 / 2) 10 0 (1 / 100000) ≤ 1 / 5 := by
  have hint_upper : ∫ s in Set.Ioi (0 : ℝ), (1 + s) * Real.exp (-s) = 2 := by
    let g : ℝ → ℝ := fun x ↦ -(2 + x) * Real.exp (-x)
    have hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g ((1 + s) * Real.exp (-s)) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ ↦ -(2 + x)) (-1) s :=
        ((hasDerivAt_id' s).const_add 2).neg
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
        simpa using ((hasDerivAt_id' s).neg).exp
      convert h1.mul h2 using 1; ring
    have hpos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 + s) * Real.exp (-s) := fun s hs ↦ by
      have : (0 : ℝ) < s := hs; positivity
    have hlim : Tendsto g atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ (-2 : ℝ) * Real.exp (-x)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (-2))
      have h1 : Tendsto (fun x : ℝ ↦ -(x ^ 1 * Real.exp (-x))) atTop (𝓝 0) := by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
      simpa only [add_zero] using (h0.add h1).congr fun x ↦ by dsimp [g]; ring
    have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim
    simpa [g] using hres
  have hint_dom : IntegrableOn (fun s : ℝ ↦ (1 + s) * Real.exp (-s)) (Set.Ioi 0) := by
    simpa using integrableOn_one_add_mul_exp_neg (a := 1) (c := 1) zero_le_one one_pos
  have hint_le : ∫ s in Set.Ioi (0 : ℝ), (1 + 2 * (1 / 2) * s) *
      Real.exp (-lambda0 (1 / 2) (3 / 2) * s) *
      Real.exp (-(1 / 100000) * (lambda1 10 0 / 10) * Real.exp (lambda1 10 0 * s)) ≤ 2 := by
    refine le_trans (setIntegral_mono_on
      (integrableOn_sensitiveLargeIntegrand (b₀ := 1 / 2) (d₀ := 3 / 2) (b₁ := 10) (d₁ := 0)
        (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num))
      hint_dom measurableSet_Ioi fun s hs ↦ ?_) hint_upper.le
    have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
    have hlam0 : lambda0 (1 / 2) (3 / 2) = 1 := by norm_num [lambda0_apply]
    have hlam1 : lambda1 10 0 = 10 := by norm_num [lambda1_apply]
    have hexp_le : Real.exp (-(1 / 100000) * (lambda1 10 0 / 10) *
        Real.exp (lambda1 10 0 * s)) ≤ 1 := by
      rw [hlam1]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le)
    rw [hlam0, show 1 + 2 * (1 / 2) * s = 1 + s by ring, show (-1 : ℝ) * s = -s by ring]
    exact mul_le_of_le_one_right (by positivity) hexp_le
  rw [sensitiveLargeKernel_apply]; linarith

private lemma resistantLargeKernel_witness_gt :
    1000 < resistantLargeKernel (1 / 2) (3 / 2) 10 0 (1 / 100000) := by
  have hlam0 : lambda0 (1 / 2) (3 / 2) = 1 := by norm_num [lambda0_apply]
  have hlam1 : lambda1 10 0 = 10 := by norm_num [lambda1_apply]
  have hf1 : IntegrableOn (fun s : ℝ ↦
      (1 - Real.exp (-(lambda1 10 0 + lambda0 (1 / 2) (3 / 2)) * s)) *
      Real.exp (lambda1 10 0 * s) *
      Real.exp (-(1 / 100000) * (lambda1 10 0 / 10) * Real.exp (lambda1 10 0 * s)))
      (Set.Ioi 0) :=
    integrableOn_resistantLargeIntegrand (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hf2 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 one_pos).congr_fun (fun s _ ↦ by simp) measurableSet_Ioi
  have hf3 : IntegrableOn (fun s : ℝ ↦ Real.exp (10 * s) *
      Real.exp (-(1 / 100000) * Real.exp (10 * s))) (Set.Ioi 0) := by
    simpa [one_mul] using integrableOn_exp_mul_exp_neg_mul_exp (m := 1) (lam := 10)
      (c := 1 / 100000) zero_le_one (by norm_num) (by norm_num)
  have hmono : ∫ s in Set.Ioi (0 : ℝ), Real.exp (10 * s) *
        Real.exp (-(1 / 100000) * Real.exp (10 * s)) ≤
      ∫ s in Set.Ioi (0 : ℝ),
        ((1 - Real.exp (-(lambda1 10 0 + lambda0 (1 / 2) (3 / 2)) * s)) *
            Real.exp (lambda1 10 0 * s) *
            Real.exp (-(1 / 100000) * (lambda1 10 0 / 10) * Real.exp (lambda1 10 0 * s)) +
          Real.exp (-s)) := by
    refine setIntegral_mono_on hf3 (hf1.add hf2) measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
    rw [hlam0, hlam1, show (10 : ℝ) / 10 = 1 by norm_num, mul_one]
    have hexp_le1 : Real.exp (-(1 / 100000) * Real.exp (10 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le)
    have hsplit : Real.exp (-(10 + 1) * s) * Real.exp (10 * s) = Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hle_sub : Real.exp (-s) * Real.exp (-(1 / 100000) * Real.exp (10 * s)) ≤ Real.exp (-s) :=
      mul_le_of_le_one_right (Real.exp_pos _).le hexp_le1
    have hid : (1 - Real.exp (-(10 + 1) * s)) * Real.exp (10 * s) *
          Real.exp (-(1 / 100000) * Real.exp (10 * s)) =
        Real.exp (10 * s) * Real.exp (-(1 / 100000) * Real.exp (10 * s)) -
          Real.exp (-s) * Real.exp (-(1 / 100000) * Real.exp (10 * s)) := by
      rw [sub_mul, one_mul, hsplit, sub_mul]
    linarith
  rw [integral_add hf1 hf2, integral_exp_neg_Ioi_zero,
    integral_exp_mul_exp_neg_mul_exp (by norm_num : (0 : ℝ) < 1 / 100000)] at hmono
  have hexp_lb : 1 - (1 / 100000 : ℝ) ≤ Real.exp (-(1 / 100000)) := by
    linarith [Real.add_one_le_exp (-(1 / 100000 : ℝ))]
  have hnum : (99999 / 10 : ℝ) ≤ Real.exp (-(1 / 100000)) / (10 * (1 / 100000)) := by
    have hdiv := div_le_div_of_nonneg_right hexp_lb (by norm_num : (0 : ℝ) ≤ 10 * (1 / 100000))
    norm_num at hdiv ⊢; exact hdiv
  rw [hlam0, hlam1] at hmono
  let I : ℝ := ∫ s in Set.Ioi (0 : ℝ),
    (1 - Real.exp (-(10 + 1) * s)) * Real.exp (10 * s) *
      Real.exp (-(1 / 100000) * (10 / 10) * Real.exp (10 * s))
  have hI : 9998 ≤ I := by change _ ≤ I + 1 at hmono; linarith [hnum]
  rw [resistantLargeKernel_apply, hlam0, hlam1]
  change 1000 < 2 / (1 + 10) * I
  linarith

private lemma resistantLargeKernel_one_lt :
    resistantLargeKernel (1 / 2) (3 / 2) 10 0 1 < 1 := by
  have hlam0 : lambda0 (1 / 2) (3 / 2) = 1 := by norm_num [lambda0_apply]
  have hlam1 : lambda1 10 0 = 10 := by norm_num [lambda1_apply]
  have hf1 := integrableOn_resistantLargeIntegrand (b₀ := 1 / 2) (d₀ := 3 / 2) (b₁ := 10)
    (d₁ := 0) (by norm_num) le_rfl (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have hf3 : IntegrableOn (fun s : ℝ ↦ Real.exp (10 * s) *
      Real.exp (-1 * Real.exp (10 * s))) (Set.Ioi 0) := by
    simpa [one_mul] using integrableOn_exp_mul_exp_neg_mul_exp (m := 1) (lam := 10)
      (c := 1) zero_le_one (by norm_num) one_pos
  have hmono : ∫ s in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(lambda1 10 0 + lambda0 (1 / 2) (3 / 2)) * s)) *
          Real.exp (lambda1 10 0 * s) *
          Real.exp (-1 * (lambda1 10 0 / 10) * Real.exp (lambda1 10 0 * s)) ≤
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (10 * s) * Real.exp (-1 * Real.exp (10 * s)) := by
    refine setIntegral_mono_on hf1 hf3 measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
    rw [hlam0, hlam1, show (10 : ℝ) / 10 = 1 by norm_num, mul_one]
    have hle1 : 1 - Real.exp (-(10 + 1) * s) ≤ 1 := by
      linarith [Real.exp_pos (-(10 + 1) * s)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Real.exp_pos _).le hle1) (Real.exp_pos _).le
  rw [integral_exp_mul_exp_neg_mul_exp one_pos] at hmono
  have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  rw [hlam0, hlam1] at hmono
  rw [resistantLargeKernel_apply, hlam0, hlam1]
  linarith

/-- Explicit parameter witness proving that under the literal `\label{def:K}` integral sign
(`main.tex:190`), the combination `(K_lit(x₁) - K_lit(x₂)) + (L(x₁) - L(x₂))` in Theorem 2.2
can be strictly negative while the true SFS expectation is non-negative. -/
theorem theorem_mainth2_K_literal_negative_sign :
    (resistantLargeKernelLiteral (1 / 2) (3 / 2) 10 0 (1 / 100000) -
        resistantLargeKernelLiteral (1 / 2) (3 / 2) 10 0 1) +
      (sensitiveLargeKernel (1 / 2) (3 / 2) 10 0 (1 / 100000) -
        sensitiveLargeKernel (1 / 2) (3 / 2) 10 0 1) < 0 := by
  have hK1 := resistantLargeKernel_witness_gt
  have hK2 := resistantLargeKernel_one_lt
  have hL1 := sensitiveLargeKernel_witness_le
  have hL2 := sensitiveLargeKernel_pos (b₀ := 1 / 2) (d₀ := 3 / 2) (b₁ := 10) (d₁ := 0)
    (by norm_num) (by norm_num) le_rfl (by norm_num) one_pos
  rw [resistantLargeKernelLiteral_eq_neg, resistantLargeKernelLiteral_eq_neg]
  linarith

/-! ### 4. All-frequency integrability (including `i = 0`) and `i = 0` erratum disproof -/

private def SensFirstThreeEq (η₁ η₂ : SensTreeConfig) : Prop :=
  ∀ v, (η₁ v).1 = (η₂ v).1 ∧ (η₁ v).2.1 = (η₂ v).2.1 ∧ (η₁ v).2.2.1 = (η₂ v).2.2.1

private lemma sensFirstThreeEq_shift {η₁ η₂ : SensTreeConfig} (h : SensFirstThreeEq η₁ η₂)
    (v : List ℕ) : SensFirstThreeEq (sensShift v η₁) (sensShift v η₂) :=
  fun u ↦ by simp only [sensShift_apply]; exact h (v ++ u)

private lemma sensAlive_of_sensFirstThreeEq {η₁ η₂ : SensTreeConfig}
    (h : SensFirstThreeEq η₁ η₂) (u : List ℕ) : sensAlive η₁ u = sensAlive η₂ u := by
  induction u generalizing η₁ η₂ with
  | nil => simp
  | cons i w ih =>
    rw [sensAlive_cons, sensAlive_cons, (h []).2.1, (h []).2.2, ih (sensFirstThreeEq_shift h [i])]

private lemma ancestralResistant_of_sensFirstThreeEq {η₁ η₂ : SensTreeConfig}
    (h : SensFirstThreeEq η₁ η₂) (u : List ℕ) :
    ancestralResistant η₁ u = ancestralResistant η₂ u := by
  cases u with
  | nil => simp
  | cons i w =>
    rw [← List.dropLast_append_getLast (List.cons_ne_nil i w), ancestralResistant_append_singleton,
      ancestralResistant_append_singleton, sensAlive_of_sensFirstThreeEq h, (h _).2.1, (h _).2.2]

private lemma sensBranchSet_of_sensFirstThreeEq {η₁ η₂ : SensTreeConfig}
    (h : SensFirstThreeEq η₁ η₂) : sensBranchSet η₁ = sensBranchSet η₂ := by
  ext u; simp [mem_sensBranchSet_iff, sensOrAncAlive_iff,
    sensAlive_of_sensFirstThreeEq h, ancestralResistant_of_sensFirstThreeEq h]

private abbrev SensHead := ℝ × Bool × (ℕ → Bool)

private noncomputable def sensHeadMeasure (b₀ d₀ γ_N : ℝ) : Measure SensHead :=
  (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1).prod
    ((bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (b₀ / (b₀ + d₀)))).prod
      (Measure.infinitePi fun _ : ℕ ↦
        bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one γ_N)))

private lemma isProbabilityMeasure_sensHeadMeasure (b₀ d₀ γ_N : ℝ) :
    IsProbabilityMeasure (sensHeadMeasure b₀ d₀ γ_N) := by
  dsimp [sensHeadMeasure]; split_ifs with h <;>
    [have := isProbabilityMeasure_expMeasure h; skip] <;> infer_instance

private def vertexSplitEquiv : SensVertex ≃ᵐ SensHead × ℕ where
  toFun x := ((x.1, x.2.1, x.2.2.1), x.2.2.2)
  invFun p := (p.1.1, p.1.2.1, p.1.2.2, p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := show Measurable fun x : SensVertex ↦ ((x.1, x.2.1, x.2.2.1), x.2.2.2) by
    fun_prop
  measurable_invFun := show Measurable fun p : SensHead × ℕ ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2) by
    fun_prop

private lemma sensVertexMeasure_map_vertexSplitEquiv (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) :
    (sensVertexMeasure b₀ d₀ γ_N ν).map vertexSplitEquiv = (sensHeadMeasure b₀ d₀ γ_N).prod ν := by
  have := isProbabilityMeasure_sensHeadMeasure b₀ d₀ γ_N
  have h1 : IsProbabilityMeasure (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1) :=
    by split_ifs with h <;> [exact isProbabilityMeasure_expMeasure h; infer_instance]
  have hsymm : ((sensHeadMeasure b₀ d₀ γ_N).prod ν).map vertexSplitEquiv.symm =
      sensVertexMeasure b₀ d₀ γ_N ν := by
    rw [show (vertexSplitEquiv.symm : SensHead × ℕ → SensVertex) =
        Prod.map id MeasurableEquiv.prodAssoc ∘ MeasurableEquiv.prodAssoc from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), sensHeadMeasure, Measure.prodAssoc_prod,
      ← Measure.map_prod_map _ _ measurable_id MeasurableEquiv.prodAssoc.measurable,
      Measure.map_id, Measure.prodAssoc_prod, sensVertexMeasure_def]
  rw [← hsymm, Measure.map_map vertexSplitEquiv.measurable vertexSplitEquiv.symm.measurable,
    show (vertexSplitEquiv ∘ vertexSplitEquiv.symm : SensHead × ℕ → SensHead × ℕ) = id from
      funext vertexSplitEquiv.apply_symm_apply, Measure.map_id]

private lemma infinitePi_prod_map_fst_snd {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi fun i ↦ (μ i).prod (ν i)).map
        (MeasurableEquiv.arrowProdEquivProdArrow α β ι) =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β ι
  have hsymm : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map e.symm =
      Measure.infinitePi fun i ↦ (μ i).prod (ν i) := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    let Φ (p : (ι → α) × (ι → β)) (i : s) : α × β := (p.1 i, p.2 i)
    have hmap : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map Φ =
        Measure.pi fun i : s ↦ (μ i).prod (ν i) := by
      rw [show Φ = (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘
          Prod.map (Finset.restrict s) (Finset.restrict s) by ext p i <;> rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
      exact (measurePreserving_arrowProdEquivProdArrow α β s _ _).symm.map_eq
    rw [Measure.map_apply e.symm.measurable (.pi s.countable_toSet fun i _ ↦ ht i),
      show e.symm ⁻¹' ((s : Set ι).pi t) = Φ ⁻¹' (Set.univ.pi fun i : s ↦ t i) by
        ext p; simp [e, Φ, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow],
      ← Measure.map_apply (by fun_prop) (.univ_pi fun i : s ↦ ht i), hmap, Measure.pi_pi]
    exact s.prod_coe_sort fun i ↦ ((μ i).prod (ν i)) (t i)
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable]; simp

private lemma lintegral_sensTree_neutralMut_mul {b₀ d₀ γ_N : ℝ} (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (w : List ℕ) {f : ℕ → ℝ≥0∞} (hf : Measurable f)
    {g : SensTreeConfig → ℝ≥0∞} (hg : Measurable g)
    (hg_inv : ∀ η₁ η₂, SensFirstThreeEq η₁ η₂ → g η₁ = g η₂) :
    ∫⁻ η, f (η w).2.2.2 * g η ∂sensTreeMeasure b₀ d₀ γ_N ν =
      (∫⁻ k : ℕ, f k ∂ν) * ∫⁻ η, g η ∂sensTreeMeasure b₀ d₀ γ_N ν := by
  let μH := sensHeadMeasure b₀ d₀ γ_N
  have := isProbabilityMeasure_sensHeadMeasure b₀ d₀ γ_N
  let ePi := MeasurableEquiv.piCongrRight fun _ : List ℕ ↦ vertexSplitEquiv
  let eArr := MeasurableEquiv.arrowProdEquivProdArrow SensHead ℕ (List ℕ)
  let eTree : SensTreeConfig ≃ᵐ (List ℕ → SensHead) × (List ℕ → ℕ) := ePi.trans eArr
  have hm_ePi : (sensTreeMeasure b₀ d₀ γ_N ν).map ePi =
      Measure.infinitePi fun _ : List ℕ ↦ μH.prod ν := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.map_apply ePi.measurable (.pi s.countable_toSet fun i _ ↦ ht i),
      show ePi ⁻¹' ((s : Set (List ℕ)).pi t) = (s : Set (List ℕ)).pi fun i ↦
        vertexSplitEquiv ⁻¹' t i by ext; exact forall₂_congr fun _ _ ↦ Iff.rfl,
      sensTreeMeasure_def, Measure.infinitePi_pi _ (fun i _ ↦ vertexSplitEquiv.measurable (ht i))]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← Measure.map_apply vertexSplitEquiv.measurable (ht i),
        sensVertexMeasure_map_vertexSplitEquiv]
  have hmap_tree : (sensTreeMeasure b₀ d₀ γ_N ν).map eTree =
      (Measure.infinitePi fun _ : List ℕ ↦ μH).prod (Measure.infinitePi fun _ : List ℕ ↦ ν) := by
    rw [show (eTree : SensTreeConfig → _) = eArr ∘ ePi from rfl,
      ← Measure.map_map eArr.measurable ePi.measurable, hm_ePi,
      infinitePi_prod_map_fst_snd (fun _ : List ℕ ↦ μH) (fun _ : List ℕ ↦ ν)]
  let g₀ (h : List ℕ → SensHead) : ℝ≥0∞ := g fun v ↦ ((h v).1, (h v).2.1, (h v).2.2, 0)
  have hm_g₀ : Measurable g₀ := hg.comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  have hg_eq (η : SensTreeConfig) : g η = g₀ (eTree η).1 := hg_inv η _ (fun _ ↦ ⟨rfl, rfl, rfl⟩)
  have hm_prod : Measurable fun p : (List ℕ → SensHead) × (List ℕ → ℕ) ↦ f (p.2 w) * g₀ p.1 :=
    (hf.comp (by fun_prop)).mul (hm_g₀.comp measurable_fst)
  have hm1 : Measurable fun p : (List ℕ → SensHead) × (List ℕ → ℕ) ↦ g₀ p.1 :=
    hm_g₀.comp measurable_fst
  have hR : ∫⁻ η, g η ∂sensTreeMeasure b₀ d₀ γ_N ν =
      ∫⁻ h : List ℕ → SensHead, g₀ h ∂Measure.infinitePi fun _ ↦ μH := by
    rw [show g = fun η ↦ g₀ (eTree η).1 from funext hg_eq,
      ← lintegral_map hm1 eTree.measurable, hmap_tree, lintegral_prod _ hm1.aemeasurable]; simp
  rw [hR, show (fun η ↦ f (η w).2.2.2 * g η) = fun η ↦ f ((eTree η).2 w) * g₀ (eTree η).1 from
      funext fun η ↦ by rw [← hg_eq η]; rfl,
    ← lintegral_map hm_prod eTree.measurable, hmap_tree, lintegral_prod _ hm_prod.aemeasurable]
  have hm_fw : Measurable fun m : List ℕ → ℕ ↦ f (m w) := hf.comp (measurable_pi_apply w)
  have h_in (h : List ℕ → SensHead) :
      (∫⁻ m : List ℕ → ℕ, f (m w) * g₀ h ∂Measure.infinitePi fun _ ↦ ν) =
        (∫⁻ k : ℕ, f k ∂ν) * g₀ h := by
    rw [lintegral_mul_const (g₀ h) hm_fw,
      show (∫⁻ m : List ℕ → ℕ, f (m w) ∂Measure.infinitePi fun _ ↦ ν) =
        ∫⁻ k : ℕ, f k ∂(Measure.infinitePi fun _ : List ℕ ↦ ν).map (Function.eval w) from
        (lintegral_map hf (measurable_pi_apply w)).symm, Measure.infinitePi_map_eval]
  simp_rw [h_in]; exact lintegral_const_mul _ hm_g₀

private lemma measurableSet_mem_sensBranchSet' (w : List ℕ) :
    MeasurableSet {η : SensTreeConfig | w ∈ sensBranchSet η} := by
  rw [show {η : SensTreeConfig | w ∈ sensBranchSet η} =
    {η | sensAlive η w = true} ∪ {η | ancestralResistant η w = true} by
    ext η; simp [mem_sensBranchSet_iff, sensOrAncAlive_iff]]
  exact (measurable_sensAlive w (.singleton true)).union
    (measurable_ancestralResistant w (.singleton true))

private lemma measurableSet_finite_sensBranchSet :
    MeasurableSet {η : SensTreeConfig | (sensBranchSet η).Finite} := by
  rw [show {η : SensTreeConfig | (sensBranchSet η).Finite} =
      ⋃ s : Finset (List ℕ), ⋂ u : List ℕ,
        if u ∈ s then {η | u ∈ sensBranchSet η} else {η | u ∈ sensBranchSet η}ᶜ by
    ext η; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    refine ⟨fun h ↦ ⟨h.toFinset, fun u ↦ ?_⟩, fun ⟨s, hs⟩ ↦ s.finite_toSet.subset fun u hu ↦ ?_⟩
    · split_ifs with hu; exacts [h.mem_toFinset.mp hu, fun h' ↦ hu (h.mem_toFinset.mpr h')]
    · have h := hs u; split_ifs at h with hus; exacts [hus, absurd hu h]]
  exact .iUnion fun _ ↦ .iInter fun u ↦ by
    split_ifs
    exacts [measurableSet_mem_sensBranchSet' u, (measurableSet_mem_sensBranchSet' u).compl]

private lemma measurable_ulamHarrisAlive' (u : List ℕ) :
    Measurable fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω u := by
  induction u with
  | nil => simp [ulamHarrisAlive_nil]
  | cons i w ih =>
    simp_rw [ulamHarrisAlive_cons]
    have hdec : Measurable fun ω : List ℕ → ℕ ↦ decide (i < ω []) :=
      (measurable_of_countable fun k : ℕ ↦ decide (i < k)).comp (measurable_pi_apply [])
    exact (measurable_of_countable fun p : Bool × Bool ↦ p.1 && p.2).comp
      (hdec.prodMk (ih.comp (measurable_ulamHarrisShift [i])))

private lemma ulamHarrisAliveSet_of_nil_eq_zero {ω : List ℕ → ℕ} (h0 : ω [] = 0) :
    ulamHarrisAliveSet ω = {[]} := by
  ext u; rw [mem_ulamHarrisAliveSet_iff, mem_singleton_iff]
  cases u <;> simp [ulamHarrisAlive_cons, h0]

private lemma ulamHarrisAliveSet_of_nil_eq_two {ω : List ℕ → ℕ} (h2 : ω [] = 2) :
    ulamHarrisAliveSet ω = insert []
      ((List.cons 0 '' ulamHarrisAliveSet (ulamHarrisShift [0] ω)) ∪
        (List.cons 1 '' ulamHarrisAliveSet (ulamHarrisShift [1] ω))) := by
  ext u
  rw [mem_ulamHarrisAliveSet_iff, mem_insert_iff, mem_union, mem_image, mem_image]
  cases u with
  | nil => simp [ulamHarrisAlive_nil]
  | cons i v =>
    simp only [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq, false_or,
      List.cons.injEq, h2]
    refine ⟨fun ⟨hi2, hv⟩ ↦ ?_, ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact Or.inl ⟨v, mem_ulamHarrisAliveSet_iff.mpr hv, rfl, rfl⟩
      · exact Or.inr ⟨v, mem_ulamHarrisAliveSet_iff.mpr hv, rfl, rfl⟩
    · rintro (⟨_, hv, rfl, rfl⟩ | ⟨_, hv, rfl, rfl⟩)
      · exact ⟨by decide, mem_ulamHarrisAliveSet_iff.mp hv⟩
      · exact ⟨by decide, mem_ulamHarrisAliveSet_iff.mp hv⟩

private lemma finite_ulamHarrisAliveSet_shift_of_two {ω : List ℕ → ℕ}
    (hfin : (ulamHarrisAliveSet ω).Finite) (h2 : ω [] = 2) {i : ℕ} (hi : i < 2) :
    (ulamHarrisAliveSet (ulamHarrisShift [i] ω)).Finite := by
  refine Finite.of_finite_image (f := List.cons i) (hfin.subset ?_) List.cons_injective.injOn
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq, h2]
  exact ⟨hi, mem_ulamHarrisAliveSet_iff.mp hv⟩

private lemma ulamHarrisAliveSet_ncard_add_one_eq_two_mul_leafCount {ω : List ℕ → ℕ}
    (hbin : ∀ u, ω u = 0 ∨ ω u = 2) (hfin : (ulamHarrisAliveSet ω).Finite) :
    (ulamHarrisAliveSet ω).ncard + 1 = 2 * ulamHarrisLeafCount ω := by
  induction hn : (ulamHarrisAliveSet ω).ncard using Nat.strong_induction_on generalizing ω with
  | ind n ih =>
    rcases hbin [] with h0 | h2
    · rw [← hn, ulamHarrisAliveSet_of_nil_eq_zero h0, Set.ncard_singleton,
        ulamHarrisLeafCount_of_nil_eq_zero h0]
    · have hf0 := finite_ulamHarrisAliveSet_shift_of_two hfin h2 (by decide : (0 : ℕ) < 2)
      have hf1 := finite_ulamHarrisAliveSet_shift_of_two hfin h2 (by decide : (1 : ℕ) < 2)
      let S0 := List.cons 0 '' ulamHarrisAliveSet (ulamHarrisShift [0] ω)
      let S1 := List.cons 1 '' ulamHarrisAliveSet (ulamHarrisShift [1] ω)
      have hfS0 : S0.Finite := hf0.image _
      have hfS1 : S1.Finite := hf1.image _
      have hdisj : Disjoint S0 S1 := Set.disjoint_left.mpr fun w hw0 hw1 ↦ by
        rcases hw0 with ⟨_, _, rfl⟩; rcases hw1 with ⟨_, _, heq⟩; cases heq
      have hnot : ([] : List ℕ) ∉ S0 ∪ S1 := by
        rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
      have hnc : (ulamHarrisAliveSet ω).ncard =
          1 + (ulamHarrisAliveSet (ulamHarrisShift [0] ω)).ncard +
            (ulamHarrisAliveSet (ulamHarrisShift [1] ω)).ncard := by
        rw [ulamHarrisAliveSet_of_nil_eq_two h2, Set.ncard_insert_of_notMem hnot (hfS0.union hfS1),
          Set.ncard_union_eq hdisj hfS0 hfS1, Set.ncard_image_of_injective _ List.cons_injective,
          Set.ncard_image_of_injective _ List.cons_injective]
        omega
      have ih0 := ih (ulamHarrisAliveSet (ulamHarrisShift [0] ω)).ncard (by omega)
        (ω := ulamHarrisShift [0] ω) (fun u ↦ hbin ([0] ++ u)) hf0 rfl
      have ih1 := ih (ulamHarrisAliveSet (ulamHarrisShift [1] ω)).ncard (by omega)
        (ω := ulamHarrisShift [1] ω) (fun u ↦ hbin ([1] ++ u)) hf1 rfl
      have hl : ulamHarrisLeafCount ω =
          ulamHarrisLeafCount (ulamHarrisShift [0] ω) +
            ulamHarrisLeafCount (ulamHarrisShift [1] ω) := by
        rw [ulamHarrisLeafCount_eq_sum_ulamHarrisShift hfin (by omega), h2, Finset.sum_range_succ,
          Finset.sum_range_one]
      omega

private lemma lintegral_ulamHarrisLeafCount_markedBinaryGWMeasure {p : ℝ} (β : ℝ)
    (hp : p ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    ∫⁻ ωm, (ulamHarrisLeafCount ωm.1 : ℝ≥0∞) ∂markedBinaryGWMeasure p β < ⊤ := by
  have hfst : (markedBinaryGWMeasure p β).map Prod.fst =
      (markedBinaryGWMeasure p 1).map Prod.fst := by
    simp only [markedBinaryGWMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hm_leaf : Measurable fun ω : List ℕ → ℕ ↦ (ulamHarrisLeafCount ω : ℝ≥0∞) :=
    (measurable_from_nat (α := ℝ≥0∞)).comp measurable_ulamHarrisLeafCount
  have heq1 : ∫⁻ ωm, (ulamHarrisLeafCount ωm.1 : ℝ≥0∞) ∂markedBinaryGWMeasure p β =
      ∫⁻ ωm, (ulamHarrisLeafCount ωm.1 : ℝ≥0∞) ∂markedBinaryGWMeasure p 1 := by
    rw [← lintegral_map hm_leaf measurable_fst, hfst, lintegral_map hm_leaf measurable_fst]
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have := isProbabilityMeasure_binaryOffspringMeasure (sub_nonneg.mpr hp_mem.2) le_rfl
    hp_mem.1 (by ring)
  have hae_mark : ∀ᵐ ωm ∂markedBinaryGWMeasure p 1, ∀ u : List ℕ, ωm.2 u = true := by
    rw [ae_all_iff]; intro u
    rw [ae_iff, show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ¬ ωm.2 u = true} =
        ((fun f : List ℕ → Bool ↦ f u) ∘ Prod.snd) ⁻¹' ({true}ᶜ : Set Bool) by ext; simp,
      ← Measure.map_apply ((measurable_pi_apply u).comp measurable_snd)
        (measurableSet_singleton true).compl,
      ← Measure.map_map (measurable_pi_apply u) measurable_snd,
      markedBinaryGWMeasure_of_mem_Icc hp_mem h1_mem, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.infinitePi_map_eval]
    have hu1 : (⟨1, h1_mem⟩ : unitInterval) = 1 := by ext; rfl
    rw [hu1, show ({true}ᶜ : Set Bool) = {false} by ext b; cases b <;> simp,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by decide) rfl]
    simp
  have hae_eq : (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ (ulamHarrisLeafCount ωm.1 : ℝ≥0∞)) =ᵐ[
      markedBinaryGWMeasure p 1] fun ωm ↦ (markedLeafCount ωm : ℝ≥0∞) := by
    filter_upwards [hae_mark] with ωm h
    have hset : markedLeafSet ωm = ulamHarrisLeafSet ωm.1 := by
      ext u; simp [mem_markedLeafSet_iff, h u]
    rw [ulamHarrisLeafCount_apply, markedLeafCount_apply, hset]
  rw [heq1, lintegral_congr_ae hae_eq]
  have hint := (integrable_markedLeafCount_markedBinaryGWMeasure 1 hp).hasFiniteIntegral
  rw [HasFiniteIntegral] at hint
  simpa [Real.eNorm_natCast] using hint

private lemma measurable_if_finite_ncard {α : Type*} [MeasurableSpace α]
    {S : α → Set (List ℕ)} (hm_mem : ∀ u, MeasurableSet {x | u ∈ S x})
    (hm_fin : MeasurableSet {x | (S x).Finite}) :
    Measurable ({x | (S x).Finite}.indicator fun x ↦ ((S x).ncard : ℝ≥0∞)) := by
  have heq : ({x | (S x).Finite}.indicator fun x ↦ ((S x).ncard : ℝ≥0∞)) =
      {x | (S x).Finite}.indicator fun x ↦
        ∑' u : List ℕ, {x' | u ∈ S x'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    ext x; by_cases hfin : (S x).Finite
    · have hmem : x ∈ {x' | (S x').Finite} := hfin
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
        tsum_eq_sum (s := hfin.toFinset) fun u hu ↦
          Set.indicator_of_notMem (by simpa [hfin.mem_toFinset] using hu) _,
        Finset.sum_congr rfl fun u hu ↦ Set.indicator_of_mem
          (show x ∈ {x' | u ∈ S x'} from hfin.mem_toFinset.mp hu) _,
        Finset.sum_const, nsmul_one, Set.ncard_eq_toFinset_card _ hfin]
    · have hnmem : x ∉ {x' | (S x').Finite} := hfin
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem]
  rw [heq]
  exact (Measurable.tsum fun u ↦ measurable_const.indicator (hm_mem u)).indicator hm_fin

private lemma lintegral_sensBranchSet_ncard_lt_top {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∫⁻ η : SensTreeConfig, {η' | (sensBranchSet η').Finite}.indicator
        (fun η' ↦ ((sensBranchSet η').ncard : ℝ≥0∞)) η ∂sensTreeMeasure b₀ d₀ γ_N ν < ⊤ := by
  let S := sensTreeMeasure b₀ d₀ γ_N ν
  let A := auxMarkMeasure (leafMarkProb b₀ d₀ γ_N)
  let M := markedBinaryGWMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N)
  let E : Set SensTreeConfig := {η | (η []).2.1 = true}
  let φ : SensTreeConfig → ℝ≥0∞ :=
    {η | (sensBranchSet η).Finite}.indicator fun η ↦ ((sensBranchSet η).ncard : ℝ≥0∞)
  have hm_phi : Measurable φ :=
    measurable_if_finite_ncard measurableSet_mem_sensBranchSet' measurableSet_finite_sensBranchSet
  rw [← lintegral_add_compl φ measurableSet_rootDiv]
  have hc_le : ∫⁻ η in Eᶜ, φ η ∂S ≤ 1 := by
    have hle1 : ∀ η ∈ Eᶜ, φ η ≤ 1 := fun η hη ↦ by
      have hf : (η []).2.1 = false := Bool.eq_false_iff.mpr hη
      have hsing : sensBranchSet η = {[]} := by
        ext u; rw [mem_sensBranchSet_iff, mem_singleton_iff, sensOrAncAlive_iff]
        cases u with | nil => simp | cons _ w => cases w <;> simp [hf]
      have hmem : η ∈ {η' : SensTreeConfig | (sensBranchSet η').Finite} := by
        change (sensBranchSet η).Finite; rw [hsing]; exact Set.finite_singleton _
      dsimp only [φ]
      rw [Set.indicator_of_mem hmem, hsing, Set.ncard_singleton, Nat.cast_one]
    refine (setLIntegral_mono' measurableSet_rootDiv.compl hle1).trans ?_
    rw [setLIntegral_one]; exact prob_le_one
  have hpN := divProb_mem_Ioo hb₀ hd₀ hγ
  have hm_leaf : Measurable fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦
      (ulamHarrisLeafCount ωm.1 : ℝ≥0∞) :=
    (measurable_from_nat (α := ℝ≥0∞)).comp (measurable_ulamHarrisLeafCount.comp measurable_fst)
  have hS_E : S E ≠ 0 := sensTreeMeasure_root_divides_ne_zero hb₀ hd₀ ν
  have hM_two : M {ωm | ωm.1 [] = 2} ≠ 0 := gwTree_root_two_ne_zero hb₀ hd₀ hγ
  let ψ : (List ℕ → ℕ) × (List ℕ → Bool) → ℝ≥0∞ :=
    {ωm | (ulamHarrisAliveSet ωm.1).Finite}.indicator fun ωm ↦
      ((ulamHarrisAliveSet ωm.1).ncard : ℝ≥0∞)
  have hm_alive (u : List ℕ) :
      MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | u ∈ ulamHarrisAliveSet ωm.1} := by
    rw [show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | u ∈ ulamHarrisAliveSet ωm.1} =
        (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ulamHarrisAlive ωm.1 u) ⁻¹' {true} by
      ext ωm; simp [mem_ulamHarrisAliveSet_iff]]
    exact ((measurable_ulamHarrisAlive' u).comp measurable_fst) (measurableSet_singleton true)
  have hm_fin_alive :
      MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm.1).Finite} :=
    measurableSet_finite_ulamHarrisAliveSet.preimage measurable_fst
  have hm_psi : Measurable ψ := measurable_if_finite_ncard hm_alive hm_fin_alive
  have he_le : ∫⁻ η in E, φ η ∂S ≤
      2 * (M {ωm | ωm.1 [] = 2})⁻¹ * ∫⁻ ωm, (ulamHarrisLeafCount ωm.1 : ℝ≥0∞) ∂M := by
    have hcond_eq : ∫⁻ η in E, φ η ∂S = S E * ∫⁻ η, φ η ∂(S[|E]) := by
      rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hS_E (measure_ne_top S E), one_mul]
    have hprod_eq : ∫⁻ η, φ η ∂(S[|E]) =
        ∫⁻ p : SensTreeConfig × (List ℕ → Bool), φ p.1 ∂((S[|E]).prod A) := by
      have hm_fst : Measurable fun p : SensTreeConfig × (List ℕ → Bool) ↦ φ p.1 :=
        hm_phi.comp measurable_fst
      rw [lintegral_prod _ hm_fst.aemeasurable]; simp
    have hφ_eq : ∀ p : SensTreeConfig × (List ℕ → Bool),
        φ p.1 = ψ (cellToMarkedTree p.1 p.2) := fun ⟨η, a⟩ ↦ by
      have hset : ulamHarrisAliveSet (cellToMarkedTree η a).1 = sensBranchSet η := by
        ext u; rw [ulamHarrisAlive_cellToMarkedTree_iff, mem_sensBranchSet_iff]
      dsimp only [φ, ψ]; by_cases hfin : (sensBranchSet η).Finite
      · have h1 : η ∈ {η' : SensTreeConfig | (sensBranchSet η').Finite} := hfin
        have h2 : cellToMarkedTree η a ∈
            {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm.1).Finite} := by
          change (ulamHarrisAliveSet (cellToMarkedTree η a).1).Finite; rwa [hset]
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hset]
      · have h1 : η ∉ {η' : SensTreeConfig | (sensBranchSet η').Finite} := hfin
        have h2 : cellToMarkedTree η a ∉
            {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm.1).Finite} :=
          fun h ↦ hfin (hset ▸ h)
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hae_bin : ∀ᵐ ωm ∂M, ∀ u : List ℕ, ωm.1 u = 0 ∨ ωm.1 u = 2 := by
      rw [ae_all_iff]; intro u
      have hp_mem : divProb b₀ d₀ γ_N ∈ Set.Icc (0 : ℝ) 1 := ⟨hpN.1.le, by linarith [hpN.2]⟩
      have hβ_mem : leafMarkProb b₀ d₀ γ_N ∈ Set.Icc (0 : ℝ) 1 :=
        leafMarkProb_mem_Icc hb₀ hd₀ hγ
      have := isProbabilityMeasure_binaryOffspringMeasure (sub_nonneg.mpr hp_mem.2) le_rfl
        hp_mem.1 (by ring)
      have hmap_u : M.map (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ωm.1 u) =
          binaryOffspringMeasure (1 - divProb b₀ d₀ γ_N) 0 (divProb b₀ d₀ γ_N) := by
        rw [show (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ωm.1 u) =
            (fun ω : List ℕ → ℕ ↦ ω u) ∘ Prod.fst from rfl,
          ← Measure.map_map (measurable_pi_apply u) measurable_fst]
        dsimp only [M]
        rw [markedBinaryGWMeasure_of_mem_Icc hp_mem hβ_mem, Measure.map_fst_prod, measure_univ,
          one_smul, gwTreeMeasure_map_eval]
      have hm_u : Measurable (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ωm.1 u) :=
        (measurable_pi_apply u).comp measurable_fst
      rw [ae_iff, show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ¬ (ωm.1 u = 0 ∨ ωm.1 u = 2)} =
          (fun ωm ↦ ωm.1 u) ⁻¹' ({0, 2}ᶜ : Set ℕ) by ext; simp [not_or],
        ← Measure.map_apply hm_u (.compl (by measurability)), hmap_u, binaryOffspringMeasure_apply]
      simp
    have hae_le : ∀ᵐ ωm ∂M, ψ ωm ≤ 2 * (ulamHarrisLeafCount ωm.1 : ℝ≥0∞) := by
      filter_upwards [hae_bin, ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure _
        ⟨hpN.1.le, hpN.2⟩] with ωm hbin hfin_m
      have hmem_m : ωm ∈
          {ωm' : (List ℕ → ℕ) × (List ℕ → Bool) | (ulamHarrisAliveSet ωm'.1).Finite} := hfin_m
      dsimp only [ψ]; rw [Set.indicator_of_mem hmem_m]
      have hrel := ulamHarrisAliveSet_ncard_add_one_eq_two_mul_leafCount hbin hfin_m
      have hnat : (ulamHarrisAliveSet ωm.1).ncard ≤ 2 * ulamHarrisLeafCount ωm.1 := by omega
      exact_mod_cast hnat
    have hmp := sensTreeMeasure_cond_divides_map_cellToMarkedTree hb₀ hd₀ hγ.1 hγ.2 ν
    calc ∫⁻ η in E, φ η ∂S
        = S E * ∫⁻ p : SensTreeConfig × (List ℕ → Bool),
            ψ (cellToMarkedTree p.1 p.2) ∂((S[|E]).prod A) := by
          rw [hcond_eq, hprod_eq]; simp_rw [hφ_eq]
      _ = S E * ∫⁻ ωm, ψ ωm ∂(M[|{ωm | ωm.1 [] = 2}]) := by
          rw [← lintegral_map hm_psi measurable_cellToMarkedTree, hmp]
      _ ≤ 1 * ∫⁻ ωm, ψ ωm ∂(M[|{ωm | ωm.1 [] = 2}]) := mul_le_mul' prob_le_one le_rfl
      _ = (M {ωm | ωm.1 [] = 2})⁻¹ * ∫⁻ ωm in {ωm | ωm.1 [] = 2}, ψ ωm ∂M := by
          rw [one_mul, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
      _ ≤ (M {ωm | ωm.1 [] = 2})⁻¹ * ∫⁻ ωm, ψ ωm ∂M :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      _ ≤ (M {ωm | ωm.1 [] = 2})⁻¹ * ∫⁻ ωm, 2 * (ulamHarrisLeafCount ωm.1 : ℝ≥0∞) ∂M :=
          mul_le_mul' le_rfl (lintegral_mono_ae hae_le)
      _ = 2 * (M {ωm | ωm.1 [] = 2})⁻¹ * ∫⁻ ωm, (ulamHarrisLeafCount ωm.1 : ℝ≥0∞) ∂M := by
          rw [lintegral_const_mul _ hm_leaf]; ring
  have hc_lt : ∫⁻ η in Eᶜ, φ η ∂S < ⊤ := hc_le.trans_lt ENNReal.one_lt_top
  have he_lt : ∫⁻ η in E, φ η ∂S < ⊤ := he_le.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.inv_lt_top.mpr
      (pos_iff_ne_zero.mpr hM_two))) (lintegral_ulamHarrisLeafCount_markedBinaryGWMeasure _
      ⟨hpN.1.le, hpN.2⟩))
  exact ENNReal.add_lt_top.mpr ⟨he_lt, hc_lt⟩

/-- All-frequency integrability of `sfsSensitiveCell · i T` under `rescueCellMeasure` (including
`i = 0`, where the limiting shape integral `I(0)` diverges). -/
theorem integrable_sfsSensitiveCell_all {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ : ℝ) (hγN : γ_N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (i : ℕ) (T : ℝ) :
    Integrable (fun ω : RescueConfig ↦ (sfsSensitiveCell ω i T : ℝ))
      (rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) := by
  refine ⟨(measurable_from_nat.comp (measurable_sfsSensitiveCell i T)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  simp_rw [ENNReal.ofReal_natCast]
  let G (ω : RescueConfig) : ℝ≥0∞ := ∑' w : List ℕ,
    {η : SensTreeConfig | (sensBranchSet η).Finite ∧ w ∈ sensBranchSet η}.indicator
      (fun η ↦ ((η w).2.2.2 : ℝ≥0∞)) ω.1
  have hle_G : ∀ ω : RescueConfig, (sfsSensitiveCell ω i T : ℝ≥0∞) ≤ G ω := fun ω ↦ by
    dsimp only [G]; by_cases hfin : (sensBranchSet ω.1).Finite
    · rw [sfsSensitiveCell_of_finite hfin, Nat.cast_sum, tsum_eq_sum (s := hfin.toFinset)
          fun w hw ↦ Set.indicator_of_notMem
            (fun (h : (sensBranchSet ω.1).Finite ∧ w ∈ sensBranchSet ω.1) ↦
              hw (hfin.mem_toFinset.mpr h.2)) _]
      calc ∑ w ∈ hfin.toFinset.filter _, ((ω.1 w).2.2.2 : ℝ≥0∞)
          ≤ ∑ w ∈ hfin.toFinset, ((ω.1 w).2.2.2 : ℝ≥0∞) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ w ∈ hfin.toFinset,
              {η : SensTreeConfig | (sensBranchSet η).Finite ∧ w ∈ sensBranchSet η}.indicator
                (fun η ↦ ((η w).2.2.2 : ℝ≥0∞)) ω.1 :=
            Finset.sum_congr rfl fun w hw ↦ (Set.indicator_of_mem (show ω.1 ∈
              {η : SensTreeConfig | (sensBranchSet η).Finite ∧ w ∈ sensBranchSet η} from
              ⟨hfin, hfin.mem_toFinset.mp hw⟩)
              (fun η : SensTreeConfig ↦ ((η w).2.2.2 : ℝ≥0∞))).symm
    · simp [sfsSensitiveCell_of_infinite hfin]
  have hm_ind_set (w : List ℕ) :
      MeasurableSet {η' : SensTreeConfig | (sensBranchSet η').Finite ∧ w ∈ sensBranchSet η'} :=
    measurableSet_finite_sensBranchSet.inter (measurableSet_mem_sensBranchSet' w)
  have hm_term (w : List ℕ) : Measurable fun η : SensTreeConfig ↦
      {η' : SensTreeConfig | (sensBranchSet η').Finite ∧ w ∈ sensBranchSet η'}.indicator
        (fun η' ↦ ((η' w).2.2.2 : ℝ≥0∞)) η :=
    ((measurable_from_nat (α := ℝ≥0∞)).comp (by fun_prop)).indicator (hm_ind_set w)
  have hterm_ind (w : List ℕ) :
      ∫⁻ η : SensTreeConfig,
        {η' : SensTreeConfig | (sensBranchSet η').Finite ∧ w ∈ sensBranchSet η'}.indicator
          (fun η' ↦ ((η' w).2.2.2 : ℝ≥0∞)) η ∂sensTreeMeasure b₀ d₀ γ_N ν =
        (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) *
          ∫⁻ η : SensTreeConfig,
            {η' : SensTreeConfig | (sensBranchSet η').Finite ∧ w ∈ sensBranchSet η'}.indicator
              (fun _ ↦ (1 : ℝ≥0∞)) η ∂sensTreeMeasure b₀ d₀ γ_N ν := by
    have heq_f : (fun η : SensTreeConfig ↦
        {η' | (sensBranchSet η').Finite ∧ w ∈ sensBranchSet η'}.indicator
          (fun η' ↦ ((η' w).2.2.2 : ℝ≥0∞)) η) =
        fun η ↦ ((η w).2.2.2 : ℝ≥0∞) *
          {η' | (sensBranchSet η').Finite ∧ w ∈ sensBranchSet η'}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) η := by
      ext η
      by_cases h : η ∈ {η' : SensTreeConfig | (sensBranchSet η').Finite ∧ w ∈ sensBranchSet η'}
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq_f]
    refine lintegral_sensTree_neutralMut_mul ν w (measurable_from_nat (α := ℝ≥0∞))
      (measurable_const.indicator (hm_ind_set w)) fun η₁ η₂ h ↦ ?_
    have hiff : ((sensBranchSet η₁).Finite ∧ w ∈ sensBranchSet η₁) ↔
        ((sensBranchSet η₂).Finite ∧ w ∈ sensBranchSet η₂) := by
      rw [sensBranchSet_of_sensFirstThreeEq h]
    by_cases hm : (sensBranchSet η₂).Finite ∧ w ∈ sensBranchSet η₂
    · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem (mt hiff.mp hm), Set.indicator_of_notMem hm]
  have hm_sum1 : Measurable fun η : SensTreeConfig ↦
      ∑' w : List ℕ, {η' | (sensBranchSet η').Finite ∧ w ∈ sensBranchSet η'}.indicator
        (fun η' ↦ ((η' w).2.2.2 : ℝ≥0∞)) η :=
    Measurable.tsum hm_term
  have hsum_ncard (η : SensTreeConfig) :
      (∑' w : List ℕ, {η' | (sensBranchSet η').Finite ∧ w ∈ sensBranchSet η'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) η) =
      {η' | (sensBranchSet η').Finite}.indicator
        (fun η' ↦ ((sensBranchSet η').ncard : ℝ≥0∞)) η := by
    by_cases hfin : (sensBranchSet η).Finite
    · have hmem : η ∈ {η' : SensTreeConfig | (sensBranchSet η').Finite} := hfin
      rw [Set.indicator_of_mem hmem, tsum_eq_sum (s := hfin.toFinset) fun w hw ↦
          Set.indicator_of_notMem (fun (h : (sensBranchSet η).Finite ∧ w ∈ sensBranchSet η) ↦
            hw (hfin.mem_toFinset.mpr h.2)) _,
        Finset.sum_congr rfl fun w hw ↦ Set.indicator_of_mem (show η ∈
          {η' : SensTreeConfig | (sensBranchSet η').Finite ∧ w ∈ sensBranchSet η'} from
          ⟨hfin, hfin.mem_toFinset.mp hw⟩) _,
        Finset.sum_const, nsmul_one, Set.ncard_eq_toFinset_card _ hfin]
    · have hnmem : η ∉ {η' : SensTreeConfig | (sensBranchSet η').Finite} := hfin
      rw [Set.indicator_of_notMem hnmem]
      exact tsum_eq_zero_iff.mpr fun w ↦ Set.indicator_of_notMem
        (fun (h : (sensBranchSet η).Finite ∧ w ∈ sensBranchSet η) ↦ hfin h.1) _
  have hν_lt : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) < ⊤ := by
    rw [show (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) from
        funext fun k ↦ (ENNReal.ofReal_natCast k).symm,
      ← ofReal_integral_eq_lintegral_ofReal hν_int (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    exact ENNReal.ofReal_lt_top
  calc ∫⁻ ω : RescueConfig, (sfsSensitiveCell ω i T : ℝ≥0∞) ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν
      ≤ ∫⁻ ω : RescueConfig, G ω ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν := lintegral_mono hle_G
    _ = ∫⁻ η : SensTreeConfig,
          (∑' w : List ℕ, {η' | (sensBranchSet η').Finite ∧ w ∈ sensBranchSet η'}.indicator
            (fun η' ↦ ((η' w).2.2.2 : ℝ≥0∞)) η) ∂sensTreeMeasure b₀ d₀ γ_N ν := by
        rw [rescueCellMeasure_def, ← lintegral_map hm_sum1 measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]
    _ = ∑' w : List ℕ, ∫⁻ η : SensTreeConfig,
          {η' | (sensBranchSet η').Finite ∧ w ∈ sensBranchSet η'}.indicator
            (fun η' ↦ ((η' w).2.2.2 : ℝ≥0∞)) η ∂sensTreeMeasure b₀ d₀ γ_N ν :=
        lintegral_tsum fun w ↦ (hm_term w).aemeasurable
    _ = (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) * ∫⁻ η : SensTreeConfig,
          {η' | (sensBranchSet η').Finite}.indicator
            (fun η' ↦ ((sensBranchSet η').ncard : ℝ≥0∞)) η ∂sensTreeMeasure b₀ d₀ γ_N ν := by
        simp_rw [hterm_ind]; rw [ENNReal.tsum_mul_left,
          ← lintegral_tsum fun w ↦ (measurable_const.indicator (hm_ind_set w)).aemeasurable]
        congr 1; exact lintegral_congr hsum_ncard
    _ < ⊤ := ENNReal.mul_lt_top hν_lt (lintegral_sensBranchSet_ncard_lt_top hb₀ hd₀ hγN ν)

/-- All-frequency integrability of `popSFSSensitive` under `rescuePopMeasure` (incl. `i = 0`). -/
theorem integrable_popSFSSensitive_all {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ : ℝ) (hγN : γ_N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (N i : ℕ) (T : ℝ) :
    Integrable (fun ωs : Fin N → RescueConfig ↦ (popSFSSensitive ωs i T : ℝ))
      (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) := by
  rw [show (fun ωs : Fin N → RescueConfig ↦ (popSFSSensitive ωs i T : ℝ)) =
      fun ωs ↦ ∑ j : Fin N, (sfsSensitiveCell (ωs j) i T : ℝ) from
      funext fun ωs ↦ by simp [popSFSSensitive_apply]]
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hcell := integrable_sfsSensitiveCell_all hb₀ hd₀ b₁ d₁ hγN ν hν_int i T
  have hmp : MeasurePreserving (fun ωs : Fin N → RescueConfig ↦ ωs j)
      (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) (rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) := by
    rw [rescuePopMeasure_def]; exact measurePreserving_eval _ j
  exact (hmp.integrable_comp hcell.aestronglyMeasurable).mpr hcell

/-- All-frequency integrability of `popSFS` under `rescuePopMeasure` (including `i = 0`). -/
theorem integrable_popSFS_all {b₀ d₀ b₁ d₁ ω γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hγ : γ_N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) (N i : ℕ) (t : ℝ) :
    Integrable (fun ωs : Fin N → RescueConfig ↦ (popSFS ωs i t : ℝ))
      (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) := by
  rw [show (fun ωs : Fin N → RescueConfig ↦ (popSFS ωs i t : ℝ)) =
      fun ωs ↦ (popSFSResistant ωs i t : ℝ) + (popSFSSensitive ωs i t : ℝ) from
      funext fun ωs ↦ by simp [popSFS_apply]]
  exact (integrable_popSFSResistant hb₀ hd₀ hd₁ hb₁ hγ ν hν_int hν_mean N i t).add
    (integrable_popSFSSensitive_all hb₀ hd₀ b₁ d₁ hγ ν hν_int N i t)

private lemma sensBranchSet_threeVertex {T₀ : ℝ} (η : SensTreeConfig)
    (hη : 0 < (η []).1 ∧ (η []).1 ≤ T₀ ∧ (η []).2.1 = true ∧
      (η []).2.2.1 0 = false ∧ (η []).2.2.1 1 = false ∧
      (η [0]).2.1 = false ∧ (η [1]).2.1 = false) :
    sensBranchSet η = {[], [0], [1]} ∧ ancestralResistantSet η = ∅ := by
  obtain ⟨_, _, hdiv, hm0, hm1, hd0, hd1⟩ := hη
  have har_nil : ∀ u, ancestralResistant η u = false := by
    intro u; cases u with
    | nil => simp
    | cons i w => cases w with
      | nil =>
        rcases lt_or_ge i 2 with hi | hi
        · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hm0, hm1]
        · simp [Nat.not_lt.mpr hi]
      | cons j v =>
        rcases lt_or_ge i 2 with hi | hi
        · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            · cases v <;> simp [sensShift_apply, hd0, hd1]
        · simp [Nat.not_lt.mpr hi]
  have hanc : ancestralResistantSet η = ∅ := by
    ext u; simp [mem_ancestralResistantSet_iff, har_nil u]
  refine ⟨?_, hanc⟩
  ext u
  rw [mem_sensBranchSet_iff, sensOrAncAlive_iff, har_nil u, mem_insert_iff, mem_insert_iff,
    mem_singleton_iff]
  simp only [Bool.false_eq_true, or_false]
  cases u with
  | nil => simp
  | cons i w => cases w with
    | nil =>
      rcases lt_or_ge i 2 with hi | hi
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hdiv, hm0, hm1]
      · simp [Nat.not_lt.mpr hi]; omega
    | cons j v =>
      rcases lt_or_ge i 2 with hi | hi
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [sensShift_apply, hd0, hd1]
      · simp [Nat.not_lt.mpr hi]

private lemma bernoulli_false_eval (γ_N : ℝ) (hγ : γ_N ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one γ_N) {false} =
      ENNReal.ofReal (1 - γ_N) := by
  rw [Set.projIcc_of_mem zero_le_one hγ,
    bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by decide) rfl,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hγ.2)]; rfl

private lemma bernoulli_true_eval (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p) {true} = ENNReal.ofReal p := by
  rw [Set.projIcc_of_mem zero_le_one hp,
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide),
    ENNReal.ofReal_eq_coe_nnreal hp.1]; rfl

/-- Quantitative errata disproof for Theorem 2.1 (`\label{mainth}`, `main.tex:161-166`) at `i = 0`:
on top of the divergence of `I(0)` (`not_integrableOn_sfsShapeIntegrand_zero`), whenever `t > 0`
and `λ₁ t < α`, the zero-frequency expectation `𝔼[S_0^N(t_N)]` grows linearly (`≥ c₀ N`), so
`𝔼[S_0^N(t_N)] ~_{N → ∞} C N^{λ₁ t + 1 - α}` fails for **every** constant `C : ℝ`. -/
theorem theorem_mainth_zero_i_disproof {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α)
    {t : ℝ} (ht : 0 < t) (hlt : lambda1 b₁ d₁ * t < α) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) (C : ℝ) :
    ¬ ((fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig, (popSFS ωs 0 (timeScale t N) : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
        fun N : ℕ ↦ C * (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α)) := by
  let T₀ : ℝ := t * Real.log 2
  have hT₀ : 0 < T₀ := mul_pos ht (Real.log_pos one_lt_two)
  have hδ : 0 < b₀ + d₀ := by linarith
  let A_root : Set SensVertex := Set.Ioc 0 T₀ ×ˢ ({true} ×ˢ
    ({f : ℕ → Bool | f 0 = false ∧ f 1 = false} ×ˢ Set.univ))
  let A_child : Set SensVertex := Set.univ ×ˢ ({false} ×ˢ (Set.univ ×ˢ Set.univ))
  let E_sens : Set SensTreeConfig := {η | η [] ∈ A_root ∧ η [0] ∈ A_child ∧ η [1] ∈ A_child}
  have hmA_root : MeasurableSet A_root := by
    have hf01 : MeasurableSet {f : ℕ → Bool | f 0 = false ∧ f 1 = false} := by
      rw [show {f : ℕ → Bool | f 0 = false ∧ f 1 = false} =
          (fun f : ℕ → Bool ↦ f 0) ⁻¹' {false} ∩ (fun f : ℕ → Bool ↦ f 1) ⁻¹' {false} by
        ext f; rfl]
      exact (measurable_pi_apply 0 (measurableSet_singleton false)).inter
        (measurable_pi_apply 1 (measurableSet_singleton false))
    exact measurableSet_Ioc.prod
      ((measurableSet_singleton true).prod (hf01.prod MeasurableSet.univ))
  have hmA_child : MeasurableSet A_child :=
    MeasurableSet.univ.prod ((measurableSet_singleton false).prod
      (MeasurableSet.univ.prod MeasurableSet.univ))
  have hmE_sens : MeasurableSet E_sens := by
    rw [show E_sens = ((fun η : SensTreeConfig ↦ η []) ⁻¹' A_root ∩
        (fun η : SensTreeConfig ↦ η [0]) ⁻¹' A_child) ∩
        (fun η : SensTreeConfig ↦ η [1]) ⁻¹' A_child by
      ext η; simp [E_sens, and_assoc]]
    exact ((measurable_pi_apply [] hmA_root).inter
      (measurable_pi_apply [0] hmA_child)).inter (measurable_pi_apply [1] hmA_child)
  have hE_inv : ∀ η₁ η₂, SensFirstThreeEq η₁ η₂ → (η₁ ∈ E_sens ↔ η₂ ∈ E_sens) :=
    fun η₁ η₂ h ↦ by
      simp only [E_sens, A_root, A_child, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true,
        true_and]
      rw [(h []).1, (h []).2.1, (h []).2.2, (h [0]).2.1, (h [1]).2.1]
  let p₀ : ℝ := (1 - Real.exp (-(b₀ + d₀) * T₀)) * (b₀ / (b₀ + d₀)) * (1 / 4) *
    (d₀ / (b₀ + d₀)) ^ 2
  have hp₀_pos : 0 < p₀ := by
    have h1 : Real.exp (-(b₀ + d₀) * T₀) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hd0 : 0 < d₀ := lt_trans hb₀ hd₀
    positivity
  let c₀ : ℝ := (ω / 2) * p₀
  have hc₀_pos : 0 < c₀ := mul_pos (half_pos hω) hp₀_pos
  have hp₀_lb : ∀ {γ_N : ℝ}, γ_N ∈ Set.Icc (0 : ℝ) (1 / 2) →
      ENNReal.ofReal p₀ ≤ sensTreeMeasure b₀ d₀ γ_N ν E_sens := by
    intro γ_N hγ_N
    have hγ01 : γ_N ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ_N.1, hγ_N.2.trans (by norm_num)⟩
    have hprob_exp : IsProbabilityMeasure
        (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1) := by
      simp only [hδ, ↓reduceIte]; exact isProbabilityMeasure_expMeasure hδ
    let s : Finset (List ℕ) := {[], [0], [1]}
    let tSet : List ℕ → Set SensVertex := fun v ↦
      if v = [] then A_root else if v = [0] ∨ v = [1] then A_child else Set.univ
    have hE_pi : E_sens = Set.pi (s : Set (List ℕ)) tSet := by
      ext η; simp only [E_sens, s, tSet, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, mem_ofPred_eq]
      refine ⟨fun ⟨h0, h1, h2⟩ v hv ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
      · rcases hv with rfl | rfl | rfl
        · simpa [tSet] using h0
        · simpa [tSet] using h1
        · simpa [tSet] using h2
      · simpa [tSet] using h [] (Or.inl rfl)
      · simpa [tSet] using h [0] (Or.inr (Or.inl rfl))
      · simpa [tSet] using h [1] (Or.inr (Or.inr rfl))
    have hpi := Measure.infinitePi_pi (fun _ : List ℕ ↦ sensVertexMeasure b₀ d₀ γ_N ν)
      (s := s) (t := tSet) fun v _ ↦ by
        dsimp [tSet]; split_ifs <;> [exact hmA_root; exact hmA_child; exact MeasurableSet.univ]
    have hprod_eq : ∏ v ∈ s, sensVertexMeasure b₀ d₀ γ_N ν (tSet v) =
        sensVertexMeasure b₀ d₀ γ_N ν A_root *
          (sensVertexMeasure b₀ d₀ γ_N ν A_child * sensVertexMeasure b₀ d₀ γ_N ν A_child) := by
      have hn0 : ([] : List ℕ) ∉ ({[0], [1]} : Finset (List ℕ)) := by simp
      have hn1 : ([0] : List ℕ) ∉ ({[1]} : Finset (List ℕ)) := by simp
      rw [show s = insert [] ({[0], [1]} : Finset (List ℕ)) from rfl,
        Finset.prod_insert hn0, Finset.prod_insert hn1, Finset.prod_singleton]
      simp [tSet]
    have hroot_val : sensVertexMeasure b₀ d₀ γ_N ν A_root =
        ENNReal.ofReal (1 - Real.exp (-(b₀ + d₀) * T₀)) * ENNReal.ofReal (b₀ / (b₀ + d₀)) *
          ENNReal.ofReal ((1 - γ_N) ^ 2) := by
      rw [sensVertexMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        measure_univ, mul_one]
      have hexp_val : (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1)
          (Set.Ioc 0 T₀) = ENNReal.ofReal (1 - Real.exp (-(b₀ + d₀) * T₀)) := by
        have := isProbabilityMeasure_expMeasure hδ
        simp only [hδ, ↓reduceIte]
        rw [show Set.Ioc 0 T₀ = Set.Ioi 0 \ Set.Ioi T₀ by ext; simp [Set.mem_Ioc],
          measure_sdiff (Set.Ioi_subset_Ioi hT₀.le) measurableSet_Ioi.nullMeasurableSet
            (measure_ne_top _ _),
          TauCeti.Probability.measure_Ioi_expMeasure hδ 0,
          TauCeti.Probability.measure_Ioi_expMeasure hδ T₀]
        simp only [le_refl, ↓reduceIte, hT₀.le, mul_zero, neg_zero, Real.exp_zero]
        rw [← ENNReal.ofReal_sub _ (Real.exp_pos _).le, neg_mul]
      have hmut_val : (Measure.infinitePi fun _ : ℕ ↦
            bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one γ_N))
          {f : ℕ → Bool | f 0 = false ∧ f 1 = false} = ENNReal.ofReal ((1 - γ_N) ^ 2) := by
        have hpi01 : {f : ℕ → Bool | f 0 = false ∧ f 1 = false} =
            Set.pi (({0, 1} : Finset ℕ) : Set ℕ) fun _ ↦ {false} := by
          ext f; simp
        rw [hpi01, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton false,
          Finset.prod_pair (by decide : (0 : ℕ) ≠ 1), bernoulli_false_eval γ_N hγ01,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hγ01.2), sq]
      rw [hexp_val, bernoulli_true_eval (b₀ / (b₀ + d₀)) ⟨div_nonneg hb₀.le hδ.le,
        (div_le_one hδ).mpr (by linarith)⟩, hmut_val]; ring
    have hchild_val : sensVertexMeasure b₀ d₀ γ_N ν A_child = ENNReal.ofReal (d₀ / (b₀ + d₀)) := by
      have hp_mem : b₀ / (b₀ + d₀) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hb₀.le hδ.le, (div_le_one hδ).mpr (by linarith)⟩
      rw [sensVertexMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        measure_univ, measure_univ, measure_univ, one_mul, mul_one, mul_one,
        bernoulli_false_eval (b₀ / (b₀ + d₀)) hp_mem]
      congr 1; field_simp [hδ.ne']; ring
    rw [sensTreeMeasure_def, hE_pi, hpi, hprod_eq, hroot_val, hchild_val]
    have h1g_sq : (1 / 4 : ℝ) ≤ (1 - γ_N) ^ 2 := by nlinarith [hγ_N.1, hγ_N.2]
    have hpow_d : ENNReal.ofReal (d₀ / (b₀ + d₀)) * ENNReal.ofReal (d₀ / (b₀ + d₀)) =
        ENNReal.ofReal ((d₀ / (b₀ + d₀)) ^ 2) := by
      have hnn : 0 ≤ d₀ / (b₀ + d₀) := div_nonneg (lt_trans hb₀ hd₀).le hδ.le
      rw [← ENNReal.ofReal_mul hnn, sq]
    have hexp_le1 : Real.exp (-(b₀ + d₀) * T₀) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    rw [hpow_d, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (div_nonneg hb₀.le hδ.le)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by linarith) (div_nonneg hb₀.le hδ.le))
        (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ 1 - Real.exp (-(b₀ + d₀) * T₀) := by linarith
    have hb_nn : 0 ≤ b₀ / (b₀ + d₀) := div_nonneg hb₀.le hδ.le
    have hd_sq : 0 ≤ (d₀ / (b₀ + d₀)) ^ 2 := sq_nonneg _
    dsimp only [p₀]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1g_sq (mul_nonneg h1 hb_nn)) hd_sq
  have hpop_lb : ∀ᶠ N : ℕ in atTop,
      c₀ * (N : ℝ) ≤ ∫ ωs : Fin N → RescueConfig, (popSFS ωs 0 (timeScale t N) : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N := by
    have hγ_half : ∀ᶠ N : ℕ in atTop, gammaSeq γ α N ≤ 1 / 2 :=
      (tendsto_gammaSeq_zero γ hα).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ, eventually_ge_atTop 2, hγ_half] with
        N hγN hN2 hγ_le
    have hN1 : 1 ≤ N := by omega
    have hint_pop := integrable_popSFS_all hb₀ hd₀ hd₁ hb₁ ⟨hγN.1.le, hγN.2⟩ ν hν_int hν_mean N
      0 (timeScale t N)
    have hcell_int := integrable_sfsSensitiveCell_all hb₀ hd₀ b₁ d₁ ⟨hγN.1.le, hγN.2⟩ ν hν_int
      0 (timeScale t N)
    have hsum_ge : ∀ ωs : Fin N → RescueConfig,
        ∑ j : Fin N, (sfsSensitiveCell (ωs j) 0 (timeScale t N) : ℝ) ≤
          (popSFS ωs 0 (timeScale t N) : ℝ) := fun ωs ↦ by
      rw [popSFS_apply, popSFSSensitive_apply, Nat.cast_add, Nat.cast_sum]
      linarith [Nat.cast_nonneg (α := ℝ) (popSFSResistant ωs 0 (timeScale t N))]
    have hmp : ∀ j : Fin N, MeasurePreserving (fun ωs : Fin N → RescueConfig ↦ ωs j)
        (rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N)
        (rescueCellMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν) := fun j ↦ by
      rw [rescuePopMeasure_def]; exact measurePreserving_eval _ j
    have hint_j : ∀ j : Fin N, Integrable (fun ωs : Fin N → RescueConfig ↦
          (sfsSensitiveCell (ωs j) 0 (timeScale t N) : ℝ))
        (rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) := fun j ↦
      ((hmp j).integrable_comp hcell_int.aestronglyMeasurable).mpr hcell_int
    have hint_sum : Integrable (fun ωs : Fin N → RescueConfig ↦
          ∑ j : Fin N, (sfsSensitiveCell (ωs j) 0 (timeScale t N) : ℝ))
        (rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) :=
      integrable_finsetSum Finset.univ fun j _ ↦ hint_j j
    have hpop_mono : (N : ℝ) * ∫ ω : RescueConfig, (sfsSensitiveCell ω 0 (timeScale t N) : ℝ)
          ∂rescueCellMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν ≤
        ∫ ωs : Fin N → RescueConfig, (popSFS ωs 0 (timeScale t N) : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N := by
      have h1 : ∫ ωs : Fin N → RescueConfig,
            ∑ j : Fin N, (sfsSensitiveCell (ωs j) 0 (timeScale t N) : ℝ)
            ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N =
          (N : ℝ) * ∫ ω : RescueConfig, (sfsSensitiveCell ω 0 (timeScale t N) : ℝ)
            ∂rescueCellMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν := by
        rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
        refine (Finset.sum_congr rfl (g := fun _ ↦ ∫ ω : RescueConfig,
            (sfsSensitiveCell ω 0 (timeScale t N) : ℝ)
            ∂rescueCellMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν) fun j _ ↦ ?_).trans
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
        have hc := hcell_int.aestronglyMeasurable
        rw [← (hmp j).map_eq] at hc ⊢
        exact (integral_map (hmp j).measurable.aemeasurable hc).symm
      rw [← h1]
      exact integral_mono hint_sum hint_pop hsum_ge
    have hcell_enn : ENNReal.ofReal c₀ ≤
        ∫⁻ ω : RescueConfig, (sfsSensitiveCell ω 0 (timeScale t N) : ℝ≥0∞)
          ∂rescueCellMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν := by
      have hle_pt : ∀ ω : RescueConfig,
          E_sens.indicator (fun η ↦ ((η [0]).2.2.2 : ℝ≥0∞)) ω.1 ≤
            (sfsSensitiveCell ω 0 (timeScale t N) : ℝ≥0∞) := fun ⟨η, ω₂⟩ ↦ by
        by_cases hη : η ∈ E_sens
        · have hmem_cond : 0 < (η []).1 ∧ (η []).1 ≤ T₀ ∧ (η []).2.1 = true ∧
              (η []).2.2.1 0 = false ∧ (η []).2.2.1 1 = false ∧
              (η [0]).2.1 = false ∧ (η [1]).2.1 = false := by
            simpa [E_sens, A_root, A_child, mem_ofPred_eq, and_assoc] using hη
          have ⟨hbranch, hanc⟩ := sensBranchSet_threeVertex η hmem_cond
          have hfin_b : (sensBranchSet η).Finite := by
            rw [hbranch]; exact (Set.finite_singleton _).insert _ |>.insert _
          have hfin_a : (ancestralResistantSet η).Finite := by
            rw [hanc]; exact Set.finite_empty
          have hres0 : resDescCountOfSens (η, ω₂) [0] (timeScale t N) = 0 := by
            rw [resDescCountOfSens_of_finite hfin_a]
            have hto : hfin_a.toFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
              rw [Set.Finite.mem_toFinset, hanc] at hu; exact hu
            simp [hto]
          have hbirth0 : sensBirthTime η [0] ≤ timeScale t N := by
            rw [sensBirthTime_cons, sensBirthTime_nil, add_zero, sensHoldingTime_def,
              max_eq_right hmem_cond.1.le, timeScale_apply]
            have hlog : Real.log 2 ≤ Real.log (N : ℝ) :=
              Real.log_le_log zero_lt_two (by exact_mod_cast hN2)
            exact hmem_cond.2.1.trans (mul_le_mul_of_nonneg_left hlog ht.le)
          have hmem0 : [0] ∈ hfin_b.toFinset.filter fun w ↦
              w ≠ [] ∧ sensBirthTime η w ≤ timeScale t N ∧
                resDescCountOfSens (η, ω₂) w (timeScale t N) = 0 := by
            rw [Finset.mem_filter, Set.Finite.mem_toFinset, hbranch]
            exact ⟨Or.inr (Or.inl rfl), by decide, hbirth0, hres0⟩
          rw [Set.indicator_of_mem hη, sfsSensitiveCell_of_finite hfin_b, Nat.cast_sum]
          exact Finset.single_le_sum (f := fun w ↦ ((η w).2.2.2 : ℝ≥0∞)) (fun _ _ ↦ zero_le) hmem0
        · rw [Set.indicator_of_notMem hη]; exact zero_le
      have hm_ind : Measurable fun η : SensTreeConfig ↦
          E_sens.indicator (fun η' ↦ ((η' [0]).2.2.2 : ℝ≥0∞)) η :=
        ((measurable_from_nat (α := ℝ≥0∞)).comp (by fun_prop)).indicator hmE_sens
      have hfac : ∫⁻ η : SensTreeConfig, E_sens.indicator (fun η' ↦ ((η' [0]).2.2.2 : ℝ≥0∞)) η
            ∂sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν =
          (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) * sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν E_sens := by
        have heq_m : (fun η : SensTreeConfig ↦
              E_sens.indicator (fun η' ↦ ((η' [0]).2.2.2 : ℝ≥0∞)) η) =
            fun η ↦ ((η [0]).2.2.2 : ℝ≥0∞) * E_sens.indicator (fun _ ↦ (1 : ℝ≥0∞)) η := by
          ext η; by_cases hη : η ∈ E_sens <;> simp [hη]
        rw [heq_m, lintegral_sensTree_neutralMut_mul ν [0] (measurable_from_nat (α := ℝ≥0∞))
          (measurable_const.indicator hmE_sens) fun η₁ η₂ h ↦ by
            by_cases hm : η₂ ∈ E_sens
            · rw [Set.indicator_of_mem ((hE_inv η₁ η₂ h).mpr hm), Set.indicator_of_mem hm]
            · rw [Set.indicator_of_notMem (mt (hE_inv η₁ η₂ h).mp hm), Set.indicator_of_notMem hm],
          lintegral_indicator hmE_sens, setLIntegral_one]
      have hν_val : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) = ENNReal.ofReal (ω / 2) := by
        rw [show (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) from
            funext fun k ↦ (ENNReal.ofReal_natCast k).symm,
          ← ofReal_integral_eq_lintegral_ofReal hν_int
            (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
          hν_mean]
      have hprod_ge : ENNReal.ofReal c₀ ≤
          (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) * sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν E_sens := by
        rw [hν_val, show c₀ = (ω / 2) * p₀ from rfl, ENNReal.ofReal_mul (half_pos hω).le]
        exact mul_le_mul' le_rfl (hp₀_lb ⟨hγN.1.le, hγ_le⟩)
      refine hprod_ge.trans (hfac.symm.trans_le ?_)
      have hfst_eq : (∫⁻ η : SensTreeConfig, E_sens.indicator (fun η' ↦ ((η' [0]).2.2.2 : ℝ≥0∞)) η
            ∂sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν) =
          ∫⁻ ω : RescueConfig, E_sens.indicator (fun η' ↦ ((η' [0]).2.2.2 : ℝ≥0∞)) ω.1
            ∂rescueCellMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν := by
        rw [rescueCellMeasure_def, ← lintegral_map hm_ind measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]
      rw [hfst_eq]
      exact lintegral_mono hle_pt
    have hcell_real : c₀ ≤ ∫ ω : RescueConfig, (sfsSensitiveCell ω 0 (timeScale t N) : ℝ)
        ∂rescueCellMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
          hcell_int.aestronglyMeasurable,
        show (fun ω : RescueConfig ↦ ENNReal.ofReal (sfsSensitiveCell ω 0 (timeScale t N) : ℝ)) =
          fun ω ↦ (sfsSensitiveCell ω 0 (timeScale t N) : ℝ≥0∞) from
          funext fun _ ↦ ENNReal.ofReal_natCast _]
      exact (ENNReal.ofReal_le_iff_le_toReal (by
        have := hcell_int.hasFiniteIntegral
        rw [HasFiniteIntegral] at this
        simpa [Real.eNorm_natCast] using this.ne)).mp hcell_enn
    calc c₀ * (N : ℝ) = (N : ℝ) * c₀ := mul_comm c₀ (N : ℝ)
      _ ≤ (N : ℝ) * ∫ ω : RescueConfig, (sfsSensitiveCell ω 0 (timeScale t N) : ℝ)
            ∂rescueCellMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν :=
          mul_le_mul_of_nonneg_left hcell_real (Nat.cast_nonneg N)
      _ ≤ _ := hpop_mono
  intro heq
  have hbd := heq.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hdiff_pow : (fun N : ℕ ↦ (3 / 2 : ℝ) * |C| * (N : ℝ) ^ (lambda1 b₁ d₁ * t - α))
      =ᶠ[atTop] fun N : ℕ ↦ ((3 / 2 : ℝ) * |C| * (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α)) /
        (N : ℝ) := (eventually_ge_atTop 1).mono fun N hN ↦ by
    dsimp only
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [show lambda1 b₁ d₁ * t + 1 - α = (lambda1 b₁ d₁ * t - α) + 1 by ring,
      Real.rpow_add hNpos, Real.rpow_one]
    field_simp [hNpos.ne']
  have hlim0 : Tendsto (fun N : ℕ ↦ (3 / 2 : ℝ) * |C| * (N : ℝ) ^ (lambda1 b₁ d₁ * t - α))
      atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).const_mul ((3 / 2 : ℝ) * |C|)
    rw [mul_zero] at ht
    refine ht.congr fun N ↦ by rw [show -(α - lambda1 b₁ d₁ * t) = lambda1 b₁ d₁ * t - α by ring]
  have hc₀_ev : ∀ᶠ N : ℕ in atTop,
      c₀ ≤ (3 / 2 : ℝ) * |C| * (N : ℝ) ^ (lambda1 b₁ d₁ * t - α) := by
    filter_upwards [hpop_lb, hbd, hdiff_pow, eventually_ge_atTop 1] with N hlow hbn hdp hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hpow_nn : 0 ≤ (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α) :=
      Real.rpow_nonneg hNpos.le _
    have hf_le : ∫ ωs : Fin N → RescueConfig, (popSFS ωs 0 (timeScale t N) : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N ≤
        (3 / 2 : ℝ) * |C| * (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α) := by
      have hbn' : |∫ ωs : Fin N → RescueConfig, (popSFS ωs 0 (timeScale t N) : ℝ)
            ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N -
          C * (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α)| ≤
          (1 / 2 : ℝ) * |C * (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α)| := hbn
      have habs : |C * (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α)| =
          |C| * (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α) := by
        rw [abs_mul, abs_of_nonneg hpow_nn]
      rw [habs] at hbn'
      have h1 := (abs_sub_le_iff.mp hbn').1
      have h2 : C * (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α) ≤
          |C| * (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hpow_nn
      linarith
    have hdiv := div_le_div_of_nonneg_right (hlow.trans hf_le) hNpos.le
    rw [mul_div_cancel_right₀ c₀ hNpos.ne', ← hdp] at hdiv
    exact hdiv
  have hc₀_le0 : c₀ ≤ 0 := ge_of_tendsto hlim0 hc₀_ev
  linarith

/-- Errata disproof for Theorem 2.1 at `i = 0` on the Section 5 reference parameters
(`b₀ = 6/5`, `d₀ = 2`, `b₁ = 6/5`, `d₁ = 1/2`, `ω = 2`, `γ = 1`, `α = 9/10`, `t = 5/4`,
`ν = Measure.dirac 1`, `main.tex:825-828`): holds for every constant `C : ℝ`. -/
theorem theorem_mainth_zero_i_reference_disproof (C : ℝ) :
    ¬ ((fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig, (popSFS ωs 0 (timeScale (5 / 4) N) : ℝ)
          ∂rescuePopMeasure (6 / 5) 2 (6 / 5) (1 / 2) (gammaSeq 1 (9 / 10) N)
            (Measure.dirac 1) N) ~[atTop]
        fun N : ℕ ↦ C * (N : ℝ) ^ (lambda1 (6 / 5) (1 / 2) * (5 / 4) + 1 - 9 / 10)) := by
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (Measure.dirac 1) :=
    integrable_dirac (by simp)
  have hmean : ∫ k : ℕ, (k : ℝ) ∂(Measure.dirac 1) = (2 : ℝ) / 2 := by
    rw [integral_dirac]; norm_num
  have hlt : lambda1 (6 / 5) (1 / 2) * (5 / 4) < (9 / 10 : ℝ) := by
    norm_num [lambda1_apply]
  exact theorem_mainth_zero_i_disproof (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    two_pos one_pos (by norm_num) (by norm_num) hlt (Measure.dirac 1) hint hmean C

/-! ### 5. Section 5 reference-parameter joint non-vacuity witness -/

/-- Joint non-vacuity witness on the Section 5 reference parameters (`main.tex:825-828`):
`b₀ = 6/5, d₀ = 2, b₁ = 6/5, d₁ = 1/2, ω = 2, γ = 1, α = 9/10, t = 5/4, ν = Measure.dirac 1`
(with `x₁ = 1/10`, `x₂ = 7`, `N = 500`) simultaneously satisfy every hypothesis of
`theorem_mainth`, `theorem_mainth2`, `cor_Sx`, `integral_popAncestralResistantCount`,
`lemma_TN_annexe_gen_repaired`, `lemma_TN_annexe_time_repaired`, and
`theorem_mainth_zero_i_disproof`. -/
theorem section5_reference_parameters_nonvacuous :
    let b₀ : ℝ := 6 / 5
    let d₀ : ℝ := 2
    let b₁ : ℝ := 6 / 5
    let d₁ : ℝ := 1 / 2
    let ω : ℝ := 2
    let γ : ℝ := 1
    let α : ℝ := 9 / 10
    let t : ℝ := 5 / 4
    let ν : Measure ℕ := Measure.dirac 1
    let x₁ : ℝ := 1 / 10
    let x₂ : ℝ := 7
    let γ500 : ℝ := gammaSeq γ α 500
    (0 < b₀ ∧ b₀ < d₀ ∧ 0 ≤ d₁ ∧ d₁ < b₁ ∧ 0 < ω ∧ 0 < γ ∧ 0 < α ∧ 0 < t ∧
      0 < x₁ ∧ x₁ < x₂ ∧ γ500 ∈ Set.Ioo (0 : ℝ) 1 ∧ lambda1 b₁ d₁ * t < α ∧
      Integrable (fun k : ℕ ↦ (k : ℝ)) ν ∧ ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) ∧
    ((fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig, (popSFS ωs 1 (timeScale t N) : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ sfsShapeIntegral b₁ d₁ 1 *
        (2 * b₀ * γ * ω / (lambda1 b₁ d₁ + lambda0 b₀ d₀)) *
        (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α)) ∧
    ((fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
        (popSFSInterval ωs (lambda1 b₁ d₁) (timeScale t N) (ENNReal.ofReal x₁)
          (ENNReal.ofReal x₂) : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ *
        (totalLargeKernelENN b₀ d₀ b₁ d₁ (ENNReal.ofReal x₁) -
          totalLargeKernelENN b₀ d₀ b₁ d₁ (ENNReal.ofReal x₂)) * (N : ℝ) ^ (1 - α)) ∧
    ((fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
        (popSFSInterval ωs (lambda1 b₁ d₁) (timeScale t N) (ENNReal.ofReal x₁) ⊤ : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ * totalLargeKernel b₀ d₀ b₁ d₁ x₁ *
        (N : ℝ) ^ (1 - α)) ∧
    (∫ ωs : Fin 500 → RescueConfig, (popAncestralResistantCount ωs : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ500 ν 500 =
      2 * b₀ * γ500 / (lambda0 b₀ d₀ + 2 * γ500 * b₀) * (500 : ℝ)) ∧
    (((sensAncestralCellMeasure b₀ d₀ γ500 ν)[|{p | 1 ≤ ancestralResistantCount p.1}]).real
        {p | ancestralGen p = 1} =
      repairedAtLeastOnePMF (divProb b₀ d₀ γ500) (conjDivProb b₀ d₀ γ500) 1) ∧
    (((sensAncestralCellMeasure b₀ d₀ γ500 ν)[|{p | 1 ≤ ancestralResistantCount p.1}]).map
        ancestralTime =
      volume.withDensity fun s : ℝ ↦
        ENNReal.ofReal (if 0 < s then repairedAtLeastOneDensity b₀ d₀ γ500 s else 0)) ∧
    (∀ C : ℝ, ¬ ((fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig, (popSFS ωs 0 (timeScale t N) : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
        fun N : ℕ ↦ C * (N : ℝ) ^ (lambda1 b₁ d₁ * t + 1 - α))) := by
  intro b₀ d₀ b₁ d₁ ω γ α t ν x₁ x₂ γ500
  have hb₀ : 0 < b₀ := by norm_num [b₀]
  have hd₀ : b₀ < d₀ := by norm_num [b₀, d₀]
  have hd₁ : 0 ≤ d₁ := by norm_num [d₁]
  have hb₁ : d₁ < b₁ := by norm_num [d₁, b₁]
  have hω : 0 < ω := by norm_num [ω]
  have hγ : 0 < γ := by norm_num [γ]
  have hα : 0 < α := by norm_num [α]
  have ht : 0 < t := by norm_num [t]
  have hx₁ : 0 < x₁ := by norm_num [x₁]
  have hx₁₂ : x₁ < x₂ := by norm_num [x₁, x₂]
  have hpow500 : (1 : ℝ) < (500 : ℝ) ^ (9 / 10 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hγ500 : γ500 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp [γ500]; rw [gammaSeq_apply]; exact div_pos hγ (zero_lt_one.trans hpow500)
    · dsimp [γ500, γ, α]; rw [gammaSeq_apply]; exact (div_lt_one (zero_lt_one.trans hpow500)).mpr
        hpow500
  have hlt : lambda1 b₁ d₁ * t < α := by norm_num [b₁, d₁, t, α, lambda1_apply]
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ν := integrable_dirac (by simp)
  have hmean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2 := by
    dsimp [ν, ω]; rw [integral_dirac]; norm_num
  have hx1_enn : (0 : ℝ≥0∞) < ENNReal.ofReal x₁ := ENNReal.ofReal_pos.mpr hx₁
  have hx12_enn : ENNReal.ofReal x₁ < ENNReal.ofReal x₂ :=
    (ENNReal.ofReal_lt_ofReal_iff (hx₁.trans hx₁₂)).mpr hx₁₂
  refine ⟨⟨hb₀, hd₀, hd₁, hb₁, hω, hγ, hα, ht, hx₁, hx₁₂, hγ500, hlt, hint, hmean⟩,
    theorem_mainth hb₀ hd₀ hd₁ hb₁ hω hγ hα ht ν hint hmean le_rfl,
    theorem_mainth2 hb₀ hd₀ hd₁ hb₁ hω hγ hα ht hx1_enn hx12_enn ν hint hmean,
    cor_Sx hb₀ hd₀ hd₁ hb₁ hω hγ hα ht hx₁ ν hint hmean,
    integral_popAncestralResistantCount hb₀ hd₀ b₁ d₁ ⟨hγ500.1.le, hγ500.2⟩ ν 500,
    lemma_TN_annexe_gen_repaired hb₀ hd₀ hγ500 ν le_rfl,
    lemma_TN_annexe_time_repaired hb₀ hd₀ hγ500 ν,
    theorem_mainth_zero_i_disproof hb₀ hd₀ hd₁ hb₁ hω hγ hα ht hlt ν hint hmean⟩

end Papers.arxiv_2303_04069
