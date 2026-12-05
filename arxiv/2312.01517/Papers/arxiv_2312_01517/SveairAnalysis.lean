module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis,
   Vasilis Tsilidis, "A novel comparison framework for epidemiological strategies applied to
   age-based restrictions versus horizontal lockdowns", arXiv:2312.01517,
   https://arxiv.org/abs/2312.01517. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01517.SveairModel

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Analytic Properties of the Age-Structured SVEAIR Basic Reproductive Number

This module establishes the analytic properties of the basic reproductive number `\mathcal{R}_0`
for the age-structured SVEAIR model of Bitsouni, Gialelis, and Tsilidis (`arXiv:2312.01517`)
under standard Lean axioms: congruence under rate modifications on `(0, ∞)`, transmission scaling,
monotonicity in transmission rates, antitonicity in symptomatic removal rates, positivity and
strict monotonicity, dominated convergence and continuity, and the unit upper bound on total
latent exit transitions.

## Main declarations

* `survivalI_congr_ae_on_Ioi`, `sveairR0_congr_rates`, `sveairR0_congr_on_Ioi`: invariance of
  `survivalI` and `sveairR0` under almost-everywhere or pointwise agreement of rates on `(0, ∞)`.
* `sveairR0_scale_transmission`, `sveairR0_scale_transmission_on_set`,
  `sveairR0_scale_transmission_on_support`: homogeneity of `sveairR0` under scaling transmission
  rates globally or on a superset of their positive-age support.
* `sveairR0_mono_transmission`, `survivalI_antitone_removal`, `sveairR0_antitone_removal`:
  monotonicity in `(β_A, β_I)` and antitonicity in `γ_I`.
* `sveairR0_pos`, `sveairR0_scale_strictMono`, `sveairR0_strictMono_of_pos`: strict positivity
  and strict monotonicity criteria for `sveairR0`.
* `tendsto_sveairR0_of_dominated`, `sveairR0_continuous_of_dominated`: dominated convergence and
  continuity of `sveairR0` with respect to parameter perturbations.
* `integral_k_mul_survivalE_eq`, `integral_k_mul_survivalE_le_one`,
  `fracEtoA_add_fracEtoIDirect_le_one`: fundamental theorem of calculus identity and unit upper
  bound on latent exit transition fractions.

## Source correspondence

* Appendix A and Section 2–3 analytic prerequisites on `\mathcal{R}_0`: congruence, scaling,
  monotonicity, antitonicity, continuity, and latent exit bounds.
-/

public section

namespace Papers.arxiv_2312_01517

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### Congruence of survival probabilities and R_0 under rate agreement -/

/-- Almost-everywhere agreement of `γ_I` on `(0, ∞)` implies agreement of `survivalI` on
`[0, ∞)`. -/
theorem survivalI_congr_ae_on_Ioi (P : SveairEpidemic) {βA₁ βI₁ γI₁ βA₂ βI₂ γI₂ : ℝ → ℝ}
    (hγI : γI₁ =ᵐ[volume.restrict (Set.Ioi 0)] γI₂) {s : ℝ} (hs : 0 ≤ s) :
    survivalI (P.withRates βA₁ βI₁ γI₁) s = survivalI (P.withRates βA₂ βI₂ γI₂) s := by
  rw [survivalI_def, survivalI_def, SveairEpidemic.withRates_γI, SveairEpidemic.withRates_γI,
    SveairEpidemic.withRates_μ, SveairEpidemic.withRates_μ]
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  have hγI' := (ae_restrict_iff' measurableSet_Ioi).mp hγI
  filter_upwards [hγI'] with τ hτ hτ_mem
  rw [uIoc_of_le hs] at hτ_mem
  rw [hτ hτ_mem.1]

/-- Almost-everywhere agreement of `(β_A, β_I, γ_I)` on `(0, ∞)` implies equality of
`sveairR0`. -/
theorem sveairR0_congr_rates (P : SveairEpidemic) {βA₁ βI₁ γI₁ βA₂ βI₂ γI₂ : ℝ → ℝ}
    (hβA : βA₁ =ᵐ[volume.restrict (Set.Ioi 0)] βA₂)
    (hβI : βI₁ =ᵐ[volume.restrict (Set.Ioi 0)] βI₂)
    (hγI : γI₁ =ᵐ[volume.restrict (Set.Ioi 0)] γI₂) :
    sveairR0 (P.withRates βA₁ βI₁ γI₁) = sveairR0 (P.withRates βA₂ βI₂ γI₂) := by
  have hA : transA (P.withRates βA₁ βI₁ γI₁) = transA (P.withRates βA₂ βI₂ γI₂) := by
    simp only [transA_def, SveairEpidemic.withRates_βA, survivalA_withRates]
    refine integral_congr_ae ?_
    filter_upwards [hβA] with s hs
    rw [hs]
  have hI : transI (P.withRates βA₁ βI₁ γI₁) = transI (P.withRates βA₂ βI₂ γI₂) := by
    simp only [transI_def, SveairEpidemic.withRates_βI]
    refine integral_congr_ae ?_
    filter_upwards [hβI, ae_restrict_mem measurableSet_Ioi] with s hs hs_mem
    rw [hs, survivalI_congr_ae_on_Ioi P hγI hs_mem.out.le]
  simp only [sveairR0_def, sveairRA_def, sveairRI_def, fracEtoA_withRates,
    fracEtoIDirect_withRates, fracAtoI_withRates, hA, hI, SveairEpidemic.withRates_N₀,
    SveairEpidemic.withRates_μ, SveairEpidemic.withRates_p, SveairEpidemic.withRates_ε,
    SveairEpidemic.withRates_ζ]

/-- Pointwise agreement of `(β_A, β_I, γ_I)` on `(0, ∞)` implies equality of `sveairR0`. -/
theorem sveairR0_congr_on_Ioi (P : SveairEpidemic) {βA₁ βI₁ γI₁ βA₂ βI₂ γI₂ : ℝ → ℝ}
    (hβA : ∀ s ∈ Set.Ioi 0, βA₁ s = βA₂ s)
    (hβI : ∀ s ∈ Set.Ioi 0, βI₁ s = βI₂ s)
    (hγI : ∀ s ∈ Set.Ioi 0, γI₁ s = γI₂ s) :
    sveairR0 (P.withRates βA₁ βI₁ γI₁) = sveairR0 (P.withRates βA₂ βI₂ γI₂) :=
  sveairR0_congr_rates P
    (ae_restrict_of_forall_mem measurableSet_Ioi hβA)
    (ae_restrict_of_forall_mem measurableSet_Ioi hβI)
    (ae_restrict_of_forall_mem measurableSet_Ioi hγI)

/-! ### Scaling, monotonicity, and positivity of R_0 -/

/-- Scaling both transmission rates `(β_A, β_I)` by a constant `c` scales `sveairR0` by `c`. -/
theorem sveairR0_scale_transmission (P : SveairEpidemic) (c : ℝ) :
    sveairR0 (P.withRates (fun s ↦ c * P.βA s) (fun s ↦ c * P.βI s) P.γI) = c * sveairR0 P := by
  have hA : transA (P.withRates (fun s ↦ c * P.βA s) (fun s ↦ c * P.βI s) P.γI) =
      c * transA P := by
    simp only [transA_def, SveairEpidemic.withRates_βA, survivalA_withRates]
    have h_eq : (fun s ↦ c * P.βA s * survivalA P s) =
        fun s ↦ c * (P.βA s * survivalA P s) := by
      ext s; ring
    rw [h_eq, integral_const_mul]
  have hI : transI (P.withRates (fun s ↦ c * P.βA s) (fun s ↦ c * P.βI s) P.γI) =
      c * transI P := by
    simp only [transI_def, SveairEpidemic.withRates_βI, survivalI_withRates_of_eq]
    have h_eq : (fun s ↦ c * P.βI s * survivalI P s) =
        fun s ↦ c * (P.βI s * survivalI P s) := by
      ext s; ring
    rw [h_eq, integral_const_mul]
  simp only [sveairR0_def, sveairRA_def, sveairRI_def, fracEtoA_withRates,
    fracEtoIDirect_withRates, fracAtoI_withRates, hA, hI, SveairEpidemic.withRates_N₀,
    SveairEpidemic.withRates_μ, SveairEpidemic.withRates_p, SveairEpidemic.withRates_ε,
    SveairEpidemic.withRates_ζ]
  ring

/-- Scaling transmission rates on a set `Λ` that contains their positive-age support scales
`sveairR0` by the same factor `c`. -/
theorem sveairR0_scale_transmission_on_set (P : SveairEpidemic) (Λ : Set ℝ) (c : ℝ)
    {βA' βI' : ℝ → ℝ}
    (h_on : ∀ s ∈ Set.Ioi 0, s ∈ Λ → βA' s = c * P.βA s ∧ βI' s = c * P.βI s)
    (h_off : ∀ s ∈ Set.Ioi 0, s ∉ Λ → P.βA s = 0 ∧ P.βI s = 0)
    (h_eq_off : ∀ s ∈ Set.Ioi 0, s ∉ Λ → βA' s = P.βA s ∧ βI' s = P.βI s) :
    sveairR0 (P.withRates βA' βI' P.γI) = c * sveairR0 P := by
  rw [← sveairR0_scale_transmission P c]
  refine sveairR0_congr_on_Ioi P (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  · by_cases hsΛ : s ∈ Λ
    · exact (h_on s hs hsΛ).1
    · rw [(h_eq_off s hs hsΛ).1, (h_off s hs hsΛ).1, mul_zero]
  · by_cases hsΛ : s ∈ Λ
    · exact (h_on s hs hsΛ).2
    · rw [(h_eq_off s hs hsΛ).2, (h_off s hs hsΛ).2, mul_zero]

/-- Scaling transmission rates on `[0, T)` scales `sveairR0` by `c` whenever both transmission
rates vanish outside `[0, T)`. -/
theorem sveairR0_scale_transmission_on_support (P : SveairEpidemic) (T c : ℝ)
    (h_supp : ∀ s ∉ Set.Ico 0 T, P.βA s = 0 ∧ P.βI s = 0) :
    sveairR0 (P.withRates (fun s ↦ if s ∈ Set.Ico 0 T then c * P.βA s else P.βA s)
      (fun s ↦ if s ∈ Set.Ico 0 T then c * P.βI s else P.βI s) P.γI) = c * sveairR0 P := by
  refine sveairR0_scale_transmission_on_set P (Set.Ico 0 T) c ?_ (fun s _ hs ↦ h_supp s hs) ?_
  · intro s _ hs
    simp [hs]
  · intro s _ hs
    simp [hs]

/-- Monotonicity of `sveairR0` with respect to pointwise increases in `(β_A, β_I)` on `(0, ∞)`. -/
theorem sveairR0_mono_transmission (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P)
    {βA' βI' : ℝ → ℝ} (hβ : ∀ s ∈ Set.Ioi 0, P.βA s ≤ βA' s ∧ P.βI s ≤ βI' s)
    (hiA : IntegrableOn (fun s ↦ P.βA s * survivalA P s) (Set.Ioi 0))
    (hiA' : IntegrableOn (fun s ↦ βA' s * survivalA P s) (Set.Ioi 0))
    (hiI : IntegrableOn (fun s ↦ P.βI s * survivalI P s) (Set.Ioi 0))
    (hiI' : IntegrableOn (fun s ↦ βI' s * survivalI P s) (Set.Ioi 0)) :
    sveairR0 P ≤ sveairR0 (P.withRates βA' βI' P.γI) := by
  have hA : transA P ≤ transA (P.withRates βA' βI' P.γI) := by
    simp only [transA_def, SveairEpidemic.withRates_βA, survivalA_withRates]
    exact setIntegral_mono_on hiA hiA' measurableSet_Ioi fun s hs ↦
      mul_le_mul_of_nonneg_right (hβ s hs).1 (survivalA_pos P s).le
  have hI : transI P ≤ transI (P.withRates βA' βI' P.γI) := by
    simp only [transI_def, SveairEpidemic.withRates_βI, survivalI_withRates_of_eq]
    exact setIntegral_mono_on hiI hiI' measurableSet_Ioi fun s hs ↦
      mul_le_mul_of_nonneg_right (hβ s hs).2 (survivalI_pos P s).le
  have hRA : sveairRA P ≤ sveairRA (P.withRates βA' βI' P.γI) := by
    simp only [sveairRA_def, fracEtoA_withRates]
    exact mul_le_mul_of_nonneg_left hA (fracEtoA_nonneg P hP)
  have hRI : sveairRI P ≤ sveairRI (P.withRates βA' βI' P.γI) := by
    simp only [sveairRI_def, fracEtoIDirect_withRates, fracEtoA_withRates, fracAtoI_withRates]
    exact mul_le_mul_of_nonneg_left hI
      (add_nonneg (fracEtoIDirect_nonneg P hP)
        (mul_nonneg (fracEtoA_nonneg P hP) (fracAtoI_nonneg P hP)))
  simp only [sveairR0_def, SveairEpidemic.withRates_N₀, SveairEpidemic.withRates_μ,
    SveairEpidemic.withRates_p, SveairEpidemic.withRates_ε, SveairEpidemic.withRates_ζ]
  exact mul_le_mul_of_nonneg_left (add_le_add hRA hRI) (dfe_effectiveSusceptible_nonneg hP)

/-- Antitonicity of `survivalI` with respect to pointwise increases in `γ_I` on `(0, ∞)`. -/
theorem survivalI_antitone_removal (P : SveairEpidemic) {γI' : ℝ → ℝ}
    (hγ : ∀ s ∈ Set.Ioi 0, P.γI s ≤ γI' s) {s : ℝ} (hs : 0 ≤ s)
    (hi : IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 s)
    (hi' : IntervalIntegrable (fun τ ↦ γI' τ + P.μ) volume 0 s) :
    survivalI (P.withRates P.βA P.βI γI') s ≤ survivalI P s := by
  simp only [survivalI_def, SveairEpidemic.withRates_γI, SveairEpidemic.withRates_μ]
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  refine intervalIntegral.integral_mono_on_of_le_Ioo hs hi hi' fun τ hτ ↦ ?_
  exact add_le_add_left (hγ τ hτ.1) P.μ

/-- Antitonicity of `sveairR0` with respect to pointwise increases in `γ_I` on `(0, ∞)`. -/
theorem sveairR0_antitone_removal (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P)
    {γI' : ℝ → ℝ} (hγ : ∀ s ∈ Set.Ioi 0, P.γI s ≤ γI' s)
    (hi_γ : ∀ s, 0 ≤ s → IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 s)
    (hi_γ' : ∀ s, 0 ≤ s → IntervalIntegrable (fun τ ↦ γI' τ + P.μ) volume 0 s)
    (hiI' : IntegrableOn
      (fun s ↦ P.βI s * survivalI (P.withRates P.βA P.βI γI') s) (Set.Ioi 0))
    (hiI : IntegrableOn (fun s ↦ P.βI s * survivalI P s) (Set.Ioi 0)) :
    sveairR0 (P.withRates P.βA P.βI γI') ≤ sveairR0 P := by
  have hI : transI (P.withRates P.βA P.βI γI') ≤ transI P := by
    simp only [transI_def, SveairEpidemic.withRates_βI]
    exact setIntegral_mono_on hiI' hiI measurableSet_Ioi fun s hs ↦
      mul_le_mul_of_nonneg_left
        (survivalI_antitone_removal P hγ hs.le (hi_γ s hs.le) (hi_γ' s hs.le))
        (hP.βI_nonneg s)
  have hRI : sveairRI (P.withRates P.βA P.βI γI') ≤ sveairRI P := by
    simp only [sveairRI_def, fracEtoIDirect_withRates, fracEtoA_withRates, fracAtoI_withRates]
    exact mul_le_mul_of_nonneg_left hI
      (add_nonneg (fracEtoIDirect_nonneg P hP)
        (mul_nonneg (fracEtoA_nonneg P hP) (fracAtoI_nonneg P hP)))
  simp only [sveairR0_def, sveairRA_def, transA_withRates_of_eq, fracEtoA_withRates,
    SveairEpidemic.withRates_N₀, SveairEpidemic.withRates_μ, SveairEpidemic.withRates_p,
    SveairEpidemic.withRates_ε, SveairEpidemic.withRates_ζ]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right hRI (fracEtoA P * transA P)) (dfe_effectiveSusceptible_nonneg hP)

/-- Strict positivity of `sveairR0` when `N₀ > 0` and at least one infectious pathway is
positive. -/
theorem sveairR0_pos {P : SveairEpidemic} (hP : IsNonnegSveairEpidemic P) (hN₀ : 0 < P.N₀)
    (hR : 0 < sveairRA P ∨ 0 < sveairRI P) :
    0 < sveairR0 P := by
  rw [sveairR0_def]
  have h_sum : 0 < sveairRA P + sveairRI P := by
    rcases hR with hA | hI
    · exact add_pos_of_pos_of_nonneg hA (sveairRI_nonneg P hP)
    · exact add_pos_of_nonneg_of_pos (sveairRA_nonneg P hP) hI
  exact mul_pos (dfe_effectiveSusceptible_pos hP hN₀) h_sum

/-- Strict monotonicity of `sveairR0` in a uniform transmission scaling factor when
`sveairR0 P > 0`. -/
theorem sveairR0_scale_strictMono {P : SveairEpidemic} (hR : 0 < sveairR0 P) :
    StrictMono (fun c : ℝ ↦ sveairR0 (P.withRates (fun s ↦ c * P.βA s)
      (fun s ↦ c * P.βI s) P.γI)) := by
  intro c₁ c₂ hc
  dsimp only
  rw [sveairR0_scale_transmission, sveairR0_scale_transmission]
  exact mul_lt_mul_of_pos_right hc hR

/-- Strict monotonicity of `sveairR0` when transmission rates increase weakly on `(0, ∞)` and
strictly on an active pathway with positive progression weight. -/
theorem sveairR0_strictMono_of_pos (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P)
    (hN₀ : 0 < P.N₀) {βA₁ βA₂ βI₁ βI₂ : ℝ → ℝ}
    (hβA : ∀ s ∈ Set.Ioi 0, βA₁ s ≤ βA₂ s)
    (hβI : ∀ s ∈ Set.Ioi 0, βI₁ s ≤ βI₂ s)
    (hiA₁ : IntegrableOn (fun s ↦ βA₁ s * survivalA P s) (Set.Ioi 0))
    (hiA₂ : IntegrableOn (fun s ↦ βA₂ s * survivalA P s) (Set.Ioi 0))
    (hiI₁ : IntegrableOn (fun s ↦ βI₁ s * survivalI P s) (Set.Ioi 0))
    (hiI₂ : IntegrableOn (fun s ↦ βI₂ s * survivalI P s) (Set.Ioi 0))
    (h_strict : (0 < fracEtoA P ∧ 0 < ∫ s in Set.Ioi 0, (βA₂ s - βA₁ s) * survivalA P s) ∨
      (0 < fracEtoIDirect P + fracEtoA P * fracAtoI P ∧
        0 < ∫ s in Set.Ioi 0, (βI₂ s - βI₁ s) * survivalI P s)) :
    sveairR0 (P.withRates βA₁ βI₁ P.γI) < sveairR0 (P.withRates βA₂ βI₂ P.γI) := by
  have hA_le : transA (P.withRates βA₁ βI₁ P.γI) ≤ transA (P.withRates βA₂ βI₂ P.γI) := by
    simp only [transA_def, SveairEpidemic.withRates_βA, survivalA_withRates]
    exact setIntegral_mono_on hiA₁ hiA₂ measurableSet_Ioi fun s hs ↦
      mul_le_mul_of_nonneg_right (hβA s hs) (survivalA_pos P s).le
  have hI_le : transI (P.withRates βA₁ βI₁ P.γI) ≤ transI (P.withRates βA₂ βI₂ P.γI) := by
    simp only [transI_def, SveairEpidemic.withRates_βI, survivalI_withRates_of_eq]
    exact setIntegral_mono_on hiI₁ hiI₂ measurableSet_Ioi fun s hs ↦
      mul_le_mul_of_nonneg_right (hβI s hs) (survivalI_pos P s).le
  have h_sum_lt : sveairRA (P.withRates βA₁ βI₁ P.γI) + sveairRI (P.withRates βA₁ βI₁ P.γI) <
      sveairRA (P.withRates βA₂ βI₂ P.γI) + sveairRI (P.withRates βA₂ βI₂ P.γI) := by
    rcases h_strict with ⟨hE, hA_diff⟩ | ⟨hEI, hI_diff⟩
    · have hA_lt : transA (P.withRates βA₁ βI₁ P.γI) < transA (P.withRates βA₂ βI₂ P.γI) := by
        simp only [transA_def, SveairEpidemic.withRates_βA, survivalA_withRates]
        have hsub : (fun s ↦ (βA₂ s - βA₁ s) * survivalA P s) =
            fun s ↦ βA₂ s * survivalA P s - βA₁ s * survivalA P s := by
          ext s; ring
        rw [hsub, integral_sub hiA₂ hiA₁] at hA_diff
        linarith
      have hRA_lt : sveairRA (P.withRates βA₁ βI₁ P.γI) <
          sveairRA (P.withRates βA₂ βI₂ P.γI) := by
        simp only [sveairRA_def, fracEtoA_withRates]
        exact mul_lt_mul_of_pos_left hA_lt hE
      have hRI_le : sveairRI (P.withRates βA₁ βI₁ P.γI) ≤
          sveairRI (P.withRates βA₂ βI₂ P.γI) := by
        simp only [sveairRI_def, fracEtoIDirect_withRates, fracEtoA_withRates, fracAtoI_withRates]
        exact mul_le_mul_of_nonneg_left hI_le
          (add_nonneg (fracEtoIDirect_nonneg P hP)
            (mul_nonneg (fracEtoA_nonneg P hP) (fracAtoI_nonneg P hP)))
      exact add_lt_add_of_lt_of_le hRA_lt hRI_le
    · have hI_lt : transI (P.withRates βA₁ βI₁ P.γI) < transI (P.withRates βA₂ βI₂ P.γI) := by
        simp only [transI_def, SveairEpidemic.withRates_βI, survivalI_withRates_of_eq]
        have hsub : (fun s ↦ (βI₂ s - βI₁ s) * survivalI P s) =
            fun s ↦ βI₂ s * survivalI P s - βI₁ s * survivalI P s := by
          ext s; ring
        rw [hsub, integral_sub hiI₂ hiI₁] at hI_diff
        linarith
      have hRA_le : sveairRA (P.withRates βA₁ βI₁ P.γI) ≤
          sveairRA (P.withRates βA₂ βI₂ P.γI) := by
        simp only [sveairRA_def, fracEtoA_withRates]
        exact mul_le_mul_of_nonneg_left hA_le (fracEtoA_nonneg P hP)
      have hRI_lt : sveairRI (P.withRates βA₁ βI₁ P.γI) <
          sveairRI (P.withRates βA₂ βI₂ P.γI) := by
        simp only [sveairRI_def, fracEtoIDirect_withRates, fracEtoA_withRates, fracAtoI_withRates]
        exact mul_lt_mul_of_pos_left hI_lt hEI
      exact add_lt_add_of_le_of_lt hRA_le hRI_lt
  simp only [sveairR0_def, SveairEpidemic.withRates_N₀, SveairEpidemic.withRates_μ,
    SveairEpidemic.withRates_p, SveairEpidemic.withRates_ε, SveairEpidemic.withRates_ζ]
  exact mul_lt_mul_of_pos_left h_sum_lt (dfe_effectiveSusceptible_pos hP hN₀)

/-! ### Dominated convergence and continuity of R_0 -/

private theorem survivalA_aestronglyMeasurable (P : SveairEpidemic)
    (hf : ∀ T, 0 ≤ T →
      IntervalIntegrable (fun τ ↦ P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) volume 0 T) :
    AEStronglyMeasurable (survivalA P) (volume.restrict (Set.Ioi 0)) := by
  have hfun : survivalA P =
      fun x ↦ Real.exp (- ∫ τ in (0 : ℝ)..x, (P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ)) :=
    funext (survivalA_def P)
  have hcont : ContinuousOn (survivalA P) (Set.Ioi 0) := by
    intro s hs
    have hs1 : 0 ≤ s + 1 := by linarith [hs.out]
    have hc : ContinuousOn
        (fun x ↦ ∫ τ in (0 : ℝ)..x, (P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ))
        [[(0 : ℝ), s + 1]] :=
      intervalIntegral.continuousOn_primitive_interval' (hf (s + 1) hs1) left_mem_uIcc
    have h_exp : ContinuousOn (survivalA P) (Set.Icc 0 (s + 1)) := by
      rw [uIcc_of_le hs1] at hc
      rw [hfun]
      exact Real.continuous_exp.comp_continuousOn hc.neg
    have h_mem : Set.Icc 0 (s + 1) ∈ 𝓝 s := Icc_mem_nhds hs.out (by linarith)
    exact (h_exp.continuousAt h_mem).continuousWithinAt
  exact hcont.aestronglyMeasurable measurableSet_Ioi

private theorem survivalI_aestronglyMeasurable (P : SveairEpidemic)
    (hf : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 T) :
    AEStronglyMeasurable (survivalI P) (volume.restrict (Set.Ioi 0)) := by
  have hfun : survivalI P = fun x ↦ Real.exp (- ∫ τ in (0 : ℝ)..x, (P.γI τ + P.μ)) :=
    funext (survivalI_def P)
  have hcont : ContinuousOn (survivalI P) (Set.Ioi 0) := by
    intro s hs
    have hs1 : 0 ≤ s + 1 := by linarith [hs.out]
    have hc : ContinuousOn (fun x ↦ ∫ τ in (0 : ℝ)..x, (P.γI τ + P.μ)) [[(0 : ℝ), s + 1]] :=
      intervalIntegral.continuousOn_primitive_interval' (hf (s + 1) hs1) left_mem_uIcc
    have h_exp : ContinuousOn (survivalI P) (Set.Icc 0 (s + 1)) := by
      rw [uIcc_of_le hs1] at hc
      rw [hfun]
      exact Real.continuous_exp.comp_continuousOn hc.neg
    have h_mem : Set.Icc 0 (s + 1) ∈ 𝓝 s := Icc_mem_nhds hs.out (by linarith)
    exact (h_exp.continuousAt h_mem).continuousWithinAt
  exact hcont.aestronglyMeasurable measurableSet_Ioi

/-- Dominated convergence for `sveairR0` along a countably generated filter of rate
perturbations. -/
theorem tendsto_sveairR0_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P)
    (βA' βI' γI' : ι → ℝ → ℝ) (βA₀ βI₀ γI₀ : ℝ → ℝ)
    (B_A B_I : ℝ → ℝ)
    (hA_int : ∀ T, 0 ≤ T →
      IntervalIntegrable (fun τ ↦ P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) volume 0 T)
    (hγ_int : ∀ᶠ n in l, ∀ T, 0 ≤ T →
      IntervalIntegrable (fun τ ↦ γI' n τ + P.μ) volume 0 T)
    (hγ_nonneg : ∀ᶠ n in l, ∀ τ, 0 ≤ γI' n τ)
    (hγ_bound : ∀ s > 0, ∃ G : ℝ → ℝ, IntervalIntegrable G volume 0 s ∧
      ∀ᶠ n in l, ∀ᵐ τ, τ ∈ Ι 0 s → ‖γI' n τ + P.μ‖ ≤ G τ)
    (hγ_lim : ∀ s > 0, ∀ᵐ τ, τ ∈ Ι 0 s →
      Tendsto (fun n ↦ γI' n τ + P.μ) l (𝓝 (γI₀ τ + P.μ)))
    (hβA_meas : ∀ᶠ n in l, AEStronglyMeasurable (βA' n) (volume.restrict (Set.Ioi 0)))
    (hβI_meas : ∀ᶠ n in l, AEStronglyMeasurable (βI' n) (volume.restrict (Set.Ioi 0)))
    (hB_A_int : IntegrableOn B_A (Set.Ioi 0))
    (hB_I_int : IntegrableOn B_I (Set.Ioi 0))
    (hβA_bound : ∀ᶠ n in l, ∀ᵐ s ∂volume.restrict (Set.Ioi 0), ‖βA' n s‖ ≤ B_A s)
    (hβI_bound : ∀ᶠ n in l, ∀ᵐ s ∂volume.restrict (Set.Ioi 0), ‖βI' n s‖ ≤ B_I s)
    (hβA_lim : ∀ᵐ s ∂volume.restrict (Set.Ioi 0), Tendsto (fun n ↦ βA' n s) l (𝓝 (βA₀ s)))
    (hβI_lim : ∀ᵐ s ∂volume.restrict (Set.Ioi 0), Tendsto (fun n ↦ βI' n s) l (𝓝 (βI₀ s))) :
    Tendsto (fun n ↦ sveairR0 (P.withRates (βA' n) (βI' n) (γI' n))) l
      (𝓝 (sveairR0 (P.withRates βA₀ βI₀ γI₀))) := by
  have hS_A_meas : AEStronglyMeasurable (survivalA P) (volume.restrict (Set.Ioi 0)) :=
    survivalA_aestronglyMeasurable P hA_int
  have h_transA :
      Tendsto (fun n ↦ transA (P.withRates (βA' n) (βI' n) (γI' n))) l
        (𝓝 (transA (P.withRates βA₀ βI₀ γI₀))) := by
    simp only [transA_def, SveairEpidemic.withRates_βA, survivalA_withRates]
    refine tendsto_integral_filter_of_dominated_convergence B_A ?_ ?_ hB_A_int ?_
    · filter_upwards [hβA_meas] with n hn
      exact hn.mul hS_A_meas
    · filter_upwards [hβA_bound] with n hn
      rw [ae_restrict_iff' measurableSet_Ioi] at hn ⊢
      filter_upwards [hn] with s hs_bound hs_mem
      have hs_le : survivalA P s ≤ 1 :=
        survivalA_le_one P hP hs_mem.out.le (hA_int s hs_mem.out.le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (survivalA_pos P s)]
      calc
        |βA' n s| * survivalA P s ≤ |βA' n s| * 1 :=
          mul_le_mul_of_nonneg_left hs_le (abs_nonneg _)
        _ = ‖βA' n s‖ := by rw [mul_one, Real.norm_eq_abs]
        _ ≤ B_A s := hs_bound hs_mem
    · filter_upwards [hβA_lim] with s hs
      exact hs.mul tendsto_const_nhds
  have h_transI :
      Tendsto (fun n ↦ transI (P.withRates (βA' n) (βI' n) (γI' n))) l
        (𝓝 (transI (P.withRates βA₀ βI₀ γI₀))) := by
    simp only [transI_def, SveairEpidemic.withRates_βI]
    refine tendsto_integral_filter_of_dominated_convergence B_I ?_ ?_ hB_I_int ?_
    · filter_upwards [hβI_meas, hγ_int] with n hn_β hn_γ
      refine hn_β.mul (survivalI_aestronglyMeasurable (P.withRates (βA' n) (βI' n) (γI' n)) ?_)
      simpa only [SveairEpidemic.withRates_γI, SveairEpidemic.withRates_μ] using hn_γ
    · filter_upwards [hβI_bound, hγ_int, hγ_nonneg] with n hn_β hn_γ hn_nn
      rw [ae_restrict_iff' measurableSet_Ioi] at hn_β ⊢
      filter_upwards [hn_β] with s hs_bound hs_mem
      have hP' : IsNonnegSveairEpidemic (P.withRates (fun _ ↦ 0) (fun _ ↦ 0) (γI' n)) :=
        hP.withRates (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hn_nn
      have hs_eq : survivalI (P.withRates (βA' n) (βI' n) (γI' n)) s =
          survivalI (P.withRates (fun _ ↦ 0) (fun _ ↦ 0) (γI' n)) s := by
        simp only [survivalI_def, SveairEpidemic.withRates_γI, SveairEpidemic.withRates_μ]
      have hs_le : survivalI (P.withRates (βA' n) (βI' n) (γI' n)) s ≤ 1 := by
        rw [hs_eq]
        exact survivalI_le_one (P.withRates (fun _ ↦ 0) (fun _ ↦ 0) (γI' n)) hP'
          hs_mem.out.le (by
            simpa only [SveairEpidemic.withRates_γI, SveairEpidemic.withRates_μ] using
              hn_γ s hs_mem.out.le)
      have hs_pos : 0 < survivalI (P.withRates (βA' n) (βI' n) (γI' n)) s :=
        survivalI_pos _ s
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos]
      calc
        |βI' n s| * survivalI (P.withRates (βA' n) (βI' n) (γI' n)) s
            ≤ |βI' n s| * 1 := mul_le_mul_of_nonneg_left hs_le (abs_nonneg _)
        _ = ‖βI' n s‖ := by rw [mul_one, Real.norm_eq_abs]
        _ ≤ B_I s := hs_bound hs_mem
    · rw [ae_restrict_iff' measurableSet_Ioi]
      have hβI_lim' := (ae_restrict_iff' measurableSet_Ioi).mp hβI_lim
      filter_upwards [hβI_lim'] with s hs_lim hs_mem
      have h_int_lim :
          Tendsto (fun n ↦ ∫ τ in (0 : ℝ)..s, (γI' n τ + P.μ)) l
            (𝓝 (∫ τ in (0 : ℝ)..s, (γI₀ τ + P.μ))) := by
        obtain ⟨G, hG_int, hG_bound⟩ := hγ_bound s hs_mem.out
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence G
          ?_ hG_bound hG_int (hγ_lim s hs_mem.out)
        filter_upwards [hγ_int] with n hn
        have h_int := hn s hs_mem.out.le
        rw [intervalIntegrable_iff] at h_int
        exact h_int.aestronglyMeasurable
      have h_surv_lim :
          Tendsto (fun n ↦ survivalI (P.withRates (βA' n) (βI' n) (γI' n)) s) l
            (𝓝 (survivalI (P.withRates βA₀ βI₀ γI₀) s)) := by
        simp only [survivalI_def, SveairEpidemic.withRates_γI, SveairEpidemic.withRates_μ]
        exact Real.continuous_exp.continuousAt.tendsto.comp h_int_lim.neg
      exact (hs_lim hs_mem).mul h_surv_lim
  have hRA :
      Tendsto (fun n ↦ sveairRA (P.withRates (βA' n) (βI' n) (γI' n))) l
        (𝓝 (sveairRA (P.withRates βA₀ βI₀ γI₀))) := by
    simp only [sveairRA_def, fracEtoA_withRates]
    exact tendsto_const_nhds.mul h_transA
  have hRI :
      Tendsto (fun n ↦ sveairRI (P.withRates (βA' n) (βI' n) (γI' n))) l
        (𝓝 (sveairRI (P.withRates βA₀ βI₀ γI₀))) := by
    simp only [sveairRI_def, fracEtoIDirect_withRates, fracEtoA_withRates, fracAtoI_withRates]
    exact tendsto_const_nhds.mul h_transI
  simp only [sveairR0_def, SveairEpidemic.withRates_N₀, SveairEpidemic.withRates_μ,
    SveairEpidemic.withRates_p, SveairEpidemic.withRates_ε, SveairEpidemic.withRates_ζ]
  exact tendsto_const_nhds.mul (hRA.add hRI)

/-- Continuity of `sveairR0` at `x₀` under locally dominated continuous rate families. -/
theorem sveairR0_continuous_of_dominated {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P)
    (x₀ : X) (βA' βI' γI' : X → ℝ → ℝ) (B_A B_I : ℝ → ℝ)
    (hA_int : ∀ T, 0 ≤ T →
      IntervalIntegrable (fun τ ↦ P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) volume 0 T)
    (hγ_int : ∀ᶠ x in 𝓝 x₀, ∀ T, 0 ≤ T →
      IntervalIntegrable (fun τ ↦ γI' x τ + P.μ) volume 0 T)
    (hγ_nonneg : ∀ᶠ x in 𝓝 x₀, ∀ τ, 0 ≤ γI' x τ)
    (hγ_bound : ∀ s > 0, ∃ G : ℝ → ℝ, IntervalIntegrable G volume 0 s ∧
      ∀ᶠ x in 𝓝 x₀, ∀ᵐ τ, τ ∈ Ι 0 s → ‖γI' x τ + P.μ‖ ≤ G τ)
    (hγ_cont : ∀ s > 0, ∀ᵐ τ, τ ∈ Ι 0 s → ContinuousAt (fun x ↦ γI' x τ) x₀)
    (hβA_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (βA' x) (volume.restrict (Set.Ioi 0)))
    (hβI_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (βI' x) (volume.restrict (Set.Ioi 0)))
    (hB_A_int : IntegrableOn B_A (Set.Ioi 0))
    (hB_I_int : IntegrableOn B_I (Set.Ioi 0))
    (hβA_bound : ∀ᶠ x in 𝓝 x₀, ∀ᵐ s ∂volume.restrict (Set.Ioi 0), ‖βA' x s‖ ≤ B_A s)
    (hβI_bound : ∀ᶠ x in 𝓝 x₀, ∀ᵐ s ∂volume.restrict (Set.Ioi 0), ‖βI' x s‖ ≤ B_I s)
    (hβA_cont : ∀ᵐ s ∂volume.restrict (Set.Ioi 0), ContinuousAt (fun x ↦ βA' x s) x₀)
    (hβI_cont : ∀ᵐ s ∂volume.restrict (Set.Ioi 0), ContinuousAt (fun x ↦ βI' x s) x₀) :
    ContinuousAt (fun x ↦ sveairR0 (P.withRates (βA' x) (βI' x) (γI' x))) x₀ := by
  refine tendsto_sveairR0_of_dominated P hP βA' βI' γI' (βA' x₀) (βI' x₀) (γI' x₀)
    B_A B_I hA_int hγ_int hγ_nonneg hγ_bound ?_ hβA_meas hβI_meas hB_A_int hB_I_int
    hβA_bound hβI_bound hβA_cont hβI_cont
  intro s hs
  filter_upwards [hγ_cont s hs] with τ hτ_cont hτ_mem
  exact (hτ_cont hτ_mem).add tendsto_const_nhds

/-! ### Latent exit transition-fraction bound -/

/-- Exact integral of the total exposed exit hazard weighted by `survivalE` over `[0, T]`. -/
theorem integral_k_mul_survivalE_eq (P : SveairEpidemic) {T : ℝ}
    (hi : IntervalIntegrable (fun τ ↦ P.k τ + P.μ) volume 0 T) :
    ∫ s in (0 : ℝ)..T, (P.k s + P.μ) * survivalE P s = 1 - survivalE P T := by
  let g : ℝ → ℝ := fun s ↦ - ∫ τ in (0 : ℝ)..s, (P.k τ + P.μ)
  have h_surv_eq : survivalE P = fun s ↦ Real.exp (g s) := funext (survivalE_def P)
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T :=
    (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg
  have hcomp : IsCompact (g '' uIcc 0 T) := isCompact_uIcc.image_of_continuousOn hg_ac.continuousOn
  obtain ⟨M₁, hM₁⟩ := hcomp.bddBelow
  obtain ⟨M₂, hM₂⟩ := hcomp.bddAbove
  obtain ⟨K, hK⟩ :=
    (Real.contDiff_exp.contDiffOn (n := 1) (s := Set.Icc M₁ M₂)).exists_lipschitzOnWith
      (by decide) (convex_Icc M₁ M₂) isCompact_Icc
  have hmaps : MapsTo g (uIcc 0 T) (Set.Icc M₁ M₂) := by
    intro s hs
    exact ⟨hM₁ ⟨s, hs, rfl⟩, hM₂ ⟨s, hs, rfl⟩⟩
  have h_surv_ac : AbsolutelyContinuousOnInterval (survivalE P) 0 T := by
    rw [h_surv_eq]
    exact hK.comp_absolutelyContinuousOnInterval hmaps hg_ac
  have h_ftc : ∫ s in (0 : ℝ)..T, deriv (survivalE P) s = survivalE P T - survivalE P 0 :=
    h_surv_ac.integral_deriv_eq_sub
  have h_ae : ∀ᵐ s, s ∈ uIoc 0 T →
      deriv (survivalE P) s = -(P.k s + P.μ) * survivalE P s := by
    filter_upwards [hi.ae_hasDerivAt_integral] with s hs_int hs_mem
    have hs_mem' : s ∈ uIcc 0 T := uIoc_subset_uIcc hs_mem
    have h_deriv : HasDerivAt (survivalE P) (-(P.k s + P.μ) * survivalE P s) s := by
      have h1 : HasDerivAt g (-(P.k s + P.μ)) s := (hs_int hs_mem' 0 left_mem_uIcc).neg
      rw [h_surv_eq]
      rw [show -(P.k s + P.μ) * Real.exp (g s) = Real.exp (g s) * -(P.k s + P.μ) by ring]
      exact h1.exp
    exact h_deriv.deriv
  have h_int_neg : ∫ s in (0 : ℝ)..T, (-(P.k s + P.μ) * survivalE P s) =
      survivalE P T - 1 := by
    rw [← intervalIntegral.integral_congr_ae h_ae, h_ftc, survivalE_zero]
  have h_eq : (fun s ↦ -(P.k s + P.μ) * survivalE P s) =
      fun s ↦ -((P.k s + P.μ) * survivalE P s) := by
    ext s; ring
  rw [h_eq, intervalIntegral.integral_neg] at h_int_neg
  linarith

/-- Finite-age upper bound `∫₀^T k(s) S_E(s) ds ≤ 1` on exposed exits. -/
theorem integral_k_mul_survivalE_le_one (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P)
    {T : ℝ} (hT : 0 ≤ T) (hi : IntervalIntegrable (fun τ ↦ P.k τ + P.μ) volume 0 T) :
    ∫ s in (0 : ℝ)..T, P.k s * survivalE P s ≤ 1 := by
  have h_surv_eq : survivalE P = fun x ↦ Real.exp (- ∫ τ in (0 : ℝ)..x, (P.k τ + P.μ)) :=
    funext (survivalE_def P)
  have hc_int : ContinuousOn (fun x ↦ ∫ τ in (0 : ℝ)..x, (P.k τ + P.μ)) (uIcc 0 T) :=
    intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hc_surv : ContinuousOn (survivalE P) (uIcc 0 T) := by
    rw [h_surv_eq]
    exact Real.continuous_exp.comp_continuousOn hc_int.neg
  have hi_k : IntervalIntegrable P.k volume 0 T := by
    simpa using hi.sub (intervalIntegrable_const (c := P.μ))
  have hi_ks : IntervalIntegrable (fun s ↦ P.k s * survivalE P s) volume 0 T :=
    hi_k.mul_continuousOn hc_surv
  have hi_kμs : IntervalIntegrable (fun s ↦ (P.k s + P.μ) * survivalE P s) volume 0 T :=
    hi.mul_continuousOn hc_surv
  have h_mono : ∫ s in (0 : ℝ)..T, P.k s * survivalE P s ≤
      ∫ s in (0 : ℝ)..T, (P.k s + P.μ) * survivalE P s := by
    refine intervalIntegral.integral_mono_on hT hi_ks hi_kμs fun s _ ↦ ?_
    have hle : P.k s ≤ P.k s + P.μ := le_add_of_nonneg_right hP.μ_nonneg
    exact mul_le_mul_of_nonneg_right hle (survivalE_pos P s).le
  rw [integral_k_mul_survivalE_eq P hi] at h_mono
  linarith [survivalE_pos P T]

/-- Total progression probability out of the exposed compartment `E` is at most `1`. -/
theorem fracEtoA_add_fracEtoIDirect_le_one (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P)
    (hi_k : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ P.k τ + P.μ) volume 0 T)
    (hiA : IntegrableOn (fun s ↦ P.k s * P.q s * survivalE P s) (Set.Ioi 0))
    (hiI : IntegrableOn (fun s ↦ P.k s * (1 - P.q s) * survivalE P s) (Set.Ioi 0)) :
    fracEtoA P + fracEtoIDirect P ≤ 1 := by
  have h_sum_eq : (fun s ↦ P.k s * P.q s * survivalE P s + P.k s * (1 - P.q s) * survivalE P s) =
      fun s ↦ P.k s * survivalE P s := by
    ext s; ring
  have hi_sum : IntegrableOn (fun s ↦ P.k s * survivalE P s) (Set.Ioi 0) :=
    (hiA.add hiI).congr_fun (fun s _ ↦ by simp only [Pi.add_apply]; ring) (by measurability)
  have h_eq : fracEtoA P + fracEtoIDirect P = ∫ s in Set.Ioi 0, P.k s * survivalE P s := by
    rw [fracEtoA_def, fracEtoIDirect_def, ← integral_add hiA hiI]
    simp_rw [h_sum_eq]
  rw [h_eq]
  have h_tendsto :
      Tendsto (fun T : ℝ ↦ ∫ s in (0 : ℝ)..T, P.k s * survivalE P s) atTop
        (𝓝 (∫ s in Set.Ioi 0, P.k s * survivalE P s)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hi_sum tendsto_id
  refine le_of_tendsto h_tendsto ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with T hT
  exact integral_k_mul_survivalE_le_one P hP hT (hi_k T hT)

end Papers.arxiv_2312_01517
