module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Müller, Emerson Melo, Ruben
   Schlotter, "A Distributionally Robust Random Utility Model", arXiv:2303.05888 (v1),
   https://arxiv.org/abs/2303.05888. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Papers.arxiv_2303_05888.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Convex Duality for the Distributionally Robust Random Utility Model

This module establishes the finite-dimensional convex dual characterization of the distributionally
robust social surplus `droSurplus φ F ρ u` for `arXiv:2303.05888v1` inside
`Papers.«arxiv-2303.05888»`.

## Main declarations

* **Perspective conjugate API**:
  `perspConj_eq_mul_phiConj_of_pos`, `perspConj_zero_eq_iSup`, `young_perspConj_le`,
  `young_perspConj_toReal_le`, `dualObj_eq_coe_realDualObj`, `dualObj_eq_top_of_not_integrable`.
* **Weak duality**:
  `droSurplus_le_dualObj`, `droSurplus_le_iInf_dualObj`.
* **Strong duality (`ρ > 0`)**:
  `droSurplus_eq_iInf_dualObj`, `iInf_dualObj_eq_iInf_pos`, `droSurplus_eq_iInf_realDualObj_ite`,
  `droSurplus_eq_iInf_realDualObj`.
* **Joint convexity in `(λ, μ)`**:
  `convexOn_realDualObj`, `convexOn_realDualObj_of_smooth`.

## Source correspondence

Compiled source `Robust_RUM_March_2023_copy.tex`
(`arXiv:2303.05888v1`):
* Sec. 3.2, Prop. 2, Eqs. (14)–(19).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2303_05888

/-! ### Perspective conjugate API and real dual objective equivalence -/

section PerspectiveConjugate

/-- For strictly positive multiplier `λ > 0`, the perspective conjugate `(λ φ)*(y)` factors as
`λ * φ*(y / λ)`. -/
theorem perspConj_eq_mul_phiConj_of_pos (φ : ℝ → EReal) {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    perspConj φ lam y = (lam : EReal) * phiConj φ (y / lam) := by
  rw [perspConj_def, phiConj_apply]
  have hterm : ∀ t : ℝ,
      (if φ t = ⊤ then (⊥ : EReal) else ((t * y : ℝ) : EReal) - (lam : EReal) * φ t) =
        (lam : EReal) * (((t * (y / lam) : ℝ) : EReal) - φ t) := fun t ↦ by
    rcases eq_or_ne (φ t) ⊤ with ht | ht
    · rw [ite_eq_left ht, ht]; simp [EReal.coe_mul_bot_of_pos hlam]
    · rw [ite_eq_right ht]
      rcases eq_or_ne (φ t) ⊥ with hbot | hbot
      · rw [hbot, EReal.coe_mul_bot_of_pos hlam, EReal.sub_bot (EReal.coe_ne_bot _),
          EReal.sub_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos hlam]
      · set r := (φ t).toReal; have hr : (r : EReal) = φ t := EReal.coe_toReal ht hbot
        rw [← hr, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul]
        congr 1; field_simp [hlam.ne']
  simp_rw [hterm]; apply le_antisymm
  · exact iSup_le fun t ↦ mul_le_mul_of_nonneg_left
      (le_iSup (fun s : ℝ ↦ ((s * (y / lam) : ℝ) : EReal) - φ s) t) (EReal.coe_nonneg.mpr hlam.le)
  · have h1 : (⨆ t : ℝ, ((t * (y / lam) : ℝ) : EReal) - φ t) ≤ ((lam⁻¹ : ℝ) : EReal) *
        ⨆ t : ℝ, (lam : EReal) * (((t * (y / lam) : ℝ) : EReal) - φ t) := iSup_le fun t ↦ by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_iSup _ t)
        (EReal.coe_nonneg.mpr (inv_pos.mpr hlam).le))
      rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hlam.ne', EReal.coe_one, one_mul]
    exact (mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr hlam.le)).trans_eq
      (by rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hlam.ne', EReal.coe_one, one_mul])

/-- At `λ = 0`, the perspective conjugate reduces to the support function `sup_{t ∈ dom φ} (t * y)`.
-/
theorem perspConj_zero_eq_iSup (φ : ℝ → EReal) (y : ℝ) :
    perspConj φ 0 y = ⨆ t : ℝ, if φ t = ⊤ then ⊥ else ((t * y : ℝ) : EReal) := by
  rw [perspConj_def]; simp

/-- Young's inequality in `EReal` for the perspective conjugate `(λ φ)*(y)`. -/
theorem young_perspConj_le {φ : ℝ → EReal} (hφ : ∀ t : ℝ, 0 ≤ φ t) (lam : ℝ) {t : ℝ}
    (ht : φ t ≠ ⊤) (y : ℝ) :
    ((t * y : ℝ) : EReal) ≤ (lam : EReal) * φ t + perspConj φ lam y := by
  have hbot : φ t ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ t))
  have hle := le_perspConj φ ht lam y
  set r := (φ t).toReal; have hr : (r : EReal) = φ t := EReal.coe_toReal ht hbot
  rw [← hr, ← EReal.coe_mul, ← EReal.coe_sub] at hle
  by_cases hp : perspConj φ lam y = ⊤
  · rw [hp, ← hr, ← EReal.coe_mul, EReal.coe_add_top]; exact le_top
  · have hp_bot : perspConj φ lam y ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hle)
    have hp_coe : ((perspConj φ lam y).toReal : EReal) = perspConj φ lam y :=
      EReal.coe_toReal hp hp_bot
    rw [← hr, ← hp_coe, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [← hp_coe, EReal.coe_le_coe_iff] at hle; linarith

/-- Real-valued Young's inequality for `(λ φ)*(y)` when `(λ φ)*(y) < ⊤`. -/
theorem young_perspConj_toReal_le {φ : ℝ → EReal} (hφ : ∀ t : ℝ, 0 ≤ φ t) (lam : ℝ) {t : ℝ}
    (ht : φ t ≠ ⊤) {y : ℝ} (hy : perspConj φ lam y ≠ ⊤) :
    t * y ≤ lam * (φ t).toReal + (perspConj φ lam y).toReal := by
  have hbot : φ t ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ t))
  set r := (φ t).toReal; have hr : (r : EReal) = φ t := EReal.coe_toReal ht hbot
  have hle0 := le_perspConj φ ht lam y
  rw [← hr, ← EReal.coe_mul, ← EReal.coe_sub] at hle0
  have hy_bot : perspConj φ lam y ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe (t * y - lam * r)).trans_le hle0)
  have hle := young_perspConj_le hφ lam ht y
  have hp : ((perspConj φ lam y).toReal : EReal) = perspConj φ lam y := EReal.coe_toReal hy hy_bot
  rwa [← hr, ← hp, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle

private lemma young_perspConj_shifted_ennreal {φ : ℝ → EReal} (hφ : IsPhiDivGen φ) {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : φ t ≠ ⊤) (y : ℝ) :
    ENNReal.ofReal ((t - 1) * y) ≤
      ENNReal.ofReal (lam * (φ t).toReal) +
        erealToENNReal (perspConj φ lam y - (y : EReal)) := by
  by_cases hy : perspConj φ lam y = ⊤
  · rw [hy, EReal.top_sub_coe, erealToENNReal_top, add_top]; exact le_top
  · have hy_ge : (y : EReal) ≤ perspConj φ lam y := id_le_perspConj hφ.map_one lam y
    have hy_bot : perspConj φ lam y ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe y).trans_le hy_ge)
    have hyoung := young_perspConj_toReal_le hφ.nonneg lam ht hy
    have hp : ((perspConj φ lam y).toReal : EReal) = perspConj φ lam y := EReal.coe_toReal hy hy_bot
    rw [← hp, ← EReal.coe_sub, erealToENNReal_coe, ← ENNReal.ofReal_add
      (mul_nonneg hlam (EReal.toReal_nonneg (hφ.nonneg t)))
      (sub_nonneg.mpr (by rwa [← hp, EReal.coe_le_coe_iff] at hy_ge))]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Under a finite conjugate representation `φ* = φStar` and `λ > 0`, the extended-real dual
objective `dualObj` coincides with the real-valued objective `realDualObj`. -/
theorem dualObj_eq_coe_realDualObj {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hconj : ∀ s : ℝ, phiConj φ s = (φStar s : EReal)) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) {lam : ℝ} (hlam : 0 < lam) (mu : ℝ)
    (hint : Integrable (fun ε ↦ φStar ((surplusKernel u ε - mu) / lam)) F) :
    dualObj φ F ρ u lam mu = (realDualObj φStar F ρ u lam mu : EReal) := by
  have : IsProbabilityMeasure F := hF.isProb
  have hH_int : Integrable (fun ε ↦ surplusKernel u ε) F :=
    integrable_surplusKernel_of_coords F hF.integrable_coord u
  let g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun ε ↦ lam * φStar ((surplusKernel u ε - mu) / lam) - (surplusKernel u ε - mu)
  have hg_eq : ∀ ε,
      perspConj φ lam (surplusKernel u ε - mu) - ((surplusKernel u ε - mu : ℝ) : EReal) =
        (g ε : EReal) := by
    intro ε
    rw [perspConj_eq_mul_phiConj_of_pos φ hlam, hconj, ← EReal.coe_mul, ← EReal.coe_sub]
  have hg_nonneg : ∀ ε, 0 ≤ g ε := by
    intro ε
    have hge := id_le_perspConj hφ.map_one lam (surplusKernel u ε - mu)
    rw [perspConj_eq_mul_phiConj_of_pos φ hlam, hconj, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hge
    exact sub_nonneg.mpr hge
  have hg_int : Integrable g F :=
    (hint.const_mul lam).sub (hH_int.sub (integrable_const mu))
  have hlint :
      ∫⁻ ε, erealToENNReal
        (perspConj φ lam (surplusKernel u ε - mu) - ((surplusKernel u ε - mu : ℝ) : EReal)) ∂F =
      ENNReal.ofReal (∫ ε, g ε ∂F) := by
    simp_rw [hg_eq, erealToENNReal_coe]
    exact (ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg)).symm
  rw [dualObj_def, hlint, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hg_nonneg),
    ← EReal.coe_add, realDualObj_def]
  congr 1
  have hsub1 : ∫ ε, g ε ∂F =
      (∫ ε, lam * φStar ((surplusKernel u ε - mu) / lam) ∂F) -
        ∫ ε, (surplusKernel u ε - mu) ∂F :=
    integral_sub (hint.const_mul lam) (hH_int.sub (integrable_const mu))
  have hsub2 : ∫ ε, (surplusKernel u ε - mu) ∂F =
      (∫ ε, surplusKernel u ε ∂F) - ∫ ε, mu ∂F :=
    integral_sub hH_int (integrable_const mu)
  rw [hsub1, hsub2, integral_const_mul, integral_const]
  simp only [rumSurplus_apply, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  ring

end PerspectiveConjugate

/-! ### Weak duality -/

section WeakDuality

private lemma rnDeriv_toReal_properties {J : ℕ}
    {F G : Measure (EuclideanSpace ℝ (Fin (J + 1)))}
    (hF : IsRumNominal F) (hG_prob : IsProbabilityMeasure G) (hG_ac : G ≪ F) :
    let L : EuclideanSpace ℝ (Fin (J + 1)) → ℝ := fun ε ↦ (G.rnDeriv F ε).toReal
    Measurable L ∧ (∀ ε, 0 ≤ L ε) ∧ Integrable L F ∧ ∫ ε, L ε ∂F = 1 ∧
      ∀ (u : EuclideanSpace ℝ (Fin (J + 1))), Integrable (surplusKernel 0) G →
        Integrable (fun ε ↦ L ε * surplusKernel u ε) F ∧
          ∫ ε, surplusKernel u ε ∂G = ∫ ε, L ε * surplusKernel u ε ∂F := by
  have : IsProbabilityMeasure F := hF.isProb
  intro L
  have hL_meas : Measurable L := (G.measurable_rnDeriv F).ennreal_toReal
  have hL_nonneg : ∀ ε, 0 ≤ L ε := fun _ ↦ ENNReal.toReal_nonneg
  have hae : (fun ε ↦ ENNReal.ofReal (L ε)) =ᵐ[F] G.rnDeriv F := by
    filter_upwards [G.rnDeriv_ne_top F] with ε hε using ENNReal.ofReal_toReal hε
  have hlint_one : ∫⁻ ε, ENNReal.ofReal (L ε) ∂F = 1 := by
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hG_ac, measure_univ]
  have hL_int : Integrable L F := by
    refine ⟨hL_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hL_nonneg), hlint_one]
    exact ENNReal.one_lt_top
  have hL_mean : ∫ ε, L ε ∂F = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hL_int (Filter.Eventually.of_forall hL_nonneg)
    rw [hlint_one] at h
    have h1 := congrArg ENNReal.toReal h
    simpa [ENNReal.toReal_ofReal (integral_nonneg hL_nonneg)] using h1
  refine ⟨hL_meas, hL_nonneg, hL_int, hL_mean, fun u hG0 ↦ ?_⟩
  have hGu : Integrable (surplusKernel u) G := (integrable_surplusKernel_iff_zero G u).2 hG0
  have hwd : F.withDensity (G.rnDeriv F) = G := G.withDensity_rnDeriv_eq F hG_ac
  have hprod_int : Integrable (fun ε ↦ L ε * surplusKernel u ε) F := by
    have h1 : Integrable (surplusKernel u) (F.withDensity (G.rnDeriv F)) := by rwa [hwd]
    rw [integrable_withDensity_iff_integrable_smul' (G.measurable_rnDeriv F)
      (G.rnDeriv_lt_top F)] at h1
    simpa [L, smul_eq_mul] using h1
  have hprod_eq : ∫ ε, surplusKernel u ε ∂G = ∫ ε, L ε * surplusKernel u ε ∂F := by
    have hlhs : ∫ ε, surplusKernel u ε ∂G =
        ∫ ε, surplusKernel u ε ∂(F.withDensity (G.rnDeriv F)) := by rw [hwd]
    rw [hlhs, integral_withDensity_eq_integral_toReal_smul (G.measurable_rnDeriv F)
      (G.rnDeriv_lt_top F) (surplusKernel u)]
    simp [L, smul_eq_mul]
  exact ⟨hprod_int, hprod_eq⟩

/-- **Weak duality**: for every `λ ≥ 0` and `μ ∈ ℝ`, the DRO social surplus `droSurplus φ F ρ u`
is bounded above by `dualObj φ F ρ u lam mu`. -/
theorem droSurplus_le_dualObj {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (u : EuclideanSpace ℝ (Fin (J + 1))) {lam : ℝ} (hlam : 0 ≤ lam)
    (mu : ℝ) :
    droSurplus φ F ρ u ≤ dualObj φ F ρ u lam mu := by
  have : IsProbabilityMeasure F := hF.isProb
  have hH_int : Integrable (fun ε ↦ surplusKernel u ε) F :=
    integrable_surplusKernel_of_coords F hF.integrable_coord u
  rw [droSurplus_def]
  refine iSup₂_le fun G hG ↦ ?_
  rcases hG with ⟨hG_mem, hG0⟩
  rw [mem_uncertaintySet_iff] at hG_mem
  rcases hG_mem with ⟨hG_prob, hG_ac, hG_div⟩
  obtain ⟨_, _, hL_int, hL_mean, hG_prop⟩ := rnDeriv_toReal_properties hF hG_prob hG_ac
  obtain ⟨hLH_int, hLH_eq⟩ := hG_prop u hG0
  set L : EuclideanSpace ℝ (Fin (J + 1)) → ℝ := fun ε ↦ (G.rnDeriv F ε).toReal
  set g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun ε ↦ (L ε - 1) * (surplusKernel u ε - mu)
  have hg_int : Integrable g F := by
    have h1 : g = fun ε ↦
        (L ε * surplusKernel u ε - surplusKernel u ε) - mu * (L ε - 1) := by
      funext ε; dsimp [g]; ring
    rw [h1]
    exact (hLH_int.sub hH_int).sub ((hL_int.sub (integrable_const 1)).const_mul mu)
  have hg_eq : ∫ ε, surplusKernel u ε ∂G = rumSurplus F u + ∫ ε, g ε ∂F := by
    rw [hLH_eq, rumSurplus_apply]
    have hdiff : ∫ ε, g ε ∂F = ∫ ε, L ε * surplusKernel u ε ∂F - ∫ ε, surplusKernel u ε ∂F := by
      have hg_split : g = fun ε ↦
          ((fun ε' ↦ L ε' * surplusKernel u ε') - fun ε' ↦ surplusKernel u ε') ε -
            (fun ε' ↦ mu * (L ε' - 1)) ε := by
        funext ε; dsimp [g]; ring
      have h0 : ∫ ε, g ε ∂F =
          (∫ ε, (L ε * surplusKernel u ε - surplusKernel u ε) ∂F) -
            ∫ ε, mu * (L ε - 1) ∂F := by
        rw [hg_split]
        exact integral_sub (hLH_int.sub hH_int) ((hL_int.sub (integrable_const 1)).const_mul mu)
      have hsub1 : ∫ ε, (L ε * surplusKernel u ε - surplusKernel u ε) ∂F =
          ∫ ε, L ε * surplusKernel u ε ∂F - ∫ ε, surplusKernel u ε ∂F :=
        integral_sub hLH_int hH_int
      have hsub2 : ∫ ε, mu * (L ε - 1) ∂F = mu * (∫ ε, L ε ∂F - ∫ ε, (1 : ℝ) ∂F) := by
        rw [integral_const_mul, integral_sub hL_int (integrable_const 1)]
      rw [h0, hsub1, hsub2, integral_const, hL_mean]
      simp
    linarith
  have hdiv_lt : ∫⁻ ε, erealToENNReal (φ (L ε)) ∂F ≤ ENNReal.ofReal ρ := by
    rwa [phiDivergence_of_ac φ hG_ac] at hG_div
  have hae_dom : ∀ᵐ ε ∂F, φ (L ε) ≠ ⊤ := by
    have hae_fin : ∀ᵐ ε ∂F, erealToENNReal (φ (L ε)) < ⊤ :=
      ae_lt_top' ((measurable_erealToENNReal.comp (hφ.closed_lsc.measurable.comp
        ((G.measurable_rnDeriv F).ennreal_toReal))).aemeasurable)
        (ne_of_lt (hdiv_lt.trans_lt ENNReal.ofReal_lt_top))
    filter_upwards [hae_fin] with ε hε htop
    rw [htop, erealToENNReal_top] at hε
    exact lt_irrefl ⊤ hε
  let excess : EuclideanSpace ℝ (Fin (J + 1)) → ℝ≥0∞ :=
    fun ε ↦ erealToENNReal
      (perspConj φ lam (surplusKernel u ε - mu) - ((surplusKernel u ε - mu : ℝ) : EReal))
  have hlint_g : ∫⁻ ε, ENNReal.ofReal (g ε) ∂F ≤ ENNReal.ofReal (lam * ρ) + ∫⁻ ε, excess ε ∂F := by
    have hae_le : ∀ᵐ ε ∂F,
        ENNReal.ofReal (g ε) ≤ ENNReal.ofReal lam * erealToENNReal (φ (L ε)) + excess ε := by
      filter_upwards [hae_dom] with ε hε
      have hpt := young_perspConj_shifted_ennreal hφ hlam hε (surplusKernel u ε - mu)
      have hcoe : ENNReal.ofReal (lam * (φ (L ε)).toReal) =
          ENNReal.ofReal lam * erealToENNReal (φ (L ε)) := by
        rw [erealToENNReal_def, ite_eq_right hε, ENNReal.ofReal_mul hlam]
      rwa [hcoe] at hpt
    have hmeas_phi : AEMeasurable (fun ε ↦ ENNReal.ofReal lam * erealToENNReal (φ (L ε))) F :=
      (measurable_const.mul (measurable_erealToENNReal.comp
        (hφ.closed_lsc.measurable.comp ((G.measurable_rnDeriv F).ennreal_toReal)))).aemeasurable
    have hmeas_phi0 : AEMeasurable (fun ε ↦ erealToENNReal (φ (L ε))) F :=
      (measurable_erealToENNReal.comp
        (hφ.closed_lsc.measurable.comp ((G.measurable_rnDeriv F).ennreal_toReal))).aemeasurable
    calc
      ∫⁻ ε, ENNReal.ofReal (g ε) ∂F
        ≤ ∫⁻ ε, (ENNReal.ofReal lam * erealToENNReal (φ (L ε)) + excess ε) ∂F :=
          lintegral_mono_ae hae_le
      _ = ENNReal.ofReal lam * ∫⁻ ε, erealToENNReal (φ (L ε)) ∂F + ∫⁻ ε, excess ε ∂F := by
          rw [lintegral_add_left' hmeas_phi excess, lintegral_const_mul'' _ hmeas_phi0]
      _ ≤ ENNReal.ofReal lam * ENNReal.ofReal ρ + ∫⁻ ε, excess ε ∂F :=
          add_le_add_left (mul_le_mul_of_nonneg_left hdiv_lt zero_le) _
      _ = ENNReal.ofReal (lam * ρ) + ∫⁻ ε, excess ε ∂F := by
          rw [ENNReal.ofReal_mul hlam]
  have hint_g_le : ((∫ ε, g ε ∂F : ℝ) : EReal) ≤
      ((ENNReal.ofReal (lam * ρ) + ∫⁻ ε, excess ε ∂F : ℝ≥0∞) : EReal) := by
    have hpos : ∫ ε, g ε ∂F ≤ ∫ ε, max (g ε) 0 ∂F :=
      integral_mono hg_int hg_int.pos_part fun ε ↦ le_max_left _ _
    have hpos_ofReal :
        ENNReal.ofReal (∫ ε, max (g ε) 0 ∂F) = ∫⁻ ε, ENNReal.ofReal (g ε) ∂F := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int.pos_part
        (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)]
      refine lintegral_congr fun ε ↦ ?_
      rw [ENNReal.ofReal_max]
      simp
    have hmax_pos : max (∫ ε, max (g ε) 0 ∂F) 0 = ∫ ε, max (g ε) 0 ∂F :=
      max_eq_left (integral_nonneg fun _ ↦ le_max_right _ _)
    have hcoe_pos : ((ENNReal.ofReal (∫ ε, max (g ε) 0 ∂F) : ℝ≥0∞) : EReal) =
        ((∫ ε, max (g ε) 0 ∂F : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, hmax_pos]
    calc
      ((∫ ε, g ε ∂F : ℝ) : EReal)
        ≤ ((∫ ε, max (g ε) 0 ∂F : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hpos
      _ = ((ENNReal.ofReal (∫ ε, max (g ε) 0 ∂F) : ℝ≥0∞) : EReal) := hcoe_pos.symm
      _ = ((∫⁻ ε, ENNReal.ofReal (g ε) ∂F : ℝ≥0∞) : EReal) := by rw [hpos_ofReal]
      _ ≤ ((ENNReal.ofReal (lam * ρ) + ∫⁻ ε, excess ε ∂F : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint_g
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg hlam hρ)] at hint_g_le
  rw [hg_eq, dualObj_def, EReal.coe_add, add_comm (lam * ρ) (rumSurplus F u), EReal.coe_add,
    add_assoc]
  exact add_le_add_right hint_g_le _

/-- Weak duality infimum bound over all `λ ≥ 0` and `μ ∈ ℝ`. -/
theorem droSurplus_le_iInf_dualObj {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    droSurplus φ F ρ u ≤ ⨅ (lam : ℝ) (_ : 0 ≤ lam), ⨅ mu : ℝ, dualObj φ F ρ u lam mu := by
  refine le_iInf fun lam ↦ le_iInf fun hlam ↦ le_iInf fun mu ↦ ?_
  exact droSurplus_le_dualObj hφ hF hρ u hlam mu

end WeakDuality

/-! ### Strong duality for `ρ > 0` via 3-dimensional convex separation -/

section StrongDuality

private lemma phi_convex_combo {φ : ℝ → EReal} (hφ : IsPhiDivGen φ) {t₁ t₂ a b : ℝ}
    (ht₁ : φ t₁ ≠ ⊤) (ht₂ : φ t₂ ≠ ⊤) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    φ (a * t₁ + b * t₂) ≠ ⊤ ∧
      (φ (a * t₁ + b * t₂)).toReal ≤ a * (φ t₁).toReal + b * (φ t₂).toReal := by
  have hb₁ : φ t₁ ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ.nonneg t₁))
  have hb₂ : φ t₂ ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ.nonneg t₂))
  have hm₁ : (t₁, (φ t₁).toReal) ∈ { p : ℝ × ℝ | φ p.1 ≤ p.2 } := by
    simp [EReal.coe_toReal ht₁ hb₁]
  have hm₂ : (t₂, (φ t₂).toReal) ∈ { p : ℝ × ℝ | φ p.1 ≤ p.2 } := by
    simp [EReal.coe_toReal ht₂ hb₂]
  have hmc := hφ.convex_epigraph hm₁ hm₂ ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hmc
  have htop : φ (a * t₁ + b * t₂) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hmc
  have hbot : φ (a * t₁ + b * t₂) ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ.nonneg _))
  refine ⟨htop, ?_⟩
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
  exact hmc

private lemma convex_domPhi {φ : ℝ → EReal} (hφ : IsPhiDivGen φ) :
    Convex ℝ { t : ℝ | φ t ≠ ⊤ } := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  exact (phi_convex_combo hφ ht₁ ht₂ ha hb hab).1

private lemma convexOn_toReal_phi {φ : ℝ → EReal} (hφ : IsPhiDivGen φ) :
    ConvexOn ℝ { t : ℝ | φ t ≠ ⊤ } (fun t ↦ (φ t).toReal) := by
  refine ⟨convex_domPhi hφ, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  exact (phi_convex_combo hφ ht₁ ht₂ ha hb hab).2

private lemma exists_radius_domPhi {φ : ℝ → EReal} (hφ : IsPhiDivGen φ) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (1 : ℝ) r ⊆ { t : ℝ | φ t ≠ ⊤ } := by
  have hnhds : { t : ℝ | φ t ≠ ⊤ } ∈ 𝓝 (1 : ℝ) :=
    mem_interior_iff_mem_nhds.mp hφ.one_mem_interior_dom
  exact Metric.mem_nhds_iff.mp hnhds

private def domRat (φ : ℝ → EReal) : Set ℝ :=
  { t : ℝ | φ t ≠ ⊤ ∧ (t = 1 ∨ ∃ q : ℚ, (q : ℝ) = t) }

private lemma domRat_nonempty {φ : ℝ → EReal} (hφ : IsPhiDivGen φ) : (domRat φ).Nonempty :=
  ⟨1, by simp [domRat, hφ.map_one]⟩

private lemma domRat_countable (φ : ℝ → EReal) : (domRat φ).Countable := by
  refine ((Set.countable_singleton (1 : ℝ)).union (Set.countable_range ((↑) : ℚ → ℝ))).mono ?_
  intro t ht
  rcases ht.2 with rfl | ⟨q, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨q, rfl⟩

private lemma perspConj_eq_iSup_domRat {φ : ℝ → EReal} (hφ : IsPhiDivGen φ) {lam : ℝ}
    (hlam : 0 ≤ lam) (y : ℝ) :
    perspConj φ lam y = ⨆ t ∈ domRat φ, ((t * y - lam * (φ t).toReal : ℝ) : EReal) := by
  apply le_antisymm
  · rw [perspConj_def]
    refine iSup_le fun t₀ ↦ ?_
    rcases eq_or_ne (φ t₀) ⊤ with ht₀ | ht₀
    · rw [ite_eq_left ht₀]; exact bot_le
    · rw [ite_eq_right ht₀]
      have hbot₀ : φ t₀ ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ.nonneg t₀))
      have hcoe₀ : ((t₀ * y : ℝ) : EReal) - (lam : EReal) * φ t₀ =
          ((t₀ * y - lam * (φ t₀).toReal : ℝ) : EReal) := by
        nth_rw 1 [← EReal.coe_toReal ht₀ hbot₀]
        rw [← EReal.coe_mul, ← EReal.coe_sub]
      rw [hcoe₀]
      set A := t₀ * y - lam * (φ t₀).toReal
      by_contra! hlt
      have h1_dom : φ 1 ≠ ⊤ := by simp [hφ.map_one]
      have h1_mem : (1 : ℝ) ∈ domRat φ := ⟨h1_dom, Or.inl rfl⟩
      have hrhs_ne_bot : (⨆ t ∈ domRat φ, ((t * y - lam * (φ t).toReal : ℝ) : EReal)) ≠ ⊥ :=
        ne_of_gt ((EReal.bot_lt_coe _).trans_le (le_biSup (fun t ↦
          ((t * y - lam * (φ t).toReal : ℝ) : EReal)) h1_mem))
      have hrhs_ne_top : (⨆ t ∈ domRat φ, ((t * y - lam * (φ t).toReal : ℝ) : EReal)) ≠ ⊤ :=
        ne_top_of_lt hlt
      set R := (⨆ t ∈ domRat φ, ((t * y - lam * (φ t).toReal : ℝ) : EReal)).toReal
      have hR_lt : R < A := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hrhs_ne_top hrhs_ne_bot]
        exact hlt
      by_cases h1 : t₀ = 1
      · subst h1
        have hle := le_biSup (fun t ↦ ((t * y - lam * (φ t).toReal : ℝ) : EReal)) h1_mem
        rw [← EReal.coe_toReal hrhs_ne_top hrhs_ne_bot, EReal.coe_le_coe_iff] at hle
        linarith
      · obtain ⟨r, hr_pos, hr_ball⟩ := exists_radius_domPhi hφ
        set eps := A - R
        have heps : 0 < eps := sub_pos.mpr hR_lt
        let g : ℝ → ℝ := fun t ↦ t * y - lam * (φ t).toReal
        have hg_cont : ContinuousOn g (interior { t : ℝ | φ t ≠ ⊤ }) := by
          have hconv_int : ConvexOn ℝ (interior { t : ℝ | φ t ≠ ⊤ }) (fun t ↦ (φ t).toReal) :=
            (convexOn_toReal_phi hφ).subset interior_subset (convex_domPhi hφ).interior
          have hphi_cont : ContinuousOn (fun t ↦ (φ t).toReal) (interior { t : ℝ | φ t ≠ ⊤ }) :=
            hconv_int.continuousOn isOpen_interior
          exact (continuousOn_id.mul continuousOn_const).sub (continuousOn_const.mul hphi_cont)
        let theta : ℝ := min (1 / 2) (eps / (4 * (|A - y| + 1)))
        have htheta_pos : 0 < theta := by
          refine lt_min (by norm_num) (div_pos heps (mul_pos (by norm_num) ?_))
          linarith [abs_nonneg (A - y)]
        have htheta_lt_one : theta < 1 := (min_le_left _ _).trans_lt (by norm_num)
        set t_th := (1 - theta) * t₀ + theta * 1
        have ht_th_int : t_th ∈ interior { t : ℝ | φ t ≠ ⊤ } := by
          rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
          refine ⟨theta * r, mul_pos htheta_pos hr_pos, fun z hz ↦ ?_⟩
          have hz_dist : |z - t_th| < theta * r := by simpa [Real.dist_eq] using hz
          let w := 1 + (z - t_th) / theta
          have hw_ball : w ∈ Metric.ball (1 : ℝ) r := by
            rw [Metric.mem_ball, Real.dist_eq]
            have h1w : w - 1 = (z - t_th) / theta := by dsimp [w]; ring
            rw [h1w, abs_div, abs_of_pos htheta_pos, div_lt_iff₀ htheta_pos]
            linarith
          have hz_eq : z = (1 - theta) * t₀ + theta * w := by
            dsimp [w, t_th]
            field_simp [htheta_pos.ne']
            ring
          rw [hz_eq]
          exact convex_domPhi hφ ht₀ (hr_ball hw_ball) (sub_nonneg.mpr htheta_lt_one.le)
            htheta_pos.le (by ring)
        have hg_th_gt : A - eps / 2 < g t_th := by
          have hphi_le := (phi_convex_combo hφ ht₀ h1_dom
            (sub_nonneg.mpr htheta_lt_one.le) htheta_pos.le (by ring)).2
          rw [hφ.map_one, EReal.toReal_zero, mul_zero, add_zero] at hphi_le
          have hg_ge : (1 - theta) * A + theta * y ≤ g t_th := by
            dsimp [g, t_th, A]
            nlinarith [mul_le_mul_of_nonneg_left hphi_le hlam]
          have hstep : theta * (A - y) ≤ theta * (|A - y| + 1) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) htheta_pos.le
          have hstep2 : theta * (|A - y| + 1) ≤ eps / 4 := by
            have hle : theta ≤ eps / (4 * (|A - y| + 1)) := min_le_right _ _
            have hpos_d : 0 < 4 * (|A - y| + 1) :=
              mul_pos (by norm_num) (by linarith [abs_nonneg (A - y)])
            rw [le_div_iff₀ hpos_d] at hle
            linarith
          linarith
        have hcontAt : ContinuousAt g t_th :=
          hg_cont.continuousAt (isOpen_interior.mem_nhds ht_th_int)
        obtain ⟨eta, heta_pos, heta⟩ :=
          Metric.tendsto_nhds_nhds.mp hcontAt (eps / 2) (half_pos heps)
        have hopen_ball : IsOpen (Metric.ball t_th eta ∩ interior { t : ℝ | φ t ≠ ⊤ }) :=
          Metric.isOpen_ball.inter isOpen_interior
        have hne_ball : (Metric.ball t_th eta ∩ interior { t : ℝ | φ t ≠ ⊤ }).Nonempty :=
          ⟨t_th, Metric.mem_ball_self heta_pos, ht_th_int⟩
        obtain ⟨q, hq_mem_both⟩ := Rat.denseRange_cast.exists_mem_open hopen_ball hne_ball
        have hq_sub : |g (q : ℝ) - g t_th| < eps / 2 := by
          simpa [Real.dist_eq] using heta hq_mem_both.1
        have hq_mem : (q : ℝ) ∈ domRat φ := ⟨interior_subset hq_mem_both.2, Or.inr ⟨q, rfl⟩⟩
        have hq_gt : R < g (q : ℝ) := by
          have h1 := (abs_lt.mp hq_sub).1
          dsimp [eps] at h1 hg_th_gt
          linarith
        have hle := le_biSup (fun t ↦ ((t * y - lam * (φ t).toReal : ℝ) : EReal)) hq_mem
        rw [← EReal.coe_toReal hrhs_ne_top hrhs_ne_bot, EReal.coe_le_coe_iff] at hle
        dsimp [g] at hq_gt
        linarith
  · refine iSup₂_le fun t ht ↦ ?_
    have hbot : φ t ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ.nonneg t))
    have hle := le_perspConj φ ht.1 lam y
    nth_rw 1 [← EReal.coe_toReal ht.1 hbot] at hle
    rw [← EReal.coe_mul, ← EReal.coe_sub] at hle
    exact hle

private lemma excess_ennreal_eq_iSup_nat {φ : ℝ → EReal} (hφ : IsPhiDivGen φ) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℕ → ℝ} (ht_range : domRat φ = Set.range t) (y : ℝ) :
    erealToENNReal (perspConj φ lam y - (y : EReal)) =
      ⨆ n : ℕ, ENNReal.ofReal ((t n - 1) * y - lam * (φ (t n)).toReal) := by
  let a : ℕ → ℝ := fun n ↦ (t n - 1) * y - lam * (φ (t n)).toReal
  have hpersp : perspConj φ lam y - (y : EReal) = ⨆ n : ℕ, ((a n : ℝ) : EReal) := by
    rw [perspConj_eq_iSup_domRat hφ hlam y, ht_range, iSup_range]
    apply le_antisymm
    · rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot y)) (Or.inl (EReal.coe_ne_top y))]
      refine iSup_le fun n ↦ ?_
      have hle : ((a n : ℝ) : EReal) ≤ ⨆ k : ℕ, ((a k : ℝ) : EReal) :=
        le_iSup (fun k : ℕ ↦ ((a k : ℝ) : EReal)) n
      have heq : ((t n * y - lam * (φ (t n)).toReal : ℝ) : EReal) =
          ((a n : ℝ) : EReal) + (y : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        dsimp [a]
        ring
      rw [heq]
      exact add_le_add hle le_rfl
    · refine iSup_le fun n ↦ ?_
      rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot y)) (Or.inl (EReal.coe_ne_top y))]
      have heq : ((a n : ℝ) : EReal) + (y : EReal) =
          ((t n * y - lam * (φ (t n)).toReal : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        dsimp [a]
        ring
      rw [heq]
      exact le_iSup (fun k : ℕ ↦ ((t k * y - lam * (φ (t k)).toReal : ℝ) : EReal)) n
  rw [hpersp]
  have h1_mem : (1 : ℝ) ∈ Set.range t := by
    rw [← ht_range]
    exact ⟨by simp [hφ.map_one], Or.inl rfl⟩
  obtain ⟨n₀, hn₀⟩ := h1_mem
  have ha0 : a n₀ = 0 := by simp [a, hn₀, hφ.map_one]
  have hsup_nonneg : (0 : EReal) ≤ ⨆ n : ℕ, ((a n : ℝ) : EReal) := by
    calc
      (0 : EReal) = ((a n₀ : ℝ) : EReal) := by simp [ha0]
      _ ≤ ⨆ n : ℕ, ((a n : ℝ) : EReal) := le_iSup (fun n : ℕ ↦ ((a n : ℝ) : EReal)) n₀
  apply le_antisymm
  · set M := ⨆ n : ℕ, ENNReal.ofReal (a n)
    rcases eq_or_ne M ⊤ with hM | hM
    · rw [hM]; exact le_top
    · have hle_M : (⨆ n : ℕ, ((a n : ℝ) : EReal)) ≤ (M.toReal : EReal) := by
        refine iSup_le fun n ↦ ?_
        rw [EReal.coe_le_coe_iff]
        have h1 : ENNReal.ofReal (a n) ≤ M := le_iSup (fun k : ℕ ↦ ENNReal.ofReal (a k)) n
        exact (ENNReal.ofReal_le_iff_le_toReal hM).mp h1
      calc
        erealToENNReal (⨆ n : ℕ, ((a n : ℝ) : EReal))
          ≤ erealToENNReal (M.toReal : EReal) := erealToENNReal_mono hsup_nonneg hle_M
        _ = ENNReal.ofReal M.toReal := erealToENNReal_coe M.toReal
        _ = M := ENNReal.ofReal_toReal hM
  · refine iSup_le fun n ↦ ?_
    by_cases han : a n ≤ 0
    · rw [ENNReal.ofReal_of_nonpos han]; exact zero_le
    · push Not at han
      rw [← erealToENNReal_coe]
      exact erealToENNReal_mono (EReal.coe_nonneg.mpr han.le)
        (le_iSup (fun k : ℕ ↦ ((a k : ℝ) : EReal)) n)

private def droSepSet {J : ℕ} (φ : ℝ → EReal)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (W_opt : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { q : ℝ × ℝ × ℝ |
    ∃ L : EuclideanSpace ℝ (Fin (J + 1)) → ℝ,
      Measurable L ∧ (∀ ε, 0 ≤ L ε) ∧ (∀ ε, φ (L ε) ≠ ⊤) ∧
      Integrable L F ∧ Integrable (fun ε ↦ (φ (L ε)).toReal) F ∧
      Integrable (fun ε ↦ L ε * surplusKernel u ε) F ∧
      ∫ ε, L ε ∂F = q.1 ∧ ∫ ε, (φ (L ε)).toReal ∂F ≤ q.2.1 ∧
      W_opt - q.2.2 ≤ ∫ ε, L ε * surplusKernel u ε ∂F }

private lemma convex_droSepSet {J : ℕ} {φ : ℝ → EReal} (hφ : IsPhiDivGen φ)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1))))
    (u : EuclideanSpace ℝ (Fin (J + 1))) (W_opt : ℝ) :
    Convex ℝ (droSepSet φ F u W_opt) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rcases hq₁ with ⟨L₁, hL₁m, hL₁nn, hL₁d, hL₁i, hφ₁i, hH₁i, ha₁, hb₁, hc₁⟩
  rcases hq₂ with ⟨L₂, hL₂m, hL₂nn, hL₂d, hL₂i, hφ₂i, hH₂i, ha₂, hb₂, hc₂⟩
  let L : EuclideanSpace ℝ (Fin (J + 1)) → ℝ := fun ε ↦ a * L₁ ε + b * L₂ ε
  have hLm : Measurable L := (measurable_const.mul hL₁m).add (measurable_const.mul hL₂m)
  have hLnn : ∀ ε, 0 ≤ L ε := fun ε ↦ add_nonneg (mul_nonneg ha (hL₁nn ε)) (mul_nonneg hb (hL₂nn ε))
  have hcombo : ∀ ε,
      φ (L ε) ≠ ⊤ ∧ (φ (L ε)).toReal ≤ a * (φ (L₁ ε)).toReal + b * (φ (L₂ ε)).toReal :=
    fun ε ↦ phi_convex_combo hφ (hL₁d ε) (hL₂d ε) ha hb hab
  have hφm : Measurable (fun ε ↦ (φ (L ε)).toReal) :=
    measurable_ereal_toReal.comp (hφ.closed_lsc.measurable.comp hLm)
  have hφi : Integrable (fun ε ↦ (φ (L ε)).toReal) F := by
    refine ((hφ₁i.const_mul a).add (hφ₂i.const_mul b)).mono' hφm.aestronglyMeasurable ?_
    filter_upwards with ε
    rw [Real.norm_of_nonneg (EReal.toReal_nonneg (hφ.nonneg _))]
    exact (hcombo ε).2
  have hLi : Integrable L F := (hL₁i.const_mul a).add (hL₂i.const_mul b)
  have hHi : Integrable (fun ε ↦ L ε * surplusKernel u ε) F := by
    have heq : (fun ε ↦ L ε * surplusKernel u ε) =
        fun ε ↦ a * (L₁ ε * surplusKernel u ε) + b * (L₂ ε * surplusKernel u ε) := by
      funext ε; dsimp [L]; ring
    rw [heq]
    exact (hH₁i.const_mul a).add (hH₂i.const_mul b)
  refine ⟨L, hLm, hLnn, fun ε ↦ (hcombo ε).1, hLi, hφi, hHi, ?_, ?_, ?_⟩
  · dsimp [L]
    rw [integral_add (hL₁i.const_mul a) (hL₂i.const_mul b),
      integral_const_mul, integral_const_mul, ha₁, ha₂]
  · calc
      ∫ ε, (φ (L ε)).toReal ∂F
        ≤ ∫ ε, (a * (φ (L₁ ε)).toReal + b * (φ (L₂ ε)).toReal) ∂F :=
          integral_mono hφi ((hφ₁i.const_mul a).add (hφ₂i.const_mul b)) fun ε ↦ (hcombo ε).2
      _ = a * ∫ ε, (φ (L₁ ε)).toReal ∂F + b * ∫ ε, (φ (L₂ ε)).toReal ∂F := by
          rw [integral_add (hφ₁i.const_mul a) (hφ₂i.const_mul b),
            integral_const_mul, integral_const_mul]
      _ ≤ a * q₁.2.1 + b * q₂.2.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hb₁ ha) (mul_le_mul_of_nonneg_left hb₂ hb)
  · have hH_eq : ∫ ε, L ε * surplusKernel u ε ∂F =
        a * ∫ ε, L₁ ε * surplusKernel u ε ∂F + b * ∫ ε, L₂ ε * surplusKernel u ε ∂F := by
      have heq : (fun ε ↦ L ε * surplusKernel u ε) =
          fun ε ↦ a * (L₁ ε * surplusKernel u ε) + b * (L₂ ε * surplusKernel u ε) := by
        funext ε; dsimp [L]; ring
      rw [heq, integral_add (hH₁i.const_mul a) (hH₂i.const_mul b),
        integral_const_mul, integral_const_mul]
    rw [hH_eq]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have hW : W_opt - (a * q₁.2.2 + b * q₂.2.2) = a * (W_opt - q₁.2.2) + b * (W_opt - q₂.2.2) := by
      calc
        W_opt - (a * q₁.2.2 + b * q₂.2.2)
          = (a + b) * W_opt - (a * q₁.2.2 + b * q₂.2.2) := by rw [hab, one_mul]
        _ = a * (W_opt - q₁.2.2) + b * (W_opt - q₂.2.2) := by ring
    rw [hW]
    exact add_le_add (mul_le_mul_of_nonneg_left hc₁ ha) (mul_le_mul_of_nonneg_left hc₂ hb)

private lemma mem_droSepSet_of_const {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (W_opt : ℝ) {a b c : ℝ} (ha : 0 ≤ a) (hadom : φ a ≠ ⊤)
    (hb : (φ a).toReal ≤ b) (hc : W_opt - a * rumSurplus F u ≤ c) :
    (a, b, c) ∈ droSepSet φ F u W_opt := by
  have : IsProbabilityMeasure F := hF.isProb
  have hH_int : Integrable (fun ε ↦ surplusKernel u ε) F :=
    integrable_surplusKernel_of_coords F hF.integrable_coord u
  refine ⟨fun _ ↦ a, measurable_const, fun _ ↦ ha, fun _ ↦ hadom,
    integrable_const a, integrable_const _, hH_int.const_mul a, ?_, ?_, ?_⟩
  · simp [integral_const]
  · simpa [integral_const] using hb
  · rw [integral_const_mul, ← rumSurplus_apply]
    linarith

private lemma nonempty_interior_droSepSet {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (W_opt : ℝ) :
    (interior (droSepSet φ F u W_opt)).Nonempty := by
  obtain ⟨r, hr_pos, hr_ball⟩ := exists_radius_domPhi hφ
  set d := min (r / 2) (1 / 2)
  have hd_pos : 0 < d := lt_min (half_pos hr_pos) (by norm_num)
  have hd_lt_r : d < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hd_lt_one : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let B₀ : ℝ := max ((φ (1 - d)).toReal) ((φ (1 + d)).toReal) + 1
  let C₀ : ℝ := W_opt + (1 + d) * |rumSurplus F u| + 1
  let U : Set (ℝ × ℝ × ℝ) := Ioo (1 - d) (1 + d) ×ˢ (Ioi B₀ ×ˢ Ioi C₀)
  have hU_open : IsOpen U := isOpen_Ioo.prod (isOpen_Ioi.prod isOpen_Ioi)
  have hU_sub : U ⊆ droSepSet φ F u W_opt := by
    rintro ⟨a, b, c⟩ ⟨ha_mem, hb_mem, hc_mem⟩
    have ha_ball : a ∈ Metric.ball (1 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ha_mem.1, ha_mem.2]
    have ha_dom : φ a ≠ ⊤ := hr_ball ha_ball
    have ha_nn : 0 ≤ a := by linarith [ha_mem.1]
    have hphi_le : (φ a).toReal ≤ B₀ := by
      let t : ℝ := (a - (1 - d)) / (2 * d)
      have ht0 : 0 ≤ t := div_nonneg (by linarith [ha_mem.1]) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [ha_mem.2])
      have ha_eq : a = (1 - t) * (1 - d) + t * (1 + d) := by
        dsimp [t]; field_simp [hd_pos.ne']; ring
      have h1m : 1 - d ∈ Metric.ball (1 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hd_pos, hd_lt_r]
      have h1p : 1 + d ∈ Metric.ball (1 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hd_pos, hd_lt_r]
      have hconv := (phi_convex_combo hφ (hr_ball h1m) (hr_ball h1p)
        (sub_nonneg.mpr ht1) ht0 (by ring)).2
      rw [← ha_eq] at hconv
      have hm1 : (φ (1 - d)).toReal ≤ max ((φ (1 - d)).toReal) ((φ (1 + d)).toReal) :=
        le_max_left _ _
      have hm2 : (φ (1 + d)).toReal ≤ max ((φ (1 - d)).toReal) ((φ (1 + d)).toReal) :=
        le_max_right _ _
      dsimp [B₀]
      nlinarith
    have hc_ge : W_opt - a * rumSurplus F u ≤ c := by
      have ha_abs : |a| ≤ 1 + d := by
        rw [abs_of_nonneg ha_nn]; linarith [ha_mem.2]
      have hprod : -((1 + d) * |rumSurplus F u|) ≤ a * rumSurplus F u := by
        have h1 : |a * rumSurplus F u| ≤ (1 + d) * |rumSurplus F u| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ha_abs (abs_nonneg _)
        linarith [(abs_le.mp h1).1]
      dsimp [C₀] at hc_mem
      linarith [mem_Ioi.mp hc_mem]
    exact mem_droSepSet_of_const hF u W_opt ha_nn ha_dom
      (hphi_le.trans (mem_Ioi.mp hb_mem).le) hc_ge
  refine ⟨(1, B₀ + 1, C₀ + 1), interior_maximal hU_sub hU_open ?_⟩
  refine ⟨⟨by linarith, by linarith⟩, by simp [B₀], by simp [C₀]⟩

private lemma point_notMem_interior_droSepSet {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1))) (W_opt : ℝ)
    (hW : droSurplus φ F ρ u = (W_opt : EReal)) :
    (1, ρ, 0) ∉ interior (droSepSet φ F u W_opt) := by
  have : IsProbabilityMeasure F := hF.isProb
  intro hint
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
  have hmem : (1, ρ, -(δ / 2)) ∈ droSepSet φ F u W_opt := by
    refine interior_subset (hδ_ball ?_)
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    have h1 : dist (1 : ℝ) 1 = 0 := by simp
    have h2 : dist ρ ρ = 0 := by simp
    have h3 : dist (-(δ / 2)) 0 = δ / 2 := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ_pos)]
    rw [h1, h2, h3, max_eq_right (half_pos hδ_pos).le, max_eq_right (half_pos hδ_pos).le]
    exact half_lt_self hδ_pos
  rcases hmem with ⟨L, hLm, hLnn, hLd, hLi, hφi, hHi, ha1, hbρ, hcδ⟩
  let gL : EuclideanSpace ℝ (Fin (J + 1)) → ℝ≥0∞ := ENNReal.ofReal ∘ L
  let G : Measure (EuclideanSpace ℝ (Fin (J + 1))) := F.withDensity gL
  have hG_prob : IsProbabilityMeasure G := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    dsimp [gL, Function.comp]
    rw [← ofReal_integral_eq_lintegral_ofReal hLi (Filter.Eventually.of_forall hLnn), ha1,
      ENNReal.ofReal_one]
  have hG_ac : G ≪ F := withDensity_absolutelyContinuous F gL
  have hrn : G.rnDeriv F =ᵐ[F] gL :=
    F.rnDeriv_withDensity (ENNReal.measurable_ofReal.comp hLm)
  have hG_div : phiDivergence φ G F ≤ ENNReal.ofReal ρ := by
    rw [phiDivergence_of_ac φ hG_ac]
    have hae_phi : (fun ε ↦ erealToENNReal (φ (G.rnDeriv F ε).toReal)) =ᵐ[F]
        fun ε ↦ ENNReal.ofReal ((φ (L ε)).toReal) := by
      filter_upwards [hrn] with ε hε
      rw [hε]
      dsimp [gL, Function.comp]
      rw [ENNReal.toReal_ofReal (hLnn ε), erealToENNReal_def, ite_eq_right (hLd ε)]
    rw [lintegral_congr_ae hae_phi,
      ← ofReal_integral_eq_lintegral_ofReal hφi
        (Filter.Eventually.of_forall fun ε ↦ EReal.toReal_nonneg (hφ.nonneg (L ε)))]
    exact ENNReal.ofReal_le_ofReal hbρ
  have hG0 : Integrable (surplusKernel 0) G := by
    dsimp [G]
    rw [integrable_withDensity_iff (ENNReal.measurable_ofReal.comp hLm) (by simp)]
    refine (hHi.abs.add (hLi.const_mul ‖u‖)).mono'
      ((measurable_surplusKernel_right 0).mul
        ((ENNReal.measurable_ofReal.comp hLm).ennreal_toReal)).aestronglyMeasurable ?_
    filter_upwards with ε
    dsimp [gL, Function.comp]
    rw [ENNReal.toReal_ofReal (hLnn ε), abs_mul, abs_of_nonneg (hLnn ε)]
    have hdiff : |surplusKernel 0 ε| ≤ |surplusKernel u ε| + ‖u‖ := by
      have h1 := (abs_le.mp (abs_surplusKernel_sub_le 0 u ε)).2
      rw [zero_sub, norm_neg] at h1
      have h2 := (abs_le.mp (abs_surplusKernel_sub_le u 0 ε)).2
      rw [sub_zero] at h2
      exact abs_le.mpr ⟨by linarith [neg_abs_le (surplusKernel u ε)],
        by linarith [le_abs_self (surplusKernel u ε)]⟩
    rw [abs_mul, abs_of_nonneg (hLnn ε)]
    nlinarith [hLnn ε]
  have hG_int : ∫ ε, surplusKernel u ε ∂G = ∫ ε, L ε * surplusKernel u ε ∂F := by
    dsimp [G]
    rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hLm)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (surplusKernel u)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ε ↦ ?_)
    simp [ENNReal.toReal_ofReal (hLnn ε), smul_eq_mul]
  have hle_dro : ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal) ≤ droSurplus φ F ρ u := by
    rw [droSurplus_def]
    refine le_biSup (fun M : Measure (EuclideanSpace ℝ (Fin (J + 1))) ↦
      ((∫ ε, surplusKernel u ε ∂M : ℝ) : EReal)) ?_
    refine ⟨?_, hG0⟩
    rw [mem_uncertaintySet_iff]
    exact ⟨hG_prob, hG_ac, hG_div⟩
  rw [hW, hG_int, EReal.coe_le_coe_iff] at hle_dro
  linarith

private lemma simple_test_ineq {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1))) (W_opt lam' mu' : ℝ)
    (hsep : ∀ q ∈ droSepSet φ F u W_opt,
      mu' + lam' * ρ ≤ mu' * q.1 + lam' * q.2.1 + q.2.2)
    (N : ℕ) (t : ℕ → ℝ) (ht : ∀ n ∈ Finset.range (N + 1), φ (t n) ≠ ⊤)
    (E : ℕ → Set (EuclideanSpace ℝ (Fin (J + 1))))
    (hEm : ∀ n ∈ Finset.range (N + 1), MeasurableSet (E n))
    (hEd : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint E) :
    ∑ n ∈ Finset.range (N + 1),
        ∫ ε in E n, ((t n - 1) * (surplusKernel u ε - mu') - lam' * (φ (t n)).toReal) ∂F ≤
      W_opt - (lam' * ρ + rumSurplus F u) := by
  have : IsProbabilityMeasure F := hF.isProb
  have hH_int : Integrable (fun ε ↦ surplusKernel u ε) F :=
    integrable_surplusKernel_of_coords F hF.integrable_coord u
  let L : EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun ε ↦ 1 + ∑ n ∈ Finset.range (N + 1), (E n).indicator (fun _ ↦ t n - 1) ε
  have hLm : Measurable L :=
    measurable_const.add (Finset.measurable_sum _ fun n hn ↦ measurable_const.indicator (hEm n hn))
  have hL_val : ∀ ε,
      (∃ n ∈ Finset.range (N + 1), ε ∈ E n) ∨
        ((∀ n ∈ Finset.range (N + 1), ε ∉ E n) ∧ L ε = 1) := by
    intro ε
    by_cases hex : ∃ n ∈ Finset.range (N + 1), ε ∈ E n
    · exact Or.inl hex
    · push Not at hex
      refine Or.inr ⟨hex, ?_⟩
      dsimp [L]
      rw [Finset.sum_eq_zero]
      · ring
      · intro n hn
        exact indicator_of_notMem (hex n hn) _
  have hL_on : ∀ {n}, n ∈ Finset.range (N + 1) → ∀ {ε}, ε ∈ E n → L ε = t n := by
    intro n hn ε hε
    dsimp [L]
    rw [Finset.sum_eq_single n]
    · simp [indicator_of_mem hε]
    · intro k hk hne
      have hdisj : Disjoint (E k) (E n) := hEd hk hn hne
      exact indicator_of_notMem (Set.disjoint_right.mp hdisj hε) _
    · intro hnot; exact absurd hn hnot
  have hLnn : ∀ ε, 0 ≤ L ε := by
    intro ε
    rcases hL_val ε with ⟨n, hn, hε⟩ | ⟨_, h1⟩
    · rw [hL_on hn hε]
      by_contra! hlt
      exact ht n hn (hφ.dom_nonneg (t n) hlt)
    · rw [h1]; exact zero_le_one
  have hLd : ∀ ε, φ (L ε) ≠ ⊤ := by
    intro ε
    rcases hL_val ε with ⟨n, hn, hε⟩ | ⟨_, h1⟩
    · rw [hL_on hn hε]; exact ht n hn
    · rw [h1]; rw [hφ.map_one]; exact EReal.coe_ne_top 0
  have hφ_eq : (fun ε ↦ (φ (L ε)).toReal) =
      fun ε ↦ ∑ n ∈ Finset.range (N + 1), (E n).indicator (fun _ ↦ (φ (t n)).toReal) ε := by
    funext ε
    rcases hL_val ε with ⟨n, hn, hε⟩ | ⟨hnot, h1⟩
    · rw [hL_on hn hε, Finset.sum_eq_single n]
      · simp [indicator_of_mem hε]
      · intro k hk hne
        exact indicator_of_notMem (Set.disjoint_right.mp (hEd hk hn hne) hε) _
      · intro hnot; exact absurd hn hnot
    · rw [h1, hφ.map_one, EReal.toReal_zero, Finset.sum_eq_zero]
      intro n hn
      exact indicator_of_notMem (hnot n hn) _
  have hLi : Integrable L F :=
    (integrable_const 1).add
      (integrable_finsetSum _ fun n hn ↦ (integrable_const _).indicator (hEm n hn))
  have hφi : Integrable (fun ε ↦ (φ (L ε)).toReal) F := by
    rw [hφ_eq]
    exact integrable_finsetSum _ fun n hn ↦ (integrable_const _).indicator (hEm n hn)
  have hLH_eq : (fun ε ↦ L ε * surplusKernel u ε) =
      fun ε ↦ surplusKernel u ε +
        ∑ n ∈ Finset.range (N + 1),
          (E n).indicator (fun ε' ↦ (t n - 1) * surplusKernel u ε') ε := by
    funext ε
    dsimp [L]
    rw [add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hε : ε ∈ E n <;> simp [hε]
  have hHi : Integrable (fun ε ↦ L ε * surplusKernel u ε) F := by
    rw [hLH_eq]
    exact hH_int.add
      (integrable_finsetSum _ fun n hn ↦ (hH_int.const_mul (t n - 1)).indicator (hEm n hn))
  set a := ∫ ε, L ε ∂F
  set b := ∫ ε, (φ (L ε)).toReal ∂F
  set c := W_opt - ∫ ε, L ε * surplusKernel u ε ∂F
  have hmemA : (a, b, c) ∈ droSepSet φ F u W_opt :=
    ⟨L, hLm, hLnn, hLd, hLi, hφi, hHi, rfl, le_rfl, by dsimp [c]; linarith⟩
  have hbound := hsep (a, b, c) hmemA
  have ha_val : a = 1 + ∑ n ∈ Finset.range (N + 1), ∫ ε in E n, (t n - 1) ∂F := by
    dsimp [a, L]
    rw [integral_add (integrable_const 1)
      (integrable_finsetSum _ fun n hn ↦ (integrable_const _).indicator (hEm n hn)),
      integral_const, integral_finsetSum _ fun n hn ↦ (integrable_const _).indicator (hEm n hn)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ integral_indicator (hEm n hn)
  have hb_val : b = ∑ n ∈ Finset.range (N + 1), ∫ ε in E n, (φ (t n)).toReal ∂F := by
    dsimp [b]
    rw [hφ_eq,
      integral_finsetSum _ fun n hn ↦ (integrable_const _).indicator (hEm n hn)]
    refine Finset.sum_congr rfl fun n hn ↦ integral_indicator (hEm n hn)
  have hH_val : ∫ ε, L ε * surplusKernel u ε ∂F =
      rumSurplus F u +
        ∑ n ∈ Finset.range (N + 1), ∫ ε in E n, (t n - 1) * surplusKernel u ε ∂F := by
    rw [hLH_eq, integral_add hH_int
      (integrable_finsetSum _ fun n hn ↦ (hH_int.const_mul (t n - 1)).indicator (hEm n hn)),
      rumSurplus_apply,
      integral_finsetSum _ fun n hn ↦ (hH_int.const_mul (t n - 1)).indicator (hEm n hn)]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ integral_indicator (hEm n hn)
  have hterm_eq : ∀ n ∈ Finset.range (N + 1),
      ∫ ε in E n, ((t n - 1) * (surplusKernel u ε - mu') - lam' * (φ (t n)).toReal) ∂F =
        ∫ ε in E n, (t n - 1) * surplusKernel u ε ∂F -
          mu' * ∫ ε in E n, (t n - 1) ∂F - lam' * ∫ ε in E n, (φ (t n)).toReal ∂F := by
    intro n _
    have h1 : (fun ε ↦ (t n - 1) * (surplusKernel u ε - mu') - lam' * (φ (t n)).toReal) =
        fun ε ↦ (t n - 1) * surplusKernel u ε - (mu' * (t n - 1) + lam' * (φ (t n)).toReal) := by
      funext ε; ring
    rw [h1,
      integral_sub (hH_int.const_mul (t n - 1)).integrableOn (integrable_const _).integrableOn,
      integral_const, integral_const, integral_const]
    simp only [smul_eq_mul]
    ring
  calc
    ∑ n ∈ Finset.range (N + 1),
        ∫ ε in E n, ((t n - 1) * (surplusKernel u ε - mu') - lam' * (φ (t n)).toReal) ∂F
      = ∑ n ∈ Finset.range (N + 1),
          (∫ ε in E n, (t n - 1) * surplusKernel u ε ∂F -
            mu' * ∫ ε in E n, (t n - 1) ∂F - lam' * ∫ ε in E n, (φ (t n)).toReal ∂F) :=
        Finset.sum_congr rfl hterm_eq
    _ = (∑ n ∈ Finset.range (N + 1), ∫ ε in E n, (t n - 1) * surplusKernel u ε ∂F) -
          mu' * (∑ n ∈ Finset.range (N + 1), ∫ ε in E n, (t n - 1) ∂F) -
          lam' * (∑ n ∈ Finset.range (N + 1), ∫ ε in E n, (φ (t n)).toReal ∂F) := by
        simp [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ W_opt - (lam' * ρ + rumSurplus F u) := by
        rw [ha_val, hb_val] at hbound
        dsimp [c] at hbound
        rw [hH_val] at hbound
        linarith

/-- **Strong duality (`ρ > 0`)**: under Assumption 1 (`IsRumNominal F`), `IsPhiDivGen φ`, and
strictly positive ambiguity radius `ρ > 0`, `droSurplus φ F ρ u` equals the infimum of
`dualObj φ F ρ u lam mu` over `λ ≥ 0, μ ∈ ℝ`. -/
theorem droSurplus_eq_iInf_dualObj {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    {ρ : ℝ} (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (hfin : droSurplus φ F ρ u < ⊤) :
    droSurplus φ F ρ u = ⨅ (lam : ℝ) (_ : 0 ≤ lam), ⨅ mu : ℝ, dualObj φ F ρ u lam mu := by
  have : IsProbabilityMeasure F := hF.isProb
  have hH_int : Integrable (fun ε ↦ surplusKernel u ε) F :=
    integrable_surplusKernel_of_coords F hF.integrable_coord u
  have hF_mem : F ∈ { G ∈ uncertaintySet φ F ρ | Integrable (surplusKernel 0) G } := by
    refine ⟨?_, integrable_surplusKernel_of_coords F hF.integrable_coord 0⟩
    rw [mem_uncertaintySet_iff]
    refine ⟨hF.isProb, Measure.AbsolutelyContinuous.rfl, ?_⟩
    rw [phiDivergence_of_ac φ Measure.AbsolutelyContinuous.rfl]
    have hae : (fun ε ↦ erealToENNReal (φ (F.rnDeriv F ε).toReal)) =ᵐ[F] fun _ ↦ 0 := by
      filter_upwards [F.rnDeriv_self] with ε hε
      simp [hε, hφ.map_one]
    rw [lintegral_congr_ae hae, lintegral_zero]
    exact zero_le
  have hge_rum : ((rumSurplus F u : ℝ) : EReal) ≤ droSurplus φ F ρ u := by
    rw [droSurplus_def, rumSurplus_apply]
    exact le_biSup (fun M : Measure (EuclideanSpace ℝ (Fin (J + 1))) ↦
      ((∫ ε, surplusKernel u ε ∂M : ℝ) : EReal)) hF_mem
  have hdro_bot : droSurplus φ F ρ u ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe _).trans_le hge_rum)
  set W_opt := (droSurplus φ F ρ u).toReal
  have hW_eq : droSurplus φ F ρ u = (W_opt : EReal) :=
    (EReal.coe_toReal (ne_of_lt hfin) hdro_bot).symm
  apply le_antisymm (droSurplus_le_iInf_dualObj hφ hF hρ.le u)
  obtain ⟨f, hf_ne, hf_sep⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_droSepSet hφ F u W_opt)
    (point_notMem_interior_droSepSet hφ hF ρ u W_opt hW_eq)
    (nonempty_interior_droSepSet hφ hF u W_opt)
  let mu : ℝ := -f (1, 0, 0)
  let lam : ℝ := -f (0, 1, 0)
  let tau : ℝ := -f (0, 0, 1)
  have hf_lin : ∀ a b c : ℝ, -f (a, b, c) = mu * a + lam * b + tau * c := by
    intro a b c
    have hdecomp : (a, b, c) = a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) := by
      ext <;> simp
    rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul]
    dsimp [mu, lam, tau]
    ring
  have hsep0 : ∀ q ∈ droSepSet φ F u W_opt,
      mu + lam * ρ ≤ mu * q.1 + lam * q.2.1 + tau * q.2.2 := by
    intro q hq
    have h1 := hf_sep q hq
    have h2 : -f (1, ρ, 0) ≤ -f (q.1, q.2.1, q.2.2) := neg_le_neg h1
    have h2a := hf_lin 1 ρ 0
    have h2b := hf_lin q.1 q.2.1 q.2.2
    linarith
  have h1_dom : φ 1 ≠ ⊤ := by
    rw [hφ.map_one]
    exact EReal.coe_ne_top 0
  have hlam_nn : 0 ≤ lam := by
    by_contra! hlt
    let b : ℝ := max 0 ((lam * ρ - tau * (W_opt - rumSurplus F u) - 1) / lam)
    have hmem : (1, b, W_opt - rumSurplus F u) ∈ droSepSet φ F u W_opt :=
      mem_droSepSet_of_const hF u W_opt zero_le_one h1_dom
        (by rw [hφ.map_one, EReal.toReal_zero]; exact le_max_left _ _) (by linarith)
    have hs := hsep0 _ hmem
    have hb_ge : (lam * ρ - tau * (W_opt - rumSurplus F u) - 1) / lam ≤ b := le_max_right _ _
    have hmul := (div_le_iff_of_neg hlt).mp hb_ge
    linarith
  have htau_nn : 0 ≤ tau := by
    by_contra! hlt
    let c : ℝ := max (W_opt - rumSurplus F u) ((lam * ρ - 1) / tau)
    have hmem : (1, 0, c) ∈ droSepSet φ F u W_opt :=
      mem_droSepSet_of_const hF u W_opt zero_le_one h1_dom
        (by rw [hφ.map_one, EReal.toReal_zero])
        (by linarith [le_max_left (W_opt - rumSurplus F u) ((lam * ρ - 1) / tau)])
    have hs := hsep0 _ hmem
    have hc_ge : (lam * ρ - 1) / tau ≤ c := le_max_right _ _
    have hmul := (div_le_iff_of_neg hlt).mp hc_ge
    linarith
  have htau_pos : 0 < tau := by
    refine lt_of_le_of_ne htau_nn fun htau0 ↦ ?_
    have htau0' : tau = 0 := htau0.symm
    have hmem1 : (1, 0, W_opt - rumSurplus F u) ∈ droSepSet φ F u W_opt :=
      mem_droSepSet_of_const hF u W_opt zero_le_one h1_dom
        (by rw [hφ.map_one, EReal.toReal_zero]) (by linarith)
    have hlam0 : lam = 0 := by
      have hs := hsep0 _ hmem1
      rw [htau0'] at hs
      nlinarith
    obtain ⟨r, hr_pos, hr_ball⟩ := exists_radius_domPhi hφ
    set d := min (r / 2) (1 / 2)
    have hd_pos : 0 < d := lt_min (half_pos hr_pos) (by norm_num)
    have hd_lt_r : d < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hd_lt_one : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have h1p_ball : 1 + d ∈ Metric.ball (1 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hd_pos, hd_lt_r]
    have h1m_ball : 1 - d ∈ Metric.ball (1 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hd_pos, hd_lt_r]
    have hmem_p : (1 + d, (φ (1 + d)).toReal, W_opt - (1 + d) * rumSurplus F u) ∈
        droSepSet φ F u W_opt :=
      mem_droSepSet_of_const hF u W_opt (by linarith) (hr_ball h1p_ball) le_rfl le_rfl
    have hmem_m : (1 - d, (φ (1 - d)).toReal, W_opt - (1 - d) * rumSurplus F u) ∈
        droSepSet φ F u W_opt :=
      mem_droSepSet_of_const hF u W_opt (by linarith) (hr_ball h1m_ball) le_rfl le_rfl
    have hsp := hsep0 _ hmem_p
    have hsm := hsep0 _ hmem_m
    rw [htau0', hlam0] at hsp hsm
    have hmu0 : mu = 0 := by nlinarith
    refine hf_ne (ContinuousLinearMap.ext fun ⟨a, b, c⟩ ↦ ?_)
    have h0 := hf_lin a b c
    rw [hmu0, hlam0, htau0'] at h0
    simp only [zero_apply]
    linarith
  let lam' : ℝ := lam / tau
  let mu' : ℝ := mu / tau
  have hlam'_nn : 0 ≤ lam' := div_nonneg hlam_nn htau_pos.le
  have hsep' : ∀ q ∈ droSepSet φ F u W_opt,
      mu' + lam' * ρ ≤ mu' * q.1 + lam' * q.2.1 + q.2.2 := by
    intro q hq
    have hs := hsep0 q hq
    have hlhs : mu' + lam' * ρ = (mu + lam * ρ) / tau := by
      dsimp [mu', lam']; field_simp [htau_pos.ne']
    have hrhs : mu' * q.1 + lam' * q.2.1 + q.2.2 =
        (mu * q.1 + lam * q.2.1 + tau * q.2.2) / tau := by
      dsimp [mu', lam']; field_simp [htau_pos.ne']
    rw [hlhs, hrhs, div_le_div_iff_of_pos_right htau_pos]
    linarith
  have hW_ge : 0 ≤ W_opt - (lam' * ρ + rumSurplus F u) := by
    have h0 := simple_test_ineq hφ hF ρ u W_opt lam' mu' hsep' 0 (fun _ ↦ 1)
      (fun _ _ ↦ h1_dom) (fun _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
      (fun _ _ _ _ _ ↦ disjoint_empty _)
    simpa using h0
  obtain ⟨t, ht_range⟩ := (domRat_countable φ).exists_eq_range (domRat_nonempty hφ)
  have ht_dom : ∀ n : ℕ, φ (t n) ≠ ⊤ := by
    intro n
    have hm : t n ∈ domRat φ := by rw [ht_range]; exact ⟨n, rfl⟩
    exact hm.1
  let g : ℕ → EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun n ε ↦ (t n - 1) * (surplusKernel u ε - mu') - lam' * (φ (t n)).toReal
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦
    (measurable_const.mul ((measurable_surplusKernel_right u).sub measurable_const)).sub
      measurable_const
  have hg_int : ∀ n : ℕ, Integrable (g n) F := fun n ↦
    ((hH_int.sub (integrable_const mu')).const_mul (t n - 1)).sub (integrable_const _)
  let s : ℕ → EuclideanSpace ℝ (Fin (J + 1)) → ℝ≥0∞ :=
    fun N ε ↦ Finset.sup (Finset.range (N + 1)) fun n ↦ ENNReal.ofReal (g n ε)
  have hs_meas : ∀ N : ℕ, Measurable (s N) := by
    intro N
    dsimp [s]
    induction Finset.range (N + 1) using Finset.induction_on with
    | empty =>
      simp
    | @insert a S _ ih =>
      have heq : (fun ε ↦ (insert a S).sup fun n ↦ ENNReal.ofReal (g n ε)) =
          fun ε ↦ ENNReal.ofReal (g a ε) ⊔ S.sup fun n ↦ ENNReal.ofReal (g n ε) := by
        funext ε; exact Finset.sup_insert
      rw [heq]
      exact (ENNReal.measurable_ofReal.comp (hg_meas a)).sup ih
  have hs_mono : Monotone s := by
    intro M N hMN ε
    exact Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hMN 1))
  have hs_iSup : ∀ ε,
      (⨆ N : ℕ, s N ε) =
        erealToENNReal (perspConj φ lam' (surplusKernel u ε - mu') -
          ((surplusKernel u ε - mu' : ℝ) : EReal)) := by
    intro ε
    rw [excess_ennreal_eq_iSup_nat hφ hlam'_nn ht_range]
    apply le_antisymm
    · refine iSup_le fun N ↦ Finset.sup_le fun n _ ↦ ?_
      exact le_iSup (fun k : ℕ ↦ ENNReal.ofReal (g k ε)) n
    · refine iSup_le fun n ↦ ?_
      exact le_iSup_of_le n
        (Finset.le_sup (f := fun k ↦ ENNReal.ofReal (g k ε))
          (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  have hs_bound : ∀ N : ℕ,
      ∫⁻ ε, s N ε ∂F ≤ ENNReal.ofReal (W_opt - (lam' * ρ + rumSurplus F u)) := by
    intro N
    let E : ℕ → Set (EuclideanSpace ℝ (Fin (J + 1))) :=
      fun n ↦ { ε | 0 < g n ε ∧ (∀ k ∈ Finset.range n, g k ε < g n ε) ∧
        (∀ k ∈ Finset.range (N + 1), g k ε ≤ g n ε) }
    have hEm : ∀ n ∈ Finset.range (N + 1), MeasurableSet (E n) := by
      intro n _
      have heq : E n = { ε | 0 < g n ε } ∩
          ((⋂ k ∈ Finset.range n, { ε | g k ε < g n ε }) ∩
            (⋂ k ∈ Finset.range (N + 1), { ε | g k ε ≤ g n ε })) := by
        ext ε; simp [E]
      rw [heq]
      refine (measurableSet_lt measurable_const (hg_meas n)).inter
        ((Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_lt (hg_meas k) (hg_meas n)).inter
          (Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_le (hg_meas k) (hg_meas n)))
    have hEd : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint E := by
      intro i hi j hj hij
      rw [Function.onFun, Set.disjoint_left]
      intro ε hεi hεj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have h1 := hεj.2.1 i (Finset.mem_range.mpr hlt)
        have h2 := hεi.2.2 j (Finset.mem_coe.mp hj)
        linarith
      · exact hij rfl
      · have h1 := hεi.2.1 j (Finset.mem_range.mpr hgt)
        have h2 := hεj.2.2 i (Finset.mem_coe.mp hi)
        linarith
    have hs_part : ∀ ε,
        s N ε =
          ∑ n ∈ Finset.range (N + 1), (E n).indicator (fun ε' ↦ ENNReal.ofReal (g n ε')) ε := by
      intro ε
      by_cases hex : ∃ n ∈ Finset.range (N + 1), ε ∈ E n
      · obtain ⟨n, hn, hε⟩ := hex
        rw [Finset.sum_eq_single n]
        · rw [indicator_of_mem hε]
          apply le_antisymm
          · refine Finset.sup_le fun k hk ↦ ?_
            exact ENNReal.ofReal_le_ofReal (hε.2.2 k hk)
          · exact Finset.le_sup (f := fun k ↦ ENNReal.ofReal (g k ε)) hn
        · intro k hk hne
          exact indicator_of_notMem (Set.disjoint_right.mp (hEd hk hn hne) hε) _
        · intro hnot; exact absurd hn hnot
      · push Not at hex
        have hnonpos : ∀ k ∈ Finset.range (N + 1), g k ε ≤ 0 := by
          intro k hk
          by_contra! hpos
          let M := (Finset.range (N + 1)).sup' ⟨k, hk⟩ (fun j ↦ g j ε)
          have hM_pos : 0 < M := hpos.trans_le (Finset.le_sup' (fun j ↦ g j ε) hk)
          obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_sup' ⟨k, hk⟩ (fun j ↦ g j ε)
          let S_max := (Finset.range (N + 1)).filter fun j ↦ g j ε = M
          have hS_ne : S_max.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨hm₀_mem, hm₀_eq.symm⟩⟩
          let n := S_max.min' hS_ne
          have hn_mem : n ∈ S_max := Finset.min'_mem S_max hS_ne
          have hn_range : n ∈ Finset.range (N + 1) := (Finset.mem_filter.mp hn_mem).1
          have hn_val : g n ε = M := (Finset.mem_filter.mp hn_mem).2
          have hε_mem : ε ∈ E n := by
            refine ⟨by linarith, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
            · have hj_range : j ∈ Finset.range (N + 1) :=
                Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Finset.mem_range.mp hn_range))
              have hj_le : g j ε ≤ M := Finset.le_sup' (fun i ↦ g i ε) hj_range
              have hj_ne : g j ε ≠ M := by
                intro heq
                have hjS : j ∈ S_max := Finset.mem_filter.mpr ⟨hj_range, heq⟩
                have hle := Finset.min'_le S_max j hjS
                have hlt := Finset.mem_range.mp hj
                omega
              linarith [lt_of_le_of_ne hj_le hj_ne]
            · rw [hn_val]
              exact Finset.le_sup' (fun i ↦ g i ε) hj
          exact hex n hn_range hε_mem
        rw [Finset.sum_eq_zero]
        · dsimp [s]
          refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) zero_le
          rw [ENNReal.ofReal_of_nonpos (hnonpos k hk)]
        · intro n hn
          exact indicator_of_notMem (hex n hn) _
    have hlint_eq : ∫⁻ ε, s N ε ∂F =
        ∑ n ∈ Finset.range (N + 1), ENNReal.ofReal (∫ ε in E n, g n ε ∂F) := by
      simp_rw [hs_part]
      have hsum_lint : ∀ S : Finset ℕ, (∀ n ∈ S, MeasurableSet (E n)) →
          (∫⁻ ε, ∑ n ∈ S, (E n).indicator (fun ε' ↦ ENNReal.ofReal (g n ε')) ε ∂F) =
            ∑ n ∈ S, ∫⁻ ε in E n, ENNReal.ofReal (g n ε) ∂F := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert a S ha ih =>
          intro hSm
          simp_rw [Finset.sum_insert ha]
          let fa : EuclideanSpace ℝ (Fin (J + 1)) → ℝ≥0∞ :=
            (E a).indicator (fun ε' ↦ ENNReal.ofReal (g a ε'))
          have hfa : AEMeasurable fa F :=
            ((ENNReal.measurable_ofReal.comp (hg_meas a)).indicator
              (hSm a (Finset.mem_insert_self a S))).aemeasurable
          change (∫⁻ ε, fa ε + ∑ n ∈ S, (E n).indicator (fun ε' ↦ ENNReal.ofReal (g n ε')) ε ∂F) = _
          rw [lintegral_add_left' hfa,
            lintegral_indicator (hSm a (Finset.mem_insert_self a S)),
            ih fun n hn ↦ hSm n (Finset.mem_insert_of_mem hn)]
      rw [hsum_lint _ hEm]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n).integrableOn
        (ae_restrict_mem (hEm n hn) |>.mono fun ε hε ↦ hε.1.le)]
    have hset_nn : ∀ n ∈ Finset.range (N + 1), 0 ≤ ∫ ε in E n, g n ε ∂F := fun n hn ↦
      setIntegral_nonneg (hEm n hn) fun ε hε ↦ hε.1.le
    rw [hlint_eq, ← ENNReal.ofReal_sum_of_nonneg hset_nn]
    exact ENNReal.ofReal_le_ofReal
      (simple_test_ineq hφ hF ρ u W_opt lam' mu' hsep' N t (fun n _ ↦ ht_dom n) E hEm hEd)
  have hlint_sup :
      ∫⁻ ε, erealToENNReal
        (perspConj φ lam' (surplusKernel u ε - mu') - ((surplusKernel u ε - mu' : ℝ) : EReal)) ∂F ≤
      ENNReal.ofReal (W_opt - (lam' * ρ + rumSurplus F u)) := by
    simp_rw [← hs_iSup]
    rw [lintegral_iSup hs_meas hs_mono]
    exact iSup_le hs_bound
  have hdual_le : dualObj φ F ρ u lam' mu' ≤ (W_opt : EReal) := by
    rw [dualObj_def]
    calc
      ((lam' * ρ + rumSurplus F u : ℝ) : EReal) +
          ((∫⁻ ε, erealToENNReal
            (perspConj φ lam' (surplusKernel u ε - mu') -
              ((surplusKernel u ε - mu' : ℝ) : EReal)) ∂F : ℝ≥0∞) : EReal)
        ≤ ((lam' * ρ + rumSurplus F u : ℝ) : EReal) +
            ((ENNReal.ofReal (W_opt - (lam' * ρ + rumSurplus F u)) : ℝ≥0∞) : EReal) :=
          add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint_sup) _
      _ = ((lam' * ρ + rumSurplus F u : ℝ) : EReal) +
            ((W_opt - (lam' * ρ + rumSurplus F u) : ℝ) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hW_ge]
      _ = (W_opt : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          ring
  refine iInf₂_le_of_le lam' hlam'_nn ?_
  exact (iInf_le (fun m ↦ dualObj φ F ρ u lam' m) mu').trans (hdual_le.trans hW_eq.symm.le)

private lemma perspConj_antitone_lam {φ : ℝ → EReal} (hφ : ∀ t : ℝ, 0 ≤ φ t) {lam₁ lam₂ : ℝ}
    (hle : lam₁ ≤ lam₂) (y : ℝ) :
    perspConj φ lam₂ y ≤ perspConj φ lam₁ y := by
  rw [perspConj_def, perspConj_def]
  refine iSup_le fun t ↦ ?_
  rcases eq_or_ne (φ t) ⊤ with ht | ht
  · rw [ite_eq_left ht]; exact bot_le
  · rw [ite_eq_right ht]
    refine le_iSup_of_le t ?_
    rw [ite_eq_right ht]
    have hbot : φ t ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ t))
    set r := (φ t).toReal
    have hr : (r : EReal) = φ t := EReal.coe_toReal ht hbot
    have hr_nn : 0 ≤ r := EReal.toReal_nonneg (hφ t)
    rw [← hr, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    nlinarith [mul_le_mul_of_nonneg_right hle hr_nn]

/-- Restricting the dual infimum from `λ ≥ 0` to strictly positive multipliers `λ > 0` does not
change the optimal dual value. -/
theorem iInf_dualObj_eq_iInf_pos {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    (⨅ (lam : ℝ) (_ : 0 ≤ lam), ⨅ mu : ℝ, dualObj φ F ρ u lam mu) =
      ⨅ (lam : ℝ) (_ : 0 < lam), ⨅ mu : ℝ, dualObj φ F ρ u lam mu := by
  apply le_antisymm
  · exact le_iInf fun lam ↦ le_iInf fun hlam ↦ iInf₂_le_of_le lam hlam.le le_rfl
  · refine le_iInf fun lam ↦ le_iInf fun hlam ↦ le_iInf fun mu ↦ ?_
    rcases lt_or_eq_of_le hlam with hpos | rfl
    · exact iInf₂_le_of_le lam hpos (iInf_le (fun m ↦ dualObj φ F ρ u lam m) mu)
    · set B := ⨅ (l : ℝ) (_ : 0 < l), ⨅ m : ℝ, dualObj φ F ρ u l m
      let I : ℝ≥0∞ := ∫⁻ ε, erealToENNReal
        (perspConj φ 0 (surplusKernel u ε - mu) - ((surplusKernel u ε - mu : ℝ) : EReal)) ∂F
      have h_upper : ∀ {l : ℝ}, 0 < l →
          dualObj φ F ρ u l mu ≤ ((l * ρ + rumSurplus F u : ℝ) : EReal) + (I : EReal) := by
        intro l hl; rw [dualObj_def]
        refine add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono fun ε ↦
          erealToENNReal_mono ?_ (EReal.sub_le_sub (perspConj_antitone_lam hφ.nonneg hl.le _)
            le_rfl))) _
        rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
          zero_add]
        exact id_le_perspConj hφ.map_one l (surplusKernel u ε - mu)
      rcases eq_or_ne I ⊤ with hI | hI
      · rw [dualObj_def, show (∫⁻ ε, erealToENNReal (perspConj φ 0 (surplusKernel u ε - mu) -
            ((surplusKernel u ε - mu : ℝ) : EReal)) ∂F) = ⊤ from hI,
          EReal.coe_ennreal_top, EReal.coe_add_top]; exact le_top
      · have hB_le : ∀ {l : ℝ}, 0 < l →
            B ≤ ((l * ρ + rumSurplus F u + I.toReal : ℝ) : EReal) := fun {l} hl ↦
          ((iInf₂_le_of_le l hl (iInf_le (fun m ↦ dualObj φ F ρ u l m) mu)).trans
            (h_upper hl)).trans_eq (by rw [← EReal.coe_ennreal_toReal hI, ← EReal.coe_add])
        have hB_ne_top : B ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hB_le zero_lt_one)
        have h0_eq : dualObj φ F ρ u 0 mu = ((rumSurplus F u + I.toReal : ℝ) : EReal) := by
          rw [dualObj_def, zero_mul, zero_add, ← EReal.coe_ennreal_toReal hI, ← EReal.coe_add]
        rw [h0_eq]; by_contra! hlt
        have hB_ne_bot : B ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans hlt)
        have hB_lt : rumSurplus F u + I.toReal < B.toReal := by
          rwa [← EReal.coe_lt_coe_iff, EReal.coe_toReal hB_ne_top hB_ne_bot]
        set eps := B.toReal - (rumSurplus F u + I.toReal)
        have heps : 0 < eps := sub_pos.mpr hB_lt
        let l : ℝ := eps / (2 * (|ρ| + 1))
        have hl_pos : 0 < l := div_pos heps (mul_pos (by norm_num) (by linarith [abs_nonneg ρ]))
        have hBl := hB_le hl_pos
        rw [← EReal.coe_toReal hB_ne_top hB_ne_bot, EReal.coe_le_coe_iff] at hBl
        have hlρ : l * ρ ≤ eps / 2 := by
          have h1 : l * ρ ≤ l * (|ρ| + 1) :=
            mul_le_mul_of_nonneg_left ((le_abs_self ρ).trans (by linarith)) hl_pos.le
          have h2 : l * (|ρ| + 1) = eps / 2 := by
            dsimp [l]; field_simp [show (|ρ| + 1) ≠ 0 by linarith [abs_nonneg ρ]]
          linarith
        dsimp [eps] at hlρ; linarith

private lemma convexOn_of_phiConj_eq {φ : ℝ → EReal} {φStar : ℝ → ℝ} (hφ : IsPhiDivGen φ)
    (hconj : ∀ s : ℝ, phiConj φ s = (φStar s : EReal)) : ConvexOn ℝ Set.univ φStar := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [← EReal.coe_le_coe_iff, ← hconj, EReal.coe_add, EReal.coe_mul, EReal.coe_mul, phiConj_apply]
  refine iSup_le fun t ↦ ?_
  rcases eq_or_ne (φ t) ⊤ with ht | ht
  · rw [ht, EReal.sub_top]; exact bot_le
  · have ht_bot : φ t ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ.nonneg t))
    set r := (φ t).toReal; have hr : (r : EReal) = φ t := EReal.coe_toReal ht ht_bot
    have hle : ∀ s, t * s - r ≤ φStar s := fun s ↦ by
      have h1 : ((t * s : ℝ) : EReal) - φ t ≤ phiConj φ s := by
        rw [phiConj_apply]; exact le_iSup (fun x ↦ ((x * s : ℝ) : EReal) - φ x) t
      rwa [← hr, ← EReal.coe_sub, hconj, EReal.coe_le_coe_iff] at h1
    rw [← hr, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    calc t * (a * s₁ + b * s₂) - r = a * (t * s₁ - r) + b * (t * s₂ - r) := by
          calc t * (a * s₁ + b * s₂) - r
              = t * (a * s₁ + b * s₂) - (a + b) * r := by rw [hab, one_mul]
            _ = a * (t * s₁ - r) + b * (t * s₂ - r) := by ring
      _ ≤ a * φStar s₁ + b * φStar s₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (hle s₁) ha) (mul_le_mul_of_nonneg_left (hle s₂) hb)

/-- When `φ* = φStar` on `ℝ` and `λ > 0`, failure of `F`-integrability of
`ε ↦ φStar ((H(u, ε) - μ) / λ)` forces `dualObj φ F ρ u λ μ = ⊤`. -/
theorem dualObj_eq_top_of_not_integrable {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hconj : ∀ s : ℝ, phiConj φ s = (φStar s : EReal)) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) {lam : ℝ} (hlam : 0 < lam) (mu : ℝ)
    (hnint : ¬ Integrable (fun ε ↦ φStar ((surplusKernel u ε - mu) / lam)) F) :
    dualObj φ F ρ u lam mu = ⊤ := by
  have : IsProbabilityMeasure F := hF.isProb
  have hH_int := integrable_surplusKernel_of_coords F hF.integrable_coord u
  have hcont_phiStar : Continuous φStar :=
    continuousOn_univ.mp ((convexOn_of_phiConj_eq hφ hconj).continuousOn isOpen_univ)
  let g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun ε ↦ lam * φStar ((surplusKernel u ε - mu) / lam) - (surplusKernel u ε - mu)
  have hg_cont : Continuous g :=
    (continuous_const.mul (hcont_phiStar.comp
      (((continuous_surplusKernel_right u).sub continuous_const).div_const lam))).sub
      ((continuous_surplusKernel_right u).sub continuous_const)
  have hg_eq : ∀ ε, perspConj φ lam (surplusKernel u ε - mu) -
      ((surplusKernel u ε - mu : ℝ) : EReal) = (g ε : EReal) := fun ε ↦ by
    rw [perspConj_eq_mul_phiConj_of_pos φ hlam, hconj, ← EReal.coe_mul, ← EReal.coe_sub]
  have hg_nonneg : ∀ ε, 0 ≤ g ε := fun ε ↦ by
    have hge := id_le_perspConj hφ.map_one lam (surplusKernel u ε - mu)
    rw [perspConj_eq_mul_phiConj_of_pos φ hlam, hconj, ← EReal.coe_mul,
      EReal.coe_le_coe_iff] at hge
    exact sub_nonneg.mpr hge
  have hlint_top : ∫⁻ ε, erealToENNReal (perspConj φ lam (surplusKernel u ε - mu) -
      ((surplusKernel u ε - mu : ℝ) : EReal)) ∂F = ⊤ := by
    simp_rw [hg_eq, erealToENNReal_coe]; by_contra hne
    have hfi : HasFiniteIntegral g F := by
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg _)] using
        lt_top_iff_ne_top.mpr hne
    have hmul_int : Integrable (fun ε ↦ lam * φStar ((surplusKernel u ε - mu) / lam)) F :=
      (Integrable.add ⟨hg_cont.measurable.aestronglyMeasurable, hfi⟩
        (hH_int.sub (integrable_const mu))).congr (Filter.Eventually.of_forall fun ε ↦ by simp [g])
    exact hnint ((hmul_int.const_mul lam⁻¹).congr
      (Filter.Eventually.of_forall fun ε ↦ by simp [hlam.ne']))
  rw [dualObj_def, hlint_top, EReal.coe_ennreal_top, EReal.coe_add_top]

/-- Unconditional real-valued strong duality for `ρ > 0` when `φ* = φStar` on `ℝ`, setting
non-integrable `(λ, μ)` pairs to `⊤`. -/
theorem droSurplus_eq_iInf_realDualObj_ite {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hconj : ∀ s : ℝ, phiConj φ s = (φStar s : EReal)) {ρ : ℝ} (hρ : 0 < ρ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (hfin : droSurplus φ F ρ u < ⊤) :
    droSurplus φ F ρ u =
      ⨅ (lam : ℝ) (_ : 0 < lam), ⨅ mu : ℝ,
        @ite EReal (Integrable (fun ε ↦ φStar ((surplusKernel u ε - mu) / lam)) F)
          (Classical.propDecidable _) (realDualObj φStar F ρ u lam mu : EReal) ⊤ := by
  rw [droSurplus_eq_iInf_dualObj hφ hF hρ u hfin, iInf_dualObj_eq_iInf_pos hφ ρ u]
  refine iInf_congr fun lam ↦ iInf_congr fun hlam ↦ iInf_congr fun mu ↦ ?_
  by_cases hint : Integrable (fun ε ↦ φStar ((surplusKernel u ε - mu) / lam)) F
  · rw [ite_eq_left hint]; exact dualObj_eq_coe_realDualObj hφ hF hconj ρ u hlam mu hint
  · rw [ite_eq_right hint]; exact dualObj_eq_top_of_not_integrable hφ hF hconj ρ u hlam mu hint

/-- Real-valued strong duality for `ρ > 0` with general integrability threshold `lam₀ ≥ 0`:
when `φ* = φStar` is integrable for `λ > lam₀` and non-integrable for `0 < λ ≤ lam₀`
(vacuous when `lam₀ = 0`), `W^{DRO}(u)` equals the infimum of `realDualObj` over `λ > lam₀`. -/
theorem droSurplus_eq_iInf_realDualObj {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hconj : ∀ s : ℝ, phiConj φ s = (φStar s : EReal)) {ρ lam₀ : ℝ} (hρ : 0 < ρ)
    (hlam₀ : 0 ≤ lam₀) (u : EuclideanSpace ℝ (Fin (J + 1))) (hfin : droSurplus φ F ρ u < ⊤)
    (hint : ∀ (lam mu : ℝ), lam₀ < lam →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - mu) / lam)) F)
    (hnonint : ∀ (lam mu : ℝ), 0 < lam → lam ≤ lam₀ →
      ¬ Integrable (fun ε ↦ φStar ((surplusKernel u ε - mu) / lam)) F) :
    droSurplus φ F ρ u =
      ⨅ (lam : ℝ) (_ : lam₀ < lam), ⨅ mu : ℝ, (realDualObj φStar F ρ u lam mu : EReal) := by
  rw [droSurplus_eq_iInf_realDualObj_ite hφ hF hconj hρ u hfin]
  apply le_antisymm
  · refine le_iInf fun lam ↦ le_iInf fun hlam ↦ le_iInf fun mu ↦ ?_
    refine iInf₂_le_of_le lam (hlam₀.trans_lt hlam) (iInf_le_of_le mu ?_)
    rw [ite_eq_left (hint lam mu hlam)]
  · refine le_iInf fun lam ↦ le_iInf fun hlam_pos ↦ le_iInf fun mu ↦ ?_
    by_cases hgt : lam₀ < lam
    · rw [ite_eq_left (hint lam mu hgt)]
      exact iInf₂_le_of_le lam hgt (iInf_le (fun m ↦ (realDualObj φStar F ρ u lam m : EReal)) mu)
    · rw [ite_eq_right (hnonint lam mu hlam_pos (not_lt.mp hgt))]; exact le_top

end StrongDuality

/-! ### Joint convexity of the real dual objective in `(λ, μ)` -/

section DualConvexity

/-- Joint convexity of `p ↦ realDualObj φStar F ρ u p.1 p.2` on `{p : ℝ × ℝ | lam₀ < p.1}` for
any threshold `lam₀ ≥ 0` when `φStar` is convex on `ℝ`. -/
theorem convexOn_realDualObj {J : ℕ} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (hφStar : ConvexOn ℝ Set.univ φStar) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    (hint : ∀ p : ℝ × ℝ, lam₀ < p.1 →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - p.2) / p.1)) F) :
    ConvexOn ℝ { p : ℝ × ℝ | lam₀ < p.1 }
      (fun p : ℝ × ℝ ↦ realDualObj φStar F ρ u p.1 p.2) := by
  have : IsProbabilityMeasure F := hF.isProb
  have hpersp := TauCeti.convexOn_realPerspective hφStar
  have hconv_dom : Convex ℝ { p : ℝ × ℝ | lam₀ < p.1 } := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hp₁ hp₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hp₂
    · exact calc lam₀ = a * lam₀ + b * lam₀ := by rw [← add_mul, hab, one_mul]
        _ < a * p₁.1 + b * p₂.1 := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hp₁ ha_pos) (mul_le_mul_of_nonneg_left hp₂.le hb)
  refine ⟨hconv_dom, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq] at hp₁ hp₂
  have hp_gt : lam₀ < (a • p₁ + b • p₂).1 := hconv_dom hp₁ hp₂ ha hb hab
  have hp₁_pos : 0 < p₁.1 := hlam₀.trans_lt hp₁
  have hp₂_pos : 0 < p₂.1 := hlam₀.trans_lt hp₂
  have hp_pos : 0 < (a • p₁ + b • p₂).1 := hlam₀.trans_lt hp_gt
  have hpt : ∀ ε, (a • p₁ + b • p₂).1 *
        φStar ((surplusKernel u ε - (a • p₁ + b • p₂).2) / (a • p₁ + b • p₂).1) ≤
      a * (p₁.1 * φStar ((surplusKernel u ε - p₁.2) / p₁.1)) +
        b * (p₂.1 * φStar ((surplusKernel u ε - p₂.2) / p₂.1)) := fun ε ↦ by
    let q₁ : ℝ × ℝ := (surplusKernel u ε - p₁.2, p₁.1)
    let q₂ : ℝ × ℝ := (surplusKernel u ε - p₂.2, p₂.1)
    have hq₁ : q₁ ∈ { q : ℝ × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ Set.univ } := ⟨hp₁_pos, trivial⟩
    have hq₂ : q₂ ∈ { q : ℝ × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ Set.univ } := ⟨hp₂_pos, trivial⟩
    have hq_combo : a • q₁ + b • q₂ =
        (surplusKernel u ε - (a • p₁ + b • p₂).2, (a • p₁ + b • p₂).1) := by
      ext <;> simp only [q₁, q₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add,
        Prod.smul_snd]
      calc a * (surplusKernel u ε - p₁.2) + b * (surplusKernel u ε - p₂.2)
          = (a + b) * surplusKernel u ε - (a * p₁.2 + b * p₂.2) := by ring
        _ = surplusKernel u ε - (a * p₁.2 + b * p₂.2) := by rw [hab, one_mul]
    have hineq := hpersp.2 hq₁ hq₂ ha hb hab
    rw [hq_combo, TauCeti.realPerspective_of_pos _ hp_pos,
      TauCeti.realPerspective_of_pos _ hp₁_pos,
      TauCeti.realPerspective_of_pos _ hp₂_pos] at hineq
    simpa [q₁, q₂, smul_eq_mul, inv_mul_eq_div] using hineq
  have hint_combo := (hint (a • p₁ + b • p₂) hp_gt).const_mul (a • p₁ + b • p₂).1
  have hint_1 := (hint p₁ hp₁).const_mul p₁.1 |>.const_mul a
  have hint_2 := (hint p₂ hp₂).const_mul p₂.1 |>.const_mul b
  have hint_rhs : Integrable (fun ε ↦ a * (p₁.1 * φStar ((surplusKernel u ε - p₁.2) / p₁.1)) +
      b * (p₂.1 * φStar ((surplusKernel u ε - p₂.2) / p₂.1))) F := hint_1.add hint_2
  have hint_le := integral_mono hint_combo hint_rhs hpt
  rw [integral_const_mul, integral_add hint_1 hint_2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hint_le
  simp only [realDualObj_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hint_le ⊢
  linarith

/-- Under Assumption 2 (`IsSmoothDualPhiGen φ φStar`), `realDualObj φStar F ρ u` is jointly
convex in `(λ, μ)` on `{p : ℝ × ℝ | lam₀ < p.1}` for any threshold `lam₀ ≥ 0`. -/
theorem convexOn_realDualObj_of_smooth {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    (hint : ∀ p : ℝ × ℝ, lam₀ < p.1 →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - p.2) / p.1)) F) :
    ConvexOn ℝ { p : ℝ × ℝ | lam₀ < p.1 }
      (fun p : ℝ × ℝ ↦ realDualObj φStar F ρ u p.1 p.2) :=
  convexOn_realDualObj hF hdual.strictConvex.convexOn ρ u hlam₀ hint

end DualConvexity

end Papers.arxiv_2303_05888

end

end
