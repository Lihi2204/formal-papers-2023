module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanina Y. Shkel, Anuj Kumar Yadav,
   "Information Spectrum Converse for Minimum Entropy Couplings and Functional Representations",
   arXiv:2305.05745 (v1), https://arxiv.org/abs/2305.05745v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.InformationSpectrum.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2305_05745.CouplingEquivalence

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Order.Monotone

/-!
# Information Spectrum Converse for Functional Representations and Minimum Entropy Couplings

Formalization of the pointwise and supremum information spectrum converses for functional
representations, almost-everywhere agreement of the strict and non-strict supremum spectra
$G(t)$ and $G'(t)$ on $(0, \infty)$, the direct information-spectrum lower bound $K_\alpha(P_{XY})$
for all Rényi orders $\alpha \in [0, \infty)$ (including its complementary tail representation for
$\alpha > 1$), the direct lower bound $K_\alpha(P_{XY}) \le H_\alpha^\star(P_{XY})$ on minimum
entropy functional representations and couplings, domination of the conditional Rényi entropies,
and a correlated binary benchmark witness.

## Main declarations

- `Papers.arxiv_2305_05745.spectrumConverse_strict_at`,
  `Papers.arxiv_2305_05745.spectrumConverse_strict`,
  `Papers.arxiv_2305_05745.spectrumConverse_strict_of_support`,
  `Papers.arxiv_2305_05745.spectrumConverse_nonStrict_at`,
  `Papers.arxiv_2305_05745.spectrumConverse_nonStrict`.
- `Papers.arxiv_2305_05745.supSpectrumStrict`,
  `Papers.arxiv_2305_05745.supSpectrumStrict_def`,
  `Papers.arxiv_2305_05745.supSpectrumNonStrict`,
  `Papers.arxiv_2305_05745.supSpectrumNonStrict_def`,
  `Papers.arxiv_2305_05745.supSpectrumReal`,
  `Papers.arxiv_2305_05745.supSpectrumReal_def`,
  `Papers.arxiv_2305_05745.spectrumIntegrandJ`,
  `Papers.arxiv_2305_05745.spectrumIntegrandJ_def`,
  `Papers.arxiv_2305_05745.supSpectrumStrict_le_one`,
  `Papers.arxiv_2305_05745.supSpectrumNonStrict_le_one`,
  `Papers.arxiv_2305_05745.supSpectrumStrict_antitone`,
  `Papers.arxiv_2305_05745.supSpectrumNonStrict_antitone`,
  `Papers.arxiv_2305_05745.supSpectrumStrict_le_nonStrict`,
  `Papers.arxiv_2305_05745.supSpectrumNonStrict_le_strict_of_lt`,
  `Papers.arxiv_2305_05745.supSpectrumNonStrict_ae_eq_strict`.
- `Papers.arxiv_2305_05745.spectrumLowerBound`,
  `Papers.arxiv_2305_05745.spectrumLowerBound_def`,
  `Papers.arxiv_2305_05745.spectrumLowerBound_eq_spectrumEntropy`,
  `Papers.arxiv_2305_05745.spectrumLowerBound_one_eq_ofReal`,
  `Papers.arxiv_2305_05745.spectrumLowerBound_ne_one_eq_ofReal`,
  `Papers.arxiv_2305_05745.spectrumLowerBound_gt_one_eq_complement`,
  `Papers.arxiv_2305_05745.spectrumLowerBound_le_minEntropyFunctionalRep`,
  `Papers.arxiv_2305_05745.spectrumLowerBound_le_minEntropyCoupling`,
  `Papers.arxiv_2305_05745.sup_pmfRenyiEntropyBits_le_spectrumLowerBound`,
  `Papers.arxiv_2305_05745.exists_nondegenerate_spectrumConverse_strict`.

## Source correspondence

In `main.tex` (arXiv:2305.05745v1, Section III, Section V, and
Appendix C):
- Pointwise and supremum information spectrum converses: `spectrumConverse_strict_at`,
  `spectrumConverse_strict`, `spectrumConverse_strict_of_support`,
  `spectrumConverse_nonStrict_at`, `spectrumConverse_nonStrict`.
- Supremum information spectra $G(t)$ and $G'(t)$ and almost-everywhere agreement on $(0, \infty)$:
  `supSpectrumStrict`, `supSpectrumStrict_def`, `supSpectrumNonStrict`, `supSpectrumNonStrict_def`,
  `supSpectrumReal`, `supSpectrumReal_def`, `spectrumIntegrandJ`, `spectrumIntegrandJ_def`,
  `supSpectrumStrict_le_one`, `supSpectrumNonStrict_le_one`, `supSpectrumStrict_antitone`,
  `supSpectrumNonStrict_antitone`, `supSpectrumStrict_le_nonStrict`,
  `supSpectrumNonStrict_le_strict_of_lt`, `supSpectrumNonStrict_ae_eq_strict`.
- Direct spectrum entropy lower bound $K_\alpha(P_{XY})$ and lower bound on $H_\alpha^\star$:
  `spectrumLowerBound`, `spectrumLowerBound_def`, `spectrumLowerBound_eq_spectrumEntropy`,
  `spectrumLowerBound_one_eq_ofReal`, `spectrumLowerBound_ne_one_eq_ofReal`,
  `spectrumLowerBound_gt_one_eq_complement`, `spectrumLowerBound_le_minEntropyFunctionalRep`,
  `spectrumLowerBound_le_minEntropyCoupling`, `sup_pmfRenyiEntropyBits_le_spectrumLowerBound`,
  `exists_nondegenerate_spectrumConverse_strict`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Topology
open InformationTheory MeasureTheory Filter PaperLib.InformationTheory

universe u v

namespace Papers.arxiv_2305_05745

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Information Spectrum Converse -/

section InformationSpectrumConverse

private lemma pmfSpectrumStrict_map_le {Z X : Type*} (p : PMF Z) (f : Z → X)
    {t : ℝ} (ht : 0 ≤ t) :
    pmfSpectrumStrict (p.map f) t ≤ pmfSpectrumStrict p t := by
  classical
  rw [pmfSpectrumStrict_eq_tsum_lt ht, pmfSpectrumStrict_eq_tsum_lt ht]
  have h1 : (∑' x : X, if (p.map f x).toReal < (2 : ℝ) ^ (-t) then p.map f x else 0) =
      ∑' z : Z, if (p.map f (f z)).toReal < (2 : ℝ) ^ (-t) then p z else 0 := by
    calc
      (∑' x : X, if (p.map f x).toReal < (2 : ℝ) ^ (-t) then p.map f x else 0)
        = ∑' x : X, ∑' z : Z,
            if (p.map f x).toReal < (2 : ℝ) ^ (-t) ∧ x = f z then p z else 0 := by
          refine tsum_congr fun x ↦ ?_
          rw [PMF.map_apply]
          split_ifs with hx
          · refine tsum_congr fun z ↦ ?_
            simp [hx]
          · simp [hx]
      _ = ∑' z : Z, ∑' x : X,
            if (p.map f x).toReal < (2 : ℝ) ^ (-t) ∧ x = f z then p z else 0 :=
          tsum_comm
      _ = ∑' z : Z, if (p.map f (f z)).toReal < (2 : ℝ) ^ (-t) then p z else 0 := by
          refine tsum_congr fun z ↦ ?_
          refine (tsum_eq_single (f z) fun x hx ↦ ?_).trans (by simp)
          simp [hx]
  rw [h1]
  refine tsum_le_tsum fun z ↦ ?_
  have hpz : p z ≤ p.map f (f z) := by
    rw [PMF.map_apply]
    exact (le_tsum (fun z' ↦ if f z = f z' then p z' else 0) z).trans_eq' (by simp)
  have hreal : (p z).toReal ≤ (p.map f (f z)).toReal :=
    ENNReal.toReal_mono ((p.map f).apply_ne_top (f z)) hpz
  split_ifs with hq hp
  · exact le_rfl
  · exact absurd (hreal.trans_lt hq) hp
  · exact bot_le
  · exact le_rfl

private lemma pmfSpectrumNonStrict_map_le {Z X : Type*} (p : PMF Z) (f : Z → X)
    {t : ℝ} (ht : 0 ≤ t) :
    pmfSpectrumNonStrict (p.map f) t ≤ pmfSpectrumNonStrict p t := by
  classical
  rw [pmfSpectrumNonStrict_eq_tsum_le ht, pmfSpectrumNonStrict_eq_tsum_le ht]
  have h1 : (∑' x : X, if (p.map f x).toReal ≤ (2 : ℝ) ^ (-t) then p.map f x else 0) =
      ∑' z : Z, if (p.map f (f z)).toReal ≤ (2 : ℝ) ^ (-t) then p z else 0 := by
    calc
      (∑' x : X, if (p.map f x).toReal ≤ (2 : ℝ) ^ (-t) then p.map f x else 0)
        = ∑' x : X, ∑' z : Z,
            if (p.map f x).toReal ≤ (2 : ℝ) ^ (-t) ∧ x = f z then p z else 0 := by
          refine tsum_congr fun x ↦ ?_
          rw [PMF.map_apply]
          split_ifs with hx
          · refine tsum_congr fun z ↦ ?_
            simp [hx]
          · simp [hx]
      _ = ∑' z : Z, ∑' x : X,
            if (p.map f x).toReal ≤ (2 : ℝ) ^ (-t) ∧ x = f z then p z else 0 :=
          tsum_comm
      _ = ∑' z : Z, if (p.map f (f z)).toReal ≤ (2 : ℝ) ^ (-t) then p z else 0 := by
          refine tsum_congr fun z ↦ ?_
          refine (tsum_eq_single (f z) fun x hx ↦ ?_).trans (by simp)
          simp [hx]
  rw [h1]
  refine tsum_le_tsum fun z ↦ ?_
  have hpz : p z ≤ p.map f (f z) := by
    rw [PMF.map_apply]
    exact (le_tsum (fun z' ↦ if f z = f z' then p z' else 0) z).trans_eq' (by simp)
  have hreal : (p z).toReal ≤ (p.map f (f z)).toReal :=
    ENNReal.toReal_mono ((p.map f).apply_ne_top (f z)) hpz
  split_ifs with hq hp
  · exact le_rfl
  · exact absurd (hreal.trans hq) hp
  · exact bot_le
  · exact le_rfl

/-- Pointwise strict information spectrum converse for any functional representation `(pZ, g)` of
`P` and any `y` in the support of the second marginal `P.map Prod.snd`. -/
theorem spectrumConverse_strict_at {X Y Z : Type*} {P : PMF (X × Y)} {pZ : PMF Z}
    {g : Y → Z → X} (h : IsFunctionalRep P pZ g) {y : Y} (hy : P.map Prod.snd y ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    pmfSpectrumStrict (condPMF P y hy) t ≤ pmfSpectrumStrict pZ t := by
  rw [← isFunctionalRep_condPMF_eq h hy]
  exact pmfSpectrumStrict_map_le pZ (g y) ht

/-- Supremum strict information spectrum converse: for every functional representation `(pZ, g)` of
`P` and every `t ≥ 0`, `⨆ y, G_{P_{X|Y=y}}(t) ≤ G_{pZ}(t)`. -/
theorem spectrumConverse_strict {X Y Z : Type*} {P : PMF (X × Y)} {pZ : PMF Z}
    {g : Y → Z → X} (h : IsFunctionalRep P pZ g) {t : ℝ} (ht : 0 ≤ t) :
    (⨆ y : {y : Y // P.map Prod.snd y ≠ 0}, pmfSpectrumStrict (condPMF P y.1 y.2) t) ≤
      pmfSpectrumStrict pZ t :=
  iSup_le fun y ↦ spectrumConverse_strict_at h y.2 ht

/-- Full-support variant of `spectrumConverse_strict` when `P.map Prod.snd y ≠ 0` for all
`y : Y`. -/
theorem spectrumConverse_strict_of_support {X Y Z : Type*} {P : PMF (X × Y)} {pZ : PMF Z}
    {g : Y → Z → X} (h : IsFunctionalRep P pZ g) (hY : ∀ y : Y, P.map Prod.snd y ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (⨆ y : Y, pmfSpectrumStrict (condPMF P y (hY y)) t) ≤ pmfSpectrumStrict pZ t :=
  iSup_le fun y ↦ spectrumConverse_strict_at h (hY y) ht

/-- Pointwise non-strict information spectrum converse for any functional representation `(pZ, g)`
of `P` and any `y` in the support of `P.map Prod.snd`. -/
theorem spectrumConverse_nonStrict_at {X Y Z : Type*} {P : PMF (X × Y)} {pZ : PMF Z}
    {g : Y → Z → X} (h : IsFunctionalRep P pZ g) {y : Y} (hy : P.map Prod.snd y ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    pmfSpectrumNonStrict (condPMF P y hy) t ≤ pmfSpectrumNonStrict pZ t := by
  rw [← isFunctionalRep_condPMF_eq h hy]
  exact pmfSpectrumNonStrict_map_le pZ (g y) ht

/-- Supremum non-strict information spectrum converse: for every functional representation `(pZ, g)`
of `P` and every `t ≥ 0`, `⨆ y, F_{P_{X|Y=y}}(t) ≤ F_{pZ}(t)`. -/
theorem spectrumConverse_nonStrict {X Y Z : Type*} {P : PMF (X × Y)} {pZ : PMF Z}
    {g : Y → Z → X} (h : IsFunctionalRep P pZ g) {t : ℝ} (ht : 0 ≤ t) :
    (⨆ y : {y : Y // P.map Prod.snd y ≠ 0}, pmfSpectrumNonStrict (condPMF P y.1 y.2) t) ≤
      pmfSpectrumNonStrict pZ t :=
  iSup_le fun y ↦ spectrumConverse_nonStrict_at h y.2 ht

end InformationSpectrumConverse

/-! ### Supremum Information Spectra -/

section SupremumSpectrum

variable {X Y : Type*}

/-- Strict supremum information spectrum
$G(t) = \sup_{y : P_Y(y) \ne 0} \mathbb{P}[\imath_{X \mid Y}(X \mid Y) > t \mid Y = y]$. -/
def supSpectrumStrict (P : PMF (X × Y)) (t : ℝ) : ℝ≥0∞ :=
  ⨆ y : {y : Y // P.map Prod.snd y ≠ 0}, pmfSpectrumStrict (condPMF P y.1 y.2) t

/-- Definitional unfolding of `supSpectrumStrict`. -/
lemma supSpectrumStrict_def (P : PMF (X × Y)) (t : ℝ) :
    supSpectrumStrict P t =
      ⨆ y : {y : Y // P.map Prod.snd y ≠ 0}, pmfSpectrumStrict (condPMF P y.1 y.2) t := rfl

/-- Non-strict supremum information spectrum
$G'(t) = \sup_{y : P_Y(y) \ne 0} \mathbb{P}[\imath_{X \mid Y}(X \mid Y) \ge t \mid Y = y]$. -/
def supSpectrumNonStrict (P : PMF (X × Y)) (t : ℝ) : ℝ≥0∞ :=
  ⨆ y : {y : Y // P.map Prod.snd y ≠ 0}, pmfSpectrumNonStrict (condPMF P y.1 y.2) t

/-- Definitional unfolding of `supSpectrumNonStrict`. -/
lemma supSpectrumNonStrict_def (P : PMF (X × Y)) (t : ℝ) :
    supSpectrumNonStrict P t =
      ⨆ y : {y : Y // P.map Prod.snd y ≠ 0}, pmfSpectrumNonStrict (condPMF P y.1 y.2) t := rfl

/-- Real-valued strict supremum information spectrum `(supSpectrumStrict P t).toReal`. -/
def supSpectrumReal (P : PMF (X × Y)) (t : ℝ) : ℝ :=
  (supSpectrumStrict P t).toReal

/-- Definitional unfolding of `supSpectrumReal`. -/
lemma supSpectrumReal_def (P : PMF (X × Y)) (t : ℝ) :
    supSpectrumReal P t = (supSpectrumStrict P t).toReal := rfl

/-- Integrand $J_\alpha(t) = (\log 2)(1 - \alpha) G(t) 2^{(1 - \alpha)t}$ appearing in the
direct information-spectrum entropy lower bound $K_\alpha(P_{XY})$. -/
def spectrumIntegrandJ (α : ℝ) (P : PMF (X × Y)) (t : ℝ) : ℝ :=
  Real.log 2 * (1 - α) * supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t)

/-- Definitional unfolding of `spectrumIntegrandJ`. -/
lemma spectrumIntegrandJ_def (α : ℝ) (P : PMF (X × Y)) (t : ℝ) :
    spectrumIntegrandJ α P t =
      Real.log 2 * (1 - α) * supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t) := rfl

/-- Every strict supremum information spectrum value is at most $1$. -/
theorem supSpectrumStrict_le_one (P : PMF (X × Y)) (t : ℝ) :
    supSpectrumStrict P t ≤ 1 :=
  iSup_le fun y ↦ pmfSpectrumStrict_le_one (condPMF P y.1 y.2) t

/-- Every non-strict supremum information spectrum value is at most $1$. -/
theorem supSpectrumNonStrict_le_one (P : PMF (X × Y)) (t : ℝ) :
    supSpectrumNonStrict P t ≤ 1 :=
  iSup_le fun y ↦ pmfSpectrumNonStrict_le_one (condPMF P y.1 y.2) t

/-- `supSpectrumStrict P` is antitone on $\mathbb{R}$. -/
theorem supSpectrumStrict_antitone (P : PMF (X × Y)) :
    Antitone (supSpectrumStrict P) := fun _ _ ht ↦
  iSup_mono fun y ↦ pmfSpectrumStrict_antitone (condPMF P y.1 y.2) ht

/-- `supSpectrumNonStrict P` is antitone on $\mathbb{R}$. -/
theorem supSpectrumNonStrict_antitone (P : PMF (X × Y)) :
    Antitone (supSpectrumNonStrict P) := fun _ _ ht ↦
  iSup_mono fun y ↦ pmfSpectrumNonStrict_antitone (condPMF P y.1 y.2) ht

/-- Pointwise domination $G(t) \le G'(t)$ between strict and non-strict supremum spectra. -/
theorem supSpectrumStrict_le_nonStrict (P : PMF (X × Y)) (t : ℝ) :
    supSpectrumStrict P t ≤ supSpectrumNonStrict P t :=
  iSup_mono fun y ↦ pmfSpectrumStrict_le_nonStrict (condPMF P y.1 y.2) t

/-- For $0 \le t_1 < t_2$, $G'(t_2) \le G(t_1)$. -/
theorem supSpectrumNonStrict_le_strict_of_lt {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂)
    (P : PMF (X × Y)) : supSpectrumNonStrict P t₂ ≤ supSpectrumStrict P t₁ :=
  iSup_mono fun y ↦ pmfSpectrumNonStrict_le_strict_of_lt ht₁ ht (condPMF P y.1 y.2)

/-- Almost-everywhere agreement $G' = G$ on $(0, \infty)$ with respect to Lebesgue measure. -/
theorem supSpectrumNonStrict_ae_eq_strict (P : PMF (X × Y)) :
    supSpectrumNonStrict P =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] supSpectrumStrict P := by
  change ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
    supSpectrumNonStrict P t = supSpectrumStrict P t
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [(supSpectrumStrict_antitone P).countable_not_continuousAt.ae_notMem volume]
    with t ht_cont ht_pos
  rw [not_not] at ht_cont
  refine le_antisymm ?_ (supSpectrumStrict_le_nonStrict P t)
  exact ge_of_tendsto ht_cont.continuousWithinAt
    (mem_of_superset (Ioo_mem_nhdsLT ht_pos) fun s hs ↦
      supSpectrumNonStrict_le_strict_of_lt hs.1.le hs.2 P)

private lemma supSpectrumStrict_ne_top (P : PMF (X × Y)) (t : ℝ) :
    supSpectrumStrict P t ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (supSpectrumStrict_le_one P t)

private lemma ofReal_supSpectrumReal (P : PMF (X × Y)) (t : ℝ) :
    ENNReal.ofReal (supSpectrumReal P t) = supSpectrumStrict P t :=
  ENNReal.ofReal_toReal (supSpectrumStrict_ne_top P t)

private lemma supSpectrumReal_nonneg (P : PMF (X × Y)) (t : ℝ) :
    0 ≤ supSpectrumReal P t :=
  ENNReal.toReal_nonneg

private lemma supSpectrumReal_le_one (P : PMF (X × Y)) (t : ℝ) :
    supSpectrumReal P t ≤ 1 := by
  simpa [supSpectrumReal_def] using
    ENNReal.toReal_mono ENNReal.one_ne_top (supSpectrumStrict_le_one P t)

private lemma measurable_supSpectrumReal (P : PMF (X × Y)) :
    Measurable (supSpectrumReal P) :=
  ENNReal.measurable_toReal.comp (supSpectrumStrict_antitone P).measurable

private lemma measurable_spectrumIntegrandJ (α : ℝ) (P : PMF (X × Y)) :
    Measurable (spectrumIntegrandJ α P) :=
  (measurable_const.mul (measurable_supSpectrumReal P)).mul
    (Continuous.measurable (by fun_prop))

end SupremumSpectrum

/-! ### Direct Information-Spectrum Lower Bound -/

section SpectrumLowerBound

/-- Direct information-spectrum lower bound $K_\alpha(P_{XY}) \in [0, \infty]$ on the minimum
base-$2$ Rényi entropy of functional representations and couplings of `P : PMF (X × Y)`. -/
def spectrumLowerBound {X Y : Type*} (α : ℝ) (P : PMF (X × Y)) : ℝ≥0∞ :=
  have := Classical.propDecidable
    (MeasureTheory.IntegrableOn (spectrumIntegrandJ α P) (Set.Ioi (0 : ℝ)))
  if α = 1 then
    ∫⁻ t in Set.Ioi (0 : ℝ), supSpectrumStrict P t
  else if α < 1 then
    if MeasureTheory.IntegrableOn (spectrumIntegrandJ α P) (Set.Ioi (0 : ℝ)) then
      ENNReal.ofReal ((1 - α)⁻¹ *
        (Real.log (1 + ∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α P t) / Real.log 2))
    else
      ⊤
  else
    ENNReal.ofReal ((α - 1) * Real.log 2)⁻¹ *
      (-ENNReal.log
        (ENNReal.ofReal (1 + ∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α P t))).toENNReal

/-- Definitional unfolding of `spectrumLowerBound`. -/
lemma spectrumLowerBound_def {X Y : Type*} (α : ℝ) (P : PMF (X × Y)) :
    have := Classical.propDecidable
      (MeasureTheory.IntegrableOn (spectrumIntegrandJ α P) (Set.Ioi (0 : ℝ)))
    spectrumLowerBound α P =
      if α = 1 then
        ∫⁻ t in Set.Ioi (0 : ℝ), supSpectrumStrict P t
      else if α < 1 then
        if MeasureTheory.IntegrableOn (spectrumIntegrandJ α P) (Set.Ioi (0 : ℝ)) then
          ENNReal.ofReal ((1 - α)⁻¹ *
            (Real.log (1 + ∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α P t) / Real.log 2))
        else
          ⊤
      else
        ENNReal.ofReal ((α - 1) * Real.log 2)⁻¹ *
          (-ENNReal.log
            (ENNReal.ofReal (1 + ∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α P t))).toENNReal :=
  rfl

@[simp] lemma spectrumLowerBound_one {X Y : Type*} (P : PMF (X × Y)) :
    spectrumLowerBound 1 P = ∫⁻ t in Set.Ioi (0 : ℝ), supSpectrumStrict P t := by
  classical
  rw [spectrumLowerBound_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

@[simp] lemma spectrumLowerBound_lt_one {X Y : Type*} {α : ℝ} (hα : α < 1) (P : PMF (X × Y)) :
    have := Classical.propDecidable
      (MeasureTheory.IntegrableOn (spectrumIntegrandJ α P) (Set.Ioi (0 : ℝ)))
    spectrumLowerBound α P =
      if MeasureTheory.IntegrableOn (spectrumIntegrandJ α P) (Set.Ioi (0 : ℝ)) then
        ENNReal.ofReal ((1 - α)⁻¹ *
          (Real.log (1 + ∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α P t) / Real.log 2))
      else
        ⊤ := by
  rw [spectrumLowerBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne,
    ite_eq_left_iff.mpr fun h ↦ absurd hα h]

@[simp] lemma spectrumLowerBound_one_lt {X Y : Type*} {α : ℝ} (hα : 1 < α) (P : PMF (X × Y)) :
    spectrumLowerBound α P =
      ENNReal.ofReal ((α - 1) * Real.log 2)⁻¹ *
        (-ENNReal.log
          (ENNReal.ofReal (1 + ∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α P t))).toENNReal := by
  classical
  rw [spectrumLowerBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd hα (not_lt.mpr h.le)]

private lemma integrableOn_rpow_one_sub_mul_Ioi {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun t : ℝ ↦ (2 : ℝ) ^ ((1 - α) * t)) (Set.Ioi (0 : ℝ)) := by
  let c : ℝ := (α - 1) * Real.log 2
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hα) log_two_pos
  have heq : (fun t : ℝ ↦ (2 : ℝ) ^ ((1 - α) * t)) = fun t : ℝ ↦ Real.exp (-c * t) := by
    ext t
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    dsimp only [c]
    ring
  rw [heq]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) 0

private lemma integral_rpow_one_sub_mul_Ioi {α : ℝ} (hα : 1 < α) :
    ∫ t in Set.Ioi (0 : ℝ), (2 : ℝ) ^ ((1 - α) * t) = ((α - 1) * Real.log 2)⁻¹ := by
  let c : ℝ := (α - 1) * Real.log 2
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hα) log_two_pos
  have heq : (fun t : ℝ ↦ (2 : ℝ) ^ ((1 - α) * t)) = fun t : ℝ ↦ Real.exp (-c * t) := by
    ext t
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    dsimp only [c]
    ring
  rw [heq, integral_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) 0]
  simp [c]

private lemma integrableOn_supSpectrumReal_mul_rpow_Ioi {X Y : Type*} {α : ℝ} (hα : 1 < α)
    (P : PMF (X × Y)) :
    IntegrableOn (fun t : ℝ ↦ supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t)) (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_rpow_one_sub_mul_Ioi hα).mono' ?_ ?_
  · exact ((measurable_supSpectrumReal P).mul
      (Continuous.measurable (by fun_prop))).aestronglyMeasurable
  · refine ae_of_all _ fun t ↦ ?_
    have hrpow_pos : 0 < (2 : ℝ) ^ ((1 - α) * t) := Real.rpow_pos_of_pos (by norm_num) _
    have hnn : 0 ≤ supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t) :=
      mul_nonneg (supSpectrumReal_nonneg P t) hrpow_pos.le
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_left hrpow_pos.le (supSpectrumReal_le_one P t)

/-- Equivalence between `spectrumLowerBound α P` and the information-spectrum entropy functional
`spectrumEntropy (ENNReal.ofReal α) (supSpectrumStrict P)` for every $\alpha \in [0, \infty)$. -/
theorem spectrumLowerBound_eq_spectrumEntropy {X Y : Type*}
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) :
    spectrumLowerBound α P = spectrumEntropy (ENNReal.ofReal α) (supSpectrumStrict P) := by
  classical
  by_cases h1 : α = 1
  · subst h1
    rw [spectrumLowerBound_one, ENNReal.ofReal_one, spectrumEntropy_one]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hc_pos : 0 < (1 - α) * Real.log 2 := mul_pos (sub_pos.mpr hlt) log_two_pos
    have hof_lt : ENNReal.ofReal α < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hα).mpr hlt
    have hJ_nonneg : ∀ t : ℝ, 0 ≤ spectrumIntegrandJ α P t := fun t ↦ by
      rw [spectrumIntegrandJ_def,
        show Real.log 2 * (1 - α) * supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t) =
          ((1 - α) * Real.log 2) * (supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t)) by ring]
      exact mul_nonneg hc_pos.le
        (mul_nonneg (supSpectrumReal_nonneg P t) (Real.rpow_pos_of_pos (by norm_num) _).le)
    have hJ_ofReal : ∀ t : ℝ, ENNReal.ofReal (spectrumIntegrandJ α P t) =
        ENNReal.ofReal ((1 - α) * Real.log 2) *
          (supSpectrumStrict P t * ENNReal.ofReal ((2 : ℝ) ^ ((1 - α) * t))) := fun t ↦ by
      rw [spectrumIntegrandJ_def,
        show Real.log 2 * (1 - α) * supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t) =
          ((1 - α) * Real.log 2) * (supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t)) by ring,
        ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_mul (supSpectrumReal_nonneg P t),
        ofReal_supSpectrumReal]
    rw [spectrumLowerBound_lt_one hlt P, spectrumEntropy_lt_one hof_lt, ENNReal.toReal_ofReal hα]
    split_ifs with hint
    · have hI_nonneg : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α P t :=
        integral_nonneg hJ_nonneg
      have hlint : ∫⁻ t in Set.Ioi (0 : ℝ),
          supSpectrumStrict P t * ENNReal.ofReal ((2 : ℝ) ^ ((1 - α) * t)) =
          (ENNReal.ofReal ((1 - α) * Real.log 2))⁻¹ *
            ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α P t) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hJ_nonneg)]
        have hmul : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (spectrumIntegrandJ α P t) =
            ENNReal.ofReal ((1 - α) * Real.log 2) *
              ∫⁻ t in Set.Ioi (0 : ℝ),
                supSpectrumStrict P t * ENNReal.ofReal ((2 : ℝ) ^ ((1 - α) * t)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr hJ_ofReal
        rw [hmul, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
      rw [hlint, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne'
        ENNReal.ofReal_ne_top, one_mul, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one hI_nonneg]
      have h1I_pos : 0 < 1 + ∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α P t := by linarith
      rw [ENNReal.log_pos_real (ENNReal.ofReal_pos.mpr h1I_pos).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal h1I_pos.le, EReal.real_coe_toENNReal,
        ← ENNReal.ofReal_mul (inv_pos.mpr hc_pos).le]
      congr 1
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
    · have hlint_top :
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (spectrumIntegrandJ α P t) = ⊤ := by
        by_contra hne_top
        have hfin :
            HasFiniteIntegral (spectrumIntegrandJ α P) (volume.restrict (Set.Ioi (0 : ℝ))) := by
          rw [HasFiniteIntegral]
          have hcongr : (fun t ↦ ‖spectrumIntegrandJ α P t‖ₑ) =
              fun t ↦ ENNReal.ofReal (spectrumIntegrandJ α P t) := by
            ext t
            exact Real.eNorm_of_nonneg (hJ_nonneg t)
          rw [hcongr]
          exact lt_top_iff_ne_top.mpr hne_top
        exact hint ⟨(measurable_spectrumIntegrandJ α P).aestronglyMeasurable, hfin⟩
      have hmul_top : ENNReal.ofReal ((1 - α) * Real.log 2) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            supSpectrumStrict P t * ENNReal.ofReal ((2 : ℝ) ^ ((1 - α) * t)) = ⊤ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simpa only [← hJ_ofReal] using hlint_top
      rw [hmul_top, add_top, ENNReal.log_top, EReal.toENNReal_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc_pos)).ne']
  · have hα_pos : 0 < α := zero_lt_one.trans hgt
    have hc_pos : 0 < (α - 1) * Real.log 2 := mul_pos (sub_pos.mpr hgt) log_two_pos
    have hof_gt : 1 < ENNReal.ofReal α := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hgt
    rw [spectrumLowerBound_one_lt hgt P, spectrumEntropy_one_lt hof_gt ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hα_pos.le]
    let f : ℝ → ℝ := fun t ↦
      ((α - 1) * Real.log 2) * (supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t))
    have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) :=
      (integrableOn_supSpectrumReal_mul_rpow_Ioi hgt P).const_mul ((α - 1) * Real.log 2)
    have hf_nonneg : ∀ t : ℝ, 0 ≤ f t := fun t ↦
      mul_nonneg hc_pos.le
        (mul_nonneg (supSpectrumReal_nonneg P t) (Real.rpow_pos_of_pos (by norm_num) _).le)
    have hJ_neg : spectrumIntegrandJ α P = fun t ↦ -f t := by
      ext t
      dsimp only [spectrumIntegrandJ, f]
      ring
    have hsub_eq : 1 + ∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α P t =
        1 - ∫ t in Set.Ioi (0 : ℝ), f t := by
      rw [hJ_neg, integral_neg, sub_eq_add_neg]
    have hf_ofReal : ∀ t : ℝ, ENNReal.ofReal (f t) =
        ENNReal.ofReal ((α - 1) * Real.log 2) *
          (supSpectrumStrict P t * ENNReal.ofReal ((2 : ℝ) ^ ((1 - α) * t))) := fun t ↦ by
      dsimp only [f]
      rw [ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_mul (supSpectrumReal_nonneg P t),
        ofReal_supSpectrumReal]
    have hlint_eq : ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), f t) =
        ENNReal.ofReal ((α - 1) * Real.log 2) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            supSpectrumStrict P t * ENNReal.ofReal ((2 : ℝ) ^ ((1 - α) * t)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr hf_ofReal
    rw [hsub_eq, ENNReal.ofReal_sub 1 (integral_nonneg hf_nonneg), ENNReal.ofReal_one, hlint_eq]

/-- When `supSpectrumReal P` is integrable on `(0, ∞)`, `spectrumLowerBound 1 P` equals the
`ENNReal.ofReal` image of its Lebesgue integral. -/
theorem spectrumLowerBound_one_eq_ofReal {X Y : Type*} (P : PMF (X × Y))
    (hint : MeasureTheory.IntegrableOn (supSpectrumReal P) (Set.Ioi (0 : ℝ))) :
    spectrumLowerBound 1 P = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), supSpectrumReal P t) := by
  rw [spectrumLowerBound_one,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (supSpectrumReal_nonneg P))]
  exact lintegral_congr fun t ↦ (ofReal_supSpectrumReal P t).symm

/-- For $\alpha \ne 1$, when `spectrumIntegrandJ α P` is integrable on `(0, ∞)` and
$1 + \int_0^\infty J_\alpha(t)\,dt > 0$, `spectrumLowerBound α P` equals
`ENNReal.ofReal ((1 - α)⁻¹ * (Real.log (1 + ∫ t in Set.Ioi 0, spectrumIntegrandJ α P t) /
Real.log 2))`. -/
theorem spectrumLowerBound_ne_one_eq_ofReal {X Y : Type*} {α : ℝ} (h1 : α ≠ 1)
    (P : PMF (X × Y))
    (hint : MeasureTheory.IntegrableOn (spectrumIntegrandJ α P) (Set.Ioi (0 : ℝ)))
    (hpos : 0 < 1 + ∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α P t) :
    spectrumLowerBound α P =
      ENNReal.ofReal ((1 - α)⁻¹ *
        (Real.log (1 + ∫ t in Set.Ioi (0 : ℝ), spectrumIntegrandJ α P t) / Real.log 2)) := by
  classical
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · rw [spectrumLowerBound_lt_one hlt P, ite_eq_left_iff.mpr fun h ↦ absurd hint h]
  · rw [spectrumLowerBound_one_lt hgt P]
    have hc_pos : 0 < (α - 1) * Real.log 2 := mul_pos (sub_pos.mpr hgt) log_two_pos
    rw [ENNReal.log_pos_real (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpos.le, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_mul (inv_pos.mpr hc_pos).le]
    congr 1
    have h1sub : 1 - α = -(α - 1) := by ring
    have hlog2_ne : Real.log 2 ≠ 0 := log_two_pos.ne'
    have ha_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
    rw [h1sub]
    field_simp

/-- Complementary non-strict tail representation of `spectrumLowerBound α P` for orders
$\alpha > 1$:
$K_\alpha(P_{XY}) = \frac{1}{1 - \alpha} \log_2 \left( (\alpha - 1) (\log 2)
\int_0^\infty (1 - G'(t)) 2^{(1 - \alpha)t}\,dt \right)$. -/
theorem spectrumLowerBound_gt_one_eq_complement {X Y : Type*} {α : ℝ} (hα : 1 < α)
    (P : PMF (X × Y)) :
    spectrumLowerBound α P =
      ENNReal.ofReal ((α - 1) * Real.log 2)⁻¹ *
        (-ENNReal.log (ENNReal.ofReal ((α - 1) * Real.log 2 *
          ∫ t in Set.Ioi (0 : ℝ),
            (1 - (supSpectrumNonStrict P t).toReal) *
              (2 : ℝ) ^ ((1 - α) * t)))).toENNReal := by
  rw [spectrumLowerBound_one_lt hα P]
  congr 5
  let c : ℝ := (α - 1) * Real.log 2
  have hc_ne : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hα.ne') log_two_pos.ne'
  have hg_exp : IntegrableOn (fun t : ℝ ↦ (2 : ℝ) ^ ((1 - α) * t)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_rpow_one_sub_mul_Ioi hα
  have hg_spec : IntegrableOn (fun t : ℝ ↦ supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t))
      (Set.Ioi (0 : ℝ)) := integrableOn_supSpectrumReal_mul_rpow_Ioi hα P
  have hae : (fun t : ℝ ↦ (1 - (supSpectrumNonStrict P t).toReal) * (2 : ℝ) ^ ((1 - α) * t))
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ (2 : ℝ) ^ ((1 - α) * t) -
        supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t) := by
    filter_upwards [supSpectrumNonStrict_ae_eq_strict P] with t ht
    rw [ht, ← supSpectrumReal_def]
    ring
  have hint_sub : ∫ t in Set.Ioi (0 : ℝ),
      (1 - (supSpectrumNonStrict P t).toReal) * (2 : ℝ) ^ ((1 - α) * t) =
      (∫ t in Set.Ioi (0 : ℝ), (2 : ℝ) ^ ((1 - α) * t)) -
        ∫ t in Set.Ioi (0 : ℝ), supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t) := by
    rw [integral_congr_ae hae, integral_sub hg_exp hg_spec]
  have hJ_eq : spectrumIntegrandJ α P =
      fun t : ℝ ↦ (-c) * (supSpectrumReal P t * (2 : ℝ) ^ ((1 - α) * t)) := by
    ext t
    dsimp only [spectrumIntegrandJ, c]
    ring
  rw [hint_sub, mul_sub, integral_rpow_one_sub_mul_Ioi hα, mul_inv_cancel₀ hc_ne,
    hJ_eq, integral_const_mul]
  dsimp only [c]
  ring

/-- Direct information-spectrum lower bound on minimum entropy functional representations: for
every order $\alpha \in [0, \infty)$ and joint distribution `P : PMF (X × Y)`,
`spectrumLowerBound α P ≤ minEntropyFunctionalRep α P`. -/
theorem spectrumLowerBound_le_minEntropyFunctionalRep {X : Type u} {Y : Type v}
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) :
    spectrumLowerBound α P ≤ minEntropyFunctionalRep α P := by
  rw [le_minEntropyFunctionalRep_iff, spectrumLowerBound_eq_spectrumEntropy α hα P]
  intro Z pZ g hrep
  rw [← spectrumEntropy_pmfSpectrumStrict ENNReal.ofReal_ne_top pZ]
  exact spectrumEntropy_mono fun t ht ↦ spectrumConverse_strict hrep ht.le

/-- Direct information-spectrum lower bound on minimum entropy couplings: for every order
$\alpha \in [0, \infty)$ and joint distribution `P : PMF (X × Y)`,
`spectrumLowerBound α P` lower-bounds `minEntropyCoupling α` of its conditional distributions. -/
theorem spectrumLowerBound_le_minEntropyCoupling {X : Type u} {Y : Type v}
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) :
    spectrumLowerBound α P ≤
      minEntropyCoupling α (fun y : {y : Y // P.map Prod.snd y ≠ 0} ↦ condPMF P y.1 y.2) := by
  rw [← minEntropyFunctionalRep_eq_minEntropyCoupling α hα P]
  exact spectrumLowerBound_le_minEntropyFunctionalRep α hα P

/-- The direct spectrum lower bound `spectrumLowerBound α P` dominates the base-$2$ Rényi entropy
of every conditional distribution `condPMF P y.1 y.2`. -/
theorem sup_pmfRenyiEntropyBits_le_spectrumLowerBound {X Y : Type*}
    (α : ℝ) (hα : 0 ≤ α) (P : PMF (X × Y)) (y : {y : Y // P.map Prod.snd y ≠ 0}) :
    pmfRenyiEntropyBits (ENNReal.ofReal α) (condPMF P y.1 y.2) ≤ spectrumLowerBound α P := by
  rw [spectrumLowerBound_eq_spectrumEntropy α hα P,
    ← spectrumEntropy_pmfSpectrumStrict ENNReal.ofReal_ne_top (condPMF P y.1 y.2)]
  refine spectrumEntropy_mono fun t _ ↦ ?_
  exact le_iSup
    (fun y' : {y : Y // P.map Prod.snd y ≠ 0} ↦ pmfSpectrumStrict (condPMF P y'.1 y'.2) t) y

end SpectrumLowerBound

/-! ### Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Intended-domain non-vacuity witness: there exist a correlated joint distribution `P` on
`Bool × Bool` with full `Y`-marginal support and distinct conditional distributions, together with a
functional representation `(pZ, g)` on `Fin 3`, exhibiting strict slack
$0 < G(1) < G_{p_Z}(1) < 1$ in the spectrum converse and
$0 < K_1(P_{XY}) \le H_1^\star(P_{XY}) < \infty$. -/
theorem exists_nondegenerate_spectrumConverse_strict :
    ∃ (P : PMF (Bool × Bool)) (pZ : PMF (Fin 3)) (g : Bool → Fin 3 → Bool)
      (hY : ∀ y : Bool, P.map Prod.snd y ≠ 0),
      condPMF P true (hY true) ≠ condPMF P false (hY false) ∧
        IsFunctionalRep P pZ g ∧
        0 < supSpectrumStrict P 1 ∧
        supSpectrumStrict P 1 < pmfSpectrumStrict pZ 1 ∧
        pmfSpectrumStrict pZ 1 < 1 ∧
        0 < spectrumLowerBound 1 P ∧
        spectrumLowerBound 1 P ≤ minEntropyFunctionalRep 1 P ∧
        minEntropyFunctionalRep 1 P < ∞ := by
  let w : Bool × Bool → ℝ≥0∞
    | (true, true) => ENNReal.ofReal (3 / 8)
    | (false, true) => ENNReal.ofReal (1 / 8)
    | (true, false) => ENNReal.ofReal (1 / 4)
    | (false, false) => ENNReal.ofReal (1 / 4)
  have hw_sum : ∑ xy : Bool × Bool, w xy = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    dsimp only [w]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let P : PMF (Bool × Bool) := PMF.ofFintype w hw_sum
  have hP_snd : ∀ y : Bool, P.map Prod.snd y = ENNReal.ofReal (1 / 2) := by
    intro y
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    cases y <;> dsimp only [P, w] <;>
      simp only [PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        add_zero, zero_add] <;>
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num
  have hY : ∀ y : Bool, P.map Prod.snd y ≠ 0 := fun y ↦ by
    rw [hP_snd y]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hcond_true_true : condPMF P true (hY true) true = ENNReal.ofReal (3 / 4) := by
    rw [condPMF_apply, hP_snd true, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    dsimp only [P, w]
    simp only [PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hcond_true_false : condPMF P true (hY true) false = ENNReal.ofReal (1 / 4) := by
    rw [condPMF_apply, hP_snd true, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    dsimp only [P, w]
    simp only [PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hcond_false_val : ∀ x : Bool, condPMF P false (hY false) x = ENNReal.ofReal (1 / 2) := by
    intro x
    rw [condPMF_apply, hP_snd false, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    cases x <;> dsimp only [P, w] <;> simp only [PMF.ofFintype_apply] <;>
      rw [← ENNReal.ofReal_mul (by norm_num)] <;> norm_num
  have hcond_ne : condPMF P true (hY true) ≠ condPMF P false (hY false) := by
    intro heq
    have h0 := DFunLike.congr_fun heq true
    rw [hcond_true_true, hcond_false_val true, ENNReal.ofReal_eq_ofReal_iff (by norm_num)
      (by norm_num)] at h0
    norm_num at h0
  let wZ : Fin 3 → ℝ≥0∞
    | 0 => ENNReal.ofReal (1 / 2)
    | 1 => ENNReal.ofReal (1 / 4)
    | 2 => ENNReal.ofReal (1 / 4)
  have hwZ_sum : ∑ z : Fin 3, wZ z = 1 := by
    rw [Fin.sum_univ_three]
    dsimp only [wZ]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let pZ : PMF (Fin 3) := PMF.ofFintype wZ hwZ_sum
  let g : Bool → Fin 3 → Bool
    | true, 0 => true
    | true, 1 => true
    | true, 2 => false
    | false, 0 => true
    | false, 1 => false
    | false, 2 => false
  have hrep : IsFunctionalRep P pZ g := by
    rw [isFunctionalRep_iff_pointwise]
    intro x y
    rw [← mul_condPMF_apply P y (hY y) x]
    congr 1
    rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    cases y <;> cases x <;> dsimp only [pZ, wZ, g] <;>
      simp only [PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        add_zero, zero_add]
    · rw [hcond_false_val false, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · rw [hcond_false_val true]
    · rw [hcond_true_false]
    · rw [hcond_true_true, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  have hrpow1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
  have hspec_true : pmfSpectrumStrict (condPMF P true (hY true)) 1 = ENNReal.ofReal (1 / 4) := by
    rw [pmfSpectrumStrict_eq_tsum_lt zero_le_one, tsum_fintype, Fintype.sum_bool,
      hcond_true_true, hcond_true_false, hrpow1,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    split_ifs <;> norm_num at *
  have hspec_false : pmfSpectrumStrict (condPMF P false (hY false)) 1 = 0 := by
    rw [pmfSpectrumStrict_eq_tsum_lt zero_le_one, tsum_fintype, Fintype.sum_bool,
      hcond_false_val true, hcond_false_val false, hrpow1, ENNReal.toReal_ofReal (by norm_num)]
    split_ifs <;> norm_num at *
  have hsup_spec : supSpectrumStrict P 1 = ENNReal.ofReal (1 / 4) := by
    rw [supSpectrumStrict_def]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨y, _⟩ ↦ ?_
      cases y
      · exact hspec_false.trans_le bot_le
      · exact hspec_true.le
    · exact le_iSup_of_le ⟨true, hY true⟩ hspec_true.ge
  have hpZ0 : (pZ 0).toReal = 1 / 2 := by simp [pZ, wZ]
  have hpZ1 : (pZ 1).toReal = 1 / 4 := by simp [pZ, wZ]
  have hpZ2 : (pZ 2).toReal = 1 / 4 := by simp [pZ, wZ]
  have hpZ_spec : pmfSpectrumStrict pZ 1 = ENNReal.ofReal (1 / 2) := by
    rw [pmfSpectrumStrict_eq_tsum_lt zero_le_one, tsum_fintype, Fin.sum_univ_three,
      hpZ0, hpZ1, hpZ2, hrpow1]
    split_ifs <;> norm_num at *
    dsimp only [pZ, wZ]
    simp only [PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsup_pos : 0 < supSpectrumStrict P 1 := by
    rw [hsup_spec]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hsup_lt_pZ : supSpectrumStrict P 1 < pmfSpectrumStrict pZ 1 := by
    rw [hsup_spec, hpZ_spec, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  have hpZ_lt_one : pmfSpectrumStrict pZ 1 < 1 := by
    rw [hpZ_spec, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    norm_num
  have hK1_pos : 0 < spectrumLowerBound 1 P := by
    rw [spectrumLowerBound_one]
    have hle_Ioo : ENNReal.ofReal (1 / 4) ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, supSpectrumStrict P t := by
      have hconst : ENNReal.ofReal (1 / 4) =
          ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / 4) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
      rw [hconst]
      refine setLIntegral_mono_ae (supSpectrumStrict_antitone P).measurable.aemeasurable
        (ae_of_all _ fun t ht ↦ ?_)
      rw [← hsup_spec]
      exact supSpectrumStrict_antitone P ht.2.le
    have hIoo_le_Ioi : ∫⁻ t in Set.Ioo (0 : ℝ) 1, supSpectrumStrict P t ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), supSpectrumStrict P t :=
      lintegral_mono_set Set.Ioo_subset_Ioi_self
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le (hle_Ioo.trans hIoo_le_Ioi)
  have hK1_le : spectrumLowerBound 1 P ≤ minEntropyFunctionalRep 1 P :=
    spectrumLowerBound_le_minEntropyFunctionalRep 1 zero_le_one P
  have hmin_lt_top : minEntropyFunctionalRep 1 P < ∞ := by
    have h1 : minEntropyFunctionalRep 1 P ≤ pmfRenyiEntropyBits (ENNReal.ofReal 1) pZ :=
      minEntropyFunctionalRep_le_of_isFunctionalRep 1 hrep
    have h2 : pmfRenyiEntropyBits (ENNReal.ofReal 1) pZ ≤
        ENNReal.ofReal (Real.log (Fintype.card (Fin 3)) / Real.log 2) :=
      pmfRenyiEntropyBits_le_log2_card (ENNReal.ofReal 1) pZ
    exact (h1.trans h2).trans_lt ENNReal.ofReal_lt_top
  exact ⟨P, pZ, g, hY, hcond_ne, hrep, hsup_pos, hsup_lt_pZ, hpZ_lt_one,
    hK1_pos, hK1_le, hmin_lt_top⟩

end NonVacuityWitness

end Papers.arxiv_2305_05745

end
