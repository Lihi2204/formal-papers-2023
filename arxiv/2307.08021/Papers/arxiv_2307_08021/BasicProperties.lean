module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, "Local weighted topological
   pressure", arXiv:2307.08021, https://arxiv.org/abs/2307.08021, DOI:
   https://doi.org/10.1063/5.0195440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08021.Defs

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Basic Properties of Weighted and Local Weighted Topological Pressure

Basic monotonicity, scale-limit, horizon-limit, emptiness, finiteness, and constant potential-shift
properties of weighted and local weighted topological pressure under standard Lean axioms, following
Section 2 of Fangzhou Cai, *Local weighted topological pressure*, `arXiv:2307.08021`
(J. Math. Phys. 2024).

## Main declarations

- Monotonicity in subsets, antitonicity in radii, empty-set identities, horizon/scale limits,
  supremum/infimum critical-exponent characterizations, finiteness under finite open covers, and
  constant potential shift laws (`weightedPressure_add_const`, `avgWeightedPressure_add_const`,
  `localWeightedPressure_add_const`, `avgLocalWeightedPressure_add_const`) for weighted and local
  weighted topological pressure.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08021`):
- Lines 164–255 (Section 2, basic properties following Definitions 2.2 and 2.4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08021

open Dynamics Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Private `EReal` and Horizon-Limit Helpers -/

private lemma sInf_coe_zero_mono {M₁ M₂ : ℝ → ℝ≥0∞} (hle : ∀ s : ℝ, M₁ s ≤ M₂ s) :
    sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M₁ s = 0} ≤
      sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M₂ s = 0} := by
  refine le_sInf ?_
  rintro _ ⟨s, rfl, hs⟩
  exact sInf_le ⟨s, rfl, nonpos_iff_eq_zero.mp (hs ▸ hle s)⟩

private lemma sInf_coe_zero_eq_bot {M : ℝ → ℝ≥0∞} (h0 : ∀ s : ℝ, M s = 0) :
    sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M s = 0} = ⊥ := by
  refine le_antisymm ?_ bot_le
  have hall : ∀ s : ℝ, sInf {x : EReal | ∃ t : ℝ, x = (t : EReal) ∧ M t = 0} ≤ (s : EReal) :=
    fun s ↦ sInf_le ⟨s, rfl, h0 s⟩
  generalize hu : sInf {x : EReal | ∃ t : ℝ, x = (t : EReal) ∧ M t = 0} = u at hall
  induction u using EReal.rec with
  | bot => exact le_rfl
  | coe r =>
    have hr := EReal.coe_le_coe_iff.mp (hall (r - 1))
    linarith
  | top =>
    exact absurd (hall 0) (not_le_of_gt (lt_top_iff_ne_top.mpr (EReal.coe_ne_top 0)))

private lemma tendsto_atTop_iSup_succ {F : ℕ → ℝ≥0∞} (hmono : Monotone F) :
    Tendsto F atTop (𝓝 (⨆ N : ℕ, F (N + 1))) := by
  have heq : (⨆ N : ℕ, F N) = ⨆ N : ℕ, F (N + 1) :=
    le_antisymm
      (iSup_le fun N ↦ (hmono (Nat.le_add_right N 1)).trans
        (le_iSup (fun M : ℕ ↦ F (M + 1)) N))
      (iSup_le fun N ↦ le_iSup_of_le (N + 1) le_rfl)
  exact heq ▸ tendsto_atTop_iSup hmono

private lemma tendsto_nhdsGT_zero_of_anti {F : ℝ → EReal}
    (hanti : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → F ε₂ ≤ F ε₁) :
    Tendsto F (𝓝[>] 0) (𝓝 (⨆ (ε : ℝ) (_ : 0 < ε), F ε)) := by
  set L : EReal := ⨆ (ε : ℝ) (_ : 0 < ε), F ε
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlt : a < ⨆ (ε : ℝ) (_ : 0 < ε), F ε := ha
    obtain ⟨ε₀, hε₀, haε₀⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ a < F ε₀ := by
      by_contra hall
      push Not at hall
      exact not_le_of_gt hlt (iSup₂_le hall)
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact haε₀.trans_le (hanti hε.1 hε.2.le)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ F r) ε hε).trans_lt hb

/-! ### Horizon Monotonicity and Limits -/

lemma avgWeightedPressurePremeasure_mono_horizon {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (ε : ℝ) (f : X 0 → ℝ) :
    avgWeightedPressurePremeasure T τ a Z s N₁ ε f ≤
      avgWeightedPressurePremeasure T τ a Z s N₂ ε f := by
  rw [avgWeightedPressurePremeasure_def, avgWeightedPressurePremeasure_def]
  exact avgWeightedPressureFnPremeasure_mono_horizon T τ a _ s hN ε f

/-- Monotone horizon limit $\lim_{N \to \infty} W_{N,\varepsilon}^{\mathbf{a},s}(Z, f) =
W_\varepsilon^{\mathbf{a},s}(Z, f)$. -/
theorem tendsto_avgWeightedPressurePremeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) (ε : ℝ)
    (f : X 0 → ℝ) :
    Tendsto (fun N : ℕ ↦ avgWeightedPressurePremeasure T τ a Z s N ε f)
      atTop (𝓝 (avgWeightedPressureMeasure T τ a Z s ε f)) := by
  rw [avgWeightedPressureMeasure_def]
  exact tendsto_atTop_iSup_succ fun _ _ h ↦
    avgWeightedPressurePremeasure_mono_horizon T τ a Z s h ε f

/-- Monotone horizon limit
$\lim_{N \to \infty} \Lambda_{N,\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f) =
\Lambda_{\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f)$. -/
theorem tendsto_localWeightedPressurePremeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (s : ℝ) (f : X 0 → ℝ) :
    Tendsto (fun N : ℕ ↦ localWeightedPressurePremeasure T₀ τ a 𝒰 Z s N f)
      atTop (𝓝 (localWeightedPressureMeasure T₀ τ a 𝒰 Z s f)) := by
  rw [localWeightedPressureMeasure_def]
  exact tendsto_atTop_iSup_succ fun _ _ h ↦
    localWeightedPressurePremeasure_mono_horizon T₀ τ a 𝒰 Z s h f

lemma avgLocalWeightedPressurePremeasure_mono_horizon {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (s : ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (f : X 0 → ℝ) :
    avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z s N₁ f ≤
      avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z s N₂ f := by
  rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressurePremeasure_def]
  exact avgLocalWeightedPressureFnPremeasure_mono_horizon T₀ τ a 𝒰 _ s hN f

/-- Monotone horizon limit
$\lim_{N \to \infty} W_{N,\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f) =
W_{\{\mathcal{U}_i\}}^{\mathbf{a},s}(Z, f)$. -/
theorem tendsto_avgLocalWeightedPressurePremeasure {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (s : ℝ) (f : X 0 → ℝ) :
    Tendsto (fun N : ℕ ↦ avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z s N f)
      atTop (𝓝 (avgLocalWeightedPressureMeasure T₀ τ a 𝒰 Z s f)) := by
  rw [avgLocalWeightedPressureMeasure_def]
  exact tendsto_atTop_iSup_succ fun _ _ h ↦
    avgLocalWeightedPressurePremeasure_mono_horizon T₀ τ a 𝒰 Z s h f

/-! ### Subset Monotonicity -/

lemma weightedPressurePremeasure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂)
    (s : ℝ) (N : ℕ) (ε : ℝ) (f : X 0 → ℝ) :
    weightedPressurePremeasure T τ a Z₁ s N ε f ≤
      weightedPressurePremeasure T τ a Z₂ s N ε f := by
  rw [weightedPressurePremeasure_def, weightedPressurePremeasure_def]
  exact iInf_mono fun c ↦ iInf_mono' fun hc ↦ by
    rw [isBowenSubcover_iff] at hc
    exact ⟨isBowenSubcover_iff.mpr ⟨hc.1, hZ.trans hc.2⟩, le_rfl⟩

lemma weightedPressureMeasure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂)
    (s : ℝ) (ε : ℝ) (f : X 0 → ℝ) :
    weightedPressureMeasure T τ a Z₁ s ε f ≤ weightedPressureMeasure T τ a Z₂ s ε f := by
  rw [weightedPressureMeasure_def, weightedPressureMeasure_def]
  exact iSup_mono fun N ↦ weightedPressurePremeasure_mono_subset T τ a hZ s (N + 1) ε f

theorem weightedScalePressure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂)
    (ε : ℝ) (f : X 0 → ℝ) :
    weightedScalePressure T τ a Z₁ ε f ≤ weightedScalePressure T τ a Z₂ ε f := by
  rw [weightedScalePressure_def, weightedScalePressure_def]
  exact sInf_coe_zero_mono fun s ↦ weightedPressureMeasure_mono_subset T τ a hZ s ε f

theorem weightedPressure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂)
    (f : X 0 → ℝ) :
    weightedPressure T τ a Z₁ f ≤ weightedPressure T τ a Z₂ f := by
  rw [weightedPressure_def, weightedPressure_def]
  exact iSup₂_mono fun ε _ ↦ weightedScalePressure_mono_subset T τ a hZ ε f

lemma avgWeightedPressureFnPremeasure_mono_fn {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) {g₁ g₂ : X 0 → ℝ} (hg : ∀ x, g₁ x ≤ g₂ x)
    (s : ℝ) (N : ℕ) (ε : ℝ) (f : X 0 → ℝ) :
    avgWeightedPressureFnPremeasure T τ a g₁ s N ε f ≤
      avgWeightedPressureFnPremeasure T τ a g₂ s N ε f := by
  rw [avgWeightedPressureFnPremeasure_def, avgWeightedPressureFnPremeasure_def]
  exact iInf_mono fun c ↦ iInf_mono' fun hc ↦ by
    rw [isWeightedBowenCover_iff] at hc
    exact ⟨isWeightedBowenCover_iff.mpr
      ⟨hc.1, fun x ↦ (ENNReal.ofReal_le_ofReal (hg x)).trans (hc.2 x)⟩, le_rfl⟩

lemma avgWeightedPressurePremeasure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂)
    (s : ℝ) (N : ℕ) (ε : ℝ) (f : X 0 → ℝ) :
    avgWeightedPressurePremeasure T τ a Z₁ s N ε f ≤
      avgWeightedPressurePremeasure T τ a Z₂ s N ε f := by
  rw [avgWeightedPressurePremeasure_def, avgWeightedPressurePremeasure_def]
  exact avgWeightedPressureFnPremeasure_mono_fn T τ a
    (fun x ↦ Set.indicator_le_indicator_of_subset hZ (fun _ ↦ zero_le_one) x) s N ε f

lemma avgWeightedPressureMeasure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂)
    (s : ℝ) (ε : ℝ) (f : X 0 → ℝ) :
    avgWeightedPressureMeasure T τ a Z₁ s ε f ≤ avgWeightedPressureMeasure T τ a Z₂ s ε f := by
  rw [avgWeightedPressureMeasure_def, avgWeightedPressureMeasure_def]
  exact iSup_mono fun N ↦ avgWeightedPressurePremeasure_mono_subset T τ a hZ s (N + 1) ε f

theorem avgWeightedScalePressure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂)
    (ε : ℝ) (f : X 0 → ℝ) :
    avgWeightedScalePressure T τ a Z₁ ε f ≤ avgWeightedScalePressure T τ a Z₂ ε f := by
  rw [avgWeightedScalePressure_def, avgWeightedScalePressure_def]
  exact sInf_coe_zero_mono fun s ↦ avgWeightedPressureMeasure_mono_subset T τ a hZ s ε f

theorem avgWeightedPressure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂)
    (f : X 0 → ℝ) :
    avgWeightedPressure T τ a Z₁ f ≤ avgWeightedPressure T τ a Z₂ f := by
  rw [avgWeightedPressure_def, avgWeightedPressure_def]
  exact iSup₂_mono fun ε _ ↦ avgWeightedScalePressure_mono_subset T τ a hZ ε f

lemma localWeightedPressurePremeasure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂) (s : ℝ) (N : ℕ)
    (f : X 0 → ℝ) :
    localWeightedPressurePremeasure T₀ τ a 𝒰 Z₁ s N f ≤
      localWeightedPressurePremeasure T₀ τ a 𝒰 Z₂ s N f := by
  rw [localWeightedPressurePremeasure_def, localWeightedPressurePremeasure_def]
  exact iInf_mono fun c ↦ iInf_mono' fun hc ↦ by
    rw [isLocalCoverSubcover_iff] at hc
    exact ⟨isLocalCoverSubcover_iff.mpr ⟨hc.1, hZ.trans hc.2⟩, le_rfl⟩

lemma localWeightedPressureMeasure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂) (s : ℝ) (f : X 0 → ℝ) :
    localWeightedPressureMeasure T₀ τ a 𝒰 Z₁ s f ≤
      localWeightedPressureMeasure T₀ τ a 𝒰 Z₂ s f := by
  rw [localWeightedPressureMeasure_def, localWeightedPressureMeasure_def]
  exact iSup_mono fun N ↦ localWeightedPressurePremeasure_mono_subset T₀ τ a 𝒰 hZ s (N + 1) f

theorem localWeightedPressure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂) (f : X 0 → ℝ) :
    localWeightedPressure T₀ τ a 𝒰 Z₁ f ≤ localWeightedPressure T₀ τ a 𝒰 Z₂ f := by
  rw [localWeightedPressure_def, localWeightedPressure_def]
  exact sInf_coe_zero_mono fun s ↦ localWeightedPressureMeasure_mono_subset T₀ τ a 𝒰 hZ s f

lemma avgLocalWeightedPressureFnPremeasure_mono_fn {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) {g₁ g₂ : X 0 → ℝ} (hg : ∀ x, g₁ x ≤ g₂ x)
    (s : ℝ) (N : ℕ) (f : X 0 → ℝ) :
    avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 g₁ s N f ≤
      avgLocalWeightedPressureFnPremeasure T₀ τ a 𝒰 g₂ s N f := by
  rw [avgLocalWeightedPressureFnPremeasure_def, avgLocalWeightedPressureFnPremeasure_def]
  exact iInf_mono fun c ↦ iInf_mono' fun hc ↦ by
    rw [isWeightedLocalCover_iff] at hc
    exact ⟨isWeightedLocalCover_iff.mpr
      ⟨hc.1, fun x ↦ (ENNReal.ofReal_le_ofReal (hg x)).trans (hc.2 x)⟩, le_rfl⟩

lemma avgLocalWeightedPressurePremeasure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂) (s : ℝ) (N : ℕ)
    (f : X 0 → ℝ) :
    avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z₁ s N f ≤
      avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z₂ s N f := by
  rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressurePremeasure_def]
  exact avgLocalWeightedPressureFnPremeasure_mono_fn T₀ τ a 𝒰
    (fun x ↦ Set.indicator_le_indicator_of_subset hZ (fun _ ↦ zero_le_one) x) s N f

lemma avgLocalWeightedPressureMeasure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂) (s : ℝ) (f : X 0 → ℝ) :
    avgLocalWeightedPressureMeasure T₀ τ a 𝒰 Z₁ s f ≤
      avgLocalWeightedPressureMeasure T₀ τ a 𝒰 Z₂ s f := by
  rw [avgLocalWeightedPressureMeasure_def, avgLocalWeightedPressureMeasure_def]
  exact iSup_mono fun N ↦ avgLocalWeightedPressurePremeasure_mono_subset T₀ τ a 𝒰 hZ s (N + 1) f

theorem avgLocalWeightedPressure_mono_subset {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) {Z₁ Z₂ : Set (X 0)} (hZ : Z₁ ⊆ Z₂) (f : X 0 → ℝ) :
    avgLocalWeightedPressure T₀ τ a 𝒰 Z₁ f ≤ avgLocalWeightedPressure T₀ τ a 𝒰 Z₂ f := by
  rw [avgLocalWeightedPressure_def, avgLocalWeightedPressure_def]
  exact sInf_coe_zero_mono fun s ↦ avgLocalWeightedPressureMeasure_mono_subset T₀ τ a 𝒰 hZ s f

/-! ### Empty-Set Evaluations -/

@[simp]
lemma weightedPressurePremeasure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (s : ℝ) (N : ℕ) (ε : ℝ) (f : X 0 → ℝ) :
    weightedPressurePremeasure T τ a ∅ s N ε f = 0 := by
  rw [weightedPressurePremeasure_def]
  refine nonpos_iff_eq_zero.mp (iInf₂_le_of_le (fun _ ↦ none) ?_ (by simp))
  exact isBowenSubcover_iff.mpr ⟨fun _ _ _ h ↦ (by cases h), Set.empty_subset _⟩

@[simp]
lemma weightedPressureMeasure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (s : ℝ) (ε : ℝ) (f : X 0 → ℝ) :
    weightedPressureMeasure T τ a ∅ s ε f = 0 := by
  simp [weightedPressureMeasure_def]

@[simp]
theorem weightedScalePressure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (ε : ℝ) (f : X 0 → ℝ) :
    weightedScalePressure T τ a ∅ ε f = ⊥ := by
  rw [weightedScalePressure_def]
  exact sInf_coe_zero_eq_bot fun s ↦ weightedPressureMeasure_empty T τ a s ε f

@[simp]
theorem weightedPressure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (f : X 0 → ℝ) :
    weightedPressure T τ a ∅ f = ⊥ := by
  simp [weightedPressure_def]

@[simp]
lemma avgWeightedPressurePremeasure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (s : ℝ) (N : ℕ) (ε : ℝ) (f : X 0 → ℝ) :
    avgWeightedPressurePremeasure T τ a ∅ s N ε f = 0 := by
  rw [avgWeightedPressurePremeasure_def, avgWeightedPressureFnPremeasure_def]
  refine nonpos_iff_eq_zero.mp (iInf₂_le_of_le (fun _ ↦ none) ?_ (by simp))
  exact isWeightedBowenCover_iff.mpr ⟨fun _ _ _ _ h ↦ (by cases h), fun _ ↦ by simp⟩

@[simp]
lemma avgWeightedPressureMeasure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (s : ℝ) (ε : ℝ) (f : X 0 → ℝ) :
    avgWeightedPressureMeasure T τ a ∅ s ε f = 0 := by
  simp [avgWeightedPressureMeasure_def]

@[simp]
theorem avgWeightedScalePressure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (ε : ℝ) (f : X 0 → ℝ) :
    avgWeightedScalePressure T τ a ∅ ε f = ⊥ := by
  rw [avgWeightedScalePressure_def]
  exact sInf_coe_zero_eq_bot fun s ↦ avgWeightedPressureMeasure_empty T τ a s ε f

@[simp]
theorem avgWeightedPressure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (f : X 0 → ℝ) :
    avgWeightedPressure T τ a ∅ f = ⊥ := by
  simp [avgWeightedPressure_def]

@[simp]
lemma localWeightedPressurePremeasure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (s : ℝ) (N : ℕ) (f : X 0 → ℝ) :
    localWeightedPressurePremeasure T₀ τ a 𝒰 ∅ s N f = 0 := by
  rw [localWeightedPressurePremeasure_def]
  refine nonpos_iff_eq_zero.mp (iInf₂_le_of_le (fun _ ↦ none) ?_ (by simp))
  exact isLocalCoverSubcover_iff.mpr ⟨fun _ _ _ h ↦ (by cases h), Set.empty_subset _⟩

@[simp]
lemma localWeightedPressureMeasure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (s : ℝ) (f : X 0 → ℝ) :
    localWeightedPressureMeasure T₀ τ a 𝒰 ∅ s f = 0 := by
  simp [localWeightedPressureMeasure_def]

@[simp]
theorem localWeightedPressure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (f : X 0 → ℝ) :
    localWeightedPressure T₀ τ a 𝒰 ∅ f = ⊥ := by
  rw [localWeightedPressure_def]
  exact sInf_coe_zero_eq_bot fun s ↦ localWeightedPressureMeasure_empty T₀ τ a 𝒰 s f

@[simp]
lemma avgLocalWeightedPressurePremeasure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (s : ℝ) (N : ℕ) (f : X 0 → ℝ) :
    avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 ∅ s N f = 0 := by
  rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressureFnPremeasure_def]
  refine nonpos_iff_eq_zero.mp (iInf₂_le_of_le (fun _ ↦ none) ?_ (by simp))
  exact isWeightedLocalCover_iff.mpr ⟨fun _ _ _ _ h ↦ (by cases h), fun _ ↦ by simp⟩

@[simp]
lemma avgLocalWeightedPressureMeasure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (s : ℝ) (f : X 0 → ℝ) :
    avgLocalWeightedPressureMeasure T₀ τ a 𝒰 ∅ s f = 0 := by
  simp [avgLocalWeightedPressureMeasure_def]

@[simp]
theorem avgLocalWeightedPressure_empty {m : ℕ} {X : Fin (m + 1) → Type*}
    [MeasurableSpace (X 0)] (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ)
    (𝒰 : ∀ i, Set (Set (X i))) (f : X 0 → ℝ) :
    avgLocalWeightedPressure T₀ τ a 𝒰 ∅ f = ⊥ := by
  rw [avgLocalWeightedPressure_def]
  exact sInf_coe_zero_eq_bot fun s ↦ avgLocalWeightedPressureMeasure_empty T₀ τ a 𝒰 s f

/-! ### Radius Antitonicity and Scale Limits as $\varepsilon \to 0^+$ -/

lemma weightedPressurePremeasure_anti_radius {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) (N : ℕ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (f : X 0 → ℝ) :
    weightedPressurePremeasure T τ a Z s N ε₂ f ≤
      weightedPressurePremeasure T τ a Z s N ε₁ f := by
  rw [weightedPressurePremeasure_def, weightedPressurePremeasure_def]
  refine iInf_mono fun c ↦ iInf_mono' fun hc ↦ ?_
  rw [isBowenSubcover_iff] at hc
  refine ⟨isBowenSubcover_iff.mpr ⟨fun j n A h ↦ ?_, hc.2⟩, le_rfl⟩
  obtain ⟨hn, hne, hm, x, hx⟩ := hc.1 j n A h
  exact ⟨hn, hne, hm, x, hx.trans (weightedBowenBall_mono_radius T τ a n x hε)⟩

lemma weightedPressureMeasure_anti_radius {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (f : X 0 → ℝ) :
    weightedPressureMeasure T τ a Z s ε₂ f ≤ weightedPressureMeasure T τ a Z s ε₁ f := by
  rw [weightedPressureMeasure_def, weightedPressureMeasure_def]
  exact iSup_mono fun N ↦ weightedPressurePremeasure_anti_radius T τ a Z s (N + 1) hε f

theorem weightedScalePressure_anti_radius {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0))
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (f : X 0 → ℝ) :
    weightedScalePressure T τ a Z ε₂ f ≤ weightedScalePressure T τ a Z ε₁ f := by
  rw [weightedScalePressure_def, weightedScalePressure_def]
  exact sInf_coe_zero_mono fun s ↦ weightedPressureMeasure_anti_radius T τ a Z s hε f

/-- Right-hand scale limit $\lim_{\varepsilon \to 0^+} P^{\mathbf{a}}(T_1, Z, \varepsilon, f) =
P^{\mathbf{a}}(T_1, Z, f)$. -/
theorem tendsto_weightedScalePressure_nhdsGT_zero {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (f : X 0 → ℝ) :
    Tendsto (fun ε : ℝ ↦ weightedScalePressure T τ a Z ε f)
      (𝓝[>] 0) (𝓝 (weightedPressure T τ a Z f)) := by
  rw [weightedPressure_def]
  exact tendsto_nhdsGT_zero_of_anti fun _ _ _ h ↦ weightedScalePressure_anti_radius T τ a Z h f

lemma avgWeightedPressureFnPremeasure_anti_radius {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (g : X 0 → ℝ) (s : ℝ) (N : ℕ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (f : X 0 → ℝ) :
    avgWeightedPressureFnPremeasure T τ a g s N ε₂ f ≤
      avgWeightedPressureFnPremeasure T τ a g s N ε₁ f := by
  rw [avgWeightedPressureFnPremeasure_def, avgWeightedPressureFnPremeasure_def]
  refine iInf_mono fun c ↦ iInf_mono' fun hc ↦ ?_
  rw [isWeightedBowenCover_iff] at hc
  refine ⟨isWeightedBowenCover_iff.mpr ⟨fun j n A w h ↦ ?_, hc.2⟩, le_rfl⟩
  obtain ⟨hn, hw, hne, hm, x, hx⟩ := hc.1 j n A w h
  exact ⟨hn, hw, hne, hm, x, hx.trans (weightedBowenBall_mono_radius T τ a n x hε)⟩

lemma avgWeightedPressurePremeasure_anti_radius {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ) (N : ℕ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (f : X 0 → ℝ) :
    avgWeightedPressurePremeasure T τ a Z s N ε₂ f ≤
      avgWeightedPressurePremeasure T τ a Z s N ε₁ f := by
  rw [avgWeightedPressurePremeasure_def, avgWeightedPressurePremeasure_def]
  exact avgWeightedPressureFnPremeasure_anti_radius T τ a _ s N hε f

lemma avgWeightedPressureMeasure_anti_radius {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (s : ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (f : X 0 → ℝ) :
    avgWeightedPressureMeasure T τ a Z s ε₂ f ≤ avgWeightedPressureMeasure T τ a Z s ε₁ f := by
  rw [avgWeightedPressureMeasure_def, avgWeightedPressureMeasure_def]
  exact iSup_mono fun N ↦ avgWeightedPressurePremeasure_anti_radius T τ a Z s (N + 1) hε f

theorem avgWeightedScalePressure_anti_radius {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0))
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (f : X 0 → ℝ) :
    avgWeightedScalePressure T τ a Z ε₂ f ≤ avgWeightedScalePressure T τ a Z ε₁ f := by
  rw [avgWeightedScalePressure_def, avgWeightedScalePressure_def]
  exact sInf_coe_zero_mono fun s ↦ avgWeightedPressureMeasure_anti_radius T τ a Z s hε f

/-- Right-hand scale limit $\lim_{\varepsilon \to 0^+} P_W^{\mathbf{a}}(T_1, Z, \varepsilon, f) =
P_W^{\mathbf{a}}(T_1, Z, f)$. -/
theorem tendsto_avgWeightedScalePressure_nhdsGT_zero {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MeasurableSpace (X 0)] (T : ∀ i, X i → X i)
    (τ : ∀ i, X 0 → X i) (a : Fin (m + 1) → ℝ) (Z : Set (X 0)) (f : X 0 → ℝ) :
    Tendsto (fun ε : ℝ ↦ avgWeightedScalePressure T τ a Z ε f)
      (𝓝[>] 0) (𝓝 (avgWeightedPressure T τ a Z f)) := by
  rw [avgWeightedPressure_def]
  exact tendsto_nhdsGT_zero_of_anti fun _ _ _ h ↦ avgWeightedScalePressure_anti_radius T τ a Z h f

/-! ### Constant Potential Shifts -/

private lemma bddAbove_birkhoffSum_image_of_compact {X₀ : Type*} [TopologicalSpace X₀]
    [CompactSpace X₀] (T₀ : X₀ → X₀) (f : C(X₀, ℝ)) (k : ℕ) (A : Set X₀) :
    BddAbove ((birkhoffSum T₀ f k) '' A) := by
  by_cases hne : (Set.univ : Set X₀).Nonempty
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn hne f.continuous.continuousOn
    refine ⟨(k : ℝ) * f x₀, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    simpa [nsmul_eq_mul] using birkhoffSum_le_nsmul_of_forall_le
      (T := T₀) (φ := f) (B := f x₀) (n := k) (x := x) fun j _ ↦ hx₀ (mem_univ _)
  · have hA : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x _ ↦ hne ⟨x, mem_univ x⟩
    simp [hA]

private lemma weightedTermCost_add_const_bounds {X₀ : Type*} [TopologicalSpace X₀]
    [CompactSpace X₀] (T₀ : X₀ → X₀) {a₀ : ℝ} (ha₀ : 0 < a₀) (s c : ℝ) (f : C(X₀, ℝ))
    (n : ℕ) {A : Set X₀} (hA : A.Nonempty) :
    ENNReal.ofReal (Real.exp (-|c| / a₀)) * weightedTermCost T₀ a₀ (s - c) f n A ≤
      weightedTermCost T₀ a₀ s (fun x ↦ f x + c) n A ∧
    weightedTermCost T₀ a₀ s (fun x ↦ f x + c) n A ≤
      ENNReal.ofReal (Real.exp (|c| / a₀)) * weightedTermCost T₀ a₀ (s - c) f n A := by
  set k : ℕ := ⌈a₀ * (n : ℝ)⌉₊
  have hbirk_add : ∀ x : X₀,
      birkhoffSum T₀ (fun y ↦ f y + c) k x = birkhoffSum T₀ f k x + (k : ℝ) * c := fun x ↦ by
    have h1 : birkhoffSum T₀ (fun y ↦ f y + c) k x =
        birkhoffSum T₀ f k x + birkhoffSum T₀ (fun _ ↦ c) k x :=
      birkhoffSum_add_apply T₀ (fun y ↦ f y) (fun _ ↦ c) k x
    rw [h1, birkhoffSum_const_apply, nsmul_eq_mul]
  have hsum_eq : (birkhoffSum T₀ (fun x ↦ f x + c) k) '' A =
      (fun y : ℝ ↦ y + (k : ℝ) * c) '' ((birkhoffSum T₀ f k) '' A) := by
    ext r
    simp only [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨birkhoffSum T₀ f k x, ⟨x, hx, rfl⟩, (hbirk_add x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, hbirk_add x⟩
  have hbdd : BddAbove ((birkhoffSum T₀ f k) '' A) :=
    bddAbove_birkhoffSum_image_of_compact T₀ f k A
  have hsSup : sSup ((birkhoffSum T₀ (fun x ↦ f x + c) k) '' A) =
      sSup ((birkhoffSum T₀ f k) '' A) + (k : ℝ) * c := by
    rw [hsum_eq]
    have hne : ((birkhoffSum T₀ f k) '' A).Nonempty := hA.image _
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact add_le_add_left (le_csSup hbdd hy) _
    · rw [← le_sub_iff_add_le]
      refine csSup_le hne fun y hy ↦ le_sub_iff_add_le.mpr ?_
      refine le_csSup ?_ (mem_image_of_mem _ hy)
      obtain ⟨M, hM⟩ := hbdd
      exact ⟨M + (k : ℝ) * c, by rintro _ ⟨z, hz, rfl⟩; exact add_le_add_left (hM hz) _⟩
  have hk_lo : a₀ * (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_hi : (k : ℝ) ≤ a₀ * (n : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg ha₀.le (Nat.cast_nonneg n))).le
  have hdiff_nonneg : 0 ≤ (1 / a₀) * (k : ℝ) - (n : ℝ) := by
    have := div_le_div_of_nonneg_right hk_lo ha₀.le
    rw [mul_div_cancel_left₀ _ ha₀.ne'] at this
    simpa [one_div, div_eq_inv_mul] using sub_nonneg.mpr this
  have hdiff_le : (1 / a₀) * (k : ℝ) - (n : ℝ) ≤ 1 / a₀ := by
    have := div_le_div_of_nonneg_right hk_hi ha₀.le
    rw [add_div, mul_div_cancel_left₀ _ ha₀.ne'] at this
    simpa [one_div, div_eq_inv_mul] using sub_le_iff_le_add'.mpr this
  have hc_lo : -(|c| / a₀) ≤ ((1 / a₀) * (k : ℝ) - (n : ℝ)) * c := by
    have h1 : -|c| ≤ c := neg_abs_le c
    have h2 : -(|c| * ((1 / a₀) * (k : ℝ) - (n : ℝ))) ≤ ((1 / a₀) * (k : ℝ) - (n : ℝ)) * c := by
      nlinarith
    have h3 : |c| * ((1 / a₀) * (k : ℝ) - (n : ℝ)) ≤ |c| * (1 / a₀) :=
      mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg c)
    have h4 : |c| * (1 / a₀) = |c| / a₀ := by ring
    linarith
  have hc_hi : ((1 / a₀) * (k : ℝ) - (n : ℝ)) * c ≤ |c| / a₀ := by
    have h1 : c ≤ |c| := le_abs_self c
    have h2 : ((1 / a₀) * (k : ℝ) - (n : ℝ)) * c ≤ ((1 / a₀) * (k : ℝ) - (n : ℝ)) * |c| :=
      mul_le_mul_of_nonneg_left h1 hdiff_nonneg
    have h3 : ((1 / a₀) * (k : ℝ) - (n : ℝ)) * |c| ≤ (1 / a₀) * |c| :=
      mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg c)
    have h4 : (1 / a₀) * |c| = |c| / a₀ := by ring
    linarith
  simp only [weightedTermCost_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (Real.exp (-s * (n : ℝ) + (1 / a₀) *
      sSup ((birkhoffSum T₀ (fun x ↦ f x + c) k) '' A))) ∧ _
  rw [hsSup]
  constructor
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : -|c| / a₀ = -(|c| / a₀) := neg_div a₀ |c|
    linarith
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    linarith

private lemma sInf_coe_zero_shift {M₁ M₂ : ℝ → ℝ≥0∞} (c : ℝ)
    (hiff : ∀ s : ℝ, M₁ s = 0 ↔ M₂ (s - c) = 0) :
    sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M₁ s = 0} =
      sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M₂ s = 0} + (c : EReal) := by
  have hcancel : ∀ z : EReal, z + (c : EReal) + ((-c : ℝ) : EReal) = z := fun z ↦ by
    induction z using EReal.rec with
    | bot => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    | top => simp
  have hcancel' : ∀ z : EReal, z + ((-c : ℝ) : EReal) + (c : EReal) = z := fun z ↦ by
    induction z using EReal.rec with
    | bot => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    | top => simp
  let e : EReal ≃o EReal :=
    { toFun := fun x ↦ x + (c : EReal)
      invFun := fun x ↦ x + ((-c : ℝ) : EReal)
      left_inv := hcancel
      right_inv := hcancel'
      map_rel_iff' := fun {x y} ↦
        ⟨fun h ↦ by
          have h' : x + (c : EReal) + ((-c : ℝ) : EReal) ≤ y + (c : EReal) + ((-c : ℝ) : EReal) :=
            add_le_add_left h ((-c : ℝ) : EReal)
          rwa [hcancel, hcancel] at h',
         fun h ↦ add_le_add_left h (c : EReal)⟩ }
  have himg : {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M₁ s = 0} =
      e '' {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M₂ s = 0} := by
    ext x
    constructor
    · rintro ⟨s, rfl, hs⟩
      refine ⟨((s - c : ℝ) : EReal), ⟨s - c, rfl, (hiff s).mp hs⟩, ?_⟩
      change ((s - c : ℝ) : EReal) + (c : EReal) = (s : EReal)
      rw [← EReal.coe_add]; congr 1; ring
    · rintro ⟨_, ⟨t, rfl, ht⟩, rfl⟩
      refine ⟨t + c, ?_, (hiff (t + c)).mpr (by simpa using ht)⟩
      exact EReal.coe_add t c
  rw [himg, sInf_image, ← e.map_iInf₂]
  have heq : ⨅ a ∈ {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M₂ s = 0}, a =
      sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M₂ s = 0} := (sInf_eq_iInf).symm
  rw [heq]
  rfl

private lemma zero_iff_of_pos_mul_le {a b k : ℝ≥0∞} (hk : k ≠ 0)
    (h₁ : k * a ≤ b) (h₂ : k * b ≤ a) : b = 0 ↔ a = 0 := by
  constructor
  · intro hb
    have h0 : k * a = 0 := nonpos_iff_eq_zero.mp (hb ▸ h₁)
    exact (mul_eq_zero.mp h0).resolve_left hk
  · intro ha
    have h0 : k * b = 0 := nonpos_iff_eq_zero.mp (ha ▸ h₂)
    exact (mul_eq_zero.mp h0).resolve_left hk

/-- Adding a constant `c` to the potential shifts local weighted topological pressure by `c`. -/
theorem localWeightedPressure_add_const {m : ℕ} {X : Fin (m + 1) → Type*}
    [TopologicalSpace (X 0)] [CompactSpace (X 0)] [MeasurableSpace (X 0)]
    (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (f : C(X 0, ℝ)) (c : ℝ) :
    localWeightedPressure T₀ τ a 𝒰 Z (fun x ↦ f x + c) =
      localWeightedPressure T₀ τ a 𝒰 Z f + (c : EReal) := by
  have ha₀ : 0 < a 0 := (isValidWeights_iff.mp ha).1
  rw [localWeightedPressure_def, localWeightedPressure_def]
  refine sInf_coe_zero_shift c fun s ↦ ?_
  set k : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-|c| / a 0))
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have h1 : ∀ N : ℕ, k * localWeightedPressurePremeasure T₀ τ a 𝒰 Z (s - c) N f ≤
      localWeightedPressurePremeasure T₀ τ a 𝒰 Z s N (fun x ↦ f x + c) := fun N ↦ by
    rw [localWeightedPressurePremeasure_def, localWeightedPressurePremeasure_def]
    refine le_iInf₂ fun d hd ↦ (mul_le_mul_right (iInf₂_le_of_le d hd le_rfl) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    cases hj : d j with
    | none => simp
    | some p =>
      exact (weightedTermCost_add_const_bounds T₀ ha₀ s c f p.1
        ((isLocalCoverSubcover_iff.mp hd).1 j p.1 p.2 hj).2.1).1
  have h2 : ∀ N : ℕ, k * localWeightedPressurePremeasure T₀ τ a 𝒰 Z s N (fun x ↦ f x + c) ≤
      localWeightedPressurePremeasure T₀ τ a 𝒰 Z (s - c) N f := fun N ↦ by
    let fc : C(X 0, ℝ) := ⟨fun x ↦ f x + c, f.continuous.add continuous_const⟩
    have hfc : (fun x ↦ fc x + (-c)) = fun x ↦ f x := by ext x; simp [fc]
    have hs : (s - c) - (-c) = s := by ring
    have hle := fun (n : ℕ) (A : Set (X 0)) (hA : A.Nonempty) ↦
      (weightedTermCost_add_const_bounds T₀ ha₀ (s - c) (-c) fc n hA).1
    rw [localWeightedPressurePremeasure_def, localWeightedPressurePremeasure_def]
    refine le_iInf₂ fun d hd ↦ (mul_le_mul_right (iInf₂_le_of_le d hd le_rfl) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    cases hj : d j with
    | none => simp
    | some p =>
      have hterm := hle p.1 p.2 ((isLocalCoverSubcover_iff.mp hd).1 j p.1 p.2 hj).2.1
      simpa [k, fc, hfc, hs, abs_neg] using hterm
  rw [localWeightedPressureMeasure_def, localWeightedPressureMeasure_def]
  refine zero_iff_of_pos_mul_le hk ?_ ?_
  · rw [ENNReal.mul_iSup]
    exact iSup_mono fun N ↦ h1 (N + 1)
  · rw [ENNReal.mul_iSup]
    exact iSup_mono fun N ↦ h2 (N + 1)

/-- Adding a constant `c` to the potential shifts average local weighted topological pressure by
`c`. -/
theorem avgLocalWeightedPressure_add_const {m : ℕ} {X : Fin (m + 1) → Type*}
    [TopologicalSpace (X 0)] [CompactSpace (X 0)] [MeasurableSpace (X 0)]
    (T₀ : X 0 → X 0) (τ : ∀ i, X 0 → X i) {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) (Z : Set (X 0)) (f : C(X 0, ℝ)) (c : ℝ) :
    avgLocalWeightedPressure T₀ τ a 𝒰 Z (fun x ↦ f x + c) =
      avgLocalWeightedPressure T₀ τ a 𝒰 Z f + (c : EReal) := by
  have ha₀ : 0 < a 0 := (isValidWeights_iff.mp ha).1
  rw [avgLocalWeightedPressure_def, avgLocalWeightedPressure_def]
  refine sInf_coe_zero_shift c fun s ↦ ?_
  set k : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-|c| / a 0))
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have h1 : ∀ N : ℕ, k * avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z (s - c) N f ≤
      avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z s N (fun x ↦ f x + c) := fun N ↦ by
    rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressurePremeasure_def,
      avgLocalWeightedPressureFnPremeasure_def, avgLocalWeightedPressureFnPremeasure_def]
    refine le_iInf₂ fun d hd ↦ (mul_le_mul_right (iInf₂_le_of_le d hd le_rfl) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    cases hj : d j with
    | none => simp
    | some p =>
      simp only [Option.elim]
      calc k * (ENNReal.ofReal p.2.2 * weightedTermCost T₀ (a 0) (s - c) f p.1 p.2.1)
          = ENNReal.ofReal p.2.2 * (k * weightedTermCost T₀ (a 0) (s - c) f p.1 p.2.1) := by ac_rfl
        _ ≤ ENNReal.ofReal p.2.2 * weightedTermCost T₀ (a 0) s (fun x ↦ f x + c) p.1 p.2.1 :=
            mul_le_mul_right (weightedTermCost_add_const_bounds T₀ ha₀ s c f p.1
              ((isWeightedLocalCover_iff.mp hd).1 j p.1 p.2.1 p.2.2 hj).2.2.1).1 _
  have h2 : ∀ N : ℕ, k * avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z s N (fun x ↦ f x + c) ≤
      avgLocalWeightedPressurePremeasure T₀ τ a 𝒰 Z (s - c) N f := fun N ↦ by
    let fc : C(X 0, ℝ) := ⟨fun x ↦ f x + c, f.continuous.add continuous_const⟩
    have hfc : (fun x ↦ fc x + (-c)) = fun x ↦ f x := by ext x; simp [fc]
    have hs : (s - c) - (-c) = s := by ring
    rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressurePremeasure_def,
      avgLocalWeightedPressureFnPremeasure_def, avgLocalWeightedPressureFnPremeasure_def]
    refine le_iInf₂ fun d hd ↦ (mul_le_mul_right (iInf₂_le_of_le d hd le_rfl) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    cases hj : d j with
    | none => simp
    | some p =>
      simp only [Option.elim]
      have hterm := (weightedTermCost_add_const_bounds T₀ ha₀ (s - c) (-c) fc p.1
        ((isWeightedLocalCover_iff.mp hd).1 j p.1 p.2.1 p.2.2 hj).2.2.1).1
      have hterm' : k * weightedTermCost T₀ (a 0) s (fun x ↦ f x + c) p.1 p.2.1 ≤
          weightedTermCost T₀ (a 0) (s - c) f p.1 p.2.1 := by
        simpa [k, fc, hfc, hs, abs_neg] using hterm
      calc k * (ENNReal.ofReal p.2.2 *
              weightedTermCost T₀ (a 0) s (fun x ↦ f x + c) p.1 p.2.1)
          = ENNReal.ofReal p.2.2 *
              (k * weightedTermCost T₀ (a 0) s (fun x ↦ f x + c) p.1 p.2.1) := by ac_rfl
        _ ≤ ENNReal.ofReal p.2.2 * weightedTermCost T₀ (a 0) (s - c) f p.1 p.2.1 :=
            mul_le_mul_right hterm' _
  rw [avgLocalWeightedPressureMeasure_def, avgLocalWeightedPressureMeasure_def]
  refine zero_iff_of_pos_mul_le hk ?_ ?_
  · rw [ENNReal.mul_iSup]
    exact iSup_mono fun N ↦ h1 (N + 1)
  · rw [ENNReal.mul_iSup]
    exact iSup_mono fun N ↦ h2 (N + 1)

end Papers.arxiv_2307_08021
