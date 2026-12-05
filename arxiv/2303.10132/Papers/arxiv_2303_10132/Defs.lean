module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javad Nazarian Sarkooh, Azam Ehsani,
Zeynal Pashaei, and Roghayeh Abdi, "Variational principle for neutralized Bowen topological
entropy on subsets of non-autonomous dynamical systems", arXiv:2303.10132 (v1),
https://arxiv.org/abs/2303.10132. Original paper copyright (c) 2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.TopologicalEntropy.BowenDimension
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import PaperLib.Data.EReal.ENNReal

/-!
# Definitions and Preliminary Structures for Neutralized Entropies of Non-Autonomous Systems

This module formalizes the foundational dynamical, metric, Carathéodory-dimension, and
measure-theoretic entropy definitions for non-autonomous discrete-time dynamical systems
`f : ℕ → X → X` on pseudometric spaces:

1. **Non-autonomous time evolution and forward invariance**: `nonautonIter` (`f_i^n`) and
   `IsNonautonForwardInvariant`, with cocycle, continuity, and autonomous identities.
2. **Non-autonomous Bowen metrics, Bowen balls, and neutralized Bowen balls**:
   `nonautonBowenDist`, `nonautonBowenBall`, `neutralizedBowenBallAt`,
   and `neutralizedBowenBall` (radius `exp (-n * ε)`), with pseudometric laws, openness
   under continuous maps, scale antitonicity, and doubling-radius inclusion.
3. **Neutralized and classical non-autonomous Bowen topological entropies**:
   `neutralizedBowenPremeasure`, `neutralizedBowenMeasure`,
   `neutralizedBowenScaleEntropy`, `neutralizedBowenEntropy`, and classical
   `nonautonBowenPremeasure`, `nonautonBowenMeasure`,
   `nonautonBowenScaleEntropy`, and `nonautonBowenEntropy`.
4. **Neutralized weighted Bowen topological entropy**: `neutralizedWeightedPremeasureFun`
   (indexed over `Set (ℕ × X × ℕ × ℝ)` to preserve full family multiplicity within universe `u`),
   `neutralizedWeightedPremeasure`, `neutralizedWeightedMeasure`,
   `neutralizedWeightedScaleEntropy`, and `neutralizedWeightedEntropy`.
5. **Lower neutralized Brin–Katok local entropy**: `lowerNeutralizedBrinKatokPointwise`,
   `lowerNeutralizedBrinKatokScaleEntropy`, and
   `lowerNeutralizedBrinKatokEntropy`, with openness of `{x | t < μ (B_n(x, r))}`, lower
   semicontinuity, and Borel measurability of the pointwise local entropy.
6. **Neutralized Katok entropy**: `neutralizedKatokPremeasure`,
   `neutralizedKatokMeasure`, `neutralizedKatokDeltaEntropy`,
   `neutralizedKatokScaleEntropy`, and `neutralizedKatokEntropy`.

## Main declarations

- `nonautonIter`, `IsNonautonForwardInvariant`: non-autonomous iteration and
  forward invariance.
- `nonautonBowenDist`, `nonautonBowenBall`, `neutralizedBowenBallAt`,
  `neutralizedBowenBall`: non-autonomous Bowen pseudometrics, open Bowen balls, and
  neutralized open Bowen balls.
- `neutralizedBowenPremeasure`, `neutralizedBowenMeasure`,
  `neutralizedBowenScaleEntropy`, `neutralizedBowenEntropy`,
  `nonautonBowenPremeasure`, `nonautonBowenMeasure`,
  `nonautonBowenScaleEntropy`, `nonautonBowenEntropy`: neutralized and classical
  non-autonomous Bowen Carathéodory dimension entropies.
- `neutralizedWeightedPremeasureFun`, `neutralizedWeightedPremeasure`,
  `neutralizedWeightedMeasure`, `neutralizedWeightedScaleEntropy`,
  `neutralizedWeightedEntropy`: neutralized weighted Bowen Carathéodory dimension entropy.
- `lowerNeutralizedBrinKatokPointwise`,
  `lowerNeutralizedBrinKatokScaleEntropy`,
  `lowerNeutralizedBrinKatokEntropy`: lower neutralized Brin–Katok local entropy, with
  `isOpen_setOf_lt_measure_nonautonBowenBall`,
  `isOpen_setOf_lt_measure_neutralizedBowenBall`,
  `lowerSemicontinuous_measure_neutralizedBowenBall`,
  `measurable_measure_neutralizedBowenBall`, and
  `measurable_lowerNeutralizedBrinKatokPointwise`.
- `neutralizedKatokPremeasure`, `neutralizedKatokMeasure`,
  `neutralizedKatokDeltaEntropy`, `neutralizedKatokScaleEntropy`,
  `neutralizedKatokEntropy`: neutralized Katok Carathéodory entropy.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.10132v1`,
`\label{section2}` and `\label{section3}`):

- Section 2 preamble (`main.tex` lines 134–144): `nonautonIter` (0-indexed representation
  of $f_i^n = f_{i+n-1} \circ \cdots \circ f_i$ with initial time $0$ corresponding to $i = 1$) and
  `IsNonautonForwardInvariant`.
- Subsection 2.1 (`main.tex` lines 150–195, Definition 2.1, Remark 2.2):
  `nonautonBowenDist`, `nonautonBowenBall`, `neutralizedBowenBallAt`,
  `neutralizedBowenBall`, `neutralizedBowenPremeasure`,
  `neutralizedBowenMeasure`, `neutralizedBowenScaleEntropy`,
  `neutralizedBowenEntropy`, `neutralizedBowenScaleEntropy_ereal_eq_iSup_eq_top`,
  `neutralizedBowenScaleEntropy_ereal_eq_iInf_eq_zero`, and
  `nonautonBowenEntropy`.
- Subsection 2.2 (`main.tex` lines 217–245, Definition 2.4):
  `neutralizedWeightedPremeasureFun`, `neutralizedWeightedPremeasure`,
  `neutralizedWeightedMeasure`, `neutralizedWeightedScaleEntropy`,
  `neutralizedWeightedEntropy`,
  `neutralizedWeightedScaleEntropy_ereal_eq_iSup_eq_top`, and
  `neutralizedWeightedScaleEntropy_ereal_eq_iInf_eq_zero`.
- Subsection 2.3 (`main.tex` lines 249–266, Remark 2.5):
  `lowerNeutralizedBrinKatokPointwise`, `lowerNeutralizedBrinKatokScaleEntropy`,
  `lowerNeutralizedBrinKatokEntropy`,
  `isOpen_setOf_lt_measure_neutralizedBowenBall`,
  `measurable_measure_neutralizedBowenBall`, and
  `measurable_lowerNeutralizedBrinKatokPointwise`.
- Subsection 2.4 (`main.tex` lines 268–290): `neutralizedKatokPremeasure`,
  `neutralizedKatokMeasure`, `neutralizedKatokDeltaEntropy`,
  `neutralizedKatokScaleEntropy`, `neutralizedKatokEntropy`,
  `neutralizedKatokDeltaEntropy_ereal_eq_iSup_eq_top`,
  `neutralizedKatokDeltaEntropy_ereal_eq_iInf_eq_zero`, and
  `tendsto_neutralizedKatokDeltaEntropy`.
- Section 3, Remark 3.4 (`main.tex` lines 386–392):
  `lowerNeutralizedBrinKatokEntropy_eq_biInf` and
  `neutralizedKatokEntropy_eq_biInf`.

## Formalization Notes

- In Remark 2.5 (`main.tex` line 264), the text writes that
  $\underline{h}_\mu^{NBK}(f_{1,\infty}, \varepsilon, x)$ is "integrable" because it is measurable;
  as a nonnegative `[0, ∞]`-valued Borel-measurable function its extended Lebesgue integral `∫⁻`
  is well-defined in `ℝ≥0∞` (possibly equal to `⊤` rather than finite $L^1$-integrable).
-/

@[expose] public section

namespace Papers.arxiv_2303_10132
open Dynamics Set Filter Topology ENNReal MeasureTheory
open scoped NNReal ENNReal

section PrivateHelpers

private noncomputable def carathExpWeight (α : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-α * (n : ℝ)))
private lemma carathExpWeight_ne_zero (α : ℝ) (n : ℕ) : carathExpWeight α n ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
private lemma carathExpWeight_anti_exp {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (n : ℕ) :
    carathExpWeight α₂ n ≤ carathExpWeight α₁ n :=
  ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right (neg_le_neg hα) n.cast_nonneg
private lemma carathExpWeight_le_factor_mul {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {n m : ℕ} (hnm : n ≤ m) :
    carathExpWeight α₂ m ≤
      ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) * carathExpWeight α₁ m := by
  simp only [carathExpWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hsub : 0 ≤ α₂ - α₁ := sub_nonneg.mpr hα
  have hcast : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
  nlinarith
private lemma tendsto_carathExpWeight_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-δ * (n : ℝ)))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp <| Real.tendsto_exp_atBot.comp <|
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_natCast_atTop_atTop
private lemma carathThreshold_mono {g₁ g₂ : ℝ≥0 → ℝ≥0∞} (h : ∀ α : ℝ≥0, g₁ α ≤ g₂ α) :
    (⨅ (α : ℝ≥0) (_ : g₁ α = 0), (α : ℝ≥0∞)) ≤ ⨅ (α : ℝ≥0) (_ : g₂ α = 0), (α : ℝ≥0∞) :=
  iInf_mono fun α ↦ iInf_mono' fun hα ↦ ⟨nonpos_iff_eq_zero.mp ((h α).trans_eq hα), le_rfl⟩
private lemma carathMeasure_eq_zero_of_lt_top {P : ℕ → ℝ → ℝ≥0∞}
    (hmono : ∀ α, Monotone fun n ↦ P n α)
    (hscale : ∀ (n : ℕ) {α₁ α₂ : ℝ}, α₁ ≤ α₂ →
      P n α₂ ≤ ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) * P n α₁)
    {α₁ α₂ : ℝ} (hα : α₁ < α₂) (hfin : (⨆ n : ℕ, P n α₁) < ⊤) :
    (⨆ n : ℕ, P n α₂) = 0 := by
  have hbound : ∀ n : ℕ, P n α₂ ≤
      ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) * ⨆ k : ℕ, P k α₁ := fun n ↦
    (hscale n hα.le).trans (mul_le_mul_right (le_iSup (fun k ↦ P k α₁) n) _)
  have hlim : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) * ⨆ k : ℕ, P k α₁) atTop (𝓝 0) := by
    simpa [zero_mul] using
      ENNReal.Tendsto.mul_const (tendsto_carathExpWeight_zero (sub_pos.mpr hα)) (Or.inr hfin.ne)
  exact nonpos_iff_eq_zero.mp <| le_of_tendsto_of_tendsto
    (tendsto_atTop_iSup (hmono α₂)) hlim (Eventually.of_forall hbound)
private lemma carathMeasure_eq_top_of_neg {M : ℝ → ℝ≥0∞}
    (hjump : ∀ {α₁ α₂ : ℝ}, α₁ < α₂ → M α₁ < ⊤ → M α₂ = 0)
    (hone : 1 ≤ M 0) {α : ℝ} (hα : α < 0) : M α = ⊤ := by
  by_contra hne
  have h0 := hjump hα (lt_top_iff_ne_top.mpr hne)
  rw [h0] at hone
  exact not_le_of_gt zero_lt_one hone
private lemma carathMeasure_eq_zero_of_lt {M : ℝ → ℝ≥0∞} (hanti : Antitone M) {α : ℝ≥0}
    (hα : (⨅ (β : ℝ≥0) (_ : M (β : ℝ) = 0), (β : ℝ≥0∞)) < (α : ℝ≥0∞)) :
    M (α : ℝ) = 0 := by
  obtain ⟨β, hβ0, hβα⟩ := by simpa [iInf_lt_iff] using hα
  exact nonpos_iff_eq_zero.mp ((hanti (NNReal.coe_le_coe.mpr hβα.le)).trans_eq hβ0)
private lemma carathMeasure_eq_top_of_lt {M : ℝ → ℝ≥0∞}
    (hjump : ∀ {α₁ α₂ : ℝ}, α₁ < α₂ → M α₁ < ⊤ → M α₂ = 0) {α : ℝ≥0}
    (hα : (α : ℝ≥0∞) < ⨅ (β : ℝ≥0) (_ : M (β : ℝ) = 0), (β : ℝ≥0∞)) :
    M (α : ℝ) = ⊤ := by
  by_contra hne
  obtain ⟨β, hαβ, hβ_lt⟩ := exists_between hα
  lift β to ℝ≥0 using (hβ_lt.trans_le le_top).ne
  exact hβ_lt.not_ge (iInf₂_le β (hjump
    (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hαβ)) (lt_top_iff_ne_top.mpr hne)))
private lemma carathCritical_ereal_eq_iInf_eq_zero {M : ℝ → ℝ≥0∞}
    (hneg : ∀ {α : ℝ}, α < 0 → M α = ⊤) :
    (((⨅ (α : ℝ≥0) (_ : M (α : ℝ) = 0), (α : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
      ⨅ (α : ℝ) (_ : M α = 0), (α : EReal) := by
  apply le_antisymm
  · refine le_iInf₂ fun α hM0 ↦ ?_
    have h0 : 0 ≤ α := by
      by_contra hlt; exact zero_ne_top (hM0.symm.trans (hneg (lt_of_not_ge hlt)))
    let α' : ℝ≥0 := ⟨α, h0⟩
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf₂_le α' hM0)
  · rw [EReal.coe_ennreal_iInf]
    refine le_iInf fun α ↦ ?_
    rw [EReal.coe_ennreal_iInf]
    exact le_iInf fun hM0 ↦ iInf₂_le (α : ℝ) hM0
private lemma carathCritical_ereal_eq_iSup_eq_top {M : ℝ → ℝ≥0∞} (hanti : Antitone M)
    (hjump : ∀ {α₁ α₂ : ℝ}, α₁ < α₂ → M α₁ < ⊤ → M α₂ = 0)
    (hneg : ∀ {α : ℝ}, α < 0 → M α = ⊤) :
    (((⨅ (α : ℝ≥0) (_ : M (α : ℝ) = 0), (α : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
      ⨆ (α : ℝ) (_ : M α = ⊤), (α : EReal) := by
  set H : ℝ≥0∞ := ⨅ (α : ℝ≥0) (_ : M (α : ℝ) = 0), (α : ℝ≥0∞)
  apply le_antisymm
  · refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    obtain ⟨α, hxα, hαH⟩ := EReal.exists_between_coe_real hx
    have hMtop : M α = ⊤ := by
      rcases lt_or_ge α 0 with hlt | h0
      · exact hneg hlt
      · have hltH : ENNReal.ofNNReal (NNReal.mk α h0) < H := by
          rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, ← ENNReal.ofReal_eq_coe_nnreal h0,
            EReal.coe_ennreal_ofReal, max_eq_left h0]
          exact hαH
        exact carathMeasure_eq_top_of_lt hjump hltH
    exact hxα.le.trans (le_iSup₂ (f := fun (β : ℝ) (_ : M β = ⊤) ↦ (β : EReal)) α hMtop)
  · refine iSup₂_le fun α hMtop ↦ ?_
    rcases le_or_gt α 0 with h0 | hpos
    · exact (EReal.coe_nonpos.mpr h0).trans (EReal.coe_ennreal_nonneg H)
    · let α' : ℝ≥0 := ⟨α, hpos.le⟩
      have hle : (α' : ℝ≥0∞) ≤ H := by
        by_contra! hlt
        exact zero_ne_top ((carathMeasure_eq_zero_of_lt hanti hlt).symm.trans hMtop)
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle
private lemma tendsto_nhdsGT_zero_biInf {g : ℝ → ℝ≥0∞} (hg : Monotone g) :
    Tendsto g (𝓝[>] 0) (𝓝 (⨅ ε : {ε : ℝ // 0 < ε}, g ε.1)) := by
  have heq : sInf (g '' Set.Ioi 0) = ⨅ ε : {ε : ℝ // 0 < ε}, g ε.1 := by
    rw [sInf_image, iInf_subtype]; rfl
  exact heq ▸ hg.tendsto_nhdsGT 0

end PrivateHelpers

/-! ## Section 1: Non-Autonomous Time Evolution and Forward Invariance -/

section NonautonIter

/-- Non-autonomous time-evolution operator `nonautonIter f i n` ($f_i^n$): identity at `n = 0` and
$f_{i + n - 1} \circ \cdots \circ f_i$ for `n ≥ 1`. -/
def nonautonIter {X : Type*} (f : ℕ → X → X) (i : ℕ) : ℕ → X → X
  | 0 => id
  | n + 1 => f (i + n) ∘ nonautonIter f i n
theorem nonautonIter_def {X : Type*} (f : ℕ → X → X) (i n : ℕ) :
    nonautonIter f i n = match n with
      | 0 => id
      | m + 1 => f (i + m) ∘ nonautonIter f i m := by cases n <;> rfl
@[simp, grind =] theorem nonautonIter_zero {X : Type*} (f : ℕ → X → X) (i : ℕ) :
    nonautonIter f i 0 = id := rfl
@[simp, grind =] theorem nonautonIter_succ {X : Type*} (f : ℕ → X → X) (i n : ℕ) :
    nonautonIter f i (n + 1) = f (i + n) ∘ nonautonIter f i n := rfl
@[simp high] theorem nonautonIter_one {X : Type*} (f : ℕ → X → X) (i : ℕ) :
    nonautonIter f i 1 = f i := by ext x; simp
/-- Cocycle composition law
`nonautonIter f i (m + n) = nonautonIter f (i + m) n ∘ nonautonIter f i m`. -/
theorem nonautonIter_add {X : Type*} (f : ℕ → X → X) (i m n : ℕ) :
    nonautonIter f i (m + n) = nonautonIter f (i + m) n ∘ nonautonIter f i m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, nonautonIter_succ, ih, nonautonIter_succ, Nat.add_assoc, Function.comp_assoc]
/-- Pointwise cocycle formula for `nonautonIter`. -/
theorem nonautonIter_add_apply {X : Type*} (f : ℕ → X → X) (i m n : ℕ) (x : X) :
    nonautonIter f i (m + n) x = nonautonIter f (i + m) n (nonautonIter f i m x) :=
  congrFun (nonautonIter_add f i m n) x
@[simp] theorem nonautonIter_const {X : Type*} (T : X → X) (i n : ℕ) :
    nonautonIter (fun _ ↦ T) i n = T^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nonautonIter_succ, ih, Function.iterate_succ']
/-- Continuity of `nonautonIter` when every map `f k` is continuous. -/
theorem continuous_nonautonIter {X : Type*} [TopologicalSpace X] {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) (i n : ℕ) : Continuous (nonautonIter f i n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (hf (i + n)).comp ih
/-- Forward invariance of a subset `Z ⊆ X` under a non-autonomous system `f : ℕ → X → X`, requiring
`Set.MapsTo (f n) Z Z` for every `n : ℕ`. -/
def IsNonautonForwardInvariant {X : Type*} (f : ℕ → X → X) (Z : Set X) : Prop :=
  ∀ n : ℕ, Set.MapsTo (f n) Z Z
theorem isNonautonForwardInvariant_def {X : Type*} (f : ℕ → X → X) (Z : Set X) :
    IsNonautonForwardInvariant f Z = (∀ n : ℕ, Set.MapsTo (f n) Z Z) := rfl
@[simp, grind =] theorem isNonautonForwardInvariant_iff {X : Type*} {f : ℕ → X → X} {Z : Set X} :
    IsNonautonForwardInvariant f Z ↔ ∀ n : ℕ, Set.MapsTo (f n) Z Z := Iff.rfl
/-- A forward-invariant subset is preserved by `nonautonIter f i n` for all `i, n : ℕ`. -/
theorem IsNonautonForwardInvariant.mapsTo_nonautonIter {X : Type*} {f : ℕ → X → X} {Z : Set X}
    (h : IsNonautonForwardInvariant f Z) (i n : ℕ) : Set.MapsTo (nonautonIter f i n) Z Z := by
  induction n with
  | zero => exact Set.mapsTo_id Z
  | succ n ih => exact (h (i + n)).comp ih
@[simp high] theorem isNonautonForwardInvariant_const_iff {X : Type*} {T : X → X} {Z : Set X} :
    IsNonautonForwardInvariant (fun _ ↦ T) Z ↔ Set.MapsTo T Z Z :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

end NonautonIter

/-! ## Section 2: Non-Autonomous Bowen Metrics, Bowen Balls, and Neutralized Bowen Balls -/

section BowenBalls

variable {X : Type*} [PseudoMetricSpace X]

/-- Non-autonomous `(i, n)`-Bowen dynamical distance: `0` at horizon `0` and
$\max_{0 \le j \le n} \mathrm{dist}(f_i^j(x), f_i^j(y))$ at horizon `n + 1`. -/
def nonautonBowenDist (f : ℕ → X → X) (i : ℕ) : ℕ → X → X → ℝ
  | 0, _, _ => 0
  | n + 1, x, y => (Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty fun j ↦
      dist (nonautonIter f i (j : ℕ) x) (nonautonIter f i (j : ℕ) y)
theorem nonautonBowenDist_def (f : ℕ → X → X) (i n : ℕ) (x y : X) :
    nonautonBowenDist f i n x y = match n with
      | 0 => 0
      | m + 1 => (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty fun j ↦
          dist (nonautonIter f i (j : ℕ) x) (nonautonIter f i (j : ℕ) y) := by cases n <;> rfl
@[simp, grind =] theorem nonautonBowenDist_zero (f : ℕ → X → X) (i : ℕ) (x y : X) :
    nonautonBowenDist f i 0 x y = 0 := rfl
@[simp, grind =] theorem nonautonBowenDist_succ (f : ℕ → X → X) (i n : ℕ) (x y : X) :
    nonautonBowenDist f i (n + 1) x y =
      (Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty fun j ↦
        dist (nonautonIter f i (j : ℕ) x) (nonautonIter f i (j : ℕ) y) := rfl
@[simp, grind =] theorem nonautonBowenDist_self (f : ℕ → X → X) (i n : ℕ) (x : X) :
    nonautonBowenDist f i n x x = 0 := by cases n <;> simp
/-- Symmetry of `nonautonBowenDist`. -/
theorem nonautonBowenDist_comm (f : ℕ → X → X) (i n : ℕ) (x y : X) :
    nonautonBowenDist f i n x y = nonautonBowenDist f i n y x := by
  cases n with
  | zero => rfl
  | succ m => simp only [nonautonBowenDist_succ]; congr 1 with j; exact dist_comm _ _
/-- Each iterate distance `dist (nonautonIter f i j x) (nonautonIter f i j y)` for `j < n` is
bounded by `nonautonBowenDist f i n x y`. -/
theorem dist_nonautonIter_le_nonautonBowenDist {f : ℕ → X → X} {i n j : ℕ} (hj : j < n)
    (x y : X) :
    dist (nonautonIter f i j x) (nonautonIter f i j y) ≤ nonautonBowenDist f i n x y := by
  cases n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ m =>
    exact Finset.le_sup'
      (fun k : Fin (m + 1) ↦ dist (nonautonIter f i (k : ℕ) x) (nonautonIter f i (k : ℕ) y))
      (Finset.mem_univ ⟨j, hj⟩)
/-- For `1 ≤ n`, `dist x y ≤ nonautonBowenDist f i n x y`. -/
theorem dist_le_nonautonBowenDist {f : ℕ → X → X} {i n : ℕ} (hn : 1 ≤ n) (x y : X) :
    dist x y ≤ nonautonBowenDist f i n x y := by
  simpa using dist_nonautonIter_le_nonautonBowenDist (f := f) (i := i) (j := 0) hn x y
/-- Nonnegativity of `nonautonBowenDist`. -/
theorem nonautonBowenDist_nonneg (f : ℕ → X → X) (i n : ℕ) (x y : X) :
    0 ≤ nonautonBowenDist f i n x y := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact dist_nonneg.trans (dist_le_nonautonBowenDist (Nat.succ_pos m) x y)
/-- Characterization of `nonautonBowenDist f i n x y ≤ r` for `1 ≤ n`. -/
theorem nonautonBowenDist_le_iff {f : ℕ → X → X} {i n : ℕ} (hn : 1 ≤ n) {x y : X} {r : ℝ} :
    nonautonBowenDist f i n x y ≤ r ↔
      ∀ j < n, dist (nonautonIter f i j x) (nonautonIter f i j y) ≤ r := by
  cases n with
  | zero => omega
  | succ m =>
    rw [nonautonBowenDist_succ, Finset.sup'_le_iff]
    exact ⟨fun h j hj ↦ h ⟨j, hj⟩ (Finset.mem_univ _), fun h j _ ↦ h j.1 j.2⟩
/-- Characterization of `nonautonBowenDist f i n x y < r` for `1 ≤ n`. -/
theorem nonautonBowenDist_lt_iff {f : ℕ → X → X} {i n : ℕ} (hn : 1 ≤ n) {x y : X} {r : ℝ} :
    nonautonBowenDist f i n x y < r ↔
      ∀ j < n, dist (nonautonIter f i j x) (nonautonIter f i j y) < r := by
  cases n with
  | zero => omega
  | succ m =>
    rw [nonautonBowenDist_succ, Finset.sup'_lt_iff]
    exact ⟨fun h j hj ↦ h ⟨j, hj⟩ (Finset.mem_univ _), fun h j _ ↦ h j.1 j.2⟩
/-- Triangle inequality for `nonautonBowenDist`. -/
theorem nonautonBowenDist_triangle (f : ℕ → X → X) (i n : ℕ) (x y z : X) :
    nonautonBowenDist f i n x z ≤ nonautonBowenDist f i n x y + nonautonBowenDist f i n y z := by
  cases n with
  | zero => simp
  | succ m =>
    exact (nonautonBowenDist_le_iff (Nat.succ_pos m)).mpr fun j hj ↦
      (dist_triangle _ (nonautonIter f i j y) _).trans
        (add_le_add (dist_nonautonIter_le_nonautonBowenDist hj x y)
          (dist_nonautonIter_le_nonautonBowenDist hj y z))
@[simp] theorem nonautonBowenDist_const (T : X → X) (i n : ℕ) (x y : X) :
    nonautonBowenDist (fun _ ↦ T) i n x y = bowenDist T n x y := by cases n <;> simp
/-- Non-autonomous open Bowen ball $B(x; i, n, r)$ of radius `r`, order `n`, and initial time `i`
centered at `x`. -/
def nonautonBowenBall (f : ℕ → X → X) (i n : ℕ) (x : X) (r : ℝ) : Set X :=
  {y : X | ∀ j < n, dist (nonautonIter f i j x) (nonautonIter f i j y) < r}
theorem nonautonBowenBall_def (f : ℕ → X → X) (i n : ℕ) (x : X) (r : ℝ) :
    nonautonBowenBall f i n x r =
      {y : X | ∀ j < n, dist (nonautonIter f i j x) (nonautonIter f i j y) < r} := rfl
@[simp, grind =] theorem mem_nonautonBowenBall_iff {f : ℕ → X → X} {i n : ℕ} {x y : X} {r : ℝ} :
    y ∈ nonautonBowenBall f i n x r ↔
      ∀ j < n, dist (nonautonIter f i j x) (nonautonIter f i j y) < r := Iff.rfl
@[simp] theorem nonautonBowenBall_zero (f : ℕ → X → X) (i : ℕ) (x : X) (r : ℝ) :
    nonautonBowenBall f i 0 x r = Set.univ := by ext; simp
/-- For `1 ≤ n`, membership in `nonautonBowenBall f i n x r` is equivalent to
`nonautonBowenDist f i n x y < r`. -/
theorem mem_nonautonBowenBall_iff_nonautonBowenDist_lt {f : ℕ → X → X} {i n : ℕ} (hn : 1 ≤ n)
    {x y : X} {r : ℝ} :
    y ∈ nonautonBowenBall f i n x r ↔ nonautonBowenDist f i n x y < r :=
  (nonautonBowenDist_lt_iff hn).symm
/-- Every center `x` belongs to `nonautonBowenBall f i n x r` when `0 < r`. -/
theorem self_mem_nonautonBowenBall {f : ℕ → X → X} {i n : ℕ} {x : X} {r : ℝ} (hr : 0 < r) :
    x ∈ nonautonBowenBall f i n x r := fun _ _ ↦ by simp [hr]
/-- Monotonicity of `nonautonBowenBall` in the radius `r`. -/
theorem nonautonBowenBall_mono_radius {f : ℕ → X → X} {i n : ℕ} {x : X} {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : nonautonBowenBall f i n x r₁ ⊆ nonautonBowenBall f i n x r₂ :=
  fun _ hy j hj ↦ lt_of_lt_of_le (hy j hj) hr
/-- Every `nonautonBowenBall f i n x r` is open when all maps `f k` are continuous. -/
theorem isOpen_nonautonBowenBall {f : ℕ → X → X} (hf : ∀ k, Continuous (f k)) (i n : ℕ) (x : X)
    (r : ℝ) : IsOpen (nonautonBowenBall f i n x r) := by
  have heq : nonautonBowenBall f i n x r =
      ⋂ j ∈ Finset.range n,
        (fun y ↦ dist (nonautonIter f i j x) (nonautonIter f i j y)) ⁻¹' Set.Iio r := by
    ext y; simp
  rw [heq]
  exact isOpen_biInter_finset fun j _ ↦
    isOpen_Iio.preimage (continuous_const.dist (continuous_nonautonIter hf i j))
@[simp] theorem nonautonBowenBall_const (T : X → X) (i n : ℕ) (x : X) (r : ℝ) :
    nonautonBowenBall (fun _ ↦ T) i n x r = bowenBall T n x r := by
  ext y; simp [mem_bowenBall_iff, dist_comm]
/-- Neutralized open Bowen ball $B(x; i, n, \exp(-n \varepsilon))$ of scale `ε`, order `n`, and
initial time `i` centered at `x`. -/
noncomputable def neutralizedBowenBallAt (f : ℕ → X → X) (i n : ℕ) (x : X) (ε : ℝ) : Set X :=
  nonautonBowenBall f i n x (Real.exp (-(n : ℝ) * ε))
theorem neutralizedBowenBallAt_def (f : ℕ → X → X) (i n : ℕ) (x : X) (ε : ℝ) :
    neutralizedBowenBallAt f i n x ε =
      nonautonBowenBall f i n x (Real.exp (-(n : ℝ) * ε)) := rfl
@[simp, grind =] theorem mem_neutralizedBowenBallAt_iff {f : ℕ → X → X} {i n : ℕ} {x y : X}
    {ε : ℝ} :
    y ∈ neutralizedBowenBallAt f i n x ε ↔
      ∀ j < n, dist (nonautonIter f i j x) (nonautonIter f i j y) < Real.exp (-(n : ℝ) * ε) :=
  Iff.rfl
/-- Neutralized open Bowen ball $B_n(x, \exp(-n \varepsilon))$ at initial time `0`. -/
noncomputable def neutralizedBowenBall (f : ℕ → X → X) (n : ℕ) (x : X) (ε : ℝ) : Set X :=
  neutralizedBowenBallAt f 0 n x ε
theorem neutralizedBowenBall_def (f : ℕ → X → X) (n : ℕ) (x : X) (ε : ℝ) :
    neutralizedBowenBall f n x ε = neutralizedBowenBallAt f 0 n x ε := rfl
@[simp, grind =] theorem mem_neutralizedBowenBall_iff {f : ℕ → X → X} {n : ℕ} {x y : X} {ε : ℝ} :
    y ∈ neutralizedBowenBall f n x ε ↔
      ∀ j < n, dist (nonautonIter f 0 j x) (nonautonIter f 0 j y) < Real.exp (-(n : ℝ) * ε) :=
  Iff.rfl
@[simp] theorem neutralizedBowenBall_zero (f : ℕ → X → X) (x : X) (ε : ℝ) :
    neutralizedBowenBall f 0 x ε = Set.univ := by ext; simp
/-- Every center `x` belongs to `neutralizedBowenBall f n x ε` for every `n : ℕ` and `ε : ℝ`. -/
theorem self_mem_neutralizedBowenBall (f : ℕ → X → X) (n : ℕ) (x : X) (ε : ℝ) :
    x ∈ neutralizedBowenBall f n x ε :=
  self_mem_nonautonBowenBall (Real.exp_pos _)
/-- Every `neutralizedBowenBall f n x ε` is open when all maps `f k` are continuous. -/
theorem isOpen_neutralizedBowenBall {f : ℕ → X → X} (hf : ∀ k, Continuous (f k)) (n : ℕ) (x : X)
    (ε : ℝ) : IsOpen (neutralizedBowenBall f n x ε) :=
  isOpen_nonautonBowenBall hf 0 n x _
/-- Antitonicity of `neutralizedBowenBall` in the scale parameter `ε`. -/
theorem neutralizedBowenBall_anti_eps {f : ℕ → X → X} {n : ℕ} {x : X} {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) : neutralizedBowenBall f n x ε₂ ⊆ neutralizedBowenBall f n x ε₁ :=
  nonautonBowenBall_mono_radius <| Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonpos_left hε (neg_nonpos.mpr n.cast_nonneg)
/-- Triangle-inequality inclusion: if `y ∈ neutralizedBowenBall f n x ε`, then
`neutralizedBowenBall f n x ε` is contained in the open Bowen ball centered at `y` of doubled
radius `2 * exp (-n * ε)`. -/
theorem neutralizedBowenBall_subset_two_mul {f : ℕ → X → X} {n : ℕ} {x y : X} {ε : ℝ}
    (hy : y ∈ neutralizedBowenBall f n x ε) :
    neutralizedBowenBall f n x ε ⊆ nonautonBowenBall f 0 n y (2 * Real.exp (-(n : ℝ) * ε)) :=
  fun z hz j hj ↦ by
    linarith [hy j hj, hz j hj,
      dist_triangle_left (nonautonIter f 0 j y) (nonautonIter f 0 j z) (nonautonIter f 0 j x)]

end BowenBalls

/-! ## Section 3: Neutralized and Classical Non-Autonomous Bowen Topological Entropies -/

section NeutralizedBowenEntropy

variable {X : Type*} [PseudoMetricSpace X]

/-- Neutralized Bowen Carathéodory premeasure $M_{f_{1,\infty}}(n, \alpha, \varepsilon, Z)$:
infimum of $\sum_{(x, m) \in I} \exp(-\alpha m)$ over countable families `I ⊆ X × ℕ` with `n ≤ m`
covering `Z` by neutralized Bowen balls $B_m(x, \exp(-m \varepsilon))$. -/
noncomputable def neutralizedBowenPremeasure (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) (Z : Set X) :
    ℝ≥0∞ :=
  ⨅ (I : Set (X × ℕ)) (_ : I.Countable) (_ : ∀ p ∈ I, n ≤ p.2)
    (_ : Z ⊆ ⋃ p ∈ I, neutralizedBowenBall f p.2 p.1 ε),
      ∑' p : I, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ)))
theorem neutralizedBowenPremeasure_def (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) (Z : Set X) :
    neutralizedBowenPremeasure f n α ε Z =
      ⨅ (I : Set (X × ℕ)) (_ : I.Countable) (_ : ∀ p ∈ I, n ≤ p.2)
        (_ : Z ⊆ ⋃ p ∈ I, neutralizedBowenBall f p.2 p.1 ε),
          ∑' p : I, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) := rfl
/-- Neutralized Bowen Carathéodory measure
$M_{f_{1,\infty}}(\alpha, \varepsilon, Z) = \sup_{n \in \mathbb{N}}
M_{f_{1,\infty}}(n, \alpha, \varepsilon, Z)$. -/
noncomputable def neutralizedBowenMeasure (f : ℕ → X → X) (α ε : ℝ) (Z : Set X) : ℝ≥0∞ :=
  ⨆ n : ℕ, neutralizedBowenPremeasure f n α ε Z
theorem neutralizedBowenMeasure_def (f : ℕ → X → X) (α ε : ℝ) (Z : Set X) :
    neutralizedBowenMeasure f α ε Z = ⨆ n : ℕ, neutralizedBowenPremeasure f n α ε Z := rfl
/-- Neutralized Bowen scale entropy
$M_{f_{1,\infty}}(\varepsilon, Z) = \inf \{\alpha \ge 0 \mid
M_{f_{1,\infty}}(\alpha, \varepsilon, Z) = 0\}$. -/
noncomputable def neutralizedBowenScaleEntropy (f : ℕ → X → X) (ε : ℝ) (Z : Set X) : ℝ≥0∞ :=
  ⨅ (α : ℝ≥0) (_ : neutralizedBowenMeasure f (α : ℝ) ε Z = 0), (α : ℝ≥0∞)
theorem neutralizedBowenScaleEntropy_def (f : ℕ → X → X) (ε : ℝ) (Z : Set X) :
    neutralizedBowenScaleEntropy f ε Z =
      ⨅ (α : ℝ≥0) (_ : neutralizedBowenMeasure f (α : ℝ) ε Z = 0), (α : ℝ≥0∞) := rfl
/-- Neutralized Bowen topological entropy
$h_{\mathrm{top}}^{NB}(f_{1,\infty}, Z) = \inf_{\varepsilon > 0}
M_{f_{1,\infty}}(\varepsilon, Z)$. -/
noncomputable def neutralizedBowenEntropy (f : ℕ → X → X) (Z : Set X) : ℝ≥0∞ :=
  ⨅ ε : {ε : ℝ // 0 < ε}, neutralizedBowenScaleEntropy f ε.1 Z
theorem neutralizedBowenEntropy_def (f : ℕ → X → X) (Z : Set X) :
    neutralizedBowenEntropy f Z =
      ⨅ ε : {ε : ℝ // 0 < ε}, neutralizedBowenScaleEntropy f ε.1 Z := rfl
/-- Upper bound on `neutralizedBowenPremeasure` from any countable admissible cover. -/
theorem neutralizedBowenPremeasure_le_tsum {f : ℕ → X → X} {n : ℕ} {α ε : ℝ} {Z : Set X}
    {I : Set (X × ℕ)} (hI : I.Countable) (hn : ∀ p ∈ I, n ≤ p.2)
    (hcov : Z ⊆ ⋃ p ∈ I, neutralizedBowenBall f p.2 p.1 ε) :
    neutralizedBowenPremeasure f n α ε Z ≤
      ∑' p : I, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) :=
  iInf_le_of_le I (iInf_le_of_le hI (iInf₂_le hn hcov))
/-- Upper bound on `neutralizedBowenPremeasure` from any finite admissible cover. -/
theorem neutralizedBowenPremeasure_le_finset_sum {f : ℕ → X → X} {n : ℕ} {α ε : ℝ} {Z : Set X}
    {I : Finset (X × ℕ)} (hn : ∀ p ∈ I, n ≤ p.2)
    (hcov : Z ⊆ ⋃ p ∈ (I : Set (X × ℕ)), neutralizedBowenBall f p.2 p.1 ε) :
    neutralizedBowenPremeasure f n α ε Z ≤
      ∑ p ∈ I, ENNReal.ofReal (Real.exp (-α * (p.2 : ℝ))) := by
  refine (neutralizedBowenPremeasure_le_tsum I.countable_toSet hn hcov).trans_eq ?_
  rw [tsum_fintype, ← Finset.sum_coe_sort I fun p ↦ ENNReal.ofReal (Real.exp (-α * (p.2 : ℝ)))]
  rfl
@[simp] theorem neutralizedBowenPremeasure_empty (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) :
    neutralizedBowenPremeasure f n α ε ∅ = 0 :=
  nonpos_iff_eq_zero.mp <|
    (neutralizedBowenPremeasure_le_finset_sum (I := ∅) (by simp) (empty_subset _)).trans_eq
      Finset.sum_empty
@[simp] theorem neutralizedBowenMeasure_empty (f : ℕ → X → X) (α ε : ℝ) :
    neutralizedBowenMeasure f α ε ∅ = 0 := by simp [neutralizedBowenMeasure_def]
@[simp] theorem neutralizedBowenScaleEntropy_empty (f : ℕ → X → X) (ε : ℝ) :
    neutralizedBowenScaleEntropy f ε ∅ = 0 :=
  nonpos_iff_eq_zero.mp (iInf₂_le (0 : ℝ≥0) (neutralizedBowenMeasure_empty f 0 ε))
@[simp] theorem neutralizedBowenEntropy_empty (f : ℕ → X → X) :
    neutralizedBowenEntropy f (∅ : Set X) = 0 := by simp [neutralizedBowenEntropy_def]
/-- Monotonicity of `neutralizedBowenPremeasure` in the minimal horizon `n`. -/
theorem neutralizedBowenPremeasure_monotone_horizon (f : ℕ → X → X) (α ε : ℝ) (Z : Set X) :
    Monotone fun n ↦ neutralizedBowenPremeasure f n α ε Z := fun _ _ hmn ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hn ↦
    ⟨fun p hp ↦ hmn.trans (hn p hp), le_rfl⟩
/-- Limit characterization `neutralizedBowenPremeasure f n α ε Z → neutralizedBowenMeasure f α ε Z`
as `n → ∞`. -/
theorem tendsto_neutralizedBowenPremeasure (f : ℕ → X → X) (α ε : ℝ) (Z : Set X) :
    Tendsto (fun n ↦ neutralizedBowenPremeasure f n α ε Z) atTop
      (𝓝 (neutralizedBowenMeasure f α ε Z)) :=
  tendsto_atTop_iSup (neutralizedBowenPremeasure_monotone_horizon f α ε Z)
/-- Subset monotonicity of `neutralizedBowenPremeasure` in `Z`. -/
theorem neutralizedBowenPremeasure_mono_subset {f : ℕ → X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (n : ℕ) (α ε : ℝ) :
    neutralizedBowenPremeasure f n α ε Z₁ ≤ neutralizedBowenPremeasure f n α ε Z₂ :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦ ⟨hZ.trans hc, le_rfl⟩
/-- Subset monotonicity of `neutralizedBowenMeasure` in `Z`. -/
theorem neutralizedBowenMeasure_mono_subset {f : ℕ → X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (α ε : ℝ) : neutralizedBowenMeasure f α ε Z₁ ≤ neutralizedBowenMeasure f α ε Z₂ :=
  iSup_mono fun n ↦ neutralizedBowenPremeasure_mono_subset hZ n α ε
/-- Subset monotonicity of `neutralizedBowenScaleEntropy` in `Z`. -/
theorem neutralizedBowenScaleEntropy_mono_subset {f : ℕ → X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (ε : ℝ) : neutralizedBowenScaleEntropy f ε Z₁ ≤ neutralizedBowenScaleEntropy f ε Z₂ :=
  carathThreshold_mono fun α ↦ neutralizedBowenMeasure_mono_subset hZ (α : ℝ) ε
/-- Subset monotonicity of `neutralizedBowenEntropy` in `Z`. -/
theorem neutralizedBowenEntropy_mono_subset {f : ℕ → X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) :
    neutralizedBowenEntropy f Z₁ ≤ neutralizedBowenEntropy f Z₂ :=
  iInf_mono fun ε ↦ neutralizedBowenScaleEntropy_mono_subset hZ ε.1
/-- Antitonicity of `neutralizedBowenPremeasure` in the exponent `α`. -/
theorem neutralizedBowenPremeasure_anti_exp (f : ℕ → X → X) (n : ℕ) (ε : ℝ) (Z : Set X) :
    Antitone fun α ↦ neutralizedBowenPremeasure f n α ε Z := fun _ _ hα ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    tsum_le_tsum fun p ↦ carathExpWeight_anti_exp hα p.1.2
/-- Antitonicity of `neutralizedBowenMeasure` in the exponent `α`. -/
theorem neutralizedBowenMeasure_anti_exp (f : ℕ → X → X) (ε : ℝ) (Z : Set X) :
    Antitone fun α ↦ neutralizedBowenMeasure f α ε Z := fun _ _ hα ↦
  iSup_mono fun n ↦ neutralizedBowenPremeasure_anti_exp f n ε Z hα
/-- Monotonicity of `neutralizedBowenPremeasure` in the scale parameter `ε`. -/
theorem neutralizedBowenPremeasure_mono_eps (f : ℕ → X → X) (n : ℕ) (α : ℝ) (Z : Set X) :
    Monotone fun ε ↦ neutralizedBowenPremeasure f n α ε Z := fun _ _ hε ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦
    ⟨hc.trans (iUnion₂_mono fun _ _ ↦ neutralizedBowenBall_anti_eps hε), le_rfl⟩
/-- Monotonicity of `neutralizedBowenMeasure` in the scale parameter `ε`. -/
theorem neutralizedBowenMeasure_mono_eps (f : ℕ → X → X) (α : ℝ) (Z : Set X) :
    Monotone fun ε ↦ neutralizedBowenMeasure f α ε Z := fun _ _ hε ↦
  iSup_mono fun n ↦ neutralizedBowenPremeasure_mono_eps f n α Z hε
/-- Monotonicity of `neutralizedBowenScaleEntropy` in the scale parameter `ε`. -/
theorem neutralizedBowenScaleEntropy_mono_eps (f : ℕ → X → X) (Z : Set X) :
    Monotone fun ε ↦ neutralizedBowenScaleEntropy f ε Z := fun _ _ hε ↦
  carathThreshold_mono fun α ↦ neutralizedBowenMeasure_mono_eps f (α : ℝ) Z hε
private lemma neutralizedBowenPremeasure_scale_exp (f : ℕ → X → X) (ε : ℝ) (Z : Set X) (n : ℕ)
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    neutralizedBowenPremeasure f n α₂ ε Z ≤
      ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) *
        neutralizedBowenPremeasure f n α₁ ε Z := by
  have hc0 : ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) ≠ 0 :=
    carathExpWeight_ne_zero (α₂ - α₁) n
  rw [mul_comm, ← ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top]
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hn ↦ le_iInf fun hcov ↦ ?_
  rw [ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, mul_comm, ← ENNReal.tsum_mul_left]
  exact (neutralizedBowenPremeasure_le_tsum hI hn hcov).trans
    (tsum_le_tsum fun p ↦ carathExpWeight_le_factor_mul hα (hn p.1 p.2))
/-- Carathéodory jump property for `neutralizedBowenMeasure`: if `α₁ < α₂` and
`neutralizedBowenMeasure f α₁ ε Z < ⊤`, then `neutralizedBowenMeasure f α₂ ε Z = 0`. -/
theorem neutralizedBowenMeasure_eq_zero_of_lt_top {f : ℕ → X → X} {α₁ α₂ ε : ℝ} {Z : Set X}
    (hα : α₁ < α₂) (hfin : neutralizedBowenMeasure f α₁ ε Z < ⊤) :
    neutralizedBowenMeasure f α₂ ε Z = 0 :=
  carathMeasure_eq_zero_of_lt_top (fun α ↦ neutralizedBowenPremeasure_monotone_horizon f α ε Z)
    (neutralizedBowenPremeasure_scale_exp f ε Z) hα hfin
/-- For nonempty `Z` and `α ≤ 0`, `1 ≤ neutralizedBowenMeasure f α ε Z`. -/
theorem one_le_neutralizedBowenMeasure_of_nonpos {f : ℕ → X → X} {Z : Set X} (hZ : Z.Nonempty)
    {α : ℝ} (hα : α ≤ 0) (ε : ℝ) : 1 ≤ neutralizedBowenMeasure f α ε Z := by
  refine le_iSup_of_le 0 <| le_iInf fun I ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
  obtain ⟨z, hz⟩ := hZ
  obtain ⟨p, hpI, _⟩ := mem_iUnion₂.mp (hcov hz)
  have h1 : 1 ≤ ENNReal.ofReal (Real.exp (-α * (p.2 : ℝ))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp
      (mul_nonneg (neg_nonneg.mpr hα) p.2.cast_nonneg))
  exact h1.trans (le_tsum (fun q : I ↦ ENNReal.ofReal (Real.exp (-α * (q.1.2 : ℝ)))) ⟨p, hpI⟩)
/-- For nonempty `Z` and strictly negative `α < 0`, `neutralizedBowenMeasure f α ε Z = ⊤`. -/
theorem neutralizedBowenMeasure_eq_top_of_neg {f : ℕ → X → X} {Z : Set X} (hZ : Z.Nonempty)
    {α : ℝ} (hα : α < 0) (ε : ℝ) : neutralizedBowenMeasure f α ε Z = ⊤ :=
  carathMeasure_eq_top_of_neg (fun hlt hfin ↦ neutralizedBowenMeasure_eq_zero_of_lt_top hlt hfin)
    (one_le_neutralizedBowenMeasure_of_nonpos hZ le_rfl ε) hα
/-- Above the critical threshold `neutralizedBowenScaleEntropy f ε Z < α`, the neutralized Bowen
measure vanishes. -/
theorem neutralizedBowenMeasure_eq_zero_of_lt {f : ℕ → X → X} {ε : ℝ} {Z : Set X} {α : ℝ≥0}
    (hα : neutralizedBowenScaleEntropy f ε Z < (α : ℝ≥0∞)) :
    neutralizedBowenMeasure f (α : ℝ) ε Z = 0 :=
  carathMeasure_eq_zero_of_lt (neutralizedBowenMeasure_anti_exp f ε Z) hα
/-- Below the critical threshold `α < neutralizedBowenScaleEntropy f ε Z`, the neutralized Bowen
measure equals `⊤`. -/
theorem neutralizedBowenMeasure_eq_top_of_lt {f : ℕ → X → X} {ε : ℝ} {Z : Set X} {α : ℝ≥0}
    (hα : (α : ℝ≥0∞) < neutralizedBowenScaleEntropy f ε Z) :
    neutralizedBowenMeasure f (α : ℝ) ε Z = ⊤ :=
  carathMeasure_eq_top_of_lt (fun hlt hfin ↦ neutralizedBowenMeasure_eq_zero_of_lt_top hlt hfin) hα
/-- Critical-value supremum characterization in `EReal` for nonempty `Z`:
`(neutralizedBowenScaleEntropy f ε Z : EReal) = ⨆ (α : ℝ) (_ : M(α, ε, Z) = ⊤), (α : EReal)`. -/
theorem neutralizedBowenScaleEntropy_ereal_eq_iSup_eq_top (f : ℕ → X → X) (ε : ℝ) {Z : Set X}
    (hZ : Z.Nonempty) :
    (neutralizedBowenScaleEntropy f ε Z : EReal) =
      ⨆ (α : ℝ) (_ : neutralizedBowenMeasure f α ε Z = ⊤), (α : EReal) :=
  carathCritical_ereal_eq_iSup_eq_top (neutralizedBowenMeasure_anti_exp f ε Z)
    (fun hlt hfin ↦ neutralizedBowenMeasure_eq_zero_of_lt_top hlt hfin)
    (fun hlt ↦ neutralizedBowenMeasure_eq_top_of_neg hZ hlt ε)
/-- Critical-value infimum characterization in `EReal` for nonempty `Z`:
`(neutralizedBowenScaleEntropy f ε Z : EReal) = ⨅ (α : ℝ) (_ : M(α, ε, Z) = 0), (α : EReal)`. -/
theorem neutralizedBowenScaleEntropy_ereal_eq_iInf_eq_zero (f : ℕ → X → X) (ε : ℝ) {Z : Set X}
    (hZ : Z.Nonempty) :
    (neutralizedBowenScaleEntropy f ε Z : EReal) =
      ⨅ (α : ℝ) (_ : neutralizedBowenMeasure f α ε Z = 0), (α : EReal) :=
  carathCritical_ereal_eq_iInf_eq_zero fun hlt ↦ neutralizedBowenMeasure_eq_top_of_neg hZ hlt ε
/-- Bounded-infimum formula for `neutralizedBowenEntropy` over `0 < ε`. -/
theorem neutralizedBowenEntropy_eq_biInf (f : ℕ → X → X) (Z : Set X) :
    neutralizedBowenEntropy f Z = ⨅ (ε : ℝ) (_ : 0 < ε), neutralizedBowenScaleEntropy f ε Z :=
  iInf_subtype
/-- Lower bound `neutralizedBowenEntropy f Z ≤ neutralizedBowenScaleEntropy f ε Z` for `0 < ε`. -/
theorem neutralizedBowenEntropy_le_scaleEntropy (f : ℕ → X → X) (Z : Set X) {ε : ℝ} (hε : 0 < ε) :
    neutralizedBowenEntropy f Z ≤ neutralizedBowenScaleEntropy f ε Z :=
  iInf_le (fun δ : {ε : ℝ // 0 < ε} ↦ neutralizedBowenScaleEntropy f δ.1 Z) ⟨ε, hε⟩
/-- Right-hand limit characterization
`lim_{ε → 0⁺} neutralizedBowenScaleEntropy f ε Z = neutralizedBowenEntropy f Z`. -/
theorem tendsto_neutralizedBowenScaleEntropy (f : ℕ → X → X) (Z : Set X) :
    Tendsto (fun ε : ℝ ↦ neutralizedBowenScaleEntropy f ε Z) (𝓝[>] 0)
      (𝓝 (neutralizedBowenEntropy f Z)) :=
  tendsto_nhdsGT_zero_biInf (neutralizedBowenScaleEntropy_mono_eps f Z)
/-- Classical non-autonomous Bowen Carathéodory premeasure at fixed ball radius `ε`. -/
noncomputable def nonautonBowenPremeasure (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) (Z : Set X) : ℝ≥0∞ :=
  ⨅ (I : Set (X × ℕ)) (_ : I.Countable) (_ : ∀ p ∈ I, n ≤ p.2)
    (_ : Z ⊆ ⋃ p ∈ I, nonautonBowenBall f 0 p.2 p.1 ε),
      ∑' p : I, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ)))
theorem nonautonBowenPremeasure_def (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) (Z : Set X) :
    nonautonBowenPremeasure f n α ε Z =
      ⨅ (I : Set (X × ℕ)) (_ : I.Countable) (_ : ∀ p ∈ I, n ≤ p.2)
        (_ : Z ⊆ ⋃ p ∈ I, nonautonBowenBall f 0 p.2 p.1 ε),
          ∑' p : I, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) := rfl
/-- Classical non-autonomous Bowen Carathéodory measure. -/
noncomputable def nonautonBowenMeasure (f : ℕ → X → X) (α ε : ℝ) (Z : Set X) : ℝ≥0∞ :=
  ⨆ n : ℕ, nonautonBowenPremeasure f n α ε Z
theorem nonautonBowenMeasure_def (f : ℕ → X → X) (α ε : ℝ) (Z : Set X) :
    nonautonBowenMeasure f α ε Z = ⨆ n : ℕ, nonautonBowenPremeasure f n α ε Z := rfl
/-- Classical non-autonomous Bowen scale entropy at fixed ball radius `ε`. -/
noncomputable def nonautonBowenScaleEntropy (f : ℕ → X → X) (ε : ℝ) (Z : Set X) : ℝ≥0∞ :=
  ⨅ (α : ℝ≥0) (_ : nonautonBowenMeasure f (α : ℝ) ε Z = 0), (α : ℝ≥0∞)
theorem nonautonBowenScaleEntropy_def (f : ℕ → X → X) (ε : ℝ) (Z : Set X) :
    nonautonBowenScaleEntropy f ε Z =
      ⨅ (α : ℝ≥0) (_ : nonautonBowenMeasure f (α : ℝ) ε Z = 0), (α : ℝ≥0∞) := rfl
/-- Classical non-autonomous Bowen topological entropy
$h_{\mathrm{top}}^B(f_{1,\infty}, Z) = \sup_{\varepsilon > 0} h_{\mathrm{top}}^B(f_{1,\infty}, Z,
\varepsilon)$. -/
noncomputable def nonautonBowenEntropy (f : ℕ → X → X) (Z : Set X) : ℝ≥0∞ :=
  ⨆ ε : {ε : ℝ // 0 < ε}, nonautonBowenScaleEntropy f ε.1 Z
theorem nonautonBowenEntropy_def (f : ℕ → X → X) (Z : Set X) :
    nonautonBowenEntropy f Z = ⨆ ε : {ε : ℝ // 0 < ε}, nonautonBowenScaleEntropy f ε.1 Z := rfl
/-- Upper bound on `nonautonBowenPremeasure` from any countable admissible cover. -/
theorem nonautonBowenPremeasure_le_tsum {f : ℕ → X → X} {n : ℕ} {α ε : ℝ} {Z : Set X}
    {I : Set (X × ℕ)} (hI : I.Countable) (hn : ∀ p ∈ I, n ≤ p.2)
    (hcov : Z ⊆ ⋃ p ∈ I, nonautonBowenBall f 0 p.2 p.1 ε) :
    nonautonBowenPremeasure f n α ε Z ≤
      ∑' p : I, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) :=
  iInf_le_of_le I (iInf_le_of_le hI (iInf₂_le hn hcov))
@[simp] theorem nonautonBowenPremeasure_const (T : X → X) (n : ℕ) (α ε : ℝ) (Z : Set X) :
    nonautonBowenPremeasure (fun _ ↦ T) n α ε Z = bowenCarathPremeasure T Z α n ε := by
  rw [nonautonBowenPremeasure_def, bowenCarathPremeasure_def]; simp only [nonautonBowenBall_const]
@[simp] theorem nonautonBowenMeasure_const (T : X → X) (α ε : ℝ) (Z : Set X) :
    nonautonBowenMeasure (fun _ ↦ T) α ε Z = bowenCarathMeasure T Z α ε := by
  rw [nonautonBowenMeasure_def, bowenCarathMeasure_def]; simp only [nonautonBowenPremeasure_const]
@[simp] theorem nonautonBowenScaleEntropy_const (T : X → X) (ε : ℝ) (Z : Set X) :
    nonautonBowenScaleEntropy (fun _ ↦ T) ε Z = bowenCarathScaleEntropy T Z ε := by
  rw [nonautonBowenScaleEntropy_def, bowenCarathScaleEntropy_def]
  simp only [nonautonBowenMeasure_const]
@[simp] theorem nonautonBowenEntropy_const (T : X → X) (Z : Set X) :
    nonautonBowenEntropy (fun _ ↦ T) Z = bowenTopEntropy T Z := by
  rw [nonautonBowenEntropy_def, bowenTopEntropy_def]; simp only [nonautonBowenScaleEntropy_const]

end NeutralizedBowenEntropy

/-! ## Section 4: Neutralized Weighted Bowen Topological Entropy -/

section NeutralizedWeightedEntropy

variable {X : Type*} [PseudoMetricSpace X]

/-- Neutralized weighted Bowen Carathéodory functional
$\mathcal{W}_{f_{1,\infty}}(n, \alpha, \varepsilon, g)$ for `g : X → ℝ`, taking the infimum over
countable tagged families `I ⊆ ℕ × X × ℕ × ℝ` (`q = (tag, x, m, c)` with `0 < c` and `n ≤ m`)
satisfying $\mathrm{ofReal}(g(y)) \le \sum_{q \in I} c_q \mathbf{1}_{B_{m_q}(x_q, e^{-m_q
\varepsilon})}(y)$ for all `y : X`. -/
noncomputable def neutralizedWeightedPremeasureFun (f : ℕ → X → X) (n : ℕ) (α ε : ℝ)
    (g : X → ℝ) : ℝ≥0∞ :=
  ⨅ (I : Set (ℕ × X × ℕ × ℝ)) (_ : I.Countable) (_ : ∀ q ∈ I, 0 < q.2.2.2 ∧ n ≤ q.2.2.1)
    (_ : ∀ y : X, ENNReal.ofReal (g y) ≤
      ∑' q : I, ENNReal.ofReal q.1.2.2.2 *
        (neutralizedBowenBall f q.1.2.2.1 q.1.2.1 ε).indicator 1 y),
    ∑' q : I, ENNReal.ofReal q.1.2.2.2 * ENNReal.ofReal (Real.exp (-α * (q.1.2.2.1 : ℝ)))
theorem neutralizedWeightedPremeasureFun_def (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) (g : X → ℝ) :
    neutralizedWeightedPremeasureFun f n α ε g =
      ⨅ (I : Set (ℕ × X × ℕ × ℝ)) (_ : I.Countable) (_ : ∀ q ∈ I, 0 < q.2.2.2 ∧ n ≤ q.2.2.1)
        (_ : ∀ y : X, ENNReal.ofReal (g y) ≤
          ∑' q : I, ENNReal.ofReal q.1.2.2.2 *
            (neutralizedBowenBall f q.1.2.2.1 q.1.2.1 ε).indicator 1 y),
        ∑' q : I,
          ENNReal.ofReal q.1.2.2.2 * ENNReal.ofReal (Real.exp (-α * (q.1.2.2.1 : ℝ))) := rfl
/-- Neutralized weighted Bowen Carathéodory premeasure
$\mathcal{W}_{f_{1,\infty}}(n, \alpha, \varepsilon, Z) =
\mathcal{W}_{f_{1,\infty}}(n, \alpha, \varepsilon, \mathbf{1}_Z)$. -/
noncomputable def neutralizedWeightedPremeasure (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) (Z : Set X) :
    ℝ≥0∞ :=
  neutralizedWeightedPremeasureFun f n α ε (Z.indicator 1)
theorem neutralizedWeightedPremeasure_def (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) (Z : Set X) :
    neutralizedWeightedPremeasure f n α ε Z =
      neutralizedWeightedPremeasureFun f n α ε (Z.indicator 1) := rfl
/-- Neutralized weighted Bowen Carathéodory measure
$\mathcal{W}_{f_{1,\infty}}(\alpha, \varepsilon, Z) =
\sup_{n \in \mathbb{N}} \mathcal{W}_{f_{1,\infty}}(n, \alpha, \varepsilon, Z)$. -/
noncomputable def neutralizedWeightedMeasure (f : ℕ → X → X) (α ε : ℝ) (Z : Set X) : ℝ≥0∞ :=
  ⨆ n : ℕ, neutralizedWeightedPremeasure f n α ε Z
theorem neutralizedWeightedMeasure_def (f : ℕ → X → X) (α ε : ℝ) (Z : Set X) :
    neutralizedWeightedMeasure f α ε Z = ⨆ n : ℕ, neutralizedWeightedPremeasure f n α ε Z := rfl
/-- Neutralized weighted Bowen scale entropy
$\mathcal{W}_{f_{1,\infty}}(\varepsilon, Z) =
\inf \{\alpha \ge 0 \mid \mathcal{W}_{f_{1,\infty}}(\alpha, \varepsilon, Z) = 0\}$. -/
noncomputable def neutralizedWeightedScaleEntropy (f : ℕ → X → X) (ε : ℝ) (Z : Set X) : ℝ≥0∞ :=
  ⨅ (α : ℝ≥0) (_ : neutralizedWeightedMeasure f (α : ℝ) ε Z = 0), (α : ℝ≥0∞)
theorem neutralizedWeightedScaleEntropy_def (f : ℕ → X → X) (ε : ℝ) (Z : Set X) :
    neutralizedWeightedScaleEntropy f ε Z =
      ⨅ (α : ℝ≥0) (_ : neutralizedWeightedMeasure f (α : ℝ) ε Z = 0), (α : ℝ≥0∞) := rfl
/-- Neutralized weighted Bowen topological entropy
$h_{\mathrm{top}}^{NWB}(f_{1,\infty}, Z) =
\inf_{\varepsilon > 0} \mathcal{W}_{f_{1,\infty}}(\varepsilon, Z)$. -/
noncomputable def neutralizedWeightedEntropy (f : ℕ → X → X) (Z : Set X) : ℝ≥0∞ :=
  ⨅ ε : {ε : ℝ // 0 < ε}, neutralizedWeightedScaleEntropy f ε.1 Z
theorem neutralizedWeightedEntropy_def (f : ℕ → X → X) (Z : Set X) :
    neutralizedWeightedEntropy f Z =
      ⨅ ε : {ε : ℝ // 0 < ε}, neutralizedWeightedScaleEntropy f ε.1 Z := rfl
/-- Universal countable-family upper bound on `neutralizedWeightedPremeasureFun` for any
countable index type `ι` (in any universe) and arbitrary weighted family `(x i, m i, c i)` with
`0 < c i` and `n ≤ m i`. -/
theorem neutralizedWeightedPremeasureFun_le_tsum {ι : Type*} [Countable ι]
    {f : ℕ → X → X} {n : ℕ} {α ε : ℝ} {g : X → ℝ} (x : ι → X) (m : ι → ℕ) (c : ι → ℝ)
    (hc : ∀ i, 0 < c i) (hm : ∀ i, n ≤ m i)
    (hcov : ∀ y : X, ENNReal.ofReal (g y) ≤
      ∑' i : ι, ENNReal.ofReal (c i) * (neutralizedBowenBall f (m i) (x i) ε).indicator 1 y) :
    neutralizedWeightedPremeasureFun f n α ε g ≤
      ∑' i : ι, ENNReal.ofReal (c i) * ENNReal.ofReal (Real.exp (-α * (m i : ℝ))) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  let φ : ι → ℕ × X × ℕ × ℝ := fun i ↦ (e i, x i, m i, c i)
  have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦ he (congrArg Prod.fst h)
  let eqv : ι ≃ Set.range φ := Equiv.ofInjective φ hφ_inj
  have hcnt : (Set.range φ).Countable := Set.countable_range φ
  have hcond : ∀ q ∈ Set.range φ, 0 < q.2.2.2 ∧ n ≤ q.2.2.1 := by
    rintro _ ⟨i, rfl⟩; exact ⟨hc i, hm i⟩
  have hcov' : ∀ y : X, ENNReal.ofReal (g y) ≤
      ∑' q : Set.range φ, ENNReal.ofReal q.1.2.2.2 *
        (neutralizedBowenBall f q.1.2.2.1 q.1.2.1 ε).indicator 1 y := fun y ↦
    (hcov y).trans_eq <| eqv.tsum_eq fun q : Set.range φ ↦
      ENNReal.ofReal q.1.2.2.2 * (neutralizedBowenBall f q.1.2.2.1 q.1.2.1 ε).indicator 1 y
  calc neutralizedWeightedPremeasureFun f n α ε g
      ≤ ∑' q : Set.range φ,
          ENNReal.ofReal q.1.2.2.2 * ENNReal.ofReal (Real.exp (-α * (q.1.2.2.1 : ℝ))) := by
        rw [neutralizedWeightedPremeasureFun_def]
        exact iInf_le_of_le (Set.range φ) (iInf_le_of_le hcnt (iInf₂_le hcond hcov'))
    _ = ∑' i : ι, ENNReal.ofReal (c i) * ENNReal.ofReal (Real.exp (-α * (m i : ℝ))) :=
        (eqv.tsum_eq fun q : Set.range φ ↦
          ENNReal.ofReal q.1.2.2.2 * ENNReal.ofReal (Real.exp (-α * (q.1.2.2.1 : ℝ)))).symm
/-- Universal countable-family upper bound on `neutralizedWeightedPremeasure` for any
countable index type `ι`. -/
theorem neutralizedWeightedPremeasure_le_tsum {ι : Type*} [Countable ι]
    {f : ℕ → X → X} {n : ℕ} {α ε : ℝ} {Z : Set X} (x : ι → X) (m : ι → ℕ) (c : ι → ℝ)
    (hc : ∀ i, 0 < c i) (hm : ∀ i, n ≤ m i)
    (hcov : ∀ y ∈ Z, (1 : ℝ≥0∞) ≤
      ∑' i : ι, ENNReal.ofReal (c i) * (neutralizedBowenBall f (m i) (x i) ε).indicator 1 y) :
    neutralizedWeightedPremeasure f n α ε Z ≤
      ∑' i : ι, ENNReal.ofReal (c i) * ENNReal.ofReal (Real.exp (-α * (m i : ℝ))) := by
  refine neutralizedWeightedPremeasureFun_le_tsum x m c hc hm fun y ↦ ?_
  by_cases hy : y ∈ Z
  · simpa [Set.indicator_of_mem hy] using hcov y hy
  · simp [Set.indicator_of_notMem hy]
/-- When `g y ≤ 0` everywhere, `neutralizedWeightedPremeasureFun` vanishes. -/
theorem neutralizedWeightedPremeasureFun_eq_zero_of_nonpos {f : ℕ → X → X} {n : ℕ} {α ε : ℝ}
    {g : X → ℝ} (hg : ∀ y, g y ≤ 0) :
    neutralizedWeightedPremeasureFun f n α ε g = 0 := by
  refine nonpos_iff_eq_zero.mp <|
    (neutralizedWeightedPremeasureFun_le_tsum (ι := Empty)
      Empty.elim Empty.elim Empty.elim (fun i ↦ i.elim) (fun i ↦ i.elim)
      (fun y ↦ ?_)).trans_eq (by simp)
  rw [ENNReal.ofReal_of_nonpos (hg y)]
  exact zero_le
@[simp] theorem neutralizedWeightedPremeasure_empty (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) :
    neutralizedWeightedPremeasure f n α ε ∅ = 0 :=
  neutralizedWeightedPremeasureFun_eq_zero_of_nonpos fun _ ↦ by simp
@[simp] theorem neutralizedWeightedMeasure_empty (f : ℕ → X → X) (α ε : ℝ) :
    neutralizedWeightedMeasure f α ε ∅ = 0 := by simp [neutralizedWeightedMeasure_def]
@[simp] theorem neutralizedWeightedScaleEntropy_empty (f : ℕ → X → X) (ε : ℝ) :
    neutralizedWeightedScaleEntropy f ε ∅ = 0 :=
  nonpos_iff_eq_zero.mp (iInf₂_le (0 : ℝ≥0) (neutralizedWeightedMeasure_empty f 0 ε))
@[simp] theorem neutralizedWeightedEntropy_empty (f : ℕ → X → X) :
    neutralizedWeightedEntropy f (∅ : Set X) = 0 := by simp [neutralizedWeightedEntropy_def]
/-- Pointwise monotonicity of `neutralizedWeightedPremeasureFun` in `g : X → ℝ`. -/
theorem neutralizedWeightedPremeasureFun_mono_fun {f : ℕ → X → X} {n : ℕ} {α ε : ℝ}
    {g₁ g₂ : X → ℝ} (hg : ∀ y, g₁ y ≤ g₂ y) :
    neutralizedWeightedPremeasureFun f n α ε g₁ ≤
      neutralizedWeightedPremeasureFun f n α ε g₂ :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hcov ↦
    ⟨fun y ↦ (ENNReal.ofReal_le_ofReal (hg y)).trans (hcov y), le_rfl⟩
/-- Monotonicity of `neutralizedWeightedPremeasureFun` in the minimal horizon `n`. -/
theorem neutralizedWeightedPremeasureFun_monotone_horizon (f : ℕ → X → X) (α ε : ℝ) (g : X → ℝ) :
    Monotone fun n ↦ neutralizedWeightedPremeasureFun f n α ε g := fun _ _ hmn ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hcond ↦
    ⟨fun q hq ↦ ⟨(hcond q hq).1, hmn.trans (hcond q hq).2⟩, le_rfl⟩
/-- Monotonicity of `neutralizedWeightedPremeasure` in the minimal horizon `n`. -/
theorem neutralizedWeightedPremeasure_monotone_horizon (f : ℕ → X → X) (α ε : ℝ) (Z : Set X) :
    Monotone fun n ↦ neutralizedWeightedPremeasure f n α ε Z :=
  neutralizedWeightedPremeasureFun_monotone_horizon f α ε (Z.indicator 1)
/-- Limit characterization
`neutralizedWeightedPremeasure f n α ε Z → neutralizedWeightedMeasure f α ε Z` as `n → ∞`. -/
theorem tendsto_neutralizedWeightedPremeasure (f : ℕ → X → X) (α ε : ℝ) (Z : Set X) :
    Tendsto (fun n ↦ neutralizedWeightedPremeasure f n α ε Z) atTop
      (𝓝 (neutralizedWeightedMeasure f α ε Z)) :=
  tendsto_atTop_iSup (neutralizedWeightedPremeasure_monotone_horizon f α ε Z)
/-- Subset monotonicity of `neutralizedWeightedPremeasure` in `Z`. -/
theorem neutralizedWeightedPremeasure_mono_subset {f : ℕ → X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (n : ℕ) (α ε : ℝ) :
    neutralizedWeightedPremeasure f n α ε Z₁ ≤ neutralizedWeightedPremeasure f n α ε Z₂ :=
  neutralizedWeightedPremeasureFun_mono_fun fun y ↦
    Set.indicator_le_indicator_of_subset hZ (fun _ ↦ zero_le_one) y
/-- Subset monotonicity of `neutralizedWeightedMeasure` in `Z`. -/
theorem neutralizedWeightedMeasure_mono_subset {f : ℕ → X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (α ε : ℝ) : neutralizedWeightedMeasure f α ε Z₁ ≤ neutralizedWeightedMeasure f α ε Z₂ :=
  iSup_mono fun n ↦ neutralizedWeightedPremeasure_mono_subset hZ n α ε
/-- Subset monotonicity of `neutralizedWeightedScaleEntropy` in `Z`. -/
theorem neutralizedWeightedScaleEntropy_mono_subset {f : ℕ → X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (ε : ℝ) : neutralizedWeightedScaleEntropy f ε Z₁ ≤ neutralizedWeightedScaleEntropy f ε Z₂ :=
  carathThreshold_mono fun α ↦ neutralizedWeightedMeasure_mono_subset hZ (α : ℝ) ε
/-- Subset monotonicity of `neutralizedWeightedEntropy` in `Z`. -/
theorem neutralizedWeightedEntropy_mono_subset {f : ℕ → X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) :
    neutralizedWeightedEntropy f Z₁ ≤ neutralizedWeightedEntropy f Z₂ :=
  iInf_mono fun ε ↦ neutralizedWeightedScaleEntropy_mono_subset hZ ε.1
/-- Antitonicity of `neutralizedWeightedPremeasureFun` in the exponent `α`. -/
theorem neutralizedWeightedPremeasureFun_anti_exp (f : ℕ → X → X) (n : ℕ) (ε : ℝ) (g : X → ℝ) :
    Antitone fun α ↦ neutralizedWeightedPremeasureFun f n α ε g := fun _ _ hα ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    tsum_le_tsum fun q ↦ mul_le_mul_right (carathExpWeight_anti_exp hα q.1.2.2.1) _
/-- Antitonicity of `neutralizedWeightedPremeasure` in the exponent `α`. -/
theorem neutralizedWeightedPremeasure_anti_exp (f : ℕ → X → X) (n : ℕ) (ε : ℝ) (Z : Set X) :
    Antitone fun α ↦ neutralizedWeightedPremeasure f n α ε Z :=
  neutralizedWeightedPremeasureFun_anti_exp f n ε (Z.indicator 1)
/-- Antitonicity of `neutralizedWeightedMeasure` in the exponent `α`. -/
theorem neutralizedWeightedMeasure_anti_exp (f : ℕ → X → X) (ε : ℝ) (Z : Set X) :
    Antitone fun α ↦ neutralizedWeightedMeasure f α ε Z := fun _ _ hα ↦
  iSup_mono fun n ↦ neutralizedWeightedPremeasure_anti_exp f n ε Z hα
/-- Monotonicity of `neutralizedWeightedPremeasureFun` in the scale parameter `ε`. -/
theorem neutralizedWeightedPremeasureFun_mono_eps (f : ℕ → X → X) (n : ℕ) (α : ℝ) (g : X → ℝ) :
    Monotone fun ε ↦ neutralizedWeightedPremeasureFun f n α ε g := fun _ _ hε ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hcov ↦
    ⟨fun y ↦ (hcov y).trans <| tsum_le_tsum fun _ ↦ mul_le_mul_right
      (Set.indicator_le_indicator_of_subset (neutralizedBowenBall_anti_eps hε)
        (fun _ ↦ zero_le) y) _,
      le_rfl⟩
/-- Monotonicity of `neutralizedWeightedPremeasure` in the scale parameter `ε`. -/
theorem neutralizedWeightedPremeasure_mono_eps (f : ℕ → X → X) (n : ℕ) (α : ℝ) (Z : Set X) :
    Monotone fun ε ↦ neutralizedWeightedPremeasure f n α ε Z :=
  neutralizedWeightedPremeasureFun_mono_eps f n α (Z.indicator 1)
/-- Monotonicity of `neutralizedWeightedMeasure` in the scale parameter `ε`. -/
theorem neutralizedWeightedMeasure_mono_eps (f : ℕ → X → X) (α : ℝ) (Z : Set X) :
    Monotone fun ε ↦ neutralizedWeightedMeasure f α ε Z := fun _ _ hε ↦
  iSup_mono fun n ↦ neutralizedWeightedPremeasure_mono_eps f n α Z hε
/-- Monotonicity of `neutralizedWeightedScaleEntropy` in the scale parameter `ε`. -/
theorem neutralizedWeightedScaleEntropy_mono_eps (f : ℕ → X → X) (Z : Set X) :
    Monotone fun ε ↦ neutralizedWeightedScaleEntropy f ε Z := fun _ _ hε ↦
  carathThreshold_mono fun α ↦ neutralizedWeightedMeasure_mono_eps f (α : ℝ) Z hε
private lemma neutralizedWeightedPremeasure_scale_exp (f : ℕ → X → X) (ε : ℝ) (Z : Set X)
    (n : ℕ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    neutralizedWeightedPremeasure f n α₂ ε Z ≤
      ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) *
        neutralizedWeightedPremeasure f n α₁ ε Z := by
  have hc0 : ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) ≠ 0 :=
    carathExpWeight_ne_zero (α₂ - α₁) n
  rw [neutralizedWeightedPremeasure_def, neutralizedWeightedPremeasure_def,
    mul_comm, ← ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top]
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hcond ↦ le_iInf fun hcov ↦ ?_
  rw [ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, mul_comm, ← ENNReal.tsum_mul_left,
    neutralizedWeightedPremeasureFun_def]
  refine (iInf_le_of_le I (iInf_le_of_le hI (iInf₂_le hcond hcov))).trans (tsum_le_tsum fun q ↦ ?_)
  have hle := carathExpWeight_le_factor_mul hα (hcond q.1 q.2).2
  change _ ≤ ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) * (_ * carathExpWeight α₁ q.1.2.2.1)
  calc ENNReal.ofReal q.1.2.2.2 * carathExpWeight α₂ q.1.2.2.1
      ≤ ENNReal.ofReal q.1.2.2.2 *
          (ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) * carathExpWeight α₁ q.1.2.2.1) :=
        mul_le_mul_right hle _
    _ = ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) *
          (ENNReal.ofReal q.1.2.2.2 * carathExpWeight α₁ q.1.2.2.1) := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal q.1.2.2.2), mul_assoc]
/-- Carathéodory jump property for `neutralizedWeightedMeasure`: if `α₁ < α₂` and
`neutralizedWeightedMeasure f α₁ ε Z < ⊤`, then `neutralizedWeightedMeasure f α₂ ε Z = 0`. -/
theorem neutralizedWeightedMeasure_eq_zero_of_lt_top {f : ℕ → X → X} {α₁ α₂ ε : ℝ} {Z : Set X}
    (hα : α₁ < α₂) (hfin : neutralizedWeightedMeasure f α₁ ε Z < ⊤) :
    neutralizedWeightedMeasure f α₂ ε Z = 0 :=
  carathMeasure_eq_zero_of_lt_top (fun α ↦ neutralizedWeightedPremeasure_monotone_horizon f α ε Z)
    (neutralizedWeightedPremeasure_scale_exp f ε Z) hα hfin
/-- For nonempty `Z` and `α ≤ 0`, `1 ≤ neutralizedWeightedMeasure f α ε Z`. -/
theorem one_le_neutralizedWeightedMeasure_of_nonpos {f : ℕ → X → X} {Z : Set X} (hZ : Z.Nonempty)
    {α : ℝ} (hα : α ≤ 0) (ε : ℝ) : 1 ≤ neutralizedWeightedMeasure f α ε Z := by
  refine le_iSup_of_le 0 <| le_iInf fun I ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
  obtain ⟨z, hz⟩ := hZ
  have hz1 : (1 : ℝ≥0∞) ≤ ∑' q : I, ENNReal.ofReal q.1.2.2.2 *
      (neutralizedBowenBall f q.1.2.2.1 q.1.2.1 ε).indicator 1 z := by
    simpa [Set.indicator_of_mem hz] using hcov z
  refine hz1.trans (tsum_le_tsum fun q ↦ mul_le_mul_right ?_ _)
  have hind : (neutralizedBowenBall f q.1.2.2.1 q.1.2.1 ε).indicator (1 : X → ℝ≥0∞) z ≤ 1 := by
    by_cases hmem : z ∈ neutralizedBowenBall f q.1.2.2.1 q.1.2.1 ε <;> simp [hmem]
  have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-α * (q.1.2.2.1 : ℝ))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp
      (mul_nonneg (neg_nonneg.mpr hα) q.1.2.2.1.cast_nonneg))
  exact hind.trans hexp
/-- For nonempty `Z` and strictly negative `α < 0`, `neutralizedWeightedMeasure f α ε Z = ⊤`. -/
theorem neutralizedWeightedMeasure_eq_top_of_neg {f : ℕ → X → X} {Z : Set X} (hZ : Z.Nonempty)
    {α : ℝ} (hα : α < 0) (ε : ℝ) : neutralizedWeightedMeasure f α ε Z = ⊤ :=
  carathMeasure_eq_top_of_neg
    (fun hlt hfin ↦ neutralizedWeightedMeasure_eq_zero_of_lt_top hlt hfin)
    (one_le_neutralizedWeightedMeasure_of_nonpos hZ le_rfl ε) hα
/-- Above the critical threshold `neutralizedWeightedScaleEntropy f ε Z < α`, the neutralized
weighted Bowen measure vanishes. -/
theorem neutralizedWeightedMeasure_eq_zero_of_lt {f : ℕ → X → X} {ε : ℝ} {Z : Set X} {α : ℝ≥0}
    (hα : neutralizedWeightedScaleEntropy f ε Z < (α : ℝ≥0∞)) :
    neutralizedWeightedMeasure f (α : ℝ) ε Z = 0 :=
  carathMeasure_eq_zero_of_lt (neutralizedWeightedMeasure_anti_exp f ε Z) hα
/-- Below the critical threshold `α < neutralizedWeightedScaleEntropy f ε Z`, the neutralized
weighted Bowen measure equals `⊤`. -/
theorem neutralizedWeightedMeasure_eq_top_of_lt {f : ℕ → X → X} {ε : ℝ} {Z : Set X} {α : ℝ≥0}
    (hα : (α : ℝ≥0∞) < neutralizedWeightedScaleEntropy f ε Z) :
    neutralizedWeightedMeasure f (α : ℝ) ε Z = ⊤ :=
  carathMeasure_eq_top_of_lt
    (fun hlt hfin ↦ neutralizedWeightedMeasure_eq_zero_of_lt_top hlt hfin) hα
/-- Critical-value supremum characterization in `EReal` for nonempty `Z`:
`(neutralizedWeightedScaleEntropy f ε Z : EReal) = ⨆ (α : ℝ) (_ : W(α, ε, Z) = ⊤), (α : EReal)`. -/
theorem neutralizedWeightedScaleEntropy_ereal_eq_iSup_eq_top (f : ℕ → X → X) (ε : ℝ) {Z : Set X}
    (hZ : Z.Nonempty) :
    (neutralizedWeightedScaleEntropy f ε Z : EReal) =
      ⨆ (α : ℝ) (_ : neutralizedWeightedMeasure f α ε Z = ⊤), (α : EReal) :=
  carathCritical_ereal_eq_iSup_eq_top (neutralizedWeightedMeasure_anti_exp f ε Z)
    (fun hlt hfin ↦ neutralizedWeightedMeasure_eq_zero_of_lt_top hlt hfin)
    (fun hlt ↦ neutralizedWeightedMeasure_eq_top_of_neg hZ hlt ε)
/-- Critical-value infimum characterization in `EReal` for nonempty `Z`:
`(neutralizedWeightedScaleEntropy f ε Z : EReal) = ⨅ (α : ℝ) (_ : W(α, ε, Z) = 0), (α : EReal)`. -/
theorem neutralizedWeightedScaleEntropy_ereal_eq_iInf_eq_zero (f : ℕ → X → X) (ε : ℝ) {Z : Set X}
    (hZ : Z.Nonempty) :
    (neutralizedWeightedScaleEntropy f ε Z : EReal) =
      ⨅ (α : ℝ) (_ : neutralizedWeightedMeasure f α ε Z = 0), (α : EReal) :=
  carathCritical_ereal_eq_iInf_eq_zero fun hlt ↦
    neutralizedWeightedMeasure_eq_top_of_neg hZ hlt ε
/-- Bounded-infimum formula for `neutralizedWeightedEntropy` over `0 < ε`. -/
theorem neutralizedWeightedEntropy_eq_biInf (f : ℕ → X → X) (Z : Set X) :
    neutralizedWeightedEntropy f Z =
      ⨅ (ε : ℝ) (_ : 0 < ε), neutralizedWeightedScaleEntropy f ε Z :=
  iInf_subtype
/-- Lower bound `neutralizedWeightedEntropy f Z ≤ neutralizedWeightedScaleEntropy f ε Z` for
`0 < ε`. -/
theorem neutralizedWeightedEntropy_le_scaleEntropy (f : ℕ → X → X) (Z : Set X) {ε : ℝ}
    (hε : 0 < ε) :
    neutralizedWeightedEntropy f Z ≤ neutralizedWeightedScaleEntropy f ε Z :=
  iInf_le (fun δ : {ε : ℝ // 0 < ε} ↦ neutralizedWeightedScaleEntropy f δ.1 Z) ⟨ε, hε⟩
/-- Right-hand limit characterization
`lim_{ε → 0⁺} neutralizedWeightedScaleEntropy f ε Z = neutralizedWeightedEntropy f Z`. -/
theorem tendsto_neutralizedWeightedScaleEntropy (f : ℕ → X → X) (Z : Set X) :
    Tendsto (fun ε : ℝ ↦ neutralizedWeightedScaleEntropy f ε Z) (𝓝[>] 0)
      (𝓝 (neutralizedWeightedEntropy f Z)) :=
  tendsto_nhdsGT_zero_biInf (neutralizedWeightedScaleEntropy_mono_eps f Z)

end NeutralizedWeightedEntropy

/-! ## Section 5: Lower Neutralized Brin–Katok Local Entropy -/

section LowerNeutralizedBrinKatok

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Pointwise lower neutralized Brin–Katok local entropy
$\underline{h}_\mu^{NBK}(f_{1,\infty}, \varepsilon, x) =
\liminf_{n \to \infty} \frac{-\log \mu(B_n(x, \exp(-n \varepsilon)))}{n}$ in `ℝ≥0∞`. -/
noncomputable def lowerNeutralizedBrinKatokPointwise (f : ℕ → X → X) (μ : Measure X) (ε : ℝ)
    (x : X) : ℝ≥0∞ :=
  liminf (fun n : ℕ ↦ (-ENNReal.log (μ (neutralizedBowenBall f n x ε))).toENNReal / (n : ℝ≥0∞))
    atTop
theorem lowerNeutralizedBrinKatokPointwise_def (f : ℕ → X → X) (μ : Measure X) (ε : ℝ) (x : X) :
    lowerNeutralizedBrinKatokPointwise f μ ε x =
      liminf
        (fun n : ℕ ↦ (-ENNReal.log (μ (neutralizedBowenBall f n x ε))).toENNReal / (n : ℝ≥0∞))
        atTop := rfl
/-- Scale-`ε` lower neutralized Brin–Katok local entropy
$\underline{h}_\mu^{NBK}(f_{1,\infty}, \varepsilon) =
\int_X \underline{h}_\mu^{NBK}(f_{1,\infty}, \varepsilon, x) \, d\mu(x)$. -/
noncomputable def lowerNeutralizedBrinKatokScaleEntropy (f : ℕ → X → X) (μ : Measure X)
    (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, lowerNeutralizedBrinKatokPointwise f μ ε x ∂μ
theorem lowerNeutralizedBrinKatokScaleEntropy_def (f : ℕ → X → X) (μ : Measure X) (ε : ℝ) :
    lowerNeutralizedBrinKatokScaleEntropy f μ ε =
      ∫⁻ x, lowerNeutralizedBrinKatokPointwise f μ ε x ∂μ := rfl
/-- Lower neutralized Brin–Katok local entropy
$\underline{h}_\mu^{NBK}(f_{1,\infty}) =
\inf_{\varepsilon > 0} \underline{h}_\mu^{NBK}(f_{1,\infty}, \varepsilon)$. -/
noncomputable def lowerNeutralizedBrinKatokEntropy (f : ℕ → X → X) (μ : Measure X) : ℝ≥0∞ :=
  ⨅ ε : {ε : ℝ // 0 < ε}, lowerNeutralizedBrinKatokScaleEntropy f μ ε.1
theorem lowerNeutralizedBrinKatokEntropy_def (f : ℕ → X → X) (μ : Measure X) :
    lowerNeutralizedBrinKatokEntropy f μ =
      ⨅ ε : {ε : ℝ // 0 < ε}, lowerNeutralizedBrinKatokScaleEntropy f μ ε.1 := rfl
/-- When all maps `f k` are continuous, the strict superlevel set
`{x : X | t < μ (nonautonBowenBall f i n x r)}` is open for every `t : ℝ≥0∞`. -/
theorem isOpen_setOf_lt_measure_nonautonBowenBall {f : ℕ → X → X} (hf : ∀ k, Continuous (f k))
    (μ : Measure X) (i n : ℕ) (r : ℝ) (t : ℝ≥0∞) :
    IsOpen {x : X | t < μ (nonautonBowenBall f i n x r)} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hmono : Monotone fun m : ℕ ↦ nonautonBowenBall f i n x (r - 1 / ((m : ℝ) + 1)) :=
    fun m₁ m₂ hm ↦ nonautonBowenBall_mono_radius <| sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)) r
  have hunion : (⋃ m : ℕ, nonautonBowenBall f i n x (r - 1 / ((m : ℝ) + 1))) =
      nonautonBowenBall f i n x r := by
    apply Subset.antisymm
    · refine iUnion_subset fun m ↦ nonautonBowenBall_mono_radius ?_
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · intro y hy
      cases n with
      | zero => exact mem_iUnion.mpr ⟨0, by simp⟩
      | succ k =>
        rw [mem_nonautonBowenBall_iff_nonautonBowenDist_lt (Nat.succ_pos k)] at hy
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
        refine mem_iUnion.mpr ⟨m, ?_⟩
        rw [mem_nonautonBowenBall_iff_nonautonBowenDist_lt (Nat.succ_pos k)]
        linarith
  have hsup : μ (nonautonBowenBall f i n x r) =
      ⨆ m : ℕ, μ (nonautonBowenBall f i n x (r - 1 / ((m : ℝ) + 1))) := by
    rw [← hunion, hmono.measure_iUnion]
  rw [Set.mem_ofPred_eq, hsup, lt_iSup_iff] at hx
  obtain ⟨m, hm⟩ := hx
  set δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨nonautonBowenBall f i n x δ, ?_, isOpen_nonautonBowenBall hf i n x δ,
    self_mem_nonautonBowenBall hδ⟩
  intro x' hx'
  have hsub : nonautonBowenBall f i n x (r - δ) ⊆ nonautonBowenBall f i n x' r := fun z hz j hj ↦ by
    linarith [hx' j hj, hz j hj,
      dist_triangle_left (nonautonIter f i j x') (nonautonIter f i j z) (nonautonIter f i j x)]
  exact hm.trans_le (measure_mono hsub)
/-- When all maps `f k` are continuous, the strict superlevel set
`{x : X | t < μ (neutralizedBowenBall f n x ε)}` is open for every `t : ℝ≥0∞`. -/
theorem isOpen_setOf_lt_measure_neutralizedBowenBall {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) (μ : Measure X) (n : ℕ) (ε : ℝ) (t : ℝ≥0∞) :
    IsOpen {x : X | t < μ (neutralizedBowenBall f n x ε)} :=
  isOpen_setOf_lt_measure_nonautonBowenBall hf μ 0 n (Real.exp (-(n : ℝ) * ε)) t
/-- When all maps `f k` are continuous, `x ↦ μ (neutralizedBowenBall f n x ε)` is lower
semicontinuous. -/
theorem lowerSemicontinuous_measure_neutralizedBowenBall {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) (μ : Measure X) (n : ℕ) (ε : ℝ) :
    LowerSemicontinuous fun x : X ↦ μ (neutralizedBowenBall f n x ε) :=
  lowerSemicontinuous_iff_isOpen_preimage.mpr fun t ↦
    isOpen_setOf_lt_measure_neutralizedBowenBall hf μ n ε t
variable [OpensMeasurableSpace X] in
/-- Borel measurability of `x ↦ μ (neutralizedBowenBall f n x ε)` when all maps `f k` are
continuous. -/
theorem measurable_measure_neutralizedBowenBall {f : ℕ → X → X} (hf : ∀ k, Continuous (f k))
    (μ : Measure X) (n : ℕ) (ε : ℝ) :
    Measurable fun x : X ↦ μ (neutralizedBowenBall f n x ε) :=
  (lowerSemicontinuous_measure_neutralizedBowenBall hf μ n ε).measurable
variable [OpensMeasurableSpace X] in
/-- Borel measurability of `x ↦ lowerNeutralizedBrinKatokPointwise f μ ε x` when all maps `f k` are
continuous. -/
theorem measurable_lowerNeutralizedBrinKatokPointwise {f : ℕ → X → X} (hf : ∀ k, Continuous (f k))
    (μ : Measure X) (ε : ℝ) :
    Measurable fun x : X ↦ lowerNeutralizedBrinKatokPointwise f μ ε x := by
  refine Measurable.liminf fun n ↦ ?_
  have hanti : Antitone fun u : ℝ≥0∞ ↦ (-ENNReal.log u).toENNReal / (n : ℝ≥0∞) := fun _ _ hu ↦
    ENNReal.div_le_div_right
      (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone hu)))
      (n : ℝ≥0∞)
  exact hanti.measurable.comp (measurable_measure_neutralizedBowenBall hf μ n ε)
/-- Monotonicity of `lowerNeutralizedBrinKatokPointwise` in the scale parameter `ε`. -/
theorem lowerNeutralizedBrinKatokPointwise_mono_eps (f : ℕ → X → X) (μ : Measure X)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : X) :
    lowerNeutralizedBrinKatokPointwise f μ ε₁ x ≤
      lowerNeutralizedBrinKatokPointwise f μ ε₂ x := by
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ENNReal.div_le_div_right ?_ (n : ℝ≥0∞))
  exact EReal.toENNReal_le_toENNReal <| EReal.neg_le_neg_iff.mpr <| ENNReal.log_monotone <|
    measure_mono (neutralizedBowenBall_anti_eps hε)
/-- Monotonicity of `lowerNeutralizedBrinKatokScaleEntropy` in the scale parameter `ε`. -/
theorem lowerNeutralizedBrinKatokScaleEntropy_mono_eps (f : ℕ → X → X) (μ : Measure X) :
    Monotone fun ε ↦ lowerNeutralizedBrinKatokScaleEntropy f μ ε := fun _ _ hε ↦
  lintegral_mono fun x ↦ lowerNeutralizedBrinKatokPointwise_mono_eps f μ hε x
/-- Bounded-infimum formula for `lowerNeutralizedBrinKatokEntropy` over `0 < ε`. -/
theorem lowerNeutralizedBrinKatokEntropy_eq_biInf (f : ℕ → X → X) (μ : Measure X) :
    lowerNeutralizedBrinKatokEntropy f μ =
      ⨅ (ε : ℝ) (_ : 0 < ε), lowerNeutralizedBrinKatokScaleEntropy f μ ε :=
  iInf_subtype
/-- Lower bound
`lowerNeutralizedBrinKatokEntropy f μ ≤ lowerNeutralizedBrinKatokScaleEntropy f μ ε` for `0 < ε`. -/
theorem lowerNeutralizedBrinKatokEntropy_le_scaleEntropy (f : ℕ → X → X) (μ : Measure X) {ε : ℝ}
    (hε : 0 < ε) :
    lowerNeutralizedBrinKatokEntropy f μ ≤ lowerNeutralizedBrinKatokScaleEntropy f μ ε :=
  iInf_le (fun δ : {ε : ℝ // 0 < ε} ↦ lowerNeutralizedBrinKatokScaleEntropy f μ δ.1) ⟨ε, hε⟩
/-- Right-hand limit characterization
`lim_{ε → 0⁺} lowerNeutralizedBrinKatokScaleEntropy f μ ε =
lowerNeutralizedBrinKatokEntropy f μ`. -/
theorem tendsto_lowerNeutralizedBrinKatokScaleEntropy (f : ℕ → X → X) (μ : Measure X) :
    Tendsto (fun ε : ℝ ↦ lowerNeutralizedBrinKatokScaleEntropy f μ ε) (𝓝[>] 0)
      (𝓝 (lowerNeutralizedBrinKatokEntropy f μ)) :=
  tendsto_nhdsGT_zero_biInf (lowerNeutralizedBrinKatokScaleEntropy_mono_eps f μ)

end LowerNeutralizedBrinKatok

/-! ## Section 6: Neutralized Katok Entropy -/

section NeutralizedKatokEntropy

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Neutralized Katok Carathéodory premeasure
$\Lambda_{f_{1,\infty}}(n, \alpha, \varepsilon, \mu, \delta)$: infimum of
$\sum_{(x, m) \in I} \exp(-\alpha m)$ over countable families `I ⊆ X × ℕ` with `n ≤ m` whose
neutralized Bowen balls have union of `μ`-measure strictly greater than `ENNReal.ofReal (1 - δ)`. -/
noncomputable def neutralizedKatokPremeasure (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) (μ : Measure X)
    (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (I : Set (X × ℕ)) (_ : I.Countable) (_ : ∀ p ∈ I, n ≤ p.2)
    (_ : ENNReal.ofReal (1 - δ) < μ (⋃ p ∈ I, neutralizedBowenBall f p.2 p.1 ε)),
      ∑' p : I, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ)))
theorem neutralizedKatokPremeasure_def (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) (μ : Measure X)
    (δ : ℝ) :
    neutralizedKatokPremeasure f n α ε μ δ =
      ⨅ (I : Set (X × ℕ)) (_ : I.Countable) (_ : ∀ p ∈ I, n ≤ p.2)
        (_ : ENNReal.ofReal (1 - δ) < μ (⋃ p ∈ I, neutralizedBowenBall f p.2 p.1 ε)),
          ∑' p : I, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) := rfl
/-- Neutralized Katok Carathéodory measure
$\Lambda_{f_{1,\infty}}(\alpha, \varepsilon, \mu, \delta) =
\sup_{n \in \mathbb{N}} \Lambda_{f_{1,\infty}}(n, \alpha, \varepsilon, \mu, \delta)$. -/
noncomputable def neutralizedKatokMeasure (f : ℕ → X → X) (α ε : ℝ) (μ : Measure X) (δ : ℝ) :
    ℝ≥0∞ :=
  ⨆ n : ℕ, neutralizedKatokPremeasure f n α ε μ δ
theorem neutralizedKatokMeasure_def (f : ℕ → X → X) (α ε : ℝ) (μ : Measure X) (δ : ℝ) :
    neutralizedKatokMeasure f α ε μ δ = ⨆ n : ℕ, neutralizedKatokPremeasure f n α ε μ δ := rfl
/-- Neutralized Katok `(ε, δ)`-threshold entropy
$\Lambda_{f_{1,\infty}}(\varepsilon, \mu, \delta) =
\inf \{\alpha \ge 0 \mid \Lambda_{f_{1,\infty}}(\alpha, \varepsilon, \mu, \delta) = 0\}$. -/
noncomputable def neutralizedKatokDeltaEntropy (f : ℕ → X → X) (ε : ℝ) (μ : Measure X) (δ : ℝ) :
    ℝ≥0∞ :=
  ⨅ (α : ℝ≥0) (_ : neutralizedKatokMeasure f (α : ℝ) ε μ δ = 0), (α : ℝ≥0∞)
theorem neutralizedKatokDeltaEntropy_def (f : ℕ → X → X) (ε : ℝ) (μ : Measure X) (δ : ℝ) :
    neutralizedKatokDeltaEntropy f ε μ δ =
      ⨅ (α : ℝ≥0) (_ : neutralizedKatokMeasure f (α : ℝ) ε μ δ = 0), (α : ℝ≥0∞) := rfl
/-- Scale-`ε` neutralized Katok entropy
$h_\mu^{NK}(f_{1,\infty}, \varepsilon) =
\sup_{0 < \delta < 1} \Lambda_{f_{1,\infty}}(\varepsilon, \mu, \delta)$. -/
noncomputable def neutralizedKatokScaleEntropy (f : ℕ → X → X) (μ : Measure X) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ δ : {δ : ℝ // 0 < δ ∧ δ < 1}, neutralizedKatokDeltaEntropy f ε μ δ.1
theorem neutralizedKatokScaleEntropy_def (f : ℕ → X → X) (μ : Measure X) (ε : ℝ) :
    neutralizedKatokScaleEntropy f μ ε =
      ⨆ δ : {δ : ℝ // 0 < δ ∧ δ < 1}, neutralizedKatokDeltaEntropy f ε μ δ.1 := rfl
/-- Neutralized Katok entropy
$h_\mu^{NK}(f_{1,\infty}) = \inf_{\varepsilon > 0} h_\mu^{NK}(f_{1,\infty}, \varepsilon)$. -/
noncomputable def neutralizedKatokEntropy (f : ℕ → X → X) (μ : Measure X) : ℝ≥0∞ :=
  ⨅ ε : {ε : ℝ // 0 < ε}, neutralizedKatokScaleEntropy f μ ε.1
theorem neutralizedKatokEntropy_def (f : ℕ → X → X) (μ : Measure X) :
    neutralizedKatokEntropy f μ =
      ⨅ ε : {ε : ℝ // 0 < ε}, neutralizedKatokScaleEntropy f μ ε.1 := rfl
/-- Upper bound on `neutralizedKatokPremeasure` from any countable admissible cover. -/
theorem neutralizedKatokPremeasure_le_tsum {f : ℕ → X → X} {n : ℕ} {α ε : ℝ} {μ : Measure X}
    {δ : ℝ} {I : Set (X × ℕ)} (hI : I.Countable) (hn : ∀ p ∈ I, n ≤ p.2)
    (hcov : ENNReal.ofReal (1 - δ) < μ (⋃ p ∈ I, neutralizedBowenBall f p.2 p.1 ε)) :
    neutralizedKatokPremeasure f n α ε μ δ ≤
      ∑' p : I, ENNReal.ofReal (Real.exp (-α * (p.1.2 : ℝ))) :=
  iInf_le_of_le I (iInf_le_of_le hI (iInf₂_le hn hcov))
/-- Monotonicity of `neutralizedKatokPremeasure` in the minimal horizon `n`. -/
theorem neutralizedKatokPremeasure_monotone_horizon (f : ℕ → X → X) (α ε : ℝ) (μ : Measure X)
    (δ : ℝ) : Monotone fun n ↦ neutralizedKatokPremeasure f n α ε μ δ := fun _ _ hmn ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hn ↦
    ⟨fun p hp ↦ hmn.trans (hn p hp), le_rfl⟩
/-- Limit characterization
`neutralizedKatokPremeasure f n α ε μ δ → neutralizedKatokMeasure f α ε μ δ` as `n → ∞`. -/
theorem tendsto_neutralizedKatokPremeasure (f : ℕ → X → X) (α ε : ℝ) (μ : Measure X) (δ : ℝ) :
    Tendsto (fun n ↦ neutralizedKatokPremeasure f n α ε μ δ) atTop
      (𝓝 (neutralizedKatokMeasure f α ε μ δ)) :=
  tendsto_atTop_iSup (neutralizedKatokPremeasure_monotone_horizon f α ε μ δ)
/-- Antitonicity of `neutralizedKatokPremeasure` in the exponent `α`. -/
theorem neutralizedKatokPremeasure_anti_exp (f : ℕ → X → X) (n : ℕ) (ε : ℝ) (μ : Measure X)
    (δ : ℝ) : Antitone fun α ↦ neutralizedKatokPremeasure f n α ε μ δ := fun _ _ hα ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    tsum_le_tsum fun p ↦ carathExpWeight_anti_exp hα p.1.2
/-- Antitonicity of `neutralizedKatokMeasure` in the exponent `α`. -/
theorem neutralizedKatokMeasure_anti_exp (f : ℕ → X → X) (ε : ℝ) (μ : Measure X) (δ : ℝ) :
    Antitone fun α ↦ neutralizedKatokMeasure f α ε μ δ := fun _ _ hα ↦
  iSup_mono fun n ↦ neutralizedKatokPremeasure_anti_exp f n ε μ δ hα
/-- Monotonicity of `neutralizedKatokPremeasure` in the scale parameter `ε`. -/
theorem neutralizedKatokPremeasure_mono_eps (f : ℕ → X → X) (n : ℕ) (α : ℝ) (μ : Measure X)
    (δ : ℝ) : Monotone fun ε ↦ neutralizedKatokPremeasure f n α ε μ δ := fun _ _ hε ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hcov ↦
    ⟨hcov.trans_le (measure_mono (iUnion₂_mono fun _ _ ↦ neutralizedBowenBall_anti_eps hε)),
      le_rfl⟩
/-- Monotonicity of `neutralizedKatokMeasure` in the scale parameter `ε`. -/
theorem neutralizedKatokMeasure_mono_eps (f : ℕ → X → X) (α : ℝ) (μ : Measure X) (δ : ℝ) :
    Monotone fun ε ↦ neutralizedKatokMeasure f α ε μ δ := fun _ _ hε ↦
  iSup_mono fun n ↦ neutralizedKatokPremeasure_mono_eps f n α μ δ hε
/-- Monotonicity of `neutralizedKatokDeltaEntropy` in the scale parameter `ε`. -/
theorem neutralizedKatokDeltaEntropy_mono_eps (f : ℕ → X → X) (μ : Measure X) (δ : ℝ) :
    Monotone fun ε ↦ neutralizedKatokDeltaEntropy f ε μ δ := fun _ _ hε ↦
  carathThreshold_mono fun α ↦ neutralizedKatokMeasure_mono_eps f (α : ℝ) μ δ hε
/-- Monotonicity of `neutralizedKatokScaleEntropy` in the scale parameter `ε`. -/
theorem neutralizedKatokScaleEntropy_mono_eps (f : ℕ → X → X) (μ : Measure X) :
    Monotone fun ε ↦ neutralizedKatokScaleEntropy f μ ε := fun _ _ hε ↦
  iSup_mono fun δ ↦ neutralizedKatokDeltaEntropy_mono_eps f μ δ.1 hε
/-- Antitonicity of `neutralizedKatokPremeasure` in the mass-defect parameter `δ`. -/
theorem neutralizedKatokPremeasure_anti_delta (f : ℕ → X → X) (n : ℕ) (α ε : ℝ) (μ : Measure X) :
    Antitone fun δ ↦ neutralizedKatokPremeasure f n α ε μ δ := fun _ _ hδ ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hcov ↦
    ⟨(ENNReal.ofReal_le_ofReal (sub_le_sub_left hδ 1)).trans_lt hcov, le_rfl⟩
/-- Antitonicity of `neutralizedKatokMeasure` in the mass-defect parameter `δ`. -/
theorem neutralizedKatokMeasure_anti_delta (f : ℕ → X → X) (α ε : ℝ) (μ : Measure X) :
    Antitone fun δ ↦ neutralizedKatokMeasure f α ε μ δ := fun _ _ hδ ↦
  iSup_mono fun n ↦ neutralizedKatokPremeasure_anti_delta f n α ε μ hδ
/-- Antitonicity of `neutralizedKatokDeltaEntropy` in the mass-defect parameter `δ`. -/
theorem neutralizedKatokDeltaEntropy_anti_delta (f : ℕ → X → X) (ε : ℝ) (μ : Measure X) :
    Antitone fun δ ↦ neutralizedKatokDeltaEntropy f ε μ δ := fun _ _ hδ ↦
  carathThreshold_mono fun α ↦ neutralizedKatokMeasure_anti_delta f (α : ℝ) ε μ hδ
/-- Antitonicity of `neutralizedKatokDeltaEntropy` on `Set.Ioo 0 1`. -/
theorem neutralizedKatokDeltaEntropy_antitoneOn_Ioo (f : ℕ → X → X) (ε : ℝ) (μ : Measure X) :
    AntitoneOn (fun δ ↦ neutralizedKatokDeltaEntropy f ε μ δ) (Set.Ioo 0 1) :=
  (neutralizedKatokDeltaEntropy_anti_delta f ε μ).antitoneOn _
private lemma neutralizedKatokPremeasure_scale_exp (f : ℕ → X → X) (ε : ℝ) (μ : Measure X) (δ : ℝ)
    (n : ℕ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    neutralizedKatokPremeasure f n α₂ ε μ δ ≤
      ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) *
        neutralizedKatokPremeasure f n α₁ ε μ δ := by
  have hc0 : ENNReal.ofReal (Real.exp (-(α₂ - α₁) * (n : ℝ))) ≠ 0 :=
    carathExpWeight_ne_zero (α₂ - α₁) n
  rw [mul_comm, ← ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top]
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hn ↦ le_iInf fun hcov ↦ ?_
  rw [ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, mul_comm, ← ENNReal.tsum_mul_left]
  exact (neutralizedKatokPremeasure_le_tsum hI hn hcov).trans
    (tsum_le_tsum fun p ↦ carathExpWeight_le_factor_mul hα (hn p.1 p.2))
/-- Carathéodory jump property for `neutralizedKatokMeasure`: if `α₁ < α₂` and
`neutralizedKatokMeasure f α₁ ε μ δ < ⊤`, then `neutralizedKatokMeasure f α₂ ε μ δ = 0`. -/
theorem neutralizedKatokMeasure_eq_zero_of_lt_top {f : ℕ → X → X} {α₁ α₂ ε : ℝ} {μ : Measure X}
    {δ : ℝ} (hα : α₁ < α₂) (hfin : neutralizedKatokMeasure f α₁ ε μ δ < ⊤) :
    neutralizedKatokMeasure f α₂ ε μ δ = 0 :=
  carathMeasure_eq_zero_of_lt_top
    (fun α ↦ neutralizedKatokPremeasure_monotone_horizon f α ε μ δ)
    (neutralizedKatokPremeasure_scale_exp f ε μ δ) hα hfin
/-- For `δ < 1` and `α ≤ 0`, `1 ≤ neutralizedKatokMeasure f α ε μ δ`. -/
theorem one_le_neutralizedKatokMeasure_of_nonpos {f : ℕ → X → X} {α : ℝ} (hα : α ≤ 0) (ε : ℝ)
    (μ : Measure X) {δ : ℝ} (hδ : δ < 1) :
    1 ≤ neutralizedKatokMeasure f α ε μ δ := by
  have h1δ : 0 < ENNReal.ofReal (1 - δ) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hδ)
  refine le_iSup_of_le 0 <| le_iInf fun I ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
  have hne : I.Nonempty := by
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact False.elim ((h1δ.trans hcov).ne' (by simp))
    · exact hne
  obtain ⟨p, hpI⟩ := hne
  have h1 : 1 ≤ ENNReal.ofReal (Real.exp (-α * (p.2 : ℝ))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp
      (mul_nonneg (neg_nonneg.mpr hα) p.2.cast_nonneg))
  exact h1.trans (le_tsum (fun q : I ↦ ENNReal.ofReal (Real.exp (-α * (q.1.2 : ℝ)))) ⟨p, hpI⟩)
/-- For `δ < 1` and strictly negative `α < 0`, `neutralizedKatokMeasure f α ε μ δ = ⊤`. -/
theorem neutralizedKatokMeasure_eq_top_of_neg {f : ℕ → X → X} {α : ℝ} (hα : α < 0) (ε : ℝ)
    (μ : Measure X) {δ : ℝ} (hδ : δ < 1) :
    neutralizedKatokMeasure f α ε μ δ = ⊤ :=
  carathMeasure_eq_top_of_neg
    (fun hlt hfin ↦ neutralizedKatokMeasure_eq_zero_of_lt_top hlt hfin)
    (one_le_neutralizedKatokMeasure_of_nonpos le_rfl ε μ hδ) hα
/-- Above the critical threshold `neutralizedKatokDeltaEntropy f ε μ δ < α`, the neutralized Katok
measure vanishes. -/
theorem neutralizedKatokMeasure_eq_zero_of_lt {f : ℕ → X → X} {ε : ℝ} {μ : Measure X} {δ : ℝ}
    {α : ℝ≥0} (hα : neutralizedKatokDeltaEntropy f ε μ δ < (α : ℝ≥0∞)) :
    neutralizedKatokMeasure f (α : ℝ) ε μ δ = 0 :=
  carathMeasure_eq_zero_of_lt (neutralizedKatokMeasure_anti_exp f ε μ δ) hα
/-- Below the critical threshold `α < neutralizedKatokDeltaEntropy f ε μ δ`, the neutralized Katok
measure equals `⊤`. -/
theorem neutralizedKatokMeasure_eq_top_of_lt {f : ℕ → X → X} {ε : ℝ} {μ : Measure X} {δ : ℝ}
    {α : ℝ≥0} (hα : (α : ℝ≥0∞) < neutralizedKatokDeltaEntropy f ε μ δ) :
    neutralizedKatokMeasure f (α : ℝ) ε μ δ = ⊤ :=
  carathMeasure_eq_top_of_lt
    (fun hlt hfin ↦ neutralizedKatokMeasure_eq_zero_of_lt_top hlt hfin) hα
/-- Critical-value supremum characterization in `EReal` for `δ < 1`:
`(neutralizedKatokDeltaEntropy f ε μ δ : EReal) = ⨆ (α : ℝ) (_ : Λ(α, ε, μ, δ) = ⊤),
(α : EReal)`. -/
theorem neutralizedKatokDeltaEntropy_ereal_eq_iSup_eq_top (f : ℕ → X → X) (ε : ℝ) (μ : Measure X)
    {δ : ℝ} (hδ : δ < 1) :
    (neutralizedKatokDeltaEntropy f ε μ δ : EReal) =
      ⨆ (α : ℝ) (_ : neutralizedKatokMeasure f α ε μ δ = ⊤), (α : EReal) :=
  carathCritical_ereal_eq_iSup_eq_top (neutralizedKatokMeasure_anti_exp f ε μ δ)
    (fun hlt hfin ↦ neutralizedKatokMeasure_eq_zero_of_lt_top hlt hfin)
    (fun hlt ↦ neutralizedKatokMeasure_eq_top_of_neg hlt ε μ hδ)
/-- Critical-value infimum characterization in `EReal` for `δ < 1`:
`(neutralizedKatokDeltaEntropy f ε μ δ : EReal) = ⨅ (α : ℝ) (_ : Λ(α, ε, μ, δ) = 0),
(α : EReal)`. -/
theorem neutralizedKatokDeltaEntropy_ereal_eq_iInf_eq_zero (f : ℕ → X → X) (ε : ℝ) (μ : Measure X)
    {δ : ℝ} (hδ : δ < 1) :
    (neutralizedKatokDeltaEntropy f ε μ δ : EReal) =
      ⨅ (α : ℝ) (_ : neutralizedKatokMeasure f α ε μ δ = 0), (α : EReal) :=
  carathCritical_ereal_eq_iInf_eq_zero fun hlt ↦
    neutralizedKatokMeasure_eq_top_of_neg hlt ε μ hδ
/-- Bounded-supremum formula for `neutralizedKatokScaleEntropy` over `0 < δ < 1`. -/
theorem neutralizedKatokScaleEntropy_eq_biSup (f : ℕ → X → X) (μ : Measure X) (ε : ℝ) :
    neutralizedKatokScaleEntropy f μ ε =
      ⨆ (δ : ℝ) (_ : 0 < δ ∧ δ < 1), neutralizedKatokDeltaEntropy f ε μ δ :=
  iSup_subtype
/-- Right-hand limit characterization
`lim_{δ → 0⁺} neutralizedKatokDeltaEntropy f ε μ δ = neutralizedKatokScaleEntropy f μ ε`. -/
theorem tendsto_neutralizedKatokDeltaEntropy (f : ℕ → X → X) (ε : ℝ) (μ : Measure X) :
    Tendsto (fun δ : ℝ ↦ neutralizedKatokDeltaEntropy f ε μ δ) (𝓝[>] 0)
      (𝓝 (neutralizedKatokScaleEntropy f μ ε)) := by
  have heq : sSup ((fun δ : ℝ ↦ neutralizedKatokDeltaEntropy f ε μ δ) '' Set.Ioi 0) =
      neutralizedKatokScaleEntropy f μ ε := by
    rw [sSup_image, neutralizedKatokScaleEntropy_def]
    apply le_antisymm
    · refine iSup₂_le fun δ (hδ : 0 < δ) ↦ ?_
      let δ' : {u : ℝ // 0 < u ∧ u < 1} := ⟨min δ (1 / 2), lt_min hδ (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num)⟩
      exact (neutralizedKatokDeltaEntropy_anti_delta f ε μ (min_le_left δ (1 / 2))).trans
        (le_iSup (fun u : {u : ℝ // 0 < u ∧ u < 1} ↦ neutralizedKatokDeltaEntropy f ε μ u.1) δ')
    · exact iSup_le fun δ ↦ le_iSup₂_of_le δ.1 δ.2.1 le_rfl
  exact heq ▸ (neutralizedKatokDeltaEntropy_anti_delta f ε μ).tendsto_nhdsGT 0
/-- Bounded-infimum formula for `neutralizedKatokEntropy` over `0 < ε`. -/
theorem neutralizedKatokEntropy_eq_biInf (f : ℕ → X → X) (μ : Measure X) :
    neutralizedKatokEntropy f μ =
      ⨅ (ε : ℝ) (_ : 0 < ε), neutralizedKatokScaleEntropy f μ ε :=
  iInf_subtype
/-- Lower bound `neutralizedKatokEntropy f μ ≤ neutralizedKatokScaleEntropy f μ ε` for `0 < ε`. -/
theorem neutralizedKatokEntropy_le_scaleEntropy (f : ℕ → X → X) (μ : Measure X) {ε : ℝ}
    (hε : 0 < ε) :
    neutralizedKatokEntropy f μ ≤ neutralizedKatokScaleEntropy f μ ε :=
  iInf_le (fun δ : {ε : ℝ // 0 < ε} ↦ neutralizedKatokScaleEntropy f μ δ.1) ⟨ε, hε⟩
/-- Right-hand limit characterization
`lim_{ε → 0⁺} neutralizedKatokScaleEntropy f μ ε = neutralizedKatokEntropy f μ`. -/
theorem tendsto_neutralizedKatokScaleEntropy (f : ℕ → X → X) (μ : Measure X) :
    Tendsto (fun ε : ℝ ↦ neutralizedKatokScaleEntropy f μ ε) (𝓝[>] 0)
      (𝓝 (neutralizedKatokEntropy f μ)) :=
  tendsto_nhdsGT_zero_biInf (neutralizedKatokScaleEntropy_mono_eps f μ)

end NeutralizedKatokEntropy

end Papers.arxiv_2303_10132
