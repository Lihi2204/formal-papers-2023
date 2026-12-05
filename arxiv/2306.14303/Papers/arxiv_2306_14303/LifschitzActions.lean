module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Espínola, Maria Japón, Daniel Souza,
   "Orbital Lipschitzian mappings and semigroup actions on metric spaces", arXiv:2306.14303,
   https://arxiv.org/abs/2306.14303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.OrbitLipschitz
public import PaperLib.Topology.MetricSpace.LifschitzChar

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Lifschitz Characteristic and Orbital Lipschitzian Semigroup Actions

This module formalizes Section 4 (Theorems & Corollaries: Theorem `\ref{main}`, Corollary L690,
Corollary `\ref{mainT}`, Corollary L759, Example L699, and Remark L771) together with Section 2
Theorem `\ref{Li}` (Lifschitz's Theorem, L255) of Rafael Espínola, Maria Japón, and Daniel Souza,
*"Orbital Lipschitzian mappings and semigroup actions on metric spaces"* (`arXiv:2306.14303v1`).

## Main declarations

- `Papers.«arxiv-2306.14303».SatisfiesLifschitzOrbitCondition`,
  `Papers.«arxiv-2306.14303».satisfiesLifschitzOrbitCondition_def`,
  `Papers.«arxiv-2306.14303».satisfiesLifschitzOrbitCondition_iff`:
  the sublevel infimum orbit-Lipschitzian condition `(\ref{star})` (L528--534).
- `Papers.«arxiv-2306.14303».IsStrongOrbitLipschitzAction.satisfiesLifschitzOrbitCondition`:
  every strong-orbit `k`-Lipschitzian action satisfies `(\ref{star})` (L688).
- `Papers.«arxiv-2306.14303».commonFixedPt_of_satisfiesLifschitzOrbitCondition`:
  Theorem `\ref{main}` (L526--536) proving existence of a common fixed point on a complete metric
  space when `k < lifschitzChar X` and at least one orbit is bounded.
- `Papers.«arxiv-2306.14303».commonFixedPt_of_isStrongOrbitLipschitzAction_lt_lifschitzChar`:
  Corollary (L690--693) for strong-orbit `k`-Lipschitzian actions.
- `Papers.«arxiv-2306.14303».fixedPt_of_liminf_relativeRadius_lt_lifschitzChar`,
  `Papers.«arxiv-2306.14303».fixedPt_of_tendsto_relativeRadius_lt_lifschitzChar`:
  Corollary `\ref{mainT}` (L740--751) for single mappings under asymptotic orbit-radius bounds.
- `Papers.«arxiv-2306.14303».fixedPt_of_orbitLipschitz_on_sublevel_lt_lifschitzChar`:
  Corollary (L759--766) for single mappings satisfying `d(T^n x, T^n y) ≤ k D(x, o(y))` on the
  sublevel `D(x, o(y)) ≤ D(x, o(x))`.
- `Papers.«arxiv-2306.14303».lifschitz_fixedPt_theorem`:
  Lifschitz's fixed-point theorem (`\ref{Li}`, L255--257) for uniformly `k`-Lipschitzian maps
  on nonempty bounded complete metric spaces with `k < lifschitzChar X`.
- `Papers.«arxiv-2306.14303».sqZeroMap`,
  `Papers.«arxiv-2306.14303».satisfiesLifschitzOrbitCondition_pnatAction_sqZeroMap`,
  `Papers.«arxiv-2306.14303».not_isOrbitUniformlyLipschitz_sqZeroMap_of_lt_two`,
  `Papers.«arxiv-2306.14303».not_continuous_sqZeroMap`,
  `Papers.«arxiv-2306.14303».not_isUniformlyLipschitz_sqZeroMap`,
  `Papers.«arxiv-2306.14303».not_isLipschitzAction_pnatAction_sqZeroMap`,
  `Papers.«arxiv-2306.14303».nonvacuous_commonFixedPt_of_satisfiesLifschitzOrbitCondition`,
  `Papers.«arxiv-2306.14303».satisfiesLifschitzOrbitCondition_pnatAction_orbitFlipMap`,
  `Papers.«arxiv-2306.14303».no_fixedPt_orbitFlipMap`:
  separating example (Example L699), non-vacuity witness for Theorem `\ref{main}`, and
  sharpness witness on `[0, 1]` (Remark L771).

## Source correspondence

- `main.tex`, Section 2:
  - Theorem `\ref{Li}` (L255--257): `Papers.«arxiv-2306.14303».lifschitz_fixedPt_theorem`.
- `main.tex`, Section 4:
  - Condition `(\ref{star})` (L528--534):
    `Papers.«arxiv-2306.14303».SatisfiesLifschitzOrbitCondition`.
  - Theorem `\ref{main}` (L526--536):
    `Papers.«arxiv-2306.14303».commonFixedPt_of_satisfiesLifschitzOrbitCondition`,
    `Papers.«arxiv-2306.14303».nonvacuous_commonFixedPt_of_satisfiesLifschitzOrbitCondition`.
  - Observation L688:
    `Papers.«arxiv-2306.14303».IsStrongOrbitLipschitzAction.satisfiesLifschitzOrbitCondition`.
  - Corollary L690--693:
    `Papers.«arxiv-2306.14303».commonFixedPt_of_isStrongOrbitLipschitzAction_lt_lifschitzChar`.
  - Example L699--728: `Papers.«arxiv-2306.14303».sqZeroMap`,
    `Papers.«arxiv-2306.14303».satisfiesLifschitzOrbitCondition_pnatAction_sqZeroMap`,
    `Papers.«arxiv-2306.14303».not_isOrbitUniformlyLipschitz_sqZeroMap_of_lt_two`,
    `Papers.«arxiv-2306.14303».not_continuous_sqZeroMap`,
    `Papers.«arxiv-2306.14303».not_isUniformlyLipschitz_sqZeroMap`,
    `Papers.«arxiv-2306.14303».not_isLipschitzAction_pnatAction_sqZeroMap`.
  - Corollary `\ref{mainT}` (L740--751):
    `Papers.«arxiv-2306.14303».fixedPt_of_liminf_relativeRadius_lt_lifschitzChar`,
    `Papers.«arxiv-2306.14303».fixedPt_of_tendsto_relativeRadius_lt_lifschitzChar`.
  - Corollary L759--766:
    `Papers.«arxiv-2306.14303».fixedPt_of_orbitLipschitz_on_sublevel_lt_lifschitzChar`.
  - Remark L771--779:
    `Papers.«arxiv-2306.14303».satisfiesLifschitzOrbitCondition_pnatAction_orbitFlipMap`,
    `Papers.«arxiv-2306.14303».no_fixedPt_orbitFlipMap`.
-/

@[expose] public section

namespace Papers.arxiv_2306_14303

open Filter Set Metric
open scoped ENNReal Topology

/-! ### Condition `(\ref{star})` and Strong-Orbit Actions -/

section ConditionStar

/-- Condition `(\ref{star})` of Espínola--Japón--Souza (Section 4, L528--534): for all
`x, y : X` with `relativeRadius x (actionOrbit S y) ≤ relativeRadius x (actionOrbit S x)` and all
`s : S`, `⨅ t : WithOne S, relativeRadius (s • x) (actionOrbit S (withOneAct t (s • y))) ≤
ENNReal.ofReal k * relativeRadius x (actionOrbit S y)`. -/
def SatisfiesLifschitzOrbitCondition (S X : Type*) [Semigroup S] [PseudoMetricSpace X]
    [SemigroupAction S X] (k : ℝ) : Prop :=
  ∀ x y : X, relativeRadius x (actionOrbit S y) ≤ relativeRadius x (actionOrbit S x) →
    ∀ s : S,
      ⨅ t : WithOne S, relativeRadius (s • x) (actionOrbit S (withOneAct t (s • y))) ≤
        ENNReal.ofReal k * relativeRadius x (actionOrbit S y)

/-- Definitional unfolding of `SatisfiesLifschitzOrbitCondition`. -/
theorem satisfiesLifschitzOrbitCondition_def (S X : Type*) [Semigroup S] [PseudoMetricSpace X]
    [SemigroupAction S X] (k : ℝ) :
    SatisfiesLifschitzOrbitCondition S X k =
      (∀ x y : X, relativeRadius x (actionOrbit S y) ≤ relativeRadius x (actionOrbit S x) →
        ∀ s : S,
          ⨅ t : WithOne S, relativeRadius (s • x) (actionOrbit S (withOneAct t (s • y))) ≤
            ENNReal.ofReal k * relativeRadius x (actionOrbit S y)) :=
  rfl

/-- Unpacking equivalence for `SatisfiesLifschitzOrbitCondition`. -/
@[simp, grind =]
theorem satisfiesLifschitzOrbitCondition_iff {S X : Type*} [Semigroup S] [PseudoMetricSpace X]
    [SemigroupAction S X] {k : ℝ} :
    SatisfiesLifschitzOrbitCondition S X k ↔
      ∀ x y : X, relativeRadius x (actionOrbit S y) ≤ relativeRadius x (actionOrbit S x) →
        ∀ s : S,
          ⨅ t : WithOne S, relativeRadius (s • x) (actionOrbit S (withOneAct t (s • y))) ≤
            ENNReal.ofReal k * relativeRadius x (actionOrbit S y) :=
  Iff.rfl

/-- Observation (L688): every strong-orbit `k`-Lipschitzian action satisfies
`SatisfiesLifschitzOrbitCondition S X k` (taking `t = 1 : WithOne S`). -/
theorem IsStrongOrbitLipschitzAction.satisfiesLifschitzOrbitCondition {S X : Type*}
    [Semigroup S] [PseudoMetricSpace X] [SemigroupAction S X] {k : ℝ}
    (h : IsStrongOrbitLipschitzAction S X k) :
    SatisfiesLifschitzOrbitCondition S X k := by
  intro x y _ s
  exact (iInf_le (fun t : WithOne S ↦
      relativeRadius (s • x) (actionOrbit S (withOneAct t (s • y)))) 1).trans
    (by simpa only [withOneAct_one] using h s x y)

end ConditionStar

/-! ### Main Common Fixed-Point Theorem (`\ref{main}`) and Corollaries -/

section MainTheorem

private lemma exists_strict_upper_lt_lifschitzChar {X : Type*} [PseudoMetricSpace X] {k : ℝ}
    (hk : ENNReal.ofReal k < lifschitzChar X) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ k < k₀ ∧ ENNReal.ofReal k₀ < lifschitzChar X := by
  let k' : ℝ := max k 0
  have hk'_nn : 0 ≤ k' := le_max_right k 0
  have hk'_lt : ENNReal.ofReal k' < lifschitzChar X := by
    rcases le_total k 0 with hk0 | hk0
    · simpa [k', max_eq_right hk0] using lt_of_lt_of_le zero_lt_one (one_le_lifschitzChar X)
    · simpa [k', max_eq_left hk0] using hk
  by_cases htop : lifschitzChar X = ⊤
  · refine ⟨k' + 1, by linarith, lt_of_le_of_lt (le_max_left k 0) (lt_add_one k'), ?_⟩
    rw [htop]
    exact ENNReal.ofReal_lt_top
  · have hκ_pos : 0 < lifschitzCharReal X := by
      have h1 : (1 : ℝ≥0∞) ≤ lifschitzChar X := one_le_lifschitzChar X
      simpa [lifschitzCharReal_def] using ENNReal.toReal_pos (zero_lt_one.trans_le h1).ne' htop
    have hk'_lt_κ : k' < lifschitzCharReal X := by
      rw [lifschitzCharReal_def] at hκ_pos ⊢
      exact (ENNReal.ofReal_lt_ofReal_iff hκ_pos).mp
        (by rwa [ENNReal.ofReal_toReal htop])
    refine ⟨(k' + lifschitzCharReal X) / 2, by linarith,
      lt_of_le_of_lt (le_max_left k 0) (by linarith), ?_⟩
    rw [← ENNReal.ofReal_toReal htop, ← lifschitzCharReal_def]
    exact (ENNReal.ofReal_lt_ofReal_iff hκ_pos).mpr (by linarith)

private lemma exists_withOne_relRadius_lt {S X : Type*} [Semigroup S] [PseudoMetricSpace X]
    [SemigroupAction S X] {k k₀ : ℝ} (hk₀_pos : 0 < k₀) (hkk₀ : k < k₀)
    (hstar : SatisfiesLifschitzOrbitCondition S X k)
    {x y : X} (hbd_y : Bornology.IsBounded (actionOrbit S y))
    (hle : relativeRadius x (actionOrbit S y) ≤ relativeRadius x (actionOrbit S x))
    (s : S) {R : ℝ} (hR : k₀ * relRadius x (actionOrbit S y) < R) :
    ∃ t₀ : WithOne S,
      Bornology.IsBounded (actionOrbit S (withOneAct t₀ (s • y))) ∧
      relRadius (s • x) (actionOrbit S (withOneAct t₀ (s • y))) < R := by
  have hR_pos : 0 < R := lt_of_le_of_lt (mul_nonneg hk₀_pos.le relRadius_nonneg) hR
  have hfin_y := relativeRadius_ne_top_of_isBounded hbd_y x
  have hmul_eq : ENNReal.ofReal k₀ * relativeRadius x (actionOrbit S y) =
      ENNReal.ofReal (k₀ * relRadius x (actionOrbit S y)) := by
    rw [relRadius_def]
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin_y]
    rw [← ENNReal.ofReal_mul hk₀_pos.le]
  have hinf_lt :
      (⨅ t : WithOne S, relativeRadius (s • x) (actionOrbit S (withOneAct t (s • y)))) <
        ENNReal.ofReal R := by
    calc (⨅ t : WithOne S, relativeRadius (s • x) (actionOrbit S (withOneAct t (s • y))))
        ≤ ENNReal.ofReal k * relativeRadius x (actionOrbit S y) := hstar x y hle s
      _ ≤ ENNReal.ofReal k₀ * relativeRadius x (actionOrbit S y) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hkk₀.le) zero_le
      _ = ENNReal.ofReal (k₀ * relRadius x (actionOrbit S y)) := hmul_eq
      _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hR
  obtain ⟨t₀, ht₀⟩ := iInf_lt_iff.mp hinf_lt
  have hsub : actionOrbit S (withOneAct t₀ (s • y)) ⊆ actionOrbit S y :=
    (actionOrbit_withOneAct_subset t₀ (s • y)).trans (actionOrbit_smul_subset s y)
  refine ⟨t₀, hbd_y.subset hsub, ?_⟩
  rw [relRadius_def]
  exact ENNReal.toReal_lt_of_lt_ofReal ht₀

/-- Theorem `\ref{main}` (L526--536): let `X` be a complete metric space and `(S, X)` a semigroup
action satisfying condition `(\ref{star})` (`SatisfiesLifschitzOrbitCondition S X k`) for some
`k < lifschitzChar X`. If at least one orbit `actionOrbit S x₀` is bounded, then `(S, X)` admits a
common fixed point. -/
theorem commonFixedPt_of_satisfiesLifschitzOrbitCondition
    {S X : Type*} [Semigroup S] [MetricSpace X] [CompleteSpace X] [SemigroupAction S X]
    {k : ℝ} (hk : ENNReal.ofReal k < lifschitzChar X)
    (hstar : SatisfiesLifschitzOrbitCondition S X k)
    (hbd : ∃ x₀ : X, Bornology.IsBounded (actionOrbit S x₀)) :
    ∃ z : X, IsCommonFixedPt S z := by
  obtain ⟨x₀, hx₀⟩ := hbd
  by_cases hS : IsEmpty S
  · exact ⟨x₀, fun s ↦ isEmptyElim s⟩
  have hSne : Nonempty S := not_isEmpty_iff.mp hS
  obtain ⟨k₀, hk₀_pos, hkk₀, hk₀_lt⟩ := exists_strict_upper_lt_lifschitzChar hk
  obtain ⟨μ, hμ, α, hα, hball⟩ := exists_mu_alpha_of_lt_lifschitzChar hk₀_lt
  let rExt : X → ℝ≥0∞ := fun x ↦ ⨅ y : X, relativeRadius x (actionOrbit S y)
  let rInf : X → ℝ := fun x ↦ (rExt x).toReal
  have hrExt_ne_top : ∀ x : X, rExt x ≠ ⊤ := fun x ↦
    ((iInf_le (fun y : X ↦ relativeRadius x (actionOrbit S y)) x₀).trans_lt
      (relativeRadius_lt_top_of_isBounded hx₀ x)).ne
  have hrInf_nonneg : ∀ x : X, 0 ≤ rInf x := fun _ ↦ ENNReal.toReal_nonneg
  have hrInf_le_relRadius : ∀ {x y : X}, Bornology.IsBounded (actionOrbit S y) →
      rInf x ≤ relRadius x (actionOrbit S y) := fun {x y} hbd_y ↦
    ENNReal.toReal_mono (relativeRadius_ne_top_of_isBounded hbd_y x)
      (iInf_le (fun u : X ↦ relativeRadius x (actionOrbit S u)) y)
  -- Step 1: `r(x) = 0` implies `x` is a common fixed point of `S`.
  have hfix_of_rInf_zero : ∀ {x : X}, rInf x = 0 → IsCommonFixedPt S x := by
    intro x hrx s
    have hrExt0 : rExt x = 0 := by
      rw [← ENNReal.ofReal_toReal (hrExt_ne_top x)]
      change ENNReal.ofReal (rInf x) = 0
      simp [hrx]
    have hed0 : edist x (s • x) ≤ 0 := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      have h1k₀_pos : 0 < (1 + k₀ : ℝ) := by linarith
      have hhalf_pos : 0 < (ε : ℝ) / 2 := half_pos hε.gt
      have hδ_pos : 0 < ((ε : ℝ) / 2) / (1 + k₀) := div_pos hhalf_pos h1k₀_pos
      have hlt : rExt x < ENNReal.ofReal (((ε : ℝ) / 2) / (1 + k₀)) := by
        rw [hrExt0]
        exact ENNReal.ofReal_pos.mpr hδ_pos
      obtain ⟨y, hy⟩ := iInf_lt_iff.mp hlt
      rcases lt_or_ge (relativeRadius x (actionOrbit S x))
          (relativeRadius x (actionOrbit S y)) with hxy | hyx
      · calc edist x (s • x) ≤ relativeRadius x (actionOrbit S x) :=
              edist_le_relativeRadius (smul_mem_actionOrbit s x)
          _ ≤ relativeRadius x (actionOrbit S y) := hxy.le
          _ ≤ ENNReal.ofReal (((ε : ℝ) / 2) / (1 + k₀)) := hy.le
          _ ≤ ENNReal.ofReal (ε : ℝ) :=
              ENNReal.ofReal_le_ofReal
                ((div_le_self hhalf_pos.le (by linarith)).trans (by linarith))
          _ = (ε : ℝ≥0∞) := by simp
      · have hinf_lt :
            (⨅ t : WithOne S,
              relativeRadius (s • x) (actionOrbit S (withOneAct t (s • y)))) <
              ENNReal.ofReal k₀ * relativeRadius x (actionOrbit S y) +
                ENNReal.ofReal ((ε : ℝ) / 2) := by
          have hfin_k₀ : ENNReal.ofReal k₀ * relativeRadius x (actionOrbit S y) ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hy.trans ENNReal.ofReal_lt_top).ne
          calc (⨅ t : WithOne S,
                  relativeRadius (s • x) (actionOrbit S (withOneAct t (s • y))))
              ≤ ENNReal.ofReal k * relativeRadius x (actionOrbit S y) := hstar x y hyx s
            _ ≤ ENNReal.ofReal k₀ * relativeRadius x (actionOrbit S y) :=
                mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hkk₀.le) zero_le
            _ < ENNReal.ofReal k₀ * relativeRadius x (actionOrbit S y) +
                  ENNReal.ofReal ((ε : ℝ) / 2) :=
                ENNReal.lt_add_right hfin_k₀ (ENNReal.ofReal_pos.mpr hhalf_pos).ne'
        obtain ⟨t₀, ht₀⟩ := iInf_lt_iff.mp hinf_lt
        have hmem_y : withOneAct t₀ (s • y) ∈ actionOrbit S y :=
          actionOrbit_smul_subset s y (withOneAct_mem_actionOrbit t₀ (s • y))
        have hmem_t : withOneAct t₀ (s • y) ∈ actionOrbit S (withOneAct t₀ (s • y)) :=
          mem_actionOrbit_self S _
        calc edist x (s • x)
            ≤ edist x (withOneAct t₀ (s • y)) + edist (withOneAct t₀ (s • y)) (s • x) :=
              edist_triangle _ _ _
          _ = edist x (withOneAct t₀ (s • y)) + edist (s • x) (withOneAct t₀ (s • y)) := by
              rw [edist_comm (withOneAct t₀ (s • y))]
          _ ≤ relativeRadius x (actionOrbit S y) +
                relativeRadius (s • x) (actionOrbit S (withOneAct t₀ (s • y))) :=
              add_le_add (edist_le_relativeRadius hmem_y) (edist_le_relativeRadius hmem_t)
          _ ≤ relativeRadius x (actionOrbit S y) +
                (ENNReal.ofReal k₀ * relativeRadius x (actionOrbit S y) +
                  ENNReal.ofReal ((ε : ℝ) / 2)) :=
              add_le_add le_rfl ht₀.le
          _ = ENNReal.ofReal (1 + k₀) * relativeRadius x (actionOrbit S y) +
                ENNReal.ofReal ((ε : ℝ) / 2) := by
              rw [ENNReal.ofReal_add zero_le_one hk₀_pos.le, ENNReal.ofReal_one, add_mul,
                one_mul, add_assoc]
          _ ≤ ENNReal.ofReal (1 + k₀) * ENNReal.ofReal (((ε : ℝ) / 2) / (1 + k₀)) +
                ENNReal.ofReal ((ε : ℝ) / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hy.le zero_le) le_rfl
          _ = (ε : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_mul h1k₀_pos.le, mul_div_cancel₀ _ h1k₀_pos.ne',
                ← ENNReal.ofReal_add hhalf_pos.le hhalf_pos.le, add_halves]
              simp
    exact (edist_eq_zero.mp (le_antisymm hed0 zero_le)).symm
  -- Step 2: One-step improvement lemma when `0 < r(x)`.
  have hstep : ∀ x : X, 0 < rInf x →
      ∃ z : X,
        rInf z ≤ α * rInf x ∧
        dist x z ≤ (α + 1 + μ) * rInf x ∧
        Bornology.IsBounded (actionOrbit S z) ∧
        relRadius z (actionOrbit S z) ≤ (1 + k₀) * α * rInf x := by
    intro x hrpos
    set r : ℝ := rInf x
    have hrExt_eq : rExt x = ENNReal.ofReal r := (ENNReal.ofReal_toReal (hrExt_ne_top x)).symm
    have h1mμ_pos : 0 < (1 - μ) * r := mul_pos (sub_pos.mpr hμ.2) hrpos
    have h1pμ_pos : 0 < (1 + μ) * r := mul_pos (by linarith [hμ.1]) hrpos
    have hlt_xx : ENNReal.ofReal ((1 - μ) * r) < relativeRadius x (actionOrbit S x) := by
      have hlt_r : ENNReal.ofReal ((1 - μ) * r) < rExt x := by
        rw [hrExt_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr (by nlinarith [hμ.1])
      exact hlt_r.trans_le (iInf_le (fun y : X ↦ relativeRadius x (actionOrbit S y)) x)
    have hlt_xx' : ENNReal.ofReal ((1 - μ) * r) <
        ⨆ w : X, ⨆ (_ : w ∈ actionOrbit S x), edist x w := hlt_xx
    obtain ⟨w, hw_ex⟩ := lt_iSup_iff.mp hlt_xx'
    obtain ⟨hw_mem, hw_gt⟩ := lt_iSup_iff.mp hw_ex
    obtain ⟨s₀, rfl⟩ : ∃ s₀ : S, s₀ • x = w := by
      rcases mem_actionOrbit_iff.mp hw_mem with rfl | ⟨s₀, rfl⟩
      · simp at hw_gt
      · exact ⟨s₀, rfl⟩
    have hdist_s₀ : (1 - μ) * r ≤ dist x (s₀ • x) := by
      rw [dist_edist]
      refine (ENNReal.ofReal_le_ofReal_iff
        (ENNReal.toReal_nonneg (a := edist x (s₀ • x)))).mp ?_
      rw [ENNReal.ofReal_toReal (edist_ne_top x (s₀ • x))]
      exact hw_gt.le
    obtain ⟨z, hball_z⟩ := hball x (s₀ • x) r hrpos hdist_s₀
    -- Unify Case 1 (`D(x, o(x)) < (1 + μ) r`) and Case 2 (`(1 + μ) r ≤ D(x, o(x))`) via `p₀`.
    have hex_p₀ : ∃ p₀ : X,
        Bornology.IsBounded (actionOrbit S p₀) ∧
        relRadius x (actionOrbit S p₀) ≤ (1 + μ) * r ∧
        relRadius (s₀ • x) (actionOrbit S p₀) ≤ k₀ * (1 + μ) * r := by
      by_cases hcase1 : relativeRadius x (actionOrbit S x) < ENNReal.ofReal ((1 + μ) * r)
      · have hbd_x : Bornology.IsBounded (actionOrbit S x) := by
          by_contra hnbd
          rw [relativeRadius_eq_top_of_not_isBounded hnbd x] at hcase1
          exact not_lt_of_ge le_top hcase1
        have hrel_x_lt : relRadius x (actionOrbit S x) < (1 + μ) * r := by
          rw [relRadius_def]
          exact ENNReal.toReal_lt_of_lt_ofReal hcase1
        obtain ⟨t₀, hbd_t₀, hrel_t₀⟩ := exists_withOne_relRadius_lt hk₀_pos hkk₀ hstar hbd_x
          le_rfl s₀ (by
            calc k₀ * relRadius x (actionOrbit S x) < k₀ * ((1 + μ) * r) :=
                  mul_lt_mul_of_pos_left hrel_x_lt hk₀_pos
              _ = k₀ * (1 + μ) * r := by ring)
        refine ⟨withOneAct t₀ (s₀ • x), hbd_t₀, ?_, hrel_t₀.le⟩
        have hsub : actionOrbit S (withOneAct t₀ (s₀ • x)) ⊆ actionOrbit S x :=
          (actionOrbit_withOneAct_subset t₀ (s₀ • x)).trans (actionOrbit_smul_subset s₀ x)
        exact (relRadius_mono x hsub hbd_x).trans hrel_x_lt.le
      · push Not at hcase1
        have hr_lt_ext : rExt x < ENNReal.ofReal ((1 + μ) * r) := by
          rw [hrExt_eq]
          exact (ENNReal.ofReal_lt_ofReal_iff h1pμ_pos).mpr (by nlinarith [hμ.1])
        obtain ⟨y, hy_lt⟩ := iInf_lt_iff.mp hr_lt_ext
        have hbd_y : Bornology.IsBounded (actionOrbit S y) := by
          by_contra hnbd
          rw [relativeRadius_eq_top_of_not_isBounded hnbd x] at hy_lt
          exact not_lt_of_ge le_top hy_lt
        have hrel_y_lt : relRadius x (actionOrbit S y) < (1 + μ) * r := by
          rw [relRadius_def]
          exact ENNReal.toReal_lt_of_lt_ofReal hy_lt
        obtain ⟨t₁, hbd_t₁, hrel_t₁⟩ := exists_withOne_relRadius_lt hk₀_pos hkk₀ hstar hbd_y
          (hy_lt.le.trans hcase1) s₀ (by
            calc k₀ * relRadius x (actionOrbit S y) < k₀ * ((1 + μ) * r) :=
                  mul_lt_mul_of_pos_left hrel_y_lt hk₀_pos
              _ = k₀ * (1 + μ) * r := by ring)
        refine ⟨withOneAct t₁ (s₀ • y), hbd_t₁, ?_, hrel_t₁.le⟩
        have hsub : actionOrbit S (withOneAct t₁ (s₀ • y)) ⊆ actionOrbit S y :=
          (actionOrbit_withOneAct_subset t₁ (s₀ • y)).trans (actionOrbit_smul_subset s₀ y)
        exact (relRadius_mono x hsub hbd_y).trans hrel_y_lt.le
    obtain ⟨p₀, hbd_p₀, hx_p₀, hs₀_p₀⟩ := hex_p₀
    have hz_p₀ : relRadius z (actionOrbit S p₀) ≤ α * r := by
      refine (relRadius_le_iff_of_isBounded hbd_p₀ (mul_nonneg hα.1.le hrpos.le)).mpr fun u hu ↦ ?_
      have hu1 : u ∈ Metric.closedBall x ((1 + μ) * r) :=
        Metric.mem_closedBall'.mpr ((dist_le_relRadius_of_isBounded hbd_p₀ hu).trans hx_p₀)
      have hu2 : u ∈ Metric.closedBall (s₀ • x) (k₀ * (1 + μ) * r) :=
        Metric.mem_closedBall'.mpr ((dist_le_relRadius_of_isBounded hbd_p₀ hu).trans hs₀_p₀)
      exact Metric.mem_closedBall'.mp (hball_z ⟨hu1, hu2⟩)
    have hrz_le : rInf z ≤ α * r := (hrInf_le_relRadius hbd_p₀).trans hz_p₀
    have hxz_le : dist x z ≤ (α + 1 + μ) * r := by
      have hp₀_mem := mem_actionOrbit_self S p₀
      have h1 : dist x p₀ ≤ (1 + μ) * r :=
        (dist_le_relRadius_of_isBounded hbd_p₀ hp₀_mem).trans hx_p₀
      have h2 : dist p₀ z ≤ α * r := by
        rw [dist_comm]
        exact (dist_le_relRadius_of_isBounded hbd_p₀ hp₀_mem).trans hz_p₀
      linarith [dist_triangle x p₀ z, show (α + 1 + μ) * r = (1 + μ) * r + α * r by ring]
    -- Subcases 1.1 and 1.2 for `relRadius z (actionOrbit S z) ≤ (1 + k₀) * α * r`.
    have hz_orb : Bornology.IsBounded (actionOrbit S z) ∧
        relRadius z (actionOrbit S z) ≤ (1 + k₀) * α * r := by
      have hR_nonneg : 0 ≤ (1 + k₀) * α * r :=
        mul_nonneg (mul_nonneg (by linarith [hk₀_pos]) hα.1.le) hrpos.le
      by_cases hsub1 : relativeRadius z (actionOrbit S z) ≤ relativeRadius z (actionOrbit S p₀)
      · have hbd_z : Bornology.IsBounded (actionOrbit S z) := by
          by_contra hnbd
          rw [relativeRadius_eq_top_of_not_isBounded hnbd z] at hsub1
          exact relativeRadius_ne_top_of_isBounded hbd_p₀ z (top_le_iff.mp hsub1)
        refine ⟨hbd_z, ?_⟩
        have hrel_le : relRadius z (actionOrbit S z) ≤ relRadius z (actionOrbit S p₀) :=
          ENNReal.toReal_mono (relativeRadius_ne_top_of_isBounded hbd_p₀ z) hsub1
        calc relRadius z (actionOrbit S z)
            ≤ relRadius z (actionOrbit S p₀) := hrel_le
          _ ≤ α * r := hz_p₀
          _ ≤ (1 + k₀) * α * r := by nlinarith [hα.1]
      · push Not at hsub1
        have hdist_all : ∀ t : S, dist z (t • z) ≤ (1 + k₀) * α * r := fun t ↦ by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨t₁, hbd_t₁, hrel_t₁⟩ := exists_withOne_relRadius_lt hk₀_pos hkk₀ hstar hbd_p₀
            hsub1.le t (lt_add_of_pos_right _ hε)
          let q₁ : X := withOneAct t₁ (t • p₀)
          have hq₁_p₀ : q₁ ∈ actionOrbit S p₀ :=
            actionOrbit_smul_subset t p₀ (withOneAct_mem_actionOrbit t₁ (t • p₀))
          have hq₁_t₁ : q₁ ∈ actionOrbit S (withOneAct t₁ (t • p₀)) :=
            mem_actionOrbit_self S q₁
          have h1 : dist z q₁ ≤ relRadius z (actionOrbit S p₀) :=
            dist_le_relRadius_of_isBounded hbd_p₀ hq₁_p₀
          have h2 :
              dist q₁ (t • z) ≤ relRadius (t • z) (actionOrbit S (withOneAct t₁ (t • p₀))) := by
            rw [dist_comm]
            exact dist_le_relRadius_of_isBounded hbd_t₁ hq₁_t₁
          have h3 : (1 + k₀) * relRadius z (actionOrbit S p₀) ≤ (1 + k₀) * α * r := by
            nlinarith [hz_p₀]
          linarith [dist_triangle z q₁ (t • z)]
        have hsub_ball : actionOrbit S z ⊆ Metric.closedBall z ((1 + k₀) * α * r) := by
          intro u hu
          rcases mem_actionOrbit_iff.mp hu with rfl | ⟨t, rfl⟩
          · exact Metric.mem_closedBall.mpr (by simp [hR_nonneg])
          · exact Metric.mem_closedBall'.mpr (hdist_all t)
        have hbd_z : Bornology.IsBounded (actionOrbit S z) :=
          Metric.isBounded_closedBall.subset hsub_ball
        refine ⟨hbd_z, (relRadius_le_iff_of_isBounded hbd_z hR_nonneg).mpr fun u hu ↦ ?_⟩
        exact Metric.mem_closedBall'.mp (hsub_ball hu)
    exact ⟨z, hrz_le, hxz_le, hz_orb.1, hz_orb.2⟩
  -- Step 3: Construct the Cauchy sequence `(x_n)` and conclude `r(lim x_n) = 0`.
  let step : X → X := fun x ↦ if hx : 0 < rInf x then (hstep x hx).choose else x
  let seq : ℕ → X := Nat.rec x₀ (fun _ acc ↦ step acc)
  have hseq_props : ∀ n : ℕ,
      rInf (seq (n + 1)) ≤ α * rInf (seq n) ∧
      dist (seq n) (seq (n + 1)) ≤ (α + 1 + μ) * rInf (seq n) ∧
      Bornology.IsBounded (actionOrbit S (seq n)) ∧
      relRadius (seq (n + 1)) (actionOrbit S (seq (n + 1))) ≤
        (1 + k₀) * α * rInf (seq n) := by
    intro n
    induction n with
    | zero =>
      change rInf (step x₀) ≤ α * rInf x₀ ∧
        dist x₀ (step x₀) ≤ (α + 1 + μ) * rInf x₀ ∧
        Bornology.IsBounded (actionOrbit S x₀) ∧
        relRadius (step x₀) (actionOrbit S (step x₀)) ≤ (1 + k₀) * α * rInf x₀
      dsimp only [step]
      split_ifs with hx
      · obtain ⟨h1, h2, _, h4⟩ := (hstep x₀ hx).choose_spec
        exact ⟨h1, h2, hx₀, h4⟩
      · have hr0 : rInf x₀ = 0 := le_antisymm (not_lt.mp hx) (hrInf_nonneg x₀)
        simp only [hr0, mul_zero, dist_self]
        have hfix0 := hfix_of_rInf_zero hr0
        have horb0 : actionOrbit S x₀ = {x₀} :=
          isCommonFixedPt_iff_actionOrbit_eq_singleton.mp hfix0
        exact ⟨le_rfl, le_rfl, hx₀, by simp [horb0]⟩
    | succ m ih =>
      have hbd_m : Bornology.IsBounded (actionOrbit S (seq m)) := ih.2.2.1
      have hbd_m1 : Bornology.IsBounded (actionOrbit S (seq (m + 1))) := by
        change Bornology.IsBounded (actionOrbit S (step (seq m)))
        dsimp only [step]
        split_ifs with hxm
        · exact (hstep (seq m) hxm).choose_spec.2.2.1
        · exact hbd_m
      change rInf (step (seq (m + 1))) ≤ α * rInf (seq (m + 1)) ∧
        dist (seq (m + 1)) (step (seq (m + 1))) ≤ (α + 1 + μ) * rInf (seq (m + 1)) ∧
        Bornology.IsBounded (actionOrbit S (seq (m + 1))) ∧
        relRadius (step (seq (m + 1))) (actionOrbit S (step (seq (m + 1)))) ≤
          (1 + k₀) * α * rInf (seq (m + 1))
      dsimp only [step]
      split_ifs with hx
      · obtain ⟨h1, h2, _, h4⟩ := (hstep (seq (m + 1)) hx).choose_spec
        exact ⟨h1, h2, hbd_m1, h4⟩
      · have hr0 : rInf (seq (m + 1)) = 0 :=
          le_antisymm (not_lt.mp hx) (hrInf_nonneg (seq (m + 1)))
        simp only [hr0, mul_zero, dist_self]
        have hfix := hfix_of_rInf_zero hr0
        have horb : actionOrbit S (seq (m + 1)) = {seq (m + 1)} :=
          isCommonFixedPt_iff_actionOrbit_eq_singleton.mp hfix
        exact ⟨le_rfl, le_rfl, hbd_m1, by simp [horb]⟩
  have hrInf_pow : ∀ n : ℕ, rInf (seq n) ≤ rInf x₀ * α ^ n := fun n ↦ by
    induction n with
    | zero => simp [seq]
    | succ m ih =>
      calc rInf (seq (m + 1)) ≤ α * rInf (seq m) := (hseq_props m).1
        _ ≤ α * (rInf x₀ * α ^ m) := mul_le_mul_of_nonneg_left ih hα.1.le
        _ = rInf x₀ * α ^ (m + 1) := by rw [pow_succ]; ring
  let A : ℝ := α + 1 + μ
  have hA_pos : 0 < A := by dsimp [A]; linarith [hα.1, hμ.1]
  have hcauchy : CauchySeq seq := by
    refine cauchySeq_of_le_geometric α (A * rInf x₀) hα.2 fun n ↦ ?_
    calc dist (seq n) (seq (n + 1)) ≤ A * rInf (seq n) := (hseq_props n).2.1
      _ ≤ A * (rInf x₀ * α ^ n) := mul_le_mul_of_nonneg_left (hrInf_pow n) hA_pos.le
      _ = A * rInf x₀ * α ^ n := by ring
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hpow0 : Filter.Tendsto (fun m : ℕ ↦ (1 + k₀) * α * (rInf x₀ * α ^ m))
      Filter.atTop (𝓝 0) := by
    have hα_pow := tendsto_pow_atTop_nhds_zero_of_lt_one hα.1.le hα.2
    simpa only [mul_zero] using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hα_pow))
  have hp_dist0 : Filter.Tendsto (fun m : ℕ ↦ dist p (seq (m + 1))) Filter.atTop (𝓝 0) := by
    have hshift : Filter.Tendsto (fun m : ℕ ↦ dist (seq (m + 1)) p) Filter.atTop (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.mp hp_lim).comp (tendsto_add_atTop_nat 1)
    simpa only [dist_comm] using hshift
  have hrp_zero : rInf p = 0 := by
    refine le_antisymm ?_ (hrInf_nonneg p)
    refine ge_of_tendsto (by simpa using hp_dist0.add hpow0)
      (Filter.Eventually.of_forall fun m ↦ ?_)
    have hbd_m1 : Bornology.IsBounded (actionOrbit S (seq (m + 1))) := (hseq_props (m + 1)).2.2.1
    calc rInf p ≤ relRadius p (actionOrbit S (seq (m + 1))) := hrInf_le_relRadius hbd_m1
      _ ≤ dist p (seq (m + 1)) + relRadius (seq (m + 1)) (actionOrbit S (seq (m + 1))) :=
          relRadius_triangle hbd_m1 p (seq (m + 1))
      _ ≤ dist p (seq (m + 1)) + (1 + k₀) * α * (rInf x₀ * α ^ m) := by
          refine add_le_add le_rfl ((hseq_props m).2.2.2.trans ?_)
          exact mul_le_mul_of_nonneg_left (hrInf_pow m) (mul_nonneg (by linarith [hk₀_pos]) hα.1.le)
  exact ⟨p, hfix_of_rInf_zero hrp_zero⟩

/-- Corollary (L690--693): every strong-orbit `k`-Lipschitzian semigroup action on a complete
metric space with `ENNReal.ofReal k < lifschitzChar X` and at least one bounded orbit admits a
common fixed point. -/
theorem commonFixedPt_of_isStrongOrbitLipschitzAction_lt_lifschitzChar
    {S X : Type*} [Semigroup S] [MetricSpace X] [CompleteSpace X] [SemigroupAction S X]
    {k : ℝ} (h : IsStrongOrbitLipschitzAction S X k)
    (hk : ENNReal.ofReal k < lifschitzChar X)
    (hbd : ∃ x₀ : X, Bornology.IsBounded (actionOrbit S x₀)) :
    ∃ z : X, IsCommonFixedPt S z :=
  commonFixedPt_of_satisfiesLifschitzOrbitCondition hk
    (IsStrongOrbitLipschitzAction.satisfiesLifschitzOrbitCondition h) hbd

end MainTheorem

/-! ### Single-Mapping Corollaries (`\ref{mainT}`, L759) and Lifschitz's Theorem (`\ref{Li}`) -/

section SingleMappingCorollaries

/-- Corollary `\ref{mainT}` (L740--751, `liminf` form): if `T : X → X` on a complete metric space
satisfies `Filter.liminf (fun m ↦ relativeRadius (T^[n] x) (iterOrbit T (T^[m] y))) Filter.atTop ≤
ENNReal.ofReal k * relativeRadius x (iterOrbit T y)` for all `n ≥ 1` and all `x, y : X` with
`relativeRadius x (iterOrbit T y) ≤ relativeRadius x (iterOrbit T x)`, where
`ENNReal.ofReal k < lifschitzChar X` and some iteration orbit is bounded, then `T` has a fixed
point. -/
theorem fixedPt_of_liminf_relativeRadius_lt_lifschitzChar
    {X : Type*} [MetricSpace X] [CompleteSpace X] {T : X → X} {k : ℝ}
    (hk : ENNReal.ofReal k < lifschitzChar X)
    (hlim : ∀ x y : X, relativeRadius x (iterOrbit T y) ≤ relativeRadius x (iterOrbit T x) →
      ∀ n : ℕ, 1 ≤ n →
        Filter.liminf (fun m : ℕ ↦ relativeRadius (T^[n] x) (iterOrbit T (T^[m] y)))
          Filter.atTop ≤ ENNReal.ofReal k * relativeRadius x (iterOrbit T y))
    (hbd : ∃ x₀ : X, Bornology.IsBounded (iterOrbit T x₀)) :
    ∃ z : X, Function.IsFixedPt T z := by
  let _ : SemigroupAction (Multiplicative ℕ+) X := pnatAction T
  have hstar : SatisfiesLifschitzOrbitCondition (Multiplicative ℕ+) X k := by
    intro x y hle s
    rw [← iterOrbit_eq_actionOrbit] at hle ⊢
    set n : ℕ := (s.toAdd : ℕ)
    have hn : 1 ≤ n := s.toAdd.pos
    set I : ℝ≥0∞ := ⨅ t : WithOne (Multiplicative ℕ+),
      relativeRadius ((pnatAction T).smul s x)
        (@actionOrbit (Multiplicative ℕ+) X _ (pnatAction T)
          (withOneAct t ((pnatAction T).smul s y)))
    have hev : ∀ᶠ m in Filter.atTop,
        I ≤ relativeRadius (T^[n] x) (iterOrbit T (T^[m] y)) := by
      refine Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩
      rcases eq_or_lt_of_le hm with rfl | hlt
      · refine (iInf_le (fun t : WithOne (Multiplicative ℕ+) ↦
          relativeRadius ((pnatAction T).smul s x)
            (@actionOrbit (Multiplicative ℕ+) X _ (pnatAction T)
              (withOneAct t ((pnatAction T).smul s y)))) 1).trans_eq ?_
        rw [withOneAct_one, ← iterOrbit_eq_actionOrbit]
        rfl
      · let j : ℕ+ := ⟨m - n, Nat.sub_pos_of_lt hlt⟩
        let t : WithOne (Multiplicative ℕ+) := (Multiplicative.ofAdd j : Multiplicative ℕ+)
        refine (iInf_le (fun t' : WithOne (Multiplicative ℕ+) ↦
          relativeRadius ((pnatAction T).smul s x)
            (@actionOrbit (Multiplicative ℕ+) X _ (pnatAction T)
              (withOneAct t' ((pnatAction T).smul s y)))) t).trans_eq ?_
        rw [withOneAct_coe, ← iterOrbit_eq_actionOrbit]
        change relativeRadius (T^[n] x) (iterOrbit T (T^[(j : ℕ)] (T^[n] y))) =
          relativeRadius (T^[n] x) (iterOrbit T (T^[m] y))
        rw [← Function.iterate_add_apply, show (j : ℕ) + n = m from Nat.sub_add_cancel hm]
    exact (Filter.le_liminf_of_le (by isBoundedDefault) hev).trans (hlim x y hle n hn)
  obtain ⟨x₀, hx₀⟩ := hbd
  have hbd' : ∃ x₀ : X,
      Bornology.IsBounded (@actionOrbit (Multiplicative ℕ+) X _ (pnatAction T) x₀) :=
    ⟨x₀, by rwa [← iterOrbit_eq_actionOrbit]⟩
  obtain ⟨z, hz⟩ := commonFixedPt_of_satisfiesLifschitzOrbitCondition hk hstar hbd'
  exact ⟨z, isCommonFixedPt_pnatAction_iff.mp hz⟩

/-- Corollary `\ref{mainT}` (L740--751, `Tendsto` form): if `T : X → X` on a complete metric space
satisfies `lim_m relativeRadius (T^[n] x) (iterOrbit T (T^[m] y)) ≤
ENNReal.ofReal k * relativeRadius x (iterOrbit T y)` for all `n ≥ 1` and all `x, y : X` with
`relativeRadius x (iterOrbit T y) ≤ relativeRadius x (iterOrbit T x)`, where
`ENNReal.ofReal k < lifschitzChar X` and some iteration orbit is bounded, then `T` has a fixed
point. -/
theorem fixedPt_of_tendsto_relativeRadius_lt_lifschitzChar
    {X : Type*} [MetricSpace X] [CompleteSpace X] {T : X → X} {k : ℝ}
    (hk : ENNReal.ofReal k < lifschitzChar X)
    (hlim : ∀ x y : X, relativeRadius x (iterOrbit T y) ≤ relativeRadius x (iterOrbit T x) →
      ∀ n : ℕ, 1 ≤ n → ∃ L : ℝ≥0∞,
        Filter.Tendsto (fun m : ℕ ↦ relativeRadius (T^[n] x) (iterOrbit T (T^[m] y)))
          Filter.atTop (𝓝 L) ∧ L ≤ ENNReal.ofReal k * relativeRadius x (iterOrbit T y))
    (hbd : ∃ x₀ : X, Bornology.IsBounded (iterOrbit T x₀)) :
    ∃ z : X, Function.IsFixedPt T z := by
  refine fixedPt_of_liminf_relativeRadius_lt_lifschitzChar hk (fun x y hle n hn ↦ ?_) hbd
  obtain ⟨L, hL_tendsto, hL_le⟩ := hlim x y hle n hn
  rwa [hL_tendsto.liminf_eq]

/-- Corollary (L759--766): if `T : X → X` on a complete metric space satisfies
`edist (T^[n] x) (T^[n] y) ≤ ENNReal.ofReal k * relativeRadius x (iterOrbit T y)` for all `n ≥ 1`
and all `x, y : X` with `relativeRadius x (iterOrbit T y) ≤ relativeRadius x (iterOrbit T x)`,
where `ENNReal.ofReal k < lifschitzChar X` and some iteration orbit is bounded, then `T` has a fixed
point. -/
theorem fixedPt_of_orbitLipschitz_on_sublevel_lt_lifschitzChar
    {X : Type*} [MetricSpace X] [CompleteSpace X] {T : X → X} {k : ℝ}
    (hk : ENNReal.ofReal k < lifschitzChar X)
    (hsub : ∀ n : ℕ, 1 ≤ n → ∀ x y : X,
      relativeRadius x (iterOrbit T y) ≤ relativeRadius x (iterOrbit T x) →
      edist (T^[n] x) (T^[n] y) ≤ ENNReal.ofReal k * relativeRadius x (iterOrbit T y))
    (hbd : ∃ x₀ : X, Bornology.IsBounded (iterOrbit T x₀)) :
    ∃ z : X, Function.IsFixedPt T z := by
  refine fixedPt_of_liminf_relativeRadius_lt_lifschitzChar hk (fun x y hle n hn ↦ ?_) hbd
  have hrel_n : relativeRadius (T^[n] x) (iterOrbit T (T^[n] y)) ≤
      ENNReal.ofReal k * relativeRadius x (iterOrbit T y) := by
    refine relativeRadius_le_iff.mpr fun z hz ↦ ?_
    obtain ⟨j, rfl⟩ := mem_iterOrbit_iff.mp hz
    rw [← Function.iterate_add_apply, Nat.add_comm j n, Function.iterate_add_apply]
    have hle_j : relativeRadius x (iterOrbit T (T^[j] y)) ≤ relativeRadius x (iterOrbit T x) :=
      (relativeRadius_mono x (iterOrbit_iterate_subset T j y)).trans hle
    exact (hsub n hn x (T^[j] y) hle_j).trans
      (mul_le_mul_of_nonneg_left (relativeRadius_mono x (iterOrbit_iterate_subset T j y)) zero_le)
  apply Filter.liminf_le_of_le
  · isBoundedDefault
  · intro b hb
    obtain ⟨m, hbm, hm⟩ :=
      (hb.and (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hm⟩)).exists
    have hsub_m : iterOrbit T (T^[m] y) ⊆ iterOrbit T (T^[n] y) := by
      rw [← Nat.sub_add_cancel hm, Function.iterate_add_apply]
      exact iterOrbit_iterate_subset T (m - n) (T^[n] y)
    exact hbm.trans ((relativeRadius_mono (T^[n] x) hsub_m).trans hrel_n)

/-- Theorem `\ref{Li}` (L255--257, Lifschitz's fixed-point theorem): every uniformly
`k`-Lipschitzian self-mapping `T : X → X` on a nonempty bounded complete metric space `X` with
`ENNReal.ofReal k < lifschitzChar X` admits a fixed point. -/
theorem lifschitz_fixedPt_theorem
    {X : Type*} [MetricSpace X] [CompleteSpace X] [BoundedSpace X] [Nonempty X]
    {T : X → X} {k : ℝ} (hT : IsUniformlyLipschitz T k)
    (hk : ENNReal.ofReal k < lifschitzChar X) :
    ∃ z : X, Function.IsFixedPt T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let _ : SemigroupAction (Multiplicative ℕ+) X := pnatAction T
  have hbd : ∃ x : X,
      Bornology.IsBounded (@actionOrbit (Multiplicative ℕ+) X _ (pnatAction T) x) :=
    ⟨x₀, BoundedSpace.bounded_univ.subset (Set.subset_univ _)⟩
  obtain ⟨z, hz⟩ := commonFixedPt_of_isStrongOrbitLipschitzAction_lt_lifschitzChar
    hT.isOrbitUniformlyLipschitz.isStrongOrbitLipschitzAction_pnatAction hk hbd
  exact ⟨z, isCommonFixedPt_pnatAction_iff.mp hz⟩

end SingleMappingCorollaries

/-! ### Separating Example (Example L699) and Optimality Witness (Remark L771) -/

section ExamplesAndSharpness

/-- Separating self-map on `[0, 1]` from Example L699: `T(x) = x ^ 2` for `x ∈ [0, 1)` and
`T(1) = 0`. -/
noncomputable def sqZeroMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if (x : ℝ) < 1 then ⟨(x : ℝ) ^ 2, sq_nonneg _, pow_le_one₀ x.2.1 x.2.2⟩
  else ⟨0, le_rfl, zero_le_one⟩

@[simp, grind =]
theorem sqZeroMap_of_lt {x : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) < 1) :
    sqZeroMap x = ⟨(x : ℝ) ^ 2, sq_nonneg _, pow_le_one₀ x.2.1 x.2.2⟩ := by
  simp [sqZeroMap, hx]

@[simp, grind =]
theorem sqZeroMap_one :
    sqZeroMap ⟨1, zero_le_one, le_rfl⟩ = ⟨0, le_rfl, zero_le_one⟩ := by
  simp [sqZeroMap]

private lemma sqZeroMap_iterate_of_lt {x : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) < 1) (m : ℕ) :
    (sqZeroMap^[m] x : ℝ) = (x : ℝ) ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hlt : (sqZeroMap^[k] x : ℝ) < 1 := by
      rw [ih]
      exact pow_lt_one₀ x.2.1 hx (Nat.ne_of_gt (Nat.two_pow_pos k))
    have hsub : sqZeroMap^[k] x =
        ⟨(x : ℝ) ^ (2 ^ k), pow_nonneg x.2.1 _, pow_le_one₀ x.2.1 x.2.2⟩ :=
      Subtype.ext ih
    have hlt' :
        ((⟨(x : ℝ) ^ (2 ^ k), pow_nonneg x.2.1 _, pow_le_one₀ x.2.1 x.2.2⟩ :
          Set.Icc (0 : ℝ) 1) : ℝ) < 1 := by
      simpa [hsub] using hlt
    rw [hsub, sqZeroMap_of_lt hlt']
    change ((x : ℝ) ^ (2 ^ k)) ^ 2 = (x : ℝ) ^ (2 ^ (k + 1))
    rw [← pow_mul, Nat.pow_succ]

private lemma sqZeroMap_iterate_one_of_pos {m : ℕ} (hm : 1 ≤ m) :
    sqZeroMap^[m] ⟨1, zero_le_one, le_rfl⟩ = ⟨0, le_rfl, zero_le_one⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  induction k with
  | zero => exact sqZeroMap_one
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (Nat.succ_pos j), sqZeroMap_of_lt zero_lt_one]
    ext
    simp

private lemma tendsto_rpow_two_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun m : ℕ ↦ r ^ (2 ^ m)) Filter.atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
    (Filter.tendsto_atTop_mono (fun _ ↦ Nat.le_of_lt Nat.lt_two_pow_self) tendsto_id)

private lemma sqZeroMap_relativeRadius_eq (x y : Set.Icc (0 : ℝ) 1) :
    relativeRadius x (iterOrbit sqZeroMap y) =
      ENNReal.ofReal (max (x : ℝ) ((y : ℝ) - (x : ℝ))) := by
  by_cases hy : (y : ℝ) < 1
  · refine le_antisymm ?_ ?_
    · refine relativeRadius_le_iff.mpr fun z hz ↦ ?_
      obtain ⟨m, rfl⟩ := mem_iterOrbit_iff.mp hz
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq, sqZeroMap_iterate_of_lt hy m]
      refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_, ?_⟩)
      · have hle : (y : ℝ) ^ (2 ^ m) ≤ (y : ℝ) :=
          pow_le_of_le_one y.2.1 y.2.2 (Nat.one_le_iff_ne_zero.mp Nat.one_le_two_pow)
        have h1 : (y : ℝ) - (x : ℝ) ≤ max (x : ℝ) ((y : ℝ) - (x : ℝ)) := le_max_right _ _
        linarith
      · have h0 : 0 ≤ (y : ℝ) ^ (2 ^ m) := pow_nonneg y.2.1 _
        have h1 : (x : ℝ) ≤ max (x : ℝ) ((y : ℝ) - (x : ℝ)) := le_max_left _ _
        linarith
    · have h0 : ENNReal.ofReal ((y : ℝ) - (x : ℝ)) ≤ relativeRadius x (iterOrbit sqZeroMap y) := by
        have hmem := edist_le_relativeRadius (mem_iterOrbit_self sqZeroMap y) (x := x)
        rw [edist_dist, Subtype.dist_eq, Real.dist_eq] at hmem
        have habs : (y : ℝ) - (x : ℝ) ≤ |(x : ℝ) - (y : ℝ)| :=
          (neg_le_abs ((x : ℝ) - (y : ℝ))).trans_eq' (by ring)
        exact (ENNReal.ofReal_le_ofReal habs).trans hmem
      have h1 : ENNReal.ofReal (x : ℝ) ≤ relativeRadius x (iterOrbit sqZeroMap y) := by
        have htend : Filter.Tendsto (fun m : ℕ ↦ (y : ℝ) ^ (2 ^ m)) Filter.atTop (𝓝 0) :=
          tendsto_rpow_two_pow_zero y.2.1 hy
        have hdist_tend : Filter.Tendsto
            (fun m : ℕ ↦ dist x (sqZeroMap^[m] y)) Filter.atTop (𝓝 (x : ℝ)) := by
          have heq : (fun m : ℕ ↦ dist x (sqZeroMap^[m] y)) =
              fun m : ℕ ↦ |(x : ℝ) - (y : ℝ) ^ (2 ^ m)| := by
            ext m
            rw [Subtype.dist_eq, Real.dist_eq, sqZeroMap_iterate_of_lt hy m]
          rw [heq]
          have habs : Filter.Tendsto (fun m : ℕ ↦ |(x : ℝ) - (y : ℝ) ^ (2 ^ m)|)
              Filter.atTop (𝓝 |(x : ℝ) - 0|) :=
            (tendsto_const_nhds.sub htend).abs
          simpa [abs_of_nonneg x.2.1] using habs
        have hle_real : (x : ℝ) ≤ relRadius x (iterOrbit sqZeroMap y) :=
          le_of_tendsto' hdist_tend fun m ↦
            dist_le_relRadius_of_isBounded (BoundedSpace.bounded_univ.subset (Set.subset_univ _))
              (iterate_mem_iterOrbit sqZeroMap m y)
        rw [relRadius_def] at hle_real
        rw [← ENNReal.ofReal_toReal
          (relativeRadius_ne_top_of_isBounded
            (BoundedSpace.bounded_univ.subset (Set.subset_univ _)) x)]
        exact ENNReal.ofReal_le_ofReal hle_real
      rcases le_total (x : ℝ) ((y : ℝ) - (x : ℝ)) with hle | hle
      · rwa [max_eq_right hle]
      · rwa [max_eq_left hle]
  · have hy1 : y = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext (le_antisymm y.2.2 (not_lt.mp hy))
    subst hy1
    refine le_antisymm ?_ ?_
    · refine relativeRadius_le_iff.mpr fun z hz ↦ ?_
      obtain ⟨m, rfl⟩ := mem_iterOrbit_iff.mp hz
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
      rcases m with _ | k
      · simp only [Function.iterate_zero_apply]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonpos (sub_nonpos.mpr x.2.2), neg_sub]
        exact le_max_right (x : ℝ) (1 - (x : ℝ))
      · rw [sqZeroMap_iterate_one_of_pos (Nat.succ_pos k)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [sub_zero, abs_of_nonneg x.2.1]
        exact le_max_left (x : ℝ) (1 - (x : ℝ))
    · have h0 := edist_le_relativeRadius (mem_iterOrbit_self sqZeroMap ⟨1, zero_le_one, le_rfl⟩)
        (x := x)
      have h1 :=
        edist_le_relativeRadius (iterate_mem_iterOrbit sqZeroMap 1 ⟨1, zero_le_one, le_rfl⟩)
          (x := x)
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq] at h0 h1
      rw [sqZeroMap_iterate_one_of_pos le_rfl] at h1
      simp only [sub_zero, abs_of_nonneg x.2.1] at h1
      have h0' : ENNReal.ofReal (1 - (x : ℝ)) ≤
          relativeRadius x (iterOrbit sqZeroMap ⟨1, zero_le_one, le_rfl⟩) :=
        (ENNReal.ofReal_le_ofReal (by rw [abs_of_nonpos (sub_nonpos.mpr x.2.2), neg_sub])).trans h0
      rcases le_total (x : ℝ) (1 - (x : ℝ)) with hle | hle
      · rwa [max_eq_right hle]
      · rwa [max_eq_left hle]

/-- Example L699 (part 1): the semigroup action generated by `sqZeroMap` on `[0, 1]` satisfies
condition `(\ref{star})` (`SatisfiesLifschitzOrbitCondition`) with `k = 1`. -/
theorem satisfiesLifschitzOrbitCondition_pnatAction_sqZeroMap :
    @SatisfiesLifschitzOrbitCondition (Multiplicative ℕ+) (Set.Icc (0 : ℝ) 1) _ _
      (pnatAction sqZeroMap) 1 := by
  let _ : SemigroupAction (Multiplicative ℕ+) (Set.Icc (0 : ℝ) 1) := pnatAction sqZeroMap
  intro x y hle s
  simp only [← iterOrbit_eq_actionOrbit] at hle ⊢
  rw [sqZeroMap_relativeRadius_eq x y, sqZeroMap_relativeRadius_eq x x] at hle
  simp only [sub_self, max_eq_left x.2.1] at hle
  have hyx : (y : ℝ) - (x : ℝ) ≤ (x : ℝ) := by
    have hmax : max (x : ℝ) ((y : ℝ) - (x : ℝ)) ≤ (x : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff x.2.1).mp hle
    exact (le_max_right (x : ℝ) ((y : ℝ) - (x : ℝ))).trans hmax
  rw [sqZeroMap_relativeRadius_eq x y, max_eq_left hyx, ENNReal.ofReal_one, one_mul]
  set n : ℕ := (s.toAdd : ℕ)
  have hn : 1 ≤ n := s.toAdd.pos
  have hxn_le : (sqZeroMap^[n] x : ℝ) ≤ (x : ℝ) := by
    by_cases hx : (x : ℝ) < 1
    · rw [sqZeroMap_iterate_of_lt hx n]
      exact pow_le_of_le_one x.2.1 x.2.2 (Nat.one_le_iff_ne_zero.mp Nat.one_le_two_pow)
    · have hx1 : x = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext (le_antisymm x.2.2 (not_lt.mp hx))
      rw [hx1, sqZeroMap_iterate_one_of_pos hn]
      exact zero_le_one
  have hex_m : ∃ m : ℕ, n ≤ m ∧ (sqZeroMap^[m] y : ℝ) ≤ (x : ℝ) := by
    by_cases hy : (y : ℝ) < 1
    · rcases eq_or_lt_of_le x.2.1 with hx0 | hx_pos
      · have hy0 : y = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext (by linarith [y.2.1])
        refine ⟨n, le_rfl, ?_⟩
        rw [hy0, sqZeroMap_iterate_of_lt zero_lt_one n]
        simp [← hx0]
      · have htend : Filter.Tendsto (fun m : ℕ ↦ (y : ℝ) ^ (2 ^ m)) Filter.atTop (𝓝 0) :=
          tendsto_rpow_two_pow_zero y.2.1 hy
        obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hx_pos))
        refine ⟨max n M, le_max_left n M, ?_⟩
        rw [sqZeroMap_iterate_of_lt hy (max n M)]
        exact (hM (max n M) (le_max_right n M)).le
    · have hy1 : y = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext (le_antisymm y.2.2 (not_lt.mp hy))
      refine ⟨n + 1, Nat.le_succ n, ?_⟩
      rw [hy1, sqZeroMap_iterate_one_of_pos (Nat.succ_pos n)]
      exact x.2.1
  obtain ⟨m, hm, hym_le⟩ := hex_m
  let j : ℕ+ := ⟨m - n + 1, Nat.succ_pos _⟩
  let t : WithOne (Multiplicative ℕ+) := (Multiplicative.ofAdd j : Multiplicative ℕ+)
  refine (iInf_le (fun t' : WithOne (Multiplicative ℕ+) ↦
    relativeRadius ((pnatAction sqZeroMap).smul s x)
      (@actionOrbit (Multiplicative ℕ+) (Set.Icc (0 : ℝ) 1) _ (pnatAction sqZeroMap)
        (withOneAct t' ((pnatAction sqZeroMap).smul s y)))) t).trans ?_
  rw [withOneAct_coe, ← iterOrbit_eq_actionOrbit]
  change relativeRadius (sqZeroMap^[n] x)
      (iterOrbit sqZeroMap (sqZeroMap^[(j : ℕ)] (sqZeroMap^[n] y))) ≤
    ENNReal.ofReal (x : ℝ)
  rw [← Function.iterate_add_apply, show (j : ℕ) + n = m + 1 from by dsimp [j]; omega,
    sqZeroMap_relativeRadius_eq]
  refine ENNReal.ofReal_le_ofReal (max_le hxn_le ?_)
  have hym1_le : (sqZeroMap^[m + 1] y : ℝ) ≤ (sqZeroMap^[m] y : ℝ) := by
    rw [Function.iterate_succ_apply']
    by_cases hym : (sqZeroMap^[m] y : ℝ) < 1
    · have hsub : sqZeroMap^[m] y =
          ⟨(sqZeroMap^[m] y : ℝ), (sqZeroMap^[m] y).2.1, (sqZeroMap^[m] y).2.2⟩ := rfl
      rw [hsub, sqZeroMap_of_lt hym]
      exact sq_le (sqZeroMap^[m] y).2.1 (sqZeroMap^[m] y).2.2
    · have hym1 : sqZeroMap^[m] y = ⟨1, zero_le_one, le_rfl⟩ :=
        Subtype.ext (le_antisymm (sqZeroMap^[m] y).2.2 (not_lt.mp hym))
      rw [hym1, sqZeroMap_one]
      exact zero_le_one
  linarith [(sqZeroMap^[n] x).2.1]

/-- Example L699 (part 2): `sqZeroMap` is NOT orbit uniformly `k`-Lipschitzian for any `k < 2`. -/
theorem not_isOrbitUniformlyLipschitz_sqZeroMap_of_lt_two {k : ℝ} (hk : k < 2) :
    ¬ IsOrbitUniformlyLipschitz sqZeroMap k := by
  intro h
  let k' : ℝ := max k 0
  have hk'_nn : 0 ≤ k' := le_max_right k 0
  have hk'_lt : k' < 2 := max_lt hk zero_lt_two
  have hpow_lim : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 ^ (n + 1))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_two_pow_zero (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hlim_n : Filter.Tendsto
      (fun n : ℕ ↦ 2 * (1 - (1 / 2 : ℝ) ^ (2 ^ (n + 1)))) Filter.atTop (𝓝 2) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ (2 ^ (n + 1)))
        Filter.atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hpow_lim
    simpa using tendsto_const_nhds.mul h1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim_n.eventually (lt_mem_nhds hk'_lt))
  set n : ℕ := N + 1
  have hN_gt : k' < 2 * (1 - (1 / 2 : ℝ) ^ (2 ^ n)) := hN N le_rfl
  have hcont : Continuous (fun r : ℝ ↦ 2 * r ^ (2 ^ n - 1) * (1 - (1 / 2 : ℝ) ^ (2 ^ n))) := by
    fun_prop
  have hat1 : Filter.Tendsto
      (fun r : ℝ ↦ 2 * r ^ (2 ^ n - 1) * (1 - (1 / 2 : ℝ) ^ (2 ^ n))) (𝓝 1)
      (𝓝 (2 * (1 - (1 / 2 : ℝ) ^ (2 ^ n)))) := by
    simpa using (hcont.tendsto 1)
  have hnhds : ∀ᶠ r in 𝓝 (1 : ℝ),
      k' < 2 * r ^ (2 ^ n - 1) * (1 - (1 / 2 : ℝ) ^ (2 ^ n)) :=
    hat1.eventually (lt_mem_nhds hN_gt)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  let r : ℝ := max (1 / 2) (1 - δ / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt : r < 1 := max_lt (by norm_num) (by linarith)
  have hr_bound : k' < 2 * r ^ (2 ^ n - 1) * (1 - (1 / 2 : ℝ) ^ (2 ^ n)) := by
    refine hball ?_
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr_lt.le), neg_sub]
    have hge : 1 - δ / 2 ≤ r := le_max_right _ _
    linarith
  let y : Set.Icc (0 : ℝ) 1 := ⟨r, hr_pos.le, hr_lt.le⟩
  let x : Set.Icc (0 : ℝ) 1 := ⟨r / 2, by linarith, by linarith⟩
  have hx_lt : (x : ℝ) < 1 := by change r / 2 < 1; linarith
  have hrel : relativeRadius x (iterOrbit sqZeroMap y) = ENNReal.ofReal (r / 2) := by
    rw [sqZeroMap_relativeRadius_eq x y]
    congr 1
    change max (r / 2) (r - r / 2) = r / 2
    rw [show r - r / 2 = r / 2 by ring, max_self]
  have hle := h n (Nat.succ_pos N) x y
  rw [hrel, edist_dist, Subtype.dist_eq, Real.dist_eq,
    sqZeroMap_iterate_of_lt hx_lt n, sqZeroMap_iterate_of_lt hr_lt n] at hle
  have hdiff_nn : 0 ≤ (y : ℝ) ^ (2 ^ n) - (x : ℝ) ^ (2 ^ n) :=
    sub_nonneg.mpr
      (pow_le_pow_left₀ x.2.1 (show (x : ℝ) ≤ (y : ℝ) by change r / 2 ≤ r; linarith) _)
  have hreal_le : (y : ℝ) ^ (2 ^ n) - (x : ℝ) ^ (2 ^ n) ≤ k' * (r / 2) := by
    have hkk' : ENNReal.ofReal k = ENNReal.ofReal k' := by
      rcases le_total k 0 with hk0 | hk0
      · simp [k', max_eq_right hk0, ENNReal.ofReal_of_nonpos hk0]
      · simp [k', max_eq_left hk0]
    rw [hkk', ← ENNReal.ofReal_mul hk'_nn, abs_sub_comm, abs_of_nonneg hdiff_nn] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk'_nn (by linarith))).mp hle
  have hexpand : (y : ℝ) ^ (2 ^ n) - (x : ℝ) ^ (2 ^ n) =
      (2 * r ^ (2 ^ n - 1) * (1 - (1 / 2 : ℝ) ^ (2 ^ n))) * (r / 2) := by
    have h2n : 2 ^ n = (2 ^ n - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
    have hpow : r ^ (2 ^ n) = r ^ (2 ^ n - 1) * r := by
      conv_lhs => rw [h2n, pow_succ]
    have hpow2 : (r / 2) ^ (2 ^ n) = r ^ (2 ^ n - 1) * r * (1 / 2 : ℝ) ^ (2 ^ n) := by
      rw [div_pow, div_eq_mul_inv, ← inv_pow, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, hpow]
    change r ^ (2 ^ n) - (r / 2) ^ (2 ^ n) = _
    rw [hpow, hpow2]
    ring
  rw [hexpand] at hreal_le
  nlinarith [show (0 : ℝ) < r / 2 by linarith]

/-- The map `sqZeroMap` on `[0, 1]` is discontinuous at `1`. -/
theorem not_continuous_sqZeroMap : ¬ Continuous sqZeroMap := by
  intro h
  let onePt : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp h onePt (1 / 4) (by norm_num)
  let r : ℝ := max (1 / 2) (1 - δ / 2)
  have hr_half : (1 / 2 : ℝ) ≤ r := le_max_left _ _
  have hr_lt : r < 1 := max_lt (by norm_num) (by linarith)
  have hr_ge : 1 - δ / 2 ≤ r := le_max_right _ _
  let x : Set.Icc (0 : ℝ) 1 := ⟨r, by linarith, hr_lt.le⟩
  have hdist_x : dist x onePt < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |r - 1| < δ
    rw [abs_of_nonpos (sub_nonpos.mpr hr_lt.le), neg_sub]
    linarith
  have hdist_fx : dist (sqZeroMap x) (sqZeroMap onePt) < 1 / 4 := hδ x hdist_x
  rw [sqZeroMap_of_lt hr_lt, sqZeroMap_one, Subtype.dist_eq, Real.dist_eq] at hdist_fx
  change |r ^ 2 - 0| < 1 / 4 at hdist_fx
  rw [sub_zero, abs_of_nonneg (sq_nonneg r)] at hdist_fx
  nlinarith

/-- The map `sqZeroMap` on `[0, 1]` is not uniformly `k`-Lipschitzian for any `k : ℝ`. -/
theorem not_isUniformlyLipschitz_sqZeroMap (k : ℝ) :
    ¬ IsUniformlyLipschitz sqZeroMap k := by
  intro h
  have hlip : LipschitzWith (Real.toNNReal k) sqZeroMap := by
    intro x y
    simpa [ENNReal.ofReal] using h 1 le_rfl x y
  exact not_continuous_sqZeroMap hlip.continuous

/-- The semigroup action on `[0, 1]` generated by `sqZeroMap` is not a `k`-Lipschitzian action
for any `k : ℝ`. -/
theorem not_isLipschitzAction_pnatAction_sqZeroMap (k : ℝ) :
    ¬ @IsLipschitzAction (Multiplicative ℕ+) (Set.Icc (0 : ℝ) 1) _ _ (pnatAction sqZeroMap) k :=
  fun h ↦ not_isUniformlyLipschitz_sqZeroMap k ((isLipschitzAction_pnatAction_iff sqZeroMap k).mp h)

/-- Unconditional non-degenerate joint-hypothesis witness showing that the hypotheses of
`commonFixedPt_of_satisfiesLifschitzOrbitCondition` are simultaneously satisfied on the nontrivial
complete metric space `[0, 1]` by the semigroup action generated by `sqZeroMap` with `k = 1`. -/
theorem nonvacuous_commonFixedPt_of_satisfiesLifschitzOrbitCondition :
    let _ : SemigroupAction (Multiplicative ℕ+) (Set.Icc (0 : ℝ) 1) := pnatAction sqZeroMap
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧
    ENNReal.ofReal 1 < lifschitzChar (Set.Icc (0 : ℝ) 1) ∧
    SatisfiesLifschitzOrbitCondition (Multiplicative ℕ+) (Set.Icc (0 : ℝ) 1) 1 ∧
    (∃ x₀ : Set.Icc (0 : ℝ) 1, Bornology.IsBounded (actionOrbit (Multiplicative ℕ+) x₀)) ∧
    (∃ z : Set.Icc (0 : ℝ) 1, IsCommonFixedPt (Multiplicative ℕ+) z) := by
  let _ : SemigroupAction (Multiplicative ℕ+) (Set.Icc (0 : ℝ) 1) := pnatAction sqZeroMap
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩,
      fun h ↦ zero_ne_one (congr_arg Subtype.val h)⟩⟩
  have hk : ENNReal.ofReal 1 < lifschitzChar (Set.Icc (0 : ℝ) 1) := by
    rw [lifschitzChar_Icc_zero_one, ENNReal.ofReal_one]
    norm_num
  have hstar : SatisfiesLifschitzOrbitCondition (Multiplicative ℕ+) (Set.Icc (0 : ℝ) 1) 1 :=
    satisfiesLifschitzOrbitCondition_pnatAction_sqZeroMap
  have hbd : ∃ x₀ : Set.Icc (0 : ℝ) 1,
      Bornology.IsBounded (actionOrbit (Multiplicative ℕ+) x₀) :=
    ⟨⟨0, le_rfl, zero_le_one⟩, BoundedSpace.bounded_univ.subset (Set.subset_univ _)⟩
  exact ⟨hnt, hk, hstar, hbd, commonFixedPt_of_satisfiesLifschitzOrbitCondition hk hstar hbd⟩

/-- Remark L771 (sharpness of `ENNReal.ofReal k < lifschitzChar X` in Theorem `\ref{main}`):
`Metric.orbitFlipMap` on `[0, 1]` satisfies `SatisfiesLifschitzOrbitCondition` with
`k = 2 = lifschitzCharReal (Set.Icc (0 : ℝ) 1)`. -/
theorem satisfiesLifschitzOrbitCondition_pnatAction_orbitFlipMap :
    @SatisfiesLifschitzOrbitCondition (Multiplicative ℕ+) (Set.Icc (0 : ℝ) 1) _ _
      (pnatAction orbitFlipMap) 2 := by
  let _ : SemigroupAction (Multiplicative ℕ+) (Set.Icc (0 : ℝ) 1) := pnatAction orbitFlipMap
  exact IsStrongOrbitLipschitzAction.satisfiesLifschitzOrbitCondition
    isStrongOrbitLipschitzAction_pnatAction_orbitFlipMap

/-- Remark L771: `Metric.orbitFlipMap` has no fixed point on `[0, 1]`. -/
theorem no_fixedPt_orbitFlipMap : ∀ z : Set.Icc (0 : ℝ) 1, ¬ Function.IsFixedPt orbitFlipMap z := by
  intro z hz
  by_cases hlt : (z : ℝ) < 1
  · have h1 : (orbitFlipMap z : ℝ) = 1 := congr_arg Subtype.val (orbitFlipMap_of_lt hlt)
    rw [hz] at h1
    linarith
  · have hz1 : z = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext (le_antisymm z.2.2 (not_lt.mp hlt))
    have h0 : (orbitFlipMap z : ℝ) = 0 := by
      rw [hz1]
      exact congr_arg Subtype.val orbitFlipMap_one
    rw [hz, hz1] at h0
    norm_num at h0

end ExamplesAndSharpness

end Papers.arxiv_2306_14303
