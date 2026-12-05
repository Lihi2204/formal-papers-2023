module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parastoo Sadeghi, Chien-Hung Chien, "On the
   connection between the ABS perturbation methodology and differential privacy",
   arXiv:2303.13771 (v1), https://arxiv.org/abs/2303.13771. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13771.NoiseDistribution
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Differential Privacy Analysis and Parameter Optimization for the ABS TableBuilder Mechanism

This module formalizes the differential privacy definitions, exact `(ε, δ)`-DP characterization,
plateau-avoiding parameter optimization, design guide, and concrete dataset instantiation from
Sadeghi and Chien (`arXiv:2303.13771v1`):

1. **Approximate and pure differential privacy**: `IsApproxDPMechanism` and `IsPureDPMechanism`
   for mechanisms `M : X → PMF Y` into general measurable output spaces `Y`, discrete set
   characterization `isApproxDPMechanism_iff_forall_set`, parameter monotonicity
   `IsApproxDPMechanism.mono`, measurable post-processing invariance `IsApproxDPMechanism.map`,
   bridge `isDifferentiallyPrivate_toMeasure_of_isApproxDPMechanism` to
   `InformationTheory.IsDifferentiallyPrivate` on finite product datasets `Fin n → Record` under
   `InformationTheory.AdjacentDatasets`, and non-negative integer-clamped counting mechanisms
   `nonnegCountingMechanism` for `IsNatCountingQuery`.
2. **Privacy-loss set and exact `(ε, δ)`-DP characterization**: the privacy-loss exceeding set
   `privacyLossSet`, exact interval characterizations `privacyLossSet_eq_Icc_ceil` and
   `privacyLossSet_eq_Icc`, closed-form privacy leakage `tableBuilderDelta`, lower bound
   `tableBuilderPmfReal_neg_le_tableBuilderDelta`, range bounds `tableBuilderDelta_pos` and
   `tableBuilderDelta_le_one`, approximate DP guarantee `proposition_2_tableBuilder_dp` (and its
   variance-parameterized form `proposition_2_tableBuilder_dp_of_variance` and `ℕ`-valued variant
   `proposition_2_nonneg_dp`), tightness `proposition_2_tableBuilder_delta_tight`, and the large-`ε`
   plateau identity `tableBuilderDelta_plateau`.
3. **Optimal parameter selection and asymptotics**: floor regime characterization
   `floor_half_sub_div_eq_neg_iff`, strict monotonicity of `tableBuilderNormConst` and strict
   antitonicity of the boundary tail mass `tableBuilderTailMass_strictAnti`, optimal parameter
   definitions `optGamma`, `optVar`, `optDelta` (with the sign repair `+ ι` for `0 < -ι`),
   closed-form identities, exact `(ε, δ)`-DP and tightness (`proposition_3_optimal_tableBuilder_dp`,
   `proposition_3_optimal_tableBuilder_delta_tight`), and left-sided limits as `ι → 0⁻`
   (`tendsto_optVar_zero_left`, `tendsto_optDelta_zero_left`).
4. **TableBuilder noise design guide and dataset witness**: exponential tail decay bound
   `optDelta_le_exp_neg_third`, existence of a unique minimal support parameter `D_star` meeting
   any target `(ε, δTarget)` (`design_guide_exists_min_support`), admissibility of the benchmark
   schedule `example1_schedule_admissible`, and a concrete intended-domain instantiation on
   `Fin n → Bool` (`dataset_counting_query_dp_witness`).

## Main declarations

- `Papers.arxiv_2303_13771.IsApproxDPMechanism`,
  `Papers.arxiv_2303_13771.IsPureDPMechanism`,
  `Papers.arxiv_2303_13771.IsApproxDPMechanism.mono`,
  `Papers.arxiv_2303_13771.IsApproxDPMechanism.map`,
  `Papers.arxiv_2303_13771.isApproxDPMechanism_iff_forall_set`,
  `Papers.arxiv_2303_13771.isDifferentiallyPrivate_toMeasure_of_isApproxDPMechanism`:
  approximate `(ε, δ)`-DP and `ε`-pure DP predicates, post-processing, and bridge to dataset DP.
- `Papers.arxiv_2303_13771.IsNatCountingQuery`,
  `Papers.arxiv_2303_13771.nonnegCountingMechanism`: natural-valued counting queries and
  non-negative `PMF ℕ` mechanisms.
- `Papers.arxiv_2303_13771.privacyLossSet`,
  `Papers.arxiv_2303_13771.privacyLossSet_eq_Icc_ceil`,
  `Papers.arxiv_2303_13771.privacyLossSet_eq_Icc`,
  `Papers.arxiv_2303_13771.tableBuilderDelta`,
  `Papers.arxiv_2303_13771.tableBuilderDelta_eq_sum_privacyLossSet`,
  `Papers.arxiv_2303_13771.tableBuilderPmfReal_neg_le_tableBuilderDelta`,
  `Papers.arxiv_2303_13771.tableBuilderDelta_pos`,
  `Papers.arxiv_2303_13771.tableBuilderDelta_le_one`: privacy-loss set and exact leakage formula.
- `Papers.arxiv_2303_13771.proposition_2_tableBuilder_dp`,
  `Papers.arxiv_2303_13771.proposition_2_tableBuilder_dp_of_variance`,
  `Papers.arxiv_2303_13771.proposition_2_nonneg_dp`,
  `Papers.arxiv_2303_13771.proposition_2_tableBuilder_delta_tight`,
  `Papers.arxiv_2303_13771.tableBuilderDelta_plateau`: exact `(ε, δ)`-DP, tightness, and plateau.
- `Papers.arxiv_2303_13771.floor_half_sub_div_eq_neg_iff`,
  `Papers.arxiv_2303_13771.tableBuilderNormConst_strictMono`,
  `Papers.arxiv_2303_13771.tableBuilderTailMass_strictAnti`,
  `Papers.arxiv_2303_13771.optGamma`, `Papers.arxiv_2303_13771.optVar`,
  `Papers.arxiv_2303_13771.optDelta`, `Papers.arxiv_2303_13771.one_le_of_iota_bounds`,
  `Papers.arxiv_2303_13771.optGamma_mem_Ico`,
  `Papers.arxiv_2303_13771.tableBuilderDelta_optGamma_eq`,
  `Papers.arxiv_2303_13771.proposition_3_optimal_tableBuilder_dp`,
  `Papers.arxiv_2303_13771.tendsto_optVar_zero_left`,
  `Papers.arxiv_2303_13771.tendsto_optDelta_zero_left`: optimal parameter selection and limits.
- `Papers.arxiv_2303_13771.optDelta_le_exp_neg_third`,
  `Papers.arxiv_2303_13771.design_guide_exists_min_support`,
  `Papers.arxiv_2303_13771.example1_schedule_admissible`,
  `Papers.arxiv_2303_13771.dataset_counting_query_dp_witness`: design guide and dataset witness.
- `Papers.arxiv_2303_13771.privacyLossSet_boundary_counterexample`,
  `Papers.arxiv_2303_13771.prop3_minus_iota_counterexample`: counterexamples for the boundary
  equality in Eq. (`\eqref{eq:Estar22}`) and the sign of `ι` in Proposition 3.

## Source correspondence

In `ARXIV.tex` (`arXiv:2303.13771v1`):
- Section 2, Definition 1:
  `IsApproxDPMechanism`, `IsPureDPMechanism`, `IsApproxDPMechanism.mono`,
  `IsApproxDPMechanism.map`, `isApproxDPMechanism_iff_forall_set`,
  `isDifferentiallyPrivate_toMeasure_of_isApproxDPMechanism`.
- Section 3.1, non-negative query assumption `q(x) ≥ D`:
  `IsNatCountingQuery`, `nonnegCountingMechanism`, `nonnegCountingMechanism_apply_of_le`.
- Section 3.2:
  - Eqs. `\eqref{eq:deltazJ}`–`\eqref{eq:Estar22}`: `privacyLossSet`,
    `neg_natCast_mem_privacyLossSet`, `privacyLossSet_eq_Icc_ceil`, `privacyLossSet_eq_Icc`,
    `tableBuilderPmfReal_neg_le_tableBuilderDelta`.
  - Proposition 2, Eq. `\eqref{eq:deltafinal1}`: `tableBuilderDelta`,
    `tableBuilderDelta_eq_sum_privacyLossSet`, `tableBuilderDelta_pos`,
    `tableBuilderDelta_le_one`, `proposition_2_tableBuilder_dp`,
    `proposition_2_tableBuilder_dp_of_variance`, `proposition_2_nonneg_dp`,
    `proposition_2_tableBuilder_delta_tight`, `tableBuilderDelta_plateau`.
- Section 3.3:
  - Eqs. `\eqref{zstaropt21}`–`\eqref{eq:deltafinal21}`: `floor_half_sub_div_eq_neg_iff`,
    `tableBuilderNormConst_strictMono`, `tableBuilderTailMass_strictAnti`,
    `tableBuilderVar_mem_Ioc_of_gamma_mem_Ico`, `tableBuilderNormConst_mem_Ico_of_gamma_mem_Ico`,
    `tableBuilderDelta_mem_Ioc_of_gamma_mem_Ico`.
  - Eqs. `\eqref{eq:Vsolution2222}`–`\eqref{eq:delatasymp}` and Proposition 3
    (`\label{prop:deltaopt}`, Eqs. `\eqref{eq:pzopt}`–`\eqref{eq:deltafinalopt1}`): `optGamma`,
    `optVar`, `optDelta`, `tableBuilderPmfReal_optGamma_eq`, `optVar_eq`, `optDelta_eq`,
    `one_le_of_iota_bounds`, `optGamma_mem_Ico`, `tableBuilderDelta_optGamma_eq`,
    `proposition_3_optimal_tableBuilder_dp`, `proposition_3_optimal_tableBuilder_delta_tight`,
    `tendsto_optVar_zero_left`, `tendsto_optDelta_zero_left`.
- Section 3.4 and Example 1:
  `optDelta_le_exp_neg_third`, `design_guide_exists_min_support`,
  `example1_schedule_admissible`, `dataset_counting_query_dp_witness`.

## Formalization notes

In `ARXIV.tex` (`arXiv:2303.13771v1`):
1. **Section 3.2, Eq. (`\eqref{eq:Estar22}`)**: Replacing the strict inequality
   `z < 0.5 - ε / (2 γ)` in Eq. (`\eqref{eq:Estarsimp}`) by `z ≤ z* = ⌊0.5 - ε / (2 γ)⌋` includes
   the boundary integer `z = z*` whenever `0.5 - ε / (2 γ) ∈ ℤ ∩ (-D, 0]` (for example `D = 2`,
   `γ = 1`, `ε = 3`, where `p(-1) = e^3 p(-2)` so `-1 ∉ E*_{1,2}(3)`, witnessed in
   `privacyLossSet_boundary_counterexample`). Because `p(z*) - e^ε p(z* - 1) = 0` at any such
   boundary integer, Eq. (`\eqref{eq:deltafinal1}`) remains exact; `privacyLossSet_eq_Icc_ceil`
   gives the unconditional interval formula using `⌈0.5 - ε / (2 γ)⌉ - 1`, and
   `privacyLossSet_eq_Icc` states the floor formula away from integer boundary points.
2. **Section 3.3, Proposition 3 (`\label{prop:deltaopt}`,
   Eqs. (`\eqref{eq:pzopt}`)–(`\eqref{eq:deltafinalopt1}`)) and Section 3.4,
   Eq. (`\eqref{eq:optimalpmfmethod}`)**: Under the standing condition
   `0 < -ι ≤ 2 ε / (4 D^2 - 1)` (so `ι < 0`), writing `ε / (2 D - 1) - ι` in the exponent places
   `γ` strictly above `ε / (2 D - 1)`, violating Eq. (`\eqref{zstaropt31}`) and increasing `δ`
   beyond Eq. (`\eqref{eq:deltafinalopt1}`) (witnessed in `prop3_minus_iota_counterexample`).
   Replacing `- ι` by `+ ι` (as used in Eq. (`\eqref{eq:optimalpmfexample}`), where
   `0.5 / 49 - 4e-5 = ε / (2 D - 1) + ι`) restores Eq. (`\eqref{zstaropt31}`) and Proposition 3.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Filter Topology MeasureTheory

namespace Papers.arxiv_2303_13771

section DiscreteDifferentialPrivacy

/-- A randomized mechanism `M : X → PMF Y` into a measurable output space `Y` satisfies
`(ε, δ)`-approximate differential privacy with respect to dataset adjacency `Adj` if for all
adjacent datasets `x, x' : X`, the induced output measures `(M x).toMeasure` and
`(M x').toMeasure` are `(ε, δ)`-indistinguishable. -/
def IsApproxDPMechanism {X Y : Type*} [MeasurableSpace Y]
    (Adj : X → X → Prop) (M : X → PMF Y) (ε δ : ℝ) : Prop :=
  ∀ ⦃x x' : X⦄, Adj x x' →
    InformationTheory.IsApproxIndistinguishable ε δ (M x).toMeasure (M x').toMeasure

/-- Definitional unfolding of `IsApproxDPMechanism`. -/
lemma isApproxDPMechanism_def {X Y : Type*} [MeasurableSpace Y]
    (Adj : X → X → Prop) (M : X → PMF Y) (ε δ : ℝ) :
    IsApproxDPMechanism Adj M ε δ =
      (∀ ⦃x x' : X⦄, Adj x x' →
        InformationTheory.IsApproxIndistinguishable ε δ (M x).toMeasure (M x').toMeasure) := rfl

/-- Characterization of `IsApproxDPMechanism`. -/
@[grind =]
lemma isApproxDPMechanism_iff {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} {M : X → PMF Y} {ε δ : ℝ} :
    IsApproxDPMechanism Adj M ε δ ↔
      ∀ ⦃x x' : X⦄, Adj x x' →
        InformationTheory.IsApproxIndistinguishable ε δ (M x).toMeasure (M x').toMeasure :=
  Iff.rfl

/-- Eventwise characterization of `IsApproxDPMechanism` on a discrete measurable output space
`Y`, where every subset `E : Set Y` is measurable and `PMF.toMeasure` is automatically finite. -/
lemma isApproxDPMechanism_iff_forall_set {X Y : Type*} [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] {Adj : X → X → Prop} {M : X → PMF Y} {ε δ : ℝ} :
    IsApproxDPMechanism Adj M ε δ ↔
      ∀ ⦃x x' : X⦄, Adj x x' → ∀ E : Set Y,
        (M x).toMeasure.real E ≤ Real.exp ε * (M x').toMeasure.real E + δ ∧
          (M x').toMeasure.real E ≤ Real.exp ε * (M x).toMeasure.real E + δ := by
  simp only [isApproxDPMechanism_iff, InformationTheory.isApproxIndistinguishable_iff,
    InformationTheory.approxIndistinguishableReal_iff, measure_ne_top, ne_eq, not_false_eq_true,
    MeasurableSet.of_discrete, forall_const, true_and]

/-- A randomized mechanism `M : X → PMF Y` into a measurable output space `Y` satisfies `ε`-pure
differential privacy with respect to dataset adjacency `Adj` if it is `(ε, 0)`-approximately
differentially private. -/
def IsPureDPMechanism {X Y : Type*} [MeasurableSpace Y]
    (Adj : X → X → Prop) (M : X → PMF Y) (ε : ℝ) : Prop :=
  IsApproxDPMechanism Adj M ε 0

/-- Definitional unfolding of `IsPureDPMechanism`. -/
lemma isPureDPMechanism_def {X Y : Type*} [MeasurableSpace Y]
    (Adj : X → X → Prop) (M : X → PMF Y) (ε : ℝ) :
    IsPureDPMechanism Adj M ε = IsApproxDPMechanism Adj M ε 0 := rfl

/-- Characterization of `IsPureDPMechanism` as `(ε, 0)`-approximate differential privacy. -/
@[simp, grind =]
lemma isPureDPMechanism_iff {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} {M : X → PMF Y} {ε : ℝ} :
    IsPureDPMechanism Adj M ε ↔ IsApproxDPMechanism Adj M ε 0 := Iff.rfl

/-- Parameter monotonicity for `IsApproxDPMechanism`. -/
lemma IsApproxDPMechanism.mono {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} {M : X → PMF Y} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : IsApproxDPMechanism Adj M ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsApproxDPMechanism Adj M ε₂ δ₂ :=
  fun _ _ hadj ↦ (h hadj).mono hε hδ

/-- Measurable post-processing invariance for `IsApproxDPMechanism`: if `M : X → PMF Y` is
`(ε, δ)`-approximately differentially private and `f : Y → Y'` is measurable, then
`x ↦ (M x).map f` is also `(ε, δ)`-approximately differentially private. -/
lemma IsApproxDPMechanism.map {X Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {Adj : X → X → Prop} {M : X → PMF Y} {ε δ : ℝ}
    (h : IsApproxDPMechanism Adj M ε δ) (f : Y → Y') (hf : Measurable f) :
    IsApproxDPMechanism Adj (fun x ↦ (M x).map f) ε δ := by
  intro x x' hadj
  dsimp only
  rw [← PMF.toMeasure_map f (M x) hf, ← PMF.toMeasure_map f (M x') hf]
  exact (h hadj).map hf

/-- Bridge from `IsApproxDPMechanism` on `Fin n → Record` under
`InformationTheory.AdjacentDatasets` to `InformationTheory.IsDifferentiallyPrivate`. -/
lemma isDifferentiallyPrivate_toMeasure_of_isApproxDPMechanism {Record Y : Type*}
    [MeasurableSpace Y] {n : ℕ} {M : (Fin n → Record) → PMF Y} {ε δ : ℝ}
    (h : IsApproxDPMechanism InformationTheory.AdjacentDatasets M ε δ) :
    InformationTheory.IsDifferentiallyPrivate (fun S ↦ (M S).toMeasure) ε δ := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  exact fun _ _ hadj ↦ h hadj

/-- A natural-valued query `q : X → ℕ` is a counting query (unit sensitivity) with respect to
dataset adjacency `Adj` if `|(q x : ℤ) - (q x' : ℤ)| ≤ 1` for all adjacent datasets `x, x'`. -/
def IsNatCountingQuery {X : Type*} (Adj : X → X → Prop) (q : X → ℕ) : Prop :=
  ∀ ⦃x x' : X⦄, Adj x x' → |(q x : ℤ) - (q x' : ℤ)| ≤ 1

/-- Definitional unfolding of `IsNatCountingQuery`. -/
lemma isNatCountingQuery_def {X : Type*} (Adj : X → X → Prop) (q : X → ℕ) :
    IsNatCountingQuery Adj q = ∀ ⦃x x' : X⦄, Adj x x' → |(q x : ℤ) - (q x' : ℤ)| ≤ 1 := rfl

/-- Characterization of `IsNatCountingQuery`. -/
@[grind =]
lemma isNatCountingQuery_iff {X : Type*} {Adj : X → X → Prop} {q : X → ℕ} :
    IsNatCountingQuery Adj q ↔ ∀ ⦃x x' : X⦄, Adj x x' → |(q x : ℤ) - (q x' : ℤ)| ≤ 1 :=
  Iff.rfl

/-- Casting a natural-valued counting query to `ℤ` yields an `IsCountingQuery`. -/
lemma IsNatCountingQuery.isCountingQuery {X : Type*} {Adj : X → X → Prop} {q : X → ℕ}
    (hq : IsNatCountingQuery Adj q) :
    IsCountingQuery Adj (fun y ↦ (q y : ℤ)) :=
  hq

/-- Non-negative additive discrete noise mechanism on `ℕ`, clamping `q(x) + Z` via `Int.toNat`
(matching the non-negative output regime `q(x) ≥ D` for noise supported on `[-D, D]`). -/
noncomputable def nonnegCountingMechanism {X : Type*} (q : X → ℕ) (Z : PMF ℤ) (x : X) :
    PMF ℕ :=
  (additiveNoiseMechanism (fun y ↦ (q y : ℤ)) Z x).map Int.toNat

/-- Definitional unfolding of `nonnegCountingMechanism`. -/
lemma nonnegCountingMechanism_def {X : Type*} (q : X → ℕ) (Z : PMF ℤ) (x : X) :
    nonnegCountingMechanism q Z x =
      (additiveNoiseMechanism (fun y ↦ (q y : ℤ)) Z x).map Int.toNat := rfl

/-- Measure pushforward identity for `nonnegCountingMechanism`. -/
lemma nonnegCountingMechanism_toMeasure {X : Type*} (q : X → ℕ) (Z : PMF ℤ) (x : X) :
    (nonnegCountingMechanism q Z x).toMeasure =
      (additiveNoiseMechanism (fun y ↦ (q y : ℤ)) Z x).toMeasure.map Int.toNat := by
  rw [nonnegCountingMechanism_def, PMF.toMeasure_map Int.toNat _ (measurable_of_countable _)]

/-- When `Z` is supported on `supportInterval D` and `D ≤ q x`, `nonnegCountingMechanism q Z x`
assigns exact unclipped mass `(additiveNoiseMechanism (fun y ↦ (q y : ℤ)) Z x) m` to `m : ℕ`. -/
lemma nonnegCountingMechanism_apply_of_le {X : Type*} {q : X → ℕ} {Z : PMF ℤ} {D : ℕ} {x : X}
    (hZ : Z.support ⊆ (supportInterval D : Set ℤ)) (hq : D ≤ q x) (m : ℕ) :
    nonnegCountingMechanism q Z x m =
      additiveNoiseMechanism (fun y ↦ (q y : ℤ)) Z x (m : ℤ) := by
  classical
  rw [nonnegCountingMechanism_def, PMF.map_apply]
  refine (tsum_eq_single (m : ℤ) fun k hk ↦ ?_).trans ?_
  · by_cases hkm : (m : ℤ) = k
    · exact absurd hkm.symm hk
    · by_cases hm : m = k.toNat
      · have hk_neg : k < 0 := by omega
        have hk_not_supp : k - (q x : ℤ) ∉ Z.support := by
          intro hmem
          have hIcc :=
            (mem_supportInterval_iff D (k - (q x : ℤ))).mp (Finset.mem_coe.mp (hZ hmem))
          omega
        have hzero : Z (k - (q x : ℤ)) = 0 := (Z.apply_eq_zero_iff _).mpr hk_not_supp
        simp [hm, additiveNoiseMechanism_apply, hzero]
      · simp [hm]
  · simp

end DiscreteDifferentialPrivacy

section PrivacyLossAndProposition2

/-- Privacy-loss exceeding set `E*_{γ, D}(ε) = {z ∈ [-D, D + 1] | exp(ε) * p(z - 1) < p(z)}`
for the symmetric TableBuilder noise distribution. -/
noncomputable def privacyLossSet (γ : ℝ) (D : ℕ) (ε : ℝ) : Finset ℤ :=
  (Finset.Icc (-(D : ℤ)) ((D : ℤ) + 1)).filter
    (fun z ↦ Real.exp ε * tableBuilderPmfReal γ D (z - 1) < tableBuilderPmfReal γ D z)

/-- Definitional unfolding of `privacyLossSet`. -/
lemma privacyLossSet_def (γ : ℝ) (D : ℕ) (ε : ℝ) :
    privacyLossSet γ D ε =
      (Finset.Icc (-(D : ℤ)) ((D : ℤ) + 1)).filter
        (fun z ↦ Real.exp ε * tableBuilderPmfReal γ D (z - 1) < tableBuilderPmfReal γ D z) :=
  rfl

/-- Membership characterization for `privacyLossSet`. -/
@[simp, grind =]
lemma mem_privacyLossSet_iff {γ : ℝ} {D : ℕ} {ε : ℝ} {z : ℤ} :
    z ∈ privacyLossSet γ D ε ↔
      (-(D : ℤ) ≤ z ∧ z ≤ (D : ℤ) + 1) ∧
        Real.exp ε * tableBuilderPmfReal γ D (z - 1) < tableBuilderPmfReal γ D z := by
  rw [privacyLossSet_def, Finset.mem_filter, Finset.mem_Icc]

/-- Evaluation of `tableBuilderPmfReal γ D` at the lower boundary `-(D : ℤ)`. -/
lemma tableBuilderPmfReal_neg_natCast (γ : ℝ) (D : ℕ) :
    tableBuilderPmfReal γ D (-(D : ℤ)) =
      tableBuilderNormConst γ D * Real.exp (-γ * (D : ℝ) ^ 2) := by
  have hmem : -(D : ℤ) ∈ supportInterval D :=
    (mem_supportInterval_iff D (-(D : ℤ))).mpr ⟨le_rfl, by omega⟩
  rw [tableBuilderPmfReal_of_mem hmem]
  simp

/-- The lower boundary `-(D : ℤ)` always belongs to `privacyLossSet γ D ε`. -/
lemma neg_natCast_mem_privacyLossSet (γ : ℝ) (D : ℕ) (ε : ℝ) :
    -(D : ℤ) ∈ privacyLossSet γ D ε := by
  rw [mem_privacyLossSet_iff]
  refine ⟨⟨le_rfl, by omega⟩, ?_⟩
  have hnot : -(D : ℤ) - 1 ∉ supportInterval D := by
    rw [mem_supportInterval_iff]
    omega
  have hmem : -(D : ℤ) ∈ supportInterval D :=
    (mem_supportInterval_iff D (-(D : ℤ))).mpr ⟨le_rfl, by omega⟩
  rw [tableBuilderPmfReal_of_notMem hnot, mul_zero]
  exact tableBuilderPmfReal_pos_of_mem hmem

/-- Every element of `privacyLossSet γ D ε` lies in `supportInterval D`. -/
lemma privacyLossSet_subset_supportInterval (γ : ℝ) (D : ℕ) (ε : ℝ) :
    privacyLossSet γ D ε ⊆ supportInterval D := by
  intro z hz
  rw [mem_privacyLossSet_iff] at hz
  rw [mem_supportInterval_iff]
  refine ⟨hz.1.1, ?_⟩
  by_contra hgt
  have hzd : z = (D : ℤ) + 1 := by omega
  have hnot : z ∉ supportInterval D := by
    rw [mem_supportInterval_iff]
    omega
  rw [tableBuilderPmfReal_of_notMem hnot] at hz
  have hnn : 0 ≤ Real.exp ε * tableBuilderPmfReal γ D (z - 1) :=
    mul_nonneg (Real.exp_pos ε).le (tableBuilderPmfReal_nonneg γ D (z - 1))
  linarith

private lemma exp_sub_mul_exp_sq_factor (γ ε : ℝ) (z : ℤ) :
    Real.exp (-γ * (z : ℝ) ^ 2) - Real.exp ε * Real.exp (-γ * ((z : ℝ) - 1) ^ 2) =
      Real.exp (-γ * ((z : ℝ) - 1) ^ 2) * (Real.exp (γ * (1 - 2 * (z : ℝ))) - Real.exp ε) := by
  rw [mul_sub]
  congr 1
  · rw [← Real.exp_add]; congr 1; ring
  · rw [mul_comm (Real.exp ε)]

private lemma exp_sub_mul_exp_sq_sign {γ ε : ℝ} (hγ : 0 < γ) (z : ℤ) :
    (0 < Real.exp (-γ * (z : ℝ) ^ 2) - Real.exp ε * Real.exp (-γ * ((z : ℝ) - 1) ^ 2) ↔
      (z : ℝ) < (1 / 2 : ℝ) - ε / (2 * γ)) ∧
    (0 ≤ Real.exp (-γ * (z : ℝ) ^ 2) - Real.exp ε * Real.exp (-γ * ((z : ℝ) - 1) ^ 2) ↔
      (z : ℝ) ≤ (1 / 2 : ℝ) - ε / (2 * γ)) ∧
    (Real.exp (-γ * (z : ℝ) ^ 2) - Real.exp ε * Real.exp (-γ * ((z : ℝ) - 1) ^ 2) = 0 ↔
      (z : ℝ) = (1 / 2 : ℝ) - ε / (2 * γ)) := by
  have h2γ : 0 < 2 * γ := by linarith
  have hfac := exp_sub_mul_exp_sq_factor γ ε z
  have hpos := Real.exp_pos (-γ * ((z : ℝ) - 1) ^ 2)
  have h1 : ε < γ * (1 - 2 * (z : ℝ)) ↔ (z : ℝ) < (1 / 2 : ℝ) - ε / (2 * γ) := by
    have : ε < γ * (1 - 2 * (z : ℝ)) ↔ ε / (2 * γ) < (1 - 2 * (z : ℝ)) / 2 := by
      rw [div_lt_div_iff₀ h2γ two_pos]; constructor <;> intro h <;> linarith
    rw [this]; constructor <;> intro h <;> linarith
  have h2 : ε ≤ γ * (1 - 2 * (z : ℝ)) ↔ (z : ℝ) ≤ (1 / 2 : ℝ) - ε / (2 * γ) := by
    have : ε ≤ γ * (1 - 2 * (z : ℝ)) ↔ ε / (2 * γ) ≤ (1 - 2 * (z : ℝ)) / 2 := by
      rw [div_le_div_iff₀ h2γ two_pos]; constructor <;> intro h <;> linarith
    rw [this]; constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hfac, mul_pos_iff_of_pos_left hpos, sub_pos, Real.exp_lt_exp]
    exact h1
  · rw [hfac, mul_nonneg_iff_of_pos_left hpos, sub_nonneg, Real.exp_le_exp]
    exact h2
  · rw [hfac, mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero, eq_comm, Real.exp_eq_exp,
      le_antisymm_iff, le_antisymm_iff, h2]
    refine and_congr_right fun _ ↦ ?_
    have : γ * (1 - 2 * (z : ℝ)) ≤ ε ↔ (1 - 2 * (z : ℝ)) / 2 ≤ ε / (2 * γ) := by
      rw [div_le_div_iff₀ two_pos h2γ]; constructor <;> intro h <;> linarith
    rw [this]; constructor <;> intro h <;> linarith

/-- Unconditional exact interval characterization of `privacyLossSet γ D ε` for `0 < γ` and
`0 < ε`, using `⌈1 / 2 - ε / (2 * γ)⌉ - 1`. -/
theorem privacyLossSet_eq_Icc_ceil {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (D : ℕ) :
    privacyLossSet γ D ε =
      Finset.Icc (-(D : ℤ)) (max (-(D : ℤ)) (⌈(1 / 2 : ℝ) - ε / (2 * γ)⌉ - 1)) := by
  have hu_lt : (1 / 2 : ℝ) - ε / (2 * γ) < 1 := by
    have : 0 < ε / (2 * γ) := div_pos hε (by linarith)
    linarith
  have hceil_le : ⌈(1 / 2 : ℝ) - ε / (2 * γ)⌉ - 1 ≤ 0 := by
    have : ⌈(1 / 2 : ℝ) - ε / (2 * γ)⌉ ≤ 1 := Int.ceil_le.mpr (by exact_mod_cast hu_lt.le)
    omega
  ext z
  rw [mem_privacyLossSet_iff, Finset.mem_Icc]
  rcases lt_trichotomy z (-(D : ℤ)) with hz_lt | rfl | hz_gt
  · constructor <;> intro h <;> omega
  · exact ⟨fun _ ↦ ⟨le_rfl, le_max_left _ _⟩,
      fun _ ↦ mem_privacyLossSet_iff.mp (neg_natCast_mem_privacyLossSet γ D ε)⟩
  · by_cases hz_top : z ≤ (D : ℤ)
    · have hz_mem : z ∈ supportInterval D :=
        (mem_supportInterval_iff D z).mpr ⟨by omega, hz_top⟩
      have hz1_mem : z - 1 ∈ supportInterval D :=
        (mem_supportInterval_iff D (z - 1)).mpr ⟨by omega, by omega⟩
      have hC_pos : 0 < tableBuilderNormConst γ D := tableBuilderNormConst_pos γ D
      have hratio :
          Real.exp ε * tableBuilderPmfReal γ D (z - 1) < tableBuilderPmfReal γ D z ↔
            (z : ℝ) < (1 / 2 : ℝ) - ε / (2 * γ) := by
        rw [tableBuilderPmfReal_of_mem hz1_mem, tableBuilderPmfReal_of_mem hz_mem, Int.cast_sub,
          Int.cast_one]
        rw [mul_left_comm, mul_lt_mul_iff_of_pos_left hC_pos, ← sub_pos]
        exact (exp_sub_mul_exp_sq_sign hγ z).1
      have hceil_iff :
          (z : ℝ) < (1 / 2 : ℝ) - ε / (2 * γ) ↔ z ≤ ⌈(1 / 2 : ℝ) - ε / (2 * γ)⌉ - 1 := by
        rw [← Int.lt_ceil]; omega
      constructor
      · rintro ⟨_, hlt⟩
        exact ⟨by omega, le_max_of_le_right (hceil_iff.mp (hratio.mp hlt))⟩
      · rintro ⟨_, hmax⟩
        refine ⟨⟨by omega, by omega⟩, hratio.mpr (hceil_iff.mpr ?_)⟩
        rcases le_max_iff.mp hmax with h1 | h2
        · omega
        · exact h2
    · constructor
      · rintro ⟨⟨_, hle⟩, hlt⟩
        have hzd : z = (D : ℤ) + 1 := by omega
        have hnot : z ∉ supportInterval D := by rw [mem_supportInterval_iff]; omega
        rw [tableBuilderPmfReal_of_notMem hnot] at hlt
        linarith [mul_nonneg (Real.exp_pos ε).le (tableBuilderPmfReal_nonneg γ D (z - 1))]
      · rintro ⟨_, hmax⟩
        have hle0 : max (-(D : ℤ)) (⌈(1 / 2 : ℝ) - ε / (2 * γ)⌉ - 1) ≤ 0 :=
          max_le (by omega) hceil_le
        omega

/-- Floor-based interval characterization of `privacyLossSet γ D ε` for `0 < γ` and `0 < ε`
away from integer boundary points `0.5 - ε / (2 * γ) = k > -D`. -/
theorem privacyLossSet_eq_Icc {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (D : ℕ)
    (hnonint : ∀ k : ℤ, -(D : ℤ) < k → (1 / 2 : ℝ) - ε / (2 * γ) ≠ k) :
    privacyLossSet γ D ε =
      Finset.Icc (-(D : ℤ)) (max (-(D : ℤ)) ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋) := by
  rw [privacyLossSet_eq_Icc_ceil hγ hε D]
  congr 1
  by_cases hfl : ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ ≤ -(D : ℤ)
  · have hceil_le : ⌈(1 / 2 : ℝ) - ε / (2 * γ)⌉ ≤ -(D : ℤ) + 1 := by
      rw [Int.ceil_le, Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_one]
      have h1 := Int.lt_floor_add_one ((1 / 2 : ℝ) - ε / (2 * γ))
      have h2 : (⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ : ℝ) ≤ -(D : ℝ) := by exact_mod_cast hfl
      linarith
    rw [max_eq_left (by omega), max_eq_left hfl]
  · push Not at hfl
    have hlt : (⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ : ℝ) < (1 / 2 : ℝ) - ε / (2 * γ) :=
      lt_of_le_of_ne (Int.floor_le _) (hnonint _ hfl).symm
    have hceil_eq : ⌈(1 / 2 : ℝ) - ε / (2 * γ)⌉ = ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ + 1 := by
      apply le_antisymm
      · rw [Int.ceil_le, Int.cast_add, Int.cast_one]
        exact (Int.lt_floor_add_one _).le
      · rw [Int.le_ceil_iff, Int.cast_add, Int.cast_one]
        linarith
    rw [hceil_eq, add_sub_cancel_right]

/-- When `⌊1 / 2 - ε / (2 * γ)⌋ ≤ -D`, `privacyLossSet γ D ε` reduces to the singleton `{-D}`. -/
lemma privacyLossSet_eq_singleton_neg {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) {D : ℕ}
    (hfl : ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ ≤ -(D : ℤ)) :
    privacyLossSet γ D ε = {-(D : ℤ)} := by
  rw [privacyLossSet_eq_Icc hγ hε D (fun k hk heq ↦ by
    have : ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ = k := by rw [heq, Int.floor_intCast]
    omega), max_eq_left hfl, Finset.Icc_self]

/-- Closed-form privacy leakage parameter `δ_{γ, D}(ε)` for the symmetric TableBuilder mechanism. -/
noncomputable def tableBuilderDelta (γ : ℝ) (D : ℕ) (ε : ℝ) : ℝ :=
  if ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ ≤ -(D : ℤ) then
    tableBuilderNormConst γ D * Real.exp (-γ * (D : ℝ) ^ 2)
  else
    tableBuilderNormConst γ D * Real.exp (-γ * (D : ℝ) ^ 2) +
      tableBuilderNormConst γ D * ∑ z ∈ Finset.Icc (-(D : ℤ) + 1) ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋,
        (Real.exp (-γ * (z : ℝ) ^ 2) - Real.exp ε * Real.exp (-γ * ((z : ℝ) - 1) ^ 2))

/-- Definitional unfolding of `tableBuilderDelta`. -/
lemma tableBuilderDelta_def (γ : ℝ) (D : ℕ) (ε : ℝ) :
    tableBuilderDelta γ D ε =
      if ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ ≤ -(D : ℤ) then
        tableBuilderNormConst γ D * Real.exp (-γ * (D : ℝ) ^ 2)
      else
        tableBuilderNormConst γ D * Real.exp (-γ * (D : ℝ) ^ 2) +
          tableBuilderNormConst γ D * ∑ z ∈ Finset.Icc (-(D : ℤ) + 1) ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋,
            (Real.exp (-γ * (z : ℝ) ^ 2) - Real.exp ε * Real.exp (-γ * ((z : ℝ) - 1) ^ 2)) :=
  rfl

/-- For `0 < γ` and `0 < ε`, `tableBuilderDelta γ D ε` equals the privacy-loss sum over
`privacyLossSet γ D ε`. -/
theorem tableBuilderDelta_eq_sum_privacyLossSet {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (D : ℕ) :
    tableBuilderDelta γ D ε =
      ∑ z ∈ privacyLossSet γ D ε,
        (tableBuilderPmfReal γ D z - Real.exp ε * tableBuilderPmfReal γ D (z - 1)) := by
  rw [tableBuilderDelta_def]
  split_ifs with hfl
  · rw [privacyLossSet_eq_singleton_neg hγ hε hfl, Finset.sum_singleton]
    have hnot : -(D : ℤ) - 1 ∉ supportInterval D := by rw [mem_supportInterval_iff]; omega
    rw [tableBuilderPmfReal_neg_natCast, tableBuilderPmfReal_of_notMem hnot, mul_zero, sub_zero]
  · push Not at hfl
    have hu_lt : (1 / 2 : ℝ) - ε / (2 * γ) < 1 := by
      have : 0 < ε / (2 * γ) := div_pos hε (by linarith)
      linarith
    have hfl_le_zero : ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ ≤ 0 := by
      have : ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ < 1 := Int.floor_lt.mpr (by exact_mod_cast hu_lt)
      omega
    have hsub : privacyLossSet γ D ε ⊆ Finset.Icc (-(D : ℤ)) ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ := by
      have hlt_u : ((⌈(1 / 2 : ℝ) - ε / (2 * γ)⌉ - 1 : ℤ) : ℝ) < (1 / 2 : ℝ) - ε / (2 * γ) := by
        rw [← Int.lt_ceil]; omega
      have hceil_le : ⌈(1 / 2 : ℝ) - ε / (2 * γ)⌉ - 1 ≤ ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ :=
        Int.le_floor.mpr hlt_u.le
      rw [privacyLossSet_eq_Icc_ceil hγ hε D]
      intro z hz
      rw [Finset.mem_Icc] at hz ⊢
      exact ⟨hz.1, hz.2.trans (max_le hfl.le hceil_le)⟩
    have hsum_eq :
        ∑ z ∈ privacyLossSet γ D ε,
          (tableBuilderPmfReal γ D z - Real.exp ε * tableBuilderPmfReal γ D (z - 1)) =
        ∑ z ∈ Finset.Icc (-(D : ℤ)) ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋,
          (tableBuilderPmfReal γ D z - Real.exp ε * tableBuilderPmfReal γ D (z - 1)) := by
      refine Finset.sum_subset hsub fun z hz hz_not ↦ ?_
      rw [Finset.mem_Icc] at hz
      have hne_neg : z ≠ -(D : ℤ) := fun h ↦ hz_not (h ▸ neg_natCast_mem_privacyLossSet γ D ε)
      have hz_mem : z ∈ supportInterval D := (mem_supportInterval_iff D z).mpr ⟨hz.1, by omega⟩
      have hz1_mem : z - 1 ∈ supportInterval D :=
        (mem_supportInterval_iff D (z - 1)).mpr ⟨by omega, by omega⟩
      rw [mem_privacyLossSet_iff, not_and, not_lt] at hz_not
      have hge := hz_not ⟨hz.1, by omega⟩
      rw [tableBuilderPmfReal_of_mem hz1_mem, tableBuilderPmfReal_of_mem hz_mem, Int.cast_sub,
        Int.cast_one] at hge ⊢
      have hge' : Real.exp (-γ * (z : ℝ) ^ 2) ≤ Real.exp ε * Real.exp (-γ * ((z : ℝ) - 1) ^ 2) :=
        le_of_mul_le_mul_left (by linarith :
          tableBuilderNormConst γ D * Real.exp (-γ * (z : ℝ) ^ 2) ≤
            tableBuilderNormConst γ D * (Real.exp ε * Real.exp (-γ * ((z : ℝ) - 1) ^ 2)))
          (tableBuilderNormConst_pos γ D)
      have hzu_le : (z : ℝ) ≤ (1 / 2 : ℝ) - ε / (2 * γ) :=
        (Int.cast_le.mpr hz.2).trans (Int.floor_le _)
      have hzu_ge : (1 / 2 : ℝ) - ε / (2 * γ) ≤ (z : ℝ) := by
        by_contra hlt; push Not at hlt
        linarith [sub_pos.mpr ((exp_sub_mul_exp_sq_sign hγ z).1.mpr hlt)]
      have h0 := (exp_sub_mul_exp_sq_sign hγ z).2.2.mpr (le_antisymm hzu_le hzu_ge)
      linear_combination tableBuilderNormConst γ D * h0
    rw [hsum_eq]
    have hIcc_split :
        Finset.Icc (-(D : ℤ)) ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ =
          insert (-(D : ℤ)) (Finset.Icc (-(D : ℤ) + 1) ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_mem : -(D : ℤ) ∉ Finset.Icc (-(D : ℤ) + 1) ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc_split, Finset.sum_insert hnot_mem]
    have hnot : -(D : ℤ) - 1 ∉ supportInterval D := by rw [mem_supportInterval_iff]; omega
    rw [tableBuilderPmfReal_neg_natCast, tableBuilderPmfReal_of_notMem hnot, mul_zero, sub_zero]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.mem_Icc] at hz
    have hz_mem : z ∈ supportInterval D := (mem_supportInterval_iff D z).mpr ⟨by omega, by omega⟩
    have hz1_mem : z - 1 ∈ supportInterval D :=
      (mem_supportInterval_iff D (z - 1)).mpr ⟨by omega, by omega⟩
    rw [tableBuilderPmfReal_of_mem hz_mem, tableBuilderPmfReal_of_mem hz1_mem, Int.cast_sub,
      Int.cast_one]
    ring

/-- Boundary lower bound `p_Z(-D) ≤ δ_{γ, D}(ε)` for `0 < γ` and `0 < ε`. -/
lemma tableBuilderPmfReal_neg_le_tableBuilderDelta {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (D : ℕ) :
    tableBuilderPmfReal γ D (-(D : ℤ)) ≤ tableBuilderDelta γ D ε := by
  rw [tableBuilderDelta_eq_sum_privacyLossSet hγ hε D]
  have hnn : ∀ z ∈ privacyLossSet γ D ε,
      0 ≤ tableBuilderPmfReal γ D z - Real.exp ε * tableBuilderPmfReal γ D (z - 1) :=
    fun z hz ↦ sub_nonneg.mpr (mem_privacyLossSet_iff.mp hz).2.le
  have hsingle := Finset.single_le_sum hnn (neg_natCast_mem_privacyLossSet γ D ε)
  have hnot : -(D : ℤ) - 1 ∉ supportInterval D := by rw [mem_supportInterval_iff]; omega
  rwa [tableBuilderPmfReal_of_notMem hnot, mul_zero, sub_zero] at hsingle

/-- Positivity `0 < tableBuilderDelta γ D ε` for `0 < γ` and `0 < ε`. -/
lemma tableBuilderDelta_pos {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (D : ℕ) :
    0 < tableBuilderDelta γ D ε :=
  lt_of_lt_of_le (tableBuilderPmfReal_pos_of_mem
    ((mem_supportInterval_iff D (-(D : ℤ))).mpr ⟨le_rfl, by omega⟩))
    (tableBuilderPmfReal_neg_le_tableBuilderDelta hγ hε D)

/-- Upper bound `tableBuilderDelta γ D ε ≤ 1` for `0 < γ` and `0 < ε`. -/
lemma tableBuilderDelta_le_one {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (D : ℕ) :
    tableBuilderDelta γ D ε ≤ 1 := by
  rw [tableBuilderDelta_eq_sum_privacyLossSet hγ hε D]
  calc
    ∑ z ∈ privacyLossSet γ D ε,
        (tableBuilderPmfReal γ D z - Real.exp ε * tableBuilderPmfReal γ D (z - 1))
      ≤ ∑ z ∈ privacyLossSet γ D ε, tableBuilderPmfReal γ D z :=
        Finset.sum_le_sum fun z _ ↦ by
          linarith [mul_nonneg (Real.exp_pos ε).le (tableBuilderPmfReal_nonneg γ D (z - 1))]
    _ ≤ ∑ z ∈ supportInterval D, tableBuilderPmfReal γ D z :=
        Finset.sum_le_sum_of_subset_of_nonneg (privacyLossSet_subset_supportInterval γ D ε)
          fun z _ _ ↦ tableBuilderPmfReal_nonneg γ D z
    _ = 1 := sum_tableBuilderPmfReal γ D

private lemma shifted_tableBuilderPMF_apply (γ : ℝ) (D : ℕ) (a y : ℤ) :
    ((tableBuilderPMF γ D).map (fun z ↦ a + z)) y =
      ENNReal.ofReal (tableBuilderPmfReal γ D (y - a)) := by
  classical
  rw [PMF.map_apply]
  refine (tsum_eq_single (y - a) fun z hz ↦ ?_).trans ?_
  · have hne : y ≠ a + z := fun h ↦ hz (by omega)
    simp [hne]
  · simp [tableBuilderPMF_apply]

private lemma shifted_tableBuilderPMF_neg (γ : ℝ) (D : ℕ) :
    (tableBuilderPMF γ D).map (fun z : ℤ ↦ -z) = tableBuilderPMF γ D := by
  classical
  ext w
  rw [PMF.map_apply]
  refine (tsum_eq_single (-w) fun z hz ↦ ?_).trans ?_
  · have hne : w ≠ -z := fun h ↦ hz (by omega)
    simp [hne]
  · simp [tableBuilderPMF_apply, tableBuilderPmfReal_neg]

private lemma shifted_tableBuilderPMF_neg_measure (γ : ℝ) (D : ℕ) (a : ℤ) :
    ((tableBuilderPMF γ D).map (fun z ↦ a + z)).toMeasure =
      (((tableBuilderPMF γ D).map (fun z ↦ (-a) + z)).toMeasure).map (fun y : ℤ ↦ -y) := by
  rw [PMF.toMeasure_map (fun y : ℤ ↦ -y) _ (measurable_of_countable _), PMF.map_comp]
  congr 1
  conv_lhs => rw [← shifted_tableBuilderPMF_neg γ D, PMF.map_comp]
  congr 1
  funext z
  dsimp only [Function.comp_apply]
  omega

private lemma shifted_tableBuilderPMF_measureReal (γ : ℝ) (D : ℕ) (a : ℤ)
    (T : Finset ℤ) (hT : ∀ z ∈ supportInterval D, a + z ∈ T) (E : Set ℤ) :
    ((tableBuilderPMF γ D).map (fun z ↦ a + z)).toMeasure.real E =
      ∑ y ∈ T, E.indicator (fun y ↦ tableBuilderPmfReal γ D (y - a)) y := by
  classical
  have hP_zero : ∀ y ∉ T,
      E.indicator (fun y ↦ ((tableBuilderPMF γ D).map (fun z ↦ a + z)) y) y = 0 := by
    intro y hy
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem hyE, shifted_tableBuilderPMF_apply]
      have hnot : y - a ∉ supportInterval D := fun hm ↦ hy (by simpa using hT (y - a) hm)
      rw [tableBuilderPmfReal_of_notMem hnot, ENNReal.ofReal_zero]
    · exact Set.indicator_of_notMem hyE _
  have hmeas :
      ((tableBuilderPMF γ D).map (fun z ↦ a + z)).toMeasure E =
        ∑ y ∈ T, E.indicator (fun y ↦ ((tableBuilderPMF γ D).map (fun z ↦ a + z)) y) y := by
    rw [PMF.toMeasure_apply _ (Set.to_countable E).measurableSet, tsum_eq_sum hP_zero]
  rw [measureReal_def, hmeas, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem hyE, Set.indicator_of_mem hyE, shifted_tableBuilderPMF_apply,
        ENNReal.toReal_ofReal (tableBuilderPmfReal_nonneg γ D (y - a))]
    · simp [hyE]
  · intro y _
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem hyE, shifted_tableBuilderPMF_apply]
      exact ENNReal.ofReal_ne_top
    · simp [hyE]

private lemma shifted_tableBuilderPMF_step_one {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (D : ℕ)
    (a : ℤ) (E : Set ℤ) :
    ((tableBuilderPMF γ D).map (fun z ↦ a + z)).toMeasure.real E ≤
      Real.exp ε * ((tableBuilderPMF γ D).map (fun z ↦ (a + 1) + z)).toMeasure.real E +
        tableBuilderDelta γ D ε := by
  let T : Finset ℤ :=
    (supportInterval D).image (fun z ↦ a + z) ∪ (supportInterval D).image (fun z ↦ (a + 1) + z)
  have hTa : ∀ z ∈ supportInterval D, a + z ∈ T :=
    fun z hz ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
  have hTb : ∀ z ∈ supportInterval D, (a + 1) + z ∈ T :=
    fun z hz ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  rw [shifted_tableBuilderPMF_measureReal γ D a T hTa E,
    shifted_tableBuilderPMF_measureReal γ D (a + 1) T hTb E]
  have hdiff_le :
      (∑ y ∈ T, E.indicator (fun y ↦ tableBuilderPmfReal γ D (y - a)) y) -
        Real.exp ε * (∑ y ∈ T, E.indicator (fun y ↦ tableBuilderPmfReal γ D (y - (a + 1))) y) ≤
      ∑ y ∈ T, max 0 (tableBuilderPmfReal γ D (y - a) -
        Real.exp ε * tableBuilderPmfReal γ D (y - (a + 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hyE : y ∈ E
    · simp only [Set.indicator_of_mem hyE]; exact le_max_right _ _
    · simp only [Set.indicator_of_notMem hyE, mul_zero, sub_self]; exact le_max_left _ _
  have hsum_T :
      ∑ y ∈ T, max 0 (tableBuilderPmfReal γ D (y - a) -
        Real.exp ε * tableBuilderPmfReal γ D (y - (a + 1))) =
      ∑ z ∈ supportInterval D,
        max 0 (tableBuilderPmfReal γ D z - Real.exp ε * tableBuilderPmfReal γ D (z - 1)) := by
    rw [← Finset.sum_subset (Finset.subset_union_left (s₂ :=
      (supportInterval D).image (fun z ↦ (a + 1) + z)))]
    · rw [Finset.sum_image (fun z₁ _ z₂ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hya : a + z - a = z := by omega
      have hyb : a + z - (a + 1) = z - 1 := by omega
      rw [hya, hyb]
    · intro y _ hy_not
      have hnot_supp : y - a ∉ supportInterval D := fun hmem ↦
        hy_not (Finset.mem_image.mpr ⟨y - a, hmem, by omega⟩)
      rw [tableBuilderPmfReal_of_notMem hnot_supp, zero_sub]
      exact max_eq_left
        (by nlinarith [Real.exp_pos ε, tableBuilderPmfReal_nonneg γ D (y - (a + 1))])
  have hsum_supp :
      ∑ z ∈ supportInterval D,
          max 0 (tableBuilderPmfReal γ D z - Real.exp ε * tableBuilderPmfReal γ D (z - 1)) =
        ∑ z ∈ privacyLossSet γ D ε,
          (tableBuilderPmfReal γ D z - Real.exp ε * tableBuilderPmfReal γ D (z - 1)) := by
    rw [← Finset.sum_subset (privacyLossSet_subset_supportInterval γ D ε)]
    · refine Finset.sum_congr rfl fun z hz ↦ max_eq_right ?_
      linarith [(mem_privacyLossSet_iff.mp hz).2]
    · intro z hz hz_not
      rw [mem_privacyLossSet_iff, not_and, not_lt] at hz_not
      have hz_icc := (mem_supportInterval_iff D z).mp hz
      exact max_eq_left (by linarith [hz_not ⟨hz_icc.1, by omega⟩])
  rw [← tableBuilderDelta_eq_sum_privacyLossSet hγ hε D] at hsum_supp
  linarith

private lemma shifted_tableBuilderPMF_one_sided {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (D : ℕ)
    {a b : ℤ} (hab : |a - b| ≤ 1) (E : Set ℤ) :
    ((tableBuilderPMF γ D).map (fun z ↦ a + z)).toMeasure.real E ≤
      Real.exp ε * ((tableBuilderPMF γ D).map (fun z ↦ b + z)).toMeasure.real E +
        tableBuilderDelta γ D ε := by
  have hab_bounds := abs_le.mp hab
  have hab_cases : a - b = 0 ∨ a - b = -1 ∨ a - b = 1 := by omega
  rcases hab_cases with h0 | hm1 | hp1
  · have heq : a = b := by omega
    subst heq
    have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
    have hnn : 0 ≤ ((tableBuilderPMF γ D).map (fun z ↦ a + z)).toMeasure.real E :=
      measureReal_nonneg
    nlinarith [(tableBuilderDelta_pos hγ hε D).le]
  · have hb : b = a + 1 := by omega
    rw [hb]
    exact shifted_tableBuilderPMF_step_one hγ hε D a E
  · have hb_neg : -b = (-a) + 1 := by omega
    rw [shifted_tableBuilderPMF_neg_measure γ D a, shifted_tableBuilderPMF_neg_measure γ D b,
      map_measureReal_apply (measurable_of_countable _) (Set.to_countable E).measurableSet,
      map_measureReal_apply (measurable_of_countable _) (Set.to_countable E).measurableSet, hb_neg]
    exact shifted_tableBuilderPMF_step_one hγ hε D (-a) ((fun y : ℤ ↦ -y) ⁻¹' E)

/-- For `0 < γ`, `0 < ε`, and any counting query `q`, the additive symmetric TableBuilder mechanism
satisfies `(ε, tableBuilderDelta γ D ε)`-approximate differential privacy. -/
theorem proposition_2_tableBuilder_dp {X : Type*} {Adj : X → X → Prop} {q : X → ℤ}
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (D : ℕ) (hq : IsCountingQuery Adj q) :
    IsApproxDPMechanism Adj (additiveNoiseMechanism q (tableBuilderPMF γ D)) ε
      (tableBuilderDelta γ D ε) := by
  rw [isApproxDPMechanism_iff_forall_set]
  intro x x' hadj E
  have h1 : |q x - q x'| ≤ 1 := hq hadj
  have h2 : |q x' - q x| ≤ 1 := by rwa [abs_sub_comm]
  exact ⟨shifted_tableBuilderPMF_one_sided hγ hε D h1 E,
    shifted_tableBuilderPMF_one_sided hγ hε D h2 E⟩

/-- Variance-parameterized form of `proposition_2_tableBuilder_dp`: for `1 ≤ D` and any variance
`0 < V < D (D + 1) / 3`, there exists a unique `γ > 0` with variance `V` for which the TableBuilder
mechanism achieves `(ε, tableBuilderDelta γ D ε)`-DP. -/
theorem proposition_2_tableBuilder_dp_of_variance {X : Type*} {Adj : X → X → Prop} {q : X → ℤ}
    {D : ℕ} {V ε : ℝ} (hD : 1 ≤ D) (hV_pos : 0 < V)
    (hV_lt : V < (D : ℝ) * ((D : ℝ) + 1) / 3) (hε : 0 < ε) (hq : IsCountingQuery Adj q) :
    ∃! γ : ℝ, 0 < γ ∧ tableBuilderVar γ D = V ∧
      IsApproxDPMechanism Adj (additiveNoiseMechanism q (tableBuilderPMF γ D)) ε
        (tableBuilderDelta γ D ε) := by
  obtain ⟨γ, ⟨hγ, hvar⟩, huniq⟩ := proposition_1_existsUnique_gamma hD hV_pos hV_lt
  exact ⟨γ, ⟨hγ, hvar, proposition_2_tableBuilder_dp hγ hε D hq⟩,
    fun γ' ⟨hγ', hvar', _⟩ ↦ huniq γ' ⟨hγ', hvar'⟩⟩

/-- Non-negative `PMF ℕ` version of `proposition_2_tableBuilder_dp` for natural-valued counting
queries `q : X → ℕ`. -/
theorem proposition_2_nonneg_dp {X : Type*} {Adj : X → X → Prop} {q : X → ℕ}
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (D : ℕ) (hq : IsNatCountingQuery Adj q) :
    IsApproxDPMechanism Adj (nonnegCountingMechanism q (tableBuilderPMF γ D)) ε
      (tableBuilderDelta γ D ε) :=
  (proposition_2_tableBuilder_dp hγ hε D hq.isCountingQuery).map Int.toNat
    (measurable_of_countable _)

private lemma shifted_tableBuilderPMF_measureReal_image (γ : ℝ) (D : ℕ) (a b : ℤ)
    (S : Finset ℤ) (T : Finset ℤ) (hTb : ∀ z ∈ supportInterval D, b + z ∈ T)
    (hsub : S.image (fun z ↦ a + z) ⊆ T) :
    ((tableBuilderPMF γ D).map (fun z ↦ b + z)).toMeasure.real
        ((S.image (fun z ↦ a + z) : Finset ℤ) : Set ℤ) =
      ∑ z ∈ S, tableBuilderPmfReal γ D (z + a - b) := by
  classical
  let E_fin : Finset ℤ := S.image (fun z ↦ a + z)
  rw [shifted_tableBuilderPMF_measureReal γ D b T hTb (E_fin : Set ℤ),
    ← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun z₁ _ z₂ _ heq ↦ by omega)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Set.indicator_of_mem (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ‹_›))]
    congr 1
    omega
  · intro y _ hy_not
    exact Set.indicator_of_notMem (fun hm ↦ hy_not (Finset.mem_coe.mp hm)) _

private lemma tableBuilderDelta_le_of_step_one {γ ε δ' : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (D : ℕ)
    (a : ℤ)
    (h : InformationTheory.IsApproxIndistinguishable ε δ'
      ((tableBuilderPMF γ D).map (fun z ↦ a + z)).toMeasure
      ((tableBuilderPMF γ D).map (fun z ↦ (a + 1) + z)).toMeasure) :
    tableBuilderDelta γ D ε ≤ δ' := by
  classical
  let E_fin : Finset ℤ := (privacyLossSet γ D ε).image (fun z ↦ a + z)
  have hInd := h.approxIndistinguishableReal (Set.to_countable (E_fin : Set ℤ)).measurableSet
  let T : Finset ℤ :=
    (supportInterval D).image (fun z ↦ a + z) ∪ (supportInterval D).image (fun z ↦ (a + 1) + z)
  have hTa : ∀ z ∈ supportInterval D, a + z ∈ T :=
    fun z hz ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
  have hTb : ∀ z ∈ supportInterval D, (a + 1) + z ∈ T :=
    fun z hz ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  have hE_sub : E_fin ⊆ T := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact hTa z (privacyLossSet_subset_supportInterval γ D ε hz)
  have hMa := shifted_tableBuilderPMF_measureReal_image γ D a a (privacyLossSet γ D ε) T hTa hE_sub
  have hMb :=
    shifted_tableBuilderPMF_measureReal_image γ D a (a + 1) (privacyLossSet γ D ε) T hTb hE_sub
  have hMa' :
      ((tableBuilderPMF γ D).map (fun z ↦ a + z)).toMeasure.real (E_fin : Set ℤ) =
        ∑ z ∈ privacyLossSet γ D ε, tableBuilderPmfReal γ D z := by
    rw [hMa]; exact Finset.sum_congr rfl fun z _ ↦ by congr 1; omega
  have hMb' :
      ((tableBuilderPMF γ D).map (fun z ↦ (a + 1) + z)).toMeasure.real (E_fin : Set ℤ) =
        ∑ z ∈ privacyLossSet γ D ε, tableBuilderPmfReal γ D (z - 1) := by
    rw [hMb]; exact Finset.sum_congr rfl fun z _ ↦ by congr 1; omega
  rw [tableBuilderDelta_eq_sum_privacyLossSet hγ hε D, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← hMa', ← hMb']
  linarith [hInd.1]

/-- Exact tightness of `tableBuilderDelta γ D ε`: whenever there exists an adjacent pair `(x, x')`
achieving unit query sensitivity `|q x - q x'| = 1`, any valid `(ε, δ')`-DP bound satisfies
`tableBuilderDelta γ D ε ≤ δ'`. -/
theorem proposition_2_tableBuilder_delta_tight {X : Type*} {Adj : X → X → Prop} {q : X → ℤ}
    {γ ε δ' : ℝ} {D : ℕ} (hex : ∃ x x' : X, Adj x x' ∧ |q x - q x'| = 1)
    (hγ : 0 < γ) (hε : 0 < ε)
    (hdp : IsApproxDPMechanism Adj (additiveNoiseMechanism q (tableBuilderPMF γ D)) ε δ') :
    tableBuilderDelta γ D ε ≤ δ' := by
  obtain ⟨x, x', hadj, hsens⟩ := hex
  have hcases : q x - q x' = -1 ∨ q x - q x' = 1 := by
    rcases abs_cases (q x - q x') with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  rcases hcases with hm1 | hp1
  · have hqx' : q x' = q x + 1 := by omega
    have hInd := hdp hadj
    rw [additiveNoiseMechanism_def, additiveNoiseMechanism_def, hqx'] at hInd
    exact tableBuilderDelta_le_of_step_one hγ hε D (q x) hInd
  · have hqx' : -q x' = (-q x) + 1 := by omega
    have hInd := (hdp hadj).map (measurable_of_countable (fun y : ℤ ↦ -y))
    rw [additiveNoiseMechanism_def, additiveNoiseMechanism_def,
      shifted_tableBuilderPMF_neg_measure γ D (q x),
      shifted_tableBuilderPMF_neg_measure γ D (q x'),
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)] at hInd
    have hid : ((fun y : ℤ ↦ -y) ∘ fun y : ℤ ↦ -y) = id := funext neg_neg
    rw [hid, Measure.map_id, Measure.map_id, hqx'] at hInd
    exact tableBuilderDelta_le_of_step_one hγ hε D (-q x) hInd

/-- Plateau phenomenon: for `0 < γ` and `(2 * D + 1) * γ ≤ ε`, `tableBuilderDelta γ D ε` locks
onto the boundary probability mass `C(γ, D) * exp(-γ * D^2)` regardless of how large `ε` is. -/
lemma tableBuilderDelta_plateau {γ ε : ℝ} (hγ : 0 < γ) {D : ℕ}
    (hε : (2 * (D : ℝ) + 1) * γ ≤ ε) :
    tableBuilderDelta γ D ε = tableBuilderNormConst γ D * Real.exp (-γ * (D : ℝ) ^ 2) := by
  have h2γ : 0 < 2 * γ := by linarith
  have hdiv : (2 * (D : ℝ) + 1) / 2 ≤ ε / (2 * γ) := by
    rw [div_le_div_iff₀ two_pos h2γ]; linarith
  have hlt : (1 / 2 : ℝ) - ε / (2 * γ) < ((-(D : ℤ) + 1 : ℤ) : ℝ) := by
    rw [Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_one]; linarith
  have hfl : ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ ≤ -(D : ℤ) := by
    have : ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ < -(D : ℤ) + 1 := Int.floor_lt.mpr hlt
    omega
  rw [tableBuilderDelta_def]
  split_ifs
  rfl

end PrivacyLossAndProposition2

section OptimalParameterSelectionAndProposition3

/-- Floor regime characterization: for `1 ≤ D`, `0 < ε`, and `0 < γ`, the privacy-loss cutoff
`⌊1 / 2 - ε / (2 * γ)⌋` equals `-D` if and only if `ε / (2 * D + 1) ≤ γ < ε / (2 * D - 1)`. -/
lemma floor_half_sub_div_eq_neg_iff {D : ℕ} {ε γ : ℝ} (hD : 1 ≤ D) (hε : 0 < ε) (hγ : 0 < γ) :
    ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ = -(D : ℤ) ↔
      ε / (2 * (D : ℝ) + 1) ≤ γ ∧ γ < ε / (2 * (D : ℝ) - 1) := by
  have hD_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h2D_sub : 0 < 2 * (D : ℝ) - 1 := by linarith
  have h2D_add : 0 < 2 * (D : ℝ) + 1 := by linarith
  have h2γ : 0 < 2 * γ := by linarith
  have hfl_iff :
      ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ = -(D : ℤ) ↔
        -(D : ℝ) ≤ (1 / 2 : ℝ) - ε / (2 * γ) ∧
          (1 / 2 : ℝ) - ε / (2 * γ) < -(D : ℝ) + 1 := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h1 : ((-(D : ℤ) : ℤ) : ℝ) ≤ (1 / 2 : ℝ) - ε / (2 * γ) := h ▸ Int.floor_le _
        rwa [Int.cast_neg, Int.cast_natCast] at h1
      · have h2 : (1 / 2 : ℝ) - ε / (2 * γ) < ((-(D : ℤ) : ℤ) : ℝ) + 1 :=
          h ▸ Int.lt_floor_add_one _
        rwa [Int.cast_neg, Int.cast_natCast] at h2
    · rintro ⟨h1, h2⟩
      apply le_antisymm
      · have hlt : ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ < -(D : ℤ) + 1 := by
          rw [Int.floor_lt, Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_one]
          exact h2
        omega
      · rw [Int.le_floor, Int.cast_neg, Int.cast_natCast]
        exact h1
  have hlo_iff : -(D : ℝ) ≤ (1 / 2 : ℝ) - ε / (2 * γ) ↔ ε / (2 * (D : ℝ) + 1) ≤ γ := by
    have h1 : -(D : ℝ) ≤ (1 / 2 : ℝ) - ε / (2 * γ) ↔ ε / (2 * γ) ≤ (2 * (D : ℝ) + 1) / 2 := by
      constructor <;> intro h <;> linarith
    have h2 : ε / (2 * γ) ≤ (2 * (D : ℝ) + 1) / 2 ↔ ε ≤ γ * (2 * (D : ℝ) + 1) := by
      rw [div_le_div_iff₀ h2γ two_pos]; constructor <;> intro h <;> linarith
    have h3 : ε / (2 * (D : ℝ) + 1) ≤ γ ↔ ε ≤ γ * (2 * (D : ℝ) + 1) := by
      have hdiv : (ε / (2 * (D : ℝ) + 1)) / ε = 1 / (2 * (D : ℝ) + 1) := by field_simp
      rw [← div_le_div_iff_of_pos_right hε, hdiv, div_le_div_iff₀ h2D_add hε, one_mul]
    rw [h1, h2, h3]
  have hhi_iff : (1 / 2 : ℝ) - ε / (2 * γ) < -(D : ℝ) + 1 ↔ γ < ε / (2 * (D : ℝ) - 1) := by
    have h1 : (1 / 2 : ℝ) - ε / (2 * γ) < -(D : ℝ) + 1 ↔ (2 * (D : ℝ) - 1) / 2 < ε / (2 * γ) := by
      constructor <;> intro h <;> linarith
    have h2 : (2 * (D : ℝ) - 1) / 2 < ε / (2 * γ) ↔ γ * (2 * (D : ℝ) - 1) < ε := by
      rw [div_lt_div_iff₀ two_pos h2γ]; constructor <;> intro h <;> linarith
    have h3 : γ < ε / (2 * (D : ℝ) - 1) ↔ γ * (2 * (D : ℝ) - 1) < ε := by
      have hdiv : (ε / (2 * (D : ℝ) - 1)) / ε = 1 / (2 * (D : ℝ) - 1) := by field_simp
      rw [← div_lt_div_iff_of_pos_right hε, hdiv, div_lt_div_iff₀ hε h2D_sub, one_mul]
    rw [h1, h2, h3]
  rw [hfl_iff, hlo_iff, hhi_iff]

/-- For `1 ≤ D`, the normalization constant `tableBuilderNormConst γ D` is strictly increasing
in `γ`. -/
theorem tableBuilderNormConst_strictMono {D : ℕ} (hD : 1 ≤ D) :
    StrictMono (fun γ ↦ tableBuilderNormConst γ D) := by
  intro γ₁ γ₂ hγ
  dsimp only
  rw [tableBuilderNormConst_def, tableBuilderNormConst_def]
  refine (inv_lt_inv₀ (tableBuilderZ_pos γ₁ D) (tableBuilderZ_pos γ₂ D)).mpr ?_
  rw [tableBuilderZ_def, tableBuilderZ_def]
  have hne : (Finset.Icc 1 D).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD⟩⟩
  have hsum :
      ∑ z ∈ Finset.Icc 1 D, Real.exp (-γ₂ * (z : ℝ) ^ 2) <
        ∑ z ∈ Finset.Icc 1 D, Real.exp (-γ₁ * (z : ℝ) ^ 2) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun z hz ↦ ?_
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hz).1
    have hz_sq : 0 < (z : ℝ) ^ 2 := by positivity
    exact Real.exp_lt_exp.mpr (by nlinarith)
  linarith

/-- For `1 ≤ D`, the boundary tail mass `tableBuilderNormConst γ D * exp(-γ * D^2)` is strictly
decreasing in `γ`. -/
theorem tableBuilderTailMass_strictAnti {D : ℕ} (hD : 1 ≤ D) :
    StrictAnti (fun γ ↦ tableBuilderNormConst γ D * Real.exp (-γ * (D : ℝ) ^ 2)) := by
  intro γ₁ γ₂ hγ
  dsimp only
  let g : ℝ → ℝ := fun γ ↦
    2 * (∑ z ∈ Finset.Icc 1 D, Real.exp (γ * ((D : ℝ) ^ 2 - (z : ℝ) ^ 2))) +
      Real.exp (γ * (D : ℝ) ^ 2)
  have hg_eq : ∀ γ : ℝ,
      tableBuilderNormConst γ D * Real.exp (-γ * (D : ℝ) ^ 2) = (g γ)⁻¹ := by
    intro γ
    have hprod : tableBuilderZ γ D * Real.exp (γ * (D : ℝ) ^ 2) = g γ := by
      rw [tableBuilderZ_def]
      dsimp only [g]
      rw [add_mul, mul_assoc, Finset.sum_mul, one_mul]
      congr 2
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Real.exp_add]; congr 1; ring
    have hneg : -γ * (D : ℝ) ^ 2 = -(γ * (D : ℝ) ^ 2) := by ring
    rw [tableBuilderNormConst_def, hneg, Real.exp_neg, ← mul_inv, hprod]
  have hg_pos : 0 < g γ₁ := by
    dsimp only [g]
    have hsum_nn : 0 ≤ ∑ z ∈ Finset.Icc 1 D, Real.exp (γ₁ * ((D : ℝ) ^ 2 - (z : ℝ) ^ 2)) :=
      Finset.sum_nonneg fun z _ ↦ (Real.exp_pos _).le
    linarith [Real.exp_pos (γ₁ * (D : ℝ) ^ 2)]
  have hsum_le :
      ∑ z ∈ Finset.Icc 1 D, Real.exp (γ₁ * ((D : ℝ) ^ 2 - (z : ℝ) ^ 2)) ≤
        ∑ z ∈ Finset.Icc 1 D, Real.exp (γ₂ * ((D : ℝ) ^ 2 - (z : ℝ) ^ 2)) := by
    refine Finset.sum_le_sum fun z hz ↦ Real.exp_le_exp.mpr ?_
    have hzD : (z : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hz).2
    have hz_nn : 0 ≤ (z : ℝ) := Nat.cast_nonneg z
    exact mul_le_mul_of_nonneg_right hγ.le (by nlinarith)
  have hD_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hexp_lt : Real.exp (γ₁ * (D : ℝ) ^ 2) < Real.exp (γ₂ * (D : ℝ) ^ 2) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hγ (by positivity))
  have hg_lt : g γ₁ < g γ₂ := by dsimp only [g]; linarith
  rw [hg_eq γ₂, hg_eq γ₁]
  exact (inv_lt_inv₀ (hg_pos.trans hg_lt) hg_pos).mpr hg_lt

/-- Variance range bounds when `ε / (2 * D + 1) ≤ γ < ε / (2 * D - 1)`. -/
lemma tableBuilderVar_mem_Ioc_of_gamma_mem_Ico {D : ℕ} {ε γ : ℝ} (hD : 1 ≤ D)
    (hlo : ε / (2 * (D : ℝ) + 1) ≤ γ) (hhi : γ < ε / (2 * (D : ℝ) - 1)) :
    tableBuilderVar (ε / (2 * (D : ℝ) - 1)) D < tableBuilderVar γ D ∧
      tableBuilderVar γ D ≤ tableBuilderVar (ε / (2 * (D : ℝ) + 1)) D :=
  ⟨tableBuilderVar_strictAnti hD hhi, (tableBuilderVar_strictAnti hD).antitone hlo⟩

/-- Normalization constant range bounds when `ε / (2 * D + 1) ≤ γ < ε / (2 * D - 1)`. -/
lemma tableBuilderNormConst_mem_Ico_of_gamma_mem_Ico {D : ℕ} {ε γ : ℝ} (hD : 1 ≤ D)
    (hlo : ε / (2 * (D : ℝ) + 1) ≤ γ) (hhi : γ < ε / (2 * (D : ℝ) - 1)) :
    tableBuilderNormConst (ε / (2 * (D : ℝ) + 1)) D ≤ tableBuilderNormConst γ D ∧
      tableBuilderNormConst γ D < tableBuilderNormConst (ε / (2 * (D : ℝ) - 1)) D :=
  ⟨(tableBuilderNormConst_strictMono hD).monotone hlo, tableBuilderNormConst_strictMono hD hhi⟩

/-- Privacy leakage range bounds when `ε / (2 * D + 1) ≤ γ < ε / (2 * D - 1)`. -/
lemma tableBuilderDelta_mem_Ioc_of_gamma_mem_Ico {D : ℕ} {ε γ : ℝ} (hD : 1 ≤ D) (hε : 0 < ε)
    (hlo : ε / (2 * (D : ℝ) + 1) ≤ γ) (hhi : γ < ε / (2 * (D : ℝ) - 1)) :
    tableBuilderNormConst (ε / (2 * (D : ℝ) - 1)) D *
        Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (D : ℝ) ^ 2) < tableBuilderDelta γ D ε ∧
      tableBuilderDelta γ D ε ≤
        tableBuilderNormConst (ε / (2 * (D : ℝ) + 1)) D *
          Real.exp (-(ε / (2 * (D : ℝ) + 1)) * (D : ℝ) ^ 2) := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le (div_pos hε (by positivity)) hlo
  have hfl : ⌊(1 / 2 : ℝ) - ε / (2 * γ)⌋ ≤ -(D : ℤ) :=
    ((floor_half_sub_div_eq_neg_iff hD hε hγ_pos).mpr ⟨hlo, hhi⟩).le
  have hdelta :
      tableBuilderDelta γ D ε = tableBuilderNormConst γ D * Real.exp (-γ * (D : ℝ) ^ 2) := by
    rw [tableBuilderDelta_def]; split_ifs; rfl
  rw [hdelta]
  exact ⟨tableBuilderTailMass_strictAnti hD hhi, (tableBuilderTailMass_strictAnti hD).antitone hlo⟩

/-- Plateau-avoiding TableBuilder decay parameter `γ(ε) = ε / (2 * D - 1) + ι` (with `ι < 0`). -/
noncomputable def optGamma (ε : ℝ) (D : ℕ) (ι : ℝ) : ℝ :=
  ε / (2 * (D : ℝ) - 1) + ι

/-- Definitional unfolding of `optGamma`. -/
lemma optGamma_def (ε : ℝ) (D : ℕ) (ι : ℝ) :
    optGamma ε D ι = ε / (2 * (D : ℝ) - 1) + ι := rfl

/-- Optimal TableBuilder noise variance `V(ε) = tableBuilderVar (optGamma ε D ι) D`. -/
noncomputable def optVar (ε : ℝ) (D : ℕ) (ι : ℝ) : ℝ :=
  tableBuilderVar (optGamma ε D ι) D

/-- Definitional unfolding of `optVar`. -/
lemma optVar_def (ε : ℝ) (D : ℕ) (ι : ℝ) :
    optVar ε D ι = tableBuilderVar (optGamma ε D ι) D := rfl

/-- Optimal TableBuilder privacy leakage parameter
`δ_D(ε) = C(γ(ε), D) * exp(-γ(ε) * D^2)`. -/
noncomputable def optDelta (ε : ℝ) (D : ℕ) (ι : ℝ) : ℝ :=
  tableBuilderNormConst (optGamma ε D ι) D * Real.exp (-optGamma ε D ι * (D : ℝ) ^ 2)

/-- Definitional unfolding of `optDelta`. -/
lemma optDelta_def (ε : ℝ) (D : ℕ) (ι : ℝ) :
    optDelta ε D ι =
      tableBuilderNormConst (optGamma ε D ι) D * Real.exp (-optGamma ε D ι * (D : ℝ) ^ 2) := rfl

/-- Closed-form probability mass function for `optGamma ε D ι` on `supportInterval D`. -/
lemma tableBuilderPmfReal_optGamma_eq {ε ι : ℝ} {D : ℕ} {z : ℤ} (hz : z ∈ supportInterval D) :
    tableBuilderPmfReal (optGamma ε D ι) D z =
      Real.exp (-(ε / (2 * (D : ℝ) - 1) + ι) * (z : ℝ) ^ 2) /
        (2 * (∑ k ∈ Finset.Icc 1 D,
          Real.exp (-(ε / (2 * (D : ℝ) - 1) + ι) * (k : ℝ) ^ 2)) + 1) := by
  rw [tableBuilderPmfReal_of_mem hz, tableBuilderNormConst_def, tableBuilderZ_def, optGamma_def,
    inv_mul_eq_div]

/-- Closed-form fraction formula for `optVar ε D ι`. -/
lemma optVar_eq (ε : ℝ) (D : ℕ) (ι : ℝ) :
    optVar ε D ι =
      (∑ z ∈ Finset.Icc 1 D,
        2 * (z : ℝ) ^ 2 * Real.exp (-(ε / (2 * (D : ℝ) - 1) + ι) * (z : ℝ) ^ 2)) /
        (2 * (∑ z ∈ Finset.Icc 1 D,
          Real.exp (-(ε / (2 * (D : ℝ) - 1) + ι) * (z : ℝ) ^ 2)) + 1) := by
  rw [optVar_def, tableBuilderVar_eq_two_mul, tableBuilderNormConst_def, tableBuilderZ_def,
    optGamma_def]
  have hmul :
      2 * (∑ z ∈ Finset.Icc 1 D,
        (z : ℝ) ^ 2 * Real.exp (-(ε / (2 * (D : ℝ) - 1) + ι) * (z : ℝ) ^ 2)) =
        ∑ z ∈ Finset.Icc 1 D,
          2 * (z : ℝ) ^ 2 * Real.exp (-(ε / (2 * (D : ℝ) - 1) + ι) * (z : ℝ) ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [← hmul]
  ring

/-- Closed-form fraction formula for `optDelta ε D ι`. -/
lemma optDelta_eq (ε : ℝ) (D : ℕ) (ι : ℝ) :
    optDelta ε D ι =
      Real.exp (-(ε / (2 * (D : ℝ) - 1) + ι) * (D : ℝ) ^ 2) /
        (2 * (∑ z ∈ Finset.Icc 1 D,
          Real.exp (-(ε / (2 * (D : ℝ) - 1) + ι) * (z : ℝ) ^ 2)) + 1) := by
  rw [optDelta_def, tableBuilderNormConst_def, tableBuilderZ_def, optGamma_def, inv_mul_eq_div]

/-- Admissibility of `ι` with `0 < ε` and `0 < -ι ≤ 2 * ε / (4 * D^2 - 1)` forces `1 ≤ D`. -/
lemma one_le_of_iota_bounds {ε ι : ℝ} {D : ℕ} (hε : 0 < ε) (hι_neg : 0 < -ι)
    (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1)) : 1 ≤ D := by
  by_contra hD
  have hD0 : D = 0 := by omega
  subst hD0
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_sub, div_neg, div_one] at hι_le
  linarith

/-- Under `0 < ε` and `0 < -ι ≤ 2 * ε / (4 * D^2 - 1)`, `optGamma ε D ι` lies in the
half-open interval `[ε / (2 * D + 1), ε / (2 * D - 1))`. -/
lemma optGamma_mem_Ico {ε ι : ℝ} {D : ℕ} (hε : 0 < ε) (hι_neg : 0 < -ι)
    (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1)) :
    ε / (2 * (D : ℝ) + 1) ≤ optGamma ε D ι ∧ optGamma ε D ι < ε / (2 * (D : ℝ) - 1) := by
  have hD : 1 ≤ D := one_le_of_iota_bounds hε hι_neg hι_le
  have hD_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h2D_sub : 0 < 2 * (D : ℝ) - 1 := by linarith
  have h2D_add : 0 < 2 * (D : ℝ) + 1 := by linarith
  have h4D : 4 * (D : ℝ) ^ 2 - 1 = (2 * (D : ℝ) - 1) * (2 * (D : ℝ) + 1) := by ring
  have hdiff :
      ε / (2 * (D : ℝ) - 1) - ε / (2 * (D : ℝ) + 1) = 2 * ε / (4 * (D : ℝ) ^ 2 - 1) := by
    rw [h4D, div_sub_div _ _ h2D_sub.ne' h2D_add.ne']
    congr 1
    ring
  rw [optGamma_def]
  refine ⟨by linarith, by linarith⟩

/-- Positivity `0 < optGamma ε D ι` under `0 < ε` and `0 < -ι ≤ 2 * ε / (4 * D^2 - 1)`. -/
lemma optGamma_pos {ε ι : ℝ} {D : ℕ} (hε : 0 < ε) (hι_neg : 0 < -ι)
    (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1)) : 0 < optGamma ε D ι :=
  lt_of_lt_of_le (div_pos hε (by positivity)) (optGamma_mem_Ico hε hι_neg hι_le).1

/-- Under `0 < ε` and `0 < -ι ≤ 2 * ε / (4 * D^2 - 1)`, `tableBuilderDelta` at `optGamma ε D ι`
simplifies directly to `optDelta ε D ι`. -/
lemma tableBuilderDelta_optGamma_eq {ε ι : ℝ} {D : ℕ} (hε : 0 < ε) (hι_neg : 0 < -ι)
    (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1)) :
    tableBuilderDelta (optGamma ε D ι) D ε = optDelta ε D ι := by
  have hD : 1 ≤ D := one_le_of_iota_bounds hε hι_neg hι_le
  have hγ_pos : 0 < optGamma ε D ι := optGamma_pos hε hι_neg hι_le
  have hfl : ⌊(1 / 2 : ℝ) - ε / (2 * optGamma ε D ι)⌋ ≤ -(D : ℤ) :=
    ((floor_half_sub_div_eq_neg_iff hD hε hγ_pos).mpr (optGamma_mem_Ico hε hι_neg hι_le)).le
  rw [tableBuilderDelta_def, optDelta_def]
  split_ifs
  rfl

/-- Optimal plateau-avoiding TableBuilder mechanism guarantee: for `0 < ε` and
`0 < -ι ≤ 2 * ε / (4 * D^2 - 1)`, the mechanism with parameter `optGamma ε D ι` achieves
`(ε, optDelta ε D ι)`-differential privacy. -/
theorem proposition_3_optimal_tableBuilder_dp {X : Type*} {Adj : X → X → Prop} {q : X → ℤ}
    {ε ι : ℝ} {D : ℕ} (hε : 0 < ε) (hι_neg : 0 < -ι)
    (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1)) (hq : IsCountingQuery Adj q) :
    IsApproxDPMechanism Adj (additiveNoiseMechanism q (tableBuilderPMF (optGamma ε D ι) D)) ε
      (optDelta ε D ι) := by
  rw [← tableBuilderDelta_optGamma_eq hε hι_neg hι_le]
  exact proposition_2_tableBuilder_dp (optGamma_pos hε hι_neg hι_le) hε D hq

/-- Exact tightness of `optDelta ε D ι` whenever an adjacent pair achieves unit sensitivity. -/
theorem proposition_3_optimal_tableBuilder_delta_tight {X : Type*} {Adj : X → X → Prop}
    {q : X → ℤ} {ε ι δ' : ℝ} {D : ℕ}
    (hex : ∃ x x' : X, Adj x x' ∧ |q x - q x'| = 1)
    (hε : 0 < ε) (hι_neg : 0 < -ι) (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1))
    (hdp : IsApproxDPMechanism Adj
      (additiveNoiseMechanism q (tableBuilderPMF (optGamma ε D ι) D)) ε δ') :
    optDelta ε D ι ≤ δ' := by
  rw [← tableBuilderDelta_optGamma_eq hε hι_neg hι_le]
  exact proposition_2_tableBuilder_delta_tight hex (optGamma_pos hε hι_neg hι_le) hε hdp

private lemma continuous_tableBuilderZ (D : ℕ) : Continuous (fun γ : ℝ ↦ tableBuilderZ γ D) := by
  have hfn : (fun γ : ℝ ↦ tableBuilderZ γ D) =
      fun γ ↦ 2 * (∑ z ∈ Finset.Icc 1 D, Real.exp (-γ * (z : ℝ) ^ 2)) + 1 :=
    funext fun γ ↦ tableBuilderZ_def γ D
  rw [hfn]
  refine (continuous_const.mul ?_).add continuous_const
  refine Finset.induction_on (Finset.Icc 1 D) (by simp [continuous_const]) fun a s ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]
  exact (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).add ih

private lemma continuous_tableBuilderVar (D : ℕ) :
    Continuous (fun γ : ℝ ↦ tableBuilderVar γ D) := by
  have hfn : (fun γ : ℝ ↦ tableBuilderVar γ D) =
      fun γ ↦ 2 * (tableBuilderZ γ D)⁻¹ *
        ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 * Real.exp (-γ * (z : ℝ) ^ 2) :=
    funext fun γ ↦ by rw [tableBuilderVar_eq_two_mul, tableBuilderNormConst_def]
  rw [hfn]
  refine (continuous_const.mul ((continuous_tableBuilderZ D).inv₀
    fun γ ↦ (tableBuilderZ_pos γ D).ne')).mul ?_
  refine Finset.induction_on (Finset.Icc 1 D) (by simp [continuous_const]) fun a s ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))).add
    ih

private lemma continuous_tableBuilderTailMass (D : ℕ) :
    Continuous (fun γ : ℝ ↦ tableBuilderNormConst γ D * Real.exp (-γ * (D : ℝ) ^ 2)) := by
  have hfn :
      (fun γ : ℝ ↦ tableBuilderNormConst γ D * Real.exp (-γ * (D : ℝ) ^ 2)) =
        fun γ ↦ (tableBuilderZ γ D)⁻¹ * Real.exp (-γ * (D : ℝ) ^ 2) :=
    funext fun γ ↦ by rw [tableBuilderNormConst_def]
  rw [hfn]
  exact ((continuous_tableBuilderZ D).inv₀ fun γ ↦ (tableBuilderZ_pos γ D).ne').mul
    (Real.continuous_exp.comp (continuous_neg.mul continuous_const))

/-- Asymptotic limit of `optVar ε D ι` as `ι → 0⁻`. -/
theorem tendsto_optVar_zero_left (ε : ℝ) (D : ℕ) :
    Tendsto (fun ι ↦ optVar ε D ι) (nhdsWithin 0 (Set.Iio 0))
      (nhds ((∑ z ∈ Finset.Icc 1 D,
        2 * (z : ℝ) ^ 2 * Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (z : ℝ) ^ 2)) /
        (2 * (∑ z ∈ Finset.Icc 1 D,
          Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (z : ℝ) ^ 2)) + 1))) := by
  have heq :
      (∑ z ∈ Finset.Icc 1 D,
        2 * (z : ℝ) ^ 2 * Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (z : ℝ) ^ 2)) /
        (2 * (∑ z ∈ Finset.Icc 1 D,
          Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (z : ℝ) ^ 2)) + 1) =
        tableBuilderVar (ε / (2 * (D : ℝ) - 1)) D := by
    have h0 := optVar_eq ε D 0
    rw [optVar_def, optGamma_def, add_zero] at h0
    simpa using h0.symm
  rw [heq]
  have hcont : Continuous (fun ι : ℝ ↦ optVar ε D ι) :=
    (continuous_tableBuilderVar D).comp (continuous_const.add continuous_id)
  have h0 : optVar ε D 0 = tableBuilderVar (ε / (2 * (D : ℝ) - 1)) D := by
    rw [optVar_def, optGamma_def, add_zero]
  exact h0 ▸ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Asymptotic limit of `optDelta ε D ι` as `ι → 0⁻`. -/
theorem tendsto_optDelta_zero_left (ε : ℝ) (D : ℕ) :
    Tendsto (fun ι ↦ optDelta ε D ι) (nhdsWithin 0 (Set.Iio 0))
      (nhds (Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (D : ℝ) ^ 2) /
        (2 * (∑ z ∈ Finset.Icc 1 D,
          Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (z : ℝ) ^ 2)) + 1))) := by
  have heq :
      Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (D : ℝ) ^ 2) /
        (2 * (∑ z ∈ Finset.Icc 1 D,
          Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (z : ℝ) ^ 2)) + 1) =
        tableBuilderNormConst (ε / (2 * (D : ℝ) - 1)) D *
          Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (D : ℝ) ^ 2) := by
    have h0 := optDelta_eq ε D 0
    rw [optDelta_def, optGamma_def, add_zero] at h0
    simpa using h0.symm
  rw [heq]
  have hcont : Continuous (fun ι : ℝ ↦ optDelta ε D ι) :=
    (continuous_tableBuilderTailMass D).comp (continuous_const.add continuous_id)
  have h0 : optDelta ε D 0 =
      tableBuilderNormConst (ε / (2 * (D : ℝ) - 1)) D *
        Real.exp (-(ε / (2 * (D : ℝ) - 1)) * (D : ℝ) ^ 2) := by
    rw [optDelta_def, optGamma_def, add_zero]
  exact h0 ▸ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

end OptimalParameterSelectionAndProposition3

section DesignGuideAndWitness

/-- Exponential decay upper bound `optDelta ε D ι ≤ exp(-(ε / 3) * D)` for `1 ≤ D` and any
admissible `ι`. -/
theorem optDelta_le_exp_neg_third {D : ℕ} {ε ι : ℝ} (hD : 1 ≤ D) (hε : 0 < ε)
    (hι_neg : 0 < -ι) (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1)) :
    optDelta ε D ι ≤ Real.exp (-(ε / 3) * (D : ℝ)) := by
  have hD_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h2D_add : 0 < 2 * (D : ℝ) + 1 := by linarith only [hD_real]
  have hγ_lo : ε / (2 * (D : ℝ) + 1) ≤ optGamma ε D ι := (optGamma_mem_Ico hε hι_neg hι_le).1
  have hquad : (ε / 3) * (D : ℝ) ≤ optGamma ε D ι * (D : ℝ) ^ 2 := by
    have h1 : (ε / 3) * (D : ℝ) ≤ (ε / (2 * (D : ℝ) + 1)) * (D : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) h2D_add]
      have hnonneg : 0 ≤ ε * (D : ℝ) * ((D : ℝ) - 1) :=
        mul_nonneg (mul_nonneg hε.le (by positivity)) (sub_nonneg.mpr hD_real)
      linarith only [hnonneg]
    exact h1.trans (mul_le_mul_of_nonneg_right hγ_lo (sq_nonneg _))
  have hexp_le :
      Real.exp (-optGamma ε D ι * (D : ℝ) ^ 2) ≤ Real.exp (-(ε / 3) * (D : ℝ)) := by
    rw [neg_mul, neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg hquad)
  rw [optDelta_def]
  calc
    tableBuilderNormConst (optGamma ε D ι) D * Real.exp (-optGamma ε D ι * (D : ℝ) ^ 2)
      ≤ 1 * Real.exp (-optGamma ε D ι * (D : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (tableBuilderNormConst_le_one _ D) (Real.exp_pos _).le
    _ ≤ Real.exp (-(ε / 3) * (D : ℝ)) := by simpa using hexp_le

/-- TableBuilder noise design guide existence and uniqueness theorem: for any `0 < ε`,
`0 < δTarget`, and admissible schedule `ι : ℕ → ℝ`, there exists a unique smallest support parameter
`D_star ≥ 1` with `optDelta ε D_star (ι D_star) ≤ δTarget`, and the resulting TableBuilder
mechanism achieves `(ε, δTarget)`-differential privacy. -/
theorem design_guide_exists_min_support {X : Type*} {Adj : X → X → Prop} {q : X → ℤ}
    {ε δTarget : ℝ} {ι : ℕ → ℝ} (hε : 0 < ε) (hδ : 0 < δTarget)
    (hι : ∀ D : ℕ, 1 ≤ D → 0 < -(ι D) ∧ -(ι D) ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1))
    (hq : IsCountingQuery Adj q) :
    ∃! D_star : ℕ,
      (1 ≤ D_star ∧ optDelta ε D_star (ι D_star) ≤ δTarget ∧
        ∀ D : ℕ, 1 ≤ D → optDelta ε D (ι D) ≤ δTarget → D_star ≤ D) ∧
      IsApproxDPMechanism Adj
        (additiveNoiseMechanism q (tableBuilderPMF (optGamma ε D_star (ι D_star)) D_star))
        ε δTarget := by
  classical
  have htend_atBot : Tendsto (fun D : ℕ ↦ -(ε / 3) * (D : ℝ)) atTop atBot := by
    rw [Filter.tendsto_atTop_atBot]
    intro b
    use Nat.ceil (max 0 (-b * 3 / ε)) + 1
    intro D hD
    have hD_cast : ((Nat.ceil (max 0 (-b * 3 / ε)) : ℕ) : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hD
    have hceil : max 0 (-b * 3 / ε) ≤ (Nat.ceil (max 0 (-b * 3 / ε)) : ℝ) := Nat.le_ceil _
    have hlt_max : max 0 (-b * 3 / ε) < (D : ℝ) :=
      lt_of_le_of_lt hceil (lt_of_lt_of_le (lt_add_one _) hD_cast)
    have hmul : -b * 3 < (D : ℝ) * ε :=
      (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hlt_max)
    linarith
  have htend_zero : Tendsto (fun D : ℕ ↦ Real.exp (-(ε / 3) * (D : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp htend_atBot
  have hex : ∃ D : ℕ, 1 ≤ D ∧ optDelta ε D (ι D) ≤ δTarget := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_zero.eventually (gt_mem_nhds hδ))
    let D₀ : ℕ := max 1 N
    have hD₀ : 1 ≤ D₀ := le_max_left 1 N
    obtain ⟨hι_neg, hι_le⟩ := hι D₀ hD₀
    exact ⟨D₀, hD₀, (optDelta_le_exp_neg_third hD₀ hε hι_neg hι_le).trans
      (hN D₀ (le_max_right 1 N)).le⟩
  let D_star : ℕ := Nat.find hex
  have hspec : 1 ≤ D_star ∧ optDelta ε D_star (ι D_star) ≤ δTarget := Nat.find_spec hex
  have hmin : ∀ D : ℕ, 1 ≤ D → optDelta ε D (ι D) ≤ δTarget → D_star ≤ D :=
    fun D hD hle ↦ Nat.find_min' hex ⟨hD, hle⟩
  obtain ⟨hι_neg, hι_le⟩ := hι D_star hspec.1
  refine ⟨D_star, ⟨⟨hspec.1, hspec.2, hmin⟩,
    (proposition_3_optimal_tableBuilder_dp hε hι_neg hι_le hq).mono le_rfl hspec.2⟩, ?_⟩
  rintro D' ⟨⟨hD'1, hD'le, hD'min⟩, _⟩
  exact le_antisymm (hD'min D_star hspec.1 hspec.2) (hmin D' hD'1 hD'le)

/-- Admissibility of the design-guide benchmark schedule `ι(D) = -2ε / (10 * (4 * D^2 - 1))` at
`ε = 1 / 2` for all `1 ≤ D`. -/
lemma example1_schedule_admissible :
    let ι : ℕ → ℝ := fun D : ℕ ↦ -(2 * (1 / 2 : ℝ) / (10 * (4 * (D : ℝ) ^ 2 - 1)))
    ∀ D : ℕ, 1 ≤ D → 0 < -(ι D) ∧ -(ι D) ≤ 2 * (1 / 2 : ℝ) / (4 * (D : ℝ) ^ 2 - 1) := by
  intro ι D hD
  have hD_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h4D : 0 < 4 * (D : ℝ) ^ 2 - 1 := by nlinarith
  have h10 : 0 < 10 * (4 * (D : ℝ) ^ 2 - 1) := by positivity
  dsimp only [ι]
  rw [neg_neg]
  refine ⟨div_pos (by norm_num) h10, ?_⟩
  rw [div_le_div_iff₀ h10 h4D]
  nlinarith

/-- The record-count query `S ↦ #{i | S i = true}` on `Fin n → Bool` is a natural-valued counting
query under `InformationTheory.AdjacentDatasets`. -/
lemma isNatCountingQuery_boolCount (n : ℕ) :
    IsNatCountingQuery (InformationTheory.AdjacentDatasets (Z := Bool) (n := n))
      (fun S ↦ (Finset.univ.filter (fun i ↦ S i = true)).card) := by
  intro S S' hadj
  dsimp only
  rcases hadj.eq_or_hammingDistOne with rfl | hhd
  · simp
  · rw [InformationTheory.hammingDistOne_iff] at hhd
    obtain ⟨i₀, _, hEq⟩ := hhd
    have huniv : Finset.univ = insert i₀ (Finset.univ.erase i₀) :=
      (Finset.insert_erase (Finset.mem_univ i₀)).symm
    have hnot : i₀ ∉ Finset.univ.erase i₀ := Finset.notMem_erase i₀ Finset.univ
    have herase_eq :
        (Finset.univ.erase i₀).filter (fun i ↦ S i = true) =
          (Finset.univ.erase i₀).filter (fun i ↦ S' i = true) :=
      Finset.filter_congr fun i hi ↦ by rw [hEq i (Finset.ne_of_mem_erase hi)]
    have hcard_split : ∀ T : Fin n → Bool,
        (Finset.univ.filter (fun i ↦ T i = true)).card =
          (if T i₀ = true then 1 else 0) +
            ((Finset.univ.erase i₀).filter (fun i ↦ T i = true)).card := by
      intro T
      conv_lhs => rw [huniv, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (fun hm ↦ hnot (Finset.mem_of_mem_filter i₀ hm))]
        omega
      · omega
    rw [hcard_split S, hcard_split S', herase_eq]
    push_cast
    cases h1 : S i₀ <;> cases h2 : S' i₀ <;> norm_num

/-- Concrete intended-domain dataset instantiation: on `(Fin n → Bool)` (`1 ≤ n`) with
`InformationTheory.AdjacentDatasets` and the record-count query
`q S = ↑(Finset.univ.filter (fun i ↦ S i = true)).card`, the optimal TableBuilder mechanism is
`InformationTheory.IsDifferentiallyPrivate` with exact unit sensitivity witnessed by an adjacent
dataset pair. -/
theorem dataset_counting_query_dp_witness {n D : ℕ} {ε ι : ℝ} (hn : 1 ≤ n)
    (hε : 0 < ε) (hι_neg : 0 < -ι) (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1)) :
    let q : (Fin n → Bool) → ℤ := fun S ↦ ((Finset.univ.filter (fun i ↦ S i = true)).card : ℤ)
    InformationTheory.IsDifferentiallyPrivate
      (fun S ↦ (additiveNoiseMechanism q (tableBuilderPMF (optGamma ε D ι) D) S).toMeasure)
      ε (optDelta ε D ι) ∧
    (∃ S S' : Fin n → Bool, InformationTheory.AdjacentDatasets S S' ∧ |q S - q S'| = 1) := by
  classical
  intro q
  refine ⟨?_, ?_⟩
  · exact isDifferentiallyPrivate_toMeasure_of_isApproxDPMechanism
      (proposition_3_optimal_tableBuilder_dp hε hι_neg hι_le
        (isNatCountingQuery_boolCount n).isCountingQuery)
  · let i₀ : Fin n := ⟨0, by omega⟩
    let S : Fin n → Bool := fun _ ↦ false
    let S' : Fin n → Bool := Function.update S i₀ true
    refine ⟨S, S', InformationTheory.adjacentDatasets_update S i₀ true, ?_⟩
    have hqS : q S = 0 := by dsimp only [q, S]; simp
    have hqS' : q S' = 1 := by
      dsimp only [q, S', S]
      have hfilt :
          Finset.univ.filter (fun i : Fin n ↦ Function.update (fun _ ↦ false) i₀ true i = true) =
            {i₀} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    rw [hqS, hqS']
    norm_num

end DesignGuideAndWitness

section SourceCounterexamples

/-- Boundary counterexample for Eq. (`\eqref{eq:Estar22}`): at `D = 2`, `γ = 1`, `ε = 3`, we have
`0.5 - ε / (2 * γ) = -1` and `⌊0.5 - ε / (2 * γ)⌋ = -1`, yet `-1 ∉ privacyLossSet 1 2 3` because
`exp 3 * tableBuilderPmfReal 1 2 (-2) = tableBuilderPmfReal 1 2 (-1)`. -/
lemma privacyLossSet_boundary_counterexample :
    ⌊(1 / 2 : ℝ) - 3 / (2 * 1)⌋ = -1 ∧ (-1 : ℤ) ∉ privacyLossSet 1 2 3 := by
  refine ⟨?_, ?_⟩
  · have hval : (1 / 2 : ℝ) - 3 / (2 * 1) = (-1 : ℤ) := by norm_num
    rw [hval, Int.floor_intCast]
  · rw [mem_privacyLossSet_iff, not_and, not_lt]
    intro _
    have hm2 : (-2 : ℤ) ∈ supportInterval 2 :=
      (mem_supportInterval_iff 2 (-2)).mpr ⟨by omega, by omega⟩
    have hm1 : (-1 : ℤ) ∈ supportInterval 2 :=
      (mem_supportInterval_iff 2 (-1)).mpr ⟨by omega, by omega⟩
    have hsub : (-1 : ℤ) - 1 = -2 := by norm_num
    rw [hsub, tableBuilderPmfReal_of_mem hm2, tableBuilderPmfReal_of_mem hm1]
    have hexp : Real.exp 3 * Real.exp (-1 * ((-2 : ℤ) : ℝ) ^ 2) =
        Real.exp (-1 * ((-1 : ℤ) : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; norm_num
    refine le_of_eq ?_
    calc
      tableBuilderNormConst 1 2 * Real.exp (-1 * ((-1 : ℤ) : ℝ) ^ 2)
        = tableBuilderNormConst 1 2 * (Real.exp 3 * Real.exp (-1 * ((-2 : ℤ) : ℝ) ^ 2)) := by
          rw [hexp]
      _ = Real.exp 3 * (tableBuilderNormConst 1 2 * Real.exp (-1 * ((-2 : ℤ) : ℝ) ^ 2)) := by
          ring

/-- Counterexample for the sign of `ι` in Proposition 3: at
`D = 1`, `ε = 1`, `ι = -(1 / 3)`, we have `0 < -ι ≤ 2 * ε / (4 * D^2 - 1)`, yet using
`γ_bad = ε / (2 * D - 1) - ι = 4 / 3` fails `(1, C * exp(-γ_bad * 1^2))`-DP on the single-bit
counting query `q : Bool → ℤ`. -/
lemma prop3_minus_iota_counterexample :
    let ε : ℝ := 1
    let D : ℕ := 1
    let ι : ℝ := -(1 / 3 : ℝ)
    let γ_bad : ℝ := ε / (2 * (D : ℝ) - 1) - ι
    let δ_bad : ℝ := tableBuilderNormConst γ_bad D * Real.exp (-γ_bad * (D : ℝ) ^ 2)
    let q : Bool → ℤ := fun b ↦ if b then 1 else 0
    (0 < -ι ∧ -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1)) ∧
      IsCountingQuery (fun b₁ b₂ : Bool ↦ b₁ ≠ b₂) q ∧
      ¬ IsApproxDPMechanism (fun b₁ b₂ : Bool ↦ b₁ ≠ b₂)
        (additiveNoiseMechanism q (tableBuilderPMF γ_bad D)) ε δ_bad := by
  intro ε D ι γ_bad δ_bad q
  refine ⟨by dsimp only [ε, D, ι]; norm_num, fun b₁ b₂ _ ↦ by cases b₁ <;> cases b₂ <;> simp [q],
    fun hdp ↦ ?_⟩
  have hγ_val : γ_bad = 4 / 3 := by dsimp only [γ_bad, ε, D, ι]; norm_num
  have hγ_pos : 0 < γ_bad := by rw [hγ_val]; norm_num
  have hε_pos : 0 < ε := by dsimp only [ε]; norm_num
  have hex : ∃ b₁ b₂ : Bool, (b₁ ≠ b₂) ∧ |q b₁ - q b₂| = 1 :=
    ⟨true, false, by decide, by dsimp only [q]; norm_num⟩
  have htight := proposition_2_tableBuilder_delta_tight hex hγ_pos hε_pos hdp
  have hfl_eq : ⌊(1 / 2 : ℝ) - ε / (2 * γ_bad)⌋ = 0 := by
    have hval : (1 / 2 : ℝ) - ε / (2 * γ_bad) = 1 / 8 := by
      rw [hγ_val]; dsimp only [ε]; norm_num
    rw [hval]
    apply le_antisymm
    · have : ⌊(1 / 8 : ℝ)⌋ < (0 : ℤ) + 1 := Int.floor_lt.mpr (by norm_num)
      omega
    · exact Int.le_floor.mpr (by norm_num)
  have hnot_le : ¬ ⌊(1 / 2 : ℝ) - ε / (2 * γ_bad)⌋ ≤ -(D : ℤ) := by
    rw [hfl_eq]; dsimp only [D]; omega
  rw [tableBuilderDelta_def] at htight
  split_ifs at htight
  rw [hfl_eq] at htight
  have hIcc : Finset.Icc (-(D : ℤ) + 1) 0 = {0} := by dsimp only [D]; rfl
  rw [hIcc, Finset.sum_singleton] at htight
  dsimp only [δ_bad, D] at htight
  have hC_pos : 0 < tableBuilderNormConst γ_bad 1 := tableBuilderNormConst_pos γ_bad 1
  have hexp0 : Real.exp (-γ_bad * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  have hexp1 :
      Real.exp ε * Real.exp (-γ_bad * (((0 : ℤ) : ℝ) - 1) ^ 2) = Real.exp (-(1 / 3)) := by
    rw [hγ_val]; dsimp only [ε]; rw [← Real.exp_add]; congr 1; norm_num
  have hexp_lt : Real.exp (-(1 / 3 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos :
      0 < Real.exp (-γ_bad * ((0 : ℤ) : ℝ) ^ 2) -
        Real.exp ε * Real.exp (-γ_bad * (((0 : ℤ) : ℝ) - 1) ^ 2) := by
    rw [hexp0, hexp1]; linarith
  linarith [mul_pos hC_pos hexp_pos]

end SourceCounterexamples

end Papers.arxiv_2303_13771
