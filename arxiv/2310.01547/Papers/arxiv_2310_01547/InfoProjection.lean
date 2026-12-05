module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.BoundedMeanProjection
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2310_01547.Defs

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.EventProjection
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Information Projections and `[0, 1]` Specialization (arXiv:2310.01547, §4.1)

  Formalizes the foundational information projection machinery from Shekhar and Ramdas (2023):
- General one-sided and inverse information projections (`klInfPlus`, `klInfMinus`,
  `klInfPlusInv`, `klInfMinusInv`) on an arbitrary class `𝒫₀ : Set (Measure ℝ)` (`def:klinf`,
  `eq:inverse-klinf`, `eq:inverse-klinf-minus`).
- Specialization to probability measures supported on `[0, 1]` (`probUnitInterval`), bridged to
  `InformationTheory.klInfGe` and `InformationTheory.klInfLe`, with convexity, continuity on
  `(-∞, 1)` / `(0, ∞)`, and `[0, 1]`-valued inverses (`klInfPlusUnitInv`, `klInfMinusUnitInv`).
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_2310_01547

/-! ### 1. General Information Projections on `ℝ` (§4.1, `def:klinf`) -/

section GeneralProjection

/-- Right-sided information projection
`KL_inf^+(P, m, 𝒫₀) = inf { D_KL(P, Q) : Q ∈ 𝒫₀, μ_Q ≥ m }`. -/
noncomputable def klInfPlus (P : Measure ℝ) (m : ℝ) (𝒫₀ : Set (Measure ℝ)) : ℝ≥0∞ :=
  ⨅ Q ∈ 𝒫₀, ⨅ (_ : IsProbabilityMeasure Q) (_ : Integrable id Q) (_ : m ≤ ∫ x, x ∂Q),
    InformationTheory.klDiv P Q

lemma klInfPlus_def (P : Measure ℝ) (m : ℝ) (𝒫₀ : Set (Measure ℝ)) :
    klInfPlus P m 𝒫₀ =
      ⨅ Q ∈ 𝒫₀, ⨅ (_ : IsProbabilityMeasure Q) (_ : Integrable id Q) (_ : m ≤ ∫ x, x ∂Q),
        InformationTheory.klDiv P Q := by rfl

/-- Left-sided information projection
`KL_inf^-(P, m, 𝒫₀) = inf { D_KL(P, Q) : Q ∈ 𝒫₀, μ_Q ≤ m }`. -/
noncomputable def klInfMinus (P : Measure ℝ) (m : ℝ) (𝒫₀ : Set (Measure ℝ)) : ℝ≥0∞ :=
  ⨅ Q ∈ 𝒫₀, ⨅ (_ : IsProbabilityMeasure Q) (_ : Integrable id Q) (_ : ∫ x, x ∂Q ≤ m),
    InformationTheory.klDiv P Q

lemma klInfMinus_def (P : Measure ℝ) (m : ℝ) (𝒫₀ : Set (Measure ℝ)) :
    klInfMinus P m 𝒫₀ =
      ⨅ Q ∈ 𝒫₀, ⨅ (_ : IsProbabilityMeasure Q) (_ : Integrable id Q) (_ : ∫ x, x ∂Q ≤ m),
        InformationTheory.klDiv P Q := by rfl

/-- Inverse right-sided information projection `inf { m : ℝ | x ≤ klInfPlus P m 𝒫₀ }`
(`eq:inverse-klinf`). -/
noncomputable def klInfPlusInv (P : Measure ℝ) (𝒫₀ : Set (Measure ℝ)) (x : ℝ≥0∞) : ℝ :=
  sInf {m : ℝ | x ≤ klInfPlus P m 𝒫₀}

lemma klInfPlusInv_def (P : Measure ℝ) (𝒫₀ : Set (Measure ℝ)) (x : ℝ≥0∞) :
    klInfPlusInv P 𝒫₀ x = sInf {m : ℝ | x ≤ klInfPlus P m 𝒫₀} := by rfl

/-- Inverse left-sided information projection `sup { m : ℝ | x ≤ klInfMinus P m 𝒫₀ }`
(`eq:inverse-klinf-minus`). -/
noncomputable def klInfMinusInv (P : Measure ℝ) (𝒫₀ : Set (Measure ℝ)) (x : ℝ≥0∞) : ℝ :=
  sSup {m : ℝ | x ≤ klInfMinus P m 𝒫₀}

lemma klInfMinusInv_def (P : Measure ℝ) (𝒫₀ : Set (Measure ℝ)) (x : ℝ≥0∞) :
    klInfMinusInv P 𝒫₀ x = sSup {m : ℝ | x ≤ klInfMinus P m 𝒫₀} := by rfl

lemma klInfPlus_le_klDiv {P Q : Measure ℝ} {m : ℝ} {𝒫₀ : Set (Measure ℝ)}
    (hQ : Q ∈ 𝒫₀) [IsProbabilityMeasure Q] (hQint : Integrable id Q) (hm : m ≤ ∫ x, x ∂Q) :
    klInfPlus P m 𝒫₀ ≤ InformationTheory.klDiv P Q := by
  rw [klInfPlus_def]
  exact iInf₂_le_of_le Q hQ (iInf_le_of_le ‹_› (iInf_le_of_le hQint (iInf_le_of_le hm le_rfl)))

lemma klInfMinus_le_klDiv {P Q : Measure ℝ} {m : ℝ} {𝒫₀ : Set (Measure ℝ)}
    (hQ : Q ∈ 𝒫₀) [IsProbabilityMeasure Q] (hQint : Integrable id Q) (hm : ∫ x, x ∂Q ≤ m) :
    klInfMinus P m 𝒫₀ ≤ InformationTheory.klDiv P Q := by
  rw [klInfMinus_def]
  exact iInf₂_le_of_le Q hQ (iInf_le_of_le ‹_› (iInf_le_of_le hQint (iInf_le_of_le hm le_rfl)))

lemma klInfPlus_mono (P : Measure ℝ) (𝒫₀ : Set (Measure ℝ)) :
    Monotone (fun m ↦ klInfPlus P m 𝒫₀) := by
  intro m₁ m₂ hm
  dsimp only
  rw [klInfPlus_def]
  refine le_iInf₂ fun Q hQ ↦ le_iInf fun _ ↦ le_iInf fun hQint ↦ le_iInf fun hQm ↦ ?_
  exact klInfPlus_le_klDiv hQ hQint (hm.trans hQm)

lemma klInfMinus_anti (P : Measure ℝ) (𝒫₀ : Set (Measure ℝ)) :
    Antitone (fun m ↦ klInfMinus P m 𝒫₀) := by
  intro m₁ m₂ hm
  dsimp only
  rw [klInfMinus_def]
  refine le_iInf₂ fun Q hQ ↦ le_iInf fun _ ↦ le_iInf fun hQint ↦ le_iInf fun hQm ↦ ?_
  exact klInfMinus_le_klDiv hQ hQint (hQm.trans hm)

lemma klInfPlus_anti_class (P : Measure ℝ) (m : ℝ) {𝒫₀ 𝒫₁ : Set (Measure ℝ)} (h : 𝒫₀ ⊆ 𝒫₁) :
    klInfPlus P m 𝒫₁ ≤ klInfPlus P m 𝒫₀ := by
  rw [klInfPlus_def]
  exact le_iInf₂ fun Q hQ ↦ le_iInf fun _ ↦ le_iInf fun hQint ↦ le_iInf fun hQm ↦
    klInfPlus_le_klDiv (h hQ) hQint hQm

lemma klInfMinus_anti_class (P : Measure ℝ) (m : ℝ) {𝒫₀ 𝒫₁ : Set (Measure ℝ)} (h : 𝒫₀ ⊆ 𝒫₁) :
    klInfMinus P m 𝒫₁ ≤ klInfMinus P m 𝒫₀ := by
  rw [klInfMinus_def]
  exact le_iInf₂ fun Q hQ ↦ le_iInf fun _ ↦ le_iInf fun hQint ↦ le_iInf fun hQm ↦
    klInfMinus_le_klDiv (h hQ) hQint hQm

lemma klInfPlus_eq_zero_of_mem {P : Measure ℝ} [IsProbabilityMeasure P] {m : ℝ}
    {𝒫₀ : Set (Measure ℝ)} (hP : P ∈ 𝒫₀) (hPint : Integrable id P) (hm : m ≤ ∫ x, x ∂P) :
    klInfPlus P m 𝒫₀ = 0 :=
  le_antisymm ((klInfPlus_le_klDiv hP hPint hm).trans_eq (InformationTheory.klDiv_self P)) zero_le

lemma klInfMinus_eq_zero_of_mem {P : Measure ℝ} [IsProbabilityMeasure P] {m : ℝ}
    {𝒫₀ : Set (Measure ℝ)} (hP : P ∈ 𝒫₀) (hPint : Integrable id P) (hm : ∫ x, x ∂P ≤ m) :
    klInfMinus P m 𝒫₀ = 0 :=
  le_antisymm ((klInfMinus_le_klDiv hP hPint hm).trans_eq (InformationTheory.klDiv_self P)) zero_le

lemma bddBelow_setOf_le_klInfPlus {P : Measure ℝ} [IsProbabilityMeasure P]
    {𝒫₀ : Set (Measure ℝ)} (hP : P ∈ 𝒫₀) (hPint : Integrable id P) {x : ℝ≥0∞} (hx : 0 < x) :
    BddBelow {m : ℝ | x ≤ klInfPlus P m 𝒫₀} := by
  refine ⟨∫ y, y ∂P, fun m hm ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have h0 : klInfPlus P m 𝒫₀ = 0 := klInfPlus_eq_zero_of_mem hP hPint hlt.le
  exact not_lt_of_ge hm (h0 ▸ hx)

lemma bddAbove_setOf_le_klInfMinus {P : Measure ℝ} [IsProbabilityMeasure P]
    {𝒫₀ : Set (Measure ℝ)} (hP : P ∈ 𝒫₀) (hPint : Integrable id P) {x : ℝ≥0∞} (hx : 0 < x) :
    BddAbove {m : ℝ | x ≤ klInfMinus P m 𝒫₀} := by
  refine ⟨∫ y, y ∂P, fun m hm ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have h0 : klInfMinus P m 𝒫₀ = 0 := klInfMinus_eq_zero_of_mem hP hPint hgt.le
  exact not_lt_of_ge hm (h0 ▸ hx)

lemma le_klInfPlusInv_of_mem {P : Measure ℝ} [IsProbabilityMeasure P]
    {𝒫₀ : Set (Measure ℝ)} (hP : P ∈ 𝒫₀) (hPint : Integrable id P) {x : ℝ≥0∞} (hx : 0 < x)
    (hne : {m : ℝ | x ≤ klInfPlus P m 𝒫₀}.Nonempty) :
    ∫ y, y ∂P ≤ klInfPlusInv P 𝒫₀ x := by
  rw [klInfPlusInv_def]
  refine le_csInf hne fun m hm ↦ ?_
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hm ((klInfPlus_eq_zero_of_mem hP hPint hlt.le).symm ▸ hx)

lemma klInfMinusInv_le_of_mem {P : Measure ℝ} [IsProbabilityMeasure P]
    {𝒫₀ : Set (Measure ℝ)} (hP : P ∈ 𝒫₀) (hPint : Integrable id P) {x : ℝ≥0∞} (hx : 0 < x)
    (hne : {m : ℝ | x ≤ klInfMinus P m 𝒫₀}.Nonempty) :
    klInfMinusInv P 𝒫₀ x ≤ ∫ y, y ∂P := by
  rw [klInfMinusInv_def]
  refine csSup_le hne fun m hm ↦ ?_
  by_contra hgt
  push Not at hgt
  exact not_lt_of_ge hm ((klInfMinus_eq_zero_of_mem hP hPint hgt.le).symm ▸ hx)

lemma klInfPlusInv_le_of_le {P : Measure ℝ} {𝒫₀ : Set (Measure ℝ)} {m : ℝ} {x : ℝ≥0∞}
    (hbdd : BddBelow {m' : ℝ | x ≤ klInfPlus P m' 𝒫₀}) (hm : x ≤ klInfPlus P m 𝒫₀) :
    klInfPlusInv P 𝒫₀ x ≤ m :=
  csInf_le hbdd hm

lemma klInfPlusInv_le_of_le_of_mem {P : Measure ℝ} [IsProbabilityMeasure P]
    {𝒫₀ : Set (Measure ℝ)} (hP : P ∈ 𝒫₀) (hPint : Integrable id P) {m : ℝ} {x : ℝ≥0∞}
    (hx : 0 < x) (hm : x ≤ klInfPlus P m 𝒫₀) :
    klInfPlusInv P 𝒫₀ x ≤ m :=
  klInfPlusInv_le_of_le (bddBelow_setOf_le_klInfPlus hP hPint hx) hm

lemma klInfPlus_lt_of_lt_klInfPlusInv {P : Measure ℝ} {𝒫₀ : Set (Measure ℝ)} {m : ℝ} {x : ℝ≥0∞}
    (hbdd : BddBelow {m' : ℝ | x ≤ klInfPlus P m' 𝒫₀}) (hm : m < klInfPlusInv P 𝒫₀ x) :
    klInfPlus P m 𝒫₀ < x := by
  by_contra hle
  push Not at hle
  exact not_le_of_gt hm (klInfPlusInv_le_of_le hbdd hle)

lemma klInfPlus_lt_of_lt_klInfPlusInv_of_mem {P : Measure ℝ} [IsProbabilityMeasure P]
    {𝒫₀ : Set (Measure ℝ)} (hP : P ∈ 𝒫₀) (hPint : Integrable id P) {m : ℝ} {x : ℝ≥0∞}
    (hx : 0 < x) (hm : m < klInfPlusInv P 𝒫₀ x) :
    klInfPlus P m 𝒫₀ < x :=
  klInfPlus_lt_of_lt_klInfPlusInv (bddBelow_setOf_le_klInfPlus hP hPint hx) hm

lemma klInfPlusInv_mono {P : Measure ℝ} {𝒫₀ : Set (Measure ℝ)} {x₁ x₂ : ℝ≥0∞} (hx : x₁ ≤ x₂)
    (hbdd : BddBelow {m : ℝ | x₁ ≤ klInfPlus P m 𝒫₀})
    (hne : {m : ℝ | x₂ ≤ klInfPlus P m 𝒫₀}.Nonempty) :
    klInfPlusInv P 𝒫₀ x₁ ≤ klInfPlusInv P 𝒫₀ x₂ :=
  csInf_le_csInf hbdd hne fun _ hm ↦ hx.trans hm

lemma le_klInfMinusInv_of_le {P : Measure ℝ} {𝒫₀ : Set (Measure ℝ)} {m : ℝ} {x : ℝ≥0∞}
    (hbdd : BddAbove {m' : ℝ | x ≤ klInfMinus P m' 𝒫₀}) (hm : x ≤ klInfMinus P m 𝒫₀) :
    m ≤ klInfMinusInv P 𝒫₀ x :=
  le_csSup hbdd hm

lemma le_klInfMinusInv_of_le_of_mem {P : Measure ℝ} [IsProbabilityMeasure P]
    {𝒫₀ : Set (Measure ℝ)} (hP : P ∈ 𝒫₀) (hPint : Integrable id P) {m : ℝ} {x : ℝ≥0∞}
    (hx : 0 < x) (hm : x ≤ klInfMinus P m 𝒫₀) :
    m ≤ klInfMinusInv P 𝒫₀ x :=
  le_klInfMinusInv_of_le (bddAbove_setOf_le_klInfMinus hP hPint hx) hm

lemma klInfMinus_lt_of_klInfMinusInv_lt {P : Measure ℝ} {𝒫₀ : Set (Measure ℝ)} {m : ℝ}
    {x : ℝ≥0∞} (hbdd : BddAbove {m' : ℝ | x ≤ klInfMinus P m' 𝒫₀})
    (hm : klInfMinusInv P 𝒫₀ x < m) :
    klInfMinus P m 𝒫₀ < x := by
  by_contra hle
  push Not at hle
  exact not_le_of_gt hm (le_klInfMinusInv_of_le hbdd hle)

lemma klInfMinus_lt_of_klInfMinusInv_lt_of_mem {P : Measure ℝ} [IsProbabilityMeasure P]
    {𝒫₀ : Set (Measure ℝ)} (hP : P ∈ 𝒫₀) (hPint : Integrable id P) {m : ℝ} {x : ℝ≥0∞}
    (hx : 0 < x) (hm : klInfMinusInv P 𝒫₀ x < m) :
    klInfMinus P m 𝒫₀ < x :=
  klInfMinus_lt_of_klInfMinusInv_lt (bddAbove_setOf_le_klInfMinus hP hPint hx) hm

lemma klInfMinusInv_anti {P : Measure ℝ} {𝒫₀ : Set (Measure ℝ)} {x₁ x₂ : ℝ≥0∞} (hx : x₁ ≤ x₂)
    (hbdd : BddAbove {m : ℝ | x₁ ≤ klInfMinus P m 𝒫₀})
    (hne : {m : ℝ | x₂ ≤ klInfMinus P m 𝒫₀}.Nonempty) :
    klInfMinusInv P 𝒫₀ x₂ ≤ klInfMinusInv P 𝒫₀ x₁ :=
  csSup_le_csSup hbdd hne fun _ hm ↦ hx.trans hm

end GeneralProjection

/-! ### 2. Bounded `[0, 1]` Specialization, Convexity, Continuity, and Inverses -/

section UnitIntervalProjection

/-- The class of Borel probability measures on `ℝ` supported on `[0, 1]`. -/
def probUnitInterval : Set (Measure ℝ) :=
  {Q : Measure ℝ | IsProbabilityMeasure Q ∧ ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1}

lemma probUnitInterval_def :
    probUnitInterval =
      {Q : Measure ℝ | IsProbabilityMeasure Q ∧ ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp]
lemma mem_probUnitInterval_iff {Q : Measure ℝ} :
    Q ∈ probUnitInterval ↔ IsProbabilityMeasure Q ∧ ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1 := by
  exact Iff.rfl

private lemma integrable_id_of_ae_mem_Icc {Q : Measure ℝ} [IsFiniteMeasure Q]
    (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) : Integrable id Q := by
  refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hQ] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

private lemma integral_mem_Icc_of_ae_mem_Icc {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) : ∫ x, x ∂Q ∈ Set.Icc (0 : ℝ) 1 := by
  have hint := integrable_id_of_ae_mem_Icc hQ
  refine ⟨integral_nonneg_of_ae (hQ.mono fun _ hx ↦ hx.1), ?_⟩
  calc ∫ x, x ∂Q ≤ ∫ _x, (1 : ℝ) ∂Q :=
        integral_mono_ae hint (integrable_const 1) (hQ.mono fun _ hx ↦ hx.2)
    _ = 1 := by simp

private lemma memLp_id_two_of_ae_mem_Icc {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) : MemLp id 2 P := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hP] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

private lemma ae_smul_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop}
    (h : ∀ᵐ x ∂μ, p x) (c : ℝ≥0∞) : ∀ᵐ x ∂(c • μ), p x := by
  rw [ae_iff] at h ⊢
  simp [h]

private lemma measurable_one_sub : Measurable (fun t : ℝ ↦ 1 - t) :=
  measurable_const.sub measurable_id

private lemma isProbabilityMeasure_map_one_sub (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := by
  constructor
  rw [Measure.map_apply measurable_one_sub MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma ae_mem_Icc_map_one_sub {P : Measure ℝ} (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂P.map (fun t : ℝ ↦ 1 - t), x ∈ Set.Icc (0 : ℝ) 1 := by
  refine (ae_map_iff measurable_one_sub.aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [hP] with x hx
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma integral_map_one_sub {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, x ∂P.map (fun t : ℝ ↦ 1 - t) = 1 - ∫ x, x ∂P := by
  have h := integral_map (μ := P) (φ := fun t : ℝ ↦ 1 - t) (f := fun x : ℝ ↦ x)
    measurable_one_sub.aemeasurable aestronglyMeasurable_id
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_of_ae_mem_Icc hP
  rw [h, integral_sub (integrable_const 1) hid, integral_const, probReal_univ,
    smul_eq_mul, mul_one]

private lemma variance_map_one_sub {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    Var[id; P.map (fun t : ℝ ↦ 1 - t)] = Var[id; P] := by
  let P' := P.map (fun t : ℝ ↦ 1 - t)
  have _ : IsProbabilityMeasure P' := isProbabilityMeasure_map_one_sub P
  have hP'_Icc : ∀ᵐ x ∂P', x ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_map_one_sub hP
  have h1 := InformationTheory.integral_sub_sq_eq_variance_add_sq
    (memLp_id_two_of_ae_mem_Icc hP) (∫ x, x ∂P)
  have h2 := InformationTheory.integral_sub_sq_eq_variance_add_sq
    (memLp_id_two_of_ae_mem_Icc hP'_Icc) (∫ x, x ∂P')
  rw [sub_self, sq, mul_zero, add_zero] at h1 h2
  have hmap : ∫ x, (x - ∫ y, y ∂P') ^ 2 ∂P' = ∫ t, (t - ∫ y, y ∂P) ^ 2 ∂P := by
    rw [integral_map measurable_one_sub.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)), integral_map_one_sub hP]
    congr 1; ext t; ring
  have hvarP : ∫ x, (x - ∫ y, y ∂P) ^ 2 ∂P = Var[id; P] := by
    simpa [id] using h1
  have hvarP' : ∫ x, (x - ∫ y, y ∂P') ^ 2 ∂P' = Var[id; P'] := by
    simpa [id] using h2
  change Var[id; P'] = Var[id; P]
  rw [← hvarP', ← hvarP, hmap]

/-- Bridge: `klInfPlus` over `probUnitInterval` equals `InformationTheory.klInfGe`. -/
theorem klInfPlus_probUnitInterval_eq_klInfGe (P : Measure ℝ) (m : ℝ) :
    klInfPlus P m probUnitInterval = InformationTheory.klInfGe P m := by
  refine le_antisymm ?_ ?_
  · rw [InformationTheory.klInfGe_def]
    refine le_iInf fun Q ↦ le_iInf fun _ ↦ le_iInf fun hQ ↦ le_iInf fun hm ↦ ?_
    exact klInfPlus_le_klDiv ⟨‹_›, hQ⟩ (integrable_id_of_ae_mem_Icc hQ) hm
  · rw [klInfPlus_def]
    refine le_iInf₂ fun Q hQ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hm ↦ ?_
    exact InformationTheory.klInfGe_le_klDiv hQ.2 hm

/-- Bridge: `klInfMinus` over `probUnitInterval` equals `InformationTheory.klInfLe`. -/
theorem klInfMinus_probUnitInterval_eq_klInfLe (P : Measure ℝ) (m : ℝ) :
    klInfMinus P m probUnitInterval = InformationTheory.klInfLe P m := by
  refine le_antisymm ?_ ?_
  · rw [InformationTheory.klInfLe_def]
    refine le_iInf fun Q ↦ le_iInf fun _ ↦ le_iInf fun hQ ↦ le_iInf fun hm ↦ ?_
    exact klInfMinus_le_klDiv ⟨‹_›, hQ⟩ (integrable_id_of_ae_mem_Icc hQ) hm
  · rw [klInfMinus_def]
    refine le_iInf₂ fun Q hQ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hm ↦ ?_
    exact InformationTheory.klInfLe_le_klDiv hQ.2 hm

/-- Real-valued right-sided `[0, 1]` information projection `(klInfGe P m).toReal`. -/
noncomputable def klInfPlusUnit (P : Measure ℝ) (m : ℝ) : ℝ :=
  (InformationTheory.klInfGe P m).toReal

lemma klInfPlusUnit_def (P : Measure ℝ) (m : ℝ) :
    klInfPlusUnit P m = (InformationTheory.klInfGe P m).toReal := by rfl

/-- Real-valued left-sided `[0, 1]` information projection `(klInfLe P m).toReal`. -/
noncomputable def klInfMinusUnit (P : Measure ℝ) (m : ℝ) : ℝ :=
  (InformationTheory.klInfLe P m).toReal

lemma klInfMinusUnit_def (P : Measure ℝ) (m : ℝ) :
    klInfMinusUnit P m = (InformationTheory.klInfLe P m).toReal := by rfl

lemma klInfPlusUnit_nonneg (P : Measure ℝ) (m : ℝ) : 0 ≤ klInfPlusUnit P m :=
  ENNReal.toReal_nonneg

lemma klInfMinusUnit_nonneg (P : Measure ℝ) (m : ℝ) : 0 ≤ klInfMinusUnit P m :=
  ENNReal.toReal_nonneg

lemma klInfPlusUnit_eq_zero_of_le_integral {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m ≤ ∫ x, x ∂P) :
    klInfPlusUnit P m = 0 := by
  rw [klInfPlusUnit_def, InformationTheory.klInfGe_eq_zero_of_le_integral hP hm,
    ENNReal.toReal_zero]

lemma klInfMinusUnit_eq_zero_of_integral_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : ∫ x, x ∂P ≤ m) :
    klInfMinusUnit P m = 0 := by
  rw [klInfMinusUnit_def, InformationTheory.klInfLe_eq_zero_of_integral_le hP hm,
    ENNReal.toReal_zero]

lemma klInfPlusUnit_mono_of_lt_one {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) (hm₂ : m₂ < 1) :
    klInfPlusUnit P m₁ ≤ klInfPlusUnit P m₂ :=
  ENNReal.toReal_mono (InformationTheory.klInfGe_ne_top_of_lt_one hP hm₂)
    (InformationTheory.klInfGe_mono P hm)

lemma klInfMinusUnit_eq_klInfPlusUnit_map_one_sub (P : Measure ℝ) [IsFiniteMeasure P] (m : ℝ) :
    klInfMinusUnit P m = klInfPlusUnit (P.map (fun x : ℝ ↦ 1 - x)) (1 - m) := by
  rw [klInfMinusUnit_def, klInfPlusUnit_def, InformationTheory.klInfLe_eq_klInfGe_map_one_sub]

lemma klInfMinusUnit_anti_of_pos {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm : m₁ ≤ m₂) :
    klInfMinusUnit P m₂ ≤ klInfMinusUnit P m₁ := by
  rw [klInfMinusUnit_eq_klInfPlusUnit_map_one_sub, klInfMinusUnit_eq_klInfPlusUnit_map_one_sub]
  have _ : IsProbabilityMeasure (P.map (fun x : ℝ ↦ 1 - x)) := isProbabilityMeasure_map_one_sub P
  exact klInfPlusUnit_mono_of_lt_one (ae_mem_Icc_map_one_sub hP) (by linarith) (by linarith)

private lemma exists_klDiv_lt_of_klInfGe {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Measure ℝ, ∃ _ : IsProbabilityMeasure Q,
      (∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) ∧ m ≤ ∫ x, x ∂Q ∧
        InformationTheory.klDiv P Q < InformationTheory.klInfGe P m + ENNReal.ofReal ε := by
  have hfin := InformationTheory.klInfGe_ne_top_of_lt_one hP hm
  have hlt : InformationTheory.klInfGe P m <
      InformationTheory.klInfGe P m + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr hε).ne'
  have hlt' := hlt
  rw [InformationTheory.klInfGe_def] at hlt'
  simp only [iInf_lt_iff] at hlt'
  rcases hlt' with ⟨Q, hQp, hQIcc, hQm, hkl⟩
  exact ⟨Q, hQp, hQIcc, hQm, by rwa [← InformationTheory.klInfGe_def] at hkl⟩

/-- Convexity of `klInfPlusUnit P` on `(-∞, 1)` for `P` supported on `[0, 1]`. -/
theorem convexOn_klInfPlusUnit {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Set.Iio (1 : ℝ)) (klInfPlusUnit P) := by
  refine ⟨convex_Iio 1, fun m₁ hm₁ m₂ hm₂ a b ha hb hab ↦ ?_⟩
  have hm : a * m₁ + b * m₂ < 1 := by
    have h1 : m₁ < 1 := Set.mem_Iio.mp hm₁
    have h2 : m₂ < 1 := Set.mem_Iio.mp hm₂
    calc a * m₁ + b * m₂ < a * 1 + b * 1 := by
          rcases ha.eq_or_lt with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · have hlt₁ : a * m₁ < a * 1 := mul_lt_mul_of_pos_left h1 ha_pos
            have hle₂ : b * m₂ ≤ b * 1 := mul_le_mul_of_nonneg_left h2.le hb
            linarith
      _ = 1 := by linarith
  have hle_enn : ∀ ε : ℝ, 0 < ε →
      InformationTheory.klInfGe P (a * m₁ + b * m₂) ≤
        ENNReal.ofReal (a * klInfPlusUnit P m₁ + b * klInfPlusUnit P m₂ + ε) := by
    intro ε hε
    obtain ⟨Q₁, hQ₁p, hQ₁Icc, hQ₁m, hkl₁⟩ :=
      exists_klDiv_lt_of_klInfGe hP hm₁ hε
    obtain ⟨Q₂, hQ₂p, hQ₂Icc, hQ₂m, hkl₂⟩ :=
      exists_klDiv_lt_of_klInfGe hP hm₂ hε
    let a' : ℝ≥0 := Real.toNNReal a
    let b' : ℝ≥0 := Real.toNNReal b
    have hab' : a' + b' = 1 := by
      ext; simp [a', b', Real.coe_toNNReal a ha, Real.coe_toNNReal b hb, hab]
    let Q : Measure ℝ := a' • Q₁ + b' • Q₂
    have hQp : IsProbabilityMeasure Q := by
      constructor
      simp only [Q, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
      exact_mod_cast hab'
    have hQIcc : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_add_measure_iff]
      exact ⟨ae_smul_of_ae hQ₁Icc _, ae_smul_of_ae hQ₂Icc _⟩
    have hQm : a * m₁ + b * m₂ ≤ ∫ x, x ∂Q := by
      have hi₁ : Integrable (fun x : ℝ ↦ x) ((a' : ℝ≥0∞) • Q₁) :=
        (integrable_id_of_ae_mem_Icc hQ₁Icc).smul_measure (ENNReal.coe_ne_top (r := a'))
      have hi₂ : Integrable (fun x : ℝ ↦ x) ((b' : ℝ≥0∞) • Q₂) :=
        (integrable_id_of_ae_mem_Icc hQ₂Icc).smul_measure (ENNReal.coe_ne_top (r := b'))
      have hQeq : Q = (a' : ℝ≥0∞) • Q₁ + (b' : ℝ≥0∞) • Q₂ := by rfl
      rw [hQeq, integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
        ENNReal.coe_toReal, ENNReal.coe_toReal, Real.coe_toNNReal a ha, Real.coe_toNNReal b hb,
        smul_eq_mul, smul_eq_mul]
      nlinarith
    have hconv := InformationTheory.klDiv_smul_add_smul_right_le
      (μ := P) (ν₁ := Q₁) (ν₂ := Q₂) hab'
    have h1 : InformationTheory.klInfGe P (a * m₁ + b * m₂) ≤ InformationTheory.klDiv P Q :=
      InformationTheory.klInfGe_le_klDiv hQIcc hQm
    have hfin₁ := InformationTheory.klInfGe_ne_top_of_lt_one hP hm₁
    have hfin₂ := InformationTheory.klInfGe_ne_top_of_lt_one hP hm₂
    have hkl₁_le : InformationTheory.klDiv P Q₁ ≤
        ENNReal.ofReal (klInfPlusUnit P m₁ + ε) := by
      rw [klInfPlusUnit_def, ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le,
        ENNReal.ofReal_toReal hfin₁]
      exact hkl₁.le
    have hkl₂_le : InformationTheory.klDiv P Q₂ ≤
        ENNReal.ofReal (klInfPlusUnit P m₂ + ε) := by
      rw [klInfPlusUnit_def, ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le,
        ENNReal.ofReal_toReal hfin₂]
      exact hkl₂.le
    calc InformationTheory.klInfGe P (a * m₁ + b * m₂)
        ≤ (a' : ℝ≥0∞) * InformationTheory.klDiv P Q₁ +
            (b' : ℝ≥0∞) * InformationTheory.klDiv P Q₂ := h1.trans hconv
      _ ≤ (a' : ℝ≥0∞) * ENNReal.ofReal (klInfPlusUnit P m₁ + ε) +
            (b' : ℝ≥0∞) * ENNReal.ofReal (klInfPlusUnit P m₂ + ε) := by gcongr
      _ = ENNReal.ofReal (a * (klInfPlusUnit P m₁ + ε) + b * (klInfPlusUnit P m₂ + ε)) := by
            have ha1 : (a' : ℝ≥0∞) = ENNReal.ofReal a := by
              rw [← ENNReal.ofReal_coe_nnreal]; simp [a', Real.coe_toNNReal a ha]
            have hb1 : (b' : ℝ≥0∞) = ENNReal.ofReal b := by
              rw [← ENNReal.ofReal_coe_nnreal]; simp [b', Real.coe_toNNReal b hb]
            have hnn₁ : 0 ≤ klInfPlusUnit P m₁ + ε :=
              add_nonneg (klInfPlusUnit_nonneg P m₁) hε.le
            have hnn₂ : 0 ≤ klInfPlusUnit P m₂ + ε :=
              add_nonneg (klInfPlusUnit_nonneg P m₂) hε.le
            rw [ha1, hb1, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
              ← ENNReal.ofReal_add (mul_nonneg ha hnn₁) (mul_nonneg hb hnn₂)]
      _ = ENNReal.ofReal (a * klInfPlusUnit P m₁ + b * klInfPlusUnit P m₂ + ε) := by
            congr 1; linear_combination ε * hab
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hle := hle_enn ε hε
  rw [← ENNReal.ofReal_toReal (InformationTheory.klInfGe_ne_top_of_lt_one hP hm)] at hle
  have hnn : 0 ≤ a * klInfPlusUnit P m₁ + b * klInfPlusUnit P m₂ + ε :=
    add_nonneg (add_nonneg (mul_nonneg ha (klInfPlusUnit_nonneg P m₁))
      (mul_nonneg hb (klInfPlusUnit_nonneg P m₂))) hε.le
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hle

/-- Continuity of `klInfPlusUnit P` on `(-∞, 1)` for `P` supported on `[0, 1]`. -/
theorem continuousOn_klInfPlusUnit {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (klInfPlusUnit P) (Set.Iio (1 : ℝ)) :=
  (convexOn_klInfPlusUnit hP).continuousOn isOpen_Iio

/-- Continuity of `klInfMinusUnit P` on `(0, ∞)` for `P` supported on `[0, 1]`. -/
theorem continuousOn_klInfMinusUnit {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (klInfMinusUnit P) (Set.Ioi (0 : ℝ)) := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProbabilityMeasure_map_one_sub P
  have hcont : ContinuousOn (fun m ↦ klInfPlusUnit (P.map (fun t : ℝ ↦ 1 - t)) (1 - m))
      (Set.Ioi (0 : ℝ)) :=
    (continuousOn_klInfPlusUnit (ae_mem_Icc_map_one_sub hP)).comp
      (continuous_const.sub continuous_id).continuousOn fun m hm ↦ by
        change 1 - m < 1; linarith [Set.mem_Ioi.mp hm]
  refine hcont.congr fun m _ ↦ ?_
  exact klInfMinusUnit_eq_klInfPlusUnit_map_one_sub P m

/-- `[0, 1]`-bounded inverse right-sided information projection, defaulting to `1` when
`{m ∈ [0, 1] | ENNReal.ofReal x ≤ klInfGe P m}` is empty (e.g. `P = dirac 1` and `x > 0`). -/
noncomputable def klInfPlusUnitInv (P : Measure ℝ) (x : ℝ) : ℝ := by
  classical
  exact if {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfGe P m}.Nonempty
  then sInf {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfGe P m}
  else 1

lemma klInfPlusUnitInv_def (P : Measure ℝ) (x : ℝ) :
    klInfPlusUnitInv P x = by
      classical
      exact if {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfGe P m}.Nonempty
      then sInf {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfGe P m}
      else 1 := by rfl

/-- `[0, 1]`-bounded inverse left-sided information projection, defaulting to `0` when
`{m ∈ [0, 1] | ENNReal.ofReal x ≤ klInfLe P m}` is empty (e.g. `P = dirac 0` and `x > 0`). -/
noncomputable def klInfMinusUnitInv (P : Measure ℝ) (x : ℝ) : ℝ := by
  classical
  exact if {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfLe P m}.Nonempty
  then sSup {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfLe P m}
  else 0

lemma klInfMinusUnitInv_def (P : Measure ℝ) (x : ℝ) :
    klInfMinusUnitInv P x = by
      classical
      exact if {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfLe P m}.Nonempty
      then sSup {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfLe P m}
      else 0 := by rfl

private lemma bddBelow_klInfPlusUnitSet (P : Measure ℝ) (x : ℝ) :
    BddBelow {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfGe P m} :=
  ⟨0, fun _ h ↦ h.1.1⟩

lemma klInfPlusUnitInv_mem_Icc (P : Measure ℝ) (x : ℝ) :
    klInfPlusUnitInv P x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [klInfPlusUnitInv_def]
  split_ifs with hne
  · refine ⟨le_csInf hne fun m hm ↦ hm.1.1, ?_⟩
    obtain ⟨m₀, hm₀⟩ := hne
    exact (csInf_le (bddBelow_klInfPlusUnitSet P x) hm₀).trans hm₀.1.2
  · exact ⟨zero_le_one, le_rfl⟩

lemma klInfPlusUnitInv_mono (P : Measure ℝ) : Monotone (klInfPlusUnitInv P) := by
  classical
  intro x₁ x₂ hx
  rw [klInfPlusUnitInv_def, klInfPlusUnitInv_def]
  by_cases h1 :
      {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x₁ ≤ InformationTheory.klInfGe P m}.Nonempty
  · rw [ite_eq_left h1]
    by_cases h2 :
        {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x₂ ≤ InformationTheory.klInfGe P m}.Nonempty
    · rw [ite_eq_left h2]
      exact csInf_le_csInf (bddBelow_klInfPlusUnitSet P x₁) h2 fun _ hm ↦
        ⟨hm.1, (ENNReal.ofReal_le_ofReal hx).trans hm.2⟩
    · rw [ite_eq_right h2]
      obtain ⟨m₀, hm₀⟩ := h1
      exact (csInf_le (bddBelow_klInfPlusUnitSet P x₁) hm₀).trans hm₀.1.2
  · rw [ite_eq_right h1]
    by_cases h2 :
        {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x₂ ≤ InformationTheory.klInfGe P m}.Nonempty
    · exfalso
      obtain ⟨m₀, hm₀⟩ := h2
      exact h1 ⟨m₀, hm₀.1, (ENNReal.ofReal_le_ofReal hx).trans hm₀.2⟩
    · rw [ite_eq_right h2]

lemma klInfPlusUnitInv_le_of_le {P : Measure ℝ} {m x : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hle : ENNReal.ofReal x ≤ InformationTheory.klInfGe P m) :
    klInfPlusUnitInv P x ≤ m := by
  classical
  rw [klInfPlusUnitInv_def]
  have hne :
      {m' ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfGe P m'}.Nonempty :=
    ⟨m, hm, hle⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hne).elim)]
  exact csInf_le (bddBelow_klInfPlusUnitSet P x) ⟨hm, hle⟩

lemma le_klInfPlusUnitInv_of_klInfGe_lt {P : Measure ℝ} {m x : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hlt : InformationTheory.klInfGe P m < ENNReal.ofReal x) :
    m ≤ klInfPlusUnitInv P x := by
  classical
  rw [klInfPlusUnitInv_def]
  split_ifs with hne
  · by_contra hgt
    push Not at hgt
    obtain ⟨m', hm', hm'_lt⟩ := (csInf_lt_iff (bddBelow_klInfPlusUnitSet P x) hne).mp hgt
    exact not_lt_of_ge (hm'.2.trans (InformationTheory.klInfGe_mono P hm'_lt.le)) hlt
  · exact hm.2

lemma le_klInfPlusUnitInv_of_lt {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m x : ℝ} (hm : m ∈ Set.Ico (0 : ℝ) 1)
    (hlt : klInfPlusUnit P m < x) :
    m ≤ klInfPlusUnitInv P x := by
  refine le_klInfPlusUnitInv_of_klInfGe_lt ⟨hm.1, hm.2.le⟩ ?_
  have hfin := InformationTheory.klInfGe_ne_top_of_lt_one hP hm.2
  rw [klInfPlusUnit_def] at hlt
  rwa [← ENNReal.ofReal_toReal hfin,
    ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hlt)]

lemma ofReal_le_klInfGe_of_klInfPlusUnitInv_lt {P : Measure ℝ} {m x : ℝ}
    (hlt : klInfPlusUnitInv P x < m) (hm : m ≤ 1) :
    ENNReal.ofReal x ≤ InformationTheory.klInfGe P m := by
  classical
  rw [klInfPlusUnitInv_def] at hlt
  split_ifs at hlt with hne
  · obtain ⟨m', hm', hm'_lt⟩ := (csInf_lt_iff (bddBelow_klInfPlusUnitSet P x) hne).mp hlt
    exact hm'.2.trans (InformationTheory.klInfGe_mono P hm'_lt.le)
  · linarith

lemma le_klInfPlusUnit_of_klInfPlusUnitInv_lt {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m x : ℝ}
    (hlt : klInfPlusUnitInv P x < m) (hm : m < 1) :
    x ≤ klInfPlusUnit P m := by
  have h := ofReal_le_klInfGe_of_klInfPlusUnitInv_lt hlt hm.le
  rw [klInfPlusUnit_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (InformationTheory.klInfGe_ne_top_of_lt_one hP hm)).mp h

lemma klInfPlusUnitInv_eq_klInfPlusInv {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    klInfPlusUnitInv P x = klInfPlusInv P probUnitInterval (ENNReal.ofReal x) := by
  classical
  rw [klInfPlusUnitInv_def, klInfPlusInv_def]
  simp_rw [klInfPlus_probUnitInterval_eq_klInfGe]
  have hμ := integral_mem_Icc_of_ae_mem_Icc hP
  have htop : ∀ m : ℝ, 1 < m → InformationTheory.klInfGe P m = ⊤ := fun m hm1 ↦ by
    rw [InformationTheory.klInfGe_def]
    refine eq_top_iff.mpr (le_iInf fun Q ↦ le_iInf fun _ ↦ le_iInf fun hQ ↦ le_iInf fun hmQ ↦ ?_)
    exfalso
    linarith [(integral_mem_Icc_of_ae_mem_Icc hQ).2, hmQ]
  have hxpos : 0 < ENNReal.ofReal x := ENNReal.ofReal_pos.mpr hx
  have hge_zero : ∀ m : ℝ, ENNReal.ofReal x ≤ InformationTheory.klInfGe P m → 0 < m := fun m hm ↦ by
    by_contra hm0
    push Not at hm0
    have h0 : InformationTheory.klInfGe P m = 0 :=
      InformationTheory.klInfGe_eq_zero_of_le_integral hP (hm0.trans hμ.1)
    exact not_lt_of_ge hm (h0 ▸ hxpos)
  have hne_all : {m : ℝ | ENNReal.ofReal x ≤ InformationTheory.klInfGe P m}.Nonempty :=
    ⟨2, by dsimp only [Set.mem_ofPred_eq]; rw [htop 2 (by norm_num)]; exact le_top⟩
  have hbdd_all : BddBelow {m : ℝ | ENNReal.ofReal x ≤ InformationTheory.klInfGe P m} :=
    ⟨0, fun m hm ↦ (hge_zero m hm).le⟩
  split_ifs with hne
  · refine le_antisymm ?_ ?_
    · refine le_csInf hne_all fun m hm ↦ ?_
      by_cases hm1 : m ≤ 1
      · exact csInf_le (bddBelow_klInfPlusUnitSet P x) ⟨⟨(hge_zero m hm).le, hm1⟩, hm⟩
      · obtain ⟨m₀, hm₀⟩ := hne
        exact (csInf_le (bddBelow_klInfPlusUnitSet P x) hm₀).trans
          (hm₀.1.2.trans (le_of_not_ge hm1))
    · refine le_csInf hne fun m hm ↦ csInf_le hbdd_all hm.2
  · refine le_antisymm ?_ ?_
    · refine le_csInf hne_all fun m hm ↦ ?_
      by_contra hlt
      push Not at hlt
      exact hne ⟨m, ⟨(hge_zero m hm).le, hlt.le⟩, hm⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      exact csInf_le hbdd_all (by
        dsimp only [Set.mem_ofPred_eq]
        rw [htop (1 + ε) (by linarith)]
        exact le_top)

end UnitIntervalProjection

end Papers.arxiv_2310_01547
