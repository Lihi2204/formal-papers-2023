module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Kenis, Emanuel Laude, Panagiotis
   Patrinos, "Convex relaxations for large-scale graphically structured nonconvex problems with
   spherical constraints: An optimal transport approach", arXiv:2308.00079,
   https://arxiv.org/abs/2308.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Core Definitions for Optimal Transport Convex Relaxations on Graphs

This file defines the canonical optimization problems, operators, and spaces appearing in
Kenis, Laude, and Patrinos (2023), *Convex relaxations for large-scale graphically structured
nonconvex problems with spherical constraints: An optimal transport approach* (`arXiv:2308.00079`):

* `erealIntegral`: extended-real Lebesgue integral of lower-bounded measurable functions against a
  finite measure, avoiding Bochner default-zero totalization for non-integrable lsc costs.
* `underlyingSimpleGraph`, `IsDirectedTree`: tree condition for directed coupling graphs.
* `mrfEnergy`, `mrfPrimalVal`, `globalMarginalVal`, `otCost`, `localMarginalEnergy`,
  `localMarginalVal`: the pairwise MRF problem `(P)`, global marginal polytope relaxation,
  optimal transport cost `OT`, and local marginal polytope relaxation `(R-P)`.
* `dualConstraintSet`, `dualLinearOp`, `probSupportFun`, `negSupportReal`, `dualObjective`,
  `localMarginalDualVal`, `unconstrainedDualObjective`, `unconstrainedDualVal`: the general
  dual `(R-D)` and its unconstrained reformulation.
* `IsOneLipschitz`, `IsLipschitzWithConst`, `graphDivOp`, `metricDualObjective`, `metricDualVal`:
  the reduced metric dual `(mR-D)`.
* `HasModulusOfContinuity`, `HasProdModulusOfContinuity`: continuity moduli.
* `IsPolyOfDegreeLe`, `polyDualVal`, `unconstrainedPolyDualVal`, `metricPolyDualVal`: degree-`n`
  polynomial dual approximations `(R-D^n)` and `(mR-D^n)`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2308_00079

/-! ### Auxiliary `EReal` helpers -/

/-- Coercion of a finite real sum into `EReal`. -/
theorem ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_coe_ennreal_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ((ENNReal.ofReal x : ℝ≥0∞) : EReal) = (x : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hx]

/-- Coercion of a nonempty `iSup` from `ℝ≥0∞` into `EReal`. -/
theorem ereal_coe_ennreal_iSup {ι : Type*} [Nonempty ι] (f : ι → ℝ≥0∞) :
    ((⨆ i, f i : ℝ≥0∞) : EReal) = ⨆ i, (f i : EReal) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup f i))
  cases h : (⨆ i, (f i : EReal)) with
  | bot =>
    exfalso
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1 := (EReal.coe_ennreal_nonneg (f i₀)).trans (le_iSup (fun i ↦ (f i : EReal)) i₀)
    rw [h] at h1
    exact not_lt_of_ge h1 (by simp)
  | top => exact le_top
  | coe r =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hr0 : 0 ≤ r := by
      have h1 : (0 : EReal) ≤ (r : EReal) := by
        rw [← h]
        exact (EReal.coe_ennreal_nonneg _).trans (le_iSup (fun i ↦ (f i : EReal)) i₀)
      exact EReal.coe_le_coe_iff.mp h1
    rw [← ereal_coe_ennreal_ofReal_of_nonneg hr0, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine iSup_le fun i ↦ ?_
    have hi : (f i : EReal) ≤ (r : EReal) := h ▸ le_iSup (fun j ↦ (f j : EReal)) i
    rwa [← ereal_coe_ennreal_ofReal_of_nonneg hr0, EReal.coe_ennreal_le_coe_ennreal_iff] at hi

/-- Coercion of an `iInf` from `ℝ≥0∞` into `EReal`. -/
theorem ereal_coe_ennreal_iInf {ι : Type*} (f : ι → ℝ≥0∞) :
    ((⨅ i, f i : ℝ≥0∞) : EReal) = ⨅ i, (f i : EReal) := by
  refine le_antisymm (le_iInf fun i ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le f i)) ?_
  cases h : (⨅ i, (f i : EReal)) with
  | bot => exact bot_le
  | top =>
    have hall : ∀ i, f i = ⊤ := fun i ↦ by
      have hi : (⊤ : EReal) ≤ (f i : EReal) := h ▸ iInf_le (fun j ↦ (f j : EReal)) i
      exact EReal.coe_ennreal_eq_top_iff.mp (top_le_iff.mp hi)
    simp [hall]
  | coe r =>
    by_cases hr0 : 0 ≤ r
    · rw [← ereal_coe_ennreal_ofReal_of_nonneg hr0, EReal.coe_ennreal_le_coe_ennreal_iff]
      refine le_iInf fun i ↦ ?_
      have hi : (r : EReal) ≤ (f i : EReal) := h ▸ iInf_le (fun j ↦ (f j : EReal)) i
      rwa [← ereal_coe_ennreal_ofReal_of_nonneg hr0, EReal.coe_ennreal_le_coe_ennreal_iff] at hi
    · push Not at hr0
      exact (EReal.coe_le_coe_iff.mpr hr0.le).trans (EReal.coe_ennreal_nonneg _)

/-- Adding a real constant distributes over `iSup` in `EReal`. -/
theorem ereal_coe_add_iSup {ι : Type*} (c : ℝ) (f : ι → EReal) :
    (c : EReal) + ⨆ i, f i = ⨆ i, ((c : EReal) + f i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ add_le_add_right (le_iSup f i) _)
  cases h : (⨆ i, ((c : EReal) + f i)) with
  | top => exact le_top
  | bot =>
    have hall : ∀ i, f i = ⊥ := fun i ↦ by
      have hi : (c : EReal) + f i ≤ ⊥ := h ▸ le_iSup (fun j ↦ (c : EReal) + f j) i
      cases hfi : f i with
      | bot => rfl
      | top =>
        rw [hfi, EReal.add_top_of_ne_bot (EReal.coe_ne_bot c)] at hi
        exact absurd hi (by simp)
      | coe r => rw [hfi, ← EReal.coe_add] at hi; exact absurd hi (by simp)
    simp [hall]
  | coe r =>
    have hle : ⨆ i, f i ≤ ((r - c : ℝ) : EReal) := by
      refine iSup_le fun i ↦ ?_
      have hi : (c : EReal) + f i ≤ (r : EReal) := h ▸ le_iSup (fun j ↦ (c : EReal) + f j) i
      cases hfi : f i with
      | bot => exact bot_le
      | top =>
        rw [hfi, EReal.add_top_of_ne_bot (EReal.coe_ne_bot c)] at hi
        exact absurd hi (by simp)
      | coe x =>
        rw [hfi, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
        exact EReal.coe_le_coe_iff.mpr (by linarith)
    calc (c : EReal) + ⨆ i, f i
        ≤ (c : EReal) + ((r - c : ℝ) : EReal) := add_le_add_right hle _
      _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; ring

/-- Adding a real constant distributes over `iInf` in `EReal`. -/
theorem ereal_coe_add_iInf {ι : Sort*} (c : ℝ) (f : ι → EReal) :
    (c : EReal) + ⨅ i, f i = ⨅ i, ((c : EReal) + f i) := by
  refine le_antisymm (le_iInf fun i ↦ add_le_add_right (iInf_le f i) _) ?_
  cases h : (⨅ i, ((c : EReal) + f i)) with
  | bot => exact bot_le
  | top =>
    have hall : ∀ i, f i = ⊤ := fun i ↦ by
      have hi : ⊤ ≤ (c : EReal) + f i := h ▸ iInf_le (fun j ↦ (c : EReal) + f j) i
      cases hfi : f i with
      | top => rfl
      | bot => rw [hfi, EReal.add_bot] at hi; exact absurd hi (by simp)
      | coe r => rw [hfi, ← EReal.coe_add] at hi; exact absurd hi (by simp)
    simp [hall, EReal.add_top_of_ne_bot (EReal.coe_ne_bot c)]
  | coe r =>
    have hge : ((r - c : ℝ) : EReal) ≤ ⨅ i, f i := by
      refine le_iInf fun i ↦ ?_
      have hi : (r : EReal) ≤ (c : EReal) + f i := h ▸ iInf_le (fun j ↦ (c : EReal) + f j) i
      cases hfi : f i with
      | top => exact le_top
      | bot => rw [hfi, EReal.add_bot] at hi; exact absurd hi (by simp)
      | coe x =>
        rw [hfi, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
        exact EReal.coe_le_coe_iff.mpr (by linarith)
    calc (r : EReal)
        = (c : EReal) + ((r - c : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
      _ ≤ (c : EReal) + ⨅ i, f i := add_le_add_right hge _

/-- Lower semicontinuity of a finite sum of real-valued lower semicontinuous functions. -/
theorem lowerSemicontinuous_finset_sum {Ω ι : Type*} [TopologicalSpace Ω] (s : Finset ι)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using lowerSemicontinuous_const (α := Ω) (β := ℝ) (z := (0 : ℝ))
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ereal_coe_ennreal_iInf_prop {p : Prop} (a : p → ℝ≥0∞) :
    ((⨅ h : p, a h : ℝ≥0∞) : EReal) = ⨅ h : p, (a h : EReal) := by
  by_cases hp : p <;> simp [hp]

private lemma ereal_sub_nonneg_le {a b : EReal} (hb : 0 ≤ b) : a - b ≤ a := by
  cases a with
  | bot => exact bot_le
  | top =>
    cases b with
    | bot => exact absurd hb (by simp)
    | top => simp
    | coe r => exact le_top
  | coe x =>
    cases b with
    | bot => exact absurd hb (by simp)
    | top => simp
    | coe y =>
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hy : 0 ≤ y := EReal.coe_le_coe_iff.mp hb
      linarith

/-! ### Extended-real integral for lower-bounded functions -/

section ERealIntegral

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended-real integral of a real-valued function against a measure, defined via positive and
negative parts as `(∫⁻ x, ENNReal.ofReal (f x) ∂μ : EReal) - (∫⁻ x, ENNReal.ofReal (-f x) ∂μ)`.
For a lower-bounded function on a finite measure space, the negative part has finite integral, so
no `⊤ - ⊤` cancellation occurs. -/
def erealIntegral (μ : Measure Ω) (f : Ω → ℝ) : EReal :=
  ((∫⁻ x, ENNReal.ofReal (f x) ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ x, ENNReal.ofReal (-f x) ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `erealIntegral`. -/
theorem erealIntegral_def (μ : Measure Ω) (f : Ω → ℝ) :
    erealIntegral μ f =
      ((∫⁻ x, ENNReal.ofReal (f x) ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, ENNReal.ofReal (-f x) ∂μ : ℝ≥0∞) : EReal) :=
  (rfl)

/-- If `f` is bounded below by `c` on `Ω`, then the negative-part `lintegral` is finite for any
finite measure `μ`. -/
theorem lintegral_ofReal_neg_lt_top {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {c : ℝ}
    (hc : ∀ x, c ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (-f x) ∂μ < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (neg_le_neg (hc x))) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)

/-- For a probability measure `μ` and lower-bounded measurable `f` with `∀ x, c ≤ f x`,
`erealIntegral μ f = (c : EReal) + (∫⁻ x, ENNReal.ofReal (f x - c) ∂μ : EReal)`. -/
theorem erealIntegral_eq_add_lintegral_sub {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, c ≤ f x) :
    erealIntegral μ f =
      (c : EReal) + ((∫⁻ x, ENNReal.ofReal (f x - c) ∂μ : ℝ≥0∞) : EReal) := by
  have hneg_lt : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ < ⊤ := lintegral_ofReal_neg_lt_top hc
  have hmeas_neg : Measurable fun x ↦ ENNReal.ofReal (-f x) :=
    ENNReal.measurable_ofReal.comp hf.neg
  have hmeas_sub : Measurable fun x ↦ ENNReal.ofReal (f x - c) :=
    ENNReal.measurable_ofReal.comp (hf.sub measurable_const)
  by_cases hc0 : 0 ≤ c
  · have hpos_eq :
        ∫⁻ x, ENNReal.ofReal (f x) ∂μ =
          ENNReal.ofReal c + ∫⁻ x, ENNReal.ofReal (f x - c) ∂μ := by
      have hpt : ∀ x, ENNReal.ofReal (f x) = ENNReal.ofReal c + ENNReal.ofReal (f x - c) := by
        intro x
        rw [← ENNReal.ofReal_add hc0 (sub_nonneg.mpr (hc x)), add_sub_cancel]
      simp_rw [hpt]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have hneg_zero : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ = 0 := by
      refine (lintegral_eq_zero_iff hmeas_neg).mpr (Filter.Eventually.of_forall fun x ↦ ?_)
      exact ENNReal.ofReal_eq_zero.mpr (by linarith [hc x])
    rw [erealIntegral_def, hpos_eq, hneg_zero, EReal.coe_ennreal_zero, sub_zero,
      EReal.coe_ennreal_add, ereal_coe_ennreal_ofReal_of_nonneg hc0]
  · push Not at hc0
    have hneg_c_nonneg : 0 ≤ -c := neg_nonneg.mpr hc0.le
    have hpt :
        ∀ x, ENNReal.ofReal (f x - c) + ENNReal.ofReal (-f x) =
          ENNReal.ofReal (f x) + ENNReal.ofReal (-c) := by
      intro x
      by_cases hfx : 0 ≤ f x
      · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hfx), add_zero,
          ← ENNReal.ofReal_add hfx hneg_c_nonneg, sub_eq_add_neg]
      · push Not at hfx
        rw [ENNReal.ofReal_eq_zero.mpr hfx.le, zero_add,
          ← ENNReal.ofReal_add (sub_nonneg.mpr (hc x)) (neg_nonneg.mpr hfx.le)]
        ring_nf
    have hlint :
        (∫⁻ x, ENNReal.ofReal (f x - c) ∂μ) + (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) =
          (∫⁻ x, ENNReal.ofReal (f x) ∂μ) + ENNReal.ofReal (-c) := by
      have hrhs :
          (∫⁻ x, ENNReal.ofReal (f x) ∂μ) + ENNReal.ofReal (-c) =
            ∫⁻ x, (ENNReal.ofReal (f x) + ENNReal.ofReal (-c)) ∂μ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rw [← lintegral_add_left hmeas_sub, hrhs]
      exact lintegral_congr hpt
    set P := ∫⁻ x, ENNReal.ofReal (f x) ∂μ
    set N := ∫⁻ x, ENNReal.ofReal (-f x) ∂μ
    set S := ∫⁻ x, ENNReal.ofReal (f x - c) ∂μ
    have hN_ne : (N : EReal) ≠ ⊤ := fun h ↦ hneg_lt.ne (EReal.coe_ennreal_eq_top_iff.mp h)
    have hN_bot : (N : EReal) ≠ ⊥ := EReal.coe_ennreal_ne_bot N
    have hc_eq : (ENNReal.ofReal (-c) : EReal) = ((-c : ℝ) : EReal) :=
      ereal_coe_ennreal_ofReal_of_nonneg hneg_c_nonneg
    have hER : (S : EReal) + (N : EReal) = (P : EReal) + ((-c : ℝ) : EReal) := by
      rw [← EReal.coe_ennreal_add, hlint, EReal.coe_ennreal_add, hc_eq]
    rw [erealIntegral_def]
    change (P : EReal) - (N : EReal) = (c : EReal) + (S : EReal)
    cases hP : P with
    | top =>
      have hS_top : S = ⊤ := by
        by_contra hS
        have hS_ne : (S : EReal) ≠ ⊤ := fun h ↦ hS (EReal.coe_ennreal_eq_top_iff.mp h)
        have h1 : (S : EReal) + (N : EReal) ≠ ⊤ := EReal.add_ne_top hS_ne hN_ne
        rw [hP, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hER
        exact h1 hER
      obtain ⟨n, hn⟩ : ∃ n : ℝ, (N : EReal) = n :=
        ⟨(N : EReal).toReal, (EReal.coe_toReal hN_ne hN_bot).symm⟩
      rw [hS_top, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), hn]
      simp [sub_eq_add_neg]
    | coe p =>
      have hS_ne : (S : EReal) ≠ ⊤ := by
        intro hS
        rw [hS, EReal.top_add_of_ne_bot hN_bot] at hER
        have hP_ne : (P : EReal) ≠ ⊤ := by simp [hP]
        exact EReal.add_ne_top hP_ne (EReal.coe_ne_top _) hER.symm
      obtain ⟨s, hs⟩ : ∃ s : ℝ, (S : EReal) = s :=
        ⟨(S : EReal).toReal, (EReal.coe_toReal hS_ne (EReal.coe_ennreal_ne_bot S)).symm⟩
      obtain ⟨n, hn⟩ : ∃ n : ℝ, (N : EReal) = n :=
        ⟨(N : EReal).toReal, (EReal.coe_toReal hN_ne hN_bot).symm⟩
      have hP_coe : (P : EReal) = ((p : ℝ) : EReal) := by rw [hP]; rfl
      rw [hs, hn, hP_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hER
      change ((p : ℝ) : EReal) - (N : EReal) = (c : EReal) + (S : EReal)
      rw [hs, hn, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      linarith

/-- For a probability measure `μ` and lower-bounded measurable `f`, `erealIntegral μ f ≥ c`. -/
theorem coe_le_erealIntegral {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ x, c ≤ f x) :
    (c : EReal) ≤ erealIntegral μ f := by
  rw [erealIntegral_eq_add_lintegral_sub hf hc]
  exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)

/-- For a probability measure `μ` and lower-bounded measurable `f`, `erealIntegral μ f ≠ ⊥`. -/
theorem erealIntegral_ne_bot {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ x, c ≤ f x) :
    erealIntegral μ f ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (coe_le_erealIntegral hf hc)

/-- `erealIntegral` against a Dirac measure evaluates the function. -/
@[simp]
theorem erealIntegral_dirac [MeasurableSingletonClass Ω] (x : Ω) (f : Ω → ℝ) :
    erealIntegral (Measure.dirac x) f = (f x : EReal) := by
  rw [erealIntegral_def, lintegral_dirac, lintegral_dirac]
  by_cases h : 0 ≤ f x
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h), EReal.coe_ennreal_zero, sub_zero,
      ereal_coe_ennreal_ofReal_of_nonneg h]
  · push Not at h
    rw [ENNReal.ofReal_eq_zero.mpr h.le, EReal.coe_ennreal_zero, zero_sub,
      ereal_coe_ennreal_ofReal_of_nonneg (neg_nonneg.mpr h.le), ← EReal.coe_neg, neg_neg]

/-- `erealIntegral` of a constant function against a probability measure. -/
@[simp]
theorem erealIntegral_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) :
    erealIntegral μ (fun _ ↦ c) = (c : EReal) := by
  rw [erealIntegral_eq_add_lintegral_sub measurable_const (fun _ ↦ le_refl c)]
  simp

/-- `erealIntegral` agrees with the Bochner integral for integrable functions. -/
theorem erealIntegral_eq_integral {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) :
    erealIntegral μ f = ((∫ x, f x ∂μ : ℝ) : EReal) := by
  rw [erealIntegral_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  have hpos_ne : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ⊤ :=
    (hf.hasFiniteIntegral.trans_le' (lintegral_mono fun x ↦ by
      simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal (le_abs_self _)])).ne
  have hneg_ne : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ ≠ ⊤ :=
    (hf.hasFiniteIntegral.trans_le' (lintegral_mono fun x ↦ by
      simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal (neg_le_abs _)])).ne
  rw [EReal.coe_sub]
  congr 1
  · rw [← EReal.coe_ennreal_toReal hpos_ne]
  · rw [← EReal.coe_ennreal_toReal hneg_ne]

/-- `erealIntegral` is monotone for lower-bounded measurable functions. -/
theorem erealIntegral_mono {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfg : ∀ x, f x ≤ g x)
    {c : ℝ} (hc : ∀ x, c ≤ f x) :
    erealIntegral μ f ≤ erealIntegral μ g := by
  rw [erealIntegral_eq_add_lintegral_sub hf hc,
    erealIntegral_eq_add_lintegral_sub hg (fun x ↦ (hc x).trans (hfg x))]
  refine add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_) _
  exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_right (hfg x) c)

/-- `erealIntegral` is additive for lower-bounded measurable functions. -/
theorem erealIntegral_add {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) {cf cg : ℝ}
    (hcf : ∀ x, cf ≤ f x) (hcg : ∀ x, cg ≤ g x) :
    erealIntegral μ (fun x ↦ f x + g x) = erealIntegral μ f + erealIntegral μ g := by
  rw [erealIntegral_eq_add_lintegral_sub hf hcf, erealIntegral_eq_add_lintegral_sub hg hcg,
    erealIntegral_eq_add_lintegral_sub (f := fun x ↦ f x + g x) (hf.add hg)
      (fun x ↦ add_le_add (hcf x) (hcg x))]
  have hpt : ∀ x, ENNReal.ofReal (f x + g x - (cf + cg)) =
      ENNReal.ofReal (f x - cf) + ENNReal.ofReal (g x - cg) := by
    intro x
    rw [show f x + g x - (cf + cg) = (f x - cf) + (g x - cg) by ring,
      ENNReal.ofReal_add (sub_nonneg.mpr (hcf x)) (sub_nonneg.mpr (hcg x))]
  have hmeas_f : Measurable (fun x ↦ ENNReal.ofReal (f x - cf)) :=
    ENNReal.measurable_ofReal.comp (hf.sub measurable_const)
  have hlint : ∫⁻ x, ENNReal.ofReal (f x + g x - (cf + cg)) ∂μ =
      (∫⁻ x, ENNReal.ofReal (f x - cf) ∂μ) + ∫⁻ x, ENNReal.ofReal (g x - cg) ∂μ := by
    rw [lintegral_congr hpt]
    exact lintegral_add_left hmeas_f _
  rw [hlint, EReal.coe_ennreal_add, EReal.coe_add]
  ac_rfl

/-- `erealIntegral` of a finite sum of lower-bounded measurable functions. -/
theorem erealIntegral_finset_sum {ι : Type*} (s : Finset ι) {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : ι → Ω → ℝ)
    (hmeas : ∀ i ∈ s, Measurable (f i)) (hbdd : ∀ i ∈ s, ∃ c : ℝ, ∀ x, c ≤ f i x) :
    erealIntegral μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, erealIntegral μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa := hmeas a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Measurable (f i) := fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
    have hba := hbdd a (Finset.mem_insert_self a t)
    have hbt : ∀ i ∈ t, ∃ c : ℝ, ∀ x, c ≤ f i x := fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi)
    choose ca hca using hba
    choose ct hct using fun i : t ↦ hbt i.1 i.2
    have hsum_meas : Measurable (fun x ↦ ∑ i ∈ t, f i x) := Finset.measurable_sum t hft
    have hsum_bdd : ∀ x, (∑ i ∈ t.attach, ct i) ≤ ∑ i ∈ t, f i x := by
      intro x
      rw [← Finset.sum_attach t (fun i ↦ f i x)]
      exact Finset.sum_le_sum fun i _ ↦ hct i x
    simp_rw [Finset.sum_insert ha]
    rw [erealIntegral_add hfa hsum_meas hca hsum_bdd, ih hft hbt]

/-- Change of variables for `erealIntegral` under measure pushforward. -/
theorem erealIntegral_map {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω} {T : Ω → Ω'}
    (hT : Measurable T) {f : Ω' → ℝ} (hf : Measurable f) :
    erealIntegral (μ.map T) f = erealIntegral μ (f ∘ T) := by
  rw [erealIntegral_def, erealIntegral_def]
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂(μ.map T) = ∫⁻ x, ENNReal.ofReal (f (T x)) ∂μ :=
    lintegral_map (ENNReal.measurable_ofReal.comp hf) hT
  have h2 : ∫⁻ x, ENNReal.ofReal (-f x) ∂(μ.map T) = ∫⁻ x, ENNReal.ofReal (-f (T x)) ∂μ :=
    lintegral_map (ENNReal.measurable_ofReal.comp hf.neg) hT
  rw [h1, h2]
  rfl

/-- `erealIntegral` of a continuous function on a compact space equals the Bochner integral. -/
theorem erealIntegral_continuous [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : C(Ω, ℝ)) :
    erealIntegral μ f = ((∫ x, f x ∂μ : ℝ) : EReal) :=
  erealIntegral_eq_integral
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

omit [MeasurableSpace Ω] in
/-- Lower semicontinuous functions on a compact nonempty topological space attain their minimum
and are therefore bounded below. -/
theorem exists_isMinOn_of_lsc [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    {f : Ω → ℝ} (hf : LowerSemicontinuous f) :
    ∃ x₀ : Ω, ∀ x : Ω, f x₀ ≤ f x := by
  obtain ⟨x₀, _, hx₀⟩ :=
    LowerSemicontinuousOn.exists_isMinOn Set.univ_nonempty isCompact_univ
      (hf.lowerSemicontinuousOn Set.univ)
  exact ⟨x₀, fun x ↦ hx₀ (mem_univ x)⟩

omit [MeasurableSpace Ω] in
/-- Any lower semicontinuous function on a compact space is bounded below. -/
theorem bddBelow_of_lsc [TopologicalSpace Ω] [CompactSpace Ω]
    {f : Ω → ℝ} (hf : LowerSemicontinuous f) :
    ∃ c : ℝ, ∀ x : Ω, c ≤ f x := by
  by_cases hne : Nonempty Ω
  · obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lsc hf
    exact ⟨f x₀, hx₀⟩
  · exact ⟨0, fun x ↦ (hne ⟨x⟩).elim⟩

/-- Any lower semicontinuous function on a compact metric space is Borel measurable. -/
theorem measurable_of_lsc [TopologicalSpace Ω] [BorelSpace Ω]
    {f : Ω → ℝ} (hf : LowerSemicontinuous f) :
    Measurable f :=
  hf.measurable

/-- Monotone continuous approximation: for a lower semicontinuous `f : Ω → ℝ` on a compact metric
space and any Borel probability measure `μ`, `erealIntegral μ f` is the supremum of
`∫ φ dμ` over continuous functions `φ ≤ f`. -/
theorem erealIntegral_eq_iSup_continuous_le [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
    (μ : ProbabilityMeasure Ω) {f : Ω → ℝ} (hf : LowerSemicontinuous f) :
    erealIntegral μ.toMeasure f =
      ⨆ (φ : C(Ω, ℝ)) (_ : ∀ x, φ x ≤ f x), ((∫ x, φ x ∂μ.toMeasure : ℝ) : EReal) := by
  obtain ⟨c, hc⟩ := bddBelow_of_lsc hf
  refine le_antisymm ?_ ?_
  · rw [erealIntegral_eq_add_lintegral_sub (measurable_of_lsc hf) hc]
    have hsub_lsc : LowerSemicontinuous (fun x ↦ f x - c) := by
      simpa [sub_eq_add_neg] using hf.add (lowerSemicontinuous_const (z := -c))
    have hg_lsc : LowerSemicontinuous (fun x ↦ ENNReal.ofReal (f x - c)) := by
      intro x y hy
      by_cases hy0 : y = 0
      · subst hy0
        have hpos : 0 < f x - c := by
          have : (0 : ℝ≥0∞) < ENNReal.ofReal (f x - c) := hy
          rwa [ENNReal.ofReal_pos] at this
        filter_upwards [hsub_lsc x 0 hpos] with z hz
        exact ENNReal.ofReal_pos.mpr hz
      · have hy_lt : y < ⊤ := lt_of_lt_of_le hy le_top
        have hlt_real : y.toReal < f x - c := by
          have h1 : ENNReal.ofReal y.toReal < ENNReal.ofReal (f x - c) := by
            rwa [ENNReal.ofReal_toReal hy_lt.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (by
            by_contra hle
            push Not at hle
            rw [ENNReal.ofReal_eq_zero.mpr hle] at h1
            exact not_lt_zero h1)).mp h1
        filter_upwards [hsub_lsc x y.toReal hlt_real] with z hz
        rw [← ENNReal.ofReal_toReal hy_lt.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hz)).mpr hz
    rw [TauCeti.lintegral_eq_iSup_lintegral_lscApprox hg_lsc μ.toMeasure,
      ereal_coe_ennreal_iSup, ereal_coe_add_iSup]
    refine iSup_le fun n ↦ ?_
    let aₙ := TauCeti.lscApprox (fun y ↦ ENNReal.ofReal (f y - c)) n
    let gₙ : C(Ω, ℝ) :=
      ⟨fun x ↦ c + (aₙ x : ℝ), continuous_const.add (NNReal.continuous_coe.comp aₙ.continuous)⟩
    have hgₙ_le : ∀ x, gₙ x ≤ f x := by
      intro x
      have hle : (aₙ x : ℝ≥0∞) ≤ ENNReal.ofReal (f x - c) := by
        rw [TauCeti.coe_lscApprox_apply]
        exact TauCeti.ofReal_lscApproxAux_le _ n x
      have hreal : (aₙ x : ℝ) ≤ f x - c := by
        have h1 : ENNReal.ofReal (aₙ x : ℝ) ≤ ENNReal.ofReal (f x - c) := by
          simpa [ENNReal.ofReal_coe_nnreal] using hle
        exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (hc x))).mp h1
      dsimp only [gₙ, ContinuousMap.coe_mk]
      linarith
    refine le_trans ?_ (le_iSup₂ (f := fun (φ : C(Ω, ℝ)) (_ : ∀ x, φ x ≤ f x) ↦
      ((∫ x, φ x ∂μ.toMeasure : ℝ) : EReal)) gₙ hgₙ_le)
    have hint_nn : Integrable (fun x ↦ (aₙ x : ℝ)) μ.toMeasure :=
      (NNReal.continuous_coe.comp aₙ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_eq : ∫ x, gₙ x ∂μ.toMeasure = c + ∫ x, (aₙ x : ℝ) ∂μ.toMeasure := by
      dsimp only [gₙ, ContinuousMap.coe_mk]
      rw [integral_add (integrable_const c) hint_nn, integral_const]
      simp
    rw [hint_eq, EReal.coe_add]
    refine add_le_add_right ?_ _
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)
      hint_nn.aestronglyMeasurable]
    have hlt : ∫⁻ x, (aₙ x : ℝ≥0∞) ∂μ.toMeasure ≠ ⊤ := by
      obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image aₙ.continuous.continuousOn
      have htop : ∫⁻ _ : Ω, (M : ℝ≥0∞) ∂μ.toMeasure < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
      refine (lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) htop).ne
      exact ENNReal.coe_le_coe.mpr (hM ⟨x, mem_univ _, rfl⟩)
    have hofReal : (∫⁻ x, ENNReal.ofReal (aₙ x : ℝ) ∂μ.toMeasure) =
        ∫⁻ x, (aₙ x : ℝ≥0∞) ∂μ.toMeasure :=
      lintegral_congr fun x ↦ ENNReal.ofReal_coe_nnreal
    rw [hofReal, ← EReal.coe_ennreal_toReal hlt]
  · refine iSup₂_le fun φ hφ ↦ ?_
    rw [← erealIntegral_continuous μ.toMeasure φ]
    obtain ⟨cφ, hcφ⟩ := bddBelow_of_lsc φ.continuous.lowerSemicontinuous
    exact erealIntegral_mono φ.continuous.measurable (measurable_of_lsc hf) hφ hcφ

end ERealIntegral

/-! ### Directed coupling graphs and trees -/

section GraphDefs

variable {V : Type*}

/-- Underlying undirected `SimpleGraph` of a finite directed edge set `E : Finset (V × V)`. -/
def underlyingSimpleGraph (E : Finset (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `underlyingSimpleGraph`. -/
@[simp]
theorem underlyingSimpleGraph_adj {E : Finset (V × V)} {u v : V} :
    (underlyingSimpleGraph E).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E) :=
  Iff.rfl

/-- A directed graph `(V, E)` is a *directed tree* if `E` has no self-loops, no opposite-direction
duplicate edges, and its underlying undirected graph is a `SimpleGraph.IsTree`. -/
def IsDirectedTree (E : Finset (V × V)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2) ∧
    (∀ u v, (u, v) ∈ E → (v, u) ∉ E) ∧
    (underlyingSimpleGraph E).IsTree

/-- Unfolding characterization of `IsDirectedTree`. -/
@[simp]
theorem isDirectedTree_iff {E : Finset (V × V)} :
    IsDirectedTree E ↔
      (∀ e ∈ E, e.1 ≠ e.2) ∧
      (∀ u v, (u, v) ∈ E → (v, u) ∉ E) ∧
      (underlyingSimpleGraph E).IsTree :=
  Iff.rfl

end GraphDefs

/-! ### Primal, global, and local marginal polytope definitions -/

section PrimalDefs

variable {V Ω : Type*} [Fintype V]

/-- Objective function `F(x) = ∑ u, f_u(x_u) + ∑_{(u,v) ∈ E} f_{(u,v)}(x_u, x_v)` of the pairwise
Markov random field optimization problem `(P)` (`content.tex` eq. `(P)`). -/
def mrfEnergy (E : Finset (V × V)) (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) (x : V → Ω) : ℝ :=
  ∑ u : V, fV u (x u) + ∑ e ∈ E, fE e (x e.1, x e.2)

/-- Definitional unfolding of `mrfEnergy`. -/
theorem mrfEnergy_def (E : Finset (V × V)) (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ)
    (x : V → Ω) :
    mrfEnergy E fV fE x = ∑ u : V, fV u (x u) + ∑ e ∈ E, fE e (x e.1, x e.2) :=
  (rfl)

/-- Optimal value `(P)` of the unlifted pairwise MRF optimization problem in `EReal`. -/
def mrfPrimalVal (E : Finset (V × V)) (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) : EReal :=
  ⨅ x : V → Ω, (mrfEnergy E fV fE x : EReal)

/-- Definitional unfolding of `mrfPrimalVal`. -/
theorem mrfPrimalVal_def (E : Finset (V × V)) (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) :
    mrfPrimalVal E fV fE = ⨅ x : V → Ω, (mrfEnergy E fV fE x : EReal) :=
  (rfl)

/-- Optimal value of the global marginal polytope relaxation (`content.tex` eq. (1)). -/
def globalMarginalVal [MeasurableSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (fE : V × V → Ω × Ω → ℝ) : EReal :=
  ⨅ μ : ProbabilityMeasure (V → Ω), erealIntegral μ.toMeasure (mrfEnergy E fV fE)

/-- Definitional unfolding of `globalMarginalVal`. -/
theorem globalMarginalVal_def [MeasurableSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (fE : V × V → Ω × Ω → ℝ) :
    globalMarginalVal E fV fE =
      ⨅ μ : ProbabilityMeasure (V → Ω), erealIntegral μ.toMeasure (mrfEnergy E fV fE) :=
  (rfl)

/-- Optimal transport cost `OT_c(μ, ν) = inf_{π ∈ Π(μ, ν)} ⟨π, c⟩` (`content.tex` eq. (3)) for a
real-valued cost `c : Ω × Ω → ℝ`, evaluated via `erealIntegral`. -/
def otCost [MeasurableSpace Ω] (c : Ω × Ω → ℝ) (μ ν : ProbabilityMeasure Ω) : EReal :=
  ⨅ (π : ProbabilityMeasure (Ω × Ω))
    (_ : TauCeti.IsCoupling π.toMeasure μ.toMeasure ν.toMeasure),
    erealIntegral π.toMeasure c

/-- Definitional unfolding of `otCost`. -/
theorem otCost_def [MeasurableSpace Ω] (c : Ω × Ω → ℝ) (μ ν : ProbabilityMeasure Ω) :
    otCost c μ ν =
      ⨅ (π : ProbabilityMeasure (Ω × Ω))
        (_ : TauCeti.IsCoupling π.toMeasure μ.toMeasure ν.toMeasure),
        erealIntegral π.toMeasure c :=
  (rfl)

/-- Bridge between `otCost` and `TauCeti.transportCost` via lower-bound shifting. -/
theorem otCost_eq_add_transportCost [MeasurableSpace Ω] {c : Ω × Ω → ℝ} (hc_meas : Measurable c)
    {m : ℝ} (hm : ∀ z, m ≤ c z) (μ ν : ProbabilityMeasure Ω) :
    otCost c μ ν =
      (m : EReal) +
        ((TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z - m))
          μ.toMeasure ν.toMeasure : ℝ≥0∞) : EReal) := by
  rw [otCost_def, TauCeti.transportCost_def, ereal_coe_ennreal_iInf, ereal_coe_add_iInf]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun π ↦ ?_
    rw [ereal_coe_ennreal_iInf_prop,
      ereal_coe_add_iInf (ι := TauCeti.IsCoupling π μ.toMeasure ν.toMeasure)]
    refine le_iInf fun hπ ↦ ?_
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    let π' : ProbabilityMeasure (Ω × Ω) := ⟨π, this⟩
    refine (iInf₂_le π' hπ).trans ?_
    rw [erealIntegral_eq_add_lintegral_sub hc_meas hm]
    rfl
  · refine le_iInf₂ fun π hπ ↦ ?_
    refine le_trans (iInf_le _ π.toMeasure) ?_
    rw [ereal_coe_ennreal_iInf_prop,
      ereal_coe_add_iInf (ι := TauCeti.IsCoupling π.toMeasure μ.toMeasure ν.toMeasure)]
    refine (iInf_le _ hπ).trans ?_
    rw [erealIntegral_eq_add_lintegral_sub hc_meas hm]

/-- Optimal transport cost between two Dirac measures equals the pointwise cost. -/
@[simp]
theorem otCost_dirac [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {c : Ω × Ω → ℝ} (x y : Ω) :
    otCost c ⟨Measure.dirac x, inferInstance⟩ ⟨Measure.dirac y, inferInstance⟩ =
      (c (x, y) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine (iInf₂_le ⟨Measure.dirac (x, y), inferInstance⟩
      (TauCeti.isCoupling_dirac_dirac x y)).trans ?_
    simp
  · refine le_iInf₂ fun π hπ ↦ ?_
    have hdir : π.toMeasure = Measure.dirac (x, y) := hπ.eq_dirac
    rw [hdir, erealIntegral_dirac]

/-- Local marginal polytope objective `ℱ(μ) = ∑ u, ⟨μ_u, f_u⟩ + ∑_{(u,v) ∈ E} OT_{f_e}(μ_u, μ_v)`
(`content.tex` eq. `(R-P)`). -/
def localMarginalEnergy [MeasurableSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (fE : V × V → Ω × Ω → ℝ) (μ : V → ProbabilityMeasure Ω) : EReal :=
  ∑ u : V, erealIntegral (μ u).toMeasure (fV u) +
    ∑ e ∈ E, otCost (fE e) (μ e.1) (μ e.2)

/-- Definitional unfolding of `localMarginalEnergy`. -/
theorem localMarginalEnergy_def [MeasurableSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (fE : V × V → Ω × Ω → ℝ) (μ : V → ProbabilityMeasure Ω) :
    localMarginalEnergy E fV fE μ =
      ∑ u : V, erealIntegral (μ u).toMeasure (fV u) +
        ∑ e ∈ E, otCost (fE e) (μ e.1) (μ e.2) :=
  (rfl)

/-- Optimal value `(R-P)` of the local marginal polytope relaxation (`content.tex` eq. `(R-P)`). -/
def localMarginalVal [MeasurableSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (fE : V × V → Ω × Ω → ℝ) : EReal :=
  ⨅ μ : V → ProbabilityMeasure Ω, localMarginalEnergy E fV fE μ

/-- Definitional unfolding of `localMarginalVal`. -/
theorem localMarginalVal_def [MeasurableSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (fE : V × V → Ω × Ω → ℝ) :
    localMarginalVal E fV fE = ⨅ μ : V → ProbabilityMeasure Ω, localMarginalEnergy E fV fE μ :=
  (rfl)

end PrimalDefs

/-! ### Dual problems `(R-D)` and `(mR-D)` and polynomial discretizations -/

section DualDefs

/-- Dual feasibility set `𝒦_c = {(φ, ψ) ∈ C(Ω)² : φ(x) + ψ(y) ≤ c(x, y)}` (`content.tex` §2.2). -/
def dualConstraintSet {Ω : Type*} [TopologicalSpace Ω] (c : Ω × Ω → ℝ) :
    Set (C(Ω, ℝ) × C(Ω, ℝ)) :=
  {p | ∀ x y : Ω, p.1 x + p.2 y ≤ c (x, y)}

/-- Membership characterization of `dualConstraintSet`. -/
@[simp]
theorem mem_dualConstraintSet {Ω : Type*} [TopologicalSpace Ω] {c : Ω × Ω → ℝ}
    {p : C(Ω, ℝ) × C(Ω, ℝ)} :
    p ∈ dualConstraintSet c ↔ ∀ x y : Ω, p.1 x + p.2 y ≤ c (x, y) :=
  Iff.rfl

/-- Linear coupling operator `A : (C(Ω)^E)² → C(Ω)^V` (`content.tex` eq. (8)):
`A_u(φ, ψ) = -∑_{v : (u,v) ∈ E} φ_{(u,v)} - ∑_{v : (v,u) ∈ E} ψ_{(v,u)}`. -/
def dualLinearOp {V Ω : Type*} [DecidableEq V] [TopologicalSpace Ω] (E : Finset (V × V))
    (φ ψ : V × V → C(Ω, ℝ)) (u : V) : C(Ω, ℝ) :=
  -(∑ e ∈ E.filter (fun e ↦ e.1 = u), φ e) - ∑ e ∈ E.filter (fun e ↦ e.2 = u), ψ e

/-- Pointwise evaluation of `dualLinearOp`. -/
@[simp]
theorem dualLinearOp_apply {V Ω : Type*} [DecidableEq V] [TopologicalSpace Ω] (E : Finset (V × V))
    (φ ψ : V × V → C(Ω, ℝ)) (u : V) (x : Ω) :
    dualLinearOp E φ ψ u x =
      -(∑ e ∈ E.filter (fun e ↦ e.1 = u), φ e x) -
        ∑ e ∈ E.filter (fun e ↦ e.2 = u), ψ e x := by
  simp [dualLinearOp]

/-- Support function `σ_{𝒫(Ω)}(g) = sup_{μ ∈ 𝒫(Ω)} ⟨μ, g⟩`. -/
def probSupportFun {Ω : Type*} [MeasurableSpace Ω] (g : Ω → ℝ) : EReal :=
  ⨆ μ : ProbabilityMeasure Ω, erealIntegral μ.toMeasure g

/-- Definitional unfolding of `probSupportFun`. -/
theorem probSupportFun_def {Ω : Type*} [MeasurableSpace Ω] (g : Ω → ℝ) :
    probSupportFun g = ⨆ μ : ProbabilityMeasure Ω, erealIntegral μ.toMeasure g :=
  (rfl)

/-- For compact nonempty `Ω`, continuous `α`, and lower semicontinuous `f`,
`σ_{𝒫(Ω)}(α - f) = sup_{x ∈ Ω} (α(x) - f(x))`. -/
theorem probSupportFun_sub_eq_iSup {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω] (α : C(Ω, ℝ)) {f : Ω → ℝ}
    (hf : LowerSemicontinuous f) :
    probSupportFun (fun x ↦ α x - f x) = ⨆ x : Ω, ((α x - f x : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun μ ↦ ?_
    have hdiff_lsc : LowerSemicontinuous (fun x ↦ f x - α x) := by
      simpa [sub_eq_add_neg] using hf.add α.continuous.neg.lowerSemicontinuous
    obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lsc hdiff_lsc
    have hupper : ∀ x, α x - f x ≤ α x₀ - f x₀ := fun x ↦ by linarith [hx₀ x]
    have hneg_ge : ∀ x, -(α x₀ - f x₀) ≤ -(α x - f x) := fun x ↦ neg_le_neg (hupper x)
    have hle : erealIntegral μ.toMeasure (fun x ↦ α x - f x) ≤ ((α x₀ - f x₀ : ℝ) : EReal) := by
      rw [erealIntegral_def]
      have hpos_le :
          ∫⁻ x, ENNReal.ofReal (α x - f x) ∂μ.toMeasure ≤
            ENNReal.ofReal (α x₀ - f x₀) := by
        calc ∫⁻ x, ENNReal.ofReal (α x - f x) ∂μ.toMeasure
            ≤ ∫⁻ _, ENNReal.ofReal (α x₀ - f x₀) ∂μ.toMeasure :=
              lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hupper x)
          _ = ENNReal.ofReal (α x₀ - f x₀) := by simp
      by_cases h0 : 0 ≤ α x₀ - f x₀
      · calc ((∫⁻ x, ENNReal.ofReal (α x - f x) ∂μ.toMeasure : ℝ≥0∞) : EReal) -
              ((∫⁻ x, ENNReal.ofReal (-(α x - f x)) ∂μ.toMeasure : ℝ≥0∞) : EReal)
            ≤ ((∫⁻ x, ENNReal.ofReal (α x - f x) ∂μ.toMeasure : ℝ≥0∞) : EReal) :=
              ereal_sub_nonneg_le (EReal.coe_ennreal_nonneg _)
          _ ≤ (ENNReal.ofReal (α x₀ - f x₀) : EReal) :=
              EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos_le
          _ = ((α x₀ - f x₀ : ℝ) : EReal) := ereal_coe_ennreal_ofReal_of_nonneg h0
      · push Not at h0
        have hpos_zero : ∫⁻ x, ENNReal.ofReal (α x - f x) ∂μ.toMeasure = 0 :=
          (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
            (α.continuous.measurable.sub (measurable_of_lsc hf)))).mpr
            (Filter.Eventually.of_forall fun x ↦
              ENNReal.ofReal_eq_zero.mpr (by change α x - f x ≤ 0; linarith [hupper x]))
        have hneg_ge_lint :
            ENNReal.ofReal (-(α x₀ - f x₀)) ≤
              ∫⁻ x, ENNReal.ofReal (-(α x - f x)) ∂μ.toMeasure := by
          calc ENNReal.ofReal (-(α x₀ - f x₀))
              = ∫⁻ _, ENNReal.ofReal (-(α x₀ - f x₀)) ∂μ.toMeasure := by simp
            _ ≤ ∫⁻ x, ENNReal.ofReal (-(α x - f x)) ∂μ.toMeasure :=
              lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hneg_ge x)
        rw [hpos_zero, EReal.coe_ennreal_zero, zero_sub]
        have hneg_le : -((∫⁻ x, ENNReal.ofReal (-(α x - f x)) ∂μ.toMeasure : ℝ≥0∞) : EReal) ≤
            -(ENNReal.ofReal (-(α x₀ - f x₀)) : EReal) :=
          EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg_ge_lint)
        rwa [ereal_coe_ennreal_ofReal_of_nonneg (neg_nonneg.mpr h0.le), ← EReal.coe_neg,
          neg_neg] at hneg_le
    exact hle.trans (le_iSup (fun x : Ω ↦ ((α x - f x : ℝ) : EReal)) x₀)
  · refine iSup_le fun x ↦ ?_
    refine le_trans ?_ (le_iSup (fun μ : ProbabilityMeasure Ω ↦
      erealIntegral μ.toMeasure (fun y ↦ α y - f y)) ⟨Measure.dirac x, inferInstance⟩)
    simp

/-- Negative support function `-σ_{𝒫(Ω)}(α - f) = inf_{x ∈ Ω} (f(x) - α(x))` as a real number
for compact nonempty `Ω`, continuous `α`, and lsc `f`. -/
def negSupportReal {Ω : Type*} [TopologicalSpace Ω] (α : C(Ω, ℝ)) (f : Ω → ℝ) : ℝ :=
  ⨅ x : Ω, (f x - α x)

/-- Definitional unfolding of `negSupportReal`. -/
theorem negSupportReal_def {Ω : Type*} [TopologicalSpace Ω] (α : C(Ω, ℝ)) (f : Ω → ℝ) :
    negSupportReal α f = ⨅ x : Ω, (f x - α x) :=
  (rfl)

/-- `-(probSupportFun (α - f)) = (negSupportReal α f : EReal)` for compact nonempty `Ω` and
lsc `f`. -/
theorem neg_probSupportFun_eq_negSupportReal {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω] (α : C(Ω, ℝ)) {f : Ω → ℝ}
    (hf : LowerSemicontinuous f) :
    -(probSupportFun (fun x ↦ α x - f x)) = (negSupportReal α f : EReal) := by
  rw [probSupportFun_sub_eq_iSup α hf, negSupportReal_def]
  have hdiff_lsc : LowerSemicontinuous (fun x ↦ f x - α x) := by
    simpa [sub_eq_add_neg] using hf.add α.continuous.neg.lowerSemicontinuous
  obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lsc hdiff_lsc
  have hinf_eq : (⨅ x : Ω, (f x - α x)) = f x₀ - α x₀ :=
    le_antisymm (ciInf_le ⟨f x₀ - α x₀, forall_mem_range.mpr hx₀⟩ x₀) (le_ciInf hx₀)
  have hsup_eq : (⨆ x : Ω, ((α x - f x : ℝ) : EReal)) = ((α x₀ - f x₀ : ℝ) : EReal) :=
    le_antisymm (iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr (by linarith [hx₀ x]))
      (le_iSup (fun x : Ω ↦ ((α x - f x : ℝ) : EReal)) x₀)
  rw [hinf_eq, hsup_eq, ← EReal.coe_neg]
  congr 1
  ring

/-- General dual objective `-∑_{u ∈ V} σ_{𝒫(Ω)}(A_u(φ, ψ) - f_u)` (`content.tex` eq. `(R-D)`). -/
def dualObjective {V Ω : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Ω]
    [MeasurableSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (φ ψ : V × V → C(Ω, ℝ)) : EReal :=
  ∑ u : V, -(probSupportFun (fun x ↦ dualLinearOp E φ ψ u x - fV u x))

/-- Definitional unfolding of `dualObjective`. -/
theorem dualObjective_def {V Ω : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Ω]
    [MeasurableSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (φ ψ : V × V → C(Ω, ℝ)) :
    dualObjective E fV φ ψ =
      ∑ u : V, -(probSupportFun (fun x ↦ dualLinearOp E φ ψ u x - fV u x)) :=
  (rfl)

/-- General dual optimal value `(R-D)` (`content.tex` eq. `(R-D)`). -/
def localMarginalDualVal {V Ω : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Ω]
    [MeasurableSpace Ω] (E : Finset (V × V))
    (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) : EReal :=
  ⨆ (φ : V × V → C(Ω, ℝ)) (ψ : V × V → C(Ω, ℝ))
    (_ : ∀ e ∈ E, (φ e, ψ e) ∈ dualConstraintSet (fE e)),
    dualObjective E fV φ ψ

/-- Definitional unfolding of `localMarginalDualVal`. -/
theorem localMarginalDualVal_def {V Ω : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Ω]
    [MeasurableSpace Ω] (E : Finset (V × V))
    (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) :
    localMarginalDualVal E fV fE =
      ⨆ (φ : V × V → C(Ω, ℝ)) (ψ : V × V → C(Ω, ℝ))
        (_ : ∀ e ∈ E, (φ e, ψ e) ∈ dualConstraintSet (fE e)),
        dualObjective E fV φ ψ :=
  (rfl)

/-- Unconstrained dual objective (`content.tex` eq. (14)):
`∑_{u ∈ V} inf_x (f_u(x) - A_u(γ, ψ)(x)) + ∑_{e ∈ E} inf_{x,y} (f_e(x, y) - γ_e(x) - ψ_e(y))`. -/
def unconstrainedDualObjective {V Ω : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Ω]
    (E : Finset (V × V)) (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ)
    (γ ψ : V × V → C(Ω, ℝ)) : ℝ :=
  ∑ u : V, (⨅ x : Ω, (fV u x - dualLinearOp E γ ψ u x)) +
    ∑ e ∈ E, (⨅ p : Ω × Ω, (fE e p - γ e p.1 - ψ e p.2))

/-- Definitional unfolding of `unconstrainedDualObjective`. -/
theorem unconstrainedDualObjective_def {V Ω : Type*} [Fintype V] [DecidableEq V]
    [TopologicalSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (fE : V × V → Ω × Ω → ℝ) (γ ψ : V × V → C(Ω, ℝ)) :
    unconstrainedDualObjective E fV fE γ ψ =
      ∑ u : V, (⨅ x : Ω, (fV u x - dualLinearOp E γ ψ u x)) +
        ∑ e ∈ E, (⨅ p : Ω × Ω, (fE e p - γ e p.1 - ψ e p.2)) :=
  (rfl)

/-- Unconstrained general dual value (`content.tex` eq. (14)). -/
def unconstrainedDualVal {V Ω : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Ω]
    (E : Finset (V × V)) (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) : EReal :=
  ⨆ (γ : V × V → C(Ω, ℝ)) (ψ : V × V → C(Ω, ℝ)),
    (unconstrainedDualObjective E fV fE γ ψ : EReal)

/-- Definitional unfolding of `unconstrainedDualVal`. -/
theorem unconstrainedDualVal_def {V Ω : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Ω]
    (E : Finset (V × V)) (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) :
    unconstrainedDualVal E fV fE =
      ⨆ (γ : V × V → C(Ω, ℝ)) (ψ : V × V → C(Ω, ℝ)),
        (unconstrainedDualObjective E fV fE γ ψ : EReal) :=
  (rfl)

/-- Graph divergence operator
`Div_u(φ) = -∑_{v : (u,v) ∈ E} φ_{(u,v)} + ∑_{v : (v,u) ∈ E} φ_{(v,u)}` (`content.tex` eq. (11)),
equal to `dualLinearOp E φ (-φ) u`. -/
def graphDivOp {V Ω : Type*} [DecidableEq V] [TopologicalSpace Ω] (E : Finset (V × V))
    (φ : V × V → C(Ω, ℝ)) (u : V) : C(Ω, ℝ) :=
  -(∑ e ∈ E.filter (fun e ↦ e.1 = u), φ e) + ∑ e ∈ E.filter (fun e ↦ e.2 = u), φ e

/-- Pointwise evaluation of `graphDivOp`. -/
@[simp]
theorem graphDivOp_apply {V Ω : Type*} [DecidableEq V] [TopologicalSpace Ω] (E : Finset (V × V))
    (φ : V × V → C(Ω, ℝ)) (u : V) (x : Ω) :
    graphDivOp E φ u x =
      -(∑ e ∈ E.filter (fun e ↦ e.1 = u), φ e x) +
        ∑ e ∈ E.filter (fun e ↦ e.2 = u), φ e x := by
  simp [graphDivOp]

/-- `graphDivOp E φ` coincides with `dualLinearOp E φ (-φ)`. -/
theorem graphDivOp_eq_dualLinearOp {V Ω : Type*} [DecidableEq V] [TopologicalSpace Ω]
    (E : Finset (V × V)) (φ : V × V → C(Ω, ℝ)) (u : V) :
    graphDivOp E φ u = dualLinearOp E φ (fun e ↦ -φ e) u := by
  ext x
  simp [graphDivOp_apply, dualLinearOp_apply, sub_neg_eq_add]

/-- `1`-Lipschitz predicate `|φ(x) - φ(y)| ≤ d(x, y)` with respect to an arbitrary distance function
`d : Ω × Ω → ℝ`. -/
def IsOneLipschitz {Ω : Type*} (d : Ω × Ω → ℝ) (φ : Ω → ℝ) : Prop :=
  ∀ x y : Ω, |φ x - φ y| ≤ d (x, y)

/-- Unfolding characterization of `IsOneLipschitz`. -/
@[simp]
theorem isOneLipschitz_iff {Ω : Type*} {d : Ω × Ω → ℝ} {φ : Ω → ℝ} :
    IsOneLipschitz d φ ↔ ∀ x y : Ω, |φ x - φ y| ≤ d (x, y) :=
  Iff.rfl

/-- `L`-Lipschitz predicate `|φ(x) - φ(y)| ≤ L * d(x, y)`. -/
def IsLipschitzWithConst {Ω : Type*} (d : Ω × Ω → ℝ) (L : ℝ) (φ : Ω → ℝ) : Prop :=
  ∀ x y : Ω, |φ x - φ y| ≤ L * d (x, y)

/-- Unfolding characterization of `IsLipschitzWithConst`. -/
@[simp]
theorem isLipschitzWithConst_iff {Ω : Type*} {d : Ω × Ω → ℝ} {L : ℝ} {φ : Ω → ℝ} :
    IsLipschitzWithConst d L φ ↔ ∀ x y : Ω, |φ x - φ y| ≤ L * d (x, y) :=
  Iff.rfl

/-- Metric dual objective `-∑_{u ∈ V} σ_{𝒫(Ω)}(Div_u(φ) - f_u)` (`content.tex` eq. `(mR-D)`). -/
def metricDualObjective {V Ω : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Ω]
    [MeasurableSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (φ : V × V → C(Ω, ℝ)) : EReal :=
  ∑ u : V, -(probSupportFun (fun x ↦ graphDivOp E φ u x - fV u x))

/-- Definitional unfolding of `metricDualObjective`. -/
theorem metricDualObjective_def {V Ω : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Ω]
    [MeasurableSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (φ : V × V → C(Ω, ℝ)) :
    metricDualObjective E fV φ =
      ∑ u : V, -(probSupportFun (fun x ↦ graphDivOp E φ u x - fV u x)) :=
  (rfl)

/-- Reduced metric dual optimal value `(mR-D)` (`content.tex` eq. `(mR-D)`). -/
def metricDualVal {V Ω : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Ω]
    [MeasurableSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (d : Ω × Ω → ℝ) : EReal :=
  ⨆ (φ : V × V → C(Ω, ℝ)) (_ : ∀ e ∈ E, IsOneLipschitz d (φ e)),
    metricDualObjective E fV φ

/-- Definitional unfolding of `metricDualVal`. -/
theorem metricDualVal_def {V Ω : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Ω]
    [MeasurableSpace Ω] (E : Finset (V × V)) (fV : V → Ω → ℝ)
    (d : Ω × Ω → ℝ) :
    metricDualVal E fV d =
      ⨆ (φ : V × V → C(Ω, ℝ)) (_ : ∀ e ∈ E, IsOneLipschitz d (φ e)),
        metricDualObjective E fV φ :=
  (rfl)

/-- Modulus of continuity on `(Ω, d)`: `|f(x) - f(y)| ≤ ω(d(x, y))` with `ω` monotone on `[0, ∞)`,
continuous at `0`, and `ω(0) = 0` (`content.tex` §1.4). -/
def HasModulusOfContinuity {Ω : Type*} (d : Ω × Ω → ℝ) (ω : ℝ → ℝ) (f : Ω → ℝ) : Prop :=
  MonotoneOn ω (Ici 0) ∧ ContinuousAt ω 0 ∧ ω 0 = 0 ∧
    ∀ x y : Ω, |f x - f y| ≤ ω (d (x, y))

/-- Unfolding characterization of `HasModulusOfContinuity`. -/
@[simp]
theorem hasModulusOfContinuity_iff {Ω : Type*} {d : Ω × Ω → ℝ} {ω : ℝ → ℝ} {f : Ω → ℝ} :
    HasModulusOfContinuity d ω f ↔
      MonotoneOn ω (Ici 0) ∧ ContinuousAt ω 0 ∧ ω 0 = 0 ∧
        ∀ x y : Ω, |f x - f y| ≤ ω (d (x, y)) :=
  Iff.rfl

/-- Modulus of continuity for a pairwise coupling `f : Ω × Ω → ℝ` in each argument separately. -/
def HasProdModulusOfContinuity {Ω : Type*} (d : Ω × Ω → ℝ) (ω : ℝ → ℝ) (f : Ω × Ω → ℝ) : Prop :=
  MonotoneOn ω (Ici 0) ∧ ContinuousAt ω 0 ∧ ω 0 = 0 ∧
    (∀ x₁ x₂ y : Ω, |f (x₁, y) - f (x₂, y)| ≤ ω (d (x₁, x₂))) ∧
    (∀ x y₁ y₂ : Ω, |f (x, y₁) - f (x, y₂)| ≤ ω (d (y₁, y₂)))

/-- Unfolding characterization of `HasProdModulusOfContinuity`. -/
@[simp]
theorem hasProdModulusOfContinuity_iff {Ω : Type*} {d : Ω × Ω → ℝ} {ω : ℝ → ℝ}
    {f : Ω × Ω → ℝ} :
    HasProdModulusOfContinuity d ω f ↔
      MonotoneOn ω (Ici 0) ∧ ContinuousAt ω 0 ∧ ω 0 = 0 ∧
        (∀ x₁ x₂ y : Ω, |f (x₁, y) - f (x₂, y)| ≤ ω (d (x₁, x₂))) ∧
        (∀ x y₁ y₂ : Ω, |f (x, y₁) - f (x, y₂)| ≤ ω (d (y₁, y₂))) :=
  Iff.rfl

end DualDefs

/-! ### Polynomial subspace discretizations `(R-D^n)` and `(mR-D^n)` -/

section PolyDualDefs

/-- A continuous function `φ : C(Ω, ℝ)` on `Ω ⊆ ℝ^M` is the restriction of a multivariate polynomial
of total degree at most `n` (`content.tex` §3). -/
def IsPolyOfDegreeLe {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (n : ℕ) (φ : C(Ω, ℝ)) : Prop :=
  ∃ p : MvPolynomial (Fin M) ℝ, p.totalDegree ≤ n ∧
    ∀ x : Ω, φ x = MvPolynomial.eval (fun i ↦ (x : EuclideanSpace ℝ (Fin M)) i) p

/-- Unfolding characterization of `IsPolyOfDegreeLe`. -/
@[simp]
theorem isPolyOfDegreeLe_iff {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} {n : ℕ}
    {φ : C(Ω, ℝ)} :
    IsPolyOfDegreeLe n φ ↔
      ∃ p : MvPolynomial (Fin M) ℝ, p.totalDegree ≤ n ∧
        ∀ x : Ω, φ x = MvPolynomial.eval (fun i ↦ (x : EuclideanSpace ℝ (Fin M)) i) p :=
  Iff.rfl

/-- Adding a real constant preserves `IsPolyOfDegreeLe n`. -/
theorem IsPolyOfDegreeLe.add_const {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} {n : ℕ}
    {φ : C(Ω, ℝ)} (hφ : IsPolyOfDegreeLe n φ) (c : ℝ) :
    IsPolyOfDegreeLe n (φ + ContinuousMap.const Ω c) := by
  obtain ⟨p, hpdeg, hpeq⟩ := hφ
  refine ⟨p + MvPolynomial.C c, ?_, fun x ↦ by simp [hpeq x]⟩
  calc (p + MvPolynomial.C c).totalDegree
      ≤ max p.totalDegree (MvPolynomial.C c).totalDegree := MvPolynomial.totalDegree_add p _
    _ = p.totalDegree := by simp
    _ ≤ n := hpdeg

/-- Monotonicity of `IsPolyOfDegreeLe` in the degree bound `n`. -/
theorem IsPolyOfDegreeLe.mono {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} {m n : ℕ}
    (hmn : m ≤ n) {φ : C(Ω, ℝ)} (hφ : IsPolyOfDegreeLe m φ) :
    IsPolyOfDegreeLe n φ := by
  obtain ⟨p, hpdeg, hpeq⟩ := hφ
  exact ⟨p, hpdeg.trans hmn, hpeq⟩

/-- Degree-`n` general polynomial dual value `(R-D^n)` (`content.tex` eq. `(R-D^n)`). -/
def polyDualVal {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} [MeasurableSpace Ω] (E : Finset (V × V))
    (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) (n : ℕ) : EReal :=
  ⨆ (φ : V × V → C(Ω, ℝ)) (ψ : V × V → C(Ω, ℝ))
    (_ : ∀ e ∈ E, IsPolyOfDegreeLe n (φ e) ∧ IsPolyOfDegreeLe n (ψ e))
    (_ : ∀ e ∈ E, (φ e, ψ e) ∈ dualConstraintSet (fE e)),
    dualObjective E fV φ ψ

/-- Definitional unfolding of `polyDualVal`. -/
theorem polyDualVal_def {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} [MeasurableSpace Ω] (E : Finset (V × V))
    (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) (n : ℕ) :
    polyDualVal E fV fE n =
      ⨆ (φ : V × V → C(Ω, ℝ)) (ψ : V × V → C(Ω, ℝ))
        (_ : ∀ e ∈ E, IsPolyOfDegreeLe n (φ e) ∧ IsPolyOfDegreeLe n (ψ e))
        (_ : ∀ e ∈ E, (φ e, ψ e) ∈ dualConstraintSet (fE e)),
        dualObjective E fV φ ψ :=
  (rfl)

/-- Unconstrained degree-`n` polynomial dual value (`content.tex` eq. (15)). -/
def unconstrainedPolyDualVal {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (E : Finset (V × V))
    (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) (n : ℕ) : EReal :=
  ⨆ (γ : V × V → C(Ω, ℝ)) (ψ : V × V → C(Ω, ℝ))
    (_ : ∀ e ∈ E, IsPolyOfDegreeLe n (γ e) ∧ IsPolyOfDegreeLe n (ψ e)),
    (unconstrainedDualObjective E fV fE γ ψ : EReal)

/-- Definitional unfolding of `unconstrainedPolyDualVal`. -/
theorem unconstrainedPolyDualVal_def {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} (E : Finset (V × V))
    (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) (n : ℕ) :
    unconstrainedPolyDualVal E fV fE n =
      ⨆ (γ : V × V → C(Ω, ℝ)) (ψ : V × V → C(Ω, ℝ))
        (_ : ∀ e ∈ E, IsPolyOfDegreeLe n (γ e) ∧ IsPolyOfDegreeLe n (ψ e)),
        (unconstrainedDualObjective E fV fE γ ψ : EReal) :=
  (rfl)

/-- Degree-`n` metric polynomial dual value `(mR-D^n)` (`content.tex` eq. `(mR-D^n)`). -/
def metricPolyDualVal {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} [MeasurableSpace Ω] (E : Finset (V × V))
    (fV : V → Ω → ℝ) (d : Ω × Ω → ℝ) (n : ℕ) : EReal :=
  ⨆ (φ : V × V → C(Ω, ℝ))
    (_ : ∀ e ∈ E, IsPolyOfDegreeLe n (φ e))
    (_ : ∀ e ∈ E, IsOneLipschitz d (φ e)),
    metricDualObjective E fV φ

/-- Definitional unfolding of `metricPolyDualVal`. -/
theorem metricPolyDualVal_def {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} [MeasurableSpace Ω] (E : Finset (V × V))
    (fV : V → Ω → ℝ) (d : Ω × Ω → ℝ) (n : ℕ) :
    metricPolyDualVal E fV d n =
      ⨆ (φ : V × V → C(Ω, ℝ))
        (_ : ∀ e ∈ E, IsPolyOfDegreeLe n (φ e))
        (_ : ∀ e ∈ E, IsOneLipschitz d (φ e)),
        metricDualObjective E fV φ :=
  (rfl)

end PolyDualDefs

end Papers.arxiv_2308_00079

end
