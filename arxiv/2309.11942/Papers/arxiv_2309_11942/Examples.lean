module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose M. Peña, "On the Probability of
   Immunity", arXiv:2309.11942 (v2), https://arxiv.org/abs/2309.11942v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11942.NonImmunity
public import Papers.arxiv_2309_11942.IndirectImmunity
public import Papers.arxiv_2309_11942.Sensitivity

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Worked Examples and Figure 1 Bounds (`arXiv:2309.11942v2`)

Formalizes all worked examples and Figure 1 characterizations of Jose M. Peña, *On the Probability
of Immunity* (`arXiv:2309.11942v2`, `main.tex`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2309_11942.ex1_dgm`, `Papers.arxiv_2309_11942.ex1_rounded_observational`,
  `Papers.arxiv_2309_11942.ex2_dgm`, `Papers.arxiv_2309_11942.ex2_rounded_observational`
- `Papers.arxiv_2309_11942.ex3_pearl2012`
- `Papers.arxiv_2309_11942.exSa_dgm`,
  `Papers.arxiv_2309_11942.exSa_rough_sensitivity_bounds`,
  `Papers.arxiv_2309_11942.exSa_figBounds_lower`,
  `Papers.arxiv_2309_11942.exSa_figBounds_upper`,
  `Papers.arxiv_2309_11942.sensitivity_continuous_confounder_witness`

## Source correspondence

Source: `main.tex` (`arXiv:2309.11942v2`).

- Section 2.3, Example 1 (`main.tex:192-212`): `ex1_dgm`, `ex1_rounded_observational`.
- Section 2.3, Example 2 (`main.tex:213-236`): `ex2_dgm`, `ex2_rounded_observational`.
- Section 3.1 (`main.tex:318-341`, Pearl 2012): `ex3_pearl2012` (existing drug `YG` and planned
  drug `YH` via `frontdoorProb` and `q_interventional_eq_frontdoorProb`).
- Section 4, footnote 2 (`main.tex:357`): `sensitivity_continuous_confounder_witness` (atomless
  continuous confounder on `ℝ × Bool × Bool`).
- Section 4.1 (`main.tex:446-458`) and Figure 1 (`main.tex:439-444`, `LB.png`, `UB.png`):
  `exSa_dgm`, `exSa_rough_sensitivity_bounds`, `exSa_figBounds_lower`, `exSa_figBounds_upper`.

## Formalization Notes

Precision and rounding notes:
- Example 1 (`main.tex:208-211`): 1-decimal table `0.5, 0.2, 0.2, 0.1` approximates
  `0.495, 0.195, 0.199, 0.111`; `0.61` rounds `0.606`, vs. `0.60` from the rounded table.
- Example 2 (`main.tex:224-225, 235`): 2-decimal table `0.08, 0.2, 0.25, 0.47` approximates
  `0.084, 0.196, 0.252, 0.468`; `0.34, 0.14` round `0.336, 0.144`, vs. `0.33, 0.15`.
- Section 4.1 (`main.tex:457`): reported observational-only upper bound `0.67` rounds `0.672`.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2309_11942

public section

section Helpers

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private instance instFiniteDiscretePMF {α : Type*} [Fintype α] [MeasurableSpace α]
    (w : α → ℝ) : IsFiniteMeasure (discretePMFMeasure w) :=
  ⟨by rw [discretePMFMeasure_def, measure_finset_sum_apply]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp⟩

private theorem discretePMFMeasure_real {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : α → ℝ} (hnn : ∀ p, 0 ≤ w p) (S : Set α) :
    (discretePMFMeasure w).real S = ∑ p : α, S.indicator w p := by
  classical
  rw [measureReal_def, discretePMFMeasure_def, measure_finset_sum_apply]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by rw [Set.indicator_apply]; split_ifs <;> simp)]
  exact Finset.sum_congr rfl fun p _ ↦ by
    by_cases h : p ∈ S <;> simp [h, ENNReal.toReal_ofReal (hnn p)]

private theorem integral_discretePMFMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : α → ℝ} (hnn : ∀ p, 0 ≤ w p) (f : α → ℝ) :
    ∫ p, f p ∂(discretePMFMeasure w) = ∑ p : α, w p * f p := by
  rw [integral_fintype (f := f) Integrable.of_finite]; exact Finset.sum_congr rfl fun p _ ↦ by
    rw [discretePMFMeasure_real hnn, Finset.sum_eq_single p] <;> simp_all [smul_eq_mul]

private theorem compProd_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (μ : Measure α) [SFinite μ] (κ : Kernel α β)
    [IsSFiniteKernel κ] (a : α) (b : β) : (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
  rw [show ({(a, b)} : Set (α × β)) = {a} ×ˢ {b} by ext ⟨_, _⟩; simp,
    Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' a (κ.measurable_coe (measurableSet_singleton b)), smul_eq_mul]

private theorem measure_eq_of_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ a : α, μ {a} = ν {a}) : μ = ν := by
  classical
  ext s _; let t : Finset α := (toFinite s).toFinset
  have hd : (t : Set α).PairwiseDisjoint (fun a ↦ ({a} : Set α)) := fun _ _ _ _ ↦
    disjoint_singleton.mpr
  rw [show s = ⋃ a ∈ t, ({a} : Set α) by ext x; simp [t], measure_biUnion_finset hd
    fun _ _ ↦ measurableSet_singleton _, measure_biUnion_finset hd
    fun _ _ ↦ measurableSet_singleton _]; exact Finset.sum_congr rfl fun a _ ↦ h a

private def U4 : (Bool × Bool) × (Bool × Bool) → Bool := fun p ↦ p.1.1
private def X4 : (Bool × Bool) × (Bool × Bool) → Bool := fun p ↦ p.1.2
private def Y4 : Bool → (Bool × Bool) × (Bool × Bool) → Bool := fun a p ↦ if a then p.2.1 else p.2.2
private def UY4 : (Bool × Bool) × (Bool × Bool) → Bool × Bool × Bool := fun p ↦ (p.1.1, p.2)
private def X3 : Bool × Bool × Bool → Bool := fun p ↦ p.1
private def Y3 : Bool → Bool × Bool × Bool → Bool := fun a p ↦ if a then p.2.1 else p.2.2
private def wCond (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
private lemma wCond_nn {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ wCond p b := by
  cases b <;> simp [wCond] <;> linarith
private def wIndep (p1 p0 : Bool → ℝ) (u : Bool) (b : Bool × Bool) : ℝ :=
  wCond (p1 u) b.1 * wCond (p0 u) b.2
private lemma wIndep_nn {p1 p0 : Bool → ℝ} (h10 : ∀ u, 0 ≤ p1 u) (h11 : ∀ u, p1 u ≤ 1)
    (h00 : ∀ u, 0 ≤ p0 u) (h01 : ∀ u, p0 u ≤ 1) (u : Bool) (b : Bool × Bool) :
    0 ≤ wIndep p1 p0 u b := mul_nonneg (wCond_nn (h10 u) (h11 u) _) (wCond_nn (h00 u) (h01 u) _)
private lemma wIndep_sum {p1 p0 : Bool → ℝ} (u : Bool) : ∑ b : Bool × Bool, wIndep p1 p0 u b = 1 :=
  by simp [wIndep, wCond, Fintype.sum_prod_type]; ring
private lemma wIndep_p1 {p1 p0 : Bool → ℝ} (u : Bool) :
    wIndep p1 p0 u (true, true) + wIndep p1 p0 u (true, false) = p1 u := by
  simp [wIndep, wCond]; ring
private lemma wIndep_p0 {p1 p0 : Bool → ℝ} (u : Bool) :
    wIndep p1 p0 u (true, true) + wIndep p1 p0 u (false, true) = p0 u := by
  simp [wIndep, wCond]; ring
private def dgm4W (pU : ℝ) (pXU : Bool → ℝ) (wY : Bool → Bool × Bool → ℝ)
    (p : (Bool × Bool) × (Bool × Bool)) : ℝ :=
  wCond pU p.1.1 * wCond (pXU p.1.1) p.1.2 * wY p.1.1 p.2
private lemma dgm4W_nn {pU : ℝ} {pXU : Bool → ℝ} {wY : Bool → Bool × Bool → ℝ}
    (hpU0 : 0 ≤ pU) (hpU1 : pU ≤ 1) (hpXU0 : ∀ u, 0 ≤ pXU u) (hpXU1 : ∀ u, pXU u ≤ 1)
    (hwY : ∀ u b, 0 ≤ wY u b) (p : (Bool × Bool) × (Bool × Bool)) : 0 ≤ dgm4W pU pXU wY p :=
  mul_nonneg (mul_nonneg (wCond_nn hpU0 hpU1 _) (wCond_nn (hpXU0 _) (hpXU1 _) _)) (hwY _ _)

private theorem dgm4_isUnconfounded (pU : ℝ) (hpU0 : 0 ≤ pU) (hpU1 : pU ≤ 1) (pXU : Bool → ℝ)
    (hpXU0 : ∀ u, 0 ≤ pXU u) (hpXU1 : ∀ u, pXU u ≤ 1) {wY : Bool → Bool × Bool → ℝ}
    (hwY : ∀ u b, 0 ≤ wY u b) :
    IsUnconfounded X4 (Y4 false) (Y4 true) (MeasurableSpace.comap U4 inferInstance)
      Measurable.of_discrete.comap_le (discretePMFMeasure (dgm4W pU pXU wY)) := by
  have hnn := dgm4W_nn hpU0 hpU1 hpXU0 hpXU1 hwY
  let μ := discretePMFMeasure (dgm4W pU pXU wY)
  have hmU : MeasurableSpace.comap U4 inferInstance ≤ MeasurableSpace.comap UY4 inferInstance := by
    rw [show U4 = Prod.fst ∘ UY4 from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hY : MeasurableSpace.comap (fun p ↦ (Y4 false p, Y4 true p)) inferInstance ≤
      MeasurableSpace.comap UY4 inferInstance := by
    rw [show (fun p ↦ (Y4 false p, Y4 true p)) = (fun q : Bool × Bool × Bool ↦
      (q.2.2, q.2.1)) ∘ UY4 from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  rw [isUnconfounded_iff]; refine condIndep_of_condIndep_of_le_right (CondIndep.symm ?_) hY
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq Measurable.of_discrete.comap_le
    Measurable.of_discrete.comap_le Measurable.of_discrete.comap_le ?_
  rintro H ⟨A, _, rfl⟩; classical
  let g' : Bool → ℝ := fun u ↦ ∑ x : Bool, wCond (pXU u) x * if x ∈ A then 1 else 0
  let g : (Bool × Bool) × (Bool × Bool) → ℝ := fun p ↦ g' p.1.1
  have hg_m : Measurable[MeasurableSpace.comap U4 inferInstance] g :=
    (Measurable.of_discrete (f := g')).comp (comap_measurable U4)
  have h1 : g =ᵐ[μ] μ[(X4 ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap UY4 inferInstance] := by
    refine TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
      Measurable.of_discrete Integrable.of_finite Integrable.of_finite
      (hg_m.mono hmU le_rfl).stronglyMeasurable.aestronglyMeasurable fun ⟨u, b₁, b₀⟩ ↦ ?_
    rw [← integral_indicator MeasurableSet.of_discrete, ← integral_indicator
      MeasurableSet.of_discrete, integral_discretePMFMeasure hnn, integral_discretePMFMeasure hnn]
    have hxu : wCond (pXU u) true + wCond (pXU u) false = 1 := by simp [wCond]
    cases u <;> cases b₁ <;> cases b₀ <;>
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Set.indicator_apply, Set.mem_preimage,
        Set.mem_singleton_iff, Prod.mk.injEq, X4, UY4, dgm4W, g, Bool.false_eq_true,
        Bool.true_eq_false, and_true, and_false, ite_false, ite_true, add_zero, zero_add, mul_zero]
      calc _ = wCond pU _ * wY _ (_, _) * g' _ * (wCond (pXU _) true + wCond (pXU _) false) := by
            ring
        _ = _ := by rw [hxu, mul_one]; simp only [g', Fintype.sum_bool]; ring
  have h2 : μ[(X4 ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap U4 inferInstance] =ᵐ[μ] g :=
    (condExp_condExp_of_le (μ := μ) hmU Measurable.of_discrete.comap_le).symm.trans <| by
      have hc := condExp_congr_ae (m := MeasurableSpace.comap U4 inferInstance) h1.symm
      rwa [condExp_of_stronglyMeasurable Measurable.of_discrete.comap_le hg_m.stronglyMeasurable
        Integrable.of_finite] at hc
  rw [sup_of_le_left hmU]; exact h1.symm.trans h2.symm

private lemma dgm4_sum_event {pU : ℝ} {pXU : Bool → ℝ} {wY : Bool → Bool × Bool → ℝ}
    (hnn : ∀ p, 0 ≤ dgm4W pU pXU wY p) (P : Bool → Bool → Bool × Bool → Prop)
    [∀ u x b, Decidable (P u x b)] :
    (discretePMFMeasure (dgm4W pU pXU wY)).real {ω | P ω.1.1 ω.1.2 ω.2} =
      ∑ u : Bool, ∑ x : Bool, wCond pU u * wCond (pXU u) x *
        ∑ b : Bool × Bool, if P u x b then wY u b else 0 := by
  rw [discretePMFMeasure_real hnn, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, dgm4W, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun b _ ↦ by by_cases hP : P u x b <;> simp [hP]

private theorem dgm4_facts (pU : ℝ) (hpU0 : 0 < pU) (hpU1 : pU < 1)
    (pXU p1 p0 : Bool → ℝ) (hpXU0 : ∀ u, 0 < pXU u) (hpXU1 : ∀ u, pXU u < 1)
    {wY : Bool → Bool × Bool → ℝ} (hwY : ∀ u b, 0 ≤ wY u b)
    (hwY1 : ∀ u, ∑ b : Bool × Bool, wY u b = 1)
    (hp1 : ∀ u, wY u (true, true) + wY u (true, false) = p1 u)
    (hp0 : ∀ u, wY u (true, true) + wY u (false, true) = p0 u) :
    let μ := discretePMFMeasure (dgm4W pU pXU wY)
    IsProbabilityMeasure μ ∧ IsUnconfounded X4 (Y4 false) (Y4 true)
      (MeasurableSpace.comap U4 inferInstance) Measurable.of_discrete.comap_le μ ∧
    (∀ a u, 0 < μ.real {ω | X4 ω = a ∧ U4 ω = u}) ∧ μ.real {ω | U4 ω = true} = pU ∧
    (∀ u, condEventProb {ω | X4 ω = true} {ω | U4 ω = u} μ = pXU u) ∧
    (∀ x u, condEventProb {ω | realizedOutcome X4 Y4 ω = true}
      {ω | X4 ω = x ∧ U4 ω = u} μ = if x then p1 u else p0 u) ∧
    probYx Y4 μ = pU * p1 true + (1 - pU) * p1 false ∧
    probYxp Y4 μ = pU * p0 true + (1 - pU) * p0 false ∧
    (∀ x, probObsX X4 x μ = pU * wCond (pXU true) x + (1 - pU) * wCond (pXU false) x) ∧
    (∀ x y, probJoint X4 (realizedOutcome X4 Y4) x y μ =
      ∑ u : Bool, wCond pU u * wCond (pXU u) x * wCond (if x then p1 u else p0 u) y) ∧
    (∀ y, probObsY (realizedOutcome X4 Y4) y μ = ∑ x : Bool, ∑ u : Bool,
      wCond pU u * wCond (pXU u) x * wCond (if x then p1 u else p0 u) y) ∧
    probImmunity Y4 μ = pU * wY true (true, true) + (1 - pU) * wY false (true, true) := by
  classical
  intro μ
  have hnn := dgm4W_nn hpU0.le hpU1.le (fun u ↦ (hpXU0 u).le) (fun u ↦ (hpXU1 u).le) hwY
  have hwC_pos : ∀ u, 0 < wCond pU u := fun u ↦ by cases u <;> simp [wCond] <;> linarith
  have hxC_pos : ∀ u x, 0 < wCond (pXU u) x := fun u x ↦ by
    have := hpXU0 u; have := hpXU1 u; cases x <;> simp [wCond] <;> linarith
  have hP : IsProbabilityMeasure μ := isProbabilityMeasure_discretePMFMeasure hnn (by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hu (u : Bool) : ∑ x : Bool, ∑ b : Bool × Bool, dgm4W pU pXU wY ((u, x), b) =
        wCond pU u := by
      simp only [dgm4W, ← Finset.mul_sum]; cases u <;> simp [hwY1, wCond] <;> ring
    simp_rw [hu]; simp [wCond])
  have hB1 (u y) : (∑ b : Bool × Bool, if b.1 = y then wY u b else 0) = wCond (p1 u) y := by
    have hs := hwY1 u; have h1 := hp1 u
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hs
    cases y <;> simp [Fintype.sum_prod_type, wCond] <;> linarith
  have hB0 (u y) : (∑ b : Bool × Bool, if b.2 = y then wY u b else 0) = wCond (p0 u) y := by
    have hs := hwY1 u; have h0 := hp0 u
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hs
    cases y <;> simp [Fintype.sum_prod_type, wCond] <;> linarith
  have hU_r (u) : μ.real {ω | U4 ω = u} = wCond pU u := by
    rw [show {ω | U4 ω = u} = {ω | ω.1.1 = u} from rfl, dgm4_sum_event hnn (fun u' _ _ ↦ u' = u)]
    cases u <;> simp [hwY1, wCond] <;> ring
  have hXU_r (x u) : μ.real {ω | X4 ω = x ∧ U4 ω = u} = wCond pU u * wCond (pXU u) x := by
    rw [show {ω | X4 ω = x ∧ U4 ω = u} = {ω | ω.1.2 = x ∧ ω.1.1 = u} from rfl,
      dgm4_sum_event hnn (fun u' x' _ ↦ x' = x ∧ u' = u)]
    cases x <;> cases u <;> simp [hwY1, wCond]
  have hJ (x y) : probJoint X4 (realizedOutcome X4 Y4) x y μ =
      ∑ u : Bool, wCond pU u * wCond (pXU u) x * wCond (if x then p1 u else p0 u) y := by
    rw [probJoint_def, show {ω | X4 ω = x ∧ realizedOutcome X4 Y4 ω = y} =
        {ω | ω.1.2 = x ∧ (if ω.1.2 then ω.2.1 else ω.2.2) = y} from rfl,
      dgm4_sum_event hnn (fun _ x' b ↦ x' = x ∧ (if x' then b.1 else b.2) = y)]
    cases x <;> simp [hB1, hB0]
  have hOX (x) : probObsX X4 x μ = pU * wCond (pXU true) x + (1 - pU) * wCond (pXU false) x := by
    rw [probObsX_eq_probJoint_add x Measurable.of_discrete Measurable.of_discrete, hJ, hJ]
    cases x <;> simp [wCond] <;> ring
  refine ⟨hP, dgm4_isUnconfounded pU hpU0.le hpU1.le pXU (fun u ↦ (hpXU0 u).le)
    (fun u ↦ (hpXU1 u).le) hwY, fun a u ↦ by rw [hXU_r]; exact mul_pos (hwC_pos u) (hxC_pos u a),
    by simpa [wCond] using hU_r true, fun u ↦ ?_, fun x u ↦ ?_, ?_, ?_, hOX, hJ,
    fun y ↦ by rw [probObsY_eq_probJoint_add y Measurable.of_discrete Measurable.of_discrete,
      Fintype.sum_bool, hJ, hJ], ?_⟩
  · rw [condEventProb_def, show {ω | X4 ω = true} ∩ {ω | U4 ω = u} =
      {ω | X4 ω = true ∧ U4 ω = u} from rfl, hXU_r, hU_r, mul_div_cancel_left₀ _ (hwC_pos u).ne']
    simp [wCond]
  · have hYXU : μ.real {ω | realizedOutcome X4 Y4 ω = true ∧ X4 ω = x ∧ U4 ω = u} =
        wCond pU u * wCond (pXU u) x * (if x then p1 u else p0 u) := by
      rw [show {ω | realizedOutcome X4 Y4 ω = true ∧ X4 ω = x ∧ U4 ω = u} =
          {ω | (if ω.1.2 then ω.2.1 else ω.2.2) = true ∧ ω.1.2 = x ∧ ω.1.1 = u} from rfl,
        dgm4_sum_event hnn (fun u' x' b ↦ (if x' then b.1 else b.2) = true ∧ x' = x ∧ u' = u)]
      cases x <;> cases u <;> simp [hB1, hB0, wCond]
    rw [condEventProb_def, show {ω | realizedOutcome X4 Y4 ω = true} ∩ {ω | X4 ω = x ∧ U4 ω = u} =
      {ω | realizedOutcome X4 Y4 ω = true ∧ X4 ω = x ∧ U4 ω = u} from rfl, hYXU, hXU_r,
      mul_div_cancel_left₀ _ (mul_pos (hwC_pos u) (hxC_pos u x)).ne']
  · rw [probYx_def, show {ω | Y4 true ω = true} = {ω | ω.2.1 = true} from rfl,
      dgm4_sum_event hnn (fun _ _ b ↦ b.1 = true)]
    simp [hB1, wCond]; ring
  · rw [probYxp_def, show {ω | Y4 false ω = true} = {ω | ω.2.2 = true} from rfl,
      dgm4_sum_event hnn (fun _ _ b ↦ b.2 = true)]
    simp [hB0, wCond]; ring
  · rw [probImmunity_def, immuneSet_def, show {ω | Y4 true ω = true ∧ Y4 false ω = true} =
        {ω | ω.2.1 = true ∧ ω.2.2 = true} from rfl,
      dgm4_sum_event hnn (fun _ _ b ↦ b.1 = true ∧ b.2 = true)]
    have hIm (u) : (∑ b : Bool × Bool, if b.1 = true ∧ b.2 = true then wY u b else 0) =
        wY u (true, true) := by rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]; simp
    simp [hIm, wCond]; ring

private theorem saMin_saMax_bool4 {X Yobs U : (Bool × Bool) × (Bool × Bool) → Bool} (a : Bool)
    {μ : Measure ((Bool × Bool) × (Bool × Bool))} [IsFiniteMeasure μ]
    (hpos : ∀ u, 0 < μ.real {ω | X ω = a ∧ U ω = u}) {r0 r1 : ℝ}
    (h0 : condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = false} μ = r0)
    (h1 : condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = true} μ = r1) :
    saMinY X Yobs U a μ = min r0 r1 ∧ saMaxY X Yobs U a μ = max r0 r1 := by
  have hm (u) : condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ ∈ {r | ∃ v : Bool,
      0 < μ.real {ω | X ω = a ∧ U ω = v} ∧
      r = condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = v} μ} := ⟨u, hpos u, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [saMinY_def]; refine le_antisymm (le_min ?_ ?_) (le_csInf ⟨_, hm false⟩ fun _ ⟨u, _, r⟩ ↦ ?_)
    exacts [h0 ▸ csInf_le ⟨0, fun _ ⟨_, _, r⟩ ↦ r ▸ condEventProb_nonneg _ _ _⟩ (hm _),
      h1 ▸ csInf_le ⟨0, fun _ ⟨_, _, r⟩ ↦ r ▸ condEventProb_nonneg _ _ _⟩ (hm _),
      by cases u <;> simp [r, h0, h1]]
  · rw [saMaxY_def]; refine le_antisymm (csSup_le ⟨_, hm false⟩ fun _ ⟨u, _, r⟩ ↦ ?_) (max_le ?_ ?_)
    exacts [by cases u <;> simp [r, h0, h1],
      h0 ▸ le_csSup ⟨1, fun _ ⟨_, _, r⟩ ↦ r ▸ condEventProb_le_one _ _ _⟩ (hm _),
      h1 ▸ le_csSup ⟨1, fun _ ⟨_, _, r⟩ ↦ r ▸ condEventProb_le_one _ _ _⟩ (hm _)]

end Helpers

section Section2Examples

private noncomputable def ex1wY : Bool → Bool × Bool → ℝ
  | true, (true, true) => 7 / 10 | true, (true, false) => 2 / 10
  | true, (false, true) => 1 / 10 | true, (false, false) => 0
  | false, (true, true) => 0 | false, (true, false) => 7 / 10
  | false, (false, true) => 1 / 10 | false, (false, false) => 2 / 10

/-- Unconfounded data-generating probability model realizing `p(u) = 0.3`, `p(x | u) = 0.2`,
`p(x | u') = 0.9`, `p(y | x, u) = 0.9`, `p(y | x, u') = 0.7`, `p(y | x', u) = 0.8`, and
`p(y | x', u') = 0.1`: `NonImmunityNecessary` fails, the Tian--Pearl benefit bounds are
`[45/100, 606/1000]` (with lower bound `< 1/2`), and assuming `probImmunity Y μ ≤ 1/4`
satisfies `EpsImmunityNecessary` while tightening the benefit lower bound to `51/100 ≥ 1/2`. -/
theorem ex1_dgm :
    ∃ (μ : Measure ((Bool × Bool) × (Bool × Bool))) (_ : IsProbabilityMeasure μ)
      (X U : (Bool × Bool) × (Bool × Bool) → Bool) (Y : Bool → (Bool × Bool) × (Bool × Bool) → Bool)
      (Yobs : (Bool × Bool) × (Bool × Bool) → Bool) (hU : Measurable U),
      Measurable X ∧ Measurable (Y false) ∧ Measurable (Y true) ∧ Yobs = realizedOutcome X Y ∧
      IsUnconfounded X (Y false) (Y true) (MeasurableSpace.comap U inferInstance) hU.comap_le μ ∧
      μ.real {ω | U ω = true} = 3 / 10 ∧
      condEventProb {ω | X ω = true} {ω | U ω = true} μ = 1 / 5 ∧
      condEventProb {ω | X ω = true} {ω | U ω = false} μ = 9 / 10 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = true ∧ U ω = true} μ = 9 / 10 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = true ∧ U ω = false} μ = 7 / 10 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = false ∧ U ω = true} μ = 4 / 5 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = false ∧ U ω = false} μ = 1 / 10 ∧
      probYx Y μ = 76 / 100 ∧ probYxp Y μ = 31 / 100 ∧ ¬ NonImmunityNecessary X Yobs Y μ ∧
      probJoint X Yobs true true μ = 495 / 1000 ∧ probJoint X Yobs true false μ = 195 / 1000 ∧
      probJoint X Yobs false true μ = 199 / 1000 ∧ probJoint X Yobs false false μ = 111 / 1000 ∧
      probObsY Yobs true μ = 694 / 1000 ∧ tianPearlBenefitLower Yobs Y μ = 45 / 100 ∧
      tianPearlBenefitLower Yobs Y μ < 1 / 2 ∧ tianPearlBenefitUpper X Yobs Y μ = 606 / 1000 ∧
      tianPearlBenefitUpper X Yobs Y μ ≤ 61 / 100 ∧ 45 / 100 ≤ probBenefit Y μ ∧
      probBenefit Y μ ≤ 606 / 1000 ∧ EpsImmunityNecessary X Yobs Y (1 / 4) μ ∧
      epsBenefitLower Yobs Y (1 / 4) μ = 51 / 100 ∧ 1 / 2 ≤ epsBenefitLower Yobs Y (1 / 4) μ ∧
      probImmunity Y μ ≤ 1 / 4 ∧ 51 / 100 ≤ probBenefit Y μ := by
  let pXU : Bool → ℝ := fun u ↦ if u then 1 / 5 else 9 / 10
  let p1 : Bool → ℝ := fun u ↦ if u then 9 / 10 else 7 / 10
  let p0 : Bool → ℝ := fun u ↦ if u then 4 / 5 else 1 / 10
  let μ := discretePMFMeasure (dgm4W (3 / 10) pXU ex1wY); let R := realizedOutcome X4 Y4
  obtain ⟨hP, hUnc, _, hU, hXu, hYxu, hyx0, hyxp0, _, hJ, hy, himm0⟩ := dgm4_facts (3 / 10)
    (by norm_num) (by norm_num) pXU p1 p0 (wY := ex1wY) (fun u ↦ by cases u <;> norm_num [pXU])
    (fun u ↦ by cases u <;> norm_num [pXU])
    (fun u b ↦ by rcases b with ⟨_ | _, _ | _⟩ <;> cases u <;> norm_num [ex1wY])
    (fun u ↦ by cases u <;> simp [Fintype.sum_prod_type, ex1wY] <;> norm_num)
    (fun u ↦ by cases u <;> norm_num [ex1wY, p1]) (fun u ↦ by cases u <;> norm_num [ex1wY, p0])
  obtain ⟨hyx, hyxp, himm, hj11, hj10, hj01, hj00, hyT⟩ : probYx Y4 μ = 76 / 100 ∧
      probYxp Y4 μ = 31 / 100 ∧ probImmunity Y4 μ = 21 / 100 ∧
      probJoint X4 R true true μ = 495 / 1000 ∧ probJoint X4 R true false μ = 195 / 1000 ∧
      probJoint X4 R false true μ = 199 / 1000 ∧ probJoint X4 R false false μ = 111 / 1000 ∧
      probObsY R true μ = 694 / 1000 := by
    simp only [μ, R, hyx0, hyxp0, himm0, hJ, hy, Fintype.sum_bool, wCond, pXU, p1, p0, ex1wY]
    norm_num
  have hL : tianPearlBenefitLower R Y4 μ = 45 / 100 := by
    rw [tianPearlBenefitLower_def, hyx, hyxp, hyT]; norm_num
  have hUpp : tianPearlBenefitUpper X4 R Y4 μ = 606 / 1000 := by
    rw [tianPearlBenefitUpper_def, hyx, hyxp, hj11, hj10, hj01, hj00]; norm_num
  have hE : epsBenefitLower R Y4 (1 / 4) μ = 51 / 100 := by
    rw [epsBenefitLower_def, hL, hyx]; norm_num
  have hBL := tianPearlBenefitLower_le_probBenefit (X := X4) (Yobs := R) (Y := Y4) (μ := μ)
    Measurable.of_discrete Measurable.of_discrete (fun _ ↦ rfl)
  have hBU := probBenefit_le_tianPearlBenefitUpper (X := X4) (Yobs := R) (Y := Y4) (μ := μ)
    Measurable.of_discrete Measurable.of_discrete (fun _ ↦ rfl)
  have hEB := epsBenefitLower_le_probBenefit (X := X4) (Yobs := R) (Y := Y4) (ε := 1 / 4)
    (μ := μ) Measurable.of_discrete Measurable.of_discrete (fun _ ↦ rfl) (by linarith)
  exact ⟨μ, hP, X4, U4, Y4, R, Measurable.of_discrete, Measurable.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, rfl, hUnc, hU,
    (hXu true).trans (by norm_num [pXU]), (hXu false).trans (by norm_num [pXU]),
    (hYxu true true).trans (by norm_num [p1]), (hYxu true false).trans (by norm_num [p1]),
    (hYxu false true).trans (by norm_num [p0]), (hYxu false false).trans (by norm_num [p0]),
    hyx, hyxp, by rw [nonImmunityNecessary_iff, hyx, hyxp]; norm_num, hj11, hj10, hj01, hj00,
    hyT, hL, by linarith, hUpp, by norm_num [hUpp], by linarith, by linarith,
    by rw [epsImmunityNecessary_iff, hyx, hyxp, hj11, hj10, hj01, hj00]; norm_num,
    hE, by linarith, by linarith, by linarith⟩

private noncomputable def ex1RoundW : Bool × Bool × Bool → ℝ
  | (true, true, true) => 11 / 100 | (true, true, false) => 39 / 100
  | (true, false, true) => 0 | (true, false, false) => 20 / 100
  | (false, true, true) => 20 / 100 | (false, true, false) => 6 / 100
  | (false, false, true) => 0 | (false, false, false) => 4 / 100

/-- Probability model matching the one-decimal rounded observational table `(0.5, 0.2, 0.2, 0.1)`
with experimental marginals `(0.76, 0.31)`: `tianPearlBenefitLower = 45/100`,
`tianPearlBenefitUpper = 60/100`, `EpsImmunityNecessary` holds at `ε = 1/4`, and
`epsBenefitLower ... (1/4) = 51/100`. -/
theorem ex1_rounded_observational :
    ∃ (μ : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X : Bool × Bool × Bool → Bool) (Y : Bool → Bool × Bool × Bool → Bool)
      (Yobs : Bool × Bool × Bool → Bool),
      Yobs = realizedOutcome X Y ∧ probYx Y μ = 76 / 100 ∧ probYxp Y μ = 31 / 100 ∧
      probJoint X Yobs true true μ = 5 / 10 ∧ probJoint X Yobs true false μ = 2 / 10 ∧
      probJoint X Yobs false true μ = 2 / 10 ∧ probJoint X Yobs false false μ = 1 / 10 ∧
      probObsY Yobs true μ = 7 / 10 ∧ tianPearlBenefitLower Yobs Y μ = 45 / 100 ∧
      tianPearlBenefitUpper X Yobs Y μ = 60 / 100 ∧ EpsImmunityNecessary X Yobs Y (1 / 4) μ ∧
      epsBenefitLower Yobs Y (1 / 4) μ = 51 / 100 := by
  let μ := discretePMFMeasure ex1RoundW; let R := realizedOutcome X3 Y3
  have hnn : ∀ p, 0 ≤ ex1RoundW p := fun p ↦ by
    rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> norm_num [ex1RoundW]
  have hP : IsProbabilityMeasure μ := isProbabilityMeasure_discretePMFMeasure hnn
    (by simp only [Fintype.sum_prod_type, Fintype.sum_bool, ex1RoundW]; norm_num)
  obtain ⟨hyx, hyxp, hj11, hj10, hj01, hj00, hy⟩ : probYx Y3 μ = 76 / 100 ∧
      probYxp Y3 μ = 31 / 100 ∧ probJoint X3 R true true μ = 5 / 10 ∧
      probJoint X3 R true false μ = 2 / 10 ∧ probJoint X3 R false true μ = 2 / 10 ∧
      probJoint X3 R false false μ = 1 / 10 ∧ probObsY R true μ = 7 / 10 := by
    simp only [probYx_def, probYxp_def, probJoint_def, probObsY_def, μ, discretePMFMeasure_real hnn,
      Set.indicator_apply, Set.mem_ofPred_eq, Fintype.sum_prod_type, Fintype.sum_bool, X3, Y3, R,
      realizedOutcome_apply, ex1RoundW]; norm_num
  exact ⟨μ, hP, X3, Y3, R, rfl, hyx, hyxp, hj11, hj10, hj01, hj00, hy,
    by rw [tianPearlBenefitLower_def, hyx, hyxp, hy]; norm_num,
    by rw [tianPearlBenefitUpper_def, hyx, hyxp, hj11, hj10, hj01, hj00]; norm_num,
    by rw [epsImmunityNecessary_iff, hyx, hyxp, hj11, hj10, hj01, hj00]; norm_num,
    by rw [epsBenefitLower_def, tianPearlBenefitLower_def, hyx, hyxp, hy]; norm_num⟩

/-- Unconfounded data-generating probability model realizing `p(u) = 0.4`, `p(x | u) = 0.1`,
`p(x | u') = 0.4`, `p(y | x, u) = 0.9`, `p(y | x, u') = 0.2`, `p(y | x', u) = 0.3`, and
`p(y | x', u') = 0.4`: the counterfactual/observational bounds give
`0 ≤ probImmunity ≤ 336/1000 ≤ 34/100` and `14/100 ≤ 144/1000 ≤ probBenefit ≤ 48/100`. -/
theorem ex2_dgm :
    ∃ (μ : Measure ((Bool × Bool) × (Bool × Bool))) (_ : IsProbabilityMeasure μ)
      (X U : (Bool × Bool) × (Bool × Bool) → Bool) (Y : Bool → (Bool × Bool) × (Bool × Bool) → Bool)
      (Yobs : (Bool × Bool) × (Bool × Bool) → Bool) (hU : Measurable U),
      Measurable X ∧ Measurable (Y false) ∧ Measurable (Y true) ∧ Yobs = realizedOutcome X Y ∧
      IsUnconfounded X (Y false) (Y true) (MeasurableSpace.comap U inferInstance) hU.comap_le μ ∧
      μ.real {ω | U ω = true} = 4 / 10 ∧
      condEventProb {ω | X ω = true} {ω | U ω = true} μ = 1 / 10 ∧
      condEventProb {ω | X ω = true} {ω | U ω = false} μ = 4 / 10 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = true ∧ U ω = true} μ = 9 / 10 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = true ∧ U ω = false} μ = 2 / 10 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = false ∧ U ω = true} μ = 3 / 10 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = false ∧ U ω = false} μ = 4 / 10 ∧
      probYx Y μ = 48 / 100 ∧ probYxp Y μ = 36 / 100 ∧
      probJoint X Yobs true true μ = 84 / 1000 ∧ probJoint X Yobs true false μ = 196 / 1000 ∧
      probJoint X Yobs false true μ = 252 / 1000 ∧ probJoint X Yobs false false μ = 468 / 1000 ∧
      probObsY Yobs true μ = 336 / 1000 ∧ immunityLower X Yobs Y μ = 0 ∧
      immunityUpper Yobs Y μ = 336 / 1000 ∧ immunityUpper Yobs Y μ ≤ 34 / 100 ∧
      0 ≤ probImmunity Y μ ∧ probImmunity Y μ ≤ 336 / 1000 ∧
      tianPearlBenefitLower Yobs Y μ = 144 / 1000 ∧ 14 / 100 ≤ tianPearlBenefitLower Yobs Y μ ∧
      tianPearlBenefitUpper X Yobs Y μ = 48 / 100 ∧
      144 / 1000 ≤ probBenefit Y μ ∧ probBenefit Y μ ≤ 48 / 100 := by
  let pXU : Bool → ℝ := fun u ↦ if u then 1 / 10 else 4 / 10
  let p1 : Bool → ℝ := fun u ↦ if u then 9 / 10 else 2 / 10
  let p0 : Bool → ℝ := fun u ↦ if u then 3 / 10 else 4 / 10
  let μ := discretePMFMeasure (dgm4W (4 / 10) pXU (wIndep p1 p0)); let R := realizedOutcome X4 Y4
  obtain ⟨hP, hUnc, _, hU, hXu, hYxu, hyx0, hyxp0, _, hJ, hy, _⟩ := dgm4_facts (4 / 10)
    (by norm_num) (by norm_num) pXU p1 p0 (fun u ↦ by cases u <;> norm_num [pXU])
    (fun u ↦ by cases u <;> norm_num [pXU])
    (wIndep_nn (fun u ↦ by cases u <;> norm_num [p1]) (fun u ↦ by cases u <;> norm_num [p1])
      (fun u ↦ by cases u <;> norm_num [p0]) (fun u ↦ by cases u <;> norm_num [p0]))
    wIndep_sum wIndep_p1 wIndep_p0
  obtain ⟨hyx, hyxp, hj11, hj10, hj01, hj00, hyT⟩ : probYx Y4 μ = 48 / 100 ∧
      probYxp Y4 μ = 36 / 100 ∧ probJoint X4 R true true μ = 84 / 1000 ∧
      probJoint X4 R true false μ = 196 / 1000 ∧ probJoint X4 R false true μ = 252 / 1000 ∧
      probJoint X4 R false false μ = 468 / 1000 ∧ probObsY R true μ = 336 / 1000 := by
    simp only [μ, R, hyx0, hyxp0, hJ, hy, Fintype.sum_bool, wCond, pXU, p1, p0]; norm_num
  have hIL : immunityLower X4 R Y4 μ = 0 := by
    rw [immunityLower_def, hyx, hyxp, hj11, hj10, hj01, hj00]; norm_num
  have hIU : immunityUpper R Y4 μ = 336 / 1000 := by
    rw [immunityUpper_def, hyx, hyxp, hyT]; norm_num
  have hBL : tianPearlBenefitLower R Y4 μ = 144 / 1000 := by
    rw [tianPearlBenefitLower_def, hyx, hyxp, hyT]; norm_num
  have hBU : tianPearlBenefitUpper X4 R Y4 μ = 48 / 100 := by
    rw [tianPearlBenefitUpper_def, hyx, hyxp, hj11, hj10, hj01, hj00]; norm_num
  have himmU := probImmunity_le_immunityUpper (X := X4) (Yobs := R) (Y := Y4) (μ := μ)
    Measurable.of_discrete Measurable.of_discrete (fun _ ↦ rfl)
  have hbenL := tianPearlBenefitLower_le_probBenefit (X := X4) (Yobs := R) (Y := Y4) (μ := μ)
    Measurable.of_discrete Measurable.of_discrete (fun _ ↦ rfl)
  have hbenU := probBenefit_le_tianPearlBenefitUpper (X := X4) (Yobs := R) (Y := Y4) (μ := μ)
    Measurable.of_discrete Measurable.of_discrete (fun _ ↦ rfl)
  exact ⟨μ, hP, X4, U4, Y4, R, Measurable.of_discrete, Measurable.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, rfl, hUnc, hU,
    (hXu true).trans (by norm_num [pXU]), (hXu false).trans (by norm_num [pXU]),
    (hYxu true true).trans (by norm_num [p1]), (hYxu true false).trans (by norm_num [p1]),
    (hYxu false true).trans (by norm_num [p0]), (hYxu false false).trans (by norm_num [p0]),
    hyx, hyxp, hj11, hj10, hj01, hj00, hyT, hIL, hIU, by norm_num [hIU],
    probImmunity_nonneg Y4 μ, by linarith, hBL, by norm_num [hBL], hBU, by linarith, by linarith⟩

private noncomputable def ex2RoundW : Bool × Bool × Bool → ℝ
  | (true, true, true) => 8 / 100 | (true, true, false) => 0
  | (true, false, true) => 3 / 100 | (true, false, false) => 17 / 100
  | (false, true, true) => 25 / 100 | (false, true, false) => 15 / 100
  | (false, false, true) => 0 | (false, false, false) => 32 / 100

/-- Probability model matching the two-decimal rounded observational table `(0.08, 0.20, 0.25,
0.47)` with experimental marginals `(0.48, 0.36)`, yielding `immunityLower = 0`,
`immunityUpper = 33/100`, `tianPearlBenefitLower = 15/100`, and
`tianPearlBenefitUpper = 48/100`. -/
theorem ex2_rounded_observational :
    ∃ (μ : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X : Bool × Bool × Bool → Bool) (Y : Bool → Bool × Bool × Bool → Bool)
      (Yobs : Bool × Bool × Bool → Bool),
      Yobs = realizedOutcome X Y ∧ probYx Y μ = 48 / 100 ∧ probYxp Y μ = 36 / 100 ∧
      probJoint X Yobs true true μ = 8 / 100 ∧ probJoint X Yobs true false μ = 20 / 100 ∧
      probJoint X Yobs false true μ = 25 / 100 ∧ probJoint X Yobs false false μ = 47 / 100 ∧
      probObsY Yobs true μ = 33 / 100 ∧ immunityLower X Yobs Y μ = 0 ∧
      immunityUpper Yobs Y μ = 33 / 100 ∧ tianPearlBenefitLower Yobs Y μ = 15 / 100 ∧
      tianPearlBenefitUpper X Yobs Y μ = 48 / 100 := by
  let μ := discretePMFMeasure ex2RoundW; let R := realizedOutcome X3 Y3
  have hnn : ∀ p, 0 ≤ ex2RoundW p := fun p ↦ by
    rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> norm_num [ex2RoundW]
  have hP : IsProbabilityMeasure μ := isProbabilityMeasure_discretePMFMeasure hnn
    (by simp only [Fintype.sum_prod_type, Fintype.sum_bool, ex2RoundW]; norm_num)
  obtain ⟨hyx, hyxp, hj11, hj10, hj01, hj00, hy⟩ : probYx Y3 μ = 48 / 100 ∧
      probYxp Y3 μ = 36 / 100 ∧ probJoint X3 R true true μ = 8 / 100 ∧
      probJoint X3 R true false μ = 20 / 100 ∧ probJoint X3 R false true μ = 25 / 100 ∧
      probJoint X3 R false false μ = 47 / 100 ∧ probObsY R true μ = 33 / 100 := by
    simp only [probYx_def, probYxp_def, probJoint_def, probObsY_def, μ, discretePMFMeasure_real hnn,
      Set.indicator_apply, Set.mem_ofPred_eq, Fintype.sum_prod_type, Fintype.sum_bool, X3, Y3, R,
      realizedOutcome_apply, ex2RoundW]; norm_num
  exact ⟨μ, hP, X3, Y3, R, rfl, hyx, hyxp, hj11, hj10, hj01, hj00, hy,
    by rw [immunityLower_def, hyx, hyxp, hj11, hj10, hj01, hj00]; norm_num,
    by rw [immunityUpper_def, hyx, hyxp, hy]; norm_num,
    by rw [tianPearlBenefitLower_def, hyx, hyxp, hy]; norm_num,
    by rw [tianPearlBenefitUpper_def, hyx, hyxp, hj11, hj10, hj01, hj00]; norm_num⟩

end Section2Examples

section Section3Example

private noncomputable def ex3pU : Bool → ℝ := fun u ↦ if u then 3 / 5 else 2 / 5
private noncomputable def ex3pZ : Bool → Bool → ℝ
  | true, true => 3 / 4 | true, false => 1 / 4 | false, true => 2 / 5 | false, false => 3 / 5
private def ex3Thresh : Bool → Bool → ℕ
  | true, true => 8 | true, false => 4 | false, true => 3 | false, false => 2
private noncomputable def ex3pY (u z y : Bool) : ℝ :=
  if y then (ex3Thresh u z : ℝ) / 10 else 1 - (ex3Thresh u z : ℝ) / 10
private def ex3Step (u z : Bool) (v : Fin 10) : Bool := decide (v.val < ex3Thresh u z)
private noncomputable def ex3PMF (ω : (Bool × Bool × Bool) × Fin 10) : ℝ :=
  ex3pU ω.1.1 * (ex3pZ true ω.1.2.1 * (ex3pZ false ω.1.2.2 * (1 / 10)))
private noncomputable def ex3μ : Measure ((Bool × Bool × Bool) × Fin 10) :=
  discretePMFMeasure ex3PMF
private def ex3X : (Bool × Bool × Bool) × Fin 10 → Bool := fun ω ↦ ω.1.1
private def ex3Zp (a : Bool) (ω : (Bool × Bool × Bool) × Fin 10) : Bool := cond a ω.1.2.1 ω.1.2.2
private def ex3Z (ω : (Bool × Bool × Bool) × Fin 10) : Bool := ex3Zp (ex3X ω) ω
private def ex3YG (a : Bool) (ω : (Bool × Bool × Bool) × Fin 10) : Bool :=
  ex3Step a (ex3Zp a ω) ω.2
private def ex3YH (a : Bool) (ω : (Bool × Bool × Bool) × Fin 10) : Bool :=
  ex3Step (ex3X ω) (ex3Zp a ω) ω.2
private noncomputable def ex3ObsPMF (p : Bool × Bool × Bool) : ℝ :=
  ex3pU p.1 * ex3pZ p.1 p.2.1 * ex3pY p.1 p.2.1 p.2.2
private lemma ex3PMF_nn : ∀ ω, 0 ≤ ex3PMF ω := fun ⟨⟨a, b, c⟩, _⟩ ↦ by
  cases a <;> cases b <;> cases c <;> norm_num [ex3PMF, ex3pU, ex3pZ]

private lemma ex3_fin10_step (u z y : Bool) :
    ∑ v : Fin 10, (if ex3Step u z v = y then (1 / 10 : ℝ) else 0) = ex3pY u z y := by
  have h : (∑ v : Fin 10, if ex3Step u z v = y then (1 : ℕ) else 0) = match u, z, y with
      | true, true, true => 8 | true, true, false => 2 | true, false, true => 4
      | true, false, false => 6 | false, true, true => 3 | false, true, false => 7
      | false, false, true => 2 | false, false, false => 8 := by
    cases u <;> cases z <;> cases y <;> decide
  have hR := congrArg (fun n : ℕ ↦ (n : ℝ) / 10) h; push_cast at hR
  rw [Finset.sum_div] at hR; simp only [ite_div, zero_div, one_div] at hR
  cases u <;> cases z <;> cases y <;>
    (simp only [ex3pY, ex3Thresh, one_div] at hR ⊢; rw [hR]; norm_num)

private lemma ex3_pull (P : Prop) [Decidable P] (u z₁ z₀ uz y : Bool) :
    (∑ v : Fin 10, if P ∧ ex3Step u uz v = y then
        ex3pU u * (ex3pZ true z₁ * (ex3pZ false z₀ * (1 / 10))) else 0) =
      (if P then ex3pU u * ex3pZ true z₁ * ex3pZ false z₀ else 0) * ex3pY u uz y := by
  rw [← ex3_fin10_step u uz y, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hP : P <;> [ (by_cases hQ : ex3Step u uz v = y <;> simp [hP, hQ]; ring); simp [hP] ]

private lemma ex3_pull_true (u z₁ z₀ uz y : Bool) :
    (∑ v : Fin 10, if ex3Step u uz v = y then
        ex3pU u * (ex3pZ true z₁ * (ex3pZ false z₀ * (1 / 10))) else 0) =
      ex3pU u * ex3pZ true z₁ * ex3pZ false z₀ * ex3pY u uz y := by
  simpa using ex3_pull True u z₁ z₀ uz y

private lemma ex3_indep (a : Bool) : IndepFun ex3X (ex3YG a) ex3μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B _ _
  classical
  have hp : IsProbabilityMeasure ex3μ := isProbabilityMeasure_discretePMFMeasure ex3PMF_nn (by
    simp only [Fintype.sum_prod_type, ex3PMF, ← Finset.mul_sum]; simp [ex3pU, ex3pZ]; norm_num)
  have hR (S : Set _) : ex3μ S = ENNReal.ofReal (ex3μ.real S) :=
    (ENNReal.ofReal_toReal (measure_ne_top ex3μ S)).symm
  rw [hR, hR, hR, ← ENNReal.ofReal_mul measureReal_nonneg]; congr 1
  simp only [ex3μ, discretePMFMeasure_real ex3PMF_nn, Set.indicator_apply, Set.mem_inter_iff,
    Set.mem_preimage, Fintype.sum_prod_type, ex3X, ex3YG, ex3Zp, ex3PMF]
  have hs1 : (∑ u, ∑ z₁, ∑ z₀, ∑ v, if u ∈ A ∧ ex3Step a (cond a z₁ z₀) v ∈ B
      then ex3pU u * (ex3pZ true z₁ * (ex3pZ false z₀ * (1 / 10))) else 0) =
      (∑ u, if u ∈ A then ex3pU u else 0) * ∑ z₁, ∑ z₀, ∑ v, if ex3Step a (cond a z₁ z₀) v ∈ B
        then ex3pZ true z₁ * (ex3pZ false z₀ * (1 / 10)) else 0 := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z₁ _ ↦
      Finset.sum_congr rfl fun z₀ _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp_all
  have hs2 : (∑ u, ∑ z₁, ∑ z₀, ∑ v : Fin 10, if u ∈ A then
      ex3pU u * (ex3pZ true z₁ * (ex3pZ false z₀ * (1 / 10))) else 0) =
      ∑ u, if u ∈ A then ex3pU u else 0 := Finset.sum_congr rfl fun u _ ↦ by
    by_cases hA : u ∈ A <;> [ (simp [hA, ex3pZ]; ring); simp [hA] ]
  have hs3 : (∑ u, ∑ z₁, ∑ z₀, ∑ v : Fin 10, if ex3Step a (cond a z₁ z₀) v ∈ B
      then ex3pU u * (ex3pZ true z₁ * (ex3pZ false z₀ * (1 / 10))) else 0) =
      ∑ z₁, ∑ z₀, ∑ v : Fin 10, if ex3Step a (cond a z₁ z₀) v ∈ B
        then ex3pZ true z₁ * (ex3pZ false z₀ * (1 / 10)) else 0 := by
    have hu : ∑ u : Bool, ex3pU u = 1 := by simp [ex3pU]; norm_num
    conv_rhs => rw [← one_mul (∑ z₁, _)]; arg 1; rw [← hu]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z₁ _ ↦
      Finset.sum_congr rfl fun z₀ _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> [ring; simp]
  rw [hs1, hs2, hs3]

/-- **Pearl (2012) mediation model**: constructs an existing drug `YG` (`IndepFun X (YG a)`,
where `NonImmunitySufficient` fails and `NonImmunityNecessary` holds) together with a planned
enzyme-only drug `YH` matching the front-door marginals `(53/100, 432/1000)`, for which both
the indirect non-immunity sufficient and necessary conditions fail (`432/1000 > 276/1000`),
forcing `0 < probImmunity YH μ`. -/
theorem ex3_pearl2012 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Z Yobs : Ω → Bool) (YG YH : Bool → Ω → Bool),
      Yobs = realizedOutcome X YG ∧ Yobs = realizedOutcome X YH ∧
      (∀ a, IndepFun X (YG a) μ) ∧ probObsX X true μ = 3 / 5 ∧
      condEventProb {ω | Z ω = true} {ω | X ω = true} μ = 3 / 4 ∧
      condEventProb {ω | Z ω = true} {ω | X ω = false} μ = 2 / 5 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = true ∧ Z ω = true} μ = 4 / 5 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = true ∧ Z ω = false} μ = 2 / 5 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = false ∧ Z ω = true} μ = 3 / 10 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = false ∧ Z ω = false} μ = 1 / 5 ∧
      probJoint X Yobs true true μ = 42 / 100 ∧ probJoint X Yobs true false μ = 18 / 100 ∧
      probJoint X Yobs false true μ = 96 / 1000 ∧ probJoint X Yobs false false μ = 304 / 1000 ∧
      probObsY Yobs true μ = 516 / 1000 ∧ probYx YG μ = 7 / 10 ∧ probYxp YG μ = 24 / 100 ∧
      ¬ NonImmunitySufficient Yobs YG μ ∧ NonImmunityNecessary X Yobs YG μ ∧
      frontdoorProb μ X Z Yobs true = 53 / 100 ∧ frontdoorProb μ X Z Yobs false = 432 / 1000 ∧
      probYx YH μ = frontdoorProb μ X Z Yobs true ∧
      probYxp YH μ = frontdoorProb μ X Z Yobs false ∧
      ¬ (frontdoorProb μ X Z Yobs true = 0 ∨ frontdoorProb μ X Z Yobs false = 0 ∨
        frontdoorProb μ X Z Yobs true + frontdoorProb μ X Z Yobs false = probObsY Yobs true μ ∨
        probObsY Yobs true μ = 0) ∧
      ¬ (frontdoorProb μ X Z Yobs true + frontdoorProb μ X Z Yobs false ≤ 1 ∧
        frontdoorProb μ X Z Yobs true ≤
          probJoint X Yobs true true μ + probJoint X Yobs false false μ ∧
        frontdoorProb μ X Z Yobs false ≤
          probJoint X Yobs true false μ + probJoint X Yobs false true μ) ∧
      probJoint X Yobs true false μ + probJoint X Yobs false true μ = 276 / 1000 ∧
      0 < probImmunity YH μ := by
  classical
  have hP : IsProbabilityMeasure ex3μ := isProbabilityMeasure_discretePMFMeasure ex3PMF_nn (by
    simp only [Fintype.sum_prod_type, ex3PMF, ← Finset.mul_sum]; simp [ex3pU, ex3pZ]; norm_num)
  let Yobs := realizedOutcome ex3X ex3YG; let μU := discretePMFMeasure ex3pU
  let κId := discreteMarkovKernel fun a b : Bool ↦ if a == b then (1 : ℝ) else 0
  let κZ := discreteMarkovKernel ex3pZ
  let κY := discreteMarkovKernel fun uz : Bool × Bool ↦ ex3pY uz.1 uz.2
  have hpU_nn : ∀ u, 0 ≤ ex3pU u := fun u ↦ by cases u <;> norm_num [ex3pU]
  have hPU : IsProbabilityMeasure μU :=
    isProbabilityMeasure_discretePMFMeasure hpU_nn (by simp [ex3pU]; norm_num)
  have hKId : IsMarkovKernel κId := isMarkovKernel_discreteMarkovKernel
    (fun _ _ ↦ by split_ifs <;> norm_num) (fun u ↦ by cases u <;> simp)
  have hKZ : IsMarkovKernel κZ := isMarkovKernel_discreteMarkovKernel
    (fun x z ↦ by cases x <;> cases z <;> norm_num [ex3pZ])
    (fun x ↦ by cases x <;> simp [ex3pZ] <;> norm_num)
  have hKY : IsMarkovKernel κY := isMarkovKernel_discreteMarkovKernel
    (fun ⟨u, z⟩ y ↦ by cases u <;> cases z <;> cases y <;> norm_num [ex3pY, ex3Thresh])
    (fun ⟨u, z⟩ ↦ by cases u <;> cases z <;> simp [ex3pY])
  have hLift : IsMarkovKernel (liftOutcomeKernel κY) := by
    rw [liftOutcomeKernel_def]; infer_instance
  have hπ : IsBayesianInverse μU κId κId := isBayesianInverse_discrete hpU_nn hpU_nn
    (fun _ _ ↦ by split_ifs <;> norm_num) (fun u ↦ by cases u <;> simp)
    (fun _ _ ↦ by split_ifs <;> norm_num) (fun x ↦ by cases x <;> simp)
    (fun x ↦ by rw [Measure.bind_apply (measurableSet_singleton x) κId.measurable.aemeasurable,
      lintegral_fintype]; cases x <;> simp [κId]) (fun u x ↦ by cases u <;> cases x <;> simp)
  have hJoint : ex3μ.map (fun ω ↦ (((ex3X ω, ex3X ω), ex3Z ω), Yobs ω)) =
      ((μU ⊗ₘ κId) ⊗ₘ κZ.prodMkLeft Bool) ⊗ₘ liftOutcomeKernel κY := by
    refine measure_eq_of_singleton_eq fun (((u, x), z), y) ↦ ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), ← Measure.real,
      compProd_singleton, compProd_singleton, compProd_singleton, liftOutcomeKernel_apply,
      ex3μ, discretePMFMeasure_real ex3PMF_nn]
    simp only [ENNReal.toReal_mul, Fintype.sum_prod_type, Set.indicator_apply, Set.mem_preimage,
      Set.mem_singleton_iff, Prod.mk.injEq, ex3X, ex3Z, ex3Zp, Yobs, realizedOutcome_apply, ex3YG,
      ex3PMF, μU, κId, κZ, κY, discreteMarkovKernel_apply, discretePMFMeasure_singleton]
    simp_rw [ex3_pull]; cases u <;> cases x <;> cases z <;> cases y <;>
      simp [ex3pU, ex3pZ, ex3pY, ex3Thresh, ENNReal.toReal_ofReal'] <;> norm_num
  have hInterv (a : Bool) : ex3μ.map (ex3YH a) = latentFrontdoorLaw μU κZ κY a := by
    refine measure_eq_of_singleton_eq fun y ↦ ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), ← Measure.real,
      latentFrontdoorLaw_apply _ _ _ _ (measurableSet_singleton y), ex3μ,
      discretePMFMeasure_real ex3PMF_nn]
    simp_rw [lintegral_fintype]
    conv_rhs =>
      rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) (measure_ne_top _ _)]
      arg 2; ext u; rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    simp only [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
      ex3YH, ex3X, ex3Zp, ex3PMF, μU, κZ, κY, discreteMarkovKernel_apply,
      discretePMFMeasure_singleton, ENNReal.toReal_mul]
    simp_rw [ex3_pull_true]; cases a <;> cases y <;>
      simp [ex3pU, ex3pZ, ex3pY, ex3Thresh, ENNReal.toReal_ofReal'] <;> norm_num
  have hObs_map : ex3μ.map (fun ω ↦ (ex3X ω, ex3Z ω, Yobs ω)) = discretePMFMeasure ex3ObsPMF := by
    refine measure_eq_of_singleton_eq fun (x, z, y) ↦ ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), ← Measure.real,
      discretePMFMeasure_singleton, ex3μ, discretePMFMeasure_real ex3PMF_nn]
    simp only [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
      Prod.mk.injEq, ex3X, ex3Z, ex3Zp, Yobs, realizedOutcome_apply, ex3YG, ex3PMF, ← and_assoc]
    simp_rw [ex3_pull]; cases x <;> cases z <;> cases y <;>
      simp [ex3ObsPMF, ex3pU, ex3pZ, ex3pY, ex3Thresh, ENNReal.toReal_ofReal'] <;> norm_num
  have hObs_nn : ∀ p, 0 ≤ ex3ObsPMF p := fun ⟨x, z, y⟩ ↦ by
    cases x <;> cases z <;> cases y <;> norm_num [ex3ObsPMF, ex3pU, ex3pZ, ex3pY, ex3Thresh]
  have hObs_ev (P : Bool × Bool × Bool → Prop) : ex3μ.real {ω | P (ex3X ω, ex3Z ω, Yobs ω)} =
      ∑ p, ({p | P p} : Set _).indicator ex3ObsPMF p := by
    rw [show {ω | P (ex3X ω, ex3Z ω, Yobs ω)} = (fun ω ↦ (ex3X ω, ex3Z ω, Yobs ω)) ⁻¹'
        {p | P p} from rfl, Measure.real,
      ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hObs_map,
      ← Measure.real, discretePMFMeasure_real hObs_nn]
  have hX_r (x) := hObs_ev (fun p ↦ p.1 = x); have hY_r (y) := hObs_ev (fun p ↦ p.2.2 = y)
  have hXY_r (x y) := hObs_ev (fun p ↦ p.1 = x ∧ p.2.2 = y)
  have hZX_r (z x) := hObs_ev (fun p ↦ p.2.1 = z ∧ p.1 = x)
  have hXZ_r (x z) := hObs_ev (fun p ↦ p.1 = x ∧ p.2.1 = z)
  have hYZX_r (y x z) := hObs_ev (fun p ↦ p.2.2 = y ∧ p.1 = x ∧ p.2.1 = z)
  have hpX (a : Bool) : probObsX ex3X a ex3μ = ex3pU a := by
    rw [probObsX_def, hX_r]; cases a <;> simp [Fintype.sum_prod_type, Set.indicator_apply,
      ex3ObsPMF, ex3pU, ex3pZ, ex3pY, ex3Thresh] <;> norm_num
  have hPosXZ (x z : Bool) : ex3μ.real {ω | ex3X ω = x ∧ ex3Z ω = z} ≠ 0 := by
    rw [hXZ_r]; cases x <;> cases z <;> simp [Fintype.sum_prod_type, Set.indicator_apply,
      ex3ObsPMF, ex3pU, ex3pZ, ex3pY, ex3Thresh] <;> norm_num
  have hFD (a : Bool) : ex3μ.real {ω | ex3YH a ω = true} = frontdoorProb ex3μ ex3X ex3Z Yobs a :=
    q_interventional_eq_frontdoorProb ex3YH Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete Measurable.of_discrete (fun _ ↦ Measurable.of_discrete) hπ hJoint a
      (hInterv a) (by rw [hpX]; cases a <;> norm_num [ex3pU]) (fun xdot z _ _ ↦ hPosXZ xdot z)
  have hFD1 := (probYx_def ex3YH ex3μ).trans (hFD true)
  have hFD0 := (probYxp_def ex3YH ex3μ).trans (hFD false)
  obtain ⟨hxt, hxf, hzt, hzf, hy11, hy10, hy01, hy00, hj11, hj10, hj01, hj00, hyT, hct, hcf, hfd1,
      hfd0⟩ : probObsX ex3X true ex3μ = 3 / 5 ∧ probObsX ex3X false ex3μ = 2 / 5 ∧
      condEventProb {ω | ex3Z ω = true} {ω | ex3X ω = true} ex3μ = 3 / 4 ∧
      condEventProb {ω | ex3Z ω = true} {ω | ex3X ω = false} ex3μ = 2 / 5 ∧
      condEventProb {ω | Yobs ω = true} {ω | ex3X ω = true ∧ ex3Z ω = true} ex3μ = 4 / 5 ∧
      condEventProb {ω | Yobs ω = true} {ω | ex3X ω = true ∧ ex3Z ω = false} ex3μ = 2 / 5 ∧
      condEventProb {ω | Yobs ω = true} {ω | ex3X ω = false ∧ ex3Z ω = true} ex3μ = 3 / 10 ∧
      condEventProb {ω | Yobs ω = true} {ω | ex3X ω = false ∧ ex3Z ω = false} ex3μ = 1 / 5 ∧
      probJoint ex3X Yobs true true ex3μ = 42 / 100 ∧
      probJoint ex3X Yobs true false ex3μ = 18 / 100 ∧
      probJoint ex3X Yobs false true ex3μ = 96 / 1000 ∧
      probJoint ex3X Yobs false false ex3μ = 304 / 1000 ∧ probObsY Yobs true ex3μ = 516 / 1000 ∧
      condProb Yobs ex3X true true ex3μ = 7 / 10 ∧
      condProb Yobs ex3X true false ex3μ = 24 / 100 ∧
      frontdoorProb ex3μ ex3X ex3Z Yobs true = 53 / 100 ∧
      frontdoorProb ex3μ ex3X ex3Z Yobs false = 432 / 1000 := by
    simp only [condEventProb_def, probObsX_def, probJoint_def, probObsY_def, condProb_def,
      frontdoorProb_apply, Fintype.sum_bool, Set.inter_def, Set.mem_ofPred_eq, hX_r, hY_r, hXY_r,
      hZX_r, hXZ_r, hYZX_r, Fintype.sum_prod_type, Set.indicator_apply, ex3ObsPMF, ex3pU, ex3pZ,
      ex3pY, ex3Thresh]; norm_num
  have hyxG : probYx ex3YG ex3μ = 7 / 10 :=
    (probYx_eq_condProb_of_indepFun (ex3_indep true) rfl (by rw [hxt]; norm_num)).trans hct
  have hyxpG : probYxp ex3YG ex3μ = 24 / 100 :=
    (probYxp_eq_condProb_of_indepFun (ex3_indep false) rfl (by rw [hxf]; norm_num)).trans hcf
  have hnec_H_fail : ¬ (frontdoorProb ex3μ ex3X ex3Z Yobs true +
      frontdoorProb ex3μ ex3X ex3Z Yobs false ≤ 1 ∧ frontdoorProb ex3μ ex3X ex3Z Yobs true ≤
        probJoint ex3X Yobs true true ex3μ + probJoint ex3X Yobs false false ex3μ ∧
      frontdoorProb ex3μ ex3X ex3Z Yobs false ≤
        probJoint ex3X Yobs true false ex3μ + probJoint ex3X Yobs false true ex3μ) := by
    rw [hfd1, hfd0, hj11, hj10, hj01, hj00]; norm_num
  exact ⟨(Bool × Bool × Bool) × Fin 10, inferInstance, ex3μ, hP, ex3X, ex3Z, Yobs,
    ex3YG, ex3YH, rfl, rfl, ex3_indep, hxt, hzt, hzf, hy11, hy10, hy01, hy00, hj11, hj10, hj01,
    hj00, hyT, hyxG, hyxpG, by rw [nonImmunitySufficient_iff, hyxG, hyxpG, hyT]; norm_num,
    by rw [nonImmunityNecessary_iff, hyxG, hyxpG, hj11, hj10, hj01, hj00]; norm_num,
    hfd1, hfd0, hFD1, hFD0, by rw [hfd1, hfd0, hyT]; norm_num, hnec_H_fail,
    by rw [hj10, hj01]; norm_num, lt_of_le_of_ne (probImmunity_nonneg _ _) (Ne.symm fun h0 ↦
      hnec_H_fail (indirect_nonImmunity_necessary (Y_H := ex3YH) Measurable.of_discrete
        Measurable.of_discrete rfl hFD1 hFD0 h0))⟩

end Section3Example

section Section4Example

/-- Unconfounded data-generating probability model realizing `p(u) = 0.2`, `p(x | u) = 0.4`,
`p(x | u') = 0.2`, `p(y | x, u) = 0.9`, `p(y | x, u') = 0.8`, `p(y | x', u) = 0.2`, and
`p(y | x', u') = 0.7`: the counterfactual/observational bounds give `probImmunity ∈ [0.42, 0.60]`,
true sensitivity parameters `(m_x, M_x) = (4/5, 9/10)` and `(m_{x'}, M_{x'}) = (1/5, 7/10)` give
`[328/1000, 64/100] ⊂ (1/5, 65/100)`, and vacuous parameters `(0, 0)` and `(1, 1)` give the
observational-only bounds `[0, 672/1000]`. -/
theorem exSa_dgm :
    ∃ (μ : Measure ((Bool × Bool) × (Bool × Bool))) (_ : IsProbabilityMeasure μ)
      (X U : (Bool × Bool) × (Bool × Bool) → Bool) (Y : Bool → (Bool × Bool) × (Bool × Bool) → Bool)
      (Yobs : (Bool × Bool) × (Bool × Bool) → Bool) (hU : Measurable U),
      Measurable X ∧ Measurable (Y false) ∧ Measurable (Y true) ∧ Yobs = realizedOutcome X Y ∧
      (∀ a u, 0 < μ.real {ω | X ω = a ∧ U ω = u}) ∧
      IsUnconfounded X (Y false) (Y true) (MeasurableSpace.comap U inferInstance) hU.comap_le μ ∧
      μ.real {ω | U ω = true} = 1 / 5 ∧
      condEventProb {ω | X ω = true} {ω | U ω = true} μ = 2 / 5 ∧
      condEventProb {ω | X ω = true} {ω | U ω = false} μ = 1 / 5 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = true ∧ U ω = true} μ = 9 / 10 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = true ∧ U ω = false} μ = 4 / 5 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = false ∧ U ω = true} μ = 1 / 5 ∧
      condEventProb {ω | Yobs ω = true} {ω | X ω = false ∧ U ω = false} μ = 7 / 10 ∧
      probYx Y μ = 82 / 100 ∧ probYxp Y μ = 60 / 100 ∧
      probObsX X true μ = 24 / 100 ∧ probObsX X false μ = 76 / 100 ∧
      probJoint X Yobs true true μ = 20 / 100 ∧ probJoint X Yobs true false μ = 4 / 100 ∧
      probJoint X Yobs false true μ = 472 / 1000 ∧
      probJoint X Yobs false false μ = 288 / 1000 ∧ probObsY Yobs true μ = 672 / 1000 ∧
      condProb Yobs X true true μ = 5 / 6 ∧ condProb Yobs X false true μ = 1 / 6 ∧
      condProb Yobs X true false μ = 59 / 95 ∧ condProb Yobs X false false μ = 36 / 95 ∧
      immunityLower X Yobs Y μ = 42 / 100 ∧ immunityUpper Yobs Y μ = 60 / 100 ∧
      42 / 100 ≤ probImmunity Y μ ∧ probImmunity Y μ ≤ 60 / 100 ∧
      saMinY X Yobs U true μ = 4 / 5 ∧ saMaxY X Yobs U true μ = 9 / 10 ∧
      saMinY X Yobs U false μ = 1 / 5 ∧ saMaxY X Yobs U false μ = 7 / 10 ∧
      saImmunityLower X Yobs (4 / 5) (1 / 5) μ = 328 / 1000 ∧
      1 / 5 < saImmunityLower X Yobs (4 / 5) (1 / 5) μ ∧
      saImmunityUpper X Yobs (9 / 10) (7 / 10) μ = 64 / 100 ∧
      saImmunityUpper X Yobs (9 / 10) (7 / 10) μ < 65 / 100 ∧
      328 / 1000 ≤ probImmunity Y μ ∧ probImmunity Y μ ≤ 64 / 100 ∧
      saImmunityLower X Yobs 0 0 μ = 0 ∧ saImmunityUpper X Yobs 1 1 μ = 672 / 1000 := by
  let pXU : Bool → ℝ := fun u ↦ if u then 2 / 5 else 1 / 5
  let p1 : Bool → ℝ := fun u ↦ if u then 9 / 10 else 4 / 5
  let p0 : Bool → ℝ := fun u ↦ if u then 1 / 5 else 7 / 10
  let μ := discretePMFMeasure (dgm4W (1 / 5) pXU (wIndep p1 p0)); let R := realizedOutcome X4 Y4
  obtain ⟨hP, hUnc, hpos, hU, hXu, hYxu, hyx0, hyxp0, hX, hJ, hy, _⟩ := dgm4_facts (1 / 5)
    (by norm_num) (by norm_num) pXU p1 p0 (fun u ↦ by cases u <;> norm_num [pXU])
    (fun u ↦ by cases u <;> norm_num [pXU])
    (wIndep_nn (fun u ↦ by cases u <;> norm_num [p1]) (fun u ↦ by cases u <;> norm_num [p1])
      (fun u ↦ by cases u <;> norm_num [p0]) (fun u ↦ by cases u <;> norm_num [p0]))
    wIndep_sum wIndep_p1 wIndep_p0
  obtain ⟨h11, h10, h01, h00, hyx, hyxp, hXt, hXf, hj11, hj10, hj01, hj00, hyT, hyF⟩ :
      condEventProb {ω | R ω = true} {ω | X4 ω = true ∧ U4 ω = true} μ = 9 / 10 ∧
      condEventProb {ω | R ω = true} {ω | X4 ω = true ∧ U4 ω = false} μ = 4 / 5 ∧
      condEventProb {ω | R ω = true} {ω | X4 ω = false ∧ U4 ω = true} μ = 1 / 5 ∧
      condEventProb {ω | R ω = true} {ω | X4 ω = false ∧ U4 ω = false} μ = 7 / 10 ∧
      probYx Y4 μ = 82 / 100 ∧ probYxp Y4 μ = 60 / 100 ∧ probObsX X4 true μ = 24 / 100 ∧
      probObsX X4 false μ = 76 / 100 ∧ probJoint X4 R true true μ = 20 / 100 ∧
      probJoint X4 R true false μ = 4 / 100 ∧ probJoint X4 R false true μ = 472 / 1000 ∧
      probJoint X4 R false false μ = 288 / 1000 ∧ probObsY R true μ = 672 / 1000 ∧
      probObsY R false μ = 328 / 1000 := by
    simp only [μ, R, hYxu, hyx0, hyxp0, hX, hJ, hy, Fintype.sum_bool, wCond, pXU, p1, p0]; norm_num
  have hT := saMin_saMax_bool4 true (fun u ↦ hpos true u) h10 h11
  have hF := saMin_saMax_bool4 false (fun u ↦ hpos false u) h00 h01
  have hIL : immunityLower X4 R Y4 μ = 42 / 100 := by
    rw [immunityLower_def, hyx, hyxp, hj11, hj10, hj01, hj00]; norm_num
  have hIU : immunityUpper R Y4 μ = 60 / 100 := by
    rw [immunityUpper_def, hyx, hyxp, hyT]; norm_num
  have hSL : saImmunityLower X4 R (4 / 5) (1 / 5) μ = 328 / 1000 := by
    rw [saImmunityLower_def, hXt, hXf, hj10, hj00, hyF]; norm_num
  have hSU : saImmunityUpper X4 R (9 / 10) (7 / 10) μ = 64 / 100 := by
    rw [saImmunityUpper_def, hXt, hXf, hj11, hj01, hyT]; norm_num
  have himmL := immunityLower_le_probImmunity (X := X4) (Yobs := R) (Y := Y4) (μ := μ)
    Measurable.of_discrete Measurable.of_discrete (fun _ ↦ rfl)
  have himmU := probImmunity_le_immunityUpper (X := X4) (Yobs := R) (Y := Y4) (μ := μ)
    Measurable.of_discrete Measurable.of_discrete (fun _ ↦ rfl)
  have hsa := saImmunity_bounds_of_isUnconfounded (X := X4) (Y := Y4) (Yobs := R) (U := U4)
    (μ := μ) Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete rfl hUnc (by rw [hXt]; norm_num) (by rw [hXf]; norm_num)
    (fun a u _ ↦ (hpos a u).ne')
  rw [show min (4 / 5 : ℝ) (9 / 10) = 4 / 5 by norm_num,
    show max (4 / 5 : ℝ) (9 / 10) = 9 / 10 by norm_num] at hT
  rw [show min (7 / 10 : ℝ) (1 / 5) = 1 / 5 by norm_num,
    show max (7 / 10 : ℝ) (1 / 5) = 7 / 10 by norm_num] at hF
  rw [hT.1, hT.2, hF.1, hF.2, hSL, hSU] at hsa
  exact ⟨μ, hP, X4, U4, Y4, R, Measurable.of_discrete, Measurable.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, rfl, hpos, hUnc, hU,
    (hXu true).trans (by norm_num [pXU]), (hXu false).trans (by norm_num [pXU]), h11, h10, h01, h00,
    hyx, hyxp, hXt, hXf, hj11, hj10, hj01, hj00, hyT,
    by rw [condProb_def, hj11, hXt]; norm_num, by rw [condProb_def, hj10, hXt]; norm_num,
    by rw [condProb_def, hj01, hXf]; norm_num, by rw [condProb_def, hj00, hXf]; norm_num,
    hIL, hIU, by linarith, by linarith, hT.1, hT.2, hF.1, hF.2, hSL, by linarith, hSU,
    by linarith, hsa.1, hsa.2, by rw [saImmunityLower_def, hXt, hXf, hj10, hj00, hyF]; norm_num,
    by rw [saImmunityUpper_def, hXt, hXf, hj11, hj01, hyT]; norm_num⟩

private lemma exSa_marginals {Ω : Type*} [MeasurableSpace Ω] {X Yobs : Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs)
    (hj11 : probJoint X Yobs true true μ = 20 / 100)
    (hj10 : probJoint X Yobs true false μ = 4 / 100)
    (hj01 : probJoint X Yobs false true μ = 472 / 1000)
    (hj00 : probJoint X Yobs false false μ = 288 / 1000) :
    probObsX X true μ = 24 / 100 ∧ probObsX X false μ = 76 / 100 ∧
    probObsY Yobs true μ = 672 / 1000 ∧ probObsY Yobs false μ = 328 / 1000 ∧
    condProb Yobs X true true μ = 5 / 6 ∧ condProb Yobs X false true μ = 1 / 6 ∧
    condProb Yobs X true false μ = 59 / 95 ∧ condProb Yobs X false false μ = 36 / 95 := by
  have hXt : probObsX X true μ = 24 / 100 := by
    rw [probObsX_eq_probJoint_add true hX hYobs, hj11, hj10]; norm_num
  have hXf : probObsX X false μ = 76 / 100 := by
    rw [probObsX_eq_probJoint_add false hX hYobs, hj01, hj00]; norm_num
  have hyT : probObsY Yobs true μ = 672 / 1000 := by
    rw [probObsY_eq_probJoint_add true hX hYobs, hj11, hj01]; norm_num
  have hyF : probObsY Yobs false μ = 328 / 1000 := by
    rw [probObsY_eq_probJoint_add false hX hYobs, hj10, hj00]; norm_num
  refine ⟨hXt, hXf, hyT, hyF, ?_, ?_, ?_, ?_⟩ <;>
    simp only [condProb_def, hj11, hj10, hj01, hj00, hXt, hXf] <;> norm_num

/-- For any finite measure `μ` matching the given observational joint probabilities
`(20/100, 4/100, 472/1000, 288/1000)` (which automatically forces total mass `1` when `X` and
`Yobs` are measurable), any `m_x ≥ 7/10` with `0 ≤ m_{x'}` gives `1/5 < saImmunityLower`, and
any `M_{x'} ≤ 7/10` gives `saImmunityUpper < 65/100`. -/
theorem exSa_rough_sensitivity_bounds {Ω : Type*} [MeasurableSpace Ω] {X Yobs : Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs)
    (hj11 : probJoint X Yobs true true μ = 20 / 100)
    (hj10 : probJoint X Yobs true false μ = 4 / 100)
    (hj01 : probJoint X Yobs false true μ = 472 / 1000)
    (hj00 : probJoint X Yobs false false μ = 288 / 1000) :
    (∀ mx mxp, 7 / 10 ≤ mx → 0 ≤ mxp → 1 / 5 < saImmunityLower X Yobs mx mxp μ) ∧
    (∀ Mx Mxp, Mxp ≤ 7 / 10 → saImmunityUpper X Yobs Mx Mxp μ < 65 / 100) := by
  obtain ⟨hXt, hXf, _, _, _⟩ := exSa_marginals hX hYobs hj11 hj10 hj01 hj00
  refine ⟨fun mx mxp hmx _ ↦ ?_, fun Mx Mxp hMxp ↦ ?_⟩
  · rw [saImmunityLower_def, hXf, hj00]
    exact lt_max_of_lt_right (lt_max_of_lt_right (lt_max_of_lt_left (by linarith)))
  · rw [saImmunityUpper_def, hXt, hj01]
    exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))

/-- Analytical characterization of `saImmunityLower` for any finite measure `μ` and measurable
`X`, `Yobs` matching the observational joint probabilities `(20/100, 4/100, 472/1000, 288/1000)`:
for any `m_x ≤ 5/6` and `m_{x'} ≤ 59/95` (covering `[0, 5/6] × [0, 59/95]`), `saImmunityLower > 0`
iff `36/95 < m_x ∨ 1/6 < m_{x'}`; the lower-left region `m_x ≤ 36/95, m_{x'} ≤ 1/6` vanishes
identically, while the remaining three quadrants yield vertical (`76/100 * m_x - 288/1000`),
horizontal (`24/100 * m_{x'} - 4/100`), and linear slanted
(`76/100 * m_x + 24/100 * m_{x'} - 328/1000`) contours respectively. -/
theorem exSa_figBounds_lower {Ω : Type*} [MeasurableSpace Ω] {X Yobs : Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs)
    (hj11 : probJoint X Yobs true true μ = 20 / 100)
    (hj10 : probJoint X Yobs true false μ = 4 / 100)
    (hj01 : probJoint X Yobs false true μ = 472 / 1000)
    (hj00 : probJoint X Yobs false false μ = 288 / 1000) {mx mxp : ℝ}
    (hmx : mx ≤ 5 / 6) (hmxp : mxp ≤ 59 / 95) :
    (0 < saImmunityLower X Yobs mx mxp μ ↔ 36 / 95 < mx ∨ 1 / 6 < mxp) ∧
      (mx ≤ 36 / 95 → mxp ≤ 1 / 6 → saImmunityLower X Yobs mx mxp μ = 0) ∧
      (36 / 95 ≤ mx → mxp ≤ 1 / 6 →
        saImmunityLower X Yobs mx mxp μ = 76 / 100 * mx - 288 / 1000) ∧
      (mx ≤ 36 / 95 → 1 / 6 ≤ mxp →
        saImmunityLower X Yobs mx mxp μ = 24 / 100 * mxp - 4 / 100) ∧
      (36 / 95 ≤ mx → 1 / 6 ≤ mxp →
        saImmunityLower X Yobs mx mxp μ = 76 / 100 * mx + 24 / 100 * mxp - 328 / 1000) := by
  obtain ⟨hXt, hXf, _, hyF, hc11, hc01, hc10, hc00⟩ :=
    exSa_marginals hX hYobs hj11 hj10 hj01 hj00
  have hiff := saImmunityLower_pos_iff_condProb (μ := μ) (mx := mx) (mxp := mxp) hX hYobs
    (by rw [hXt]; norm_num) (by rw [hXf]; norm_num) (hc11 ▸ hmx) (hc10 ▸ hmxp)
  rw [hc00, hc01, hc11, hc10] at hiff
  have hpos : 0 < saImmunityLower X Yobs mx mxp μ ↔ 36 / 95 < mx ∨ 1 / 6 < mxp :=
    hiff.trans ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
      fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, hmx⟩) (fun h2 ↦ Or.inr ⟨h2, hmxp⟩)⟩
  refine ⟨hpos, fun h1 h2 ↦ le_antisymm ?_ (saImmunityLower_nonneg _ _ _ _ _),
    fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · by_contra hlt
    rcases hpos.mp (lt_of_not_ge (not_le_of_gt (lt_of_not_ge hlt))) with h | h <;> linarith
  all_goals rw [saImmunityLower_def, hXt, hXf, hj10, hj00, hyF]
  all_goals simp only [max_def]; split_ifs <;> linarith

/-- Analytical characterization of `saImmunityUpper` for any finite measure `μ` and measurable
`X`, `Yobs` matching the observational joint probabilities `(20/100, 4/100, 472/1000, 288/1000)`:
for any `5/6 ≤ M_x` and `59/95 ≤ M_{x'}` (covering `[5/6, 1] × [59/95, 1]`),
`saImmunityUpper < 672/1000` iff `M_{x'} < 5/6`; the upper plateau `5/6 ≤ M_{x'}` equals
`672/1000` identically, while `M_{x'} ≤ 5/6` yields horizontal contours
`472/1000 + (24/100) * M_{x'}`. -/
theorem exSa_figBounds_upper {Ω : Type*} [MeasurableSpace Ω] {X Yobs : Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs)
    (hj11 : probJoint X Yobs true true μ = 20 / 100)
    (hj10 : probJoint X Yobs true false μ = 4 / 100)
    (hj01 : probJoint X Yobs false true μ = 472 / 1000)
    (hj00 : probJoint X Yobs false false μ = 288 / 1000) {Mx Mxp : ℝ}
    (hMx : 5 / 6 ≤ Mx) (hMxp : 59 / 95 ≤ Mxp) :
    (saImmunityUpper X Yobs Mx Mxp μ < 672 / 1000 ↔ Mxp < 5 / 6) ∧
      (5 / 6 ≤ Mxp → saImmunityUpper X Yobs Mx Mxp μ = 672 / 1000) ∧
      (Mxp ≤ 5 / 6 → saImmunityUpper X Yobs Mx Mxp μ = 472 / 1000 + 24 / 100 * Mxp) := by
  obtain ⟨hXt, hXf, hyT, _, hc11, _, hc10, _⟩ := exSa_marginals hX hYobs hj11 hj10 hj01 hj00
  have hiff := saImmunityUpper_lt_probObsY_iff_possibleRegion (μ := μ) (Mx := Mx) (Mxp := Mxp) hX
    hYobs (by rw [hXt]; norm_num) (by rw [hXf]; norm_num) (hc11 ▸ hMx) (hc10 ▸ hMxp)
  rw [hyT, hc11, hc10] at hiff
  have hlt : saImmunityUpper X Yobs Mx Mxp μ < 672 / 1000 ↔ Mxp < 5 / 6 := by
    refine hiff.trans ⟨?_, fun h ↦ Or.inr ⟨hMxp, h⟩⟩
    rintro (⟨_, h1⟩ | ⟨_, h2⟩) <;> [linarith; exact h2]
  refine ⟨hlt, fun hge ↦ le_antisymm ?_ ?_, fun hle ↦ ?_⟩
  · simpa only [hyT] using saImmunityUpper_le_probObsY X Yobs Mx Mxp μ
  · by_contra hbad; have := hlt.mp (not_le.mp hbad); linarith
  · rw [saImmunityUpper_def, hXt, hXf, hj11, hj01, hyT]; simp only [min_def]; split_ifs <;> linarith

end Section4Example

section ContinuousConfounderWitness

open scoped NNReal

private noncomputable def μContHalf (hi : Bool) : Measure ℝ :=
  if hi then volume.restrict (Set.Ico (1 / 2 : ℝ) 1) else volume.restrict (Set.Ico (0 : ℝ) (1 / 2))
private lemma μContHalf_univ (hi : Bool) : μContHalf hi Set.univ = ENNReal.ofReal (1 / 2) := by
  cases hi
  · simp [μContHalf, Real.volume_Ico]
  · simp only [μContHalf, ↓reduceIte, Measure.restrict_apply .univ, Set.univ_inter, Real.volume_Ico]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
private instance instIsFiniteμContHalf (hi : Bool) : IsFiniteMeasure (μContHalf hi) :=
  ⟨by rw [μContHalf_univ]; exact ENNReal.ofReal_lt_top⟩
private lemma μContHalf_real_univ (hi : Bool) : (μContHalf hi).real Set.univ = 1 / 2 := by
  rw [Measure.real, μContHalf_univ, ENNReal.toReal_ofReal (by norm_num)]
private lemma μContHalf_ne_zero (hi : Bool) : μContHalf hi ≠ 0 := fun h0 ↦ by
  have h := μContHalf_real_univ hi; rw [h0] at h; norm_num at h
private lemma μContHalf_singleton (hi : Bool) (u : ℝ) : μContHalf hi {u} = 0 := by
  cases hi <;> exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
    zero_le
private lemma μContHalf_null_side (hi : Bool) :
    μContHalf hi (if hi then Set.Iio (1 / 2 : ℝ) else Set.Ici (1 / 2 : ℝ)) = 0 := by
  cases hi <;> simp only [μContHalf, Bool.false_eq_true, ↓reduceIte]
  · rw [Measure.restrict_apply measurableSet_Ici,
      show Set.Ici (1 / 2 : ℝ) ∩ Set.Ico 0 (1 / 2) = ∅ by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico, Set.mem_empty_iff_false,
          iff_false, not_and]; exact fun _ _ ↦ by linarith, measure_empty]
  · rw [Measure.restrict_apply measurableSet_Iio,
      show Set.Iio (1 / 2 : ℝ) ∩ Set.Ico (1 / 2) 1 = ∅ by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico, Set.mem_empty_iff_false,
          iff_false, not_and]; exact fun _ _ ↦ by linarith, measure_empty]
private lemma μContHalf_real_eq_zero (hi : Bool) {S : Set ℝ}
    (hS : S ⊆ if hi then Set.Iio (1 / 2 : ℝ) else Set.Ici (1 / 2 : ℝ)) :
    (μContHalf hi).real S = 0 := by
  rw [Measure.real, measure_mono_null hS (μContHalf_null_side hi), ENNReal.toReal_zero]
private lemma μContHalf_real_eq_of_subset (hi : Bool) {A B : Set ℝ} (hAB : A ⊆ B)
    (hdiff : B \ A ⊆ if hi then Set.Iio (1 / 2 : ℝ) else Set.Ici (1 / 2 : ℝ)) :
    (μContHalf hi).real A = (μContHalf hi).real B := by
  classical
  rw [Measure.real, Measure.real]; congr 1
  refine le_antisymm (measure_mono hAB) ?_
  have hm0 : μContHalf hi (B \ A) = 0 := measure_mono_null hdiff (μContHalf_null_side hi)
  exact le_trans (measure_mono (s := B) (t := A ∪ B \ A)
    fun x hx ↦ if h : x ∈ A then Or.inl h else Or.inr ⟨hx, h⟩)
    ((measure_union_le _ _).trans (by rw [hm0, add_zero]))
private noncomputable def wXCont : Bool → Bool → ℝ≥0 := fun hi x ↦
  if hi then (if x then 3 / 4 else 1 / 4) else (if x then 1 / 4 else 3 / 4)
private noncomputable def wBCont : Bool → Bool → ℝ≥0 := fun hi b ↦
  if hi then 1 / 2 else (if b then 3 / 4 else 1 / 4)
private lemma wXCont_sum (hi : Bool) : ∑ x : Bool, (wXCont hi x : ℝ) = 1 := by
  cases hi <;> simp [wXCont] <;> norm_num
private lemma wBCont_sum (hi : Bool) : ∑ b : Bool, (wBCont hi b : ℝ) = 1 := by
  cases hi <;> simp [wBCont]; norm_num
private lemma wXCont_pos (hi x : Bool) : (wXCont hi x : ℝ≥0∞) ≠ 0 := by
  cases hi <;> cases x <;> simp [wXCont]
private noncomputable def μContTerm (hi x b : Bool) : Measure (ℝ × Bool × Bool) :=
  ((wXCont hi x * wBCont hi b : ℝ≥0) : ℝ≥0∞) •
    (μContHalf hi).prod ((Measure.dirac x).prod (Measure.dirac b))
private noncomputable def μCont : Measure (ℝ × Bool × Bool) :=
  ∑ hi : Bool, ∑ x : Bool, ∑ b : Bool, μContTerm hi x b
private lemma μContTerm_apply (hi x b : Bool) {S : Set (ℝ × Bool × Bool)} (hS : MeasurableSet S) :
    μContTerm hi x b S =
      ((wXCont hi x * wBCont hi b : ℝ≥0) : ℝ≥0∞) * μContHalf hi {u | (u, x, b) ∈ S} := by
  rw [μContTerm, smul_apply, smul_eq_mul, Measure.prod_apply hS]; congr 1
  have hinner (u : ℝ) : ((Measure.dirac x).prod (Measure.dirac b)) (Prod.mk u ⁻¹' S) =
      {u' | (u', x, b) ∈ S}.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
    classical
    rw [Measure.prod_apply (measurable_prodMk_left hS), lintegral_dirac,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]
    by_cases hu : (u, x, b) ∈ S <;> simp [hu]
  simp_rw [hinner]; exact lintegral_indicator_one ((measurable_id.prodMk measurable_const) hS)
private lemma μCont_apply {S : Set (ℝ × Bool × Bool)} (hS : MeasurableSet S) :
    μCont S = ∑ hi : Bool, ∑ x : Bool, ∑ b : Bool,
      ((wXCont hi x * wBCont hi b : ℝ≥0) : ℝ≥0∞) * μContHalf hi {u | (u, x, b) ∈ S} := by
  simp only [μCont, measure_finset_sum_apply]
  exact Finset.sum_congr rfl fun hi _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun b _ ↦ μContTerm_apply hi x b hS
private lemma μCont_real {S : Set (ℝ × Bool × Bool)} (hS : MeasurableSet S) :
    μCont.real S = ∑ hi : Bool, ∑ x : Bool, ∑ b : Bool,
      (wXCont hi x : ℝ) * (wBCont hi b : ℝ) * (μContHalf hi).real {u | (u, x, b) ∈ S} := by
  have hnt (hi x b : Bool) : ((wXCont hi x * wBCont hi b : ℝ≥0) : ℝ≥0∞) *
      μContHalf hi {u | (u, x, b) ∈ S} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  rw [Measure.real, μCont_apply hS]
  simp_rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
      ENNReal.sum_ne_top.mpr fun _ _ ↦ hnt _ _ _,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ hnt _ _ _,
    ENNReal.toReal_sum fun _ _ ↦ hnt _ _ _, ENNReal.toReal_mul, ENNReal.coe_toReal,
    NNReal.coe_mul, Measure.real]
private instance instIsProbμCont : IsProbabilityMeasure μCont := by
  have hnt : μCont Set.univ ≠ ⊤ := by
    rw [μCont_apply .univ]; exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
      ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have hreal : μCont.real Set.univ = 1 := by
    rw [μCont_real .univ]
    simp only [Set.mem_univ, Set.ofPred_true, μContHalf_real_univ, Fintype.sum_bool, wXCont,
      wBCont]; norm_num
  exact ⟨by rw [← ENNReal.ofReal_toReal hnt, ← Measure.real, hreal, ENNReal.ofReal_one]⟩

private def UCont : ℝ × Bool × Bool → ℝ := Prod.fst
private def XCont : ℝ × Bool × Bool → Bool := fun p ↦ p.2.1
private def UBCont : ℝ × Bool × Bool → ℝ × Bool := fun p ↦ (p.1, p.2.2)
private noncomputable def YCont : Bool → ℝ × Bool × Bool → Bool :=
  fun a p ↦ if p.1 < 1 / 2 then p.2.2 else (if a then true else p.2.2)
private lemma mUCont : Measurable UCont := measurable_fst
private lemma mXCont : Measurable XCont := measurable_fst.comp measurable_snd
private lemma mUBCont : Measurable UBCont :=
  measurable_fst.prodMk (measurable_snd.comp measurable_snd)
private lemma mYCont (a : Bool) : Measurable (YCont a) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    (measurable_snd.comp measurable_snd)
    (by cases a <;> [exact measurable_snd.comp measurable_snd; exact measurable_const])

private lemma μCont_real_ub_side (hi : Bool) {T : Set (ℝ × Bool)} (hT : MeasurableSet T) :
    μCont.real (UBCont ⁻¹' T ∩ (if hi then {p : ℝ × Bool × Bool | 1 / 2 ≤ p.1}
        else {p : ℝ × Bool × Bool | p.1 < 1 / 2})) =
      ∑ b : Bool, (wBCont hi b : ℝ) * (μContHalf hi).real {u | (u, b) ∈ T} := by
  have hS : MeasurableSet (UBCont ⁻¹' T ∩ (if hi then {p : ℝ × Bool × Bool | 1 / 2 ≤ p.1}
      else {p : ℝ × Bool × Bool | p.1 < 1 / 2})) :=
    (mUBCont hT).inter (by cases hi <;> [exact measurableSet_lt measurable_fst measurable_const;
      exact measurableSet_le measurable_const measurable_fst])
  rw [μCont_real hS, Fintype.sum_bool]; cases hi
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hz x b : (μContHalf true).real {u | (u, x, b) ∈ UBCont ⁻¹' T ∩
        {p : ℝ × Bool × Bool | p.1 < 1 / 2}} = 0 := μContHalf_real_eq_zero true fun _ h ↦ h.2
    have he x b : (μContHalf false).real {u | (u, x, b) ∈ UBCont ⁻¹' T ∩
        {p : ℝ × Bool × Bool | p.1 < 1 / 2}} = (μContHalf false).real {u | (u, b) ∈ T} :=
      μContHalf_real_eq_of_subset false (fun _ h ↦ h.1)
        fun _ ⟨h1, h2⟩ ↦ not_lt.mp fun hlt ↦ h2 ⟨h1, hlt⟩
    simp_rw [hz, he, mul_zero, Finset.sum_const_zero, zero_add]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hxb := wXCont_sum false; simp only [Fintype.sum_bool] at hxb ⊢
    rw [mul_assoc, mul_assoc, ← add_mul, hxb, one_mul]
  · simp only [↓reduceIte]
    have hz x b : (μContHalf false).real {u | (u, x, b) ∈ UBCont ⁻¹' T ∩
        {p : ℝ × Bool × Bool | 1 / 2 ≤ p.1}} = 0 := μContHalf_real_eq_zero false fun _ h ↦ h.2
    have he x b : (μContHalf true).real {u | (u, x, b) ∈ UBCont ⁻¹' T ∩
        {p : ℝ × Bool × Bool | 1 / 2 ≤ p.1}} = (μContHalf true).real {u | (u, b) ∈ T} :=
      μContHalf_real_eq_of_subset true (fun _ h ↦ h.1)
        fun _ ⟨h1, h2⟩ ↦ not_le.mp fun hge ↦ h2 ⟨h1, hge⟩
    simp_rw [hz, he, mul_zero, Finset.sum_const_zero, add_zero]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hxb := wXCont_sum true; simp only [Fintype.sum_bool] at hxb ⊢
    rw [mul_assoc, mul_assoc, ← add_mul, hxb, one_mul]

private lemma μCont_condIndepFun (a : Bool) : XCont ⟂ᵢ[UCont, mUCont; μCont] YCont a := by
  classical
  have hmU_UB : MeasurableSpace.comap UCont inferInstance ≤
      MeasurableSpace.comap UBCont inferInstance := by
    rw [show UCont = Prod.fst ∘ UBCont from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hmY_UB : MeasurableSpace.comap (YCont a) inferInstance ≤
      MeasurableSpace.comap UBCont inferInstance := by
    rw [show YCont a = (fun q : ℝ × Bool ↦
        if q.1 < 1 / 2 then q.2 else (if a then true else q.2)) ∘ UBCont from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.ite (measurableSet_lt measurable_fst
      measurable_const) measurable_snd (by cases a <;> [exact measurable_snd;
        exact measurable_const])).comap_le
  rw [condIndepFun_iff_condIndep]
  refine condIndep_of_condIndep_of_le_right (CondIndep.symm ?_) hmY_UB
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq (μ := μCont)
    mUBCont.comap_le mUCont.comap_le mXCont.comap_le ?_
  rintro H ⟨A, _, rfl⟩
  let cF : ℝ := ∑ x : Bool, (wXCont false x : ℝ) * if x ∈ A then 1 else 0
  let cT : ℝ := ∑ x : Bool, (wXCont true x : ℝ) * if x ∈ A then 1 else 0
  let g : ℝ × Bool × Bool → ℝ := fun p ↦ if p.1 < 1 / 2 then cF else cT
  have hg_m : Measurable[MeasurableSpace.comap UCont inferInstance] g :=
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const).comp (comap_measurable UCont)
  have hg_int : Integrable g μCont := Integrable.mono' (integrable_const (max |cF| |cT|))
    (hg_m.mono mUCont.comap_le le_rfl).stronglyMeasurable.aestronglyMeasurable
    (.of_forall fun p ↦ by
      dsimp only [g]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])
  have hind_m : MeasurableSet (XCont ⁻¹' A) := mXCont MeasurableSet.of_discrete
  have h1 : g =ᵐ[μCont] μCont[(XCont ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap UBCont inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq mUBCont.comap_le
      (Integrable.indicator (integrable_const 1) hind_m) (fun _ _ _ ↦ hg_int.integrableOn)
      ?_ (hg_m.mono hmU_UB le_rfl).stronglyMeasurable.aestronglyMeasurable
    rintro S ⟨T, hT, rfl⟩ _
    let S' := UBCont ⁻¹' T; have hS' : MeasurableSet S' := mUBCont hT
    have hlt_m : MeasurableSet {p : ℝ × Bool × Bool | p.1 < 1 / 2} :=
      measurableSet_lt measurable_fst measurable_const
    have hge_m : MeasurableSet {p : ℝ × Bool × Bool | 1 / 2 ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    have hLHS : ∫ p in S', g p ∂μCont = cF * μCont.real (S' ∩ {p | p.1 < 1 / 2}) +
        cT * μCont.real (S' ∩ {p | 1 / 2 ≤ p.1}) := by
      have hpart : S' = (S' ∩ {p | p.1 < 1 / 2}) ∪ (S' ∩ {p | 1 / 2 ≤ p.1}) := by
        ext p; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun hp ↦ if h : p.1 < 1 / 2 then .inl ⟨hp, h⟩ else .inr ⟨hp, not_lt.mp h⟩,
          fun h ↦ h.elim And.left And.left⟩
      have hdisj : Disjoint (S' ∩ {p | p.1 < 1 / 2}) (S' ∩ {p | 1 / 2 ≤ p.1}) :=
        Set.disjoint_left.mpr fun _ ⟨_, (h1 : _ < _)⟩ ⟨_, (h2 : _ ≤ _)⟩ ↦ not_lt.mpr h2 h1
      conv_lhs => rw [hpart]
      rw [setIntegral_union hdisj (hS'.inter hge_m) hg_int.integrableOn hg_int.integrableOn,
        setIntegral_congr_fun (hS'.inter hlt_m)
          (fun _ ⟨_, (hp : _ < _)⟩ ↦ show g _ = cF from ite_eq_left_of_eq_true _ _ (eq_true hp)),
        setIntegral_congr_fun (hS'.inter hge_m) (fun _ ⟨_, (hp : _ ≤ _)⟩ ↦
          show g _ = cT from ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hp))),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm _ cF,
        mul_comm _ cT]
    have hRHS : ∫ p in S', (XCont ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) p ∂μCont =
        μCont.real (S' ∩ XCont ⁻¹' A) := by
      rw [setIntegral_indicator hind_m, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    have hSA : μCont.real (S' ∩ XCont ⁻¹' A) =
        cF * ∑ b : Bool, (wBCont false b : ℝ) * (μContHalf false).real {u | (u, b) ∈ T} +
        cT * ∑ b : Bool, (wBCont true b : ℝ) * (μContHalf true).real {u | (u, b) ∈ T} := by
      rw [μCont_real (hS'.inter hind_m)]
      have hm (hi x b : Bool) : (μContHalf hi).real {u | (u, x, b) ∈ S' ∩ XCont ⁻¹' A} =
          (if x ∈ A then 1 else 0) * (μContHalf hi).real {u | (u, b) ∈ T} := by
        by_cases hx : x ∈ A <;> simp [S', UBCont, XCont, hx]
      simp_rw [hm]; dsimp only [cF, cT]; simp_rw [Fintype.sum_bool]; ring
    rw [hLHS, hRHS, hSA]; simpa using congrArg₂ (· + ·)
      (congrArg (cF * ·) (μCont_real_ub_side false hT))
      (congrArg (cT * ·) (μCont_real_ub_side true hT))
  have h2 : μCont[(XCont ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap UCont inferInstance] =ᵐ[μCont] g :=
    (condExp_condExp_of_le (μ := μCont) hmU_UB mUBCont.comap_le).symm.trans <| by
      have hc := condExp_congr_ae (m := MeasurableSpace.comap UCont inferInstance) h1.symm
      rwa [condExp_of_stronglyMeasurable mUCont.comap_le hg_m.stronglyMeasurable hg_int] at hc
  rw [sup_of_le_left hmU_UB]; exact h1.symm.trans h2.symm

private lemma νCont_arm_apply (a : Bool) {S : Set ℝ} (hS : MeasurableSet S) :
    ((μCont.restrict {ω | XCont ω = a}).map UCont) S =
      (wXCont false a : ℝ≥0∞) * μContHalf false S +
        (wXCont true a : ℝ≥0∞) * μContHalf true S := by
  have hmX : MeasurableSet {ω | XCont ω = a} := mXCont (.singleton a)
  rw [Measure.map_apply mUCont hS, Measure.restrict_apply (mUCont hS),
    μCont_apply ((mUCont hS).inter hmX), Fintype.sum_bool]
  have hrow (hi : Bool) : ∑ x : Bool, ∑ b : Bool,
      ((wXCont hi x * wBCont hi b : ℝ≥0) : ℝ≥0∞) *
        μContHalf hi {u | (u, x, b) ∈ UCont ⁻¹' S ∩ {ω | XCont ω = a}} =
      (wXCont hi a : ℝ≥0∞) * μContHalf hi S := by
    have hsplit x b : {u | (u, x, b) ∈ UCont ⁻¹' S ∩ {ω | XCont ω = a}} =
        if x = a then S else ∅ := by
      by_cases hx : x = a <;> ext u <;> simp [UCont, XCont, hx]
    simp_rw [hsplit, Fintype.sum_bool]
    have hsum : (wBCont hi true : ℝ≥0∞) + (wBCont hi false : ℝ≥0∞) = 1 := by
      have h1 := wBCont_sum hi; simp only [Fintype.sum_bool] at h1
      rw [← ENNReal.coe_add, ← ENNReal.coe_one]; congr 1
      exact NNReal.coe_injective (by simpa using h1)
    cases a <;> simp [ENNReal.coe_mul, mul_assoc, ← mul_add, ← add_mul, hsum]
  rw [hrow false, hrow true, add_comm]

private lemma νCont_outcome_real (a : Bool) {S : Set ℝ} (hS : MeasurableSet S) :
    ((μCont.restrict {ω | XCont ω = a ∧ realizedOutcome XCont YCont ω = true}).map UCont).real S =
      (wXCont false a : ℝ) * (3 / 4 : ℝ) * (μContHalf false).real S +
        (wXCont true a : ℝ) * (if a then (1 : ℝ) else 1 / 2) * (μContHalf true).real S := by
  have hmR : MeasurableSet ((realizedOutcome XCont YCont) ⁻¹' {true}) :=
    (mXCont.realizedOutcome (mYCont false) (mYCont true)) (.singleton true)
  have hmS : MeasurableSet {ω | XCont ω = a ∧ realizedOutcome XCont YCont ω = true} :=
    (mXCont (.singleton a)).inter hmR
  rw [Measure.real, Measure.map_apply mUCont hS, Measure.restrict_apply (mUCont hS),
    ← Measure.real, μCont_real ((mUCont hS).inter hmS), Fintype.sum_bool]
  have hrowF : ∑ x : Bool, ∑ b : Bool, (wXCont false x : ℝ) * (wBCont false b : ℝ) *
      (μContHalf false).real {u | (u, x, b) ∈ UCont ⁻¹' S ∩
        {ω | XCont ω = a ∧ realizedOutcome XCont YCont ω = true}} =
      (wXCont false a : ℝ) * (3 / 4 : ℝ) * (μContHalf false).real S := by
    have hm (x b : Bool) : (μContHalf false).real {u | (u, x, b) ∈ UCont ⁻¹' S ∩
        {ω | XCont ω = a ∧ realizedOutcome XCont YCont ω = true}} =
        if x = a ∧ b = true then (μContHalf false).real S else 0 := by
      by_cases h : x = a ∧ b = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        refine μContHalf_real_eq_of_subset false (fun _ p ↦ p.1) fun u ⟨h1, h2⟩ ↦ ?_
        by_contra hlt; simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ici, not_le] at hlt
        exact h2 ⟨h1, h.1, by
          simp only [realizedOutcome_apply, XCont, YCont, h.1, h.2]
          split_ifs <;> rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        by_cases hx : x = a
        · have hb : b = false := by cases b <;> simp_all
          refine μContHalf_real_eq_zero false fun u ⟨_, _, hr⟩ ↦ ?_
          by_contra hlt; simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ici, not_le] at hlt
          simp only [realizedOutcome_apply, XCont, YCont, hx, hb] at hr
          split_ifs at hr
        · simp [hx, UCont, XCont]
    simp_rw [hm, Fintype.sum_bool]; cases a <;> simp [wBCont]
  have hrowT : ∑ x : Bool, ∑ b : Bool, (wXCont true x : ℝ) * (wBCont true b : ℝ) *
      (μContHalf true).real {u | (u, x, b) ∈ UCont ⁻¹' S ∩
        {ω | XCont ω = a ∧ realizedOutcome XCont YCont ω = true}} =
      (wXCont true a : ℝ) * (if a then (1 : ℝ) else 1 / 2) * (μContHalf true).real S := by
    have hm (x b : Bool) : (μContHalf true).real {u | (u, x, b) ∈ UCont ⁻¹' S ∩
        {ω | XCont ω = a ∧ realizedOutcome XCont YCont ω = true}} =
        if x = a ∧ (a = true ∨ b = true) then (μContHalf true).real S else 0 := by
      by_cases h : x = a ∧ (a = true ∨ b = true)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        refine μContHalf_real_eq_of_subset true (fun _ p ↦ p.1) fun u ⟨h1, h2⟩ ↦ ?_
        by_contra hge; simp only [↓reduceIte, Set.mem_Iio, not_lt] at hge
        apply h2; refine ⟨h1, h.1, ?_⟩
        simp only [realizedOutcome_apply, XCont, YCont, h.1]; split_ifs <;> simp_all; linarith
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        by_cases hx : x = a
        · have ha : a = false := by cases a <;> simp_all
          have hb : b = false := by cases b <;> simp_all
          refine μContHalf_real_eq_zero true fun u ⟨_, _, hr⟩ ↦ ?_
          exfalso; revert hr; simp [hx, ha, hb, realizedOutcome_apply, XCont, YCont]
        · simp [hx, UCont, XCont]
    simp_rw [hm, Fintype.sum_bool]; cases a <;> simp [wBCont]; ring
  rw [hrowF, hrowT, add_comm]

private lemma μCont_essBounds (a : Bool) :
    saEssMinY XCont (realizedOutcome XCont YCont) UCont a μCont =
        (if a then 3 / 4 else 1 / 2) ∧
      saEssMaxY XCont (realizedOutcome XCont YCont) UCont a μCont =
        (if a then 1 else 3 / 4) := by
  let νa := (μCont.restrict {ω | XCont ω = a}).map UCont
  let qF : ℝ := 3 / 4; let qT : ℝ := if a then 1 else 1 / 2
  let q : ℝ → ℝ := fun u ↦ if u < 1 / 2 then qF else qT
  have ha_pos : probObsX XCont a μCont ≠ 0 := by
    rw [probObsX_def, μCont_real (show MeasurableSet {ω | XCont ω = a} from mXCont (.singleton a))]
    cases a <;> simp [XCont, μContHalf_real_univ, wXCont, wBCont] <;> norm_num
  have : NeZero (μContHalf false) := ⟨μContHalf_ne_zero false⟩
  have : NeZero (μContHalf true) := ⟨μContHalf_ne_zero true⟩
  have : NeZero νa := ⟨fun h0 ↦ ha_pos <| by
    rw [probObsX_def, Measure.real, show μCont {ω | XCont ω = a} = νa Set.univ by
      rw [Measure.map_apply mUCont .univ, Set.preimage_univ, Measure.restrict_apply .univ,
        Set.univ_inter], h0]; simp⟩
  have hAC (hi : Bool) : μContHalf hi ≪ νa := by
    intro S hS0; have hTm : νa (toMeasurable νa S) = 0 := by rwa [measure_toMeasurable]
    rw [νCont_arm_apply a (measurableSet_toMeasurable νa S), add_eq_zero] at hTm
    exact measure_mono_null (subset_toMeasurable νa S) <| by
      cases hi
      · exact (mul_eq_zero.mp hTm.1).resolve_left (wXCont_pos false a)
      · exact (mul_eq_zero.mp hTm.2).resolve_left (wXCont_pos true a)
  have hInt_f : Integrable (saCondProbU XCont (realizedOutcome XCont YCont) UCont a μCont) νa := by
    rw [show saCondProbU XCont (realizedOutcome XCont YCont) UCont a μCont = fun u ↦
        (((μCont.restrict {ω | XCont ω = a ∧ realizedOutcome XCont YCont ω = true}).map
          UCont).rnDeriv νa u).toReal from funext fun u ↦ saCondProbU_def _ _ _ _ _ u]
    exact integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
  have hq_m : Measurable q := Measurable.ite
    (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  have hq_01 : ∀ u, 0 ≤ q u ∧ q u ≤ 1 := fun u ↦ by
    dsimp only [q, qF, qT]; split_ifs <;> cases a <;> norm_num
  have hInt_q : Integrable q νa := Integrable.mono' (integrable_const (1 : ℝ))
    hq_m.aestronglyMeasurable (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hq_01 u).1], (hq_01 u).2⟩)
  have hle : (μCont.restrict {ω | XCont ω = a ∧ realizedOutcome XCont YCont ω = true}).map UCont ≤
      νa := Measure.map_mono (Measure.restrict_mono
    (s := {ω | XCont ω = a ∧ realizedOutcome XCont YCont ω = true})
    (s' := {ω | XCont ω = a}) (fun _ h ↦ h.1) le_rfl) mUCont
  have hf_eq_q : saCondProbU XCont (realizedOutcome XCont YCont) UCont a μCont =ᵐ[νa] q := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ q hInt_f hInt_q fun S hS _ ↦ ?_
    have h1 : ∫ u in S, saCondProbU XCont (realizedOutcome XCont YCont) UCont a μCont u ∂νa =
        ((μCont.restrict {ω | XCont ω = a ∧ realizedOutcome XCont YCont ω = true}).map
          UCont).real S := by
      simpa [saCondProbU_def] using
        Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le hle) S
    have hF_split : νa.real (S ∩ Set.Iio (1 / 2)) =
        (wXCont false a : ℝ) * (μContHalf false).real S := by
      have h0 : μContHalf true (S ∩ Set.Iio (1 / 2)) = 0 :=
        measure_mono_null Set.inter_subset_right (by simpa using μContHalf_null_side true)
      rw [Measure.real, νCont_arm_apply a (hS.inter measurableSet_Iio), h0, mul_zero, add_zero,
        ENNReal.toReal_mul, ENNReal.coe_toReal, ← Measure.real]
      congr 1; exact μContHalf_real_eq_of_subset false Set.inter_subset_left
        fun _ h ↦ not_lt.mp fun hlt ↦ h.2 ⟨h.1, hlt⟩
    have hT_split : νa.real (S ∩ Set.Ici (1 / 2)) =
        (wXCont true a : ℝ) * (μContHalf true).real S := by
      have h0 : μContHalf false (S ∩ Set.Ici (1 / 2)) = 0 :=
        measure_mono_null Set.inter_subset_right (by simpa using μContHalf_null_side false)
      rw [Measure.real, νCont_arm_apply a (hS.inter measurableSet_Ici), h0, mul_zero, zero_add,
        ENNReal.toReal_mul, ENNReal.coe_toReal, ← Measure.real]
      congr 1; exact μContHalf_real_eq_of_subset true Set.inter_subset_left
        fun _ h ↦ not_le.mp fun hge ↦ h.2 ⟨h.1, hge⟩
    have h2 : ∫ u in S, q u ∂νa = qF * νa.real (S ∩ Set.Iio (1 / 2)) +
        qT * νa.real (S ∩ Set.Ici (1 / 2)) := by
      have hpart : S = (S ∩ Set.Iio (1 / 2)) ∪ (S ∩ Set.Ici (1 / 2)) := by
        ext u; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici]
        exact ⟨fun hu ↦ if h : u < 1 / 2 then .inl ⟨hu, h⟩ else .inr ⟨hu, not_lt.mp h⟩,
          fun h ↦ h.elim And.left And.left⟩
      have hdisj : Disjoint (S ∩ Set.Iio (1 / 2)) (S ∩ Set.Ici (1 / 2)) :=
        Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ not_lt.mpr h2 h1
      conv_lhs => rw [hpart]
      rw [setIntegral_union hdisj (hS.inter measurableSet_Ici) hInt_q.integrableOn
          hInt_q.integrableOn,
        setIntegral_congr_fun (hS.inter measurableSet_Iio)
          (fun _ ⟨_, hu⟩ ↦ show q _ = qF from ite_eq_left_of_eq_true _ _ (eq_true hu)),
        setIntegral_congr_fun (hS.inter measurableSet_Ici) (fun _ ⟨_, hu⟩ ↦
          show q _ = qT from ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hu))),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm _ qF,
        mul_comm _ qT]
    rw [h1, h2, hF_split, hT_split, νCont_outcome_real a hS]; ring
  have hqF_ae : q =ᵐ[μContHalf false] fun _ ↦ qF := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (s := {u | ¬q u = qF}) (t := Set.Ici (1 / 2))
      (fun u hu ↦ by by_contra hlt; exact hu (ite_eq_left_of_eq_true _ _ (eq_true (not_le.mp hlt))))
      (by simpa using μContHalf_null_side false)
  have hqT_ae : q =ᵐ[μContHalf true] fun _ ↦ qT := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (s := {u | ¬q u = qT}) (t := Set.Iio (1 / 2))
      (fun u hu ↦ by by_contra hge; exact hu (ite_eq_right_of_eq_false _ _ (eq_false hge)))
      (by simpa using μContHalf_null_side true)
  have hmin : essInf q νa = min qF qT := by
    have hcob (μ' : Measure ℝ) [NeZero μ'] : Filter.IsCoboundedUnder (· ≥ ·) (ae μ') q :=
      Filter.isCoboundedUnder_ge_of_eventually_le _ (.of_forall fun u ↦ (hq_01 u).2)
    have hbdd :=
      Filter.isBoundedUnder_of_eventually_ge (.of_forall fun u ↦ (hq_01 u).1) (f := ae νa)
    refine le_antisymm (le_min
      ((essInf_antitone_measure (hAC false) hbdd (hcob _)).trans_eq
        ((essInf_congr_ae hqF_ae).trans (essInf_const qF (μContHalf_ne_zero false))))
      ((essInf_antitone_measure (hAC true) hbdd (hcob _)).trans_eq
        ((essInf_congr_ae hqT_ae).trans (essInf_const qT (μContHalf_ne_zero true)))))
      (le_essInf_of_ae_le (min qF qT) (.of_forall fun u ↦ by
        dsimp only [q]; split_ifs <;> [exact min_le_left _ _; exact min_le_right _ _]) (hcob _))
  have hmax : essSup q νa = max qF qT := by
    have hcob (μ' : Measure ℝ) [NeZero μ'] : Filter.IsCoboundedUnder (· ≤ ·) (ae μ') q :=
      Filter.isCoboundedUnder_le_of_le _ fun u ↦ (hq_01 u).1
    have hbdd :=
      Filter.isBoundedUnder_of_eventually_le (.of_forall fun u ↦ (hq_01 u).2) (f := ae νa)
    refine le_antisymm (essSup_le_of_ae_le (max qF qT) (.of_forall fun u ↦ by
        dsimp only [q]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]) (hcob _))
      (max_le (((essSup_const qF (μContHalf_ne_zero false)).symm.trans
          (essSup_congr_ae hqF_ae.symm)).trans_le (essSup_mono_measure (hAC false) (hcob _) hbdd))
        (((essSup_const qT (μContHalf_ne_zero true)).symm.trans
          (essSup_congr_ae hqT_ae.symm)).trans_le (essSup_mono_measure (hAC true) (hcob _) hbdd)))
  simp only [saEssMinY_def, saEssMaxY_def, ha_pos, ↓reduceIte]
  change essInf (saCondProbU XCont (realizedOutcome XCont YCont) UCont a μCont) νa = _ ∧
    essSup (saCondProbU XCont (realizedOutcome XCont YCont) UCont a μCont) νa = _
  rw [essInf_congr_ae hf_eq_q, essSup_congr_ae hf_eq_q, hmin, hmax]
  cases a <;> norm_num [qF, qT]

/-- **Continuous-confounder non-vacuity witness** on `ℝ × Bool × Bool` (`main.tex:357` footnote 2):
exhibits an atomless probability measure `μ` with `U : Ω → ℝ` satisfying
`∀ u : ℝ, μ {ω | U ω = u} = 0`, marginal conditional unconfoundedness `∀ a, X ⟂ᵢ[U, hU; μ] Y a`,
mutual confounder-law overlap
`(μ.restrict {ω | X ω = !a}).map U ≪ (μ.restrict {ω | X ω = a}).map U`,
exact essential sensitivity parameters `(saEssMinY, saEssMaxY)`, and strict informative bounds
`0 < saImmunityLower ≤ probImmunity Y μ ≤ saImmunityUpper < probObsY Yobs true μ`. -/
theorem sensitivity_continuous_confounder_witness :
    ∃ (μ : Measure (ℝ × Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X : ℝ × Bool × Bool → Bool) (U : ℝ × Bool × Bool → ℝ)
      (Y : Bool → ℝ × Bool × Bool → Bool) (Yobs : ℝ × Bool × Bool → Bool)
      (hU : Measurable U), Measurable X ∧ Measurable (Y false) ∧ Measurable (Y true) ∧
      Yobs = realizedOutcome X Y ∧ (∀ u : ℝ, μ {ω | U ω = u} = 0) ∧
      0 < probObsX X true μ ∧ 0 < probObsX X false μ ∧ (∀ a, X ⟂ᵢ[U, hU; μ] Y a) ∧
      (∀ a, (μ.restrict {ω | X ω = !a}).map U ≪ (μ.restrict {ω | X ω = a}).map U) ∧
      0 < saImmunityLower X Yobs (saEssMinY X Yobs U true μ) (saEssMinY X Yobs U false μ) μ ∧
      saImmunityLower X Yobs (saEssMinY X Yobs U true μ) (saEssMinY X Yobs U false μ) μ ≤
        probImmunity Y μ ∧ probImmunity Y μ ≤
        saImmunityUpper X Yobs (saEssMaxY X Yobs U true μ) (saEssMaxY X Yobs U false μ) μ ∧
      saImmunityUpper X Yobs (saEssMaxY X Yobs U true μ) (saEssMaxY X Yobs U false μ) μ <
        probObsY Yobs true μ := by
  let R := realizedOutcome XCont YCont
  have hmR : Measurable R := mXCont.realizedOutcome (mYCont false) (mYCont true)
  have hAt : ∀ u : ℝ, μCont {ω | UCont ω = u} = 0 := by
    intro u; rw [μCont_apply (show MeasurableSet {ω | UCont ω = u} from mUCont (.singleton u))]
    refine Finset.sum_eq_zero fun hi _ ↦ Finset.sum_eq_zero fun x _ ↦
      Finset.sum_eq_zero fun b _ ↦ ?_
    rw [show {v | (v, x, b) ∈ {ω | UCont ω = u}} = {u} by ext v; simp [UCont],
      μContHalf_singleton, mul_zero]
  have hOv : ∀ a, (μCont.restrict {ω | XCont ω = !a}).map UCont ≪
      (μCont.restrict {ω | XCont ω = a}).map UCont := by
    intro a S hS0
    let T := toMeasurable ((μCont.restrict {ω | XCont ω = a}).map UCont) S
    have hTm : ((μCont.restrict {ω | XCont ω = a}).map UCont) T = 0 := by rwa [measure_toMeasurable]
    rw [νCont_arm_apply a (measurableSet_toMeasurable _ S), add_eq_zero] at hTm
    have hna : ((μCont.restrict {ω | XCont ω = !a}).map UCont) T = 0 := by
      rw [νCont_arm_apply (!a) (measurableSet_toMeasurable _ S),
        (mul_eq_zero.mp hTm.1).resolve_left (wXCont_pos false a),
        (mul_eq_zero.mp hTm.2).resolve_left (wXCont_pos true a), mul_zero, mul_zero, add_zero]
    exact measure_mono_null (subset_toMeasurable _ S) hna
  have hval_X (a : Bool) : probObsX XCont a μCont = 1 / 2 := by
    rw [probObsX_def, μCont_real (show MeasurableSet {ω | XCont ω = a} from mXCont (.singleton a))]
    cases a <;> simp [XCont, μContHalf_real_univ, wXCont, wBCont] <;> norm_num
  have hval_jT (a : Bool) : probJoint XCont R a true μCont = if a then 15 / 32 else 11 / 32 := by
    rw [probJoint_def, Measure.real, ← Set.univ_inter {ω | XCont ω = a ∧ R ω = true},
      ← Measure.restrict_apply .univ, ← Set.preimage_univ (f := UCont),
      ← Measure.map_apply mUCont .univ, ← Measure.real, νCont_outcome_real a .univ]
    cases a <;> simp [μContHalf_real_univ, wXCont] <;> norm_num
  have hval_jF (a : Bool) : probJoint XCont R a false μCont = if a then 1 / 32 else 5 / 32 := by
    have hsum := probObsX_eq_probJoint_add a mXCont hmR (μ := μCont)
    rw [hval_X a, hval_jT a] at hsum; cases a <;> simp at hsum ⊢ <;> linarith
  have hval_yT : probObsY R true μCont = 13 / 16 := by
    rw [probObsY_eq_probJoint_add true mXCont hmR, hval_jT true, hval_jT false]; norm_num
  have hval_yF : probObsY R false μCont = 3 / 16 := by
    rw [probObsY_eq_probJoint_add false mXCont hmR, hval_jF true, hval_jF false]; norm_num
  have hbd := saImmunity_ess_bounds_of_condIndepFun mXCont (mYCont false) (mYCont true) mUCont rfl
    μCont_condIndepFun (by rw [hval_X true]; norm_num) (by rw [hval_X false]; norm_num) hOv
  refine ⟨μCont, instIsProbμCont, XCont, UCont, YCont, R, mUCont, mXCont, mYCont false,
    mYCont true, rfl, hAt, by rw [hval_X true]; norm_num, by rw [hval_X false]; norm_num,
    μCont_condIndepFun, hOv, ?_, hbd.1, hbd.2, ?_⟩
  · rw [(μCont_essBounds true).1, (μCont_essBounds false).1, saImmunityLower_def, hval_X true,
      hval_X false, hval_jF true, hval_jF false, hval_yF]; norm_num
  · rw [(μCont_essBounds true).2, (μCont_essBounds false).2, saImmunityUpper_def, hval_X true,
      hval_X false, hval_jT true, hval_jT false, hval_yT]; norm_num

end ContinuousConfounderWitness

end

end Papers.arxiv_2309_11942
