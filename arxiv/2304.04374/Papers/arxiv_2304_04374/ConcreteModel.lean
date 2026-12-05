module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirEmad Ghassami, Yunshu Zhang, Ilya
   Shpitser, Eric Tchetgen Tchetgen, "Partial Identification of Causal Effects Using Proxy
   Variables", arXiv:2304.04374 (v1), https://arxiv.org/abs/2304.04374v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04374.DoubleProxy
public import Papers.arxiv_2304_04374.SmoothBounds

/-!
# Concrete 16-State Confounded Noisy-Proxy Model (`arXiv:2304.04374v1`)

This module constructs an explicit 16-state probability model on `Bool × Bool × Bool × Bool`
representing `(U, A, W, Z)` with genuine latent confounding, noisy outcome and treatment proxies,
and strictly informative partial identification bounds, witnessing the joint satisfiability of
Section 2 (Theorems 1--2, Corollaries 1--2), Section 3 (Theorem 3), and Section 5
(Corollary 3(a)--(b)) of *Partial Identification of Causal Effects Using Proxy Variables*
(`arXiv:2304.04374v1`) by AmirEmad Ghassami, Yunshu Zhang, Ilya Shpitser, and Eric Tchetgen
Tchetgen under standard Lean axioms.

## Source correspondence

- Section 2, Section 3, Section 5, and Section 6: joint non-vacuity witness, concrete
  instantiations of Theorems 1--3 and Corollaries 1--3, and strictly informative bounds at $a = 0$.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2304_04374

public section

section ModelDefinitions

/-- Sixteen-state sample space `Bool × Bool × Bool × Bool` indexing `(U, A, W, Z)`. -/
abbrev SimSampleSpace : Type := Bool × Bool × Bool × Bool

private def simWeightNum (ω : SimSampleSpace) : ℕ :=
  (if ω.2.1 == ω.1 then 3 else 2) * (if ω.2.2.1 == ω.1 then 3 else 1) *
    (if ω.2.2.2 == ω.1 then 3 else 1)

/-- Sixteen-state probability measure with `P(U = u) = 1/2`,
`P(A = a | U = u) = if a == u then 3/5 else 2/5`, and conditionally independent noisy proxies
`P(W = w | U = u) = P(Z = z | U = u) = if · == u then 3/4 else 1/4`. -/
noncomputable def simMeasure : Measure SimSampleSpace :=
  ∑ ω : SimSampleSpace, ((simWeightNum ω : ℝ≥0∞) / 160) • Measure.dirac ω

private theorem simMeasure_def :
    simMeasure = ∑ ω : SimSampleSpace, ((simWeightNum ω : ℝ≥0∞) / 160) • Measure.dirac ω := by rfl

/-- Latent confounder `U(u, a, w, z) = u`. -/
def simLatent (ω : SimSampleSpace) : Bool := ω.1
/-- Evaluation lemma for `simLatent`. -/
@[simp] theorem simLatent_apply (ω : SimSampleSpace) : simLatent ω = ω.1 := by rfl

/-- Binary treatment `A(u, a, w, z) = a`. -/
def simTreatment (ω : SimSampleSpace) : Bool := ω.2.1
/-- Evaluation lemma for `simTreatment`. -/
@[simp] theorem simTreatment_apply (ω : SimSampleSpace) : simTreatment ω = ω.2.1 := by rfl

/-- Noisy outcome confounding proxy `W(u, a, w, z) = w`. -/
def simOutcomeProxy (ω : SimSampleSpace) : Bool := ω.2.2.1
/-- Evaluation lemma for `simOutcomeProxy`. -/
@[simp] theorem simOutcomeProxy_apply (ω : SimSampleSpace) : simOutcomeProxy ω = ω.2.2.1 := by rfl

/-- Noisy treatment confounding proxy `Z(u, a, w, z) = z`. -/
def simTreatmentProxy (ω : SimSampleSpace) : Bool := ω.2.2.2
/-- Evaluation lemma for `simTreatmentProxy`. -/
@[simp] theorem simTreatmentProxy_apply (ω : SimSampleSpace) :
    simTreatmentProxy ω = ω.2.2.2 := by rfl

/-- Trivial observed covariate `X : SimSampleSpace → Fin 1`. -/
def simCovariate (_ : SimSampleSpace) : Fin 1 := ⟨0, Nat.zero_lt_one⟩
/-- Evaluation lemma for `simCovariate`. -/
@[simp] theorem simCovariate_apply (ω : SimSampleSpace) :
    simCovariate ω = ⟨0, Nat.zero_lt_one⟩ := by rfl

/-- Potential outcomes `Y^(a)(u, a', w, z)`: `5`/`3` for `a = true`, `4`/`2` for `a = false`. -/
def simPotentialOutcome (a : Bool) (ω : SimSampleSpace) : ℝ :=
  if a then (if ω.1 then 5 else 3) else (if ω.1 then 4 else 2)
/-- Evaluation lemma for `simPotentialOutcome`. -/
@[simp] theorem simPotentialOutcome_apply (a : Bool) (ω : SimSampleSpace) :
    simPotentialOutcome a ω = if a then (if ω.1 then 5 else 3) else (if ω.1 then 4 else 2) := by
  rfl

/-- Observed outcome `Y(ω) = Y^(A(ω))(ω)`. -/
def simObservedOutcome (ω : SimSampleSpace) : ℝ := simPotentialOutcome (simTreatment ω) ω
/-- Evaluation lemma for `simObservedOutcome`. -/
@[simp] theorem simObservedOutcome_apply (ω : SimSampleSpace) :
    simObservedOutcome ω = simPotentialOutcome (simTreatment ω) ω := by rfl

/-- Non-negative outcome confounding bridge function `h(w, a, x)` for the 16-state model. -/
def simOutcomeBridge (w a : Bool) (_ : Fin 1) : ℝ :=
  if a then (if w then 6 else 2) else (if w then 5 else 1)
/-- Evaluation lemma for `simOutcomeBridge`. -/
@[simp] theorem simOutcomeBridge_apply (w a : Bool) (x : Fin 1) :
    simOutcomeBridge w a x = if a then (if w then 6 else 2) else (if w then 5 else 1) := by rfl

/-- Non-negative treatment confounding bridge function `q(z, a, x)` for the 16-state model. -/
noncomputable def simTreatmentBridge (z a : Bool) (_ : Fin 1) : ℝ :=
  if a then (if z then 1 / 4 else 23 / 12) else (if z then 23 / 12 else 1 / 4)
/-- Evaluation lemma for `simTreatmentBridge`. -/
@[simp] theorem simTreatmentBridge_apply (z a : Bool) (x : Fin 1) :
    simTreatmentBridge z a x =
      if a then (if z then 1 / 4 else 23 / 12) else (if z then 23 / 12 else 1 / 4) := by rfl

end ModelDefinitions

section MeasureHelpers

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (m : ι → Measure α) (t : Set α) : (∑ i ∈ s, m i) t = ∑ i ∈ s, m i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem simMeasure_apply (p : SimSampleSpace → Prop) [DecidablePred p] :
    simMeasure {ω | p ω} =
      ((∑ ω : SimSampleSpace, if p ω then simWeightNum ω else 0 : ℕ) : ℝ≥0∞) / 160 := by
  rw [simMeasure_def, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs <;> simp

/-- `simMeasure` is a probability measure on `SimSampleSpace`. -/
instance isProbabilityMeasure_simMeasure : IsProbabilityMeasure simMeasure := by
  refine ⟨?_⟩
  have hsum : (∑ ω : SimSampleSpace, simWeightNum ω) = 160 := by decide
  rw [show (Set.univ : Set SimSampleSpace) = {ω | True} from by ext; simp, simMeasure_apply]
  simp only [ite_true, hsum, Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private theorem simMeasure_real (p : SimSampleSpace → Prop) [DecidablePred p] :
    simMeasure.real {ω | p ω} =
      ((∑ ω : SimSampleSpace, if p ω then simWeightNum ω else 0 : ℕ) : ℝ) / 160 := by
  rw [measureReal_def, simMeasure_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]

private theorem simCondProb_eq (p q : SimSampleSpace → Prop) [DecidablePred p] [DecidablePred q] :
    condProbEvent simMeasure {ω | q ω} {ω | p ω} =
      ((∑ ω : SimSampleSpace, if p ω ∧ q ω then simWeightNum ω else 0 : ℕ) : ℝ) /
        ((∑ ω : SimSampleSpace, if p ω then simWeightNum ω else 0 : ℕ) : ℝ) := by
  rw [condProbEvent_eq_div simMeasure MeasurableSet.of_discrete]
  change simMeasure.real {ω | p ω ∧ q ω} / simMeasure.real {ω | p ω} = _
  rw [simMeasure_real, simMeasure_real, div_div_div_cancel_right₀ (by norm_num : (160 : ℝ) ≠ 0)]

private theorem simIntegral_eq (f : SimSampleSpace → ℝ) :
    ∫ ω, f ω ∂simMeasure = (∑ ω : SimSampleSpace, f ω * (simWeightNum ω : ℝ)) / 160 := by
  have h := integral_comp_eq_sum (μ := simMeasure) id (fun _ ↦ MeasurableSet.of_discrete) f
  rw [show (∫ ω, f ω ∂simMeasure) = ∫ ω, f (id ω) ∂simMeasure from rfl, h, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [show {ω' : SimSampleSpace | id ω' = ω} = {ω' | ω' = ω} from rfl, simMeasure_real]
  simp [Finset.sum_ite_eq', mul_div_assoc]

private theorem simCondExp_eq (f : SimSampleSpace → ℝ) (p : SimSampleSpace → Prop)
    [DecidablePred p] :
    condExpEvent simMeasure f {ω | p ω} =
      (∑ ω : SimSampleSpace, if p ω then f ω * (simWeightNum ω : ℝ) else 0) /
        ((∑ ω : SimSampleSpace, if p ω then simWeightNum ω else 0 : ℕ) : ℝ) := by
  have h := condExpEvent_comp_eq_sum simMeasure id (fun _ ↦ MeasurableSet.of_discrete) f {ω | p ω}
  rw [show condExpEvent simMeasure f {ω | p ω} =
        condExpEvent simMeasure (fun ω ↦ f (id ω)) {ω | p ω} from rfl, h, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [show {ω' : SimSampleSpace | id ω' = ω} = {ω' | ω' = ω} from rfl, simCondProb_eq]
  have hsing : (∑ ω' : SimSampleSpace, if p ω' ∧ ω' = ω then simWeightNum ω' else 0) =
      if p ω then simWeightNum ω else 0 := by
    rw [Finset.sum_eq_single ω]
    · simp
    · intro ω' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ ω) h
  rw [hsing, Nat.cast_ite, Nat.cast_zero, ← mul_div_assoc]; split_ifs <;> simp

private theorem integrable_sim {ν : Measure SimSampleSpace} [IsFiniteMeasure ν]
    (f : SimSampleSpace → ℝ) : Integrable f ν :=
  integrable_comp_of_finite id (fun _ ↦ MeasurableSet.of_discrete) f

private theorem indepFun_cond_of_const_left {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → α} {g : Ω → β} {s : Set Ω} (hs : MeasurableSet s) {v : α}
    (hf : ∀ ω ∈ s, f ω = v) : IndepFun f g (μ[|s]) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro u w _ _
  by_cases hμs : μ s = 0
  · simp [cond_eq_zero_of_meas_eq_zero hμs]
  · rw [cond_apply hs, cond_apply hs, cond_apply hs]
    by_cases hv : v ∈ u
    · have h1 : s ∩ f ⁻¹' u = s := by
        ext ω; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [hf ω h, hv]⟩⟩
      have h2 : s ∩ (f ⁻¹' u ∩ g ⁻¹' w) = s ∩ g ⁻¹' w := by
        ext ω; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by simp [hf ω h.1, hv], h.2⟩⟩
      rw [h1, h2, ENNReal.inv_mul_cancel hμs (measure_ne_top μ s), one_mul]
    · have h1 : s ∩ f ⁻¹' u = ∅ := by
        ext ω; exact ⟨fun h ↦ hv (by simpa [hf ω h.1] using h.2), False.elim⟩
      have h2 : s ∩ (f ⁻¹' u ∩ g ⁻¹' w) = ∅ := by
        ext ω; exact ⟨fun h ↦ hv (by simpa [hf ω h.1] using h.2.1), False.elim⟩
      rw [h1, h2, measure_empty, mul_zero, zero_mul]

private theorem indepFun_bool_of_singletons {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g : Ω → Bool} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ b₁ b₂ : Bool,
      ν {ω | f ω = b₁ ∧ g ω = b₂} = ν {ω | f ω = b₁} * ν {ω | g ω = b₂}) :
    IndepFun f g ν := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro u v _ _
  let Su : Finset Bool := Finset.univ.filter (· ∈ u)
  let Sv : Finset Bool := Finset.univ.filter (· ∈ v)
  have hu_eq : f ⁻¹' u = ⋃ b₁ ∈ Su, {ω | f ω = b₁} := by ext ω; simp [Su]
  have hv_eq : g ⁻¹' v = ⋃ b₂ ∈ Sv, {ω | g ω = b₂} := by ext ω; simp [Sv]
  have huv_eq : f ⁻¹' u ∩ g ⁻¹' v = ⋃ p ∈ Su ×ˢ Sv, {ω | f ω = p.1 ∧ g ω = p.2} := by
    ext ω; simp [Su, Sv]
  have hdu : Set.PairwiseDisjoint (↑Su : Set Bool) (fun b₁ ↦ {ω | f ω = b₁}) := fun _ _ _ _ hab ↦
    Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
  have hdv : Set.PairwiseDisjoint (↑Sv : Set Bool) (fun b₂ ↦ {ω | g ω = b₂}) := fun _ _ _ _ hab ↦
    Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
  have hduv : Set.PairwiseDisjoint (↑(Su ×ˢ Sv) : Set (Bool × Bool))
      (fun p ↦ {ω | f ω = p.1 ∧ g ω = p.2}) := fun _ _ _ _ hpq ↦
    Set.disjoint_left.mpr fun _ hp hq ↦ hpq (Prod.ext (hp.1.symm.trans hq.1) (hp.2.symm.trans hq.2))
  rw [huv_eq, hu_eq, hv_eq,
    measure_biUnion_finset hdu (fun b₁ _ ↦ hf (measurableSet_singleton b₁)),
    measure_biUnion_finset hdv (fun b₂ _ ↦ hg (measurableSet_singleton b₂)),
    measure_biUnion_finset hduv
      (fun p _ ↦ (hf (measurableSet_singleton p.1)).inter (hg (measurableSet_singleton p.2))),
    Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ h b₁ b₂

private theorem simCond_indepFun_bool (p : SimSampleSpace → Prop) [DecidablePred p]
    (f g : SimSampleSpace → Bool)
    (hpos : 0 < ∑ ω : SimSampleSpace, if p ω then simWeightNum ω else 0)
    (hfac : ∀ b₁ b₂ : Bool,
      (∑ ω : SimSampleSpace, if p ω ∧ f ω = b₁ ∧ g ω = b₂ then simWeightNum ω else 0) *
        (∑ ω : SimSampleSpace, if p ω then simWeightNum ω else 0) =
      (∑ ω : SimSampleSpace, if p ω ∧ f ω = b₁ then simWeightNum ω else 0) *
        (∑ ω : SimSampleSpace, if p ω ∧ g ω = b₂ then simWeightNum ω else 0)) :
    IndepFun f g (simMeasure[|{ω | p ω}]) := by
  refine indepFun_bool_of_singletons Measurable.of_discrete Measurable.of_discrete fun b₁ b₂ ↦ ?_
  rw [cond_apply MeasurableSet.of_discrete, cond_apply MeasurableSet.of_discrete,
    cond_apply MeasurableSet.of_discrete]
  change (simMeasure {ω | p ω})⁻¹ * simMeasure {ω | p ω ∧ f ω = b₁ ∧ g ω = b₂} =
    ((simMeasure {ω | p ω})⁻¹ * simMeasure {ω | p ω ∧ f ω = b₁}) *
      ((simMeasure {ω | p ω})⁻¹ * simMeasure {ω | p ω ∧ g ω = b₂})
  rw [simMeasure_apply p, simMeasure_apply, simMeasure_apply, simMeasure_apply]
  set N := ∑ ω : SimSampleSpace, if p ω then simWeightNum ω else 0
  set N₁₂ := ∑ ω : SimSampleSpace, if p ω ∧ f ω = b₁ ∧ g ω = b₂ then simWeightNum ω else 0
  set N₁ := ∑ ω : SimSampleSpace, if p ω ∧ f ω = b₁ then simWeightNum ω else 0
  set N₂ := ∑ ω : SimSampleSpace, if p ω ∧ g ω = b₂ then simWeightNum ω else 0
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have h160 : (160 : ℝ≥0∞) ≠ 0 := by norm_num
  have h160t : (160 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hsimp : ∀ M : ℕ, ((N : ℝ≥0∞) / 160)⁻¹ * ((M : ℝ≥0∞) / 160) = (M : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
    intro M
    rw [ENNReal.inv_div (Or.inl h160t) (Or.inl h160), div_eq_mul_inv, div_eq_mul_inv]
    calc (160 * (N : ℝ≥0∞)⁻¹) * ((M : ℝ≥0∞) * 160⁻¹)
        = (M : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ * (160 * 160⁻¹) := by ring
      _ = (M : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by rw [ENNReal.mul_inv_cancel h160 h160t, mul_one]
  rw [hsimp N₁₂, hsimp N₁, hsimp N₂, mul_mul_mul_comm]
  have hcast : (N₁₂ : ℝ≥0∞) * (N : ℝ≥0∞) = (N₁ : ℝ≥0∞) * (N₂ : ℝ≥0∞) := by
    exact_mod_cast hfac b₁ b₂
  rw [← hcast, mul_assoc (N₁₂ : ℝ≥0∞), mul_left_comm (N : ℝ≥0∞),
    ENNReal.mul_inv_cancel hN0 hNtop, mul_one]

private theorem inf'_bool (f : Bool → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f true) (f false) := by
  have h : (Finset.univ : Finset Bool) = {true, false} := by decide
  simp [h]

private theorem sup'_bool (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f true) (f false) := by
  have h : (Finset.univ : Finset Bool) = {true, false} := by decide
  simp [h]

private theorem inf'_bool_prod (f : Bool × Bool → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f =
      min (f (true, true)) (min (f (true, false)) (min (f (false, true)) (f (false, false)))) := by
  have h : (Finset.univ : Finset (Bool × Bool)) =
      {(true, true), (true, false), (false, true), (false, false)} := by decide
  simp [h]

private theorem sup'_bool_prod (f : Bool × Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f =
      max (f (true, true)) (max (f (true, false)) (max (f (false, true)) (f (false, false)))) := by
  have h : (Finset.univ : Finset (Bool × Bool)) =
      {(true, true), (true, false), (false, true), (false, false)} := by decide
  simp [h]

private theorem simMeasure_treatment_fiber_ne_zero (a : Bool) :
    simMeasure {ω | simTreatment ω = a} ≠ 0 := by
  rw [simMeasure_apply]; cases a
  · rw [show (∑ ω : SimSampleSpace, if simTreatment ω = false then simWeightNum ω else 0) = 80 by
      decide]; norm_num
  · rw [show (∑ ω : SimSampleSpace, if simTreatment ω = true then simWeightNum ω else 0) = 80 by
      decide]; norm_num

private theorem simCondProb_outcomeProxy_pos (w a : Bool) (x : Fin 1) :
    0 < condProbEvent simMeasure {ω | simOutcomeProxy ω = w}
      {ω | simTreatment ω = a ∧ simCovariate ω = x} := by
  obtain rfl : x = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim x _
  rw [simCondProb_eq]; cases a <;> cases w <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, simWeightNum, simTreatment_apply,
      simOutcomeProxy_apply, simCovariate_apply] <;> norm_num

private theorem simCondProb_treatmentProxy_pos (z a : Bool) (x : Fin 1) :
    0 < condProbEvent simMeasure {ω | simTreatmentProxy ω = z}
      {ω | simTreatment ω = a ∧ simCovariate ω = x} := by
  obtain rfl : x = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim x _
  rw [simCondProb_eq]; cases a <;> cases z <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, simWeightNum, simTreatment_apply,
      simTreatmentProxy_apply, simCovariate_apply] <;> norm_num

private theorem simPotentialOutcome_bounds (a : Bool) (ω : SimSampleSpace) :
    2 ≤ simPotentialOutcome a ω ∧ simPotentialOutcome a ω ≤ 5 := by
  rcases ω with ⟨u, a', w, z⟩; cases a <;> cases u <;> simp <;> norm_num

end MeasureHelpers

section ConfoundingAndATE

/-- The 16-state model exhibits genuine confounding: $\mathbb{E}[Y \mid A = 0] = 14/5$ whereas
$\mathbb{E}[Y^{(0)} \mid A = 1] = 16/5$, so the two disagree. -/
theorem sim_genuine_confounding :
    condExpEvent simMeasure simObservedOutcome {ω | simTreatment ω = false} = 14 / 5 ∧
      condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment false true = 16 / 5 ∧
      condExpEvent simMeasure simObservedOutcome {ω | simTreatment ω = false} ≠
        condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment false true := by
  have h1 : condExpEvent simMeasure simObservedOutcome {ω | simTreatment ω = false} = 14 / 5 := by
    rw [simCondExp_eq]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, simWeightNum, simObservedOutcome_apply,
      simPotentialOutcome_apply, simTreatment_apply]; norm_num
  have h2 : condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment false true =
      16 / 5 := by
    rw [condPotentialOutcomeMean_def, simCondExp_eq]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, simWeightNum, simPotentialOutcome_apply,
      simTreatment_apply]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Both proxies `W` and `Z` are genuinely noisy measurements of the latent confounder `U`:
$P(W \neq U) = P(Z \neq U) = 1/4 > 0$. -/
theorem sim_noisy_proxies :
    0 < condProbEvent simMeasure {ω | simOutcomeProxy ω ≠ simLatent ω} Set.univ ∧
      0 < condProbEvent simMeasure {ω | simTreatmentProxy ω ≠ simLatent ω} Set.univ := by
  rw [condProbEvent_univ_right, condProbEvent_univ_right, simMeasure_real, simMeasure_real,
    show (∑ ω : SimSampleSpace, if simOutcomeProxy ω ≠ simLatent ω then simWeightNum ω else 0) =
      40 by decide,
    show (∑ ω : SimSampleSpace, if simTreatmentProxy ω ≠ simLatent ω then simWeightNum ω else 0) =
      40 by decide]
  norm_num

/-- The true average treatment effect in the 16-state model is $\theta_{\mathrm{ATE}} = 1$. -/
theorem sim_averageTreatmentEffect_eq_one :
    averageTreatmentEffect simMeasure simPotentialOutcome = 1 := by
  rw [averageTreatmentEffect_def, marginalPotentialOutcomeMean_def,
    marginalPotentialOutcomeMean_def, simIntegral_eq, simIntegral_eq]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, simWeightNum, simPotentialOutcome_apply]
  norm_num

end ConfoundingAndATE

section ModelAssumptions

/-- The 16-state model satisfies latent conditional exchangeability, positivity, and consistency. -/
theorem isLatentExchangeableModel_sim :
    IsLatentExchangeableModel simMeasure simPotentialOutcome simObservedOutcome simTreatment
      simCovariate simLatent where
  condIndep_outcome a := by
    rw [condIndepGiven_iff]; rintro ⟨x, u⟩
    exact indepFun_cond_of_const_left MeasurableSet.of_discrete
      (v := if a then (if u then 5 else 3) else (if u then 4 else 2))
      fun ω hω ↦ by have hu : ω.1 = u := congrArg Prod.snd hω; simp [hu]
  positivity a x u _ := by
    obtain rfl : x = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim x _
    rw [simCondProb_eq]; cases a <;> cases u <;>
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, simWeightNum, simTreatment_apply,
        simCovariate_apply, simLatent_apply] <;> norm_num
  consistency ω a ha := by rw [simObservedOutcome_apply, ha]

/-- The outcome proxy `W` satisfies $W \perp\!\!\!\perp A \mid (X, U)$. -/
theorem isOutcomeConfoundingProxy_sim :
    IsOutcomeConfoundingProxy simMeasure simOutcomeProxy simTreatment simCovariate simLatent := by
  rw [isOutcomeConfoundingProxy_iff, condIndepGiven_iff]; rintro ⟨x, u⟩
  obtain rfl : x = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim x _
  refine simCond_indepFun_bool (fun ω ↦ (simCovariate ω, simLatent ω) = (⟨0, Nat.zero_lt_one⟩, u))
    simOutcomeProxy simTreatment (by cases u <;> decide) fun b₁ b₂ ↦ by
      cases u <;> cases b₁ <;> cases b₂ <;> decide

private theorem isOutcomeBridgeFunction_sim :
    IsOutcomeBridgeFunction simMeasure simObservedOutcome simOutcomeProxy simTreatment
      simCovariate simLatent simOutcomeBridge := by
  rw [isOutcomeBridgeFunction_iff]
  refine ⟨fun w a x ↦ by cases a <;> cases w <;> simp, fun a x u ↦ ?_⟩
  obtain rfl : x = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim x _
  rw [simCondExp_eq, simCondExp_eq]; cases a <;> cases u <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, simWeightNum, simObservedOutcome_apply,
      simPotentialOutcome_apply, simOutcomeBridge_apply, simTreatment_apply,
      simOutcomeProxy_apply, simCovariate_apply, simLatent_apply] <;> norm_num

/-- Existence of a non-negative outcome confounding bridge function. -/
theorem hasOutcomeBridgeFunction_sim :
    HasOutcomeBridgeFunction simMeasure simObservedOutcome simOutcomeProxy simTreatment
      simCovariate simLatent :=
  hasOutcomeBridgeFunction_iff.mpr ⟨simOutcomeBridge, isOutcomeBridgeFunction_sim⟩

/-- The treatment proxy `Z` satisfies $Z \perp\!\!\!\perp Y \mid (A, X, U)$. -/
theorem isTreatmentConfoundingProxy_sim :
    IsTreatmentConfoundingProxy simMeasure simTreatmentProxy simObservedOutcome simTreatment
      simCovariate simLatent := by
  rw [isTreatmentConfoundingProxy_iff, condIndepGiven_iff]; rintro ⟨a, x, u⟩
  exact (indepFun_cond_of_const_left MeasurableSet.of_discrete
    (v := if a then (if u then 5 else 3) else (if u then 4 else 2))
    fun ω hω ↦ by
      have ha : ω.2.1 = a := congrArg Prod.fst hω
      have hu : ω.1 = u := congrArg (fun t ↦ t.2.2) hω
      simp [ha, hu]).symm

private theorem isTreatmentBridgeFunction_sim :
    IsTreatmentBridgeFunction simMeasure simTreatmentProxy simTreatment simCovariate simLatent
      simTreatmentBridge := by
  rw [isTreatmentBridgeFunction_iff]
  refine ⟨fun z a x ↦ by cases a <;> cases z <;> simp <;> norm_num, fun a x u ↦ ?_⟩
  obtain rfl : x = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim x _
  rw [simCondExp_eq, simCondProb_eq, simCondProb_eq]; cases a <;> cases u <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, simWeightNum, simTreatmentBridge_apply,
      simTreatment_apply, simTreatmentProxy_apply, simCovariate_apply, simLatent_apply,
      Bool.not_true, Bool.not_false] <;> norm_num

/-- Existence of a non-negative treatment confounding bridge function. -/
theorem hasTreatmentBridgeFunction_sim :
    HasTreatmentBridgeFunction simMeasure simTreatmentProxy simTreatment simCovariate simLatent :=
  hasTreatmentBridgeFunction_iff.mpr ⟨simTreatmentBridge, isTreatmentBridgeFunction_sim⟩

private theorem isCondIndepProxies_sim :
    IsCondIndepProxies simMeasure simOutcomeProxy simTreatmentProxy simTreatment simCovariate
      simLatent := by
  rw [isCondIndepProxies_iff, condIndepGiven_iff]; rintro ⟨a, x, u⟩
  obtain rfl : x = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim x _
  refine simCond_indepFun_bool
    (fun ω ↦ (simTreatment ω, simCovariate ω, simLatent ω) = (a, ⟨0, Nat.zero_lt_one⟩, u))
    simOutcomeProxy simTreatmentProxy (by cases a <;> cases u <;> decide) fun b₁ b₂ ↦ by
      cases a <;> cases u <;> cases b₁ <;> cases b₂ <;> decide

/-- The 16-state model satisfies the two-independent-invalid-proxies assumption bundle. -/
theorem isDoubleInvalidProxyModel_sim :
    IsDoubleInvalidProxyModel simMeasure simObservedOutcome simOutcomeProxy simTreatmentProxy
      simTreatment simCovariate simLatent where
  condIndep_proxies := isCondIndepProxies_sim
  hasOutcomeBridge := hasOutcomeBridgeFunction_sim
  hasTreatmentBridge := hasTreatmentBridgeFunction_sim

/-- Joint non-vacuity witness: there exists a genuinely confounded finite probability model with
noisy proxies satisfying every assumption of Sections 2, 3, and 5 simultaneously. -/
theorem exists_nondegenerate_singleAndDoubleProxy_model :
    ∃ (μ : Measure SimSampleSpace) (_ : IsProbabilityMeasure μ)
      (Ypot : Bool → SimSampleSpace → ℝ) (Y : SimSampleSpace → ℝ)
      (W Z A : SimSampleSpace → Bool) (X : SimSampleSpace → Fin 1) (U : SimSampleSpace → Bool),
      (∃ ω₁ ω₂, Y ω₁ ≠ Y ω₂) ∧
      (∃ ω₁ ω₂, A ω₁ ≠ A ω₂) ∧
      condExpEvent μ Y {ω | A ω = false} ≠ condPotentialOutcomeMean μ Ypot A false true ∧
      0 < condProbEvent μ {ω | W ω ≠ U ω} Set.univ ∧
      0 < condProbEvent μ {ω | Z ω ≠ U ω} Set.univ ∧
      IsLatentExchangeableModel μ Ypot Y A X U ∧
      IsOutcomeConfoundingProxy μ W A X U ∧
      HasOutcomeBridgeFunction μ Y W A X U ∧
      IsTreatmentConfoundingProxy μ Z Y A X U ∧
      HasTreatmentBridgeFunction μ Z A X U ∧
      IsDoubleInvalidProxyModel μ Y W Z A X U ∧
      (∀ a, μ {ω | A ω = !a} ≠ 0) ∧
      (∀ w a x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) ∧
      (∀ z a x, 0 < condProbEvent μ {ω | Z ω = z} {ω | A ω = a ∧ X ω = x}) ∧
      (∀ a ω, 2 ≤ Ypot a ω ∧ Ypot a ω ≤ 5) :=
  ⟨simMeasure, inferInstance, simPotentialOutcome, simObservedOutcome, simOutcomeProxy,
    simTreatmentProxy, simTreatment, simCovariate, simLatent,
    ⟨(true, true, true, true), (false, false, false, false), by simp⟩,
    ⟨(true, true, true, true), (true, false, true, true), by simp⟩,
    sim_genuine_confounding.2.2, sim_noisy_proxies.1, sim_noisy_proxies.2,
    isLatentExchangeableModel_sim, isOutcomeConfoundingProxy_sim, hasOutcomeBridgeFunction_sim,
    isTreatmentConfoundingProxy_sim, hasTreatmentBridgeFunction_sim,
    isDoubleInvalidProxyModel_sim, fun a ↦ simMeasure_treatment_fiber_ne_zero (!a),
    simCondProb_outcomeProxy_pos, simCondProb_treatmentProxy_pos, simPotentialOutcome_bounds⟩

end ModelAssumptions

section ConcreteInstantiations

/-- Concrete instantiation of Theorem 1 on the 16-state model with support `[2, 5]`. -/
theorem sim_outcomeProxy_condPotentialOutcomeMean_bounds (a : Bool) :
    outcomeProxyCondLowerBound simMeasure simObservedOutcome simOutcomeProxy
        simTreatment simCovariate a 2 ≤
      condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment a (!a) ∧
    condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment a (!a) ≤
      outcomeProxyCondUpperBound simMeasure simObservedOutcome simOutcomeProxy
        simTreatment simCovariate a 5 :=
  outcomeProxy_condPotentialOutcomeMean_bounds isOutcomeConfoundingProxy_sim
    hasOutcomeBridgeFunction_sim isLatentExchangeableModel_sim a Measurable.of_discrete
    Measurable.of_discrete (integrable_sim _) (fun _ ↦ integrable_sim _)
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete)
    (fun _ ↦ MeasurableSet.of_discrete) (simMeasure_treatment_fiber_ne_zero (!a))
    (fun ω ↦ (simPotentialOutcome_bounds a ω).1) (fun ω ↦ (simPotentialOutcome_bounds a ω).2)
    (fun w x ↦ simCondProb_outcomeProxy_pos w a x)

/-- Concrete instantiation of Corollary 1 on the 16-state model with support `[2, 5]`. -/
theorem sim_outcomeProxy_marginalPotentialOutcomeMean_bounds (a : Bool) :
    outcomeProxyMarginalLowerBound simMeasure simObservedOutcome simOutcomeProxy
        simTreatment simCovariate a 2 ≤
      marginalPotentialOutcomeMean simMeasure simPotentialOutcome a ∧
    marginalPotentialOutcomeMean simMeasure simPotentialOutcome a ≤
      outcomeProxyMarginalUpperBound simMeasure simObservedOutcome simOutcomeProxy
        simTreatment simCovariate a 5 :=
  outcomeProxy_marginalPotentialOutcomeMean_bounds isOutcomeConfoundingProxy_sim
    hasOutcomeBridgeFunction_sim isLatentExchangeableModel_sim a Measurable.of_discrete
    Measurable.of_discrete (integrable_sim _) (integrable_sim _)
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete)
    (fun _ ↦ MeasurableSet.of_discrete) (fun ω ↦ (simPotentialOutcome_bounds a ω).1)
    (fun ω ↦ (simPotentialOutcome_bounds a ω).2) (fun w x ↦ simCondProb_outcomeProxy_pos w a x)

/-- Concrete instantiation of Theorem 2 on the 16-state model. -/
theorem sim_treatmentProxy_condPotentialOutcomeMean_bounds (a : Bool) :
    treatmentProxyCondLowerBound simMeasure simObservedOutcome simTreatmentProxy
        simTreatment simCovariate a ≤
      condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment a (!a) ∧
    condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment a (!a) ≤
      treatmentProxyCondUpperBound simMeasure simObservedOutcome simTreatmentProxy
        simTreatment simCovariate a :=
  treatmentProxy_condPotentialOutcomeMean_bounds isTreatmentConfoundingProxy_sim
    hasTreatmentBridgeFunction_sim isLatentExchangeableModel_sim a Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete (integrable_sim _) (fun _ _ ↦ integrable_sim _)
    Measurable.of_discrete (fun _ ↦ MeasurableSet.of_discrete)
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete)

/-- Concrete instantiation of Corollary 2 on the 16-state model. -/
theorem sim_treatmentProxy_marginalPotentialOutcomeMean_bounds (a : Bool) :
    treatmentProxyMarginalLowerBound simMeasure simObservedOutcome simTreatmentProxy
        simTreatment simCovariate a ≤
      marginalPotentialOutcomeMean simMeasure simPotentialOutcome a ∧
    marginalPotentialOutcomeMean simMeasure simPotentialOutcome a ≤
      treatmentProxyMarginalUpperBound simMeasure simObservedOutcome simTreatmentProxy
        simTreatment simCovariate a :=
  treatmentProxy_marginalPotentialOutcomeMean_bounds isTreatmentConfoundingProxy_sim
    hasTreatmentBridgeFunction_sim isLatentExchangeableModel_sim a Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete (integrable_sim _) (integrable_sim _)
    Measurable.of_discrete (fun _ ↦ MeasurableSet.of_discrete)
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete)

/-- Concrete instantiation of Theorem 3 on the 16-state model with support `[2, 5]`. -/
theorem sim_doubleProxy_condPotentialOutcomeMean_bounds (a : Bool) :
    doubleProxyCondLowerBound simMeasure simObservedOutcome simOutcomeProxy simTreatmentProxy
        simTreatment simCovariate a 2 ≤
      condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment a (!a) ∧
    condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment a (!a) ≤
      doubleProxyCondUpperBound simMeasure simObservedOutcome simOutcomeProxy simTreatmentProxy
        simTreatment simCovariate a 5 :=
  doubleProxy_condPotentialOutcomeMean_bounds isDoubleInvalidProxyModel_sim
    isLatentExchangeableModel_sim a Measurable.of_discrete Measurable.of_discrete
    (integrable_sim _) (fun _ ↦ integrable_sim _) (fun _ ↦ MeasurableSet.of_discrete)
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete)
    (fun _ ↦ MeasurableSet.of_discrete) (simMeasure_treatment_fiber_ne_zero (!a))
    (fun ω ↦ (simPotentialOutcome_bounds a ω).1) (fun ω ↦ (simPotentialOutcome_bounds a ω).2)
    (fun w x ↦ simCondProb_outcomeProxy_pos w a x) (fun z x ↦ simCondProb_treatmentProxy_pos z a x)

/-- Concrete instantiation of Corollary 3(a) on the 16-state model for any $\alpha > 0$. -/
theorem sim_smoothOutcomeProxy_condPotentialOutcomeMean_bounds (a : Bool) {α : ℝ} (hα : 0 < α) :
    psiLW simMeasure simObservedOutcome simOutcomeProxy simTreatment simCovariate a 2 α ≤
      condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment a (!a) ∧
    condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment a (!a) ≤
      psiUW simMeasure simObservedOutcome simOutcomeProxy simTreatment simCovariate a 5 α :=
  smoothOutcomeProxy_condPotentialOutcomeMean_bounds isOutcomeConfoundingProxy_sim
    hasOutcomeBridgeFunction_sim isLatentExchangeableModel_sim a hα Measurable.of_discrete
    Measurable.of_discrete (integrable_sim _) (fun _ ↦ integrable_sim _)
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete)
    (fun _ ↦ MeasurableSet.of_discrete) (simMeasure_treatment_fiber_ne_zero (!a))
    (fun ω ↦ (simPotentialOutcome_bounds a ω).1) (fun ω ↦ (simPotentialOutcome_bounds a ω).2)
    (fun w x ↦ simCondProb_outcomeProxy_pos w a x)

/-- Concrete instantiation of Corollary 3(b) on the 16-state model for any $\alpha > 0$. -/
theorem sim_smoothTreatmentProxy_condPotentialOutcomeMean_bounds (a : Bool) {α : ℝ} (hα : 0 < α) :
    psiLZ simMeasure simObservedOutcome simTreatmentProxy simTreatment simCovariate a α ≤
      condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment a (!a) ∧
    condPotentialOutcomeMean simMeasure simPotentialOutcome simTreatment a (!a) ≤
      psiUZ simMeasure simObservedOutcome simTreatmentProxy simTreatment simCovariate a α :=
  smoothTreatmentProxy_condPotentialOutcomeMean_bounds isTreatmentConfoundingProxy_sim
    hasTreatmentBridgeFunction_sim isLatentExchangeableModel_sim a hα Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete (integrable_sim _) (fun _ _ ↦ integrable_sim _)
    Measurable.of_discrete (fun _ ↦ MeasurableSet.of_discrete)
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete)

end ConcreteInstantiations

section StrictlyInformativeBounds

/-- At $a = 0$ (where $Y^{(0)} \in [2, 4]$ and $\mathbb{E}[Y^{(0)} \mid A = 1] = 16/5$), all three
proxy partial identification intervals are strictly narrower than the no-proxy Manski support
bounds $[2, 4]$: outcome-proxy $[126/55, 154/45]$, treatment-proxy $[26/11, 10/3]$, and
double-proxy $[70/33, 98/27]$. -/
theorem sim_strictly_informative_bounds_false :
    2 < outcomeProxyCondLowerBound simMeasure simObservedOutcome simOutcomeProxy
        simTreatment simCovariate false 2 ∧
      outcomeProxyCondUpperBound simMeasure simObservedOutcome simOutcomeProxy
        simTreatment simCovariate false 4 < 4 ∧
      2 < treatmentProxyCondLowerBound simMeasure simObservedOutcome simTreatmentProxy
        simTreatment simCovariate false ∧
      treatmentProxyCondUpperBound simMeasure simObservedOutcome simTreatmentProxy
        simTreatment simCovariate false < 4 ∧
      2 < doubleProxyCondLowerBound simMeasure simObservedOutcome simOutcomeProxy
        simTreatmentProxy simTreatment simCovariate false 2 ∧
      doubleProxyCondUpperBound simMeasure simObservedOutcome simOutcomeProxy
        simTreatmentProxy simTreatment simCovariate false 4 < 4 := by
  have hA1 : simMeasure {ω | simTreatment ω = true} ≠ 0 :=
    simMeasure_treatment_fiber_ne_zero true
  have hY0 : condExpEvent simMeasure simObservedOutcome {ω | simTreatment ω = false} = 14 / 5 :=
    sim_genuine_confounding.1
  have hrWmin : outcomeProxyMinRatio simMeasure simOutcomeProxy simTreatment simCovariate false
      ⟨0, Nat.zero_lt_one⟩ = 9 / 11 := by
    rw [outcomeProxyMinRatio_def, inf'_bool]
    simp only [simCondProb_eq, Bool.not_false, Fintype.sum_prod_type, Fintype.sum_bool,
      simWeightNum, simOutcomeProxy_apply, simTreatment_apply, simCovariate_apply]; norm_num
  have hrWmax : outcomeProxyMaxRatio simMeasure simOutcomeProxy simTreatment simCovariate false
      ⟨0, Nat.zero_lt_one⟩ = 11 / 9 := by
    rw [outcomeProxyMaxRatio_def, sup'_bool]
    simp only [simCondProb_eq, Bool.not_false, Fintype.sum_prod_type, Fintype.sum_bool,
      simWeightNum, simOutcomeProxy_apply, simTreatment_apply, simCovariate_apply]; norm_num
  have hZmin : treatmentProxyMinOutcome simMeasure simObservedOutcome simTreatmentProxy
      simTreatment simCovariate false ⟨0, Nat.zero_lt_one⟩ = 26 / 11 := by
    rw [treatmentProxyMinOutcome_def, inf'_bool]
    simp only [simCondExp_eq, Fintype.sum_prod_type, Fintype.sum_bool, simWeightNum,
      simObservedOutcome_apply, simPotentialOutcome_apply, simTreatmentProxy_apply,
      simTreatment_apply, simCovariate_apply]; norm_num
  have hZmax : treatmentProxyMaxOutcome simMeasure simObservedOutcome simTreatmentProxy
      simTreatment simCovariate false ⟨0, Nat.zero_lt_one⟩ = 10 / 3 := by
    rw [treatmentProxyMaxOutcome_def, sup'_bool]
    simp only [simCondExp_eq, Fintype.sum_prod_type, Fintype.sum_bool, simWeightNum,
      simObservedOutcome_apply, simPotentialOutcome_apply, simTreatmentProxy_apply,
      simTreatment_apply, simCovariate_apply]; norm_num
  have hrDmin : doubleProxyMinRatio simMeasure simOutcomeProxy simTreatmentProxy simTreatment
      simCovariate false ⟨0, Nat.zero_lt_one⟩ = 25 / 33 := by
    rw [doubleProxyMinRatio_def, inf'_bool_prod]
    simp only [simCondProb_eq, Fintype.sum_prod_type, Fintype.sum_bool, simWeightNum,
      simOutcomeProxy_apply, simTreatmentProxy_apply, simTreatment_apply, simCovariate_apply]
    norm_num
  have hrDmax : doubleProxyMaxRatio simMeasure simOutcomeProxy simTreatmentProxy simTreatment
      simCovariate false ⟨0, Nat.zero_lt_one⟩ = 35 / 27 := by
    rw [doubleProxyMaxRatio_def, sup'_bool_prod]
    simp only [simCondProb_eq, Fintype.sum_prod_type, Fintype.sum_bool, simWeightNum,
      simOutcomeProxy_apply, simTreatmentProxy_apply, simTreatment_apply, simCovariate_apply]
    norm_num
  rw [outcomeProxyCondLowerBound_def, outcomeProxyCondUpperBound_def,
    treatmentProxyCondLowerBound_def, treatmentProxyCondUpperBound_def,
    doubleProxyCondLowerBound_def, doubleProxyCondUpperBound_def]
  simp only [Bool.not_false, simCovariate_apply, and_true, hrWmin, hrWmax, hZmin, hZmax, hrDmin,
    hrDmax, hY0, condExpEvent_const _ hA1]
  norm_num

end StrictlyInformativeBounds

end
end Papers.arxiv_2304_04374
