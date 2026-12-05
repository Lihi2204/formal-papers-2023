module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar and Aaditya Ramdas, "Reducing sequential change detection to sequential
estimation", arXiv:2309.09111 (v2), https://arxiv.org/abs/2309.09111. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Sequential.EDetector
public import Papers.arxiv_2309_09111.Lorden

import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Average Run Length Control for the Repeated-FCS Detector

This module formalizes Theorem 2.2 (average run length control) and its three-step e-detector proof
for the repeated forward confidence sequence (repeated-FCS) change-point detector:

- **Forward-intersection conditional CS transfer**: if `C m` is an `m`-conditional
  `(1 - α)`-confidence sequence for `θ₀`, then its forward running intersection
  `forwardRunningIntersection C m` is also an `m`-conditional `(1 - α)`-confidence sequence for
  `θ₀` (`IsConditionalConfidenceSequence.forwardRunningIntersection`).
- **Attached e-processes and e-detector (`repeatedFCSEProcess`, `repeatedFCSEDetector`)**:
  attaching `csEProcess (forwardRunningIntersection C m) θ₀ m α` to each active confidence sequence
  yields `m`-conditional e-processes whose sum `repeatedFCSEDetector C θ₀ α` is an e-detector
  (`isEDetector_repeatedFCSEDetector`).
- **Pathwise dominance and ARL lower bounds**: when `θ₀ ∈ Θ₀` and `0 < α`, stopping by time `n`
  under `repeatedFCSStoppingTime Θ₀ C` forces `1 / α ≤ repeatedFCSEDetector C θ₀ α n ω`, giving
  `eDetectorStoppingTime (repeatedFCSEDetector C θ₀ α) (1 / α) ω ≤ repeatedFCSStoppingTime Θ₀ C ω`
  and the ARL lower bound
  `ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (repeatedFCSStoppingTime Θ₀ C ω) ∂P`, with
  real-valued `toReal` form, non-partitioned specialization (`nonPartitionedFCSStoppingTime`),
  direct-intersection specialization (`repeatedFCSDirectStoppingTime`), and composite-null Lorden
  ARL transfer (`ofReal_one_div_le_lintegral_lordenStoppingTime`).
- **Sharpness and positive witnesses**: `exists_unconditional_cs_repeatedFCS_arl_lt` constructs
  a stationary real-valued process on `ℕ → ℝ` (`Θ = ℝ`, `θ₀ = 1 / 2`) with a translation-invariant
  family `C` where every `C m` is an unconditional level-`(1 - 2⁻¹)` confidence sequence, yet
  `C 1` fails `1`-conditional coverage and the repeated-FCS stopping time has expected run length
  `3 / 2 < 2 = 1 / 2⁻¹`, while `exists_nontrivial_repeatedFCS_arl_witness` exhibits an
  infinite-horizon Bernoulli `(1 / 2)` process satisfying all hypotheses of the ARL theorem with
  exact finite ARL `= 2`.

## Main declarations

- `Papers.arxiv_2309_09111.IsConditionalConfidenceSequence.forwardRunningIntersection`,
  `Papers.arxiv_2309_09111.repeatedFCSEProcess`, `Papers.arxiv_2309_09111.repeatedFCSEDetector`,
  `Papers.arxiv_2309_09111.isEDetector_repeatedFCSEDetector`.
- `Papers.arxiv_2309_09111.repeatedFCSStoppingTime_le_imp_eDetectorStoppingTime_le`,
  `Papers.arxiv_2309_09111.eDetectorStoppingTime_repeatedFCSEDetector_le`,
  `Papers.arxiv_2309_09111.ofReal_one_div_le_lintegral_repeatedFCSStoppingTime`,
  `Papers.arxiv_2309_09111.one_div_le_toReal_lintegral_repeatedFCSStoppingTime`,
  `Papers.arxiv_2309_09111.ofReal_one_div_le_lintegral_nonPartitionedFCSStoppingTime`,
  `Papers.arxiv_2309_09111.ofReal_one_div_le_lintegral_repeatedFCSDirectStoppingTime`,
  `Papers.arxiv_2309_09111.ofReal_one_div_le_lintegral_lordenStoppingTime`.
- `Papers.arxiv_2309_09111.exists_unconditional_cs_repeatedFCS_arl_lt`,
  `Papers.arxiv_2309_09111.exists_nontrivial_repeatedFCS_arl_witness`.

## Source correspondence

From `main.tex` (`arXiv:2309.09111v2`):

- `\label{prop:arl-control}` and `\label{eq:arl-lower-bound}`:
  `ofReal_one_div_le_lintegral_repeatedFCSStoppingTime`,
  `one_div_le_toReal_lintegral_repeatedFCSStoppingTime`,
  `ofReal_one_div_le_lintegral_nonPartitionedFCSStoppingTime`,
  `ofReal_one_div_le_lintegral_repeatedFCSDirectStoppingTime`,
  `exists_unconditional_cs_repeatedFCS_arl_lt`,
  `exists_nontrivial_repeatedFCS_arl_witness`.
- `\label{sec:lorden}` (composite-null ARL remark):
  `ofReal_one_div_le_lintegral_lordenStoppingTime`.
- `\label{proof:arl-control}` and `\label{eq:e-detector-1}`:
  `repeatedFCSEProcess`, `repeatedFCSEDetector`, `isEDetector_repeatedFCSEDetector`,
  `repeatedFCSStoppingTime_le_imp_eDetectorStoppingTime_le`,
  `eDetectorStoppingTime_repeatedFCSEDetector_le`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2309_09111

/-! ### Conditional confidence sequences and e-detectors for repeated-FCS -/

section ARLControl

variable {Ω Θ : Type*} {mΩ : MeasurableSpace Ω}

/-- If `C m` is an `m`-conditional `(1 - α)`-confidence sequence for `θ₀` on `(Ω, ℱ, P)`, then its
forward running intersection `forwardRunningIntersection C m` is also an `m`-conditional
`(1 - α)`-confidence sequence for `θ₀`. -/
theorem IsConditionalConfidenceSequence.forwardRunningIntersection {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} {C : ℕ → ℕ → Ω → Set Θ} {θ₀ : Θ} {m : ℕ} {α : ℝ}
    (h : IsConditionalConfidenceSequence ℱ P (C m) θ₀ m α) :
    IsConditionalConfidenceSequence ℱ P (Papers.arxiv_2309_09111.forwardRunningIntersection C m)
      θ₀ m α := by
  refine ⟨fun n ↦ ?_, fun A hA ↦ ?_⟩
  · have heq : {ω | θ₀ ∈ Papers.arxiv_2309_09111.forwardRunningIntersection C m n ω} =
        ⋂ i ∈ Set.Ioc m n, {ω | θ₀ ∈ C m i ω} := by
      ext ω
      simp
    exact heq ▸ MeasurableSet.biInter (to_countable _) fun i hi ↦
      ℱ.mono hi.2 _ (h.measurableSet_mem i)
  · have hset :
        {ω | ∃ n : ℕ, m < n ∧ θ₀ ∉ Papers.arxiv_2309_09111.forwardRunningIntersection C m n ω} =
          {ω | ∃ n : ℕ, m < n ∧ θ₀ ∉ C m n ω} := by
      ext ω
      exact exists_lt_notMem_forwardRunningIntersection_iff
    exact hset ▸ h.measure_inter_exists_notMem_le hA

/-- The all-or-nothing e-process attached to the `m`-th forward running intersection
`forwardRunningIntersection C m` at parameter `θ₀` and level `α`. -/
noncomputable def repeatedFCSEProcess (C : ℕ → ℕ → Ω → Set Θ) (θ₀ : Θ) (m : ℕ) (α : ℝ) :
    ℕ → Ω → ℝ :=
  csEProcess (forwardRunningIntersection C m) θ₀ m α

/-- Definitional formula for `repeatedFCSEProcess`. -/
lemma repeatedFCSEProcess_def (C : ℕ → ℕ → Ω → Set Θ) (θ₀ : Θ) (m : ℕ) (α : ℝ) :
    repeatedFCSEProcess C θ₀ m α = csEProcess (forwardRunningIntersection C m) θ₀ m α :=
  rfl

/-- Pointwise evaluation of `repeatedFCSEProcess`. -/
@[simp, grind =]
lemma repeatedFCSEProcess_apply (C : ℕ → ℕ → Ω → Set Θ) (θ₀ : Θ) (m : ℕ) (α : ℝ) (n : ℕ)
    (ω : Ω) :
    repeatedFCSEProcess C θ₀ m α n ω =
      csEProcess (forwardRunningIntersection C m) θ₀ m α n ω :=
  rfl

/-- The e-detector attached to the repeated-FCS family `C` at parameter `θ₀` and level `α`,
formed by summing the conditional e-processes `repeatedFCSEProcess C θ₀ m α` over `m < n`. -/
noncomputable def repeatedFCSEDetector (C : ℕ → ℕ → Ω → Set Θ) (θ₀ : Θ) (α : ℝ) :
    ℕ → Ω → ℝ :=
  sumEDetector fun m ↦ repeatedFCSEProcess C θ₀ m α

/-- Definitional formula for `repeatedFCSEDetector`. -/
lemma repeatedFCSEDetector_def (C : ℕ → ℕ → Ω → Set Θ) (θ₀ : Θ) (α : ℝ) :
    repeatedFCSEDetector C θ₀ α = sumEDetector fun m ↦ repeatedFCSEProcess C θ₀ m α :=
  rfl

/-- Pointwise evaluation of `repeatedFCSEDetector`. -/
@[simp, grind =]
lemma repeatedFCSEDetector_apply (C : ℕ → ℕ → Ω → Set Θ) (θ₀ : Θ) (α : ℝ) (n : ℕ) (ω : Ω) :
    repeatedFCSEDetector C θ₀ α n ω =
      sumEDetector (fun m ↦ repeatedFCSEProcess C θ₀ m α) n ω :=
  rfl

/-- For `0 < α`, if each `C m` is an `m`-conditional `(1 - α)`-confidence sequence for `θ₀` on
`(Ω, ℱ, P)`, then `repeatedFCSEProcess C θ₀ m α` is an `m`-conditional e-process. -/
theorem isConditionalEProcess_repeatedFCSEProcess {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {C : ℕ → ℕ → Ω → Set Θ} {θ₀ : Θ} {m : ℕ} {α : ℝ} (hα : 0 < α)
    (hC : IsConditionalConfidenceSequence ℱ P (C m) θ₀ m α) :
    IsConditionalEProcess (repeatedFCSEProcess C θ₀ m α) ℱ P m :=
  (IsConditionalConfidenceSequence.forwardRunningIntersection hC).isConditionalEProcess_csEProcess
    hα

/-- For `0 < α`, if each `C m` is an `m`-conditional `(1 - α)`-confidence sequence for `θ₀` on
`(Ω, ℱ, P)`, then `repeatedFCSEDetector C θ₀ α` is an e-detector on `(Ω, ℱ, P)`. -/
theorem isEDetector_repeatedFCSEDetector {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {C : ℕ → ℕ → Ω → Set Θ} {θ₀ : Θ} {α : ℝ} (hα : 0 < α)
    (hC : ∀ m, IsConditionalConfidenceSequence ℱ P (C m) θ₀ m α) :
    IsEDetector (repeatedFCSEDetector C θ₀ α) ℱ P :=
  isEDetector_sumEDetector fun m ↦ isConditionalEProcess_repeatedFCSEProcess hα (hC m)

/-- **Detector level-set inclusion**: if `θ₀ ∈ Θ₀` and `0 < α`, then stopping by time `n` under
`repeatedFCSStoppingTime Θ₀ C` forces `1 / α ≤ repeatedFCSEDetector C θ₀ α n ω` and hence
`eDetectorStoppingTime (repeatedFCSEDetector C θ₀ α) (1 / α) ω ≤ n`. -/
theorem repeatedFCSStoppingTime_le_imp_eDetectorStoppingTime_le {Θ₀ : Set Θ}
    {C : ℕ → ℕ → Ω → Set Θ} {θ₀ : Θ} (hθ₀ : θ₀ ∈ Θ₀) {α : ℝ} (hα : 0 < α) {n : ℕ} {ω : Ω}
    (hτ : repeatedFCSStoppingTime Θ₀ C ω ≤ (n : WithTop ℕ)) :
    eDetectorStoppingTime (repeatedFCSEDetector C θ₀ α) (1 / α) ω ≤ (n : WithTop ℕ) := by
  obtain ⟨hn1, hemp⟩ := repeatedFCSStoppingTime_le_iff.mp hτ
  have hnot_inter : θ₀ ∉ repeatedFCSRunningInter Θ₀ C n ω := hemp ▸ notMem_empty θ₀
  rw [repeatedFCSRunningInter_eq_directInter_forwardRunningIntersection,
    mem_repeatedFCSDirectInter_iff] at hnot_inter
  push Not at hnot_inter
  obtain ⟨m, hmn, hnot_m⟩ := hnot_inter hθ₀
  have hm_mem : m ∈ Finset.range n := Finset.mem_range.mpr hmn
  have hterm : repeatedFCSEProcess C θ₀ m α n ω = 1 / α := by
    rw [repeatedFCSEProcess_apply, csEProcess_of_lt_notMem hmn hnot_m]
  have hle_sum : repeatedFCSEProcess C θ₀ m α n ω ≤ repeatedFCSEDetector C θ₀ α n ω := by
    rw [repeatedFCSEDetector_apply, sumEDetector_def]
    exact Finset.single_le_sum (f := fun j ↦ repeatedFCSEProcess C θ₀ j α n ω)
      (fun j _ ↦ csEProcess_nonneg hα.le n ω) hm_mem
  exact eDetectorStoppingTime_le_iff.mpr ⟨n, le_rfl, hterm ▸ hle_sum⟩

/-- Pathwise set-inclusion form of `repeatedFCSStoppingTime_le_imp_eDetectorStoppingTime_le`. -/
theorem setOf_repeatedFCSStoppingTime_le_subset_eDetectorStoppingTime_le {Θ₀ : Set Θ}
    {C : ℕ → ℕ → Ω → Set Θ} {θ₀ : Θ} (hθ₀ : θ₀ ∈ Θ₀) {α : ℝ} (hα : 0 < α) (n : ℕ) :
    {ω | repeatedFCSStoppingTime Θ₀ C ω ≤ (n : WithTop ℕ)} ⊆
      {ω | eDetectorStoppingTime (repeatedFCSEDetector C θ₀ α) (1 / α) ω ≤ (n : WithTop ℕ)} :=
  fun _ hτ ↦ repeatedFCSStoppingTime_le_imp_eDetectorStoppingTime_le hθ₀ hα hτ

/-- **Pathwise stochastic dominance**: for `θ₀ ∈ Θ₀` and `0 < α`, the e-detector stopping time
`eDetectorStoppingTime (repeatedFCSEDetector C θ₀ α) (1 / α)` is pointwise at most
`repeatedFCSStoppingTime Θ₀ C`. -/
theorem eDetectorStoppingTime_repeatedFCSEDetector_le {Θ₀ : Set Θ}
    (C : ℕ → ℕ → Ω → Set Θ) {θ₀ : Θ} (hθ₀ : θ₀ ∈ Θ₀) {α : ℝ} (hα : 0 < α) (ω : Ω) :
    eDetectorStoppingTime (repeatedFCSEDetector C θ₀ α) (1 / α) ω ≤
      repeatedFCSStoppingTime Θ₀ C ω := by
  cases hτ : repeatedFCSStoppingTime Θ₀ C ω with
  | top => exact le_top
  | coe n =>
    exact repeatedFCSStoppingTime_le_imp_eDetectorStoppingTime_le hθ₀ hα (hτ ▸ le_rfl)

/-- **Average run length control for repeated-FCS (`ℝ≥0∞` form)**: on a filtered probability
space `(Ω, ℱ, P)`, if `0 < α`, `θ₀ ∈ Θ₀`, and each `C m` is an `m`-conditional
`(1 - α)`-confidence sequence for `θ₀`, then
`ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (repeatedFCSStoppingTime Θ₀ C ω) ∂P`. -/
theorem ofReal_one_div_le_lintegral_repeatedFCSStoppingTime {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ}
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ Θ₀) {α : ℝ} (hα : 0 < α)
    (hC : ∀ m, IsConditionalConfidenceSequence ℱ P (C m) θ₀ m α) :
    ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (repeatedFCSStoppingTime Θ₀ C ω) ∂P :=
  (isEDetector_repeatedFCSEDetector hα hC).ofReal_le_lintegral_of_le (1 / α)
    (eDetectorStoppingTime_repeatedFCSEDetector_le C hθ₀ hα)

/-- **Average run length control for repeated-FCS (real-valued `toReal` form)**: under the
hypotheses of `ofReal_one_div_le_lintegral_repeatedFCSStoppingTime`, whenever the expected stopping
time is finite, `1 / α ≤ (∫⁻ ω, ENat.toENNReal (repeatedFCSStoppingTime Θ₀ C ω) ∂P).toReal`. -/
theorem one_div_le_toReal_lintegral_repeatedFCSStoppingTime {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ}
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ Θ₀) {α : ℝ} (hα : 0 < α)
    (hC : ∀ m, IsConditionalConfidenceSequence ℱ P (C m) θ₀ m α)
    (hfin : ∫⁻ ω, ENat.toENNReal (repeatedFCSStoppingTime Θ₀ C ω) ∂P ≠ ⊤) :
    1 / α ≤ (∫⁻ ω, ENat.toENNReal (repeatedFCSStoppingTime Θ₀ C ω) ∂P).toReal := by
  simpa only [ENNReal.toReal_ofReal (one_div_nonneg.mpr hα.le)] using
    ENNReal.toReal_mono hfin (ofReal_one_div_le_lintegral_repeatedFCSStoppingTime hθ₀ hα hC)

/-- **Average run length control for non-partitioned repeated-FCS (`Θ₀ = Set.univ`)**: on a
filtered probability space `(Ω, ℱ, P)`, if `0 < α` and each `C m` is an `m`-conditional
`(1 - α)`-confidence sequence for `θ₀`, then
`ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (nonPartitionedFCSStoppingTime C ω) ∂P`. -/
theorem ofReal_one_div_le_lintegral_nonPartitionedFCSStoppingTime {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {C : ℕ → ℕ → Ω → Set Θ}
    (θ₀ : Θ) {α : ℝ} (hα : 0 < α)
    (hC : ∀ m, IsConditionalConfidenceSequence ℱ P (C m) θ₀ m α) :
    ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (nonPartitionedFCSStoppingTime C ω) ∂P :=
  ofReal_one_div_le_lintegral_repeatedFCSStoppingTime (mem_univ θ₀) hα hC

/-- **Average run length control for direct-intersection repeated-FCS**: since
`repeatedFCSStoppingTime Θ₀ C ≤ repeatedFCSDirectStoppingTime Θ₀ C` unconditionally (and they
coincide under nestedness), the `1 / α` ARL lower bound holds for `repeatedFCSDirectStoppingTime`
without even requiring nestedness. -/
theorem ofReal_one_div_le_lintegral_repeatedFCSDirectStoppingTime {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ}
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ Θ₀) {α : ℝ} (hα : 0 < α)
    (hC : ∀ m, IsConditionalConfidenceSequence ℱ P (C m) θ₀ m α) :
    ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (repeatedFCSDirectStoppingTime Θ₀ C ω) ∂P :=
  (ofReal_one_div_le_lintegral_repeatedFCSStoppingTime hθ₀ hα hC).trans
    (lintegral_mono fun ω ↦
      ENat.toENNReal_mono (repeatedFCSStoppingTime_le_directStoppingTime Θ₀ C ω))

/-- **Average run length control for Lorden's composite-null repeated-test scheme**: by
`repeatedFCSStoppingTime_le_lordenStoppingTime`, the `1 / α` ARL lower bound transfers directly to
`lordenStoppingTime Θ₀ C` for any composite null `Θ₀` containing `θ₀`. -/
theorem ofReal_one_div_le_lintegral_lordenStoppingTime {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ}
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ Θ₀) {α : ℝ} (hα : 0 < α)
    (hC : ∀ m, IsConditionalConfidenceSequence ℱ P (C m) θ₀ m α) :
    ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (lordenStoppingTime Θ₀ C ω) ∂P :=
  (ofReal_one_div_le_lintegral_repeatedFCSStoppingTime hθ₀ hα hC).trans
    (lintegral_mono fun ω ↦
      ENat.toENNReal_mono (repeatedFCSStoppingTime_le_lordenStoppingTime Θ₀ C ω))

end ARLControl

/-! ### Counterexample for unconditional-only CSs and positive Bernoulli witness -/

section Witnesses

private noncomputable abbrev bernoulliARL (p : NNReal) (hp : p ≤ 1) : Measure Bool :=
  bernoulliMeasure true false ⟨p, p.coe_nonneg, hp⟩

private lemma integral_bernoulliARL (p : ℝ≥0) (hp : p ≤ 1) (g : Bool → ℝ) :
    ∫ b, g b ∂bernoulliARL p hp = (p : ℝ) * g true + ((1 : ℝ) - p) * g false := by
  simp [bernoulliARL, integral_bernoulliMeasure, smul_eq_mul]

/-- **Sharpness counterexample for unconditional-only confidence sequences**: on `Ω = ℕ → ℝ`,
`Θ = ℝ`, under the stationary process `P = (1 / 2) δ_{ωA} + (1 / 2) δ_{ωB}` alternating between
`0` and `1` (with marginal mean `1 / 2`) and prefix filtration `ℱ`, there exists a
translation-invariant family `C : ℕ → ℕ → (ℕ → ℝ) → Set ℝ` of nested confidence sequences such
that every `C m` satisfies unconditional level-`(1 - 2⁻¹)` time-uniform coverage
(`IsConfidenceSequence ℱ (fun _ : ℝ ↦ P) (C m) 2⁻¹`) and `C 0` satisfies `0`-conditional
coverage for `1 / 2`, yet `C 1` fails `1`-conditional coverage for `1 / 2` and the
non-partitioned repeated-FCS stopping time has expected run length `3 / 2 < 2 = 1 / 2⁻¹`. -/
theorem exists_unconditional_cs_repeatedFCS_arl_lt :
    Nontrivial (ℕ → ℝ) ∧
      ∃ (P : Measure (ℕ → ℝ))
        (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
        (C : ℕ → ℕ → (ℕ → ℝ) → Set ℝ),
        IsProbabilityMeasure P ∧
        P.map (fun ω k ↦ ω (k + 1)) = P ∧
        (∀ k, ∫ ω, ω k ∂P = (1 / 2 : ℝ)) ∧
        (∀ m, IsConfidenceSequence ℱ (fun _ : ℝ ↦ P) (C m) (2⁻¹ : ℝ)) ∧
        (∀ m i j ω, m < i → i ≤ j → C m j ω ⊆ C m i ω) ∧
        IsConditionalConfidenceSequence ℱ P (C 0) (1 / 2 : ℝ) 0 (2⁻¹ : ℝ) ∧
        ¬ IsConditionalConfidenceSequence ℱ P (C 1) (1 / 2 : ℝ) 1 (2⁻¹ : ℝ) ∧
        ∫⁻ ω, ENat.toENNReal (nonPartitionedFCSStoppingTime C ω) ∂P =
          ENNReal.ofReal (3 / 2 : ℝ) ∧
        ENNReal.ofReal (3 / 2 : ℝ) < ENNReal.ofReal (1 / (2⁻¹ : ℝ)) := by
  let ωA : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 0 else 1
  let ωB : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 1 else 0
  let P : Measure (ℕ → ℝ) :=
    ENNReal.ofReal (1 / 2) • Measure.dirac ωA + ENNReal.ofReal (1 / 2) • Measure.dirac ωB
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hX_amb (k : ℕ) : Measurable (X k) := measurable_pi_apply k
  let ℱ := prefixFiltration X hX_amb
  let C : ℕ → ℕ → (ℕ → ℝ) → Set ℝ := fun m n ω ↦
    if m < n ∧ X m ω = 1 then ∅ else Set.univ
  have hstat : P.map (fun ω k ↦ ω (k + 1)) = P := by
    let shift : (ℕ → ℝ) → (ℕ → ℝ) := fun ω k ↦ ω (k + 1)
    have hshift_meas : Measurable shift :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
    have hshiftA : shift ωA = ωB := by
      ext k
      simp only [shift, ωA, ωB]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]
    have hshiftB : shift ωB = ωA := by
      ext k
      simp only [shift, ωA, ωB]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]
    change P.map shift = P
    dsimp only [P]
    rw [Measure.map_add _ _ hshift_meas, Measure.map_smul _ hshift_meas.aemeasurable,
      Measure.map_smul _ hshift_meas.aemeasurable, Measure.map_dirac' hshift_meas,
      Measure.map_dirac' hshift_meas, hshiftA, hshiftB, add_comm]
  have hmean (k : ℕ) : ∫ ω, ω k ∂P = (1 / 2 : ℝ) := by
    dsimp only [P]
    have h1 : Integrable (fun ω : ℕ → ℝ ↦ ω k) (ENNReal.ofReal (1 / 2) • Measure.dirac ωA) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (fun ω : ℕ → ℝ ↦ ω k) (ENNReal.ofReal (1 / 2) • Measure.dirac ωB) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [ωA, ωB, hk]
  have hC_meas (m : ℕ) (θ : ℝ) (n : ℕ) : MeasurableSet[ℱ n] {ω | θ ∈ C m n ω} := by
    by_cases hmn : m < n
    · have heq : {ω | θ ∈ C m n ω} = (X m) ⁻¹' ({1} : Set ℝ)ᶜ := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_singleton_iff, C]
        by_cases hX : X m ω = 1 <;> simp [hmn, hX]
      rw [heq]
      exact (measurable_prefixFiltration_of_lt X hX_amb hmn) (measurableSet_singleton 1).compl
    · have huniv : {ω | θ ∈ C m n ω} = Set.univ := by
        ext ω; simp [C, hmn]
      exact huniv ▸ @MeasurableSet.univ (ℕ → ℝ) (ℱ n)
  have hmiss_eq (m : ℕ) (θ : ℝ) :
      {ω : ℕ → ℝ | ∃ n : ℕ, θ ∉ C m n ω} = {ω : ℕ → ℝ | X m ω = 1} := by
    ext ω
    simp only [mem_ofPred_eq, C]
    constructor
    · rintro ⟨n, hn⟩
      by_cases h : m < n ∧ X m ω = 1
      · exact h.2
      · rw [ite_eq_right h] at hn
        exact absurd (mem_univ _) hn
    · intro hX
      refine ⟨m + 1, ?_⟩
      rw [ite_eq_left ⟨Nat.lt_succ_self m, hX⟩]
      exact notMem_empty θ
  have hP_miss (m : ℕ) : P {ω : ℕ → ℝ | X m ω = 1} = ENNReal.ofReal (2⁻¹ : ℝ) := by
    have hmeas : MeasurableSet {ω : ℕ → ℝ | X m ω = 1} :=
      measurableSet_eq_fun (hX_amb m) measurable_const
    dsimp only [P]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' ωA hmeas, Measure.dirac_apply' ωB hmeas]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hA : ωA ∉ {ω : ℕ → ℝ | X m ω = 1} := by simp [X, ωA, hm]
      have hB : ωB ∈ {ω : ℕ → ℝ | X m ω = 1} := by simp [X, ωB, hm]
      rw [Set.indicator_of_notMem hA, Set.indicator_of_mem hB, Pi.one_apply, mul_zero, zero_add,
        mul_one]
      norm_num
    · have hA : ωA ∈ {ω : ℕ → ℝ | X m ω = 1} := by simp [X, ωA, hm]
      have hB : ωB ∉ {ω : ℕ → ℝ | X m ω = 1} := by simp [X, ωB, hm]
      rw [Set.indicator_of_mem hA, Set.indicator_of_notMem hB, Pi.one_apply, mul_one, mul_zero,
        add_zero]
      norm_num
  have hC_cs : ∀ m, IsConfidenceSequence ℱ (fun _ : ℝ ↦ P) (C m) (2⁻¹ : ℝ) := fun m ↦ by
    refine ⟨fun θ n ↦ hC_meas m θ n, fun θ ↦ ?_⟩
    rw [hmiss_eq m θ, measureReal_def, hP_miss m, ENNReal.toReal_ofReal (by norm_num)]
  have hC_nested : ∀ m i j ω, m < i → i ≤ j → C m j ω ⊆ C m i ω := by
    intro m i j ω hmi hij θ hθ
    have hmj : m < j := hmi.trans_le hij
    by_cases hX : X m ω = 1
    · simp [C, hmj, hX] at hθ
    · simp [C, hmi, hX]
  have hC0_cond : IsConditionalConfidenceSequence ℱ P (C 0) (1 / 2 : ℝ) 0 (2⁻¹ : ℝ) := by
    refine ⟨hC_meas 0 (1 / 2 : ℝ), fun A hA ↦ ?_⟩
    have hA_bot : MeasurableSet[⊥] A := by
      have h0 : ℱ 0 = ⊥ := prefixFiltration_zero X hX_amb
      rwa [← h0]
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA_bot with rfl | rfl
    · simp
    · rw [univ_inter, measure_univ, mul_one]
      have heq : {ω : ℕ → ℝ | ∃ n : ℕ, 0 < n ∧ (1 / 2 : ℝ) ∉ C 0 n ω} =
          {ω : ℕ → ℝ | X 0 ω = 1} := by
        ext ω
        simp only [mem_ofPred_eq, C]
        constructor
        · rintro ⟨n, hn, hnot⟩
          by_contra hne
          rw [ite_eq_right (fun h ↦ hne h.2)] at hnot
          exact hnot (mem_univ _)
        · intro hX
          refine ⟨1, Nat.zero_lt_one, ?_⟩
          rw [ite_eq_left ⟨Nat.zero_lt_one, hX⟩]
          exact notMem_empty _
      rw [heq, hP_miss 0]
  have hC1_not_cond : ¬ IsConditionalConfidenceSequence ℱ P (C 1) (1 / 2 : ℝ) 1 (2⁻¹ : ℝ) :=
      fun h1 ↦ by
    let A : Set (ℕ → ℝ) := (X 0) ⁻¹' {0}
    have hA_meas1 : MeasurableSet[ℱ 1] A :=
      (measurable_prefixFiltration_of_lt X hX_amb Nat.zero_lt_one) (measurableSet_singleton 0)
    have hle := h1.measure_inter_exists_notMem_le hA_meas1
    have hS_meas : MeasurableSet (A ∩ {ω | ∃ n : ℕ, 1 < n ∧ (1 / 2 : ℝ) ∉ C 1 n ω}) := by
      have heq : A ∩ {ω | ∃ n : ℕ, 1 < n ∧ (1 / 2 : ℝ) ∉ C 1 n ω} =
          A ∩ {ω | X 1 ω = 1} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, C, and_congr_right_iff]
        intro _
        constructor
        · rintro ⟨n, hn, hnot⟩
          by_contra hne
          rw [ite_eq_right (fun h ↦ hne h.2)] at hnot
          exact hnot (mem_univ _)
        · intro hX
          refine ⟨2, Nat.one_lt_two, ?_⟩
          rw [ite_eq_left ⟨Nat.one_lt_two, hX⟩]
          exact notMem_empty _
      rw [heq]
      exact ((hX_amb 0) (measurableSet_singleton 0)).inter
        (measurableSet_eq_fun (hX_amb 1) measurable_const)
    have hA_amb : MeasurableSet A := (hX_amb 0) (measurableSet_singleton 0)
    have hPA : P A = ENNReal.ofReal (2⁻¹ : ℝ) := by
      dsimp only [P]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' ωA hA_amb, Measure.dirac_apply' ωB hA_amb]
      have hA_in : ωA ∈ A := by simp [A, X, ωA]
      have hB_out : ωB ∉ A := by simp [A, X, ωB]
      rw [Set.indicator_of_mem hA_in, Set.indicator_of_notMem hB_out, Pi.one_apply, mul_one,
        mul_zero, add_zero]
      norm_num
    have hPS :
        P (A ∩ {ω | ∃ n : ℕ, 1 < n ∧ (1 / 2 : ℝ) ∉ C 1 n ω}) = ENNReal.ofReal (2⁻¹ : ℝ) := by
      dsimp only [P]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' ωA hS_meas, Measure.dirac_apply' ωB hS_meas]
      have hA_in : ωA ∈ A ∩ {ω | ∃ n : ℕ, 1 < n ∧ (1 / 2 : ℝ) ∉ C 1 n ω} :=
        ⟨by simp [A, X, ωA], ⟨2, by omega, by simp [C, X, ωA]⟩⟩
      have hB_out : ωB ∉ A ∩ {ω | ∃ n : ℕ, 1 < n ∧ (1 / 2 : ℝ) ∉ C 1 n ω} := by
        intro hmem; have := hmem.1; simp [A, X, ωB] at this
      rw [Set.indicator_of_mem hA_in, Set.indicator_of_notMem hB_out, Pi.one_apply, mul_one,
        mul_zero, add_zero]
      norm_num
    rw [hPS, hPA, ← ENNReal.ofReal_mul (by norm_num)] at hle
    have hnum : (2⁻¹ : ℝ) ≤ 2⁻¹ * 2⁻¹ := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
    norm_num at hnum
  have hτ_B : nonPartitionedFCSStoppingTime C ωB = 1 := by
    refine le_antisymm ?_ (one_le_repeatedFCSStoppingTime Set.univ C ωB)
    rw [nonPartitionedFCSStoppingTime_apply]
    change repeatedFCSStoppingTime Set.univ C ωB ≤ ((1 : ℕ) : WithTop ℕ)
    rw [repeatedFCSStoppingTime_le_iff]
    refine ⟨le_rfl, eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ ?_⟩
    rw [mem_repeatedFCSRunningInter_iff] at hθ
    have hmem : θ ∈ C 0 1 ωB := hθ.2 0 (by omega) 1 (by omega) le_rfl
    simp [C, X, ωB] at hmem
  have hτ_A : nonPartitionedFCSStoppingTime C ωA = 2 := by
    have h1_lt : ((1 : ℕ) : WithTop ℕ) < nonPartitionedFCSStoppingTime C ωA := by
      rw [nonPartitionedFCSStoppingTime_apply, lt_repeatedFCSStoppingTime_iff]
      intro _
      refine ⟨0, mem_repeatedFCSRunningInter_iff.mpr ⟨mem_univ _, fun m hm1 i hmi hi1 ↦ ?_⟩⟩
      obtain rfl : m = 0 := by omega
      obtain rfl : i = 1 := by omega
      simp [C, X, ωA]
    have h2_le : ((2 : ℕ) : WithTop ℕ) ≤ nonPartitionedFCSStoppingTime C ωA := by
      cases hτ : nonPartitionedFCSStoppingTime C ωA with
      | top => exact le_top
      | coe k =>
        rw [hτ] at h1_lt
        exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp h1_lt)
    have hle_2 : nonPartitionedFCSStoppingTime C ωA ≤ ((2 : ℕ) : WithTop ℕ) := by
      rw [nonPartitionedFCSStoppingTime_apply, repeatedFCSStoppingTime_le_iff]
      refine ⟨by omega, eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ ?_⟩
      rw [mem_repeatedFCSRunningInter_iff] at hθ
      have hmem : θ ∈ C 1 2 ωA := hθ.2 1 (by omega) 2 (by omega) le_rfl
      simp [C, X, ωA] at hmem
    exact le_antisymm hle_2 h2_le
  have harl :
      ∫⁻ ω, ENat.toENNReal (nonPartitionedFCSStoppingTime C ω) ∂P = ENNReal.ofReal (3 / 2 : ℝ) := by
    have he1 : ENat.toENNReal (1 : WithTop ℕ) = 1 :=
      (ENat.toENNReal_coe 1).trans (by norm_num)
    have he2 : ENat.toENNReal (2 : WithTop ℕ) = 2 :=
      (ENat.toENNReal_coe 2).trans (by norm_num)
    dsimp only [P]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac, hτ_A, hτ_B, he2, he1, smul_eq_mul, smul_eq_mul]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num, mul_one,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hlt : ENNReal.ofReal (3 / 2 : ℝ) < ENNReal.ofReal (1 / (2⁻¹ : ℝ)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact ⟨⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩⟩,
    P, ℱ, C, hP_prob, hstat, hmean, hC_cs, hC_nested, hC0_cond, hC1_not_cond, harl, hlt⟩

private lemma condExp_next_coord_fairBoolARL (g : Bool → ℝ) (n : ℕ) :
    (TauCeti.Probability.markovChainLaw (bernoulliARL 2⁻¹ (by norm_num))
        (Kernel.const Bool (bernoulliARL 2⁻¹ (by norm_num))))[
        fun ω : ℕ → Bool ↦ g (ω (n + 1)) | Filtration.piLE n] =ᵐ[
      TauCeti.Probability.markovChainLaw (bernoulliARL 2⁻¹ (by norm_num))
        (Kernel.const Bool (bernoulliARL 2⁻¹ (by norm_num)))]
      fun _ ↦ ∫ b, g b ∂bernoulliARL 2⁻¹ (by norm_num) := by
  let ν := bernoulliARL 2⁻¹ (by norm_num)
  let κ := Kernel.const Bool ν
  let f (y : ℕ → Bool) : ℝ := g (y 1)
  have hf_meas : Measurable f := (measurable_of_countable g).comp (measurable_pi_apply 1)
  have hf_int (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (max ‖g true‖ ‖g false‖)
      (Eventually.of_forall fun y ↦ by cases h : y 1 <;> simp [f, h])
  have _ : IsFiniteMeasure (TauCeti.Probability.markovChainLaw (ν.bind ⇑(κ ^ n)) κ) := by
    rw [← Measure.markovChainLaw_map_shift_iterate]
    infer_instance
  have hshift_fn : (fun ω : ℕ → Bool ↦ g (ω (n + 1))) =
      fun ω ↦ f ((TauCeti.Probability.shift Bool)^[n] ω) := by
    ext ω
    simp only [f, TauCeti.Probability.shift_iterate_apply, Nat.add_comm 1 n]
  have heval (b : Bool) : ∫ y, f y
      ∂TauCeti.Probability.markovChainLaw (Measure.dirac b) κ = ∫ a, g a ∂ν := by
    have hmap : Measure.map (fun y : ℕ → Bool ↦ y 1)
        (TauCeti.Probability.markovChainLaw (Measure.dirac b) κ) = ν := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable]
      simp [κ]
    exact (integral_map (measurable_pi_apply 1).aemeasurable
      (measurable_of_countable g).stronglyMeasurable.aestronglyMeasurable).symm.trans (by rw [hmap])
  rw [hshift_fn]
  filter_upwards [Measure.condExp_shift_iterate_markovChainLaw ν κ n (hf_int _)] with ω hω
  rw [hω, heval]

private lemma measure_inter_next_coord_fairBoolARL (b : Bool) (m : ℕ) {A : Set (ℕ → Bool)}
    (hA : MeasurableSet[Filtration.piLE m] A) :
    TauCeti.Probability.markovChainLaw (bernoulliARL 2⁻¹ (by norm_num))
        (Kernel.const Bool (bernoulliARL 2⁻¹ (by norm_num)))
        (A ∩ {ω : ℕ → Bool | ω (m + 1) = b}) =
      ENNReal.ofReal (2⁻¹ : ℝ) *
        TauCeti.Probability.markovChainLaw (bernoulliARL 2⁻¹ (by norm_num))
          (Kernel.const Bool (bernoulliARL 2⁻¹ (by norm_num))) A := by
  let ν := bernoulliARL 2⁻¹ (by norm_num)
  let P := TauCeti.Probability.markovChainLaw ν (Kernel.const Bool ν)
  let g (x : Bool) : ℝ := if x = b then 1 else 0
  have hg_int : Integrable (fun ω : ℕ → Bool ↦ g (ω (m + 1))) P :=
    Integrable.of_bound
      ((measurable_of_countable g).comp (measurable_pi_apply (m + 1))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by cases ω (m + 1) <;> cases b <;> norm_num [g])
  have hS_meas : MeasurableSet {ω : ℕ → Bool | ω (m + 1) = b} :=
    measurableSet_eq_fun (measurable_pi_apply (m + 1)) measurable_const
  have hA_meas : MeasurableSet A := (Filtration.piLE (X := fun _ : ℕ ↦ Bool)).le m A hA
  have hg_ind : (fun ω : ℕ → Bool ↦ g (ω (m + 1))) =
      {ω : ℕ → Bool | ω (m + 1) = b}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h : ω (m + 1) = b <;> simp [g, h]
  have hreal : P.real (A ∩ {ω : ℕ → Bool | ω (m + 1) = b}) = 2⁻¹ * P.real A := by
    have h1 : ∫ ω in A, g (ω (m + 1)) ∂P = P.real (A ∩ {ω : ℕ → Bool | ω (m + 1) = b}) := by
      rw [hg_ind, setIntegral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    have h2 : ∫ ω in A, g (ω (m + 1)) ∂P = 2⁻¹ * P.real A := by
      rw [← setIntegral_condExp ((Filtration.piLE (X := fun _ : ℕ ↦ Bool)).le m) hg_int hA]
      rw [setIntegral_congr_ae hA_meas
        ((condExp_next_coord_fairBoolARL g m).mono fun _ h _ ↦ h)]
      rw [setIntegral_const, integral_bernoulliARL, smul_eq_mul, mul_comm]
      cases b
      · simp [g, P, ν]; norm_num
      · simp [g, P, ν]
    linarith
  have hmeas_eq (S : Set (ℕ → Bool)) : P S = ENNReal.ofReal (P.real S) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P S)]
  change P (A ∩ {ω : ℕ → Bool | ω (m + 1) = b}) = ENNReal.ofReal (2⁻¹ : ℝ) * P A
  rw [hmeas_eq, hmeas_eq A, hreal, ENNReal.ofReal_mul (by norm_num)]

/-- **Non-degenerate positive infinite-horizon witness**: on `ℕ → Bool` under the i.i.d. fair
Bernoulli `(1 / 2)` law and natural prefix filtration `Filtration.piLE`, the one-step conditional
confidence sequence family `C` satisfies every hypothesis of the repeated-FCS ARL theorem at
`Θ₀ = {()}`, `θ₀ = ()`, `α = 2⁻¹`, yields an `ℱ`-stopping time taking distinct finite values `1`
and `2` (and `⊤` on `fun _ ↦ false`), and attains exact finite ARL
`∫⁻ ω, ENat.toENNReal (repeatedFCSStoppingTime {()} C ω) ∂P = ENNReal.ofReal (1 / 2⁻¹)`. -/
theorem exists_nontrivial_repeatedFCS_arl_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ (P : Measure (ℕ → Bool))
        (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
        (C : ℕ → ℕ → (ℕ → Bool) → Set Unit),
        IsProbabilityMeasure P ∧
        (∀ m, IsConditionalConfidenceSequence ℱ P (C m) () m (2⁻¹ : ℝ)) ∧
        IsEDetector (repeatedFCSEDetector C () (2⁻¹ : ℝ)) ℱ P ∧
        IsStoppingTime ℱ (repeatedFCSStoppingTime {()} C) ∧
        (∃ ω₁ ω₂,
          repeatedFCSStoppingTime {()} C ω₁ = 1 ∧
          repeatedFCSStoppingTime {()} C ω₂ = 2) ∧
        ∫⁻ ω, ENat.toENNReal (repeatedFCSStoppingTime {()} C ω) ∂P =
          ENNReal.ofReal (1 / (2⁻¹ : ℝ)) := by
  let ν := bernoulliARL 2⁻¹ (by norm_num)
  let P := TauCeti.Probability.markovChainLaw ν (Kernel.const Bool ν)
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Bool)
  let C (m n : ℕ) (ω : ℕ → Bool) : Set Unit :=
    if n = m + 1 ∧ ω (m + 1) = true then ∅ else {()}
  let τ := repeatedFCSStoppingTime ({()} : Set Unit) C
  have hC : ∀ m, IsConditionalConfidenceSequence ℱ P (C m) () m (2⁻¹ : ℝ) := fun m ↦ by
    refine ⟨fun n ↦ ?_, fun A hA ↦ ?_⟩
    · by_cases hnm : n = m + 1
      · subst hnm
        have heq : {ω : ℕ → Bool | () ∈ C m (m + 1) ω} = {ω : ℕ → Bool | ω (m + 1) = false} := by
          ext ω; cases h : ω (m + 1) <;> simp [C, h]
        rw [heq]
        exact (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Bool) (m + 1))
          (measurableSet_singleton false)
      · have heq : {ω : ℕ → Bool | () ∈ C m n ω} = Set.univ := by
          ext ω; simp [C, hnm]
        exact heq ▸ MeasurableSet.univ
    · have heq : {ω : ℕ → Bool | ∃ n : ℕ, m < n ∧ () ∉ C m n ω} =
          {ω : ℕ → Bool | ω (m + 1) = true} := by
        ext ω; simp only [mem_ofPred_eq, C]
        refine ⟨?_, fun h ↦ ⟨m + 1, Nat.lt_succ_self m, by simp [h]⟩⟩
        rintro ⟨n, _, hn⟩
        by_cases hnm : n = m + 1
        · subst hnm
          by_contra hne
          simp [hne] at hn
        · simp [hnm] at hn
      rw [heq, measure_inter_next_coord_fairBoolARL true m hA]
  have hM : IsEDetector (repeatedFCSEDetector C () (2⁻¹ : ℝ)) ℱ P :=
    isEDetector_repeatedFCSEDetector (by norm_num) hC
  have hτ_stop : IsStoppingTime ℱ τ := by
    refine isStoppingTime_repeatedFCSStoppingTime fun n _ ↦ ?_
    have heq : {ω : ℕ → Bool | repeatedFCSRunningInter ({()} : Set Unit) C n ω = ∅} =
        ⋃ m ∈ Set.Iio n, ⋃ i ∈ Set.Ioc m n, {ω : ℕ → Bool | () ∉ C m i ω} := by
      ext ω
      simp only [mem_ofPred_eq, eq_empty_iff_forall_notMem, mem_repeatedFCSRunningInter_iff,
        mem_singleton_iff, mem_iUnion, mem_Iio, mem_Ioc, exists_prop]
      constructor
      · intro h
        have hnot : ¬ ∀ m < n, ∀ i, m < i → i ≤ n → () ∈ C m i ω := fun hmem ↦
          h () ⟨trivial, hmem⟩
        push Not at hnot
        obtain ⟨m, hmn, i, hmi, hin, hi⟩ := hnot
        exact ⟨m, hmn, i, ⟨hmi, hin⟩, hi⟩
      · rintro ⟨m, hmn, i, ⟨hmi, hin⟩, hi⟩ θ ⟨_, hθ⟩
        exact hi (hθ m hmn i hmi hin)
    rw [heq]
    exact MeasurableSet.biUnion (to_countable _) fun m _ ↦
      MeasurableSet.biUnion (to_countable _) fun i hi ↦
        ℱ.mono hi.2 _ ((hC m).measurableSet_notMem i)
  have hτ_gt_eq (m : ℕ) : {ω : ℕ → Bool | (m : WithTop ℕ) < τ ω} =
      {ω : ℕ → Bool | ∀ j, 1 ≤ j → j ≤ m → ω j = false} := by
    ext ω
    change (m : WithTop ℕ) < repeatedFCSStoppingTime {()} C ω ↔
      ∀ j, 1 ≤ j → j ≤ m → ω j = false
    rw [lt_repeatedFCSStoppingTime_iff]
    constructor
    · intro h j hj1 hjm
      obtain ⟨θ, hθ⟩ := h (hj1.trans hjm)
      rw [mem_repeatedFCSRunningInter_iff] at hθ
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hmem := hθ.2 r (by omega) (r + 1) (Nat.lt_succ_self r) hjm
      cases hval : ω (r + 1) with
      | false => rfl
      | true => simp [C, hval] at hmem
    · intro h hm1
      refine ⟨(), mem_repeatedFCSRunningInter_iff.mpr ⟨mem_singleton (), fun r hrm i hri him ↦ ?_⟩⟩
      by_cases hir : i = r + 1
      · subst hir
        simp [C, h (r + 1) (Nat.succ_pos r) him]
      · simp [C, hir]
  have htail (m : ℕ) :
      P {ω : ℕ → Bool | (m : WithTop ℕ) < τ ω} = (ENNReal.ofReal (2⁻¹ : ℝ)) ^ m := by
    induction m with
    | zero =>
      have huniv : {ω : ℕ → Bool | ((0 : ℕ) : WithTop ℕ) < τ ω} = Set.univ := by
        rw [hτ_gt_eq]; ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
        intro j hj1 hj0; omega
      rw [huniv, measure_univ, pow_zero]
    | succ m ih =>
      have hSm_meas : MeasurableSet[ℱ m] {ω : ℕ → Bool | (m : WithTop ℕ) < τ ω} := by
        have heq : {ω : ℕ → Bool | (m : WithTop ℕ) < τ ω} =
            {ω : ℕ → Bool | τ ω ≤ (m : WithTop ℕ)}ᶜ := by ext ω; simp [not_le]
        exact heq ▸ (hτ_stop m).compl
      have hstep_set : {ω : ℕ → Bool | ((m + 1 : ℕ) : WithTop ℕ) < τ ω} =
          {ω : ℕ → Bool | (m : WithTop ℕ) < τ ω} ∩ {ω : ℕ → Bool | ω (m + 1) = false} := by
        rw [hτ_gt_eq, hτ_gt_eq]
        ext ω; simp only [mem_ofPred_eq, mem_inter_iff]
        refine ⟨fun h ↦ ⟨fun j hj1 hjm ↦ h j hj1 (hjm.trans m.le_succ),
            h (m + 1) (Nat.succ_pos m) le_rfl⟩, fun ⟨h1, h2⟩ j hj1 hjm ↦ ?_⟩
        rcases Nat.of_le_succ hjm with hle | rfl
        · exact h1 j hj1 hle
        · exact h2
      rw [hstep_set, measure_inter_next_coord_fairBoolARL false m hSm_meas, ih, pow_succ']
  have harl_tsum : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P =
      ∑' m : ℕ, P {ω : ℕ → Bool | (m : WithTop ℕ) < τ ω} := by
    have hpt : ∀ ω, ENat.toENNReal (τ ω) =
        ∑' m : ℕ, {x : ℕ → Bool | (m : WithTop ℕ) < τ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      intro ω
      cases hτ : τ ω with
      | top =>
        have hlt : ∀ m : ℕ, ω ∈ {x : ℕ → Bool | (m : WithTop ℕ) < τ x} := fun m ↦ by
          simp [hτ]
        simp_rw [Set.indicator_of_mem (hlt _)]
        exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      | coe k =>
        have hcoe : ENat.toENNReal (WithTop.some k) = (k : ℝ≥0∞) := ENat.toENNReal_coe k
        rw [hcoe, tsum_eq_sum (s := Finset.range k)]
        · have hsum : ∑ m ∈ Finset.range k,
              {x : ℕ → Bool | (m : WithTop ℕ) < τ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
              ∑ _ ∈ Finset.range k, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun m hm ↦ by
              have hmem : ω ∈ {x : ℕ → Bool | (m : WithTop ℕ) < τ x} := by
                change (m : WithTop ℕ) < τ ω
                rw [hτ]
                exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hm)
              rw [Set.indicator_of_mem hmem]
          rw [hsum]; simp
        · intro m hm
          have hnot : ω ∉ {x : ℕ → Bool | (m : WithTop ℕ) < τ x} := by
            change ¬ (m : WithTop ℕ) < τ ω
            rw [hτ, not_lt]
            exact WithTop.coe_le_coe.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))
          rw [Set.indicator_of_notMem hnot]
    have hmeas (m : ℕ) : MeasurableSet {x : ℕ → Bool | (m : WithTop ℕ) < τ x} :=
      measurableSet_lt measurable_const hτ_stop.measurable'
    simp_rw [hpt]
    rw [lintegral_tsum fun m ↦ (measurable_const.indicator (hmeas m)).aemeasurable]
    congr 1 with m
    rw [lintegral_indicator (hmeas m), setLIntegral_const, one_mul]
  have harl : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P = ENNReal.ofReal (1 / (2⁻¹ : ℝ)) := by
    rw [harl_tsum, tsum_congr htail, ENNReal.tsum_geometric]
    have hhalf : ENNReal.ofReal (2⁻¹ : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hone_sub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)]
      rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    rw [hhalf, hone_sub, inv_inv]
    norm_num
  have hwit : ∃ ω₁ ω₂ : ℕ → Bool, τ ω₁ = 1 ∧ τ ω₂ = 2 := by
    refine ⟨fun _ ↦ true, fun k ↦ decide (k = 2), ?_, ?_⟩
    · refine le_antisymm ?_ (one_le_repeatedFCSStoppingTime {()} C _)
      change repeatedFCSStoppingTime {()} C (fun _ ↦ true) ≤ ((1 : ℕ) : WithTop ℕ)
      rw [repeatedFCSStoppingTime_le_iff]
      refine ⟨le_rfl, eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ ?_⟩
      rw [mem_repeatedFCSRunningInter_iff] at hθ
      have hmem := hθ.2 0 (by omega) 1 (by omega) le_rfl
      simp [C] at hmem
    · have h1_lt : ((1 : ℕ) : WithTop ℕ) < τ (fun k ↦ decide (k = 2)) := by
        rw [lt_repeatedFCSStoppingTime_iff]
        intro _
        refine ⟨(), mem_repeatedFCSRunningInter_iff.mpr
          ⟨mem_singleton (), fun m hm1 i hmi hi1 ↦ ?_⟩⟩
        obtain rfl : m = 0 := by omega
        obtain rfl : i = 1 := by omega
        simp [C]
      have h2_le : ((2 : ℕ) : WithTop ℕ) ≤ τ (fun k ↦ decide (k = 2)) := by
        cases hτ : τ (fun k ↦ decide (k = 2)) with
        | top => exact le_top
        | coe k =>
          rw [hτ] at h1_lt
          exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp h1_lt)
      have hle_2 : τ (fun k ↦ decide (k = 2)) ≤ ((2 : ℕ) : WithTop ℕ) := by
        rw [repeatedFCSStoppingTime_le_iff]
        refine ⟨by omega, eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ ?_⟩
        rw [mem_repeatedFCSRunningInter_iff] at hθ
        have hmem := hθ.2 1 (by omega) 2 (by omega) le_rfl
        simp [C] at hmem
      exact le_antisymm hle_2 h2_le
  exact ⟨⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by simpa using congrFun h 0⟩⟩,
    P, ℱ, C, inferInstance, hC, hM, hτ_stop, hwit, harl⟩

end Witnesses

end Papers.arxiv_2309_09111
