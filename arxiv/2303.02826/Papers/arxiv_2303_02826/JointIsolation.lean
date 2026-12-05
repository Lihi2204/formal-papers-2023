module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Oleyaeimotlagh, Taposh Banerjee,
   Ahmad Taha, Eugene John, "Quickest Change Detection in Statistically Periodic Processes with
   Unknown Post-Change Distribution", arXiv:2303.02826 (v1), https://arxiv.org/abs/2303.02826v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalExpectation
public import Papers.arxiv_2303_02826.PeriodicCusum

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multi-Class Joint Detection-Classification Rules and Conditional Deviation Bounds

Multi-class quickest change detection and fault isolation carriers for independent and periodically
identically distributed (i.p.i.d.) processes, generalized likelihood-ratio (GLR) and window-limited
isolation stopping rules and decision rules, pairwise and minimum period-averaged Kullback–Leibler
divergences, multi-class Lorden delay and admissibility constraint classes, and uniform conditional
post-change log-likelihood-ratio tail bounds under standard Lean axioms.

## Main declarations

* `allRegimeDensity`, `IsObsDecisionPair`, `isolationClassStat`, `isolationClassStoppingTime`,
  `jointIsolationStoppingTime`, `jointIsolationDecision`, `windowIsolationClassStat`,
  `windowIsolationClassStoppingTime`, `windowJointIsolationStoppingTime`,
  `windowJointIsolationDecision`: unified `(M + 1)`-regime density indexing, adapted
  stopping-decision pairs, and unwindowed/window-limited joint detection-classification procedures.
* `isolationKLDiv`, `minIsolationKLDiv`, `maxWorstCaseLordenDelay`, `isolationConstraintClass`,
  `IsAsymptoticIsolationAdmissible`: pairwise period-averaged KL divergences `I_{\ell m}`, minimum
  separation `I^*`, worst-case multi-class Lorden delay, and false-alarm/isolation constraint sets.
* `essSup_condProb_postSeq_eq`, `tendsto_iSup_essSup_condProb_sup_sum_llr_ge`,
  `tendsto_iSup_essSup_condProb_sum_llr_div_le`,
  `tendsto_iSup_prob_sum_llr_div_le_minIsolationKLDiv`,
  `tendsto_iSup_essSup_condProb_sum_llr_div_le_minIsolationKLDiv`: conditional probability
  independence and uniform post-change LLR tail convergence.

## Source correspondence & errata

* `arXiv:2303.02826v1`,  (`main.tex:668-724`),
  and  (`main.tex:759-936`).
* Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2303_02826

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology Asymptotics
open scoped ENNReal NNReal Nat

/-! ### Multi-class densities, stopping-decision pairs, and GLR isolation rules -/

section MultiClassIsolationRules

private lemma coe_withTop_eq_natCast : ∀ m : ℕ, ((m : WithTop ℕ) : ℕ∞) = (m : ℕ∞)
  | 0 => rfl
  | m + 1 => congrArg (· + 1) (coe_withTop_eq_natCast m)

/-- Unified `(M + 1)`-regime periodic density family indexing pre-change `g₀` at `0` and
post-change class `ℓ : Fin M` at `ℓ.succ`. -/
def allRegimeDensity {T M : ℕ} {𝒳 : Type*} (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ) :
    Fin (M + 1) → Fin T → 𝒳 → ℝ :=
  Fin.cons g₀ g

/-- Definitional unfolding of `allRegimeDensity`. -/
theorem allRegimeDensity_def {T M : ℕ} {𝒳 : Type*} (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) : allRegimeDensity g₀ g = Fin.cons g₀ g := rfl

@[simp, grind =]
theorem allRegimeDensity_zero {T M : ℕ} {𝒳 : Type*} (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) : allRegimeDensity g₀ g 0 = g₀ := rfl

@[simp, grind =]
theorem allRegimeDensity_succ {T M : ℕ} {𝒳 : Type*} (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (ℓ : Fin M) : allRegimeDensity g₀ g ℓ.succ = g ℓ := rfl

private lemma isPosDensity_allRegimeDensity {T M : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ}
    (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i))
    (m : Fin (M + 1)) (i : Fin T) : IsPosDensity μ (allRegimeDensity g₀ g m i) :=
  Fin.cases (hg₀ i) (fun ℓ ↦ hg ℓ i) m

private lemma measurable_allRegimeDensity {T M : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, Measurable (g₀ i))
    (hg : ∀ ℓ i, Measurable (g ℓ i)) (m : Fin (M + 1)) (i : Fin T) :
    Measurable (allRegimeDensity g₀ g m i) :=
  Fin.cases (hg₀ i) (fun ℓ ↦ hg ℓ i) m

/-- An adapted stopping-decision pair `(τ, δ)` where `τ` is an observation stopping time and each
joint stopping-classification event `{τ = n ∧ δ = ℓ}` is `obsFiltration 𝒳 n`-measurable. -/
def IsObsDecisionPair {M : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] (τ : (ℕ → 𝒳) → ℕ∞)
    (δ : (ℕ → 𝒳) → Fin M) : Prop :=
  IsObsStoppingTime τ ∧
    ∀ (n : ℕ) (ℓ : Fin M), MeasurableSet[obsFiltration 𝒳 n] {ω | τ ω = (n : ℕ∞) ∧ δ ω = ℓ}

/-- Definitional unfolding of `IsObsDecisionPair`. -/
theorem isObsDecisionPair_def {M : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] (τ : (ℕ → 𝒳) → ℕ∞)
    (δ : (ℕ → 𝒳) → Fin M) : IsObsDecisionPair τ δ = (IsObsStoppingTime τ ∧
      ∀ (n : ℕ) (ℓ : Fin M), MeasurableSet[obsFiltration 𝒳 n] {ω | τ ω = (n : ℕ∞) ∧ δ ω = ℓ}) :=
  rfl

@[simp, grind =]
theorem isObsDecisionPair_iff {M : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {τ : (ℕ → 𝒳) → ℕ∞}
    {δ : (ℕ → 𝒳) → Fin M} : IsObsDecisionPair τ δ ↔ IsObsStoppingTime τ ∧
      ∀ (n : ℕ) (ℓ : Fin M), MeasurableSet[obsFiltration 𝒳 n] {ω | τ ω = (n : ℕ∞) ∧ δ ω = ℓ} :=
  Iff.rfl

/-- Underlying observation stopping-time property of an `IsObsDecisionPair`. -/
theorem IsObsDecisionPair.isObsStoppingTime {M : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {τ : (ℕ → 𝒳) → ℕ∞} {δ : (ℕ → 𝒳) → Fin M} (h : IsObsDecisionPair τ δ) :
    IsObsStoppingTime τ := h.1

/-- Filtration measurability of `{ω | τ ω = n ∧ δ ω = ℓ}` for an `IsObsDecisionPair`. -/
theorem IsObsDecisionPair.measurableSet_eq {M : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {τ : (ℕ → 𝒳) → ℕ∞} {δ : (ℕ → 𝒳) → Fin M} (h : IsObsDecisionPair τ δ) (n : ℕ) (ℓ : Fin M) :
    MeasurableSet[obsFiltration 𝒳 n] {ω | τ ω = (n : ℕ∞) ∧ δ ω = ℓ} := h.2 n ℓ

variable {T M : ℕ} [NeZero T] {𝒳 : Type*}

/-- Generalized likelihood-ratio isolation statistic for post-change class `ℓ : Fin M` at time `n`
for `1 ≤ n`, and `0` at `n = 0`. -/
noncomputable def isolationClassStat (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ) (ℓ : Fin M)
    (n : ℕ) (ω : ℕ → 𝒳) : ℝ :=
  if hn : 1 ≤ n then
    (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩ fun k ↦
      (Finset.univ.erase ℓ.succ).inf'
        ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩ fun m ↦
          ∑ i ∈ Finset.Icc k n,
            Real.log (g ℓ (slotIdx T i) (ω i) / allRegimeDensity g₀ g m (slotIdx T i) (ω i))
  else 0

/-- Definitional unfolding of `isolationClassStat`. -/
theorem isolationClassStat_def (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ) (ℓ : Fin M)
    (n : ℕ) (ω : ℕ → 𝒳) :
    isolationClassStat g₀ g ℓ n ω =
      if hn : 1 ≤ n then
        (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩ fun k ↦
          (Finset.univ.erase ℓ.succ).inf'
            ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩ fun m ↦
              ∑ i ∈ Finset.Icc k n,
                Real.log (g ℓ (slotIdx T i) (ω i) / allRegimeDensity g₀ g m (slotIdx T i) (ω i))
      else 0 := rfl

@[simp, grind =]
theorem isolationClassStat_zero (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ) (ℓ : Fin M)
    (ω : ℕ → 𝒳) : isolationClassStat g₀ g ℓ 0 ω = 0 := rfl

/-- Formula for `isolationClassStat` at positive observation times `1 ≤ n`. -/
theorem isolationClassStat_of_one_le (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ) (ℓ : Fin M)
    {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → 𝒳) :
    isolationClassStat g₀ g ℓ n ω =
      (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩ fun k ↦
        (Finset.univ.erase ℓ.succ).inf'
          ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩ fun m ↦
            ∑ i ∈ Finset.Icc k n,
              Real.log (g ℓ (slotIdx T i) (ω i) / allRegimeDensity g₀ g m (slotIdx T i) (ω i)) :=
  dite_eq_left hn

/-- Class-`ℓ` isolation stopping time `\tau_\ell = \inf \{n \ge 1 : S_\ell(n) \ge A\}`. -/
noncomputable def isolationClassStoppingTime (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (ℓ : Fin M) (A : ℝ) (ω : ℕ → 𝒳) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A ≤ isolationClassStat g₀ g ℓ n ω})

/-- Definitional unfolding of `isolationClassStoppingTime`. -/
theorem isolationClassStoppingTime_def (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (ℓ : Fin M) (A : ℝ) (ω : ℕ → 𝒳) :
    isolationClassStoppingTime g₀ g ℓ A ω =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A ≤ isolationClassStat g₀ g ℓ n ω}) := rfl

/-- Window-limited GLR isolation statistic for class `ℓ : Fin M` with window length `L : ℕ`,
restricting candidate change points to `max 1 (n - L) ≤ k ≤ n`. -/
noncomputable def windowIsolationClassStat (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (L : ℕ) (ℓ : Fin M) (n : ℕ) (ω : ℕ → 𝒳) : ℝ :=
  if hn : 1 ≤ n then
    (Finset.Icc (max 1 (n - L)) n).sup'
      ⟨n, Finset.mem_Icc.mpr ⟨max_le hn (Nat.sub_le n L), le_rfl⟩⟩ fun k ↦
        (Finset.univ.erase ℓ.succ).inf'
          ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩ fun m ↦
            ∑ i ∈ Finset.Icc k n,
              Real.log (g ℓ (slotIdx T i) (ω i) / allRegimeDensity g₀ g m (slotIdx T i) (ω i))
  else 0

/-- Definitional unfolding of `windowIsolationClassStat`. -/
theorem windowIsolationClassStat_def (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ) (L : ℕ)
    (ℓ : Fin M) (n : ℕ) (ω : ℕ → 𝒳) :
    windowIsolationClassStat g₀ g L ℓ n ω =
      if hn : 1 ≤ n then
        (Finset.Icc (max 1 (n - L)) n).sup'
          ⟨n, Finset.mem_Icc.mpr ⟨max_le hn (Nat.sub_le n L), le_rfl⟩⟩ fun k ↦
            (Finset.univ.erase ℓ.succ).inf'
              ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩ fun m ↦
                ∑ i ∈ Finset.Icc k n,
                  Real.log (g ℓ (slotIdx T i) (ω i) / allRegimeDensity g₀ g m (slotIdx T i) (ω i))
      else 0 := rfl

@[simp, grind =]
theorem windowIsolationClassStat_zero (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ) (L : ℕ)
    (ℓ : Fin M) (ω : ℕ → 𝒳) : windowIsolationClassStat g₀ g L ℓ 0 ω = 0 := rfl

/-- Formula for `windowIsolationClassStat` at positive observation times `1 ≤ n`. -/
theorem windowIsolationClassStat_of_one_le (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (L : ℕ) (ℓ : Fin M) {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → 𝒳) :
    windowIsolationClassStat g₀ g L ℓ n ω =
      (Finset.Icc (max 1 (n - L)) n).sup'
        ⟨n, Finset.mem_Icc.mpr ⟨max_le hn (Nat.sub_le n L), le_rfl⟩⟩ fun k ↦
          (Finset.univ.erase ℓ.succ).inf'
            ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩ fun m ↦
              ∑ i ∈ Finset.Icc k n,
                Real.log (g ℓ (slotIdx T i) (ω i) / allRegimeDensity g₀ g m (slotIdx T i) (ω i)) :=
  dite_eq_left hn

/-- Pointwise dominance `windowIsolationClassStat ≤ isolationClassStat`. -/
theorem windowIsolationClassStat_le_isolationClassStat (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (L : ℕ) (ℓ : Fin M) (n : ℕ) (ω : ℕ → 𝒳) :
    windowIsolationClassStat g₀ g L ℓ n ω ≤ isolationClassStat g₀ g ℓ n ω := by
  by_cases hn : 1 ≤ n
  · rw [windowIsolationClassStat_of_one_le g₀ g L ℓ hn, isolationClassStat_of_one_le g₀ g ℓ hn]
    exact Finset.sup'_mono _ (Finset.Icc_subset_Icc_left (le_max_left 1 (n - L))) _
  · simp [windowIsolationClassStat_def, isolationClassStat_def, hn]

/-- Window-limited class-`ℓ` stopping time `\tilde{\tau}_\ell` with window length `L`. -/
noncomputable def windowIsolationClassStoppingTime (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (L : ℕ) (ℓ : Fin M) (A : ℝ) (ω : ℕ → 𝒳) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A ≤ windowIsolationClassStat g₀ g L ℓ n ω})

/-- Definitional unfolding of `windowIsolationClassStoppingTime`. -/
theorem windowIsolationClassStoppingTime_def (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (L : ℕ) (ℓ : Fin M) (A : ℝ) (ω : ℕ → 𝒳) :
    windowIsolationClassStoppingTime g₀ g L ℓ A ω =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A ≤ windowIsolationClassStat g₀ g L ℓ n ω}) :=
  rfl

/-- Pathwise dominance `\tau_\ell \le \tilde{\tau}_\ell` for every class `ℓ` and window `L`. -/
theorem isolationClassStoppingTime_le_windowIsolationClassStoppingTime (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (L : ℕ) (ℓ : Fin M) (A : ℝ) (ω : ℕ → 𝒳) :
    isolationClassStoppingTime g₀ g ℓ A ω ≤ windowIsolationClassStoppingTime g₀ g L ℓ A ω :=
  sInf_le_sInf (image_mono fun n ⟨hn, hA⟩ ↦
    ⟨hn, hA.trans (windowIsolationClassStat_le_isolationClassStat g₀ g L ℓ n ω)⟩)

section PositiveClasses

variable [NeZero M]

/-- Joint detection-classification stopping time `\tau_{dc} = \min_{1 \le \ell \le M} \tau_\ell`. -/
noncomputable def jointIsolationStoppingTime (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (A : ℝ) (ω : ℕ → 𝒳) : ℕ∞ :=
  Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin M ↦ isolationClassStoppingTime g₀ g ℓ A ω

/-- Definitional unfolding of `jointIsolationStoppingTime`. -/
theorem jointIsolationStoppingTime_def (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (A : ℝ) (ω : ℕ → 𝒳) :
    jointIsolationStoppingTime g₀ g A ω =
      Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin M ↦
        isolationClassStoppingTime g₀ g ℓ A ω := rfl

/-- Existence of a post-change class index achieving `jointIsolationStoppingTime`. -/
theorem exists_isolationClassStoppingTime_eq (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (A : ℝ) (ω : ℕ → 𝒳) :
    ∃ ℓ : Fin M, isolationClassStoppingTime g₀ g ℓ A ω = jointIsolationStoppingTime g₀ g A ω := by
  obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun r : Fin M ↦ isolationClassStoppingTime g₀ g r A ω)
  exact ⟨ℓ, hℓ.symm⟩

/-- Joint isolation decision rule `\delta_{dc} = \arg\min_{1 \le \ell \le M} \tau_\ell`, selecting
the smallest index `ℓ : Fin M` achieving `jointIsolationStoppingTime`. -/
noncomputable def jointIsolationDecision (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (A : ℝ) (ω : ℕ → 𝒳) : Fin M := by
  classical
  exact Fin.find
    (fun ℓ ↦ isolationClassStoppingTime g₀ g ℓ A ω = jointIsolationStoppingTime g₀ g A ω)
    (exists_isolationClassStoppingTime_eq g₀ g A ω)

/-- Definitional unfolding of `jointIsolationDecision`. -/
theorem jointIsolationDecision_def (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ) (A : ℝ)
    (ω : ℕ → 𝒳) :
    jointIsolationDecision g₀ g A ω = (by
      classical
      exact Fin.find
        (fun ℓ ↦ isolationClassStoppingTime g₀ g ℓ A ω = jointIsolationStoppingTime g₀ g A ω)
        (exists_isolationClassStoppingTime_eq g₀ g A ω)) := rfl

/-- The selected class `jointIsolationDecision` attains `jointIsolationStoppingTime`. -/
theorem isolationClassStoppingTime_jointIsolationDecision (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (A : ℝ) (ω : ℕ → 𝒳) :
    isolationClassStoppingTime g₀ g (jointIsolationDecision g₀ g A ω) A ω =
      jointIsolationStoppingTime g₀ g A ω := by
  classical
  exact Fin.find_spec (exists_isolationClassStoppingTime_eq g₀ g A ω)

/-- Window-limited joint stopping time
`\tilde{\tau}_{dc} = \min_{1 \le \ell \le M} \tilde{\tau}_\ell`. -/
noncomputable def windowJointIsolationStoppingTime (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (L : ℕ) (A : ℝ) (ω : ℕ → 𝒳) : ℕ∞ :=
  Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin M ↦
    windowIsolationClassStoppingTime g₀ g L ℓ A ω

/-- Definitional unfolding of `windowJointIsolationStoppingTime`. -/
theorem windowJointIsolationStoppingTime_def (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (L : ℕ) (A : ℝ) (ω : ℕ → 𝒳) :
    windowJointIsolationStoppingTime g₀ g L A ω =
      Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin M ↦
        windowIsolationClassStoppingTime g₀ g L ℓ A ω := rfl

/-- Existence of a post-change class index achieving `windowJointIsolationStoppingTime`. -/
theorem exists_windowIsolationClassStoppingTime_eq (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (L : ℕ) (A : ℝ) (ω : ℕ → 𝒳) :
    ∃ ℓ : Fin M, windowIsolationClassStoppingTime g₀ g L ℓ A ω =
      windowJointIsolationStoppingTime g₀ g L A ω := by
  obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun r : Fin M ↦ windowIsolationClassStoppingTime g₀ g L r A ω)
  exact ⟨ℓ, hℓ.symm⟩

/-- Window-limited joint decision rule `\tilde{\delta}_{dc}`, selecting the smallest index
`ℓ : Fin M` achieving `windowJointIsolationStoppingTime`. -/
noncomputable def windowJointIsolationDecision (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (L : ℕ) (A : ℝ) (ω : ℕ → 𝒳) : Fin M := by
  classical
  exact Fin.find (fun ℓ ↦ windowIsolationClassStoppingTime g₀ g L ℓ A ω =
    windowJointIsolationStoppingTime g₀ g L A ω)
    (exists_windowIsolationClassStoppingTime_eq g₀ g L A ω)

/-- Definitional unfolding of `windowJointIsolationDecision`. -/
theorem windowJointIsolationDecision_def (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (L : ℕ) (A : ℝ) (ω : ℕ → 𝒳) :
    windowJointIsolationDecision g₀ g L A ω = (by
      classical
      exact Fin.find (fun ℓ ↦ windowIsolationClassStoppingTime g₀ g L ℓ A ω =
        windowJointIsolationStoppingTime g₀ g L A ω)
        (exists_windowIsolationClassStoppingTime_eq g₀ g L A ω)) := rfl

/-- The selected class `windowJointIsolationDecision` attains `windowJointIsolationStoppingTime`. -/
theorem windowIsolationClassStoppingTime_achieves_min (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (L : ℕ) (A : ℝ) (ω : ℕ → 𝒳) :
    windowIsolationClassStoppingTime g₀ g L (windowJointIsolationDecision g₀ g L A ω) A ω =
      windowJointIsolationStoppingTime g₀ g L A ω := by
  classical
  exact Fin.find_spec (exists_windowIsolationClassStoppingTime_eq g₀ g L A ω)

/-- Pathwise dominance `\tau_{dc} \le \tilde{\tau}_{dc}` between unwindowed and window-limited
joint isolation stopping times. -/
theorem jointIsolationStoppingTime_le_windowJointIsolationStoppingTime (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (L : ℕ) (A : ℝ) (ω : ℕ → 𝒳) :
    jointIsolationStoppingTime g₀ g A ω ≤ windowJointIsolationStoppingTime g₀ g L A ω :=
  Finset.le_inf' Finset.univ_nonempty _ fun ℓ _ ↦
    (Finset.inf'_le _ (Finset.mem_univ ℓ)).trans
      (isolationClassStoppingTime_le_windowIsolationClassStoppingTime g₀ g L ℓ A ω)

end PositiveClasses

section Measurability

variable [MeasurableSpace 𝒳]

private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω : Ω ↦ s.sup' hs fun i ↦ f i ω) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t _ hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω : Ω ↦ s.inf' hs fun i ↦ f i ω) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t _ hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (hf a (Finset.mem_cons_self a t)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measurable_windowStat_aux {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ}
    (hg₀ : ∀ i, Measurable (g₀ i)) (hg : ∀ ℓ i, Measurable (g ℓ i)) (ℓ : Fin M) {n : ℕ}
    {I : Finset ℕ} (hI : I.Nonempty) (hI_sub : I ⊆ Finset.Icc 1 n) :
    Measurable[obsFiltration 𝒳 n] (fun ω : ℕ → 𝒳 ↦ I.sup' hI fun k ↦
      (Finset.univ.erase ℓ.succ).inf'
        ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩ fun m ↦
          ∑ i ∈ Finset.Icc k n,
            Real.log (g ℓ (slotIdx T i) (ω i) / allRegimeDensity g₀ g m (slotIdx T i) (ω i))) := by
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 n
  refine measurable_finset_sup' hI fun k hk ↦ measurable_finset_inf' _
    fun m _ ↦ Finset.measurable_sum _ fun i hi ↦ ?_
  have hk_mem := Finset.mem_Icc.mp (hI_sub hk)
  have hi_mem := Finset.mem_Icc.mp hi
  have hev := measurable_eval_obsFiltration (𝒳 := 𝒳) (hk_mem.1.trans hi_mem.1) hi_mem.2
  exact (((hg ℓ _).comp hev).div ((measurable_allRegimeDensity hg₀ hg m _).comp hev)).log

private lemma isObsStoppingTime_sInf_stat {S : ℕ → (ℕ → 𝒳) → ℝ}
    (hS : ∀ n, Measurable[obsFiltration 𝒳 n] (S n)) (A : ℝ) :
    IsObsStoppingTime (fun ω ↦ sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A ≤ S n ω})) := by
  refine ⟨fun m ↦ ?_, fun ω ↦ le_sInf fun _ ⟨k, ⟨hk1, _⟩, hk⟩ ↦ hk ▸ Nat.cast_le.mpr hk1⟩
  change MeasurableSet[obsFiltration 𝒳 m]
    {ω | sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A ≤ S n ω}) ≤ ((m : WithTop ℕ) : ℕ∞)}
  rw [coe_withTop_eq_natCast m]
  have hset : {ω | sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A ≤ S n ω}) ≤ (m : ℕ∞)} =
      ⋃ k ∈ Finset.Icc 1 m, {ω | A ≤ S k ω} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Icc, exists_prop]
    refine ⟨fun hle ↦ ?_, fun ⟨k, ⟨hk1, hkm⟩, hkA⟩ ↦ ?_⟩
    · by_contra hne; push Not at hne
      have hgt : ((m + 1 : ℕ) : ℕ∞) ≤
          sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A ≤ S n ω}) :=
        le_sInf fun _ ⟨k, ⟨hk1, hkA⟩, hk⟩ ↦ hk ▸ Nat.cast_le.mpr
          (by by_contra hkm; exact (hne k ⟨hk1, by omega⟩).not_ge hkA)
      have := Nat.cast_le.mp (hgt.trans hle); omega
    · have hmem : k ∈ {n : ℕ | 1 ≤ n ∧ A ≤ S n ω} := ⟨hk1, hkA⟩
      exact (sInf_le (mem_image_of_mem (Nat.cast : ℕ → ℕ∞) hmem)).trans (Nat.cast_le.mpr hkm)
  rw [hset]; let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 m
  exact Finset.measurableSet_biUnion _ fun k hk ↦ measurableSet_le measurable_const
    ((hS k).mono ((obsFiltration 𝒳).mono (Finset.mem_Icc.mp hk).2) le_rfl)

/-- Measurable slot densities make `isolationClassStoppingTime` an observation stopping time. -/
theorem isObsStoppingTime_isolationClassStoppingTime {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, Measurable (g₀ i)) (hg : ∀ ℓ i, Measurable (g ℓ i))
    (ℓ : Fin M) (A : ℝ) : IsObsStoppingTime (isolationClassStoppingTime g₀ g ℓ A) := by
  refine isObsStoppingTime_sInf_stat (fun n ↦ ?_) A
  by_cases hn : 1 ≤ n
  · have heq : isolationClassStat g₀ g ℓ n = fun ω ↦
        (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩ fun k ↦
          (Finset.univ.erase ℓ.succ).inf'
            ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩ fun m ↦
              ∑ i ∈ Finset.Icc k n,
                Real.log (g ℓ (slotIdx T i) (ω i) /
                  allRegimeDensity g₀ g m (slotIdx T i) (ω i)) :=
      funext (isolationClassStat_of_one_le g₀ g ℓ hn)
    rw [heq]
    exact measurable_windowStat_aux hg₀ hg ℓ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩ Subset.rfl
  · have h0 : isolationClassStat g₀ g ℓ n = fun _ ↦ 0 := funext fun ω ↦ dite_eq_right hn
    rw [h0]; exact @measurable_const _ _ _ (obsFiltration 𝒳 n) 0

/-- Measurable slot densities make `windowIsolationClassStoppingTime` an observation stopping time.
-/
theorem isObsStoppingTime_windowIsolationClassStoppingTime {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, Measurable (g₀ i)) (hg : ∀ ℓ i, Measurable (g ℓ i))
    (L : ℕ) (ℓ : Fin M) (A : ℝ) :
    IsObsStoppingTime (windowIsolationClassStoppingTime g₀ g L ℓ A) := by
  refine isObsStoppingTime_sInf_stat (fun n ↦ ?_) A
  by_cases hn : 1 ≤ n
  · have heq : windowIsolationClassStat g₀ g L ℓ n = fun ω ↦
        (Finset.Icc (max 1 (n - L)) n).sup'
          ⟨n, Finset.mem_Icc.mpr ⟨max_le hn (Nat.sub_le n L), le_rfl⟩⟩ fun k ↦
            (Finset.univ.erase ℓ.succ).inf'
              ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩ fun m ↦
                ∑ i ∈ Finset.Icc k n,
                  Real.log (g ℓ (slotIdx T i) (ω i) /
                    allRegimeDensity g₀ g m (slotIdx T i) (ω i)) :=
      funext (windowIsolationClassStat_of_one_le g₀ g L ℓ hn)
    rw [heq]
    exact measurable_windowStat_aux hg₀ hg ℓ
      ⟨n, Finset.mem_Icc.mpr ⟨max_le hn (Nat.sub_le n L), le_rfl⟩⟩
      (Finset.Icc_subset_Icc_left (le_max_left 1 (n - L)))
  · have h0 : windowIsolationClassStat g₀ g L ℓ n = fun _ ↦ 0 := funext fun ω ↦ dite_eq_right hn
    rw [h0]; exact @measurable_const _ _ _ (obsFiltration 𝒳 n) 0

private lemma isObsDecisionPair_of_min [NeZero M] {τc : Fin M → (ℕ → 𝒳) → ℕ∞}
    (hτc : ∀ ℓ, IsObsStoppingTime (τc ℓ)) :
    let τ : (ℕ → 𝒳) → ℕ∞ := fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun ℓ ↦ τc ℓ ω
    let h_ex : ∀ ω, ∃ ℓ : Fin M, τc ℓ ω = τ ω := fun ω ↦ by
      obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun r ↦ τc r ω)
      exact ⟨ℓ, hℓ.symm⟩
    IsObsDecisionPair τ (fun ω ↦ by classical exact Fin.find (fun ℓ ↦ τc ℓ ω = τ ω) (h_ex ω)) := by
  intro τ h_ex
  have hτ_obs : IsObsStoppingTime τ := by
    refine ⟨fun n ↦ ?_, fun ω ↦ Finset.le_inf' Finset.univ_nonempty _ fun ℓ _ ↦ (hτc ℓ).one_le ω⟩
    change MeasurableSet[obsFiltration 𝒳 n] {ω | τ ω ≤ ((n : WithTop ℕ) : ℕ∞)}
    have heq : {ω | τ ω ≤ ((n : WithTop ℕ) : ℕ∞)} =
        ⋃ ℓ : Fin M, {ω | τc ℓ ω ≤ ((n : WithTop ℕ) : ℕ∞)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h ↦ by
          obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun r ↦ τc r ω)
          exact ⟨ℓ, hℓ ▸ h⟩,
        fun ⟨ℓ, hℓ⟩ ↦ (Finset.inf'_le _ (Finset.mem_univ ℓ)).trans hℓ⟩
    rw [heq]; let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 n
    exact MeasurableSet.iUnion fun ℓ ↦ (hτc ℓ).isStoppingTime n
  refine ⟨hτ_obs, fun n ℓ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : {ω | τ ω = ((0 : ℕ) : ℕ∞) ∧
        (by classical exact Fin.find (fun r ↦ τc r ω = τ ω) (h_ex ω)) = ℓ} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h0 _; have := h0 ▸ hτ_obs.one_le ω; norm_cast at this
    rw [hemp]; exact @MeasurableSet.empty _ (obsFiltration 𝒳 0)
  · classical
    have hset : {ω | τ ω = (n : ℕ∞) ∧ Fin.find (fun r ↦ τc r ω = τ ω) (h_ex ω) = ℓ} =
        ({ω | τc ℓ ω ≤ (n : ℕ∞)} ∩ {ω | τc ℓ ω ≤ ((n - 1 : ℕ) : ℕ∞)}ᶜ) ∩
        (⋂ j : {j : Fin M // j < ℓ}, {ω | τc j.1 ω ≤ (n : ℕ∞)}ᶜ) ∩
        (⋂ j : {j : Fin M // j ≠ ℓ}, {ω | τc j.1 ω ≤ ((n - 1 : ℕ) : ℕ∞)}ᶜ) := by
      ext ω
      simp only [mem_ofPred_eq, Fin.find_eq_iff, mem_inter_iff, mem_compl_iff, mem_iInter,
        Subtype.forall]
      constructor
      · rintro ⟨hτn, hℓ_eq, hlt⟩
        have hge_all (r : Fin M) : (n : ℕ∞) ≤ τc r ω := hτn ▸ Finset.inf'_le _ (Finset.mem_univ r)
        have hnot_le_sub (r : Fin M) : ¬ τc r ω ≤ ((n - 1 : ℕ) : ℕ∞) := fun hle ↦ by
          have := Nat.cast_le.mp ((hge_all r).trans hle); omega
        refine ⟨⟨⟨(hℓ_eq.trans hτn).le, hnot_le_sub ℓ⟩, fun j hj hle ↦ ?_⟩,
          fun j _ ↦ hnot_le_sub j⟩
        exact hlt j hj (le_antisymm (hτn ▸ hle) (Finset.inf'_le _ (Finset.mem_univ j)))
      · rintro ⟨⟨⟨hℓ_le, hℓ_gt⟩, hlt⟩, hge⟩
        have hℓ_ge : (n : ℕ∞) ≤ τc ℓ ω := by
          cases h : τc ℓ ω with
          | top => exact le_top
          | coe k =>
            rw [h] at hℓ_gt
            have : ¬ k ≤ n - 1 := mt Nat.cast_le.mpr hℓ_gt
            exact Nat.cast_le.mpr (by omega)
        have hℓ_eq_n : τc ℓ ω = (n : ℕ∞) := le_antisymm hℓ_le hℓ_ge
        have hge_all (r : Fin M) : (n : ℕ∞) ≤ τc r ω := by
          by_cases hr : r = ℓ
          · exact hr ▸ hℓ_ge
          · have hnot := hge r hr
            cases h : τc r ω with
            | top => exact le_top
            | coe k =>
              rw [h] at hnot
              have : ¬ k ≤ n - 1 := mt Nat.cast_le.mpr hnot
              exact Nat.cast_le.mpr (by omega)
        have hτ_eq_n : τ ω = (n : ℕ∞) := le_antisymm
          ((Finset.inf'_le _ (Finset.mem_univ ℓ)).trans hℓ_le)
          (Finset.le_inf' Finset.univ_nonempty _ fun r _ ↦ hge_all r)
        exact ⟨hτ_eq_n, hℓ_eq_n.trans hτ_eq_n.symm, fun j hj hjeq ↦
          hlt j hj (hjeq.trans hτ_eq_n).le⟩
    rw [hset]
    have hle_n (r : Fin M) : MeasurableSet[obsFiltration 𝒳 n] {ω | τc r ω ≤ (n : ℕ∞)} :=
      coe_withTop_eq_natCast n ▸ (hτc r).isStoppingTime n
    have hle_sub (r : Fin M) :
        MeasurableSet[obsFiltration 𝒳 n] {ω | τc r ω ≤ ((n - 1 : ℕ) : ℕ∞)} :=
      ((obsFiltration 𝒳).mono (Nat.sub_le n 1)) _
        (coe_withTop_eq_natCast (n - 1) ▸ (hτc r).isStoppingTime (n - 1))
    let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 n
    exact (((hle_n ℓ).inter (hle_sub ℓ).compl).inter
      (MeasurableSet.iInter fun (j : {j : Fin M // j < ℓ}) ↦ (hle_n j.1).compl)).inter
      (MeasurableSet.iInter fun (j : {j : Fin M // j ≠ ℓ}) ↦ (hle_sub j.1).compl)

/-- Measurable slot densities make `(jointIsolationStoppingTime, jointIsolationDecision)` an
adapted `IsObsDecisionPair`. -/
theorem isObsDecisionPair_jointIsolation [NeZero M] {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, Measurable (g₀ i)) (hg : ∀ ℓ i, Measurable (g ℓ i))
    (A : ℝ) :
    IsObsDecisionPair (jointIsolationStoppingTime g₀ g A) (jointIsolationDecision g₀ g A) :=
  isObsDecisionPair_of_min fun ℓ ↦ isObsStoppingTime_isolationClassStoppingTime hg₀ hg ℓ A

/-- Measurable slot densities make
`(windowJointIsolationStoppingTime, windowJointIsolationDecision)` an adapted `IsObsDecisionPair`.
-/
theorem isObsDecisionPair_windowJointIsolation [NeZero M] {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, Measurable (g₀ i)) (hg : ∀ ℓ i, Measurable (g ℓ i))
    (L : ℕ) (A : ℝ) :
    IsObsDecisionPair (windowJointIsolationStoppingTime g₀ g L A)
      (windowJointIsolationDecision g₀ g L A) :=
  isObsDecisionPair_of_min fun ℓ ↦ isObsStoppingTime_windowIsolationClassStoppingTime hg₀ hg L ℓ A

end Measurability

end MultiClassIsolationRules

/-! ### Pairwise KL divergences, minimum separation `I*`, multi-class delay, and `C_β` -/

section IsolationInformationAndConstraints

variable {T M : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Period-averaged Kullback–Leibler divergence `I_{\ell m}` between post-change class `ℓ : Fin M`
and regime `m : Fin (M + 1)`. -/
noncomputable def isolationKLDiv (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (ℓ : Fin M) (m : Fin (M + 1)) : ℝ≥0∞ :=
  periodicKLDiv μ (g ℓ) (allRegimeDensity g₀ g m)

/-- Definitional unfolding of `isolationKLDiv`. -/
theorem isolationKLDiv_def (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (ℓ : Fin M) (m : Fin (M + 1)) :
    isolationKLDiv μ g₀ g ℓ m = periodicKLDiv μ (g ℓ) (allRegimeDensity g₀ g m) := rfl

@[simp, grind =]
theorem isolationKLDiv_zero (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (ℓ : Fin M) : isolationKLDiv μ g₀ g ℓ 0 = periodicKLDiv μ (g ℓ) g₀ := rfl

@[simp, grind =]
theorem isolationKLDiv_succ (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (ℓ r : Fin M) : isolationKLDiv μ g₀ g ℓ r.succ = periodicKLDiv μ (g ℓ) (g r) := rfl

/-- Minimum pairwise KL separation
`I^* = \min_{1 \le \ell \le M} \min_{0 \le m \le M, m \ne \ell} I_{\ell m}`. -/
noncomputable def minIsolationKLDiv [NeZero M] (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) : ℝ≥0∞ :=
  Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin M ↦
    (Finset.univ.erase ℓ.succ).inf'
      ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩ fun m ↦
        isolationKLDiv μ g₀ g ℓ m

/-- Definitional unfolding of `minIsolationKLDiv`. -/
theorem minIsolationKLDiv_def [NeZero M] (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) :
    minIsolationKLDiv μ g₀ g = Finset.univ.inf' Finset.univ_nonempty fun ℓ : Fin M ↦
      (Finset.univ.erase ℓ.succ).inf'
        ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩ fun m ↦
          isolationKLDiv μ g₀ g ℓ m := rfl

/-- Every distinct-regime information number `isolationKLDiv μ g₀ g ℓ m` (`m ≠ ℓ.succ`) dominates
`minIsolationKLDiv μ g₀ g`. -/
theorem minIsolationKLDiv_le_isolationKLDiv [NeZero M] (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (ℓ : Fin M) {m : Fin (M + 1)} (hm : m ≠ ℓ.succ) :
    minIsolationKLDiv μ g₀ g ≤ isolationKLDiv μ g₀ g ℓ m :=
  (Finset.inf'_le _ (Finset.mem_univ ℓ)).trans
    (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩))

/-- Existence of a pair `(ℓ, m)` with `m ≠ ℓ.succ` attaining `minIsolationKLDiv μ g₀ g`. -/
theorem exists_eq_minIsolationKLDiv [NeZero M] (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) :
    ∃ (ℓ : Fin M) (m : Fin (M + 1)),
      m ≠ ℓ.succ ∧ isolationKLDiv μ g₀ g ℓ m = minIsolationKLDiv μ g₀ g := by
  obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun r : Fin M ↦
    (Finset.univ.erase r.succ).inf'
      ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero r).symm, Finset.mem_univ 0⟩⟩ fun m ↦
        isolationKLDiv μ g₀ g r m
  obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_inf'
    ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩
    (fun m ↦ isolationKLDiv μ g₀ g ℓ m)
  exact ⟨ℓ, m, (Finset.mem_erase.mp hm).1, (hℓ.trans hm_eq).symm⟩

variable [NeZero T]

/-- Worst-case multi-class Lorden detection delay across `1 ≤ ℓ ≤ M` and all `ν ≥ 1`. -/
noncomputable def maxWorstCaseLordenDelay [NeZero M] (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) : ℝ≥0∞ :=
  Finset.univ.sup' Finset.univ_nonempty fun ℓ : Fin M ↦ worstCaseLordenDelay μ g₀ (g ℓ) τ

/-- Definitional unfolding of `maxWorstCaseLordenDelay`. -/
theorem maxWorstCaseLordenDelay_def [NeZero M] (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) :
    maxWorstCaseLordenDelay μ g₀ g τ =
      Finset.univ.sup' Finset.univ_nonempty fun ℓ : Fin M ↦ worstCaseLordenDelay μ g₀ (g ℓ) τ :=
  rfl

/-- Each single-class `worstCaseLordenDelay` is bounded by `maxWorstCaseLordenDelay`. -/
theorem worstCaseLordenDelay_le_maxWorstCaseLordenDelay [NeZero M] (μ : Measure 𝒳)
    (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) (ℓ : Fin M) :
    worstCaseLordenDelay μ g₀ (g ℓ) τ ≤ maxWorstCaseLordenDelay μ g₀ g τ :=
  Finset.le_sup' (fun r : Fin M ↦ worstCaseLordenDelay μ g₀ (g r) τ) (Finset.mem_univ ℓ)

/-- Monotonicity of `maxWorstCaseLordenDelay` with respect to pathwise stopping-time dominance. -/
theorem maxWorstCaseLordenDelay_mono [NeZero M] {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsDensity μ (g₀ i)) (hg : ∀ ℓ i, IsDensity μ (g ℓ i))
    {τ₁ τ₂ : (ℕ → 𝒳) → ℕ∞} (hτ₁ : Measurable τ₁) (hτ₂ : Measurable τ₂)
    (hle : ∀ ω, τ₁ ω ≤ τ₂ ω) :
    maxWorstCaseLordenDelay μ g₀ g τ₁ ≤ maxWorstCaseLordenDelay μ g₀ g τ₂ := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun ℓ _ ↦ ?_
  refine (iSup_mono fun k ↦ ?_).trans (worstCaseLordenDelay_le_maxWorstCaseLordenDelay μ g₀ g τ₂ ℓ)
  rw [essSupCondLordenDelay_le_iff hg₀ (hg ℓ) hτ₁]
  intro A hA
  refine (lintegral_mono fun ω ↦ ENat.toENNReal_mono ?_).trans
    ((essSupCondLordenDelay_le_iff hg₀ (hg ℓ) hτ₂).mp le_rfl A hA)
  exact tsub_le_tsub_right (add_le_add_left (hle ω) 1) _

/-- Finite-parameter false-alarm and fault-isolation constraint class of adapted pairs `(τ, δ)`
satisfying `\mathrm{E}_\infty[\tau] \ge \beta_{\mathrm{eff}}` and
`\mathrm{P}_1^{(\ell)}(\tau < \infty, \delta \ne \ell) \le a_\beta \mathrm{E}_1^{(\ell)}[\tau]`. -/
def isolationConstraintClass (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ) (g : Fin M → Fin T → 𝒳 → ℝ)
    (β_eff a_β : ℝ) : Set (((ℕ → 𝒳) → ℕ∞) × ((ℕ → 𝒳) → Fin M)) :=
  {p | IsObsDecisionPair p.1 p.2 ∧ ENNReal.ofReal β_eff ≤ preChangeARL μ g₀ p.1 ∧
    ∀ ℓ : Fin M, changePointLaw μ g₀ (g ℓ) 1 {ω | p.1 ω ≠ ⊤ ∧ p.2 ω ≠ ℓ} ≤
      ENNReal.ofReal a_β * ∫⁻ ω, (p.1 ω).toENNReal ∂changePointLaw μ g₀ (g ℓ) 1}

/-- Definitional unfolding of `isolationConstraintClass`. -/
theorem isolationConstraintClass_def (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (β_eff a_β : ℝ) :
    isolationConstraintClass μ g₀ g β_eff a_β =
      {p | IsObsDecisionPair p.1 p.2 ∧ ENNReal.ofReal β_eff ≤ preChangeARL μ g₀ p.1 ∧
        ∀ ℓ : Fin M, changePointLaw μ g₀ (g ℓ) 1 {ω | p.1 ω ≠ ⊤ ∧ p.2 ω ≠ ℓ} ≤
          ENNReal.ofReal a_β * ∫⁻ ω, (p.1 ω).toENNReal ∂changePointLaw μ g₀ (g ℓ) 1} := rfl

@[simp, grind =]
theorem mem_isolationConstraintClass_iff {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} {β_eff a_β : ℝ}
    {p : ((ℕ → 𝒳) → ℕ∞) × ((ℕ → 𝒳) → Fin M)} :
    p ∈ isolationConstraintClass μ g₀ g β_eff a_β ↔
      IsObsDecisionPair p.1 p.2 ∧ ENNReal.ofReal β_eff ≤ preChangeARL μ g₀ p.1 ∧
        ∀ ℓ : Fin M, changePointLaw μ g₀ (g ℓ) 1 {ω | p.1 ω ≠ ⊤ ∧ p.2 ω ≠ ℓ} ≤
          ENNReal.ofReal a_β * ∫⁻ ω, (p.1 ω).toENNReal ∂changePointLaw μ g₀ (g ℓ) 1 := Iff.rfl

/-- Asymptotic admissibility `(τ_β, δ_β) ∈ C_β` as `β → ∞`: pre-change ARL `\ge \beta(1 + o(1))`
and fault-isolation error multiplier `a_β > 0` satisfying `\log a_\beta^{-1} \sim \log \beta`. -/
def IsAsymptoticIsolationAdmissible (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (τ : ℝ → (ℕ → 𝒳) → ℕ∞) (δ : ℝ → (ℕ → 𝒳) → Fin M) : Prop :=
  ∃ (o a : ℝ → ℝ), Tendsto o atTop (nhds 0) ∧ (∀ᶠ β in atTop, 0 < a β) ∧
    Asymptotics.IsEquivalent atTop (fun β ↦ Real.log (a β)⁻¹) Real.log ∧
    ∀ᶠ β in atTop, (τ β, δ β) ∈ isolationConstraintClass μ g₀ g (β * (1 + o β)) (a β)

/-- Definitional unfolding of `IsAsymptoticIsolationAdmissible`. -/
theorem isAsymptoticIsolationAdmissible_def (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (τ : ℝ → (ℕ → 𝒳) → ℕ∞) (δ : ℝ → (ℕ → 𝒳) → Fin M) :
    IsAsymptoticIsolationAdmissible μ g₀ g τ δ =
      (∃ (o a : ℝ → ℝ), Tendsto o atTop (nhds 0) ∧ (∀ᶠ β in atTop, 0 < a β) ∧
        Asymptotics.IsEquivalent atTop (fun β ↦ Real.log (a β)⁻¹) Real.log ∧
        ∀ᶠ β in atTop, (τ β, δ β) ∈ isolationConstraintClass μ g₀ g (β * (1 + o β)) (a β)) := rfl

end IsolationInformationAndConstraints

/-! ### Conditional probability independence and uniform i.p.i.d. LLR tail convergence -/

section IsolationIPIDDeviationBounds

private lemma sum_range_mul_eq_fin_aux {T : ℕ} (z : ℕ → ℝ) :
    ∀ q : ℕ, ∑ i ∈ Finset.range (q * T), z i = ∑ r : Fin T, ∑ j ∈ Finset.range q, z (j * T + r.1)
  | 0 => by simp
  | q + 1 => by
    rw [show (q + 1) * T = q * T + T by ring, Finset.sum_range_add, sum_range_mul_eq_fin_aux z q,
      ← Fin.sum_univ_eq_sum_range (fun r ↦ z (q * T + r)) T, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_range_succ _ q).symm

private lemma tendsto_sum_finset_aux {ι α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i s _ ih =>
    simp_rw [Finset.sum_cons]; exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

variable {T M : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma infinitePi_inter_eq_mul_obsFiltration (Q : ℕ → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (Q i)] (k : ℕ) {F B : Set (ℕ → 𝒳)}
    (hF : MeasurableSet[obsFiltration 𝒳 (k - 1)] F) (hB : MeasurableSet B) :
    Measure.infinitePi Q (F ∩ (fun ω j ↦ ω (k + j)) ⁻¹' B) =
      Measure.infinitePi Q F * Measure.infinitePi Q ((fun ω j ↦ ω (k + j)) ⁻¹' B) := by
  obtain ⟨F₀, hF₀, rfl⟩ := measurableSet_obsFiltration_iff.mp hF
  have hdisj : Disjoint (Set.Iio k) (Set.Ici k) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_Iio.mp h1).not_ge (mem_Ici.mp h2)
  exact ((TauCeti.Probability.indepFun_domRestrict_infinitePi Q hdisj).comp
    (Measurable.of_eval (f := fun (z : Set.Iio k → 𝒳) (i : Finset.Icc 1 (k - 1)) ↦
      z ⟨i.1, by have := Finset.mem_Icc.mp i.2; simp; omega⟩) fun _ ↦ measurable_pi_apply _)
    (Measurable.of_eval (f := fun (z : Set.Ici k → 𝒳) (j : ℕ) ↦ z ⟨k + j, by simp⟩)
      fun _ ↦ measurable_pi_apply _)).measure_inter_preimage_eq_mul _ _ hF₀ hB

private lemma isFiniteMeasure_trim_obs {P : Measure (ℕ → 𝒳)} [IsProbabilityMeasure P] (k : ℕ) :
    IsFiniteMeasure (P.trim ((obsFiltration 𝒳).le k)) :=
  ⟨by rw [trim_measurableSet_eq ((obsFiltration 𝒳).le k) .univ]; exact measure_lt_top P _⟩

/-- Independence of post-`k` trajectory events from `obsFiltration 𝒳 (k - 1)` reduces their
essential supremum conditional probability under `changePointLaw μ f g₁ ν` to the unconditional
probability. -/
theorem essSup_condProb_postSeq_eq {μ : Measure 𝒳} {f g₁ : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg₁ : ∀ i, IsDensity μ (g₁ i)) (ν k : ℕ)
    {B : Set (ℕ → 𝒳)} (hB : MeasurableSet B) :
    essSup (fun ω ↦ ENNReal.ofReal ((changePointLaw μ f g₁ ν)[
      ((fun ω' j ↦ ω' (k + j)) ⁻¹' B).indicator (1 : (ℕ → 𝒳) → ℝ) |
        obsFiltration 𝒳 (k - 1)] ω)) (changePointLaw μ f g₁ ν) =
      changePointLaw μ f g₁ ν ((fun ω' j ↦ ω' (k + j)) ⁻¹' B) := by
  let P := changePointLaw μ f g₁ ν
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_changePointLaw hf hg₁ ν
  let _ := isFiniteMeasure_trim_obs (𝒳 := 𝒳) (P := P) (k - 1)
  let sh : (ℕ → 𝒳) → (ℕ → 𝒳) := fun ω j ↦ ω (k + j)
  have hsh : Measurable sh := Measurable.of_eval fun j ↦ measurable_pi_apply (k + j)
  let m₁ := MeasurableSpace.comap sh inferInstance
  have hm₁ : m₁ ≤ MeasurableSpace.pi := fun _ ⟨s, hs, h⟩ ↦ h ▸ hs.preimage hsh
  have hsm : StronglyMeasurable[m₁] ((sh ⁻¹' B).indicator (1 : (ℕ → 𝒳) → ℝ)) :=
    (@stronglyMeasurable_const _ _ m₁ _ (1 : ℝ)).indicator ⟨B, hB, rfl⟩
  have hind : Indep m₁ (obsFiltration 𝒳 (k - 1)) P := by
    rw [ProbabilityTheory.Indep_iff]; rintro _ _ ⟨s, hs, rfl⟩ ht₂
    let Q (n : ℕ) : Measure 𝒳 := if n = 0 then densityMeasure μ (f 0)
      else if n < ν then densityMeasure μ (f (slotIdx T n)) else densityMeasure μ (g₁ (slotIdx T n))
    let _ (n : ℕ) : IsProbabilityMeasure (Q n) := by
      dsimp [Q]; split_ifs <;> [exact (hf _).isProbabilityMeasure_densityMeasure;
        exact (hf _).isProbabilityMeasure_densityMeasure;
        exact (hg₁ _).isProbabilityMeasure_densityMeasure]
    rw [show P = Measure.infinitePi Q from changePointLaw_def μ f g₁ ν, Set.inter_comm,
      infinitePi_inter_eq_mul_obsFiltration Q k ht₂ hs, mul_comm]
  have hae := MeasureTheory.condExp_indep_eq hm₁ ((obsFiltration 𝒳).le (k - 1)) hsm hind
  have hint_eq : ∫ ω, (sh ⁻¹' B).indicator (1 : (ℕ → 𝒳) → ℝ) ω ∂P = P.real (sh ⁻¹' B) := by
    simp [integral_indicator_one (hB.preimage hsh), Measure.real]
  have hae_enn : (fun ω ↦ ENNReal.ofReal
      (P[(sh ⁻¹' B).indicator (1 : (ℕ → 𝒳) → ℝ) | obsFiltration 𝒳 (k - 1)] ω)) =ᵐ[P]
      fun _ ↦ P (sh ⁻¹' B) :=
    hae.mono fun ω hω ↦ by
      dsimp only at hω ⊢
      rw [hω, hint_eq, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rw [essSup_congr_ae hae_enn, essSup_const _ (IsProbabilityMeasure.ne_zero P)]

/-- Uniform conditional maximal upper-tail convergence of pairwise post-change log-likelihood
ratios across all change points `ν = k + 1` when `0 < I_{\ell m} < \infty`. -/
theorem tendsto_iSup_essSup_condProb_sup_sum_llr_ge {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ r i, IsPosDensity μ (g r i)) (ℓ : Fin M) (m : Fin (M + 1))
    (hpos : 0 < isolationKLDiv μ g₀ g ℓ m) (hfin : isolationKLDiv μ g₀ g ℓ m ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ⨆ k : ℕ, essSup (fun ω ↦ ENNReal.ofReal
      ((changePointLaw μ g₀ (g ℓ) (k + 1))[Set.indicator
        {ω' | (isolationKLDiv μ g₀ g ℓ m).toReal * (1 + δ) * (n : ℝ) ≤
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun t ↦
            ∑ i ∈ Finset.Icc (k + 1) (k + 1 + t),
              Real.log (g ℓ (slotIdx T i) (ω' i) /
                allRegimeDensity g₀ g m (slotIdx T i) (ω' i))}
        (1 : (ℕ → 𝒳) → ℝ) | obsFiltration 𝒳 k] ω)) (changePointLaw μ g₀ (g ℓ) (k + 1)))
      atTop (nhds 0) := by
  have hm_pos := isPosDensity_allRegimeDensity hg₀ hg m
  refine (tendsto_iSup_prob_sup_sum_llr_ge (fun i ↦ (hg₀ i).isDensity) hm_pos (hg ℓ) hpos hfin
    hδ).congr fun n ↦ iSup_congr fun k ↦ ?_
  let B : Set (ℕ → 𝒳) := {y | (isolationKLDiv μ g₀ g ℓ m).toReal * (1 + δ) * (n : ℝ) ≤
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun t ↦
      ∑ j ∈ Finset.range (t + 1), Real.log (g ℓ (slotIdx T (k + 1 + j)) (y j) /
        allRegimeDensity g₀ g m (slotIdx T (k + 1 + j)) (y j))}
  have hB : MeasurableSet B := measurableSet_le measurable_const
    (measurable_finset_sup' _ fun t _ ↦ Finset.measurable_sum _ fun j _ ↦
      (((hg ℓ _).measurable.comp (measurable_pi_apply j)).div
        ((hm_pos _).measurable.comp (measurable_pi_apply j))).log)
  have hpre : {ω' : ℕ → 𝒳 | (isolationKLDiv μ g₀ g ℓ m).toReal * (1 + δ) * (n : ℝ) ≤
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun t ↦
        ∑ i ∈ Finset.Icc (k + 1) (k + 1 + t), Real.log (g ℓ (slotIdx T i) (ω' i) /
          allRegimeDensity g₀ g m (slotIdx T i) (ω' i))} =
      (fun ω' j ↦ ω' (k + 1 + j)) ⁻¹' B := by
    ext ω'; simp only [mem_ofPred_eq, mem_preimage, B]
    refine eq_iff_iff.mp (congrArg (_ ≤ ·)
      (Finset.sup'_congr Finset.nonempty_range_add_one rfl fun t _ ↦ ?_))
    rw [show Finset.Icc (k + 1) (k + 1 + t) = Finset.Ico (k + 1) (k + 1 + (t + 1)) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
  rw [← isolationKLDiv_def μ g₀ g ℓ m, hpre]
  simpa only [Nat.add_sub_cancel] using
    (essSup_condProb_postSeq_eq (fun i ↦ (hg₀ i).isDensity) (fun i ↦ (hg ℓ i).isDensity)
      (k + 1) (k + 1) hB).symm

/-- Uniform conditional post-change block lower-tail convergence across all `1 ≤ ν ≤ k` when
`I_{\ell m} < \infty`. -/
theorem tendsto_iSup_essSup_condProb_sum_llr_div_le {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ r i, IsPosDensity μ (g r i)) (ℓ : Fin M) (m : Fin (M + 1))
    (hfin : isolationKLDiv μ g₀ g ℓ m ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν) (k : ℕ) (_ : ν ≤ k),
      essSup (fun ω ↦ ENNReal.ofReal ((changePointLaw μ g₀ (g ℓ) ν)[Set.indicator
        {ω' | (∑ i ∈ Finset.Ico k (k + n),
          Real.log (g ℓ (slotIdx T i) (ω' i) /
            allRegimeDensity g₀ g m (slotIdx T i) (ω' i))) / (n : ℝ) ≤
            (isolationKLDiv μ g₀ g ℓ m).toReal - δ}
        (1 : (ℕ → 𝒳) → ℝ) | obsFiltration 𝒳 (k - 1)] ω)) (changePointLaw μ g₀ (g ℓ) ν))
      atTop (nhds 0) := by
  have hm_pos := isPosDensity_allRegimeDensity hg₀ hg m
  refine (tendsto_iSup_prob_sum_llr_div_le (fun i ↦ (hg₀ i).isDensity) hm_pos (hg ℓ) hfin
    hδ).congr fun n ↦ iSup_congr fun ν ↦ iSup_congr fun _ ↦ iSup_congr fun k ↦
      iSup_congr fun _ ↦ ?_
  let B : Set (ℕ → 𝒳) := {y | (∑ j ∈ Finset.range n,
    Real.log (g ℓ (slotIdx T (k + j)) (y j) /
      allRegimeDensity g₀ g m (slotIdx T (k + j)) (y j))) / (n : ℝ) ≤
      (isolationKLDiv μ g₀ g ℓ m).toReal - δ}
  have hB : MeasurableSet B := measurableSet_le
    ((Finset.measurable_sum _ fun j _ ↦ (((hg ℓ _).measurable.comp (measurable_pi_apply j)).div
      ((hm_pos _).measurable.comp (measurable_pi_apply j))).log).div measurable_const)
    measurable_const
  have hpre : {ω' : ℕ → 𝒳 | (∑ i ∈ Finset.Ico k (k + n),
      Real.log (g ℓ (slotIdx T i) (ω' i) /
        allRegimeDensity g₀ g m (slotIdx T i) (ω' i))) / (n : ℝ) ≤
        (isolationKLDiv μ g₀ g ℓ m).toReal - δ} = (fun ω' j ↦ ω' (k + j)) ⁻¹' B := by
    ext ω'; simp [B, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
  rw [← isolationKLDiv_def μ g₀ g ℓ m, hpre,
    essSup_condProb_postSeq_eq (fun i ↦ (hg₀ i).isDensity) (fun i ↦ (hg ℓ i).isDensity) ν k hB]

private lemma slotIdx_add_mul_period_aux {k : ℕ} (hk : 1 ≤ k) :
    ∀ q : ℕ, slotIdx T (k + q * T) = slotIdx T k
  | 0 => by simp
  | q + 1 => by
    rw [show k + (q + 1) * T = (k + q * T) + T by ring, slotIdx_add_period T (by omega),
      slotIdx_add_mul_period_aux hk q]

private lemma slotIdx_add_eq_mod_aux {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    slotIdx T (k + j) = slotIdx T ((slotIdx T k).1 + 1 + j) := by
  have hd := Nat.div_add_mod (k - 1) T; rw [Nat.mul_comm] at hd
  rw [show k + j = ((slotIdx T k).1 + 1 + j) + ((k - 1) / T) * T by rw [slotIdx_val]; omega,
    slotIdx_add_mul_period_aux (by omega)]

private lemma slotIdx_shift_bij_aux {ν : ℕ} (hν : 1 ≤ ν) :
    Function.Bijective (fun r : Fin T ↦ slotIdx T (ν + r.1)) :=
  Finite.injective_iff_bijective.mp fun r₁ r₂ h ↦ by
    have hval : (ν - 1) + r₁.1 ≡ (ν - 1) + r₂.1 [MOD T] := by
      have hv := congrArg Fin.val h; simp only [slotIdx_val] at hv
      rwa [show ν + r₁.1 - 1 = (ν - 1) + r₁.1 by omega,
        show ν + r₂.1 - 1 = (ν - 1) + r₂.1 by omega] at hv
    ext; rw [← Nat.mod_eq_of_lt r₁.2, ← Nat.mod_eq_of_lt r₂.2, hval.add_left_cancel' (ν - 1)]

private lemma tendsto_sum_range_div_of_mod_aux {z : ℕ → ℝ} {m : Fin T → ℝ}
    (hm : ∀ r : Fin T,
      Tendsto (fun q : ℕ ↦ (∑ j ∈ Finset.range q, z (j * T + r.1)) / (q : ℝ)) atTop (nhds (m r))) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, z i) / (n : ℝ)) atTop
      (nhds ((∑ r : Fin T, m r) / (T : ℝ))) := by
  have hT_pos : 0 < T := NeZero.pos T; have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  let c (r : Fin T) (n : ℕ) : ℕ := if r.1 < n % T then n / T + 1 else n / T
  have hsplit (n : ℕ) :
      ∑ i ∈ Finset.range n, z i = ∑ r : Fin T, ∑ j ∈ Finset.range (c r n), z (j * T + r.1) := by
    rw [show Finset.range n = Finset.range (n / T * T + n % T) from congrArg Finset.range
      (by have hd := Nat.div_add_mod n T; linarith [Nat.mul_comm T (n / T)]),
      Finset.sum_range_add, sum_range_mul_eq_fin_aux,
      show ∑ l ∈ Finset.range (n % T), z (n / T * T + l) =
        ∑ r : Fin T, if r.1 < n % T then z (n / T * T + r.1) else 0 by
        rw [Fin.sum_univ_eq_sum_range (fun l ↦ if l < n % T then z (n / T * T + l) else 0) T,
          ← Finset.sum_subset (Finset.range_mono (Nat.mod_lt n hT_pos).le)
            (fun l _ hl ↦ ite_eq_right fun h ↦ hl (Finset.mem_range.mpr h))]
        exact Finset.sum_congr rfl fun l hl ↦ (ite_eq_left (Finset.mem_range.mp hl)).symm,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      dsimp only [c]; split_ifs <;> simp [Finset.sum_range_succ]
  have hr_lim (r : Fin T) : Tendsto (fun n : ℕ ↦
      (∑ j ∈ Finset.range (c r n), z (j * T + r.1)) / (n : ℝ)) atTop (nhds (m r / (T : ℝ))) := by
    have hc_top : Tendsto (c r) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
      ⟨b * T, fun n hn ↦ ((Nat.le_div_iff_mul_le hT_pos).mpr hn).trans
        (by dsimp [c]; split_ifs <;> omega)⟩
    have hinv0 := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlo : Tendsto (fun n : ℕ ↦ (T : ℝ)⁻¹ - (n : ℝ)⁻¹) atTop (nhds ((T : ℝ)⁻¹)) := by
      simpa using tendsto_const_nhds.sub hinv0
    have hhi : Tendsto (fun n : ℕ ↦ (T : ℝ)⁻¹ + (n : ℝ)⁻¹) atTop (nhds ((T : ℝ)⁻¹)) := by
      simpa using tendsto_const_nhds.add hinv0
    have hc_rat : Tendsto (fun n : ℕ ↦ (c r n : ℝ) / (n : ℝ)) atTop (nhds ((T : ℝ)⁻¹)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
        filter_upwards [eventually_ge_atTop 1] with n hn <;>
        (have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
         have hd := Nat.div_add_mod n T; have := Nat.mod_lt n hT_pos; rw [Nat.mul_comm] at hd)
      · have h1 : (n : ℝ) ≤ (c r n : ℝ) * (T : ℝ) + (T : ℝ) := by
          exact_mod_cast (by dsimp [c]; split_ifs <;> [rw [Nat.add_mul, one_mul]; skip] <;> omega :
            n ≤ c r n * T + T)
        rw [le_div_iff₀ hn_pos, show ((T : ℝ)⁻¹ - (n : ℝ)⁻¹) * (n : ℝ) =
          ((n : ℝ) - (T : ℝ)) / (T : ℝ) by field_simp, div_le_iff₀ hT_rpos]; linarith
      · have h2 : (c r n : ℝ) * (T : ℝ) ≤ (n : ℝ) + (T : ℝ) := by
          exact_mod_cast (by dsimp [c]; split_ifs <;> [rw [Nat.add_mul, one_mul]; skip] <;> omega :
            c r n * T ≤ n + T)
        rw [div_le_iff₀ hn_pos, show ((T : ℝ)⁻¹ + (n : ℝ)⁻¹) * (n : ℝ) =
          ((n : ℝ) + (T : ℝ)) / (T : ℝ) by field_simp, le_div_iff₀ hT_rpos]; linarith
    have hprod := ((hm r).comp hc_top).mul hc_rat; rw [← div_eq_mul_inv] at hprod
    refine hprod.congr' ?_; filter_upwards [eventually_ge_atTop T] with n hn
    have : 1 ≤ c r n := ((Nat.le_div_iff_mul_le hT_pos).mpr (by simpa using hn)).trans
      (by dsimp [c]; split_ifs <;> omega)
    dsimp only [Function.comp_def]; exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  rw [Finset.sum_div]; refine (tendsto_sum_finset_aux Finset.univ fun r _ ↦ hr_lim r).congr
    fun n ↦ ?_
  rw [← Finset.sum_div, hsplit]

private lemma tendsto_iSup_prob_sum_slot_div_le {μ : Measure 𝒳} {f g₁ : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg₁ : ∀ i, IsDensity μ (g₁ i)) {u : Fin T → 𝒳 → ℝ}
    (hu_meas : ∀ i, Measurable (u i)) (hu_int : ∀ i, Integrable (u i) (densityMeasure μ (g₁ i)))
    {c : ℝ} (hc : c < (∑ i : Fin T, ∫ x, u i x ∂densityMeasure μ (g₁ i)) / (T : ℝ)) :
    Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν) (k : ℕ) (_ : ν ≤ k), changePointLaw μ f g₁ ν
      {ω | (∑ i ∈ Finset.Ico k (k + n), u (slotIdx T i) (ω i)) / (n : ℝ) ≤ c}) atTop (nhds 0) := by
  let mean_u := (∑ i : Fin T, ∫ x, u i x ∂densityMeasure μ (g₁ i)) / (T : ℝ)
  have hmap_post {ν' k' : ℕ} (h1 : 1 ≤ ν') (h2 : ν' ≤ k') :
      (changePointLaw μ f g₁ ν').map (fun ω j ↦ ω (k' + j)) =
        Measure.infinitePi (fun j : ℕ ↦ densityMeasure μ (g₁ (slotIdx T (k' + j)))) := by
    let Q (n : ℕ) : Measure 𝒳 := if n = 0 then densityMeasure μ (f 0)
      else if n < ν' then densityMeasure μ (f (slotIdx T n))
      else densityMeasure μ (g₁ (slotIdx T n))
    let _ (n : ℕ) : IsProbabilityMeasure (Q n) := by
      dsimp [Q]; split_ifs <;> [exact (hf _).isProbabilityMeasure_densityMeasure;
        exact (hf _).isProbabilityMeasure_densityMeasure;
        exact (hg₁ _).isProbabilityMeasure_densityMeasure]
    rw [show changePointLaw μ f g₁ ν' = Measure.infinitePi Q from changePointLaw_def μ f g₁ ν',
      Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ Nat.add_left_cancel h)]
    congr 1; funext j; dsimp only [Q]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hae_slot (r : Fin T) : ∀ᵐ ω ∂changePointLaw μ f g₁ (r.1 + 1),
      Tendsto (fun n : ℕ ↦
        (∑ j ∈ Finset.range n, u (slotIdx T (r.1 + 1 + j)) (ω (r.1 + 1 + j))) / (n : ℝ))
        atTop (nhds mean_u) := by
    let ν := r.1 + 1; have hν : 1 ≤ ν := Nat.le_add_left 1 r.1
    let Q (n : ℕ) : Measure 𝒳 := if n = 0 then densityMeasure μ (f 0)
      else if n < ν then densityMeasure μ (f (slotIdx T n)) else densityMeasure μ (g₁ (slotIdx T n))
    let _ (n : ℕ) : IsProbabilityMeasure (Q n) := by
      dsimp [Q]; split_ifs <;> [exact (hf _).isProbabilityMeasure_densityMeasure;
        exact (hf _).isProbabilityMeasure_densityMeasure;
        exact (hg₁ _).isProbabilityMeasure_densityMeasure]
    let P := Measure.infinitePi Q
    let idx (s : Fin T) (q : ℕ) : ℕ := ν + (q * T + s.1)
    let Y (s : Fin T) (q : ℕ) (ω : ℕ → 𝒳) : ℝ := u (slotIdx T (ν + s.1)) (ω (idx s q))
    have hmap_idx (s : Fin T) (q : ℕ) :
        P.map (fun ω : ℕ → 𝒳 ↦ ω (idx s q)) = densityMeasure μ (g₁ (slotIdx T (ν + s.1))) := by
      rw [show densityMeasure μ (g₁ (slotIdx T (ν + s.1))) = Q (idx s q) by
        dsimp [Q, idx]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show ν + (q * T + s.1) = (ν + s.1) + q * T by ring,
          slotIdx_add_mul_period_aux (by omega)]]
      exact (measurePreserving_eval_infinitePi Q (idx s q)).map_eq
    have hslln (s : Fin T) : ∀ᵐ ω ∂P,
        Tendsto (fun q : ℕ ↦ (∑ j ∈ Finset.range q, Y s j ω) / (q : ℝ)) atTop
          (nhds (∫ x, u (slotIdx T (ν + s.1)) x ∂densityMeasure μ (g₁ (slotIdx T (ν + s.1))))) := by
      have hY0_int : Integrable (Y s 0) P := (integrable_map_measure
        (hu_meas _).aestronglyMeasurable (measurable_pi_apply _).aemeasurable).mp
        (hmap_idx s 0 ▸ hu_int _)
      have hY0_mean : ∫ ω, Y s 0 ω ∂P =
          ∫ x, u (slotIdx T (ν + s.1)) x ∂densityMeasure μ (g₁ (slotIdx T (ν + s.1))) := by
        rw [← hmap_idx s 0, integral_map (measurable_pi_apply _).aemeasurable
          (hu_meas _).aestronglyMeasurable]
      have hind : Pairwise fun i j ↦ IndepFun (Y s i) (Y s j) P := fun _ _ hij ↦
        (((TauCeti.Probability.iIndepFun_eval_infinitePi Q).precomp
          (fun _ _ h ↦ Nat.mul_right_cancel (NeZero.pos T) (by dsimp [idx] at h; omega))).comp
          (fun _ ↦ u (slotIdx T (ν + s.1))) (fun _ ↦ hu_meas _)).indepFun hij
      have hid (q : ℕ) : IdentDistrib (Y s q) (Y s 0) P P :=
        ⟨((hu_meas _).comp (measurable_pi_apply _)).aemeasurable,
          ((hu_meas _).comp (measurable_pi_apply _)).aemeasurable, by
          change P.map (u _ ∘ fun ω ↦ ω (idx s q)) = P.map (u _ ∘ fun ω ↦ ω (idx s 0))
          rw [← Measure.map_map (hu_meas _) (measurable_pi_apply _),
            ← Measure.map_map (hu_meas _) (measurable_pi_apply _), hmap_idx, hmap_idx]⟩
      simpa only [hY0_mean] using ProbabilityTheory.strong_law_ae_real (Y s) hY0_int hind hid
    rw [changePointLaw_def μ f g₁ ν]
    filter_upwards [ae_all_iff.mpr hslln] with ω hω
    have hY_eq (s : Fin T) (j : ℕ) :
        Y s j ω = u (slotIdx T (ν + (j * T + s.1))) (ω (ν + (j * T + s.1))) := by
      dsimp [Y, idx]; rw [show ν + (j * T + s.1) = (ν + s.1) + j * T by ring,
        slotIdx_add_mul_period_aux (by omega)]
    have hmod := tendsto_sum_range_div_of_mod_aux
      (z := fun j ↦ u (slotIdx T (ν + j)) (ω (ν + j)))
      (m := fun s ↦ ∫ x, u (slotIdx T (ν + s.1)) x ∂densityMeasure μ (g₁ (slotIdx T (ν + s.1))))
      fun s ↦ by simpa only [hY_eq] using hω s
    simpa only [show (∑ s : Fin T, ∫ x, u (slotIdx T (ν + s.1)) x
        ∂densityMeasure μ (g₁ (slotIdx T (ν + s.1)))) / (T : ℝ) = mean_u from
      congrArg (· / (T : ℝ)) (Equiv.sum_comp (Equiv.ofBijective _ (slotIdx_shift_bij_aux hν))
        (fun s ↦ ∫ x, u s x ∂densityMeasure μ (g₁ s)))] using hmod
  let C (r : Fin T) (n : ℕ) : Set (ℕ → 𝒳) :=
    {y | (∑ j ∈ Finset.range n, u (slotIdx T (r.1 + 1 + j)) (y j)) / (n : ℝ) ≤ c}
  have hC_meas (r : Fin T) (n : ℕ) : MeasurableSet (C r n) :=
    measurableSet_le ((Finset.measurable_sum _ fun j _ ↦
      (hu_meas _).comp (measurable_pi_apply j)).div measurable_const) measurable_const
  have hr_zero (r : Fin T) : Tendsto (fun n ↦ changePointLaw μ f g₁ (r.1 + 1)
      ((fun ω j ↦ ω (r.1 + 1 + j)) ⁻¹' C r n)) atTop (nhds 0) := by
    let P := changePointLaw μ f g₁ (r.1 + 1)
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_changePointLaw hf hg₁ (r.1 + 1)
    have hE (n : ℕ) : MeasurableSet ((fun ω : ℕ → 𝒳 ↦ fun j ↦ ω (r.1 + 1 + j)) ⁻¹' C r n) :=
      (hC_meas r n).preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    simpa [lintegral_indicator_one, hE] using tendsto_lintegral_of_dominated_convergence
      (F := fun n ↦ ((fun ω : ℕ → 𝒳 ↦ fun j ↦ ω (r.1 + 1 + j)) ⁻¹' C r n).indicator
        (1 : (ℕ → 𝒳) → ℝ≥0∞))
      (f := fun _ ↦ 0) (fun _ ↦ (1 : ℝ≥0∞)) (fun n ↦ measurable_const.indicator (hE n))
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        by_cases h : ω ∈ (fun ω' j ↦ ω' (r.1 + 1 + j)) ⁻¹' C r n <;> simp [h])
      (by simp) ((hae_slot r).mono fun ω hω ↦ tendsto_const_nhds.congr'
        (((tendsto_order.mp hω).1 c hc).mono fun n hn ↦ by
          have hnot : ω ∉ (fun ω' j ↦ ω' (r.1 + 1 + j)) ⁻¹' C r n := hn.not_ge
          simp [hnot]))
  have hsum : Tendsto (fun n ↦ ∑ r : Fin T, changePointLaw μ f g₁ (r.1 + 1)
      ((fun ω j ↦ ω (r.1 + 1 + j)) ⁻¹' C r n)) atTop (nhds 0) := by
    simpa using tendsto_sum_finset_aux Finset.univ fun r _ ↦ hr_zero r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun n ↦ iSup_le fun ν ↦ iSup_le fun hν ↦ iSup_le fun k ↦ iSup_le fun hνk ↦ ?_
  have hpre : {ω : ℕ → 𝒳 | (∑ i ∈ Finset.Ico k (k + n), u (slotIdx T i) (ω i)) / (n : ℝ) ≤ c} =
      (fun ω j ↦ ω (k + j)) ⁻¹' C (slotIdx T k) n := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, C, Finset.sum_Ico_eq_sum_range,
      add_tsub_cancel_left]
    exact eq_iff_iff.mp (congrArg (· / (n : ℝ) ≤ c) (Finset.sum_congr rfl fun j _ ↦
      congrArg (fun s ↦ u s (ω (k + j))) (slotIdx_add_eq_mod_aux (hν.trans hνk) j)))
  have hsh_eq : changePointLaw μ f g₁ ν ((fun ω j ↦ ω (k + j)) ⁻¹' C (slotIdx T k) n) =
      changePointLaw μ f g₁ ((slotIdx T k).1 + 1)
        ((fun ω j ↦ ω ((slotIdx T k).1 + 1 + j)) ⁻¹' C (slotIdx T k) n) := by
    rw [← Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply (k + j))
      (hC_meas _ n), ← Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply
      ((slotIdx T k).1 + 1 + j)) (hC_meas _ n), hmap_post hν hνk, hmap_post (by omega) le_rfl]
    simp_rw [slotIdx_add_eq_mod_aux (hν.trans hνk)]
  rw [hpre, hsh_eq]
  exact Finset.single_le_sum (f := fun r : Fin T ↦ changePointLaw μ f g₁ (r.1 + 1)
    ((fun ω j ↦ ω (r.1 + 1 + j)) ⁻¹' C r n)) (fun _ _ ↦ zero_le) (Finset.mem_univ _)

/-- Uniform post-change block lower-tail convergence below any real rate `c` with
`ENNReal.ofReal c < minIsolationKLDiv μ g₀ g` for every distinct regime `m ≠ ℓ.succ` (including
pairs with `isolationKLDiv μ g₀ g ℓ m = ⊤`). -/
theorem tendsto_iSup_prob_sum_llr_div_le_minIsolationKLDiv [NeZero M] {μ : Measure 𝒳}
    [SigmaFinite μ] {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ}
    (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg : ∀ r i, IsPosDensity μ (g r i)) (ℓ : Fin M)
    {m : Fin (M + 1)} (hm : m ≠ ℓ.succ) {c : ℝ} (hc : ENNReal.ofReal c < minIsolationKLDiv μ g₀ g) :
    Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν) (k : ℕ) (_ : ν ≤ k), changePointLaw μ g₀ (g ℓ) ν
      {ω | (∑ i ∈ Finset.Ico k (k + n),
        Real.log (g ℓ (slotIdx T i) (ω i) /
          allRegimeDensity g₀ g m (slotIdx T i) (ω i))) / (n : ℝ) ≤ c}) atTop (nhds 0) := by
  have hm_pos := isPosDensity_allRegimeDensity hg₀ hg m
  by_cases hfin_m : isolationKLDiv μ g₀ g ℓ m ≠ ⊤
  · have hlt_m := hc.trans_le (minIsolationKLDiv_le_isolationKLDiv μ g₀ g ℓ hm)
    have hc_lt : c < (isolationKLDiv μ g₀ g ℓ m).toReal := by
      rcases le_or_gt c 0 with hc0 | hc0
      · exact hc0.trans_lt (ENNReal.toReal_pos
          ((zero_le (a := ENNReal.ofReal c)).trans_lt hlt_m).ne' hfin_m)
      · exact (ENNReal.ofReal_lt_iff_lt_toReal hc0.le hfin_m).mp hlt_m
    set δ := (isolationKLDiv μ g₀ g ℓ m).toReal - c
    have hδ : 0 < δ := sub_pos.mpr hc_lt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iSup_prob_sum_llr_div_le (fun i ↦ (hg₀ i).isDensity) hm_pos (hg ℓ) hfin_m hδ)
      (fun _ ↦ zero_le) fun n ↦ iSup_mono fun ν ↦ iSup_mono fun _ ↦ iSup_mono fun k ↦
        iSup_mono fun _ ↦ measure_mono fun ω (hω : _ ≤ c) ↦ ?_
    change _ ≤ (periodicKLDiv μ (g ℓ) (allRegimeDensity g₀ g m)).toReal - δ
    rw [← isolationKLDiv_def μ g₀ g ℓ m]
    dsimp [δ]; linarith
  · push Not at hfin_m
    let u (s : Fin T) (x : 𝒳) : ℝ :=
      Real.log (g ℓ s x / allRegimeDensity g₀ g m s x)
    have hu_meas (s : Fin T) : Measurable (u s) :=
      ((hg ℓ s).measurable.div (hm_pos s).measurable).log
    have hneg_le (s : Fin T) (x : 𝒳) :
        max (-u s x) 0 ≤ allRegimeDensity g₀ g m s x / g ℓ s x := by
      have hinv : 0 < allRegimeDensity g₀ g m s x / g ℓ s x :=
        div_pos ((hm_pos s).pos x) ((hg ℓ s).pos x)
      have hlog : -u s x ≤ allRegimeDensity g₀ g m s x / g ℓ s x := by
        have h1 : -u s x = Real.log (allRegimeDensity g₀ g m s x / g ℓ s x) := by
          dsimp [u]; rw [← Real.log_inv, inv_div]
        linarith [Real.log_le_sub_one_of_pos hinv]
      exact max_le hlog hinv.le
    have hrat_int (s : Fin T) : Integrable (fun x ↦ allRegimeDensity g₀ g m s x / g ℓ s x)
        (densityMeasure μ (g ℓ s)) := by
      rw [integrable_densityMeasure_iff (hg ℓ s).isDensity]
      exact (hm_pos s).isDensity.integrable.congr
        (Eventually.of_forall fun x ↦ (mul_div_cancel₀ _ ((hg ℓ s).pos x).ne').symm)
    have hrat_mean (s : Fin T) :
        ∫ x, (allRegimeDensity g₀ g m s x / g ℓ s x) ∂densityMeasure μ (g ℓ s) = 1 := by
      rw [integral_densityMeasure (hg ℓ s).isDensity,
        show (fun x ↦ g ℓ s x • (allRegimeDensity g₀ g m s x / g ℓ s x)) =
          allRegimeDensity g₀ g m s from funext fun x ↦ mul_div_cancel₀ _ ((hg ℓ s).pos x).ne',
        (hm_pos s).isDensity.integral_eq_one]
    have hneg_int (s : Fin T) : Integrable (fun x ↦ max (-u s x) 0) (densityMeasure μ (g ℓ s)) :=
      (hrat_int s).mono' ((hu_meas s).neg.max measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _)]; exact hneg_le s x)
    have hneg_mean_le (s : Fin T) :
        ∫ x, max (-u s x) 0 ∂densityMeasure μ (g ℓ s) ≤ 1 :=
      (integral_mono (hneg_int s) (hrat_int s) (hneg_le s)).trans_eq (hrat_mean s)
    have hnot_all : ¬ ∀ s : Fin T, Integrable (u s) (densityMeasure μ (g ℓ s)) :=
      fun hall ↦ ((periodicKLDiv_ne_top_iff_integrable (hg ℓ) hm_pos).mpr hall)
        (isolationKLDiv_def μ g₀ g ℓ m ▸ hfin_m)
    push Not at hnot_all; obtain ⟨s₀, hs₀⟩ := hnot_all
    have hpos_top : ∫⁻ x, ENNReal.ofReal (max (u s₀ x) 0) ∂densityMeasure μ (g ℓ s₀) = ⊤ := by
      by_contra hlt_top
      have hpos_int : Integrable (fun x ↦ max (u s₀ x) 0) (densityMeasure μ (g ℓ s₀)) :=
        ⟨((hu_meas s₀).max measurable_const).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ le_max_right _ _)).mpr
            (Ne.lt_top hlt_top)⟩
      have hu_eq : u s₀ = fun x ↦ max (u s₀ x) 0 - max (-u s₀ x) 0 := funext fun x ↦ by
        rcases le_total 0 (u s₀ x) with h | h
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
      exact hs₀ (hu_eq ▸ hpos_int.sub (hneg_int s₀))
    have hiSup_eq : (⨆ K : ℕ, ∫⁻ x, ENNReal.ofReal (min (max (u s₀ x) 0) (K : ℝ))
        ∂densityMeasure μ (g ℓ s₀)) = ⊤ := by
      rw [← lintegral_iSup (fun K ↦ (((hu_meas s₀).max measurable_const).min
        measurable_const).ennreal_ofReal) (fun K₁ K₂ hK x ↦ ENNReal.ofReal_le_ofReal
          (min_le_min_left _ (Nat.cast_le.mpr hK)))]
      refine (lintegral_congr fun x ↦ ?_).trans hpos_top
      refine le_antisymm (iSup_le fun K ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      obtain ⟨K, hK⟩ := exists_nat_gt (max (u s₀ x) 0)
      exact le_iSup_of_le K (by rw [min_eq_left hK.le])
    let target : ℝ := (T : ℝ) * (max c 0 + 1) + (T : ℝ)
    have htar_lt : ENNReal.ofReal target <
        ⨆ K : ℕ, ∫⁻ x, ENNReal.ofReal (min (max (u s₀ x) 0) (K : ℝ))
          ∂densityMeasure μ (g ℓ s₀) := by rw [hiSup_eq]; exact ENNReal.ofReal_lt_top
    obtain ⟨K, hK⟩ := lt_iSup_iff.mp htar_lt
    let v (s : Fin T) (x : 𝒳) : ℝ := min (u s x) (K : ℝ)
    have hv_eq (s : Fin T) (x : 𝒳) : v s x = min (max (u s x) 0) (K : ℝ) - max (-u s x) 0 := by
      dsimp [v]
      rcases le_or_gt 0 (u s x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        rw [min_eq_left (h.le.trans hK0), max_eq_right h.le, min_eq_left hK0,
          max_eq_left (neg_nonneg.mpr h.le), zero_sub, neg_neg]
    have hcap_int (s : Fin T) :
        Integrable (fun x ↦ min (max (u s x) 0) (K : ℝ)) (densityMeasure μ (g ℓ s)) := by
      let _ := (hg ℓ s).isDensity.isProbabilityMeasure_densityMeasure
      exact ⟨(((hu_meas s).max measurable_const).min measurable_const).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := (K : ℝ)) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg K))]
          exact min_le_right _ _)⟩
    have hv_int (s : Fin T) : Integrable (v s) (densityMeasure μ (g ℓ s)) :=
      ((hcap_int s).sub (hneg_int s)).congr (Eventually.of_forall fun x ↦ (hv_eq s x).symm)
    have hs₀_gt : target < ∫ x, min (max (u s₀ x) 0) (K : ℝ) ∂densityMeasure μ (g ℓ s₀) := by
      have hof := ofReal_integral_eq_lintegral_ofReal (hcap_int s₀)
        (Eventually.of_forall fun _ ↦ le_min (le_max_right _ _) (Nat.cast_nonneg K))
      have hpos_int : 0 < ∫ x, min (max (u s₀ x) 0) (K : ℝ) ∂densityMeasure μ (g ℓ s₀) := by
        by_contra hle; push Not at hle
        rw [ENNReal.ofReal_of_nonpos hle] at hof
        exact absurd (hK.trans_eq hof.symm) (not_lt_of_ge zero_le)
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_int).mp (hK.trans_eq hof.symm)
    have hmean_gt : c < (∑ s : Fin T, ∫ x, v s x ∂densityMeasure μ (g ℓ s)) / (T : ℝ) := by
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
      have hsum_ge : target - (T : ℝ) < ∑ s : Fin T, ∫ x, v s x ∂densityMeasure μ (g ℓ s) := by
        have hterm (s : Fin T) : ∫ x, v s x ∂densityMeasure μ (g ℓ s) =
            (∫ x, min (max (u s x) 0) (K : ℝ) ∂densityMeasure μ (g ℓ s)) -
              ∫ x, max (-u s x) 0 ∂densityMeasure μ (g ℓ s) := by
          simp_rw [hv_eq s]; exact integral_sub (hcap_int s) (hneg_int s)
        simp_rw [hterm, Finset.sum_sub_distrib]
        have h1 : target < ∑ s : Fin T,
            ∫ x, min (max (u s x) 0) (K : ℝ) ∂densityMeasure μ (g ℓ s) :=
          hs₀_gt.trans_le (Finset.single_le_sum
            (f := fun s : Fin T ↦ ∫ x, min (max (u s x) 0) (K : ℝ) ∂densityMeasure μ (g ℓ s))
            (fun s _ ↦ integral_nonneg fun x ↦ le_min (le_max_right (u s x) 0) (Nat.cast_nonneg K))
            (Finset.mem_univ s₀))
        have h2 : ∑ s : Fin T, ∫ x, max (-u s x) 0 ∂densityMeasure μ (g ℓ s) ≤ (T : ℝ) :=
          (Finset.sum_le_sum fun s _ ↦ hneg_mean_le s).trans_eq (by simp)
        linarith
      have hdiv : (target - (T : ℝ)) / (T : ℝ) = max c 0 + 1 := by
        dsimp [target]; field_simp; ring
      have := (div_lt_div_iff_of_pos_right hT_pos).mpr hsum_ge
      linarith [le_max_left c 0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iSup_prob_sum_slot_div_le (fun i ↦ (hg₀ i).isDensity)
        (fun i ↦ (hg ℓ i).isDensity) (fun s ↦ (hu_meas s).min measurable_const) hv_int hmean_gt)
      (fun _ ↦ zero_le) fun n ↦ iSup_mono fun ν ↦ iSup_mono fun _ ↦ iSup_mono fun k ↦
        iSup_mono fun _ ↦ measure_mono fun ω hω ↦ ?_
    change (∑ i ∈ Finset.Ico k (k + n), u (slotIdx T i) (ω i)) / (n : ℝ) ≤ c at hω
    exact (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ min_le_left _ _) (Nat.cast_nonneg n)).trans hω

/-- Conditional essential-supremum form of `tendsto_iSup_prob_sum_llr_div_le_minIsolationKLDiv`
for any real rate `c` with `ENNReal.ofReal c < minIsolationKLDiv μ g₀ g`. -/
theorem tendsto_iSup_essSup_condProb_sum_llr_div_le_minIsolationKLDiv [NeZero M]
    {μ : Measure 𝒳} [SigmaFinite μ] {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ}
    (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg : ∀ r i, IsPosDensity μ (g r i)) (ℓ : Fin M)
    {m : Fin (M + 1)} (hm : m ≠ ℓ.succ) {c : ℝ} (hc : ENNReal.ofReal c < minIsolationKLDiv μ g₀ g) :
    Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν) (k : ℕ) (_ : ν ≤ k),
      essSup (fun ω ↦ ENNReal.ofReal ((changePointLaw μ g₀ (g ℓ) ν)[Set.indicator
        {ω' | (∑ i ∈ Finset.Ico k (k + n),
          Real.log (g ℓ (slotIdx T i) (ω' i) /
            allRegimeDensity g₀ g m (slotIdx T i) (ω' i))) / (n : ℝ) ≤ c}
        (1 : (ℕ → 𝒳) → ℝ) | obsFiltration 𝒳 (k - 1)] ω)) (changePointLaw μ g₀ (g ℓ) ν))
      atTop (nhds 0) := by
  have hm_pos := isPosDensity_allRegimeDensity hg₀ hg m
  refine (tendsto_iSup_prob_sum_llr_div_le_minIsolationKLDiv hg₀ hg ℓ hm hc).congr fun n ↦
    iSup_congr fun ν ↦ iSup_congr fun _ ↦ iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
  let B : Set (ℕ → 𝒳) := {y | (∑ j ∈ Finset.range n,
    Real.log (g ℓ (slotIdx T (k + j)) (y j) /
      allRegimeDensity g₀ g m (slotIdx T (k + j)) (y j))) / (n : ℝ) ≤ c}
  have hB : MeasurableSet B := measurableSet_le
    ((Finset.measurable_sum _ fun j _ ↦ (((hg ℓ _).measurable.comp (measurable_pi_apply j)).div
      ((hm_pos _).measurable.comp (measurable_pi_apply j))).log).div measurable_const)
    measurable_const
  have hpre : {ω' : ℕ → 𝒳 | (∑ i ∈ Finset.Ico k (k + n),
      Real.log (g ℓ (slotIdx T i) (ω' i) /
        allRegimeDensity g₀ g m (slotIdx T i) (ω' i))) / (n : ℝ) ≤ c} =
      (fun ω' j ↦ ω' (k + j)) ⁻¹' B := by
    ext ω'; simp [B, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
  rw [hpre, essSup_condProb_postSeq_eq (fun i ↦ (hg₀ i).isDensity)
    (fun i ↦ (hg ℓ i).isDensity) ν k hB]

end IsolationIPIDDeviationBounds

end Papers.arxiv_2303_02826
