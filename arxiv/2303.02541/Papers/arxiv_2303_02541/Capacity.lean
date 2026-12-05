module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihao Sheng, Yongsheng Song, "Continuous
   Ergodic Capacities", arXiv:2303.02541v1, https://arxiv.org/abs/2303.02541v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SublinearExpectation.Capacity
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Papers.arxiv_2303_02541.BanachLimit

import PaperLib.Probability.SublinearExpectation.TailBound
import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.SetAlgebra

/-!
# Continuous, Invariant, and Ergodic Capacities (`arXiv:2303.02541`, Section 2)

This module formalizes Section 2 of Yihao Sheng and Yongsheng Song, *Continuous Ergodic Capacities*
(`arXiv:2303.02541`): credal core `credalCore`, invariant and ergodic probability subsets
`invariantSubset` ($\Theta_0$) and `ergodicSubset` ($\Theta_*$), continuity from above
(`IsContinuousCapacity`), disjoint non-accumulation (Remark 2.2), $T$-invariance
(`IsTInvariantCapacity`), $T$-ergodicity (`IsTErgodicCapacity`), and the Banach–Mazur /
Carathéodory construction showing that every measure in a continuous $T$-invariant credal core
agrees on the invariant $\sigma$-algebra with a $T$-invariant measure in the core
(`exists_invariant_eq_on_invariants`).

## Main declarations

* `Papers.«arxiv-2303.02541».credalCore`: full credal core of probability measures dominated by
  `upperProb Pset`.
* `Papers.«arxiv-2303.02541».invariantSubset`: $T$-invariant probabilities $\Theta_0$ inside `Θ`.
* `Papers.«arxiv-2303.02541».ergodicSubset`: $T$-ergodic probabilities $\Theta_*$ inside `Θ`.
* `Papers.«arxiv-2303.02541».IsContinuousCapacity`: continuity from above of `upperProb Pset`.
* `Papers.«arxiv-2303.02541».IsContinuousCapacity.not_forall_ge_of_pairwise_disjoint`: disjoint
  sequences cannot have uniformly positive continuous upper probability
  (`\label{continuity of capacity}`).
* `Papers.«arxiv-2303.02541».IsTInvariantCapacity`: $T$-invariance `V A = V (T ⁻¹' A)` for
  measurable `A`.
* `Papers.«arxiv-2303.02541».exists_invariant_eq_on_invariants`: for a continuous $T$-invariant
  upper probability, every `P ∈ Θ` coincides on `MeasurableSpace.invariants T` with some `P' ∈ Θ₀`
  (`\label{Lambda-inva}`).
* `Papers.«arxiv-2303.02541».IsTErgodicCapacity`: $T$-ergodicity of a continuous upper probability.

## Source correspondence

* `main.tex` (Section 2):
  - Section 2 setup ($\mathbb{V}$, $\Theta$, $\mathbb{E}$): `credalCore`, `invariantSubset`,
    `ergodicSubset`, `upperProb_credalCore`, `credalCore_nonempty`.
  - Section 2 continuity definition: `IsContinuousCapacity`, `isContinuousCapacity_iff`.
  - `\label{continuity of capacity}`: `IsContinuousCapacity.not_forall_ge_of_pairwise_disjoint`,
    `IsContinuousCapacity.tendsto_zero_of_pairwise_disjoint`.
  - Section 2 $T$-invariance definition: `IsTInvariantCapacity`, `isTInvariantCapacity_iff`.
  - `\label{Lambda-inva}`: `measureOfBanachLimit`, `measureOfBanachLimit_apply`,
    `measureOfBanachLimit_mem_credalCore`, `exists_invariant_eq_on_invariants`.
  - Section 2 $T$-ergodicity definition: `IsTErgodicCapacity`, `isTErgodicCapacity_iff`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SequenceSpace Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_02541

section CoreAndSubsets

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **credal core** dominated by the upper probability `upperProb Pset`: all probability
measures `P` on `Ω` satisfying `P.real A ≤ upperProb Pset A` for every measurable event `A`. -/
def credalCore (Pset : Set (Measure Ω)) : Set (Measure Ω) :=
  {P : Measure Ω |
    IsProbabilityMeasure P ∧ ∀ A : Set Ω, MeasurableSet A → P.real A ≤ upperProb Pset A}

/-- Definitional unfolding of `credalCore`. -/
theorem credalCore_def (Pset : Set (Measure Ω)) :
    credalCore Pset =
      {P : Measure Ω |
        IsProbabilityMeasure P ∧ ∀ A : Set Ω, MeasurableSet A → P.real A ≤ upperProb Pset A} :=
  rfl

/-- Membership characterization for `credalCore`. -/
@[simp, grind =]
theorem mem_credalCore_iff {Pset : Set (Measure Ω)} {P : Measure Ω} :
    P ∈ credalCore Pset ↔
      IsProbabilityMeasure P ∧ ∀ A : Set Ω, MeasurableSet A → P.real A ≤ upperProb Pset A :=
  Iff.rfl

/-- Every measure in `credalCore Pset` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_credalCore {Pset : Set (Measure Ω)} {P : Measure Ω}
    (hP : P ∈ credalCore Pset) : IsProbabilityMeasure P :=
  hP.1

/-- If `Pset` consists of probability measures, then `Pset ⊆ credalCore Pset`. -/
theorem subset_credalCore {Pset : Set (Measure Ω)}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) :
    Pset ⊆ credalCore Pset := fun P hP ↦
  ⟨hprob P hP, fun A _ ↦ le_upperProb_of_mem hprob hP A⟩

/-- Convexity of probability measures under nonnegative `ℝ≥0` scalar combinations summing to
`1`. -/
theorem isProbabilityMeasure_smul_add_smul {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure (a • P + b • Q) := by
  refine ⟨?_⟩
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  change (a : ℝ≥0∞) * 1 + (b : ℝ≥0∞) * 1 = 1
  rw [mul_one, mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]

/-- `credalCore Pset` is `Convex ℝ≥0` for any family of measures `Pset`. -/
theorem convex_credalCore {Pset : Set (Measure Ω)} :
    Convex ℝ≥0 (credalCore Pset) := by
  rintro P hP Q hQ a b _ _ hab
  have := hP.1
  have := hQ.1
  refine ⟨isProbabilityMeasure_smul_add_smul hab, fun A hA ↦ ?_⟩
  have hreal : (a • P + b • Q).real A = (a : ℝ) * P.real A + (b : ℝ) * Q.real A := by
    rw [measureReal_def, add_apply, smul_apply, smul_apply]
    change ((a : ℝ≥0∞) * P A + (b : ℝ≥0∞) * Q A).toReal = (a : ℝ) * P.real A + (b : ℝ) * Q.real A
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top P A))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top Q A)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      measureReal_def, measureReal_def]
  rw [hreal]
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  calc (a : ℝ) * P.real A + (b : ℝ) * Q.real A
      ≤ (a : ℝ) * upperProb Pset A + (b : ℝ) * upperProb Pset A :=
        add_le_add (mul_le_mul_of_nonneg_left (hP.2 A hA) a.coe_nonneg)
          (mul_le_mul_of_nonneg_left (hQ.2 A hA) b.coe_nonneg)
    _ = ((a : ℝ) + (b : ℝ)) * upperProb Pset A := by ring
    _ = upperProb Pset A := by rw [hab_real, one_mul]

/-- The credal core of a nonempty family of probability measures generates the exact same upper
probability on every measurable set `A`. -/
theorem upperProb_credalCore {Pset : Set (Measure Ω)} (hne : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {A : Set Ω} (hA : MeasurableSet A) :
    upperProb (credalCore Pset) A = upperProb Pset A := by
  apply le_antisymm
  · rw [upperProb_apply]
    refine csSup_le ((hne.mono (subset_credalCore hprob)).image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    exact hP.2 A hA
  · refine upperProb_mono_credal hne (fun P hP ↦ ?_) (subset_credalCore hprob) A
    exact (mem_credalCore_iff.mp hP).1

/-- Replacing `Pset` by `credalCore Pset` preserves nonemptiness. -/
theorem credalCore_nonempty {Pset : Set (Measure Ω)} (hne : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) :
    (credalCore Pset).Nonempty :=
  hne.mono (subset_credalCore hprob)

/-- The subset `Θ₀` of `T`-invariant probability measures in a family `Θ`. -/
def invariantSubset (T : Ω → Ω) (Θ : Set (Measure Ω)) : Set (Measure Ω) :=
  {P ∈ Θ | MeasurePreserving T P P}

/-- Definitional unfolding of `invariantSubset`. -/
theorem invariantSubset_def (T : Ω → Ω) (Θ : Set (Measure Ω)) :
    invariantSubset T Θ = {P ∈ Θ | MeasurePreserving T P P} := rfl

/-- Membership characterization for `invariantSubset`. -/
@[simp, grind =]
theorem mem_invariantSubset_iff {T : Ω → Ω} {Θ : Set (Measure Ω)} {P : Measure Ω} :
    P ∈ invariantSubset T Θ ↔ P ∈ Θ ∧ MeasurePreserving T P P :=
  Iff.rfl

/-- The subset `Θ_*` of `T`-ergodic probability measures in a family `Θ`. -/
def ergodicSubset (T : Ω → Ω) (Θ : Set (Measure Ω)) : Set (Measure Ω) :=
  {P ∈ Θ | Ergodic T P}

/-- Definitional unfolding of `ergodicSubset`. -/
theorem ergodicSubset_def (T : Ω → Ω) (Θ : Set (Measure Ω)) :
    ergodicSubset T Θ = {P ∈ Θ | Ergodic T P} := rfl

/-- Membership characterization for `ergodicSubset`. -/
@[simp, grind =]
theorem mem_ergodicSubset_iff {T : Ω → Ω} {Θ : Set (Measure Ω)} {P : Measure Ω} :
    P ∈ ergodicSubset T Θ ↔ P ∈ Θ ∧ Ergodic T P :=
  Iff.rfl

/-- Every `T`-ergodic measure in `Θ` is `T`-invariant (`Θ_* ⊆ Θ₀`). -/
theorem ergodicSubset_subset_invariantSubset (T : Ω → Ω) (Θ : Set (Measure Ω)) :
    ergodicSubset T Θ ⊆ invariantSubset T Θ := fun _ hP ↦
  ⟨hP.1, hP.2.toMeasurePreserving⟩

/-- Convexity of `invariantSubset T Θ` whenever `Θ` is `ℝ≥0`-convex. -/
theorem convex_invariantSubset {T : Ω → Ω} {Θ : Set (Measure Ω)} (hconv : Convex ℝ≥0 Θ) :
    Convex ℝ≥0 (invariantSubset T Θ) := by
  rintro P ⟨hP, hPT⟩ Q ⟨hQ, hQT⟩ a b ha hb hab
  refine ⟨hconv hP hQ ha hb hab, ⟨hPT.measurable, ?_⟩⟩
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hPT.measurable hA]
  simp only [add_apply, smul_apply]
  rw [← Measure.map_apply hPT.measurable hA, hPT.map_eq,
    ← Measure.map_apply hQT.measurable hA, hQT.map_eq]

/-- Membership in `invariantSubset T Θ` of finite convex combinations in `Θ₀`. -/
theorem sum_mem_invariantSubset {T : Ω → Ω} {Θ : Set (Measure Ω)} (hconv : Convex ℝ≥0 Θ)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0) (z : ι → Measure Ω)
    (hw : ∑ i ∈ s, w i = 1) (hz : ∀ i ∈ s, z i ∈ invariantSubset T Θ) :
    (∑ i ∈ s, w i • z i) ∈ invariantSubset T Θ := by
  classical
  have hmem : ∀ (t : Finset ι) (wt : ι → ℝ≥0),
      ∑ i ∈ t, wt i = 1 → (∀ i ∈ t, z i ∈ invariantSubset T Θ) →
        (∑ i ∈ t, wt i • z i) ∈ invariantSubset T Θ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro wt hwt _
      simp at hwt
    | @insert i t hi ih =>
      intro wt hwt hzt
      rw [Finset.sum_insert hi] at hwt ⊢
      by_cases hsum : ∑ j ∈ t, wt j = 0
      · have hwj : ∀ j ∈ t, wt j = 0 := Finset.sum_eq_zero_iff.mp hsum
        have hwi : wt i = 1 := by simpa [hsum] using hwt
        have htsum : ∑ j ∈ t, wt j • z j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [hwj j hj]
        rw [htsum, add_zero, hwi, one_smul]
        exact hzt i (Finset.mem_insert_self i t)
      · set S : ℝ≥0 := ∑ j ∈ t, wt j
        let wt' : ι → ℝ≥0 := fun j ↦ wt j / S
        have hwt' : ∑ j ∈ t, wt' j = 1 := by
          simp only [wt', div_eq_mul_inv, ← Finset.sum_mul]
          exact mul_inv_cancel₀ hsum
        have ht_mem : (∑ j ∈ t, wt' j • z j) ∈ invariantSubset T Θ :=
          ih wt' hwt' (fun j hj ↦ hzt j (Finset.mem_insert_of_mem hj))
        have hsmul : S • (∑ j ∈ t, wt' j • z j) = ∑ j ∈ t, wt j • z j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, show S * wt' j = wt j from mul_div_cancel₀ _ hsum]
        rw [← hsmul]
        exact convex_invariantSubset hconv (hzt i (Finset.mem_insert_self i t)) ht_mem
          (zero_le (a := wt i)) (zero_le (a := S)) hwt
  exact hmem s w hw hz

end CoreAndSubsets

end Papers.arxiv_2303_02541

@[expose] public section

namespace Papers.arxiv_2303_02541

section ContinuityInvarianceErgodicity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Continuity from above** for an upper probability `upperProb Pset`: for every decreasing
sequence of measurable events `Aₙ ↓ ∅`, `upperProb Pset (A n) → 0`. -/
def IsContinuousCapacity (Pset : Set (Measure Ω)) : Prop :=
  ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Antitone A → (⋂ n, A n = ∅) →
    Tendsto (fun n : ℕ ↦ upperProb Pset (A n)) atTop (𝓝 0)

/-- Characterization of `IsContinuousCapacity`. -/
@[simp, grind =]
theorem isContinuousCapacity_iff {Pset : Set (Measure Ω)} :
    IsContinuousCapacity Pset ↔
      ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Antitone A → (⋂ n, A n = ∅) →
        Tendsto (fun n : ℕ ↦ upperProb Pset (A n)) atTop (𝓝 0) :=
  Iff.rfl

/-- For a continuous upper probability `upperProb Pset`, no sequence of pairwise disjoint
measurable sets `Aₙ` can have `upperProb Pset (A n) ≥ ε` for all `n` with `ε > 0`. -/
theorem IsContinuousCapacity.not_forall_ge_of_pairwise_disjoint {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (hcont : IsContinuousCapacity Pset) {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Function.onFun Disjoint A)) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ n : ℕ, ε ≤ upperProb Pset (A n) := by
  intro hge
  let B : ℕ → Set Ω := fun n ↦ ⋃ k ≥ n, A k
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hA k
  have hB_anti : Antitone B := fun m n hmn x hx ↦ by
    simp only [B, mem_iUnion] at hx ⊢
    obtain ⟨k, hk, hxk⟩ := hx
    exact ⟨k, hmn.trans hk, hxk⟩
  have hB_empty : (⋂ n, B n) = ∅ := by
    ext x
    simp only [mem_iInter, B, mem_iUnion, mem_empty_iff_false, iff_false, not_forall, not_exists]
    by_contra hmem
    push Not at hmem
    obtain ⟨k₀, -, hxk₀⟩ := hmem 0
    obtain ⟨k₁, hk₁, hxk₁⟩ := hmem (k₀ + 1)
    have hne : k₀ ≠ k₁ := by omega
    exact (hdisj hne).le_bot ⟨hxk₀, hxk₁⟩
  have hlim : Tendsto (fun n : ℕ ↦ upperProb Pset (B n)) atTop (𝓝 0) :=
    hcont B hB_meas hB_anti hB_empty
  have hB_ge : ∀ n : ℕ, ε ≤ upperProb Pset (B n) := fun n ↦
    (hge n).trans (upperProb_mono_set hne hprob (subset_iUnion₂_of_subset n (le_refl n) Subset.rfl))
  linarith [ge_of_tendsto hlim (eventually_atTop.mpr ⟨0, fun n _ ↦ hB_ge n⟩)]

/-- For a continuous upper probability, any sequence of pairwise disjoint measurable sets `Aₙ`
satisfies `upperProb Pset (A n) → 0`. -/
theorem IsContinuousCapacity.tendsto_zero_of_pairwise_disjoint {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (hcont : IsContinuousCapacity Pset) {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    Tendsto (fun n : ℕ ↦ upperProb Pset (A n)) atTop (𝓝 0) := by
  let B : ℕ → Set Ω := fun n ↦ ⋃ k ≥ n, A k
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hA k
  have hB_anti : Antitone B := fun m n hmn x hx ↦ by
    simp only [B, mem_iUnion] at hx ⊢
    obtain ⟨k, hk, hxk⟩ := hx
    exact ⟨k, hmn.trans hk, hxk⟩
  have hB_empty : (⋂ n, B n) = ∅ := by
    ext x
    simp only [mem_iInter, B, mem_iUnion, mem_empty_iff_false, iff_false, not_forall, not_exists]
    by_contra hmem
    push Not at hmem
    obtain ⟨k₀, -, hxk₀⟩ := hmem 0
    obtain ⟨k₁, hk₁, hxk₁⟩ := hmem (k₀ + 1)
    have hne : k₀ ≠ k₁ := by omega
    exact (hdisj hne).le_bot ⟨hxk₀, hxk₁⟩
  have hlim : Tendsto (fun n : ℕ ↦ upperProb Pset (B n)) atTop (𝓝 0) :=
    hcont B hB_meas hB_anti hB_empty
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ upperProb_nonneg hne hprob (A n))
    (fun n ↦ upperProb_mono_set hne hprob (subset_iUnion₂_of_subset n (le_refl n) Subset.rfl))

/-- **T-invariance** of an upper probability `upperProb Pset`: `V(A) = V(T⁻¹ A)` for all
measurable events `A`, together with measurability of `T`. -/
def IsTInvariantCapacity (T : Ω → Ω) (Pset : Set (Measure Ω)) : Prop :=
  Measurable T ∧ ∀ A : Set Ω, MeasurableSet A → upperProb Pset A = upperProb Pset (T ⁻¹' A)

/-- Characterization of `IsTInvariantCapacity`. -/
@[simp, grind =]
theorem isTInvariantCapacity_iff {T : Ω → Ω} {Pset : Set (Measure Ω)} :
    IsTInvariantCapacity T Pset ↔
      Measurable T ∧ ∀ A : Set Ω, MeasurableSet A → upperProb Pset A = upperProb Pset (T ⁻¹' A) :=
  Iff.rfl

/-- **T-ergodicity** of an upper probability `upperProb Pset`: every `T`-invariant measurable
event `A ∈ I_T` has `upperProb Pset A = 0` or `upperProb Pset A = 1`. -/
def IsTErgodicCapacity (T : Ω → Ω) (Pset : Set (Measure Ω)) : Prop :=
  ∀ A : Set Ω, MeasurableSet[MeasurableSpace.invariants T] A →
    upperProb Pset A = 0 ∨ upperProb Pset A = 1

/-- Characterization of `IsTErgodicCapacity`. -/
@[simp, grind =]
theorem isTErgodicCapacity_iff {T : Ω → Ω} {Pset : Set (Measure Ω)} :
    IsTErgodicCapacity T Pset ↔
      ∀ A : Set Ω, MeasurableSet[MeasurableSpace.invariants T] A →
        upperProb Pset A = 0 ∨ upperProb Pset A = 1 :=
  Iff.rfl

end ContinuityInvarianceErgodicity

end Papers.arxiv_2303_02541

public section

namespace Papers.arxiv_2303_02541

section BanachLimitMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isSetAlgebra_measurableSet :
    IsSetAlgebra {A : Set Ω | MeasurableSet A} where
  empty_mem := MeasurableSet.empty
  compl_mem _ hA := hA.compl
  union_mem _ _ hA hB := hA.union hB

private noncomputable def evalSeqToLp (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
    lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨f, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    change ‖f n‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 n)]
    exact hf1 n⟩⟩

private lemma evalSeqToLp_apply (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1)
    (n : ℕ) : evalSeqToLp f hf0 hf1 n = f n := rfl

private noncomputable def probSeqToLp (Q : ℕ → Measure Ω)
    (hQ_prob : ∀ n, IsProbabilityMeasure (Q n)) (A : Set Ω) :
    lp (fun _ : ℕ ↦ ℝ) ∞ :=
  evalSeqToLp (fun n ↦ (Q n).real A) (fun _ ↦ measureReal_nonneg) fun n ↦ by
    have := hQ_prob n
    exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ

private lemma probSeqToLp_apply (Q : ℕ → Measure Ω) (hQ_prob : ∀ n, IsProbabilityMeasure (Q n))
    (A : Set Ω) (n : ℕ) :
    probSeqToLp Q hQ_prob A n = (Q n).real A := rfl

private noncomputable def banachLimitAddContent
    {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : BanachLimit Λ) (Q : ℕ → Measure Ω) (hQ_prob : ∀ n, IsProbabilityMeasure (Q n)) :
    AddContent ℝ≥0∞ {A : Set Ω | MeasurableSet A} :=
  isSetAlgebra_measurableSet.isSetRing.addContent_of_union
    (fun A ↦ ENNReal.ofReal (Λ (probSeqToLp Q hQ_prob A)))
    (by
      have h0 : probSeqToLp Q hQ_prob ∅ = 0 := by ext n; simp [probSeqToLp_apply]
      simp [h0, map_zero])
    (fun {A B} _ hB hd ↦ by
      have hadd : probSeqToLp Q hQ_prob (A ∪ B) =
          probSeqToLp Q hQ_prob A + probSeqToLp Q hQ_prob B := by
        ext n
        have := hQ_prob n
        simp only [probSeqToLp_apply, lp.coeFn_add, Pi.add_apply]
        exact measureReal_union hd hB
      have hnnA : 0 ≤ Λ (probSeqToLp Q hQ_prob A) :=
        hΛ.map_nonneg (lp.nonneg_iff.mpr fun _ ↦ measureReal_nonneg)
      have hnnB : 0 ≤ Λ (probSeqToLp Q hQ_prob B) :=
        hΛ.map_nonneg (lp.nonneg_iff.mpr fun _ ↦ measureReal_nonneg)
      rw [hadd, map_add]
      exact ENNReal.ofReal_add hnnA hnnB)

private lemma banachLimitAddContent_apply {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : BanachLimit Λ) (Q : ℕ → Measure Ω) (hQ_prob : ∀ n, IsProbabilityMeasure (Q n))
    (A : Set Ω) :
    banachLimitAddContent hΛ Q hQ_prob A = ENNReal.ofReal (Λ (probSeqToLp Q hQ_prob A)) :=
  rfl

private lemma banachLimitAddContent_isSigmaSubadditive
    {Pset : Set (Measure Ω)} (hcont : IsContinuousCapacity Pset)
    {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (hΛ : BanachLimit Λ)
    (Q : ℕ → Measure Ω) (hQ_prob : ∀ n, IsProbabilityMeasure (Q n))
    (hQ_dom : ∀ (n : ℕ) (A : Set Ω), MeasurableSet A → (Q n).real A ≤ upperProb Pset A) :
    (banachLimitAddContent hΛ Q hQ_prob).IsSigmaSubadditive := by
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetAlgebra_measurableSet.isSetRing ?_
  intro f hf hUf hdisj
  refine addContent_iUnion_eq_sum_of_tendsto_zero isSetAlgebra_measurableSet.isSetRing
    (banachLimitAddContent hΛ Q hQ_prob) (fun _ _ ↦ ENNReal.ofReal_ne_top) ?_ hf hUf hdisj
  intro s hs hanti hinter
  have hV : Tendsto (fun k ↦ upperProb Pset (s k)) atTop (𝓝 0) :=
    hcont s hs hanti hinter
  have hm_le : ∀ k : ℕ, Λ (probSeqToLp Q hQ_prob (s k)) ≤ upperProb Pset (s k) := fun k ↦ by
    refine hΛ.apply_le_of_eventually_le (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
    exact hQ_dom n (s k) (hs k)
  have hnn : ∀ k : ℕ, 0 ≤ Λ (probSeqToLp Q hQ_prob (s k)) := fun k ↦
    hΛ.map_nonneg (lp.nonneg_iff.mpr fun _ ↦ measureReal_nonneg)
  have hreal : Tendsto (fun k ↦ Λ (probSeqToLp Q hQ_prob (s k))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV hnn hm_le
  have hcomp :
      Tendsto (fun k ↦ ENNReal.ofReal (Λ (probSeqToLp Q hQ_prob (s k))))
        atTop (𝓝 (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  simpa [banachLimitAddContent_apply, ENNReal.ofReal_zero] using hcomp

/-- Given a sequence of probability measures `Pₙ` uniformly dominated by a continuous upper
probability `upperProb Pset` (`Pₙ.real A ≤ upperProb Pset A` for measurable `A`) and a
Banach–Mazur limit `Λ`, the set function `A ↦ Λ((Pₙ(A)))` extends uniquely to a countably additive
probability measure in `credalCore Pset`. -/
@[no_expose] noncomputable def measureOfBanachLimit
    {Pset : Set (Measure Ω)}
    (hcont : IsContinuousCapacity Pset) {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : BanachLimit Λ) (Q : ℕ → Measure Ω) (hQ_prob : ∀ n, IsProbabilityMeasure (Q n))
    (hQ_dom : ∀ (n : ℕ) (A : Set Ω), MeasurableSet A → (Q n).real A ≤ upperProb Pset A) :
    Measure Ω :=
  (banachLimitAddContent hΛ Q hQ_prob).measure
    isSetAlgebra_measurableSet.isSetRing.isSetSemiring
    MeasurableSpace.generateFrom_measurableSet.symm.le
    (banachLimitAddContent_isSigmaSubadditive hcont hΛ Q hQ_prob hQ_dom)

private lemma measureOfBanachLimit_measure_eq
    {Pset : Set (Measure Ω)}
    (hcont : IsContinuousCapacity Pset) {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : BanachLimit Λ) (Q : ℕ → Measure Ω) (hQ_prob : ∀ n, IsProbabilityMeasure (Q n))
    (hQ_dom : ∀ (n : ℕ) (A : Set Ω), MeasurableSet A → (Q n).real A ≤ upperProb Pset A)
    {A : Set Ω} (hA : MeasurableSet A) :
    measureOfBanachLimit hcont hΛ Q hQ_prob hQ_dom A =
      ENNReal.ofReal (Λ (probSeqToLp Q hQ_prob A)) :=
  AddContent.measure_eq _ _ MeasurableSpace.generateFrom_measurableSet.symm _ hA

/-- Evaluation formula for `measureOfBanachLimit` on every measurable set `A`. -/
theorem measureOfBanachLimit_apply
    {Pset : Set (Measure Ω)}
    (hcont : IsContinuousCapacity Pset) {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : BanachLimit Λ) (Q : ℕ → Measure Ω) (hQ_prob : ∀ n, IsProbabilityMeasure (Q n))
    (hQ_dom : ∀ (n : ℕ) (A : Set Ω), MeasurableSet A → (Q n).real A ≤ upperProb Pset A)
    {A : Set Ω} (hA : MeasurableSet A) :
    (measureOfBanachLimit hcont hΛ Q hQ_prob hQ_dom).real A =
      Λ ⟨fun n ↦ (Q n).real A, memℓp_infty ⟨1, by
        rintro _ ⟨n, rfl⟩
        have := hQ_prob n
        change ‖(Q n).real A‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ⟩⟩ := by
  have hnn : 0 ≤ Λ (probSeqToLp Q hQ_prob A) :=
    hΛ.map_nonneg (lp.nonneg_iff.mpr fun _ ↦ measureReal_nonneg)
  have heq := measureOfBanachLimit_measure_eq hcont hΛ Q hQ_prob hQ_dom hA
  rw [measureReal_def, heq, ENNReal.toReal_ofReal hnn]
  rfl

/-- `measureOfBanachLimit` is a probability measure belonging to `credalCore Pset`. -/
theorem measureOfBanachLimit_mem_credalCore
    {Pset : Set (Measure Ω)}
    (hcont : IsContinuousCapacity Pset) {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : BanachLimit Λ) (Q : ℕ → Measure Ω) (hQ_prob : ∀ n, IsProbabilityMeasure (Q n))
    (hQ_dom : ∀ (n : ℕ) (A : Set Ω), MeasurableSet A → (Q n).real A ≤ upperProb Pset A) :
    measureOfBanachLimit hcont hΛ Q hQ_prob hQ_dom ∈ credalCore Pset := by
  let μ := measureOfBanachLimit hcont hΛ Q hQ_prob hQ_dom
  have h1 : (⟨fun n ↦ (Q n).real univ, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      have := hQ_prob n
      change ‖(Q n).real univ‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ univ)).trans_eq probReal_univ⟩⟩ :
      lp (fun _ : ℕ ↦ ℝ) ∞) = 1 := by
    ext n
    have := hQ_prob n
    simp [probReal_univ]
  have huniv_real : μ.real univ = 1 := by
    rw [measureOfBanachLimit_apply hcont hΛ Q hQ_prob hQ_dom MeasurableSet.univ,
      h1, hΛ.map_one]
  have huniv : μ univ = 1 := by
    have htop := measureOfBanachLimit_measure_eq hcont hΛ Q hQ_prob hQ_dom
      MeasurableSet.univ
    have hlt : μ univ ≠ ⊤ := by
      rw [htop]
      exact ENNReal.ofReal_ne_top
    have hof := ofReal_measureReal hlt
    rw [huniv_real, ENNReal.ofReal_one] at hof
    exact hof.symm
  refine ⟨⟨huniv⟩, fun A hA ↦ ?_⟩
  rw [measureOfBanachLimit_apply hcont hΛ Q hQ_prob hQ_dom hA]
  exact hΛ.apply_le_of_eventually_le (eventually_atTop.mpr ⟨0, fun n _ ↦ hQ_dom n A hA⟩)

private noncomputable def cesaroMeasureSeq (T : Ω → Ω) (P : Measure Ω)
    (n : ℕ) : Measure Ω :=
  match n with
  | 0 => P
  | k + 1 => ((k + 1 : ℕ) : ℝ≥0)⁻¹ • ∑ j ∈ Finset.range (k + 1), P.map (T^[j])

private lemma isProbabilityMeasure_cesaroMeasureSeq {T : Ω → Ω} (hT : Measurable T)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (cesaroMeasureSeq T P n) := by
  cases n with
  | zero => exact ‹IsProbabilityMeasure P›
  | succ k =>
    refine ⟨?_⟩
    change (((k + 1 : ℕ) : ℝ≥0)⁻¹ • ∑ j ∈ Finset.range (k + 1), P.map (T^[j])) univ = 1
    rw [smul_apply]
    have hsum : (∑ j ∈ Finset.range (k + 1), P.map (T^[j])) univ =
        ∑ j ∈ Finset.range (k + 1), (P.map (T^[j])) univ := by simp
    have hj : ∀ j ∈ Finset.range (k + 1), (P.map (T^[j])) univ = 1 := fun j _ ↦ by
      rw [Measure.map_apply (hT.iterate j) MeasurableSet.univ, preimage_univ, measure_univ]
    rw [hsum, Finset.sum_congr rfl hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    change (((((k + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) * ((k + 1 : ℕ) : ℝ≥0∞) = 1
    rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
      ENNReal.coe_natCast, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
        (ENNReal.natCast_ne_top _)]

private lemma cesaroMeasureSeq_real_apply {T : Ω → Ω} (hT : Measurable T)
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) {A : Set Ω} (hA : MeasurableSet A) :
    (cesaroMeasureSeq T P (k + 1)).real A =
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), P.real (T^[j] ⁻¹' A) := by
  change ((((k + 1 : ℕ) : ℝ≥0)⁻¹ • ∑ j ∈ Finset.range (k + 1), P.map (T^[j])).real A) = _
  rw [measureReal_def, smul_apply]
  have hsum : (∑ j ∈ Finset.range (k + 1), P.map (T^[j])) A =
      ∑ j ∈ Finset.range (k + 1), (P.map (T^[j])) A := by simp
  have hj_ne_top : ∀ j ∈ Finset.range (k + 1), (P.map (T^[j])) A ≠ ⊤ := fun j _ ↦
    measure_ne_top _ A
  rw [hsum]
  change (((((k + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
      ∑ j ∈ Finset.range (k + 1), (P.map (T^[j])) A).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
    ENNReal.toReal_sum hj_ne_top]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.map_apply (hT.iterate j) hA, measureReal_def]

omit [MeasurableSpace Ω] in
private lemma preimage_iterate_eq {T : Ω → Ω} {A : Set Ω} (hA : T ⁻¹' A = A) (j : ℕ) :
    T^[j] ⁻¹' A = A := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : T^[j + 1] = T^[j] ∘ T := Function.iterate_succ T j
    rw [hstep, preimage_comp, ih, hA]

/-- For a continuous $T$-invariant upper probability `upperProb Pset` and any probability measure
`P ∈ credalCore Pset`, there exists a $T$-invariant probability measure
`P' ∈ invariantSubset T (credalCore Pset)` agreeing with `P` on the invariant `σ`-algebra
`MeasurableSpace.invariants T`. -/
theorem exists_invariant_eq_on_invariants {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hcont : IsContinuousCapacity Pset) (hinv : IsTInvariantCapacity T Pset)
    {P : Measure Ω} (hP : P ∈ credalCore Pset) :
    ∃ P' ∈ invariantSubset T (credalCore Pset),
      ∀ A : Set Ω, MeasurableSet[MeasurableSpace.invariants T] A → P' A = P A := by
  have := hP.1
  have hT := hinv.1
  obtain ⟨Λ, hΛ⟩ := exists_banachLimit
  have hiter_dom : ∀ (j : ℕ) (A : Set Ω), MeasurableSet A →
      P.real (T^[j] ⁻¹' A) ≤ upperProb Pset A := fun j A hA ↦ by
    have hV_eq :
        ∀ B : Set Ω, MeasurableSet B → upperProb Pset (T^[j] ⁻¹' B) = upperProb Pset B := by
      induction j with
      | zero => intro B _; simp
      | succ j ih =>
        intro B hB
        have hstep : T^[j + 1] = T^[j] ∘ T := Function.iterate_succ T j
        rw [hstep, Set.preimage_comp, ← hinv.2 (T^[j] ⁻¹' B) (hB.preimage (hT.iterate j)), ih B hB]
    exact (hP.2 (T^[j] ⁻¹' A) (hA.preimage (hT.iterate j))).trans_eq (hV_eq A hA)
  let Q : ℕ → Measure Ω := cesaroMeasureSeq T P
  have hQ_prob : ∀ n, IsProbabilityMeasure (Q n) := isProbabilityMeasure_cesaroMeasureSeq hT P
  have hQ_dom : ∀ (n : ℕ) (A : Set Ω), MeasurableSet A → (Q n).real A ≤ upperProb Pset A := by
    intro n A hA
    cases n with
    | zero => exact hP.2 A hA
    | succ k =>
      rw [cesaroMeasureSeq_real_apply hT P k hA]
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      calc ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), P.real (T^[j] ⁻¹' A)
          ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ _j ∈ Finset.range (k + 1), upperProb Pset A := by
            gcongr with j _
            exact hiter_dom j A hA
        _ = upperProb Pset A := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hk_pos.ne']
  let P' := measureOfBanachLimit hcont hΛ Q hQ_prob hQ_dom
  have hP'_mem : P' ∈ credalCore Pset :=
    measureOfBanachLimit_mem_credalCore hcont hΛ Q hQ_prob hQ_dom
  have := hP'_mem.1
  have hP'_real_inv : ∀ A : Set Ω, MeasurableSet A → P'.real (T ⁻¹' A) = P'.real A := by
    intro A hA
    rw [measureOfBanachLimit_apply hcont hΛ Q hQ_prob hQ_dom (hA.preimage hT),
      measureOfBanachLimit_apply hcont hΛ Q hQ_prob hQ_dom hA]
    symm
    refine banachLimit_eq_of_tendsto_abs_sub_zero hΛ ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ n) with ⟨k, rfl⟩
    simp only [Q, cesaroMeasureSeq_real_apply hT P k hA,
      cesaroMeasureSeq_real_apply hT P k (hA.preimage hT), Real.dist_eq, sub_zero, abs_abs]
    have hsum_pre : ∑ j ∈ Finset.range (k + 1), P.real (T^[j] ⁻¹' (T ⁻¹' A)) =
        ∑ j ∈ Finset.range (k + 1), P.real (T^[j + 1] ⁻¹' A) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hstep : T^[j + 1] = T ∘ T^[j] := Function.iterate_succ' T j
      rw [hstep, preimage_comp]
    have htele : ∑ j ∈ Finset.range (k + 1), P.real (T^[j] ⁻¹' A) -
        ∑ j ∈ Finset.range (k + 1), P.real (T^[j + 1] ⁻¹' A) =
        P.real A - P.real (T^[k + 1] ⁻¹' A) := by
      have h1 := Finset.sum_range_sub (fun j ↦ P.real (T^[j] ⁻¹' A)) (k + 1)
      have h0 : P.real (T^[0] ⁻¹' A) = P.real A := rfl
      rw [Finset.sum_sub_distrib] at h1
      linarith
    have hdiff_eq : ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), P.real (T^[j] ⁻¹' A) -
        ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), P.real (T^[j] ⁻¹' (T ⁻¹' A)) =
        ((k + 1 : ℕ) : ℝ)⁻¹ * (P.real A - P.real (T^[k + 1] ⁻¹' A)) := by
      rw [hsum_pre, ← mul_sub, htele]
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (k + 1)))]
    have hbd : |P.real A - P.real (T^[k + 1] ⁻¹' A)| ≤ 2 := by
      have h1 : P.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
      have h2 : P.real (T^[k + 1] ⁻¹' A) ≤ 1 :=
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := P) (s := A)],
        by linarith [measureReal_nonneg (μ := P) (s := T^[k + 1] ⁻¹' A)]⟩
    have hk_gt : (2 / ε : ℝ) < (k + 1 : ℕ) := by
      have : (N : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : N ≤ k + 1)
      exact hN.trans_le this
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    calc ((k + 1 : ℕ) : ℝ)⁻¹ * |P.real A - P.real (T^[k + 1] ⁻¹' A)|
        ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * 2 := by gcongr
      _ = 2 / ((k + 1 : ℕ) : ℝ) := by rw [div_eq_inv_mul, mul_comm]
      _ < ε := (div_lt_iff₀ hk_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hk_gt)
  have hP'_mp : MeasurePreserving T P' P' := by
    refine ⟨hT, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hT hA]
    have heq := hP'_real_inv A hA
    rw [measureReal_def, measureReal_def] at heq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P' _) (measure_ne_top P' _)).mp heq
  refine ⟨P', ⟨hP'_mem, hP'_mp⟩, fun A hA ↦ ?_⟩
  obtain ⟨hA_meas, hA_inv⟩ := (MeasurableSpace.measurableSet_invariants (f := T)).mp hA
  have hconst_seq : probSeqToLp Q hQ_prob A =
      (P.real A) • (1 : lp (fun _ : ℕ ↦ ℝ) ∞) := by
    ext n
    simp only [probSeqToLp_apply, lp.coeFn_smul, lp.infty_coeFn_one, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one]
    cases n with
    | zero => rfl
    | succ k =>
      rw [cesaroMeasureSeq_real_apply hT P k hA_meas]
      have hj_eq : ∀ j ∈ Finset.range (k + 1), P.real (T^[j] ⁻¹' A) = P.real A := fun j _ ↦ by
        rw [preimage_iterate_eq hA_inv j]
      have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      rw [Finset.sum_congr rfl hj_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        inv_mul_cancel_left₀ hk_pos.ne']
  have hreal_eq : P'.real A = P.real A := by
    rw [measureOfBanachLimit_apply hcont hΛ Q hQ_prob hQ_dom hA_meas]
    change Λ (probSeqToLp Q hQ_prob A) = P.real A
    rw [hconst_seq, map_smul, smul_eq_mul, hΛ.map_one, mul_one]
  rw [measureReal_def, measureReal_def] at hreal_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P' _) (measure_ne_top P _)).mp hreal_eq

end BanachLimitMeasure

end Papers.arxiv_2303_02541
