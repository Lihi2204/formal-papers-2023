module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar and Aaditya Ramdas, "Reducing sequential change detection to sequential
estimation", arXiv:2309.09111 (v2), https://arxiv.org/abs/2309.09111. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Sequential.EDetector
public import Papers.arxiv_2309_09111.Defs

import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Probability.Independence.InfinitePi

/-!
# Connection to Lorden's Reduction from Change Detection to Sequential Testing

This module formalizes the duality between confidence sequences and one-sided sequential tests and
compares the repeated forward confidence sequence (repeated-FCS) detector against Lorden's
repeated sequential testing reduction:

- **Confidence-sequence sequential tests**: `csSequentialTest Θ₀ C ω` stops at the first time
  `n ≥ 1` where `Θ₀ ∩ C n ω = ∅`, specializing to `csSimpleTest θ₀ C` when `Θ₀ = {θ₀}`. Whenever
  `C` is a level-`(1 - α)` confidence sequence, `csSequentialTest Θ₀ C` has type-I error at most
  `α` under `P θ₀` for every `θ₀ ∈ Θ₀` (`measureReal_csSequentialTest_ne_top_le`).
- **Lorden's repeated-test stopping time**: `lordenShiftedTest Θ₀ C m ω` applies the sequential
  test to the `m`-shifted forward sequence `k ↦ C m (m + k) ω`, and
  `lordenStoppingTime Θ₀ C ω = ⨅ m : ℕ, (lordenShiftedTest Θ₀ C m ω + m)` stops as soon as any
  active shifted test rejects `Θ₀` (`lordenStoppingTime_le_iff`).
- **Exact equivalence for simple nulls**: for a singleton baseline `Θ₀ = {θ₀}`,
  `lordenStoppingTime {θ₀} C ω = repeatedFCSStoppingTime {θ₀} C ω` unconditionally (and coincides
  with `repeatedFCSDirectStoppingTime {θ₀} C ω` when the forward confidence sequences are nested).
- **Comparison for composite nulls and boundary-index counterexample**: for general composite
  `Θ₀`, `repeatedFCSStoppingTime Θ₀ C ω ≤ lordenStoppingTime Θ₀ C ω`, so Lorden's scheme inherits
  any average run length lower bound proved for repeated-FCS. A concrete witness on `Ω = ℕ → ℝ`,
  `Θ = ℝ` with `Θ₀ = Set.Icc 0 1`
  (`exists_repeatedFCSStoppingTime_lt_lordenStoppingTime_composite`) shows that the inequality can
  be strict (`2 < ⊤`) even for a nested conditional confidence sequence family. A second witness on
  `Ω = ℕ → ℝ`, `Θ = ℝ` (`exists_singleton_lorden_ne_nonPartitioned`) shows that omitting the
  `m = 0` baseline term `C^{(0)} = {θ₀}` breaks the simple-null equivalence.

## Main declarations

- `Papers.arxiv_2309_09111.csSequentialTest`, `Papers.arxiv_2309_09111.csSimpleTest`,
  `Papers.arxiv_2309_09111.csSequentialTest_le_iff`,
  `Papers.arxiv_2309_09111.csSequentialTest_ne_top_iff`,
  `Papers.arxiv_2309_09111.csSimpleTest_le_iff`,
  `Papers.arxiv_2309_09111.measureReal_csSequentialTest_ne_top_le`.
- `Papers.arxiv_2309_09111.lordenShiftedTest`, `Papers.arxiv_2309_09111.lordenStoppingTime`,
  `Papers.arxiv_2309_09111.lordenShiftedTest_add_le_iff`,
  `Papers.arxiv_2309_09111.lordenStoppingTime_le_iff`,
  `Papers.arxiv_2309_09111.one_le_lordenStoppingTime`,
  `Papers.arxiv_2309_09111.isStoppingTime_lordenStoppingTime`.
- `Papers.arxiv_2309_09111.lordenStoppingTime_singleton_eq_repeatedFCSStoppingTime`,
  `Papers.arxiv_2309_09111.lordenStoppingTime_singleton_eq_direct_of_nested`.
- `Papers.arxiv_2309_09111.repeatedFCSStoppingTime_le_lordenStoppingTime`,
  `Papers.arxiv_2309_09111.exists_repeatedFCSStoppingTime_lt_lordenStoppingTime_composite`,
  `Papers.arxiv_2309_09111.exists_singleton_lorden_ne_nonPartitioned`.

## Source correspondence

From `main.tex` (`arXiv:2309.09111v2`):

- `\label{sec:lorden}` and `\label{eq:lorden-1}`: `csSequentialTest`, `csSimpleTest`,
  `measureReal_csSequentialTest_ne_top_le`, `lordenShiftedTest`, `lordenStoppingTime`,
  `lordenShiftedTest_add_le_iff`, `lordenStoppingTime_le_iff`,
  `lordenStoppingTime_singleton_eq_repeatedFCSStoppingTime`,
  `repeatedFCSStoppingTime_le_lordenStoppingTime`,
  `exists_repeatedFCSStoppingTime_lt_lordenStoppingTime_composite`,
  `exists_singleton_lorden_ne_nonPartitioned`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2309_09111

/-! ### Private `WithTop ℕ` helpers -/

section WithTopHelpers

private lemma sInf_image_natCast_le_iff' {S : Set ℕ} {n : ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (n : WithTop ℕ) ↔ ∃ k ∈ S, k ≤ n := by
  constructor
  · intro h
    by_cases hne : S.Nonempty
    · have hmin_mem : sInf S ∈ S := Nat.sInf_mem hne
      have hle_sInf : ((sInf S : ℕ) : WithTop ℕ) ≤ sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) := by
        refine le_sInf ?_
        rintro _ ⟨k, hk, rfl⟩
        exact WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
      exact ⟨sInf S, hmin_mem, WithTop.coe_le_coe.mp (hle_sInf.trans h)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, sInf_empty] at h
      exact absurd h (not_le_of_gt (WithTop.coe_lt_top n))
  · rintro ⟨k, hk, hkn⟩
    exact (sInf_le (mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) hk)).trans
      (WithTop.coe_le_coe.mpr hkn)

private lemma sInf_image_natCast_eq_top_iff' {S : Set ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) = ⊤ ↔ ∀ k, k ∉ S := by
  constructor
  · intro h k hk
    have hle : sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (k : WithTop ℕ) :=
      sInf_image_natCast_le_iff'.mpr ⟨k, hk, le_rfl⟩
    rw [h] at hle
    exact not_le_of_gt (WithTop.coe_lt_top k) hle
  · intro h
    have hemp : S = ∅ := eq_empty_iff_forall_notMem.mpr h
    simp [hemp]

private lemma iInf_withTop_le_natCast_iff {ι : Type*} {f : ι → WithTop ℕ} {n : ℕ} :
    (⨅ m, f m) ≤ (n : WithTop ℕ) ↔ ∃ m, f m ≤ (n : WithTop ℕ) := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hsucc : ((n + 1 : ℕ) : WithTop ℕ) ≤ ⨅ m, f m := le_iInf fun m ↦ by
      cases hm : f m with
      | top => exact le_top
      | coe k =>
        have hlt : (n : WithTop ℕ) < (k : WithTop ℕ) := by simpa [hm] using hnot m
        exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hlt)
    have hcontra : n + 1 ≤ n := WithTop.coe_le_coe.mp (hsucc.trans h)
    omega
  · rintro ⟨m, hm⟩
    exact (iInf_le f m).trans hm

private lemma withTop_le_of_forall_natCast_le {x y : WithTop ℕ}
    (h : ∀ n : ℕ, y ≤ (n : WithTop ℕ) → x ≤ (n : WithTop ℕ)) : x ≤ y := by
  cases y with
  | top => exact le_top
  | coe k => exact h k le_rfl

private lemma withTop_eq_of_forall_natCast_le_iff {x y : WithTop ℕ}
    (h : ∀ n : ℕ, x ≤ (n : WithTop ℕ) ↔ y ≤ (n : WithTop ℕ)) : x = y :=
  le_antisymm
    (withTop_le_of_forall_natCast_le fun n hn ↦ (h n).mpr hn)
    (withTop_le_of_forall_natCast_le fun n hn ↦ (h n).mp hn)

end WithTopHelpers

/-! ### Sequential tests induced by confidence sequences -/

section SequentialTest

variable {Ω Θ : Type*}

/-- The one-sided sequential test (extended stopping time in `WithTop ℕ`) induced by a confidence
sequence `C` for a null parameter set `Θ₀`: stops at the first time `n ≥ 1` where `Θ₀ ∩ C n ω = ∅`,
and takes value `⊤` if `Θ₀ ∩ C n ω` remains nonempty for all `n ≥ 1`. -/
noncomputable def csSequentialTest (Θ₀ : Set Θ) (C : ℕ → Ω → Set Θ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ Θ₀ ∩ C n ω = ∅})

/-- Definitional formula for `csSequentialTest`. -/
lemma csSequentialTest_def (Θ₀ : Set Θ) (C : ℕ → Ω → Set Θ) (ω : Ω) :
    csSequentialTest Θ₀ C ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ Θ₀ ∩ C n ω = ∅}) :=
  rfl

/-- The sequential test induced by a confidence sequence `C` for a simple null `{θ₀}`. -/
noncomputable def csSimpleTest (θ₀ : Θ) (C : ℕ → Ω → Set Θ) : Ω → WithTop ℕ :=
  csSequentialTest {θ₀} C

/-- Definitional formula for `csSimpleTest`. -/
lemma csSimpleTest_def (θ₀ : Θ) (C : ℕ → Ω → Set Θ) :
    csSimpleTest θ₀ C = csSequentialTest {θ₀} C :=
  rfl

/-- Pointwise evaluation of `csSimpleTest`. -/
@[simp, grind =]
lemma csSimpleTest_apply (θ₀ : Θ) (C : ℕ → Ω → Set Θ) (ω : Ω) :
    csSimpleTest θ₀ C ω = csSequentialTest {θ₀} C ω :=
  rfl

/-- `csSequentialTest` is always at least `1`. -/
theorem one_le_csSequentialTest (Θ₀ : Set Θ) (C : ℕ → Ω → Set Θ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ csSequentialTest Θ₀ C ω := by
  rw [csSequentialTest_def]
  refine le_sInf ?_
  rintro _ ⟨k, hk, rfl⟩
  exact WithTop.coe_le_coe.mpr hk.1

/-- Level-set characterization of `csSequentialTest`. -/
theorem csSequentialTest_le_iff {Θ₀ : Set Θ} {C : ℕ → Ω → Set Θ} {n : ℕ} {ω : Ω} :
    csSequentialTest Θ₀ C ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ Θ₀ ∩ C k ω = ∅ := by
  rw [csSequentialTest_def, sInf_image_natCast_le_iff']
  exact ⟨fun ⟨k, ⟨hk1, hk⟩, hkn⟩ ↦ ⟨k, hk1, hkn, hk⟩,
    fun ⟨k, hk1, hkn, hk⟩ ↦ ⟨k, ⟨hk1, hk⟩, hkn⟩⟩

/-- Non-rejection characterization of `csSequentialTest`. -/
theorem csSequentialTest_eq_top_iff {Θ₀ : Set Θ} {C : ℕ → Ω → Set Θ} {ω : Ω} :
    csSequentialTest Θ₀ C ω = ⊤ ↔ ∀ n, 1 ≤ n → (Θ₀ ∩ C n ω).Nonempty := by
  rw [csSequentialTest_def, sInf_image_natCast_eq_top_iff']
  simp [nonempty_iff_ne_empty]

/-- Rejection (finite-stopping) characterization of `csSequentialTest`. -/
theorem csSequentialTest_ne_top_iff {Θ₀ : Set Θ} {C : ℕ → Ω → Set Θ} {ω : Ω} :
    csSequentialTest Θ₀ C ω ≠ ⊤ ↔ ∃ n, 1 ≤ n ∧ Θ₀ ∩ C n ω = ∅ := by
  rw [ne_eq, csSequentialTest_eq_top_iff]
  push Not
  rfl

/-- Level-set characterization of `csSimpleTest` in terms of miscoverage `θ₀ ∉ C k ω`. -/
theorem csSimpleTest_le_iff {θ₀ : Θ} {C : ℕ → Ω → Set Θ} {n : ℕ} {ω : Ω} :
    csSimpleTest θ₀ C ω ≤ (n : WithTop ℕ) ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ θ₀ ∉ C k ω := by
  rw [csSimpleTest_apply, csSequentialTest_le_iff]
  simp [singleton_inter_eq_empty]

/-- Rejection characterization of `csSimpleTest` in terms of miscoverage `θ₀ ∉ C n ω`. -/
theorem csSimpleTest_ne_top_iff {θ₀ : Θ} {C : ℕ → Ω → Set Θ} {ω : Ω} :
    csSimpleTest θ₀ C ω ≠ ⊤ ↔ ∃ n, 1 ≤ n ∧ θ₀ ∉ C n ω := by
  rw [csSimpleTest_apply, csSequentialTest_ne_top_iff]
  simp [singleton_inter_eq_empty]

/-- `csSequentialTest Θ₀ C` is an `ℱ`-stopping time whenever `{ω | Θ₀ ∩ C n ω = ∅}` is
`ℱ n`-measurable for every `n ≥ 1`. -/
theorem isStoppingTime_csSequentialTest {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {Θ₀ : Set Θ} {C : ℕ → Ω → Set Θ}
    (hmeas : ∀ n, 1 ≤ n → MeasurableSet[ℱ n] {ω | Θ₀ ∩ C n ω = ∅}) :
    IsStoppingTime ℱ (csSequentialTest Θ₀ C) := by
  intro n
  have heq : {ω | csSequentialTest Θ₀ C ω ≤ WithTop.some n} =
      ⋃ k ∈ Set.Icc 1 n, {ω | Θ₀ ∩ C k ω = ∅} := by
    ext ω
    change csSequentialTest Θ₀ C ω ≤ (n : WithTop ℕ) ↔ _
    rw [csSequentialTest_le_iff]
    simp only [mem_iUnion, mem_Icc, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨k, hk1, hkn, hk⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hk⟩,
      fun ⟨k, ⟨hk1, hkn⟩, hk⟩ ↦ ⟨k, hk1, hkn, hk⟩⟩
  rw [heq]
  exact MeasurableSet.biUnion (to_countable _) fun k hk ↦ ℱ.mono hk.2 _ (hmeas k hk.1)

/-- For any confidence sequence `C`, the simple-null test `csSimpleTest θ₀ C` is automatically an
`ℱ`-stopping time. -/
theorem isStoppingTime_csSimpleTest {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Θ → Measure Ω} {C : ℕ → Ω → Set Θ} {α : ℝ} (hC : IsConfidenceSequence ℱ P C α)
    (θ₀ : Θ) : IsStoppingTime ℱ (csSimpleTest θ₀ C) := by
  rw [csSimpleTest_def]
  refine isStoppingTime_csSequentialTest fun n _ ↦ ?_
  have heq : {ω | ({θ₀} : Set Θ) ∩ C n ω = ∅} = {ω | θ₀ ∉ C n ω} := by
    ext ω; simp [singleton_inter_eq_empty]
  exact heq ▸ hC.measurableSet_notMem θ₀ n

/-- **Level-`α` validity of the CS-induced sequential test**: if `C` is a level-`(1 - α)`
confidence sequence for `P`, then for every `θ₀ ∈ Θ₀` with finite measure `P θ₀`, the rejection
probability `(P θ₀).real {ω | csSequentialTest Θ₀ C ω ≠ ⊤}` is at most `α`. -/
theorem measureReal_csSequentialTest_ne_top_le {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {C : ℕ → Ω → Set Θ} {α : ℝ}
    (hC : IsConfidenceSequence ℱ P C α) {θ₀ : Θ} (hθ₀ : θ₀ ∈ Θ₀) [IsFiniteMeasure (P θ₀)] :
    (P θ₀).real {ω | csSequentialTest Θ₀ C ω ≠ ⊤} ≤ α := by
  have hsub : {ω | csSequentialTest Θ₀ C ω ≠ ⊤} ⊆ {ω | ∃ n : ℕ, θ₀ ∉ C n ω} := by
    intro ω hω
    obtain ⟨n, _, hn⟩ := csSequentialTest_ne_top_iff.mp hω
    refine ⟨n, fun hmem ↦ ?_⟩
    have hcontra : θ₀ ∈ (∅ : Set Θ) := hn ▸ ⟨hθ₀, hmem⟩
    exact hcontra
  exact (measureReal_mono hsub (measure_ne_top (P θ₀) _)).trans
    (hC.measureReal_exists_notMem_le θ₀)

/-- Specialization of `measureReal_csSequentialTest_ne_top_le` to a simple null `{θ₀}`. -/
theorem measureReal_csSimpleTest_ne_top_le {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Θ → Measure Ω} {C : ℕ → Ω → Set Θ} {α : ℝ}
    (hC : IsConfidenceSequence ℱ P C α) (θ₀ : Θ) [IsFiniteMeasure (P θ₀)] :
    (P θ₀).real {ω | csSimpleTest θ₀ C ω ≠ ⊤} ≤ α :=
  measureReal_csSequentialTest_ne_top_le hC (mem_singleton θ₀)

end SequentialTest

/-! ### Lorden's repeated sequential testing stopping time -/

section LordenStoppingTime

variable {Ω Θ : Type*}

/-- The `m`-th shifted sequential test in Lorden's reduction, applying the CS-induced test for `Θ₀`
to the forward confidence sequence `k ↦ C m (m + k) ω` initialized at start index `m`. -/
noncomputable def lordenShiftedTest (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (m : ℕ) (ω : Ω) :
    WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | 1 ≤ k ∧ Θ₀ ∩ C m (m + k) ω = ∅})

/-- Definitional formula for `lordenShiftedTest`. -/
lemma lordenShiftedTest_def (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (m : ℕ) (ω : Ω) :
    lordenShiftedTest Θ₀ C m ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | 1 ≤ k ∧ Θ₀ ∩ C m (m + k) ω = ∅}) :=
  rfl

/-- `lordenShiftedTest Θ₀ C m` is `csSequentialTest Θ₀` applied to the shifted sequence
`fun k ↦ C m (m + k)`. -/
theorem lordenShiftedTest_eq_csSequentialTest (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (m : ℕ)
    (ω : Ω) :
    lordenShiftedTest Θ₀ C m ω = csSequentialTest Θ₀ (fun k ↦ C m (m + k)) ω :=
  rfl

/-- `lordenShiftedTest` is always at least `1`. -/
theorem one_le_lordenShiftedTest (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (m : ℕ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ lordenShiftedTest Θ₀ C m ω :=
  one_le_csSequentialTest Θ₀ (fun k ↦ C m (m + k)) ω

/-- Level-set characterization of `lordenShiftedTest Θ₀ C m ω + m`: the shifted test initialized at
`m` triggers an alarm by time `n` iff `Θ₀ ∩ C m i ω = ∅` for some `i ∈ Set.Ioc m n`. -/
theorem lordenShiftedTest_add_le_iff {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} {m n : ℕ} {ω : Ω} :
    lordenShiftedTest Θ₀ C m ω + (m : WithTop ℕ) ≤ (n : WithTop ℕ) ↔
      ∃ i ∈ Set.Ioc m n, Θ₀ ∩ C m i ω = ∅ := by
  constructor
  · intro h
    cases htest : lordenShiftedTest Θ₀ C m ω with
    | top =>
      rw [htest, WithTop.top_add] at h
      exact absurd h (not_le_of_gt (WithTop.coe_lt_top n))
    | coe k₀ =>
      rw [htest] at h
      have hkm : k₀ + m ≤ n := by
        have hcoe : ((k₀ + m : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := by
          change (k₀ : WithTop ℕ) + (m : WithTop ℕ) ≤ (n : WithTop ℕ) at h
          rwa [Nat.cast_add]
        exact WithTop.coe_le_coe.mp hcoe
      have hle_k₀ : csSequentialTest Θ₀ (fun k ↦ C m (m + k)) ω ≤ (k₀ : WithTop ℕ) := by
        rw [← lordenShiftedTest_eq_csSequentialTest, htest]
        exact le_rfl
      obtain ⟨k, hk1, hkk₀, hdisj⟩ := csSequentialTest_le_iff.mp hle_k₀
      exact ⟨m + k, ⟨by omega, by omega⟩, hdisj⟩
  · rintro ⟨i, ⟨hmi, hin⟩, hdisj⟩
    have hle_sub : lordenShiftedTest Θ₀ C m ω ≤ ((i - m : ℕ) : WithTop ℕ) := by
      rw [lordenShiftedTest_eq_csSequentialTest, csSequentialTest_le_iff]
      refine ⟨i - m, by omega, le_rfl, ?_⟩
      rwa [Nat.add_sub_of_le (le_of_lt hmi)]
    have hadd : lordenShiftedTest Θ₀ C m ω + (m : WithTop ℕ) ≤
        ((i - m : ℕ) : WithTop ℕ) + (m : WithTop ℕ) :=
      add_le_add_left hle_sub (m : WithTop ℕ)
    have hsum : ((i - m : ℕ) : WithTop ℕ) + (m : WithTop ℕ) = (i : WithTop ℕ) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hmi)]
    rw [hsum] at hadd
    exact hadd.trans (WithTop.coe_le_coe.mpr hin)

/-- Lorden's change-point stopping time: the infimum over all start indices `m : ℕ` of the shifted
alarm time `lordenShiftedTest Θ₀ C m ω + m`. -/
noncomputable def lordenStoppingTime (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) : WithTop ℕ :=
  ⨅ m : ℕ, (lordenShiftedTest Θ₀ C m ω + (m : WithTop ℕ))

/-- Definitional formula for `lordenStoppingTime`. -/
lemma lordenStoppingTime_def (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    lordenStoppingTime Θ₀ C ω = ⨅ m : ℕ, (lordenShiftedTest Θ₀ C m ω + (m : WithTop ℕ)) :=
  rfl

/-- Level-set characterization of `lordenStoppingTime`: Lorden's scheme stops by time `n` iff some
active shifted test (`m < n`) rejects `Θ₀` at some time `i ∈ Set.Ioc m n`. -/
theorem lordenStoppingTime_le_iff {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} {n : ℕ} {ω : Ω} :
    lordenStoppingTime Θ₀ C ω ≤ (n : WithTop ℕ) ↔
      ∃ m < n, ∃ i ∈ Set.Ioc m n, Θ₀ ∩ C m i ω = ∅ := by
  rw [lordenStoppingTime_def, iInf_withTop_le_natCast_iff]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨i, hi, hdisj⟩ := lordenShiftedTest_add_le_iff.mp hm
    exact ⟨m, hi.1.trans_le hi.2, i, hi, hdisj⟩
  · rintro ⟨m, _, i, hi, hdisj⟩
    exact ⟨m, lordenShiftedTest_add_le_iff.mpr ⟨i, hi, hdisj⟩⟩

/-- `lordenStoppingTime` is always at least `1`. -/
theorem one_le_lordenStoppingTime (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ lordenStoppingTime Θ₀ C ω := by
  rw [lordenStoppingTime_def]
  exact le_iInf fun m ↦ (one_le_lordenShiftedTest Θ₀ C m ω).trans le_self_add

/-- Non-stopping characterization of `lordenStoppingTime`. -/
theorem lordenStoppingTime_eq_top_iff {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} {ω : Ω} :
    lordenStoppingTime Θ₀ C ω = ⊤ ↔ ∀ m i, m < i → (Θ₀ ∩ C m i ω).Nonempty := by
  constructor
  · intro h m i hmi
    rw [nonempty_iff_ne_empty]
    intro hemp
    have hle : lordenStoppingTime Θ₀ C ω ≤ (i : WithTop ℕ) :=
      lordenStoppingTime_le_iff.mpr ⟨m, hmi, i, ⟨hmi, le_rfl⟩, hemp⟩
    rw [h] at hle
    exact not_le_of_gt (WithTop.coe_lt_top i) hle
  · intro h
    refine top_unique (withTop_le_of_forall_natCast_le fun n hn ↦ ?_)
    obtain ⟨m, _, i, hi, hemp⟩ := lordenStoppingTime_le_iff.mp hn
    exact absurd hemp (nonempty_iff_ne_empty.mp (h m i hi.1))

/-- Monotonicity of `lordenStoppingTime` with respect to the baseline set `Θ₀`. -/
theorem lordenStoppingTime_mono_set {Θ₁ Θ₂ : Set Θ} (hΘ : Θ₁ ⊆ Θ₂)
    (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    lordenStoppingTime Θ₁ C ω ≤ lordenStoppingTime Θ₂ C ω := by
  refine withTop_le_of_forall_natCast_le fun n hn ↦ ?_
  obtain ⟨m, hmn, i, hi, hdisj⟩ := lordenStoppingTime_le_iff.mp hn
  refine lordenStoppingTime_le_iff.mpr ⟨m, hmn, i, hi, ?_⟩
  exact eq_empty_of_subset (inter_subset_inter_left (C m i ω) hΘ) hdisj

/-- `lordenStoppingTime Θ₀ C` is an `ℱ`-stopping time whenever each single-test rejection event
`{ω | Θ₀ ∩ C m i ω = ∅}` is `ℱ i`-measurable for `m < i`. -/
theorem isStoppingTime_lordenStoppingTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ}
    (hmeas : ∀ m i, m < i → MeasurableSet[ℱ i] {ω | Θ₀ ∩ C m i ω = ∅}) :
    IsStoppingTime ℱ (lordenStoppingTime Θ₀ C) := by
  intro n
  have heq : {ω | lordenStoppingTime Θ₀ C ω ≤ WithTop.some n} =
      ⋃ m < n, ⋃ i ∈ Set.Ioc m n, {ω | Θ₀ ∩ C m i ω = ∅} := by
    ext ω
    change lordenStoppingTime Θ₀ C ω ≤ (n : WithTop ℕ) ↔ _
    rw [lordenStoppingTime_le_iff]
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [heq]
  exact MeasurableSet.biUnion (to_countable _) fun m _ ↦
    MeasurableSet.biUnion (to_countable _) fun i hi ↦ ℱ.mono hi.2 _ (hmeas m i hi.1)

end LordenStoppingTime

/-! ### Simple-null equivalence and composite-null comparison -/

section Comparison

variable {Ω Θ : Type*}

/-- **Exact equivalence for a simple null**: when the pre-change parameter set is a singleton
`Θ₀ = {θ₀}`, Lorden's repeated sequential test stopping time coincides pathwise with the
repeated-FCS stopping time. -/
theorem lordenStoppingTime_singleton_eq_repeatedFCSStoppingTime (θ₀ : Θ)
    (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    lordenStoppingTime {θ₀} C ω = repeatedFCSStoppingTime {θ₀} C ω := by
  refine withTop_eq_of_forall_natCast_le_iff fun n ↦ ?_
  rw [lordenStoppingTime_le_iff, repeatedFCSStoppingTime_le_iff]
  constructor
  · rintro ⟨m, hmn, i, ⟨hmi, hin⟩, hdisj⟩
    refine ⟨by omega, eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ ?_⟩
    rw [mem_repeatedFCSRunningInter_iff] at hθ
    have hmem : θ ∈ ({θ₀} : Set Θ) ∩ C m i ω := ⟨hθ.1, hθ.2 m hmn i hmi hin⟩
    exact (hdisj ▸ hmem : θ ∈ (∅ : Set Θ))
  · rintro ⟨_, hemp⟩
    have hnot : θ₀ ∉ repeatedFCSRunningInter {θ₀} C n ω := hemp ▸ notMem_empty θ₀
    rw [mem_repeatedFCSRunningInter_iff] at hnot
    push Not at hnot
    obtain ⟨m, hmn, i, hmi, hin, hi_not⟩ := hnot (mem_singleton θ₀)
    exact ⟨m, hmn, i, ⟨hmi, hin⟩, singleton_inter_eq_empty.mpr hi_not⟩

/-- Under active-time nestedness of the forward confidence sequences, Lorden's simple-null stopping
time also coincides with the direct-intersection repeated-FCS stopping time. -/
theorem lordenStoppingTime_singleton_eq_direct_of_nested (θ₀ : Θ) {C : ℕ → ℕ → Ω → Set Θ} {ω : Ω}
    (hnested : ∀ m i j, m < i → i ≤ j → C m j ω ⊆ C m i ω) :
    lordenStoppingTime {θ₀} C ω = repeatedFCSDirectStoppingTime {θ₀} C ω :=
  (lordenStoppingTime_singleton_eq_repeatedFCSStoppingTime θ₀ C ω).trans
    (repeatedFCSStoppingTime_eq_direct_of_nested {θ₀} hnested)

/-- **Composite-null dominance**: for any baseline parameter set `Θ₀`, the repeated-FCS stopping
time is pathwise at most Lorden's stopping time. Consequently, any average run length lower bound
for repeated-FCS transfers directly to Lorden's composite-null scheme. -/
theorem repeatedFCSStoppingTime_le_lordenStoppingTime (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ)
    (ω : Ω) :
    repeatedFCSStoppingTime Θ₀ C ω ≤ lordenStoppingTime Θ₀ C ω := by
  refine withTop_le_of_forall_natCast_le fun n hn ↦ ?_
  obtain ⟨m, hmn, i, ⟨hmi, hin⟩, hdisj⟩ := lordenStoppingTime_le_iff.mp hn
  rw [repeatedFCSStoppingTime_le_iff]
  refine ⟨by omega, eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ ?_⟩
  rw [mem_repeatedFCSRunningInter_iff] at hθ
  have hmem : θ ∈ Θ₀ ∩ C m i ω := ⟨hθ.1, hθ.2 m hmn i hmi hin⟩
  exact (hdisj ▸ hmem : θ ∈ (∅ : Set Θ))

/-- **Strict separation for composite nulls**: on `Ω = ℕ → ℝ`, `Θ = ℝ` with composite baseline
`Θ₀ = Set.Icc (0 : ℝ) 1`, deterministic family `P_fam θ = Measure.dirac (fun _ ↦ θ)`, and
prefix filtration `ℱ`, there exist a nested confidence sequence family `C` (both unconditional
`IsConfidenceSequence` and conditional `IsConditionalConfidenceSequence` at level `1 - 2⁻¹`) and
a trajectory `ω` for which `repeatedFCSStoppingTime Θ₀ C ω = 2` while
`lordenStoppingTime Θ₀ C ω = ⊤`. -/
theorem exists_repeatedFCSStoppingTime_lt_lordenStoppingTime_composite :
    Nontrivial (ℕ → ℝ) ∧
      ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
        (P_fam : ℝ → Measure (ℕ → ℝ))
        (C : ℕ → ℕ → (ℕ → ℝ) → Set ℝ) (ω : ℕ → ℝ),
        (∀ θ, IsProbabilityMeasure (P_fam θ)) ∧
        (∀ θ k, (P_fam θ)[fun ω' ↦ ω' k | ℱ k] =ᵐ[P_fam θ] fun _ ↦ θ) ∧
        (∀ m, IsConfidenceSequence ℱ P_fam (C m) (2⁻¹ : ℝ)) ∧
        (∀ θ m, IsConditionalConfidenceSequence ℱ (P_fam θ) (C m) θ m (2⁻¹ : ℝ)) ∧
        (∀ m i j ω', m < i → i ≤ j → C m j ω' ⊆ C m i ω') ∧
        repeatedFCSStoppingTime (Set.Icc (0 : ℝ) 1) C ω = ((2 : ℕ) : WithTop ℕ) ∧
        lordenStoppingTime (Set.Icc (0 : ℝ) 1) C ω = ⊤ ∧
        repeatedFCSStoppingTime (Set.Icc (0 : ℝ) 1) C ω <
          lordenStoppingTime (Set.Icc (0 : ℝ) 1) C ω := by
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω' ↦ ω' k
  have hX_amb (k : ℕ) : Measurable (X k) := measurable_pi_apply k
  let ℱ := prefixFiltration X hX_amb
  let P_fam : ℝ → Measure (ℕ → ℝ) := fun θ ↦ Measure.dirac (fun _ ↦ θ)
  let C : ℕ → ℕ → (ℕ → ℝ) → Set ℝ := fun m n ω' ↦ if m < n then {ω' m} else Set.univ
  let ω : ℕ → ℝ := fun k ↦ if k = 0 then (0 : ℝ) else 1
  have hcond : ∀ θ k, (P_fam θ)[X k | ℱ k] =ᵐ[P_fam θ] fun _ ↦ θ := fun θ k ↦ by
    have hX_eq : X k =ᵐ[P_fam θ] fun _ ↦ θ := by
      change ∀ᵐ ω' ∂P_fam θ, X k ω' = θ
      rw [ae_iff]; simp [P_fam, X]
    refine (condExp_congr_ae hX_eq).trans ?_
    rw [condExp_const (ℱ.le k)]
  have hC_meas (m : ℕ) (θ : ℝ) (n : ℕ) : MeasurableSet[ℱ n] {ω' : ℕ → ℝ | θ ∈ C m n ω'} := by
    by_cases hmn : m < n
    · have heq : {ω' : ℕ → ℝ | θ ∈ C m n ω'} = (X m) ⁻¹' {θ} := by
        ext ω'; simp [C, X, hmn, eq_comm]
      rw [heq]
      exact (measurable_prefixFiltration_of_lt X hX_amb hmn) (measurableSet_singleton θ)
    · have huniv : {ω' : ℕ → ℝ | θ ∈ C m n ω'} = Set.univ := by
        ext ω'; simp [C, hmn]
      exact huniv ▸ @MeasurableSet.univ (ℕ → ℝ) (ℱ n)
  have hC_cs (m : ℕ) : IsConfidenceSequence ℱ P_fam (C m) (2⁻¹ : ℝ) := by
    refine ⟨hC_meas m, fun θ ↦ ?_⟩
    have hsub : {ω' : ℕ → ℝ | ∃ n : ℕ, θ ∉ C m n ω'} ⊆ ({fun _ ↦ θ} : Set (ℕ → ℝ))ᶜ := by
      intro ω' ⟨n, hn⟩ hEq
      have hconst : ω' = fun _ ↦ θ := Set.mem_singleton_iff.mp hEq
      by_cases hmn : m < n
      · simp [C, hmn, hconst] at hn
      · simp [C, hmn] at hn
    have h0 : (P_fam θ).real {ω' : ℕ → ℝ | ∃ n : ℕ, θ ∉ C m n ω'} = 0 := by
      have hm0 : (P_fam θ) {ω' : ℕ → ℝ | ∃ n : ℕ, θ ∉ C m n ω'} = 0 := by
        refine measure_mono_null hsub ?_
        simp [P_fam]
      simp [measureReal_def, hm0]
    rw [h0]; norm_num
  have hC_cond (θ : ℝ) (m : ℕ) :
      IsConditionalConfidenceSequence ℱ (P_fam θ) (C m) θ m (2⁻¹ : ℝ) := by
    refine ⟨hC_meas m θ, fun A _ ↦ ?_⟩
    have hsub : A ∩ {ω' : ℕ → ℝ | ∃ n : ℕ, m < n ∧ θ ∉ C m n ω'} ⊆
        ({fun _ ↦ θ} : Set (ℕ → ℝ))ᶜ := by
      rintro ω' ⟨_, n, hmn, hn⟩ hEq
      have hconst : ω' = fun _ ↦ θ := Set.mem_singleton_iff.mp hEq
      simp [C, hmn, hconst] at hn
    have h0 : (P_fam θ) (A ∩ {ω' : ℕ → ℝ | ∃ n : ℕ, m < n ∧ θ ∉ C m n ω'}) = 0 := by
      refine measure_mono_null hsub ?_
      simp [P_fam]
    rw [h0]; exact bot_le
  have hC_nested : ∀ m i j ω', m < i → i ≤ j → C m j ω' ⊆ C m i ω' := by
    intro m i j ω' hmi hij
    have hmj : m < j := hmi.trans_le hij
    simp [C, hmi, hmj]
  have hlorden : lordenStoppingTime (Set.Icc (0 : ℝ) 1) C ω = ⊤ := by
    rw [lordenStoppingTime_eq_top_iff]
    intro m i hmi
    refine ⟨ω m, ⟨?_, ?_⟩, ?_⟩
    · by_cases hm0 : m = 0 <;> simp [ω, hm0]
    · by_cases hm0 : m = 0 <;> simp [ω, hm0]
    · simp [C, hmi]
  have h1_lt : ((1 : ℕ) : WithTop ℕ) < repeatedFCSStoppingTime (Set.Icc (0 : ℝ) 1) C ω := by
    rw [lt_repeatedFCSStoppingTime_iff]
    intro _
    refine ⟨0, mem_repeatedFCSRunningInter_iff.mpr ⟨by norm_num, fun m hm1 i hmi _ ↦ ?_⟩⟩
    obtain rfl : m = 0 := by omega
    simp [C, ω, hmi]
  have h2_le : ((2 : ℕ) : WithTop ℕ) ≤ repeatedFCSStoppingTime (Set.Icc (0 : ℝ) 1) C ω := by
    cases hτ : repeatedFCSStoppingTime (Set.Icc (0 : ℝ) 1) C ω with
    | top => exact le_top
    | coe k =>
      rw [hτ] at h1_lt
      exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp h1_lt)
  have hle_2 : repeatedFCSStoppingTime (Set.Icc (0 : ℝ) 1) C ω ≤ ((2 : ℕ) : WithTop ℕ) := by
    rw [repeatedFCSStoppingTime_le_iff]
    refine ⟨by omega, eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ ?_⟩
    rw [mem_repeatedFCSRunningInter_iff] at hθ
    have h0 : θ ∈ C 0 1 ω := hθ.2 0 (by omega) 1 (by omega) (by omega)
    have h1 : θ ∈ C 1 2 ω := hθ.2 1 (by omega) 2 (by omega) (by omega)
    simp only [C, ω, show (0 : ℕ) < 1 by omega, show (1 : ℕ) < 2 by omega, ↓reduceIte,
      show ¬ ((1 : ℕ) = 0) by omega, mem_singleton_iff] at h0 h1
    linarith
  have hrfcs : repeatedFCSStoppingTime (Set.Icc (0 : ℝ) 1) C ω = ((2 : ℕ) : WithTop ℕ) :=
    le_antisymm hle_2 h2_le
  exact ⟨⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩⟩,
    ℱ, P_fam, C, ω, fun _ ↦ inferInstance, hcond, hC_cs, hC_cond, hC_nested,
    hrfcs, hlorden, by rw [hrfcs, hlorden]; exact WithTop.coe_lt_top 2⟩

/-- **Necessity of the baseline `m = 0` factor `{θ₀}`**: on `Ω = ℕ → ℝ`, `Θ = ℝ` with simple
null `θ₀ = 0`, Rademacher product law `P_fam 0 = ((1 / 2) δ_{-1} + (1 / 2) δ_1)^ℕ` (conditional
mean `0`), deterministic laws `P_fam θ = δ_θ` for `θ ≠ 0`, and nested forward confidence
sequences `C` satisfying both `IsConfidenceSequence ℱ P_fam (C m) 2⁻¹` and
`IsConditionalConfidenceSequence ℱ (P_fam 0) (C m) 0 m 2⁻¹`, along the trajectory `ω ≡ 1` we have
`∀ n ≥ 1, ∃ m < n, θ₀ ∉ C m n ω` (giving `lordenStoppingTime {θ₀} C ω = 1`), yet
`∀ n ≥ 1, (⋂ m < n, C m n ω).Nonempty` and `nonPartitionedFCSStoppingTime C ω = ⊤`. -/
theorem exists_singleton_lorden_ne_nonPartitioned :
    Nontrivial (ℕ → ℝ) ∧
      ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
        (P_fam : ℝ → Measure (ℕ → ℝ))
        (C : ℕ → ℕ → (ℕ → ℝ) → Set ℝ) (θ₀ : ℝ) (ω : ℕ → ℝ),
        (∀ θ, IsProbabilityMeasure (P_fam θ)) ∧
        (∀ θ k, (P_fam θ)[fun ω' ↦ ω' k | ℱ k] =ᵐ[P_fam θ] fun _ ↦ θ) ∧
        (∀ m, IsConfidenceSequence ℱ P_fam (C m) (2⁻¹ : ℝ)) ∧
        (∀ m, IsConditionalConfidenceSequence ℱ (P_fam θ₀) (C m) θ₀ m (2⁻¹ : ℝ)) ∧
        (∀ m i j ω', m < i → i ≤ j → C m j ω' ⊆ C m i ω') ∧
        (∀ n, 1 ≤ n → ∃ m < n, θ₀ ∉ C m n ω) ∧
        (∀ n, 1 ≤ n → (⋂ m < n, C m n ω).Nonempty) ∧
        lordenStoppingTime {θ₀} C ω = ((1 : ℕ) : WithTop ℕ) ∧
        nonPartitionedFCSStoppingTime C ω = ⊤ := by
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω' ↦ ω' k
  have hX_amb (k : ℕ) : Measurable (X k) := measurable_pi_apply k
  let ℱ := prefixFiltration X hX_amb
  let ν : Measure ℝ :=
    ENNReal.ofReal (1 / 2) • Measure.dirac (-1 : ℝ) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ)
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hν_mean : ∫ x, x ∂ν = 0 := by
    dsimp [ν]
    have h1 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 / 2) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    norm_num
  have hν_one : ν {1} = ENNReal.ofReal (2⁻¹ : ℝ) := by
    dsimp [ν]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h0 : Measure.dirac (-1 : ℝ) {1} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton 1)]
      simp [show (1 : ℝ) ≠ -1 by norm_num]
    have h1 : Measure.dirac (1 : ℝ) {1} = 1 := by simp
    rw [h0, h1, mul_zero, zero_add, mul_one]
    norm_num
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let P_fam : ℝ → Measure (ℕ → ℝ) := fun θ ↦
    if θ = 0 then P₀ else Measure.dirac (fun _ ↦ θ)
  let C : ℕ → ℕ → (ℕ → ℝ) → Set ℝ := fun m n ω' ↦
    if m < n then (if ω' m = 1 then {1} else Set.univ) else Set.univ
  let ω : ℕ → ℝ := fun _ ↦ 1
  have hP_prob (θ : ℝ) : IsProbabilityMeasure (P_fam θ) := by
    by_cases h0 : θ = 0
    · rw [show P_fam θ = P₀ from ite_eq_left h0]; infer_instance
    · rw [show P_fam θ = Measure.dirac (fun _ ↦ θ) from ite_eq_right h0]; infer_instance
  have hind₀ : iIndepFun X P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hlaw₀ (k : ℕ) : Measure.map (X k) P₀ = ν :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k
  have hcond (θ : ℝ) (k : ℕ) : (P_fam θ)[X k | ℱ k] =ᵐ[P_fam θ] fun _ ↦ θ := by
    by_cases h0 : θ = 0
    · subst h0
      rw [show P_fam 0 = P₀ from ite_eq_left rfl]
      have hX_meas (j : ℕ) : StronglyMeasurable[ℱ (j + 1)] (X j) :=
        (measurable_prefixFiltration_succ X hX_amb j).stronglyMeasurable
      have hce := condExp_comp_of_indep hX_meas (hind₀.indep_prefixFiltration hX_amb) id
        measurable_id k
      have hint : ∫ ω', X k ω' ∂P₀ = 0 := by
        rw [← hν_mean, ← hlaw₀ k, integral_map (hX_amb k).aemeasurable
          (measurable_id' : Measurable fun x : ℝ ↦ x).aestronglyMeasurable]
      filter_upwards [hce] with ω' hω'
      simpa [hint] using hω'
    · rw [show P_fam θ = Measure.dirac (fun _ ↦ θ) from ite_eq_right h0]
      have hX_eq : X k =ᵐ[Measure.dirac (fun _ ↦ θ)] fun _ ↦ θ := by
        change ∀ᵐ ω' ∂Measure.dirac (fun _ ↦ θ), X k ω' = θ
        rw [ae_iff]; simp [X]
      refine (condExp_congr_ae hX_eq).trans ?_
      rw [condExp_const (ℱ.le k)]
  have hC_meas (m : ℕ) (θ : ℝ) (n : ℕ) : MeasurableSet[ℱ n] {ω' : ℕ → ℝ | θ ∈ C m n ω'} := by
    by_cases hmn : m < n
    · by_cases h1 : θ = 1
      · have huniv : {ω' : ℕ → ℝ | θ ∈ C m n ω'} = Set.univ := by
          ext ω'
          simp only [mem_ofPred_eq, mem_univ, iff_true, C, ite_eq_left hmn, h1]
          split_ifs <;> simp
        exact huniv ▸ @MeasurableSet.univ (ℕ → ℝ) (ℱ n)
      · have heq : {ω' : ℕ → ℝ | θ ∈ C m n ω'} = (X m) ⁻¹' ({1} : Set ℝ)ᶜ := by
          ext ω'
          simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_singleton_iff, C,
            ite_eq_left hmn, X]
          by_cases hm : ω' m = 1
          · simp [hm, h1]
          · simp [hm]
        rw [heq]
        exact (measurable_prefixFiltration_of_lt X hX_amb hmn) (measurableSet_singleton 1).compl
    · have huniv : {ω' : ℕ → ℝ | θ ∈ C m n ω'} = Set.univ := by
        ext ω'; simp [C, hmn]
      exact huniv ▸ @MeasurableSet.univ (ℕ → ℝ) (ℱ n)
  have hmiss_zero (m : ℕ) :
      {ω' : ℕ → ℝ | ∃ n : ℕ, (0 : ℝ) ∉ C m n ω'} = (X m) ⁻¹' {1} := by
    ext ω'
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, C, X]
    constructor
    · rintro ⟨n, hn⟩
      by_cases hmn : m < n
      · rw [ite_eq_left hmn] at hn
        by_contra hne
        rw [ite_eq_right hne] at hn
        exact hn (mem_univ _)
      · rw [ite_eq_right hmn] at hn
        exact absurd (mem_univ _) hn
    · intro hm1
      refine ⟨m + 1, ?_⟩
      rw [ite_eq_left (Nat.lt_succ_self m), ite_eq_left hm1]
      norm_num
  have hC_cs (m : ℕ) : IsConfidenceSequence ℱ P_fam (C m) (2⁻¹ : ℝ) := by
    refine ⟨hC_meas m, fun θ ↦ ?_⟩
    by_cases h0 : θ = 0
    · subst h0
      rw [show P_fam 0 = P₀ from ite_eq_left rfl, hmiss_zero m, measureReal_def,
        ← Measure.map_apply (hX_amb m) (measurableSet_singleton 1), hlaw₀ m, hν_one,
        ENNReal.toReal_ofReal (by norm_num)]
    · rw [show P_fam θ = Measure.dirac (fun _ ↦ θ) from ite_eq_right h0]
      by_cases h1 : θ = 1
      · have hemp : {ω' : ℕ → ℝ | ∃ n : ℕ, θ ∉ C m n ω'} = ∅ := by
          ext ω'
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_not, C, h1]
          intro n; split_ifs <;> simp
        rw [hemp]; simp
      · have hsub : {ω' : ℕ → ℝ | ∃ n : ℕ, θ ∉ C m n ω'} ⊆ ({fun _ ↦ θ} : Set (ℕ → ℝ))ᶜ := by
          intro ω' ⟨n, hn⟩ hEq
          have hconst : ω' = fun _ ↦ θ := Set.mem_singleton_iff.mp hEq
          by_cases hmn : m < n
          · simp [C, hmn, hconst, h1] at hn
          · simp [C, hmn] at hn
        have hz : (Measure.dirac (fun _ ↦ θ)) {ω' : ℕ → ℝ | ∃ n : ℕ, θ ∉ C m n ω'} = 0 :=
          measure_mono_null hsub (by simp)
        simp [measureReal_def, hz]
  have hC_cond (m : ℕ) : IsConditionalConfidenceSequence ℱ (P_fam 0) (C m) 0 m (2⁻¹ : ℝ) := by
    refine ⟨hC_meas m 0, fun A hA ↦ ?_⟩
    rw [show P_fam 0 = P₀ from ite_eq_left rfl]
    have heq : {ω' : ℕ → ℝ | ∃ n : ℕ, m < n ∧ (0 : ℝ) ∉ C m n ω'} = (X m) ⁻¹' {1} := by
      ext ω'
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, C, X]
      constructor
      · rintro ⟨n, hmn, hn⟩
        rw [ite_eq_left hmn] at hn
        by_contra hne
        rw [ite_eq_right hne] at hn
        exact hn (mem_univ _)
      · intro hm1
        refine ⟨m + 1, Nat.lt_succ_self m, ?_⟩
        rw [ite_eq_left (Nat.lt_succ_self m), ite_eq_left hm1]
        norm_num
    rw [heq]
    have hB : MeasurableSet[MeasurableSpace.comap (X m) inferInstance] ((X m) ⁻¹' {1}) :=
      ⟨{1}, measurableSet_singleton 1, rfl⟩
    have hinter : P₀ (A ∩ (X m) ⁻¹' {1}) = P₀ A * P₀ ((X m) ⁻¹' {1}) := by
      simpa using hind₀.indep_prefixFiltration hX_amb m A ((X m) ⁻¹' {1}) hA hB
    rw [hinter, ← Measure.map_apply (hX_amb m) (measurableSet_singleton 1), hlaw₀ m, hν_one,
      mul_comm]
  have hC_nested : ∀ m i j ω', m < i → i ≤ j → C m j ω' ⊆ C m i ω' := by
    intro m i j ω' hmi hij
    have hmj : m < j := hmi.trans_le hij
    simp [C, hmi, hmj]
  refine ⟨⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩⟩,
    ℱ, P_fam, C, 0, ω, hP_prob, hcond, hC_cs, hC_cond, hC_nested, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨0, by omega, by simp [C, ω, show 0 < n by omega]⟩
  · intro n _
    refine ⟨1, mem_iInter₂.mpr fun m hm ↦ ?_⟩
    simp [C, ω, hm]
  · refine le_antisymm ?_ (one_le_lordenStoppingTime {0} C ω)
    rw [lordenStoppingTime_le_iff]
    exact ⟨0, by omega, 1, ⟨by omega, le_rfl⟩, by simp [C, ω]⟩
  · rw [nonPartitionedFCSStoppingTime_apply, repeatedFCSStoppingTime_eq_top_iff]
    intro n _
    exact ⟨1, mem_repeatedFCSRunningInter_iff.mpr
      ⟨mem_univ _, fun m _ i hmi _ ↦ by simp [C, ω, hmi]⟩⟩

end Comparison

end Papers.arxiv_2309_09111
