module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar and Aaditya Ramdas, "Reducing sequential change detection to sequential
estimation", arXiv:2309.09111 (v2), https://arxiv.org/abs/2309.09111. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Sequential.ConfidenceSequence

/-!
# Repeated Forward Confidence Sequence Change-Point Detector: Core Definitions

This module defines the core objects for the repeated forward confidence sequence (repeated-FCS)
sequential change detection scheme on discrete time `ℕ`:

- **Indexing convention**: A family of forward confidence sequences is represented as
  `C : ℕ → ℕ → Ω → Set Θ`, where `C m n ω` denotes the confidence set at time `n` for the forward
  confidence sequence initialized at start index `m` (active for `m < n`, corresponding to
  $C^{(m+1)}_n$ in 1-indexed notation). At time `n`, the active confidence sequences are those with
  `m < n`. The baseline pre-change parameter set is `Θ₀ : Set Θ` (`Set.univ` for non-partitioned
  change detection, a known subset `Θ₀` for partitioned change detection).
- **Forward running intersections**: `forwardRunningIntersection C m n ω = ⋂ i ∈ Set.Ioc m n,
  C m i ω` tightens each forward confidence sequence into a nested sequence without increasing
  cumulative miscoverage, connecting directly to `ProbabilityTheory.runningIntersection` and
  `ProbabilityTheory.IsConfidenceSequence`.
- **Active intersections**: `repeatedFCSDirectInter Θ₀ C n ω = Θ₀ ∩ ⋂ m < n, C m n ω` and
  `repeatedFCSRunningInter Θ₀ C n ω = Θ₀ ∩ ⋂ m < n, ⋂ i ∈ Set.Ioc m n, C m i ω`, together with
  antitonicity, set-monotonicity, and exact coincidence under nestedness.
- **Repeated-FCS stopping times**: `repeatedFCSStoppingTime`, `repeatedFCSDirectStoppingTime`, and
  `nonPartitionedFCSStoppingTime`, with complete level-set, strict-inequality, non-stopping,
  monotonicity, nested-equivalence, and filtration stopping-time APIs.
- **Concrete witness on `ℝ`**: `exists_repeatedFCSStoppingTime_finite_and_top_real` constructs a
  sample-mean interval confidence sequence family on `Ω = ℕ → ℝ` whose repeated-FCS stopping time
  equals `⊤` on a stationary trajectory and `3` on a trajectory changing at time `2`.

## Main declarations

- `Papers.arxiv_2309_09111.forwardRunningIntersection`,
  `Papers.arxiv_2309_09111.forwardRunningIntersection_eq_runningIntersection`,
  `Papers.arxiv_2309_09111.forwardRunningIntersection_antitone`,
  `Papers.arxiv_2309_09111.forwardRunningIntersection_antitone_of_lt`,
  `Papers.arxiv_2309_09111.exists_lt_notMem_forwardRunningIntersection_iff`,
  `Papers.arxiv_2309_09111.isConfidenceSequence_forwardRunningIntersection`.
- `Papers.arxiv_2309_09111.repeatedFCSDirectInter`,
  `Papers.arxiv_2309_09111.repeatedFCSRunningInter`,
  `Papers.arxiv_2309_09111.repeatedFCSRunningInter_eq_directInter_forwardRunningIntersection`,
  `Papers.arxiv_2309_09111.repeatedFCSRunningInter_eq_runningIntersection_directInter`,
  `Papers.arxiv_2309_09111.repeatedFCSRunningInter_antitone`,
  `Papers.arxiv_2309_09111.repeatedFCSRunningInter_eq_directInter_of_nested`,
  `Papers.arxiv_2309_09111.repeatedFCSDirectInter_antitone_of_nested`,
  `Papers.arxiv_2309_09111.repeatedFCSRunningInter_mono_set`.
- `Papers.arxiv_2309_09111.repeatedFCSStoppingTime`,
  `Papers.arxiv_2309_09111.repeatedFCSDirectStoppingTime`,
  `Papers.arxiv_2309_09111.nonPartitionedFCSStoppingTime`,
  `Papers.arxiv_2309_09111.one_le_repeatedFCSStoppingTime`,
  `Papers.arxiv_2309_09111.repeatedFCSStoppingTime_le_iff`,
  `Papers.arxiv_2309_09111.lt_repeatedFCSStoppingTime_iff`,
  `Papers.arxiv_2309_09111.repeatedFCSStoppingTime_eq_top_iff`,
  `Papers.arxiv_2309_09111.repeatedFCSStoppingTime_eq_direct_of_nested`,
  `Papers.arxiv_2309_09111.repeatedFCSStoppingTime_mono_set`,
  `Papers.arxiv_2309_09111.isStoppingTime_repeatedFCSStoppingTime`.
- `Papers.arxiv_2309_09111.exists_repeatedFCSStoppingTime_finite_and_top_real`.

## Source correspondence

From `main.tex` (`arXiv:2309.09111v2`):

- `\label{def:conf-seqs}`: reused via `ProbabilityTheory.IsConfidenceSequence`.
- `\label{rem:nested}`: `forwardRunningIntersection`,
  `forwardRunningIntersection_eq_runningIntersection`, `forwardRunningIntersection_antitone`,
  `forwardRunningIntersection_antitone_of_lt`,
  `exists_lt_notMem_forwardRunningIntersection_iff`,
  `isConfidenceSequence_forwardRunningIntersection`.
- `\label{def:repeated-fcs-detector}`: `repeatedFCSDirectInter`, `repeatedFCSRunningInter`,
  `repeatedFCSStoppingTime`, `repeatedFCSDirectStoppingTime`, `nonPartitionedFCSStoppingTime`,
  `repeatedFCSStoppingTime_eq_direct_of_nested`, `isStoppingTime_repeatedFCSStoppingTime`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2309_09111

/-! ### Private `WithTop ℕ` infimum helpers -/

section WithTopHelpers

private lemma sInf_image_natCast_le_iff {S : Set ℕ} {n : ℕ} :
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

private lemma sInf_image_natCast_eq_top_iff {S : Set ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) = ⊤ ↔ ∀ k, k ∉ S := by
  constructor
  · intro h k hk
    have hle : sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (k : WithTop ℕ) :=
      sInf_image_natCast_le_iff.mpr ⟨k, hk, le_rfl⟩
    rw [h] at hle
    exact not_le_of_gt (WithTop.coe_lt_top k) hle
  · intro h
    have hemp : S = ∅ := eq_empty_iff_forall_notMem.mpr h
    simp [hemp]

private lemma one_le_sInf_image_natCast {S : Set ℕ} (hS : ∀ k ∈ S, 1 ≤ k) :
    (1 : WithTop ℕ) ≤ sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) := by
  refine le_sInf ?_
  rintro _ ⟨k, hk, rfl⟩
  exact WithTop.coe_le_coe.mpr (hS k hk)

end WithTopHelpers

/-! ### Forward running intersections -/

section ForwardRunningIntersection

variable {Ω Θ : Type*}

/-- The forward running intersection `⋂ i ∈ Set.Ioc m n, C m i ω` of the forward confidence
sequence initialized at start index `m`, intersecting all active sets at times `m < i ≤ n`. -/
def forwardRunningIntersection (C : ℕ → ℕ → Ω → Set Θ) (m n : ℕ) (ω : Ω) : Set Θ :=
  ⋂ i ∈ Set.Ioc m n, C m i ω

/-- Definitional formula for `forwardRunningIntersection`. -/
lemma forwardRunningIntersection_def (C : ℕ → ℕ → Ω → Set Θ) (m n : ℕ) (ω : Ω) :
    forwardRunningIntersection C m n ω = ⋂ i ∈ Set.Ioc m n, C m i ω :=
  rfl

/-- Membership characterization of `forwardRunningIntersection`. -/
@[simp, grind =]
lemma mem_forwardRunningIntersection_iff {C : ℕ → ℕ → Ω → Set Θ} {m n : ℕ} {ω : Ω} {θ : Θ} :
    θ ∈ forwardRunningIntersection C m n ω ↔ ∀ i, m < i → i ≤ n → θ ∈ C m i ω := by
  simp [forwardRunningIntersection]

/-- Before a forward confidence sequence becomes active (`n ≤ m`), its forward running intersection
equals `Set.univ`. -/
lemma forwardRunningIntersection_of_le (C : ℕ → ℕ → Ω → Set Θ) {m n : ℕ} (hnm : n ≤ m) (ω : Ω) :
    forwardRunningIntersection C m n ω = Set.univ := by
  ext θ
  simp only [mem_forwardRunningIntersection_iff, mem_univ, iff_true]
  intro i hmi hin
  exact absurd (hmi.trans_le (hin.trans hnm)) (lt_irrefl m)

/-- `forwardRunningIntersection C m` equals `runningIntersection` of the forward-gated sequence
taking value `C m i ω` for `m < i` and `Set.univ` for `i ≤ m`. -/
theorem forwardRunningIntersection_eq_runningIntersection (C : ℕ → ℕ → Ω → Set Θ) (m n : ℕ)
    (ω : Ω) :
    forwardRunningIntersection C m n ω =
      runningIntersection (fun i x ↦ if m < i then C m i x else Set.univ) n ω := by
  ext θ
  simp only [mem_forwardRunningIntersection_iff, mem_runningIntersection_iff]
  constructor
  · intro h i hin
    split_ifs with hmi
    · exact h i hmi hin
    · exact mem_univ θ
  · intro h i hmi hin
    simpa [hmi] using h i hin

/-- Whenever `m < n`, `forwardRunningIntersection C m n ω` is a subset of `C m n ω`. -/
lemma forwardRunningIntersection_subset (C : ℕ → ℕ → Ω → Set Θ) {m n : ℕ} (hmn : m < n) (ω : Ω) :
    forwardRunningIntersection C m n ω ⊆ C m n ω :=
  fun _ h ↦ (mem_forwardRunningIntersection_iff.mp h) n hmn le_rfl

/-- For each start index `m` and sample path `ω`, `n ↦ forwardRunningIntersection C m n ω` is
antitone in `n : ℕ`. -/
theorem forwardRunningIntersection_antitone (C : ℕ → ℕ → Ω → Set Θ) (m : ℕ) (ω : Ω) :
    Antitone (fun n ↦ forwardRunningIntersection C m n ω) :=
  fun _ _ hij _ hθ ↦ mem_forwardRunningIntersection_iff.mpr fun k hmk hki ↦
    (mem_forwardRunningIntersection_iff.mp hθ) k hmk (hki.trans hij)

/-- Active-time nestedness of `forwardRunningIntersection`: whenever `m < i` and `i ≤ j`,
`forwardRunningIntersection C m j ω ⊆ forwardRunningIntersection C m i ω`. -/
lemma forwardRunningIntersection_antitone_of_lt (C : ℕ → ℕ → Ω → Set Θ) {m i j : ℕ} (ω : Ω) :
    m < i → i ≤ j →
      forwardRunningIntersection C m j ω ⊆ forwardRunningIntersection C m i ω :=
  fun _ hij ↦ forwardRunningIntersection_antitone C m ω hij

/-- Cumulative miscoverage over active times `n > m` of `forwardRunningIntersection C m` coincides
pathwise with that of `C m`. -/
theorem exists_lt_notMem_forwardRunningIntersection_iff {C : ℕ → ℕ → Ω → Set Θ} {m : ℕ} {ω : Ω}
    {θ : Θ} :
    (∃ n, m < n ∧ θ ∉ forwardRunningIntersection C m n ω) ↔ ∃ n, m < n ∧ θ ∉ C m n ω := by
  refine ⟨?_, fun ⟨n, hmn, hn⟩ ↦
    ⟨n, hmn, fun hmem ↦ hn (forwardRunningIntersection_subset C hmn ω hmem)⟩⟩
  rintro ⟨n, _, hn⟩
  rw [mem_forwardRunningIntersection_iff] at hn
  push Not at hn
  obtain ⟨i, hmi, _, hi⟩ := hn
  exact ⟨i, hmi, hi⟩

/-- Unconditional cumulative miscoverage of `forwardRunningIntersection C m` coincides pathwise
with active-time miscoverage of `C m`. -/
theorem exists_notMem_forwardRunningIntersection_iff {C : ℕ → ℕ → Ω → Set Θ} {m : ℕ} {ω : Ω}
    {θ : Θ} :
    (∃ n, θ ∉ forwardRunningIntersection C m n ω) ↔ ∃ n, m < n ∧ θ ∉ C m n ω := by
  rw [← exists_lt_notMem_forwardRunningIntersection_iff]
  refine ⟨?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rintro ⟨n, hn⟩
  by_cases hmn : m < n
  · exact ⟨n, hmn, hn⟩
  · rw [forwardRunningIntersection_of_le C (not_lt.mp hmn) ω] at hn
    exact absurd (mem_univ θ) hn

/-- Forward running-intersection tightening preserves time-uniform confidence sequences: if the
forward-gated sequence `fun n ω ↦ if m < n then C m n ω else Set.univ` is a level-`(1 - α)`
confidence sequence, then so is `forwardRunningIntersection C m`. -/
theorem isConfidenceSequence_forwardRunningIntersection {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Θ → Measure Ω} {C : ℕ → ℕ → Ω → Set Θ} {α : ℝ} {m : ℕ}
    (h : IsConfidenceSequence ℱ P (fun n ω ↦ if m < n then C m n ω else Set.univ) α) :
    IsConfidenceSequence ℱ P (forwardRunningIntersection C m) α := by
  have heq : forwardRunningIntersection C m =
      runningIntersection (fun n ω ↦ if m < n then C m n ω else Set.univ) :=
    funext fun n ↦ funext fun ω ↦ forwardRunningIntersection_eq_runningIntersection C m n ω
  exact heq ▸ h.runningIntersection

end ForwardRunningIntersection

/-! ### Active intersections for the repeated-FCS detector -/

section ActiveIntersections

variable {Ω Θ : Type*}

/-- Direct intersection `Θ₀ ∩ ⋂ m < n, C m n ω` of the baseline pre-change parameter set `Θ₀` with
the time-`n` confidence sets of all active forward confidence sequences (`m < n`). -/
def repeatedFCSDirectInter (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (n : ℕ) (ω : Ω) : Set Θ :=
  Θ₀ ∩ ⋂ m < n, C m n ω

/-- Definitional formula for `repeatedFCSDirectInter`. -/
lemma repeatedFCSDirectInter_def (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (n : ℕ) (ω : Ω) :
    repeatedFCSDirectInter Θ₀ C n ω = Θ₀ ∩ ⋂ m < n, C m n ω :=
  rfl

/-- Membership characterization of `repeatedFCSDirectInter`. -/
@[simp, grind =]
lemma mem_repeatedFCSDirectInter_iff {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} {n : ℕ} {ω : Ω}
    {θ : Θ} :
    θ ∈ repeatedFCSDirectInter Θ₀ C n ω ↔ θ ∈ Θ₀ ∧ ∀ m < n, θ ∈ C m n ω := by
  simp [repeatedFCSDirectInter]

/-- At time `0`, no forward confidence sequences are active, so `repeatedFCSDirectInter` equals
`Θ₀`. -/
@[simp, grind =]
lemma repeatedFCSDirectInter_zero (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    repeatedFCSDirectInter Θ₀ C 0 ω = Θ₀ := by
  ext θ; simp

/-- Running intersection `Θ₀ ∩ ⋂ m < n, ⋂ i ∈ Set.Ioc m n, C m i ω` of the baseline pre-change
parameter set `Θ₀` with all active forward confidence sets observed up to time `n`. -/
def repeatedFCSRunningInter (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (n : ℕ) (ω : Ω) : Set Θ :=
  Θ₀ ∩ ⋂ m < n, ⋂ i ∈ Set.Ioc m n, C m i ω

/-- Definitional formula for `repeatedFCSRunningInter`. -/
lemma repeatedFCSRunningInter_def (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (n : ℕ) (ω : Ω) :
    repeatedFCSRunningInter Θ₀ C n ω = Θ₀ ∩ ⋂ m < n, ⋂ i ∈ Set.Ioc m n, C m i ω :=
  rfl

/-- Membership characterization of `repeatedFCSRunningInter`. -/
@[simp, grind =]
lemma mem_repeatedFCSRunningInter_iff {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} {n : ℕ} {ω : Ω}
    {θ : Θ} :
    θ ∈ repeatedFCSRunningInter Θ₀ C n ω ↔
      θ ∈ Θ₀ ∧ ∀ m < n, ∀ i, m < i → i ≤ n → θ ∈ C m i ω := by
  simp only [repeatedFCSRunningInter, mem_inter_iff, mem_iInter, mem_Ioc, and_imp]

/-- At time `0`, `repeatedFCSRunningInter` equals `Θ₀`. -/
@[simp, grind =]
lemma repeatedFCSRunningInter_zero (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    repeatedFCSRunningInter Θ₀ C 0 ω = Θ₀ := by
  ext θ; simp

/-- `repeatedFCSRunningInter Θ₀ C` equals the direct intersection of the forward running
intersections `forwardRunningIntersection C`. -/
theorem repeatedFCSRunningInter_eq_directInter_forwardRunningIntersection (Θ₀ : Set Θ)
    (C : ℕ → ℕ → Ω → Set Θ) (n : ℕ) (ω : Ω) :
    repeatedFCSRunningInter Θ₀ C n ω =
      repeatedFCSDirectInter Θ₀ (forwardRunningIntersection C) n ω := by
  ext θ; simp

/-- Swapping the order of intersections identifies `repeatedFCSRunningInter Θ₀ C` with the
cumulative running intersection of `repeatedFCSDirectInter Θ₀ C`. -/
theorem repeatedFCSRunningInter_eq_runningIntersection_directInter (Θ₀ : Set Θ)
    (C : ℕ → ℕ → Ω → Set Θ) (n : ℕ) (ω : Ω) :
    repeatedFCSRunningInter Θ₀ C n ω =
      runningIntersection (repeatedFCSDirectInter Θ₀ C) n ω := by
  ext θ
  simp only [mem_repeatedFCSRunningInter_iff, mem_runningIntersection_iff,
    mem_repeatedFCSDirectInter_iff]
  exact ⟨fun ⟨hΘ, hC⟩ i hin ↦ ⟨hΘ, fun m hmi ↦ hC m (hmi.trans_le hin) i hmi hin⟩,
    fun h ↦ ⟨(h 0 (Nat.zero_le n)).1, fun m _ i hmi hin ↦ (h i hin).2 m hmi⟩⟩

/-- `repeatedFCSRunningInter Θ₀ C n ω` is always a subset of `repeatedFCSDirectInter Θ₀ C n ω`. -/
lemma repeatedFCSRunningInter_subset_directInter (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (n : ℕ)
    (ω : Ω) :
    repeatedFCSRunningInter Θ₀ C n ω ⊆ repeatedFCSDirectInter Θ₀ C n ω := by
  intro θ hθ
  rw [mem_repeatedFCSRunningInter_iff] at hθ
  rw [mem_repeatedFCSDirectInter_iff]
  exact ⟨hθ.1, fun m hmn ↦ hθ.2 m hmn n hmn le_rfl⟩

/-- For each sample path `ω`, `n ↦ repeatedFCSRunningInter Θ₀ C n ω` is antitone in `n : ℕ`. -/
theorem repeatedFCSRunningInter_antitone (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    Antitone (fun n ↦ repeatedFCSRunningInter Θ₀ C n ω) := by
  intro i j hij θ hθ
  rw [mem_repeatedFCSRunningInter_iff] at hθ ⊢
  exact ⟨hθ.1, fun m hmi k hmk hki ↦ hθ.2 m (hmi.trans_le hij) k hmk (hki.trans hij)⟩

/-- When every active forward confidence sequence is nested (`m < i → i ≤ j → C m j ω ⊆ C m i ω`),
`repeatedFCSRunningInter Θ₀ C n ω` coincides with `repeatedFCSDirectInter Θ₀ C n ω`. -/
theorem repeatedFCSRunningInter_eq_directInter_of_nested (Θ₀ : Set Θ) {C : ℕ → ℕ → Ω → Set Θ}
    {ω : Ω} (hnested : ∀ m i j, m < i → i ≤ j → C m j ω ⊆ C m i ω) (n : ℕ) :
    repeatedFCSRunningInter Θ₀ C n ω = repeatedFCSDirectInter Θ₀ C n ω := by
  refine subset_antisymm (repeatedFCSRunningInter_subset_directInter Θ₀ C n ω) fun θ hθ ↦ ?_
  rw [mem_repeatedFCSDirectInter_iff] at hθ
  rw [mem_repeatedFCSRunningInter_iff]
  exact ⟨hθ.1, fun m hmn i hmi hin ↦ hnested m i n hmi hin (hθ.2 m hmn)⟩

/-- When every active forward confidence sequence is nested (`m < i → i ≤ j → C m j ω ⊆ C m i ω`),
`n ↦ repeatedFCSDirectInter Θ₀ C n ω` is antitone in `n : ℕ`. -/
theorem repeatedFCSDirectInter_antitone_of_nested (Θ₀ : Set Θ) {C : ℕ → ℕ → Ω → Set Θ} {ω : Ω}
    (hnested : ∀ m i j, m < i → i ≤ j → C m j ω ⊆ C m i ω) :
    Antitone (fun n ↦ repeatedFCSDirectInter Θ₀ C n ω) := by
  intro i j hij
  dsimp only
  rw [← repeatedFCSRunningInter_eq_directInter_of_nested Θ₀ hnested i,
    ← repeatedFCSRunningInter_eq_directInter_of_nested Θ₀ hnested j]
  exact repeatedFCSRunningInter_antitone Θ₀ C ω hij

/-- Monotonicity of `repeatedFCSRunningInter` with respect to the baseline set `Θ₀`. -/
lemma repeatedFCSRunningInter_mono_set {Θ₁ Θ₂ : Set Θ} (hΘ : Θ₁ ⊆ Θ₂)
    (C : ℕ → ℕ → Ω → Set Θ) (n : ℕ) (ω : Ω) :
    repeatedFCSRunningInter Θ₁ C n ω ⊆ repeatedFCSRunningInter Θ₂ C n ω := by
  intro θ hθ
  rw [mem_repeatedFCSRunningInter_iff] at hθ ⊢
  exact ⟨hΘ hθ.1, hθ.2⟩

/-- Monotonicity of `repeatedFCSDirectInter` with respect to the baseline set `Θ₀`. -/
lemma repeatedFCSDirectInter_mono_set {Θ₁ Θ₂ : Set Θ} (hΘ : Θ₁ ⊆ Θ₂)
    (C : ℕ → ℕ → Ω → Set Θ) (n : ℕ) (ω : Ω) :
    repeatedFCSDirectInter Θ₁ C n ω ⊆ repeatedFCSDirectInter Θ₂ C n ω := by
  intro θ hθ
  rw [mem_repeatedFCSDirectInter_iff] at hθ ⊢
  exact ⟨hΘ hθ.1, hθ.2⟩

end ActiveIntersections

/-! ### Repeated-FCS stopping times -/

section StoppingTimes

variable {Ω Θ : Type*}

/-- The repeated-FCS stopping time (in `WithTop ℕ`) for baseline pre-change parameter set `Θ₀`:
the first time `n ≥ 1` at which `repeatedFCSRunningInter Θ₀ C n ω` becomes empty, or `⊤` if it
remains nonempty for all `n ≥ 1`. -/
noncomputable def repeatedFCSStoppingTime (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ repeatedFCSRunningInter Θ₀ C n ω = ∅})

/-- Definitional formula for `repeatedFCSStoppingTime`. -/
lemma repeatedFCSStoppingTime_def (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    repeatedFCSStoppingTime Θ₀ C ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | 1 ≤ n ∧ repeatedFCSRunningInter Θ₀ C n ω = ∅}) :=
  rfl

/-- The direct-intersection repeated-FCS stopping time (in `WithTop ℕ`) for baseline set `Θ₀`:
the first time `n ≥ 1` at which `repeatedFCSDirectInter Θ₀ C n ω` becomes empty, or `⊤` if it
remains nonempty for all `n ≥ 1`. -/
noncomputable def repeatedFCSDirectStoppingTime (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ repeatedFCSDirectInter Θ₀ C n ω = ∅})

/-- Definitional formula for `repeatedFCSDirectStoppingTime`. -/
lemma repeatedFCSDirectStoppingTime_def (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    repeatedFCSDirectStoppingTime Θ₀ C ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | 1 ≤ n ∧ repeatedFCSDirectInter Θ₀ C n ω = ∅}) :=
  rfl

/-- The non-partitioned repeated-FCS stopping time, obtained by taking baseline set
`Θ₀ = Set.univ`. -/
noncomputable def nonPartitionedFCSStoppingTime (C : ℕ → ℕ → Ω → Set Θ) : Ω → WithTop ℕ :=
  repeatedFCSStoppingTime Set.univ C

/-- Definitional formula for `nonPartitionedFCSStoppingTime`. -/
lemma nonPartitionedFCSStoppingTime_def (C : ℕ → ℕ → Ω → Set Θ) :
    nonPartitionedFCSStoppingTime C = repeatedFCSStoppingTime Set.univ C :=
  rfl

/-- Pointwise evaluation of `nonPartitionedFCSStoppingTime`. -/
@[simp, grind =]
lemma nonPartitionedFCSStoppingTime_apply (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    nonPartitionedFCSStoppingTime C ω = repeatedFCSStoppingTime Set.univ C ω :=
  rfl

/-- `repeatedFCSStoppingTime` is always at least `1`. -/
theorem one_le_repeatedFCSStoppingTime (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ repeatedFCSStoppingTime Θ₀ C ω :=
  one_le_sInf_image_natCast fun _ hk ↦ hk.1

/-- `repeatedFCSDirectStoppingTime` is always at least `1`. -/
theorem one_le_repeatedFCSDirectStoppingTime (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ repeatedFCSDirectStoppingTime Θ₀ C ω :=
  one_le_sInf_image_natCast fun _ hk ↦ hk.1

/-- Level-set characterization of `repeatedFCSStoppingTime`: by antitonicity of
`repeatedFCSRunningInter`, stopping by time `n` is equivalent to `1 ≤ n` and emptiness of the
running intersection at time `n`. -/
theorem repeatedFCSStoppingTime_le_iff {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} {n : ℕ} {ω : Ω} :
    repeatedFCSStoppingTime Θ₀ C ω ≤ (n : WithTop ℕ) ↔
      1 ≤ n ∧ repeatedFCSRunningInter Θ₀ C n ω = ∅ := by
  rw [repeatedFCSStoppingTime_def, sInf_image_natCast_le_iff]
  constructor
  · rintro ⟨k, ⟨hk1, hkemp⟩, hkn⟩
    refine ⟨hk1.trans hkn, eq_empty_of_subset ?_ hkemp⟩
    exact repeatedFCSRunningInter_antitone Θ₀ C ω hkn
  · rintro ⟨hn1, hnemp⟩
    exact ⟨n, ⟨hn1, hnemp⟩, le_rfl⟩

/-- Strict lower-bound characterization of `repeatedFCSStoppingTime`: `n < τ ω` iff whenever
`1 ≤ n`, the running intersection at time `n` is nonempty. -/
theorem lt_repeatedFCSStoppingTime_iff {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} {n : ℕ} {ω : Ω} :
    (n : WithTop ℕ) < repeatedFCSStoppingTime Θ₀ C ω ↔
      1 ≤ n → (repeatedFCSRunningInter Θ₀ C n ω).Nonempty := by
  rw [← not_le, repeatedFCSStoppingTime_le_iff, not_and, nonempty_iff_ne_empty]

/-- Non-stopping characterization: `repeatedFCSStoppingTime Θ₀ C ω = ⊤` iff the running
intersection remains nonempty for every `n ≥ 1`. -/
theorem repeatedFCSStoppingTime_eq_top_iff {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} {ω : Ω} :
    repeatedFCSStoppingTime Θ₀ C ω = ⊤ ↔
      ∀ n, 1 ≤ n → (repeatedFCSRunningInter Θ₀ C n ω).Nonempty := by
  rw [repeatedFCSStoppingTime_def, sInf_image_natCast_eq_top_iff]
  simp [nonempty_iff_ne_empty]

/-- Finite-stopping characterization: `repeatedFCSStoppingTime Θ₀ C ω ≠ ⊤` iff the running
intersection becomes empty at some time `n ≥ 1`. -/
theorem repeatedFCSStoppingTime_ne_top_iff {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} {ω : Ω} :
    repeatedFCSStoppingTime Θ₀ C ω ≠ ⊤ ↔
      ∃ n, 1 ≤ n ∧ repeatedFCSRunningInter Θ₀ C n ω = ∅ := by
  rw [ne_eq, repeatedFCSStoppingTime_eq_top_iff]
  push Not
  rfl

/-- Level-set characterization of `repeatedFCSDirectStoppingTime`. -/
theorem repeatedFCSDirectStoppingTime_le_iff {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} {n : ℕ}
    {ω : Ω} :
    repeatedFCSDirectStoppingTime Θ₀ C ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ repeatedFCSDirectInter Θ₀ C k ω = ∅ := by
  rw [repeatedFCSDirectStoppingTime_def, sInf_image_natCast_le_iff]
  exact ⟨fun ⟨k, ⟨hk1, hk⟩, hkn⟩ ↦ ⟨k, hk1, hkn, hk⟩, fun ⟨k, hk1, hkn, hk⟩ ↦ ⟨k, ⟨hk1, hk⟩, hkn⟩⟩

/-- Non-stopping characterization of `repeatedFCSDirectStoppingTime`. -/
theorem repeatedFCSDirectStoppingTime_eq_top_iff {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} {ω : Ω} :
    repeatedFCSDirectStoppingTime Θ₀ C ω = ⊤ ↔
      ∀ n, 1 ≤ n → (repeatedFCSDirectInter Θ₀ C n ω).Nonempty := by
  rw [repeatedFCSDirectStoppingTime_def, sInf_image_natCast_eq_top_iff]
  simp [nonempty_iff_ne_empty]

/-- `repeatedFCSStoppingTime` always stops no later than `repeatedFCSDirectStoppingTime`. -/
theorem repeatedFCSStoppingTime_le_directStoppingTime (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ)
    (ω : Ω) :
    repeatedFCSStoppingTime Θ₀ C ω ≤ repeatedFCSDirectStoppingTime Θ₀ C ω := by
  rw [repeatedFCSStoppingTime_def, repeatedFCSDirectStoppingTime_def]
  refine sInf_le_sInf (image_mono fun n hn ↦ ⟨hn.1, ?_⟩)
  exact eq_empty_of_subset (repeatedFCSRunningInter_subset_directInter Θ₀ C n ω) hn.2

/-- When every active forward confidence sequence is nested (`m < i → i ≤ j → C m j ω ⊆ C m i ω`),
`repeatedFCSStoppingTime` coincides with `repeatedFCSDirectStoppingTime`. -/
theorem repeatedFCSStoppingTime_eq_direct_of_nested (Θ₀ : Set Θ) {C : ℕ → ℕ → Ω → Set Θ} {ω : Ω}
    (hnested : ∀ m i j, m < i → i ≤ j → C m j ω ⊆ C m i ω) :
    repeatedFCSStoppingTime Θ₀ C ω = repeatedFCSDirectStoppingTime Θ₀ C ω := by
  simp only [repeatedFCSStoppingTime_def, repeatedFCSDirectStoppingTime_def,
    repeatedFCSRunningInter_eq_directInter_of_nested Θ₀ hnested]

/-- `repeatedFCSStoppingTime Θ₀ C` equals `repeatedFCSDirectStoppingTime` applied to the forward
running intersections `forwardRunningIntersection C`. -/
theorem repeatedFCSStoppingTime_eq_direct_forwardRunningIntersection (Θ₀ : Set Θ)
    (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    repeatedFCSStoppingTime Θ₀ C ω =
      repeatedFCSDirectStoppingTime Θ₀ (forwardRunningIntersection C) ω := by
  simp only [repeatedFCSStoppingTime_def, repeatedFCSDirectStoppingTime_def,
    repeatedFCSRunningInter_eq_directInter_forwardRunningIntersection]

/-- Monotonicity of `repeatedFCSStoppingTime` in the baseline pre-change parameter set:
a smaller baseline set `Θ₁ ⊆ Θ₂` yields an earlier (smaller) stopping time. -/
theorem repeatedFCSStoppingTime_mono_set {Θ₁ Θ₂ : Set Θ} (hΘ : Θ₁ ⊆ Θ₂)
    (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    repeatedFCSStoppingTime Θ₁ C ω ≤ repeatedFCSStoppingTime Θ₂ C ω := by
  rw [repeatedFCSStoppingTime_def, repeatedFCSStoppingTime_def]
  refine sInf_le_sInf (image_mono fun n hn ↦ ⟨hn.1, ?_⟩)
  exact eq_empty_of_subset (repeatedFCSRunningInter_mono_set hΘ C n ω) hn.2

/-- Partitioned repeated-FCS always stops no later than non-partitioned repeated-FCS. -/
theorem repeatedFCSStoppingTime_le_nonPartitioned (Θ₀ : Set Θ) (C : ℕ → ℕ → Ω → Set Θ) (ω : Ω) :
    repeatedFCSStoppingTime Θ₀ C ω ≤ nonPartitionedFCSStoppingTime C ω :=
  repeatedFCSStoppingTime_mono_set (subset_univ Θ₀) C ω

/-- `repeatedFCSStoppingTime Θ₀ C` is an `ℱ`-stopping time whenever the emptiness event
`{ω | repeatedFCSRunningInter Θ₀ C n ω = ∅}` is `ℱ n`-measurable for every `n ≥ 1`. -/
theorem isStoppingTime_repeatedFCSStoppingTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ}
    (hmeas : ∀ n, 1 ≤ n → MeasurableSet[ℱ n] {ω | repeatedFCSRunningInter Θ₀ C n ω = ∅}) :
    IsStoppingTime ℱ (repeatedFCSStoppingTime Θ₀ C) := by
  intro n
  cases n with
  | zero =>
    have hemp : {ω | repeatedFCSStoppingTime Θ₀ C ω ≤ ((0 : ℕ) : WithTop ℕ)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rw [repeatedFCSStoppingTime_le_iff]
      simp
    rw [show (WithTop.some 0 : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) from rfl, hemp]
    exact @MeasurableSet.empty _ (ℱ 0)
  | succ k =>
    have heq : {ω | repeatedFCSStoppingTime Θ₀ C ω ≤ WithTop.some (k + 1)} =
        {ω | repeatedFCSRunningInter Θ₀ C (k + 1) ω = ∅} := by
      ext ω
      change repeatedFCSStoppingTime Θ₀ C ω ≤ ((k + 1 : ℕ) : WithTop ℕ) ↔ _
      rw [repeatedFCSStoppingTime_le_iff]
      simp
    rw [heq]
    exact hmeas (k + 1) (Nat.succ_pos k)

/-- `repeatedFCSDirectStoppingTime Θ₀ C` is an `ℱ`-stopping time whenever the direct-emptiness
event `{ω | repeatedFCSDirectInter Θ₀ C n ω = ∅}` is `ℱ n`-measurable for every `n ≥ 1`. -/
theorem isStoppingTime_repeatedFCSDirectStoppingTime {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ}
    (hmeas : ∀ n, 1 ≤ n → MeasurableSet[ℱ n] {ω | repeatedFCSDirectInter Θ₀ C n ω = ∅}) :
    IsStoppingTime ℱ (repeatedFCSDirectStoppingTime Θ₀ C) := by
  intro n
  have heq : {ω | repeatedFCSDirectStoppingTime Θ₀ C ω ≤ WithTop.some n} =
      ⋃ k ∈ Set.Icc 1 n, {ω | repeatedFCSDirectInter Θ₀ C k ω = ∅} := by
    ext ω
    change repeatedFCSDirectStoppingTime Θ₀ C ω ≤ (n : WithTop ℕ) ↔ _
    rw [repeatedFCSDirectStoppingTime_le_iff]
    simp only [mem_iUnion, mem_Icc, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨k, hk1, hkn, hk⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hk⟩,
      fun ⟨k, ⟨hk1, hkn⟩, hk⟩ ↦ ⟨k, hk1, hkn, hk⟩⟩
  rw [heq]
  exact MeasurableSet.biUnion (to_countable _) fun k hk ↦ ℱ.mono hk.2 _ (hmeas k hk.1)

end StoppingTimes

/-! ### Concrete non-degenerate witness on `ℝ` -/

section RealWitness

/-- Non-degenerate witness on `Θ = ℝ` and trajectory space `Ω = ℕ → ℝ`: using sample-mean
confidence intervals `[(∑_{k ∈ [m, n)} ω k) / (n - m) ± 1 / (n - m)]`, both the non-partitioned
detector (`Θ₀ = Set.univ`) and the partitioned detector (`Θ₀ = Set.Icc (-1) 1`) never fire (`= ⊤`)
on the stationary trajectory `ω₀ ≡ 0` and fire at exact finite time `3` on the step-change
trajectory `ω₁` jumping from `0` to `4` after `2` observations. -/
theorem exists_repeatedFCSStoppingTime_finite_and_top_real :
    ∃ (C : ℕ → ℕ → (ℕ → ℝ) → Set ℝ) (ω₀ ω₁ : ℕ → ℝ),
      nonPartitionedFCSStoppingTime C ω₀ = ⊤ ∧
      nonPartitionedFCSStoppingTime C ω₁ = ((3 : ℕ) : WithTop ℕ) ∧
      repeatedFCSStoppingTime (Set.Icc (-1 : ℝ) 1) C ω₀ = ⊤ ∧
      repeatedFCSStoppingTime (Set.Icc (-1 : ℝ) 1) C ω₁ = ((3 : ℕ) : WithTop ℕ) := by
  let xbar : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun m n ω ↦
    (∑ k ∈ Finset.Ico m n, ω k) / ((n - m : ℕ) : ℝ)
  let C : ℕ → ℕ → (ℕ → ℝ) → Set ℝ := fun m n ω ↦
    Set.Icc (xbar m n ω - 1 / ((n - m : ℕ) : ℝ)) (xbar m n ω + 1 / ((n - m : ℕ) : ℝ))
  let ω₀ : ℕ → ℝ := fun _ ↦ 0
  let ω₁ : ℕ → ℝ := fun k ↦ if k < 2 then 0 else 4
  have h0_mem : ∀ m i, m < i → (0 : ℝ) ∈ C m i ω₀ := by
    intro m i hmi
    have hpos : (0 : ℝ) < 1 / ((i - m : ℕ) : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmi))
    have hx : xbar m i ω₀ = 0 := by simp [xbar, ω₀]
    simp only [C, hx, zero_sub, zero_add, mem_Icc]
    exact ⟨neg_nonpos.mpr hpos.le, hpos.le⟩
  have h1_pre : ∀ m i, m < i → i ≤ 2 → (0 : ℝ) ∈ C m i ω₁ := by
    intro m i hmi hi2
    have hpos : (0 : ℝ) < 1 / ((i - m : ℕ) : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmi))
    have hsum : ∑ k ∈ Finset.Ico m i, ω₁ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [ω₁, Finset.mem_Ico] at hk ⊢
        simp [lt_of_lt_of_le hk.2 hi2]
    have hx : xbar m i ω₁ = 0 := by simp [xbar, hsum]
    simp only [C, hx, zero_sub, zero_add, mem_Icc]
    exact ⟨neg_nonpos.mpr hpos.le, hpos.le⟩
  have h1_C01 : C 0 1 ω₁ = Set.Icc (-1 : ℝ) 1 := by
    have hx : xbar 0 1 ω₁ = 0 := by simp [xbar, ω₁]
    simp [C, hx]
  have h1_C23 : C 2 3 ω₁ = Set.Icc (3 : ℝ) 5 := by
    have hico : Finset.Ico 2 3 = {2} := by decide
    have hx : xbar 2 3 ω₁ = 4 := by simp [xbar, hico, ω₁]
    simp only [C, hx, show (3 - 2 : ℕ) = 1 by decide, Nat.cast_one, div_one]
    norm_num
  have h1_emp_univ : repeatedFCSRunningInter Set.univ C 3 ω₁ = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ ?_
    rw [mem_repeatedFCSRunningInter_iff] at hθ
    have hmem01 : θ ∈ C 0 1 ω₁ := hθ.2 0 (by omega) 1 (by omega) (by omega)
    have hmem23 : θ ∈ C 2 3 ω₁ := hθ.2 2 (by omega) 3 (by omega) (by omega)
    rw [h1_C01, mem_Icc] at hmem01
    rw [h1_C23, mem_Icc] at hmem23
    linarith
  have h1_emp_Icc : repeatedFCSRunningInter (Set.Icc (-1 : ℝ) 1) C 3 ω₁ = ∅ :=
    eq_empty_of_subset (repeatedFCSRunningInter_mono_set (subset_univ _) C 3 ω₁) h1_emp_univ
  have htop_Icc : repeatedFCSStoppingTime (Set.Icc (-1 : ℝ) 1) C ω₀ = ⊤ := by
    rw [repeatedFCSStoppingTime_eq_top_iff]
    intro n _
    refine ⟨0, mem_repeatedFCSRunningInter_iff.mpr ⟨by norm_num, fun m _ i hmi _ ↦ h0_mem m i hmi⟩⟩
  have htop_univ : nonPartitionedFCSStoppingTime C ω₀ = ⊤ :=
    top_unique (htop_Icc ▸ repeatedFCSStoppingTime_le_nonPartitioned (Set.Icc (-1 : ℝ) 1) C ω₀)
  have h2_lt_Icc : ((2 : ℕ) : WithTop ℕ) < repeatedFCSStoppingTime (Set.Icc (-1 : ℝ) 1) C ω₁ := by
    rw [lt_repeatedFCSStoppingTime_iff]
    intro _
    exact ⟨0, mem_repeatedFCSRunningInter_iff.mpr
      ⟨by norm_num, fun m _ i hmi hi2 ↦ h1_pre m i hmi hi2⟩⟩
  have h3_le_Icc : ((3 : ℕ) : WithTop ℕ) ≤ repeatedFCSStoppingTime (Set.Icc (-1 : ℝ) 1) C ω₁ := by
    cases hτ : repeatedFCSStoppingTime (Set.Icc (-1 : ℝ) 1) C ω₁ with
    | top => exact le_top
    | coe k =>
      rw [hτ] at h2_lt_Icc
      exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp h2_lt_Icc)
  have hIcc_le_3 : repeatedFCSStoppingTime (Set.Icc (-1 : ℝ) 1) C ω₁ ≤ ((3 : ℕ) : WithTop ℕ) :=
    repeatedFCSStoppingTime_le_iff.mpr ⟨by omega, h1_emp_Icc⟩
  have huniv_le_3 : nonPartitionedFCSStoppingTime C ω₁ ≤ ((3 : ℕ) : WithTop ℕ) :=
    repeatedFCSStoppingTime_le_iff.mpr ⟨by omega, h1_emp_univ⟩
  have h3_le_univ : ((3 : ℕ) : WithTop ℕ) ≤ nonPartitionedFCSStoppingTime C ω₁ :=
    h3_le_Icc.trans (repeatedFCSStoppingTime_le_nonPartitioned (Set.Icc (-1 : ℝ) 1) C ω₁)
  exact ⟨C, ω₀, ω₁, htop_univ, le_antisymm huniv_le_3 h3_le_univ, htop_Icc,
    le_antisymm hIcc_le_3 h3_le_Icc⟩

end RealWitness

end Papers.arxiv_2309_09111
