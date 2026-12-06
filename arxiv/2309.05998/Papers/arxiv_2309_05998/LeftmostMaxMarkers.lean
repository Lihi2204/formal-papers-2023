module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lukas Igelbrink, Jasper Ischebeck,
   "Ancestral reproductive bias in continuous time branching trees under various sampling
   schemes", arXiv:2309.05998, https://arxiv.org/abs/2309.05998, DOI:
   https://doi.org/10.1007/s00285-024-02105-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.GeneratingFunction

import Papers.arxiv_2309_05998.UniformMaxMarkers
import PaperLib.Probability.BranchingProcess.Semigroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi

/-!
# Leftmost Minimal Uniform Markers and Geiger's Lemma

This module formalizes the minimal active uniform marker `S^{(\ell)}`, the count `K^{(\ell)}` of
markers strictly to the left of `S^{(\ell)}`, the deterministic leftmost active argmin, the
enriched-block symmetry law, and Geiger's lemma (Lemma 6.2, Equation (6.2), Section 6)
of Jan Lukas Igelbrink and Jasper Ischebeck, *Ancestral reproductive bias in continuous-time
branching trees under various sampling schemes* (`arXiv:2309.05998`,
`II.tex:356-368`).

## Main declarations

- `Papers.arxiv_2309_05998.geigerMinMarker`: extended-real minimum of `{U k ω | k < ℓ, 0 < N k ω}`
  (equal to `⊤` when `∑ k ∈ Finset.range ℓ, N k ω = 0`).
- `Papers.arxiv_2309_05998.geigerLeftCount`: count of indices `k < ℓ` with
  `(U k ω : EReal) < geigerMinMarker ℓ U N ω`.
- `Papers.arxiv_2309_05998.geigerArgmin`: deterministic index `< ℓ` with `0 < N c ω` minimizing
  `U c ω` when `0 < ∑ i ∈ Finset.range ℓ, N i ω`, and `ℓ` otherwise.
- `Papers.arxiv_2309_05998.measure_geigerArgmin_eq_and_geigerLeftCount_eq`: enriched-block
  symmetry identity for `(geigerArgmin ℓ U N, geigerLeftCount ℓ U N, X (geigerArgmin ℓ U N))`.
- `Papers.arxiv_2309_05998.measure_geigerLeftCount_eq`: Geiger's lemma (Lemma 6.2,
  Equation (6.2)) giving `P {ω | 0 < ∑ i ∈ Finset.range ℓ, N i ω ∧ geigerLeftCount ℓ U N ω = k} =
  (P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω}` for `k < ℓ`.
- `Papers.arxiv_2309_05998.measure_geigerLeftCount_restrict_eq`: random-count conditioning of
  Geiger's lemma on `{ω | L ω = ℓ}` for an independent offspring count `L`.
- `Papers.arxiv_2309_05998.exists_geigerMaxMarkers_witness`: concrete non-vacuity witness at
  `ℓ = 2, k = 1` with strictly positive mass.

## Source correspondence

- `II.tex`:
  - Section 6 (Lemma 6.2, Equation (6.2), `II.tex:356-368`):
    `Papers.arxiv_2309_05998.geigerMinMarker`, `Papers.arxiv_2309_05998.geigerLeftCount`,
    `Papers.arxiv_2309_05998.geigerArgmin`,
    `Papers.arxiv_2309_05998.measure_geigerArgmin_eq_and_geigerLeftCount_eq`,
    `Papers.arxiv_2309_05998.measure_geigerLeftCount_eq`,
    `Papers.arxiv_2309_05998.measure_geigerLeftCount_restrict_eq`,
    `Papers.arxiv_2309_05998.exists_geigerMaxMarkers_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2309_05998

open ProbabilityTheory TauCeti.Probability

private lemma ae_eq_set_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s t : Set Ω}
    (h : ∀ᵐ ω ∂P, ω ∈ s ↔ ω ∈ t) : s =ᵐ[P] t := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun ω ⟨hs, ht⟩ ↦ ?_) (ae_iff.mp h),
    measure_mono_null (fun ω ⟨ht, hs⟩ ↦ ?_) (ae_iff.mp h)⟩
  · change ¬(ω ∈ s ↔ ω ∈ t); exact fun hiff ↦ ht (hiff.mp hs)
  · change ¬(ω ∈ s ↔ ω ∈ t); exact fun hiff ↦ hs (hiff.mpr ht)

section GeigerMinMarker

/-- Extended-real minimum of `{U k ω | k < ℓ, 0 < N k ω}`, returning `⊤` when all `N k ω = 0`. -/
def geigerMinMarker {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) : EReal :=
  (Finset.range ℓ).inf fun k ↦ if 0 < N k ω then (U k ω : EReal) else ⊤

/-- Definitional unfolding of `Papers.arxiv_2309_05998.geigerMinMarker`. -/
theorem geigerMinMarker_def {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) :
    geigerMinMarker ℓ U N ω =
      (Finset.range ℓ).inf fun k ↦ if 0 < N k ω then (U k ω : EReal) else ⊤ := by rfl

/-- Pointwise congruence for `Papers.arxiv_2309_05998.geigerMinMarker` on `k < ℓ`. -/
theorem geigerMinMarker_congr {Ω Ω' : Type*} {ℓ : ℕ} {U : ℕ → Ω → ℝ} {U' : ℕ → Ω' → ℝ}
    {N : ℕ → Ω → ℕ} {N' : ℕ → Ω' → ℕ} {ω : Ω} {ω' : Ω'}
    (hN : ∀ k < ℓ, N k ω = N' k ω') (hU : ∀ k < ℓ, U k ω = U' k ω') :
    geigerMinMarker ℓ U N ω = geigerMinMarker ℓ U' N' ω' := by
  rw [geigerMinMarker_def, geigerMinMarker_def]
  refine Finset.inf_congr rfl fun k hk ↦ ?_
  have hk' : k < ℓ := Finset.mem_range.mp hk
  rw [hN k hk', hU k hk']

@[simp, grind =]
theorem geigerMinMarker_zero {Ω : Type*} (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) :
    geigerMinMarker 0 U N ω = ⊤ := by
  simp [geigerMinMarker_def]

/-- Inductive step of `Papers.arxiv_2309_05998.geigerMinMarker` at `ℓ + 1`. -/
theorem geigerMinMarker_succ {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) :
    geigerMinMarker (ℓ + 1) U N ω =
      (if 0 < N ℓ ω then (U ℓ ω : EReal) else ⊤) ⊓ geigerMinMarker ℓ U N ω := by
  rw [geigerMinMarker_def, Finset.range_add_one, Finset.inf_insert, geigerMinMarker_def]

@[simp, grind =]
theorem le_geigerMinMarker_iff {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω)
    (a : EReal) :
    a ≤ geigerMinMarker ℓ U N ω ↔ ∀ k < ℓ, 0 < N k ω → a ≤ (U k ω : EReal) := by
  rw [geigerMinMarker_def, Finset.le_inf_iff]
  refine ⟨fun h k hk hpos ↦ ?_, fun h k hk ↦ ?_⟩
  · have h1 := h k (Finset.mem_range.mpr hk)
    simpa [hpos] using h1
  · split_ifs with hpos
    · exact h k (Finset.mem_range.mp hk) hpos
    · exact le_top

/-- Real lower-bound characterization of `Papers.arxiv_2309_05998.geigerMinMarker`. -/
@[grind =]
theorem coe_le_geigerMinMarker_iff {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω)
    (s : ℝ) :
    (s : EReal) ≤ geigerMinMarker ℓ U N ω ↔ ∀ k < ℓ, 0 < N k ω → s ≤ U k ω := by
  simp only [le_geigerMinMarker_iff, EReal.coe_le_coe_iff]

/-- Every active marker `U k ω` (`k < ℓ`, `0 < N k ω`) bounds `geigerMinMarker` from above. -/
theorem geigerMinMarker_le_of_pos {Ω : Type*} {ℓ : ℕ} (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ)
    {ω : Ω} {k : ℕ} (hk : k < ℓ) (hpos : 0 < N k ω) :
    geigerMinMarker ℓ U N ω ≤ (U k ω : EReal) := by
  rw [geigerMinMarker_def]
  have hle := Finset.inf_le
    (f := fun j ↦ if 0 < N j ω then (U j ω : EReal) else ⊤) (Finset.mem_range.mpr hk)
  simpa [hpos] using hle

@[simp, grind =]
theorem geigerMinMarker_eq_top_iff {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) :
    geigerMinMarker ℓ U N ω = ⊤ ↔ ∑ k ∈ Finset.range ℓ, N k ω = 0 := by
  rw [geigerMinMarker_def, Finset.inf_eq_top_iff, Finset.sum_eq_zero_iff]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have h1 := h k hk
    split_ifs at h1 with hpos
    · exact (EReal.coe_ne_top _ h1).elim
    · exact Nat.eq_zero_of_not_pos hpos
  · simp [h k hk]

/-- `Papers.arxiv_2309_05998.geigerMinMarker` is always strictly greater than `⊥`. -/
theorem bot_lt_geigerMinMarker {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) :
    ⊥ < geigerMinMarker ℓ U N ω := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [geigerMinMarker_succ, lt_inf_iff]
    refine ⟨?_, ih⟩
    split_ifs
    · exact EReal.bot_lt_coe _
    · exact bot_lt_top

/-- `Papers.arxiv_2309_05998.geigerMinMarker` never equals `⊥`. -/
theorem geigerMinMarker_ne_bot {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) :
    geigerMinMarker ℓ U N ω ≠ ⊥ :=
  (bot_lt_geigerMinMarker ℓ U N ω).ne'

/-- When `0 < ∑ k ∈ Finset.range ℓ, N k ω`, `geigerMinMarker` is strictly below `⊤`. -/
theorem geigerMinMarker_lt_top_of_sum_pos {Ω : Type*} {ℓ : ℕ} (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ)
    {ω : Ω} (hpos : 0 < ∑ k ∈ Finset.range ℓ, N k ω) :
    geigerMinMarker ℓ U N ω < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ hpos.ne' ((geigerMinMarker_eq_top_iff ℓ U N ω).mp htop)

/-- Strict upper-bound characterization of `geigerMinMarker` below `⊤`. -/
theorem geigerMinMarker_lt_iff {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω)
    {a : EReal} (ha : a < ⊤) :
    geigerMinMarker ℓ U N ω < a ↔ ∃ k < ℓ, 0 < N k ω ∧ (U k ω : EReal) < a := by
  refine ⟨fun hlt ↦ ?_, fun ⟨k, hk, hpos, hka⟩ ↦
    (geigerMinMarker_le_of_pos U N hk hpos).trans_lt hka⟩
  have hne_top : geigerMinMarker ℓ U N ω ≠ ⊤ := (hlt.trans ha).ne
  have hsum_pos : 0 < ∑ k ∈ Finset.range ℓ, N k ω :=
    Nat.pos_of_ne_zero ((geigerMinMarker_eq_top_iff ℓ U N ω).not.mp hne_top)
  let act : Finset ℕ := (Finset.range ℓ).filter fun k ↦ 0 < N k ω
  have hact : act.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∑ k ∈ Finset.range ℓ, N k ω = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      by_contra hnpos
      have hmem : k ∈ act := Finset.mem_filter.mpr ⟨hk, Nat.pos_of_ne_zero hnpos⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty k hmem
    exact hsum_pos.ne' hzero
  have heq_inf' : geigerMinMarker ℓ U N ω = act.inf' hact fun k ↦ (U k ω : EReal) := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' hact _ fun k hk ↦ ?_
      have hkf := Finset.mem_filter.mp hk
      exact geigerMinMarker_le_of_pos U N (Finset.mem_range.mp hkf.1) hkf.2
    · rw [le_geigerMinMarker_iff]
      intro k hk hpos
      exact Finset.inf'_le (fun j ↦ (U j ω : EReal))
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hpos⟩)
  obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' hact fun k ↦ (U k ω : EReal)
  have hkf := Finset.mem_filter.mp hk
  refine ⟨k, Finset.mem_range.mp hkf.1, hkf.2, ?_⟩
  rwa [← hmin, ← heq_inf']

@[simp, grind =]
theorem geigerMinMarker_lt_coe_iff {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω)
    (s : ℝ) :
    geigerMinMarker ℓ U N ω < (s : EReal) ↔ ∃ k < ℓ, 0 < N k ω ∧ U k ω < s := by
  simpa only [EReal.coe_lt_coe_iff] using
    geigerMinMarker_lt_iff ℓ U N ω (EReal.coe_lt_top s)

/-- Measurability of `Papers.arxiv_2309_05998.geigerMinMarker`. -/
@[fun_prop]
theorem measurable_geigerMinMarker {Ω : Type*} [MeasurableSpace Ω] (ℓ : ℕ) {U : ℕ → Ω → ℝ}
    {N : ℕ → Ω → ℕ} (hU : ∀ k ∈ Finset.range ℓ, Measurable (U k))
    (hN : ∀ k ∈ Finset.range ℓ, Measurable (N k)) :
    Measurable (geigerMinMarker ℓ U N) := by
  induction ℓ with
  | zero =>
    rw [show geigerMinMarker 0 U N = fun _ ↦ ⊤ from funext (geigerMinMarker_zero U N)]
    exact measurable_const
  | succ ℓ ih =>
    have hU' : ∀ k ∈ Finset.range ℓ, Measurable (U k) :=
      fun k hk ↦ hU k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have hN' : ∀ k ∈ Finset.range ℓ, Measurable (N k) :=
      fun k hk ↦ hN k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have hℓ_mem : ℓ ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self ℓ)
    have hterm : Measurable fun ω ↦ if 0 < N ℓ ω then (U ℓ ω : EReal) else ⊤ :=
      Measurable.ite ((hN ℓ hℓ_mem) measurableSet_Ioi)
        (hU ℓ hℓ_mem).coe_real_ereal measurable_const
    have hrec : geigerMinMarker (ℓ + 1) U N =
        fun ω ↦ if (if 0 < N ℓ ω then (U ℓ ω : EReal) else ⊤) ≤ geigerMinMarker ℓ U N ω then
          (if 0 < N ℓ ω then (U ℓ ω : EReal) else ⊤) else geigerMinMarker ℓ U N ω := by
      ext ω
      rw [geigerMinMarker_succ, min_def]
    rw [hrec]
    exact Measurable.ite (measurableSet_le hterm (ih hU' hN')) hterm (ih hU' hN')

end GeigerMinMarker

section GeigerLeftCountAndArgmin

/-- Number of indices `k < ℓ` whose marker `(U k ω : EReal)` lies strictly below
`geigerMinMarker ℓ U N ω`. -/
def geigerLeftCount {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) : ℕ :=
  ((Finset.range ℓ).filter fun k ↦ (U k ω : EReal) < geigerMinMarker ℓ U N ω).card

/-- Definitional unfolding of `Papers.arxiv_2309_05998.geigerLeftCount`. -/
theorem geigerLeftCount_def {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) :
    geigerLeftCount ℓ U N ω =
      ((Finset.range ℓ).filter fun k ↦ (U k ω : EReal) < geigerMinMarker ℓ U N ω).card := by rfl

/-- Pointwise congruence for `Papers.arxiv_2309_05998.geigerLeftCount` on `k < ℓ`. -/
theorem geigerLeftCount_congr {Ω Ω' : Type*} {ℓ : ℕ} {U : ℕ → Ω → ℝ} {U' : ℕ → Ω' → ℝ}
    {N : ℕ → Ω → ℕ} {N' : ℕ → Ω' → ℕ} {ω : Ω} {ω' : Ω'}
    (hN : ∀ k < ℓ, N k ω = N' k ω') (hU : ∀ k < ℓ, U k ω = U' k ω') :
    geigerLeftCount ℓ U N ω = geigerLeftCount ℓ U' N' ω' := by
  have hmin : geigerMinMarker ℓ U N ω = geigerMinMarker ℓ U' N' ω' :=
    geigerMinMarker_congr hN hU
  rw [geigerLeftCount_def, geigerLeftCount_def]
  congr 1
  refine Finset.filter_congr fun k hk ↦ ?_
  rw [hU k (Finset.mem_range.mp hk), hmin]

@[simp, grind =]
theorem geigerLeftCount_zero {Ω : Type*} (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) :
    geigerLeftCount 0 U N ω = 0 := by
  simp [geigerLeftCount_def]

/-- `Papers.arxiv_2309_05998.geigerLeftCount` is bounded above by `ℓ`. -/
theorem geigerLeftCount_le {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) :
    geigerLeftCount ℓ U N ω ≤ ℓ := by
  rw [geigerLeftCount_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma geigerCand_nonempty_of_sum_pos {Ω : Type*} {ℓ : ℕ} (U : ℕ → Ω → ℝ)
    (N : ℕ → Ω → ℕ) {ω : Ω} (hpos : 0 < ∑ i ∈ Finset.range ℓ, N i ω) :
    ((Finset.range ℓ).filter fun c ↦
      0 < N c ω ∧ (U c ω : EReal) = geigerMinMarker ℓ U N ω).Nonempty := by
  let act : Finset ℕ := (Finset.range ℓ).filter fun c ↦ 0 < N c ω
  have hact : act.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∑ i ∈ Finset.range ℓ, N i ω = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      by_contra hnpos
      have hmem : i ∈ act := Finset.mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero hnpos⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty i hmem
    exact hpos.ne' hzero
  have heq_inf' : geigerMinMarker ℓ U N ω = act.inf' hact fun c ↦ (U c ω : EReal) := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' hact _ fun c hc ↦ ?_
      have hcf := Finset.mem_filter.mp hc
      exact geigerMinMarker_le_of_pos U N (Finset.mem_range.mp hcf.1) hcf.2
    · rw [le_geigerMinMarker_iff]
      intro c hc hposc
      exact Finset.inf'_le (fun j ↦ (U j ω : EReal))
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hposc⟩)
  obtain ⟨c, hc, hmin⟩ := Finset.exists_mem_eq_inf' hact fun c ↦ (U c ω : EReal)
  have hcf := Finset.mem_filter.mp hc
  exact ⟨c, Finset.mem_filter.mpr ⟨hcf.1, hcf.2, hmin.symm.trans heq_inf'.symm⟩⟩

/-- When `0 < ∑ k ∈ Finset.range ℓ, N k ω`, `geigerLeftCount` is strictly less than `ℓ`. -/
theorem geigerLeftCount_lt_of_sum_pos {Ω : Type*} {ℓ : ℕ} (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ)
    {ω : Ω} (hpos : 0 < ∑ k ∈ Finset.range ℓ, N k ω) :
    geigerLeftCount ℓ U N ω < ℓ := by
  obtain ⟨k₀, hk₀⟩ := geigerCand_nonempty_of_sum_pos U N hpos
  have hkf := Finset.mem_filter.mp hk₀
  rw [geigerLeftCount_def]
  have hsub : (Finset.range ℓ).filter (fun k ↦ (U k ω : EReal) < geigerMinMarker ℓ U N ω) ⊂
      Finset.range ℓ := by
    refine ⟨Finset.filter_subset _ _, fun hsup ↦ ?_⟩
    have hmem := Finset.mem_filter.mp (hsup hkf.1)
    exact hmem.2.ne hkf.2.2
  simpa using Finset.card_lt_card hsub

/-- When `U · ω` is injective on `Finset.range ℓ`, `geigerLeftCount` equals the cardinality of the
set of marker values `{U k ω | k < ℓ, (U k ω : EReal) < geigerMinMarker ℓ U N ω}`. -/
theorem geigerLeftCount_eq_card_image {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ)
    {ω : Ω} (hinj : Set.InjOn (fun k ↦ U k ω) (Finset.range ℓ)) :
    geigerLeftCount ℓ U N ω =
      (((Finset.range ℓ).filter fun k ↦ (U k ω : EReal) < geigerMinMarker ℓ U N ω).image
        fun k ↦ U k ω).card := by
  rw [geigerLeftCount_def, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]

/-- Measurability of `Papers.arxiv_2309_05998.geigerLeftCount`. -/
@[fun_prop]
theorem measurable_geigerLeftCount {Ω : Type*} [MeasurableSpace Ω] (ℓ : ℕ) {U : ℕ → Ω → ℝ}
    {N : ℕ → Ω → ℕ} (hU : ∀ k ∈ Finset.range ℓ, Measurable (U k))
    (hN : ∀ k ∈ Finset.range ℓ, Measurable (N k)) :
    Measurable (geigerLeftCount ℓ U N) := by
  have heq : geigerLeftCount ℓ U N =
      fun ω ↦ ∑ k ∈ Finset.range ℓ, if (U k ω : EReal) < geigerMinMarker ℓ U N ω then 1 else 0 := by
    ext ω
    rw [geigerLeftCount_def, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum _ fun k hk ↦ ?_
  exact Measurable.ite
    (measurableSet_lt (hU k hk).coe_real_ereal (measurable_geigerMinMarker ℓ hU hN))
    measurable_const measurable_const

/-- Deterministic first index `c < ℓ` with `0 < N c ω` achieving `geigerMinMarker ℓ U N ω` when
`0 < ∑ i ∈ Finset.range ℓ, N i ω`, and `ℓ` otherwise. -/
def geigerArgmin {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) : ℕ :=
  if hcand : ((Finset.range ℓ).filter fun c ↦
      0 < N c ω ∧ (U c ω : EReal) = geigerMinMarker ℓ U N ω).Nonempty then
    ((Finset.range ℓ).filter fun c ↦
      0 < N c ω ∧ (U c ω : EReal) = geigerMinMarker ℓ U N ω).min' hcand
  else ℓ

/-- Definitional unfolding of `Papers.arxiv_2309_05998.geigerArgmin`. -/
theorem geigerArgmin_def {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) :
    geigerArgmin ℓ U N ω =
      if hcand : ((Finset.range ℓ).filter fun c ↦
          0 < N c ω ∧ (U c ω : EReal) = geigerMinMarker ℓ U N ω).Nonempty then
        ((Finset.range ℓ).filter fun c ↦
          0 < N c ω ∧ (U c ω : EReal) = geigerMinMarker ℓ U N ω).min' hcand
      else ℓ := by rfl

/-- Pointwise congruence for `Papers.arxiv_2309_05998.geigerArgmin` on `i < ℓ`. -/
theorem geigerArgmin_congr {Ω Ω' : Type*} {ℓ : ℕ} {U : ℕ → Ω → ℝ} {U' : ℕ → Ω' → ℝ}
    {N : ℕ → Ω → ℕ} {N' : ℕ → Ω' → ℕ} {ω : Ω} {ω' : Ω'}
    (hN : ∀ i < ℓ, N i ω = N' i ω') (hU : ∀ i < ℓ, U i ω = U' i ω') :
    geigerArgmin ℓ U N ω = geigerArgmin ℓ U' N' ω' := by
  have hmin : geigerMinMarker ℓ U N ω = geigerMinMarker ℓ U' N' ω' :=
    geigerMinMarker_congr hN hU
  have hcand :
      ((Finset.range ℓ).filter fun c ↦
        0 < N c ω ∧ (U c ω : EReal) = geigerMinMarker ℓ U N ω) =
      ((Finset.range ℓ).filter fun c ↦
        0 < N' c ω' ∧ (U' c ω' : EReal) = geigerMinMarker ℓ U' N' ω') := by
    refine Finset.filter_congr fun c hc ↦ ?_
    have hc' : c < ℓ := Finset.mem_range.mp hc
    rw [hN c hc', hU c hc', hmin]
  simp only [geigerArgmin_def, hcand]

/-- When all counts `N i ω` for `i < ℓ` vanish, `geigerArgmin ℓ U N ω` returns `ℓ`. -/
theorem geigerArgmin_eq_self_of_sum_eq_zero {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ)
    (N : ℕ → Ω → ℕ) {ω : Ω} (hzero : ∑ i ∈ Finset.range ℓ, N i ω = 0) :
    geigerArgmin ℓ U N ω = ℓ := by
  have hemp : ¬ ((Finset.range ℓ).filter fun c ↦
      0 < N c ω ∧ (U c ω : EReal) = geigerMinMarker ℓ U N ω).Nonempty := by
    rintro ⟨c, hc⟩
    have hcf := Finset.mem_filter.mp hc
    have h0 : N c ω = 0 := (Finset.sum_eq_zero_iff.mp hzero) c hcf.1
    exact hcf.2.1.ne' h0
  simp [geigerArgmin_def, hemp]

@[simp, grind =]
theorem geigerArgmin_zero {Ω : Type*} (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) :
    geigerArgmin 0 U N ω = 0 :=
  geigerArgmin_eq_self_of_sum_eq_zero 0 U N (by simp)

/-- When `0 < ∑ i ∈ Finset.range ℓ, N i ω`, `geigerArgmin ℓ U N ω` lies strictly below `ℓ`. -/
theorem geigerArgmin_lt {Ω : Type*} {ℓ : ℕ} (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) {ω : Ω}
    (hpos : 0 < ∑ i ∈ Finset.range ℓ, N i ω) :
    geigerArgmin ℓ U N ω < ℓ := by
  have hcand := geigerCand_nonempty_of_sum_pos U N hpos
  rw [geigerArgmin_def]
  split_ifs
  exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hcand)).1

/-- When `0 < ∑ i ∈ Finset.range ℓ, N i ω`, the selected index `geigerArgmin ℓ U N ω` is active. -/
theorem pos_apply_geigerArgmin {Ω : Type*} {ℓ : ℕ} (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) {ω : Ω}
    (hpos : 0 < ∑ i ∈ Finset.range ℓ, N i ω) :
    0 < N (geigerArgmin ℓ U N ω) ω := by
  have hcand := geigerCand_nonempty_of_sum_pos U N hpos
  rw [geigerArgmin_def]
  split_ifs
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hcand)).2.1

/-- When `0 < ∑ i ∈ Finset.range ℓ, N i ω`, `U (geigerArgmin ℓ U N ω) ω` attains
`geigerMinMarker ℓ U N ω`. -/
theorem coe_apply_geigerArgmin_eq {Ω : Type*} {ℓ : ℕ} (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) {ω : Ω}
    (hpos : 0 < ∑ i ∈ Finset.range ℓ, N i ω) :
    (U (geigerArgmin ℓ U N ω) ω : EReal) = geigerMinMarker ℓ U N ω := by
  have hcand := geigerCand_nonempty_of_sum_pos U N hpos
  rw [geigerArgmin_def]
  split_ifs
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hcand)).2.2

/-- When `0 < ∑ i ∈ Finset.range ℓ, N i ω`, `geigerLeftCount` counts indices `k < ℓ` with
`U k ω < U (geigerArgmin ℓ U N ω) ω`. -/
theorem geigerLeftCount_eq_card_filter_lt_geigerArgmin {Ω : Type*} (ℓ : ℕ) (U : ℕ → Ω → ℝ)
    (N : ℕ → Ω → ℕ) {ω : Ω} (hpos : 0 < ∑ i ∈ Finset.range ℓ, N i ω) :
    geigerLeftCount ℓ U N ω =
      ((Finset.range ℓ).filter fun k ↦ U k ω < U (geigerArgmin ℓ U N ω) ω).card := by
  simp only [geigerLeftCount_def, ← coe_apply_geigerArgmin_eq U N hpos, EReal.coe_lt_coe_iff]

/-- Order characterization of `geigerArgmin ℓ U N ω = c₀` for `c₀ < ℓ`. -/
theorem geigerArgmin_eq_iff {Ω : Type*} {ℓ : ℕ} (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω)
    {c₀ : ℕ} (hc₀ : c₀ < ℓ) :
    geigerArgmin ℓ U N ω = c₀ ↔
      0 < N c₀ ω ∧
      (∀ i < ℓ, 0 < N i ω → U c₀ ω ≤ U i ω) ∧
      (∀ i < c₀, 0 < N i ω → U c₀ ω < U i ω) := by
  let cand : Finset ℕ := (Finset.range ℓ).filter fun c ↦
    0 < N c ω ∧ (U c ω : EReal) = geigerMinMarker ℓ U N ω
  constructor
  · intro heq
    rw [geigerArgmin_def] at heq
    split_ifs at heq with hcand
    · have hmem := Finset.mem_filter.mp (heq ▸ Finset.min'_mem cand hcand)
      refine ⟨hmem.2.1, fun i hi hposi ↦ ?_, fun i hi hposi ↦ ?_⟩
      · rw [← EReal.coe_le_coe_iff, hmem.2.2]
        exact geigerMinMarker_le_of_pos U N hi hposi
      · refine lt_of_le_of_ne ?_ fun hEq ↦ ?_
        · rw [← EReal.coe_le_coe_iff, hmem.2.2]
          exact geigerMinMarker_le_of_pos U N (hi.trans hc₀) hposi
        · have hicand : i ∈ cand := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (hi.trans hc₀), hposi,
              (congrArg Real.toEReal hEq).symm.trans hmem.2.2⟩
          have hmin := Finset.min'_le cand i hicand
          rw [heq] at hmin
          exact hi.not_ge hmin
    · exact (hc₀.ne heq.symm).elim
  · rintro ⟨hpos₀, hle, hlt⟩
    have hmin_eq : (U c₀ ω : EReal) = geigerMinMarker ℓ U N ω :=
      le_antisymm ((coe_le_geigerMinMarker_iff ℓ U N ω (U c₀ ω)).mpr hle)
        (geigerMinMarker_le_of_pos U N hc₀ hpos₀)
    have hc₀_mem : c₀ ∈ cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc₀, hpos₀, hmin_eq⟩
    rw [geigerArgmin_def]
    split_ifs with hcand
    · refine le_antisymm (Finset.min'_le cand c₀ hc₀_mem) ?_
      refine Finset.le_min' cand _ c₀ fun i hi ↦ ?_
      by_contra hnot
      have hic₀ : i < c₀ := lt_of_not_ge hnot
      have hif := Finset.mem_filter.mp hi
      have hEq : U c₀ ω = U i ω := EReal.coe_injective (hmin_eq.trans hif.2.2.symm)
      exact (hlt i hic₀ hif.2.1).ne hEq
    · exact (hcand ⟨c₀, hc₀_mem⟩).elim

/-- Simplified characterization of `geigerArgmin ℓ U N ω = c₀` when `U · ω` is injective on
`Finset.range ℓ`. -/
theorem geigerArgmin_eq_iff_of_injOn {Ω : Type*} {ℓ : ℕ} (U : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ)
    {ω : Ω} (hinj : Set.InjOn (fun i ↦ U i ω) (Finset.range ℓ)) {c₀ : ℕ} (hc₀ : c₀ < ℓ) :
    geigerArgmin ℓ U N ω = c₀ ↔
      0 < N c₀ ω ∧ ∀ i ∈ (Finset.range ℓ).erase c₀, 0 < N i ω → U c₀ ω < U i ω := by
  rw [geigerArgmin_eq_iff U N ω hc₀]
  refine ⟨fun ⟨h0, hle, _⟩ ↦ ⟨h0, fun i hi hposi ↦ ?_⟩, fun ⟨h0, hlt⟩ ↦ ⟨h0, fun i hi hposi ↦ ?_,
    fun i hi hposi ↦ ?_⟩⟩
  · obtain ⟨hne, hilt⟩ := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne (hle i (Finset.mem_range.mp hilt) hposi)
      (hinj.ne (Finset.mem_range.mpr hc₀) hilt hne.symm)
  · by_cases hic : i = c₀
    · subst i; exact le_rfl
    · exact (hlt i (Finset.mem_erase.mpr ⟨hic, Finset.mem_range.mpr hi⟩) hposi).le
  · exact hlt i (Finset.mem_erase.mpr ⟨hi.ne, Finset.mem_range.mpr (hi.trans hc₀)⟩) hposi

/-- When `geigerArgmin ℓ U N ω = c₀` with `c₀ < ℓ`, `geigerLeftCount` counts
`i ∈ (range ℓ).erase c₀` with `U i ω < U c₀ ω`. -/
theorem geigerLeftCount_eq_card_erase_filter_lt {Ω : Type*} {ℓ : ℕ} (U : ℕ → Ω → ℝ)
    (N : ℕ → Ω → ℕ) {ω : Ω} {c₀ : ℕ} (hc₀ : c₀ < ℓ) (harg : geigerArgmin ℓ U N ω = c₀) :
    geigerLeftCount ℓ U N ω =
      (((Finset.range ℓ).erase c₀).filter fun i ↦ U i ω < U c₀ ω).card := by
  have hpos : 0 < ∑ i ∈ Finset.range ℓ, N i ω := by
    by_contra hnot
    have h0 : ∑ i ∈ Finset.range ℓ, N i ω = 0 := Nat.eq_zero_of_not_pos hnot
    exact hc₀.ne (harg.symm.trans (geigerArgmin_eq_self_of_sum_eq_zero ℓ U N h0))
  rw [geigerLeftCount_eq_card_filter_lt_geigerArgmin ℓ U N hpos, harg]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨⟨fun heq ↦ by subst i; exact hlt.false, hi⟩, hlt⟩,
    fun ⟨⟨_, hi⟩, hlt⟩ ↦ ⟨hi, hlt⟩⟩

/-- Measurability of `Papers.arxiv_2309_05998.geigerArgmin`. -/
@[fun_prop]
theorem measurable_geigerArgmin {Ω : Type*} [MeasurableSpace Ω] (ℓ : ℕ) {U : ℕ → Ω → ℝ}
    {N : ℕ → Ω → ℕ} (hU : ∀ k ∈ Finset.range ℓ, Measurable (U k))
    (hN : ∀ k ∈ Finset.range ℓ, Measurable (N k)) :
    Measurable (geigerArgmin ℓ U N) := by
  refine measurable_to_countable' fun c₀ ↦ ?_
  by_cases hc₀ : c₀ < ℓ
  · have hc₀_mem : c₀ ∈ Finset.range ℓ := Finset.mem_range.mpr hc₀
    have hpre : geigerArgmin ℓ U N ⁻¹' {c₀} =
        {ω | 0 < N c₀ ω} ∩
          (⋂ i ∈ Finset.range ℓ, {ω | N i ω = 0} ∪ {ω | U c₀ ω ≤ U i ω}) ∩
          (⋂ i ∈ Finset.range c₀, {ω | N i ω = 0} ∪ {ω | U c₀ ω < U i ω}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, geigerArgmin_eq_iff U N ω hc₀,
        Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_union, Set.mem_ofPred_eq]
      refine ⟨fun ⟨h0, hle, hlt⟩ ↦ ⟨⟨h0, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩,
        fun ⟨⟨h0, hle⟩, hlt⟩ ↦ ⟨h0, fun i hi hposi ↦ ?_, fun i hi hposi ↦ ?_⟩⟩
      · rcases Nat.eq_zero_or_pos (N i ω) with hzi | hposi
        · exact Or.inl hzi
        · exact Or.inr (hle i hi hposi)
      · rcases Nat.eq_zero_or_pos (N i ω) with hzi | hposi
        · exact Or.inl hzi
        · exact Or.inr (hlt i hi hposi)
      · exact (hle i hi).resolve_left hposi.ne'
      · exact (hlt i hi).resolve_left hposi.ne'
    rw [hpre]
    refine (((hN c₀ hc₀_mem) measurableSet_Ioi).inter ?_).inter ?_
    · refine Finset.measurableSet_biInter _ fun i hi ↦ ?_
      exact ((hN i hi) (measurableSet_singleton 0)).union
        (measurableSet_le (hU c₀ hc₀_mem) (hU i hi))
    · refine Finset.measurableSet_biInter _ fun i hi ↦ ?_
      have hi' : i ∈ Finset.range ℓ :=
        Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans hc₀)
      exact ((hN i hi') (measurableSet_singleton 0)).union
        (measurableSet_lt (hU c₀ hc₀_mem) (hU i hi'))
  · by_cases heqℓ : c₀ = ℓ
    · subst c₀
      have hpre : geigerArgmin ℓ U N ⁻¹' {ℓ} = {ω | ∑ i ∈ Finset.range ℓ, N i ω = 0} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        refine ⟨fun harg ↦ ?_, geigerArgmin_eq_self_of_sum_eq_zero ℓ U N⟩
        by_contra hnpos
        exact (geigerArgmin_lt U N (Nat.pos_of_ne_zero hnpos)).ne harg
      rw [hpre]
      exact (Finset.measurable_sum _ fun i hi ↦ hN i hi) (measurableSet_singleton 0)
    · have hpre : geigerArgmin ℓ U N ⁻¹' {c₀} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro harg
        rcases Nat.eq_zero_or_pos (∑ i ∈ Finset.range ℓ, N i ω) with h0 | hpos
        · exact heqℓ (harg.symm.trans (geigerArgmin_eq_self_of_sum_eq_zero ℓ U N h0))
        · exact hc₀ (harg ▸ geigerArgmin_lt U N hpos)
      rw [hpre]
      exact MeasurableSet.empty

end GeigerLeftCountAndArgmin

section GeigerLaws

private lemma integral_pow_mul_one_sub_pow (k m : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ k * (1 - u) ^ m =
      (Nat.factorial k * Nat.factorial m : ℝ) / Nat.factorial (k + m + 1) := by
  induction m generalizing k with
  | zero =>
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      Nat.factorial_zero, Nat.cast_one, add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    field_simp [hk_ne, hfac_ne]
  | succ m ih =>
    have hderiv_u : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (m + 1))
          (-((m + 1 : ℝ) * (1 - x) ^ m)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      convert (h1.pow (m + 1)) using 1
      push_cast
      ring
    have hderiv_v : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (k + 1) / ((k : ℝ) + 1)) (x ^ k) x := fun x _ ↦ by
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h1 := (hasDerivAt_pow (k + 1) x).div_const ((k : ℝ) + 1)
      convert h1 using 1
      push_cast
      field_simp [hk_ne]
    have hint_u' : IntervalIntegrable
        (fun x : ℝ ↦ -((m + 1 : ℝ) * (1 - x) ^ m)) volume 0 1 :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow m)).neg.intervalIntegrable
        0 1
    have hint_v' : IntervalIntegrable (fun x : ℝ ↦ x ^ k) volume 0 1 :=
      (continuous_pow k).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hderiv_u hderiv_v hint_u' hint_v'
    have hrewrite1 : (∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ (m + 1)) =
        ∫ x in (0 : ℝ)..1, (1 - x) ^ (m + 1) * x ^ k := by
      refine intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    have hrewrite2 :
        (∫ x in (0 : ℝ)..1, -((m + 1 : ℝ) * (1 - x) ^ m) * (x ^ (k + 1) / ((k : ℝ) + 1))) =
        -(((m : ℝ) + 1) / ((k : ℝ) + 1)) *
          ∫ x in (0 : ℝ)..1, x ^ (k + 1) * (1 - x) ^ m := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    rw [hrewrite1, hibp, hrewrite2]
    have hbnd : (1 - (1 : ℝ)) ^ (m + 1) * ((1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) -
        (1 - (0 : ℝ)) ^ (m + 1) * ((0 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero m), zero_pow (Nat.succ_ne_zero k)]
    rw [hbnd, zero_sub, neg_mul, neg_neg, ih (k + 1)]
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hidx : k + 1 + m + 1 = k + (m + 1) + 1 := by omega
    rw [hidx]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hk_ne]

private lemma choose_mul_factorial_div {ℓ k : ℕ} (hk : k < ℓ) :
    ((Nat.choose (ℓ - 1) k : ℝ) *
      ((Nat.factorial k * Nat.factorial (ℓ - 1 - k) : ℝ) / Nat.factorial ℓ)) = (ℓ : ℝ)⁻¹ := by
  have hk_le : k ≤ ℓ - 1 := Nat.le_pred_of_lt hk
  have hℓ_pos : 0 < ℓ := Nat.zero_lt_of_lt hk
  have hcomb : (Nat.choose (ℓ - 1) k : ℝ) * (Nat.factorial k : ℝ) *
      (Nat.factorial (ℓ - 1 - k) : ℝ) = (Nat.factorial (ℓ - 1) : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
  have hfac : (Nat.factorial ℓ : ℝ) = (ℓ : ℝ) * (Nat.factorial (ℓ - 1) : ℝ) := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hℓ_pos, Nat.factorial_succ]
    simp [Nat.sub_add_cancel hℓ_pos]
  have hfac_ne : (Nat.factorial (ℓ - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_pos.ne'
  rw [hfac]
  calc
    (Nat.choose (ℓ - 1) k : ℝ) *
        ((Nat.factorial k * Nat.factorial (ℓ - 1 - k) : ℝ) /
          ((ℓ : ℝ) * (Nat.factorial (ℓ - 1) : ℝ)))
      = ((Nat.choose (ℓ - 1) k : ℝ) * (Nat.factorial k : ℝ) *
          (Nat.factorial (ℓ - 1 - k) : ℝ)) / ((ℓ : ℝ) * (Nat.factorial (ℓ - 1) : ℝ)) := by ring
    _ = (Nat.factorial (ℓ - 1) : ℝ) / ((ℓ : ℝ) * (Nat.factorial (ℓ - 1) : ℝ)) := by rw [hcomb]
    _ = (ℓ : ℝ)⁻¹ := by field_simp [hfac_ne, hℓ_ne]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma measure_uniform_lt_and_gt_eq {ℓ c₀ k : ℕ} (hc₀ : c₀ < ℓ)
    {S : Finset ℕ} (hS : S ∈ ((Finset.range ℓ).erase c₀).powersetCard k)
    {U : ℕ → Ω → ℝ} (hU_ind : iIndepFun U P) (hU_meas : ∀ i, Measurable (U i))
    (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P) :
    P {ω | (∀ i ∈ S, U i ω < U c₀ ω) ∧ (∀ i ∈ ((Finset.range ℓ).erase c₀) \ S, U c₀ ω < U i ω)} =
      ENNReal.ofReal
        ((Nat.factorial k * Nat.factorial (ℓ - 1 - k) : ℝ) / Nat.factorial ℓ) := by
  have hprob : IsProbabilityMeasure P := hU_ind.isProbabilityMeasure
  let R₀ : Finset ℕ := (Finset.range ℓ).erase c₀
  have hS_sub : S ⊆ R₀ := (Finset.mem_powersetCard.mp hS).1
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hc₀_notMem : c₀ ∉ R₀ := Finset.notMem_erase c₀ _
  have hdisj : Disjoint ({c₀} : Finset ℕ) R₀ :=
    Finset.disjoint_singleton_left.mpr hc₀_notMem
  let U_other : Ω → (R₀ → ℝ) := fun ω i ↦ U i.1 ω
  have hind_pair : IndepFun (U c₀) U_other P := by
    have h1 := hU_ind.indepFun_finset {c₀} R₀ hdisj hU_meas
    exact h1.comp (measurable_pi_apply ⟨c₀, Finset.mem_singleton_self c₀⟩) measurable_id
  have hU_other_ind : iIndepFun (fun (i : R₀) ω ↦ U i.1 ω) P :=
    hU_ind.precomp Subtype.val_injective
  have hU_other_law : P.map U_other = Measure.pi (fun _ : R₀ ↦ uniformMeasure 0 1) := by
    have hmap_other :
        P.map (fun ω (i : R₀) ↦ U i.1 ω) = Measure.pi fun i : R₀ ↦ P.map (U i.1) :=
      hU_other_ind.map_fun_eq_pi_map (fun i ↦ (hU_meas i.1).aemeasurable)
    change P.map (fun ω (i : R₀) ↦ U i.1 ω) = _
    rw [hmap_other]
    congr 1
    funext i
    exact (hU_law i.1).map_eq
  let W : Set (ℝ × (R₀ → ℝ)) :=
    {p | (∀ i : R₀, i.1 ∈ S → p.2 i < p.1) ∧ (∀ i : R₀, i.1 ∉ S → p.1 < p.2 i)}
  have hW_meas : MeasurableSet W := by
    have h1 : MeasurableSet {p : ℝ × (R₀ → ℝ) | ∀ i : R₀, i.1 ∈ S → p.2 i < p.1} := by
      rw [show {p : ℝ × (R₀ → ℝ) | ∀ i : R₀, i.1 ∈ S → p.2 i < p.1} =
          ⋂ i ∈ (Finset.univ.filter fun i : R₀ ↦ i.1 ∈ S),
            {p : ℝ × (R₀ → ℝ) | p.2 i < p.1} by ext p; simp]
      exact Finset.measurableSet_biInter _ fun i _ ↦
        measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst
    have h2 : MeasurableSet {p : ℝ × (R₀ → ℝ) | ∀ i : R₀, i.1 ∉ S → p.1 < p.2 i} := by
      rw [show {p : ℝ × (R₀ → ℝ) | ∀ i : R₀, i.1 ∉ S → p.1 < p.2 i} =
          ⋂ i ∈ (Finset.univ.filter fun i : R₀ ↦ i.1 ∉ S),
            {p : ℝ × (R₀ → ℝ) | p.1 < p.2 i} by ext p; simp]
      exact Finset.measurableSet_biInter _ fun i _ ↦
        measurableSet_lt measurable_fst ((measurable_pi_apply i).comp measurable_snd)
    exact h1.inter h2
  have hpre :
      {ω | (∀ i ∈ S, U i ω < U c₀ ω) ∧ (∀ i ∈ R₀ \ S, U c₀ ω < U i ω)} =
      (fun ω ↦ (U c₀ ω, U_other ω)) ⁻¹' W := by
    ext ω
    simp only [W, U_other, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_sdiff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 i.1 hi, fun i hi ↦ h2 i.1 ⟨i.2, hi⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 ⟨i, hS_sub hi⟩ hi, fun i ⟨hiR, hiS⟩ ↦ h2 ⟨i, hiR⟩ hiS⟩⟩
  let μ₀ : Measure ℝ := uniformMeasure 0 1
  let πR : Measure (R₀ → ℝ) := Measure.pi (fun _ : R₀ ↦ uniformMeasure 0 1)
  have hmap_prod :
      P.map (fun ω ↦ (U c₀ ω, fun (i : R₀) ↦ U i.1 ω)) = μ₀.prod πR := by
    have hmp_pair := hind_pair.map_prod_eq_prod_map_map (hU_meas c₀).aemeasurable
      (measurable_pi_iff.mpr fun (i : R₀) ↦ hU_meas i.1).aemeasurable
    rw [hmp_pair, (hU_law c₀).map_eq, hU_other_law]
  have hcard_in : (Finset.univ.filter fun i : R₀ ↦ i.1 ∈ S).card = k := by
    rw [← hS_card]
    refine Finset.card_bij (fun (i : R₀) _ ↦ i.1) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hS_sub hx⟩, ?_, rfl⟩)
    simp [hx]
  have hcard_out : (Finset.univ.filter fun i : R₀ ↦ i.1 ∉ S).card = ℓ - 1 - k := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset R₀))
      (p := fun i : R₀ ↦ i.1 ∈ S)
    rw [hcard_in, Finset.card_univ, Fintype.card_coe] at hpart
    have hR₀_card : R₀.card = ℓ - 1 := by
      simp [R₀, Finset.card_erase_of_mem (Finset.mem_range.mpr hc₀)]
    omega
  have hslice : ∀ u ∈ Ioc (0 : ℝ) 1,
      πR (Prod.mk u ⁻¹' W) = ENNReal.ofReal (u ^ k * (1 - u) ^ (ℓ - 1 - k)) := by
    intro u hu
    have hrect : Prod.mk u ⁻¹' W =
        Set.univ.pi fun i : R₀ ↦ if i.1 ∈ S then Iio u else Ioi u := by
      ext z
      simp only [W, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
      · split_ifs with hi
        · exact h1 i hi
        · exact h2 i hi
      · simpa [hi] using h i
      · simpa [hi] using h i
    rw [hrect, Measure.pi_pi]
    have hcoord : ∀ i : R₀,
        μ₀ (if i.1 ∈ S then Iio u else Ioi u) =
          ENNReal.ofReal (if i.1 ∈ S then u else 1 - u) := by
      intro i
      split_ifs with hi
      · rw [uniformMeasure_Iio zero_lt_one hu.2]
        simp
      · have hinter : Ioi u ∩ Ioc (0 : ℝ) 1 = Ioc u 1 := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hu.1.trans h1, h2⟩⟩
        rw [uniformMeasure_apply, hinter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
          inv_one, one_mul]
    change ∏ i : R₀, μ₀ (if i.1 ∈ S then Iio u else Ioi u) = _
    simp_rw [hcoord]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by
      split_ifs <;> linarith [hu.1, hu.2])]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard_in, hcard_out]
  rw [hpre]
  change P ((fun ω ↦ (U c₀ ω, fun (i : R₀) ↦ U i.1 ω)) ⁻¹' W) = _
  rw [← Measure.map_apply ((hU_meas c₀).prodMk (measurable_pi_iff.mpr fun i ↦ hU_meas i.1))
      hW_meas, hmap_prod, Measure.prod_apply hW_meas]
  have hae_slice :
      (fun u ↦ πR (Prod.mk u ⁻¹' W)) =ᵐ[μ₀]
      fun u ↦ ENNReal.ofReal (u ^ k * (1 - u) ^ (ℓ - 1 - k)) := by
    filter_upwards [ae_mem_Ioc_uniformMeasure] with u hu
    exact hslice u hu
  rw [lintegral_congr_ae hae_slice]
  have hint_on : IntegrableOn (fun u : ℝ ↦ u ^ k * (1 - u) ^ (ℓ - 1 - k)) (Ioc 0 1) :=
    ((continuous_pow k).mul ((continuous_const.sub continuous_id).pow (ℓ - 1 - k))).continuousOn
      |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hae_nn : ∀ᵐ u ∂uniformMeasure 0 1, 0 ≤ u ^ k * (1 - u) ^ (ℓ - 1 - k) := by
    filter_upwards [ae_mem_Ioc_uniformMeasure] with u hu
    exact mul_nonneg (pow_nonneg hu.1.le _) (pow_nonneg (by linarith [hu.2]) _)
  have hk_le : k ≤ ℓ - 1 := by
    have h := Finset.card_le_card hS_sub
    rw [hS_card, Finset.card_erase_of_mem (Finset.mem_range.mpr hc₀), Finset.card_range] at h
    exact h
  have hℓ_pos : 0 < ℓ := Nat.zero_lt_of_lt hc₀
  change ∫⁻ u, ENNReal.ofReal (u ^ k * (1 - u) ^ (ℓ - 1 - k)) ∂uniformMeasure 0 1 = _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_uniformMeasure hint_on) hae_nn,
    integral_uniformMeasure zero_le_one, integral_pow_mul_one_sub_pow,
    show k + (ℓ - 1 - k) + 1 = ℓ by omega]
  simp

omit [IsProbabilityMeasure P] in
/-- Enriched-block symmetry lemma for the leftmost minimal active uniform marker: for i.i.d.
enriched blocks `(X i, N i)` independent of i.i.d. `Unif[0, 1]` markers `U i`, and any
`c₀ < ℓ`, `k < ℓ`, and measurable `B`, the joint probability that `geigerArgmin ℓ U N = c₀`,
`geigerLeftCount ℓ U N = k`, and `X c₀ ∈ B` equals
`(ℓ : ℝ≥0∞)⁻¹ * (P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω ∧ X 0 ω ∈ B}`. -/
theorem measure_geigerArgmin_eq_and_geigerLeftCount_eq
    {α : Type*} [MeasurableSpace α]
    {X : ℕ → Ω → α} {N : ℕ → Ω → ℕ} {U : ℕ → Ω → ℝ}
    (hXN_ind : iIndepFun (fun k ω ↦ (X k ω, N k ω)) P)
    (hXN_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, N k ω)) (fun ω ↦ (X 0 ω, N 0 ω)) P P)
    (hU_ind : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P)
    (hXNU_ind : IndepFun (fun ω k ↦ (X k ω, N k ω)) (fun ω k ↦ U k ω) P)
    {ℓ c₀ k : ℕ} (hc₀ : c₀ < ℓ) (hk : k < ℓ) {B : Set α} (hB : MeasurableSet B) :
    P {ω | 0 < ∑ i ∈ Finset.range ℓ, N i ω ∧ geigerArgmin ℓ U N ω = c₀ ∧
        geigerLeftCount ℓ U N ω = k ∧ X c₀ ω ∈ B} =
      (ℓ : ℝ≥0∞)⁻¹ * (P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω ∧ X 0 ω ∈ B} := by
  have hprob : IsProbabilityMeasure P := hXN_ind.isProbabilityMeasure
  let XN' (m : ℕ) : Ω → α × ℕ := (hXN_id m).aemeasurable_fst.mk (fun ω ↦ (X m ω, N m ω))
  let X' (m : ℕ) (ω : Ω) : α := (XN' m ω).1
  let N' (m : ℕ) (ω : Ω) : ℕ := (XN' m ω).2
  let U' (m : ℕ) : Ω → ℝ := (hU_law m).aemeasurable.mk (U m)
  have hXN_ae : ∀ m, (fun ω ↦ (X m ω, N m ω)) =ᵐ[P] XN' m :=
    fun m ↦ (hXN_id m).aemeasurable_fst.ae_eq_mk
  have hX_ae : ∀ m, X m =ᵐ[P] X' m := fun m ↦ (hXN_ae m).mono fun _ h ↦ congrArg Prod.fst h
  have hN_ae : ∀ m, N m =ᵐ[P] N' m := fun m ↦ (hXN_ae m).mono fun _ h ↦ congrArg Prod.snd h
  have hU_ae : ∀ m, U m =ᵐ[P] U' m := fun m ↦ (hU_law m).aemeasurable.ae_eq_mk
  have hX'_meas : ∀ m, Measurable (X' m) :=
    fun m ↦ measurable_fst.comp (hXN_id m).aemeasurable_fst.measurable_mk
  have hN'_meas : ∀ m, Measurable (N' m) :=
    fun m ↦ measurable_snd.comp (hXN_id m).aemeasurable_fst.measurable_mk
  have hU'_meas : ∀ m, Measurable (U' m) :=
    fun m ↦ (hU_law m).aemeasurable.measurable_mk
  have hXN'_ind : iIndepFun XN' P := hXN_ind.congr hXN_ae
  have hXN'_id : ∀ m, IdentDistrib (XN' m) (XN' 0) P P := fun m ↦
    (IdentDistrib.of_ae_eq (hXN_id m).aemeasurable_fst.measurable_mk.aemeasurable
      (hXN_ae m).symm).trans
      ((hXN_id m).trans (IdentDistrib.of_ae_eq (hXN_id 0).aemeasurable_fst (hXN_ae 0)))
  have hU'_ind : iIndepFun U' P := hU_ind.congr hU_ae
  have hU'_law : ∀ m, HasLaw (U' m) (uniformMeasure 0 1) P :=
    fun m ↦ (hU_law m).congr (hU_ae m).symm
  have hXN_fun_ae : (fun ω m ↦ (X m ω, N m ω)) =ᵐ[P] (fun ω m ↦ XN' m ω) := by
    filter_upwards [ae_all_iff.mpr hXN_ae] with ω hω
    exact funext hω
  have hU_fun_ae : (fun ω m ↦ U m ω) =ᵐ[P] (fun ω m ↦ U' m ω) := by
    filter_upwards [ae_all_iff.mpr hU_ae] with ω hω
    exact funext hω
  have hXNU'_ind : IndepFun (fun ω m ↦ XN' m ω) (fun ω m ↦ U' m ω) P :=
    hXNU_ind.congr hXN_fun_ae hU_fun_ae
  have hLHS_congr :
      {ω | 0 < ∑ i ∈ Finset.range ℓ, N i ω ∧ geigerArgmin ℓ U N ω = c₀ ∧
        geigerLeftCount ℓ U N ω = k ∧ X c₀ ω ∈ B} =ᵐ[P]
      {ω | 0 < ∑ i ∈ Finset.range ℓ, N' i ω ∧ geigerArgmin ℓ U' N' ω = c₀ ∧
        geigerLeftCount ℓ U' N' ω = k ∧ X' c₀ ω ∈ B} := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [ae_all_iff.mpr hX_ae, ae_all_iff.mpr hN_ae, ae_all_iff.mpr hU_ae] with
      ω hXω hNω hUω
    have hsum : ∑ i ∈ Finset.range ℓ, N i ω = ∑ i ∈ Finset.range ℓ, N' i ω :=
      Finset.sum_congr rfl fun i _ ↦ hNω i
    have harg : geigerArgmin ℓ U N ω = geigerArgmin ℓ U' N' ω :=
      geigerArgmin_congr (fun i _ ↦ hNω i) (fun i _ ↦ hUω i)
    have hcnt : geigerLeftCount ℓ U N ω = geigerLeftCount ℓ U' N' ω :=
      geigerLeftCount_congr (fun i _ ↦ hNω i) (fun i _ ↦ hUω i)
    simp [hsum, harg, hcnt, hXω c₀]
  let R₀ : Finset ℕ := (Finset.range ℓ).erase c₀
  let E (S : Finset ℕ) : Set Ω :=
    {ω | 0 < N' c₀ ω ∧ X' c₀ ω ∈ B ∧ ∀ i ∈ S, N' i ω = 0} ∩
    {ω | (∀ i ∈ S, U' i ω < U' c₀ ω) ∧ (∀ i ∈ R₀ \ S, U' c₀ ω < U' i ω)}
  have hae_inj : ∀ᵐ ω ∂P, Set.InjOn (fun i ↦ U' i ω) (Finset.range ℓ) := by
    filter_upwards [ae_pairwise_ne_of_iIndepFun_uniform hU'_ind hU'_law] with ω hω i _ j _ hij
    by_contra hne
    exact hω hne hij
  have hdecomp :
      {ω | 0 < ∑ i ∈ Finset.range ℓ, N' i ω ∧ geigerArgmin ℓ U' N' ω = c₀ ∧
        geigerLeftCount ℓ U' N' ω = k ∧ X' c₀ ω ∈ B} =ᵐ[P]
      ⋃ S ∈ R₀.powersetCard k, E S := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [hae_inj] with ω hinj
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, Set.mem_inter_iff]
    constructor
    · rintro ⟨hsum, harg, hcnt, hXB⟩
      let S : Finset ℕ := R₀.filter fun i ↦ U' i ω < U' c₀ ω
      have hS_card : S.card = k :=
        (geigerLeftCount_eq_card_erase_filter_lt U' N' hc₀ harg).symm.trans hcnt
      have hS_mem : S ∈ R₀.powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hS_card⟩
      refine ⟨S, hS_mem, ⟨harg ▸ pos_apply_geigerArgmin U' N' hsum, hXB, fun i hi ↦ ?_⟩,
        fun i hi ↦ (Finset.mem_filter.mp hi).2, fun i hi ↦ ?_⟩
      · obtain ⟨hiR, hiU⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, hilt⟩ := Finset.mem_erase.mp hiR
        by_contra hnpos
        have hle := geigerMinMarker_le_of_pos U' N' (Finset.mem_range.mp hilt)
          (Nat.pos_of_ne_zero hnpos)
        have hmin := coe_apply_geigerArgmin_eq U' N' hsum
        rw [harg] at hmin
        rw [← hmin, EReal.coe_le_coe_iff] at hle
        exact hiU.not_ge hle
      · obtain ⟨hiR, hiS⟩ := Finset.mem_sdiff.mp hi
        obtain ⟨hne, hilt⟩ := Finset.mem_erase.mp hiR
        have hnotlt : ¬ U' i ω < U' c₀ ω := fun hlt ↦ hiS (Finset.mem_filter.mpr ⟨hiR, hlt⟩)
        exact lt_of_le_of_ne (le_of_not_gt hnotlt)
          (hinj.ne (Finset.mem_range.mpr hc₀) hilt hne.symm)
    · rintro ⟨S, hS_mem, ⟨hpos₀, hXB, hN0⟩, hU_lt, hU_gt⟩
      have hS_sub : S ⊆ R₀ := (Finset.mem_powersetCard.mp hS_mem).1
      have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS_mem).2
      have harg : geigerArgmin ℓ U' N' ω = c₀ := by
        rw [geigerArgmin_eq_iff_of_injOn U' N' hinj hc₀]
        refine ⟨hpos₀, fun i hi hposi ↦ ?_⟩
        by_cases hiS : i ∈ S
        · exact (hposi.ne' (hN0 i hiS)).elim
        · exact hU_gt i (Finset.mem_sdiff.mpr ⟨hi, hiS⟩)
      have hfilt : R₀.filter (fun i ↦ U' i ω < U' c₀ ω) = S := by
        ext i
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hiR, hlt⟩ ↦ ?_, fun hiS ↦ ⟨hS_sub hiS, hU_lt i hiS⟩⟩
        by_contra hiS
        exact hlt.not_gt (hU_gt i (Finset.mem_sdiff.mpr ⟨hiR, hiS⟩))
      have hsum : 0 < ∑ i ∈ Finset.range ℓ, N' i ω :=
        lt_of_lt_of_le hpos₀
          (Finset.single_le_sum (f := fun i ↦ N' i ω) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr hc₀))
      refine ⟨hsum, harg, ?_, hXB⟩
      rw [geigerLeftCount_eq_card_erase_filter_lt U' N' hc₀ harg, hfilt, hS_card]
  have hE_meas : ∀ S ∈ R₀.powersetCard k, MeasurableSet (E S) := fun S _ ↦ by
    dsimp only [E]
    have hA1 : MeasurableSet {ω | 0 < N' c₀ ω} := (hN'_meas c₀) measurableSet_Ioi
    have hA2 : MeasurableSet {ω | X' c₀ ω ∈ B ∧ ∀ i ∈ S, N' i ω = 0} := by
      have hS_meas : MeasurableSet {ω | ∀ i ∈ S, N' i ω = 0} := by
        rw [show {ω | ∀ i ∈ S, N' i ω = 0} = ⋂ i ∈ S, {ω | N' i ω = 0} by ext ω; simp]
        exact Finset.measurableSet_biInter _ fun i _ ↦ (hN'_meas i) (measurableSet_singleton 0)
      exact ((hX'_meas c₀) hB).inter hS_meas
    have hB1 : MeasurableSet {ω | ∀ i ∈ S, U' i ω < U' c₀ ω} := by
      rw [show {ω | ∀ i ∈ S, U' i ω < U' c₀ ω} = ⋂ i ∈ S, {ω | U' i ω < U' c₀ ω} by ext ω; simp]
      exact Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_lt (hU'_meas i) (hU'_meas c₀)
    have hB2 : MeasurableSet {ω | ∀ i ∈ R₀ \ S, U' c₀ ω < U' i ω} := by
      rw [show {ω | ∀ i ∈ R₀ \ S, U' c₀ ω < U' i ω} =
          ⋂ i ∈ R₀ \ S, {ω | U' c₀ ω < U' i ω} by ext ω; simp]
      exact Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_lt (hU'_meas c₀) (hU'_meas i)
    exact (hA1.inter hA2).inter (hB1.inter hB2)
  have hE_disj : (R₀.powersetCard k : Set (Finset ℕ)).PairwiseDisjoint E := by
    intro S₁ hS₁ S₂ hS₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    have hnot_sub : ¬ S₁ ⊆ S₂ := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub
        ((Finset.mem_powersetCard.mp hS₁).2.trans_ge (Finset.mem_powersetCard.mp hS₂).2.le))
    obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp hnot_sub
    have hiR : i ∈ R₀ := (Finset.mem_powersetCard.mp hS₁).1 hi1
    exact (h1.2.1 i hi1).not_gt (h2.2.2 i (Finset.mem_sdiff.mpr ⟨hiR, hi2⟩))
  have hN0_eq : P {ω | N' 0 ω = 0} = P {ω | N 0 ω = 0} :=
    measure_congr (ae_eq_set_of_ae ((hN_ae 0).symm.mono fun ω hω ↦ by simp [hω]))
  have hXB0_eq : P {ω | 0 < N' 0 ω ∧ X' 0 ω ∈ B} = P {ω | 0 < N 0 ω ∧ X 0 ω ∈ B} :=
    measure_congr (ae_eq_set_of_ae (by
      filter_upwards [(hN_ae 0).symm, (hX_ae 0).symm] with ω hNω hXω
      simp [hNω, hXω]))
  have hE_val : ∀ S ∈ R₀.powersetCard k,
      P (E S) =
        (P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω ∧ X 0 ω ∈ B} *
          ENNReal.ofReal
            ((Nat.factorial k * Nat.factorial (ℓ - 1 - k) : ℝ) / Nat.factorial ℓ) := by
    intro S hS_mem
    have hS_sub : S ⊆ R₀ := (Finset.mem_powersetCard.mp hS_mem).1
    have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS_mem).2
    let TA : Set (ℕ → α × ℕ) :=
      {z | 0 < (z c₀).2 ∧ (z c₀).1 ∈ B ∧ ∀ i ∈ S, (z i).2 = 0}
    let TB : Set (ℕ → ℝ) :=
      {z | (∀ i ∈ S, z i < z c₀) ∧ (∀ i ∈ R₀ \ S, z c₀ < z i)}
    have hTA_meas : MeasurableSet TA := by
      have hm1 : Measurable fun z : ℕ → α × ℕ ↦ (z c₀).2 :=
        measurable_snd.comp (measurable_pi_apply c₀)
      have hm2 : Measurable fun z : ℕ → α × ℕ ↦ (z c₀).1 :=
        measurable_fst.comp (measurable_pi_apply c₀)
      have h2 : MeasurableSet {z : ℕ → α × ℕ | ∀ i ∈ S, (z i).2 = 0} := by
        rw [show {z : ℕ → α × ℕ | ∀ i ∈ S, (z i).2 = 0} =
            ⋂ i ∈ S, {z : ℕ → α × ℕ | (z i).2 = 0} by ext z; simp]
        exact Finset.measurableSet_biInter _ fun i _ ↦
          (measurable_snd.comp (measurable_pi_apply i)) (measurableSet_singleton 0)
      exact (hm1 measurableSet_Ioi).inter ((hm2 hB).inter h2)
    have hTB_meas : MeasurableSet TB := by
      have h1 : MeasurableSet {z : ℕ → ℝ | ∀ i ∈ S, z i < z c₀} := by
        rw [show {z : ℕ → ℝ | ∀ i ∈ S, z i < z c₀} =
            ⋂ i ∈ S, {z : ℕ → ℝ | z i < z c₀} by ext z; simp]
        exact Finset.measurableSet_biInter _ fun i _ ↦
          measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply c₀)
      have h2 : MeasurableSet {z : ℕ → ℝ | ∀ i ∈ R₀ \ S, z c₀ < z i} := by
        rw [show {z : ℕ → ℝ | ∀ i ∈ R₀ \ S, z c₀ < z i} =
            ⋂ i ∈ R₀ \ S, {z : ℕ → ℝ | z c₀ < z i} by ext z; simp]
        exact Finset.measurableSet_biInter _ fun i _ ↦
          measurableSet_lt (measurable_pi_apply c₀) (measurable_pi_apply i)
      exact h1.inter h2
    have hES_pre : E S =
        ((fun ω m ↦ XN' m ω) ⁻¹' TA) ∩ ((fun ω m ↦ U' m ω) ⁻¹' TB) := by
      ext ω
      simp [E, TA, TB, X', N']
    rw [hES_pre, hXNU'_ind.measure_inter_preimage_eq_mul TA TB hTA_meas hTB_meas]
    have hPA : P ((fun ω m ↦ XN' m ω) ⁻¹' TA) =
        (P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω ∧ X 0 ω ∈ B} := by
      let Tidx : Finset ℕ := insert c₀ S
      let sets (i : ℕ) : Set (α × ℕ) :=
        if i = c₀ then {p | 0 < p.2 ∧ p.1 ∈ B} else {p | p.2 = 0}
      have hc₀_notS : c₀ ∉ S := fun hmem ↦ (Finset.notMem_erase c₀ _) (hS_sub hmem)
      have hsets_meas : ∀ i ∈ Tidx, MeasurableSet (sets i) := by
        intro i _
        by_cases hic : i = c₀
        · simp only [sets, hic, ↓reduceIte]
          exact (measurable_snd measurableSet_Ioi).inter (measurable_fst hB)
        · simp only [sets, hic, ↓reduceIte]
          exact measurable_snd (measurableSet_singleton 0)
      have hpreA : (fun ω m ↦ XN' m ω) ⁻¹' TA = ⋂ i ∈ Tidx, XN' i ⁻¹' sets i := by
        ext ω
        simp only [TA, Tidx, sets, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
          Finset.mem_insert]
        constructor
        · rintro ⟨h0, hB0, hS0⟩ i (rfl | hi)
          · simp [h0, hB0]
          · have hic : i ≠ c₀ := fun heq ↦ hc₀_notS (heq ▸ hi)
            simp [hic, hS0 i hi]
        · intro h
          have hc₀_res : 0 < (XN' c₀ ω).2 ∧ (XN' c₀ ω).1 ∈ B := by simpa using h c₀ (Or.inl rfl)
          refine ⟨hc₀_res.1, hc₀_res.2, fun i hi ↦ ?_⟩
          have hic : i ≠ c₀ := fun heq ↦ hc₀_notS (heq ▸ hi)
          simpa [hic] using h i (Or.inr hi)
      have hXN'_meas : ∀ m, Measurable (XN' m) :=
        fun m ↦ (hXN_id m).aemeasurable_fst.measurable_mk
      rw [hpreA, hXN'_ind.measure_inter_preimage_eq_mul Tidx hsets_meas,
        Finset.prod_insert hc₀_notS]
      simp only [sets, ↓reduceIte]
      have hhead : P (XN' c₀ ⁻¹' {p : α × ℕ | 0 < p.2 ∧ p.1 ∈ B}) =
          P {ω | 0 < N 0 ω ∧ X 0 ω ∈ B} := by
        have hid := hXN'_id c₀
        let S₀ : Set (α × ℕ) := {p | 0 < p.2 ∧ p.1 ∈ B}
        have hS₀ : MeasurableSet S₀ :=
          (measurable_snd measurableSet_Ioi).inter (measurable_fst hB)
        change P (XN' c₀ ⁻¹' S₀) = _
        rw [← Measure.map_apply (hXN'_meas c₀) hS₀, hid.map_eq,
          Measure.map_apply (hXN'_meas 0) hS₀, ← hXB0_eq]
        rfl
      have hprod_S :
          ∏ i ∈ S, P (XN' i ⁻¹' if i = c₀ then {p | 0 < p.2 ∧ p.1 ∈ B} else {p | p.2 = 0}) =
          ∏ i ∈ S, P (XN' i ⁻¹' {p | p.2 = 0}) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hic : i ≠ c₀ := fun heq ↦ hc₀_notS (heq ▸ hi)
        simp [hic]
      have htail : ∏ i ∈ S, P (XN' i ⁻¹' {p : α × ℕ | p.2 = 0}) =
          (P {ω | N 0 ω = 0}) ^ k := by
        let Z₀ : Set (α × ℕ) := {p | p.2 = 0}
        have hZ₀ : MeasurableSet Z₀ := measurable_snd (measurableSet_singleton 0)
        have hfac : ∀ i ∈ S, P (XN' i ⁻¹' Z₀) = P {ω | N 0 ω = 0} := by
          intro i _
          have hid := hXN'_id i
          rw [← Measure.map_apply (hXN'_meas i) hZ₀, hid.map_eq,
            Measure.map_apply (hXN'_meas 0) hZ₀, ← hN0_eq]
          rfl
        rw [Finset.prod_congr rfl hfac, Finset.prod_const, hS_card]
      rw [hprod_S, hhead, htail, mul_comm]
    have hPB : P ((fun ω m ↦ U' m ω) ⁻¹' TB) =
        ENNReal.ofReal
          ((Nat.factorial k * Nat.factorial (ℓ - 1 - k) : ℝ) / Nat.factorial ℓ) :=
      measure_uniform_lt_and_gt_eq hc₀ hS_mem hU'_ind hU'_meas hU'_law
    rw [hPA, hPB]
  rw [measure_congr hLHS_congr, measure_congr hdecomp,
    measure_biUnion_finset hE_disj hE_meas, Finset.sum_congr rfl hE_val,
    Finset.sum_const, Finset.card_powersetCard]
  have hR₀_card : R₀.card = ℓ - 1 := by
    simp [R₀, Finset.card_erase_of_mem (Finset.mem_range.mpr hc₀)]
  rw [hR₀_card, nsmul_eq_mul]
  have hchoose_real : (Nat.choose (ℓ - 1) k : ℝ≥0∞) =
      ENNReal.ofReal (Nat.choose (ℓ - 1) k : ℝ) := by simp
  rw [hchoose_real]
  calc
    ENNReal.ofReal (Nat.choose (ℓ - 1) k : ℝ) *
        ((P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω ∧ X 0 ω ∈ B} *
          ENNReal.ofReal
            ((Nat.factorial k * Nat.factorial (ℓ - 1 - k) : ℝ) / Nat.factorial ℓ))
      = (ENNReal.ofReal (Nat.choose (ℓ - 1) k : ℝ) *
          ENNReal.ofReal
            ((Nat.factorial k * Nat.factorial (ℓ - 1 - k) : ℝ) / Nat.factorial ℓ)) *
          (P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω ∧ X 0 ω ∈ B} := by ring
    _ = ENNReal.ofReal
          ((Nat.choose (ℓ - 1) k : ℝ) *
            ((Nat.factorial k * Nat.factorial (ℓ - 1 - k) : ℝ) / Nat.factorial ℓ)) *
          (P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω ∧ X 0 ω ∈ B} := by
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal ((ℓ : ℝ)⁻¹) * (P {ω | N 0 ω = 0}) ^ k *
          P {ω | 0 < N 0 ω ∧ X 0 ω ∈ B} := by
        rw [choose_mul_factorial_div hk]
    _ = (ℓ : ℝ≥0∞)⁻¹ * (P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω ∧ X 0 ω ∈ B} := by
        rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)),
          ENNReal.ofReal_natCast]

omit [IsProbabilityMeasure P] in
/-- Geiger's lemma (Lemma 6.2, Equation (6.2), `II.tex:356-368`):
for i.i.d. counts `N i` independent of i.i.d. `Unif[0, 1]` markers `U i`, and all `k < ℓ`,
`P {ω | 0 < ∑ i ∈ Finset.range ℓ, N i ω ∧ geigerLeftCount ℓ U N ω = k} =
  (P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω}`. -/
theorem measure_geigerLeftCount_eq
    {N : ℕ → Ω → ℕ} {U : ℕ → Ω → ℝ}
    (hN_ind : iIndepFun N P) (hN_id : ∀ k, IdentDistrib (N k) (N 0) P P)
    (hU_ind : iIndepFun U P) (hU_law : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P)
    (hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω k ↦ U k ω) P)
    {ℓ k : ℕ} (hk : k < ℓ) :
    P {ω | 0 < ∑ i ∈ Finset.range ℓ, N i ω ∧ geigerLeftCount ℓ U N ω = k} =
      (P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω} := by
  have hprob : IsProbabilityMeasure P := hN_ind.isProbabilityMeasure
  let N' (m : ℕ) : Ω → ℕ := (hN_id m).aemeasurable_fst.mk (N m)
  let U' (m : ℕ) : Ω → ℝ := (hU_law m).aemeasurable.mk (U m)
  have hN_ae : ∀ m, N m =ᵐ[P] N' m := fun m ↦ (hN_id m).aemeasurable_fst.ae_eq_mk
  have hU_ae : ∀ m, U m =ᵐ[P] U' m := fun m ↦ (hU_law m).aemeasurable.ae_eq_mk
  have hN'_meas : ∀ m, Measurable (N' m) := fun m ↦ (hN_id m).aemeasurable_fst.measurable_mk
  have hU'_meas : ∀ m, Measurable (U' m) := fun m ↦ (hU_law m).aemeasurable.measurable_mk
  have hN'_ind : iIndepFun N' P := hN_ind.congr hN_ae
  have hN'_id : ∀ m, IdentDistrib (N' m) (N' 0) P P := fun m ↦
    (IdentDistrib.of_ae_eq (hN_id m).aemeasurable_fst.measurable_mk.aemeasurable
      (hN_ae m).symm).trans
      ((hN_id m).trans (IdentDistrib.of_ae_eq (hN_id 0).aemeasurable_fst (hN_ae 0)))
  have hU'_ind : iIndepFun U' P := hU_ind.congr hU_ae
  have hU'_law : ∀ m, HasLaw (U' m) (uniformMeasure 0 1) P :=
    fun m ↦ (hU_law m).congr (hU_ae m).symm
  have hN_fun_ae : (fun ω m ↦ N m ω) =ᵐ[P] (fun ω m ↦ N' m ω) := by
    filter_upwards [ae_all_iff.mpr hN_ae] with ω hω
    exact funext hω
  have hU_fun_ae : (fun ω m ↦ U m ω) =ᵐ[P] (fun ω m ↦ U' m ω) := by
    filter_upwards [ae_all_iff.mpr hU_ae] with ω hω
    exact funext hω
  have hNU'_ind : IndepFun (fun ω m ↦ N' m ω) (fun ω m ↦ U' m ω) P :=
    hNU_ind.congr hN_fun_ae hU_fun_ae
  let X' : ℕ → Ω → Unit := fun _ _ ↦ ()
  have hXN'_ind : iIndepFun (fun m ω ↦ (X' m ω, N' m ω)) P :=
    hN'_ind.comp (fun _ n ↦ ((), n)) (fun _ ↦ measurable_const.prodMk measurable_id)
  have hXN'_id : ∀ m, IdentDistrib (fun ω ↦ (X' m ω, N' m ω)) (fun ω ↦ (X' 0 ω, N' 0 ω)) P P :=
    fun m ↦ (hN'_id m).comp (measurable_const.prodMk measurable_id)
  have hXNU'_ind : IndepFun (fun ω m ↦ (X' m ω, N' m ω)) (fun ω m ↦ U' m ω) P :=
    hNU'_ind.comp (measurable_pi_iff.mpr fun m ↦ measurable_const.prodMk (measurable_pi_apply m))
      measurable_id
  have hLHS_congr :
      {ω | 0 < ∑ i ∈ Finset.range ℓ, N i ω ∧ geigerLeftCount ℓ U N ω = k} =ᵐ[P]
      {ω | 0 < ∑ i ∈ Finset.range ℓ, N' i ω ∧ geigerLeftCount ℓ U' N' ω = k} := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [ae_all_iff.mpr hN_ae, ae_all_iff.mpr hU_ae] with ω hNω hUω
    have hsum : ∑ i ∈ Finset.range ℓ, N i ω = ∑ i ∈ Finset.range ℓ, N' i ω :=
      Finset.sum_congr rfl fun i _ ↦ hNω i
    have hcnt : geigerLeftCount ℓ U N ω = geigerLeftCount ℓ U' N' ω :=
      geigerLeftCount_congr (fun i _ ↦ hNω i) (fun i _ ↦ hUω i)
    simp [hsum, hcnt]
  let E (c₀ : ℕ) : Set Ω :=
    {ω | 0 < ∑ i ∈ Finset.range ℓ, N' i ω ∧ geigerArgmin ℓ U' N' ω = c₀ ∧
      geigerLeftCount ℓ U' N' ω = k ∧ X' c₀ ω ∈ Set.univ}
  have hpart :
      {ω | 0 < ∑ i ∈ Finset.range ℓ, N' i ω ∧ geigerLeftCount ℓ U' N' ω = k} =
      ⋃ c₀ ∈ Finset.range ℓ, E c₀ := by
    ext ω
    simp only [E, X', Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_univ,
      and_true]
    exact ⟨fun ⟨hsum, hcnt⟩ ↦ ⟨geigerArgmin ℓ U' N' ω, geigerArgmin_lt U' N' hsum,
        hsum, rfl, hcnt⟩,
      fun ⟨_, _, hsum, _, hcnt⟩ ↦ ⟨hsum, hcnt⟩⟩
  have hE_meas : ∀ c₀ ∈ Finset.range ℓ, MeasurableSet (E c₀) := fun c₀ _ ↦ by
    dsimp only [E]
    have h1 : MeasurableSet {ω | 0 < ∑ i ∈ Finset.range ℓ, N' i ω} :=
      (Finset.measurable_sum _ fun i _ ↦ hN'_meas i) measurableSet_Ioi
    have h2 : MeasurableSet {ω | geigerArgmin ℓ U' N' ω = c₀} :=
      (measurable_geigerArgmin ℓ (fun i _ ↦ hU'_meas i) (fun i _ ↦ hN'_meas i))
        (measurableSet_singleton c₀)
    have h3a : MeasurableSet {ω | geigerLeftCount ℓ U' N' ω = k} :=
      (measurable_geigerLeftCount ℓ (fun i _ ↦ hU'_meas i) (fun i _ ↦ hN'_meas i))
        (measurableSet_singleton k)
    have h3 : MeasurableSet {ω | geigerLeftCount ℓ U' N' ω = k ∧ X' c₀ ω ∈ Set.univ} := by
      convert h3a using 1
      ext ω
      simp
    exact h1.inter (h2.inter h3)
  have hE_disj : (Finset.range ℓ : Set ℕ).PairwiseDisjoint E := fun a _ b _ hab ↦
    Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.2.1.symm.trans hb.2.1)
  have hE_val : ∀ c₀ ∈ Finset.range ℓ,
      P (E c₀) = (ℓ : ℝ≥0∞)⁻¹ * (P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω} := by
    intro c₀ hc₀
    have hsymm := measure_geigerArgmin_eq_and_geigerLeftCount_eq
      hXN'_ind hXN'_id hU'_ind hU'_law hXNU'_ind (Finset.mem_range.mp hc₀) hk MeasurableSet.univ
    have h0 : P {ω | N' 0 ω = 0} = P {ω | N 0 ω = 0} :=
      measure_congr (ae_eq_set_of_ae ((hN_ae 0).symm.mono fun ω hω ↦ by simp [hω]))
    have hpos0 : P {ω | 0 < N' 0 ω ∧ X' 0 ω ∈ Set.univ} = P {ω | 0 < N 0 ω} :=
      measure_congr (ae_eq_set_of_ae ((hN_ae 0).symm.mono fun ω hω ↦ by simp [hω]))
    simpa only [E, h0, hpos0] using hsymm
  have hℓ_ne_zero : (ℓ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hk).ne'
  have hℓ_ne_top : (ℓ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top ℓ
  rw [measure_congr hLHS_congr, hpart, measure_biUnion_finset hE_disj hE_meas,
    Finset.sum_congr rfl hE_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hℓ_ne_zero hℓ_ne_top, one_mul]

omit [IsProbabilityMeasure P] in
/-- Conditioning Geiger's lemma on `{ω | L ω = ℓ}` for an independent offspring count
`L : Ω → ℕ`. -/
theorem measure_geigerLeftCount_restrict_eq
    {N : ℕ → Ω → ℕ} {U : ℕ → Ω → ℝ} {L : Ω → ℕ}
    (hN_ind : iIndepFun N P) (hN_id : ∀ k, IdentDistrib (N k) (N 0) P P)
    (hU_ind : iIndepFun U P) (hU_law : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P)
    (hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω k ↦ U k ω) P)
    (hL_meas : AEMeasurable L P)
    (hL : IndepFun L (fun ω ↦ (fun k ↦ N k ω, fun k ↦ U k ω)) P)
    {ℓ k : ℕ} (hk : k < ℓ) :
    P {ω | L ω = ℓ ∧ 0 < ∑ i ∈ Finset.range ℓ, N i ω ∧ geigerLeftCount ℓ U N ω = k} =
      P {ω | L ω = ℓ} * (P {ω | N 0 ω = 0}) ^ k * P {ω | 0 < N 0 ω} := by
  let N' (m : ℕ) : Ω → ℕ := (hN_id m).aemeasurable_fst.mk (N m)
  let U' (m : ℕ) : Ω → ℝ := (hU_law m).aemeasurable.mk (U m)
  let L' : Ω → ℕ := hL_meas.mk L
  have hN_ae : ∀ m, N m =ᵐ[P] N' m := fun m ↦ (hN_id m).aemeasurable_fst.ae_eq_mk
  have hU_ae : ∀ m, U m =ᵐ[P] U' m := fun m ↦ (hU_law m).aemeasurable.ae_eq_mk
  have hL_ae : L =ᵐ[P] L' := hL_meas.ae_eq_mk
  have hN'_meas : ∀ m, Measurable (N' m) := fun m ↦ (hN_id m).aemeasurable_fst.measurable_mk
  have hU'_meas : ∀ m, Measurable (U' m) := fun m ↦ (hU_law m).aemeasurable.measurable_mk
  have hL'_ind : IndepFun L' (fun ω ↦ (fun m ↦ N' m ω, fun m ↦ U' m ω)) P :=
    hL.congr hL_ae (by
      filter_upwards [ae_all_iff.mpr hN_ae, ae_all_iff.mpr hU_ae] with ω hNω hUω
      exact Prod.ext (funext hNω) (funext hUω))
  have hcongr_L :
      {ω | L ω = ℓ ∧ 0 < ∑ i ∈ Finset.range ℓ, N i ω ∧ geigerLeftCount ℓ U N ω = k} =ᵐ[P]
      {ω | L' ω = ℓ ∧ 0 < ∑ i ∈ Finset.range ℓ, N' i ω ∧ geigerLeftCount ℓ U' N' ω = k} := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [hL_ae, ae_all_iff.mpr hN_ae, ae_all_iff.mpr hU_ae] with ω hLω hNω hUω
    have hsum : ∑ i ∈ Finset.range ℓ, N i ω = ∑ i ∈ Finset.range ℓ, N' i ω :=
      Finset.sum_congr rfl fun i _ ↦ hNω i
    have hcnt : geigerLeftCount ℓ U N ω = geigerLeftCount ℓ U' N' ω :=
      geigerLeftCount_congr (fun i _ ↦ hNω i) (fun i _ ↦ hUω i)
    simp [hLω, hsum, hcnt]
  have hcongr_R :
      {ω | 0 < ∑ i ∈ Finset.range ℓ, N i ω ∧ geigerLeftCount ℓ U N ω = k} =ᵐ[P]
      {ω | 0 < ∑ i ∈ Finset.range ℓ, N' i ω ∧ geigerLeftCount ℓ U' N' ω = k} := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [ae_all_iff.mpr hN_ae, ae_all_iff.mpr hU_ae] with ω hNω hUω
    have hsum : ∑ i ∈ Finset.range ℓ, N i ω = ∑ i ∈ Finset.range ℓ, N' i ω :=
      Finset.sum_congr rfl fun i _ ↦ hNω i
    have hcnt : geigerLeftCount ℓ U N ω = geigerLeftCount ℓ U' N' ω :=
      geigerLeftCount_congr (fun i _ ↦ hNω i) (fun i _ ↦ hUω i)
    simp [hsum, hcnt]
  let E_NU : Set ((ℕ → ℕ) × (ℕ → ℝ)) :=
    {p | 0 < ∑ i ∈ Finset.range ℓ, p.1 i ∧
      geigerLeftCount ℓ (fun i (_ : Unit) ↦ p.2 i) (fun i (_ : Unit) ↦ p.1 i) () = k}
  have hE_NU_meas : MeasurableSet E_NU := by
    let Uf : ℕ → ((ℕ → ℕ) × (ℕ → ℝ)) → ℝ := fun i p ↦ p.2 i
    let Nf : ℕ → ((ℕ → ℕ) × (ℕ → ℝ)) → ℕ := fun i p ↦ p.1 i
    have hUf : ∀ i ∈ Finset.range ℓ, Measurable (Uf i) :=
      fun i _ ↦ (measurable_pi_apply i).comp measurable_snd
    have hNf : ∀ i ∈ Finset.range ℓ, Measurable (Nf i) :=
      fun i _ ↦ (measurable_pi_apply i).comp measurable_fst
    exact ((Finset.measurable_sum _ hNf) measurableSet_Ioi).inter
      ((measurable_geigerLeftCount ℓ hUf hNf) (measurableSet_singleton k))
  have hpre :
      {ω | L' ω = ℓ ∧ 0 < ∑ i ∈ Finset.range ℓ, N' i ω ∧ geigerLeftCount ℓ U' N' ω = k} =
      L' ⁻¹' {ℓ} ∩ ((fun ω ↦ (fun m ↦ N' m ω, fun m ↦ U' m ω)) ⁻¹' E_NU) := by
    ext ω
    simp only [E_NU, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ eq_iff_iff.mp ?_
    exact congrArg (· = k) (geigerLeftCount_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  have hpre_R :
      (fun ω ↦ (fun m ↦ N' m ω, fun m ↦ U' m ω)) ⁻¹' E_NU =
      {ω | 0 < ∑ i ∈ Finset.range ℓ, N' i ω ∧ geigerLeftCount ℓ U' N' ω = k} := by
    ext ω
    simp only [E_NU, Set.mem_preimage, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ eq_iff_iff.mp ?_
    exact congrArg (· = k) (geigerLeftCount_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  have hL_eq : P (L' ⁻¹' {ℓ}) = P {ω | L ω = ℓ} :=
    measure_congr (ae_eq_set_of_ae (hL_ae.symm.mono fun ω hω ↦ by simp [hω]))
  rw [measure_congr hcongr_L, hpre,
    hL'_ind.measure_inter_preimage_eq_mul {ℓ} E_NU (measurableSet_singleton ℓ) hE_NU_meas,
    hL_eq, hpre_R, ← measure_congr hcongr_R,
    measure_geigerLeftCount_eq hN_ind hN_id hU_ind hU_law hNU_ind hk, mul_assoc]

end GeigerLaws

section Witness

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*} {α : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} {P' : Measure Ω'} {f : Ω → Ω'} (hf : MeasurePreserving f P P')
    {X : ∀ i, Ω' → α i} (hX : iIndepFun X P') (hX_meas : ∀ i, Measurable (X i)) :
    iIndepFun (fun i ω ↦ X i (f ω)) P := by
  have hprob : IsProbabilityMeasure P' := hX.isProbabilityMeasure
  have hprobP : IsProbabilityMeasure P :=
    ⟨by
      rw [← Set.preimage_univ (f := f),
        hf.measure_preimage MeasurableSet.univ.nullMeasurableSet]
      simp⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre : (⋂ i ∈ S, (fun ω ↦ X i (f ω)) ⁻¹' sets i) =
      f ⁻¹' (⋂ i ∈ S, X i ⁻¹' sets i) := by
    ext ω; simp
  have hmeasS : MeasurableSet (⋂ i ∈ S, X i ⁻¹' sets i) :=
    Finset.measurableSet_biInter S fun i hi ↦ (hX_meas i) (hsets i hi)
  rw [hpre, hf.measure_preimage hmeasS.nullMeasurableSet,
    hX.measure_inter_preimage_eq_mul S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [show (fun ω ↦ X i (f ω)) ⁻¹' sets i = f ⁻¹' (X i ⁻¹' sets i) from rfl,
    hf.measure_preimage ((hX_meas i) (hsets i hi)).nullMeasurableSet]

/-- Concrete non-vacuity witness constructed from `Measure.infinitePi` over
`binaryOffspringMeasure (1 / 4) (1 / 4) (1 / 2)` for `N` and `L` and `uniformMeasure 0 1` for
`U`, satisfying all independence and distribution hypotheses simultaneously with strictly positive
mass at `ℓ = 2, k = 1`. -/
theorem exists_geigerMaxMarkers_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : ℕ → Ω → ℕ) (U : ℕ → Ω → ℝ) (L : Ω → ℕ),
      iIndepFun N P ∧ (∀ k, IdentDistrib (N k) (N 0) P P) ∧
      iIndepFun U P ∧ (∀ k, HasLaw (U k) (uniformMeasure 0 1) P) ∧
      IndepFun (fun ω k ↦ N k ω) (fun ω k ↦ U k ω) P ∧
      IndepFun L (fun ω ↦ (fun k ↦ N k ω, fun k ↦ U k ω)) P ∧
      0 < P {ω | L ω = 2 ∧ 0 < ∑ i ∈ Finset.range 2, N i ω ∧ geigerLeftCount 2 U N ω = 1} ∧
      P {ω | L ω = 2 ∧ 0 < ∑ i ∈ Finset.range 2, N i ω ∧ geigerLeftCount 2 U N ω = 1} =
        P {ω | L ω = 2} * (P {ω | N 0 ω = 0}) ^ 1 * P {ω | 0 < N 0 ω} := by
  let μ : Measure ℕ := binaryOffspringMeasure (1 / 4) (1 / 4) (1 / 2)
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  let Ω₁ := ℕ → ℕ
  let Ω₂ := ℕ → ℝ
  let P₁ : Measure Ω₁ := Measure.infinitePi fun _ : ℕ ↦ μ
  let P₂ : Measure Ω₂ := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  let Ω := (Ω₁ × Ω₂) × ℕ
  let P : Measure Ω := (P₁.prod P₂).prod μ
  let N (k : ℕ) (ω : Ω) : ℕ := ω.1.1 k
  let U (k : ℕ) (ω : Ω) : ℝ := ω.1.2 k
  let L (ω : Ω) : ℕ := ω.2
  have hmp12 : MeasurePreserving Prod.fst P (P₁.prod P₂) := measurePreserving_fst
  have hmp1 : MeasurePreserving (fun ω : Ω ↦ ω.1.1) P P₁ :=
    measurePreserving_fst.comp hmp12
  have hmp2 : MeasurePreserving (fun ω : Ω ↦ ω.1.2) P P₂ :=
    measurePreserving_snd.comp hmp12
  have hmp3 : MeasurePreserving L P μ := measurePreserving_snd
  have hN_ind : iIndepFun N P :=
    iIndepFun_comp_measurePreserving hmp1 (iIndepFun_infinitePi fun _ ↦ measurable_id)
      measurable_pi_apply
  have hN_law : ∀ k, HasLaw (N k) μ P := fun k ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).comp hmp1).hasLaw
  have hN_id : ∀ k, IdentDistrib (N k) (N 0) P P := fun k ↦ (hN_law k).identDistrib (hN_law 0)
  have hU_ind : iIndepFun U P :=
    iIndepFun_comp_measurePreserving hmp2 (iIndepFun_infinitePi fun _ ↦ measurable_id)
      measurable_pi_apply
  have hU_law : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P := fun k ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) k).comp hmp2).hasLaw
  have hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω k ↦ U k ω) P := by
    have h12 : IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) Prod.snd (P₁.prod P₂) :=
      indepFun_prod measurable_id measurable_id
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro S T hS hT
    have hpre1 : (fun ω : Ω ↦ ω.1.1) ⁻¹' S = Prod.fst ⁻¹' (Prod.fst ⁻¹' S) := rfl
    have hpre2 : (fun ω : Ω ↦ ω.1.2) ⁻¹' T = Prod.fst ⁻¹' (Prod.snd ⁻¹' T) := rfl
    change P ((fun ω : Ω ↦ ω.1.1) ⁻¹' S ∩ (fun ω : Ω ↦ ω.1.2) ⁻¹' T) =
      P ((fun ω : Ω ↦ ω.1.1) ⁻¹' S) * P ((fun ω : Ω ↦ ω.1.2) ⁻¹' T)
    rw [hpre1, hpre2, ← Set.preimage_inter,
      hmp12.measure_preimage ((measurable_fst hS).inter (measurable_snd hT)).nullMeasurableSet,
      h12.measure_inter_preimage_eq_mul S T hS hT,
      hmp12.measure_preimage (measurable_fst hS).nullMeasurableSet,
      hmp12.measure_preimage (measurable_snd hT).nullMeasurableSet]
  have hL_ind : IndepFun L (fun ω ↦ (fun k ↦ N k ω, fun k ↦ U k ω)) P :=
    (indepFun_prod measurable_id measurable_id).symm
  have hlaw_eq := measure_geigerLeftCount_restrict_eq hN_ind hN_id hU_ind hU_law hNU_ind
    measurable_snd.aemeasurable hL_ind (by omega : 1 < 2)
  have hμ0 : μ {0} = ENNReal.ofReal (1 / 4) := by
    rw [binaryOffspringMeasure_apply]
    norm_num
  have hμ2 : μ {2} = ENNReal.ofReal (1 / 2) := by
    rw [binaryOffspringMeasure_apply]
    norm_num
  have hL2 : P {ω | L ω = 2} = ENNReal.ofReal (1 / 2) := by
    change P (L ⁻¹' {2}) = _
    rw [hmp3.measure_preimage (measurableSet_singleton 2).nullMeasurableSet, hμ2]
  have hN00 : P {ω | N 0 ω = 0} = ENNReal.ofReal (1 / 4) := by
    have hN0_meas : Measurable (N 0) :=
      (measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst)
    change P ((N 0) ⁻¹' {0}) = _
    rw [← Measure.map_apply hN0_meas (measurableSet_singleton 0), (hN_law 0).map_eq, hμ0]
  have hN0_pos : ENNReal.ofReal (1 / 2) ≤ P {ω | 0 < N 0 ω} := by
    have hN0_meas : Measurable (N 0) :=
      (measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst)
    have hsub : (N 0) ⁻¹' {2} ⊆ {ω | 0 < N 0 ω} := fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp [hω]
    have hN02 : P ((N 0) ⁻¹' {2}) = ENNReal.ofReal (1 / 2) := by
      rw [← Measure.map_apply hN0_meas (measurableSet_singleton 2), (hN_law 0).map_eq, hμ2]
    exact hN02 ▸ measure_mono hsub
  have hpos :
      0 < P {ω | L ω = 2 ∧ 0 < ∑ i ∈ Finset.range 2, N i ω ∧ geigerLeftCount 2 U N ω = 1} := by
    rw [hlaw_eq, hL2, hN00, pow_one]
    refine lt_of_lt_of_le ?_ (mul_le_mul_right hN0_pos _)
    norm_num
  exact ⟨Ω, inferInstance, P, inferInstance, N, U, L, hN_ind, hN_id, hU_ind, hU_law,
    hNU_ind, hL_ind, hpos, hlaw_eq⟩

end Witness

end Papers.arxiv_2309_05998
