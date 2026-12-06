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
import Mathlib.Probability.IdentDistribIndep

/-!
# Blockwise Maxima of Independent Uniform Markers

This module formalizes the blockwise uniform-marker carriers, independence, identical distribution,
probability-generating-function cumulative distributions, and density measurability helpers for
Section 3 and Section 4 of Jan Lukas Igelbrink and Jasper
Ischebeck, *Ancestral reproductive bias in continuous-time branching trees under various sampling
schemes* (`arXiv:2309.05998`, `II.tex`).

## Main declarations

- `Papers.arxiv_2309_05998.blockMax`, `Papers.arxiv_2309_05998.blockMaxSup`,
  `Papers.arxiv_2309_05998.blockArgmax`: blockwise maxima of uniform markers indexed by random
  block
  sizes `N k`, global supremum over `Finset.range ℓ`, and first maximizing block index.
- `Papers.arxiv_2309_05998.blockMax_congr`, `Papers.arxiv_2309_05998.blockMaxSup_congr`,
  `Papers.arxiv_2309_05998.blockArgmax_eq_iff`, `Papers.arxiv_2309_05998.blockArgmax_congr`:
  pointwise
  congruence and order characterization for block maxima and the winning block index.
- `Papers.arxiv_2309_05998.ae_pairwise_ne_unif`,
  `Papers.arxiv_2309_05998.enriched_block_indep_ident`,
  `Papers.arxiv_2309_05998.iIndepFun_blockMax`,
  `Papers.arxiv_2309_05998.identDistrib_blockMax`: almost sure
  distinctness of the marker array and mutual independence / identical distribution of enriched
  block triples `(X k, N k, blockMax U N k)` and block maxima `blockMax U N k`.
- `Papers.arxiv_2309_05998.measure_blockMax_lt_eq_pgf`,
  `Papers.arxiv_2309_05998.measure_blockMax_le_eq_pgf`:
  block-maximum cumulative distribution `pgf (N 0) P s` on `[0, 1]`.
- `Papers.arxiv_2309_05998.measurable_blockMax_density_real_factor`,
  `Papers.arxiv_2309_05998.measurable_blockMax_density_ereal_factor`,
  `Papers.arxiv_2309_05998.ae_toReal_blockMax_mem_Ioc`: measurability of the `pgf`-weighted
  density
  factors on `[0, 1]` and almost sure range `(0, 1]` of `(blockMax U N k).toReal` on `{0 < N k}`.

## Source correspondence

- `II.tex`:
  - Section 3 (`II.tex:204-224`):
    `Papers.arxiv_2309_05998.blockMax`, `Papers.arxiv_2309_05998.blockMaxSup`,
    `Papers.arxiv_2309_05998.blockArgmax`, `Papers.arxiv_2309_05998.iIndepFun_blockMax`,
    `Papers.arxiv_2309_05998.identDistrib_blockMax`,
    `Papers.arxiv_2309_05998.measure_blockMax_lt_eq_pgf`,
    `Papers.arxiv_2309_05998.measure_blockMax_le_eq_pgf`.
  - Section 4 (`II.tex:240-254`):
    `Papers.arxiv_2309_05998.enriched_block_indep_ident`,
    `Papers.arxiv_2309_05998.blockArgmax_eq_iff`,
    `Papers.arxiv_2309_05998.ae_toReal_blockMax_mem_Ioc`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2309_05998

open ProbabilityTheory

open TauCeti.Probability

private lemma ae_eq_set_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s t : Set Ω}
    (h : ∀ᵐ ω ∂P, ω ∈ s ↔ ω ∈ t) : s =ᵐ[P] t := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun ω ⟨hs, ht⟩ ↦ ?_) (ae_iff.mp h),
    measure_mono_null (fun ω ⟨ht, hs⟩ ↦ ?_) (ae_iff.mp h)⟩
  · change ¬(ω ∈ s ↔ ω ∈ t); exact fun hiff ↦ ht (hiff.mp hs)
  · change ¬(ω ∈ s ↔ ω ∈ t); exact fun hiff ↦ hs (hiff.mpr ht)

section BlockMax

/-- Maximum of the `k`-th block `{U k j ω | j < N k ω}` in `EReal`, equal to `⊥` when
`N k ω = 0`. -/
def blockMax {Ω : Type*} (U : ℕ → ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) : EReal :=
  (Finset.range (N k ω)).sup fun j ↦ (U k j ω : EReal)

/-- Definitional unfolding of `Papers.arxiv_2309_05998.blockMax`. -/
theorem blockMax_def {Ω : Type*} (U : ℕ → ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    blockMax U N k ω = (Finset.range (N k ω)).sup fun j ↦ (U k j ω : EReal) := by rfl

/-- Pointwise congruence for `Papers.arxiv_2309_05998.blockMax` across sample points with matching
block
size and marker values. -/
theorem blockMax_congr {Ω Ω' : Type*} {U : ℕ → ℕ → Ω → ℝ} {U' : ℕ → ℕ → Ω' → ℝ}
    {N : ℕ → Ω → ℕ} {N' : ℕ → Ω' → ℕ} {k : ℕ} {ω : Ω} {ω' : Ω'}
    (hN : N k ω = N' k ω') (hU : ∀ j < N k ω, U k j ω = U' k j ω') :
    blockMax U N k ω = blockMax U' N' k ω' := by
  rw [blockMax_def, blockMax_def, hN]
  refine Finset.sup_congr rfl fun j hj ↦ ?_
  rw [hU j (hN ▸ Finset.mem_range.mp hj)]

@[simp, grind =]
theorem blockMax_eq_bot_iff {Ω : Type*} (U : ℕ → ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    blockMax U N k ω = ⊥ ↔ N k ω = 0 := by
  constructor
  · intro hbot
    by_contra hpos
    have h0 : 0 ∈ Finset.range (N k ω) := Finset.mem_range.mpr (Nat.pos_of_ne_zero hpos)
    have hle : ((U k 0 ω : ℝ) : EReal) ≤ ⊥ :=
      hbot ▸ Finset.le_sup (f := fun j ↦ (U k j ω : EReal)) h0
    exact (EReal.bot_lt_coe (U k 0 ω)).not_ge hle
  · intro h0
    simp [blockMax_def, h0]

/-- `Papers.arxiv_2309_05998.blockMax` is always strictly below `⊤`. -/
theorem blockMax_lt_top {Ω : Type*} (U : ℕ → ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    blockMax U N k ω < ⊤ := by
  rw [blockMax_def, Finset.sup_lt_iff (bot_lt_top : (⊥ : EReal) < ⊤)]
  exact fun j _ ↦ EReal.coe_lt_top (U k j ω)

/-- `Papers.arxiv_2309_05998.blockMax` never equals `⊤`. -/
theorem blockMax_ne_top {Ω : Type*} (U : ℕ → ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    blockMax U N k ω ≠ ⊤ :=
  (blockMax_lt_top U N k ω).ne

/-- On `{ω | 0 < N k ω}`, `Papers.arxiv_2309_05998.blockMax` equals the coercion of its `.toReal`.
-/
theorem coe_toReal_blockMax_of_pos {Ω : Type*} (U : ℕ → ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) {k : ℕ}
    {ω : Ω} (hpos : 0 < N k ω) :
    ((blockMax U N k ω).toReal : EReal) = blockMax U N k ω :=
  EReal.coe_toReal (blockMax_ne_top U N k ω)
    (fun h ↦ hpos.ne' ((blockMax_eq_bot_iff U N k ω).mp h))

@[simp, grind =]
theorem blockMax_lt_coe_iff {Ω : Type*} (U : ℕ → ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω)
    (s : ℝ) :
    blockMax U N k ω < (s : EReal) ↔ ∀ j < N k ω, U k j ω < s := by
  simp [blockMax_def, Finset.sup_lt_iff (EReal.bot_lt_coe s)]

@[simp, grind =]
theorem blockMax_le_coe_iff {Ω : Type*} (U : ℕ → ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω)
    (s : ℝ) :
    blockMax U N k ω ≤ (s : EReal) ↔ ∀ j < N k ω, U k j ω ≤ s := by
  simp [blockMax_def, Finset.sup_le_iff]

/-- Measurability of `Papers.arxiv_2309_05998.blockMax`. -/
@[fun_prop]
theorem measurable_blockMax {Ω : Type*} [MeasurableSpace Ω] {U : ℕ → ℕ → Ω → ℝ}
    {N : ℕ → Ω → ℕ} {k : ℕ} (hU : ∀ j, Measurable (U k j)) (hN : Measurable (N k)) :
    Measurable (blockMax U N k) := by
  intro A hA
  have hpre : blockMax U N k ⁻¹' A =
      ⋃ n : ℕ, {ω | N k ω = n} ∩
        ((fun ω ↦ (Finset.range n).sup fun j ↦ (U k j ω : EReal)) ⁻¹' A) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_eq_left']
    rfl
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ ?_
  refine (hN (measurableSet_singleton n)).inter ?_
  refine hA.preimage ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
    have heq : (fun ω ↦ (Finset.range n).sup fun j ↦ (U k j ω : EReal)) =
        (Finset.range n).sup' hne fun j ω ↦ (U k j ω : EReal) := by
      ext ω
      rw [← Finset.sup'_eq_sup hne]
      simp [Finset.sup'_apply]
    rw [heq]
    exact Finset.measurable_sup' hne fun j _ ↦ (hU j).coe_real_ereal

/-- Supremum over the first `ℓ` blocks `k < ℓ`. -/
def blockMaxSup {Ω : Type*} (ℓ : ℕ) (S : ℕ → Ω → EReal) (ω : Ω) : EReal :=
  (Finset.range ℓ).sup fun k ↦ S k ω

/-- Definitional unfolding of `Papers.arxiv_2309_05998.blockMaxSup`. -/
theorem blockMaxSup_def {Ω : Type*} (ℓ : ℕ) (S : ℕ → Ω → EReal) (ω : Ω) :
    blockMaxSup ℓ S ω = (Finset.range ℓ).sup fun k ↦ S k ω := by rfl

/-- Pointwise congruence for `Papers.arxiv_2309_05998.blockMaxSup` across sample points with
matching
block values on `k < ℓ`. -/
theorem blockMaxSup_congr {Ω Ω' : Type*} {ℓ : ℕ} {S : ℕ → Ω → EReal} {S' : ℕ → Ω' → EReal}
    {ω : Ω} {ω' : Ω'} (hS : ∀ k < ℓ, S k ω = S' k ω') :
    blockMaxSup ℓ S ω = blockMaxSup ℓ S' ω' := by
  rw [blockMaxSup_def, blockMaxSup_def]
  exact Finset.sup_congr rfl fun k hk ↦ hS k (Finset.mem_range.mp hk)

@[simp, grind =]
theorem blockMaxSup_zero {Ω : Type*} (S : ℕ → Ω → EReal) (ω : Ω) :
    blockMaxSup 0 S ω = ⊥ := by
  simp [blockMaxSup_def]

@[simp, grind =]
theorem blockMaxSup_le_iff {Ω : Type*} (ℓ : ℕ) (S : ℕ → Ω → EReal) (ω : Ω) (a : EReal) :
    blockMaxSup ℓ S ω ≤ a ↔ ∀ k < ℓ, S k ω ≤ a := by
  simp [blockMaxSup_def, Finset.sup_le_iff]

/-- Strict upper-bound characterization of `Papers.arxiv_2309_05998.blockMaxSup` for `⊥ < a`. -/
theorem blockMaxSup_lt_iff {Ω : Type*} (ℓ : ℕ) (S : ℕ → Ω → EReal) (ω : Ω) {a : EReal}
    (ha : ⊥ < a) : blockMaxSup ℓ S ω < a ↔ ∀ k < ℓ, S k ω < a := by
  simp [blockMaxSup_def, Finset.sup_lt_iff ha]

@[simp, grind =]
theorem blockMaxSup_blockMax_eq_bot_iff {Ω : Type*} (ℓ : ℕ) (U : ℕ → ℕ → Ω → ℝ)
    (N : ℕ → Ω → ℕ) (ω : Ω) :
    blockMaxSup ℓ (blockMax U N) ω = ⊥ ↔ ∑ k ∈ Finset.range ℓ, N k ω = 0 := by
  rw [blockMaxSup_def, Finset.sup_eq_bot_iff, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_range, blockMax_eq_bot_iff]

/-- `Papers.arxiv_2309_05998.blockMaxSup` of `Papers.arxiv_2309_05998.blockMax` is always
strictly below `⊤`. -/
theorem blockMaxSup_blockMax_lt_top {Ω : Type*} (ℓ : ℕ) (U : ℕ → ℕ → Ω → ℝ)
    (N : ℕ → Ω → ℕ) (ω : Ω) :
    blockMaxSup ℓ (blockMax U N) ω < ⊤ := by
  rw [blockMaxSup_lt_iff _ _ _ (bot_lt_top : (⊥ : EReal) < ⊤)]
  exact fun k _ ↦ blockMax_lt_top U N k ω

/-- On `{ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω}`, `Papers.arxiv_2309_05998.blockMaxSup` equals the
coercion of its `.toReal`. -/
theorem coe_toReal_blockMaxSup_of_sum_pos {Ω : Type*} (ℓ : ℕ) (U : ℕ → ℕ → Ω → ℝ)
    (N : ℕ → Ω → ℕ) {ω : Ω} (hpos : 0 < ∑ k ∈ Finset.range ℓ, N k ω) :
    ((blockMaxSup ℓ (blockMax U N) ω).toReal : EReal) = blockMaxSup ℓ (blockMax U N) ω :=
  EReal.coe_toReal (blockMaxSup_blockMax_lt_top ℓ U N ω).ne
    (fun h ↦ hpos.ne' ((blockMaxSup_blockMax_eq_bot_iff ℓ U N ω).mp h))

/-- Measurability of `Papers.arxiv_2309_05998.blockMaxSup`. -/
@[fun_prop]
theorem measurable_blockMaxSup {Ω : Type*} [MeasurableSpace Ω] (ℓ : ℕ) {S : ℕ → Ω → EReal}
    (hS : ∀ k ∈ Finset.range ℓ, Measurable (S k)) :
    Measurable (blockMaxSup ℓ S) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [show blockMaxSup 0 S = fun _ ↦ ⊥ from funext (blockMaxSup_zero S)]
    exact measurable_const
  · have hne : (Finset.range ℓ).Nonempty := Finset.nonempty_range_iff.mpr hℓ.ne'
    have heq : blockMaxSup ℓ S = (Finset.range ℓ).sup' hne S := by
      ext ω
      rw [blockMaxSup_def, ← Finset.sup'_eq_sup hne]
      simp [Finset.sup'_apply]
    rw [heq]
    exact Finset.measurable_sup' hne hS

/-- First block index in `Finset.range ℓ` attaining `Papers.arxiv_2309_05998.blockMaxSup ℓ
(blockMax U N)`
(returning `0` when `ℓ = 0`). -/
def blockArgmax {Ω : Type*} (ℓ : ℕ) (U : ℕ → ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (ω : Ω) : ℕ := by
  classical
  exact if hℓ : 0 < ℓ then
    ((Finset.range ℓ).filter fun k ↦
      blockMax U N k ω = blockMaxSup ℓ (blockMax U N) ω).min' (by
        have hne : (Finset.range ℓ).Nonempty := Finset.nonempty_range_iff.mpr hℓ.ne'
        obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ blockMax U N k ω)
        refine ⟨k, Finset.mem_filter.mpr ⟨hk, ?_⟩⟩
        rw [blockMaxSup_def, ← Finset.sup'_eq_sup hne, heq])
  else 0

/-- For `0 < ℓ`, `Papers.arxiv_2309_05998.blockArgmax` is strictly less than `ℓ`. -/
theorem blockArgmax_lt {Ω : Type*} {ℓ : ℕ} (hℓ : 0 < ℓ) (U : ℕ → ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ)
    (ω : Ω) : blockArgmax ℓ U N ω < ℓ := by
  classical
  unfold blockArgmax
  rw [dite_eq_left hℓ]
  exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- For `0 < ℓ`, the block at `Papers.arxiv_2309_05998.blockArgmax` achieves
`Papers.arxiv_2309_05998.blockMaxSup`. -/
theorem blockMax_blockArgmax {Ω : Type*} {ℓ : ℕ} (hℓ : 0 < ℓ) (U : ℕ → ℕ → Ω → ℝ)
    (N : ℕ → Ω → ℕ) (ω : Ω) :
    blockMax U N (blockArgmax ℓ U N ω) ω = blockMaxSup ℓ (blockMax U N) ω := by
  classical
  have hmem := (Finset.mem_filter.mp (Finset.min'_mem
    ((Finset.range ℓ).filter fun k ↦ blockMax U N k ω = blockMaxSup ℓ (blockMax U N) ω) (by
      have hne : (Finset.range ℓ).Nonempty := Finset.nonempty_range_iff.mpr hℓ.ne'
      obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ blockMax U N k ω)
      refine ⟨k, Finset.mem_filter.mpr ⟨hk, ?_⟩⟩
      rw [blockMaxSup_def, ← Finset.sup'_eq_sup hne, heq]))).2
  change blockMax U N (if h : 0 < ℓ then _ else 0) ω = _
  rw [dite_eq_left hℓ]
  exact hmem

/-- When the total block count is positive, the winning block at
`Papers.arxiv_2309_05998.blockArgmax`
has positive size. -/
theorem pos_apply_blockArgmax {Ω : Type*} {ℓ : ℕ} (U : ℕ → ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ)
    {ω : Ω} (hpos : 0 < ∑ k ∈ Finset.range ℓ, N k ω) :
    0 < N (blockArgmax ℓ U N ω) ω := by
  have hℓ : 0 < ℓ := by
    by_contra h0
    have : ℓ = 0 := Nat.eq_zero_of_not_pos h0
    subst ℓ
    simp at hpos
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hbot : blockMaxSup ℓ (blockMax U N) ω = ⊥ := by
    rw [← blockMax_blockArgmax hℓ U N ω, blockMax_eq_bot_iff]
    exact h0
  exact hpos.ne' ((blockMaxSup_blockMax_eq_bot_iff ℓ U N ω).mp hbot)

/-- Characterization of `Papers.arxiv_2309_05998.blockArgmax` for `0 < ℓ` via maximality on
`Finset.range ℓ` and strict inequality on earlier block indices `Finset.range k₀`. -/
theorem blockArgmax_eq_iff {Ω : Type*} {ℓ : ℕ} (hℓ : 0 < ℓ) (U : ℕ → ℕ → Ω → ℝ)
    (N : ℕ → Ω → ℕ) (ω : Ω) {k₀ : ℕ} :
    blockArgmax ℓ U N ω = k₀ ↔
      k₀ ∈ Finset.range ℓ ∧
      (∀ k ∈ Finset.range ℓ, blockMax U N k ω ≤ blockMax U N k₀ ω) ∧
      (∀ k ∈ Finset.range k₀, blockMax U N k ω < blockMax U N k₀ ω) := by
  classical
  constructor
  · intro heq
    have hk₀ : k₀ ∈ Finset.range ℓ := heq ▸ Finset.mem_range.mpr (blockArgmax_lt hℓ U N ω)
    have hmax : blockMax U N k₀ ω = blockMaxSup ℓ (blockMax U N) ω :=
      heq ▸ blockMax_blockArgmax hℓ U N ω
    refine ⟨hk₀, fun k hk ↦ hmax.symm ▸ (blockMaxSup_le_iff ℓ _ ω _).mp le_rfl k
        (Finset.mem_range.mp hk), fun k hk ↦ ?_⟩
    have hkl : k ∈ Finset.range ℓ :=
      Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans (Finset.mem_range.mp hk₀))
    refine lt_of_le_of_ne (hmax.symm ▸ (blockMaxSup_le_iff ℓ _ ω _).mp le_rfl k
        (Finset.mem_range.mp hkl)) fun hEq ↦ ?_
    have hmin := Finset.min'_le ((Finset.range ℓ).filter fun j ↦
      blockMax U N j ω = blockMaxSup ℓ (blockMax U N) ω) k
      (Finset.mem_filter.mpr ⟨hkl, hEq.trans hmax⟩)
    change (if h : 0 < ℓ then _ else 0) = k₀ at heq
    rw [dite_eq_left hℓ] at heq
    rw [heq] at hmin
    exact (Finset.mem_range.mp hk).not_ge hmin
  · rintro ⟨hk₀, hle, hlt⟩
    have hmax : blockMaxSup ℓ (blockMax U N) ω = blockMax U N k₀ ω :=
      le_antisymm ((blockMaxSup_le_iff ℓ _ ω _).mpr fun k hk ↦
        hle k (Finset.mem_range.mpr hk))
        (Finset.le_sup (f := fun k ↦ blockMax U N k ω) hk₀)
    change (if h : 0 < ℓ then _ else 0) = k₀
    rw [dite_eq_left hℓ]
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le _ k₀ (Finset.mem_filter.mpr ⟨hk₀, hmax.symm⟩)
    · refine Finset.le_min' _ _ _ fun k hk ↦ ?_
      by_contra hnot
      have hk_lt : k < k₀ := lt_of_not_ge hnot
      exact (hlt k (Finset.mem_range.mpr hk_lt)).ne ((Finset.mem_filter.mp hk).2.trans hmax)

/-- Pointwise congruence for `Papers.arxiv_2309_05998.blockArgmax` when all block maxima on `k <
ℓ`
agree. -/
theorem blockArgmax_congr {Ω Ω' : Type*} {ℓ : ℕ} {U : ℕ → ℕ → Ω → ℝ} {U' : ℕ → ℕ → Ω' → ℝ}
    {N : ℕ → Ω → ℕ} {N' : ℕ → Ω' → ℕ} {ω : Ω} {ω' : Ω'}
    (hbm : ∀ k < ℓ, blockMax U N k ω = blockMax U' N' k ω') :
    blockArgmax ℓ U N ω = blockArgmax ℓ U' N' ω' := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [blockArgmax]
  · rw [blockArgmax_eq_iff hℓ]
    obtain ⟨hk₀, hle, hlt⟩ := (blockArgmax_eq_iff hℓ U' N' ω').mp rfl
    have hk₀_lt : blockArgmax ℓ U' N' ω' < ℓ := Finset.mem_range.mp hk₀
    refine ⟨hk₀, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hbm k (Finset.mem_range.mp hk), hbm _ hk₀_lt]
      exact hle k hk
    · rw [hbm k ((Finset.mem_range.mp hk).trans hk₀_lt), hbm _ hk₀_lt]
      exact hlt k hk

/-- Measurability of `Papers.arxiv_2309_05998.blockArgmax`. -/
@[fun_prop]
theorem measurable_blockArgmax {Ω : Type*} [MeasurableSpace Ω] (ℓ : ℕ) {U : ℕ → ℕ → Ω → ℝ}
    {N : ℕ → Ω → ℕ} (hU : ∀ k j, Measurable (U k j)) (hN : ∀ k, Measurable (N k)) :
    Measurable (blockArgmax ℓ U N) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have heq : blockArgmax 0 U N = fun _ ↦ 0 := by
      ext ω; simp [blockArgmax]
    rw [heq]
    exact measurable_const
  · refine measurable_to_countable' fun k₀ ↦ ?_
    by_cases hk₀ : k₀ < ℓ
    · have hpre : blockArgmax ℓ U N ⁻¹' {k₀} =
          (⋂ k ∈ Finset.range ℓ, {ω | blockMax U N k ω ≤ blockMax U N k₀ ω}) ∩
            (⋂ k ∈ Finset.range k₀, {ω | blockMax U N k ω < blockMax U N k₀ ω}) := by
        ext ω
        simp [blockArgmax_eq_iff hℓ, hk₀]
      rw [hpre]
      exact (Finset.measurableSet_biInter _ fun k _ ↦
          measurableSet_le (measurable_blockMax (hU k) (hN k))
            (measurable_blockMax (hU k₀) (hN k₀))).inter
        (Finset.measurableSet_biInter _ fun k _ ↦
          measurableSet_lt (measurable_blockMax (hU k) (hN k))
            (measurable_blockMax (hU k₀) (hN k₀)))
    · have hpre : blockArgmax ℓ U N ⁻¹' {k₀} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro heq
        exact hk₀ (heq ▸ blockArgmax_lt hℓ U N ω)
      rw [hpre]
      exact MeasurableSet.empty

section BlockLaws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Pairwise distinctness of the uniform array `U : ℕ → ℕ → Ω → ℝ`. -/
theorem ae_pairwise_ne_unif {U : ℕ → ℕ → Ω → ℝ}
    (hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, ∀ k₁ j₁ k₂ j₂, (k₁, j₁) ≠ (k₂, j₂) → U k₁ j₁ ω ≠ U k₂ j₂ ω := by
  have hpair := ae_pairwise_ne_of_iIndepFun_uniform hU_ind fun p ↦ hU_law p.1 p.2
  filter_upwards [hpair] with ω hω k₁ j₁ k₂ j₂ hne
  exact hω hne

omit [IsProbabilityMeasure P] in
private lemma iIndepFun_prodMk_of_indepFun {ι : Type*} {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {X : ∀ i, Ω → α i} {Y : ∀ i, Ω → β i}
    (hX_ind : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hY_ind : iIndepFun Y P) (hY_meas : ∀ i, Measurable (Y i))
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P) :
    iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P := by
  classical
  have hprob : IsProbabilityMeasure P := hX_ind.isProbabilityMeasure
  let π (i : ι) : Set (Set Ω) :=
    {s | ∃ (A : Set (α i)) (B : Set (β i)),
      MeasurableSet A ∧ MeasurableSet B ∧ s = (fun ω ↦ (X i ω, Y i ω)) ⁻¹' (A ×ˢ B)}
  have hpi : ∀ i, IsPiSystem (π i) := by
    intro i s hs t ht _
    rcases hs with ⟨A₁, B₁, hA₁, hB₁, rfl⟩
    rcases ht with ⟨A₂, B₂, hA₂, hB₂, rfl⟩
    refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, ?_⟩
    ext ω
    simp [and_left_comm, and_assoc]
  have hgen : ∀ i, MeasurableSpace.comap (fun ω ↦ (X i ω, Y i ω)) inferInstance =
      MeasurableSpace.generateFrom (π i) := by
    intro i
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
    congr 1
    ext s
    simp only [π, Set.mem_image, Set.mem_ofPred_eq, Set.mem_image2]
    constructor
    · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩; exact ⟨A, B, hA, hB, rfl⟩
    · rintro ⟨A, B, hA, hB, rfl⟩; exact ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, rfl⟩
  refine iIndepSets.iIndep (fun i ↦ ((hX_meas i).prodMk (hY_meas i)).comap_le)
    π hpi hgen ?_
  rw [iIndepSets_iff]
  intro S f hf
  choose A B hA hB hf_eq using fun i : S ↦ hf i.1 i.2
  have hf_rew (i : S) : f i.1 = X i.1 ⁻¹' A i ∩ Y i.1 ⁻¹' B i := by
    rw [hf_eq i]
    ext ω
    simp
  have hS_eq : (⋂ i ∈ S, f i) =
      (⋂ i ∈ S, X i ⁻¹' if hi : i ∈ S then A ⟨i, hi⟩ else Set.univ) ∩
      (⋂ i ∈ S, Y i ⁻¹' if hi : i ∈ S then B ⟨i, hi⟩ else Set.univ) := by
    ext ω
    simp only [mem_iInter, mem_inter_iff]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have := h i hi; rw [hf_rew ⟨i, hi⟩] at this; simpa [hi] using this.1
      · have := h i hi; rw [hf_rew ⟨i, hi⟩] at this; simpa [hi] using this.2
    · rintro ⟨h1, h2⟩ i hi
      rw [hf_rew ⟨i, hi⟩]
      exact ⟨by simpa [hi] using h1 i hi, by simpa [hi] using h2 i hi⟩
  let AX : Set (∀ i, α i) :=
    (S : Set ι).pi fun i ↦ if hi : i ∈ S then A ⟨i, hi⟩ else Set.univ
  let BY : Set (∀ i, β i) :=
    (S : Set ι).pi fun i ↦ if hi : i ∈ S then B ⟨i, hi⟩ else Set.univ
  have hAX_meas : MeasurableSet AX :=
    MeasurableSet.pi S.countable_toSet fun i hi ↦ by
      split_ifs with hi'
      · exact hA ⟨i, hi'⟩
      · exact absurd hi hi'
  have hBY_meas : MeasurableSet BY :=
    MeasurableSet.pi S.countable_toSet fun i hi ↦ by
      split_ifs with hi'
      · exact hB ⟨i, hi'⟩
      · exact absurd hi hi'
  have hAX_pre : (fun ω i ↦ X i ω) ⁻¹' AX =
      ⋂ i ∈ S, X i ⁻¹' (if hi : i ∈ S then A ⟨i, hi⟩ else Set.univ) := by
    ext ω; simp [AX]
  have hBY_pre : (fun ω i ↦ Y i ω) ⁻¹' BY =
      ⋂ i ∈ S, Y i ⁻¹' (if hi : i ∈ S then B ⟨i, hi⟩ else Set.univ) := by
    ext ω; simp [BY]
  rw [hS_eq, ← hAX_pre, ← hBY_pre,
    hXY.measure_inter_preimage_eq_mul AX BY hAX_meas hBY_meas,
    hAX_pre, hBY_pre]
  rw [hX_ind.measure_inter_preimage_eq_mul S (fun i hi ↦ by
      by_cases hi' : i ∈ S
      · simp [hi', hA]
      · simp [hi']),
    hY_ind.measure_inter_preimage_eq_mul S (fun i hi ↦ by
      by_cases hi' : i ∈ S
      · simp [hi', hB]
      · simp [hi']),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hXYi : IndepFun (X i) (Y i) P :=
    hXY.comp (measurable_pi_apply i) (measurable_pi_apply i)
  have heq : f i = X i ⁻¹' A ⟨i, hi⟩ ∩ Y i ⁻¹' B ⟨i, hi⟩ := hf_rew ⟨i, hi⟩
  simp only [hi, ↓reduceDIte]
  rw [heq, hXYi.measure_inter_preimage_eq_mul _ _ (hA ⟨i, hi⟩) (hB ⟨i, hi⟩)]

omit [IsProbabilityMeasure P] in
private lemma iIndepFun_blockRows {U : ℕ → ℕ → Ω → ℝ}
    (hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_meas : ∀ k j, Measurable (U k j)) :
    iIndepFun (fun k ω j ↦ U k j ω) P := by
  classical
  let π (k : ℕ) : Set (Set Ω) :=
    {s | ∃ (T : Finset ℕ) (B : ℕ → Set ℝ), (∀ j ∈ T, MeasurableSet (B j)) ∧
      s = ⋂ j ∈ T, U k j ⁻¹' B j}
  have hpi : ∀ k, IsPiSystem (π k) := by
    intro k s hs t ht _
    rcases hs with ⟨T₁, B₁, hB₁, rfl⟩
    rcases ht with ⟨T₂, B₂, hB₂, rfl⟩
    refine ⟨T₁ ∪ T₂, fun j ↦ (if j ∈ T₁ then B₁ j else Set.univ) ∩
        (if j ∈ T₂ then B₂ j else Set.univ), fun j _ ↦ ?_, ?_⟩
    · refine MeasurableSet.inter ?_ ?_
      · split_ifs with h <;> [exact hB₁ j h; exact MeasurableSet.univ]
      · split_ifs with h <;> [exact hB₂ j h; exact MeasurableSet.univ]
    · ext ω
      simp only [mem_inter_iff, mem_iInter, mem_preimage, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ j _
        refine ⟨?_, ?_⟩
        · split_ifs with hj1 <;> [exact h1 j hj1; trivial]
        · split_ifs with hj2 <;> [exact h2 j hj2; trivial]
      · intro h
        refine ⟨fun j hj1 ↦ ?_, fun j hj2 ↦ ?_⟩
        · have := (h j (Or.inl hj1)).1; simpa [hj1] using this
        · have := (h j (Or.inr hj2)).2; simpa [hj2] using this
  have hgen : ∀ k, MeasurableSpace.comap (fun ω j ↦ U k j ω) inferInstance =
      MeasurableSpace.generateFrom (π k) := by
    intro k
    refine le_antisymm ?_ ?_
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun j ↦ ?_
      rw [MeasurableSpace.comap_comp]
      intro s hs
      rcases hs with ⟨A, hA, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨{j}, fun _ ↦ A, fun _ _ ↦ hA, ?_⟩
      ext ω
      simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨T, B, hB, rfl⟩
      exact Finset.measurableSet_biInter _ fun j hj ↦
        ⟨(fun z : ℕ → ℝ ↦ z j) ⁻¹' B j, (measurable_pi_apply j) (hB j hj), rfl⟩
  refine iIndepSets.iIndep (fun k ↦ (measurable_pi_iff.mpr (hU_meas k)).comap_le)
    π hpi hgen ?_
  rw [iIndepSets_iff]
  intro S f hf
  choose T B hB hf_eq using fun k : S ↦ hf k.1 k.2
  let idx : Finset (ℕ × ℕ) :=
    S.biUnion fun k ↦ if hk : k ∈ S then (T ⟨k, hk⟩).image (k, ·) else ∅
  let sets (p : ℕ × ℕ) : Set ℝ :=
    if hk : p.1 ∈ S then B ⟨p.1, hk⟩ p.2 else Set.univ
  have hsets : ∀ p ∈ idx, MeasurableSet (sets p) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hp'⟩
    simp only [hk, ↓reduceDIte, Finset.mem_image] at hp'
    rcases hp' with ⟨j, hj, rfl⟩
    simpa [sets, hk] using hB ⟨k, hk⟩ j hj
  have hS_inter : (⋂ k ∈ S, f k) = ⋂ p ∈ idx, U p.1 p.2 ⁻¹' sets p := by
    ext ω
    simp only [mem_iInter, mem_preimage]
    constructor
    · intro h p hp
      rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hp'⟩
      simp only [hk, ↓reduceDIte, Finset.mem_image] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      have hfk := h k hk
      rw [hf_eq ⟨k, hk⟩] at hfk
      simpa [sets, hk] using mem_iInter.mp (mem_iInter.mp hfk j) hj
    · intro h k hk
      rw [hf_eq ⟨k, hk⟩]
      simp only [mem_iInter, mem_preimage]
      intro j hj
      have hp : (k, j) ∈ idx := by
        refine Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
        simp only [hk, ↓reduceDIte, Finset.mem_image]
        exact ⟨j, hj, rfl⟩
      simpa [sets, hk] using h (k, j) hp
  rw [hS_inter, hU_ind.measure_inter_preimage_eq_mul idx hsets]
  have hdisj : (S : Set ℕ).PairwiseDisjoint fun k ↦
      if hk : k ∈ S then (T ⟨k, hk⟩).image (k, ·) else ∅ := by
    intro k₁ hk₁ k₂ hk₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_coe.mp hk₁, ↓reduceDIte, Finset.mem_image] at hp1
    simp only [Finset.mem_coe.mp hk₂, ↓reduceDIte, Finset.mem_image] at hp2
    rcases hp1 with ⟨j₁, _, rfl⟩
    rcases hp2 with ⟨j₂, _, hEq⟩
    exact hne (Prod.ext_iff.mp hEq).1.symm
  rw [Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  simp only [hk, ↓reduceDIte]
  rw [Finset.prod_image (fun j₁ _ j₂ _ hEq ↦ (Prod.ext_iff.mp hEq).2)]
  have hf_k : f k = ⋂ p ∈ (T ⟨k, hk⟩).image (k, ·), U p.1 p.2 ⁻¹' sets p := by
    rw [hf_eq ⟨k, hk⟩]
    ext ω
    simp [sets, hk]
  rw [hf_k, hU_ind.measure_inter_preimage_eq_mul ((T ⟨k, hk⟩).image (k, ·))
    (fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      simpa [sets, hk] using hB ⟨k, hk⟩ j hj),
    Finset.prod_image (fun j₁ _ j₂ _ hEq ↦ (Prod.ext_iff.mp hEq).2)]

private lemma measurable_ereal_blockMax_pair :
    Measurable (fun z : ℕ × (ℕ → ℝ) ↦ (Finset.range z.1).sup fun j ↦ (z.2 j : EReal)) := by
  let U : ℕ → ℕ → (ℕ × (ℕ → ℝ)) → ℝ := fun _ j z ↦ z.2 j
  let N : ℕ → (ℕ × (ℕ → ℝ)) → ℕ := fun _ z ↦ z.1
  exact measurable_blockMax (U := U) (N := N) (k := 0)
    (fun j ↦ (measurable_pi_apply j).comp measurable_snd) measurable_fst

omit [IsProbabilityMeasure P] in
/-- Measurable a.e. representatives `(X', N', U')` for an i.i.d. enriched sequence `(X k, N k)`
independent of an i.i.d. `Unif[0, 1]` marker array `U`, yielding i.i.d. block triples
`(X' k, N' k, blockMax U' N' k)`. -/
theorem enriched_block_indep_ident {α : Type*} [MeasurableSpace α]
    {X : ℕ → Ω → α} {N : ℕ → Ω → ℕ} {U : ℕ → ℕ → Ω → ℝ}
    (hXN_ind : iIndepFun (fun k ω ↦ (X k ω, N k ω)) P)
    (hXN_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, N k ω)) (fun ω ↦ (X 0 ω, N 0 ω)) P P)
    (hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P)
    (hXNU_ind : IndepFun (fun ω k ↦ (X k ω, N k ω)) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P) :
    ∃ (X' : ℕ → Ω → α) (N' : ℕ → Ω → ℕ) (U' : ℕ → ℕ → Ω → ℝ),
      (∀ k, Measurable (X' k)) ∧ (∀ k, Measurable (N' k)) ∧ (∀ k j, Measurable (U' k j)) ∧
      (∀ k, X k =ᵐ[P] X' k) ∧ (∀ k, N k =ᵐ[P] N' k) ∧ (∀ k j, U k j =ᵐ[P] U' k j) ∧
      iIndepFun (fun k ω ↦ (X' k ω, N' k ω, blockMax U' N' k ω)) P ∧
      (∀ k, IdentDistrib (fun ω ↦ (X' k ω, N' k ω, blockMax U' N' k ω))
        (fun ω ↦ (X' 0 ω, N' 0 ω, blockMax U' N' 0 ω)) P P) ∧
      iIndepFun (fun p : ℕ × ℕ ↦ U' p.1 p.2) P ∧
      (∀ k j, HasLaw (U' k j) (uniformMeasure 0 1) P) := by
  have hprob : IsProbabilityMeasure P := hXN_ind.isProbabilityMeasure
  let XN' (k : ℕ) : Ω → α × ℕ := (hXN_id k).aemeasurable_fst.mk (fun ω ↦ (X k ω, N k ω))
  let X' (k : ℕ) (ω : Ω) : α := (XN' k ω).1
  let N' (k : ℕ) (ω : Ω) : ℕ := (XN' k ω).2
  let U' (k j : ℕ) : Ω → ℝ := (hU_law k j).aemeasurable.mk (U k j)
  have hXN_ae : ∀ k, (fun ω ↦ (X k ω, N k ω)) =ᵐ[P] XN' k :=
    fun k ↦ (hXN_id k).aemeasurable_fst.ae_eq_mk
  have hX_ae : ∀ k, X k =ᵐ[P] X' k := fun k ↦ (hXN_ae k).mono fun ω hω ↦ congrArg Prod.fst hω
  have hN_ae : ∀ k, N k =ᵐ[P] N' k := fun k ↦ (hXN_ae k).mono fun ω hω ↦ congrArg Prod.snd hω
  have hU_ae_p : ∀ p : ℕ × ℕ, U p.1 p.2 =ᵐ[P] U' p.1 p.2 :=
    fun p ↦ (hU_law p.1 p.2).aemeasurable.ae_eq_mk
  have hX'_meas : ∀ k, Measurable (X' k) :=
    fun k ↦ measurable_fst.comp (hXN_id k).aemeasurable_fst.measurable_mk
  have hN'_meas : ∀ k, Measurable (N' k) :=
    fun k ↦ measurable_snd.comp (hXN_id k).aemeasurable_fst.measurable_mk
  have hU'_meas : ∀ k j, Measurable (U' k j) :=
    fun k j ↦ (hU_law k j).aemeasurable.measurable_mk
  have hXN'_ind : iIndepFun XN' P := hXN_ind.congr hXN_ae
  have hXN'_id : ∀ k, IdentDistrib (XN' k) (XN' 0) P P := fun k ↦
    (IdentDistrib.of_ae_eq (hXN_id k).aemeasurable_fst.measurable_mk.aemeasurable
      (hXN_ae k).symm).trans
      ((hXN_id k).trans
        (IdentDistrib.of_ae_eq (hXN_id 0).aemeasurable_fst (hXN_ae 0)))
  have hU'_ind : iIndepFun (fun p : ℕ × ℕ ↦ U' p.1 p.2) P := hU_ind.congr hU_ae_p
  have hU'_law : ∀ k j, HasLaw (U' k j) (uniformMeasure 0 1) P :=
    fun k j ↦ (hU_law k j).congr (hU_ae_p (k, j)).symm
  have hU'_rows_ind : iIndepFun (fun k ω j ↦ U' k j ω) P :=
    iIndepFun_blockRows hU'_ind hU'_meas
  have hXN_fun_ae : (fun ω k ↦ (X k ω, N k ω)) =ᵐ[P] (fun ω k ↦ XN' k ω) := by
    filter_upwards [ae_all_iff.mpr hXN_ae] with ω hω
    exact funext hω
  have hU_fun_ae : (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) =ᵐ[P]
      (fun ω (p : ℕ × ℕ) ↦ U' p.1 p.2 ω) := by
    filter_upwards [ae_all_iff.mpr hU_ae_p] with ω hω
    exact funext hω
  have hXNU'_ind : IndepFun (fun ω k ↦ XN' k ω) (fun ω (p : ℕ × ℕ) ↦ U' p.1 p.2 ω) P :=
    hXNU_ind.congr hXN_fun_ae hU_fun_ae
  have hXNU'_rows_ind : IndepFun (fun ω k ↦ XN' k ω) (fun ω k j ↦ U' k j ω) P := by
    let φ : (ℕ × ℕ → ℝ) → (ℕ → ℕ → ℝ) := fun f k j ↦ f (k, j)
    have hφ : Measurable φ :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k, j)
    exact hXNU'_ind.comp measurable_id hφ
  have hpair_ind : iIndepFun (fun k ω ↦ (XN' k ω, fun j ↦ U' k j ω)) P :=
    iIndepFun_prodMk_of_indepFun hXN'_ind (fun k ↦ (hXN_id k).aemeasurable_fst.measurable_mk)
      hU'_rows_ind (fun k ↦ measurable_pi_iff.mpr (hU'_meas k)) hXNU'_rows_ind
  let collapse (k : ℕ) (z : (α × ℕ) × (ℕ → ℝ)) : α × ℕ × EReal :=
    (z.1.1, z.1.2, (Finset.range z.1.2).sup fun j ↦ (z.2 j : EReal))
  have hcollapse_meas : ∀ k, Measurable (collapse k) := fun k ↦
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        (measurable_ereal_blockMax_pair.comp ((measurable_snd.comp measurable_fst).prodMk
          measurable_snd)))
  have hblocks_ind : iIndepFun (fun k ω ↦ (X' k ω, N' k ω, blockMax U' N' k ω)) P := by
    simpa only [collapse, blockMax_def, Function.comp_def, X', N'] using
      hpair_ind.comp collapse hcollapse_meas
  have hblocks_id : ∀ k, IdentDistrib (fun ω ↦ (X' k ω, N' k ω, blockMax U' N' k ω))
      (fun ω ↦ (X' 0 ω, N' 0 ω, blockMax U' N' 0 ω)) P P := by
    intro k
    have hU'_row_ind : ∀ m, iIndepFun (fun j ω ↦ U' m j ω) P := fun m ↦
      hU'_ind.precomp (g := fun j ↦ (m, j)) fun _ _ h ↦ (Prod.ext_iff.mp h).2
    have hU'_row_id : IdentDistrib (fun ω j ↦ U' k j ω) (fun ω j ↦ U' 0 j ω) P P :=
      IdentDistrib.pi (fun j ↦ (hU'_law k j).identDistrib (hU'_law 0 j))
        (hU'_row_ind k) (hU'_row_ind 0)
    have hpair_k0 : IndepFun (XN' k) (fun ω j ↦ U' k j ω) P :=
      hXNU'_rows_ind.comp (measurable_pi_apply k) (measurable_pi_apply k)
    have hpair_00 : IndepFun (XN' 0) (fun ω j ↦ U' 0 j ω) P :=
      hXNU'_rows_ind.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
    have hprod_id := (hXN'_id k).prodMk hU'_row_id hpair_k0 hpair_00
    exact hprod_id.comp (hcollapse_meas 0)
  exact ⟨X', N', U', hX'_meas, hN'_meas, hU'_meas, hX_ae, hN_ae,
    fun k j ↦ hU_ae_p (k, j), hblocks_ind, hblocks_id, hU'_ind, hU'_law⟩

omit [IsProbabilityMeasure P] in
/-- Mutual independence of the block maxima `Papers.arxiv_2309_05998.blockMax U N`. -/
theorem iIndepFun_blockMax {N : ℕ → Ω → ℕ} {U : ℕ → ℕ → Ω → ℝ}
    (hN_ind : iIndepFun N P) (hN_id : ∀ k, IdentDistrib (N k) (N 0) P P)
    (hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P)
    (hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P) :
    iIndepFun (blockMax U N) P := by
  have hprob : IsProbabilityMeasure P := hN_ind.isProbabilityMeasure
  let X : ℕ → Ω → Unit := fun _ _ ↦ ()
  have hXN_ind : iIndepFun (fun k ω ↦ (X k ω, N k ω)) P :=
    hN_ind.comp (fun _ n ↦ ((), n)) (fun _ ↦ measurable_const.prodMk measurable_id)
  have hXN_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, N k ω)) (fun ω ↦ (X 0 ω, N 0 ω)) P P :=
    fun k ↦ (hN_id k).comp (measurable_const.prodMk measurable_id)
  have hXNU_ind : IndepFun (fun ω k ↦ (X k ω, N k ω)) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P :=
    hNU_ind.comp (measurable_pi_iff.mpr fun k ↦ measurable_const.prodMk (measurable_pi_apply k))
      measurable_id
  obtain ⟨_, N', U', _, _, _, _, hN_ae, hU_ae, hblocks_ind, _, _, _⟩ :=
    enriched_block_indep_ident hXN_ind hXN_id hU_ind hU_law hXNU_ind
  have hbm'_ind : iIndepFun (blockMax U' N') P :=
    hblocks_ind.comp (fun _ z ↦ z.2.2) (fun _ ↦ measurable_snd.comp measurable_snd)
  refine hbm'_ind.congr fun k ↦ ?_
  have hU_row_ae : ∀ᵐ ω ∂P, ∀ j, U' k j ω = U k j ω :=
    ae_all_iff.mpr fun j ↦ (hU_ae k j).symm
  filter_upwards [(hN_ae k).symm, hU_row_ae] with ω hNω hUω
  simp only [blockMax_def, hNω, hUω]

omit [IsProbabilityMeasure P] in
/-- Identical distribution of the block maxima `Papers.arxiv_2309_05998.blockMax U N k`. -/
theorem identDistrib_blockMax {N : ℕ → Ω → ℕ} {U : ℕ → ℕ → Ω → ℝ}
    (hN_ind : iIndepFun N P) (hN_id : ∀ k, IdentDistrib (N k) (N 0) P P)
    (hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P)
    (hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P) (k : ℕ) :
    IdentDistrib (blockMax U N k) (blockMax U N 0) P P := by
  have hprob : IsProbabilityMeasure P := hN_ind.isProbabilityMeasure
  let X : ℕ → Ω → Unit := fun _ _ ↦ ()
  have hXN_ind : iIndepFun (fun k ω ↦ (X k ω, N k ω)) P :=
    hN_ind.comp (fun _ n ↦ ((), n)) (fun _ ↦ measurable_const.prodMk measurable_id)
  have hXN_id : ∀ m, IdentDistrib (fun ω ↦ (X m ω, N m ω)) (fun ω ↦ (X 0 ω, N 0 ω)) P P :=
    fun m ↦ (hN_id m).comp (measurable_const.prodMk measurable_id)
  have hXNU_ind : IndepFun (fun ω k ↦ (X k ω, N k ω)) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P :=
    hNU_ind.comp (measurable_pi_iff.mpr fun m ↦ measurable_const.prodMk (measurable_pi_apply m))
      measurable_id
  obtain ⟨_, N', U', _, hN'_meas, hU'_meas, _, hN_ae, hU_ae, _, hblocks_id, _, _⟩ :=
    enriched_block_indep_ident hXN_ind hXN_id hU_ind hU_law hXNU_ind
  have hbm'_id : IdentDistrib (blockMax U' N' k) (blockMax U' N' 0) P P :=
    (hblocks_id k).comp (measurable_snd.comp measurable_snd)
  have hcongr (m : ℕ) : blockMax U' N' m =ᵐ[P] blockMax U N m := by
    have hU_row_ae : ∀ᵐ ω ∂P, ∀ j, U' m j ω = U m j ω :=
      ae_all_iff.mpr fun j ↦ (hU_ae m j).symm
    filter_upwards [(hN_ae m).symm, hU_row_ae] with ω hNω hUω
    simp only [blockMax_def, hNω, hUω]
  have hk_meas : AEMeasurable (blockMax U' N' k) P :=
    (measurable_blockMax (hU'_meas k) (hN'_meas k)).aemeasurable
  have h0_meas : AEMeasurable (blockMax U' N' 0) P :=
    (measurable_blockMax (hU'_meas 0) (hN'_meas 0)).aemeasurable
  exact ((IdentDistrib.of_ae_eq hk_meas (hcongr k)).symm.trans hbm'_id).trans
    (IdentDistrib.of_ae_eq h0_meas (hcongr 0))

/-- CDF (`<` form) of a single block maximum `Papers.arxiv_2309_05998.blockMax U N k` on `[0, 1]`,
given by the probability generating function `pgf (N 0) P s` (including at `s = 0`). -/
theorem measure_blockMax_lt_eq_pgf {N : ℕ → Ω → ℕ} {U : ℕ → ℕ → Ω → ℝ}
    (hN_id : ∀ k, IdentDistrib (N k) (N 0) P P)
    (hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P)
    (hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P)
    (k : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P {ω | blockMax U N k ω < (s : EReal)} = ENNReal.ofReal (pgf (N 0) P s) := by
  let N' : Ω → ℕ := (hN_id k).aemeasurable_fst.mk (N k)
  let U' (j : ℕ) : Ω → ℝ := (hU_law k j).aemeasurable.mk (U k j)
  have hN_ae : N k =ᵐ[P] N' := (hN_id k).aemeasurable_fst.ae_eq_mk
  have hU_ae : ∀ j, U k j =ᵐ[P] U' j := fun j ↦ (hU_law k j).aemeasurable.ae_eq_mk
  have hN'_meas : Measurable N' := (hN_id k).aemeasurable_fst.measurable_mk
  have hU'_meas : ∀ j, Measurable (U' j) := fun j ↦ (hU_law k j).aemeasurable.measurable_mk
  have hU'_ind : iIndepFun U' P :=
    (hU_ind.precomp (g := fun j ↦ (k, j)) fun _ _ h ↦ (Prod.ext_iff.mp h).2).congr hU_ae
  have hU'_law : ∀ j, HasLaw (U' j) (uniformMeasure 0 1) P :=
    fun j ↦ (hU_law k j).congr (hU_ae j).symm
  have hNU_row : IndepFun (N k) (fun ω j ↦ U k j ω) P :=
    hNU_ind.comp (measurable_pi_apply k)
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k, j))
  have hNU'_row : IndepFun N' (fun ω j ↦ U' j ω) P :=
    hNU_row.congr hN_ae (by
      filter_upwards [ae_all_iff.mpr hU_ae] with ω hω
      exact funext hω)
  have hcongr : {ω | blockMax U N k ω < (s : EReal)} =ᵐ[P]
      ⋃ n : ℕ, {ω | N' ω = n} ∩ {ω | ∀ j < n, U' j ω < s} := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [hN_ae, ae_all_iff.mpr hU_ae] with ω hNω hUω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left',
      blockMax_lt_coe_iff, hNω, hUω]
  have hmeas_part : ∀ n : ℕ, MeasurableSet ({ω | N' ω = n} ∩ {ω | ∀ j < n, U' j ω < s}) :=
    fun n ↦ (hN'_meas (measurableSet_singleton n)).inter (by
      rw [show {ω | ∀ j < n, U' j ω < s} = ⋂ j ∈ Finset.range n, U' j ⁻¹' Iio s by
        ext ω; simp]
      exact Finset.measurableSet_biInter _ fun j _ ↦ (hU'_meas j) measurableSet_Iio)
  have hdisj : Pairwise fun n m ↦
      Disjoint ({ω | N' ω = n} ∩ {ω | ∀ j < n, U' j ω < s})
        ({ω | N' ω = m} ∩ {ω | ∀ j < m, U' j ω < s}) := fun n m hnm ↦
    Set.disjoint_left.mpr fun ω hn hm ↦ hnm (hn.1.symm.trans hm.1)
  have hterm : ∀ n : ℕ,
      P ({ω | N' ω = n} ∩ {ω | ∀ j < n, U' j ω < s}) =
        P {ω | N 0 ω = n} * ENNReal.ofReal (s ^ n) := by
    intro n
    let T : Set (ℕ → ℝ) := {z | ∀ j < n, z j < s}
    have hT_meas : MeasurableSet T := by
      rw [show T = ⋂ j ∈ Finset.range n, (fun z : ℕ → ℝ ↦ z j) ⁻¹' Iio s by ext z; simp [T]]
      exact Finset.measurableSet_biInter _ fun j _ ↦ (measurable_pi_apply j) measurableSet_Iio
    change P (N' ⁻¹' {n} ∩ (fun ω j ↦ U' j ω) ⁻¹' T) = _
    rw [hNU'_row.measure_inter_preimage_eq_mul {n} T (measurableSet_singleton n) hT_meas]
    have hN'_eq : P (N' ⁻¹' {n}) = P {ω | N 0 ω = n} := by
      have hN'0 : IdentDistrib N' (N 0) P P :=
        (IdentDistrib.of_ae_eq hN'_meas.aemeasurable hN_ae.symm).trans (hN_id k)
      rw [← Measure.map_apply hN'_meas (measurableSet_singleton n), hN'0.map_eq,
        Measure.map_apply_of_aemeasurable (hN_id 0).aemeasurable_fst (measurableSet_singleton n)]
      rfl
    have hT_prob : P ((fun ω j ↦ U' j ω) ⁻¹' T) = ENNReal.ofReal (s ^ n) := by
      have hpre : (fun ω j ↦ U' j ω) ⁻¹' T =
          ⋂ j ∈ Finset.range n, U' j ⁻¹' Iio s := by
        ext ω; simp [T]
      rw [hpre, hU'_ind.measure_inter_preimage_eq_mul (Finset.range n)
          (fun j _ ↦ measurableSet_Iio)]
      have hcoord : ∀ j : ℕ, P (U' j ⁻¹' Iio s) = ENNReal.ofReal s := fun j ↦ by
        rw [← Measure.map_apply (hU'_meas j) measurableSet_Iio, (hU'_law j).map_eq,
          uniformMeasure_Iio zero_lt_one hs.2, sub_zero, sub_zero, div_one]
      simp_rw [hcoord, Finset.prod_const, Finset.card_range]
      exact (ENNReal.ofReal_pow hs.1 n).symm
    rw [hN'_eq, hT_prob]
  rw [measure_congr hcongr, measure_iUnion hdisj hmeas_part]
  simp_rw [hterm]
  have hp_real : ∀ n : ℕ, P {ω | N 0 ω = n} = ENNReal.ofReal ((P.map (N 0)).real {n}) := by
    intro n
    have hmap_eq : (P.map (N 0)) {n} = P {ω | N 0 ω = n} :=
      Measure.map_apply_of_aemeasurable (hN_id 0).aemeasurable_fst (measurableSet_singleton n)
    rw [← hmap_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hp_real, ← ENNReal.ofReal_mul measureReal_nonneg]
  have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hsum := hasSum_pgf (P.map (N 0)) habs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg measureReal_nonneg (pow_nonneg hs.1 n))
    hsum.summable, hsum.tsum_eq, pgf_map (hN_id 0).aemeasurable_fst]

/-- CDF (`≤` form) of a single block maximum `Papers.arxiv_2309_05998.blockMax U N k` on `[0, 1]`.
-/
theorem measure_blockMax_le_eq_pgf {N : ℕ → Ω → ℕ} {U : ℕ → ℕ → Ω → ℝ}
    (hN_id : ∀ k, IdentDistrib (N k) (N 0) P P)
    (hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P)
    (hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P)
    (k : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P {ω | blockMax U N k ω ≤ (s : EReal)} = ENNReal.ofReal (pgf (N 0) P s) := by
  have hnull_sing : P {ω | blockMax U N k ω = (s : EReal)} = 0 := by
    refine measure_mono_null (t := ⋃ j : ℕ, {ω | U k j ω = s}) (fun ω hω ↦ ?_) ?_
    · change blockMax U N k ω = (s : EReal) at hω
      have hpos : 0 < N k ω := Nat.pos_of_ne_zero fun h0 ↦ by
        have hbot : blockMax U N k ω = ⊥ := (blockMax_eq_bot_iff U N k ω).mpr h0
        rw [hbot] at hω
        exact EReal.bot_ne_coe s hω
      obtain ⟨j, _, hmax⟩ := Finset.exists_mem_eq_sup'
        (Finset.nonempty_range_iff.mpr hpos.ne') (fun j ↦ (U k j ω : EReal))
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      have hsup : (Finset.range (N k ω)).sup' (Finset.nonempty_range_iff.mpr hpos.ne')
          (fun j ↦ (U k j ω : EReal)) = blockMax U N k ω :=
        Finset.sup'_eq_sup _ _
      exact EReal.coe_injective (hmax.symm.trans (hsup.trans hω))
    · refine measure_iUnion_null fun j ↦ ?_
      have hmap : P {ω | U k j ω = s} = (uniformMeasure 0 1) {s} := by
        rw [← (hU_law k j).map_eq, Measure.map_apply_of_aemeasurable (hU_law k j).aemeasurable
          (measurableSet_singleton s)]
        rfl
      rw [hmap, uniformMeasure_apply]
      simp [measure_mono_null Set.inter_subset_left (measure_singleton s)]
  have heq : {ω | blockMax U N k ω ≤ (s : EReal)} =ᵐ[P]
      {ω | blockMax U N k ω < (s : EReal)} := by
    refine ae_eq_set_of_ae ?_
    have hne : ∀ᵐ ω ∂P, blockMax U N k ω ≠ (s : EReal) :=
      ae_iff.mpr (by simpa [Set.compl_ofPred] using hnull_sing)
    filter_upwards [hne] with ω hω
    exact (lt_iff_le_and_ne.trans (and_iff_left hω)).symm
  rw [measure_congr heq, measure_blockMax_lt_eq_pgf hN_id hU_ind hU_law hNU_ind k hs]

private lemma measurable_pgf_ite {X : Ω → ℕ} (hX : AEMeasurable X P) :
    Measurable (fun s : ℝ ↦ if s ∈ Icc (0 : ℝ) 1 then pgf X P s else 0) := by
  have heq : (fun s : ℝ ↦ if s ∈ Icc (0 : ℝ) 1 then pgf X P s else 0) =
      fun s : ℝ ↦ if s ∈ Icc (0 : ℝ) 1 then ∑' n : ℕ, (P.map X).real {n} * s ^ n else 0 := by
    ext s
    split_ifs with hs
    · have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      rw [← pgf_map hX, pgf_eq_tsum (P.map X) habs]
    · rfl
  rw [heq]
  refine measurable_of_tendsto_metrizable
    (f := fun K s ↦ if s ∈ Icc (0 : ℝ) 1 then
      ∑ n ∈ Finset.range K, (P.map X).real {n} * s ^ n else 0)
    (fun K ↦ Measurable.ite measurableSet_Icc (by fun_prop) measurable_const) ?_
  rw [tendsto_pi_nhds]
  intro s
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · simp only [hs, ↓reduceIte]
    have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    have hsum := hasSum_pgf (P.map X) habs
    simpa only [← hsum.tsum_eq] using hsum.tendsto_sum_nat
  · simp [hs]

private lemma toReal_mem_Icc_of_mem_Icc_ereal {s : EReal} (hs : s ∈ Icc (0 : EReal) 1) :
    s.toReal ∈ Icc (0 : ℝ) 1 := by
  refine ⟨EReal.toReal_nonneg hs.1, ?_⟩
  have hbot : s ≠ ⊥ := fun h ↦ by
    have hle : (0 : EReal) ≤ ⊥ := h ▸ hs.1
    exact EReal.zero_ne_bot (le_antisymm hle bot_le)
  simpa only [EReal.toReal_one] using
    EReal.toReal_le_toReal hs.2 hbot (EReal.coe_ne_top 1)

/-- Measurability of the real block-maximum density factor `c * (pgf X P s) ^ k` supported on
`[0, 1]`. -/
theorem measurable_blockMax_density_real_factor {X : Ω → ℕ} (hX : AEMeasurable X P)
    (c : ℝ) (k : ℕ) :
    Measurable (fun s : ℝ ↦ if s ∈ Icc (0 : ℝ) 1 then
      ENNReal.ofReal (c * (pgf X P s) ^ k) else 0) := by
  have heq : (fun s : ℝ ↦ if s ∈ Icc (0 : ℝ) 1 then
      ENNReal.ofReal (c * (pgf X P s) ^ k) else 0) =
      fun s : ℝ ↦ if s ∈ Icc (0 : ℝ) 1 then
        ENNReal.ofReal (c *
          (if s ∈ Icc (0 : ℝ) 1 then pgf X P s else 0) ^ k) else 0 := by
    ext s
    split_ifs with hs <;> simp
  rw [heq]
  exact Measurable.ite measurableSet_Icc
    ((measurable_const.mul ((measurable_pgf_ite hX).pow_const k)).ennreal_ofReal)
    measurable_const

/-- Measurability of the `EReal` block-maximum density factor `c * (pgf X P s.toReal) ^ k`
supported on `[0, 1]`. -/
theorem measurable_blockMax_density_ereal_factor {X : Ω → ℕ} (hX : AEMeasurable X P)
    (c : ℝ) (k : ℕ) :
    Measurable (fun s : EReal ↦ if s ∈ Icc (0 : EReal) 1 then
      ENNReal.ofReal (c * (pgf X P s.toReal) ^ k) else 0) := by
  have heq : (fun s : EReal ↦ if s ∈ Icc (0 : EReal) 1 then
      ENNReal.ofReal (c * (pgf X P s.toReal) ^ k) else 0) =
      fun s : EReal ↦ if s ∈ Icc (0 : EReal) 1 then
        ENNReal.ofReal (c *
          (if s.toReal ∈ Icc (0 : ℝ) 1 then pgf X P s.toReal else 0) ^ k) else 0 := by
    ext s
    split_ifs with hs hsr
    · rfl
    · exact absurd (toReal_mem_Icc_of_mem_Icc_ereal hs) hsr
    · rfl
  rw [heq]
  exact Measurable.ite measurableSet_Icc
    ((measurable_const.mul
      (((measurable_pgf_ite hX).comp measurable_ereal_toReal).pow_const k)).ennreal_ofReal)
    measurable_const

omit [IsProbabilityMeasure P] in
/-- Almost surely under `P`, whenever `0 < N k ω`, `(blockMax U N k ω).toReal` lies in `(0, 1]`. -/
theorem ae_toReal_blockMax_mem_Ioc {U : ℕ → ℕ → Ω → ℝ} {N : ℕ → Ω → ℕ}
    (hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P) (k : ℕ) :
    ∀ᵐ ω ∂P, 0 < N k ω → (blockMax U N k ω).toReal ∈ Ioc (0 : ℝ) 1 := by
  have haeU : ∀ᵐ ω ∂P, ∀ j : ℕ, U k j ω ∈ Ioc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    have hnull : P ((U k j) ⁻¹' (Ioc (0 : ℝ) 1)ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable (hU_law k j).aemeasurable measurableSet_Ioc.compl,
        (hU_law k j).map_eq]
      exact ae_iff.mp ae_mem_Ioc_uniformMeasure
    exact ae_iff.mpr hnull
  filter_upwards [haeU] with ω hω hpos
  have hle : blockMax U N k ω ≤ (1 : EReal) :=
    (blockMax_le_coe_iff U N k ω 1).mpr fun j _ ↦ (hω j).2
  have hlt : (0 : EReal) < blockMax U N k ω :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (hω 0).1)
      (Finset.le_sup (f := fun j ↦ (U k j ω : EReal)) (Finset.mem_range.mpr hpos))
  have hne_bot : blockMax U N k ω ≠ ⊥ :=
    fun h ↦ hpos.ne' ((blockMax_eq_bot_iff U N k ω).mp h)
  refine ⟨?_, ?_⟩
  · rw [← EReal.coe_lt_coe_iff, coe_toReal_blockMax_of_pos U N hpos]
    exact hlt
  · simpa only [EReal.toReal_one] using
      EReal.toReal_le_toReal hle hne_bot (EReal.coe_ne_top 1)

end BlockLaws

end BlockMax

end Papers.arxiv_2309_05998
