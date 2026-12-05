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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.IdentDistribIndep

/-!
# Maxima and Tie-Breaking Argmax of Independent Uniform Markers

This module formalizes the classical maximum law (`\eqref{classic}` in Section 3) and the
uniform-marker tie-breaking argmax symmetry underlying Sections 2
and 4 of Jan Lukas Igelbrink and Jasper Ischebeck, *Ancestral reproductive bias in
continuous-time branching trees under various sampling schemes* (`arXiv:2309.05998`,
`II.tex`).

## Main declarations

- `Papers.arxiv_2309_05998.finMaxEReal`, `Papers.arxiv_2309_05998.finMaxReal`: extended-real
  and real maxima
  of finite tuples `Fin ℓ → ℝ` (with `⊥` at `ℓ = 0`).
- `Papers.arxiv_2309_05998.finArgmax`, `Papers.arxiv_2309_05998.finsetArgmax`: deterministic
  tie-breaking
  argmax on `Fin ℓ` (first index) and on `Finset α` for `[Encodable α]` (minimum
  `Encodable.encode`).
- `Papers.arxiv_2309_05998.ae_pairwise_ne_of_iIndepFun_uniform`: almost sure pairwise
  distinctness of a
  countable independent family of `Unif[0, 1]` random variables.
- `Papers.arxiv_2309_05998.measure_finMaxEReal_lt`,
  `Papers.arxiv_2309_05998.measure_finMaxReal_lt`,
  `Papers.arxiv_2309_05998.measure_finMaxReal_le`,
  `Papers.arxiv_2309_05998.map_finMaxReal_uniformMeasure`:
  cumulative distribution `s ^ ℓ` on `[0, 1]` and Lebesgue density `ℓ * s ^ (ℓ - 1) 1_{(0, 1]}`
  for the maximum of `ℓ` independent `Unif[0, 1]` variables.
- `Papers.arxiv_2309_05998.measure_finArgmax_eq_and_finMaxReal_mem`,
  `Papers.arxiv_2309_05998.measure_finArgmax_eq`,
  `Papers.arxiv_2309_05998.indepFun_finArgmax_finMaxReal`:
  uniformity of `finArgmax` on `Fin ℓ` and independence from `finMaxReal`.
- `Papers.arxiv_2309_05998.measure_finsetArgmax_eq_and_sup'_mem`,
  `Papers.arxiv_2309_05998.measure_finsetArgmax_eq`,
  `Papers.arxiv_2309_05998.indepFun_finsetArgmax_sup'`,
  `Papers.arxiv_2309_05998.measure_inter_finsetArgmax_eq_and_sup'_mem`,
  `Papers.arxiv_2309_05998.measure_finsetArgmax_eq_given_indepFun`: uniformity of `finsetArgmax`,
  independence from `Finset.sup'`, and conditioning on an independent event or random finite set.

## Source correspondence

- `II.tex`:
  - Section 2 (`II.tex:147`) and Section 4 (`II.tex:240-254`):
    `Papers.arxiv_2309_05998.finsetArgmax`, `Papers.arxiv_2309_05998.measure_finsetArgmax_eq`,
    `Papers.arxiv_2309_05998.measure_inter_finsetArgmax_eq_and_sup'_mem`,
    `Papers.arxiv_2309_05998.measure_finsetArgmax_eq_given_indepFun`.
  - Section 3 (`\label{maxmarkers}`, `\eqref{classic}`, `II.tex:199-203`):
    `Papers.arxiv_2309_05998.finMaxEReal`, `Papers.arxiv_2309_05998.finMaxReal`,
    `Papers.arxiv_2309_05998.finArgmax`, `Papers.arxiv_2309_05998.measure_finMaxEReal_lt`,
    `Papers.arxiv_2309_05998.map_finMaxReal_uniformMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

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

section FiniteMax

/-- Extended-real maximum of a finite tuple `x : Fin ℓ → ℝ`, returning `⊥` when `ℓ = 0`. -/
def finMaxEReal (ℓ : ℕ) (x : Fin ℓ → ℝ) : EReal :=
  Finset.univ.sup fun i ↦ (x i : EReal)

/-- Definitional unfolding of `Papers.arxiv_2309_05998.finMaxEReal`. -/
theorem finMaxEReal_def (ℓ : ℕ) (x : Fin ℓ → ℝ) :
    finMaxEReal ℓ x = Finset.univ.sup fun i ↦ (x i : EReal) := rfl

@[simp, grind =]
theorem finMaxEReal_zero (x : Fin 0 → ℝ) : finMaxEReal 0 x = ⊥ := by
  simp [finMaxEReal_def]

@[simp, grind =]
theorem finMaxEReal_le_iff {ℓ : ℕ} {x : Fin ℓ → ℝ} {a : EReal} :
    finMaxEReal ℓ x ≤ a ↔ ∀ i : Fin ℓ, (x i : EReal) ≤ a := by
  simp [finMaxEReal_def, Finset.sup_le_iff]

@[simp, grind =]
theorem finMaxEReal_lt_coe_iff {ℓ : ℕ} {x : Fin ℓ → ℝ} {s : ℝ} :
    finMaxEReal ℓ x < (s : EReal) ↔ ∀ i : Fin ℓ, x i < s := by
  simp [finMaxEReal_def, Finset.sup_lt_iff (EReal.bot_lt_coe s)]

/-- Every coordinate is bounded above by `Papers.arxiv_2309_05998.finMaxEReal`. -/
theorem le_finMaxEReal {ℓ : ℕ} (x : Fin ℓ → ℝ) (i : Fin ℓ) :
    (x i : EReal) ≤ finMaxEReal ℓ x :=
  Finset.le_sup (f := fun j : Fin ℓ ↦ (x j : EReal)) (Finset.mem_univ i)

/-- `Papers.arxiv_2309_05998.finMaxEReal` is always strictly below `⊤`. -/
theorem finMaxEReal_lt_top {ℓ : ℕ} (x : Fin ℓ → ℝ) : finMaxEReal ℓ x < ⊤ := by
  rw [finMaxEReal_def, Finset.sup_lt_iff (bot_lt_top : (⊥ : EReal) < ⊤)]
  exact fun i _ ↦ EReal.coe_lt_top (x i)

/-- For `0 < ℓ`, `Papers.arxiv_2309_05998.finMaxEReal` never equals `⊥`. -/
theorem finMaxEReal_ne_bot_of_pos {ℓ : ℕ} (hℓ : 0 < ℓ) (x : Fin ℓ → ℝ) :
    finMaxEReal ℓ x ≠ ⊥ := by
  intro hbot
  have hle : ((x ⟨0, hℓ⟩ : ℝ) : EReal) ≤ ⊥ := hbot ▸ le_finMaxEReal x ⟨0, hℓ⟩
  exact (EReal.bot_lt_coe (x ⟨0, hℓ⟩)).not_ge hle

/-- Measurability of `Papers.arxiv_2309_05998.finMaxEReal`. -/
@[fun_prop]
theorem measurable_finMaxEReal (ℓ : ℕ) : Measurable (finMaxEReal ℓ) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [show finMaxEReal 0 = fun _ ↦ ⊥ from funext finMaxEReal_zero]
    exact measurable_const
  · have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    have heq : finMaxEReal ℓ =
        (Finset.univ : Finset (Fin ℓ)).sup' hne (fun i x ↦ (x i : EReal)) := by
      ext x
      rw [finMaxEReal_def, ← Finset.sup'_eq_sup hne]
      simp [Finset.sup'_apply]
    rw [heq]
    exact Finset.measurable_sup' hne fun i _ ↦ (measurable_pi_apply i).coe_real_ereal

/-- Real-valued maximum of a nonempty finite tuple `x : Fin ℓ → ℝ`. -/
def finMaxReal {ℓ : ℕ} (hℓ : 0 < ℓ) (x : Fin ℓ → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ x

/-- Definitional unfolding of `Papers.arxiv_2309_05998.finMaxReal`. -/
theorem finMaxReal_def {ℓ : ℕ} (hℓ : 0 < ℓ) (x : Fin ℓ → ℝ) :
    finMaxReal hℓ x = Finset.univ.sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ x := rfl

/-- Every coordinate is bounded above by `Papers.arxiv_2309_05998.finMaxReal`. -/
theorem le_finMaxReal {ℓ : ℕ} (hℓ : 0 < ℓ) (x : Fin ℓ → ℝ) (i : Fin ℓ) :
    x i ≤ finMaxReal hℓ x :=
  Finset.le_sup' x (Finset.mem_univ i)

@[simp, grind =]
theorem finMaxReal_le_iff {ℓ : ℕ} (hℓ : 0 < ℓ) {x : Fin ℓ → ℝ} {s : ℝ} :
    finMaxReal hℓ x ≤ s ↔ ∀ i : Fin ℓ, x i ≤ s :=
  ⟨fun h i ↦ (le_finMaxReal hℓ x i).trans h,
    fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩

@[simp, grind =]
theorem finMaxReal_lt_iff {ℓ : ℕ} (hℓ : 0 < ℓ) {x : Fin ℓ → ℝ} {s : ℝ} :
    finMaxReal hℓ x < s ↔ ∀ i : Fin ℓ, x i < s := by
  refine ⟨fun h i ↦ (le_finMaxReal hℓ x i).trans_lt h, fun h ↦ ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ x
  rw [finMaxReal_def, hi]
  exact h i

@[simp, grind =]
theorem coe_finMaxReal {ℓ : ℕ} (hℓ : 0 < ℓ) (x : Fin ℓ → ℝ) :
    (finMaxReal hℓ x : EReal) = finMaxEReal ℓ x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ x
    rw [finMaxReal_def, hi]
    exact le_finMaxEReal x i
  · exact finMaxEReal_le_iff.mpr fun i ↦ EReal.coe_le_coe_iff.mpr (le_finMaxReal hℓ x i)

@[simp, grind =]
theorem toReal_finMaxEReal {ℓ : ℕ} (hℓ : 0 < ℓ) (x : Fin ℓ → ℝ) :
    (finMaxEReal ℓ x).toReal = finMaxReal hℓ x := by
  rw [← coe_finMaxReal hℓ x, EReal.toReal_coe]

/-- Measurability of `Papers.arxiv_2309_05998.finMaxReal`. -/
@[fun_prop]
theorem measurable_finMaxReal {ℓ : ℕ} (hℓ : 0 < ℓ) : Measurable (finMaxReal hℓ) := by
  have heq : finMaxReal hℓ = fun x ↦ (finMaxEReal ℓ x).toReal := by
    ext x
    exact (toReal_finMaxEReal hℓ x).symm
  rw [heq]
  exact (measurable_finMaxEReal ℓ).ereal_toReal

/-- First index in `Fin ℓ` attaining `Papers.arxiv_2309_05998.finMaxReal`. -/
def finArgmax {ℓ : ℕ} (hℓ : 0 < ℓ) (x : Fin ℓ → ℝ) : Fin ℓ := by
  classical
  exact (Finset.univ.filter fun i ↦ x i = finMaxReal hℓ x).min' (by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ x
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩)

/-- Evaluating `x` at `Papers.arxiv_2309_05998.finArgmax` yields
`Papers.arxiv_2309_05998.finMaxReal`. -/
theorem apply_finArgmax {ℓ : ℕ} (hℓ : 0 < ℓ) (x : Fin ℓ → ℝ) :
    x (finArgmax hℓ x) = finMaxReal hℓ x := by
  classical
  have hmem := Finset.min'_mem (Finset.univ.filter fun i ↦ x i = finMaxReal hℓ x)
    (by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ x
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- Every coordinate is bounded above by the value at `Papers.arxiv_2309_05998.finArgmax`. -/
theorem le_apply_finArgmax {ℓ : ℕ} (hℓ : 0 < ℓ) (x : Fin ℓ → ℝ) (i : Fin ℓ) :
    x i ≤ x (finArgmax hℓ x) := by
  rw [apply_finArgmax hℓ x]
  exact le_finMaxReal hℓ x i

/-- Coordinates strictly preceding `Papers.arxiv_2309_05998.finArgmax` are strictly smaller than
the
maximum value. -/
theorem lt_apply_finArgmax_of_lt {ℓ : ℕ} (hℓ : 0 < ℓ) (x : Fin ℓ → ℝ) {i : Fin ℓ}
    (hi : i < finArgmax hℓ x) : x i < x (finArgmax hℓ x) := by
  classical
  refine lt_of_le_of_ne (le_apply_finArgmax hℓ x i) fun heq ↦ ?_
  rw [apply_finArgmax hℓ x] at heq
  have hmin := Finset.min'_le (Finset.univ.filter fun j ↦ x j = finMaxReal hℓ x) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
  exact hi.not_ge hmin

/-- Characterization of `Papers.arxiv_2309_05998.finArgmax` via maximality and strict inequality
on
smaller indices. -/
theorem finArgmax_eq_iff {ℓ : ℕ} (hℓ : 0 < ℓ) {x : Fin ℓ → ℝ} {i₀ : Fin ℓ} :
    finArgmax hℓ x = i₀ ↔
      (∀ j : Fin ℓ, x j ≤ x i₀) ∧ (∀ j : Fin ℓ, j < i₀ → x j < x i₀) := by
  constructor
  · rintro rfl
    exact ⟨le_apply_finArgmax hℓ x, fun j hj ↦ lt_apply_finArgmax_of_lt hℓ x hj⟩
  · rintro ⟨hle, hlt⟩
    classical
    have hmax : finMaxReal hℓ x = x i₀ :=
      le_antisymm ((finMaxReal_le_iff hℓ).mpr hle) (le_finMaxReal hℓ x i₀)
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le (Finset.univ.filter fun j ↦ x j = finMaxReal hℓ x) i₀
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hmax.symm⟩)
    · refine Finset.le_min' _ _ _ fun j hj ↦ ?_
      by_contra hnot
      exact (hlt j (lt_of_not_ge hnot)).ne ((Finset.mem_filter.mp hj).2.trans hmax)

/-- When all entries of `x : Fin ℓ → ℝ` are distinct, `Papers.arxiv_2309_05998.finArgmax` is the
unique
strict maximizer. -/
theorem finArgmax_eq_iff_of_injective {ℓ : ℕ} (hℓ : 0 < ℓ) {x : Fin ℓ → ℝ}
    (hx : Function.Injective x) {i₀ : Fin ℓ} :
    finArgmax hℓ x = i₀ ↔ ∀ j : Fin ℓ, j ≠ i₀ → x j < x i₀ := by
  rw [finArgmax_eq_iff]
  refine ⟨fun h j hne ↦ ?_, fun h ↦ ⟨fun j ↦ ?_, fun j hj ↦ h j hj.ne⟩⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h.2 j hlt
    · exact lt_of_le_of_ne (h.1 j) (hx.ne hne)
  · by_cases hji : j = i₀
    · subst j; exact le_rfl
    · exact (h j hji).le

/-- Measurability of `Papers.arxiv_2309_05998.finArgmax`. -/
@[fun_prop]
theorem measurable_finArgmax {ℓ : ℕ} (hℓ : 0 < ℓ) : Measurable (finArgmax hℓ) := by
  refine measurable_to_countable' fun i₀ ↦ ?_
  have hpre : finArgmax hℓ ⁻¹' {i₀} =
      (⋂ j : Fin ℓ, {x : Fin ℓ → ℝ | x j ≤ x i₀}) ∩
        (⋂ j ∈ Finset.univ.filter (· < i₀), {x : Fin ℓ → ℝ | x j < x i₀}) := by
    ext x
    simp [finArgmax_eq_iff]
  rw [hpre]
  exact (MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i₀)).inter
    (Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i₀))

/-- Argmax over a nonempty finite subset `s : Finset α` of a countable (`Encodable`) index type,
breaking ties by `Encodable.encode`. -/
def finsetArgmax {α : Type*} [Encodable α] {s : Finset α} (hs : s.Nonempty) (x : α → ℝ) : α := by
  classical
  let instOrd : LinearOrder α := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let M : ℝ := s.sup' hs x
  let cand : Finset α := s.filter fun a ↦ x a = M
  have hcand : cand.Nonempty := by
    obtain ⟨a, ha, hax⟩ := Finset.exists_mem_eq_sup' hs x
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hax.symm⟩⟩
  exact cand.min' hcand

/-- `Papers.arxiv_2309_05998.finsetArgmax` belongs to `s`. -/
theorem finsetArgmax_mem {α : Type*} [Encodable α] {s : Finset α} (hs : s.Nonempty)
    (x : α → ℝ) : finsetArgmax hs x ∈ s := by
  classical
  let instOrd : LinearOrder α := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let cand : Finset α := s.filter fun a ↦ x a = s.sup' hs x
  have hcand : cand.Nonempty := by
    obtain ⟨a, ha, hax⟩ := Finset.exists_mem_eq_sup' hs x
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hax.symm⟩⟩
  exact (Finset.mem_filter.mp (@Finset.min'_mem α instOrd cand hcand)).1

/-- Evaluating `x` at `Papers.arxiv_2309_05998.finsetArgmax` yields `s.sup' hs x`. -/
theorem apply_finsetArgmax {α : Type*} [Encodable α] {s : Finset α} (hs : s.Nonempty)
    (x : α → ℝ) : x (finsetArgmax hs x) = s.sup' hs x := by
  classical
  let instOrd : LinearOrder α := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let cand : Finset α := s.filter fun a ↦ x a = s.sup' hs x
  have hcand : cand.Nonempty := by
    obtain ⟨a, ha, hax⟩ := Finset.exists_mem_eq_sup' hs x
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hax.symm⟩⟩
  exact (Finset.mem_filter.mp (@Finset.min'_mem α instOrd cand hcand)).2

/-- Every element of `s` has value at most `x (finsetArgmax hs x)`. -/
theorem le_apply_finsetArgmax {α : Type*} [Encodable α] {s : Finset α} (hs : s.Nonempty)
    (x : α → ℝ) {a : α} (ha : a ∈ s) : x a ≤ x (finsetArgmax hs x) := by
  rw [apply_finsetArgmax hs x]
  exact Finset.le_sup' x ha

/-- Any element of `s` with smaller `Encodable.encode` than `finsetArgmax hs x` has strictly
smaller value. -/
theorem lt_apply_finsetArgmax_of_encode_lt {α : Type*} [Encodable α] {s : Finset α}
    (hs : s.Nonempty) (x : α → ℝ) {a : α} (ha : a ∈ s)
    (henc : Encodable.encode a < Encodable.encode (finsetArgmax hs x)) :
    x a < x (finsetArgmax hs x) := by
  classical
  let instOrd : LinearOrder α := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  refine lt_of_le_of_ne (le_apply_finsetArgmax hs x ha) fun heq ↦ ?_
  rw [apply_finsetArgmax hs x] at heq
  let cand : Finset α := s.filter fun b ↦ x b = s.sup' hs x
  have hmin : @LE.le α instOrd.toLE (finsetArgmax hs x) a :=
    @Finset.min'_le α instOrd cand a (Finset.mem_filter.mpr ⟨ha, heq⟩)
  exact henc.not_ge hmin

/-- Characterization of `Papers.arxiv_2309_05998.finsetArgmax` via membership, maximality on `s`,
and
strict inequality for elements of `s` with smaller `Encodable.encode`. -/
theorem finsetArgmax_eq_iff {α : Type*} [Encodable α] {s : Finset α} (hs : s.Nonempty)
    {x : α → ℝ} {a₀ : α} :
    finsetArgmax hs x = a₀ ↔
      a₀ ∈ s ∧ (∀ a ∈ s, x a ≤ x a₀) ∧
        (∀ a ∈ s, Encodable.encode a < Encodable.encode a₀ → x a < x a₀) := by
  constructor
  · rintro rfl
    exact ⟨finsetArgmax_mem hs x, fun a ha ↦ le_apply_finsetArgmax hs x ha,
      fun a ha henc ↦ lt_apply_finsetArgmax_of_encode_lt hs x ha henc⟩
  · rintro ⟨ha₀, hle, hlt⟩
    classical
    let instOrd : LinearOrder α := LinearOrder.lift' Encodable.encode Encodable.encode_injective
    have hmax : s.sup' hs x = x a₀ :=
      le_antisymm (Finset.sup'_le hs x hle) (Finset.le_sup' x ha₀)
    let cand : Finset α := s.filter fun b ↦ x b = s.sup' hs x
    have hmem : a₀ ∈ cand := Finset.mem_filter.mpr ⟨ha₀, hmax.symm⟩
    have hle1 : @LE.le α instOrd.toLE (finsetArgmax hs x) a₀ :=
      @Finset.min'_le α instOrd cand a₀ hmem
    have hle2 : @LE.le α instOrd.toLE a₀ (finsetArgmax hs x) := by
      refine @Finset.le_min' α instOrd cand _ a₀ fun a ha ↦ ?_
      change Encodable.encode a₀ ≤ Encodable.encode a
      by_contra hnot
      have ha_lt : Encodable.encode a < Encodable.encode a₀ := lt_of_not_ge hnot
      have hma := Finset.mem_filter.mp ha
      exact (hlt a hma.1 ha_lt).ne (hma.2.trans hmax)
    exact @le_antisymm α instOrd.toPartialOrder _ _ hle1 hle2

/-- When `x` is injective on `s`, `Papers.arxiv_2309_05998.finsetArgmax` is the unique strict
maximizer
on `s`. -/
theorem finsetArgmax_eq_iff_of_injOn {α : Type*} [Encodable α] {s : Finset α} (hs : s.Nonempty)
    {x : α → ℝ} (hx : Set.InjOn x s) {a₀ : α} :
    finsetArgmax hs x = a₀ ↔ a₀ ∈ s ∧ ∀ a ∈ s, a ≠ a₀ → x a < x a₀ := by
  rw [finsetArgmax_eq_iff]
  constructor
  · rintro ⟨ha₀, hle, hlt⟩
    refine ⟨ha₀, fun a ha hne ↦ ?_⟩
    rcases lt_or_gt_of_ne (Encodable.encode_injective.ne hne) with henc | henc
    · exact hlt a ha henc
    · exact lt_of_le_of_ne (hle a ha) (hx.ne ha ha₀ hne)
  · rintro ⟨ha₀, hlt⟩
    refine ⟨ha₀, fun a ha ↦ ?_, fun a ha henc ↦ ?_⟩
    · by_cases haa₀ : a = a₀
      · subst a; exact le_rfl
      · exact (hlt a ha haa₀).le
    · exact hlt a ha fun heq ↦ by subst a; exact henc.false

/-- Preimages of singletons under `Papers.arxiv_2309_05998.finsetArgmax` are measurable in `α →
ℝ`. -/
theorem measurableSet_finsetArgmax_eq {α : Type*} [Encodable α] {s : Finset α}
    (hs : s.Nonempty) (a₀ : α) :
    MeasurableSet {x : α → ℝ | finsetArgmax hs x = a₀} := by
  by_cases ha₀ : a₀ ∈ s
  · have hpre : {x : α → ℝ | finsetArgmax hs x = a₀} =
        (⋂ a ∈ s, {x : α → ℝ | x a ≤ x a₀}) ∩
          (⋂ a ∈ s.filter (fun a ↦ Encodable.encode a < Encodable.encode a₀),
            {x : α → ℝ | x a < x a₀}) := by
      ext x
      simp [finsetArgmax_eq_iff, ha₀]
    rw [hpre]
    exact (Finset.measurableSet_biInter _ fun a _ ↦
        measurableSet_le (measurable_pi_apply a) (measurable_pi_apply a₀)).inter
      (Finset.measurableSet_biInter _ fun a _ ↦
        measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply a₀))
  · have hpre : {x : α → ℝ | finsetArgmax hs x = a₀} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro heq
      exact ha₀ (heq ▸ finsetArgmax_mem hs x)
    rw [hpre]
    exact MeasurableSet.empty

/-- Measurability of `Papers.arxiv_2309_05998.finsetArgmax` into any countable discrete measurable
space. -/
@[fun_prop]
theorem measurable_finsetArgmax {α : Type*} [Encodable α] [MeasurableSpace α]
    {s : Finset α} (hs : s.Nonempty) :
    Measurable (finsetArgmax hs : (α → ℝ) → α) :=
  measurable_to_countable' (measurableSet_finsetArgmax_eq hs)

section UniformSamples

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma nullSingletonClass_uniformMeasure_zero_one :
    NullSingletonClass (uniformMeasure 0 1) :=
  ⟨fun c ↦ by
    rw [uniformMeasure_apply]
    simp [measure_mono_null Set.inter_subset_left (measure_singleton c)]⟩

private lemma ae_ne_of_indepFun_uniform {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (uniformMeasure 0 1) P) (hY : HasLaw Y (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  have hnull := nullSingletonClass_uniformMeasure_zero_one
  have hdiag : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hmeas0 : P {ω | X ω = Y ω} = 0 := by
    change P ((fun ω ↦ (X ω, Y ω)) ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0
    rw [← Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable) hdiag,
      hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
      hX.map_eq, hY.map_eq, Measure.prod_apply hdiag]
    refine (lintegral_eq_zero_iff' ?_).mpr ?_
    · exact (measurable_measure_prodMk_left hdiag).aemeasurable
    · filter_upwards with x
      have hpre : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
        ext y; simp [eq_comm]
      rw [hpre]
      exact measure_singleton x
  exact ae_iff.mpr (by simpa [Set.compl_ofPred] using hmeas0)

/-- An independent countable family of `Unif[0, 1]` random variables has almost surely pairwise
distinct values. -/
theorem ae_pairwise_ne_of_iIndepFun_uniform {ι : Type*} [Countable ι] {U : ι → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, Pairwise fun i j ↦ U i ω ≠ U j ω := by
  have hpair : ∀ i j : ι, ∀ᵐ ω ∂P, i ≠ j → U i ω ≠ U j ω := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact ae_of_all P fun _ hne ↦ (hne rfl).elim
    · filter_upwards [ae_ne_of_indepFun_uniform (hU_ind.indepFun hij) (hU_law i) (hU_law j)]
        with ω hne _
      exact hne
  simpa only [Pairwise, ae_all_iff] using hpair

omit [IsProbabilityMeasure P] in
private lemma uniform_ae_mk {ι : Type*} [Countable ι] {U : ι → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P) :
    ∃ U' : ι → Ω → ℝ, (∀ i, U i =ᵐ[P] U' i) ∧ (∀ᵐ ω ∂P, ∀ i, U i ω = U' i ω) ∧
      iIndepFun U' P ∧ (∀ i, Measurable (U' i)) ∧
      (∀ i, HasLaw (U' i) (uniformMeasure 0 1) P) := by
  let U' (i : ι) : Ω → ℝ := (hU_law i).aemeasurable.mk (U i)
  have hU_ae : ∀ i, U i =ᵐ[P] U' i := fun i ↦ (hU_law i).aemeasurable.ae_eq_mk
  exact ⟨U', hU_ae, ae_all_iff.mpr hU_ae, hU_ind.congr hU_ae,
    fun i ↦ (hU_law i).aemeasurable.measurable_mk, fun i ↦ (hU_law i).congr (hU_ae i).symm⟩

omit [IsProbabilityMeasure P] in
/-- CDF of `Papers.arxiv_2309_05998.finMaxEReal` for `ℓ` independent `Unif[0, 1]` random
variables,
holding for all `ℓ : ℕ` and all `s ∈ [0, 1]`. -/
theorem measure_finMaxEReal_lt {ℓ : ℕ} {U : Fin ℓ → Ω → ℝ} (hU_ind : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P {ω | finMaxEReal ℓ (fun i ↦ U i ω) < (s : EReal)} = ENNReal.ofReal (s ^ ℓ) := by
  have hprob : IsProbabilityMeasure P := hU_ind.isProbabilityMeasure
  obtain ⟨U', _, hU_eq, hU'_ind, hU'_meas, hU'_law⟩ := uniform_ae_mk hU_ind hU_law
  have hev_congr : {ω | finMaxEReal ℓ (fun i ↦ U i ω) < (s : EReal)} =ᵐ[P]
      ⋂ i ∈ (Finset.univ : Finset (Fin ℓ)), U' i ⁻¹' Iio s := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [hU_eq] with ω hω
    simp only [Set.mem_iInter, Finset.mem_univ, Set.mem_preimage, Set.mem_Iio,
      true_implies, finMaxEReal_lt_coe_iff]
    constructor <;> intro h i
    · rw [← hω i]; exact h i
    · rw [hω i]; exact h i
  rw [measure_congr hev_congr,
    hU'_ind.measure_inter_preimage_eq_mul Finset.univ (fun i _ ↦ measurableSet_Iio)]
  have hcoord : ∀ i : Fin ℓ, P (U' i ⁻¹' Iio s) = ENNReal.ofReal s := fun i ↦ by
    rw [← Measure.map_apply (hU'_meas i) measurableSet_Iio, (hU'_law i).map_eq,
      uniformMeasure_Iio zero_lt_one hs.2, sub_zero, sub_zero, div_one]
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow hs.1 ℓ).symm

omit [IsProbabilityMeasure P] in
/-- CDF of `Papers.arxiv_2309_05998.finMaxReal` (`<` form) for `ℓ > 0` independent `Unif[0, 1]`
random
variables on `[0, 1]`. -/
theorem measure_finMaxReal_lt {ℓ : ℕ} (hℓ : 0 < ℓ) {U : Fin ℓ → Ω → ℝ} (hU_ind : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P {ω | finMaxReal hℓ (fun i ↦ U i ω) < s} = ENNReal.ofReal (s ^ ℓ) := by
  have heq : {ω | finMaxReal hℓ (fun i ↦ U i ω) < s} =
      {ω | finMaxEReal ℓ (fun i ↦ U i ω) < (s : EReal)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← coe_finMaxReal hℓ, EReal.coe_lt_coe_iff]
  rw [heq, measure_finMaxEReal_lt hU_ind hU_law hs]

omit [IsProbabilityMeasure P] in
/-- CDF of `Papers.arxiv_2309_05998.finMaxReal` (`≤` form) for `ℓ > 0` independent `Unif[0, 1]`
random
variables on `[0, 1]`. -/
theorem measure_finMaxReal_le {ℓ : ℕ} (hℓ : 0 < ℓ) {U : Fin ℓ → Ω → ℝ} (hU_ind : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P {ω | finMaxReal hℓ (fun i ↦ U i ω) ≤ s} = ENNReal.ofReal (s ^ ℓ) := by
  have hnull_sing : P {ω | finMaxReal hℓ (fun i ↦ U i ω) = s} = 0 := by
    refine measure_mono_null (t := ⋃ i : Fin ℓ, {ω | U i ω = s}) (fun ω hω ↦ ?_) ?_
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
        (fun j ↦ U j ω)
      exact Set.mem_iUnion.mpr ⟨i, by
        simpa only [Set.mem_ofPred_eq, finMaxReal_def] using hi.symm.trans hω⟩
    · refine measure_iUnion_null fun i ↦ ?_
      have hmap : P {ω | U i ω = s} = (uniformMeasure 0 1) {s} := by
        rw [← (hU_law i).map_eq, Measure.map_apply_of_aemeasurable (hU_law i).aemeasurable
          (measurableSet_singleton s)]
        rfl
      rw [hmap]
      exact nullSingletonClass_uniformMeasure_zero_one.measure_singleton s
  have heq : {ω | finMaxReal hℓ (fun i ↦ U i ω) ≤ s} =ᵐ[P]
      {ω | finMaxReal hℓ (fun i ↦ U i ω) < s} := by
    refine ae_eq_set_of_ae ?_
    have hne : ∀ᵐ ω ∂P, finMaxReal hℓ (fun i ↦ U i ω) ≠ s :=
      ae_iff.mpr (by simpa [Set.compl_ofPred] using hnull_sing)
    filter_upwards [hne] with ω hω
    exact (lt_iff_le_and_ne.trans (and_iff_left hω)).symm
  rw [measure_congr heq, measure_finMaxReal_lt hℓ hU_ind hU_law hs]

/-- For `0 < ℓ`, the maximum of `ℓ` independent `Unif[0, 1]` random variables has Lebesgue density
`ℓ * s ^ (ℓ - 1)` on `(0, 1]`. -/
theorem map_finMaxReal_uniformMeasure {ℓ : ℕ} (hℓ : 0 < ℓ) {U : Fin ℓ → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P) :
    P.map (fun ω ↦ finMaxReal hℓ (fun i ↦ U i ω)) =
      volume.withDensity
        (fun s ↦ (Ioc (0 : ℝ) 1).indicator (fun s ↦ ENNReal.ofReal ((ℓ : ℝ) * s ^ (ℓ - 1))) s) := by
  let ρ : ℝ → ℝ≥0∞ :=
    (Ioc (0 : ℝ) 1).indicator fun s ↦ ENNReal.ofReal ((ℓ : ℝ) * s ^ (ℓ - 1))
  have haeU : ∀ᵐ ω ∂P, ∀ i : Fin ℓ, U i ω ∈ Ioc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    have hnull : P ((U i) ⁻¹' (Ioc (0 : ℝ) 1)ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable (hU_law i).aemeasurable measurableSet_Ioc.compl,
        (hU_law i).map_eq]
      exact ae_iff.mp ae_mem_Ioc_uniformMeasure
    exact ae_iff.mpr hnull
  have haeM : ∀ᵐ ω ∂P, finMaxReal hℓ (fun i ↦ U i ω) ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [haeU] with ω hω
    refine ⟨?_, ?_⟩
    · exact (hω ⟨0, hℓ⟩).1.trans_le (le_finMaxReal hℓ (fun i ↦ U i ω) ⟨0, hℓ⟩)
    · exact (finMaxReal_le_iff hℓ).mpr fun i ↦ (hω i).2
  have hae_meas : AEMeasurable (fun ω ↦ finMaxReal hℓ (fun i ↦ U i ω)) P :=
    (measurable_finMaxReal hℓ).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hU_law i).aemeasurable)
  have hLHS_le_zero : ∀ {t : ℝ}, t ≤ 0 →
      (P.map fun ω ↦ finMaxReal hℓ fun i ↦ U i ω) (Iic t) = 0 := fun {t} ht ↦ by
    rw [Measure.map_apply_of_aemeasurable hae_meas measurableSet_Iic]
    refine measure_mono_null (t := {ω | ¬ (finMaxReal hℓ (fun i ↦ U i ω) ∈ Ioc (0 : ℝ) 1)})
      (fun ω hω ↦ ?_) (ae_iff.mp haeM)
    intro hmem
    exact hmem.1.not_ge (hω.trans ht)
  have hLHS_one_le : ∀ {t : ℝ}, 1 ≤ t →
      (P.map fun ω ↦ finMaxReal hℓ fun i ↦ U i ω) (Iic t) = 1 := fun {t} ht ↦ by
    have hprob_map : IsProbabilityMeasure (P.map fun ω ↦ finMaxReal hℓ fun i ↦ U i ω) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hae_meas MeasurableSet.univ]; simp⟩
    refine (prob_compl_eq_zero_iff measurableSet_Iic).mp ?_
    rw [Measure.map_apply_of_aemeasurable hae_meas measurableSet_Iic.compl]
    refine measure_mono_null (t := {ω | ¬ (finMaxReal hℓ (fun i ↦ U i ω) ∈ Ioc (0 : ℝ) 1)})
      (fun ω hω hmem ↦ hω (hmem.2.trans ht)) (ae_iff.mp haeM)
  have hRHS_Iic_of_mem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      (volume.withDensity ρ) (Iic t) = ENNReal.ofReal (t ^ ℓ) := fun {t} ht ↦ by
    rw [withDensity_apply _ measurableSet_Iic, setLIntegral_indicator measurableSet_Ioc]
    have hinter : Ioc (0 : ℝ) 1 ∩ Iic t = Ioc 0 t := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans ht.2⟩, h2⟩⟩
    rw [hinter]
    have hint_eq : ∫ s in (0 : ℝ)..t, (ℓ : ℝ) * s ^ (ℓ - 1) = t ^ ℓ := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have hℓ_sub : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
      rw [hℓ_sub, zero_pow hℓ.ne', sub_zero]
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
      have hcast : ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) := by exact_mod_cast hℓ_sub
      rw [hcast]
      field_simp [hℓ_ne]
    have hnn : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), 0 ≤ (ℓ : ℝ) * s ^ (ℓ - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (Nat.cast_nonneg ℓ) (pow_nonneg hs.1.le _)
    have hint_integrable : IntegrableOn (fun s : ℝ ↦ (ℓ : ℝ) * s ^ (ℓ - 1)) (Ioc 0 t) :=
      ((continuous_const.mul (continuous_pow (ℓ - 1))).continuousOn.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_integrable hnn,
      ← intervalIntegral.integral_of_le ht.1, hint_eq]
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [hLHS_le_zero ht0, withDensity_apply _ measurableSet_Iic,
      setLIntegral_indicator measurableSet_Ioc]
    have hinter : Ioc (0 : ℝ) 1 ∩ Iic t = ∅ := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro ⟨hs0, _⟩ hst
      exact hs0.not_ge (hst.trans ht0)
    rw [hinter, setLIntegral_empty]
  · rcases le_or_gt t 1 with ht1 | ht1
    · rw [hRHS_Iic_of_mem ⟨ht0.le, ht1⟩,
        Measure.map_apply_of_aemeasurable hae_meas measurableSet_Iic]
      exact measure_finMaxReal_le hℓ hU_ind hU_law ⟨ht0.le, ht1⟩
    · rw [hLHS_one_le ht1.le, withDensity_apply _ measurableSet_Iic,
        setLIntegral_indicator measurableSet_Ioc]
      have hinter : Ioc (0 : ℝ) 1 ∩ Iic t = Ioc 0 1 :=
        Set.inter_eq_left.mpr (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr ht1.le))
      rw [hinter]
      have h1 := hRHS_Iic_of_mem ⟨zero_le_one, le_rfl⟩
      rw [withDensity_apply _ measurableSet_Iic, setLIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_left.mpr Ioc_subset_Iic_self, one_pow, ENNReal.ofReal_one] at h1
      exact h1.symm

omit [IsProbabilityMeasure P] in
private lemma measure_fintypeArgmax_eq_and_sup'_mem
    {ι : Type*} [Fintype ι] (hne : (Finset.univ : Finset ι).Nonempty)
    {U : ι → Ω → ℝ} (hU_ind : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P)
    (argmax : (ι → ℝ) → ι)
    (hargmax_meas : ∀ i₀, MeasurableSet {z : ι → ℝ | argmax z = i₀})
    (hargmax_inj : ∀ z : ι → ℝ, Function.Injective z →
      ∀ i₀, argmax z = i₀ ↔ ∀ j, j ≠ i₀ → z j < z i₀)
    (i₀ : ι) {B : Set ℝ} (hB : MeasurableSet B) :
    P {ω | argmax (fun i ↦ U i ω) = i₀ ∧
        Finset.univ.sup' hne (fun i ↦ U i ω) ∈ B} =
      (Fintype.card ι : ℝ≥0∞)⁻¹ *
        P {ω | Finset.univ.sup' hne (fun i ↦ U i ω) ∈ B} := by
  obtain ⟨U', _, hU_eq, hU'_ind, hU'_meas, hU'_law⟩ := uniform_ae_mk hU_ind hU_law
  let π : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ uniformMeasure 0 1
  have hlaw_pi : P.map (fun ω i ↦ U' i ω) = π := by
    rw [hU'_ind.map_fun_eq_pi_map (fun i ↦ (hU'_meas i).aemeasurable)]
    congr 1
    funext i
    exact (hU'_law i).map_eq
  have hae_inj : ∀ᵐ z ∂π, Function.Injective z := by
    have hpi_ind : iIndepFun (fun (i : ι) (z : ι → ℝ) ↦ z i) π :=
      iIndepFun_pi (fun i ↦ aemeasurable_id)
    have hpi_law : ∀ i : ι, HasLaw (fun z : ι → ℝ ↦ z i) (uniformMeasure 0 1) π :=
      fun i ↦ by
        simpa only [Function.eval] using
          (measurePreserving_eval (fun _ : ι ↦ uniformMeasure 0 1) i).hasLaw
    filter_upwards [ae_pairwise_ne_of_iIndepFun_uniform hpi_ind hpi_law] with z hz i j hij
    by_contra hne'
    exact hz hne' hij
  let E (i₁ : ι) : Set (ι → ℝ) :=
    {z | argmax z = i₁ ∧ Finset.univ.sup' hne (fun i ↦ z i) ∈ B}
  have hsup_eq' : (fun z : ι → ℝ ↦ Finset.univ.sup' hne (fun i ↦ z i)) =
      (Finset.univ : Finset ι).sup' hne fun i z ↦ z i := by
    ext z; simp [Finset.sup'_apply]
  have hsup_meas : Measurable fun z : ι → ℝ ↦ Finset.univ.sup' hne (fun i ↦ z i) := by
    rw [hsup_eq']
    exact Finset.measurable_sup' hne fun i _ ↦ measurable_pi_apply i
  have hE_meas : ∀ i₁, MeasurableSet (E i₁) := fun i₁ ↦
    (hargmax_meas i₁).inter (hB.preimage hsup_meas)
  have hE_symm : ∀ i₁ : ι, π (E i₁) = π (E i₀) := fun i₁ ↦ by
    classical
    let σ : Equiv.Perm ι := Equiv.swap i₀ i₁
    let e := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) σ
    have hmp : MeasurePreserving e π π :=
      measurePreserving_piCongrLeft (fun _ : ι ↦ uniformMeasure 0 1) σ
    have he_app (z : ι → ℝ) (j : ι) : e z (σ j) = z j :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι ↦ ℝ) σ z j
    have he_symm (z : ι → ℝ) (j : ι) : e z j = z (σ.symm j) := by
      simpa only [Equiv.apply_symm_apply] using he_app z (σ.symm j)
    have hpre_ae : e ⁻¹' E i₁ =ᵐ[π] E i₀ := by
      refine ae_eq_set_of_ae ?_
      filter_upwards [hae_inj] with z hz
      have hsup : Finset.univ.sup' hne (fun i ↦ e z i) =
          Finset.univ.sup' hne (fun i ↦ z i) := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun j _ ↦ ?_
          rw [he_symm z j]
          exact Finset.le_sup' (fun i ↦ z i) (Finset.mem_univ _)
        · refine Finset.sup'_le _ _ fun j _ ↦ ?_
          rw [← he_app z j]
          exact Finset.le_sup' (fun i ↦ e z i) (Finset.mem_univ _)
      have hinj_e : Function.Injective (e z) := by
        intro a b hab
        apply σ.symm.injective
        apply hz
        rw [← he_symm z a, ← he_symm z b, hab]
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, hsup, hargmax_inj z hz,
        hargmax_inj (e z) hinj_e]
      refine and_congr_left fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      · have hj' : σ j ≠ i₁ := fun heq ↦ hj (by simpa [σ] using congrArg σ.symm heq)
        have hlt := h (σ j) hj'
        have hei : e z i₁ = z i₀ := by simpa [σ] using he_app z i₀
        rwa [he_app z j, hei] at hlt
      · have hj' : σ.symm j ≠ i₀ := fun heq ↦ hj (by simpa [σ] using congrArg σ heq)
        have hlt := h (σ.symm j) hj'
        have hei : e z i₁ = z i₀ := by simpa [σ] using he_app z i₀
        rw [he_symm z j, hei]
        exact hlt
    rw [← hmp.measure_preimage (hE_meas i₁).nullMeasurableSet, measure_congr hpre_ae]
  have hdisj : Pairwise fun a b ↦ Disjoint (E a) (E b) := fun a b hab ↦
    Set.disjoint_left.mpr fun z hza hzb ↦ hab (hza.1.symm.trans hzb.1)
  have hunion : (⋃ i₁ : ι, E i₁) = {z : ι → ℝ | Finset.univ.sup' hne (fun i ↦ z i) ∈ B} := by
    ext z
    simp [E]
  have hsum : π {z : ι → ℝ | Finset.univ.sup' hne (fun i ↦ z i) ∈ B} =
      (Fintype.card ι : ℝ≥0∞) * π (E i₀) := by
    rw [← hunion, measure_iUnion hdisj hE_meas, tsum_fintype]
    simp_rw [hE_symm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_ne_zero : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hcard_ne_top : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpi_eq : π (E i₀) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * π {z : ι → ℝ | Finset.univ.sup' hne (fun i ↦ z i) ∈ B} := by
    rw [hsum, ← mul_assoc, ENNReal.inv_mul_cancel hcard_ne_zero hcard_ne_top, one_mul]
  have hP_lhs : P {ω | argmax (fun i ↦ U i ω) = i₀ ∧
      Finset.univ.sup' hne (fun i ↦ U i ω) ∈ B} = π (E i₀) := by
    have hcongr : {ω | argmax (fun i ↦ U i ω) = i₀ ∧
        Finset.univ.sup' hne (fun i ↦ U i ω) ∈ B} =ᵐ[P]
        (fun ω i ↦ U' i ω) ⁻¹' E i₀ := by
      refine ae_eq_set_of_ae ?_
      filter_upwards [hU_eq] with ω hω
      have hfun : (fun i ↦ U i ω) = (fun i ↦ U' i ω) := funext hω
      simp [E, hfun]
    rw [measure_congr hcongr, ← Measure.map_apply (measurable_pi_iff.mpr hU'_meas) (hE_meas i₀),
      hlaw_pi]
  have hP_rhs : P {ω | Finset.univ.sup' hne (fun i ↦ U i ω) ∈ B} =
      π {z : ι → ℝ | Finset.univ.sup' hne (fun i ↦ z i) ∈ B} := by
    have hcongr : {ω | Finset.univ.sup' hne (fun i ↦ U i ω) ∈ B} =ᵐ[P]
        (fun ω i ↦ U' i ω) ⁻¹' ((fun z : ι → ℝ ↦ Finset.univ.sup' hne (fun i ↦ z i)) ⁻¹' B) := by
      refine ae_eq_set_of_ae ?_
      filter_upwards [hU_eq] with ω hω
      have hfun : (fun i ↦ U i ω) = (fun i ↦ U' i ω) := funext hω
      simp [hfun]
    rw [measure_congr hcongr,
      ← Measure.map_apply (measurable_pi_iff.mpr hU'_meas) (hB.preimage hsup_meas), hlaw_pi]
    rfl
  rw [hP_lhs, hP_rhs, hpi_eq]

omit [IsProbabilityMeasure P] in
/-- Joint law of `Papers.arxiv_2309_05998.finArgmax` and `Papers.arxiv_2309_05998.finMaxReal`
for i.i.d.
`Unif[0, 1]` variables: the argmax is uniform on `Fin ℓ` and independent of the maximum. -/
theorem measure_finArgmax_eq_and_finMaxReal_mem {ℓ : ℕ} (hℓ : 0 < ℓ) {U : Fin ℓ → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P)
    (i₀ : Fin ℓ) {B : Set ℝ} (hB : MeasurableSet B) :
    P {ω | finArgmax hℓ (fun i ↦ U i ω) = i₀ ∧ finMaxReal hℓ (fun i ↦ U i ω) ∈ B} =
      (ℓ : ℝ≥0∞)⁻¹ * P {ω | finMaxReal hℓ (fun i ↦ U i ω) ∈ B} := by
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have hsup_eq : ∀ x : Fin ℓ → ℝ, Finset.univ.sup' hne x = finMaxReal hℓ x := fun _ ↦ rfl
  have hmeas : ∀ j : Fin ℓ, MeasurableSet {z : Fin ℓ → ℝ | finArgmax hℓ z = j} :=
    fun j ↦ (measurable_finArgmax hℓ) (measurableSet_singleton j)
  simpa only [hsup_eq, Fintype.card_fin] using
    measure_fintypeArgmax_eq_and_sup'_mem hne hU_ind hU_law (finArgmax hℓ) hmeas
      (fun z hz j ↦ finArgmax_eq_iff_of_injective hℓ hz) i₀ hB

/-- `Papers.arxiv_2309_05998.finArgmax` of `ℓ` independent `Unif[0, 1]` random variables is
uniformly
distributed on `Fin ℓ`. -/
theorem measure_finArgmax_eq {ℓ : ℕ} (hℓ : 0 < ℓ) {U : Fin ℓ → Ω → ℝ} (hU_ind : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P) (i₀ : Fin ℓ) :
    P {ω | finArgmax hℓ (fun i ↦ U i ω) = i₀} = (ℓ : ℝ≥0∞)⁻¹ := by
  simpa using measure_finArgmax_eq_and_finMaxReal_mem hℓ hU_ind hU_law i₀ MeasurableSet.univ

/-- `Papers.arxiv_2309_05998.finArgmax` and `Papers.arxiv_2309_05998.finMaxReal` of `ℓ`
independent
`Unif[0, 1]` random variables are independent. -/
theorem indepFun_finArgmax_finMaxReal {ℓ : ℕ} (hℓ : 0 < ℓ) {U : Fin ℓ → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P) :
    IndepFun (fun ω ↦ finArgmax hℓ (fun i ↦ U i ω))
      (fun ω ↦ finMaxReal hℓ (fun i ↦ U i ω)) P := by
  obtain ⟨U', _, hU_eq, hU'_ind, hU'_meas, hU'_law⟩ := uniform_ae_mk hU_ind hU_law
  have hInd' : IndepFun (fun ω ↦ finArgmax hℓ (fun i ↦ U' i ω))
      (fun ω ↦ finMaxReal hℓ (fun i ↦ U' i ω)) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro S B _ hB
    have hpre1 : (fun ω ↦ finArgmax hℓ (fun i ↦ U' i ω)) ⁻¹' S ∩
        (fun ω ↦ finMaxReal hℓ (fun i ↦ U' i ω)) ⁻¹' B =
        ⋃ i₀ ∈ S, {ω | finArgmax hℓ (fun i ↦ U' i ω) = i₀ ∧
          finMaxReal hℓ (fun i ↦ U' i ω) ∈ B} := by
      ext ω; simp
    have hpre2 : (fun ω ↦ finArgmax hℓ (fun i ↦ U' i ω)) ⁻¹' S =
        ⋃ i₀ ∈ S, {ω | finArgmax hℓ (fun i ↦ U' i ω) = i₀} := by
      ext ω; simp
    have hmeas_arg : ∀ i₀ : Fin ℓ, MeasurableSet {ω | finArgmax hℓ (fun i ↦ U' i ω) = i₀} :=
      fun i₀ ↦ ((measurable_finArgmax hℓ).comp (measurable_pi_iff.mpr hU'_meas))
        (measurableSet_singleton i₀)
    have hmeas_max : MeasurableSet {ω | finMaxReal hℓ (fun i ↦ U' i ω) ∈ B} :=
      ((measurable_finMaxReal hℓ).comp (measurable_pi_iff.mpr hU'_meas)) hB
    have hdisj1 : S.PairwiseDisjoint fun i₀ ↦
        {ω | finArgmax hℓ (fun i ↦ U' i ω) = i₀ ∧ finMaxReal hℓ (fun i ↦ U' i ω) ∈ B} :=
      fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω hwa hwb ↦ hab (hwa.1.symm.trans hwb.1)
    have hdisj2 : S.PairwiseDisjoint fun i₀ ↦
        {ω | finArgmax hℓ (fun i ↦ U' i ω) = i₀} :=
      fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω hwa hwb ↦ hab (hwa.symm.trans hwb)
    rw [hpre1, hpre2,
      measure_biUnion S.to_countable hdisj1 fun i₀ _ ↦ (hmeas_arg i₀).inter hmeas_max,
      measure_biUnion S.to_countable hdisj2 fun i₀ _ ↦ hmeas_arg i₀]
    rw [tsum_congr (fun i₀ : S ↦
        measure_finArgmax_eq_and_finMaxReal_mem hℓ hU'_ind hU'_law i₀.1 hB),
      tsum_congr (fun i₀ : S ↦
        measure_finArgmax_eq hℓ hU'_ind hU'_law i₀.1)]
    exact ENNReal.tsum_mul_right
  refine hInd'.congr ?_ ?_
  · filter_upwards [hU_eq] with ω hω
    exact congrArg (finArgmax hℓ) (funext fun i ↦ (hω i).symm)
  · filter_upwards [hU_eq] with ω hω
    exact congrArg (finMaxReal hℓ) (funext fun i ↦ (hω i).symm)

omit [IsProbabilityMeasure P] in
/-- Joint law of `Papers.arxiv_2309_05998.finsetArgmax` and `s.sup' hs` for i.i.d. `Unif[0, 1]`
variables indexed by a countable type `α`. -/
theorem measure_finsetArgmax_eq_and_sup'_mem {α : Type*} [Encodable α] {s : Finset α}
    (hs : s.Nonempty) {U : α → Ω → ℝ} (hU_ind : iIndepFun U P)
    (hU_law : ∀ a, HasLaw (U a) (uniformMeasure 0 1) P) {a₀ : α} (ha₀ : a₀ ∈ s)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P {ω | finsetArgmax hs (fun a ↦ U a ω) = a₀ ∧ s.sup' hs (fun a ↦ U a ω) ∈ B} =
      (s.card : ℝ≥0∞)⁻¹ * P {ω | s.sup' hs (fun a ↦ U a ω) ∈ B} := by
  classical
  let hne : (Finset.univ : Finset s).Nonempty := ⟨⟨a₀, ha₀⟩, Finset.mem_univ _⟩
  let Us : s → Ω → ℝ := fun i ω ↦ U i.1 ω
  have hUs_ind : iIndepFun Us P := hU_ind.precomp Subtype.val_injective
  have hUs_law : ∀ i : s, HasLaw (Us i) (uniformMeasure 0 1) P := fun i ↦ hU_law i.1
  let extend (z : s → ℝ) (a : α) : ℝ := if ha : a ∈ s then z ⟨a, ha⟩ else 0
  let argmaxS (z : s → ℝ) : s :=
    ⟨finsetArgmax hs (extend z), finsetArgmax_mem hs (extend z)⟩
  have hsup_eq : ∀ (x : α → ℝ),
      s.sup' hs x = Finset.univ.sup' hne (fun i : s ↦ x i.1) := fun x ↦ by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun a ha ↦ ?_
      exact Finset.le_sup' (fun i : s ↦ x i.1) (Finset.mem_univ ⟨a, ha⟩)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      exact Finset.le_sup' x i.2
  have harg_eq : ∀ (x : α → ℝ),
      finsetArgmax hs x = (argmaxS fun i : s ↦ x i.1).1 := fun x ↦ by
    change finsetArgmax hs x = finsetArgmax hs (extend fun i : s ↦ x i.1)
    rw [finsetArgmax_eq_iff]
    refine ⟨finsetArgmax_mem hs _, fun a ha ↦ ?_, fun a ha henc ↦ ?_⟩
    · have hle := le_apply_finsetArgmax hs (extend fun i : s ↦ x i.1) ha
      simpa [extend, ha, finsetArgmax_mem] using hle
    · have hlt := lt_apply_finsetArgmax_of_encode_lt hs (extend fun i : s ↦ x i.1) ha henc
      simpa [extend, ha, finsetArgmax_mem] using hlt
  have hmeas_argmaxS : ∀ i₁ : s, MeasurableSet {z : s → ℝ | argmaxS z = i₁} := by
    intro i₁
    have hpre : {z : s → ℝ | argmaxS z = i₁} =
        (fun z : s → ℝ ↦ extend z) ⁻¹' {x : α → ℝ | finsetArgmax hs x = i₁.1} := by
      ext z
      simp [argmaxS, Subtype.ext_iff]
    rw [hpre]
    refine (measurableSet_finsetArgmax_eq hs i₁.1).preimage ?_
    refine measurable_pi_iff.mpr fun a ↦ ?_
    by_cases ha : a ∈ s
    · simpa [extend, ha] using measurable_pi_apply (⟨a, ha⟩ : s)
    · simp [extend, ha]
  have hinj_argmaxS : ∀ z : s → ℝ, Function.Injective z →
      ∀ i₁ : s, argmaxS z = i₁ ↔ ∀ j : s, j ≠ i₁ → z j < z i₁ := by
    intro z hz i₁
    have hinj_ext : Set.InjOn (extend z) s := by
      intro a ha b hb hab
      have hab' : z ⟨a, Finset.mem_coe.mp ha⟩ = z ⟨b, Finset.mem_coe.mp hb⟩ := by
        dsimp only [extend] at hab
        rw [dite_eq_left (Finset.mem_coe.mp ha), dite_eq_left (Finset.mem_coe.mp hb)] at hab
        exact hab
      exact congrArg Subtype.val (hz hab')
    rw [Subtype.ext_iff]
    change finsetArgmax hs (extend z) = i₁.1 ↔ _
    rw [finsetArgmax_eq_iff_of_injOn hs hinj_ext]
    refine ⟨fun h j hj ↦ ?_, fun h ↦ ⟨i₁.2, fun a ha hne ↦ ?_⟩⟩
    · simpa [extend, j.2, i₁.2] using h.2 j.1 j.2 (fun heq ↦ hj (Subtype.ext heq))
    · have hne' : (⟨a, ha⟩ : s) ≠ i₁ := fun heq ↦ hne (congrArg Subtype.val heq)
      simpa [extend, ha, i₁.2] using h ⟨a, ha⟩ hne'
  have hmain := measure_fintypeArgmax_eq_and_sup'_mem hne hUs_ind hUs_law argmaxS hmeas_argmaxS
    hinj_argmaxS ⟨a₀, ha₀⟩ hB
  have heqL : {ω | finsetArgmax hs (fun a ↦ U a ω) = a₀ ∧ s.sup' hs (fun a ↦ U a ω) ∈ B} =
      {ω | argmaxS (fun i ↦ Us i ω) = ⟨a₀, ha₀⟩ ∧
        Finset.univ.sup' hne (fun i ↦ Us i ω) ∈ B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hsup_eq, harg_eq, Us, Subtype.ext_iff]
  have heqR : {ω | s.sup' hs (fun a ↦ U a ω) ∈ B} =
      {ω | Finset.univ.sup' hne (fun i ↦ Us i ω) ∈ B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hsup_eq, Us]
  simpa only [heqL, heqR, Fintype.card_coe] using hmain

/-- `Papers.arxiv_2309_05998.finsetArgmax` of independent `Unif[0, 1]` random variables on `s` is
uniformly distributed on `s`. -/
theorem measure_finsetArgmax_eq {α : Type*} [Encodable α] {s : Finset α} (hs : s.Nonempty)
    {U : α → Ω → ℝ} (hU_ind : iIndepFun U P)
    (hU_law : ∀ a, HasLaw (U a) (uniformMeasure 0 1) P) {a₀ : α} (ha₀ : a₀ ∈ s) :
    P {ω | finsetArgmax hs (fun a ↦ U a ω) = a₀} = (s.card : ℝ≥0∞)⁻¹ := by
  simpa using measure_finsetArgmax_eq_and_sup'_mem hs hU_ind hU_law ha₀ MeasurableSet.univ

/-- `Papers.arxiv_2309_05998.finsetArgmax` and `s.sup' hs` of independent `Unif[0, 1]` random
variables
are independent. -/
theorem indepFun_finsetArgmax_sup' {α : Type*} [Encodable α] [MeasurableSpace α]
    {s : Finset α} (hs : s.Nonempty) {U : α → Ω → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ a, HasLaw (U a) (uniformMeasure 0 1) P) :
    IndepFun (fun ω ↦ finsetArgmax hs (fun a ↦ U a ω))
      (fun ω ↦ s.sup' hs (fun a ↦ U a ω)) P := by
  obtain ⟨U', _, hU_eq, hU'_ind, hU'_meas, hU'_law⟩ := uniform_ae_mk hU_ind hU_law
  have hInd' : IndepFun (fun ω ↦ finsetArgmax hs (fun a ↦ U' a ω))
      (fun ω ↦ s.sup' hs (fun a ↦ U' a ω)) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro S B _ hB
    have hpre1 : (fun ω ↦ finsetArgmax hs (fun a ↦ U' a ω)) ⁻¹' S ∩
        (fun ω ↦ s.sup' hs (fun a ↦ U' a ω)) ⁻¹' B =
        ⋃ a₀ ∈ ((s : Set α) ∩ S), {ω | finsetArgmax hs (fun a ↦ U' a ω) = a₀ ∧
          s.sup' hs (fun a ↦ U' a ω) ∈ B} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq,
        exists_and_left, exists_eq_left']
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨finsetArgmax_mem hs _, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    have hpre2 : (fun ω ↦ finsetArgmax hs (fun a ↦ U' a ω)) ⁻¹' S =
        ⋃ a₀ ∈ ((s : Set α) ∩ S), {ω | finsetArgmax hs (fun a ↦ U' a ω) = a₀} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨finsetArgmax (s := s) hs (fun a ↦ U' a ω),
          ⟨finsetArgmax_mem hs _, h⟩, rfl⟩,
        fun ⟨_, ⟨_, h⟩, heq⟩ ↦ heq ▸ h⟩
    have hmeas_arg : ∀ a₀ : α, MeasurableSet {ω | finsetArgmax hs (fun a ↦ U' a ω) = a₀} :=
      fun a₀ ↦ (measurableSet_finsetArgmax_eq hs a₀).preimage (measurable_pi_iff.mpr hU'_meas)
    have hmeas_max : MeasurableSet {ω | s.sup' hs (fun a ↦ U' a ω) ∈ B} := by
      have hsup_eq' : (fun ω ↦ s.sup' hs (fun a ↦ U' a ω)) =
          s.sup' hs fun a ω ↦ U' a ω := by
        ext ω; simp [Finset.sup'_apply]
      have hsup_meas : Measurable fun ω ↦ s.sup' hs (fun a ↦ U' a ω) := by
        rw [hsup_eq']
        exact Finset.measurable_sup' hs fun a _ ↦ hU'_meas a
      exact hsup_meas hB
    have hdisj1 : ((s : Set α) ∩ S).PairwiseDisjoint fun a₀ ↦
        {ω | finsetArgmax hs (fun a ↦ U' a ω) = a₀ ∧ s.sup' hs (fun a ↦ U' a ω) ∈ B} :=
      fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω hwa hwb ↦ hab (hwa.1.symm.trans hwb.1)
    have hdisj2 : ((s : Set α) ∩ S).PairwiseDisjoint fun a₀ ↦
        {ω | finsetArgmax hs (fun a ↦ U' a ω) = a₀} :=
      fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω hwa hwb ↦ hab (hwa.symm.trans hwb)
    rw [hpre1, hpre2,
      measure_biUnion ((s : Set α) ∩ S).to_countable hdisj1 fun a₀ _ ↦
        (hmeas_arg a₀).inter hmeas_max,
      measure_biUnion ((s : Set α) ∩ S).to_countable hdisj2 fun a₀ _ ↦ hmeas_arg a₀]
    have hterm1 : ∀ a₀ ∈ (s : Set α) ∩ S,
        P {ω | finsetArgmax hs (fun a ↦ U' a ω) = a₀ ∧ s.sup' hs (fun a ↦ U' a ω) ∈ B} =
          (s.card : ℝ≥0∞)⁻¹ * P {ω | s.sup' hs (fun a ↦ U' a ω) ∈ B} := fun a₀ ha₀ ↦
      measure_finsetArgmax_eq_and_sup'_mem hs hU'_ind hU'_law ha₀.1 hB
    have hterm2 : ∀ a₀ ∈ (s : Set α) ∩ S,
        P {ω | finsetArgmax hs (fun a ↦ U' a ω) = a₀} = (s.card : ℝ≥0∞)⁻¹ := fun a₀ ha₀ ↦
      measure_finsetArgmax_eq hs hU'_ind hU'_law ha₀.1
    rw [tsum_congr (fun a₀ : ↑((s : Set α) ∩ S) ↦ hterm1 a₀.1 a₀.2),
      tsum_congr (fun a₀ : ↑((s : Set α) ∩ S) ↦ hterm2 a₀.1 a₀.2)]
    exact ENNReal.tsum_mul_right
  refine hInd'.congr ?_ ?_
  · filter_upwards [hU_eq] with ω hω
    exact congrArg (finsetArgmax hs) (funext fun a ↦ (hω a).symm)
  · filter_upwards [hU_eq] with ω hω
    exact congrArg (s.sup' hs) (funext fun a ↦ (hω a).symm)

omit [IsProbabilityMeasure P] in
/-- Conditioning `Papers.arxiv_2309_05998.finsetArgmax` and `s.sup' hs` on an independent event
`E`
measurable with respect to a σ-algebra `mS` independent of `U`. -/
theorem measure_inter_finsetArgmax_eq_and_sup'_mem {α : Type*} [Encodable α] {s : Finset α}
    (hs : s.Nonempty) {U : α → Ω → ℝ} (hU_ind : iIndepFun U P)
    (hU_law : ∀ a, HasLaw (U a) (uniformMeasure 0 1) P)
    (mS : MeasurableSpace Ω)
    (hSU : @Indep Ω mS (MeasurableSpace.comap (fun ω a ↦ U a ω) inferInstance) mΩ P)
    {E : Set Ω} (hE : MeasurableSet[mS] E) {a₀ : α} (ha₀ : a₀ ∈ s)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P (E ∩ {ω | finsetArgmax hs (fun a ↦ U a ω) = a₀ ∧ s.sup' hs (fun a ↦ U a ω) ∈ B}) =
      P E * (s.card : ℝ≥0∞)⁻¹ * P {ω | s.sup' hs (fun a ↦ U a ω) ∈ B} := by
  let T : Set (α → ℝ) := {x | finsetArgmax hs x = a₀ ∧ s.sup' hs x ∈ B}
  have hsup_eq' : (fun x : α → ℝ ↦ s.sup' hs (fun a ↦ x a)) =
      s.sup' hs fun a (x : α → ℝ) ↦ x a := by
    ext x; simp [Finset.sup'_apply]
  have hsup_meas : Measurable (fun x : α → ℝ ↦ s.sup' hs (fun a ↦ x a)) := by
    rw [hsup_eq']
    exact Finset.measurable_sup' hs fun a _ ↦ measurable_pi_apply a
  have hT_meas : MeasurableSet T :=
    (measurableSet_finsetArgmax_eq hs a₀).inter (hB.preimage hsup_meas)
  have hT_comap : MeasurableSet[MeasurableSpace.comap (fun ω a ↦ U a ω) inferInstance]
      ((fun ω a ↦ U a ω) ⁻¹' T) := ⟨T, hT_meas, rfl⟩
  have hindep_set :=
    (@Indep_iff Ω mS _ mΩ P).mp hSU E ((fun ω a ↦ U a ω) ⁻¹' T) hE hT_comap
  change P (E ∩ (fun ω a ↦ U a ω) ⁻¹' T) = _
  rw [hindep_set, mul_assoc]
  exact congrArg (P E * ·)
    (@measure_finsetArgmax_eq_and_sup'_mem Ω mΩ P _ _ _ hs U hU_ind hU_law a₀ ha₀ B hB)

omit [IsProbabilityMeasure P] in
/-- Conditioning `Papers.arxiv_2309_05998.finsetArgmax` on a random finite subset `S : Ω → Finset
α`
independent of the marker family `U`. -/
theorem measure_finsetArgmax_eq_given_indepFun {α : Type*} [Encodable α]
    {mF : MeasurableSpace (Finset α)} [MeasurableSingletonClass (Finset α)]
    {S : Ω → Finset α} {U : α → Ω → ℝ} (hU_ind : iIndepFun U P)
    (hU_law : ∀ a, HasLaw (U a) (uniformMeasure 0 1) P)
    (hSU : IndepFun S (fun ω a ↦ U a ω) P)
    {s : Finset α} (hs : s.Nonempty) {a₀ : α} (ha₀ : a₀ ∈ s)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P {ω | S ω = s ∧ finsetArgmax hs (fun a ↦ U a ω) = a₀ ∧
        s.sup' hs (fun a ↦ U a ω) ∈ B} =
      P {ω | S ω = s} * (s.card : ℝ≥0∞)⁻¹ * P {ω | s.sup' hs (fun a ↦ U a ω) ∈ B} := by
  have hE : MeasurableSet[MeasurableSpace.comap S mF] {ω | S ω = s} :=
    ⟨{s}, measurableSet_singleton s, rfl⟩
  exact measure_inter_finsetArgmax_eq_and_sup'_mem hs hU_ind hU_law
    (MeasurableSpace.comap S mF) hSU hE ha₀ hB

end UniformSamples

end FiniteMax

end Papers.arxiv_2309_05998
