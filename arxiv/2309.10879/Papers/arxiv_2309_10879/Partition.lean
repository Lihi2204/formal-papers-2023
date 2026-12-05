module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Seliutin, "On integration with
   respect to filter", arXiv:2309.10879, https://arxiv.org/abs/2309.10879v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Tagged Partitions and Riemann Sums on Closed Intervals

This module defines tagged partitions `TaggedPartition a b` of a non-degenerate closed real
interval `[a, b]` (`a < b`), subinterval lengths, partition diameter (mesh), the pointwise tag
length function `ℓ(Π, T, τ)`, general vector-valued Riemann sums `S(f, Π, T)`, and basic
uniform and single-interval tagged partition constructors.

## Main declarations

- `Papers.arxiv_2309_10879.TaggedPartition`: tagged partition `(Π, T)` of `[a, b]` with
  strictly increasing partition nodes `a = ξ₀ < ξ₁ < ⋯ < ξₙ = b` and strictly increasing tags
  `t₁ < ⋯ < tₙ` with `tₖ ∈ [ξₖ₋₁, ξₖ]`.
- `Papers.arxiv_2309_10879.TaggedPartition.subLength`: length `Δₖ = ξₖ - ξₖ₋₁` of the `k`-th
  subinterval.
- `Papers.arxiv_2309_10879.TaggedPartition.diam`: diameter (mesh) `d(Π) = maxₖ Δₖ`.
- `Papers.arxiv_2309_10879.TaggedPartition.lengthAt`: pointwise length function `ℓ(Π, T, τ)`.
- `Papers.arxiv_2309_10879.riemannSum`: Riemann sum `S(f, Π, T) = ∑ₖ Δₖ • f(tₖ)`.
- `Papers.arxiv_2309_10879.uniformPartition`: uniform tagged partition of `[a, b]` into `m`
  equal subintervals with midpoint tags.
- `Papers.arxiv_2309_10879.singleIntervalPartition`: single-subinterval tagged partition of
  `[a, b]` with arbitrary tag `t ∈ [a, b]`.

## Source correspondence

- Dmytro Seliutin, *On integration with respect to filter* (`arXiv:2309.10879v1`), Section 1
  (`main.tex`, lines 93–94), Section 2 (lines 99–103),
  Section 3 (line 206), and Section 4 (lines 342–345).

## Formalization Notes

- None for this module; see `README.md#formalization-notes` for Section 5 notes.
-/

@[expose] public section

namespace Papers.arxiv_2309_10879

/-- A tagged partition `(Π, T)` of a closed interval `[a, b]`, given by `n ≥ 1` subintervals
`[ξₖ₋₁, ξₖ]` with strictly increasing nodes `a = ξ₀ < ξ₁ < ⋯ < ξₙ = b` and strictly increasing
tags `t₁ < ⋯ < tₙ` satisfying `tₖ ∈ [ξₖ₋₁, ξₖ]`. -/
structure TaggedPartition (a b : ℝ) where
  /-- Number of subintervals in the partition. -/
  n : ℕ
  /-- Positivity of the number of subintervals. -/
  hn : 0 < n
  /-- Partition nodes `a = ξ₀ < ξ₁ < ⋯ < ξₙ = b`. -/
  pts : Fin (n + 1) → ℝ
  /-- Left endpoint condition `ξ₀ = a`. -/
  pts_zero : pts 0 = a
  /-- Right endpoint condition `ξₙ = b`. -/
  pts_last : pts (Fin.last n) = b
  /-- Strict monotonicity of the partition nodes. -/
  pts_strictMono : StrictMono pts
  /-- Tags `t₁ < ⋯ < tₙ` in `[a, b]`. -/
  tags : Fin n → Set.Icc a b
  /-- Containment of each tag `tₖ` in its subinterval `[ξₖ₋₁, ξₖ]`. -/
  tags_mem : ∀ k : Fin n, (tags k : ℝ) ∈ Set.Icc (pts k.castSucc) (pts k.succ)
  /-- Strict monotonicity of the tags (in particular, all tags are distinct). -/
  tags_strictMono : StrictMono tags

namespace TaggedPartition

variable {a b : ℝ}

/-- Extensionality for tagged partitions with equal subinterval counts, nodes, and tags. -/
@[ext (iff := false)]
theorem ext {p₁ p₂ : TaggedPartition a b} (hn : p₁.n = p₂.n)
    (hpts : ∀ i : Fin (p₂.n + 1), p₁.pts (Fin.cast (by omega) i) = p₂.pts i)
    (htags : ∀ k : Fin p₂.n, p₁.tags (Fin.cast hn.symm k) = p₂.tags k) : p₁ = p₂ := by
  cases p₁ with
  | mk n₁ hn₁ pts₁ z₁ l₁ m₁ tags₁ tm₁ tsm₁ =>
    cases p₂ with
    | mk n₂ hn₂ pts₂ z₂ l₂ m₂ tags₂ tm₂ tsm₂ =>
      dsimp at hn
      subst hn
      have hpts' : pts₁ = pts₂ := funext fun i ↦ by simpa using hpts i
      have htags' : tags₁ = tags₂ := funext fun k ↦ by simpa using htags k
      subst hpts' htags'
      rfl

/-- Every tagged partition of `[a, b]` witnesses `a < b`. -/
theorem lt_end (p : TaggedPartition a b) : a < b := by
  have hpos : (0 : Fin (p.n + 1)) < Fin.last p.n := by
    rw [Fin.lt_def]
    exact p.hn
  calc
    a = p.pts 0 := p.pts_zero.symm
    _ < p.pts (Fin.last p.n) := p.pts_strictMono hpos
    _ = b := p.pts_last

/-- Length `Δₖ = ξₖ - ξₖ₋₁` of the `k`-th subinterval of `p`. -/
def subLength (p : TaggedPartition a b) (k : Fin p.n) : ℝ :=
  p.pts k.succ - p.pts k.castSucc

theorem subLength_def (p : TaggedPartition a b) (k : Fin p.n) :
    p.subLength k = p.pts k.succ - p.pts k.castSucc := rfl

/-- Each subinterval of a tagged partition has strictly positive length. -/
theorem subLength_pos (p : TaggedPartition a b) (k : Fin p.n) : 0 < p.subLength k := by
  rw [subLength_def, sub_pos]
  exact p.pts_strictMono Fin.castSucc_lt_succ

/-- Each subinterval of a tagged partition has non-negative length. -/
theorem subLength_nonneg (p : TaggedPartition a b) (k : Fin p.n) : 0 ≤ p.subLength k :=
  (p.subLength_pos k).le

/-- The subinterval lengths of a tagged partition of `[a, b]` sum to `b - a`. -/
theorem sum_subLength (p : TaggedPartition a b) : ∑ k : Fin p.n, p.subLength k = b - a := by
  rw [Finset.sum_fin_eq_sum_range]
  let g : ℕ → ℝ := fun i ↦ if h : i < p.n + 1 then p.pts ⟨i, h⟩ else 0
  have hcongr : ∀ k ∈ Finset.range p.n,
      (if h : k < p.n then p.subLength ⟨k, h⟩ else 0) = g (k + 1) - g k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk1 : k + 1 < p.n + 1 := by omega
    have hk0 : k < p.n + 1 := by omega
    simp only [g, hk, hk1, hk0, ↓reduceDIte, subLength_def]
    rfl
  rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub]
  have hn1 : p.n < p.n + 1 := Nat.lt_succ_self p.n
  have h01 : 0 < p.n + 1 := Nat.succ_pos p.n
  have hlast : (⟨p.n, hn1⟩ : Fin (p.n + 1)) = Fin.last p.n := rfl
  have hzero : (⟨0, h01⟩ : Fin (p.n + 1)) = 0 := rfl
  simp only [g, hn1, h01, ↓reduceDIte, hlast, hzero, p.pts_last, p.pts_zero]

/-- Diameter (mesh) `d(Π) = maxₖ Δₖ` of a tagged partition. -/
def diam (p : TaggedPartition a b) : ℝ :=
  Finset.univ.sup' ⟨⟨0, p.hn⟩, Finset.mem_univ _⟩ p.subLength

theorem diam_def (p : TaggedPartition a b) :
    p.diam = Finset.univ.sup' ⟨⟨0, p.hn⟩, Finset.mem_univ _⟩ p.subLength := rfl

/-- Every subinterval length is bounded above by the partition diameter. -/
theorem subLength_le_diam (p : TaggedPartition a b) (k : Fin p.n) : p.subLength k ≤ p.diam :=
  Finset.le_sup' p.subLength (Finset.mem_univ k)

/-- The diameter of every tagged partition is strictly positive. -/
theorem diam_pos (p : TaggedPartition a b) : 0 < p.diam :=
  lt_of_lt_of_le (p.subLength_pos ⟨0, p.hn⟩) (p.subLength_le_diam ⟨0, p.hn⟩)

/-- Characterization of `p.diam < δ` in terms of individual subinterval lengths. -/
theorem diam_lt_iff (p : TaggedPartition a b) {δ : ℝ} :
    p.diam < δ ↔ ∀ k : Fin p.n, p.subLength k < δ := by
  rw [diam_def, Finset.sup'_lt_iff (H := ⟨⟨0, p.hn⟩, Finset.mem_univ _⟩)]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

/-- Finite set of tags `T = {t₁, …, tₙ}` of a tagged partition. -/
noncomputable def tagSet (p : TaggedPartition a b) : Finset (Set.Icc a b) :=
  Finset.univ.image p.tags

theorem tagSet_def (p : TaggedPartition a b) : p.tagSet = Finset.univ.image p.tags := rfl

@[simp]
theorem mem_tagSet {p : TaggedPartition a b} {τ : Set.Icc a b} :
    τ ∈ p.tagSet ↔ ∃ k : Fin p.n, p.tags k = τ := by
  simp [tagSet_def]

/-- The tag set `T` has cardinality equal to the number of subintervals `n`. -/
theorem card_tagSet (p : TaggedPartition a b) : p.tagSet.card = p.n := by
  rw [tagSet_def, Finset.card_image_of_injective _ p.tags_strictMono.injective, Finset.card_fin]

/-- Pointwise tag length `ℓ(Π, T, τ)`: the length of the subinterval tagged by `τ` when `τ ∈ T`,
and `0` otherwise. -/
noncomputable def lengthAt (p : TaggedPartition a b) (τ : Set.Icc a b) : ℝ :=
  if h : ∃ k : Fin p.n, p.tags k = τ then p.subLength h.choose else 0

theorem lengthAt_def (p : TaggedPartition a b) (τ : Set.Icc a b) :
    p.lengthAt τ = if h : ∃ k : Fin p.n, p.tags k = τ then p.subLength h.choose else 0 := rfl

@[simp]
theorem lengthAt_tags (p : TaggedPartition a b) (k : Fin p.n) :
    p.lengthAt (p.tags k) = p.subLength k := by
  have h : ∃ j : Fin p.n, p.tags j = p.tags k := ⟨k, rfl⟩
  simp only [lengthAt_def, h, ↓reduceDIte]
  congr 1
  exact p.tags_strictMono.injective h.choose_spec

@[simp]
theorem lengthAt_of_not_mem_tagSet {p : TaggedPartition a b} {τ : Set.Icc a b}
    (h : τ ∉ p.tagSet) : p.lengthAt τ = 0 := by
  rw [lengthAt_def, dite_eq_right]
  intro hk
  exact absurd (mem_tagSet.mpr hk) h

/-- `ℓ(Π, T, τ)` is always non-negative. -/
theorem lengthAt_nonneg (p : TaggedPartition a b) (τ : Set.Icc a b) : 0 ≤ p.lengthAt τ := by
  by_cases h : τ ∈ p.tagSet
  · obtain ⟨k, rfl⟩ := mem_tagSet.mp h
    rw [lengthAt_tags]
    exact p.subLength_nonneg k
  · rw [lengthAt_of_not_mem_tagSet h]

/-- `ℓ(Π, T, τ) > 0` if and only if `τ ∈ T`. -/
theorem lengthAt_pos_iff {p : TaggedPartition a b} {τ : Set.Icc a b} :
    0 < p.lengthAt τ ↔ τ ∈ p.tagSet := by
  constructor
  · intro hpos
    by_contra hnot
    rw [lengthAt_of_not_mem_tagSet hnot] at hpos
    exact lt_irrefl 0 hpos
  · intro hmem
    obtain ⟨k, rfl⟩ := mem_tagSet.mp hmem
    rw [lengthAt_tags]
    exact p.subLength_pos k

/-- `ℓ(Π, T, τ) = 0` if and only if `τ ∉ T`. -/
theorem lengthAt_eq_zero_iff {p : TaggedPartition a b} {τ : Set.Icc a b} :
    p.lengthAt τ = 0 ↔ τ ∉ p.tagSet := by
  constructor
  · intro hz hmem
    exact (lengthAt_pos_iff.mpr hmem).ne' hz
  · exact lengthAt_of_not_mem_tagSet

/-- Sum of `ℓ(Π, T, τ)` over `τ ∈ T` equals `b - a`. -/
theorem sum_lengthAt_tagSet (p : TaggedPartition a b) :
    ∑ τ ∈ p.tagSet, p.lengthAt τ = b - a := by
  rw [tagSet_def, Finset.sum_image (fun i _ j _ h ↦ p.tags_strictMono.injective h)]
  simp only [lengthAt_tags]
  exact p.sum_subLength

end TaggedPartition

section RiemannSum

variable {a b : ℝ}

/-- Riemann sum `S(f, Π, T) = ∑ₖ Δₖ • f(tₖ)` of `f : [a, b] → E` over a tagged partition `p`. -/
def riemannSum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : Set.Icc a b → E) (p : TaggedPartition a b) : E :=
  ∑ k : Fin p.n, p.subLength k • f (p.tags k)

theorem riemannSum_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : Set.Icc a b → E) (p : TaggedPartition a b) :
    riemannSum f p = ∑ k : Fin p.n, p.subLength k • f (p.tags k) := rfl

/-- Expression of the Riemann sum via `ℓ(Π, T, τ)` summed over `τ ∈ T`. -/
theorem riemannSum_eq_sum_lengthAt {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : Set.Icc a b → E) (p : TaggedPartition a b) :
    riemannSum f p = ∑ τ ∈ p.tagSet, p.lengthAt τ • f τ := by
  rw [riemannSum_def, TaggedPartition.tagSet_def,
    Finset.sum_image (fun i _ j _ h ↦ p.tags_strictMono.injective h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [p.lengthAt_tags]

/-- Additivity of the Riemann sum in the integrand. -/
theorem riemannSum_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f g : Set.Icc a b → E) (p : TaggedPartition a b) :
    riemannSum (fun t ↦ f t + g t) p = riemannSum f p + riemannSum g p := by
  simp only [riemannSum_def, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of the Riemann sum in the integrand. -/
theorem riemannSum_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (f : Set.Icc a b → E) (p : TaggedPartition a b) :
    riemannSum (fun t ↦ c • f t) p = c • riemannSum f p := by
  simp only [riemannSum_def, Finset.smul_sum, smul_comm _ c]

/-- Subtraction of Riemann sums for real-valued functions. -/
theorem riemannSum_sub (f g : Set.Icc a b → ℝ) (p : TaggedPartition a b) :
    riemannSum (fun t ↦ f t - g t) p = riemannSum f p - riemannSum g p := by
  simp only [riemannSum_def, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

/-- Riemann sum of a constant real function equals `c * (b - a)`. -/
theorem riemannSum_const (c : ℝ) (p : TaggedPartition a b) :
    riemannSum (fun _ : Set.Icc a b ↦ c) p = c * (b - a) := by
  simp only [riemannSum_def, smul_eq_mul, mul_comm _ c, ← Finset.mul_sum, p.sum_subLength]

/-- Uniform bound on `|S(f, Π, T)|` when `|f(t)| ≤ C` on `[a, b]`. -/
theorem abs_riemannSum_le {f : Set.Icc a b → ℝ} {C : ℝ}
    (hC : ∀ t : Set.Icc a b, |f t| ≤ C) (p : TaggedPartition a b) :
    |riemannSum f p| ≤ C * (b - a) := by
  calc
    |riemannSum f p| ≤ ∑ k : Fin p.n, |p.subLength k * f (p.tags k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin p.n, p.subLength k * |f (p.tags k)| := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_mul, abs_of_pos (p.subLength_pos k)]
    _ ≤ ∑ k : Fin p.n, p.subLength k * C := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hC (p.tags k)) (p.subLength_nonneg k)
    _ = C * (b - a) := by
      rw [← Finset.sum_mul, p.sum_subLength, mul_comm]

end RiemannSum

section Constructors

/-- Single-subinterval tagged partition of `[a, b]` (`a < b`) with tag `t ∈ [a, b]`. -/
def singleIntervalPartition {a b : ℝ} (hab : a < b) (t : Set.Icc a b) : TaggedPartition a b where
  n := 1
  hn := Nat.one_pos
  pts i := if i = 0 then a else b
  pts_zero := rfl
  pts_last := rfl
  pts_strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  tags _ := t
  tags_mem k := by
    fin_cases k
    exact t.2
  tags_strictMono := by
    intro i j hij
    fin_cases i
    fin_cases j
    simp at hij

@[simp]
theorem singleIntervalPartition_n {a b : ℝ} (hab : a < b) (t : Set.Icc a b) :
    (singleIntervalPartition hab t).n = 1 := rfl

@[simp]
theorem singleIntervalPartition_subLength {a b : ℝ} (hab : a < b) (t : Set.Icc a b)
    (k : Fin 1) :
    (singleIntervalPartition hab t).subLength k = b - a := by
  fin_cases k
  rfl

@[simp]
theorem singleIntervalPartition_diam {a b : ℝ} (hab : a < b) (t : Set.Icc a b) :
    (singleIntervalPartition hab t).diam = b - a := by
  refine le_antisymm ?_ ?_
  · rw [TaggedPartition.diam_def]
    exact Finset.sup'_le _ _ fun k _ ↦ (singleIntervalPartition_subLength hab t k).le
  · have h := (singleIntervalPartition hab t).subLength_le_diam (0 : Fin 1)
    simpa using h

@[simp]
theorem riemannSum_singleIntervalPartition {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (hab : a < b) (f : Set.Icc a b → E) (t : Set.Icc a b) :
    riemannSum f (singleIntervalPartition hab t) = (b - a) • f t := by
  simp [riemannSum_def, TaggedPartition.subLength_def, singleIntervalPartition]

/-- Uniform tagged partition of `[a, b]` (`a < b`) into `m ≥ 1` equal subintervals with
midpoint tags. -/
noncomputable def uniformPartition {a b : ℝ} (hab : a < b) (m : ℕ) (hm : 0 < m) :
    TaggedPartition a b where
  n := m
  hn := hm
  pts i := a + (b - a) * (i : ℝ) / m
  pts_zero := by simp
  pts_last := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp [mul_div_cancel_right₀ _ hm']
  pts_strictMono := by
    intro i j hij
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hba : 0 < b - a := sub_pos.mpr hab
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    dsimp
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hij' hba) hm']
  tags k :=
    ⟨a + (b - a) * ((k : ℝ) + 1 / 2) / m, by
      have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
      have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 / 2 := by positivity
      have hk1 : (k : ℝ) + 1 / 2 ≤ (m : ℝ) := by
        have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
        linarith
      constructor
      · have : 0 ≤ (b - a) * ((k : ℝ) + 1 / 2) / m := div_nonneg (mul_nonneg hba hk0) hm'.le
        linarith
      · have hle : (b - a) * ((k : ℝ) + 1 / 2) / m ≤ b - a := by
          rw [div_le_iff₀ hm']
          exact mul_le_mul_of_nonneg_left hk1 hba
        linarith⟩
  tags_mem k := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
    dsimp
    constructor
    · have : (b - a) * (k : ℝ) / m ≤ (b - a) * ((k : ℝ) + 1 / 2) / m := by
        gcongr
        linarith
      linarith
    · have h1 : (b - a) * ((k : ℝ) + 1 / 2) / m ≤ (b - a) * ((k : ℝ) + 1) / m := by
        gcongr
        linarith
      simpa [Nat.cast_add, Nat.cast_one] using add_le_add_left h1 a
  tags_strictMono := by
    intro i j hij
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hba : 0 < b - a := sub_pos.mpr hab
    have hij' : (i : ℝ) + 1 / 2 < (j : ℝ) + 1 / 2 := by
      have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      linarith
    rw [Subtype.mk_lt_mk]
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hij' hba) hm']

@[simp]
theorem uniformPartition_n {a b : ℝ} (hab : a < b) (m : ℕ) (hm : 0 < m) :
    (uniformPartition hab m hm).n = m := rfl

theorem uniformPartition_pts {a b : ℝ} (hab : a < b) (m : ℕ) (hm : 0 < m)
    (i : Fin (m + 1)) :
    (uniformPartition hab m hm).pts i = a + (b - a) * (i : ℝ) / m := rfl

theorem uniformPartition_tags {a b : ℝ} (hab : a < b) (m : ℕ) (hm : 0 < m)
    (k : Fin m) :
    ((uniformPartition hab m hm).tags k : ℝ) = a + (b - a) * ((k : ℝ) + 1 / 2) / m := rfl

@[simp]
theorem uniformPartition_subLength {a b : ℝ} (hab : a < b) (m : ℕ) (hm : 0 < m)
    (k : Fin m) :
    (uniformPartition hab m hm).subLength k = (b - a) / m := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  dsimp [TaggedPartition.subLength, uniformPartition]
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp [hm']
  ring

@[simp]
theorem uniformPartition_diam {a b : ℝ} (hab : a < b) (m : ℕ) (hm : 0 < m) :
    (uniformPartition hab m hm).diam = (b - a) / m := by
  refine le_antisymm ?_ ?_
  · rw [TaggedPartition.diam_def]
    exact Finset.sup'_le _ _ fun k _ ↦ (uniformPartition_subLength hab m hm k).le
  · have h := (uniformPartition hab m hm).subLength_le_diam ⟨0, hm⟩
    simpa using h

end Constructors

end Papers.arxiv_2309_10879
