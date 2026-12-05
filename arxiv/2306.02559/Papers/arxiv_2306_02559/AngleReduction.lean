module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuma Tateiri, "Efficient Exact
   Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron", arXiv:2306.02559,
   https://arxiv.org/abs/2306.02559, DOI: https://doi.org/10.1142/S0218195923500048. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

/-!
# Circular Angle Ranges and Hyperbolic-Vertex Reduction (Reduced GIT)

This module formalizes the angular reduction procedure of Sections 6.1–6.2 (Algorithm 7,
Remark 6.1, and the five-angle worked example of Section 6.1) of Kazuma Tateiri,
*Efficient Exact Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron*
(`arXiv:2306.02559`).

At a hyperbolic vertex `v` of total angle `τ > 2π` with excess `δ = τ - 2π > 0`, an incoming
geodesic at angle `α` (measured modulo `τ` from a fixed reference edge `e_v`) can continue
as a geodesic at outgoing angle `β` iff both side angles at `v` are at least `π`, i.e.
`β ∈ [α + π, α - π + τ] (mod τ)`.

When geodesics arrive sequentially in ascending order of length (depth), Algorithm 7 trims
each new outgoing cone `[α + π, α - π + τ]` by the already-covered cones of previous
incoming angles `prev` using predecessor/successor queries within `(α - δ, α)` and
`(α, α + δ)` modulo `τ`.

## Formalization Note (Duplicate Incoming Angles)

In Algorithm 7 (`main.tex:589–598`), the pseudocode queries open intervals `(α - δ, α)` and
`(α, α + δ)`. If a second geodesic arrives at `v` along an already-seen incoming angle
`α ∈ prev (mod τ)` with no other angle within distance `δ`, those strict open queries fail
to see `α` itself and re-emit `[α + π, α - π + τ]`, violating Remark 6.1's disjointness
property. We prove this counterexample (`naiveReducedBounds_duplicate_overlap`) and
formalize the sharp repair `reducedBounds` using half-closed queries `(α - δ, α]` and
`[α, α + δ)` modulo `τ`, which agrees verbatim with Algorithm 7 whenever incoming angles
are distinct modulo `τ` (`reducedBounds_eq_naiveReducedBounds_of_notMem`).

## Main definitions

* `InCircularArc`, `InOpenCircularArc`: closed and open circular arcs modulo `τ`.
* `Connectable`: geodesic angle connectability at a vertex of total angle `τ`.
* `naiveReducedBounds`: literal open-interval reduction of Algorithm 7.
* `reducedBounds`: repaired half-closed reduction guaranteeing exact coverage and
  pairwise interior disjointness even with repeated incoming angles.
* `sequentialReducedBounds`: sequential application of `reducedBounds` along an arrival
  list of incoming angles.

## Main results

* `connectable_symm`: vertex connectability is symmetric in incoming and outgoing angles.
* `connectable_iff_side_angles`: equivalence with Definition 2.3(2) (`α_side ≥ π, β_side ≥ π`).
* `not_connectable_of_lt_two_pi`: no incoming/outgoing pair is connectable at a spherical vertex.
* `naiveReducedBounds_duplicate_overlap`: counterexample showing literal open-interval
  Algorithm 7 re-emits a full cone on duplicate incoming angles.
* `reducedBounds_eq_naiveReducedBounds_of_notMem`: exact agreement with Algorithm 7 on
  distinct incoming angles modulo `τ`.
* `mem_open_reducedBounds_iff`: exact characterization of uncovered interior outgoing angles.
* `reducedRanges_pairwise_disjoint`: pairwise disjointness of open reduced outgoing ranges
  (Remark 6.1).
* `reducedRanges_cover_union`: exact coverage of the union of full outgoing cones.
* `reducedRanges_min_depth`: minimum-depth invariant when arrivals are sorted by depth
  (Section 6.3–6.4).
* `section6_five_angle_example`: verification of the five-angle worked example
  (`α₁ < α₂ < α₅ < α₄ < α₃ < α₁ + τ`, `ι₅ = ∅`) from Section 6.1.
-/

public section

namespace Papers.arxiv_2306_02559

/-- `x` lies in the closed circular arc `[a, b]` modulo `τ`. -/
def InCircularArc (τ a b x : ℝ) : Prop :=
  ∃ k : ℤ, a ≤ x + k * τ ∧ x + k * τ ≤ b

/-- `x` lies in the open circular arc `(a, b)` modulo `τ`. -/
def InOpenCircularArc (τ a b x : ℝ) : Prop :=
  ∃ k : ℤ, a < x + k * τ ∧ x + k * τ < b

/-- An incoming angle `α` and outgoing angle `β` at a vertex of total angle `τ` are
*connectable* as a geodesic iff `β ∈ [α + π, α - π + τ] (mod τ)` (Definition 2.3(2),
Section 6.1). -/
def Connectable (τ α β : ℝ) : Prop :=
  InCircularArc τ (α + Real.pi) (α - Real.pi + τ) β

/-- Periodicity of `InCircularArc` in `x` modulo `τ`. -/
theorem inCircularArc_add_int_mul (τ a b x : ℝ) (m : ℤ) :
    InCircularArc τ a b (x + m * τ) ↔ InCircularArc τ a b x := by
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨m + k, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, h1, h2⟩
    refine ⟨k - m, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Periodicity of `InOpenCircularArc` in `x` modulo `τ`. -/
theorem inOpenCircularArc_add_int_mul (τ a b x : ℝ) (m : ℤ) :
    InOpenCircularArc τ a b (x + m * τ) ↔ InOpenCircularArc τ a b x := by
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨m + k, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, h1, h2⟩
    refine ⟨k - m, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Periodicity of `Connectable` in the second argument modulo `τ`. -/
theorem connectable_add_int_mul_right (τ α β : ℝ) (m : ℤ) :
    Connectable τ α (β + m * τ) ↔ Connectable τ α β :=
  inCircularArc_add_int_mul τ _ _ β m

/-- Periodicity of `Connectable` in the first argument modulo `τ`. -/
theorem connectable_add_int_mul_left (τ α β : ℝ) (m : ℤ) :
    Connectable τ (α + m * τ) β ↔ Connectable τ α β := by
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨k - m, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, h1, h2⟩
    refine ⟨k + m, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Geodesic connectability at a vertex is symmetric: `β ∈ [α + π, α - π + τ] (mod τ)`
iff `α ∈ [β + π, β - π + τ] (mod τ)` (used in backward queries, Algorithms 9 and 10). -/
theorem connectable_symm (τ α β : ℝ) : Connectable τ α β ↔ Connectable τ β α := by
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨1 - k, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, h1, h2⟩
    refine ⟨1 - k, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Equivalence between `Connectable τ α β` and Definition 2.3(2): both side angles at the
vertex between directions `α` and `β` are at least `π` and sum to `τ`. -/
theorem connectable_iff_side_angles (τ α β : ℝ) :
    Connectable τ α β ↔
      ∃ a b : ℝ, Real.pi ≤ a ∧ Real.pi ≤ b ∧ a + b = τ ∧ ∃ k : ℤ, β + k * τ = α + a := by
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨(β + k * τ) - α, τ - ((β + k * τ) - α), ?_, ?_, ?_, k, ?_⟩ <;> linarith
  · rintro ⟨a, b, ha, hb, hab, k, hk⟩
    exact ⟨k, by linarith, by linarith⟩

/-- At a spherical vertex (`τ < 2π`), no pair of incoming and outgoing angles is connectable
(angular form of Lemma 2.4). -/
theorem not_connectable_of_lt_two_pi {τ : ℝ} (hτ : τ < 2 * Real.pi) (α β : ℝ) :
    ¬ Connectable τ α β := by
  rintro ⟨k, h1, h2⟩
  linarith

/-- At a Euclidean vertex (`τ = 2π`), `β` is connectable to `α` iff `β ≡ α + π (mod 2π)`. -/
theorem connectable_of_eq_two_pi {τ : ℝ} (hτ : τ = 2 * Real.pi) (α β : ℝ) :
    Connectable τ α β ↔ ∃ k : ℤ, β + k * τ = α + Real.pi := by
  constructor
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by linarith, by linarith⟩

/-! ### Canonical `τ`-Periodic Shift Representatives -/

/-- Unique representative of `β` modulo `τ` in `(α - τ, α]`. -/
noncomputable def shiftLe (τ α β : ℝ) : ℝ :=
  β + (⌊(α - β) / τ⌋ : ℤ) * τ

/-- Unique representative of `β` modulo `τ` in `[α, α + τ)`. -/
noncomputable def shiftGe (τ α β : ℝ) : ℝ :=
  β + (⌈(α - β) / τ⌉ : ℤ) * τ

/-- Unique representative of `β` modulo `τ` in `[α - τ, α)`. -/
noncomputable def shiftLt (τ α β : ℝ) : ℝ :=
  β + ((⌈(α - β) / τ⌉ - 1 : ℤ) : ℝ) * τ

/-- Unique representative of `β` modulo `τ` in `(α, α + τ]`. -/
noncomputable def shiftGt (τ α β : ℝ) : ℝ :=
  β + ((⌊(α - β) / τ⌋ + 1 : ℤ) : ℝ) * τ

private theorem shiftLe_bounds {τ : ℝ} (hτ : 0 < τ) (α β : ℝ) :
    α - τ < shiftLe τ α β ∧ shiftLe τ α β ≤ α := by
  unfold shiftLe
  have h1 : (⌊(α - β) / τ⌋ : ℝ) ≤ (α - β) / τ := Int.floor_le _
  have h2 : (α - β) / τ < (⌊(α - β) / τ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' : (⌊(α - β) / τ⌋ : ℝ) * τ ≤ α - β := (le_div_iff₀ hτ).mp h1
  have h2' : α - β < ((⌊(α - β) / τ⌋ : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp h2
  exact ⟨by linarith, by linarith⟩

private theorem shiftGe_bounds {τ : ℝ} (hτ : 0 < τ) (α β : ℝ) :
    α ≤ shiftGe τ α β ∧ shiftGe τ α β < α + τ := by
  unfold shiftGe
  have h1 : (α - β) / τ ≤ (⌈(α - β) / τ⌉ : ℝ) := Int.le_ceil _
  have h2 : (⌈(α - β) / τ⌉ : ℝ) - 1 < (α - β) / τ := by
    have := Int.ceil_lt_add_one ((α - β) / τ)
    linarith
  have h1' : α - β ≤ (⌈(α - β) / τ⌉ : ℝ) * τ := (div_le_iff₀ hτ).mp h1
  have h2' : ((⌈(α - β) / τ⌉ : ℝ) - 1) * τ < α - β := (lt_div_iff₀ hτ).mp h2
  exact ⟨by linarith, by linarith⟩

private theorem shiftLt_bounds {τ : ℝ} (hτ : 0 < τ) (α β : ℝ) :
    α - τ ≤ shiftLt τ α β ∧ shiftLt τ α β < α := by
  unfold shiftLt
  have h := shiftGe_bounds hτ α β
  unfold shiftGe at h
  push_cast
  exact ⟨by linarith, by linarith⟩

private theorem shiftGt_bounds {τ : ℝ} (hτ : 0 < τ) (α β : ℝ) :
    α < shiftGt τ α β ∧ shiftGt τ α β ≤ α + τ := by
  unfold shiftGt
  have h := shiftLe_bounds hτ α β
  unfold shiftLe at h
  push_cast
  exact ⟨by linarith, by linarith⟩

private theorem eq_shiftLe_of_bounds {τ : ℝ} (hτ : 0 < τ) {α β : ℝ} {k : ℤ}
    (h1 : α - τ < β + k * τ) (h2 : β + k * τ ≤ α) :
    β + k * τ = shiftLe τ α β := by
  unfold shiftLe
  have hb := shiftLe_bounds hτ α β
  unfold shiftLe at hb
  set m : ℤ := ⌊(α - β) / τ⌋
  have hlt1 : ((k - m : ℤ) : ℝ) * τ < 1 * τ := by push_cast; linarith
  have hlt2 : ((m - k : ℤ) : ℝ) * τ < 1 * τ := by push_cast; linarith
  have hk1 : (k - m : ℤ) < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlt1 hτ.le
  have hk2 : (m - k : ℤ) < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlt2 hτ.le
  have hkm : k = m := by omega
  rw [hkm]

private theorem eq_shiftGe_of_bounds {τ : ℝ} (hτ : 0 < τ) {α β : ℝ} {k : ℤ}
    (h1 : α ≤ β + k * τ) (h2 : β + k * τ < α + τ) :
    β + k * τ = shiftGe τ α β := by
  unfold shiftGe
  have hb := shiftGe_bounds hτ α β
  unfold shiftGe at hb
  set m : ℤ := ⌈(α - β) / τ⌉
  have hlt1 : ((k - m : ℤ) : ℝ) * τ < 1 * τ := by push_cast; linarith
  have hlt2 : ((m - k : ℤ) : ℝ) * τ < 1 * τ := by push_cast; linarith
  have hk1 : (k - m : ℤ) < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlt1 hτ.le
  have hk2 : (m - k : ℤ) < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlt2 hτ.le
  have hkm : k = m := by omega
  rw [hkm]

private theorem eq_shiftLt_of_bounds {τ : ℝ} (hτ : 0 < τ) {α β : ℝ} {k : ℤ}
    (h1 : α - τ ≤ β + k * τ) (h2 : β + k * τ < α) :
    β + k * τ = shiftLt τ α β := by
  have hge := eq_shiftGe_of_bounds hτ (k := k + 1) (α := α) (β := β)
    (by push_cast; linarith) (by push_cast; linarith)
  unfold shiftLt shiftGe at *
  push_cast at hge ⊢
  linarith

private theorem eq_shiftGt_of_bounds {τ : ℝ} (hτ : 0 < τ) {α β : ℝ} {k : ℤ}
    (h1 : α < β + k * τ) (h2 : β + k * τ ≤ α + τ) :
    β + k * τ = shiftGt τ α β := by
  have hle := eq_shiftLe_of_bounds hτ (k := k - 1) (α := α) (β := β)
    (by push_cast; linarith) (by push_cast; linarith)
  unfold shiftGt shiftLe at *
  push_cast at hle ⊢
  linarith

/-! ### Algorithm 7 Reduction: Literal Open-Interval vs. Repaired Half-Closed -/

/-- Previous incoming angle representatives in `(α - δ, α)` modulo `τ` (literal Algorithm 7,
line 9). -/
noncomputable def naiveLeftCandidates (τ : ℝ) (prev : Finset ℝ) (α : ℝ) : Finset ℝ := by
  classical
  exact (prev.image (shiftLt τ α)).filter (fun b => α - (τ - 2 * Real.pi) < b)

/-- Previous incoming angle representatives in `(α, α + δ)` modulo `τ` (literal Algorithm 7,
line 14). -/
noncomputable def naiveRightCandidates (τ : ℝ) (prev : Finset ℝ) (α : ℝ) : Finset ℝ := by
  classical
  exact (prev.image (shiftGt τ α)).filter (fun b => b < α + (τ - 2 * Real.pi))

/-- Literal open-interval reduction `(μ, ν)` of Algorithm 7 (`main.tex:589–598`). -/
noncomputable def naiveReducedBounds (τ : ℝ) (prev : Finset ℝ) (α : ℝ) : ℝ × ℝ := by
  classical
  let L := naiveLeftCandidates τ prev α
  let R := naiveRightCandidates τ prev α
  let μ := if hL : L.Nonempty then L.max' hL - Real.pi + τ else α + Real.pi
  let ν := if hR : R.Nonempty then R.min' hR + Real.pi else α - Real.pi + τ
  exact (μ, ν)

/-- Counterexample (Formalization Note on Algorithm 7, `main.tex:589–598`): when a second
geodesic arrives at a hyperbolic vertex with an identical incoming angle `α ∈ prev` and no
other angle lies within distance `δ = τ - 2π`, the strict open-interval queries `(α - δ, α)`
and `(α, α + δ)` of Algorithm 7 miss `α` itself and re-emit the entire outgoing cone
`[α + π, α - π + τ]`, creating a complete overlap with the earlier pseudo-source range
(violating Remark 6.1). -/
theorem naiveReducedBounds_duplicate_overlap {τ : ℝ} (hτ : 2 * Real.pi < τ) (α : ℝ) :
    naiveReducedBounds τ {α} α = (α + Real.pi, α - Real.pi + τ) ∧
      (naiveReducedBounds τ {α} α).1 < (naiveReducedBounds τ {α} α).2 := by
  classical
  have hτpos : 0 < τ := by linarith [Real.pi_pos]
  have hlt : shiftLt τ α α = α - τ := by
    have h := eq_shiftLt_of_bounds hτpos (α := α) (β := α) (k := -1)
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at h
    linarith
  have hgt : shiftGt τ α α = α + τ := by
    have h := eq_shiftGt_of_bounds hτpos (α := α) (β := α) (k := 1)
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at h
    linarith
  have hL : naiveLeftCandidates τ {α} α = ∅ := by
    unfold naiveLeftCandidates
    simp only [Finset.image_singleton, hlt, Finset.filter_eq_empty_iff, Finset.mem_singleton]
    intro b hb
    subst hb
    linarith [Real.pi_pos]
  have hR : naiveRightCandidates τ {α} α = ∅ := by
    unfold naiveRightCandidates
    simp only [Finset.image_singleton, hgt, Finset.filter_eq_empty_iff, Finset.mem_singleton]
    intro b hb
    subst hb
    linarith [Real.pi_pos]
  have heq : naiveReducedBounds τ {α} α = (α + Real.pi, α - Real.pi + τ) := by
    unfold naiveReducedBounds
    simp [hL, hR]
  exact ⟨heq, by rw [heq]; dsimp only; linarith⟩

/-- Concrete witness of the duplicate-angle overlap counterexample at a hyperbolic vertex with
`τ = 8π/3` (matching the hyperbolic saddle vertex in `Witnesses.lean`). -/
theorem naiveReducedBounds_duplicate_overlap_concrete :
    naiveReducedBounds (8 * Real.pi / 3) {0} 0 = (Real.pi, 5 * Real.pi / 3) ∧
      (naiveReducedBounds (8 * Real.pi / 3) {0} 0).1 <
        (naiveReducedBounds (8 * Real.pi / 3) {0} 0).2 := by
  have hτ : 2 * Real.pi < 8 * Real.pi / 3 := by linarith [Real.pi_pos]
  have h := naiveReducedBounds_duplicate_overlap hτ 0
  have hval : (0 + Real.pi, 0 - Real.pi + 8 * Real.pi / 3) =
      (Real.pi, 5 * Real.pi / 3) := by
    ext <;> ring
  rw [hval] at h
  exact h

/-- Previous incoming angle representatives in `(α - δ, α]` modulo `τ` (repaired Algorithm 7). -/
noncomputable def leftCandidates (τ : ℝ) (prev : Finset ℝ) (α : ℝ) : Finset ℝ := by
  classical
  exact (prev.image (shiftLe τ α)).filter (fun b => α - (τ - 2 * Real.pi) < b)

/-- Previous incoming angle representatives in `[α, α + δ)` modulo `τ` (repaired Algorithm 7). -/
noncomputable def rightCandidates (τ : ℝ) (prev : Finset ℝ) (α : ℝ) : Finset ℝ := by
  classical
  exact (prev.image (shiftGe τ α)).filter (fun b => b < α + (τ - 2 * Real.pi))

/-- Repaired outgoing angle range bounds `(μ, ν)` for incoming angle `α` after previously
arrived angles `prev` at a hyperbolic vertex of total angle `τ`. When `μ ≥ ν`, the reduced
outgoing range is empty. -/
noncomputable def reducedBounds (τ : ℝ) (prev : Finset ℝ) (α : ℝ) : ℝ × ℝ := by
  classical
  let L := leftCandidates τ prev α
  let R := rightCandidates τ prev α
  let μ := if hL : L.Nonempty then L.max' hL - Real.pi + τ else α + Real.pi
  let ν := if hR : R.Nonempty then R.min' hR + Real.pi else α - Real.pi + τ
  exact (μ, ν)

/-- Whenever `α` has not previously arrived modulo `τ`, the repaired `reducedBounds` agrees
identically with the literal open-interval `naiveReducedBounds` of Algorithm 7. -/
theorem reducedBounds_eq_naiveReducedBounds_of_notMem {τ : ℝ} (hτ : 2 * Real.pi < τ)
    {prev : Finset ℝ} {α : ℝ} (hfresh : ∀ β ∈ prev, ∀ k : ℤ, β + k * τ ≠ α) :
    reducedBounds τ prev α = naiveReducedBounds τ prev α := by
  classical
  have hτpos : 0 < τ := by linarith [Real.pi_pos]
  have hL : leftCandidates τ prev α = naiveLeftCandidates τ prev α := by
    ext b
    simp only [leftCandidates, naiveLeftCandidates, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨β, hβ, rfl⟩, hgt⟩
      have hb := shiftLe_bounds hτpos α β
      have hne : shiftLe τ α β ≠ α := hfresh β hβ _
      have hlt : shiftLe τ α β < α := lt_of_le_of_ne hb.2 hne
      have heq : shiftLe τ α β = shiftLt τ α β := by
        unfold shiftLe at hb hlt ⊢
        exact eq_shiftLt_of_bounds hτpos hb.1.le hlt
      exact ⟨⟨β, hβ, heq.symm⟩, hgt⟩
    · rintro ⟨⟨β, hβ, rfl⟩, hgt⟩
      have hb := shiftLt_bounds hτpos α β
      have hlow : α - τ < shiftLt τ α β := by linarith [Real.pi_pos]
      have heq : shiftLt τ α β = shiftLe τ α β := by
        unfold shiftLt at hlow hb ⊢
        exact eq_shiftLe_of_bounds hτpos hlow hb.2.le
      exact ⟨⟨β, hβ, heq.symm⟩, hgt⟩
  have hR : rightCandidates τ prev α = naiveRightCandidates τ prev α := by
    ext b
    simp only [rightCandidates, naiveRightCandidates, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨β, hβ, rfl⟩, hlt⟩
      have hb := shiftGe_bounds hτpos α β
      have hne : shiftGe τ α β ≠ α := hfresh β hβ _
      have hgt : α < shiftGe τ α β := lt_of_le_of_ne hb.1 (Ne.symm hne)
      have heq : shiftGe τ α β = shiftGt τ α β := by
        unfold shiftGe at hb hgt ⊢
        exact eq_shiftGt_of_bounds hτpos hgt hb.2.le
      exact ⟨⟨β, hβ, heq.symm⟩, hlt⟩
    · rintro ⟨⟨β, hβ, rfl⟩, hlt⟩
      have hb := shiftGt_bounds hτpos α β
      have hhigh : shiftGt τ α β < α + τ := by linarith [Real.pi_pos]
      have heq : shiftGt τ α β = shiftGe τ α β := by
        unfold shiftGt at hhigh hb ⊢
        exact eq_shiftGe_of_bounds hτpos hb.1.le hhigh
      exact ⟨⟨β, hβ, heq.symm⟩, hlt⟩
  unfold reducedBounds naiveReducedBounds
  simp [hL, hR]

/-- If `α` is already present in `prev` modulo `τ`, `reducedBounds` yields an empty range
(`μ > ν`). -/
theorem reducedBounds_empty_of_mem_mod {τ : ℝ} (hτ : 2 * Real.pi < τ)
    {prev : Finset ℝ} {α : ℝ} {β : ℝ} (hβ : β ∈ prev) {k : ℤ} (hα : β + k * τ = α) :
    (reducedBounds τ prev α).2 < (reducedBounds τ prev α).1 := by
  classical
  have hτpos : 0 < τ := by linarith [Real.pi_pos]
  have hle : shiftLe τ α β = α := by
    have := eq_shiftLe_of_bounds hτpos (α := α) (β := β) (k := k)
      (by linarith) (by linarith)
    linarith
  have hge : shiftGe τ α β = α := by
    have := eq_shiftGe_of_bounds hτpos (α := α) (β := β) (k := k)
      (by linarith) (by linarith)
    linarith
  have hmemL : α ∈ leftCandidates τ prev α := by
    unfold leftCandidates
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨β, hβ, hle⟩, by linarith⟩
  have hmemR : α ∈ rightCandidates τ prev α := by
    unfold rightCandidates
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨β, hβ, hge⟩, by linarith⟩
  have hLne : (leftCandidates τ prev α).Nonempty := ⟨α, hmemL⟩
  have hRne : (rightCandidates τ prev α).Nonempty := ⟨α, hmemR⟩
  have hmax : α ≤ (leftCandidates τ prev α).max' hLne := Finset.le_max' _ _ hmemL
  have hmin : (rightCandidates τ prev α).min' hRne ≤ α := Finset.min'_le _ _ hmemR
  unfold reducedBounds
  simp only [hLne, hRne, ↓reduceDIte]
  linarith

/-- The left reduced bound satisfies `α + π ≤ μ`. -/
theorem left_le_reducedBounds_fst (τ : ℝ) (prev : Finset ℝ) (α : ℝ) :
    α + Real.pi ≤ (reducedBounds τ prev α).1 := by
  classical
  unfold reducedBounds
  dsimp only
  split_ifs with hL
  · have hmem := Finset.max'_mem (leftCandidates τ prev α) hL
    have hgt : α - (τ - 2 * Real.pi) < (leftCandidates τ prev α).max' hL := by
      simpa [leftCandidates] using (Finset.mem_filter.mp hmem).2
    linarith
  · exact le_rfl

/-- The right reduced bound satisfies `ν ≤ α - π + τ`. -/
theorem reducedBounds_snd_le_right (τ : ℝ) (prev : Finset ℝ) (α : ℝ) :
    (reducedBounds τ prev α).2 ≤ α - Real.pi + τ := by
  classical
  unfold reducedBounds
  dsimp only
  split_ifs with hR
  · have hmem := Finset.min'_mem (rightCandidates τ prev α) hR
    have hlt : (rightCandidates τ prev α).min' hR < α + (τ - 2 * Real.pi) := by
      simpa [rightCandidates] using (Finset.mem_filter.mp hmem).2
    linarith
  · exact le_rfl

/-- Every angle in the reduced range `[μ, ν]` is connectable to `α`. -/
theorem connectable_of_mem_reducedBounds {τ : ℝ}
    {prev : Finset ℝ} {α θ : ℝ}
    (hθ : InCircularArc τ (reducedBounds τ prev α).1 (reducedBounds τ prev α).2 θ) :
    Connectable τ α θ := by
  obtain ⟨k, h1, h2⟩ := hθ
  have hμ := left_le_reducedBounds_fst τ prev α
  have hν := reducedBounds_snd_le_right τ prev α
  exact ⟨k, by linarith, by linarith⟩

/-- **Fundamental Interior Characterization of Reduced Outgoing Ranges**:
for any `x` in the open full outgoing cone `(α + π, α - π + τ)`, `x` lies in the open reduced
interval `(μ, ν)` iff `x` is not connectable to any previously arrived angle `β ∈ prev`. -/
theorem mem_open_reducedBounds_iff {τ : ℝ}
    {prev : Finset ℝ} {α x : ℝ} (hx1 : α + Real.pi < x) (hx2 : x < α - Real.pi + τ) :
    ((reducedBounds τ prev α).1 < x ∧ x < (reducedBounds τ prev α).2) ↔
      ∀ β ∈ prev, ¬ Connectable τ β x := by
  classical
  have hτ : 2 * Real.pi < τ := by linarith
  have hτpos : 0 < τ := by linarith [Real.pi_pos]
  constructor
  · rintro ⟨hμx, hxν⟩ β hβ ⟨k, hk1, hk2⟩
    let b : ℝ := β + (-k : ℤ) * τ
    have hb1 : b + Real.pi ≤ x := by dsimp [b]; push_cast; linarith
    have hb2 : x ≤ b - Real.pi + τ := by dsimp [b]; push_cast; linarith
    by_cases hba : b ≤ α
    · have hbl : α - (τ - 2 * Real.pi) < b := by linarith
      have hbt : α - τ < b := by linarith [Real.pi_pos]
      have hbeq : b = shiftLe τ α β := eq_shiftLe_of_bounds hτpos hbt hba
      have hmem : b ∈ leftCandidates τ prev α := by
        unfold leftCandidates
        simp only [Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨β, hβ, hbeq.symm⟩, hbl⟩
      have hLne : (leftCandidates τ prev α).Nonempty := ⟨b, hmem⟩
      have hle_max : b ≤ (leftCandidates τ prev α).max' hLne := Finset.le_max' _ _ hmem
      have hμeq : (reducedBounds τ prev α).1 =
          (leftCandidates τ prev α).max' hLne - Real.pi + τ := by
        unfold reducedBounds; simp [hLne]
      linarith
    · push Not at hba
      have hbr : b < α + (τ - 2 * Real.pi) := by linarith
      have hbt : b < α + τ := by linarith [Real.pi_pos]
      have hbeq : b = shiftGe τ α β := eq_shiftGe_of_bounds hτpos hba.le hbt
      have hmem : b ∈ rightCandidates τ prev α := by
        unfold rightCandidates
        simp only [Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨β, hβ, hbeq.symm⟩, hbr⟩
      have hRne : (rightCandidates τ prev α).Nonempty := ⟨b, hmem⟩
      have hmin_le : (rightCandidates τ prev α).min' hRne ≤ b := Finset.min'_le _ _ hmem
      have hνeq : (reducedBounds τ prev α).2 =
          (rightCandidates τ prev α).min' hRne + Real.pi := by
        unfold reducedBounds; simp [hRne]
      linarith
  · intro huncov
    constructor
    · unfold reducedBounds
      dsimp only
      split_ifs with hL
      · have hmem := Finset.max'_mem (leftCandidates τ prev α) hL
        have hmem' : (leftCandidates τ prev α).max' hL ∈ prev.image (shiftLe τ α) :=
          (Finset.mem_filter.mp hmem).1
        obtain ⟨β, hβ, hshift⟩ := Finset.mem_image.mp hmem'
        have hble : shiftLe τ α β ≤ α := (shiftLe_bounds hτpos α β).2
        by_contra hle
        push Not at hle
        rw [← hshift] at hle
        apply huncov β hβ
        refine ⟨-⌊(α - β) / τ⌋, ?_, ?_⟩
        · unfold shiftLe at hble; push_cast; linarith
        · unfold shiftLe at hle; push_cast; linarith
      · exact hx1
    · unfold reducedBounds
      dsimp only
      split_ifs with hR
      · have hmem := Finset.min'_mem (rightCandidates τ prev α) hR
        have hmem' : (rightCandidates τ prev α).min' hR ∈ prev.image (shiftGe τ α) :=
          (Finset.mem_filter.mp hmem).1
        obtain ⟨β, hβ, hshift⟩ := Finset.mem_image.mp hmem'
        have hbge : α ≤ shiftGe τ α β := (shiftGe_bounds hτpos α β).1
        by_contra hle
        push Not at hle
        rw [← hshift] at hle
        apply huncov β hβ
        refine ⟨-⌈(α - β) / τ⌉, ?_, ?_⟩
        · unfold shiftGe at hle; push_cast; linarith
        · unfold shiftGe at hbge; push_cast; linarith
      · exact hx2

/-- **Closed Coverage Lemma**: if an outgoing angle `θ` is connectable to `α` and not yet
connectable to any `β ∈ prev`, then the reduced range of `α` is nonempty (`μ < ν`) and
contains `θ` modulo `τ`. -/
theorem mem_reducedBounds_of_uncovered {τ : ℝ} (hτ : 2 * Real.pi < τ)
    {prev : Finset ℝ} {α θ : ℝ} (hconn : Connectable τ α θ)
    (huncov : ∀ β ∈ prev, ¬ Connectable τ β θ) :
    (reducedBounds τ prev α).1 < (reducedBounds τ prev α).2 ∧
      InCircularArc τ (reducedBounds τ prev α).1 (reducedBounds τ prev α).2 θ := by
  classical
  have hτpos : 0 < τ := by linarith [Real.pi_pos]
  obtain ⟨k, hk1, hk2⟩ := hconn
  set x := θ + k * τ
  have huncov_x : ∀ β ∈ prev, ¬ Connectable τ β x := by
    intro β hβ hc
    exact huncov β hβ ((connectable_add_int_mul_right τ β θ k).mp hc)
  have hμx_aux :
      ((leftCandidates τ prev α).Nonempty → (reducedBounds τ prev α).1 < x) ∧
        (reducedBounds τ prev α).1 ≤ x := by
    unfold reducedBounds
    dsimp only
    split_ifs with hL
    · have hlt : (leftCandidates τ prev α).max' hL - Real.pi + τ < x := by
        have hmem := Finset.max'_mem (leftCandidates τ prev α) hL
        have hmem' : (leftCandidates τ prev α).max' hL ∈ prev.image (shiftLe τ α) :=
          (Finset.mem_filter.mp hmem).1
        obtain ⟨β, hβ, hshift⟩ := Finset.mem_image.mp hmem'
        have hble : shiftLe τ α β ≤ α := (shiftLe_bounds hτpos α β).2
        by_contra hle
        push Not at hle
        rw [← hshift] at hle
        apply huncov_x β hβ
        refine ⟨-⌊(α - β) / τ⌋, ?_, ?_⟩
        · unfold shiftLe at hble; push_cast; linarith
        · unfold shiftLe at hle; push_cast; linarith
      exact ⟨fun _ => hlt, hlt.le⟩
    · exact ⟨fun h => absurd h hL, hk1⟩
  have hxν_aux :
      ((rightCandidates τ prev α).Nonempty → x < (reducedBounds τ prev α).2) ∧
        x ≤ (reducedBounds τ prev α).2 := by
    unfold reducedBounds
    dsimp only
    split_ifs with hR
    · have hlt : x < (rightCandidates τ prev α).min' hR + Real.pi := by
        have hmem := Finset.min'_mem (rightCandidates τ prev α) hR
        have hmem' : (rightCandidates τ prev α).min' hR ∈ prev.image (shiftGe τ α) :=
          (Finset.mem_filter.mp hmem).1
        obtain ⟨β, hβ, hshift⟩ := Finset.mem_image.mp hmem'
        have hbge : α ≤ shiftGe τ α β := (shiftGe_bounds hτpos α β).1
        by_contra hle
        push Not at hle
        rw [← hshift] at hle
        apply huncov_x β hβ
        refine ⟨-⌈(α - β) / τ⌉, ?_, ?_⟩
        · unfold shiftGe at hle; push_cast; linarith
        · unfold shiftGe at hbge; push_cast; linarith
      exact ⟨fun _ => hlt, hlt.le⟩
    · exact ⟨fun h => absurd h hR, hk2⟩
  have hlt : (reducedBounds τ prev α).1 < (reducedBounds τ prev α).2 := by
    by_cases hL : (leftCandidates τ prev α).Nonempty
    · exact lt_of_lt_of_le (hμx_aux.1 hL) hxν_aux.2
    · by_cases hR : (rightCandidates τ prev α).Nonempty
      · exact lt_of_le_of_lt hμx_aux.2 (hxν_aux.1 hR)
      · unfold reducedBounds
        simp only [hL, hR, ↓reduceDIte]
        linarith
  exact ⟨hlt, k, hμx_aux.2, hxν_aux.2⟩

/-! ### Sequential Reduced Outgoing Ranges (Pairwise Disjointness, Coverage, Min Depth) -/

/-- The reduced outgoing bounds `(μ_i, ν_i)` computed at step `i` of a sequence `αs` of
incoming angles arriving at a hyperbolic vertex of total angle `τ`. -/
noncomputable def sequentialReducedBounds (τ : ℝ) (αs : List ℝ) (i : Fin αs.length) : ℝ × ℝ := by
  classical
  exact reducedBounds τ (αs.take i.val).toFinset (αs.get i)

/-- **Pairwise Disjointness of Reduced Outgoing Ranges (Remark 6.1)**:
for any arrival sequence `αs` of incoming angles at a hyperbolic vertex (`τ > 2π`), the
open reduced outgoing ranges `(μ_i, ν_i) (mod τ)` generated at distinct arrival steps are
pairwise disjoint. -/
theorem reducedRanges_pairwise_disjoint (τ : ℝ) (αs : List ℝ)
    {i j : Fin αs.length} (hij : i < j) :
    ¬ ∃ θ : ℝ,
      InOpenCircularArc τ
        (sequentialReducedBounds τ αs i).1 (sequentialReducedBounds τ αs i).2 θ ∧
      InOpenCircularArc τ
        (sequentialReducedBounds τ αs j).1 (sequentialReducedBounds τ αs j).2 θ := by
  classical
  rintro ⟨θ, ⟨k₁, hi1, hi2⟩, ⟨k₂, hj1, hj2⟩⟩
  have hμi := left_le_reducedBounds_fst τ (αs.take i.val).toFinset (αs.get i)
  have hνi := reducedBounds_snd_le_right τ (αs.take i.val).toFinset (αs.get i)
  have hconn_i : Connectable τ (αs.get i) θ := by
    unfold sequentialReducedBounds at hi1 hi2
    exact ⟨k₁, by linarith, by linarith⟩
  have hμj := left_le_reducedBounds_fst τ (αs.take j.val).toFinset (αs.get j)
  have hνj := reducedBounds_snd_le_right τ (αs.take j.val).toFinset (αs.get j)
  unfold sequentialReducedBounds at hj1 hj2
  have hx1 : αs.get j + Real.pi < θ + k₂ * τ := by linarith
  have hx2 : θ + k₂ * τ < αs.get j - Real.pi + τ := by linarith
  have huncov := (mem_open_reducedBounds_iff hx1 hx2).mp ⟨hj1, hj2⟩
  have hmem : αs.get i ∈ (αs.take j.val).toFinset := by
    rw [List.mem_toFinset]
    have hlt : i.val < (αs.take j.val).length := by
      rw [List.length_take]
      exact lt_min hij i.isLt
    have hget : (αs.take j.val)[i.val]'hlt = αs.get i := by
      simp [List.getElem_take]
    rw [← hget]
    exact List.getElem_mem hlt
  exact huncov (αs.get i) hmem ((connectable_add_int_mul_right τ (αs.get i) θ k₂).mpr hconn_i)

/-- **Exact Coverage of Reduced Outgoing Ranges (Section 6.1–6.2)**:
an outgoing angle `θ` is covered by at least one nonempty reduced range `[μ_i, ν_i]` along
the sequence `αs` iff `θ` is connectable to at least one incoming angle in `αs`. -/
theorem reducedRanges_cover_union {τ : ℝ} (hτ : 2 * Real.pi < τ) (αs : List ℝ) (θ : ℝ) :
    (∃ i : Fin αs.length,
      (sequentialReducedBounds τ αs i).1 < (sequentialReducedBounds τ αs i).2 ∧
      InCircularArc τ
        (sequentialReducedBounds τ αs i).1 (sequentialReducedBounds τ αs i).2 θ) ↔
      ∃ i : Fin αs.length, Connectable τ (αs.get i) θ := by
  classical
  constructor
  · rintro ⟨i, _, hθ⟩
    exact ⟨i, connectable_of_mem_reducedBounds hθ⟩
  · intro hex
    have hexNat : ∃ n : ℕ, ∃ hn : n < αs.length, Connectable τ (αs.get ⟨n, hn⟩) θ := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i.val, i.isLt, hi⟩
    let n₀ := Nat.find hexNat
    have hn₀_spec : ∃ hn : n₀ < αs.length, Connectable τ (αs.get ⟨n₀, hn⟩) θ :=
      Nat.find_spec hexNat
    obtain ⟨hn₀, hconn₀⟩ := hn₀_spec
    have huncov : ∀ β ∈ (αs.take n₀).toFinset, ¬ Connectable τ β θ := by
      intro β hβ hc
      rw [List.mem_toFinset] at hβ
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hβ
      have hm_lt_n₀ : m < n₀ := by
        rw [List.length_take] at hm
        exact lt_of_lt_of_le hm (Nat.min_le_left _ _)
      have hm_lt_len : m < αs.length := lt_trans hm_lt_n₀ hn₀
      have hnot := Nat.find_min hexNat hm_lt_n₀
      apply hnot
      refine ⟨hm_lt_len, ?_⟩
      simpa [List.getElem_take] using hc
    have hres := mem_reducedBounds_of_uncovered hτ hconn₀ huncov
    exact ⟨⟨n₀, hn₀⟩, hres.1, hres.2⟩

/-- **Minimum-Depth Invariant of the Reduced GIT (Sections 6.3–6.4, `main.tex:618, 734`)**:
when incoming events `(α_i, d_i)` arrive in non-decreasing order of depth (`d_0 ≤ d_1 ≤ …`),
for every outgoing angle `θ` connectable to some incoming event:
1. the first covering arrival `i₀` emits a nonempty reduced range containing `θ`, and its
   depth `d_{i₀}` is the minimum depth among all arrivals connectable to `θ`;
2. for every step `i` whose open reduced range `(μ_i, ν_i)` contains `θ`, its depth `d_i`
   equals the minimum depth among all arrivals connectable to `θ`. -/
theorem reducedRanges_min_depth {τ : ℝ} (hτ : 2 * Real.pi < τ)
    (events : List (ℝ × ℝ))
    (hmono : ∀ i j : Fin events.length, i ≤ j → (events.get i).2 ≤ (events.get j).2)
    (θ : ℝ) :
    let αs := events.map Prod.fst
    (∀ i : Fin events.length, Connectable τ (events.get i).1 θ →
      ∃ i₀ : Fin events.length,
        (sequentialReducedBounds τ αs ⟨i₀.val, by simp [αs]⟩).1 <
          (sequentialReducedBounds τ αs ⟨i₀.val, by simp [αs]⟩).2 ∧
        InCircularArc τ
          (sequentialReducedBounds τ αs ⟨i₀.val, by simp [αs]⟩).1
          (sequentialReducedBounds τ αs ⟨i₀.val, by simp [αs]⟩).2 θ ∧
        (∀ j : Fin events.length, Connectable τ (events.get j).1 θ →
          (events.get i₀).2 ≤ (events.get j).2)) ∧
    (∀ i : Fin events.length,
      InOpenCircularArc τ
        (sequentialReducedBounds τ αs ⟨i.val, by simp [αs]⟩).1
        (sequentialReducedBounds τ αs ⟨i.val, by simp [αs]⟩).2 θ →
      ∀ j : Fin events.length, Connectable τ (events.get j).1 θ →
        (events.get i).2 ≤ (events.get j).2) := by
  classical
  intro αs
  constructor
  · intro i hi
    have hexNat : ∃ n : ℕ, ∃ hn : n < events.length, Connectable τ (events.get ⟨n, hn⟩).1 θ :=
      ⟨i.val, i.isLt, hi⟩
    let n₀ := Nat.find hexNat
    obtain ⟨hn₀, hconn₀⟩ := Nat.find_spec hexNat
    have huncov : ∀ β ∈ (αs.take n₀).toFinset, ¬ Connectable τ β θ := by
      intro β hβ hc
      rw [List.mem_toFinset] at hβ
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hβ
      have hm_lt_n₀ : m < n₀ := by
        rw [List.length_take] at hm
        exact lt_of_lt_of_le hm (Nat.min_le_left _ _)
      have hm_lt_len : m < events.length := lt_trans hm_lt_n₀ hn₀
      apply Nat.find_min hexNat hm_lt_n₀
      refine ⟨hm_lt_len, ?_⟩
      simpa [αs, List.getElem_take] using hc
    have hconn₀' : Connectable τ (αs.get ⟨n₀, by rw [List.length_map]; exact hn₀⟩) θ := by
      simpa [αs] using hconn₀
    have hres := mem_reducedBounds_of_uncovered hτ hconn₀' huncov
    refine ⟨⟨n₀, hn₀⟩, hres.1, hres.2, fun j hj => ?_⟩
    have hle : n₀ ≤ j.val := Nat.find_min' hexNat ⟨j.isLt, hj⟩
    exact hmono ⟨n₀, hn₀⟩ j hle
  · intro i hopen j hj
    by_cases hij : i ≤ j
    · exact hmono i j hij
    · push Not at hij
      exfalso
      obtain ⟨k, h1, h2⟩ := hopen
      have hμi := left_le_reducedBounds_fst τ (αs.take i.val).toFinset
        (αs.get ⟨i.val, by simp [αs]⟩)
      have hνi := reducedBounds_snd_le_right τ (αs.take i.val).toFinset
        (αs.get ⟨i.val, by simp [αs]⟩)
      unfold sequentialReducedBounds at h1 h2
      have hx1 : αs.get ⟨i.val, by simp [αs]⟩ + Real.pi < θ + k * τ := by linarith
      have hx2 : θ + k * τ < αs.get ⟨i.val, by simp [αs]⟩ - Real.pi + τ := by linarith
      have huncov := (mem_open_reducedBounds_iff hx1 hx2).mp ⟨h1, h2⟩
      have hmem : (events.get j).1 ∈ (αs.take i.val).toFinset := by
        rw [List.mem_toFinset]
        have hlt : j.val < (αs.take i.val).length := by
          rw [List.length_take]
          exact lt_min hij (by simp [αs])
        have hget : (αs.take i.val)[j.val]'hlt = (events.get j).1 := by
          simp [αs, List.getElem_take]
        rw [← hget]
        exact List.getElem_mem hlt
      exact huncov (events.get j).1 hmem ((connectable_add_int_mul_right τ _ θ k).mpr hj)

/-! ### Worked Five-Angle Example from Section 6.1 (`main.tex:551–559`) -/

/-- Verification of the five-angle example of Section 6.1 (`main.tex:551–559`, Figure 13):
for `α₁ < α₂ < α₅ < α₄ < α₃ < α₁ + τ` at a hyperbolic vertex of total angle `τ > 2π`
(excess `δ = τ - 2π`) whose pairwise separations place `α₁ ∈ (α₂ - δ, α₂)`,
`α₃` separated by at least `δ` from `{α₁, α₂}`, `α₂ ∈ (α₄ - δ, α₄)` and `α₃ ∈ (α₄, α₄ + δ)`,
and `α₂ ∈ (α₅ - δ, α₅)`, `α₄ ∈ (α₅, α₅ + δ)` with `α₄ - α₂ ≤ δ`, the five reduced outgoing
ranges are exactly:
1. `ι₁ = [α₁ + π, α₁ - π + τ]`,
2. `ι₂ = [α₁ - π + τ, α₂ - π + τ]`,
3. `ι₃ = [α₃ + π, α₃ - π + τ]`,
4. `ι₄ = [α₂ - π + τ, α₃ + π]`,
5. `ι₅` is empty (`μ₅ ≥ ν₅`, because `α₂ - π + τ ≥ α₄ + π`). -/
theorem section6_five_angle_example {τ α₁ α₂ α₃ α₄ α₅ : ℝ}
    (hτ : 2 * Real.pi < τ)
    (hord : α₁ < α₂ ∧ α₂ < α₅ ∧ α₅ < α₄ ∧ α₄ < α₃ ∧ α₃ < α₁ + τ)
    (h12 : α₂ - α₁ < τ - 2 * Real.pi)
    (h23 : τ - 2 * Real.pi ≤ α₃ - α₂)
    (h31 : τ - 2 * Real.pi ≤ (α₁ + τ) - α₃)
    (h24 : α₄ - α₂ < τ - 2 * Real.pi)
    (h43 : α₃ - α₄ < τ - 2 * Real.pi) :
    reducedBounds τ ∅ α₁ = (α₁ + Real.pi, α₁ - Real.pi + τ) ∧
    reducedBounds τ {α₁} α₂ = (α₁ - Real.pi + τ, α₂ - Real.pi + τ) ∧
    reducedBounds τ {α₁, α₂} α₃ = (α₃ + Real.pi, α₃ - Real.pi + τ) ∧
    reducedBounds τ {α₁, α₂, α₃} α₄ = (α₂ - Real.pi + τ, α₃ + Real.pi) ∧
    (reducedBounds τ {α₁, α₂, α₃, α₄} α₅).2 ≤ (reducedBounds τ {α₁, α₂, α₃, α₄} α₅).1 := by
  classical
  have hτpos : 0 < τ := by linarith [Real.pi_pos]
  obtain ⟨h12_lt, h25_lt, h54_lt, h43_lt, h31_lt⟩ := hord
  -- Helpers to evaluate shiftLe / shiftGe cleanly for ordered angles in `[α₁, α₁ + τ)`
  have shLe_self : ∀ {a b : ℝ}, b ≤ a → a - τ < b → shiftLe τ a b = b := fun {a b} h1 h2 => by
    have := eq_shiftLe_of_bounds hτpos (α := a) (β := b) (k := 0) (by simp [h2]) (by simp [h1])
    simpa using this.symm
  have shGe_self : ∀ {a b : ℝ}, a ≤ b → b < a + τ → shiftGe τ a b = b := fun {a b} h1 h2 => by
    have := eq_shiftGe_of_bounds hτpos (α := a) (β := b) (k := 0) (by simp [h1]) (by simp [h2])
    simpa using this.symm
  have shGe_wrap : ∀ {a b : ℝ}, b < a → a ≤ b + τ → shiftGe τ a b = b + τ := fun {a b} h1 h2 => by
    have := eq_shiftGe_of_bounds hτpos (α := a) (β := b) (k := 1)
      (by push_cast; linarith) (by push_cast; linarith)
    simpa using this.symm
  have shLe_wrap : ∀ {a b : ℝ}, a < b → b - τ ≤ a → a - τ < b - τ → shiftLe τ a b = b - τ :=
    fun {a b} _ h2 h3 => by
      have := eq_shiftLe_of_bounds hτpos (α := a) (β := b) (k := -1)
        (by push_cast; linarith) (by push_cast; linarith)
      push_cast at this
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Step 1: prev = ∅
    unfold reducedBounds leftCandidates rightCandidates
    simp
  · -- Step 2: prev = {α₁}, α = α₂
    have hL : leftCandidates τ {α₁} α₂ = {α₁} := by
      unfold leftCandidates
      rw [Finset.image_singleton, shLe_self h12_lt.le (by linarith)]
      have hcond : α₂ - (τ - 2 * Real.pi) < α₁ := by linarith
      simp [Finset.filter_singleton, hcond]
    have hR : rightCandidates τ {α₁} α₂ = ∅ := by
      unfold rightCandidates
      rw [Finset.image_singleton, shGe_wrap h12_lt (by linarith)]
      have hcond : ¬ α₁ + τ < α₂ + (τ - 2 * Real.pi) := by linarith [Real.pi_pos]
      simp [Finset.filter_singleton, hcond]
    unfold reducedBounds
    simp [hL, hR]
  · -- Step 3: prev = {α₁, α₂}, α = α₃
    have hL : leftCandidates τ {α₁, α₂} α₃ = ∅ := by
      unfold leftCandidates
      rw [Finset.image_insert, Finset.image_singleton,
        shLe_self (by linarith) (by linarith), shLe_self (by linarith) (by linarith)]
      simp only [Finset.filter_eq_empty_iff, Finset.mem_insert, Finset.mem_singleton]
      rintro b (rfl | rfl) <;> linarith
    have hR : rightCandidates τ {α₁, α₂} α₃ = ∅ := by
      unfold rightCandidates
      rw [Finset.image_insert, Finset.image_singleton,
        shGe_wrap (by linarith) (by linarith), shGe_wrap (by linarith) (by linarith)]
      simp only [Finset.filter_eq_empty_iff, Finset.mem_insert, Finset.mem_singleton]
      rintro b (rfl | rfl) <;> linarith
    unfold reducedBounds
    simp [hL, hR]
  · -- Step 4: prev = {α₁, α₂, α₃}, α = α₄
    have h2L : α₂ ∈ leftCandidates τ {α₁, α₂, α₃} α₄ := by
      unfold leftCandidates
      simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨α₂, by simp, shLe_self (by linarith) (by linarith)⟩, by linarith⟩
    have hLne : (leftCandidates τ {α₁, α₂, α₃} α₄).Nonempty := ⟨α₂, h2L⟩
    have hLmax : (leftCandidates τ {α₁, α₂, α₃} α₄).max' hLne = α₂ := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ ?_
        intro b hb
        unfold leftCandidates at hb
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton] at hb
        rcases hb with ⟨⟨β, rfl | rfl | rfl, rfl⟩, hgt⟩
        · rw [shLe_self (by linarith) (by linarith)]; linarith
        · rw [shLe_self (by linarith) (by linarith)]
        · rw [shLe_wrap (by linarith) (by linarith) (by linarith)] at hgt
          linarith [Real.pi_pos]
      · exact Finset.le_max' _ _ h2L
    have h3R : α₃ ∈ rightCandidates τ {α₁, α₂, α₃} α₄ := by
      unfold rightCandidates
      simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨α₃, by simp, shGe_self (by linarith) (by linarith)⟩, by linarith⟩
    have hRne : (rightCandidates τ {α₁, α₂, α₃} α₄).Nonempty := ⟨α₃, h3R⟩
    have hRmin : (rightCandidates τ {α₁, α₂, α₃} α₄).min' hRne = α₃ := by
      apply le_antisymm
      · exact Finset.min'_le _ _ h3R
      · refine Finset.le_min' _ _ _ ?_
        intro b hb
        unfold rightCandidates at hb
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton] at hb
        rcases hb with ⟨⟨β, rfl | rfl | rfl, rfl⟩, hlt⟩
        · rw [shGe_wrap (by linarith) (by linarith)] at hlt
          linarith [Real.pi_pos]
        · rw [shGe_wrap (by linarith) (by linarith)] at hlt
          linarith [Real.pi_pos]
        · rw [shGe_self (by linarith) (by linarith)]
    unfold reducedBounds
    simp [hLne, hRne, hLmax, hRmin]
  · -- Step 5: prev = {α₁, α₂, α₃, α₄}, α = α₅ — range is empty because α₂ and α₄ pinch it
    have h2L : α₂ ∈ leftCandidates τ {α₁, α₂, α₃, α₄} α₅ := by
      unfold leftCandidates
      simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨α₂, by simp, shLe_self (by linarith) (by linarith)⟩, by linarith⟩
    have h4R : α₄ ∈ rightCandidates τ {α₁, α₂, α₃, α₄} α₅ := by
      unfold rightCandidates
      simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨α₄, by simp, shGe_self (by linarith) (by linarith)⟩, by linarith⟩
    have hLne : (leftCandidates τ {α₁, α₂, α₃, α₄} α₅).Nonempty := ⟨α₂, h2L⟩
    have hRne : (rightCandidates τ {α₁, α₂, α₃, α₄} α₅).Nonempty := ⟨α₄, h4R⟩
    have hmax : α₂ ≤ (leftCandidates τ {α₁, α₂, α₃, α₄} α₅).max' hLne := Finset.le_max' _ _ h2L
    have hmin : (rightCandidates τ {α₁, α₂, α₃, α₄} α₅).min' hRne ≤ α₄ := Finset.min'_le _ _ h4R
    unfold reducedBounds
    simp only [hLne, hRne, ↓reduceDIte]
    linarith

end Papers.arxiv_2306_02559
