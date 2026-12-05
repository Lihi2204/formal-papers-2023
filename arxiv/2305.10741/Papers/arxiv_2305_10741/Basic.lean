module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Gopal Benerjee, Adrish Banerjee,
   "Bounds on Size of Homopolymer Free Codes", arXiv:2305.10741 (v1),
   https://arxiv.org/abs/2305.10741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10741/README.md.
-/

public import PaperLib.Combinatorics.Words.Smirnov
public import PaperLib.InformationTheory.Coding.PrescribedDistance
public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Homopolymer Free Sequences, Spheres, Codes, and Characteristic Sequences

This module introduces the foundational definitions, APIs, and preliminary results for
homopolymer free (HF) sequences and codes from `arXiv:2305.10741v1` (Section 2):
1. **Homopolymer free sequences (`IsHFSeq`, `hfWords`)**: finite sequences over an alphabet `α`
   with distinct consecutive symbols, bridged via `List.ofFn` to `List.IsChain (· ≠ ·)` from
   `PaperLib.Combinatorics.Words.Smirnov`.
2. **HF codes (`IsHFCode`, `IsMaximalHFCode`)**: codes whose codewords are HF sequences with
   pairwise Hamming distance at least `d`, bridged to `TauCeti.IsPrescribedDistCode` and
   `Set.hammingMinDist`.
3. **HF spheres, balls, and ending-symbol counts (`hfSphere`, `hfBall`, `hfSphereEndCard`,
   `hfBallCard`)**: defined via `TauCeti.hammingSphere` and `TauCeti.hammingBall`, together with
   Proposition `pro 1` (`card_hfSphere_eq_sum_hfSphereEndCard`) and Section 2 examples.
4. **Ball-size extrema and extremal code cardinalities (`avgHFBallSize`, `minHFBallSize`,
   `maxHFBallSize`, `maxHFCodeCard`, `maxHFCodeCardWithMinBall`, `maxHFCodeCardWithMaxBall`,
   `maxHFCodeCardWithAvg`, `maxHFCodeCardContaining`)**.

## Main declarations
* `IsHFSeq`, `isHFSeq_iff_isChain_ofFn`, `hfWords`.
* `IsHFCode`, `IsMaximalHFCode`, `isHFCode_iff_isPrescribedDistCode`.
* `hfSphere`, `hfBall`, `hfSphereEndCard`, `hfBallCard`, `card_hfSphere_eq_sum_hfSphereEndCard`.
* `avgHFBallSize`, `minHFBallSize`, `maxHFBallSize`, `maxHFCodeCard`, `maxHFCodeCardWithMinBall`,
  `maxHFCodeCardWithMaxBall`, `maxHFCodeCardWithAvg`, `maxHFCodeCardContaining`.

## Source correspondence
* `Arxiv.tex` (`arXiv:2305.10741v1`):
  * Def. `\label{HF code def.}` (lines 124–128) & Ex. (129–132):
    `IsHFSeq`, `IsHFCode`, `example_hfCode_three_four`.
  * Defs. $\mathcal{C}_{q,n}$, $H_r(\mathbf{a})$, $S_{\mathbf{a}}(r;b)$ (134–150):
    `hfWords`, `hfSphere`, `hfSphereEndCard`, `example_hfSphere_five_three`,
    `example_hfSphereEndCard_four_two`.
  * Prop. `\label{pro 1}` (lines 152–159): `card_hfSphere_eq_sum_hfSphereEndCard`.
  * Extremal quantities (lines 161–190): `avgHFBallSize`, `maxHFCodeCard`, `maxHFCodeCardWithAvg`,
    `hfBallCard`, `maxHFCodeCardWithMinBall`, `maxHFCodeCardWithMaxBall`, `maxHFCodeCardContaining`,
    `maxHFBallSize`, `minHFBallSize`.

## Formalization Notes
None in the items formalized here; the discrepancy between `maxHFCodeCardContaining` and the
intended `maxHFCodeCardWithMinBall` family is proved in `Bounds.lean` and recorded in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_10741

open Finset Function Set

/-! ### Homopolymer free sequences -/

section Sequences

/-- A finite sequence `z : Fin n → α` is homopolymer free (HF) if consecutive entries are
distinct: `z_i ≠ z_{i+1}` for all valid `i`. -/
def IsHFSeq {n : ℕ} {α : Type*} (z : Fin n → α) : Prop :=
  ∀ i : Fin n, ∀ h : i.1 + 1 < n, z i ≠ z ⟨i.1 + 1, h⟩

/-- Definitional expansion of `IsHFSeq`. -/
theorem isHFSeq_def {n : ℕ} {α : Type*} (z : Fin n → α) :
    IsHFSeq z = (∀ i : Fin n, ∀ h : i.1 + 1 < n, z i ≠ z ⟨i.1 + 1, h⟩) := by rfl

/-- Equivalence characterization of `IsHFSeq`. -/
theorem isHFSeq_iff {n : ℕ} {α : Type*} {z : Fin n → α} :
    IsHFSeq z ↔ ∀ i : Fin n, ∀ h : i.1 + 1 < n, z i ≠ z ⟨i.1 + 1, h⟩ := by rfl

/-- Decidability of `IsHFSeq` when `α` has decidable equality. -/
instance instDecidablePredIsHFSeq {n : ℕ} {α : Type*} [DecidableEq α] :
    DecidablePred (@IsHFSeq n α) :=
  fun z ↦ decidable_of_iff (∀ i : Fin n, ∀ h : i.1 + 1 < n, z i ≠ z ⟨i.1 + 1, h⟩)
    isHFSeq_iff.symm

/-- Adjacent inequality extracted from `IsHFSeq`. -/
theorem IsHFSeq.ne_succ {n : ℕ} {α : Type*} {z : Fin n → α} (hz : IsHFSeq z)
    {i : ℕ} (hi : i + 1 < n) :
    z ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ z ⟨i + 1, hi⟩ :=
  (isHFSeq_iff.mp hz) ⟨i, Nat.lt_of_succ_lt hi⟩ hi

/-- Every empty sequence is homopolymer free. -/
@[simp]
theorem isHFSeq_zero {α : Type*} (z : Fin 0 → α) : IsHFSeq z := by
  rw [isHFSeq_iff]
  intro i
  exact Fin.elim0 i

/-- Every length-1 sequence is homopolymer free. -/
@[simp]
theorem isHFSeq_one {α : Type*} (z : Fin 1 → α) : IsHFSeq z := by
  rw [isHFSeq_iff]
  intro i h
  omega

/-- A sequence `z : Fin n → α` is homopolymer free if and only if `List.ofFn z` is a Smirnov
word (an `IsChain (· ≠ ·)` list). -/
theorem isHFSeq_iff_isChain_ofFn {n : ℕ} {α : Type*} (z : Fin n → α) :
    IsHFSeq z ↔ (List.ofFn z).IsChain (· ≠ ·) := by
  rw [isHFSeq_iff, List.isChain_iff_getElem]
  constructor
  · intro hz i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    exact hz ⟨i, Nat.lt_of_succ_lt hi⟩ hi
  · intro hchain i hi
    have hi' : i.1 + 1 < (List.ofFn z).length := by simpa [List.length_ofFn] using hi
    simpa [List.getElem_ofFn] using hchain i.1 hi'

/-- Dropping the final coordinate of a nonempty HF sequence preserves `IsHFSeq`. -/
theorem IsHFSeq.init {n : ℕ} {α : Type*} {z : Fin (n + 1) → α} (hz : IsHFSeq z) :
    IsHFSeq (Fin.init z) := by
  rw [isHFSeq_iff]
  intro i hi
  have hi' : i.1 + 1 < n + 1 := Nat.lt_succ_of_lt hi
  have h1 : Fin.init z i = z ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := rfl
  have h2 : Fin.init z ⟨i.1 + 1, hi⟩ = z ⟨i.1 + 1, hi'⟩ := rfl
  rw [h1, h2]
  exact hz.ne_succ hi'

/-- Appending a symbol `b` to `z : Fin (n + 1) → α` preserves `IsHFSeq` iff `z` is HF and
`z (Fin.last n) ≠ b`. -/
@[simp]
theorem isHFSeq_snoc_iff {n : ℕ} {α : Type*} (z : Fin (n + 1) → α) (b : α) :
    IsHFSeq (Fin.snoc z b) ↔ IsHFSeq z ∧ z (Fin.last n) ≠ b := by
  rw [isHFSeq_iff, isHFSeq_iff]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' : i.1 + 1 < n + 2 := Nat.lt_succ_of_lt hi
      have hne := h (Fin.castSucc i) hi'
      have hnext : (⟨(Fin.castSucc i).1 + 1, hi'⟩ : Fin (n + 2)) =
          Fin.castSucc ⟨i.1 + 1, hi⟩ := rfl
      rw [Fin.snoc_castSucc, hnext, Fin.snoc_castSucc] at hne
      exact hne
    · have hi' : (Fin.last n).1 + 1 < n + 2 := by simp [Fin.last]
      have hne := h (Fin.castSucc (Fin.last n)) hi'
      have hnext : (⟨(Fin.castSucc (Fin.last n)).1 + 1, hi'⟩ : Fin (n + 2)) =
          Fin.last (n + 1) := by ext; simp [Fin.last]
      rw [Fin.snoc_castSucc, hnext, Fin.snoc_last] at hne
      exact hne
  · rintro ⟨hz, hlast⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
    · have hilt' : i.1 < n + 1 := Nat.lt_of_succ_lt hilt
      have h1 : (Fin.snoc z b : Fin (n + 2) → α) i = z ⟨i.1, hilt'⟩ := by
        have hi_eq : i = Fin.castSucc ⟨i.1, hilt'⟩ := rfl
        conv_lhs => rw [hi_eq, Fin.snoc_castSucc]
      have h2 : (Fin.snoc z b : Fin (n + 2) → α) ⟨i.1 + 1, hi⟩ = z ⟨i.1 + 1, hilt⟩ := by
        have hnext_eq : (⟨i.1 + 1, hi⟩ : Fin (n + 2)) = Fin.castSucc ⟨i.1 + 1, hilt⟩ := rfl
        conv_lhs => rw [hnext_eq, Fin.snoc_castSucc]
      rw [h1, h2]
      exact hz ⟨i.1, hilt'⟩ hilt
    · have h1 : (Fin.snoc z b : Fin (n + 2) → α) i = z (Fin.last n) := by
        have hi_eq : i = Fin.castSucc (Fin.last n) := Fin.ext (by change i.1 = n; omega)
        conv_lhs => rw [hi_eq, Fin.snoc_castSucc]
      have h2 : (Fin.snoc z b : Fin (n + 2) → α) ⟨i.1 + 1, hi⟩ = b := by
        have hnext_eq : (⟨i.1 + 1, hi⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
          Fin.ext (by change i.1 + 1 = n + 1; omega)
        conv_lhs => rw [hnext_eq, Fin.snoc_last]
      rw [h1, h2]
      exact hlast

/-- Relabeling an HF sequence along an injective map preserves `IsHFSeq`. -/
theorem IsHFSeq.comp_injective {n : ℕ} {α β : Type*} {z : Fin n → α} (hz : IsHFSeq z)
    {f : α → β} (hf : Function.Injective f) : IsHFSeq (f ∘ z) := by
  rw [isHFSeq_iff]
  intro i hi heq
  exact (isHFSeq_iff.mp hz) i hi (hf heq)

/-- The finite set $\mathcal{C}_{q,n}$ of all length-`n` homopolymer free sequences over `α`. -/
def hfWords (n : ℕ) (α : Type*) [Fintype α] [DecidableEq α] : Finset (Fin n → α) :=
  Finset.univ.filter IsHFSeq

/-- Definitional expansion of `hfWords`. -/
theorem hfWords_def (n : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    hfWords n α = Finset.univ.filter IsHFSeq := by rfl

/-- Membership characterization of `hfWords`. -/
@[simp, grind =]
theorem mem_hfWords {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {z : Fin n → α} :
    z ∈ hfWords n α ↔ IsHFSeq z := by
  rw [hfWords_def, Finset.mem_filter]
  simp

/-- `hfWords 0 α` is `{Fin.elim0}` and has cardinality `1`. -/
@[simp]
theorem card_hfWords_zero (α : Type*) [Fintype α] [DecidableEq α] :
    (hfWords 0 α).card = 1 := by
  rw [hfWords_def, Finset.filter_true_of_mem (fun z _ ↦ isHFSeq_zero z), Finset.card_univ]
  simp

/-- `hfWords 1 α` is the full space `Fin 1 → α` of cardinality `Fintype.card α`. -/
@[simp]
theorem card_hfWords_one (α : Type*) [Fintype α] [DecidableEq α] :
    (hfWords 1 α).card = Fintype.card α := by
  rw [hfWords_def, Finset.filter_true_of_mem (fun z _ ↦ isHFSeq_one z), Finset.card_univ]
  simp

end Sequences

/-! ### Homopolymer free codes -/

section Codes

/-- An `(n, M, d)_q` homopolymer free (HF) code is a finite set `C` of length-`n` HF sequences
whose distinct codewords have Hamming distance at least `d`. -/
def IsHFCode {n : ℕ} {α : Type*} [DecidableEq α] (d : ℕ) (C : Finset (Fin n → α)) : Prop :=
  (∀ c ∈ C, IsHFSeq c) ∧ ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂

/-- Definitional expansion of `IsHFCode`. -/
theorem isHFCode_def {n : ℕ} {α : Type*} [DecidableEq α] (d : ℕ) (C : Finset (Fin n → α)) :
    IsHFCode d C =
      ((∀ c ∈ C, IsHFSeq c) ∧ ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂) := by rfl

/-- Equivalence characterization of `IsHFCode`. -/
theorem isHFCode_iff {n : ℕ} {α : Type*} [DecidableEq α] {d : ℕ} {C : Finset (Fin n → α)} :
    IsHFCode d C ↔
      (∀ c ∈ C, IsHFSeq c) ∧ ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂ := by
  rw [isHFCode_def]

/-- Bridge between `IsHFCode` and `TauCeti.IsPrescribedDistCode`. -/
theorem isHFCode_iff_isPrescribedDistCode {n : ℕ} {α : Type*} [DecidableEq α]
    {d : ℕ} {C : Finset (Fin n → α)} :
    IsHFCode d C ↔ (∀ c ∈ C, IsHFSeq c) ∧ TauCeti.IsPrescribedDistCode {k | d ≤ k} C := by
  simp [isHFCode_iff, TauCeti.isPrescribedDistCode_iff]

/-- Every nontrivial `IsHFCode d C` satisfies `d ≤ (C : Set (Fin n → α)).hammingMinDist`. -/
theorem IsHFCode.le_hammingMinDist {n : ℕ} {α : Type*} [DecidableEq α]
    {d : ℕ} {C : Finset (Fin n → α)} (hC : IsHFCode d C) (hne : (C : Set (Fin n → α)).Nontrivial) :
    d ≤ (C : Set (Fin n → α)).hammingMinDist :=
  (Set.le_hammingMinDist_iff hne).mpr fun x hx y hy hxy ↦ (isHFCode_iff.mp hC).2 x hx y hy hxy

/-- Conversely, a set of HF sequences that is subsingleton or has `hammingMinDist ≥ d` is an
`IsHFCode d C`. -/
theorem isHFCode_of_le_hammingMinDist {n : ℕ} {α : Type*} [DecidableEq α]
    {d : ℕ} {C : Finset (Fin n → α)} (hhf : ∀ c ∈ C, IsHFSeq c)
    (hd : (C : Set (Fin n → α)).Subsingleton ∨ d ≤ (C : Set (Fin n → α)).hammingMinDist) :
    IsHFCode d C := by
  refine isHFCode_iff.mpr ⟨hhf, fun x hx y hy hxy ↦ ?_⟩
  rcases hd with hsub | hmin
  · exact False.elim (hxy (hsub hx hy))
  · exact hmin.trans (Set.hammingMinDist_le hx hy hxy)

/-- Every subcode of an HF code is an HF code. -/
theorem IsHFCode.subset {n : ℕ} {α : Type*} [DecidableEq α]
    {d : ℕ} {C₁ C₂ : Finset (Fin n → α)} (hC₂ : IsHFCode d C₂) (hsub : C₁ ⊆ C₂) :
    IsHFCode d C₁ :=
  isHFCode_iff.mpr ⟨fun c hc ↦ (isHFCode_iff.mp hC₂).1 c (hsub hc),
    fun x hx y hy hxy ↦ (isHFCode_iff.mp hC₂).2 x (hsub hx) y (hsub hy) hxy⟩

/-- The empty code is vacuously an HF code. -/
@[simp]
theorem isHFCode_empty {n : ℕ} {α : Type*} [DecidableEq α] (d : ℕ) :
    IsHFCode d (∅ : Finset (Fin n → α)) := by
  rw [isHFCode_iff]
  simp

/-- A singleton HF word forms an HF code of any minimum distance parameter `d`. -/
@[simp]
theorem isHFCode_singleton {n : ℕ} {α : Type*} [DecidableEq α] (d : ℕ) {a : Fin n → α} :
    IsHFCode d ({a} : Finset (Fin n → α)) ↔ IsHFSeq a := by
  rw [isHFCode_iff]
  simp

/-- An `(n, M, d)_q` HF code is inclusion-maximal if no HF word in `hfWords n α \ C` can be
adjoined while maintaining `IsHFCode d`. -/
def IsMaximalHFCode {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (d : ℕ) (C : Finset (Fin n → α)) : Prop :=
  IsHFCode d C ∧ ∀ a ∈ hfWords n α, a ∉ C → ¬ IsHFCode d (insert a C)

/-- Definitional expansion of `IsMaximalHFCode`. -/
theorem isMaximalHFCode_def {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (d : ℕ) (C : Finset (Fin n → α)) :
    IsMaximalHFCode d C =
      (IsHFCode d C ∧ ∀ a ∈ hfWords n α, a ∉ C → ¬ IsHFCode d (insert a C)) := by rfl

/-- Equivalence characterization of `IsMaximalHFCode`. -/
@[simp, grind =]
theorem isMaximalHFCode_iff {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {d : ℕ} {C : Finset (Fin n → α)} :
    IsMaximalHFCode d C ↔
      IsHFCode d C ∧ ∀ a ∈ hfWords n α, a ∉ C → ¬ IsHFCode d (insert a C) := by
  rw [isMaximalHFCode_def]

end Codes

/-! ### HF spheres, balls, and ending-symbol counts -/

section SpheresAndBalls

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The homopolymer free sphere $H_r(\mathbf{a})$ of radius `r` centered at `a`: all HF words
in `hfWords n α` at Hamming distance `r` from `a`, defined via `TauCeti.hammingSphere`. -/
noncomputable def hfSphere (a : Fin n → α) (r : ℕ) : Finset (Fin n → α) :=
  hfWords n α ∩ TauCeti.hammingSphere a r

/-- Definitional expansion of `hfSphere`. -/
theorem hfSphere_def (a : Fin n → α) (r : ℕ) :
    hfSphere a r = hfWords n α ∩ TauCeti.hammingSphere a r := by rfl

/-- Membership characterization of `hfSphere`. -/
@[simp, grind =]
theorem mem_hfSphere {a z : Fin n → α} {r : ℕ} :
    z ∈ hfSphere a r ↔ IsHFSeq z ∧ hammingDist a z = r := by
  rw [hfSphere_def, Finset.mem_inter, mem_hfWords, TauCeti.mem_hammingSphere]

/-- The closed homopolymer free ball of radius `R` centered at `a`, defined via
`TauCeti.hammingBall`. -/
noncomputable def hfBall (a : Fin n → α) (R : ℕ) : Finset (Fin n → α) :=
  hfWords n α ∩ TauCeti.hammingBall a R

/-- Definitional expansion of `hfBall`. -/
theorem hfBall_def (a : Fin n → α) (R : ℕ) :
    hfBall a R = hfWords n α ∩ TauCeti.hammingBall a R := by rfl

/-- Membership characterization of `hfBall`. -/
@[simp, grind =]
theorem mem_hfBall {a z : Fin n → α} {R : ℕ} :
    z ∈ hfBall a R ↔ IsHFSeq z ∧ hammingDist a z ≤ R := by
  rw [hfBall_def, Finset.mem_inter, mem_hfWords, TauCeti.mem_hammingBall]

/-- Concentric HF spheres around `a` of distinct radii are pairwise disjoint. -/
theorem pairwiseDisjoint_hfSphere (a : Fin n → α) (s : Set ℕ) :
    s.PairwiseDisjoint (hfSphere a) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hz₁ hz₂ ↦
    hne ((mem_hfSphere.mp hz₁).2.symm.trans (mem_hfSphere.mp hz₂).2)

/-- Every closed HF ball of radius `R` decomposes into the concentric HF spheres of radii
`0, …, R`. -/
theorem hfBall_eq_biUnion_hfSphere (a : Fin n → α) (R : ℕ) :
    hfBall a R = (Finset.range (R + 1)).biUnion (hfSphere a) := by
  ext z
  simp only [mem_hfBall, Finset.mem_biUnion, Finset.mem_range, mem_hfSphere]
  constructor
  · rintro ⟨hz, hd⟩
    exact ⟨hammingDist a z, Nat.lt_succ_of_le hd, hz, rfl⟩
  · rintro ⟨r, hr, hz, rfl⟩
    exact ⟨hz, Nat.lt_succ_iff.mp hr⟩

/-- The cardinality $\sum_{i=0}^R |H_i(\mathbf{a})|$ of the closed HF ball of radius `R`. -/
noncomputable def hfBallCard (a : Fin n → α) (R : ℕ) : ℕ :=
  (hfBall a R).card

/-- Definitional expansion of `hfBallCard`. -/
theorem hfBallCard_def (a : Fin n → α) (R : ℕ) : hfBallCard a R = (hfBall a R).card := by rfl

/-- Exact decomposition `hfBallCard a R = ∑ r ∈ range (R + 1), (hfSphere a r).card`. -/
theorem hfBallCard_eq_sum_card_hfSphere (a : Fin n → α) (R : ℕ) :
    hfBallCard a R = ∑ r ∈ Finset.range (R + 1), (hfSphere a r).card := by
  rw [hfBallCard_def, hfBall_eq_biUnion_hfSphere, Finset.card_biUnion]
  exact (pairwiseDisjoint_hfSphere a _).subset (Set.subset_univ _)

/-- An HF sequence belongs to every closed HF ball centered at itself. -/
theorem self_mem_hfBall {a : Fin n → α} (ha : IsHFSeq a) (R : ℕ) : a ∈ hfBall a R := by
  rw [mem_hfBall]
  simp [ha]

/-- The radius-`0` HF sphere around an HF word `a` is `{a}`. -/
@[simp]
theorem hfSphere_zero_of_isHFSeq {a : Fin n → α} (ha : IsHFSeq a) : hfSphere a 0 = {a} := by
  ext z
  rw [mem_hfSphere, Finset.mem_singleton, hammingDist_eq_zero]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ ha, h.symm⟩⟩

/-- For an HF word `a`, every closed HF ball has cardinality at least `1`. -/
theorem one_le_hfBallCard_of_isHFSeq {a : Fin n → α} (ha : IsHFSeq a) (R : ℕ) :
    1 ≤ hfBallCard a R := by
  rw [hfBallCard_def]
  exact Finset.card_pos.mpr ⟨a, self_mem_hfBall ha R⟩

/-- Any HF sphere of radius strictly exceeding the length `n` is empty. -/
theorem hfSphere_eq_empty_of_lt (a : Fin n → α) {r : ℕ} (hr : n < r) :
    hfSphere a r = ∅ := by
  rw [hfSphere_def, TauCeti.hammingSphere_eq_empty_of_lt a (by simpa using hr),
    Finset.inter_empty]

/-- Any closed HF ball of radius at least the length `n` equals `hfWords n α`. -/
theorem hfBall_eq_hfWords_of_le (a : Fin n → α) {R : ℕ} (hR : n ≤ R) :
    hfBall a R = hfWords n α := by
  rw [hfBall_def, TauCeti.hammingBall_eq_univ_of_le a (by simpa using hR), Finset.inter_univ]

/-- The HF ball `hfBall a R` is a subset of `hfWords n α`. -/
theorem hfBall_subset_hfWords (a : Fin n → α) (R : ℕ) : hfBall a R ⊆ hfWords n α := by
  rw [hfBall_def]
  exact Finset.inter_subset_left

/-- The ending-symbol HF sphere count $S_{\mathbf{a}}(r; b) = |\{\mathbf{w} \in H_r(\mathbf{a}) :
w_n = b\}|$ for nonempty words (`0 < n`). -/
noncomputable def hfSphereEndCard (hn : 0 < n) (a : Fin n → α) (r : ℕ) (b : α) : ℕ :=
  ((hfSphere a r).filter fun w ↦ w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = b).card

/-- Definitional expansion of `hfSphereEndCard`. -/
theorem hfSphereEndCard_def (hn : 0 < n) (a : Fin n → α) (r : ℕ) (b : α) :
    hfSphereEndCard hn a r b =
      ((hfSphere a r).filter fun w ↦ w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = b).card := by rfl

/-- Characterization of `hfSphereEndCard` as cardinality of a filtered finset over `hfWords`. -/
theorem hfSphereEndCard_eq_card_filter (hn : 0 < n) (a : Fin n → α) (r : ℕ) (b : α) :
    hfSphereEndCard hn a r b =
      ((hfWords n α).filter fun w ↦
        hammingDist a w = r ∧ w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = b).card := by
  rw [hfSphereEndCard_def]
  congr 1
  ext w
  simp [and_assoc]

/-- For any `n ≥ 1`, radius `r`, and sequence `a : Fin n → α`, the HF sphere size decomposes as
the sum of ending-symbol counts `∑ b : α, hfSphereEndCard hn a r b`. -/
theorem card_hfSphere_eq_sum_hfSphereEndCard (hn : 0 < n) (a : Fin n → α) (r : ℕ) :
    (hfSphere a r).card = ∑ b : α, hfSphereEndCard hn a r b := by
  simpa [hfSphereEndCard_def] using
    Finset.card_eq_sum_card_fiberwise (s := hfSphere a r) (t := (Finset.univ : Finset α))
      (f := fun w ↦ w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (fun _ _ ↦ Finset.mem_univ _)

end SpheresAndBalls

/-! ### Average and extremal ball sizes and extremal HF code sizes -/

section Extrema

variable {n : ℕ}

/-- The average radius-`r` closed HF ball size $\bar{U}_{HF}(\mathcal{C}, r) =
\frac{1}{|\mathcal{C}|} \sum_{\mathbf{c} \in \mathcal{C}} \sum_{i=0}^r |H_i(\mathbf{c})|$
over a code `C`. -/
noncomputable def avgHFBallSize {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset (Fin n → α)) (r : ℕ) : ℝ :=
  (∑ c ∈ C, (hfBallCard c r : ℝ)) / (C.card : ℝ)

/-- Definitional expansion of `avgHFBallSize`. -/
theorem avgHFBallSize_def {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset (Fin n → α)) (r : ℕ) :
    avgHFBallSize C r = (∑ c ∈ C, (hfBallCard c r : ℝ)) / (C.card : ℝ) := by rfl

/-- Clearing the denominator in `avgHFBallSize` for any nonempty code `C`. -/
theorem card_mul_avgHFBallSize {α : Type*} [Fintype α] [DecidableEq α]
    {C : Finset (Fin n → α)} (hC : C.Nonempty) (r : ℕ) :
    (C.card : ℝ) * avgHFBallSize C r = ∑ c ∈ C, (hfBallCard c r : ℝ) := by
  have hpos : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  rw [avgHFBallSize_def, mul_div_cancel₀ _ hpos]

/-- The minimum radius-`r` closed HF ball size $S_{HF}(\mathbf{a}_{\min}, r)$ over
`hfWords n α` (set to `0` when `hfWords n α = ∅`). -/
noncomputable def minHFBallSize (n r : ℕ) (α : Type*) [Fintype α] [DecidableEq α] : ℕ :=
  sInf ((fun a : Fin n → α ↦ hfBallCard a r) '' (hfWords n α : Set (Fin n → α)))

/-- Definitional expansion of `minHFBallSize`. -/
theorem minHFBallSize_def (n r : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    minHFBallSize n r α =
      sInf ((fun a : Fin n → α ↦ hfBallCard a r) '' (hfWords n α : Set (Fin n → α))) := by rfl

/-- Every `a ∈ hfWords n α` satisfies `minHFBallSize n r α ≤ hfBallCard a r`. -/
theorem minHFBallSize_le {α : Type*} [Fintype α] [DecidableEq α]
    {a : Fin n → α} (ha : a ∈ hfWords n α) (r : ℕ) :
    minHFBallSize n r α ≤ hfBallCard a r := by
  rw [minHFBallSize_def]
  exact Nat.sInf_le ⟨a, ha, rfl⟩

/-- When `hfWords n α` is nonempty, `minHFBallSize n r α` is attained by some `a_min ∈ hfWords n α`
and is at least `1`. -/
theorem exists_mem_hfWords_hfBallCard_eq_minHFBallSize {α : Type*} [Fintype α] [DecidableEq α]
    (hne : (hfWords n α).Nonempty) (r : ℕ) :
    ∃ a ∈ hfWords n α, hfBallCard a r = minHFBallSize n r α := by
  rw [minHFBallSize_def]
  exact Nat.sInf_mem ((hne.to_set).image fun a ↦ hfBallCard a r)

/-- Positivity of `minHFBallSize` whenever `hfWords n α` is nonempty. -/
theorem one_le_minHFBallSize {α : Type*} [Fintype α] [DecidableEq α]
    (hne : (hfWords n α).Nonempty) (r : ℕ) :
    1 ≤ minHFBallSize n r α := by
  obtain ⟨a, ha, heq⟩ := exists_mem_hfWords_hfBallCard_eq_minHFBallSize hne r
  rw [← heq]
  exact one_le_hfBallCard_of_isHFSeq (mem_hfWords.mp ha) r

/-- The maximum radius-`r` closed HF ball size $S_{HF}(\mathbf{a}_{\max}, r)$ over
`hfWords n α`. -/
noncomputable def maxHFBallSize (n r : ℕ) (α : Type*) [Fintype α] [DecidableEq α] : ℕ :=
  (hfWords n α).sup fun a ↦ hfBallCard a r

/-- Definitional expansion of `maxHFBallSize`. -/
theorem maxHFBallSize_def (n r : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    maxHFBallSize n r α = (hfWords n α).sup fun a ↦ hfBallCard a r := by rfl

/-- Every `a ∈ hfWords n α` satisfies `hfBallCard a r ≤ maxHFBallSize n r α`. -/
theorem le_maxHFBallSize {α : Type*} [Fintype α] [DecidableEq α]
    {a : Fin n → α} (ha : a ∈ hfWords n α) (r : ℕ) :
    hfBallCard a r ≤ maxHFBallSize n r α := by
  rw [maxHFBallSize_def]
  exact Finset.le_sup (f := fun a ↦ hfBallCard a r) ha

/-- When `hfWords n α` is nonempty, `maxHFBallSize n r α` is attained by some
`a_max ∈ hfWords n α`. -/
theorem exists_mem_hfWords_hfBallCard_eq_maxHFBallSize {α : Type*} [Fintype α] [DecidableEq α]
    (hne : (hfWords n α).Nonempty) (r : ℕ) :
    ∃ a ∈ hfWords n α, hfBallCard a r = maxHFBallSize n r α := by
  rw [maxHFBallSize_def]
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup (hfWords n α) hne fun a ↦ hfBallCard a r
  exact ⟨a, ha, hsup.symm⟩

/-- Positivity of `maxHFBallSize` whenever `hfWords n α` is nonempty. -/
theorem one_le_maxHFBallSize {α : Type*} [Fintype α] [DecidableEq α]
    (hne : (hfWords n α).Nonempty) (r : ℕ) :
    1 ≤ maxHFBallSize n r α := by
  obtain ⟨a, ha⟩ := hne
  exact (one_le_hfBallCard_of_isHFSeq (mem_hfWords.mp ha) r).trans (le_maxHFBallSize ha r)

/-- The maximum size $A_q^{HF}(n, d)$ of an `(n, M, d)_q` HF code over `α`. -/
noncomputable def maxHFCodeCard (n d : ℕ) (α : Type*) [Fintype α] [DecidableEq α] : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → α) ↦ IsHFCode d C).sup Finset.card

/-- Definitional expansion of `maxHFCodeCard`. -/
theorem maxHFCodeCard_def (n d : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    [DecidablePred fun C : Finset (Fin n → α) ↦ IsHFCode d C] :
    maxHFCodeCard n d α =
      (Finset.univ.filter fun C : Finset (Fin n → α) ↦ IsHFCode d C).sup Finset.card := by
  classical
  unfold maxHFCodeCard
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Every `IsHFCode d C` has cardinality at most `maxHFCodeCard n d α`. -/
theorem IsHFCode.card_le_maxHFCodeCard {α : Type*} [Fintype α] [DecidableEq α]
    {d : ℕ} {C : Finset (Fin n → α)} (hC : IsHFCode d C) :
    C.card ≤ maxHFCodeCard n d α := by
  classical
  rw [maxHFCodeCard_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)

/-- The extremal cardinality `maxHFCodeCard n d α` is attained by some HF code `C_max`, which is
automatically inclusion-maximal. -/
theorem exists_isMaximalHFCode_card_eq_maxHFCodeCard (n d : ℕ) (α : Type*)
    [Fintype α] [DecidableEq α] :
    ∃ C : Finset (Fin n → α), IsMaximalHFCode d C ∧ C.card = maxHFCodeCard n d α := by
  classical
  let fam : Finset (Finset (Fin n → α)) :=
    Finset.univ.filter fun C : Finset (Fin n → α) ↦ IsHFCode d C
  have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isHFCode_empty d⟩⟩
  obtain ⟨C, hCf, hsup⟩ := Finset.exists_mem_eq_sup fam hne Finset.card
  have hC : IsHFCode d C := (Finset.mem_filter.mp hCf).2
  have hcard : C.card = maxHFCodeCard n d α := by rw [maxHFCodeCard_def]; exact hsup.symm
  refine ⟨C, isMaximalHFCode_iff.mpr ⟨hC, fun a _ haC hins ↦ ?_⟩, hcard⟩
  have hle : (insert a C).card ≤ C.card := hcard ▸ hins.card_le_maxHFCodeCard
  rw [Finset.card_insert_of_notMem haC] at hle
  omega

/-- Maximum size of an `(n, M, d)_q` HF code containing `cmin` in which `cmin` attains the
minimum radius-`r` closed HF ball size among all codewords. -/
noncomputable def maxHFCodeCardWithMinBall (n d r : ℕ) (α : Type*)
    [Fintype α] [DecidableEq α] (cmin : Fin n → α) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → α) ↦
    IsHFCode d C ∧ cmin ∈ C ∧ ∀ c ∈ C, hfBallCard cmin r ≤ hfBallCard c r).sup Finset.card

/-- Upper bound property for codes in the minimum-ball-size family of `cmin`. -/
theorem card_le_maxHFCodeCardWithMinBall {α : Type*} [Fintype α] [DecidableEq α]
    {d r : ℕ} {C : Finset (Fin n → α)} {cmin : Fin n → α}
    (hC : IsHFCode d C) (hmem : cmin ∈ C) (hmin : ∀ c ∈ C, hfBallCard cmin r ≤ hfBallCard c r) :
    C.card ≤ maxHFCodeCardWithMinBall n d r α cmin := by
  classical
  unfold maxHFCodeCardWithMinBall
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC, hmem, hmin⟩)

/-- Existence of an extremal code attaining `maxHFCodeCardWithMinBall` whenever `cmin` is HF. -/
theorem exists_card_eq_maxHFCodeCardWithMinBall {α : Type*} [Fintype α] [DecidableEq α]
    {d r : ℕ} {cmin : Fin n → α}
    (hcmin : IsHFSeq cmin) :
    ∃ C : Finset (Fin n → α),
      IsHFCode d C ∧ cmin ∈ C ∧ (∀ c ∈ C, hfBallCard cmin r ≤ hfBallCard c r) ∧
        C.card = maxHFCodeCardWithMinBall n d r α cmin := by
  classical
  let fam : Finset (Finset (Fin n → α)) := Finset.univ.filter fun C : Finset (Fin n → α) ↦
    IsHFCode d C ∧ cmin ∈ C ∧ ∀ c ∈ C, hfBallCard cmin r ≤ hfBallCard c r
  have hne : fam.Nonempty := ⟨{cmin}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (isHFCode_singleton d).mpr hcmin, Finset.mem_singleton_self _,
      fun c hc ↦ by rw [Finset.mem_singleton.mp hc]⟩⟩
  obtain ⟨C, hCf, hsup⟩ := Finset.exists_mem_eq_sup fam hne Finset.card
  rcases (Finset.mem_filter.mp hCf).2 with ⟨hC, hmem, hmin⟩
  exact ⟨C, hC, hmem, hmin, by unfold maxHFCodeCardWithMinBall; exact hsup.symm⟩

/-- Maximum size of an `(n, M, d)_q` HF code containing `cmax` in which `cmax` attains the
maximum radius-`r` closed HF ball size among all codewords. -/
noncomputable def maxHFCodeCardWithMaxBall (n d r : ℕ) (α : Type*)
    [Fintype α] [DecidableEq α] (cmax : Fin n → α) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → α) ↦
    IsHFCode d C ∧ cmax ∈ C ∧ ∀ c ∈ C, hfBallCard c r ≤ hfBallCard cmax r).sup Finset.card

/-- Upper bound property for codes in the maximum-ball-size family of `cmax`. -/
theorem card_le_maxHFCodeCardWithMaxBall {α : Type*} [Fintype α] [DecidableEq α]
    {d r : ℕ} {C : Finset (Fin n → α)} {cmax : Fin n → α}
    (hC : IsHFCode d C) (hmem : cmax ∈ C) (hmax : ∀ c ∈ C, hfBallCard c r ≤ hfBallCard cmax r) :
    C.card ≤ maxHFCodeCardWithMaxBall n d r α cmax := by
  classical
  unfold maxHFCodeCardWithMaxBall
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC, hmem, hmax⟩)

/-- Existence of an extremal code attaining `maxHFCodeCardWithMaxBall` whenever `cmax` is HF. -/
theorem exists_card_eq_maxHFCodeCardWithMaxBall {α : Type*} [Fintype α] [DecidableEq α]
    {d r : ℕ} {cmax : Fin n → α} (hcmax : IsHFSeq cmax) :
    ∃ C : Finset (Fin n → α),
      IsHFCode d C ∧ cmax ∈ C ∧ (∀ c ∈ C, hfBallCard c r ≤ hfBallCard cmax r) ∧
        C.card = maxHFCodeCardWithMaxBall n d r α cmax := by
  classical
  let fam : Finset (Finset (Fin n → α)) := Finset.univ.filter fun C : Finset (Fin n → α) ↦
    IsHFCode d C ∧ cmax ∈ C ∧ ∀ c ∈ C, hfBallCard c r ≤ hfBallCard cmax r
  have hne : fam.Nonempty := ⟨{cmax}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (isHFCode_singleton d).mpr hcmax, Finset.mem_singleton_self _,
      fun c hc ↦ by rw [Finset.mem_singleton.mp hc]⟩⟩
  obtain ⟨C, hCf, hsup⟩ := Finset.exists_mem_eq_sup fam hne Finset.card
  rcases (Finset.mem_filter.mp hCf).2 with ⟨hC, hmem, hmax⟩
  exact ⟨C, hC, hmem, hmax, by unfold maxHFCodeCardWithMaxBall; exact hsup.symm⟩

/-- Maximum size of a nonempty `(n, M, d)_q` HF code having prescribed average radius-`r` ball
size `U`. -/
noncomputable def maxHFCodeCardWithAvg (n d r : ℕ) (α : Type*)
    [Fintype α] [DecidableEq α] (U : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → α) ↦
    IsHFCode d C ∧ C.Nonempty ∧ avgHFBallSize C r = U).sup Finset.card

/-- Upper bound property for nonempty HF codes with prescribed average ball size `U`. -/
theorem card_le_maxHFCodeCardWithAvg {α : Type*} [Fintype α] [DecidableEq α]
    {d r : ℕ} {C : Finset (Fin n → α)} {U : ℝ}
    (hC : IsHFCode d C) (hne : C.Nonempty) (havg : avgHFBallSize C r = U) :
    C.card ≤ maxHFCodeCardWithAvg n d r α U := by
  classical
  unfold maxHFCodeCardWithAvg
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC, hne, havg⟩)

/-- Existence of a nonempty HF code attaining `maxHFCodeCardWithAvg` whenever some nonempty code
has average ball size `U`. -/
theorem exists_card_eq_maxHFCodeCardWithAvg (n d r : ℕ) {α : Type*}
    [Fintype α] [DecidableEq α] {U : ℝ}
    (hex : ∃ C : Finset (Fin n → α), IsHFCode d C ∧ C.Nonempty ∧ avgHFBallSize C r = U) :
    ∃ C : Finset (Fin n → α),
      IsHFCode d C ∧ C.Nonempty ∧ avgHFBallSize C r = U ∧
        C.card = maxHFCodeCardWithAvg n d r α U := by
  classical
  let fam : Finset (Finset (Fin n → α)) := Finset.univ.filter fun C : Finset (Fin n → α) ↦
    IsHFCode d C ∧ C.Nonempty ∧ avgHFBallSize C r = U
  obtain ⟨C₀, hC₀, hne₀, havg₀⟩ := hex
  have hne : fam.Nonempty := ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₀, hne₀, havg₀⟩⟩
  obtain ⟨C, hCf, hsup⟩ := Finset.exists_mem_eq_sup fam hne Finset.card
  rcases (Finset.mem_filter.mp hCf).2 with ⟨hC, hCne, hCavg⟩
  exact ⟨C, hC, hCne, hCavg, by unfold maxHFCodeCardWithAvg; exact hsup.symm⟩

/-- When no nonempty HF code has average ball size `U`, `maxHFCodeCardWithAvg` is `0`. -/
theorem maxHFCodeCardWithAvg_eq_zero_of_not_exists (n d r : ℕ) {α : Type*}
    [Fintype α] [DecidableEq α] {U : ℝ}
    (h : ¬ ∃ C : Finset (Fin n → α), IsHFCode d C ∧ C.Nonempty ∧ avgHFBallSize C r = U) :
    maxHFCodeCardWithAvg n d r α U = 0 := by
  classical
  unfold maxHFCodeCardWithAvg
  rw [Finset.filter_eq_empty_iff.mpr fun C _ hC ↦ h ⟨C, hC⟩, Finset.sup_empty]
  rfl

/-- Maximum size $\max\{M : \mathbf{x} \in \mathcal{C}\}$ of an `(n, M, d)_q` HF code containing
`x` without constraining minimum or maximum closed ball sizes across `C`. -/
noncomputable def maxHFCodeCardContaining (n d : ℕ) (α : Type*)
    [Fintype α] [DecidableEq α] (x : Fin n → α) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → α) ↦ IsHFCode d C ∧ x ∈ C).sup Finset.card

/-- Lower bound on `maxHFCodeCardContaining` from any HF code containing `x`. -/
theorem card_le_maxHFCodeCardContaining {α : Type*} [Fintype α] [DecidableEq α]
    {d : ℕ} {C : Finset (Fin n → α)} {x : Fin n → α}
    (hC : IsHFCode d C) (hx : x ∈ C) :
    C.card ≤ maxHFCodeCardContaining n d α x := by
  classical
  unfold maxHFCodeCardContaining
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC, hx⟩)

end Extrema

/-! ### Worked examples -/

section Examples

/-- Over `Fin 3`, `{![0,1,0,2], ![1,2,1,2], ![1,0,2,0]}` is a `(4, 3, 3)_3` HF code of
cardinality `3` and minimum Hamming distance `3`. -/
theorem example_hfCode_three_four :
    let c₁ : Fin 4 → Fin 3 := ![0, 1, 0, 2]
    let c₂ : Fin 4 → Fin 3 := ![1, 2, 1, 2]
    let c₃ : Fin 4 → Fin 3 := ![1, 0, 2, 0]
    let C : Finset (Fin 4 → Fin 3) := {c₁, c₂, c₃}
    IsHFCode 3 C ∧ C.card = 3 ∧ (C : Set (Fin 4 → Fin 3)).hammingMinDist = 3 := by
  let c₁ : Fin 4 → Fin 3 := ![0, 1, 0, 2]
  let c₂ : Fin 4 → Fin 3 := ![1, 2, 1, 2]
  let c₃ : Fin 4 → Fin 3 := ![1, 0, 2, 0]
  let C : Finset (Fin 4 → Fin 3) := {c₁, c₂, c₃}
  have h12 : c₁ ≠ c₂ := by decide
  have hd12 : hammingDist c₁ c₂ = 3 := by decide
  have hhf : ∀ c ∈ C, IsHFSeq c := by
    intro c hc; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> rw [isHFSeq_iff] <;> decide
  have hcode : IsHFCode 3 C := by
    refine isHFCode_iff.mpr ⟨hhf, fun x hx y hy hxy ↦ ?_⟩
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  have hmin : (C : Set (Fin 4 → Fin 3)).hammingMinDist = 3 := by
    have hne : (C : Set (Fin 4 → Fin 3)).Nontrivial := ⟨c₁, by simp [C], c₂, by simp [C], h12⟩
    refine le_antisymm ?_ (hcode.le_hammingMinDist hne)
    exact (Set.hammingMinDist_le (by simp [C]) (by simp [C]) h12).trans hd12.le
  exact ⟨hcode, by decide, hmin⟩

private lemma fin_three_fun_eq {α : Type*} (z : Fin 3 → α) : z = ![z 0, z 1, z 2] := by
  ext i; fin_cases i <;> rfl

private lemma fin_two_fun_eq {α : Type*} (z : Fin 2 → α) : z = ![z 0, z 1] := by
  ext i; fin_cases i <;> rfl

/-- Over `Fin 5`, the radius-1 HF spheres centered at `![0, 1, 2]` and `![0, 1, 0]` have
cardinalities `8` and `9`, respectively. -/
theorem example_hfSphere_five_three :
    (hfSphere (![0, 1, 2] : Fin 3 → Fin 5) 1).card = 8 ∧
      (hfSphere (![0, 1, 0] : Fin 3 → Fin 5) 1).card = 9 := by
  classical
  have h1 : hfSphere (![0, 1, 2] : Fin 3 → Fin 5) 1 =
      {![2, 1, 2], ![3, 1, 2], ![4, 1, 2], ![0, 3, 2], ![0, 4, 2],
        ![0, 1, 0], ![0, 1, 3], ![0, 1, 4]} := by
    ext z; obtain ⟨z0, z1, z2, rfl⟩ : ∃ z0 z1 z2, z = ![z0, z1, z2] :=
      ⟨z 0, z 1, z 2, fin_three_fun_eq z⟩
    rw [mem_hfSphere, isHFSeq_iff]; fin_cases z0 <;> fin_cases z1 <;> fin_cases z2 <;> decide
  have h2 : hfSphere (![0, 1, 0] : Fin 3 → Fin 5) 1 =
      {![2, 1, 0], ![3, 1, 0], ![4, 1, 0], ![0, 2, 0], ![0, 3, 0], ![0, 4, 0],
        ![0, 1, 2], ![0, 1, 3], ![0, 1, 4]} := by
    ext z; obtain ⟨z0, z1, z2, rfl⟩ : ∃ z0 z1 z2, z = ![z0, z1, z2] :=
      ⟨z 0, z 1, z 2, fin_three_fun_eq z⟩
    rw [mem_hfSphere, isHFSeq_iff]; fin_cases z0 <;> fin_cases z1 <;> fin_cases z2 <;> decide
  rw [h1, h2]; exact ⟨by decide, by decide⟩

/-- Over `Fin 4`, `(hfWords 2 (Fin 4)).card = 12` and the ending-symbol counts of
`hfSphere ![0, 1] 2` are `3, 0, 2, 2`, summing to `7`. -/
theorem example_hfSphereEndCard_four_two :
    let a : Fin 2 → Fin 4 := ![0, 1]
    (hfWords 2 (Fin 4)).card = 12 ∧
      hfSphereEndCard (by omega : 0 < 2) a 2 0 = 3 ∧
      hfSphereEndCard (by omega : 0 < 2) a 2 1 = 0 ∧
      hfSphereEndCard (by omega : 0 < 2) a 2 2 = 2 ∧
      hfSphereEndCard (by omega : 0 < 2) a 2 3 = 2 ∧
      (hfSphere a 2).card = 7 := by
  classical
  let a : Fin 2 → Fin 4 := ![0, 1]
  have hw : hfWords 2 (Fin 4) =
      {![0, 1], ![0, 2], ![0, 3], ![1, 0], ![1, 2], ![1, 3],
        ![2, 0], ![2, 1], ![2, 3], ![3, 0], ![3, 1], ![3, 2]} := by
    ext z; obtain ⟨z0, z1, rfl⟩ : ∃ z0 z1, z = ![z0, z1] := ⟨z 0, z 1, fin_two_fun_eq z⟩
    rw [mem_hfWords, isHFSeq_iff]; fin_cases z0 <;> fin_cases z1 <;> decide
  have hs : hfSphere a 2 =
      {![1, 0], ![1, 2], ![1, 3], ![2, 0], ![2, 3], ![3, 0], ![3, 2]} := by
    ext z; obtain ⟨z0, z1, rfl⟩ : ∃ z0 z1, z = ![z0, z1] := ⟨z 0, z 1, fin_two_fun_eq z⟩
    rw [mem_hfSphere, isHFSeq_iff]; fin_cases z0 <;> fin_cases z1 <;> decide
  exact ⟨by rw [hw]; decide, by rw [hfSphereEndCard_def, hs]; decide,
    by rw [hfSphereEndCard_def, hs]; decide, by rw [hfSphereEndCard_def, hs]; decide,
    by rw [hfSphereEndCard_def, hs]; decide, by rw [hs]; decide⟩

end Examples

end Papers.arxiv_2305_10741
