/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Lalin, Anwesh Ray, "On the
   distribution of eigenvalues in families of Cayley graphs", arXiv:2303.11822v2,
   https://arxiv.org/abs/2303.11822, DOI: https://doi.org/10.1007/s40879-024-00763-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11822.ArcsineConvolution
public import Papers.arxiv_2303_11822.CayleyGraphs

/-!
# Lattice Geometry and Slice Decomposition in Half-Boxes

This module formalizes the geometric definitions and partitions from Section 4 of
`main.tex`: the scaled lattice `L_n = (1 / n) ℤ^k`, the
lattice intersections `Ω_n = B_k ∩ L_n`, `Ω_n(I) = B_k(I) ∩ L_n`, their distinct-coordinate
subsets `Ω_n'`, `Ω_n'(I)`, and positive-coordinate refinements `Ω_n'^+`, `Ω_n'^+(I)`, the
symmetric fractional-part map `κ : ℝ → [0, 1 / 2]`, the geometric projection `P(a, σ, m, n)`,
and the decomposition of each spectral slice `S(n, k, m)` into good (`S'`), bad (`S''`),
positive-residue (`S'^+`), and zero-residue (`S'^0`) parts.

## Main declarations

* `latticeNatTuples`, `latticeScale`, `omegaSet`, `omegaSetInterval`, `omegaDistinctSet`,
  `omegaDistinctIntervalSet`, `omegaPosDistinctSet`, `omegaPosDistinctIntervalSet`: canonical
  lattice subsets inside `halfBox k` and `halfBoxInterval k I`, together with
  `card_omegaSet_sdiff_omegaPosDistinctSet_le` and `card_omegaSet_le`.
* `kappa`, `cos_two_pi_kappa`, `kappaInt`, `kappa_div_eq_kappaInt_div`: symmetric distance to the
  nearest integer and its exact `ZMod n` formula.
* `geomPoint`, `sliceGood`, `sliceBad`, `allSlicesGood`, `allSlicesBad`, `allSlicesGoodInterval`,
  `allSlicesBadInterval`, `slicePosGood`, `sliceZeroGood`, `slicePosGoodInterval`,
  `sliceZeroGoodInterval`: geometric projection `P(a, σ, m, n)`, slice decompositions, and
  partition cardinality identities.

## Source correspondence

Corresponds to `main.tex` Section 4:
* Definitions of `L_n`, `L_n'`, `Ω_n`, `Ω_n(I)`, `Ω_n'`, `Ω_n'(I)`, `κ`,
  `P(a, σ, m, n)`, `S'(n, k, m)`, `S''(n, k, m)`, `S'(n, k)`, `S''(n, k)`,
  `S_I'(n, k, m)`, and `S_I''(n, k, m)`.

## Formalization Notes

None for the definitions here (Section 4 counting discrepancies are treated in `SliceCounting`).
-/

public section

open Finset Function
open scoped BigOperators

namespace Papers.arxiv_2303_11822

/-! ### 1. Lattice Subsets of `B_k` and `B_k(I)` -/

section LatticeSets

/-- Integral lattice tuples `b : Fin k → ℕ` in the half-open range `2 * b i < n`. -/
@[expose, nolint defsWithUnderscore] def latticeNatTuples (n k : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ : Fin k ↦ (Finset.range n).filter fun b ↦ 2 * b < n

/-- Definitional unfolding of `latticeNatTuples`. -/
lemma latticeNatTuples_def (n k : ℕ) :
    latticeNatTuples n k =
      Fintype.piFinset fun _ : Fin k ↦ (Finset.range n).filter fun b ↦ 2 * b < n := rfl

/-- Membership characterization for `latticeNatTuples`. -/
@[simp, grind =]
theorem mem_latticeNatTuples_iff (n k : ℕ) (b : Fin k → ℕ) :
    b ∈ latticeNatTuples n k ↔ ∀ i : Fin k, 2 * b i < n := by
  simp only [latticeNatTuples_def, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h i ↦ (h i).2, fun h i ↦ ⟨by have := h i; omega, h i⟩⟩

private lemma card_half_range_odd {n : ℕ} (hodd : Odd n) :
    ((Finset.range n).filter fun b ↦ 2 * b < n).card = (n + 1) / 2 := by
  have heq : ((Finset.range n).filter fun b ↦ 2 * b < n) = Finset.range ((n + 1) / 2) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range]
    obtain ⟨t, rfl⟩ := hodd
    omega
  rw [heq, Finset.card_range]

/-- For odd `n`, `#(latticeNatTuples n k) = ((n + 1) / 2) ^ k`. -/
theorem card_latticeNatTuples_odd {n : ℕ} (hodd : Odd n) (k : ℕ) :
    (latticeNatTuples n k).card = ((n + 1) / 2) ^ k := by
  rw [latticeNatTuples_def, Fintype.card_piFinset]
  simp [card_half_range_odd hodd]

/-- For all `n` and `k`, `#(latticeNatTuples n k) ≤ n ^ k`. -/
theorem card_latticeNatTuples_le (n k : ℕ) : (latticeNatTuples n k).card ≤ n ^ k := by
  have hsub : latticeNatTuples n k ⊆ Fintype.piFinset fun _ : Fin k ↦ Finset.range n := by
    intro b hb
    rw [mem_latticeNatTuples_iff] at hb
    rw [Fintype.mem_piFinset]
    intro i
    have := hb i
    rw [Finset.mem_range]
    omega
  calc (latticeNatTuples n k).card
      ≤ (Fintype.piFinset fun _ : Fin k ↦ Finset.range n).card := Finset.card_le_card hsub
    _ = n ^ k := by simp [Fintype.card_piFinset]

/-- Coordinatewise scaling `b ↦ (b i / n : ℝ)` embedding `ℕ^k` into `ℝ^k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def latticeScale (n k : ℕ) (b : Fin k → ℕ) : Fin k → ℝ :=
  fun i ↦ (b i : ℝ) / (n : ℝ)

/-- Definitional unfolding of `latticeScale`. -/
lemma latticeScale_def (n k : ℕ) (b : Fin k → ℕ) (i : Fin k) :
    latticeScale n k b i = (b i : ℝ) / (n : ℝ) := rfl

/-- When `1 ≤ n`, `latticeScale n k` is injective. -/
theorem latticeScale_injective {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Function.Injective (latticeScale n k) := by
  intro b₁ b₂ h
  ext i
  have hi := congrFun h i
  simp only [latticeScale_def] at hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcast : (b₁ i : ℝ) = (b₂ i : ℝ) := (div_left_inj₀ hn_pos.ne').mp hi
  exact Nat.cast_injective hcast

/-- The lattice intersection `Ω_n = B_k ∩ L_n` inside `Fin k → ℝ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def omegaSet (n k : ℕ) : Finset (Fin k → ℝ) :=
  (latticeNatTuples n k).image (latticeScale n k)

/-- Definitional unfolding of `omegaSet`. -/
lemma omegaSet_def (n k : ℕ) :
    omegaSet n k = (latticeNatTuples n k).image (latticeScale n k) := rfl

/-- Membership characterization for `omegaSet`: for `1 ≤ n`, `x ∈ Ω_n ↔ x ∈ B_k ∩ L_n`. -/
theorem mem_omegaSet_iff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (x : Fin k → ℝ) :
    x ∈ omegaSet n k ↔
      x ∈ halfBox k ∧ ∃ a : Fin k → ℤ, x = fun i ↦ (a i : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [omegaSet_def, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [mem_latticeNatTuples_iff] at hb
    refine ⟨(mem_halfBox_iff k _).mpr fun i ↦ ⟨?_, ?_⟩, fun i ↦ (b i : ℤ), rfl⟩
    · simp only [latticeScale_def]
      positivity
    · simp only [latticeScale_def]
      rw [div_lt_iff₀ hn_pos]
      have hlt : (2 * b i : ℝ) < (n : ℝ) := by exact_mod_cast hb i
      linarith
  · rintro ⟨hx, a, ha⟩
    rw [mem_halfBox_iff] at hx
    have hnonneg : ∀ i, 0 ≤ a i := fun i ↦ by
      have h0 := (hx i).1
      rw [ha] at h0
      have hnum : (0 : ℝ) ≤ (a i : ℝ) := by
        simpa [div_nonneg_iff, hn_pos.not_gt] using (mul_nonneg h0 hn_pos.le).trans_eq
          (div_mul_cancel₀ _ hn_pos.ne')
      exact_mod_cast hnum
    refine ⟨fun i ↦ (a i).toNat, (mem_latticeNatTuples_iff n k _).mpr fun i ↦ ?_, ?_⟩
    · have hlt := (hx i).2
      rw [ha] at hlt
      have hmul : 2 * ((a i).toNat : ℝ) < (n : ℝ) := by
        have hcoe : ((a i).toNat : ℝ) = (a i : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (hnonneg i)
        rw [hcoe]
        linarith [(div_lt_iff₀ hn_pos).mp hlt]
      exact_mod_cast hmul
    · ext i
      rw [latticeScale_def, ha]
      congr 1
      exact_mod_cast Int.toNat_of_nonneg (hnonneg i)

/-- Every point of `omegaSet n k` lies in `halfBox k`. -/
theorem omegaSet_subset_halfBox (n k : ℕ) :
    (omegaSet n k : Set (Fin k → ℝ)) ⊆ halfBox k := by
  intro x hx
  rw [Finset.mem_coe, omegaSet_def, Finset.mem_image] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  rw [mem_latticeNatTuples_iff] at hb
  rw [mem_halfBox_iff]
  intro i
  have hbi := hb i
  rcases eq_or_ne n 0 with rfl | hn0
  · omega
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    refine ⟨?_, ?_⟩
    · simp only [latticeScale_def]; positivity
    · simp only [latticeScale_def]
      rw [div_lt_iff₀ hn_pos]
      have hlt : (2 * b i : ℝ) < (n : ℝ) := by exact_mod_cast hbi
      linarith

/-- Set equality `(omegaSet n k : Set (Fin k → ℝ)) = B_k ∩ L_n` for `1 ≤ n`. -/
theorem coe_omegaSet_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (omegaSet n k : Set (Fin k → ℝ)) =
      halfBox k ∩ {x : Fin k → ℝ | ∃ a : Fin k → ℤ, x = fun i ↦ (a i : ℝ) / (n : ℝ)} := by
  ext x
  exact mem_omegaSet_iff hn k x

/-- For odd `n`, `#Ω_n = ((n + 1) / 2) ^ k`. -/
theorem card_omegaSet_odd {n : ℕ} (hodd : Odd n) (k : ℕ) :
    (omegaSet n k).card = ((n + 1) / 2) ^ k := by
  rw [omegaSet_def, Finset.card_image_of_injective _ (latticeScale_injective hodd.pos k),
    card_latticeNatTuples_odd hodd k]

/-- For all `n` and `k`, `#Ω_n ≤ n ^ k`. -/
theorem card_omegaSet_le (n k : ℕ) : (omegaSet n k).card ≤ n ^ k :=
  (Finset.card_image_le).trans (card_latticeNatTuples_le n k)

/-- The cosine-sum lattice subset `Ω_n(I) = B_k(I) ∩ L_n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def omegaSetInterval (n k : ℕ) (I : Set ℝ) : Finset (Fin k → ℝ) :=
  let _ := Classical.decPred (· ∈ I)
  (omegaSet n k).filter fun x ↦ (∑ i : Fin k, Real.cos (2 * Real.pi * x i)) ∈ I

/-- Definitional unfolding of `omegaSetInterval`. -/
lemma omegaSetInterval_def (n k : ℕ) (I : Set ℝ) :
    omegaSetInterval n k I =
      let _ := Classical.decPred (· ∈ I)
      (omegaSet n k).filter fun x ↦ (∑ i : Fin k, Real.cos (2 * Real.pi * x i)) ∈ I := rfl

/-- Membership characterization for `omegaSetInterval`. -/
@[simp, grind =]
theorem mem_omegaSetInterval_iff (n k : ℕ) (I : Set ℝ) (x : Fin k → ℝ) :
    x ∈ omegaSetInterval n k I ↔
      x ∈ omegaSet n k ∧ (∑ i : Fin k, Real.cos (2 * Real.pi * x i)) ∈ I := by
  classical
  simp [omegaSetInterval_def]

/-- Set equality
`(omegaSetInterval n k I : Set (Fin k → ℝ)) = halfBoxInterval k I ∩ (omegaSet n k : Set _)`. -/
theorem coe_omegaSetInterval_eq (n k : ℕ) (I : Set ℝ) :
    (omegaSetInterval n k I : Set (Fin k → ℝ)) =
      halfBoxInterval k I ∩ (omegaSet n k : Set (Fin k → ℝ)) := by
  ext x
  simp only [Finset.mem_coe, mem_omegaSetInterval_iff, Set.mem_inter_iff, mem_halfBoxInterval_iff]
  exact ⟨fun ⟨hx, hsum⟩ ↦ ⟨⟨omegaSet_subset_halfBox n k hx, hsum⟩, hx⟩,
    fun ⟨⟨_, hsum⟩, hx⟩ ↦ ⟨hx, hsum⟩⟩

/-- Distinct-coordinate lattice subset `Ω_n' = B_k ∩ L_n'`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def omegaDistinctSet (n k : ℕ) : Finset (Fin k → ℝ) :=
  let _ := Classical.decPred (Function.Injective : (Fin k → ℝ) → Prop)
  (omegaSet n k).filter Function.Injective

/-- Definitional unfolding of `omegaDistinctSet`. -/
lemma omegaDistinctSet_def (n k : ℕ) :
    omegaDistinctSet n k =
      let _ := Classical.decPred (Function.Injective : (Fin k → ℝ) → Prop)
      (omegaSet n k).filter Function.Injective := rfl

/-- Membership characterization for `omegaDistinctSet`. -/
@[simp, grind =]
theorem mem_omegaDistinctSet_iff (n k : ℕ) (x : Fin k → ℝ) :
    x ∈ omegaDistinctSet n k ↔ x ∈ omegaSet n k ∧ Function.Injective x := by
  classical
  simp [omegaDistinctSet_def]

/-- Distinct-coordinate cosine-sum subset `Ω_n'(I) = B_k(I) ∩ L_n'`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def omegaDistinctIntervalSet (n k : ℕ) (I : Set ℝ) : Finset (Fin k → ℝ) :=
  let _ := Classical.decPred (· ∈ I)
  (omegaDistinctSet n k).filter fun x ↦ (∑ i : Fin k, Real.cos (2 * Real.pi * x i)) ∈ I

/-- Definitional unfolding of `omegaDistinctIntervalSet`. -/
lemma omegaDistinctIntervalSet_def (n k : ℕ) (I : Set ℝ) :
    omegaDistinctIntervalSet n k I =
      let _ := Classical.decPred (· ∈ I)
      (omegaDistinctSet n k).filter fun x ↦ (∑ i : Fin k, Real.cos (2 * Real.pi * x i)) ∈ I := rfl

/-- Membership characterization for `omegaDistinctIntervalSet`. -/
@[simp, grind =]
theorem mem_omegaDistinctIntervalSet_iff (n k : ℕ) (I : Set ℝ) (x : Fin k → ℝ) :
    x ∈ omegaDistinctIntervalSet n k I ↔
      x ∈ omegaDistinctSet n k ∧ (∑ i : Fin k, Real.cos (2 * Real.pi * x i)) ∈ I := by
  classical
  simp [omegaDistinctIntervalSet_def]

/-- Positive distinct-coordinate lattice subset `Ω_n'^+ = {x ∈ Ω_n' | ∀ i, 0 < x i}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def omegaPosDistinctSet (n k : ℕ) : Finset (Fin k → ℝ) :=
  let _ := Classical.decPred (fun x : Fin k → ℝ ↦ ∀ i, 0 < x i)
  (omegaDistinctSet n k).filter fun x ↦ ∀ i : Fin k, 0 < x i

/-- Definitional unfolding of `omegaPosDistinctSet`. -/
lemma omegaPosDistinctSet_def (n k : ℕ) :
    omegaPosDistinctSet n k =
      let _ := Classical.decPred (fun x : Fin k → ℝ ↦ ∀ i, 0 < x i)
      (omegaDistinctSet n k).filter fun x ↦ ∀ i : Fin k, 0 < x i := rfl

/-- Membership characterization for `omegaPosDistinctSet`. -/
@[simp, grind =]
theorem mem_omegaPosDistinctSet_iff (n k : ℕ) (x : Fin k → ℝ) :
    x ∈ omegaPosDistinctSet n k ↔ x ∈ omegaDistinctSet n k ∧ ∀ i : Fin k, 0 < x i := by
  classical
  simp [omegaPosDistinctSet_def]

/-- Positive distinct-coordinate cosine-sum subset `Ω_n'^+(I)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def omegaPosDistinctIntervalSet (n k : ℕ) (I : Set ℝ) : Finset (Fin k → ℝ) :=
  let _ := Classical.decPred (· ∈ I)
  (omegaPosDistinctSet n k).filter fun x ↦ (∑ i : Fin k, Real.cos (2 * Real.pi * x i)) ∈ I

/-- Definitional unfolding of `omegaPosDistinctIntervalSet`. -/
lemma omegaPosDistinctIntervalSet_def (n k : ℕ) (I : Set ℝ) :
    omegaPosDistinctIntervalSet n k I =
      let _ := Classical.decPred (· ∈ I)
      (omegaPosDistinctSet n k).filter fun x ↦ (∑ i : Fin k, Real.cos (2 * Real.pi * x i)) ∈ I :=
  rfl

/-- Membership characterization for `omegaPosDistinctIntervalSet`. -/
@[simp, grind =]
theorem mem_omegaPosDistinctIntervalSet_iff (n k : ℕ) (I : Set ℝ) (x : Fin k → ℝ) :
    x ∈ omegaPosDistinctIntervalSet n k I ↔
      x ∈ omegaPosDistinctSet n k ∧ (∑ i : Fin k, Real.cos (2 * Real.pi * x i)) ∈ I := by
  classical
  simp [omegaPosDistinctIntervalSet_def]

private lemma card_latticeNatTuples_zero_coord_le {n m : ℕ} (hodd : Odd n) :
    ((latticeNatTuples n (m + 1)).filter fun b ↦ ∃ i : Fin (m + 1), b i = 0).card ≤
      (m + 1) * ((n + 1) / 2) ^ m := by
  classical
  let f1 : (Fin (m + 1) → ℕ) → Fin (m + 1) × (Fin m → ℕ) := fun b ↦
    if h : ∃ i, b i = 0 then
      let i := Classical.choose h
      (i, fun t ↦ b (i.succAbove t))
    else (0, fun t ↦ b ((0 : Fin (m + 1)).succAbove t))
  let dom1 := (Finset.univ : Finset (Fin (m + 1))) ×ˢ latticeNatTuples n m
  have hcard_dom1 : dom1.card = (m + 1) * ((n + 1) / 2) ^ m := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_latticeNatTuples_odd hodd m]
  rw [← hcard_dom1]
  refine Finset.card_le_card_of_injOn f1 (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_)
  · obtain ⟨hbL, hex⟩ := Finset.mem_filter.mp hb
    rw [mem_latticeNatTuples_iff] at hbL
    simp only [f1, hex, ↓reduceDIte, Finset.mem_coe, dom1, Finset.mem_product,
      Finset.mem_univ, true_and, mem_latticeNatTuples_iff]
    intro t
    exact hbL _
  · obtain ⟨_, hex₁⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨_, hex₂⟩ := Finset.mem_filter.mp hb₂
    simp only [f1, hex₁, hex₂, ↓reduceDIte] at h
    have hi : Classical.choose hex₁ = Classical.choose hex₂ := congrArg Prod.fst h
    have hrest : (fun t : Fin m ↦ b₁ ((Classical.choose hex₁).succAbove t)) =
        fun t : Fin m ↦ b₂ ((Classical.choose hex₂).succAbove t) := congrArg Prod.snd h
    ext s
    rcases eq_or_ne s (Classical.choose hex₁) with rfl | hs
    · rw [Classical.choose_spec hex₁, hi, Classical.choose_spec hex₂]
    · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hs
      have hts := congrFun hrest t
      rw [← ht]
      simpa [hi] using hts

private lemma card_orderedPairs_le (m : ℕ) :
    ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦ p.1 < p.2).card ≤
      (m + 1) * m / 2 := by
  have hbij :
      ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦ p.1 < p.2).card =
        ((Finset.range (m + 1)).powersetCard 2).card := by
    refine Finset.card_bij
      (fun (p : Fin (m + 1) × Fin (m + 1)) _ ↦ ({p.1.1, p.2.1} : Finset ℕ))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun s hs ↦ ?_)
    · obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_powersetCard, Finset.card_pair (Fin.val_injective.ne hlt.ne)]
      refine ⟨fun x hx ↦ ?_, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_range.mpr p.1.isLt
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_range.mpr p.2.isLt
    · obtain ⟨_, hlt₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, hlt₂⟩ := Finset.mem_filter.mp hp₂
      have hm1 : p₁.1.1 ∈ ({p₂.1.1, p₂.2.1} : Finset ℕ) := by rw [← h]; simp
      have hm2 : p₁.2.1 ∈ ({p₂.1.1, p₂.2.1} : Finset ℕ) := by rw [← h]; simp
      have hm3 : p₂.1.1 ∈ ({p₁.1.1, p₁.2.1} : Finset ℕ) := by rw [h]; simp
      have hm4 : p₂.2.1 ∈ ({p₁.1.1, p₁.2.1} : Finset ℕ) := by rw [h]; simp
      have hv1 : p₁.1.1 = p₂.1.1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm3
        have : p₁.1.1 < p₁.2.1 := hlt₁
        have : p₂.1.1 < p₂.2.1 := hlt₂
        omega
      have hv2 : p₁.2.1 = p₂.2.1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 hm4
        have : p₁.1.1 < p₁.2.1 := hlt₁
        have : p₂.1.1 < p₂.2.1 := hlt₂
        omega
      exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)
    · obtain ⟨hsub, hscard⟩ := Finset.mem_powersetCard.mp hs
      let a0 := (s.orderEmbOfFin hscard) ⟨0, by omega⟩
      let a1 := (s.orderEmbOfFin hscard) ⟨1, by omega⟩
      have ha0_lt : a0 < m + 1 := Finset.mem_range.mp (hsub (Finset.orderEmbOfFin_mem s hscard _))
      have ha1_lt : a1 < m + 1 := Finset.mem_range.mp (hsub (Finset.orderEmbOfFin_mem s hscard _))
      have hmono : a0 < a1 :=
        (s.orderEmbOfFin hscard).strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
      refine ⟨(⟨a0, ha0_lt⟩, ⟨a1, ha1_lt⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono⟩, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Finset.orderEmbOfFin_mem s hscard _
        · exact Finset.orderEmbOfFin_mem s hscard _
      · intro hx
        obtain ⟨idx, hidx⟩ := (s.orderIsoOfFin hscard).surjective ⟨x, hx⟩
        fin_cases idx
        · left; exact (congrArg Subtype.val hidx).symm
        · right; exact (congrArg Subtype.val hidx).symm
  rw [Finset.card_powersetCard, Finset.card_range, Nat.choose_two_right, Nat.add_sub_cancel] at hbij
  exact hbij.le

private lemma card_latticeNatTuples_repeat_coord_le {n m : ℕ} (hodd : Odd n) :
    ((latticeNatTuples n (m + 1)).filter fun b ↦
        ∃ i j : Fin (m + 1), i < j ∧ b i = b j).card ≤
      ((m + 1) * m / 2) * ((n + 1) / 2) ^ m := by
  classical
  let pairs := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦ p.1 < p.2
  let dom2 := pairs ×ˢ latticeNatTuples n m
  have hcard_dom2 : dom2.card ≤ ((m + 1) * m / 2) * ((n + 1) / 2) ^ m := by
    rw [Finset.card_product, card_latticeNatTuples_odd hodd m]
    exact Nat.mul_le_mul_right _ (card_orderedPairs_le m)
  refine (Finset.card_le_card_of_injOn
    (fun b ↦ if h : ∃ i j : Fin (m + 1), i < j ∧ b i = b j then
        let i := Classical.choose h
        let j := Classical.choose (Classical.choose_spec h)
        ((i, j), fun t ↦ b (j.succAbove t))
      else ((0, 0), fun t ↦ b ((0 : Fin (m + 1)).succAbove t)))
    (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_)).trans hcard_dom2
  · obtain ⟨hbL, hex⟩ := Finset.mem_filter.mp hb
    rw [mem_latticeNatTuples_iff] at hbL
    simp only [hex, ↓reduceDIte, Finset.mem_coe, dom2, Finset.mem_product, pairs,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_latticeNatTuples_iff]
    exact ⟨(Classical.choose_spec (Classical.choose_spec hex)).1, fun t ↦ hbL _⟩
  · obtain ⟨_, hex₁⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨_, hex₂⟩ := Finset.mem_filter.mp hb₂
    simp only [hex₁, hex₂, ↓reduceDIte] at h
    let i₁ := Classical.choose hex₁
    let j₁ := Classical.choose (Classical.choose_spec hex₁)
    let i₂ := Classical.choose hex₂
    let j₂ := Classical.choose (Classical.choose_spec hex₂)
    have hij : (i₁, j₁) = (i₂, j₂) := congrArg Prod.fst h
    have hi : i₁ = i₂ := congrArg Prod.fst hij
    have hj : j₁ = j₂ := congrArg Prod.snd hij
    have hrest : (fun t : Fin m ↦ b₁ (j₁.succAbove t)) =
        fun t : Fin m ↦ b₂ (j₂.succAbove t) := congrArg Prod.snd h
    ext s
    rcases eq_or_ne s j₁ with rfl | hs
    · have hsp₁ := Classical.choose_spec (Classical.choose_spec hex₁)
      have hsp₂ := Classical.choose_spec (Classical.choose_spec hex₂)
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hsp₁.1.ne
      have hts := congrFun hrest t
      calc b₁ j₁ = b₁ i₁ := hsp₁.2.symm
        _ = b₁ (j₁.succAbove t) := by rw [ht]
        _ = b₂ (j₂.succAbove t) := hts
        _ = b₂ (j₁.succAbove t) := by rw [hj]
        _ = b₂ i₁ := by rw [ht]
        _ = b₂ i₂ := by rw [hi]
        _ = b₂ j₂ := hsp₂.2
        _ = b₂ j₁ := by rw [hj]
    · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hs
      have hts := congrFun hrest t
      rw [← ht]
      simpa [hj] using hts

/-- For `1 ≤ k` and odd `n`, `#(Ω_n \ Ω_n'^+) ≤ k ^ 2 * ((n + 1) / 2) ^ (k - 1)`. -/
theorem card_omegaSet_sdiff_omegaPosDistinctSet_le {n k : ℕ} (hodd : Odd n) (hk : 1 ≤ k) :
    (omegaSet n k \ omegaPosDistinctSet n k).card ≤ k ^ 2 * ((n + 1) / 2) ^ (k - 1) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  let S0 : Finset (Fin (m + 1) → ℕ) :=
    (latticeNatTuples n (m + 1)).filter fun b ↦
      (∃ i : Fin (m + 1), b i = 0) ∨ ∃ i j : Fin (m + 1), i < j ∧ b i = b j
  have hsub_img : omegaSet n (m + 1) \ omegaPosDistinctSet n (m + 1) ⊆
      S0.image (latticeScale n (m + 1)) := by
    intro x hx
    rw [Finset.mem_sdiff, mem_omegaPosDistinctSet_iff, mem_omegaDistinctSet_iff] at hx
    obtain ⟨hx_om, hx_not⟩ := hx
    rw [omegaSet_def, Finset.mem_image] at hx_om
    obtain ⟨b, hb, rfl⟩ := hx_om
    refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩
    by_contra hbad
    push Not at hbad
    apply hx_not
    refine ⟨⟨Finset.mem_image_of_mem _ hb, fun i j hij ↦ ?_⟩, fun i ↦ ?_⟩
    · by_contra hne
      have hbij : b i = b j := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hodd.pos
        rw [latticeScale_def, latticeScale_def] at hij
        exact Nat.cast_injective ((div_left_inj₀ hn_pos.ne').mp hij)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hbad.2 i j hlt hbij
      · exact hne rfl
      · exact hbad.2 j i hgt hbij.symm
    · have hi0 : b i ≠ 0 := hbad.1 i
      have hpos : (0 : ℝ) < (b i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hodd.pos
      exact div_pos hpos hn_pos
  let T1 : Finset (Fin (m + 1) → ℕ) :=
    (latticeNatTuples n (m + 1)).filter fun b ↦ ∃ i : Fin (m + 1), b i = 0
  let T2 : Finset (Fin (m + 1) → ℕ) :=
    (latticeNatTuples n (m + 1)).filter fun b ↦ ∃ i j : Fin (m + 1), i < j ∧ b i = b j
  have hS0_sub : S0 ⊆ T1 ∪ T2 := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hb1, h | h⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb1, h⟩)
  have hcard_S0 : S0.card ≤ (m + 1) ^ 2 * ((n + 1) / 2) ^ m := by
    calc S0.card
        ≤ (T1 ∪ T2).card := Finset.card_le_card hS0_sub
      _ ≤ T1.card + T2.card := Finset.card_union_le T1 T2
      _ ≤ (m + 1) * ((n + 1) / 2) ^ m + ((m + 1) * m / 2) * ((n + 1) / 2) ^ m :=
          Nat.add_le_add (card_latticeNatTuples_zero_coord_le hodd)
            (card_latticeNatTuples_repeat_coord_le hodd)
      _ = ((m + 1) + (m + 1) * m / 2) * ((n + 1) / 2) ^ m := by ring
      _ ≤ (m + 1) ^ 2 * ((n + 1) / 2) ^ m := by
          refine Nat.mul_le_mul_right _ ?_
          have hdiv : (m + 1) * m / 2 ≤ (m + 1) * m := Nat.div_le_self _ 2
          have hsq : (m + 1) + (m + 1) * m = (m + 1) ^ 2 := by ring
          omega
  exact (Finset.card_le_card hsub_img).trans ((Finset.card_image_le).trans hcard_S0)

/-- For `1 ≤ k`, odd `n`, and any `I : Set ℝ`,
`#(Ω_n(I) \ Ω_n'^+(I)) ≤ k ^ 2 * ((n + 1) / 2) ^ (k - 1)`. -/
theorem card_omegaSetInterval_sdiff_omegaPosDistinctIntervalSet_le {n k : ℕ}
    (hodd : Odd n) (hk : 1 ≤ k) (I : Set ℝ) :
    (omegaSetInterval n k I \ omegaPosDistinctIntervalSet n k I).card ≤
      k ^ 2 * ((n + 1) / 2) ^ (k - 1) := by
  refine (Finset.card_le_card ?_).trans (card_omegaSet_sdiff_omegaPosDistinctSet_le hodd hk)
  intro x hx
  rw [Finset.mem_sdiff, mem_omegaSetInterval_iff, mem_omegaPosDistinctIntervalSet_iff] at hx
  refine Finset.mem_sdiff.mpr ⟨hx.1.1, fun hxpos ↦ hx.2 ⟨hxpos, hx.1.2⟩⟩

end LatticeSets

/-! ### 2. Symmetric Fractional Part `κ`, Geometric Point `P`, and Slice Partition -/

section KappaAndGeometry

/-- For odd `n` and any `m`, the reduced denominator `n / Nat.gcd m n` is odd. -/
theorem odd_div_gcd {n : ℕ} (hodd : Odd n) (m : ℕ) : Odd (n / Nat.gcd m n) :=
  hodd.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m n))

/-- Symmetric distance to the nearest integer `κ(x) = min({x}, 1 - {x}) ∈ [0, 1 / 2]`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kappa (x : ℝ) : ℝ :=
  if Int.fract x ≤ 1 / 2 then Int.fract x else 1 - Int.fract x

/-- Definitional unfolding of `kappa`. -/
lemma kappa_def (x : ℝ) :
    kappa x = if Int.fract x ≤ 1 / 2 then Int.fract x else 1 - Int.fract x := rfl

/-- `kappa x` is nonnegative. -/
theorem kappa_nonneg (x : ℝ) : 0 ≤ kappa x := by
  rw [kappa_def]
  split_ifs with h
  · exact Int.fract_nonneg x
  · have hlt := Int.fract_lt_one x
    linarith

/-- `kappa x ≤ 1 / 2` for all `x : ℝ`. -/
theorem kappa_le_half (x : ℝ) : kappa x ≤ 1 / 2 := by
  rw [kappa_def]
  split_ifs with h
  · exact h
  · linarith

/-- `kappa x ∈ [0, 1 / 2]`. -/
theorem kappa_mem_Icc (x : ℝ) : kappa x ∈ Set.Icc (0 : ℝ) (1 / 2) :=
  ⟨kappa_nonneg x, kappa_le_half x⟩

/-- Cosine invariance under `κ`: `cos(2π κ(x)) = cos(2π x)`. -/
@[simp]
theorem cos_two_pi_kappa (x : ℝ) :
    Real.cos (2 * Real.pi * kappa x) = Real.cos (2 * Real.pi * x) := by
  have hfract_cos : Real.cos (2 * Real.pi * Int.fract x) = Real.cos (2 * Real.pi * x) := by
    have hx : 2 * Real.pi * x = 2 * Real.pi * Int.fract x + (⌊x⌋ : ℤ) * (2 * Real.pi) := by
      conv_lhs => rw [← Int.fract_add_floor x]
      ring
    rw [hx, Real.cos_add_int_mul_two_pi]
  rw [kappa_def]
  split_ifs
  · exact hfract_cos
  · rw [show 2 * Real.pi * (1 - Int.fract x) = 2 * Real.pi - 2 * Real.pi * Int.fract x by ring,
      Real.cos_two_pi_sub, hfract_cos]

/-- Discrete integer representative `min (a % n) (n - a % n)` of `a : ℕ` modulo `n`. -/
@[expose, nolint defsWithUnderscore] def kappaInt (n a : ℕ) : ℕ :=
  min (a % n) (n - a % n)

/-- Definitional unfolding of `kappaInt`. -/
lemma kappaInt_def (n a : ℕ) : kappaInt n a = min (a % n) (n - a % n) := rfl

/-- For `1 ≤ n`, `2 * kappaInt n a ≤ n`. -/
theorem two_mul_kappaInt_le {n : ℕ} (hn : 1 ≤ n) (a : ℕ) : 2 * kappaInt n a ≤ n := by
  rw [kappaInt_def]
  have hlt : a % n < n := Nat.mod_lt a hn
  omega

/-- For `Odd n`, `2 * kappaInt n a < n`. -/
theorem two_mul_kappaInt_lt_of_odd {n : ℕ} (hodd : Odd n) (a : ℕ) : 2 * kappaInt n a < n := by
  rw [kappaInt_def]
  have hlt : a % n < n := Nat.mod_lt a hodd.pos
  obtain ⟨t, rfl⟩ := hodd
  omega

/-- `kappaInt` invariance under `ZMod n` equality and negation (`1 ≤ n`). -/
theorem kappaInt_eq_iff_zmod {n : ℕ} (hn : 1 ≤ n) (a b : ℕ) :
    kappaInt n a = kappaInt n b ↔
      (a : ZMod n) = (b : ZMod n) ∨ (a : ZMod n) = -(b : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  have ha_lt : a % n < n := Nat.mod_lt a hn
  have hb_lt : b % n < n := Nat.mod_lt b hn
  rw [kappaInt_def, kappaInt_def]
  constructor
  · intro heq
    rcases le_or_gt (a % n) (n - a % n) with ha1 | ha2 <;>
      rcases le_or_gt (b % n) (n - b % n) with hb1 | hb2
    · rw [min_eq_left ha1, min_eq_left hb1] at heq
      left
      exact (ZMod.natCast_eq_natCast_iff a b n).mpr heq
    · rw [min_eq_left ha1, min_eq_right hb2.le] at heq
      right
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      have hdvd : n ∣ a % n + b % n := by
        rw [heq, Nat.sub_add_cancel hb_lt.le]
      exact (Nat.dvd_mod_iff (dvd_refl n)).mp (by
        simpa [Nat.add_mod, Nat.dvd_iff_mod_eq_zero] using hdvd)
    · rw [min_eq_right ha2.le, min_eq_left hb1] at heq
      right
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      have hdvd : n ∣ a % n + b % n := by
        rw [← heq, add_comm, Nat.sub_add_cancel ha_lt.le]
      exact (Nat.dvd_mod_iff (dvd_refl n)).mp (by
        simpa [Nat.add_mod, Nat.dvd_iff_mod_eq_zero] using hdvd)
    · rw [min_eq_right ha2.le, min_eq_right hb2.le] at heq
      left
      have hmod : a % n = b % n := by omega
      exact (ZMod.natCast_eq_natCast_iff a b n).mpr hmod
  · rintro (hz | hz)
    · have hm : a % n = b % n := (ZMod.natCast_eq_natCast_iff a b n).mp hz
      rw [hm]
    · have hsum : ((a + b : ℕ) : ZMod n) = 0 := by
        push_cast
        exact add_eq_zero_iff_eq_neg.mpr hz
      rw [ZMod.natCast_eq_zero_iff] at hsum
      have hmod0 : (a % n + b % n) % n = 0 := by
        rw [← Nat.add_mod]
        exact Nat.mod_eq_zero_of_dvd hsum
      rcases eq_or_ne (a % n) 0 with ha0 | ha0
      · have hb0 : b % n = 0 := by
          rw [ha0, zero_add] at hmod0
          exact (Nat.mod_eq_of_lt hb_lt).symm.trans hmod0
        rw [ha0, hb0]
      · have hbn : a % n + b % n = n := by
          have : a % n + b % n < 2 * n := by omega
          have hpos : 0 < a % n + b % n := by omega
          have hdvd : n ∣ a % n + b % n := Nat.dvd_of_mod_eq_zero hmod0
          obtain ⟨q, hq⟩ := hdvd
          have hq1 : q = 1 := by nlinarith
          rw [hq, hq1, mul_one]
        rw [show b % n = n - a % n by omega, show n - (n - a % n) = a % n by omega, min_comm]

/-- Exact formula `κ(a / n) = kappaInt n a / n` for `1 ≤ n` and `a : ℕ`. -/
theorem kappa_div_eq_kappaInt_div {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    kappa ((a : ℝ) / (n : ℝ)) = (kappaInt n a : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : (a : ℝ) / (n : ℝ) = ((a / n : ℕ) : ℝ) + ((a % n : ℕ) : ℝ) / (n : ℝ) := by
    have hnat : (a : ℝ) = ((a / n : ℕ) : ℝ) * (n : ℝ) + ((a % n : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [mul_comm] using (Nat.div_add_mod a n).symm :
        a = (a / n) * n + a % n)
    rw [hnat, add_div, mul_div_cancel_right₀ _ hn_pos.ne']
  have hmod_lt : a % n < n := Nat.mod_lt a hn
  have hfract_val : Int.fract ((a : ℝ) / (n : ℝ)) = ((a % n : ℕ) : ℝ) / (n : ℝ) := by
    rw [hdiv, Int.fract_natCast_add, Int.fract_eq_self.mpr]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hn_pos]
    exact_mod_cast hmod_lt
  rw [kappa_def, hfract_val, kappaInt_def]
  split_ifs with hle
  · have h2 : 2 * (a % n) ≤ n := by
      have : 2 * ((a % n : ℕ) : ℝ) ≤ (n : ℝ) := by
        linarith [(div_le_iff₀ hn_pos).mp hle]
      exact_mod_cast this
    rw [min_eq_left (by omega)]
  · have h2 : n < 2 * (a % n) := by
      have : (n : ℝ) < 2 * ((a % n : ℕ) : ℝ) := by
        have hlt := lt_of_not_ge hle
        linarith [(lt_div_iff₀ hn_pos).mp hlt]
      exact_mod_cast this
    rw [min_eq_right (by omega), Nat.cast_sub hmod_lt.le, sub_div, div_self hn_pos.ne']

/-- When `Odd n`, `kappa ((a : ℝ) / n) < 1 / 2`. -/
theorem kappa_div_lt_half_of_odd {n : ℕ} (hodd : Odd n) (a : ℕ) :
    kappa ((a : ℝ) / (n : ℝ)) < 1 / 2 := by
  rw [kappa_div_eq_kappaInt_div hodd.pos a]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hodd.pos
  rw [div_lt_iff₀ hn_pos]
  have hlt : (2 * kappaInt n a : ℝ) < (n : ℝ) := by
    exact_mod_cast two_mul_kappaInt_lt_of_odd hodd a
  linarith

/-- For `1 ≤ n`, `kappa ((a : ℝ) / n) = 0 ↔ n ∣ a`. -/
theorem kappa_div_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    kappa ((a : ℝ) / (n : ℝ)) = 0 ↔ n ∣ a := by
  rw [kappa_div_eq_kappaInt_div hn a]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_eq_zero_iff, or_iff_left hn_pos.ne', Nat.cast_eq_zero, kappaInt_def,
    Nat.dvd_iff_mod_eq_zero]
  have hlt : a % n < n := Nat.mod_lt a hn
  omega

/-- The geometric point `P(a, σ, m, n)_i = κ(m * a_{σ(i)} / n)` in `ℝ^k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def geomPoint (n k m : ℕ) (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) : Fin k → ℝ :=
  fun i ↦ kappa ((m : ℝ) * (a (σ i) : ℝ) / (n : ℝ))

/-- Definitional unfolding of `geomPoint`. -/
lemma geomPoint_def (n k m : ℕ) (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    geomPoint n k m a σ i = kappa ((m : ℝ) * (a (σ i) : ℝ) / (n : ℝ)) := rfl

/-- Fraction reduction: `P(a, σ, m, n) = P(a, σ, m₁, n₁)` where `d = gcd m n`, `m = d m₁`,
`n = d n₁`. -/
theorem geomPoint_eq_reduced {n k m : ℕ} (hn : 1 ≤ n) (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    geomPoint n k m a σ =
      geomPoint (n / Nat.gcd m n) k (m / Nat.gcd m n) a σ := by
  let d := Nat.gcd m n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right m hn
  have hdm : d ∣ m := Nat.gcd_dvd_left m n
  have hdn : d ∣ n := Nat.gcd_dvd_right m n
  ext i
  simp only [geomPoint_def]
  congr 1
  have hm_eq : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdm).symm
  have hn_eq : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdn).symm
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [hm_eq, hn_eq]
  field_simp [hd_ne]
  ring

/-- For odd `n` (hence odd `n₁`), `geomPoint n k m a σ ∈ Ω_{n₁}`. -/
theorem geomPoint_mem_omegaSet {n k m : ℕ} (hodd : Odd n) (a : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) :
    geomPoint n k m a σ ∈ omegaSet (n / Nat.gcd m n) k := by
  have hodd_n₁ : Odd (n / Nat.gcd m n) := odd_div_gcd hodd m
  rw [geomPoint_eq_reduced hodd.pos, omegaSet_def, Finset.mem_image]
  refine ⟨fun i ↦ kappaInt (n / Nat.gcd m n) ((m / Nat.gcd m n) * a (σ i)),
    (mem_latticeNatTuples_iff (n / Nat.gcd m n) k _).mpr fun i ↦
      two_mul_kappaInt_lt_of_odd hodd_n₁ _, ?_⟩
  ext i
  rw [latticeScale_def, geomPoint_def, ← Nat.cast_mul, kappa_div_eq_kappaInt_div hodd_n₁.pos]

/-- The good slice `S'(n, k, m)`: tuples in `A_k(n)` with `m ≠ 0` and pairwise incongruent
coordinates `±a_i mod n₁` (`n₁ = n / gcd m n`). -/
@[expose, nolint defsWithUnderscore] def sliceGood (n k m : ℕ) : Finset (Fin k → ℕ) :=
  if m = 0 then ∅
  else (orderedTuples n k).filter fun a ↦
    let n₁ := n / Nat.gcd m n
    ∀ i j : Fin k, i < j →
      (a i : ZMod n₁) ≠ (a j : ZMod n₁) ∧ (a i : ZMod n₁) ≠ -(a j : ZMod n₁)

/-- Definitional unfolding of `sliceGood`. -/
lemma sliceGood_def (n k m : ℕ) :
    sliceGood n k m =
      if m = 0 then ∅
      else (orderedTuples n k).filter fun a ↦
        let n₁ := n / Nat.gcd m n
        ∀ i j : Fin k, i < j →
          (a i : ZMod n₁) ≠ (a j : ZMod n₁) ∧ (a i : ZMod n₁) ≠ -(a j : ZMod n₁) := rfl

/-- Membership characterization for `sliceGood`. -/
@[simp, grind =]
theorem mem_sliceGood_iff (n k m : ℕ) (a : Fin k → ℕ) :
    a ∈ sliceGood n k m ↔
      m ≠ 0 ∧ a ∈ orderedTuples n k ∧
        ∀ i j : Fin k, i < j →
          (a i : ZMod (n / Nat.gcd m n)) ≠ (a j : ZMod (n / Nat.gcd m n)) ∧
          (a i : ZMod (n / Nat.gcd m n)) ≠ -(a j : ZMod (n / Nat.gcd m n)) := by
  rw [sliceGood_def]
  split_ifs with hm
  · simp [hm]
  · simp [hm, and_assoc]

/-- At `m = 0`, `sliceGood n k 0 = ∅`. -/
@[simp]
theorem sliceGood_zero (n k : ℕ) : sliceGood n k 0 = ∅ := by
  simp [sliceGood_def]

/-- When `m₁` is coprime to odd `n₁` and `m₁ ≠ 0`, `S'(n₁, k, m₁) = A_k(n₁)`. -/
theorem sliceGood_eq_orderedTuples_of_coprime {n₁ k m₁ : ℕ} (hodd : Odd n₁) (hm1 : 1 ≤ m₁)
    (hcop : Nat.Coprime m₁ n₁) :
    sliceGood n₁ k m₁ = orderedTuples n₁ k := by
  ext a
  rw [mem_sliceGood_iff]
  constructor
  · exact fun h ↦ h.2.1
  · intro ha
    have hm0 : m₁ ≠ 0 := by omega
    have hdiv : n₁ / Nat.gcd m₁ n₁ = n₁ := by rw [hcop.gcd_eq_one, Nat.div_one]
    refine ⟨hm0, ha, fun i j hij ↦ ?_⟩
    rw [hdiv]
    rw [mem_orderedTuples_iff] at ha
    have hlt : a i < a j := ha.1 hij
    have hi_le : a i ≤ (n₁ - 1) / 2 := (ha.2 i).2
    have hj_le : a j ≤ (n₁ - 1) / 2 := (ha.2 j).2
    have hi_pos : 1 ≤ a i := (ha.2 i).1
    have hj_pos : 1 ≤ a j := (ha.2 j).1
    have h1 : (a i : ZMod n₁) ≠ (a j : ZMod n₁) := by
      intro heq
      have hm := (ZMod.natCast_eq_natCast_iff (a i) (a j) n₁).mp heq
      obtain ⟨t, rfl⟩ := hodd
      have h1_lt : a i < 2 * t + 1 := by omega
      have h2_lt : a j < 2 * t + 1 := by omega
      change a i % (2 * t + 1) = a j % (2 * t + 1) at hm
      rw [Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt h2_lt] at hm
      omega
    have h2 : (a i : ZMod n₁) ≠ -(a j : ZMod n₁) := by
      intro heq
      have hsum : ((a i + a j : ℕ) : ZMod n₁) = 0 := by
        push_cast
        exact add_eq_zero_iff_eq_neg.mpr heq
      rw [ZMod.natCast_eq_zero_iff] at hsum
      obtain ⟨t, rfl⟩ := hodd
      have hsum_lt : a i + a j < 2 * t + 1 := by omega
      have hsum_pos : 0 < a i + a j := by omega
      exact absurd (Nat.le_of_dvd hsum_pos hsum) (by omega)
    exact ⟨h1, h2⟩

/-- The bad slice `S''(n, k, m) = A_k(n) \ S'(n, k, m)`. -/
@[expose, nolint defsWithUnderscore] def sliceBad (n k m : ℕ) : Finset (Fin k → ℕ) :=
  orderedTuples n k \ sliceGood n k m

/-- Definitional unfolding of `sliceBad`. -/
lemma sliceBad_def (n k m : ℕ) :
    sliceBad n k m = orderedTuples n k \ sliceGood n k m := rfl

/-- Membership characterization for `sliceBad`. -/
@[simp, grind =]
theorem mem_sliceBad_iff (n k m : ℕ) (a : Fin k → ℕ) :
    a ∈ sliceBad n k m ↔ a ∈ orderedTuples n k ∧ a ∉ sliceGood n k m :=
  Finset.mem_sdiff

/-- At `m = 0`, `sliceBad n k 0 = orderedTuples n k`. -/
@[simp]
theorem sliceBad_zero (n k : ℕ) : sliceBad n k 0 = orderedTuples n k := by
  simp [sliceBad_def]

/-- Partition cardinality `#S'(n, k, m) + #S''(n, k, m) = #S(n, k, m)`. -/
theorem card_sliceGood_add_card_sliceBad (n k m : ℕ) :
    (sliceGood n k m).card + (sliceBad n k m).card = (sliceSet n k m).card := by
  have hsub : sliceGood n k m ⊆ orderedTuples n k := by
    intro a ha
    exact ((mem_sliceGood_iff n k m a).mp ha).2.1
  rw [sliceBad_def, Finset.card_sdiff_of_subset hsub, add_comm,
    Nat.sub_add_cancel (Finset.card_le_card hsub), sliceSet_def]

/-- The good slice restricted to `I`: `S_I'(n, k, m)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sliceGoodInterval (n k m : ℕ) (I : Set ℝ) : Finset (Fin k → ℕ) :=
  let _ := Classical.decPred (· ∈ I)
  (sliceGood n k m).filter fun a ↦ tauSum n k m a ∈ I

/-- Definitional unfolding of `sliceGoodInterval`. -/
lemma sliceGoodInterval_def (n k m : ℕ) (I : Set ℝ) :
    sliceGoodInterval n k m I =
      let _ := Classical.decPred (· ∈ I)
      (sliceGood n k m).filter fun a ↦ tauSum n k m a ∈ I := rfl

/-- Membership characterization for `sliceGoodInterval`. -/
@[simp, grind =]
theorem mem_sliceGoodInterval_iff (n k m : ℕ) (I : Set ℝ) (a : Fin k → ℕ) :
    a ∈ sliceGoodInterval n k m I ↔ a ∈ sliceGood n k m ∧ tauSum n k m a ∈ I := by
  classical
  simp [sliceGoodInterval_def]

/-- The bad slice restricted to `I`: `S_I''(n, k, m)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sliceBadInterval (n k m : ℕ) (I : Set ℝ) : Finset (Fin k → ℕ) :=
  let _ := Classical.decPred (· ∈ I)
  (sliceBad n k m).filter fun a ↦ tauSum n k m a ∈ I

/-- Definitional unfolding of `sliceBadInterval`. -/
lemma sliceBadInterval_def (n k m : ℕ) (I : Set ℝ) :
    sliceBadInterval n k m I =
      let _ := Classical.decPred (· ∈ I)
      (sliceBad n k m).filter fun a ↦ tauSum n k m a ∈ I := rfl

/-- Membership characterization for `sliceBadInterval`. -/
@[simp, grind =]
theorem mem_sliceBadInterval_iff (n k m : ℕ) (I : Set ℝ) (a : Fin k → ℕ) :
    a ∈ sliceBadInterval n k m I ↔ a ∈ sliceBad n k m ∧ tauSum n k m a ∈ I := by
  classical
  simp [sliceBadInterval_def]

/-- Partition cardinality `#S_I'(n, k, m) + #S_I''(n, k, m) = #S_I(n, k, m)`. -/
theorem card_sliceGoodInterval_add_card_sliceBadInterval (n k m : ℕ) (I : Set ℝ) :
    (sliceGoodInterval n k m I).card + (sliceBadInterval n k m I).card =
      (sliceIntervalSet n k m I).card := by
  classical
  have hsub : sliceGoodInterval n k m I ⊆ sliceIntervalSet n k m I := by
    intro a ha
    rw [mem_sliceGoodInterval_iff, mem_sliceGood_iff] at ha
    exact (mem_sliceIntervalSet_iff n k m I a).mpr ⟨ha.1.2.1, ha.2⟩
  have heq : sliceBadInterval n k m I = sliceIntervalSet n k m I \ sliceGoodInterval n k m I := by
    ext a
    simp only [mem_sliceBadInterval_iff, mem_sliceBad_iff, Finset.mem_sdiff,
      mem_sliceIntervalSet_iff, mem_sliceGoodInterval_iff]
    tauto
  rw [heq, Finset.card_sdiff_of_subset hsub, add_comm,
    Nat.sub_add_cancel (Finset.card_le_card hsub)]

/-- Disjoint union `S'(n, k)` of all good slices over `0 ≤ m < n`. -/
@[expose, nolint defsWithUnderscore] def allSlicesGood (n k : ℕ) : Finset ((Fin k → ℕ) × ℕ) :=
  (allSlices n k).filter fun p ↦ p.1 ∈ sliceGood n k p.2

/-- Definitional unfolding of `allSlicesGood`. -/
lemma allSlicesGood_def (n k : ℕ) :
    allSlicesGood n k = (allSlices n k).filter fun p ↦ p.1 ∈ sliceGood n k p.2 := rfl

/-- Membership characterization for `allSlicesGood`. -/
@[simp, grind =]
theorem mem_allSlicesGood_iff (n k : ℕ) (p : (Fin k → ℕ) × ℕ) :
    p ∈ allSlicesGood n k ↔ p.1 ∈ sliceGood n k p.2 ∧ p.2 < n := by
  simp only [allSlicesGood_def, Finset.mem_filter, allSlices_def, Finset.mem_product,
    Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨((mem_sliceGood_iff n k p.2 p.1).mp h2).2.1,
    h1⟩, h2⟩⟩

/-- `#S'(n, k) = ∑ m ∈ range n, #S'(n, k, m)`. -/
theorem card_allSlicesGood_eq_sum (n k : ℕ) :
    (allSlicesGood n k).card = ∑ m ∈ Finset.range n, (sliceGood n k m).card := by
  have hmaps : ((allSlicesGood n k : Finset _) : Set ((Fin k → ℕ) × ℕ)).MapsTo
      Prod.snd (Finset.range n : Finset ℕ) := by
    intro p hp
    exact Finset.mem_range.mpr ((mem_allSlicesGood_iff n k p).mp hp).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, mem_allSlicesGood_iff] at hp
    exact hp.2 ▸ hp.1.1
  · simp only [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
  · exact ⟨(a, m), Finset.mem_filter.mpr
      ⟨(mem_allSlicesGood_iff n k (a, m)).mpr ⟨ha, Finset.mem_range.mp hm⟩, rfl⟩, rfl⟩

/-- Disjoint union `S''(n, k)` of all bad slices over `0 ≤ m < n`. -/
@[expose, nolint defsWithUnderscore] def allSlicesBad (n k : ℕ) : Finset ((Fin k → ℕ) × ℕ) :=
  allSlices n k \ allSlicesGood n k

/-- Definitional unfolding of `allSlicesBad`. -/
lemma allSlicesBad_def (n k : ℕ) :
    allSlicesBad n k = allSlices n k \ allSlicesGood n k := rfl

/-- Membership characterization for `allSlicesBad`. -/
@[simp, grind =]
theorem mem_allSlicesBad_iff (n k : ℕ) (p : (Fin k → ℕ) × ℕ) :
    p ∈ allSlicesBad n k ↔ p.1 ∈ sliceBad n k p.2 ∧ p.2 < n := by
  simp only [allSlicesBad_def, Finset.mem_sdiff, allSlices_def, Finset.mem_product,
    Finset.mem_range, mem_allSlicesGood_iff, mem_sliceBad_iff]
  tauto

/-- `#S''(n, k) = ∑ m ∈ range n, #S''(n, k, m)`. -/
theorem card_allSlicesBad_eq_sum (n k : ℕ) :
    (allSlicesBad n k).card = ∑ m ∈ Finset.range n, (sliceBad n k m).card := by
  have hmaps : ((allSlicesBad n k : Finset _) : Set ((Fin k → ℕ) × ℕ)).MapsTo
      Prod.snd (Finset.range n : Finset ℕ) := by
    intro p hp
    exact Finset.mem_range.mpr ((mem_allSlicesBad_iff n k p).mp hp).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, mem_allSlicesBad_iff] at hp
    exact hp.2 ▸ hp.1.1
  · simp only [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
  · exact ⟨(a, m), Finset.mem_filter.mpr
      ⟨(mem_allSlicesBad_iff n k (a, m)).mpr ⟨ha, Finset.mem_range.mp hm⟩, rfl⟩, rfl⟩

/-- Partition cardinality `#S'(n, k) + #S''(n, k) = #S(n, k)`. -/
theorem card_allSlicesGood_add_card_allSlicesBad (n k : ℕ) :
    (allSlicesGood n k).card + (allSlicesBad n k).card = (allSlices n k).card := by
  have hsub : allSlicesGood n k ⊆ allSlices n k := Finset.filter_subset _ _
  rw [allSlicesBad_def, Finset.card_sdiff_of_subset hsub, add_comm,
    Nat.sub_add_cancel (Finset.card_le_card hsub)]

/-- Disjoint union `S_I'(n, k)` over `0 ≤ m < n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def allSlicesGoodInterval (n k : ℕ) (I : Set ℝ) : Finset ((Fin k → ℕ) × ℕ) :=
  let _ := Classical.decPred (· ∈ I)
  (allSlicesGood n k).filter fun p ↦ tauSum n k p.2 p.1 ∈ I

/-- Definitional unfolding of `allSlicesGoodInterval`. -/
lemma allSlicesGoodInterval_def (n k : ℕ) (I : Set ℝ) :
    allSlicesGoodInterval n k I =
      let _ := Classical.decPred (· ∈ I)
      (allSlicesGood n k).filter fun p ↦ tauSum n k p.2 p.1 ∈ I := rfl

/-- Membership characterization for `allSlicesGoodInterval`. -/
@[simp, grind =]
theorem mem_allSlicesGoodInterval_iff (n k : ℕ) (I : Set ℝ) (p : (Fin k → ℕ) × ℕ) :
    p ∈ allSlicesGoodInterval n k I ↔
      p.1 ∈ sliceGood n k p.2 ∧ p.2 < n ∧ tauSum n k p.2 p.1 ∈ I := by
  classical
  simp [allSlicesGoodInterval_def, and_assoc]

/-- `#S_I'(n, k) = ∑ m ∈ range n, #S_I'(n, k, m)`. -/
theorem card_allSlicesGoodInterval_eq_sum (n k : ℕ) (I : Set ℝ) :
    (allSlicesGoodInterval n k I).card =
      ∑ m ∈ Finset.range n, (sliceGoodInterval n k m I).card := by
  classical
  have hmaps : ((allSlicesGoodInterval n k I : Finset _) : Set ((Fin k → ℕ) × ℕ)).MapsTo
      Prod.snd (Finset.range n : Finset ℕ) := by
    intro p hp
    simp only [Finset.mem_coe, mem_allSlicesGoodInterval_iff] at hp
    exact Finset.mem_range.mpr hp.2.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, mem_allSlicesGoodInterval_iff] at hp
    exact (mem_sliceGoodInterval_iff n k m I p.1).mpr ⟨hp.2 ▸ hp.1.1, hp.2 ▸ hp.1.2.2⟩
  · simp only [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
  · rw [mem_sliceGoodInterval_iff] at ha
    exact ⟨(a, m), Finset.mem_filter.mpr
      ⟨(mem_allSlicesGoodInterval_iff n k I (a, m)).mpr
        ⟨ha.1, Finset.mem_range.mp hm, ha.2⟩, rfl⟩, rfl⟩

/-- Disjoint union `S_I''(n, k)` over `0 ≤ m < n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def allSlicesBadInterval (n k : ℕ) (I : Set ℝ) : Finset ((Fin k → ℕ) × ℕ) :=
  let _ := Classical.decPred (· ∈ I)
  (allSlicesBad n k).filter fun p ↦ tauSum n k p.2 p.1 ∈ I

/-- Definitional unfolding of `allSlicesBadInterval`. -/
lemma allSlicesBadInterval_def (n k : ℕ) (I : Set ℝ) :
    allSlicesBadInterval n k I =
      let _ := Classical.decPred (· ∈ I)
      (allSlicesBad n k).filter fun p ↦ tauSum n k p.2 p.1 ∈ I := rfl

/-- Membership characterization for `allSlicesBadInterval`. -/
@[simp, grind =]
theorem mem_allSlicesBadInterval_iff (n k : ℕ) (I : Set ℝ) (p : (Fin k → ℕ) × ℕ) :
    p ∈ allSlicesBadInterval n k I ↔
      p.1 ∈ sliceBad n k p.2 ∧ p.2 < n ∧ tauSum n k p.2 p.1 ∈ I := by
  classical
  simp [allSlicesBadInterval_def, and_assoc]

/-- Inclusion bound `#S_I''(n, k) ≤ #S''(n, k)`. -/
theorem card_allSlicesBadInterval_le (n k : ℕ) (I : Set ℝ) :
    (allSlicesBadInterval n k I).card ≤ (allSlicesBad n k).card := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Partition cardinality `#S_I'(n, k) + #S_I''(n, k) = #S_I(n, k)`. -/
theorem card_allSlicesGoodInterval_add_card_allSlicesBadInterval (n k : ℕ) (I : Set ℝ) :
    (allSlicesGoodInterval n k I).card + (allSlicesBadInterval n k I).card =
      (allSlicesIntervalSet n k I).card := by
  classical
  have hsub : allSlicesGoodInterval n k I ⊆ allSlicesIntervalSet n k I := by
    intro p hp
    simp only [mem_allSlicesGoodInterval_iff, mem_sliceGood_iff] at hp
    exact (mem_allSlicesIntervalSet_iff n k I p).mpr ⟨hp.1.2.1, hp.2.1, hp.2.2⟩
  have heq : allSlicesBadInterval n k I =
      allSlicesIntervalSet n k I \ allSlicesGoodInterval n k I := by
    ext p
    simp only [mem_allSlicesBadInterval_iff, mem_sliceBad_iff, Finset.mem_sdiff,
      mem_allSlicesIntervalSet_iff, mem_allSlicesGoodInterval_iff]
    tauto
  rw [heq, Finset.card_sdiff_of_subset hsub, add_comm,
    Nat.sub_add_cancel (Finset.card_le_card hsub)]

/-- Positive-residue good slice `S'^+(n, k, m)`: tuples in `S'(n, k, m)` with no coordinate
divisible by `n₁ = n / gcd m n`. -/
@[expose, nolint defsWithUnderscore] def slicePosGood (n k m : ℕ) : Finset (Fin k → ℕ) :=
  (sliceGood n k m).filter fun a ↦ ∀ i : Fin k, ¬ (n / Nat.gcd m n) ∣ a i

/-- Definitional unfolding of `slicePosGood`. -/
lemma slicePosGood_def (n k m : ℕ) :
    slicePosGood n k m =
      (sliceGood n k m).filter fun a ↦ ∀ i : Fin k, ¬ (n / Nat.gcd m n) ∣ a i := rfl

/-- Membership characterization for `slicePosGood`. -/
@[simp, grind =]
theorem mem_slicePosGood_iff (n k m : ℕ) (a : Fin k → ℕ) :
    a ∈ slicePosGood n k m ↔
      a ∈ sliceGood n k m ∧ ∀ i : Fin k, ¬ (n / Nat.gcd m n) ∣ a i :=
  Finset.mem_filter

/-- Zero-residue good slice `S'^0(n, k, m)`: tuples in `S'(n, k, m)` having a coordinate
divisible by `n₁`. -/
@[expose, nolint defsWithUnderscore] def sliceZeroGood (n k m : ℕ) : Finset (Fin k → ℕ) :=
  sliceGood n k m \ slicePosGood n k m

/-- Definitional unfolding of `sliceZeroGood`. -/
lemma sliceZeroGood_def (n k m : ℕ) :
    sliceZeroGood n k m = sliceGood n k m \ slicePosGood n k m := rfl

/-- Membership characterization for `sliceZeroGood`. -/
@[simp, grind =]
theorem mem_sliceZeroGood_iff (n k m : ℕ) (a : Fin k → ℕ) :
    a ∈ sliceZeroGood n k m ↔
      a ∈ sliceGood n k m ∧ ∃ i : Fin k, (n / Nat.gcd m n) ∣ a i := by
  simp only [sliceZeroGood_def, Finset.mem_sdiff, mem_slicePosGood_iff, not_and, not_forall,
    not_not]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-- Partition `#S'^+(n, k, m) + #S'^0(n, k, m) = #S'(n, k, m)`. -/
theorem card_slicePosGood_add_card_sliceZeroGood (n k m : ℕ) :
    (slicePosGood n k m).card + (sliceZeroGood n k m).card = (sliceGood n k m).card := by
  have hsub : slicePosGood n k m ⊆ sliceGood n k m := Finset.filter_subset _ _
  rw [sliceZeroGood_def, Finset.card_sdiff_of_subset hsub, add_comm,
    Nat.sub_add_cancel (Finset.card_le_card hsub)]

/-- Positive-residue good slice restricted to `I`: `S_I'^+(n, k, m)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def slicePosGoodInterval (n k m : ℕ) (I : Set ℝ) : Finset (Fin k → ℕ) :=
  let _ := Classical.decPred (· ∈ I)
  (slicePosGood n k m).filter fun a ↦ tauSum n k m a ∈ I

/-- Definitional unfolding of `slicePosGoodInterval`. -/
lemma slicePosGoodInterval_def (n k m : ℕ) (I : Set ℝ) :
    slicePosGoodInterval n k m I =
      let _ := Classical.decPred (· ∈ I)
      (slicePosGood n k m).filter fun a ↦ tauSum n k m a ∈ I := rfl

/-- Membership characterization for `slicePosGoodInterval`. -/
@[simp, grind =]
theorem mem_slicePosGoodInterval_iff (n k m : ℕ) (I : Set ℝ) (a : Fin k → ℕ) :
    a ∈ slicePosGoodInterval n k m I ↔ a ∈ slicePosGood n k m ∧ tauSum n k m a ∈ I := by
  classical
  simp [slicePosGoodInterval_def]

/-- Zero-residue good slice restricted to `I`: `S_I'^0(n, k, m)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sliceZeroGoodInterval (n k m : ℕ) (I : Set ℝ) : Finset (Fin k → ℕ) :=
  let _ := Classical.decPred (· ∈ I)
  (sliceZeroGood n k m).filter fun a ↦ tauSum n k m a ∈ I

/-- Definitional unfolding of `sliceZeroGoodInterval`. -/
lemma sliceZeroGoodInterval_def (n k m : ℕ) (I : Set ℝ) :
    sliceZeroGoodInterval n k m I =
      let _ := Classical.decPred (· ∈ I)
      (sliceZeroGood n k m).filter fun a ↦ tauSum n k m a ∈ I := rfl

/-- Membership characterization for `sliceZeroGoodInterval`. -/
@[simp, grind =]
theorem mem_sliceZeroGoodInterval_iff (n k m : ℕ) (I : Set ℝ) (a : Fin k → ℕ) :
    a ∈ sliceZeroGoodInterval n k m I ↔ a ∈ sliceZeroGood n k m ∧ tauSum n k m a ∈ I := by
  classical
  simp [sliceZeroGoodInterval_def]

/-- Inclusion bound `#S_I'^0(n, k, m) ≤ #S'^0(n, k, m)`. -/
theorem card_sliceZeroGoodInterval_le_card_sliceZeroGood (n k m : ℕ) (I : Set ℝ) :
    (sliceZeroGoodInterval n k m I).card ≤ (sliceZeroGood n k m).card := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Partition `#S_I'^+(n, k, m) + #S_I'^0(n, k, m) = #S_I'(n, k, m)`. -/
theorem card_slicePosGoodInterval_add_card_sliceZeroGoodInterval (n k m : ℕ) (I : Set ℝ) :
    (slicePosGoodInterval n k m I).card + (sliceZeroGoodInterval n k m I).card =
      (sliceGoodInterval n k m I).card := by
  classical
  have hsub : slicePosGoodInterval n k m I ⊆ sliceGoodInterval n k m I := by
    intro a ha
    rw [mem_slicePosGoodInterval_iff, mem_slicePosGood_iff] at ha
    exact (mem_sliceGoodInterval_iff n k m I a).mpr ⟨ha.1.1, ha.2⟩
  have heq : sliceZeroGoodInterval n k m I =
      sliceGoodInterval n k m I \ slicePosGoodInterval n k m I := by
    ext a
    simp only [sliceZeroGoodInterval_def, Finset.mem_filter, mem_sliceZeroGood_iff,
      Finset.mem_sdiff, mem_sliceGoodInterval_iff, mem_slicePosGoodInterval_iff,
      mem_slicePosGood_iff]
    constructor
    · rintro ⟨⟨hg, hex⟩, htau⟩
      refine ⟨⟨hg, htau⟩, fun ⟨⟨_, hno⟩, _⟩ ↦ ?_⟩
      obtain ⟨i, hi⟩ := hex
      exact hno i hi
    · rintro ⟨⟨hg, htau⟩, hnot⟩
      refine ⟨⟨hg, ?_⟩, htau⟩
      by_contra hno
      push Not at hno
      exact hnot ⟨⟨hg, hno⟩, htau⟩
  rw [heq, Finset.card_sdiff_of_subset hsub, add_comm,
    Nat.sub_add_cancel (Finset.card_le_card hsub)]

end KappaAndGeometry

end Papers.arxiv_2303_11822
