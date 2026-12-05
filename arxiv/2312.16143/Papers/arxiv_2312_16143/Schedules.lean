module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2312_16143.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

/-!
# Mini-Batch Sampling Schedules Without and With Replacement

This module defines uniform mini-batch sampling schedules without replacement
(`withoutReplacementSchedules`, `wrExpectation`), uniform order permutations
(`shuffleExpectation`), and independent with-replacement schedules
(`withReplacementSchedules`, `withRepExpectation`), and proves exact inclusion
probabilities and pair-covariance identities for without-replacement mini-batches.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2312_16143

section Schedules

variable {Z : Type*}

/-- The finite set of all ordered sequences of `k` pairwise disjoint mini-batches of size `b`
drawn without replacement from `D`. -/
def withoutReplacementSchedules (D : Finset Z) (k b : ℕ) :
    Finset (Fin k → Finset Z) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k => D.powersetCard b).filter
    fun B => Pairwise (Disjoint on B)

/-- The finite set of all ordered sequences of `k` mini-batches of size `b` drawn with
replacement independently from `D`. -/
def withReplacementSchedules (D : Finset Z) (k b : ℕ) :
    Finset (Fin k → Finset Z) :=
  Fintype.piFinset fun _ : Fin k => D.powersetCard b

/-- Membership characterization for without-replacement mini-batch schedules. -/
theorem mem_withoutReplacementSchedules
    {D : Finset Z} {k b : ℕ} {B : Fin k → Finset Z} :
    B ∈ withoutReplacementSchedules D k b ↔
      (∀ i, B i ⊆ D ∧ (B i).card = b) ∧ Pairwise (Disjoint on B) := by
  classical
  simp [withoutReplacementSchedules]

/-- Membership characterization for with-replacement mini-batch schedules. -/
theorem mem_withReplacementSchedules
    {D : Finset Z} {k b : ℕ} {B : Fin k → Finset Z} :
    B ∈ withReplacementSchedules D k b ↔ ∀ i, B i ⊆ D ∧ (B i).card = b := by
  simp [withReplacementSchedules]

/-- Whenever `k * b ≤ |D|`, at least one without-replacement mini-batch schedule exists. -/
theorem withoutReplacementSchedules_nonempty
    {D : Finset Z} {k b : ℕ} (hkb : k * b ≤ D.card) :
    (withoutReplacementSchedules D k b).Nonempty := by
  classical
  induction k generalizing D with
  | zero =>
    refine ⟨Fin.elim0, mem_withoutReplacementSchedules.mpr ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ k ih =>
    have hb : b ≤ D.card := (Nat.le_mul_of_pos_left b (Nat.succ_pos k)).trans
      (by simpa [Nat.mul_comm] using hkb)
    obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq hb
    have hrem : k * b ≤ (D \ B₀).card := by
      rw [Finset.card_sdiff_of_subset hB₀sub, hB₀card]
      have hk : k * b + b ≤ D.card := by simpa [Nat.succ_mul] using hkb
      omega
    obtain ⟨B', hB'⟩ := ih hrem
    rw [mem_withoutReplacementSchedules] at hB'
    refine ⟨Fin.cons B₀ B', mem_withoutReplacementSchedules.mpr ⟨?_, ?_⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hB₀sub, hB₀card⟩
      | succ j => exact ⟨(hB'.1 j).1.trans Finset.sdiff_subset, (hB'.1 j).2⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j' =>
          exact Finset.disjoint_left.mpr fun x hxB₀ hxBj =>
            (Finset.mem_sdiff.mp ((hB'.1 j').1 hxBj)).2 hxB₀
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          exact Finset.disjoint_left.mpr fun x hxBi hxB₀ =>
            (Finset.mem_sdiff.mp ((hB'.1 i').1 hxBi)).2 hxB₀
        | succ j' =>
          exact hB'.2 (fun h => hij (congrArg Fin.succ h))

/-- Whenever `b ≤ |D|`, at least one with-replacement mini-batch schedule exists. -/
theorem withReplacementSchedules_nonempty
    {D : Finset Z} {k b : ℕ} (hkb : b ≤ D.card) :
    (withReplacementSchedules D k b).Nonempty := by
  obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq hkb
  exact ⟨fun _ => B₀, mem_withReplacementSchedules.mpr fun _ => ⟨hB₀sub, hB₀card⟩⟩

/-- Uniform expectation over without-replacement mini-batch schedules of `k` batches of size `b`. -/
def wrExpectation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (F : (Fin k → Finset Z) → V) : V :=
  empAvg (withoutReplacementSchedules D k b) F

/-- Defining formula for `wrExpectation`. -/
theorem wrExpectation_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (F : (Fin k → Finset Z) → V) :
    wrExpectation D k b F = empAvg (withoutReplacementSchedules D k b) F := rfl

/-- Uniform expectation over all `k!` permutations of a fixed tuple of `k` batches. -/
def shuffleExpectation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℕ) (F : Equiv.Perm (Fin k) → V) : V :=
  (Nat.factorial k : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin k), F σ

/-- Defining formula for `shuffleExpectation`. -/
theorem shuffleExpectation_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℕ) (F : Equiv.Perm (Fin k) → V) :
    shuffleExpectation k F = (Nat.factorial k : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin k), F σ := rfl

/-- Uniform expectation over independent with-replacement mini-batch schedules of `k` batches
of size `b`. -/
def withRepExpectation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (F : (Fin k → Finset Z) → V) : V :=
  empAvg (withReplacementSchedules D k b) F

/-- Defining formula for `withRepExpectation`. -/
theorem withRepExpectation_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (F : (Fin k → Finset Z) → V) :
    withRepExpectation D k b F = empAvg (withReplacementSchedules D k b) F := rfl

/-- Without-replacement expectation of a constant equals that constant when schedules exist. -/
theorem wrExpectation_const {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : Finset Z} {k b : ℕ} (hkb : k * b ≤ D.card) (c : V) :
    wrExpectation D k b (fun _ => c) = c :=
  empAvg_const _ (withoutReplacementSchedules_nonempty hkb) c

/-- Additivity of without-replacement expectation. -/
theorem wrExpectation_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (F G : (Fin k → Finset Z) → V) :
    wrExpectation D k b (fun B => F B + G B) = wrExpectation D k b F + wrExpectation D k b G :=
  empAvg_add _ F G

/-- Without-replacement expectation distributes over subtraction. -/
theorem wrExpectation_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (F G : (Fin k → Finset Z) → V) :
    wrExpectation D k b (fun B => F B - G B) = wrExpectation D k b F - wrExpectation D k b G :=
  empAvg_sub _ F G

/-- Scalar homogeneity of without-replacement expectation. -/
theorem wrExpectation_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (a : ℝ) (F : (Fin k → Finset Z) → V) :
    wrExpectation D k b (fun B => a • F B) = a • wrExpectation D k b F :=
  empAvg_smul _ a F

/-- Linear maps commute with without-replacement expectation. -/
theorem wrExpectation_linear_apply {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (T : V →ₗ[ℝ] W) (D : Finset Z) (k b : ℕ) (F : (Fin k → Finset Z) → V) :
    T (wrExpectation D k b F) = wrExpectation D k b (fun B => T (F B)) :=
  empAvg_linear_apply T _ F

/-- Permuting batch indices leaves the uniform without-replacement expectation unchanged. -/
theorem wrExpectation_perm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Finset Z) (k b : ℕ) (π : Equiv.Perm (Fin k)) (F : (Fin k → Finset Z) → V) :
    wrExpectation D k b (fun B => F (B ∘ π)) = wrExpectation D k b F := by
  classical
  simp only [wrExpectation, empAvg_def]
  congr 1
  refine Finset.sum_bij (fun B _ => B ∘ π) ?_ ?_ ?_ fun _ _ => rfl
  · intro B hB
    rw [mem_withoutReplacementSchedules] at hB ⊢
    exact ⟨fun i => hB.1 (π i), fun i j hij => hB.2 (π.injective.ne hij)⟩
  · intro B₁ _ B₂ _ h
    ext i z
    have h' := congr_fun h (π.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h'
    rw [h']
  · intro B hB
    refine ⟨B ∘ π.symm, ?_, ?_⟩
    · rw [mem_withoutReplacementSchedules] at hB ⊢
      exact ⟨fun i => hB.1 (π.symm i), fun i j hij => hB.2 (π.symm.injective.ne hij)⟩
    · ext i z
      simp

private def mapSchedulePerm (σ : Equiv.Perm Z) {k : ℕ} (B : Fin k → Finset Z) :
    Fin k → Finset Z :=
  fun i => (B i).map σ.toEmbedding

private theorem mapSchedulePerm_mem_wr {σ : Equiv.Perm Z} {D : Finset Z}
    (hσD : D.map σ.toEmbedding = D) {k b : ℕ} {B : Fin k → Finset Z}
    (hB : B ∈ withoutReplacementSchedules D k b) :
    mapSchedulePerm σ B ∈ withoutReplacementSchedules D k b := by
  rw [mem_withoutReplacementSchedules] at hB ⊢
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [← hσD]
    exact Finset.map_subset_map.mpr (hB.1 i).1
  · simp [mapSchedulePerm, (hB.1 i).2]
  · intro i j hij
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
      simp only [mapSchedulePerm, Finset.mem_map, Equiv.coe_toEmbedding] at hx₁ hx₂
      rcases hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases hx₂ with ⟨y₂, hy₂, hy⟩
      have h12 : y₂ = y₁ := σ.injective hy
      exact Finset.disjoint_left.mp (hB.2 hij) hy₁ (h12 ▸ hy₂)

private theorem sum_wr_perm_eq {V : Type*} [AddCommGroup V]
    {D : Finset Z} {k b : ℕ} (σ : Equiv.Perm Z) (hσD : D.map σ.toEmbedding = D)
    (F : (Fin k → Finset Z) → V) :
    ∑ B ∈ withoutReplacementSchedules D k b, F (mapSchedulePerm σ B) =
      ∑ B ∈ withoutReplacementSchedules D k b, F B := by
  refine Finset.sum_bij (fun B _ => mapSchedulePerm σ B)
    (fun _ hB => mapSchedulePerm_mem_wr hσD hB) ?_ ?_ fun _ _ => rfl
  · intro B₁ _ B₂ _ h
    ext i z
    have h' : mapSchedulePerm σ B₁ i = mapSchedulePerm σ B₂ i := congr_fun h i
    have h'' := Finset.ext_iff.mp h' (σ z)
    simpa [mapSchedulePerm] using h''
  · intro B hB
    have hpres : ∀ x, σ x ∈ D ↔ x ∈ D := fun x => by
      have h := Finset.ext_iff.mp hσD (σ x)
      simpa [Finset.mem_map] using h.symm
    have hσinv : D.map σ.symm.toEmbedding = D := by
      ext z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (hpres (σ.symm w)).mp (by simpa using hw)
      · intro hz
        exact ⟨σ z, (hpres z).mpr hz, Equiv.symm_apply_apply σ z⟩
    refine ⟨mapSchedulePerm σ.symm B, mapSchedulePerm_mem_wr hσinv hB, ?_⟩
    ext i z
    simp [mapSchedulePerm]

private theorem map_swap_eq_self [DecidableEq Z] {D : Finset Z} {a c : Z}
    (ha : a ∈ D) (hc : c ∈ D) :
    D.map (Equiv.swap a c).toEmbedding = D := by
  ext z
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨w, hw, rfl⟩
    by_cases h1 : w = a
    · simp [h1, hc]
    · by_cases h2 : w = c
      · simp [h2, ha]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hw]
  · intro hz
    refine ⟨Equiv.swap a c z, ?_, Equiv.swap_apply_self _ _ _⟩
    by_cases h1 : z = a
    · simp [h1, hc]
    · by_cases h2 : z = c
      · simp [h2, ha]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hz]

private theorem filter_mem_subset_eq {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : t ⊆ s) : s.filter (· ∈ t) = t := by
  ext x
  exact ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => Finset.mem_filter.mpr ⟨h hx, hx⟩⟩

/-- Single-element inclusion probability: under uniform without-replacement sampling of `k`
disjoint `b`-batches from `D`, every `z ∈ D` belongs to `B i` with probability `b / |D|`. -/
theorem wrExpectation_mem_batch [DecidableEq Z] {D : Finset Z} {k b : ℕ}
    (hD : D.Nonempty) (hkb : k * b ≤ D.card) (i : Fin k) {z : Z} (hz : z ∈ D) :
    wrExpectation D k b (fun B => if z ∈ B i then (1 : ℝ) else 0) = (b : ℝ) / D.card := by
  have hS : (withoutReplacementSchedules D k b).Nonempty :=
    withoutReplacementSchedules_nonempty hkb
  have hS_ne : ((withoutReplacementSchedules D k b).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hD_ne : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.card_ne_zero
  have heq : ∀ w ∈ D,
      (∑ B ∈ withoutReplacementSchedules D k b, (if w ∈ B i then (1 : ℝ) else 0)) =
      ∑ B ∈ withoutReplacementSchedules D k b, (if z ∈ B i then (1 : ℝ) else 0) := by
    intro w hw
    have hperm := sum_wr_perm_eq (Equiv.swap z w) (map_swap_eq_self hz hw)
      (k := k) (b := b) (fun B => if w ∈ B i then (1 : ℝ) else 0)
    refine hperm.symm.trans ?_
    refine Finset.sum_congr rfl fun B _ => ?_
    simp [mapSchedulePerm]
  have hsum : (D.card : ℝ) *
      (∑ B ∈ withoutReplacementSchedules D k b, (if z ∈ B i then (1 : ℝ) else 0)) =
      (withoutReplacementSchedules D k b).card * b := by
    calc
      (D.card : ℝ) *
          ∑ B ∈ withoutReplacementSchedules D k b, (if z ∈ B i then (1 : ℝ) else 0)
          = ∑ _w ∈ D,
              ∑ B ∈ withoutReplacementSchedules D k b, (if z ∈ B i then (1 : ℝ) else 0) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ w ∈ D,
            ∑ B ∈ withoutReplacementSchedules D k b, (if w ∈ B i then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun w hw => (heq w hw).symm
      _ = ∑ B ∈ withoutReplacementSchedules D k b,
            ∑ w ∈ D, (if w ∈ B i then (1 : ℝ) else 0) :=
            Finset.sum_comm
      _ = ∑ _B ∈ withoutReplacementSchedules D k b, (b : ℝ) := by
            refine Finset.sum_congr rfl fun B hB => ?_
            have hB' := (mem_withoutReplacementSchedules.mp hB).1 i
            have hfilter : (∑ w ∈ D, (if w ∈ B i then (1 : ℝ) else 0)) =
                ((D ∩ B i).card : ℝ) := by
              simp [Finset.sum_ite_mem]
            rw [hfilter, Finset.inter_eq_right.mpr hB'.1, hB'.2]
      _ = (withoutReplacementSchedules D k b).card * b := by simp
  rw [wrExpectation, empAvg_def, smul_eq_mul]
  field_simp
  linarith

/-- Pair inclusion probability: under uniform without-replacement sampling of `k` disjoint
`b`-batches from `D` (`|D| ≥ 2`), for distinct batch indices `i ≠ j` and distinct points
`z₁ ≠ z₂ ∈ D`, the probability of `(z₁ ∈ B i ∧ z₂ ∈ B j)` equals `b² / (|D|(|D| - 1))`. -/
theorem wrExpectation_mem_two_batches [DecidableEq Z] {D : Finset Z} {k b : ℕ}
    (hD2 : 2 ≤ D.card) (hkb : k * b ≤ D.card) {i j : Fin k} (hij : i ≠ j)
    {z₁ z₂ : Z} (hz₁ : z₁ ∈ D) (hz₂ : z₂ ∈ D) (hz12 : z₁ ≠ z₂) :
    wrExpectation D k b (fun B => if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) =
      (b * b : ℝ) / (D.card * (D.card - 1)) := by
  have hS : (withoutReplacementSchedules D k b).Nonempty :=
    withoutReplacementSchedules_nonempty hkb
  have hS_ne : ((withoutReplacementSchedules D k b).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hD_ne : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDm1_ne : ((D.card : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ D.card := by exact_mod_cast hD2
    linarith
  have heq : ∀ w₁ ∈ D, ∀ w₂ ∈ D, w₁ ≠ w₂ →
      (∑ B ∈ withoutReplacementSchedules D k b,
        (if w₁ ∈ B i ∧ w₂ ∈ B j then (1 : ℝ) else 0)) =
      ∑ B ∈ withoutReplacementSchedules D k b,
        (if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) := by
    intro w₁ hw₁ w₂ hw₂ hw12
    let s₁ := Equiv.swap z₁ w₁
    let s₂ := Equiv.swap (s₁ z₂) w₂
    let σ := s₁.trans s₂
    have hs₁D : D.map s₁.toEmbedding = D := map_swap_eq_self hz₁ hw₁
    have hs₁z₂D : s₁ z₂ ∈ D := by
      rw [← hs₁D, Finset.mem_map]
      exact ⟨z₂, hz₂, rfl⟩
    have hs₂D : D.map s₂.toEmbedding = D := map_swap_eq_self hs₁z₂D hw₂
    have hp₁ : ∀ x, s₁ x ∈ D ↔ x ∈ D := fun x => by
      simpa [Finset.mem_map] using (Finset.ext_iff.mp hs₁D (s₁ x)).symm
    have hp₂ : ∀ x, s₂ x ∈ D ↔ x ∈ D := fun x => by
      simpa [Finset.mem_map] using (Finset.ext_iff.mp hs₂D (s₂ x)).symm
    have hσD : D.map σ.toEmbedding = D := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (hp₂ (s₁ a)).mpr ((hp₁ a).mpr ha)
      · intro hx
        refine ⟨s₁.symm (s₂.symm x), ?_, by simp [σ]⟩
        exact (hp₁ _).mp (by simpa using (hp₂ _).mp (by simpa using hx))
    have hσ1 : σ z₁ = w₁ := by
      have hne1 : s₁ z₂ ≠ w₁ := by
        intro h
        apply hz12
        exact (s₁.injective (h.trans (Equiv.swap_apply_left z₁ w₁).symm)).symm
      change s₂ (s₁ z₁) = w₁
      simp only [s₁, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hne1.symm hw12
    have hσ2 : σ z₂ = w₂ := by
      change s₂ (s₁ z₂) = w₂
      exact Equiv.swap_apply_left _ _
    have hperm := sum_wr_perm_eq σ hσD (k := k) (b := b)
      (fun B => if w₁ ∈ B i ∧ w₂ ∈ B j then (1 : ℝ) else 0)
    refine hperm.symm.trans ?_
    refine Finset.sum_congr rfl fun B _ => ?_
    simp [mapSchedulePerm, ← hσ1, ← hσ2]
  have hsum : (D.card : ℝ) * (D.card - 1) *
      (∑ B ∈ withoutReplacementSchedules D k b,
        (if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0)) =
      (withoutReplacementSchedules D k b).card * (b * b) := by
    have hcard_pairs :
        ∑ w₁ ∈ D, ∑ _w₂ ∈ D.erase w₁, (1 : ℝ) = D.card * (D.card - 1) := by
      have h1 : ∀ w₁ ∈ D, (D.erase w₁).card = D.card - 1 :=
        fun w₁ hw₁ => Finset.card_erase_of_mem hw₁
      calc
        ∑ w₁ ∈ D, ∑ _w₂ ∈ D.erase w₁, (1 : ℝ)
            = ∑ w₁ ∈ D, ((D.erase w₁).card : ℝ) := by simp
        _ = ∑ _w₁ ∈ D, ((D.card - 1 : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun w₁ hw₁ => by rw [h1 w₁ hw₁]
        _ = D.card * ((D.card - 1 : ℕ) : ℝ) := by simp
        _ = D.card * ((D.card : ℝ) - 1) := by
              rw [Nat.cast_sub (by omega : 1 ≤ D.card), Nat.cast_one]
    calc
      (D.card : ℝ) * (D.card - 1) *
          ∑ B ∈ withoutReplacementSchedules D k b,
            (if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0)
          = (∑ w₁ ∈ D, ∑ _w₂ ∈ D.erase w₁, (1 : ℝ)) *
              ∑ B ∈ withoutReplacementSchedules D k b,
                (if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) := by
              rw [hcard_pairs]
      _ = ∑ w₁ ∈ D, ∑ _w₂ ∈ D.erase w₁,
              ∑ B ∈ withoutReplacementSchedules D k b,
                (if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_mul]
              simp
      _ = ∑ w₁ ∈ D, ∑ w₂ ∈ D.erase w₁,
              ∑ B ∈ withoutReplacementSchedules D k b,
                (if w₁ ∈ B i ∧ w₂ ∈ B j then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ => ?_
            rw [Finset.mem_erase] at hw₂
            exact (heq w₁ hw₁ w₂ hw₂.2 hw₂.1.symm).symm
      _ = ∑ B ∈ withoutReplacementSchedules D k b,
              ∑ w₁ ∈ D, ∑ w₂ ∈ D.erase w₁,
                (if w₁ ∈ B i ∧ w₂ ∈ B j then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ _B ∈ withoutReplacementSchedules D k b, (b * b : ℝ) := by
            refine Finset.sum_congr rfl fun B hB => ?_
            have hB' := mem_withoutReplacementSchedules.mp hB
            have hdisj := hB'.2 hij
            have h_inner : ∀ w₁ ∈ D,
                (∑ w₂ ∈ D.erase w₁, (if w₁ ∈ B i ∧ w₂ ∈ B j then (1 : ℝ) else 0)) =
                if w₁ ∈ B i then (b : ℝ) else 0 := by
              intro w₁ _
              by_cases hw₁i : w₁ ∈ B i
              · have hw₁j : w₁ ∉ B j := Finset.disjoint_left.mp hdisj hw₁i
                simp only [hw₁i, true_and, ↓reduceIte]
                have hf : D.erase w₁ ∩ B j = B j := by
                  ext x
                  simp only [Finset.mem_inter, Finset.mem_erase]
                  exact ⟨fun h => h.2, fun hx => ⟨⟨fun h => hw₁j (h ▸ hx),
                    (hB'.1 j).1 hx⟩, hx⟩⟩
                have hite : (∑ w₂ ∈ D.erase w₁, (if w₂ ∈ B j then (1 : ℝ) else 0)) =
                    ((D.erase w₁ ∩ B j).card : ℝ) := by
                  simp [Finset.sum_ite_mem]
                rw [hite, hf, (hB'.1 j).2]
              · simp [hw₁i]
            calc
              ∑ w₁ ∈ D, ∑ w₂ ∈ D.erase w₁, (if w₁ ∈ B i ∧ w₂ ∈ B j then (1 : ℝ) else 0)
                  = ∑ w₁ ∈ D, (if w₁ ∈ B i then (b : ℝ) else 0) :=
                    Finset.sum_congr rfl h_inner
              _ = ∑ _w₁ ∈ B i, (b : ℝ) := by
                    rw [← Finset.sum_filter, filter_mem_subset_eq (hB'.1 i).1]
              _ = (b * b : ℝ) := by simp [(hB'.1 i).2]
      _ = (withoutReplacementSchedules D k b).card * (b * b) := by simp
  rw [wrExpectation, empAvg_def, smul_eq_mul]
  field_simp
  linarith

/-- Expectation of a single mini-batch average under without-replacement sampling equals the
full-dataset empirical average. -/
theorem wrExpectation_empAvg_batch {F : Type*} [AddCommGroup F] [Module ℝ F]
    {D : Finset Z} {k b : ℕ} (hb : 1 ≤ b) (hkb : k * b ≤ D.card)
    (i : Fin k) (f : Z → F) :
    wrExpectation D k b (fun B => empAvg (B i) f) = empAvg D f := by
  classical
  have hD : D.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Nat.mul_pos (Fin.pos i) hb) hkb)
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_ne : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.card_ne_zero
  calc
    wrExpectation D k b (fun B => empAvg (B i) f)
        = ((withoutReplacementSchedules D k b).card : ℝ)⁻¹ •
            ∑ B ∈ withoutReplacementSchedules D k b,
              (b : ℝ)⁻¹ • ∑ z ∈ D, (if z ∈ B i then (1 : ℝ) else 0) • f z := by
          simp only [wrExpectation, empAvg_def]
          refine congrArg (_ • ·) (Finset.sum_congr rfl fun B hB => ?_)
          have hBi := (mem_withoutReplacementSchedules.mp hB).1 i
          rw [hBi.2]
          refine congrArg (_ • ·) ?_
          simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter,
            filter_mem_subset_eq hBi.1]
    _ = ∑ z ∈ D,
          ((b : ℝ)⁻¹ *
            wrExpectation D k b (fun B => if z ∈ B i then (1 : ℝ) else 0)) • f z := by
          rw [Finset.smul_sum]
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hconst : ∑ B ∈ withoutReplacementSchedules D k b,
              ((↑(#(withoutReplacementSchedules D k b)))⁻¹ * (↑b)⁻¹ *
                (if z ∈ B i then (1 : ℝ) else 0)) • f z =
              ((↑b)⁻¹ * ((↑(#(withoutReplacementSchedules D k b)))⁻¹ *
                ∑ B ∈ withoutReplacementSchedules D k b,
                  (if z ∈ B i then (1 : ℝ) else 0))) • f z := by
            rw [← Finset.sum_smul]
            congr 1
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => ?_
            ring
          simpa only [wrExpectation, empAvg_def, smul_eq_mul, mul_ite, mul_one, mul_zero] using
            hconst
    _ = ∑ z ∈ D, (D.card : ℝ)⁻¹ • f z := by
          refine Finset.sum_congr rfl fun z hz => ?_
          rw [wrExpectation_mem_batch hD hkb i hz]
          congr 1
          field_simp
    _ = empAvg D f := by simp [empAvg_def, Finset.smul_sum]

/-- Exact covariance identity for a bilinear form evaluated on two distinct without-replacement
mini-batches `B i` and `B j` (`i ≠ j`):
`E[⟪A (g(B j)), g(B i)⟫] - ⟪A (g(D)), g(D)⟫ = -(n - 1)⁻¹ E_{z ∈ D}[⟪A (g(z) - g(D)), g(z) - g(D)⟫]`.
This exact identity holds for every batch size `b ≥ 1`, including `b = 1`! -/
theorem wrExpectation_two_batches_inner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Finset Z} {k b : ℕ} (hD2 : 2 ≤ D.card) (hb : 1 ≤ b) (hkb : k * b ≤ D.card)
    {i j : Fin k} (hij : i ≠ j) (A : E →L[ℝ] E) (u v : Z → E) :
    wrExpectation D k b (fun B => ⟪A (empAvg (B j) u), empAvg (B i) v⟫) -
        ⟪A (empAvg D u), empAvg D v⟫ =
      -(D.card - 1 : ℝ)⁻¹ * empCovWeighted D A u v := by
  classical
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_ne : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDm1_ne : ((D.card : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ D.card := by exact_mod_cast hD2
    linarith
  have hS : (withoutReplacementSchedules D k b).Nonempty :=
    withoutReplacementSchedules_nonempty hkb
  have hS_ne : ((withoutReplacementSchedules D k b).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hS.card_ne_zero
  have h_expand : ∀ B ∈ withoutReplacementSchedules D k b,
      ⟪A (empAvg (B j) u), empAvg (B i) v⟫ =
      (b * b : ℝ)⁻¹ * ∑ z₂ ∈ D, ∑ z₁ ∈ D,
        (if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) * ⟪A (u z₂), v z₁⟫ := by
    intro B hB
    have hBi := (mem_withoutReplacementSchedules.mp hB).1 i
    have hBj := (mem_withoutReplacementSchedules.mp hB).1 j
    simp only [empAvg_def, hBi.2, hBj.2, map_smul, map_sum, real_inner_smul_left,
      real_inner_smul_right, inner_sum, sum_inner]
    have hsplit : ∑ z₂ ∈ D, ∑ z₁ ∈ D,
        (if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) * ⟪A (u z₂), v z₁⟫ =
        ∑ z₂ ∈ B j, ∑ z₁ ∈ B i, ⟪A (u z₂), v z₁⟫ := by
      have h1 : ∀ z₂ ∈ D,
          (∑ z₁ ∈ D, (if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) * ⟪A (u z₂), v z₁⟫) =
          if z₂ ∈ B j then ∑ z₁ ∈ B i, ⟪A (u z₂), v z₁⟫ else 0 := by
        intro z₂ _
        by_cases hz₂ : z₂ ∈ B j
        · simp only [hz₂, and_true, ↓reduceIte, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
            filter_mem_subset_eq hBi.1]
        · simp [hz₂]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, filter_mem_subset_eq hBj.1]
    rw [hsplit, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    ring
  have hwr_sum :
      wrExpectation D k b (fun B => ⟪A (empAvg (B j) u), empAvg (B i) v⟫) =
      (b * b : ℝ)⁻¹ * ∑ z₂ ∈ D, ∑ z₁ ∈ D,
        wrExpectation D k b (fun B => if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) *
          ⟪A (u z₂), v z₁⟫ := by
    let S := withoutReplacementSchedules D k b
    rw [wrExpectation, empAvg_def, smul_eq_mul]
    calc
      (S.card : ℝ)⁻¹ * ∑ B ∈ S, ⟪A (empAvg (B j) u), empAvg (B i) v⟫
          = (S.card : ℝ)⁻¹ * ∑ B ∈ S, (b * b : ℝ)⁻¹ * ∑ z₂ ∈ D, ∑ z₁ ∈ D,
              (if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) * ⟪A (u z₂), v z₁⟫ := by
            rw [Finset.sum_congr rfl h_expand]
      _ = (b * b : ℝ)⁻¹ * ∑ B ∈ S, ∑ z₂ ∈ D, ∑ z₁ ∈ D,
              (S.card : ℝ)⁻¹ * ((if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) *
                ⟪A (u z₂), v z₁⟫) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ =>
              Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun z₁ _ => ?_
            ring
      _ = (b * b : ℝ)⁻¹ * ∑ z₂ ∈ D, ∑ z₁ ∈ D, ∑ B ∈ S,
              (S.card : ℝ)⁻¹ * ((if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) *
                ⟪A (u z₂), v z₁⟫) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_comm
      _ = (b * b : ℝ)⁻¹ * ∑ z₂ ∈ D, ∑ z₁ ∈ D,
            wrExpectation D k b (fun B => if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) *
              ⟪A (u z₂), v z₁⟫ := by
            congr 1
            refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun z₁ _ => ?_
            simp_rw [wrExpectation, empAvg_def, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun B _ => ?_
            ring
  rw [hwr_sum]
  have hcoeff : ∀ z₂ ∈ D, ∀ z₁ ∈ D,
      (b * b : ℝ)⁻¹ *
        (wrExpectation D k b (fun B => if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) *
          ⟪A (u z₂), v z₁⟫) =
      (if z₁ = z₂ then 0 else (D.card * (D.card - 1) : ℝ)⁻¹) * ⟪A (u z₂), v z₁⟫ := by
    intro z₂ hz₂ z₁ hz₁
    by_cases h12 : z₁ = z₂
    · subst h12
      have h0 :
          wrExpectation D k b (fun B => if z₁ ∈ B i ∧ z₁ ∈ B j then (1 : ℝ) else 0) = 0 := by
        simp only [wrExpectation, empAvg_def, smul_eq_mul]
        have : ∀ B ∈ withoutReplacementSchedules D k b,
            (if z₁ ∈ B i ∧ z₁ ∈ B j then (1 : ℝ) else 0) = 0 := by
          intro B hB
          have hdisj := (mem_withoutReplacementSchedules.mp hB).2 hij
          exact ite_eq_right_iff.mpr fun h => (Finset.disjoint_left.mp hdisj h.1 h.2).elim
        rw [Finset.sum_congr rfl this, Finset.sum_const_zero, mul_zero]
      simp [h0]
    · simp only [h12, ↓reduceIte]
      rw [wrExpectation_mem_two_batches hD2 hkb hij hz₁ hz₂ h12]
      field_simp
  have hsum_terms :
      (b * b : ℝ)⁻¹ * ∑ z₂ ∈ D, ∑ z₁ ∈ D,
        wrExpectation D k b (fun B => if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) *
          ⟪A (u z₂), v z₁⟫ =
      (D.card * (D.card - 1) : ℝ)⁻¹ *
        ((∑ z₂ ∈ D, ∑ z₁ ∈ D, ⟪A (u z₂), v z₁⟫) - ∑ z ∈ D, ⟪A (u z), v z⟫) := by
    rw [Finset.mul_sum]
    have hsplit : ∀ z₂ ∈ D,
        (∑ z₁ ∈ D, (if z₁ = z₂ then 0 else (D.card * (D.card - 1) : ℝ)⁻¹) * ⟪A (u z₂), v z₁⟫) =
        (D.card * (D.card - 1) : ℝ)⁻¹ *
          ((∑ z₁ ∈ D, ⟪A (u z₂), v z₁⟫) - ⟪A (u z₂), v z₂⟫) := by
      intro z₂ hz₂
      have hsub := Finset.add_sum_erase D (fun z₁ => ⟪A (u z₂), v z₁⟫) hz₂
      have heq1 :
          ∑ z₁ ∈ D, (if z₁ = z₂ then 0 else (D.card * (D.card - 1) : ℝ)⁻¹) * ⟪A (u z₂), v z₁⟫ =
          (D.card * (D.card - 1) : ℝ)⁻¹ * ∑ z₁ ∈ D.erase z₂, ⟪A (u z₂), v z₁⟫ := by
        rw [← Finset.add_sum_erase D _ hz₂]
        simp only [↓reduceIte, zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₁ hz₁ => ?_
        have hne := (Finset.mem_erase.mp hz₁).1
        simp [hne]
      rw [heq1, ← hsub]
      ring
    calc
      ∑ z₂ ∈ D, (b * b : ℝ)⁻¹ * ∑ z₁ ∈ D,
          wrExpectation D k b (fun B => if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) *
            ⟪A (u z₂), v z₁⟫
          = ∑ z₂ ∈ D, ∑ z₁ ∈ D, (b * b : ℝ)⁻¹ *
              (wrExpectation D k b (fun B => if z₁ ∈ B i ∧ z₂ ∈ B j then (1 : ℝ) else 0) *
                ⟪A (u z₂), v z₁⟫) := by
            refine Finset.sum_congr rfl fun z₂ _ => Finset.mul_sum ..
      _ = ∑ z₂ ∈ D, ∑ z₁ ∈ D,
            (if z₁ = z₂ then 0 else (D.card * (D.card - 1) : ℝ)⁻¹) * ⟪A (u z₂), v z₁⟫ :=
            Finset.sum_congr rfl fun z₂ hz₂ =>
              Finset.sum_congr rfl fun z₁ hz₁ => hcoeff z₂ hz₂ z₁ hz₁
      _ = ∑ z₂ ∈ D, (D.card * (D.card - 1) : ℝ)⁻¹ *
              ((∑ z₁ ∈ D, ⟪A (u z₂), v z₁⟫) - ⟪A (u z₂), v z₂⟫) :=
            Finset.sum_congr rfl hsplit
      _ = (D.card * (D.card - 1) : ℝ)⁻¹ *
              ((∑ z₂ ∈ D, ∑ z₁ ∈ D, ⟪A (u z₂), v z₁⟫) - ∑ z ∈ D, ⟪A (u z), v z⟫) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hsum_terms]
  have hmean : ∑ z₂ ∈ D, ∑ z₁ ∈ D, ⟪A (u z₂), v z₁⟫ =
      (D.card : ℝ) * (D.card : ℝ) * ⟪A (empAvg D u), empAvg D v⟫ := by
    simp only [empAvg_def, map_smul, map_sum, real_inner_smul_left, real_inner_smul_right,
      inner_sum, sum_inner]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    field_simp
  have hcov : empCovWeighted D A u v =
      (D.card : ℝ)⁻¹ * ∑ z ∈ D, ⟪A (u z), v z⟫ - ⟪A (empAvg D u), empAvg D v⟫ := by
    have h1 : ∑ z ∈ D, ⟪A (u z), empAvg D v⟫ =
        (D.card : ℝ) * ⟪A (empAvg D u), empAvg D v⟫ := by
      simp only [empAvg_def, map_smul, map_sum, real_inner_smul_left, real_inner_smul_right,
        sum_inner]
      rw [← Finset.mul_sum]
      field_simp
    have h2 : ∑ z ∈ D, ⟪A (empAvg D u), v z⟫ =
        (D.card : ℝ) * ⟪A (empAvg D u), empAvg D v⟫ := by
      simp only [empAvg_def, map_smul, map_sum, real_inner_smul_left, real_inner_smul_right,
        inner_sum]
      field_simp
    rw [empCovWeighted_def, empAvg_def, smul_eq_mul]
    simp_rw [map_sub, inner_sub_left, inner_sub_right]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      h1, h2, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  rw [hmean, hcov]
  field_simp
  ring

end Schedules

end Papers.arxiv_2312_16143
