module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.SkProbSpace
public import TauCeti.Combinatorics.NoncrossingPartition.Comap

import Mathlib.Data.Finset.Max

/-!
# Noncrossing Partition Interval Reduction and Extension Definition

Interval-block decomposition of noncrossing partitions on `Fin n` and the recursive definition
of the operator-valued multiplicative extension `ncExtension`.

## Main declarations

- `ncSkipEmb`, `ncBlockEmb`, `ncFirstStart`, `ncFirstBlock`, `ncFirstReduce`: leftmost
  interval-block decomposition of a noncrossing partition on `Fin (n + 1)`.
- `ncExtension`, `ncStepIdx`, `ncStepWord`: inductive noncrossing multiplicative extension
  $\mathcal{M}_\xi$.
- `ncExtension_zero`, `ncExtension_top`, `ncExtension_eq_stepWord`, `ncExtension_cast`,
  `ncExtension_congr_lt`.

## Source correspondence

Foundational interval-block extraction for Definition-Proposition `\label{NotationNC}` of
`arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))
local notation3 "NCFin " n:arg => NoncrossingPartition (univ : Finset (Fin n))

section NcPartitionAux

open scoped SkGroupAlgStar

/-- Order embedding `Fin (n - m) ↪o Fin n` omitting an interval `[i, i + m)`. -/
def ncSkipEmb {n i m : ℕ} (hm : i + m ≤ n) : Fin (n - m) ↪o Fin n :=
  OrderEmbedding.ofMapLEIff
    (fun r ↦ if r.val < i then ⟨r.val, by omega⟩ else ⟨r.val + m, by omega⟩) fun {r₁ r₂} ↦ by
      change (if r₁.val < i then (⟨r₁.val, by omega⟩ : Fin n) else ⟨r₁.val + m, by omega⟩).val ≤
        (if r₂.val < i then (⟨r₂.val, by omega⟩ : Fin n) else ⟨r₂.val + m, by omega⟩).val ↔
        r₁.val ≤ r₂.val
      split_ifs <;> simp only <;> omega

theorem ncSkipEmb_val {n i m : ℕ} (hm : i + m ≤ n) (r : Fin (n - m)) :
    (ncSkipEmb hm r).val = if r.val < i then r.val else r.val + m := by
  rw [ncSkipEmb]
  change (if r.val < i then (⟨r.val, by omega⟩ : Fin n) else ⟨r.val + m, by omega⟩).val = _
  split_ifs <;> rfl

theorem mem_range_ncSkipEmb_iff {n i m : ℕ} (hm : i + m ≤ n) (z : Fin n) :
    z ∈ Set.range (ncSkipEmb hm) ↔ z.val < i ∨ i + m ≤ z.val := by
  refine ⟨fun ⟨r, hr⟩ ↦ by subst hr; rw [ncSkipEmb_val]; split_ifs <;> omega, fun h ↦ h.elim
    (fun hz ↦ ⟨⟨z.val, by omega⟩, Fin.ext (by rw [ncSkipEmb_val]; simp [hz])⟩) fun hz ↦
    ⟨⟨z.val - m, by omega⟩, Fin.ext (by
      rw [ncSkipEmb_val]; simp only [show ¬ z.val - m < i by omega, ↓reduceIte]; omega)⟩⟩

/-- Order embedding `Fin m ↪o Fin n` onto the contiguous interval `[i, i + m)`. -/
def ncBlockEmb {n : ℕ} (i m : ℕ) (hm : i + m ≤ n) : Fin m ↪o Fin n where
  toFun t := ⟨i + t.val, by omega⟩
  inj' _ _ h := Fin.ext (by simp only [Fin.ext_iff] at h; omega)
  map_rel_iff' {t₁ t₂} := by change i + t₁.val ≤ i + t₂.val ↔ t₁.val ≤ t₂.val; omega

theorem ncBlockEmb_val {n : ℕ} (i m : ℕ) (hm : i + m ≤ n) (t : Fin m) :
    (ncBlockEmb i m hm t).val = i + t.val := by rw [ncBlockEmb]; rfl

/-- Predicate stating that `B : Finset (Fin n)` is order-convex (an interval). -/
def IsNcIntervalBlock {n : ℕ} (B : Finset (Fin n)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ z : Fin n, x < z → z < y → z ∈ B

theorem isNcIntervalBlock_iff {n : ℕ} (B : Finset (Fin n)) :
    IsNcIntervalBlock B ↔ ∀ x ∈ B, ∀ y ∈ B, ∀ z : Fin n, x < z → z < y → z ∈ B := by
  rw [IsNcIntervalBlock]

private lemma mem_isNcIntervalBlock_iff {n : ℕ} {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBint : IsNcIntervalBlock B) :
    (B.min' hBne).val + B.card ≤ n ∧
      ∀ z : Fin n, z ∈ B ↔
        (B.min' hBne).val ≤ z.val ∧ z.val < (B.min' hBne).val + B.card := by
  set a := B.min' hBne; set b := B.max' hBne
  have hIcc : B = Finset.Icc a b := by
    ext z; refine ⟨fun hz ↦ Finset.mem_Icc.2 ⟨B.min'_le z hz, B.le_max' z hz⟩, fun hz ↦ ?_⟩
    obtain ⟨haz, hzb⟩ := Finset.mem_Icc.1 hz
    rcases haz.eq_or_lt with rfl | h1; · exact B.min'_mem hBne
    rcases hzb.eq_or_lt with rfl | h2; · exact B.max'_mem hBne
    exact hBint a (B.min'_mem hBne) b (B.max'_mem hBne) z h1 h2
  have hcard : B.card = b.val + 1 - a.val := by
    rw [hIcc, ← Finset.card_image_of_injective _ Fin.val_injective,
      show (Finset.Icc a b).image Fin.val = Finset.Icc a.val b.val by
        ext k; simp only [Finset.mem_image, Finset.mem_Icc]
        exact ⟨fun ⟨z, h, hk⟩ ↦ hk ▸ h, fun h ↦ ⟨⟨k, lt_of_le_of_lt h.2 b.isLt⟩, h, rfl⟩⟩,
      Nat.card_Icc]
  have hab : a.val ≤ b.val := B.min'_le b (B.max'_mem hBne)
  refine ⟨by omega, fun z ↦ ?_⟩
  rw [hcard]; conv_lhs => rw [hIcc]
  rw [Finset.mem_Icc, show a ≤ z ↔ a.val ≤ z.val from Iff.rfl,
    show z ≤ b ↔ z.val ≤ b.val from Iff.rfl]; omega

/-- Set of starting indices of interval blocks of a noncrossing partition `ξ`. -/
noncomputable def ncIntervalStarts {n : ℕ} (ξ : NCFin n) : Finset (Fin n) := by
  classical exact univ.filter fun i ↦ (∀ x ∈ ξ.1.part i, i ≤ x) ∧ IsNcIntervalBlock (ξ.1.part i)

theorem mem_ncIntervalStarts_iff {n : ℕ} (ξ : NCFin n) (i : Fin n) :
    i ∈ ncIntervalStarts ξ ↔ (∀ x ∈ ξ.1.part i, i ≤ x) ∧ IsNcIntervalBlock (ξ.1.part i) := by
  classical rw [ncIntervalStarts, mem_filter]; simp only [mem_univ, true_and]

theorem ncIntervalStarts_nonempty {n : ℕ} (hn : 0 < n) (ξ : NCFin n) :
    (ncIntervalStarts ξ).Nonempty := by
  obtain ⟨B, hB, hint⟩ := ξ.2.exists_interval_mem_parts ⟨⟨0, hn⟩, mem_univ _⟩
  have hBne := ξ.1.nonempty_of_mem_parts hB; refine ⟨B.min' hBne, ?_⟩
  classical
  have hpart : ξ.1.part (B.min' hBne) = B := ξ.1.part_eq_of_mem hB (B.min'_mem hBne)
  rw [ncIntervalStarts, mem_filter]
  exact ⟨mem_univ _, by rw [hpart]; exact fun x hx ↦ B.min'_le x hx,
    by rw [hpart]; exact fun x hx y hy z hxz hzy ↦ hint x hx y hy z (mem_univ z) hxz hzy⟩

/-- Minimal starting index of an interval block of `ξ`. -/
noncomputable def ncFirstStart {n : ℕ} (hn : 0 < n) (ξ : NCFin n) : Fin n :=
  (ncIntervalStarts ξ).min' (ncIntervalStarts_nonempty hn ξ)

theorem ncFirstStart_def {n : ℕ} (hn : 0 < n) (ξ : NCFin n) :
    ncFirstStart hn ξ = (ncIntervalStarts ξ).min' (ncIntervalStarts_nonempty hn ξ) := by
  rw [ncFirstStart]

/-- Leftmost interval block of `ξ` (the block starting at `ncFirstStart hn ξ`). -/
noncomputable def ncFirstBlock {n : ℕ} (hn : 0 < n) (ξ : NCFin n) : Finset (Fin n) :=
  ξ.1.part (ncFirstStart hn ξ)

theorem ncFirstBlock_def {n : ℕ} (hn : 0 < n) (ξ : NCFin n) :
    ncFirstBlock hn ξ = ξ.1.part (ncFirstStart hn ξ) := by
  rw [ncFirstBlock]

theorem ncFirstBlock_mem {n : ℕ} (hn : 0 < n) (ξ : NCFin n) : ncFirstBlock hn ξ ∈ ξ.1.parts := by
  rw [ncFirstBlock]; exact ξ.1.part_mem.2 (mem_univ _)

theorem ncFirstBlock_bounds {n : ℕ} (hn : 0 < n) (ξ : NCFin n) :
    (ncFirstStart hn ξ).val + (ncFirstBlock hn ξ).card ≤ n ∧
      ∀ z : Fin n, z ∈ ncFirstBlock hn ξ ↔
        (ncFirstStart hn ξ).val ≤ z.val ∧
          z.val < (ncFirstStart hn ξ).val + (ncFirstBlock hn ξ).card := by
  classical
  have hspec :=
    (mem_filter.1 ((ncIntervalStarts ξ).min'_mem (ncIntervalStarts_nonempty hn ξ))).2
  have hmin : ncFirstStart hn ξ =
      (ncFirstBlock hn ξ).min' (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem hn ξ)) :=
    le_antisymm (Finset.le_min' _ _ _ hspec.1)
      (Finset.min'_le _ _ (ξ.1.mem_part_self.2 (mem_univ _)))
  have hblk :=
    mem_isNcIntervalBlock_iff (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem hn ξ)) hspec.2
  rw [← hmin] at hblk
  exact hblk

theorem ncFirstBlock_add_le {n : ℕ} (hn : 0 < n) (ξ : NCFin n) :
    (ncFirstStart hn ξ).val + (ncFirstBlock hn ξ).card ≤ n := (ncFirstBlock_bounds hn ξ).1

theorem ncFirstBlock_image_skipEmb {n : ℕ} (hn : 0 < n) (ξ : NCFin n) :
    (univ : Finset (Fin (n - (ncFirstBlock hn ξ).card))).image
        (ncSkipEmb (ncFirstBlock_add_le hn ξ)) = univ \ ncFirstBlock hn ξ := by
  ext z; simp only [mem_image, mem_univ, true_and, mem_sdiff]
  have hmem := (ncFirstBlock_bounds hn ξ).2 z
  have hrng := mem_range_ncSkipEmb_iff (ncFirstBlock_add_le hn ξ) z
  simp only [Set.mem_range] at hrng; rw [hrng, hmem]; omega

theorem ncBlockEmb_eq_orderEmbOfFin {n : ℕ} (hn : 0 < n) (ξ : NCFin n) :
    ⇑(ncBlockEmb (ncFirstStart hn ξ).val (ncFirstBlock hn ξ).card (ncFirstBlock_add_le hn ξ)) =
      ⇑((ncFirstBlock hn ξ).orderEmbOfFin rfl) :=
  orderEmbOfFin_unique rfl (fun t ↦ ((ncFirstBlock_bounds hn ξ).2 _).2
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left t.isLt _⟩) (ncBlockEmb _ _ _).strictMono

/-- Noncrossing partition obtained by removing `ncFirstBlock hn ξ` and shifting indices. -/
noncomputable def ncFirstReduce {n : ℕ} (hn : 0 < n) (ξ : NCFin n) :
    NCFin (n - (ncFirstBlock hn ξ).card) := by
  classical
  let P := (ξ.1.restrict (subset_univ _)).copy (ncFirstBlock_image_skipEmb hn ξ).symm
  have hPnc : P.IsNoncrossing := Finpartition.isNoncrossing_iff.2 fun B hB C hC ↦ by
    rw [Finpartition.copy_parts] at hB hC
    exact Finpartition.isNoncrossing_iff.1 (ξ.2.restrict _) B hB C hC
  exact NoncrossingPartition.comap
    ((ncSkipEmb (ncFirstBlock_add_le hn ξ)).strictMono.monotone.monotoneOn _) ⟨P, hPnc⟩

theorem ncFirstReduce_parts_image {n : ℕ} (hn : 0 < n) (ξ : NCFin n) :
    (ncFirstReduce hn ξ).1.parts.image (Finset.image (ncSkipEmb (ncFirstBlock_add_le hn ξ))) =
      ξ.1.parts.erase (ncFirstBlock hn ξ) := by
  classical
  have hsdiff : (ξ.1.restrict (subset_univ (univ \ ncFirstBlock hn ξ))).parts =
      ξ.1.parts.erase (ncFirstBlock hn ξ) := by
    ext C; simp only [Finpartition.parts_restrict, mem_erase, mem_image]
    refine ⟨fun ⟨hCne, D, hD, hDC⟩ ↦ ?_, fun ⟨hCB, hC⟩ ↦ ⟨ξ.1.ne_bot hC, C, hC,
      inter_eq_left.2 fun x hx ↦ mem_sdiff.2 ⟨mem_univ x,
        Finset.disjoint_left.1 (ξ.1.disjoint hC (ncFirstBlock_mem hn ξ) hCB) hx⟩⟩⟩
    subst hDC; rcases eq_or_ne D (ncFirstBlock hn ξ) with rfl | hDB; · simp at hCne
    have hi : D ∩ (univ \ ncFirstBlock hn ξ) = D := inter_eq_left.2 fun x hx ↦
      mem_sdiff.2 ⟨mem_univ x,
        Finset.disjoint_left.1 (ξ.1.disjoint hD (ncFirstBlock_mem hn ξ) hDB) hx⟩
    exact ⟨hi.symm ▸ hDB, hi.symm ▸ hD⟩
  rw [ncFirstReduce, NoncrossingPartition.coe_comap, Finpartition.parts_comap, image_image]
  change (((ξ.1.restrict (subset_univ _)).copy
        (ncFirstBlock_image_skipEmb hn ξ).symm).parts.image
      fun D ↦ (univ.filter fun r ↦ ncSkipEmb (ncFirstBlock_add_le hn ξ) r ∈ D).image
        (ncSkipEmb (ncFirstBlock_add_le hn ξ))) = _
  rw [image_congr (fun _ hD ↦ Finpartition.image_filter_mem_of_mem_parts hD), Finset.image_id',
    Finpartition.copy_parts, hsdiff]

theorem mem_parts_ncFirstReduce_iff {n : ℕ} (hn : 0 < n) (ξ : NCFin n)
    {C : Finset (Fin (n - (ncFirstBlock hn ξ).card))} :
    C ∈ (ncFirstReduce hn ξ).1.parts ↔
      C.image (ncSkipEmb (ncFirstBlock_add_le hn ξ)) ∈ ξ.1.parts.erase (ncFirstBlock hn ξ) := by
  rw [← ncFirstReduce_parts_image hn ξ, mem_image]
  exact ⟨fun hC ↦ ⟨C, hC, rfl⟩,
    fun ⟨D, hD, hDC⟩ ↦ (Finset.image_injective (ncSkipEmb _).injective hDC) ▸ hD⟩

theorem ncFirstBlock_card_eq_iff {n : ℕ} (hn : 0 < n) (ξ : NCFin n) :
    (ncFirstBlock hn ξ).card = n ↔ ξ = ⊤ := by
  refine ⟨fun hc ↦ ?_, fun h ↦ by subst h; simp [ncFirstBlock]⟩
  have hBu : ncFirstBlock hn ξ = univ :=
    Finset.eq_of_subset_of_card_le (subset_univ _) (by simp [hc])
  have hmem := ncFirstBlock_mem hn ξ; rw [hBu] at hmem
  exact Subtype.ext (Finpartition.eq_top_of_mem_parts hmem)

theorem ncFirstStart_bot {n : ℕ} : ncFirstStart (Nat.succ_pos n) (⊥ : NCFin (n + 1)) = 0 := by
  classical
  refine le_antisymm (Finset.min'_le _ 0 ?_) (Fin.zero_le _)
  rw [ncIntervalStarts, mem_filter]
  refine ⟨mem_univ 0, fun x hx ↦ ?_, fun x hx y hy z hxz hzy ↦ ?_⟩
  · simp only [NoncrossingPartition.coe_bot, mem_univ, Finpartition.part_bot, mem_singleton] at hx
    exact hx ▸ le_rfl
  · simp only [NoncrossingPartition.coe_bot, mem_univ, Finpartition.part_bot,
      mem_singleton] at hx hy; subst hx hy; exact absurd (hxz.trans hzy) (lt_irrefl _)

theorem ncFirstBlock_bot {n : ℕ} :
    ncFirstBlock (Nat.succ_pos n) (⊥ : NCFin (n + 1)) = {0} := by
  rw [ncFirstBlock, ncFirstStart_bot, NoncrossingPartition.coe_bot,
    Finpartition.part_bot (mem_univ 0)]

theorem ncFirstReduce_bot {n : ℕ} :
    ncFirstReduce (Nat.succ_pos n) (⊥ : NCFin (n + 1)) = ⊥ := by
  refine Subtype.ext (Finpartition.eq_bot_iff_forall_card_eq_one.2 fun C hC ↦ ?_)
  obtain ⟨_, -, hi⟩ := Finpartition.mem_bot_iff.1
    (mem_erase.1 ((mem_parts_ncFirstReduce_iff (Nat.succ_pos n) ⊥).1 hC)).2
  rw [← Finset.card_image_of_injective C
    (ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos n) ⊥)).injective, ← hi, card_singleton]

/-- Cast congruence for `Fin m → A`-indexed maps. -/
theorem congrArg_M_cast {k m₁ m₂ : ℕ} {A : Type*} (M : ∀ m : ℕ, (Fin m → A) → SkAlg k)
    (hm : m₁ = m₂) {f : Fin m₁ → A} {g : Fin m₂ → A}
    (hfg : ∀ t : Fin m₁, f t = g (Fin.cast hm t)) : M m₁ f = M m₂ g := by
  subst hm; exact congrArg (M m₁) (funext hfg)

variable {k : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]

/-- Operator-valued multiplicative extension $\mathcal{M}_\xi$ of $(\mathcal{M}_n)_{n \ge 1}$ along
$\xi \in \mathrm{NC}(n)$. -/
noncomputable def ncExtension (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ n : ℕ, (Fin n → A) → SkAlg k) : ∀ {n : ℕ}, NCFin n → (Fin n → A) → SkAlg k
  | 0, _, _ => 1
  | n + 1, ξ, a =>
    let i := ncFirstStart (Nat.succ_pos n) ξ
    let m := (ncFirstBlock (Nat.succ_pos n) ξ).card
    if hm : m = n + 1 then M (n + 1) a
    else
      have hm_le : i.val + m ≤ n + 1 := ncFirstBlock_add_le (Nat.succ_pos n) ξ
      let bVal := M m (a ∘ ncBlockEmb i.val m hm_le); let e := ncSkipEmb hm_le
      have hm_lt : m < n + 1 := lt_of_le_of_ne
        ((ncFirstBlock (Nat.succ_pos n) ξ).card_le_univ.trans_eq (Fintype.card_fin _)) hm
      let idx : Fin (n + 1 - m) := ⟨i.val - 1, by omega⟩
      let a' := if 0 < i.val then Function.update (a ∘ e) idx (a (e idx) * incl bVal)
        else Function.update (a ∘ e) idx (incl bVal * a (e idx))
      ncExtension incl M (ncFirstReduce (Nat.succ_pos n) ξ) a'
termination_by n => n
decreasing_by
  exact Nat.sub_lt (Nat.succ_pos n)
    (Finset.card_pos.2 (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem (Nat.succ_pos n) ξ)))

@[simp] theorem ncExtension_zero (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ n : ℕ, (Fin n → A) → SkAlg k) (ξ : NCFin 0) (a : Fin 0 → A) :
    ncExtension incl M ξ a = 1 := by rw [ncExtension]

@[simp] theorem ncExtension_top {n : ℕ} (hn : 0 < n) (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) (a : Fin n → A) :
    ncExtension incl M (⊤ : NCFin n) a = M n a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [ncExtension]; simp [(ncFirstBlock_card_eq_iff (Nat.succ_pos m) ⊤).2 rfl]

/-- Target index in `Fin (n + 1 - |B|)` updated when contracting `ncFirstBlock` of `ξ ≠ ⊤`. -/
noncomputable def ncStepIdx {n : ℕ} {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤) :
    Fin (n + 1 - (ncFirstBlock (Nat.succ_pos n) ξ).card) :=
  ⟨(ncFirstStart (Nat.succ_pos n) ξ).val - 1, by
    have := ncFirstBlock_add_le (Nat.succ_pos n) ξ
    have := lt_of_le_of_ne
      ((ncFirstBlock (Nat.succ_pos n) ξ).card_le_univ.trans_eq (Fintype.card_fin _))
      ((ncFirstBlock_card_eq_iff (Nat.succ_pos n) ξ).not.2 hξ); omega⟩

theorem ncStepIdx_val {n : ℕ} {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤) :
    (ncStepIdx hξ).val = (ncFirstStart (Nat.succ_pos n) ξ).val - 1 := by
  rw [ncStepIdx]

/-- Reduced tuple produced by one contraction step of `ncExtension`. -/
noncomputable def ncStepWord {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤)
    (a : Fin (n + 1) → A) : Fin (n + 1 - (ncFirstBlock (Nat.succ_pos n) ξ).card) → A :=
  let i := ncFirstStart (Nat.succ_pos n) ξ
  let m := (ncFirstBlock (Nat.succ_pos n) ξ).card
  let hm_le := ncFirstBlock_add_le (Nat.succ_pos n) ξ; let e := ncSkipEmb hm_le
  let bVal := M m (a ∘ ncBlockEmb i.val m hm_le)
  if 0 < i.val then Function.update (a ∘ e) (ncStepIdx hξ) (a (e (ncStepIdx hξ)) * incl bVal)
  else Function.update (a ∘ e) (ncStepIdx hξ) (incl bVal * a (e (ncStepIdx hξ)))

theorem ncStepWord_def {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤) (a : Fin (n + 1) → A) :
    ncStepWord incl M hξ a =
      let i := ncFirstStart (Nat.succ_pos n) ξ
      let m := (ncFirstBlock (Nat.succ_pos n) ξ).card
      let hm_le := ncFirstBlock_add_le (Nat.succ_pos n) ξ; let e := ncSkipEmb hm_le
      let bVal := M m (a ∘ ncBlockEmb i.val m hm_le)
      if 0 < i.val then Function.update (a ∘ e) (ncStepIdx hξ) (a (e (ncStepIdx hξ)) * incl bVal)
      else Function.update (a ∘ e) (ncStepIdx hξ) (incl bVal * a (e (ncStepIdx hξ))) := by
  rw [ncStepWord]

theorem ncExtension_eq_stepWord {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤) (a : Fin (n + 1) → A) :
    ncExtension incl M ξ a =
      ncExtension incl M (ncFirstReduce (Nat.succ_pos n) ξ) (ncStepWord incl M hξ a) := by
  rw [ncExtension]; simp only [(ncFirstBlock_card_eq_iff (Nat.succ_pos n) ξ).not.2 hξ, ↓reduceDIte]
  rw [ncStepWord_def]; rfl

theorem ncStepWord_apply_of_ne {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤) (a : Fin (n + 1) → A)
    {r : Fin (n + 1 - (ncFirstBlock (Nat.succ_pos n) ξ).card)} (hr : r ≠ ncStepIdx hξ) :
    ncStepWord incl M hξ a r = a (ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos n) ξ) r) := by
  rw [ncStepWord_def]; dsimp only; split_ifs <;> rw [Function.update_of_ne hr, Function.comp_apply]

theorem ncStepWord_apply_idx {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤) (a : Fin (n + 1) → A) :
    ncStepWord incl M hξ a (ncStepIdx hξ) =
      let i := ncFirstStart (Nat.succ_pos n) ξ
      let m := (ncFirstBlock (Nat.succ_pos n) ξ).card
      let hm_le := ncFirstBlock_add_le (Nat.succ_pos n) ξ; let e := ncSkipEmb hm_le
      let bVal := M m (a ∘ ncBlockEmb i.val m hm_le)
      if 0 < i.val then a (e (ncStepIdx hξ)) * incl bVal else incl bVal * a (e (ncStepIdx hξ)) := by
  rw [ncStepWord_def]; dsimp only
  by_cases hi : 0 < (ncFirstStart (Nat.succ_pos n) ξ).val
  · rw [ite_eq_left hi, ite_eq_left hi, Function.update_self]
  · rw [ite_eq_right hi, ite_eq_right hi, Function.update_self]

theorem ncStepWord_update_idx {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤)
    (a : Fin (n + 1) → A) (v : A) :
    Function.update (ncStepWord incl M hξ a) (ncStepIdx hξ) v =
      Function.update (a ∘ ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos n) ξ))
        (ncStepIdx hξ) v := by
  rw [ncStepWord_def]; dsimp only; split_ifs <;> rw [Function.update_idem]

theorem ncStepWord_update_in {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤) {p : Fin (n + 1)}
    (hp : (ncFirstStart (Nat.succ_pos n) ξ).val ≤ p.val ∧
      p.val < (ncFirstStart (Nat.succ_pos n) ξ).val + (ncFirstBlock (Nat.succ_pos n) ξ).card)
    (a : Fin (n + 1) → A) (v : A) :
    ncStepWord incl M hξ (Function.update a p v) =
      let i := ncFirstStart (Nat.succ_pos n) ξ
      let m := (ncFirstBlock (Nat.succ_pos n) ξ).card
      let hm_le := ncFirstBlock_add_le (Nat.succ_pos n) ξ; let e := ncSkipEmb hm_le
      let b' := M m (Function.update (a ∘ ncBlockEmb i.val m hm_le) ⟨p.val - i.val, by omega⟩ v)
      if 0 < i.val then Function.update (a ∘ e) (ncStepIdx hξ) (a (e (ncStepIdx hξ)) * incl b')
      else Function.update (a ∘ e) (ncStepIdx hξ) (incl b' * a (e (ncStepIdx hξ))) := by
  rw [ncStepWord_def]; dsimp only
  set i := ncFirstStart (Nat.succ_pos n) ξ; set m := (ncFirstBlock (Nat.succ_pos n) ξ).card
  set hm_le := ncFirstBlock_add_le (Nat.succ_pos n) ξ; set e := ncSkipEmb hm_le
  have hb : Function.update a p v ∘ ncBlockEmb i.val m hm_le =
      Function.update (a ∘ ncBlockEmb i.val m hm_le) ⟨p.val - i.val, by omega⟩ v :=
    funext fun t ↦ by
      by_cases ht : t = ⟨p.val - i.val, by omega⟩
      · subst ht; simp [show ncBlockEmb i.val m hm_le ⟨p.val - i.val, by omega⟩ = p from
          Fin.ext (by rw [ncBlockEmb_val]; change i.val + (p.val - i.val) = p.val; omega)]
      · simp [ht, show ncBlockEmb i.val m hm_le t ≠ p from fun h ↦ ht (Fin.ext (by
          have hv := congrArg Fin.val h; rw [ncBlockEmb_val] at hv
          change t.val = p.val - i.val; omega))]
  have he : Function.update a p v ∘ e = a ∘ e := funext fun r ↦ by
    simp [show e r ≠ p from fun h ↦ by have := (mem_range_ncSkipEmb_iff hm_le p).1 ⟨r, h⟩; omega]
  rw [hb, he, Function.update_of_ne (fun h ↦ by
    have := (mem_range_ncSkipEmb_iff hm_le p).1 ⟨ncStepIdx hξ, h⟩; omega)]

theorem ncStepWord_update_out {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤) {p : Fin (n + 1)}
    {q : Fin (n + 1 - (ncFirstBlock (Nat.succ_pos n) ξ).card)}
    (hqp : ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos n) ξ) q = p)
    (hp : p.val < (ncFirstStart (Nat.succ_pos n) ξ).val ∨
      (ncFirstStart (Nat.succ_pos n) ξ).val + (ncFirstBlock (Nat.succ_pos n) ξ).card ≤ p.val)
    (a : Fin (n + 1) → A) (v : A) :
    ncStepWord incl M hξ (Function.update a p v) =
      let i := ncFirstStart (Nat.succ_pos n) ξ
      let m := (ncFirstBlock (Nat.succ_pos n) ξ).card
      let hm_le := ncFirstBlock_add_le (Nat.succ_pos n) ξ; let e := ncSkipEmb hm_le
      let bVal := M m (a ∘ ncBlockEmb i.val m hm_le)
      if q = ncStepIdx hξ then
        if 0 < i.val then Function.update (a ∘ e) (ncStepIdx hξ) (v * incl bVal)
        else Function.update (a ∘ e) (ncStepIdx hξ) (incl bVal * v)
      else Function.update (ncStepWord incl M hξ a) q v := by
  rw [ncStepWord_def]; dsimp only
  have hb : Function.update a p v ∘ ncBlockEmb (ncFirstStart (Nat.succ_pos n) ξ).val
      (ncFirstBlock (Nat.succ_pos n) ξ).card (ncFirstBlock_add_le (Nat.succ_pos n) ξ) =
      a ∘ ncBlockEmb (ncFirstStart (Nat.succ_pos n) ξ).val
        (ncFirstBlock (Nat.succ_pos n) ξ).card
        (ncFirstBlock_add_le (Nat.succ_pos n) ξ) := funext fun t ↦ by
    simp [show ncBlockEmb (ncFirstStart (Nat.succ_pos n) ξ).val
        (ncFirstBlock (Nat.succ_pos n) ξ).card
        (ncFirstBlock_add_le (Nat.succ_pos n) ξ) t ≠ p from fun h ↦ by
      have := congrArg Fin.val h; rw [ncBlockEmb_val] at this; omega]
  have he : Function.update a p v ∘ ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos n) ξ) =
      Function.update (a ∘ ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos n) ξ)) q v :=
    funext fun r ↦ by
      by_cases hr : r = q
      · subst hr; rw [Function.comp_apply, hqp, Function.update_self, Function.update_self]
      · rw [Function.comp_apply, Function.update_of_ne (fun h ↦ hr ((ncSkipEmb _).injective
          (h.trans hqp.symm))), Function.update_of_ne hr, Function.comp_apply]
  rw [hb, he]
  by_cases hqi : q = ncStepIdx hξ
  · subst hqi; rw [ite_eq_left rfl, hqp, Function.update_self]
    by_cases hi : 0 < (ncFirstStart (Nat.succ_pos n) ξ).val
    · rw [ite_eq_left hi, ite_eq_left hi, Function.update_idem]
    · rw [ite_eq_right hi, ite_eq_right hi, Function.update_idem]
  · rw [ite_eq_right hqi, ncStepWord_def]; dsimp only
    rw [Function.update_of_ne (fun h ↦ hqi ((ncSkipEmb _).injective (hqp.trans h.symm)))]
    by_cases hi : 0 < (ncFirstStart (Nat.succ_pos n) ξ).val
    · rw [ite_eq_left hi, ite_eq_left hi, Function.update_comm hqi]
    · rw [ite_eq_right hi, ite_eq_right hi, Function.update_comm hqi]

/-- Cast invariance of `ncExtension` along an equality of sizes. -/
theorem ncExtension_cast {d n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) (hd : d = n) {ξ : NCFin d} {ξ' : NCFin n}
    (hξ : ∀ C, C ∈ ξ.1.parts ↔ C.image (Fin.cast hd) ∈ ξ'.1.parts)
    {a : Fin d → A} {a' : Fin n → A} (ha : ∀ j : Fin n, a (Fin.cast hd.symm j) = a' j) :
    ncExtension incl M ξ a = ncExtension incl M ξ' a' := by
  subst hd
  obtain rfl : ξ = ξ' := Subtype.ext (Finpartition.ext (Finset.ext fun C ↦ by simpa using hξ C))
  exact congrArg (ncExtension incl M ξ) (funext ha)

/-- `ncExtension` depends only on `M m` for `0 < m < n` when `ξ ≠ ⊤`. -/
theorem ncExtension_congr_lt {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M₁ M₂ : ∀ m : ℕ, (Fin m → A) → SkAlg k) {ξ : NCFin n}
    (hM : ∀ m, 0 < m → m < n → M₁ m = M₂ m) (hξ : n = 0 ∨ ξ ≠ ⊤) (a : Fin n → A) :
    ncExtension incl M₁ ξ a = ncExtension incl M₂ ξ a := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases n with _ | n; · rw [ncExtension_zero, ncExtension_zero]
  have hξ' : ξ ≠ ⊤ := hξ.resolve_left (Nat.succ_ne_zero n)
  rw [ncExtension_eq_stepWord incl M₁ hξ', ncExtension_eq_stepWord incl M₂ hξ']
  have hm_pos : 0 < (ncFirstBlock (Nat.succ_pos n) ξ).card :=
    Finset.card_pos.2 (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem _ ξ))
  have hm_lt : n + 1 - (ncFirstBlock (Nat.succ_pos n) ξ).card < n + 1 :=
    Nat.sub_lt (Nat.succ_pos n) hm_pos
  have hmn : (ncFirstBlock (Nat.succ_pos n) ξ).card < n + 1 := lt_of_le_of_ne
    ((ncFirstBlock (Nat.succ_pos n) ξ).card_le_univ.trans_eq (Fintype.card_fin _))
    ((ncFirstBlock_card_eq_iff _ ξ).not.2 hξ')
  rw [show ncStepWord incl M₁ hξ' a = ncStepWord incl M₂ hξ' a by
    rw [ncStepWord_def, ncStepWord_def]; dsimp only; rw [hM _ hm_pos hmn]]
  have hred_pos : 0 < n + 1 - (ncFirstBlock (Nat.succ_pos n) ξ).card := by omega
  by_cases hred_top : ncFirstReduce (Nat.succ_pos n) ξ = ⊤
  · rw [hred_top, ncExtension_top hred_pos, ncExtension_top hred_pos, hM _ hred_pos hm_lt]
  · exact ih _ hm_lt (fun r hr0 hr ↦ hM r hr0 (hr.trans hm_lt)) (Or.inr hred_top) _

end NcPartitionAux

end Papers.arxiv_2307_11439
