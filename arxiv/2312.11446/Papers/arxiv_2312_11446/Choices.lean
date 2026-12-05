module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2312_11446.BackgroundBounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choices, Valid Column Support Decomposition, and Dillon–Sali Bounds

This module formalizes Section 2.1 and Equation (1) of Wallace Peaslee, Attila Sali, and Jun Yan,
*An intermediate case of exponential multivalued forbidden matrix configuration*
(`arXiv:2312.11446v1`):

- **Choices and forbidden triple matrices**: `Choice`, `Choice.restrict`, `matI`, `matIc`, `matA1`,
  `matA2`, `Choice.matrixOfTriple`, `Choice.IsGood`, `Choice.IsBad`, `forbTripleVec`, `IsValidCol`,
  `avoidChoiceSet`, `forbChoice`.
- **Choice encoding of `M`**: `avoidSet_targetMR_eq_iUnion`, `forb_targetM_eq_max_forbChoice`, and
  uniqueness of the extremal choice for `r ≥ 3` (`existsUnique_choice_of_isExtremal`).
- **Support decomposition (Lemma 2.3)**: `support01`, `valid01Set`, `valid01Count`,
  `validSupportSet`, `validSupportCount`, `validSupportCount_eq`, `forbChoice_eq_sum`.
- **Dillon–Sali bounds (Equation (1))**: `trivi_lower_upper_bound`.

## Source correspondence

From `mainr_3.tex` (`arXiv:2312.11446v1`):

- Equation (1): `trivi_lower_upper_bound`.
- Section 2.1 & Equations (2)–(3): `Choice`, `Choice.restrict`, `Choice.IsGood`, `Choice.IsBad`,
  `avoidChoiceSet`, `forbChoice`, `forb_targetM_eq_max_forbChoice`,
  `existsUnique_choice_of_isExtremal`.
- Definition 2.2 & Lemma 2.3: `support01`, `IsValidCol`, `valid01Set`, `valid01Count`,
  `validSupportSet`, `validSupportCount`, `validSupportCount_eq`, `forbChoice_eq_sum`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2312_11446

section Choices

private lemma card_triple {V : Type*} [DecidableEq V] {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ({i, j, k} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩

/-- A *choice* on vertex set `V` specifies, for each 3-element subset `s : Finset V` and each
`u ∈ s`, whether the forbidden `(0,1)`-column from the `u`-pair is the one with `0` at `u` and
`1` on `s \ {u}` (`true`) or the one with `1` at `u` and `0` on `s \ {u}` (`false`). -/
@[ext]
structure Choice (V : Type*) where
  /-- `true` forbids `(0 at u, 1 elsewhere)`; `false` forbids `(1 at u, 0 elsewhere)`. -/
  forbidsZeroAt : ∀ (s : Finset V), s.card = 3 → s → Bool

instance (V : Type*) : Nonempty (Choice V) := ⟨⟨fun _ _ _ ↦ false⟩⟩

noncomputable instance (V : Type*) [DecidableEq V] [Fintype V] : Fintype (Choice V) :=
  Fintype.ofEquiv (∀ s : {s : Finset V // s.card = 3}, s.1 → Bool)
    { toFun := fun f ↦ ⟨fun s hs u ↦ f ⟨s, hs⟩ u⟩
      invFun := fun B s u ↦ B.forbidsZeroAt s.1 s.2 u
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Restricting a choice `B` on `V` to a subset `X : Finset V`. -/
@[expose] def Choice.restrict {V : Type*} (B : Choice V) (X : Finset V) : Choice ↥X where
  forbidsZeroAt s hs u :=
    B.forbidsZeroAt (s.map ⟨Subtype.val, Subtype.val_injective⟩) (by simpa using hs)
      ⟨u.1.1, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩

theorem Choice.forbidsZeroAt_congr {V : Type*} (B : Choice V)
    {s₁ s₂ : Finset V} (hs : s₁ = s₂) (h₁ : s₁.card = 3) (h₂ : s₂.card = 3)
    {u₁ : s₁} {u₂ : s₂} (hu : u₁.1 = u₂.1) :
    B.forbidsZeroAt s₁ h₁ u₁ = B.forbidsZeroAt s₂ h₂ u₂ := by
  subst hs; congr 1; exact Subtype.ext hu

/-- Restricting a choice preserves `forbidsZeroAt` via image under subtype inclusion. -/
theorem Choice.restrict_forbidsZeroAt {V : Type*} (B : Choice V) (X : Finset V)
    (s : Finset ↥X) (hs : s.card = 3) (u : s) :
    (B.restrict X).forbidsZeroAt s hs u =
      B.forbidsZeroAt (s.map ⟨Subtype.val, Subtype.val_injective⟩) (by simpa using hs)
        ⟨u.1.1, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩ := rfl

/-- The `3 × 3` identity `(0,1)`-matrix `I`. -/
@[expose] def matI : Matrix (Fin 3) (Fin 3) (Fin 2) :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- The `3 × 3` complement identity `(0,1)`-matrix `I^c`. -/
@[expose] def matIc : Matrix (Fin 3) (Fin 3) (Fin 2) :=
  Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]

/-- The `3 × 3` `(0,1)`-matrix `A₁`. -/
@[expose] def matA1 : Matrix (Fin 3) (Fin 3) (Fin 2) :=
  Matrix.of ![![0, 0, 0], ![1, 0, 1], ![1, 1, 0]]

/-- The `3 × 3` `(0,1)`-matrix `A₂`. -/
@[expose] def matA2 : Matrix (Fin 3) (Fin 3) (Fin 2) :=
  Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 1, 1]]

/-- The `3 × 3` `(0,1)`-matrix `B_{i,j,k}` formed from the three chosen columns in order
`(i, j, k)`. -/
@[expose] def Choice.matrixOfTriple {V : Type*} [DecidableEq V] (B : Choice V) (i j k : V)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Matrix (Fin 3) (Fin 3) (Fin 2) :=
  let s : Finset V := {i, j, k}
  let hs : s.card = 3 := Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩
  let row : Fin 3 → s := ![⟨i, by simp [s]⟩, ⟨j, by simp [s]⟩, ⟨k, by simp [s]⟩]
  fun r c ↦ if B.forbidsZeroAt s hs (row c) then (if r = c then 0 else 1)
    else (if r = c then 1 else 0)

/-- Characterization of `B.matrixOfTriple = matI`. -/
theorem Choice.matrixOfTriple_eq_matI_iff {V : Type*} [DecidableEq V] (B : Choice V)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    B.matrixOfTriple i j k hij hik hjk = matI ↔
      ∀ u : ({i, j, k} : Finset V),
        B.forbidsZeroAt {i, j, k}
          (Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩) u = false := by
  let s : Finset V := {i, j, k}
  let hs : s.card = 3 := Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩
  constructor
  · intro heq ⟨u, hu⟩
    have h0 := congrFun (congrFun heq 0) 0
    have h1 := congrFun (congrFun heq 1) 1
    have h2 := congrFun (congrFun heq 2) 2
    simp only [Choice.matrixOfTriple, matI, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, ↓reduceIte] at h0 h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · cases h : B.forbidsZeroAt s hs ⟨u, by simp [s]⟩
      · rfl
      · simp [h, s] at h0
    · cases h : B.forbidsZeroAt s hs ⟨u, by simp [s]⟩
      · rfl
      · simp [h, s] at h1
    · cases h : B.forbidsZeroAt s hs ⟨u, by simp [s]⟩
      · rfl
      · simp [h, s] at h2
  · intro h; ext r c
    fin_cases c <;> fin_cases r <;>
      simp [Choice.matrixOfTriple, matI, Matrix.of_apply, h]

/-- Characterization of `B.matrixOfTriple = matIc`. -/
theorem Choice.matrixOfTriple_eq_matIc_iff {V : Type*} [DecidableEq V] (B : Choice V)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    B.matrixOfTriple i j k hij hik hjk = matIc ↔
      ∀ u : ({i, j, k} : Finset V),
        B.forbidsZeroAt {i, j, k}
          (Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩) u = true := by
  let s : Finset V := {i, j, k}
  let hs : s.card = 3 := Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩
  constructor
  · intro heq ⟨u, hu⟩
    have h0 := congrFun (congrFun heq 0) 0
    have h1 := congrFun (congrFun heq 1) 1
    have h2 := congrFun (congrFun heq 2) 2
    simp only [Choice.matrixOfTriple, matIc, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, ↓reduceIte] at h0 h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · cases h : B.forbidsZeroAt s hs ⟨u, by simp [s]⟩
      · simp [h, s] at h0
      · rfl
    · cases h : B.forbidsZeroAt s hs ⟨u, by simp [s]⟩
      · simp [h, s] at h1
      · rfl
    · cases h : B.forbidsZeroAt s hs ⟨u, by simp [s]⟩
      · simp [h, s] at h2
      · rfl
  · intro h; ext r c
    fin_cases c <;> fin_cases r <;>
      simp [Choice.matrixOfTriple, matIc, Matrix.of_apply, h]

/-- A choice `B` is *good* if no triple `s` has all `forbidsZeroAt` equal to `false` (`I`) or all
equal to `true` (`I^c`). -/
@[expose] def Choice.IsGood {V : Type*} (B : Choice V) : Prop :=
  ∀ (s : Finset V) (hs : s.card = 3),
    (∃ u : s, B.forbidsZeroAt s hs u = true) ∧ (∃ v : s, B.forbidsZeroAt s hs v = false)

/-- A choice `B` is *bad* if it is not good. -/
@[expose] def Choice.IsBad {V : Type*} (B : Choice V) : Prop := ¬ B.IsGood

/-- Characterization of `Choice.IsGood` in terms of avoiding `matI` and `matIc` on every ordered
triple of distinct vertices. -/
theorem Choice.isGood_iff_ne_matI_matIc {V : Type*} [DecidableEq V] (B : Choice V) :
    B.IsGood ↔
      ∀ (i j k : V) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
        B.matrixOfTriple i j k hij hik hjk ≠ matI ∧
        B.matrixOfTriple i j k hij hik hjk ≠ matIc := by
  constructor
  · intro hgood i j k hij hik hjk
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hgood {i, j, k} (card_triple hij hik hjk)
    exact ⟨fun hI ↦
        Bool.noConfusion (((B.matrixOfTriple_eq_matI_iff hij hik hjk).1 hI u).symm.trans hu),
      fun hIc ↦
        Bool.noConfusion (((B.matrixOfTriple_eq_matIc_iff hij hik hjk).1 hIc v).symm.trans hv)⟩
  · intro hne s hs
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 hs
    obtain ⟨hI, hIc⟩ := hne i j k hij hik hjk
    rw [ne_eq, B.matrixOfTriple_eq_matI_iff hij hik hjk] at hI
    rw [ne_eq, B.matrixOfTriple_eq_matIc_iff hij hik hjk] at hIc
    push Not at hI hIc
    obtain ⟨u, hu⟩ := hI; obtain ⟨v, hv⟩ := hIc
    exact ⟨⟨u, Bool.eq_true_of_not_eq_false hu⟩, ⟨v, Bool.eq_false_of_not_eq_true hv⟩⟩

/-- Restricting a good choice yields a good choice. -/
theorem Choice.IsGood.restrict {V : Type*} {B : Choice V} (hB : B.IsGood) (X : Finset V) :
    (B.restrict X).IsGood := fun s hs ↦ by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ :=
    hB (s.map ⟨Subtype.val, Subtype.val_injective⟩) (by simpa using hs)
  obtain ⟨u', hu', hu_eq⟩ := Finset.mem_map.1 u.2
  obtain ⟨v', hv', hv_eq⟩ := Finset.mem_map.1 v.2
  refine ⟨⟨⟨u', hu'⟩, ?_⟩, ⟨⟨v', hv'⟩, ?_⟩⟩
  · exact (B.forbidsZeroAt_congr rfl _ _ hu_eq).trans hu
  · exact (B.forbidsZeroAt_congr rfl _ _ hv_eq).trans hv

/-- The forbidden `(0,1)`-vector on a 3-subset `s` associated to `u ∈ s` under choice `B`. -/
@[expose] def forbTripleVec {V : Type*} [DecidableEq V] (B : Choice V) (s : Finset V)
    (hs : s.card = 3) (u : s) : s → ℕ :=
  fun v ↦ if B.forbidsZeroAt s hs u then (if v = u then 0 else 1) else (if v = u then 1 else 0)

theorem forbTripleVec_apply {V : Type*} [DecidableEq V] (B : Choice V) (s : Finset V)
    (hs : s.card = 3) (u v : s) :
    forbTripleVec B s hs u v =
      if B.forbidsZeroAt s hs u then (if v = u then 0 else 1) else (if v = u then 1 else 0) :=
  rfl

/-- A column `c : V → Fin r` is *valid* with respect to `B` if on every triple `s`, `c|_s` does
not equal any of the three forbidden vectors of `B` on `s`. -/
@[expose] def IsValidCol {V : Type*} [DecidableEq V] {r : ℕ} (B : Choice V) (c : V → Fin r) :
    Prop :=
  ∀ (s : Finset V) (hs : s.card = 3) (u : s), ∃ v : s, (c v.1).1 ≠ forbTripleVec B s hs u v

instance instDecidableIsValidCol {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (B : Choice V) (c : V → Fin r) : Decidable (IsValidCol B c) :=
  decidable_of_iff
    (∀ s : {s : Finset V // s.card = 3}, ∀ u : s.1, ∃ v : s.1,
      (c v.1).1 ≠ forbTripleVec B s.1 s.2 u v)
    ⟨fun h s hs u ↦ h ⟨s, hs⟩ u, fun h s u ↦ h s.1 s.2 u⟩

/-- A simple `m × n` `r`-matrix belongs to `avoidChoiceSet m n r B` if every column is valid for
`B`. -/
@[expose] def avoidChoiceSet (m n r : ℕ) (B : Choice (Fin m)) :
    Set (Matrix (Fin m) (Fin n) (Fin r)) :=
  {A | IsSimpleMatrix A ∧ ∀ j : Fin n, IsValidCol B fun i ↦ A i j}

/-- The maximum number of columns of an `m`-rowed simple `r`-matrix valid for `B`. -/
@[expose] noncomputable def forbChoice (m r : ℕ) (B : Choice (Fin m)) : ℕ :=
  sSup {n : ℕ | (avoidChoiceSet m n r B).Nonempty}

/-- `forbChoice m r B` equals the number of valid `r`-columns on `Fin m`. -/
theorem forbChoice_eq_card_filter (m r : ℕ) (B : Choice (Fin m)) :
    forbChoice m r B = (Finset.univ.filter fun c : Fin m → Fin r ↦ IsValidCol B c).card := by
  let V := Finset.univ.filter fun c : Fin m → Fin r ↦ IsValidCol B c
  apply le_antisymm
  · refine csSup_le ⟨0, ⟨fun _ j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩⟩ ?_
    rintro n ⟨A, hsimple, hvalid⟩
    calc
      n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
      _ ≤ V.card := Finset.card_le_card_of_injOn (fun j i ↦ A i j)
        (fun j _ ↦ Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvalid j⟩))
        (fun _ _ _ _ h ↦ hsimple h)
  · refine le_csSup ⟨r ^ m, fun _ ⟨_, hs, _⟩ ↦ by simpa using hs.card_le⟩
      ⟨colMatrix V, isSimpleMatrix_colMatrix V, fun j ↦
        (Finset.mem_filter.1 (V.equivFin.symm j).2).2⟩

/-- A matrix avoids `targetMR r hr` iff it belongs to `avoidChoiceSet` for some choice `B`. -/
theorem avoidSet_targetMR_eq_iUnion {m n r : ℕ} (hr : 2 ≤ r) :
    avoidSet m n r (targetMR r hr) = ⋃ B : Choice (Fin m), avoidChoiceSet m n r B := by
  classical
  ext A
  simp only [mem_avoidSet, Set.mem_iUnion, avoidChoiceSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hsimple, hA⟩
    refine ⟨⟨fun s _ u ↦ !decide (∃ j : Fin n, ∀ v : s, (A v.1 j).1 = if v = u then 0 else 1)⟩,
      hsimple, fun j s hs u ↦ ?_⟩
    by_contra hforb; push Not at hforb
    by_cases hb : ∃ j₀ : Fin n, ∀ v : s, (A v.1 j₀).1 = if v = u then 0 else 1
    · obtain ⟨j₀, hj₀⟩ := hb
      have hex : ∃ j₀ : Fin n, ∀ v : s, (A v.1 j₀).1 = if v = u then 0 else 1 := ⟨j₀, hj₀⟩
      have hfalse : (!decide (∃ j₀ : Fin n,
          ∀ v : s, (A v.1 j₀).1 = if v = u then 0 else 1)) = false := by
        simp only [Bool.not_eq_false', decide_eq_true_eq]
        exact hex
      have hval : ∀ v : s, (A v.1 j).1 = if v = u then 1 else 0 := fun v ↦ by
        have hv := hforb v
        rw [forbTripleVec_apply] at hv
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hv
        exact hv
      obtain ⟨i, k, l, hik, hil, hkl, hs_eq⟩ := Finset.card_eq_three.1 hs
      have hmem : ∀ x, x ∈ s ↔ x = i ∨ x = k ∨ x = l := fun x ↦ by
        rw [hs_eq]; simp [Finset.mem_insert, Finset.mem_singleton]
      have hus : u.1 = i ∨ u.1 = k ∨ u.1 = l := (hmem u.1).1 u.2
      have hpair : ∃ a b : Fin m, a ≠ b ∧ a ≠ u.1 ∧ b ≠ u.1 ∧ s = {a, b, u.1} := by
        rcases hus with h1 | h2 | h3
        · refine ⟨k, l, hkl, h1 ▸ hik.symm, h1 ▸ hil.symm, ?_⟩
          ext x; simp only [hmem, h1, Finset.mem_insert, Finset.mem_singleton]; tauto
        · refine ⟨i, l, hil, h2 ▸ hik, h2 ▸ hkl.symm, ?_⟩
          ext x; simp only [hmem, h2, Finset.mem_insert, Finset.mem_singleton]; tauto
        · refine ⟨i, k, hik, h3 ▸ hil, h3 ▸ hkl, ?_⟩
          ext x; simp only [hmem, h3, Finset.mem_insert, Finset.mem_singleton]
      obtain ⟨a, b, hab, hau, hbu, hseq⟩ := hpair
      have ha : a ∈ s := hseq ▸ by simp
      have hb' : b ∈ s := hseq ▸ by simp
      have hjne : j₀ ≠ j := fun heq ↦ by
        have := (hj₀ u).symm.trans (heq ▸ hval u); simp at this
      apply hA
      let ρ : Fin 3 ↪ Fin m := ⟨![a, b, u.1], fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;>
          first
          | rfl
          | exact absurd hxy hab
          | exact absurd hxy hab.symm
          | exact absurd hxy hau
          | exact absurd hxy hau.symm
          | exact absurd hxy hbu
          | exact absurd hxy hbu.symm⟩
      let κ : Fin 2 ↪ Fin n := ⟨![j, j₀], fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;>
          first | rfl | exact absurd hxy hjne.symm | exact absurd hxy hjne⟩
      refine ⟨ρ, κ, fun x y ↦ Fin.ext ?_⟩
      have ha_ne : (⟨a, ha⟩ : s) ≠ u := fun h ↦ hau (congrArg Subtype.val h)
      have hb_ne : (⟨b, hb'⟩ : s) ≠ u := fun h ↦ hbu (congrArg Subtype.val h)
      have hρ0 : ρ 0 = a := rfl
      have hρ1 : ρ 1 = b := rfl
      have hρ2 : ρ 2 = u.1 := rfl
      have hκ0 : κ 0 = j := rfl
      have hκ1 : κ 1 = j₀ := rfl
      fin_cases x <;> fin_cases y
      · simpa [hρ0, hκ0, targetMR_apply, Fin.val_castLE, ha_ne] using (hval ⟨a, ha⟩).symm
      · simpa [hρ0, hκ1, targetMR_apply, Fin.val_castLE, ha_ne] using (hj₀ ⟨a, ha⟩).symm
      · simpa [hρ1, hκ0, targetMR_apply, Fin.val_castLE, hb_ne] using (hval ⟨b, hb'⟩).symm
      · simpa [hρ1, hκ1, targetMR_apply, Fin.val_castLE, hb_ne] using (hj₀ ⟨b, hb'⟩).symm
      · simpa [hρ2, hκ0, targetMR_apply, Fin.val_castLE] using (hval u).symm
      · simpa [hρ2, hκ1, targetMR_apply, Fin.val_castLE] using (hj₀ u).symm
    · have htrue : (!decide (∃ j₀ : Fin n,
          ∀ v : s, (A v.1 j₀).1 = if v = u then 0 else 1)) = true := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact hb
      refine hb ⟨j, fun v ↦ ?_⟩
      have hv := hforb v
      rw [forbTripleVec_apply] at hv
      simp only [htrue, ↓reduceIte] at hv
      exact hv
  · rintro ⟨B, hsimple, hvalid⟩
    refine ⟨hsimple, fun ⟨ρ, κ, h⟩ ↦ ?_⟩
    let s : Finset (Fin m) := {ρ 0, ρ 1, ρ 2}
    have hs : s.card = 3 := card_triple (ρ.injective.ne (by decide))
      (ρ.injective.ne (by decide)) (ρ.injective.ne (by decide))
    let u : s := ⟨ρ 2, by simp [s]⟩
    have hu0 : ∀ v : s, (A v.1 (κ 0)).1 = if v = u then 1 else 0 := fun ⟨v, hv⟩ ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hv
      have h00 : (A (ρ 0) (κ 0)).1 = 0 := by simpa using congrArg Fin.val (h 0 0).symm
      have h10 : (A (ρ 1) (κ 0)).1 = 0 := by simpa using congrArg Fin.val (h 1 0).symm
      have h20 : (A (ρ 2) (κ 0)).1 = 1 := by simpa using congrArg Fin.val (h 2 0).symm
      rcases hv with rfl | rfl | rfl
      · simp [u, ρ.injective.ne (by decide : (0 : Fin 3) ≠ 2), h00]
      · simp [u, ρ.injective.ne (by decide : (1 : Fin 3) ≠ 2), h10]
      · simp [u, h20]
    have hu1 : ∀ v : s, (A v.1 (κ 1)).1 = if v = u then 0 else 1 := fun ⟨v, hv⟩ ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hv
      have h01 : (A (ρ 0) (κ 1)).1 = 1 := by simpa using congrArg Fin.val (h 0 1).symm
      have h11 : (A (ρ 1) (κ 1)).1 = 1 := by simpa using congrArg Fin.val (h 1 1).symm
      have h21 : (A (ρ 2) (κ 1)).1 = 0 := by simpa using congrArg Fin.val (h 2 1).symm
      rcases hv with rfl | rfl | rfl
      · simp [u, ρ.injective.ne (by decide : (0 : Fin 3) ≠ 2), h01]
      · simp [u, ρ.injective.ne (by decide : (1 : Fin 3) ≠ 2), h11]
      · simp [u, h21]
    cases hb : B.forbidsZeroAt s hs u
    · obtain ⟨v, hv⟩ := hvalid (κ 0) s hs u; exact hv (by simpa [forbTripleVec, hb] using hu0 v)
    · obtain ⟨v, hv⟩ := hvalid (κ 1) s hs u; exact hv (by simpa [forbTripleVec, hb] using hu1 v)

/-- `forb m r (targetMR r hr)` equals the maximum of `forbChoice m r B` over all choices `B`. -/
theorem forb_targetM_eq_max_forbChoice {m r : ℕ} (hr : 2 ≤ r) :
    forb m r (targetMR r hr) = Finset.univ.sup (forbChoice m r) := by
  apply le_antisymm
  · refine forb_le_of_forall fun n ⟨A, hA⟩ ↦ ?_
    obtain ⟨B, hB⟩ := Set.mem_iUnion.1 (avoidSet_targetMR_eq_iUnion hr ▸ hA)
    have hbdd : BddAbove {k : ℕ | (avoidChoiceSet m k r B).Nonempty} :=
      ⟨r ^ m, fun _ ⟨_, hs, _⟩ ↦ by simpa using hs.card_le⟩
    have hn : n ≤ forbChoice m r B := le_csSup hbdd ⟨A, hB⟩
    exact hn.trans (Finset.le_sup (Finset.mem_univ B))
  · refine Finset.sup_le fun B _ ↦ csSup_le
      ⟨0, ⟨fun _ j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩⟩ ?_
    rintro n ⟨A, hA⟩
    exact le_forb_of_mem (avoidSet_targetMR_eq_iUnion hr ▸ Set.mem_iUnion.2 ⟨B, hA⟩)

private lemma avoidsChoice_forbidsZero_imp {m r : ℕ} (hr : 3 ≤ r)
    {A : Matrix (Fin m) (Fin (forb m r (targetMR r (Nat.le_of_succ_le hr)))) (Fin r)}
    {B₁ B₂ : Choice (Fin m)}
    (hB₁ : A ∈ avoidChoiceSet m (forb m r (targetMR r (Nat.le_of_succ_le hr))) r B₁)
    (hB₂ : A ∈ avoidChoiceSet m (forb m r (targetMR r (Nat.le_of_succ_le hr))) r B₂)
    {s : Finset (Fin m)} (hs : s.card = 3) (u : s)
    (h1 : B₁.forbidsZeroAt s hs u = true) :
    B₂.forbidsZeroAt s hs u = true := by
  by_contra h2f
  have h2 : B₂.forbidsZeroAt s hs u = false := Bool.eq_false_of_not_eq_true h2f
  let c₀ : Fin m → Fin r := fun i ↦
    if i ∈ s then (if i = u.1 then ⟨0, by omega⟩ else ⟨1, by omega⟩) else ⟨2, by omega⟩
  have hc₀_in : ∃ j, (fun i ↦ A i j) = c₀ := by
    by_contra hc₀_not
    push Not at hc₀_not
    have hc₀_valid : IsValidCol B₂ c₀ := fun s' hs' u' ↦ by
      by_cases hs_eq : s' = s
      · subst hs_eq
        by_cases hu_eq : u' = u
        · rw [hu_eq]; refine ⟨u, ?_⟩
          simp [c₀, forbTripleVec, h2]
        · have hsub : {u'.1, u.1} ⊆ s' :=
            Finset.insert_subset_iff.2 ⟨u'.2, Finset.singleton_subset_iff.2 u.2⟩
          have hcard := Finset.card_sdiff_add_card_inter s' {u'.1, u.1}
          have hne_pair : u'.1 ≠ u.1 := fun h ↦ hu_eq (Subtype.ext h)
          rw [Finset.inter_eq_right.2 hsub, Finset.card_pair hne_pair, hs'] at hcard
          obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (s' \ {u'.1, u.1}).card)
          have hxm := Finset.mem_sdiff.1 hx
          have hxne1 : x ≠ u'.1 := fun h ↦ hxm.2 (by simp [h])
          have hxne2 : x ≠ u.1 := fun h ↦ hxm.2 (by simp [h])
          cases hb : B₂.forbidsZeroAt s' hs' u'
          · refine ⟨⟨x, hxm.1⟩, ?_⟩
            have hve : (⟨x, hxm.1⟩ : s') ≠ u' := fun h ↦ hxne1 (congrArg Subtype.val h)
            simp [c₀, hxm.1, hxne2, hve, forbTripleVec, hb]
          · refine ⟨u', ?_⟩
            simp [c₀, u'.2, hne_pair, forbTripleVec, hb]
      · obtain ⟨x, hx⟩ := Finset.card_pos.1 (by
          by_contra hemp
          exact hs_eq (Finset.eq_of_subset_of_card_le (fun y hy ↦ by
            by_contra hny; exact hemp (Finset.card_pos.2 ⟨y, Finset.mem_sdiff.2 ⟨hy, hny⟩⟩))
            (hs'.symm ▸ hs.le)))
        have hxm := Finset.mem_sdiff.1 hx
        refine ⟨⟨x, hxm.1⟩, ?_⟩
        simp only [c₀, ite_eq_right_iff.mpr (fun h ↦ (hxm.2 h).elim), forbTripleVec]
        cases B₂.forbidsZeroAt s' hs' u' <;> split_ifs <;> simp
    let A' :
        Matrix (Fin m) (Fin (forb m r (targetMR r (Nat.le_of_succ_le hr)) + 1)) (Fin r) :=
      fun i j ↦ Fin.lastCases (c₀ i) (fun j' ↦ A i j') j
    have hA'mem :
        A' ∈ avoidChoiceSet m (forb m r (targetMR r (Nat.le_of_succ_le hr)) + 1) r B₂ := by
      refine ⟨fun j₁ j₂ heq ↦ ?_, fun j ↦ ?_⟩
      · induction j₁ using Fin.lastCases with
        | last => induction j₂ using Fin.lastCases with
          | last => rfl
          | cast j₂ =>
            have hcol : (fun i ↦ A i j₂) = c₀ := funext fun i ↦ by
              simpa [A', Fin.lastCases_last, Fin.lastCases_castSucc] using (congrFun heq i).symm
            exact (hc₀_not j₂ hcol).elim
        | cast j₁ => induction j₂ using Fin.lastCases with
          | last =>
            have hcol : (fun i ↦ A i j₁) = c₀ := funext fun i ↦ by
              simpa [A', Fin.lastCases_last, Fin.lastCases_castSucc] using congrFun heq i
            exact (hc₀_not j₁ hcol).elim
          | cast j₂ =>
            have hcol : (fun i ↦ A i j₁) = (fun i ↦ A i j₂) := funext fun i ↦ by
              simpa [A', Fin.lastCases_castSucc] using congrFun heq i
            exact congrArg Fin.castSucc (hB₂.1 hcol)
      · induction j using Fin.lastCases with
        | last =>
          simpa [A', Fin.lastCases_last] using hc₀_valid
        | cast j =>
          simpa [A', Fin.lastCases_castSucc] using hB₂.2 j
    have hmem :
        A' ∈ avoidSet m (forb m r (targetMR r (Nat.le_of_succ_le hr)) + 1) r
          (targetMR r (Nat.le_of_succ_le hr)) :=
      avoidSet_targetMR_eq_iUnion (m := m)
        (n := forb m r (targetMR r (Nat.le_of_succ_le hr)) + 1)
        (r := r) (Nat.le_of_succ_le hr) ▸ Set.mem_iUnion.2 ⟨B₂, hA'mem⟩
    have hle := le_forb_of_mem hmem
    omega
  obtain ⟨j₁, hj₁⟩ := hc₀_in
  obtain ⟨v, hv⟩ := hB₁.2 j₁ s hs u
  apply hv
  dsimp only
  have hjv := congrFun hj₁ v.1
  dsimp only [c₀] at hjv
  rw [ite_eq_left_iff.mpr (fun h ↦ (h v.2).elim)] at hjv
  rw [hjv]
  by_cases hvu : v = u
  · simp [hvu, forbTripleVec, h1]
  · have hvne : v.1 ≠ u.1 := fun h ↦ hvu (Subtype.ext h)
    simp [hvu, hvne, forbTripleVec, h1]

/-- For `r ≥ 3`, every extremal matrix avoiding `targetMR r hr` belongs to `avoidChoiceSet` for a
unique choice `B`. -/
theorem existsUnique_choice_of_isExtremal {m r : ℕ} (hr : 3 ≤ r)
    {A : Matrix (Fin m) (Fin (forb m r (targetMR r (by omega)))) (Fin r)}
    (hA : A ∈ avoidSet m (forb m r (targetMR r (by omega))) r (targetMR r (by omega))) :
    ∃! B : Choice (Fin m), A ∈ avoidChoiceSet m (forb m r (targetMR r (by omega))) r B := by
  have hr2 : 2 ≤ r := by omega
  obtain ⟨B, hB⟩ := Set.mem_iUnion.1 (avoidSet_targetMR_eq_iUnion hr2 ▸ hA)
  refine ⟨B, hB, fun B' hB' ↦ ?_⟩
  ext s hs u
  cases h1 : B'.forbidsZeroAt s hs u with
  | true => exact (avoidsChoice_forbidsZero_imp hr hB' hB hs u h1).symm
  | false =>
    cases h2 : B.forbidsZeroAt s hs u with
    | false => rfl
    | true => exact absurd (avoidsChoice_forbidsZero_imp hr hB hB' hs u h2) (by simp [h1])

/-- The `(0,1)`-support of a column `c : V → Fin r`: the set of coordinates where `(c i).1 < 2`. -/
@[expose] def support01 {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r) : Finset V :=
  Finset.univ.filter fun i ↦ (c i).1 < 2

theorem mem_support01 {V : Type*} [Fintype V] {r : ℕ} {c : V → Fin r} {i : V} :
    i ∈ support01 c ↔ (c i).1 < 2 := by
  simp [support01]

private lemma lt_two_of_mem_of_support01_eq {V : Type*} [Fintype V] {r : ℕ} {c : V → Fin r}
    {X : Finset V} (hsupp : support01 c = X) {a : V} (ha : a ∈ X) : (c a).1 < 2 := by
  rw [← hsupp] at ha
  exact mem_support01.1 ha

/-- The `Finset` of valid `(0,1)`-columns on row set `X` with respect to `B.restrict X`. -/
@[expose] noncomputable def valid01Set {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) :
    Finset (↥X → Fin 2) := by
  classical exact Finset.univ.filter fun c ↦ IsValidCol (B.restrict X) c

@[simp]
theorem mem_valid01Set {m : ℕ} {B : Choice (Fin m)} {X : Finset (Fin m)} {c : ↥X → Fin 2} :
    c ∈ valid01Set B X ↔ IsValidCol (B.restrict X) c := by
  classical simp [valid01Set]

/-- The count `c(B, X)` of valid `(0,1)`-columns on `X`. -/
@[expose] noncomputable def valid01Count {m : ℕ} (B : Choice (Fin m)) (X : Finset (Fin m)) : ℕ :=
  (valid01Set B X).card

/-- The `Finset` of valid `r`-columns on `Fin m` with respect to `B` whose `(0,1)`-support is `X`.
-/
@[expose] noncomputable def validSupportSet {m : ℕ} (B : Choice (Fin m)) (r : ℕ)
    (X : Finset (Fin m)) : Finset (Fin m → Fin r) := by
  classical exact Finset.univ.filter fun c ↦ IsValidCol B c ∧ support01 c = X

@[simp]
theorem mem_validSupportSet {m : ℕ} {B : Choice (Fin m)} {r : ℕ} {X : Finset (Fin m)}
    {c : Fin m → Fin r} :
    c ∈ validSupportSet B r X ↔ IsValidCol B c ∧ support01 c = X := by
  classical simp [validSupportSet]

/-- The count `c^*(B, X)` of valid `r`-columns on `Fin m` with `(0,1)`-support `X`. -/
@[expose] noncomputable def validSupportCount {m : ℕ} (B : Choice (Fin m)) (r : ℕ)
    (X : Finset (Fin m)) : ℕ :=
  (validSupportSet B r X).card

theorem isValidCol_iff_restrict_support01 {m r : ℕ} (B : Choice (Fin m)) (c : Fin m → Fin r) :
    IsValidCol B c ↔
      IsValidCol (B.restrict (support01 c))
        (fun x : ↥(support01 c) ↦ if h : (c x.1).1 < 2 then ⟨(c x.1).1, h⟩ else 0) := by
  constructor
  · intro hc s hs u
    obtain ⟨v, hv⟩ := hc (s.map ⟨Subtype.val, Subtype.val_injective⟩) (by simpa using hs)
      ⟨u.1.1, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩
    obtain ⟨v', hv', hveq⟩ := Finset.mem_map.1 v.2
    refine ⟨⟨v', hv'⟩, fun heq ↦ hv ?_⟩
    have hlt : (c v'.1).1 < 2 := mem_support01.1 v'.2
    simp only [hlt, ↓reduceDIte] at heq
    have hv_eq' : v = ⟨v'.1, Finset.mem_map.2 ⟨v', hv', rfl⟩⟩ := Subtype.ext hveq.symm
    rw [hv_eq']
    have hvu : (⟨v'.1, Finset.mem_map.2 ⟨v', hv', rfl⟩⟩ =
        (⟨u.1.1, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩ :
          ↥(s.map ⟨Subtype.val, Subtype.val_injective⟩))) ↔ (⟨v', hv'⟩ = u) :=
      ⟨fun h ↦ Subtype.ext (Subtype.ext (congrArg (fun x ↦ (x.1 : Fin m)) h)),
       fun h ↦ Subtype.ext (congrArg (fun z : s ↦ (z.1.1 : Fin m)) h)⟩
    dsimp only
    rw [forbTripleVec_apply, Choice.restrict_forbidsZeroAt] at heq
    simp only [forbTripleVec_apply, hvu]
    exact heq
  · intro hc s hs u
    by_cases hsub : s ⊆ support01 c
    · let s' : Finset ↥(support01 c) := s.attach.map
        ⟨fun x : ↥s ↦ (⟨x.1, hsub x.2⟩ : ↥(support01 c)),
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(support01 c) → Fin m) h)⟩
      have hs' : s'.card = 3 := by simpa [s'] using hs
      have hmap : s'.map ⟨Subtype.val, Subtype.val_injective⟩ = s := by
        rw [Finset.map_map]
        ext x
        simp only [Finset.mem_map, Finset.mem_attach, Function.Embedding.trans_apply,
          Function.Embedding.coeFn_mk, true_and]
        exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
      have hu' : ⟨u.1, hsub u.2⟩ ∈ s' := Finset.mem_map.2 ⟨u, Finset.mem_attach _ u, rfl⟩
      obtain ⟨v', hv'⟩ := hc s' hs' ⟨⟨u.1, hsub u.2⟩, hu'⟩
      obtain ⟨v0, _, hv0_eq⟩ := Finset.mem_map.1 v'.2
      refine ⟨v0, fun heq ↦ hv' ?_⟩
      have hv0_val : (v0.1 : Fin m) = (v'.1.1 : Fin m) := congrArg (fun x ↦ (x.1 : Fin m)) hv0_eq
      have hlt : (c v'.1.1).1 < 2 := mem_support01.1 v'.1.2
      dsimp only
      simp only [hlt, ↓reduceDIte]
      have hforb : (B.restrict (support01 c)).forbidsZeroAt s' hs' ⟨⟨u.1, hsub u.2⟩, hu'⟩ =
          B.forbidsZeroAt s hs u :=
        B.forbidsZeroAt_congr hmap (by simpa using hs') hs rfl
      have hvu : (v' = ⟨⟨u.1, hsub u.2⟩, hu'⟩) ↔ (v0 = u) :=
        ⟨fun h ↦ Subtype.ext (hv0_val.trans (congrArg (fun x : s' ↦ (x.1.1 : Fin m)) h)),
         fun h ↦ Subtype.ext (Subtype.ext (hv0_val.symm.trans (congrArg (fun x : s ↦ x.1) h)))⟩
      simp only [forbTripleVec_apply, hforb, hvu]
      rw [forbTripleVec_apply] at heq
      rw [← hv0_val]
      exact heq
    · obtain ⟨x, hx⟩ := Finset.not_subset.1 hsub
      refine ⟨⟨x, hx.1⟩, fun heq ↦ hx.2 (mem_support01.2 ?_)⟩
      rw [heq]; dsimp only [forbTripleVec]
      cases B.forbidsZeroAt s hs u <;> split_ifs <;> omega

private lemma isValidCol_restrict_of_support01_eq {m r : ℕ} {B : Choice (Fin m)}
    {c : Fin m → Fin r} {X : Finset (Fin m)} (hvc : IsValidCol B c) (hsupp : support01 c = X) :
    IsValidCol (B.restrict X)
      (fun x : ↥X ↦ ⟨(c x.1).1, lt_two_of_mem_of_support01_eq hsupp x.2⟩) := by
  subst hsupp
  have h := (isValidCol_iff_restrict_support01 B c).1 hvc
  refine fun s hs u ↦ ?_
  obtain ⟨v, hv⟩ := h s hs u
  refine ⟨v, fun heq ↦ hv ?_⟩
  have hlt : (c v.1.1).1 < 2 := mem_support01.1 v.1.2
  dsimp only
  simpa [hlt, ↓reduceDIte] using heq

/-- Product formula `c^*(B, X) = c(B, X) * (r - 2) ^ (m - |X|)` for `2 ≤ r`. -/
theorem validSupportCount_eq {m r : ℕ} (hr : 2 ≤ r) (B : Choice (Fin m)) (X : Finset (Fin m)) :
    validSupportCount B r X = valid01Count B X * (r - 2) ^ (m - X.card) := by
  classical
  let eqv : {c : Fin m → Fin r // c ∈ validSupportSet B r X} ≃
      {f : ↥X → Fin 2 // f ∈ valid01Set B X} × (↥(Xᶜ) → {a : Fin r // 2 ≤ a.1}) :=
    { toFun := fun ⟨c, hc⟩ ↦
        let hcm := mem_validSupportSet.1 hc
        (⟨fun x ↦ ⟨(c x.1).1, lt_two_of_mem_of_support01_eq hcm.2 x.2⟩,
          mem_valid01Set.2 (isValidCol_restrict_of_support01_eq hcm.1 hcm.2)⟩,
         fun y ↦ ⟨c y.1, by
          by_contra hlt; push Not at hlt
          have hy : y.1 ∈ support01 c := mem_support01.2 hlt
          rw [hcm.2] at hy
          exact (Finset.mem_compl.1 y.2) hy⟩)
      invFun := fun ⟨⟨f, hf⟩, g⟩ ↦
        let c : Fin m → Fin r := fun i ↦
          if hi : i ∈ X then Fin.castLE hr (f ⟨i, hi⟩) else (g ⟨i, Finset.mem_compl.2 hi⟩).1
        have hsupp : support01 c = X := by
          ext i; simp only [mem_support01, c]
          split_ifs with hi
          · simpa [hi] using (f ⟨i, hi⟩).2
          · exact ⟨fun h ↦ absurd (g ⟨i, Finset.mem_compl.2 hi⟩).2 (by omega), fun h ↦ (hi h).elim⟩
        have hvc : IsValidCol B c := (isValidCol_iff_restrict_support01 B c).2 fun s hs u ↦ by
          have hsub : ∀ x : ↥(support01 c), x.1 ∈ X := fun x ↦ hsupp ▸ x.2
          let emb : ↥(support01 c) ↪ ↥X :=
            ⟨fun x ↦ ⟨x.1, hsub x⟩,
              fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥X → Fin m) h)⟩
          let s' : Finset ↥X := s.map emb
          have hs' : s'.card = 3 := by simpa [s'] using hs
          obtain ⟨v, hv⟩ := (mem_valid01Set.1 hf) s' hs'
            ⟨⟨u.1.1, hsub u.1⟩, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩
          obtain ⟨v0, hv0, hv_eq⟩ := Finset.mem_map.1 v.2
          refine ⟨⟨v0, hv0⟩, fun heq ↦ hv ?_⟩
          have hlt : (c v0.1).1 < 2 := mem_support01.1 v0.2
          simp only [hlt, ↓reduceDIte] at heq
          have hmap : s'.map ⟨Subtype.val, Subtype.val_injective⟩ =
              s.map ⟨Subtype.val, Subtype.val_injective⟩ := by
            rw [Finset.map_map]; rfl
          have hfb : (B.restrict X).forbidsZeroAt s' hs'
              ⟨⟨u.1.1, hsub u.1⟩, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩ =
              (B.restrict (support01 c)).forbidsZeroAt s hs u :=
            B.forbidsZeroAt_congr hmap (by simpa [s'] using hs) (by simpa using hs) rfl
          have hv_val : (v0.1 : Fin m) = (v.1.1 : Fin m) :=
            congrArg (fun x : ↥X ↦ (x.1 : Fin m)) hv_eq
          have hvu : (v = ⟨⟨u.1.1, hsub u.1⟩, Finset.mem_map.2 ⟨u.1, u.2, rfl⟩⟩) ↔
              (⟨v0, hv0⟩ = u) :=
            ⟨fun h ↦ Subtype.ext (Subtype.ext
               (hv_val.trans (congrArg (fun x : s' ↦ (x.1.1 : Fin m)) h))),
             fun h ↦ Subtype.ext (Subtype.ext
               (hv_val.symm.trans (congrArg (fun x : s ↦ (x.1.1 : Fin m)) h)))⟩
          simp only [forbTripleVec_apply, hfb, hvu] at heq ⊢
          have hcv0 : (c v0.1).1 = (f ⟨v0.1, hsub v0⟩).1 := by
            simp only [c, hsub v0, ↓reduceDIte, Fin.val_castLE]
          have hv_sub : (⟨v0.1, hsub v0⟩ : ↥X) = v.1 := hv_eq
          rw [← hv_sub, ← hcv0]
          exact heq
        ⟨c, mem_validSupportSet.2 ⟨hvc, hsupp⟩⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (funext fun i ↦ by
        dsimp; split_ifs with hi <;> [exact Fin.ext rfl; rfl])
      right_inv := fun ⟨⟨f, _⟩, g⟩ ↦ Prod.ext
        (Subtype.ext (funext fun x ↦ by simp [x.2]))
        (funext fun y ↦ Subtype.ext (by
          simp [Finset.mem_compl.1 y.2])) }
  have hcard_eq : validSupportCount B r X =
      valid01Count B X * Fintype.card (↥(Xᶜ) → {a : Fin r // 2 ≤ a.1}) := by
    rw [validSupportCount, valid01Count, ← Fintype.card_coe (validSupportSet B r X),
      ← Fintype.card_coe (valid01Set B X), ← Fintype.card_prod]
    exact Fintype.card_congr eqv
  have hge2 : Fintype.card {a : Fin r // 2 ≤ a.1} = r - 2 := by
    have hcompl : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin r))ᶜ =
        Finset.univ.filter fun a : Fin r ↦ 2 ≤ a.1 := by
      ext a
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    rw [Fintype.card_subtype, ← hcompl, Finset.card_compl, Fintype.card_fin,
      Finset.card_pair (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩)]
  have hXc : Fintype.card ↥(Xᶜ) = m - X.card := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  rw [hcard_eq, Fintype.card_fun, hge2, hXc]

/-- **Sum formula for `forbChoice`**: `forbChoice m r B` equals the sum of `validSupportCount` over
all `X ⊆ [m]`. -/
theorem forbChoice_eq_sum (m r : ℕ) (B : Choice (Fin m)) :
    forbChoice m r B = ∑ X : Finset (Fin m), validSupportCount B r X := by
  classical
  rw [forbChoice_eq_card_filter, Finset.card_eq_sum_card_fiberwise
    (f := fun c : Fin m → Fin r ↦ support01 c)
    (s := Finset.univ.filter fun c : Fin m → Fin r ↦ IsValidCol B c)
    (t := (Finset.univ : Finset (Finset (Fin m)))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun X _ ↦ congrArg Finset.card (Finset.ext fun c ↦ ?_)
  simp [validSupportSet]

/-- Product-sum form of `forbChoice_eq_sum` for `2 ≤ r`. -/
theorem forbChoice_eq_sum_mul {m r : ℕ} (hr : 2 ≤ r) (B : Choice (Fin m)) :
    forbChoice m r B = ∑ X : Finset (Fin m), valid01Count B X * (r - 2) ^ (m - X.card) := by
  rw [forbChoice_eq_sum]; exact Finset.sum_congr rfl fun X _ ↦ validSupportCount_eq hr B X

private lemma sum_powerset_sub_eq (m a : ℕ) :
    ∑ X : Finset (Fin m), a ^ (m - X.card) = (a + 1) ^ m := by
  simpa [add_comm 1 a] using Fintype.sum_pow_mul_eq_add_pow (Fin m) 1 a

private lemma sum_powerset_card_mul_sub_eq (m a : ℕ) :
    ∑ X : Finset (Fin m), X.card * a ^ (m - X.card) = m * (a + 1) ^ (m - 1) := by
  rcases m with _ | m
  · simp only [Nat.zero_mul, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
    intro X
    rw [Finset.eq_empty_of_isEmpty X]
    simp
  · have hpart : (Finset.univ : Finset (Finset (Fin (m + 1)))) =
        (Finset.range (m + 2)).biUnion fun k ↦ Finset.powersetCard k Finset.univ := by
      ext X
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        true_iff]
      exact ⟨X.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ X),
        Finset.subset_univ X, rfl⟩
    have hdisj :
        (Finset.range (m + 2) : Set ℕ).PairwiseDisjoint
          fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin (m + 1))) :=
      fun _ _ _ _ hij ↦ Finset.disjoint_left.2 fun _ hi hj ↦
        hij ((Finset.mem_powersetCard.1 hi).2.symm.trans (Finset.mem_powersetCard.1 hj).2)
    rw [hpart, Finset.sum_biUnion hdisj]
    calc
      ∑ x ∈ Finset.range (m + 2),
          ∑ X ∈ Finset.powersetCard x Finset.univ, X.card * a ^ (m + 1 - X.card)
          = ∑ x ∈ Finset.range (m + 2),
              ∑ _X ∈ Finset.powersetCard x Finset.univ, x * a ^ (m + 1 - x) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun X hX ↦ by
          rw [(Finset.mem_powersetCard.1 hX).2]
      _ = ∑ x ∈ Finset.range (m + 2), (m + 1).choose x * (x * a ^ (m + 1 - x)) := by
        simp [Finset.sum_const, Finset.card_powersetCard]
      _ = ∑ k ∈ Finset.range (m + 1),
            (m + 1).choose (k + 1) * ((k + 1) * a ^ (m + 1 - (k + 1))) := by
        rw [Finset.sum_range_succ']; simp
      _ = ∑ k ∈ Finset.range (m + 1), (m + 1) * (m.choose k * a ^ (m - k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← Nat.add_one_mul_choose_eq m k,
          mul_assoc, mul_comm (m.choose k)]
      _ = (m + 1) * ∑ k ∈ Finset.range (m + 1), m.choose k * a ^ (m - k) := by
        rw [← Finset.mul_sum]
      _ = (m + 1) * (a + 1) ^ m := by
        have hbin := add_pow 1 a m
        simp only [one_pow, one_mul] at hbin
        rw [add_comm a 1, hbin]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Dillon–Sali bounds (Equation (1))**: for every `m : ℕ` and `r ≥ 2` (in particular `r ≥ 3`),
`m * (r - 1) ^ (m - 1) + (r - 1) ^ m ≤ forb m r (targetMR r hr)` and
`(forb m r (targetMR r hr) : ℝ) ≤ (3 / 2 : ℝ) * m * (r - 1) ^ (m - 1) + (r - 1) ^ m`. -/
theorem trivi_lower_upper_bound (m r : ℕ) (hr : 2 ≤ r) :
    m * (r - 1) ^ (m - 1) + (r - 1) ^ m ≤ forb m r (targetMR r hr) ∧
      (forb m r (targetMR r hr) : ℝ) ≤
        (3 / 2 : ℝ) * (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) + ((r : ℝ) - 1) ^ m := by
  let z : Fin r := ⟨0, by omega⟩
  have hcard_nz : Fintype.card {a : Fin r // a ≠ z} = r - 1 := by
    have h : ({z} : Finset (Fin r))ᶜ = Finset.univ.filter fun a : Fin r ↦ a ≠ z := by ext a; simp
    rw [Fintype.card_subtype, ← h, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  constructor
  · let S₀ : Finset (Fin m → Fin r) :=
      (Finset.univ : Finset (Fin m → {a : Fin r // a ≠ z})).image fun f i ↦ (f i).1
    let S₁ : Fin m → Finset (Fin m → Fin r) := fun i₀ ↦
      (Finset.univ : Finset ({i : Fin m // i ≠ i₀} → {a : Fin r // a ≠ z})).image
        fun f i ↦ if h : i = i₀ then z else (f ⟨i, h⟩).1
    let S := S₀ ∪ Finset.univ.biUnion S₁
    have hSav : AvoidsConfig (targetMR r hr) (colMatrix S) := by
      intro hc; obtain ⟨ρ, col, h⟩ := containsConfig_colMatrix_iff.1 hc
      have h0 : (col 0).1 (ρ 0) = z := by
        simpa [z, Fin.ext_iff] using (h 0 0).symm
      have h1 : (col 0).1 (ρ 1) = z := by
        simpa [z, Fin.ext_iff] using (h 1 0).symm
      have hne : ρ 0 ≠ ρ 1 := ρ.injective.ne (by decide)
      rcases Finset.mem_union.1 (col 0).2 with hS0 | hS1
      · obtain ⟨f, _, hf⟩ := Finset.mem_image.1 hS0
        exact (f (ρ 0)).2 ((congrFun hf (ρ 0)).trans h0)
      · obtain ⟨i₀, _, hSi₀⟩ := Finset.mem_biUnion.1 hS1
        obtain ⟨f, _, hf⟩ := Finset.mem_image.1 hSi₀
        by_cases h0i : ρ 0 = i₀
        · have h1ne : ρ 1 ≠ i₀ := h0i ▸ hne.symm
          have hval := congrFun hf (ρ 1)
          simp only [h1ne, ↓reduceDIte] at hval
          exact (f ⟨ρ 1, h1ne⟩).2 (hval.trans h1)
        · have hval := congrFun hf (ρ 0)
          simp only [h0i, ↓reduceDIte] at hval
          exact (f ⟨ρ 0, h0i⟩).2 (hval.trans h0)
    have hS₀ : S₀.card = (r - 1) ^ m := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)),
        Finset.card_univ, Fintype.card_fun, hcard_nz, Fintype.card_fin]
    have hS₁ : ∀ i₀ : Fin m, (S₁ i₀).card = (r - 1) ^ (m - 1) := fun i₀ ↦ by
      have hdom : Fintype.card {i : Fin m // i ≠ i₀} = m - 1 := by
        have h : ({i₀} : Finset (Fin m))ᶜ = Finset.univ.filter fun i : Fin m ↦ i ≠ i₀ := by
          ext i; simp
        rw [Fintype.card_subtype, ← h, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ funext fun i ↦ Subtype.ext (by
        have hi := congrFun h i.1
        simpa [i.2] using hi)),
        Finset.card_univ, Fintype.card_fun, hcard_nz, hdom]
    have hdisj₀ : Disjoint S₀ (Finset.univ.biUnion S₁) := Finset.disjoint_left.2 fun c hc0 hc1 ↦ by
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.1 hc0
      obtain ⟨i₀, _, hci₀⟩ := Finset.mem_biUnion.1 hc1
      obtain ⟨g, _, hg⟩ := Finset.mem_image.1 hci₀
      have hval := congrFun hg i₀; simp at hval; exact (f i₀).2 hval.symm
    have hdisj₁ : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint S₁ :=
      fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.2 fun c hc1 hc2 ↦ by
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.1 hc1
        obtain ⟨g, _, hg⟩ := Finset.mem_image.1 hc2
        have hval := congrFun hg i₁
        simp only [hne, ↓reduceDIte] at hval
        exact (g ⟨i₁, hne⟩).2 hval
    have hScard : S.card = m * (r - 1) ^ (m - 1) + (r - 1) ^ m := by
      rw [Finset.card_union_of_disjoint hdisj₀, hS₀, Finset.card_biUnion hdisj₁]
      simp_rw [hS₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
    exact hScard ▸ le_forb_of_mem ⟨isSimpleMatrix_colMatrix S, hSav⟩
  · have hnat : 2 * forb m r (targetMR r hr) ≤
        3 * m * (r - 1) ^ (m - 1) + 2 * (r - 1) ^ m := by
      rw [forb_targetM_eq_max_forbChoice hr]
      obtain ⟨B, _, hB⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Choice (Fin m)))
        Finset.univ_nonempty (forbChoice m r)
      rw [hB, forbChoice_eq_sum_mul hr, Finset.mul_sum]
      have hX : ∀ X : Finset (Fin m), 2 * valid01Count B X ≤ 3 * X.card + 2 := fun X ↦ by
        let Q : Finset (Fin X.card → Fin 2) :=
          (valid01Set B X).image fun f i ↦ f (X.equivFin.symm i)
        have hQcard : Q.card = valid01Count B X := Finset.card_image_of_injective _ fun _ _ h ↦
          funext fun x ↦ by simpa using congrFun h (X.equivFin x)
        have hQav : AvoidsConfig targetM (colMatrix Q) := fun hc ↦ by
          obtain ⟨ρ, col, h⟩ := containsConfig_colMatrix_iff.1 hc
          obtain ⟨f₀, hf₀, hf₀_eq⟩ := Finset.mem_image.1 (col 0).2
          obtain ⟨f₁, hf₁, hf₁_eq⟩ := Finset.mem_image.1 (col 1).2
          let s : Finset ↥X := {X.equivFin.symm (ρ 0), X.equivFin.symm (ρ 1), X.equivFin.symm (ρ 2)}
          have h01 : ρ 0 ≠ ρ 1 := ρ.injective.ne (by decide)
          have h02 : ρ 0 ≠ ρ 2 := ρ.injective.ne (by decide)
          have h12 : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
          have hs : s.card = 3 := card_triple (fun h ↦ h01 (X.equivFin.symm.injective h))
            (fun h ↦ h02 (X.equivFin.symm.injective h)) (fun h ↦ h12 (X.equivFin.symm.injective h))
          let u : s := ⟨X.equivFin.symm (ρ 2), by simp [s]⟩
          have hf0_val : ∀ v : s, (f₀ v.1).1 = if v = u then 1 else 0 := fun ⟨v, hv⟩ ↦ by
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · have := (h 0 0).symm; rw [← hf₀_eq] at this; simp [u, h02, this]
            · have := (h 1 0).symm; rw [← hf₀_eq] at this; simp [u, h12, this]
            · have := (h 2 0).symm; rw [← hf₀_eq] at this; simp [u, this]
          have hf1_val : ∀ v : s, (f₁ v.1).1 = if v = u then 0 else 1 := fun ⟨v, hv⟩ ↦ by
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · have := (h 0 1).symm; rw [← hf₁_eq] at this; simp [u, h02, this]
            · have := (h 1 1).symm; rw [← hf₁_eq] at this; simp [u, h12, this]
            · have := (h 2 1).symm; rw [← hf₁_eq] at this; simp [u, this]
          cases hb : (B.restrict X).forbidsZeroAt s hs u
          · obtain ⟨v, hv⟩ := (mem_valid01Set.1 hf₀) s hs u
            exact hv (by simpa [forbTripleVec, hb] using hf0_val v)
          · obtain ⟨v, hv⟩ := (mem_valid01Set.1 hf₁) s hs u
            exact hv (by simpa [forbTripleVec, hb] using hf1_val v)
        exact (Nat.mul_le_mul_left 2 (hQcard ▸ le_forb_of_mem
          ⟨isSimpleMatrix_colMatrix Q, hQav⟩)).trans (forb_targetM_two_le X.card)
      calc
        ∑ X : Finset (Fin m), 2 * (valid01Count B X * (r - 2) ^ (m - X.card))
            = ∑ X : Finset (Fin m), (2 * valid01Count B X) * (r - 2) ^ (m - X.card) :=
          Finset.sum_congr rfl fun X _ ↦ by ring
        _ ≤ ∑ X : Finset (Fin m), (3 * X.card + 2) * (r - 2) ^ (m - X.card) :=
          Finset.sum_le_sum fun X _ ↦ Nat.mul_le_mul_right _ (hX X)
        _ = 3 * (∑ X : Finset (Fin m), X.card * (r - 2) ^ (m - X.card)) +
            2 * (∑ X : Finset (Fin m), (r - 2) ^ (m - X.card)) := by
          simp_rw [Nat.add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 3 * m * (r - 1) ^ (m - 1) + 2 * (r - 1) ^ m := by
          rw [sum_powerset_card_mul_sub_eq, sum_powerset_sub_eq, show r - 2 + 1 = r - 1 by omega]
          ring
    have hreal : ((2 * forb m r (targetMR r hr) : ℕ) : ℝ) ≤
        ((3 * m * (r - 1) ^ (m - 1) + 2 * (r - 1) ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
    have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast at hreal; rw [hr_cast] at hreal; linarith

end Choices

end Papers.arxiv_2312_11446
