module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Dobrokhotova-Maikova, Alexander
   Kozachinskiy, and Vladimir Podolskii, "Constant-Depth Sorting Networks", lipics-itcs-2023-43,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.43. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.TakeWhile
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Cubes Problem for Depth-3 Sorting Networks

This module formalizes the Cubes Problem from Section 3 of "Constant-Depth Sorting Networks"
(Dobrokhotova-Maikova, Kozachinskiy, and Podolskii; LIPIcs ITCS 2023), including Lemmas 9 and 10.

## Main definitions

* `CubeConfig ι c`: a configuration of colored cube stacks indexed by `ι`, with `List.head?` as the
  top cube.
* `popStack`, `popList`, `ValidOps`: removing top cubes from stacks.
* `HasTwoTopColors`, `CondA`, `CondB`: the two invariants from Lemma 9 and Lemma 10.

## Main results

* `cubes_lemma_nine`: **Lemma 9**, at most `⌊m / 2⌋ - 1` removals reach `(CondA)` or `(CondB)`.
* `cubes_lemma_ten`: **Lemma 10**, from `(CondA)` or `(CondB)`, we can reduce down to at most
  `⌊m / 2⌋ + 1` cubes while maintaining two distinct top colors at every step.
-/

public section

namespace Papers.lipics_itcs_2023_43

/-- A configuration of colored cube stacks indexed by `ι` with colors in `c`, where `List.head?`
represents the top cube of a stack. -/
abbrev CubeConfig (ι c : Type*) := ι → List c

/-- Total number of cubes across all stacks. -/
@[expose] def totalCubes {ι c : Type*} [Fintype ι] (cfg : CubeConfig ι c) : ℕ :=
  ∑ i : ι, (cfg i).length

/-- Non-empty stacks of `cfg`. -/
@[expose] def nonemptyStacks {ι c : Type*} [Fintype ι] (cfg : CubeConfig ι c) : Finset ι :=
  Finset.univ.filter fun i => cfg i ≠ []

/-- A stack is monochromatic of color `col` if it is non-empty and all cubes have color `col`. -/
@[expose] def IsMonoCol {c : Type*} (L : List c) (col : c) : Prop :=
  L ≠ [] ∧ ∀ x ∈ L, x = col

/-- A stack is monochromatic if it is non-empty and all its cubes have the same color. -/
@[expose] def IsMono {c : Type*} (L : List c) : Prop :=
  ∃ col : c, IsMonoCol L col

/-- A stack is non-monochromatic if it is non-empty and not monochromatic. -/
@[expose] def IsNonMono {c : Type*} (L : List c) : Prop :=
  L ≠ [] ∧ ¬ IsMono L

/-- Two non-empty stacks have top cubes of distinct colors. -/
@[expose] def HasTwoTopColors {ι c : Type*} (cfg : CubeConfig ι c) : Prop :=
  ∃ i₁ i₂ : ι, ∃ col₁ col₂ : c, col₁ ≠ col₂ ∧
    (cfg i₁).head? = some col₁ ∧ (cfg i₂).head? = some col₂

/-- Condition (A) from Lemma 9: there exist two monochromatic stacks of different colors. -/
@[expose] def CondA {ι c : Type*} (cfg : CubeConfig ι c) : Prop :=
  ∃ i₁ i₂ : ι, ∃ col₁ col₂ : c, i₁ ≠ i₂ ∧ col₁ ≠ col₂ ∧
    IsMonoCol (cfg i₁) col₁ ∧ IsMonoCol (cfg i₂) col₂

theorem totalCubes_eq_sum {ι c : Type*} [Fintype ι] (cfg : CubeConfig ι c) :
    totalCubes cfg = ∑ i : ι, (cfg i).length := rfl

/-- Condition (B) from Lemma 9: two distinct top colors, at least 3 non-empty stacks, and at
least 2 non-monochromatic stacks. -/
@[expose] def CondB {ι c : Type*} [Fintype ι] (cfg : CubeConfig ι c) : Prop :=
  HasTwoTopColors cfg ∧ 3 ≤ (nonemptyStacks cfg).card ∧
    2 ≤ (@Finset.filter ι (fun i => IsNonMono (cfg i)) (Classical.decPred _) Finset.univ).card

theorem condA_hasTwoTopColors {ι c : Type*} {cfg : CubeConfig ι c} (h : CondA cfg) :
    HasTwoTopColors cfg := by
  obtain ⟨i₁, i₂, col₁, col₂, _, hcol, h1, h2⟩ := h
  refine ⟨i₁, i₂, col₁, col₂, hcol, ?_, ?_⟩
  · cases hL : cfg i₁ with
    | nil => exact absurd hL h1.1
    | cons a _ =>
      have ha : a = col₁ := h1.2 a (by simp [hL])
      simp [ha]
  · cases hL : cfg i₂ with
    | nil => exact absurd hL h2.1
    | cons a _ =>
      have ha : a = col₂ := h2.2 a (by simp [hL])
      simp [ha]

/-- Remove the top cube from stack `i`. -/
@[expose] def popStack {ι c : Type*} [DecidableEq ι] (cfg : CubeConfig ι c) (i : ι) :
    CubeConfig ι c :=
  Function.update cfg i (cfg i).tail

theorem popStack_self {ι c : Type*} [DecidableEq ι] (cfg : CubeConfig ι c) (i : ι) :
    popStack cfg i i = (cfg i).tail :=
  Function.update_self i _ cfg

theorem popStack_ne {ι c : Type*} [DecidableEq ι] (cfg : CubeConfig ι c) {i j : ι}
    (hij : j ≠ i) : popStack cfg i j = cfg j :=
  Function.update_of_ne hij _ cfg

/-- Apply a sequence of top-cube removals from left to right. -/
@[expose] def popList {ι c : Type*} [DecidableEq ι] (cfg : CubeConfig ι c) (ops : List ι) :
    CubeConfig ι c :=
  ops.foldl popStack cfg

/-- Predicate expressing that every removal in `ops` acts on a non-empty stack. -/
@[expose] def ValidOps {ι c : Type*} [DecidableEq ι] (cfg : CubeConfig ι c) : List ι → Prop
  | [] => True
  | i :: rest => cfg i ≠ [] ∧ ValidOps (popStack cfg i) rest

@[simp]
theorem popList_nil {ι c : Type*} [DecidableEq ι] (cfg : CubeConfig ι c) :
    popList cfg [] = cfg := rfl

@[simp]
theorem popList_cons {ι c : Type*} [DecidableEq ι] (cfg : CubeConfig ι c) (i : ι)
    (ops : List ι) : popList cfg (i :: ops) = popList (popStack cfg i) ops := rfl

theorem popList_append {ι c : Type*} [DecidableEq ι] (cfg : CubeConfig ι c) (ops₁ ops₂ : List ι) :
    popList cfg (ops₁ ++ ops₂) = popList (popList cfg ops₁) ops₂ :=
  List.foldl_append

theorem validOps_append {ι c : Type*} [DecidableEq ι] {cfg : CubeConfig ι c}
    {ops₁ ops₂ : List ι} (h₁ : ValidOps cfg ops₁) (h₂ : ValidOps (popList cfg ops₁) ops₂) :
    ValidOps cfg (ops₁ ++ ops₂) := by
  induction ops₁ generalizing cfg with
  | nil => simpa [popList_nil] using h₂
  | cons i rest ih =>
    rcases h₁ with ⟨hne, hrest⟩
    exact ⟨hne, ih hrest (by simpa [popList_cons] using h₂)⟩

theorem totalCubes_popStack {ι c : Type*} [Fintype ι] [DecidableEq ι] {cfg : CubeConfig ι c}
    {i : ι} (hi : cfg i ≠ []) : totalCubes (popStack cfg i) + 1 = totalCubes cfg := by
  have hsum : ∑ j : ι, (popStack cfg i j).length =
      (cfg i).tail.length + ∑ j ∈ Finset.univ.erase i, (cfg j).length := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => (popStack cfg i j).length) (Finset.mem_univ i)]
    congr 1
    · simp [popStack]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_erase] at hj
      simp [popStack, hj.1]
  have hsum0 : totalCubes cfg =
      (cfg i).length + ∑ j ∈ Finset.univ.erase i, (cfg j).length := by
    rw [totalCubes, ← Finset.add_sum_erase Finset.univ (fun j => (cfg j).length)
      (Finset.mem_univ i)]
  have hlen : (cfg i).tail.length + 1 = (cfg i).length := by
    cases hL : cfg i with
    | nil => exact absurd hL hi
    | cons _ _ => simp
  change ∑ j : ι, (popStack cfg i j).length + 1 = totalCubes cfg
  rw [hsum, hsum0]
  omega

theorem totalCubes_popList {ι c : Type*} [Fintype ι] [DecidableEq ι] {cfg : CubeConfig ι c}
    {ops : List ι} (h : ValidOps cfg ops) :
    totalCubes (popList cfg ops) + ops.length = totalCubes cfg := by
  induction ops generalizing cfg with
  | nil => simp [popList_nil]
  | cons i rest ih =>
    rcases h with ⟨hne, hrest⟩
    have h1 := totalCubes_popStack hne
    have h2 := ih hrest
    rw [popList_cons, List.length_cons]
    omega

theorem count_popStack_le {ι c : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq c]
    (cfg : CubeConfig ι c) (i : ι) (col : c) :
    (∑ j : ι, (popStack cfg i j).count col) ≤ ∑ j : ι, (cfg j).count col := by
  rw [← Finset.add_sum_erase Finset.univ (fun j => (popStack cfg i j).count col)
    (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => (cfg j).count col) (Finset.mem_univ i)]
  have h1 : (popStack cfg i i).count col ≤ (cfg i).count col := by
    simp only [popStack, Function.update_self]
    cases cfg i with
    | nil => simp
    | cons a rest =>
      simp only [List.tail_cons, List.count_cons]
      omega
  have h2 : ∑ j ∈ Finset.univ.erase i, (popStack cfg i j).count col =
      ∑ j ∈ Finset.univ.erase i, (cfg j).count col := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_erase] at hj
    simp [popStack, hj.1]
  omega

theorem popList_replicate_self {ι c : Type*} [DecidableEq ι] (cfg : CubeConfig ι c) (i : ι)
    (r : ℕ) : popList cfg (List.replicate r i) = Function.update cfg i ((cfg i).drop r) := by
  induction r generalizing cfg with
  | zero =>
    ext j
    by_cases hj : j = i <;> simp [hj, popList_nil]
  | succ r ih =>
    rw [List.replicate_succ, popList_cons, ih]
    ext j
    by_cases hj : j = i
    · subst hj
      simp [popStack]
    · simp [popStack, hj]

theorem validOps_replicate {ι c : Type*} [DecidableEq ι] {cfg : CubeConfig ι c} {i : ι}
    {r : ℕ} (hr : r ≤ (cfg i).length) : ValidOps cfg (List.replicate r i) := by
  induction r generalizing cfg with
  | zero => simp [ValidOps]
  | succ r ih =>
    rw [List.replicate_succ]
    refine ⟨?_, ih ?_⟩
    · intro hnil
      rw [hnil, List.length_nil] at hr
      omega
    · simp only [popStack, Function.update_self]
      cases hL : cfg i with
      | nil => rw [hL, List.length_nil] at hr; omega
      | cons _ rest => simp only [hL, List.length_cons] at hr; simp; omega

private lemma mem_takeWhile_true {α : Type*} {p : α → Bool} {x : α} :
    ∀ {L : List α}, x ∈ L.takeWhile p → p x = true
  | [], hx => by simp at hx
  | a :: rest, hx => by
    cases hp : p a
    · simp [hp] at hx
    · simp only [List.takeWhile_cons, hp, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hxr
      · exact hp
      · exact mem_takeWhile_true hxr

private lemma takeWhile_getElem_false {α : Type*} (p : α → Bool) :
    ∀ (L : List α) (h : (L.takeWhile p).length < L.length),
      p (L[(L.takeWhile p).length]'h) = false
  | [], h => by simp at h
  | a :: rest, h => by
    cases hp : p a
    · simp [hp]
    · simp only [List.takeWhile_cons, hp, ↓reduceIte, List.length_cons] at h ⊢
      exact takeWhile_getElem_false p rest (Nat.lt_of_succ_lt_succ h)

private lemma takeWhile_ne_of_exists_ne {c : Type*} [DecidableEq c] {L : List c} {col₀ : c}
    (hex : ∃ x ∈ L, x ≠ col₀) :
    let pref := L.takeWhile (fun x => decide (x = col₀))
    pref.length < L.length ∧
      (∀ x ∈ pref, x = col₀) ∧
      (L[pref.length]'(by
        have : pref.length ≤ L.length := List.IsPrefix.length_le (List.takeWhile_prefix _)
        by_contra hnot
        have heq : pref = L :=
          (List.takeWhile_prefix _).eq_of_length (le_antisymm this (not_lt.mp hnot))
        obtain ⟨x, hxL, hxne⟩ := hex
        rw [← heq] at hxL
        have hxL' : x ∈ L.takeWhile (fun x => decide (x = col₀)) := hxL
        exact hxne (of_decide_eq_true
          (mem_takeWhile_true (p := fun y => decide (y = col₀)) hxL')))) ≠ col₀ := by
  intro pref
  have hle : pref.length ≤ L.length := List.IsPrefix.length_le (List.takeWhile_prefix _)
  have hlt : pref.length < L.length := by
    by_contra hnot
    have heq : pref = L :=
      (List.takeWhile_prefix _).eq_of_length (le_antisymm hle (not_lt.mp hnot))
    obtain ⟨x, hxL, hxne⟩ := hex
    rw [← heq] at hxL
    have hxL' : x ∈ L.takeWhile (fun x => decide (x = col₀)) := hxL
    exact hxne (of_decide_eq_true (mem_takeWhile_true (p := fun y => decide (y = col₀)) hxL'))
  refine ⟨hlt, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ L.takeWhile (fun x => decide (x = col₀)) := hx
    exact of_decide_eq_true (mem_takeWhile_true (p := fun y => decide (y = col₀)) hx')
  · intro heq
    have hfalse : decide (L[pref.length]'hlt = col₀) = false :=
      takeWhile_getElem_false (fun x => decide (x = col₀)) L hlt
    simp [heq] at hfalse

/-- **Lemma 9**: Starting from a cube configuration of `n ≥ 3` cubes with every stack and every
color strictly smaller than `m = (n + 1) / 2`, we can remove at most `m / 2 - 1` cubes so that the
resulting configuration satisfies `(CondA)` or `(CondB)`. -/
theorem cubes_lemma_nine {ι c : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq c]
    (cfg : CubeConfig ι c) {n : ℕ} (hn3 : 3 ≤ n) (htot : totalCubes cfg = n)
    (hstack : ∀ i : ι, (cfg i).length < (n + 1) / 2)
    (hcol : ∀ col : c, (∑ i : ι, (cfg i).count col) < (n + 1) / 2) :
    ∃ ops : List ι, ValidOps cfg ops ∧ ops.length ≤ ((n + 1) / 2) / 2 - 1 ∧
      (CondA (popList cfg ops) ∨ CondB (popList cfg ops)) := by
  classical
  set m := (n + 1) / 2
  have hm2 : 2 ≤ m := by omega
  by_cases hA : CondA cfg
  · exact ⟨[], trivial, Nat.zero_le _, Or.inl hA⟩
  let NE := nonemptyStacks cfg
  let NM := Finset.univ.filter fun i : ι => IsNonMono (cfg i)
  let M := Finset.univ.filter fun i : ι => IsMono (cfg i)
  have hNE_eq : NE = NM ∪ M := by
    ext i
    simp only [NE, NM, M, nonemptyStacks, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    simp only [IsNonMono]
    exact ⟨fun hne => by_cases (fun hm => Or.inr hm) (fun hnm => Or.inl ⟨hne, hnm⟩),
      fun h => h.elim And.left fun ⟨_, hc⟩ => hc.1⟩
  have hdisj_NM_M : Disjoint NM M := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_filter] at hi1 hi2
    exact hi1.2.2 hi2.2
  have hNM_ge2 : 2 ≤ NM.card := by
    by_contra hlt
    have hNM_le1 : NM.card ≤ 1 := by omega
    by_cases hM_empty : M = ∅
    · have hNE_le1 : NE.card ≤ 1 := by
        rw [hNE_eq, hM_empty, Finset.union_empty]
        exact hNM_le1
      have hsum : totalCubes cfg = ∑ i ∈ NE, (cfg i).length := by
        rw [totalCubes, ← Finset.sum_filter_ne_zero]
        apply Finset.sum_congr
        · ext i
          simp [NE, nonemptyStacks]
        · intros; rfl
      have hlt_n : totalCubes cfg < n := by
        rw [hsum]
        calc
          ∑ i ∈ NE, (cfg i).length ≤ ∑ _i ∈ NE, (m - 1) :=
            Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hstack i)
          _ = NE.card * (m - 1) := by rw [Finset.sum_const]; rfl
          _ ≤ 1 * (m - 1) := Nat.mul_le_mul_right _ hNE_le1
          _ < n := by omega
      omega
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hM_empty
      rw [Finset.mem_filter] at hi₀
      obtain ⟨col₀, hmono₀⟩ := hi₀.2
      have hM_same : ∀ i ∈ M, IsMonoCol (cfg i) col₀ := by
        intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨col, hcol_i⟩ := hi.2
        have hce : col = col₀ := by
          by_contra hne_col
          have hine : i ≠ i₀ := by
            rintro rfl
            cases hL : cfg i with
            | nil => exact absurd hL hcol_i.1
            | cons a _ =>
              have ha1 := hcol_i.2 a (by simp [hL])
              have ha2 := hmono₀.2 a (by simp [hL])
              exact hne_col (ha1.symm.trans ha2)
          exact hA ⟨i, i₀, col, col₀, hine, hne_col, hcol_i, hmono₀⟩
        subst hce
        exact hcol_i
      have hcol_ge : n - NM.card * (m - 1) ≤ ∑ i : ι, (cfg i).count col₀ := by
        have hM_count : ∀ i ∈ M, (cfg i).count col₀ = (cfg i).length := by
          intro i hi
          rw [List.count_eq_length]
          intro a ha
          exact ((hM_same i hi).2 a ha).symm
        have htot_split : totalCubes cfg =
            (∑ i ∈ NM, (cfg i).length) + ∑ i ∈ M, (cfg i).length := by
          have hsum : totalCubes cfg = ∑ i ∈ NE, (cfg i).length := by
            rw [totalCubes, ← Finset.sum_filter_ne_zero]
            apply Finset.sum_congr
            · ext i; simp [NE, nonemptyStacks]
            · intros; rfl
          rw [hsum, hNE_eq, Finset.sum_union hdisj_NM_M]
        have hNM_sum : ∑ i ∈ NM, (cfg i).length ≤ NM.card * (m - 1) := by
          calc
            ∑ i ∈ NM, (cfg i).length ≤ ∑ _i ∈ NM, (m - 1) :=
              Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hstack i)
            _ = NM.card * (m - 1) := by rw [Finset.sum_const]; rfl
        have hM_sum : ∑ i ∈ M, (cfg i).length ≤ ∑ i : ι, (cfg i).count col₀ := by
          calc
            ∑ i ∈ M, (cfg i).length = ∑ i ∈ M, (cfg i).count col₀ :=
              Finset.sum_congr rfl fun i hi => (hM_count i hi).symm
            _ ≤ ∑ i : ι, (cfg i).count col₀ :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        omega
      have hle_m : m ≤ n - NM.card * (m - 1) := by
        have : NM.card * (m - 1) ≤ 1 * (m - 1) := Nat.mul_le_mul_right _ hNM_le1
        omega
      have hcontra := hcol col₀
      omega
  have hNE_ge3 : 3 ≤ NE.card := by
    by_contra hlt
    have hNE_le2 : NE.card ≤ 2 := by omega
    have hsum : totalCubes cfg = ∑ i ∈ NE, (cfg i).length := by
      rw [totalCubes, ← Finset.sum_filter_ne_zero]
      apply Finset.sum_congr
      · ext i; simp [NE, nonemptyStacks]
      · intros; rfl
    have hlt_n : totalCubes cfg < n := by
      rw [hsum]
      calc
        ∑ i ∈ NE, (cfg i).length ≤ ∑ _i ∈ NE, (m - 1) :=
          Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hstack i)
        _ = NE.card * (m - 1) := by rw [Finset.sum_const]; rfl
        _ ≤ 2 * (m - 1) := Nat.mul_le_mul_right _ hNE_le2
        _ < n := by omega
    omega
  by_cases htwo : HasTwoTopColors cfg
  · exact ⟨[], trivial, Nat.zero_le _, Or.inr ⟨htwo, hNE_ge3, hNM_ge2⟩⟩
  have hex_i12 : ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ i₁ ∈ NM ∧ i₂ ∈ NM := by
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ :=
      Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hNM_ge2)
    exact ⟨i₁, i₂, hne, hi₁, hi₂⟩
  obtain ⟨i₁, i₂, hi₁₂, hi₁NM, hi₂NM⟩ := hex_i12
  have hex_i3 : ∃ i₃ ∈ NE, i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
    have hsub : ¬ NE ⊆ ({i₁, i₂} : Finset ι) := by
      intro hsub
      have := Finset.card_le_card hsub
      have hcard2 : ({i₁, i₂} : Finset ι).card ≤ 2 := Finset.card_le_two
      omega
    rw [Finset.not_subset] at hsub
    obtain ⟨i₃, hi₃, hnot⟩ := hsub
    rw [Finset.mem_insert, Finset.mem_singleton] at hnot
    push Not at hnot
    exact ⟨i₃, hi₃, hnot.1, hnot.2⟩
  obtain ⟨i₃, hi₃NE, hi₃₁, hi₃₂⟩ := hex_i3
  have hi₁_ne : cfg i₁ ≠ [] := (Finset.mem_filter.mp hi₁NM).2.1
  obtain ⟨col₀, htop₁⟩ : ∃ col₀ : c, (cfg i₁).head? = some col₀ := by
    cases hL : cfg i₁ with
    | nil => exact absurd hL hi₁_ne
    | cons a _ => exact ⟨a, rfl⟩
  have htop_all : ∀ i ∈ NE, (cfg i).head? = some col₀ := by
    intro i hi
    dsimp only [NE, nonemptyStacks] at hi
    rw [Finset.mem_filter] at hi
    cases hL : cfg i with
    | nil => exact absurd hL hi.2
    | cons a _ =>
      by_contra hne
      have ha_ne : a ≠ col₀ := fun h => hne (by simp [h])
      exact htwo ⟨i, i₁, a, col₀, ha_ne, by simp [hL], htop₁⟩
  have hex_diff (i : ι) (hiNM : i ∈ NM) : ∃ x ∈ cfg i, x ≠ col₀ := by
    rw [Finset.mem_filter] at hiNM
    by_contra hnone
    push Not at hnone
    exact hiNM.2.2 ⟨col₀, hiNM.2.1, hnone⟩
  have hpref1 := takeWhile_ne_of_exists_ne (hex_diff i₁ hi₁NM)
  have hpref2 := takeWhile_ne_of_exists_ne (hex_diff i₂ hi₂NM)
  set p₁ := ((cfg i₁).takeWhile (fun x => decide (x = col₀))).length
  set p₂ := ((cfg i₂).takeWhile (fun x => decide (x = col₀))).length
  have hp₁_pos : 1 ≤ p₁ := by
    have hhd := htop₁
    cases hL : cfg i₁ with
    | nil => exact absurd hL hi₁_ne
    | cons a rest =>
      rw [hL] at hhd
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      simp [p₁, hL]
  have hp₂_pos : 1 ≤ p₂ := by
    have hi₂_ne : cfg i₂ ≠ [] := (Finset.mem_filter.mp hi₂NM).2.1
    have hhd := htop_all i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂_ne⟩)
    cases hL : cfg i₂ with
    | nil => exact absurd hL hi₂_ne
    | cons a rest =>
      rw [hL] at hhd
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      simp [p₂, hL]
  have hp₁_count : p₁ ≤ (cfg i₁).count col₀ := by
    have hpref := List.takeWhile_prefix (p := fun x => decide (x = col₀)) (l := cfg i₁)
    obtain ⟨t, ht⟩ := hpref
    have hcnt := congrArg (List.count col₀) ht
    rw [List.count_append] at hcnt
    have hall : ((cfg i₁).takeWhile (fun x => decide (x = col₀))).count col₀ = p₁ := by
      rw [List.count_eq_length]
      intro a ha
      exact (hpref1.2.1 a ha).symm
    omega
  have hp₂_count : p₂ ≤ (cfg i₂).count col₀ := by
    have hpref := List.takeWhile_prefix (p := fun x => decide (x = col₀)) (l := cfg i₂)
    obtain ⟨t, ht⟩ := hpref
    have hcnt := congrArg (List.count col₀) ht
    rw [List.count_append] at hcnt
    have hall : ((cfg i₂).takeWhile (fun x => decide (x = col₀))).count col₀ = p₂ := by
      rw [List.count_eq_length]
      intro a ha
      exact (hpref2.2.1 a ha).symm
    omega
  have hp₃_count : 1 ≤ (cfg i₃).count col₀ := by
    have hhd := htop_all i₃ hi₃NE
    cases hL : cfg i₃ with
    | nil => rw [hL] at hhd; simp at hhd
    | cons a rest =>
      rw [hL] at hhd
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      simp
  have hsum_count : p₁ + p₂ + 1 ≤ ∑ i : ι, (cfg i).count col₀ := by
    have hsub : ({i₁, i₂, i₃} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (cfg i).count col₀)
      hsub (fun _ _ _ => Nat.zero_le _)
    have hi₂₃ : i₂ ≠ i₃ := hi₃₂.symm
    have hi₁₃ : i₁ ≠ i₃ := hi₃₁.symm
    have hnot1 : i₁ ∉ ({i₂, i₃} : Finset ι) := by simp [hi₁₂, hi₁₃]
    have hnot2 : i₂ ∉ ({i₃} : Finset ι) := by simp [hi₂₃]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton] at hle
    omega
  have hsum_le : p₁ + p₂ ≤ m - 2 := by
    have := hcol col₀
    omega
  have hmin_le : min p₁ p₂ ≤ m / 2 - 1 := by omega
  have choose_side : ∀ (i_star i_other : ι), i_star ≠ i_other → i_star ∈ NM → i_other ∈ NM →
      i_star ≠ i₃ → i_other ≠ i₃ →
      ∀ (r : ℕ) (hlt : r < (cfg i_star).length), r ≤ m / 2 - 1 →
      (cfg i_star)[r]'hlt ≠ col₀ →
      ∃ ops : List ι, ValidOps cfg ops ∧ ops.length ≤ m / 2 - 1 ∧
        (CondA (popList cfg ops) ∨ CondB (popList cfg ops)) := by
    intro i_star i_other hne hNM_star hNM_other h3a h3b r hr_lt hr_le hdiff_col
    refine ⟨List.replicate r i_star, validOps_replicate hr_lt.le, by simpa using hr_le, ?_⟩
    set cfg' := popList cfg (List.replicate r i_star)
    have hcfg' : cfg' = Function.update cfg i_star ((cfg i_star).drop r) :=
      popList_replicate_self cfg i_star r
    have htop_star : (cfg' i_star).head? = some ((cfg i_star)[r]'hr_lt) := by
      rw [hcfg', Function.update_self, List.head?_drop, List.getElem?_eq_getElem hr_lt]
    have htop_other : (cfg' i_other).head? = some col₀ := by
      rw [hcfg', Function.update_of_ne hne.symm]
      exact htop_all i_other
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hNM_other).2.1⟩)
    have htwo' : HasTwoTopColors cfg' :=
      ⟨i_star, i_other, (cfg i_star)[r]'hr_lt, col₀, hdiff_col, htop_star, htop_other⟩
    have hi_star_ne' : cfg' i_star ≠ [] := by
      intro heq
      rw [heq] at htop_star
      simp at htop_star
    have hi_other_ne' : cfg' i_other ≠ [] := by
      rw [hcfg', Function.update_of_ne hne.symm]
      exact (Finset.mem_filter.mp hNM_other).2.1
    have hi₃_ne' : cfg' i₃ ≠ [] := by
      rw [hcfg', Function.update_of_ne h3a.symm]
      exact (Finset.mem_filter.mp hi₃NE).2
    have hNE' : 3 ≤ (nonemptyStacks cfg').card := by
      have hsub : ({i_star, i_other, i₃} : Finset ι) ⊆ nonemptyStacks cfg' := by
        intro j hj
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hj
        rw [nonemptyStacks, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hj with rfl | rfl | rfl <;> assumption
      have hcard3 : ({i_star, i_other, i₃} : Finset ι).card = 3 := by
        have hn1 : i_star ∉ ({i_other, i₃} : Finset ι) := by simp [hne, h3a]
        have hn2 : i_other ∉ ({i₃} : Finset ι) := by simp [h3b]
        rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
          Finset.card_singleton]
      exact hcard3 ▸ Finset.card_le_card hsub
    by_cases hNM' : 2 ≤ (Finset.univ.filter fun j => IsNonMono (cfg' j)).card
    · exact Or.inr ⟨htwo', hNE', hNM'⟩
    · left
      have hother_NM' : IsNonMono (cfg' i_other) := by
        rw [hcfg', Function.update_of_ne hne.symm]
        exact (Finset.mem_filter.mp hNM_other).2
      have hmono_star' : IsMono (cfg' i_star) := by
        by_contra hnot_mono
        have hNM_sub : ({i_star, i_other} : Finset ι) ⊆
            Finset.univ.filter fun j => IsNonMono (cfg' j) := by
          intro j hj
          rw [Finset.mem_insert, Finset.mem_singleton] at hj
          rw [Finset.mem_filter]
          rcases hj with rfl | rfl
          · exact ⟨Finset.mem_univ _, hi_star_ne', hnot_mono⟩
          · exact ⟨Finset.mem_univ _, hother_NM'⟩
        have hcard2 := Finset.card_le_card hNM_sub
        rw [Finset.card_pair hne] at hcard2
        omega
      have hex_mono₃ : ∃ j ∈ ({i_star, i_other, i₃} : Finset ι), j ≠ i_star ∧ IsMono (cfg' j) := by
        by_cases hother_j : IsMono (cfg' i_other)
        · exact absurd hother_j hother_NM'.2
        · by_cases hi3_mono : IsMono (cfg' i₃)
          · exact ⟨i₃, by simp, h3a.symm, hi3_mono⟩
          · have hNM_sub : ({i_other, i₃} : Finset ι) ⊆
                Finset.univ.filter fun j => IsNonMono (cfg' j) := by
              intro j hj
              rw [Finset.mem_insert, Finset.mem_singleton] at hj
              rw [Finset.mem_filter]
              rcases hj with rfl | rfl
              · exact ⟨Finset.mem_univ _, hother_NM'⟩
              · exact ⟨Finset.mem_univ _, hi₃_ne', hi3_mono⟩
            have hcard2 := Finset.card_le_card hNM_sub
            rw [Finset.card_pair h3b] at hcard2
            omega
      obtain ⟨j, hjmem, hjne, col_j, hjmono⟩ := hex_mono₃
      obtain ⟨col_star, hmono_col_star⟩ := hmono_star'
      have hcol_star_eq : col_star = (cfg i_star)[r]'hr_lt := by
        have hhd := htop_star
        cases hL : cfg' i_star with
        | nil => exact absurd hL hi_star_ne'
        | cons a _ =>
          rw [hL] at hhd
          simp only [List.head?_cons, Option.some.injEq] at hhd
          exact (hmono_col_star.2 a (by simp [hL])).symm.trans hhd
      have hcol_j_eq : col_j = col₀ := by
        have hjtop : (cfg' j).head? = some col₀ := by
          rw [hcfg', Function.update_of_ne (fun heq => hjne (by rw [heq]))]
          have hjNE : j ∈ NE := by
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hjmem
            rcases hjmem with rfl | rfl | rfl
            · exact absurd rfl hjne
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hNM_other).2.1⟩
            · exact hi₃NE
          exact htop_all j hjNE
        cases hL : cfg' j with
        | nil => exact absurd hL hjmono.1
        | cons a _ =>
          rw [hL] at hjtop
          simp only [List.head?_cons, Option.some.injEq] at hjtop
          exact (hjmono.2 a (by simp [hL])).symm.trans hjtop
      exact ⟨i_star, j, col_star, col_j, hjne.symm,
        by rw [hcol_star_eq, hcol_j_eq]; exact hdiff_col, hmono_col_star, hjmono⟩
  by_cases hp12 : p₁ ≤ p₂
  · exact choose_side i₁ i₂ hi₁₂ hi₁NM hi₂NM hi₃₁.symm hi₃₂.symm p₁ hpref1.1 (by omega)
      hpref1.2.2
  · exact choose_side i₂ i₁ hi₁₂.symm hi₂NM hi₁NM hi₃₂.symm hi₃₁.symm p₂ hpref2.1 (by omega)
      hpref2.2.2

/-- **Lemma 10**: From any configuration satisfying `(CondA)` or `(CondB)` whose color counts are
all strictly less than `m ≥ 2`, there is a sequence of valid top-cube removals ending with at
most `m / 2 + 1` cubes while maintaining 2 distinct top colors at every step. -/
theorem cubes_lemma_ten {ι c : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq c]
    (cfg : CubeConfig ι c) {m : ℕ} (hm : 2 ≤ m)
    (hcol : ∀ col : c, (∑ i : ι, (cfg i).count col) < m)
    (hAB : CondA cfg ∨ CondB cfg) :
    ∃ ops : List ι, ValidOps cfg ops ∧
      (∀ s ≤ ops.length, HasTwoTopColors (popList cfg (ops.take s))) ∧
      totalCubes (popList cfg ops) ≤ m / 2 + 1 := by
  classical
  have aux : ∀ n : ℕ, ∀ cfg : CubeConfig ι c, totalCubes cfg = n →
      (∀ col : c, (∑ i : ι, (cfg i).count col) < m) →
      (CondA cfg ∨ CondB cfg) →
      ∃ ops : List ι, ValidOps cfg ops ∧
        (∀ s ≤ ops.length, HasTwoTopColors (popList cfg (ops.take s))) ∧
        totalCubes (popList cfg ops) ≤ m / 2 + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro cfg htot hcol' hAB'
      by_cases hstep : ∃ i : ι, cfg i ≠ [] ∧
          (CondA (popStack cfg i) ∨ CondB (popStack cfg i))
      · obtain ⟨i, hi_ne, hAB_next⟩ := hstep
        have htot' : totalCubes (popStack cfg i) + 1 = n := htot ▸ totalCubes_popStack hi_ne
        have hcol_next : ∀ col : c, (∑ j : ι, (popStack cfg i j).count col) < m :=
          fun col => (count_popStack_le cfg i col).trans_lt (hcol' col)
        obtain ⟨ops', hval', htwo', hle'⟩ := ih (totalCubes (popStack cfg i))
          (by omega) (popStack cfg i) rfl hcol_next hAB_next
        refine ⟨i :: ops', ⟨hi_ne, hval'⟩, ?_, by simpa [popList_cons] using hle'⟩
        intro s hs
        cases s with
        | zero =>
          simp only [List.take_zero, popList_nil]
          rcases hAB' with hA | hB
          · exact condA_hasTwoTopColors hA
          · exact hB.1
        | succ s =>
          simp only [List.take_succ_cons, popList_cons]
          exact htwo' s (by simp only [List.length_cons] at hs; omega)
      · push Not at hstep
        by_cases hA : CondA cfg
        · obtain ⟨i₁, i₂, col₁, col₂, hi₁₂, hcol₁₂, h1, h2⟩ := hA
          have hA' : CondA cfg := ⟨i₁, i₂, col₁, col₂, hi₁₂, hcol₁₂, h1, h2⟩
          have hlen1 : (cfg i₁).length = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ (cfg i₁).length := by
              cases hL : cfg i₁ with
              | nil => exact absurd hL h1.1
              | cons _ rest =>
                cases rest with
                | nil => exact absurd (by simp [hL]) hne1
                | cons _ _ => simp
            have h1_tail : IsMonoCol (popStack cfg i₁ i₁) col₁ := by
              simp only [popStack, Function.update_self]
              refine ⟨?_, fun x hx => h1.2 x (List.mem_of_mem_tail hx)⟩
              intro hnil
              have := congrArg List.length hnil
              cases hL : cfg i₁ with
              | nil => exact absurd hL h1.1
              | cons _ rest =>
                simp only [hL, List.tail_cons, List.length_nil] at this
                rw [hL, List.length_cons] at hge2
                omega
            have h2_keep : IsMonoCol (popStack cfg i₁ i₂) col₂ := by
              simpa [popStack, hi₁₂.symm] using h2
            exact (hstep i₁ h1.1).1 ⟨i₁, i₂, col₁, col₂, hi₁₂, hcol₁₂, h1_tail, h2_keep⟩
          have hlen2 : (cfg i₂).length = 1 := by
            by_contra hne2
            have hge2 : 2 ≤ (cfg i₂).length := by
              cases hL : cfg i₂ with
              | nil => exact absurd hL h2.1
              | cons _ rest =>
                cases rest with
                | nil => exact absurd (by simp [hL]) hne2
                | cons _ _ => simp
            have h2_tail : IsMonoCol (popStack cfg i₂ i₂) col₂ := by
              simp only [popStack, Function.update_self]
              refine ⟨?_, fun x hx => h2.2 x (List.mem_of_mem_tail hx)⟩
              intro hnil
              have := congrArg List.length hnil
              cases hL : cfg i₂ with
              | nil => exact absurd hL h2.1
              | cons _ rest =>
                simp only [hL, List.tail_cons, List.length_nil] at this
                rw [hL, List.length_cons] at hge2
                omega
            have h1_keep : IsMonoCol (popStack cfg i₂ i₁) col₁ := by
              simpa [popStack, hi₁₂] using h1
            exact (hstep i₂ h2.1).1 ⟨i₁, i₂, col₁, col₂, hi₁₂, hcol₁₂, h1_keep, h2_tail⟩
          have hother : ∀ j : ι, j ≠ i₁ → j ≠ i₂ → cfg j = [] := by
            intro j hj1 hj2
            by_contra hjne
            have h1_keep : IsMonoCol (popStack cfg j i₁) col₁ := by
              simpa [popStack, hj1.symm] using h1
            have h2_keep : IsMonoCol (popStack cfg j i₂) col₂ := by
              simpa [popStack, hj2.symm] using h2
            exact (hstep j hjne).1 ⟨i₁, i₂, col₁, col₂, hi₁₂, hcol₁₂, h1_keep, h2_keep⟩
          have htot_eq2 : totalCubes cfg = 2 := by
            have hsub : ({i₁, i₂} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
            have hsum_zero : ∀ j ∉ ({i₁, i₂} : Finset ι), (cfg j).length = 0 := by
              intro j hj
              rw [Finset.mem_insert, Finset.mem_singleton] at hj
              push Not at hj
              rw [hother j hj.1 hj.2, List.length_nil]
            rw [totalCubes, ← Finset.sum_subset hsub (fun j _ hj => hsum_zero j hj)]
            rw [Finset.sum_pair hi₁₂, hlen1, hlen2]
          refine ⟨[], trivial, ?_, by rw [popList_nil, htot_eq2]; omega⟩
          intro s hs
          simp only [List.length_nil, Nat.le_zero] at hs
          subst hs
          rw [List.take_zero, popList_nil]
          exact condA_hasTwoTopColors hA'
        · have hB : CondB cfg := hAB'.resolve_left hA
          rcases hB with ⟨htwo, hNE3, hNM2⟩
          let NM := Finset.univ.filter fun i : ι => IsNonMono (cfg i)
          let M := Finset.univ.filter fun i : ι => IsMono (cfg i)
          change 2 ≤ NM.card at hNM2
          have hNM_eq2 : NM.card = 2 := by
            by_contra hne2
            have hNM3 : 3 ≤ NM.card := by omega
            obtain ⟨j₁, j₂, col₁, col₂, hcol₁₂, hj₁_top, hj₂_top⟩ := htwo
            have hex_i0 : ∃ i₀ ∈ NM, i₀ ≠ j₁ ∧ i₀ ≠ j₂ := by
              have hsub : ¬ NM ⊆ ({j₁, j₂} : Finset ι) := by
                intro hsub
                have := Finset.card_le_card hsub
                have h2 := Finset.card_le_two (a := j₁) (b := j₂)
                omega
              rw [Finset.not_subset] at hsub
              obtain ⟨i₀, hi₀, hnot⟩ := hsub
              rw [Finset.mem_insert, Finset.mem_singleton] at hnot
              push Not at hnot
              exact ⟨i₀, hi₀, hnot.1, hnot.2⟩
            obtain ⟨i₀, hi₀NM, hi₀₁, hi₀₂⟩ := hex_i0
            have hi₀NM' := Finset.mem_filter.mp hi₀NM
            have hi₀_tail_ne : (cfg i₀).tail ≠ [] := by
              intro hnil
              cases hL : cfg i₀ with
              | nil => exact absurd hL hi₀NM'.2.1
              | cons a rest =>
                rw [hL, List.tail_cons] at hnil
                subst hnil
                exact hi₀NM'.2.2 ⟨a, by simp [hL], fun x hx => by simpa [hL] using hx⟩
            have htwo_next : HasTwoTopColors (popStack cfg i₀) := by
              refine ⟨j₁, j₂, col₁, col₂, hcol₁₂, ?_, ?_⟩
              · simpa [popStack, hi₀₁.symm] using hj₁_top
              · simpa [popStack, hi₀₂.symm] using hj₂_top
            have hNE_next : 3 ≤ (nonemptyStacks (popStack cfg i₀)).card := by
              have hsub : nonemptyStacks cfg ⊆ nonemptyStacks (popStack cfg i₀) := by
                intro j hj
                rw [nonemptyStacks, Finset.mem_filter] at hj ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                by_cases hji : j = i₀
                · subst hji; simpa [popStack] using hi₀_tail_ne
                · simpa [popStack, hji] using hj.2
              exact hNE3.trans (Finset.card_le_card hsub)
            have hNM_next : 2 ≤
              (Finset.univ.filter fun j => IsNonMono (popStack cfg i₀ j)).card := by
              have hsub : NM.erase i₀ ⊆ Finset.univ.filter fun j => IsNonMono (popStack cfg i₀ j)
                := by
                intro j hj
                rw [Finset.mem_erase, Finset.mem_filter] at hj
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, by simpa [popStack, hj.1] using hj.2.2⟩
              have hcard_er : NM.card - 1 ≤ (NM.erase i₀).card := by
                rw [Finset.card_erase_of_mem hi₀NM]
              have := hcard_er.trans (Finset.card_le_card hsub)
              omega
            exact (hstep i₀ hi₀NM'.2.1).2 ⟨htwo_next, hNE_next, hNM_next⟩
          have hNE_eq : nonemptyStacks cfg = NM ∪ M := by
            ext i
            simp only [nonemptyStacks, NM, M, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and]
            simp only [IsNonMono]
            exact ⟨fun hne => by_cases (fun hm => Or.inr hm) (fun hnm => Or.inl ⟨hne, hnm⟩),
              fun h => h.elim And.left fun ⟨_, hc⟩ => hc.1⟩
          have hdisj : Disjoint NM M := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            rw [Finset.mem_filter] at hi1 hi2
            exact hi1.2.2 hi2.2
          have hM_ge1 : 1 ≤ M.card := by
            have hc := hNE3
            rw [hNE_eq, Finset.card_union_of_disjoint hdisj] at hc
            omega
          obtain ⟨i₀, hi₀M⟩ := Finset.card_pos.mp hM_ge1
          have hi₀M' := Finset.mem_filter.mp hi₀M
          obtain ⟨c_mono, hc_mono⟩ := hi₀M'.2
          have hM_all_col : ∀ i ∈ M, IsMonoCol (cfg i) c_mono := by
            intro i hi
            rw [Finset.mem_filter] at hi
            obtain ⟨col, hcol_i⟩ := hi.2
            by_cases hcc : col = c_mono
            · subst hcc; exact hcol_i
            · have hine : i ≠ i₀ := by
                rintro rfl
                cases hL : cfg i with
                | nil => exact absurd hL hcol_i.1
                | cons a _ =>
                  have ha1 := hcol_i.2 a (by simp [hL])
                  have ha2 := hc_mono.2 a (by simp [hL])
                  exact hcc (ha1.symm.trans ha2)
              exact absurd ⟨i, i₀, col, c_mono, hine, hcc, hcol_i, hc_mono⟩ hA
          have hM_unique_and_len : M.card = 1 ∧ (cfg i₀).length = 1 := by
            by_contra hnot
            have hcases : 2 ≤ M.card ∨ 2 ≤ (cfg i₀).length := by
              have h1 : 1 ≤ (cfg i₀).length := by
                cases hL : cfg i₀ with
                | nil => exact absurd hL hc_mono.1
                | cons _ _ => simp
              omega
            obtain ⟨j₁, j₂, col₁, col₂, hcol₁₂, hj₁_top, hj₂_top⟩ := htwo
            have hj_diff : ∃ j_star col_star, col_star ≠ c_mono ∧
                (cfg j_star).head? = some col_star := by
              by_cases hc1 : col₁ = c_mono
              · exact ⟨j₂, col₂, fun h => hcol₁₂ (hc1.trans h.symm), hj₂_top⟩
              · exact ⟨j₁, col₁, hc1, hj₁_top⟩
            obtain ⟨j_star, col_star, hcol_star, hj_star_top⟩ := hj_diff
            have hj_star_notM : j_star ∉ M := by
              intro hjM
              have hmc := hM_all_col j_star hjM
              cases hL : cfg j_star with
              | nil => exact absurd hL hmc.1
              | cons a _ =>
                rw [hL] at hj_star_top
                simp only [List.head?_cons, Option.some.injEq] at hj_star_top
                exact hcol_star (hj_star_top.symm.trans (hmc.2 a (by simp [hL])))
            have hj_star_NM : j_star ∈ NM := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, fun hm => hj_star_notM
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
              intro hnil
              rw [hnil] at hj_star_top
              simp at hj_star_top
            have hj_star_ne : j_star ≠ i₀ := fun h => hj_star_notM (h ▸ hi₀M)
            have hex_mono : ∃ i_m : ι, IsMonoCol (popStack cfg i₀ i_m) c_mono ∧ i_m ∉ NM := by
              rcases hcases with hM2 | hlen2
              · obtain ⟨i_m, hi_mM, him_ne⟩ := Finset.exists_mem_ne hM2 i₀
                refine ⟨i_m, ?_, ?_⟩
                · simpa [popStack, him_ne] using hM_all_col i_m hi_mM
                · exact fun hm => Finset.disjoint_left.mp hdisj hm hi_mM
              · refine ⟨i₀, ?_, fun hm => Finset.disjoint_left.mp hdisj hm hi₀M⟩
                simp only [popStack, Function.update_self]
                refine ⟨?_, fun x hx => hc_mono.2 x (List.mem_of_mem_tail hx)⟩
                intro hnil
                have := congrArg List.length hnil
                cases hL : cfg i₀ with
                | nil => exact absurd hL hc_mono.1
                | cons _ rest =>
                  simp only [hL, List.tail_cons, List.length_nil] at this
                  rw [hL, List.length_cons] at hlen2
                  omega
            obtain ⟨i_m, him_mono, him_notNM⟩ := hex_mono
            have him_top : (popStack cfg i₀ i_m).head? = some c_mono := by
              cases hL : popStack cfg i₀ i_m with
              | nil => exact absurd hL him_mono.1
              | cons a _ =>
                simp [him_mono.2 a (by simp [hL])]
            have htwo_next : HasTwoTopColors (popStack cfg i₀) :=
              ⟨j_star, i_m, col_star, c_mono, hcol_star,
                by simpa [popStack, hj_star_ne] using hj_star_top, him_top⟩
            have hNM_next : 2 ≤
              (Finset.univ.filter fun j => IsNonMono (popStack cfg i₀ j)).card := by
              have hsub : NM ⊆ Finset.univ.filter fun j => IsNonMono (popStack cfg i₀ j) := by
                intro j hj
                have hjne : j ≠ i₀ := fun h => Finset.disjoint_left.mp hdisj (h ▸ hj) hi₀M
                rw [Finset.mem_filter] at hj ⊢
                exact ⟨Finset.mem_univ _, by simpa [popStack, hjne] using hj.2⟩
              exact hNM_eq2 ▸ Finset.card_le_card hsub
            have hNE_next : 3 ≤ (nonemptyStacks (popStack cfg i₀)).card := by
              have hsub : insert i_m NM ⊆ nonemptyStacks (popStack cfg i₀) := by
                intro j hj
                rw [Finset.mem_insert] at hj
                rw [nonemptyStacks, Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                rcases hj with rfl | hjNM
                · exact him_mono.1
                · have hjne : j ≠ i₀ := fun h => Finset.disjoint_left.mp hdisj (h ▸ hjNM) hi₀M
                  rw [popStack, Function.update_of_ne hjne]
                  exact (Finset.mem_filter.mp hjNM).2.1
              have hcard3 : (insert i_m NM).card = 3 := by
                rw [Finset.card_insert_of_notMem him_notNM, hNM_eq2]
              exact hcard3 ▸ Finset.card_le_card hsub
            exact (hstep i₀ hc_mono.1).2 ⟨htwo_next, hNE_next, hNM_next⟩
          rcases hM_unique_and_len with ⟨hM_card1, hlen₀_1⟩
          have hM_eq : M = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₀M, fun y hy => by
            by_contra hyne
            have hpair : ({y, i₀} : Finset ι) ⊆ M := by
              intro z hz
              rw [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have := Finset.card_le_card hpair
            rw [Finset.card_pair hyne] at this
            omega⟩
          obtain ⟨i₁, i₂, hi₁₂, hNM_eq⟩ := Finset.card_eq_two.mp hNM_eq2
          have hi₁NM : i₁ ∈ NM := hNM_eq ▸ by simp
          have hi₂NM : i₂ ∈ NM := hNM_eq ▸ by simp
          have hi₁₀ : i₁ ≠ i₀ := fun h => Finset.disjoint_left.mp hdisj (h ▸ hi₁NM) hi₀M
          have hi₂₀ : i₂ ≠ i₀ := fun h => Finset.disjoint_left.mp hdisj (h ▸ hi₂NM) hi₀M
          have hNE_three : nonemptyStacks cfg = {i₁, i₂, i₀} := by
            rw [hNE_eq, hNM_eq, hM_eq]
            ext j
            simp [or_comm, or_left_comm]
          have htop₀ : (cfg i₀).head? = some c_mono := by
            cases hL : cfg i₀ with
            | nil => exact absurd hL hc_mono.1
            | cons a _ => simp [hc_mono.2 a (by simp [hL])]
          have nm_shape : ∀ (x y : ι), x ≠ y → (x = i₁ ∧ y = i₂ ∨ x = i₂ ∧ y = i₁) →
              (∃ colx, colx ≠ c_mono ∧ (cfg x).head? = some colx) →
              (∃ coly, coly ≠ c_mono ∧ (cfg y).head? = some coly) ∧
                ∀ z ∈ (cfg y).tail, z = c_mono := by
            intro x y hxy hxy_cases ⟨colx, hcolx_ne, hx_top⟩
            have hxNM : x ∈ NM := by rcases hxy_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hyNM : y ∈ NM := by rcases hxy_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hx₀ : x ≠ i₀ := by rcases hxy_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hy₀ : y ≠ i₀ := by rcases hxy_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hx_ne : cfg x ≠ [] := (Finset.mem_filter.mp hxNM).2.1
            have hy_ne : cfg y ≠ [] := (Finset.mem_filter.mp hyNM).2.1
            have hy_tail_ne : (cfg y).tail ≠ [] := by
              intro hnil
              cases hL : cfg y with
              | nil => exact absurd hL hy_ne
              | cons a rest =>
                rw [hL, List.tail_cons] at hnil
                subst hnil
                exact (Finset.mem_filter.mp hyNM).2.2 ⟨a, by simp [hL],
                  fun z hz => by simpa [hL] using hz⟩
            have htwo_next : HasTwoTopColors (popStack cfg y) :=
              ⟨x, i₀, colx, c_mono, hcolx_ne,
                by simpa [popStack, hxy] using hx_top,
                by simpa [popStack, hy₀.symm] using htop₀⟩
            have hNE_next : 3 ≤ (nonemptyStacks (popStack cfg y)).card := by
              have hsub : ({x, y, i₀} : Finset ι) ⊆ nonemptyStacks (popStack cfg y) := by
                intro j hj
                rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hj
                rw [nonemptyStacks, Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                rcases hj with rfl | rfl | rfl
                · simpa [popStack, hxy] using hx_ne
                · simpa [popStack] using hy_tail_ne
                · simpa [popStack, hy₀.symm] using hc_mono.1
              have hcard3 : ({x, y, i₀} : Finset ι).card = 3 := by
                have hn1 : x ∉ ({y, i₀} : Finset ι) := by simp [hxy, hx₀]
                have hn2 : y ∉ ({i₀} : Finset ι) := by simp [hy₀]
                rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
                  Finset.card_singleton]
              exact hcard3 ▸ Finset.card_le_card hsub
            have hy_tail_mono : IsMono (popStack cfg y y) := by
              by_contra hnot_m
              have hNM_sub : ({x, y} : Finset ι) ⊆
                  Finset.univ.filter fun j => IsNonMono (popStack cfg y j) := by
                intro j hj
                rw [Finset.mem_insert, Finset.mem_singleton] at hj
                rw [Finset.mem_filter]
                rcases hj with rfl | rfl
                · exact ⟨Finset.mem_univ _, by
                    simpa [popStack, hxy] using (Finset.mem_filter.mp hxNM).2⟩
                · exact ⟨Finset.mem_univ _, by simpa [popStack] using hy_tail_ne, hnot_m⟩
              have hcard2 := Finset.card_le_card hNM_sub
              rw [Finset.card_pair hxy] at hcard2
              exact (hstep y hy_ne).2 ⟨htwo_next, hNE_next, hcard2⟩
            obtain ⟨col_tail, hcol_tail⟩ := hy_tail_mono
            have hcol_tail_eq : col_tail = c_mono := by
              by_contra hne_ct
              have hi₀_keep : IsMonoCol (popStack cfg y i₀) c_mono := by
                simpa [popStack, hy₀.symm] using hc_mono
              exact (hstep y hy_ne).1 ⟨y, i₀, col_tail, c_mono, hy₀, hne_ct, hcol_tail, hi₀_keep⟩
            rw [hcol_tail_eq] at hcol_tail
            have hy_tail_all : ∀ z ∈ (cfg y).tail, z = c_mono := by
              intro z hz
              exact hcol_tail.2 z (by simpa [popStack] using hz)
            cases hL : cfg y with
            | nil => exact absurd hL hy_ne
            | cons a rest =>
              have ha_ne : a ≠ c_mono := by
                intro ha_eq
                apply (Finset.mem_filter.mp hyNM).2.2
                refine ⟨c_mono, hy_ne, fun z hz => ?_⟩
                rw [hL, List.mem_cons] at hz
                rcases hz with rfl | hzr
                · exact ha_eq
                · exact hy_tail_all z (by simp [hL, hzr])
              exact ⟨⟨a, ha_ne, by simp⟩, fun z hz => hy_tail_all z (by simpa [hL] using hz)⟩
          obtain ⟨j₁, j₂, col₁, col₂, hcol₁₂, hj₁_top, hj₂_top⟩ := htwo
          have hj_diff : ∃ j_star col_star, col_star ≠ c_mono ∧
              (cfg j_star).head? = some col_star := by
            by_cases hc1 : col₁ = c_mono
            · exact ⟨j₂, col₂, fun h => hcol₁₂ (hc1.trans h.symm), hj₂_top⟩
            · exact ⟨j₁, col₁, hc1, hj₁_top⟩
          obtain ⟨j_star, col_star, hcol_star, hj_star_top⟩ := hj_diff
          have hj_star_NM : j_star ∈ NM := by
            have hj_star_ne : cfg j_star ≠ [] :=
              fun h => by rw [h] at hj_star_top; simp at hj_star_top
            have hj_star_NE : j_star ∈ nonemptyStacks cfg :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_star_ne⟩
            rw [hNE_eq, Finset.mem_union] at hj_star_NE
            rcases hj_star_NE with h | hM
            · exact h
            · rw [hM_eq, Finset.mem_singleton] at hM
              subst hM
              rw [htop₀, Option.some.injEq] at hj_star_top
              exact absurd hj_star_top.symm hcol_star
          rw [hNM_eq, Finset.mem_insert, Finset.mem_singleton] at hj_star_NM
          have ⟨hshape1, hshape2⟩ :
              ((∃ col₁, col₁ ≠ c_mono ∧ (cfg i₁).head? = some col₁) ∧
                ∀ z ∈ (cfg i₁).tail, z = c_mono) ∧
              ((∃ col₂, col₂ ≠ c_mono ∧ (cfg i₂).head? = some col₂) ∧
                ∀ z ∈ (cfg i₂).tail, z = c_mono) := by
            rcases hj_star_NM with rfl | rfl
            · have s2 := nm_shape j_star i₂ hi₁₂ (Or.inl ⟨rfl, rfl⟩)
                ⟨col_star, hcol_star, hj_star_top⟩
              have s1 := nm_shape i₂ j_star hi₁₂.symm (Or.inr ⟨rfl, rfl⟩) s2.1
              exact ⟨s1, s2⟩
            · have s1 := nm_shape j_star i₁ hi₁₂.symm (Or.inr ⟨rfl, rfl⟩)
                ⟨col_star, hcol_star, hj_star_top⟩
              have s2 := nm_shape i₁ j_star hi₁₂ (Or.inl ⟨rfl, rfl⟩) s1.1
              exact ⟨s1, s2⟩
          have hcnt1 : (cfg i₁).length - 1 ≤ (cfg i₁).count c_mono := by
            cases hL : cfg i₁ with
            | nil => exact absurd hL (Finset.mem_filter.mp hi₁NM).2.1
            | cons a rest =>
              have htail : rest.count c_mono = rest.length := by
                rw [List.count_eq_length]
                intro z hz
                exact (hshape1.2 z (by simp [hL, hz])).symm
              simp only [List.length_cons, Nat.add_sub_cancel, List.count_cons, ← htail]
              omega
          have hcnt2 : (cfg i₂).length - 1 ≤ (cfg i₂).count c_mono := by
            cases hL : cfg i₂ with
            | nil => exact absurd hL (Finset.mem_filter.mp hi₂NM).2.1
            | cons a rest =>
              have htail : rest.count c_mono = rest.length := by
                rw [List.count_eq_length]
                intro z hz
                exact (hshape2.2 z (by simp [hL, hz])).symm
              simp only [List.length_cons, Nat.add_sub_cancel, List.count_cons, ← htail]
              omega
          have hcnt0 : (cfg i₀).count c_mono = 1 := by
            have hall : (cfg i₀).count c_mono = (cfg i₀).length := by
              rw [List.count_eq_length]
              intro z hz
              exact (hc_mono.2 z hz).symm
            omega
          have hsum_c : ((cfg i₁).length - 1) + ((cfg i₂).length - 1) + 1 ≤
              ∑ i : ι, (cfg i).count c_mono := by
            have hsub : ({i₁, i₂, i₀} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (cfg i).count c_mono)
              hsub (fun _ _ _ => Nat.zero_le _)
            have hn1 : i₁ ∉ ({i₂, i₀} : Finset ι) := by simp [hi₁₂, hi₁₀]
            have hn2 : i₂ ∉ ({i₀} : Finset ι) := by simp [hi₂₀]
            rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton] at hle
            omega
          have hsum_len : (cfg i₁).length - 1 + ((cfg i₂).length - 1) ≤ m - 2 := by
            have := hcol' c_mono
            omega
          have hlen1_pos : 1 ≤ (cfg i₁).length := by
            cases hL : cfg i₁ with
            | nil => exact absurd hL (Finset.mem_filter.mp hi₁NM).2.1
            | cons _ _ => simp
          have hlen2_pos : 1 ≤ (cfg i₂).length := by
            cases hL : cfg i₂ with
            | nil => exact absurd hL (Finset.mem_filter.mp hi₂NM).2.1
            | cons _ _ => simp
          have htot_three : totalCubes cfg =
              (cfg i₁).length + (cfg i₂).length + (cfg i₀).length := by
            have hsub : ({i₁, i₂, i₀} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
            have hzero : ∀ j ∉ ({i₁, i₂, i₀} : Finset ι), (cfg j).length = 0 := by
              intro j hj
              rw [← hNE_three] at hj
              have hnil : cfg j = [] := by
                by_contra hjne
                exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩)
              rw [hnil, List.length_nil]
            rw [totalCubes, ← Finset.sum_subset hsub (fun j _ hj => hzero j hj)]
            have hn1 : i₁ ∉ ({i₂, i₀} : Finset ι) := by simp [hi₁₂, hi₁₀]
            have hn2 : i₂ ∉ ({i₀} : Finset ι) := by simp [hi₂₀]
            rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
            omega
          have empty_one_side : ∀ (i_keep i_pop : ι), i_keep ≠ i_pop → i_keep ≠ i₀ →
              (i_keep = i₁ ∧ i_pop = i₂ ∨ i_keep = i₂ ∧ i_pop = i₁) →
              (cfg i_keep).length ≤ m / 2 →
              ∃ ops : List ι, ValidOps cfg ops ∧
                (∀ s ≤ ops.length, HasTwoTopColors (popList cfg (ops.take s))) ∧
                totalCubes (popList cfg ops) ≤ m / 2 + 1 := by
            intro i_keep i_pop hkp hk₀ hk_cases hlen_keep
            have hkeep_top : ∃ col_k, col_k ≠ c_mono ∧ (cfg i_keep).head? = some col_k := by
              rcases hk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hshape1.1
              · exact hshape2.1
            obtain ⟨col_k, hcol_k_ne, hcol_k_top⟩ := hkeep_top
            have hpop_zero : i_pop ≠ i₀ := by
              rcases hk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            let r := (cfg i_pop).length
            refine ⟨List.replicate r i_pop, validOps_replicate le_rfl, ?_, ?_⟩
            · intro s hs
              rw [List.length_replicate] at hs
              rw [List.take_replicate, min_eq_left hs, popList_replicate_self]
              exact ⟨i_keep, i₀, col_k, c_mono, hcol_k_ne,
                by simpa [Function.update_of_ne hkp] using hcol_k_top,
                by simpa [Function.update_of_ne hpop_zero.symm] using htop₀⟩
            · have hval := validOps_replicate (cfg := cfg) (i := i_pop) (r := r) le_rfl
              have hlen_tot := totalCubes_popList hval
              rw [List.length_replicate] at hlen_tot
              rcases hk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          by_cases h12 : (cfg i₁).length ≤ (cfg i₂).length
          · exact empty_one_side i₁ i₂ hi₁₂ hi₁₀ (Or.inl ⟨rfl, rfl⟩) (by omega)
          · exact empty_one_side i₂ i₁ hi₁₂.symm hi₂₀ (Or.inr ⟨rfl, rfl⟩) (by omega)
  exact aux (totalCubes cfg) cfg rfl hcol hAB

end Papers.lipics_itcs_2023_43
