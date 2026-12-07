module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritram Dhar, Avi Mukhopadhyay, "A
   bijective proof of an identity of Berkovich and Uncu", arXiv:2309.07785,
   https://arxiv.org/abs/2309.07785v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Bounds.Basic
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.Partitions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `(a, b)`-Sequences, Chu's Durfee Rectangles, and Block Diagram Double Covering

This module formalizes Section 2.1 and the Durfee-rectangle and block-covering
prerequisites of Section 2.2 of Aritram Dhar and Avi Mukhopadhyay,
*"A bijective proof of an identity of Berkovich and Uncu"* (`arXiv:2309.07785v3`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2309_07785.seqAltSum`: alternating sum $\sum_{i=1}^l (-1)^i d_i$.
* `Papers.arxiv_2309_07785.IsABSequence`, `Papers.arxiv_2309_07785.ABSequence`,
  `Papers.arxiv_2309_07785.IsFuTangSequence`, `Papers.arxiv_2309_07785.FuTangSequence`:
  Fu–Tang unimodal $(a, b)$-sequences $\mathcal{S}_{a, b}$ and $\mathcal{S}$, plus `seqParamA`,
  `seqParamB`, and `IsABSequence.unique_ab`.
* `Papers.arxiv_2309_07785.FitsDurfeeRect`, `Papers.arxiv_2309_07785.durfeeRectHeight`:
  Chu's $k$-Durfee rectangle height for a `YoungDiagram`.
* `Papers.arxiv_2309_07785.IsInPab`, `Papers.arxiv_2309_07785.PabPartition`: the target
  partition class $\mathcal{P}_{a, b}$.
* `Papers.arxiv_2309_07785.blockArea`, `Papers.arxiv_2309_07785.cellBlockIndex`,
  `Papers.arxiv_2309_07785.cellBlockOffset`, `Papers.arxiv_2309_07785.cellBlockEquiv`,
  `Papers.arxiv_2309_07785.doublyCoveredCount`: block diagram decomposition, cell bijection, and
  doubly-covered (green) cell counts $b_i$ with their double-counting sum identity.

## Source correspondence

* Section 2.1: `IsABSequence`, `ABSequence`, `FuTangSequence`, `seqParamA`, `seqParamB`,
  `example_s21_isABSequence`, `example_s21_length`.
* Section 2.2: `FitsDurfeeRect`, `durfeeRectHeight`, `IsInPab`, `PabPartition`,
  `blockArea`, `cellBlockIndex`, `cellBlockOffset`, `cellBlockEquiv`, `doublyCoveredCount`, and
  `IsABSequence.doublyCoveredCount_*`.
-/

@[expose] public section

namespace Papers.arxiv_2309_07785

/-! ### Alternating sums and `(a, b)`-sequences -/

/-- The alternating sum $\sum_{i=1}^l (-1)^i d_i$ of a finite sequence $d = [d_1, \dots, d_l]$. -/
def seqAltSum : List ℕ → ℤ
  | [] => 0
  | x :: xs => -(x : ℤ) - seqAltSum xs

/-- Unfolding equation for `seqAltSum`. -/
theorem seqAltSum_def (d : List ℕ) :
    seqAltSum d = match d with | [] => 0 | x :: xs => -(x : ℤ) - seqAltSum xs := by
  cases d <;> rfl

/-- The alternating sum of the empty sequence is zero. -/
@[simp, grind =]
theorem seqAltSum_nil : seqAltSum [] = 0 := rfl

/-- Recurrence for `seqAltSum` on a non-empty list `x :: xs`. -/
@[simp, grind =]
theorem seqAltSum_cons (x : ℕ) (xs : List ℕ) :
    seqAltSum (x :: xs) = -(x : ℤ) - seqAltSum xs := rfl

/-- Alternating sum of a singleton list `[x]`. -/
theorem seqAltSum_singleton (x : ℕ) : seqAltSum [x] = -(x : ℤ) := by simp

/-- Alternating sum distributes across list concatenation with parity sign `(-1) ^ u.length`. -/
theorem seqAltSum_append (u v : List ℕ) :
    seqAltSum (u ++ v) = seqAltSum u + (-1 : ℤ) ^ u.length * seqAltSum v := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, seqAltSum_cons, List.length_cons, pow_succ, ih]; ring

/-- Explicit range-sum formula for `seqAltSum`: $\sum_{i=0}^{l-1} (-1)^{i+1} d_i$. -/
theorem seqAltSum_eq_sum_range (d : List ℕ) :
    seqAltSum d = ∑ i ∈ Finset.range d.length, (-1 : ℤ) ^ (i + 1) * (d.getD i 0 : ℤ) := by
  induction d using List.reverseRecOn with
  | nil => simp
  | append_singleton u x ih =>
    rw [seqAltSum_append, seqAltSum_singleton, List.length_append, List.length_singleton,
      Finset.sum_range_succ, ih]
    have hlast : (u ++ [x]).getD u.length 0 = x := by simp
    rw [hlast]
    have hcongr :
        ∑ i ∈ Finset.range u.length, (-1 : ℤ) ^ (i + 1) * ((u ++ [x]).getD i 0 : ℤ) =
          ∑ i ∈ Finset.range u.length, (-1 : ℤ) ^ (i + 1) * (u.getD i 0 : ℤ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
        List.getD_eq_getElem _ _ hi]
    rw [hcongr]; ring

/-- Explicit `Fin`-sum formula for `seqAltSum` applied to `List.ofFn f`. -/
theorem seqAltSum_ofFn {n : ℕ} (f : Fin n → ℕ) :
    seqAltSum (List.ofFn f) = ∑ i : Fin n, (-1 : ℤ) ^ ((i : ℕ) + 1) * (f i : ℤ) := by
  rw [seqAltSum_eq_sum_range, List.length_ofFn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) < (List.ofFn f).length := by simp
  rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]

/-- Predicate characterizing Fu–Tang $(a, b)$-sequences. -/
def IsABSequence (a b : ℕ) (d : List ℕ) : Prop :=
  1 ≤ b ∧ b ≤ d.length ∧
    (∀ (i : ℕ) (hi : i < d.length), i < b → d[i] = a + i + 1) ∧
    (∀ (i j : ℕ) (hi : i < d.length) (hj : j < d.length),
      b - 1 ≤ i → i ≤ j → 1 ≤ d[j] ∧ d[j] ≤ d[i]) ∧
    seqAltSum d = 0

/-- Definitional unfolding of `IsABSequence`. -/
theorem isABSequence_def (a b : ℕ) (d : List ℕ) :
    IsABSequence a b d =
      (1 ≤ b ∧ b ≤ d.length ∧
        (∀ (i : ℕ) (hi : i < d.length), i < b → d[i] = a + i + 1) ∧
        (∀ (i j : ℕ) (hi : i < d.length) (hj : j < d.length),
          b - 1 ≤ i → i ≤ j → 1 ≤ d[j] ∧ d[j] ≤ d[i]) ∧
        seqAltSum d = 0) := rfl

/-- Equivalence characterization of `IsABSequence`. -/
theorem isABSequence_iff (a b : ℕ) (d : List ℕ) :
    IsABSequence a b d ↔
      1 ≤ b ∧ b ≤ d.length ∧
        (∀ (i : ℕ) (hi : i < d.length), i < b → d[i] = a + i + 1) ∧
        (∀ (i j : ℕ) (hi : i < d.length) (hj : j < d.length),
          b - 1 ≤ i → i ≤ j → 1 ≤ d[j] ∧ d[j] ≤ d[i]) ∧
        seqAltSum d = 0 := Iff.rfl

/-- Computable decidability of `IsABSequence a b d`. -/
instance instDecidableIsABSequence (a b : ℕ) (d : List ℕ) : Decidable (IsABSequence a b d) :=
  decidable_of_iff
    (1 ≤ b ∧ b ≤ d.length ∧
      (∀ i : Fin d.length, i.1 < b → d[i.1]'i.2 = a + i.1 + 1) ∧
      (∀ i j : Fin d.length,
        b - 1 ≤ i.1 → i.1 ≤ j.1 → 1 ≤ d[j.1]'j.2 ∧ d[j.1]'j.2 ≤ d[i.1]'i.2) ∧
      seqAltSum d = 0)
    ⟨fun ⟨hb1, hbl, h1, h2, h3⟩ =>
      ⟨hb1, hbl, fun i hi => h1 ⟨i, hi⟩, fun i j hi hj => h2 ⟨i, hi⟩ ⟨j, hj⟩, h3⟩,
     fun ⟨hb1, hbl, h1, h2, h3⟩ =>
      ⟨hb1, hbl, fun i => h1 i.1 i.2, fun i j => h2 i.1 j.1 i.2 j.2, h3⟩⟩

/-- One-indexed characterization of `IsABSequence`. -/
theorem isABSequence_iff_oneIndexed (a b : ℕ) (d : List ℕ) :
    IsABSequence a b d ↔
      1 ≤ b ∧ b ≤ d.length ∧
        (∀ i, 1 ≤ i → i ≤ b → d.getD (i - 1) 0 = a + i) ∧
        (∀ i j, b ≤ i → i ≤ j → j ≤ d.length →
          1 ≤ d.getD (j - 1) 0 ∧ d.getD (j - 1) 0 ≤ d.getD (i - 1) 0) ∧
        seqAltSum d = 0 := by
  constructor
  · rintro ⟨hb1, hbl, hinc, hdec, halt⟩
    refine ⟨hb1, hbl, ?_, ?_, halt⟩
    · intro i hi1 hib; have hlt : i - 1 < d.length := by omega
      rw [List.getD_eq_getElem _ _ hlt, hinc (i - 1) hlt (by omega)]; omega
    · intro i j hbi hij hjl; have hi_lt : i - 1 < d.length := by omega
      have hj_lt : j - 1 < d.length := by omega
      rw [List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hj_lt]
      exact hdec (i - 1) (j - 1) hi_lt hj_lt (by omega) (by omega)
  · rintro ⟨hb1, hbl, hinc, hdec, halt⟩
    refine ⟨hb1, hbl, ?_, ?_, halt⟩
    · intro i hi hib
      have h := hinc (i + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi] at h; omega
    · intro i j hi hj hbi hij
      have h := hdec (i + 1) (j + 1) (by omega) (by omega) (by omega)
      simpa only [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ hj] using h

/-- Every entry of an `(a, b)`-sequence is positive. -/
theorem IsABSequence.getElem_pos {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d)
    {i : ℕ} (hi : i < d.length) : 1 ≤ d[i] := by
  rcases hd with ⟨hb1, hbl, hinc, hdec, -⟩
  by_cases hib : i < b
  · have := hinc i hi hib; omega
  · exact (hdec i i hi hi (by omega) le_rfl).1

/-- The type $\mathcal{S}_{a, b}$ of all `(a, b)`-sequences. -/
def ABSequence (a b : ℕ) : Type := {d : List ℕ // IsABSequence a b d}

/-- Predicate characterizing membership in $\mathcal{S} = \{\varepsilon\} \cup \bigcup_{a \ge 0,
b \ge 1} \mathcal{S}_{a, b}$. -/
def IsFuTangSequence (d : List ℕ) : Prop := d = [] ∨ ∃ a b, IsABSequence a b d

/-- Definitional unfolding of `IsFuTangSequence`. -/
theorem isFuTangSequence_def (d : List ℕ) :
    IsFuTangSequence d = (d = [] ∨ ∃ a b, IsABSequence a b d) := rfl

/-- Equivalence characterization of `IsFuTangSequence`. -/
@[simp, grind =]
theorem isFuTangSequence_iff (d : List ℕ) :
    IsFuTangSequence d ↔ d = [] ∨ ∃ a b, IsABSequence a b d := Iff.rfl

/-- The type $\mathcal{S}$ of Fu–Tang unimodal alternating-zero sequences (including `[]`). -/
def FuTangSequence : Type := {d : List ℕ // IsFuTangSequence d}

/-- The parameters `(a, b)` of an `(a, b)`-sequence are uniquely determined by `d`. -/
theorem IsABSequence.unique_ab {a₁ b₁ a₂ b₂ : ℕ} {d : List ℕ}
    (h₁ : IsABSequence a₁ b₁ d) (h₂ : IsABSequence a₂ b₂ d) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h₁ with ⟨hb₁, hbl₁, hinc₁, hdec₁, -⟩
  rcases h₂ with ⟨hb₂, hbl₂, hinc₂, hdec₂, -⟩
  have h0 : 0 < d.length := by omega
  have ha₁ : d[0] = a₁ + 1 := by simpa using hinc₁ 0 h0 hb₁
  have ha₂ : d[0] = a₂ + 1 := by simpa using hinc₂ 0 h0 hb₂
  have ha : a₁ = a₂ := by omega
  subst ha; refine ⟨rfl, ?_⟩
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have hb₁_lt : b₁ < d.length := lt_of_lt_of_le hlt hbl₂
    have hb₁_pred : b₁ - 1 < d.length := by omega
    have hpeak : d[b₁ - 1] = a₁ + b₁ := by have := hinc₁ (b₁ - 1) hb₁_pred (by omega); omega
    have hnext : d[b₁] = a₁ + b₁ + 1 := hinc₂ b₁ hb₁_lt hlt
    have hle : d[b₁] ≤ d[b₁ - 1] := (hdec₁ (b₁ - 1) b₁ hb₁_pred hb₁_lt le_rfl (by omega)).2
    omega
  · rfl
  · have hb₂_lt : b₂ < d.length := lt_of_lt_of_le hgt hbl₁
    have hb₂_pred : b₂ - 1 < d.length := by omega
    have hpeak : d[b₂ - 1] = a₁ + b₂ := by have := hinc₂ (b₂ - 1) hb₂_pred (by omega); omega
    have hnext : d[b₂] = a₁ + b₂ + 1 := hinc₁ b₂ hb₂_lt hgt
    have hle : d[b₂] ≤ d[b₂ - 1] := (hdec₂ (b₂ - 1) b₂ hb₂_pred hb₂_lt le_rfl (by omega)).2
    omega

/-- Recovery of the initial offset parameter $a(\Delta) = d_1 - 1$ from a list `d`. -/
def seqParamA (d : List ℕ) : ℕ := d.headD 1 - 1

/-- Definitional unfolding of `seqParamA`. -/
theorem seqParamA_def (d : List ℕ) : seqParamA d = d.headD 1 - 1 := rfl

/-- Recovery of the peak index parameter $b(\Delta)$. -/
def seqParamB (d : List ℕ) : ℕ :=
  (List.range d.length).countP fun i ↦ ∀ j ≤ i, d.getD j 0 = seqParamA d + j + 1

/-- Definitional unfolding of `seqParamB`. -/
theorem seqParamB_def (d : List ℕ) :
    seqParamB d =
      (List.range d.length).countP fun i ↦ ∀ j ≤ i, d.getD j 0 = seqParamA d + j + 1 := rfl

/-- For any `d` satisfying `IsABSequence a b d`, `seqParamA d = a`. -/
theorem IsABSequence.seqParamA_eq {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d) :
    seqParamA d = a := by
  rcases hd with ⟨hb1, hbl, hinc, -, -⟩
  cases d with
  | nil => simp at hbl; omega
  | cons x xs =>
    have hx := hinc 0 (by simp) hb1
    simp only [List.getElem_cons_zero, Nat.add_zero] at hx
    simp [seqParamA, hx]

/-- For any `d` satisfying `IsABSequence a b d`, `seqParamB d = b`. -/
theorem IsABSequence.seqParamB_eq {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d) :
    seqParamB d = b := by
  have ha : seqParamA d = a := hd.seqParamA_eq
  rcases hd with ⟨hb1, hbl, hinc, hdec, -⟩
  rw [seqParamB, ha]
  have hsplit : List.range d.length =
      List.range b ++ (List.range (d.length - b)).map (b + ·) := by
    have hdlen : d.length = b + (d.length - b) := by omega
    conv_lhs => rw [hdlen, List.range_add]
  rw [hsplit, List.countP_append]
  have hleft :
      (List.range b).countP (fun i ↦ ∀ j ≤ i, decide (d.getD j 0 = a + j + 1)) = b := by
    rw [List.countP_eq_length.mpr, List.length_range]
    intro i hi; rw [List.mem_range] at hi; simp only [decide_eq_true_eq]
    intro j hji; have hj_lt : j < d.length := by omega
    rw [List.getD_eq_getElem _ _ hj_lt]; exact hinc j hj_lt (by omega)
  have hright :
      ((List.range (d.length - b)).map (b + ·)).countP
        (fun i ↦ ∀ j ≤ i, decide (d.getD j 0 = a + j + 1)) = 0 := by
    rw [List.countP_eq_zero]; intro i hi; rw [List.mem_map] at hi
    rcases hi with ⟨k, hk, rfl⟩; rw [List.mem_range] at hk
    simp only [decide_eq_true_eq, not_forall]; refine ⟨b, by omega, ?_⟩
    have hb_lt : b < d.length := by omega
    have hbp_lt : b - 1 < d.length := by omega
    rw [List.getD_eq_getElem _ _ hb_lt]
    have hpeak : d[b - 1] = a + b := by have := hinc (b - 1) hbp_lt (by omega); omega
    have hle : d[b] ≤ d[b - 1] := (hdec (b - 1) b hbp_lt hb_lt le_rfl (by omega)).2
    omega
  convert Nat.add_zero b
  · convert hleft using 2; ext i; simp
  · convert hright using 2; ext i; simp

/-- Combined parameter recovery for an `(a, b)`-sequence. -/
theorem IsABSequence.seqParam_eq {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d) :
    seqParamA d = a ∧ seqParamB d = b := ⟨hd.seqParamA_eq, hd.seqParamB_eq⟩

/-- Benchmark example: `[5, 6, 7, 8, 3, 3, 2, 2, 2, 1, 1]` is a `(4, 4)`-sequence. -/
theorem example_s21_isABSequence : IsABSequence 4 4 [5, 6, 7, 8, 3, 3, 2, 2, 2, 1, 1] := by decide

/-- The benchmark `(4, 4)`-sequence `[5, 6, 7, 8, 3, 3, 2, 2, 2, 1, 1]` has length `11`. -/
theorem example_s21_length : [5, 6, 7, 8, 3, 3, 2, 2, 2, 1, 1].length = 11 := rfl

/-! ### Chu's `k`-Durfee rectangles and the partition class `\mathcal{P}_{a, b}` -/

/-- Predicate asserting that an $i \times (i + k)$ rectangle fits inside `μ`. -/
def FitsDurfeeRect (k : ℤ) (μ : YoungDiagram) (i : ℕ) : Prop :=
  i = 0 ∨ (0 ≤ (i : ℤ) + k ∧ ∀ r < i, (i : ℤ) + k ≤ (μ.rowLen r : ℤ))

/-- Definitional unfolding of `FitsDurfeeRect`. -/
theorem fitsDurfeeRect_def (k : ℤ) (μ : YoungDiagram) (i : ℕ) :
    FitsDurfeeRect k μ i =
      (i = 0 ∨ (0 ≤ (i : ℤ) + k ∧ ∀ r < i, (i : ℤ) + k ≤ (μ.rowLen r : ℤ))) := rfl

/-- Equivalence characterization of `FitsDurfeeRect`. -/
@[simp, grind =]
theorem fitsDurfeeRect_iff (k : ℤ) (μ : YoungDiagram) (i : ℕ) :
    FitsDurfeeRect k μ i ↔
      i = 0 ∨ (0 ≤ (i : ℤ) + k ∧ ∀ r < i, (i : ℤ) + k ≤ (μ.rowLen r : ℤ)) := Iff.rfl

/-- Height `0` trivially satisfies `FitsDurfeeRect`. -/
theorem fitsDurfeeRect_zero (k : ℤ) (μ : YoungDiagram) : FitsDurfeeRect k μ 0 := Or.inl rfl

/-- Computable decidability of `FitsDurfeeRect k μ i`. -/
instance instDecidableFitsDurfeeRect (k : ℤ) (μ : YoungDiagram) (i : ℕ) :
    Decidable (FitsDurfeeRect k μ i) :=
  decidable_of_iff
    (i = 0 ∨ (0 ≤ (i : ℤ) + k ∧ ∀ r : Fin i, (i : ℤ) + k ≤ (μ.rowLen r.1 : ℤ)))
    ⟨fun h => h.imp id fun ⟨h0, hr⟩ => ⟨h0, fun r hri => hr ⟨r, hri⟩⟩,
     fun h => h.imp id fun ⟨h0, hr⟩ => ⟨h0, fun r => hr r.1 r.2⟩⟩

private theorem fitsDurfeeRect_le_bound {k : ℤ} {μ : YoungDiagram} {i : ℕ}
    (h : FitsDurfeeRect k μ i) : i ≤ max (μ.colLen 0) (-k).toNat := by
  rcases h with rfl | ⟨hnonneg, hrows⟩
  · exact Nat.zero_le _
  · by_contra! hgt
    have hi_col : μ.colLen 0 < i := (le_max_left _ _).trans_lt hgt
    have hi_neg : (-k).toNat < i := (le_max_right _ _).trans_lt hgt
    have hpos_width : 1 ≤ (i : ℤ) + k := by omega
    have hrow_zero : μ.rowLen (i - 1) = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
    have hle := hrows (i - 1) (by omega)
    rw [hrow_zero] at hle; omega

/-- Height of Chu's $k$-Durfee rectangle of a Young diagram `μ`. -/
def durfeeRectHeight (k : ℤ) (μ : YoungDiagram) : ℕ :=
  ((Finset.Iic (max (μ.colLen 0) (-k).toNat)).filter (FitsDurfeeRect k μ)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), fitsDurfeeRect_zero k μ⟩⟩

/-- Definitional unfolding of `durfeeRectHeight`. -/
theorem durfeeRectHeight_def (k : ℤ) (μ : YoungDiagram) :
    durfeeRectHeight k μ =
      ((Finset.Iic (max (μ.colLen 0) (-k).toNat)).filter (FitsDurfeeRect k μ)).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), fitsDurfeeRect_zero k μ⟩⟩ :=
  rfl

/-- `durfeeRectHeight k μ` is the greatest `i : ℕ` satisfying `FitsDurfeeRect k μ i`. -/
theorem isGreatest_durfeeRectHeight (k : ℤ) (μ : YoungDiagram) :
    IsGreatest {i : ℕ | FitsDurfeeRect k μ i} (durfeeRectHeight k μ) := by
  constructor
  · have hmem := Finset.max'_mem
      ((Finset.Iic (max (μ.colLen 0) (-k).toNat)).filter (FitsDurfeeRect k μ))
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), fitsDurfeeRect_zero k μ⟩⟩
    exact (Finset.mem_filter.mp hmem).2
  · intro i hi
    exact Finset.le_max' _ i
      (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (fitsDurfeeRect_le_bound hi), hi⟩)

/-- `durfeeRectHeight k μ` satisfies `FitsDurfeeRect k μ`. -/
theorem fitsDurfeeRect_durfeeRectHeight (k : ℤ) (μ : YoungDiagram) :
    FitsDurfeeRect k μ (durfeeRectHeight k μ) := (isGreatest_durfeeRectHeight k μ).1

/-- Any `i` fitting as a $k$-Durfee rectangle in `μ` is at most `durfeeRectHeight k μ`. -/
theorem le_durfeeRectHeight {k : ℤ} {μ : YoungDiagram} {i : ℕ} (hi : FitsDurfeeRect k μ i) :
    i ≤ durfeeRectHeight k μ := (isGreatest_durfeeRectHeight k μ).2 hi

/-- For `0 ≤ k`, `durfeeRectHeight k μ ≤ μ.colLen 0`. -/
theorem durfeeRectHeight_le_colLen_zero {k : ℤ} (hk : 0 ≤ k) (μ : YoungDiagram) :
    durfeeRectHeight k μ ≤ μ.colLen 0 := by
  rw [durfeeRectHeight_def]
  have hmem := Finset.max'_mem
    ((Finset.Iic (max (μ.colLen 0) (-k).toNat)).filter (FitsDurfeeRect k μ))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), fitsDurfeeRect_zero k μ⟩⟩
  have hle := Finset.mem_Iic.mp (Finset.mem_filter.mp hmem).1
  have hneg : (-k).toNat = 0 := by omega
  omega

/-- For non-negative `a : ℕ`, `FitsDurfeeRect (a : ℤ) μ i` holds iff
`i = 0 ∨ a + i ≤ μ.rowLen (i - 1)`. -/
theorem fitsDurfeeRect_natCast_iff (a : ℕ) (μ : YoungDiagram) (i : ℕ) :
    FitsDurfeeRect (a : ℤ) μ i ↔ i = 0 ∨ a + i ≤ μ.rowLen (i - 1) := by
  rw [fitsDurfeeRect_iff]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · constructor
    · rintro (rfl | ⟨-, hr⟩); · omega
      · right; have h := hr (i - 1) (by omega); omega
    · rintro (rfl | hlen); · omega
      · right; refine ⟨by omega, fun r hri => ?_⟩
        have hanti : μ.rowLen (i - 1) ≤ μ.rowLen r := μ.rowLen_anti r (i - 1) (by omega); omega

/-- Downward monotonicity of `FitsDurfeeRect (a : ℤ) μ` for `a : ℕ`. -/
theorem fitsDurfeeRect_natCast_anti (a : ℕ) (μ : YoungDiagram) {i j : ℕ} (hij : i ≤ j)
    (hj : FitsDurfeeRect (a : ℤ) μ j) : FitsDurfeeRect (a : ℤ) μ i := by
  rw [fitsDurfeeRect_natCast_iff] at hj ⊢
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact Or.inl rfl
  · rcases hj with rfl | hjlen; · omega
    · right; have hanti := μ.rowLen_anti (i - 1) (j - 1) (by omega); omega

/-- Exact row-length characterization of `durfeeRectHeight (a : ℤ) μ = m` for `m ≥ 1`. -/
theorem durfeeRectHeight_natCast_eq_iff (a : ℕ) (μ : YoungDiagram) {m : ℕ} (hm : 1 ≤ m) :
    durfeeRectHeight (a : ℤ) μ = m ↔ a + m ≤ μ.rowLen (m - 1) ∧ μ.rowLen m ≤ a + m := by
  constructor
  · rintro rfl
    have hfit := (fitsDurfeeRect_natCast_iff a μ (durfeeRectHeight (a : ℤ) μ)).mp
      (fitsDurfeeRect_durfeeRectHeight (a : ℤ) μ)
    have hnot : ¬ FitsDurfeeRect (a : ℤ) μ (durfeeRectHeight (a : ℤ) μ + 1) := fun h => by
      have := le_durfeeRectHeight h; omega
    rw [fitsDurfeeRect_natCast_iff, Nat.add_sub_cancel] at hnot; omega
  · rintro ⟨hlow, hhigh⟩
    apply le_antisymm
    · by_contra! hlt
      have hfit1 : FitsDurfeeRect (a : ℤ) μ (m + 1) :=
        fitsDurfeeRect_natCast_anti a μ hlt (fitsDurfeeRect_durfeeRectHeight (a : ℤ) μ)
      rw [fitsDurfeeRect_natCast_iff, Nat.add_sub_cancel] at hfit1; omega
    · exact le_durfeeRectHeight ((fitsDurfeeRect_natCast_iff a μ m).mpr (Or.inr hlow))

/-- Membership predicate for $\mathcal{P}_{a, b}$. -/
def IsInPab (a b : ℕ) (μ : YoungDiagram) : Prop :=
  1 ≤ b ∧ durfeeRectHeight (a : ℤ) μ = (b + 1) / 2 ∧
    (if 2 ∣ b then a + b / 2 < μ.rowLen (b / 2 - 1)
     else μ.rowLen ((b + 1) / 2 - 1) = a + (b + 1) / 2)

/-- Definitional unfolding of `IsInPab`. -/
theorem isInPab_def (a b : ℕ) (μ : YoungDiagram) :
    IsInPab a b μ =
      (1 ≤ b ∧ durfeeRectHeight (a : ℤ) μ = (b + 1) / 2 ∧
        (if 2 ∣ b then a + b / 2 < μ.rowLen (b / 2 - 1)
         else μ.rowLen ((b + 1) / 2 - 1) = a + (b + 1) / 2)) := rfl

/-- Equivalence characterization of `IsInPab`. -/
theorem isInPab_iff (a b : ℕ) (μ : YoungDiagram) :
    IsInPab a b μ ↔
      1 ≤ b ∧ durfeeRectHeight (a : ℤ) μ = (b + 1) / 2 ∧
        (if 2 ∣ b then a + b / 2 < μ.rowLen (b / 2 - 1)
         else μ.rowLen ((b + 1) / 2 - 1) = a + (b + 1) / 2) := Iff.rfl

/-- Computable decidability of `IsInPab a b μ`. -/
instance instDecidableIsInPab (a b : ℕ) (μ : YoungDiagram) : Decidable (IsInPab a b μ) := by
  rw [isInPab_def]; infer_instance

/-- The type $\mathcal{P}_{a, b}$ of Young diagrams belonging to `IsInPab a b`. -/
def PabPartition (a b : ℕ) : Type := {μ : YoungDiagram // IsInPab a b μ}

/-- Sharp row-length characterization of `IsInPab a (2 * m) μ` for `1 ≤ m`. -/
theorem isInPab_two_mul_iff (a : ℕ) {m : ℕ} (hm : 1 ≤ m) (μ : YoungDiagram) :
    IsInPab a (2 * m) μ ↔ a + m + 1 ≤ μ.rowLen (m - 1) ∧ μ.rowLen m ≤ a + m := by
  have hdiv1 : (2 * m + 1) / 2 = m := by omega
  have hdiv2 : 2 * m / 2 = m := by omega
  have hdvd : 2 ∣ 2 * m := dvd_mul_right 2 m
  rw [isInPab_iff, hdiv1, hdiv2, durfeeRectHeight_natCast_eq_iff a μ hm]; split_ifs; omega

/-- Sharp row-length characterization of `IsInPab a (2 * m - 1) μ` for `1 ≤ m`. -/
theorem isInPab_two_mul_sub_one_iff (a : ℕ) {m : ℕ} (hm : 1 ≤ m) (μ : YoungDiagram) :
    IsInPab a (2 * m - 1) μ ↔ μ.rowLen (m - 1) = a + m := by
  have hdiv1 : (2 * m - 1 + 1) / 2 = m := by omega
  have hndvd : ¬ 2 ∣ (2 * m - 1) := by omega
  rw [isInPab_iff, hdiv1, durfeeRectHeight_natCast_eq_iff a μ hm]; split_ifs
  constructor
  · omega
  · intro heq; have hanti := μ.rowLen_anti (m - 1) m (by omega); omega

/-- Special case `b = 1`: `IsInPab a 1 μ ↔ μ.rowLen 0 = a + 1`. -/
@[simp, grind =]
theorem isInPab_one_iff (a : ℕ) (μ : YoungDiagram) : IsInPab a 1 μ ↔ μ.rowLen 0 = a + 1 := by
  simpa using isInPab_two_mul_sub_one_iff a (le_refl 1) μ

/-- For fixed `a`, `{μ | ∃ b, IsInPab a b μ} = {μ | a + 1 ≤ μ.rowLen 0}`. -/
theorem setOf_exists_isInPab (a : ℕ) :
    {μ : YoungDiagram | ∃ b, IsInPab a b μ} = {μ : YoungDiagram | a + 1 ≤ μ.rowLen 0} := by
  ext μ; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨b, hb⟩
    have hm : 1 ≤ (b + 1) / 2 := by have := hb.1; omega
    have hdurf := (durfeeRectHeight_natCast_eq_iff a μ hm).mp hb.2.1
    have hanti := μ.rowLen_anti 0 ((b + 1) / 2 - 1) (Nat.zero_le _); omega
  · intro h0
    set m := durfeeRectHeight (a : ℤ) μ
    have hm : 1 ≤ m :=
      le_durfeeRectHeight ((fitsDurfeeRect_natCast_iff a μ 1).mpr (Or.inr (by simpa using h0)))
    have hdurf := (durfeeRectHeight_natCast_eq_iff a μ hm).mp rfl
    rcases eq_or_lt_of_le hdurf.1 with heq | hlt
    · exact ⟨2 * m - 1, (isInPab_two_mul_sub_one_iff a hm μ).mpr heq.symm⟩
    · exact ⟨2 * m, (isInPab_two_mul_iff a hm μ).mpr ⟨by omega, hdurf.2⟩⟩

/-- For fixed `a` and `μ`, the parameter `b` for which `IsInPab a b μ` holds is unique. -/
theorem IsInPab.unique_b {a b₁ b₂ : ℕ} {μ : YoungDiagram}
    (h₁ : IsInPab a b₁ μ) (h₂ : IsInPab a b₂ μ) : b₁ = b₂ := by
  rcases h₁ with ⟨hb₁, hd₁, hp₁⟩; rcases h₂ with ⟨hb₂, hd₂, hp₂⟩
  have hm : (b₁ + 1) / 2 = (b₂ + 1) / 2 := hd₁.symm.trans hd₂
  split_ifs at hp₁ hp₂ with he₁ he₂
  · omega
  · have hidx : b₁ / 2 = (b₂ + 1) / 2 := by omega
    rw [hidx] at hp₁; omega
  · have hidx : b₂ / 2 = (b₁ + 1) / 2 := by omega
    rw [hidx] at hp₂; omega
  · omega

/-! ### Block diagram configuration and double covering -/

/-- Area $n_i$ of the 1-indexed block $B_i$ in Fu–Tang's block diagram configuration. -/
def blockArea (a i : ℕ) : ℕ :=
  if i = 0 then 0 else if Odd i then a + (i + 1) / 2 else i / 2

/-- Definitional unfolding of `blockArea`. -/
theorem blockArea_def (a i : ℕ) :
    blockArea a i = if i = 0 then 0 else if Odd i then a + (i + 1) / 2 else i / 2 := rfl

/-- `blockArea a 0 = 0`. -/
@[simp, grind =]
theorem blockArea_zero (a : ℕ) : blockArea a 0 = 0 := rfl

/-- Area of an odd-indexed block $B_{2r + 1}$ is $a + r + 1$. -/
@[simp, grind =]
theorem blockArea_two_mul_add_one (a r : ℕ) : blockArea a (2 * r + 1) = a + r + 1 := by
  have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩; rw [blockArea_def]; split_ifs <;> omega

/-- Area of an even-indexed block $B_{2k}$ is $k$. -/
@[simp, grind =]
theorem blockArea_two_mul (a k : ℕ) : blockArea a (2 * k) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hnodd : ¬ Odd (2 * k) := by rintro ⟨m, hm⟩; omega
    rw [blockArea_def]; split_ifs <;> omega

/-- Every block $B_i$ with $i \ge 1$ has positive area. -/
theorem blockArea_pos (a : ℕ) {i : ℕ} (hi : 1 ≤ i) : 1 ≤ blockArea a i := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨r, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k, blockArea_two_mul]; omega
  · rw [blockArea_two_mul_add_one]; omega

/-- Consecutive block areas sum to $a + i + 1$ for every $i \ge 1$. -/
theorem blockArea_add_succ (a : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    blockArea a i + blockArea a (i + 1) = a + i + 1 := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨r, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k, blockArea_two_mul, blockArea_two_mul_add_one]; omega
  · have hsucc : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
    rw [blockArea_two_mul_add_one, hsucc, blockArea_two_mul]; omega

/-- Block areas strictly increase by $1$ when stepping the index by $2$ (for $i \ge 1$). -/
theorem blockArea_lt_add_two (a : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    blockArea a i < blockArea a (i + 2) := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨r, rfl⟩
  · have h1 : k + k = 2 * k := by omega
    have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [h1, h2, blockArea_two_mul, blockArea_two_mul]; omega
  · have h2 : 2 * r + 1 + 2 = 2 * (r + 1) + 1 := by omega
    rw [h2, blockArea_two_mul_add_one, blockArea_two_mul_add_one]; omega

/-- One-indexed block label $B_i$ assigned to a 0-indexed Young diagram cell `c = (r, col)`. -/
def cellBlockIndex (a : ℕ) (c : ℕ × ℕ) : ℕ :=
  if c.2 ≤ a + c.1 then 2 * c.1 + 1 else 2 * (c.2 - a)

/-- Definitional unfolding of `cellBlockIndex`. -/
@[simp, grind =]
theorem cellBlockIndex_apply (a : ℕ) (c : ℕ × ℕ) :
    cellBlockIndex a c = if c.2 ≤ a + c.1 then 2 * c.1 + 1 else 2 * (c.2 - a) := rfl

/-- Zero-indexed offset within block $B_i$ assigned to `c = (r, col)`. -/
def cellBlockOffset (a : ℕ) (c : ℕ × ℕ) : ℕ :=
  if c.2 ≤ a + c.1 then c.2 else c.1

/-- Definitional unfolding of `cellBlockOffset`. -/
@[simp, grind =]
theorem cellBlockOffset_apply (a : ℕ) (c : ℕ × ℕ) :
    cellBlockOffset a c = if c.2 ≤ a + c.1 then c.2 else c.1 := rfl

/-- Every cell lies in a positively indexed block `1 ≤ cellBlockIndex a c`. -/
theorem one_le_cellBlockIndex (a : ℕ) (c : ℕ × ℕ) : 1 ≤ cellBlockIndex a c := by
  rw [cellBlockIndex_apply]; split_ifs <;> omega

/-- Every cell's block offset is strictly bounded by the area of its block. -/
theorem cellBlockOffset_lt_blockArea (a : ℕ) (c : ℕ × ℕ) :
    cellBlockOffset a c < blockArea a (cellBlockIndex a c) := by
  rw [cellBlockIndex_apply, cellBlockOffset_apply]
  split_ifs with h
  · rw [blockArea_two_mul_add_one]; omega
  · rw [blockArea_two_mul]; omega

/-- Explicit inverse mapping a `(blockIndex, offset)` pair back to cell coordinates `(r, col)`. -/
def cellBlockInv (a : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if Odd p.1 then (p.1 / 2, p.2) else (p.2, a + p.1 / 2)

/-- Definitional unfolding of `cellBlockInv`. -/
@[simp, grind =]
theorem cellBlockInv_apply (a : ℕ) (p : ℕ × ℕ) :
    cellBlockInv a p = if Odd p.1 then (p.1 / 2, p.2) else (p.2, a + p.1 / 2) := rfl

/-- Bijection `(cellBlockIndex a, cellBlockOffset a)` between `ℕ × ℕ` and valid `(i, off)` pairs. -/
def cellBlockEquiv (a : ℕ) :
    (ℕ × ℕ) ≃ {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.2 < blockArea a p.1} where
  toFun c := ⟨(cellBlockIndex a c, cellBlockOffset a c),
    one_le_cellBlockIndex a c, cellBlockOffset_lt_blockArea a c⟩
  invFun p := cellBlockInv a p.1
  left_inv := by
    rintro ⟨r, col⟩
    simp only [cellBlockInv_apply, cellBlockIndex_apply, cellBlockOffset_apply]
    by_cases h : col ≤ a + r
    · have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
      split_ifs; ext; · simp; omega
      · simp
    · have hnodd : ¬ Odd (2 * (col - a)) := by rintro ⟨m, hm⟩; omega
      split_ifs; ext; · simp
      · simp; omega
  right_inv := by
    rintro ⟨⟨i, off⟩, hi, hoff⟩
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨r, rfl⟩
    · have hnodd : ¬ Odd (k + k) := by rintro ⟨m, hm⟩; omega
      have hk2 : k + k = 2 * k := by omega
      have hoff' : off < k := by simpa [hk2, blockArea_two_mul] using hoff
      ext <;> simp only [cellBlockInv_apply, cellBlockIndex_apply, cellBlockOffset_apply] <;>
        split_ifs <;> simp_all <;> omega
    · have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
      have hoff' : off < a + r + 1 := by simpa [blockArea_two_mul_add_one] using hoff
      ext <;> simp only [cellBlockInv_apply, cellBlockIndex_apply, cellBlockOffset_apply] <;>
        split_ifs <;> simp_all <;> omega

/-- Recursive count $b_i$ of doubly-covered (green) cells in block $B_i$ produced when double
covering the block diagram with sequence `d`. -/
def doublyCoveredCount (d : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if hi : i < d.length then d[i] - doublyCoveredCount d i else 0

/-- Definitional unfolding of `doublyCoveredCount` at `0`. -/
@[simp, grind =]
theorem doublyCoveredCount_zero (d : List ℕ) : doublyCoveredCount d 0 = 0 := rfl

/-- Definitional unfolding of `doublyCoveredCount` at `i + 1`. -/
theorem doublyCoveredCount_succ (d : List ℕ) (i : ℕ) :
    doublyCoveredCount d (i + 1) =
      if hi : i < d.length then d[i] - doublyCoveredCount d i else 0 := rfl

/-- Unfolding of `doublyCoveredCount d (i + 1)` when `i < d.length`. -/
theorem doublyCoveredCount_succ_of_lt (d : List ℕ) {i : ℕ} (hi : i < d.length) :
    doublyCoveredCount d (i + 1) = d[i] - doublyCoveredCount d i := by
  rw [doublyCoveredCount_succ]; split_ifs; rfl

/-- Beyond `d.length`, `doublyCoveredCount d i` vanishes. -/
theorem doublyCoveredCount_eq_zero_of_gt (d : List ℕ) {i : ℕ} (hi : d.length < i) :
    doublyCoveredCount d i = 0 := by
  cases i with
  | zero => omega
  | succ j => rw [doublyCoveredCount_succ]; split_ifs <;> omega

private def signedBlockCount (d : List ℕ) (i : ℕ) : ℤ :=
  (-1 : ℤ) ^ i * seqAltSum (d.take i)

private theorem signedBlockCount_add_succ (d : List ℕ) {i : ℕ} (hi : i < d.length) :
    signedBlockCount d i + signedBlockCount d (i + 1) = (d[i] : ℤ) := by
  have htake : d.take (i + 1) = d.take i ++ [d[i]] := List.take_succ_eq_append_getElem hi
  have hlen : (d.take i).length = i := List.length_take_of_le hi.le
  simp only [signedBlockCount, htake, seqAltSum_append, hlen, seqAltSum_singleton]
  have hpow : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by rw [← mul_pow]; norm_num
  calc
    (-1 : ℤ) ^ i * seqAltSum (d.take i) +
        (-1 : ℤ) ^ (i + 1) * (seqAltSum (d.take i) + (-1 : ℤ) ^ i * -(d[i] : ℤ)) =
      ((-1 : ℤ) ^ i * (-1 : ℤ) ^ i) * (d[i] : ℤ) := by rw [pow_succ]; ring
    _ = (d[i] : ℤ) := by rw [hpow, one_mul]

private theorem signedBlockCount_eq_blockArea {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d) :
    ∀ i, 1 ≤ i → i ≤ b → signedBlockCount d i = (blockArea a i : ℤ) := by
  rcases hd with ⟨hb1, hbl, hinc, -, -⟩
  intro i hi1 hib
  induction i with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h0 := signedBlockCount_add_succ d (by omega : 0 < d.length)
      have hz : signedBlockCount d 0 = 0 := by simp [signedBlockCount]
      rw [hz, zero_add, hinc 0 (by omega) hb1] at h0
      have hb1_area : blockArea a 1 = a + 1 := by simpa using blockArea_two_mul_add_one a 0
      rw [hb1_area]; omega
    · have hj_val := ih hj (by omega)
      have hstep := signedBlockCount_add_succ d (by omega : j < d.length)
      have hd_eq : d[j]'(by omega) = a + j + 1 := hinc j (by omega) (by omega)
      have harea := blockArea_add_succ a hj; omega

private theorem IsABSequence.lt_length_of_isABSequence {a b : ℕ} {d : List ℕ}
    (hd : IsABSequence a b d) : b < d.length := by
  have hbl : b ≤ d.length := hd.2.1
  rcases eq_or_lt_of_le hbl with heq | hlt
  · exfalso
    have hb_eq := signedBlockCount_eq_blockArea hd b hd.1 le_rfl
    have hzero : signedBlockCount d d.length = 0 := by simp [signedBlockCount, hd.2.2.2.2]
    have hpos : 1 ≤ blockArea a b := blockArea_pos a hd.1
    rw [← heq] at hzero; omega
  · exact hlt

private theorem signedBlockCount_sub_add_two {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d)
    {i : ℕ} (hbi : b - 1 ≤ i) (hi2 : i + 1 < d.length) :
    signedBlockCount d (i + 2) ≤ signedBlockCount d i := by
  have h1 := signedBlockCount_add_succ d (by omega : i < d.length)
  have h2 : signedBlockCount d (i + 1) + signedBlockCount d (i + 2) = (d[i + 1]'hi2 : ℤ) :=
    signedBlockCount_add_succ d hi2
  have hdec := (hd.2.2.2.1 i (i + 1) (by omega) hi2 hbi (by omega)).2
  omega

private theorem signedBlockCount_nonneg {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d) :
    ∀ i ≤ d.length, 0 ≤ signedBlockCount d i := by
  have hlen_zero : signedBlockCount d d.length = 0 := by simp [signedBlockCount, hd.2.2.2.2]
  intro i hi
  suffices h : ∀ m (k : ℕ), k ≤ d.length → d.length - k = m → 0 ≤ signedBlockCount d k from
    h (d.length - i) i hi rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k hk hm
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [hlen_zero]
    · by_cases heq : k + 1 = d.length
      · have hstep := signedBlockCount_add_succ d hlt
        rw [heq, hlen_zero, add_zero] at hstep
        have hpos := hd.getElem_pos hlt; omega
      · by_cases hkb : k ≤ b
        · rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp [signedBlockCount]
          · rw [signedBlockCount_eq_blockArea hd k hkpos hkb]; exact Nat.cast_nonneg _
        · have hstep := signedBlockCount_sub_add_two (i := k) hd (by omega) (by omega)
          have hih := ih (d.length - (k + 2)) (by omega) (k + 2) (by omega) rfl; omega

private theorem doublyCoveredCount_coe_eq_signedBlockCount {a b : ℕ} {d : List ℕ}
    (hd : IsABSequence a b d) {i : ℕ} (hi : i ≤ d.length) :
    (doublyCoveredCount d i : ℤ) = signedBlockCount d i := by
  induction i with
  | zero => simp [signedBlockCount]
  | succ j ih =>
    have hj : j < d.length := by omega
    rw [doublyCoveredCount_succ_of_lt d hj]
    have hprev := ih hj.le
    have hstep := signedBlockCount_add_succ d hj
    have hnn := signedBlockCount_nonneg hd (j + 1) hi
    have hle : doublyCoveredCount d j ≤ d[j] := by omega
    omega

/-- Every `(a, b)`-sequence has length strictly greater than `b` (and hence at least `2`). -/
theorem IsABSequence.length_gt_b {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d) :
    b < d.length := hd.lt_length_of_isABSequence

/-- Every `(a, b)`-sequence has length at least `2`. -/
theorem IsABSequence.two_le_length {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d) :
    2 ≤ d.length := by have := hd.1; have := hd.length_gt_b; omega

/-- For an `(a, b)`-sequence `d`, the first block has `b_1 = a + 1` doubly-covered cells. -/
theorem IsABSequence.doublyCoveredCount_one {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d) :
    doublyCoveredCount d 1 = a + 1 := by
  have h1le : 1 ≤ d.length := by have := hd.two_le_length; omega
  have h := doublyCoveredCount_coe_eq_signedBlockCount hd h1le
  have ha := signedBlockCount_eq_blockArea hd 1 le_rfl hd.1
  have hb1_area : blockArea a 1 = a + 1 := by simpa using blockArea_two_mul_add_one a 0
  rw [hb1_area] at ha; omega

/-- Exact non-underflowing recurrence `b_i + b_{i+1} = d[i]` for all `0 ≤ i < d.length`. -/
theorem IsABSequence.doublyCoveredCount_add_succ {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d)
    {i : ℕ} (hi : i < d.length) :
    doublyCoveredCount d i + doublyCoveredCount d (i + 1) = d[i] := by
  have h1 := doublyCoveredCount_coe_eq_signedBlockCount hd hi.le
  have h2 : (doublyCoveredCount d (i + 1) : ℤ) = signedBlockCount d (i + 1) :=
    doublyCoveredCount_coe_eq_signedBlockCount hd (by omega)
  have hstep := signedBlockCount_add_succ d hi; omega

/-- For `1 ≤ i ≤ b`, block $B_i$ is completely filled with green cells: `b_i = n_i`. -/
theorem IsABSequence.doublyCoveredCount_eq_blockArea {a b : ℕ} {d : List ℕ}
    (hd : IsABSequence a b d) {i : ℕ} (hi1 : 1 ≤ i) (hib : i ≤ b) :
    doublyCoveredCount d i = blockArea a i := by
  have hlt := hd.length_gt_b
  have h1 := doublyCoveredCount_coe_eq_signedBlockCount hd (by omega : i ≤ d.length)
  have h2 := signedBlockCount_eq_blockArea hd i hi1 hib; omega

/-- Block $B_{b + 1}$ is strictly partially filled: `b_{b + 1} < n_{b + 1}`. -/
theorem IsABSequence.doublyCoveredCount_succ_b_lt {a b : ℕ} {d : List ℕ}
    (hd : IsABSequence a b d) :
    doublyCoveredCount d (b + 1) < blockArea a (b + 1) := by
  have hlt : b < d.length := hd.length_gt_b
  have hb1 : 1 ≤ b := hd.1
  have hadd := hd.doublyCoveredCount_add_succ hlt
  have hfull := hd.doublyCoveredCount_eq_blockArea hb1 le_rfl
  have harea := blockArea_add_succ a hb1
  have hbp : b - 1 < d.length := by omega
  have hpeak : d[b - 1] = a + b := by have := hd.2.2.1 (b - 1) hbp (by omega); omega
  have hdec : d[b] ≤ d[b - 1] := (hd.2.2.2.1 (b - 1) b hbp hlt le_rfl (by omega)).2
  omega

/-- At `i = d.length`, zero singly-covered cells remain: `doublyCoveredCount d d.length = 0`. -/
theorem IsABSequence.doublyCoveredCount_length {a b : ℕ} {d : List ℕ} (hd : IsABSequence a b d) :
    doublyCoveredCount d d.length = 0 := by
  have h1 := doublyCoveredCount_coe_eq_signedBlockCount hd le_rfl
  have h2 : signedBlockCount d d.length = 0 := by simp [signedBlockCount, hd.2.2.2.2]
  omega

/-- For `i ≥ d.length`, `doublyCoveredCount d i = 0`. -/
theorem IsABSequence.doublyCoveredCount_eq_zero_of_le {a b : ℕ} {d : List ℕ}
    (hd : IsABSequence a b d) {i : ℕ} (hi : d.length ≤ i) : doublyCoveredCount d i = 0 := by
  rcases eq_or_lt_of_le hi with rfl | hgt
  · exact hd.doublyCoveredCount_length
  · exact doublyCoveredCount_eq_zero_of_gt d hgt

/-- From index `b - 1` onwards, the doubly-covered counts decrease weakly with step `2`. -/
theorem IsABSequence.doublyCoveredCount_add_two_le_of_pred {a b : ℕ} {d : List ℕ}
    (hd : IsABSequence a b d) {i : ℕ} (hi : b - 1 ≤ i) :
    doublyCoveredCount d (i + 2) ≤ doublyCoveredCount d i := by
  by_cases hi2 : i + 2 ≤ d.length
  · have h1 := doublyCoveredCount_coe_eq_signedBlockCount hd (by omega : i ≤ d.length)
    have h2 := doublyCoveredCount_coe_eq_signedBlockCount hd hi2
    have hstep := signedBlockCount_sub_add_two hd hi (by omega); omega
  · rw [hd.doublyCoveredCount_eq_zero_of_le (by omega)]; exact Nat.zero_le _

/-- For `b ≤ i`, `doublyCoveredCount d (i + 2) ≤ doublyCoveredCount d i`. -/
theorem IsABSequence.doublyCoveredCount_add_two_le {a b : ℕ} {d : List ℕ}
    (hd : IsABSequence a b d) {i : ℕ} (hi : b ≤ i) :
    doublyCoveredCount d (i + 2) ≤ doublyCoveredCount d i :=
  hd.doublyCoveredCount_add_two_le_of_pred (by omega)

/-- The block `d.length - 1` has `b_{l - 1} = d[l - 1] ≥ 1` doubly-covered cells. -/
theorem IsABSequence.doublyCoveredCount_length_sub_one {a b : ℕ} {d : List ℕ}
    (hd : IsABSequence a b d) :
    doublyCoveredCount d (d.length - 1) = d[d.length - 1]'(by have := hd.two_le_length; omega) ∧
      1 ≤ doublyCoveredCount d (d.length - 1) := by
  have h2 := hd.two_le_length
  have hlt : d.length - 1 < d.length := by omega
  have hadd := hd.doublyCoveredCount_add_succ hlt
  have hsub : d.length - 1 + 1 = d.length := by omega
  rw [hsub, hd.doublyCoveredCount_length, add_zero] at hadd
  exact ⟨hadd, hadd.symm ▸ hd.getElem_pos hlt⟩

/-- For all `i ≥ b + 1`, `doublyCoveredCount d i < blockArea a i`. -/
theorem IsABSequence.doublyCoveredCount_lt_blockArea_of_gt {a b : ℕ} {d : List ℕ}
    (hd : IsABSequence a b d) {i : ℕ} (hi : b + 1 ≤ i) :
    doublyCoveredCount d i < blockArea a i := by
  suffices h : ∀ m j, b + 1 ≤ j → j - (b + 1) = m → doublyCoveredCount d j < blockArea a j from
    h (i - (b + 1)) i hi rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro j hj hm
    rcases eq_or_lt_of_le hj with rfl | hgt
    · exact hd.doublyCoveredCount_succ_b_lt
    · by_cases hj2 : j = b + 2
      · subst hj2
        have hstep := hd.doublyCoveredCount_add_two_le le_rfl
        have hfull := hd.doublyCoveredCount_eq_blockArea hd.1 le_rfl
        have hlt := blockArea_lt_add_two a hd.1; omega
      · have hstep := hd.doublyCoveredCount_add_two_le (by omega : b ≤ j - 2)
        have hsub : j - 2 + 2 = j := by omega
        rw [hsub] at hstep
        have hprev := ih (j - 2 - (b + 1)) (by omega) (j - 2) (by omega) rfl
        have hlt := blockArea_lt_add_two a (by omega : 1 ≤ j - 2)
        rw [hsub] at hlt; omega

/-- For every block index `i`, `doublyCoveredCount d i ≤ blockArea a i`. -/
theorem IsABSequence.doublyCoveredCount_le_blockArea {a b : ℕ} {d : List ℕ}
    (hd : IsABSequence a b d) (i : ℕ) : doublyCoveredCount d i ≤ blockArea a i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · by_cases hib : i ≤ b
    · exact (hd.doublyCoveredCount_eq_blockArea hi hib).le
    · exact (hd.doublyCoveredCount_lt_blockArea_of_gt (by omega)).le

/-- Double-counting identity $\sum_{i=1}^l d_i = 2 \sum_{i=1}^{l-1} b_i$ for an `(a, b)`-sequence.
-/
theorem IsABSequence.sum_eq_two_mul_sum_doublyCoveredCount {a b : ℕ} {d : List ℕ}
    (hd : IsABSequence a b d) :
    d.sum = 2 * ∑ i ∈ Finset.Icc 1 (d.length - 1), doublyCoveredCount d i := by
  have hl2 : 2 ≤ d.length := hd.two_le_length
  have hlist_sum : d.sum = ∑ i ∈ Finset.range d.length, d.getD i 0 := by
    clear * -
    induction d using List.reverseRecOn with
    | nil => simp
    | append_singleton u x ih =>
      rw [List.sum_append, List.sum_singleton, List.length_append, List.length_singleton,
        Finset.sum_range_succ, ih]
      have hlast : (u ++ [x]).getD u.length 0 = x := by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
      rw [hlast]; congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [List.getD_eq_getElem (u ++ [x]) 0 (by simp; omega), List.getElem_append_left hi,
        List.getD_eq_getElem u 0 hi]
  rw [hlist_sum]
  have hstep :
      ∑ i ∈ Finset.range d.length, d.getD i 0 =
        ∑ i ∈ Finset.range d.length, (doublyCoveredCount d i + doublyCoveredCount d (i + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [List.getD_eq_getElem _ _ hi, hd.doublyCoveredCount_add_succ hi]
  rw [hstep, Finset.sum_add_distrib]
  have hleft :
      ∑ i ∈ Finset.range d.length, doublyCoveredCount d i =
        ∑ i ∈ Finset.Icc 1 (d.length - 1), doublyCoveredCount d i := by
    have hsplit : Finset.range d.length = insert 0 (Finset.Icc 1 (d.length - 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0_not : 0 ∉ Finset.Icc 1 (d.length - 1) := by rw [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert h0_not, doublyCoveredCount_zero, zero_add]
  have hright :
      ∑ i ∈ Finset.range d.length, doublyCoveredCount d (i + 1) =
        ∑ i ∈ Finset.Icc 1 (d.length - 1), doublyCoveredCount d i := by
    have hshift :
        ∑ i ∈ Finset.range d.length, doublyCoveredCount d (i + 1) =
          ∑ i ∈ Finset.Icc 1 d.length, doublyCoveredCount d i := by
      have hbij : Finset.Icc 1 d.length = (Finset.range d.length).image (· + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega
      rw [hbij, Finset.sum_image fun _ _ _ _ h => by omega]
    have hsplit : Finset.Icc 1 d.length = insert d.length (Finset.Icc 1 (d.length - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hl_not : d.length ∉ Finset.Icc 1 (d.length - 1) := by rw [Finset.mem_Icc]; omega
    rw [hshift, hsplit, Finset.sum_insert hl_not, hd.doublyCoveredCount_length, zero_add]
  rw [hleft, hright, two_mul]

end Papers.arxiv_2309_07785
