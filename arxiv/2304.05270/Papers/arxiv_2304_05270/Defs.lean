module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Maria Kosche, Tore Koß,
   Florin Manea, Stefan Siemer, "Longest Common Subsequence with Gap Constraints",
   arXiv:2304.05270, https://arxiv.org/abs/2304.05270. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Preliminaries and Problem Definitions for LCS with Gap Constraints

Core combinatorial definitions from Section 2 (`sec:prel`, `main.tex:200-270`) of
Adamson, Kosche, Koß, Manea, and Siemer, *"Longest Common Subsequence with Gap Constraints"*
(`arXiv:2304.05270`), formalized on top of `Cslib.Algorithms.Lean.EditDistance.lcsLength` and
Mathlib's `Fin k ↪o Fin n` order embeddings.

## Main definitions

* `GapConstraint`, `GapConstraint.Contains`, `GapConstraint.Subset`, `GapConstraint.Valid`:
  gap-length intervals `(ℓ, u)`, membership, interval inclusion, and validity relative to `n`.
* `subseqOf`, `gapLen`, `SatisfiesGC`, `IsGCSubseq`, `IsCommonGCSubseq`, `lcsMCLength`:
  position-dependent gap-constrained subsequences and the `LCS-MC` objective.
* `IsIncreasingGC`, `IsConstantGC`, `IsSynchronizedGC`, `IsPartitionSynchronizedGC`:
  increasing, single-constraint, synchronized, and partition-synchronized constraint tuples.
* `SatisfiesAlphaGC`, `IsAlphaGCSubseq`, `IsCommonAlphaGCSubseq`, `lcsAlphaLength`,
  `lcsAlphaRLength`, `lcsAlphaLLength`: symbol-dependent gap constraints (`LCS-Σ`, `LCS-ΣR`,
  `LCS-ΣL`).
* `IsBoundedRangeSubseq`, `IsCommonBRSubseq`, `lcsBRLength`: bounded-range subsequences and
  the `LCS-BR` objective.

## Main results

* `sublist_iff_exists_embedding`: exact correspondence between `List.Sublist` and
  strictly monotone embeddings `Fin k ↪o Fin w.length`.
* `isGreatest_lcsMCLength`, `lcsMCLength_trivial_eq_lcsLength`: `lcsMCLength` computes the
  exact maximum length of a common `gc`-subsequence and generalizes `lcsLength`.
* `isGreatest_lcsAlphaLength`, `isGreatest_lcsBRLength`: maximality characterizations for
  `LCS-Σ` and `LCS-BR`.
* `increasingGC_extend`, `synchronizedGC_extend`: the extension properties of increasing
  and synchronized gap constraints (`main.tex:222, 224`), plus the paper's synchronized
  example (`main.tex:224`).
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.Algorithms.Lean.EditDistance

/-! ## Gap-length constraints -/

/-- A gap-length constraint `C = (ℓ, u)` restricting gap lengths `d` to `ℓ ≤ d ≤ u`. -/
@[ext]
public structure GapConstraint where
  /-- Lower bound `ℓ` on the gap length. -/
  lower : ℕ
  /-- Upper bound `u` on the gap length. -/
  upper : ℕ
  deriving DecidableEq, Repr

namespace GapConstraint

/-- A gap length `d` satisfies constraint `c = (ℓ, u)` iff `ℓ ≤ d ≤ u`. -/
@[expose] public def Contains (c : GapConstraint) (d : ℕ) : Prop :=
  c.lower ≤ d ∧ d ≤ c.upper

instance instDecidableContains (c : GapConstraint) (d : ℕ) : Decidable (c.Contains d) :=
  inferInstanceAs (Decidable (c.lower ≤ d ∧ d ≤ c.upper))

/-- Interval inclusion `(a, b) ⊆ (c, d) ↔ c ≤ a ∧ b ≤ d` (`main.tex:203`). -/
@[expose] public def Subset (c₁ c₂ : GapConstraint) : Prop :=
  c₂.lower ≤ c₁.lower ∧ c₁.upper ≤ c₂.upper

instance instDecidableSubset (c₁ c₂ : GapConstraint) : Decidable (c₁.Subset c₂) :=
  inferInstanceAs (Decidable (c₂.lower ≤ c₁.lower ∧ c₁.upper ≤ c₂.upper))

/-- Validity of a constraint relative to maximum string length `n`: `0 ≤ ℓ ≤ u ≤ n`. -/
@[expose] public def Valid (c : GapConstraint) (n : ℕ) : Prop :=
  c.lower ≤ c.upper ∧ c.upper ≤ n

instance instDecidableValid (c : GapConstraint) (n : ℕ) : Decidable (c.Valid n) :=
  inferInstanceAs (Decidable (c.lower ≤ c.upper ∧ c.upper ≤ n))

/-- The trivial constraint `(0, n)` allowing any gap of length at most `n`. -/
@[expose] public def trivial (n : ℕ) : GapConstraint :=
  ⟨0, n⟩

/-- Reflexivity of constraint inclusion. -/
public theorem subset_refl (c : GapConstraint) : c.Subset c :=
  ⟨le_rfl, le_rfl⟩

/-- Transitivity of constraint inclusion. -/
public theorem subset_trans {c₁ c₂ c₃ : GapConstraint}
    (h₁ : c₁.Subset c₂) (h₂ : c₂.Subset c₃) : c₁.Subset c₃ :=
  ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩

/-- Membership is preserved under constraint inclusion. -/
public theorem contains_of_subset {c₁ c₂ : GapConstraint} {d : ℕ}
    (hsub : c₁.Subset c₂) (hd : c₁.Contains d) : c₂.Contains d :=
  ⟨hsub.1.trans hd.1, hd.2.trans hsub.2⟩

/-- Every gap length `d ≤ n` satisfies the trivial constraint `(0, n)`. -/
public theorem trivial_contains {n d : ℕ} (hd : d ≤ n) : (trivial n).Contains d :=
  ⟨Nat.zero_le d, hd⟩

/-- Membership characterization for `GapConstraint.Contains`. -/
public theorem contains_iff (c : GapConstraint) (d : ℕ) :
    c.Contains d ↔ c.lower ≤ d ∧ d ≤ c.upper := Iff.rfl

/-- Lower bound of `GapConstraint.trivial n` is `0`. -/
public theorem trivial_lower (n : ℕ) : (trivial n).lower = 0 := rfl

/-- Upper bound of `GapConstraint.trivial n` is `n`. -/
public theorem trivial_upper (n : ℕ) : (trivial n).upper = n := rfl

end GapConstraint

/-! ## Embeddings, subsequences, and gaps -/

section Embeddings

variable {α : Type*}

/-- The subsequence of `w` extracted by a strictly increasing embedding
`e : Fin k ↪o Fin w.length` (`main.tex:211`). -/
@[expose] public def subseqOf (w : List α) {k : ℕ} (e : Fin k ↪o Fin w.length) : List α :=
  List.ofFn fun i : Fin k ↦ w[(e i).1]

/-- The length of `subseqOf w e` is `k`. -/
@[simp]
public theorem length_subseqOf (w : List α) {k : ℕ} (e : Fin k ↪o Fin w.length) :
    (subseqOf w e).length = k := by
  simp [subseqOf]

/-- Indexing into `subseqOf w e`. -/
@[simp]
public theorem getElem_subseqOf (w : List α) {k : ℕ} (e : Fin k ↪o Fin w.length)
    (i : ℕ) (hi : i < (subseqOf w e).length) :
    (subseqOf w e)[i] = w[(e ⟨i, by simpa using hi⟩).1] := by
  simp [subseqOf]

/-- The `j`-th gap length `|gap_e(w, j)| = e(j + 1) - e(j) - 1` (`main.tex:213`). -/
@[expose] public def gapLen {k n : ℕ} (e : Fin k ↪o Fin n) (j : ℕ) (hj : j + 1 < k) : ℕ :=
  (e ⟨j + 1, hj⟩).1 - (e ⟨j, by omega⟩).1 - 1

/-- Explicit subtraction formula for `gapLen`. -/
public theorem gapLen_eq {k n : ℕ} (e : Fin k ↪o Fin n) (j : ℕ) (hj : j + 1 < k) :
    gapLen e j hj = (e ⟨j + 1, hj⟩).1 - (e ⟨j, by omega⟩).1 - 1 := rfl

/-- For any embedding `e`, `e(j) + 1 + gapLen e j = e(j + 1)`. -/
public theorem gapLen_add_eq {k n : ℕ} (e : Fin k ↪o Fin n) (j : ℕ) (hj : j + 1 < k) :
    (e ⟨j, by omega⟩).1 + 1 + gapLen e j hj = (e ⟨j + 1, hj⟩).1 := by
  have hlt : e ⟨j, by omega⟩ < e ⟨j + 1, hj⟩ :=
    e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
  have hlt' : (e ⟨j, by omega⟩).1 < (e ⟨j + 1, hj⟩).1 := hlt
  simp only [gapLen]
  omega

/-- Every gap length of an embedding into `[n]` is at most `n`. -/
public theorem gapLen_le {k n : ℕ} (e : Fin k ↪o Fin n) (j : ℕ) (hj : j + 1 < k) :
    gapLen e j hj ≤ n := by
  have hlt := (e ⟨j + 1, hj⟩).2
  simp only [gapLen]
  omega

/-- Prefix of an embedding `e : Fin k ↪o Fin n` restricted to its first `k' ≤ k` positions. -/
public def restrictEmbedding {k k' n : ℕ} (e : Fin k ↪o Fin n) (hk : k' ≤ k) :
    Fin k' ↪o Fin n where
  toFun i := e ⟨i.1, by omega⟩
  inj' i j hij := by
    have h := e.injective hij
    ext
    simpa [Fin.ext_iff] using h
  map_rel_iff' {i j} := by
    change e ⟨i.1, by omega⟩ ≤ e ⟨j.1, by omega⟩ ↔ i ≤ j
    rw [e.le_iff_le]
    exact Iff.rfl

@[simp]
public theorem restrictEmbedding_apply {k k' n : ℕ} (e : Fin k ↪o Fin n) (hk : k' ≤ k)
    (i : Fin k') :
    restrictEmbedding e hk i = e ⟨i.1, by omega⟩ := by
  rfl

/-- Extend an embedding `e : Fin k ↪o Fin n` by appending a new last position `p` strictly
greater than all existing images (or any `p < n` when `k = 0`). -/
public def snocEmbedding {k n : ℕ} (e : Fin k ↪o Fin n) (p : Fin n)
    (hp : ∀ i : Fin k, e i < p) : Fin (k + 1) ↪o Fin n where
  toFun i := if h : i.1 < k then e ⟨i.1, h⟩ else p
  inj' i j hij := by
    ext
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · simp only [hi, hj, ↓reduceDIte] at hij
      have h := e.injective hij
      simpa [Fin.ext_iff] using h
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij (ne_of_lt (hp ⟨i.1, hi⟩))
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij.symm (ne_of_lt (hp ⟨j.1, hj⟩))
    · omega
  map_rel_iff' {i j} := by
    change (if h : i.1 < k then e ⟨i.1, h⟩ else p) ≤
      (if h : j.1 < k then e ⟨j.1, h⟩ else p) ↔ i ≤ j
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · simp only [hi, hj, ↓reduceDIte, e.le_iff_le]
      exact Iff.rfl
    · simp only [hi, hj, ↓reduceDIte]
      exact ⟨fun _ ↦ Fin.le_def.mpr (by omega), fun _ ↦ le_of_lt (hp ⟨i.1, hi⟩)⟩
    · simp only [hi, hj, ↓reduceDIte]
      constructor
      · intro h
        exact absurd (lt_of_le_of_lt h (hp ⟨j.1, hj⟩)) (lt_irrefl p)
      · intro h
        have h' : i.1 ≤ j.1 := Fin.le_def.mp h
        omega
    · simp only [hi, hj, ↓reduceDIte, le_refl, true_iff]
      exact Fin.le_def.mpr (by omega)

@[simp]
public theorem snocEmbedding_castSucc {k n : ℕ} (e : Fin k ↪o Fin n) (p : Fin n)
    (hp : ∀ i : Fin k, e i < p) (i : Fin k) :
    snocEmbedding e p hp i.castSucc = e i := by
  change (if h : i.1 < k then e ⟨i.1, h⟩ else p) = e i
  simp [i.2]

@[simp]
public theorem snocEmbedding_last {k n : ℕ} (e : Fin k ↪o Fin n) (p : Fin n)
    (hp : ∀ i : Fin k, e i < p) :
    snocEmbedding e p hp (Fin.last k) = p := by
  change (if h : k < k then e ⟨k, h⟩ else p) = p
  simp

/-- Appending position `p` to an embedding appends `w[p]` to the extracted subsequence. -/
public theorem subseqOf_snocEmbedding (w : List α) {k : ℕ} (e : Fin k ↪o Fin w.length)
    (p : Fin w.length) (hp : ∀ i : Fin k, e i < p) :
    subseqOf w (snocEmbedding e p hp) = subseqOf w e ++ [w[p.1]] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h1' : i < k + 1 := by simpa using h1
    by_cases hi : i < k
    · rw [getElem_subseqOf, List.getElem_append_left (by simpa using hi), getElem_subseqOf]
      have hval : snocEmbedding e p hp ⟨i, h1'⟩ = e ⟨i, hi⟩ :=
        snocEmbedding_castSucc e p hp ⟨i, hi⟩
      congr 1
      exact congrArg Fin.val hval
    · have hik : i = k := by omega
      rw [getElem_subseqOf, List.getElem_append_right (by simp [hik])]
      have hval : snocEmbedding e p hp ⟨i, h1'⟩ = p := by
        have hfin : (⟨i, h1'⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hik
        rw [hfin]
        exact snocEmbedding_last e p hp
      have hidx : i - (subseqOf w e).length = 0 := by simp [hik]
      simp only [hidx, List.getElem_singleton]
      congr 1
      exact congrArg Fin.val hval

/-- Shifting an embedding right by `1` for list `cons`. -/
private def shiftEmbedding {k n : ℕ} (e : Fin k ↪o Fin n) : Fin k ↪o Fin (n + 1) where
  toFun i := (e i).succ
  inj' i j h := e.injective (Fin.succ_injective _ h)
  map_rel_iff' {i j} := by
    change (e i).succ ≤ (e j).succ ↔ i ≤ j
    rw [Fin.succ_le_succ_iff, e.le_iff_le]

private theorem shiftEmbedding_apply {k n : ℕ} (e : Fin k ↪o Fin n) (i : Fin k) :
    shiftEmbedding e i = (e i).succ := rfl

/-- Prepending position `0` and shifting an embedding right by `1` for list `cons`. -/
private def consZeroEmbedding {k n : ℕ} (e : Fin k ↪o Fin n) :
    Fin (k + 1) ↪o Fin (n + 1) where
  toFun i := Fin.cases 0 (fun j ↦ (e j).succ) i
  inj' i j h := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => exact absurd h.symm (Fin.succ_ne_zero _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd h (Fin.succ_ne_zero _)
      | succ j' =>
        simp only [Fin.cases_succ] at h
        exact congrArg Fin.succ (e.injective (Fin.succ_injective _ h))
  map_rel_iff' {i j} := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp
      | succ j' =>
        change (0 : Fin (n + 1)) ≤ (e j').succ ↔ (0 : Fin (k + 1)) ≤ j'.succ
        simp
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        change (e i').succ ≤ 0 ↔ i'.succ ≤ 0
        exact ⟨fun h ↦ absurd h (not_le_of_gt (Fin.succ_pos _)),
          fun h ↦ absurd h (not_le_of_gt (Fin.succ_pos _))⟩
      | succ j' =>
        change (e i').succ ≤ (e j').succ ↔ i'.succ ≤ j'.succ
        rw [Fin.succ_le_succ_iff, Fin.succ_le_succ_iff, e.le_iff_le]

private theorem consZeroEmbedding_zero {k n : ℕ} (e : Fin k ↪o Fin n) :
    consZeroEmbedding e 0 = 0 := rfl

private theorem consZeroEmbedding_succ {k n : ℕ} (e : Fin k ↪o Fin n) (i : Fin k) :
    consZeroEmbedding e i.succ = (e i).succ := rfl

/-- Every embedding produces a `List.Sublist` of `w`. -/
public theorem subseqOf_sublist (w : List α) {k : ℕ} (e : Fin k ↪o Fin w.length) :
    List.Sublist (subseqOf w e) w := by
  induction w generalizing k with
  | nil =>
    cases k with
    | zero => simp [subseqOf]
    | succ k' => exact Fin.elim0 (e 0)
  | cons a w ih =>
    cases k with
    | zero => simp [subseqOf]
    | succ k' =>
      by_cases h0 : (e 0).1 = 0
      · let e' : Fin k' ↪o Fin w.length := {
          toFun := fun j ↦ ⟨(e j.succ).1 - 1, by
            have hpos : 0 < (e j.succ).1 := by
              have hlt : e 0 < e j.succ := e.strictMono (Fin.succ_pos j)
              have hlt' : (e 0).1 < (e j.succ).1 := hlt
              omega
            have hlt := (e j.succ).2
            simp only [List.length_cons] at hlt
            omega⟩
          inj' := fun i j hij ↦ by
            have hpos_i : 0 < (e i.succ).1 := by
              have hlt : e 0 < e i.succ := e.strictMono (Fin.succ_pos i)
              have hlt' : (e 0).1 < (e i.succ).1 := hlt
              omega
            have hpos_j : 0 < (e j.succ).1 := by
              have hlt : e 0 < e j.succ := e.strictMono (Fin.succ_pos j)
              have hlt' : (e 0).1 < (e j.succ).1 := hlt
              omega
            simp only [Fin.mk.injEq] at hij
            have heq : e i.succ = e j.succ := Fin.ext (by omega)
            exact Fin.succ_injective _ (e.injective heq)
          map_rel_iff' := fun {i j} ↦ by
            have hpos_i : 0 < (e i.succ).1 := by
              have hlt : e 0 < e i.succ := e.strictMono (Fin.succ_pos i)
              have hlt' : (e 0).1 < (e i.succ).1 := hlt
              omega
            have hpos_j : 0 < (e j.succ).1 := by
              have hlt : e 0 < e j.succ := e.strictMono (Fin.succ_pos j)
              have hlt' : (e 0).1 < (e j.succ).1 := hlt
              omega
            change (e i.succ).1 - 1 ≤ (e j.succ).1 - 1 ↔ i ≤ j
            have hle : (e i.succ).1 - 1 ≤ (e j.succ).1 - 1 ↔ e i.succ ≤ e j.succ := by
              rw [Fin.le_def]; omega
            rw [hle, e.le_iff_le, Fin.succ_le_succ_iff]
        }
        have hsub : subseqOf (a :: w) e = a :: subseqOf w e' := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            cases i with
            | zero => simp [subseqOf, h0]
            | succ i' =>
              have hpos : 0 < (e ⟨i' + 1, by simpa using h1⟩).1 := by
                have hlt : e 0 < e ⟨i' + 1, by simpa using h1⟩ :=
                  e.strictMono (Fin.mk_lt_mk.mpr (Nat.succ_pos i'))
                have hlt' : (e 0).1 < (e ⟨i' + 1, by simpa using h1⟩).1 := hlt
                omega
              simp only [getElem_subseqOf, List.getElem_cons_succ]
              have hidx : (e ⟨i' + 1, by simpa using h1⟩).1 =
                  (e' ⟨i', by simpa using h1⟩).1 + 1 := by
                change (e ⟨i' + 1, _⟩).1 = (e ⟨i' + 1, _⟩).1 - 1 + 1
                omega
              trans (a :: w)[(e' ⟨i', by simpa using h1⟩).1 + 1]
              · congr 1
              · rfl
        rw [hsub]
        exact List.Sublist.cons_cons a (ih e')
      · let e' : Fin (k' + 1) ↪o Fin w.length := {
          toFun := fun j ↦ ⟨(e j).1 - 1, by
            have hpos : 0 < (e j).1 := by
              have hle : (e 0).1 ≤ (e j).1 := e.monotone (Fin.zero_le j)
              omega
            have hlt := (e j).2
            simp only [List.length_cons] at hlt
            omega⟩
          inj' := fun i j hij ↦ by
            have hpos_i : 0 < (e i).1 := by
              have hle : (e 0).1 ≤ (e i).1 := e.monotone (Fin.zero_le i); omega
            have hpos_j : 0 < (e j).1 := by
              have hle : (e 0).1 ≤ (e j).1 := e.monotone (Fin.zero_le j); omega
            simp only [Fin.mk.injEq] at hij
            exact e.injective (Fin.ext (by omega))
          map_rel_iff' := fun {i j} ↦ by
            have hpos_i : 0 < (e i).1 := by
              have hle : (e 0).1 ≤ (e i).1 := e.monotone (Fin.zero_le i); omega
            have hpos_j : 0 < (e j).1 := by
              have hle : (e 0).1 ≤ (e j).1 := e.monotone (Fin.zero_le j); omega
            change (e i).1 - 1 ≤ (e j).1 - 1 ↔ i ≤ j
            have hle : (e i).1 - 1 ≤ (e j).1 - 1 ↔ e i ≤ e j := by
              rw [Fin.le_def]; omega
            rw [hle, e.le_iff_le]
        }
        have hsub : subseqOf (a :: w) e = subseqOf w e' := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            have hpos : 0 < (e ⟨i, by simpa using h1⟩).1 := by
              have hle : (e 0).1 ≤ (e ⟨i, by simpa using h1⟩).1 :=
                e.monotone (Fin.zero_le (⟨i, by simpa using h1⟩ : Fin (k' + 1)))
              omega
            simp only [getElem_subseqOf]
            have hidx : (e ⟨i, by simpa using h1⟩).1 = (e' ⟨i, by simpa using h1⟩).1 + 1 := by
              change (e ⟨i, _⟩).1 = (e ⟨i, _⟩).1 - 1 + 1
              omega
            trans (a :: w)[(e' ⟨i, by simpa using h1⟩).1 + 1]
            · congr 1
            · rfl
        rw [hsub]
        exact List.Sublist.cons a (ih e')

/-- Every `List.Sublist` arises from an order embedding `Fin u.length ↪o Fin w.length`. -/
public theorem exists_embedding_of_sublist {u w : List α} (h : List.Sublist u w) :
    ∃ e : Fin u.length ↪o Fin w.length, subseqOf w e = u := by
  induction h with
  | slnil =>
    exact ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, fun {i} ↦ i.elim0⟩, by simp [subseqOf]⟩
  | cons a _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨shiftEmbedding e, ?_⟩
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [getElem_subseqOf, shiftEmbedding_apply, Fin.val_succ, List.getElem_cons_succ]
      have he' := congrArg (fun l ↦ l[i]?) he
      have h1' : i < (subseqOf _ e).length := by simpa using h2
      rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2, Option.some.injEq,
        getElem_subseqOf] at he'
      exact he'
  | cons_cons a _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨consZeroEmbedding e, ?_⟩
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      cases i with
      | zero =>
        simp only [getElem_subseqOf, List.getElem_cons_zero]
        have h0 : consZeroEmbedding e 0 = 0 := consZeroEmbedding_zero e
        change (a :: _)[(consZeroEmbedding e 0).1] = a
        simp [h0]
      | succ i' =>
        simp only [getElem_subseqOf, List.getElem_cons_succ]
        have h1' : i' < (subseqOf _ e).length := by simp only [length_subseqOf]; simp at h2; omega
        have h2' := h1'
        rw [he] at h2'
        have he' := congrArg (fun l ↦ l[i']?) he
        rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2', Option.some.injEq,
          getElem_subseqOf] at he'
        have hs : consZeroEmbedding e ⟨i' + 1, by simpa using h1⟩ = (e ⟨i', h2'⟩).succ :=
          consZeroEmbedding_succ e ⟨i', h2'⟩
        simp only [hs, Fin.val_succ, List.getElem_cons_succ]
        exact he'

/-- Exact equivalence between `List.Sublist u w` and existence of an order embedding extracting
`u`. -/
public theorem sublist_iff_exists_embedding {u w : List α} :
    List.Sublist u w ↔ ∃ e : Fin u.length ↪o Fin w.length, subseqOf w e = u :=
  ⟨exists_embedding_of_sublist, fun ⟨e, he⟩ ↦ he ▸ subseqOf_sublist w e⟩

end Embeddings

/-! ## Position-dependent gap constraints (`LCS-MC`, `LCS-MC-INC`, `LCS-1C`, `LCS-O(1)C-SYNC`) -/

section GapConstraints

variable {α : Type*}

/-- An embedding `e : Fin k ↪o Fin n` satisfies a tuple `gc` of gap-length constraints iff
`k - 1 ≤ gc.length` and every induced gap length `gapLen e j` belongs to `gc[j]`
(`main.tex:213`). -/
@[expose] public def SatisfiesGC {k n : ℕ} (gc : List GapConstraint)
    (e : Fin k ↪o Fin n) : Prop :=
  k - 1 ≤ gc.length ∧
  ∀ (j : ℕ) (hj : j + 1 < k) (hgc : j < gc.length), (gc[j]'hgc).Contains (gapLen e j hj)

/-- A string `s` is a `gc`-subsequence of `w` (`s ⪯_{gc} w`, `main.tex:215`). -/
@[expose] public def IsGCSubseq (gc : List GapConstraint) (s w : List α) : Prop :=
  ∃ e : Fin s.length ↪o Fin w.length, subseqOf w e = s ∧ SatisfiesGC gc e

/-- A string `s` is a common `gc`-subsequence of `v` and `w` (`main.tex:219`). -/
@[expose] public def IsCommonGCSubseq (gc : List GapConstraint) (s v w : List α) : Prop :=
  IsGCSubseq gc s v ∧ IsGCSubseq gc s w

/-- The empty string is always a `gc`-subsequence of any word. -/
public theorem isGCSubseq_nil (gc : List GapConstraint) (w : List α) :
    IsGCSubseq gc [] w := by
  refine ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, fun {i} ↦ i.elim0⟩, by simp [subseqOf], ?_⟩
  exact ⟨Nat.zero_le _, fun j hj _ ↦ by simp at hj⟩

/-- The empty string is always a common `gc`-subsequence of any two words. -/
public theorem isCommonGCSubseq_nil (gc : List GapConstraint) (v w : List α) :
    IsCommonGCSubseq gc [] v w :=
  ⟨isGCSubseq_nil gc v, isGCSubseq_nil gc w⟩

/-- Any `gc`-subsequence of `w` has length at most `w.length`. -/
public theorem IsGCSubseq.length_le {gc : List GapConstraint} {s w : List α}
    (h : IsGCSubseq gc s w) : s.length ≤ w.length := by
  obtain ⟨e, -, -⟩ := h
  have := Fintype.card_le_of_injective e e.injective
  simpa using this

/-- Any `gc`-subsequence of `w` is in particular a `List.Sublist` of `w`. -/
public theorem IsGCSubseq.sublist {gc : List GapConstraint} {s w : List α}
    (h : IsGCSubseq gc s w) : List.Sublist s w := by
  obtain ⟨e, he, -⟩ := h
  rw [← he]
  exact subseqOf_sublist w e

/-- Predicate stating that there exists a common `gc`-subsequence of length `k` of `v` and `w`. -/
@[expose] public def HasCommonGCSubseqOfLen (v w : List α) (gc : List GapConstraint)
    (k : ℕ) : Prop :=
  ∃ s : List α, s.length = k ∧ IsCommonGCSubseq gc s v w

/-- The `LCS-MC` objective (`main.tex:234-236`): largest `k : ℕ` for which there exists a
common `gc[1:k-1]`-subsequence of `v` and `w` of length `k`. -/
public noncomputable def lcsMCLength (v w : List α) (gc : List GapConstraint) : ℕ := by
  classical
  exact sSup {k : ℕ | HasCommonGCSubseqOfLen v w gc k}

/-- Every length in `{k | HasCommonGCSubseqOfLen v w gc k}` is bounded above by `v.length`. -/
public theorem hasCommonGCSubseqOfLen_le_left {v w : List α} {gc : List GapConstraint} {k : ℕ}
    (h : HasCommonGCSubseqOfLen v w gc k) : k ≤ v.length := by
  obtain ⟨s, rfl, hs, -⟩ := h
  exact hs.length_le

/-- Every length in `{k | HasCommonGCSubseqOfLen v w gc k}` is bounded above by `w.length`. -/
public theorem hasCommonGCSubseqOfLen_le_right {v w : List α} {gc : List GapConstraint} {k : ℕ}
    (h : HasCommonGCSubseqOfLen v w gc k) : k ≤ w.length := by
  obtain ⟨s, rfl, -, hs⟩ := h
  exact hs.length_le

/-- `lcsMCLength v w gc` is the greatest length of a common `gc`-subsequence of `v` and `w`. -/
public theorem isGreatest_lcsMCLength (v w : List α) (gc : List GapConstraint) :
    IsGreatest {k : ℕ | HasCommonGCSubseqOfLen v w gc k} (lcsMCLength v w gc) := by
  classical
  have hne : {k : ℕ | HasCommonGCSubseqOfLen v w gc k}.Nonempty :=
    ⟨0, [], rfl, isCommonGCSubseq_nil gc v w⟩
  have hbdd : BddAbove {k : ℕ | HasCommonGCSubseqOfLen v w gc k} :=
    ⟨v.length, fun k hk ↦ hasCommonGCSubseqOfLen_le_left hk⟩
  refine ⟨Nat.sSup_mem hne hbdd, fun k hk ↦ le_csSup hbdd hk⟩

/-- `lcsMCLength v w gc ≤ v.length`. -/
public theorem lcsMCLength_le_left (v w : List α) (gc : List GapConstraint) :
    lcsMCLength v w gc ≤ v.length :=
  hasCommonGCSubseqOfLen_le_left (isGreatest_lcsMCLength v w gc).1

/-- `lcsMCLength v w gc ≤ w.length`. -/
public theorem lcsMCLength_le_right (v w : List α) (gc : List GapConstraint) :
    lcsMCLength v w gc ≤ w.length :=
  hasCommonGCSubseqOfLen_le_right (isGreatest_lcsMCLength v w gc).1

/-- Characterization of `lcsMCLength` via `IsGreatest` uniqueness. -/
public theorem lcsMCLength_eq_of_isGreatest {v w : List α} {gc : List GapConstraint} {k : ℕ}
    (hk : IsGreatest {p : ℕ | HasCommonGCSubseqOfLen v w gc p} k) :
    lcsMCLength v w gc = k :=
  (isGreatest_lcsMCLength v w gc).unique hk

/-- Trivial gap constraints `(0, n)` recover classical `LCS` (`main.tex:237`). -/
public theorem lcsMCLength_trivial_eq_lcsLength [DecidableEq α] {v w : List α}
    (hmn : v.length ≤ w.length) :
    lcsMCLength v w (List.replicate (v.length - 1) (GapConstraint.trivial w.length)) =
      lcsLength v w := by
  apply lcsMCLength_eq_of_isGreatest
  have hL := isGreatest_lcsLength v w
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hsv, hsw, hslen⟩ := hL.1
    refine ⟨s, hslen, ?_, ?_⟩
    · obtain ⟨ev, hev⟩ := exists_embedding_of_sublist hsv
      refine ⟨ev, hev, ?_, fun j hj hgc ↦ ?_⟩
      · have hle : s.length ≤ v.length := hsv.length_le
        simp only [List.length_replicate]; omega
      · simp only [List.getElem_replicate]
        exact GapConstraint.trivial_contains ((gapLen_le ev j hj).trans hmn)
    · obtain ⟨ew, hew⟩ := exists_embedding_of_sublist hsw
      refine ⟨ew, hew, ?_, fun j hj hgc ↦ ?_⟩
      · have hle : s.length ≤ v.length := hsv.length_le
        simp only [List.length_replicate]; omega
      · simp only [List.getElem_replicate]
        exact GapConstraint.trivial_contains (gapLen_le ew j hj)
  · intro p ⟨s, hs, hsv, hsw⟩
    exact hL.2 ⟨s, hsv.sublist, hsw.sublist, hs⟩

/-- A tuple of gap constraints is *increasing* iff `gc[i] ⊆ gc[i+1]` for all `i`
(`main.tex:222`). -/
@[expose] public def IsIncreasingGC (gc : List GapConstraint) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < gc.length), (gc[i]'(by omega)).Subset (gc[i + 1]'hi)

/-- Increasing constraint tuples are monotone under `i ≤ j`. -/
public theorem IsIncreasingGC.subset_of_le {gc : List GapConstraint} (hinc : IsIncreasingGC gc)
    {i j : ℕ} (hij : i ≤ j) (hj : j < gc.length) :
    (gc[i]'(by omega)).Subset (gc[j]'hj) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact GapConstraint.subset_refl _
  | succ j' ih =>
    by_cases heq : i = j' + 1
    · subst heq
      exact GapConstraint.subset_refl _
    · exact GapConstraint.subset_trans (ih (by omega) (by omega)) (hinc j' hj)

/-- Extension property for increasing gap constraints (`main.tex:222`): if an embedding of
length `p` ending at `i'` extends to `i''` using `gc[p - 1]`, then any longer embedding of
length `q ≥ p` (with `q ≤ gc.length`) ending at `i'` also extends to `i''` using `gc[q - 1]`. -/
public theorem increasingGC_extend {gc : List GapConstraint} (hinc : IsIncreasingGC gc)
    {p q n : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ gc.length)
    {e₁ : Fin p ↪o Fin n} {e₂ : Fin q ↪o Fin n} {i'' : Fin n}
    (hlast : e₁ ⟨p - 1, by omega⟩ = e₂ ⟨q - 1, by omega⟩)
    (hlt : e₁ ⟨p - 1, by omega⟩ < i'')
    (hsat₂ : SatisfiesGC gc e₂)
    (hgap : (gc[p - 1]'(by omega)).Contains (i''.1 - (e₁ ⟨p - 1, by omega⟩).1 - 1)) :
    SatisfiesGC gc (snocEmbedding e₂ i'' (fun r ↦
      Nat.lt_of_le_of_lt
        (Fin.le_def.mp ((e₂.map_rel_iff (a := r) (b := ⟨q - 1, by omega⟩)).mpr
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.2))))
        (Fin.lt_def.mp (hlast ▸ hlt)))) := by
  have hp' : ∀ r : Fin q, e₂ r < i'' := fun r ↦
    Nat.lt_of_le_of_lt
      (Fin.le_def.mp ((e₂.map_rel_iff (a := r) (b := ⟨q - 1, by omega⟩)).mpr
        (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.2))))
      (Fin.lt_def.mp (hlast ▸ hlt))
  refine ⟨by omega, fun j hj hgc ↦ ?_⟩
  by_cases hjl : j + 1 < q
  · have hstep := hsat₂.2 j hjl hgc
    have heq : gapLen (snocEmbedding e₂ i'' hp') j hj = gapLen e₂ j hjl := by
      have h1 : snocEmbedding e₂ i'' hp' ⟨j + 1, hj⟩ = e₂ ⟨j + 1, hjl⟩ :=
        snocEmbedding_castSucc e₂ i'' hp' ⟨j + 1, hjl⟩
      have h2 : snocEmbedding e₂ i'' hp' ⟨j, by omega⟩ = e₂ ⟨j, by omega⟩ :=
        snocEmbedding_castSucc e₂ i'' hp' ⟨j, by omega⟩
      simp only [gapLen, h1, h2]
    rw [heq]
    exact hstep
  · have hjq : j = q - 1 := by omega
    have hsub : (gc[p - 1]'(by omega)).Subset (gc[j]'hgc) :=
      hinc.subset_of_le (by omega) hgc
    have hgap' : gapLen (snocEmbedding e₂ i'' hp') j hj = i''.1 - (e₁ ⟨p - 1, by omega⟩).1 - 1 := by
      have h1 : snocEmbedding e₂ i'' hp' ⟨j + 1, hj⟩ = i'' := by
        have hfin : (⟨j + 1, hj⟩ : Fin (q + 1)) = Fin.last q := Fin.ext (by simp; omega)
        rw [hfin]
        exact snocEmbedding_last e₂ i'' hp'
      have h2 : snocEmbedding e₂ i'' hp' ⟨j, by omega⟩ = e₂ ⟨q - 1, by omega⟩ := by
        have hfin : (⟨j, by omega⟩ : Fin (q + 1)) = (⟨q - 1, by omega⟩ : Fin q).castSucc :=
          Fin.ext (by simp [hjq])
        rw [hfin]
        exact snocEmbedding_castSucc e₂ i'' hp' ⟨q - 1, by omega⟩
      simp only [gapLen, h1, h2, hlast]
    rw [hgap']
    exact GapConstraint.contains_of_subset hsub hgap

/-- A tuple of identical gap constraints `gc = (c, ..., c)` for `LCS-1C` (`main.tex:242`). -/
@[expose] public def IsConstantGC (c : GapConstraint) (gc : List GapConstraint) : Prop :=
  ∀ g ∈ gc, g = c

/-- Every constant gap-constraint tuple is increasing. -/
public theorem IsConstantGC.isIncreasingGC {c : GapConstraint} {gc : List GapConstraint}
    (hconst : IsConstantGC c gc) : IsIncreasingGC gc := by
  intro i hi
  rw [hconst _ (List.getElem_mem _), hconst _ (List.getElem_mem _)]
  exact GapConstraint.subset_refl c

/-- A tuple `gc` is *synchronized* iff whenever `i ≤ j` and `gc[i] = gc[j]`, we have
`gc[i + e] ⊆ gc[j + e]` for all `e ≥ 0` with `j + e < gc.length` (`main.tex:224`). -/
@[expose] public def IsSynchronizedGC (gc : List GapConstraint) : Prop :=
  ∀ (i j : ℕ) (hi : i < gc.length) (hj : j < gc.length) (hij : i ≤ j),
    gc[i] = gc[j] →
    ∀ e : ℕ, (hje : j + e < gc.length) →
      (gc[i + e]'(by omega)).Subset (gc[j + e]'hje)

/-- Generalized partition-synchronized tuple (`main.tex:407`): positions are partitioned into
`h` classes `cls : Fin gc.length → Fin h` such that `i ≤ j` in the same class implies
`gc[i] = gc[j]` and `gc[i + e] ⊆ gc[j + e]` for all `e ≥ 0`. -/
@[expose] public def IsPartitionSynchronizedGC (gc : List GapConstraint) (h : ℕ)
    (cls : Fin gc.length → Fin h) : Prop :=
  ∀ (i j : Fin gc.length) (hij : i.1 ≤ j.1), cls i = cls j →
    gc[i.1] = gc[j.1] ∧
    ∀ e : ℕ, (hje : j.1 + e < gc.length) →
      (gc[i.1 + e]'(by omega)).Subset (gc[j.1 + e]'hje)

/-- Extension property for synchronized gap constraints (`main.tex:224`): if `gc[p - 1] = gc[q - 1]`
with `p ≤ q`, then any valid single-symbol extension of a length-`p` embedding ending at `i'`
also validly extends a length-`q` embedding ending at `i'`. -/
public theorem synchronizedGC_extend {gc : List GapConstraint} (hsync : IsSynchronizedGC gc)
    {p q n : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ gc.length)
    (hmatch : gc[p - 1]'(by omega) = gc[q - 1]'(by omega))
    {e₁ : Fin p ↪o Fin n} {e₂ : Fin q ↪o Fin n} {i'' : Fin n}
    (hlast : e₁ ⟨p - 1, by omega⟩ = e₂ ⟨q - 1, by omega⟩)
    (hlt : e₁ ⟨p - 1, by omega⟩ < i'')
    (hsat₂ : SatisfiesGC gc e₂)
    (hgap : (gc[p - 1]'(by omega)).Contains (i''.1 - (e₁ ⟨p - 1, by omega⟩).1 - 1)) :
    SatisfiesGC gc (snocEmbedding e₂ i'' (fun r ↦
      Nat.lt_of_le_of_lt
        (Fin.le_def.mp ((e₂.map_rel_iff (a := r) (b := ⟨q - 1, by omega⟩)).mpr
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.2))))
        (Fin.lt_def.mp (hlast ▸ hlt)))) := by
  have hp' : ∀ r : Fin q, e₂ r < i'' := fun r ↦
    Nat.lt_of_le_of_lt
      (Fin.le_def.mp ((e₂.map_rel_iff (a := r) (b := ⟨q - 1, by omega⟩)).mpr
        (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.2))))
      (Fin.lt_def.mp (hlast ▸ hlt))
  refine ⟨by omega, fun j hj hgc ↦ ?_⟩
  by_cases hjl : j + 1 < q
  · have hstep := hsat₂.2 j hjl hgc
    have heq : gapLen (snocEmbedding e₂ i'' hp') j hj = gapLen e₂ j hjl := by
      have h1 : snocEmbedding e₂ i'' hp' ⟨j + 1, hj⟩ = e₂ ⟨j + 1, hjl⟩ :=
        snocEmbedding_castSucc e₂ i'' hp' ⟨j + 1, hjl⟩
      have h2 : snocEmbedding e₂ i'' hp' ⟨j, by omega⟩ = e₂ ⟨j, by omega⟩ :=
        snocEmbedding_castSucc e₂ i'' hp' ⟨j, by omega⟩
      simp only [gapLen, h1, h2]
    rw [heq]
    exact hstep
  · have hjq : j = q - 1 := by omega
    have hsub : (gc[p - 1]'(by omega)).Subset (gc[j]'hgc) := by
      have h0 := hsync (p - 1) (q - 1) (by omega) (by omega) (by omega) hmatch 0 (by omega)
      simpa [hjq] using h0
    have hgap' : gapLen (snocEmbedding e₂ i'' hp') j hj = i''.1 - (e₁ ⟨p - 1, by omega⟩).1 - 1 := by
      have h1 : snocEmbedding e₂ i'' hp' ⟨j + 1, hj⟩ = i'' := by
        have hfin : (⟨j + 1, hj⟩ : Fin (q + 1)) = Fin.last q := Fin.ext (by simp; omega)
        rw [hfin]
        exact snocEmbedding_last e₂ i'' hp'
      have h2 : snocEmbedding e₂ i'' hp' ⟨j, by omega⟩ = e₂ ⟨q - 1, by omega⟩ := by
        have hfin : (⟨j, by omega⟩ : Fin (q + 1)) = (⟨q - 1, by omega⟩ : Fin q).castSucc :=
          Fin.ext (by simp [hjq])
        rw [hfin]
        exact snocEmbedding_castSucc e₂ i'' hp' ⟨q - 1, by omega⟩
      simp only [gapLen, h1, h2, hlast]
    rw [hgap']
    exact GapConstraint.contains_of_subset hsub hgap

/-- The concrete synchronized tuple `((0,5), (0,1), (0,2), (0,3), (0,1), (0,5), (0,3), (0,4))`
given as an example in `main.tex:224`. -/
public theorem synchronizedGC_paper_example :
    IsSynchronizedGC
      [⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 4⟩] := by
  have hfin : ∀ (i j e : Fin 8) (hij : i.1 ≤ j.1),
      ([⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩,
        ⟨0, 4⟩] : List GapConstraint)[i.1] =
      ([⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩,
        ⟨0, 4⟩] : List GapConstraint)[j.1] →
      (hje : j.1 + e.1 < 8) →
        (([⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩,
          ⟨0, 4⟩] : List GapConstraint)[i.1 + e.1]'(by simp; omega)).Subset
        (([⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩,
          ⟨0, 4⟩] : List GapConstraint)[j.1 + e.1]'(by simp; omega)) := by
    decide
  intro i j hi hj hij hEq e hje
  have hlen : ([⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩,
      ⟨0, 4⟩] : List GapConstraint).length = 8 := rfl
  exact hfin ⟨i, hlen ▸ hi⟩ ⟨j, hlen ▸ hj⟩ ⟨e, by rw [hlen] at hje; omega⟩ hij hEq (hlen ▸ hje)

end GapConstraints

/-! ## Symbol-dependent gap constraints (`LCS-Σ`, `LCS-ΣR`, `LCS-ΣL`) -/

section AlphaGapConstraints

variable {α : Type*}

/-- An embedding `e` into `x` satisfies symbol-dependent gap constraints `(leftC, rightC)` iff
every gap lies in `leftC(x[e(j)]) ∩ rightC(x[e(j+1)])` (`main.tex:255`). -/
@[expose] public def SatisfiesAlphaGC (leftC rightC : α → GapConstraint) (x : List α)
    {k : ℕ} (e : Fin k ↪o Fin x.length) : Prop :=
  ∀ (j : ℕ) (hj : j + 1 < k),
    (leftC (x[(e ⟨j, by omega⟩).1]'(e ⟨j, by omega⟩).2)).Contains (gapLen e j hj) ∧
    (rightC (x[(e ⟨j + 1, hj⟩).1]'(e ⟨j + 1, hj⟩).2)).Contains (gapLen e j hj)

/-- A string `s` is a `(leftC, rightC)`-subsequence of `x` (`s ⪯_{left, right} x`,
`main.tex:255`). -/
@[expose] public def IsAlphaGCSubseq (leftC rightC : α → GapConstraint)
    (s x : List α) : Prop :=
  ∃ e : Fin s.length ↪o Fin x.length, subseqOf x e = s ∧ SatisfiesAlphaGC leftC rightC x e

/-- A string `s` is a common `(leftC, rightC)`-subsequence of `v` and `w` (`main.tex:258`). -/
@[expose] public def IsCommonAlphaGCSubseq (leftC rightC : α → GapConstraint)
    (s v w : List α) : Prop :=
  IsAlphaGCSubseq leftC rightC s v ∧ IsAlphaGCSubseq leftC rightC s w

/-- The empty string is always a `(leftC, rightC)`-subsequence. -/
public theorem isAlphaGCSubseq_nil (leftC rightC : α → GapConstraint) (x : List α) :
    IsAlphaGCSubseq leftC rightC [] x :=
  ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, fun {i} ↦ i.elim0⟩, by simp [subseqOf],
    fun _ hj ↦ by simp at hj⟩

/-- Length of a `(leftC, rightC)`-subsequence is at most the host word length. -/
public theorem IsAlphaGCSubseq.length_le {leftC rightC : α → GapConstraint} {s x : List α}
    (h : IsAlphaGCSubseq leftC rightC s x) : s.length ≤ x.length := by
  obtain ⟨e, -, -⟩ := h
  have := Fintype.card_le_of_injective e e.injective
  simpa using this

/-- Existence of a common `(leftC, rightC)`-subsequence of length `k`. -/
@[expose] public def HasCommonAlphaGCSubseqOfLen (v w : List α)
    (leftC rightC : α → GapConstraint) (k : ℕ) : Prop :=
  ∃ s : List α, s.length = k ∧ IsCommonAlphaGCSubseq leftC rightC s v w

/-- The `LCS-Σ` objective (`main.tex:257-259`). -/
public noncomputable def lcsAlphaLength (v w : List α)
    (leftC rightC : α → GapConstraint) : ℕ := by
  classical
  exact sSup {k : ℕ | HasCommonAlphaGCSubseqOfLen v w leftC rightC k}

/-- The `LCS-ΣR` objective (`main.tex:260`), with trivial `left(a) = (0, |w|)`. -/
@[expose] public noncomputable def lcsAlphaRLength (v w : List α) (rightC : α →
  GapConstraint) : ℕ :=
  lcsAlphaLength v w (fun _ ↦ GapConstraint.trivial w.length) rightC

/-- The `LCS-ΣL` objective (`main.tex:260`), with trivial `right(a) = (0, |w|)`. -/
@[expose] public noncomputable def lcsAlphaLLength (v w : List α) (leftC : α → GapConstraint) : ℕ :=
  lcsAlphaLength v w leftC (fun _ ↦ GapConstraint.trivial w.length)

/-- Equation relating `lcsAlphaRLength` to `lcsAlphaLength`. -/
public theorem lcsAlphaRLength_eq (v w : List α) (rightC : α → GapConstraint) :
    lcsAlphaRLength v w rightC =
      lcsAlphaLength v w (fun _ ↦ GapConstraint.trivial w.length) rightC := rfl

/-- Equation relating `lcsAlphaLLength` to `lcsAlphaLength`. -/
public theorem lcsAlphaLLength_eq (v w : List α) (leftC : α → GapConstraint) :
    lcsAlphaLLength v w leftC =
      lcsAlphaLength v w leftC (fun _ ↦ GapConstraint.trivial w.length) := rfl

/-- `lcsAlphaLength` is the greatest length of a common `(leftC, rightC)`-subsequence. -/
public theorem isGreatest_lcsAlphaLength (v w : List α) (leftC rightC : α → GapConstraint) :
    IsGreatest {k : ℕ | HasCommonAlphaGCSubseqOfLen v w leftC rightC k}
      (lcsAlphaLength v w leftC rightC) := by
  classical
  have hne : {k : ℕ | HasCommonAlphaGCSubseqOfLen v w leftC rightC k}.Nonempty :=
    ⟨0, [], rfl, isAlphaGCSubseq_nil leftC rightC v, isAlphaGCSubseq_nil leftC rightC w⟩
  have hbdd : BddAbove {k : ℕ | HasCommonAlphaGCSubseqOfLen v w leftC rightC k} :=
    ⟨v.length, fun k ⟨s, hs, hsv, _⟩ ↦ hs ▸ hsv.length_le⟩
  exact ⟨Nat.sSup_mem hne hbdd, fun k hk ↦ le_csSup hbdd hk⟩

/-- Characterization of `lcsAlphaLength` via `IsGreatest` uniqueness. -/
public theorem lcsAlphaLength_eq_of_isGreatest {v w : List α}
    {leftC rightC : α → GapConstraint} {k : ℕ}
    (hk : IsGreatest {p : ℕ | HasCommonAlphaGCSubseqOfLen v w leftC rightC p} k) :
    lcsAlphaLength v w leftC rightC = k :=
  (isGreatest_lcsAlphaLength v w leftC rightC).unique hk

/-- `lcsAlphaLength v w leftC rightC ≤ v.length`. -/
public theorem lcsAlphaLength_le_left (v w : List α) (leftC rightC : α → GapConstraint) :
    lcsAlphaLength v w leftC rightC ≤ v.length := by
  obtain ⟨s, hs, hsv, -⟩ := (isGreatest_lcsAlphaLength v w leftC rightC).1
  exact hs ▸ hsv.length_le

/-- Reversing the word swaps `leftC` and `rightC` in `IsAlphaGCSubseq`. -/
public theorem isAlphaGCSubseq_reverse {leftC rightC : α → GapConstraint} {s x : List α}
    (h : IsAlphaGCSubseq leftC rightC s x) :
    IsAlphaGCSubseq rightC leftC s.reverse x.reverse := by
  obtain ⟨e, he, hsat⟩ := h
  let e' : Fin s.reverse.length ↪o Fin x.reverse.length := {
    toFun := fun i ↦
      let hi' : i.1 < s.length := by simpa only [List.length_reverse] using i.2
      ⟨x.length - 1 - (e ⟨s.length - 1 - i.1, by omega⟩).1, by
        have h1 := (e ⟨s.length - 1 - i.1, by omega⟩).2
        have hlen : x.reverse.length = x.length := List.length_reverse
        omega⟩
    inj' := fun i j hij ↦ by
      have hi' : i.1 < s.length := by simpa only [List.length_reverse] using i.2
      have hj' : j.1 < s.length := by simpa only [List.length_reverse] using j.2
      have hi := (e ⟨s.length - 1 - i.1, by omega⟩).2
      have hj := (e ⟨s.length - 1 - j.1, by omega⟩).2
      simp only [Fin.mk.injEq] at hij
      have heq : e ⟨s.length - 1 - i.1, by omega⟩ =
          e ⟨s.length - 1 - j.1, by omega⟩ := Fin.ext (by omega)
      have hidx := e.injective heq
      simp only [Fin.mk.injEq] at hidx
      ext
      omega
    map_rel_iff' := fun {i j} ↦ by
      have hi' : i.1 < s.length := by simpa only [List.length_reverse] using i.2
      have hj' : j.1 < s.length := by simpa only [List.length_reverse] using j.2
      have hi := (e ⟨s.length - 1 - i.1, by omega⟩).2
      have hj := (e ⟨s.length - 1 - j.1, by omega⟩).2
      change x.length - 1 - (e ⟨s.length - 1 - i.1, by omega⟩).1 ≤
        x.length - 1 - (e ⟨s.length - 1 - j.1, by omega⟩).1 ↔ i ≤ j
      have h1 : x.length - 1 - (e ⟨s.length - 1 - i.1, by omega⟩).1 ≤
          x.length - 1 - (e ⟨s.length - 1 - j.1, by omega⟩).1 ↔
          e ⟨s.length - 1 - j.1, by omega⟩ ≤ e ⟨s.length - 1 - i.1, by omega⟩ := by
        rw [Fin.le_def]; omega
      rw [h1, e.le_iff_le, Fin.le_def, Fin.le_def]
      dsimp only
      omega
  }
  refine ⟨e', ?_, ?_⟩
  · apply List.ext_getElem
    · simp
    · intro i h1 h2
      have h1' : i < s.length := by simpa using h1
      rw [getElem_subseqOf, List.getElem_reverse, List.getElem_reverse]
      have hhe := congrArg (fun l ↦ l[s.length - 1 - i]?) he
      have hidx1 : s.length - 1 - i < (subseqOf x e).length := by simp; omega
      have hidx2 : s.length - 1 - i < s.length := by omega
      rw [List.getElem?_eq_getElem hidx1, List.getElem?_eq_getElem hidx2, Option.some.injEq,
        getElem_subseqOf] at hhe
      rw [← hhe]
      have hlt := (e ⟨s.length - 1 - i, by omega⟩).2
      congr 1
      change x.length - 1 - (x.length - 1 - (e ⟨s.length - 1 - i, by omega⟩).1) = _
      omega
  · intro j hj
    have hj_len : j + 1 < s.length := by simpa using hj
    have hj' : s.length - 2 - j + 1 < s.length := by omega
    have hsatj := hsat (s.length - 2 - j) hj'
    have hlt1 := (e ⟨s.length - 2 - j, by omega⟩).2
    have hlt2 := (e ⟨s.length - 2 - j + 1, hj'⟩).2
    have hordFin : e ⟨s.length - 2 - j, by omega⟩ < e ⟨s.length - 2 - j + 1, hj'⟩ :=
      e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have hord : (e ⟨s.length - 2 - j, by omega⟩).1 < (e ⟨s.length - 2 - j + 1, hj'⟩).1 := hordFin
    have ha : s.length - 1 - (j + 1) = s.length - 2 - j := by omega
    have hb : s.length - 1 - j = s.length - 2 - j + 1 := by omega
    have hc1 : (e ⟨s.length - 1 - (j + 1), by omega⟩).1 =
        (e ⟨s.length - 2 - j, by omega⟩).1 := congrArg (fun t ↦ (e t).1) (Fin.ext ha)
    have hc2 : (e ⟨s.length - 1 - j, by omega⟩).1 =
        (e ⟨s.length - 2 - j + 1, hj'⟩).1 := congrArg (fun t ↦ (e t).1) (Fin.ext hb)
    have hgap : gapLen e' j hj = gapLen e (s.length - 2 - j) hj' := by
      change (x.length - 1 - (e ⟨s.length - 1 - (j + 1), by omega⟩).1) -
        (x.length - 1 - (e ⟨s.length - 1 - j, by omega⟩).1) - 1 =
        (e ⟨s.length - 2 - j + 1, hj'⟩).1 - (e ⟨s.length - 2 - j, by omega⟩).1 - 1
      rw [hc1, hc2]
      omega
    rw [hgap]
    have hl1 : x.reverse[(e' ⟨j, by omega⟩).1] = x[(e ⟨s.length - 2 - j + 1, hj'⟩).1] := by
      rw [List.getElem_reverse]
      congr 1
      change x.length - 1 - (x.length - 1 - (e ⟨s.length - 1 - j, by omega⟩).1) = _
      rw [hc2]
      omega
    have hl2 : x.reverse[(e' ⟨j + 1, hj⟩).1] = x[(e ⟨s.length - 2 - j, by omega⟩).1] := by
      rw [List.getElem_reverse]
      congr 1
      change x.length - 1 - (x.length - 1 - (e ⟨s.length - 1 - (j + 1), by omega⟩).1) = _
      rw [hc1]
      omega
    rw [hl1, hl2]
    exact ⟨hsatj.2, hsatj.1⟩

/-- Reversing both words swaps `LCS-ΣL` and `LCS-ΣR` (`lcsAlphaLLength v w f =
lcsAlphaRLength v.reverse w.reverse f`). -/
public theorem lcsAlphaLLength_eq_lcsAlphaRLength_reverse (v w : List α)
    (f : α → GapConstraint) :
    lcsAlphaLLength v w f = lcsAlphaRLength v.reverse w.reverse f := by
  have hEq :
      {k : ℕ | HasCommonAlphaGCSubseqOfLen v w f (fun _ ↦ GapConstraint.trivial w.length) k} =
      {k : ℕ | HasCommonAlphaGCSubseqOfLen v.reverse w.reverse
        (fun _ ↦ GapConstraint.trivial w.reverse.length) f k} := by
    ext k
    simp only [Set.mem_ofPred_eq, HasCommonAlphaGCSubseqOfLen, IsCommonAlphaGCSubseq,
      List.length_reverse]
    constructor
    · rintro ⟨s, rfl, hsv, hsw⟩
      exact ⟨s.reverse, by simp, isAlphaGCSubseq_reverse hsv, isAlphaGCSubseq_reverse hsw⟩
    · rintro ⟨s, rfl, hsv, hsw⟩
      refine ⟨s.reverse, by simp, ?_, ?_⟩
      · simpa using isAlphaGCSubseq_reverse hsv
      · simpa using isAlphaGCSubseq_reverse hsw
  exact lcsAlphaLength_eq_of_isGreatest (hEq ▸ isGreatest_lcsAlphaLength v.reverse w.reverse
    (fun _ ↦ GapConstraint.trivial w.reverse.length) f)

end AlphaGapConstraints

/-! ## Bounded-range subsequences (`LCS-BR`) -/

section BoundedRange

variable {α : Type*}

/-- A string `s` is a `B`-subsequence of `w` iff it is a subsequence of some factor of `w` of
length at most `B` (`main.tex:262`). -/
@[expose] public def IsBoundedRangeSubseq (B : ℕ) (s w : List α) : Prop :=
  ∃ i : ℕ, List.Sublist s ((w.drop i).take B)

/-- When `B ≤ w.length`, a `B`-subsequence lies in a factor `w[i+1 : i+B]` of exact length `B`
with `i + B ≤ w.length`. -/
public theorem isBoundedRangeSubseq_iff_exact {B : ℕ} {s w : List α} (hBw : B ≤ w.length) :
    IsBoundedRangeSubseq B s w ↔
      ∃ i : ℕ, i + B ≤ w.length ∧ List.Sublist s ((w.drop i).take B) := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases hle : i + B ≤ w.length
    · exact ⟨i, hle, hi⟩
    · refine ⟨w.length - B, by omega, hi.trans ?_⟩
      have hdrop : List.Sublist (w.drop i) (w.drop (w.length - B)) := by
        have hsum : w.length - B + (i - (w.length - B)) = i := by omega
        rw [← hsum, ← List.drop_drop]
        exact List.drop_sublist _ _
      have htake : (w.drop (w.length - B)).take B = w.drop (w.length - B) := by
        apply List.take_of_length_le
        rw [List.length_drop]
        omega
      rw [htake]
      exact (List.take_sublist B (w.drop i)).trans hdrop
  · rintro ⟨i, -, hi⟩
    exact ⟨i, hi⟩

/-- A string `s` is a common `B`-subsequence of `v` and `w` (`main.tex:264-266`). -/
@[expose] public def IsCommonBRSubseq (B : ℕ) (s v w : List α) : Prop :=
  IsBoundedRangeSubseq B s v ∧ IsBoundedRangeSubseq B s w

/-- Existence of a common `B`-subsequence of length `k`. -/
@[expose] public def HasCommonBRSubseqOfLen (v w : List α) (B k : ℕ) : Prop :=
  ∃ s : List α, s.length = k ∧ IsCommonBRSubseq B s v w

/-- The `LCS-BR` objective (`main.tex:264-266`). -/
public noncomputable def lcsBRLength (v w : List α) (B : ℕ) : ℕ := by
  classical
  exact sSup {k : ℕ | HasCommonBRSubseqOfLen v w B k}

/-- `lcsBRLength v w B` is the greatest length of a common `B`-subsequence of `v` and `w`. -/
public theorem isGreatest_lcsBRLength (v w : List α) (B : ℕ) :
    IsGreatest {k : ℕ | HasCommonBRSubseqOfLen v w B k} (lcsBRLength v w B) := by
  classical
  have hne : {k : ℕ | HasCommonBRSubseqOfLen v w B k}.Nonempty :=
    ⟨0, [], rfl, ⟨0, List.nil_sublist _⟩, ⟨0, List.nil_sublist _⟩⟩
  have hbdd : BddAbove {k : ℕ | HasCommonBRSubseqOfLen v w B k} :=
    ⟨v.length, fun k ⟨s, hs, ⟨i, hi⟩, _⟩ ↦
      hs ▸ hi.length_le.trans
        ((List.take_sublist B (v.drop i)).length_le.trans (by rw [List.length_drop]; omega))⟩
  exact ⟨Nat.sSup_mem hne hbdd, fun k hk ↦ le_csSup hbdd hk⟩

/-- Characterization of `lcsBRLength` via `IsGreatest` uniqueness. -/
public theorem lcsBRLength_eq_of_isGreatest {v w : List α} {B k : ℕ}
    (hk : IsGreatest {p : ℕ | HasCommonBRSubseqOfLen v w B p} k) :
    lcsBRLength v w B = k :=
  (isGreatest_lcsBRLength v w B).unique hk

/-- `lcsBRLength v w B ≤ min B (min v.length w.length)`. -/
public theorem lcsBRLength_le_bound (v w : List α) (B : ℕ) :
    lcsBRLength v w B ≤ B ∧ lcsBRLength v w B ≤ v.length ∧ lcsBRLength v w B ≤ w.length := by
  obtain ⟨s, hs, ⟨i, hi⟩, ⟨j, hj⟩⟩ := (isGreatest_lcsBRLength v w B).1
  refine ⟨?_, ?_, ?_⟩
  · exact hs ▸ hi.length_le.trans (List.length_take_le _ _)
  · exact hs ▸ hi.length_le.trans
      ((List.take_sublist B (v.drop i)).length_le.trans (by rw [List.length_drop]; omega))
  · exact hs ▸ hj.length_le.trans
      ((List.take_sublist B (w.drop j)).length_le.trans (by rw [List.length_drop]; omega))

/-- `lcsBRLength` is the maximum of `lcsLength ((v.drop i).take B) ((w.drop j).take B)`
over all starting indices `i ≤ v.length`, `j ≤ w.length`. -/
public theorem lcsBRLength_eq_iff [DecidableEq α] (v w : List α) (B k : ℕ) :
    lcsBRLength v w B = k ↔
      (∃ i ≤ v.length, ∃ j ≤ w.length,
        lcsLength ((v.drop i).take B) ((w.drop j).take B) = k) ∧
      (∀ i j, lcsLength ((v.drop i).take B) ((w.drop j).take B) ≤ k) := by
  constructor
  · rintro rfl
    obtain ⟨s, hs, ⟨i, hi⟩, ⟨j, hj⟩⟩ := (isGreatest_lcsBRLength v w B).1
    have hupper : ∀ i' j', lcsLength ((v.drop i').take B) ((w.drop j').take B) ≤
        lcsBRLength v w B := by
      intro i' j'
      obtain ⟨t, ht1, ht2, htlen⟩ := (isGreatest_lcsLength ((v.drop i').take B)
        ((w.drop j').take B)).1
      exact (isGreatest_lcsBRLength v w B).2 ⟨t, htlen, ⟨i', ht1⟩, ⟨j', ht2⟩⟩
    refine ⟨⟨min i v.length, Nat.min_le_right _ _, min j w.length, Nat.min_le_right _ _, ?_⟩,
      hupper⟩
    have hle : lcsBRLength v w B ≤
        lcsLength ((v.drop (min i v.length)).take B) ((w.drop (min j w.length)).take B) := by
      rw [← hs]
      apply length_le_lcsLength
      · by_cases h : i ≤ v.length
        · rwa [Nat.min_eq_left h]
        · rw [Nat.min_eq_right (by omega), List.drop_length, List.take_nil]
          rw [List.drop_eq_nil_of_le (by omega), List.take_nil] at hi
          exact hi
      · by_cases h : j ≤ w.length
        · rwa [Nat.min_eq_left h]
        · rw [Nat.min_eq_right (by omega), List.drop_length, List.take_nil]
          rw [List.drop_eq_nil_of_le (by omega), List.take_nil] at hj
          exact hj
    exact le_antisymm (hupper _ _) hle
  · rintro ⟨⟨i, -, j, -, hij⟩, hupper⟩
    apply lcsBRLength_eq_of_isGreatest
    refine ⟨?_, ?_⟩
    · obtain ⟨s, hs1, hs2, hslen⟩ := (isGreatest_lcsLength ((v.drop i).take B)
        ((w.drop j).take B)).1
      exact ⟨s, hslen.trans hij, ⟨i, hs1⟩, ⟨j, hs2⟩⟩
    · rintro p ⟨s, rfl, ⟨i', hi'⟩, ⟨j', hj'⟩⟩
      exact (length_le_lcsLength hi' hj').trans (hupper i' j')

end BoundedRange

/-! ## Non-vacuity witnesses on intended-domain inputs -/

/-- Joint non-vacuity witness showing non-trivial increasing, constant, synchronized,
symbol-constrained, and bounded-range common subsequences on concrete words over `{0, 1, 2}`. -/
public theorem defs_nonvacuity_witness :
    lcsMCLength [0, 1, 2, 0, 1] [0, 2, 1, 0, 2, 1] [⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩] = 4 ∧
    IsIncreasingGC [⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩] ∧
    lcsBRLength [0, 1, 2, 0, 1] [0, 2, 1, 0, 2, 1] 4 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · apply lcsMCLength_eq_of_isGreatest
    refine ⟨⟨[0, 1, 0, 1], rfl, ?_, ?_⟩, ?_⟩
    · let ev : Fin 4 ↪o Fin 5 := {
        toFun := ![0, 1, 3, 4]
        inj' := by decide
        map_rel_iff' := by decide
      }
      have hfin : ∀ r : Fin 3,
          (([⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩] : List GapConstraint)[r.1]).Contains
            ((![0, 1, 3, 4] : Fin 4 → Fin 5) ⟨r.1 + 1, by omega⟩ -
              (![0, 1, 3, 4] : Fin 4 → Fin 5) ⟨r.1, by omega⟩ - 1) := by decide
      refine ⟨ev, by decide, by decide, fun j hj hgc ↦ ?_⟩
      have hj3 : j < 3 := by simp at hj; omega
      exact hfin ⟨j, hj3⟩
    · let ew : Fin 4 ↪o Fin 6 := {
        toFun := ![0, 2, 3, 5]
        inj' := by decide
        map_rel_iff' := by decide
      }
      have hfin : ∀ r : Fin 3,
          (([⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩] : List GapConstraint)[r.1]).Contains
            ((![0, 2, 3, 5] : Fin 4 → Fin 6) ⟨r.1 + 1, by omega⟩ -
              (![0, 2, 3, 5] : Fin 4 → Fin 6) ⟨r.1, by omega⟩ - 1) := by decide
      refine ⟨ew, by decide, by decide, fun j hj hgc ↦ ?_⟩
      have hj3 : j < 3 := by simp at hj; omega
      exact hfin ⟨j, hj3⟩
    · intro k ⟨s, hs, hsv, hsw⟩
      have hlen : s.length ≤ lcsLength [0, 1, 2, 0, 1] [0, 2, 1, 0, 2, 1] :=
        length_le_lcsLength hsv.sublist hsw.sublist
      have hlcs : lcsLength [0, 1, 2, 0, 1] [0, 2, 1, 0, 2, 1] = 4 := by decide
      omega
  · have hfin : ∀ r : Fin 3,
        (([⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩] : List GapConstraint)[r.1]'(by simp; omega)).Subset
          (([⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩] : List GapConstraint)[r.1 + 1]'(by simp; omega)) := by
      decide
    intro i hi
    have hi3 : i < 3 := by simp at hi; omega
    exact hfin ⟨i, hi3⟩
  · rw [lcsBRLength_eq_iff]
    refine ⟨⟨0, by decide, 0, by decide, by decide⟩, fun i j ↦ ?_⟩
    by_cases hi : i < 5
    · by_cases hj : j < 6
      · have hfin : ∀ (a : Fin 5) (b : Fin 6),
            lcsLength (([0, 1, 2, 0, 1].drop a.1).take 4)
              (([0, 2, 1, 0, 2, 1].drop b.1).take 4) ≤ 3 := by decide
        exact hfin ⟨i, hi⟩ ⟨j, hj⟩
      · have hnil : ([0, 2, 1, 0, 2, 1] : List ℕ).drop j = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        rw [hnil, List.take_nil, lcsLength_nil_right]
        exact Nat.zero_le _
    · have hnil : ([0, 1, 2, 0, 1] : List ℕ).drop i = [] :=
        List.drop_eq_nil_of_le (by simp; omega)
      rw [hnil, List.take_nil, lcsLength_nil_left]
      exact Nat.zero_le _

end Papers.arxiv_2304_05270
