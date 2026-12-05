module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Fleischhacker, Kasper Green Larsen,
   Maciej Obremski, Mark Simkin, "Invertible Bloom Lookup Tables with Less Memory and
   Randomness", arXiv:2306.07583, https://arxiv.org/abs/2306.07583, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2024.54. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Basic and Stacked Invertible Bloom Lookup Tables (Section 4.1, Figures 1–2)

This module formalizes the data structures and deterministic peeling invariants for Basic IBLTs
(Figure 2, `fig:basicfilter`, `main.tex:372-413`) and Stacked IBLTs (Figure 1, `fig:stackedfilter`,
`main.tex:337-370`) from Fleischhacker, Larsen, Obremski, and Simkin (`arXiv:2306.07583`).

## Main definitions

* `Papers.arxiv_2306_07583.BasicIBLT`: a `ρ × γ` basic IBLT storing `keySum`, `valSum`, and
  integer `count` matrices over additive groups `K` and `V`.
* `Papers.arxiv_2306_07583.basicInit`, `basicInsert`, `basicDelete`, `basicListEntries`: the
  four basic IBLT operations (`BasicInit`, `BasicInsert`, `BasicDelete`, `BasicListEntries`).
* `Papers.arxiv_2306_07583.StackedConfig`, `StackedIBLT`, `StackedHash`: level dimensions and
  stacked IBLT state across `numLevels` basic IBLT tables.
* `Papers.arxiv_2306_07583.stackedInit`, `stackedInsert`, `stackedDelete`, `stackedListEntries`:
  the four stacked IBLT operations (`Init`, `Insert`, `Delete`, `ListEntries`).
* `Papers.arxiv_2306_07583.UniqueKeys`, `remSet`, `collidingInRow`: key-uniqueness predicate
  and iterative peeling remainder sets.

## Main results

* `Papers.arxiv_2306_07583.basicListEntries_basicInsert_eq`: `basicListEntries` on a table
  containing a key-unique set `R` returns exactly the entries hashing uniquely in at least one row.
* `Papers.arxiv_2306_07583.stackedListEntries_eq_iff`: `stackedListEntries` recovers `S \ S̃`
  (for `S̃ ⊆ S`) if and only if the final peeling remainder `remSet` is empty.
* `Papers.arxiv_2306_07583.collidingInBasic_subset_collidingInRow`: every element surviving a
  level collides in every row of that level.
-/

public section

namespace Papers.arxiv_2306_07583

open Finset

/-- A basic IBLT with `ρ` rows and `γ` columns over key group `K` and value group `V`
(`fig:basicfilter`, `main.tex:372-413`). -/
@[ext]
structure BasicIBLT (K V : Type*) (ρ γ : ℕ) where
  /-- Matrix `K` of cell key sums. -/
  keySum : Fin ρ → Fin γ → K
  /-- Matrix `V` of cell value sums. -/
  valSum : Fin ρ → Fin γ → V
  /-- Matrix `C` of cell integer counts. -/
  count : Fin ρ → Fin γ → ℤ

/-- Initialize an empty basic IBLT with all entries set to zero
(`BasicInit`, `main.tex:374-379`). -/
def basicInit {K V : Type*} [Zero K] [Zero V] {ρ γ : ℕ} : BasicIBLT K V ρ γ where
  keySum := fun _ _ => 0
  valSum := fun _ _ => 0
  count := fun _ _ => 0

/-- Insert a finite set `S` of key-value pairs into a basic IBLT using row hash functions `h`
(`BasicInsert`, `main.tex:380-388`). -/
def basicInsert {K V : Type*} [AddCommMonoid K] [AddCommMonoid V] {ρ γ : ℕ}
    (T : BasicIBLT K V ρ γ) (S : Finset (K × V)) (h : Fin ρ → K → Fin γ) :
    BasicIBLT K V ρ γ where
  keySum := fun r j => T.keySum r j + ∑ p ∈ S with h r p.1 = j, p.1
  valSum := fun r j => T.valSum r j + ∑ p ∈ S with h r p.1 = j, p.2
  count := fun r j => T.count r j + ∑ _p ∈ S with h r _p.1 = j, (1 : ℤ)

/-- Delete a finite set `S̃` of key-value pairs from a basic IBLT using row hash functions `h`
(`BasicDelete`, `main.tex:390-398`). -/
def basicDelete {K V : Type*} [AddCommGroup K] [AddCommGroup V] {ρ γ : ℕ}
    (T : BasicIBLT K V ρ γ) (S : Finset (K × V)) (h : Fin ρ → K → Fin γ) :
    BasicIBLT K V ρ γ where
  keySum := fun r j => T.keySum r j - ∑ p ∈ S with h r p.1 = j, p.1
  valSum := fun r j => T.valSum r j - ∑ p ∈ S with h r p.1 = j, p.2
  count := fun r j => T.count r j - ∑ _p ∈ S with h r _p.1 = j, (1 : ℤ)

/-- Extract all key-value pairs from cells of count `1`
(`BasicListEntries`, `main.tex:399-406`). -/
def basicListEntries {K V : Type*} [DecidableEq K] [DecidableEq V] {ρ γ : ℕ}
    (T : BasicIBLT K V ρ γ) : Finset (K × V) :=
  ((Finset.univ : Finset (Fin ρ × Fin γ)).filter fun ij => T.count ij.1 ij.2 = 1).image
    fun ij => (T.keySum ij.1 ij.2, T.valSum ij.1 ij.2)

/-- A finite set of key-value pairs has *unique keys* if each key appears with at most one value. -/
def UniqueKeys {K V : Type*} (S : Finset (K × V)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2

/-- Characterization of `UniqueKeys`. -/
theorem uniqueKeys_iff {K V : Type*} {S : Finset (K × V)} :
    UniqueKeys S ↔ ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2 := by
  rw [UniqueKeys]

/-- Key uniqueness is inherited by subsets. -/
theorem UniqueKeys.subset {K V : Type*} {S₁ S₂ : Finset (K × V)}
    (h : UniqueKeys S₂) (hsub : S₁ ⊆ S₂) : UniqueKeys S₁ :=
  fun p hp q hq hkq => h p (hsub hp) q (hsub hq) hkq

/-- In a key-unique finset, pairs with equal keys are equal. -/
theorem UniqueKeys.eq_of_fst_eq {K V : Type*} {S : Finset (K × V)} (h : UniqueKeys S)
    {p q : K × V} (hp : p ∈ S) (hq : q ∈ S) (hk : p.1 = q.1) : p = q :=
  Prod.ext hk (h p hp q hq hk)

private theorem sum_filter_sub_of_subset {α M : Type*} [AddCommGroup M] [DecidableEq α]
    {S S' : Finset α} (hsub : S' ⊆ S) (P : α → Prop) [DecidablePred P] (f : α → M) :
    (∑ p ∈ S with P p, f p) - (∑ p ∈ S' with P p, f p) = ∑ p ∈ S \ S' with P p, f p := by
  have hsplit : (S.filter P) = ((S \ S').filter P) ∪ (S'.filter P) := by
    ext p
    simp only [mem_filter, mem_union, mem_sdiff]
    constructor
    · intro ⟨hp, hP⟩
      by_cases hp' : p ∈ S'
      · exact Or.inr ⟨hp', hP⟩
      · exact Or.inl ⟨⟨hp, hp'⟩, hP⟩
    · rintro (⟨⟨hp, _⟩, hP⟩ | ⟨hp', hP⟩)
      · exact ⟨hp, hP⟩
      · exact ⟨hsub hp', hP⟩
  have hdisj : Disjoint ((S \ S').filter P) (S'.filter P) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter, mem_sdiff] at hp1 hp2
    exact hp1.1.2 hp2.1
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_right]

/-- Deleting a subset `S̃ ⊆ S` after inserting `S` into an empty basic IBLT yields the same table
as inserting `S \ S̃`. -/
theorem basicDelete_basicInsert_of_subset {K V : Type*} [AddCommGroup K] [AddCommGroup V]
    [DecidableEq K] [DecidableEq V] {ρ γ : ℕ}
    {S S' : Finset (K × V)} (hsub : S' ⊆ S) (h : Fin ρ → K → Fin γ) :
    basicDelete (basicInsert basicInit S h) S' h = basicInsert basicInit (S \ S') h := by
  ext r j
  · simp only [basicDelete, basicInsert, basicInit, zero_add]
    exact sum_filter_sub_of_subset hsub (fun p => h r p.1 = j) Prod.fst
  · simp only [basicDelete, basicInsert, basicInit, zero_add]
    exact sum_filter_sub_of_subset hsub (fun p => h r p.1 = j) Prod.snd
  · simp only [basicDelete, basicInsert, basicInit, zero_add]
    exact sum_filter_sub_of_subset hsub (fun p => h r p.1 = j) (fun _ => (1 : ℤ))

/-- Elements of `R` that hash uniquely in at least one row of `h`. -/
def uniqueInBasic {K V : Type*} [DecidableEq K] [DecidableEq V] {ρ γ : ℕ}
    (h : Fin ρ → K → Fin γ) (R : Finset (K × V)) : Finset (K × V) :=
  R.filter fun p => ∃ r : Fin ρ, ∀ q ∈ R, h r q.1 = h r p.1 → q = p

/-- Elements of `R` that collide with another element of `R` in every row of `h`. -/
def collidingInBasic {K V : Type*} [DecidableEq K] [DecidableEq V] {ρ γ : ℕ}
    (h : Fin ρ → K → Fin γ) (R : Finset (K × V)) : Finset (K × V) :=
  R \ uniqueInBasic h R

/-- Elements of `R` that collide with another element of `R` under a single row hash `h_r`. -/
def collidingInRow {K V : Type*} [DecidableEq K] [DecidableEq V] {γ : ℕ}
    (h_r : K → Fin γ) (R : Finset (K × V)) : Finset (K × V) :=
  R.filter fun p => ∃ q ∈ R, q ≠ p ∧ h_r q.1 = h_r p.1

/-- `BasicListEntries` on `BasicInsert BasicInit R h` recovers exactly `uniqueInBasic h R`. -/
theorem basicListEntries_basicInsert_eq {K V : Type*} [AddCommMonoid K] [AddCommMonoid V]
    [DecidableEq K] [DecidableEq V] {ρ γ : ℕ}
    (R : Finset (K × V)) (h : Fin ρ → K → Fin γ) :
    basicListEntries (basicInsert basicInit R h) = uniqueInBasic h R := by
  ext p
  simp only [basicListEntries, basicInsert, basicInit, uniqueInBasic, zero_add,
    mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨r, j, hcnt, hkv⟩
    have hcard : (R.filter fun q => h r q.1 = j).card = 1 := by
      have : (∑ _q ∈ R with h r _q.1 = j, (1 : ℤ)) =
          ((R.filter fun q => h r q.1 = j).card : ℤ) := by
        simp
      rw [this] at hcnt
      exact_mod_cast hcnt
    obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp hcard
    have hq₀_mem : q₀ ∈ R ∧ h r q₀.1 = j := by
      have : q₀ ∈ R.filter fun q => h r q.1 = j := by
        rw [hq₀]; exact Finset.mem_singleton_self q₀
      exact Finset.mem_filter.mp this
    rw [hq₀, Finset.sum_singleton, Finset.sum_singleton] at hkv
    have hpq : p = q₀ := by
      rcases p with ⟨pk, pv⟩; rcases q₀ with ⟨qk, qv⟩
      simp only [Prod.mk.injEq] at hkv ⊢
      exact ⟨hkv.1.symm, hkv.2.symm⟩
    subst hpq
    refine ⟨hq₀_mem.1, r, fun q hq hh => ?_⟩
    have hq_filt : q ∈ R.filter fun x => h r x.1 = j :=
      Finset.mem_filter.mpr ⟨hq, hh.trans hq₀_mem.2⟩
    rw [hq₀] at hq_filt
    exact Finset.mem_singleton.mp hq_filt
  · rintro ⟨hpR, r, huniq⟩
    have hfilt : (R.filter fun q => h r q.1 = h r p.1) = {p} := by
      ext q
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hq, hh⟩ => huniq q hq hh, fun hqp => hqp.symm ▸ ⟨hpR, rfl⟩⟩
    refine ⟨r, h r p.1, ?_, ?_⟩
    · rw [hfilt, Finset.sum_singleton]
    · rw [hfilt, Finset.sum_singleton, Finset.sum_singleton]

/-- Every element colliding in all rows of `h` collides in each individual row `r`. -/
theorem collidingInBasic_subset_collidingInRow {K V : Type*} [DecidableEq K] [DecidableEq V]
    {ρ γ : ℕ} (h : Fin ρ → K → Fin γ) (R : Finset (K × V)) (r : Fin ρ) :
    collidingInBasic h R ⊆ collidingInRow (h r) R := by
  intro p hp
  simp only [collidingInBasic, uniqueInBasic, mem_sdiff, mem_filter, not_and, not_exists,
    not_forall] at hp
  simp only [collidingInRow, mem_filter]
  obtain ⟨q, hqR, hhq, hne⟩ := hp.2 hp.1 r
  exact ⟨hp.1, q, hqR, hne, hhq⟩

/-- Membership characterization for `uniqueInBasic`. -/
theorem mem_uniqueInBasic_iff {K V : Type*} [DecidableEq K] [DecidableEq V] {ρ γ : ℕ}
    (h : Fin ρ → K → Fin γ) (R : Finset (K × V)) (p : K × V) :
    p ∈ uniqueInBasic h R ↔ p ∈ R ∧ ∃ r : Fin ρ, ∀ q ∈ R, h r q.1 = h r p.1 → q = p := by
  simp [uniqueInBasic]

/-- Membership characterization for `collidingInBasic`. -/
theorem mem_collidingInBasic_iff {K V : Type*} [DecidableEq K] [DecidableEq V] {ρ γ : ℕ}
    (h : Fin ρ → K → Fin γ) (R : Finset (K × V)) (p : K × V) :
    p ∈ collidingInBasic h R ↔ p ∈ R ∧ p ∉ uniqueInBasic h R := by
  simp [collidingInBasic]

/-- Membership characterization for `collidingInRow`. -/
theorem mem_collidingInRow_iff {K V : Type*} [DecidableEq K] [DecidableEq V] {γ : ℕ}
    (h_r : K → Fin γ) (R : Finset (K × V)) (p : K × V) :
    p ∈ collidingInRow h_r R ↔ p ∈ R ∧ ∃ q ∈ R, q ≠ p ∧ h_r q.1 = h_r p.1 := by
  simp [collidingInRow]

/-- If `R` has at most one element and `ρ ≥ 1`, no element of `R` collides in `h`. -/
theorem collidingInBasic_eq_empty_of_card_le_one {K V : Type*} [DecidableEq K] [DecidableEq V]
    {ρ γ : ℕ} (hρ : 0 < ρ) (h : Fin ρ → K → Fin γ) {R : Finset (K × V)} (hR : R.card ≤ 1) :
    collidingInBasic h R = ∅ := by
  ext p
  rw [mem_collidingInBasic_iff, mem_uniqueInBasic_iff]
  simp only [notMem_empty, iff_false]
  intro ⟨hpR, hnot⟩
  exact hnot ⟨hpR, ⟨0, hρ⟩, fun q hqR _ => Finset.card_le_one.mp hR q hqR p hpR⟩

/-! ### Stacked IBLT (`fig:stackedfilter`, `main.tex:337-370`) -/

/-- Dimension schedule for a Stacked IBLT: `numLevels` basic IBLT levels, where level `t` has
`rows t` rows and `cols t` columns. -/
structure StackedConfig where
  /-- Number of stacked basic IBLT levels. -/
  numLevels : ℕ
  /-- Number of rows `ρ_t` in level `t`. -/
  rows : Fin numLevels → ℕ
  /-- Number of columns `γ_t` in level `t`. -/
  cols : Fin numLevels → ℕ

/-- Total number of cells across all levels of a `StackedConfig`. -/
def StackedConfig.totalCells (cfg : StackedConfig) : ℕ :=
  ∑ t : Fin cfg.numLevels, cfg.rows t * cfg.cols t

/-- Formula for `StackedConfig.totalCells`. -/
theorem StackedConfig.totalCells_eq (cfg : StackedConfig) :
    cfg.totalCells = ∑ t : Fin cfg.numLevels, cfg.rows t * cfg.cols t := by
  rw [StackedConfig.totalCells]

/-- A vector of hash functions `h` for a Stacked IBLT with configuration `cfg`. -/
abbrev StackedHash (K : Type*) (cfg : StackedConfig) :=
  ∀ t : Fin cfg.numLevels, Fin (cfg.rows t) → K → Fin (cfg.cols t)

/-- A Stacked IBLT consisting of one `BasicIBLT` per level
(`fig:stackedfilter`, `main.tex:337-370`). -/
@[ext]
structure StackedIBLT (K V : Type*) (cfg : StackedConfig) where
  /-- The level-`t` basic IBLT table `T_t`. -/
  tables : ∀ t : Fin cfg.numLevels, BasicIBLT K V (cfg.rows t) (cfg.cols t)

/-- Initialize an empty Stacked IBLT (`Init`, `main.tex:339-346`). -/
def stackedInit {K V : Type*} [Zero K] [Zero V] {cfg : StackedConfig} :
    StackedIBLT K V cfg where
  tables := fun _ => basicInit

/-- Insert a finite set `S` into every level of a Stacked IBLT (`Insert`, `main.tex:348-352`). -/
def stackedInsert {K V : Type*} [AddCommMonoid K] [AddCommMonoid V] {cfg : StackedConfig}
    (T : StackedIBLT K V cfg) (S : Finset (K × V)) (h : StackedHash K cfg) :
    StackedIBLT K V cfg where
  tables := fun t => basicInsert (T.tables t) S (h t)

/-- Delete a finite set `S̃` from every level of a Stacked IBLT (`Delete`, `main.tex:353-357`). -/
def stackedDelete {K V : Type*} [AddCommGroup K] [AddCommGroup V] {cfg : StackedConfig}
    (T : StackedIBLT K V cfg) (S : Finset (K × V)) (h : StackedHash K cfg) :
    StackedIBLT K V cfg where
  tables := fun t => basicDelete (T.tables t) S (h t)

/-- Prefix decoding loop of `ListEntries` over the first `m ≤ cfg.numLevels` levels
(`main.tex:360-366`). -/
def stackedListEntriesAux {K V : Type*} [AddCommGroup K] [AddCommGroup V]
    [DecidableEq K] [DecidableEq V] {cfg : StackedConfig}
    (T : StackedIBLT K V cfg) (h : StackedHash K cfg) :
    (m : ℕ) → m ≤ cfg.numLevels → Finset (K × V)
  | 0, _ => ∅
  | m + 1, hm =>
    let S' := stackedListEntriesAux T h m (Nat.le_of_succ_le hm)
    let t : Fin cfg.numLevels := ⟨m, hm⟩
    let T' := basicDelete (T.tables t) S' (h t)
    S' ∪ basicListEntries T'

/-- Decode all entries from a Stacked IBLT (`ListEntries`, `main.tex:360-366`). -/
def stackedListEntries {K V : Type*} [AddCommGroup K] [AddCommGroup V]
    [DecidableEq K] [DecidableEq V] {cfg : StackedConfig}
    (T : StackedIBLT K V cfg) (h : StackedHash K cfg) : Finset (K × V) :=
  stackedListEntriesAux T h cfg.numLevels le_rfl

/-- Remaining unpeeled entries after peeling the first `m ≤ cfg.numLevels` levels from `R`. -/
def remSet {K V : Type*} [DecidableEq K] [DecidableEq V] (cfg : StackedConfig)
    (h : StackedHash K cfg) (R : Finset (K × V)) :
    (m : ℕ) → m ≤ cfg.numLevels → Finset (K × V)
  | 0, _ => R
  | m + 1, hm => collidingInBasic (h ⟨m, hm⟩) (remSet cfg h R m (Nat.le_of_succ_le hm))

/-- Base equation for `remSet` at `0`. -/
@[simp]
theorem remSet_zero {K V : Type*} [DecidableEq K] [DecidableEq V] (cfg : StackedConfig)
    (h : StackedHash K cfg) (R : Finset (K × V)) :
    remSet cfg h R 0 (Nat.zero_le _) = R := by
  rw [remSet]

/-- Step equation for `remSet` at `m + 1`. -/
@[simp]
theorem remSet_succ {K V : Type*} [DecidableEq K] [DecidableEq V] (cfg : StackedConfig)
    (h : StackedHash K cfg) (R : Finset (K × V)) (m : ℕ) (hm : m + 1 ≤ cfg.numLevels) :
    remSet cfg h R (m + 1) hm =
      collidingInBasic (h ⟨m, hm⟩) (remSet cfg h R m (Nat.le_of_succ_le hm)) := by
  rw [remSet]

/-- `remSet` is always a subset of `R`. -/
theorem remSet_subset {K V : Type*} [DecidableEq K] [DecidableEq V] (cfg : StackedConfig)
    (h : StackedHash K cfg) (R : Finset (K × V)) (m : ℕ) (hm : m ≤ cfg.numLevels) :
    remSet cfg h R m hm ⊆ R := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [remSet_succ]
    exact Finset.sdiff_subset.trans (ih (Nat.le_of_succ_le hm))

/-- `remSet` at step `m` depends only on the hash functions of levels `< m`. -/
theorem remSet_congr_lt {K V : Type*} [DecidableEq K] [DecidableEq V] (cfg : StackedConfig)
    (h₁ h₂ : StackedHash K cfg) (R : Finset (K × V)) (m : ℕ) (hm : m ≤ cfg.numLevels)
    (hagree : ∀ t : Fin cfg.numLevels, t.1 < m → h₁ t = h₂ t) :
    remSet cfg h₁ R m hm = remSet cfg h₂ R m hm := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [remSet_succ]
    rw [ih (Nat.le_of_succ_le hm) (fun t ht => hagree t (Nat.lt_succ_of_lt ht)),
      hagree ⟨m, hm⟩ (Nat.lt_succ_self m)]

/-- Loop invariant for `stackedListEntriesAux`: after `m` levels, the decoded set `S'` is a subset
of `R := S \ S̃` and its complement `R \ S'` equals `remSet cfg h R m hm`. -/
theorem stackedListEntriesAux_invariant {K V : Type*} [AddCommGroup K] [AddCommGroup V]
    [DecidableEq K] [DecidableEq V] {cfg : StackedConfig}
    {S S' : Finset (K × V)} (hsub : S' ⊆ S) (h : StackedHash K cfg)
    (m : ℕ) (hm : m ≤ cfg.numLevels) :
    let T := stackedDelete (stackedInsert stackedInit S h) S' h
    let dec := stackedListEntriesAux T h m hm
    dec ⊆ S \ S' ∧ (S \ S') \ dec = remSet cfg h (S \ S') m hm := by
  induction m with
  | zero =>
    simp [stackedListEntriesAux, remSet]
  | succ m ih =>
    obtain ⟨hdec_sub, hdiff⟩ := ih (Nat.le_of_succ_le hm)
    set T := stackedDelete (stackedInsert stackedInit S h) S' h
    set R := S \ S'
    set prev := stackedListEntriesAux T h m (Nat.le_of_succ_le hm)
    set t : Fin cfg.numLevels := ⟨m, hm⟩
    have hT_t : T.tables t = basicInsert basicInit R (h t) :=
      basicDelete_basicInsert_of_subset hsub (h t)
    have hdel_t : basicDelete (T.tables t) prev (h t) = basicInsert basicInit (R \ prev) (h t) := by
      rw [hT_t]
      exact basicDelete_basicInsert_of_subset hdec_sub (h t)
    have hlist_t : basicListEntries (basicDelete (T.tables t) prev (h t)) =
        uniqueInBasic (h t) (remSet cfg h R m (Nat.le_of_succ_le hm)) := by
      rw [hdel_t, basicListEntries_basicInsert_eq, hdiff]
    have huniq_sub : uniqueInBasic (h t) (remSet cfg h R m (Nat.le_of_succ_le hm)) ⊆ R := by
      rw [← hdiff]
      exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
    refine ⟨?_, ?_⟩
    · change prev ∪ basicListEntries (basicDelete (T.tables t) prev (h t)) ⊆ R
      rw [hlist_t]
      exact Finset.union_subset hdec_sub huniq_sub
    · change R \ (prev ∪ basicListEntries (basicDelete (T.tables t) prev (h t))) =
        collidingInBasic (h t) (remSet cfg h R m (Nat.le_of_succ_le hm))
      rw [hlist_t]
      ext p
      simp only [collidingInBasic, mem_sdiff, mem_union, ← hdiff]
      tauto

/-- Exact success criterion for `stackedListEntries` on
`stackedDelete (stackedInsert stackedInit S h) S' h`. -/
theorem stackedListEntries_eq_iff {K V : Type*} [AddCommGroup K] [AddCommGroup V]
    [DecidableEq K] [DecidableEq V] {cfg : StackedConfig}
    {S S' : Finset (K × V)} (hsub : S' ⊆ S) (h : StackedHash K cfg) :
    stackedListEntries (stackedDelete (stackedInsert stackedInit S h) S' h) h = S \ S' ↔
      remSet cfg h (S \ S') cfg.numLevels le_rfl = ∅ := by
  obtain ⟨hdec_sub, hdiff⟩ := stackedListEntriesAux_invariant hsub h cfg.numLevels le_rfl
  change stackedListEntriesAux _ h cfg.numLevels le_rfl = S \ S' ↔ _
  rw [← hdiff, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun hEq => hEq ▸ Finset.Subset.refl _, fun hsup => Finset.Subset.antisymm hdec_sub hsup⟩

end Papers.arxiv_2306_07583
