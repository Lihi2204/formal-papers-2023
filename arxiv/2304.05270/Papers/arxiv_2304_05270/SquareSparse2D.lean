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

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Heap
public import Papers.arxiv_2304_05270.MaxDeque1D
public import Papers.arxiv_2304_05270.RAMUtil
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic 2D Square Sparse Table for `O(1)` Square RMQ and `O(log N)` Updates

Implements the dynamic 2D Range Maximum Query structure (extending Sparse Tables from
Bender and Farach-Colton 2000) used in Section 3.3 (`sec:alphc`, `main.tex:493-497`) of
Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`) to obtain `O(N log N)` for
`LCS-ΣR`/`LCS-ΣL` and `O(N σ log N)` for `LCS-Σ`.

## Main definitions

* `sqMax`: maximum of `M` over the `2^t × 2^t` bottom-right-anchored square
  `[i + 1 - 2^t, i] × [j + 1 - 2^t, j]` (truncated at `0` near grid borders).
* `sqSparseLogCode`: `O(n)` Word-RAM preprocessing building `logTab[1..n]` (`Nat.log 2 d`) and
  `pow2Tab[0..log n]` (`2^t`).
* `sqSparseUpdateCode`: `O(log n + 1)` Word-RAM subroutine updating `S[0..K, i, j]` after writing
  `M[i, j]`.
* `sqSparseQueryCode`: `O(1)` Word-RAM subroutine answering any square-window query
  `rectWindowMax M l u l u i j` in at most 4 table lookups.

## Main results

* `sqMax_zero`, `sqMax_succ`: branch-free `ℕ`-subtraction recurrence for `sqMax`.
* `rectWindowMax_eq_sqMax_four`: exact 4-corner covering identity for all interior and
  border-truncated square windows `[i - u, i - l] × [j - u, j - l]`.
* `exec_sqSparseLog`, `exec_sqSparseUpdate`, `exec_sqSparseQuery`: Word-RAM correctness and
  complexity certificates.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Pure Mathematical 2D Square Sparse Table -/

/-- Maximum of `M : ℕ → ℕ → ℕ` over the bottom-right-anchored `2^t × 2^t` square
`[i + 1 - 2^t, i] × [j + 1 - 2^t, j]` (clamped at `0`). -/
@[expose] public def sqMax (M : ℕ → ℕ → ℕ) (t i j : ℕ) : ℕ :=
  (Finset.Icc (i + 1 - 2 ^ t) i).sup fun r ↦
    (Finset.Icc (j + 1 - 2 ^ t) j).sup fun c ↦ M r c

/-- Level-0 square sparse table entry is `M i j`. -/
public theorem sqMax_zero (M : ℕ → ℕ → ℕ) (i j : ℕ) : sqMax M 0 i j = M i j := by
  simp [sqMax]

/-- 1D interval doubling identity under truncated `ℕ` subtraction: for all `i` and `h ≥ 1`,
`Icc (i + 1 - 2 * h) i = Icc ((i - h) + 1 - h) (i - h) ∪ Icc (i + 1 - h) i`. -/
private theorem icc_double_eq_union (i h : ℕ) (hh : 1 ≤ h) :
    Finset.Icc (i + 1 - 2 * h) i =
      Finset.Icc ((i - h) + 1 - h) (i - h) ∪ Finset.Icc (i + 1 - h) i := by
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

/-- Distributivity of `Finset.sup` over binary `max` on `ℕ`. -/
private theorem finset_sup_max_distrib {α : Type*} (S : Finset α) (f g : α → ℕ) :
    S.sup (fun r ↦ max (f r) (g r)) = max (S.sup f) (S.sup g) :=
  le_antisymm
    (Finset.sup_le fun _r hr ↦ max_le_max (Finset.le_sup (f := f) hr) (Finset.le_sup (f := g) hr))
    (max_le
      (Finset.sup_le fun r hr ↦
        (le_max_left (f r) (g r)).trans (Finset.le_sup (f := fun r ↦ max (f r) (g r)) hr))
      (Finset.sup_le fun r hr ↦
        (le_max_right (f r) (g r)).trans (Finset.le_sup (f := fun r ↦ max (f r) (g r)) hr)))

/-- Branch-free recurrence for `sqMax` at level `t + 1` in terms of four level-`t` entries. -/
public theorem sqMax_succ (M : ℕ → ℕ → ℕ) (t i j : ℕ) :
    sqMax M (t + 1) i j =
      max (max (sqMax M t i j) (sqMax M t (i - 2 ^ t) j))
          (max (sqMax M t i (j - 2 ^ t)) (sqMax M t (i - 2 ^ t) (j - 2 ^ t))) := by
  have hh : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
  unfold sqMax
  rw [h2, icc_double_eq_union i (2 ^ t) hh, Finset.sup_union]
  have hrow : ∀ S : Finset ℕ,
      S.sup (fun r ↦ (Finset.Icc (j + 1 - 2 * 2 ^ t) j).sup fun c ↦ M r c) =
        max (S.sup fun r ↦ (Finset.Icc (j + 1 - 2 ^ t) j).sup fun c ↦ M r c)
            (S.sup fun r ↦ (Finset.Icc ((j - 2 ^ t) + 1 - 2 ^ t) (j - 2 ^ t)).sup
              fun c ↦ M r c) := by
    intro S
    rw [icc_double_eq_union j (2 ^ t) hh]
    have hstep : (fun r ↦ (Finset.Icc ((j - 2 ^ t) + 1 - 2 ^ t) (j - 2 ^ t) ∪
        Finset.Icc (j + 1 - 2 ^ t) j).sup fun c ↦ M r c) =
        (fun r ↦ max ((Finset.Icc (j + 1 - 2 ^ t) j).sup fun c ↦ M r c)
          ((Finset.Icc ((j - 2 ^ t) + 1 - 2 ^ t) (j - 2 ^ t)).sup fun c ↦ M r c)) := by
      ext r; rw [Finset.sup_union, max_comm]
    rw [hstep, finset_sup_max_distrib]
  rw [hrow, hrow]
  ac_rfl

/-- 1D covering of an interval `[a, b]` by two overlapping blocks of length `h = 2 ^ Nat.log 2 d`
when `b - a + 1 ≤ d` and either `a = 0` (border-truncated) or `b - a + 1 = d` (full width). -/
private theorem icc_cover_two {a b d : ℕ} (hab : a ≤ b) (hd1 : 1 ≤ d)
    (hle : b - a + 1 ≤ d) (hside : a = 0 ∨ b - a + 1 = d) :
    let h := 2 ^ Nat.log 2 d
    let pa := min (a + h - 1) b
    Finset.Icc a b = Finset.Icc (pa + 1 - h) pa ∪ Finset.Icc (b + 1 - h) b := by
  intro h pa
  have hh1 : 1 ≤ h := Nat.one_le_two_pow
  have hh_le : h ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hd_lt : d < 2 * h := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    rw [Nat.pow_succ, Nat.mul_comm] at this
    exact this
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc]
  dsimp only [pa]
  rcases hside with rfl | hfull <;> omega

/-- Exact 4-corner square-sparse-table query formula for `rectWindowMax M l u l u i j`
(`l ≤ u`, `l ≤ i`, `l ≤ j`), valid both in the interior and at truncated grid borders. -/
public theorem rectWindowMax_eq_sqMax_four {M : ℕ → ℕ → ℕ} {l u i j : ℕ}
    (hlu : l ≤ u) (hi : l ≤ i) (hj : l ≤ j) :
    let r₁ := i - u
    let r₂ := i - l
    let c₁ := j - u
    let c₂ := j - l
    let d := max (r₂ - r₁ + 1) (c₂ - c₁ + 1)
    let t := Nat.log 2 d
    let h := 2 ^ t
    let ra := min (r₁ + h - 1) r₂
    let ca := min (c₁ + h - 1) c₂
    rectWindowMax M l u l u i j =
      max (max (sqMax M t ra ca) (sqMax M t ra c₂))
          (max (sqMax M t r₂ ca) (sqMax M t r₂ c₂)) := by
  intro r₁ r₂ c₁ c₂ d t h ra ca
  have hr_le : r₁ ≤ r₂ := by dsimp [r₁, r₂]; omega
  have hc_le : c₁ ≤ c₂ := by dsimp [c₁, c₂]; omega
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hr_side : r₁ = 0 ∨ r₂ - r₁ + 1 = d := by
    dsimp [r₁, r₂, c₁, c₂, d]; omega
  have hc_side : c₁ = 0 ∨ c₂ - c₁ + 1 = d := by
    dsimp [r₁, r₂, c₁, c₂, d]; omega
  have hI_eq : Finset.Ico (i - u) (i + 1 - l) = Finset.Icc r₁ r₂ := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc, r₁, r₂]; omega
  have hJ_eq : Finset.Ico (j - u) (j + 1 - l) = Finset.Icc c₁ c₂ := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc, c₁, c₂]; omega
  have hcovR := icc_cover_two hr_le hd1 (le_max_left _ _) hr_side
  have hcovC := icc_cover_two hc_le hd1 (le_max_right _ _) hc_side
  have hswap : rectWindowMax M l u l u i j =
      (Finset.Icc r₁ r₂).sup fun r ↦ (Finset.Icc c₁ c₂).sup fun c ↦ M r c := by
    rw [rectWindowMax_eq, hI_eq, hJ_eq]
    exact Finset.sup_comm (Finset.Icc c₁ c₂) (Finset.Icc r₁ r₂) (fun c r ↦ M r c)
  rw [hswap, hcovR, Finset.sup_union]
  have hrow : ∀ S : Finset ℕ,
      S.sup (fun r ↦ (Finset.Icc c₁ c₂).sup fun c ↦ M r c) =
        max (S.sup fun r ↦ (Finset.Icc (ca + 1 - h) ca).sup fun c ↦ M r c)
            (S.sup fun r ↦ (Finset.Icc (c₂ + 1 - h) c₂).sup fun c ↦ M r c) := by
    intro S
    rw [hcovC]
    have hstep : (fun r ↦ (Finset.Icc (ca + 1 - h) ca ∪ Finset.Icc (c₂ + 1 - h) c₂).sup
        fun c ↦ M r c) =
        (fun r ↦ max ((Finset.Icc (ca + 1 - h) ca).sup fun c ↦ M r c)
          ((Finset.Icc (c₂ + 1 - h) c₂).sup fun c ↦ M r c)) := by
      ext r; rw [Finset.sup_union]
    rw [hstep, finset_sup_max_distrib]
  rw [hrow, hrow]
  rfl

/-- When `i < l` or `j < l`, `rectWindowMax M l u l u i j = 0`. -/
public theorem rectWindowMax_eq_zero_of_lt {M : ℕ → ℕ → ℕ} {l u i j : ℕ}
    (hlt : i < l ∨ j < l) : rectWindowMax M l u l u i j = 0 := by
  rw [rectWindowMax_eq]
  rcases hlt with hi | hj
  · have hI : Finset.Ico (i - u) (i + 1 - l) = ∅ := by
      rw [Finset.Ico_eq_empty_iff]; omega
    simp [hI]
  · have hJ : Finset.Ico (j - u) (j + 1 - l) = ∅ := by
      rw [Finset.Ico_eq_empty_iff]; omega
    simp [hJ]

/-- `sqMax M t i j` only depends on cells `(r, c)` with `r ≤ i` and `c ≤ j`. -/
public theorem sqMax_congr {M₁ M₂ : ℕ → ℕ → ℕ} {t i j : ℕ}
    (h : ∀ r ≤ i, ∀ c ≤ j, M₁ r c = M₂ r c) : sqMax M₁ t i j = sqMax M₂ t i j := by
  unfold sqMax
  refine Finset.sup_congr rfl fun r hr ↦ Finset.sup_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_Icc] at hr hc
  exact h r hr.2 c hc.2

/-- Upper bound: if every entry of `M` on `r ≤ i, c ≤ j` is `≤ B`, then `sqMax M t i j ≤ B`. -/
public theorem sqMax_le_of_le {M : ℕ → ℕ → ℕ} {t i j B : ℕ}
    (h : ∀ r ≤ i, ∀ c ≤ j, M r c ≤ B) : sqMax M t i j ≤ B := by
  unfold sqMax
  refine Finset.sup_le fun r hr ↦ Finset.sup_le fun c hc ↦ ?_
  rw [Finset.mem_Icc] at hr hc
  exact h r hr.2 c hc.2

/-! ## Word-RAM Register Convention & Subroutines for 2D Square Sparse Tables -/

/-- Register `0`: constant `0`. -/
public abbrev spZero : Fin 30 := ⟨0, by decide⟩
/-- Register `1`: constant `1`. -/
public abbrev spOne : Fin 30 := ⟨1, by decide⟩
/-- Register `2`: constant `2`. -/
public abbrev spTwo : Fin 30 := ⟨2, by decide⟩
/-- Register `3`: base address of the `(K + 1) × m × n` sparse table `S`. -/
public abbrev spBase : Fin 30 := ⟨3, by decide⟩
/-- Register `4`: row count `m`. -/
public abbrev spM : Fin 30 := ⟨4, by decide⟩
/-- Register `5`: column count `n`. -/
public abbrev spN : Fin 30 := ⟨5, by decide⟩
/-- Register `6`: `mn = m * n` (layer stride). -/
public abbrev spMN : Fin 30 := ⟨6, by decide⟩
/-- Register `7`: maximum level `K = Nat.log 2 n`. -/
public abbrev spK : Fin 30 := ⟨7, by decide⟩
/-- Register `8`: base address of `logTab[0..n]` (length `n + 1`). -/
public abbrev spLogBase : Fin 30 := ⟨8, by decide⟩
/-- Register `9`: base address of `pow2Tab[0..K]` (length `K + 1`). -/
public abbrev spPowBase : Fin 30 := ⟨9, by decide⟩
/-- Register `10`: input row index `i` (caller-preserved). -/
public abbrev spI : Fin 30 := ⟨10, by decide⟩
/-- Register `11`: input column index `j` (caller-preserved). -/
public abbrev spJ : Fin 30 := ⟨11, by decide⟩
/-- Register `12`: input lower offset `l = c.lower + 1` or update value `val` (caller-preserved). -/
public abbrev spArg1 : Fin 30 := ⟨12, by decide⟩
/-- Register `13`: input upper offset `u = c.upper + 1` (caller-preserved). -/
public abbrev spArg2 : Fin 30 := ⟨13, by decide⟩
/-- Register `14`: subroutine output `res`. -/
public abbrev spRes : Fin 30 := ⟨14, by decide⟩
/-- Scratch registers `15..22` (clobbered by sparse-table subroutines; regs `23..29` preserved). -/
public abbrev spT0 : Fin 30 := ⟨15, by decide⟩
/-- Scratch register `16`. -/
public abbrev spT1 : Fin 30 := ⟨16, by decide⟩
/-- Scratch register `17`. -/
public abbrev spT2 : Fin 30 := ⟨17, by decide⟩
/-- Scratch register `18`. -/
public abbrev spT3 : Fin 30 := ⟨18, by decide⟩
/-- Scratch register `19`. -/
public abbrev spT4 : Fin 30 := ⟨19, by decide⟩
/-- Scratch register `20`. -/
public abbrev spT5 : Fin 30 := ⟨20, by decide⟩
/-- Scratch register `21`. -/
public abbrev spT6 : Fin 30 := ⟨21, by decide⟩
/-- Scratch register `22`. -/
public abbrev spT7 : Fin 30 := ⟨22, by decide⟩

/-- Constant registers `spZero = 0`, `spOne = 1`, `spTwo = 2`. -/
public structure SpConstEnv (x : Data 30) : Prop where
  /-- Register `spZero` holds `0`. -/
  hzero : x.regs spZero = 0
  /-- Register `spOne` holds `1`. -/
  hone : x.regs spOne = 1
  /-- Register `spTwo` holds `2`. -/
  htwo : x.regs spTwo = 2

/-- Table footprint size `(Nat.log 2 n + 1) * (m * n)` of one 2D square sparse table. -/
@[expose] public def sqSparseSize (m n : ℕ) : ℕ := (Nat.log 2 n + 1) * (m * n)

/-- Formula for `sqSparseSize m n`. -/
public theorem sqSparseSize_eq (m n : ℕ) : sqSparseSize m n = (Nat.log 2 n + 1) * (m * n) := rfl

/-- Predicate stating that `logTab[0..n]` stores `Nat.log 2 d` for `1 ≤ d ≤ n` and
`pow2Tab[0..K]` stores `2^t` for `0 ≤ t ≤ Nat.log 2 n`. -/
public structure SqLogTables (logBase powBase n : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- `logTab[d] = Nat.log 2 d` for `1 ≤ d ≤ n`. -/
  hlog : ∀ d, 1 ≤ d → d ≤ n → mem (logBase + d) = Nat.log 2 d
  /-- `pow2Tab[t] = 2^t` for `0 ≤ t ≤ Nat.log 2 n`. -/
  hpow : ∀ t ≤ Nat.log 2 n, mem (powBase + t) = 2 ^ t

/-- Disjoint block modification preserves `SqLogTables`. -/
public theorem SqLogTables.of_modifies {logBase powBase n b len : ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : SqLogTables logBase powBase n m₁)
    (hd1 : logBase + (n + 1) ≤ b ∨ b + len ≤ logBase)
    (hd2 : powBase + (Nat.log 2 n + 1) ≤ b ∨ b + len ≤ powBase)
    (hmod : Modifies (Block.mk b len).footprint m₁ m₂) :
    SqLogTables logBase powBase n m₂ :=
  ⟨fun d hd1' hd2' ↦ by
    rw [hmod (logBase + d) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
    exact h.hlog d hd1' hd2',
   fun t ht ↦ by
    rw [hmod (powBase + t) (by simp only [Block.mem_footprint, Block.Owns]; omega)]
    exact h.hpow t ht⟩

/-- Invariant of a partially filled 2D square sparse table `S` at row-major cursor `(i, j)`:
every cell `(r, c)` strictly preceding `(i, j)` holds `sqMax M t r c` for all `t ≤ K`. -/
public def SqSparsePrefix (base m n : ℕ) (M : ℕ → ℕ → ℕ) (i j : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ t ≤ Nat.log 2 n, ∀ r < m, ∀ c < n, (r < i ∨ (r = i ∧ c < j)) →
    mem (base + t * (m * n) + r * n + c) = sqMax M t r c

/-- `SqSparsePrefix` holds vacuously at `(0, 0)`. -/
public theorem sqSparsePrefix_zero (base m n : ℕ) (M : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) :
    SqSparsePrefix base m n M 0 0 mem := by
  intro _ _ _ _ _ h; omega

/-- `SqSparsePrefix` is preserved under disjoint block modifications. -/
public theorem SqSparsePrefix.of_modifies {base m n i j b len : ℕ} {M : ℕ → ℕ → ℕ}
    {m₁ m₂ : ℕ → ℕ} (h : SqSparsePrefix base m n M i j m₁)
    (hdisj : base + sqSparseSize m n ≤ b ∨ b + len ≤ base)
    (hmod : Modifies (Block.mk b len).footprint m₁ m₂) :
    SqSparsePrefix base m n M i j m₂ := by
  intro t ht r hr c hc hpre
  have hlt : t * (m * n) + r * n + c < sqSparseSize m n :=
    tensor3Idx_lt (Nat.lt_succ_of_le ht) hr hc
  rw [hmod (base + t * (m * n) + r * n + c)
    (by simp only [Block.mem_footprint, Block.Owns]; omega)]
  exact h t ht r hr c hc hpre

/-- Advancing `SqSparsePrefix` from end of row `i` (`j = n`) to start of row `i + 1` (`j = 0`). -/
public theorem SqSparsePrefix.nextRow {base m n i : ℕ} {M : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (h : SqSparsePrefix base m n M i n mem) :
    SqSparsePrefix base m n M (i + 1) 0 mem := by
  intro t ht r hr c hc hpre
  exact h t ht r hr c hc (by omega)

/-! ### Subroutine 1: `sqSparseLogCode` (`O(n)` precomputation of `logTab`, `pow2Tab`, `spK`) -/

/-- `O(n)` Word-RAM subroutine computing `spK = Nat.log 2 n`, `logTab[1..n]`, and
`pow2Tab[0..Nat.log 2 n]` (assuming `1 ≤ n`). -/
public def sqSparseLogCode : Code .standard 30 :=
  .seq (ram[
      spK ← spN + spOne;
      spT0 ← #0;
      spT1 ← #1;
      spT2 ← #2;
      spT3 ← #1;
      *spPowBase ← spOne ])
    (.seq (.loop (.lt spT3 spK)
        (.seq (.branch (.lt spT3 spT2)
            (ram[ spT4 ← spZero ])
            (ram[
              spT0 ← spT0 + spOne;
              spT1 ← spT2;
              spT2 ← spT2 + spT2;
              spT4 ← spPowBase + spT0;
              *spT4 ← spT1 ]))
          (ram[
            spT4 ← spLogBase + spT3;
            *spT4 ← spT0;
            spT3 ← spT3 + spOne ])))
      (ram[ spK ← spT0 ]))

/-- Exact `O(n)` execution certificate for `sqSparseLogCode`. -/
public theorem exec_sqSparseLog {logBase powBase n w : ℕ} {x : Data 30}
    (hn : 1 ≤ n) (hC : SpConstEnv x)
    (hN : x.regs spN = n) (hLB : x.regs spLogBase = logBase) (hPB : x.regs spPowBase = powBase)
    (hdisj : logBase + (n + 1) ≤ powBase ∨ powBase + (Nat.log 2 n + 1) ≤ logBase)
    (hFit : Fits w (max (logBase + n + 4) (powBase + 2 * n + 4))) :
    ∃ y, ExecWithin w sqSparseLogCode x y (15 * n + 9) ∧
      y.regs spK = Nat.log 2 n ∧
      SqLogTables logBase powBase n y.mem ∧
      Modifies ((Block.mk logBase (n + 1)).footprint ∪
        (Block.mk powBase (Nat.log 2 n + 1)).footprint) x.mem y.mem ∧
      SpConstEnv y ∧
      (∀ r : Fin 30, r ≠ spK → r.1 < 15 → y.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → y.regs r = x.regs r) := by
  have hInit : ∃ s0, ExecWithin (B := .standard) w (ram[
      spK ← spN + spOne; spT0 ← #0; spT1 ← #1; spT2 ← #2; spT3 ← #1; *spPowBase ← spOne ])
      x s0 6 ∧
      s0.mem = Function.update x.mem powBase 1 ∧ SpConstEnv s0 ∧
      s0.regs spK = n + 1 ∧ s0.regs spT0 = 0 ∧ s0.regs spT1 = 1 ∧
      s0.regs spT2 = 2 ∧ s0.regs spT3 = 1 ∧
      (∀ r : Fin 30, r ≠ spK → r.1 < 15 → s0.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → s0.regs r = x.regs r) := by
    have hFitN1 : Fits w (n + 1) := hFit.of_le (by omega)
    have hst : ExecWithin (B := .standard) w (ram[
        spK ← spN + spOne; spT0 ← #0; spT1 ← #1; spT2 ← #2; spT3 ← #1; *spPowBase ← spOne ]) x
        ((((((x.set spK (n + 1)).set spT0 0).set spT1 1).set spT2 2).set spT3 1).write powBase 1)
        6 := by
      wram_exec [hN, hC.hone, hPB]
    refine ⟨_, hst, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl, rfl, rfl, rfl, rfl,
      fun r hrK hr ↦ ?_, fun r hr ↦ ?_⟩
    · have h0 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
      have h1 : r ≠ spT1 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
      have h2 : r ≠ spT2 := Fin.ne_of_val_ne (by change r.1 ≠ 17; omega)
      have h3 : r ≠ spT3 := Fin.ne_of_val_ne (by change r.1 ≠ 18; omega)
      simp [Data.set, Data.write, hrK, h0, h1, h2, h3]
    · have hK' : r ≠ spK := Fin.ne_of_val_ne (by change r.1 ≠ 7; omega)
      have h0 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
      have h1 : r ≠ spT1 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
      have h2 : r ≠ spT2 := Fin.ne_of_val_ne (by change r.1 ≠ 17; omega)
      have h3 : r ≠ spT3 := Fin.ne_of_val_ne (by change r.1 ≠ 18; omega)
      simp [Data.set, Data.write, hK', h0, h1, h2, h3]
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0K, hs0T0, hs0T1, hs0T2, hs0T3, hs0Lo, hs0Hi⟩ := hInit
  let S_mod := (Block.mk logBase (n + 1)).footprint ∪
    (Block.mk powBase (Nat.log 2 n + 1)).footprint
  let Inv (s : Data 30) : Prop :=
    let d := s.regs spT3
    1 ≤ d ∧ d ≤ n + 1 ∧ s.regs spK = n + 1 ∧
    s.regs spT0 = (if d = 1 then 0 else Nat.log 2 (d - 1)) ∧
    s.regs spT1 = 2 ^ s.regs spT0 ∧
    s.regs spT2 = 2 * s.regs spT1 ∧
    (∀ k, 1 ≤ k → k < d → s.mem (logBase + k) = Nat.log 2 k) ∧
    (∀ t ≤ s.regs spT0, s.mem (powBase + t) = 2 ^ t) ∧
    Modifies S_mod x.mem s.mem ∧ SpConstEnv s ∧
    (∀ r : Fin 30, r ≠ spK → r.1 < 15 → s.regs r = x.regs r) ∧
    (∀ r : Fin 30, 23 ≤ r.1 → s.regs r = x.regs r)
  let Φ (s : Data 30) : ℕ := (n + 1 - s.regs spT3) * 15
  have hInv0 : Inv s0 := by
    refine ⟨by omega, by omega, hs0K, by rw [hs0T0, hs0T3]; simp, by rw [hs0T0, hs0T1]; simp,
      by rw [hs0T1, hs0T2], fun k hk1 hk2 ↦ by rw [hs0T3] at hk2; omega,
      fun t ht ↦ by
        rw [hs0T0] at ht
        have ht0 : t = 0 := by omega
        subst ht0; rw [hs0mem]; simp,
      fun a ha ↦ by
        rw [hs0mem]
        exact Function.update_of_ne (fun h ↦ ha (Finset.mem_union_right _
          (by rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))) _ _,
      hs0C, hs0Lo, hs0Hi⟩
  obtain ⟨s1, hs1, hInv1, hstop⟩ := ExecWithin.loop_potential (cond := .lt spT3 spK)
    (body := .seq (.branch (.lt spT3 spT2)
        (ram[ spT4 ← spZero ])
        (ram[
          spT0 ← spT0 + spOne; spT1 ← spT2; spT2 ← spT2 + spT2;
          spT4 ← spPowBase + spT0; *spT4 ← spT1 ]))
      (ram[ spT4 ← spLogBase + spT3; *spT4 ← spT0; spT3 ← spT3 + spOne ]))
    Inv Φ
    (fun s hs hc ↦ by
      rcases hs with ⟨hd1, hdle, hsK, hT0, hT1, hT2, hlog, hpow, hMod, hsC, hsLo, hsHi⟩
      set d := s.regs spT3 with hd_eq
      set k := s.regs spT0 with hk_eq
      have hdn : d ≤ n := by rw [Cond.holds_lt, hsK] at hc; omega
      have h2k_le : 2 ^ k ≤ d := by
        by_cases h1 : d = 1
        · rw [h1] at hT0 ⊢; simp only [↓reduceIte] at hT0; rw [hT0]; decide
        · simp only [h1, ↓reduceIte] at hT0
          have := Nat.pow_log_le_self 2 (show d - 1 ≠ 0 by omega)
          rw [hT0]; omega
      have hd_le_2k1 : d ≤ 2 * 2 ^ k := by
        by_cases h1 : d = 1
        · rw [h1] at hT0 ⊢; simp only [↓reduceIte] at hT0; rw [hT0]; decide
        · simp only [h1, ↓reduceIte] at hT0
          have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d - 1)
          rw [Nat.pow_succ, Nat.mul_comm, ← hT0] at this; omega
      have hlogd : Nat.log 2 d = if d < 2 * 2 ^ k then k else k + 1 := by
        split_ifs with hlt
        · exact (Nat.log_eq_iff (by omega)).mpr ⟨h2k_le, by rwa [Nat.pow_succ, Nat.mul_comm]⟩
        · have heq : d = 2 * 2 ^ k := by omega
          rw [heq]
          have hpow1 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow1, Nat.log_pow (by decide)]
      have hbr : ∃ sa, ExecWithin w (.branch (.lt spT3 spT2)
            (ram[ spT4 ← spZero ])
            (ram[
              spT0 ← spT0 + spOne; spT1 ← spT2; spT2 ← spT2 + spT2;
              spT4 ← spPowBase + spT0; *spT4 ← spT1 ])) s sa 7 ∧
          sa.regs spK = n + 1 ∧
          sa.regs spT0 = Nat.log 2 d ∧
          sa.regs spT1 = 2 ^ Nat.log 2 d ∧
          sa.regs spT2 = 2 * 2 ^ Nat.log 2 d ∧
          sa.regs spT3 = d ∧
          (∀ j, 1 ≤ j → j < d → sa.mem (logBase + j) = Nat.log 2 j) ∧
          (∀ t ≤ Nat.log 2 d, sa.mem (powBase + t) = 2 ^ t) ∧
          Modifies S_mod x.mem sa.mem ∧ SpConstEnv sa ∧
          (∀ r : Fin 30, r ≠ spK → r.1 < 15 → sa.regs r = x.regs r) ∧
          (∀ r : Fin 30, 23 ≤ r.1 → sa.regs r = x.regs r) := by
        by_cases hlt : d < 2 * 2 ^ k
        · have hclt : (Cond.lt spT3 spT2).Holds s := by
            rw [Cond.holds_lt, ← hd_eq, hT2, hT1]; exact hlt
          have hlog_eq : Nat.log 2 d = k := by rw [hlogd, ite_eq_left hlt]
          have hnoop : ExecWithin (B := .standard) w (ram[ spT4 ← spZero ]) s
              (s.set spT4 0) 1 := by wram_exec [hsC.hzero]
          refine ⟨s.set spT4 0, (ExecWithin.branch_pos hclt hnoop).mono (by omega), hsK,
            by rw [hlog_eq]; exact hk_eq.symm, by rw [hlog_eq]; exact hT1,
            by rw [hlog_eq]; exact hT2.trans (by rw [hT1]), hd_eq.symm,
            hlog, by rw [hlog_eq]; exact hpow, hMod, ⟨hsC.hzero, hsC.hone, hsC.htwo⟩,
            fun r hrK hr ↦ by
              have hne : r ≠ spT4 := Fin.ne_of_val_ne (by change r.1 ≠ 19; omega)
              simp only [Data.set, Function.update_of_ne hne]; exact hsLo r hrK hr,
            fun r hr ↦ by
              have hne : r ≠ spT4 := Fin.ne_of_val_ne (by change r.1 ≠ 19; omega)
              simp only [Data.set, Function.update_of_ne hne]; exact hsHi r hr⟩
        · have hclt : ¬(Cond.lt spT3 spT2).Holds s := by
            rw [Cond.holds_lt, ← hd_eq, hT2, hT1]; exact hlt
          have hlog_eq : Nat.log 2 d = k + 1 := by rw [hlogd, ite_eq_right hlt]
          have hlog_le_n : k + 1 ≤ Nat.log 2 n := by
            rw [← hlog_eq]; exact Nat.log_mono_right hdn
          have hd_eq2 : d = 2 * 2 ^ k := by omega
          have h2k1_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          have hFitK1 : Fits w (k + 1) := hFit.of_le (by
            have : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
            omega)
          have hFit4k : Fits w (2 * 2 ^ k + 2 * 2 ^ k) := hFit.of_le (by omega)
          have hFitPB : Fits w (powBase + (k + 1)) := hFit.of_le (by
            have : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
            omega)
          have hstep : ExecWithin w (ram[
              spT0 ← spT0 + spOne; spT1 ← spT2; spT2 ← spT2 + spT2;
              spT4 ← spPowBase + spT0; *spT4 ← spT1 ]) s
              (((((s.set spT0 (k + 1)).set spT1 (2 * 2 ^ k)).set
                spT2 (2 * 2 ^ k + 2 * 2 ^ k)).set
                spT4 (powBase + (k + 1))).write (powBase + (k + 1)) (2 * 2 ^ k)) 5 := by
            wram_exec [hk_eq.symm, hsC.hone, show s.regs spT2 = 2 * 2 ^ k from hT2.trans
              (by rw [hT1]), show s.regs spPowBase = powBase from
                (hsLo spPowBase (by decide) (by decide)).trans hPB]
          refine ⟨_, (ExecWithin.branch_neg hclt hstep).mono (by omega), hsK,
            by rw [hlog_eq]; rfl, by rw [hlog_eq, h2k1_eq]; rfl,
            by change 2 * 2 ^ k + 2 * 2 ^ k = _; rw [hlog_eq, h2k1_eq]; omega,
            hd_eq.symm,
            fun j hj1 hj2 ↦ by
              change Function.update s.mem (powBase + (k + 1)) (2 * 2 ^ k) (logBase + j) = _
              rw [Function.update_of_ne (by omega)]
              exact hlog j hj1 hj2,
            fun t ht ↦ by
              change Function.update s.mem (powBase + (k + 1)) (2 * 2 ^ k) (powBase + t) = _
              rw [hlog_eq] at ht
              by_cases htk : t = k + 1
              · subst htk; rw [Function.update_self, h2k1_eq]
              · rw [Function.update_of_ne (by omega)]
                exact hpow t (by omega),
            fun a ha ↦ by
              change Function.update s.mem (powBase + (k + 1)) (2 * 2 ^ k) a = x.mem a
              rw [Function.update_of_ne (fun h ↦ ha (Finset.mem_union_right _
                (by rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega)))]
              exact hMod a ha,
            ⟨hsC.hzero, hsC.hone, hsC.htwo⟩,
            fun r hrK hr ↦ by
              have hne : r ≠ spT0 ∧ r ≠ spT1 ∧ r ≠ spT2 ∧ r ≠ spT4 := by
                refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
              change (((((s.set spT0 _).set spT1 _).set spT2 _).set spT4 _).write _ _).regs r = _
              simp only [Data.set, Data.write, Function.update_of_ne hne.2.2.2,
                Function.update_of_ne hne.2.2.1, Function.update_of_ne hne.2.1,
                Function.update_of_ne hne.1]
              exact hsLo r hrK hr,
            fun r hr ↦ by
              have hne : r ≠ spT0 ∧ r ≠ spT1 ∧ r ≠ spT2 ∧ r ≠ spT4 := by
                refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
              change (((((s.set spT0 _).set spT1 _).set spT2 _).set spT4 _).write _ _).regs r = _
              simp only [Data.set, Data.write, Function.update_of_ne hne.2.2.2,
                Function.update_of_ne hne.2.2.1, Function.update_of_ne hne.2.1,
                Function.update_of_ne hne.1]
              exact hsHi r hr⟩
      obtain ⟨sa, hsa, hsaK, hsaT0, hsaT1, hsaT2, hsaT3, hsalog, hsapow, hsaMod, hsaC, hsaLo,
        hsaHi⟩ := hbr
      have hFitLB : Fits w (logBase + d) := hFit.of_le (by omega)
      have hFitD1 : Fits w (d + 1) := hFit.of_le (by omega)
      have hwr : ExecWithin w (ram[
          spT4 ← spLogBase + spT3; *spT4 ← spT0; spT3 ← spT3 + spOne ]) sa
          (((sa.set spT4 (logBase + d)).write (logBase + d) (Nat.log 2 d)).set spT3 (d + 1)) 3 := by
        wram_exec [show sa.regs spLogBase = logBase from
          (hsaLo spLogBase (by decide) (by decide)).trans hLB, hsaT3, hsaT0, hsaC.hone]
      let sb := ((sa.set spT4 (logBase + d)).write (logBase + d) (Nat.log 2 d)).set spT3 (d + 1)
      have hsbT3 : sb.regs spT3 = d + 1 := rfl
      have hsbK : sb.regs spK = n + 1 := hsaK
      have hsbT0 : sb.regs spT0 = Nat.log 2 d := hsaT0
      have hsbT1 : sb.regs spT1 = 2 ^ Nat.log 2 d := hsaT1
      have hsbT2 : sb.regs spT2 = 2 * 2 ^ Nat.log 2 d := hsaT2
      have hsbmem : sb.mem = Function.update sa.mem (logBase + d) (Nat.log 2 d) := rfl
      refine ⟨sb, 10, (hsa.seq hwr).mono (by omega), ?_, ?_⟩
      · refine ⟨by rw [hsbT3]; omega, by rw [hsbT3]; omega, hsbK,
          by rw [hsbT3, hsbT0]; simp; omega,
          by rw [hsbT1, hsbT0], by rw [hsbT2, hsbT1],
          fun j hj1 hj2 ↦ by
            rw [hsbT3] at hj2; rw [hsbmem]
            by_cases hjd : j = d
            · subst hjd; rw [Function.update_self]
            · rw [Function.update_of_ne (by omega)]; exact hsalog j hj1 (by omega),
          fun t ht ↦ by
            rw [hsbT0] at ht; rw [hsbmem]
            have htn : t ≤ Nat.log 2 n := ht.trans (Nat.log_mono_right hdn)
            rw [Function.update_of_ne (by omega)]; exact hsapow t ht,
          fun a ha ↦ by
            rw [hsbmem, Function.update_of_ne (fun h ↦ ha (Finset.mem_union_left _
              (by rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega)))]
            exact hsaMod a ha,
          ⟨hsaC.hzero, hsaC.hone, hsaC.htwo⟩,
          fun r hrK hr ↦ by
            have h34 : r ≠ spT3 ∧ r ≠ spT4 :=
              ⟨fun h ↦ by subst h; simp at hr, fun h ↦ by subst h; simp at hr⟩
            change (((sa.set spT4 _).write _ _).set spT3 _).regs r = _
            simp only [Data.set, Data.write, Function.update_of_ne h34.1,
              Function.update_of_ne h34.2]
            exact hsaLo r hrK hr,
          fun r hr ↦ by
            have h34 : r ≠ spT3 ∧ r ≠ spT4 :=
              ⟨fun h ↦ by subst h; simp at hr, fun h ↦ by subst h; simp at hr⟩
            change (((sa.set spT4 _).write _ _).set spT3 _).regs r = _
            simp only [Data.set, Data.write, Function.update_of_ne h34.1,
              Function.update_of_ne h34.2]
            exact hsaHi r hr⟩
      · dsimp only [Φ]; rw [hsbT3, ← hd_eq]
        have : n + 1 - d = (n + 1 - (d + 1)) + 1 := by omega
        omega)
    hInv0
  rcases hInv1 with ⟨_, hdle1, hs1K, hT0_1, _, _, hlog1, hpow1, hMod1, hs1C, hs1Lo, hs1Hi⟩
  have hd_gt : n + 1 ≤ s1.regs spT3 := by
    rw [Cond.holds_lt, hs1K] at hstop; omega
  have hd_eq : s1.regs spT3 = n + 1 := by omega
  have hT0_eq : s1.regs spT0 = Nat.log 2 n := by
    rw [hT0_1, hd_eq]; simp [show n ≠ 0 by omega]
  have hsetK : ExecWithin (B := .standard) w (ram[ spK ← spT0 ]) s1
      (s1.set spK (Nat.log 2 n)) 1 := by wram_exec [hT0_eq]
  refine ⟨s1.set spK (Nat.log 2 n),
    (hs0.seq (hs1.seq hsetK)).mono (by dsimp only [Φ]; rw [hs0T3]; omega),
    rfl, ⟨fun d hd1 hd2 ↦ hlog1 d hd1 (by omega), fun t ht ↦ hpow1 t (by omega)⟩,
    hMod1, ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩,
    fun r hrK hr ↦ by
      simp only [Data.set, Function.update_of_ne hrK]; exact hs1Lo r hrK hr,
    fun r hr ↦ by
      have hrK : r ≠ spK := fun h ↦ by subst h; simp at hr
      simp only [Data.set, Function.update_of_ne hrK]; exact hs1Hi r hr⟩

/-! ### Subroutine 2: `sqSparseUpdateCode` (`O(log n + 1)` update at `(i, j)`) -/

/-- `O(log n + 1)` Word-RAM subroutine storing `M[i, j] = spArg1` into `S[0, i, j]` and updating
`S[t, i, j]` for `t = 1 .. spK` via the branch-free 4-way maximum recurrence. -/
public def sqSparseUpdateCode : Code .standard 30 :=
  .seq (ram[
      spT0 ← spI * spN;
      spT0 ← spT0 + spJ;
      spT1 ← spBase + spT0;
      *spT1 ← spArg1;
      spT2 ← #0;
      spT3 ← #1;
      spT4 ← spBase ])
    (.loop (.lt spT2 spK)
      (.seq (ram[
          spT5 ← spT4 + spT0;
          spT5 ← *spT5;
          spT6 ← spI - spT3;
          spT6 ← spT6 * spN;
          spT6 ← spT6 + spJ;
          spT6 ← spT4 + spT6;
          spT6 ← *spT6 ])
        (.seq (.branch (.lt spT5 spT6) (ram[ spT5 ← spT6 ]) (ram[ spT7 ← spZero ]))
          (.seq (ram[
              spT6 ← spJ - spT3;
              spT7 ← spI * spN;
              spT7 ← spT7 + spT6;
              spT7 ← spT4 + spT7;
              spT7 ← *spT7 ])
            (.seq (.branch (.lt spT5 spT7) (ram[ spT5 ← spT7 ]) (ram[ spT7 ← spZero ]))
              (.seq (ram[
                  spT7 ← spI - spT3;
                  spT7 ← spT7 * spN;
                  spT7 ← spT7 + spT6;
                  spT7 ← spT4 + spT7;
                  spT7 ← *spT7 ])
                (.seq (.branch (.lt spT5 spT7) (ram[ spT5 ← spT7 ]) (ram[ spT7 ← spZero ]))
                  (ram[
                    spT4 ← spT4 + spMN;
                    spT6 ← spT4 + spT0;
                    *spT6 ← spT5;
                    spT3 ← spT3 + spT3;
                    spT2 ← spT2 + spOne ]))))))))

/-- Helper: 4-way max step inside `sqSparseUpdateCode` with opaque output state. -/
private theorem exec_sqUpdateMaxBranch {a b w : ℕ} {regA regB : Fin 30} {x : Data 30}
    (hZero : x.regs spZero = 0) (hA : x.regs regA = a) (hB : x.regs regB = b)
    (hneA : regA ≠ spT7) (_hneZero : regA ≠ spZero) :
    ∃ y, ExecWithin (B := .standard) w
        (.branch (.lt regA regB) (ram[ regA ← regB ]) (ram[ spT7 ← spZero ])) x y 3 ∧
      y.mem = x.mem ∧ y.regs regA = max a b ∧
      (∀ r : Fin 30, r ≠ regA → r ≠ spT7 → y.regs r = x.regs r) := by
  by_cases hlt : a < b
  · have hc : (Cond.lt regA regB).Holds x := by rw [Cond.holds_lt, hA, hB]; exact hlt
    have h1 : ExecWithin (B := .standard) w (ram[ regA ← regB ]) x (x.set regA b) 1 := by
      wram_exec [hB]
    refine ⟨x.set regA b, (ExecWithin.branch_pos hc h1).mono (by omega), rfl,
      by simp only [Data.set, Function.update_self]; omega,
      fun r h1 _ ↦ by simp [Data.set, h1]⟩
  · have hc : ¬(Cond.lt regA regB).Holds x := by rw [Cond.holds_lt, hA, hB]; exact hlt
    have h1 : ExecWithin (B := .standard) w (ram[ spT7 ← spZero ]) x (x.set spT7 0) 1 := by
      wram_exec [hZero]
    refine ⟨x.set spT7 0, (ExecWithin.branch_neg hc h1).mono (by omega), rfl,
      by simp only [Data.set, Function.update_of_ne hneA, hA]; omega,
      fun r _ h2 ↦ by simp [Data.set, h2]⟩

/-- Helper: read first two corners `S[t, i, j]` and `S[t, i - 2^t, j]` with opaque output. -/
private theorem exec_sqUpdRead12 {base m n i j t v1 v2 w : ℕ} {x : Data 30}
    (hi : i < m) (hj : j < n) (ht : t < Nat.log 2 n)
    (hI : x.regs spI = i) (hJ : x.regs spJ = j) (hN : x.regs spN = n)
    (hT0 : x.regs spT0 = i * n + j) (hT3 : x.regs spT3 = 2 ^ t)
    (hT4 : x.regs spT4 = base + t * (m * n))
    (hm1 : x.mem (base + t * (m * n) + (i * n + j)) = v1)
    (hm2 : x.mem (base + t * (m * n) + ((i - 2 ^ t) * n + j)) = v2)
    (hFit : Fits w (base + sqSparseSize m n + 2 * n + 8)) :
    ∃ s, ExecWithin w (ram[
        spT5 ← spT4 + spT0; spT5 ← *spT5;
        spT6 ← spI - spT3; spT6 ← spT6 * spN; spT6 ← spT6 + spJ;
        spT6 ← spT4 + spT6; spT6 ← *spT6 ]) x s 7 ∧
      s.mem = x.mem ∧ s.regs spT5 = v1 ∧ s.regs spT6 = v2 ∧
      (∀ r : Fin 30, r ≠ spT5 → r ≠ spT6 → s.regs r = x.regs r) := by
  have hm_le : m ≤ sqSparseSize m n := by
    have h1 : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
    have h2 : m * n ≤ (Nat.log 2 n + 1) * (m * n) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    unfold sqSparseSize; omega
  have hlt1 : t * (m * n) + (i * n + j) < sqSparseSize m n := by
    simpa [sqSparseSize,
      Nat.add_assoc] using tensor3Idx_lt (Nat.lt_succ_of_le (Nat.le_of_lt ht)) hi hj
  have hlt2 : t * (m * n) + ((i - 2 ^ t) * n + j) < sqSparseSize m n := by
    simpa [sqSparseSize, Nat.add_assoc] using
      tensor3Idx_lt (Nat.lt_succ_of_le (Nat.le_of_lt ht)) (show i - 2 ^ t < m by omega) hj
  have hstep : ExecWithin w (ram[
      spT5 ← spT4 + spT0; spT5 ← *spT5;
      spT6 ← spI - spT3; spT6 ← spT6 * spN; spT6 ← spT6 + spJ;
      spT6 ← spT4 + spT6; spT6 ← *spT6 ]) x
      (((((((x.set spT5 (base + t * (m * n) + (i * n + j))).set spT5 v1).set
        spT6 (i - 2 ^ t)).set spT6 ((i - 2 ^ t) * n)).set spT6 ((i - 2 ^ t) * n + j)).set
        spT6 (base + t * (m * n) + ((i - 2 ^ t) * n + j))).set spT6 v2) 7 := by
    wram_exec [hT4, hT0, hm1, hI, hT3, hN, hJ, hm2]
  refine ⟨_, hstep, rfl, rfl, rfl, fun r h5 h6 ↦ by simp [Data.set, h5, h6]⟩

/-- Helper: read third corner `S[t, i, j - 2^t]` with opaque output. -/
private theorem exec_sqUpdRead3 {base m n i j t v3 w : ℕ} {x : Data 30}
    (hi : i < m) (hj : j < n) (ht : t < Nat.log 2 n)
    (hI : x.regs spI = i) (hJ : x.regs spJ = j) (hN : x.regs spN = n)
    (hT3 : x.regs spT3 = 2 ^ t) (hT4 : x.regs spT4 = base + t * (m * n))
    (hm3 : x.mem (base + t * (m * n) + (i * n + (j - 2 ^ t))) = v3)
    (hFit : Fits w (base + sqSparseSize m n + 2 * n + 8)) :
    ∃ s, ExecWithin w (ram[
        spT6 ← spJ - spT3; spT7 ← spI * spN; spT7 ← spT7 + spT6;
        spT7 ← spT4 + spT7; spT7 ← *spT7 ]) x s 5 ∧
      s.mem = x.mem ∧ s.regs spT6 = j - 2 ^ t ∧ s.regs spT7 = v3 ∧
      (∀ r : Fin 30, r ≠ spT6 → r ≠ spT7 → s.regs r = x.regs r) := by
  have hlt3 : t * (m * n) + (i * n + (j - 2 ^ t)) < sqSparseSize m n := by
    simpa [sqSparseSize, Nat.add_assoc] using
      tensor3Idx_lt (Nat.lt_succ_of_le (Nat.le_of_lt ht)) hi (show j - 2 ^ t < n by omega)
  have hstep : ExecWithin w (ram[
      spT6 ← spJ - spT3; spT7 ← spI * spN; spT7 ← spT7 + spT6;
      spT7 ← spT4 + spT7; spT7 ← *spT7 ]) x
      (((((x.set spT6 (j - 2 ^ t)).set spT7 (i * n)).set spT7 (i * n + (j - 2 ^ t))).set
        spT7 (base + t * (m * n) + (i * n + (j - 2 ^ t)))).set spT7 v3) 5 := by
    wram_exec [hJ, hT3, hI, hN, hT4, hm3]
  refine ⟨_, hstep, rfl, rfl, rfl, fun r h6 h7 ↦ by simp [Data.set, h6, h7]⟩

/-- Helper: read fourth corner `S[t, i - 2^t, j - 2^t]` with opaque output. -/
private theorem exec_sqUpdRead4 {base m n i j t v4 w : ℕ} {x : Data 30}
    (hi : i < m) (hj : j < n) (ht : t < Nat.log 2 n)
    (hI : x.regs spI = i) (hN : x.regs spN = n)
    (hT3 : x.regs spT3 = 2 ^ t) (hT4 : x.regs spT4 = base + t * (m * n))
    (hT6 : x.regs spT6 = j - 2 ^ t)
    (hm4 : x.mem (base + t * (m * n) + ((i - 2 ^ t) * n + (j - 2 ^ t))) = v4)
    (hFit : Fits w (base + sqSparseSize m n + 2 * n + 8)) :
    ∃ s, ExecWithin w (ram[
        spT7 ← spI - spT3; spT7 ← spT7 * spN; spT7 ← spT7 + spT6;
        spT7 ← spT4 + spT7; spT7 ← *spT7 ]) x s 5 ∧
      s.mem = x.mem ∧ s.regs spT7 = v4 ∧
      (∀ r : Fin 30, r ≠ spT7 → s.regs r = x.regs r) := by
  have hm_le : m ≤ sqSparseSize m n := by
    have h1 : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
    have h2 : m * n ≤ (Nat.log 2 n + 1) * (m * n) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    unfold sqSparseSize; omega
  have hlt4 : t * (m * n) + ((i - 2 ^ t) * n + (j - 2 ^ t)) < sqSparseSize m n := by
    simpa [sqSparseSize, Nat.add_assoc] using
      tensor3Idx_lt (Nat.lt_succ_of_le (Nat.le_of_lt ht))
        (show i - 2 ^ t < m by omega) (show j - 2 ^ t < n by omega)
  have hstep : ExecWithin w (ram[
      spT7 ← spI - spT3; spT7 ← spT7 * spN; spT7 ← spT7 + spT6;
      spT7 ← spT4 + spT7; spT7 ← *spT7 ]) x
      (((((x.set spT7 (i - 2 ^ t)).set spT7 ((i - 2 ^ t) * n)).set
        spT7 ((i - 2 ^ t) * n + (j - 2 ^ t))).set
        spT7 (base + t * (m * n) + ((i - 2 ^ t) * n + (j - 2 ^ t)))).set spT7 v4) 5 := by
    wram_exec [hI, hT3, hN, hT6, hT4, hm4]
  refine ⟨_, hstep, rfl, rfl, fun r h7 ↦ by simp [Data.set, h7]⟩

/-- Helper: store `S[t + 1, i, j] := val` and advance `(spT4, spT3, spT2)` with opaque output. -/
private theorem exec_sqUpdStore {base m n i j t val w : ℕ} {x : Data 30}
    (hi : i < m) (hj : j < n) (ht : t < Nat.log 2 n)
    (hOne : x.regs spOne = 1) (hMN : x.regs spMN = m * n)
    (hT0 : x.regs spT0 = i * n + j) (hT2 : x.regs spT2 = t)
    (hT3 : x.regs spT3 = 2 ^ t) (hT4 : x.regs spT4 = base + t * (m * n))
    (hT5 : x.regs spT5 = val)
    (hFit : Fits w (base + sqSparseSize m n + 2 * n + 8)) :
    ∃ s, ExecWithin w (ram[
        spT4 ← spT4 + spMN; spT6 ← spT4 + spT0; *spT6 ← spT5;
        spT3 ← spT3 + spT3; spT2 ← spT2 + spOne ]) x s 5 ∧
      s.mem = Function.update x.mem (base + (t + 1) * (m * n) + i * n + j) val ∧
      s.regs spT2 = t + 1 ∧ s.regs spT3 = 2 ^ (t + 1) ∧
      s.regs spT4 = base + (t + 1) * (m * n) ∧
      (∀ r : Fin 30, r ≠ spT2 → r ≠ spT3 → r ≠ spT4 → r ≠ spT6 → s.regs r = x.regs r) := by
  have hlt1 : (t + 1) * (m * n) + (i * n + j) < sqSparseSize m n := by
    simpa [sqSparseSize, Nat.add_assoc] using
      tensor3Idx_lt (Nat.lt_succ_of_le (Nat.succ_le_of_lt ht)) hi hj
  have haddr_base : base + t * (m * n) + m * n = base + (t + 1) * (m * n) := by ring
  have h2t1 : 2 ^ t + 2 ^ t = 2 ^ (t + 1) := by rw [Nat.pow_succ]; omega
  have h2t1_le : 2 ^ (t + 1) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt ht)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have ht1_le : t + 1 ≤ n :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans h2t1_le
  have hstep : ExecWithin w (ram[
      spT4 ← spT4 + spMN; spT6 ← spT4 + spT0; *spT6 ← spT5;
      spT3 ← spT3 + spT3; spT2 ← spT2 + spOne ]) x
      (((((x.set spT4 (base + t * (m * n) + m * n)).set
        spT6 (base + t * (m * n) + m * n + (i * n + j))).write
        (base + t * (m * n) + m * n + (i * n + j)) val).set
        spT3 (2 ^ t + 2 ^ t)).set spT2 (t + 1)) 5 := by
    wram_exec [hT4, hMN, hT0, hT5, hT3, hT2, hOne]
  refine ⟨_, hstep, (by
      change Function.update x.mem _ val = _
      have ha : base + t * (m * n) + m * n + (i * n + j) =
          base + (t + 1) * (m * n) + i * n + j := by ring
      rw [ha]),
    rfl, by change 2 ^ t + 2 ^ t = _; exact h2t1,
    by change base + t * (m * n) + m * n = _; exact haddr_base,
    fun r h2 h3 h4 h6 ↦ by simp [Data.set, Data.write, h2, h3, h4, h6]⟩

/-- `O(log n + 1)` Word-RAM execution certificate for `sqSparseUpdateCode`: advances
`SqSparsePrefix base m n M i j` to `SqSparsePrefix base m n M i (j + 1)`, modifying only
`Block.mk base (sqSparseSize m n)` and preserving registers `0..14` and `23..29`. -/
public theorem exec_sqSparseUpdate {base m n i j w : ℕ} {M : ℕ → ℕ → ℕ} {x : Data 30}
    (hi : i < m) (hj : j < n) (hC : SpConstEnv x)
    (hBase : x.regs spBase = base) (hM : x.regs spM = m) (hN : x.regs spN = n)
    (hMN : x.regs spMN = m * n) (hK : x.regs spK = Nat.log 2 n)
    (hI : x.regs spI = i) (hJ : x.regs spJ = j) (hVal : x.regs spArg1 = M i j)
    (hPre : SqSparsePrefix base m n M i j x.mem)
    (hFit : Fits w (base + sqSparseSize m n + 2 * n + 8)) :
    ∃ y, ExecWithin w sqSparseUpdateCode x y (35 * Nat.log 2 n + 10) ∧
      SqSparsePrefix base m n M i (j + 1) y.mem ∧
      Modifies (Block.mk base (sqSparseSize m n)).footprint x.mem y.mem ∧
      SpConstEnv y ∧
      (∀ r : Fin 30, r.1 < 15 → y.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → y.regs r = x.regs r) := by
  have hlt_ij : i * n + j < m * n := matIdx_lt hi hj
  have hlt_0 : 0 * (m * n) + i * n + j < sqSparseSize m n :=
    tensor3Idx_lt (Nat.succ_pos _) hi hj
  have hInit : ∃ s0, ExecWithin w (ram[
      spT0 ← spI * spN; spT0 ← spT0 + spJ; spT1 ← spBase + spT0;
      *spT1 ← spArg1; spT2 ← #0; spT3 ← #1; spT4 ← spBase ]) x s0 7 ∧
      s0.mem = Function.update x.mem (base + 0 * (m * n) + i * n + j) (M i j) ∧
      SpConstEnv s0 ∧ s0.regs spT0 = i * n + j ∧ s0.regs spT2 = 0 ∧
      s0.regs spT3 = 1 ∧ s0.regs spT4 = base ∧
      (∀ r : Fin 30, r.1 < 15 → s0.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → s0.regs r = x.regs r) := by
    have hst : ExecWithin w (ram[
        spT0 ← spI * spN; spT0 ← spT0 + spJ; spT1 ← spBase + spT0;
        *spT1 ← spArg1; spT2 ← #0; spT3 ← #1; spT4 ← spBase ]) x
        (((((((x.set spT0 (i * n)).set spT0 (i * n + j)).set spT1 (base + (i * n + j))).write
          (base + (i * n + j)) (M i j)).set spT2 0).set spT3 1).set spT4 base) 7 := by
      wram_exec [hI, hN, hJ, hBase, hVal]
    refine ⟨_, hst, (by
        change Function.update x.mem _ (M i j) = _
        have ha : base + (i * n + j) = base + 0 * (m * n) + i * n + j := by omega
        rw [ha]),
      ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl, rfl, rfl, rfl, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have h0 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
      have h1 : r ≠ spT1 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
      have h2 : r ≠ spT2 := Fin.ne_of_val_ne (by change r.1 ≠ 17; omega)
      have h3 : r ≠ spT3 := Fin.ne_of_val_ne (by change r.1 ≠ 18; omega)
      have h4 : r ≠ spT4 := Fin.ne_of_val_ne (by change r.1 ≠ 19; omega)
      simp [Data.set, Data.write, h0, h1, h2, h3, h4]
    · have h0 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
      have h1 : r ≠ spT1 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
      have h2 : r ≠ spT2 := Fin.ne_of_val_ne (by change r.1 ≠ 17; omega)
      have h3 : r ≠ spT3 := Fin.ne_of_val_ne (by change r.1 ≠ 18; omega)
      have h4 : r ≠ spT4 := Fin.ne_of_val_ne (by change r.1 ≠ 19; omega)
      simp [Data.set, Data.write, h0, h1, h2, h3, h4]
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0T0, hs0T2, hs0T3, hs0T4, hs0Lo, hs0Hi⟩ := hInit
  let Inv (s : Data 30) : Prop :=
    let t := s.regs spT2
    t ≤ Nat.log 2 n ∧ s.regs spT0 = i * n + j ∧ s.regs spT3 = 2 ^ t ∧
    s.regs spT4 = base + t * (m * n) ∧
    SqSparsePrefix base m n M i j s.mem ∧
    (∀ k ≤ t, s.mem (base + k * (m * n) + i * n + j) = sqMax M k i j) ∧
    Modifies (Block.mk base (sqSparseSize m n)).footprint x.mem s.mem ∧
    SpConstEnv s ∧
    (∀ r : Fin 30, r.1 < 15 → s.regs r = x.regs r) ∧
    (∀ r : Fin 30, 23 ≤ r.1 → s.regs r = x.regs r)
  let Φ (s : Data 30) : ℕ := (Nat.log 2 n - s.regs spT2) * 35
  have hInv0 : Inv s0 := by
    refine ⟨by rw [hs0T2]; exact Nat.zero_le _, hs0T0, by rw [hs0T2, hs0T3]; simp,
      by rw [hs0T2, hs0T4]; simp,
      fun k hk r hr c hc hpre ↦ by
        rw [hs0mem, Function.update_of_ne]
        · exact hPre k hk r hr c hc hpre
        · intro heq
          have h1 : k * (m * n) + (r * n + c) = 0 * (m * n) + (i * n + j) := by omega
          have hlt_rc := matIdx_lt hr hc
          have hk0 : k = 0 := by
            by_contra hkne
            have : 1 * (m * n) ≤ k * (m * n) := Nat.mul_le_mul_right _ (by omega)
            omega
          subst hk0
          have := matIdx_inj hc hj (show 0 + r * n + c = 0 + i * n + j by omega)
          omega,
      fun k hk ↦ by
        rw [hs0T2] at hk
        have hk0 : k = 0 := by omega
        subst hk0; rw [hs0mem, Function.update_self, sqMax_zero],
      fun a ha ↦ by
        rw [hs0mem]
        exact Function.update_of_ne (fun h ↦ ha (by
          rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega)) _ _,
      hs0C, hs0Lo, hs0Hi⟩
  obtain ⟨y, hy, hInvY, hstop⟩ := ExecWithin.loop_potential (cond := .lt spT2 spK)
    (body := .seq (ram[
          spT5 ← spT4 + spT0; spT5 ← *spT5;
          spT6 ← spI - spT3; spT6 ← spT6 * spN; spT6 ← spT6 + spJ;
          spT6 ← spT4 + spT6; spT6 ← *spT6 ])
        (.seq (.branch (.lt spT5 spT6) (ram[ spT5 ← spT6 ]) (ram[ spT7 ← spZero ]))
          (.seq (ram[
              spT6 ← spJ - spT3; spT7 ← spI * spN; spT7 ← spT7 + spT6;
              spT7 ← spT4 + spT7; spT7 ← *spT7 ])
            (.seq (.branch (.lt spT5 spT7) (ram[ spT5 ← spT7 ]) (ram[ spT7 ← spZero ]))
              (.seq (ram[
                  spT7 ← spI - spT3; spT7 ← spT7 * spN; spT7 ← spT7 + spT6;
                  spT7 ← spT4 + spT7; spT7 ← *spT7 ])
                (.seq (.branch (.lt spT5 spT7) (ram[ spT5 ← spT7 ]) (ram[ spT7 ← spZero ]))
                  (ram[
                    spT4 ← spT4 + spMN; spT6 ← spT4 + spT0; *spT6 ← spT5;
                    spT3 ← spT3 + spT3; spT2 ← spT2 + spOne ])))))))
    Inv Φ
    (fun s hs hc ↦ by
      rcases hs with ⟨htle, hsT0, hsT3, hsT4, hsPre, hsCur, hsMod, hsC, hsLo, hsHi⟩
      set t := s.regs spT2 with ht_eq
      have ht : t < Nat.log 2 n := by rw [Cond.holds_lt, hsLo spK (by decide), hK] at hc; exact hc
      have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have hsI : s.regs spI = i := (hsLo spI (by decide)).trans hI
      have hsJ : s.regs spJ = j := (hsLo spJ (by decide)).trans hJ
      have hsN : s.regs spN = n := (hsLo spN (by decide)).trans hN
      have hsMN : s.regs spMN = m * n := (hsLo spMN (by decide)).trans hMN
      have hread_cell : ∀ r ≤ i, ∀ c ≤ j,
          s.mem (base + t * (m * n) + (r * n + c)) = sqMax M t r c := by
        intro r hr c hc'
        have ha : base + t * (m * n) + (r * n + c) = base + t * (m * n) + r * n + c := by omega
        rw [ha]
        by_cases hrc : r = i ∧ c = j
        · rw [hrc.1, hrc.2]; exact hsCur t le_rfl
        · exact hsPre t htle r (by omega) c (by omega) (by omega)
      obtain ⟨s1, hs1, hs1mem, hs1T5, hs1T6, hs1Reg⟩ := exec_sqUpdRead12 hi hj ht hsI hsJ hsN
        hsT0 hsT3 hsT4 (hread_cell i le_rfl j le_rfl) (hread_cell (i - 2 ^ t) (by omega) j le_rfl)
        hFit
      obtain ⟨s2, hs2, hs2mem, hs2T5, hs2Reg⟩ := exec_sqUpdateMaxBranch (regA := spT5) (regB :=
        spT6)
        ((hs1Reg spZero (by decide) (by decide)).trans hsC.hzero) hs1T5 hs1T6 (by decide)
          (by decide)
      have hs2mem' : s2.mem = s.mem := hs2mem.trans hs1mem
      have hs2Reg' : ∀ r : Fin 30, r ≠ spT5 → r ≠ spT6 → r ≠ spT7 → s2.regs r = s.regs r :=
        fun r h5 h6 h7 ↦ (hs2Reg r h5 h7).trans (hs1Reg r h5 h6)
      obtain ⟨s3, hs3, hs3mem, hs3T6, hs3T7, hs3Reg⟩ := exec_sqUpdRead3
        (v3 := sqMax M t i (j - 2 ^ t)) hi hj ht
        ((hs2Reg' spI (by decide) (by decide) (by decide)).trans hsI)
        ((hs2Reg' spJ (by decide) (by decide) (by decide)).trans hsJ)
        ((hs2Reg' spN (by decide) (by decide) (by decide)).trans hsN)
        ((hs2Reg' spT3 (by decide) (by decide) (by decide)).trans hsT3)
        ((hs2Reg' spT4 (by decide) (by decide) (by decide)).trans hsT4)
        (hs2mem'.symm ▸ hread_cell i le_rfl (j - 2 ^ t) (by omega)) hFit
      obtain ⟨s4, hs4, hs4mem, hs4T5, hs4Reg⟩ := exec_sqUpdateMaxBranch (regA := spT5) (regB :=
        spT7)
        ((hs3Reg spZero (by decide) (by decide)).trans
          ((hs2Reg' spZero (by decide) (by decide) (by decide)).trans hsC.hzero))
        ((hs3Reg spT5 (by decide) (by decide)).trans hs2T5) hs3T7 (by decide) (by decide)
      have hs4mem' : s4.mem = s.mem := hs4mem.trans (hs3mem.trans hs2mem')
      have hs4Reg' : ∀ r : Fin 30, r ≠ spT5 → r ≠ spT6 → r ≠ spT7 → s4.regs r = s.regs r :=
        fun r h5 h6 h7 ↦ (hs4Reg r h5 h7).trans ((hs3Reg r h6 h7).trans (hs2Reg' r h5 h6 h7))
      obtain ⟨s5, hs5, hs5mem, hs5T7, hs5Reg⟩ := exec_sqUpdRead4
        (v4 := sqMax M t (i - 2 ^ t) (j - 2 ^ t)) hi hj ht
        ((hs4Reg' spI (by decide) (by decide) (by decide)).trans hsI)
        ((hs4Reg' spN (by decide) (by decide) (by decide)).trans hsN)
        ((hs4Reg' spT3 (by decide) (by decide) (by decide)).trans hsT3)
        ((hs4Reg' spT4 (by decide) (by decide) (by decide)).trans hsT4)
        ((hs4Reg spT6 (by decide) (by decide)).trans hs3T6)
        (hs4mem'.symm ▸ hread_cell (i - 2 ^ t) (by omega) (j - 2 ^ t) (by omega)) hFit
      obtain ⟨s6, hs6, hs6mem, hs6T5, hs6Reg⟩ := exec_sqUpdateMaxBranch (regA := spT5) (regB :=
        spT7)
        ((hs5Reg spZero (by decide)).trans
          ((hs4Reg' spZero (by decide) (by decide) (by decide)).trans hsC.hzero))
        ((hs5Reg spT5 (by decide)).trans hs4T5) hs5T7 (by decide) (by decide)
      have hs6mem' : s6.mem = s.mem := hs6mem.trans (hs5mem.trans hs4mem')
      have hs6Reg' : ∀ r : Fin 30, r ≠ spT5 → r ≠ spT6 → r ≠ spT7 → s6.regs r = s.regs r :=
        fun r h5 h6 h7 ↦ (hs6Reg r h5 h7).trans ((hs5Reg r h7).trans (hs4Reg' r h5 h6 h7))
      have hmax4 : s6.regs spT5 = sqMax M (t + 1) i j := by
        rw [hs6T5, sqMax_succ, max_assoc]
      obtain ⟨s7, hs7, hs7mem, hs7T2, hs7T3, hs7T4, hs7Reg⟩ := exec_sqUpdStore hi hj ht
        ((hs6Reg' spOne (by decide) (by decide) (by decide)).trans hsC.hone)
        ((hs6Reg' spMN (by decide) (by decide) (by decide)).trans hsMN)
        ((hs6Reg' spT0 (by decide) (by decide) (by decide)).trans hsT0)
        ((hs6Reg' spT2 (by decide) (by decide) (by decide)).trans ht_eq.symm)
        ((hs6Reg' spT3 (by decide) (by decide) (by decide)).trans hsT3)
        ((hs6Reg' spT4 (by decide) (by decide) (by decide)).trans hsT4) hmax4 hFit
      have hs7mem' : s7.mem = Function.update s.mem (base + (t + 1) * (m * n) + i * n + j)
          (sqMax M (t + 1) i j) := by rw [hs7mem, hs6mem']
      have hlt_t1 : (t + 1) * (m * n) + i * n + j < sqSparseSize m n :=
        tensor3Idx_lt (Nat.lt_succ_of_le (Nat.succ_le_of_lt ht)) hi hj
      have hs7Keep : ∀ r : Fin 30, r.1 < 15 ∨ 23 ≤ r.1 → s7.regs r = x.regs r := fun r hr ↦ by
        have h2 : r ≠ spT2 := fun h ↦ by subst h; rcases hr with h' | h' <;> simp at h'
        have h3 : r ≠ spT3 := fun h ↦ by subst h; rcases hr with h' | h' <;> simp at h'
        have h4 : r ≠ spT4 := fun h ↦ by subst h; rcases hr with h' | h' <;> simp at h'
        have h5 : r ≠ spT5 := fun h ↦ by subst h; rcases hr with h' | h' <;> simp at h'
        have h6 : r ≠ spT6 := fun h ↦ by subst h; rcases hr with h' | h' <;> simp at h'
        have h7 : r ≠ spT7 := fun h ↦ by subst h; rcases hr with h' | h' <;> simp at h'
        rw [hs7Reg r h2 h3 h4 h6, hs6Reg' r h5 h6 h7]
        rcases hr with hlo | hhi
        · exact hsLo r hlo
        · exact hsHi r hhi
      refine ⟨s7, 31, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq hs7)))))).mono
        (by omega), ?_, ?_⟩
      · refine ⟨by omega, (hs7Reg spT0 (by decide) (by decide) (by decide) (by decide)).trans
            ((hs6Reg' spT0 (by decide) (by decide) (by decide)).trans hsT0),
          by rw [hs7T2]; exact hs7T3, by rw [hs7T2]; exact hs7T4,
          fun k hk r hr c hc' hpre ↦ by
            rw [hs7mem', Function.update_of_ne]
            · exact hsPre k hk r hr c hc' hpre
            · intro heq
              have h1 : k * (m * n) + (r * n + c) = (t + 1) * (m * n) + (i * n + j) := by omega
              have hlt_rc := matIdx_lt hr hc'
              have hkt : k = t + 1 := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt' | hgt'
                · have : (k + 1) * (m * n) ≤ (t + 1) * (m * n) :=
                    Nat.mul_le_mul_right _ hlt'
                  have : (k + 1) * (m * n) = k * (m * n) + m * n := Nat.succ_mul k (m * n)
                  omega
                · have : (t + 2) * (m * n) ≤ k * (m * n) := Nat.mul_le_mul_right _ hgt'
                  have : (t + 2) * (m * n) = (t + 1) * (m * n) + m * n := Nat.succ_mul (t + 1) _
                  omega
              subst hkt
              have := matIdx_inj hc' hj (show 0 + r * n + c = 0 + i * n + j by omega)
              omega,
          fun k hk ↦ by
            rw [hs7T2] at hk
            rw [hs7mem']
            by_cases hkt : k = t + 1
            · subst hkt; rw [Function.update_self]
            · rw [Function.update_of_ne (by
                intro heq
                have h1 : k * (m * n) = (t + 1) * (m * n) := by omega
                have hmn_pos : 0 < m * n := Nat.mul_pos (by omega) (by omega)
                exact hkt (Nat.eq_of_mul_eq_mul_right hmn_pos h1))]
              exact hsCur k (by omega),
          fun a ha ↦ by
            rw [hs7mem', Function.update_of_ne (fun h ↦ ha (by
              rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))]
            exact hsMod a ha,
          ⟨(hs7Keep spZero (Or.inl (by decide))).trans hC.hzero,
           (hs7Keep spOne (Or.inl (by decide))).trans hC.hone,
           (hs7Keep spTwo (Or.inl (by decide))).trans hC.htwo⟩,
          fun r hr ↦ hs7Keep r (Or.inl hr), fun r hr ↦ hs7Keep r (Or.inr hr)⟩
      · dsimp only [Φ]
        rw [hs7T2]
        have : Nat.log 2 n - t = (Nat.log 2 n - (t + 1)) + 1 := by omega
        omega)
    hInv0
  rcases hInvY with ⟨htleY, _, _, _, hPreY, hCurY, hModY, hyC, hyLo, hyHi⟩
  have ht_ge : Nat.log 2 n ≤ y.regs spT2 := by
    rw [Cond.holds_lt, hyLo spK (by decide), hK] at hstop; omega
  have ht_eqY : y.regs spT2 = Nat.log 2 n := by omega
  refine ⟨y, (hs0.seq hy).mono (by dsimp only [Φ]; rw [hs0T2, Nat.sub_zero]; omega),
    fun k hk r hr c hc hpre ↦ ?_, hModY, hyC, hyLo, hyHi⟩
  by_cases hrc : r = i ∧ c = j
  · rw [hrc.1, hrc.2]; exact hCurY k (by omega)
  · exact hPreY k hk r hr c hc (by omega)

/-! ### Subroutine 3: `sqSparseQueryCode` (`O(1)` 4-corner square RMQ) -/

/-- `O(1)` Word-RAM subroutine computing `rectWindowMax M l u l u i j` (with `l = spArg1`,
`u = spArg2`) into `spRes` via 4 lookups into the dynamic square sparse table at `spBase`. -/
public def sqSparseQueryCode : Code .standard 30 :=
  .branch (.lt spI spArg1)
    (ram[ spRes ← #0 ])
    (.branch (.lt spJ spArg1)
      (ram[ spRes ← #0 ])
      (.seq (ram[
          spT0 ← spI - spArg2;
          spT1 ← spI - spArg1;
          spT2 ← spJ - spArg2;
          spT3 ← spJ - spArg1;
          spT4 ← spT1 - spT0;
          spT4 ← spT4 + spOne;
          spT5 ← spT3 - spT2;
          spT5 ← spT5 + spOne ])
        (.seq (.branch (.lt spT4 spT5) (ram[ spT4 ← spT5 ]) (ram[ spT7 ← spZero ]))
          (.seq (ram[
              spT5 ← spLogBase + spT4;
              spT4 ← *spT5;
              spT5 ← spPowBase + spT4;
              spT5 ← *spT5;
              spT4 ← spT4 * spMN;
              spT4 ← spBase + spT4;
              spT0 ← spT0 + spT5;
              spT0 ← spT0 - spOne ])
            (.seq (.branch (.lt spT1 spT0) (ram[ spT0 ← spT1 ]) (ram[ spT7 ← spZero ]))
              (.seq (ram[
                  spT2 ← spT2 + spT5;
                  spT2 ← spT2 - spOne ])
                (.seq (.branch (.lt spT3 spT2) (ram[ spT2 ← spT3 ]) (ram[ spT7 ← spZero ]))
                  (.seq (ram[
                      spT5 ← spT0 * spN;
                      spT6 ← spT5 + spT2;
                      spT6 ← spT4 + spT6;
                      spRes ← *spT6;
                      spT6 ← spT5 + spT3;
                      spT6 ← spT4 + spT6;
                      spT6 ← *spT6 ])
                    (.seq (.branch (.lt spRes spT6) (ram[ spRes ← spT6 ]) (ram[ spT7 ← spZero ]))
                      (.seq (ram[
                          spT5 ← spT1 * spN;
                          spT6 ← spT5 + spT2;
                          spT6 ← spT4 + spT6;
                          spT6 ← *spT6 ])
                        (.seq (.branch (.lt spRes spT6)
                            (ram[ spRes ← spT6 ]) (ram[ spT7 ← spZero ]))
                          (.seq (ram[
                              spT6 ← spT5 + spT3;
                              spT6 ← spT4 + spT6;
                              spT6 ← *spT6 ])
                            (.branch (.lt spRes spT6)
                              (ram[ spRes ← spT6 ]) (ram[ spT7 ← spZero ]))))))))))))))

/-- Helper: compute window bounds `(r₁, r₂, c₁, c₂, d₁, d₂)` with opaque output. -/
private theorem exec_sqQueryBounds {i j l u w : ℕ} {x : Data 30}
    (hOne : x.regs spOne = 1) (hI : x.regs spI = i) (hJ : x.regs spJ = j)
    (hL : x.regs spArg1 = l) (hU : x.regs spArg2 = u) (hl : 1 ≤ l) (hi : l ≤ i) (hj : l ≤ j)
    (hFit : Fits w (max i j + 4)) :
    ∃ s, ExecWithin w (ram[
        spT0 ← spI - spArg2; spT1 ← spI - spArg1; spT2 ← spJ - spArg2; spT3 ← spJ - spArg1;
        spT4 ← spT1 - spT0; spT4 ← spT4 + spOne; spT5 ← spT3 - spT2; spT5 ← spT5 + spOne ])
      x s 8 ∧
      s.mem = x.mem ∧
      s.regs spT0 = i - u ∧ s.regs spT1 = i - l ∧ s.regs spT2 = j - u ∧ s.regs spT3 = j - l ∧
      s.regs spT4 = (i - l) - (i - u) + 1 ∧ s.regs spT5 = (j - l) - (j - u) + 1 ∧
      (∀ r : Fin 30, r.1 < 15 → s.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → s.regs r = x.regs r) := by
  have hst : ExecWithin w (ram[
      spT0 ← spI - spArg2; spT1 ← spI - spArg1; spT2 ← spJ - spArg2; spT3 ← spJ - spArg1;
      spT4 ← spT1 - spT0; spT4 ← spT4 + spOne; spT5 ← spT3 - spT2; spT5 ← spT5 + spOne ]) x
      ((((((((x.set spT0 (i - u)).set spT1 (i - l)).set spT2 (j - u)).set spT3 (j - l)).set
        spT4 ((i - l) - (i - u))).set spT4 ((i - l) - (i - u) + 1)).set
        spT5 ((j - l) - (j - u))).set spT5 ((j - l) - (j - u) + 1)) 8 := by
    wram_exec [hI, hJ, hL, hU, hOne]
  refine ⟨_, hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have h0 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
    have h1 : r ≠ spT1 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
    have h2 : r ≠ spT2 := Fin.ne_of_val_ne (by change r.1 ≠ 17; omega)
    have h3 : r ≠ spT3 := Fin.ne_of_val_ne (by change r.1 ≠ 18; omega)
    have h4 : r ≠ spT4 := Fin.ne_of_val_ne (by change r.1 ≠ 19; omega)
    have h5 : r ≠ spT5 := Fin.ne_of_val_ne (by change r.1 ≠ 20; omega)
    simp [Data.set, h0, h1, h2, h3, h4, h5]
  · have h0 : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
    have h1 : r ≠ spT1 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
    have h2 : r ≠ spT2 := Fin.ne_of_val_ne (by change r.1 ≠ 17; omega)
    have h3 : r ≠ spT3 := Fin.ne_of_val_ne (by change r.1 ≠ 18; omega)
    have h4 : r ≠ spT4 := Fin.ne_of_val_ne (by change r.1 ≠ 19; omega)
    have h5 : r ≠ spT5 := Fin.ne_of_val_ne (by change r.1 ≠ 20; omega)
    simp [Data.set, h0, h1, h2, h3, h4, h5]

/-- Helper: look up `t = logTab[d]`, `h = pow2Tab[t]`, `layerBase = base + t * (m * n)`, and
`r₁ + h - 1` with opaque output. -/
private theorem exec_sqQueryLookup {base logBase powBase m n r₁ d w : ℕ} {x : Data 30}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n) (hr1 : r₁ < m)
    (hOne : x.regs spOne = 1) (hBase : x.regs spBase = base) (hMN : x.regs spMN = m * n)
    (hLB : x.regs spLogBase = logBase) (hPB : x.regs spPowBase = powBase)
    (hT0 : x.regs spT0 = r₁) (hT4 : x.regs spT4 = d)
    (hLog : SqLogTables logBase powBase n x.mem)
    (hFit : Fits w (max (base + sqSparseSize m n + 2 * n + 8)
      (max (logBase + n + 4) (powBase + 2 * n + 4)))) :
    let t := Nat.log 2 d
    let h := 2 ^ t
    ∃ s, ExecWithin w (ram[
        spT5 ← spLogBase + spT4; spT4 ← *spT5;
        spT5 ← spPowBase + spT4; spT5 ← *spT5;
        spT4 ← spT4 * spMN; spT4 ← spBase + spT4;
        spT0 ← spT0 + spT5; spT0 ← spT0 - spOne ]) x s 8 ∧
      s.mem = x.mem ∧ s.regs spT4 = base + t * (m * n) ∧ s.regs spT5 = h ∧
      s.regs spT0 = r₁ + h - 1 ∧
      (∀ r : Fin 30, r ≠ spT0 → r ≠ spT4 → r ≠ spT5 → s.regs r = x.regs r) := by
  intro t h
  have ht_le : t ≤ Nat.log 2 n := Nat.log_mono_right hdn
  have hh_le : h ≤ d := Nat.pow_log_le_self 2 (by omega)
  have ht_le_n : t ≤ n := (Nat.le_of_lt Nat.lt_two_pow_self).trans (hh_le.trans hdn)
  have hlt_layer : t * (m * n) < sqSparseSize m n := by
    have : t < Nat.log 2 n + 1 := Nat.lt_succ_of_le ht_le
    have h1 : (t + 1) * (m * n) ≤ (Nat.log 2 n + 1) * (m * n) := Nat.mul_le_mul_right _ this
    have h2 : (t + 1) * (m * n) = t * (m * n) + m * n := Nat.succ_mul t _
    have h3 : 1 ≤ m * n := Nat.mul_pos (by omega) (by omega)
    unfold sqSparseSize; omega
  have hml : x.mem (logBase + d) = t := hLog.hlog d hd1 hdn
  have hmp : x.mem (powBase + t) = h := hLog.hpow t ht_le
  have hst : ExecWithin w (ram[
      spT5 ← spLogBase + spT4; spT4 ← *spT5;
      spT5 ← spPowBase + spT4; spT5 ← *spT5;
      spT4 ← spT4 * spMN; spT4 ← spBase + spT4;
      spT0 ← spT0 + spT5; spT0 ← spT0 - spOne ]) x
      ((((((((x.set spT5 (logBase + d)).set spT4 t).set spT5 (powBase + t)).set spT5 h).set
        spT4 (t * (m * n))).set spT4 (base + t * (m * n))).set spT0 (r₁ + h)).set
        spT0 (r₁ + h - 1)) 8 := by
    wram_exec [hLB, hT4, hml, hPB, hmp, hMN, hBase, hT0, hOne]
  refine ⟨_, hst, rfl, rfl, rfl, rfl, fun r h0 h4 h5 ↦ by simp [Data.set, h0, h4, h5]⟩

/-- Helper: min branch `if regLim < regVal then regVal ← regLim` with opaque output. -/
private theorem exec_sqMinBranch {a b w : ℕ} {regLim regVal : Fin 30} {x : Data 30}
    (hZero : x.regs spZero = 0) (hLim : x.regs regLim = a) (hVal : x.regs regVal = b)
    (hne : regVal ≠ spT7) :
    ∃ y, ExecWithin (B := .standard) w (.branch (.lt regLim regVal) (ram[ regVal ← regLim ])
        (ram[ spT7 ← spZero ])) x y 3 ∧
      y.mem = x.mem ∧ y.regs regVal = min b a ∧
      (∀ r : Fin 30, r ≠ regVal → r ≠ spT7 → y.regs r = x.regs r) := by
  by_cases hlt : a < b
  · have hc : (Cond.lt regLim regVal).Holds x := by rw [Cond.holds_lt, hLim, hVal]; exact hlt
    have h1 : ExecWithin (B := .standard) w (ram[ regVal ← regLim ]) x (x.set regVal a) 1 := by
      wram_exec [hLim]
    refine ⟨x.set regVal a, (ExecWithin.branch_pos hc h1).mono (by omega), rfl,
      by simp only [Data.set, Function.update_self]; omega,
      fun r h1 _ ↦ by simp [Data.set, h1]⟩
  · have hc : ¬(Cond.lt regLim regVal).Holds x := by rw [Cond.holds_lt, hLim, hVal]; exact hlt
    have h1 : ExecWithin (B := .standard) w (ram[ spT7 ← spZero ]) x (x.set spT7 0) 1 := by
      wram_exec [hZero]
    refine ⟨x.set spT7 0, (ExecWithin.branch_neg hc h1).mono (by omega), rfl,
      by simp only [Data.set, Function.update_of_ne hne, hVal]; omega,
      fun r _ h2 ↦ by simp [Data.set, h2]⟩

/-- Helper: load first two query corners `S[t, ra, ca]` and `S[t, ra, c₂]`. -/
private theorem exec_sqQueryLoad12 {base m n t ra ca c₂ v1 v2 w : ℕ} {x : Data 30}
    (hra : ra < m) (hca : ca < n) (hc2 : c₂ < n) (ht : t ≤ Nat.log 2 n)
    (hN : x.regs spN = n) (hT0 : x.regs spT0 = ra) (hT2 : x.regs spT2 = ca)
    (hT3 : x.regs spT3 = c₂) (hT4 : x.regs spT4 = base + t * (m * n))
    (hm1 : x.mem (base + t * (m * n) + (ra * n + ca)) = v1)
    (hm2 : x.mem (base + t * (m * n) + (ra * n + c₂)) = v2)
    (hFit : Fits w (base + sqSparseSize m n + 2 * n + 8)) :
    ∃ s, ExecWithin w (ram[
        spT5 ← spT0 * spN; spT6 ← spT5 + spT2; spT6 ← spT4 + spT6; spRes ← *spT6;
        spT6 ← spT5 + spT3; spT6 ← spT4 + spT6; spT6 ← *spT6 ]) x s 7 ∧
      s.mem = x.mem ∧ s.regs spRes = v1 ∧ s.regs spT6 = v2 ∧
      (∀ r : Fin 30, r ≠ spRes → r ≠ spT5 → r ≠ spT6 → s.regs r = x.regs r) := by
  have hlt1 : t * (m * n) + (ra * n + ca) < sqSparseSize m n := by
    simpa [sqSparseSize, Nat.add_assoc] using tensor3Idx_lt (Nat.lt_succ_of_le ht) hra hca
  have hlt2 : t * (m * n) + (ra * n + c₂) < sqSparseSize m n := by
    simpa [sqSparseSize, Nat.add_assoc] using tensor3Idx_lt (Nat.lt_succ_of_le ht) hra hc2
  have hst : ExecWithin w (ram[
      spT5 ← spT0 * spN; spT6 ← spT5 + spT2; spT6 ← spT4 + spT6; spRes ← *spT6;
      spT6 ← spT5 + spT3; spT6 ← spT4 + spT6; spT6 ← *spT6 ]) x
      (((((((x.set spT5 (ra * n)).set spT6 (ra * n + ca)).set
        spT6 (base + t * (m * n) + (ra * n + ca))).set spRes v1).set
        spT6 (ra * n + c₂)).set spT6 (base + t * (m * n) + (ra * n + c₂))).set spT6 v2) 7 := by
    wram_exec [hT0, hN, hT2, hT4, hm1, hT3, hm2]
  refine ⟨_, hst, rfl, rfl, rfl, fun r hR h5 h6 ↦ by simp [Data.set, hR, h5, h6]⟩

/-- Helper: load third query corner `S[t, r₂, ca]`. -/
private theorem exec_sqQueryLoad3 {base m n t r₂ ca v3 w : ℕ} {x : Data 30}
    (hr2 : r₂ < m) (hca : ca < n) (ht : t ≤ Nat.log 2 n)
    (hN : x.regs spN = n) (hT1 : x.regs spT1 = r₂) (hT2 : x.regs spT2 = ca)
    (hT4 : x.regs spT4 = base + t * (m * n))
    (hm3 : x.mem (base + t * (m * n) + (r₂ * n + ca)) = v3)
    (hFit : Fits w (base + sqSparseSize m n + 2 * n + 8)) :
    ∃ s, ExecWithin w (ram[
        spT5 ← spT1 * spN; spT6 ← spT5 + spT2; spT6 ← spT4 + spT6; spT6 ← *spT6 ]) x s 4 ∧
      s.mem = x.mem ∧ s.regs spT5 = r₂ * n ∧ s.regs spT6 = v3 ∧
      (∀ r : Fin 30, r ≠ spT5 → r ≠ spT6 → s.regs r = x.regs r) := by
  have hlt3 : t * (m * n) + (r₂ * n + ca) < sqSparseSize m n := by
    simpa [sqSparseSize, Nat.add_assoc] using tensor3Idx_lt (Nat.lt_succ_of_le ht) hr2 hca
  have hst : ExecWithin w (ram[
      spT5 ← spT1 * spN; spT6 ← spT5 + spT2; spT6 ← spT4 + spT6; spT6 ← *spT6 ]) x
      ((((x.set spT5 (r₂ * n)).set spT6 (r₂ * n + ca)).set
        spT6 (base + t * (m * n) + (r₂ * n + ca))).set spT6 v3) 4 := by
    wram_exec [hT1, hN, hT2, hT4, hm3]
  refine ⟨_, hst, rfl, rfl, rfl, fun r h5 h6 ↦ by simp [Data.set, h5, h6]⟩

/-- Helper: load fourth query corner `S[t, r₂, c₂]`. -/
private theorem exec_sqQueryLoad4 {base m n t r₂ c₂ v4 w : ℕ} {x : Data 30}
    (hr2 : r₂ < m) (hc2 : c₂ < n) (ht : t ≤ Nat.log 2 n)
    (hT3 : x.regs spT3 = c₂) (hT4 : x.regs spT4 = base + t * (m * n))
    (hT5 : x.regs spT5 = r₂ * n)
    (hm4 : x.mem (base + t * (m * n) + (r₂ * n + c₂)) = v4)
    (hFit : Fits w (base + sqSparseSize m n + 2 * n + 8)) :
    ∃ s, ExecWithin w (ram[
        spT6 ← spT5 + spT3; spT6 ← spT4 + spT6; spT6 ← *spT6 ]) x s 3 ∧
      s.mem = x.mem ∧ s.regs spT6 = v4 ∧
      (∀ r : Fin 30, r ≠ spT6 → s.regs r = x.regs r) := by
  have hlt4 : t * (m * n) + (r₂ * n + c₂) < sqSparseSize m n := by
    simpa [sqSparseSize, Nat.add_assoc] using tensor3Idx_lt (Nat.lt_succ_of_le ht) hr2 hc2
  have hst : ExecWithin w (ram[
      spT6 ← spT5 + spT3; spT6 ← spT4 + spT6; spT6 ← *spT6 ]) x
      (((x.set spT6 (r₂ * n + c₂)).set spT6 (base + t * (m * n) + (r₂ * n +
        c₂))).set spT6 v4) 3 := by
    wram_exec [hT5, hT3, hT4, hm4]
  refine ⟨_, hst, rfl, rfl, fun r h6 ↦ by simp [Data.set, h6]⟩

/-- Strict `O(1)` (`≤ 54` instructions) Word-RAM execution certificate for `sqSparseQueryCode`:
computes `rectWindowMax M l u l u i j` into `spRes`, preserving memory and registers `0..13`,
`23..29`. -/
public theorem exec_sqSparseQuery {base logBase powBase m n l u i j w : ℕ} {M : ℕ → ℕ → ℕ}
    {x : Data 30}
    (hmn : m ≤ n) (hl : 1 ≤ l) (hlu : l ≤ u) (hi : i < m) (hj : j < n)
    (hC : SpConstEnv x)
    (hBase : x.regs spBase = base) (hN : x.regs spN = n) (hMN : x.regs spMN = m * n)
    (hLB : x.regs spLogBase = logBase) (hPB : x.regs spPowBase = powBase)
    (hI : x.regs spI = i) (hJ : x.regs spJ = j)
    (hL : x.regs spArg1 = l) (hU : x.regs spArg2 = u)
    (hLog : SqLogTables logBase powBase n x.mem)
    (hPre : SqSparsePrefix base m n M i j x.mem)
    (hFit : Fits w (max (base + sqSparseSize m n + 2 * n + 8)
      (max (logBase + n + 4) (powBase + 2 * n + 4)))) :
    ∃ y, ExecWithin w sqSparseQueryCode x y 54 ∧
      y.mem = x.mem ∧ y.regs spRes = rectWindowMax M l u l u i j ∧
      SpConstEnv y ∧
      (∀ r : Fin 30, r.1 < 14 → y.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → y.regs r = x.regs r) := by
  by_cases hil : i < l
  · have hc : (Cond.lt spI spArg1).Holds x := by rw [Cond.holds_lt, hI, hL]; exact hil
    have h0 : ExecWithin (B := .standard) w (ram[ spRes ← #0 ]) x (x.set spRes 0) 1 := by wram_exec
    refine ⟨x.set spRes 0, (ExecWithin.branch_pos hc h0).mono (by omega), rfl,
      (rectWindowMax_eq_zero_of_lt (Or.inl hil)).symm, ⟨hC.hzero, hC.hone, hC.htwo⟩,
      fun r hr ↦ by
        have hne : r ≠ spRes := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
        simp [Data.set, hne],
      fun r hr ↦ by
        have hne : r ≠ spRes := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
        simp [Data.set, hne]⟩
  · have hcI : ¬(Cond.lt spI spArg1).Holds x := by rw [Cond.holds_lt, hI, hL]; exact hil
    by_cases hjl : j < l
    · have hcJ : (Cond.lt spJ spArg1).Holds x := by rw [Cond.holds_lt, hJ, hL]; exact hjl
      have h0 : ExecWithin (B := .standard) w (ram[ spRes ← #0 ]) x (x.set spRes 0) 1 := by
        wram_exec
      refine ⟨x.set spRes 0,
        (ExecWithin.branch_neg hcI (ExecWithin.branch_pos hcJ h0)).mono (by omega), rfl,
        (rectWindowMax_eq_zero_of_lt (Or.inr hjl)).symm, ⟨hC.hzero, hC.hone, hC.htwo⟩,
        fun r hr ↦ by
          have hne : r ≠ spRes := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
          simp [Data.set, hne],
        fun r hr ↦ by
          have hne : r ≠ spRes := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
          simp [Data.set, hne]⟩
    · have hcJ : ¬(Cond.lt spJ spArg1).Holds x := by rw [Cond.holds_lt, hJ, hL]; exact hjl
      have hi_ge : l ≤ i := by omega
      have hj_ge : l ≤ j := by omega
      obtain ⟨s1, hs1, hs1mem, hs1T0, hs1T1, hs1T2, hs1T3, hs1T4, hs1T5, hs1Lo, hs1Hi⟩ :=
        exec_sqQueryBounds hC.hone hI hJ hL hU hl hi_ge hj_ge
          (hFit.of_le (by omega))
      set r₁ := i - u; set r₂ := i - l; set c₁ := j - u; set c₂ := j - l
      set d := max (r₂ - r₁ + 1) (c₂ - c₁ + 1)
      set t := Nat.log 2 d; set h := 2 ^ t
      set ra := min (r₁ + h - 1) r₂; set ca := min (c₁ + h - 1) c₂
      obtain ⟨s2, hs2, hs2mem, hs2T4, hs2Reg⟩ := exec_sqUpdateMaxBranch (regA := spT4) (regB :=
        spT5)
        ((hs1Lo spZero (by decide)).trans hC.hzero) hs1T4 hs1T5 (by decide) (by decide)
      have hs2mem' : s2.mem = x.mem := hs2mem.trans hs1mem
      have hd1 : 1 ≤ d := by dsimp [d]; omega
      have hdn : d ≤ n := by dsimp [d, r₁, r₂, c₁, c₂]; omega
      have ht_le : t ≤ Nat.log 2 n := Nat.log_mono_right hdn
      have hh_le : h ≤ d := Nat.pow_log_le_self 2 (by omega)
      obtain ⟨s3, hs3, hs3mem, hs3T4, hs3T5, hs3T0, hs3Reg⟩ :=
        exec_sqQueryLookup (base := base) (logBase := logBase) (powBase := powBase)
          (m := m) (n := n) (r₁ := r₁) (d := d) (by omega) hmn hd1 hdn (by dsimp [r₁]; omega)
          ((hs2Reg spOne (by decide) (by decide)).trans ((hs1Lo spOne (by decide)).trans hC.hone))
          ((hs2Reg spBase (by decide) (by decide)).trans ((hs1Lo spBase (by decide)).trans hBase))
          ((hs2Reg spMN (by decide) (by decide)).trans ((hs1Lo spMN (by decide)).trans hMN))
          ((hs2Reg spLogBase (by decide)
            (by decide)).trans ((hs1Lo spLogBase (by decide)).trans hLB))
          ((hs2Reg spPowBase (by decide)
            (by decide)).trans ((hs1Lo spPowBase (by decide)).trans hPB))
          ((hs2Reg spT0 (by decide) (by decide)).trans hs1T0) hs2T4
          (by rw [hs2mem']; exact hLog) hFit
      have hs3mem' : s3.mem = x.mem := hs3mem.trans hs2mem'
      have hs3Keep : ∀ r : Fin 30, r.1 < 14 ∨ 23 ≤ r.1 → s3.regs r = x.regs r := fun r hr ↦ by
        have hne : r ≠ spT0 ∧ r ≠ spT4 ∧ r ≠ spT5 ∧ r ≠ spT7 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; rcases hr with h' | h' <;> simp at h')
        rw [hs3Reg r hne.1 hne.2.1 hne.2.2.1, hs2Reg r hne.2.1 hne.2.2.2]
        exact hr.elim (fun h ↦ hs1Lo r (by omega)) (hs1Hi r)
      have hs3Lo : ∀ r : Fin 30, r.1 < 14 → s3.regs r = x.regs r := fun r h ↦ hs3Keep r (Or.inl h)
      have hs3Hi : ∀ r : Fin 30, 23 ≤ r.1 → s3.regs r = x.regs r := fun r h ↦ hs3Keep r (Or.inr h)
      have hs3T1 : s3.regs spT1 = r₂ := (hs3Reg _ (by decide) (by decide) (by decide)).trans
        ((hs2Reg _ (by decide) (by decide)).trans hs1T1)
      have hs3T2 : s3.regs spT2 = c₁ := (hs3Reg _ (by decide) (by decide) (by decide)).trans
        ((hs2Reg _ (by decide) (by decide)).trans hs1T2)
      have hs3T3 : s3.regs spT3 = c₂ := (hs3Reg _ (by decide) (by decide) (by decide)).trans
        ((hs2Reg _ (by decide) (by decide)).trans hs1T3)
      obtain ⟨s4, hs4, hs4mem, hs4T0, hs4Reg⟩ := exec_sqMinBranch (regLim := spT1) (regVal := spT0)
        ((hs3Lo spZero (by decide)).trans hC.hzero) hs3T1 hs3T0 (by decide)
      have hFitC : Fits w (c₁ + h) := hFit.of_le (by dsimp [c₁]; omega)
      have hs5_step : ExecWithin w (ram[ spT2 ← spT2 + spT5; spT2 ← spT2 - spOne ]) s4
          ((s4.set spT2 (c₁ + h)).set spT2 (c₁ + h - 1)) 2 := by
        wram_exec [show s4.regs spT2 = c₁ from (hs4Reg spT2 (by decide) (by decide)).trans hs3T2,
          show s4.regs spT5 = h from (hs4Reg spT5 (by decide) (by decide)).trans hs3T5,
          show s4.regs spOne = 1 from (hs4Reg spOne (by decide) (by decide)).trans
            ((hs3Lo spOne (by decide)).trans hC.hone)]
      have hs5_ex : ∃ s5, ExecWithin w (ram[ spT2 ← spT2 + spT5; spT2 ← spT2 - spOne ]) s4 s5 2 ∧
          s5.mem = s4.mem ∧ s5.regs spT2 = c₁ + h - 1 ∧
          (∀ r : Fin 30, r ≠ spT2 → s5.regs r = s4.regs r) :=
        ⟨_, hs5_step, rfl, rfl, fun r h2 ↦ by simp [Data.set, h2]⟩
      obtain ⟨s5, hs5, hs5mem, hs5T2, hs5Reg⟩ := hs5_ex
      obtain ⟨s6, hs6, hs6mem, hs6T2, hs6Reg⟩ := exec_sqMinBranch (regLim := spT3) (regVal := spT2)
        ((hs5Reg spZero (by decide)).trans
          ((hs4Reg spZero (by decide)
            (by decide)).trans ((hs3Lo spZero (by decide)).trans hC.hzero)))
        ((hs5Reg spT3 (by decide)).trans ((hs4Reg spT3 (by decide) (by decide)).trans hs3T3))
        hs5T2 (by decide)
      have hs6mem' : s6.mem = x.mem := hs6mem.trans (hs5mem.trans (hs4mem.trans hs3mem'))
      have hs6Reg_keep : ∀ r : Fin 30, r ≠ spT0 → r ≠ spT2 → r ≠ spT7 → s6.regs r = s3.regs r :=
        fun r h0 h2 h7 ↦ (hs6Reg r h2 h7).trans ((hs5Reg r h2).trans (hs4Reg r h0 h7))
      have hra_lt : ra < i := by dsimp [ra, r₂]; omega
      have hr2_lt : r₂ < i := by dsimp [r₂]; omega
      have hca_lt : ca < n := by dsimp [ca, c₂]; omega
      have hc2_lt : c₂ < n := by dsimp [c₂]; omega
      have hread : ∀ r < i, ∀ c < n,
          x.mem (base + t * (m * n) + (r * n + c)) = sqMax M t r c := by
        intro r hr c hc'
        have ha : base + t * (m * n) + (r * n + c) = base + t * (m * n) + r * n + c := by omega
        rw [ha]; exact hPre t ht_le r (by omega) c hc' (Or.inl hr)
      obtain ⟨s7, hs7, hs7mem, hs7Res, hs7T6, hs7Reg⟩ := exec_sqQueryLoad12
        (v1 := sqMax M t ra ca) (v2 := sqMax M t ra c₂) (by omega) hca_lt hc2_lt ht_le
        ((hs6Reg_keep spN (by decide) (by decide)
          (by decide)).trans ((hs3Lo spN (by decide)).trans hN))
        ((hs6Reg spT0 (by decide) (by decide)).trans ((hs5Reg spT0 (by decide)).trans hs4T0))
        hs6T2
        ((hs6Reg_keep spT3 (by decide) (by decide) (by decide)).trans hs3T3)
        ((hs6Reg_keep spT4 (by decide) (by decide) (by decide)).trans hs3T4)
        (hs6mem'.symm ▸ hread ra hra_lt ca hca_lt)
        (hs6mem'.symm ▸ hread ra hra_lt c₂ hc2_lt)
        (hFit.of_le (le_max_left _ _))
      obtain ⟨s8, hs8, hs8mem, hs8Res, hs8Reg⟩ := exec_sqUpdateMaxBranch (regA := spRes)
        (regB := spT6)
        ((hs7Reg spZero (by decide) (by decide) (by decide)).trans
          ((hs6Reg_keep spZero (by decide) (by decide) (by decide)).trans
            ((hs3Lo spZero (by decide)).trans hC.hzero)))
        hs7Res hs7T6 (by decide) (by decide)
      have hs8mem' : s8.mem = x.mem := hs8mem.trans (hs7mem.trans hs6mem')
      have hs8Reg_k : ∀ r : Fin 30, r ≠ spRes → r ≠ spT5 → r ≠ spT6 → r ≠ spT7 →
          s8.regs r = s6.regs r :=
        fun r hR h5 h6 h7 ↦ (hs8Reg r hR h7).trans (hs7Reg r hR h5 h6)
      obtain ⟨s9, hs9, hs9mem, hs9T5, hs9T6, hs9Reg⟩ := exec_sqQueryLoad3
        (v3 := sqMax M t r₂ ca) (by omega) hca_lt ht_le
        ((hs8Reg_k spN (by decide) (by decide) (by decide) (by decide)).trans
          ((hs6Reg_keep spN (by decide) (by decide)
            (by decide)).trans ((hs3Lo spN (by decide)).trans hN)))
        ((hs8Reg_k spT1 (by decide) (by decide) (by decide) (by decide)).trans
          ((hs6Reg_keep spT1 (by decide) (by decide) (by decide)).trans hs3T1))
        ((hs8Reg_k spT2 (by decide) (by decide) (by decide) (by decide)).trans hs6T2)
        ((hs8Reg_k spT4 (by decide) (by decide) (by decide) (by decide)).trans
          ((hs6Reg_keep spT4 (by decide) (by decide) (by decide)).trans hs3T4))
        (hs8mem'.symm ▸ hread r₂ hr2_lt ca hca_lt)
        (hFit.of_le (le_max_left _ _))
      obtain ⟨s10, hs10, hs10mem, hs10Res, hs10Reg⟩ := exec_sqUpdateMaxBranch (regA := spRes)
        (regB := spT6)
        ((hs9Reg spZero (by decide) (by decide)).trans
          ((hs8Reg_k spZero (by decide) (by decide) (by decide) (by decide)).trans
            ((hs6Reg_keep spZero (by decide) (by decide) (by decide)).trans
              ((hs3Lo spZero (by decide)).trans hC.hzero))))
        ((hs9Reg spRes (by decide) (by decide)).trans hs8Res) hs9T6 (by decide) (by decide)
      have hs10mem' : s10.mem = x.mem := hs10mem.trans (hs9mem.trans hs8mem')
      obtain ⟨s11, hs11, hs11mem, hs11T6, hs11Reg⟩ := exec_sqQueryLoad4
        (v4 := sqMax M t r₂ c₂) (by omega) hc2_lt ht_le
        ((hs10Reg spT3 (by decide) (by decide)).trans ((hs9Reg spT3 (by decide) (by decide)).trans
          ((hs8Reg_k spT3 (by decide) (by decide) (by decide) (by decide)).trans
            ((hs6Reg_keep spT3 (by decide) (by decide) (by decide)).trans hs3T3))))
        ((hs10Reg spT4 (by decide) (by decide)).trans ((hs9Reg spT4 (by decide) (by decide)).trans
          ((hs8Reg_k spT4 (by decide) (by decide) (by decide) (by decide)).trans
            ((hs6Reg_keep spT4 (by decide) (by decide) (by decide)).trans hs3T4))))
        ((hs10Reg spT5 (by decide) (by decide)).trans hs9T5)
        (hs10mem'.symm ▸ hread r₂ hr2_lt c₂ hc2_lt)
        (hFit.of_le (le_max_left _ _))
      obtain ⟨y, hy, hymem, hyRes, hyReg⟩ := exec_sqUpdateMaxBranch (regA := spRes) (regB := spT6)
        ((hs11Reg spZero (by decide)).trans ((hs10Reg spZero (by decide) (by decide)).trans
          ((hs9Reg spZero (by decide) (by decide)).trans
            ((hs8Reg_k spZero (by decide) (by decide) (by decide) (by decide)).trans
              ((hs6Reg_keep spZero (by decide) (by decide) (by decide)).trans
                ((hs3Lo spZero (by decide)).trans hC.hzero))))))
        ((hs11Reg spRes (by decide)).trans hs10Res) hs11T6 (by decide) (by decide)
      have hyKeep : ∀ r : Fin 30, r.1 < 14 ∨ 23 ≤ r.1 → y.regs r = x.regs r := fun r hr ↦ by
        have hne : r ≠ spRes ∧ r ≠ spT0 ∧ r ≠ spT2 ∧ r ≠ spT5 ∧ r ≠ spT6 ∧ r ≠ spT7 := by
          refine ⟨?_, ?_, ?_, ?_, ?_,
            ?_⟩ <;> (intro h; subst h; rcases hr with h' | h' <;> simp at h')
        rw [hyReg r hne.1 hne.2.2.2.2.2, hs11Reg r hne.2.2.2.2.1, hs10Reg r hne.1 hne.2.2.2.2.2,
          hs9Reg r hne.2.2.2.1 hne.2.2.2.2.1,
          hs8Reg_k r hne.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2,
          hs6Reg_keep r hne.2.1 hne.2.2.1 hne.2.2.2.2.2]
        exact hr.elim (hs3Lo r) (hs3Hi r)
      have hres_eq : y.regs spRes = rectWindowMax M l u l u i j := by
        rw [hyRes, rectWindowMax_eq_sqMax_four hlu hi_ge hj_ge]
        exact max_assoc _ _ _
      refine ⟨y,
        (ExecWithin.branch_neg hcI (ExecWithin.branch_neg hcJ
          (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq
            (hs7.seq (hs8.seq (hs9.seq (hs10.seq (hs11.seq hy))))))))))))).mono (by omega),
        hymem.trans (hs11mem.trans hs10mem'), hres_eq,
        ⟨(hyKeep spZero (Or.inl (by decide))).trans hC.hzero,
         (hyKeep spOne (Or.inl (by decide))).trans hC.hone,
         (hyKeep spTwo (Or.inl (by decide))).trans hC.htwo⟩,
        fun r hr ↦ hyKeep r (Or.inl hr), fun r hr ↦ hyKeep r (Or.inr hr)⟩

end Papers.arxiv_2304_05270
