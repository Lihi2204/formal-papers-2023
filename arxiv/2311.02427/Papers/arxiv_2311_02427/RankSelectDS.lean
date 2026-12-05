module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.WaveletTree
public import Papers.arxiv_2311_02427.RankSelectR3Rank

/-!
# Unified Rank/Select/Access Word-RAM Data Structure (Lemma 8, Golynski–Munro–Rao 2006)

This module unifies all alphabet regimes of Lemma 8 (`lem:rankselect`, `main.tex:343-345`) into a
single `Cslib.WordRAM` memory layout `RankSelectAt` / `packRankSelectMem` and three fixed
`Cslib.WordRAM.Code .standard 58` query programs valid for every alphabet size `1 ≤ A` and string
`S` over `{0, ..., A - 1}`:

* **Regime 0 (`A = 1`)**: trivial 1-word header (`access(i) = 0`, `rank(0, i) = i`,
  `select(0, k) = k`).
* **Regime 1 (`2 ≤ A`, `A ^ 8 ≤ r1L N`)**: base-`A` Four-Russians packing (`SmallRankSelect`,
  `SmallRankSelectSel`).
* **Regime 2 (`2 ≤ A`, `r1L N < A ^ 8`, `A ≤ (r1L N) ^ 4`)**: constant-height `B`-ary wavelet tree
  (`WaveletTreeData`, `WaveletTree`, `r2Height A N ≤ 129`).
* **Regime 3 (`2 ≤ A`, `(r1L N) ^ 4 < A`)**: Golynski–Munro–Rao chunked permutation + X-fast trie
  representation (`RankSelectData`, `RankSelectR3`, `RankSelectR3Rank`).

## Main definitions

* `Papers.arxiv_2311_02427.rsRegime`, `rsWords`, `RankSelectAt`, `packRankSelectMem`,
  `R1Fits`, `RankSelectFits`: unified Word-RAM layout and fit predicate.
* `Papers.arxiv_2311_02427.rsSelectCode`, `rsAccessCode`, `rsRankCode`: fixed `Code .standard 58`
  query programs.

## Main results

* `Papers.arxiv_2311_02427.packRankSelectMem_spec`, `rankSelectAt_of_eq_on`,
  `packRankSelectMem_eq_of_outside`: disjoint memory packing and locality theorems.
* `Papers.arxiv_2311_02427.rsSelectCode_exec`: worst-case `O(1)` (`≤ 72,000` instructions)
  `select(c, k)`.
* `Papers.arxiv_2311_02427.rsAccessCode_exec`: worst-case `O(log log (A + 1))`
  (`≤ 48,000 + 140 * r3PermParam A` instructions) `access(i)`.
* `Papers.arxiv_2311_02427.rsRankCode_exec`: worst-case `O(log log (A + 1))`
  (`≤ 42,000 + 180 * (Nat.log 2 (r3XFastBits A) + 2) + 45 * (Nat.log 2 (r3SampleStep A) + 2)`)
  `rank(c, i)`.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

/-! ### Unified Regime Dispatch and Memory Layout `RankSelectAt` -/

/-- Alphabet regime selector for Lemma 8:
`0` for trivial `A ≤ 1`, `1` for tiny `A ^ 8 ≤ L`, `2` for medium `L < A ^ 8 ∧ A ≤ L ^ 4`,
and `3` for large `L ^ 4 < A`. -/
@[expose] def rsRegime (A N : ℕ) : ℕ :=
  if A ≤ 1 then 0
  else if A ^ 8 ≤ r1L N then 1
  else if A ≤ r1L N ^ 4 then 2
  else 3

theorem rsRegime_eq (A N : ℕ) :
    rsRegime A N =
      if A ≤ 1 then 0
      else if A ^ 8 ≤ r1L N then 1
      else if A ≤ r1L N ^ 4 then 2
      else 3 := rfl

/-- Total `w`-bit words occupied by `RankSelectAt` (1-word regime tag + regime payload). -/
@[expose] noncomputable def rsWords (w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) : ℕ :=
  match rsRegime A S.length with
  | 0 => 1
  | 1 => 1 + r1Words w A S
  | 2 => 1 + r2Words w A S
  | _ => 1 + r3Words w A S hS

theorem rsWords_eq (w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) :
    rsWords w A S hS =
      match rsRegime A S.length with
      | 0 => 1
      | 1 => 1 + r1Words w A S
      | 2 => 1 + r2Words w A S
      | _ => 1 + r3Words w A S hS := rfl

/-- Unified Word-RAM memory layout predicate for Lemma 8. -/
@[expose] def RankSelectAt (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A)
    (mem : ℕ → ℕ) : Prop :=
  mem addr = rsRegime A S.length ∧
  match rsRegime A S.length with
  | 0 => True
  | 1 => R1At (addr + 1) w A S mem
  | 2 => R2At (addr + 1) w A S mem
  | _ => R3At (addr + 1) w A S hS mem

/-- Disjoint memory packer placing the unified Lemma 8 structure inside
`[addr, addr + rsWords w A S hS)`. -/
noncomputable def packRankSelectMem (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A)
    (mem : ℕ → ℕ) : ℕ → ℕ :=
  let body :=
    match rsRegime A S.length with
    | 0 => mem
    | 1 => packR1Mem (addr + 1) w A S mem
    | 2 => packR2Mem (addr + 1) w A S mem
    | _ => packR3Mem (addr + 1) w A S hS mem
  fun a ↦ if a = addr then rsRegime A S.length else body a

private lemma rs_regime_cases {A N : ℕ} :
    (rsRegime A N = 0 ∧ A ≤ 1) ∨
    (rsRegime A N = 1 ∧ 2 ≤ A ∧ A ^ 8 ≤ r1L N) ∨
    (rsRegime A N = 2 ∧ 2 ≤ A ∧ A ≤ r1L N ^ 4) ∨
    (rsRegime A N = 3 ∧ 2 ≤ A) := by
  dsimp only [rsRegime]
  by_cases h1 : A ≤ 1
  · left; simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : A ^ 8 ≤ r1L N
    · right; left; simp [h2]; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : A ≤ r1L N ^ 4
      · right; right; left; simp [h3]; omega
      · right; right; right; simp [h3]; omega

theorem packRankSelectMem_eq_of_outside {addr w A a : ℕ} {S : List ℕ} (hS : ∀ v ∈ S, v < A)
    (mem : ℕ → ℕ) (hout : a < addr ∨ addr + rsWords w A S hS ≤ a) :
    packRankSelectMem addr w A S hS mem a = mem a := by
  dsimp only [packRankSelectMem, rsWords] at hout ⊢
  rcases rs_regime_cases (A := A) (N := S.length) with
    ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ <;> simp only [hr] at hout ⊢
  · simp only [show a ≠ addr by omega, ↓reduceIte]
  · simp only [show a ≠ addr by omega, ↓reduceIte]
    exact packR1Mem_eq_of_outside S mem (by omega)
  · simp only [show a ≠ addr by omega, ↓reduceIte]
    exact packR2Mem_eq_of_outside S mem (by omega)
  · simp only [show a ≠ addr by omega, ↓reduceIte]
    exact packR3Mem_eq_of_outside hS mem (by omega)

theorem rankSelectAt_of_eq_on {addr w A : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A}
    {mem₁ mem₂ : ℕ → ℕ} (h : RankSelectAt addr w A S hS mem₁)
    (heq : ∀ a, addr ≤ a → a < addr + rsWords w A S hS → mem₂ a = mem₁ a) :
    RankSelectAt addr w A S hS mem₂ := by
  dsimp only [RankSelectAt, rsWords] at h heq ⊢
  rcases h with ⟨htag, hbody⟩
  rcases rs_regime_cases (A := A) (N := S.length) with
    ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ <;> simp only [hr] at htag hbody heq ⊢
  · exact ⟨by rw [heq addr le_rfl (by omega)]; exact htag, trivial⟩
  · refine ⟨by rw [heq addr le_rfl (by omega)]; exact htag, ?_⟩
    exact r1At_of_eq_on hbody fun a ha1 ha2 ↦ heq a (by omega) (by omega)
  · refine ⟨by rw [heq addr le_rfl (by omega)]; exact htag, ?_⟩
    exact r2At_of_eq_on hbody fun a ha1 ha2 ↦ heq a (by omega) (by omega)
  · refine ⟨by rw [heq addr le_rfl (by omega)]; exact htag, ?_⟩
    exact r3At_of_eq_on hbody fun a ha1 ha2 ↦ heq a (by omega) (by omega)

theorem packRankSelectMem_spec (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (mem : ℕ → ℕ) :
    RankSelectAt addr w A S hS (packRankSelectMem addr w A S hS mem) := by
  dsimp only [RankSelectAt, packRankSelectMem]
  refine ⟨by simp, ?_⟩
  cases hr : rsRegime A S.length with
  | zero => trivial
  | succ k =>
    cases k with
    | zero =>
      exact r1At_of_eq_on (packR1Mem_spec (addr := addr + 1) (w := w) (A := A) S mem) fun a ha _ ↦
        by simp [show a ≠ addr by omega]
    | succ k =>
      cases k with
      | zero =>
        exact r2At_of_eq_on (packR2Mem_spec (addr := addr + 1) (w := w) (A := A) S mem)
          fun a ha _ ↦ by simp [show a ≠ addr by omega]
      | succ k =>
        exact r3At_of_eq_on (packR3Mem_spec (addr + 1) w A S hS mem) fun a ha _ ↦ by
          simp [show a ≠ addr by omega]

/-! ### Word-Size Fit Predicate `RankSelectFits` -/

/-- Word-size fit predicate for Regime 1 (`R1At`). -/
@[expose] def R1Fits (addr w A : ℕ) (S : List ℕ) : Prop :=
  5 ≤ w ∧
  Fits w (addr + (buildR1Data A S).bits.length + 64) ∧
  r1BlockWidth A S.length < w ∧
  bitWidth A < w ∧
  bitWidth (r1BlockSize A S.length) < w ∧
  bitWidth S.length < w ∧
  bitWidth (r1RankSuperSize A S.length) < w ∧
  r1PtrWidth A S.length < w ∧
  bitWidth (r1SelT1 S.length) < w

/-- Unified word-size fit predicate ensuring all addresses, widths, and regime sub-structures fit
in `w`-bit Word-RAM words. -/
@[expose] def RankSelectFits (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) : Prop :=
  5 ≤ w ∧
  Fits w (addr + rsWords w A S hS + 64) ∧
  Fits w (S.length + 64) ∧
  match rsRegime A S.length with
  | 0 => True
  | 1 => R1Fits (addr + 1) w A S
  | 2 => R2Fits (addr + 1) w A S
  | _ => R3Fits (addr + 1) w A S hS

/-! ### Unified `Fin 58` Register File and Dispatch Programs -/

-- Register indices for unified Lemma 8 Word-RAM programs (`0..5` outer, `6..57` subroutine).
namespace RSReg
/-- Base address register. -/ @[expose] def base : Fin 58 := 0
/-- First query argument register. -/ @[expose] def arg1 : Fin 58 := 1
/-- Second query argument register. -/ @[expose] def arg2 : Fin 58 := 2
/-- Output register. -/ @[expose] def out : Fin 58 := 3
/-- Regime tag scratch register. -/ @[expose] def tag : Fin 58 := 4
/-- Temporary scratch register. -/ @[expose] def t1 : Fin 58 := 5
end RSReg

/-- Register embedding of Regime 1 (`Fin 26`) inside `Fin 58`. -/
@[expose] def rsR1Map : Fin 26 → Fin 58 := fun i ↦ ⟨6 + i.val, by omega⟩
/-- Register embedding of Regime 2 (`Fin 40`) inside `Fin 58`. -/
@[expose] def rsR2Map : Fin 40 → Fin 58 := fun i ↦ ⟨6 + i.val, by omega⟩
/-- Register embedding of Regime 3 (`Fin 52`) inside `Fin 58`. -/
@[expose] def rsR3Map : Fin 52 → Fin 58 := fun i ↦ ⟨6 + i.val, by omega⟩

theorem rsR1Map_inj : Function.Injective rsR1Map := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [rsR1Map] at this; omega
theorem rsR2Map_inj : Function.Injective rsR2Map := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [rsR2Map] at this; omega
theorem rsR3Map_inj : Function.Injective rsR3Map := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [rsR3Map] at this; omega

private lemma rs_extend_lt6 {m : ℕ} {f : Fin m → Fin 58} (hf : ∀ i, 6 ≤ (f i).val)
    (w1 : Data m) (u : Data 58) (r : Fin 58) (hr : r.val < 6) :
    (w1.extend f u).regs r = u.regs r := by
  dsimp [Data.extend]; rw [Function.extend_apply']; intro ⟨i, hi⟩
  have := hf i; rw [hi] at this; omega

namespace RSReg
/-- Callee Regime 1 base register. -/ @[expose] def r1Base : Fin 58 := rsR1Map R1Reg.base
/-- Callee Regime 1 first argument register. -/ @[expose] def r1Arg1 : Fin 58 := rsR1Map R1Reg.arg1
/-- Callee Regime 1 second argument register. -/ @[expose] def r1Arg2 : Fin 58 := rsR1Map R1Reg.arg2
/-- Callee Regime 1 output register. -/ @[expose] def r1Out : Fin 58 := rsR1Map R1Reg.out
/-- Callee Regime 2 base register. -/ @[expose] def r2Base : Fin 58 := rsR2Map R2Reg.base
/-- Callee Regime 2 first argument register. -/ @[expose] def r2Arg1 : Fin 58 := rsR2Map R2Reg.arg1
/-- Callee Regime 2 second argument register. -/ @[expose] def r2Arg2 : Fin 58 := rsR2Map R2Reg.arg2
/-- Callee Regime 2 output register. -/ @[expose] def r2Out : Fin 58 := rsR2Map R2Reg.out
/-- Callee Regime 3 base register. -/ @[expose] def r3Base : Fin 58 := rsR3Map R3Reg.base
/-- Callee Regime 3 first argument register. -/ @[expose] def r3Arg1 : Fin 58 := rsR3Map R3Reg.arg1
/-- Callee Regime 3 second argument register. -/ @[expose] def r3Arg2 : Fin 58 := rsR3Map R3Reg.arg2
/-- Callee Regime 3 output register. -/ @[expose] def r3Out : Fin 58 := rsR3Map R3Reg.out
end RSReg

/-- Unified `O(1)` (`≤ 72,000` instructions) Word-RAM `select(c, k)` program. -/
def rsSelectCode : Code .standard 58 :=
  open RSReg in
  let b1 : Code .standard 58 :=
    (ram[t1 ← #1; r1Base ← base + t1; r1Arg1 ← arg1; r1Arg2 ← arg2]).seq <|
    (r1SelectCode.rename rsR1Map).seq (ram[out ← r1Out])
  let b2 : Code .standard 58 :=
    (ram[t1 ← #1; r2Base ← base + t1; r2Arg1 ← arg1; r2Arg2 ← arg2]).seq <|
    (r2SelectCode.rename rsR2Map).seq (ram[out ← r2Out])
  let b3 : Code .standard 58 :=
    (ram[t1 ← #1; r3Base ← base + t1; r3Arg1 ← arg1; r3Arg2 ← arg2]).seq <|
    (r3SelectCode.rename rsR3Map).seq (ram[out ← r3Out])
  (ram[tag ← *base; t1 ← #0]).seq <|
  .branch (.eq tag t1) (ram[out ← arg2]) <|
  (ram[t1 ← #1]).seq <|
  .branch (.eq tag t1) b1 <|
  (ram[t1 ← #2]).seq <|
  .branch (.eq tag t1) b2 b3

/-- Unified `O(log log (A + 1))` Word-RAM `access(i)` program. -/
def rsAccessCode : Code .standard 58 :=
  open RSReg in
  let b1 : Code .standard 58 :=
    (ram[t1 ← #1; r1Base ← base + t1; r1Arg1 ← arg1]).seq <|
    (r1AccessCode.rename rsR1Map).seq (ram[out ← r1Out])
  let b2 : Code .standard 58 :=
    (ram[t1 ← #1; r2Base ← base + t1; r2Arg1 ← arg1]).seq <|
    (r2AccessCode.rename rsR2Map).seq (ram[out ← r2Out])
  let b3 : Code .standard 58 :=
    (ram[t1 ← #1; r3Base ← base + t1; r3Arg1 ← arg1]).seq <|
    (r3AccessCode.rename rsR3Map).seq (ram[out ← r3Out])
  (ram[tag ← *base; t1 ← #0]).seq <|
  .branch (.eq tag t1) (ram[out ← #0]) <|
  (ram[t1 ← #1]).seq <|
  .branch (.eq tag t1) b1 <|
  (ram[t1 ← #2]).seq <|
  .branch (.eq tag t1) b2 b3

/-- Unified `O(log log (A + 1))` Word-RAM `rank(c, i)` program. -/
def rsRankCode : Code .standard 58 :=
  open RSReg in
  let b1 : Code .standard 58 :=
    (ram[t1 ← #1; r1Base ← base + t1; r1Arg1 ← arg1; r1Arg2 ← arg2]).seq <|
    (r1RankCode.rename rsR1Map).seq (ram[out ← r1Out])
  let b2 : Code .standard 58 :=
    (ram[t1 ← #1; r2Base ← base + t1; r2Arg1 ← arg1; r2Arg2 ← arg2]).seq <|
    (r2RankCode.rename rsR2Map).seq (ram[out ← r2Out])
  let b3 : Code .standard 58 :=
    (ram[t1 ← #1; r3Base ← base + t1; r3Arg1 ← arg1; r3Arg2 ← arg2]).seq <|
    (r3RankCode.rename rsR3Map).seq (ram[out ← r3Out])
  (ram[tag ← *base; t1 ← #0]).seq <|
  .branch (.eq tag t1) (ram[out ← arg2]) <|
  (ram[t1 ← #1]).seq <|
  .branch (.eq tag t1) b1 <|
  (ram[t1 ← #2]).seq <|
  .branch (.eq tag t1) b2 b3

/-! ### Trivial Alphabet (`A = 1`) Helpers -/

private lemma list_all_zero_of_lt_one {S : List ℕ} (hS : ∀ v ∈ S, v < 1) :
    ∀ {i} (hi : i < S.length), S[i]'hi = 0 := by
  intro i hi; have := hS _ (List.getElem_mem hi); omega

private lemma strRank_all_zero {S : List ℕ} (hS : ∀ v ∈ S, v < 1) {i : ℕ} (hi : i ≤ S.length) :
    strRank S 0 i = i := by
  rw [strRank_eq]
  have hall : ∀ v ∈ S.take i, v = 0 := fun v hv ↦ by
    have := hS v (List.mem_of_mem_take hv); omega
  have hcnt : ∀ l : List ℕ, (∀ v ∈ l, v = 0) → l.count 0 = l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro h; have ha : a = 0 := h a (by simp)
      rw [ha, List.count_cons_self, ih (fun v hv ↦ h v (by simp [hv])), List.length_cons]
  rw [hcnt _ hall, List.length_take_of_le hi]

private lemma strSelect_all_zero {S : List ℕ} (hS : ∀ v ∈ S, v < 1) {k : ℕ} (hk : k < S.count 0) :
    strSelect S 0 k = k := by
  have hk_lt : k < S.length := lt_of_lt_of_le hk List.count_le_length
  exact strSelect_eq_of_rank_and_get hk_lt
    (by simp [list_all_zero_of_lt_one hS hk_lt])
    (strRank_all_zero hS (le_of_lt hk_lt))

/-! ### Unified Word-RAM Execution Correctness Proofs -/

private lemma rs_dispatch_init {w addr A : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A} {x : Data 58}
    (hfitW : Fits w (addr + rsWords w A S hS + 64))
    (hmTag : x.mem addr = rsRegime A S.length) (hbase : x.regs RSReg.base = addr) :
    Fits w 0 ∧ Fits w 1 ∧ Fits w 2 ∧ Fits w (addr + 1) ∧
    ∃ u0, ExecWithin w (open RSReg in (ram[tag ← *base; t1 ← #0] : Code .standard 58))
        x u0 2 ∧ u0.regs RSReg.base = addr ∧ u0.regs RSReg.arg1 = x.regs RSReg.arg1 ∧
        u0.regs RSReg.arg2 = x.regs RSReg.arg2 ∧
        u0.regs RSReg.tag = rsRegime A S.length ∧ u0.regs RSReg.t1 = 0 ∧ u0.mem = x.mem := by
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  refine ⟨hf0, lt_of_le_of_lt (by omega) hfitW, lt_of_le_of_lt (by omega) hfitW,
    lt_of_le_of_lt (by omega) hfitW, ?_⟩
  refine WP.exists_execWithin ?_; wram_exec [hbase, hmTag, hf0]
  wram_simp [hbase, hmTag]

private lemma rs_finish_sub {w m s val : ℕ} {f : Fin m → Fin 58} {rOut : Fin m}
    (hf_inj : Function.Injective f) (hf_ge : ∀ i, 6 ≤ (f i).val)
    {code : Code .standard m} {u2 : Data 58} {w3 : Data m}
    (hw3 : ExecWithin w code (u2.comap f) w3 s) (hw3o : w3.regs rOut = val)
    (hw3m : w3.mem = u2.mem) :
    let rDst := f rOut
    ∃ y, ExecWithin w ((code.rename f).seq (ram[RSReg.out ← rDst])) u2 y (s + 1) ∧
      y.regs RSReg.out = val ∧ y.regs RSReg.base = u2.regs RSReg.base ∧
      y.regs RSReg.arg1 = u2.regs RSReg.arg1 ∧ y.regs RSReg.arg2 = u2.regs RSReg.arg2 ∧
      y.mem = u2.mem := by
  intro rDst
  set u3 := w3.extend f u2
  have hu3 : ExecWithin w (code.rename f) u2 u3 s := hw3.rename hf_inj
  have h3o : u3.regs rDst = val := by
    change Function.extend f w3.regs u2.regs (f rOut) = _; rw [hf_inj.extend_apply, hw3o]
  have h3k : ∀ r : Fin 58, r.val < 6 → u3.regs r = u2.regs r := rs_extend_lt6 hf_ge w3 u2
  have h3m : u3.mem = u2.mem := hw3m
  have hfin : ∃ y, ExecWithin w (ram[RSReg.out ← rDst] : Code .standard 58) u3 y 1 ∧
      y.regs RSReg.out = val ∧ y.regs RSReg.base = u2.regs RSReg.base ∧
      y.regs RSReg.arg1 = u2.regs RSReg.arg1 ∧ y.regs RSReg.arg2 = u2.regs RSReg.arg2 ∧
      y.mem = u2.mem := by
    refine WP.exists_execWithin ?_; wram_exec [h3o]
    wram_simp [h3o, h3k RSReg.base (by decide), h3k RSReg.arg1 (by decide),
      h3k RSReg.arg2 (by decide), h3m]
  rcases hfin with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
  exact ⟨y, hu3.seq hy, hyo, hyb, hya1, hya2, hym⟩

private lemma rs_wrap_branch1 {w s0 s1 s2 : ℕ}
    {c0 b0 b1 b2 : Code .standard 58} {x u0 u1 y : Data 58}
    (hu0 : ExecWithin w c0 x u0 s0)
    (hu1 : ExecWithin w (open RSReg in (ram[t1 ← #1] : Code .standard 58)) u0 u1 s1)
    (hy : ExecWithin w b1 u1 y s2)
    (h0tag : u0.regs RSReg.tag = 1) (h0t1 : u0.regs RSReg.t1 = 0)
    (h1tag : u1.regs RSReg.tag = 1) (h1t1 : u1.regs RSReg.t1 = 1) :
    ExecWithin w (c0.seq (.branch (.eq RSReg.tag RSReg.t1) b0
      ((open RSReg in ram[t1 ← #1]).seq (.branch (.eq RSReg.tag RSReg.t1) b1 b2))))
      x y (s0 + (s1 + (s2 + 1) + 2)) :=
  hu0.seq ((hu1.seq (hy.branch_pos (cond := .eq RSReg.tag RSReg.t1)
    (by change u1.regs RSReg.tag = u1.regs RSReg.t1; rw [h1tag, h1t1]))).branch_neg
    (cond := .eq RSReg.tag RSReg.t1)
    (by change u0.regs RSReg.tag ≠ u0.regs RSReg.t1; rw [h0tag, h0t1]; decide))

private lemma rs_wrap_branch2 {w s0 s1 s2 s3 : ℕ}
    {c0 b0 b1 b2 b3 : Code .standard 58} {x u0 u1 u2 y : Data 58}
    (hu0 : ExecWithin w c0 x u0 s0)
    (hu1 : ExecWithin w (open RSReg in (ram[t1 ← #1] : Code .standard 58)) u0 u1 s1)
    (hu2 : ExecWithin w (open RSReg in (ram[t1 ← #2] : Code .standard 58)) u1 u2 s2)
    (hy : ExecWithin w b2 u2 y s3)
    (h0tag : u0.regs RSReg.tag = 2) (h0t1 : u0.regs RSReg.t1 = 0)
    (h1tag : u1.regs RSReg.tag = 2) (h1t1 : u1.regs RSReg.t1 = 1)
    (h2tag : u2.regs RSReg.tag = 2) (h2t1 : u2.regs RSReg.t1 = 2) :
    ExecWithin w (c0.seq (.branch (.eq RSReg.tag RSReg.t1) b0
      ((open RSReg in ram[t1 ← #1]).seq (.branch (.eq RSReg.tag RSReg.t1) b1
        ((open RSReg in ram[t1 ← #2]).seq (.branch (.eq RSReg.tag RSReg.t1) b2 b3))))))
      x y (s0 + (s1 + (s2 + (s3 + 1) + 2) + 2)) :=
  hu0.seq ((hu1.seq ((hu2.seq (hy.branch_pos (cond := .eq RSReg.tag RSReg.t1)
    (by change u2.regs RSReg.tag = u2.regs RSReg.t1; rw [h2tag, h2t1]))).branch_neg
    (cond := .eq RSReg.tag RSReg.t1)
    (by change u1.regs RSReg.tag ≠ u1.regs RSReg.t1; rw [h1tag, h1t1]; decide))).branch_neg
    (cond := .eq RSReg.tag RSReg.t1)
    (by change u0.regs RSReg.tag ≠ u0.regs RSReg.t1; rw [h0tag, h0t1]; decide))

private lemma rs_wrap_branch3 {w s0 s1 s2 s3 : ℕ}
    {c0 b0 b1 b2 b3 : Code .standard 58} {x u0 u1 u2 y : Data 58}
    (hu0 : ExecWithin w c0 x u0 s0)
    (hu1 : ExecWithin w (open RSReg in (ram[t1 ← #1] : Code .standard 58)) u0 u1 s1)
    (hu2 : ExecWithin w (open RSReg in (ram[t1 ← #2] : Code .standard 58)) u1 u2 s2)
    (hy : ExecWithin w b3 u2 y s3)
    (h0tag : u0.regs RSReg.tag = 3) (h0t1 : u0.regs RSReg.t1 = 0)
    (h1tag : u1.regs RSReg.tag = 3) (h1t1 : u1.regs RSReg.t1 = 1)
    (h2tag : u2.regs RSReg.tag = 3) (h2t1 : u2.regs RSReg.t1 = 2) :
    ExecWithin w (c0.seq (.branch (.eq RSReg.tag RSReg.t1) b0
      ((open RSReg in ram[t1 ← #1]).seq (.branch (.eq RSReg.tag RSReg.t1) b1
        ((open RSReg in ram[t1 ← #2]).seq (.branch (.eq RSReg.tag RSReg.t1) b2 b3))))))
      x y (s0 + (s1 + (s2 + (s3 + 2) + 2) + 2)) :=
  hu0.seq ((hu1.seq ((hu2.seq (hy.branch_neg (cond := .eq RSReg.tag RSReg.t1)
    (by change u2.regs RSReg.tag ≠ u2.regs RSReg.t1; rw [h2tag, h2t1]; decide))).branch_neg
    (cond := .eq RSReg.tag RSReg.t1)
    (by change u1.regs RSReg.tag ≠ u1.regs RSReg.t1; rw [h1tag, h1t1]; decide))).branch_neg
    (cond := .eq RSReg.tag RSReg.t1)
    (by change u0.regs RSReg.tag ≠ u0.regs RSReg.t1; rw [h0tag, h0t1]; decide))

/-- **`rsSelectCode` correctness**: computes `strSelect S c k` in worst-case `O(1)` time
(`≤ 72,000` Word-RAM instructions) for every `1 ≤ A`, `S`, `c < A`, `k < S.count c`. -/
theorem rsSelectCode_exec {w addr A c k : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A} {x : Data 58}
    (hfits : RankSelectFits addr w A S hS) (hc : c < A) (hk : k < S.count c)
    (hlayout : RankSelectAt addr w A S hS x.mem)
    (hbase : x.regs RSReg.base = addr) (harg1 : x.regs RSReg.arg1 = c)
    (harg2 : x.regs RSReg.arg2 = k) :
    ∃ y, ExecWithin w rsSelectCode x y 72000 ∧
      y.regs RSReg.out = strSelect S c k ∧
      y.regs RSReg.base = addr ∧ y.regs RSReg.arg1 = c ∧ y.regs RSReg.arg2 = k ∧
      y.mem = x.mem := by
  obtain ⟨hw5, hfitW, hfitN, hSubFit⟩ := hfits
  obtain ⟨hmTag, hSubAt⟩ := hlayout
  obtain ⟨hf0, hf1, hf2, hfa1, u0, hu0, h0b, h0a1, h0a2, h0tag, h0t1, h0m⟩ :=
    rs_dispatch_init hfitW hmTag hbase
  rw [harg1] at h0a1; rw [harg2] at h0a2
  unfold rsSelectCode
  rcases rs_regime_cases (A := A) (N := S.length) with
    ⟨hr, hA1⟩ | ⟨hr, hA2, _⟩ | ⟨hr, hA2, hAle⟩ | ⟨hr, hA2⟩
  · -- Regime 0 (`A = 1`, `c = 0`)
    have hc0 : c = 0 := by omega
    subst hc0
    have hS1 : ∀ v ∈ S, v < 1 := fun v hv ↦ by have := hS v hv; omega
    have hret : ∃ y, ExecWithin w (open RSReg in (ram[out ← arg2] : Code .standard 58)) u0 y 1 ∧
        y.regs RSReg.out = k ∧ y.regs RSReg.base = addr ∧ y.regs RSReg.arg1 = 0 ∧
        y.regs RSReg.arg2 = k ∧ y.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h0a2]
      wram_simp [h0b, h0a1, h0a2, h0m]
    rcases hret with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    exact ⟨y, (hu0.seq (hy.branch_pos (cond := .eq RSReg.tag RSReg.t1)
        (by change u0.regs RSReg.tag = u0.regs RSReg.t1; rw [h0tag, h0t1, hr]))).mono (by omega),
      hyo.trans (strSelect_all_zero hS1 hk).symm, hyb, hya1, hya2, hym⟩
  · -- Regime 1 (`R1At`)
    rw [hr] at hSubFit hSubAt
    obtain ⟨_, hbits_fit, hwBlk, _, hwB, hwN, _, hwPtr, hwT1⟩ := hSubFit
    have hp1 : ∃ u1, ExecWithin w (open RSReg in (ram[t1 ← #1] : Code .standard 58)) u0 u1 1 ∧
        u1.regs RSReg.base = addr ∧ u1.regs RSReg.arg1 = c ∧ u1.regs RSReg.arg2 = k ∧
        u1.regs RSReg.tag = 1 ∧ u1.regs RSReg.t1 = 1 ∧ u1.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf1]
      wram_simp [h0b, h0a1, h0a2, h0tag, hr, h0m]
    rcases hp1 with ⟨u1, hu1, h1b, h1a1, h1a2, h1tag, h1t1, h1m⟩
    have hpre : ∃ u2, ExecWithin w (open RSReg in (ram[
        t1 ← #1; r1Base ← base + t1; r1Arg1 ← arg1; r1Arg2 ← arg2] : Code .standard 58))
        u1 u2 4 ∧ u2.regs RSReg.base = addr ∧ u2.regs RSReg.arg1 = c ∧ u2.regs RSReg.arg2 = k ∧
        u2.regs RSReg.r1Base = addr + 1 ∧ u2.regs RSReg.r1Arg1 = c ∧ u2.regs RSReg.r1Arg2 = k ∧
        u2.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h1b, h1a1, h1a2, hf1, hfa1]
      wram_simp [h1b, h1a1, h1a2, h1m]
    rcases hpre with ⟨u2, hu2, h2b, h2a1, h2a2, h2rb, h2ra1, h2ra2, h2m⟩
    rcases r1SelectCode_exec hA2 hS hw5 hbits_fit hwBlk hwB hwN hwPtr hwT1 hc hk
        (h2m ▸ hSubAt) (x := u2.comap rsR1Map) h2rb h2ra1 h2ra2 with
      ⟨w3, hw3, hw3o, _, _, _, hw3m⟩
    rcases rs_finish_sub rsR1Map_inj (fun _ ↦ by dsimp [rsR1Map]; omega) hw3 hw3o hw3m with
      ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    rw [h2b] at hyb; rw [h2a1] at hya1; rw [h2a2] at hya2; rw [h2m] at hym
    exact ⟨y, (rs_wrap_branch1 hu0 hu1 (hu2.seq hy) (h0tag.trans hr) h0t1 h1tag h1t1).mono
      (by omega), hyo, hyb, hya1, hya2, hym⟩
  · -- Regime 2 (`R2At`, `r2Height A S.length ≤ 129`)
    rw [hr] at hSubFit hSubAt
    have hh129 : r2Height A S.length ≤ 129 := r2Height_le_129 hAle
    have hp1 : ∃ u1, ExecWithin w (open RSReg in (ram[t1 ← #1] : Code .standard 58)) u0 u1 1 ∧
        u1.regs RSReg.base = addr ∧ u1.regs RSReg.arg1 = c ∧ u1.regs RSReg.arg2 = k ∧
        u1.regs RSReg.tag = 2 ∧ u1.regs RSReg.t1 = 1 ∧ u1.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf1]
      wram_simp [h0b, h0a1, h0a2, h0tag, hr, h0m]
    rcases hp1 with ⟨u1, hu1, h1b, h1a1, h1a2, h1tag, h1t1, h1m⟩
    have hp2 : ∃ u2, ExecWithin w (open RSReg in (ram[t1 ← #2] : Code .standard 58)) u1 u2 1 ∧
        u2.regs RSReg.base = addr ∧ u2.regs RSReg.arg1 = c ∧ u2.regs RSReg.arg2 = k ∧
        u2.regs RSReg.tag = 2 ∧ u2.regs RSReg.t1 = 2 ∧ u2.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf2]
      wram_simp [h1b, h1a1, h1a2, h1tag, h1m]
    rcases hp2 with ⟨u2, hu2, h2b, h2a1, h2a2, h2tag, h2t1, h2m⟩
    have hpre : ∃ u3, ExecWithin w (open RSReg in (ram[
        t1 ← #1; r2Base ← base + t1; r2Arg1 ← arg1; r2Arg2 ← arg2] : Code .standard 58))
        u2 u3 4 ∧ u3.regs RSReg.base = addr ∧ u3.regs RSReg.arg1 = c ∧ u3.regs RSReg.arg2 = k ∧
        u3.regs RSReg.r2Base = addr + 1 ∧ u3.regs RSReg.r2Arg1 = c ∧ u3.regs RSReg.r2Arg2 = k ∧
        u3.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h2b, h2a1, h2a2, hf1, hfa1]
      wram_simp [h2b, h2a1, h2a2, h2m]
    rcases hpre with ⟨u3, hu3, h3b, h3a1, h3a2, h3rb, h3ra1, h3ra2, h3m⟩
    rcases r2SelectCode_exec hA2 hS hSubFit hc hk (h3m ▸ hSubAt)
        (x := u3.comap rsR2Map) h3rb h3ra1 h3ra2 with ⟨w4, hw4, hw4o, _, _, _, hw4m⟩
    rcases rs_finish_sub rsR2Map_inj (fun _ ↦ by dsimp [rsR2Map]; omega) hw4 hw4o hw4m with
      ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    rw [h3b] at hyb; rw [h3a1] at hya1; rw [h3a2] at hya2; rw [h3m] at hym
    exact ⟨y, (rs_wrap_branch2 hu0 hu1 hu2 (hu3.seq hy) (h0tag.trans hr) h0t1
      h1tag h1t1 h2tag h2t1).mono (by omega), hyo, hyb, hya1, hya2, hym⟩
  · -- Regime 3 (`R3At`)
    rw [hr] at hSubFit hSubAt
    have hp1 : ∃ u1, ExecWithin w (open RSReg in (ram[t1 ← #1] : Code .standard 58)) u0 u1 1 ∧
        u1.regs RSReg.base = addr ∧ u1.regs RSReg.arg1 = c ∧ u1.regs RSReg.arg2 = k ∧
        u1.regs RSReg.tag = 3 ∧ u1.regs RSReg.t1 = 1 ∧ u1.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf1]
      wram_simp [h0b, h0a1, h0a2, h0tag, hr, h0m]
    rcases hp1 with ⟨u1, hu1, h1b, h1a1, h1a2, h1tag, h1t1, h1m⟩
    have hp2 : ∃ u2, ExecWithin w (open RSReg in (ram[t1 ← #2] : Code .standard 58)) u1 u2 1 ∧
        u2.regs RSReg.base = addr ∧ u2.regs RSReg.arg1 = c ∧ u2.regs RSReg.arg2 = k ∧
        u2.regs RSReg.tag = 3 ∧ u2.regs RSReg.t1 = 2 ∧ u2.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf2]
      wram_simp [h1b, h1a1, h1a2, h1tag, h1m]
    rcases hp2 with ⟨u2, hu2, h2b, h2a1, h2a2, h2tag, h2t1, h2m⟩
    have hpre : ∃ u3, ExecWithin w (open RSReg in (ram[
        t1 ← #1; r3Base ← base + t1; r3Arg1 ← arg1; r3Arg2 ← arg2] : Code .standard 58))
        u2 u3 4 ∧ u3.regs RSReg.base = addr ∧ u3.regs RSReg.arg1 = c ∧ u3.regs RSReg.arg2 = k ∧
        u3.regs RSReg.r3Base = addr + 1 ∧ u3.regs RSReg.r3Arg1 = c ∧ u3.regs RSReg.r3Arg2 = k ∧
        u3.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h2b, h2a1, h2a2, hf1, hfa1]
      wram_simp [h2b, h2a1, h2a2, h2m]
    rcases hpre with ⟨u3, hu3, h3b, h3a1, h3a2, h3rb, h3ra1, h3ra2, h3m⟩
    rcases r3SelectCode_exec hA2 hSubFit hc hk (h3m ▸ hSubAt)
        (x := u3.comap rsR3Map) h3rb h3ra1 h3ra2 with ⟨w4, hw4, hw4o, _, _, _, hw4m⟩
    rcases rs_finish_sub rsR3Map_inj (fun _ ↦ by dsimp [rsR3Map]; omega) hw4 hw4o hw4m with
      ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    rw [h3b] at hyb; rw [h3a1] at hya1; rw [h3a2] at hya2; rw [h3m] at hym
    exact ⟨y, (rs_wrap_branch3 hu0 hu1 hu2 (hu3.seq hy) (h0tag.trans hr) h0t1
      h1tag h1t1 h2tag h2t1).mono (by omega), hyo, hyb, hya1, hya2, hym⟩

/-- **`rsAccessCode` correctness**: computes `S[i]` in worst-case `O(log log (A + 1))` time
(`≤ 48,000 + 140 * r3PermParam A` Word-RAM instructions) for every `1 ≤ A`, `S`, `i < S.length`. -/
theorem rsAccessCode_exec {w addr A i : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A} {x : Data 58}
    (hfits : RankSelectFits addr w A S hS) (hi : i < S.length)
    (hlayout : RankSelectAt addr w A S hS x.mem)
    (hbase : x.regs RSReg.base = addr) (harg1 : x.regs RSReg.arg1 = i) :
    ∃ y, ExecWithin w rsAccessCode x y (48000 + 140 * r3PermParam A) ∧
      y.regs RSReg.out = S[i]'hi ∧
      y.regs RSReg.base = addr ∧ y.regs RSReg.arg1 = i ∧ y.mem = x.mem := by
  obtain ⟨hw5, hfitW, _, hSubFit⟩ := hfits
  obtain ⟨hmTag, hSubAt⟩ := hlayout
  obtain ⟨hf0, hf1, hf2, hfa1, u0, hu0, h0b, h0a1, _, h0tag, h0t1, h0m⟩ :=
    rs_dispatch_init hfitW hmTag hbase
  rw [harg1] at h0a1
  unfold rsAccessCode
  rcases rs_regime_cases (A := A) (N := S.length) with
    ⟨hr, hA1⟩ | ⟨hr, hA2, _⟩ | ⟨hr, hA2, hAle⟩ | ⟨hr, hA2⟩
  · have hS1 : ∀ v ∈ S, v < 1 := fun v hv ↦ by have := hS v hv; omega
    have hret : ∃ y, ExecWithin w (open RSReg in (ram[out ← #0] : Code .standard 58)) u0 y 1 ∧
        y.regs RSReg.out = 0 ∧ y.regs RSReg.base = addr ∧ y.regs RSReg.arg1 = i ∧
        y.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf0]
      wram_simp [h0b, h0a1, h0m]
    rcases hret with ⟨y, hy, hyo, hyb, hya1, hym⟩
    exact ⟨y, (hu0.seq (hy.branch_pos (cond := .eq RSReg.tag RSReg.t1)
        (by change u0.regs RSReg.tag = u0.regs RSReg.t1; rw [h0tag, h0t1, hr]))).mono (by omega),
      hyo.trans (list_all_zero_of_lt_one hS1 hi).symm, hyb, hya1, hym⟩
  · rw [hr] at hSubFit hSubAt
    obtain ⟨_, hbits_fit, hwBlk, hwA, _, _, _, _, _⟩ := hSubFit
    have hp1 : ∃ u1, ExecWithin w (open RSReg in (ram[t1 ← #1] : Code .standard 58)) u0 u1 1 ∧
        u1.regs RSReg.base = addr ∧ u1.regs RSReg.arg1 = i ∧
        u1.regs RSReg.tag = 1 ∧ u1.regs RSReg.t1 = 1 ∧ u1.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf1]
      wram_simp [h0b, h0a1, h0tag, hr, h0m]
    rcases hp1 with ⟨u1, hu1, h1b, h1a1, h1tag, h1t1, h1m⟩
    have hpre : ∃ u2, ExecWithin w (open RSReg in (ram[
        t1 ← #1; r1Base ← base + t1; r1Arg1 ← arg1] : Code .standard 58)) u1 u2 3 ∧
        u2.regs RSReg.base = addr ∧ u2.regs RSReg.arg1 = i ∧
        u2.regs RSReg.r1Base = addr + 1 ∧ u2.regs RSReg.r1Arg1 = i ∧ u2.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h1b, h1a1, hf1, hfa1]
      wram_simp [h1b, h1a1, h1m]
    rcases hpre with ⟨u2, hu2, h2b, h2a1, h2rb, h2ra1, h2m⟩
    rcases r1AccessCode_exec hA2 hS hw5 hbits_fit hwBlk hwA hi (h2m ▸ hSubAt)
        (x := u2.comap rsR1Map) h2rb h2ra1 with ⟨w3, hw3, hw3o, _, _, hw3m⟩
    rcases rs_finish_sub rsR1Map_inj (fun _ ↦ by dsimp [rsR1Map]; omega) hw3 hw3o hw3m with
      ⟨y, hy, hyo, hyb, hya1, _, hym⟩
    rw [h2b] at hyb; rw [h2a1] at hya1; rw [h2m] at hym
    exact ⟨y, (rs_wrap_branch1 hu0 hu1 (hu2.seq hy) (h0tag.trans hr) h0t1 h1tag h1t1).mono
      (by omega), hyo, hyb, hya1, hym⟩
  · rw [hr] at hSubFit hSubAt
    have hh129 : r2Height A S.length ≤ 129 := r2Height_le_129 hAle
    have hp1 : ∃ u1, ExecWithin w (open RSReg in (ram[t1 ← #1] : Code .standard 58)) u0 u1 1 ∧
        u1.regs RSReg.base = addr ∧ u1.regs RSReg.arg1 = i ∧
        u1.regs RSReg.tag = 2 ∧ u1.regs RSReg.t1 = 1 ∧ u1.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf1]
      wram_simp [h0b, h0a1, h0tag, hr, h0m]
    rcases hp1 with ⟨u1, hu1, h1b, h1a1, h1tag, h1t1, h1m⟩
    have hp2 : ∃ u2, ExecWithin w (open RSReg in (ram[t1 ← #2] : Code .standard 58)) u1 u2 1 ∧
        u2.regs RSReg.base = addr ∧ u2.regs RSReg.arg1 = i ∧
        u2.regs RSReg.tag = 2 ∧ u2.regs RSReg.t1 = 2 ∧ u2.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf2]
      wram_simp [h1b, h1a1, h1tag, h1m]
    rcases hp2 with ⟨u2, hu2, h2b, h2a1, h2tag, h2t1, h2m⟩
    have hpre : ∃ u3, ExecWithin w (open RSReg in (ram[
        t1 ← #1; r2Base ← base + t1; r2Arg1 ← arg1] : Code .standard 58)) u2 u3 3 ∧
        u3.regs RSReg.base = addr ∧ u3.regs RSReg.arg1 = i ∧
        u3.regs RSReg.r2Base = addr + 1 ∧ u3.regs RSReg.r2Arg1 = i ∧ u3.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h2b, h2a1, hf1, hfa1]
      wram_simp [h2b, h2a1, h2m]
    rcases hpre with ⟨u3, hu3, h3b, h3a1, h3rb, h3ra1, h3m⟩
    rcases r2AccessCode_exec hA2 hS hSubFit hi (h3m ▸ hSubAt)
        (x := u3.comap rsR2Map) h3rb h3ra1 with ⟨w4, hw4, hw4o, _, _, hw4m⟩
    rcases rs_finish_sub rsR2Map_inj (fun _ ↦ by dsimp [rsR2Map]; omega) hw4 hw4o hw4m with
      ⟨y, hy, hyo, hyb, hya1, _, hym⟩
    rw [h3b] at hyb; rw [h3a1] at hya1; rw [h3m] at hym
    exact ⟨y, (rs_wrap_branch2 hu0 hu1 hu2 (hu3.seq hy) (h0tag.trans hr) h0t1
      h1tag h1t1 h2tag h2t1).mono (by omega), hyo, hyb, hya1, hym⟩
  · rw [hr] at hSubFit hSubAt
    have hp1 : ∃ u1, ExecWithin w (open RSReg in (ram[t1 ← #1] : Code .standard 58)) u0 u1 1 ∧
        u1.regs RSReg.base = addr ∧ u1.regs RSReg.arg1 = i ∧
        u1.regs RSReg.tag = 3 ∧ u1.regs RSReg.t1 = 1 ∧ u1.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf1]
      wram_simp [h0b, h0a1, h0tag, hr, h0m]
    rcases hp1 with ⟨u1, hu1, h1b, h1a1, h1tag, h1t1, h1m⟩
    have hp2 : ∃ u2, ExecWithin w (open RSReg in (ram[t1 ← #2] : Code .standard 58)) u1 u2 1 ∧
        u2.regs RSReg.base = addr ∧ u2.regs RSReg.arg1 = i ∧
        u2.regs RSReg.tag = 3 ∧ u2.regs RSReg.t1 = 2 ∧ u2.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf2]
      wram_simp [h1b, h1a1, h1tag, h1m]
    rcases hp2 with ⟨u2, hu2, h2b, h2a1, h2tag, h2t1, h2m⟩
    have hpre : ∃ u3, ExecWithin w (open RSReg in (ram[
        t1 ← #1; r3Base ← base + t1; r3Arg1 ← arg1] : Code .standard 58)) u2 u3 3 ∧
        u3.regs RSReg.base = addr ∧ u3.regs RSReg.arg1 = i ∧
        u3.regs RSReg.r3Base = addr + 1 ∧ u3.regs RSReg.r3Arg1 = i ∧ u3.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h2b, h2a1, hf1, hfa1]
      wram_simp [h2b, h2a1, h2m]
    rcases hpre with ⟨u3, hu3, h3b, h3a1, h3rb, h3ra1, h3m⟩
    rcases r3AccessCode_exec hA2 hSubFit hi (h3m ▸ hSubAt)
        (x := u3.comap rsR3Map) h3rb h3ra1 with ⟨w4, hw4, hw4o, _, _, hw4m⟩
    rcases rs_finish_sub rsR3Map_inj (fun _ ↦ by dsimp [rsR3Map]; omega) hw4 hw4o hw4m with
      ⟨y, hy, hyo, hyb, hya1, _, hym⟩
    rw [h3b] at hyb; rw [h3a1] at hya1; rw [h3m] at hym
    exact ⟨y, (rs_wrap_branch3 hu0 hu1 hu2 (hu3.seq hy) (h0tag.trans hr) h0t1
      h1tag h1t1 h2tag h2t1).mono (by omega), hyo, hyb, hya1, hym⟩

/-- **`rsRankCode` correctness**: computes `strRank S c i` in worst-case `O(log log (A + 1))` time
(`≤ 42,000 + 180 * (Nat.log 2 (r3XFastBits A) + 2) + 45 * (Nat.log 2 (r3SampleStep A) + 2)`
Word-RAM instructions) for every `1 ≤ A`, `S`, `c < A`, `i ≤ S.length`. -/
theorem rsRankCode_exec {w addr A c i : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A} {x : Data 58}
    (hfits : RankSelectFits addr w A S hS) (hc : c < A) (hi : i ≤ S.length)
    (hlayout : RankSelectAt addr w A S hS x.mem)
    (hbase : x.regs RSReg.base = addr) (harg1 : x.regs RSReg.arg1 = c)
    (harg2 : x.regs RSReg.arg2 = i) :
    ∃ y, ExecWithin w rsRankCode x y
        (42000 + 180 * (Nat.log 2 (r3XFastBits A) + 2) + 45 * (Nat.log 2 (r3SampleStep A) + 2)) ∧
      y.regs RSReg.out = strRank S c i ∧
      y.regs RSReg.base = addr ∧ y.regs RSReg.arg1 = c ∧ y.regs RSReg.arg2 = i ∧
      y.mem = x.mem := by
  obtain ⟨hw5, hfitW, _, hSubFit⟩ := hfits
  obtain ⟨hmTag, hSubAt⟩ := hlayout
  obtain ⟨hf0, hf1, hf2, hfa1, u0, hu0, h0b, h0a1, h0a2, h0tag, h0t1, h0m⟩ :=
    rs_dispatch_init hfitW hmTag hbase
  rw [harg1] at h0a1; rw [harg2] at h0a2
  unfold rsRankCode
  rcases rs_regime_cases (A := A) (N := S.length) with
    ⟨hr, hA1⟩ | ⟨hr, hA2, _⟩ | ⟨hr, hA2, hAle⟩ | ⟨hr, hA2⟩
  · have hc0 : c = 0 := by omega
    subst hc0
    have hS1 : ∀ v ∈ S, v < 1 := fun v hv ↦ by have := hS v hv; omega
    have hret : ∃ y, ExecWithin w (open RSReg in (ram[out ← arg2] : Code .standard 58)) u0 y 1 ∧
        y.regs RSReg.out = i ∧ y.regs RSReg.base = addr ∧ y.regs RSReg.arg1 = 0 ∧
        y.regs RSReg.arg2 = i ∧ y.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h0a2]
      wram_simp [h0b, h0a1, h0a2, h0m]
    rcases hret with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    exact ⟨y, (hu0.seq (hy.branch_pos (cond := .eq RSReg.tag RSReg.t1)
        (by change u0.regs RSReg.tag = u0.regs RSReg.t1; rw [h0tag, h0t1, hr]))).mono (by omega),
      hyo.trans (strRank_all_zero hS1 hi).symm, hyb, hya1, hya2, hym⟩
  · rw [hr] at hSubFit hSubAt
    obtain ⟨_, hbits_fit, hwBlk, _, hwB, hwN, hwS1, _, _⟩ := hSubFit
    have hp1 : ∃ u1, ExecWithin w (open RSReg in (ram[t1 ← #1] : Code .standard 58)) u0 u1 1 ∧
        u1.regs RSReg.base = addr ∧ u1.regs RSReg.arg1 = c ∧ u1.regs RSReg.arg2 = i ∧
        u1.regs RSReg.tag = 1 ∧ u1.regs RSReg.t1 = 1 ∧ u1.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf1]
      wram_simp [h0b, h0a1, h0a2, h0tag, hr, h0m]
    rcases hp1 with ⟨u1, hu1, h1b, h1a1, h1a2, h1tag, h1t1, h1m⟩
    have hpre : ∃ u2, ExecWithin w (open RSReg in (ram[
        t1 ← #1; r1Base ← base + t1; r1Arg1 ← arg1; r1Arg2 ← arg2] : Code .standard 58))
        u1 u2 4 ∧ u2.regs RSReg.base = addr ∧ u2.regs RSReg.arg1 = c ∧ u2.regs RSReg.arg2 = i ∧
        u2.regs RSReg.r1Base = addr + 1 ∧ u2.regs RSReg.r1Arg1 = c ∧ u2.regs RSReg.r1Arg2 = i ∧
        u2.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h1b, h1a1, h1a2, hf1, hfa1]
      wram_simp [h1b, h1a1, h1a2, h1m]
    rcases hpre with ⟨u2, hu2, h2b, h2a1, h2a2, h2rb, h2ra1, h2ra2, h2m⟩
    rcases r1RankCode_exec hA2 hS hw5 hbits_fit hwBlk hwB hwN hwS1 hc hi (h2m ▸ hSubAt)
        (x := u2.comap rsR1Map) h2rb h2ra1 h2ra2 with ⟨w3, hw3, hw3o, _, _, _, hw3m⟩
    rcases rs_finish_sub rsR1Map_inj (fun _ ↦ by dsimp [rsR1Map]; omega) hw3 hw3o hw3m with
      ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    rw [h2b] at hyb; rw [h2a1] at hya1; rw [h2a2] at hya2; rw [h2m] at hym
    exact ⟨y, (rs_wrap_branch1 hu0 hu1 (hu2.seq hy) (h0tag.trans hr) h0t1 h1tag h1t1).mono
      (by omega), hyo, hyb, hya1, hya2, hym⟩
  · rw [hr] at hSubFit hSubAt
    have hh129 : r2Height A S.length ≤ 129 := r2Height_le_129 hAle
    have hp1 : ∃ u1, ExecWithin w (open RSReg in (ram[t1 ← #1] : Code .standard 58)) u0 u1 1 ∧
        u1.regs RSReg.base = addr ∧ u1.regs RSReg.arg1 = c ∧ u1.regs RSReg.arg2 = i ∧
        u1.regs RSReg.tag = 2 ∧ u1.regs RSReg.t1 = 1 ∧ u1.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf1]
      wram_simp [h0b, h0a1, h0a2, h0tag, hr, h0m]
    rcases hp1 with ⟨u1, hu1, h1b, h1a1, h1a2, h1tag, h1t1, h1m⟩
    have hp2 : ∃ u2, ExecWithin w (open RSReg in (ram[t1 ← #2] : Code .standard 58)) u1 u2 1 ∧
        u2.regs RSReg.base = addr ∧ u2.regs RSReg.arg1 = c ∧ u2.regs RSReg.arg2 = i ∧
        u2.regs RSReg.tag = 2 ∧ u2.regs RSReg.t1 = 2 ∧ u2.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf2]
      wram_simp [h1b, h1a1, h1a2, h1tag, h1m]
    rcases hp2 with ⟨u2, hu2, h2b, h2a1, h2a2, h2tag, h2t1, h2m⟩
    have hpre : ∃ u3, ExecWithin w (open RSReg in (ram[
        t1 ← #1; r2Base ← base + t1; r2Arg1 ← arg1; r2Arg2 ← arg2] : Code .standard 58))
        u2 u3 4 ∧ u3.regs RSReg.base = addr ∧ u3.regs RSReg.arg1 = c ∧ u3.regs RSReg.arg2 = i ∧
        u3.regs RSReg.r2Base = addr + 1 ∧ u3.regs RSReg.r2Arg1 = c ∧ u3.regs RSReg.r2Arg2 = i ∧
        u3.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h2b, h2a1, h2a2, hf1, hfa1]
      wram_simp [h2b, h2a1, h2a2, h2m]
    rcases hpre with ⟨u3, hu3, h3b, h3a1, h3a2, h3rb, h3ra1, h3ra2, h3m⟩
    rcases r2RankCode_exec hA2 hS hSubFit hc hi (h3m ▸ hSubAt)
        (x := u3.comap rsR2Map) h3rb h3ra1 h3ra2 with ⟨w4, hw4, hw4o, _, _, _, hw4m⟩
    rcases rs_finish_sub rsR2Map_inj (fun _ ↦ by dsimp [rsR2Map]; omega) hw4 hw4o hw4m with
      ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    rw [h3b] at hyb; rw [h3a1] at hya1; rw [h3a2] at hya2; rw [h3m] at hym
    exact ⟨y, (rs_wrap_branch2 hu0 hu1 hu2 (hu3.seq hy) (h0tag.trans hr) h0t1
      h1tag h1t1 h2tag h2t1).mono (by omega), hyo, hyb, hya1, hya2, hym⟩
  · rw [hr] at hSubFit hSubAt
    have hp1 : ∃ u1, ExecWithin w (open RSReg in (ram[t1 ← #1] : Code .standard 58)) u0 u1 1 ∧
        u1.regs RSReg.base = addr ∧ u1.regs RSReg.arg1 = c ∧ u1.regs RSReg.arg2 = i ∧
        u1.regs RSReg.tag = 3 ∧ u1.regs RSReg.t1 = 1 ∧ u1.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf1]
      wram_simp [h0b, h0a1, h0a2, h0tag, hr, h0m]
    rcases hp1 with ⟨u1, hu1, h1b, h1a1, h1a2, h1tag, h1t1, h1m⟩
    have hp2 : ∃ u2, ExecWithin w (open RSReg in (ram[t1 ← #2] : Code .standard 58)) u1 u2 1 ∧
        u2.regs RSReg.base = addr ∧ u2.regs RSReg.arg1 = c ∧ u2.regs RSReg.arg2 = i ∧
        u2.regs RSReg.tag = 3 ∧ u2.regs RSReg.t1 = 2 ∧ u2.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [hf2]
      wram_simp [h1b, h1a1, h1a2, h1tag, h1m]
    rcases hp2 with ⟨u2, hu2, h2b, h2a1, h2a2, h2tag, h2t1, h2m⟩
    have hpre : ∃ u3, ExecWithin w (open RSReg in (ram[
        t1 ← #1; r3Base ← base + t1; r3Arg1 ← arg1; r3Arg2 ← arg2] : Code .standard 58))
        u2 u3 4 ∧ u3.regs RSReg.base = addr ∧ u3.regs RSReg.arg1 = c ∧ u3.regs RSReg.arg2 = i ∧
        u3.regs RSReg.r3Base = addr + 1 ∧ u3.regs RSReg.r3Arg1 = c ∧ u3.regs RSReg.r3Arg2 = i ∧
        u3.mem = x.mem := by
      refine WP.exists_execWithin ?_; wram_exec [h2b, h2a1, h2a2, hf1, hfa1]
      wram_simp [h2b, h2a1, h2a2, h2m]
    rcases hpre with ⟨u3, hu3, h3b, h3a1, h3a2, h3rb, h3ra1, h3ra2, h3m⟩
    rcases r3RankCode_exec hA2 hSubFit hc hi (h3m ▸ hSubAt)
        (x := u3.comap rsR3Map) h3rb h3ra1 h3ra2 with ⟨w4, hw4, hw4o, _, _, _, hw4m⟩
    rcases rs_finish_sub rsR3Map_inj (fun _ ↦ by dsimp [rsR3Map]; omega) hw4 hw4o hw4m with
      ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
    rw [h3b] at hyb; rw [h3a1] at hya1; rw [h3a2] at hya2; rw [h3m] at hym
    exact ⟨y, (rs_wrap_branch3 hu0 hu1 hu2 (hu3.seq hy) (h0tag.trans hr) h0t1
      h1tag h1t1 h2tag h2t1).mono (by omega), hyo, hyb, hya1, hya2, hym⟩

end Papers.arxiv_2311_02427
