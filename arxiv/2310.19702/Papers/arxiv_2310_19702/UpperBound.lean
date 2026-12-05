module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "Rank and Select on Degenerate Strings", arXiv:2310.19702,
   https://arxiv.org/abs/2310.19702. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19702.ReductionMath
public import Papers.arxiv_2310_19702.SuccinctBitvectorWordRAM
public import Papers.arxiv_2310_19702.SuccinctBitvectorAsymptotics
public import Papers.arxiv_2310_19702.LowerBound
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 1: General Upper-Bound Reductions on `Cslib.WordRAM`

This module formalizes Theorem 1 (`thm:general_upper_bound`, `main.tex:78–84`) and Section 3
(`main.tex:108–122`) of Philip Bille, Inge Li Gørtz, and Tord Stordalen, *"Rank and Select on
Degenerate Strings"* (`arXiv:2310.19702`) directly on the bounded-word `Cslib.WordRAM` model:

* **`theorem_1_i`**: For any degenerate string `X` with `n₀ = 0`, composing any `WordRAMRankSelect`
  structure `𝒟` on `S = red1String X ord` (length `N`, alphabet `σ`) with our concrete
  Jacobson–Clark succinct bitvector `𝒱` on `R = red1Bitvec X` (length `N + 1`) yields a
  `WordRAMSubsetRankSelect X w base` structure using
  `𝒟.spaceBits + bvTotalBits (N + 1) w ≤ 𝒟.spaceBits + N + (1 + bvAuxBits (N + 1) w)` bits,
  `𝒟.rankTime + red1RankOverhead` instructions for `subset-rank`, and
  `𝒟.selectTime + red1SelectOverhead` instructions for `subset-select`.
* **`theorem_1_ii`**: For any degenerate string `X` (in particular `n₀ > 0`), applying
  `theorem_1_i` to `red2Degenerate X` (size `N' = N + n₀`, alphabet `σ' = σ + 1`) solves
  subset rank-select on `X` in the bounds of (i) with `(N', σ')`.
* **`theorem_1_iii`**: For any degenerate string `X` (in particular `n₀ > 0`), composing
  `theorem_1_i` on `red3Compact X` (size `N`, alphabet `σ`) with any `WordRAMBitRank1Select0`
  structure `ℬ` on the empty-set indicator `E = red3EmptyBitvec X` (length `n`, `n₀` ones)
  adds exactly `ℬ.spaceBits` bits, `ℬ.rank1Time + O(1)` `subset-rank` time, and
  `ℬ.select0Time + O(1)` `subset-select` time.
* **Asymptotic overhead theorems (`theorem_1_overhead_isLittleO`)**: proves that under any
  logarithmic word-size schedule `w(N) = O(log N)`, the extra space `1 + bvAuxBits (N + 1) (w N)`
  above `𝒟.spaceBits + N` is `o(N)`.
* **Concrete non-vacuity witnesses (`tableRankSelect`, `theorem_1_i_nonvacuous`,
  `theorem_1_ii_iii_nonvacuous`, `wordRAM_lower_bound_families_nonvacuous`)**:
  unconditional inhabitants on non-degenerate `Cslib.WordRAM` instances (including Figure 1's
  `fig1String` and an `n₀ = 2 > 0` string).
-/

public section

namespace Papers.arxiv_2310_19702

open Cslib.WordRAM Filter Asymptotics

/-! ## Disjoint Memory Composition & Standard-Basis Execution Helpers -/

/-- Combine two disjoint contiguous memory regions `[base₁, base₂)` and `[base₂, base₂ + w₂)`. -/
@[expose] def composeMem (base₂ : ℕ) (m₁ m₂ : ℕ → ℕ) : ℕ → ℕ :=
  fun a ↦ if a < base₂ then m₁ a else m₂ a

private theorem composeMem_left {base₁ w₁ : ℕ} {m₁ m₂ : ℕ → ℕ} {a : ℕ}
    (ha : a < base₁ + w₁) : composeMem (base₁ + w₁) m₁ m₂ a = m₁ a := by
  simp only [composeMem, ha, ↓reduceIte]

private theorem composeMem_right {base₁ w₁ : ℕ} {m₁ m₂ : ℕ → ℕ} {a : ℕ}
    (ha : base₁ + w₁ ≤ a) : composeMem (base₁ + w₁) m₁ m₂ a = m₂ a := by
  have hnot : ¬ a < base₁ + w₁ := by omega
  simp only [composeMem, hnot, ↓reduceIte]

private theorem composeMem_bounded {w base₁ w₁ w₂ : ℕ} {m₁ m₂ : ℕ → ℕ}
    (h₁ : ∀ a, base₁ ≤ a → a < base₁ + w₁ → Fits w (m₁ a))
    (h₂ : ∀ a, base₁ + w₁ ≤ a → a < base₁ + w₁ + w₂ → Fits w (m₂ a)) :
    ∀ a, base₁ ≤ a → a < base₁ + (w₁ + w₂) → Fits w (composeMem (base₁ + w₁) m₁ m₂ a) := by
  intro a hlo hhi
  by_cases hlt : a < base₁ + w₁
  · rw [composeMem_left hlt]; exact h₁ a hlo hlt
  · rw [composeMem_right (by omega)]; exact h₂ a (by omega) (by omega)

/-- Helper: execute a single `Code .standard` binary operation. -/
private theorem stdBin_exec {w r : ℕ} {f : BinOp} {d a b : Fin r} {x : Data r}
    (hfit : Fits w (f.eval (x.regs a) (x.regs b))) :
    ExecWithin w (.op (.bin f d a b) : Code .standard r) x
      (x.set d (f.eval (x.regs a) (x.regs b))) 1 :=
  ExecWithin.bin hfit

/-- Helper: if a `Data rTot` agrees on `f` with `queryData hr a0 a1 base M`, then any `ExecWithin`
of `code` lifts via `code.rename f` preserving all registers outside `Set.range f` and memory. -/
private theorem execWithin_rename_query {w r rTot T a0 a1 base : ℕ} {hr : 3 ≤ r}
    {f : Fin r → Fin rTot} (hf : Function.Injective f)
    {code : Code .standard r} {x : Data rTot} {y : Data r} {M : ℕ → ℕ}
    (hcomap : x.comap f = queryData hr a0 a1 base M)
    (hex : ExecWithin w code (queryData hr a0 a1 base M) y T) :
    ExecWithin w (code.rename f) x (y.extend f x) T ∧
    (y.extend f x).mem = y.mem ∧
    (∀ k : Fin r, (y.extend f x).regs (f k) = y.regs k) ∧
    (∀ j : Fin rTot, j ∉ Set.range f → (y.extend f x).regs j = x.regs j) := by
  have hren : ExecWithin w (code.rename f) x (y.extend f x) T := by
    apply ExecWithin.rename hf
    rwa [hcomap]
  refine ⟨hren, rfl, fun k ↦ ?_, fun j hj ↦ Function.extend_apply' y.regs x.regs j hj⟩
  have := congrArg (fun d ↦ d.regs k) (Data.comap_extend hf y x)
  simpa [Data.comap_regs] using this

/-! ## Theorem 1(i): Reduction for `n₀ = 0` (`main.tex:79–80`, Section 3.1 `main.tex:112–115`) -/

/-- Universal constant `subset-rank` overhead of Reduction (i) (`bvSelectTime + 9 = 389`). -/
@[expose] def red1RankOverhead : ℕ := bvSelectTime + 9

/-- Universal constant `subset-select` overhead of Reduction (i) (`bvRank1Time + 7 = 197`). -/
@[expose] def red1SelectOverhead : ℕ := bvRank1Time + 7

/-- Register map placing `D`'s registers at `[5, 5 + rD)` inside `Fin (5 + rD + rV)`. -/
private def regMapLeft (rD rV : ℕ) : Fin rD → Fin (5 + rD + rV) :=
  fun k ↦ ⟨5 + k.val, by omega⟩

/-- Register map placing `V`'s registers at `[5 + rD, 5 + rD + rV)` inside `Fin (5 + rD + rV)`. -/
private def regMapRight (rD rV : ℕ) : Fin rV → Fin (5 + rD + rV) :=
  fun k ↦ ⟨5 + rD + k.val, by omega⟩

private theorem regMapLeft_inj (rD rV : ℕ) : Function.Injective (regMapLeft rD rV) := by
  intro a b h; exact Fin.ext (by have := congrArg Fin.val h; simp [regMapLeft] at this; omega)

private theorem regMapRight_inj (rD rV : ℕ) : Function.Injective (regMapRight rD rV) := by
  intro a b h; exact Fin.ext (by have := congrArg Fin.val h; simp [regMapRight] at this; omega)

private theorem regMapLeft_ne {r₁ r₂ : ℕ} {a b : Fin r₁} (h : a.val ≠ b.val) :
    regMapLeft r₁ r₂ a ≠ regMapLeft r₁ r₂ b :=
  fun heq ↦ h (congrArg Fin.val (regMapLeft_inj r₁ r₂ heq))

private theorem regMapRight_ne {r₁ r₂ : ℕ} {a b : Fin r₂} (h : a.val ≠ b.val) :
    regMapRight r₁ r₂ a ≠ regMapRight r₁ r₂ b :=
  fun heq ↦ h (congrArg Fin.val (regMapRight_inj r₁ r₂ heq))

private theorem regMapLeft_ne_of_lt5 {r₁ r₂ : ℕ} (a : Fin r₁) {j : Fin (5 + r₁ + r₂)}
    (hj : j.val < 5) : regMapLeft r₁ r₂ a ≠ j := by
  intro h; have := congrArg Fin.val h; simp [regMapLeft] at this; omega

private theorem regMapRight_ne_of_lt5 {r₁ r₂ : ℕ} (a : Fin r₂) {j : Fin (5 + r₁ + r₂)}
    (hj : j.val < 5) : regMapRight r₁ r₂ a ≠ j := by
  intro h; have := congrArg Fin.val h; simp [regMapRight] at this; omega

private theorem regMapLeft_ne_regMapRight {r₁ r₂ : ℕ} (a : Fin r₁) (b : Fin r₂) :
    regMapLeft r₁ r₂ a ≠ regMapRight r₁ r₂ b := by
  intro h; have := congrArg Fin.val h; simp [regMapLeft, regMapRight] at this; omega

private theorem notMem_range_regMapLeft_of_lt5 {r₁ r₂ : ℕ} {j : Fin (5 + r₁ + r₂)}
    (hj : j.val < 5) : j ∉ Set.range (regMapLeft r₁ r₂) :=
  fun ⟨a, ha⟩ ↦ regMapLeft_ne_of_lt5 a hj ha

private theorem notMem_range_regMapRight_of_lt {r₁ r₂ : ℕ} {j : Fin (5 + r₁ + r₂)}
    (hj : j.val < 5 + r₁) : j ∉ Set.range (regMapRight r₁ r₂) := by
  rintro ⟨a, ha⟩; have := congrArg Fin.val ha; simp [regMapRight] at this; omega

private theorem notMem_range_regMapLeft_of_right {r₁ r₂ : ℕ} (b : Fin r₂) :
    regMapRight r₁ r₂ b ∉ Set.range (regMapLeft r₁ r₂) :=
  fun ⟨a, ha⟩ ↦ regMapLeft_ne_regMapRight a b ha

private theorem comap_eq_queryData {r rTot a0 a1 base : ℕ} (hr : 3 ≤ r)
    {f : Fin r → Fin rTot} {x : Data rTot} {M : ℕ → ℕ}
    (h0 : x.regs (f ⟨0, by omega⟩) = a0)
    (h1 : x.regs (f ⟨1, by omega⟩) = a1)
    (h2 : x.regs (f ⟨2, by omega⟩) = base)
    (h3 : ∀ t : Fin r, 3 ≤ t.val → x.regs (f t) = 0)
    (hm : x.mem = M) :
    x.comap f = queryData hr a0 a1 base M := by
  apply Data.ext
  · funext t
    rw [Data.comap_regs]
    by_cases ht0 : t.val = 0
    · rw [show t = ⟨0, by omega⟩ from Fin.ext ht0, queryData_regs_zero, h0]
    · by_cases ht1 : t.val = 1
      · rw [show t = ⟨1, by omega⟩ from Fin.ext ht1, queryData_regs_one, h1]
      · by_cases ht2 : t.val = 2
        · rw [show t = ⟨2, by omega⟩ from Fin.ext ht2, queryData_regs_two, h2]
        · rw [queryData_regs_of_three_le hr a0 a1 base M (by omega)]; exact h3 t (by omega)
  · exact hm

/-- Composite Word-RAM `subset-rank` program for Reduction (i) (`main.tex:114`):
computes `k = select_R(i + 1, 1)` via `V`, then returns `rank_S(k - 1, c)` via `D`. -/
def red1RankCode {rD rV : ℕ} (hrD : 3 ≤ rD) (hrV : 3 ≤ rV) (dWords : ℕ)
    (dRank : Code .standard rD) (vSel1 : Code .standard rV) :
    Code .standard (5 + rD + rV) :=
  let fD := regMapLeft rD rV
  let fV := regMapRight rD rV
  let r0 : Fin (5 + rD + rV) := ⟨0, by omega⟩
  let r1 : Fin (5 + rD + rV) := ⟨1, by omega⟩
  let r2 : Fin (5 + rD + rV) := ⟨2, by omega⟩
  let r3 : Fin (5 + rD + rV) := ⟨3, by omega⟩
  .seq (.op (.const r3 1))
  (.seq (.op (.bin .add (fV ⟨0, by omega⟩) r0 r3))
  (.seq (.op (.const r3 dWords))
  (.seq (.op (.bin .add (fV ⟨2, by omega⟩) r2 r3))
  (.seq (vSel1.rename fV)
  (.seq (.op (.const r3 1))
  (.seq (.op (.bin .sub (fD ⟨0, by omega⟩) (fV ⟨0, by omega⟩) r3))
  (.seq (.op (.copy (fD ⟨1, by omega⟩) r1))
  (.seq (.op (.copy (fD ⟨2, by omega⟩) r2))
  (.seq (dRank.rename fD)
        (.op (.copy r0 (fD ⟨0, by omega⟩))))))))))))

/-- Composite Word-RAM `subset-select` program for Reduction (i) (`main.tex:114`):
computes `k = select_S(i, c)` via `D`, then returns `rank_R(k, 1)` via `V`. -/
def red1SelectCode {rD rV : ℕ} (hrD : 3 ≤ rD) (hrV : 3 ≤ rV) (dWords : ℕ)
    (dSel : Code .standard rD) (vRank1 : Code .standard rV) :
    Code .standard (5 + rD + rV) :=
  let fD := regMapLeft rD rV
  let fV := regMapRight rD rV
  let r0 : Fin (5 + rD + rV) := ⟨0, by omega⟩
  let r1 : Fin (5 + rD + rV) := ⟨1, by omega⟩
  let r2 : Fin (5 + rD + rV) := ⟨2, by omega⟩
  let r3 : Fin (5 + rD + rV) := ⟨3, by omega⟩
  .seq (.op (.copy (fD ⟨0, by omega⟩) r0))
  (.seq (.op (.copy (fD ⟨1, by omega⟩) r1))
  (.seq (.op (.copy (fD ⟨2, by omega⟩) r2))
  (.seq (dSel.rename fD)
  (.seq (.op (.copy (fV ⟨0, by omega⟩) (fD ⟨0, by omega⟩)))
  (.seq (.op (.const r3 dWords))
  (.seq (.op (.bin .add (fV ⟨2, by omega⟩) r2 r3))
  (.seq (vRank1.rename fV)
        (.op (.copy r0 (fV ⟨0, by omega⟩))))))))))

/-- **Theorem 1(i) (`thm:general_upper_bound`, `main.tex:79–80`)**:
for any degenerate string `X` of length `n`, size `N`, and `n₀ = 0` empty sets over `Fin σ`,
given any `WordRAMRankSelect` structure `D` for `red1String X ord` at `[base, base + D.words)`
and `BVWordFits (X.size + 1) w (base + D.words)`, combining `D` with `jacobsonClarkBitvector`
produces a `WordRAMSubsetRankSelect X w base` structure with:
* `spaceBits = D.spaceBits + bvTotalBits (X.size + 1) w`,
  which is at most `D.spaceBits + X.size + (1 + bvAuxBits (X.size + 1) w)`,
* `rankTime = D.rankTime + red1RankOverhead` (`= D.rankTime + O(1)`),
* `selectTime = D.selectTime + red1SelectOverhead` (`= D.selectTime + O(1)`). -/
def theorem_1_i {n σ w base : ℕ} (X : DegenerateString n σ) (h0 : X.emptyCount = 0)
    (ord : SetOrder X)
    (D : WordRAMRankSelect (red1String X ord) w base)
    (hV : BVWordFits (X.size + 1) w (base + D.words)) :
    WordRAMSubsetRankSelect X w base := by
  let V := jacobsonClarkBitvector (red1Bitvec X) hV
  have hDr : 3 ≤ D.regs := D.three_le_regs
  have hVr : 3 ≤ V.regs := V.three_le_regs
  let rTot := 5 + D.regs + V.regs
  have hrTot : 3 ≤ rTot := by omega
  let fD := regMapLeft D.regs V.regs
  let fV := regMapRight D.regs V.regs
  have hfD := regMapLeft_inj D.regs V.regs
  have hfV := regMapRight_inj D.regs V.regs
  have hP := bvParams_bounds (X.size + 1)
  have hw : 0 < w := by have := hV.L_lt_w; omega
  have hfit1 : Fits w 1 := Fits.mono (show Fits 1 1 by decide) hw
  have hfit_N1 : Fits w (X.size + 1) :=
    hP.2.1.trans (Nat.pow_lt_pow_right one_lt_two (by have := hV.L_lt_w; omega))
  have hfit_dWords : Fits w D.words := hV.arena_fits.of_le (by omega)
  have hfit_baseV : Fits w (base + D.words) := hV.arena_fits.of_le (by omega)
  have hn_le : n ≤ X.size := len_le_size_of_emptyCount_zero h0
  refine
    { words := D.words + V.words
      mem := composeMem (base + D.words) D.mem V.mem
      mem_bounded := composeMem_bounded D.mem_bounded V.mem_bounded
      regs := rTot
      three_le_regs := hrTot
      rankCode := red1RankCode D.three_le_regs V.three_le_regs D.words D.rankCode V.select1Code
      rankTime := D.rankTime + red1RankOverhead
      selectCode := red1SelectCode D.three_le_regs V.three_le_regs D.words D.selectCode V.rank1Code
      selectTime := D.selectTime + red1SelectOverhead
      rank_exec := ?_
      select_exec := ?_ }
  · -- `subset-rank` execution proof:
    intro M hMb hM i c hi
    have hMD : ∀ a, base ≤ a → a < base + D.words → M a = D.mem a := fun a h1 h2 ↦ by
      rw [hM a h1 (by omega), composeMem_left h2]
    have hMV : ∀ a, base + D.words ≤ a → a < base + D.words + V.words → M a = V.mem a :=
      fun a h1 h2 ↦ by
        rw [hM a (by omega) (by omega), composeMem_right h1]
    set x0 := queryData hrTot i c.val base M
    let r0 : Fin rTot := ⟨0, by omega⟩
    let r1 : Fin rTot := ⟨1, by omega⟩
    let r2 : Fin rTot := ⟨2, by omega⟩
    let r3 : Fin rTot := ⟨3, by omega⟩
    have hx0_r0 : x0.regs r0 = i := rfl
    have hx0_r1 : x0.regs r1 = c.val := rfl
    have hx0_r2 : x0.regs r2 = base := rfl
    have h03 : r0 ≠ r3 := fun h ↦ by have := congrArg Fin.val h; simp [r0, r3] at this
    have h13 : r1 ≠ r3 := fun h ↦ by have := congrArg Fin.val h; simp [r1, r3] at this
    have h23 : r2 ≠ r3 := fun h ↦ by have := congrArg Fin.val h; simp [r2, r3] at this
    have he1 : ExecWithin (B := .standard) w (.op (.const r3 1)) x0 (x0.set r3 1) 1 :=
      ExecWithin.const hfit1
    set x1 := x0.set r3 1
    have hfit_i1 : Fits w (i + 1) := hfit_N1.of_le (by omega)
    have hx1_r0 : x1.regs r0 = i := by rw [Data.set_regs_of_ne h03, hx0_r0]
    have hx1_r3 : x1.regs r3 = 1 := Data.set_regs_self _ _ _
    have he2 : ExecWithin w (.op (.bin .add (fV ⟨0, by omega⟩) r0 r3)) x1
        (x1.set (fV ⟨0, by omega⟩) (i + 1)) 1 := by
      have := stdBin_exec (w := w) (f := .add) (d := fV ⟨0, by omega⟩) (a := r0) (b := r3) (x := x1)
        (by simpa [hx1_r0, hx1_r3, BinOp.eval] using hfit_i1)
      simpa [hx1_r0, hx1_r3, BinOp.eval] using this
    set x2 := x1.set (fV ⟨0, by omega⟩) (i + 1)
    have he3 : ExecWithin (B := .standard) w (.op (.const r3 D.words)) x2 (x2.set r3 D.words) 1 :=
      ExecWithin.const hfit_dWords
    set x3 := x2.set r3 D.words
    have hx3_2 : x3.regs r2 = base := by
      rw [Data.set_regs_of_ne h23,
        Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r2])).symm,
        Data.set_regs_of_ne h23, hx0_r2]
    have hx3_3 : x3.regs r3 = D.words := Data.set_regs_self _ _ _
    have he4 : ExecWithin w (.op (.bin .add (fV ⟨2, by omega⟩) r2 r3)) x3
        (x3.set (fV ⟨2, by omega⟩) (base + D.words)) 1 := by
      have := stdBin_exec (w := w) (f := .add) (d := fV ⟨2, by omega⟩) (a := r2) (b := r3) (x := x3)
        (by simpa [hx3_2, hx3_3, BinOp.eval] using hfit_baseV)
      simpa [hx3_2, hx3_3, BinOp.eval] using this
    set x4 := x3.set (fV ⟨2, by omega⟩) (base + D.words)
    have hx4_comapV : x4.comap fV = queryData V.three_le_regs (i + 1) 0 (base + D.words) M := by
      refine comap_eq_queryData V.three_le_regs ?_ ?_ ?_ ?_ rfl
      · rw [Data.set_regs_of_ne (regMapRight_ne (by simp)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])), Data.set_regs_self]
      · rw [Data.set_regs_of_ne (regMapRight_ne (by simp)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])),
          Data.set_regs_of_ne (regMapRight_ne (by simp)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3]))]
        exact queryData_regs_of_three_le _ _ _ _ _ (by simp [regMapRight]; omega)
      · exact Data.set_regs_self _ _ _
      · intro t ht
        rw [Data.set_regs_of_ne (regMapRight_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])),
          Data.set_regs_of_ne (regMapRight_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3]))]
        exact queryData_regs_of_three_le _ _ _ _ _ (by simp [regMapRight]; omega)
    have htotR := bitRank_red1Bitvec_total h0
    obtain ⟨yV, hyV_exec, hyV_mem, hyV_out⟩ :=
      V.select1_exec M hMb hMV (i + 1) (by omega) (by omega)
    obtain ⟨he5, hx5_mem, hx5_inV, hx5_outV⟩ := execWithin_rename_query hfV hx4_comapV hyV_exec
    set x5 := yV.extend fV x4
    set k := bitSelect (red1Bitvec X) (i + 1) true
    have hk_eq : k = prefixSum X i + 1 := bitSelect_red1Bitvec h0 hi
    have hk_sub_le : k - 1 ≤ X.size := by
      rw [hk_eq, Nat.add_sub_cancel]; exact prefixSum_le_size X hi
    have he6 : ExecWithin (B := .standard) w (.op (.const r3 1)) x5 (x5.set r3 1) 1 :=
      ExecWithin.const hfit1
    set x6 := x5.set r3 1
    have he7 : ExecWithin w (.op (.bin .sub (fD ⟨0, by omega⟩) (fV ⟨0, by omega⟩) r3)) x6
        (x6.set (fD ⟨0, by omega⟩) (k - 1)) 1 := by
      have hx6_v0 : x6.regs (fV ⟨0, by omega⟩) = k := by
        rw [Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])), hx5_inV, hyV_out]
      have hx6_3 : x6.regs r3 = 1 := Data.set_regs_self _ _ _
      have := stdBin_exec (w := w) (f := .sub) (d := fD ⟨0, by omega⟩)
        (a := fV ⟨0, by omega⟩) (b := r3) (x := x6)
        (by simpa [hx6_v0, hx6_3, BinOp.eval] using hfit_N1.of_le (by omega))
      simpa [hx6_v0, hx6_3, BinOp.eval] using this
    set x7 := x6.set (fD ⟨0, by omega⟩) (k - 1)
    have hx7_r1 : x7.regs r1 = c.val := by
      rw [Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r1])).symm,
        Data.set_regs_of_ne h13,
        hx5_outV r1 (notMem_range_regMapRight_of_lt (by simp [r1]; omega)),
        Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r1])).symm,
        Data.set_regs_of_ne h13,
        Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r1])).symm,
        Data.set_regs_of_ne h13, hx0_r1]
    have hx7_r2 : x7.regs r2 = base := by
      rw [Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r2])).symm,
        Data.set_regs_of_ne h23,
        hx5_outV r2 (notMem_range_regMapRight_of_lt (by simp [r2]; omega)),
        Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r2])).symm, hx3_2]
    have he8 : ExecWithin (B := .standard) w (.op (.copy (fD ⟨1, by omega⟩) r1)) x7
        (x7.set (fD ⟨1, by omega⟩) c.val) 1 := by
      simpa [hx7_r1] using ExecWithin.copy (B := .standard) (w := w)
        (d := fD ⟨1, by omega⟩) (s := r1) (x := x7)
    set x8 := x7.set (fD ⟨1, by omega⟩) c.val
    have hx8_r2 : x8.regs r2 = base := by
      rw [Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r2])).symm, hx7_r2]
    have he9 : ExecWithin (B := .standard) w (.op (.copy (fD ⟨2, by omega⟩) r2)) x8
        (x8.set (fD ⟨2, by omega⟩) base) 1 := by
      simpa [hx8_r2] using ExecWithin.copy (B := .standard) (w := w)
        (d := fD ⟨2, by omega⟩) (s := r2) (x := x8)
    set x9 := x8.set (fD ⟨2, by omega⟩) base
    have hx9_mem : x9.mem = M := by change x5.mem = M; rw [hx5_mem, hyV_mem]
    have hx9_comapD : x9.comap fD = queryData D.three_le_regs (k - 1) c.val base M := by
      refine comap_eq_queryData D.three_le_regs ?_ ?_ ?_ ?_ hx9_mem
      · rw [Data.set_regs_of_ne (regMapLeft_ne (by simp)),
          Data.set_regs_of_ne (regMapLeft_ne (by simp)), Data.set_regs_self]
      · rw [Data.set_regs_of_ne (regMapLeft_ne (by simp)), Data.set_regs_self]
      · exact Data.set_regs_self _ _ _
      · intro t ht
        rw [Data.set_regs_of_ne (regMapLeft_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapLeft_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapLeft_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r3])),
          hx5_outV (fD t) (notMem_range_regMapRight_of_lt (by simp [fD, regMapLeft])),
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _),
          Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r3])),
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _),
          Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r3]))]
        exact queryData_regs_of_three_le _ _ _ _ _ (by simp [regMapLeft]; omega)
    obtain ⟨yD, hyD_exec, hyD_mem, hyD_out⟩ := D.rank_exec M hMb hMD (k - 1) c hk_sub_le
    obtain ⟨he10, hx10_mem, hx10_inD, _⟩ := execWithin_rename_query hfD hx9_comapD hyD_exec
    set x10 := yD.extend fD x9
    have he11 : ExecWithin (B := .standard) w (.op (.copy r0 (fD ⟨0, by omega⟩))) x10
        (x10.set r0 (x10.regs (fD ⟨0, by omega⟩))) 1 := ExecWithin.copy
    refine ⟨x10.set r0 (x10.regs (fD ⟨0, by omega⟩)), ?_, ?_, ?_⟩
    · exact (he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq (he7.seq (he8.seq
        (he9.seq (he10.seq he11)))))))))).mono (by
          have hVs : V.select1Time = bvSelectTime :=
            jacobsonClarkBitvector_select1Time (red1Bitvec X) hV
          unfold red1RankOverhead
          omega)
    · change x10.mem = M; rw [hx10_mem, hyD_mem]
    · change (x10.set r0 (x10.regs (fD ⟨0, by omega⟩))).regs r0 = _
      rw [Data.set_regs_self, hx10_inD, hyD_out]
      exact (red1_subsetRank_eq h0 ord hi c).symm
  · -- `subset-select` execution proof:
    intro M hMb hM i c hi1 hi2
    have hMD : ∀ a, base ≤ a → a < base + D.words → M a = D.mem a := fun a h1 h2 ↦ by
      rw [hM a h1 (by omega), composeMem_left h2]
    have hMV : ∀ a, base + D.words ≤ a → a < base + D.words + V.words → M a = V.mem a :=
      fun a h1 h2 ↦ by
        rw [hM a (by omega) (by omega), composeMem_right h1]
    set x0 := queryData hrTot i c.val base M
    let r0 : Fin rTot := ⟨0, by omega⟩
    let r1 : Fin rTot := ⟨1, by omega⟩
    let r2 : Fin rTot := ⟨2, by omega⟩
    let r3 : Fin rTot := ⟨3, by omega⟩
    have hx0_r1 : x0.regs r1 = c.val := rfl
    have hx0_r2 : x0.regs r2 = base := rfl
    have h23 : r2 ≠ r3 := fun h ↦ by have := congrArg Fin.val h; simp [r2, r3] at this
    have he1 : ExecWithin (B := .standard) w (.op (.copy (fD ⟨0, by omega⟩) r0)) x0
        (x0.set (fD ⟨0, by omega⟩) i) 1 :=
      ExecWithin.copy
    set x1 := x0.set (fD ⟨0, by omega⟩) i
    have hx1_r1 : x1.regs r1 = c.val := by
      rw [Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r1])).symm, hx0_r1]
    have he2 : ExecWithin (B := .standard) w (.op (.copy (fD ⟨1, by omega⟩) r1)) x1
        (x1.set (fD ⟨1, by omega⟩) c.val) 1 := by
      simpa [hx1_r1] using ExecWithin.copy (B := .standard) (w := w)
        (d := fD ⟨1, by omega⟩) (s := r1) (x := x1)
    set x2 := x1.set (fD ⟨1, by omega⟩) c.val
    have hx2_r2 : x2.regs r2 = base := by
      rw [Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r2])).symm,
        Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r2])).symm, hx0_r2]
    have he3 : ExecWithin (B := .standard) w (.op (.copy (fD ⟨2, by omega⟩) r2)) x2
        (x2.set (fD ⟨2, by omega⟩) base) 1 := by
      simpa [hx2_r2] using ExecWithin.copy (B := .standard) (w := w)
        (d := fD ⟨2, by omega⟩) (s := r2) (x := x2)
    set x3 := x2.set (fD ⟨2, by omega⟩) base
    have hx3_comapD : x3.comap fD = queryData D.three_le_regs i c.val base M := by
      refine comap_eq_queryData D.three_le_regs ?_ ?_ ?_ ?_ rfl
      · rw [Data.set_regs_of_ne (regMapLeft_ne (by simp)),
          Data.set_regs_of_ne (regMapLeft_ne (by simp)), Data.set_regs_self]
      · rw [Data.set_regs_of_ne (regMapLeft_ne (by simp)), Data.set_regs_self]
      · exact Data.set_regs_self _ _ _
      · intro t ht
        rw [Data.set_regs_of_ne (regMapLeft_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapLeft_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapLeft_ne (by simp; omega))]
        exact queryData_regs_of_three_le _ _ _ _ _ (by simp [regMapLeft]; omega)
    have htotS := strRank_red1String_total X ord c
    obtain ⟨yD, hyD_exec, hyD_mem, hyD_out⟩ := D.select_exec M hMb hMD i c hi1 (by omega)
    obtain ⟨he4, hx4_mem, hx4_inD, hx4_outD⟩ := execWithin_rename_query hfD hx3_comapD hyD_exec
    set x4 := yD.extend fD x3
    set k := strSelect (red1String X ord) i c
    have hk_le : k ≤ X.size + 1 :=
      (strSelect_bounds (red1String X ord) c hi1 (by omega)).2.trans (Nat.le_succ _)
    have hx4_d0 : x4.regs (fD ⟨0, by omega⟩) = k := by rw [hx4_inD, hyD_out]
    have he5 : ExecWithin (B := .standard) w (.op (.copy (fV ⟨0, by omega⟩) (fD ⟨0, by omega⟩))) x4
        (x4.set (fV ⟨0, by omega⟩) k) 1 := by
      simpa [hx4_d0] using ExecWithin.copy (B := .standard) (w := w)
        (d := fV ⟨0, by omega⟩) (s := fD ⟨0, by omega⟩) (x := x4)
    set x5 := x4.set (fV ⟨0, by omega⟩) k
    have he6 : ExecWithin (B := .standard) w (.op (.const r3 D.words)) x5 (x5.set r3 D.words) 1 :=
      ExecWithin.const hfit_dWords
    set x6 := x5.set r3 D.words
    have hx6_r2 : x6.regs r2 = base := by
      rw [Data.set_regs_of_ne h23,
        Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r2])).symm,
        hx4_outD r2 (notMem_range_regMapLeft_of_lt5 (by simp [r2])),
        Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r2])).symm, hx2_r2]
    have he7 : ExecWithin w (.op (.bin .add (fV ⟨2, by omega⟩) r2 r3)) x6
        (x6.set (fV ⟨2, by omega⟩) (base + D.words)) 1 := by
      have hx6_3 : x6.regs r3 = D.words := Data.set_regs_self _ _ _
      have := stdBin_exec (w := w) (f := .add) (d := fV ⟨2, by omega⟩) (a := r2) (b := r3) (x := x6)
        (by simpa [hx6_r2, hx6_3, BinOp.eval] using hfit_baseV)
      simpa [hx6_r2, hx6_3, BinOp.eval] using this
    set x7 := x6.set (fV ⟨2, by omega⟩) (base + D.words)
    have hx7_mem : x7.mem = M := by change x4.mem = M; rw [hx4_mem, hyD_mem]
    have hx7_comapV : x7.comap fV = queryData V.three_le_regs k 0 (base + D.words) M := by
      refine comap_eq_queryData V.three_le_regs ?_ ?_ ?_ ?_ hx7_mem
      · rw [Data.set_regs_of_ne (regMapRight_ne (by simp)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])), Data.set_regs_self]
      · rw [Data.set_regs_of_ne (regMapRight_ne (by simp)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])),
          Data.set_regs_of_ne (regMapRight_ne (by simp)),
          hx4_outD _ (notMem_range_regMapLeft_of_right _),
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _).symm,
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _).symm,
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _).symm]
        exact queryData_regs_of_three_le _ _ _ _ _ (by simp [regMapRight]; omega)
      · exact Data.set_regs_self _ _ _
      · intro t ht
        rw [Data.set_regs_of_ne (regMapRight_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])),
          Data.set_regs_of_ne (regMapRight_ne (by simp; omega)),
          hx4_outD _ (notMem_range_regMapLeft_of_right _),
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _).symm,
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _).symm,
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _).symm]
        exact queryData_regs_of_three_le _ _ _ _ _ (by simp [regMapRight]; omega)
    obtain ⟨yV, hyV_exec, hyV_mem, hyV_out⟩ := V.rank1_exec M hMb hMV k hk_le
    obtain ⟨he8, hx8_mem, hx8_inV, _⟩ := execWithin_rename_query hfV hx7_comapV hyV_exec
    set x8 := yV.extend fV x7
    have he9 : ExecWithin (B := .standard) w (.op (.copy r0 (fV ⟨0, by omega⟩))) x8
        (x8.set r0 (x8.regs (fV ⟨0, by omega⟩))) 1 := ExecWithin.copy
    refine ⟨x8.set r0 (x8.regs (fV ⟨0, by omega⟩)), ?_, ?_, ?_⟩
    · exact (he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq (he7.seq
        (he8.seq he9)))))))).mono (by
          have hVr1 : V.rank1Time = bvRank1Time :=
            jacobsonClarkBitvector_rank1Time (red1Bitvec X) hV
          unfold red1SelectOverhead
          omega)
    · change x8.mem = M; rw [hx8_mem, hyV_mem]
    · change (x8.set r0 (x8.regs (fV ⟨0, by omega⟩))).regs r0 = _
      rw [Data.set_regs_self, hx8_inV, hyV_out]
      exact (red1_subsetSelect_eq h0 ord c hi1 hi2).symm

/-- Exact space and time bounds of `theorem_1_i` (`main.tex:80`). -/
theorem theorem_1_i_bounds {n σ w base : ℕ} (X : DegenerateString n σ) (h0 : X.emptyCount = 0)
    (ord : SetOrder X)
    (D : WordRAMRankSelect (red1String X ord) w base)
    (hV : BVWordFits (X.size + 1) w (base + D.words)) :
    (theorem_1_i X h0 ord D hV).spaceBits ≤
      D.spaceBits + X.size + (1 + bvAuxBits (X.size + 1) w) ∧
    (theorem_1_i X h0 ord D hV).rankTime = D.rankTime + red1RankOverhead ∧
    (theorem_1_i X h0 ord D hV).selectTime = D.selectTime + red1SelectOverhead := by
  refine ⟨?_, rfl, rfl⟩
  change (D.words + (jacobsonClarkBitvector (red1Bitvec X) hV).words) * w ≤ _
  rw [jacobsonClarkBitvector_words, Nat.add_mul]
  have h1 := bvTotalBits_le (X.size + 1) w
  rw [bvTotalBits_eq_mul] at h1
  have hDs : D.spaceBits = D.words * w := rfl
  omega

/-! ## Theorem 1(ii): Reduction for `n₀ > 0` via Fresh Character (`main.tex:82`, `main.tex:116`) -/

/-- **Theorem 1(ii) (`thm:general_upper_bound`, `main.tex:82`)**:
for any degenerate string `X` of length `n`, size `N`, and `n₀` empty sets over `Fin σ`,
replacing empty sets with a fresh symbol yields a `WordRAMSubsetRankSelect X w base` structure
matching Theorem 1(i) with `N' = N + n₀` and `σ' = σ + 1`. -/
def theorem_1_ii {n σ w base : ℕ} (X : DegenerateString n σ)
    (ord : SetOrder (red2Degenerate X))
    (D' : WordRAMRankSelect (red1String (red2Degenerate X) ord) w base)
    (hV : BVWordFits ((red2Degenerate X).size + 1) w (base + D'.words)) :
    WordRAMSubsetRankSelect X w base :=
  let S2 := theorem_1_i (red2Degenerate X) (red2_emptyCount X) ord D' hV
  { words := S2.words
    mem := S2.mem
    mem_bounded := S2.mem_bounded
    regs := S2.regs
    three_le_regs := S2.three_le_regs
    rankCode := S2.rankCode
    rankTime := S2.rankTime
    selectCode := S2.selectCode
    selectTime := S2.selectTime
    rank_exec := fun M hMb hM i c hi ↦ by
      obtain ⟨y, he, hm, hr⟩ := S2.rank_exec M hMb hM i c.castSucc hi
      refine ⟨y, he, hm, ?_⟩
      rw [hr, red2_subsetRank_eq]
    select_exec := fun M hMb hM i c hi1 hi2 ↦ by
      have hi2' : i ≤ (red2Degenerate X).subsetRank n c.castSucc := by
        rw [red2_subsetRank_eq]; exact hi2
      obtain ⟨y, he, hm, hr⟩ := S2.select_exec M hMb hM i c.castSucc hi1 hi2'
      refine ⟨y, he, hm, ?_⟩
      rw [hr, red2_subsetSelect_eq] }

/-- Exact space and time bounds of `theorem_1_ii` (`main.tex:82`) with `N' = N + n₀`. -/
theorem theorem_1_ii_bounds {n σ w base : ℕ} (X : DegenerateString n σ)
    (ord : SetOrder (red2Degenerate X))
    (D' : WordRAMRankSelect (red1String (red2Degenerate X) ord) w base)
    (hV : BVWordFits ((red2Degenerate X).size + 1) w (base + D'.words)) :
    (theorem_1_ii X ord D' hV).spaceBits ≤
      D'.spaceBits + (X.size + X.emptyCount) + (1 + bvAuxBits (X.size + X.emptyCount + 1) w) ∧
    (theorem_1_ii X ord D' hV).rankTime = D'.rankTime + red1RankOverhead ∧
    (theorem_1_ii X ord D' hV).selectTime = D'.selectTime + red1SelectOverhead := by
  have hb := theorem_1_i_bounds (red2Degenerate X) (red2_emptyCount X) ord D' hV
  have hsz : (red2Degenerate X).size = X.size + X.emptyCount := red2_size X
  refine ⟨?_, hb.2.1, hb.2.2⟩
  calc (theorem_1_ii X ord D' hV).spaceBits
      = (theorem_1_i (red2Degenerate X) (red2_emptyCount X) ord D' hV).spaceBits := rfl
    _ ≤ D'.spaceBits + (red2Degenerate X).size +
          (1 + bvAuxBits ((red2Degenerate X).size + 1) w) := hb.1
    _ = _ := by
      have h1 : bvAuxBits ((red2Degenerate X).size + 1) w =
          bvAuxBits (X.size + X.emptyCount + 1) w :=
        congrArg (fun k ↦ bvAuxBits (k + 1) w) hsz
      omega

/-! ## Theorem 1(iii): Empty-Set Bitvector Reduction (`main.tex:83`, §3.2 `main.tex:119–122`) -/

/-- Universal constant `subset-rank` overhead of Reduction (iii) (`red1RankOverhead + 8 = 397`). -/
@[expose] def red3RankOverhead : ℕ := red1RankOverhead + 8

/-- Universal constant `subset-select` overhead of Reduction (iii)
(`red1SelectOverhead + 7 = 204`). -/
@[expose] def red3SelectOverhead : ℕ := red1SelectOverhead + 7

/-- Composite Word-RAM `subset-rank` program for Reduction (iii) (`main.tex:120`):
computes `k = i - rank_E(i, 1)` via `B`, then returns `subsetRank_{X''}(k, c)` via `S1`. -/
def red3RankCode {rS rB : ℕ} (hrS : 3 ≤ rS) (hrB : 3 ≤ rB) (sWords : ℕ)
    (sRank : Code .standard rS) (bRank1 : Code .standard rB) :
    Code .standard (5 + rS + rB) :=
  let fS := regMapLeft rS rB
  let fB := regMapRight rS rB
  let r0 : Fin (5 + rS + rB) := ⟨0, by omega⟩
  let r1 : Fin (5 + rS + rB) := ⟨1, by omega⟩
  let r2 : Fin (5 + rS + rB) := ⟨2, by omega⟩
  let r3 : Fin (5 + rS + rB) := ⟨3, by omega⟩
  .seq (.op (.copy (fB ⟨0, by omega⟩) r0))
  (.seq (.op (.const r3 sWords))
  (.seq (.op (.bin .add (fB ⟨2, by omega⟩) r2 r3))
  (.seq (bRank1.rename fB)
  (.seq (.op (.bin .sub (fS ⟨0, by omega⟩) r0 (fB ⟨0, by omega⟩)))
  (.seq (.op (.copy (fS ⟨1, by omega⟩) r1))
  (.seq (.op (.copy (fS ⟨2, by omega⟩) r2))
  (.seq (sRank.rename fS)
        (.op (.copy r0 (fS ⟨0, by omega⟩))))))))))

/-- Composite Word-RAM `subset-select` program for Reduction (iii) (`main.tex:121`):
computes `k = subsetSelect_{X''}(i, c)` via `S1`, then returns `select_E(k, 0)` via `B`. -/
def red3SelectCode {rS rB : ℕ} (hrS : 3 ≤ rS) (hrB : 3 ≤ rB) (sWords : ℕ)
    (sSel : Code .standard rS) (bSel0 : Code .standard rB) :
    Code .standard (5 + rS + rB) :=
  let fS := regMapLeft rS rB
  let fB := regMapRight rS rB
  let r0 : Fin (5 + rS + rB) := ⟨0, by omega⟩
  let r1 : Fin (5 + rS + rB) := ⟨1, by omega⟩
  let r2 : Fin (5 + rS + rB) := ⟨2, by omega⟩
  let r3 : Fin (5 + rS + rB) := ⟨3, by omega⟩
  .seq (.op (.copy (fS ⟨0, by omega⟩) r0))
  (.seq (.op (.copy (fS ⟨1, by omega⟩) r1))
  (.seq (.op (.copy (fS ⟨2, by omega⟩) r2))
  (.seq (sSel.rename fS)
  (.seq (.op (.copy (fB ⟨0, by omega⟩) (fS ⟨0, by omega⟩)))
  (.seq (.op (.const r3 sWords))
  (.seq (.op (.bin .add (fB ⟨2, by omega⟩) r2 r3))
  (.seq (bSel0.rename fB)
        (.op (.copy r0 (fB ⟨0, by omega⟩))))))))))

/-- **Theorem 1(iii) (`thm:general_upper_bound`, `main.tex:83`)**:
for any degenerate string `X` of length `n`, size `N`, and `n₀` empty sets over `Fin σ`,
combining Reduction (i) on `X'' = red3Compact X` (using `D` and `𝒱`) with any
`WordRAMBitRank1Select0` structure `B` on `E = red3EmptyBitvec X` yields a
`WordRAMSubsetRankSelect X w base` structure using
`D.spaceBits + bvTotalBits (N + 1) w + B.spaceBits` bits,
`D.rankTime + B.rank1Time + O(1)` `subset-rank` time, and
`D.selectTime + B.select0Time + O(1)` `subset-select` time. -/
def theorem_1_iii {n σ w base : ℕ} (X : DegenerateString n σ)
    (ord : SetOrder (red3Compact X))
    (D : WordRAMRankSelect (red1String (red3Compact X) ord) w base)
    (hV : BVWordFits ((red3Compact X).size + 1) w (base + D.words))
    (B : WordRAMBitRank1Select0 (red3EmptyBitvec X) w
      (base + (D.words + bvTotalWords ((red3Compact X).size + 1) w)))
    (hN_fit : Fits w n) :
    WordRAMSubsetRankSelect X w base := by
  let S1 := theorem_1_i (red3Compact X) (red3_emptyCount X) ord D hV
  have hSr : 3 ≤ S1.regs := S1.three_le_regs
  have hBr : 3 ≤ B.regs := B.three_le_regs
  let rTot := 5 + S1.regs + B.regs
  have hrTot : 3 ≤ rTot := by omega
  let fS := regMapLeft S1.regs B.regs
  let fB := regMapRight S1.regs B.regs
  have hfS := regMapLeft_inj S1.regs B.regs
  have hfB := regMapRight_inj S1.regs B.regs
  have hS1_words : S1.words = D.words + bvTotalWords ((red3Compact X).size + 1) w :=
    congrArg (D.words + ·) (jacobsonClarkBitvector_words _ _)
  have hfit_sWords : Fits w S1.words := hV.arena_fits.of_le (by rw [hS1_words]; omega)
  have hfit_baseB : Fits w (base + S1.words) := by
    rw [hS1_words]; exact hV.arena_fits.of_le (by omega)
  have hB_bounded : ∀ a, base + S1.words ≤ a → a < base + S1.words + B.words → Fits w (B.mem a) :=
    fun a h1 h2 ↦ B.mem_bounded a (by omega) (by omega)
  refine
    { words := S1.words + B.words
      mem := composeMem (base + S1.words) S1.mem B.mem
      mem_bounded := composeMem_bounded S1.mem_bounded hB_bounded
      regs := rTot
      three_le_regs := hrTot
      rankCode := red3RankCode S1.three_le_regs B.three_le_regs S1.words S1.rankCode B.rank1Code
      rankTime := D.rankTime + B.rank1Time + red3RankOverhead
      selectCode :=
        red3SelectCode S1.three_le_regs B.three_le_regs S1.words S1.selectCode B.select0Code
      selectTime := D.selectTime + B.select0Time + red3SelectOverhead
      rank_exec := ?_
      select_exec := ?_ }
  · -- `subset-rank` execution proof:
    intro M hMb hM i c hi
    have hMS : ∀ a, base ≤ a → a < base + S1.words → M a = S1.mem a := fun a h1 h2 ↦ by
      rw [hM a h1 (by omega), composeMem_left h2]
    have hMB :
        ∀ a, base + (D.words + bvTotalWords ((red3Compact X).size + 1) w) ≤ a →
          a < base + (D.words + bvTotalWords ((red3Compact X).size + 1) w) + B.words →
          M a = B.mem a :=
      fun a h1 h2 ↦ by
        rw [hM a (by omega) (by omega), composeMem_right (by omega)]
    set x0 := queryData hrTot i c.val base M
    let r0 : Fin rTot := ⟨0, by omega⟩
    let r1 : Fin rTot := ⟨1, by omega⟩
    let r2 : Fin rTot := ⟨2, by omega⟩
    let r3 : Fin rTot := ⟨3, by omega⟩
    have hx0_r0 : x0.regs r0 = i := rfl
    have hx0_r1 : x0.regs r1 = c.val := rfl
    have hx0_r2 : x0.regs r2 = base := rfl
    have h03 : r0 ≠ r3 := fun h ↦ by have := congrArg Fin.val h; simp [r0, r3] at this
    have h13 : r1 ≠ r3 := fun h ↦ by have := congrArg Fin.val h; simp [r1, r3] at this
    have h23 : r2 ≠ r3 := fun h ↦ by have := congrArg Fin.val h; simp [r2, r3] at this
    have he1 :
        ExecWithin (B := .standard) w (.op (.copy (fB ⟨0, by omega⟩) r0)) x0
          (x0.set (fB ⟨0, by omega⟩) i) 1 := by
      simpa [hx0_r0] using ExecWithin.copy (B := .standard) (w := w)
        (d := fB ⟨0, by omega⟩) (s := r0) (x := x0)
    set x1 := x0.set (fB ⟨0, by omega⟩) i
    have he2 : ExecWithin (B := .standard) w (.op (.const r3 S1.words)) x1 (x1.set r3 S1.words) 1 :=
      ExecWithin.const hfit_sWords
    set x2 := x1.set r3 S1.words
    have hx2_r2 : x2.regs r2 = base := by
      rw [Data.set_regs_of_ne h23,
        Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r2])).symm, hx0_r2]
    have he3 : ExecWithin w (.op (.bin .add (fB ⟨2, by omega⟩) r2 r3)) x2
        (x2.set (fB ⟨2, by omega⟩) (base + S1.words)) 1 := by
      have hx2_3 : x2.regs r3 = S1.words := Data.set_regs_self _ _ _
      have := stdBin_exec (w := w) (f := .add) (d := fB ⟨2, by omega⟩) (a := r2) (b := r3) (x := x2)
        (by simpa [hx2_r2, hx2_3, BinOp.eval] using hfit_baseB)
      simpa [hx2_r2, hx2_3, BinOp.eval] using this
    set x3 := x2.set (fB ⟨2, by omega⟩) (base + S1.words)
    have hx3_comapB :
        x3.comap fB =
          queryData B.three_le_regs i 0
            (base + (D.words + bvTotalWords ((red3Compact X).size + 1) w)) M := by
      refine comap_eq_queryData B.three_le_regs ?_ ?_ ?_ ?_ rfl
      · rw [Data.set_regs_of_ne (regMapRight_ne (by simp)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])), Data.set_regs_self]
      · rw [Data.set_regs_of_ne (regMapRight_ne (by simp)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])),
          Data.set_regs_of_ne (regMapRight_ne (by simp))]
        exact queryData_regs_of_three_le _ _ _ _ _ (by simp [regMapRight]; omega)
      · rw [Data.set_regs_self, hS1_words]
      · intro t ht
        rw [Data.set_regs_of_ne (regMapRight_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])),
          Data.set_regs_of_ne (regMapRight_ne (by simp; omega))]
        exact queryData_regs_of_three_le _ _ _ _ _ (by simp [regMapRight]; omega)
    obtain ⟨yB, hyB_exec, hyB_mem, hyB_out⟩ := B.rank1_exec M hMb hMB i hi
    obtain ⟨he4, hx4_mem, hx4_inB, hx4_outB⟩ := execWithin_rename_query hfB hx3_comapB hyB_exec
    set x4 := yB.extend fB x3
    set k := i - bitRank (red3EmptyBitvec X) i true
    have hk_le : k ≤ n - X.emptyCount := by
      have hsum := bitRank_true_add_false (red3EmptyBitvec X) i
      rw [min_eq_left hi] at hsum
      have hmono := bitRank_mono (red3EmptyBitvec X) false hi
      rw [bitRank_red3EmptyBitvec_false] at hmono
      omega
    have hx4_r0 : x4.regs r0 = i := by
      rw [hx4_outB r0 (notMem_range_regMapRight_of_lt (by simp only [r0]; omega)),
        Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r0])).symm,
        Data.set_regs_of_ne h03,
        Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r0])).symm, hx0_r0]
    have hx4_r1 : x4.regs r1 = c.val := by
      rw [hx4_outB r1 (notMem_range_regMapRight_of_lt (by simp only [r1]; omega)),
        Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r1])).symm,
        Data.set_regs_of_ne h13,
        Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r1])).symm, hx0_r1]
    have hx4_r2 : x4.regs r2 = base := by
      rw [hx4_outB r2 (notMem_range_regMapRight_of_lt (by simp only [r2]; omega)),
        Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r2])).symm, hx2_r2]
    have hx4_b0 : x4.regs (fB ⟨0, by omega⟩) = bitRank (red3EmptyBitvec X) i true := by
      rw [hx4_inB, hyB_out]
    have he5 : ExecWithin w (.op (.bin .sub (fS ⟨0, by omega⟩) r0 (fB ⟨0, by omega⟩))) x4
        (x4.set (fS ⟨0, by omega⟩) k) 1 := by
      have := stdBin_exec (w := w) (f := .sub) (d := fS ⟨0, by omega⟩)
        (a := r0) (b := fB ⟨0, by omega⟩) (x := x4)
        (by simpa [hx4_r0, hx4_b0, BinOp.eval] using hN_fit.of_le (by omega))
      simpa [hx4_r0, hx4_b0, BinOp.eval, k] using this
    set x5 := x4.set (fS ⟨0, by omega⟩) k
    have hx5_r1 : x5.regs r1 = c.val := by
      rw [Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r1])).symm, hx4_r1]
    have he6 : ExecWithin (B := .standard) w (.op (.copy (fS ⟨1, by omega⟩) r1)) x5
        (x5.set (fS ⟨1, by omega⟩) c.val) 1 := by
      simpa [hx5_r1] using
        ExecWithin.copy (B := .standard) (w := w) (d := fS ⟨1, by omega⟩) (s := r1) (x := x5)
    set x6 := x5.set (fS ⟨1, by omega⟩) c.val
    have hx6_r2 : x6.regs r2 = base := by
      rw [Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r2])).symm,
        Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r2])).symm, hx4_r2]
    have he7 :
        ExecWithin (B := .standard) w (.op (.copy (fS ⟨2, by omega⟩) r2)) x6
          (x6.set (fS ⟨2, by omega⟩) base) 1 := by
      simpa [hx6_r2] using
        ExecWithin.copy (B := .standard) (w := w) (d := fS ⟨2, by omega⟩) (s := r2) (x := x6)
    set x7 := x6.set (fS ⟨2, by omega⟩) base
    have hx7_mem : x7.mem = M := by change x4.mem = M; rw [hx4_mem, hyB_mem]
    have hx7_comapS : x7.comap fS = queryData S1.three_le_regs k c.val base M := by
      refine comap_eq_queryData S1.three_le_regs ?_ ?_ ?_ ?_ hx7_mem
      · rw [Data.set_regs_of_ne (regMapLeft_ne (by simp)),
          Data.set_regs_of_ne (regMapLeft_ne (by simp)), Data.set_regs_self]
      · rw [Data.set_regs_of_ne (regMapLeft_ne (by simp)), Data.set_regs_self]
      · exact Data.set_regs_self _ _ _
      · intro t ht
        rw [Data.set_regs_of_ne (regMapLeft_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapLeft_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapLeft_ne (by simp; omega)),
          hx4_outB (fS t) (notMem_range_regMapRight_of_lt (by simp [fS, regMapLeft])),
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _),
          Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r3])),
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _)]
        exact queryData_regs_of_three_le _ _ _ _ _ (by simp [regMapLeft]; omega)
    obtain ⟨yS, hyS_exec, hyS_mem, hyS_out⟩ := S1.rank_exec M hMb hMS k c hk_le
    obtain ⟨he8, hx8_mem, hx8_inS, _⟩ := execWithin_rename_query hfS hx7_comapS hyS_exec
    set x8 := yS.extend fS x7
    have he9 : ExecWithin (B := .standard) w (.op (.copy r0 (fS ⟨0, by omega⟩))) x8
        (x8.set r0 (x8.regs (fS ⟨0, by omega⟩))) 1 := ExecWithin.copy
    refine ⟨x8.set r0 (x8.regs (fS ⟨0, by omega⟩)), ?_, ?_, ?_⟩
    · exact (he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq (he7.seq
        (he8.seq he9)))))))).mono (by
          have hSt : S1.rankTime = D.rankTime + red1RankOverhead := rfl
          unfold red3RankOverhead
          omega)
    · change x8.mem = M; rw [hx8_mem, hyS_mem]
    · change (x8.set r0 (x8.regs (fS ⟨0, by omega⟩))).regs r0 = _
      rw [Data.set_regs_self, hx8_inS, hyS_out]
      exact (red3_subsetRank_eq X hi c).symm
  · -- `subset-select` execution proof:
    intro M hMb hM i c hi1 hi2
    have hMS : ∀ a, base ≤ a → a < base + S1.words → M a = S1.mem a := fun a h1 h2 ↦ by
      rw [hM a h1 (by omega), composeMem_left h2]
    have hMB :
        ∀ a, base + (D.words + bvTotalWords ((red3Compact X).size + 1) w) ≤ a →
          a < base + (D.words + bvTotalWords ((red3Compact X).size + 1) w) + B.words →
          M a = B.mem a :=
      fun a h1 h2 ↦ by
        rw [hM a (by omega) (by omega), composeMem_right (by omega)]
    set x0 := queryData hrTot i c.val base M
    let r0 : Fin rTot := ⟨0, by omega⟩
    let r1 : Fin rTot := ⟨1, by omega⟩
    let r2 : Fin rTot := ⟨2, by omega⟩
    let r3 : Fin rTot := ⟨3, by omega⟩
    have hx0_r0 : x0.regs r0 = i := rfl
    have hx0_r1 : x0.regs r1 = c.val := rfl
    have hx0_r2 : x0.regs r2 = base := rfl
    have h23 : r2 ≠ r3 := fun h ↦ by have := congrArg Fin.val h; simp [r2, r3] at this
    have he1 :
        ExecWithin (B := .standard) w (.op (.copy (fS ⟨0, by omega⟩) r0)) x0
          (x0.set (fS ⟨0, by omega⟩) i) 1 := by
      simpa [hx0_r0] using ExecWithin.copy (B := .standard) (w := w)
        (d := fS ⟨0, by omega⟩) (s := r0) (x := x0)
    set x1 := x0.set (fS ⟨0, by omega⟩) i
    have hx1_r1 : x1.regs r1 = c.val := by
      rw [Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r1])).symm, hx0_r1]
    have he2 : ExecWithin (B := .standard) w (.op (.copy (fS ⟨1, by omega⟩) r1)) x1
        (x1.set (fS ⟨1, by omega⟩) c.val) 1 := by
      simpa [hx1_r1] using
        ExecWithin.copy (B := .standard) (w := w) (d := fS ⟨1, by omega⟩) (s := r1) (x := x1)
    set x2 := x1.set (fS ⟨1, by omega⟩) c.val
    have hx2_r2 : x2.regs r2 = base := by
      rw [Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r2])).symm,
        Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r2])).symm, hx0_r2]
    have he3 :
        ExecWithin (B := .standard) w (.op (.copy (fS ⟨2, by omega⟩) r2)) x2
          (x2.set (fS ⟨2, by omega⟩) base) 1 := by
      simpa [hx2_r2] using
        ExecWithin.copy (B := .standard) (w := w) (d := fS ⟨2, by omega⟩) (s := r2) (x := x2)
    set x3 := x2.set (fS ⟨2, by omega⟩) base
    have hx3_comapS : x3.comap fS = queryData S1.three_le_regs i c.val base M := by
      refine comap_eq_queryData S1.three_le_regs ?_ ?_ ?_ ?_ rfl
      · rw [Data.set_regs_of_ne (regMapLeft_ne (by simp)),
          Data.set_regs_of_ne (regMapLeft_ne (by simp)), Data.set_regs_self]
      · rw [Data.set_regs_of_ne (regMapLeft_ne (by simp)), Data.set_regs_self]
      · exact Data.set_regs_self _ _ _
      · intro t ht
        rw [Data.set_regs_of_ne (regMapLeft_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapLeft_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapLeft_ne (by simp; omega))]
        exact queryData_regs_of_three_le _ _ _ _ _ (by simp [regMapLeft]; omega)
    have htotC := red3_subsetRank_total X c
    obtain ⟨yS, hyS_exec, hyS_mem, hyS_out⟩ := S1.select_exec M hMb hMS i c hi1 (by omega)
    obtain ⟨he4, hx4_mem, hx4_inS, hx4_outS⟩ := execWithin_rename_query hfS hx3_comapS hyS_exec
    set x4 := yS.extend fS x3
    set k := (red3Compact X).subsetSelect i c
    have hk_b := (red3Compact X).subsetSelect_bounds c hi1 (by omega)
    have htotE := bitRank_red3EmptyBitvec_false X
    have hx4_s0 : x4.regs (fS ⟨0, by omega⟩) = k := by rw [hx4_inS, hyS_out]
    have he5 : ExecWithin (B := .standard) w (.op (.copy (fB ⟨0, by omega⟩) (fS ⟨0, by omega⟩))) x4
        (x4.set (fB ⟨0, by omega⟩) k) 1 := by
      simpa [hx4_s0] using ExecWithin.copy (B := .standard) (w := w)
        (d := fB ⟨0, by omega⟩) (s := fS ⟨0, by omega⟩) (x := x4)
    set x5 := x4.set (fB ⟨0, by omega⟩) k
    have he6 : ExecWithin (B := .standard) w (.op (.const r3 S1.words)) x5 (x5.set r3 S1.words) 1 :=
      ExecWithin.const hfit_sWords
    set x6 := x5.set r3 S1.words
    have hx6_r2 : x6.regs r2 = base := by
      rw [Data.set_regs_of_ne h23,
        Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r2])).symm,
        hx4_outS r2 (notMem_range_regMapLeft_of_lt5 (by simp [r2])),
        Data.set_regs_of_ne (regMapLeft_ne_of_lt5 _ (by simp [r2])).symm, hx2_r2]
    have he7 : ExecWithin w (.op (.bin .add (fB ⟨2, by omega⟩) r2 r3)) x6
        (x6.set (fB ⟨2, by omega⟩) (base + S1.words)) 1 := by
      have hx6_3 : x6.regs r3 = S1.words := Data.set_regs_self _ _ _
      have := stdBin_exec (w := w) (f := .add) (d := fB ⟨2, by omega⟩) (a := r2) (b := r3) (x := x6)
        (by simpa [hx6_r2, hx6_3, BinOp.eval] using hfit_baseB)
      simpa [hx6_r2, hx6_3, BinOp.eval] using this
    set x7 := x6.set (fB ⟨2, by omega⟩) (base + S1.words)
    have hx7_mem : x7.mem = M := by change x4.mem = M; rw [hx4_mem, hyS_mem]
    have hx7_comapB :
        x7.comap fB =
          queryData B.three_le_regs k 0
            (base + (D.words + bvTotalWords ((red3Compact X).size + 1) w)) M := by
      refine comap_eq_queryData B.three_le_regs ?_ ?_ ?_ ?_ hx7_mem
      · rw [Data.set_regs_of_ne (regMapRight_ne (by simp)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])), Data.set_regs_self]
      · rw [Data.set_regs_of_ne (regMapRight_ne (by simp)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])),
          Data.set_regs_of_ne (regMapRight_ne (by simp)),
          hx4_outS (fB ⟨1, by omega⟩) (notMem_range_regMapLeft_of_right _),
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _).symm,
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _).symm,
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _).symm]
        exact queryData_regs_of_three_le _ _ _ _ _ (by simp [regMapRight]; omega)
      · rw [Data.set_regs_self, hS1_words]
      · intro t ht
        rw [Data.set_regs_of_ne (regMapRight_ne (by simp; omega)),
          Data.set_regs_of_ne (regMapRight_ne_of_lt5 _ (by simp [r3])),
          Data.set_regs_of_ne (regMapRight_ne (by simp; omega)),
          hx4_outS (fB t) (notMem_range_regMapLeft_of_right _),
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _).symm,
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _).symm,
          Data.set_regs_of_ne (regMapLeft_ne_regMapRight _ _).symm]
        exact queryData_regs_of_three_le _ _ _ _ _ (by simp [regMapRight]; omega)
    obtain ⟨yB, hyB_exec, hyB_mem, hyB_out⟩ := B.select0_exec M hMb hMB k hk_b.1 (by omega)
    obtain ⟨he8, hx8_mem, hx8_inB, _⟩ := execWithin_rename_query hfB hx7_comapB hyB_exec
    set x8 := yB.extend fB x7
    have he9 : ExecWithin (B := .standard) w (.op (.copy r0 (fB ⟨0, by omega⟩))) x8
        (x8.set r0 (x8.regs (fB ⟨0, by omega⟩))) 1 := ExecWithin.copy
    refine ⟨x8.set r0 (x8.regs (fB ⟨0, by omega⟩)), ?_, ?_, ?_⟩
    · exact (he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq (he7.seq
        (he8.seq he9)))))))).mono (by
          have hSt : S1.selectTime = D.selectTime + red1SelectOverhead := rfl
          unfold red3SelectOverhead
          omega)
    · change x8.mem = M; rw [hx8_mem, hyB_mem]
    · change (x8.set r0 (x8.regs (fB ⟨0, by omega⟩))).regs r0 = _
      rw [Data.set_regs_self, hx8_inB, hyB_out]
      exact (red3_subsetSelect_eq X c hi1 hi2).symm

/-- Exact space and time bounds of `theorem_1_iii` (`main.tex:83`). -/
theorem theorem_1_iii_bounds {n σ w base : ℕ} (X : DegenerateString n σ)
    (ord : SetOrder (red3Compact X))
    (D : WordRAMRankSelect (red1String (red3Compact X) ord) w base)
    (hV : BVWordFits ((red3Compact X).size + 1) w (base + D.words))
    (B : WordRAMBitRank1Select0 (red3EmptyBitvec X) w
      (base + (D.words + bvTotalWords ((red3Compact X).size + 1) w)))
    (hN_fit : Fits w n) :
    (theorem_1_iii X ord D hV B hN_fit).spaceBits ≤
      D.spaceBits + X.size + (1 + bvAuxBits (X.size + 1) w) + B.spaceBits ∧
    (theorem_1_iii X ord D hV B hN_fit).rankTime =
      D.rankTime + B.rank1Time + red3RankOverhead ∧
    (theorem_1_iii X ord D hV B hN_fit).selectTime =
      D.selectTime + B.select0Time + red3SelectOverhead := by
  refine ⟨?_, rfl, rfl⟩
  change ((D.words + (jacobsonClarkBitvector _ hV).words) + B.words) * w ≤ _
  rw [jacobsonClarkBitvector_words, Nat.add_mul, Nat.add_mul]
  have htw : bvTotalWords ((red3Compact X).size + 1) w = bvTotalWords (X.size + 1) w :=
    congrArg (fun k ↦ bvTotalWords (k + 1) w) (red3_size X)
  have htw' : bvTotalWords ((red3Compact X).size + 1) w * w = bvTotalWords (X.size + 1) w * w :=
    congrArg (· * w) htw
  have h1 := bvTotalBits_le (X.size + 1) w
  rw [bvTotalBits_eq_mul] at h1
  have hDs : D.spaceBits = D.words * w := rfl
  have hBs : B.spaceBits = B.words * w := rfl
  omega

/-- **Asymptotic `o(N)` overhead of Theorem 1(i)–(iii)** (`main.tex:80–83`):
under any logarithmic word-size schedule `w(N) ≤ C * (⌊log₂ N⌋ + 1) + C₀`, the additive bit
overhead `1 + bvAuxBits (N + 1) (w N)` beyond `D_b(N, σ) + N` is `o(N)` as `N → ∞`. -/
theorem theorem_1_overhead_isLittleO {w : ℕ → ℕ} {C C₀ : ℕ}
    (hw : ∀ N, w N ≤ C * bvL N + C₀) :
    (fun N : ℕ ↦ ((1 + bvAuxBits (N + 1) (w N) : ℕ) : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  have hw_shift : ∀ m, w (m - 1) ≤ C * bvL m + C₀ := fun m ↦ by
    have hmono : bvL (m - 1) ≤ bvL m := bvL_mono (Nat.sub_le m 1)
    exact (hw (m - 1)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left C hmono) C₀)
  have h1 := bvTotalBits_logWord_isLittleO hw_shift
  have hshift :
      (fun N : ℕ ↦ (bvAuxBits (N + 1) (w N) : ℝ)) =o[atTop] (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) :=
    (h1.comp_tendsto (tendsto_add_atTop_nat 1)).congr'
      (Filter.Eventually.of_forall fun _ ↦ rfl) (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hN1_bigO : (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) =O[atTop] (fun N : ℕ ↦ (N : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have haux_o : (fun N : ℕ ↦ (bvAuxBits (N + 1) (w N) : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ)) :=
    hshift.trans_isBigO hN1_bigO
  have hconst_o : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    rw [Filter.eventually_atTop]
    refine ⟨⌈1 / c⌉₊ + 1, fun N hN ↦ ?_⟩
    have h1 : 1 / c ≤ (N : ℝ) := by
      have := Nat.le_ceil (1 / c)
      have : (⌈1 / c⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show ⌈1 / c⌉₊ ≤ N by omega)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    rw [mul_one_div_cancel hc.ne'] at h2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact h2
  refine (hconst_o.add haux_o).congr' (Filter.Eventually.of_forall fun N ↦ by push_cast; ring)
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-! ## Concrete `WordRAMRankSelect` Inhabitant & Joint Non-Vacuity Witnesses -/

/-- Explicit flat lookup-table Word-RAM rank-select structure `tableRankSelect S w base`:
stores `strRank S i c` at `base + i * σ + c` and `strSelect S i c` at
`base + (ℓ + 1) * σ + i * σ + c`, answering both queries in `5` Word-RAM instructions. -/
def tableRankSelect {ℓ σ w base : ℕ} (S : Fin ℓ → Fin σ)
    (hEnd : Fits w (base + 2 * ((ℓ + 1) * σ))) (hℓ : Fits w ℓ) (hσ : Fits w σ) :
    WordRAMRankSelect S w base where
  words := 2 * ((ℓ + 1) * σ)
  mem a :=
    if a < base then 0
    else if a < base + (ℓ + 1) * σ then
      if hσp : 0 < σ then
        strRank S ((a - base) / σ) ⟨(a - base) % σ, Nat.mod_lt _ hσp⟩
      else 0
    else if a < base + 2 * ((ℓ + 1) * σ) then
      if hσp : 0 < σ then
        strSelect S ((a - (base + (ℓ + 1) * σ)) / σ)
          ⟨(a - (base + (ℓ + 1) * σ)) % σ, Nat.mod_lt _ hσp⟩
      else 0
    else 0
  mem_bounded a hlo hhi := by
    split_ifs with h1 h2 h3 h4
    · exact fits_zero w
    · exact hℓ.of_le ((strRank_le_min S _ _).trans (min_le_right _ _))
    · exact fits_zero w
    · exact hℓ.of_le (strSelect_le_len S _ _)
    · exact fits_zero w
  regs := 4
  three_le_regs := by decide
  rankCode :=
    .seq (.op (.const 3 σ))
    (.seq (.op (.bin .mul 0 0 3))
    (.seq (.op (.bin .add 0 0 1))
    (.seq (.op (.bin .add 0 2 0))
          (.op (.load 0 0)))))
  rankTime := 5
  selectCode :=
    .seq (.op (.const 3 σ))
    (.seq (.op (.bin .mul 0 0 3))
    (.seq (.op (.bin .add 0 0 1))
    (.seq (.op (.const 3 ((ℓ + 1) * σ)))
    (.seq (.op (.bin .add 0 0 3))
    (.seq (.op (.bin .add 0 2 0))
          (.op (.load 0 0)))))))
  selectTime := 7
  rank_exec M hMb hM i c hi := by
    have hσp : 0 < σ := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 c
    have hidx_lt : i * σ + c.val < (ℓ + 1) * σ := by
      calc i * σ + c.val < i * σ + σ := Nat.add_lt_add_left c.isLt _
        _ = (i + 1) * σ := by ring
        _ ≤ (ℓ + 1) * σ := Nat.mul_le_mul_right σ (by omega)
    set x0 := queryData (by decide : 3 ≤ 4) i c.val base M
    have hx0_0 : x0.regs 0 = i := rfl
    have hx0_1 : x0.regs 1 = c.val := rfl
    have hx0_2 : x0.regs 2 = base := rfl
    have hx0_mem : x0.mem = M := rfl
    have he1 : ExecWithin (B := .standard) w (.op (.const 3 σ)) x0 (x0.set 3 σ) 1 :=
      ExecWithin.const hσ
    set x1 := x0.set 3 σ
    have he2 : ExecWithin w (.op (.bin .mul 0 0 3)) x1 (x1.set 0 (i * σ)) 1 := by
      have := stdBin_exec (w := w) (f := .mul) (d := 0) (a := 0) (b := 3) (x := x1)
        (by simpa [x1, hx0_0, BinOp.eval] using hEnd.of_le (by omega))
      simpa [x1, hx0_0, BinOp.eval] using this
    set x2 := x1.set 0 (i * σ)
    have he3 : ExecWithin w (.op (.bin .add 0 0 1)) x2 (x2.set 0 (i * σ + c.val)) 1 := by
      have := stdBin_exec (w := w) (f := .add) (d := 0) (a := 0) (b := 1) (x := x2)
        (by simpa [x2, x1, hx0_1, BinOp.eval] using hEnd.of_le (by omega))
      simpa [x2, x1, hx0_1, BinOp.eval] using this
    set x3 := x2.set 0 (i * σ + c.val)
    have he4 : ExecWithin w (.op (.bin .add 0 2 0)) x3 (x3.set 0 (base + (i * σ + c.val))) 1 := by
      have := stdBin_exec (w := w) (f := .add) (d := 0) (a := 2) (b := 0) (x := x3)
        (by simpa [x3, x2, x1, hx0_2, BinOp.eval] using hEnd.of_le (by omega))
      simpa [x3, x2, x1, hx0_2, BinOp.eval] using this
    set x4 := x3.set 0 (base + (i * σ + c.val))
    have he5 : ExecWithin (B := .standard) w (.op (.load 0 0)) x4
      (x4.set 0 (M (base + (i * σ + c.val)))) 1 := by
      simpa [x4, x3, x2, x1, hx0_mem] using
        ExecWithin.load (B := .standard) (w := w) (d := 0) (a := 0) (x := x4)
    refine ⟨x4.set 0 (M (base + (i * σ + c.val))),
      (he1.seq (he2.seq (he3.seq (he4.seq he5)))).mono (by omega), rfl, ?_⟩
    change (x4.set 0 (M (base + (i * σ + c.val)))).regs 0 = _
    rw [Data.set_regs_self, hM (base + (i * σ + c.val)) (by omega) (by omega)]
    have hnot1 : ¬ base + (i * σ + c.val) < base := by omega
    have hlt2 : base + (i * σ + c.val) < base + (ℓ + 1) * σ := by omega
    simp only [hnot1, hlt2, ↓reduceIte, hσp, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hdiv : (i * σ + c.val) / σ = i := by
      rw [Nat.mul_comm i σ, Nat.mul_add_div hσp, Nat.div_eq_of_lt c.isLt, add_zero]
    have hmod : (i * σ + c.val) % σ = c.val := by
      rw [Nat.mul_comm i σ, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    simp only [hdiv]
    congr 1; exact Fin.ext hmod
  select_exec M hMb hM i c hi1 hi2 := by
    have hσp : 0 < σ := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 c
    have hi_le : i ≤ ℓ := hi2.trans ((strRank_le_min S ℓ c).trans (min_le_right _ _))
    have hidx_lt : i * σ + c.val < (ℓ + 1) * σ := by
      calc i * σ + c.val < i * σ + σ := Nat.add_lt_add_left c.isLt _
        _ = (i + 1) * σ := by ring
        _ ≤ (ℓ + 1) * σ := Nat.mul_le_mul_right σ (by omega)
    set x0 := queryData (by decide : 3 ≤ 4) i c.val base M
    have hx0_0 : x0.regs 0 = i := rfl
    have hx0_1 : x0.regs 1 = c.val := rfl
    have hx0_2 : x0.regs 2 = base := rfl
    have hx0_mem : x0.mem = M := rfl
    have he1 : ExecWithin (B := .standard) w (.op (.const 3 σ)) x0 (x0.set 3 σ) 1 :=
      ExecWithin.const hσ
    set x1 := x0.set 3 σ
    have he2 : ExecWithin w (.op (.bin .mul 0 0 3)) x1 (x1.set 0 (i * σ)) 1 := by
      have := stdBin_exec (w := w) (f := .mul) (d := 0) (a := 0) (b := 3) (x := x1)
        (by simpa [x1, hx0_0, BinOp.eval] using hEnd.of_le (by omega))
      simpa [x1, hx0_0, BinOp.eval] using this
    set x2 := x1.set 0 (i * σ)
    have he3 : ExecWithin w (.op (.bin .add 0 0 1)) x2 (x2.set 0 (i * σ + c.val)) 1 := by
      have := stdBin_exec (w := w) (f := .add) (d := 0) (a := 0) (b := 1) (x := x2)
        (by simpa [x2, x1, hx0_1, BinOp.eval] using hEnd.of_le (by omega))
      simpa [x2, x1, hx0_1, BinOp.eval] using this
    set x3 := x2.set 0 (i * σ + c.val)
    have he4 : ExecWithin (B := .standard) w (.op (.const 3 ((ℓ + 1) * σ))) x3
      (x3.set 3 ((ℓ + 1) * σ)) 1 :=
      ExecWithin.const (hEnd.of_le (by omega))
    set x4 := x3.set 3 ((ℓ + 1) * σ)
    have he5 : ExecWithin w (.op (.bin .add 0 0 3)) x4
        (x4.set 0 (i * σ + c.val + (ℓ + 1) * σ)) 1 := by
      have := stdBin_exec (w := w) (f := .add) (d := 0) (a := 0) (b := 3) (x := x4)
        (by simpa [x4, x3, BinOp.eval] using hEnd.of_le (by omega))
      simpa [x4, x3, BinOp.eval] using this
    set x5 := x4.set 0 (i * σ + c.val + (ℓ + 1) * σ)
    have he6 : ExecWithin w (.op (.bin .add 0 2 0)) x5
        (x5.set 0 (base + (i * σ + c.val + (ℓ + 1) * σ))) 1 := by
      have := stdBin_exec (w := w) (f := .add) (d := 0) (a := 2) (b := 0) (x := x5)
        (by simpa [x5, x4, x3, x2, x1, hx0_2, BinOp.eval] using hEnd.of_le (by omega))
      simpa [x5, x4, x3, x2, x1, hx0_2, BinOp.eval] using this
    set x6 := x5.set 0 (base + (i * σ + c.val + (ℓ + 1) * σ))
    have he7 : ExecWithin (B := .standard) w (.op (.load 0 0)) x6
        (x6.set 0 (M (base + (i * σ + c.val + (ℓ + 1) * σ)))) 1 := by
      simpa [x6, x5, x4, x3, x2, x1, hx0_mem] using
        ExecWithin.load (B := .standard) (w := w) (d := 0) (a := 0) (x := x6)
    refine ⟨x6.set 0 (M (base + (i * σ + c.val + (ℓ + 1) * σ))),
      (he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq he7)))))).mono (by omega), rfl, ?_⟩
    change (x6.set 0 (M (base + (i * σ + c.val + (ℓ + 1) * σ)))).regs 0 = _
    rw [Data.set_regs_self, hM (base + (i * σ + c.val + (ℓ + 1) * σ)) (by omega) (by omega)]
    have hnot1 : ¬ base + (i * σ + c.val + (ℓ + 1) * σ) < base := by omega
    have hnot2 : ¬ base + (i * σ + c.val + (ℓ + 1) * σ) < base + (ℓ + 1) * σ := by omega
    have hlt3 : base + (i * σ + c.val + (ℓ + 1) * σ) < base + 2 * ((ℓ + 1) * σ) := by omega
    simp only [hnot1, hnot2, hlt3, ↓reduceIte, hσp, ↓reduceDIte]
    have hsub :
        base + (i * σ + c.val + (ℓ + 1) * σ) - (base + (ℓ + 1) * σ) = i * σ + c.val := by omega
    rw [hsub]
    have hdiv : (i * σ + c.val) / σ = i := by
      rw [Nat.mul_comm i σ, Nat.mul_add_div hσp, Nat.div_eq_of_lt c.isLt, add_zero]
    have hmod : (i * σ + c.val) % σ = c.val := by
      rw [Nat.mul_comm i σ, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    simp only [hdiv]
    congr 1; exact Fin.ext hmod

/-- Non-degenerate degenerate string with `n = 6`, `N = 8`, `n₀ = 2 > 0`, `σ = 4` for witnessing
Theorem 1(ii) and Theorem 1(iii). -/
@[expose] def sampleWithEmpty : DegenerateString 6 4
  | ⟨0, _⟩ => {0, 1, 2}
  | ⟨1, _⟩ => ∅
  | ⟨2, _⟩ => {0, 3}
  | ⟨3, _⟩ => {1}
  | ⟨4, _⟩ => ∅
  | ⟨5, _⟩ => {2, 3}

/-- **Joint non-vacuity witness for Theorem 1(i)** on Figure 1's `fig1String` (`n = 4, N = 8,
n₀ = 0, σ = 4`, `w = 20`): all hypotheses of `theorem_1_i` are unconditionally inhabited on a
concrete `Cslib.WordRAM` machine. -/
theorem theorem_1_i_nonvacuous :
    Nonempty (WordRAMSubsetRankSelect fig1String 20 0) := by
  have h0 : fig1String.emptyCount = 0 := by decide
  have hsize : fig1String.size = 8 := by decide
  let ord := canonSetOrder fig1String
  have hEndD : Fits 20 (0 + 2 * ((fig1String.size + 1) * 4)) := by rw [hsize]; decide
  have hℓ : Fits 20 fig1String.size := by rw [hsize]; decide
  have hσ : Fits 20 4 := by decide
  let D := tableRankSelect (red1String fig1String ord) hEndD hℓ hσ
  have hV : BVWordFits (fig1String.size + 1) 20 (0 + D.words) := by
    apply bvWordFits_of_log_word
    · rw [hsize]; decide
    · change 0 + 2 * ((fig1String.size + 1) * 4) + bvTotalWords (fig1String.size + 1) 20 < 2 ^ 20
      rw [hsize]; decide
  exact ⟨theorem_1_i fig1String h0 ord D hV⟩

/-- **Joint non-vacuity witness for Theorem 1(ii) and Theorem 1(iii)** on `sampleWithEmpty`
(`n = 6, N = 8, n₀ = 2 > 0, σ = 4`, `w = 20`): all hypotheses of `theorem_1_ii` and
`theorem_1_iii` are simultaneously inhabited on concrete `Cslib.WordRAM` machines. -/
theorem theorem_1_ii_iii_nonvacuous :
    sampleWithEmpty.size = 8 ∧
    sampleWithEmpty.emptyCount = 2 ∧
    (∃ S2 : WordRAMSubsetRankSelect sampleWithEmpty 20 0,
      S2.rankTime = 5 + red1RankOverhead) ∧
    (∃ S3 : WordRAMSubsetRankSelect sampleWithEmpty 20 0,
      S3.rankTime = 5 + bvRank1Time + red3RankOverhead) := by
  have hsize : sampleWithEmpty.size = 8 := by decide
  have hempty : sampleWithEmpty.emptyCount = 2 := by decide
  -- Witness for Theorem 1(ii):
  let ord2 := canonSetOrder (red2Degenerate sampleWithEmpty)
  have h2sz : (red2Degenerate sampleWithEmpty).size = 10 := by
    rw [red2_size, hsize, hempty]
  have hEndD2 : Fits 20 (0 + 2 * (((red2Degenerate sampleWithEmpty).size + 1) * 5)) := by
    rw [h2sz]; decide
  have hℓ2 : Fits 20 (red2Degenerate sampleWithEmpty).size := by rw [h2sz]; decide
  let D2 :=
    tableRankSelect (red1String (red2Degenerate sampleWithEmpty) ord2) hEndD2 hℓ2 (by decide)
  have hV2 : BVWordFits ((red2Degenerate sampleWithEmpty).size + 1) 20 (0 + D2.words) := by
    apply bvWordFits_of_log_word
    · rw [h2sz]; decide
    · change 0 + 2 * (((red2Degenerate sampleWithEmpty).size + 1) * 5) +
        bvTotalWords ((red2Degenerate sampleWithEmpty).size + 1) 20 < 2 ^ 20
      rw [h2sz]; decide
  -- Witness for Theorem 1(iii):
  let ord3 := canonSetOrder (red3Compact sampleWithEmpty)
  have h3sz : (red3Compact sampleWithEmpty).size = 8 := by rw [red3_size, hsize]
  have hEndD3 : Fits 20 (0 + 2 * (((red3Compact sampleWithEmpty).size + 1) * 4)) := by
    rw [h3sz]; decide
  have hℓ3 : Fits 20 (red3Compact sampleWithEmpty).size := by rw [h3sz]; decide
  let D3 := tableRankSelect (red1String (red3Compact sampleWithEmpty) ord3) hEndD3 hℓ3 (by decide)
  have hV3 : BVWordFits ((red3Compact sampleWithEmpty).size + 1) 20 (0 + D3.words) := by
    apply bvWordFits_of_log_word
    · rw [h3sz]; decide
    · change 0 + 2 * (((red3Compact sampleWithEmpty).size + 1) * 4) +
        bvTotalWords ((red3Compact sampleWithEmpty).size + 1) 20 < 2 ^ 20
      rw [h3sz]; decide
  have hB3 : BVWordFits 6 20
      (0 + (D3.words + bvTotalWords ((red3Compact sampleWithEmpty).size + 1) 20)) := by
    apply bvWordFits_of_log_word
    · decide
    · change 0 + (2 * (((red3Compact sampleWithEmpty).size + 1) * 4) +
        bvTotalWords ((red3Compact sampleWithEmpty).size + 1) 20) + bvTotalWords 6 20 < 2 ^ 20
      rw [h3sz]; decide
  let V3 := jacobsonClarkBitvector (red3EmptyBitvec sampleWithEmpty) hB3
  let B3 : WordRAMBitRank1Select0 (red3EmptyBitvec sampleWithEmpty) 20
      (0 + (D3.words + bvTotalWords ((red3Compact sampleWithEmpty).size + 1) 20)) :=
    { words := V3.words
      mem := V3.mem
      mem_bounded := V3.mem_bounded
      regs := V3.regs
      three_le_regs := V3.three_le_regs
      rank1Code := V3.rank1Code
      rank1Time := V3.rank1Time
      select0Code := V3.select0Code
      select0Time := V3.select0Time
      rank1_exec := V3.rank1_exec
      select0_exec := V3.select0_exec }
  exact ⟨hsize, hempty,
    ⟨theorem_1_ii sampleWithEmpty ord2 D2 hV2, rfl⟩,
    ⟨theorem_1_iii sampleWithEmpty ord3 D3 hV3 B3 (by decide), by
      have hrt := (theorem_1_iii_bounds sampleWithEmpty ord3 D3 hV3 B3 (by decide)).2.1
      rw [hrt]
      exact congrArg (fun x ↦ 5 + x + red3RankOverhead)
        (jacobsonClarkBitvector_rank1Time (red3EmptyBitvec sampleWithEmpty) hB3)⟩⟩

/-- **Joint non-vacuity witness for Theorem 2's Word-RAM lower-bound carriers**:
exhibits concrete uniform `20`-bit Word-RAM families (`WordRAMUniformSubsetRankFamily` and
`WordRAMUniformSubsetSelectFamily`) for `(n = 4, N = 4, σ = 4)` with `base = 0`. -/
theorem wordRAM_lower_bound_families_nonvacuous :
    Nonempty (WordRAMUniformSubsetRankFamily 4 4 4 20 (5 * 4) 0) ∧
    Nonempty (WordRAMUniformSubsetSelectFamily 4 4 4 20 (5 * 4) 0) := by
  let rankProg : Code .standard 4 :=
    .seq (.op (.const 3 4))
    (.seq (.op (.bin .mul 0 0 3))
    (.seq (.op (.bin .add 0 0 1))
    (.seq (.op (.bin .add 0 2 0))
          (.op (.load 0 0)))))
  refine ⟨⟨⟨4, by decide, rankProg,
    fun X _ a ↦ if a < 20 then X.subsetRank (a / 4) ⟨a % 4, Nat.mod_lt _ (by decide)⟩ else 0,
    fun X _ a _ ha ↦ by
      simp only [ha, ↓reduceIte]
      have := (X.subsetRank_le_min (a / 4) ⟨a % 4, Nat.mod_lt _ (by decide)⟩).trans
        (min_le_right _ _)
      unfold Fits; omega,
    fun X _ M _ hM i c hi ↦ by
      have hidx : i * 4 + c.val < 20 := by have := c.isLt; omega
      set x0 := queryData (by decide : 3 ≤ 4) i c.val 0 M
      have hx0_0 : x0.regs 0 = i := rfl
      have hx0_1 : x0.regs 1 = c.val := rfl
      have hx0_2 : x0.regs 2 = 0 := rfl
      have hx0_mem : x0.mem = M := rfl
      have he1 : ExecWithin (B := .standard) 20 (.op (.const 3 4)) x0 (x0.set 3 4) 1 :=
        ExecWithin.const (by decide)
      set x1 := x0.set 3 4
      have he2 : ExecWithin 20 (.op (.bin .mul 0 0 3)) x1 (x1.set 0 (i * 4)) 1 := by
        have := stdBin_exec (w := 20) (f := .mul) (d := 0) (a := 0) (b := 3) (x := x1)
          (by simp [x1, hx0_0, BinOp.eval, Fits]; omega)
        simpa [x1, hx0_0, BinOp.eval] using this
      set x2 := x1.set 0 (i * 4)
      have he3 : ExecWithin 20 (.op (.bin .add 0 0 1)) x2 (x2.set 0 (i * 4 + c.val)) 1 := by
        have := stdBin_exec (w := 20) (f := .add) (d := 0) (a := 0) (b := 1) (x := x2)
          (by simp [x2, x1, hx0_1, BinOp.eval, Fits]; omega)
        simpa [x2, x1, hx0_1, BinOp.eval] using this
      set x3 := x2.set 0 (i * 4 + c.val)
      have he4 : ExecWithin 20 (.op (.bin .add 0 2 0)) x3 (x3.set 0 (0 + (i * 4 + c.val))) 1 := by
        have := stdBin_exec (w := 20) (f := .add) (d := 0) (a := 2) (b := 0) (x := x3)
          (by simp [x3, x2, x1, hx0_2, BinOp.eval, Fits]; omega)
        simpa [x3, x2, x1, hx0_2, BinOp.eval] using this
      set x4 := x3.set 0 (0 + (i * 4 + c.val))
      have he5 : ExecWithin (B := .standard) 20 (.op (.load 0 0)) x4
        (x4.set 0 (M (i * 4 + c.val))) 1 := by
        simpa [x4, x3, x2, x1, hx0_mem] using
          ExecWithin.load (B := .standard) (w := 20) (d := 0) (a := 0) (x := x4)
      obtain ⟨t, _, hex⟩ := he1.seq (he2.seq (he3.seq (he4.seq he5)))
      refine ⟨x4.set 0 (M (i * 4 + c.val)), t, hex, ?_⟩
      change (x4.set 0 (M (i * 4 + c.val))).regs 0 = _
      rw [Data.set_regs_self, hM (i * 4 + c.val) (Nat.zero_le _) hidx]
      simp only [hidx, ↓reduceIte]
      have hdiv : (i * 4 + c.val) / 4 = i := by
        rw [Nat.mul_comm i 4, Nat.mul_add_div (by decide), Nat.div_eq_of_lt c.isLt, add_zero]
      have hmod : (i * 4 + c.val) % 4 = c.val := by
        rw [Nat.mul_comm i 4, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
      rw [hdiv]; congr 1; exact Fin.ext hmod⟩⟩,
    ⟨⟨4, by decide,
      .seq (.op (.const 3 5))
      (.branch (.lt 0 3) rankProg (.op (.const 0 0))),
      fun X _ a ↦ if a < 20 then X.subsetSelect (a / 4) ⟨a % 4, Nat.mod_lt _ (by decide)⟩ else 0,
      fun X _ a _ ha ↦ by
        simp only [ha, ↓reduceIte]
        have := X.subsetSelect_le_len (a / 4) ⟨a % 4, Nat.mod_lt _ (by decide)⟩
        unfold Fits; omega,
      fun X _ M _ hM i c hi ↦ by
        set x0 := queryData (by decide : 3 ≤ 4) i c.val 0 M
        have hx0_0 : x0.regs 0 = i := rfl
        have hx0_1 : x0.regs 1 = c.val := rfl
        have hx0_2 : x0.regs 2 = 0 := rfl
        have hx0_mem : x0.mem = M := rfl
        have he0 : ExecWithin (B := .standard) 20 (.op (.const 3 5)) x0 (x0.set 3 5) 1 :=
          ExecWithin.const (by decide)
        set x0' := x0.set 3 5
        by_cases hi5 : i < 5
        · have hcond : (Cond.lt 0 3).Holds x0' := by simp [Cond.Holds, x0', hx0_0, hi5]
          have hidx : i * 4 + c.val < 20 := by have := c.isLt; omega
          have he1 : ExecWithin (B := .standard) 20 (.op (.const 3 4)) x0' (x0'.set 3 4) 1 :=
            ExecWithin.const (by decide)
          set x1 := x0'.set 3 4
          have he2 : ExecWithin 20 (.op (.bin .mul 0 0 3)) x1 (x1.set 0 (i * 4)) 1 := by
            have := stdBin_exec (w := 20) (f := .mul) (d := 0) (a := 0) (b := 3) (x := x1)
              (by simp [x1, x0', hx0_0, BinOp.eval, Fits]; omega)
            simpa [x1, x0', hx0_0, BinOp.eval] using this
          set x2 := x1.set 0 (i * 4)
          have he3 : ExecWithin 20 (.op (.bin .add 0 0 1)) x2 (x2.set 0 (i * 4 + c.val)) 1 := by
            have := stdBin_exec (w := 20) (f := .add) (d := 0) (a := 0) (b := 1) (x := x2)
              (by simp [x2, x1, x0', hx0_1, BinOp.eval, Fits]; omega)
            simpa [x2, x1, x0', hx0_1, BinOp.eval] using this
          set x3 := x2.set 0 (i * 4 + c.val)
          have he4 :
              ExecWithin 20 (.op (.bin .add 0 2 0)) x3 (x3.set 0 (0 + (i * 4 + c.val))) 1 := by
            have := stdBin_exec (w := 20) (f := .add) (d := 0) (a := 2) (b := 0) (x := x3)
              (by simp [x3, x2, x1, x0', hx0_2, BinOp.eval, Fits]; omega)
            simpa [x3, x2, x1, x0', hx0_2, BinOp.eval] using this
          set x4 := x3.set 0 (0 + (i * 4 + c.val))
          have he5 : ExecWithin (B := .standard) 20 (.op (.load 0 0)) x4
            (x4.set 0 (M (i * 4 + c.val))) 1 := by
            simpa [x4, x3, x2, x1, x0', hx0_mem] using
              ExecWithin.load (B := .standard) (w := 20) (d := 0) (a := 0) (x := x4)
          have hbr := ExecWithin.branch_pos (neg := .op (.const 0 0)) hcond
            (he1.seq (he2.seq (he3.seq (he4.seq he5))))
          obtain ⟨t, _, hex⟩ := he0.seq hbr
          refine ⟨x4.set 0 (M (i * 4 + c.val)), t, hex, ?_⟩
          change (x4.set 0 (M (i * 4 + c.val))).regs 0 = _
          rw [Data.set_regs_self, hM (i * 4 + c.val) (Nat.zero_le _) hidx]
          simp only [hidx, ↓reduceIte]
          have hdiv : (i * 4 + c.val) / 4 = i := by
            rw [Nat.mul_comm i 4, Nat.mul_add_div (by decide), Nat.div_eq_of_lt c.isLt, add_zero]
          have hmod : (i * 4 + c.val) % 4 = c.val := by
            rw [Nat.mul_comm i 4, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
          rw [hdiv]; congr 1; exact Fin.ext hmod
        · have hcond : ¬ (Cond.lt 0 3).Holds x0' := by simp [Cond.Holds, x0', hx0_0, hi5]
          have he1 : ExecWithin (B := .standard) 20 (.op (.const 0 0)) x0' (x0'.set 0 0) 1 :=
            ExecWithin.const (fits_zero 20)
          obtain ⟨t, _, hex⟩ := he0.seq (ExecWithin.branch_neg (pos := rankProg) hcond he1)
          refine ⟨x0'.set 0 0, t, hex, ?_⟩
          change (x0'.set 0 0).regs 0 = _
          rw [Data.set_regs_self]
          exact (X.subsetSelect_of_gt_len c (by omega)).symm⟩⟩⟩

end Papers.arxiv_2310_19702
