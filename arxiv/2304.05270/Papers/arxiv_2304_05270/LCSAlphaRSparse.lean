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
public import Papers.arxiv_2304_05270.LCSAlphaModel
public import Papers.arxiv_2304_05270.SquareSparse2D
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Dynamic 2D Square Sparse Table Word-RAM Engine for `LCS-ΣR` and `LCS-ΣL`

Implements the `O(N * (log N + 1))` dynamic 2D Range Maximum Query branch of Section 3.3
(`sec:alphc`, `main.tex:493-497`) of Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`)
for one-sided symbol gap constraints (`LCS-ΣR` and, via reversal, `LCS-ΣL`), plus shared caller
registers (`spVBase` .. `spBest`) and DP value bounds reused by `LCSAlphaTwoSparse`.

## Main definitions

* `spVBase` .. `spBest`: caller-preserved register allocation (`23..29`) over `SquareSparse2D`.
* `AlphaRReadOnly`: read-only memory invariant for `alphaRSparseCode`.
* `alphaRSparseCode`: `O(N * (log n + 1))` Word-RAM DP engine for `LCS-ΣR` / `LCS-ΣL`.

## Main results

* `alphaRDP_le_length`, `alphaDP_le_length`: DP value upper bounds `≤ |v|`.
* `exec_alphaRSparse`: exact correctness and `O(N * (log n + 1))` time certificate.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Caller Register Convention (`23..29`, preserved by `SquareSparse2D`) -/

/-- Register `23`: base address of input string `v` (length `m`). -/
public abbrev spVBase : Fin 30 := ⟨23, by decide⟩
/-- Register `24`: base address of input string `w` (length `n`). -/
public abbrev spWBase : Fin 30 := ⟨24, by decide⟩
/-- Register `25`: base address of `gc` (`LCS-ΣR`) or 4-word header (`LCS-Σ`). -/
public abbrev spGCBase : Fin 30 := ⟨25, by decide⟩
/-- Register `26`: alphabet size `σ`. -/
public abbrev spSigma : Fin 30 := ⟨26, by decide⟩
/-- Register `27`: running maximum answer `ans`. -/
public abbrev spAns : Fin 30 := ⟨27, by decide⟩
/-- Register `28`: inner symbol loop index `p < σ` (`LCS-Σ`). -/
public abbrev spLoop : Fin 30 := ⟨28, by decide⟩
/-- Register `29`: current cell value `best` (`LCS-Σ`). -/
public abbrev spBest : Fin 30 := ⟨29, by decide⟩

/-! ## Value Bounds for `alphaRDP` and `alphaDP` -/

/-- Every entry of `alphaRDP` is bounded above by `|v|`. -/
public theorem alphaRDP_le_length {v w : List ℕ} {rightFn : ℕ → GapConstraint}
    (hmn : v.length ≤ w.length) (hvalid : ∀ a ∈ v, (rightFn a).lower ≤ (rightFn a).upper)
    (i j : ℕ) : alphaRDP v w rightFn i j ≤ v.length := by
  by_cases h0 : alphaRDP v w rightFn i j = 0
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨_, _, s, hs, ev, _, _, _, _, _, _, _⟩ := alphaRDP_sound hmn hvalid i j (by omega)
    have hcard : Fintype.card (Fin s.length) ≤ Fintype.card (Fin v.length) :=
      Fintype.card_le_of_injective ev ev.injective
    simp only [Fintype.card_fin] at hcard
    omega

/-- Every entry of `alphaDP` is bounded above by `|v|`. -/
public theorem alphaDP_le_length {v w : List ℕ} {σ : ℕ} {leftFn rightFn : ℕ → GapConstraint}
    (a i j : ℕ) : alphaDP v w σ leftFn rightFn a i j ≤ v.length := by
  by_cases h0 : alphaDP v w σ leftFn rightFn a i j = 0
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨_, _, _, s, hs, ev, _, _, _, _, _, _, _⟩ :=
      alphaDP_sound (v := v) (w := w) (σ := σ) (leftFn := leftFn) (rightFn := rightFn)
        i a j (by omega)
    have hcard : Fintype.card (Fin s.length) ≤ Fintype.card (Fin v.length) :=
      Fintype.card_le_of_injective ev ev.injective
    simp only [Fintype.card_fin] at hcard
    omega

/-- Upper bound on `matMaxPrefix M n t` when every entry of `M` is `≤ B` (`0 < n`). -/
public theorem matMaxPrefix_le_of_le (M : ℕ → ℕ → ℕ) {n B : ℕ} (hn : 0 < n)
    (hB : ∀ r c, M r c ≤ B) (t : ℕ) : matMaxPrefix M n t ≤ B := by
  induction t with
  | zero => rw [matMaxPrefix_zero]; exact Nat.zero_le _
  | succ k ih =>
    have hmod : k % n < n := Nat.mod_lt k hn
    have hk_eq : (k / n) * n + k % n = k := by
      have := Nat.div_add_mod k n; rw [Nat.mul_comm]; exact this
    rw [← hk_eq, matMaxPrefix_succ M hmod, hk_eq]
    exact max_le ih (hB _ _)

/-! ## `LCS-ΣR` / `LCS-ΣL` Sparse Table Engine (`O(N * (log n + 1))`) -/

/-- One cell step `(i, j) → (i, j + 1)` of the sparse-table `LCS-ΣR` engine. -/
private def alphaRSparseCellCode : Code .standard 30 :=
  .seq (ram[
      spT0 ← spVBase + spI; spT0 ← *spT0;
      spT1 ← spWBase + spJ; spT1 ← *spT1 ])
    (.seq (.branch (.eq spT0 spT1)
        (.seq (ram[
            spT2 ← spT0 + spT0; spT2 ← spGCBase + spT2;
            spArg1 ← *spT2; spArg1 ← spArg1 + spOne;
            spT2 ← spT2 + spOne ])
          (.seq (ram[ spArg2 ← *spT2; spArg2 ← spArg2 + spOne ])
            (.seq sqSparseQueryCode
              (.seq (ram[ spArg1 ← spRes + spOne ])
                (.branch (.lt spAns spArg1)
                  (ram[ spAns ← spArg1 ])
                  (ram[ spT0 ← spZero ]))))))
        (ram[ spArg1 ← #0 ]))
      (.seq sqSparseUpdateCode
        (ram[ spJ ← spJ + spOne ])))

/-- Full `O(N * (log n + 1))` dynamic 2D square sparse table DP engine for `LCS-ΣR` / `LCS-ΣL`. -/
public def alphaRSparseCode : Code .standard 30 :=
  .seq (ram[ spI ← #0; spAns ← #0 ])
    (.loop (.lt spI spM)
      (.seq (ram[ spJ ← #0 ])
        (.seq (.loop (.lt spJ spN) alphaRSparseCellCode)
          (ram[ spI ← spI + spOne ]))))

/-- Read-only memory invariant for `alphaRSparseCode`. -/
public structure AlphaRReadOnly (vBase wBase gcBase logBase powBase tblBase : ℕ)
    (v w : List ℕ) (σ : ℕ) (rightFn : ℕ → GapConstraint) (mem : ℕ → ℕ) : Prop where
  /-- `v[i]` stored at `vBase + i`. -/
  hv : ∀ i (hi : i < v.length), mem (vBase + i) = v[i]'hi
  /-- `w[j]` stored at `wBase + j`. -/
  hw : ∀ j (hj : j < w.length), mem (wBase + j) = w[j]'hj
  /-- `rightFn a` lower/upper stored at `gcBase + 2 * a` and `+ 1`. -/
  hgc : ∀ a < σ,
    mem (gcBase + 2 * a) = (rightFn a).lower ∧ mem (gcBase + 2 * a + 1) = (rightFn a).upper
  /-- Precomputed `logTab` and `pow2Tab`. -/
  hlog : SqLogTables logBase powBase w.length mem
  /-- Disjointness of `v` from sparse table `tblBase`. -/
  hdv : vBase + v.length ≤ tblBase
  /-- Disjointness of `w` from sparse table `tblBase`. -/
  hdw : wBase + w.length ≤ tblBase
  /-- Disjointness of `gc` from sparse table `tblBase`. -/
  hdgc : gcBase + 2 * σ ≤ tblBase
  /-- Disjointness of `logTab` from sparse table `tblBase`. -/
  hdlog : logBase + (w.length + 1) ≤ tblBase
  /-- Disjointness of `pow2Tab` from sparse table `tblBase`. -/
  hdpow : powBase + (Nat.log 2 w.length + 1) ≤ tblBase

/-- Disjointness of `AlphaRReadOnly` from writes inside `Block.mk tblBase (sqSparseSize m n)`. -/
private theorem AlphaRReadOnly.of_modifies {vBase wBase gcBase logBase powBase tblBase : ℕ}
    {v w : List ℕ} {σ : ℕ} {rightFn : ℕ → GapConstraint} {m₁ m₂ : ℕ → ℕ}
    (h : AlphaRReadOnly vBase wBase gcBase logBase powBase tblBase v w σ rightFn m₁)
    (hmod : Modifies (Block.mk tblBase (sqSparseSize v.length w.length)).footprint m₁ m₂) :
    AlphaRReadOnly vBase wBase gcBase logBase powBase tblBase v w σ rightFn m₂ where
  hv i hi := by
    rw [hmod (vBase + i) (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdv; omega)]
    exact h.hv i hi
  hw j hj := by
    rw [hmod (wBase + j) (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdw; omega)]
    exact h.hw j hj
  hgc a ha := by
    rw [hmod (gcBase + 2 * a)
        (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdgc; omega),
      hmod (gcBase + 2 * a + 1)
        (by simp only [Block.mem_footprint, Block.Owns]; have := h.hdgc; omega)]
    exact h.hgc a ha
  hlog := h.hlog.of_modifies (Or.inl h.hdlog) (Or.inl h.hdpow) hmod
  hdv := h.hdv
  hdw := h.hdw
  hdgc := h.hdgc
  hdlog := h.hdlog
  hdpow := h.hdpow

/-- Execution certificate for one cell `(i, j) → (i, j + 1)` of `alphaRSparseCellCode`. -/
private theorem exec_alphaRSparseCell {vBase wBase gcBase logBase powBase tblBase σ i j width : ℕ}
    {v w : List ℕ} {rightFn : ℕ → GapConstraint} {x : Data 30}
    (hmn : v.length ≤ w.length) (hi : i < v.length) (hj : j < w.length)
    (hva : ∀ a ∈ v, a < σ) (hvalid : ∀ a < σ, (rightFn a).Valid w.length)
    (hC : SpConstEnv x) (hBase : x.regs spBase = tblBase)
    (hM : x.regs spM = v.length) (hN : x.regs spN = w.length)
    (hMN : x.regs spMN = v.length * w.length) (hK : x.regs spK = Nat.log 2 w.length)
    (hLB : x.regs spLogBase = logBase) (hPB : x.regs spPowBase = powBase)
    (hI : x.regs spI = i) (hJ : x.regs spJ = j)
    (hVB : x.regs spVBase = vBase) (hWB : x.regs spWBase = wBase)
    (hGB : x.regs spGCBase = gcBase) (_hSig : x.regs spSigma = σ)
    (hAns : x.regs spAns = matMaxPrefix (alphaRDP v w rightFn) w.length (i * w.length + j))
    (hRO : AlphaRReadOnly vBase wBase gcBase logBase powBase tblBase v w σ rightFn x.mem)
    (hPre : SqSparsePrefix tblBase v.length w.length (alphaRDP v w rightFn) i j x.mem)
    (hFit : Fits width (tblBase + sqSparseSize v.length w.length + 2 * w.length + 8))
    (hFitSym : Fits width (v[i]'hi) ∧ Fits width (w[j]'hj)) :
    ∃ y, ExecWithin width alphaRSparseCellCode x y (35 * Nat.log 2 w.length + 90) ∧
      y.regs spJ = j + 1 ∧
      y.regs spAns = matMaxPrefix (alphaRDP v w rightFn) w.length (i * w.length + j + 1) ∧
      SqSparsePrefix tblBase v.length w.length (alphaRDP v w rightFn) i (j + 1) y.mem ∧
      Modifies (Block.mk tblBase (sqSparseSize v.length w.length)).footprint x.mem y.mem ∧
      SpConstEnv y ∧
      (∀ r : Fin 30, r.1 < 12 → r ≠ spJ → y.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spAns → y.regs r = x.regs r) := by
  set m := v.length
  set n := w.length
  have hlt_v : vBase + i < tblBase := by have := hRO.hdv; omega
  have hlt_w : wBase + j < tblBase := by have := hRO.hdw; omega
  have hFv : Fits width (vBase + i) := hFit.of_le (by omega)
  have hFw : Fits width (wBase + j) := hFit.of_le (by omega)
  have hFvi : Fits width (v[i]'hi) := hFitSym.1
  have hFwj : Fits width (w[j]'hj) := hFitSym.2
  have hload : ∃ s0, ExecWithin (B := .standard) width (ram[
        spT0 ← spVBase + spI; spT0 ← *spT0;
        spT1 ← spWBase + spJ; spT1 ← *spT1 ]) x s0 4 ∧
      s0.mem = x.mem ∧ s0.regs spT0 = v[i]'hi ∧ s0.regs spT1 = w[j]'hj ∧
      (∀ r : Fin 30, r ≠ spT0 → r ≠ spT1 → s0.regs r = x.regs r) := by
    have hst : ExecWithin (B := .standard) width (ram[
        spT0 ← spVBase + spI; spT0 ← *spT0;
        spT1 ← spWBase + spJ; spT1 ← *spT1 ]) x
        ((((x.set spT0 (vBase + i)).set spT0 (v[i]'hi)).set spT1 (wBase + j)).set
          spT1 (w[j]'hj)) 4 := by
      wram_exec [hVB, hI, hRO.hv i hi, hWB, hJ, hRO.hw j hj]
    exact ⟨_, hst, rfl, rfl, rfl, fun r h0 h1 ↦ by simp [Data.set, h0, h1]⟩
  obtain ⟨s0, hs0, hs0mem, hs0T0, hs0T1, hs0Keep⟩ := hload
  have hvalid_v : ∀ a ∈ v, (rightFn a).lower ≤ (rightFn a).upper := fun a ha ↦
    (hvalid a (hva a ha)).1
  have hval_le : alphaRDP v w rightFn i j ≤ m := alphaRDP_le_length hmn hvalid_v i j
  have hFval : Fits width (alphaRDP v w rightFn i j) := hFit.of_le (by omega)
  have hmid : ∃ s1, ExecWithin (B := .standard) width
      (.branch (.eq spT0 spT1)
        (.seq (ram[
            spT2 ← spT0 + spT0; spT2 ← spGCBase + spT2;
            spArg1 ← *spT2; spArg1 ← spArg1 + spOne;
            spT2 ← spT2 + spOne ])
          (.seq (ram[ spArg2 ← *spT2; spArg2 ← spArg2 + spOne ])
            (.seq sqSparseQueryCode
              (.seq (ram[ spArg1 ← spRes + spOne ])
                (.branch (.lt spAns spArg1)
                  (ram[ spAns ← spArg1 ])
                  (ram[ spT0 ← spZero ]))))))
        (ram[ spArg1 ← #0 ])) s0 s1 72 ∧
      s1.mem = x.mem ∧ s1.regs spArg1 = alphaRDP v w rightFn i j ∧
      s1.regs spAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j + 1) ∧
      SpConstEnv s1 ∧
      (∀ r : Fin 30, r.1 < 12 → s1.regs r = x.regs r) ∧
      (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spAns → s1.regs r = x.regs r) := by
    have hs0Low : ∀ r : Fin 30, r.1 < 12 → s0.regs r = x.regs r := fun r hr ↦
      hs0Keep r (Fin.ne_of_val_ne (by change r.1 ≠ 15; omega))
        (Fin.ne_of_val_ne (by change r.1 ≠ 16; omega))
    have hs0Hi : ∀ r : Fin 30, 23 ≤ r.1 → s0.regs r = x.regs r := fun r hr ↦
      hs0Keep r (Fin.ne_of_val_ne (by change r.1 ≠ 15; omega))
        (Fin.ne_of_val_ne (by change r.1 ≠ 16; omega))
    by_cases hmatch : v[i]'hi = w[j]'hj
    · have hceq : (Cond.eq spT0 spT1).Holds s0 := by
        rw [Cond.holds_eq, hs0T0, hs0T1]; exact hmatch
      set a := v[i]'hi
      have ha_lt : a < σ := hva a (List.getElem_mem hi)
      have hac := hvalid a ha_lt
      have hgc_a := hRO.hgc a ha_lt
      have hFgc : Fits width (gcBase + (a + a) + 1) := hFit.of_le (by have := hRO.hdgc; omega)
      have hFlo : Fits width ((rightFn a).lower + 1) := hFit.of_le (by
        have := hac.1; have := hac.2; omega)
      have hFhi : Fits width ((rightFn a).upper + 1) := hFit.of_le (by have := hac.2; omega)
      have hmlo : s0.mem (gcBase + (a + a)) = (rightFn a).lower := by
        rw [hs0mem, show gcBase + (a + a) = gcBase + 2 * a by omega]; exact hgc_a.1
      have hmhi : s0.mem (gcBase + (a + a) + 1) = (rightFn a).upper := by
        rw [hs0mem, show gcBase + (a + a) + 1 = gcBase + 2 * a + 1 by omega]; exact hgc_a.2
      have hp1 : ∃ sa, ExecWithin (B := .standard) width (ram[
            spT2 ← spT0 + spT0; spT2 ← spGCBase + spT2;
            spArg1 ← *spT2; spArg1 ← spArg1 + spOne;
            spT2 ← spT2 + spOne ]) s0 sa 5 ∧
          sa.mem = x.mem ∧ sa.regs spArg1 = (rightFn a).lower + 1 ∧
          sa.regs spT2 = gcBase + (a + a) + 1 ∧
          (∀ r : Fin 30, r ≠ spT2 → r ≠ spArg1 → sa.regs r = s0.regs r) := by
        have hst : ExecWithin (B := .standard) width (ram[
            spT2 ← spT0 + spT0; spT2 ← spGCBase + spT2;
            spArg1 ← *spT2; spArg1 ← spArg1 + spOne;
            spT2 ← spT2 + spOne ]) s0
            (((((s0.set spT2 (a + a)).set spT2 (gcBase + (a + a))).set
              spArg1 (rightFn a).lower).set spArg1 ((rightFn a).lower + 1)).set
              spT2 (gcBase + (a + a) + 1)) 5 := by
          wram_exec [hs0T0, (hs0Hi spGCBase (by decide)).trans hGB, hmlo,
            (hs0Low spOne (by decide)).trans hC.hone]
        exact ⟨_, hst, hs0mem, rfl, rfl, fun r h2 ha1 ↦ by simp [Data.set, h2, ha1]⟩
      obtain ⟨sa, hsa, hsamem, hsaA1, hsaT2, hsaKeep⟩ := hp1
      have hp2 : ∃ sb, ExecWithin (B := .standard) width (ram[
            spArg2 ← *spT2; spArg2 ← spArg2 + spOne ]) sa sb 2 ∧
          sb.mem = x.mem ∧ sb.regs spArg2 = (rightFn a).upper + 1 ∧
          (∀ r : Fin 30, r ≠ spArg2 → sb.regs r = sa.regs r) := by
        have hst : ExecWithin (B := .standard) width (ram[
            spArg2 ← *spT2; spArg2 ← spArg2 + spOne ]) sa
            ((sa.set spArg2 (rightFn a).upper).set spArg2 ((rightFn a).upper + 1)) 2 := by
          wram_exec [hsaT2, hsamem.symm ▸ (hs0mem ▸ hmhi),
            (hsaKeep spOne (by decide)
              (by decide)).trans ((hs0Low spOne (by decide)).trans hC.hone)]
        exact ⟨_, hst, hsamem, rfl, fun r h2 ↦ by simp [Data.set, h2]⟩
      obtain ⟨sb, hsb, hsbmem, hsbA2, hsbKeep⟩ := hp2
      have hsbLow : ∀ r : Fin 30, r.1 < 12 → sb.regs r = x.regs r := fun r hr ↦
        (hsbKeep r (Fin.ne_of_val_ne (by change r.1 ≠ 13; omega))).trans
          ((hsaKeep r (Fin.ne_of_val_ne (by change r.1 ≠ 17; omega))
            (Fin.ne_of_val_ne (by change r.1 ≠ 12; omega))).trans (hs0Low r hr))
      have hsbHi : ∀ r : Fin 30, 23 ≤ r.1 → sb.regs r = x.regs r := fun r hr ↦
        (hsbKeep r (Fin.ne_of_val_ne (by change r.1 ≠ 13; omega))).trans
          ((hsaKeep r (Fin.ne_of_val_ne (by change r.1 ≠ 17; omega))
            (Fin.ne_of_val_ne (by change r.1 ≠ 12; omega))).trans (hs0Hi r hr))
      have hsbC : SpConstEnv sb :=
        ⟨(hsbLow spZero (by decide)).trans hC.hzero,
         (hsbLow spOne (by decide)).trans hC.hone,
         (hsbLow spTwo (by decide)).trans hC.htwo⟩
      have hFitQ : Fits width (max (tblBase + sqSparseSize m n + 2 * n + 8)
          (max (logBase + n + 4) (powBase + 2 * n + 4))) := hFit.of_le (by
        have := hRO.hdlog; have := hRO.hdpow; omega)
      obtain ⟨sc, hsc, hscmem, hscRes, hscC, hscLow, hscHi⟩ := exec_sqSparseQuery
        (M := alphaRDP v w rightFn) hmn (by omega) (by have := hac.1; omega) hi hj hsbC
        ((hsbLow spBase (by decide)).trans hBase) ((hsbLow spN (by decide)).trans hN)
        ((hsbLow spMN (by decide)).trans hMN) ((hsbLow spLogBase (by decide)).trans hLB)
        ((hsbLow spPowBase (by decide)).trans hPB) ((hsbLow spI (by decide)).trans hI)
        ((hsbLow spJ (by decide)).trans hJ)
        ((hsbKeep spArg1 (by decide)).trans hsaA1) hsbA2
        (hsbmem.symm ▸ hRO.hlog) (hsbmem.symm ▸ hPre) hFitQ
      have hdp_eq : alphaRDP v w rightFn i j =
          1 + rectWindowMax (alphaRDP v w rightFn) ((rightFn a).lower + 1) ((rightFn a).upper + 1)
            ((rightFn a).lower + 1) ((rightFn a).upper + 1) i j := by
        rw [alphaRDP_eq, dite_eq_left ⟨hi, hj⟩, ite_eq_left hmatch]
      have hadd1 : sc.regs spRes + 1 = alphaRDP v w rightFn i j := by rw [hscRes, hdp_eq]; omega
      have hinc : ExecWithin (B := .standard) width (ram[ spArg1 ← spRes + spOne ]) sc
          (sc.set spArg1 (alphaRDP v w rightFn i j)) 1 := by
        have hF1 : Fits width (sc.regs spRes + 1) := hadd1.symm ▸ hFval
        have hst : ExecWithin (B := .standard) width (ram[ spArg1 ← spRes + spOne ]) sc
            (sc.set spArg1 (sc.regs spRes + 1)) 1 := by wram_exec [hscC.hone]
        rwa [hadd1] at hst
      let sd := sc.set spArg1 (alphaRDP v w rightFn i j)
      have hsdA1 : sd.regs spArg1 = alphaRDP v w rightFn i j := rfl
      have hsdAns : sd.regs spAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j) := by
        change sc.regs spAns = _; rw [hscHi spAns (by decide), hsbHi spAns (by decide), hAns]
      have hsdLow : ∀ r : Fin 30, r.1 < 12 → sd.regs r = x.regs r := fun r hr ↦ by
        have hne : r ≠ spArg1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
        change (sc.set spArg1 _).regs r = _
        simp only [Data.set, Function.update_of_ne hne]
        exact (hscLow r (by omega)).trans (hsbLow r hr)
      have hsdHi : ∀ r : Fin 30, 23 ≤ r.1 → sd.regs r = x.regs r := fun r hr ↦ by
        have hne : r ≠ spArg1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
        change (sc.set spArg1 _).regs r = _
        simp only [Data.set, Function.update_of_ne hne]
        exact (hscHi r hr).trans (hsbHi r hr)
      have hsdC : SpConstEnv sd :=
        ⟨(hsdLow spZero (by decide)).trans hC.hzero,
         (hsdLow spOne (by decide)).trans hC.hone,
         (hsdLow spTwo (by decide)).trans hC.htwo⟩
      have hbrMax : ∃ s1, ExecWithin (B := .standard) width
            (.branch (.lt spAns spArg1) (ram[ spAns ← spArg1 ]) (ram[ spT0 ← spZero ])) sd s1 3 ∧
          s1.mem = x.mem ∧ s1.regs spArg1 = alphaRDP v w rightFn i j ∧
          s1.regs spAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j + 1) ∧
          SpConstEnv s1 ∧
          (∀ r : Fin 30, r.1 < 12 → s1.regs r = x.regs r) ∧
          (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spAns → s1.regs r = x.regs r) := by
        by_cases hlt : matMaxPrefix (alphaRDP v w rightFn) n (i * n + j) <
            alphaRDP v w rightFn i j
        · have hc : (Cond.lt spAns spArg1).Holds sd := by
            rw [Cond.holds_lt, hsdAns, hsdA1]; exact hlt
          have hmv : ExecWithin (B := .standard) width (ram[ spAns ← spArg1 ]) sd
              (sd.set spAns (alphaRDP v w rightFn i j)) 1 := by wram_exec [hsdA1]
          refine ⟨sd.set spAns (alphaRDP v w rightFn i j),
            (ExecWithin.branch_pos hc hmv).mono (by omega), hscmem.trans hsbmem, rfl,
            by rw [matMaxPrefix_succ _ hj]; simp only [Data.set, Function.update_self]; omega,
            ⟨hsdC.hzero, hsdC.hone, hsdC.htwo⟩,
            fun r hr ↦ by
              have hne : r ≠ spAns := Fin.ne_of_val_ne (by change r.1 ≠ 27; omega)
              simp only [Data.set, Function.update_of_ne hne]; exact hsdLow r hr,
            fun r hr hne ↦ by
              simp only [Data.set, Function.update_of_ne hne]; exact hsdHi r hr⟩
        · have hc : ¬(Cond.lt spAns spArg1).Holds sd := by
            rw [Cond.holds_lt, hsdAns, hsdA1]; exact hlt
          have hnoop : ExecWithin (B := .standard) width (ram[ spT0 ← spZero ]) sd
              (sd.set spT0 0) 1 := by wram_exec [hsdC.hzero]
          refine ⟨sd.set spT0 0, (ExecWithin.branch_neg hc hnoop).mono (by omega),
            hscmem.trans hsbmem, rfl,
            by rw [matMaxPrefix_succ _ hj]; change sd.regs spAns = max _ _; rw [hsdAns]; omega,
            ⟨hsdC.hzero, hsdC.hone, hsdC.htwo⟩,
            fun r hr ↦ by
              have hne : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
              simp only [Data.set, Function.update_of_ne hne]; exact hsdLow r hr,
            fun r hr _ ↦ by
              have hne : r ≠ spT0 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
              simp only [Data.set, Function.update_of_ne hne]; exact hsdHi r hr⟩
      obtain ⟨s1, hs1, hs1mem, hs1A1, hs1Ans, hs1C, hs1Low, hs1Hi⟩ := hbrMax
      exact ⟨s1, (ExecWithin.branch_pos hceq
        (hsa.seq (hsb.seq (hsc.seq (hinc.seq hs1))))).mono (by omega),
        hs1mem, hs1A1, hs1Ans, hs1C, hs1Low, hs1Hi⟩
    · have hceq : ¬(Cond.eq spT0 spT1).Holds s0 := by
        rw [Cond.holds_eq, hs0T0, hs0T1]; exact hmatch
      have h0 : ExecWithin (B := .standard) width (ram[ spArg1 ← #0 ]) s0 (s0.set spArg1 0) 1 := by
        wram_exec
      have hdp0 : alphaRDP v w rightFn i j = 0 := by
        rw [alphaRDP_eq, dite_eq_left ⟨hi, hj⟩, ite_eq_right hmatch]
      have hans_eq : (s0.set spArg1 0).regs spAns =
          matMaxPrefix (alphaRDP v w rightFn) n (i * n + j + 1) := by
        rw [matMaxPrefix_succ _ hj, hdp0]
        change s0.regs spAns = _
        rw [hs0Hi spAns (by decide), hAns]; omega
      refine ⟨s0.set spArg1 0, (ExecWithin.branch_neg hceq h0).mono (by omega), hs0mem,
        by rw [hdp0]; rfl, hans_eq,
        ⟨(hs0Low spZero (by decide)).trans hC.hzero,
         (hs0Low spOne (by decide)).trans hC.hone,
         (hs0Low spTwo (by decide)).trans hC.htwo⟩,
        fun r hr ↦ by
          have hne : r ≠ spArg1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          simp only [Data.set, Function.update_of_ne hne]; exact hs0Low r hr,
        fun r hr _ ↦ by
          have hne : r ≠ spArg1 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
          simp only [Data.set, Function.update_of_ne hne]; exact hs0Hi r hr⟩
  obtain ⟨s1, hs1, hs1mem, hs1A1, hs1Ans, hs1C, hs1Low, hs1Hi⟩ := hmid
  obtain ⟨s2, hs2, hs2Pre, hs2Mod, hs2C, hs2Low, hs2Hi⟩ := exec_sqSparseUpdate
    (M := alphaRDP v w rightFn) hi hj hs1C
    ((hs1Low spBase (by decide)).trans hBase) ((hs1Low spM (by decide)).trans hM)
    ((hs1Low spN (by decide)).trans hN) ((hs1Low spMN (by decide)).trans hMN)
    ((hs1Low spK (by decide)).trans hK) ((hs1Low spI (by decide)).trans hI)
    ((hs1Low spJ (by decide)).trans hJ) hs1A1 (hs1mem.symm ▸ hPre) hFit
  have hFj1 : Fits width (j + 1) := hFit.of_le (by omega)
  have hincJ : ExecWithin (B := .standard) width (ram[ spJ ← spJ + spOne ]) s2
      (s2.set spJ (j + 1)) 1 := by
    wram_exec [(hs2Low spJ (by decide)).trans ((hs1Low spJ (by decide)).trans hJ), hs2C.hone]
  refine ⟨s2.set spJ (j + 1), (hs0.seq (hs1.seq (hs2.seq hincJ))).mono (by omega), rfl,
    by change s2.regs spAns = _; rw [hs2Hi spAns (by decide), hs1Ans],
    hs2Pre, hs1mem ▸ hs2Mod, ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩,
    fun r hr hne ↦ by
      simp only [Data.set, Function.update_of_ne hne]
      exact (hs2Low r (by omega)).trans (hs1Low r hr),
    fun r hr hne ↦ by
      have hneJ : r ≠ spJ := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
      simp only [Data.set, Function.update_of_ne hneJ]
      exact (hs2Hi r hr).trans (hs1Hi r hr hne)⟩

/-- Full `O(N * (log n + 1))` execution certificate for `alphaRSparseCode`: computes
`matMaxPrefix (alphaRDP v w rightFn) n (m * n)` in `spAns`, modifying only
`Block.mk tblBase (sqSparseSize m n)`. -/
public theorem exec_alphaRSparse {vBase wBase gcBase logBase powBase tblBase σ width : ℕ}
    {v w : List ℕ} {rightFn : ℕ → GapConstraint} {x : Data 30}
    (_hm : 1 ≤ v.length) (hmn : v.length ≤ w.length)
    (hva : ∀ a ∈ v, a < σ) (hvalid : ∀ a < σ, (rightFn a).Valid w.length)
    (hC : SpConstEnv x) (hBase : x.regs spBase = tblBase)
    (hM : x.regs spM = v.length) (hN : x.regs spN = w.length)
    (hMN : x.regs spMN = v.length * w.length) (hK : x.regs spK = Nat.log 2 w.length)
    (hLB : x.regs spLogBase = logBase) (hPB : x.regs spPowBase = powBase)
    (hVB : x.regs spVBase = vBase) (hWB : x.regs spWBase = wBase)
    (hGB : x.regs spGCBase = gcBase) (hSig : x.regs spSigma = σ)
    (hRO : AlphaRReadOnly vBase wBase gcBase logBase powBase tblBase v w σ rightFn x.mem)
    (hFit : Fits width (tblBase + sqSparseSize v.length w.length + 2 * w.length + 8))
    (hFitV : ∀ a ∈ v, Fits width a) (hFitW : ∀ b ∈ w, Fits width b) :
    ∃ y, ExecWithin width alphaRSparseCode x y
        (v.length * (w.length * (35 * Nat.log 2 w.length + 92) + 6) + 4) ∧
      y.regs spAns = matMaxPrefix (alphaRDP v w rightFn) w.length (v.length * w.length) ∧
      Modifies (Block.mk tblBase (sqSparseSize v.length w.length)).footprint x.mem y.mem := by
  set m := v.length
  set n := w.length
  have hinit : ExecWithin (B := .standard) width (ram[ spI ← #0; spAns ← #0 ]) x
      ((x.set spI 0).set spAns 0) 2 := by wram_exec
  let s0 := (x.set spI 0).set spAns 0
  let RowInv (i : ℕ) (s : Data 30) : Prop :=
    i ≤ m ∧
    s.regs spAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n) ∧
    SqSparsePrefix tblBase m n (alphaRDP v w rightFn) i 0 s.mem ∧
    Modifies (Block.mk tblBase (sqSparseSize m n)).footprint x.mem s.mem ∧
    SpConstEnv s ∧
    (∀ r : Fin 30, r.1 < 10 → s.regs r = x.regs r) ∧
    (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spAns → s.regs r = x.regs r)
  let OuterInv (s : Data 30) : Prop := ∃ i, s.regs spI = i ∧ RowInv i s
  let OuterPhi (s : Data 30) : ℕ := (m - s.regs spI) * (n * (35 * Nat.log 2 n + 92) + 6)
  have hO0 : OuterInv s0 := ⟨0, rfl, Nat.zero_le _, by simp [s0, matMaxPrefix_zero],
    sqSparsePrefix_zero _ _ _ _ _, fun _ _ ↦ rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩,
    fun r hr ↦ by
      have h1 : r ≠ spI := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
      have h2 : r ≠ spAns := Fin.ne_of_val_ne (by change r.1 ≠ 27; omega)
      simp [s0, Data.set, h1, h2],
    fun r hr hne ↦ by
      have h1 : r ≠ spI := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
      simp [s0, Data.set, h1, hne]⟩
  obtain ⟨y, hy, hOy, hstop⟩ := ExecWithin.loop_potential (w := width) (cond := .lt spI spM)
    (body := .seq (ram[ spJ ← #0 ])
      (.seq (.loop (.lt spJ spN) alphaRSparseCellCode) (ram[ spI ← spI + spOne ])))
    OuterInv OuterPhi
    (fun s hOs hc ↦ by
      rcases hOs with ⟨i, hsI, hile, hsAns, hsPre, hsMod, hsC, hsLow, hsHi⟩
      have hi : i < m := by rw [Cond.holds_lt, hsI, hsLow spM (by decide), hM] at hc; exact hc
      have hj0 : ExecWithin (B := .standard) width (ram[ spJ ← #0 ]) s (s.set spJ 0) 1 := by
        wram_exec
      let sa := s.set spJ 0
      let ColInv (j : ℕ) (t : Data 30) : Prop :=
        j ≤ n ∧
        t.regs spAns = matMaxPrefix (alphaRDP v w rightFn) n (i * n + j) ∧
        SqSparsePrefix tblBase m n (alphaRDP v w rightFn) i j t.mem ∧
        Modifies (Block.mk tblBase (sqSparseSize m n)).footprint x.mem t.mem ∧
        SpConstEnv t ∧
        t.regs spI = i ∧
        (∀ r : Fin 30, r.1 < 10 → t.regs r = x.regs r) ∧
        (∀ r : Fin 30, 23 ≤ r.1 → r ≠ spAns → t.regs r = x.regs r)
      let InnerInv (t : Data 30) : Prop := ∃ j, t.regs spJ = j ∧ ColInv j t
      let InnerPhi (t : Data 30) : ℕ := (n - t.regs spJ) * (35 * Nat.log 2 n + 92)
      have hI0 : InnerInv sa := ⟨0, rfl, Nat.zero_le _, by simpa [sa] using hsAns, hsPre, hsMod,
        ⟨hsC.hzero, hsC.hone, hsC.htwo⟩, hsI,
        fun r hr ↦ by
          have h1 : r ≠ spJ := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          simp only [sa, Data.set, Function.update_of_ne h1]; exact hsLow r hr,
        fun r hr hne ↦ by
          have h1 : r ≠ spJ := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
          simp only [sa, Data.set, Function.update_of_ne h1]; exact hsHi r hr hne⟩
      obtain ⟨sb, hsb, hIsb, hstopJ⟩ := ExecWithin.loop_potential (w := width)
        (cond := .lt spJ spN) (body := alphaRSparseCellCode) InnerInv InnerPhi
        (fun t hIt hcj ↦ by
          rcases hIt with ⟨j, htJ, hjle, htAns, htPre, htMod, htC, htI, htLow, htHi⟩
          have hj : j < n := by rw [Cond.holds_lt, htJ, htLow spN (by decide), hN] at hcj; exact hcj
          obtain ⟨t', ht', ht'J, ht'Ans, ht'Pre, ht'Mod, ht'C, ht'Low, ht'Hi⟩ :=
            exec_alphaRSparseCell hmn hi hj hva hvalid htC
              ((htLow spBase (by decide)).trans hBase) ((htLow spM (by decide)).trans hM)
              ((htLow spN (by decide)).trans hN) ((htLow spMN (by decide)).trans hMN)
              ((htLow spK (by decide)).trans hK) ((htLow spLogBase (by decide)).trans hLB)
              ((htLow spPowBase (by decide)).trans hPB) htI htJ
              ((htHi spVBase (by decide) (by decide)).trans hVB)
              ((htHi spWBase (by decide) (by decide)).trans hWB)
              ((htHi spGCBase (by decide) (by decide)).trans hGB)
              ((htHi spSigma (by decide) (by decide)).trans hSig)
              htAns (hRO.of_modifies htMod) htPre hFit
              ⟨hFitV _ (List.getElem_mem hi), hFitW _ (List.getElem_mem hj)⟩
          refine ⟨t', 35 * Nat.log 2 n + 90, ht', ⟨j + 1, ht'J, by omega, ht'Ans, ht'Pre,
            fun a ha ↦ (ht'Mod a ha).trans (htMod a ha), ht'C,
            (ht'Low spI (by decide) (by decide)).trans htI,
            fun r hr ↦ (ht'Low r (by omega)
              (Fin.ne_of_val_ne (by change r.1 ≠ 11; omega))).trans (htLow r hr),
            fun r hr hne ↦ (ht'Hi r hr hne).trans (htHi r hr hne)⟩, by
              dsimp only [InnerPhi]; rw [ht'J, htJ]
              have : n - j = (n - (j + 1)) + 1 := by omega
              rw [this, Nat.add_mul, Nat.one_mul]; omega⟩) hI0
      rcases hIsb with ⟨jEnd, hsbJ, hjEndLe, hsbAns, hsbPre, hsbMod, hsbC, hsbI, hsbLow, hsbHi⟩
      have hjEnd : jEnd = n := by
        rw [Cond.holds_lt, hsbJ, hsbLow spN (by decide), hN] at hstopJ; omega
      rw [hjEnd] at hsbAns hsbPre
      have hFi1 : Fits width (i + 1) := hFit.of_le (by omega)
      have hincI : ExecWithin (B := .standard) width (ram[ spI ← spI + spOne ]) sb
          (sb.set spI (i + 1)) 1 := by wram_exec [hsbI, hsbC.hone]
      have hin_mul : (i + 1) * n = i * n + n := Nat.succ_mul i n
      have hsb_m : ExecWithin width (.loop (.lt spJ spN) alphaRSparseCellCode) sa sb
          (n * (35 * Nat.log 2 n + 92) + 2) :=
        hsb.mono (by dsimp only [InnerPhi]; change (n - 0) * _ + 2 ≤ _; simp)
      refine ⟨sb.set spI (i + 1), 1 + (n * (35 * Nat.log 2 n + 92) + 2) + 1,
        (hj0.seq (hsb_m.seq hincI)).mono (by omega),
        ⟨i + 1, rfl, by omega, by rw [hin_mul]; exact hsbAns, hsbPre.nextRow, hsbMod,
          ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩,
          fun r hr ↦ by
            have h1 : r ≠ spI := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
            simp only [Data.set, Function.update_of_ne h1]; exact hsbLow r hr,
          fun r hr hne ↦ by
            have h1 : r ≠ spI := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
            simp only [Data.set, Function.update_of_ne h1]; exact hsbHi r hr hne⟩, by
          dsimp only [OuterPhi]; simp only [Data.set, Function.update_self]; rw [hsI]
          have : m - i = (m - (i + 1)) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]; omega⟩) hO0
  rcases hOy with ⟨iEnd, hyI, hiEndLe, hyAns, _, hyMod, _, hyLow, _⟩
  have hiEnd : iEnd = m := by rw [Cond.holds_lt, hyI, hyLow spM (by decide), hM] at hstop; omega
  rw [hiEnd] at hyAns
  exact ⟨y, (hinit.seq hy).mono (by
    dsimp only [OuterPhi]; rw [show s0.regs spI = 0 from rfl, Nat.sub_zero]; omega), hyAns, hyMod⟩

end Papers.arxiv_2304_05270
