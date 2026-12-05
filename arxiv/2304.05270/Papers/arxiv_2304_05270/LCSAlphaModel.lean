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

public import CslibFrontier.Computability.WordRAM.Function
public import Papers.arxiv_2304_05270.Defs
public import Papers.arxiv_2304_05270.LCSSyncModel
public import Papers.arxiv_2304_05270.MaxDeque1D
public import Papers.arxiv_2304_05270.MaxDeque2DKernels
public import Papers.arxiv_2304_05270.RAMUtil
public import Papers.arxiv_2304_05270.SquareSparse2D
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Instances, Encodings, and Pure DP Models for `LCS-ΣR`, `LCS-ΣL`, and `LCS-Σ`

Provides the Word-RAM input instances, encodings, memory-read lemmas, and exact dynamic programming
recurrences for the symbol-dependent gap-constrained LCS problems of Section 3.3 (`sec:alphc`,
`main.tex:251-260, 493-497`) of Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`).

## Main definitions

* `LCSAlphaOneSideInstance`: input instance for `LCS-ΣR` and `LCS-ΣL` over `{0, ..., σ - 1}`.
* `LCSAlphaInstance`: input instance for `LCS-Σ` with both `leftC` and `rightC`.
* `alphaRDP`: exact `m × n` DP recurrence for `LCS-ΣR` using square-window `rectWindowMax`.
* `alphaDP`, `alphaCellBest`: exact `σ × m × n` DP recurrence for `LCS-Σ`.

## Main results

* `matMaxPrefix_alphaRDP_eq_lcsAlphaRLength`: `max_{i,j} alphaRDP = lcsAlphaRLength`.
* `matMaxPrefix_alphaCellBest_eq_lcsAlphaLength`: `max_{i,j} alphaCellBest = lcsAlphaLength`.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## One-Sided Symbol-Constrained Instance (`LCS-ΣR` and `LCS-ΣL`) -/

/-- Scratch-space upper bound covering both the `O(N * σ)` multi-deque branch and the
`O(N * log N)` dynamic 2D square sparse table branch for `LCS-ΣR` and `LCS-ΣL` (including
`m + n` words to reverse `v` and `w` for `LCS-ΣL`). -/
@[expose] public def alphaOneSideTotalSize (m n σ : ℕ) : ℕ :=
  4 + 2 * m + 2 * n + 2 * σ + 2 * n + 8 +
    max (2 * σ + m * n + min σ (Nat.log 2 n + 1) * deq2DSize m n) (sqSparseSize m n) +
    2 * n + 32

/-- Explicit formula for `alphaOneSideTotalSize`. -/
public theorem alphaOneSideTotalSize_eq (m n σ : ℕ) :
    alphaOneSideTotalSize m n σ =
      4 + 2 * m + 2 * n + 2 * σ + 2 * n + 8 +
        max (2 * σ + m * n + min σ (Nat.log 2 n + 1) * deq2DSize m n) (sqSparseSize m n) +
        2 * n + 32 := rfl

/-- Well-formed input instance for `LCS-ΣR` or `LCS-ΣL` (`main.tex:255-260`) over the integer
alphabet `{0, ..., sigma - 1}` with `1 ≤ sigma` and `|v| ≤ |w|`. -/
@[ext]
public structure LCSAlphaOneSideInstance where
  /-- Shorter input string `v` (`|v| = m`). -/
  v : List ℕ
  /-- Longer input string `w` (`|w| = n ≥ m`). -/
  w : List ℕ
  /-- Alphabet size `σ ≥ 1`. -/
  sigma : ℕ
  /-- Symbol-indexed gap constraints `g(0), ..., g(σ - 1)`. -/
  gc : List GapConstraint
  /-- Length convention `|v| ≤ |w|`. -/
  hmn : v.length ≤ w.length
  /-- Nonempty alphabet `1 ≤ σ`. -/
  hsigma : 1 ≤ sigma
  /-- All symbols of `v` lie in `{0, ..., σ - 1}`. -/
  hv_alpha : ∀ a ∈ v, a < sigma
  /-- All symbols of `w` lie in `{0, ..., σ - 1}`. -/
  hw_alpha : ∀ a ∈ w, a < sigma
  /-- Exact table length `|gc| = σ`. -/
  hgc_len : gc.length = sigma
  /-- Every gap constraint is valid with respect to `|w|`. -/
  hgc_valid : ∀ c ∈ gc, c.Valid w.length

namespace LCSAlphaOneSideInstance

/-- Totalized symbol-to-constraint lookup `g : ℕ → GapConstraint`. -/
@[expose] public def gcFn (I : LCSAlphaOneSideInstance) (a : ℕ) : GapConstraint :=
  if h : a < I.gc.length then I.gc[a]'h else GapConstraint.trivial I.w.length

/-- Formula for `LCSAlphaOneSideInstance.gcFn`. -/
public theorem gcFn_eq (I : LCSAlphaOneSideInstance) (a : ℕ) :
    I.gcFn a = if h : a < I.gc.length then I.gc[a]'h else GapConstraint.trivial I.w.length := rfl

/-- Word-RAM input tape `[m, n, σ] ++ v ++ w ++ flatMap (fun c ↦ [c.lower, c.upper]) gc`. -/
@[expose] public def encode (I : LCSAlphaOneSideInstance) : List ℕ :=
  [I.v.length, I.w.length, I.sigma] ++ I.v ++ I.w ++ I.gc.flatMap fun c ↦ [c.lower, c.upper]

/-- Exact tape length `3 + |v| + |w| + 2 * σ`. -/
public theorem length_encode (I : LCSAlphaOneSideInstance) :
    I.encode.length = 3 + I.v.length + I.w.length + 2 * I.sigma := by
  simp only [encode, List.length_append, List.length_cons, List.length_nil, length_flatMap_gc,
    I.hgc_len]

/-- Sufficient word width for both branches of `LCS-ΣR` and `LCS-ΣL`. -/
@[expose] public def FitsWidth (I : LCSAlphaOneSideInstance) (w : ℕ) : Prop :=
  Fits w (alphaOneSideTotalSize I.v.length I.w.length I.sigma)

/-- Characterization of `LCSAlphaOneSideInstance.FitsWidth`. -/
public theorem fitsWidth_iff (I : LCSAlphaOneSideInstance) (w : ℕ) :
    I.FitsWidth w ↔ Fits w (alphaOneSideTotalSize I.v.length I.w.length I.sigma) := Iff.rfl

/-- Input admissibility of `LCSAlphaOneSideInstance.encode` with respect to `FitsWidth`. -/
public theorem inputAdmissible :
    InputAdmissible (fun _ (J : LCSAlphaOneSideInstance) ↦ J.encode)
      (fun J w ↦ J.FitsWidth w) := by
  intro I
  let B := alphaOneSideTotalSize I.v.length I.w.length I.sigma
  refine ⟨B, fits_self B, ?_, ?_⟩
  · apply (fits_self B).of_le
    rw [I.length_encode]; unfold B alphaOneSideTotalSize; omega
  · intro x hx
    apply (fits_self B).of_le
    simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at hx
    rcases hx with (((rfl | rfl | rfl) | hv) | hw) | ⟨c, hc, hcm⟩
    · unfold B alphaOneSideTotalSize; omega
    · unfold B alphaOneSideTotalSize; omega
    · unfold B alphaOneSideTotalSize; omega
    · have := I.hv_alpha x hv; unfold B alphaOneSideTotalSize; omega
    · have := I.hw_alpha x hw; unfold B alphaOneSideTotalSize; omega
    · have hval := I.hgc_valid c hc
      rcases hcm with rfl | rfl
      · have := hval.1; have := hval.2; unfold B alphaOneSideTotalSize; omega
      · have := hval.2; unfold B alphaOneSideTotalSize; omega

/-- Initial memory cell `1` holds `|v|`. -/
public theorem init_mem_m {r : ℕ} (I : LCSAlphaOneSideInstance) :
    (Data.init I.encode : Data r).mem 1 = I.v.length := by
  simp [Data.init, encode]

/-- Initial memory cell `2` holds `|w|`. -/
public theorem init_mem_n {r : ℕ} (I : LCSAlphaOneSideInstance) :
    (Data.init I.encode : Data r).mem 2 = I.w.length := by
  simp [Data.init, encode]

/-- Initial memory cell `3` holds `σ`. -/
public theorem init_mem_sigma {r : ℕ} (I : LCSAlphaOneSideInstance) :
    (Data.init I.encode : Data r).mem 3 = I.sigma := by
  simp [Data.init, encode]

/-- Initial memory cell `4 + i` holds `v[i]` for `i < |v|`. -/
public theorem init_mem_v {r : ℕ} (I : LCSAlphaOneSideInstance) {i : ℕ} (hi : i < I.v.length) :
    (Data.init I.encode : Data r).mem (4 + i) = I.v[i]'hi := by
  let rest := I.v ++ I.w ++ I.gc.flatMap fun c ↦ [c.lower, c.upper]
  have hsplit : I.encode = [I.v.length, I.w.length, I.sigma] ++ rest := by
    simp [encode, rest, List.append_assoc]
  rw [hsplit]
  have hlt : i < rest.length := by simp [rest]; omega
  have hr := init_mem_append_getElem (r := r) [I.v.length, I.w.length, I.sigma] rest hlt
  simp only [List.length_cons, List.length_nil] at hr
  have ha : 3 + 1 + i = 4 + i := by omega
  rw [← ha, hr]
  have hi2 : i < (I.v ++ I.w).length := by simp; omega
  simp only [rest, List.getElem_append_left hi2, List.getElem_append_left hi]

/-- Initial memory cell `4 + |v| + j` holds `w[j]` for `j < |w|`. -/
public theorem init_mem_w {r : ℕ} (I : LCSAlphaOneSideInstance) {j : ℕ} (hj : j < I.w.length) :
    (Data.init I.encode : Data r).mem (4 + I.v.length + j) = I.w[j]'hj := by
  let pfx := [I.v.length, I.w.length, I.sigma] ++ I.v
  let rest := I.w ++ I.gc.flatMap fun c ↦ [c.lower, c.upper]
  have hsplit : I.encode = pfx ++ rest := by simp [encode, pfx, rest, List.append_assoc]
  rw [hsplit]
  have hlt : j < rest.length := by simp [rest]; omega
  have hr := init_mem_append_getElem (r := r) pfx rest hlt
  have hpfx : pfx.length = 3 + I.v.length := by simp [pfx]; omega
  rw [hpfx] at hr
  have ha : 3 + I.v.length + 1 + j = 4 + I.v.length + j := by omega
  rw [← ha, hr]
  dsimp only [rest]
  exact List.getElem_append_left hj

/-- Initial memory cells `4 + |v| + |w| + 2 * a` and `+ 1` hold `gc[a].lower` and `gc[a].upper`. -/
public theorem init_mem_gc {r : ℕ} (I : LCSAlphaOneSideInstance) {a : ℕ} (ha : a < I.sigma) :
    let ha' : a < I.gc.length := I.hgc_len ▸ ha
    (Data.init I.encode : Data r).mem (4 + I.v.length + I.w.length + 2 * a) =
      (I.gc[a]'ha').lower ∧
    (Data.init I.encode : Data r).mem (4 + I.v.length + I.w.length + 2 * a + 1) =
      (I.gc[a]'ha').upper := by
  intro ha'
  let pfx := [I.v.length, I.w.length, I.sigma] ++ I.v ++ I.w
  let flat := I.gc.flatMap fun c ↦ [c.lower, c.upper]
  have hsplit : I.encode = pfx ++ flat := rfl
  rw [hsplit]
  have hfl : flat.length = 2 * I.gc.length := length_flatMap_gc I.gc
  have hlt1 : 2 * a < flat.length := by omega
  have hlt2 : 2 * a + 1 < flat.length := by omega
  have hr1 := init_mem_append_getElem (r := r) pfx flat hlt1
  have hr2 := init_mem_append_getElem (r := r) pfx flat hlt2
  have hpfx : pfx.length = 3 + I.v.length + I.w.length := by simp [pfx]; omega
  rw [hpfx] at hr1 hr2
  have ha1 : 3 + I.v.length + I.w.length + 1 + 2 * a =
      4 + I.v.length + I.w.length + 2 * a := by omega
  have ha2 : 3 + I.v.length + I.w.length + 1 + (2 * a + 1) =
      4 + I.v.length + I.w.length + 2 * a + 1 := by omega
  exact ⟨by rw [← ha1, hr1]; exact flatMap_gc_getElem_even I.gc ha',
    by rw [← ha2, hr2]; exact flatMap_gc_getElem_odd I.gc ha'⟩

end LCSAlphaOneSideInstance

/-! ## Two-Sided Symbol-Constrained Instance (`LCS-Σ`) -/

/-- Scratch-space upper bound covering both the `O(N * σ²)` multi-deque branch and the
`O(N * σ * log N)` multi-sparse-table branch for `LCS-Σ`. -/
@[expose] public def alphaTotalSize (m n σ : ℕ) : ℕ :=
  4 + m + n + 4 * σ + 2 * n + 8 +
    max (2 * (σ * σ) + σ * (m * n) + σ * min σ (Nat.log 2 n + 1) * deq2DSize m n)
      (σ * sqSparseSize m n) + 2 * n + 32

/-- Explicit formula for `alphaTotalSize`. -/
public theorem alphaTotalSize_eq (m n σ : ℕ) :
    alphaTotalSize m n σ =
      4 + m + n + 4 * σ + 2 * n + 8 +
        max (2 * (σ * σ) + σ * (m * n) + σ * min σ (Nat.log 2 n + 1) * deq2DSize m n)
          (σ * sqSparseSize m n) + 2 * n + 32 := rfl

/-- Well-formed input instance for `LCS-Σ` (`main.tex:255-259`) over `{0, ..., sigma - 1}` with
both `leftC` and `rightC` tables of length `sigma`. -/
@[ext]
public structure LCSAlphaInstance where
  /-- Shorter input string `v` (`|v| = m`). -/
  v : List ℕ
  /-- Longer input string `w` (`|w| = n ≥ m`). -/
  w : List ℕ
  /-- Alphabet size `σ ≥ 1`. -/
  sigma : ℕ
  /-- Left-endpoint symbol gap constraints `left(0), ..., left(σ - 1)`. -/
  leftC : List GapConstraint
  /-- Right-endpoint symbol gap constraints `right(0), ..., right(σ - 1)`. -/
  rightC : List GapConstraint
  /-- Length convention `|v| ≤ |w|`. -/
  hmn : v.length ≤ w.length
  /-- Nonempty alphabet `1 ≤ σ`. -/
  hsigma : 1 ≤ sigma
  /-- All symbols of `v` lie in `{0, ..., σ - 1}`. -/
  hv_alpha : ∀ a ∈ v, a < sigma
  /-- All symbols of `w` lie in `{0, ..., σ - 1}`. -/
  hw_alpha : ∀ a ∈ w, a < sigma
  /-- Exact left table length `|leftC| = σ`. -/
  hleft_len : leftC.length = sigma
  /-- Exact right table length `|rightC| = σ`. -/
  hright_len : rightC.length = sigma
  /-- Every left gap constraint is valid with respect to `|w|`. -/
  hleft_valid : ∀ c ∈ leftC, c.Valid w.length
  /-- Every right gap constraint is valid with respect to `|w|`. -/
  hright_valid : ∀ c ∈ rightC, c.Valid w.length

namespace LCSAlphaInstance

/-- Totalized left-constraint lookup `left : ℕ → GapConstraint`. -/
@[expose] public def leftFn (I : LCSAlphaInstance) (a : ℕ) : GapConstraint :=
  if h : a < I.leftC.length then I.leftC[a]'h else GapConstraint.trivial I.w.length

/-- Formula for `LCSAlphaInstance.leftFn`. -/
public theorem leftFn_eq (I : LCSAlphaInstance) (a : ℕ) :
    I.leftFn a =
      if h : a < I.leftC.length then I.leftC[a]'h else GapConstraint.trivial I.w.length := rfl

/-- Totalized right-constraint lookup `right : ℕ → GapConstraint`. -/
@[expose] public def rightFn (I : LCSAlphaInstance) (a : ℕ) : GapConstraint :=
  if h : a < I.rightC.length then I.rightC[a]'h else GapConstraint.trivial I.w.length

/-- Formula for `LCSAlphaInstance.rightFn`. -/
public theorem rightFn_eq (I : LCSAlphaInstance) (a : ℕ) :
    I.rightFn a =
      if h : a < I.rightC.length then I.rightC[a]'h else GapConstraint.trivial I.w.length := rfl

/-- Word-RAM input tape `[m, n, σ] ++ v ++ w ++ flat(leftC) ++ flat(rightC)`. -/
@[expose] public def encode (I : LCSAlphaInstance) : List ℕ :=
  [I.v.length, I.w.length, I.sigma] ++ I.v ++ I.w ++
    I.leftC.flatMap (fun c ↦ [c.lower, c.upper]) ++
    I.rightC.flatMap (fun c ↦ [c.lower, c.upper])

/-- Exact tape length `3 + |v| + |w| + 4 * σ`. -/
public theorem length_encode (I : LCSAlphaInstance) :
    I.encode.length = 3 + I.v.length + I.w.length + 4 * I.sigma := by
  simp only [encode, List.length_append, List.length_cons, List.length_nil, length_flatMap_gc,
    I.hleft_len, I.hright_len]
  omega

/-- Sufficient word width for both branches of `LCS-Σ`. -/
@[expose] public def FitsWidth (I : LCSAlphaInstance) (w : ℕ) : Prop :=
  Fits w (alphaTotalSize I.v.length I.w.length I.sigma)

/-- Input admissibility of `LCSAlphaInstance.encode` with respect to `FitsWidth`. -/
public theorem inputAdmissible :
    InputAdmissible (fun _ (J : LCSAlphaInstance) ↦ J.encode) (fun J w ↦ J.FitsWidth w) := by
  intro I
  let B := alphaTotalSize I.v.length I.w.length I.sigma
  refine ⟨B, fits_self B, ?_, ?_⟩
  · apply (fits_self B).of_le
    rw [I.length_encode]; unfold B alphaTotalSize; omega
  · intro x hx
    apply (fits_self B).of_le
    simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at hx
    rcases hx with ((((rfl | rfl | rfl) | hv) | hw) | ⟨c, hc, hcm⟩) | ⟨c, hc, hcm⟩
    · unfold B alphaTotalSize; omega
    · unfold B alphaTotalSize; omega
    · unfold B alphaTotalSize; omega
    · have := I.hv_alpha x hv; unfold B alphaTotalSize; omega
    · have := I.hw_alpha x hw; unfold B alphaTotalSize; omega
    · have hval := I.hleft_valid c hc
      rcases hcm with rfl | rfl
      · have := hval.1; have := hval.2; unfold B alphaTotalSize; omega
      · have := hval.2; unfold B alphaTotalSize; omega
    · have hval := I.hright_valid c hc
      rcases hcm with rfl | rfl
      · have := hval.1; have := hval.2; unfold B alphaTotalSize; omega
      · have := hval.2; unfold B alphaTotalSize; omega

/-- Initial memory cell `1` holds `|v|`. -/
public theorem init_mem_m {r : ℕ} (I : LCSAlphaInstance) :
    (Data.init I.encode : Data r).mem 1 = I.v.length := by
  simp [Data.init, encode]

/-- Initial memory cell `2` holds `|w|`. -/
public theorem init_mem_n {r : ℕ} (I : LCSAlphaInstance) :
    (Data.init I.encode : Data r).mem 2 = I.w.length := by
  simp [Data.init, encode]

/-- Initial memory cell `3` holds `σ`. -/
public theorem init_mem_sigma {r : ℕ} (I : LCSAlphaInstance) :
    (Data.init I.encode : Data r).mem 3 = I.sigma := by
  simp [Data.init, encode]

/-- Initial memory cell `4 + i` holds `v[i]` for `i < |v|`. -/
public theorem init_mem_v {r : ℕ} (I : LCSAlphaInstance) {i : ℕ} (hi : i < I.v.length) :
    (Data.init I.encode : Data r).mem (4 + i) = I.v[i]'hi := by
  let rest := I.v ++ I.w ++ I.leftC.flatMap (fun c ↦ [c.lower, c.upper]) ++
    I.rightC.flatMap (fun c ↦ [c.lower, c.upper])
  have hsplit : I.encode = [I.v.length, I.w.length, I.sigma] ++ rest := by
    simp [encode, rest, List.append_assoc]
  rw [hsplit]
  have hlt : i < rest.length := by simp [rest]; omega
  have hr := init_mem_append_getElem (r := r) [I.v.length, I.w.length, I.sigma] rest hlt
  simp only [List.length_cons, List.length_nil] at hr
  have ha : 3 + 1 + i = 4 + i := by omega
  rw [← ha, hr]
  have hi2 : i < (I.v ++ I.w).length := by simp; omega
  have hi3 : i < (I.v ++ I.w ++ I.leftC.flatMap (fun c ↦ [c.lower, c.upper])).length := by
    simp; omega
  simp only [rest, List.getElem_append_left hi3, List.getElem_append_left hi2,
    List.getElem_append_left hi]

/-- Initial memory cell `4 + |v| + j` holds `w[j]` for `j < |w|`. -/
public theorem init_mem_w {r : ℕ} (I : LCSAlphaInstance) {j : ℕ} (hj : j < I.w.length) :
    (Data.init I.encode : Data r).mem (4 + I.v.length + j) = I.w[j]'hj := by
  let pfx := [I.v.length, I.w.length, I.sigma] ++ I.v
  let rest := I.w ++ I.leftC.flatMap (fun c ↦ [c.lower, c.upper]) ++
    I.rightC.flatMap (fun c ↦ [c.lower, c.upper])
  have hsplit : I.encode = pfx ++ rest := by simp [encode, pfx, rest, List.append_assoc]
  rw [hsplit]
  have hlt : j < rest.length := by simp [rest]; omega
  have hr := init_mem_append_getElem (r := r) pfx rest hlt
  have hpfx : pfx.length = 3 + I.v.length := by simp [pfx]; omega
  rw [hpfx] at hr
  have ha : 3 + I.v.length + 1 + j = 4 + I.v.length + j := by omega
  rw [← ha, hr]
  have hj2 : j < (I.w ++ I.leftC.flatMap (fun c ↦ [c.lower, c.upper])).length := by simp; omega
  simp only [rest, List.getElem_append_left hj2, List.getElem_append_left hj]

/-- Initial memory cells `4 + |v| + |w| + 2 * a` and `+ 1` hold `leftC[a]`. -/
public theorem init_mem_left {r : ℕ} (I : LCSAlphaInstance) {a : ℕ} (ha : a < I.sigma) :
    let ha' : a < I.leftC.length := I.hleft_len ▸ ha
    (Data.init I.encode : Data r).mem (4 + I.v.length + I.w.length + 2 * a) =
      (I.leftC[a]'ha').lower ∧
    (Data.init I.encode : Data r).mem (4 + I.v.length + I.w.length + 2 * a + 1) =
      (I.leftC[a]'ha').upper := by
  intro ha'
  let pfx := [I.v.length, I.w.length, I.sigma] ++ I.v ++ I.w
  let flatL := I.leftC.flatMap fun c ↦ [c.lower, c.upper]
  let rest := flatL ++ I.rightC.flatMap fun c ↦ [c.lower, c.upper]
  have hsplit : I.encode = pfx ++ rest := by simp [encode, pfx, rest, flatL, List.append_assoc]
  rw [hsplit]
  have hfl : flatL.length = 2 * I.leftC.length := length_flatMap_gc I.leftC
  have hlt1 : 2 * a < rest.length := by simp [rest, hfl]; omega
  have hlt2 : 2 * a + 1 < rest.length := by simp [rest, hfl]; omega
  have hr1 := init_mem_append_getElem (r := r) pfx rest hlt1
  have hr2 := init_mem_append_getElem (r := r) pfx rest hlt2
  have hpfx : pfx.length = 3 + I.v.length + I.w.length := by simp [pfx]; omega
  rw [hpfx] at hr1 hr2
  have ha1 : 3 + I.v.length + I.w.length + 1 + 2 * a =
      4 + I.v.length + I.w.length + 2 * a := by omega
  have ha2 : 3 + I.v.length + I.w.length + 1 + (2 * a + 1) =
      4 + I.v.length + I.w.length + 2 * a + 1 := by omega
  have h2a : 2 * a < flatL.length := by omega
  have h2a1 : 2 * a + 1 < flatL.length := by omega
  exact ⟨by
      rw [← ha1, hr1]; dsimp only [rest]
      rw [List.getElem_append_left h2a]; exact flatMap_gc_getElem_even I.leftC ha',
    by
      rw [← ha2, hr2]; dsimp only [rest]
      rw [List.getElem_append_left h2a1]; exact flatMap_gc_getElem_odd I.leftC ha'⟩

/-- Initial memory cells `4 + |v| + |w| + 2 * σ + 2 * a` and `+ 1` hold `rightC[a]`. -/
public theorem init_mem_right {r : ℕ} (I : LCSAlphaInstance) {a : ℕ} (ha : a < I.sigma) :
    let ha' : a < I.rightC.length := I.hright_len ▸ ha
    (Data.init I.encode : Data r).mem (4 + I.v.length + I.w.length + 2 * I.sigma + 2 * a) =
      (I.rightC[a]'ha').lower ∧
    (Data.init I.encode : Data r).mem (4 + I.v.length + I.w.length + 2 * I.sigma + 2 * a + 1) =
      (I.rightC[a]'ha').upper := by
  intro ha'
  let pfx := [I.v.length, I.w.length, I.sigma] ++ I.v ++ I.w ++
    I.leftC.flatMap fun c ↦ [c.lower, c.upper]
  let flatR := I.rightC.flatMap fun c ↦ [c.lower, c.upper]
  have hsplit : I.encode = pfx ++ flatR := rfl
  rw [hsplit]
  have hfl : flatR.length = 2 * I.rightC.length := length_flatMap_gc I.rightC
  have hlt1 : 2 * a < flatR.length := by omega
  have hlt2 : 2 * a + 1 < flatR.length := by omega
  have hr1 := init_mem_append_getElem (r := r) pfx flatR hlt1
  have hr2 := init_mem_append_getElem (r := r) pfx flatR hlt2
  have hpfx : pfx.length = 3 + I.v.length + I.w.length + 2 * I.sigma := by
    simp [pfx, I.hleft_len]; omega
  rw [hpfx] at hr1 hr2
  have ha1 : 3 + I.v.length + I.w.length + 2 * I.sigma + 1 + 2 * a =
      4 + I.v.length + I.w.length + 2 * I.sigma + 2 * a := by omega
  have ha2 : 3 + I.v.length + I.w.length + 2 * I.sigma + 1 + (2 * a + 1) =
      4 + I.v.length + I.w.length + 2 * I.sigma + 2 * a + 1 := by omega
  exact ⟨by rw [← ha1, hr1]; exact flatMap_gc_getElem_even I.rightC ha',
    by rw [← ha2, hr2]; exact flatMap_gc_getElem_odd I.rightC ha'⟩

end LCSAlphaInstance

/-! ## Order-Embedding Extension / Restriction Helpers -/

section EmbHelpers

/-- Extend an order embedding `e : Fin q ↪o Fin n` by a new strictly larger endpoint `idx < n`. -/
private def extendEmb {q n : ℕ} (e : Fin q ↪o Fin n) (idx : ℕ) (hidx : idx < n)
    (hgt : ∀ r : Fin q, (e r).1 < idx) : Fin (q + 1) ↪o Fin n where
  toFun r := if h : r.1 < q then e ⟨r.1, h⟩ else ⟨idx, hidx⟩
  inj' a b hab := by
    by_cases ha : a.1 < q <;> by_cases hb : b.1 < q
    · simp only [ha, hb, dite_true] at hab
      exact Fin.ext (@congrArg (Fin q) ℕ _ _ Fin.val (e.injective hab))
    · simp only [ha, hb, dite_true, dite_false] at hab
      have h1 := hgt ⟨a.1, ha⟩; have h2 : (e ⟨a.1, ha⟩).1 = idx := congrArg Fin.val hab; omega
    · simp only [ha, hb, dite_true, dite_false] at hab
      have h1 := hgt ⟨b.1, hb⟩; have h2 : idx = (e ⟨b.1, hb⟩).1 := congrArg Fin.val hab; omega
    · exact Fin.ext (by omega)
  map_rel_iff' {a b} := by
    change (if h : a.1 < q then e ⟨a.1, h⟩ else ⟨idx, hidx⟩) ≤
      (if h : b.1 < q then e ⟨b.1, h⟩ else ⟨idx, hidx⟩) ↔ a ≤ b
    by_cases ha : a.1 < q <;> by_cases hb : b.1 < q
    · simp only [ha, hb, dite_true, e.le_iff_le, Fin.le_def]
    · simp only [ha, hb, dite_true, dite_false, Fin.le_def]
      have := hgt ⟨a.1, ha⟩; omega
    · simp only [ha, hb, dite_true, dite_false, Fin.le_def]
      have := hgt ⟨b.1, hb⟩; omega
    · simp only [ha, hb, dite_false, Fin.le_def]; omega

/-- Value of `extendEmb` at an index `r < q`. -/
private theorem extendEmb_val_lt {q n : ℕ} (e : Fin q ↪o Fin n) (x : ℕ) (hx : x < n)
    (hgt : ∀ r : Fin q, (e r).1 < x) {r : ℕ} (hr : r < q) :
    (extendEmb e x hx hgt ⟨r, by omega⟩).1 = (e ⟨r, hr⟩).1 := by
  change (if h : r < q then e ⟨r, h⟩ else ⟨x, hx⟩).1 = (e ⟨r, hr⟩).1
  rw [dite_eq_left hr]

/-- Value of `extendEmb` at the last index `q`. -/
private theorem extendEmb_val_last {q n : ℕ} (e : Fin q ↪o Fin n) (x : ℕ) (hx : x < n)
    (hgt : ∀ r : Fin q, (e r).1 < x) {r : ℕ} (hr : r = q) (hrlt : r < q + 1) :
    (extendEmb e x hx hgt ⟨r, hrlt⟩).1 = x := by
  subst hr
  change (if h : r < r then e ⟨r, h⟩ else ⟨x, hx⟩).1 = x
  rw [dite_eq_right (Nat.lt_irrefl r)]

/-- Restrict an order embedding `e : Fin (q + 1) ↪o Fin n` to its first `q` elements. -/
private def initEmb {q n : ℕ} (e : Fin (q + 1) ↪o Fin n) : Fin q ↪o Fin n where
  toFun r := e ⟨r.1, by omega⟩
  inj' a b hab := by
    have := congrArg Fin.val (e.injective hab); exact Fin.ext this
  map_rel_iff' {a b} := by
    change e ⟨a.1, by omega⟩ ≤ e ⟨b.1, by omega⟩ ↔ a ≤ b
    rw [e.le_iff_le, Fin.le_def, Fin.le_def]

/-- `subseqOf x (extendEmb e idx ...)` appends `x[idx]` to `subseqOf x e`. -/
private theorem subseqOf_extendEmb {q : ℕ} (x : List ℕ) (e : Fin q ↪o Fin x.length)
    (idx : ℕ) (hidx : idx < x.length) (hgt : ∀ r : Fin q, (e r).1 < idx) :
    subseqOf x (extendEmb e idx hidx hgt) = subseqOf x e ++ [x[idx]'hidx] := by
  apply List.ext_getElem
  · simp [length_subseqOf]
  · intro r hr _
    rw [getElem_subseqOf]
    by_cases hrq : r < q
    · rw [List.getElem_append_left (by simp only [length_subseqOf]; exact hrq), getElem_subseqOf]
      change x[(if h : r < q then e ⟨r, h⟩ else ⟨idx, hidx⟩).1] = x[(e ⟨r, hrq⟩).1]
      simp [hrq]
    · have hr_eq : r = q := by simp [length_subseqOf] at hr; omega
      subst hr_eq
      rw [List.getElem_append_right (by simp [length_subseqOf])]
      change x[(if h : r < r then e ⟨r, h⟩ else ⟨idx, hidx⟩).1] = _
      simp [length_subseqOf]

/-- `subseqOf x (initEmb e)` drops the last character of `subseqOf x e`. -/
private theorem subseqOf_initEmb {q : ℕ} (x : List ℕ) (e : Fin (q + 1) ↪o Fin x.length) :
    subseqOf x (initEmb e) = (subseqOf x e).take q := by
  apply List.ext_getElem
  · simp [length_subseqOf]
  · intro r hr _
    have hrq : r < q := by simpa only [length_subseqOf] using hr
    rw [getElem_subseqOf, List.getElem_take, getElem_subseqOf]
    rfl

/-- Relating `matMaxPrefix M n t` to `Finset.sup` over `Finset.range t`. -/
private theorem matMaxPrefix_eq_sup_local (M : ℕ → ℕ → ℕ) {n : ℕ} (hn : 0 < n) (t : ℕ) :
    matMaxPrefix M n t = (Finset.range t).sup fun k ↦ M (k / n) (k % n) := by
  induction t with
  | zero => simp [matMaxPrefix_zero]
  | succ t ih =>
    have hmod : t % n < n := Nat.mod_lt t hn
    have ht_eq : (t / n) * n + t % n = t := by
      have := Nat.div_add_mod t n; rw [Nat.mul_comm]; exact this
    rw [← ht_eq, matMaxPrefix_succ M hmod, ht_eq, ih, Finset.range_add_one, Finset.sup_insert,
      max_comm]

end EmbHelpers

/-! ## Pure DP Model for `LCS-ΣR` (`main.tex:493-497`) -/

/-- Exact `m × n` dynamic programming table for `LCS-ΣR`: `alphaRDP v w rightFn i j` is the
maximum length of a common `(trivial |w|, rightFn)`-subsequence of `v` and `w` with embeddings
ending at `(i, j)` (or `0` if `v[i] ≠ w[j]` or out of bounds). -/
public def alphaRDP (v w : List ℕ) (rightFn : ℕ → GapConstraint) (i j : ℕ) : ℕ :=
  if h : i < v.length ∧ j < w.length then
    if v[i]'h.1 = w[j]'h.2 then
      let c := rightFn (v[i]'h.1)
      1 + rectWindowMax (fun r col ↦ if r < i then alphaRDP v w rightFn r col else 0)
        (c.lower + 1) (c.upper + 1) (c.lower + 1) (c.upper + 1) i j
    else 0
  else 0
termination_by i

/-- Clean unfolding equation for `alphaRDP` replacing the termination guard by `alphaRDP` itself
(since `c.lower + 1 ≥ 1` ensures every row `r` inside `rectWindowMax` satisfies `r < i`). -/
public theorem alphaRDP_eq (v w : List ℕ) (rightFn : ℕ → GapConstraint) (i j : ℕ) :
    alphaRDP v w rightFn i j =
      if h : i < v.length ∧ j < w.length then
        if v[i]'h.1 = w[j]'h.2 then
          let c := rightFn (v[i]'h.1)
          1 + rectWindowMax (alphaRDP v w rightFn)
            (c.lower + 1) (c.upper + 1) (c.lower + 1) (c.upper + 1) i j
        else 0
      else 0 := by
  conv_lhs => rw [alphaRDP]
  split_ifs with h hmatch
  · dsimp only; congr 1
    set c := rightFn (v[i]'h.1)
    simp only [rectWindowMax_eq]
    apply Finset.sup_congr rfl
    intro col _
    apply Finset.sup_congr rfl
    intro r hr
    simp only [Finset.mem_Ico] at hr
    exact ite_eq_left (by omega : r < i)
  · rfl
  · rfl

/-- Soundness of `alphaRDP`: every positive entry `p = alphaRDP v w rightFn i j` is witnessed by a
common `(trivial |w|, rightFn)`-subsequence of length `p` whose embeddings end at `(i, j)`. -/
public theorem alphaRDP_sound {v w : List ℕ} {rightFn : ℕ → GapConstraint}
    (hmn : v.length ≤ w.length)
    (hvalid : ∀ a ∈ v, (rightFn a).lower ≤ (rightFn a).upper) :
    ∀ i j (hpos : 0 < alphaRDP v w rightFn i j),
      ∃ _ : i < v.length, ∃ _ : j < w.length,
        ∃ (s : List ℕ) (hs : s.length = alphaRDP v w rightFn i j)
          (ev : Fin s.length ↪o Fin v.length) (ew : Fin s.length ↪o Fin w.length),
          subseqOf v ev = s ∧ subseqOf w ew = s ∧
          SatisfiesAlphaGC (fun _ ↦ GapConstraint.trivial w.length) rightFn v ev ∧
          SatisfiesAlphaGC (fun _ ↦ GapConstraint.trivial w.length) rightFn w ew ∧
          (ev ⟨s.length - 1, by omega⟩).1 = i ∧ (ew ⟨s.length - 1, by omega⟩).1 = j := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro j hpos
    have hdp_eq := alphaRDP_eq v w rightFn i j
    have hpos' := hpos
    rw [hdp_eq] at hpos'
    by_cases h : i < v.length ∧ j < w.length
    · rw [dite_eq_left h] at hpos'
      by_cases hmatch : v[i]'h.1 = w[j]'h.2
      · rw [ite_eq_left hmatch] at hpos'
        set c := rightFn (v[i]'h.1)
        set q := rectWindowMax (alphaRDP v w rightFn) (c.lower + 1) (c.upper + 1)
          (c.lower + 1) (c.upper + 1) i j
        have hdp_val : alphaRDP v w rightFn i j = 1 + q := by
          rw [hdp_eq, dite_eq_left h, ite_eq_left hmatch]
        by_cases hq0 : q = 0
        · let ev : Fin 1 ↪o Fin v.length :=
            ⟨⟨fun _ ↦ ⟨i, h.1⟩, fun a b _ ↦ Subsingleton.elim a b⟩,
             fun {a b} ↦ by simp [Subsingleton.elim a b]⟩
          let ew : Fin 1 ↪o Fin w.length :=
            ⟨⟨fun _ ↦ ⟨j, h.2⟩, fun a b _ ↦ Subsingleton.elim a b⟩,
             fun {a b} ↦ by simp [Subsingleton.elim a b]⟩
          refine ⟨h.1, h.2, [v[i]'h.1], by simp [hdp_val, hq0], ev, ew, ?_, ?_,
            fun _ hr ↦ by simp at hr, fun _ hr ↦ by simp at hr, rfl, rfl⟩
          · apply List.ext_getElem (by simp [length_subseqOf])
            intro r hr _; have hr0 : r = 0 := by
              simp [length_subseqOf] at hr; omega
            subst hr0; rw [getElem_subseqOf]; rfl
          · apply List.ext_getElem (by simp [length_subseqOf])
            intro r hr _; have hr0 : r = 0 := by
              simp [length_subseqOf] at hr; omega
            subst hr0; rw [getElem_subseqOf]; exact hmatch.symm
        · have hqpos : 0 < q := by omega
          have hlu : c.lower + 1 ≤ c.upper + 1 := by
            dsimp only [c]; have := hvalid (v[i]'h.1) (List.getElem_mem h.1); omega
          obtain ⟨i', j', hi'1, hi'2, hj'1, hj'2, hval_eq⟩ :=
            exists_eq_rectWindowMax (M := alphaRDP v w rightFn)
              (by omega) hlu (by omega) hlu hqpos
          have hi'_lt : i' < i := by omega
          have hpos_rec : 0 < alphaRDP v w rightFn i' j' := hval_eq ▸ hqpos
          obtain ⟨hi'_len, hj'_len, s', hs', ev', ew', hev', hew', hsatv', hsatw', hendv, hendw⟩ :=
            ih i' hi'_lt j' hpos_rec
          have hgtv : ∀ r : Fin s'.length, (ev' r).1 < i := fun r ↦ by
            have hle : r ≤ ⟨s'.length - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
            have h1 : (ev' r).1 ≤ (ev' ⟨s'.length - 1, by omega⟩).1 := ev'.monotone hle
            omega
          have hgtw : ∀ r : Fin s'.length, (ew' r).1 < j := fun r ↦ by
            have hle : r ≤ ⟨s'.length - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
            have h1 : (ew' r).1 ≤ (ew' ⟨s'.length - 1, by omega⟩).1 := ew'.monotone hle
            omega
          let s := s' ++ [v[i]'h.1]
          have hslen : s.length = alphaRDP v w rightFn i j := by
            rw [hdp_val]; simp [s, hs', hval_eq]; omega
          let ev0 := extendEmb ev' i h.1 hgtv
          let ew0 := extendEmb ew' j h.2 hgtw
          let ev : Fin s.length ↪o Fin v.length :=
            (Fin.castOrderIso (by simp [s] : s.length = s'.length + 1)).toOrderEmbedding.trans ev0
          let ew : Fin s.length ↪o Fin w.length :=
            (Fin.castOrderIso (by simp [s] : s.length = s'.length + 1)).toOrderEmbedding.trans ew0
          have hev_sub : subseqOf v ev = s := by
            apply List.ext_getElem (by simp [length_subseqOf])
            intro r hr _
            rw [getElem_subseqOf]
            have hsub := subseqOf_extendEmb v ev' i h.1 hgtv
            rw [hev'] at hsub
            have := congrArg (fun l ↦ l[r]?) hsub
            have hr' : r < s'.length + 1 := by simp [s] at hr; omega
            rw [List.getElem?_eq_getElem (by simp [length_subseqOf]; omega),
              List.getElem?_eq_getElem (by simp; omega),
              Option.some.injEq, getElem_subseqOf] at this
            exact this
          have hew_sub : subseqOf w ew = s := by
            apply List.ext_getElem (by simp [length_subseqOf])
            intro r hr _
            rw [getElem_subseqOf]
            have hsub := subseqOf_extendEmb w ew' j h.2 hgtw
            rw [hew', ← hmatch] at hsub
            have := congrArg (fun l ↦ l[r]?) hsub
            have hr' : r < s'.length + 1 := by
              simp [length_subseqOf, s] at hr; omega
            rw [List.getElem?_eq_getElem (by simp [length_subseqOf]; omega),
              List.getElem?_eq_getElem (by simp; omega),
              Option.some.injEq, getElem_subseqOf] at this
            exact this
          refine ⟨h.1, h.2, s, hslen, ev, ew, hev_sub, hew_sub, ?_, ?_, ?_, ?_⟩
          · intro r hr
            have hr' : r + 1 < s'.length + 1 := by simp [s] at hr; omega
            by_cases hlast : r + 1 = s'.length
            · have hrlt : r < s'.length := by omega
              have he1 : (ev ⟨r, by omega⟩).1 = i' := by
                change (extendEmb ev' i h.1 hgtv ⟨r, by omega⟩).1 = i'
                rw [extendEmb_val_lt ev' i h.1 hgtv hrlt]
                have hreq : (⟨r, hrlt⟩ : Fin s'.length) = ⟨s'.length - 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hreq]; exact hendv
              have he2 : (ev ⟨r + 1, hr⟩).1 = i := by
                change (extendEmb ev' i h.1 hgtv ⟨r + 1, by omega⟩).1 = i
                exact extendEmb_val_last ev' i h.1 hgtv hlast hr'
              have hgap : gapLen ev r hr = i - i' - 1 := by simp only [gapLen_eq]; rw [he1, he2]
              rw [hgap]
              refine ⟨⟨Nat.zero_le _, by simp only [GapConstraint.trivial_upper]; omega⟩, ?_⟩
              have hsym : v[(ev ⟨r + 1, hr⟩).1]'(ev ⟨r + 1, hr⟩).2 = v[i]'h.1 := by congr 1
              rw [hsym]
              dsimp only [c] at hi'1 hi'2
              exact ⟨by omega, by omega⟩
            · have hr1 : r + 1 < s'.length := by omega
              have hsat_r := hsatv' r hr1
              have he1 : (ev ⟨r, by omega⟩).1 = (ev' ⟨r, by omega⟩).1 := by
                change (extendEmb ev' i h.1 hgtv ⟨r, by omega⟩).1 = _
                exact extendEmb_val_lt ev' i h.1 hgtv (by omega)
              have he2 : (ev ⟨r + 1, hr⟩).1 = (ev' ⟨r + 1, hr1⟩).1 := by
                change (extendEmb ev' i h.1 hgtv ⟨r + 1, by omega⟩).1 = _
                exact extendEmb_val_lt ev' i h.1 hgtv hr1
              have hgap : gapLen ev r hr = gapLen ev' r hr1 := by
                simp only [gapLen_eq]; rw [he1, he2]
              rw [hgap]
              have hsym2 : v[(ev ⟨r + 1, hr⟩).1]'(ev ⟨r + 1, hr⟩).2 =
                  v[(ev' ⟨r + 1, hr1⟩).1]'(ev' ⟨r + 1, hr1⟩).2 := by congr 1
              rw [hsym2]; exact hsat_r
          · intro r hr
            have hr' : r + 1 < s'.length + 1 := by simp [s] at hr; omega
            by_cases hlast : r + 1 = s'.length
            · have hrlt : r < s'.length := by omega
              have he1 : (ew ⟨r, by omega⟩).1 = j' := by
                change (extendEmb ew' j h.2 hgtw ⟨r, by omega⟩).1 = j'
                rw [extendEmb_val_lt ew' j h.2 hgtw hrlt]
                have hreq : (⟨r, hrlt⟩ : Fin s'.length) = ⟨s'.length - 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hreq]; exact hendw
              have he2 : (ew ⟨r + 1, hr⟩).1 = j := by
                change (extendEmb ew' j h.2 hgtw ⟨r + 1, by omega⟩).1 = j
                exact extendEmb_val_last ew' j h.2 hgtw hlast hr'
              have hgap : gapLen ew r hr = j - j' - 1 := by simp only [gapLen_eq]; rw [he1, he2]
              rw [hgap]
              refine ⟨⟨Nat.zero_le _, by simp only [GapConstraint.trivial_upper]; omega⟩, ?_⟩
              have hsym : w[(ew ⟨r + 1, hr⟩).1]'(ew ⟨r + 1, hr⟩).2 = v[i]'h.1 := by
                rw [hmatch]; congr 1
              rw [hsym]
              dsimp only [c] at hj'1 hj'2
              exact ⟨by omega, by omega⟩
            · have hr1 : r + 1 < s'.length := by omega
              have hsat_r := hsatw' r hr1
              have he1 : (ew ⟨r, by omega⟩).1 = (ew' ⟨r, by omega⟩).1 := by
                change (extendEmb ew' j h.2 hgtw ⟨r, by omega⟩).1 = _
                exact extendEmb_val_lt ew' j h.2 hgtw (by omega)
              have he2 : (ew ⟨r + 1, hr⟩).1 = (ew' ⟨r + 1, hr1⟩).1 := by
                change (extendEmb ew' j h.2 hgtw ⟨r + 1, by omega⟩).1 = _
                exact extendEmb_val_lt ew' j h.2 hgtw hr1
              have hgap : gapLen ew r hr = gapLen ew' r hr1 := by
                simp only [gapLen_eq]; rw [he1, he2]
              rw [hgap]
              have hsym2 : w[(ew ⟨r + 1, hr⟩).1]'(ew ⟨r + 1, hr⟩).2 =
                  w[(ew' ⟨r + 1, hr1⟩).1]'(ew' ⟨r + 1, hr1⟩).2 := by congr 1
              rw [hsym2]; exact hsat_r
          · change (extendEmb ev' i h.1 hgtv ⟨s.length - 1, by simp [s]⟩).1 = i
            exact extendEmb_val_last ev' i h.1 hgtv (by simp [s]) (by simp [s])
          · change (extendEmb ew' j h.2 hgtw ⟨s.length - 1, by simp [s]⟩).1 = j
            exact extendEmb_val_last ew' j h.2 hgtw (by simp [s]) (by simp [s])
      · rw [ite_eq_right hmatch] at hpos'; omega
    · rw [dite_eq_right h] at hpos'; omega

/-- Two embeddings realizing the same nonempty subsequence `s` agree on their last letter. -/
private theorem subseqOf_last_match {v w s : List ℕ} (hs : 0 < s.length)
    (ev : Fin s.length ↪o Fin v.length) (ew : Fin s.length ↪o Fin w.length)
    (hev : subseqOf v ev = s) (hew : subseqOf w ew = s) :
    v[(ev ⟨s.length - 1, by omega⟩).1]'(ev ⟨s.length - 1, by omega⟩).2 =
      w[(ew ⟨s.length - 1, by omega⟩).1]'(ew ⟨s.length - 1, by omega⟩).2 := by
  have hv1 := congrArg (fun l ↦ l[s.length - 1]?) hev
  have hw1 := congrArg (fun l ↦ l[s.length - 1]?) hew
  rw [List.getElem?_eq_getElem (by rw [length_subseqOf]; omega),
    List.getElem?_eq_getElem (by omega), Option.some.injEq, getElem_subseqOf] at hv1 hw1
  exact hv1.trans hw1.symm

/-- Completeness of `alphaRDP`: every common `(trivial |w|, rightFn)`-subsequence of length `k ≥ 1`
with embeddings ending at `(i, j)` satisfies `k ≤ alphaRDP v w rightFn i j`. -/
public theorem alphaRDP_complete {v w : List ℕ} {rightFn : ℕ → GapConstraint} :
    ∀ {k : ℕ} (hk : 1 ≤ k) {s : List ℕ} (hs : s.length = k)
      (ev : Fin s.length ↪o Fin v.length) (ew : Fin s.length ↪o Fin w.length),
      subseqOf v ev = s → subseqOf w ew = s →
      SatisfiesAlphaGC (fun _ ↦ GapConstraint.trivial w.length) rightFn v ev →
      SatisfiesAlphaGC (fun _ ↦ GapConstraint.trivial w.length) rightFn w ew →
      k ≤ alphaRDP v w rightFn (ev ⟨s.length - 1, by omega⟩).1
        (ew ⟨s.length - 1, by omega⟩).1 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ q ih =>
    intro _ s hs ev ew hev hew hsatv hsatw
    set i := (ev ⟨s.length - 1, by omega⟩).1
    set j := (ew ⟨s.length - 1, by omega⟩).1
    have hi : i < v.length := (ev ⟨s.length - 1, by omega⟩).2
    have hj : j < w.length := (ew ⟨s.length - 1, by omega⟩).2
    have hmatch : v[i]'hi = w[j]'hj := subseqOf_last_match (by omega) ev ew hev hew
    rw [alphaRDP_eq, dite_eq_left ⟨hi, hj⟩, ite_eq_left hmatch]
    by_cases hq0 : q = 0
    · subst hq0; dsimp only; omega
    · have hq1 : 1 ≤ q := by omega
      let s' := s.take q
      have hs' : s'.length = q := by simp [s', hs]
      let ev' : Fin s'.length ↪o Fin v.length :=
        (Fin.castOrderIso hs').toOrderEmbedding.trans
          (initEmb ((Fin.castOrderIso hs.symm).toOrderEmbedding.trans ev))
      let ew' : Fin s'.length ↪o Fin w.length :=
        (Fin.castOrderIso hs').toOrderEmbedding.trans
          (initEmb ((Fin.castOrderIso hs.symm).toOrderEmbedding.trans ew))
      have hev' : subseqOf v ev' = s' := by
        apply List.ext_getElem (by simp [length_subseqOf, hs'])
        intro r hr _
        rw [getElem_subseqOf]
        have hrq : r < q := by simpa only [length_subseqOf, hs'] using hr
        have := congrArg (fun l ↦ l[r]?) hev
        rw [List.getElem?_eq_getElem (by simp [length_subseqOf]; omega),
          List.getElem?_eq_getElem (by omega), Option.some.injEq, getElem_subseqOf] at this
        simpa [s', ev', initEmb] using this
      have hew' : subseqOf w ew' = s' := by
        apply List.ext_getElem (by simp [length_subseqOf, hs'])
        intro r hr _
        rw [getElem_subseqOf]
        have hrq : r < q := by simpa only [length_subseqOf, hs'] using hr
        have := congrArg (fun l ↦ l[r]?) hew
        rw [List.getElem?_eq_getElem (by simp [length_subseqOf]; omega),
          List.getElem?_eq_getElem (by omega), Option.some.injEq, getElem_subseqOf] at this
        simpa [s', ew', initEmb] using this
      have hsatv' : SatisfiesAlphaGC (fun _ ↦ GapConstraint.trivial w.length) rightFn v ev' :=
        fun r hr ↦ hsatv r (by omega)
      have hsatw' : SatisfiesAlphaGC (fun _ ↦ GapConstraint.trivial w.length) rightFn w ew' :=
        fun r hr ↦ hsatw r (by omega)
      have hih := ih hq1 hs' ev' ew' hev' hew' hsatv' hsatw'
      set i' := (ev' ⟨s'.length - 1, by omega⟩).1
      set j' := (ew' ⟨s'.length - 1, by omega⟩).1
      have hlast_idx : q - 1 + 1 < s.length := by omega
      have hgapv := (hsatv (q - 1) hlast_idx).2
      have hgapw := (hsatw (q - 1) hlast_idx).2
      have hi'_eq : (ev ⟨q - 1, by omega⟩).1 = i' :=
        congrArg (fun x ↦ (ev x).1) (Fin.ext (by simp [hs']))
      have hi_eq : (ev ⟨q - 1 + 1, hlast_idx⟩).1 = i :=
        congrArg (fun x ↦ (ev x).1) (Fin.ext (show q - 1 + 1 = s.length - 1 by omega))
      have hj'_eq : (ew ⟨q - 1, by omega⟩).1 = j' :=
        congrArg (fun x ↦ (ew x).1) (Fin.ext (by simp [hs']))
      have hj_eq : (ew ⟨q - 1 + 1, hlast_idx⟩).1 = j :=
        congrArg (fun x ↦ (ew x).1) (Fin.ext (show q - 1 + 1 = s.length - 1 by omega))
      have hi'_lt : i' < i := by
        rw [← hi'_eq, ← hi_eq]
        exact ev.strictMono (show (⟨q - 1, by omega⟩ : Fin s.length) < ⟨q - 1 + 1, hlast_idx⟩ from
          Fin.mk_lt_mk.mpr (by omega))
      have hj'_lt : j' < j := by
        rw [← hj'_eq, ← hj_eq]
        exact ew.strictMono (show (⟨q - 1, by omega⟩ : Fin s.length) < ⟨q - 1 + 1, hlast_idx⟩ from
          Fin.mk_lt_mk.mpr (by omega))
      have hgv : (rightFn (v[i]'hi)).Contains (i - i' - 1) := by
        have hsym : v[(ev ⟨q - 1 + 1, hlast_idx⟩).1]'(ev ⟨q - 1 + 1, hlast_idx⟩).2 = v[i]'hi := by
          congr 1
        have hg : gapLen ev (q - 1) hlast_idx = i - i' - 1 := by
          simp only [gapLen_eq]; rw [hi'_eq, hi_eq]
        rwa [hsym, hg] at hgapv
      have hgw : (rightFn (v[i]'hi)).Contains (j - j' - 1) := by
        have hsym : w[(ew ⟨q - 1 + 1, hlast_idx⟩).1]'(ew ⟨q - 1 + 1, hlast_idx⟩).2 = v[i]'hi := by
          rw [hmatch]; congr 1
        have hg : gapLen ew (q - 1) hlast_idx = j - j' - 1 := by
          simp only [gapLen_eq]; rw [hj'_eq, hj_eq]
        rwa [hsym, hg] at hgapw
      have hwin := le_rectWindowMax (M := alphaRDP v w rightFn)
        (l₁ := (rightFn (v[i]'hi)).lower + 1) (u₁ := (rightFn (v[i]'hi)).upper + 1)
        (l₂ := (rightFn (v[i]'hi)).lower + 1) (u₂ := (rightFn (v[i]'hi)).upper + 1)
        (i := i) (j := j) (r := i') (c := j')
        (by have := hgv.1; omega) (by have := hgv.2; omega)
        (by have := hgw.1; omega) (by have := hgw.2; omega)
      dsimp only; omega

/-- Exact equality `matMaxPrefix (alphaRDP v w rightFn) |w| (|v| * |w|) = lcsAlphaRLength`. -/
public theorem matMaxPrefix_alphaRDP_eq_lcsAlphaRLength {v w : List ℕ}
    {rightFn : ℕ → GapConstraint} (hmn : v.length ≤ w.length)
    (hvalid : ∀ a ∈ v, (rightFn a).lower ≤ (rightFn a).upper) :
    matMaxPrefix (alphaRDP v w rightFn) w.length (v.length * w.length) =
      lcsAlphaRLength v w rightFn := by
  by_cases hn0 : w.length = 0
  · have hm0 : v.length = 0 := by omega
    rw [hm0, Nat.zero_mul, matMaxPrefix_zero]
    have := lcsAlphaLength_le_left v w (fun _ ↦ GapConstraint.trivial w.length) rightFn
    simp only [lcsAlphaRLength_eq]; omega
  · have hn : 0 < w.length := by omega
    have hsup_eq := matMaxPrefix_eq_sup_local (alphaRDP v w rightFn) hn (v.length * w.length)
    apply (lcsAlphaLength_eq_of_isGreatest ?_).symm
    rw [hsup_eq]
    refine ⟨?_, ?_⟩
    · by_cases h0 : ((Finset.range (v.length * w.length)).sup fun t ↦
          alphaRDP v w rightFn (t / w.length) (t % w.length)) = 0
      · rw [h0]; exact ⟨[], rfl, isAlphaGCSubseq_nil _ _ _, isAlphaGCSubseq_nil _ _ _⟩
      · have hpos : 0 < ((Finset.range (v.length * w.length)).sup fun t ↦
            alphaRDP v w rightFn (t / w.length) (t % w.length)) := by omega
        have hne : (Finset.range (v.length * w.length)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hpos; simp at hpos
        obtain ⟨t, _, hteq⟩ := Finset.exists_mem_eq_sup (Finset.range (v.length * w.length))
          hne (fun t ↦ alphaRDP v w rightFn (t / w.length) (t % w.length))
        obtain ⟨_, _, s, hs, ev, ew, hev, hew, hsatv, hsatw, _, _⟩ :=
          alphaRDP_sound hmn hvalid (t / w.length) (t % w.length) (hteq.symm ▸ hpos)
        exact ⟨s, hs.trans hteq.symm, ⟨ev, hev, hsatv⟩, ⟨ew, hew, hsatw⟩⟩
    · rintro k ⟨s, rfl, ⟨ev, hev, hsatv⟩, ⟨ew, hew, hsatw⟩⟩
      by_cases hk0 : s.length = 0
      · rw [hk0]; exact Nat.zero_le _
      · have hle := alphaRDP_complete (by omega) rfl ev ew hev hew hsatv hsatw
        set i := (ev ⟨s.length - 1, by omega⟩).1
        set j := (ew ⟨s.length - 1, by omega⟩).1
        have hi : i < v.length := (ev ⟨s.length - 1, by omega⟩).2
        have hj : j < w.length := (ew ⟨s.length - 1, by omega⟩).2
        have hidx : i * w.length + j < v.length * w.length := matIdx_lt hi hj
        have hdiv : (i * w.length + j) / w.length = i := by
          rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
        have hmod : (i * w.length + j) % w.length = j := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        refine hle.trans ?_
        have hsup := Finset.le_sup (f := fun t ↦
          alphaRDP v w rightFn (t / w.length) (t % w.length)) (Finset.mem_range.mpr hidx)
        simpa only [hdiv, hmod] using hsup

/-! ## Pure DP Model for `LCS-Σ` (`main.tex:493-497`) -/

/-- Auxiliary row-indexed recursion for `alphaDP` (terminates structurally on `i`). -/
private def alphaDPAux (v w : List ℕ) (σ : ℕ) (leftFn rightFn : ℕ → GapConstraint)
    (i a j : ℕ) : ℕ :=
  if h : i < v.length ∧ j < w.length then
    if v[i]'h.1 = w[j]'h.2 ∧ v[i]'h.1 = a then
      1 + (Finset.range σ).sup fun p ↦
        let lo := max (leftFn p).lower (rightFn a).lower
        let hi := min (leftFn p).upper (rightFn a).upper
        if lo ≤ hi then
          rectWindowMax (fun r col ↦ if r < i then alphaDPAux v w σ leftFn rightFn r p col else 0)
            (lo + 1) (hi + 1) (lo + 1) (hi + 1) i j
        else 0
    else 0
  else 0
termination_by i

/-- Exact `σ × m × n` DP table for `LCS-Σ`: `alphaDP v w σ leftFn rightFn a i j` is the maximum
length of a common `(leftFn, rightFn)`-subsequence ending at `(i, j)` with `v[i] = w[j] = a`
(and `0` otherwise). -/
public def alphaDP (v w : List ℕ) (σ : ℕ) (leftFn rightFn : ℕ → GapConstraint)
    (a i j : ℕ) : ℕ :=
  alphaDPAux v w σ leftFn rightFn i a j

/-- Clean unfolding equation for `alphaDP` without the termination guard. -/
public theorem alphaDP_eq (v w : List ℕ) (σ : ℕ) (leftFn rightFn : ℕ → GapConstraint)
    (a i j : ℕ) :
    alphaDP v w σ leftFn rightFn a i j =
      if h : i < v.length ∧ j < w.length then
        if v[i]'h.1 = w[j]'h.2 ∧ v[i]'h.1 = a then
          1 + (Finset.range σ).sup fun p ↦
            let lo := max (leftFn p).lower (rightFn a).lower
            let hi := min (leftFn p).upper (rightFn a).upper
            if lo ≤ hi then
              rectWindowMax (alphaDP v w σ leftFn rightFn p)
                (lo + 1) (hi + 1) (lo + 1) (hi + 1) i j
            else 0
        else 0
      else 0 := by
  unfold alphaDP
  conv_lhs => rw [alphaDPAux]
  split_ifs with h hmatch
  · congr 1
    apply Finset.sup_congr rfl
    intro p _
    dsimp only
    split_ifs with hle
    · simp only [rectWindowMax_eq]
      apply Finset.sup_congr rfl
      intro col _
      apply Finset.sup_congr rfl
      intro r hr
      simp only [Finset.mem_Ico] at hr
      exact ite_eq_left (by omega : r < i)
    · rfl
  · rfl
  · rfl

/-- If `alphaDP v w σ leftFn rightFn a i j > 0`, then `i < |v|`, `j < |w|`, and
`v[i] = w[j] = a`. -/
public theorem alphaDP_pos_props {v w : List ℕ} {σ : ℕ} {leftFn rightFn : ℕ → GapConstraint}
    {a i j : ℕ} (hpos : 0 < alphaDP v w σ leftFn rightFn a i j) :
    ∃ hi : i < v.length, ∃ hj : j < w.length, v[i]'hi = w[j]'hj ∧ v[i]'hi = a := by
  rw [alphaDP_eq] at hpos
  by_cases h : i < v.length ∧ j < w.length
  · rw [dite_eq_left h] at hpos
    by_cases hm : v[i]'h.1 = w[j]'h.2 ∧ v[i]'h.1 = a
    · exact ⟨h.1, h.2, hm.1, hm.2⟩
    · rw [ite_eq_right hm] at hpos; omega
  · rw [dite_eq_right h] at hpos; omega

/-- Soundness of `alphaDP`: every positive entry `p = alphaDP v w σ leftFn rightFn a i j` is
witnessed by a common `(leftFn, rightFn)`-subsequence of length `p` ending at `(i, j)`. -/
public theorem alphaDP_sound {v w : List ℕ} {σ : ℕ} {leftFn rightFn : ℕ → GapConstraint} :
    ∀ i a j (hpos : 0 < alphaDP v w σ leftFn rightFn a i j),
      ∃ hi : i < v.length, ∃ _ : j < w.length, v[i]'hi = a ∧
        ∃ (s : List ℕ) (hs : s.length = alphaDP v w σ leftFn rightFn a i j)
          (ev : Fin s.length ↪o Fin v.length) (ew : Fin s.length ↪o Fin w.length),
          subseqOf v ev = s ∧ subseqOf w ew = s ∧
          SatisfiesAlphaGC leftFn rightFn v ev ∧
          SatisfiesAlphaGC leftFn rightFn w ew ∧
          (ev ⟨s.length - 1, by omega⟩).1 = i ∧ (ew ⟨s.length - 1, by omega⟩).1 = j := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro a j hpos
    obtain ⟨hi, hj, hmatch, hva⟩ := alphaDP_pos_props hpos
    set f : ℕ → ℕ := fun p ↦
      let lo := max (leftFn p).lower (rightFn a).lower
      let hi' := min (leftFn p).upper (rightFn a).upper
      if lo ≤ hi' then
        rectWindowMax (alphaDP v w σ leftFn rightFn p)
          (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j
      else 0
    set q := (Finset.range σ).sup f
    have hdp_val : alphaDP v w σ leftFn rightFn a i j = 1 + q := by
      rw [alphaDP_eq, dite_eq_left ⟨hi, hj⟩, ite_eq_left ⟨hmatch, hva⟩]
    by_cases hq0 : q = 0
    · let ev : Fin 1 ↪o Fin v.length :=
        ⟨⟨fun _ ↦ ⟨i, hi⟩, fun x y _ ↦ Subsingleton.elim x y⟩,
         fun {x y} ↦ by simp [Subsingleton.elim x y]⟩
      let ew : Fin 1 ↪o Fin w.length :=
        ⟨⟨fun _ ↦ ⟨j, hj⟩, fun x y _ ↦ Subsingleton.elim x y⟩,
         fun {x y} ↦ by simp [Subsingleton.elim x y]⟩
      refine ⟨hi, hj, hva, [v[i]'hi], by simp [hdp_val, hq0], ev, ew, ?_, ?_,
        fun _ hr ↦ by simp at hr, fun _ hr ↦ by simp at hr, rfl, rfl⟩
      · apply List.ext_getElem (by simp [length_subseqOf])
        intro r hr _; have hr0 : r = 0 := by simp [length_subseqOf] at hr; omega
        subst hr0; rw [getElem_subseqOf]; rfl
      · apply List.ext_getElem (by simp [length_subseqOf])
        intro r hr _; have hr0 : r = 0 := by simp [length_subseqOf] at hr; omega
        subst hr0; rw [getElem_subseqOf]; exact hmatch.symm
    · have hqpos : 0 < q := by omega
      have hne : (Finset.range σ).Nonempty := by
        by_contra hemp
        have : q = 0 := by simp [q, Finset.not_nonempty_iff_eq_empty.mp hemp]
        omega
      obtain ⟨p, _, hp_eq⟩ := Finset.exists_mem_eq_sup (Finset.range σ) hne f
      have hfpos : 0 < f p := hp_eq.symm ▸ hqpos
      dsimp only [f] at hfpos hp_eq
      set lo := max (leftFn p).lower (rightFn a).lower
      set hi' := min (leftFn p).upper (rightFn a).upper
      have hlohi : lo ≤ hi' := by
        by_contra hlt; rw [ite_eq_right hlt] at hfpos; omega
      rw [ite_eq_left hlohi] at hfpos hp_eq
      obtain ⟨i', j', hi'1, hi'2, hj'1, hj'2, hval_eq⟩ :=
        exists_eq_rectWindowMax (M := alphaDP v w σ leftFn rightFn p)
          (by omega) (by omega) (by omega) (by omega) hfpos
      have hi'_lt : i' < i := by omega
      have hpos' : 0 < alphaDP v w σ leftFn rightFn p i' j' := hval_eq ▸ hfpos
      obtain ⟨hi'_len, hj'_len, hv'p, s', hs', ev', ew', hev', hew', hsatv', hsatw',
        hendv, hendw⟩ := ih i' hi'_lt p j' hpos'
      obtain ⟨_, _, hmatch', _⟩ := alphaDP_pos_props hpos'
      have hgtv : ∀ r : Fin s'.length, (ev' r).1 < i := fun r ↦ by
        have hle : r ≤ ⟨s'.length - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
        have h1 : (ev' r).1 ≤ (ev' ⟨s'.length - 1, by omega⟩).1 := ev'.monotone hle
        omega
      have hgtw : ∀ r : Fin s'.length, (ew' r).1 < j := fun r ↦ by
        have hle : r ≤ ⟨s'.length - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
        have h1 : (ew' r).1 ≤ (ew' ⟨s'.length - 1, by omega⟩).1 := ew'.monotone hle
        omega
      let s := s' ++ [v[i]'hi]
      have hslen : s.length = alphaDP v w σ leftFn rightFn a i j := by
        have hlen : s.length = s'.length + 1 := by simp [s]
        have hq_eq : q = alphaDP v w σ leftFn rightFn p i' j' := by
          change ((Finset.range σ).sup fun p' ↦ _) = _
          rw [hp_eq, ← hval_eq]
        omega
      let ev0 := extendEmb ev' i hi hgtv
      let ew0 := extendEmb ew' j hj hgtw
      let ev : Fin s.length ↪o Fin v.length :=
        (Fin.castOrderIso (by simp [s] : s.length = s'.length + 1)).toOrderEmbedding.trans ev0
      let ew : Fin s.length ↪o Fin w.length :=
        (Fin.castOrderIso (by simp [s] : s.length = s'.length + 1)).toOrderEmbedding.trans ew0
      have hev_sub : subseqOf v ev = s := by
        apply List.ext_getElem (by simp [length_subseqOf])
        intro r hr _
        rw [getElem_subseqOf]
        have hsub := subseqOf_extendEmb v ev' i hi hgtv
        rw [hev'] at hsub
        have := congrArg (fun l ↦ l[r]?) hsub
        have hr' : r < s'.length + 1 := by simp [s] at hr; omega
        rw [List.getElem?_eq_getElem (by simp [length_subseqOf]; omega),
          List.getElem?_eq_getElem (by simp; omega),
          Option.some.injEq, getElem_subseqOf] at this
        exact this
      have hew_sub : subseqOf w ew = s := by
        apply List.ext_getElem (by simp [length_subseqOf])
        intro r hr _
        rw [getElem_subseqOf]
        have hsub := subseqOf_extendEmb w ew' j hj hgtw
        rw [hew', ← hmatch] at hsub
        have := congrArg (fun l ↦ l[r]?) hsub
        have hr' : r < s'.length + 1 := by simp [s] at hr; omega
        rw [List.getElem?_eq_getElem (by simp [length_subseqOf]; omega),
          List.getElem?_eq_getElem (by simp; omega),
          Option.some.injEq, getElem_subseqOf] at this
        exact this
      refine ⟨hi, hj, hva, s, hslen, ev, ew, hev_sub, hew_sub, ?_, ?_, ?_, ?_⟩
      · intro r hr
        have hr' : r + 1 < s'.length + 1 := by simp [s] at hr; omega
        by_cases hlast : r + 1 = s'.length
        · have hrlt : r < s'.length := by omega
          have he1 : (ev ⟨r, by omega⟩).1 = i' := by
            change (extendEmb ev' i hi hgtv ⟨r, by omega⟩).1 = i'
            rw [extendEmb_val_lt ev' i hi hgtv hrlt]
            rw [show (⟨r, hrlt⟩ : Fin s'.length) =
              ⟨s'.length - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
            exact hendv
          have he2 : (ev ⟨r + 1, hr⟩).1 = i := by
            change (extendEmb ev' i hi hgtv ⟨r + 1, by omega⟩).1 = i
            exact extendEmb_val_last ev' i hi hgtv hlast hr'
          have hgap : gapLen ev r hr = i - i' - 1 := by simp only [gapLen_eq]; rw [he1, he2]
          have hsym1 : v[(ev ⟨r, by omega⟩).1]'(ev ⟨r, by omega⟩).2 = p := by
            trans v[i']'hi'_len
            · congr 1
            · exact hv'p
          have hsym2 : v[(ev ⟨r + 1, hr⟩).1]'(ev ⟨r + 1, hr⟩).2 = a := by
            trans v[i]'hi
            · congr 1
            · exact hva
          rw [hgap, hsym1, hsym2]
          have hgap_lo : lo ≤ i - i' - 1 := by omega
          have hgap_hi : i - i' - 1 ≤ hi' := by omega
          exact ⟨⟨(le_max_left _ _).trans hgap_lo, hgap_hi.trans (min_le_left _ _)⟩,
            ⟨(le_max_right _ _).trans hgap_lo, hgap_hi.trans (min_le_right _ _)⟩⟩
        · have hr1 : r + 1 < s'.length := by omega
          have he1 : (ev ⟨r, by omega⟩).1 = (ev' ⟨r, by omega⟩).1 := by
            change (extendEmb ev' i hi hgtv ⟨r, by omega⟩).1 = _
            exact extendEmb_val_lt ev' i hi hgtv (by omega)
          have he2 : (ev ⟨r + 1, hr⟩).1 = (ev' ⟨r + 1, hr1⟩).1 := by
            change (extendEmb ev' i hi hgtv ⟨r + 1, by omega⟩).1 = _
            exact extendEmb_val_lt ev' i hi hgtv hr1
          have hgap : gapLen ev r hr = gapLen ev' r hr1 := by simp only [gapLen_eq]; rw [he1, he2]
          have hsym1 : v[(ev ⟨r, by omega⟩).1]'(ev ⟨r, by omega⟩).2 =
              v[(ev' ⟨r, by omega⟩).1]'(ev' ⟨r, by omega⟩).2 := by congr 1
          have hsym2 : v[(ev ⟨r + 1, hr⟩).1]'(ev ⟨r + 1, hr⟩).2 =
              v[(ev' ⟨r + 1, hr1⟩).1]'(ev' ⟨r + 1, hr1⟩).2 := by congr 1
          rw [hgap, hsym1, hsym2]; exact hsatv' r hr1
      · intro r hr
        have hr' : r + 1 < s'.length + 1 := by simp [s] at hr; omega
        by_cases hlast : r + 1 = s'.length
        · have hrlt : r < s'.length := by omega
          have he1 : (ew ⟨r, by omega⟩).1 = j' := by
            change (extendEmb ew' j hj hgtw ⟨r, by omega⟩).1 = j'
            rw [extendEmb_val_lt ew' j hj hgtw hrlt]
            rw [show (⟨r, hrlt⟩ : Fin s'.length) =
              ⟨s'.length - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
            exact hendw
          have he2 : (ew ⟨r + 1, hr⟩).1 = j := by
            change (extendEmb ew' j hj hgtw ⟨r + 1, by omega⟩).1 = j
            exact extendEmb_val_last ew' j hj hgtw hlast hr'
          have hgap : gapLen ew r hr = j - j' - 1 := by simp only [gapLen_eq]; rw [he1, he2]
          have hsym1 : w[(ew ⟨r, by omega⟩).1]'(ew ⟨r, by omega⟩).2 = p := by
            trans w[j']'hj'_len
            · congr 1
            · exact hmatch'.symm.trans hv'p
          have hsym2 : w[(ew ⟨r + 1, hr⟩).1]'(ew ⟨r + 1, hr⟩).2 = a := by
            trans w[j]'hj
            · congr 1
            · exact hmatch.symm.trans hva
          rw [hgap, hsym1, hsym2]
          have hgap_lo : lo ≤ j - j' - 1 := by omega
          have hgap_hi : j - j' - 1 ≤ hi' := by omega
          exact ⟨⟨(le_max_left _ _).trans hgap_lo, hgap_hi.trans (min_le_left _ _)⟩,
            ⟨(le_max_right _ _).trans hgap_lo, hgap_hi.trans (min_le_right _ _)⟩⟩
        · have hr1 : r + 1 < s'.length := by omega
          have he1 : (ew ⟨r, by omega⟩).1 = (ew' ⟨r, by omega⟩).1 := by
            change (extendEmb ew' j hj hgtw ⟨r, by omega⟩).1 = _
            exact extendEmb_val_lt ew' j hj hgtw (by omega)
          have he2 : (ew ⟨r + 1, hr⟩).1 = (ew' ⟨r + 1, hr1⟩).1 := by
            change (extendEmb ew' j hj hgtw ⟨r + 1, by omega⟩).1 = _
            exact extendEmb_val_lt ew' j hj hgtw hr1
          have hgap : gapLen ew r hr = gapLen ew' r hr1 := by simp only [gapLen_eq]; rw [he1, he2]
          have hsym1 : w[(ew ⟨r, by omega⟩).1]'(ew ⟨r, by omega⟩).2 =
              w[(ew' ⟨r, by omega⟩).1]'(ew' ⟨r, by omega⟩).2 := by congr 1
          have hsym2 : w[(ew ⟨r + 1, hr⟩).1]'(ew ⟨r + 1, hr⟩).2 =
              w[(ew' ⟨r + 1, hr1⟩).1]'(ew' ⟨r + 1, hr1⟩).2 := by congr 1
          rw [hgap, hsym1, hsym2]; exact hsatw' r hr1
      · change (extendEmb ev' i hi hgtv ⟨s.length - 1, by simp [s]⟩).1 = i
        exact extendEmb_val_last ev' i hi hgtv (by simp [s]) (by simp [s])
      · change (extendEmb ew' j hj hgtw ⟨s.length - 1, by simp [s]⟩).1 = j
        exact extendEmb_val_last ew' j hj hgtw (by simp [s]) (by simp [s])

/-- Completeness of `alphaDP`: every common `(leftFn, rightFn)`-subsequence of length `k ≥ 1`
ending at `(i, j)` satisfies `k ≤ alphaDP v w σ leftFn rightFn v[i] i j`. -/
public theorem alphaDP_complete {v w : List ℕ} {σ : ℕ} {leftFn rightFn : ℕ → GapConstraint}
    (hv_alpha : ∀ a ∈ v, a < σ) :
    ∀ {k : ℕ} (hk : 1 ≤ k) {s : List ℕ} (hs : s.length = k)
      (ev : Fin s.length ↪o Fin v.length) (ew : Fin s.length ↪o Fin w.length),
      subseqOf v ev = s → subseqOf w ew = s →
      SatisfiesAlphaGC leftFn rightFn v ev → SatisfiesAlphaGC leftFn rightFn w ew →
      k ≤ alphaDP v w σ leftFn rightFn
        (v[(ev ⟨s.length - 1, by omega⟩).1]'(ev ⟨s.length - 1, by omega⟩).2)
        (ev ⟨s.length - 1, by omega⟩).1 (ew ⟨s.length - 1, by omega⟩).1 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ q ih =>
    intro _ s hs ev ew hev hew hsatv hsatw
    set i := (ev ⟨s.length - 1, by omega⟩).1
    set j := (ew ⟨s.length - 1, by omega⟩).1
    have hi : i < v.length := (ev ⟨s.length - 1, by omega⟩).2
    have hj : j < w.length := (ew ⟨s.length - 1, by omega⟩).2
    set a := v[i]'hi
    have hmatch : v[i]'hi = w[j]'hj := subseqOf_last_match (by omega) ev ew hev hew
    rw [alphaDP_eq, dite_eq_left ⟨hi, hj⟩, ite_eq_left ⟨hmatch, rfl⟩]
    by_cases hq0 : q = 0
    · subst hq0; omega
    · have hq1 : 1 ≤ q := by omega
      let s' := s.take q
      have hs' : s'.length = q := by simp [s', hs]
      let ev' : Fin s'.length ↪o Fin v.length :=
        (Fin.castOrderIso hs').toOrderEmbedding.trans
          (initEmb ((Fin.castOrderIso hs.symm).toOrderEmbedding.trans ev))
      let ew' : Fin s'.length ↪o Fin w.length :=
        (Fin.castOrderIso hs').toOrderEmbedding.trans
          (initEmb ((Fin.castOrderIso hs.symm).toOrderEmbedding.trans ew))
      have hev' : subseqOf v ev' = s' := by
        apply List.ext_getElem (by simp [length_subseqOf, hs'])
        intro r hr _
        rw [getElem_subseqOf]
        have hrq : r < q := by rw [length_subseqOf, hs'] at hr; exact hr
        have := congrArg (fun l ↦ l[r]?) hev
        rw [List.getElem?_eq_getElem (by simp [length_subseqOf]; omega),
          List.getElem?_eq_getElem (by omega), Option.some.injEq, getElem_subseqOf] at this
        simpa [s', ev', initEmb] using this
      have hew' : subseqOf w ew' = s' := by
        apply List.ext_getElem (by simp [length_subseqOf, hs'])
        intro r hr _
        rw [getElem_subseqOf]
        have hrq : r < q := by rw [length_subseqOf, hs'] at hr; exact hr
        have := congrArg (fun l ↦ l[r]?) hew
        rw [List.getElem?_eq_getElem (by simp [length_subseqOf]; omega),
          List.getElem?_eq_getElem (by omega), Option.some.injEq, getElem_subseqOf] at this
        simpa [s', ew', initEmb] using this
      have hih := ih hq1 hs' ev' ew' hev' hew'
        (fun r hr ↦ hsatv r (by omega)) (fun r hr ↦ hsatw r (by omega))
      set i' := (ev' ⟨s'.length - 1, by omega⟩).1
      set j' := (ew' ⟨s'.length - 1, by omega⟩).1
      have hi' : i' < v.length := (ev' ⟨s'.length - 1, by omega⟩).2
      have hj' : j' < w.length := (ew' ⟨s'.length - 1, by omega⟩).2
      set p := v[i']'hi'
      have hp_lt : p < σ := hv_alpha p (List.getElem_mem hi')
      have hlast_idx : q - 1 + 1 < s.length := by omega
      have hgapv := hsatv (q - 1) hlast_idx
      have hgapw := hsatw (q - 1) hlast_idx
      have hi'_eq : (ev ⟨q - 1, by omega⟩).1 = i' :=
        congrArg (fun x ↦ (ev x).1) (Fin.ext (by simp [hs']))
      have hi_eq : (ev ⟨q - 1 + 1, hlast_idx⟩).1 = i :=
        congrArg (fun x ↦ (ev x).1) (Fin.ext (show q - 1 + 1 = s.length - 1 by omega))
      have hj'_eq : (ew ⟨q - 1, by omega⟩).1 = j' :=
        congrArg (fun x ↦ (ew x).1) (Fin.ext (by simp [hs']))
      have hj_eq : (ew ⟨q - 1 + 1, hlast_idx⟩).1 = j :=
        congrArg (fun x ↦ (ew x).1) (Fin.ext (show q - 1 + 1 = s.length - 1 by omega))
      have hmatch' : v[i']'hi' = w[j']'hj' := by
        have hv1 := congrArg (fun l ↦ l[s'.length - 1]?) hev'
        have hw1 := congrArg (fun l ↦ l[s'.length - 1]?) hew'
        rw [List.getElem?_eq_getElem (by simp [length_subseqOf]; omega),
          List.getElem?_eq_getElem (by omega), Option.some.injEq, getElem_subseqOf] at hv1 hw1
        exact hv1.trans hw1.symm
      have hi'_lt : i' < i := by
        rw [← hi'_eq, ← hi_eq]
        exact ev.strictMono (show (⟨q - 1, by omega⟩ : Fin s.length) < ⟨q - 1 + 1, hlast_idx⟩ from
          Fin.mk_lt_mk.mpr (by omega))
      have hj'_lt : j' < j := by
        rw [← hj'_eq, ← hj_eq]
        exact ew.strictMono (show (⟨q - 1, by omega⟩ : Fin s.length) < ⟨q - 1 + 1, hlast_idx⟩ from
          Fin.mk_lt_mk.mpr (by omega))
      have hgv : (leftFn p).Contains (i - i' - 1) ∧ (rightFn a).Contains (i - i' - 1) := by
        have hs1 : v[(ev ⟨q - 1, by omega⟩).1]'(ev ⟨q - 1, by omega⟩).2 = p := by
          simp only [hi'_eq, p]
        have hs2 : v[(ev ⟨q - 1 + 1, hlast_idx⟩).1]'(ev ⟨q - 1 + 1, hlast_idx⟩).2 = a := by
          simp only [hi_eq, a]
        have hg : gapLen ev (q - 1) hlast_idx = i - i' - 1 := by
          simp only [gapLen_eq]; rw [hi'_eq, hi_eq]
        rwa [hs1, hs2, hg] at hgapv
      have hgw : (leftFn p).Contains (j - j' - 1) ∧ (rightFn a).Contains (j - j' - 1) := by
        have hs1 : w[(ew ⟨q - 1, by omega⟩).1]'(ew ⟨q - 1, by omega⟩).2 = p := by
          simp only [hj'_eq]; exact hmatch'.symm
        have hs2 : w[(ew ⟨q - 1 + 1, hlast_idx⟩).1]'(ew ⟨q - 1 + 1, hlast_idx⟩).2 = a := by
          simp only [hj_eq]; exact hmatch.symm
        have hg : gapLen ew (q - 1) hlast_idx = j - j' - 1 := by
          simp only [gapLen_eq]; rw [hj'_eq, hj_eq]
        rwa [hs1, hs2, hg] at hgapw
      set lo := max (leftFn p).lower (rightFn a).lower
      set hi' := min (leftFn p).upper (rightFn a).upper
      have hlohi : lo ≤ hi' := by
        have := hgv.1.1; have := hgv.1.2; have := hgv.2.1; have := hgv.2.2; omega
      have hwin := le_rectWindowMax (M := alphaDP v w σ leftFn rightFn p)
        (l₁ := lo + 1) (u₁ := hi' + 1) (l₂ := lo + 1) (u₂ := hi' + 1)
        (i := i) (j := j) (r := i') (c := j')
        (by have := hgv.1.1; have := hgv.2.1; omega)
        (by have := hgv.1.2; have := hgv.2.2; omega)
        (by have := hgw.1.1; have := hgw.2.1; omega)
        (by have := hgw.1.2; have := hgw.2.2; omega)
      have hsup_ge : rectWindowMax (alphaDP v w σ leftFn rightFn p)
          (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j ≤
          (Finset.range σ).sup fun p' ↦
            let lo' := max (leftFn p').lower (rightFn a).lower
            let hi'' := min (leftFn p').upper (rightFn a).upper
            if lo' ≤ hi'' then
              rectWindowMax (alphaDP v w σ leftFn rightFn p')
                (lo' + 1) (hi'' + 1) (lo' + 1) (hi'' + 1) i j
            else 0 := by
        have hle_sup := Finset.le_sup (f := fun p' ↦
          let lo' := max (leftFn p').lower (rightFn a).lower
          let hi'' := min (leftFn p').upper (rightFn a).upper
          if lo' ≤ hi'' then
            rectWindowMax (alphaDP v w σ leftFn rightFn p')
              (lo' + 1) (hi'' + 1) (lo' + 1) (hi'' + 1) i j
          else 0) (Finset.mem_range.mpr hp_lt)
        change (if lo ≤ hi' then
          rectWindowMax (alphaDP v w σ leftFn rightFn p)
            (lo + 1) (hi' + 1) (lo + 1) (hi' + 1) i j
          else 0) ≤ _ at hle_sup
        rwa [ite_eq_left hlohi] at hle_sup
      have htot : q ≤ (Finset.range σ).sup fun p' ↦
          let lo' := max (leftFn p').lower (rightFn a).lower
          let hi'' := min (leftFn p').upper (rightFn a).upper
          if lo' ≤ hi'' then
            rectWindowMax (alphaDP v w σ leftFn rightFn p')
              (lo' + 1) (hi'' + 1) (lo' + 1) (hi'' + 1) i j
          else 0 :=
        hih.trans (hwin.trans hsup_ge)
      rw [Nat.add_comm 1]
      exact Nat.add_le_add_right htot 1

/-- Cell-level best value for `LCS-Σ`: `alphaDP (v[i]) i j` on matches and `0` otherwise. -/
@[expose] public def alphaCellBest (v w : List ℕ) (σ : ℕ) (leftFn rightFn : ℕ → GapConstraint)
    (i j : ℕ) : ℕ :=
  if h : i < v.length ∧ j < w.length then
    if v[i]'h.1 = w[j]'h.2 then alphaDP v w σ leftFn rightFn (v[i]'h.1) i j else 0
  else 0

/-- Formula for `alphaCellBest`. -/
public theorem alphaCellBest_eq (v w : List ℕ) (σ : ℕ) (leftFn rightFn : ℕ → GapConstraint)
    (i j : ℕ) :
    alphaCellBest v w σ leftFn rightFn i j =
      if h : i < v.length ∧ j < w.length then
        if v[i]'h.1 = w[j]'h.2 then alphaDP v w σ leftFn rightFn (v[i]'h.1) i j else 0
      else 0 := rfl

/-- Exact equality `matMaxPrefix (alphaCellBest ...) |w| (|v| * |w|) = lcsAlphaLength`. -/
public theorem matMaxPrefix_alphaCellBest_eq_lcsAlphaLength {v w : List ℕ} {σ : ℕ}
    {leftFn rightFn : ℕ → GapConstraint} (hmn : v.length ≤ w.length)
    (hv_alpha : ∀ a ∈ v, a < σ) :
    matMaxPrefix (alphaCellBest v w σ leftFn rightFn) w.length (v.length * w.length) =
      lcsAlphaLength v w leftFn rightFn := by
  by_cases hn0 : w.length = 0
  · have hm0 : v.length = 0 := by omega
    rw [hm0, Nat.zero_mul, matMaxPrefix_zero]
    have := lcsAlphaLength_le_left v w leftFn rightFn; omega
  · have hn : 0 < w.length := by omega
    have hsup_eq := matMaxPrefix_eq_sup_local (alphaCellBest v w σ leftFn rightFn) hn
      (v.length * w.length)
    apply (lcsAlphaLength_eq_of_isGreatest ?_).symm
    rw [hsup_eq]
    refine ⟨?_, ?_⟩
    · by_cases h0 : ((Finset.range (v.length * w.length)).sup fun t ↦
          alphaCellBest v w σ leftFn rightFn (t / w.length) (t % w.length)) = 0
      · rw [h0]; exact ⟨[], rfl, isAlphaGCSubseq_nil _ _ _, isAlphaGCSubseq_nil _ _ _⟩
      · have hpos : 0 < ((Finset.range (v.length * w.length)).sup fun t ↦
            alphaCellBest v w σ leftFn rightFn (t / w.length) (t % w.length)) := by omega
        have hne : (Finset.range (v.length * w.length)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hpos; simp at hpos
        obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_sup (Finset.range (v.length * w.length))
          hne (fun t ↦ alphaCellBest v w σ leftFn rightFn (t / w.length) (t % w.length))
        rw [Finset.mem_range] at ht
        have hi : t / w.length < v.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hj : t % w.length < w.length := Nat.mod_lt t hn
        have hcell : 0 < alphaCellBest v w σ leftFn rightFn (t / w.length) (t % w.length) :=
          hteq.symm ▸ hpos
        unfold alphaCellBest at hcell hteq
        rw [dite_eq_left ⟨hi, hj⟩] at hcell hteq
        by_cases hm : v[t / w.length]'hi = w[t % w.length]'hj
        · rw [ite_eq_left hm] at hcell hteq
          obtain ⟨_, _, _, s, hs, ev, ew, hev, hew, hsatv, hsatw, _, _⟩ :=
            alphaDP_sound (t / w.length) (v[t / w.length]'hi) (t % w.length) hcell
          exact ⟨s, hs.trans hteq.symm, ⟨ev, hev, hsatv⟩, ⟨ew, hew, hsatw⟩⟩
        · rw [ite_eq_right hm] at hcell; omega
    · rintro k ⟨s, rfl, ⟨ev, hev, hsatv⟩, ⟨ew, hew, hsatw⟩⟩
      by_cases hk0 : s.length = 0
      · rw [hk0]; exact Nat.zero_le _
      · have hle := alphaDP_complete hv_alpha (by omega) rfl ev ew hev hew hsatv hsatw
        set i := (ev ⟨s.length - 1, by omega⟩).1
        set j := (ew ⟨s.length - 1, by omega⟩).1
        have hi : i < v.length := (ev ⟨s.length - 1, by omega⟩).2
        have hj : j < w.length := (ew ⟨s.length - 1, by omega⟩).2
        have hmatch : v[i]'hi = w[j]'hj := subseqOf_last_match (by omega) ev ew hev hew
        have hidx : i * w.length + j < v.length * w.length := matIdx_lt hi hj
        have hdiv : (i * w.length + j) / w.length = i := by
          rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
        have hmod : (i * w.length + j) % w.length = j := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hsup := Finset.le_sup (f := fun t ↦
          alphaCellBest v w σ leftFn rightFn (t / w.length) (t % w.length))
          (Finset.mem_range.mpr hidx)
        have hsup' : alphaDP v w σ leftFn rightFn (v[i]'hi) i j ≤
            (Finset.range (v.length * w.length)).sup fun t ↦
              alphaCellBest v w σ leftFn rightFn (t / w.length) (t % w.length) := by
          simpa only [hdiv, hmod, alphaCellBest,
            dite_eq_left (⟨hi, hj⟩ : i < v.length ∧ j < w.length),
            ite_eq_left hmatch] using hsup
        exact hle.trans hsup'

end Papers.arxiv_2304_05270
