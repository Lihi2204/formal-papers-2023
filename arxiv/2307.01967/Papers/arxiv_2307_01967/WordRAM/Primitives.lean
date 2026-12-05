module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Sorting.Counting
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import Papers.arxiv_2307_01967.AlphabetReduce
public import Papers.arxiv_2307_01967.LCPTree
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.GetD

/-!
# Reusable Word-RAM Linear-Time Array Primitives

Verified `Cslib.DataStructure.Memory.Prog` building blocks (all certified with `Realizes .exact`
and zero local work) for the linear-time Word-RAM algorithms in `arXiv:2307.01967`:

* `zeroFillProg`, `initRangeProg`, `copyProg`, `reverseProg`: basic `O(n)` array scans.
* `countingSortKeysProg`: `O(n + bound)` stable counting sort matching
  `Cslib.Algorithms.CountingSort.position`.

## Main definitions

* `Papers.arxiv_2307_01967.ZeroFillArgs`, `CopyArgs`, `CountSortArgs` and their
  `WordEncoding` instances.
* `Papers.arxiv_2307_01967.zeroFillProg`, `initRangeProg`, `copyProg`, `reverseProg`,
  `countingSortKeysProg`.

## Main results

* `Papers.arxiv_2307_01967.ofFn_countingSort_perm_and_pairwise`: permutation and stability
  bridge for any imperative counting sort matching `Cslib.Algorithms.CountingSort.position`.
* `Papers.arxiv_2307_01967.countingSortKeysProg_spec`: exact scatter and `≤ 8 * n + 3 * bound`
  memory cost.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.CountingSort
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} {d : α}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

public section

/-- Direct permutation and stability theorem for any imperative counting sort matching
`Cslib.Algorithms.CountingSort.position`: if `xs` is `Pairwise R` and
`out (position key xs.length i) = xs[i]`, then `List.ofFn (fun j : Fin xs.length => out j.val)`
is a permutation of `xs` and is `Pairwise (fun x y => kfn x < kfn y ∨ (kfn x = kfn y ∧ R x y))`. -/
theorem ofFn_countingSort_perm_and_pairwise {α : Type*} {xs : List α} {R : α → α → Prop}
    (hR : xs.Pairwise R) (kfn : α → ℕ) (d : α) (out : ℕ → α)
    (hout : ∀ i (hi : i < xs.length),
      out (position (fun j => kfn (xs.getD j d)) xs.length i) = xs[i]) :
    (List.ofFn fun j : Fin xs.length => out j.val).Perm xs ∧
    (List.ofFn fun j : Fin xs.length => out j.val).Pairwise
      (fun x y => kfn x < kfn y ∨ (kfn x = kfn y ∧ R x y)) := by
  let key : ℕ → ℕ := fun j => kfn (xs.getD j d)
  let e : Fin xs.length ≃ Fin xs.length :=
    Equiv.ofBijective
      (fun i : Fin xs.length => ⟨position key xs.length i.val, position_lt key i.isLt⟩)
      (position_bijective key xs.length)
  have hout_e : ∀ j : Fin xs.length, out j.val = xs[(e.symm j).val] := by
    intro j
    have hej : position key xs.length (e.symm j).val = j.val :=
      congrArg Fin.val (e.apply_symm_apply j)
    rw [← hej]
    exact hout (e.symm j).val (e.symm j).isLt
  have hofFn : (List.ofFn fun j : Fin xs.length => out j.val) =
      List.ofFn (fun j : Fin xs.length => xs[(e.symm j).val]) := by
    congr 1; funext j; exact hout_e j
  have hperm : (List.ofFn fun j : Fin xs.length => out j.val).Perm xs := by
    rw [hofFn]
    have h1 : (List.ofFn fun j : Fin xs.length => xs[(e.symm j).val]).Perm
        (List.ofFn fun j : Fin xs.length => xs[j.val]) :=
      Equiv.Perm.ofFn_comp_perm e.symm (fun j : Fin xs.length => xs[j.val])
    simpa [List.ofFn_getElem] using h1
  refine ⟨hperm, List.pairwise_iff_getElem.mpr fun p q hp hq hpq => ?_⟩
  rw [List.length_ofFn] at hp hq
  rw [List.getElem_ofFn, List.getElem_ofFn]
  set i := e.symm ⟨p, hp⟩
  set j := e.symm ⟨q, hq⟩
  have hp_pos : position key xs.length i.val = p :=
    congrArg Fin.val (e.apply_symm_apply ⟨p, hp⟩)
  have hq_pos : position key xs.length j.val = q :=
    congrArg Fin.val (e.apply_symm_apply ⟨q, hq⟩)
  rw [hout_e ⟨p, hp⟩, hout_e ⟨q, hq⟩]
  have hki : key i.val = kfn xs[i.val] := by simp [key]
  have hkj : key j.val = kfn xs[j.val] := by simp [key]
  rcases lt_trichotomy (kfn xs[i.val]) (kfn xs[j.val]) with hlt | heq | hgt
  · exact Or.inl hlt
  · right
    refine ⟨heq, List.pairwise_iff_getElem.mp hR i.val j.val i.isLt j.isLt ?_⟩
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · exact hij
    · have : p = q := by rw [← hp_pos, ← hq_pos, hij]
      omega
    · have := position_lt_same key xs.length hji (by rw [hki, hkj, heq])
      omega
  · have := position_lt_key key j.isLt (by rw [hki, hkj]; exact hgt)
    omega

/-! ## Zero-fill, range-init, copy, and reverse primitives -/

/-- Two-word descriptor `(base, len)` for single-array linear scans. -/
structure ZeroFillArgs where
  /-- Starting memory address of the array. -/
  base : ℕ
  /-- Number of words to process. -/
  len : ℕ

/-- Faithful two-word encoding of `ZeroFillArgs`. -/
word_enc_structure encZeroFillArgs : ZeroFillArgs where
  base : wordWords, len : wordWords

/-- Registered `WordEncoding` for `ZeroFillArgs`. -/
instance : WordEncoding ZeroFillArgs := ⟨2, encZeroFillArgs⟩

/-- Three-word descriptor `(src, dst, len)` for two-array linear copies and reversals. -/
structure CopyArgs where
  /-- Source array base address. -/
  src : ℕ
  /-- Destination array base address. -/
  dst : ℕ
  /-- Number of words to copy or reverse. -/
  len : ℕ

/-- Faithful three-word encoding of `CopyArgs`. -/
word_enc_structure encCopyArgs : CopyArgs where
  src : wordWords, dst : wordWords, len : wordWords

/-- Registered `WordEncoding` for `CopyArgs`. -/
instance : WordEncoding CopyArgs := ⟨3, encCopyArgs⟩

end

private def zeroFillStep (x : ZeroFillArgs × ℕ) : Memory.Prog ℕ := do
  Memory.write (x.1.base + x.2) 0
  pure (x.2 + 1)

private abbrev ZeroFillStepSafe (w : ℕ) (x : ZeroFillArgs × ℕ) (_ : Memory.State) : Prop :=
  Fits w (x.1.base + x.2) ∧ Fits w (x.2 + 1)

private theorem zeroFillStep_realizes :
    Realizes .exact zeroFillStep (appendWords encZeroFillArgs wordWords) wordWords
      ZeroFillStepSafe (fun _ _ => 0) := by
  unfold zeroFillStep
  realize
  all_goals
    rcases h with ⟨_, _⟩
    assumption

public section

/-- Write `0` to `mem[d.base .. d.base + d.len)`. -/
def zeroFillProg (d : ZeroFillArgs) : Memory.Prog ℕ :=
  iterate zeroFillStep d d.len 0

/-- Word-width safety predicate for `zeroFillProg`. -/
def ZeroFillSafe (w : ℕ) (d : ZeroFillArgs) (s : Memory.State) : Prop :=
  iterationSafe zeroFillStep ZeroFillStepSafe w d d.len 0 s

/-- `realize` certificate for `zeroFillProg`. -/
theorem zeroFillProg_realizes :
    Realizes .exact zeroFillProg encZeroFillArgs wordWords ZeroFillSafe (fun _ _ => 0) := by
  unfold zeroFillProg
  realize [zeroFillStep_realizes]
  exact h

/-- Specification of `zeroFillProg`: writes zeros on `[base, base + len)`, preserves all other
addresses and the frontier, and incurs `≤ len` memory operations. -/
theorem zeroFillProg_spec {w base len : ℕ} {s₀ : Memory.State}
    (hfr : base + len ≤ s₀.frontier) (hfit : Fits w (base + len)) :
    let d : ZeroFillArgs := ⟨base, len⟩
    let s' := (Memory.spec 0).clientState s₀ (zeroFillProg d)
    ZeroFillSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (zeroFillProg d)) ∧
      memoryCost (zeroFillProg d) s₀ ≤ len ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(base ≤ a ∧ a < base + len) → s'.mem a = s₀.mem a) ∧
      (∀ i < len, s'.mem (base + i) = 0) := by
  let d : ZeroFillArgs := ⟨base, len⟩
  obtain ⟨hsafe, hv, hmc, hfr', hmod, _, _, hres⟩ :=
    iterate_spec zeroFillStep ZeroFillStepSafe w d 1 len
      (fun k idx s => idx = k ∧ s.frontier = s₀.frontier ∧ ∀ j < k, s.mem (base + j) = 0)
      (fun a => base ≤ a ∧ a < base + len)
      (fun k hk idx s ⟨hidx, hsfr, hprev⟩ => by
        subst idx
        refine ⟨⟨hfit.of_le (by dsimp only [d]; omega), hfit.of_le (by omega)⟩,
          validHistory_write_bind (by dsimp only [d]; omega) (fits_zero w)
            (validHistory_pure w _ _),
          memoryCost_write_bind_le fun _ _ => le_rfl, rfl,
          fun x hx => by
            change Function.update s.mem (base + k) 0 x = s.mem x
            exact Function.update_of_ne (by omega) _ _,
          ⟨rfl, hsfr, fun j hj => by
            change Function.update s.mem (base + k) 0 (base + j) = 0
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · rw [Function.update_of_ne (by omega)]; exact hprev j hlt
            · rw [Function.update_self]⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨hsafe, hv, by unfold zeroFillProg; simpa only [Nat.one_mul] using hmc, hfr', hmod, hres⟩

end

private def initRangeStep (x : ZeroFillArgs × ℕ) : Memory.Prog ℕ := do
  Memory.write (x.1.base + x.2) x.2
  pure (x.2 + 1)

private abbrev InitRangeStepSafe (w : ℕ) (x : ZeroFillArgs × ℕ) (_ : Memory.State) : Prop :=
  Fits w (x.1.base + x.2) ∧ Fits w (x.2 + 1)

private theorem initRangeStep_realizes :
    Realizes .exact initRangeStep (appendWords encZeroFillArgs wordWords) wordWords
      InitRangeStepSafe (fun _ _ => 0) := by
  unfold initRangeStep
  realize
  all_goals
    rcases h with ⟨_, _⟩
    assumption

public section

/-- Write `i` to `mem[d.base + i]` for `0 ≤ i < d.len`. -/
def initRangeProg (d : ZeroFillArgs) : Memory.Prog ℕ :=
  iterate initRangeStep d d.len 0

/-- Word-width safety predicate for `initRangeProg`. -/
def InitRangeSafe (w : ℕ) (d : ZeroFillArgs) (s : Memory.State) : Prop :=
  iterationSafe initRangeStep InitRangeStepSafe w d d.len 0 s

/-- `realize` certificate for `initRangeProg`. -/
theorem initRangeProg_realizes :
    Realizes .exact initRangeProg encZeroFillArgs wordWords InitRangeSafe (fun _ _ => 0) := by
  unfold initRangeProg
  realize [initRangeStep_realizes]
  exact h

/-- Specification of `initRangeProg`: writes `0, …, len - 1` into `[base, base + len)` in `≤ len`
memory operations. -/
theorem initRangeProg_spec {w base len : ℕ} {s₀ : Memory.State}
    (hfr : base + len ≤ s₀.frontier) (hfit : Fits w (base + len)) :
    let d : ZeroFillArgs := ⟨base, len⟩
    let s' := (Memory.spec 0).clientState s₀ (initRangeProg d)
    InitRangeSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (initRangeProg d)) ∧
      memoryCost (initRangeProg d) s₀ ≤ len ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(base ≤ a ∧ a < base + len) → s'.mem a = s₀.mem a) ∧
      (∀ i < len, s'.mem (base + i) = i) := by
  let d : ZeroFillArgs := ⟨base, len⟩
  obtain ⟨hsafe, hv, hmc, hfr', hmod, _, _, hres⟩ :=
    iterate_spec initRangeStep InitRangeStepSafe w d 1 len
      (fun k idx s => idx = k ∧ s.frontier = s₀.frontier ∧ ∀ j < k, s.mem (base + j) = j)
      (fun a => base ≤ a ∧ a < base + len)
      (fun k hk idx s ⟨hidx, hsfr, hprev⟩ => by
        subst idx
        refine ⟨⟨hfit.of_le (by dsimp only [d]; omega), hfit.of_le (by omega)⟩,
          validHistory_write_bind (by dsimp only [d]; omega) (hfit.of_le (by omega))
            (validHistory_pure w _ _),
          memoryCost_write_bind_le fun _ _ => le_rfl, rfl,
          fun x hx => by
            change Function.update s.mem (base + k) k x = s.mem x
            exact Function.update_of_ne (by omega) _ _,
          ⟨rfl, hsfr, fun j hj => by
            change Function.update s.mem (base + k) k (base + j) = j
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · rw [Function.update_of_ne (by omega)]; exact hprev j hlt
            · rw [Function.update_self]⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨hsafe, hv, by unfold initRangeProg; simpa only [Nat.one_mul] using hmc, hfr', hmod, hres⟩

end

private def copyStep (x : CopyArgs × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (x.1.src + x.2)
  Memory.write (x.1.dst + x.2) v
  pure (x.2 + 1)

private abbrev CopyStepSafe (w : ℕ) (x : CopyArgs × ℕ) (_ : Memory.State) : Prop :=
  Fits w (x.1.src + x.2) ∧ Fits w (x.1.dst + x.2) ∧ Fits w (x.2 + 1)

private theorem copyStep_realizes :
    Realizes .exact copyStep (appendWords encCopyArgs wordWords) wordWords
      CopyStepSafe (fun _ _ => 0) := by
  unfold copyStep
  realize
  all_goals
    rcases h with ⟨_, _, _⟩
    assumption

public section

/-- Copy `d.len` words from `d.src` to `d.dst`. -/
def copyProg (d : CopyArgs) : Memory.Prog ℕ :=
  iterate copyStep d d.len 0

/-- Word-width safety predicate for `copyProg`. -/
def CopySafe (w : ℕ) (d : CopyArgs) (s : Memory.State) : Prop :=
  iterationSafe copyStep CopyStepSafe w d d.len 0 s

/-- `realize` certificate for `copyProg`. -/
theorem copyProg_realizes :
    Realizes .exact copyProg encCopyArgs wordWords CopySafe (fun _ _ => 0) := by
  unfold copyProg
  realize [copyStep_realizes]
  exact h

/-- Specification of `copyProg` on disjoint source and destination ranges (`≤ 2 * len` memory
operations). -/
theorem copyProg_spec {w src dst len : ℕ} {s₀ : Memory.State}
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src)
    (hfr_src : src + len ≤ s₀.frontier) (hfr_dst : dst + len ≤ s₀.frontier)
    (hfit_src : Fits w (src + len)) (hfit_dst : Fits w (dst + len))
    (hvals : ∀ i < len, Fits w (s₀.mem (src + i))) :
    let d : CopyArgs := ⟨src, dst, len⟩
    let s' := (Memory.spec 0).clientState s₀ (copyProg d)
    CopySafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (copyProg d)) ∧
      memoryCost (copyProg d) s₀ ≤ 2 * len ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(dst ≤ a ∧ a < dst + len) → s'.mem a = s₀.mem a) ∧
      (∀ i < len, s'.mem (dst + i) = s₀.mem (src + i)) := by
  let d : CopyArgs := ⟨src, dst, len⟩
  obtain ⟨hsafe, hv, hmc, hfr', hmod, _, _, _, hres⟩ :=
    iterate_spec copyStep CopyStepSafe w d 2 len
      (fun k idx s => idx = k ∧ s.frontier = s₀.frontier ∧
        (∀ i < len, s.mem (src + i) = s₀.mem (src + i)) ∧
        (∀ j < k, s.mem (dst + j) = s₀.mem (src + j)))
      (fun a => dst ≤ a ∧ a < dst + len)
      (fun k hk idx s ⟨hidx, hsfr, hsrc, hprev⟩ => by
        subst idx
        have hsrc_k : s.mem (src + k) = s₀.mem (src + k) := hsrc k hk
        refine ⟨⟨hfit_src.of_le (by dsimp only [d]; omega),
            hfit_dst.of_le (by dsimp only [d]; omega),
            hfit_src.of_le (by omega)⟩,
          validHistory_read_bind (by dsimp only [d]; omega)
            (validHistory_write_bind (by dsimp only [d]; omega) (hsrc_k ▸ hvals k hk)
              (validHistory_pure w _ _)),
          memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl, rfl,
          fun x hx => by
            change Function.update s.mem (dst + k) (s.mem (src + k)) x = s.mem x
            exact Function.update_of_ne (by omega) _ _,
          ⟨rfl, hsfr, fun i hi => by
            change Function.update s.mem (dst + k) (s.mem (src + k)) (src + i) = s₀.mem (src + i)
            rw [Function.update_of_ne (by omega)]; exact hsrc i hi,
          fun j hj => by
            change Function.update s.mem (dst + k) (s.mem (src + k)) (dst + j) = s₀.mem (src + j)
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · rw [Function.update_of_ne (by omega)]; exact hprev j hlt
            · rw [Function.update_self, hsrc_k]⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨hsafe, hv, hmc, hfr', hmod, hres⟩

end

private def reverseStep (x : CopyArgs × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (x.1.src + (x.1.len - 1 - x.2))
  Memory.write (x.1.dst + x.2) v
  pure (x.2 + 1)

private abbrev ReverseStepSafe (w : ℕ) (x : CopyArgs × ℕ) (_ : Memory.State) : Prop :=
  1 ≤ x.1.len ∧ x.2 ≤ x.1.len - 1 ∧ Fits w (x.1.src + (x.1.len - 1 - x.2)) ∧
    Fits w (x.1.dst + x.2) ∧ Fits w (x.2 + 1)

private theorem reverseStep_realizes :
    Realizes .exact reverseStep (appendWords encCopyArgs wordWords) wordWords
      ReverseStepSafe (fun _ _ => 0) := by
  unfold reverseStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _⟩
    assumption

public section

/-- Reverse `d.len` words from `d.src` into `d.dst`. -/
def reverseProg (d : CopyArgs) : Memory.Prog ℕ :=
  iterate reverseStep d d.len 0

/-- Word-width safety predicate for `reverseProg`. -/
def ReverseSafe (w : ℕ) (d : CopyArgs) (s : Memory.State) : Prop :=
  iterationSafe reverseStep ReverseStepSafe w d d.len 0 s

/-- `realize` certificate for `reverseProg`. -/
theorem reverseProg_realizes :
    Realizes .exact reverseProg encCopyArgs wordWords ReverseSafe (fun _ _ => 0) := by
  unfold reverseProg
  realize [reverseStep_realizes]
  exact h

/-- Specification of `reverseProg` on disjoint ranges: writes `T.reverse` in `≤ 2 * len` memory
operations. -/
theorem reverseProg_spec {w src dst len : ℕ} {s₀ : Memory.State}
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src)
    (hfr_src : src + len ≤ s₀.frontier) (hfr_dst : dst + len ≤ s₀.frontier)
    (hfit_src : Fits w (src + len)) (hfit_dst : Fits w (dst + len))
    (hvals : ∀ i < len, Fits w (s₀.mem (src + i))) :
    let d : CopyArgs := ⟨src, dst, len⟩
    let s' := (Memory.spec 0).clientState s₀ (reverseProg d)
    ReverseSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (reverseProg d)) ∧
      memoryCost (reverseProg d) s₀ ≤ 2 * len ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(dst ≤ a ∧ a < dst + len) → s'.mem a = s₀.mem a) ∧
      (∀ i < len, s'.mem (dst + i) = s₀.mem (src + (len - 1 - i))) := by
  let d : CopyArgs := ⟨src, dst, len⟩
  obtain ⟨hsafe, hv, hmc, hfr', hmod, _, _, _, hres⟩ :=
    iterate_spec reverseStep ReverseStepSafe w d 2 len
      (fun k idx s => idx = k ∧ s.frontier = s₀.frontier ∧
        (∀ i < len, s.mem (src + i) = s₀.mem (src + i)) ∧
        (∀ j < k, s.mem (dst + j) = s₀.mem (src + (len - 1 - j))))
      (fun a => dst ≤ a ∧ a < dst + len)
      (fun k hk idx s ⟨hidx, hsfr, hsrc, hprev⟩ => by
        subst idx
        have hsrc_k : s.mem (src + (len - 1 - k)) = s₀.mem (src + (len - 1 - k)) :=
          hsrc (len - 1 - k) (by omega)
        refine ⟨⟨by dsimp only [d]; omega, by dsimp only [d]; omega,
            hfit_src.of_le (by dsimp only [d]; omega), hfit_dst.of_le (by dsimp only [d]; omega),
            hfit_src.of_le (by omega)⟩,
          validHistory_read_bind (by dsimp only [d]; omega)
            (validHistory_write_bind (by dsimp only [d]; omega)
              (hsrc_k ▸ hvals (len - 1 - k) (by omega))
              (validHistory_pure w _ _)),
          memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl, rfl,
          fun x hx => by
            change Function.update s.mem (dst + k) (s.mem (src + (len - 1 - k))) x = s.mem x
            exact Function.update_of_ne (by omega) _ _,
          ⟨rfl, hsfr, fun i hi => by
            change Function.update s.mem (dst + k) (s.mem (src + (len - 1 - k))) (src + i) =
              s₀.mem (src + i)
            rw [Function.update_of_ne (by omega)]; exact hsrc i hi,
          fun j hj => by
            change Function.update s.mem (dst + k) (s.mem (src + (len - 1 - k))) (dst + j) =
              s₀.mem (src + (len - 1 - j))
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · rw [Function.update_of_ne (by omega)]; exact hprev j hlt
            · rw [Function.update_self, hsrc_k]⟩⟩)
      0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨hsafe, hv, hmc, hfr', hmod, hres⟩

/-! ## Linear-time stable counting sort (`countingSortKeysProg`) -/

/-- Six-word descriptor for `O(n + bound)` stable counting sort of `inBase[0..n)` by keys
`keyBase[0..n) < bound` into `outBase[0..n)` using scratch histogram `cntBase[0..bound)`. -/
structure CountSortArgs where
  /-- Input values array base address (length `n`). -/
  inBase : ℕ
  /-- Input keys array base address (length `n`, entries `< bound`). -/
  keyBase : ℕ
  /-- Output sorted values array base address (length `n`). -/
  outBase : ℕ
  /-- Scratch bucket-count / write-cursor array base address (length `bound`). -/
  cntBase : ℕ
  /-- Number of elements `n`. -/
  n : ℕ
  /-- Exclusive upper bound `bound` on key values. -/
  bound : ℕ

/-- Faithful six-word encoding of `CountSortArgs`. -/
word_enc_structure encCountSortArgs : CountSortArgs where
  inBase : wordWords, keyBase : wordWords, outBase : wordWords,
  cntBase : wordWords, n : wordWords, bound : wordWords

/-- Registered `WordEncoding` for `CountSortArgs`. -/
instance : WordEncoding CountSortArgs := ⟨6, encCountSortArgs⟩

end

private def histStep (x : CountSortArgs × ℕ) : Memory.Prog ℕ := do
  let k ← Memory.read (x.1.keyBase + x.2)
  let c ← Memory.read (x.1.cntBase + k)
  Memory.write (x.1.cntBase + k) (c + 1)
  pure (x.2 + 1)

private abbrev HistStepSafe (w : ℕ) (x : CountSortArgs × ℕ) (s : Memory.State) : Prop :=
  let k := s.mem (x.1.keyBase + x.2)
  let c := s.mem (x.1.cntBase + k)
  Fits w (x.1.keyBase + x.2) ∧ Fits w (x.1.cntBase + k) ∧ Fits w (c + 1) ∧ Fits w (x.2 + 1)

private theorem histStep_realizes :
    Realizes .exact histStep (appendWords encCountSortArgs wordWords) wordWords
      HistStepSafe (fun _ _ => 0) := by
  unfold histStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _⟩
    assumption

private structure PrefixState where
  b : ℕ
  acc : ℕ

private word_enc_structure encPrefixState : PrefixState where
  b : wordWords, acc : wordWords

private instance : WordEncoding PrefixState := ⟨2, encPrefixState⟩

private def prefixStep (x : CountSortArgs × PrefixState) : Memory.Prog PrefixState := do
  let c ← Memory.read (x.1.cntBase + x.2.b)
  Memory.write (x.1.cntBase + x.2.b) x.2.acc
  pure ⟨x.2.b + 1, x.2.acc + c⟩

private abbrev PrefixStepSafe (w : ℕ) (x : CountSortArgs × PrefixState)
    (s : Memory.State) : Prop :=
  let c := s.mem (x.1.cntBase + x.2.b)
  Fits w (x.1.cntBase + x.2.b) ∧ Fits w (x.2.b + 1) ∧ Fits w (x.2.acc + c)

private theorem prefixStep_realizes :
    Realizes .exact prefixStep (appendWords encCountSortArgs encPrefixState) encPrefixState
      PrefixStepSafe (fun _ _ => 0) := by
  unfold prefixStep
  realize
  all_goals
    rcases h with ⟨_, _, _⟩
    assumption

private def scatterStep (x : CountSortArgs × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (x.1.inBase + x.2)
  let k ← Memory.read (x.1.keyBase + x.2)
  let p ← Memory.read (x.1.cntBase + k)
  Memory.write (x.1.outBase + p) v
  Memory.write (x.1.cntBase + k) (p + 1)
  pure (x.2 + 1)

private abbrev ScatterStepSafe (w : ℕ) (x : CountSortArgs × ℕ) (s : Memory.State) : Prop :=
  let k := s.mem (x.1.keyBase + x.2)
  let p := s.mem (x.1.cntBase + k)
  Fits w (x.1.inBase + x.2) ∧ Fits w (x.1.keyBase + x.2) ∧ Fits w (x.1.cntBase + k) ∧
    Fits w (x.1.outBase + p) ∧ Fits w (p + 1) ∧ Fits w (x.2 + 1)

private theorem scatterStep_realizes :
    Realizes .exact scatterStep (appendWords encCountSortArgs wordWords) wordWords
      ScatterStepSafe (fun _ _ => 0) := by
  unfold scatterStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _, _⟩
    assumption

private def histProg (d : CountSortArgs) : Memory.Prog ℕ :=
  iterate histStep d d.n 0

private def HistProgSafe (w : ℕ) (d : CountSortArgs) (s : Memory.State) : Prop :=
  iterationSafe histStep HistStepSafe w d d.n 0 s

private theorem histProg_realizes :
    Realizes .exact histProg encCountSortArgs wordWords HistProgSafe (fun _ _ => 0) := by
  unfold histProg
  realize [histStep_realizes]
  exact h

private def prefixProg (d : CountSortArgs) : Memory.Prog PrefixState :=
  iterate prefixStep d d.bound ⟨0, 0⟩

private def PrefixProgSafe (w : ℕ) (d : CountSortArgs) (s : Memory.State) : Prop :=
  iterationSafe prefixStep PrefixStepSafe w d d.bound ⟨0, 0⟩ s

private theorem prefixProg_realizes :
    Realizes .exact prefixProg encCountSortArgs encPrefixState PrefixProgSafe (fun _ _ => 0) := by
  unfold prefixProg
  realize [prefixStep_realizes]
  exact h

private def scatterProg (d : CountSortArgs) : Memory.Prog ℕ :=
  iterate scatterStep d d.n 0

private def ScatterProgSafe (w : ℕ) (d : CountSortArgs) (s : Memory.State) : Prop :=
  iterationSafe scatterStep ScatterStepSafe w d d.n 0 s

private theorem scatterProg_realizes :
    Realizes .exact scatterProg encCountSortArgs wordWords ScatterProgSafe (fun _ _ => 0) := by
  unfold scatterProg
  realize [scatterStep_realizes]
  exact h

public section

/-- `O(n + bound)` stable counting sort of `d.inBase[0..d.n)` by keys `d.keyBase[0..d.n)`
into `d.outBase[0..d.n)` using scratch `d.cntBase[0..d.bound)`. -/
def countingSortKeysProg (d : CountSortArgs) : Memory.Prog ℕ := do
  let _ ← zeroFillProg ⟨d.cntBase, d.bound⟩
  let _ ← histProg d
  let _ ← prefixProg d
  scatterProg d

/-- Word-width safety predicate for `countingSortKeysProg`. -/
def CountSortSafe (w : ℕ) (d : CountSortArgs) (s₀ : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s₀ (zeroFillProg ⟨d.cntBase, d.bound⟩)
  let s₂ := (Memory.spec 0).clientState s₁ (histProg d)
  let s₃ := (Memory.spec 0).clientState s₂ (prefixProg d)
  ZeroFillSafe w ⟨d.cntBase, d.bound⟩ s₀ ∧
    HistProgSafe w d s₁ ∧
    PrefixProgSafe w d s₂ ∧
    ScatterProgSafe w d s₃

/-- `realize` certificate for `countingSortKeysProg`. -/
theorem countingSortKeysProg_realizes :
    Realizes .exact countingSortKeysProg encCountSortArgs wordWords
      CountSortSafe (fun _ _ => 0) := by
  unfold countingSortKeysProg
  realize [zeroFillProg_realizes, histProg_realizes, prefixProg_realizes, scatterProg_realizes]
  all_goals
    rcases h with ⟨_, _, _, _⟩
    assumption

/-- When `0 < d.bound`, `countingSortKeysProg d` executes at least one memory operation. -/
theorem one_le_memoryCost_countingSortKeysProg_of_pos {d : CountSortArgs} (hb : 0 < d.bound)
    (s : Memory.State) : 1 ≤ memoryCost (countingSortKeysProg d) s := by
  obtain ⟨b, hb_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  unfold countingSortKeysProg zeroFillProg
  rw [memoryCost_bind', hb_eq]
  change 1 ≤ memoryCost (zeroFillStep _ >>= iterate zeroFillStep _ b) _ + _
  rw [memoryCost_bind']
  unfold zeroFillStep
  rw [memoryCost_bind', memoryCost_write]
  omega

/-- Specification of `countingSortKeysProg`: scatters every `i < d.n` to
`d.outBase + CountingSort.position key d.n i` in `≤ 8 * d.n + 3 * d.bound` memory operations,
modifying only `[d.outBase, d.outBase + d.n) ∪ [d.cntBase, d.cntBase + d.bound)`. -/
theorem countingSortKeysProg_spec {w : ℕ} (d : CountSortArgs) {s₀ : Memory.State}
    (hdisj_kc : d.keyBase + d.n ≤ d.cntBase ∨ d.cntBase + d.bound ≤ d.keyBase)
    (hdisj_ko : d.keyBase + d.n ≤ d.outBase ∨ d.outBase + d.n ≤ d.keyBase)
    (hdisj_ic : d.inBase + d.n ≤ d.cntBase ∨ d.cntBase + d.bound ≤ d.inBase)
    (hdisj_io : d.inBase + d.n ≤ d.outBase ∨ d.outBase + d.n ≤ d.inBase)
    (hdisj_oc : d.outBase + d.n ≤ d.cntBase ∨ d.cntBase + d.bound ≤ d.outBase)
    (hfr_in : d.inBase + d.n ≤ s₀.frontier)
    (hfr_key : d.keyBase + d.n ≤ s₀.frontier)
    (hfr_out : d.outBase + d.n ≤ s₀.frontier)
    (hfr_cnt : d.cntBase + d.bound ≤ s₀.frontier)
    (hfit_in : Fits w (d.inBase + d.n))
    (hfit_key : Fits w (d.keyBase + d.n))
    (hfit_out : Fits w (d.outBase + d.n))
    (hfit_cnt : Fits w (d.cntBase + d.bound))
    (hvals : ∀ i < d.n, Fits w (s₀.mem (d.inBase + i)))
    (hkeys : ∀ i < d.n, s₀.mem (d.keyBase + i) < d.bound) :
    let keyFn : ℕ → ℕ := fun i => s₀.mem (d.keyBase + i)
    let s' := (Memory.spec 0).clientState s₀ (countingSortKeysProg d)
    CountSortSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (countingSortKeysProg d)) ∧
      memoryCost (countingSortKeysProg d) s₀ ≤ 8 * d.n + 3 * d.bound ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.outBase ≤ a ∧ a < d.outBase + d.n) →
        ¬(d.cntBase ≤ a ∧ a < d.cntBase + d.bound) → s'.mem a = s₀.mem a) ∧
      (∀ i < d.n, s'.mem (d.outBase + position keyFn d.n i) = s₀.mem (d.inBase + i)) := by
  let keyFn : ℕ → ℕ := fun i => s₀.mem (d.keyBase + i)
  -- Stage 1: zero-fill cntBase
  obtain ⟨hsafe1, hv1, hmc1, hfr1, hmod1, hzero1⟩ :=
    zeroFillProg_spec (w := w) (base := d.cntBase) (len := d.bound) (s₀ := s₀) hfr_cnt hfit_cnt
  set s₁ := (Memory.spec 0).clientState s₀ (zeroFillProg ⟨d.cntBase, d.bound⟩) with hs₁_def
  -- Stage 2: histogram
  obtain ⟨hsafe2, hv2, hmc2, hfr2, hmod2, _, _, hkeys2, hhist2⟩ :=
    iterate_spec histStep HistStepSafe w d 3 d.n
      (fun m idx s => idx = m ∧ s.frontier = s₁.frontier ∧
        (∀ i < d.n, s.mem (d.keyBase + i) = keyFn i) ∧
        ∀ b < d.bound, s.mem (d.cntBase + b) = Nat.count (fun j => keyFn j = b) m)
      (fun a => d.cntBase ≤ a ∧ a < d.cntBase + d.bound)
      (fun m hm idx s ⟨hidx, hsfr, hkeys_s, hcnt⟩ => by
        subst idx
        have hkm : s.mem (d.keyBase + m) = keyFn m := hkeys_s m hm
        have hkm_lt : keyFn m < d.bound := hkeys m hm
        have hcm : s.mem (d.cntBase + keyFn m) = Nat.count (fun j => keyFn j = keyFn m) m :=
          hcnt (keyFn m) hkm_lt
        have hcnt_le : s.mem (d.cntBase + keyFn m) ≤ m := hcm ▸ Nat.count_le _
        have hstep_st : (Memory.spec 0).clientState s (histStep (d, m)) =
            ⟨Function.update s.mem (d.cntBase + keyFn m) (s.mem (d.cntBase + keyFn m) + 1),
              s.frontier⟩ := by
          unfold histStep; dsimp only; rw [clientState_bind_read, hkm, clientState_bind_read,
            clientState_bind_write, clientState_pure]
        have hstep_res : (Memory.spec 0).clientResult s (histStep (d, m)) = m + 1 := by
          unfold histStep; dsimp only; rw [clientResult_bind_read, hkm, clientResult_bind_read,
            clientResult_bind_write, clientResult_pure]
        have hsfr_eq : s.frontier = s₀.frontier := hsfr.trans hfr1
        refine ⟨⟨hfit_key.of_le (by dsimp only; omega),
            hfit_cnt.of_le (by dsimp only; rw [hkm]; omega),
            hfit_in.of_le (by dsimp only; rw [hkm]; omega),
            hfit_in.of_le (by dsimp only; omega)⟩,
          validHistory_read_bind (by dsimp only; omega)
            (validHistory_read_bind (by dsimp only; rw [hkm]; omega)
              (validHistory_write_bind (by dsimp only; rw [hkm]; omega)
                (hfit_in.of_le (by dsimp only; rw [hkm]; omega))
                (validHistory_pure w _ _))),
          memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hstep_st],
          fun x hx => by rw [hstep_st]; exact Function.update_of_ne (by omega) _ _,
          ⟨hstep_res, by rw [hstep_st]; exact hsfr,
            fun i hi => by
              rw [hstep_st]; dsimp only
              rw [Function.update_of_ne (by omega)]; exact hkeys_s i hi,
            fun b hb => by
              rw [hstep_st]; dsimp only
              rw [Nat.count_succ]
              by_cases hbe : keyFn m = b
              · rw [hbe, Function.update_self, hcnt b hb]; simp
              · rw [Function.update_of_ne (by omega), hcnt b hb]; simp [hbe]⟩⟩)
      0 s₁ ⟨rfl, rfl, fun i hi => hmod1 _ (by omega),
        fun b hb => by simpa using hzero1 b hb⟩
  set s₂ := (Memory.spec 0).clientState s₁ (iterate histStep d d.n 0) with hs₂_def
  -- Stage 3: prefix sums
  obtain ⟨hsafe3, hv3, hmc3, hfr3, hmod3, _, _, _, hpref3, _⟩ :=
    iterate_spec prefixStep PrefixStepSafe w d 2 d.bound
      (fun m st s => st.b = m ∧ st.acc = Nat.count (fun j => keyFn j < m) d.n ∧
        s.frontier = s₂.frontier ∧
        (∀ b < m, s.mem (d.cntBase + b) = Nat.count (fun j => keyFn j < b) d.n) ∧
        (∀ b, m ≤ b → b < d.bound → s.mem (d.cntBase + b) = Nat.count (fun j => keyFn j = b) d.n))
      (fun a => d.cntBase ≤ a ∧ a < d.cntBase + d.bound)
      (fun m hm st s ⟨hb_eq, hacc_eq, hsfr, hlt_s, hge_s⟩ => by
        have hcm : s.mem (d.cntBase + m) = Nat.count (fun j => keyFn j = m) d.n :=
          hge_s m le_rfl hm
        have hsum_eq : st.acc + s.mem (d.cntBase + m) =
            Nat.count (fun j => keyFn j < m + 1) d.n := by
          rw [hacc_eq, hcm, ← count_lt_succ]
        have hsum_le : st.acc + s.mem (d.cntBase + m) ≤ d.n :=
          hsum_eq ▸ Nat.count_le _
        have hacc_le : st.acc ≤ d.n := hacc_eq ▸ Nat.count_le _
        have hstep_st : (Memory.spec 0).clientState s (prefixStep (d, st)) =
            ⟨Function.update s.mem (d.cntBase + m) st.acc, s.frontier⟩ := by
          unfold prefixStep; dsimp only; rw [hb_eq, clientState_bind_read,
            clientState_bind_write, clientState_pure]
        have hstep_res : (Memory.spec 0).clientResult s (prefixStep (d, st)) =
            ⟨m + 1, st.acc + s.mem (d.cntBase + m)⟩ := by
          unfold prefixStep; dsimp only; rw [hb_eq, clientResult_bind_read,
            clientResult_bind_write, clientResult_pure]
        have hsfr_eq : s.frontier = s₀.frontier := hsfr.trans (hfr2.trans hfr1)
        refine ⟨⟨hfit_cnt.of_le (by dsimp only; omega), hfit_cnt.of_le (by dsimp only; omega),
            hfit_in.of_le (by dsimp only; rw [hb_eq]; omega)⟩,
          validHistory_read_bind (by dsimp only; omega)
            (validHistory_write_bind (by dsimp only; omega) (hfit_in.of_le (by dsimp only; omega))
              (validHistory_pure w _ _)),
          memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hstep_st],
          fun x hx => by rw [hstep_st]; exact Function.update_of_ne (by omega) _ _,
          ⟨by rw [hstep_res], by rw [hstep_res]; exact hsum_eq, by rw [hstep_st]; exact hsfr,
            fun b hb => by
              rw [hstep_st]; dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt' | rfl
              · rw [Function.update_of_ne (by omega)]; exact hlt_s b hlt'
              · rw [Function.update_self, hacc_eq],
            fun b hbm hb => by
              rw [hstep_st]; dsimp only
              rw [Function.update_of_ne (by omega)]; exact hge_s b (by omega) hb⟩⟩)
      ⟨0, 0⟩ s₂ ⟨rfl, by simp, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun b _ hb => hhist2 b hb⟩
  set s₃ := (Memory.spec 0).clientState s₂ (iterate prefixStep d d.bound ⟨0, 0⟩) with hs₃_def
  -- Stage 4: stable scatter
  obtain ⟨hsafe4, hv4, hmc4, hfr4, hmod4, _, _, _, _, _, hout4⟩ :=
    iterate_spec scatterStep ScatterStepSafe w d 5 d.n
      (fun m idx s => idx = m ∧ s.frontier = s₃.frontier ∧
        (∀ i < d.n, s.mem (d.inBase + i) = s₀.mem (d.inBase + i)) ∧
        (∀ i < d.n, s.mem (d.keyBase + i) = keyFn i) ∧
        (∀ b < d.bound, s.mem (d.cntBase + b) =
          Nat.count (fun j => keyFn j < b) d.n + Nat.count (fun j => keyFn j = b) m) ∧
        (∀ i < m, s.mem (d.outBase + position keyFn d.n i) = s₀.mem (d.inBase + i)))
      (fun a => (d.outBase ≤ a ∧ a < d.outBase + d.n) ∨ (d.cntBase ≤ a ∧ a < d.cntBase + d.bound))
      (fun m hm idx s ⟨hidx, hsfr, hin_s, hkey_s, hcnt_s, hout_s⟩ => by
        subst idx
        have hvm : s.mem (d.inBase + m) = s₀.mem (d.inBase + m) := hin_s m hm
        have hkm : s.mem (d.keyBase + m) = keyFn m := hkey_s m hm
        have hkm_lt : keyFn m < d.bound := hkeys m hm
        have hpm : s.mem (d.cntBase + keyFn m) = position keyFn d.n m :=
          hcnt_s (keyFn m) hkm_lt
        have hpm_lt : position keyFn d.n m < d.n := position_lt keyFn hm
        have hstep_st : (Memory.spec 0).clientState s (scatterStep (d, m)) =
            ⟨Function.update
              (Function.update s.mem (d.outBase + position keyFn d.n m) (s₀.mem (d.inBase + m)))
              (d.cntBase + keyFn m) (position keyFn d.n m + 1), s.frontier⟩ := by
          unfold scatterStep; dsimp only
          rw [clientState_bind_read, hvm, clientState_bind_read, hkm, clientState_bind_read, hpm,
            clientState_bind_write, clientState_bind_write, clientState_pure]
        have hstep_res : (Memory.spec 0).clientResult s (scatterStep (d, m)) = m + 1 := by
          unfold scatterStep; dsimp only
          rw [clientResult_bind_read, hvm, clientResult_bind_read, hkm, clientResult_bind_read, hpm,
            clientResult_bind_write, clientResult_bind_write, clientResult_pure]
        have hsfr_eq : s.frontier = s₀.frontier := hsfr.trans (hfr3.trans (hfr2.trans hfr1))
        refine ⟨⟨hfit_in.of_le (by dsimp only; omega), hfit_key.of_le (by dsimp only; omega),
            hfit_cnt.of_le (by dsimp only; rw [hkm]; omega),
            hfit_out.of_le (by dsimp only; rw [hkm, hpm]; omega),
            hfit_in.of_le (by dsimp only; rw [hkm, hpm]; omega),
            hfit_in.of_le (by dsimp only; omega)⟩,
          validHistory_read_bind (by dsimp only; omega)
            (validHistory_read_bind (by dsimp only; omega)
              (validHistory_read_bind (by dsimp only; rw [hkm]; omega)
                (validHistory_write_bind (by dsimp only; rw [hkm, hpm]; omega) (hvm ▸ hvals m hm)
                  (validHistory_write_bind (by dsimp only; rw [hkm]; omega)
                    (hfit_in.of_le (by dsimp only; rw [hkm, hpm]; omega))
                    (validHistory_pure w _ _))))),
          memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
              memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hstep_st],
          fun x hx => by
            rw [hstep_st]; dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
          ⟨hstep_res, by rw [hstep_st]; exact hsfr,
            fun i hi => by
              rw [hstep_st]; dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hin_s i hi,
            fun i hi => by
              rw [hstep_st]; dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hkey_s i hi,
            fun b hb => by
              rw [hstep_st]; dsimp only
              rw [Nat.count_succ]
              by_cases hbe : keyFn m = b
              · rw [hbe, Function.update_self]; simp only [position, hbe, ↓reduceIte]; omega
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hcnt_s b hb]
                simp [hbe],
            fun i hi => by
              rw [hstep_st]; dsimp only
              have hpi_lt : position keyFn d.n i < d.n := position_lt keyFn (by omega)
              rw [Function.update_of_ne (by omega)]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
              · have hne : position keyFn d.n i ≠ position keyFn d.n m := fun heq => by
                  have hfeq := position_injective keyFn d.n
                    (a₁ := ⟨i, hlt'.trans hm⟩) (a₂ := ⟨m, hm⟩) heq
                  have : i = m := congrArg Fin.val hfeq
                  omega
                rw [Function.update_of_ne (by omega)]; exact hout_s i hlt'
              · rw [Function.update_self]⟩⟩)
      0 s₃ ⟨rfl, rfl,
        fun i hi => (hmod3 _ (by omega)).trans ((hmod2 _ (by omega)).trans (hmod1 _ (by omega))),
        fun i hi => (hmod3 _ (by omega)).trans (hkeys2 i hi),
        fun b hb => by simpa using hpref3 b hb,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
  -- Combine all 4 stages
  have hst_eq : (Memory.spec 0).clientState s₀ (countingSortKeysProg d) =
      (Memory.spec 0).clientState s₃ (iterate scatterStep d d.n 0) := by
    unfold countingSortKeysProg histProg prefixProg scatterProg
    rw [clientState_bind, ← hs₁_def, clientState_bind, ← hs₂_def, clientState_bind, ← hs₃_def]
  have hvh : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (countingSortKeysProg d)) := by
    unfold countingSortKeysProg histProg prefixProg scatterProg
    refine validHistory_bind_step hv1 ?_
    rw [← hs₁_def]
    refine validHistory_bind_step hv2 ?_
    rw [← hs₂_def]
    refine validHistory_bind_step hv3 ?_
    rw [← hs₃_def]
    exact hv4
  have hmc_all : memoryCost (countingSortKeysProg d) s₀ ≤ 8 * d.n + 3 * d.bound := by
    unfold countingSortKeysProg histProg prefixProg scatterProg
    rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', ← hs₂_def, memoryCost_bind', ← hs₃_def]
    omega
  have hsafe_all : CountSortSafe w d s₀ := by
    unfold CountSortSafe HistProgSafe PrefixProgSafe ScatterProgSafe histProg prefixProg
    dsimp only
    rw [← hs₁_def, ← hs₂_def, ← hs₃_def]
    exact ⟨hsafe1, hsafe2, hsafe3, hsafe4⟩
  clear_value s₁ s₂ s₃
  refine ⟨hsafe_all, hvh, hmc_all, ?_, ?_, ?_⟩
  · rw [hst_eq]
    exact hfr4.trans (hfr3.trans (hfr2.trans hfr1))
  · intro a hno hnc
    rw [hst_eq]
    exact (hmod4 a (fun h => h.elim hno hnc)).trans
      ((hmod3 a hnc).trans ((hmod2 a hnc).trans (hmod1 a hnc)))
  · intro i hi
    rw [hst_eq]
    exact hout4 i hi

end

end Papers.arxiv_2307_01967
