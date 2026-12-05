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

public import Papers.arxiv_2307_01967.OVReduction
public import Papers.arxiv_2307_01967.WordRAM.GeneralKMawProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Word-RAM Kernels for the OV-to-Generalized-MAW Reduction Preprocessor

Provides the canonical flat Word-RAM OV input encoding `encodeOVInstance`, memory-slice equality
helpers (`MemSliceEq`), the `encodeGeneralKQuery` decomposition for `ovStrings`, and the five
`realize`-certified emission and copy kernels (`copySliceProg`, `linTripleProg`, `len2KillerProg`,
`condTripleProg`, `allCoordsProg`) assembled by `OVPrepProg`.

## Main definitions

* `Papers.arxiv_2307_01967.encodeOVInstance`: canonical flat Word-RAM encoding of `(A, B)`.
* `Papers.arxiv_2307_01967.copySliceProg`, `linTripleProg`, `len2KillerProg`, `allCoordsProg`.

## Main results

* `Papers.arxiv_2307_01967.length_encodeOVInstance`, `encodeGeneralKQuery_ovStrings`.
* `Papers.arxiv_2307_01967.copySliceProg_spec`, `linTripleProg_spec`, `len2KillerProg_spec`,
  `allCoordsProg_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: Canonical OV flat input encoding and `MemSliceEq` bridges -/

public section

/-- Canonical flat Word-RAM input encoding of an Orthogonal Vectors instance `(A, B)`:
`[|A|, |B|, d]` followed by row-major `0/1` coordinate arrays for `A` and `B`, where
`d = OV.dim (A, B)`. -/
@[expose] def encodeOVInstance (A B : List (List Bool)) : List ℕ :=
  let d := Cslib.Complexity.OV.dim (A, B)
  [A.length, B.length, d] ++
    (List.range A.length).flatMap (fun r =>
      (List.range d).map (fun j => if (A.getD r []).getD j false then 1 else 0)) ++
    (List.range B.length).flatMap (fun s =>
      (List.range d).map (fun j => if (B.getD s []).getD j false then 1 else 0))

/-- Evaluation equation for `encodeOVInstance`. -/
theorem encodeOVInstance_val (A B : List (List Bool)) :
    encodeOVInstance A B =
      let d := Cslib.Complexity.OV.dim (A, B)
      [A.length, B.length, d] ++
        (List.range A.length).flatMap (fun r =>
          (List.range d).map (fun j => if (A.getD r []).getD j false then 1 else 0)) ++
        (List.range B.length).flatMap (fun s =>
          (List.range d).map (fun j => if (B.getD s []).getD j false then 1 else 0)) := rfl

/-- Length of `encodeOVInstance A B` is `3 + (|A| + |B|) * OV.dim (A, B)`. -/
theorem length_encodeOVInstance (A B : List (List Bool)) :
    (encodeOVInstance A B).length = 3 + (A.length + B.length) * Cslib.Complexity.OV.dim (A, B) := by
  have hflat : ∀ (n d : ℕ) (f : ℕ → ℕ → ℕ),
      ((List.range n).flatMap (fun r => (List.range d).map (f r))).length = n * d := by
    intro n d f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih, List.length_map, List.length_range, Nat.succ_mul]
  unfold encodeOVInstance; dsimp only
  rw [List.length_append, List.length_append, hflat, hflat]
  simp only [List.length_cons, List.length_nil]
  ring

end

public section

/-- Memory slice `mem[base .. base + l.length)` matches `l`. -/
@[expose] def MemSliceEq (mem : ℕ → ℕ) (base : ℕ) (l : List ℕ) : Prop :=
  ∀ p (hp : p < l.length), mem (base + p) = l[p]

/-- Every memory slice matches the empty list. -/
theorem memSliceEq_nil (mem : ℕ → ℕ) (base : ℕ) : MemSliceEq mem base [] :=
  fun _ hp => absurd hp (Nat.not_lt_zero _)

/-- A single memory cell matches a singleton list. -/
theorem memSliceEq_singleton {mem : ℕ → ℕ} {base v : ℕ} (h : mem base = v) :
    MemSliceEq mem base [v] := fun p hp => by
  have hp0 : p = 0 := by simp at hp; omega
  subst hp0; simpa using h

/-- Concatenation of adjacent memory slices. -/
theorem memSliceEq_append {mem : ℕ → ℕ} {base : ℕ} {l₁ l₂ : List ℕ}
    (h1 : MemSliceEq mem base l₁) (h2 : MemSliceEq mem (base + l₁.length) l₂) :
    MemSliceEq mem base (l₁ ++ l₂) := fun p hp => by
  by_cases hlt : p < l₁.length
  · rw [List.getElem_append_left hlt]; exact h1 p hlt
  · rw [List.getElem_append_right (by omega)]
    have hq : p - l₁.length < l₂.length := by simp only [List.length_append] at hp; omega
    have hidx : base + p = base + l₁.length + (p - l₁.length) := by omega
    rw [hidx]; exact h2 (p - l₁.length) hq

/-- Congruence of `MemSliceEq` on the slice range. -/
theorem memSliceEq_congr {mem₁ mem₂ : ℕ → ℕ} {base : ℕ} {l : List ℕ}
    (h : MemSliceEq mem₁ base l)
    (heq : ∀ a, base ≤ a → a < base + l.length → mem₂ a = mem₁ a) :
    MemSliceEq mem₂ base l := fun p hp => by
  rw [heq (base + p) (by omega) (by omega)]; exact h p hp

/-- Exact equality with `(Data.init words).mem` from header, payload slice, and zero tail. -/
theorem mem_eq_dataInit_of_slice {mem : ℕ → ℕ} {words : List ℕ}
    (h0 : mem 0 = words.length) (h1 : MemSliceEq mem 1 words)
    (h2 : ∀ a, 1 + words.length ≤ a → mem a = 0) :
    mem = (Data.init (r := 0) words).mem := by
  funext a
  cases a with
  | zero => exact h0
  | succ k =>
    change mem (k + 1) = words.getD k 0
    by_cases hk : k < words.length
    · rw [Nat.add_comm, h1 k hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rfl
    · rw [h2 (k + 1) (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl

/-- Row-major indexing into a `flatMap` of fixed-length `range`-mapped rows. -/
theorem flatMap_range_getElem_eq (n d : ℕ) (f : ℕ → ℕ → ℕ) (r j : ℕ)
    (hr : r < n) (hj : j < d) :
    ((List.range n).flatMap (fun i => (List.range d).map (f i)))[r * d + j]'(by
      have hlen : ((List.range n).flatMap (fun i => (List.range d).map (f i))).length = n * d := by
        clear hr; induction n with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
            ih, List.length_map, List.length_range, Nat.succ_mul]
      have h1 : (r + 1) * d ≤ n * d := Nat.mul_le_mul_right d hr
      rw [Nat.add_mul, Nat.one_mul] at h1; omega) = f r j := by
  induction n with
  | zero => omega
  | succ m ih =>
    have hlen_m : ((List.range m).flatMap (fun i => (List.range d).map (f i))).length = m * d := by
      clear ih hr; induction m with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
          ihk, List.length_map, List.length_range, Nat.succ_mul]
    have hsplit : (List.range (m + 1)).flatMap (fun i => (List.range d).map (f i)) =
        (List.range m).flatMap (fun i => (List.range d).map (f i)) ++ (List.range d).map (f m) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hrm : r < m
    · have hlt : r * d + j < m * d := by
        have h1 : (r + 1) * d ≤ m * d := Nat.mul_le_mul_right d hrm
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hstep : ((List.range (m + 1)).flatMap (fun i => (List.range d).map (f i)))[r * d + j]'(by
          rw [hsplit, List.length_append, hlen_m, List.length_map, List.length_range]
          omega) =
          ((List.range m).flatMap (fun i => (List.range d).map (f i)) ++
            (List.range d).map (f m))[r * d + j]'(by
            rw [List.length_append, hlen_m, List.length_map, List.length_range]; omega) := by
        simp only [hsplit]
      rw [hstep, List.getElem_append_left (by omega)]
      exact ih hrm
    · have hreq : r = m := by omega
      subst hreq
      have hstep : ((List.range (r + 1)).flatMap (fun i => (List.range d).map (f i)))[r * d + j]'(by
          rw [hsplit, List.length_append, hlen_m, List.length_map, List.length_range]
          omega) =
          ((List.range r).flatMap (fun i => (List.range d).map (f i)) ++
            (List.range d).map (f r))[r * d + j]'(by
            rw [List.length_append, hlen_m, List.length_map, List.length_range]; omega) := by
        simp only [hsplit]
      rw [hstep, List.getElem_append_right (by omega)]
      have hsub : r * d + j -
          ((List.range r).flatMap (fun i => (List.range d).map (f i))).length = j := by omega
      simp only [hsub, List.getElem_map, List.getElem_range]

private theorem map_val_finRange (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem finRange_add_four (d : ℕ) :
    (List.finRange (d + 4)).map Fin.val =
      0 :: ((List.range d).map (· + 1) ++ [d + 1, d + 2, d + 3]) := by
  rw [map_val_finRange]
  have hr : List.range (d + 4) = List.range (d + 1) ++ [d + 1, d + 2, d + 3] := by
    rw [show d + 4 = (d + 1) + 3 by omega, List.range_add]
    have h3 : List.range 3 = [0, 1, 2] := by decide
    rw [h3]; simp [Nat.add_assoc]
  rw [hr, List.range_succ_eq_map]
  simp

private theorem concatStrings_eq_flatMap {k : ℕ} (S : Fin (k + 1) → List ℕ) :
    concatStrings S = (List.finRange (k + 1)).flatMap S := by
  rw [concatStrings_split S ⟨0, Nat.succ_pos k⟩]
  have h0 : List.finRange (k + 1) = ⟨0, Nat.succ_pos k⟩ :: (List.finRange (k + 1)).drop 1 := by
    rw [List.finRange_succ]; rfl
  rw [h0]; simp

/-- Exact flat word decomposition of `encodeGeneralKQuery` on `(ovStrings A B, ovBitVec d)`. -/
theorem encodeGeneralKQuery_ovStrings (A B : List (List Bool)) :
    let d := Cslib.Complexity.OV.dim (A, B)
    let M := max A.length B.length
    encodeGeneralKQuery (ovStrings A B) (ovBitVec d) (11 * M + 2) =
      [11 * M + 2, d + 4, 1] ++ List.replicate (d + 3) 0 ++
      [(ovMainString A B).length] ++
      (List.range d).map (fun j => (ovCoordString A B j).length) ++
      [(ovLen2Killer M).length, (ovPKiller A B).length, (ovQKiller A B).length] ++
      ovMainString A B ++
      (List.range d).flatMap (ovCoordString A B) ++
      ovLen2Killer M ++ ovPKiller A B ++ ovQKiller A B := by
  dsimp only
  set d := Cslib.Complexity.OV.dim (A, B)
  set M := max A.length B.length
  have hbv : (List.finRange (d + 4)).map (fun i => if ovBitVec d i then 1 else 0) =
      1 :: List.replicate (d + 3) 0 := by
    have hfn : (fun i : Fin (d + 4) => if ovBitVec d i then 1 else 0) =
        (fun n => if n = 0 then 1 else 0) ∘ Fin.val := by
      funext i; simp [ovBitVec_apply]
    rw [hfn, ← List.map_map, map_val_finRange, List.range_succ_eq_map, List.map_cons]
    simp only [↓reduceIte, List.cons.injEq, true_and]
    rw [List.map_map]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  have hf_val : ∀ (i : Fin (d + 4)),
      ovStrings A B i =
        (fun m => if m = 0 then ovMainString A B
          else if m ≤ d then ovCoordString A B (m - 1)
          else if m = d + 1 then ovLen2Killer M
          else if m = d + 2 then ovPKiller A B
          else ovQKiller A B) i.val := fun _ => rfl
  let g : ℕ → List ℕ := fun m =>
    if m = 0 then ovMainString A B
    else if m ≤ d then ovCoordString A B (m - 1)
    else if m = d + 1 then ovLen2Killer M
    else if m = d + 2 then ovPKiller A B
    else ovQKiller A B
  have hg0 : g 0 = ovMainString A B := by simp [g]
  have hgc_val : ∀ j ∈ List.range d, g (j + 1) = ovCoordString A B j := by
    intro j hj; simp only [List.mem_range] at hj
    have h2 : j + 1 ≤ d := by omega
    simp [g, h2]
  have hgd1 : g (d + 1) = ovLen2Killer M := by
    have h2 : ¬ d + 1 ≤ d := by omega
    simp [g, h2]
  have hgd2 : g (d + 2) = ovPKiller A B := by simp [g]
  have hgd3 : g (d + 3) = ovQKiller A B := by simp [g]
  have hlens : (List.finRange (d + 4)).map (fun i => (ovStrings A B i).length) =
      [(ovMainString A B).length] ++
      (List.range d).map (fun j => (ovCoordString A B j).length) ++
      [(ovLen2Killer M).length, (ovPKiller A B).length, (ovQKiller A B).length] := by
    have hcomp : (fun i : Fin (d + 4) => (ovStrings A B i).length) =
        (fun m => (g m).length) ∘ Fin.val := funext fun i => congrArg List.length (hf_val i)
    rw [hcomp, ← List.map_map, finRange_add_four, List.map_cons, List.map_append, List.map_map]
    rw [hg0, List.map_congr_left (fun j hj =>
      show ((fun m => (g m).length) ∘ (· + 1)) j = (ovCoordString A B j).length from
        congrArg List.length (hgc_val j hj))]
    simp [hgd1, hgd2, hgd3]
  have hcat : concatStrings (ovStrings A B) =
      ovMainString A B ++ (List.range d).flatMap (ovCoordString A B) ++
      ovLen2Killer M ++ ovPKiller A B ++ ovQKiller A B := by
    rw [concatStrings_eq_flatMap]
    have hcomp : ovStrings A B = fun i => g i.val := funext hf_val
    rw [hcomp, show (List.finRange (d + 4)).flatMap (fun i => g i.val) =
      ((List.finRange (d + 4)).map Fin.val).flatMap g from (List.flatMap_map ..).symm,
      finRange_add_four, List.flatMap_cons, List.flatMap_append, List.flatMap_map]
    rw [hg0, List.flatMap_congr hgc_val]
    simp [hgd1, hgd2, hgd3, List.append_assoc]
  rw [encodeGeneralKQuery_val]
  rw [hbv, hlens, hcat]
  simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl

/-! ### Part 2: Four compact `realize`-certified emission and copy kernels -/

end

public section

/-- Three-word descriptor for `copySliceProg`. -/
structure CopySliceArgs where
  /-- Destination base address. -/
  dst : ℕ
  /-- Source base address. -/
  src : ℕ
  /-- Number of words to copy. -/
  len : ℕ

/-- Three-word encoding for `CopySliceArgs`. -/
word_enc_structure encCopySliceArgs : CopySliceArgs where
  dst : wordWords, src : wordWords, len : wordWords

/-- Registered `WordEncoding` for `CopySliceArgs`. -/
instance instWordEncodingCopySliceArgs : WordEncoding CopySliceArgs := ⟨3, encCopySliceArgs⟩

end

private def copySliceStep (x : CopySliceArgs × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (x.1.src + x.2)
  Memory.write (x.1.dst + x.2) v
  pure (x.2 + 1)

private abbrev CopySliceStepSafe (w : ℕ) (x : CopySliceArgs × ℕ) (_ : Memory.State) : Prop :=
  Fits w (x.1.src + x.2) ∧ Fits w (x.1.dst + x.2) ∧ Fits w (x.2 + 1)

private theorem copySliceStep_realizes :
    Realizes .exact copySliceStep (appendWords encCopySliceArgs wordWords) wordWords
      CopySliceStepSafe (fun _ _ => 0) := by
  unfold copySliceStep
  realize
  all_goals rcases h with ⟨h1, h2, h3⟩; first | exact h1 | exact h2 | exact h3

private theorem one_le_mc_copySliceStep (x : CopySliceArgs × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (copySliceStep x) s := by
  unfold copySliceStep; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- Copies `a.len` words from `a.src` to `a.dst`. -/
def copySliceProg (a : CopySliceArgs) : Memory.Prog ℕ :=
  iterate copySliceStep a a.len 0

/-- Safety precondition for `copySliceProg`. -/
def CopySliceSafe (w : ℕ) (a : CopySliceArgs) (s : Memory.State) : Prop :=
  iterationSafe copySliceStep CopySliceStepSafe w a a.len 0 s

/-- `realize` certificate for `copySliceProg`. -/
theorem copySliceProg_realizes :
    Realizes .exact copySliceProg encCopySliceArgs wordWords CopySliceSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact copySliceProg encCopySliceArgs wordWords CopySliceSafe
      (fun a s => iterationWork copySliceStep (fun _ _ => 0) a a.len 0 s) := by
    unfold copySliceProg; realize [copySliceStep_realizes]; exact h
  refine hraw.mono_mul 1 fun a s => ?_
  have hw := iterationWork_zero_le copySliceStep one_le_mc_copySliceStep a a.len 0 s
  unfold copySliceProg; omega

private theorem iterate_inv_loop {α β : Type} (step : α × β → Memory.Prog β)
    (Safe : ℕ → α × β → Memory.State → Prop) (w : ℕ) (a : α) (C N : ℕ)
    (Inv : ℕ → β → Memory.State → Prop)
    (hstep : ∀ m < N, ∀ st s, Inv m st s →
      Safe w (a, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (step (a, st))) ∧
      memoryCost (step (a, st)) s ≤ C ∧
      Inv (m + 1) ((Memory.spec 0).clientResult s (step (a, st)))
        ((Memory.spec 0).clientState s (step (a, st))))
    {st₀ : β} {s₀ : Memory.State} (hinit : Inv 0 st₀ s₀) :
    iterationSafe step Safe w a N st₀ s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (iterate step a N st₀)) ∧
    memoryCost (iterate step a N st₀) s₀ ≤ C * N ∧
    Inv N ((Memory.spec 0).clientResult s₀ (iterate step a N st₀))
      ((Memory.spec 0).clientState s₀ (iterate step a N st₀)) := by
  have hgo : ∀ rem m, m + rem ≤ N → ∀ st s, Inv m st s →
      iterationSafe step Safe w a rem st s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate step a rem st)) ∧
      memoryCost (iterate step a rem st) s ≤ C * rem ∧
      Inv (m + rem) ((Memory.spec 0).clientResult s (iterate step a rem st))
        ((Memory.spec 0).clientState s (iterate step a rem st)) := by
    intro rem; induction rem with
    | zero =>
      intro m _ st s hi
      exact ⟨trivial, validHistory_pure w _ _,
        by dsimp only [iterate]; simp only [memoryCost_pure, Nat.zero_le],
        by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]; exact hi⟩
    | succ rem ih =>
      intro m hm st s hi
      obtain ⟨hs1, hv1, hc1, hi1⟩ := hstep m (by omega) st s hi
      obtain ⟨hs2, hv2, hc2, hi2⟩ := ih (m + 1) (by omega) _ _ hi1
      refine ⟨⟨hs1, hs2⟩, by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
        by dsimp only [iterate]; rw [memoryCost_bind', Nat.mul_succ]; omega,
        by dsimp only [iterate]; rw [clientResult_bind, clientState_bind,
             show m + (rem + 1) = m + 1 + rem by omega]; exact hi2⟩
  simpa only [Nat.zero_add] using hgo N 0 (by omega) st₀ s₀ hinit

/-- Exact specification of `copySliceProg`. -/
theorem copySliceProg_spec {w : ℕ} (a : CopySliceArgs) {s₀ : Memory.State}
    (hdisj : a.dst + a.len ≤ a.src ∨ a.src + a.len ≤ a.dst)
    (hfr_s : a.src + a.len ≤ s₀.frontier) (hfr_d : a.dst + a.len ≤ s₀.frontier)
    (hfit_s : Fits w (a.src + a.len)) (hfit_d : Fits w (a.dst + a.len))
    (hfit_vals : ∀ i < a.len, Fits w (s₀.mem (a.src + i))) :
    let s' := (Memory.spec 0).clientState s₀ (copySliceProg a)
    CopySliceSafe w a s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (copySliceProg a)) ∧
      memoryCost (copySliceProg a) s₀ ≤ 2 * a.len ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬(a.dst ≤ addr ∧ addr < a.dst + a.len) → s'.mem addr = s₀.mem addr) ∧
      (∀ i < a.len, s'.mem (a.dst + i) = s₀.mem (a.src + i)) := by
  dsimp only
  let Inv : ℕ → ℕ → Memory.State → Prop := fun m idx s =>
    idx = m ∧ s.frontier = s₀.frontier ∧
    (∀ addr, ¬(a.dst ≤ addr ∧ addr < a.dst + m) → s.mem addr = s₀.mem addr) ∧
    (∀ i < m, s.mem (a.dst + i) = s₀.mem (a.src + i))
  have hstep : ∀ m < a.len, ∀ idx s, Inv m idx s →
      CopySliceStepSafe w (a, idx) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (copySliceStep (a, idx))) ∧
      memoryCost (copySliceStep (a, idx)) s ≤ 2 ∧
      Inv (m + 1) ((Memory.spec 0).clientResult s (copySliceStep (a, idx)))
        ((Memory.spec 0).clientState s (copySliceStep (a, idx))) := by
    intro m hm idx s ⟨hidx, hsfr, hframe, hdone⟩
    subst idx
    have hsrc : s.mem (a.src + m) = s₀.mem (a.src + m) := hframe _ (by omega)
    have hst : (Memory.spec 0).clientState s (copySliceStep (a, m)) =
        ⟨Function.update s.mem (a.dst + m) (s₀.mem (a.src + m)), s.frontier⟩ := by
      unfold copySliceStep
      rw [clientState_bind_read, hsrc, clientState_bind_write, clientState_pure]
    have hres : (Memory.spec 0).clientResult s (copySliceStep (a, m)) = m + 1 := by
      unfold copySliceStep; rw [clientResult_bind_read, hsrc, clientResult_bind_write,
        clientResult_pure]
    refine ⟨by dsimp only [CopySliceStepSafe]
               exact ⟨hfit_s.of_le (by omega), hfit_d.of_le (by omega), hfit_s.of_le (by omega)⟩,
      by unfold copySliceStep; dsimp only
         refine validHistory_read_bind (by omega) ?_; rw [hsrc]
         exact validHistory_write_bind (by omega) (hfit_vals m hm) (validHistory_pure w _ _),
      by unfold copySliceStep; dsimp only
         rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsrc,
           memoryCost_bind', memoryCost_write, memoryCost_pure],
      by rw [hst, hres]
         refine ⟨rfl, hsfr, fun addr haddr => ?_, fun i hi => ?_⟩
         · dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe addr (by omega)
         · dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
           · rw [Function.update_of_ne (by omega)]; exact hdone i hlt
           · rw [Function.update_self]⟩
  obtain ⟨hsf, hv, hmc, _, hfr', hframe', hdone'⟩ :=
    iterate_inv_loop copySliceStep CopySliceStepSafe w a 2 a.len Inv hstep
      ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨hsf, hv, hmc, hfr', hframe', hdone'⟩

end

public section

/-- Eight-word descriptor for `linTripleProg`. -/
structure LinTripleArgs where
  /-- Destination base address. -/
  dst : ℕ
  /-- Initial first triple entry. -/
  a0 : ℕ
  /-- Stride of first triple entry. -/
  da : ℕ
  /-- Initial second triple entry. -/
  b0 : ℕ
  /-- Stride of second triple entry. -/
  db : ℕ
  /-- Initial third triple entry. -/
  c0 : ℕ
  /-- Stride of third triple entry. -/
  dc : ℕ
  /-- Number of triples to emit. -/
  len : ℕ

/-- Eight-word encoding for `LinTripleArgs`. -/
word_enc_structure encLinTripleArgs : LinTripleArgs where
  dst : wordWords, a0 : wordWords, da : wordWords, b0 : wordWords, db : wordWords,
  c0 : wordWords, dc : wordWords, len : wordWords

/-- Registered `WordEncoding` for `LinTripleArgs`. -/
instance instWordEncodingLinTripleArgs : WordEncoding LinTripleArgs := ⟨8, encLinTripleArgs⟩

end

private def linTripleStep (x : LinTripleArgs × ℕ) : Memory.Prog ℕ := do
  let a := x.1
  let i := x.2
  let p := a.dst + 3 * i
  Memory.write p (a.a0 + a.da * i)
  Memory.write (p + 1) (a.b0 + a.db * i)
  Memory.write (p + 2) (a.c0 + a.dc * i)
  pure (i + 1)

private abbrev LinTripleStepSafe (w : ℕ) (x : LinTripleArgs × ℕ) (_ : Memory.State) : Prop :=
  let a := x.1
  let i := x.2
  Fits w (a.dst + 3 * i + 2) ∧ Fits w 3 ∧ Fits w (a.a0 + a.da * i) ∧ Fits w (a.b0 + a.db * i) ∧
    Fits w (a.c0 + a.dc * i) ∧ Fits w (i + 1)

private theorem linTripleStep_realizes :
    Realizes .exact linTripleStep (appendWords encLinTripleArgs wordWords) wordWords
      LinTripleStepSafe (fun _ _ => 0) := by
  unfold linTripleStep
  realize
  all_goals
    rcases h with ⟨hp, h3, ha, hb, hc, hi⟩
    first
      | exact hp | exact h3 | exact ha | exact hb | exact hc | exact hi
      | exact hp.of_le (by omega)

private theorem one_le_mc_linTripleStep (x : LinTripleArgs × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (linTripleStep x) s := by
  unfold linTripleStep; rw [memoryCost_bind', memoryCost_write]; omega

public section

/-- Emits `a.len` affine triples `[a0 + da*i, b0 + db*i, c0 + dc*i]`. -/
def linTripleProg (a : LinTripleArgs) : Memory.Prog ℕ :=
  iterate linTripleStep a a.len 0

/-- Safety precondition for `linTripleProg`. -/
def LinTripleSafe (w : ℕ) (a : LinTripleArgs) (s : Memory.State) : Prop :=
  iterationSafe linTripleStep LinTripleStepSafe w a a.len 0 s

/-- `realize` certificate for `linTripleProg`. -/
theorem linTripleProg_realizes :
    Realizes .exact linTripleProg encLinTripleArgs wordWords LinTripleSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact linTripleProg encLinTripleArgs wordWords LinTripleSafe
      (fun a s => iterationWork linTripleStep (fun _ _ => 0) a a.len 0 s) := by
    unfold linTripleProg; realize [linTripleStep_realizes]; exact h
  refine hraw.mono_mul 1 fun a s => ?_
  have hw := iterationWork_zero_le linTripleStep one_le_mc_linTripleStep a a.len 0 s
  unfold linTripleProg; omega

/-- Length of a `flatMap` of triples over `List.range n`. -/
theorem length_flatMap_triple {n : ℕ} (f : ℕ → ℕ × ℕ × ℕ) :
    ((List.range n).flatMap (fun i => [(f i).1, (f i).2.1, (f i).2.2])).length = 3 * n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
    simp; omega

/-- Exact specification of `linTripleProg`. -/
theorem linTripleProg_spec {w : ℕ} (a : LinTripleArgs) {s₀ : Memory.State}
    (hfr : a.dst + 3 * a.len ≤ s₀.frontier)
    (hfit_d : Fits w (a.dst + 3 * a.len))
    (hfit_a : ∀ i < a.len, Fits w (a.a0 + a.da * i))
    (hfit_b : ∀ i < a.len, Fits w (a.b0 + a.db * i))
    (hfit_c : ∀ i < a.len, Fits w (a.c0 + a.dc * i)) :
    let s' := (Memory.spec 0).clientState s₀ (linTripleProg a)
    let lst := (List.range a.len).flatMap
      (fun i => [a.a0 + a.da * i, a.b0 + a.db * i, a.c0 + a.dc * i])
    LinTripleSafe w a s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (linTripleProg a)) ∧
      memoryCost (linTripleProg a) s₀ ≤ 3 * a.len ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬(a.dst ≤ addr ∧ addr < a.dst + 3 * a.len) → s'.mem addr = s₀.mem addr) ∧
      MemSliceEq s'.mem a.dst lst := by
  dsimp only
  let trip : ℕ → List ℕ := fun i => [a.a0 + a.da * i, a.b0 + a.db * i, a.c0 + a.dc * i]
  let Inv : ℕ → ℕ → Memory.State → Prop := fun m idx s =>
    idx = m ∧ s.frontier = s₀.frontier ∧
    (∀ addr, ¬(a.dst ≤ addr ∧ addr < a.dst + 3 * m) → s.mem addr = s₀.mem addr) ∧
    MemSliceEq s.mem a.dst ((List.range m).flatMap trip)
  have hlen_m : ∀ m, ((List.range m).flatMap trip).length = 3 * m := fun m =>
    length_flatMap_triple (fun i => (a.a0 + a.da * i, a.b0 + a.db * i, a.c0 + a.dc * i))
  have hstep : ∀ m < a.len, ∀ idx s, Inv m idx s →
      LinTripleStepSafe w (a, idx) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (linTripleStep (a, idx))) ∧
      memoryCost (linTripleStep (a, idx)) s ≤ 3 ∧
      Inv (m + 1) ((Memory.spec 0).clientResult s (linTripleStep (a, idx)))
        ((Memory.spec 0).clientState s (linTripleStep (a, idx))) := by
    intro m hm idx s ⟨hidx, hsfr, hframe, hslice⟩
    subst idx
    have hst : (Memory.spec 0).clientState s (linTripleStep (a, m)) =
        ⟨Function.update (Function.update (Function.update s.mem (a.dst + 3 * m)
          (a.a0 + a.da * m)) (a.dst + 3 * m + 1) (a.b0 + a.db * m))
          (a.dst + 3 * m + 2) (a.c0 + a.dc * m), s.frontier⟩ := by
      unfold linTripleStep; dsimp only
      rw [clientState_bind_write, clientState_bind_write, clientState_bind_write, clientState_pure]
    have hres : (Memory.spec 0).clientResult s (linTripleStep (a, m)) = m + 1 := by
      unfold linTripleStep; dsimp only
      rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_pure]
    refine ⟨by dsimp only [LinTripleStepSafe]
               exact ⟨hfit_d.of_le (by omega), hfit_d.of_le (by omega), hfit_a m hm, hfit_b m hm,
                 hfit_c m hm, hfit_d.of_le (by omega)⟩,
      by unfold linTripleStep; dsimp only
         exact validHistory_write_bind (by omega) (hfit_a m hm)
           (validHistory_write_bind (by dsimp only; omega) (hfit_b m hm)
             (validHistory_write_bind (by dsimp only; omega) (hfit_c m hm)
               (validHistory_pure w _ _))),
      by unfold linTripleStep; dsimp only
         rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
           memoryCost_write, clientState_write, memoryCost_bind', memoryCost_write,
           memoryCost_pure],
      by rw [hst, hres]
         refine ⟨rfl, hsfr, fun addr haddr => ?_, ?_⟩
         · dsimp only
           rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_of_ne (by omega)]
           exact hframe addr (by omega)
         · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
           refine memSliceEq_append (memSliceEq_congr hslice fun addr h1 h2 => by
             rw [hlen_m m] at h2; dsimp only
             rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
               Function.update_of_ne (by omega)]) ?_
           rw [hlen_m m]
           intro q hq
           have hq3 : q < 3 := by simpa [trip] using hq
           have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
           rcases hcases with rfl | rfl | rfl <;>
             simp [trip, Function.update_of_ne, Function.update_self, Nat.add_assoc]⟩
  obtain ⟨hsf, hv, hmc, _, hfr', hframe', hslice'⟩ :=
    iterate_inv_loop linTripleStep LinTripleStepSafe w a 3 a.len Inv hstep
      ⟨rfl, rfl, fun _ _ => rfl, memSliceEq_nil _ _⟩
  exact ⟨hsf, hv, hmc, hfr', hframe', hslice'⟩

end

private def len2KillerStep (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let dst := x.1.1
  let M := x.1.2
  let t := x.2
  Memory.write (dst + 2 * t) t
  Memory.write (dst + 2 * t + 1) (1 + 4 * M + t)
  pure (t + 1)

private abbrev Len2KillerStepSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (_ : Memory.State) : Prop :=
  Fits w (x.1.1 + 2 * x.2 + 1) ∧ Fits w (1 + 4 * x.1.2 + x.2) ∧ Fits w (x.2 + 1) ∧ Fits w 4

private theorem len2KillerStep_realizes :
    Realizes .exact len2KillerStep (appendWords (appendWords wordWords wordWords) wordWords)
      wordWords Len2KillerStepSafe (fun _ _ => 0) := by
  unfold len2KillerStep
  realize
  all_goals
    rcases h with ⟨h1, h2, h3, h4⟩
    first
      | exact h1 | exact h2 | exact h3 | exact h4
      | exact h1.of_le (by omega) | exact h4.of_le (by omega)

private theorem one_le_mc_len2KillerStep (x : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (len2KillerStep x) s := by
  unfold len2KillerStep; rw [memoryCost_bind', memoryCost_write]; omega

public section

/-- Emits the length-2 killer string `ovLen2Killer M` at `dst`. -/
def len2KillerProg (x : ℕ × ℕ) : Memory.Prog ℕ :=
  iterate len2KillerStep x (1 + 4 * x.2) 0

/-- Safety precondition for `len2KillerProg`. -/
def Len2KillerSafe (w : ℕ) (x : ℕ × ℕ) (s : Memory.State) : Prop :=
  Fits w (1 + 4 * x.2) ∧ Fits w 4 ∧
    iterationSafe len2KillerStep Len2KillerStepSafe w x (1 + 4 * x.2) 0 s

/-- `realize` certificate for `len2KillerProg`. -/
theorem len2KillerProg_realizes :
    Realizes .exact len2KillerProg (appendWords wordWords wordWords) wordWords Len2KillerSafe
      (fun _ _ => 0) := by
  have hraw : Realizes .exact len2KillerProg (appendWords wordWords wordWords) wordWords
      Len2KillerSafe
      (fun x s => iterationWork len2KillerStep (fun _ _ => 0) x (1 + 4 * x.2) 0 s) := by
    unfold len2KillerProg; realize [len2KillerStep_realizes]
    all_goals
      rcases h with ⟨h1, h4, h2⟩
      first | exact h1 | exact h4 | exact h2
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := iterationWork_zero_le len2KillerStep one_le_mc_len2KillerStep x (1 + 4 * x.2) 0 s
  unfold len2KillerProg; omega

/-- Exact specification of `len2KillerProg`. -/
theorem len2KillerProg_spec {w : ℕ} (dst M : ℕ) {s₀ : Memory.State}
    (hfr : dst + (2 + 8 * M) ≤ s₀.frontier)
    (hfit_d : Fits w (dst + (2 + 8 * M))) (hfit_v : Fits w (2 + 8 * M))
    (hfit4 : Fits w 4) :
    let s' := (Memory.spec 0).clientState s₀ (len2KillerProg (dst, M))
    Len2KillerSafe w (dst, M) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (len2KillerProg (dst, M))) ∧
      memoryCost (len2KillerProg (dst, M)) s₀ ≤ 2 + 8 * M ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬(dst ≤ addr ∧ addr < dst + (2 + 8 * M)) → s'.mem addr = s₀.mem addr) ∧
      MemSliceEq s'.mem dst (ovLen2Killer M) := by
  dsimp only
  let pair : ℕ → List ℕ := fun t => [t, ovSepG M t]
  have hlen_m : ∀ m, ((List.range m).flatMap pair).length = 2 * m := fun m => by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
      simp [pair]; omega
  let Inv : ℕ → ℕ → Memory.State → Prop := fun m idx s =>
    idx = m ∧ s.frontier = s₀.frontier ∧
    (∀ addr, ¬(dst ≤ addr ∧ addr < dst + 2 * m) → s.mem addr = s₀.mem addr) ∧
    MemSliceEq s.mem dst ((List.range m).flatMap pair)
  have hstep : ∀ m < 1 + 4 * M, ∀ idx s, Inv m idx s →
      Len2KillerStepSafe w ((dst, M), idx) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (len2KillerStep ((dst, M), idx))) ∧
      memoryCost (len2KillerStep ((dst, M), idx)) s ≤ 2 ∧
      Inv (m + 1) ((Memory.spec 0).clientResult s (len2KillerStep ((dst, M), idx)))
        ((Memory.spec 0).clientState s (len2KillerStep ((dst, M), idx))) := by
    intro m hm idx s ⟨hidx, hsfr, hframe, hslice⟩
    subst idx
    have hst : (Memory.spec 0).clientState s (len2KillerStep ((dst, M), m)) =
        ⟨Function.update (Function.update s.mem (dst + 2 * m) m)
          (dst + 2 * m + 1) (1 + 4 * M + m), s.frontier⟩ := by
      unfold len2KillerStep; dsimp only
      rw [clientState_bind_write, clientState_bind_write, clientState_pure]
    have hres : (Memory.spec 0).clientResult s (len2KillerStep ((dst, M), m)) = m + 1 := by
      unfold len2KillerStep; dsimp only
      rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
    refine ⟨by dsimp only [Len2KillerStepSafe]
               exact ⟨hfit_d.of_le (by omega), hfit_v.of_le (by omega), hfit_v.of_le (by omega),
                 hfit4⟩,
      by unfold len2KillerStep; dsimp only
         exact validHistory_write_bind (by omega) (hfit_v.of_le (by omega))
           (validHistory_write_bind (by dsimp only; omega) (hfit_v.of_le (by omega))
             (validHistory_pure w _ _)),
      by unfold len2KillerStep; dsimp only
         rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
           memoryCost_write, memoryCost_pure],
      by rw [hst, hres]
         refine ⟨rfl, hsfr, fun addr haddr => ?_, ?_⟩
         · dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
           exact hframe addr (by omega)
         · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
           refine memSliceEq_append (memSliceEq_congr hslice fun addr h1 h2 => by
             rw [hlen_m m] at h2; dsimp only
             rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]) ?_
           rw [hlen_m m]
           intro q hq
           have hq2 : q < 2 := by simpa [pair] using hq
           have hcases : q = 0 ∨ q = 1 := by omega
           rcases hcases with rfl | rfl <;>
             simp [pair, ovSepG_val, Function.update_of_ne, Function.update_self, Nat.add_assoc]⟩
  obtain ⟨hsf, hv, hmc, _, hfr', hframe', hslice'⟩ :=
    iterate_inv_loop len2KillerStep Len2KillerStepSafe w (dst, M) 2 (1 + 4 * M) Inv hstep
      ⟨rfl, rfl, fun _ _ => rfl, memSliceEq_nil _ _⟩
  exact ⟨⟨hfit_v.of_le (by omega), hfit4, hsf⟩, hv,
    by unfold len2KillerProg; dsimp only; omega, hfr',
    fun addr ha => hframe' addr (by omega), hslice'⟩

end

private structure CondTripleArgs where
  inBase : ℕ
  stride : ℕ
  a0 : ℕ
  da : ℕ
  b0 : ℕ
  db : ℕ
  c0 : ℕ
  dc : ℕ
  count : ℕ

private word_enc_structure encCondTripleArgs : CondTripleArgs where
  inBase : wordWords, stride : wordWords, a0 : wordWords, da : wordWords, b0 : wordWords,
  db : wordWords, c0 : wordWords, dc : wordWords, count : wordWords

private instance : WordEncoding CondTripleArgs := ⟨9, encCondTripleArgs⟩

private def condTripleStep (x : CondTripleArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := x.1
  let i := x.2.1
  let ptr := x.2.2
  let bit ← Memory.read (a.inBase + i * a.stride)
  if bit = 1 then
    Memory.write ptr (a.a0 + a.da * i)
    Memory.write (ptr + 1) (a.b0 + a.db * i)
    Memory.write (ptr + 2) (a.c0 + a.dc * i)
    pure (i + 1, ptr + 3)
  else
    pure (i + 1, ptr)

private abbrev CondTripleStepSafe (w : ℕ) (x : CondTripleArgs × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let a := x.1
  let i := x.2.1
  let ptr := x.2.2
  let bit := s.mem (a.inBase + i * a.stride)
  Fits w (a.inBase + i * a.stride) ∧ Fits w 1 ∧ Fits w (i + 1) ∧
    (bit = 1 → Fits w (ptr + 3) ∧ Fits w (a.a0 + a.da * i) ∧ Fits w (a.b0 + a.db * i) ∧
      Fits w (a.c0 + a.dc * i))

private theorem condTripleStep_realizes :
    Realizes .exact condTripleStep (appendWords encCondTripleArgs (appendWords wordWords wordWords))
      (appendWords wordWords wordWords) CondTripleStepSafe (fun _ _ => 0) := by
  unfold condTripleStep
  realize
  all_goals
    rcases h with ⟨hin, h1, hi, hb⟩
    first
      | exact hin | exact h1 | exact hi
      | (have h' := hb (by assumption)
         first
           | exact h'.1 | exact h'.2.1 | exact h'.2.2.1 | exact h'.2.2.2
           | exact h'.1.of_le (by omega))

private theorem one_le_mc_condTripleStep (x : CondTripleArgs × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (condTripleStep x) s := by
  unfold condTripleStep; rw [memoryCost_bind', memoryCost_read]; omega

private def condTripleProg (x : CondTripleArgs × ℕ) : Memory.Prog ℕ := do
  let st ← iterate condTripleStep x.1 x.1.count (0, x.2)
  pure st.2

private def CondTripleSafe (w : ℕ) (x : CondTripleArgs × ℕ) (s : Memory.State) : Prop :=
  iterationSafe condTripleStep CondTripleStepSafe w x.1 x.1.count (0, x.2) s

private theorem condTripleProg_realizes :
    Realizes .exact condTripleProg (appendWords encCondTripleArgs wordWords) wordWords
      CondTripleSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact condTripleProg (appendWords encCondTripleArgs wordWords) wordWords
      CondTripleSafe
      (fun x s => iterationWork condTripleStep (fun _ _ => 0) x.1 x.1.count (0, x.2) s) := by
    unfold condTripleProg
    realize [condTripleStep_realizes]
    exact iterationSafe_fst_gk _ _ h
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := iterationWork_zero_le condTripleStep one_le_mc_condTripleStep x.1 x.1.count (0, x.2) s
  unfold condTripleProg; rw [memoryCost_bind', memoryCost_pure]; omega

private theorem condTripleProg_spec {w : ℕ} (a : CondTripleArgs) (ptr0 : ℕ)
    (flag : ℕ → Bool) {s₀ : Memory.State}
    (hstride : 1 ≤ a.stride)
    (hmem_in : ∀ i < a.count, s₀.mem (a.inBase + i * a.stride) = if flag i then 1 else 0)
    (hdisj : a.inBase + a.count * a.stride ≤ ptr0 ∨ ptr0 + 3 * a.count ≤ a.inBase)
    (hfr_in : a.inBase + a.count * a.stride ≤ s₀.frontier)
    (hfr_out : ptr0 + 3 * a.count ≤ s₀.frontier)
    (hfit_in : Fits w (a.inBase + a.count * a.stride))
    (hfit_out : Fits w (ptr0 + 3 * a.count))
    (hfit_vals : ∀ i < a.count,
      Fits w (a.a0 + a.da * i) ∧ Fits w (a.b0 + a.db * i) ∧ Fits w (a.c0 + a.dc * i))
    (hfit1 : Fits w 1) :
    let lst := (List.range a.count).flatMap (fun i =>
      if flag i then [a.a0 + a.da * i, a.b0 + a.db * i, a.c0 + a.dc * i] else [])
    let ptr' := (Memory.spec 0).clientResult s₀ (condTripleProg (a, ptr0))
    let s' := (Memory.spec 0).clientState s₀ (condTripleProg (a, ptr0))
    CondTripleSafe w (a, ptr0) s₀ ∧
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (condTripleProg (a, ptr0))) ∧
      memoryCost (condTripleProg (a, ptr0)) s₀ ≤ 4 * a.count ∧
      ptr' = ptr0 + lst.length ∧ lst.length ≤ 3 * a.count ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬(ptr0 ≤ addr ∧ addr < ptr0 + lst.length) → s'.mem addr = s₀.mem addr) ∧
      MemSliceEq s'.mem ptr0 lst := by
  dsimp only
  let elem : ℕ → List ℕ := fun i =>
    if flag i then [a.a0 + a.da * i, a.b0 + a.db * i, a.c0 + a.dc * i] else []
  have hlen_le : ∀ m, ((List.range m).flatMap elem).length ≤ 3 * m := fun m => by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
      have h1 : (elem k).length ≤ 3 := by dsimp only [elem]; split_ifs <;> simp
      omega
  let Inv : ℕ → (ℕ × ℕ) → Memory.State → Prop := fun m st s =>
    st.1 = m ∧ st.2 = ptr0 + ((List.range m).flatMap elem).length ∧ s.frontier = s₀.frontier ∧
    (∀ addr, ¬(ptr0 ≤ addr ∧ addr < ptr0 + ((List.range m).flatMap elem).length) →
      s.mem addr = s₀.mem addr) ∧
    MemSliceEq s.mem ptr0 ((List.range m).flatMap elem)
  have hstep : ∀ m < a.count, ∀ st s, Inv m st s →
      CondTripleStepSafe w (a, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (condTripleStep (a, st))) ∧
      memoryCost (condTripleStep (a, st)) s ≤ 4 ∧
      Inv (m + 1) ((Memory.spec 0).clientResult s (condTripleStep (a, st)))
        ((Memory.spec 0).clientState s (condTripleStep (a, st))) := by
    intro m hm st s ⟨hi_eq, hp_eq, hsfr, hframe, hslice⟩
    rcases st with ⟨i_st, ptr⟩; dsimp only at hi_eq hp_eq; subst i_st
    have hlm := hlen_le m
    have him_lt : m * a.stride < a.count * a.stride :=
      Nat.mul_lt_mul_of_pos_right hm (by omega)
    have haddr_lt : a.inBase + m * a.stride ≤ a.inBase + a.count * a.stride := by omega
    have haddr_fr : a.inBase + m * a.stride < s₀.frontier := by omega
    have hnot_out : ¬(ptr0 ≤ a.inBase + m * a.stride ∧
        a.inBase + m * a.stride < ptr0 + ((List.range m).flatMap elem).length) := by omega
    have hbit : s.mem (a.inBase + m * a.stride) = if flag m then 1 else 0 := by
      rw [hframe _ hnot_out]; exact hmem_in m hm
    cases hfm : flag m
    · have hbit0 : s.mem (a.inBase + m * a.stride) = 0 := by rw [hbit, hfm]; rfl
      have hst : (Memory.spec 0).clientState s (condTripleStep (a, (m, ptr))) = s := by
        unfold condTripleStep; dsimp only; rw [clientState_bind_read, hbit0]
        simp only [zero_ne_one, ↓reduceIte]; exact clientState_pure ..
      have hres : (Memory.spec 0).clientResult s (condTripleStep (a, (m, ptr))) = (m + 1, ptr) := by
        unfold condTripleStep; dsimp only; rw [clientResult_bind_read, hbit0]
        simp only [zero_ne_one, ↓reduceIte]; exact clientResult_pure ..
      refine ⟨by dsimp only [CondTripleStepSafe]
                 exact ⟨hfit_in.of_le haddr_lt, hfit1, hfit_out.of_le (by omega),
                   fun h1 => by rw [hbit0] at h1; omega⟩,
        by unfold condTripleStep; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hbit0]
           simp only [zero_ne_one, ↓reduceIte]; exact validHistory_pure w _ _,
        by unfold condTripleStep; dsimp only
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hbit0]
           simp only [zero_ne_one, ↓reduceIte, memoryCost_pure]; omega,
        by rw [hst, hres]; dsimp only [Inv]
           have he0 : elem m = [] := by simp [elem, hfm]
           rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, he0, List.append_nil]
           exact ⟨rfl, hp_eq, hsfr, hframe, hslice⟩⟩
    · have hbit1 : s.mem (a.inBase + m * a.stride) = 1 := by rw [hbit, hfm]; rfl
      have hfv := hfit_vals m hm
      have hst : (Memory.spec 0).clientState s (condTripleStep (a, (m, ptr))) =
          ⟨Function.update (Function.update (Function.update s.mem ptr (a.a0 + a.da * m))
            (ptr + 1) (a.b0 + a.db * m)) (ptr + 2) (a.c0 + a.dc * m), s.frontier⟩ := by
        unfold condTripleStep; dsimp only
        rw [clientState_bind_read, hbit1, ite_eq_left rfl, clientState_bind_write,
          clientState_bind_write, clientState_bind_write, clientState_pure]
      have hres : (Memory.spec 0).clientResult s (condTripleStep (a, (m, ptr))) =
          (m + 1, ptr + 3) := by
        unfold condTripleStep; dsimp only
        rw [clientResult_bind_read, hbit1, ite_eq_left rfl, clientResult_bind_write,
          clientResult_bind_write, clientResult_bind_write, clientResult_pure]
      refine ⟨by dsimp only [CondTripleStepSafe]
                 exact ⟨hfit_in.of_le haddr_lt, hfit1, hfit_out.of_le (by omega),
                   fun _ => ⟨hfit_out.of_le (by omega), hfv.1, hfv.2.1, hfv.2.2⟩⟩,
        by unfold condTripleStep; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hbit1, ite_eq_left rfl]
           exact validHistory_write_bind (by omega) hfv.1
             (validHistory_write_bind (by dsimp only; omega) hfv.2.1
               (validHistory_write_bind (by dsimp only; omega) hfv.2.2 (validHistory_pure w _ _))),
        by unfold condTripleStep; dsimp only
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hbit1,
             ite_eq_left rfl, memoryCost_bind', memoryCost_write, clientState_write,
             memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
             memoryCost_write, memoryCost_pure],
        by rw [hst, hres]; dsimp only [Inv]
           have he3 : elem m = [a.a0 + a.da * m, a.b0 + a.db * m, a.c0 + a.dc * m] := by
             simp [elem, hfm]
           rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, he3]
           refine ⟨rfl, by simp [hp_eq, Nat.add_assoc], hsfr, fun addr haddr => ?_, ?_⟩
           · simp only [List.length_append, List.length_cons, List.length_nil] at haddr
             rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
               Function.update_of_ne (by omega)]
             exact hframe addr (by omega)
           · refine memSliceEq_append (memSliceEq_congr hslice fun addr h1 h2 => by
               rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                 Function.update_of_ne (by omega)]) ?_
             rw [← hp_eq]
             intro q hq
             have hq3 : q < 3 := by simpa using hq
             have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
             rcases hcases with rfl | rfl | rfl <;>
               simp [Function.update_of_ne, Function.update_self]⟩
  obtain ⟨hsf, hv, hmc, _, hp', hfr', hframe', hslice'⟩ :=
    iterate_inv_loop condTripleStep CondTripleStepSafe w a 4 a.count Inv hstep (st₀ := (0, ptr0))
      ⟨rfl, by simp, rfl, fun _ _ => rfl, memSliceEq_nil _ _⟩
  have hst_all : (Memory.spec 0).clientState s₀ (condTripleProg (a, ptr0)) =
      (Memory.spec 0).clientState s₀ (iterate condTripleStep a a.count (0, ptr0)) := by
    unfold condTripleProg; rw [clientState_bind, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (condTripleProg (a, ptr0)) =
      ((Memory.spec 0).clientResult s₀ (iterate condTripleStep a a.count (0, ptr0))).2 := by
    unfold condTripleProg; rw [clientResult_bind, clientResult_pure]
  exact ⟨hsf, by unfold condTripleProg; exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold condTripleProg; rw [memoryCost_bind', memoryCost_pure]; omega,
    by rw [hres_all]; exact hp', hlen_le a.count,
    by rw [hst_all]; exact hfr', fun addr ha => by rw [hst_all]; exact hframe' addr ha,
    by rw [hst_all]; exact hslice'⟩

public section

/-- Five-word descriptor for `allCoordsProg`. -/
structure AllCoordsArgs where
  /-- Number of vectors in `A`. -/
  nA : ℕ
  /-- Number of vectors in `B`. -/
  nB : ℕ
  /-- Vector dimension `d`. -/
  d : ℕ
  /-- Maximum vector count `max |A| |B|`. -/
  M : ℕ
  /-- Base address of the string-length array. -/
  lensBase : ℕ

/-- Five-word encoding for `AllCoordsArgs`. -/
word_enc_structure encAllCoordsArgs : AllCoordsArgs where
  nA : wordWords, nB : wordWords, d : wordWords, M : wordWords, lensBase : wordWords

/-- Registered `WordEncoding` for `AllCoordsArgs`. -/
instance instWordEncodingAllCoordsArgs : WordEncoding AllCoordsArgs := ⟨5, encAllCoordsArgs⟩

end

private def allCoordsStep (x : AllCoordsArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := x.1
  let j := x.2.1
  let ptr := x.2.2
  let p1 ← condTripleProg (⟨4 + j, a.d, 1, 1, 0, 0, 2 + 8 * a.M, 1, a.nA⟩, ptr)
  let p2 ← condTripleProg (⟨4 + a.nA * a.d + j, a.d, 0, 0, 1 + a.M, 1, 2 + 9 * a.M, 1, a.nB⟩, p1)
  Memory.write (a.lensBase + (j + 1)) (p2 - ptr)
  pure (j + 1, p2)

private abbrev AllCoordsStepSafe (w : ℕ) (x : AllCoordsArgs × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let a := x.1
  let j := x.2.1
  let ptr := x.2.2
  let cA : CondTripleArgs := ⟨4 + j, a.d, 1, 1, 0, 0, 2 + 8 * a.M, 1, a.nA⟩
  let p1 := (Memory.spec 0).clientResult s (condTripleProg (cA, ptr))
  let s1 := (Memory.spec 0).clientState s (condTripleProg (cA, ptr))
  let cB : CondTripleArgs := ⟨4 + a.nA * a.d + j, a.d, 0, 0, 1 + a.M, 1, 2 + 9 * a.M, 1, a.nB⟩
  let p2 := (Memory.spec 0).clientResult s1 (condTripleProg (cB, p1))
  Fits w (4 + a.nA * a.d + j) ∧ Fits w (2 + 9 * a.M) ∧ Fits w (a.lensBase + (j + 1)) ∧
    Fits w 9 ∧ ptr ≤ p2 ∧ CondTripleSafe w (cA, ptr) s ∧ CondTripleSafe w (cB, p1) s1

private theorem allCoordsStep_realizes :
    Realizes .exact allCoordsStep (appendWords encAllCoordsArgs (appendWords wordWords wordWords))
      (appendWords wordWords wordWords) AllCoordsStepSafe (fun _ _ => 0) := by
  unfold allCoordsStep
  realize [condTripleProg_realizes]
  all_goals
    rcases h with ⟨h1, h2, h3, h9, h4, h5, h6⟩
    first
      | exact h1 | exact h2 | exact h3 | exact h9 | exact h4 | exact h5 | exact h6
      | exact h1.of_le (by omega) | exact h2.of_le (by omega) | exact h9.of_le (by omega)

private theorem one_le_mc_allCoordsStep (x : AllCoordsArgs × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (allCoordsStep x) s := by
  unfold allCoordsStep
  rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_write]; omega

public section

/-- Emits all `d` coordinate strings `ovCoordString A B j` and records their lengths. -/
def allCoordsProg (x : AllCoordsArgs × ℕ) : Memory.Prog ℕ := do
  let st ← iterate allCoordsStep x.1 x.1.d (0, x.2)
  pure st.2

/-- Safety precondition for `allCoordsProg`. -/
def AllCoordsSafe (w : ℕ) (x : AllCoordsArgs × ℕ) (s : Memory.State) : Prop :=
  iterationSafe allCoordsStep AllCoordsStepSafe w x.1 x.1.d (0, x.2) s

/-- `realize` certificate for `allCoordsProg`. -/
theorem allCoordsProg_realizes :
    Realizes .exact allCoordsProg (appendWords encAllCoordsArgs wordWords) wordWords
      AllCoordsSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact allCoordsProg (appendWords encAllCoordsArgs wordWords) wordWords
      AllCoordsSafe
      (fun x s => iterationWork allCoordsStep (fun _ _ => 0) x.1 x.1.d (0, x.2) s) := by
    unfold allCoordsProg
    realize [allCoordsStep_realizes]
    exact iterationSafe_fst_gk _ _ h
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := iterationWork_zero_le allCoordsStep one_le_mc_allCoordsStep x.1 x.1.d (0, x.2) s
  unfold allCoordsProg; rw [memoryCost_bind', memoryCost_pure]; omega

/-- Exact specification of `allCoordsProg`. -/
theorem allCoordsProg_spec {w : ℕ} (A B : List (List Bool)) (lensBase ptr0 : ℕ)
    {s₀ : Memory.State}
    (hd_pos : 1 ≤ Cslib.Complexity.OV.dim (A, B))
    (hmemA : ∀ r < A.length, ∀ j < Cslib.Complexity.OV.dim (A, B),
      s₀.mem (4 + r * Cslib.Complexity.OV.dim (A, B) + j) =
        if (A.getD r []).getD j false then 1 else 0)
    (hmemB : ∀ s < B.length, ∀ j < Cslib.Complexity.OV.dim (A, B),
      s₀.mem (4 + A.length * Cslib.Complexity.OV.dim (A, B) +
        s * Cslib.Complexity.OV.dim (A, B) + j) =
        if (B.getD s []).getD j false then 1 else 0)
    (hdisj_in_L : 4 + (A.length + B.length) * Cslib.Complexity.OV.dim (A, B) ≤ lensBase)
    (hdisj_L_p : lensBase + Cslib.Complexity.OV.dim (A, B) + 1 ≤ ptr0)
    (hfr_p : ptr0 + 6 * max A.length B.length * Cslib.Complexity.OV.dim (A, B) ≤ s₀.frontier)
    (hfit_p : Fits w (ptr0 + 6 * max A.length B.length * Cslib.Complexity.OV.dim (A, B)))
    (hfit_sig : Fits w (11 * max A.length B.length + 2))
    (hfit9 : Fits w 9) :
    let d := Cslib.Complexity.OV.dim (A, B)
    let M := max A.length B.length
    let a : AllCoordsArgs := ⟨A.length, B.length, d, M, lensBase⟩
    let lst := (List.range d).flatMap (ovCoordString A B)
    let ptr' := (Memory.spec 0).clientResult s₀ (allCoordsProg (a, ptr0))
    let s' := (Memory.spec 0).clientState s₀ (allCoordsProg (a, ptr0))
    AllCoordsSafe w (a, ptr0) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (allCoordsProg (a, ptr0))) ∧
      memoryCost (allCoordsProg (a, ptr0)) s₀ ≤ (4 * A.length + 4 * B.length + 1) * d ∧
      ptr' = ptr0 + lst.length ∧ lst.length ≤ 6 * M * d ∧
      s'.frontier = s₀.frontier ∧
      (∀ addr, ¬(lensBase + 1 ≤ addr ∧ addr < lensBase + 1 + d) →
        ¬(ptr0 ≤ addr ∧ addr < ptr0 + lst.length) → s'.mem addr = s₀.mem addr) ∧
      MemSliceEq s'.mem (lensBase + 1)
        ((List.range d).map (fun j => (ovCoordString A B j).length)) ∧
      MemSliceEq s'.mem ptr0 lst := by
  dsimp only
  set d := Cslib.Complexity.OV.dim (A, B)
  set M := max A.length B.length
  have hAM : A.length ≤ M := le_max_left _ _
  have hBM : B.length ≤ M := le_max_right _ _
  let a : AllCoordsArgs := ⟨A.length, B.length, d, M, lensBase⟩
  have hlen_coord : ∀ j, (ovCoordString A B j).length ≤ 6 * M := fun j => by
    rw [ovCoordString_val]
    have h1 : ∀ (n : ℕ) (f : ℕ → List ℕ), (∀ i, (f i).length ≤ 3) →
        ((List.range n).flatMap f).length ≤ 3 * n := by
      intro n f hf; induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
        have := hf k; omega
    rw [List.length_append]
    have ha := h1 A.length
      (fun r => if (A.getD r []).getD j false then
        [ovLeft r, ovPivot, ovSepD (max A.length B.length) r] else [])
      (fun r => by split_ifs <;> simp)
    have hb := h1 B.length
      (fun s => if (B.getD s []).getD j false then
        [ovPivot, ovRight (max A.length B.length) s,
         ovSepD (max A.length B.length) (max A.length B.length + s)] else [])
      (fun s => by split_ifs <;> simp)
    omega
  have hlen_pref : ∀ m, ((List.range m).flatMap (ovCoordString A B)).length ≤ 6 * M * m :=
    fun m => by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        Nat.mul_succ]
      have := hlen_coord k; omega
  let Inv : ℕ → (ℕ × ℕ) → Memory.State → Prop := fun m st s =>
    st.1 = m ∧ st.2 = ptr0 + ((List.range m).flatMap (ovCoordString A B)).length ∧
    s.frontier = s₀.frontier ∧
    (∀ addr, ¬(lensBase + 1 ≤ addr ∧ addr < lensBase + 1 + m) →
      ¬(ptr0 ≤ addr ∧ addr < ptr0 + ((List.range m).flatMap (ovCoordString A B)).length) →
      s.mem addr = s₀.mem addr) ∧
    MemSliceEq s.mem (lensBase + 1) ((List.range m).map (fun j => (ovCoordString A B j).length)) ∧
    MemSliceEq s.mem ptr0 ((List.range m).flatMap (ovCoordString A B))
  have hstep : ∀ m < d, ∀ st s, Inv m st s →
      AllCoordsStepSafe w (a, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (allCoordsStep (a, st))) ∧
      memoryCost (allCoordsStep (a, st)) s ≤ 4 * A.length + 4 * B.length + 1 ∧
      Inv (m + 1) ((Memory.spec 0).clientResult s (allCoordsStep (a, st)))
        ((Memory.spec 0).clientState s (allCoordsStep (a, st))) := by
    intro m hm st s ⟨hj_eq, hp_eq, hsfr, hframe, hlen_sl, htxt_sl⟩
    rcases st with ⟨j_st, ptr⟩; dsimp only at hj_eq hp_eq; subst j_st
    have hlm := hlen_pref m
    have h6m : 6 * M * m + 6 * M ≤ 6 * M * d := by
      have : (m + 1) ≤ d := hm
      calc 6 * M * m + 6 * M = 6 * M * (m + 1) := by ring
        _ ≤ 6 * M * d := Nat.mul_le_mul_left _ this
    have hin_bound : 4 + m + A.length * d + B.length * d ≤ lensBase + d := by
      have : (A.length + B.length) * d = A.length * d + B.length * d := Nat.add_mul ..
      omega
    let cA : CondTripleArgs := ⟨4 + m, d, 1, 1, 0, 0, 2 + 8 * M, 1, A.length⟩
    have hcA_in : ∀ r < A.length, s.mem (cA.inBase + r * cA.stride) =
        if (A.getD r []).getD m false then 1 else 0 := fun r hr => by
      dsimp only [cA]
      have hidx : 4 + m + r * d = 4 + r * d + m := by omega
      have hlt : 4 + r * d + m < 4 + (A.length + B.length) * d := by
        have h1 : (r + 1) * d ≤ (A.length + B.length) * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      rw [hidx, hframe _ (by omega) (by omega)]
      exact hmemA r hr m hm
    have hcA_disj : cA.inBase + cA.count * cA.stride ≤ ptr := by
      dsimp only [cA]
      have h1 : (A.length + B.length) * d = A.length * d + B.length * d := Nat.add_mul ..
      omega
    obtain ⟨hsfA, hvA, hmcA, hp1_eq, hlA_le, hfr1, hmod1, hslA⟩ :=
      condTripleProg_spec (w := w) cA ptr (fun r => (A.getD r []).getD m false) (s₀ := s)
        hd_pos hcA_in (Or.inl hcA_disj) (by dsimp only [cA]; omega) (by dsimp only [cA]; omega)
        (hfit_p.of_le (by dsimp only [cA]; omega)) (hfit_p.of_le (by dsimp only [cA]; omega))
        (fun r hr => by
          dsimp only [cA] at hr ⊢
          exact ⟨hfit_sig.of_le (by omega), hfit_sig.of_le (by omega), hfit_sig.of_le (by omega)⟩)
        (hfit_sig.of_le (by omega))
    set p1 := (Memory.spec 0).clientResult s (condTripleProg (cA, ptr))
    set s1 := (Memory.spec 0).clientState s (condTripleProg (cA, ptr))
    let lstA := (List.range A.length).flatMap (fun r =>
      if (A.getD r []).getD m false then [ovLeft r, ovPivot, ovSepD M r] else [])
    have hlstA_eq : lstA = (List.range cA.count).flatMap (fun i =>
        if (A.getD i []).getD m false then [cA.a0 + cA.da * i, cA.b0 + cA.db * i,
          cA.c0 + cA.dc * i] else []) := by
      apply List.flatMap_congr; intro r _; simp [cA, ovLeft_val, ovPivot_val, ovSepD_val]
    rw [← hlstA_eq] at hp1_eq hlA_le hmod1 hslA
    let cB : CondTripleArgs := ⟨4 + A.length * d + m, d, 0, 0, 1 + M, 1, 2 + 9 * M, 1, B.length⟩
    have hcB_in : ∀ q < B.length, s1.mem (cB.inBase + q * cB.stride) =
        if (B.getD q []).getD m false then 1 else 0 := fun q hq => by
      dsimp only [cB]
      have hidx : 4 + A.length * d + m + q * d = 4 + A.length * d + q * d + m := by omega
      have hlt : 4 + A.length * d + q * d + m < 4 + (A.length + B.length) * d := by
        have h1 : (A.length + q + 1) * d ≤ (A.length + B.length) * d :=
          Nat.mul_le_mul_right d (by omega)
        have h2 : (A.length + q + 1) * d = A.length * d + q * d + d := by ring
        omega
      rw [hidx, hmod1 _ (by omega), hframe _ (by omega) (by omega)]
      exact hmemB q hq m hm
    have hcB_disj : cB.inBase + cB.count * cB.stride ≤ p1 := by
      dsimp only [cB]
      have h1 : (A.length + B.length) * d = A.length * d + B.length * d := Nat.add_mul ..
      omega
    have hABd : (A.length + B.length) * d = A.length * d + B.length * d := Nat.add_mul ..
    obtain ⟨hsfB, hvB, hmcB, hp2_eq, hlB_le, hfr2, hmod2, hslB⟩ :=
      condTripleProg_spec (w := w) cB p1 (fun q => (B.getD q []).getD m false) (s₀ := s1)
        hd_pos hcB_in (Or.inl hcB_disj)
        (by dsimp only [cB]; omega)
        (by dsimp only [cA, cB] at hlA_le ⊢; omega)
        (hfit_p.of_le (by dsimp only [cB]; omega))
        (hfit_p.of_le (by dsimp only [cA, cB] at hlA_le ⊢; omega))
        (fun q hq => by
          dsimp only [cB] at hq ⊢
          exact ⟨hfit_sig.of_le (by omega), hfit_sig.of_le (by omega), hfit_sig.of_le (by omega)⟩)
        (hfit_sig.of_le (by omega))
    set p2 := (Memory.spec 0).clientResult s1 (condTripleProg (cB, p1))
    set s2 := (Memory.spec 0).clientState s1 (condTripleProg (cB, p1))
    let lstB := (List.range B.length).flatMap (fun q =>
      if (B.getD q []).getD m false then [ovPivot, ovRight M q, ovSepD M (M + q)] else [])
    have hlstB_eq : lstB = (List.range cB.count).flatMap (fun i =>
        if (B.getD i []).getD m false then [cB.a0 + cB.da * i, cB.b0 + cB.db * i,
          cB.c0 + cB.dc * i] else []) := by
      apply List.flatMap_congr; intro q _
      have h9 : 2 + 8 * M + (M + q) = 2 + 9 * M + q := by omega
      simp [cB, ovPivot_val, ovRight_val, ovSepD_val, h9]
    rw [← hlstB_eq] at hp2_eq hlB_le hmod2 hslB
    have hcoord_eq : ovCoordString A B m = lstA ++ lstB := rfl
    have hlen_diff : p2 - ptr = (ovCoordString A B m).length := by
      rw [hcoord_eq, List.length_append, hp2_eq, hp1_eq]; omega
    have hst : (Memory.spec 0).clientState s (allCoordsStep (a, (m, ptr))) =
        ⟨Function.update s2.mem (lensBase + (m + 1)) (p2 - ptr), s2.frontier⟩ := by
      unfold allCoordsStep; dsimp only [a]
      rw [clientState_bind, clientState_bind, clientState_bind_write, clientState_pure]
    have hres : (Memory.spec 0).clientResult s (allCoordsStep (a, (m, ptr))) = (m + 1, p2) := by
      unfold allCoordsStep; dsimp only [a]
      rw [clientResult_bind, clientResult_bind, clientResult_bind_write, clientResult_pure]
    refine ⟨by dsimp only [AllCoordsStepSafe, a]
               exact ⟨hfit_p.of_le (by omega), hfit_sig.of_le (by omega),
                 hfit_p.of_le (by omega), hfit9, by change ptr ≤ p2; omega, hsfA, hsfB⟩,
      by unfold allCoordsStep; dsimp only [a]
         refine validHistory_bind_step hvA ?_
         refine validHistory_bind_step hvB ?_
         exact validHistory_write_bind (by change lensBase + (m + 1) < s2.frontier
                                           rw [hfr2, hfr1, hsfr]; omega)
           (hfit_p.of_le (by change p2 - ptr ≤ _; dsimp only [cA, cB] at hlA_le hlB_le; omega))
           (validHistory_pure w _ _),
      by unfold allCoordsStep; dsimp only [a]
         rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_write,
           memoryCost_pure]
         change memoryCost (condTripleProg (cA, ptr)) s +
           (memoryCost (condTripleProg (cB, p1)) s1 + (1 + 0)) ≤ _
         have hA_c : memoryCost (condTripleProg (cA, ptr)) s ≤ 4 * A.length := hmcA
         have hB_c : memoryCost (condTripleProg (cB, p1)) s1 ≤ 4 * B.length := hmcB
         omega,
      by rw [hst, hres]
         refine ⟨rfl, by rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
             List.length_append, hcoord_eq, List.length_append]; omega,
           by rw [hfr2, hfr1, hsfr], fun addr h1 h2 => ?_, ?_, ?_⟩
         · dsimp only
           rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
             hcoord_eq, List.length_append] at h2
           rw [Function.update_of_ne (by omega), hmod2 _ (by omega), hmod1 _ (by omega)]
           exact hframe addr (by omega) (by omega)
         · rw [List.range_succ, List.map_append, List.map_singleton]
           refine memSliceEq_append (memSliceEq_congr hlen_sl fun addr ha1 ha2 => by
             simp only [List.length_map, List.length_range] at ha2
             dsimp only
             rw [Function.update_of_ne (by omega), hmod2 _ (by omega), hmod1 _ (by omega)]) ?_
           simp only [List.length_map, List.length_range]
           exact memSliceEq_singleton (by
             rw [show lensBase + 1 + m = lensBase + (m + 1) by omega,
               Function.update_self, hlen_diff])
         · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hcoord_eq,
             ← List.append_assoc]
           refine memSliceEq_append (memSliceEq_append (memSliceEq_congr htxt_sl
             fun addr ha1 ha2 => by
               dsimp only
               rw [Function.update_of_ne (by omega), hmod2 _ (by omega), hmod1 _ (by omega)]) ?_) ?_
           · rw [← hp_eq]
             exact memSliceEq_congr hslA fun addr ha1 ha2 => by
               dsimp only; rw [Function.update_of_ne (by omega), hmod2 _ (by omega)]
           · rw [List.length_append, show ptr0 +
               (((List.range m).flatMap (ovCoordString A B)).length + lstA.length) = p1 by omega]
             exact memSliceEq_congr hslB fun addr ha1 ha2 => by
               dsimp only; rw [Function.update_of_ne (by omega)]⟩
  obtain ⟨hsf, hv, hmc, _, hp', hfr', hframe', hlen', htxt'⟩ :=
    iterate_inv_loop allCoordsStep AllCoordsStepSafe w a (4 * A.length + 4 * B.length + 1) d Inv
      hstep (st₀ := (0, ptr0))
      ⟨rfl, by simp, rfl, fun _ _ _ => rfl, memSliceEq_nil _ _, memSliceEq_nil _ _⟩
  have hst_all : (Memory.spec 0).clientState s₀ (allCoordsProg (a, ptr0)) =
      (Memory.spec 0).clientState s₀ (iterate allCoordsStep a d (0, ptr0)) := by
    unfold allCoordsProg; rw [clientState_bind, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (allCoordsProg (a, ptr0)) =
      ((Memory.spec 0).clientResult s₀ (iterate allCoordsStep a d (0, ptr0))).2 := by
    unfold allCoordsProg; rw [clientResult_bind, clientResult_pure]
  exact ⟨hsf, by unfold allCoordsProg; exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold allCoordsProg; rw [memoryCost_bind', memoryCost_pure]; omega,
    by rw [hres_all]; exact hp', hlen_pref d,
    by rw [hst_all]; exact hfr', fun addr h1 h2 => by rw [hst_all]; exact hframe' addr h1 h2,
    by rw [hst_all]; exact hlen', by rw [hst_all]; exact htxt'⟩


end

end Papers.arxiv_2307_01967
