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

public import CslibFrontier.DataStructure.Memory.Spec
public import Papers.arxiv_2307_01967.TwoStringTheory
public import Papers.arxiv_2307_01967.WordRAM.DAWGCoreProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Papers.arxiv_2307_01967.LCPTree
import Papers.arxiv_2307_01967.SuffixTreeDAWG

/-!
# Word-RAM Two-String DAWG Mask Propagation (`main.tex:485-794`)

Provides the certified linear-time Word-RAM kernel `twoStringMaskProg` computing bottom-up 2-bit
presence masks `mask[v] ∈ {1, 2, 3}` over reverse topological order `topo[0..V)` matching
`wordTwoLabel S₀ S₁` on every reachable non-separator DAWG vertex in `O(V + E)` memory operations.

## Main definitions

* `Papers.arxiv_2307_01967.twoLabelCode`: 2-bit encoding of `TwoStringLabel` (`1`, `2`, `3`).
* `Papers.arxiv_2307_01967.twoStringMaskProg`: 2-bit DAWG node presence mask kernel.

## Main results

* `Papers.arxiv_2307_01967.twoStringMaskProg_realizes`,
  `Papers.arxiv_2307_01967.twoStringMaskProg_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private theorem list_getD_eq_getElem_ts {α : Type*} {l : List α} {i : ℕ} {d : α}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Part 1: 2-bit presence mask propagation (`twoStringMaskProg`) -/

public section

/-- Pure 2-bit union of masks in `{0, 1, 2, 3}` using arithmetic comparisons only. -/
@[expose] def combineMask2 (a b : ℕ) : ℕ :=
  if a = 0 then b
  else if b = 0 then a
  else if a = b then a
  else 3

/-- Encoding of `TwoLabel` as a 2-bit integer in `{0, 1, 2, 3}`. -/
@[expose] def twoLabelCode : TwoLabel → ℕ
  | .absent => 0
  | .only1 => 1
  | .only2 => 2
  | .both => 3

/-- Code for `TwoLabel.absent` is `0`. -/
theorem twoLabelCode_absent : twoLabelCode .absent = 0 := rfl

/-- Code for `TwoLabel.only1` is `1`. -/
theorem twoLabelCode_only1 : twoLabelCode .only1 = 1 := rfl

/-- Code for `TwoLabel.only2` is `2`. -/
theorem twoLabelCode_only2 : twoLabelCode .only2 = 2 := rfl

/-- Code for `TwoLabel.both` is `3`. -/
theorem twoLabelCode_both : twoLabelCode .both = 3 := rfl

/-- Eight-word descriptor for `twoStringMaskProg`. -/
structure TwoMaskArgs where
  /-- Separator vertex flags `sepFlag[0..V)` base address. -/
  sepFlagBase : ℕ
  /-- LCP-tree `rep[0..V)` base address. -/
  repBase : ℕ
  /-- Pruned CSR offsets `adjHead[0..V+1)` base address. -/
  adjHead : ℕ
  /-- Pruned CSR targets `adjDst[0..E)` base address. -/
  adjDst : ℕ
  /-- Depth-topological vertex order `topo[0..V)` base address. -/
  topoBase : ℕ
  /-- Output 2-bit mask array `mask[0..V)` base address. -/
  maskBase : ℕ
  /-- Reversed position `sepRevPos0 = n - (S' 0).length` of end-marker `$₀`. -/
  sepRevPos0 : ℕ
  /-- Number of vertices `V`. -/
  V : ℕ

/-- Faithful eight-word encoding of `TwoMaskArgs`. -/
word_enc_structure encTwoMaskArgs : TwoMaskArgs where
  sepFlagBase : wordWords, repBase : wordWords, adjHead : wordWords, adjDst : wordWords,
  topoBase : wordWords, maskBase : wordWords, sepRevPos0 : wordWords, V : wordWords

/-- Registered `WordEncoding` for `TwoMaskArgs`. -/
instance : WordEncoding TwoMaskArgs := ⟨8, encTwoMaskArgs⟩

/-- Disjointness of writable `maskBase[0..V)` from all five read-only input buffers. -/
structure TwoMaskDisjoint (d : TwoMaskArgs) (E : ℕ) : Prop where
  /-- `sepFlag` disjoint from `mask`. -/
  sm : d.sepFlagBase + d.V ≤ d.maskBase ∨ d.maskBase + d.V ≤ d.sepFlagBase
  /-- `rep` disjoint from `mask`. -/
  rm : d.repBase + d.V ≤ d.maskBase ∨ d.maskBase + d.V ≤ d.repBase
  /-- `adjHead` disjoint from `mask`. -/
  hm : d.adjHead + (d.V + 1) ≤ d.maskBase ∨ d.maskBase + d.V ≤ d.adjHead
  /-- `adjDst` disjoint from `mask`. -/
  dm : d.adjDst + E ≤ d.maskBase ∨ d.maskBase + d.V ≤ d.adjDst
  /-- `topo` disjoint from `mask`. -/
  tm : d.topoBase + d.V ≤ d.maskBase ∨ d.maskBase + d.V ≤ d.topoBase

end

private structure MaskInnerArgs where
  adjDst : ℕ
  maskBase : ℕ
  pEnd : ℕ

private word_enc_structure encMaskInnerArgs : MaskInnerArgs where
  adjDst : wordWords, maskBase : wordWords, pEnd : wordWords

private instance : WordEncoding MaskInnerArgs := ⟨3, encMaskInnerArgs⟩

private structure MaskInnerState where
  p : ℕ
  acc : ℕ

private word_enc_structure encMaskInnerState : MaskInnerState where
  p : wordWords, acc : wordWords

private instance : WordEncoding MaskInnerState := ⟨2, encMaskInnerState⟩

private def maskInnerStep (x : MaskInnerArgs × MaskInnerState) : Memory.Prog MaskInnerState := do
  let z ← Memory.read (x.1.adjDst + x.2.p)
  let mz ← Memory.read (x.1.maskBase + z)
  let acc' :=
    if x.2.acc = 0 then mz
    else if mz = 0 then x.2.acc
    else if x.2.acc = mz then x.2.acc
    else 3
  pure ⟨x.2.p + 1, acc'⟩

private abbrev MaskInnerStepSafe (w : ℕ) (x : MaskInnerArgs × MaskInnerState)
    (s : Memory.State) : Prop :=
  let z := s.mem (x.1.adjDst + x.2.p)
  Fits w 3 ∧ Fits w (x.1.adjDst + x.2.p) ∧ Fits w (x.1.maskBase + z) ∧ Fits w (x.2.p + 1)

private theorem maskInnerStep_realizes :
    Realizes .exact maskInnerStep (appendWords encMaskInnerArgs encMaskInnerState) encMaskInnerState
      MaskInnerStepSafe (fun _ _ => 0) := by
  unfold maskInnerStep
  realize
  all_goals
    rcases h with ⟨h3, h1, h2, h4⟩
    first | exact h3 | exact h1 | exact h2 | exact h4

private theorem one_le_memoryCost_maskInnerStep (x : MaskInnerArgs × MaskInnerState)
    (s : Memory.State) : 1 ≤ memoryCost (maskInnerStep x) s := by
  unfold maskInnerStep
  rw [memoryCost_bind', memoryCost_read]
  omega

private def maskInnerLoop (x : MaskInnerArgs × ℕ) : Memory.Prog ℕ := do
  let pLo := x.2
  let st ← iterate maskInnerStep x.1 (x.1.pEnd - pLo) ⟨pLo, 0⟩
  pure st.acc

private def MaskInnerLoopSafe (w : ℕ) (x : MaskInnerArgs × ℕ) (s : Memory.State) : Prop :=
  x.2 ≤ x.1.pEnd ∧ iterationSafe maskInnerStep MaskInnerStepSafe w x.1 (x.1.pEnd - x.2) ⟨x.2, 0⟩ s

private theorem iterationSafe_fst_ts {α β γ : Type} (step : α × γ → Memory.Prog γ)
    (P : ℕ → α × γ → Memory.State → Prop) {w : ℕ} {a : α} {b : β} {n : ℕ} {st : γ}
    {s : Memory.State} (h : iterationSafe step P w a n st s) :
    iterationSafe (fun x : (α × β) × γ => step (x.1.1, x.2))
      (fun w x s => P w (x.1.1, x.2) s) w (a, b) n st s := by
  induction n generalizing st s with
  | zero => trivial
  | succ n ih => exact ⟨h.1, ih h.2⟩

private theorem memoryCost_iterate_fst_ts {α β γ : Type} (step : α × γ → Memory.Prog γ)
    (a : α) (b : β) (n : ℕ) (st : γ) (s : Memory.State) :
    memoryCost (iterate (fun x : (α × β) × γ => step (x.1.1, x.2)) (a, b) n st) s =
      memoryCost (iterate step a n st) s := by
  induction n generalizing st s with
  | zero => rfl
  | succ n ih =>
    dsimp only [iterate]
    rw [memoryCost_bind', memoryCost_bind', ih]

private theorem maskInnerLoop_realizes :
    Realizes .exact maskInnerLoop (appendWords encMaskInnerArgs wordWords) wordWords
      MaskInnerLoopSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact maskInnerLoop (appendWords encMaskInnerArgs wordWords) wordWords
      MaskInnerLoopSafe
      (fun x s => iterationWork (fun p : (MaskInnerArgs × ℕ) × MaskInnerState =>
        maskInnerStep (p.1.1, p.2)) (fun _ _ => 0) x (x.1.pEnd - x.2) ⟨x.2, 0⟩ s) := by
    unfold maskInnerLoop
    realize [maskInnerStep_realizes]
    all_goals
      rcases h with ⟨h1, h2⟩
      first | exact h1 | exact iterationSafe_fst_ts _ _ h2
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := iterationWork_zero_le
    (fun p : (MaskInnerArgs × ℕ) × MaskInnerState => maskInnerStep (p.1.1, p.2))
    (fun p s => one_le_memoryCost_maskInnerStep (p.1.1, p.2) s)
    x (x.1.pEnd - x.2) ⟨x.2, 0⟩ s
  rw [memoryCost_iterate_fst_ts] at hw
  unfold maskInnerLoop
  rw [memoryCost_bind', memoryCost_pure]
  omega

private def maskOuterStep (x : TwoMaskArgs × ℕ) : Memory.Prog ℕ := do
  let d := x.1
  let idx := x.2
  let v ← Memory.read (d.topoBase + (d.V - 1 - idx))
  let sf ← Memory.read (d.sepFlagBase + v)
  if sf = 1 then
    let rv ← Memory.read (d.repBase + v)
    if rv = d.sepRevPos0 then
      Memory.write (d.maskBase + v) 1
      pure (idx + 1)
    else
      Memory.write (d.maskBase + v) 2
      pure (idx + 1)
  else
    let lo ← Memory.read (d.adjHead + v)
    let hi ← Memory.read (d.adjHead + (v + 1))
    let acc ← maskInnerLoop (⟨d.adjDst, d.maskBase, hi⟩, lo)
    Memory.write (d.maskBase + v) acc
    pure (idx + 1)

private def MaskOuterStepSafe (w : ℕ) (x : TwoMaskArgs × ℕ) (s : Memory.State) : Prop :=
  let d := x.1
  let idx := x.2
  let v := s.mem (d.topoBase + (d.V - 1 - idx))
  let sf := s.mem (d.sepFlagBase + v)
  let lo := s.mem (d.adjHead + v)
  let hi := s.mem (d.adjHead + (v + 1))
  1 ≤ d.V ∧ idx ≤ d.V - 1 ∧ Fits w 3 ∧ Fits w (d.topoBase + (d.V - 1 - idx)) ∧
    Fits w (d.sepFlagBase + v) ∧ Fits w (d.maskBase + v) ∧ Fits w (idx + 1) ∧
    Fits w (d.repBase + v) ∧ Fits w (d.adjHead + (v + 1)) ∧
    (sf ≠ 1 → MaskInnerLoopSafe w (⟨d.adjDst, d.maskBase, hi⟩, lo) s)

private theorem maskOuterStep_realizes :
    Realizes .exact maskOuterStep (appendWords encTwoMaskArgs wordWords) wordWords
      MaskOuterStepSafe (fun _ _ => 0) := by
  unfold maskOuterStep
  realize [maskInnerLoop_realizes]
  all_goals
    rcases h with ⟨hV, hidx, h3, ht, hsf, hm, hi1, hrp, hah, hs0⟩
    first
      | exact hV | exact hidx | exact ht | exact hsf | exact hm | exact hi1
      | exact hrp | exact hah | exact h3.of_le (by omega) | exact hah.of_le (by omega)
      | (apply hs0; assumption)

private theorem one_le_memoryCost_maskOuterStep (x : TwoMaskArgs × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (maskOuterStep x) s := by
  unfold maskOuterStep
  rw [memoryCost_bind', memoryCost_read]
  omega

private def twoMaskLoop (d : TwoMaskArgs) : Memory.Prog ℕ :=
  iterate maskOuterStep d d.V 0

private theorem twoMaskLoop_realizes :
    Realizes .exact twoMaskLoop encTwoMaskArgs wordWords
      (fun w d s => iterationSafe maskOuterStep MaskOuterStepSafe w d d.V 0 s)
      (fun _ _ => 0) := by
  have hraw : Realizes .exact twoMaskLoop encTwoMaskArgs wordWords
      (fun w d s => iterationSafe maskOuterStep MaskOuterStepSafe w d d.V 0 s)
      (fun d s => iterationWork maskOuterStep (fun _ _ => 0) d d.V 0 s) := by
    unfold twoMaskLoop
    realize [maskOuterStep_realizes]
    exact h
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le maskOuterStep one_le_memoryCost_maskOuterStep d d.V 0 s
  unfold twoMaskLoop
  omega

public section

/-- `O(V + E)` bottom-up 2-bit DAWG presence mask computation over reverse `topo[0..V)`. -/
def twoStringMaskProg (d : TwoMaskArgs) : Memory.Prog ℕ := do
  let _ ← zeroFillProg ⟨d.maskBase, d.V⟩
  iterate maskOuterStep d d.V 0

/-- Safety precondition for `twoStringMaskProg`. -/
def TwoMaskSafe (w : ℕ) (d : TwoMaskArgs) (s : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s (zeroFillProg ⟨d.maskBase, d.V⟩)
  ZeroFillSafe w ⟨d.maskBase, d.V⟩ s ∧
    iterationSafe maskOuterStep MaskOuterStepSafe w d d.V 0 s₁

/-- `realize` certificate for `twoStringMaskProg` (`Realizes .exact`, zero local work). -/
theorem twoStringMaskProg_realizes :
    Realizes .exact twoStringMaskProg encTwoMaskArgs wordWords TwoMaskSafe (fun _ _ => 0) := by
  change Realizes .exact (fun d : TwoMaskArgs => do
      let _ ← zeroFillProg ⟨d.maskBase, d.V⟩
      twoMaskLoop d)
    encTwoMaskArgs wordWords TwoMaskSafe (fun _ _ => 0)
  realize [zeroFillProg_realizes, twoMaskLoop_realizes]
  all_goals
    rcases h with ⟨h1, h2⟩
    first | exact h1 | exact h2

end

private theorem combineMask2_spec {a b : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) :
    combineMask2 a b ≤ 3 ∧
    ((combineMask2 a b = 1 ∨ combineMask2 a b = 3) ↔ (a = 1 ∨ a = 3) ∨ (b = 1 ∨ b = 3)) ∧
    ((combineMask2 a b = 2 ∨ combineMask2 a b = 3) ↔ (a = 2 ∨ a = 3) ∨ (b = 2 ∨ b = 3)) := by
  unfold combineMask2
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide
  | _ + 4, _ => omega
  | _, _ + 4 => omega

private theorem maskInnerLoop_spec {w E : ℕ} (d : MaskInnerArgs) {pLo : ℕ} {s₀ : Memory.State}
    (hle : pLo ≤ d.pEnd) (hEnd : d.pEnd ≤ E)
    (hmask_le : ∀ p, pLo ≤ p → p < d.pEnd → s₀.mem (d.maskBase + s₀.mem (d.adjDst + p)) ≤ 3)
    (hfr_d : d.adjDst + E ≤ s₀.frontier)
    (hfr_m : ∀ p, pLo ≤ p → p < d.pEnd → d.maskBase + s₀.mem (d.adjDst + p) < s₀.frontier)
    (hfit3 : Fits w 3) (hfit_d : Fits w (d.adjDst + E))
    (hfit_m : ∀ p, pLo ≤ p → p < d.pEnd → Fits w (d.maskBase + s₀.mem (d.adjDst + p))) :
    let res := (Memory.spec 0).clientResult s₀ (maskInnerLoop (d, pLo))
    MaskInnerLoopSafe w (d, pLo) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (maskInnerLoop (d, pLo))) ∧
      memoryCost (maskInnerLoop (d, pLo)) s₀ ≤ 2 * (d.pEnd - pLo) ∧
      (Memory.spec 0).clientState s₀ (maskInnerLoop (d, pLo)) = s₀ ∧
      res ≤ 3 ∧
      ((res = 1 ∨ res = 3) ↔
        ∃ p, pLo ≤ p ∧ p < d.pEnd ∧
          (s₀.mem (d.maskBase + s₀.mem (d.adjDst + p)) = 1 ∨
            s₀.mem (d.maskBase + s₀.mem (d.adjDst + p)) = 3)) ∧
      ((res = 2 ∨ res = 3) ↔
        ∃ p, pLo ≤ p ∧ p < d.pEnd ∧
          (s₀.mem (d.maskBase + s₀.mem (d.adjDst + p)) = 2 ∨
            s₀.mem (d.maskBase + s₀.mem (d.adjDst + p)) = 3)) := by
  obtain ⟨hsf, hv, hmc, _, _, hres_p, hst_eq, hacc_le, hbit1, hbit2⟩ :=
    iterate_spec maskInnerStep MaskInnerStepSafe w d 2 (d.pEnd - pLo)
      (fun k st s => st.p = pLo + k ∧ s = s₀ ∧ st.acc ≤ 3 ∧
        ((st.acc = 1 ∨ st.acc = 3) ↔
          ∃ p, pLo ≤ p ∧ p < pLo + k ∧
            (s₀.mem (d.maskBase + s₀.mem (d.adjDst + p)) = 1 ∨
              s₀.mem (d.maskBase + s₀.mem (d.adjDst + p)) = 3)) ∧
        ((st.acc = 2 ∨ st.acc = 3) ↔
          ∃ p, pLo ≤ p ∧ p < pLo + k ∧
            (s₀.mem (d.maskBase + s₀.mem (d.adjDst + p)) = 2 ∨
              s₀.mem (d.maskBase + s₀.mem (d.adjDst + p)) = 3)))
      (fun _ => False)
      (fun k hk st s ⟨hp, hs, hacc, hb1, hb2⟩ => by
        rcases hs.symm with rfl
        have hpk : pLo + k < d.pEnd := Nat.add_lt_of_lt_sub' hk
        set z := s₀.mem (d.adjDst + (pLo + k))
        set mz := s₀.mem (d.maskBase + z)
        have hmz_le : mz ≤ 3 := hmask_le (pLo + k) (by omega) hpk
        have hcomb := combineMask2_spec hacc hmz_le
        have hst : (Memory.spec 0).clientState s₀ (maskInnerStep (d, st)) = s₀ := by
          unfold maskInnerStep; dsimp only; rw [clientState_bind_read, clientState_bind_read,
            clientState_pure]
        have hres : (Memory.spec 0).clientResult s₀ (maskInnerStep (d, st)) =
            ⟨pLo + k + 1, combineMask2 st.acc mz⟩ := by
          unfold maskInnerStep combineMask2; dsimp only
          rw [clientResult_bind_read, clientResult_bind_read, hp, clientResult_pure]
        refine ⟨by dsimp only [MaskInnerStepSafe]; rw [hp]
                   exact ⟨hfit3, hfit_d.of_le (by omega), hfit_m (pLo + k) (by omega) hpk,
                     hfit_d.of_le (by omega)⟩,
          by unfold maskInnerStep; dsimp only; rw [hp]
             exact validHistory_read_bind (by omega)
               (validHistory_read_bind (hfr_m (pLo + k) (by omega) hpk)
                 (validHistory_pure w _ _)),
          by unfold maskInnerStep; dsimp only
             exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ => le_rfl,
          by rw [hst], fun _ _ => by rw [hst],
          ⟨by rw [hres]; dsimp only; omega, hst, by rw [hres]; exact hcomb.1,
            by rw [hres]; dsimp only; rw [hcomb.2.1, hb1]
               constructor
               · rintro (⟨p, hp1, hp2, hm⟩ | hm)
                 · exact ⟨p, hp1, by omega, hm⟩
                 · exact ⟨pLo + k, by omega, by omega, hm⟩
               · rintro ⟨p, hp1, hp2, hm⟩
                 rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : p < (pLo + k) + 1) with hlt | rfl
                 · exact Or.inl ⟨p, hp1, hlt, hm⟩
                 · exact Or.inr hm,
            by rw [hres]; dsimp only; rw [hcomb.2.2, hb2]
               constructor
               · rintro (⟨p, hp1, hp2, hm⟩ | hm)
                 · exact ⟨p, hp1, by omega, hm⟩
                 · exact ⟨pLo + k, by omega, by omega, hm⟩
               · rintro ⟨p, hp1, hp2, hm⟩
                 rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : p < (pLo + k) + 1) with hlt | rfl
                 · exact Or.inl ⟨p, hp1, hlt, hm⟩
                 · exact Or.inr hm⟩⟩)
      ⟨pLo, 0⟩ s₀ ⟨(Nat.add_zero pLo).symm, rfl, Nat.zero_le _,
        ⟨by simp, by rintro ⟨p, h1, h2, _⟩; omega⟩,
        ⟨by simp, by rintro ⟨p, h1, h2, _⟩; omega⟩⟩
  rw [Nat.add_sub_of_le hle] at hbit1 hbit2
  refine ⟨⟨hle, hsf⟩,
    by unfold maskInnerLoop; exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold maskInnerLoop; rw [memoryCost_bind', memoryCost_pure]; omega,
    by unfold maskInnerLoop; rw [clientState_bind, hst_eq, clientState_pure],
    by unfold maskInnerLoop; rw [clientResult_bind, clientResult_pure]; exact hacc_le,
    by unfold maskInnerLoop; rw [clientResult_bind, clientResult_pure]; exact hbit1,
    by unfold maskInnerLoop; rw [clientResult_bind, clientResult_pure]; exact hbit2⟩

private theorem dawgEdge_depth_lt {T sa : List ℕ} (hsa : IsSuffixArray T.reverse sa)
    (hT : 0 < T.length) {u c z : ℕ}
    (he : (u, c, z) ∈ rawDawgEdges T.reverse sa
      (buildLCPTree T.length sa (lcpArray T.reverse sa))) :
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    t.depth.getD u 0 < t.depth.getD z 0 := by
  set t := buildLCPTree T.length sa (lcpArray T.reverse sa) with ht_def
  have hm := (mem_rawDawgEdges_iff hsa hT).mp he
  rw [← ht_def] at hm
  obtain ⟨hu, hz, hedge⟩ := hm
  have hbij := dawg_lcpTree_bijection hsa hT
  dsimp only at hbij; rw [← ht_def] at hbij
  obtain ⟨w, c', _, _, heq⟩ := mem_dawgEdges_iff.mp hedge
  simp only [Prod.mk.injEq] at heq
  have hu_ep : endPos ![T] (nodeStr T.reverse t u) = endPos ![T] w :=
    (mem_nodeClass_iff.mp (heq.1 ▸ mem_endPosClass_self ![T] w)).symm
  have huc_in_z : nodeStr T.reverse t u ++ [c] ∈ nodeClass T t z := by
    rw [mem_nodeClass_iff]
    have hz_ep : endPos ![T] (w ++ [c']) = endPos ![T] (nodeStr T.reverse t z) :=
      mem_nodeClass_iff.mp (heq.2.2 ▸ mem_endPosClass_self ![T] (w ++ [c']))
    rw [heq.2.1]; exact (endPos_concat_congr hu_ep c').trans hz_ep
  have hle := (hbij.1 z hz).2 _ huc_in_z
  have hlen_u : (nodeStr T.reverse t u).length = t.depth.getD u 0 := by
    rw [ht_def] at hu ⊢; exact nodeStr_length hsa hT hu
  rw [List.length_append, List.length_singleton, hlen_u] at hle
  omega

private theorem sepNode_unique_rep {S₀ S₁ : List ℕ} {sep₀ sep₁ : ℕ}
    (hsep : HasUniqueEndMarkers ![S₀, S₁] ![sep₀, sep₁]) :
    let S : Fin 2 → List ℕ := ![S₀, S₁]
    let seps : Fin 2 → ℕ := ![sep₀, sep₁]
    let T := concatStrings S
    let sa := suffixArray T.reverse
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    let raw := rawDawgEdges T.reverse sa t
    ∀ v, dawgReachable T.reverse t seps raw v → isSepNodeBool T.reverse t seps v = true →
      (t.rep.getD v 0 = T.length - S₀.length →
        shortestNodeStr T.reverse t v <:+: S₀ ∧ ¬ shortestNodeStr T.reverse t v <:+: S₁) ∧
      (t.rep.getD v 0 ≠ T.length - S₀.length →
        ¬ shortestNodeStr T.reverse t v <:+: S₀ ∧ shortestNodeStr T.reverse t v <:+: S₁) := by
  dsimp only
  intro v hrv hsf
  set S : Fin 2 → List ℕ := ![S₀, S₁]
  set seps : Fin 2 → ℕ := ![sep₀, sep₁]
  set T := concatStrings S
  set sa := suffixArray T.reverse
  set t := buildLCPTree T.length sa (lcpArray T.reverse sa) with ht_def
  set raw := rawDawgEdges T.reverse sa t
  have hT_eq : T = S₀ ++ S₁ := by
    have h0 : (List.finRange 2).take 0 = [] := by decide
    have h1 : (List.finRange 2).drop 1 = [(1 : Fin 2)] := by decide
    simpa [T, S, h0, h1] using concatStrings_split S 0
  have hT_len : T.length = S₀.length + S₁.length := by
    rw [hT_eq, List.length_append]
  have hS0_pos : 1 ≤ S₀.length := by
    obtain ⟨body, hS0⟩ := hsep.ends_with 0
    simp only [S, Matrix.cons_val_zero] at hS0; rw [hS0]; simp
  have hS1_pos : 1 ≤ S₁.length := by
    obtain ⟨body, hS1⟩ := hsep.ends_with 1
    simp only [S, Matrix.cons_val_one, Matrix.cons_val_zero] at hS1; rw [hS1]; simp
  have hT_pos : 0 < T.length := by omega
  have hsa := isSuffixArray_suffixArray T.reverse
  have hspec := buildLCPTree_spec hsa (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [List.length_reverse, ← ht_def] at hspec
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  obtain ⟨hpath, hiso_v, _, _, _, _, hocc⟩ := hiso
  have hv_lt : v < t.numNodes := (hiso_v v hrv).1
  have hs_sub : shortestNodeStr T.reverse t v ∈ substrSetFamily S := (hiso_v v hrv).2.1
  have hsep_v : isSepNode T.reverse t seps v := isSepNodeBool_eq_true.mp hsf
  have hv0 : 0 < v := hsep_v.1
  obtain ⟨j, hj⟩ := hsep_v.2
  have hrep_lt : t.rep.getD v 0 < T.length := by
    have h1 := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt).1
    have h2 := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt).2.2.2.2.2.2.1; omega
  have hT_at : T[T.length - 1 - t.rep.getD v 0]'(by omega) = seps j := by
    rw [← List.getElem_reverse (i := t.rep.getD v 0) (by rw [List.length_reverse]; exact hrep_lt),
      ← list_getD_eq_getElem_ts (by rw [List.length_reverse]; exact hrep_lt)]
    exact hj
  have hsep_in_s : seps j ∈ shortestNodeStr T.reverse t v := by
    have h1 := (hocc v (shortestNodeStr T.reverse t v) hv0 hrv
      (by rw [familyNodeClass_eq_endPosClass]; exact mem_endPosClass_self S _)).2
    have hd_pos : 0 < (shortestNodeStr T.reverse t v).length := by
      rw [shortestNodeStr_of_ne_zero T.reverse t (by omega)]
      simp only [List.length_reverse, List.length_take, List.length_drop, List.length_reverse]
      have h2 := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt).2.2.2.2.2.2.1
      have h3 := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt).2.2.1; omega
    have hlen_le : (shortestNodeStr T.reverse t v).length ≤ T.length - t.rep.getD v 0 := by
      have hle := (hocc v (shortestNodeStr T.reverse t v) hv0 hrv
        (by rw [familyNodeClass_eq_endPosClass]; exact mem_endPosClass_self S _)).1
      have h2 := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt).2.2.2.2.2.2.1; omega
    have hlast : (shortestNodeStr T.reverse t v)[(shortestNodeStr T.reverse t v).length - 1]'
        (by omega) = seps j := by
      have hget := congrArg (fun l => l[(shortestNodeStr T.reverse t v).length - 1]?) h1
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_take_of_lt (by omega),
        List.getElem?_drop] at hget
      have hidx : T.length - t.rep.getD v 0 - (shortestNodeStr T.reverse t v).length +
          ((shortestNodeStr T.reverse t v).length - 1) = T.length - 1 - t.rep.getD v 0 := by omega
      have hcl : (concatStrings S).length = T.length := rfl
      rw [hidx, List.getElem?_eq_getElem (by omega), hT_at] at hget
      exact Option.some.inj hget
    rw [← hlast]; exact List.getElem_mem _
  have hnot_other : ∀ i : Fin 2, i ≠ j → ¬ shortestNodeStr T.reverse t v <:+: S i := by
    intro i hne hsub
    have hmem : seps j ∈ S i := by
      obtain ⟨pre, suf, hps⟩ := hsub; rw [← hps]; simp [hsep_in_s]
    obtain ⟨pos, hpos, hget⟩ := List.getElem_of_mem hmem
    exact hne (hsep.unique_occ j i pos hpos hget).1
  have hrep_pos : (j = 0 → t.rep.getD v 0 = T.length - S₀.length) ∧
      (j = 1 → t.rep.getD v 0 = 0) := by
    have hidx_pos : T.length - 1 - t.rep.getD v 0 < T.length := by omega
    by_cases hlt0 : T.length - 1 - t.rep.getD v 0 < S₀.length
    · have h0 : S₀[T.length - 1 - t.rep.getD v 0]'hlt0 = seps j := by
        have h1 : (S₀ ++ S₁)[T.length - 1 - t.rep.getD v 0]'(by
            rw [List.length_append]; omega) = seps j := by
          simpa only [← hT_eq] using hT_at
        rwa [List.getElem_append_left hlt0] at h1
      obtain ⟨hjeq, hu2⟩ := hsep.unique_occ j 0 (T.length - 1 - t.rep.getD v 0) hlt0 h0
      exact ⟨(fun hj0 => by
          rw [hj0] at hu2; simp only [S, Matrix.cons_val_zero] at hu2; omega),
        (fun hj1 => by rw [hj1] at hjeq; cases hjeq)⟩
    · have hlt1 : T.length - 1 - t.rep.getD v 0 - S₀.length < S₁.length := by omega
      have h1 : S₁[T.length - 1 - t.rep.getD v 0 - S₀.length]'hlt1 = seps j := by
        have ha : (S₀ ++ S₁)[T.length - 1 - t.rep.getD v 0]'(by
            rw [List.length_append]; omega) = seps j := by
          simpa only [← hT_eq] using hT_at
        rwa [List.getElem_append_right (Nat.le_of_not_lt hlt0)] at ha
      obtain ⟨hjeq, hu2⟩ := hsep.unique_occ j 1 (T.length - 1 - t.rep.getD v 0 - S₀.length) hlt1 h1
      exact ⟨(fun hj0 => by rw [hj0] at hjeq; cases hjeq),
        (fun hj1 => by
          rw [hj1] at hu2
          simp only [S, Matrix.cons_val_one, Matrix.cons_val_zero] at hu2; omega)⟩
  obtain ⟨i, hi⟩ := (mem_substrSetFamily_iff_exists (S := S)).mp hs_sub
  fin_cases j
  · have hrep0 : t.rep.getD v 0 = T.length - S₀.length := hrep_pos.1 rfl
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · exact absurd hi (hnot_other 1 (by decide))
    subst hi0
    exact ⟨fun _ => ⟨hi, hnot_other 1 (by decide)⟩, fun hne => absurd hrep0 hne⟩
  · have hrep1 : t.rep.getD v 0 = 0 := hrep_pos.2 rfl
    have hi1 : i = 1 := by
      fin_cases i
      · exact absurd hi (hnot_other 0 (by decide))
      · rfl
    subst hi1
    exact ⟨fun heq => by omega, fun _ => ⟨hnot_other 0 (by decide), hi⟩⟩

public section

/-- **Complete Linear-Time Specification of `twoStringMaskProg`**:
Computes `mask[v] = twoLabelCode (wordTwoLabel S₀ S₁ (shortestNodeStr T.reverse t v))` for every
reachable vertex `v < V` of `DAWG(S₀, S₁)` in at most `6 * d.V + 2 * E` memory operations, where
`S = ![S₀, S₁]` has unique end-markers `![sep₀, sep₁]`. -/
theorem twoStringMaskProg_spec {w E : ℕ} (d : TwoMaskArgs)
    {S₀ S₁ : List ℕ} {sep₀ sep₁ : ℕ}
    (hsep : HasUniqueEndMarkers ![S₀, S₁] ![sep₀, sep₁]) {s₀ : Memory.State}
    (hd : TwoMaskDisjoint d E)
    (hV_eq : (buildLCPTree (concatStrings ![S₀, S₁]).length
      (suffixArray (concatStrings ![S₀, S₁]).reverse)
      (lcpArray (concatStrings ![S₀, S₁]).reverse
        (suffixArray (concatStrings ![S₀, S₁]).reverse))).numNodes = d.V)
    (hsepRev0 : d.sepRevPos0 = (concatStrings ![S₀, S₁]).length - S₀.length)
    (hsep_mem : ∀ v < d.V, s₀.mem (d.sepFlagBase + v) =
      if isSepNodeBool (concatStrings ![S₀, S₁]).reverse
        (buildLCPTree (concatStrings ![S₀, S₁]).length
          (suffixArray (concatStrings ![S₀, S₁]).reverse)
          (lcpArray (concatStrings ![S₀, S₁]).reverse
            (suffixArray (concatStrings ![S₀, S₁]).reverse))) ![sep₀, sep₁] v then 1 else 0)
    (hrep_mem : ∀ v < d.V, s₀.mem (d.repBase + v) =
      (buildLCPTree (concatStrings ![S₀, S₁]).length
        (suffixArray (concatStrings ![S₀, S₁]).reverse)
        (lcpArray (concatStrings ![S₀, S₁]).reverse
          (suffixArray (concatStrings ![S₀, S₁]).reverse))).rep.getD v 0)
    (hah0 : s₀.mem (d.adjHead + 0) = 0)
    (hah_mono : ∀ v < d.V, s₀.mem (d.adjHead + v) ≤ s₀.mem (d.adjHead + (v + 1)))
    (hah_end : s₀.mem (d.adjHead + d.V) ≤ E)
    (hadj_fwd : ∀ u < d.V, ∀ p, s₀.mem (d.adjHead + u) ≤ p → p < s₀.mem (d.adjHead + (u + 1)) →
      (∃ c, (u, c, s₀.mem (d.adjDst + p)) ∈
        prunedDawgEdges (concatStrings ![S₀, S₁]).reverse
          (buildLCPTree (concatStrings ![S₀, S₁]).length
            (suffixArray (concatStrings ![S₀, S₁]).reverse)
            (lcpArray (concatStrings ![S₀, S₁]).reverse
              (suffixArray (concatStrings ![S₀, S₁]).reverse))) ![sep₀, sep₁]
          (rawDawgEdges (concatStrings ![S₀, S₁]).reverse
            (suffixArray (concatStrings ![S₀, S₁]).reverse)
            (buildLCPTree (concatStrings ![S₀, S₁]).length
              (suffixArray (concatStrings ![S₀, S₁]).reverse)
              (lcpArray (concatStrings ![S₀, S₁]).reverse
                (suffixArray (concatStrings ![S₀, S₁]).reverse))))) ∧
      s₀.mem (d.adjDst + p) < d.V)
    (hadj_bwd : ∀ u < d.V, ∀ c y,
      (u, c, y) ∈ prunedDawgEdges (concatStrings ![S₀, S₁]).reverse
        (buildLCPTree (concatStrings ![S₀, S₁]).length
          (suffixArray (concatStrings ![S₀, S₁]).reverse)
          (lcpArray (concatStrings ![S₀, S₁]).reverse
            (suffixArray (concatStrings ![S₀, S₁]).reverse))) ![sep₀, sep₁]
        (rawDawgEdges (concatStrings ![S₀, S₁]).reverse
          (suffixArray (concatStrings ![S₀, S₁]).reverse)
          (buildLCPTree (concatStrings ![S₀, S₁]).length
            (suffixArray (concatStrings ![S₀, S₁]).reverse)
            (lcpArray (concatStrings ![S₀, S₁]).reverse
              (suffixArray (concatStrings ![S₀, S₁]).reverse)))) →
      ∃ p, s₀.mem (d.adjHead + u) ≤ p ∧ p < s₀.mem (d.adjHead + (u + 1)) ∧
        s₀.mem (d.adjDst + p) = y)
    (htp_lt : ∀ p < d.V, s₀.mem (d.topoBase + p) < d.V)
    (htp_surj : ∀ u < d.V, ∃ p < d.V, s₀.mem (d.topoBase + p) = u)
    (htp_mono : ∀ p₁ p₂, p₁ < p₂ → p₂ < d.V →
      (buildLCPTree (concatStrings ![S₀, S₁]).length
        (suffixArray (concatStrings ![S₀, S₁]).reverse)
        (lcpArray (concatStrings ![S₀, S₁]).reverse
          (suffixArray (concatStrings ![S₀, S₁]).reverse))).depth.getD
        (s₀.mem (d.topoBase + p₁)) 0 ≤
      (buildLCPTree (concatStrings ![S₀, S₁]).length
        (suffixArray (concatStrings ![S₀, S₁]).reverse)
        (lcpArray (concatStrings ![S₀, S₁]).reverse
          (suffixArray (concatStrings ![S₀, S₁]).reverse))).depth.getD
        (s₀.mem (d.topoBase + p₂)) 0)
    (hfr_sf : d.sepFlagBase + d.V ≤ s₀.frontier)
    (hfr_rep : d.repBase + d.V ≤ s₀.frontier)
    (hfr_ah : d.adjHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_ad : d.adjDst + E ≤ s₀.frontier)
    (hfr_tp : d.topoBase + d.V ≤ s₀.frontier)
    (hfr_mk : d.maskBase + d.V ≤ s₀.frontier)
    (hfit_sf : Fits w (d.sepFlagBase + d.V))
    (hfit_rep : Fits w (d.repBase + d.V))
    (hfit_ah : Fits w (d.adjHead + (d.V + 1)))
    (hfit_ad : Fits w (d.adjDst + E))
    (hfit_tp : Fits w (d.topoBase + d.V))
    (hfit_mk : Fits w (d.maskBase + d.V))
    (hfit3 : Fits w 3) :
    let S : Fin 2 → List ℕ := ![S₀, S₁]
    let seps : Fin 2 → ℕ := ![sep₀, sep₁]
    let T := concatStrings S
    let sa := suffixArray T.reverse
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    let raw := rawDawgEdges T.reverse sa t
    let s' := (Memory.spec 0).clientState s₀ (twoStringMaskProg d)
    TwoMaskSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (twoStringMaskProg d)) ∧
      memoryCost (twoStringMaskProg d) s₀ ≤ 6 * d.V + 2 * E ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.maskBase ≤ a ∧ a < d.maskBase + d.V) → s'.mem a = s₀.mem a) ∧
      (∀ v < d.V, s'.mem (d.maskBase + v) ≤ 3) ∧
      (∀ v < d.V, dawgReachable T.reverse t seps raw v →
        s'.mem (d.maskBase + v) = twoLabelCode (wordTwoLabel S₀ S₁ (shortestNodeStr T.reverse t v)))
    := by
  set S : Fin 2 → List ℕ := ![S₀, S₁]
  set seps : Fin 2 → ℕ := ![sep₀, sep₁]
  set T := concatStrings S
  set sa := suffixArray T.reverse
  set t := buildLCPTree T.length sa (lcpArray T.reverse sa) with ht_def
  set raw := rawDawgEdges T.reverse sa t
  set pruned := prunedDawgEdges T.reverse t seps raw
  have hT_pos : 0 < T.length := by
    obtain ⟨body, hS0⟩ := hsep.ends_with 0
    have h1 : 0 < (S 0).length := by rw [hS0]; simp
    have h2 := stringOffset_add_length_le S 0
    change stringOffset S 0 + (S 0).length ≤ T.length at h2; omega
  have hsa := isSuffixArray_suffixArray T.reverse
  have hspec := buildLCPTree_spec hsa (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [List.length_reverse, ← ht_def] at hspec
  have hV_pos : 1 ≤ d.V := by rw [← hV_eq]; exact hspec.1
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  obtain ⟨hpath, hiso_v, _, hiso_surj, hiso_edge, _, hocc⟩ := hiso
  -- `topo` is a bijection on `Fin d.V`
  have htp_inj : ∀ p₁ < d.V, ∀ p₂ < d.V, s₀.mem (d.topoBase + p₁) = s₀.mem (d.topoBase + p₂) →
      p₁ = p₂ := by
    have hfin_surj : Function.Surjective (fun p : Fin d.V =>
        (⟨s₀.mem (d.topoBase + p.val), htp_lt p.val p.isLt⟩ : Fin d.V)) := fun u => by
      obtain ⟨p, hp, heq⟩ := htp_surj u.val u.isLt; exact ⟨⟨p, hp⟩, Fin.ext heq⟩
    have hfin_inj := Finite.injective_iff_surjective.mpr hfin_surj
    intro p₁ hp₁ p₂ hp₂ heq
    exact congrArg Fin.val (hfin_inj (a₁ := ⟨p₁, hp₁⟩) (a₂ := ⟨p₂, hp₂⟩) (Fin.ext heq))
  have hah_le : ∀ v ≤ d.V, s₀.mem (d.adjHead + v) ≤ E := by
    intro v hv
    have aux : ∀ k, v + k ≤ d.V → s₀.mem (d.adjHead + v) ≤ s₀.mem (d.adjHead + (v + k)) := by
      intro k; induction k with
      | zero => intro _; exact le_rfl
      | succ k ih => intro h; exact le_trans (ih (by omega)) (hah_mono (v + k) (by omega))
    exact le_trans (by simpa [Nat.add_sub_of_le hv] using aux (d.V - v) (by omega)) hah_end
  -- Pure equivalence: for non-sep reachable `v`, `shortestNodeStr v <:+: S i` iff some pruned
  -- outgoing edge `(v, c, z)` has `shortestNodeStr z <:+: S i`
  have hnonsep_step : ∀ v, dawgReachable T.reverse t seps raw v →
      isSepNodeBool T.reverse t seps v = false → ∀ i : Fin 2,
      shortestNodeStr T.reverse t v <:+: S i ↔
        ∃ c z, (v, c, z) ∈ pruned ∧ dawgReachable T.reverse t seps raw z ∧
          shortestNodeStr T.reverse t z <:+: S i := by
    intro v hrv hnsf i
    set w := shortestNodeStr T.reverse t v
    have hw_in : w ∈ familyNodeClass S t v := by
      rw [familyNodeClass_eq_endPosClass]; exact mem_endPosClass_self S w
    constructor
    · intro hsub
      by_cases hwnil : w = []
      · obtain ⟨body, hSi⟩ := hsep.ends_with i
        have hne_Si : S i ≠ [] := by rw [hSi]; simp
        cases hSi_c : S i with
        | nil => exact absurd hSi_c hne_Si
        | cons c rest =>
          have hwc_sub : w ++ [c] <:+: S i := ⟨[], rest, by simp [hwnil, hSi_c]⟩
          have hwc_fam : w ++ [c] ∈ substrSetFamily S :=
            mem_substrSetFamily_iff.mpr (Or.inr ⟨i, hwc_sub⟩)
          have hedge_S : (familyNodeClass S t v, c, endPosClass S (w ++ [c])) ∈ dawgEdges S := by
            rw [familyNodeClass_eq_endPosClass]
            exact mem_dawgEdges_iff.mpr ⟨w, c, (hiso_v v hrv).2.1, hwc_fam, rfl⟩
          obtain ⟨z, hrz, hfz⟩ := hiso_surj (endPosClass S (w ++ [c]))
            (mem_dawgVertices_iff.mpr ⟨w ++ [c], hwc_fam, rfl⟩)
          have hpr : (v, c, z) ∈ pruned :=
            (hiso_edge v c z hrv).mpr ⟨hrz, hfz.symm ▸ hedge_S⟩
          have hzs_ep : endPos S (shortestNodeStr T.reverse t z) = endPos S (w ++ [c]) :=
            endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S t z ▸ hfz)
          have hzs_sub : shortestNodeStr T.reverse t z <:+: S i := by
            have hep : (i, 1) ∈ endPos S (w ++ [c]) :=
              mem_endPos_iff.mpr ⟨by simp [hSi_c], ⟨[], by simp [hwnil, hSi_c]⟩⟩
            have hep' := hzs_ep.symm ▸ hep
            obtain ⟨_, hsuf'⟩ := mem_endPos_iff.mp hep'
            exact hsuf'.isInfix.trans (List.take_prefix _ _).isInfix
          exact ⟨c, z, hpr, hrz, hSi_c ▸ hzs_sub⟩
      · obtain ⟨pre, suf, hps⟩ := hsub
        have hsuf_ne : suf ≠ [] := by
          intro hnil; subst hnil; rw [List.append_nil] at hps
          obtain ⟨body, hSi⟩ := hsep.ends_with i
          have hlast_eq : w.getLast hwnil = seps i := by
            have h1 : (pre ++ w).getLast (List.append_ne_nil_of_right_ne_nil pre hwnil) =
                (body ++ [seps i]).getLast
                  (List.append_ne_nil_of_right_ne_nil body (List.cons_ne_nil _ _)) := by
              simp only [hps, hSi]
            rw [List.getLast_append_of_ne_nil _ hwnil,
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast_singleton] at h1
            exact h1
          have hv_sep : isSepNode T.reverse t seps v := by
            have hv0 : 0 < v := by
              rcases Nat.eq_zero_or_pos v with rfl | hpos
              · exact absurd (shortestNodeStr_zero T.reverse t) hwnil
              · exact hpos
            refine ⟨hv0, i, ?_⟩
            have hocc_v := hocc v w hv0 hrv hw_in
            have hlen_w : 0 < w.length := List.length_pos_of_ne_nil hwnil
            have hlast_idx : w[w.length - 1]'(by omega) = seps i := by
              rw [← List.getLast_eq_getElem]; exact hlast_eq
            have h2 := hocc_v.2
            have hget := congrArg (fun l => l[w.length - 1]?) h2
            rw [List.getElem?_eq_getElem (by omega), hlast_idx, List.getElem?_take_of_lt (by omega),
              List.getElem?_drop] at hget
            have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 (hiso_v v hrv).1
            have hdep_pos : 0 < t.depth.getD v 0 := hnd.1
            have hdep_le : t.depth.getD v 0 ≤ T.length - t.rep.getD v 0 := hnd.2.2.2.2.2.2.1
            have hw_le : w.length ≤ t.depth.getD v 0 := hocc_v.1
            have hcl : (concatStrings S).length = T.length := rfl
            have hidx_eq : T.length - t.rep.getD v 0 - w.length + (w.length - 1) =
                T.length - 1 - t.rep.getD v 0 := by omega
            rw [hidx_eq, List.getElem?_eq_getElem (by omega)] at hget
            have hT_eq := Option.some.inj hget
            rw [list_getD_eq_getElem_ts (by rw [List.length_reverse]; omega), List.getElem_reverse]
            exact hT_eq.symm
          exact absurd (isSepNodeBool_eq_true.mpr hv_sep) (by rw [hnsf]; decide)
        cases hsuf_c : suf with
        | nil => exact absurd hsuf_c hsuf_ne
        | cons c rest =>
          have hwc_sub : w ++ [c] <:+: S i := ⟨pre, rest, by
            rw [hsuf_c] at hps; simpa [List.append_assoc] using hps⟩
          have hwc_fam : w ++ [c] ∈ substrSetFamily S :=
            mem_substrSetFamily_iff.mpr (Or.inr ⟨i, hwc_sub⟩)
          have hedge_S : (familyNodeClass S t v, c, endPosClass S (w ++ [c])) ∈ dawgEdges S := by
            rw [familyNodeClass_eq_endPosClass]
            exact mem_dawgEdges_iff.mpr ⟨w, c, (hiso_v v hrv).2.1, hwc_fam, rfl⟩
          obtain ⟨z, hrz, hfz⟩ := hiso_surj (endPosClass S (w ++ [c]))
            (mem_dawgVertices_iff.mpr ⟨w ++ [c], hwc_fam, rfl⟩)
          have hpr : (v, c, z) ∈ pruned :=
            (hiso_edge v c z hrv).mpr ⟨hrz, hfz.symm ▸ hedge_S⟩
          have hzs_ep : endPos S (shortestNodeStr T.reverse t z) = endPos S (w ++ [c]) :=
            endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S t z ▸ hfz)
          have hzs_sub : shortestNodeStr T.reverse t z <:+: S i := by
            have hep : (i, pre.length + (w ++ [c]).length) ∈ endPos S (w ++ [c]) := by
              rw [mem_endPos_iff]
              have hlen_le : pre.length + (w ++ [c]).length ≤ (S i).length := by
                have := congrArg List.length hps
                rw [hsuf_c] at this
                simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
                omega
              refine ⟨hlen_le, ⟨pre, ?_⟩⟩
              rw [← hps, hsuf_c, show pre ++ w ++ c :: rest = (pre ++ (w ++ [c])) ++ rest by
                simp [List.append_assoc]]
              rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
            obtain ⟨_, hsuf'⟩ := mem_endPos_iff.mp (hzs_ep.symm ▸ hep)
            exact hsuf'.isInfix.trans (List.take_prefix _ _).isInfix
          exact ⟨c, z, hpr, hrz, hzs_sub⟩
    · rintro ⟨c, z, hpr, hrz, hzs⟩
      obtain ⟨_, hedge_S⟩ := (hiso_edge v c z hrv).mp hpr
      obtain ⟨u', c', _, _, heq⟩ := mem_dawgEdges_iff.mp hedge_S
      simp only [Prod.mk.injEq] at heq
      have hwc_ep : endPos S (w ++ [c]) = endPos S (shortestNodeStr T.reverse t z) := by
        have h1 := endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S t v ▸ heq.1)
        have h2 := endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S t z ▸ heq.2.2)
        rw [heq.2.1]; exact (endPos_concat_congr h1 c').trans h2.symm
      obtain ⟨pre, suf, hps⟩ := hzs
      have hep_z : (i, pre.length + (shortestNodeStr T.reverse t z).length) ∈
          endPos S (shortestNodeStr T.reverse t z) := by
        rw [mem_endPos_iff]; dsimp only
        refine ⟨by have := congrArg List.length hps; simp only [List.length_append] at this; omega,
          ⟨pre, ?_⟩⟩
        rw [← hps, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      obtain ⟨_, hsuf'⟩ := mem_endPos_iff.mp (hwc_ep.symm ▸ hep_z)
      exact (List.prefix_append w [c]).isInfix.trans
        (hsuf'.isInfix.trans (List.take_prefix _ _).isInfix)
  -- Stage 1: zeroFillProg maskBase V
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hzero1⟩ :=
    zeroFillProg_spec (w := w) (base := d.maskBase) (len := d.V) (s₀ := s₀) hfr_mk hfit_mk
  set s₁ := (Memory.spec 0).clientState s₀ (zeroFillProg ⟨d.maskBase, d.V⟩) with hs₁_def
  change s₁.frontier = s₀.frontier at hfr1
  -- Stage 2: reverse topological iteration
  let Inv : ℕ → ℕ → Memory.State → Prop := fun rem idx s =>
    idx + rem = d.V ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(d.maskBase ≤ a ∧ a < d.maskBase + d.V) → s.mem a = s₀.mem a) ∧
    (∀ v < d.V, s.mem (d.maskBase + v) ≤ 3) ∧
    (∀ j < idx,
      let v := s₀.mem (d.topoBase + (d.V - 1 - j))
      dawgReachable T.reverse t seps raw v →
        s.mem (d.maskBase + v) = twoLabelCode (wordTwoLabel S₀ S₁ (shortestNodeStr T.reverse t v)))
  let Φ : ℕ → Memory.State → ℕ := fun idx _ =>
    2 * ∑ j ∈ Finset.range (d.V - idx),
      let v := s₀.mem (d.topoBase + (d.V - 1 - (idx + j)))
      s₀.mem (d.adjHead + (v + 1)) - s₀.mem (d.adjHead + v)
  have hstep_all : ∀ rem idx s, Inv (rem + 1) idx s →
      MaskOuterStepSafe w (d, idx) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (maskOuterStep (d, idx))) ∧
      Inv rem ((Memory.spec 0).clientResult s (maskOuterStep (d, idx)))
        ((Memory.spec 0).clientState s (maskOuterStep (d, idx))) ∧
      memoryCost (maskOuterStep (d, idx)) s +
        Φ ((Memory.spec 0).clientResult s (maskOuterStep (d, idx)))
          ((Memory.spec 0).clientState s (maskOuterStep (d, idx))) ≤
        5 + Φ idx s := by
    intro rem idx s ⟨hsum, hsfr, hframe, hle3, hdone⟩
    have hidx_lt : idx < d.V := by omega
    set v := s₀.mem (d.topoBase + (d.V - 1 - idx)) with hv_def
    have hv_lt : v < d.V := htp_lt (d.V - 1 - idx) (by omega)
    have hv_m : s.mem (d.topoBase + (d.V - 1 - idx)) = v := hframe _ (by have := hd.tm; omega)
    have hsf_m : s.mem (d.sepFlagBase + v) = s₀.mem (d.sepFlagBase + v) :=
      hframe _ (by have := hd.sm; omega)
    have hphi_split : Φ idx s =
        2 * (s₀.mem (d.adjHead + (v + 1)) - s₀.mem (d.adjHead + v)) + Φ (idx + 1) s := by
      dsimp only [Φ]
      have hsub : d.V - idx = (d.V - (idx + 1)) + 1 := by omega
      rw [hsub, Finset.sum_range_succ']
      have hcongr : ∑ x ∈ Finset.range (d.V - (idx + 1)),
          (s₀.mem (d.adjHead + (s₀.mem (d.topoBase + (d.V - 1 - (idx + (x + 1)))) + 1)) -
            s₀.mem (d.adjHead + s₀.mem (d.topoBase + (d.V - 1 - (idx + (x + 1)))))) =
          ∑ x ∈ Finset.range (d.V - (idx + 1)),
          (s₀.mem (d.adjHead + (s₀.mem (d.topoBase + (d.V - 1 - (idx + 1 + x))) + 1)) -
            s₀.mem (d.adjHead + s₀.mem (d.topoBase + (d.V - 1 - (idx + 1 + x))))) := by
        refine Finset.sum_congr rfl fun x _ => by
          have : idx + (x + 1) = idx + 1 + x := by omega
          rw [this]
      rw [hcongr]; simp only [Nat.add_zero]; rw [← hv_def]; omega
    by_cases hsf1 : s₀.mem (d.sepFlagBase + v) = 1
    · have hsf_bool : isSepNodeBool T.reverse t seps v = true := by
        rw [hsep_mem v hv_lt] at hsf1
        cases hb : isSepNodeBool T.reverse t seps v
        · rw [hb] at hsf1; simp at hsf1
        · rfl
      have hrep_m : s.mem (d.repBase + v) = t.rep.getD v 0 :=
        (hframe _ (by have := hd.rm; omega)).trans (hrep_mem v hv_lt)
      set newMask := if t.rep.getD v 0 = d.sepRevPos0 then 1 else 2
      have hst : (Memory.spec 0).clientState s (maskOuterStep (d, idx)) =
          ⟨Function.update s.mem (d.maskBase + v) newMask, s.frontier⟩ := by
        unfold maskOuterStep; dsimp only
        rw [clientState_bind_read, hv_m, clientState_bind_read, hsf_m, ite_eq_left hsf1,
          clientState_bind_read, hrep_m]
        by_cases hr : t.rep.getD v 0 = d.sepRevPos0
        · rw [ite_eq_left hr, clientState_bind_write, clientState_pure]
          dsimp only [newMask]; rw [ite_eq_left hr]
        · rw [ite_eq_right hr, clientState_bind_write, clientState_pure]
          dsimp only [newMask]; rw [ite_eq_right hr]
      have hres : (Memory.spec 0).clientResult s (maskOuterStep (d, idx)) = idx + 1 := by
        unfold maskOuterStep; dsimp only
        rw [clientResult_bind_read, hv_m, clientResult_bind_read, hsf_m, ite_eq_left hsf1,
          clientResult_bind_read, hrep_m]
        split_ifs <;> rw [clientResult_bind_write, clientResult_pure]
      have hmc : memoryCost (maskOuterStep (d, idx)) s ≤ 4 := by
        unfold maskOuterStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsf_m,
          ite_eq_left hsf1, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          hrep_m]
        split_ifs <;> rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      refine ⟨by unfold MaskOuterStepSafe; dsimp only; rw [hv_m, hsf_m]
                 exact ⟨hV_pos, by omega, hfit3, hfit_tp.of_le (by omega), hfit_sf.of_le (by omega),
                   hfit_mk.of_le (by omega), hfit_tp.of_le (by omega),
                   hfit_rep.of_le (by omega), hfit_ah.of_le (by omega), fun h => absurd hsf1 h⟩,
        by unfold maskOuterStep; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hv_m]
           refine validHistory_read_bind (by omega) ?_; rw [hsf_m, ite_eq_left hsf1]
           refine validHistory_read_bind (by omega) ?_; rw [hrep_m]
           split_ifs
           · exact validHistory_write_bind (by omega) (hfit3.of_le (by omega))
               (validHistory_pure w _ _)
           · exact validHistory_write_bind (by omega) (hfit3.of_le (by omega))
               (validHistory_pure w _ _),
        ⟨by rw [hres]; omega, by rw [hst]; exact hsfr,
          fun a ha => by
            rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe a ha,
          fun u hu => by
            rw [hst]; dsimp only
            by_cases huv : u = v
            · subst huv; rw [Function.update_self]; dsimp only [newMask]; split_ifs <;> omega
            · rw [Function.update_of_ne (by omega)]; exact hle3 u hu,
          fun j hj hrv_j => by
            rw [hres] at hj; rw [hst]; dsimp only
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · have hne : s₀.mem (d.topoBase + (d.V - 1 - j)) ≠ v := fun heq => by
                have := htp_inj (d.V - 1 - j) (by omega) (d.V - 1 - idx) (by omega) heq; omega
              rw [Function.update_of_ne (by omega)]; exact hdone j hlt hrv_j
            · rw [← hv_def, Function.update_self]
              have hsep_rep := sepNode_unique_rep hsep v hrv_j hsf_bool
              dsimp only [newMask, twoLabelCode]
              by_cases hr : t.rep.getD v 0 = d.sepRevPos0
              · rw [ite_eq_left hr]
                have h1 := hsep_rep.1 (hr.trans hsepRev0)
                rw [wordTwoLabel_eq_only1_iff.mpr h1]
              · rw [ite_eq_right hr]
                have h2 := hsep_rep.2 (fun h => hr (h.trans hsepRev0.symm))
                rw [wordTwoLabel_eq_only2_iff.mpr h2]⟩,
        by rw [hres, hst]; change memoryCost _ s + Φ (idx + 1) s ≤ 5 + Φ idx s; omega⟩
    · have hsf_bool : isSepNodeBool T.reverse t seps v = false := by
        rw [hsep_mem v hv_lt] at hsf1
        cases hb : isSepNodeBool T.reverse t seps v
        · rfl
        · rw [hb] at hsf1; simp at hsf1
      have hlo_m : s.mem (d.adjHead + v) = s₀.mem (d.adjHead + v) :=
        hframe _ (by have := hd.hm; omega)
      have hhi_m : s.mem (d.adjHead + (v + 1)) = s₀.mem (d.adjHead + (v + 1)) :=
        hframe _ (by have := hd.hm; omega)
      set lo := s₀.mem (d.adjHead + v)
      set hi := s₀.mem (d.adjHead + (v + 1))
      have hlo_hi : lo ≤ hi := hah_mono v hv_lt
      have hhi_le : hi ≤ E := hah_le (v + 1) (by omega)
      have hs_dst : ∀ p, lo ≤ p → p < hi → s.mem (d.adjDst + p) = s₀.mem (d.adjDst + p) :=
        fun p _ hp2 => hframe _ (by have := hd.dm; omega)
      obtain ⟨hsf_in, hv_in, hmc_in, hst_in, hacc_le, hacc_b1, hacc_b2⟩ :=
        maskInnerLoop_spec (w := w) (E := E) ⟨d.adjDst, d.maskBase, hi⟩ (pLo := lo)
          (s₀ := s) hlo_hi hhi_le
          (fun p hp1 hp2 => by
            dsimp only; rw [hs_dst p hp1 hp2]
            exact hle3 _ (hadj_fwd v hv_lt p hp1 hp2).2)
          (by dsimp only; omega)
          (fun p hp1 hp2 => by
            dsimp only; rw [hs_dst p hp1 hp2]
            have := (hadj_fwd v hv_lt p hp1 hp2).2; omega)
          hfit3 hfit_ad
          (fun p hp1 hp2 => by
            dsimp only; rw [hs_dst p hp1 hp2]
            have := (hadj_fwd v hv_lt p hp1 hp2).2; exact hfit_mk.of_le (by omega))
      set acc := (Memory.spec 0).clientResult s (maskInnerLoop (⟨d.adjDst, d.maskBase, hi⟩, lo))
        with hacc_def
      have hst : (Memory.spec 0).clientState s (maskOuterStep (d, idx)) =
          ⟨Function.update s.mem (d.maskBase + v) acc, s.frontier⟩ := by
        unfold maskOuterStep; dsimp only
        rw [clientState_bind_read, hv_m, clientState_bind_read, hsf_m, ite_eq_right hsf1,
          clientState_bind_read, hlo_m, clientState_bind_read, hhi_m,
          clientState_bind, hst_in, ← hacc_def, clientState_bind_write, clientState_pure]
      have hres : (Memory.spec 0).clientResult s (maskOuterStep (d, idx)) = idx + 1 := by
        unfold maskOuterStep; dsimp only
        rw [clientResult_bind_read, hv_m, clientResult_bind_read, hsf_m, ite_eq_right hsf1,
          clientResult_bind_read, hlo_m, clientResult_bind_read, hhi_m,
          clientResult_bind, hst_in, ← hacc_def, clientResult_bind_write, clientResult_pure]
      have hmc : memoryCost (maskOuterStep (d, idx)) s ≤ 5 + 2 * (hi - lo) := by
        unfold maskOuterStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_m,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsf_m,
          ite_eq_right hsf1, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          hlo_m, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hhi_m,
          memoryCost_bind', hst_in, ← hacc_def, memoryCost_bind', memoryCost_write, memoryCost_pure]
        dsimp only at hmc_in; omega
      -- Every outgoing neighbor `z` of `v` was already computed (has strictly larger depth)
      have hz_done : ∀ p, lo ≤ p → p < hi → dawgReachable T.reverse t seps raw v →
          s.mem (d.maskBase + s₀.mem (d.adjDst + p)) =
            twoLabelCode (wordTwoLabel S₀ S₁ (shortestNodeStr T.reverse t (s₀.mem (d.adjDst + p))))
          := by
        intro p hp1 hp2 hrv
        obtain ⟨⟨c, hc_pr⟩, hz_lt⟩ := hadj_fwd v hv_lt p hp1 hp2
        set z := s₀.mem (d.adjDst + p)
        have hrz : dawgReachable T.reverse t seps raw z := (hiso_edge v c z hrv).mp hc_pr |>.1
        have hd_lt : t.depth.getD v 0 < t.depth.getD z 0 :=
          dawgEdge_depth_lt hsa hT_pos (List.mem_filter.mp hc_pr).1
        obtain ⟨pz, hpz_lt, hpz_eq⟩ := htp_surj z hz_lt
        have hpz_gt : d.V - 1 - idx < pz := by
          by_contra hle_pz
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hle_pz) with heq | hlt
          · rw [heq, ← hv_def] at hpz_eq; rw [← hpz_eq] at hd_lt; omega
          · have hmono := htp_mono pz (d.V - 1 - idx) hlt (by omega)
            rw [hpz_eq, ← hv_def] at hmono; omega
        have hj_lt : d.V - 1 - pz < idx := by omega
        have hj_eq : d.V - 1 - (d.V - 1 - pz) = pz := by omega
        have hdj := hdone (d.V - 1 - pz) hj_lt
        rw [hj_eq, hpz_eq] at hdj
        exact hdj hrz
      refine ⟨by unfold MaskOuterStepSafe; dsimp only; rw [hv_m, hsf_m, hlo_m, hhi_m]
                 exact ⟨hV_pos, by omega, hfit3, hfit_tp.of_le (by omega), hfit_sf.of_le (by omega),
                   hfit_mk.of_le (by omega), hfit_tp.of_le (by omega),
                   hfit_rep.of_le (by omega), hfit_ah.of_le (by omega), fun _ => hsf_in⟩,
        by unfold maskOuterStep; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hv_m]
           refine validHistory_read_bind (by omega) ?_; rw [hsf_m, ite_eq_right hsf1]
           refine validHistory_read_bind (by omega) ?_; rw [hlo_m]
           refine validHistory_read_bind (by omega) ?_; rw [hhi_m]
           refine validHistory_bind_step hv_in ?_; rw [hst_in, ← hacc_def]
           exact validHistory_write_bind (by omega) (hfit3.of_le hacc_le)
             (validHistory_pure w _ _),
        ⟨by rw [hres]; omega, by rw [hst]; exact hsfr,
          fun a ha => by
            rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe a ha,
          fun u hu => by
            rw [hst]; dsimp only
            by_cases huv : u = v
            · subst huv; rw [Function.update_self]; exact hacc_le
            · rw [Function.update_of_ne (by omega)]; exact hle3 u hu,
          fun j hj hrv_j => by
            rw [hres] at hj; rw [hst]; dsimp only
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · have hne : s₀.mem (d.topoBase + (d.V - 1 - j)) ≠ v := fun heq => by
                have := htp_inj (d.V - 1 - j) (by omega) (d.V - 1 - idx) (by omega) heq; omega
              rw [Function.update_of_ne (by omega)]; exact hdone j hlt hrv_j
            · rw [← hv_def, Function.update_self]
              have hbit1_iff : (acc = 1 ∨ acc = 3) ↔ shortestNodeStr T.reverse t v <:+: S₀ := by
                change (acc = 1 ∨ acc = 3) ↔ shortestNodeStr T.reverse t v <:+: S 0
                rw [hacc_b1, hnonsep_step v hrv_j hsf_bool 0]
                constructor
                · rintro ⟨p, hp1, hp2, hm⟩
                  rw [hs_dst p hp1 hp2, hz_done p hp1 hp2 hrv_j] at hm
                  obtain ⟨⟨c, hc_pr⟩, _⟩ := hadj_fwd v hv_lt p hp1 hp2
                  have hrz := (hiso_edge v c _ hrv_j).mp hc_pr |>.1
                  refine ⟨c, s₀.mem (d.adjDst + p), hc_pr, hrz, ?_⟩
                  change shortestNodeStr T.reverse t (s₀.mem (d.adjDst + p)) <:+: S₀
                  rw [← wordTwoLabel_in_S1_iff (S₂ := S₁)]
                  cases hl : wordTwoLabel S₀ S₁
                      (shortestNodeStr T.reverse t (s₀.mem (d.adjDst + p))) <;>
                    simp [hl, twoLabelCode] at hm ⊢
                · rintro ⟨c, z, hpr, hrz, hzs⟩
                  obtain ⟨p, hp1, hp2, hpd⟩ := hadj_bwd v hv_lt c z hpr
                  refine ⟨p, hp1, hp2, ?_⟩
                  rw [hs_dst p hp1 hp2, hz_done p hp1 hp2 hrv_j, hpd]
                  change shortestNodeStr T.reverse t z <:+: S₀ at hzs
                  have h1 := wordTwoLabel_in_S1_iff (S₂ := S₁) |>.mpr hzs
                  rcases h1 with h1 | h1 <;> rw [h1] <;> simp [twoLabelCode]
              have hbit2_iff : (acc = 2 ∨ acc = 3) ↔ shortestNodeStr T.reverse t v <:+: S₁ := by
                change (acc = 2 ∨ acc = 3) ↔ shortestNodeStr T.reverse t v <:+: S 1
                rw [hacc_b2, hnonsep_step v hrv_j hsf_bool 1]
                constructor
                · rintro ⟨p, hp1, hp2, hm⟩
                  rw [hs_dst p hp1 hp2, hz_done p hp1 hp2 hrv_j] at hm
                  obtain ⟨⟨c, hc_pr⟩, _⟩ := hadj_fwd v hv_lt p hp1 hp2
                  have hrz := (hiso_edge v c _ hrv_j).mp hc_pr |>.1
                  refine ⟨c, s₀.mem (d.adjDst + p), hc_pr, hrz, ?_⟩
                  change shortestNodeStr T.reverse t (s₀.mem (d.adjDst + p)) <:+: S₁
                  rw [← wordTwoLabel_in_S2_iff (S₁ := S₀)]
                  cases hl : wordTwoLabel S₀ S₁
                      (shortestNodeStr T.reverse t (s₀.mem (d.adjDst + p))) <;>
                    simp [hl, twoLabelCode] at hm ⊢
                · rintro ⟨c, z, hpr, hrz, hzs⟩
                  obtain ⟨p, hp1, hp2, hpd⟩ := hadj_bwd v hv_lt c z hpr
                  refine ⟨p, hp1, hp2, ?_⟩
                  rw [hs_dst p hp1 hp2, hz_done p hp1 hp2 hrv_j, hpd]
                  change shortestNodeStr T.reverse t z <:+: S₁ at hzs
                  have h2 := wordTwoLabel_in_S2_iff (S₁ := S₀) |>.mpr hzs
                  rcases h2 with h2 | h2 <;> rw [h2] <;> simp [twoLabelCode]
              cases hl : wordTwoLabel S₀ S₁ (shortestNodeStr T.reverse t v)
              · exfalso
                have ⟨hn1, hn2⟩ := wordTwoLabel_eq_absent_iff.mp hl
                rcases (mem_substrSetFamily_iff_exists (S := S)).mp (hiso_v v hrv_j).2.1 with
                  ⟨i, hi⟩
                fin_cases i
                · exact hn1 hi
                · exact hn2 hi
              · have ⟨h1, hn2⟩ := wordTwoLabel_eq_only1_iff.mp hl
                have ha1 := hbit1_iff.mpr h1
                have ha2 : ¬(acc = 2 ∨ acc = 3) := fun h => hn2 (hbit2_iff.mp h)
                dsimp only [twoLabelCode]; omega
              · have ⟨hn1, h2⟩ := wordTwoLabel_eq_only2_iff.mp hl
                have ha1 : ¬(acc = 1 ∨ acc = 3) := fun h => hn1 (hbit1_iff.mp h)
                have ha2 := hbit2_iff.mpr h2
                dsimp only [twoLabelCode]; omega
              · have ⟨h1, h2⟩ := wordTwoLabel_eq_both_iff.mp hl
                have ha1 := hbit1_iff.mpr h1; have ha2 := hbit2_iff.mpr h2
                dsimp only [twoLabelCode]; omega⟩,
        by rw [hres, hst]; change memoryCost _ s + Φ (idx + 1) s ≤ 5 + Φ idx s; omega⟩
  have hInv0 : Inv d.V 0 s₁ :=
    ⟨Nat.zero_add d.V, hfr1, hmod1, fun v hv => by rw [hzero1 v hv]; exact Nat.zero_le _,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hsf2 : iterationSafe maskOuterStep MaskOuterStepSafe w d d.V 0 s₁ :=
    iterationSafe_of_stepInv maskOuterStep MaskOuterStepSafe w d Inv
      (fun rem idx s h => let ⟨hsf, _, hinv, _⟩ := hstep_all rem idx s h; ⟨hsf, hinv⟩) hInv0
  have hv2 : (Memory.spec w).ValidHistory s₁
      ((Memory.spec w).clientHistory s₁ (iterate maskOuterStep d d.V 0)) := by
    have aux : ∀ m idx s, Inv m idx s →
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (iterate maskOuterStep d m idx)) := by
      intro m; induction m with
      | zero => intro _ _ _; exact validHistory_pure w _ _
      | succ m ih =>
        intro idx s h; obtain ⟨_, hv_s, hinv_s, _⟩ := hstep_all m idx s h
        exact validHistory_bind_step hv_s (ih _ _ hinv_s)
    exact aux d.V 0 s₁ hInv0
  have hphi0 : Φ 0 s₁ ≤ 2 * E := by
    dsimp only [Φ]
    rw [Nat.sub_zero]
    have hbij_sum : ∑ j ∈ Finset.range d.V,
        (s₀.mem (d.adjHead + (s₀.mem (d.topoBase + (d.V - 1 - (0 + j))) + 1)) -
          s₀.mem (d.adjHead + s₀.mem (d.topoBase + (d.V - 1 - (0 + j))))) =
        ∑ u ∈ Finset.range d.V, (s₀.mem (d.adjHead + (u + 1)) - s₀.mem (d.adjHead + u)) := by
      refine Finset.sum_bij (fun j _ => s₀.mem (d.topoBase + (d.V - 1 - (0 + j))))
        (fun j hj => Finset.mem_range.mpr (htp_lt _ (by simp at hj; omega)))
        (fun j₁ hj₁ j₂ hj₂ heq => by
          simp at hj₁ hj₂
          have := htp_inj _ (by omega) _ (by omega) heq; omega)
        (fun u hu => by
          simp only [Finset.mem_range] at hu
          obtain ⟨p, hp, hpeq⟩ := htp_surj u hu
          exact ⟨d.V - 1 - p, Finset.mem_range.mpr (by omega), by
            have : d.V - 1 - (0 + (d.V - 1 - p)) = p := by omega
            rw [this, hpeq]⟩)
        (fun _ _ => rfl)
    have htele : ∀ m ≤ d.V, ∑ u ∈ Finset.range m,
        (s₀.mem (d.adjHead + (u + 1)) - s₀.mem (d.adjHead + u)) = s₀.mem (d.adjHead + m) := by
      intro m; induction m with
      | zero =>
        intro _; simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]; exact hah0.symm
      | succ m ih =>
        intro hm; rw [Finset.sum_range_succ, ih (by omega)]
        have := hah_mono m (by omega); omega
    rw [hbij_sum, htele d.V le_rfl]; omega
  have hmc2 : memoryCost (iterate maskOuterStep d d.V 0) s₁ ≤ 5 * d.V + 2 * E := by
    have h := memoryCost_iterate_le_potential maskOuterStep d Inv Φ 5
      (fun rem idx s hi => let ⟨_, _, hinv, hcost⟩ := hstep_all rem idx s hi; ⟨hinv, hcost⟩)
      d.V 0 s₁ hInv0
    omega
  have hinv_end := iterate_invariant_of maskOuterStep d Inv
    (fun rem idx s hi => (hstep_all rem idx s hi).2.2.1) hInv0
  obtain ⟨hsum_e, hfr_e, hframe_e, hle3_e, hdone_e⟩ := hinv_end
  have hst_all : (Memory.spec 0).clientState s₀ (twoStringMaskProg d) =
      (Memory.spec 0).clientState s₁ (iterate maskOuterStep d d.V 0) := by
    unfold twoStringMaskProg; rw [clientState_bind, ← hs₁_def]
  refine ⟨⟨hsf1, hsf2⟩,
    by unfold twoStringMaskProg; refine validHistory_bind_step hv1 ?_; rw [← hs₁_def]; exact hv2,
    by unfold twoStringMaskProg; rw [memoryCost_bind', ← hs₁_def]; omega,
    by rw [hst_all]; exact hfr_e,
    fun a ha => by rw [hst_all]; exact hframe_e a ha,
    fun v hv => by rw [hst_all]; exact hle3_e v hv,
    fun v hv hrv => by
      rw [hst_all]
      obtain ⟨p, hp, hpeq⟩ := htp_surj v hv
      have hidx_e : ((Memory.spec 0).clientResult s₁ (iterate maskOuterStep d d.V 0)) = d.V := by
        omega
      have hd_p := hdone_e (d.V - 1 - p) (by omega)
      have h1 : d.V - 1 - (d.V - 1 - p) = p := by omega
      rw [h1, hpeq] at hd_p
      exact hd_p hrv⟩

end

end Papers.arxiv_2307_01967
