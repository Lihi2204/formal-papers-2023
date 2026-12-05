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
public import Papers.arxiv_2307_01967.TwoStringBridge
public import Papers.arxiv_2307_01967.WordRAM.Primitives
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize

/-!
# Linear-Time Unique End-Marker Appending and `origPos` / `revPosToStr` Precomputation

Shared by both the two-string (`k = 2`) and general-`k` Theorem 3 Word-RAM MAW algorithms:
given `k` input strings `S : Fin k → List ℕ` over `[0, σ)` (with lengths `lens[0..k)` and
concatenated characters `inText[0..n)`), computes in `O(n + k)` time and `O(n + k)` words:
- `outLens[i] = |S i| + 1`,
- `outText[0..n+k) = concatStrings (appendSeps S (fun i => σ + i))`,
- `origPos[0..n+k)` mapping every non-separator position of `T'` back to `concatStrings S`,
- `sepRevPos[i] = (n + k) - 1 - (stringOffset S' i + |S i|)` (reversed position of `$i`), and
- `revPosToStr[sepRevPos[i]] = i` (enabling `O(1)` separator-sink lookup for arbitrary `k`).

Also proves the universal `k`-string slice-reindexing theorem `origPos_slice_eq`: any nonempty
substring `w` of `T'` with characters `< σ` starting at `pos` decodes identically against
`concatStrings S` at `origPos pos`.

## Main definitions

* `Papers.arxiv_2307_01967.AppendSepsArgs`, `AppendSepsDisjoint`, `appendSepsProg`,
  `AppendSepsSafe`.

## Main results

* `Papers.arxiv_2307_01967.length_concatStrings_appendSeps`, `stringOffset_appendSeps`.
* `Papers.arxiv_2307_01967.origPos_slice_eq`: universal `k`-string slice reindexing.
* `Papers.arxiv_2307_01967.appendSepsProg_realizes`, `appendSepsProg_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Pure `appendSeps` offset and slice-reindexing lemmas -/

public section

/-- Total length of `concatStrings (appendSeps S seps)` equals `totalLen S + k`. -/
theorem length_concatStrings_appendSeps {k : ℕ} (S : Fin k → List ℕ) (seps : Fin k → ℕ) :
    (concatStrings (appendSeps S seps)).length = totalLen S + k := by
  rw [length_concatStrings, totalLen_eq_sum, totalLen_eq_sum]
  have hlen : ∀ i : Fin k, (appendSeps S seps i).length = (S i).length + 1 := fun i => by
    simp [appendSeps_apply]
  simp only [hlen, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

/-- Offset of string `i` in `concatStrings (appendSeps S seps)` equals `stringOffset S i + i`. -/
theorem stringOffset_appendSeps {k : ℕ} (S : Fin k → List ℕ) (seps : Fin k → ℕ) (i : Fin k) :
    stringOffset (appendSeps S seps) i = stringOffset S i + i.val := by
  rw [stringOffset_eq_length_take, stringOffset_eq_length_take]
  have haux : ∀ l : List (Fin k),
      (l.flatMap (appendSeps S seps)).length = (l.flatMap S).length + l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        appendSeps_apply, ih]
      omega
  rw [haux, List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt i.isLt)]

/-- **Universal `k`-String Slice-Reindexing Theorem**:
If `origPos` maps `stringOffset S' i + r ↦ stringOffset S i + r` for all `i : Fin k`,
`r < (S i).length`, then any nonempty substring `w` of `T' = concatStrings (appendSeps S seps)`
starting at `pos` with all characters `< σ` (where `∀ i, σ ≤ seps i`) decodes identically
against `concatStrings S` at `origPos pos`. -/
theorem origPos_slice_eq {k σ : ℕ} {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    {origPos : ℕ → ℕ} {w : List ℕ} {pos : ℕ}
    (hsep_ge : ∀ i, σ ≤ seps i)
    (horig : ∀ i : Fin k, ∀ r < (S i).length,
      origPos (stringOffset (appendSeps S seps) i + r) = stringOffset S i + r)
    (hw_ne : 0 < w.length) (hw_lt : ∀ c ∈ w, c < σ)
    (hpos_le : pos + w.length ≤ (concatStrings (appendSeps S seps)).length)
    (heq : w = ((concatStrings (appendSeps S seps)).drop pos).take w.length) :
    origPos pos + w.length ≤ (concatStrings S).length ∧
      ((concatStrings S).drop (origPos pos)).take w.length = w := by
  set S' := appendSeps S seps
  set T' := concatStrings S'
  have hget_w : ∀ j (hj : j < w.length), T'[pos + j]'(by omega) = w[j] := fun j hj => by
    have h1 := congrArg (fun l => l[j]?) heq
    rw [List.getElem?_eq_getElem hj, List.getElem?_take_of_lt hj, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega)] at h1
    exact (Option.some.inj h1).symm
  obtain ⟨⟨i, r⟩, ⟨hr_lt, hpos_eq⟩, _⟩ := concatStrings_locate S' (show pos < T'.length by omega)
  dsimp only at hr_lt hpos_eq
  have hSi'_len : (S' i).length = (S i).length + 1 := by simp [S', appendSeps_apply]
  have hrend : r + w.length ≤ (S i).length := by
    by_contra hgt
    have hj : (S i).length - r < w.length := by omega
    have h1 := hget_w ((S i).length - r) hj
    have hsep_at : T'[pos + ((S i).length - r)]'(by omega) = seps i := by
      have h2 := getElem_concatStrings_at S' i (p := (S i).length) (by omega)
      have hidx : pos + ((S i).length - r) = stringOffset S' i + (S i).length := by omega
      have h3 : T'[pos + ((S i).length - r)]'(by omega) =
          T'[stringOffset S' i + (S i).length]'(by
            have := stringOffset_add_length_le S' i; omega) := by
        congr 1
      rw [h3, h2]
      simp [S', appendSeps_apply]
    rw [hsep_at] at h1
    have hc_lt := hw_lt (seps i) (h1 ▸ List.getElem_mem hj)
    have := hsep_ge i; omega
  have hr_orig : origPos pos = stringOffset S i + r := by
    rw [← hpos_eq]; exact horig i r (by omega)
  have hbound : origPos pos + w.length ≤ (concatStrings S).length := by
    rw [hr_orig]; have := stringOffset_add_length_le S i; omega
  refine ⟨hbound, List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_⟩
  rw [List.getElem_take, List.getElem_drop, ← hget_w j hj2]
  have h1 : (concatStrings S)[origPos pos + j]'(by omega) = (S i)[r + j]'(by omega) := by
    have h := getElem_concatStrings_at S i (p := r + j) (by omega)
    have hidx : origPos pos + j = stringOffset S i + (r + j) := by omega
    convert h using 2
  have h2 : T'[pos + j]'(by omega) = (S i)[r + j]'(by omega) := by
    have h := getElem_concatStrings_at S' i (p := r + j) (by omega)
    have hidx : pos + j = stringOffset S' i + (r + j) := by omega
    have h3 : T'[pos + j]'(by omega) = (S' i)[r + j]'(by omega) := by
      convert h using 2
    rw [h3]; simp only [S', appendSeps_apply]; rw [List.getElem_append_left (by omega)]
  rw [h1, h2]

/-! ### Word-RAM `appendSepsProg` kernel -/

/-- Nine-word descriptor for `appendSepsProg`. -/
structure AppendSepsArgs where
  /-- Number of strings `k`. -/
  k : ℕ
  /-- Total original length `n = totalLen S`. -/
  n : ℕ
  /-- Alphabet upper bound `σ` (separators are `σ + 0, …, σ + k - 1`). -/
  sigma : ℕ
  /-- Input lengths `lensBase[0..k)`. -/
  lensBase : ℕ
  /-- Input concatenated characters `inTextBase[0..n)`. -/
  inTextBase : ℕ
  /-- Output extended lengths `outLensBase[0..k)`. -/
  outLensBase : ℕ
  /-- Output extended text `outTextBase[0..n+k)`. -/
  outTextBase : ℕ
  /-- Output original-position map `origPosBase[0..n+k)`. -/
  origPosBase : ℕ
  /-- Output reversed separator positions `sepRevPosBase[0..k)`. -/
  sepRevPosBase : ℕ
  /-- Output reverse-position-to-string-index map `revPosToStrBase[0..n+k)`. -/
  revPosToStrBase : ℕ

/-- Faithful ten-word encoding of `AppendSepsArgs`. -/
word_enc_structure encAppendSepsArgs : AppendSepsArgs where
  k : wordWords, n : wordWords, sigma : wordWords, lensBase : wordWords, inTextBase : wordWords,
  outLensBase : wordWords, outTextBase : wordWords, origPosBase : wordWords,
  sepRevPosBase : wordWords, revPosToStrBase : wordWords

/-- Registered `WordEncoding` for `AppendSepsArgs`. -/
instance : WordEncoding AppendSepsArgs := ⟨10, encAppendSepsArgs⟩

/-- Disjointness of the 5 output regions of `appendSepsProg` from each other and the 2 inputs. -/
structure AppendSepsDisjoint (d : AppendSepsArgs) : Prop where
  /-- Output regions are disjoint from `lensBase[0..k)`. -/
  inL_oL : d.lensBase + d.k ≤ d.outLensBase ∨ d.outLensBase + d.k ≤ d.lensBase
  /-- Output text disjoint from `lensBase`. -/
  inL_oT : d.lensBase + d.k ≤ d.outTextBase ∨ d.outTextBase + (d.n + d.k) ≤ d.lensBase
  /-- `origPos` disjoint from `lensBase`. -/
  inL_oP : d.lensBase + d.k ≤ d.origPosBase ∨ d.origPosBase + (d.n + d.k) ≤ d.lensBase
  /-- `sepRevPos` disjoint from `lensBase`. -/
  inL_sR : d.lensBase + d.k ≤ d.sepRevPosBase ∨ d.sepRevPosBase + d.k ≤ d.lensBase
  /-- `revPosToStr` disjoint from `lensBase`. -/
  inL_rS : d.lensBase + d.k ≤ d.revPosToStrBase ∨ d.revPosToStrBase + (d.n + d.k) ≤ d.lensBase
  /-- `outLens` disjoint from `inTextBase[0..n)`. -/
  inT_oL : d.inTextBase + d.n ≤ d.outLensBase ∨ d.outLensBase + d.k ≤ d.inTextBase
  /-- `outText` disjoint from `inTextBase`. -/
  inT_oT : d.inTextBase + d.n ≤ d.outTextBase ∨ d.outTextBase + (d.n + d.k) ≤ d.inTextBase
  /-- `origPos` disjoint from `inTextBase`. -/
  inT_oP : d.inTextBase + d.n ≤ d.origPosBase ∨ d.origPosBase + (d.n + d.k) ≤ d.inTextBase
  /-- `sepRevPos` disjoint from `inTextBase`. -/
  inT_sR : d.inTextBase + d.n ≤ d.sepRevPosBase ∨ d.sepRevPosBase + d.k ≤ d.inTextBase
  /-- `revPosToStr` disjoint from `inTextBase`. -/
  inT_rS : d.inTextBase + d.n ≤ d.revPosToStrBase ∨ d.revPosToStrBase + (d.n + d.k) ≤ d.inTextBase
  /-- `outLens` disjoint from `outText`. -/
  oL_oT : d.outLensBase + d.k ≤ d.outTextBase ∨ d.outTextBase + (d.n + d.k) ≤ d.outLensBase
  /-- `outLens` disjoint from `origPos`. -/
  oL_oP : d.outLensBase + d.k ≤ d.origPosBase ∨ d.origPosBase + (d.n + d.k) ≤ d.outLensBase
  /-- `outLens` disjoint from `sepRevPos`. -/
  oL_sR : d.outLensBase + d.k ≤ d.sepRevPosBase ∨ d.sepRevPosBase + d.k ≤ d.outLensBase
  /-- `outLens` disjoint from `revPosToStr`. -/
  oL_rS : d.outLensBase + d.k ≤ d.revPosToStrBase ∨ d.revPosToStrBase + (d.n + d.k) ≤ d.outLensBase
  /-- `outText` disjoint from `origPos`. -/
  oT_oP : d.outTextBase + (d.n + d.k) ≤ d.origPosBase ∨ d.origPosBase + (d.n + d.k) ≤ d.outTextBase
  /-- `outText` disjoint from `sepRevPos`. -/
  oT_sR : d.outTextBase + (d.n + d.k) ≤ d.sepRevPosBase ∨ d.sepRevPosBase + d.k ≤ d.outTextBase
  /-- `outText` disjoint from `revPosToStr`. -/
  oT_rS : d.outTextBase + (d.n + d.k) ≤ d.revPosToStrBase ∨
    d.revPosToStrBase + (d.n + d.k) ≤ d.outTextBase
  /-- `origPos` disjoint from `sepRevPos`. -/
  oP_sR : d.origPosBase + (d.n + d.k) ≤ d.sepRevPosBase ∨ d.sepRevPosBase + d.k ≤ d.origPosBase
  /-- `origPos` disjoint from `revPosToStr`. -/
  oP_rS : d.origPosBase + (d.n + d.k) ≤ d.revPosToStrBase ∨
    d.revPosToStrBase + (d.n + d.k) ≤ d.origPosBase
  /-- `sepRevPos` disjoint from `revPosToStr`. -/
  sR_rS : d.sepRevPosBase + d.k ≤ d.revPosToStrBase ∨
    d.revPosToStrBase + (d.n + d.k) ≤ d.sepRevPosBase

end

private structure CopyStrRun where
  pIn : ℕ
  pOut : ℕ
  len : ℕ

private word_enc_structure encCopyStrRun : CopyStrRun where
  pIn : wordWords, pOut : wordWords, len : wordWords

private instance : WordEncoding CopyStrRun := ⟨3, encCopyStrRun⟩

private def copyStrStep (x : (AppendSepsArgs × CopyStrRun) × ℕ) : Memory.Prog ℕ := do
  let d := x.1.1
  let run := x.1.2
  let r := x.2
  let c ← Memory.read (d.inTextBase + (run.pIn + r))
  Memory.write (d.outTextBase + (run.pOut + r)) c
  Memory.write (d.origPosBase + (run.pOut + r)) (run.pIn + r)
  pure (r + 1)

private abbrev CopyStrStepSafe (w : ℕ) (x : (AppendSepsArgs × CopyStrRun) × ℕ)
    (_ : Memory.State) : Prop :=
  let d := x.1.1
  let run := x.1.2
  let r := x.2
  Fits w (d.inTextBase + (run.pIn + r)) ∧ Fits w (d.outTextBase + (run.pOut + r)) ∧
    Fits w (d.origPosBase + (run.pOut + r)) ∧ Fits w (run.pIn + r) ∧ Fits w (r + 1)

private theorem copyStrStep_realizes :
    Realizes .exact copyStrStep
      (appendWords (appendWords encAppendSepsArgs encCopyStrRun) wordWords)
      wordWords CopyStrStepSafe (fun _ _ => 0) := by
  unfold copyStrStep
  realize
  all_goals
    rcases h with ⟨hi, ho, hp, hpr, hr1⟩
    first | exact hi | exact ho | exact hp | exact hpr | exact hr1

private theorem one_le_memoryCost_copyStrStep (x : (AppendSepsArgs × CopyStrRun) × ℕ)
    (s : Memory.State) : 1 ≤ memoryCost (copyStrStep x) s := by
  unfold copyStrStep; rw [memoryCost_bind', memoryCost_read]; omega

private def copyStrProg (x : AppendSepsArgs × CopyStrRun) : Memory.Prog ℕ :=
  iterate copyStrStep x x.2.len 0

private def CopyStrProgSafe (w : ℕ) (x : AppendSepsArgs × CopyStrRun) (s : Memory.State) : Prop :=
  iterationSafe copyStrStep CopyStrStepSafe w x x.2.len 0 s

private theorem copyStrProg_realizes :
    Realizes .exact copyStrProg (appendWords encAppendSepsArgs encCopyStrRun) wordWords
      CopyStrProgSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact copyStrProg (appendWords encAppendSepsArgs encCopyStrRun) wordWords
      CopyStrProgSafe
      (fun x s => iterationWork copyStrStep (fun _ _ => 0) x x.2.len 0 s) := by
    unfold copyStrProg
    realize [copyStrStep_realizes]
    exact h
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := iterationWork_zero_le copyStrStep one_le_memoryCost_copyStrStep x x.2.len 0 s
  unfold copyStrProg
  omega

private structure AppendSepsState where
  i : ℕ
  pIn : ℕ
  pOut : ℕ

private word_enc_structure encAppendSepsState : AppendSepsState where
  i : wordWords, pIn : wordWords, pOut : wordWords

private instance : WordEncoding AppendSepsState := ⟨3, encAppendSepsState⟩

private def appendSepsStep (x : AppendSepsArgs × AppendSepsState) :
    Memory.Prog AppendSepsState := do
  let d := x.1
  let st := x.2
  let len ← Memory.read (d.lensBase + st.i)
  Memory.write (d.outLensBase + st.i) (len + 1)
  let _ ← copyStrProg (d, ⟨st.pIn, st.pOut, len⟩)
  Memory.write (d.outTextBase + (st.pOut + len)) (d.sigma + st.i)
  Memory.write (d.origPosBase + (st.pOut + len)) (st.pIn + len)
  let revPos := d.n + d.k - 1 - (st.pOut + len)
  Memory.write (d.sepRevPosBase + st.i) revPos
  Memory.write (d.revPosToStrBase + revPos) st.i
  pure ⟨st.i + 1, st.pIn + len, st.pOut + len + 1⟩

private abbrev AppendSepsStepSafe (w : ℕ) (x : AppendSepsArgs × AppendSepsState)
    (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  let len := s.mem (d.lensBase + st.i)
  let s1 : Memory.State := ⟨Function.update s.mem (d.outLensBase + st.i) (len + 1), s.frontier⟩
  let revPos := d.n + d.k - 1 - (st.pOut + len)
  1 ≤ d.n + d.k ∧ st.pOut + len ≤ d.n + d.k - 1 ∧
    Fits w (d.n + d.k) ∧ Fits w (d.lensBase + st.i) ∧ Fits w (d.outLensBase + st.i) ∧
    Fits w (len + 1) ∧ Fits w (d.outTextBase + (st.pOut + len)) ∧
    Fits w (d.sigma + st.i) ∧ Fits w (d.origPosBase + (st.pOut + len)) ∧
    Fits w (st.pIn + len) ∧ Fits w (d.sepRevPosBase + st.i) ∧
    Fits w (d.revPosToStrBase + revPos) ∧ Fits w (st.i + 1) ∧
    Fits w (st.pOut + len + 1) ∧
    CopyStrProgSafe w (d, ⟨st.pIn, st.pOut, len⟩) s1

private theorem appendSepsStep_realizes :
    Realizes .exact appendSepsStep (appendWords encAppendSepsArgs encAppendSepsState)
      encAppendSepsState AppendSepsStepSafe (fun _ _ => 0) := by
  unfold appendSepsStep
  realize [copyStrProg_realizes]
  all_goals
    rcases h with ⟨h1, h2, hnk, hl, hol, hl1, hot, hsig, hop, hp1, hsr, hrs, hi1, hp2, hcp⟩
    first
      | exact h1 | exact h2 | exact hnk | exact hl | exact hol | exact hl1 | exact hot | exact hsig
      | exact hop | exact hp1 | exact hsr | exact hrs | exact hi1 | exact hp2 | exact hcp

private theorem one_le_memoryCost_appendSepsStep (x : AppendSepsArgs × AppendSepsState)
    (s : Memory.State) : 1 ≤ memoryCost (appendSepsStep x) s := by
  unfold appendSepsStep; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- `O(n + k)` Word-RAM kernel appending unique end-markers `σ + i` to every string `S i`
and building `outLens`, `outText`, `origPos`, `sepRevPos`, and `revPosToStr`. -/
def appendSepsProg (d : AppendSepsArgs) : Memory.Prog ℕ := do
  let st ← iterate appendSepsStep d d.k ⟨0, 0, 0⟩
  pure st.pOut

/-- Safety precondition for `appendSepsProg`. -/
def AppendSepsSafe (w : ℕ) (d : AppendSepsArgs) (s : Memory.State) : Prop :=
  iterationSafe appendSepsStep AppendSepsStepSafe w d d.k ⟨0, 0, 0⟩ s

/-- `realize` certificate for `appendSepsProg` (`Realizes .exact`, zero local work). -/
theorem appendSepsProg_realizes :
    Realizes .exact appendSepsProg encAppendSepsArgs wordWords AppendSepsSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact appendSepsProg encAppendSepsArgs wordWords AppendSepsSafe
      (fun d s => iterationWork appendSepsStep (fun _ _ => 0) d d.k ⟨0, 0, 0⟩ s) := by
    unfold appendSepsProg
    realize [appendSepsStep_realizes]
    exact h
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le appendSepsStep one_le_memoryCost_appendSepsStep d d.k ⟨0, 0, 0⟩ s
  unfold appendSepsProg
  rw [memoryCost_bind', memoryCost_pure]
  omega

/-- **Complete Linear-Time Specification of `appendSepsProg`**:
Executes in `≤ 6 * k + 3 * n` memory ops without advancing `frontier`, producing exact `outLens`,
`outText = concatStrings (appendSeps S (fun i => σ + i))`, `origPos`, `sepRevPos`, and
`revPosToStr`. -/
theorem appendSepsProg_spec {w : ℕ} (d : AppendSepsArgs)
    {S : Fin d.k → List ℕ} {s₀ : Memory.State}
    (hd : AppendSepsDisjoint d)
    (hn : d.n = totalLen S)
    (hlens : ∀ i : Fin d.k, s₀.mem (d.lensBase + i.val) = (S i).length)
    (htext : ∀ p (hp : p < (concatStrings S).length),
      s₀.mem (d.inTextBase + p) = (concatStrings S)[p])
    (hfr_l : d.lensBase + d.k ≤ s₀.frontier)
    (hfr_t : d.inTextBase + d.n ≤ s₀.frontier)
    (hfr_ol : d.outLensBase + d.k ≤ s₀.frontier)
    (hfr_ot : d.outTextBase + (d.n + d.k) ≤ s₀.frontier)
    (hfr_op : d.origPosBase + (d.n + d.k) ≤ s₀.frontier)
    (hfr_sr : d.sepRevPosBase + d.k ≤ s₀.frontier)
    (hfr_rs : d.revPosToStrBase + (d.n + d.k) ≤ s₀.frontier)
    (hfit_l : Fits w (d.lensBase + d.k))
    (hfit_t : Fits w (d.inTextBase + d.n))
    (hfit_ol : Fits w (d.outLensBase + d.k))
    (hfit_ot : Fits w (d.outTextBase + (d.n + d.k)))
    (hfit_op : Fits w (d.origPosBase + (d.n + d.k)))
    (hfit_sr : Fits w (d.sepRevPosBase + d.k))
    (hfit_rs : Fits w (d.revPosToStrBase + (d.n + d.k)))
    (hfit_sig : Fits w (d.sigma + d.k))
    (hfit_chars : ∀ i : Fin d.k, ∀ c ∈ S i, Fits w c) :
    let seps : Fin d.k → ℕ := fun i => d.sigma + i.val
    let S' := appendSeps S seps
    let T' := concatStrings S'
    let s' := (Memory.spec 0).clientState s₀ (appendSepsProg d)
    AppendSepsSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (appendSepsProg d)) ∧
      memoryCost (appendSepsProg d) s₀ ≤ 6 * d.k + 3 * d.n ∧
      (Memory.spec 0).clientResult s₀ (appendSepsProg d) = d.n + d.k ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.outLensBase ≤ a ∧ a < d.outLensBase + d.k) →
        ¬(d.outTextBase ≤ a ∧ a < d.outTextBase + (d.n + d.k)) →
        ¬(d.origPosBase ≤ a ∧ a < d.origPosBase + (d.n + d.k)) →
        ¬(d.sepRevPosBase ≤ a ∧ a < d.sepRevPosBase + d.k) →
        ¬(d.revPosToStrBase ≤ a ∧ a < d.revPosToStrBase + (d.n + d.k)) →
        s'.mem a = s₀.mem a) ∧
      (∀ i : Fin d.k, s'.mem (d.outLensBase + i.val) = (S' i).length) ∧
      (∀ p (hp : p < T'.length), s'.mem (d.outTextBase + p) = T'[p]) ∧
      (∀ i : Fin d.k, ∀ r ≤ (S i).length,
        s'.mem (d.origPosBase + (stringOffset S' i + r)) = stringOffset S i + r) ∧
      (∀ i : Fin d.k,
        s'.mem (d.sepRevPosBase + i.val) = T'.length - 1 - (stringOffset S' i + (S i).length)) ∧
      (∀ i : Fin d.k,
        s'.mem (d.revPosToStrBase + (T'.length - 1 - (stringOffset S' i + (S i).length))) =
          i.val) := by
  dsimp only
  set seps : Fin d.k → ℕ := fun i => d.sigma + i.val
  set S' := appendSeps S seps
  set T' := concatStrings S'
  have hT_len : (concatStrings S).length = d.n := by rw [length_concatStrings, hn]
  have hT'_len : T'.length = d.n + d.k := by rw [length_concatStrings_appendSeps, hn]
  have hcl' : (concatStrings S').length = d.n + d.k := hT'_len
  -- Prefix sum `prefLen m = ((List.finRange d.k).take m |>.flatMap S).length`
  let prefLen : ℕ → ℕ := fun m => (((List.finRange d.k).take m).flatMap S).length
  have hpref0 : prefLen 0 = 0 := by simp [prefLen]
  have hpref_k : prefLen d.k = d.n := by
    have htake : (List.finRange d.k).take d.k = List.finRange d.k :=
      List.take_of_length_le (by simp)
    rw [← hT_len, length_concatStrings, totalLen_eq_sum]
    dsimp only [prefLen]
    rw [htake, List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange d.k)]
    congr 1; ext i; simp
  have hpref_succ : ∀ (m : ℕ) (hm : m < d.k),
      prefLen (m + 1) = prefLen m + (S ⟨m, hm⟩).length := fun m hm => by
    dsimp only [prefLen]
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append,
      List.flatMap_singleton, List.length_append, List.getElem_finRange]
    simp
  have hpref_eq_off : ∀ (i : Fin d.k), prefLen i.val = stringOffset S i := fun i =>
    (stringOffset_eq_length_take S i).symm
  have hpref_le : ∀ m ≤ d.k, prefLen m ≤ d.n := fun m hm => by
    rw [← hpref_k]
    have haux : ∀ r, m + r ≤ d.k → prefLen m ≤ prefLen (m + r) := by
      intro r; induction r with
      | zero => intro _; exact le_rfl
      | succ r ih =>
        intro hr
        refine le_trans (ih (by omega)) ?_
        rw [show m + (r + 1) = (m + r) + 1 by omega, hpref_succ (m + r) (by omega)]
        omega
    simpa [Nat.add_sub_of_le hm] using haux (d.k - m) (by omega)
  -- Inner copy loop spec
  have hcopy : ∀ (i : Fin d.k) (s : Memory.State),
      s.frontier = s₀.frontier →
      (∀ p < d.n, s.mem (d.inTextBase + p) = s₀.mem (d.inTextBase + p)) →
      let pIn := stringOffset S i
      let pOut := stringOffset S' i
      let len := (S i).length
      let run : CopyStrRun := ⟨pIn, pOut, len⟩
      let s' := (Memory.spec 0).clientState s (copyStrProg (d, run))
      CopyStrProgSafe w (d, run) s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (copyStrProg (d, run))) ∧
        memoryCost (copyStrProg (d, run)) s ≤ 3 * len ∧
        s'.frontier = s₀.frontier ∧
        (∀ a, ¬(d.outTextBase + pOut ≤ a ∧ a < d.outTextBase + (pOut + len)) →
          ¬(d.origPosBase + pOut ≤ a ∧ a < d.origPosBase + (pOut + len)) →
          s'.mem a = s.mem a) ∧
        (∀ r (hr : r < len), s'.mem (d.outTextBase + (pOut + r)) = (S i)[r] ∧
          s'.mem (d.origPosBase + (pOut + r)) = pIn + r) := by
    intro i s hsfr hin_eq
    dsimp only
    set pIn := stringOffset S i
    set pOut := stringOffset S' i
    set len := (S i).length
    set run : CopyStrRun := ⟨pIn, pOut, len⟩
    have hpIn_end : pIn + len ≤ d.n := by
      have := stringOffset_add_length_le S i; omega
    have hpOut_end : pOut + len + 1 ≤ d.n + d.k := by
      have := stringOffset_add_length_le S' i
      have hlen' : (S' i).length = len + 1 := by simp [S', appendSeps_apply, len]
      omega
    let InvC : ℕ → ℕ → Memory.State → Prop := fun k r s_k =>
      k = r ∧ k ≤ len ∧ s_k.frontier = s₀.frontier ∧
      (∀ a, ¬(d.outTextBase + pOut ≤ a ∧ a < d.outTextBase + (pOut + k)) →
        ¬(d.origPosBase + pOut ≤ a ∧ a < d.origPosBase + (pOut + k)) →
        s_k.mem a = s.mem a) ∧
      (∀ j (hj : j < k) (hjl : j < (S i).length),
        s_k.mem (d.outTextBase + (pOut + j)) = (S i)[j]'hjl ∧
        s_k.mem (d.origPosBase + (pOut + j)) = pIn + j)
    have hstepC : ∀ k < len, ∀ r s_k, InvC k r s_k →
        CopyStrStepSafe w ((d, run), r) s_k ∧
        (Memory.spec w).ValidHistory s_k
          ((Memory.spec w).clientHistory s_k (copyStrStep ((d, run), r))) ∧
        memoryCost (copyStrStep ((d, run), r)) s_k ≤ 3 ∧
        InvC (k + 1) ((Memory.spec 0).clientResult s_k (copyStrStep ((d, run), r)))
          ((Memory.spec 0).clientState s_k (copyStrStep ((d, run), r))) := by
      intro k hk r s_k ⟨rfl, _, hfrk, hframek, hdonek⟩
      have hc_eq : s_k.mem (d.inTextBase + (pIn + k)) = (S i)[k]'hk := by
        rw [hframek _ (by have := hd.inT_oT; omega) (by have := hd.inT_oP; omega),
          hin_eq (pIn + k) (by omega), htext (pIn + k) (by omega)]
        exact getElem_concatStrings_at S i hk
      set c := (S i)[k]'hk
      have hst : (Memory.spec 0).clientState s_k (copyStrStep ((d, run), k)) =
          ⟨Function.update (Function.update s_k.mem (d.outTextBase + (pOut + k)) c)
            (d.origPosBase + (pOut + k)) (pIn + k), s_k.frontier⟩ := by
        unfold copyStrStep; dsimp only [run]
        rw [clientState_bind_read, hc_eq, clientState_bind_write, clientState_bind_write,
          clientState_pure]
      have hres : (Memory.spec 0).clientResult s_k (copyStrStep ((d, run), k)) = k + 1 := by
        unfold copyStrStep; dsimp only [run]
        rw [clientResult_bind_read, hc_eq, clientResult_bind_write, clientResult_bind_write,
          clientResult_pure]
      refine ⟨by dsimp only [CopyStrStepSafe, run]
                 exact ⟨hfit_t.of_le (by omega), hfit_ot.of_le (by omega), hfit_op.of_le (by omega),
                   hfit_t.of_le (by omega), hfit_ot.of_le (by omega)⟩,
        by unfold copyStrStep; dsimp only [run]
           refine validHistory_read_bind (by omega) ?_; rw [hc_eq]
           refine validHistory_write_bind (by omega) (hfit_chars i c (List.getElem_mem hk)) ?_
           exact validHistory_write_bind (by dsimp only; omega) (hfit_t.of_le (by omega))
             (validHistory_pure w _ _),
        by unfold copyStrStep; dsimp only [run]
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hc_eq,
             memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
             memoryCost_write, memoryCost_pure],
        by rw [hst, hres]
           refine ⟨rfl, by omega, hfrk, fun a ha1 ha2 => ?_, fun j hj hjl => ?_⟩
           · dsimp only
             rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
             exact hframek a (by omega) (by omega)
           · dsimp only
             rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
             · rw [Function.update_of_ne (by have := hd.oT_oP; omega),
                 Function.update_of_ne (by omega)]
               have hd' := hdonek j hlt hjl
               refine ⟨hd'.1, ?_⟩
               rw [Function.update_of_ne (by omega),
                 Function.update_of_ne (by have := hd.oT_oP; omega)]
               exact hd'.2
             · exact ⟨by rw [Function.update_of_ne (by have := hd.oT_oP; omega),
                   Function.update_self], by rw [Function.update_self]⟩⟩
    have hloopC : ∀ m k, k + m ≤ len → ∀ r s_k, InvC k r s_k →
        iterationSafe copyStrStep CopyStrStepSafe w (d, run) m r s_k ∧
        (Memory.spec w).ValidHistory s_k
          ((Memory.spec w).clientHistory s_k (iterate copyStrStep (d, run) m r)) ∧
        memoryCost (iterate copyStrStep (d, run) m r) s_k ≤ 3 * m ∧
        InvC (k + m) ((Memory.spec 0).clientResult s_k (iterate copyStrStep (d, run) m r))
          ((Memory.spec 0).clientState s_k (iterate copyStrStep (d, run) m r)) := by
      intro m; induction m with
      | zero =>
        intro k _ r s_k hi
        exact ⟨trivial, validHistory_pure w _ _, by dsimp only [iterate]; rw [memoryCost_pure],
          by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]; exact hi⟩
      | succ m ih =>
        intro k hkm r s_k hi
        obtain ⟨hs1, hv1, hc1, hi1⟩ := hstepC k (by omega) r s_k hi
        obtain ⟨hs2, hv2, hc2, hi2⟩ := ih (k + 1) (by omega) _ _ hi1
        refine ⟨⟨hs1, hs2⟩, by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
          by dsimp only [iterate]; rw [memoryCost_bind']; omega,
          by dsimp only [iterate]; rw [clientResult_bind, clientState_bind,
               show k + (m + 1) = k + 1 + m by omega]; exact hi2⟩
    obtain ⟨hsf, hv, hmc, _, _, hfr', hframe', hdone'⟩ :=
      hloopC len 0 (by omega) 0 s ⟨rfl, Nat.zero_le _, hsfr, fun _ _ _ => rfl,
        fun _ h _ => absurd h (Nat.not_lt_zero _)⟩
    rw [Nat.zero_add] at hframe' hdone'
    exact ⟨hsf, hv, hmc, hfr', hframe', fun r hr => hdone' r hr hr⟩
  -- Outer loop invariant
  let InvO : ℕ → AppendSepsState → Memory.State → Prop := fun k st s =>
    st.i = k ∧ k ≤ d.k ∧ st.pIn = prefLen k ∧ st.pOut = prefLen k + k ∧
    s.frontier = s₀.frontier ∧
    (∀ a, ¬(d.outLensBase ≤ a ∧ a < d.outLensBase + d.k) →
      ¬(d.outTextBase ≤ a ∧ a < d.outTextBase + (d.n + d.k)) →
      ¬(d.origPosBase ≤ a ∧ a < d.origPosBase + (d.n + d.k)) →
      ¬(d.sepRevPosBase ≤ a ∧ a < d.sepRevPosBase + d.k) →
      ¬(d.revPosToStrBase ≤ a ∧ a < d.revPosToStrBase + (d.n + d.k)) →
      s.mem a = s₀.mem a) ∧
    (∀ i : Fin d.k, i.val < k → s.mem (d.outLensBase + i.val) = (S' i).length) ∧
    (∀ i : Fin d.k, i.val < k → ∀ r (hr : r < (S' i).length),
      s.mem (d.outTextBase + (stringOffset S' i + r)) = (S' i)[r]) ∧
    (∀ i : Fin d.k, i.val < k → ∀ r ≤ (S i).length,
      s.mem (d.origPosBase + (stringOffset S' i + r)) = stringOffset S i + r) ∧
    (∀ i : Fin d.k, i.val < k →
      s.mem (d.sepRevPosBase + i.val) = T'.length - 1 - (stringOffset S' i + (S i).length)) ∧
    (∀ i : Fin d.k, i.val < k →
      s.mem (d.revPosToStrBase + (T'.length - 1 - (stringOffset S' i + (S i).length))) = i.val)
  have hstepO : ∀ k (hk : k < d.k), ∀ st s, InvO k st s →
      AppendSepsStepSafe w (d, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (appendSepsStep (d, st))) ∧
      memoryCost (appendSepsStep (d, st)) s ≤ 6 + 3 * (S ⟨k, hk⟩).length ∧
      InvO (k + 1) ((Memory.spec 0).clientResult s (appendSepsStep (d, st)))
        ((Memory.spec 0).clientState s (appendSepsStep (d, st))) := by
    intro k hk st s ⟨hi_eq, _, hpIn_eq, hpOut_eq, hsfr, hframe, hoL, hoT, hoP, hsR, hrS⟩
    let i : Fin d.k := ⟨k, hk⟩
    have hlen_m : s.mem (d.lensBase + st.i) = (S i).length := by
      rw [hi_eq, hframe _ (by have := hd.inL_oL; omega) (by have := hd.inL_oT; omega)
        (by have := hd.inL_oP; omega) (by have := hd.inL_sR; omega) (by have := hd.inL_rS; omega)]
      exact hlens i
    have hpIn_off : st.pIn = stringOffset S i := by rw [hpIn_eq, hpref_eq_off i]
    have hpOut_off : st.pOut = stringOffset S' i := by
      rw [hpOut_eq, hpref_eq_off i, stringOffset_appendSeps]
    set len := (S i).length
    have hSi'_len : (S' i).length = len + 1 := by simp [S', appendSeps_apply, len]
    have hpIn_end : stringOffset S i + len ≤ d.n := by
      have := stringOffset_add_length_le S i; omega
    have hoff_end : stringOffset S' i + len + 1 ≤ d.n + d.k := by
      have := stringOffset_add_length_le S' i; omega
    let s1 : Memory.State := ⟨Function.update s.mem (d.outLensBase + k) (len + 1), s.frontier⟩
    have hs1_in : ∀ p < d.n, s1.mem (d.inTextBase + p) = s₀.mem (d.inTextBase + p) := fun p hp => by
      dsimp only [s1]; rw [Function.update_of_ne (by have := hd.inT_oL; omega)]
      exact hframe _ (by have := hd.inT_oL; omega) (by have := hd.inT_oT; omega)
        (by have := hd.inT_oP; omega) (by have := hd.inT_sR; omega) (by have := hd.inT_rS; omega)
    obtain ⟨hsfC, hvC, hmcC, hfrC, hframeC, hdoneC⟩ := hcopy i s1 hsfr hs1_in
    set run : CopyStrRun := ⟨stringOffset S i, stringOffset S' i, len⟩
    set s2 := (Memory.spec 0).clientState s1 (copyStrProg (d, run)) with hs2_def
    set revPos := d.n + d.k - 1 - (stringOffset S' i + len)
    have hrev_lt : revPos < d.n + d.k := by omega
    have hst : (Memory.spec 0).clientState s (appendSepsStep (d, st)) =
        ⟨Function.update (Function.update (Function.update (Function.update s2.mem
          (d.outTextBase + (stringOffset S' i + len)) (d.sigma + k))
          (d.origPosBase + (stringOffset S' i + len)) (stringOffset S i + len))
          (d.sepRevPosBase + k) revPos)
          (d.revPosToStrBase + revPos) k, s2.frontier⟩ := by
      unfold appendSepsStep; dsimp only
      rw [clientState_bind_read, hlen_m, hi_eq, clientState_bind_write]
      change (Memory.spec 0).clientState s1 _ = _
      rw [hpIn_off, hpOut_off, clientState_bind, ← hs2_def, clientState_bind_write,
        clientState_bind_write, clientState_bind_write, clientState_bind_write, clientState_pure]
    have hres : (Memory.spec 0).clientResult s (appendSepsStep (d, st)) =
        ⟨k + 1, stringOffset S i + len, stringOffset S' i + len + 1⟩ := by
      unfold appendSepsStep; dsimp only
      rw [clientResult_bind_read, hlen_m, hi_eq, clientResult_bind_write]
      change (Memory.spec 0).clientResult s1 _ = _
      rw [hpIn_off, hpOut_off, clientResult_bind, ← hs2_def, clientResult_bind_write,
        clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_pure]
    have hsep_off_lt : ∀ j : Fin d.k, j.val < k →
        stringOffset S' j + (S' j).length ≤ stringOffset S' i := fun j hj => by
      have h1 := stringOffset_eq_length_take S' j
      have h2 := stringOffset_eq_length_take S' i
      have hsub : (List.finRange d.k).take i.val =
          (List.finRange d.k).take j.val ++ [j] ++
          ((List.finRange d.k).drop (j.val + 1)).take (i.val - (j.val + 1)) := by
        have hlt1 : j.val < d.k := j.isLt
        have hlt2 : j.val + 1 ≤ i.val := by dsimp only [i]; omega
        rw [List.append_assoc, List.singleton_append]
        have hsplit : (List.finRange d.k).take i.val =
            ((List.finRange d.k).take i.val).take j.val ++
            ((List.finRange d.k).take i.val).drop j.val := (List.take_append_drop _ _).symm
        rw [hsplit, List.take_take, Nat.min_eq_left (by omega)]
        congr 1
        rw [List.drop_take, show i.val - j.val = (i.val - (j.val + 1)) + 1 by omega,
          List.drop_eq_getElem_cons (by simp), List.take_succ_cons, List.getElem_finRange]
        simp
      rw [h2, hsub, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        List.length_append, List.length_append, ← h1]
      omega
    have hmem_s2_ne : ∀ a, ¬(d.outLensBase + k = a) →
        ¬(d.outTextBase + stringOffset S' i ≤ a ∧ a < d.outTextBase + (stringOffset S' i + len)) →
        ¬(d.origPosBase + stringOffset S' i ≤ a ∧ a < d.origPosBase + (stringOffset S' i + len)) →
        s2.mem a = s.mem a := fun a hne h1 h2 => by
      rw [hframeC a h1 h2]; dsimp only [s1]; rw [Function.update_of_ne (Ne.symm hne)]
    refine ⟨by dsimp only [AppendSepsStepSafe]; rw [hlen_m, hi_eq, hpIn_off, hpOut_off]
               exact ⟨by omega, by omega, hfit_ot.of_le (by omega), hfit_l.of_le (by omega),
                 hfit_ol.of_le (by omega), hfit_ot.of_le (by omega), hfit_ot.of_le (by omega),
                 hfit_sig.of_le (by omega), hfit_op.of_le (by omega), hfit_t.of_le (by omega),
                 hfit_sr.of_le (by omega), hfit_rs.of_le (by omega), hfit_l.of_le (by omega),
                 hfit_ot.of_le (by omega), hsfC⟩,
      by unfold appendSepsStep; dsimp only
         refine validHistory_read_bind (by omega) ?_; rw [hlen_m, hi_eq]
         refine validHistory_write_bind (by omega) (hfit_ot.of_le (by omega)) ?_
         change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 _)
         rw [hpIn_off, hpOut_off]
         refine validHistory_bind_step hvC ?_; rw [← hs2_def]
         refine validHistory_write_bind (by omega) (hfit_sig.of_le (by omega)) ?_
         refine validHistory_write_bind (by dsimp only; omega) (hfit_t.of_le (by omega)) ?_
         refine validHistory_write_bind (by dsimp only; omega) (hfit_ot.of_le (by omega)) ?_
         exact validHistory_write_bind (by dsimp only; omega) (hfit_l.of_le (by omega))
           (validHistory_pure w _ _),
      by unfold appendSepsStep; dsimp only
         rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlen_m, hi_eq,
           memoryCost_bind', memoryCost_write, clientState_write]
         change 1 + (1 + memoryCost _ s1) ≤ _
         rw [hpIn_off, hpOut_off, memoryCost_bind', ← hs2_def,
           memoryCost_bind', memoryCost_write, clientState_write,
           memoryCost_bind', memoryCost_write, clientState_write,
           memoryCost_bind', memoryCost_write, clientState_write,
           memoryCost_bind', memoryCost_write, memoryCost_pure]
         change 1 + (1 + (memoryCost (copyStrProg (d, run)) s1 +
           (1 + (1 + (1 + (1 + 0)))))) ≤ _
         change memoryCost (copyStrProg (d, run)) s1 ≤ 3 * len at hmcC
         dsimp only [len, i] at hmcC ⊢; omega,
      by rw [hst, hres]
         refine ⟨rfl, by omega, by dsimp only; rw [hpref_succ k hk, ← hpref_eq_off i],
           by dsimp only; rw [hpref_succ k hk, stringOffset_appendSeps, ← hpref_eq_off i]
              dsimp only [len, i]; omega,
           hfrC, fun a h1 h2 h3 h4 h5 => ?_, fun j hj => ?_, fun j hj r hr => ?_,
           fun j hj r hr => ?_, fun j hj => ?_, fun j hj => ?_⟩
         · dsimp only
           rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
           exact (hmem_s2_ne a (by omega) (by omega) (by omega)).trans (hframe a h1 h2 h3 h4 h5)
         · dsimp only
           rw [Function.update_of_ne (by have := hd.oL_rS; omega),
             Function.update_of_ne (by have := hd.oL_sR; omega),
             Function.update_of_ne (by have := hd.oL_oP; omega),
             Function.update_of_ne (by have := hd.oL_oT; omega)]
           rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
           · rw [hmem_s2_ne _ (by omega) (by have := hd.oL_oT; omega) (by have := hd.oL_oP; omega)]
             exact hoL j hlt
           · rw [hframeC _ (by have := hd.oL_oT; omega) (by have := hd.oL_oP; omega)]
             dsimp only [s1]; rw [heq, Function.update_self]
             have hji : j = i := Fin.ext heq; rw [hji, hSi'_len]
         · dsimp only
           have hlt_end : stringOffset S' j + r < d.n + d.k := by
             have := stringOffset_add_length_le S' j; omega
           rw [Function.update_of_ne (by have := hd.oT_rS; omega),
             Function.update_of_ne (by have := hd.oT_sR; omega),
             Function.update_of_ne (by have := hd.oT_oP; omega)]
           rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
           · have hlt_off := hsep_off_lt j hlt
             rw [Function.update_of_ne (by omega),
               hmem_s2_ne _ (by have := hd.oL_oT; omega) (by omega) (by have := hd.oT_oP; omega)]
             exact hoT j hlt r hr
           · have hji : j = i := Fin.ext heq; subst hji
             by_cases hr_lt : r < len
             · rw [Function.update_of_ne (by omega), (hdoneC r hr_lt).1]
               simp only [S', appendSeps_apply]; rw [List.getElem_append_left hr_lt]
             · have hreq : r = len := by omega
               subst hreq; rw [Function.update_self]
               simp [S', appendSeps_apply, seps, i, len]
         · dsimp only
           have hlt_end : stringOffset S' j + r < d.n + d.k := by
             have := stringOffset_add_length_le S' j
             have hlenj : (S' j).length = (S j).length + 1 := by simp [S', appendSeps_apply]
             omega
           rw [Function.update_of_ne (by have := hd.oP_rS; omega),
             Function.update_of_ne (by have := hd.oP_sR; omega)]
           rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
           · have hlt_off := hsep_off_lt j hlt
             have hlenj : (S' j).length = (S j).length + 1 := by simp [S', appendSeps_apply]
             rw [Function.update_of_ne (by omega),
               Function.update_of_ne (by have := hd.oT_oP; omega),
               hmem_s2_ne _ (by have := hd.oL_oP; omega) (by have := hd.oT_oP; omega) (by omega)]
             exact hoP j hlt r hr
           · have hji : j = i := Fin.ext heq; subst hji
             by_cases hr_lt : r < len
             · rw [Function.update_of_ne (by omega),
                 Function.update_of_ne (by have := hd.oT_oP; omega)]
               exact (hdoneC r hr_lt).2
             · have hreq : r = len := by omega
               subst hreq; rw [Function.update_self]
         · dsimp only
           rw [Function.update_of_ne (by have := hd.sR_rS; omega)]
           rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
           · rw [Function.update_of_ne (by omega),
               Function.update_of_ne (by have := hd.oP_sR; omega),
               Function.update_of_ne (by have := hd.oT_sR; omega),
               hmem_s2_ne _ (by have := hd.oL_sR; omega) (by have := hd.oT_sR; omega)
                 (by have := hd.oP_sR; omega)]
             exact hsR j hlt
           · have hji : j = i := Fin.ext heq; subst hji
             rw [Function.update_self]; dsimp only [revPos, len, i]; omega
         · dsimp only
           have hlenj : (S' j).length = (S j).length + 1 := by simp [S', appendSeps_apply]
           have hlt_j : stringOffset S' j + (S j).length < d.n + d.k := by
             have := stringOffset_add_length_le S' j; omega
           rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
           · have hlt_off := hsep_off_lt j hlt
             rw [Function.update_of_ne (by omega),
               Function.update_of_ne (by have := hd.sR_rS; omega),
               Function.update_of_ne (by have := hd.oP_rS; omega),
               Function.update_of_ne (by have := hd.oT_rS; omega),
               hmem_s2_ne _ (by have := hd.oL_rS; omega) (by have := hd.oT_rS; omega)
                 (by have := hd.oP_rS; omega)]
             exact hrS j hlt
           · have hji : j = i := Fin.ext heq; subst hji
             have hrev_eq : T'.length - 1 - (stringOffset S' i + (S i).length) = revPos := by
               dsimp only [revPos, len]; omega
             rw [hrev_eq, Function.update_self]⟩
  have hloopO : ∀ m k, k + m ≤ d.k → ∀ st s, InvO k st s →
      iterationSafe appendSepsStep AppendSepsStepSafe w d m st s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate appendSepsStep d m st)) ∧
      memoryCost (iterate appendSepsStep d m st) s ≤ 6 * m + 3 * (prefLen (k + m) - prefLen k) ∧
      InvO (k + m) ((Memory.spec 0).clientResult s (iterate appendSepsStep d m st))
        ((Memory.spec 0).clientState s (iterate appendSepsStep d m st)) := by
    intro m; induction m with
    | zero =>
      intro k _ st s hi
      exact ⟨trivial, validHistory_pure w _ _, by dsimp only [iterate]; rw [memoryCost_pure]; omega,
        by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]; exact hi⟩
    | succ m ih =>
      intro k hkm st s hi
      obtain ⟨hs1, hv1, hc1, hi1⟩ := hstepO k (by omega) st s hi
      obtain ⟨hs2, hv2, hc2, hi2⟩ := ih (k + 1) (by omega) _ _ hi1
      have hps := hpref_succ k (by omega)
      have hmono : prefLen (k + 1) ≤ prefLen (k + 1 + m) := by
        have haux : ∀ r, (k + 1) + r ≤ d.k → prefLen (k + 1) ≤ prefLen ((k + 1) + r) := by
          intro r; induction r with
          | zero => intro _; exact le_rfl
          | succ r ihr =>
            intro hr
            refine le_trans (ihr (by omega)) ?_
            rw [show k + 1 + (r + 1) = (k + 1 + r) + 1 by omega, hpref_succ (k + 1 + r) (by omega)]
            omega
        exact haux m (by omega)
      refine ⟨⟨hs1, hs2⟩, by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
        by dsimp only [iterate]; rw [memoryCost_bind']
           rw [show k + (m + 1) = k + 1 + m by omega]; omega,
        by dsimp only [iterate]; rw [clientResult_bind, clientState_bind,
             show k + (m + 1) = k + 1 + m by omega]; exact hi2⟩
  obtain ⟨hsf, hv, hmc, _, _, _, hpOut_e, hfr_e, hframe_e, hoL_e, hoT_e, hoP_e, hsR_e, hrS_e⟩ :=
    hloopO d.k 0 (by omega) ⟨0, 0, 0⟩ s₀
      ⟨rfl, Nat.zero_le _, by simp [hpref0], by simp [hpref0], rfl, fun _ _ _ _ _ _ => rfl,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rw [Nat.zero_add, hpref0, hpref_k, Nat.sub_zero] at hmc
  rw [Nat.zero_add, hpref_k] at hpOut_e
  rw [Nat.zero_add] at hoL_e hoT_e hoP_e hsR_e hrS_e
  have hst_all : (Memory.spec 0).clientState s₀ (appendSepsProg d) =
      (Memory.spec 0).clientState s₀ (iterate appendSepsStep d d.k ⟨0, 0, 0⟩) := by
    unfold appendSepsProg; rw [clientState_bind, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (appendSepsProg d) =
      ((Memory.spec 0).clientResult s₀ (iterate appendSepsStep d d.k ⟨0, 0, 0⟩)).pOut := by
    unfold appendSepsProg; rw [clientResult_bind, clientResult_pure]
  refine ⟨hsf,
    by unfold appendSepsProg; exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold appendSepsProg; rw [memoryCost_bind', memoryCost_pure]; omega,
    by rw [hres_all, hpOut_e], by rw [hst_all, hfr_e],
    fun a h1 h2 h3 h4 h5 => by rw [hst_all]; exact hframe_e a h1 h2 h3 h4 h5,
    fun i => by rw [hst_all]; exact hoL_e i i.isLt,
    fun p hp => by
      obtain ⟨⟨i, r⟩, ⟨hr, hsum⟩, _⟩ := concatStrings_locate S' hp
      dsimp only at hr hsum
      have hval : T'[p]'hp = (S' i)[r]'hr := by
        convert getElem_concatStrings_at S' i hr using 2; exact hsum.symm
      rw [hst_all, hval, ← hsum, hoT_e i i.isLt r hr],
    fun i r hr => by rw [hst_all]; exact hoP_e i i.isLt r hr,
    fun i => by rw [hst_all]; exact hsR_e i i.isLt,
    fun i => by rw [hst_all]; exact hrS_e i i.isLt⟩

end

end Papers.arxiv_2307_01967
