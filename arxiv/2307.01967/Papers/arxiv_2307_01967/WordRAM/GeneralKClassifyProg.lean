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
public import Papers.arxiv_2307_01967.WordRAM.GeneralKBitOps
public import Papers.arxiv_2307_01967.WordRAM.TwoStringPreProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize

/-!
# Word-Level Classification of Bit-Packed DAWG Presence Masks (`classifyMaskProg`)

Provides the certified `O(V * ⌈k / log n'⌉)` Word-RAM kernel `classifyMaskProg` mapping each
vertex's `W`-word bit-packed presence mask into `(0, 1, 2, 3)` matching `oneZeroNodeClass`
(for `z = 1` zero bit) and `cls[v] = 3 ↔ ∀ i, shortestNodeStr v <:+: S i` (for `B = 1^k`),
enabling direct reuse of the linear-time `runB11Pipeline` and `runB10Pipeline` MAW emitters
(`main.tex:796-863`).

## Main definitions

* `Papers.arxiv_2307_01967.ClassifyMaskArgs`, `ClassifyMaskDisjoint`, `classifyMaskProg`,
  `ClassifyMaskSafe`.

## Main results

* `Papers.arxiv_2307_01967.classifyMaskProg_realizes`, `classifyMaskProg_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

public section

/-! ### Part 5: `classifyMaskProg` — `O(V * W)` word-level classification into `{0, 1, 2, 3}` -/

/-- Nine-word descriptor for `classifyMaskProg`. -/
structure ClassifyMaskArgs where
  /-- Base of `reach[0..V)`. -/
  reachBase : ℕ
  /-- Base of `sepFlag[0..V)`. -/
  sepFlagBase : ℕ
  /-- Base of packed bitmask table `mask[0..V*W)`. -/
  maskBase : ℕ
  /-- Base of output class array `cls[0..V)`. -/
  clsBase : ℕ
  /-- Number of vertices `V`. -/
  V : ℕ
  /-- Number of packed words per vertex `W`. -/
  W : ℕ
  /-- Bits packed per machine word `ω ≥ 1`. -/
  omegaVal : ℕ
  /-- Number of strings `k`. -/
  k : ℕ
  /-- Target zero index `i₀ < k` (used for `z = 1`; arbitrary `< k` for `B = 1^k`). -/
  i0 : ℕ

/-- Faithful nine-word encoding of `ClassifyMaskArgs`. -/
word_enc_structure encClassifyMaskArgs : ClassifyMaskArgs where
  reachBase : wordWords, sepFlagBase : wordWords, maskBase : wordWords, clsBase : wordWords,
  V : wordWords, W : wordWords, omegaVal : wordWords, k : wordWords, i0 : wordWords

/-- Registered `WordEncoding` for `ClassifyMaskArgs`. -/
instance : WordEncoding ClassifyMaskArgs := ⟨9, encClassifyMaskArgs⟩

/-- Disjointness of writable `clsBase[0..V)` from the three read-only arrays. -/
structure ClassifyMaskDisjoint (d : ClassifyMaskArgs) : Prop where
  /-- `reach` disjoint from `cls`. -/
  rc : d.reachBase + d.V ≤ d.clsBase ∨ d.clsBase + d.V ≤ d.reachBase
  /-- `sepFlag` disjoint from `cls`. -/
  sc : d.sepFlagBase + d.V ≤ d.clsBase ∨ d.clsBase + d.V ≤ d.sepFlagBase
  /-- `mask` disjoint from `cls`. -/
  mc : d.maskBase + d.V * d.W ≤ d.clsBase ∨ d.clsBase + d.V ≤ d.maskBase

end

private structure ClsWordArgs where
  rowBase : ℕ
  omegaVal : ℕ
  k : ℕ
  j0 : ℕ
  bit0 : ℕ

private word_enc_structure encClsWordArgs : ClsWordArgs where
  rowBase : wordWords, omegaVal : wordWords, k : wordWords, j0 : wordWords, bit0 : wordWords

private instance : WordEncoding ClsWordArgs := ⟨5, encClsWordArgs⟩

private structure ClsWordState where
  j : ℕ
  allFull : ℕ
  allEx : ℕ
  only0 : ℕ

private word_enc_structure encClsWordState : ClsWordState where
  j : wordWords, allFull : wordWords, allEx : wordWords, only0 : wordWords

private instance : WordEncoding ClsWordState := ⟨4, encClsWordState⟩

private def clsWordStep (x : ClsWordArgs × ClsWordState) : Memory.Prog ClsWordState := do
  let a := x.1
  let st := x.2
  let val ← Memory.read (a.rowBase + st.j)
  let bits := if (st.j + 1) * a.omegaVal ≤ a.k then a.omegaVal else a.k - st.j * a.omegaVal
  let fm := (1 <<< bits) - 1
  let af' := if st.allFull = 1 then (if val = fm then 1 else 0) else 0
  let exTarget := if st.j = a.j0 then fm - a.bit0 else fm
  let ae' := if st.allEx = 1 then (if val = exTarget then 1 else 0) else 0
  let o0Target := if st.j = a.j0 then a.bit0 else 0
  let o0' := if st.only0 = 1 then (if val = o0Target then 1 else 0) else 0
  pure ⟨st.j + 1, af', ae', o0'⟩

private abbrev ClsWordStepSafe (w : ℕ) (x : ClsWordArgs × ClsWordState)
    (_ : Memory.State) : Prop :=
  let a := x.1
  let st := x.2
  let bits := if (st.j + 1) * a.omegaVal ≤ a.k then a.omegaVal else a.k - st.j * a.omegaVal
  Fits w 1 ∧ Fits w (a.rowBase + st.j) ∧ Fits w ((st.j + 1) * a.omegaVal) ∧
    st.j * a.omegaVal ≤ a.k ∧ 1 ≤ 1 <<< bits ∧ Fits w (1 <<< bits) ∧
    (st.j = a.j0 → a.bit0 ≤ (1 <<< bits) - 1) ∧ Fits w (st.j + 1)

private theorem clsWordStep_realizes :
    Realizes .exact clsWordStep (appendWords encClsWordArgs encClsWordState) encClsWordState
      ClsWordStepSafe (fun _ _ => 0) := by
  unfold clsWordStep
  realize
  all_goals
    rcases h with ⟨h1, hrb, hmul, hle, h1sh, hsh, hbit0, hj1⟩
    split_ifs at h1sh hsh hbit0 <;> omega

private theorem one_le_memoryCost_clsWordStep (x : ClsWordArgs × ClsWordState)
    (s : Memory.State) : 1 ≤ memoryCost (clsWordStep x) s := by
  unfold clsWordStep; rw [memoryCost_bind', memoryCost_read]; omega

private def clsWordLoop (x : ClsWordArgs × ℕ) : Memory.Prog ℕ := do
  let st ← iterate clsWordStep x.1 x.2 ⟨0, 1, 1, 1⟩
  if st.allFull = 1 then pure 3
  else if st.allEx = 1 then pure 1
  else if st.only0 = 1 then pure 2
  else pure 0

private def ClsWordLoopSafe (w : ℕ) (x : ClsWordArgs × ℕ) (s : Memory.State) : Prop :=
  Fits w 3 ∧ iterationSafe clsWordStep ClsWordStepSafe w x.1 x.2 ⟨0, 1, 1, 1⟩ s

private theorem clsWordLoop_realizes :
    Realizes .exact clsWordLoop (appendWords encClsWordArgs wordWords) wordWords ClsWordLoopSafe
      (fun _ _ => 0) := by
  have hraw : Realizes .exact clsWordLoop (appendWords encClsWordArgs wordWords) wordWords
      ClsWordLoopSafe
      (fun x s => iterationWork (fun p : (ClsWordArgs × ℕ) × ClsWordState =>
        clsWordStep (p.1.1, p.2)) (fun _ _ => 0) x x.2 ⟨0, 1, 1, 1⟩ s) := by
    unfold clsWordLoop
    realize [clsWordStep_realizes]
    all_goals
      rcases h with ⟨h3, hit⟩
      first | exact h3 | exact h3.of_le (by omega) | exact iterationSafe_fst_gk _ _ hit
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := iterationWork_zero_le
    (fun p : (ClsWordArgs × ℕ) × ClsWordState => clsWordStep (p.1.1, p.2))
    (fun p s => one_le_memoryCost_clsWordStep (p.1.1, p.2) s) x x.2 ⟨0, 1, 1, 1⟩ s
  rw [memoryCost_iterate_fst_gk] at hw
  unfold clsWordLoop
  rw [memoryCost_bind']
  split_ifs <;> (rw [memoryCost_pure]; omega)

private def classifyOuterStep (x : ClassifyMaskArgs × ℕ) : Memory.Prog ℕ := do
  let d := x.1
  let v := x.2
  let r ← Memory.read (d.reachBase + v)
  let sf ← Memory.read (d.sepFlagBase + v)
  if r = 0 then
    Memory.write (d.clsBase + v) 0
    pure (v + 1)
  else if sf = 0 then
    let j0 := d.i0 / d.omegaVal
    let bit0 := 1 <<< (d.i0 % d.omegaVal)
    let code ← clsWordLoop (⟨d.maskBase + v * d.W, d.omegaVal, d.k, j0, bit0⟩, d.W)
    Memory.write (d.clsBase + v) code
    pure (v + 1)
  else
    Memory.write (d.clsBase + v) 0
    pure (v + 1)

private def ClassifyOuterStepSafe (w : ℕ) (x : ClassifyMaskArgs × ℕ) (s : Memory.State) : Prop :=
  let d := x.1
  let v := x.2
  let r := s.mem (d.reachBase + v)
  let sf := s.mem (d.sepFlagBase + v)
  let j0 := d.i0 / d.omegaVal
  let bit0 := 1 <<< (d.i0 % d.omegaVal)
  d.omegaVal ≠ 0 ∧ Fits w 3 ∧ Fits w (d.reachBase + v) ∧ Fits w (d.sepFlagBase + v) ∧
    Fits w (d.clsBase + v) ∧ Fits w (v + 1) ∧ Fits w (d.maskBase + v * d.W) ∧ Fits w bit0 ∧
    (r ≠ 0 → sf = 0 →
      ClsWordLoopSafe w (⟨d.maskBase + v * d.W, d.omegaVal, d.k, j0, bit0⟩, d.W) s)

private theorem classifyOuterStep_realizes :
    Realizes .exact classifyOuterStep (appendWords encClassifyMaskArgs wordWords) wordWords
      ClassifyOuterStepSafe (fun _ _ => 0) := by
  unfold classifyOuterStep
  realize [clsWordLoop_realizes]
  all_goals
    rcases h with ⟨hom, h3, hr, hsf, hc, hv1, hmk, hbit, hloop⟩
    first
      | exact hom | exact hr | exact hsf | exact hc | exact hv1 | exact hmk | exact hbit
      | exact hloop (by assumption) (by assumption)

private theorem one_le_memoryCost_classifyOuterStep (x : ClassifyMaskArgs × ℕ)
    (s : Memory.State) : 1 ≤ memoryCost (classifyOuterStep x) s := by
  unfold classifyOuterStep; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- `O(V * W)` Word-RAM kernel classifying each DAWG vertex's `W`-word bitmask into `{0, 1, 2, 3}`,
matching `oneZeroNodeClass S i₀` (and `= 3 ↔ ∀ i, w <:+: S i`) on reachable vertices and `0` on
unreachable/separator vertices. -/
def classifyMaskProg (d : ClassifyMaskArgs) : Memory.Prog ℕ :=
  iterate classifyOuterStep d d.V 0

/-- Safety precondition for `classifyMaskProg`. -/
def ClassifyMaskSafe (w : ℕ) (d : ClassifyMaskArgs) (s : Memory.State) : Prop :=
  iterationSafe classifyOuterStep ClassifyOuterStepSafe w d d.V 0 s

/-- `realize` certificate for `classifyMaskProg` (`Realizes .exact`, zero local work). -/
theorem classifyMaskProg_realizes :
    Realizes .exact classifyMaskProg encClassifyMaskArgs wordWords ClassifyMaskSafe
      (fun _ _ => 0) := by
  have hraw : Realizes .exact classifyMaskProg encClassifyMaskArgs wordWords ClassifyMaskSafe
      (fun d s => iterationWork classifyOuterStep (fun _ _ => 0) d d.V 0 s) := by
    unfold classifyMaskProg
    realize [classifyOuterStep_realizes]
    exact h
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le classifyOuterStep one_le_memoryCost_classifyOuterStep d d.V 0 s
  unfold classifyMaskProg; omega

/-- **Complete `O(V * W)` Specification of `classifyMaskProg`**:
Classifies every vertex `v < V` in `≤ V * (3 + W)` memory ops without changing `frontier`,
producing `cls[v] = 0` on unreachable/separator vertices and exact `oneZeroNodeClass` / `allOnes`
codes on all reachable non-separator vertices. -/
theorem classifyMaskProg_spec {w σ : ℕ} (d : ClassifyMaskArgs) [Nonempty (Fin d.k)]
    {S : Fin d.k → List ℕ} {seps : Fin d.k → ℕ} {s₀ : Memory.State}
    (hchar : ∀ i, ∀ c ∈ S i, c < σ) (hsep_ge : ∀ i, σ ≤ seps i)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    (hd : ClassifyMaskDisjoint d)
    (hom_pos : 1 ≤ d.omegaVal) (hW_eq : d.W = (d.k + d.omegaVal - 1) / d.omegaVal)
    (hi0_lt : d.i0 < d.k)
    (hreach_mem : ∀ v < d.V,
      (s₀.mem (d.reachBase + v) = 1 ↔
        dawgReachable (concatStrings (appendSeps S seps)).reverse
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
          (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (buildLCPTree (concatStrings (appendSeps S seps)).length
              (suffixArray (concatStrings (appendSeps S seps)).reverse)
              (lcpArray (concatStrings (appendSeps S seps)).reverse
                (suffixArray (concatStrings (appendSeps S seps)).reverse)))) v) ∧
      (s₀.mem (d.reachBase + v) = 0 ∨ s₀.mem (d.reachBase + v) = 1))
    (hsep_mem : ∀ v < d.V, s₀.mem (d.sepFlagBase + v) =
      if isSepNodeBool (concatStrings (appendSeps S seps)).reverse
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps v then 1 else 0)
    (hmask_bd : ∀ v < d.V, ∀ j < d.W,
      s₀.mem (d.maskBase + v * d.W + j) < 2 ^ bitsInWord d.k d.omegaVal j)
    (hmask_bit : ∀ v < d.V,
      dawgReachable (concatStrings (appendSeps S seps)).reverse
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
        (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse)))) v →
      ∀ i : Fin d.k,
        (s₀.mem (d.maskBase + v * d.W + i.val / d.omegaVal)).testBit (i.val % d.omegaVal) = true ↔
          shortestNodeStr (concatStrings (appendSeps S seps)).reverse
            (buildLCPTree (concatStrings (appendSeps S seps)).length
              (suffixArray (concatStrings (appendSeps S seps)).reverse)
              (lcpArray (concatStrings (appendSeps S seps)).reverse
                (suffixArray (concatStrings (appendSeps S seps)).reverse))) v <:+:
            appendSeps S seps i)
    (hfr_r : d.reachBase + d.V ≤ s₀.frontier) (hfr_sf : d.sepFlagBase + d.V ≤ s₀.frontier)
    (hfr_mk : d.maskBase + d.V * d.W ≤ s₀.frontier) (hfr_c : d.clsBase + d.V ≤ s₀.frontier)
    (hfit_r : Fits w (d.reachBase + d.V)) (hfit_sf : Fits w (d.sepFlagBase + d.V))
    (hfit_mk : Fits w (d.maskBase + d.V * d.W)) (hfit_c : Fits w (d.clsBase + d.V))
    (hfit_kw : Fits w (d.W * d.omegaVal)) (hfit_om : Fits w (2 ^ d.omegaVal))
    (hfit3 : Fits w 3) :
    let S' := appendSeps S seps
    let T' := concatStrings S'
    let sa := suffixArray T'.reverse
    let t := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
    let raw := rawDawgEdges T'.reverse sa t
    let s' := (Memory.spec 0).clientState s₀ (classifyMaskProg d)
    ClassifyMaskSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (classifyMaskProg d)) ∧
      memoryCost (classifyMaskProg d) s₀ ≤ d.V * (3 + d.W) ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.clsBase ≤ a ∧ a < d.clsBase + d.V) → s'.mem a = s₀.mem a) ∧
      (∀ v < d.V, ¬ dawgReachable T'.reverse t seps raw v → s'.mem (d.clsBase + v) = 0) ∧
      (∀ v < d.V, s'.mem (d.clsBase + v) = 3 ↔
        dawgReachable T'.reverse t seps raw v ∧ ∀ i, shortestNodeStr T'.reverse t v <:+: S i) ∧
      ((∃ j : Fin d.k, j ≠ ⟨d.i0, hi0_lt⟩) →
        ∀ v < d.V, dawgReachable T'.reverse t seps raw v →
          s'.mem (d.clsBase + v) =
            oneZeroNodeClass S ⟨d.i0, hi0_lt⟩ (shortestNodeStr T'.reverse t v)) := by
  dsimp only
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set t := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set raw := rawDawgEdges T'.reverse sa t
  let i₀ : Fin d.k := ⟨d.i0, hi0_lt⟩
  have hk_le_Wom : d.k ≤ d.W * d.omegaVal := by
    rw [hW_eq]
    have hdm := Nat.div_add_mod (d.k + d.omegaVal - 1) d.omegaVal
    have hml := Nat.mod_lt (d.k + d.omegaVal - 1) hom_pos
    have : (d.k + d.omegaVal - 1) / d.omegaVal * d.omegaVal =
        d.omegaVal * ((d.k + d.omegaVal - 1) / d.omegaVal) := Nat.mul_comm ..
    omega
  have hj_mul_lt_k : ∀ j < d.W, j * d.omegaVal < d.k := fun j hj => by
    rw [hW_eq] at hj
    have h1 : j + 1 ≤ (d.k + d.omegaVal - 1) / d.omegaVal := hj
    have h2 := Nat.mul_le_mul_right d.omegaVal h1
    have h3 : (d.k + d.omegaVal - 1) / d.omegaVal * d.omegaVal ≤ d.k + d.omegaVal - 1 :=
      Nat.div_mul_le_self _ _
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  have hbiw_pos : ∀ j < d.W, 1 ≤ bitsInWord d.k d.omegaVal j := fun j hj => by
    rw [bitsInWord_val]; split_ifs
    · exact hom_pos
    · have := hj_mul_lt_k j hj; omega
  have hbiw_le : ∀ j, bitsInWord d.k d.omegaVal j ≤ d.omegaVal := fun j => by
    rw [bitsInWord_val]; split_ifs with hle
    · exact le_rfl
    · rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have hdiv_lt_W : ∀ idx < d.k, idx / d.omegaVal < d.W := fun idx hidx => by
    rw [hW_eq]
    have h1 : idx / d.omegaVal * d.omegaVal ≤ idx := Nat.div_mul_le_self idx d.omegaVal
    have h2 : (idx / d.omegaVal + 1) * d.omegaVal ≤ d.k + d.omegaVal - 1 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have := Nat.div_le_div_right (c := d.omegaVal) h2
    rw [Nat.mul_div_cancel _ hom_pos] at this; omega
  have hmod_lt_biw : ∀ idx < d.k,
    idx % d.omegaVal < bitsInWord d.k d.omegaVal (idx / d.omegaVal) := by
    intro idx hidx; rw [bitsInWord_val]
    have hdm := Nat.div_add_mod idx d.omegaVal
    have hlt := Nat.mod_lt idx hom_pos
    split_ifs
    · exact hlt
    · have : idx / d.omegaVal * d.omegaVal = d.omegaVal * (idx / d.omegaVal) := Nat.mul_comm ..
      omega
  have hpair_lt_k : ∀ j < d.W, ∀ r < bitsInWord d.k d.omegaVal j, j * d.omegaVal + r < d.k := by
    intro j hj r hr; rw [bitsInWord_val] at hr
    split_ifs at hr with hle
    · rw [Nat.add_mul, Nat.one_mul] at hle; omega
    · have := hj_mul_lt_k j hj; omega
  have hpair_div : ∀ j r, r < d.omegaVal → (j * d.omegaVal + r) / d.omegaVal = j := fun j r hr => by
    rw [Nat.mul_comm j d.omegaVal, Nat.mul_add_div hom_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hpair_mod : ∀ j r, r < d.omegaVal → (j * d.omegaVal + r) % d.omegaVal = r := fun j r hr => by
    rw [Nat.mul_comm j d.omegaVal, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  -- Inner word-scan spec for a single reachable non-separator vertex `v`
  have hclsLoop : ∀ (v : ℕ) (hv : v < d.V) (s : Memory.State),
      s.frontier = s₀.frontier →
      (∀ q < d.W, s.mem (d.maskBase + v * d.W + q) = s₀.mem (d.maskBase + v * d.W + q)) →
      let a : ClsWordArgs :=
        ⟨d.maskBase + v * d.W, d.omegaVal, d.k, d.i0 / d.omegaVal, 1 <<< (d.i0 % d.omegaVal)⟩
      ClsWordLoopSafe w (a, d.W) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (clsWordLoop (a, d.W))) ∧
      memoryCost (clsWordLoop (a, d.W)) s ≤ d.W ∧
      (Memory.spec 0).clientState s (clsWordLoop (a, d.W)) = s ∧
      (dawgReachable T'.reverse t seps raw v → isSepNodeBool T'.reverse t seps v = false →
        let code := (Memory.spec 0).clientResult s (clsWordLoop (a, d.W))
        (code = 3 ↔ ∀ i : Fin d.k, shortestNodeStr T'.reverse t v <:+: S i) ∧
        ((∃ j : Fin d.k, j ≠ i₀) →
          code = oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse t v))) := by
    intro v hv s hsfr hrow_eq
    dsimp only
    let a : ClsWordArgs :=
      ⟨d.maskBase + v * d.W, d.omegaVal, d.k, d.i0 / d.omegaVal, 1 <<< (d.i0 % d.omegaVal)⟩
    have hvw_le : v * d.W + d.W ≤ d.V * d.W := by
      have : (v + 1) * d.W ≤ d.V * d.W := Nat.mul_le_mul_right d.W (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    let InvW : ℕ → ClsWordState → Memory.State → Prop := fun m st s_m =>
      s_m = s ∧ st.j = m ∧
      (st.allFull = 0 ∨ st.allFull = 1) ∧ (st.allEx = 0 ∨ st.allEx = 1) ∧
      (st.only0 = 0 ∨ st.only0 = 1) ∧
      (st.allFull = 1 ↔ ∀ j < m, ∀ r < bitsInWord d.k d.omegaVal j,
        (s₀.mem (d.maskBase + v * d.W + j)).testBit r = true) ∧
      (st.allEx = 1 ↔ ∀ j < m, ∀ r < bitsInWord d.k d.omegaVal j,
        if j = d.i0 / d.omegaVal ∧ r = d.i0 % d.omegaVal then
          (s₀.mem (d.maskBase + v * d.W + j)).testBit r = false
        else (s₀.mem (d.maskBase + v * d.W + j)).testBit r = true) ∧
      (st.only0 = 1 ↔ ∀ j < m, ∀ r < bitsInWord d.k d.omegaVal j,
        if j = d.i0 / d.omegaVal ∧ r = d.i0 % d.omegaVal then
          (s₀.mem (d.maskBase + v * d.W + j)).testBit r = true
        else (s₀.mem (d.maskBase + v * d.W + j)).testBit r = false)
    have hstepW : ∀ m < d.W, ∀ st s_m, InvW m st s_m →
        ClsWordStepSafe w (a, st) s_m ∧
        (Memory.spec w).ValidHistory s_m ((Memory.spec w).clientHistory s_m (clsWordStep (a, st))) ∧
        memoryCost (clsWordStep (a, st)) s_m ≤ 1 ∧
        InvW (m + 1) ((Memory.spec 0).clientResult s_m (clsWordStep (a, st)))
          ((Memory.spec 0).clientState s_m (clsWordStep (a, st))) := by
      intro m hm st s_m hInv
      obtain ⟨hs_eq, hj_eq, haf01, hae01, ho001, haf_iff, hae_iff, ho0_iff⟩ := hInv
      subst s_m
      rcases st with ⟨j_st, af_st, ae_st, o0_st⟩
      dsimp only at hj_eq haf01 hae01 ho001 haf_iff hae_iff ho0_iff ⊢
      subst j_st
      set val := s₀.mem (d.maskBase + v * d.W + m)
      have hval_m : s.mem (a.rowBase + m) = val := hrow_eq m hm
      set bits := bitsInWord d.k d.omegaVal m
      have hbits_le : bits ≤ d.omegaVal := hbiw_le m
      have hbits_pos : 1 ≤ bits := hbiw_pos m hm
      have hval_lt : val < 2 ^ bits := hmask_bd v hv m hm
      have h1sh_eq : (1 : ℕ) <<< bits = 2 ^ bits := shiftLeft_one_eq_two_pow bits
      have hsh_le : (1 : ℕ) <<< bits ≤ 2 ^ d.omegaVal := by
        rw [h1sh_eq]; exact Nat.pow_le_pow_right (by omega) hbits_le
      have hmod_lt_b : m = d.i0 / d.omegaVal → d.i0 % d.omegaVal < bits := fun h => by
        dsimp only [bits]; rw [h]; exact hmod_lt_biw d.i0 hi0_lt
      have hsafeW : ClsWordStepSafe w (a, ⟨m, af_st, ae_st, o0_st⟩) s := by
        dsimp only [ClsWordStepSafe, a]
        refine ⟨hfit3.of_le (by omega), hfit_mk.of_le (by omega),
          hfit_kw.of_le (Nat.mul_le_mul_right d.omegaVal (by omega)),
          le_of_lt (hj_mul_lt_k m hm),
          by change 1 ≤ (1 : ℕ) <<< bits; rw [h1sh_eq]; exact Nat.two_pow_pos bits,
          hfit_om.of_le hsh_le, fun hmeq => ?_, hfit_mk.of_le (by omega)⟩
        change (1 : ℕ) <<< (d.i0 % d.omegaVal) ≤ ((1 : ℕ) <<< bits) - 1
        rw [h1sh_eq, shiftLeft_one_eq_two_pow]
        have hlt : d.i0 % d.omegaVal < bits := hmod_lt_b hmeq
        have : 2 ^ (d.i0 % d.omegaVal) < 2 ^ bits := Nat.pow_lt_pow_right (by omega) hlt
        omega
      have hstW : (Memory.spec 0).clientState s
          (clsWordStep (a, ⟨m, af_st, ae_st, o0_st⟩)) = s := by
        unfold clsWordStep; dsimp only [a]; rw [clientState_bind_read, clientState_pure]
      have hresW : (Memory.spec 0).clientResult s (clsWordStep (a, ⟨m, af_st, ae_st, o0_st⟩)) =
          ⟨m + 1,
           if af_st = 1 then (if val = 2 ^ bits - 1 then 1 else 0) else 0,
           if ae_st = 1 then (if val = (if m =
             d.i0 / d.omegaVal then 2 ^ bits - 1 - 2 ^ (d.i0 % d.omegaVal)
             else 2 ^ bits - 1) then 1 else 0) else 0,
           if o0_st = 1 then (if val = (if m = d.i0 / d.omegaVal then 2 ^ (d.i0 % d.omegaVal)
             else 0) then 1 else 0) else 0⟩ := by
        unfold clsWordStep; dsimp only [a]
        rw [clientResult_bind_read, hval_m, clientResult_pure]
        simp only [bits, bitsInWord_val, shiftLeft_one_eq_two_pow]; rfl
      have hite1 : ∀ (p : ℕ) (P : Prop) [Decidable P],
          (if p = 1 then (if P then 1 else 0) else 0) = 1 ↔ p = 1 ∧ P := fun p P _ => by
        by_cases hp : p = 1 <;> by_cases hP : P <;> simp [hp, hP]
      refine ⟨hsafeW,
        by unfold clsWordStep; dsimp only [a]
           exact validHistory_read_bind (by omega) (validHistory_pure w _ _),
        by unfold clsWordStep; dsimp only [a]
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
             memoryCost_pure],
        by rw [hstW, hresW]
           refine ⟨rfl, rfl, by split_ifs <;> simp, by split_ifs <;> simp, by split_ifs <;> simp,
             ?_, ?_, ?_⟩
           · -- allFull
             rw [hite1, haf_iff, eq_fullMask_iff hval_lt]
             constructor
             · rintro ⟨hprev, hcur⟩ j hj r hr
               rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
               · exact hprev j hlt r hr
               · exact hcur r hr
             · intro hall
               exact ⟨fun j hj => hall j (by omega), fun r hr => hall m (by omega) r hr⟩
           · -- allEx
             rw [hite1, hae_iff]
             have hcur_iff : val = (if m = d.i0 / d.omegaVal then
                 2 ^ bits - 1 - 2 ^ (d.i0 % d.omegaVal) else 2 ^ bits - 1) ↔
                 ∀ r < bits, if m = d.i0 / d.omegaVal ∧ r = d.i0 % d.omegaVal then
                   val.testBit r = false else val.testBit r = true := by
               by_cases hmeq : m = d.i0 / d.omegaVal
               · rw [ite_eq_left hmeq,
                   eq_fullMask_sub_bit_iff hval_lt (hmod_lt_b hmeq)]
                 constructor
                 · rintro ⟨h0, h1⟩ r hr
                   by_cases hrb : r = d.i0 % d.omegaVal
                   · rw [ite_eq_left ⟨hmeq, hrb⟩, hrb]; exact h0
                   · rw [ite_eq_right (by simp [hrb])]; exact h1 r hr hrb
                 · intro hall
                   refine ⟨?_, fun r hr hne => by simpa [hmeq, hne] using hall r hr⟩
                   simpa [hmeq] using hall (d.i0 % d.omegaVal) (hmod_lt_b hmeq)
               · rw [ite_eq_right hmeq, eq_fullMask_iff hval_lt]
                 simp [hmeq]
             rw [hcur_iff]
             constructor
             · rintro ⟨hprev, hcur⟩ j hj r hr
               rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
               · exact hprev j hlt r hr
               · exact hcur r hr
             · intro hall
               exact ⟨fun j hj => hall j (by omega), fun r hr => hall m (by omega) r hr⟩
           · -- only0
             rw [hite1, ho0_iff]
             have hcur_iff : val = (if m = d.i0 / d.omegaVal then 2 ^ (d.i0 % d.omegaVal) else 0) ↔
                 ∀ r < bits, if m = d.i0 / d.omegaVal ∧ r = d.i0 % d.omegaVal then
                   val.testBit r = true else val.testBit r = false := by
               by_cases hmeq : m = d.i0 / d.omegaVal
               · rw [ite_eq_left hmeq,
                   eq_single_bit_iff hval_lt (hmod_lt_b hmeq)]
                 constructor
                 · rintro ⟨h1, h0⟩ r hr
                   by_cases hrb : r = d.i0 % d.omegaVal
                   · rw [ite_eq_left ⟨hmeq, hrb⟩, hrb]; exact h1
                   · rw [ite_eq_right (by simp [hrb])]; exact h0 r hr hrb
                 · intro hall
                   refine ⟨?_, fun r hr hne => by simpa [hmeq, hne] using hall r hr⟩
                   simpa [hmeq] using hall (d.i0 % d.omegaVal) (hmod_lt_b hmeq)
               · rw [ite_eq_right hmeq, eq_zero_iff_testBit hval_lt]
                 simp [hmeq]
             rw [hcur_iff]
             constructor
             · rintro ⟨hprev, hcur⟩ j hj r hr
               rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
               · exact hprev j hlt r hr
               · exact hcur r hr
             · intro hall
               exact ⟨fun j hj => hall j (by omega), fun r hr => hall m (by omega) r hr⟩⟩
    have hloopW : ∀ rem m, m + rem ≤ d.W → ∀ st s_m, InvW m st s_m →
        iterationSafe clsWordStep ClsWordStepSafe w a rem st s_m ∧
        (Memory.spec w).ValidHistory s_m
          ((Memory.spec w).clientHistory s_m (iterate clsWordStep a rem st)) ∧
        memoryCost (iterate clsWordStep a rem st) s_m ≤ rem ∧
        InvW (m + rem) ((Memory.spec 0).clientResult s_m (iterate clsWordStep a rem st))
          ((Memory.spec 0).clientState s_m (iterate clsWordStep a rem st)) := by
      intro rem; induction rem with
      | zero =>
        intro m _ st s_m hi'
        exact ⟨trivial, validHistory_pure w _ _, by dsimp only [iterate]; rw [memoryCost_pure],
          by dsimp only [iterate]; rw [clientResult_pure, clientState_pure,
            Nat.add_zero]; exact hi'⟩
      | succ rem ih =>
        intro m hm st s_m hi'
        obtain ⟨hs1, hv1, hc1, hi1⟩ := hstepW m (by omega) st s_m hi'
        obtain ⟨hs2, hv2, hc2, hi2⟩ := ih (m + 1) (by omega) _ _ hi1
        refine ⟨⟨hs1, hs2⟩, by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
          by dsimp only [iterate]; rw [memoryCost_bind']; omega,
          by dsimp only [iterate]; rw [clientResult_bind, clientState_bind,
               show m + (rem + 1) = m + 1 + rem by omega]; exact hi2⟩
    obtain ⟨hsfW, hvW, hmcW, hsW_eq, _, _, _, _, hafW, haeW, ho0W⟩ :=
      hloopW d.W 0 (by omega) ⟨0, 1, 1, 1⟩ s
        ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl,
         by simp, by simp, by simp⟩
    rw [Nat.zero_add] at hafW haeW ho0W
    set stE := (Memory.spec 0).clientResult s (iterate clsWordStep a d.W ⟨0, 1, 1, 1⟩)
    have hstL : (Memory.spec 0).clientState s (clsWordLoop (a, d.W)) = s := by
      unfold clsWordLoop; rw [clientState_bind, hsW_eq]; split_ifs <;> rw [clientState_pure]
    have hresL : (Memory.spec 0).clientResult s (clsWordLoop (a, d.W)) =
        if stE.allFull = 1 then 3 else if stE.allEx = 1 then 1 else if stE.only0 =
          1 then 2 else 0 := by
      unfold clsWordLoop; rw [clientResult_bind, hsW_eq]; split_ifs <;> rw [clientResult_pure]
    refine ⟨⟨hfit3, hsfW⟩,
      by unfold clsWordLoop; refine validHistory_bind_step hvW ?_; rw [hsW_eq]
         split_ifs <;> exact validHistory_pure w _ _,
      by unfold clsWordLoop; rw [memoryCost_bind', hsW_eq]
         split_ifs <;> (rw [memoryCost_pure]; omega),
      hstL, fun hrv hnsv => ?_⟩
    have hw_lt := shortestNodeStr_nonsep_chars_lt hchar hsep hrv hnsv
    rw [← ht_def] at hw_lt
    have hinf_S : ∀ i : Fin d.k,
        (s₀.mem (d.maskBase + v * d.W + i.val / d.omegaVal)).testBit (i.val % d.omegaVal) = true ↔
          shortestNodeStr T'.reverse t v <:+: S i := fun i => by
      rw [hmask_bit v hv hrv i]
      exact infix_append_singleton_iff_of_not_mem (fun hm => by
        have := hw_lt _ hm; have := hsep_ge i; omega)
    have hfull_S : stE.allFull = 1 ↔ ∀ i : Fin d.k, shortestNodeStr T'.reverse t v <:+: S i := by
      rw [hafW]; constructor
      · intro h i; exact (hinf_S i).mp (h _ (hdiv_lt_W i.val i.isLt) _ (hmod_lt_biw i.val i.isLt))
      · intro h j hj r hr
        have hlt := hpair_lt_k j hj r hr
        have hr_om : r < d.omegaVal := lt_of_lt_of_le hr (hbiw_le j)
        have h1 := (hinf_S ⟨j * d.omegaVal + r, hlt⟩).mpr (h _)
        rwa [hpair_div j r hr_om, hpair_mod j r hr_om] at h1
    have hex_S : stE.allEx = 1 ↔
        (∀ i : Fin d.k, i ≠ i₀ → shortestNodeStr T'.reverse t v <:+: S i) ∧
        ¬ shortestNodeStr T'.reverse t v <:+: S i₀ := by
      rw [haeW]; constructor
      · intro h
        refine ⟨fun i hi => ?_, fun h0 => ?_⟩
        · have h1 := h _ (hdiv_lt_W i.val i.isLt) _ (hmod_lt_biw i.val i.isLt)
          have hne_pair : ¬(i.val / d.omegaVal = d.i0 / d.omegaVal ∧
            i.val % d.omegaVal = d.i0 % d.omegaVal) := by
            rintro ⟨hd, hm⟩
            exact hi (Fin.ext (by
              dsimp only [i₀]
              rw [← Nat.div_add_mod i.val d.omegaVal, ← Nat.div_add_mod d.i0 d.omegaVal, hd, hm]))
          rw [ite_eq_right hne_pair] at h1; exact (hinf_S i).mp h1
        · have h1 := h _ (hdiv_lt_W d.i0 hi0_lt) _ (hmod_lt_biw d.i0 hi0_lt)
          rw [ite_eq_left ⟨rfl, rfl⟩] at h1
          have h2 := (hinf_S i₀).mpr h0; rw [h1] at h2; cases h2
      · rintro ⟨hall, hno0⟩ j hj r hr
        have hlt := hpair_lt_k j hj r hr
        have hr_om : r < d.omegaVal := lt_of_lt_of_le hr (hbiw_le j)
        let idx : Fin d.k := ⟨j * d.omegaVal + r, hlt⟩
        have hdiv_e : idx.val / d.omegaVal = j := hpair_div j r hr_om
        have hmod_e : idx.val % d.omegaVal = r := hpair_mod j r hr_om
        by_cases hpair : j = d.i0 / d.omegaVal ∧ r = d.i0 % d.omegaVal
        · rw [ite_eq_left hpair]
          have hidx_eq : idx = i₀ := Fin.ext (by
            dsimp only [idx, i₀]; rw [hpair.1, hpair.2, Nat.mul_comm, Nat.div_add_mod])
          cases hb : (s₀.mem (d.maskBase + v * d.W + j)).testBit r
          · rfl
          · exfalso; apply hno0; rw [← hidx_eq, ← hinf_S idx, hdiv_e, hmod_e]; exact hb
        · rw [ite_eq_right hpair]
          have hne : idx ≠ i₀ := fun heq => hpair ⟨by rw [← hdiv_e, heq], by rw [← hmod_e, heq]⟩
          have h1 := (hinf_S idx).mpr (hall idx hne)
          rwa [hdiv_e, hmod_e] at h1
    have ho0_S : stE.only0 = 1 ↔
        shortestNodeStr T'.reverse t v <:+: S i₀ ∧
        ∀ i : Fin d.k, i ≠ i₀ → ¬ shortestNodeStr T'.reverse t v <:+: S i := by
      rw [ho0W]; constructor
      · intro h
        refine ⟨?_, fun i hi hsub => ?_⟩
        · have h1 := h _ (hdiv_lt_W d.i0 hi0_lt) _ (hmod_lt_biw d.i0 hi0_lt)
          rw [ite_eq_left ⟨rfl, rfl⟩] at h1; exact (hinf_S i₀).mp h1
        · have h1 := h _ (hdiv_lt_W i.val i.isLt) _ (hmod_lt_biw i.val i.isLt)
          have hne_pair : ¬(i.val / d.omegaVal = d.i0 / d.omegaVal ∧
            i.val % d.omegaVal = d.i0 % d.omegaVal) := by
            rintro ⟨hd, hm⟩
            exact hi (Fin.ext (by
              dsimp only [i₀]
              rw [← Nat.div_add_mod i.val d.omegaVal, ← Nat.div_add_mod d.i0 d.omegaVal, hd, hm]))
          rw [ite_eq_right hne_pair] at h1
          have h2 := (hinf_S i).mpr hsub; rw [h1] at h2; cases h2
      · rintro ⟨h0, hno⟩ j hj r hr
        have hlt := hpair_lt_k j hj r hr
        have hr_om : r < d.omegaVal := lt_of_lt_of_le hr (hbiw_le j)
        let idx : Fin d.k := ⟨j * d.omegaVal + r, hlt⟩
        have hdiv_e : idx.val / d.omegaVal = j := hpair_div j r hr_om
        have hmod_e : idx.val % d.omegaVal = r := hpair_mod j r hr_om
        by_cases hpair : j = d.i0 / d.omegaVal ∧ r = d.i0 % d.omegaVal
        · rw [ite_eq_left hpair]
          have hidx_eq : idx = i₀ := Fin.ext (by
            dsimp only [idx, i₀]; rw [hpair.1, hpair.2, Nat.mul_comm, Nat.div_add_mod])
          have h1 := (hinf_S idx).mpr (hidx_eq ▸ h0); rwa [hdiv_e, hmod_e] at h1
        · rw [ite_eq_right hpair]
          have hne : idx ≠ i₀ := fun heq => hpair ⟨by rw [← hdiv_e, heq], by rw [← hmod_e, heq]⟩
          cases hb : (s₀.mem (d.maskBase + v * d.W + j)).testBit r
          · rfl
          · exfalso; apply hno idx hne; rw [← hinf_S idx, hdiv_e, hmod_e]; exact hb
    rw [hresL]
    refine ⟨?_, fun hne => ?_⟩
    · by_cases h1 : stE.allFull = 1
      · rw [ite_eq_left h1]; exact iff_of_true rfl (hfull_S.mp h1)
      · rw [ite_eq_right h1]
        have hne3 : (if stE.allEx = 1 then 1 else if stE.only0 = 1 then 2 else 0) ≠ 3 := by
          split_ifs <;> omega
        exact iff_of_false hne3 (fun hall => h1 (hfull_S.mpr hall))
    by_cases h1 : stE.allFull = 1
    · rw [ite_eq_left h1, (oneZeroNodeClass_eq_three_iff.mpr (hfull_S.mp h1)).symm]
    · rw [ite_eq_right h1]
      by_cases h2 : stE.allEx = 1
      · rw [ite_eq_left h2, (oneZeroNodeClass_eq_one_iff.mpr (hex_S.mp h2)).symm]
      · rw [ite_eq_right h2]
        by_cases h3 : stE.only0 = 1
        · rw [ite_eq_left h3, ((oneZeroNodeClass_eq_two_iff hne).mpr (ho0_S.mp h3)).symm]
        · rw [ite_eq_right h3]
          have hle := oneZeroNodeClass_le_three S i₀ (shortestNodeStr T'.reverse t v)
          have hne3 : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse t v) ≠ 3 := fun h =>
            h1 (hfull_S.mpr (oneZeroNodeClass_eq_three_iff.mp h))
          have hne1 : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse t v) ≠ 1 := fun h =>
            h2 (hex_S.mpr (oneZeroNodeClass_eq_one_iff.mp h))
          have hne2 : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse t v) ≠ 2 := fun h =>
            h3 (ho0_S.mpr ((oneZeroNodeClass_eq_two_iff hne).mp h))
          omega
  -- Outer loop over `v = 0 .. V - 1`
  let InvO : ℕ → ℕ → Memory.State → Prop := fun m idx s =>
    m = idx ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(d.clsBase ≤ a ∧ a < d.clsBase + m) → s.mem a = s₀.mem a) ∧
    (∀ v < m, ¬ dawgReachable T'.reverse t seps raw v → s.mem (d.clsBase + v) = 0) ∧
    (∀ v < m, s.mem (d.clsBase + v) = 3 ↔
      dawgReachable T'.reverse t seps raw v ∧ ∀ i, shortestNodeStr T'.reverse t v <:+: S i) ∧
    ((∃ j : Fin d.k, j ≠ i₀) → ∀ v < m, dawgReachable T'.reverse t seps raw v →
      s.mem (d.clsBase + v) = oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse t v))
  have hstepO : ∀ m < d.V, ∀ idx s, InvO m idx s →
      ClassifyOuterStepSafe w (d, idx) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (classifyOuterStep (d, idx))) ∧
      memoryCost (classifyOuterStep (d, idx)) s ≤ 3 + d.W ∧
      InvO (m + 1) ((Memory.spec 0).clientResult s (classifyOuterStep (d, idx)))
        ((Memory.spec 0).clientState s (classifyOuterStep (d, idx))) := by
    intro m hm idx s hInv
    obtain ⟨hidx_eq, hsfr, hframe, hunr, h3iff, hoz⟩ := hInv
    subst idx
    have hr_m : s.mem (d.reachBase + m) = s₀.mem (d.reachBase + m) :=
      hframe _ (by have := hd.rc; omega)
    have hsf_m : s.mem (d.sepFlagBase + m) = s₀.mem (d.sepFlagBase + m) :=
      hframe _ (by have := hd.sc; omega)
    have hbit0_fit : Fits w ((1 : ℕ) <<< (d.i0 % d.omegaVal)) :=
      hfit_om.of_le (le_of_lt (by
        rw [shiftLeft_one_eq_two_pow]; exact Nat.pow_lt_pow_right (by omega)
          (Nat.mod_lt _ hom_pos)))
    have hvw_le : m * d.W + d.W ≤ d.V * d.W := by
      have : (m + 1) * d.W ≤ d.V * d.W := Nat.mul_le_mul_right d.W (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have hrow_eq : ∀ q < d.W, s.mem (d.maskBase + m * d.W + q) =
        s₀.mem (d.maskBase + m * d.W + q) := fun q hq => hframe _ (by have := hd.mc; omega)
    obtain ⟨hsfL, hvL, hmcL, hstL, hcodeL⟩ := hclsLoop m hm s hsfr hrow_eq
    have hsafeO : ClassifyOuterStepSafe w (d, m) s := by
      dsimp only [ClassifyOuterStepSafe]; rw [hr_m, hsf_m]
      exact ⟨by omega, hfit3, hfit_r.of_le (by omega), hfit_sf.of_le (by omega),
        hfit_c.of_le (by omega), hfit_c.of_le (by omega), hfit_mk.of_le (by omega), hbit0_fit,
        fun _ _ => hsfL⟩
    by_cases hr0 : s₀.mem (d.reachBase + m) = 0
    · have hnr : ¬ dawgReachable T'.reverse t seps raw m := fun hrv => by
        have := (hreach_mem m hm).1.mpr hrv; omega
      have hst : (Memory.spec 0).clientState s (classifyOuterStep (d, m)) =
          ⟨Function.update s.mem (d.clsBase + m) 0, s.frontier⟩ := by
        unfold classifyOuterStep; dsimp only
        rw [clientState_bind_read, hr_m, clientState_bind_read, hsf_m, ite_eq_left hr0,
          clientState_bind_write, clientState_pure]
      have hres : (Memory.spec 0).clientResult s (classifyOuterStep (d, m)) = m + 1 := by
        unfold classifyOuterStep; dsimp only
        rw [clientResult_bind_read, hr_m, clientResult_bind_read, hsf_m, ite_eq_left hr0,
          clientResult_bind_write, clientResult_pure]
      refine ⟨hsafeO,
        by unfold classifyOuterStep; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hr_m]
           refine validHistory_read_bind (by omega) ?_; rw [hsf_m, ite_eq_left hr0]
           exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _),
        by unfold classifyOuterStep; dsimp only
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hr_m,
             memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsf_m,
             ite_eq_left hr0, memoryCost_bind', memoryCost_write, memoryCost_pure]; omega,
        by rw [hst, hres]
           refine ⟨rfl, hsfr, fun a ha => by
               dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe a (by omega),
             fun v hv hnv => by
               dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
               · rw [Function.update_of_ne (by omega)]; exact hunr v hlt hnv
               · rw [Function.update_self],
             fun v hv => by
               dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
               · rw [Function.update_of_ne (by omega)]; exact h3iff v hlt
               · rw [Function.update_self]; exact ⟨(fun h => by cases h), fun h => absurd h.1 hnr⟩,
             fun hne v hv hrv => by
               dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
               · rw [Function.update_of_ne (by omega)]; exact hoz hne v hlt hrv
               · exact absurd hrv hnr⟩⟩
    · have hrm : dawgReachable T'.reverse t seps raw m := by
        rcases (hreach_mem m hm).2 with h0 | h1
        · exact absurd h0 hr0
        · exact (hreach_mem m hm).1.mp h1
      by_cases hsf0 : s₀.mem (d.sepFlagBase + m) = 0
      · have hnsm : isSepNodeBool T'.reverse t seps m = false := by
          have h := hsep_mem m hm; cases hb : isSepNodeBool T'.reverse t seps m
          · rfl
          · rw [hb] at h; simp at h; omega
        set a := (⟨d.maskBase + m * d.W, d.omegaVal, d.k, d.i0 / d.omegaVal,
          1 <<< (d.i0 % d.omegaVal)⟩ : ClsWordArgs)
        set code := (Memory.spec 0).clientResult s (clsWordLoop (a, d.W))
        have hcode_le : code ≤ 3 := by
          dsimp only [code]; unfold clsWordLoop; rw [clientResult_bind]
          split_ifs <;> rw [clientResult_pure] <;> decide
        have hst : (Memory.spec 0).clientState s (classifyOuterStep (d, m)) =
            ⟨Function.update s.mem (d.clsBase + m) code, s.frontier⟩ := by
          unfold classifyOuterStep; dsimp only
          rw [clientState_bind_read, hr_m, clientState_bind_read, hsf_m, ite_eq_right hr0,
            ite_eq_left hsf0, clientState_bind, hstL, clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (classifyOuterStep (d, m)) = m + 1 := by
          unfold classifyOuterStep; dsimp only
          rw [clientResult_bind_read, hr_m, clientResult_bind_read, hsf_m, ite_eq_right hr0,
            ite_eq_left hsf0, clientResult_bind, hstL, clientResult_bind_write, clientResult_pure]
        obtain ⟨hc3, hcoz⟩ := hcodeL hrm hnsm
        refine ⟨hsafeO,
          by unfold classifyOuterStep; dsimp only
             refine validHistory_read_bind (by omega) ?_; rw [hr_m]
             refine validHistory_read_bind (by omega) ?_; rw [hsf_m, ite_eq_right hr0,
               ite_eq_left hsf0]
             refine validHistory_bind_step hvL ?_; rw [hstL]
             exact validHistory_write_bind (by omega) (hfit3.of_le hcode_le)
               (validHistory_pure w _ _),
          by unfold classifyOuterStep; dsimp only
             rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hr_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsf_m,
               ite_eq_right hr0, ite_eq_left hsf0, memoryCost_bind', hstL, memoryCost_bind',
               memoryCost_write, memoryCost_pure]
             change 1 + (1 + (memoryCost (clsWordLoop (a, d.W)) s + (1 + 0))) ≤ 3 + d.W
             omega,
          by rw [hst, hres]
             refine ⟨rfl, hsfr, fun a ha => by
                 dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe a (by omega),
               fun v hv hnv => by
                 dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
                 · rw [Function.update_of_ne (by omega)]; exact hunr v hlt hnv
                 · exact absurd hrm hnv,
               fun v hv => by
                 dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
                 · rw [Function.update_of_ne (by omega)]; exact h3iff v hlt
                 · rw [Function.update_self, hc3]; exact ⟨fun h => ⟨hrm, h⟩, fun h => h.2⟩,
               fun hne v hv hrv => by
                 dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
                 · rw [Function.update_of_ne (by omega)]; exact hoz hne v hlt hrv
                 · rw [Function.update_self]; exact hcoz hne⟩⟩
      · have hsm : isSepNodeBool T'.reverse t seps m = true := by
          have h := hsep_mem m hm; cases hb : isSepNodeBool T'.reverse t seps m
          · rw [hb] at h; simp at h; omega
          · rfl
        have hno_S := not_infix_of_isSepNodeBool hchar hsep_ge hsep hrm hsm
        have hst : (Memory.spec 0).clientState s (classifyOuterStep (d, m)) =
            ⟨Function.update s.mem (d.clsBase + m) 0, s.frontier⟩ := by
          unfold classifyOuterStep; dsimp only
          rw [clientState_bind_read, hr_m, clientState_bind_read, hsf_m, ite_eq_right hr0,
            ite_eq_right hsf0, clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (classifyOuterStep (d, m)) = m + 1 := by
          unfold classifyOuterStep; dsimp only
          rw [clientResult_bind_read, hr_m, clientResult_bind_read, hsf_m, ite_eq_right hr0,
            ite_eq_right hsf0, clientResult_bind_write, clientResult_pure]
        refine ⟨hsafeO,
          by unfold classifyOuterStep; dsimp only
             refine validHistory_read_bind (by omega) ?_; rw [hr_m]
             refine validHistory_read_bind (by omega) ?_; rw [hsf_m, ite_eq_right hr0,
               ite_eq_right hsf0]
             exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _),
          by unfold classifyOuterStep; dsimp only
             rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hr_m,
               memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsf_m,
               ite_eq_right hr0, ite_eq_right hsf0, memoryCost_bind', memoryCost_write,
               memoryCost_pure]; omega,
          by rw [hst, hres]
             refine ⟨rfl, hsfr, fun a ha => by
                 dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe a (by omega),
               fun v hv hnv => by
                 dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
                 · rw [Function.update_of_ne (by omega)]; exact hunr v hlt hnv
                 · rw [Function.update_self],
               fun v hv => by
                 dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
                 · rw [Function.update_of_ne (by omega)]; exact h3iff v hlt
                 · rw [Function.update_self]
                   exact ⟨(fun h => by cases h), fun h => absurd (h.2 i₀) (hno_S i₀)⟩,
               fun hne v hv hrv => by
                 dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
                 · rw [Function.update_of_ne (by omega)]; exact hoz hne v hlt hrv
                 · rw [Function.update_self]
                   exact (oneZeroNodeClass_eq_zero_of_isSepNodeBool i₀ hne hchar hsep_ge hsep
                     hrm hsm).symm⟩⟩
  have hloopO : ∀ rem m, m + rem ≤ d.V → ∀ idx s, InvO m idx s →
      iterationSafe classifyOuterStep ClassifyOuterStepSafe w d rem idx s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate classifyOuterStep d rem idx)) ∧
      memoryCost (iterate classifyOuterStep d rem idx) s ≤ rem * (3 + d.W) ∧
      InvO (m + rem) ((Memory.spec 0).clientResult s (iterate classifyOuterStep d rem idx))
        ((Memory.spec 0).clientState s (iterate classifyOuterStep d rem idx)) := by
    intro rem; induction rem with
    | zero =>
      intro m _ idx s hi
      exact ⟨trivial, validHistory_pure w _ _,
        by dsimp only [iterate]; rw [memoryCost_pure]; exact Nat.zero_le _,
        by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]; exact hi⟩
    | succ rem ih =>
      intro m hm idx s hi
      obtain ⟨hs1, hv1, hc1, hi1⟩ := hstepO m (by omega) idx s hi
      obtain ⟨hs2, hv2, hc2, hi2⟩ := ih (m + 1) (by omega) _ _ hi1
      refine ⟨⟨hs1, hs2⟩, by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
        by dsimp only [iterate]; rw [memoryCost_bind', Nat.succ_mul]; omega,
        by dsimp only [iterate]; rw [clientResult_bind, clientState_bind,
             show m + (rem + 1) = m + 1 + rem by omega]; exact hi2⟩
  obtain ⟨hsf, hv, hmc, _, hfr', hframe', hunr', h3', hoz'⟩ :=
    hloopO d.V 0 (by omega) 0 s₀
      ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
       fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  rw [Nat.zero_add] at hframe' hunr' h3' hoz'
  exact ⟨hsf, hv, hmc, hfr', hframe', hunr', h3', hoz'⟩

end

end Papers.arxiv_2307_01967
