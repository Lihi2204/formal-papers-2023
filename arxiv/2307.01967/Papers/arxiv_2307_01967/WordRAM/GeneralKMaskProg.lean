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
import Papers.arxiv_2307_01967.LCPTree
import Papers.arxiv_2307_01967.SuffixTreeDAWG

/-!
# Bit-Packed `ω`-Bit Reverse-Topological DAWG Presence-Mask Propagation (`generalKMaskProg`)

Provides the certified `O((V + E) * ⌈k / log n'⌉)` Word-RAM kernel `generalKMaskProg` propagating
`k`-bit presence masks packed into `W = ⌈k / ω⌉` machine words per DAWG vertex in reverse
depth-topological order (`main.tex:796-863`).

## Main definitions

* `Papers.arxiv_2307_01967.GenKMaskArgs`, `GenKMaskDisjoint`, `generalKMaskProg`, `GenKMaskSafe`.

## Main results

* `Papers.arxiv_2307_01967.generalKMaskProg_realizes`, `generalKMaskProg_spec`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

public section

/-- Ten-word descriptor for `generalKMaskProg`. -/
structure GenKMaskArgs where
  /-- Base of `sepFlag[0..V)`. -/
  sepFlagBase : ℕ
  /-- Base of `rep[0..V)`. -/
  repBase : ℕ
  /-- Base of `revPosToStr[0..Tlen)` mapping separator reversed positions to `i < k`. -/
  revPosToStrBase : ℕ
  /-- Base of pruned CSR offsets `adjHead[0..V+1)`. -/
  adjHead : ℕ
  /-- Base of pruned CSR targets `adjDst[0..E)`. -/
  adjDst : ℕ
  /-- Base of depth-topological vertex order `topo[0..V)`. -/
  topoBase : ℕ
  /-- Base of output bitmask table `mask[0..V*W)`. -/
  maskBase : ℕ
  /-- Number of DAWG vertices `V`. -/
  V : ℕ
  /-- Number of packed words per vertex `W = ⌈k / ω⌉`. -/
  W : ℕ
  /-- Bits packed per machine word `ω ≥ 1`. -/
  omegaVal : ℕ

/-- Faithful ten-word encoding of `GenKMaskArgs`. -/
word_enc_structure encGenKMaskArgs : GenKMaskArgs where
  sepFlagBase : wordWords, repBase : wordWords, revPosToStrBase : wordWords, adjHead : wordWords,
  adjDst : wordWords, topoBase : wordWords, maskBase : wordWords, V : wordWords, W : wordWords,
  omegaVal : wordWords

/-- Registered `WordEncoding` for `GenKMaskArgs`. -/
instance : WordEncoding GenKMaskArgs := ⟨10, encGenKMaskArgs⟩

/-- Disjointness of writable `maskBase[0..V*W)` from all six read-only input arrays. -/
structure GenKMaskDisjoint (d : GenKMaskArgs) (Tlen E : ℕ) : Prop where
  /-- `sepFlag` disjoint from `mask`. -/
  sf : d.sepFlagBase + d.V ≤ d.maskBase ∨ d.maskBase + d.V * d.W ≤ d.sepFlagBase
  /-- `rep` disjoint from `mask`. -/
  rep : d.repBase + d.V ≤ d.maskBase ∨ d.maskBase + d.V * d.W ≤ d.repBase
  /-- `revPosToStr` disjoint from `mask`. -/
  rps : d.revPosToStrBase + Tlen ≤ d.maskBase ∨ d.maskBase + d.V * d.W ≤ d.revPosToStrBase
  /-- `adjHead` disjoint from `mask`. -/
  ah : d.adjHead + (d.V + 1) ≤ d.maskBase ∨ d.maskBase + d.V * d.W ≤ d.adjHead
  /-- `adjDst` disjoint from `mask`. -/
  ad : d.adjDst + E ≤ d.maskBase ∨ d.maskBase + d.V * d.W ≤ d.adjDst
  /-- `topo` disjoint from `mask`. -/
  tp : d.topoBase + d.V ≤ d.maskBase ∨ d.maskBase + d.V * d.W ≤ d.topoBase

end

private structure GenKInnerArgs where
  adjDst : ℕ
  maskBase : ℕ
  vDst : ℕ
  W : ℕ

private word_enc_structure encGenKInnerArgs : GenKInnerArgs where
  adjDst : wordWords, maskBase : wordWords, vDst : wordWords, W : wordWords

private instance : WordEncoding GenKInnerArgs := ⟨4, encGenKInnerArgs⟩

private def genKInnerStep (x : GenKInnerArgs × ℕ) : Memory.Prog ℕ := do
  let z ← Memory.read (x.1.adjDst + x.2)
  let _ ← bitOrSliceProg ⟨x.1.vDst, x.1.maskBase + z * x.1.W, x.1.W⟩
  pure (x.2 + 1)

private abbrev GenKInnerStepSafe (w : ℕ) (x : GenKInnerArgs × ℕ) (s : Memory.State) : Prop :=
  let z := s.mem (x.1.adjDst + x.2)
  Fits w (x.1.adjDst + x.2) ∧ Fits w (x.1.maskBase + z * x.1.W) ∧ Fits w (x.2 + 1) ∧
    BitOrSliceSafe w ⟨x.1.vDst, x.1.maskBase + z * x.1.W, x.1.W⟩ s

private theorem genKInnerStep_realizes :
    Realizes .exact genKInnerStep (appendWords encGenKInnerArgs wordWords) wordWords
      GenKInnerStepSafe (fun _ _ => 0) := by
  unfold genKInnerStep
  realize [bitOrSliceProg_realizes]
  all_goals
    rcases h with ⟨h1, h2, h3, h4⟩
    first | exact h1 | exact h2 | exact h3 | exact h4

private theorem one_le_memoryCost_genKInnerStep (x : GenKInnerArgs × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (genKInnerStep x) s := by
  unfold genKInnerStep; rw [memoryCost_bind', memoryCost_read]; omega

private def genKInnerLoop (x : GenKInnerArgs × (ℕ × ℕ)) : Memory.Prog ℕ :=
  iterate genKInnerStep x.1 (x.2.2 - x.2.1) x.2.1

private def GenKInnerLoopSafe (w : ℕ) (x : GenKInnerArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  x.2.1 ≤ x.2.2 ∧ iterationSafe genKInnerStep GenKInnerStepSafe w x.1 (x.2.2 - x.2.1) x.2.1 s

private theorem genKInnerLoop_realizes :
    Realizes .exact genKInnerLoop (appendWords encGenKInnerArgs (appendWords wordWords wordWords))
      wordWords GenKInnerLoopSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact genKInnerLoop
      (appendWords encGenKInnerArgs (appendWords wordWords wordWords)) wordWords
      GenKInnerLoopSafe
      (fun x s => iterationWork (fun p : (GenKInnerArgs × (ℕ × ℕ)) × ℕ =>
        genKInnerStep (p.1.1, p.2)) (fun _ _ => 0) x (x.2.2 - x.2.1) x.2.1 s) := by
    unfold genKInnerLoop
    realize [genKInnerStep_realizes]
    all_goals
      rcases h with ⟨h1, h2⟩
      first | exact h1 | exact iterationSafe_fst_gk _ _ h2
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := iterationWork_zero_le
    (fun p : (GenKInnerArgs × (ℕ × ℕ)) × ℕ => genKInnerStep (p.1.1, p.2))
    (fun p s => one_le_memoryCost_genKInnerStep (p.1.1, p.2) s)
    x (x.2.2 - x.2.1) x.2.1 s
  rw [memoryCost_iterate_fst_gk] at hw
  unfold genKInnerLoop; omega

private def genKOuterStep (x : GenKMaskArgs × ℕ) : Memory.Prog ℕ := do
  let d := x.1
  let idx := x.2
  let v ← Memory.read (d.topoBase + (d.V - 1 - idx))
  let sf ← Memory.read (d.sepFlagBase + v)
  if sf = 1 then
    let rv ← Memory.read (d.repBase + v)
    let strIdx ← Memory.read (d.revPosToStrBase + rv)
    let wordIdx := strIdx / d.omegaVal
    let bitIdx := strIdx % d.omegaVal
    Memory.write (d.maskBase + v * d.W + wordIdx) (1 <<< bitIdx)
    pure (idx + 1)
  else
    let lo ← Memory.read (d.adjHead + v)
    let hi ← Memory.read (d.adjHead + (v + 1))
    let _ ← genKInnerLoop (⟨d.adjDst, d.maskBase, d.maskBase + v * d.W, d.W⟩, (lo, hi))
    pure (idx + 1)

private def GenKOuterStepSafe (w : ℕ) (x : GenKMaskArgs × ℕ) (s : Memory.State) : Prop :=
  let d := x.1
  let idx := x.2
  let v := s.mem (d.topoBase + (d.V - 1 - idx))
  let sf := s.mem (d.sepFlagBase + v)
  let rv := s.mem (d.repBase + v)
  let strIdx := s.mem (d.revPosToStrBase + rv)
  let lo := s.mem (d.adjHead + v)
  let hi := s.mem (d.adjHead + (v + 1))
  1 ≤ d.V ∧ idx ≤ d.V - 1 ∧ d.omegaVal ≠ 0 ∧ Fits w 1 ∧
    Fits w (d.topoBase + (d.V - 1 - idx)) ∧ Fits w (d.sepFlagBase + v) ∧
    Fits w (idx + 1) ∧
    (sf = 1 → Fits w (d.repBase + v) ∧ Fits w (d.revPosToStrBase + rv) ∧
      Fits w (d.maskBase + v * d.W + strIdx / d.omegaVal) ∧
      Fits w (1 <<< (strIdx % d.omegaVal))) ∧
    (sf ≠ 1 → Fits w (d.adjHead + (v + 1)) ∧ Fits w (d.maskBase + v * d.W) ∧
      GenKInnerLoopSafe w (⟨d.adjDst, d.maskBase, d.maskBase + v * d.W, d.W⟩, (lo, hi)) s)

private theorem genKOuterStep_realizes :
    Realizes .exact genKOuterStep (appendWords encGenKMaskArgs wordWords) wordWords
      GenKOuterStepSafe (fun _ _ => 0) := by
  unfold genKOuterStep
  realize [genKInnerLoop_realizes]
  all_goals
    rcases h with ⟨hV, hidx, hom, h1, htp, hsf, hi1, hsep1, hnonsep⟩
    first
      | exact hV | exact hidx | exact hom | exact h1 | exact htp | exact hsf | exact hi1
      | (have hs := hsep1 (by assumption)
         first
           | exact hs.1 | exact hs.2.1 | exact hs.2.2.1 | exact hs.2.2.2)
      | (have hn := hnonsep (by assumption)
         first
           | exact hn.1 | exact hn.2.1 | exact hn.2.2
           | exact hn.1.of_le (by omega))

private theorem one_le_memoryCost_genKOuterStep (x : GenKMaskArgs × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (genKOuterStep x) s := by
  unfold genKOuterStep; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- `O((V + E) * W)` Word-RAM kernel propagating `k`-bit presence masks bottom-up over reverse
topological order into `maskBase[0..V*W)`. -/
def generalKMaskProg (d : GenKMaskArgs) : Memory.Prog ℕ := do
  let _ ← zeroFillProg ⟨d.maskBase, d.V * d.W⟩
  iterate genKOuterStep d d.V 0

/-- Safety precondition for `generalKMaskProg`. -/
def GenKMaskSafe (w : ℕ) (d : GenKMaskArgs) (s : Memory.State) : Prop :=
  Fits w (d.V * d.W) ∧ ZeroFillSafe w ⟨d.maskBase, d.V * d.W⟩ s ∧
    iterationSafe genKOuterStep GenKOuterStepSafe w d d.V 0
      ((Memory.spec 0).clientState s (zeroFillProg ⟨d.maskBase, d.V * d.W⟩))

/-- `realize` certificate for `generalKMaskProg` (`Realizes .exact`, zero local work). -/
theorem generalKMaskProg_realizes :
    Realizes .exact generalKMaskProg encGenKMaskArgs wordWords GenKMaskSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact generalKMaskProg encGenKMaskArgs wordWords GenKMaskSafe
      (fun d s =>
        let r := (Memory.spec 0).clientResult s (zeroFillProg ⟨d.maskBase, d.V * d.W⟩)
        let s1 := (Memory.spec 0).clientState s (zeroFillProg ⟨d.maskBase, d.V * d.W⟩)
        iterationWork (fun p : (GenKMaskArgs × ℕ) × ℕ => genKOuterStep (p.1.1, p.2))
          (fun _ _ => 0) (d, r) d.V 0 s1) := by
    unfold generalKMaskProg
    realize [zeroFillProg_realizes, genKOuterStep_realizes]
    all_goals
      rcases h with ⟨hvw, hzf, hit⟩
      first | exact hvw | exact hzf | exact iterationSafe_fst_gk _ _ hit
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le
    (fun p : (GenKMaskArgs × ℕ) × ℕ => genKOuterStep (p.1.1, p.2))
    (fun p s => one_le_memoryCost_genKOuterStep (p.1.1, p.2) s)
    (d, (Memory.spec 0).clientResult s (zeroFillProg ⟨d.maskBase, d.V * d.W⟩)) d.V 0
    ((Memory.spec 0).clientState s (zeroFillProg ⟨d.maskBase, d.V * d.W⟩))
  rw [memoryCost_iterate_fst_gk] at hw
  dsimp only
  unfold generalKMaskProg
  rw [memoryCost_bind']
  omega

end

/-! ### Part 4b: Pure DAWG helpers and `generalKMaskProg_spec` -/

private theorem dawgEdge_depth_lt_gk {T sa : List ℕ} (hsa : IsSuffixArray T.reverse sa)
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

private theorem sepNode_unique_str_gk {k : ℕ} [Nonempty (Fin k)] {S' : Fin k → List ℕ}
    {seps : Fin k → ℕ} (hsep : HasUniqueEndMarkers S' seps) :
    let T := concatStrings S'
    let sa := suffixArray T.reverse
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    let raw := rawDawgEdges T.reverse sa t
    ∀ v, dawgReachable T.reverse t seps raw v → isSepNodeBool T.reverse t seps v = true →
      ∃ j : Fin k,
        t.rep.getD v 0 = T.length - 1 - (stringOffset S' j + ((S' j).length - 1)) ∧
        ∀ i : Fin k, shortestNodeStr T.reverse t v <:+: S' i ↔ i = j := by
  dsimp only
  intro v hrv hsf
  set T := concatStrings S'
  set sa := suffixArray T.reverse
  set t := buildLCPTree T.length sa (lcpArray T.reverse sa) with ht_def
  set raw := rawDawgEdges T.reverse sa t
  have hT_pos : 0 < T.length := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
    obtain ⟨body, hSi⟩ := hsep.ends_with i₀
    have h1 : 0 < (S' i₀).length := by rw [hSi]; simp
    have h2 := stringOffset_add_length_le S' i₀
    change stringOffset S' i₀ + (S' i₀).length ≤ T.length at h2; omega
  have hsa := isSuffixArray_suffixArray T.reverse
  have hspec := buildLCPTree_spec hsa (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [List.length_reverse, ← ht_def] at hspec
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  obtain ⟨_, hiso_v, _, _, _, _, hocc⟩ := hiso
  have hv_lt : v < t.numNodes := (hiso_v v hrv).1
  have hsep_v : isSepNode T.reverse t seps v := isSepNodeBool_eq_true.mp hsf
  have hv0 : 0 < v := hsep_v.1
  obtain ⟨j, hj⟩ := hsep_v.2
  have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt
  have hrep_lt : t.rep.getD v 0 < T.length := by
    have := hnd.1; have := hnd.2.2.2.2.2.2.1; omega
  have hT_at : T[T.length - 1 - t.rep.getD v 0]'(by omega) = seps j := by
    have hrl : t.rep.getD v 0 < T.reverse.length := by rw [List.length_reverse]; exact hrep_lt
    rw [← List.getElem_reverse hrl]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl] at hj
    exact hj
  -- Locate position `T.length - 1 - t.rep.getD v 0` inside `concatStrings S'`
  obtain ⟨⟨j', r⟩, ⟨hr_lt, hpos_eq⟩, _⟩ :=
    concatStrings_locate S' (show T.length - 1 - t.rep.getD v 0 < T.length by omega)
  dsimp only at hr_lt hpos_eq
  have hget_j' : (S' j')[r]'hr_lt = seps j := by
    have h1 := getElem_concatStrings_at S' j' hr_lt
    have h2 : T[T.length - 1 - t.rep.getD v 0]'(by omega) =
        T[stringOffset S' j' + r]'(by
          have := stringOffset_add_length_le S' j'
          change stringOffset S' j' + (S' j').length ≤ T.length at this; omega) := by
      congr 1; exact hpos_eq.symm
    rw [← h1, ← h2]; exact hT_at
  obtain ⟨hj_eq, hr_eq⟩ := hsep.unique_occ j j' r hr_lt hget_j'
  subst j'
  -- `seps j` occurs in `shortestNodeStr v`
  have hsep_in_s : seps j ∈ shortestNodeStr T.reverse t v := by
    have h1 := (hocc v (shortestNodeStr T.reverse t v) hv0 hrv
      (by rw [familyNodeClass_eq_endPosClass]; exact mem_endPosClass_self S' _)).2
    have hlen_pos : 0 < (shortestNodeStr T.reverse t v).length := by
      rw [shortestNodeStr_of_ne_zero T.reverse t (by omega)]
      simp only [List.length_reverse, List.length_take, List.length_drop, List.length_reverse]
      have := hnd.2.2.2.2.2.2.1; have := hnd.2.2.1; omega
    have hlen_le : (shortestNodeStr T.reverse t v).length ≤ T.length - t.rep.getD v 0 := by
      have hle := (hocc v (shortestNodeStr T.reverse t v) hv0 hrv
        (by rw [familyNodeClass_eq_endPosClass]; exact mem_endPosClass_self S' _)).1
      have := hnd.2.2.2.2.2.2.1; omega
    have hlast : (shortestNodeStr T.reverse t v)[(shortestNodeStr T.reverse t v).length - 1]'
        (by omega) = seps j := by
      have hget := congrArg (fun l => l[(shortestNodeStr T.reverse t v).length - 1]?) h1
      have hT_eq : (concatStrings S').length = T.length := rfl
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_take_of_lt (by omega),
        List.getElem?_drop,
        show (concatStrings S').length - t.rep.getD v 0 - (shortestNodeStr T.reverse t v).length +
          ((shortestNodeStr T.reverse t v).length - 1) = T.length - 1 - t.rep.getD v 0 by
            rw [hT_eq]; omega,
        List.getElem?_eq_getElem (by rw [hT_eq]; omega)] at hget
      change some ((shortestNodeStr T.reverse t v)[_]'(by omega)) =
        some (T[T.length - 1 - t.rep.getD v 0]'(by omega)) at hget
      rw [hT_at] at hget; exact Option.some.inj hget
    rw [← hlast]; exact List.getElem_mem _
  refine ⟨j, by omega, fun i => ⟨fun hsub => ?_, ?_⟩⟩
  · have hmem : seps j ∈ S' i := by
      obtain ⟨pre, suf, hps⟩ := hsub; rw [← hps]; simp [hsep_in_s]
    obtain ⟨pos, hpos, hget⟩ := List.getElem_of_mem hmem
    exact (hsep.unique_occ j i pos hpos hget).1
  · intro hij; rw [hij]
    obtain ⟨i', hi'⟩ := mem_substrSetFamily_iff_exists.mp (hiso_v v hrv).2.1
    have hmem : seps j ∈ S' i' := by
      obtain ⟨pre, suf, hps⟩ := hi'; rw [← hps]
      exact List.mem_append_left suf (List.mem_append_right pre hsep_in_s)
    obtain ⟨pos, hpos, hget⟩ := List.getElem_of_mem hmem
    have heq := (hsep.unique_occ j i' pos hpos hget).1
    subst i'; exact hi'

private theorem nonsep_infix_step_gk {k : ℕ} [Nonempty (Fin k)] {S' : Fin k → List ℕ}
    {seps : Fin k → ℕ} (hsep : HasUniqueEndMarkers S' seps) :
    let T := concatStrings S'
    let sa := suffixArray T.reverse
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    let raw := rawDawgEdges T.reverse sa t
    let pruned := prunedDawgEdges T.reverse t seps raw
    ∀ v, dawgReachable T.reverse t seps raw v → isSepNodeBool T.reverse t seps v = false →
      ∀ i : Fin k,
        shortestNodeStr T.reverse t v <:+: S' i ↔
          ∃ c z, (v, c, z) ∈ pruned ∧ dawgReachable T.reverse t seps raw z ∧
            shortestNodeStr T.reverse t z <:+: S' i := by
  dsimp only
  intro v hrv hnsf i
  set T := concatStrings S'
  set sa := suffixArray T.reverse
  set t := buildLCPTree T.length sa (lcpArray T.reverse sa) with ht_def
  set raw := rawDawgEdges T.reverse sa t
  set pruned := prunedDawgEdges T.reverse t seps raw
  have hT_pos : 0 < T.length := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
    obtain ⟨body, hSi⟩ := hsep.ends_with i₀
    have h1 : 0 < (S' i₀).length := by rw [hSi]; simp
    have h2 := stringOffset_add_length_le S' i₀
    change stringOffset S' i₀ + (S' i₀).length ≤ T.length at h2; omega
  have hsa := isSuffixArray_suffixArray T.reverse
  have hspec := buildLCPTree_spec hsa (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [List.length_reverse, ← ht_def] at hspec
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  obtain ⟨_, hiso_v, _, hiso_surj, hiso_edge, _, hocc⟩ := hiso
  set w := shortestNodeStr T.reverse t v
  have hw_in : w ∈ familyNodeClass S' t v := by
    rw [familyNodeClass_eq_endPosClass]; exact mem_endPosClass_self S' w
  constructor
  · intro hsub
    by_cases hwnil : w = []
    · obtain ⟨body, hSi⟩ := hsep.ends_with i
      have hne_Si : S' i ≠ [] := by rw [hSi]; simp
      cases hSi_c : S' i with
      | nil => exact absurd hSi_c hne_Si
      | cons c rest =>
        have hwc_sub : w ++ [c] <:+: S' i := ⟨[], rest, by simp [hwnil, hSi_c]⟩
        have hwc_fam : w ++ [c] ∈ substrSetFamily S' :=
          mem_substrSetFamily_iff.mpr (Or.inr ⟨i, hwc_sub⟩)
        have hedge_S : (familyNodeClass S' t v, c, endPosClass S' (w ++ [c])) ∈ dawgEdges S' := by
          rw [familyNodeClass_eq_endPosClass]
          exact mem_dawgEdges_iff.mpr ⟨w, c, (hiso_v v hrv).2.1, hwc_fam, rfl⟩
        obtain ⟨z, hrz, hfz⟩ := hiso_surj (endPosClass S' (w ++ [c]))
          (mem_dawgVertices_iff.mpr ⟨w ++ [c], hwc_fam, rfl⟩)
        have hpr : (v, c, z) ∈ pruned := (hiso_edge v c z hrv).mpr ⟨hrz, hfz.symm ▸ hedge_S⟩
        have hzs_ep : endPos S' (shortestNodeStr T.reverse t z) = endPos S' (w ++ [c]) :=
          endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S' t z ▸ hfz)
        have hzs_sub : shortestNodeStr T.reverse t z <:+: S' i := by
          have hep : (i, (w ++ [c]).length) ∈ endPos S' (w ++ [c]) := by
            rw [mem_endPos_iff]; refine ⟨by simp [hwnil, hSi_c], ⟨[], by simp [hwnil, hSi_c]⟩⟩
          obtain ⟨_, hsuf'⟩ := mem_endPos_iff.mp (hzs_ep.symm ▸ hep)
          exact hsuf'.isInfix.trans (List.take_prefix _ _).isInfix
        exact ⟨c, z, hpr, hrz, hSi_c ▸ hzs_sub⟩
    · obtain ⟨pre, suf, hps⟩ := hsub
      have hsuf_ne : suf ≠ [] := by
        intro hsnil; subst hsnil; rw [List.append_nil] at hps
        obtain ⟨body, hSi⟩ := hsep.ends_with i
        have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hwnil
        have hlast_w : w[w.length - 1]'(by omega) = seps i := by
          have hlen_eq : pre.length + w.length = body.length + 1 := by
            have := congrArg List.length (hps.trans hSi); simp at this; omega
          have hget := congrArg (fun l => l[body.length]?) (hps.trans hSi)
          rw [List.getElem?_append_right (by omega),
            show body.length - pre.length = w.length - 1 by omega,
            List.getElem?_eq_getElem (by omega), List.getElem?_append_right le_rfl] at hget
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
          exact hget
        have hv0 : 0 < v := by
          by_contra hvz
          have hveq : v = 0 := by omega
          subst hveq; exact hwnil (shortestNodeStr_zero T.reverse t)
        have hocc_v := hocc v w hv0 hrv hw_in
        have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 (hiso_v v hrv).1
        have hrep_lt : t.rep.getD v 0 < T.length := by
          have := hnd.1; have := hnd.2.2.2.2.2.2.1; omega
        have hv_sep : isSepNode T.reverse t seps v := by
          refine ⟨hv0, i, ?_⟩
          have hget := congrArg (fun l => l[w.length - 1]?) hocc_v.2
          rw [List.getElem?_eq_getElem (by omega), hlast_w, List.getElem?_take_of_lt (by omega),
            List.getElem?_drop,
            show (concatStrings S').length - t.rep.getD v 0 - w.length + (w.length - 1) =
              T.length - 1 - t.rep.getD v 0 by
                have := hnd.2.2.2.2.2.2.1; have := hocc_v.1; dsimp only [T] at *; omega,
            List.getElem?_eq_getElem (by dsimp only [T] at hrep_lt ⊢; omega)] at hget
          have hT_eq := Option.some.inj hget
          have hrl : t.rep.getD v 0 < T.reverse.length := by rw [List.length_reverse]; exact hrep_lt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl, Option.getD_some,
            List.getElem_reverse]
          exact hT_eq.symm
        exact absurd (isSepNodeBool_eq_true.mpr hv_sep) (by rw [hnsf]; decide)
      cases hsuf_c : suf with
      | nil => exact absurd hsuf_c hsuf_ne
      | cons c rest =>
        have hwc_sub : w ++ [c] <:+: S' i := ⟨pre, rest, by
          rw [hsuf_c] at hps; simpa [List.append_assoc] using hps⟩
        have hwc_fam : w ++ [c] ∈ substrSetFamily S' :=
          mem_substrSetFamily_iff.mpr (Or.inr ⟨i, hwc_sub⟩)
        have hedge_S : (familyNodeClass S' t v, c, endPosClass S' (w ++ [c])) ∈ dawgEdges S' := by
          rw [familyNodeClass_eq_endPosClass]
          exact mem_dawgEdges_iff.mpr ⟨w, c, (hiso_v v hrv).2.1, hwc_fam, rfl⟩
        obtain ⟨z, hrz, hfz⟩ := hiso_surj (endPosClass S' (w ++ [c]))
          (mem_dawgVertices_iff.mpr ⟨w ++ [c], hwc_fam, rfl⟩)
        have hpr : (v, c, z) ∈ pruned := (hiso_edge v c z hrv).mpr ⟨hrz, hfz.symm ▸ hedge_S⟩
        have hzs_ep : endPos S' (shortestNodeStr T.reverse t z) = endPos S' (w ++ [c]) :=
          endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S' t z ▸ hfz)
        have hzs_sub : shortestNodeStr T.reverse t z <:+: S' i := by
          have hep : (i, pre.length + (w ++ [c]).length) ∈ endPos S' (w ++ [c]) := by
            rw [mem_endPos_iff]
            have hlen_le : pre.length + (w ++ [c]).length ≤ (S' i).length := by
              have := congrArg List.length hps; rw [hsuf_c] at this; simp at this ⊢; omega
            refine ⟨hlen_le, ⟨pre, ?_⟩⟩
            rw [← hps, hsuf_c, show pre ++ w ++ c :: rest = (pre ++ (w ++ [c])) ++ rest by
              simp [List.append_assoc],
              List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
          obtain ⟨_, hsuf'⟩ := mem_endPos_iff.mp (hzs_ep.symm ▸ hep)
          exact hsuf'.isInfix.trans (List.take_prefix _ _).isInfix
        exact ⟨c, z, hpr, hrz, hzs_sub⟩
  · rintro ⟨c, z, hpr, hrz, hzs⟩
    obtain ⟨_, hedge_S⟩ := (hiso_edge v c z hrv).mp hpr
    obtain ⟨u', c', _, _, heq⟩ := mem_dawgEdges_iff.mp hedge_S
    simp only [Prod.mk.injEq] at heq
    have hwc_ep : endPos S' (w ++ [c]) = endPos S' (shortestNodeStr T.reverse t z) := by
      have h1 := endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S' t v ▸ heq.1)
      have h2 := endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S' t z ▸ heq.2.2)
      rw [heq.2.1]; exact (endPos_concat_congr h1 c').trans h2.symm
    obtain ⟨pre, suf, hps⟩ := hzs
    have hep_z : (i, pre.length + (shortestNodeStr T.reverse t z).length) ∈
        endPos S' (shortestNodeStr T.reverse t z) := by
      rw [mem_endPos_iff]; dsimp only
      refine ⟨by have := congrArg List.length hps; simp only [List.length_append] at this; omega,
        ⟨pre, ?_⟩⟩
      rw [← hps, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    obtain ⟨_, hsuf'⟩ := mem_endPos_iff.mp (hwc_ep.symm ▸ hep_z)
    exact (List.prefix_append w [c]).isInfix.trans
      (hsuf'.isInfix.trans (List.take_prefix _ _).isInfix)

private theorem sepNode_rep_eq_gk {k : ℕ} {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    {t : LCPTree} {v : ℕ} (hrep_lt : t.rep.getD v 0 < (concatStrings (appendSeps S seps)).length)
    (hsf : isSepNodeBool (concatStrings (appendSeps S seps)).reverse t seps v = true) :
    ∃ j : Fin k, t.rep.getD v 0 = (concatStrings (appendSeps S seps)).length - 1 -
      (stringOffset (appendSeps S seps) j + (S j).length) := by
  set S' := appendSeps S seps
  set T' := concatStrings S'
  obtain ⟨_, j_sep, hj_sep⟩ := isSepNodeBool_eq_true.mp hsf
  have hT_at : T'[T'.length - 1 - t.rep.getD v 0]'(by omega) = seps j_sep := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
      Option.getD_some, List.getElem_reverse] at hj_sep
    exact hj_sep
  obtain ⟨⟨j', r⟩, ⟨hr, hsum⟩, _⟩ := concatStrings_locate S'
    (show T'.length - 1 - t.rep.getD v 0 < T'.length by omega)
  dsimp only at hr hsum
  have hget_at : (S' j')[r]'hr = seps j_sep := by
    rw [← hT_at]; convert (getElem_concatStrings_at S' j' hr).symm using 2; exact hsum.symm
  obtain ⟨hj_eq, hr_eq⟩ := hsep.unique_occ j_sep j' r hr hget_at
  subst j'
  have hlenj : (S' j_sep).length - 1 = (S j_sep).length := by simp [S', appendSeps_apply]
  exact ⟨j_sep, by omega⟩

private theorem genKInnerLoop_spec {w k V E : ℕ} (adjDst maskBase v W om lo hi : ℕ)
    {s₀ s : Memory.State}
    (hdiv_lt_W : ∀ i < k, i / om < W) (hbiw_le : ∀ j, bitsInWord k om j ≤ om)
    (hv_lt : v < V) (hlo_le : lo ≤ hi) (hhi_le : hi ≤ E)
    (hsfr : s.frontier = s₀.frontier)
    (had_disj : adjDst + E ≤ maskBase ∨ maskBase + V * W ≤ adjDst)
    (hframe_ad : ∀ p < E, s.mem (adjDst + p) = s₀.mem (adjDst + p))
    (hz_props : ∀ r, lo ≤ r → r < hi → s₀.mem (adjDst + r) < V ∧ s₀.mem (adjDst + r) ≠ v)
    (hbd : ∀ u < V, ∀ q < W, s.mem (maskBase + u * W + q) < 2 ^ bitsInWord k om q)
    (hzero_v : ∀ q < W, s.mem (maskBase + v * W + q) = 0)
    (hfr_ad : adjDst + E ≤ s₀.frontier) (hfr_mk : maskBase + V * W ≤ s₀.frontier)
    (hfit_ad : Fits w (adjDst + E)) (hfit_mk : Fits w (maskBase + V * W))
    (hfit_om : Fits w (2 ^ om)) :
    let inA : GenKInnerArgs := ⟨adjDst, maskBase, maskBase + v * W, W⟩
    let s_end := (Memory.spec 0).clientState s (genKInnerLoop (inA, (lo, hi)))
    GenKInnerLoopSafe w (inA, (lo, hi)) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (genKInnerLoop (inA, (lo, hi)))) ∧
      memoryCost (genKInnerLoop (inA, (lo, hi))) s ≤ (hi - lo) * (1 + 3 * W) ∧
      s_end.frontier = s₀.frontier ∧
      (∀ a, ¬(maskBase + v * W ≤ a ∧ a < maskBase + v * W + W) → s_end.mem a = s.mem a) ∧
      (∀ q < W, s_end.mem (maskBase + v * W + q) < 2 ^ bitsInWord k om q) ∧
      (∀ i : Fin k,
        (s_end.mem (maskBase + v * W + i.val / om)).testBit (i.val % om) = true ↔
          ∃ r, lo ≤ r ∧ r < hi ∧
            (s.mem (maskBase + s₀.mem (adjDst + r) * W + i.val / om)).testBit (i.val % om) =
              true) := by
  dsimp only
  have hvw_le : v * W + W ≤ V * W := by
    have : (v + 1) * W ≤ V * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  let inA : GenKInnerArgs := ⟨adjDst, maskBase, maskBase + v * W, W⟩
  let InvI : ℕ → ℕ → Memory.State → Prop := fun m p s_m =>
    p = lo + m ∧ s_m.frontier = s₀.frontier ∧
    (∀ a, ¬(maskBase + v * W ≤ a ∧ a < maskBase + v * W + W) → s_m.mem a = s.mem a) ∧
    (∀ q < W, s_m.mem (maskBase + v * W + q) < 2 ^ bitsInWord k om q) ∧
    (∀ i : Fin k,
      (s_m.mem (maskBase + v * W + i.val / om)).testBit (i.val % om) = true ↔
        ∃ r, lo ≤ r ∧ r < lo + m ∧
          (s.mem (maskBase + s₀.mem (adjDst + r) * W + i.val / om)).testBit (i.val % om) = true)
  have hstepI : ∀ m, lo + m < hi → ∀ p s_m, InvI m p s_m →
      GenKInnerStepSafe w (inA, p) s_m ∧
      (Memory.spec w).ValidHistory s_m
        ((Memory.spec w).clientHistory s_m (genKInnerStep (inA, p))) ∧
      memoryCost (genKInnerStep (inA, p)) s_m ≤ 1 + 3 * W ∧
      InvI (m + 1) ((Memory.spec 0).clientResult s_m (genKInnerStep (inA, p)))
        ((Memory.spec 0).clientState s_m (genKInnerStep (inA, p))) := by
    intro m hm p s_m hInv
    obtain ⟨hp_eq, hsfr_m, hfr_m, hbd_m, hbit_m⟩ := hInv
    subst p
    have had_eq : s_m.mem (adjDst + (lo + m)) = s₀.mem (adjDst + (lo + m)) := by
      rw [hfr_m _ (by omega)]; exact hframe_ad _ (by omega)
    set z := s₀.mem (adjDst + (lo + m))
    obtain ⟨hz_lt, hz_ne_v⟩ := hz_props (lo + m) (by omega) hm
    have hdisj_vz : maskBase + v * W + W ≤ maskBase + z * W ∨
        maskBase + z * W + W ≤ maskBase + v * W := by
      rcases Nat.lt_or_gt_of_ne hz_ne_v with hlt | hgt
      · right; have : (z + 1) * W ≤ v * W := Nat.mul_le_mul_right W (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · left; have : (v + 1) * W ≤ z * W := Nat.mul_le_mul_right W (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hzw_le : z * W + W ≤ V * W := by
      have : (z + 1) * W ≤ V * W := Nat.mul_le_mul_right W (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have hzm_eq : ∀ q < W, s_m.mem (maskBase + z * W + q) = s.mem (maskBase + z * W + q) :=
      fun q hq => hfr_m _ (by omega)
    obtain ⟨hsf_or, hv_or, hmc_or, hfr_or, hmod_or, hdone_or⟩ :=
      bitOrSliceProg_spec (w := w) (om := om) ⟨maskBase + v * W, maskBase + z * W, W⟩ (s₀ := s_m)
        hdisj_vz (by dsimp only; omega) (by dsimp only; omega)
        (hfit_mk.of_le (by dsimp only; omega)) (hfit_mk.of_le (by dsimp only; omega))
        hfit_om
        (fun q hq => lt_of_lt_of_le (hbd_m q hq) (Nat.pow_le_pow_right (by omega) (hbiw_le q)))
        (fun q hq => by
          rw [hzm_eq q hq]
          exact lt_of_lt_of_le (hbd z hz_lt q hq) (Nat.pow_le_pow_right (by omega) (hbiw_le q)))
    obtain ⟨s_next, hs_next_def⟩ : ∃ s_next, (Memory.spec 0).clientState s_m
        (bitOrSliceProg ⟨maskBase + v * W, maskBase + z * W, W⟩) = s_next := ⟨_, rfl⟩
    rw [hs_next_def] at hfr_or hmod_or hdone_or
    have hstI : (Memory.spec 0).clientState s_m (genKInnerStep (inA, lo + m)) = s_next := by
      unfold genKInnerStep; dsimp only [inA]
      rw [clientState_bind_read, had_eq, clientState_bind, hs_next_def, clientState_pure]
    have hresI : (Memory.spec 0).clientResult s_m (genKInnerStep (inA, lo + m)) = lo + m + 1 := by
      unfold genKInnerStep; dsimp only [inA]
      rw [clientResult_bind_read, had_eq, clientResult_bind, hs_next_def, clientResult_pure]
    refine ⟨by dsimp only [GenKInnerStepSafe, inA]; rw [had_eq]
               exact ⟨hfit_ad.of_le (by omega), hfit_mk.of_le (by omega),
                 hfit_ad.of_le (by omega), hsf_or⟩,
      by unfold genKInnerStep; dsimp only [inA]
         refine validHistory_read_bind (by omega) ?_; rw [had_eq]
         exact validHistory_bind_step hv_or (validHistory_pure w _ _),
      by unfold genKInnerStep; dsimp only [inA]
         rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, had_eq,
           memoryCost_bind', memoryCost_pure]; dsimp only at hmc_or; omega,
      by rw [hstI, hresI]
         refine ⟨by omega, hfr_or.trans hsfr_m, fun a ha => (hmod_or a ha).trans (hfr_m a ha),
           fun q hq => by
             rw [hdone_or q hq, hzm_eq q hq]
             exact lor_lt_two_pow (hbd_m q hq) (hbd z hz_lt q hq),
           fun i => ?_⟩
         have hqi := hdiv_lt_W i.val i.isLt
         rw [hdone_or _ hqi, hzm_eq _ hqi, Nat.testBit_or, Bool.or_eq_true, hbit_m i]
         constructor
         · rintro (⟨r, hr1, hr2, hrt⟩ | hzt)
           · exact ⟨r, hr1, by omega, hrt⟩
           · exact ⟨lo + m, by omega, by omega, hzt⟩
         · rintro ⟨r, hr1, hr2, hrt⟩
           rcases Nat.lt_succ_iff_lt_or_eq.mp (show r < (lo + m) + 1 by omega) with hlt | rfl
           · exact Or.inl ⟨r, hr1, hlt, hrt⟩
           · exact Or.inr hrt⟩
  have hloopI : ∀ t_rem m, lo + m + t_rem ≤ hi → ∀ p s_m, InvI m p s_m →
      iterationSafe genKInnerStep GenKInnerStepSafe w inA t_rem p s_m ∧
      (Memory.spec w).ValidHistory s_m
        ((Memory.spec w).clientHistory s_m (iterate genKInnerStep inA t_rem p)) ∧
      memoryCost (iterate genKInnerStep inA t_rem p) s_m ≤ t_rem * (1 + 3 * W) ∧
      InvI (m + t_rem) ((Memory.spec 0).clientResult s_m (iterate genKInnerStep inA t_rem p))
        ((Memory.spec 0).clientState s_m (iterate genKInnerStep inA t_rem p)) := by
    intro t_rem; induction t_rem with
    | zero =>
      intro m _ p s_m hi'
      exact ⟨trivial, validHistory_pure w _ _,
        by dsimp only [iterate]; rw [memoryCost_pure]; exact Nat.zero_le _,
        by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]; exact hi'⟩
    | succ t_rem ih =>
      intro m hm p s_m hi'
      obtain ⟨hs1, hv1, hc1, hi1⟩ := hstepI m (by omega) p s_m hi'
      obtain ⟨hs2, hv2, hc2, hi2⟩ := ih (m + 1) (by omega) _ _ hi1
      refine ⟨⟨hs1, hs2⟩, by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
        by dsimp only [iterate]; rw [memoryCost_bind', Nat.succ_mul]; omega,
        by dsimp only [iterate]; rw [clientResult_bind, clientState_bind,
             show m + (t_rem + 1) = m + 1 + t_rem by omega]; exact hi2⟩
  obtain ⟨hsfI, hvI, hmcI, _, hfrI, hmodI, hbdI, hbitI⟩ :=
    hloopI (hi - lo) 0 (by omega) lo s
      ⟨(Nat.add_zero lo).symm, hsfr, fun _ _ => rfl, fun q hq => hbd v hv_lt q hq,
       fun i => by
         rw [hzero_v _ (hdiv_lt_W i.val i.isLt), Nat.zero_testBit]
         simp only [Bool.false_eq_true, false_iff, not_exists, not_and]; intro r h1 h2; omega⟩
  rw [Nat.zero_add, Nat.add_sub_of_le hlo_le] at hbitI
  exact ⟨⟨hlo_le, hsfI⟩, hvI, hmcI, hfrI, hmodI, hbdI, hbitI⟩

public section

/-- **Complete `O((V + E) * W)` Specification of `generalKMaskProg`**:
Populates `maskBase[v * W + j]` (`< 2 ^ bitsInWord k ω j ≤ 2 ^ ω`) for all `v < V`, `j < W` so that
on every reachable DAWG vertex `v` and every `i : Fin k`, bit `i % ω` of word `i / ω` is `true`
iff `shortestNodeStr T'.reverse tTree v <:+: S' i`. -/
theorem generalKMaskProg_spec {w k E : ℕ} [Nonempty (Fin k)] (d : GenKMaskArgs)
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps) {s₀ : Memory.State}
    (hd : GenKMaskDisjoint d (concatStrings (appendSeps S seps)).length E)
    (hom_pos : 1 ≤ d.omegaVal) (hW_eq : d.W = (k + d.omegaVal - 1) / d.omegaVal)
    (hV_eq : d.V = (buildLCPTree (concatStrings (appendSeps S seps)).length
      (suffixArray (concatStrings (appendSeps S seps)).reverse)
      (lcpArray (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse))).numNodes)
    (hsep_mem : ∀ v < d.V, s₀.mem (d.sepFlagBase + v) =
      if isSepNodeBool (concatStrings (appendSeps S seps)).reverse
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps v then 1 else 0)
    (hrep_mem : ∀ v < d.V, s₀.mem (d.repBase + v) =
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))).rep.getD v 0)
    (hrps_mem : ∀ i : Fin k,
      s₀.mem (d.revPosToStrBase +
        ((concatStrings (appendSeps S seps)).length - 1 -
          (stringOffset (appendSeps S seps) i + (S i).length))) = i.val)
    (hah0 : s₀.mem (d.adjHead + 0) = 0)
    (hah_mono : ∀ v < d.V, s₀.mem (d.adjHead + v) ≤ s₀.mem (d.adjHead + (v + 1)))
    (hah_end : s₀.mem (d.adjHead + d.V) ≤ E)
    (hadj_fwd : ∀ u < d.V, ∀ p, s₀.mem (d.adjHead + u) ≤ p → p < s₀.mem (d.adjHead + (u + 1)) →
      (∃ c, (u, c, s₀.mem (d.adjDst + p)) ∈
        prunedDawgEdges (concatStrings (appendSeps S seps)).reverse
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
          (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (buildLCPTree (concatStrings (appendSeps S seps)).length
              (suffixArray (concatStrings (appendSeps S seps)).reverse)
              (lcpArray (concatStrings (appendSeps S seps)).reverse
                (suffixArray (concatStrings (appendSeps S seps)).reverse))))) ∧
      s₀.mem (d.adjDst + p) < d.V)
    (hadj_bwd : ∀ u < d.V, ∀ c y,
      (u, c, y) ∈ prunedDawgEdges (concatStrings (appendSeps S seps)).reverse
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
        (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse)))) →
      ∃ p, s₀.mem (d.adjHead + u) ≤ p ∧ p < s₀.mem (d.adjHead + (u + 1)) ∧
        s₀.mem (d.adjDst + p) = y)
    (htp_lt : ∀ p < d.V, s₀.mem (d.topoBase + p) < d.V)
    (htp_surj : ∀ u < d.V, ∃ p < d.V, s₀.mem (d.topoBase + p) = u)
    (htp_mono : ∀ p₁ p₂, p₁ < p₂ → p₂ < d.V →
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))).depth.getD
        (s₀.mem (d.topoBase + p₁)) 0 ≤
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))).depth.getD
        (s₀.mem (d.topoBase + p₂)) 0)
    (hfr_sf : d.sepFlagBase + d.V ≤ s₀.frontier)
    (hfr_rep : d.repBase + d.V ≤ s₀.frontier)
    (hfr_rps : d.revPosToStrBase + (concatStrings (appendSeps S seps)).length ≤ s₀.frontier)
    (hfr_ah : d.adjHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_ad : d.adjDst + E ≤ s₀.frontier)
    (hfr_tp : d.topoBase + d.V ≤ s₀.frontier)
    (hfr_mk : d.maskBase + d.V * d.W ≤ s₀.frontier)
    (hfit_sf : Fits w (d.sepFlagBase + d.V))
    (hfit_rep : Fits w (d.repBase + d.V))
    (hfit_rps : Fits w (d.revPosToStrBase + (concatStrings (appendSeps S seps)).length))
    (hfit_ah : Fits w (d.adjHead + (d.V + 1)))
    (hfit_ad : Fits w (d.adjDst + E))
    (hfit_tp : Fits w (d.topoBase + d.V))
    (hfit_mk : Fits w (d.maskBase + d.V * d.W))
    (hfit_om : Fits w (2 ^ d.omegaVal)) :
    let S' := appendSeps S seps
    let T' := concatStrings S'
    let sa := suffixArray T'.reverse
    let t := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
    let raw := rawDawgEdges T'.reverse sa t
    let s' := (Memory.spec 0).clientState s₀ (generalKMaskProg d)
    GenKMaskSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (generalKMaskProg d)) ∧
      memoryCost (generalKMaskProg d) s₀ ≤ d.V * d.W + 5 * d.V + E * (1 + 3 * d.W) ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.maskBase ≤ a ∧ a < d.maskBase + d.V * d.W) → s'.mem a = s₀.mem a) ∧
      (∀ v < d.V, ∀ j < d.W, s'.mem (d.maskBase + v * d.W + j) < 2 ^ bitsInWord k d.omegaVal j) ∧
      (∀ v < d.V, dawgReachable T'.reverse t seps raw v → ∀ i : Fin k,
        (s'.mem (d.maskBase + v * d.W + i.val / d.omegaVal)).testBit (i.val % d.omegaVal) = true ↔
          shortestNodeStr T'.reverse t v <:+: S' i) := by
  dsimp only
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set t := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set raw := rawDawgEdges T'.reverse sa t
  set pruned := prunedDawgEdges T'.reverse t seps raw
  have hk_pos : 1 ≤ k := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
    exact Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i₀
  have hW_pos : 1 ≤ d.W := by
    rw [hW_eq]; exact Nat.div_pos (by omega) hom_pos
  have hT_pos : 0 < T'.length := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
    have h1 : 0 < (S' i₀).length := by simp [S', appendSeps_apply]
    have h2 := stringOffset_add_length_le S' i₀
    change stringOffset S' i₀ + (S' i₀).length ≤ T'.length at h2; omega
  have hsa := isSuffixArray_suffixArray T'.reverse
  have hspec := buildLCPTree_spec hsa (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [List.length_reverse, ← ht_def] at hspec
  have hV_pos : 1 ≤ d.V := by rw [hV_eq]; exact hspec.1
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  -- Helper: `idx < k → idx / ω < W` and `idx % ω < bitsInWord k ω (idx / ω)`
  have hdiv_lt_W : ∀ idx < k, idx / d.omegaVal < d.W := fun idx hidx => by
    rw [hW_eq]
    have h1 : idx / d.omegaVal * d.omegaVal ≤ idx := Nat.div_mul_le_self idx d.omegaVal
    have h2 : (idx / d.omegaVal + 1) * d.omegaVal ≤ k + d.omegaVal - 1 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have := Nat.div_le_div_right (c := d.omegaVal) h2
    rw [Nat.mul_div_cancel _ hom_pos] at this; omega
  have hmod_lt_biw : ∀ idx < k, idx % d.omegaVal < bitsInWord k d.omegaVal (idx / d.omegaVal) := by
    intro idx hidx
    rw [bitsInWord_val]
    have hdm := Nat.div_add_mod idx d.omegaVal
    have hlt := Nat.mod_lt idx hom_pos
    split_ifs with hle
    · exact hlt
    · have : idx / d.omegaVal * d.omegaVal = d.omegaVal * (idx / d.omegaVal) := Nat.mul_comm ..
      omega
  have hbiw_le : ∀ j, bitsInWord k d.omegaVal j ≤ d.omegaVal := fun j => by
    rw [bitsInWord_val]; split_ifs with hle
    · exact le_rfl
    · rw [Nat.add_mul, Nat.one_mul] at hle; omega
  -- `topo` bijection
  have htp_inj : ∀ p₁ < d.V, ∀ p₂ < d.V, s₀.mem (d.topoBase + p₁) = s₀.mem (d.topoBase + p₂) →
      p₁ = p₂ := by
    have hsurj : Function.Surjective (fun p : Fin d.V =>
        (⟨s₀.mem (d.topoBase + p.val), htp_lt p.val p.isLt⟩ : Fin d.V)) := fun u => by
      obtain ⟨p, hp, heq⟩ := htp_surj u.val u.isLt; exact ⟨⟨p, hp⟩, Fin.ext heq⟩
    have hinj := Finite.injective_iff_surjective.mpr hsurj
    intro p₁ hp₁ p₂ hp₂ heq
    exact congrArg Fin.val (hinj (a₁ := ⟨p₁, hp₁⟩) (a₂ := ⟨p₂, hp₂⟩) (Fin.ext heq))
  have hah_le : ∀ v ≤ d.V, s₀.mem (d.adjHead + v) ≤ E := fun v hv =>
    le_trans (head_mono_le hah_mono hv le_rfl) hah_end
  have hrep_lt : ∀ v, 0 < v → v < d.V → s₀.mem (d.repBase + v) < T'.length := fun v hv0 hv => by
    rw [hrep_mem v hv]
    have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 (by rw [← hV_eq]; exact hv)
    have := hnd.1; have := hnd.2.2.2.2.2.2.1; omega
  -- Stage 1: zeroFill `V * W` words
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hzero1⟩ :=
    zeroFillProg_spec (w := w) (base := d.maskBase) (len := d.V * d.W) (s₀ := s₀) hfr_mk hfit_mk
  obtain ⟨s₁, hs₁_def⟩ : ∃ s₁, (Memory.spec 0).clientState s₀ (zeroFillProg ⟨d.maskBase,
    d.V * d.W⟩) =
      s₁ := ⟨_, rfl⟩
  rw [hs₁_def] at hfr1 hmod1 hzero1
  -- Stage 2: reverse topological invariant + potential `Φ`
  let Inv : ℕ → ℕ → Memory.State → Prop := fun rem idx s =>
    idx + rem = d.V ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(d.maskBase ≤ a ∧ a < d.maskBase + d.V * d.W) → s.mem a = s₀.mem a) ∧
    (∀ v < d.V, ∀ j < d.W, s.mem (d.maskBase + v * d.W + j) < 2 ^ bitsInWord k d.omegaVal j) ∧
    (∀ j < idx,
      let v := s₀.mem (d.topoBase + (d.V - 1 - j))
      dawgReachable T'.reverse t seps raw v → ∀ i : Fin k,
        (s.mem (d.maskBase + v * d.W + i.val / d.omegaVal)).testBit (i.val % d.omegaVal) = true ↔
          shortestNodeStr T'.reverse t v <:+: S' i) ∧
    (∀ j, idx ≤ j → j < d.V →
      let v := s₀.mem (d.topoBase + (d.V - 1 - j))
      ∀ q < d.W, s.mem (d.maskBase + v * d.W + q) = 0)
  let Φ : ℕ → Memory.State → ℕ := fun idx _ =>
    (1 + 3 * d.W) * ∑ j ∈ Finset.range (d.V - idx),
      let v := s₀.mem (d.topoBase + (d.V - 1 - (idx + j)))
      s₀.mem (d.adjHead + (v + 1)) - s₀.mem (d.adjHead + v)
  have hstep_all : ∀ rem idx s, Inv (rem + 1) idx s →
      GenKOuterStepSafe w (d, idx) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (genKOuterStep (d, idx))) ∧
      Inv rem ((Memory.spec 0).clientResult s (genKOuterStep (d, idx)))
        ((Memory.spec 0).clientState s (genKOuterStep (d, idx))) ∧
      memoryCost (genKOuterStep (d, idx)) s +
          Φ ((Memory.spec 0).clientResult s (genKOuterStep (d, idx)))
            ((Memory.spec 0).clientState s (genKOuterStep (d, idx))) ≤ 5 + Φ idx s := by
    intro rem idx s ⟨hsum, hsfr, hframe, hbd, hdone, hzero_rem⟩
    set pos := d.V - 1 - idx
    set v := s₀.mem (d.topoBase + pos)
    have hpos_lt : pos < d.V := by omega
    have hv_lt : v < d.V := htp_lt pos hpos_lt
    have hv_tp : s.mem (d.topoBase + pos) = v :=
      hframe _ (not_mem_interval_of_disj hd.tp hpos_lt)
    have hv_sf : s.mem (d.sepFlagBase + v) = s₀.mem (d.sepFlagBase + v) :=
      hframe _ (not_mem_interval_of_disj hd.sf hv_lt)
    have hv_rep : s.mem (d.repBase + v) = s₀.mem (d.repBase + v) :=
      hframe _ (not_mem_interval_of_disj hd.rep hv_lt)
    have hv_lo : s.mem (d.adjHead + v) = s₀.mem (d.adjHead + v) :=
      hframe _ (not_mem_interval_of_disj hd.ah (by omega))
    have hv_hi : s.mem (d.adjHead + (v + 1)) = s₀.mem (d.adjHead + (v + 1)) :=
      hframe _ (not_mem_interval_of_disj hd.ah (by omega))
    set lo := s₀.mem (d.adjHead + v)
    set hi := s₀.mem (d.adjHead + (v + 1))
    have hlo_le : lo ≤ hi := hah_mono v hv_lt
    have hhi_le : hi ≤ E := hah_le (v + 1) (by omega)
    have hvw_le : v * d.W + d.W ≤ d.V * d.W := by
      have : (v + 1) * d.W ≤ d.V * d.W := Nat.mul_le_mul_right d.W (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have hphi_split : Φ idx s = (1 + 3 * d.W) * (hi - lo) + Φ (idx + 1) s := by
      dsimp only [Φ]
      have hsub_eq : d.V - idx = (d.V - (idx + 1)) + 1 := by omega
      rw [hsub_eq, Finset.sum_range_succ', Nat.mul_add]
      have h0 : d.V - 1 - (idx + 0) = pos := by omega
      have htail : ∀ j, d.V - 1 - (idx + (j + 1)) = d.V - 1 - (idx + 1 + j) := fun j => by omega
      simp only [h0, htail]
      dsimp only [lo, hi, v]; rw [Nat.add_comm]
    by_cases hsf1_eq : s₀.mem (d.sepFlagBase + v) = 1
    · -- Case 1: separator vertex
      have hsf_bool : isSepNodeBool T'.reverse t seps v = true := by
        have h := hsep_mem v hv_lt
        cases hb : isSepNodeBool T'.reverse t seps v
        · rw [hb] at h; simp at h; omega
        · rfl
      have hv_pos : 0 < v := (isSepNodeBool_eq_true.mp hsf_bool).1
      have hrv_lt : s₀.mem (d.repBase + v) < T'.length := hrep_lt v hv_pos hv_lt
      have hv_rps : s.mem (d.revPosToStrBase + s₀.mem (d.repBase + v)) =
          s₀.mem (d.revPosToStrBase + s₀.mem (d.repBase + v)) :=
        hframe _ (not_mem_interval_of_disj hd.rps hrv_lt)
      have hstr_lt : s₀.mem (d.revPosToStrBase + s₀.mem (d.repBase + v)) < k := by
        have hrep_v : s₀.mem (d.repBase + v) = t.rep.getD v 0 := hrep_mem v hv_lt
        obtain ⟨j_sep, hj_rep⟩ := sepNode_rep_eq_gk hsep (hrep_v ▸ hrv_lt) hsf_bool
        rw [hrep_v, hj_rep, hrps_mem j_sep]; exact j_sep.isLt
      set strIdx := s₀.mem (d.revPosToStrBase + s₀.mem (d.repBase + v))
      have hwIdx_lt : strIdx / d.omegaVal < d.W := hdiv_lt_W strIdx hstr_lt
      have hbIdx_lt : strIdx % d.omegaVal < bitsInWord k d.omegaVal (strIdx / d.omegaVal) :=
        hmod_lt_biw strIdx hstr_lt
      have hsh_lt_biw : (1 : ℕ) <<< (strIdx % d.omegaVal) <
          2 ^ bitsInWord k d.omegaVal (strIdx / d.omegaVal) := by
        rw [shiftLeft_one_eq_two_pow]; exact Nat.pow_lt_pow_right (by omega) hbIdx_lt
      have hsh_lt_om : (1 : ℕ) <<< (strIdx % d.omegaVal) < 2 ^ d.omegaVal :=
        lt_of_lt_of_le hsh_lt_biw (Nat.pow_le_pow_right (by omega) (hbiw_le _))
      have hst : (Memory.spec 0).clientState s (genKOuterStep (d, idx)) =
          ⟨Function.update s.mem (d.maskBase + v * d.W + strIdx / d.omegaVal)
            (1 <<< (strIdx % d.omegaVal)), s.frontier⟩ := by
        unfold genKOuterStep; dsimp only
        rw [clientState_bind_read, hv_tp, clientState_bind_read, hv_sf, ite_eq_left hsf1_eq,
          clientState_bind_read, hv_rep, clientState_bind_read, hv_rps, clientState_bind_write,
          clientState_pure]
      have hres : (Memory.spec 0).clientResult s (genKOuterStep (d, idx)) = idx + 1 := by
        unfold genKOuterStep; dsimp only
        rw [clientResult_bind_read, hv_tp, clientResult_bind_read, hv_sf, ite_eq_left hsf1_eq,
          clientResult_bind_read, hv_rep, clientResult_bind_read, hv_rps, clientResult_bind_write,
          clientResult_pure]
      refine ⟨by dsimp only [GenKOuterStepSafe]; rw [hv_tp, hv_sf, hv_rep, hv_rps]
                 exact ⟨hV_pos, by omega, by omega, hfit_om.of_le (by
                     have := Nat.two_pow_pos d.omegaVal; omega),
                   hfit_tp.of_le (by omega), hfit_sf.of_le (by omega), hfit_tp.of_le (by omega),
                   fun _ => ⟨hfit_rep.of_le (by omega), hfit_rps.of_le (by omega),
                     hfit_mk.of_le (by omega), hfit_om.of_le (le_of_lt hsh_lt_om)⟩,
                   fun hne => absurd hsf1_eq hne⟩,
        by unfold genKOuterStep; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hv_tp]
           refine validHistory_read_bind (by omega) ?_; rw [hv_sf, ite_eq_left hsf1_eq]
           refine validHistory_read_bind (by omega) ?_; rw [hv_rep]
           refine validHistory_read_bind (by omega) ?_; rw [hv_rps]
           exact validHistory_write_bind (by omega) (hfit_om.of_le (le_of_lt hsh_lt_om))
             (validHistory_pure w _ _),
        by rw [hst, hres]
           refine ⟨by omega, hsfr, fun a ha => ?_, fun u hu q hq => ?_, fun j hj hrv_j i => ?_,
             fun j hj1 hj2 q hq => ?_⟩
           · have hne_a : a ≠ d.maskBase + v * d.W + strIdx / d.omegaVal := fun heq => by
               have h0 := Nat.zero_le (strIdx / d.omegaVal)
               have h1 : d.maskBase ≤ d.maskBase + v * d.W + strIdx / d.omegaVal := by omega
               have h2 : d.maskBase + v * d.W + strIdx / d.omegaVal < d.maskBase + d.V * d.W := by
                 have : strIdx / d.omegaVal < d.W := hwIdx_lt; omega
               exact ha ⟨heq ▸ h1, heq ▸ h2⟩
             dsimp only; rw [Function.update_of_ne hne_a]; exact hframe a ha
           · dsimp only
             by_cases heq : d.maskBase + u * d.W + q = d.maskBase + v * d.W + strIdx / d.omegaVal
             · rw [heq, Function.update_self]
               have hu_eq : u = v ∧ q = strIdx / d.omegaVal := by
                 have : d.W * u + q = d.W * v + strIdx / d.omegaVal := by
                   rw [Nat.mul_comm d.W u, Nat.mul_comm d.W v]; omega
                 have hdiv := congrArg (· / d.W) this
                 have hmod := congrArg (· % d.W) this
                 rw [Nat.mul_add_div hW_pos, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt hq,
                   Nat.div_eq_of_lt hwIdx_lt, Nat.add_zero, Nat.add_zero] at hdiv
                 rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hq,
                   Nat.mod_eq_of_lt hwIdx_lt] at hmod
                 exact ⟨hdiv, hmod⟩
               rw [hu_eq.2]; exact hsh_lt_biw
             · rw [Function.update_of_ne heq]; exact hbd u hu q hq
           · dsimp only
             rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
             · have hne_v : s₀.mem (d.topoBase + (d.V - 1 - j)) ≠ v := fun heq => by
                 have := htp_inj _ (by omega) _ hpos_lt heq; omega
               have hne_addr : d.maskBase + s₀.mem (d.topoBase + (d.V - 1 - j)) * d.W +
                   i.val / d.omegaVal ≠ d.maskBase + v * d.W + strIdx / d.omegaVal := fun heq => by
                 have hmul : d.W * s₀.mem (d.topoBase + (d.V - 1 - j)) + i.val / d.omegaVal =
                     d.W * v + strIdx / d.omegaVal := by
                   rw [Nat.mul_comm d.W, Nat.mul_comm d.W]; omega
                 have hdiv := congrArg (· / d.W) hmul
                 rw [Nat.mul_add_div hW_pos, Nat.mul_add_div hW_pos,
                   Nat.div_eq_of_lt (hdiv_lt_W i.val i.isLt), Nat.div_eq_of_lt hwIdx_lt,
                   Nat.add_zero, Nat.add_zero] at hdiv
                 exact hne_v hdiv
               rw [Function.update_of_ne hne_addr]; exact hdone j hlt hrv_j i
             · obtain ⟨j₀, hj₀_rep, hj₀_iff⟩ := sepNode_unique_str_gk hsep v hrv_j hsf_bool
               rw [← ht_def] at hj₀_rep hj₀_iff
               have hstr_eq : strIdx = j₀.val := by
                 dsimp only [strIdx]
                 rw [hrep_mem v hv_lt, hj₀_rep]
                 have hlenj : (S' j₀).length - 1 = (S j₀).length := by simp [S', appendSeps_apply]
                 rw [hlenj]; exact hrps_mem j₀
               rw [hj₀_iff i, hstr_eq]
               by_cases hwi : i.val / d.omegaVal = j₀.val / d.omegaVal
               · rw [hwi, Function.update_self, testBit_shiftLeft_one, decide_eq_true_eq]
                 constructor
                 · intro hmod
                   exact Fin.ext (by
                     rw [← Nat.div_add_mod i.val d.omegaVal, ← Nat.div_add_mod j₀.val d.omegaVal,
                       hwi, hmod])
                 · rintro rfl; rfl
               · have hne_wi : d.maskBase + v * d.W + i.val / d.omegaVal ≠
                     d.maskBase + v * d.W + j₀.val / d.omegaVal := by omega
                 rw [Function.update_of_ne hne_wi,
                   hzero_rem j le_rfl (by omega) _ (hdiv_lt_W i.val i.isLt), Nat.zero_testBit]
                 simp only [Bool.false_eq_true, false_iff]
                 intro heq; subst heq; exact hwi rfl
           · dsimp only
             have hne_v : s₀.mem (d.topoBase + (d.V - 1 - j)) ≠ v := fun heq => by
               have := htp_inj _ (by omega) _ hpos_lt heq; omega
             have hne_addr : d.maskBase + s₀.mem (d.topoBase + (d.V - 1 - j)) * d.W + q ≠
                 d.maskBase + v * d.W + strIdx / d.omegaVal := fun heq => by
               have hmul : d.W * s₀.mem (d.topoBase + (d.V - 1 - j)) + q =
                   d.W * v + strIdx / d.omegaVal := by
                 rw [Nat.mul_comm d.W, Nat.mul_comm d.W]; omega
               have hdiv := congrArg (· / d.W) hmul
               rw [Nat.mul_add_div hW_pos, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt hq,
                 Nat.div_eq_of_lt hwIdx_lt, Nat.add_zero, Nat.add_zero] at hdiv
               exact hne_v hdiv
             rw [Function.update_of_ne hne_addr]; exact hzero_rem j (by omega) hj2 q hq,
        by have hphi_eq : Φ (idx + 1) ((Memory.spec 0).clientState s (genKOuterStep (d, idx))) =
               Φ (idx + 1) s := rfl
           rw [hres, hphi_eq, hphi_split]
           unfold genKOuterStep; dsimp only
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_tp,
             memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_sf,
             ite_eq_left hsf1_eq,
             memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_rep,
             memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_rps,
             memoryCost_bind', memoryCost_write, memoryCost_pure]
           omega⟩
    · -- Case 2: non-separator vertex — OR all outgoing children `z` in `[lo, hi)`
      have hsf_bool : isSepNodeBool T'.reverse t seps v = false := by
        have h := hsep_mem v hv_lt
        cases hb : isSepNodeBool T'.reverse t seps v
        · rfl
        · rw [hb] at h; simp at h; omega
      let inA : GenKInnerArgs := ⟨d.adjDst, d.maskBase, d.maskBase + v * d.W, d.W⟩
      obtain ⟨hsfI, hvI, hmcI, hfrI, hmodI, hbdI, hbitI⟩ :=
        genKInnerLoop_spec (w := w) (k := k) (V := d.V) (E := E)
          d.adjDst d.maskBase v d.W d.omegaVal lo hi (s₀ := s₀) (s := s)
          hdiv_lt_W hbiw_le hv_lt hlo_le hhi_le hsfr hd.ad
          (fun p hp => hframe _ (not_mem_interval_of_disj hd.ad hp))
          (fun r hr1 hr2 => by
            obtain ⟨⟨c, hc_pr⟩, hz_lt⟩ := hadj_fwd v hv_lt r hr1 hr2
            have hdepth_lt := dawgEdge_depth_lt_gk hsa hT_pos (List.mem_of_mem_filter hc_pr)
            dsimp only at hdepth_lt; rw [← ht_def] at hdepth_lt
            refine ⟨hz_lt, fun heq => ?_⟩
            change t.depth.getD v 0 < t.depth.getD (s₀.mem (d.adjDst + r)) 0 at hdepth_lt
            rw [heq] at hdepth_lt; omega)
          hbd (fun q hq => hzero_rem idx le_rfl (by omega) q hq)
          hfr_ad hfr_mk hfit_ad hfit_mk hfit_om
      obtain ⟨s_end, hs_end_def⟩ : ∃ s_end, (Memory.spec 0).clientState s
          (genKInnerLoop (inA, (lo, hi))) = s_end := ⟨_, rfl⟩
      rw [hs_end_def] at hfrI hmodI hbdI hbitI
      have hst : (Memory.spec 0).clientState s (genKOuterStep (d, idx)) = s_end := by
        unfold genKOuterStep; dsimp only
        rw [clientState_bind_read, hv_tp, clientState_bind_read, hv_sf, ite_eq_right hsf1_eq,
          clientState_bind_read, hv_lo, clientState_bind_read, hv_hi, clientState_bind, hs_end_def,
          clientState_pure]
      have hres : (Memory.spec 0).clientResult s (genKOuterStep (d, idx)) = idx + 1 := by
        unfold genKOuterStep; dsimp only
        rw [clientResult_bind_read, hv_tp, clientResult_bind_read, hv_sf, ite_eq_right hsf1_eq,
          clientResult_bind_read, hv_lo, clientResult_bind_read, hv_hi, clientResult_bind,
          hs_end_def, clientResult_pure]
      -- Children `z` of `v` already processed because `t.depth[v] < t.depth[z]`
      have hz_done : ∀ r, lo ≤ r → r < hi → dawgReachable T'.reverse t seps raw v →
          ∀ i : Fin k,
            (s.mem (d.maskBase + s₀.mem (d.adjDst + r) * d.W + i.val / d.omegaVal)).testBit
              (i.val % d.omegaVal) = true ↔
              shortestNodeStr T'.reverse t (s₀.mem (d.adjDst + r)) <:+: S' i := by
        intro r hr1 hr2 hrv_j i
        obtain ⟨⟨c, hc_pr⟩, hz_lt⟩ := hadj_fwd v hv_lt r hr1 hr2
        have hdepth_lt := dawgEdge_depth_lt_gk hsa hT_pos (List.mem_of_mem_filter hc_pr)
        dsimp only at hdepth_lt; rw [← ht_def] at hdepth_lt
        obtain ⟨p_z, hpz_lt, hpz_eq⟩ := htp_surj _ hz_lt
        have hpz_gt : pos < p_z := by
          by_contra hle
          rcases Nat.lt_or_eq_of_le (show p_z ≤ pos by omega) with hlt | rfl
          · have hm := htp_mono p_z pos hlt hpos_lt
            change t.depth.getD (s₀.mem (d.topoBase + p_z)) 0 ≤
              t.depth.getD (s₀.mem (d.topoBase + pos)) 0 at hm
            rw [hpz_eq] at hm
            change t.depth.getD (s₀.mem (d.adjDst + r)) 0 ≤ t.depth.getD v 0 at hm
            omega
          · change v = s₀.mem (d.adjDst + r) at hpz_eq
            rw [← hpz_eq] at hdepth_lt; omega
        have hrz := (hiso.2.2.2.2.1 v c _ hrv_j).mp hc_pr |>.1
        have hdj := hdone (d.V - 1 - p_z) (by omega)
          (by rw [show d.V - 1 - (d.V - 1 - p_z) = p_z by omega, hpz_eq]; exact hrz) i
        rw [show d.V - 1 - (d.V - 1 - p_z) = p_z by omega, hpz_eq] at hdj
        exact hdj
      refine ⟨by unfold GenKOuterStepSafe; dsimp only; rw [hv_tp, hv_sf, hv_lo, hv_hi]
                 exact ⟨hV_pos, by omega, by omega, hfit_om.of_le (by
                     have := Nat.two_pow_pos d.omegaVal; omega),
                   hfit_tp.of_le (by omega), hfit_sf.of_le (by omega), hfit_tp.of_le (by omega),
                   fun h1 => absurd h1 hsf1_eq,
                   fun _ => ⟨hfit_ah.of_le (by omega), hfit_mk.of_le (by omega), hsfI⟩⟩,
        by unfold genKOuterStep; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hv_tp]
           refine validHistory_read_bind (by omega) ?_; rw [hv_sf, ite_eq_right hsf1_eq]
           refine validHistory_read_bind (by omega) ?_; rw [hv_lo]
           refine validHistory_read_bind (by omega) ?_; rw [hv_hi]
           exact validHistory_bind_step hvI (validHistory_pure w _ _),
        by rw [hst, hres]
           refine ⟨by omega, hfrI, fun a ha => (hmodI a (by omega)).trans (hframe a ha),
             fun u hu q hq => ?_, fun j hj hrv_j i => ?_, fun j hj1 hj2 q hq => ?_⟩
           · by_cases huv : u = v
             · subst huv; exact hbdI q hq
             · have hne : ¬(d.maskBase + v * d.W ≤ d.maskBase + u * d.W + q ∧
                   d.maskBase + u * d.W + q < d.maskBase + v * d.W + d.W) := fun h => by
                 rcases Nat.lt_or_gt_of_ne huv with hlt | hgt
                 · have : (u + 1) * d.W ≤ v * d.W := Nat.mul_le_mul_right d.W (by omega)
                   rw [Nat.add_mul, Nat.one_mul] at this; omega
                 · have : (v + 1) * d.W ≤ u * d.W := Nat.mul_le_mul_right d.W (by omega)
                   rw [Nat.add_mul, Nat.one_mul] at this; omega
               rw [hmodI _ hne]; exact hbd u hu q hq
           · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
             · have hne_v : s₀.mem (d.topoBase + (d.V - 1 - j)) ≠ v := fun heq => by
                 have := htp_inj _ (by omega) _ hpos_lt heq; omega
               have hne : ¬(d.maskBase + v * d.W ≤
                   d.maskBase + s₀.mem (d.topoBase + (d.V - 1 - j)) * d.W + i.val / d.omegaVal ∧
                   d.maskBase + s₀.mem (d.topoBase + (d.V - 1 - j)) * d.W + i.val / d.omegaVal <
                     d.maskBase + v * d.W + d.W) := fun h => by
                 have hqi := hdiv_lt_W i.val i.isLt
                 rcases Nat.lt_or_gt_of_ne hne_v with hlt' | hgt'
                 · have : (s₀.mem (d.topoBase + (d.V - 1 - j)) + 1) * d.W ≤ v * d.W :=
                     Nat.mul_le_mul_right d.W (by omega)
                   rw [Nat.add_mul, Nat.one_mul] at this; omega
                 · have : (v + 1) * d.W ≤ s₀.mem (d.topoBase + (d.V - 1 - j)) * d.W :=
                     Nat.mul_le_mul_right d.W (by omega)
                   have h0 := Nat.zero_le (i.val / d.omegaVal)
                   rw [Nat.add_mul, Nat.one_mul] at this; omega
               rw [hmodI _ hne]; exact hdone j hlt hrv_j i
             · rw [hbitI i, nonsep_infix_step_gk hsep v hrv_j hsf_bool i]
               constructor
               · rintro ⟨r, hr1, hr2, hrt⟩
                 obtain ⟨⟨c, hc_pr⟩, _⟩ := hadj_fwd v hv_lt r hr1 hr2
                 have hrz := (hiso.2.2.2.2.1 v c _ hrv_j).mp hc_pr |>.1
                 exact ⟨c, s₀.mem (d.adjDst + r), hc_pr, hrz, (hz_done r hr1 hr2 hrv_j i).mp hrt⟩
               · rintro ⟨c, z, hpr, _, hzs⟩
                 obtain ⟨r, hr1, hr2, hrd⟩ := hadj_bwd v hv_lt c z hpr
                 exact ⟨r, hr1, hr2, (hz_done r hr1 hr2 hrv_j i).mpr (hrd.symm ▸ hzs)⟩
           · have hne_v : s₀.mem (d.topoBase + (d.V - 1 - j)) ≠ v := fun heq => by
               have := htp_inj _ (by omega) _ hpos_lt heq; omega
             have hne : ¬(d.maskBase + v * d.W ≤
                 d.maskBase + s₀.mem (d.topoBase + (d.V - 1 - j)) * d.W + q ∧
                 d.maskBase + s₀.mem (d.topoBase + (d.V - 1 - j)) * d.W + q <
                   d.maskBase + v * d.W + d.W) := fun h => by
               rcases Nat.lt_or_gt_of_ne hne_v with hlt' | hgt'
               · have : (s₀.mem (d.topoBase + (d.V - 1 - j)) + 1) * d.W ≤ v * d.W :=
                   Nat.mul_le_mul_right d.W (by omega)
                 rw [Nat.add_mul, Nat.one_mul] at this; omega
               · have : (v + 1) * d.W ≤ s₀.mem (d.topoBase + (d.V - 1 - j)) * d.W :=
                   Nat.mul_le_mul_right d.W (by omega)
                 rw [Nat.add_mul, Nat.one_mul] at this; omega
             rw [hmodI _ hne]; exact hzero_rem j (by omega) hj2 q hq,
        by have hphi_eq : Φ (idx + 1) ((Memory.spec 0).clientState s (genKOuterStep (d, idx))) =
               Φ (idx + 1) s := rfl
           rw [hres, hphi_eq, hphi_split]
           unfold genKOuterStep; dsimp only
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_tp,
             memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_sf,
             ite_eq_right hsf1_eq,
             memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_lo,
             memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_hi,
             memoryCost_bind', memoryCost_pure]
           change 1 + (1 + (1 + (1 + (memoryCost (genKInnerLoop (inA, (lo, hi))) s +
             0)))) + _ ≤ _
           have hmcI' : memoryCost (genKInnerLoop (inA, (lo, hi))) s ≤
               (hi - lo) * (1 + 3 * d.W) := hmcI
           have hmul : (hi - lo) * (1 + 3 * d.W) = (1 + 3 * d.W) * (hi - lo) := Nat.mul_comm ..
           omega⟩
  have hInv0 : Inv d.V 0 s₁ :=
    ⟨Nat.zero_add d.V, hfr1, hmod1,
     fun v hv q hq => by
       have hlt : v * d.W + q < d.V * d.W := by
         have : (v + 1) * d.W ≤ d.V * d.W := Nat.mul_le_mul_right d.W (by omega)
         rw [Nat.add_mul, Nat.one_mul] at this; omega
       rw [Nat.add_assoc, hzero1 (v * d.W + q) hlt]; exact Nat.two_pow_pos _,
     fun _ h => absurd h (Nat.not_lt_zero _),
     fun j _ hj q hq => by
       have hv := htp_lt (d.V - 1 - j) (by omega)
       have hlt : s₀.mem (d.topoBase + (d.V - 1 - j)) * d.W + q < d.V * d.W := by
         have : (s₀.mem (d.topoBase + (d.V - 1 - j)) + 1) * d.W ≤ d.V * d.W :=
           Nat.mul_le_mul_right d.W (by omega)
         rw [Nat.add_mul, Nat.one_mul] at this; omega
       rw [Nat.add_assoc]; exact hzero1 _ hlt⟩
  have hsf2 : iterationSafe genKOuterStep GenKOuterStepSafe w d d.V 0 s₁ :=
    iterationSafe_of_stepInv genKOuterStep GenKOuterStepSafe w d Inv
      (fun rem idx s h => let ⟨hsf, _, hinv, _⟩ := hstep_all rem idx s h; ⟨hsf, hinv⟩) hInv0
  have hv2 : (Memory.spec w).ValidHistory s₁
      ((Memory.spec w).clientHistory s₁ (iterate genKOuterStep d d.V 0)) := by
    have aux : ∀ m idx s, Inv m idx s →
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (iterate genKOuterStep d m idx)) := by
      intro m; induction m with
      | zero => intro _ _ _; exact validHistory_pure w _ _
      | succ m ih =>
        intro idx s h; obtain ⟨_, hv_s, hinv_s, _⟩ := hstep_all m idx s h
        exact validHistory_bind_step hv_s (ih _ _ hinv_s)
    exact aux d.V 0 s₁ hInv0
  have hphi0 : Φ 0 s₁ ≤ (1 + 3 * d.W) * E := by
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
      | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty,
        Nat.add_zero]; exact hah0.symm
      | succ m ih =>
        intro hm; rw [Finset.sum_range_succ, ih (by omega)]
        have := hah_mono m (by omega); omega
    rw [hbij_sum, htele d.V le_rfl]
    exact Nat.mul_le_mul_left _ hah_end
  have hmc2 : memoryCost (iterate genKOuterStep d d.V 0) s₁ ≤ 5 * d.V + E * (1 + 3 * d.W) := by
    have h := memoryCost_iterate_le_potential genKOuterStep d Inv Φ 5
      (fun rem idx s hi => let ⟨_, _, hinv, hcost⟩ := hstep_all rem idx s hi; ⟨hinv, hcost⟩)
      d.V 0 s₁ hInv0
    have hmul : (1 + 3 * d.W) * E = E * (1 + 3 * d.W) := Nat.mul_comm ..
    omega
  obtain ⟨hsum_e, hfr_e, hframe_e, hbd_e, hdone_e, _⟩ :=
    iterate_invariant_of genKOuterStep d Inv
      (fun rem idx s hi => (hstep_all rem idx s hi).2.2.1) hInv0
  have hst_all : (Memory.spec 0).clientState s₀ (generalKMaskProg d) =
      (Memory.spec 0).clientState s₁ (iterate genKOuterStep d d.V 0) := by
    unfold generalKMaskProg; rw [clientState_bind, hs₁_def]
  refine ⟨⟨hfit_mk.of_le (by omega), hsf1, by rw [hs₁_def]; exact hsf2⟩,
    by unfold generalKMaskProg; refine validHistory_bind_step hv1 ?_; rw [hs₁_def]; exact hv2,
    by unfold generalKMaskProg; rw [memoryCost_bind', hs₁_def]; omega,
    by rw [hst_all]; exact hfr_e,
    fun a ha => by rw [hst_all]; exact hframe_e a ha,
    fun v hv j hj => by rw [hst_all]; exact hbd_e v hv j hj,
    fun v hv hrv i => by
      rw [hst_all]
      obtain ⟨p, hp, hpeq⟩ := htp_surj v hv
      have hidx_e : (Memory.spec 0).clientResult s₁ (iterate genKOuterStep d d.V 0) = d.V := by
        omega
      have hd_p := hdone_e (d.V - 1 - p) (by omega)
      have h1 : d.V - 1 - (d.V - 1 - p) = p := by omega
      rw [h1, hpeq] at hd_p
      exact hd_p hrv i⟩


end

end Papers.arxiv_2307_01967
