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
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import Papers.arxiv_2307_01967.SpinePruning
public import Papers.arxiv_2307_01967.WordRAM.Primitives
public import Papers.arxiv_2307_01967.WordRAM.RadixReduce
public import Papers.arxiv_2307_01967.WordRAM.DC3Prog
public import Papers.arxiv_2307_01967.WordRAM.Kasai
public import Papers.arxiv_2307_01967.WordRAM.LCPTreeProg
public import Papers.arxiv_2307_01967.WordRAM.PrimParentsProg
public import Papers.arxiv_2307_01967.WordRAM.EmitEdgesProg
public import Papers.arxiv_2307_01967.WordRAM.DAWGPostProg
public import Papers.arxiv_2307_01967.WordRAM.BFSReachProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Papers.arxiv_2307_01967.AlphabetReduce
import Papers.arxiv_2307_01967.LCPTree
import Papers.arxiv_2307_01967.SuffixTreeDAWG

/-!
# Word-RAM Linear-Time Multi-String DAWG Core Engine (`dawgCoreProg`)

Composes all eleven certified Word-RAM building blocks inside a single contiguous
`69 * n + 10`-word arena (`dawgArenaSize n`) to construct the exact pruned multi-string DAWG
of `S : Fin k → List ℕ` (with `T = concatStrings S` of length `n` and integer alphabet
`< (n + 1)^c`) in `O(c · n)` memory operations and `O(n)` words of space.

## Main definitions

* `Papers.arxiv_2307_01967.dawgArenaSize`: contiguous arena footprint `69 * n + 10`.
* `Papers.arxiv_2307_01967.DAWGCoreArgs`, `Papers.arxiv_2307_01967.DAWGCoreOut`:
  5-word input and 3-word output descriptors.
* `Papers.arxiv_2307_01967.dawgCoreProg`: end-to-end 14-step `Memory.Prog DAWGCoreOut`.

## Main results

* `Papers.arxiv_2307_01967.dawgCoreProg_realizes`: `Realizes .exact` with zero local work.
* `Papers.arxiv_2307_01967.dawgCoreProg_spec`: exact 1-to-1 agreement with `buildLCPTree`,
  `rawDawgEdges`, `prunedDawgEdges`, `dawgReachable`, strictly character-sorted CSR adjacency
  lists, and depth-topological vertex order in at most `(16 * n + 3) * c + 800 * n + 70` memory
  operations.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Helper lemmas connecting pure DAWG theory to Word-RAM preconditions -/

private theorem list_getD_eq_getElem_core {α : Type*} {l : List α} {i : ℕ} {d : α}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem card_le_length_concatStrings {k : ℕ} {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hsep : HasUniqueEndMarkers S seps) : k ≤ (concatStrings S).length := by
  rw [length_concatStrings, totalLen_eq_sum]
  have h1 : ∀ i : Fin k, 1 ≤ (S i).length := fun i => by
    obtain ⟨body, hSi⟩ := hsep.ends_with i; rw [hSi]; simp
  calc k = ∑ _i : Fin k, (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin k, (S i).length := Finset.sum_le_sum fun i _ => h1 i

private theorem isSuffixArray_of_orderIso_core {A B sa : List ℕ} (hlen : A.length = B.length)
    (hiso : ∀ i j (hi : i < A.length) (hj : j < A.length),
      (A[i] < A[j] ↔ B[i]'(hlen ▸ hi) < B[j]'(hlen ▸ hj)) ∧
      (A[i] = A[j] ↔ B[i]'(hlen ▸ hi) = B[j]'(hlen ▸ hj))) :
    IsSuffixArray A sa ↔ IsSuffixArray B sa := by
  simp only [isSuffixArray_iff, hlen]
  constructor <;> rintro ⟨hperm, hpw⟩ <;> refine ⟨hperm, hpw.imp fun h => ?_⟩
  · exact (drop_lt_iff_of_orderIso hlen hiso).mp h
  · exact (drop_lt_iff_of_orderIso hlen hiso).mpr h

private theorem suffixArray_eq_of_orderIso {A B : List ℕ} (hlen : A.length = B.length)
    (hiso : ∀ i j (hi : i < A.length) (hj : j < A.length),
      (A[i] < A[j] ↔ B[i]'(hlen ▸ hi) < B[j]'(hlen ▸ hj)) ∧
      (A[i] = A[j] ↔ B[i]'(hlen ▸ hi) = B[j]'(hlen ▸ hj))) :
    suffixArray A = suffixArray B :=
  ((isSuffixArray_of_orderIso_core hlen hiso).mp (isSuffixArray_suffixArray A)).unique
    (isSuffixArray_suffixArray B)

private theorem mem_emitEdgesGo_props {t : LCPTree} {b pDepth y : ℕ} :
    ∀ {fuel x e}, e ∈ emitEdgesGo t b pDepth y fuel x → e.2.1 = b ∧ e.2.2 = y
  | 0, _, _, h => by simp [emitEdgesGo] at h
  | fuel + 1, x, e, h => by
    unfold emitEdgesGo at h
    split_ifs at h with hle hx0
    · simp only [List.mem_singleton] at h; rw [h]; exact ⟨rfl, rfl⟩
    · rcases List.mem_cons.mp h with rfl | htail
      · exact ⟨rfl, rfl⟩
      · exact mem_emitEdgesGo_props htail
    · simp at h

private theorem rawDawgEdges_entry_props {T sa : List ℕ} (hsa : IsSuffixArray T.reverse sa)
    (hT : 0 < T.length) :
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    let raw := rawDawgEdges T.reverse sa t
    ∀ e ∈ raw, e.1 < t.numNodes ∧ 0 < e.2.2 ∧ e.2.2 < t.numNodes ∧
      e.2.1 = T.reverse.getD (t.rep.getD e.2.2 0) 0 := by
  intro t raw e he
  have h1 := (mem_rawDawgEdges_iff hsa hT (x := e.1) (b := e.2.1) (y := e.2.2)).mp he
  dsimp only [raw] at he
  rw [rawDawgEdges_val] at he
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
  obtain ⟨y, ⟨i, _, rfl⟩, hem⟩ := he
  obtain ⟨hb, hy⟩ := mem_emitEdgesGo_props hem
  exact ⟨h1.1, by omega, h1.2.1, by rw [hb, hy]⟩

private theorem rawDawgEdges_det {T sa : List ℕ} (hsa : IsSuffixArray T.reverse sa)
    (hT : 0 < T.length) :
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    let raw := rawDawgEdges T.reverse sa t
    ∀ i < raw.length, ∀ j < raw.length,
      (raw.getD i (0, 0, 0)).1 = (raw.getD j (0, 0, 0)).1 →
      (raw.getD i (0, 0, 0)).2.1 = (raw.getD j (0, 0, 0)).2.1 → i = j := by
  intro t raw i hi j hj hsrc hchr
  have hnd : raw.Nodup := rawDawgEdges_nodup hsa hT
  have hbij := dawg_lcpTree_bijection hsa hT
  rw [list_getD_eq_getElem_core hi, list_getD_eq_getElem_core hj] at hsrc hchr
  have hmi : raw[i] ∈ raw := List.getElem_mem hi
  have hmj : raw[j] ∈ raw := List.getElem_mem hj
  have h1 := (mem_rawDawgEdges_iff hsa hT
    (x := raw[i].1) (b := raw[i].2.1) (y := raw[i].2.2)).mp hmi
  have h2 := (mem_rawDawgEdges_iff hsa hT
    (x := raw[j].1) (b := raw[j].2.1) (y := raw[j].2.2)).mp hmj
  obtain ⟨u₁, b₁, _, _, heq₁⟩ := mem_dawgEdges_iff.mp h1.2.2
  obtain ⟨u₂, b₂, _, _, heq₂⟩ := mem_dawgEdges_iff.mp h2.2.2
  simp only [Prod.mk.injEq] at heq₁ heq₂
  have hu_ep : endPos ![T] u₁ = endPos ![T] u₂ := by
    have h1m : u₁ ∈ nodeClass T t raw[i].1 := heq₁.1 ▸ mem_endPosClass_self ![T] u₁
    have h2m : u₂ ∈ nodeClass T t raw[j].1 := heq₂.1 ▸ mem_endPosClass_self ![T] u₂
    have ha := mem_nodeClass_iff.mp h1m
    have hb := mem_nodeClass_iff.mp h2m
    rw [hsrc] at ha; exact ha.trans hb.symm
  have hy_cls : nodeClass T t raw[i].2.2 = nodeClass T t raw[j].2.2 := by
    rw [heq₁.2.2, heq₂.2.2]
    exact endPosClass_eq_iff.mpr (by
      rw [← heq₁.2.1, ← heq₂.2.1, hchr]; exact endPos_concat_congr hu_ep _)
  have hdst : raw[i].2.2 = raw[j].2.2 := hbij.2.1 _ h1.2.1 _ h2.2.1 hy_cls
  have hpair : raw[i] = raw[j] := Prod.ext hsrc (Prod.ext hchr hdst)
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hpair)

public section

/-! ### Arena layout offsets (`69 * n + 10` words) -/

/-- Total contiguous arena size in words for `dawgCoreProg` on a string of length `n`. -/
abbrev dawgArenaSize (n : ℕ) : ℕ := 69 * n + 10

/-- Offset of reversed string `R[0..n)` inside the DAWG arena. -/
abbrev dawgRBase (b _n : ℕ) : ℕ := b

/-- Offset of reduced reversed string `R_red[0..n)` inside the DAWG arena. -/
abbrev dawgRRedBase (b n : ℕ) : ℕ := b + n

/-- Offset of reduced forward string `T_red[0..n)` inside the DAWG arena. -/
abbrev dawgTRedBase (b n : ℕ) : ℕ := b + 2 * n

/-- Offset of suffix array `sa[0..n)` inside the DAWG arena. -/
abbrev dawgSABase (b n : ℕ) : ℕ := b + 3 * n

/-- Offset of LCP array `lcp[0..n)` inside the DAWG arena. -/
abbrev dawgLCPBase (b n : ℕ) : ℕ := b + 4 * n

/-- Offset of LCP-tree `depth[0..2n)` inside the DAWG arena. -/
abbrev dawgDepthBase (b n : ℕ) : ℕ := b + 5 * n

/-- Offset of LCP-tree `parent[0..2n)` (suffix link target) inside the DAWG arena. -/
abbrev dawgParentBase (b n : ℕ) : ℕ := b + 7 * n

/-- Offset of LCP-tree `lb[0..2n)` inside the DAWG arena. -/
abbrev dawgLBBase (b n : ℕ) : ℕ := b + 9 * n

/-- Offset of LCP-tree `rb[0..2n)` inside the DAWG arena. -/
abbrev dawgRBBase (b n : ℕ) : ℕ := b + 11 * n

/-- Offset of LCP-tree `rep[0..2n)` inside the DAWG arena. -/
abbrev dawgRepBase (b n : ℕ) : ℕ := b + 13 * n

/-- Offset of LCP-tree `leafOfRank[0..n)` inside the DAWG arena. -/
abbrev dawgLeafBase (b n : ℕ) : ℕ := b + 15 * n

/-- Offset of inverse suffix array `invSA[0..n)` inside the DAWG arena. -/
abbrev dawgInvBase (b n : ℕ) : ℕ := b + 18 * n

/-- Offset of separator vertex flag `sepFlag[0..2n)` inside the DAWG arena. -/
abbrev dawgSepFlagBase (b n : ℕ) : ℕ := b + 30 * n

/-- Offset of pruned CSR offsets `adjHead[0..2n+2)` inside the DAWG arena. -/
abbrev dawgAdjHeadBase (b n : ℕ) : ℕ := b + 32 * n

/-- Offset of sorted pruned CSR edge labels `adjChar[0..3n)` inside the DAWG arena. -/
abbrev dawgAdjCharBase (b n : ℕ) : ℕ := b + 34 * n + 2

/-- Offset of sorted pruned CSR edge targets `adjDst[0..3n)` inside the DAWG arena. -/
abbrev dawgAdjDstBase (b n : ℕ) : ℕ := b + 37 * n + 2

/-- Offset of BFS reachability flags `reach[0..2n)` inside the DAWG arena. -/
abbrev dawgReachBase (b n : ℕ) : ℕ := b + 40 * n + 2

/-- Offset of depth-topological vertex order `topo[0..2n)` inside the DAWG arena. -/
abbrev dawgTopoBase (b n : ℕ) : ℕ := b + 67 * n + 10

/-- Closed-form value of `dawgArenaSize`. -/
theorem dawgArenaSize_val (n : ℕ) : dawgArenaSize n = 69 * n + 10 := rfl

/-- Closed-form value of `dawgRBase`. -/
theorem dawgRBase_val (b n : ℕ) : dawgRBase b n = b := rfl

/-- Closed-form value of `dawgDepthBase`. -/
theorem dawgDepthBase_val (b n : ℕ) : dawgDepthBase b n = b + 5 * n := rfl

/-- Closed-form value of `dawgParentBase`. -/
theorem dawgParentBase_val (b n : ℕ) : dawgParentBase b n = b + 7 * n := rfl

/-- Closed-form value of `dawgRepBase`. -/
theorem dawgRepBase_val (b n : ℕ) : dawgRepBase b n = b + 13 * n := rfl

/-- Closed-form value of `dawgSepFlagBase`. -/
theorem dawgSepFlagBase_val (b n : ℕ) : dawgSepFlagBase b n = b + 30 * n := rfl

/-- Closed-form value of `dawgAdjHeadBase`. -/
theorem dawgAdjHeadBase_val (b n : ℕ) : dawgAdjHeadBase b n = b + 32 * n := rfl

/-- Closed-form value of `dawgAdjCharBase`. -/
theorem dawgAdjCharBase_val (b n : ℕ) : dawgAdjCharBase b n = b + 34 * n + 2 := rfl

/-- Closed-form value of `dawgAdjDstBase`. -/
theorem dawgAdjDstBase_val (b n : ℕ) : dawgAdjDstBase b n = b + 37 * n + 2 := rfl

/-- Closed-form value of `dawgReachBase`. -/
theorem dawgReachBase_val (b n : ℕ) : dawgReachBase b n = b + 40 * n + 2 := rfl

/-- Closed-form value of `dawgTopoBase`. -/
theorem dawgTopoBase_val (b n : ℕ) : dawgTopoBase b n = b + 67 * n + 10 := rfl

/-- Five-word descriptor for `dawgCoreProg`. -/
structure DAWGCoreArgs where
  /-- Input concatenated string `T[0..n)` base address. -/
  tBase : ℕ
  /-- Input reversed separator positions `sepRevPos[0..k)` base address. -/
  sepRevPosBase : ℕ
  /-- Contiguous working/output arena base address (size `dawgArenaSize n = 69 * n + 10`). -/
  arenaBase : ℕ
  /-- Total length `n = T.length ≥ 1`. -/
  n : ℕ
  /-- Number of strings `k`. -/
  k : ℕ

/-- Faithful five-word encoding of `DAWGCoreArgs`. -/
word_enc_structure encDAWGCoreArgs : DAWGCoreArgs where
  tBase : wordWords, sepRevPosBase : wordWords, arenaBase : wordWords, n : wordWords, k : wordWords

/-- Registered `WordEncoding` for `DAWGCoreArgs`. -/
instance : WordEncoding DAWGCoreArgs := ⟨5, encDAWGCoreArgs⟩

/-- Three-word summary returned by `dawgCoreProg`. -/
structure DAWGCoreOut where
  /-- Number of LCP-tree nodes `V = t.numNodes`. -/
  V : ℕ
  /-- Number of unpruned DAWG edges `rawE = (rawDawgEdges R sa t).length`. -/
  rawE : ℕ
  /-- Number of pruned DAWG edges `prunedE = adjHead[V]`. -/
  prunedE : ℕ

/-- Faithful three-word encoding of `DAWGCoreOut`. -/
word_enc_structure encDAWGCoreOut : DAWGCoreOut where
  V : wordWords, rawE : wordWords, prunedE : wordWords

/-- Registered `WordEncoding` for `DAWGCoreOut`. -/
instance : WordEncoding DAWGCoreOut := ⟨3, encDAWGCoreOut⟩

/-- Disjointness of the DAWG arena from the two read-only input buffers `tBase[0..n)` and
`sepRevPosBase[0..k)`. -/
structure DAWGCoreDisjoint (d : DAWGCoreArgs) : Prop where
  /-- `tBase[0..n)` disjoint from the arena. -/
  t_arena : d.tBase + d.n ≤ d.arenaBase ∨ d.arenaBase + dawgArenaSize d.n ≤ d.tBase
  /-- `sepRevPosBase[0..k)` disjoint from the arena. -/
  sep_arena : d.sepRevPosBase + d.k ≤ d.arenaBase ∨
    d.arenaBase + dawgArenaSize d.n ≤ d.sepRevPosBase

end

/-! ### Stage A: Alphabet reduction, reversal, DC3, Kasai, and LCP-tree (`dawgSuffixStageProg`) -/

private def dawgSuffixStageProg (d : DAWGCoreArgs) : Memory.Prog ℕ := do
  let n := d.n
  let b := d.arenaBase
  let scr := b + 42 * n + 2
  let _ ← radixReduceProg ⟨d.tBase, b + 2 * n, scr, scr + n, scr + 2 * n, scr + 3 * n, n⟩
  let _ ← reverseProg ⟨d.tBase, b, n⟩
  let _ ← reverseProg ⟨b + 2 * n, b + n, n⟩
  let _ ← copyProg ⟨b + n, scr, n⟩
  let _ ← dc3Prog ⟨scr, scr + 4 * n, scr + 8 * n, scr + 9 * n, scr + 10 * n, scr + 11 * n,
    scr + 12 * n + 1, scr + 13 * n + 1, scr + 14 * n + 1, scr + 15 * n + 1, n, n⟩
  let _ ← copyProg ⟨scr + 4 * n, b + 3 * n, n⟩
  let _ ← kasaiProg ⟨b, b + 3 * n, b + 18 * n, b + 4 * n, n⟩
  lcpTreeProg ⟨b + 3 * n, b + 4 * n, b + 5 * n, b + 7 * n, b + 9 * n, b + 11 * n,
    b + 13 * n, b + 15 * n, b + 16 * n, n⟩

private def DAWGSuffixStageSafe (w : ℕ) (d : DAWGCoreArgs) (s₀ : Memory.State) : Prop :=
  let n := d.n
  let b := d.arenaBase
  let scr := b + 42 * n + 2
  let p1 := radixReduceProg ⟨d.tBase, b + 2 * n, scr, scr + n, scr + 2 * n, scr + 3 * n, n⟩
  let s₁ := (Memory.spec 0).clientState s₀ p1
  let p2 := reverseProg ⟨d.tBase, b, n⟩
  let s₂ := (Memory.spec 0).clientState s₁ p2
  let p3 := reverseProg ⟨b + 2 * n, b + n, n⟩
  let s₃ := (Memory.spec 0).clientState s₂ p3
  let p4 := copyProg ⟨b + n, scr, n⟩
  let s₄ := (Memory.spec 0).clientState s₃ p4
  let p5 := dc3Prog ⟨scr, scr + 4 * n, scr + 8 * n, scr + 9 * n, scr + 10 * n, scr + 11 * n,
    scr + 12 * n + 1, scr + 13 * n + 1, scr + 14 * n + 1, scr + 15 * n + 1, n, n⟩
  let s₅ := (Memory.spec 0).clientState s₄ p5
  let p6 := copyProg ⟨scr + 4 * n, b + 3 * n, n⟩
  let s₆ := (Memory.spec 0).clientState s₅ p6
  let p7 := kasaiProg ⟨b, b + 3 * n, b + 18 * n, b + 4 * n, n⟩
  let s₇ := (Memory.spec 0).clientState s₆ p7
  1 ≤ n ∧ Fits w (b + dawgArenaSize n) ∧
    RadixReduceSafe w ⟨d.tBase, b + 2 * n, scr, scr + n, scr + 2 * n, scr + 3 * n, n⟩ s₀ ∧
    ReverseSafe w ⟨d.tBase, b, n⟩ s₁ ∧
    ReverseSafe w ⟨b + 2 * n, b + n, n⟩ s₂ ∧
    CopySafe w ⟨b + n, scr, n⟩ s₃ ∧
    DC3Safe w ⟨scr, scr + 4 * n, scr + 8 * n, scr + 9 * n, scr + 10 * n, scr + 11 * n,
      scr + 12 * n + 1, scr + 13 * n + 1, scr + 14 * n + 1, scr + 15 * n + 1, n, n⟩ s₄ ∧
    CopySafe w ⟨scr + 4 * n, b + 3 * n, n⟩ s₅ ∧
    KasaiSafe w ⟨b, b + 3 * n, b + 18 * n, b + 4 * n, n⟩ s₆ ∧
    LCPTreeSafe w ⟨b + 3 * n, b + 4 * n, b + 5 * n, b + 7 * n, b + 9 * n, b + 11 * n,
      b + 13 * n, b + 15 * n, b + 16 * n, n⟩ s₇

private theorem dawgSuffixStageProg_realizes :
    Realizes .exact dawgSuffixStageProg encDAWGCoreArgs wordWords DAWGSuffixStageSafe
      (fun _ _ => 0) := by
  unfold dawgSuffixStageProg
  realize [radixReduceProg_realizes, reverseProg_realizes, copyProg_realizes, dc3Prog_realizes,
    kasaiProg_realizes, lcpTreeProg_realizes]
  all_goals
    rcases h with ⟨hn, hfit, h1, h2, h3, h4, h5, h6, h7, h8⟩
    dsimp only [dawgArenaSize] at hfit
    first
      | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8
      | exact hfit.of_le (by omega)

/-! ### Stage B: Primary parents, edge emission, separator pruning, BFS, and topo sort -/

private def dawgGraphStageProg (x : DAWGCoreArgs × ℕ) : Memory.Prog DAWGCoreOut := do
  let d := x.1
  let V := x.2
  let n := d.n
  let b := d.arenaBase
  let scr := b + 42 * n + 2
  let _ ← primaryParentsProg ⟨b + 5 * n, b + 7 * n, b + 13 * n, b + 15 * n, b + 18 * n,
    b + 19 * n, scr, V, n⟩
  let E ← emitEdgesProg ⟨b, b + 5 * n, b + 7 * n, b + 13 * n, b + 19 * n,
    b + 21 * n, b + 24 * n, b + 27 * n, V, n⟩
  let _ ← sepMarkProg ⟨b + n, d.sepRevPosBase, b + 13 * n, scr, b + 30 * n, V, n, d.k⟩
  let prunedE ← edgeSortPruneProg ⟨b + n, b + 13 * n, b + 30 * n,
    b + 21 * n, b + 24 * n, b + 27 * n, b + 32 * n, b + 34 * n + 2, b + 37 * n + 2,
    scr, V, n, E⟩
  let _ ← bfsReachProg ⟨b + 32 * n, b + 37 * n + 2, b + 40 * n + 2, scr, V, E⟩
  let _ ← topoSortProg ⟨b + 5 * n, scr, scr + 2 * n, scr + 3 * n + 2, b + 67 * n + 10, V, n⟩
  pure ⟨V, E, prunedE⟩

private def DAWGGraphStageSafe (w : ℕ) (x : DAWGCoreArgs × ℕ) (s₀ : Memory.State) : Prop :=
  let d := x.1
  let V := x.2
  let n := d.n
  let b := d.arenaBase
  let scr := b + 42 * n + 2
  let p1 := primaryParentsProg ⟨b + 5 * n, b + 7 * n, b + 13 * n, b + 15 * n, b + 18 * n,
    b + 19 * n, scr, V, n⟩
  let s₁ := (Memory.spec 0).clientState s₀ p1
  let p2 := emitEdgesProg ⟨b, b + 5 * n, b + 7 * n, b + 13 * n, b + 19 * n,
    b + 21 * n, b + 24 * n, b + 27 * n, V, n⟩
  let s₂ := (Memory.spec 0).clientState s₁ p2
  let E := (Memory.spec 0).clientResult s₁ p2
  let p3 := sepMarkProg ⟨b + n, d.sepRevPosBase, b + 13 * n, scr, b + 30 * n, V, n, d.k⟩
  let s₃ := (Memory.spec 0).clientState s₂ p3
  let p4 := edgeSortPruneProg ⟨b + n, b + 13 * n, b + 30 * n,
    b + 21 * n, b + 24 * n, b + 27 * n, b + 32 * n, b + 34 * n + 2, b + 37 * n + 2,
    scr, V, n, E⟩
  let s₄ := (Memory.spec 0).clientState s₃ p4
  let p5 := bfsReachProg ⟨b + 32 * n, b + 37 * n + 2, b + 40 * n + 2, scr, V, E⟩
  let s₅ := (Memory.spec 0).clientState s₄ p5
  1 ≤ n ∧ Fits w (b + dawgArenaSize n) ∧
    PrimParSafe w ⟨b + 5 * n, b + 7 * n, b + 13 * n, b + 15 * n, b + 18 * n,
      b + 19 * n, scr, V, n⟩ s₀ ∧
    EmitEdgesSafe w ⟨b, b + 5 * n, b + 7 * n, b + 13 * n, b + 19 * n,
      b + 21 * n, b + 24 * n, b + 27 * n, V, n⟩ s₁ ∧
    SepMarkSafe w ⟨b + n, d.sepRevPosBase, b + 13 * n, scr, b + 30 * n, V, n, d.k⟩ s₂ ∧
    EdgeSortPruneSafe w ⟨b + n, b + 13 * n, b + 30 * n,
      b + 21 * n, b + 24 * n, b + 27 * n, b + 32 * n, b + 34 * n + 2, b + 37 * n + 2,
      scr, V, n, E⟩ s₃ ∧
    BFSSafe w ⟨b + 32 * n, b + 37 * n + 2, b + 40 * n + 2, scr, V, E⟩ s₄ ∧
    TopoSafe w ⟨b + 5 * n, scr, scr + 2 * n, scr + 3 * n + 2, b + 67 * n + 10, V, n⟩ s₅

private theorem dawgGraphStageProg_realizes :
    Realizes .exact dawgGraphStageProg (appendWords encDAWGCoreArgs wordWords) encDAWGCoreOut
      DAWGGraphStageSafe (fun _ _ => 0) := by
  unfold dawgGraphStageProg
  realize [primaryParentsProg_realizes, emitEdgesProg_realizes, sepMarkProg_realizes,
    edgeSortPruneProg_realizes, bfsReachProg_realizes, topoSortProg_realizes]
  all_goals
    rcases h with ⟨hn, hfit, h1, h2, h3, h4, h5, h6⟩
    dsimp only [dawgArenaSize] at hfit
    first
      | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
      | exact hfit.of_le (by omega)

public section

/-- End-to-end Word-RAM multi-string DAWG construction kernel inside `[arenaBase, arenaBase +
dawgArenaSize n)`. -/
def dawgCoreProg (d : DAWGCoreArgs) : Memory.Prog DAWGCoreOut := do
  let V ← dawgSuffixStageProg d
  dawgGraphStageProg (d, V)

/-- Safety precondition for `dawgCoreProg`. -/
def DAWGCoreSafe (w : ℕ) (d : DAWGCoreArgs) (s₀ : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s₀ (dawgSuffixStageProg d)
  let V := (Memory.spec 0).clientResult s₀ (dawgSuffixStageProg d)
  DAWGSuffixStageSafe w d s₀ ∧ DAWGGraphStageSafe w (d, V) s₁

/-- `realize` certificate for `dawgCoreProg` (`Realizes .exact`, zero local work). -/
theorem dawgCoreProg_realizes :
    Realizes .exact dawgCoreProg encDAWGCoreArgs encDAWGCoreOut DAWGCoreSafe (fun _ _ => 0) := by
  unfold dawgCoreProg
  realize [dawgSuffixStageProg_realizes, dawgGraphStageProg_realizes]
  all_goals
    rcases h with ⟨h1, h2⟩
    first | exact h1 | exact h2

end

/-! ### Stage A specification (`dawgSuffixStageProg_spec`) -/

private theorem dawgSuffixStageProg_spec {w c : ℕ} (d : DAWGCoreArgs) {T : List ℕ}
    {s₀ : Memory.State}
    (hd : DAWGCoreDisjoint d)
    (hT_len : T.length = d.n) (hn : 0 < d.n)
    (hT_mem : Block.HoldsList d.tBase T s₀.mem)
    (hT_fit : ∀ i < d.n, Fits w (s₀.mem (d.tBase + i)))
    (hT_bound : ∀ i < d.n, s₀.mem (d.tBase + i) < (d.n + 1) ^ c)
    (hfr_t : d.tBase + d.n ≤ s₀.frontier)
    (hfr_ar : d.arenaBase + dawgArenaSize d.n ≤ s₀.frontier)
    (hfit_t : Fits w (d.tBase + d.n))
    (hfit_ar : Fits w (d.arenaBase + dawgArenaSize d.n)) :
    let sa := suffixArray T.reverse
    let t := buildLCPTree d.n sa (lcpArray T.reverse sa)
    let s' := (Memory.spec 0).clientState s₀ (dawgSuffixStageProg d)
    let V := (Memory.spec 0).clientResult s₀ (dawgSuffixStageProg d)
    DAWGSuffixStageSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (dawgSuffixStageProg d)) ∧
      memoryCost (dawgSuffixStageProg d) s₀ ≤ (16 * d.n + 3) * c + 439 * d.n + 13 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.arenaBase ≤ a ∧ a < d.arenaBase + dawgArenaSize d.n) → s'.mem a = s₀.mem a) ∧
      V = t.numNodes ∧
      Block.HoldsList (dawgRBase d.arenaBase d.n) T.reverse s'.mem ∧
      (∀ i < d.n, 1 ≤ s'.mem (dawgRRedBase d.arenaBase d.n + i) ∧
        s'.mem (dawgRRedBase d.arenaBase d.n + i) ≤ d.n) ∧
      (∀ i < d.n, ∀ j < d.n,
        (T.reverse.getD i 0 < T.reverse.getD j 0 ↔
          s'.mem (dawgRRedBase d.arenaBase d.n + i) < s'.mem (dawgRRedBase d.arenaBase d.n + j)) ∧
        (T.reverse.getD i 0 = T.reverse.getD j 0 ↔
          s'.mem (dawgRRedBase d.arenaBase d.n + i) = s'.mem (dawgRRedBase d.arenaBase d.n + j))) ∧
      (∀ u < t.numNodes, s'.mem (dawgDepthBase d.arenaBase d.n + u) = t.depth.getD u 0) ∧
      (∀ u < t.numNodes, s'.mem (dawgParentBase d.arenaBase d.n + u) = t.parent.getD u 0) ∧
      (∀ u < t.numNodes, s'.mem (dawgRepBase d.arenaBase d.n + u) = t.rep.getD u 0) ∧
      (∀ r < d.n, s'.mem (dawgLeafBase d.arenaBase d.n + r) = t.leafOfRank.getD r 0) ∧
      (∀ p < d.n, s'.mem (dawgInvBase d.arenaBase d.n + p) = (invSA sa).getD p 0) := by
  set n := d.n
  set b := d.arenaBase
  set scr := b + 42 * n + 2
  have hfr_ar' : b + (69 * n + 10) ≤ s₀.frontier := hfr_ar
  have hfa : ∀ m ≤ b + (69 * n + 10), Fits w m := fun _ h => hfit_ar.of_le h
  have hR_len : T.reverse.length = n := by rw [List.length_reverse, hT_len]
  have hT_get : ∀ i < n, s₀.mem (d.tBase + i) = T.getD i 0 := fun i hi => by
    rw [list_getD_eq_getElem_core (by omega)]; exact hT_mem.get i (by omega)
  -- Step 1: radixReduceProg
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hr1_rng, hr1_ord⟩ :=
    radixReduceProg_spec (w := w) (c := c)
      ⟨d.tBase, b + 2 * n, scr, scr + n, scr + 2 * n, scr + 3 * n, n⟩ (s₀ := s₀)
      ⟨by have := hd.t_arena; dsimp only [dawgArenaSize] at this ⊢; omega,
       by have := hd.t_arena; dsimp only [dawgArenaSize] at this ⊢; omega,
       by have := hd.t_arena; dsimp only [dawgArenaSize] at this ⊢; omega,
       by have := hd.t_arena; dsimp only [dawgArenaSize] at this ⊢; omega,
       by have := hd.t_arena; dsimp only [dawgArenaSize] at this ⊢; omega,
       by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
       by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
       by dsimp only; omega, by dsimp only; omega⟩
      hfr_t (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
      hfit_t (hfa _ (by dsimp only; omega)) (hfa _ (by dsimp only; omega))
      (hfa _ (by dsimp only; omega)) (hfa _ (by dsimp only; omega))
      (hfa _ (by dsimp only; omega)) hT_fit hT_bound
  set s₁ := (Memory.spec 0).clientState s₀
    (radixReduceProg ⟨d.tBase, b + 2 * n, scr, scr + n, scr + 2 * n, scr + 3 * n, n⟩) with hs₁_def
  dsimp only at hfr1 hmod1 hr1_rng hr1_ord
  change s₁.frontier = s₀.frontier at hfr1
  have hs1_out : ∀ a, ¬(b ≤ a ∧ a < b + (69 * n + 10)) → s₁.mem a = s₀.mem a := fun a ha =>
    hmod1 a (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs1_t : ∀ i < n, s₁.mem (d.tBase + i) = s₀.mem (d.tBase + i) := fun i hi =>
    hs1_out _ (by have := hd.t_arena; dsimp only [dawgArenaSize] at this; omega)
  -- Step 2: reverseProg T → R
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, hrev2⟩ :=
    reverseProg_spec (w := w) (src := d.tBase) (dst := b) (len := n) (s₀ := s₁)
      (by have := hd.t_arena; dsimp only [dawgArenaSize] at this; omega)
      (by rw [hfr1]; exact hfr_t) (by rw [hfr1]; omega) hfit_t (hfa _ (by omega))
      (fun i hi => by rw [hs1_t i hi]; exact hT_fit i hi)
  set s₂ := (Memory.spec 0).clientState s₁ (reverseProg ⟨d.tBase, b, n⟩) with hs₂_def
  change s₂.frontier = s₁.frontier at hfr2
  have hs2_out : ∀ a, ¬(b ≤ a ∧ a < b + (69 * n + 10)) → s₂.mem a = s₀.mem a := fun a ha =>
    (hmod2 a (by omega)).trans (hs1_out a ha)
  have hs2_R : ∀ i < n, s₂.mem (b + i) = T.reverse.getD i 0 := fun i hi => by
    rw [hrev2 i hi, hs1_t _ (by omega), hT_get _ (by omega),
      list_getD_eq_getElem_core (by omega), list_getD_eq_getElem_core (by omega),
      List.getElem_reverse]
    congr 1; omega
  have hs2_tred : ∀ i < n, s₂.mem (b + 2 * n + i) = s₁.mem (b + 2 * n + i) := fun i hi =>
    hmod2 _ (by omega)
  -- Step 3: reverseProg T_red → R_red
  obtain ⟨hsf3, hv3, hmc3, hfr3, hmod3, hrev3⟩ :=
    reverseProg_spec (w := w) (src := b + 2 * n) (dst := b + n) (len := n) (s₀ := s₂)
      (by omega) (by rw [hfr2, hfr1]; omega) (by rw [hfr2, hfr1]; omega)
      (hfa _ (by omega)) (hfa _ (by omega))
      (fun i hi => by rw [hs2_tred i hi]; exact hfa _ (by have := (hr1_rng i hi).2; omega))
  set s₃ := (Memory.spec 0).clientState s₂ (reverseProg ⟨b + 2 * n, b + n, n⟩) with hs₃_def
  change s₃.frontier = s₂.frontier at hfr3
  have hs3_out : ∀ a, ¬(b ≤ a ∧ a < b + (69 * n + 10)) → s₃.mem a = s₀.mem a := fun a ha =>
    (hmod3 a (by omega)).trans (hs2_out a ha)
  have hs3_R : ∀ i < n, s₃.mem (b + i) = T.reverse.getD i 0 := fun i hi =>
    (hmod3 _ (by omega)).trans (hs2_R i hi)
  have hs3_rRed_rng : ∀ i < n, 1 ≤ s₃.mem (b + n + i) ∧ s₃.mem (b + n + i) ≤ n := fun i hi => by
    rw [hrev3 i hi, hs2_tred _ (by omega)]; exact hr1_rng _ (by omega)
  have hs3_rRed_ord : ∀ i < n, ∀ j < n,
      (T.reverse.getD i 0 < T.reverse.getD j 0 ↔ s₃.mem (b + n + i) < s₃.mem (b + n + j)) ∧
      (T.reverse.getD i 0 = T.reverse.getD j 0 ↔ s₃.mem (b + n + i) = s₃.mem (b + n + j)) := by
    intro i hi j hj
    rw [hrev3 i hi, hrev3 j hj, hs2_tred _ (by omega), hs2_tred _ (by omega),
      list_getD_eq_getElem_core (by omega), list_getD_eq_getElem_core (by omega),
      List.getElem_reverse, List.getElem_reverse]
    have h1 : T[T.length - 1 - i]'(by omega) = s₀.mem (d.tBase + (n - 1 - i)) := by
      rw [hT_get _ (by omega), list_getD_eq_getElem_core (by omega)]; congr 1; omega
    have h2 : T[T.length - 1 - j]'(by omega) = s₀.mem (d.tBase + (n - 1 - j)) := by
      rw [hT_get _ (by omega), list_getD_eq_getElem_core (by omega)]; congr 1; omega
    rw [h1, h2]; exact hr1_ord _ (by omega) _ (by omega)
  -- Define pure `R_red` list matching `s₃.mem (b + n + i)`
  let Rred : List ℕ := List.ofFn fun i : Fin n => s₃.mem (b + n + i.val)
  have hRred_len : Rred.length = n := List.length_ofFn
  have hsa_eq : suffixArray Rred = suffixArray T.reverse := by
    refine suffixArray_eq_of_orderIso (by rw [hRred_len, hR_len]) fun i j hi hj => ?_
    rw [hRred_len] at hi hj
    have hord := hs3_rRed_ord i hi j hj
    simp only [Rred, List.getElem_ofFn]
    rw [list_getD_eq_getElem_core (by omega), list_getD_eq_getElem_core (by omega)] at hord
    exact ⟨hord.1.symm, hord.2.symm⟩
  -- Step 4: copyProg R_red → sArena
  obtain ⟨hsf4, hv4, hmc4, hfr4, hmod4, hcp4⟩ :=
    copyProg_spec (w := w) (src := b + n) (dst := scr) (len := n) (s₀ := s₃)
      (by omega) (by rw [hfr3, hfr2, hfr1]; omega) (by rw [hfr3, hfr2, hfr1]; omega)
      (hfa _ (by omega)) (hfa _ (by omega))
      (fun i hi => hfa _ (by have := (hs3_rRed_rng i hi).2; omega))
  set s₄ := (Memory.spec 0).clientState s₃ (copyProg ⟨b + n, scr, n⟩) with hs₄_def
  change s₄.frontier = s₃.frontier at hfr4
  have hs4_out : ∀ a, ¬(b ≤ a ∧ a < b + (69 * n + 10)) → s₄.mem a = s₀.mem a := fun a ha =>
    (hmod4 a (by omega)).trans (hs3_out a ha)
  have hs4_Rred_mem : Block.HoldsList scr Rred s₄.mem := fun ⟨i, hi⟩ => by
    dsimp only [Block.read] at hi ⊢
    have hi_n : i < n := by rwa [hRred_len] at hi
    change s₄.mem (scr + i) = Rred[i]
    simp only [Rred, List.getElem_ofFn]; exact hcp4 i hi_n
  -- Step 5: dc3Prog on R_red
  let dc3D : DC3Args := ⟨scr, scr + 4 * n, scr + 8 * n, scr + 9 * n, scr + 10 * n, scr + 11 * n,
    scr + 12 * n + 1, scr + 13 * n + 1, scr + 14 * n + 1, scr + 15 * n + 1, n, n⟩
  obtain ⟨hsf5, hv5, hmc5, hfr5, hmod5, hsa5⟩ :=
    dc3Prog_spec (w := w) dc3D (R := Rred) (s₀ := s₄)
      ⟨by dsimp only [dc3D]; omega, by dsimp only [dc3D]; omega, by dsimp only [dc3D]; omega,
       by dsimp only [dc3D]; omega, by dsimp only [dc3D]; omega,
       by dsimp only [dc3D]; rw [max_self]; omega, by dsimp only [dc3D]; omega,
       by dsimp only [dc3D]; omega, by dsimp only [dc3D]; omega⟩
      hRred_len
      (fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (hs3_rRed_rng i.val i.isLt).1)
      (fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (hs3_rRed_rng i.val i.isLt).2)
      hs4_Rred_mem (by dsimp only [dc3D]; rw [hfr4, hfr3, hfr2, hfr1]; omega)
      (hfa _ (by dsimp only [dc3D]; omega)) (hfa _ (by dsimp only [dc3D]; omega))
  set s₅ := (Memory.spec 0).clientState s₄ (dc3Prog dc3D) with hs₅_def
  dsimp only [dc3D] at hfr5 hmod5 hsa5
  change s₅.frontier = s₄.frontier at hfr5
  rw [hsa_eq] at hsa5
  set sa := suffixArray T.reverse with hsa_def
  have hsa_valid : IsSuffixArray T.reverse sa := isSuffixArray_suffixArray T.reverse
  have hsa_len : sa.length = n := by rw [hsa_valid.length_eq, hR_len]
  have hsa_lt : ∀ r (hr : r < n), sa[r]'(hsa_len.symm ▸ hr) < n := fun r hr => by
    have hp := (isSuffixArray_iff.mp hsa_valid).1
    rw [hR_len] at hp
    exact List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem (hsa_len.symm ▸ hr)))
  have hs5_out : ∀ a, ¬(b ≤ a ∧ a < b + (69 * n + 10)) → s₅.mem a = s₀.mem a := fun a ha =>
    (hmod5 a (by omega)).trans (hs4_out a ha)
  -- Step 6: copyProg saArena → saBase
  obtain ⟨hsf6, hv6, hmc6, hfr6, hmod6, hcp6⟩ :=
    copyProg_spec (w := w) (src := scr + 4 * n) (dst := b + 3 * n) (len := n) (s₀ := s₅)
      (by omega) (by rw [hfr5, hfr4, hfr3, hfr2, hfr1]; omega)
      (by rw [hfr5, hfr4, hfr3, hfr2, hfr1]; omega)
      (hfa _ (by omega)) (hfa _ (by omega))
      (fun i hi => by
        rw [hsa5.get i (hsa_len.symm ▸ hi)]; exact hfa _ (by have := hsa_lt i hi; omega))
  set s₆ := (Memory.spec 0).clientState s₅ (copyProg ⟨scr + 4 * n, b + 3 * n, n⟩) with hs₆_def
  change s₆.frontier = s₅.frontier at hfr6
  have hs6_out : ∀ a, ¬(b ≤ a ∧ a < b + (69 * n + 10)) → s₆.mem a = s₀.mem a := fun a ha =>
    (hmod6 a (by omega)).trans (hs5_out a ha)
  have hs6_R_mem : Block.HoldsList b T.reverse s₆.mem := fun ⟨i, hi⟩ => by
    dsimp only at hi
    have hi_n : i < n := by omega
    change s₆.mem (b + i) = T.reverse[i]
    rw [hmod6 _ (by omega), hmod5 _ (by omega), hmod4 _ (by omega), hs3_R i hi_n,
      list_getD_eq_getElem_core hi]
  have hs6_sa_mem : Block.HoldsList (b + 3 * n) sa s₆.mem := fun ⟨i, hi⟩ => by
    dsimp only at hi
    have hi_n : i < n := by omega
    change s₆.mem (b + 3 * n + i) = sa[i]
    rw [hcp6 i hi_n, hsa5.get i hi]
  -- Step 7: kasaiProg
  obtain ⟨hsf7, hv7, hmc7, hfr7, hmod7, hinv7, hlcp7⟩ :=
    kasaiProg_spec (w := w) ⟨b, b + 3 * n, b + 18 * n, b + 4 * n, n⟩ (R := T.reverse) (sa := sa)
      (s₀ := s₆) hR_len hsa_valid hs6_R_mem hs6_sa_mem
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; rw [hfr6, hfr5, hfr4, hfr3, hfr2, hfr1]; omega)
      (by dsimp only; rw [hfr6, hfr5, hfr4, hfr3, hfr2, hfr1]; omega)
      (by dsimp only; rw [hfr6, hfr5, hfr4, hfr3, hfr2, hfr1]; omega)
      (by dsimp only; rw [hfr6, hfr5, hfr4, hfr3, hfr2, hfr1]; omega)
      (hfa _ (by omega)) (hfa _ (by dsimp only; omega)) (hfa _ (by dsimp only; omega))
      (hfa _ (by dsimp only; omega)) (hfa _ (by dsimp only; omega))
  set s₇ := (Memory.spec 0).clientState s₆ (kasaiProg ⟨b, b + 3 * n, b + 18 * n, b + 4 * n, n⟩)
    with hs₇_def
  dsimp only at hfr7 hmod7 hinv7 hlcp7
  change s₇.frontier = s₆.frontier at hfr7
  have hs7_out : ∀ a, ¬(b ≤ a ∧ a < b + (69 * n + 10)) → s₇.mem a = s₀.mem a := fun a ha =>
    (hmod7 a (by omega) (by omega)).trans (hs6_out a ha)
  have hs7_sa_mem : Block.HoldsList (b + 3 * n) sa s₇.mem :=
    hs6_sa_mem.frame fun a ha1 ha2 => hmod7 a (by omega) (by omega)
  have hlcp_len : (lcpArray T.reverse sa).length = n := by rw [length_lcpArray, hsa_len]
  have hlcp0 : (lcpArray T.reverse sa).getD 0 0 = 0 := by
    rw [list_getD_eq_getElem_core (by omega), getElem_lcpArray_zero]
  have hlcp_le : ∀ i < n, (lcpArray T.reverse sa).getD i 0 ≤ n := fun i hi => by
    rw [list_getD_eq_getElem_core (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [getElem_lcpArray_zero]; exact Nat.zero_le _
    · rw [getElem_lcpArray_of_pos _ _ _ hi0]
      have h1 := (List.le_lcpLen_iff.mp (le_refl (List.lcpLen
        (T.reverse.drop (sa[i - 1]'(by omega))) (T.reverse.drop (sa[i]'(by omega)))))).1
      rw [List.length_drop, hR_len] at h1; omega
  -- Step 8: lcpTreeProg
  let lcpD : LCPTreeArgs := ⟨b + 3 * n, b + 4 * n, b + 5 * n, b + 7 * n, b + 9 * n, b + 11 * n,
    b + 13 * n, b + 15 * n, b + 16 * n, n⟩
  obtain ⟨hsf8, hv8, hmc8, hfr8, hmod8, hV8, hd8, hp8, _, _, hrep8, hleaf8⟩ :=
    lcpTreeProg_spec (w := w) lcpD (sa := sa) (lcp := lcpArray T.reverse sa) (s₀ := s₇)
      ⟨by dsimp only [lcpD]; omega, by dsimp only [lcpD]; omega, by dsimp only [lcpD]; omega,
       by dsimp only [lcpD]; omega, by dsimp only [lcpD]; omega, by dsimp only [lcpD]; omega,
       by dsimp only [lcpD]; omega, by dsimp only [lcpD]; omega⟩
      hn hsa_len hlcp_len hlcp0
      (fun i hi => by
        dsimp only [lcpD] at hi
        rw [list_getD_eq_getElem_core (hsa_len.symm ▸ hi)]; exact le_of_lt (hsa_lt i hi))
      hlcp_le hs7_sa_mem hlcp7
      (by dsimp only [lcpD]; rw [hfr7, hfr6, hfr5, hfr4, hfr3, hfr2, hfr1]; omega)
      (hfa _ (by dsimp only [lcpD]; omega)) (hfa _ (by dsimp only [lcpD]; omega))
  set s₈ := (Memory.spec 0).clientState s₇ (lcpTreeProg lcpD) with hs₈_def
  set V₈ := (Memory.spec 0).clientResult s₇ (lcpTreeProg lcpD) with hV₈_def
  dsimp only [lcpD] at hfr8 hmod8 hV8 hd8 hp8 hrep8 hleaf8
  change s₈.frontier = s₇.frontier at hfr8
  -- Assemble Stage A
  have hst_all : (Memory.spec 0).clientState s₀ (dawgSuffixStageProg d) = s₈ := by
    unfold dawgSuffixStageProg
    rw [clientState_bind, ← hs₁_def, clientState_bind, ← hs₂_def, clientState_bind, ← hs₃_def,
      clientState_bind, ← hs₄_def, clientState_bind, ← hs₅_def, clientState_bind, ← hs₆_def,
      clientState_bind, ← hs₇_def, ← hs₈_def]
  have hres_all : (Memory.spec 0).clientResult s₀ (dawgSuffixStageProg d) = V₈ := by
    unfold dawgSuffixStageProg
    rw [clientResult_bind, ← hs₁_def, clientResult_bind, ← hs₂_def, clientResult_bind, ← hs₃_def,
      clientResult_bind, ← hs₄_def, clientResult_bind, ← hs₅_def, clientResult_bind, ← hs₆_def,
      clientResult_bind, ← hs₇_def, ← hV₈_def]
  have hsf_all : DAWGSuffixStageSafe w d s₀ := by
    unfold DAWGSuffixStageSafe; dsimp only
    rw [← hs₁_def, ← hs₂_def, ← hs₃_def, ← hs₄_def, ← hs₅_def, ← hs₆_def, ← hs₇_def]
    exact ⟨hn, hfit_ar, hsf1, hsf2, hsf3, hsf4, hsf5, hsf6, hsf7, hsf8⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (dawgSuffixStageProg d)) := by
    unfold dawgSuffixStageProg
    refine validHistory_bind_step hv1 ?_; rw [← hs₁_def]
    refine validHistory_bind_step hv2 ?_; rw [← hs₂_def]
    refine validHistory_bind_step hv3 ?_; rw [← hs₃_def]
    refine validHistory_bind_step hv4 ?_; rw [← hs₄_def]
    refine validHistory_bind_step hv5 ?_; rw [← hs₅_def]
    refine validHistory_bind_step hv6 ?_; rw [← hs₆_def]
    refine validHistory_bind_step hv7 ?_; rw [← hs₇_def]
    exact hv8
  have hmc_all : memoryCost (dawgSuffixStageProg d) s₀ ≤ (16 * n + 3) * c + 439 * n + 13 := by
    unfold dawgSuffixStageProg
    rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', ← hs₂_def, memoryCost_bind', ← hs₃_def,
      memoryCost_bind', ← hs₄_def, memoryCost_bind', ← hs₅_def, memoryCost_bind', ← hs₆_def,
      memoryCost_bind', ← hs₇_def]
    change memoryCost (radixReduceProg ⟨d.tBase, b + 2 * n, scr, scr + n, scr + 2 * n,
      scr + 3 * n, n⟩) s₀ + (memoryCost (reverseProg ⟨d.tBase, b, n⟩) s₁ +
      (memoryCost (reverseProg ⟨b + 2 * n, b + n, n⟩) s₂ + (memoryCost (copyProg ⟨b + n, scr, n⟩)
      s₃ + (memoryCost (dc3Prog dc3D) s₄ + (memoryCost (copyProg ⟨scr + 4 * n, b + 3 * n, n⟩) s₅ +
      (memoryCost (kasaiProg ⟨b, b + 3 * n, b + 18 * n, b + 4 * n, n⟩) s₆ +
      memoryCost (lcpTreeProg lcpD) s₇)))))) ≤ (16 * n + 3) * c + 439 * n + 13
    dsimp only [dc3D, lcpD] at hmc1 hmc2 hmc3 hmc4 hmc5 hmc6 hmc7 hmc8 ⊢
    omega
  have hs8_rRed : ∀ i < n, s₈.mem (b + n + i) = s₃.mem (b + n + i) := fun i hi =>
    (hmod8 _ (by omega)).trans ((hmod7 _ (by omega) (by omega)).trans
      ((hmod6 _ (by omega)).trans ((hmod5 _ (by omega)).trans (hmod4 _ (by omega)))))
  refine ⟨hsf_all, hv_all, hmc_all,
    by rw [hst_all]; exact hfr8.trans (hfr7.trans (hfr6.trans (hfr5.trans
      (hfr4.trans (hfr3.trans (hfr2.trans hfr1)))))),
    fun a ha => by
      dsimp only [dawgArenaSize] at ha
      rw [hst_all]; exact (hmod8 a (by omega)).trans (hs7_out a ha),
    by rw [hres_all]; exact hV8,
    fun ⟨i, hi⟩ => by
      dsimp only at hi
      change ((Memory.spec 0).clientState s₀ (dawgSuffixStageProg d)).mem (b + i) = T.reverse[i]
      rw [hst_all, hmod8 _ (by omega), hmod7 _ (by omega) (by omega)]; exact hs6_R_mem.get i hi,
    fun i hi => by rw [hst_all, hs8_rRed i hi]; exact hs3_rRed_rng i hi,
    fun i hi j hj => by rw [hst_all, hs8_rRed i hi, hs8_rRed j hj]; exact hs3_rRed_ord i hi j hj,
    fun u hu => by rw [hst_all]; exact hd8 u hu,
    fun u hu => by rw [hst_all]; exact hp8 u hu,
    fun u hu => by rw [hst_all]; exact hrep8 u hu,
    fun r hr => by rw [hst_all]; exact hleaf8 r hr,
    fun p hp => by
      dsimp only [dawgInvBase]
      rw [hst_all, hmod8 _ (by omega)]
      obtain ⟨r, hr, hsar⟩ := hsa_valid.exists_getElem_eq (by rw [hR_len]; exact hp)
      have hr_n : r < n := by omega
      have h1 := hinv7 r hr_n
      rw [list_getD_eq_getElem_core (by omega), hsar] at h1
      have h2 := (invSA_spec hsa_valid).2 r hr
      rw [hsar] at h2
      exact h1.trans h2.symm⟩

/-! ### Stage B specification (`dawgGraphStageProg_spec`) -/

private theorem dawgGraphStageProg_spec {w : ℕ} (d : DAWGCoreArgs)
    {S : Fin d.k → List ℕ} {seps : Fin d.k → ℕ}
    (hsep : HasUniqueEndMarkers S seps) {s₀ : Memory.State}
    (hd : DAWGCoreDisjoint d)
    (hT_len : (concatStrings S).length = d.n) (hn : 0 < d.n)
    (hsepPos : ∀ j : Fin d.k, s₀.mem (d.sepRevPosBase + j.val) < d.n ∧
      (concatStrings S).reverse.getD (s₀.mem (d.sepRevPosBase + j.val)) 0 = seps j)
    (hR_mem : Block.HoldsList (dawgRBase d.arenaBase d.n) (concatStrings S).reverse s₀.mem)
    (hR_fit : ∀ c ∈ (concatStrings S).reverse, Fits w c)
    (hrRed_rng : ∀ i < d.n, 1 ≤ s₀.mem (dawgRRedBase d.arenaBase d.n + i) ∧
      s₀.mem (dawgRRedBase d.arenaBase d.n + i) ≤ d.n)
    (hrRed_ord : ∀ i < d.n, ∀ j < d.n,
      ((concatStrings S).reverse.getD i 0 < (concatStrings S).reverse.getD j 0 ↔
        s₀.mem (dawgRRedBase d.arenaBase d.n + i) < s₀.mem (dawgRRedBase d.arenaBase d.n + j)) ∧
      ((concatStrings S).reverse.getD i 0 = (concatStrings S).reverse.getD j 0 ↔
        s₀.mem (dawgRRedBase d.arenaBase d.n + i) = s₀.mem (dawgRRedBase d.arenaBase d.n + j)))
    (hd_mem : ∀ u < (buildLCPTree d.n (suffixArray (concatStrings S).reverse)
        (lcpArray (concatStrings S).reverse (suffixArray (concatStrings S).reverse))).numNodes,
      s₀.mem (dawgDepthBase d.arenaBase d.n + u) =
        (buildLCPTree d.n (suffixArray (concatStrings S).reverse)
          (lcpArray (concatStrings S).reverse (suffixArray (concatStrings S).reverse))).depth.getD u
          0)
    (hp_mem : ∀ u < (buildLCPTree d.n (suffixArray (concatStrings S).reverse)
        (lcpArray (concatStrings S).reverse (suffixArray (concatStrings S).reverse))).numNodes,
      s₀.mem (dawgParentBase d.arenaBase d.n + u) =
        (buildLCPTree d.n (suffixArray (concatStrings S).reverse)
          (lcpArray (concatStrings S).reverse (suffixArray (concatStrings S).reverse))).parent.getD
          u 0)
    (hrep_mem : ∀ u < (buildLCPTree d.n (suffixArray (concatStrings S).reverse)
        (lcpArray (concatStrings S).reverse (suffixArray (concatStrings S).reverse))).numNodes,
      s₀.mem (dawgRepBase d.arenaBase d.n + u) =
        (buildLCPTree d.n (suffixArray (concatStrings S).reverse)
          (lcpArray (concatStrings S).reverse (suffixArray (concatStrings S).reverse))).rep.getD
          u 0)
    (hleaf_mem : ∀ r < d.n, s₀.mem (dawgLeafBase d.arenaBase d.n + r) =
      (buildLCPTree d.n (suffixArray (concatStrings S).reverse)
        (lcpArray (concatStrings S).reverse
          (suffixArray (concatStrings S).reverse))).leafOfRank.getD r 0)
    (hinv_mem : ∀ p < d.n, s₀.mem (dawgInvBase d.arenaBase d.n + p) =
      (invSA (suffixArray (concatStrings S).reverse)).getD p 0)
    (hfr_sp : d.sepRevPosBase + d.k ≤ s₀.frontier)
    (hfr_ar : d.arenaBase + dawgArenaSize d.n ≤ s₀.frontier)
    (hfit_sp : Fits w (d.sepRevPosBase + d.k))
    (hfit_ar : Fits w (d.arenaBase + dawgArenaSize d.n)) :
    let T := concatStrings S
    let sa := suffixArray T.reverse
    let t := buildLCPTree d.n sa (lcpArray T.reverse sa)
    let raw := rawDawgEdges T.reverse sa t
    let pruned := prunedDawgEdges T.reverse t seps raw
    let s' := (Memory.spec 0).clientState s₀ (dawgGraphStageProg (d, t.numNodes))
    let res := (Memory.spec 0).clientResult s₀ (dawgGraphStageProg (d, t.numNodes))
    DAWGGraphStageSafe w (d, t.numNodes) s₀ ∧
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (dawgGraphStageProg (d, t.numNodes))) ∧
      memoryCost (dawgGraphStageProg (d, t.numNodes)) s₀ ≤ 356 * d.n + 50 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.arenaBase + 19 * d.n ≤ a ∧ a < d.arenaBase + dawgArenaSize d.n) →
        s'.mem a = s₀.mem a) ∧
      res.V = t.numNodes ∧ res.rawE = raw.length ∧ res.rawE ≤ 3 * d.n ∧
      res.prunedE = s'.mem (dawgAdjHeadBase d.arenaBase d.n + t.numNodes) ∧
      res.prunedE ≤ res.rawE ∧
      (∀ v < t.numNodes, s'.mem (dawgSepFlagBase d.arenaBase d.n + v) =
        if isSepNodeBool T.reverse t seps v then 1 else 0) ∧
      s'.mem (dawgAdjHeadBase d.arenaBase d.n + 0) = 0 ∧
      (∀ v < t.numNodes, s'.mem (dawgAdjHeadBase d.arenaBase d.n + v) ≤
        s'.mem (dawgAdjHeadBase d.arenaBase d.n + (v + 1))) ∧
      (∀ u < t.numNodes, ∀ p,
        s'.mem (dawgAdjHeadBase d.arenaBase d.n + u) ≤ p →
        p < s'.mem (dawgAdjHeadBase d.arenaBase d.n + (u + 1)) →
        (u, s'.mem (dawgAdjCharBase d.arenaBase d.n + p),
          s'.mem (dawgAdjDstBase d.arenaBase d.n + p)) ∈ pruned ∧
        s'.mem (dawgAdjDstBase d.arenaBase d.n + p) < t.numNodes) ∧
      (∀ u < t.numNodes, ∀ c y, (u, c, y) ∈ pruned →
        ∃ p, s'.mem (dawgAdjHeadBase d.arenaBase d.n + u) ≤ p ∧
          p < s'.mem (dawgAdjHeadBase d.arenaBase d.n + (u + 1)) ∧
          s'.mem (dawgAdjCharBase d.arenaBase d.n + p) = c ∧
          s'.mem (dawgAdjDstBase d.arenaBase d.n + p) = y) ∧
      (∀ u < t.numNodes, ∀ p₁ p₂,
        s'.mem (dawgAdjHeadBase d.arenaBase d.n + u) ≤ p₁ → p₁ < p₂ →
        p₂ < s'.mem (dawgAdjHeadBase d.arenaBase d.n + (u + 1)) →
        s'.mem (dawgAdjCharBase d.arenaBase d.n + p₁) <
          s'.mem (dawgAdjCharBase d.arenaBase d.n + p₂)) ∧
      (∀ v < t.numNodes,
        (s'.mem (dawgReachBase d.arenaBase d.n + v) = 1 ↔
          dawgReachable T.reverse t seps raw v) ∧
        (s'.mem (dawgReachBase d.arenaBase d.n + v) = 0 ∨
          s'.mem (dawgReachBase d.arenaBase d.n + v) = 1)) ∧
      (∀ p < t.numNodes, s'.mem (dawgTopoBase d.arenaBase d.n + p) < t.numNodes) ∧
      (∀ u < t.numNodes, ∃ p < t.numNodes, s'.mem (dawgTopoBase d.arenaBase d.n + p) = u) ∧
      (∀ p₁ p₂, p₁ < p₂ → p₂ < t.numNodes →
        t.depth.getD (s'.mem (dawgTopoBase d.arenaBase d.n + p₁)) 0 ≤
          t.depth.getD (s'.mem (dawgTopoBase d.arenaBase d.n + p₂)) 0) := by
  set n := d.n
  set b := d.arenaBase
  set scr := b + 42 * n + 2
  set T := concatStrings S with hT_def
  set sa := suffixArray T.reverse with hsa_def
  set t := buildLCPTree n sa (lcpArray T.reverse sa) with ht_def
  set V := t.numNodes with hV_def
  set raw := rawDawgEdges T.reverse sa t with hraw_def
  set pruned := prunedDawgEdges T.reverse t seps raw with hpr_def
  have hfr_ar' : b + (69 * n + 10) ≤ s₀.frontier := hfr_ar
  have hfa : ∀ m ≤ b + (69 * n + 10), Fits w m := fun _ h => hfit_ar.of_le h
  have hR_len : T.reverse.length = n := by rw [List.length_reverse, hT_len]
  have hk_le : d.k ≤ n := hT_len ▸ card_le_length_concatStrings hsep
  have hsa_valid : IsSuffixArray T.reverse sa := isSuffixArray_suffixArray T.reverse
  have hT_pos : 0 < T.length := by omega
  have hspec := buildLCPTree_spec hsa_valid (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [hR_len, ← ht_def] at hspec
  have hV_pos : 1 ≤ V := hspec.1
  have hV_le : V ≤ 2 * n := hspec.2.1
  have hd0 : t.depth.getD 0 0 = 0 := hspec.2.2.2.2.2.2.2.2.1
  have hdep_le : ∀ u < V, t.depth.getD u 0 ≤ n := fun u hu => by
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · rw [hd0]; exact Nat.zero_le _
    · have := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu0 hu).2.2.2.2.2.2.1; omega
  have hpar_lt : ∀ u, 0 < u → u < V → t.parent.getD u 0 < V := fun u hu0 hu =>
    (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu0 hu).2.1
  have hpar_dlt : ∀ u, 0 < u → u < V → t.depth.getD (t.parent.getD u 0) 0 < t.depth.getD u 0 :=
    fun u hu0 hu => (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu0 hu).2.2.1
  have hrep_lt : ∀ y, 0 < y → y < V → t.rep.getD y 0 < n := fun y hy0 hy => by
    have h1 := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y hy0 hy).1
    have h2 := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y hy0 hy).2.2.2.2.2.2.1; omega
  have hrep1_lt : ∀ y, 0 < y → y < V → 2 ≤ t.depth.getD y 0 → t.rep.getD y 0 + 1 < n :=
    fun y hy0 hy hd2 => by
      have h2 := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y hy0 hy).2.2.2.2.2.2.1; omega
  have hrk_lt : ∀ p < n, (invSA sa).getD p 0 < n := fun p hp => by
    obtain ⟨r, hr, hsar⟩ := hsa_valid.exists_getElem_eq (by rw [hR_len]; exact hp)
    have h2 := (invSA_spec hsa_valid).2 r hr
    rw [hsar] at h2; rw [h2]; rw [hsa_valid.length_eq, hR_len] at hr; exact hr
  have hleaf_lt : ∀ r < n, t.leafOfRank.getD r 0 < V := fun r hr =>
    (hspec.2.2.2.2.2.2.2.2.2.2.2.2.1 r hr).2.1
  have hprim_spec : ∀ y, 0 < y → y < V →
      primaryParentOf t (invSA sa) y < V ∧
      t.depth.getD (primaryParentOf t (invSA sa) y) 0 = t.depth.getD y 0 - 1 := fun y hy0 hy => by
    have h := primaryParentOf_spec hsa_valid hT_pos hy0 (by rw [hT_len, ← ht_def]; exact hy)
    dsimp only at h; rw [hT_len, ← ht_def] at h; exact ⟨h.1, h.2.1⟩
  have hraw_le : raw.length ≤ 3 * n := by
    have h := rawDawgEdges_length_le hsa_valid hT_pos
    rw [hT_len, ← ht_def, ← hraw_def] at h; exact h
  have hraw_props : ∀ e ∈ raw, e.1 < V ∧ 0 < e.2.2 ∧ e.2.2 < V ∧
      e.2.1 = T.reverse.getD (t.rep.getD e.2.2 0) 0 := by
    have h := rawDawgEdges_entry_props hsa_valid hT_pos
    dsimp only at h; rw [hT_len, ← ht_def, ← hraw_def] at h; exact h
  have hraw_det : ∀ i < raw.length, ∀ j < raw.length,
      (raw.getD i (0, 0, 0)).1 = (raw.getD j (0, 0, 0)).1 →
      (raw.getD i (0, 0, 0)).2.1 = (raw.getD j (0, 0, 0)).2.1 → i = j := by
    have h := rawDawgEdges_det hsa_valid hT_pos
    dsimp only at h; rw [hT_len, ← ht_def, ← hraw_def] at h; exact h
  -- Step 1: primaryParentsProg
  let ppD : PrimParArgs := ⟨b + 5 * n, b + 7 * n, b + 13 * n, b + 15 * n, b + 18 * n,
    b + 19 * n, scr, V, n⟩
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hprim1⟩ :=
    primaryParentsProg_spec (w := w) ppD (t := t) (rk := invSA sa) (s₀ := s₀)
      ⟨by dsimp only [ppD]; omega, by dsimp only [ppD]; omega, by dsimp only [ppD]; omega,
       by dsimp only [ppD]; omega, by dsimp only [ppD]; omega, by dsimp only [ppD]; omega,
       by dsimp only [ppD]; omega, by dsimp only [ppD]; omega, by dsimp only [ppD]; omega,
       by dsimp only [ppD]; omega, by dsimp only [ppD]; omega⟩
      rfl hV_pos hn hd0 hdep_le hpar_lt hpar_dlt hrep1_lt hrk_lt hleaf_lt
      (fun y hy0 hy _ => (hprim_spec y hy0 hy).2)
      hd_mem hp_mem hrep_mem hleaf_mem hinv_mem
      (by dsimp only [ppD]; omega) (by dsimp only [ppD]; omega) (by dsimp only [ppD]; omega)
      (by dsimp only [ppD]; omega) (by dsimp only [ppD]; omega) (by dsimp only [ppD]; omega)
      (by dsimp only [ppD]; omega)
      (hfa _ (by dsimp only [ppD]; omega)) (hfa _ (by dsimp only [ppD]; omega))
      (hfa _ (by dsimp only [ppD]; omega)) (hfa _ (by dsimp only [ppD]; omega))
      (hfa _ (by dsimp only [ppD]; omega)) (hfa _ (by dsimp only [ppD]; omega))
      (hfa _ (by dsimp only [ppD]; omega)) (hfa _ (by dsimp only [ppD]; omega))
  set s₁ := (Memory.spec 0).clientState s₀ (primaryParentsProg ppD) with hs₁_def
  dsimp only [ppD] at hfr1 hmod1 hprim1
  change s₁.frontier = s₀.frontier at hfr1
  have hs1_out : ∀ a, ¬(b + 19 * n ≤ a ∧ a < b + (69 * n + 10)) → s₁.mem a = s₀.mem a :=
    fun a ha => hmod1 a (by omega) (by omega)
  -- Step 2: emitEdgesProg
  let eeD : EmitEdgesArgs := ⟨b, b + 5 * n, b + 7 * n, b + 13 * n, b + 19 * n,
    b + 21 * n, b + 24 * n, b + 27 * n, V, n⟩
  obtain ⟨hsf2, hv2, hmc2, hfr2, hE2, hmod2, hedges2⟩ :=
    emitEdgesProg_spec (w := w) (maxE := 3 * n) eeD (R := T.reverse) (sa := sa) (t := t) (s₀ := s₁)
      ⟨by dsimp only [eeD]; omega, by dsimp only [eeD]; omega, by dsimp only [eeD]; omega,
       by dsimp only [eeD]; omega, by dsimp only [eeD]; omega, by dsimp only [eeD]; omega,
       by dsimp only [eeD]; omega, by dsimp only [eeD]; omega, by dsimp only [eeD]; omega,
       by dsimp only [eeD]; omega, by dsimp only [eeD]; omega, by dsimp only [eeD]; omega,
       by dsimp only [eeD]; omega, by dsimp only [eeD]; omega, by dsimp only [eeD]; omega,
       by dsimp only [eeD]; omega, by dsimp only [eeD]; omega, by dsimp only [eeD]; omega⟩
      rfl hV_pos hR_len hraw_le hrep_lt hpar_lt hpar_dlt
      (fun y hy0 hy => (hprim_spec y hy0 hy).1)
      (hR_mem.frame fun a ha1 ha2 => hs1_out a (by dsimp only [dawgRBase] at ha1 ha2; omega)) hR_fit
      (fun u hu => by dsimp only [eeD] at hu ⊢; exact (hs1_out _ (by omega)).trans (hd_mem u hu))
      (fun u hu => by dsimp only [eeD] at hu ⊢; exact (hs1_out _ (by omega)).trans (hp_mem u hu))
      (fun u hu => by dsimp only [eeD] at hu ⊢; exact (hs1_out _ (by omega)).trans (hrep_mem u hu))
      hprim1
      (by dsimp only [eeD]; rw [hfr1]; omega) (by dsimp only [eeD]; rw [hfr1]; omega)
      (by dsimp only [eeD]; rw [hfr1]; omega) (by dsimp only [eeD]; rw [hfr1]; omega)
      (by dsimp only [eeD]; rw [hfr1]; omega) (by dsimp only [eeD]; rw [hfr1]; omega)
      (by dsimp only [eeD]; rw [hfr1]; omega) (by dsimp only [eeD]; rw [hfr1]; omega)
      (hfa _ (by dsimp only [eeD]; omega)) (hfa _ (by dsimp only [eeD]; omega))
      (hfa _ (by dsimp only [eeD]; omega)) (hfa _ (by dsimp only [eeD]; omega))
      (hfa _ (by dsimp only [eeD]; omega)) (hfa _ (by dsimp only [eeD]; omega))
      (hfa _ (by dsimp only [eeD]; omega)) (hfa _ (by dsimp only [eeD]; omega))
      (hfa _ (by dsimp only [eeD]; omega))
  set s₂ := (Memory.spec 0).clientState s₁ (emitEdgesProg eeD) with hs₂_def
  set E₂ := (Memory.spec 0).clientResult s₁ (emitEdgesProg eeD) with hE₂_def
  dsimp only [eeD] at hfr2 hE2 hmod2 hedges2
  change s₂.frontier = s₁.frontier at hfr2
  change E₂ = raw.length at hE2
  have hs2_out : ∀ a, ¬(b + 19 * n ≤ a ∧ a < b + (69 * n + 10)) → s₂.mem a = s₀.mem a :=
    fun a ha => (hmod2 a (by omega) (by omega) (by omega)).trans (hs1_out a ha)
  -- Step 3: sepMarkProg
  let smD : SepMarkArgs := ⟨b + n, d.sepRevPosBase, b + 13 * n, scr, b + 30 * n, V, n, d.k⟩
  obtain ⟨hsf3, hv3, hmc3, hfr3, hmod3, hsep3⟩ :=
    sepMarkProg_spec (w := w) smD (R := T.reverse) (t := t) (seps := seps) (s₀ := s₂)
      ⟨by dsimp only [smD]; omega, by dsimp only [smD]; omega,
       by have := hd.sep_arena; dsimp only [smD, dawgArenaSize] at this ⊢; omega,
       by have := hd.sep_arena; dsimp only [smD, dawgArenaSize] at this ⊢; omega,
       by dsimp only [smD]; omega, by dsimp only [smD]; omega, by dsimp only [smD]; omega⟩
      (fun i hi => by dsimp only [smD] at hi ⊢; rw [hs2_out _ (by omega)]; exact (hrRed_rng i hi).2)
      (fun i hi j hj => by
        dsimp only [smD] at hi hj ⊢
        rw [hs2_out _ (by omega), hs2_out _ (by omega)]; exact (hrRed_ord i hi j hj).2)
      (fun j => by
        dsimp only [smD]
        rw [hs2_out _ (by have := hd.sep_arena; dsimp only [dawgArenaSize] at this; omega)]
        exact hsepPos j)
      (fun v hv => by dsimp only [smD] at hv ⊢; exact (hs2_out _ (by omega)).trans (hrep_mem v hv))
      hrep_lt
      (by dsimp only [smD]; rw [hfr2, hfr1]; omega)
      (by dsimp only [smD]; rw [hfr2, hfr1]; exact hfr_sp)
      (by dsimp only [smD]; rw [hfr2, hfr1]; omega)
      (by dsimp only [smD]; rw [hfr2, hfr1]; omega)
      (by dsimp only [smD]; rw [hfr2, hfr1]; omega)
      (hfa _ (by dsimp only [smD]; omega)) hfit_sp
      (hfa _ (by dsimp only [smD]; omega)) (hfa _ (by dsimp only [smD]; omega))
      (hfa _ (by dsimp only [smD]; omega))
  set s₃ := (Memory.spec 0).clientState s₂ (sepMarkProg smD) with hs₃_def
  dsimp only [smD] at hfr3 hmod3 hsep3
  change s₃.frontier = s₂.frontier at hfr3
  have hs3_out : ∀ a, ¬(b + 19 * n ≤ a ∧ a < b + (69 * n + 10)) → s₃.mem a = s₀.mem a :=
    fun a ha => (hmod3 a (by omega) (by omega)).trans (hs2_out a ha)
  -- Step 4: edgeSortPruneProg
  let epD : EdgeSortPruneArgs := ⟨b + n, b + 13 * n, b + 30 * n,
    b + 21 * n, b + 24 * n, b + 27 * n, b + 32 * n, b + 34 * n + 2, b + 37 * n + 2,
    scr, V, n, E₂⟩
  have hE2_le : E₂ ≤ 3 * n := by omega
  obtain ⟨hsf4, hv4, hmc4, hfr4, hres4, hmod4, hah0, hah_mono, hah_le, hadj_fwd, hadj_bwd,
    hadj_sort⟩ :=
    edgeSortPruneProg_spec (w := w) epD (R := T.reverse) (t := t) (seps := seps) (raw := raw)
      (s₀ := s₃)
      ⟨fun a ha => by
         rcases ha with h | h | h | h | h | h <;> dsimp only [epD] at h ⊢ <;> omega,
       fun a ha => by
         rcases ha with h | h | h | h | h | h <;> dsimp only [epD] at h ⊢ <;> omega,
       fun a ha => by
         rcases ha with h | h | h | h | h | h <;> dsimp only [epD] at h ⊢ <;> omega,
       fun a ha => by
         rcases ha with h | h | h | h | h | h <;> dsimp only [epD] at h ⊢ <;> omega,
       by dsimp only [epD]; omega, by dsimp only [epD]; omega, by dsimp only [epD]; omega,
       by dsimp only [epD]; omega, by dsimp only [epD]; omega, by dsimp only [epD]; omega⟩
      hE2.symm
      (fun i hi => by
        dsimp only [epD] at hi ⊢
        have hi_r : i < raw.length := by omega
        have h1 := hedges2 i hi_r
        rw [list_getD_eq_getElem_core hi_r]
        have hs := congrArg Prod.fst h1
        have hc := congrArg (fun x => x.2.1) h1
        have hd' := congrArg (fun x => x.2.2) h1
        exact ⟨(hmod3 _ (by omega) (by omega)).trans hs,
          (hmod3 _ (by omega) (by omega)).trans hc, (hmod3 _ (by omega) (by omega)).trans hd'⟩)
      (fun i hi => by
        have hi_r : i < raw.length := by dsimp only [epD] at hi; omega
        rw [list_getD_eq_getElem_core hi_r]; exact hraw_props _ (List.getElem_mem hi_r))
      (fun i hi j hj => by dsimp only [epD] at hi hj; exact hraw_det i (by omega) j (by omega))
      (fun i hi => by dsimp only [epD] at hi ⊢; rw [hs3_out _ (by omega)]; exact (hrRed_rng i hi).2)
      (fun i hi j hj => by
        dsimp only [epD] at hi hj ⊢
        rw [hs3_out _ (by omega), hs3_out _ (by omega)]; exact hrRed_ord i hi j hj)
      (fun v hv => by dsimp only [epD] at hv ⊢; exact (hs3_out _ (by omega)).trans (hrep_mem v hv))
      hrep_lt hsep3
      (fun i hi => by
        dsimp only [epD] at hi ⊢
        have hi_r : i < raw.length := by omega
        have hc := congrArg (fun x => x.2.1) (hedges2 i hi_r)
        dsimp only at hc
        rw [hmod3 _ (by omega) (by omega), hc]
        have hp := hraw_props _ (List.getElem_mem hi_r)
        rw [hp.2.2.2, list_getD_eq_getElem_core (by have := hrep_lt _ hp.2.1 hp.2.2.1; omega)]
        exact hR_fit _ (List.getElem_mem _))
      (by dsimp only [epD]; rw [hfr3, hfr2, hfr1]; omega)
      (by dsimp only [epD]; rw [hfr3, hfr2, hfr1]; omega)
      (by dsimp only [epD]; rw [hfr3, hfr2, hfr1]; omega)
      (by dsimp only [epD]; rw [hfr3, hfr2, hfr1]; omega)
      (by dsimp only [epD]; rw [hfr3, hfr2, hfr1]; omega)
      (by dsimp only [epD]; rw [hfr3, hfr2, hfr1]; omega)
      (by dsimp only [epD]; rw [hfr3, hfr2, hfr1]; omega)
      (by dsimp only [epD]; rw [hfr3, hfr2, hfr1]; omega)
      (by dsimp only [epD]; rw [hfr3, hfr2, hfr1]; omega)
      (by dsimp only [epD]; rw [hfr3, hfr2, hfr1]; omega)
      (hfa _ (by dsimp only [epD]; omega)) (hfa _ (by dsimp only [epD]; omega))
      (hfa _ (by dsimp only [epD]; omega)) (hfa _ (by dsimp only [epD]; omega))
      (hfa _ (by dsimp only [epD]; omega)) (hfa _ (by dsimp only [epD]; omega))
      (hfa _ (by dsimp only [epD]; omega)) (hfa _ (by dsimp only [epD]; omega))
      (hfa _ (by dsimp only [epD]; omega)) (hfa _ (by dsimp only [epD]; omega))
  set s₄ := (Memory.spec 0).clientState s₃ (edgeSortPruneProg epD) with hs₄_def
  set prE₄ := (Memory.spec 0).clientResult s₃ (edgeSortPruneProg epD) with hprE₄_def
  dsimp only [epD] at hfr4 hres4 hmod4 hah0 hah_mono hah_le hadj_fwd hadj_bwd hadj_sort
  change s₄.frontier = s₃.frontier at hfr4
  have hs4_out : ∀ a, ¬(b + 19 * n ≤ a ∧ a < b + (69 * n + 10)) → s₄.mem a = s₀.mem a :=
    fun a ha => (hmod4 a (by omega) (by omega) (by omega) (by omega)).trans (hs3_out a ha)
  -- Step 5: bfsReachProg
  let bfsD : BFSArgs := ⟨b + 32 * n, b + 37 * n + 2, b + 40 * n + 2, scr, V, E₂⟩
  obtain ⟨hsf5, hv5, hmc5, hfr5, hmod5, hreach5⟩ :=
    bfsReachProg_spec (w := w) bfsD (edges := pruned) (s₀ := s₄)
      ⟨by dsimp only [bfsD]; omega, by dsimp only [bfsD]; omega, by dsimp only [bfsD]; omega,
       by dsimp only [bfsD]; omega, by dsimp only [bfsD]; omega⟩
      hV_pos hah_mono hah_le
      (fun u hu c z hcz => by
        obtain ⟨hraw_cz, _⟩ := List.mem_filter.mp hcz
        have hz_lt := (hraw_props _ hraw_cz).2.2.1
        obtain ⟨p, hp1, hp2, _, hpd⟩ := hadj_bwd u hu c z hcz
        exact ⟨hz_lt, p, hp1, hp2, hpd⟩)
      (fun u hu p hp1 hp2 => by
        obtain ⟨he, hlt⟩ := hadj_fwd u hu p hp1 hp2; exact ⟨hlt, _, he⟩)
      (by dsimp only [bfsD]; rw [hfr4, hfr3, hfr2, hfr1]; omega)
      (by dsimp only [bfsD]; rw [hfr4, hfr3, hfr2, hfr1]; omega)
      (by dsimp only [bfsD]; rw [hfr4, hfr3, hfr2, hfr1]; omega)
      (by dsimp only [bfsD]; rw [hfr4, hfr3, hfr2, hfr1]; omega)
      (hfa _ (by dsimp only [bfsD]; omega)) (hfa _ (by dsimp only [bfsD]; omega))
      (hfa _ (by dsimp only [bfsD]; omega)) (hfa _ (by dsimp only [bfsD]; omega))
      (hfa _ (by dsimp only [bfsD]; omega))
  set s₅ := (Memory.spec 0).clientState s₄ (bfsReachProg bfsD) with hs₅_def
  dsimp only [bfsD] at hfr5 hmod5 hreach5
  change s₅.frontier = s₄.frontier at hfr5
  have hs5_out : ∀ a, ¬(b + 19 * n ≤ a ∧ a < b + (69 * n + 10)) → s₅.mem a = s₀.mem a :=
    fun a ha => (hmod5 a (by omega) (by omega)).trans (hs4_out a ha)
  -- Step 6: topoSortProg
  let topoD : TopoArgs := ⟨b + 5 * n, scr, scr + 2 * n, scr + 3 * n + 2, b + 67 * n + 10, V, n⟩
  obtain ⟨hsf6, hv6, hmc6, hfr6, hmod6, htp_lt, htp_surj, htp_mono⟩ :=
    topoSortProg_spec (w := w) topoD (s₀ := s₅)
      ⟨by dsimp only [topoD]; omega, by dsimp only [topoD]; omega, by dsimp only [topoD]; omega,
       by dsimp only [topoD]; omega, by dsimp only [topoD]; omega, by dsimp only [topoD]; omega,
       by dsimp only [topoD]; omega⟩
      (fun u hu => by
        dsimp only [topoD] at hu ⊢; rw [hs5_out _ (by omega), hd_mem u hu]; exact hdep_le u hu)
      (by dsimp only [topoD]; rw [hfr5, hfr4, hfr3, hfr2, hfr1]; omega)
      (by dsimp only [topoD]; rw [hfr5, hfr4, hfr3, hfr2, hfr1]; omega)
      (hfa _ (by dsimp only [topoD]; omega)) (hfa _ (by dsimp only [topoD]; omega))
      (hfa _ (by dsimp only [topoD]; omega))
  set s₆ := (Memory.spec 0).clientState s₅ (topoSortProg topoD) with hs₆_def
  dsimp only [topoD] at hfr6 hmod6 htp_lt htp_surj htp_mono
  change s₆.frontier = s₅.frontier at hfr6
  -- Assemble Stage B
  have hst_all : (Memory.spec 0).clientState s₀ (dawgGraphStageProg (d, V)) = s₆ := by
    unfold dawgGraphStageProg
    rw [clientState_bind, ← hs₁_def, clientState_bind, ← hs₂_def, ← hE₂_def,
      clientState_bind, ← hs₃_def, clientState_bind, ← hs₄_def, ← hprE₄_def,
      clientState_bind, ← hs₅_def, clientState_bind, ← hs₆_def, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (dawgGraphStageProg (d, V)) =
      ⟨V, E₂, prE₄⟩ := by
    unfold dawgGraphStageProg
    rw [clientResult_bind, ← hs₁_def, clientResult_bind, ← hs₂_def, ← hE₂_def,
      clientResult_bind, ← hs₃_def, clientResult_bind, ← hs₄_def, ← hprE₄_def,
      clientResult_bind, ← hs₅_def, clientResult_bind, ← hs₆_def, clientResult_pure]
  have hsf_all : DAWGGraphStageSafe w (d, V) s₀ := by
    unfold DAWGGraphStageSafe; dsimp only
    rw [← hs₁_def, ← hs₂_def, ← hE₂_def, ← hs₃_def, ← hs₄_def, ← hs₅_def]
    exact ⟨hn, hfit_ar, hsf1, hsf2, hsf3, hsf4, hsf5, hsf6⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (dawgGraphStageProg (d, V))) := by
    unfold dawgGraphStageProg
    refine validHistory_bind_step hv1 ?_; rw [← hs₁_def]
    refine validHistory_bind_step hv2 ?_; rw [← hs₂_def, ← hE₂_def]
    refine validHistory_bind_step hv3 ?_; rw [← hs₃_def]
    refine validHistory_bind_step hv4 ?_; rw [← hs₄_def, ← hprE₄_def]
    refine validHistory_bind_step hv5 ?_; rw [← hs₅_def]
    exact validHistory_bind_step hv6 (validHistory_pure w _ _)
  have hmc_all : memoryCost (dawgGraphStageProg (d, V)) s₀ ≤ 356 * n + 50 := by
    unfold dawgGraphStageProg
    rw [memoryCost_bind', ← hs₁_def, memoryCost_bind', ← hs₂_def, ← hE₂_def,
      memoryCost_bind', ← hs₃_def, memoryCost_bind', ← hs₄_def, ← hprE₄_def,
      memoryCost_bind', ← hs₅_def, memoryCost_bind', ← hs₆_def, memoryCost_pure]
    change memoryCost (primaryParentsProg ppD) s₀ + (memoryCost (emitEdgesProg eeD) s₁ +
      (memoryCost (sepMarkProg smD) s₂ + (memoryCost (edgeSortPruneProg epD) s₃ +
      (memoryCost (bfsReachProg bfsD) s₄ + (memoryCost (topoSortProg topoD) s₅ + 0))))) ≤
      356 * n + 50
    dsimp only [ppD, eeD, smD, epD, bfsD, topoD] at hmc1 hmc2 hmc3 hmc4 hmc5 hmc6 ⊢
    rw [← hraw_def] at hmc2
    omega
  have hs6_s4 : ∀ a, a < b + 40 * n + 2 → s₆.mem a = s₄.mem a := fun a ha =>
    (hmod6 a (by omega)).trans (hmod5 a (by omega) (by omega))
  have hs6_ah : ∀ u ≤ V, s₆.mem (b + 32 * n + u) = s₄.mem (b + 32 * n + u) := fun u hu =>
    hs6_s4 _ (by omega)
  have hs6_ac : ∀ p < E₂, s₆.mem (b + 34 * n + 2 + p) = s₄.mem (b + 34 * n + 2 + p) := fun p hp =>
    hs6_s4 _ (by omega)
  have hs6_ad : ∀ p < E₂, s₆.mem (b + 37 * n + 2 + p) = s₄.mem (b + 37 * n + 2 + p) := fun p hp =>
    hs6_s4 _ (by omega)
  have hah_ltE : ∀ u < V, s₄.mem (b + 32 * n + (u + 1)) ≤ E₂ := fun u hu => by
    have aux : ∀ j, j ≤ V → s₄.mem (b + 32 * n + j) ≤ s₄.mem (b + 32 * n + V) := by
      intro j hj
      have hsub : ∀ k, j + k ≤ V → s₄.mem (b + 32 * n + j) ≤ s₄.mem (b + 32 * n + (j + k)) := by
        intro k; induction k with
        | zero => intro _; exact le_rfl
        | succ k ih =>
          intro hle; exact le_trans (ih (by omega)) (hah_mono (j + k) (by omega))
      simpa [Nat.add_sub_of_le hj] using hsub (V - j) (by omega)
    exact le_trans (aux (u + 1) (by omega)) hah_le
  dsimp only [dawgSepFlagBase, dawgAdjHeadBase, dawgAdjCharBase, dawgAdjDstBase, dawgReachBase,
    dawgTopoBase]
  rw [← hV_def]
  refine ⟨hsf_all, hv_all, hmc_all,
    by rw [hst_all]; exact hfr6.trans (hfr5.trans (hfr4.trans (hfr3.trans (hfr2.trans hfr1)))),
    fun a ha => by
      dsimp only [dawgArenaSize] at ha
      rw [hst_all]; exact (hmod6 a (by omega)).trans (hs5_out a ha),
    by rw [hres_all], by rw [hres_all]; exact hE2, by rw [hres_all]; omega,
    by rw [hres_all, hst_all, hs6_ah V le_rfl]; exact hres4,
    by rw [hres_all, hres4]; exact hah_le,
    fun v hv => by
      rw [hst_all, hs6_s4 _ (by omega), hmod4 _ (by omega) (by omega) (by omega) (by omega)]
      exact hsep3 v hv,
    by rw [hst_all, hs6_ah 0 (Nat.zero_le _)]; exact hah0,
    fun v hv => by
      rw [hst_all, hs6_ah v (by omega), hs6_ah (v + 1) (by omega)]; exact hah_mono v hv,
    fun u hu p hp1 hp2 => by
      rw [hst_all, hs6_ah u (by omega)] at hp1
      rw [hst_all, hs6_ah (u + 1) (by omega)] at hp2
      have hpE : p < E₂ := lt_of_lt_of_le hp2 (hah_ltE u hu)
      rw [hst_all, hs6_ac p hpE, hs6_ad p hpE]; exact hadj_fwd u hu p hp1 hp2,
    fun u hu c y hcy => by
      obtain ⟨p, hp1, hp2, hpc, hpd⟩ := hadj_bwd u hu c y hcy
      have hpE : p < E₂ := lt_of_lt_of_le hp2 (hah_ltE u hu)
      refine ⟨p, ?_, ?_, ?_, ?_⟩
      · rw [hst_all, hs6_ah u (by omega)]; exact hp1
      · rw [hst_all, hs6_ah (u + 1) (by omega)]; exact hp2
      · rw [hst_all, hs6_ac p hpE]; exact hpc
      · rw [hst_all, hs6_ad p hpE]; exact hpd,
    fun u hu p₁ p₂ hp1 h12 hp2 => by
      rw [hst_all, hs6_ah u (by omega)] at hp1
      rw [hst_all, hs6_ah (u + 1) (by omega)] at hp2
      have hp2E : p₂ < E₂ := lt_of_lt_of_le hp2 (hah_ltE u hu)
      have hp1E : p₁ < E₂ := lt_trans h12 hp2E
      rw [hst_all, hs6_ac p₁ hp1E, hs6_ac p₂ hp2E]; exact hadj_sort u hu p₁ p₂ hp1 h12 hp2,
    fun v hv => by
      rw [hst_all, hmod6 _ (by omega)]; exact hreach5 v hv,
    fun p hp => by rw [hst_all]; exact htp_lt p hp,
    fun u hu => by rw [hst_all]; exact htp_surj u hu,
    fun p₁ p₂ h12 hp2 => by
      rw [hst_all]
      have h1 := htp_mono p₁ p₂ h12 hp2
      have hu1 := htp_lt p₁ (lt_trans h12 hp2)
      have hu2 := htp_lt p₂ hp2
      rwa [hs5_out _ (by omega), hd_mem _ hu1, hs5_out _ (by omega), hd_mem _ hu2] at h1⟩

public section

/-- **Complete Linear-Time Specification of `dawgCoreProg`**:
Given any nonempty string family `S : Fin d.k → List ℕ` with unique end-markers
`HasUniqueEndMarkers S seps`, concatenated string `T = concatStrings S` of length `d.n` stored at
`d.tBase` with characters `< (d.n + 1)^c`, and reversed separator positions stored at
`d.sepRevPosBase`, `dawgCoreProg d` populates the entire pruned multi-string DAWG (isomorphic to
`DAWG(𝒮)` by `spine_pruning_isomorphism`) with strictly character-sorted adjacency lists and
depth-topological vertex ordering inside `[d.arenaBase, d.arenaBase + dawgArenaSize d.n)` in at
most `(16 * d.n + 3) * c + 800 * d.n + 70` memory operations. -/
theorem dawgCoreProg_spec {w c : ℕ} (d : DAWGCoreArgs)
    {S : Fin d.k → List ℕ} {seps : Fin d.k → ℕ} [Nonempty (Fin d.k)]
    (hsep : HasUniqueEndMarkers S seps) {s₀ : Memory.State}
    (hd : DAWGCoreDisjoint d)
    (hT_len : (concatStrings S).length = d.n)
    (hT_mem : Block.HoldsList d.tBase (concatStrings S) s₀.mem)
    (hT_fit : ∀ i < d.n, Fits w (s₀.mem (d.tBase + i)))
    (hT_bound : ∀ i < d.n, s₀.mem (d.tBase + i) < (d.n + 1) ^ c)
    (hsepPos : ∀ j : Fin d.k, s₀.mem (d.sepRevPosBase + j.val) < d.n ∧
      (concatStrings S).reverse.getD (s₀.mem (d.sepRevPosBase + j.val)) 0 = seps j)
    (hfr_t : d.tBase + d.n ≤ s₀.frontier)
    (hfr_sp : d.sepRevPosBase + d.k ≤ s₀.frontier)
    (hfr_ar : d.arenaBase + dawgArenaSize d.n ≤ s₀.frontier)
    (hfit_t : Fits w (d.tBase + d.n))
    (hfit_sp : Fits w (d.sepRevPosBase + d.k))
    (hfit_ar : Fits w (d.arenaBase + dawgArenaSize d.n)) :
    let T := concatStrings S
    let sa := suffixArray T.reverse
    let t := buildLCPTree d.n sa (lcpArray T.reverse sa)
    let raw := rawDawgEdges T.reverse sa t
    let pruned := prunedDawgEdges T.reverse t seps raw
    let s' := (Memory.spec 0).clientState s₀ (dawgCoreProg d)
    let res := (Memory.spec 0).clientResult s₀ (dawgCoreProg d)
    DAWGCoreSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (dawgCoreProg d)) ∧
      memoryCost (dawgCoreProg d) s₀ ≤ (16 * d.n + 3) * c + 800 * d.n + 70 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.arenaBase ≤ a ∧ a < d.arenaBase + dawgArenaSize d.n) → s'.mem a = s₀.mem a) ∧
      res.V = t.numNodes ∧ 1 ≤ res.V ∧ res.V ≤ 2 * d.n ∧
      res.rawE = raw.length ∧ res.rawE ≤ 3 * d.n ∧
      res.prunedE = s'.mem (dawgAdjHeadBase d.arenaBase d.n + res.V) ∧ res.prunedE ≤ res.rawE ∧
      Block.HoldsList (dawgRBase d.arenaBase d.n) T.reverse s'.mem ∧
      (∀ u < t.numNodes, s'.mem (dawgDepthBase d.arenaBase d.n + u) = t.depth.getD u 0) ∧
      (∀ u < t.numNodes, s'.mem (dawgParentBase d.arenaBase d.n + u) = t.parent.getD u 0) ∧
      (∀ u < t.numNodes, s'.mem (dawgRepBase d.arenaBase d.n + u) = t.rep.getD u 0) ∧
      (∀ v < t.numNodes, s'.mem (dawgSepFlagBase d.arenaBase d.n + v) =
        if isSepNodeBool T.reverse t seps v then 1 else 0) ∧
      s'.mem (dawgAdjHeadBase d.arenaBase d.n + 0) = 0 ∧
      (∀ v < t.numNodes, s'.mem (dawgAdjHeadBase d.arenaBase d.n + v) ≤
        s'.mem (dawgAdjHeadBase d.arenaBase d.n + (v + 1))) ∧
      (∀ u < t.numNodes, ∀ p,
        s'.mem (dawgAdjHeadBase d.arenaBase d.n + u) ≤ p →
        p < s'.mem (dawgAdjHeadBase d.arenaBase d.n + (u + 1)) →
        (u, s'.mem (dawgAdjCharBase d.arenaBase d.n + p),
          s'.mem (dawgAdjDstBase d.arenaBase d.n + p)) ∈ pruned ∧
        s'.mem (dawgAdjDstBase d.arenaBase d.n + p) < t.numNodes) ∧
      (∀ u < t.numNodes, ∀ ch y, (u, ch, y) ∈ pruned →
        ∃ p, s'.mem (dawgAdjHeadBase d.arenaBase d.n + u) ≤ p ∧
          p < s'.mem (dawgAdjHeadBase d.arenaBase d.n + (u + 1)) ∧
          s'.mem (dawgAdjCharBase d.arenaBase d.n + p) = ch ∧
          s'.mem (dawgAdjDstBase d.arenaBase d.n + p) = y) ∧
      (∀ u < t.numNodes, ∀ p₁ p₂,
        s'.mem (dawgAdjHeadBase d.arenaBase d.n + u) ≤ p₁ → p₁ < p₂ →
        p₂ < s'.mem (dawgAdjHeadBase d.arenaBase d.n + (u + 1)) →
        s'.mem (dawgAdjCharBase d.arenaBase d.n + p₁) <
          s'.mem (dawgAdjCharBase d.arenaBase d.n + p₂)) ∧
      (∀ v < t.numNodes,
        (s'.mem (dawgReachBase d.arenaBase d.n + v) = 1 ↔
          dawgReachable T.reverse t seps raw v) ∧
        (s'.mem (dawgReachBase d.arenaBase d.n + v) = 0 ∨
          s'.mem (dawgReachBase d.arenaBase d.n + v) = 1)) ∧
      (∀ p < t.numNodes, s'.mem (dawgTopoBase d.arenaBase d.n + p) < t.numNodes) ∧
      (∀ u < t.numNodes, ∃ p < t.numNodes, s'.mem (dawgTopoBase d.arenaBase d.n + p) = u) ∧
      (∀ p₁ p₂, p₁ < p₂ → p₂ < t.numNodes →
        t.depth.getD (s'.mem (dawgTopoBase d.arenaBase d.n + p₁)) 0 ≤
          t.depth.getD (s'.mem (dawgTopoBase d.arenaBase d.n + p₂)) 0) := by
  have hn : 0 < d.n := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin d.k)›
    obtain ⟨body, hSi⟩ := hsep.ends_with i₀
    have h1 : 0 < (S i₀).length := by rw [hSi]; simp
    have h2 := stringOffset_add_length_le S i₀
    omega
  have hR_fit : ∀ ch ∈ (concatStrings S).reverse, Fits w ch := fun ch hch => by
    have hchT : ch ∈ concatStrings S := List.mem_reverse.mp hch
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hchT
    have h1 := hT_mem.get i hi
    rw [← h1]; exact hT_fit i (by omega)
  obtain ⟨hsfA, hvA, hmcA, hfrA, hmodA, hVA, hRA, hrRedA_rng, hrRedA_ord, hdA, hpA, hrepA,
    hleafA, hinvA⟩ :=
    dawgSuffixStageProg_spec (w := w) (c := c) d (T := concatStrings S) (s₀ := s₀)
      hd hT_len hn hT_mem hT_fit hT_bound hfr_t hfr_ar hfit_t hfit_ar
  set s₁ := (Memory.spec 0).clientState s₀ (dawgSuffixStageProg d) with hs₁_def
  set V₁ := (Memory.spec 0).clientResult s₀ (dawgSuffixStageProg d) with hV₁_def
  change s₁.frontier = s₀.frontier at hfrA
  change V₁ = _ at hVA
  obtain ⟨hsfB, hvB, hmcB, hfrB, hmodB, hVB, hEB, hEB_le, hprEB, hprEB_le, hsepB, hah0, hah_mono,
    hadj_fwd, hadj_bwd, hadj_sort, hreachB, htp_lt, htp_surj, htp_mono⟩ :=
    dawgGraphStageProg_spec (w := w) d hsep (s₀ := s₁) hd hT_len hn
      (fun j => by
        rw [hmodA _ (by have := hd.sep_arena; dsimp only [dawgArenaSize] at this ⊢; omega)]
        exact hsepPos j)
      hRA hR_fit hrRedA_rng hrRedA_ord hdA hpA hrepA hleafA hinvA
      (by rw [hfrA]; exact hfr_sp) (by rw [hfrA]; exact hfr_ar) hfit_sp hfit_ar
  set tNum := (buildLCPTree d.n (suffixArray (concatStrings S).reverse)
    (lcpArray (concatStrings S).reverse (suffixArray (concatStrings S).reverse))).numNodes
  set s₂ := (Memory.spec 0).clientState s₁ (dawgGraphStageProg (d, tNum)) with hs₂_def
  set res₂ := (Memory.spec 0).clientResult s₁ (dawgGraphStageProg (d, tNum)) with hres₂_def
  have hst_all : (Memory.spec 0).clientState s₀ (dawgCoreProg d) = s₂ := by
    unfold dawgCoreProg; rw [clientState_bind, ← hs₁_def, ← hV₁_def, hVA, ← hs₂_def]
  have hres_all : (Memory.spec 0).clientResult s₀ (dawgCoreProg d) = res₂ := by
    unfold dawgCoreProg; rw [clientResult_bind, ← hs₁_def, ← hV₁_def, hVA, ← hres₂_def]
  have hspec := buildLCPTree_spec (isSuffixArray_suffixArray (concatStrings S).reverse)
    (by rw [List.length_reverse, hT_len]; exact hn)
  dsimp only at hspec; rw [List.length_reverse, hT_len] at hspec
  have hsf_all : DAWGCoreSafe w d s₀ := by
    unfold DAWGCoreSafe; dsimp only; rw [← hs₁_def, ← hV₁_def, hVA]; exact ⟨hsfA, hsfB⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (dawgCoreProg d)) := by
    unfold dawgCoreProg
    refine validHistory_bind_step hvA ?_; rw [← hs₁_def, ← hV₁_def, hVA]; exact hvB
  have hmc_all : memoryCost (dawgCoreProg d) s₀ ≤ (16 * d.n + 3) * c + 800 * d.n + 70 := by
    unfold dawgCoreProg
    rw [memoryCost_bind', ← hs₁_def, ← hV₁_def, hVA]; omega
  refine ⟨hsf_all, hv_all, hmc_all, by rw [hst_all]; exact hfrB.trans hfrA,
    fun a ha => by
      dsimp only [dawgArenaSize] at ha
      rw [hst_all]; exact (hmodB a (by dsimp only [dawgArenaSize]; omega)).trans (hmodA a ha),
    by rw [hres_all]; exact hVB, by rw [hres_all, hVB]; exact hspec.1,
    by rw [hres_all, hVB]; exact hspec.2.1, by rw [hres_all]; exact hEB,
    by rw [hres_all]; exact hEB_le,
    by rw [hres_all, hst_all, hVB]; exact hprEB, by rw [hres_all]; exact hprEB_le,
    hRA.frame (fun a ha1 ha2 => by
      rw [List.length_reverse, hT_len] at ha2
      rw [hst_all]; exact hmodB a (by dsimp only [dawgRBase, dawgArenaSize] at ha1 ha2 ⊢; omega)),
    fun u hu => by
      rw [hst_all, hmodB _ (by dsimp only [dawgDepthBase, dawgArenaSize]; have := hspec.2.1; omega)]
      exact hdA u hu,
    fun u hu => by
      rw [hst_all, hmodB _ (by
        dsimp only [dawgParentBase, dawgArenaSize]; have := hspec.2.1; omega)]
      exact hpA u hu,
    fun u hu => by
      rw [hst_all, hmodB _ (by dsimp only [dawgRepBase, dawgArenaSize]; have := hspec.2.1; omega)]
      exact hrepA u hu,
    fun v hv => by rw [hst_all]; exact hsepB v hv,
    by rw [hst_all]; exact hah0,
    fun v hv => by rw [hst_all]; exact hah_mono v hv,
    fun u hu p hp1 hp2 => by rw [hst_all] at hp1 hp2 ⊢; exact hadj_fwd u hu p hp1 hp2,
    fun u hu ch y hcy => by
      obtain ⟨p, hp1, hp2, hpc, hpd⟩ := hadj_bwd u hu ch y hcy
      exact ⟨p, by rw [hst_all]; exact hp1, by rw [hst_all]; exact hp2,
        by rw [hst_all]; exact hpc, by rw [hst_all]; exact hpd⟩,
    fun u hu p₁ p₂ hp1 h12 hp2 => by
      rw [hst_all] at hp1 hp2 ⊢; exact hadj_sort u hu p₁ p₂ hp1 h12 hp2,
    fun v hv => by rw [hst_all]; exact hreachB v hv,
    fun p hp => by rw [hst_all]; exact htp_lt p hp,
    fun u hu => by rw [hst_all]; exact htp_surj u hu,
    fun p₁ p₂ h12 hp2 => by rw [hst_all]; exact htp_mono p₁ p₂ h12 hp2⟩

end

end Papers.arxiv_2307_01967
