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

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2307_01967.WordRAM.GeneralKMaskProg
public import Papers.arxiv_2307_01967.WordRAM.GeneralKClassifyProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Papers.arxiv_2307_01967.LCPTree
import Papers.arxiv_2307_01967.SuffixTreeDAWG

/-!
# General-`k` Word-RAM MAW Computation for Valid Theorem 3 Regimes (`B = 1^k` and `z = 1`)

Compiles a single uniform, deterministic, width-blind Word-RAM program (`generalKMawProg`) for
computing generalized minimal absent words `MAW(𝒮_B)` for `k ≥ 1` strings over a polynomial
integer alphabet `[0, σ)` (`σ ≤ (n + 1)^c`) in all bit-vector regimes where Theorem 3
(`main.tex:858-863`) holds unconditionally:
* **All-ones (`B = 1^k`)**: `theorem3_allOnes` computes `MAW(𝒮_{1^k}) = ⋂_i MAW(S_i)` in
  `O((c + 1)(n + k) + (n + k) ⌈k / log(n + k + 2)⌉ + |MAW(𝒮_B)|)` time and
  `O((n + k) (⌈k / log(n + k + 2)⌉ + 1))` words of working space.
* **Unique-zero (`z = 1`)**: `theorem3_oneZero` computes `MAW(𝒮_B)` for any bit vector `B` with a
  unique zero index `i₀` (and `k ≥ 2`) in the same time and working-space bounds.

The general bit-vector claim for `z ≥ 2` zeros is refuted unconditionally for the Section 6
algorithm (`section6_algorithm_not_linear`) and conditionally on Word-RAM OVH for any algorithm
(`theorem3_general_refutes_WordRAMOVH` in `OVBarrierProg`).

## Main definitions

* `Papers.arxiv_2307_01967.encodeGeneralKQuery`: canonical flat Word-RAM input encoding for
  arbitrary `k`-string MAW queries `(S, B, σ)`.
* `Papers.arxiv_2307_01967.GenKStage1Out`, `generalKStage1Prog`, `generalKStage2Prog`,
  `generalKDispatchProg`, `generalKMawProg`.

## Main results

* `Papers.arxiv_2307_01967.theorem3_allOnes`: Theorem 3 (`main.tex:858-863`), `B = 1^k` regime.
* `Papers.arxiv_2307_01967.theorem3_oneZero`: Theorem 3 (`main.tex:858-863`), `z = 1` regime.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: Canonical general-`k` flat input encoding -/

public section

/-- Canonical flat Word-RAM input encoding for a `k`-string generalized MAW query `(S, B, σ)`:
`[σ, k] ++ [B 0, ..., B (k-1)] ++ [|S 0|, ..., |S (k-1)|] ++ concatStrings S`. -/
@[expose] def encodeGeneralKQuery {k : ℕ} (S : Fin k → List ℕ) (B : Fin k → Bool)
    (σ : ℕ) : List ℕ :=
  [σ, k] ++ (List.finRange k).map (fun i => if B i then 1 else 0) ++
    (List.finRange k).map (fun i => (S i).length) ++ concatStrings S

/-- Length of `encodeGeneralKQuery S B σ` is `2 + 2 * k + totalLen S`. -/
theorem length_encodeGeneralKQuery {k : ℕ} (S : Fin k → List ℕ) (B : Fin k → Bool) (σ : ℕ) :
    (encodeGeneralKQuery S B σ).length = 2 + 2 * k + totalLen S := by
  simp only [encodeGeneralKQuery, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_finRange, length_concatStrings]
  omega

/-- Evaluation equation for `encodeGeneralKQuery`. -/
theorem encodeGeneralKQuery_val {k : ℕ} (S : Fin k → List ℕ) (B : Fin k → Bool) (σ : ℕ) :
    encodeGeneralKQuery S B σ =
      [σ, k] ++ (List.finRange k).map (fun i => if B i then 1 else 0) ++
        (List.finRange k).map (fun i => (S i).length) ++ concatStrings S := rfl

/-! ### Part 2: Compact stage programs (`Stage1`, `Stage2`, `Dispatch`, `generalKMawProg`) -/

/-- Compact eight-word descriptor returned by `generalKStage1Prog`. -/
structure GenKStage1Out where
  /-- Base address of the single contiguous working allocation. -/
  base : ℕ
  /-- Total separator-augmented length `n' = n + k`. -/
  n' : ℕ
  /-- Number of input strings `k`. -/
  k : ℕ
  /-- Alphabet upper bound `σ`. -/
  sigma : ℕ
  /-- Packing width `ω = Nat.log 2 (n' + 2) ≥ 1`. -/
  om : ℕ
  /-- Packed bitvector words per vertex `W = ⌈k / ω⌉`. -/
  W : ℕ
  /-- Number of DAWG vertices `V`. -/
  V : ℕ
  /-- Number of pruned DAWG edges `E`. -/
  prunedE : ℕ

/-- Faithful eight-word encoding of `GenKStage1Out`. -/
word_enc_structure encGenKStage1Out : GenKStage1Out where
  base : wordWords, n' : wordWords, k : wordWords, sigma : wordWords,
  om : wordWords, W : wordWords, V : wordWords, prunedE : wordWords

/-- Registered `WordEncoding` for `GenKStage1Out`. -/
instance : WordEncoding GenKStage1Out := ⟨8, encGenKStage1Out⟩

/-- Expand `GenKStage1Out` into `Case1EmitArgs` for the MAW emission pipelines. -/
@[expose] def GenKStage1Out.toCase1Args (p : GenKStage1Out) : Case1EmitArgs :=
  let arenaBase := p.base + 2 * p.k + 3 * p.n'
  ⟨p.V, p.n', arenaBase + 30 * p.n', arenaBase + 7 * p.n', arenaBase + 5 * p.n',
    arenaBase + 13 * p.n', p.base + p.k + p.n', arenaBase + 32 * p.n',
    arenaBase + 34 * p.n' + 2, arenaBase + 37 * p.n' + 2,
    p.base + 2 * p.k + 72 * p.n' + 10⟩

/-- Expand `GenKStage1Out` into `MawScratchArgs` for the MAW emission pipelines. -/
@[expose] def GenKStage1Out.toScratchArgs (p : GenKStage1Out) : MawScratchArgs :=
  ⟨p.prunedE, p.base + 2 * p.k + 74 * p.n' + 10⟩

/-- Expand `GenKStage1Out` into `GenKMaskArgs` for `generalKMaskProg`. -/
@[expose] def GenKStage1Out.toMaskArgs (p : GenKStage1Out) : GenKMaskArgs :=
  let arenaBase := p.base + 2 * p.k + 3 * p.n'
  ⟨arenaBase + 30 * p.n', arenaBase + 13 * p.n', p.base + 2 * p.k + 2 * p.n',
    arenaBase + 32 * p.n', arenaBase + 37 * p.n' + 2, arenaBase + 67 * p.n' + 10,
    p.base + 2 * p.k + 94 * p.n' + 14, p.V, p.W, p.om⟩

/-- Expand `(GenKStage1Out, i0)` into `ClassifyMaskArgs` for `classifyMaskProg`. -/
@[expose] def GenKStage1Out.toClassifyArgs (p : GenKStage1Out) (i0 : ℕ) : ClassifyMaskArgs :=
  let arenaBase := p.base + 2 * p.k + 3 * p.n'
  ⟨arenaBase + 40 * p.n' + 2, arenaBase + 30 * p.n', p.base + 2 * p.k + 94 * p.n' + 14,
    p.base + 2 * p.k + 72 * p.n' + 10, p.V, p.W, p.om, p.k, i0⟩

/-- Stage 1 of the general-`k` Word-RAM MAW algorithm: reads `[tot, σ, k]`, computes `ω`, allocates
one contiguous `(2k + 94n' + 14 + 2n'W)`-word buffer, runs `appendSepsProg`, and runs
`dawgCoreProg`. -/
@[expose] def generalKStage1Prog (_ : Unit) : Memory.Prog GenKStage1Out := do
  let tot ← Memory.read 0
  let sigma ← Memory.read 1
  let k ← Memory.read 2
  let n := tot - (2 + 2 * k)
  let n' := n + k
  let om ← bitWidthProg n'
  let W := (k + om - 1) / om
  let base ← Memory.allocDirty (2 * k + 94 * n' + 14 + 2 * n' * W)
  let _ ← appendSepsProg ⟨k, n, sigma, 3 + k, 3 + 2 * k, base, base + k, base + k + n',
    base + k + 2 * n', base + 2 * k + 2 * n'⟩
  let out ← dawgCoreProg ⟨base + k, base + k + 2 * n', base + 2 * k + 3 * n', n', k⟩
  pure ⟨base, n', k, sigma, om, W, out.V, out.prunedE⟩

/-- Safety precondition for `generalKStage1Prog`. -/
@[expose] def GenKStage1Safe (w : ℕ) (_ : Unit) (s₀ : Memory.State) : Prop :=
  let tot := s₀.mem 0
  let sigma := s₀.mem 1
  let k := s₀.mem 2
  let n := tot - (2 + 2 * k)
  let n' := n + k
  let om := (Memory.spec 0).clientResult s₀ (bitWidthProg n')
  let s_bw := (Memory.spec 0).clientState s₀ (bitWidthProg n')
  let W := (k + om - 1) / om
  let totalAlloc := 2 * k + 94 * n' + 14 + 2 * n' * W
  let base := s_bw.frontier
  let sA : Memory.State := ⟨s_bw.mem, base + totalAlloc⟩
  let appD : AppendSepsArgs := ⟨k, n, sigma, 3 + k, 3 + 2 * k, base, base + k, base + k + n',
    base + k + 2 * n', base + 2 * k + 2 * n'⟩
  let coreD : DAWGCoreArgs := ⟨base + k, base + k + 2 * n', base + 2 * k + 3 * n', n', k⟩
  2 + 2 * k ≤ tot ∧ 1 ≤ om ∧ Fits w 94 ∧ Fits w (3 + 2 * k) ∧ Fits w (k + om) ∧
    Fits w (base + totalAlloc) ∧ BitWidthSafe w n' s₀ ∧ AppendSepsSafe w appD sA ∧
    DAWGCoreSafe w coreD ((Memory.spec 0).clientState sA (appendSepsProg appD))

/-- `realize` certificate for `generalKStage1Prog`. -/
theorem generalKStage1Prog_realizes :
    Realizes .exact generalKStage1Prog unitWords encGenKStage1Out GenKStage1Safe
      (fun _ _ => 0) := by
  unfold generalKStage1Prog
  realize [bitWidthProg_realizes, appendSepsProg_realizes, dawgCoreProg_realizes]
  all_goals
    rcases h with ⟨h2k, hom1, h94, h32k, hkom, htot, hbw, happ, hcore⟩
    first
      | exact h2k | exact h94 | exact h32k | exact hkom
      | exact hbw | exact happ | exact hcore
      | exact h94.of_le (by omega)
      | exact h32k.of_le (by omega)
      | exact htot.of_le (by omega)
      | omega

/-- Stage 2 of the general-`k` Word-RAM MAW algorithm: scans `B[0..k)` to detect `B = 1^k` vs.
unique-zero `i₀`, propagates packed `W`-word presence masks bottom-up via `generalKMaskProg`, and
classifies every vertex into `{0, 1, 2, 3}` via `classifyMaskProg`. -/
@[expose] def generalKStage2Prog (p : GenKStage1Out) : Memory.Prog ℕ := do
  let bv ← scanBitVecProg ⟨3, p.k⟩
  let i0 := if bv.1 = 0 then 0 else bv.2
  let arenaBase := p.base + 2 * p.k + 3 * p.n'
  let _ ← generalKMaskProg ⟨arenaBase + 30 * p.n', arenaBase + 13 * p.n',
    p.base + 2 * p.k + 2 * p.n', arenaBase + 32 * p.n', arenaBase + 37 * p.n' + 2,
    arenaBase + 67 * p.n' + 10, p.base + 2 * p.k + 94 * p.n' + 14, p.V, p.W, p.om⟩
  let _ ← classifyMaskProg ⟨arenaBase + 40 * p.n' + 2, arenaBase + 30 * p.n',
    p.base + 2 * p.k + 94 * p.n' + 14, p.base + 2 * p.k + 72 * p.n' + 10,
    p.V, p.W, p.om, p.k, i0⟩
  pure bv.1

/-- Safety precondition for `generalKStage2Prog`. -/
@[expose] def GenKStage2Safe (w : ℕ) (p : GenKStage1Out) (s₀ : Memory.State) : Prop :=
  let bv := (Memory.spec 0).clientResult s₀ (scanBitVecProg ⟨3, p.k⟩)
  let s₁ := (Memory.spec 0).clientState s₀ (scanBitVecProg ⟨3, p.k⟩)
  let i0 := if bv.1 = 0 then 0 else bv.2
  let s₂ := (Memory.spec 0).clientState s₁ (generalKMaskProg p.toMaskArgs)
  Fits w 94 ∧ Fits w (p.base + 2 * p.k + 94 * p.n' + 14) ∧
    ScanBitVecSafe w ⟨3, p.k⟩ s₀ ∧
    GenKMaskSafe w p.toMaskArgs s₁ ∧
    ClassifyMaskSafe w (p.toClassifyArgs i0) s₂

/-- `realize` certificate for `generalKStage2Prog`. -/
theorem generalKStage2Prog_realizes :
    Realizes .exact generalKStage2Prog encGenKStage1Out wordWords GenKStage2Safe
      (fun _ _ => 0) := by
  unfold generalKStage2Prog
  realize [scanBitVecProg_realizes, generalKMaskProg_realizes, classifyMaskProg_realizes]
  all_goals
    rcases h with ⟨h94, hbase, hbv, hmk, hcls⟩
    first
      | exact h94 | exact hbase | exact hbv | exact hmk | exact hcls
      | exact h94.of_le (by omega)
      | exact hbase.of_le (by omega)

/-- Stage 3 of the general-`k` Word-RAM MAW algorithm: allocates the output header word and
dispatches to `runB11Pipeline` (for `B = 1^k`, `zeroCnt = 0`) or `runB10Pipeline` (for `z = 1`). -/
@[expose] def generalKDispatchProg (x : GenKStage1Out × ℕ) : Memory.Prog ℕ := do
  let p := x.1
  let zeroCnt := x.2
  let arenaBase := p.base + 2 * p.k + 3 * p.n'
  let d : Case1EmitArgs :=
    ⟨p.V, p.n', arenaBase + 30 * p.n', arenaBase + 7 * p.n', arenaBase + 5 * p.n',
      arenaBase + 13 * p.n', p.base + p.k + p.n', arenaBase + 32 * p.n',
      arenaBase + 34 * p.n' + 2, arenaBase + 37 * p.n' + 2,
      p.base + 2 * p.k + 72 * p.n' + 10⟩
  let sc : MawScratchArgs := ⟨p.prunedE, p.base + 2 * p.k + 74 * p.n' + 10⟩
  let outPtr ← Memory.allocDirty 1
  if zeroCnt = 0 then
    let cnt ← runB11Pipeline ((d, sc), p.sigma)
    Memory.write outPtr (3 * cnt)
    pure outPtr
  else
    let cnt ← runB10Pipeline (d, sc)
    Memory.write outPtr (3 * cnt)
    pure outPtr

/-- Safety precondition for `generalKDispatchProg`. -/
@[expose] def GenKDispatchSafe (w : ℕ) (x : GenKStage1Out × ℕ) (s₀ : Memory.State) : Prop :=
  let p := x.1
  let zeroCnt := x.2
  let s₁ : Memory.State := ⟨s₀.mem, s₀.frontier + 1⟩
  Fits w 74 ∧ Fits w (p.base + 2 * p.k + 74 * p.n' + 10) ∧
    Fits w (s₀.frontier + 1) ∧
    (zeroCnt = 0 →
      B11PipelineSafe w ((p.toCase1Args, p.toScratchArgs), p.sigma) s₁ ∧
      Fits w (3 * (Memory.spec 0).clientResult s₁
        (runB11Pipeline ((p.toCase1Args, p.toScratchArgs), p.sigma)))) ∧
    (zeroCnt ≠ 0 →
      B10PipelineSafe w (p.toCase1Args, p.toScratchArgs) s₁ ∧
      Fits w (3 * (Memory.spec 0).clientResult s₁
        (runB10Pipeline (p.toCase1Args, p.toScratchArgs))))

/-- `realize` certificate for `generalKDispatchProg`. -/
theorem generalKDispatchProg_realizes :
    Realizes .exact generalKDispatchProg (appendWords encGenKStage1Out wordWords) wordWords
      GenKDispatchSafe (fun _ _ => 0) := by
  unfold generalKDispatchProg
  realize [runB11Pipeline_realizes, runB10Pipeline_realizes]
  all_goals
    rcases h with ⟨h74, hbase, hfr, hb11, hb10⟩
    first
      | exact h74 | exact hbase
      | exact h74.of_le (by omega)
      | exact hbase.of_le (by omega)
      | (have h1 := hb11 (by assumption); first | exact h1.1 | exact h1.2)
      | (have h2 := hb10 (by assumption); first | exact h2.1 | exact h2.2)

/-- Uniform general-`k` Word-RAM MAW program handling both valid Theorem 3 regimes (`B = 1^k` and
`z = 1`) on `encodeGeneralKQuery S B σ`. -/
@[expose] def generalKMawProg (_ : Unit) : Memory.Prog ℕ := do
  let p ← generalKStage1Prog ()
  let zc ← generalKStage2Prog p
  generalKDispatchProg (p, zc)

/-- Safety precondition for `generalKMawProg`. -/
@[expose] def GenKMawSafe (w : ℕ) (_ : Unit) (s₀ : Memory.State) : Prop :=
  let p := (Memory.spec 0).clientResult s₀ (generalKStage1Prog ())
  let s₁ := (Memory.spec 0).clientState s₀ (generalKStage1Prog ())
  let zc := (Memory.spec 0).clientResult s₁ (generalKStage2Prog p)
  let s₂ := (Memory.spec 0).clientState s₁ (generalKStage2Prog p)
  GenKStage1Safe w () s₀ ∧ GenKStage2Safe w p s₁ ∧ GenKDispatchSafe w (p, zc) s₂

/-- `realize` certificate for `generalKMawProg`. -/
theorem generalKMawProg_realizes :
    Realizes .exact generalKMawProg unitWords wordWords GenKMawSafe (fun _ _ => 0) := by
  unfold generalKMawProg
  realize [generalKStage1Prog_realizes, generalKStage2Prog_realizes,
    generalKDispatchProg_realizes]
  all_goals
    rcases h with ⟨h1, h2, h3⟩
    first | exact h1 | exact h2 | exact h3

end

/-! ### Part 3: Stage specifications and unified Theorem 3 proof (`B = 1^k` and `z = 1`) -/

/-- Stage 1 specification: builds the pruned multi-string DAWG and `origPos`/`revPosToStr` tables
in `O((c + 1) · (n + k))` ops and `(2k + 94n' + 14 + 2n'W)` words of contiguous memory. -/
private theorem generalKStage1Prog_spec {w c k : ℕ} [Nonempty (Fin k)]
    (S : Fin k → List ℕ) (B : Fin k → Bool) (σ : ℕ)
    (hchar : ∀ i : Fin k, ∀ ch ∈ S i, ch < σ)
    (hσ_pow : σ ≤ (totalLen S + 1) ^ c)
    (hfit_ws : Fits w (150 * ((totalLen S + k) *
      (((k + Nat.log 2 (totalLen S + k + 2) - 1) / Nat.log 2 (totalLen S + k + 2)) + 1) + 1)))
    (hfit_sig : Fits w (σ + k)) :
    let words := encodeGeneralKQuery S B σ
    let s₀ := Memory.State.init words
    let n := totalLen S
    let n' := n + k
    let om := Nat.log 2 (n' + 2)
    let W := (k + om - 1) / om
    let seps : Fin k → ℕ := fun i => σ + i.val
    let S' := appendSeps S seps
    let T' := concatStrings S'
    let sa := suffixArray T'.reverse
    let tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
    let raw := rawDawgEdges T'.reverse sa tTree
    let p := (Memory.spec 0).clientResult s₀ (generalKStage1Prog ())
    let s₂ := (Memory.spec 0).clientState s₀ (generalKStage1Prog ())
    let d := p.toCase1Args
    let sc := p.toScratchArgs
    GenKStage1Safe w () s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (generalKStage1Prog ())) ∧
      memoryCost (generalKStage1Prog ()) s₀ ≤ (16 * n' + 3) * (c + 1) + 807 * n' + 74 ∧
      p.base = s₀.frontier ∧ p.n' = n' ∧ p.k = k ∧ p.sigma = σ ∧ p.om = om ∧ p.W = W ∧
      1 ≤ om ∧ 2 ^ om ≤ n' + 2 ∧ 1 ≤ W ∧ W ≤ k ∧ W * om ≤ 2 * n' + 1 ∧
      s₂.frontier = s₀.frontier + (2 * k + 94 * n' + 14 + 2 * n' * W) ∧
      (∀ i : Fin k, s₂.mem (3 + i.val) = if B i then 1 else 0) ∧
      d.Tlen = n' ∧ 1 ≤ d.V ∧ d.V ≤ 2 * n' ∧ sc.E ≤ 3 * n' ∧
      MawDawgState S seps d sc.E s₂.mem ∧
      MawScratchDisjoint d sc ∧
      (∀ p' < sc.E, s₂.mem (d.adjChar + p') < σ + k) ∧
      (∀ p' < d.Tlen, s₂.mem (d.origPos + p') ≤ n) ∧
      (∀ i : Fin k, s₂.mem (p.toMaskArgs.revPosToStrBase +
        (T'.length - 1 - (stringOffset S' i + (S i).length))) = i.val) ∧
      (∀ v < d.V, (s₂.mem ((p.toClassifyArgs 0).reachBase + v) = 1 ↔
          dawgReachable T'.reverse tTree seps raw v) ∧
        (s₂.mem ((p.toClassifyArgs 0).reachBase + v) = 0 ∨
          s₂.mem ((p.toClassifyArgs 0).reachBase + v) = 1)) ∧
      (∀ q < d.V, s₂.mem (p.toMaskArgs.topoBase + q) < d.V) ∧
      (∀ u < d.V, ∃ q < d.V, s₂.mem (p.toMaskArgs.topoBase + q) = u) ∧
      (∀ q₁ q₂, q₁ < q₂ → q₂ < d.V →
        tTree.depth.getD (s₂.mem (p.toMaskArgs.topoBase + q₁)) 0 ≤
          tTree.depth.getD (s₂.mem (p.toMaskArgs.topoBase + q₂)) 0) := by
  dsimp only
  have hk_pos : 1 ≤ k := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  set words := encodeGeneralKQuery S B σ
  set s₀ := Memory.State.init words
  set n := totalLen S
  set n' := n + k
  set om := Nat.log 2 (n' + 2)
  set W := (k + om - 1) / om
  set seps : Fin k → ℕ := fun i => σ + i.val
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set raw := rawDawgEdges T'.reverse sa tTree
  have hT_len : (concatStrings S).length = n := length_concatStrings S
  have hT'_len : T'.length = n' := length_concatStrings_appendSeps S seps
  have hsep : HasUniqueEndMarkers S' seps := hasUniqueEndMarkers_appendSeps_add hchar
  have hwords_len : words.length = 2 + 2 * k + n := length_encodeGeneralKQuery S B σ
  have hs0_fr : s₀.frontier = 3 + 2 * k + n := by change words.length + 1 = _; omega
  have hs0_0 : s₀.mem 0 = 2 + 2 * k + n := by change words.length = _; exact hwords_len
  have hs0_1 : s₀.mem 1 = σ := by
    change words.getD 0 0 = σ; simp [words, encodeGeneralKQuery]
  have hs0_2 : s₀.mem 2 = k := by
    change words.getD 1 0 = k; simp [words, encodeGeneralKQuery]
  have hs0_B : ∀ i : Fin k, s₀.mem (3 + i.val) = if B i then 1 else 0 := fun i => by
    have hidx : 3 + i.val = (2 + i.val) + 1 := by omega
    rw [hidx]; change (words[2 + i.val]?).getD 0 = _
    dsimp only [words, encodeGeneralKQuery]
    rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp)]
    simp [i.isLt]
  have hs0_lens : ∀ i : Fin k, s₀.mem (3 + k + i.val) = (S i).length := fun i => by
    have hidx : 3 + k + i.val = (2 + k + i.val) + 1 := by omega
    rw [hidx]; change (words[2 + k + i.val]?).getD 0 = _
    dsimp only [words, encodeGeneralKQuery]
    rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    have hsub : 2 + k + i.val -
        ([σ, k] ++ (List.finRange k).map (fun i => if B i then 1 else 0)).length = i.val := by
      simp; omega
    rw [hsub]; simp [i.isLt]
  have hs0_txt : ∀ p (hp : p < (concatStrings S).length),
      s₀.mem (3 + 2 * k + p) = (concatStrings S)[p] := fun p hp => by
    have hidx : 3 + 2 * k + p = (2 + 2 * k + p) + 1 := by omega
    rw [hidx]; change (words[2 + 2 * k + p]?).getD 0 = _
    dsimp only [words, encodeGeneralKQuery]
    rw [List.getElem?_append_right (by simp; omega)]
    have hsub : 2 + 2 * k + p -
        (([σ, k] ++ (List.finRange k).map (fun i => if B i then 1 else 0)) ++
          (List.finRange k).map (fun i => (S i).length)).length = p := by simp; omega
    rw [hsub, List.getElem?_eq_getElem hp]; rfl
  have hfw : ∀ m ≤ 150 * (n' * (W + 1) + 1), Fits w m := fun _ hm => hfit_ws.of_le hm
  -- Step 1: `bitWidthProg n'`
  obtain ⟨hsf_bw, hv_bw, hmc_bw, hst_bw, hres_bw, hom_pos, hpow_om, hlt_om⟩ :=
    bitWidthProg_spec (w := w) (n' := n') (by omega) (s₀ := s₀) (by omega)
      (hfw _ (by
        have h1 : n' ≤ n' * (W + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos W)
        omega))
  rw [hres_bw] at hom_pos hpow_om hlt_om
  have hW_pos : 1 ≤ W := by
    dsimp only [W]
    exact Nat.div_pos (by omega) (by omega)
  have hW_le_k : W ≤ k := by
    dsimp only [W]
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have h1 : k ≤ om * k := Nat.le_mul_of_pos_left k (by omega)
    omega
  have hom_lt : om < n' + 2 := lt_of_lt_of_le Nat.lt_two_pow_self hpow_om
  have hWom_le : W * om ≤ 2 * n' + 1 := by
    have h1 : W * om ≤ k + om - 1 := Nat.div_mul_le_self (k + om - 1) om
    omega
  -- Single contiguous allocation `totalAlloc`
  set base := s₀.frontier
  set totalAlloc := 2 * k + 94 * n' + 14 + 2 * n' * W
  let sA : Memory.State := ⟨s₀.mem, base + totalAlloc⟩
  have hsA_le : base + totalAlloc ≤ 150 * (n' * (W + 1) + 1) := by
    have h1 : 1 ≤ n' := by omega
    have h2 : n' * (W + 1) = n' * W + n' := by ring
    have h2nw : 2 * n' * W = 2 * (n' * W) := by ring
    dsimp only [totalAlloc]; rw [hs0_fr]; omega
  set outLensBase := base
  set outTextBase := base + k
  set origPosBase := base + k + n'
  set sepRevPosBase := base + k + 2 * n'
  set revPosToStrBase := base + 2 * k + 2 * n'
  set arenaBase := base + 2 * k + 3 * n'
  -- Step 2: `appendSepsProg`
  let appD : AppendSepsArgs := ⟨k, n, σ, 3 + k, 3 + 2 * k, outLensBase, outTextBase, origPosBase,
    sepRevPosBase, revPosToStrBase⟩
  have hAppDisj : AppendSepsDisjoint appD :=
    ⟨Or.inl (by dsimp only [appD, outLensBase, base]; omega),
     Or.inl (by dsimp only [appD, outTextBase, base]; omega),
     Or.inl (by dsimp only [appD, origPosBase, base]; omega),
     Or.inl (by dsimp only [appD, sepRevPosBase, base]; omega),
     Or.inl (by dsimp only [appD, revPosToStrBase, base]; omega),
     Or.inl (by dsimp only [appD, outLensBase, base]; omega),
     Or.inl (by dsimp only [appD, outTextBase, base]; omega),
     Or.inl (by dsimp only [appD, origPosBase, base]; omega),
     Or.inl (by dsimp only [appD, sepRevPosBase, base]; omega),
     Or.inl (by dsimp only [appD, revPosToStrBase, base]; omega),
     Or.inl (by dsimp only [appD, outTextBase, outLensBase]; omega),
     Or.inl (by dsimp only [appD, origPosBase, outLensBase]; omega),
     Or.inl (by dsimp only [appD, sepRevPosBase, outLensBase]; omega),
     Or.inl (by dsimp only [appD, revPosToStrBase, outLensBase]; omega),
     Or.inl (by dsimp only [appD, origPosBase, outTextBase]; omega),
     Or.inl (by dsimp only [appD, sepRevPosBase, outTextBase]; omega),
     Or.inl (by dsimp only [appD, revPosToStrBase, outTextBase]; omega),
     Or.inl (by dsimp only [appD, sepRevPosBase, origPosBase]; omega),
     Or.inl (by dsimp only [appD, revPosToStrBase, origPosBase]; omega),
     Or.inl (by dsimp only [appD, revPosToStrBase, sepRevPosBase]; omega)⟩
  obtain ⟨hsf1, hv1, hmc1, _, hfr1, hmod1, _, hoT1, hoP1, hsR1, hrS1⟩ :=
    appendSepsProg_spec (w := w) appD (S := S) (s₀ := sA) hAppDisj rfl hs0_lens hs0_txt
      (by dsimp only [appD, sA, base, totalAlloc]; omega)
      (by dsimp only [appD, sA, base, totalAlloc]; omega)
      (by dsimp only [appD, sA, outLensBase, totalAlloc]; omega)
      (by dsimp only [appD, sA, outTextBase, totalAlloc]; omega)
      (by dsimp only [appD, sA, origPosBase, totalAlloc]; omega)
      (by dsimp only [appD, sA, sepRevPosBase, totalAlloc]; omega)
      (by dsimp only [appD, sA, revPosToStrBase, totalAlloc]; omega)
      (hfw _ (by dsimp only [appD, base, totalAlloc] at hsA_le ⊢; omega))
      (hfw _ (by dsimp only [appD, base, totalAlloc] at hsA_le ⊢; omega))
      (hfw _ (by dsimp only [appD, outLensBase, base, totalAlloc] at hsA_le ⊢; omega))
      (hfw _ (by dsimp only [appD, outTextBase, base, totalAlloc] at hsA_le ⊢; omega))
      (hfw _ (by dsimp only [appD, origPosBase, base, totalAlloc] at hsA_le ⊢; omega))
      (hfw _ (by dsimp only [appD, sepRevPosBase, base, totalAlloc] at hsA_le ⊢; omega))
      (hfw _ (by dsimp only [appD, revPosToStrBase, base, totalAlloc] at hsA_le ⊢; omega))
      hfit_sig (fun i ch hch =>
        hfit_sig.of_le (le_of_lt (lt_of_lt_of_le (hchar i ch hch) (by omega))))
  obtain ⟨s₁, hs₁_def⟩ : ∃ s₁, (Memory.spec 0).clientState sA (appendSepsProg appD) = s₁ := ⟨_, rfl⟩
  rw [hs₁_def] at hfr1 hmod1 hoT1 hoP1 hsR1 hrS1
  -- Step 3: `dawgCoreProg`
  let coreD : DAWGCoreArgs := ⟨outTextBase, sepRevPosBase, arenaBase, n', k⟩
  have hCoreDisj : DAWGCoreDisjoint coreD :=
    ⟨Or.inl (by dsimp only [coreD, arenaBase, outTextBase]; omega),
     Or.inl (by dsimp only [coreD, arenaBase, sepRevPosBase]; omega)⟩
  have hS'_char_lt : ∀ q (hq : q < T'.length), T'[q] < σ + k := fun q hq => by
    obtain ⟨⟨i, r⟩, ⟨hr, hsum⟩, _⟩ := concatStrings_locate S' hq
    dsimp only at hr hsum
    have hval : T'[q]'hq = (S' i)[r]'hr := by
      convert getElem_concatStrings_at S' i hr using 2; exact hsum.symm
    rw [hval]
    have hlen_i : (S' i).length = (S i).length + 1 := by simp [S', appendSeps_apply]
    by_cases hlt : r < (S i).length
    · have h1 : (S' i)[r]'hr = (S i)[r]'hlt := by
        simp only [S', appendSeps_apply]; exact List.getElem_append_left hlt
      rw [h1]; exact lt_of_lt_of_le (hchar i _ (List.getElem_mem hlt)) (by omega)
    · have hreq : r = (S i).length := by omega
      have h1 : (S' i)[r]'hr = σ + i.val := by subst hreq; simp [S', appendSeps_apply, seps]
      rw [h1]; omega
  have hpow_lift : σ + k ≤ (n' + 1) ^ (c + 1) := sigma_add_k_le_pow hσ_pow
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, hV2, hV2_pos, hV2_le, _, hE2_le, hprE2, hprE2_le, _,
    hdep2, hpar2, hrep2, hsep2, hah0_2, hah_mono_2, hadj_fwd_2, hadj_bwd_2, hadj_sort_2,
    hreach2, htp_lt_2, htp_surj_2, htp_mono_2⟩ :=
    dawgCoreProg_spec (w := w) (c := c + 1) coreD (S := S') (seps := seps) hsep (s₀ := s₁)
      hCoreDisj hT'_len
      (fun i => by
        change s₁.mem (outTextBase + i.val) = (concatStrings S')[i.val]'i.isLt
        have hoT := hoT1 i.val i.isLt; dsimp only [appD] at hoT; exact hoT)
      (fun i hi => by
        dsimp only [coreD] at hi ⊢
        have hi' : i < T'.length := by omega
        have hoT := hoT1 i hi'; dsimp only [appD] at hoT; rw [hoT]
        exact hfit_sig.of_le (le_of_lt (hS'_char_lt i hi')))
      (fun i hi => by
        dsimp only [coreD] at hi ⊢
        have hi' : i < T'.length := by omega
        have hoT := hoT1 i hi'; dsimp only [appD] at hoT; rw [hoT]
        exact lt_of_lt_of_le (hS'_char_lt i hi') hpow_lift)
      (fun j => by
        dsimp only [coreD]
        have hsj : s₁.mem (sepRevPosBase + j.val) =
            T'.length - 1 - (stringOffset S' j + (S j).length) := hsR1 j
        have hlenj : (S' j).length = (S j).length + 1 := by simp [S', appendSeps_apply]
        have hoff_lt : stringOffset S' j + (S j).length < T'.length := by
          have := stringOffset_add_length_le S' j
          change stringOffset S' j + (S' j).length ≤ T'.length at this; omega
        refine ⟨by rw [hsj]; omega, ?_⟩
        rw [hsj, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_reverse]; change _ < T'.length; omega),
          Option.getD_some, List.getElem_reverse]
        have hget := getElem_concatStrings_at S' j (p := (S j).length) (by omega)
        have h1 : T'[T'.length - 1 - (T'.length - 1 - (stringOffset S' j + (S j).length))]'
            (by omega) = (S' j)[(S j).length]'(by omega) := by convert hget using 2; omega
        rw [h1]; simp [S', appendSeps_apply, seps])
      (by rw [hfr1]; dsimp only [coreD, sA, outTextBase, totalAlloc]; omega)
      (by rw [hfr1]; dsimp only [coreD, sA, sepRevPosBase, totalAlloc]; omega)
      (by rw [hfr1]; simp only [coreD, sA, arenaBase, totalAlloc, dawgArenaSize_val]; omega)
      (hfw _ (by dsimp only [coreD, outTextBase, base, totalAlloc] at hsA_le ⊢; omega))
      (hfw _ (by dsimp only [coreD, sepRevPosBase, base, totalAlloc] at hsA_le ⊢; omega))
      (hfw _ (by
        simp only [coreD, arenaBase, base, totalAlloc, dawgArenaSize_val] at hsA_le ⊢; omega))
  obtain ⟨s₂, hs₂_def⟩ : ∃ s₂, (Memory.spec 0).clientState s₁ (dawgCoreProg coreD) = s₂ := ⟨_, rfl⟩
  obtain ⟨out, hout_def⟩ : ∃ out, (Memory.spec 0).clientResult s₁ (dawgCoreProg coreD) = out :=
    ⟨_, rfl⟩
  simp only [coreD, dawgDepthBase_val, dawgParentBase_val, dawgRepBase_val, dawgSepFlagBase_val]
    at hV2 hV2_le hE2_le hprE2 hdep2 hpar2 hrep2 hsep2
  simp only [coreD, dawgAdjHeadBase_val, dawgAdjCharBase_val, dawgAdjDstBase_val,
    dawgReachBase_val, dawgTopoBase_val]
    at hah0_2 hah_mono_2 hadj_fwd_2 hadj_bwd_2 hadj_sort_2 hreach2 htp_lt_2 htp_surj_2 htp_mono_2
  rw [hs₂_def] at hfr2 hmod2 hprE2 hdep2 hpar2 hrep2 hsep2 hah0_2 hah_mono_2
  rw [hs₂_def] at hadj_fwd_2 hadj_bwd_2 hadj_sort_2 hreach2 htp_lt_2 htp_surj_2 htp_mono_2
  rw [hout_def] at hV2 hV2_pos hV2_le hE2_le hprE2 hprE2_le
  have hprE_le_3n' : out.prunedE ≤ 3 * n' := le_trans hprE2_le hE2_le
  have hsub_n : 2 + 2 * k + n - (2 + 2 * k) = n := by omega
  have hst_all : (Memory.spec 0).clientState s₀ (generalKStage1Prog ()) = s₂ := by
    unfold generalKStage1Prog
    rw [clientState_bind_read, hs0_0, clientState_bind_read, hs0_1, clientState_bind_read, hs0_2,
      hsub_n, clientState_bind, hst_bw, hres_bw, clientState_bind, clientState_allocDirty,
      clientResult_allocDirty]
    change (Memory.spec 0).clientState sA _ = s₂
    rw [clientState_bind, hs₁_def, clientState_bind, hs₂_def, hout_def, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (generalKStage1Prog ()) =
      ⟨base, n', k, σ, om, W, out.V, out.prunedE⟩ := by
    unfold generalKStage1Prog
    rw [clientResult_bind_read, hs0_0, clientResult_bind_read, hs0_1, clientResult_bind_read, hs0_2,
      hsub_n, clientResult_bind, hst_bw, hres_bw, clientResult_bind, clientState_allocDirty,
      clientResult_allocDirty]
    change (Memory.spec 0).clientResult sA _ = _
    rw [clientResult_bind, hs₁_def, clientResult_bind, hs₂_def, hout_def, clientResult_pure]
  have hsf_all : GenKStage1Safe w () s₀ := by
    unfold GenKStage1Safe; dsimp only
    rw [hs0_0, hs0_1, hs0_2, hsub_n, hres_bw, hst_bw]
    change 2 + 2 * k ≤ 2 + 2 * k + n ∧ 1 ≤ om ∧ Fits w 94 ∧ Fits w (3 + 2 * k) ∧ Fits w (k + om) ∧
      Fits w (base + totalAlloc) ∧ BitWidthSafe w n' s₀ ∧ AppendSepsSafe w appD sA ∧
      DAWGCoreSafe w coreD ((Memory.spec 0).clientState sA (appendSepsProg appD))
    rw [hs₁_def]
    exact ⟨by omega, hom_pos, hfw 94 (by
        have h1 : 1 ≤ n' := by omega
        have h2 : n' * (W + 1) ≥ 2 := by
          calc n' * (W + 1) ≥ 1 * 2 := Nat.mul_le_mul h1 (by omega)
            _ = 2 := by norm_num
        omega),
      hfw _ (by dsimp only [base, totalAlloc] at hsA_le ⊢; omega),
      hfw _ (by
        have : n' ≤ n' * (W + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos W)
        omega),
      hfw _ hsA_le, hsf_bw, hsf1, hsf2⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (generalKStage1Prog ())) := by
    unfold generalKStage1Prog
    refine validHistory_read_bind (by omega) ?_; rw [hs0_0]
    refine validHistory_read_bind (by omega) ?_; rw [hs0_1]
    refine validHistory_read_bind (by omega) ?_; rw [hs0_2, hsub_n]
    refine validHistory_bind_step hv_bw ?_; rw [hst_bw, hres_bw]
    refine validHistory_allocDirty_bind (hfw _ hsA_le) ?_
    change (Memory.spec w).ValidHistory sA ((Memory.spec w).clientHistory sA _)
    refine validHistory_bind_step hv1 ?_; rw [hs₁_def]
    exact validHistory_bind_step hv2 (validHistory_pure w _ _)
  have hmc_all :
      memoryCost (generalKStage1Prog ()) s₀ ≤ (16 * n' + 3) * (c + 1) + 807 * n' + 74 := by
    unfold generalKStage1Prog
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_0,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_1,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_2, hsub_n,
      memoryCost_bind', hst_bw, hres_bw,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
    change 1 + (1 + (1 + (memoryCost (bitWidthProg n') s₀ + (1 + memoryCost _ sA)))) ≤ _
    rw [memoryCost_bind', hs₁_def, memoryCost_bind', hs₂_def, hout_def, memoryCost_pure]
    change 1 + (1 + (1 + (memoryCost (bitWidthProg n') s₀ +
      (1 + (memoryCost (appendSepsProg appD) sA +
        (memoryCost (dawgCoreProg coreD) s₁ + 0)))))) ≤ _
    have h1 : memoryCost (bitWidthProg n') s₀ ≤ n' := hmc_bw
    have h2 : memoryCost (appendSepsProg appD) sA ≤ 6 * k + 3 * n := hmc1
    have h3 : memoryCost (dawgCoreProg coreD) s₁ ≤ (16 * n' + 3) * (c + 1) + 800 * n' + 70 := hmc2
    omega
  -- Verify `MawDawgState` and side invariants at `s₂`
  have ht_eq : buildLCPTree n' (suffixArray (concatStrings S').reverse)
      (lcpArray (concatStrings S').reverse (suffixArray (concatStrings S').reverse)) = tTree := by
    rw [ht_def, hT'_len]
  let pOut : GenKStage1Out := ⟨base, n', k, σ, om, W, out.V, out.prunedE⟩
  let d := pOut.toCase1Args
  let sc := pOut.toScratchArgs
  have hD : MawDawgState S seps d sc.E s₂.mem := {
    hTlen := hT'_len.symm
    hV := by dsimp only [d, GenKStage1Out.toCase1Args, pOut]; rw [hV2, ht_eq]
    hsep := fun v hv => by
      dsimp only [d, GenKStage1Out.toCase1Args, pOut] at hv ⊢
      have h := hsep2 v (by rw [← hV2]; exact hv); rw [ht_eq] at h; exact h
    hpar := fun v hv => by
      dsimp only [d, GenKStage1Out.toCase1Args, pOut] at hv ⊢
      have h := hpar2 v (by rw [← hV2]; exact hv); rw [ht_eq] at h; exact h
    hdep := fun v hv => by
      dsimp only [d, GenKStage1Out.toCase1Args, pOut] at hv ⊢
      have h := hdep2 v (by rw [← hV2]; exact hv); rw [ht_eq] at h; exact h
    hrep := fun v hv => by
      dsimp only [d, GenKStage1Out.toCase1Args, pOut] at hv ⊢
      have h := hrep2 v (by rw [← hV2]; exact hv); rw [ht_eq] at h; exact h
    horig := fun i r hr => by
      dsimp only [d, GenKStage1Out.toCase1Args, pOut]
      have hlt : stringOffset S' i + r < n' := by
        have := stringOffset_add_length_le S' i
        have hlenj : (S' i).length = (S i).length + 1 := by simp [S', appendSeps_apply]
        change stringOffset S' i + (S' i).length ≤ T'.length at this; omega
      have hne2 : ¬(coreD.arenaBase ≤ origPosBase + (stringOffset S' i + r) ∧
          origPosBase + (stringOffset S' i + r) < coreD.arenaBase + dawgArenaSize coreD.n) := by
        simp only [coreD, arenaBase, origPosBase, dawgArenaSize_val]; omega
      change s₂.mem (origPosBase + (stringOffset S' i + r)) = _
      rw [hmod2 _ hne2]; exact hoP1 i r (le_of_lt hr)
    hah0 := hah0_2
    hah_mono := fun v hv => hah_mono_2 v (by rw [← hV2]; exact hv)
    hah_end := hprE2.symm
    hadj_fwd := fun u hu q hq1 hq2 => by
      dsimp only [d, GenKStage1Out.toCase1Args, pOut] at hu hq1 hq2 ⊢
      obtain ⟨hpr, hz⟩ := hadj_fwd_2 u (by rw [← hV2]; exact hu) q hq1 hq2
      rw [← hV2] at hz
      have hpr' : (u, s₂.mem (arenaBase + 34 * n' + 2 + q),
          s₂.mem (arenaBase + 37 * n' + 2 + q)) ∈ prunedDawgEdges T'.reverse tTree seps raw := by
        rw [ht_eq] at hpr; exact hpr
      exact ⟨hpr', hz⟩
    hadj_bwd := fun u hu ch y hcy => by
      dsimp only [d, GenKStage1Out.toCase1Args, pOut] at hu ⊢
      have hcy' : (u, ch, y) ∈ prunedDawgEdges T'.reverse tTree seps raw := hcy
      dsimp only [T', raw] at hcy'; rw [← ht_eq] at hcy'
      exact hadj_bwd_2 u (by rw [← hV2]; exact hu) ch y hcy'
    hadj_sort := fun u hu q₁ q₂ hq1 h12 hq2 =>
      hadj_sort_2 u (by rw [← hV2]; exact hu) q₁ q₂ hq1 h12 hq2 }
  have hdisj : MawScratchDisjoint d sc := by
    refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_,
      Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;>
    · dsimp only [d, sc, GenKStage1Out.toCase1Args, GenKStage1Out.toScratchArgs, pOut]; omega
  have hadjC_lt : ∀ q < sc.E, s₂.mem (d.adjChar + q) < σ + k := fun q hq => by
    obtain ⟨u, hu, hq1, hq2⟩ :=
      csr_locate (head := fun i => s₂.mem (d.adjHead + i)) hD.hah0 hD.hah_end hq
    obtain ⟨hpr, _⟩ := hD.hadj_fwd u hu q hq1 hq2
    have hraw := List.mem_of_mem_filter hpr
    have hm := (mem_rawDawgEdges_iff (isSuffixArray_suffixArray T'.reverse) (by omega)).mp hraw
    obtain ⟨w', b, _, hw_sub, heq⟩ := mem_dawgEdges_iff.mp hm.2.2
    simp only [Prod.mk.injEq] at heq
    rw [heq.2.1]
    obtain ⟨i, hi⟩ := mem_substrSetFamily_iff_exists.mp hw_sub
    have hi0 : i = 0 := Fin.eq_zero i; subst hi0
    dsimp only [Matrix.cons_val_zero] at hi
    have hb_in : b ∈ T' := by obtain ⟨pre, suf, hps⟩ := hi; rw [← hps]; simp
    obtain ⟨pos, hpos, hpb⟩ := List.getElem_of_mem hb_in
    rw [← hpb]; exact hS'_char_lt pos hpos
  have horig_le : ∀ q < d.Tlen, s₂.mem (d.origPos + q) ≤ n := fun q hq => by
    have hq' : q < T'.length := by dsimp only [d, GenKStage1Out.toCase1Args, pOut] at hq; omega
    obtain ⟨⟨i, r⟩, ⟨hr, hsum⟩, _⟩ := concatStrings_locate S' hq'
    dsimp only at hr hsum
    have hlenj : (S' i).length = (S i).length + 1 := by simp [S', appendSeps_apply]
    dsimp only [d, GenKStage1Out.toCase1Args, pOut]
    change s₂.mem (origPosBase + q) ≤ n
    rw [hmod2 _ (by simp only [coreD, arenaBase, origPosBase, dawgArenaSize_val]; omega), ← hsum,
      hoP1 i r (by omega)]
    have := stringOffset_add_length_le S i
    rw [length_concatStrings] at this; omega
  have hB_s2 : ∀ i : Fin k, s₂.mem (3 + i.val) = if B i then 1 else 0 := fun i => by
    rw [hmod2 _ (by simp only [coreD, arenaBase, base, dawgArenaSize_val]; omega),
      hmod1 _ (by dsimp only [appD, outLensBase, base]; omega)
        (by dsimp only [appD, outTextBase, base]; omega)
        (by dsimp only [appD, origPosBase, base]; omega)
        (by dsimp only [appD, sepRevPosBase, base]; omega)
        (by dsimp only [appD, revPosToStrBase, base]; omega)]
    exact hs0_B i
  have hrps_s2 : ∀ i : Fin k, s₂.mem (pOut.toMaskArgs.revPosToStrBase +
      (T'.length - 1 - (stringOffset S' i + (S i).length))) = i.val := fun i => by
    dsimp only [GenKStage1Out.toMaskArgs, pOut]
    change s₂.mem (revPosToStrBase + _) = i.val
    rw [hmod2 _ (by simp only [coreD, arenaBase, revPosToStrBase, dawgArenaSize_val]; omega)]
    exact hrS1 i
  rw [hst_all, hres_all]
  refine ⟨hsf_all, hv_all, hmc_all, rfl, rfl, rfl, rfl, rfl, rfl,
    hom_pos, hpow_om, hW_pos, hW_le_k, hWom_le, by rw [hfr2, hfr1],
    hB_s2, rfl, hV2_pos, hV2_le, hprE_le_3n', hD, hdisj, hadjC_lt, horig_le, hrps_s2,
    fun v hv => by
      dsimp only [GenKStage1Out.toClassifyArgs]
      have hr := hreach2 v (by rw [← hV2]; exact hv); rw [ht_eq] at hr; exact hr,
    fun q hq => by rw [hV2]; exact htp_lt_2 q (by rw [← hV2]; exact hq),
    fun u hu => by
      obtain ⟨q, hq, hqu⟩ := htp_surj_2 u (by rw [← hV2]; exact hu)
      exact ⟨q, by rw [hV2]; exact hq, hqu⟩,
    fun q₁ q₂ h12 hq2 => by
      dsimp only [GenKStage1Out.toMaskArgs]
      have hm := htp_mono_2 q₁ q₂ h12 (by rw [← hV2]; exact hq2); rw [ht_eq] at hm; exact hm⟩

/-- Stage 3 dispatch specification: handles both `zeroCnt = 0` (`B = 1^k`, `runB11Pipeline`) and
`zeroCnt ≠ 0` (`z = 1`, `k ≥ 2`, `runB10Pipeline`) with a single `allocDirty 1` length header. -/
private theorem generalKDispatchProg_spec {w k : ℕ} [Nonempty (Fin k)]
    (S : Fin k → List ℕ) (B : Fin k → Bool) (σ : ℕ) (seps : Fin k → ℕ)
    (hseps : ∀ i : Fin k, seps i = σ + i.val) (p : GenKStage1Out)
    (zc i0_nat : ℕ) (hi0_lt : i0_nat < k) (s₃ : Memory.State)
    (hchar : ∀ i : Fin k, ∀ ch ∈ S i, ch < σ)
    (hregime : (∀ i : Fin k, B i = true) ∨
      (∃ i₀ : Fin k, (∀ i : Fin k, B i = false ↔ i = i₀) ∧ ∃ j : Fin k, j ≠ i₀))
    (hzc_all : (∀ i : Fin k, B i = true) → zc = 0)
    (hzc_one : ∀ i₀ : Fin k, (∀ i : Fin k, B i = false ↔ i = i₀) → zc ≠ 0 ∧ i0_nat = i₀.val)
    (hp_sig : p.sigma = σ) (hTlen : p.toCase1Args.Tlen = totalLen S + k)
    (hE1_le : p.prunedE ≤ 3 * (totalLen S + k))
    (hfr3_le : s₃.frontier ≤
      120 * ((totalLen S + k) *
        (((k + Nat.log 2 (totalLen S + k + 2) - 1) / Nat.log 2 (totalLen S + k + 2)) + 1) + 1))
    (hfit_base : Fits w (p.base + 2 * p.k + 74 * p.n' + 10))
    (hD3 : MawDawgState S seps p.toCase1Args p.toScratchArgs.E s₃.mem)
    (hdisj : MawScratchDisjoint p.toCase1Args p.toScratchArgs)
    (hadjC3 : ∀ q < p.toScratchArgs.E, s₃.mem (p.toCase1Args.adjChar + q) < σ + k)
    (horig3 : ∀ q < p.toCase1Args.Tlen, s₃.mem (p.toCase1Args.origPos + q) ≤ totalLen S)
    (hunr_cls : let T' := concatStrings (appendSeps S seps)
      let tTree := buildLCPTree T'.length (suffixArray T'.reverse)
        (lcpArray T'.reverse (suffixArray T'.reverse))
      ∀ v < p.V, ¬ dawgReachable T'.reverse tTree seps (rawDawgEdges T'.reverse
        (suffixArray T'.reverse) tTree) v → s₃.mem (p.toCase1Args.cls + v) = 0)
    (h3_cls : let T' := concatStrings (appendSeps S seps)
      let tTree := buildLCPTree T'.length (suffixArray T'.reverse)
        (lcpArray T'.reverse (suffixArray T'.reverse))
      ∀ v < p.V, s₃.mem (p.toCase1Args.cls + v) = 3 ↔
        dawgReachable T'.reverse tTree seps (rawDawgEdges T'.reverse
          (suffixArray T'.reverse) tTree) v ∧
        ∀ i : Fin k, shortestNodeStr T'.reverse tTree v <:+: S i)
    (hoz_cls : let T' := concatStrings (appendSeps S seps)
      let tTree := buildLCPTree T'.length (suffixArray T'.reverse)
        (lcpArray T'.reverse (suffixArray T'.reverse))
      (∃ j : Fin k, j ≠ ⟨i0_nat, hi0_lt⟩) → ∀ v < p.V,
        dawgReachable T'.reverse tTree seps (rawDawgEdges T'.reverse
          (suffixArray T'.reverse) tTree) v →
        s₃.mem (p.toCase1Args.cls + v) =
          oneZeroNodeClass S ⟨i0_nat, hi0_lt⟩ (shortestNodeStr T'.reverse tTree v))
    (hfr_sf : p.toCase1Args.sepFlag + p.V ≤ s₃.frontier + 1)
    (hfr_par : p.toCase1Args.parent + p.V ≤ s₃.frontier + 1)
    (hfr_dep : p.toCase1Args.depth + p.V ≤ s₃.frontier + 1)
    (hfr_rep : p.toCase1Args.rep + p.V ≤ s₃.frontier + 1)
    (hfr_op : p.toCase1Args.origPos + p.toCase1Args.Tlen ≤ s₃.frontier + 1)
    (hfr_ah : p.toCase1Args.adjHead + (p.V + 1) ≤ s₃.frontier + 1)
    (hfr_ac : p.toCase1Args.adjChar + p.prunedE ≤ s₃.frontier + 1)
    (hfr_ad : p.toCase1Args.adjDst + p.prunedE ≤ s₃.frontier + 1)
    (hfr_cls_b : p.toCase1Args.cls + p.V ≤ s₃.frontier + 1)
    (hsc_le : p.toScratchArgs.scBase + mawScratchSize p.V p.prunedE ≤ s₃.frontier + 1)
    (hfitW : Fits w (150 * ((totalLen S + k) *
      (((k + Nat.log 2 (totalLen S + k + 2) - 1) / Nat.log 2 (totalLen S + k + 2)) + 1) + 1) +
      3 * { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ }.ncard))
    (hfit_sig : Fits w (σ + k)) :
    let d := p.toCase1Args
    let sc := p.toScratchArgs
    let outPtr := (Memory.spec 0).clientResult s₃ (generalKDispatchProg (p, zc))
    let s_fin := (Memory.spec 0).clientState s₃ (generalKDispatchProg (p, zc))
    let outList := outputList s_fin.mem outPtr
    let out := decodeMawTriples (concatStrings S) outList
    GenKDispatchSafe w (p, zc) s₃ ∧
      (Memory.spec w).ValidHistory s₃
        ((Memory.spec w).clientHistory s₃ (generalKDispatchProg (p, zc))) ∧
      memoryCost (generalKDispatchProg (p, zc)) s₃ ≤
        41 * d.V + 55 * sc.E + 7 + 6 * out.length ∧
      s_fin.frontier = s₃.frontier + 1 + outList.length ∧
      outList.length = 3 * out.length ∧
      Fits w (outPtr + outList.length) ∧
      out.Nodup ∧
      (∀ x, x ∈ out ↔ x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ) := by
  dsimp only
  set n := totalLen S
  set n' := n + k
  set W := (k + Nat.log 2 (n' + 2) - 1) / Nat.log 2 (n' + 2)
  set d := p.toCase1Args
  set sc := p.toScratchArgs
  let s3A : Memory.State := ⟨s₃.mem, s₃.frontier + 1⟩
  have hk_pos : 1 ≤ k := by
    obtain ⟨i⟩ := ‹Nonempty (Fin k)›; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hsep_ge : ∀ i : Fin k, σ ≤ seps i := fun i => by rw [hseps i]; omega
  have hseps_eq : seps = fun i : Fin k => σ + i.val := funext hseps
  have hsep : HasUniqueEndMarkers (appendSeps S seps) seps := by
    rw [hseps_eq]; exact hasUniqueEndMarkers_appendSeps_add hchar
  have hfw : ∀ m ≤ 150 * (n' * (W + 1) + 1), Fits w m := fun _ hm =>
    hfitW.of_le (le_trans hm (Nat.le_add_right _ _))
  have hfits_big : ∀ W0, ∀ x ≤ W0, Fits W0 x := fun W0 x hx => lt_of_le_of_lt hx Nat.lt_two_pow_self
  have hfr_pos : 1 ≤ s3A.frontier := by dsimp only [s3A]; omega
  have hnw_ge : n' ≤ n' * (W + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos W)
  have h74_le : 74 ≤ 150 * (n' * (W + 1) + 1) := by omega
  rcases hregime with hall | ⟨i₀, hi₀, hne_i₀⟩
  · -- Regime 1: `B = 1^k`, so `zc = 0`, dispatch takes `runB11Pipeline`
    have hzc0 : zc = 0 := hzc_all hall
    have hB_eq : B = fun _ => true := funext hall
    set cnt := (Memory.spec 0).clientResult s3A (runB11Pipeline ((d, sc), σ))
    set s_next := (Memory.spec 0).clientState s3A (runB11Pipeline ((d, sc), σ))
    set wBig := s3A.frontier + 3 * cnt + 3 * sc.E + 3 + d.Tlen + σ + k + 10
    obtain ⟨_, _, hmcP, hfrP, _, hndP, hmemP⟩ :=
      runB11Pipeline_spec (w := wBig) (S := S) (seps := seps) (σ := σ) d sc (s₀ := s3A)
        hchar hsep_ge hsep hD3 hdisj h3_cls hfr_pos
        hfr_sf hfr_par hfr_dep hfr_rep hfr_op hfr_ah hfr_ac hfr_ad hfr_cls_b hsc_le
        (fun q hq => hfits_big wBig _ (le_trans (le_of_lt (hadjC3 q hq)) (by omega)))
        (fun q hq => hfits_big wBig _ (le_trans (horig3 q hq) (by omega)))
        (hfits_big wBig _ (by omega)) (hfits_big wBig _ (by omega)) (hfits_big wBig 5 (by omega))
    have hcnt_eq : cnt = { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ }.ncard := by
      rw [hB_eq, ncard_eq_length_of_nodup hndP hmemP, length_decodeMawTriples_slice]
    have hfit_c : Fits w (s3A.frontier + 3 * cnt + 3 * sc.E + 3) := by
      have h1 : s3A.frontier + 3 * cnt + 3 * sc.E + 3 ≤
          150 * (n' * (W + 1) + 1) +
          3 * { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ }.ncard := by
        dsimp only [s3A, sc, GenKStage1Out.toScratchArgs]; rw [hcnt_eq]; omega
      exact hfitW.of_le h1
    obtain ⟨hsfP, hvP, _⟩ :=
      runB11Pipeline_spec (w := w) (S := S) (seps := seps) (σ := σ) d sc (s₀ := s3A)
        hchar hsep_ge hsep hD3 hdisj h3_cls hfr_pos
        hfr_sf hfr_par hfr_dep hfr_rep hfr_op hfr_ah hfr_ac hfr_ad hfr_cls_b hsc_le
        (fun q hq => hfit_sig.of_le (le_of_lt (hadjC3 q hq)))
        (fun q hq => hfw _ (le_trans (horig3 q hq) (by omega)))
        (hfw _ (by omega)) hfit_c (hfw 5 (by omega))
    have hstD : (Memory.spec 0).clientState s₃ (generalKDispatchProg (p, zc)) =
        ⟨Function.update s_next.mem s₃.frontier (3 * cnt), s_next.frontier⟩ := by
      unfold generalKDispatchProg
      rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty,
        ite_eq_left hzc0, hp_sig]
      change (Memory.spec 0).clientState s3A (do
        let cnt ← runB11Pipeline ((d, sc), σ)
        Memory.write s₃.frontier (3 * cnt)
        pure s₃.frontier) = _
      rw [clientState_bind, clientState_bind_write, clientState_pure]
    have hresD : (Memory.spec 0).clientResult s₃ (generalKDispatchProg (p, zc)) = s₃.frontier := by
      unfold generalKDispatchProg
      rw [clientResult_bind, clientState_allocDirty, clientResult_allocDirty,
        ite_eq_left hzc0, hp_sig]
      change (Memory.spec 0).clientResult s3A (do
        let cnt ← runB11Pipeline ((d, sc), σ)
        Memory.write s₃.frontier (3 * cnt)
        pure s₃.frontier) = _
      rw [clientResult_bind, clientResult_bind_write, clientResult_pure]
    have houtL : outputList (Function.update s_next.mem s₃.frontier (3 * cnt)) s₃.frontier =
        readMemSlice s_next.mem s3A.frontier (3 * cnt) := by
      rw [outputList_eq_readMemSlice (len := 3 * cnt) (by simp)]
      apply List.ext_getElem (by simp [readMemSlice_val])
      intro idx hi1 hi2
      simp only [readMemSlice_val, List.getElem_map, List.getElem_range, s3A]
      rw [Function.update_of_ne (by omega)]
    have hlen_out : (decodeMawTriples (concatStrings S)
        (readMemSlice s_next.mem s3A.frontier (3 * cnt))).length = cnt :=
      length_decodeMawTriples_slice ..
    refine ⟨⟨hfw 74 h74_le, hfit_base, hfw _ (by omega),
        fun _ => by
          change B11PipelineSafe w ((d, sc), p.sigma) s3A ∧
            Fits w (3 * (Memory.spec 0).clientResult s3A (runB11Pipeline ((d, sc), p.sigma)))
          rw [hp_sig]; exact ⟨hsfP, hfit_c.of_le (by omega)⟩,
        fun hne => absurd hzc0 hne⟩,
      by unfold generalKDispatchProg
         refine validHistory_allocDirty_bind (hfw _ (by omega)) ?_
         rw [ite_eq_left hzc0, hp_sig]
         change (Memory.spec w).ValidHistory s3A ((Memory.spec w).clientHistory s3A (do
           let cnt ← runB11Pipeline ((d, sc), σ)
           Memory.write s₃.frontier (3 * cnt)
           pure s₃.frontier))
         refine validHistory_bind_step hvP ?_
         exact validHistory_write_bind (by rw [hfrP]; dsimp only [s3A]; omega)
           (show Fits w (3 * cnt) from hfit_c.of_le (by omega)) (validHistory_pure w _ _),
      by rw [hstD, hresD, houtL, hlen_out]
         conv_lhs => unfold generalKDispatchProg
         rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
           clientState_allocDirty, ite_eq_left hzc0, hp_sig]
         change 1 + memoryCost (do
           let cnt ← runB11Pipeline ((d, sc), σ)
           Memory.write s₃.frontier (3 * cnt)
           pure s₃.frontier) s3A ≤ _
         rw [memoryCost_bind', memoryCost_bind', memoryCost_write, memoryCost_pure]
         omega,
      by rw [hstD, hresD, houtL]; simp only [readMemSlice_val, List.length_map, List.length_range]
         exact hfrP,
      by rw [hstD, hresD, houtL, hlen_out]; simp [readMemSlice_val],
      by rw [hstD, hresD, houtL]; simp only [readMemSlice_val, List.length_map, List.length_range]
         exact hfit_c.of_le (by dsimp only [s3A]; omega),
      by rw [hstD, hresD, houtL]; exact hndP,
      fun x => by rw [hstD, hresD, houtL, hmemP, hB_eq]⟩
  · -- Regime 2: unique zero `i₀`, `k ≥ 2`, so `zc ≠ 0`, dispatch takes `runB10Pipeline`
    obtain ⟨hzc_ne, hi0_val⟩ := hzc_one i₀ hi₀
    have hi0_eq : (⟨i0_nat, hi0_lt⟩ : Fin k) = i₀ := Fin.ext hi0_val
    have hcls_r : let T' := concatStrings (appendSeps S seps)
        let tTree := buildLCPTree T'.length (suffixArray T'.reverse)
          (lcpArray T'.reverse (suffixArray T'.reverse))
        ∀ v < d.V, dawgReachable T'.reverse tTree seps
          (rawDawgEdges T'.reverse (suffixArray T'.reverse) tTree) v →
        s3A.mem (d.cls + v) = oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) := by
      dsimp only; intro v hv hrv
      have h := hoz_cls (hi0_eq.symm ▸ hne_i₀) v hv hrv
      rw [hi0_eq] at h; exact h
    set cnt := (Memory.spec 0).clientResult s3A (runB10Pipeline (d, sc))
    set s_next := (Memory.spec 0).clientState s3A (runB10Pipeline (d, sc))
    set wBig := s3A.frontier + 3 * cnt + 3 * sc.E + 3 + d.Tlen + σ + k + 10
    obtain ⟨_, _, hmcP, hfrP, _, hndP, hmemP⟩ :=
      runB10Pipeline_spec (w := wBig) (S := S) (seps := seps) (B := B) (i₀ := i₀) d sc (s₀ := s3A)
        hi₀ hne_i₀ hchar hsep_ge hsep hD3 hdisj hcls_r hunr_cls hfr_pos
        hfr_sf hfr_par hfr_dep hfr_rep hfr_op hfr_ah hfr_ac hfr_ad hfr_cls_b hsc_le
        (fun q hq => hfits_big wBig _ (le_trans (le_of_lt (hadjC3 q hq)) (by omega)))
        (fun q hq => hfits_big wBig _ (le_trans (horig3 q hq) (by omega)))
        (hfits_big wBig _ (by omega)) (hfits_big wBig _ (by omega)) (hfits_big wBig 5 (by omega))
    have hcnt_eq : cnt = { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ }.ncard := by
      rw [ncard_eq_length_of_nodup hndP hmemP, length_decodeMawTriples_slice]
    have hfit_c : Fits w (s3A.frontier + 3 * cnt + 3 * sc.E + 3) := by
      have h1 : s3A.frontier + 3 * cnt + 3 * sc.E + 3 ≤
          150 * (n' * (W + 1) + 1) +
          3 * { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ }.ncard := by
        dsimp only [s3A, sc, GenKStage1Out.toScratchArgs]; rw [hcnt_eq]; omega
      exact hfitW.of_le h1
    obtain ⟨hsfP, hvP, _⟩ :=
      runB10Pipeline_spec (w := w) (S := S) (seps := seps) (B := B) (i₀ := i₀) d sc (s₀ := s3A)
        hi₀ hne_i₀ hchar hsep_ge hsep hD3 hdisj hcls_r hunr_cls hfr_pos
        hfr_sf hfr_par hfr_dep hfr_rep hfr_op hfr_ah hfr_ac hfr_ad hfr_cls_b hsc_le
        (fun q hq => hfit_sig.of_le (le_of_lt (hadjC3 q hq)))
        (fun q hq => hfw _ (le_trans (horig3 q hq) (by omega)))
        (hfw _ (by omega)) hfit_c (hfw 5 (by omega))
    have hstD : (Memory.spec 0).clientState s₃ (generalKDispatchProg (p, zc)) =
        ⟨Function.update s_next.mem s₃.frontier (3 * cnt), s_next.frontier⟩ := by
      unfold generalKDispatchProg
      rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty, ite_eq_right hzc_ne]
      change (Memory.spec 0).clientState s3A (do
        let cnt ← runB10Pipeline (d, sc)
        Memory.write s₃.frontier (3 * cnt)
        pure s₃.frontier) = _
      rw [clientState_bind, clientState_bind_write, clientState_pure]
    have hresD : (Memory.spec 0).clientResult s₃ (generalKDispatchProg (p, zc)) = s₃.frontier := by
      unfold generalKDispatchProg
      rw [clientResult_bind, clientState_allocDirty, clientResult_allocDirty, ite_eq_right hzc_ne]
      change (Memory.spec 0).clientResult s3A (do
        let cnt ← runB10Pipeline (d, sc)
        Memory.write s₃.frontier (3 * cnt)
        pure s₃.frontier) = _
      rw [clientResult_bind, clientResult_bind_write, clientResult_pure]
    have houtL : outputList (Function.update s_next.mem s₃.frontier (3 * cnt)) s₃.frontier =
        readMemSlice s_next.mem s3A.frontier (3 * cnt) := by
      rw [outputList_eq_readMemSlice (len := 3 * cnt) (by simp)]
      apply List.ext_getElem (by simp [readMemSlice_val])
      intro idx hi1 hi2
      simp only [readMemSlice_val, List.getElem_map, List.getElem_range, s3A]
      rw [Function.update_of_ne (by omega)]
    have hlen_out : (decodeMawTriples (concatStrings S)
        (readMemSlice s_next.mem s3A.frontier (3 * cnt))).length = cnt :=
      length_decodeMawTriples_slice ..
    refine ⟨⟨hfw 74 h74_le, hfit_base, hfw _ (by omega),
        fun h0 => absurd h0 hzc_ne, fun _ => by
          change B10PipelineSafe w (d, sc) s3A ∧ Fits w (3 * cnt)
          exact ⟨hsfP, hfit_c.of_le (by omega)⟩⟩,
      by unfold generalKDispatchProg
         refine validHistory_allocDirty_bind (hfw _ (by omega)) ?_
         rw [ite_eq_right hzc_ne]
         change (Memory.spec w).ValidHistory s3A ((Memory.spec w).clientHistory s3A (do
           let cnt ← runB10Pipeline (d, sc)
           Memory.write s₃.frontier (3 * cnt)
           pure s₃.frontier))
         refine validHistory_bind_step hvP ?_
         exact validHistory_write_bind (by rw [hfrP]; dsimp only [s3A]; omega)
           (show Fits w (3 * cnt) from hfit_c.of_le (by omega)) (validHistory_pure w _ _),
      by rw [hstD, hresD, houtL, hlen_out]
         conv_lhs => unfold generalKDispatchProg
         rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
           clientState_allocDirty, ite_eq_right hzc_ne]
         change 1 + memoryCost (do
           let cnt ← runB10Pipeline (d, sc)
           Memory.write s₃.frontier (3 * cnt)
           pure s₃.frontier) s3A ≤ _
         rw [memoryCost_bind', memoryCost_bind', memoryCost_write, memoryCost_pure]
         omega,
      by rw [hstD, hresD, houtL]; simp only [readMemSlice_val, List.length_map, List.length_range]
         exact hfrP,
      by rw [hstD, hresD, houtL, hlen_out]; simp [readMemSlice_val],
      by rw [hstD, hresD, houtL]; simp only [readMemSlice_val, List.length_map, List.length_range]
         exact hfit_c.of_le (by dsimp only [s3A]; omega),
      by rw [hstD, hresD, houtL]; exact hndP,
      fun x => by rw [hstD, hresD, houtL, hmemP]⟩

private abbrev GeneralKMawGuarantee {r : ℕ} (C_t C_s : ℕ) (prog : Program .standard r)
    (frontier : Fin r) {k c : ℕ} (S : Fin k → List ℕ) (B : Fin k → Bool) (σ : ℕ) : Prop :=
  let n := totalLen S
  let W := (k + Nat.log 2 (n + k + 2) - 1) / Nat.log 2 (n + k + 2)
  ∀ w,
    Fits w (150 * ((n + k) * (W + 1) + 1) +
      3 * { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ }.ncard) →
    Fits w (σ + k) → InputFits w (encodeGeneralKQuery S B σ) →
    ∃ outList steps y,
      Runs w prog (State.init (encodeGeneralKQuery S B σ)) y (steps - 1) ∧
      ExecutesList w prog (State.init (encodeGeneralKQuery S B σ)) outList steps ∧
      let out := decodeMawTriples (concatStrings S) outList
      outList.length = 3 * out.length ∧
      steps ≤ C_t * ((c + 1) * (n + k) + (n + k) * W + out.length) ∧
      y.data.regs frontier - outList.length ≤ C_s * ((n + k) * (W + 1) + 1) ∧
      out.Nodup ∧ (∀ x, x ∈ out ↔ x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ)

/-- Unified Theorem 3 end-to-end execution theorem covering both `B = 1^k` (`allOnes`) and
unique-zero `B` (`z = 1`, `k ≥ 2`) with the single uniform deterministic width-blind program
`generalKMawProg`. -/
private theorem generalKMaw_main :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {k c : ℕ} [Nonempty (Fin k)] (S : Fin k → List ℕ) (B : Fin k → Bool) (σ : ℕ),
        ((∀ i : Fin k, B i = true) ∨
          (∃ i₀ : Fin k, (∀ i : Fin k, B i = false ↔ i = i₀) ∧ ∃ j : Fin k, j ≠ i₀)) →
        (∀ i : Fin k, ∀ ch ∈ S i, ch < σ) →
        σ ≤ (totalLen S + 1) ^ c →
        GeneralKMawGuarantee C_t C_s prog frontier (c := c) S B σ := by
  obtain ⟨r, C, pc, prog0, hnw0, frontier, outReg, hex⟩ :=
    generalKMawProg_realizes.exists_standard_basis_init_program_state_from_words (i := 0)
  let prog := stripRand prog0
  refine ⟨r, 1500 * (C + 1), 150, prog, frontier,
    not_readsWidth_stripRand hnw0, isRandFree_stripRand prog0, ?_⟩
  intro k c _ S B σ hregime hchar hσ_pow w hfitW hfit_sig hin
  set n := totalLen S
  set n' := n + k
  set om := Nat.log 2 (n' + 2)
  set W := (k + om - 1) / om
  set words := encodeGeneralKQuery S B σ
  set s₀ := Memory.State.init words
  set seps : Fin k → ℕ := fun i => σ + i.val
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
  set raw := rawDawgEdges T'.reverse sa tTree
  have hk_pos : 1 ≤ k := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hsep_ge : ∀ i : Fin k, σ ≤ seps i := fun i => by dsimp only [seps]; omega
  have hsep : HasUniqueEndMarkers S' seps := hasUniqueEndMarkers_appendSeps_add hchar
  have hT'_len : T'.length = n' := length_concatStrings_appendSeps S seps
  have hwords_len : words.length = 2 + 2 * k + n := length_encodeGeneralKQuery S B σ
  have hs0_fr : s₀.frontier = 3 + 2 * k + n := by change words.length + 1 = _; omega
  have hfw : ∀ m ≤ 150 * (n' * (W + 1) + 1), Fits w m := fun _ hm =>
    hfitW.of_le (le_trans hm (Nat.le_add_right _ _))
  -- Stage 1
  obtain ⟨hsf1, hv1, hmc1, hp_base, hp_n', hp_k, hp_sig, hp_om, hp_W,
    hom_pos, hpow_om, hW_pos, hW_le_k, hWom_le, hfr1, hB_s1,
    hTlen1, hV1_pos, hV1_le, hE1_le, hD1, hdisj1, hadjC1, horig1, hrps1,
    hreach1, htp_lt1, htp_surj1, htp_mono1⟩ :=
    generalKStage1Prog_spec (w := w) (c := c) S B σ hchar hσ_pow
      (hfitW.of_le (Nat.le_add_right _ _)) hfit_sig
  obtain ⟨p, hp_def⟩ : ∃ p, (Memory.spec 0).clientResult s₀ (generalKStage1Prog ()) = p := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁_def⟩ :
      ∃ s₁, (Memory.spec 0).clientState s₀ (generalKStage1Prog ()) = s₁ := ⟨_, rfl⟩
  have hs0_eq : Memory.State.init (encodeGeneralKQuery S B σ) = s₀ := rfl
  simp only [hs0_eq, hp_def, hs₁_def] at hp_base hp_n' hp_k hp_sig hp_om hp_W hfr1 hB_s1 hTlen1
  simp only [hs0_eq, hp_def, hs₁_def] at hV1_pos hV1_le hE1_le hD1 hdisj1 hadjC1 horig1 hrps1
  simp only [hs0_eq, hp_def, hs₁_def] at hreach1 htp_lt1 htp_surj1 htp_mono1
  change 1 ≤ p.V at hV1_pos
  change p.V ≤ 2 * n' at hV1_le
  change p.prunedE ≤ 3 * n' at hE1_le
  have h2nw : 2 * n' * W = 2 * (n' * W) := by ring
  have hmul : n' * (W + 1) = n' * W + n' := by ring
  change s₁.frontier = s₀.frontier + (2 * k + 94 * n' + 14 + 2 * n' * W) at hfr1
  rw [h2nw] at hfr1
  have hs1_fr_le : s₁.frontier ≤ 120 * (n' * (W + 1) + 1) := by omega
  -- Stage 2.1: `scanBitVecProg`
  let bvD : ScanBitVecArgs := ⟨3, p.k⟩
  have hbv_eq : bvD = ⟨3, k⟩ := by dsimp only [bvD]; rw [hp_k]
  obtain ⟨hsf_bv, hv_bv, hmc_bv, hst_bv, hall_bv, huniq_bv⟩ :=
    scanBitVecProg_spec (w := w) ⟨3, k⟩ (B := B) (s₀ := s₁) hB_s1
      (by dsimp only; omega)
      (hfw _ (by dsimp only; omega))
  rw [← hbv_eq] at hsf_bv hv_bv hmc_bv hst_bv
  have hall_bv' : (∀ i : Fin k, B i = true) →
      ((Memory.spec 0).clientResult s₁ (scanBitVecProg bvD)).1 = 0 := by
    rw [hbv_eq]; exact hall_bv
  have huniq_bv' : ∀ i₀ : Fin k, (∀ i : Fin k, B i = false ↔ i = i₀) →
      ((Memory.spec 0).clientResult s₁ (scanBitVecProg bvD)).1 = 1 ∧
      ((Memory.spec 0).clientResult s₁ (scanBitVecProg bvD)).2 = i₀.val := by
    rw [hbv_eq]; exact huniq_bv
  obtain ⟨bv, hbv_def⟩ : ∃ bv, (Memory.spec 0).clientResult s₁ (scanBitVecProg bvD) = bv := ⟨_, rfl⟩
  rw [hbv_def] at hall_bv' huniq_bv'
  let i0_nat : ℕ := if bv.1 = 0 then 0 else bv.2
  have hi0_lt : i0_nat < k := by
    rcases hregime with hall | ⟨i₀, hi₀, _⟩
    · have h0 : bv.1 = 0 := hall_bv' hall
      dsimp only [i0_nat]; rw [ite_eq_left h0]; omega
    · have hu := huniq_bv' i₀ hi₀
      dsimp only [i0_nat]; rw [ite_eq_right (by omega), hu.2]; exact i₀.isLt
  -- Stage 2.2: `generalKMaskProg`
  let mkD := p.toMaskArgs
  have hmk_disj : GenKMaskDisjoint mkD T'.length p.prunedE :=
    ⟨Or.inl (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega),
     Or.inl (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega),
     Or.inl (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega),
     Or.inl (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega),
     Or.inl (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega),
     Or.inl (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega)⟩
  have hVW_le : p.V * p.W ≤ 2 * (n' * W) := by
    rw [hp_W, ← h2nw]; exact Nat.mul_le_mul_right W hV1_le
  obtain ⟨hsf_mk, hv_mk, hmc_mk, hfr_mk, hmod_mk, hbd_mk, hbit_mk⟩ :=
    generalKMaskProg_spec (w := w) (k := k) (E := p.prunedE) mkD (S := S) (seps := seps) hsep
      (s₀ := s₁) hmk_disj (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega)
      (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; rw [hp_W, hp_om])
      hD1.hV hD1.hsep hD1.hrep hrps1 hD1.hah0 hD1.hah_mono hD1.hah_end.le
      (fun u hu q hq1 hq2 => by
        obtain ⟨hpr, hz⟩ := hD1.hadj_fwd u hu q hq1 hq2
        exact ⟨⟨s₁.mem (p.toCase1Args.adjChar + q), hpr⟩, hz⟩)
      (fun u hu ch y hcy => by
        obtain ⟨q, hq1, hq2, _, hqd⟩ := hD1.hadj_bwd u hu ch y hcy
        exact ⟨q, hq1, hq2, hqd⟩)
      htp_lt1 htp_surj1 htp_mono1
      (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega)
      (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega)
      (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; rw [hT'_len]; omega)
      (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega)
      (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega)
      (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega)
      (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega)
      (hfw _ (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega))
      (hfw _ (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega))
      (hfw _ (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; rw [hT'_len]; omega))
      (hfw _ (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega))
      (hfw _ (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega))
      (hfw _ (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega))
      (hfw _ (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega))
      (hfw _ (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; rw [hp_om]; omega))
  obtain ⟨s₂, hs₂_def⟩ :
      ∃ s₂, (Memory.spec 0).clientState s₁ (generalKMaskProg mkD) = s₂ := ⟨_, rfl⟩
  rw [hs₂_def] at hfr_mk hmod_mk hbd_mk hbit_mk
  -- Stage 2.3: `classifyMaskProg`
  let clsD := p.toClassifyArgs i0_nat
  have hcls_disj : ClassifyMaskDisjoint clsD :=
    ⟨Or.inl (by dsimp only [clsD, GenKStage1Out.toClassifyArgs]; omega),
     Or.inl (by dsimp only [clsD, GenKStage1Out.toClassifyArgs]; omega),
     Or.inr (by dsimp only [clsD, GenKStage1Out.toClassifyArgs]; omega)⟩
  -- Transport `classifyMaskProg_spec` using `hp_k : p.k = k` via a local `p'` with `k` unified
  have hcls_out :
      let s₃ := (Memory.spec 0).clientState s₂ (classifyMaskProg clsD)
      ClassifyMaskSafe w clsD s₂ ∧
      (Memory.spec w).ValidHistory s₂ ((Memory.spec w).clientHistory s₂ (classifyMaskProg clsD)) ∧
      memoryCost (classifyMaskProg clsD) s₂ ≤ p.V * (3 + p.W) ∧
      s₃.frontier = s₂.frontier ∧
      (∀ a, ¬(clsD.clsBase ≤ a ∧ a < clsD.clsBase + clsD.V) → s₃.mem a = s₂.mem a) ∧
      (∀ v < p.V, ¬ dawgReachable T'.reverse tTree seps raw v → s₃.mem (clsD.clsBase + v) = 0) ∧
      (∀ v < p.V, s₃.mem (clsD.clsBase + v) = 3 ↔
        dawgReachable T'.reverse tTree seps raw v ∧
        ∀ i : Fin k, shortestNodeStr T'.reverse tTree v <:+: S i) ∧
      ((∃ j : Fin k, j ≠ ⟨i0_nat, hi0_lt⟩) →
        ∀ v < p.V, dawgReachable T'.reverse tTree seps raw v →
          s₃.mem (clsD.clsBase + v) =
            oneZeroNodeClass S ⟨i0_nat, hi0_lt⟩ (shortestNodeStr T'.reverse tTree v)) := by
    let clsD' : ClassifyMaskArgs :=
      ⟨clsD.reachBase, clsD.sepFlagBase, clsD.maskBase, clsD.clsBase,
        clsD.V, clsD.W, clsD.omegaVal, k, i0_nat⟩
    have hclsD_eq : clsD = clsD' := by
      dsimp only [clsD, clsD', GenKStage1Out.toClassifyArgs]; rw [hp_k]
    rw [hclsD_eq]
    refine classifyMaskProg_spec (w := w) (σ := σ) clsD' (S := S) (seps := seps) (s₀ := s₂)
      hchar hsep_ge hsep (hclsD_eq ▸ hcls_disj)
      (by dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs]; omega)
      (by dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs]; rw [hp_W, hp_om])
      hi0_lt
      (fun v hv => by
        dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs] at hv ⊢
        rw [hmod_mk _ (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega)]
        exact hreach1 v hv)
      (fun v hv => by
        dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs] at hv ⊢
        rw [hmod_mk _ (by dsimp only [mkD, GenKStage1Out.toMaskArgs]; omega)]
        exact hD1.hsep v hv)
      (fun v hv j hj => hbd_mk v hv j hj)
      (fun v hv hrv i => hbit_mk v hv hrv i)
      (by rw [hfr_mk]; dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs]; omega)
      (by rw [hfr_mk]; dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs]; omega)
      (by rw [hfr_mk]; dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs]; omega)
      (by rw [hfr_mk]; dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs]; omega)
      (hfw _ (by dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs]; omega))
      (hfw _ (by dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs]; omega))
      (hfw _ (by dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs]; omega))
      (hfw _ (by dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs]; omega))
      (hfw _ (by dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs]; rw [hp_W, hp_om]; omega))
      (hfw _ (by dsimp only [clsD', clsD, GenKStage1Out.toClassifyArgs]; rw [hp_om]; omega))
      (hfw 3 (by omega))
  obtain ⟨hsf_cls, hv_cls, hmc_cls, hfr_cls, hmod_cls, hunr_cls, h3_cls, hoz_cls⟩ := hcls_out
  obtain ⟨s₃, hs₃_def⟩ :
      ∃ s₃, (Memory.spec 0).clientState s₂ (classifyMaskProg clsD) = s₃ := ⟨_, rfl⟩
  rw [hs₃_def] at hfr_cls hmod_cls hunr_cls h3_cls hoz_cls
  -- Compose Stage 2
  have hst2 : (Memory.spec 0).clientState s₁ (generalKStage2Prog p) = s₃ := by
    unfold generalKStage2Prog
    rw [clientState_bind, hst_bv, hbv_def]
    change (Memory.spec 0).clientState s₁ (do
      let _ ← generalKMaskProg mkD
      let _ ← classifyMaskProg clsD
      pure bv.1) = s₃
    rw [clientState_bind, hs₂_def, clientState_bind, hs₃_def, clientState_pure]
  have hres2 : (Memory.spec 0).clientResult s₁ (generalKStage2Prog p) = bv.1 := by
    unfold generalKStage2Prog
    rw [clientResult_bind, hst_bv, hbv_def]
    change (Memory.spec 0).clientResult s₁ (do
      let _ ← generalKMaskProg mkD
      let _ ← classifyMaskProg clsD
      pure bv.1) = bv.1
    rw [clientResult_bind, hs₂_def, clientResult_bind, hs₃_def, clientResult_pure]
  have hsf2 : GenKStage2Safe w p s₁ := by
    unfold GenKStage2Safe; dsimp only
    rw [hbv_def, hst_bv, hs₂_def]
    exact ⟨hfw 94 (by omega), hfw _ (by omega), hsf_bv, hsf_mk, hsf_cls⟩
  have hv2 : (Memory.spec w).ValidHistory s₁
      ((Memory.spec w).clientHistory s₁ (generalKStage2Prog p)) := by
    unfold generalKStage2Prog
    refine validHistory_bind_step hv_bv ?_; rw [hst_bv, hbv_def]
    change (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ (do
      let _ ← generalKMaskProg mkD
      let _ ← classifyMaskProg clsD
      pure bv.1))
    refine validHistory_bind_step hv_mk ?_; rw [hs₂_def]
    exact validHistory_bind_step hv_cls (validHistory_pure w _ _)
  have hmc2 : memoryCost (generalKStage2Prog p) s₁ ≤
      k + (p.V * p.W + 5 * p.V + p.prunedE * (1 + 3 * p.W)) + p.V * (3 + p.W) := by
    unfold generalKStage2Prog
    rw [memoryCost_bind', hst_bv, hbv_def]
    change memoryCost (scanBitVecProg bvD) s₁ + memoryCost (do
      let _ ← generalKMaskProg mkD
      let _ ← classifyMaskProg clsD
      pure bv.1) s₁ ≤ _
    rw [memoryCost_bind', hs₂_def, memoryCost_bind', hs₃_def, memoryCost_pure]
    have h1 : memoryCost (scanBitVecProg bvD) s₁ ≤ p.k := hmc_bv
    have h2 : memoryCost (generalKMaskProg mkD) s₁ ≤
        p.V * p.W + 5 * p.V + p.prunedE * (1 + 3 * p.W) := hmc_mk
    have h3 : memoryCost (classifyMaskProg clsD) s₂ ≤ p.V * (3 + p.W) := hmc_cls
    omega
  -- Stage 3: `generalKDispatchProg (p, bv.1)`
  let d := p.toCase1Args
  let sc := p.toScratchArgs
  have hmem_below_cls : ∀ a < d.cls, s₃.mem a = s₁.mem a := fun a ha => by
    have h1 : s₃.mem a = s₂.mem a :=
      hmod_cls a (by dsimp only [clsD, d, GenKStage1Out.toClassifyArgs,
        GenKStage1Out.toCase1Args] at ha ⊢; omega)
    have h2 : s₂.mem a = s₁.mem a :=
      hmod_mk a (by dsimp only [mkD, d, GenKStage1Out.toMaskArgs,
        GenKStage1Out.toCase1Args] at ha ⊢; omega)
    exact h1.trans h2
  have hD3 : MawDawgState S seps d sc.E s₃.mem :=
    hD1.congr_below hmem_below_cls
      (by dsimp only [d, GenKStage1Out.toCase1Args]; omega)
      (by dsimp only [d, GenKStage1Out.toCase1Args]; omega)
      (by dsimp only [d, GenKStage1Out.toCase1Args]; omega)
      (by dsimp only [d, GenKStage1Out.toCase1Args]; omega)
      (by dsimp only [d, GenKStage1Out.toCase1Args]; omega)
      (by dsimp only [d, GenKStage1Out.toCase1Args]; omega)
      (by dsimp only [d, sc, GenKStage1Out.toCase1Args, GenKStage1Out.toScratchArgs]; omega)
      (by dsimp only [d, sc, GenKStage1Out.toCase1Args, GenKStage1Out.toScratchArgs]; omega)
  have hadjC3 : ∀ q < sc.E, s₃.mem (d.adjChar + q) < σ + k := fun q hq => by
    rw [hmem_below_cls _ (by dsimp only [d, sc, GenKStage1Out.toCase1Args,
      GenKStage1Out.toScratchArgs] at hq ⊢; omega)]
    exact hadjC1 q hq
  have horig3 : ∀ q < d.Tlen, s₃.mem (d.origPos + q) ≤ n := fun q hq => by
    rw [hmem_below_cls _ (by dsimp only [d, GenKStage1Out.toCase1Args] at hq ⊢; omega)]
    exact horig1 q hq
  obtain ⟨hsf3, hv3, hmc3, hfr3, hlen3, hfit_out3, hnd3, hmem3⟩ :=
    generalKDispatchProg_spec (w := w) S B σ seps (fun _ => rfl) p bv.1 i0_nat hi0_lt s₃
      hchar hregime hall_bv' (fun i₀ hi₀ => by
        obtain ⟨h1, h2⟩ := huniq_bv' i₀ hi₀
        exact ⟨by omega, by dsimp only [i0_nat]; rw [ite_eq_right (by omega), h2]⟩)
      hp_sig hTlen1 hE1_le (by rw [hfr_cls, hfr_mk]; exact hs1_fr_le)
      (hfw _ (by omega)) hD3 hdisj1 hadjC3 horig3 hunr_cls h3_cls hoz_cls
      (by rw [hfr_cls, hfr_mk]; dsimp only [GenKStage1Out.toCase1Args]; omega)
      (by rw [hfr_cls, hfr_mk]; dsimp only [GenKStage1Out.toCase1Args]; omega)
      (by rw [hfr_cls, hfr_mk]; dsimp only [GenKStage1Out.toCase1Args]; omega)
      (by rw [hfr_cls, hfr_mk]; dsimp only [GenKStage1Out.toCase1Args]; omega)
      (by rw [hfr_cls, hfr_mk]; dsimp only [GenKStage1Out.toCase1Args]; omega)
      (by rw [hfr_cls, hfr_mk]; dsimp only [GenKStage1Out.toCase1Args]; omega)
      (by rw [hfr_cls, hfr_mk]; dsimp only [GenKStage1Out.toCase1Args]; omega)
      (by rw [hfr_cls, hfr_mk]; dsimp only [GenKStage1Out.toCase1Args]; omega)
      (by rw [hfr_cls, hfr_mk]; dsimp only [GenKStage1Out.toCase1Args]; omega)
      (by
        rw [hfr_cls, hfr_mk]; simp only [GenKStage1Out.toScratchArgs, mawScratchSize_val]; omega)
      hfitW hfit_sig
  -- Compose all 3 stages into `generalKMawProg ()`
  have hst_all : (Memory.spec 0).clientState s₀ (generalKMawProg ()) =
      (Memory.spec 0).clientState s₃ (generalKDispatchProg (p, bv.1)) := by
    unfold generalKMawProg
    rw [clientState_bind, hp_def, hs₁_def, clientState_bind, hst2, hres2]
  have hres_all : (Memory.spec 0).clientResult s₀ (generalKMawProg ()) =
      (Memory.spec 0).clientResult s₃ (generalKDispatchProg (p, bv.1)) := by
    unfold generalKMawProg
    rw [clientResult_bind, hp_def, hs₁_def, clientResult_bind, hst2, hres2]
  have hsf_all : GenKMawSafe w () s₀ := by
    unfold GenKMawSafe; dsimp only; rw [hp_def, hs₁_def, hres2, hst2]
    exact ⟨hsf1, hsf2, hsf3⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (generalKMawProg ())) := by
    unfold generalKMawProg
    refine validHistory_bind_step hv1 ?_; rw [hp_def, hs₁_def]
    refine validHistory_bind_step hv2 ?_; rw [hst2, hres2]
    exact hv3
  have hmc_all : memoryCost (generalKMawProg ()) s₀ ≤
      ((16 * n' + 3) * (c + 1) + 807 * n' + 74) +
      (k + (p.V * p.W + 5 * p.V + p.prunedE * (1 + 3 * p.W)) + p.V * (3 + p.W)) +
      (41 * d.V + 55 * sc.E + 7 +
        6 * (decodeMawTriples (concatStrings S)
          (outputList ((Memory.spec 0).clientState s₀ (generalKMawProg ())).mem
            ((Memory.spec 0).clientResult s₀ (generalKMawProg ())))).length) := by
    rw [hst_all, hres_all]
    conv_lhs => unfold generalKMawProg
    rw [memoryCost_bind', hp_def, hs₁_def, memoryCost_bind', hst2, hres2]
    change memoryCost (generalKStage1Prog ()) s₀ ≤ (16 * n' + 3) * (c + 1) + 807 * n' + 74 at hmc1
    dsimp only [d, sc] at hmc3 ⊢
    omega
  -- Instantiate compiled Word-RAM machine via `hex`
  obtain ⟨y, m, hrun0, hhalt0, hmem_eq, _, hm_le⟩ :=
    hex w () words (fun j => nomatch j) (Nat.zero_le _) (hfw _ (by omega)) hin hsf_all hv_all
  have hrc_eq := runClient_memSpec_eq w s₀ (generalKMawProg ())
  have hcs_eq : (Memory.spec w).clientState s₀ (generalKMawProg ()) =
      (Memory.spec 0).clientState s₀ (generalKMawProg ()) := by
    simp only [StateTransitionSpec.clientState, hrc_eq]
  have hcr_eq : (Memory.spec w).clientResult s₀ (generalKMawProg ()) =
      (Memory.spec 0).clientResult s₀ (generalKMawProg ()) := by
    simp only [StateTransitionSpec.clientResult, hrc_eq]
  rw [hcs_eq] at hmem_eq; rw [hcr_eq] at hhalt0
  have hmem_m : y.mem = ((Memory.spec 0).clientState s₀ (generalKMawProg ())).mem := by
    simpa only [memoryState] using congrArg Memory.State.mem hmem_eq
  have hmem_fr : y.regs frontier =
      ((Memory.spec 0).clientState s₀ (generalKMawProg ())).frontier := by
    simpa only [memoryState] using congrArg Memory.State.frontier hmem_eq
  set outPtr := (Memory.spec 0).clientResult s₀ (generalKMawProg ())
  set outList := outputList y.mem outPtr
  have hrun := runs_stripRand hrun0
  have hhalt : step w prog ⟨pc, y⟩ = .halt outPtr := by
    simpa only [wordWords, Equiv.funUnique_symm_apply, Equiv.coe_toEmbedding,
      uniqueElim_const] using step_stripRand_of_halt hhalt0
  have houtL_eq : outList = outputList
      ((Memory.spec 0).clientState s₃ (generalKDispatchProg (p, bv.1))).mem
      ((Memory.spec 0).clientResult s₃ (generalKDispatchProg (p, bv.1))) := by
    dsimp only [outList]; rw [hmem_m, hst_all, hres_all]
  -- Complexity bound: `m + 1 ≤ 1500 * (C + 1) * ((c + 1) * n' + n' * W + out.length)`
  have hsteps_le : m + 1 ≤
      1500 * (C + 1) * ((c + 1) * n' + n' * W +
        (decodeMawTriples (concatStrings S) outList).length) := by
    set L := (decodeMawTriples (concatStrings S) outList).length
    have hmc_s : memoryCost (generalKMawProg ()) s₀ + 0 + 1 ≤
        1499 * ((c + 1) * n' + n' * W + L) := by
      have hmul1 : (16 * n' + 3) * (c + 1) ≤ 19 * ((c + 1) * n') := by
        have h1 : 16 * n' + 3 ≤ 19 * n' := by omega
        calc (16 * n' + 3) * (c + 1) ≤ (19 * n') * (c + 1) := Nat.mul_le_mul_right _ h1
          _ = 19 * ((c + 1) * n') := by ring
      have hmul2 : p.prunedE * (1 + 3 * p.W) ≤ 3 * n' + 9 * (n' * W) := by
        rw [hp_W]
        calc p.prunedE * (1 + 3 * W) ≤ (3 * n') * (1 + 3 * W) := Nat.mul_le_mul_right _ hE1_le
          _ = 3 * n' + 9 * (n' * W) := by ring
      have hmul3 : p.V * (3 + p.W) ≤ 6 * n' + 2 * (n' * W) := by
        rw [hp_W]
        calc p.V * (3 + W) ≤ (2 * n') * (3 + W) := Nat.mul_le_mul_right _ hV1_le
          _ = 6 * n' + 2 * (n' * W) := by ring
      have h1 : n' ≤ (c + 1) * n' := Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
      have hout_eq' : (decodeMawTriples (concatStrings S)
          (outputList ((Memory.spec 0).clientState s₀ (generalKMawProg ())).mem
            ((Memory.spec 0).clientResult s₀ (generalKMawProg ())))).length = L := by
        dsimp only [L, outList, outPtr]; rw [hmem_m]
      rw [hout_eq'] at hmc_all
      have hVW_eq : p.V * p.W ≤ 2 * (n' * W) := by
        have : 2 * n' * W = 2 * (n' * W) := by ring
        omega
      dsimp only [d, sc, GenKStage1Out.toCase1Args, GenKStage1Out.toScratchArgs] at hmc_all
      omega
    have h2 := Nat.mul_le_mul_left C hmc_s
    have h3 : 1 ≤ (c + 1) * n' + n' * W + L := by
      have := Nat.mul_pos (Nat.succ_pos c) (show 0 < n' by omega); omega
    have h4 : C * (1499 * ((c + 1) * n' + n' * W + L)) + 1 ≤
        1500 * (C + 1) * ((c + 1) * n' + n' * W + L) := by
      calc C * (1499 * ((c + 1) * n' + n' * W + L)) + 1
          ≤ C * (1499 * ((c + 1) * n' + n' * W + L)) + ((c + 1) * n' + n' * W + L) := by omega
        _ = (1499 * C + 1) * ((c + 1) * n' + n' * W + L) := by ring
        _ ≤ (1500 * (C + 1)) * ((c + 1) * n' + n' * W + L) :=
            Nat.mul_le_mul_right _ (by omega)
    change m + 1 ≤ C * (memoryCost _ s₀ + 0 + 1) + 1 at hm_le
    omega
  refine ⟨outList, m + 1, ⟨pc, y⟩, hrun,
    ⟨⟨pc, y⟩, m, outPtr, hrun, hhalt, rfl, by
      rw [houtL_eq, hres_all]; exact hfit_out3, rfl⟩,
    by rw [houtL_eq]; exact hlen3,
    hsteps_le,
    by dsimp only; rw [hmem_fr, hst_all, hfr3, hfr_cls, hfr_mk, houtL_eq]; omega,
    by rw [houtL_eq]; exact hnd3,
    fun x => by rw [houtL_eq, hmem3]⟩

public section

/-- **Theorem 3 (`main.tex:858-863`) — Valid All-Ones Regime (`B = 1^k`)**:
There exists a uniform, deterministic, width-blind Word-RAM program computing
`MAW(𝒮_{1^k}) = ⋂_i MAW(S_i)` for any `k ≥ 1` strings `S : Fin k → List ℕ` over a polynomial
integer alphabet `[0, σ)` (`σ ≤ (totalLen S + 1)^c`) in
`O((c + 1)(n + k) + (n + k) ⌈k / log₂(n + k + 2)⌉ + |MAW(𝒮_{1^k})|)` time and
`O((n + k) (⌈k / log₂(n + k + 2)⌉ + 1))` words of working space. -/
theorem theorem3_allOnes :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {k c : ℕ} [Nonempty (Fin k)] (S : Fin k → List ℕ) (B : Fin k → Bool) (σ : ℕ),
        (∀ i : Fin k, B i = true) →
        (∀ i : Fin k, ∀ ch ∈ S i, ch < σ) →
        σ ≤ (totalLen S + 1) ^ c →
        let n := totalLen S
        let W := (k + Nat.log 2 (n + k + 2) - 1) / Nat.log 2 (n + k + 2)
        ∀ w,
          Fits w (150 * ((n + k) * (W + 1) + 1) +
            3 * { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ }.ncard) →
          Fits w (σ + k) →
          InputFits w (encodeGeneralKQuery S B σ) →
          ∃ outList steps y,
            Runs w prog (State.init (encodeGeneralKQuery S B σ)) y (steps - 1) ∧
            ExecutesList w prog (State.init (encodeGeneralKQuery S B σ)) outList steps ∧
            let out := decodeMawTriples (concatStrings S) outList
            outList.length = 3 * out.length ∧
            steps ≤ C_t * ((c + 1) * (n + k) + (n + k) * W + out.length) ∧
            y.data.regs frontier - outList.length ≤ C_s * ((n + k) * (W + 1) + 1) ∧
            out.Nodup ∧
            (∀ x, x ∈ out ↔ x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ) := by
  obtain ⟨r, C_t, C_s, prog, frontier, hnw, hrf, hmain⟩ := generalKMaw_main
  exact ⟨r, C_t, C_s, prog, frontier, hnw, hrf, fun S B σ hall => hmain S B σ (Or.inl hall)⟩

/-- **Theorem 3 (`main.tex:858-863`) — Valid Unique-Zero Regime (`z = 1`, `k ≥ 2`)**:
There exists a uniform, deterministic, width-blind Word-RAM program computing `MAW(𝒮_B)` for any
`k ≥ 2` strings `S : Fin k → List ℕ`, any bit vector `B` with a unique zero index `i₀`, and any
polynomial integer alphabet `[0, σ)` (`σ ≤ (totalLen S + 1)^c`) in
`O((c + 1)(n + k) + (n + k) ⌈k / log₂(n + k + 2)⌉ + |MAW(𝒮_B)|)` time and
`O((n + k) (⌈k / log₂(n + k + 2)⌉ + 1))` words of working space. -/
theorem theorem3_oneZero :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {k c : ℕ} [Nonempty (Fin k)] (S : Fin k → List ℕ) (B : Fin k → Bool)
          (i₀ : Fin k) (σ : ℕ),
        (∀ i : Fin k, B i = false ↔ i = i₀) →
        (∃ j : Fin k, j ≠ i₀) →
        (∀ i : Fin k, ∀ ch ∈ S i, ch < σ) →
        σ ≤ (totalLen S + 1) ^ c →
        let n := totalLen S
        let W := (k + Nat.log 2 (n + k + 2) - 1) / Nat.log 2 (n + k + 2)
        ∀ w,
          Fits w (150 * ((n + k) * (W + 1) + 1) +
            3 * { x | x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ }.ncard) →
          Fits w (σ + k) →
          InputFits w (encodeGeneralKQuery S B σ) →
          ∃ outList steps y,
            Runs w prog (State.init (encodeGeneralKQuery S B σ)) y (steps - 1) ∧
            ExecutesList w prog (State.init (encodeGeneralKQuery S B σ)) outList steps ∧
            let out := decodeMawTriples (concatStrings S) outList
            outList.length = 3 * out.length ∧
            steps ≤ C_t * ((c + 1) * (n + k) + (n + k) * W + out.length) ∧
            y.data.regs frontier - outList.length ≤ C_s * ((n + k) * (W + 1) + 1) ∧
            out.Nodup ∧
            (∀ x, x ∈ out ↔ x ∈ mawFamily S B ∧ ∀ ch ∈ x, ch < σ) := by
  obtain ⟨r, C_t, C_s, prog, frontier, hnw, hrf, hmain⟩ := generalKMaw_main
  exact ⟨r, C_t, C_s, prog, frontier, hnw, hrf,
    fun S B i₀ σ hi₀ hne => hmain S B σ (Or.inr ⟨i₀, hi₀, hne⟩)⟩

end

end Papers.arxiv_2307_01967
