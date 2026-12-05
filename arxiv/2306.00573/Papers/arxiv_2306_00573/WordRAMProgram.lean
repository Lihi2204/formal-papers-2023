module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Maneth, Helmut Seidl, "Checking
   in Polynomial Time whether or not a Regular Tree Language is Deterministic Top-Down",
   arXiv:2306.00573, https://arxiv.org/abs/2306.00573. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00573.ConflictReachability
public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Time
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# Word-RAM Encoding, Memory Layout, and Register Map (Theorem 2)

Defines the flat word-RAM input encoding (`wordEncode`), binary Turing-machine encoding
(`encSparseDBA`), memory layout addresses, word-size fit guarantees, and 36-register file layout
for the polynomial-time decider of Theorem 2 (`main.tex:727-783`) of Sebastian Maneth and Helmut
Seidl, *"Checking in Polynomial Time whether or not a Regular Tree Language is Deterministic
Top-Down"* (`arXiv:2306.00573`).

## Main definitions

* `Papers.arxiv_2306_00573.SparseDBA.maxTransArity`, `SparseDBA.inputSize`,
  `SparseDBA.wordEncode`, `SparseDBA.transOffset`, `SparseDBA.encSparseDBA`:
  effective transition arity, input size measure, flat word-list encoding for the Word RAM,
  transition offset table, and injective binary encoding for `Cslib.Complexity.P`.
* `Papers.arxiv_2306_00573.WordRAMReg`: 36-register file layout for the structured Word-RAM
  decider assembled across `WordRAMPhase0`–`WordRAMVerify`.

## Main results

* `Papers.arxiv_2306_00573.SparseDBA.init_mem_wordEncode`: exact lookup laws for `Data.init`
  on `wordEncode S`.
* `Papers.arxiv_2306_00573.SparseDBA.fits_of_le_finalFrontier`,
  `SparseDBA.inputFits_wordEncode`: all addresses, intermediate values, and encoded input words
  fit in `logWidth 6 S.inputSize`.
* `Papers.arxiv_2306_00573.SparseDBA.inputSize_le_length_encSparseDBA`:
  `S.inputSize` is linearly bounded by `(encSparseDBA S).length`.
-/

public section

namespace Papers.arxiv_2306_00573

open Cslib.WordRAM

/-! ### Effective transition arity, input size, and flat word encoding -/

namespace SparseDBA

/-- Maximum arity among transitions actually appearing in `S.transitions`. -/
def maxTransArity (S : SparseDBA) : ℕ :=
  (S.transitions.map (fun t => t.lhs.length)).foldl max 0

private theorem le_foldl_max_aux (l : List ℕ) (acc : ℕ) :
    acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih (max acc a)
    refine ⟨(le_max_left acc a).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | ht
    · exact (le_max_right acc x).trans h1
    · exact h2 x ht

private theorem foldl_max_le_aux (l : List ℕ) (acc b : ℕ) (hacc : acc ≤ b)
    (hl : ∀ x ∈ l, x ≤ b) : l.foldl max acc ≤ b := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a t ih =>
    exact ih (max acc a) (max_le hacc (hl a (List.mem_cons_self ..)))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))

/-- Every transition's LHS length is at most `S.maxTransArity`. -/
theorem lhs_length_le_maxTransArity (S : SparseDBA) {t : SparseTransition}
    (ht : t ∈ S.transitions) : t.lhs.length ≤ S.maxTransArity :=
  (le_foldl_max_aux _ 0).2 t.lhs.length (List.mem_map.mpr ⟨t, ht, rfl⟩)

/-- `S.maxTransArity ≤ S.maxArity`. -/
theorem maxTransArity_le_maxArity (S : SparseDBA) : S.maxTransArity ≤ S.maxArity := by
  apply foldl_max_le_aux _ 0 S.maxArity (Nat.zero_le _)
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact S.lhs_length_le_maxArity ht

/-- `S.maxTransArity ≤ S.automatonSize`. -/
theorem maxTransArity_le_automatonSize (S : SparseDBA) : S.maxTransArity ≤ S.automatonSize := by
  apply foldl_max_le_aux _ 0 S.automatonSize (Nat.zero_le _)
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  have hmem : t.lhs.length + 1 ∈ S.transitions.map (fun u => u.lhs.length + 1) :=
    List.mem_map.mpr ⟨t, ht, rfl⟩
  have hle := List.le_sum_of_mem hmem
  rw [S.automatonSize_eq]
  omega

/-- Combined input size `|A| + |Σ|` governing word-size bounds and polynomial-time encodings. -/
def inputSize (S : SparseDBA) : ℕ :=
  S.automatonSize + S.arities.length

/-- `S.numStates ≤ S.inputSize`. -/
theorem numStates_le_inputSize (S : SparseDBA) : S.numStates ≤ S.inputSize := by
  rw [inputSize, S.automatonSize_eq]; omega

/-- `S.transitions.length ≤ S.inputSize`. -/
theorem transitions_length_le_inputSize (S : SparseDBA) : S.transitions.length ≤ S.inputSize :=
  S.transitions_length_le_automatonSize.trans (Nat.le_add_right _ _)

/-- `S.maxTransArity ≤ S.inputSize`. -/
theorem maxTransArity_le_inputSize (S : SparseDBA) : S.maxTransArity ≤ S.inputSize :=
  S.maxTransArity_le_automatonSize.trans (Nat.le_add_right _ _)

/-- `S.arities.length ≤ S.inputSize`. -/
theorem arities_length_le_inputSize (S : SparseDBA) : S.arities.length ≤ S.inputSize :=
  Nat.le_add_left _ _

/-- Flat encoding of one transition as `[sym, lhs.length, rhs] ++ lhs`. -/
def transRecord (t : SparseTransition) : List ℕ :=
  [t.sym, t.lhs.length, t.rhs] ++ t.lhs

/-- Length of `transRecord t`. -/
theorem length_transRecord (t : SparseTransition) :
    (transRecord t).length = 3 + t.lhs.length := by
  simp [transRecord]; omega

/-- Flat word-list encoding of `S` for the Word RAM:
`[n, m, a] ++ final.map Bool.toNat ++ transitions.flatMap transRecord`. -/
def wordEncode (S : SparseDBA) : List ℕ :=
  [S.numStates, S.transitions.length, S.maxTransArity] ++
    S.final.map Bool.toNat ++ S.transitions.flatMap transRecord

private theorem length_flatMap_transRecord (ts : List SparseTransition) :
    (ts.flatMap transRecord).length = (ts.map (fun t => 3 + t.lhs.length)).sum := by
  induction ts with
  | nil => simp
  | cons t tl ih =>
    simp [List.flatMap_cons, length_transRecord, ih, List.map_cons, List.sum_cons]

/-- Length of `wordEncode S`. -/
theorem length_wordEncode (S : SparseDBA) :
    (wordEncode S).length =
      3 + S.numStates + (S.transitions.map (fun t => 3 + t.lhs.length)).sum := by
  simp only [wordEncode, List.length_append, List.length_cons, List.length_nil,
    List.length_map, S.final_length, length_flatMap_transRecord]

/-- `(wordEncode S).length ≤ 3 * S.automatonSize + 3`. -/
theorem length_wordEncode_le_three_mul_automatonSize (S : SparseDBA) :
    (wordEncode S).length ≤ 3 * S.automatonSize + 3 := by
  have hsum : ∀ l : List SparseTransition,
      (l.map (fun t => 3 + t.lhs.length)).sum ≤ 3 * (l.map (fun t => t.lhs.length + 1)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t tl ih => simp; omega
  rw [S.length_wordEncode, S.automatonSize_eq]
  have := hsum S.transitions
  omega

/-- `(wordEncode S).length ≤ 3 * S.inputSize + 3`. -/
theorem length_wordEncode_le (S : SparseDBA) :
    (wordEncode S).length ≤ 3 * S.inputSize + 3 :=
  S.length_wordEncode_le_three_mul_automatonSize.trans (by simp only [inputSize]; omega)

/-- `S.automatonSize ≤ (wordEncode S).length`. -/
theorem automatonSize_le_length_wordEncode (S : SparseDBA) :
    S.automatonSize ≤ (wordEncode S).length := by
  have hsum : ∀ l : List SparseTransition,
      (l.map (fun t => t.lhs.length + 1)).sum ≤ (l.map (fun t => 3 + t.lhs.length)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t tl ih => simp; omega
  rw [S.length_wordEncode, S.automatonSize_eq]
  have := hsum S.transitions
  omega

/-- Memory address of transition `r` in `Data.init (wordEncode S)`:
`4 + n + ∑_{i < r} (3 + lhs[i].length)`. -/
def transOffset (S : SparseDBA) (r : ℕ) : ℕ :=
  4 + S.numStates + ((S.transitions.take r).map (fun t => 3 + t.lhs.length)).sum

/-- `transOffset S 0 = 4 + S.numStates`. -/
theorem transOffset_zero (S : SparseDBA) : S.transOffset 0 = 4 + S.numStates := by
  simp [transOffset]

/-- Step relation for `transOffset`. -/
theorem transOffset_succ (S : SparseDBA) {r : ℕ} (hr : r < S.transitions.length) :
    S.transOffset (r + 1) = S.transOffset r + 3 + S.transitions[r].lhs.length := by
  simp only [transOffset, List.take_succ_eq_append_getElem hr, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- `transOffset S S.transitions.length = (wordEncode S).length + 1`. -/
theorem transOffset_length (S : SparseDBA) :
    S.transOffset S.transitions.length = (wordEncode S).length + 1 := by
  rw [transOffset, List.take_length, S.length_wordEncode]
  omega

/-- Monotonicity of `transOffset`. -/
theorem transOffset_mono (S : SparseDBA) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    S.transOffset r₁ ≤ S.transOffset r₂ := by
  induction h with
  | refl => exact le_rfl
  | step hle ih =>
    rename_i k
    by_cases hk : k < S.transitions.length
    · rw [S.transOffset_succ hk]; omega
    · have htake : S.transitions.take (k + 1) = S.transitions.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simpa only [transOffset, htake] using ih

/-- Every transition record lies within `[4 + n, (wordEncode S).length]`. -/
theorem transOffset_add_le (S : SparseDBA) {r : ℕ} (hr : r < S.transitions.length) :
    S.transOffset r + 3 + S.transitions[r].lhs.length ≤ (wordEncode S).length + 1 := by
  rw [← S.transOffset_succ hr, ← S.transOffset_length]
  exact S.transOffset_mono hr

/-- Exact indexing into `ts.flatMap transRecord` at transition `r`. -/
private theorem flatMap_transRecord_getElem (ts : List SparseTransition) {r k : ℕ}
    (hr : r < ts.length) (hk : k < (transRecord ts[r]).length) :
    let off := ((ts.take r).map (fun t => 3 + t.lhs.length)).sum
    ∃ hlt : off + k < (ts.flatMap transRecord).length,
      (ts.flatMap transRecord)[off + k] = (transRecord ts[r])[k] := by
  induction ts generalizing r with
  | nil => cases hr
  | cons t tl ih =>
    cases r with
    | zero =>
      dsimp only
      have hlen : (transRecord t).length ≤ (transRecord t ++ tl.flatMap transRecord).length := by
        rw [List.length_append]; exact Nat.le_add_right _ _
      refine ⟨by simpa [List.flatMap_cons] using Nat.lt_of_lt_of_le hk hlen, ?_⟩
      simp only [List.flatMap_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
      exact List.getElem_append_left hk
    | succ r' =>
      dsimp only
      have hr' : r' < tl.length := Nat.lt_of_succ_lt_succ hr
      obtain ⟨hlt', heq'⟩ := ih hr' hk
      have hidx : (3 + t.lhs.length) +
          (((tl.take r').map (fun u => 3 + u.lhs.length)).sum + k) =
          (((t :: tl).take (r' + 1)).map (fun u => 3 + u.lhs.length)).sum + k := by
        simp [Nat.add_assoc]
      have hlt : (((t :: tl).take (r' + 1)).map (fun u => 3 + u.lhs.length)).sum + k <
          ((t :: tl).flatMap transRecord).length := by
        rw [← hidx, List.flatMap_cons, List.length_append, length_transRecord]
        omega
      refine ⟨hlt, ?_⟩
      simp only [List.flatMap_cons]
      have hge : (transRecord t).length ≤
          (((t :: tl).take (r' + 1)).map (fun u => 3 + u.lhs.length)).sum + k := by
        rw [length_transRecord, ← hidx]; omega
      rw [List.getElem_append_right hge]
      have hsub : (((t :: tl).take (r' + 1)).map (fun u => 3 + u.lhs.length)).sum + k -
          (transRecord t).length =
          ((tl.take r').map (fun u => 3 + u.lhs.length)).sum + k := by
        rw [length_transRecord, ← hidx]; omega
      simp only [hsub]
      exact heq'

/-- Memory lookup laws for `Data.init (wordEncode S)` (and any memory agreeing on `0 .. L`). -/
theorem init_mem_wordEncode (S : SparseDBA) :
    (Data.init (r := 36) (wordEncode S)).mem 0 = (wordEncode S).length ∧
    (Data.init (r := 36) (wordEncode S)).mem 1 = S.numStates ∧
    (Data.init (r := 36) (wordEncode S)).mem 2 = S.transitions.length ∧
    (Data.init (r := 36) (wordEncode S)).mem 3 = S.maxTransArity ∧
    (∀ q, q < S.numStates →
      (Data.init (r := 36) (wordEncode S)).mem (4 + q) = (S.isFinal q).toNat) ∧
    (∀ r (hr : r < S.transitions.length),
      (Data.init (r := 36) (wordEncode S)).mem (S.transOffset r) = S.transitions[r].sym ∧
      (Data.init (r := 36) (wordEncode S)).mem (S.transOffset r + 1) =
        S.transitions[r].lhs.length ∧
      (Data.init (r := 36) (wordEncode S)).mem (S.transOffset r + 2) = S.transitions[r].rhs ∧
      ∀ j (hj : j < S.transitions[r].lhs.length),
        (Data.init (r := 36) (wordEncode S)).mem (S.transOffset r + 3 + j) =
          S.transitions[r].lhs[j]) := by
  have hmem_at : ∀ i (hi : i < (wordEncode S).length),
      (Data.init (r := 36) (wordEncode S)).mem (i + 1) = (wordEncode S)[i] := by
    intro i hi
    simp [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  refine ⟨Data.init_mem_zero _, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := hmem_at 0 (by rw [S.length_wordEncode]; omega)
    rw [h0]; simp [wordEncode]
  · have h1 := hmem_at 1 (by rw [S.length_wordEncode]; omega)
    rw [h1]; simp [wordEncode]
  · have h2 := hmem_at 2 (by rw [S.length_wordEncode]; omega)
    rw [h2]; simp [wordEncode]
  · intro q hq
    have hlt : 3 + q < (wordEncode S).length := by rw [S.length_wordEncode]; omega
    have h1 := hmem_at (3 + q) hlt
    rw [show 3 + q + 1 = 4 + q by omega] at h1
    rw [h1, S.isFinal_eq_getElem hq]
    have hpre : 3 + q < ([S.numStates, S.transitions.length, S.maxTransArity] ++
        S.final.map Bool.toNat).length := by simp [S.final_length]; omega
    simp only [wordEncode]
    rw [List.getElem_append_left hpre, List.getElem_append_right (by simp)]
    simp
  · intro r hr
    have hrec : ∀ k (hk : k < (transRecord S.transitions[r]).length),
        (Data.init (r := 36) (wordEncode S)).mem (S.transOffset r + k) =
          (transRecord S.transitions[r])[k] := by
      intro k hk
      obtain ⟨hlt', heq'⟩ := flatMap_transRecord_getElem S.transitions hr hk
      have hidx : 3 + S.numStates +
          (((S.transitions.take r).map (fun t => 3 + t.lhs.length)).sum + k) + 1 =
          S.transOffset r + k := by simp only [transOffset]; omega
      have hlt : 3 + S.numStates +
          (((S.transitions.take r).map (fun t => 3 + t.lhs.length)).sum + k) <
          (wordEncode S).length := by
        rw [S.length_wordEncode, ← length_flatMap_transRecord S.transitions]
        exact Nat.add_lt_add_left hlt' _
      have h1 := hmem_at _ hlt
      rw [hidx] at h1
      rw [h1]
      have hpre : ([S.numStates, S.transitions.length, S.maxTransArity] ++
          S.final.map Bool.toNat).length = 3 + S.numStates := by
        simp [S.final_length]; omega
      simp only [wordEncode]
      rw [List.getElem_append_right (by rw [hpre]; omega)]
      have hsub : 3 + S.numStates +
          (((S.transitions.take r).map (fun t => 3 + t.lhs.length)).sum + k) -
          ([S.numStates, S.transitions.length, S.maxTransArity] ++
            S.final.map Bool.toNat).length =
          ((S.transitions.take r).map (fun t => 3 + t.lhs.length)).sum + k := by
        rw [hpre]; omega
      simp only [hsub]
      exact heq'
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hrec 0 (by rw [length_transRecord]; omega)
      simpa [transRecord] using this
    · have := hrec 1 (by rw [length_transRecord]; omega)
      simpa [transRecord] using this
    · have := hrec 2 (by rw [length_transRecord]; omega)
      simpa [transRecord] using this
    · intro j hj
      have := hrec (3 + j) (by rw [length_transRecord]; omega)
      rw [show S.transOffset r + (3 + j) = S.transOffset r + 3 + j by omega] at this
      rw [this]
      simp only [transRecord]
      rw [List.getElem_append_right (by simp)]
      simp

/-! ### Memory layout addresses and word-size fit guarantees -/

/-- Starting address of the transition offset array `offset[m]`. -/
@[expose] def offBase (S : SparseDBA) : ℕ := (wordEncode S).length + 1
/-- Starting address of the reachability array `reach[n]`. -/
@[expose] def reachBase (S : SparseDBA) : ℕ := S.offBase + S.transitions.length
/-- Starting address of the active-transition array `active[m]`. -/
@[expose] def actBase (S : SparseDBA) : ℕ := S.reachBase + S.numStates
/-- Starting address of the 1-position replacement table `replace[m * a * n]`. -/
@[expose] def repBase (S : SparseDBA) : ℕ := S.actBase + S.transitions.length
/-- Size of the replacement table `m * a * n`. -/
@[expose] def repSize (S : SparseDBA) : ℕ := S.transitions.length * S.maxTransArity * S.numStates
/-- Number of candidate conflict triples `N = n * n * (n + 1)`. -/
@[expose] def tripleCount (S : SparseDBA) : ℕ := S.numStates * S.numStates * (S.numStates + 1)
/-- Starting address of the visited-triple table `vis[N]`. -/
@[expose] def visBase (S : SparseDBA) : ℕ := S.repBase + S.repSize
/-- Starting address of the BFS first-component queue `qA[N]`. -/
@[expose] def qABase (S : SparseDBA) : ℕ := S.visBase + S.tripleCount
/-- Starting address of the BFS second-component queue `qB[N]`. -/
@[expose] def qBBase (S : SparseDBA) : ℕ := S.qABase + S.tripleCount
/-- Starting address of the BFS third-component queue `qC[N]`. -/
@[expose] def qCBase (S : SparseDBA) : ℕ := S.qBBase + S.tripleCount
/-- High-water memory frontier after allocating all 8 working arrays. -/
@[expose] def finalFrontier (S : SparseDBA) : ℕ := S.qCBase + S.tripleCount

/-- Flattened index `(r * a + j) * n + q'` into `replace`. -/
@[expose] def repIdx (S : SparseDBA) (r j q' : ℕ) : ℕ :=
  (r * S.maxTransArity + j) * S.numStates + q'

/-- Flattened index `(q * n + q') * (n + 1) + q''` into `vis`. -/
@[expose] def tripleIdx (S : SparseDBA) (q q' q'' : ℕ) : ℕ :=
  (q * S.numStates + q') * (S.numStates + 1) + q''

/-- Exact base offset equation for `offBase`. -/
theorem offBase_eq_length_add (S : SparseDBA) : S.offBase = (wordEncode S).length + 1 := rfl

/-- Exact base offset equation for `reachBase`. -/
theorem reachBase_eq_offBase_add (S : SparseDBA) :
    S.reachBase = S.offBase + S.transitions.length := rfl

/-- Exact base offset equation for `actBase`. -/
theorem actBase_eq_reachBase_add (S : SparseDBA) : S.actBase = S.reachBase + S.numStates := rfl

/-- Exact base offset equation for `repBase`. -/
theorem repBase_eq_actBase_add (S : SparseDBA) :
    S.repBase = S.actBase + S.transitions.length := rfl

/-- Exact size formula for `repSize`. -/
theorem repSize_eq_mul (S : SparseDBA) :
    S.repSize = S.transitions.length * S.maxTransArity * S.numStates := rfl

/-- Exact size formula for `tripleCount`. -/
theorem tripleCount_eq_mul (S : SparseDBA) :
    S.tripleCount = S.numStates * S.numStates * (S.numStates + 1) := rfl

/-- Exact base offset equation for `visBase`. -/
theorem visBase_eq_repBase_add (S : SparseDBA) : S.visBase = S.repBase + S.repSize := rfl

/-- Exact base offset equation for `qABase`. -/
theorem qABase_eq_visBase_add (S : SparseDBA) : S.qABase = S.visBase + S.tripleCount := rfl

/-- Exact base offset equation for `qBBase`. -/
theorem qBBase_eq_qABase_add (S : SparseDBA) : S.qBBase = S.qABase + S.tripleCount := rfl

/-- Exact base offset equation for `qCBase`. -/
theorem qCBase_eq_qBBase_add (S : SparseDBA) : S.qCBase = S.qBBase + S.tripleCount := rfl

/-- Exact high-water frontier equation for `finalFrontier`. -/
theorem finalFrontier_eq_qCBase_add (S : SparseDBA) :
    S.finalFrontier = S.qCBase + S.tripleCount := rfl

/-- Exact flattened-index formula for `repIdx`. -/
theorem repIdx_eq_add (S : SparseDBA) (r j q' : ℕ) :
    S.repIdx r j q' = (r * S.maxTransArity + j) * S.numStates + q' := rfl

/-- Exact flattened-index formula for `tripleIdx`. -/
theorem tripleIdx_eq_add (S : SparseDBA) (q q' q'' : ℕ) :
    S.tripleIdx q q' q'' = (q * S.numStates + q') * (S.numStates + 1) + q'' := rfl

/-- `repIdx` stays strictly below `repSize` on valid coordinates. -/
theorem repIdx_lt (S : SparseDBA) {r j q' : ℕ} (hr : r < S.transitions.length)
    (hj : j < S.maxTransArity) (hq' : q' < S.numStates) :
    S.repIdx r j q' < S.repSize := by
  simp only [repIdx, repSize]
  have h1 : r * S.maxTransArity + j + 1 ≤ S.transitions.length * S.maxTransArity := by
    calc r * S.maxTransArity + j + 1
        ≤ r * S.maxTransArity + S.maxTransArity := by omega
      _ = (r + 1) * S.maxTransArity := by rw [Nat.succ_mul]
      _ ≤ S.transitions.length * S.maxTransArity := Nat.mul_le_mul_right _ hr
  have h2 : (r * S.maxTransArity + j + 1) * S.numStates ≤
      S.transitions.length * S.maxTransArity * S.numStates :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at h2
  omega

/-- Injectivity of `repIdx` on valid coordinates. -/
theorem repIdx_inj (S : SparseDBA) {r₁ r₂ j₁ j₂ q₁ q₂ : ℕ}
    (hj₁ : j₁ < S.maxTransArity) (hj₂ : j₂ < S.maxTransArity)
    (hq₁ : q₁ < S.numStates) (hq₂ : q₂ < S.numStates)
    (h : S.repIdx r₁ j₁ q₁ = S.repIdx r₂ j₂ q₂) :
    r₁ = r₂ ∧ j₁ = j₂ ∧ q₁ = q₂ := by
  simp only [repIdx] at h
  have hq : q₁ = q₂ := by
    have hmod := congrArg (· % S.numStates) h
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] at hmod
    exact hmod
  subst hq
  have hn_pos : 0 < S.numStates := Nat.zero_lt_of_lt hq₁
  have hdiv : r₁ * S.maxTransArity + j₁ = r₂ * S.maxTransArity + j₂ :=
    Nat.eq_of_mul_eq_mul_right hn_pos (by omega)
  have hj : j₁ = j₂ := by
    have hmod := congrArg (· % S.maxTransArity) hdiv
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
    exact hmod
  subst hj
  have ha_pos : 0 < S.maxTransArity := Nat.zero_lt_of_lt hj₁
  have hr : r₁ = r₂ := Nat.eq_of_mul_eq_mul_right ha_pos (by omega)
  exact ⟨hr, rfl, rfl⟩

/-- `tripleIdx` stays strictly below `tripleCount` on valid coordinates. -/
theorem tripleIdx_lt (S : SparseDBA) {q q' q'' : ℕ} (hq : q < S.numStates)
    (hq' : q' < S.numStates) (hq'' : q'' ≤ S.numStates) :
    S.tripleIdx q q' q'' < S.tripleCount := by
  simp only [tripleIdx, tripleCount]
  have h1 : q * S.numStates + q' + 1 ≤ S.numStates * S.numStates := by
    calc q * S.numStates + q' + 1
        ≤ q * S.numStates + S.numStates := by omega
      _ = (q + 1) * S.numStates := by rw [Nat.succ_mul]
      _ ≤ S.numStates * S.numStates := Nat.mul_le_mul_right _ hq
  have h2 : (q * S.numStates + q' + 1) * (S.numStates + 1) ≤
      S.numStates * S.numStates * (S.numStates + 1) :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at h2
  omega

/-- Injectivity of `tripleIdx` on valid coordinates. -/
theorem tripleIdx_inj (S : SparseDBA) {q₁ q₂ q'₁ q'₂ q''₁ q''₂ : ℕ}
    (hq'₁ : q'₁ < S.numStates) (hq'₂ : q'₂ < S.numStates)
    (hq''₁ : q''₁ ≤ S.numStates) (hq''₂ : q''₂ ≤ S.numStates)
    (h : S.tripleIdx q₁ q'₁ q''₁ = S.tripleIdx q₂ q'₂ q''₂) :
    q₁ = q₂ ∧ q'₁ = q'₂ ∧ q''₁ = q''₂ := by
  simp only [tripleIdx] at h
  have hq'' : q''₁ = q''₂ := by
    have hmod := congrArg (· % (S.numStates + 1)) h
    simp only [Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hq''₁),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hq''₂)] at hmod
    exact hmod
  subst hq''
  have hdiv : q₁ * S.numStates + q'₁ = q₂ * S.numStates + q'₂ :=
    Nat.eq_of_mul_eq_mul_right (Nat.add_pos_right S.numStates Nat.one_pos) (by omega)
  have hq' : q'₁ = q'₂ := by
    have hmod := congrArg (· % S.numStates) hdiv
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq'₁, Nat.mod_eq_of_lt hq'₂] at hmod
    exact hmod
  subst hq'
  have hn_pos : 0 < S.numStates := Nat.zero_lt_of_lt hq'₁
  have hq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_right hn_pos (by omega)
  exact ⟨hq, rfl, rfl⟩

/-- The total memory footprint fits strictly below `8 * (S.inputSize + 1) ^ 3`. -/
theorem finalFrontier_lt_bound (S : SparseDBA) :
    S.finalFrontier < 8 * (S.inputSize + 1) ^ 3 := by
  have hn : S.numStates ≤ S.inputSize := S.numStates_le_inputSize
  have hm : S.transitions.length ≤ S.inputSize := S.transitions_length_le_inputSize
  have ha : S.maxTransArity ≤ S.inputSize := S.maxTransArity_le_inputSize
  have hL : (wordEncode S).length ≤ 3 * S.inputSize + 3 := S.length_wordEncode_le
  have hrep : S.repSize ≤ S.inputSize ^ 3 := by
    simp only [repSize]
    calc S.transitions.length * S.maxTransArity * S.numStates
        ≤ S.inputSize * S.inputSize * S.inputSize :=
          Nat.mul_le_mul (Nat.mul_le_mul hm ha) hn
      _ = S.inputSize ^ 3 := by ring
  have htrip : S.tripleCount ≤ S.inputSize ^ 2 * (S.inputSize + 1) := by
    simp only [tripleCount]
    calc S.numStates * S.numStates * (S.numStates + 1)
        ≤ S.inputSize * S.inputSize * (S.inputSize + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hn hn) (Nat.add_le_add_right hn 1)
      _ = S.inputSize ^ 2 * (S.inputSize + 1) := by ring
  simp only [finalFrontier, qCBase, qBBase, qABase, visBase, repBase, actBase, reachBase, offBase]
  have hpow : 8 * (S.inputSize + 1) ^ 3 =
      8 * S.inputSize ^ 3 + 24 * S.inputSize ^ 2 + 24 * S.inputSize + 8 := by ring
  have htrip' : S.inputSize ^ 2 * (S.inputSize + 1) = S.inputSize ^ 3 + S.inputSize ^ 2 := by ring
  omega

/-- Every number `≤ 8 * (S.inputSize + 1) ^ 3 - 1` fits in `logWidth 6 S.inputSize` bits
(and every larger word size `w`). -/
theorem fits_memBound {w : ℕ} (S : SparseDBA) (hw : logWidth 6 S.inputSize ≤ w) :
    Fits w (S.finalFrontier) := by
  refine Fits.mono ?_ hw
  have hlt : S.finalFrontier < 8 * (S.inputSize + 1) ^ 3 := S.finalFrontier_lt_bound
  have hP : S.inputSize + 1 ≤ 2 ^ (Nat.log 2 S.inputSize + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two S.inputSize
  have hP2 : 2 ≤ 2 ^ (Nat.log 2 S.inputSize + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero _) 2
  rw [fits_iff, logWidth, show 6 * (Nat.log 2 S.inputSize + 1) =
      3 * (Nat.log 2 S.inputSize + 1) + 3 * (Nat.log 2 S.inputSize + 1) by omega,
    pow_add]
  have h1 : 8 ≤ 2 ^ (3 * (Nat.log 2 S.inputSize + 1)) := by
    rw [show 3 * (Nat.log 2 S.inputSize + 1) = (Nat.log 2 S.inputSize + 1) * 3 by omega, pow_mul]
    calc 8 = 2 ^ 3 := by decide
      _ ≤ (2 ^ (Nat.log 2 S.inputSize + 1)) ^ 3 := Nat.pow_le_pow_left hP2 3
  have h2 : (S.inputSize + 1) ^ 3 ≤ 2 ^ (3 * (Nat.log 2 S.inputSize + 1)) := by
    rw [show 3 * (Nat.log 2 S.inputSize + 1) = (Nat.log 2 S.inputSize + 1) * 3 by omega, pow_mul]
    exact Nat.pow_le_pow_left hP 3
  exact lt_of_lt_of_le hlt (Nat.mul_le_mul h1 h2)

/-- Helper: any value `≤ S.finalFrontier` fits when `logWidth 6 S.inputSize ≤ w`. -/
theorem fits_of_le_finalFrontier {w v : ℕ} (S : SparseDBA) (hw : logWidth 6 S.inputSize ≤ w)
    (hv : v ≤ S.finalFrontier) : Fits w v :=
  (S.fits_memBound hw).of_le hv

/-- Every `SparseDBA` input word fits at word size `logWidth 6 S.inputSize` (and above). -/
theorem inputFits_wordEncode {w : ℕ} (S : SparseDBA) (hw : logWidth 6 S.inputSize ≤ w) :
    InputFits w (wordEncode S) := by
  have hbound : Fits w (8 * (S.inputSize + 1) ^ 3 - 1) := by
    refine Fits.mono ?_ hw
    have hP : S.inputSize + 1 ≤ 2 ^ (Nat.log 2 S.inputSize + 1) :=
      Nat.lt_pow_succ_log_self Nat.one_lt_two S.inputSize
    have hP2 : 2 ≤ 2 ^ (Nat.log 2 S.inputSize + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) 2
    rw [fits_iff, logWidth, show 6 * (Nat.log 2 S.inputSize + 1) =
        3 * (Nat.log 2 S.inputSize + 1) + 3 * (Nat.log 2 S.inputSize + 1) by omega,
      pow_add]
    have h1 : 8 ≤ 2 ^ (3 * (Nat.log 2 S.inputSize + 1)) := by
      rw [show 3 * (Nat.log 2 S.inputSize + 1) = (Nat.log 2 S.inputSize + 1) * 3 by omega, pow_mul]
      calc 8 = 2 ^ 3 := by decide
        _ ≤ (2 ^ (Nat.log 2 S.inputSize + 1)) ^ 3 := Nat.pow_le_pow_left hP2 3
    have h2 : (S.inputSize + 1) ^ 3 ≤ 2 ^ (3 * (Nat.log 2 S.inputSize + 1)) := by
      rw [show 3 * (Nat.log 2 S.inputSize + 1) = (Nat.log 2 S.inputSize + 1) * 3 by omega, pow_mul]
      exact Nat.pow_le_pow_left hP 3
    have hpos : 0 < 8 * (S.inputSize + 1) ^ 3 := by positivity
    have hle := Nat.mul_le_mul h1 h2
    omega
  have h8 : 8 * (S.inputSize + 1) ^ 3 =
      8 * S.inputSize ^ 3 + 24 * S.inputSize ^ 2 + 24 * S.inputSize + 8 := by ring
  have hsz_lt : S.inputSize ≤ 8 * (S.inputSize + 1) ^ 3 - 1 := by omega
  refine ⟨(S.fits_memBound hw).of_le (by
    simp only [finalFrontier, qCBase, qBBase, qABase, visBase, repBase, actBase, reachBase,
      offBase]; omega), ?_⟩
  intro v hv
  simp only [wordEncode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap] at hv
  rcases hv with ((rfl | rfl | rfl) | ⟨b, _, rfl⟩) | ⟨t, ht, hvt⟩
  · exact hbound.of_le (S.numStates_le_inputSize.trans hsz_lt)
  · exact hbound.of_le (S.transitions_length_le_inputSize.trans hsz_lt)
  · exact hbound.of_le (S.maxTransArity_le_inputSize.trans hsz_lt)
  · exact hbound.of_le (by cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega)
  · obtain ⟨hsym, _, hqlt, hrlt⟩ := S.wf_transitions t ht
    simp only [transRecord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvt
    rcases hvt with (rfl | rfl | rfl) | hmem
    · exact hbound.of_le ((Nat.le_of_lt hsym).trans (S.arities_length_le_inputSize.trans hsz_lt))
    · exact hbound.of_le ((S.lhs_length_le_maxTransArity ht).trans
        (S.maxTransArity_le_inputSize.trans hsz_lt))
    · exact hbound.of_le ((Nat.le_of_lt hrlt).trans (S.numStates_le_inputSize.trans hsz_lt))
    · exact hbound.of_le ((Nat.le_of_lt (hqlt v hmem)).trans
        (S.numStates_le_inputSize.trans hsz_lt))

/-! ### Injective binary encoding `encSparseDBA` for `Cslib.Complexity.P` -/

private theorem flatMap_transRecord_inj {ts₁ ts₂ : List SparseTransition}
    (h : ts₁.flatMap transRecord = ts₂.flatMap transRecord) : ts₁ = ts₂ := by
  induction ts₁ generalizing ts₂ with
  | nil =>
    cases ts₂ with
    | nil => rfl
    | cons t₂ tl₂ => simp [List.flatMap_cons, transRecord] at h
  | cons t₁ tl₁ ih =>
    cases ts₂ with
    | nil => simp [List.flatMap_cons, transRecord] at h
    | cons t₂ tl₂ =>
      simp only [List.flatMap_cons, transRecord, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      obtain ⟨hsym, hlen, hrhs, hrest⟩ := h
      have hlhs : t₁.lhs = t₂.lhs := by
        have h1 := congrArg (List.take t₁.lhs.length) hrest
        rw [List.take_left, hlen, List.take_left] at h1
        exact h1
      have htail : tl₁.flatMap transRecord = tl₂.flatMap transRecord := by
        have h2 := congrArg (List.drop t₁.lhs.length) hrest
        rw [List.drop_left, hlen, List.drop_left] at h2
        exact h2
      have ht : t₁ = t₂ := SparseTransition.ext hsym hlhs hrhs
      rw [ht, ih htail]

/-- `(wordEncode S, S.arities)` uniquely determines `S : SparseDBA`. -/
theorem wordEncode_arities_injective :
    Function.Injective (fun S : SparseDBA => (wordEncode S, S.arities)) := by
  intro S₁ S₂ h
  obtain ⟨hw, har⟩ := Prod.mk.inj h
  simp only [wordEncode, List.cons_append, List.nil_append, List.cons.injEq] at hw
  obtain ⟨hn, _, _, hrest⟩ := hw
  have hfin_map : S₁.final.map Bool.toNat = S₂.final.map Bool.toNat := by
    have h1 := congrArg (List.take S₁.numStates) hrest
    have hlen1 : (S₁.final.map Bool.toNat).length = S₁.numStates := by simp [S₁.final_length]
    have hlen2 : (S₂.final.map Bool.toNat).length = S₁.numStates := by simp [S₂.final_length, hn]
    rw [List.take_left' hlen1, List.take_left' hlen2] at h1
    exact h1
  have hfin : S₁.final = S₂.final := by
    apply List.ext_getElem
    · rw [S₁.final_length, S₂.final_length, hn]
    · intro i hi1 hi2
      have := congrArg (fun l => l[i]?) hfin_map
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
        Option.map_some, Option.some.injEq] at this
      cases h1 : S₁.final[i] <;> cases h2 : S₂.final[i] <;> simp_all
  have htrans_flat : S₁.transitions.flatMap transRecord = S₂.transitions.flatMap transRecord := by
    have h2 := congrArg (List.drop S₁.numStates) hrest
    have hlen1 : (S₁.final.map Bool.toNat).length = S₁.numStates := by simp [S₁.final_length]
    have hlen2 : (S₂.final.map Bool.toNat).length = S₁.numStates := by simp [S₂.final_length, hn]
    rw [List.drop_left' hlen1, List.drop_left' hlen2] at h2
    exact h2
  have htrans : S₁.transitions = S₂.transitions := flatMap_transRecord_inj htrans_flat
  exact SparseDBA.ext hn har hfin htrans

/-- Standard binary encoding of a `SparseDBA` as a framed pair of natural-number lists
`(wordEncode S, S.arities)` for `Cslib.Complexity.P`. -/
@[expose] def encSparseDBA : SparseDBA ↪ List Bool :=
  (⟨fun S => (wordEncode S, S.arities), wordEncode_arities_injective⟩ :
      SparseDBA ↪ List ℕ × List ℕ).trans
    (Turing.MultiTapeTM.encPair
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat))

/-- `S.inputSize` is bounded linearly by the bit length `(encSparseDBA S).length`. -/
theorem inputSize_le_length_encSparseDBA (S : SparseDBA) :
    S.inputSize ≤ (encSparseDBA S).length := by
  have h1 : (wordEncode S).length ≤
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat (wordEncode S)).length :=
    Turing.MultiTapeTM.length_le_length_encList Turing.MultiTapeTM.encNat (wordEncode S)
  have h2 : S.arities.length ≤
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat S.arities).length :=
    Turing.MultiTapeTM.length_le_length_encList Turing.MultiTapeTM.encNat S.arities
  have h3 : (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat (wordEncode S)).length +
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat S.arities).length ≤
      (encSparseDBA S).length := by
    simp only [encSparseDBA, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
    rw [Turing.MultiTapeTM.length_encPair]
    dsimp only
    omega
  have h4 := S.automatonSize_le_length_wordEncode
  simp only [inputSize]
  omega

end SparseDBA

/-! ### 36-register structured Word RAM decider for Theorem 2 -/

namespace WordRAMReg

/-- Constant `0`. -/
abbrev rZero : Fin 36 := 0
/-- Constant `1`. -/
abbrev rOne : Fin 36 := 1
/-- Constant `2`. -/
abbrev rTwo : Fin 36 := 2
/-- Constant `3`. -/
abbrev rThree : Fin 36 := 3
/-- Constant `4`. -/
abbrev rFour : Fin 36 := 4
/-- Number of states `n = S.numStates`. -/
abbrev rN : Fin 36 := 5
/-- Number of non-trap transitions `m = S.transitions.length`. -/
abbrev rM : Fin 36 := 6
/-- Effective maximum transition arity `a = S.maxTransArity`. -/
abbrev rA : Fin 36 := 7
/-- `n + 1` (number of completed states including `q_trap`). -/
abbrev rN1 : Fin 36 := 8
/-- Base address of `offset[m]`. -/
abbrev rOffBase : Fin 36 := 9
/-- Base address of `reach[n]`. -/
abbrev rReachBase : Fin 36 := 10
/-- Base address of `active[m]`. -/
abbrev rActBase : Fin 36 := 11
/-- Base address of `replace[m * a * n]`. -/
abbrev rRepBase : Fin 36 := 12
/-- Base address of `vis[n * n * (n + 1)]`. -/
abbrev rVisBase : Fin 36 := 13
/-- Base address of `qA[n * n * (n + 1)]`. -/
abbrev rQABase : Fin 36 := 14
/-- Base address of `qB[n * n * (n + 1)]`. -/
abbrev rQBBase : Fin 36 := 15
/-- Base address of `qC[n * n * (n + 1)]`. -/
abbrev rQCBase : Fin 36 := 16
/-- BFS queue head index. -/
abbrev rQHead : Fin 36 := 17
/-- BFS queue tail index. -/
abbrev rQTail : Fin 36 := 18
/-- Output answer register (`1` if deterministic top-down, `0` otherwise). -/
abbrev rAns : Fin 36 := 19
/-- Allocation frontier. -/
abbrev rFront : Fin 36 := 20
/-- Allocation count / outer reachability round counter. -/
abbrev rCnt : Fin 36 := 21
/-- Allocator scratch / primary loop index `r`. -/
abbrev rCur : Fin 36 := 22
/-- Secondary transition loop index `s`. -/
abbrev rS : Fin 36 := 23
/-- Position loop index `j`. -/
abbrev rJ : Fin 36 := 24
/-- Cached record offset `offset[r]`. -/
abbrev rOffR : Fin 36 := 25
/-- Cached record offset `offset[s]`. -/
abbrev rOffS : Fin 36 := 26
/-- Cached arity `k[r]`. -/
abbrev rArity : Fin 36 := 27
/-- Popped `q` (BFS) / `diffCount` (Phase 1) / `allReach` flag (Phase 0). -/
abbrev rCurQ : Fin 36 := 28
/-- Popped `q'` (BFS) / `diffPos` (Phase 1). -/
abbrev rCurQ' : Fin 36 := 29
/-- Popped `q''` (BFS) / `diffVal` (Phase 1). -/
abbrev rCurQ'' : Fin 36 := 30
/-- Candidate triple component `q₁`. -/
abbrev rCandA : Fin 36 := 31
/-- Candidate triple component `q'₁`. -/
abbrev rCandB : Fin 36 := 32
/-- Candidate triple component `q''₁`. -/
abbrev rCandC : Fin 36 := 33
/-- General address / arithmetic scratch register 1. -/
abbrev rTmp1 : Fin 36 := 34
/-- General value / arithmetic scratch register 2. -/
abbrev rTmp2 : Fin 36 := 35

end WordRAMReg

end Papers.arxiv_2306_00573

end
