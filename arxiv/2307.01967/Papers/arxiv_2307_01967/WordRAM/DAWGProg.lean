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
public import Papers.arxiv_2307_01967.WordRAM.DAWGCoreProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import Papers.arxiv_2307_01967.LCPTree

/-!
# Theorem 1: Linear-Time Word-RAM Multi-String DAWG Construction (`main.tex:419-474`)

Wraps `dawgCoreProg` with input parsing (`computeSepRevPosProg`), arena allocation via
`Memory.allocDirty`, and flat CSR serialization (`dawgSerializeProg`), then compiles the complete
program via `Realizes.exists_standard_basis_init_program_state_from_words` and `stripRand` into
a single uniform, deterministic, width-blind `Cslib.WordRAM.Program .standard r`.

## Main definitions

* `Papers.arxiv_2307_01967.encodeStringFamily`: canonical Word-RAM encoding of
  `S : Fin k → List ℕ`.
* `Papers.arxiv_2307_01967.DecodedDAWG`, `Papers.arxiv_2307_01967.decodeDawgOutput`: flat
  decoder for the output CSR graph.
* `Papers.arxiv_2307_01967.IsEdgeSortedDAWG`: exact edge-sorted DAWG isomorphism predicate onto
  `(dawgVertices S, dawgEdges S, dawgSuffixLinks S)`.
* `Papers.arxiv_2307_01967.dawgMainProg`: end-to-end `Unit → Memory.Prog ℕ` program.

## Main results

* `Papers.arxiv_2307_01967.computeSepRevPosProg_realizes`,
  `Papers.arxiv_2307_01967.computeSepRevPosProg_spec`: certified `O(k)` reversed end-marker
  position computation.
* `Papers.arxiv_2307_01967.dawgMainProg_realizes`: `Realizes .exact` with zero local work.
* `Papers.arxiv_2307_01967.theorem1_dawg_construction`: **Theorem 1 (`theo:dawg_construction`)** —
  uniform deterministic width-blind Word-RAM program constructing the edge-sorted `DAWG(𝒮)` in
  `O(c · n)` time and `O(n)` words of working space for polynomial integer alphabets `< (n + 1)^c`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private theorem list_getD_eq_getElem_dp {α : Type*} {l : List α} {i : ℕ} {d : α}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem card_le_totalLen_dp {k : ℕ} {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hsep : HasUniqueEndMarkers S seps) : k ≤ totalLen S := by
  rw [totalLen_eq_sum]
  have h1 : ∀ i : Fin k, 1 ≤ (S i).length := fun i => by
    obtain ⟨body, hSi⟩ := hsep.ends_with i; rw [hSi]; simp
  calc k = ∑ _i : Fin k, (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin k, (S i).length := Finset.sum_le_sum fun i _ => h1 i

public section

/-- `Memory.spec w`'s `runClient` is independent of the word size `w` because `Memory.step` does
not inspect `w`. -/
theorem runClient_memSpec_eq {α : Type} (w : ℕ) (s : Memory.State) (p : Memory.Prog α) :
    (Memory.spec w).runClient s p = (Memory.spec 0).runClient s p := by
  induction p generalizing s with
  | pure a => rfl
  | liftBind o k ih =>
    change (let (nextState, ans) := Memory.step s o
      let (v, s', os) := (Memory.spec w).runClient nextState (k ans)
      (v, s', o :: os)) =
      (let (nextState, ans) := Memory.step s o
      let (v, s', os) := (Memory.spec 0).runClient nextState (k ans)
      (v, s', o :: os))
    cases Memory.step s o with
    | mk ns ans => dsimp only; rw [ih ans ns]

/-! ### Input encoding and output decoder -/

/-- Canonical Word-RAM input encoding of a string family `S : Fin k → List ℕ`:
`[k, |S 0|, ..., |S (k-1)|] ++ concatStrings S`. -/
@[expose] def encodeStringFamily {k : ℕ} (S : Fin k → List ℕ) : List ℕ :=
  [k] ++ (List.finRange k).map (fun i => (S i).length) ++ concatStrings S

/-- Length of `encodeStringFamily S` equals `1 + k + totalLen S`. -/
theorem length_encodeStringFamily {k : ℕ} (S : Fin k → List ℕ) :
    (encodeStringFamily S).length = 1 + k + totalLen S := by
  simp only [encodeStringFamily, List.length_append, List.length_singleton, List.length_map,
    List.length_finRange, length_concatStrings]

/-- Membership characterization for `encodeStringFamily S`. -/
theorem mem_encodeStringFamily_iff {k : ℕ} (S : Fin k → List ℕ) {v : ℕ} :
    v ∈ encodeStringFamily S ↔
      v = k ∨ (∃ i : Fin k, (S i).length = v) ∨ v ∈ concatStrings S := by
  simp only [encodeStringFamily, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_finRange, true_and, or_assoc]

/-- Decoded CSR representation of a multi-string DAWG produced by `dawgMainProg`. -/
structure DecodedDAWG where
  /-- Number of vertex slots `V`. -/
  V : ℕ
  /-- Number of pruned outgoing edges `prunedE`. -/
  prunedE : ℕ
  /-- Reachability flag `reach v ∈ {0, 1}` for vertex `v`. -/
  reach : ℕ → ℕ
  /-- Suffix-link target `parent v` for non-root reachable vertex `v`. -/
  parent : ℕ → ℕ
  /-- Longest-string length `depth v` of vertex `v`. -/
  depth : ℕ → ℕ
  /-- Representative reversed-string position `rep v` of vertex `v`. -/
  rep : ℕ → ℕ
  /-- CSR offset array `adjHead[0..V+1)`. -/
  adjHead : ℕ → ℕ
  /-- Strictly sorted outgoing edge label array `adjChar[0..prunedE)`. -/
  adjChar : ℕ → ℕ
  /-- Outgoing edge target array `adjDst[0..prunedE)`. -/
  adjDst : ℕ → ℕ

/-- Flat decoder extracting `DecodedDAWG` from the `outputList` of `dawgMainProg`. -/
@[expose] def decodeDawgOutput (out : List ℕ) : DecodedDAWG :=
  let V := out.getD 0 0
  let prunedE := out.getD 1 0
  { V := V
    prunedE := prunedE
    reach := fun v => out.getD (2 + v) 0
    parent := fun v => out.getD (2 + V + v) 0
    depth := fun v => out.getD (2 + 2 * V + v) 0
    rep := fun v => out.getD (2 + 3 * V + v) 0
    adjHead := fun v => out.getD (2 + 4 * V + v) 0
    adjChar := fun p => out.getD (3 + 5 * V + p) 0
    adjDst := fun p => out.getD (3 + 5 * V + prunedE + p) 0 }

/-- `G` is an edge-sorted graph isomorphic to `(dawgVertices S, dawgEdges S, dawgSuffixLinks S)`. -/
@[expose] def IsEdgeSortedDAWG {k : ℕ} (S : Fin k → List ℕ) (G : DecodedDAWG) : Prop :=
  ∃ φ : ℕ → Set (List ℕ),
    1 ≤ G.V ∧ G.adjHead 0 = 0 ∧
    (∀ v < G.V, G.adjHead v ≤ G.adjHead (v + 1)) ∧
    G.adjHead G.V = G.prunedE ∧
    G.reach 0 = 1 ∧
    (∀ v < G.V, G.reach v = 1 → φ v ∈ dawgVertices S) ∧
    (∀ u < G.V, ∀ v < G.V, G.reach u = 1 → G.reach v = 1 → φ u = φ v → u = v) ∧
    (∀ x ∈ dawgVertices S, ∃ v < G.V, G.reach v = 1 ∧ φ v = x) ∧
    (∀ u < G.V, G.reach u = 1 → ∀ b v,
      (∃ p, G.adjHead u ≤ p ∧ p < G.adjHead (u + 1) ∧ G.adjChar p = b ∧ G.adjDst p = v) ↔
        v < G.V ∧ G.reach v = 1 ∧ (φ u, b, φ v) ∈ dawgEdges S) ∧
    (∀ u < G.V, ∀ p₁ p₂, G.adjHead u ≤ p₁ → p₁ < p₂ → p₂ < G.adjHead (u + 1) →
      G.adjChar p₁ < G.adjChar p₂) ∧
    (∀ v, 0 < v → v < G.V → G.reach v = 1 →
      let p := G.parent v
      let a := (concatStrings S).reverse.getD (G.rep v + G.depth p) 0
      p < G.V ∧ G.reach p = 1 ∧ (φ v, a, φ p) ∈ dawgSuffixLinks S)

/-! ### Stage 1 helper: compute reversed end-marker positions (`computeSepRevPosProg`) -/

/-- Four-word descriptor for `computeSepRevPosProg`. -/
structure SepRevPosArgs where
  /-- Input string lengths array `lenBase[0..k)` base address. -/
  lenBase : ℕ
  /-- Output reversed end-marker positions `sepRevPosBase[0..k)` base address. -/
  sepRevPosBase : ℕ
  /-- Total concatenated length `n`. -/
  n : ℕ
  /-- Number of strings `k`. -/
  k : ℕ

/-- Faithful four-word encoding of `SepRevPosArgs`. -/
word_enc_structure encSepRevPosArgs : SepRevPosArgs where
  lenBase : wordWords, sepRevPosBase : wordWords, n : wordWords, k : wordWords

/-- Registered `WordEncoding` for `SepRevPosArgs`. -/
instance : WordEncoding SepRevPosArgs := ⟨4, encSepRevPosArgs⟩

end

private structure SepRevState where
  i : ℕ
  pref : ℕ

private word_enc_structure encSepRevState : SepRevState where
  i : wordWords, pref : wordWords

private instance : WordEncoding SepRevState := ⟨2, encSepRevState⟩

private def sepRevStep (x : SepRevPosArgs × SepRevState) : Memory.Prog SepRevState := do
  let len ← Memory.read (x.1.lenBase + x.2.i)
  let pref' := x.2.pref + len
  Memory.write (x.1.sepRevPosBase + x.2.i) (x.1.n - pref')
  pure ⟨x.2.i + 1, pref'⟩

private abbrev SepRevStepSafe (w : ℕ) (x : SepRevPosArgs × SepRevState)
    (s : Memory.State) : Prop :=
  let len := s.mem (x.1.lenBase + x.2.i)
  let pref' := x.2.pref + len
  Fits w (x.1.lenBase + x.2.i) ∧ Fits w pref' ∧ pref' ≤ x.1.n ∧
    Fits w (x.1.sepRevPosBase + x.2.i) ∧ Fits w (x.2.i + 1)

private theorem sepRevStep_realizes :
    Realizes .exact sepRevStep (appendWords encSepRevPosArgs encSepRevState) encSepRevState
      SepRevStepSafe (fun _ _ => 0) := by
  unfold sepRevStep
  realize
  all_goals
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

public section

/-- `O(k)` `Memory.Prog` computing `sepRevPos[j] = n - (stringOffset S j + (S j).length)` from
the stored string lengths `lenBase[0..k)`. -/
def computeSepRevPosProg (d : SepRevPosArgs) : Memory.Prog ℕ := do
  let st ← iterate sepRevStep d d.k ⟨0, 0⟩
  pure st.pref

/-- Safety precondition for `computeSepRevPosProg`. -/
def SepRevPosSafe (w : ℕ) (d : SepRevPosArgs) (s : Memory.State) : Prop :=
  iterationSafe sepRevStep SepRevStepSafe w d d.k ⟨0, 0⟩ s

/-- `realize` certificate for `computeSepRevPosProg` (`Realizes .exact`, zero local work). -/
theorem computeSepRevPosProg_realizes :
    Realizes .exact computeSepRevPosProg encSepRevPosArgs wordWords SepRevPosSafe
      (fun _ _ => 0) := by
  unfold computeSepRevPosProg
  realize [sepRevStep_realizes]
  exact h

/-- Complete specification of `computeSepRevPosProg`: computes exact reversed separator positions
in at most `2 * d.k` memory operations. -/
theorem computeSepRevPosProg_spec {w : ℕ} (d : SepRevPosArgs)
    {S : Fin d.k → List ℕ} {seps : Fin d.k → ℕ}
    (hsep : HasUniqueEndMarkers S seps) {s₀ : Memory.State}
    (hT_len : (concatStrings S).length = d.n)
    (hdisj : d.lenBase + d.k ≤ d.sepRevPosBase ∨ d.sepRevPosBase + d.k ≤ d.lenBase)
    (hlen_mem : ∀ j : Fin d.k, s₀.mem (d.lenBase + j.val) = (S j).length)
    (hfr_len : d.lenBase + d.k ≤ s₀.frontier)
    (hfr_sep : d.sepRevPosBase + d.k ≤ s₀.frontier)
    (hfit_len : Fits w (d.lenBase + d.k))
    (hfit_sep : Fits w (d.sepRevPosBase + d.k))
    (hfit_n : Fits w d.n) :
    let s' := (Memory.spec 0).clientState s₀ (computeSepRevPosProg d)
    SepRevPosSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (computeSepRevPosProg d)) ∧
      memoryCost (computeSepRevPosProg d) s₀ ≤ 2 * d.k ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.sepRevPosBase ≤ a ∧ a < d.sepRevPosBase + d.k) → s'.mem a = s₀.mem a) ∧
      (∀ j : Fin d.k, s'.mem (d.sepRevPosBase + j.val) < d.n ∧
        (concatStrings S).reverse.getD (s'.mem (d.sepRevPosBase + j.val)) 0 = seps j) := by
  have hoff_step : ∀ j : Fin d.k,
      stringOffset S j + (S j).length =
        (((List.finRange d.k).take (j.val + 1)).flatMap S).length := by
    intro j
    have hj : j.val < (List.finRange d.k).length := by simp
    rw [stringOffset_eq_length_take, List.take_succ_eq_append_getElem hj, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.getElem_finRange]
    simp
  obtain ⟨hsf, hv, hmc, hfr, hmod, _, _, _, _, hdone⟩ :=
    iterate_spec sepRevStep SepRevStepSafe w d 2 d.k
      (fun r st s => st.i = r ∧
        st.pref = (((List.finRange d.k).take r).flatMap S).length ∧
        s.frontier = s₀.frontier ∧
        (∀ a, ¬(d.sepRevPosBase ≤ a ∧ a < d.sepRevPosBase + d.k) → s.mem a = s₀.mem a) ∧
        (∀ j : Fin d.k, j.val < r →
          s.mem (d.sepRevPosBase + j.val) = d.n - (stringOffset S j + (S j).length)))
      (fun a => d.sepRevPosBase ≤ a ∧ a < d.sepRevPosBase + d.k)
      (fun r hr st s ⟨hi, hpr, hsfr, hframe, hprev⟩ => by
        let j : Fin d.k := ⟨r, hr⟩
        have hlen_r : s.mem (d.lenBase + st.i) = (S j).length := by
          rw [hi, hframe _ (by omega)]; exact hlen_mem j
        have hoff_j : st.pref = stringOffset S j := by
          rw [hpr, ← stringOffset_eq_length_take S j]
        have hpref'_eq : st.pref + (S j).length =
            (((List.finRange d.k).take (r + 1)).flatMap S).length := by
          rw [hoff_j]; exact hoff_step j
        have hpref'_le : st.pref + (S j).length ≤ d.n := by
          rw [hoff_j, ← hT_len]; exact stringOffset_add_length_le S j
        have hst : (Memory.spec 0).clientState s (sepRevStep (d, st)) =
            ⟨Function.update s.mem (d.sepRevPosBase + r) (d.n - (st.pref + (S j).length)),
              s.frontier⟩ := by
          unfold sepRevStep; dsimp only
          rw [clientState_bind_read, hlen_r, hi, clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s (sepRevStep (d, st)) =
            ⟨r + 1, st.pref + (S j).length⟩ := by
          unfold sepRevStep; dsimp only
          rw [clientResult_bind_read, hlen_r, hi, clientResult_bind_write, clientResult_pure]
        refine ⟨by dsimp only [SepRevStepSafe]; rw [hlen_r, hi]
                   exact ⟨hfit_len.of_le (by omega), hfit_n.of_le hpref'_le, hpref'_le,
                     hfit_sep.of_le (by omega), hfit_len.of_le (by omega)⟩,
          by unfold sepRevStep; dsimp only
             refine validHistory_read_bind (by omega) ?_; rw [hlen_r, hi]
             exact validHistory_write_bind (by omega) (hfit_n.of_le (by omega))
               (validHistory_pure w _ _),
          by unfold sepRevStep; dsimp only
             exact memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl,
          by rw [hst],
          fun a ha => by rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)],
          ⟨by rw [hres], by rw [hres]; exact hpref'_eq, by rw [hst]; exact hsfr,
            fun a ha => by
              rw [hst]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe a ha,
            fun j' hj' => by
              rw [hst]; dsimp only
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
              · rw [Function.update_of_ne (by omega)]; exact hprev j' hlt
              · have hj'eq : j' = j := Fin.ext heq
                subst hj'eq; rw [Function.update_self, hoff_j]⟩⟩)
      ⟨0, 0⟩ s₀ ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hst_all : (Memory.spec 0).clientState s₀ (computeSepRevPosProg d) =
      (Memory.spec 0).clientState s₀ (iterate sepRevStep d d.k ⟨0, 0⟩) := by
    unfold computeSepRevPosProg; rw [clientState_bind, clientState_pure]
  refine ⟨hsf,
    by unfold computeSepRevPosProg; exact validHistory_bind_step hv (validHistory_pure w _ _),
    by unfold computeSepRevPosProg; rw [memoryCost_bind', memoryCost_pure]; omega,
    by rw [hst_all]; exact hfr,
    fun a ha => by rw [hst_all]; exact hmod a ha,
    fun j => by
      rw [hst_all, hdone j j.isLt]
      obtain ⟨body, hSj⟩ := hsep.ends_with j
      have hlen_pos : 1 ≤ (S j).length := by rw [hSj]; simp
      have hoff_le : stringOffset S j + (S j).length ≤ d.n := by
        rw [← hT_len]; exact stringOffset_add_length_le S j
      have hpos_lt :
          d.n - (stringOffset S j + (S j).length) < (concatStrings S).reverse.length := by
        rw [List.length_reverse, hT_len]; omega
      refine ⟨by omega, ?_⟩
      rw [list_getD_eq_getElem_dp hpos_lt, List.getElem_reverse]
      have hidx : (concatStrings S).length - 1 - (d.n - (stringOffset S j + (S j).length)) =
          stringOffset S j + ((S j).length - 1) := by omega
      simp only [hidx]
      rw [getElem_concatStrings_at S j (by omega)]
      have hlast : (S j)[(S j).length - 1]'(by omega) = seps j := by
        simp [hSj]
      exact hlast⟩

end

/-! ### Stage 2 helper: serialize CSR DAWG to output buffer (`dawgSerializeProg`) -/

private structure DAWGSerArgs where
  arenaBase : ℕ
  outBase : ℕ
  n : ℕ
  V : ℕ
  prunedE : ℕ

private word_enc_structure encDAWGSerArgs : DAWGSerArgs where
  arenaBase : wordWords, outBase : wordWords, n : wordWords, V : wordWords, prunedE : wordWords

private instance : WordEncoding DAWGSerArgs := ⟨5, encDAWGSerArgs⟩

private def dawgSerializeProg (d : DAWGSerArgs) : Memory.Prog ℕ := do
  let b := d.arenaBase
  let n := d.n
  let V := d.V
  let E := d.prunedE
  let o := d.outBase
  let outLen := 3 + 5 * V + 2 * E
  Memory.write o outLen
  Memory.write (o + 1) V
  Memory.write (o + 2) E
  let _ ← copyProg ⟨b + 40 * n + 2, o + 3, V⟩
  let _ ← copyProg ⟨b + 7 * n, o + 3 + V, V⟩
  let _ ← copyProg ⟨b + 5 * n, o + 3 + 2 * V, V⟩
  let _ ← copyProg ⟨b + 13 * n, o + 3 + 3 * V, V⟩
  let _ ← copyProg ⟨b + 32 * n, o + 3 + 4 * V, V + 1⟩
  let _ ← copyProg ⟨b + 34 * n + 2, o + 4 + 5 * V, E⟩
  let _ ← copyProg ⟨b + 37 * n + 2, o + 4 + 5 * V + E, E⟩
  pure o

private def DAWGSerSafe (w : ℕ) (d : DAWGSerArgs) (s₀ : Memory.State) : Prop :=
  let b := d.arenaBase
  let n := d.n
  let V := d.V
  let E := d.prunedE
  let o := d.outBase
  let outLen := 3 + 5 * V + 2 * E
  let m0 := Function.update (Function.update (Function.update s₀.mem o outLen) (o + 1) V) (o + 2) E
  let s0 : Memory.State := ⟨m0, s₀.frontier⟩
  let s1 := (Memory.spec 0).clientState s0 (copyProg ⟨b + 40 * n + 2, o + 3, V⟩)
  let s2 := (Memory.spec 0).clientState s1 (copyProg ⟨b + 7 * n, o + 3 + V, V⟩)
  let s3 := (Memory.spec 0).clientState s2 (copyProg ⟨b + 5 * n, o + 3 + 2 * V, V⟩)
  let s4 := (Memory.spec 0).clientState s3 (copyProg ⟨b + 13 * n, o + 3 + 3 * V, V⟩)
  let s5 := (Memory.spec 0).clientState s4 (copyProg ⟨b + 32 * n, o + 3 + 4 * V, V + 1⟩)
  let s6 := (Memory.spec 0).clientState s5 (copyProg ⟨b + 34 * n + 2, o + 4 + 5 * V, E⟩)
  1 ≤ n ∧ Fits w (b + dawgArenaSize n) ∧ Fits w (o + 4 + 5 * V + 2 * E) ∧
    CopySafe w ⟨b + 40 * n + 2, o + 3, V⟩ s0 ∧
    CopySafe w ⟨b + 7 * n, o + 3 + V, V⟩ s1 ∧
    CopySafe w ⟨b + 5 * n, o + 3 + 2 * V, V⟩ s2 ∧
    CopySafe w ⟨b + 13 * n, o + 3 + 3 * V, V⟩ s3 ∧
    CopySafe w ⟨b + 32 * n, o + 3 + 4 * V, V + 1⟩ s4 ∧
    CopySafe w ⟨b + 34 * n + 2, o + 4 + 5 * V, E⟩ s5 ∧
    CopySafe w ⟨b + 37 * n + 2, o + 4 + 5 * V + E, E⟩ s6

private theorem dawgSerializeProg_realizes :
    Realizes .exact dawgSerializeProg encDAWGSerArgs wordWords DAWGSerSafe (fun _ _ => 0) := by
  unfold dawgSerializeProg
  realize [copyProg_realizes]
  all_goals
    rcases h with ⟨hn, hfa, hfo, h1, h2, h3, h4, h5, h6, h7⟩
    rw [dawgArenaSize_val] at hfa
    first
      | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
      | exact hfa.of_le (by omega) | exact hfo.of_le (by omega)

private theorem dawgSerializeProg_spec {w : ℕ} (d : DAWGSerArgs) {s₀ : Memory.State}
    (hn : 1 ≤ d.n) (hV_le : d.V ≤ 2 * d.n) (hE_le : d.prunedE ≤ 3 * d.n)
    (hdisj : d.arenaBase + dawgArenaSize d.n ≤ d.outBase)
    (hfr_out : d.outBase + (4 + 5 * d.V + 2 * d.prunedE) ≤ s₀.frontier)
    (hfit_out : Fits w (d.outBase + (4 + 5 * d.V + 2 * d.prunedE)))
    (hfit_ar : Fits w (d.arenaBase + dawgArenaSize d.n))
    (hfit_reach : ∀ v < d.V, Fits w (s₀.mem (d.arenaBase + 40 * d.n + 2 + v)))
    (hfit_par : ∀ v < d.V, Fits w (s₀.mem (d.arenaBase + 7 * d.n + v)))
    (hfit_dep : ∀ v < d.V, Fits w (s₀.mem (d.arenaBase + 5 * d.n + v)))
    (hfit_rep : ∀ v < d.V, Fits w (s₀.mem (d.arenaBase + 13 * d.n + v)))
    (hfit_ah : ∀ v ≤ d.V, Fits w (s₀.mem (d.arenaBase + 32 * d.n + v)))
    (hfit_ac : ∀ p < d.prunedE, Fits w (s₀.mem (d.arenaBase + 34 * d.n + 2 + p)))
    (hfit_ad : ∀ p < d.prunedE, Fits w (s₀.mem (d.arenaBase + 37 * d.n + 2 + p))) :
    let s' := (Memory.spec 0).clientState s₀ (dawgSerializeProg d)
    let res := (Memory.spec 0).clientResult s₀ (dawgSerializeProg d)
    let outLen := 3 + 5 * d.V + 2 * d.prunedE
    DAWGSerSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (dawgSerializeProg d)) ∧
      memoryCost (dawgSerializeProg d) s₀ ≤ 10 * d.V + 4 * d.prunedE + 5 ∧
      s'.frontier = s₀.frontier ∧ res = d.outBase ∧
      s'.mem d.outBase = outLen ∧
      s'.mem (d.outBase + 1) = d.V ∧
      s'.mem (d.outBase + 2) = d.prunedE ∧
      (∀ v < d.V, s'.mem (d.outBase + 3 + v) = s₀.mem (d.arenaBase + 40 * d.n + 2 + v)) ∧
      (∀ v < d.V, s'.mem (d.outBase + 3 + d.V + v) = s₀.mem (d.arenaBase + 7 * d.n + v)) ∧
      (∀ v < d.V, s'.mem (d.outBase + 3 + 2 * d.V + v) = s₀.mem (d.arenaBase + 5 * d.n + v)) ∧
      (∀ v < d.V, s'.mem (d.outBase + 3 + 3 * d.V + v) = s₀.mem (d.arenaBase + 13 * d.n + v)) ∧
      (∀ v ≤ d.V, s'.mem (d.outBase + 3 + 4 * d.V + v) = s₀.mem (d.arenaBase + 32 * d.n + v)) ∧
      (∀ p < d.prunedE, s'.mem (d.outBase + 4 + 5 * d.V + p) =
        s₀.mem (d.arenaBase + 34 * d.n + 2 + p)) ∧
      (∀ p < d.prunedE, s'.mem (d.outBase + 4 + 5 * d.V + d.prunedE + p) =
        s₀.mem (d.arenaBase + 37 * d.n + 2 + p)) := by
  set b := d.arenaBase; set n := d.n; set V := d.V; set E := d.prunedE; set o := d.outBase
  set outLen := 3 + 5 * V + 2 * E
  rw [dawgArenaSize_val] at hdisj
  have hfa : ∀ m ≤ b + (69 * n + 10), Fits w m := fun _ h => hfit_ar.of_le h
  have hfo : ∀ m ≤ o + (4 + 5 * V + 2 * E), Fits w m := fun _ h => hfit_out.of_le h
  let m0 := Function.update (Function.update (Function.update s₀.mem o outLen) (o + 1) V) (o + 2) E
  let s0 : Memory.State := ⟨m0, s₀.frontier⟩
  have hm0_ar : ∀ a < o, m0 a = s₀.mem a := fun a ha => by
    dsimp only [m0]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  -- 7 disjoint copies
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hcp1⟩ :=
    copyProg_spec (w := w) (src := b + 40 * n + 2) (dst := o + 3) (len := V) (s₀ := s0)
      (by omega) (by dsimp only [s0]; omega) (by dsimp only [s0]; omega)
      (hfa _ (by omega)) (hfo _ (by omega))
      (fun v hv => by dsimp only [s0]; rw [hm0_ar _ (by omega)]; exact hfit_reach v hv)
  set s1 := (Memory.spec 0).clientState s0 (copyProg ⟨b + 40 * n + 2, o + 3, V⟩) with hs1_def
  change s1.frontier = s0.frontier at hfr1
  have hs1_ar : ∀ a < o, s1.mem a = s₀.mem a := fun a ha =>
    (hmod1 a (by omega)).trans (hm0_ar a ha)
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, hcp2⟩ :=
    copyProg_spec (w := w) (src := b + 7 * n) (dst := o + 3 + V) (len := V) (s₀ := s1)
      (by omega) (by rw [hfr1]; dsimp only [s0]; omega) (by rw [hfr1]; dsimp only [s0]; omega)
      (hfa _ (by omega)) (hfo _ (by omega))
      (fun v hv => by rw [hs1_ar _ (by omega)]; exact hfit_par v hv)
  set s2 := (Memory.spec 0).clientState s1 (copyProg ⟨b + 7 * n, o + 3 + V, V⟩) with hs2_def
  change s2.frontier = s1.frontier at hfr2
  have hs2_ar : ∀ a < o, s2.mem a = s₀.mem a := fun a ha =>
    (hmod2 a (by omega)).trans (hs1_ar a ha)
  obtain ⟨hsf3, hv3, hmc3, hfr3, hmod3, hcp3⟩ :=
    copyProg_spec (w := w) (src := b + 5 * n) (dst := o + 3 + 2 * V) (len := V) (s₀ := s2)
      (by omega) (by rw [hfr2, hfr1]; dsimp only [s0]; omega)
      (by rw [hfr2, hfr1]; dsimp only [s0]; omega)
      (hfa _ (by omega)) (hfo _ (by omega))
      (fun v hv => by rw [hs2_ar _ (by omega)]; exact hfit_dep v hv)
  set s3 := (Memory.spec 0).clientState s2 (copyProg ⟨b + 5 * n, o + 3 + 2 * V, V⟩) with hs3_def
  change s3.frontier = s2.frontier at hfr3
  have hs3_ar : ∀ a < o, s3.mem a = s₀.mem a := fun a ha =>
    (hmod3 a (by omega)).trans (hs2_ar a ha)
  obtain ⟨hsf4, hv4, hmc4, hfr4, hmod4, hcp4⟩ :=
    copyProg_spec (w := w) (src := b + 13 * n) (dst := o + 3 + 3 * V) (len := V) (s₀ := s3)
      (by omega) (by rw [hfr3, hfr2, hfr1]; dsimp only [s0]; omega)
      (by rw [hfr3, hfr2, hfr1]; dsimp only [s0]; omega)
      (hfa _ (by omega)) (hfo _ (by omega))
      (fun v hv => by rw [hs3_ar _ (by omega)]; exact hfit_rep v hv)
  set s4 := (Memory.spec 0).clientState s3 (copyProg ⟨b + 13 * n, o + 3 + 3 * V, V⟩) with hs4_def
  change s4.frontier = s3.frontier at hfr4
  have hs4_ar : ∀ a < o, s4.mem a = s₀.mem a := fun a ha =>
    (hmod4 a (by omega)).trans (hs3_ar a ha)
  obtain ⟨hsf5, hv5, hmc5, hfr5, hmod5, hcp5⟩ :=
    copyProg_spec (w := w) (src := b + 32 * n) (dst := o + 3 + 4 * V) (len := V + 1) (s₀ := s4)
      (by omega) (by rw [hfr4, hfr3, hfr2, hfr1]; dsimp only [s0]; omega)
      (by rw [hfr4, hfr3, hfr2, hfr1]; dsimp only [s0]; omega)
      (hfa _ (by omega)) (hfo _ (by omega))
      (fun v hv => by rw [hs4_ar _ (by omega)]; exact hfit_ah v (by omega))
  set s5 := (Memory.spec 0).clientState s4 (copyProg ⟨b + 32 * n, o + 3 + 4 * V, V + 1⟩)
    with hs5_def
  change s5.frontier = s4.frontier at hfr5
  have hs5_ar : ∀ a < o, s5.mem a = s₀.mem a := fun a ha =>
    (hmod5 a (by omega)).trans (hs4_ar a ha)
  obtain ⟨hsf6, hv6, hmc6, hfr6, hmod6, hcp6⟩ :=
    copyProg_spec (w := w) (src := b + 34 * n + 2) (dst := o + 4 + 5 * V) (len := E) (s₀ := s5)
      (by omega) (by rw [hfr5, hfr4, hfr3, hfr2, hfr1]; dsimp only [s0]; omega)
      (by rw [hfr5, hfr4, hfr3, hfr2, hfr1]; dsimp only [s0]; omega)
      (hfa _ (by omega)) (hfo _ (by omega))
      (fun p hp => by rw [hs5_ar _ (by omega)]; exact hfit_ac p hp)
  set s6 := (Memory.spec 0).clientState s5 (copyProg ⟨b + 34 * n + 2, o + 4 + 5 * V, E⟩)
    with hs6_def
  change s6.frontier = s5.frontier at hfr6
  have hs6_ar : ∀ a < o, s6.mem a = s₀.mem a := fun a ha =>
    (hmod6 a (by omega)).trans (hs5_ar a ha)
  obtain ⟨hsf7, hv7, hmc7, hfr7, hmod7, hcp7⟩ :=
    copyProg_spec (w := w) (src := b + 37 * n + 2) (dst := o + 4 + 5 * V + E) (len := E) (s₀ := s6)
      (by omega) (by rw [hfr6, hfr5, hfr4, hfr3, hfr2, hfr1]; dsimp only [s0]; omega)
      (by rw [hfr6, hfr5, hfr4, hfr3, hfr2, hfr1]; dsimp only [s0]; omega)
      (hfa _ (by omega)) (hfo _ (by omega))
      (fun p hp => by rw [hs6_ar _ (by omega)]; exact hfit_ad p hp)
  set s7 := (Memory.spec 0).clientState s6 (copyProg ⟨b + 37 * n + 2, o + 4 + 5 * V + E, E⟩)
    with hs7_def
  change s7.frontier = s6.frontier at hfr7
  have hst_all : (Memory.spec 0).clientState s₀ (dawgSerializeProg d) = s7 := by
    unfold dawgSerializeProg
    rw [clientState_bind_write, clientState_bind_write, clientState_bind_write]
    change (Memory.spec 0).clientState s0 _ = s7
    rw [clientState_bind, ← hs1_def, clientState_bind, ← hs2_def, clientState_bind, ← hs3_def,
      clientState_bind, ← hs4_def, clientState_bind, ← hs5_def, clientState_bind, ← hs6_def,
      clientState_bind, ← hs7_def, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (dawgSerializeProg d) = o := by
    unfold dawgSerializeProg
    rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write]
    change (Memory.spec 0).clientResult s0 _ = o
    rw [clientResult_bind, ← hs1_def, clientResult_bind, ← hs2_def, clientResult_bind, ← hs3_def,
      clientResult_bind, ← hs4_def, clientResult_bind, ← hs5_def, clientResult_bind, ← hs6_def,
      clientResult_bind, ← hs7_def, clientResult_pure]
  have hsf_all : DAWGSerSafe w d s₀ := by
    unfold DAWGSerSafe; dsimp only
    rw [← hs1_def, ← hs2_def, ← hs3_def, ← hs4_def, ← hs5_def, ← hs6_def]
    exact ⟨hn, hfit_ar, hfo _ (by omega), hsf1, hsf2, hsf3, hsf4, hsf5, hsf6, hsf7⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (dawgSerializeProg d)) := by
    unfold dawgSerializeProg
    refine validHistory_write_bind (by omega) (hfo _ (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfo _ (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfo _ (by omega)) ?_
    change (Memory.spec w).ValidHistory s0 ((Memory.spec w).clientHistory s0 _)
    refine validHistory_bind_step hv1 ?_; rw [← hs1_def]
    refine validHistory_bind_step hv2 ?_; rw [← hs2_def]
    refine validHistory_bind_step hv3 ?_; rw [← hs3_def]
    refine validHistory_bind_step hv4 ?_; rw [← hs4_def]
    refine validHistory_bind_step hv5 ?_; rw [← hs5_def]
    refine validHistory_bind_step hv6 ?_; rw [← hs6_def]
    exact validHistory_bind_step hv7 (validHistory_pure w _ _)
  have hmc_all : memoryCost (dawgSerializeProg d) s₀ ≤ 10 * V + 4 * E + 5 := by
    unfold dawgSerializeProg
    rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write]
    change 1 + (1 + (1 + memoryCost _ s0)) ≤ 10 * V + 4 * E + 5
    rw [memoryCost_bind', ← hs1_def, memoryCost_bind', ← hs2_def, memoryCost_bind', ← hs3_def,
      memoryCost_bind', ← hs4_def, memoryCost_bind', ← hs5_def, memoryCost_bind', ← hs6_def,
      memoryCost_bind', ← hs7_def, memoryCost_pure]
    dsimp only [b, n, V, E, o] at hmc1 hmc2 hmc3 hmc4 hmc5 hmc6 hmc7 ⊢
    omega
  have hs7_hdr : ∀ a < o + 3, s7.mem a = m0 a := fun a ha =>
    (hmod7 a (by omega)).trans ((hmod6 a (by omega)).trans ((hmod5 a (by omega)).trans
      ((hmod4 a (by omega)).trans ((hmod3 a (by omega)).trans ((hmod2 a (by omega)).trans
        (hmod1 a (by omega)))))))
  refine ⟨hsf_all, hv_all, hmc_all,
    by rw [hst_all]; exact hfr7.trans (hfr6.trans (hfr5.trans (hfr4.trans
      (hfr3.trans (hfr2.trans hfr1))))),
    hres_all,
    by rw [hst_all, hs7_hdr o (by omega)]; dsimp only [m0]
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_self],
    by rw [hst_all, hs7_hdr (o + 1) (by omega)]; dsimp only [m0]
       rw [Function.update_of_ne (by omega), Function.update_self],
    by rw [hst_all, hs7_hdr (o + 2) (by omega)]; dsimp only [m0]; rw [Function.update_self],
    fun v hv => by
      rw [hst_all, hmod7 _ (by omega), hmod6 _ (by omega), hmod5 _ (by omega),
        hmod4 _ (by omega), hmod3 _ (by omega), hmod2 _ (by omega), hcp1 v hv]
      exact hm0_ar _ (by omega),
    fun v hv => by
      rw [hst_all, hmod7 _ (by omega), hmod6 _ (by omega), hmod5 _ (by omega),
        hmod4 _ (by omega), hmod3 _ (by omega), hcp2 v hv]
      exact hs1_ar _ (by omega),
    fun v hv => by
      rw [hst_all, hmod7 _ (by omega), hmod6 _ (by omega), hmod5 _ (by omega),
        hmod4 _ (by omega), hcp3 v hv]
      exact hs2_ar _ (by omega),
    fun v hv => by
      rw [hst_all, hmod7 _ (by omega), hmod6 _ (by omega), hmod5 _ (by omega), hcp4 v hv]
      exact hs3_ar _ (by omega),
    fun v hv => by
      rw [hst_all, hmod7 _ (by omega), hmod6 _ (by omega), hcp5 v (by omega)]
      exact hs4_ar _ (by omega),
    fun p hp => by
      rw [hst_all, hmod7 _ (by omega), hcp6 p hp]
      exact hs5_ar _ (by omega),
    fun p hp => by
      rw [hst_all, hcp7 p hp]
      exact hs6_ar _ (by omega)⟩

/-! ### Top-level Word-RAM program (`dawgMainProg`) and Theorem 1 -/

public section

/-- Top-level Word-RAM `Memory.Prog` for Theorem 1 (`theo:dawg_construction`): reads
`encodeStringFamily S` from initial memory, allocates `O(n)` arena and output space via
`Memory.allocDirty`, builds the edge-sorted `DAWG(𝒮)` via `dawgCoreProg`, and returns the address
of the length-prefixed CSR output list. -/
def dawgMainProg (_ : Unit) : Memory.Prog ℕ := do
  let totalWords ← Memory.read 0
  let k ← Memory.read 1
  let n := totalWords - (1 + k)
  let sepRevPosBase ← Memory.allocDirty k
  let arenaBase ← Memory.allocDirty (69 * n + 10)
  let _ ← computeSepRevPosProg ⟨2, sepRevPosBase, n, k⟩
  let out ← dawgCoreProg ⟨2 + k, sepRevPosBase, arenaBase, n, k⟩
  let outLen := 3 + 5 * out.V + 2 * out.prunedE
  let outPtr ← Memory.allocDirty (1 + outLen)
  let _ ← dawgSerializeProg ⟨arenaBase, outPtr, n, out.V, out.prunedE⟩
  pure outPtr

/-- Safety precondition for `dawgMainProg`. -/
def DAWGMainSafe (w : ℕ) (_ : Unit) (s₀ : Memory.State) : Prop :=
  let totalWords := s₀.mem 0
  let k := s₀.mem 1
  let n := totalWords - (1 + k)
  let sepRevPosBase := s₀.frontier
  let s₁ : Memory.State := ⟨s₀.mem, sepRevPosBase + k⟩
  let arenaBase := s₁.frontier
  let s₂ : Memory.State := ⟨s₀.mem, arenaBase + (69 * n + 10)⟩
  let s₃ := (Memory.spec 0).clientState s₂ (computeSepRevPosProg ⟨2, sepRevPosBase, n, k⟩)
  let s₄ := (Memory.spec 0).clientState s₃ (dawgCoreProg ⟨2 + k, sepRevPosBase, arenaBase, n, k⟩)
  let out := (Memory.spec 0).clientResult s₃ (dawgCoreProg ⟨2 + k, sepRevPosBase, arenaBase, n, k⟩)
  let outLen := 3 + 5 * out.V + 2 * out.prunedE
  let outPtr := s₄.frontier
  let s₅ : Memory.State := ⟨s₄.mem, outPtr + (1 + outLen)⟩
  Fits w 1 ∧ Fits w (1 + k) ∧ 1 + k ≤ totalWords ∧ 1 ≤ n ∧ Fits w (69 * n + 10) ∧
    Fits w (2 + k) ∧ Fits w (1 + outLen) ∧
    SepRevPosSafe w ⟨2, sepRevPosBase, n, k⟩ s₂ ∧
    DAWGCoreSafe w ⟨2 + k, sepRevPosBase, arenaBase, n, k⟩ s₃ ∧
    DAWGSerSafe w ⟨arenaBase, outPtr, n, out.V, out.prunedE⟩ s₅

/-- `realize` certificate for `dawgMainProg` (`Realizes .exact`, zero local work). -/
theorem dawgMainProg_realizes :
    Realizes .exact dawgMainProg unitWords wordWords DAWGMainSafe (fun _ _ => 0) := by
  unfold dawgMainProg
  realize [computeSepRevPosProg_realizes, dawgCoreProg_realizes, dawgSerializeProg_realizes]
  all_goals
    rcases h with ⟨h1, h2, h3, hn1, h4, h5, h6, h7, h8, h9⟩
    first
      | exact h1 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9
      | exact h4.of_le (by omega)

end

private theorem lcpTreePop_rep0 {r h lp : ℕ} {st : LCPTreeState}
    (hsz : 0 < st.rep.size) (h0 : st.rep.getD 0 0 = 0) :
    0 < (lcpTreePop r h lp st).1.rep.size ∧ (lcpTreePop r h lp st).1.rep.getD 0 0 = 0 := by
  cases hstk : st.stack with
  | nil => rw [lcpTreePop_of_nil hstk]; exact ⟨hsz, h0⟩
  | cons u rest =>
    rw [lcpTreePop_of_cons hstk]
    by_cases hc : h < st.depth.getD u 0
    · rw [ite_eq_left hc]
      exact lcpTreePop_rep0 (st := { st with rb := st.rb.setIfInBounds u (r - 1), stack := rest })
        hsz h0
    · rw [ite_eq_right hc]; exact ⟨hsz, h0⟩
termination_by st.stack.length
decreasing_by simp [hstk]

private theorem array_push_getD_zero {a : Array ℕ} {x : ℕ} (hsz : 0 < a.size)
    (h0 : a.getD 0 0 = 0) : (a.push x).getD 0 0 = 0 := by
  rcases a with ⟨l⟩
  cases l with
  | nil => simp at hsz
  | cons y ys => simpa [Array.getD] using h0

private theorem lcpTreeFlush_rep0 {n : ℕ} {st : LCPTreeState}
    (hsz : 0 < st.rep.size) (h0 : st.rep.getD 0 0 = 0) :
    (lcpTreeFlush n st).rep.getD 0 0 = 0 := by
  cases hstk : st.stack with
  | nil => rw [lcpTreeFlush_of_nil hstk]; exact h0
  | cons u rest => rw [lcpTreeFlush_of_cons hstk]; exact lcpTreeFlush_rep0 hsz h0
termination_by st.stack.length
decreasing_by simp [hstk]

private theorem buildLCPTree_rep_zero (n : ℕ) (sa lcp : List ℕ) :
    (buildLCPTree n sa lcp).rep.getD 0 0 = 0 := by
  by_cases hn : n = 0
  · subst hn; rfl
  · rw [buildLCPTree_of_ne_zero hn]
    have hpref : ∀ m, 0 < (lcpTreePrefix n sa lcp m).rep.size ∧
        (lcpTreePrefix n sa lcp m).rep.getD 0 0 = 0 := by
      intro m; induction m with
      | zero => exact ⟨by simp [lcpTreePrefix_zero, lcpTreeInit_rep], rfl⟩
      | succ m ih =>
        rw [lcpTreePrefix_succ, lcpTreeStep_eq, lcpTreePushLeaf_rep, lcpTreePopAndInternal_eq]
        dsimp only
        obtain ⟨hsz1, h01⟩ := lcpTreePop_rep0 ih.1 ih.2
        split_ifs
        · exact ⟨by simp, array_push_getD_zero (by simp) (array_push_getD_zero hsz1 h01)⟩
        · exact ⟨by simp, array_push_getD_zero hsz1 h01⟩
    exact lcpTreeFlush_rep0 (hpref n).1 (hpref n).2

private theorem dawgMainProg_isEdgeSorted {k n V prE arenaBase : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hsep : HasUniqueEndMarkers S seps)
    (hT_len : (concatStrings S).length = n)
    {t : LCPTree}
    (ht_def : t = buildLCPTree n (suffixArray (concatStrings S).reverse)
      (lcpArray (concatStrings S).reverse (suffixArray (concatStrings S).reverse)))
    {pruned : List (ℕ × ℕ × ℕ)}
    (hpr_def : pruned = prunedDawgEdges (concatStrings S).reverse t seps
      (rawDawgEdges (concatStrings S).reverse (suffixArray (concatStrings S).reverse) t))
    (G : DecodedDAWG) {s₄ : Memory.State}
    (hV2 : V = t.numNodes) (hprE2 : s₄.mem (arenaBase + 32 * n + V) = prE)
    (hah0_2 : s₄.mem (arenaBase + 32 * n + 0) = 0)
    (hah_mono_2 : ∀ v < t.numNodes,
      s₄.mem (arenaBase + 32 * n + v) ≤ s₄.mem (arenaBase + 32 * n + (v + 1)))
    (hadj_fwd_2 : ∀ u < t.numNodes, ∀ p,
      s₄.mem (arenaBase + 32 * n + u) ≤ p → p < s₄.mem (arenaBase + 32 * n + (u + 1)) →
        (u, s₄.mem (arenaBase + 34 * n + 2 + p), s₄.mem (arenaBase + 37 * n + 2 + p)) ∈ pruned ∧
        s₄.mem (arenaBase + 37 * n + 2 + p) < t.numNodes)
    (hadj_bwd_2 : ∀ u < t.numNodes, ∀ b v, (u, b, v) ∈ pruned →
      ∃ p, s₄.mem (arenaBase + 32 * n + u) ≤ p ∧ p < s₄.mem (arenaBase + 32 * n + (u + 1)) ∧
        s₄.mem (arenaBase + 34 * n + 2 + p) = b ∧ s₄.mem (arenaBase + 37 * n + 2 + p) = v)
    (hadj_sort_2 : ∀ u < t.numNodes, ∀ p₁ p₂,
      s₄.mem (arenaBase + 32 * n + u) ≤ p₁ → p₁ < p₂ →
        p₂ < s₄.mem (arenaBase + 32 * n + (u + 1)) →
        s₄.mem (arenaBase + 34 * n + 2 + p₁) < s₄.mem (arenaBase + 34 * n + 2 + p₂))
    (hreach2 : ∀ v < t.numNodes,
      (s₄.mem (arenaBase + 40 * n + 2 + v) = 1 ↔
        dawgReachable (concatStrings S).reverse t seps
          (rawDawgEdges (concatStrings S).reverse (suffixArray (concatStrings S).reverse) t) v) ∧
      (s₄.mem (arenaBase + 40 * n + 2 + v) = 0 ∨ s₄.mem (arenaBase + 40 * n + 2 + v) = 1))
    (hV_pos : 1 ≤ t.numNodes)
    (hG_V : G.V = t.numNodes) (hG_E : G.prunedE = prE)
    (hG_reach : ∀ v < t.numNodes, G.reach v = s₄.mem (arenaBase + 40 * n + 2 + v))
    (hG_par : ∀ v < t.numNodes, G.parent v = t.parent.getD v 0)
    (hG_dep : ∀ v < t.numNodes, G.depth v = t.depth.getD v 0)
    (hG_rep : ∀ v < t.numNodes, G.rep v = t.rep.getD v 0)
    (hG_ah : ∀ v ≤ t.numNodes, G.adjHead v = s₄.mem (arenaBase + 32 * n + v))
    (hG_ac : ∀ p < prE, G.adjChar p = s₄.mem (arenaBase + 34 * n + 2 + p))
    (hG_ad : ∀ p < prE, G.adjDst p = s₄.mem (arenaBase + 37 * n + 2 + p)) :
    IsEdgeSortedDAWG S G := by
  have hiso := spine_pruning_isomorphism hsep (isSuffixArray_suffixArray (concatStrings S).reverse)
  dsimp only at hiso; rw [hT_len, ← ht_def, ← hpr_def] at hiso
  obtain ⟨_, hiso_v, hiso_inj, hiso_surj, hiso_edge, hiso_sl, _⟩ := hiso
  have hah_le_E : ∀ u < t.numNodes, s₄.mem (arenaBase + 32 * n + (u + 1)) ≤ prE := by
    intro u hu
    have aux : ∀ j, (u + 1) + j ≤ t.numNodes →
        s₄.mem (arenaBase + 32 * n + (u + 1)) ≤ s₄.mem (arenaBase + 32 * n + ((u + 1) + j)) := by
      intro j; induction j with
      | zero => intro _; exact le_rfl
      | succ j ih =>
        intro hle'; exact le_trans (ih (by omega)) (hah_mono_2 ((u + 1) + j) (by omega))
    have h1 := aux (t.numNodes - (u + 1)) (by omega)
    rw [Nat.add_sub_of_le (by omega), ← hV2, hprE2] at h1; exact h1
  refine ⟨fun v => familyNodeClass S t v,
    by rw [hG_V]; exact hV_pos,
    by rw [hG_ah 0 (Nat.zero_le _)]; exact hah0_2,
    fun v hv => by
      rw [hG_V] at hv; rw [hG_ah v (by omega), hG_ah (v + 1) (by omega)]; exact hah_mono_2 v hv,
    by rw [hG_V, hG_E, hG_ah t.numNodes le_rfl, ← hV2, hprE2],
    by rw [hG_reach 0 hV_pos]; exact (hreach2 0 hV_pos).1.mpr ⟨[], .nil 0⟩,
    fun v hv hrv => by
      rw [hG_V] at hv; rw [hG_reach v hv] at hrv
      exact (hiso_v v ((hreach2 v hv).1.mp hrv)).2.2,
    fun u hu v hv hru hrv heq => by
      rw [hG_V] at hu hv; rw [hG_reach u hu] at hru; rw [hG_reach v hv] at hrv
      exact hiso_inj u v ((hreach2 u hu).1.mp hru) ((hreach2 v hv).1.mp hrv) heq,
    fun x hx => by
      obtain ⟨v, hrv, hvx⟩ := hiso_surj x hx
      have hv_lt := (hiso_v v hrv).1
      exact ⟨v, by rw [hG_V]; exact hv_lt,
        by rw [hG_reach v hv_lt]; exact (hreach2 v hv_lt).1.mpr hrv, hvx⟩,
    fun u hu hru b v => by
      rw [hG_V] at hu ⊢; rw [hG_reach u hu] at hru
      have hru' := (hreach2 u hu).1.mp hru
      rw [hG_ah u (by omega), hG_ah (u + 1) (by omega)]
      constructor
      · rintro ⟨p, hp1, hp2, hpc, hpd⟩
        have hpE : p < prE := lt_of_lt_of_le hp2 (hah_le_E u hu)
        rw [hG_ac p hpE] at hpc; rw [hG_ad p hpE] at hpd
        obtain ⟨he_pr, hv_lt⟩ := hadj_fwd_2 u hu p hp1 hp2
        rw [hpc, hpd] at he_pr; rw [hpd] at hv_lt
        obtain ⟨hrv', hedge⟩ := (hiso_edge u b v hru').mp he_pr
        exact ⟨hv_lt, by rw [hG_reach v hv_lt]; exact (hreach2 v hv_lt).1.mpr hrv', hedge⟩
      · rintro ⟨hv_lt, hrv, hedge⟩
        rw [hG_reach v hv_lt] at hrv
        have he_pr := (hiso_edge u b v hru').mpr ⟨(hreach2 v hv_lt).1.mp hrv, hedge⟩
        obtain ⟨p, hp1, hp2, hpc, hpd⟩ := hadj_bwd_2 u hu b v he_pr
        have hpE : p < prE := lt_of_lt_of_le hp2 (hah_le_E u hu)
        exact ⟨p, hp1, hp2, by rw [hG_ac p hpE]; exact hpc, by rw [hG_ad p hpE]; exact hpd⟩,
    fun u hu p₁ p₂ hp1 h12 hp2 => by
      rw [hG_V] at hu
      rw [hG_ah u (by omega)] at hp1; rw [hG_ah (u + 1) (by omega)] at hp2
      have hp2E : p₂ < prE := lt_of_lt_of_le hp2 (hah_le_E u hu)
      have hp1E : p₁ < prE := lt_trans h12 hp2E
      rw [hG_ac p₁ hp1E, hG_ac p₂ hp2E]; exact hadj_sort_2 u hu p₁ p₂ hp1 h12 hp2,
    fun v hv0 hv hrv => by
      rw [hG_V] at hv ⊢; rw [hG_reach v hv] at hrv
      have hrv' := (hreach2 v hv).1.mp hrv
      obtain ⟨hrp', hsl⟩ := hiso_sl v hv0 hrv'
      have hp_lt := (hiso_v _ hrp').1
      dsimp only
      rw [hG_par v hv, hG_rep v hv, hG_dep _ hp_lt, hG_reach _ hp_lt]
      exact ⟨hp_lt, (hreach2 _ hp_lt).1.mpr hrp', hsl⟩⟩

private theorem dawgMainProg_decode_isEdgeSorted {k n V prE arenaBase outPtr : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hsep : HasUniqueEndMarkers S seps)
    (hT_len : (concatStrings S).length = n)
    {t : LCPTree}
    (ht_def : t = buildLCPTree n (suffixArray (concatStrings S).reverse)
      (lcpArray (concatStrings S).reverse (suffixArray (concatStrings S).reverse)))
    {pruned : List (ℕ × ℕ × ℕ)}
    (hpr_def : pruned = prunedDawgEdges (concatStrings S).reverse t seps
      (rawDawgEdges (concatStrings S).reverse (suffixArray (concatStrings S).reverse) t))
    {s₄ s₆ : Memory.State}
    (hV2 : V = t.numNodes) (hprE2 : s₄.mem (arenaBase + 32 * n + V) = prE)
    (hV_pos : 1 ≤ t.numNodes)
    (hd2 : ∀ v < t.numNodes, s₄.mem (arenaBase + 5 * n + v) = t.depth.getD v 0)
    (hp2 : ∀ v < t.numNodes, s₄.mem (arenaBase + 7 * n + v) = t.parent.getD v 0)
    (hrep2 : ∀ v < t.numNodes, s₄.mem (arenaBase + 13 * n + v) = t.rep.getD v 0)
    (hah0_2 : s₄.mem (arenaBase + 32 * n + 0) = 0)
    (hah_mono_2 : ∀ v < t.numNodes,
      s₄.mem (arenaBase + 32 * n + v) ≤ s₄.mem (arenaBase + 32 * n + (v + 1)))
    (hadj_fwd_2 : ∀ u < t.numNodes, ∀ p,
      s₄.mem (arenaBase + 32 * n + u) ≤ p → p < s₄.mem (arenaBase + 32 * n + (u + 1)) →
        (u, s₄.mem (arenaBase + 34 * n + 2 + p), s₄.mem (arenaBase + 37 * n + 2 + p)) ∈ pruned ∧
        s₄.mem (arenaBase + 37 * n + 2 + p) < t.numNodes)
    (hadj_bwd_2 : ∀ u < t.numNodes, ∀ b v, (u, b, v) ∈ pruned →
      ∃ p, s₄.mem (arenaBase + 32 * n + u) ≤ p ∧ p < s₄.mem (arenaBase + 32 * n + (u + 1)) ∧
        s₄.mem (arenaBase + 34 * n + 2 + p) = b ∧ s₄.mem (arenaBase + 37 * n + 2 + p) = v)
    (hadj_sort_2 : ∀ u < t.numNodes, ∀ p₁ p₂,
      s₄.mem (arenaBase + 32 * n + u) ≤ p₁ → p₁ < p₂ →
        p₂ < s₄.mem (arenaBase + 32 * n + (u + 1)) →
        s₄.mem (arenaBase + 34 * n + 2 + p₁) < s₄.mem (arenaBase + 34 * n + 2 + p₂))
    (hreach2 : ∀ v < t.numNodes,
      (s₄.mem (arenaBase + 40 * n + 2 + v) = 1 ↔
        dawgReachable (concatStrings S).reverse t seps
          (rawDawgEdges (concatStrings S).reverse (suffixArray (concatStrings S).reverse) t) v) ∧
      (s₄.mem (arenaBase + 40 * n + 2 + v) = 0 ∨ s₄.mem (arenaBase + 40 * n + 2 + v) = 1))
    (hlen3 : s₆.mem outPtr = 3 + 5 * V + 2 * prE)
    (hV3 : s₆.mem (outPtr + 1) = V)
    (hE3 : s₆.mem (outPtr + 2) = prE)
    (hreach3 : ∀ v < V, s₆.mem (outPtr + 3 + v) = s₄.mem (arenaBase + 40 * n + 2 + v))
    (hpar3 : ∀ v < V, s₆.mem (outPtr + 3 + V + v) = s₄.mem (arenaBase + 7 * n + v))
    (hdep3 : ∀ v < V, s₆.mem (outPtr + 3 + 2 * V + v) = s₄.mem (arenaBase + 5 * n + v))
    (hrep3 : ∀ v < V, s₆.mem (outPtr + 3 + 3 * V + v) = s₄.mem (arenaBase + 13 * n + v))
    (hah3 : ∀ v ≤ V, s₆.mem (outPtr + 3 + 4 * V + v) = s₄.mem (arenaBase + 32 * n + v))
    (hac3 : ∀ p < prE, s₆.mem (outPtr + 4 + 5 * V + p) = s₄.mem (arenaBase + 34 * n + 2 + p))
    (had3 : ∀ p < prE,
      s₆.mem (outPtr + 4 + 5 * V + prE + p) = s₄.mem (arenaBase + 37 * n + 2 + p)) :
    IsEdgeSortedDAWG S (decodeDawgOutput (outputList s₆.mem outPtr)) := by
  set outLen := 3 + 5 * V + 2 * prE
  have hout_len : (outputList s₆.mem outPtr).length = outLen := by
    rw [length_outputList]; exact hlen3
  have hout_get : ∀ idx < outLen,
      (outputList s₆.mem outPtr).getD idx 0 = s₆.mem (outPtr + 1 + idx) := fun idx hidx => by
    rw [list_getD_eq_getElem_dp (by omega), getElem_outputList]
  have hG_V : (decodeDawgOutput (outputList s₆.mem outPtr)).V = t.numNodes := by
    dsimp only [decodeDawgOutput]; rw [hout_get 0 (by omega), Nat.add_zero]; exact hV3.trans hV2
  have hG_E : (decodeDawgOutput (outputList s₆.mem outPtr)).prunedE = prE := by
    dsimp only [decodeDawgOutput]; rw [hout_get 1 (by omega)]; exact hE3
  have hG_reach : ∀ v < t.numNodes,
      (decodeDawgOutput (outputList s₆.mem outPtr)).reach v =
        s₄.mem (arenaBase + 40 * n + 2 + v) := fun v hv => by
    dsimp only [decodeDawgOutput]; rw [hout_get (2 + v) (by omega)]
    rw [show outPtr + 1 + (2 + v) = outPtr + 3 + v by omega]; exact hreach3 v (by omega)
  have hG_par : ∀ v < t.numNodes,
      (decodeDawgOutput (outputList s₆.mem outPtr)).parent v = t.parent.getD v 0 := fun v hv => by
    dsimp only [decodeDawgOutput]
    rw [hout_get 0 (by omega), Nat.add_zero, hV3, hout_get (2 + V + v) (by omega),
      show outPtr + 1 + (2 + V + v) = outPtr + 3 + V + v by omega, hpar3 v (by omega)]
    exact hp2 v hv
  have hG_dep : ∀ v < t.numNodes,
      (decodeDawgOutput (outputList s₆.mem outPtr)).depth v = t.depth.getD v 0 := fun v hv => by
    dsimp only [decodeDawgOutput]
    rw [hout_get 0 (by omega), Nat.add_zero, hV3, hout_get (2 + 2 * V + v) (by omega),
      show outPtr + 1 + (2 + 2 * V + v) = outPtr + 3 + 2 * V + v by omega, hdep3 v (by omega)]
    exact hd2 v hv
  have hG_rep : ∀ v < t.numNodes,
      (decodeDawgOutput (outputList s₆.mem outPtr)).rep v = t.rep.getD v 0 := fun v hv => by
    dsimp only [decodeDawgOutput]
    rw [hout_get 0 (by omega), Nat.add_zero, hV3, hout_get (2 + 3 * V + v) (by omega),
      show outPtr + 1 + (2 + 3 * V + v) = outPtr + 3 + 3 * V + v by omega, hrep3 v (by omega)]
    exact hrep2 v hv
  have hG_ah : ∀ v ≤ t.numNodes,
      (decodeDawgOutput (outputList s₆.mem outPtr)).adjHead v =
        s₄.mem (arenaBase + 32 * n + v) := fun v hv => by
    dsimp only [decodeDawgOutput]
    rw [hout_get 0 (by omega), Nat.add_zero, hV3, hout_get (2 + 4 * V + v) (by omega),
      show outPtr + 1 + (2 + 4 * V + v) = outPtr + 3 + 4 * V + v by omega]
    exact hah3 v (by omega)
  have hG_ac : ∀ p < prE,
      (decodeDawgOutput (outputList s₆.mem outPtr)).adjChar p =
        s₄.mem (arenaBase + 34 * n + 2 + p) := fun p hp => by
    dsimp only [decodeDawgOutput]
    rw [hout_get 0 (by omega), Nat.add_zero, hV3, hout_get (3 + 5 * V + p) (by omega),
      show outPtr + 1 + (3 + 5 * V + p) = outPtr + 4 + 5 * V + p by omega]
    exact hac3 p hp
  have hG_ad : ∀ p < prE,
      (decodeDawgOutput (outputList s₆.mem outPtr)).adjDst p =
        s₄.mem (arenaBase + 37 * n + 2 + p) := fun p hp => by
    dsimp only [decodeDawgOutput]
    rw [hout_get 0 (by omega), Nat.add_zero, hV3, hout_get 1 (by omega), hE3,
      hout_get (3 + 5 * V + prE + p) (by omega),
      show outPtr + 1 + (3 + 5 * V + prE + p) = outPtr + 4 + 5 * V + prE + p by omega]
    exact had3 p hp
  exact dawgMainProg_isEdgeSorted hsep hT_len ht_def hpr_def _ hV2 hprE2 hah0_2 hah_mono_2
    hadj_fwd_2 hadj_bwd_2 hadj_sort_2 hreach2 hV_pos hG_V hG_E hG_reach hG_par hG_dep hG_rep
    hG_ah hG_ac hG_ad

private theorem dawgMainProg_spec {w c k : ℕ} [Nonempty (Fin k)]
    (S : Fin k → List ℕ) (seps : Fin k → ℕ)
    (hsep : HasUniqueEndMarkers S seps)
    (hbound : ∀ i : Fin k, ∀ ch ∈ S i, ch < (totalLen S + 1) ^ c)
    (hfitW : Fits w (100 * totalLen S + 20))
    (hin : InputFits w (encodeStringFamily S)) :
    let words := encodeStringFamily S
    let s₀ := Memory.State.init words
    let s' := (Memory.spec 0).clientState s₀ (dawgMainProg ())
    let outPtr := (Memory.spec 0).clientResult s₀ (dawgMainProg ())
    DAWGMainSafe w () s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (dawgMainProg ())) ∧
      memoryCost (dawgMainProg ()) s₀ ≤ (16 * totalLen S + 3) * c + 840 * totalLen S + 90 ∧
      s'.frontier ≤ 90 * totalLen S + 20 ∧
      Fits w (outPtr + (outputList s'.mem outPtr).length) ∧
      IsEdgeSortedDAWG S (decodeDawgOutput (outputList s'.mem outPtr)) := by
  set n := totalLen S with hn_def
  set T := concatStrings S with hT_def
  set words := encodeStringFamily S with hwords_def
  set s₀ := Memory.State.init words with hs₀_def
  have hT_len : T.length = n := length_concatStrings S
  have hk_le : k ≤ n := card_le_totalLen_dp hsep
  have hn_pos : 1 ≤ n := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
    obtain ⟨body, hSi⟩ := hsep.ends_with i₀
    have h1 : 1 ≤ (S i₀).length := by rw [hSi]; simp
    have h2 := stringOffset_add_length_le S i₀
    rw [← hT_def, hT_len] at h2; omega
  have hfw : ∀ m ≤ 100 * n + 20, Fits w m := fun _ h => hfitW.of_le h
  have hwords_len : words.length = 1 + k + n := length_encodeStringFamily S
  have hs0_0 : s₀.mem 0 = 1 + k + n := by
    change words.length = 1 + k + n; exact hwords_len
  have hs0_1 : s₀.mem 1 = k := by
    change words.getD 0 0 = k
    simp [words, encodeStringFamily]
  have hs0_fr : s₀.frontier = 2 + k + n := by
    change words.length + 1 = 2 + k + n; omega
  have hs0_len : ∀ j : Fin k, s₀.mem (2 + j.val) = (S j).length := fun j => by
    have hidx : 2 + j.val = (j.val + 1) + 1 := by omega
    rw [hidx]
    change words.getD (j.val + 1) 0 = (S j).length
    have hlt : j.val + 1 < words.length := by rw [hwords_len]; omega
    rw [list_getD_eq_getElem_dp hlt]
    have hcons : words =
        k :: ((List.finRange k).map (fun i => (S i).length) ++ concatStrings S) := by
      simp [words, encodeStringFamily]
    simp only [hcons, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [j.isLt]), List.getElem_map, List.getElem_finRange]
    simp
  have hs0_T : Block.HoldsList (2 + k) T s₀.mem := fun ⟨i, hi⟩ => by
    have hi_n : i < n := by rwa [hT_len] at hi
    change s₀.mem (2 + k + i) = T[i]
    have hidx : 2 + k + i = ((k + i) + 1) + 1 := by omega
    rw [hidx]
    change words.getD ((k + i) + 1) 0 = T[i]
    have hlt : (k + i) + 1 < words.length := by rw [hwords_len]; omega
    rw [list_getD_eq_getElem_dp hlt]
    have hcons : words =
        k :: ((List.finRange k).map (fun r => (S r).length) ++ concatStrings S) := by
      simp [words, encodeStringFamily]
    simp only [hcons, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp)]
    simp [T]
  have hs0_T_fit : ∀ i < n, Fits w (s₀.mem (2 + k + i)) := fun i hi => by
    have h1 := hs0_T.get i (by omega)
    rw [h1]
    have hmem : T[i]'(by omega) ∈ words := by
      simp only [words, encodeStringFamily, List.mem_append]
      exact Or.inr (List.getElem_mem _)
    exact hin.2 _ hmem
  have hs0_T_bound : ∀ i < n, s₀.mem (2 + k + i) < (n + 1) ^ c := fun i hi => by
    have h1 := hs0_T.get i (by omega)
    rw [h1]
    obtain ⟨⟨j, p⟩, ⟨hp, hsum⟩, _⟩ := concatStrings_locate S (by rw [← hT_def, hT_len]; exact hi)
    have hget := getElem_concatStrings_at S j hp
    have heq : T[i]'(by omega) = (S j)[p] := by
      dsimp only [T]; simp only [← hsum]; exact hget
    rw [heq]; exact hbound j _ (List.getElem_mem hp)
  set sepBase := s₀.frontier
  set s₁ : Memory.State := ⟨s₀.mem, sepBase + k⟩
  set arenaBase := s₁.frontier
  set s₂ : Memory.State := ⟨s₀.mem, arenaBase + (69 * n + 10)⟩
  have hsep_val : sepBase = 2 + k + n := hs0_fr
  have har_val : arenaBase = 2 + 2 * k + n := by dsimp only [arenaBase, s₁]; omega
  have hs2_fr : s₂.frontier = 2 + 2 * k + 70 * n + 10 := by dsimp only [s₂]; omega
  -- Stage 1: computeSepRevPosProg
  let sepD : SepRevPosArgs := ⟨2, sepBase, n, k⟩
  obtain ⟨hsf1, hv1, hmc1, hfr1, hmod1, hsep1⟩ :=
    computeSepRevPosProg_spec (w := w) sepD hsep (s₀ := s₂) hT_len
      (by dsimp only [sepD]; omega) hs0_len (by dsimp only [sepD, s₂]; omega)
      (by dsimp only [sepD, s₂]; omega)
      (hfw _ (by dsimp only [sepD]; omega)) (hfw _ (by dsimp only [sepD]; omega))
      (hfw _ (by dsimp only [sepD]; omega))
  have hmc1' : memoryCost (computeSepRevPosProg sepD) s₂ ≤ 2 * k := hmc1
  dsimp only [sepD] at hmod1 hsep1
  set s₃ := (Memory.spec 0).clientState s₂ (computeSepRevPosProg sepD) with hs₃_def
  change s₃.frontier = s₂.frontier at hfr1
  -- Stage 2: dawgCoreProg
  let coreD : DAWGCoreArgs := ⟨2 + k, sepBase, arenaBase, n, k⟩
  obtain ⟨hsf2, hv2, hmc2, hfr2, hmod2, hV2, hV2_pos, hV2_le, hE2, hE2_le, hprE2, hprE2_le,
    hR2, hd2, hp2, hrep2, _, hah0_2, hah_mono_2, hadj_fwd_2, hadj_bwd_2, hadj_sort_2,
    hreach2, _, _, _⟩ :=
    dawgCoreProg_spec (w := w) (c := c) coreD hsep (s₀ := s₃)
      ⟨by simp only [coreD, dawgArenaSize_val]; omega,
        by simp only [coreD, dawgArenaSize_val]; omega⟩
      hT_len
      (hs0_T.frame fun a ha1 ha2 => hmod1 a (by rw [hT_len] at ha2; omega))
      (fun i hi => by dsimp only [coreD] at hi ⊢; rw [hmod1 _ (by omega)]; exact hs0_T_fit i hi)
      (fun i hi => by dsimp only [coreD] at hi ⊢; rw [hmod1 _ (by omega)]; exact hs0_T_bound i hi)
      hsep1
      (by dsimp only [coreD]; rw [hfr1]; omega)
      (by dsimp only [coreD]; rw [hfr1]; omega)
      (by simp only [coreD, dawgArenaSize_val]; rw [hfr1])
      (hfw _ (by dsimp only [coreD]; omega))
      (hfw _ (by dsimp only [coreD]; omega))
      (hfw _ (by simp only [coreD, dawgArenaSize_val]; omega))
  have hmc2' : memoryCost (dawgCoreProg coreD) s₃ ≤ (16 * n + 3) * c + 800 * n + 70 := hmc2
  simp only [coreD, dawgDepthBase_val, dawgParentBase_val, dawgRepBase_val, dawgAdjHeadBase_val]
    at hV2_le hE2_le hR2 hd2 hp2 hrep2 hah0_2 hah_mono_2
  simp only [coreD, dawgAdjHeadBase_val, dawgAdjCharBase_val, dawgAdjDstBase_val,
    dawgReachBase_val] at hadj_fwd_2 hadj_bwd_2 hadj_sort_2 hreach2 hprE2
  set s₄ := (Memory.spec 0).clientState s₃ (dawgCoreProg coreD) with hs₄_def
  set out := (Memory.spec 0).clientResult s₃ (dawgCoreProg coreD) with hout_def
  change s₄.frontier = s₃.frontier at hfr2
  set sa := suffixArray T.reverse with hsa_def
  set t := buildLCPTree n sa (lcpArray T.reverse sa) with ht_def
  set raw := rawDawgEdges T.reverse sa t with hraw_def
  set pruned := prunedDawgEdges T.reverse t seps raw with hpr_def
  have hspec := buildLCPTree_spec (isSuffixArray_suffixArray T.reverse)
    (by rw [List.length_reverse, hT_len]; omega)
  dsimp only at hspec; rw [List.length_reverse, hT_len, ← hsa_def, ← ht_def] at hspec
  -- Stage 3: allocDirty outBuf + dawgSerializeProg
  set outLen := 3 + 5 * out.V + 2 * out.prunedE
  set outPtr := s₄.frontier
  set s₅ : Memory.State := ⟨s₄.mem, outPtr + (1 + outLen)⟩
  have houtPtr_eq : outPtr = 2 + 2 * k + 70 * n + 10 := by rw [hfr2, hfr1]; exact hs2_fr
  have hs5_fr : s₅.frontier ≤ 90 * n + 20 := by dsimp only [s₅, outLen]; omega
  let serD : DAWGSerArgs := ⟨arenaBase, outPtr, n, out.V, out.prunedE⟩
  have hprE_le_3n : out.prunedE ≤ 3 * n := le_trans hprE2_le hE2_le
  have hfit_reach : ∀ v < out.V, Fits w (s₄.mem (arenaBase + 40 * n + 2 + v)) := fun v hv => by
    rcases (hreach2 v (hV2 ▸ hv)).2 with h0 | h1
    · rw [h0]; exact fits_zero w
    · rw [h1]; exact hfw 1 (by omega)
  have hfit_par : ∀ v < out.V, Fits w (s₄.mem (arenaBase + 7 * n + v)) := fun v hv => by
    rw [hp2 v (hV2 ▸ hv)]
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · rw [hspec.2.2.2.2.2.2.2.2.2.1]; exact fits_zero w
    · exact hfw _ (by have := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 (hV2 ▸ hv)).2.1; omega)
  have hfit_dep : ∀ v < out.V, Fits w (s₄.mem (arenaBase + 5 * n + v)) := fun v hv => by
    rw [hd2 v (hV2 ▸ hv)]
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · rw [hspec.2.2.2.2.2.2.2.2.1]; exact fits_zero w
    · exact hfw _ (by
        have := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 (hV2 ▸ hv)).2.2.2.2.2.2.1; omega)
  have hfit_rep : ∀ v < out.V, Fits w (s₄.mem (arenaBase + 13 * n + v)) := fun v hv => by
    rw [hrep2 v (hV2 ▸ hv)]
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · rw [ht_def, buildLCPTree_rep_zero]; exact fits_zero w
    · have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 (hV2 ▸ hv)
      exact hfw _ (by have := hnd.1; have := hnd.2.2.2.2.2.2.1; omega)
  have hfit_ah : ∀ v ≤ out.V, Fits w (s₄.mem (arenaBase + 32 * n + v)) := fun v hv => by
    have hle : s₄.mem (arenaBase + 32 * n + v) ≤ s₄.mem (arenaBase + 32 * n + out.V) := by
      have aux : ∀ j, v + j ≤ out.V →
          s₄.mem (arenaBase + 32 * n + v) ≤ s₄.mem (arenaBase + 32 * n + (v + j)) := by
        intro j; induction j with
        | zero => intro _; exact le_rfl
        | succ j ih =>
          intro hle'; exact le_trans (ih (by omega)) (hah_mono_2 (v + j) (by omega))
      simpa [Nat.add_sub_of_le hv] using aux (out.V - v) (by omega)
    exact hfw _ (by rw [← hprE2] at hle; omega)
  have hah_find : ∀ p < out.prunedE, ∃ u < t.numNodes,
      s₄.mem (arenaBase + 32 * n + u) ≤ p ∧ p < s₄.mem (arenaBase + 32 * n + (u + 1)) := by
    intro p hp
    have aux : ∀ b ≤ t.numNodes, p < s₄.mem (arenaBase + 32 * n + b) →
        ∃ u < b, s₄.mem (arenaBase + 32 * n + u) ≤ p ∧
          p < s₄.mem (arenaBase + 32 * n + (u + 1)) := by
      intro b; induction b with
      | zero => intro _ h; rw [hah0_2] at h; omega
      | succ b ih =>
        intro hb hlt
        by_cases hle : s₄.mem (arenaBase + 32 * n + b) ≤ p
        · exact ⟨b, Nat.lt_succ_self b, hle, hlt⟩
        · obtain ⟨u, hu, h1, h2⟩ := ih (by omega) (by omega)
          exact ⟨u, Nat.lt_succ_of_lt hu, h1, h2⟩
    exact aux t.numNodes le_rfl (by rw [← hV2, ← hprE2]; exact hp)
  have hfit_ac : ∀ p < out.prunedE, Fits w (s₄.mem (arenaBase + 34 * n + 2 + p)) := fun p hp => by
    obtain ⟨u, hu, hp1, hp2⟩ := hah_find p hp
    obtain ⟨he, _⟩ := hadj_fwd_2 u hu p hp1 hp2
    have hraw_e := (List.mem_filter.mp he).1
    have hraw_e' : (u, s₄.mem (arenaBase + 34 * n + 2 + p),
        s₄.mem (arenaBase + 37 * n + 2 + p)) ∈
        rawDawgEdges T.reverse (suffixArray T.reverse)
          (buildLCPTree T.length (suffixArray T.reverse)
            (lcpArray T.reverse (suffixArray T.reverse))) := by
      simpa only [hT_len, ← hsa_def, ← ht_def, ← hraw_def] using hraw_e
    have hmem_raw := (mem_rawDawgEdges_iff (isSuffixArray_suffixArray T.reverse)
      (by rw [hT_len]; omega)).mp hraw_e'
    obtain ⟨w', ch, _, hw'c, heq⟩ := mem_dawgEdges_iff.mp hmem_raw.2.2
    simp only [Prod.mk.injEq] at heq
    rw [heq.2.1]
    have hch_sub : ch ∈ T := by
      obtain ⟨j, hj⟩ := mem_substrSetFamily_iff_exists.mp hw'c
      have hj0 : j = 0 := Fin.eq_zero j; subst hj0
      change w' ++ [ch] <:+: T at hj
      obtain ⟨pre, suf, hps⟩ := hj
      rw [← hps]; simp
    have hch_w : ch ∈ words := by simp [words, encodeStringFamily, T, hch_sub]
    exact hin.2 ch hch_w
  have hfit_ad : ∀ p < out.prunedE, Fits w (s₄.mem (arenaBase + 37 * n + 2 + p)) := fun p hp => by
    obtain ⟨u, hu, hp1, hp2⟩ := hah_find p hp
    have hlt := (hadj_fwd_2 u hu p hp1 hp2).2
    exact hfw _ (by omega)
  obtain ⟨hsf3, hv3, hmc3, hfr3, hres3, hlen3, hV3, hE3, hreach3, hpar3, hdep3, hrep3, hah3,
    hac3, had3⟩ :=
    dawgSerializeProg_spec (w := w) serD (s₀ := s₅) hn_pos hV2_le hprE_le_3n
      (by simp only [serD, dawgArenaSize_val]; omega)
      (by dsimp only [serD, s₅, outLen]; omega)
      (hfw _ (by dsimp only [serD, outLen]; omega))
      (hfw _ (by simp only [serD, dawgArenaSize_val]; omega))
      hfit_reach hfit_par hfit_dep hfit_rep hfit_ah hfit_ac hfit_ad
  have hmc3' : memoryCost (dawgSerializeProg serD) s₅ ≤ 10 * out.V + 4 * out.prunedE + 5 := hmc3
  dsimp only [serD] at hlen3 hV3 hE3 hreach3 hpar3 hdep3 hrep3 hah3 hac3 had3
  set s₆ := (Memory.spec 0).clientState s₅ (dawgSerializeProg serD) with hs₆_def
  change s₆.frontier = s₅.frontier at hfr3
  -- Combine all steps of `dawgMainProg ()`
  have hsub_eq : 1 + k + n - (1 + k) = n := by omega
  have hst_all : (Memory.spec 0).clientState s₀ (dawgMainProg ()) = s₆ := by
    unfold dawgMainProg
    rw [clientState_bind_read, hs0_0, clientState_bind_read, hs0_1, hsub_eq,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty]
    change (Memory.spec 0).clientState s₂ _ = s₆
    rw [clientState_bind, ← hs₃_def, clientState_bind, ← hs₄_def, ← hout_def,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty]
    change (Memory.spec 0).clientState s₅ _ = s₆
    rw [clientState_bind, ← hs₆_def, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (dawgMainProg ()) = outPtr := by
    unfold dawgMainProg
    rw [clientResult_bind_read, hs0_0, clientResult_bind_read, hs0_1, hsub_eq,
      clientResult_bind, clientState_allocDirty, clientResult_allocDirty,
      clientResult_bind, clientState_allocDirty, clientResult_allocDirty]
    change (Memory.spec 0).clientResult s₂ _ = outPtr
    rw [clientResult_bind, ← hs₃_def, clientResult_bind, ← hs₄_def, ← hout_def,
      clientResult_bind, clientState_allocDirty, clientResult_allocDirty]
    change (Memory.spec 0).clientResult s₅ _ = outPtr
    rw [clientResult_bind, ← hs₆_def, clientResult_pure]
  have hsf_all : DAWGMainSafe w () s₀ := by
    unfold DAWGMainSafe; dsimp only
    rw [hs0_0, hs0_1, hsub_eq]
    change Fits w 1 ∧ Fits w (1 + k) ∧ 1 + k ≤ 1 + k + n ∧ 1 ≤ n ∧ Fits w (69 * n + 10) ∧
      Fits w (2 + k) ∧ Fits w (1 + outLen) ∧
      SepRevPosSafe w sepD s₂ ∧
      DAWGCoreSafe w coreD s₃ ∧ DAWGSerSafe w serD s₅
    exact ⟨hfw 1 (by omega), hfw _ (by omega), by omega, hn_pos, hfw _ (by omega),
      hfw _ (by omega), hfw _ (by dsimp only [outLen]; omega), hsf1, hsf2, hsf3⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (dawgMainProg ())) := by
    unfold dawgMainProg
    refine validHistory_read_bind (by omega) ?_; rw [hs0_0]
    refine validHistory_read_bind (by omega) ?_; rw [hs0_1, hsub_eq]
    refine validHistory_allocDirty_bind (hfw _ (by omega)) ?_
    refine validHistory_allocDirty_bind (hfw _ (by change arenaBase + (69 * n + 10) ≤ _; omega)) ?_
    change (Memory.spec w).ValidHistory s₂ ((Memory.spec w).clientHistory s₂ _)
    refine validHistory_bind_step hv1 ?_; rw [← hs₃_def]
    refine validHistory_bind_step hv2 ?_; rw [← hs₄_def, ← hout_def]
    refine validHistory_allocDirty_bind (hfw _ (by omega)) ?_
    change (Memory.spec w).ValidHistory s₅ ((Memory.spec w).clientHistory s₅ _)
    exact validHistory_bind_step hv3 (validHistory_pure w _ _)
  have hmc_all : memoryCost (dawgMainProg ()) s₀ ≤ (16 * n + 3) * c + 840 * n + 90 := by
    unfold dawgMainProg
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_0,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs0_1, hsub_eq,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
    change 1 + (1 + (1 + (1 + memoryCost _ s₂))) ≤ (16 * n + 3) * c + 840 * n + 90
    rw [memoryCost_bind', ← hs₃_def, memoryCost_bind', ← hs₄_def, ← hout_def,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
    change 1 + (1 + (1 + (1 + (memoryCost (computeSepRevPosProg sepD) s₂ +
      (memoryCost (dawgCoreProg coreD) s₃ + (1 + memoryCost _ s₅)))))) ≤ _
    rw [memoryCost_bind', ← hs₆_def, memoryCost_pure]
    change 1 + (1 + (1 + (1 + (memoryCost (computeSepRevPosProg sepD) s₂ +
      (memoryCost (dawgCoreProg coreD) s₃ + (1 + (memoryCost (dawgSerializeProg serD) s₅ + 0)))))))
      ≤ _
    omega
  have hout_len : (outputList s₆.mem outPtr).length = outLen := by
    rw [length_outputList]; exact hlen3
  have hisDAWG : IsEdgeSortedDAWG S (decodeDawgOutput (outputList s₆.mem outPtr)) :=
    dawgMainProg_decode_isEdgeSorted hsep hT_len ht_def hpr_def hV2 hprE2.symm hspec.1
      hd2 hp2 hrep2 hah0_2 hah_mono_2 hadj_fwd_2 hadj_bwd_2 hadj_sort_2 hreach2
      hlen3 hV3 hE3 hreach3 hpar3 hdep3 hrep3 hah3 hac3 had3
  refine ⟨hsf_all, hv_all, hmc_all,
    by rw [hst_all, hfr3]; exact hs5_fr,
    by rw [hst_all, hres_all, hout_len]; exact hfw _ (by dsimp only [outLen]; omega),
    by rw [hst_all, hres_all]; exact hisDAWG⟩

public section

/-- **Theorem 1 (`theo:dawg_construction`, `main.tex:419-474`)**:
There exists a single uniform, deterministic, width-blind Word-RAM program
`prog : Cslib.WordRAM.Program .standard r` (independent of `c`, `k`, `S`, and word size `w`)
that, given any nonempty string family `S : Fin k → List ℕ` of total length `n = totalLen S`
with unique end-markers (`HasUniqueEndMarkers S seps`) over a polynomial integer alphabet
`Σ ⊆ [0, (n + 1)^c)`, builds the edge-sorted `DAWG(𝒮)` isomorphic to
`(dawgVertices S, dawgEdges S, dawgSuffixLinks S)` in `O(c · n)` time (`O(n)` for every fixed
polynomial degree `c`) and `O(n)` words of working space. -/
theorem theorem1_dawg_construction :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {c k : ℕ} [Nonempty (Fin k)] (S : Fin k → List ℕ) (seps : Fin k → ℕ),
        HasUniqueEndMarkers S seps →
        (∀ i : Fin k, ∀ ch ∈ S i, ch < (totalLen S + 1) ^ c) →
        ∀ w, Fits w (100 * totalLen S + 20) → InputFits w (encodeStringFamily S) →
          ∃ outList steps y,
            Runs w prog (State.init (encodeStringFamily S)) y (steps - 1) ∧
            ExecutesList w prog (State.init (encodeStringFamily S)) outList steps ∧
            steps ≤ C_t * ((c + 1) * totalLen S + 1) ∧
            y.data.regs frontier ≤ C_s * (totalLen S + 1) ∧
            IsEdgeSortedDAWG S (decodeDawgOutput outList) := by
  obtain ⟨r, C, pc, prog0, hnw0, frontier, outReg, hex⟩ :=
    dawgMainProg_realizes.exists_standard_basis_init_program_state_from_words (i := 0)
  let prog := stripRand prog0
  refine ⟨r, 900 * (C + 1), 100, prog, frontier,
    not_readsWidth_stripRand hnw0, isRandFree_stripRand prog0, ?_⟩
  intro c k _ S seps hsep hbound w hfitW hin
  have hwords_len : (encodeStringFamily S).length = 1 + k + totalLen S :=
    length_encodeStringFamily S
  have hk_le : k ≤ totalLen S := card_le_totalLen_dp hsep
  have hn_pos : 1 ≤ totalLen S := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
    have h1 : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => by subst hk0; exact Fin.elim0 i₀)
    omega
  have hfit_inlen : Fits w ((encodeStringFamily S).length + 1) := hfitW.of_le (by omega)
  obtain ⟨hsf, hv, hmc, hfr_le, hfit_out, hisDAWG⟩ :=
    dawgMainProg_spec S seps hsep hbound hfitW hin
  obtain ⟨y, m, hrun0, hhalt0, hmem_eq, _, hm_le⟩ :=
    hex w () (encodeStringFamily S) (fun j => nomatch j) (Nat.zero_le _) hfit_inlen hin hsf hv
  have hrc_eq :=
    runClient_memSpec_eq w (Memory.State.init (encodeStringFamily S)) (dawgMainProg ())
  have hcs_eq : (Memory.spec w).clientState (Memory.State.init (encodeStringFamily S))
      (dawgMainProg ()) =
      (Memory.spec 0).clientState (Memory.State.init (encodeStringFamily S)) (dawgMainProg ()) := by
    simp only [StateTransitionSpec.clientState, hrc_eq]
  have hcr_eq : (Memory.spec w).clientResult (Memory.State.init (encodeStringFamily S))
      (dawgMainProg ()) =
      (Memory.spec 0).clientResult
        (Memory.State.init (encodeStringFamily S)) (dawgMainProg ()) := by
    simp only [StateTransitionSpec.clientResult, hrc_eq]
  rw [hcs_eq] at hmem_eq
  rw [hcr_eq] at hhalt0
  have hmem_m : y.mem = ((Memory.spec 0).clientState (Memory.State.init (encodeStringFamily S))
      (dawgMainProg ())).mem := by
    simpa only [memoryState] using congrArg Memory.State.mem hmem_eq
  have hmem_fr : y.regs frontier =
      ((Memory.spec 0).clientState (Memory.State.init (encodeStringFamily S))
        (dawgMainProg ())).frontier := by
    simpa only [memoryState] using congrArg Memory.State.frontier hmem_eq
  set outPtr := (Memory.spec 0).clientResult (Memory.State.init (encodeStringFamily S))
    (dawgMainProg ())
  set outList := outputList y.mem outPtr
  have hrun := runs_stripRand hrun0
  have hhalt : step w prog ⟨pc, y⟩ = .halt outPtr := by
    simpa only [wordWords, Equiv.funUnique_symm_apply, Equiv.coe_toEmbedding,
      uniqueElim_const] using step_stripRand_of_halt hhalt0
  have hsteps_le : m + 1 ≤ 900 * (C + 1) * ((c + 1) * totalLen S + 1) := by
    have h1 : (16 * totalLen S + 3) * c + 840 * totalLen S + 90 + 0 + 1 ≤
        899 * ((c + 1) * totalLen S + 1) := by
      have hmul : c * totalLen S ≤ (c + 1) * totalLen S :=
        Nat.mul_le_mul_right _ (Nat.le_succ c)
      nlinarith
    have h2 : m + 1 ≤ C * (899 * ((c + 1) * totalLen S + 1)) + 1 := by
      have := Nat.mul_le_mul_left C (show memoryCost (dawgMainProg ())
          (Memory.State.init (encodeStringFamily S)) + 0 + 1 ≤
          899 * ((c + 1) * totalLen S + 1) by omega)
      omega
    nlinarith
  refine ⟨outList, m + 1, ⟨pc, y⟩, hrun,
    ⟨⟨pc, y⟩, m, outPtr, hrun, hhalt, rfl, by dsimp only [outList]; rw [hmem_m]; exact hfit_out,
      rfl⟩,
    hsteps_le, by dsimp only; rw [hmem_fr]; omega,
    by dsimp only [outList]; rw [hmem_m]; exact hisDAWG⟩

end

end Papers.arxiv_2307_01967
