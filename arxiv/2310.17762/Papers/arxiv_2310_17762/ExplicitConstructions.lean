module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2310_17762.CaiTheorem
public import Papers.arxiv_2310_17762.MissingString
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Constructions in `FZPP^{NP}` (Corollary 6) and Non-Vacuity Witnesses

Formalizes Corollary 6 (Informal, `ECCC_4_4_2024.tex:109-111`) from Zeyong Li, *Symmetric
Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly Uniform*
(`arXiv:2310.17762`):

1. A general `Avoid`-reduction theorem (`singleValuedFZPPNP_of_avoid_reduction` and its
   relativized counterpart `singleValuedFZPPNPOracle_of_avoid_reduction`) turning any
   polynomial-time expanding circuit generator into a zero-error pseudodeterministic (`FZPP^{NP}`)
   construction.
2. Concrete zero-error pseudodeterministic (`SingleValuedFZPPNP`) construction of **hard truth
   tables** uncomputable by De Morgan circuits of size `≤ 2 ^ n / n`
   (`singleValuedFZPPNP_hardTruthTable`).
3. Concrete zero-error pseudodeterministic (`SingleValuedFZPPNP`) construction of **explicit
   Ramsey graphs** on `N ≥ 16` vertices avoiding both cliques and independent sets of size
   `2 * ⌈log₂ N⌉ + 2` (`singleValuedFZPPNP_ramseyGraph`), via a 1-layer parallel involution
   De Morgan compression circuit.
4. Unconditional non-degenerate (`n ≥ 2`) joint non-vacuity witnesses for the headline
   definitions (`IsS2Verifier`, `avoidSearch`, `SolvesMissingString`,
   `UniformDepth3MissingString`).

## Main definitions

* `IsHardTruthTable`: hard `2 ^ n`-bit truth-table search predicate (`size ≤ 2 ^ n / n`).
* `triIdx`, `numEdges`, `graphOfAdjBits`, `ramseyK`, `ramseyInLen`, `IsRamseyAdjBits`:
  canonical adjacency-bit encoding of `SimpleGraph (Fin N)` and Ramsey-graph predicate
  (`CliqueFree ∧ IndepSetFree`).

## Main results

* `singleValuedFZPPNPOracle_of_avoid_reduction`, `singleValuedFZPPNP_of_avoid_reduction`:
  general Corollary 6 reduction from `Avoid` to zero-error pseudodeterministic `FZPP^{NP}`.
* `singleValuedFZPPNP_hardTruthTable`: zero-error pseudodeterministic construction of hard
  truth tables (Corollary 6 instance).
* `singleValuedFZPPNP_ramseyGraph`: zero-error pseudodeterministic construction of explicit
  Ramsey graphs (Corollary 6 instance).
* `nonvacuity_IsS2Verifier`, `nonvacuity_avoidSearch`, `nonvacuity_missingString`:
  unconditional non-degenerate (`n ≥ 2`) witnesses for headline definitions.
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM Finset

/-! ### General `Avoid`-Reduction Theorem (`Corollary 6`, `ECCC_4_4_2024.tex:109-111`) -/

private theorem acceptCount_take {α : Type} (P : α × List Bool → Bool) (a : α) {k m : ℕ}
    (hkm : k ≤ m) :
    acceptCount (fun q : α × List Bool => P (q.1, q.2.take k)) a m =
      2 ^ (m - k) * acceptCount P a k := by
  classical
  let e1 : BitString m ≃ BitString (k + (m - k)) :=
    Equiv.piCongrLeft' (fun _ => Bool) (finCongr (by omega))
  let e2 : BitString (k + (m - k)) ≃ BitString k × BitString (m - k) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (m - k)) Bool)
  let e : BitString m ≃ BitString k × BitString (m - k) := e1.trans e2
  have htake : ∀ r : BitString m, (List.ofFn r).take k = List.ofFn (e r).1 := by
    intro r
    refine List.ext_getElem (by simp [hkm]) fun i hi1 hi2 => ?_
    have hi : i < k := by simpa using hi2
    simp only [List.getElem_take, List.getElem_ofFn]
    have hval : (e r).1 ⟨i, hi⟩ = r ⟨i, lt_of_lt_of_le hi hkm⟩ := by
      simp [e, e1, e2, Equiv.piCongrLeft'_apply, finSumFinEquiv]
    exact hval.symm
  unfold acceptCount
  rw [Finset.card_equiv e
    (t := (univ.filter fun u : BitString k => P (a, List.ofFn u) = true) ×ˢ
      (univ : Finset (BitString (m - k))))
    (fun r => by simp [htake r])]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.mul_comm]

/-- **Corollary 6 (relativized general `Avoid` reduction)** (`ECCC_4_4_2024.tex:109-111`):
any search problem `R` reducible in polynomial time to `Avoid^A` admits a single-valued
(zero-error pseudodeterministic) `FZPP^{NP^A}` algorithm. -/
theorem singleValuedFZPPNPOracle_of_avoid_reduction (A : Language Bool) {α : Type}
    {enc : α ↪ List Bool} {R : α → List Bool → Prop} (gen : α → OracleCircuitInst)
    (hgen : ComputableInPolyTime gen enc encOracleCircuitInst)
    (hexp : ∀ a, (gen a).1.1 < (gen a).1.2)
    (hcorr : ∀ a y, IsOracleNonImage A (gen a).2 y → R a y) :
    SingleValuedFZPPNPOracle (A : Set (List Bool)) enc R := by
  obtain ⟨O, hO, p, V, hV, hspec⟩ := singleValuedFZPPNPOracle_avoid A
  obtain ⟨q, hq⟩ := exists_polynomial_eval_length_le_of_pt hgen p
  let V' : α × List Bool → Option (List Bool) := fun ar =>
    let c := gen ar.1
    V (c, ar.2.take (p.eval (encOracleCircuitInst c).length))
  have hpre : ComputableInPolyTime
      (fun ar : α × List Bool =>
        (gen ar.1, ar.2.take (p.eval (encOracleCircuitInst (gen ar.1)).length)))
      (encPair enc encBits) (encPair encOracleCircuitInst encBits) := by
    have ha := ComputableInPolyTime.fst enc encBits
    have hr := ComputableInPolyTime.snd enc encBits
    have hc := hgen.comp ha
    have hlen := (ComputableInPolyTime.unary_eval p).comp
      (ComputableInPolyTime.length_bits_comp hc.encoding_comp)
    exact hc.prod (ComputableInPolyTime.bitsTakeWithInput hr hlen)
  have hV' : ComputableInPolyTimeWithOracle O V' (encPair enc encBits) (encOption encBits) :=
    hV.preprocess hpre
  refine ⟨O, hO, q, V', hV', fun a => ?_⟩
  obtain ⟨y, ⟨hSound, hProb⟩, hAvoid⟩ := hspec (gen a)
  refine ⟨y, ⟨fun r z hz => ?_, ?_⟩, hcorr a y (hAvoid (hexp a))⟩
  · have hle : p.eval (encOracleCircuitInst (gen a)).length ≤ q.eval (enc a).length := hq a
    let r' : Fin (p.eval (encOracleCircuitInst (gen a)).length) → Bool :=
      fun i => r ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
    have htake : (List.ofFn r).take (p.eval (encOracleCircuitInst (gen a)).length) =
        List.ofFn r' := by
      refine List.ext_getElem (by simp [hle]) fun i hi1 hi2 => ?_
      simp [r']
    have hz' : V (gen a, List.ofFn r') = some z := by simpa [V', htake] using hz
    exact hSound r' z hz'
  · have hle : p.eval (encOracleCircuitInst (gen a)).length ≤ q.eval (enc a).length := hq a
    set k := p.eval (encOracleCircuitInst (gen a)).length
    set m := q.eval (enc a).length
    have haccEq : acceptCount (fun x => (V' x).isSome) a m =
        2 ^ (m - k) * acceptCount (fun x => (V x).isSome) (gen a) k := by
      have h1 := acceptCount_take (fun q : α × List Bool => (V (gen q.1, q.2)).isSome) a hle
      simpa only [V', acceptCount] using h1
    rw [haccEq]
    have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by
      rw [← pow_add]; congr 1; omega
    calc 2 * 2 ^ m = 2 ^ (m - k) * (2 * 2 ^ k) := by rw [hpow]; ring
      _ ≤ 2 ^ (m - k) * (3 * acceptCount (fun x => (V x).isSome) (gen a) k) :=
          Nat.mul_le_mul_left _ hProb
      _ = 3 * (2 ^ (m - k) * acceptCount (fun x => (V x).isSome) (gen a) k) := by ring

/-- **Corollary 6 (unrelativized general `Avoid` reduction)** (`ECCC_4_4_2024.tex:109-111`):
any search problem `R` reducible in polynomial time to plain De Morgan `Avoid` admits a
single-valued (zero-error pseudodeterministic) `FZPP^{NP}` algorithm. -/
theorem singleValuedFZPPNP_of_avoid_reduction {α : Type} {enc : α ↪ List Bool}
    {R : α → List Bool → Prop} (gen : α → CircuitInst)
    (hgen : ComputableInPolyTime gen enc encCircuitInst)
    (hexp : ∀ a, (gen a).1.1 < (gen a).1.2)
    (hcorr : ∀ a y, IsNonImage (gen a).2 y → R a y) :
    SingleValuedFZPPNP enc R := by
  have hgenO : ComputableInPolyTime (fun a => (gen a).toOracleInst) enc encOracleCircuitInst :=
    computableInPolyTime_toOracleInst.comp hgen
  obtain ⟨O, hO, hFZ⟩ := singleValuedFZPPNPOracle_of_avoid_reduction (0 : Language Bool)
    (fun a => (gen a).toOracleInst) hgenO hexp fun a y hy =>
      hcorr a y ((isOracleNonImage_mapOp_toOracle (0 : Language Bool) (gen a).2 y).mp hy)
  change O ∈ NPWithOracle ∅ encBits at hO
  rw [NPWithOracle_eq_NP empty_mem_P] at hO
  exact ⟨O, hO, hFZ⟩

/-! ### Corollary 6 Instance 1: Zero-Error Pseudodeterministic Hard Truth Tables -/

/-- A bitstring `y` is a hard truth table at size `N` if whenever `N = 2 ^ n` with `n ≥ 2 ^ 16`,
`y` has length `2 ^ n` and no De Morgan circuit of size `≤ 2 ^ n / n` computes the Boolean
function whose truth table is `y`. -/
@[expose] def IsHardTruthTable (N : ℕ) (y : List Bool) : Prop :=
  ∀ n : ℕ, 2 ^ 16 ≤ n → N = 2 ^ n →
    y.length = 2 ^ n ∧
    ∀ C : Circuit signature n 1, C.size ≤ 2 ^ n / n →
      ∃ x : Fin n → Bool, C.eval interpretation x 0 ≠ y.getD (bitsToNatLE (List.ofFn x)) false

/-- Polynomial-time expanding De Morgan circuit generator for hard truth tables. -/
private def hardTruthTableInst (N : ℕ) : CircuitInst :=
  let n := Nat.clog 2 N
  let s := N / n
  if stackPlainLen n s < N then
    ⟨(stackPlainLen n s, N), TTAux N n s⟩
  else
    ⟨(0, 1), constBitCircuit 0 false⟩

private theorem computableInPolyTime_hardTruthTableInst :
    ComputableInPolyTime hardTruthTableInst encUnary encCircuitInst := by
  have hN := ComputableInPolyTime.id' (encIn := encUnary)
  have hn := (ComputableInPolyTime.unary_clog_const 2).comp hN
  have hs := ComputableInPolyTime.unary_div' hN hn
  have hb := (ComputableInPolyTime.unary_clog_const 2).comp (ComputableInPolyTime.unary_add' hn hs)
  have hL : ComputableInPolyTime (fun N => stackPlainLen (Nat.clog 2 N) (N / Nat.clog 2 N))
      encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hs (.const 1))
      (ComputableInPolyTime.unary_add' (.const 7) hb)
  have hcond := ComputableInPolyTime.unary_lt.comp (hL.prod hN)
  have htt := computableInPolyTime_TTInst.comp ((hN.prod hn).prod hs)
  have hres := ComputableInPolyTime.ite' hcond htt (.const ⟨(0, 1), constBitCircuit 0 false⟩)
  refine hres.of_enc_eq fun N => ?_
  congr 1
  dsimp only [hardTruthTableInst]
  by_cases h : stackPlainLen (Nat.clog 2 N) (N / Nat.clog 2 N) < N <;> simp [h]

/-- **Corollary 6 (Hard Truth Tables)** (`ECCC_4_4_2024.tex:109-111`): there is a single-valued
(zero-error pseudodeterministic) `FZPP^{NP}` algorithm constructing, on unary input `N = 2 ^ n`
(`n ≥ 2 ^ 16`), a `2 ^ n`-bit truth table uncomputable by any De Morgan circuit of size
`≤ 2 ^ n / n`. -/
theorem singleValuedFZPPNP_hardTruthTable :
    SingleValuedFZPPNP encUnary IsHardTruthTable := by
  apply singleValuedFZPPNP_of_avoid_reduction hardTruthTableInst
    computableInPolyTime_hardTruthTableInst
  · intro N
    unfold hardTruthTableInst
    dsimp only
    split_ifs with h
    · exact h
    · decide
  · intro N y hni n hn16 hN
    subst hN
    have hclog : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by decide)
    have hlt : stackPlainLen n (2 ^ n / n) < 2 ^ n := stackPlainLen_lt_two_pow hn16
    have hinst : hardTruthTableInst (2 ^ n) =
        ⟨(stackPlainLen n (2 ^ n / n), 2 ^ n), TTAux (2 ^ n) n (2 ^ n / n)⟩ := by
      unfold hardTruthTableInst
      dsimp only
      have haux : ∀ k : ℕ, k = n →
          (if stackPlainLen k (2 ^ n / k) < 2 ^ n then
            (⟨(stackPlainLen k (2 ^ n / k), 2 ^ n), TTAux (2 ^ n) k (2 ^ n / k)⟩ : CircuitInst)
          else ⟨(0, 1), constBitCircuit 0 false⟩) =
          ⟨(stackPlainLen n (2 ^ n / n), 2 ^ n), TTAux (2 ^ n) n (2 ^ n / n)⟩ := by
        rintro k rfl
        simp only [hlt, ↓reduceIte]
      exact haux (Nat.clog 2 (2 ^ n)) hclog
    rw [hinst] at hni
    refine ⟨hni.1, fun C hCsize => ?_⟩
    by_contra hall
    push Not at hall
    obtain ⟨w, hw⟩ := TT_covers_plainCircuit C hCsize
    apply hni.2 w
    refine List.ext_getElem (by simp [hni.1]) fun i hi1 hi2 => ?_
    have hiLt : i < 2 ^ n := by simpa using hi1
    let x : Fin n → Bool := fun k => i.testBit k.val
    have hxIdx : bitsToNatLE (List.ofFn x) = i := by
      apply (eq_iff_forall_testBit_lt (by simpa using bitsToNatLE_lt (l := List.ofFn x)) hiLt).mp
      intro k
      exact testBit_bitsToNatLE_ofFn x k
    have hfin : (⟨i, hiLt⟩ : Fin (2 ^ n)) =
        ⟨bitsToNatLE (List.ofFn x), by simpa using bitsToNatLE_lt (l := List.ofFn x)⟩ :=
      Fin.ext hxIdx.symm
    rw [List.getElem_ofFn, hfin]
    change (TT n (2 ^ n / n)).eval interpretation w _ = _
    rw [hw x, hall x, hxIdx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
      Option.getD_some]

/-! ### Corollary 6 Instance 2: Zero-Error Pseudodeterministic Explicit Ramsey Graphs -/

/-- Canonical triangular index `j * (j - 1) / 2 + i` for unordered pairs `0 ≤ i < j`. -/
@[expose] def triIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

/-- Number of edges `N * (N - 1) / 2` in the complete graph on `N` vertices. -/
@[expose] def numEdges (N : ℕ) : ℕ := N * (N - 1) / 2

/-- Ordered list of all unordered vertex pairs `(p, q)` with `0 ≤ p < q < N`, indexed by
`triIdx p q`. -/
private def edgePairsList (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun q => (List.range q).map fun p => (p, q)

private theorem numEdges_succ (N : ℕ) : numEdges (N + 1) = numEdges N + N := by
  unfold numEdges
  cases N with
  | zero => decide
  | succ m =>
    have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    simp only [Nat.add_sub_cancel, h1]
    rw [Nat.add_mul_div_left _ _ (by decide)]

private theorem length_edgePairsList (N : ℕ) : (edgePairsList N).length = numEdges N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold edgePairsList at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      List.length_map, List.length_range, numEdges_succ]

private theorem numEdges_mono {a b : ℕ} (hab : a ≤ b) : numEdges a ≤ numEdges b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => rw [numEdges_succ]; omega

private theorem triIdx_lt_numEdges {p q N : ℕ} (hpq : p < q) (hq : q < N) :
    triIdx p q < numEdges N := by
  have h1 : triIdx p q < numEdges (q + 1) := by
    rw [numEdges_succ]; unfold triIdx numEdges; omega
  exact lt_of_lt_of_le h1 (numEdges_mono hq)

private theorem triIdx_lt_iff {p q k : ℕ} (hpq : p < q) :
    triIdx p q < numEdges k ↔ q < k := by
  constructor
  · intro hlt
    by_contra hge
    have hkq : k ≤ q := by omega
    have hmono : numEdges k ≤ numEdges q := numEdges_mono hkq
    have : numEdges q ≤ triIdx p q := by unfold numEdges triIdx; omega
    omega
  · exact triIdx_lt_numEdges hpq

private theorem edgePairsList_getD (N p q : ℕ) (hpq : p < q) (hq : q < N) :
    (edgePairsList N).getD (triIdx p q) (0, 0) = (p, q) := by
  induction N with
  | zero => omega
  | succ N ih =>
    unfold edgePairsList at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range N).flatMap fun q => (List.range q).map fun p => (p, q)).length =
        numEdges N := length_edgePairsList N
    by_cases hqN : q < N
    · have hlt := triIdx_lt_numEdges hpq hqN
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact ih hqN
    · have hqEq : q = N := by omega
      subst hqEq
      have hge : numEdges q ≤ triIdx p q := by unfold numEdges triIdx; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
      have hsub : triIdx p q - numEdges q = p := by unfold triIdx numEdges; omega
      rw [hsub, List.getElem?_eq_getElem (by simp [hpq]), Option.getD_some, List.getElem_map,
        List.getElem_range]

private theorem edgePairsList_spec (N e : ℕ) (he : e < numEdges N) :
    let pr := (edgePairsList N).getD e (0, 0)
    pr.1 < pr.2 ∧ pr.2 < N ∧ triIdx pr.1 pr.2 = e := by
  induction N with
  | zero => simp [numEdges] at he
  | succ N ih =>
    unfold edgePairsList at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range N).flatMap fun q => (List.range q).map fun p => (p, q)).length =
        numEdges N := length_edgePairsList N
    rw [numEdges_succ] at he
    by_cases heN : e < numEdges N
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      obtain ⟨h1, h2, h3⟩ := ih heN
      exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
    · have hsubLt : e - numEdges N < N := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
        List.getElem?_eq_getElem (by simp [hsubLt]), Option.getD_some, List.getElem_map,
        List.getElem_range]
      refine ⟨hsubLt, Nat.lt_succ_self N, ?_⟩
      dsimp only
      unfold triIdx numEdges at *
      omega

private theorem computableInPolyTime_edgePairsList :
    ComputableInPolyTime edgePairsList encUnary (encList (encPair encUnary encUnary)) := by
  have hrg := computableInPolyTime_listRange
  have hbody : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.2).map fun x => (x, p.2))
      (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
    have hq := ComputableInPolyTime.snd encUnary encUnary
    exact ComputableInPolyTime.mapWithInput (computableInPolyTime_listRange.comp hq)
      ((ComputableInPolyTime.snd _ _).prod (hq.comp (ComputableInPolyTime.fst _ _)))
  exact ComputableInPolyTime.flatMapWithInput hrg hbody

/-- Simple graph on `Fin N` decoded from an adjacency bitstring `y` indexed by `triIdx`. -/
@[expose] def graphOfAdjBits (N : ℕ) (y : List Bool) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ y.getD (triIdx (min u.val v.val) (max u.val v.val)) false = true
  symm := ⟨fun _ _ ⟨hne, hbit⟩ => ⟨hne.symm, by rwa [min_comm, max_comm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Ramsey clique/independent-set threshold `k(N) = 2 * ⌈log₂ N⌉ + 2`. -/
@[expose] def ramseyK (N : ℕ) : ℕ := 2 * Nat.clog 2 N + 2

/-- Input bit-length of the Ramsey compression circuit on `N` vertices. -/
@[expose] def ramseyInLen (N : ℕ) : ℕ :=
  1 + ramseyK N * Nat.clog 2 N + (numEdges N - numEdges (ramseyK N))

private theorem ramseyInLen_pos (N : ℕ) : 0 < ramseyInLen N := by
  unfold ramseyInLen; omega

/-- `y` encodes an explicit Ramsey graph on `N` vertices: whenever `N ≥ 16`, `y` has length
`N * (N - 1) / 2` and `graphOfAdjBits N y` contains neither a clique nor an independent set of
size `2 * ⌈log₂ N⌉ + 2`. -/
@[expose] def IsRamseyAdjBits (N : ℕ) (y : List Bool) : Prop :=
  16 ≤ N →
    y.length = numEdges N ∧
    (graphOfAdjBits N y).CliqueFree (ramseyK N) ∧
    (graphOfAdjBits N y).IndepSetFree (ramseyK N)

private theorem two_mul_add_two_le_two_pow_pred {b : ℕ} (hb : 5 ≤ b) :
    2 * b + 2 ≤ 2 ^ (b - 1) + 1 := by
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases hm : 5 ≤ m
    · have ihm := ih hm
      have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      omega
    · have : m = 4 := by omega
      subst this
      decide

private theorem ramsey_params_valid {N : ℕ} (hN : 16 ≤ N) :
    4 ≤ Nat.clog 2 N ∧ ramseyK N ≤ N ∧ numEdges (ramseyK N) ≤ numEdges N ∧
      ramseyInLen N < numEdges N := by
  set b := Nat.clog 2 N
  have hb4 : 4 ≤ b := by
    have h8 : 2 ^ 3 < N := by omega
    have hlt := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr h8
    omega
  have hpowPred : 2 ^ (b - 1) < N :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
  have hkLeN : ramseyK N ≤ N := by
    change 2 * b + 2 ≤ N
    by_cases hb5 : 5 ≤ b
    · have h1 := two_mul_add_two_le_two_pow_pred hb5
      omega
    · have hb4eq : b = 4 := by omega
      rw [hb4eq]
      omega
  have hKleM : numEdges (ramseyK N) ≤ numEdges N := numEdges_mono hkLeN
  have hKval : numEdges (ramseyK N) = 2 * b * b + 3 * b + 1 := by
    change (2 * b + 2) * (2 * b + 2 - 1) / 2 = 2 * b * b + 3 * b + 1
    have hprod : (2 * b + 2) * (2 * b + 2 - 1) = 2 * (2 * b * b + 3 * b + 1) := by
      have : 2 * b + 2 - 1 = 2 * b + 1 := by omega
      rw [this]; ring
    rw [hprod, Nat.mul_div_right _ (by decide)]
  have hInLt : ramseyInLen N < numEdges N := by
    change 1 + ramseyK N * b + (numEdges N - numEdges (ramseyK N)) < numEdges N
    have h1 : 1 + ramseyK N * b = 2 * b * b + 2 * b + 1 := by
      change 1 + (2 * b + 2) * b = 2 * b * b + 2 * b + 1; ring
    omega
  exact ⟨hb4, hkLeN, hKleM, hInLt⟩

/-- Polynomial-time code generation for `addrEqCircuit`. -/
private theorem computableCircuitCode_addrEq {α : Type} {enc : α ↪ List Bool}
    {m b target : α → ℕ} {bits : (a : α) → Fin (b a) → Fin (m a)}
    (hm : ComputableInPolyTime m enc encNat)
    (hb : ComputableInPolyTime b enc encUnary)
    (htarget : ComputableInPolyTime target enc encNat)
    (hbits : ComputableInPolyTime (fun q : Σ a, Fin (b a) => (bits q.1 q.2).val)
      (Circuit.encWithFinUnary enc b) encNat) :
    Circuit.ComputableCircuitCode
      (fun a => addrEqCircuit (m a) (b a) (target a) (bits a)) enc Boolean.encOp := by
  simp_rw [addrEqCircuit_eq]
  apply Circuit.computableCircuitCode_balanced hm
    (Circuit.computableCircuitCode_const and2Gate) (computableCircuitCode_constBit true hm)
  have hleaves : ComputableInPolyTime
      (fun a => List.ofFn fun k : Fin (b a) =>
        (if (target a).testBit k.val then Circuit.wiring signature (fun _ : Fin 1 => bits a k)
         else not1Gate.comp (Circuit.wiring signature fun _ : Fin 1 => bits a k)).code)
      enc (encList Boolean.encCode) := by
    apply Circuit.computableInPolyTime_ofFn_unary hb
    let encQ := Circuit.encWithFinUnary enc b
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := encQ))
    have hkU := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := encQ))
    have hmQ := hm.comp hfst
    have hcond := computableInPolyTime_testBit.comp ((htarget.comp hfst).prod hkU)
    have hwire : Circuit.ComputableCircuitCode
        (fun q : Σ a, Fin (b a) => Circuit.wiring signature fun _ : Fin 1 => bits q.1 q.2)
        encQ Boolean.encOp := by
      apply Circuit.computableCircuitCode_wiring (.const 1)
      exact hbits.comp (Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary encQ fun _ => 1)))
    have hneg := Circuit.computableCircuitCode_comp hmQ
      (Circuit.computableCircuitCode_const not1Gate) hwire
    have hite := ComputableInPolyTime.ite' hcond
      hwire.computableInPolyTime hneg.computableInPolyTime
    refine hite.of_enc_eq fun q => ?_
    congr 1
    by_cases h : (target q.1).testBit q.2.val = true <;> simp [h]
  refine hleaves.of_enc_eq fun a => ?_
  congr 1
  simp [List.map_ofFn]
  rfl

/-- Test whether the `i`-th `b`-bit vertex word in the Ramsey compression input equals `target`. -/
private def wEqCircuit (N i target : ℕ) : Circuit signature (ramseyInLen N) 1 :=
  addrEqCircuit (ramseyInLen N) (Nat.clog 2 N) target fun j =>
    if h : 1 + i * Nat.clog 2 N + j.val < ramseyInLen N then
      ⟨1 + i * Nat.clog 2 N + j.val, h⟩
    else ⟨0, ramseyInLen_pos N⟩

private theorem computableCircuitCode_wEq {α : Type} {enc : α ↪ List Bool}
    {N i target : α → ℕ}
    (hN : ComputableInPolyTime N enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (htarget : ComputableInPolyTime target enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => wEqCircuit (N a) (i a) (target a))
      enc Boolean.encOp := by
  have hb := (ComputableInPolyTime.unary_clog_const 2).comp hN
  have hk := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hb)
    (.const 2)
  have hM := ComputableInPolyTime.unary_div'
    (ComputableInPolyTime.unary_mul' hN (ComputableInPolyTime.unary_sub' hN (.const 1))) (.const 2)
  have hK := ComputableInPolyTime.unary_div'
    (ComputableInPolyTime.unary_mul' hk (ComputableInPolyTime.unary_sub' hk (.const 1))) (.const 2)
  have hLU : ComputableInPolyTime (fun a => ramseyInLen (N a)) enc encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (.const 1) (ComputableInPolyTime.unary_mul' hk hb))
      (ComputableInPolyTime.unary_sub' hM hK)
  have hLB := ComputableInPolyTime.unary_to_binary.comp hLU
  unfold wEqCircuit
  apply computableCircuitCode_addrEq hLB hb (ComputableInPolyTime.unary_to_binary.comp htarget)
  let encJ := Circuit.encWithFinUnary enc (fun a => Nat.clog 2 (N a))
  have hfst := Circuit.computableInPolyTime_withFinUnary_fst
    (ComputableInPolyTime.id' (encIn := encJ))
  have hj := Circuit.computableInPolyTime_withFinUnary_val
    (ComputableInPolyTime.id' (encIn := encJ))
  have hoff := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (.const 1)
      (ComputableInPolyTime.unary_mul' (hi.comp hfst) (hb.comp hfst))) hj
  have hite := ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_lt.comp (hoff.prod (hLU.comp hfst))) hoff (.const 0)
  refine (ComputableInPolyTime.unary_to_binary.comp hite).of_enc_eq fun x => ?_
  congr 1
  by_cases h : 1 + i x.1 * Nat.clog 2 (N x.1) + x.2.val < ramseyInLen (N x.1) <;> simp [h]

/-- 1-layer parallel involution indicator circuit: outputs `true` iff `τ(u) = r`, where `τ`
simultaneously swaps each `i < k` with `w_i` (when `w` is an injection mapping `{0..k-1}` onto
a `k`-set `S` while fixing `i ∈ S ∩ {0..k-1}`). -/
private def tauBitCircuit (N u r : ℕ) : Circuit signature (ramseyInLen N) 1 :=
  let k := ramseyK N
  if u < k then wEqCircuit N u r
  else if r < k then wEqCircuit N r u
  else if r = u then
    not1Gate.comp (muxOneHotCircuit
      (fun i : Fin k => wEqCircuit N i.val u)
      (fun _ => constBitCircuit (ramseyInLen N) true))
  else constBitCircuit (ramseyInLen N) false

private theorem computableCircuitCode_tauBit {α : Type} {enc : α ↪ List Bool}
    {N u r : α → ℕ}
    (hN : ComputableInPolyTime N enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => tauBitCircuit (N a) (u a) (r a))
      enc Boolean.encOp := by
  have hb := (ComputableInPolyTime.unary_clog_const 2).comp hN
  have hk := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hb)
    (.const 2)
  have hM := ComputableInPolyTime.unary_div'
    (ComputableInPolyTime.unary_mul' hN (ComputableInPolyTime.unary_sub' hN (.const 1))) (.const 2)
  have hK := ComputableInPolyTime.unary_div'
    (ComputableInPolyTime.unary_mul' hk (ComputableInPolyTime.unary_sub' hk (.const 1))) (.const 2)
  have hLU : ComputableInPolyTime (fun a => ramseyInLen (N a)) enc encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (.const 1) (ComputableInPolyTime.unary_mul' hk hb))
      (ComputableInPolyTime.unary_sub' hM hK)
  have hLB := ComputableInPolyTime.unary_to_binary.comp hLU
  have hbr1 := computableCircuitCode_wEq hN hu hr
  have hbr2 := computableCircuitCode_wEq hN hr hu
  have hbr3 : Circuit.ComputableCircuitCode
      (fun a => not1Gate.comp (muxOneHotCircuit
        (fun i : Fin (ramseyK (N a)) => wEqCircuit (N a) i.val (u a))
        (fun _ => constBitCircuit (ramseyInLen (N a)) true))) enc Boolean.encOp := by
    apply Circuit.computableCircuitCode_comp hLB (Circuit.computableCircuitCode_const not1Gate)
    apply computableCircuitCode_muxOneHot hLB hk
    · let encI := Circuit.encWithFinUnary enc (fun a => ramseyK (N a))
      have hfst := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn := encI))
      have hi := Circuit.computableInPolyTime_withFinUnary_val
        (ComputableInPolyTime.id' (encIn := encI))
      exact computableCircuitCode_wEq (hN.comp hfst) hi (hu.comp hfst)
    · let encI := Circuit.encWithFinUnary enc (fun a => ramseyK (N a))
      have hfst := Circuit.computableInPolyTime_withFinUnary_fst
        (ComputableInPolyTime.id' (encIn := encI))
      exact computableCircuitCode_constBit true (hLB.comp hfst)
  have hbr4 := computableCircuitCode_constBit false hLB
  have hite3 := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hr hu)
    hbr3.computableInPolyTime hbr4.computableInPolyTime
  have hite2 := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt.comp (hr.prod hk))
    hbr2.computableInPolyTime hite3
  have hite1 := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt.comp (hu.prod hk))
    hbr1.computableInPolyTime hite2
  apply Circuit.computableCircuitCode_of_computableInPolyTime
  refine hite1.of_enc_eq fun a => ?_
  congr 1
  unfold tauBitCircuit ramseyK
  dsimp only [Function.comp_apply]
  by_cases h1 : u a < 2 * Nat.clog 2 (N a) + 2 <;>
    by_cases h2 : r a < 2 * Nat.clog 2 (N a) + 2 <;>
    by_cases h3 : r a = u a <;>
    simp [h1, h2, h3]

/-- Ramsey compression circuit on `N` vertices (`ramseyInLen N` inputs, `numEdges N` outputs). -/
private def ramseyCompressCircuit (N : ℕ) : Circuit signature (ramseyInLen N) (numEdges N) :=
  let M := numEdges N
  let k := ramseyK N
  let b := Nat.clog 2 N
  let K := numEdges k
  let L := ramseyInLen N
  let pairs := edgePairsList N
  Circuit.pi fun e : Fin M =>
    let uv := pairs.getD e.val (0, 0)
    let sel : Fin M → Circuit signature L 1 := fun f =>
      let pq := pairs.getD f.val (0, 0)
      or2Gate.comp
        ((and2Gate.comp ((tauBitCircuit N uv.1 pq.1).append (tauBitCircuit N uv.2 pq.2))).append
         (and2Gate.comp ((tauBitCircuit N uv.1 pq.2).append (tauBitCircuit N uv.2 pq.1))))
    let vals : Fin M → Circuit signature L 1 := fun f =>
      Circuit.wiring signature fun _ : Fin 1 =>
        if f.val < K then ⟨0, ramseyInLen_pos N⟩
        else if hlt : 1 + k * b + (f.val - K) < L then ⟨1 + k * b + (f.val - K), hlt⟩
        else ⟨0, ramseyInLen_pos N⟩
    muxOneHotCircuit sel vals

private theorem computableCircuitCode_ramseyCompress :
    Circuit.ComputableCircuitCode ramseyCompressCircuit encUnary Boolean.encOp := by
  have hN := ComputableInPolyTime.id' (encIn := encUnary)
  have hb := (ComputableInPolyTime.unary_clog_const 2).comp hN
  have hk := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hb)
    (.const 2)
  have hM : ComputableInPolyTime numEdges encUnary encUnary :=
    ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.unary_mul' hN (ComputableInPolyTime.unary_sub' hN (.const 1)))
        (.const 2)
  have hK : ComputableInPolyTime (fun N => numEdges (ramseyK N)) encUnary encUnary :=
    hM.comp hk
  have hLU : ComputableInPolyTime ramseyInLen encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (.const 1) (ComputableInPolyTime.unary_mul' hk hb))
      (ComputableInPolyTime.unary_sub' hM hK)
  have hLB := ComputableInPolyTime.unary_to_binary.comp hLU
  unfold ramseyCompressCircuit
  apply Circuit.computableCircuitCode_pi hLB hM
  let encE := Circuit.encWithFinUnary encUnary numEdges
  have hNE := Circuit.computableInPolyTime_withFinUnary_fst
    (ComputableInPolyTime.id' (encIn := encE))
  have heU := Circuit.computableInPolyTime_withFinUnary_val
    (ComputableInPolyTime.id' (encIn := encE))
  have hLBE := hLB.comp hNE
  have hME := hM.comp hNE
  apply computableCircuitCode_muxOneHot hLBE hME
  · let encF := Circuit.encWithFinUnary encE (fun q => numEdges q.1)
    have hfstF := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := encF))
    have hfU := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := encF))
    have hNF := hNE.comp hfstF
    have hLBF := hLBE.comp hfstF
    have hpairsF := computableInPolyTime_edgePairsList.comp hNF
    have huv := ComputableInPolyTime.listGetDWithInput hpairsF (heU.comp hfstF) (0, 0)
    have hpq := ComputableInPolyTime.listGetDWithInput hpairsF hfU (0, 0)
    have ht1 := computableCircuitCode_tauBit hNF huv.fst' hpq.fst'
    have ht2 := computableCircuitCode_tauBit hNF huv.snd' hpq.snd'
    have ht3 := computableCircuitCode_tauBit hNF huv.fst' hpq.snd'
    have ht4 := computableCircuitCode_tauBit hNF huv.snd' hpq.fst'
    exact Circuit.computableCircuitCode_comp hLBF (Circuit.computableCircuitCode_const or2Gate)
      (Circuit.computableCircuitCode_append hLBF
        (Circuit.computableCircuitCode_comp hLBF (Circuit.computableCircuitCode_const and2Gate)
          (Circuit.computableCircuitCode_append hLBF ht1 ht2))
        (Circuit.computableCircuitCode_comp hLBF (Circuit.computableCircuitCode_const and2Gate)
          (Circuit.computableCircuitCode_append hLBF ht3 ht4)))
  · let encF := Circuit.encWithFinUnary encE (fun q => numEdges q.1)
    have hfstF := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := encF))
    have hfU := Circuit.computableInPolyTime_withFinUnary_val
      (ComputableInPolyTime.id' (encIn := encF))
    have hNF := hNE.comp hfstF
    apply Circuit.computableCircuitCode_wiring (.const 1)
    let enc1 := Circuit.encWithFinUnary encF (fun _ => 1)
    have hfst1 := Circuit.computableInPolyTime_withFinUnary_fst
      (ComputableInPolyTime.id' (encIn := enc1))
    have hN1 := hNF.comp hfst1
    have hf1 := hfU.comp hfst1
    have hK1 := hK.comp hN1
    have hk1 := hk.comp hN1
    have hb1 := hb.comp hN1
    have hLU1 := hLU.comp hN1
    have hoff := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (.const 1) (ComputableInPolyTime.unary_mul' hk1 hb1))
      (ComputableInPolyTime.unary_sub' hf1 hK1)
    have hinner := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt.comp (hoff.prod hLU1))
      hoff (.const 0)
    have houter := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt.comp (hf1.prod hK1))
      (.const 0) hinner
    refine (ComputableInPolyTime.unary_to_binary.comp houter).of_enc_eq fun x => ?_
    congr 1
    dsimp only [Function.comp_apply]
    unfold ramseyK
    by_cases h1 : x.1.2.val < numEdges (2 * Nat.clog 2 x.1.1.1 + 2)
    · simp [h1]
    · by_cases h2 : 1 + (2 * Nat.clog 2 x.1.1.1 + 2) * Nat.clog 2 x.1.1.1 +
          (x.1.2.val - numEdges (2 * Nat.clog 2 x.1.1.1 + 2)) < ramseyInLen x.1.1.1 <;>
        simp [h1, h2]

/-- Construct the parallel-involution witnesses `w : Fin k → Fin N` for any `k`-element subset
`S ⊆ Fin N` (`k ≤ N`). -/
private theorem exists_involution_witness {N k : ℕ} (hkN : k ≤ N) (S : Finset (Fin N))
    (hScard : S.card = k) :
    ∃ w : Fin k → Fin N,
      Function.Injective w ∧
      (∀ i : Fin k, w i ∈ S) ∧
      (∀ i : Fin k, (w i).val = i.val ∨ k ≤ (w i).val) := by
  classical
  let emb : Fin k ↪ Fin N := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkN⟩,
    fun _ _ h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)⟩
  let I_stay : Finset (Fin k) := univ.filter fun i => emb i ∈ S
  let I_move : Finset (Fin k) := univ.filter fun i => emb i ∉ S
  let S_in : Finset (Fin N) := S.filter fun v => v.val < k
  let S_out : Finset (Fin N) := S.filter fun v => k ≤ v.val
  have hSinCard : S_in.card = I_stay.card := by
    have hmap : I_stay.map emb = S_in := by
      ext v
      simp only [mem_map, mem_filter, mem_univ, true_and, I_stay, S_in, emb]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.isLt⟩
      · rintro ⟨hv, hlt⟩; exact ⟨⟨v.val, hlt⟩, hv, rfl⟩
    rw [← hmap, card_map]
  have hSsplit : S_in.card + S_out.card = k := by
    rw [← hScard]
    have h1 := card_filter_add_card_filter_not (s := S) (fun v : Fin N => v.val < k)
    have h2 : S.filter (fun v : Fin N => ¬ v.val < k) = S_out := by
      ext v; simp [S_out, not_lt]
    rw [h2] at h1
    exact h1
  have hIsplit : I_stay.card + I_move.card = k := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
      (fun i : Fin k => emb i ∈ S)
    simpa [I_stay, I_move] using h1
  have hcardEq : I_move.card = S_out.card := by omega
  let φ : {i // i ∈ I_move} ≃ {v // v ∈ S_out} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hcardEq])
  let w : Fin k → Fin N := fun i =>
    if h : emb i ∈ S then emb i else (φ ⟨i, by simp [I_move, h]⟩).1
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i₁ i₂ heq
    by_cases h1 : emb i₁ ∈ S <;> by_cases h2 : emb i₂ ∈ S
    · simp only [w, h1, h2, ↓reduceDIte] at heq
      exact emb.injective heq
    · exfalso
      simp only [w, h1, h2, ↓reduceDIte] at heq
      have hge : k ≤ (φ ⟨i₂, by simp [I_move, h2]⟩).1.val := (mem_filter.mp (φ _).2).2
      have hlt : (emb i₁).val < k := i₁.isLt
      rw [heq] at hlt; omega
    · exfalso
      simp only [w, h1, h2, ↓reduceDIte] at heq
      have hge : k ≤ (φ ⟨i₁, by simp [I_move, h1]⟩).1.val := (mem_filter.mp (φ _).2).2
      have hlt : (emb i₂).val < k := i₂.isLt
      rw [← heq] at hlt; omega
    · simp only [w, h1, h2, ↓reduceDIte] at heq
      have hsub : φ ⟨i₁, by simp [I_move, h1]⟩ = φ ⟨i₂, by simp [I_move, h2]⟩ :=
        Subtype.ext heq
      exact congrArg Subtype.val (φ.injective hsub)
  · intro i
    by_cases h : emb i ∈ S
    · simp [w, h]
    · simp only [w, h, ↓reduceDIte]
      exact (mem_filter.mp (φ ⟨i, by simp [I_move, h]⟩).2).1
  · intro i
    by_cases h : emb i ∈ S
    · left; simp only [w, h, ↓reduceDIte]; rfl
    · right; simp only [w, h, ↓reduceDIte]
      exact (mem_filter.mp (φ ⟨i, by simp [I_move, h]⟩).2).2

/-- Every graph on `N ≥ 16` vertices with a monochromatic `ramseyK N`-set lies in the image of
`ramseyCompressCircuit N`. -/
private theorem ramseyCompressCircuit_covers_monochromatic {N : ℕ} (hN : 16 ≤ N)
    (y : List Bool) (hyLen : y.length = numEdges N) (color : Bool)
    (S : Finset (Fin N)) (hScard : S.card = ramseyK N)
    (hmono : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      y.getD (triIdx (min u.val v.val) (max u.val v.val)) false = color) :
    ∃ x : Fin (ramseyInLen N) → Bool,
      List.ofFn ((ramseyCompressCircuit N).eval interpretation x) = y := by
  classical
  obtain ⟨hb4, hkN, hKM, hInLt⟩ := ramsey_params_valid hN
  set k := ramseyK N
  set b := Nat.clog 2 N
  set M := numEdges N
  set K := numEdges k
  set L := ramseyInLen N
  have hNb : N ≤ 2 ^ b := Nat.le_pow_clog (by decide) N
  obtain ⟨w, hwInj, hwMem, hwSplit⟩ := exists_involution_witness hkN S hScard
  let τ : Fin N → Fin N := fun u =>
    if hu : u.val < k then w ⟨u.val, hu⟩
    else if h : ∃ i : Fin k, w i =
      u then ⟨(Classical.choose h).val, lt_of_lt_of_le (Classical.choose h).isLt hkN⟩
    else u
  have hτInvol : ∀ u : Fin N, τ (τ u) = u := by
    intro u
    by_cases hu : u.val < k
    · rcases hwSplit ⟨u.val, hu⟩ with heq | hge
      · have hwEq : w ⟨u.val, hu⟩ = u := Fin.ext heq
        simp only [τ, hu, ↓reduceDIte, hwEq]
      · have hnotLt : ¬ (w ⟨u.val, hu⟩).val < k := by omega
        have hex : ∃ i : Fin k, w i = w ⟨u.val, hu⟩ := ⟨⟨u.val, hu⟩, rfl⟩
        have hch : Classical.choose hex = ⟨u.val, hu⟩ := hwInj (Classical.choose_spec hex)
        simp only [τ, hu, ↓reduceDIte, hnotLt, hex, hch]
    · by_cases hex : ∃ i : Fin k, w i = u
      · have hchLt : (Classical.choose hex).val < k := (Classical.choose hex).isLt
        have hτu : τ u = ⟨(Classical.choose hex).val, lt_of_lt_of_le hchLt hkN⟩ := by
          simp only [τ, hu, ↓reduceDIte, hex]
        rw [hτu]
        simp only [τ, hchLt, ↓reduceDIte]
        exact Classical.choose_spec hex
      · simp only [τ, hu, ↓reduceDIte, hex]
  have hτInj : Function.Injective τ := Function.Involutive.injective hτInvol
  let x : Fin L → Bool := fun idx =>
    if idx.val = 0 then color
    else if idx.val < 1 + k * b then
      let pos := idx.val - 1
      let i := pos / b
      let j := pos % b
      if hi : i < k then (w ⟨i, hi⟩).val.testBit j else false
    else
      let f := K + (idx.val - (1 + k * b))
      let pq := (edgePairsList N).getD f (0, 0)
      if hp : pq.1 < N then
        if hq : pq.2 < N then
          let a := τ ⟨pq.1, hp⟩
          let a' := τ ⟨pq.2, hq⟩
          y.getD (triIdx (min a.val a'.val) (max a.val a'.val)) false
        else false
      else false
  have hwEqEval : ∀ (i : Fin k) (target : Fin N),
      (wEqCircuit N i.val target.val).eval interpretation x 0 = decide (w i = target) := by
    intro i target
    unfold wEqCircuit
    have hbits : ∀ j : Fin b,
        x (if h : 1 + i.val * b + j.val < L then ⟨1 + i.val * b + j.val, h⟩
          else ⟨0, ramseyInLen_pos N⟩) = (w i).val.testBit j.val := by
      intro j
      have hmul : i.val * b + j.val < k * b := by
        have h1 : (i.val + 1) * b ≤ k * b := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hltL : 1 + i.val * b + j.val < L := by
        change 1 + i.val * b + j.val < 1 + k * b + (numEdges N - numEdges k)
        omega
      have hpos : 1 + i.val * b + j.val - 1 = i.val * b + j.val := by omega
      have hbPos : 0 < b := by omega
      have hdiv : (i.val * b + j.val) / b = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hbPos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (i.val * b + j.val) % b = j.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      simp only [hltL, ↓reduceDIte, x, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte,
        show 1 + i.val * b + j.val < 1 + k * b by omega, hpos, hdiv, hmod, i.isLt]
    rw [eval_addrEqCircuit x (lt_of_lt_of_le (w i).isLt hNb) (lt_of_lt_of_le target.isLt hNb) hbits]
    simp [Fin.ext_iff]
  have htauEval : ∀ (u r : Fin N),
      (tauBitCircuit N u.val r.val).eval interpretation x 0 = decide (r = τ u) := by
    intro u r
    change (if u.val < k then wEqCircuit N u.val r.val
      else if r.val < k then wEqCircuit N r.val u.val
      else if r.val = u.val then
        not1Gate.comp (muxOneHotCircuit
          (fun i : Fin k => wEqCircuit N i.val u.val)
          (fun _ => constBitCircuit L true))
      else constBitCircuit L false).eval interpretation x 0 = decide (r = τ u)
    by_cases hu : u.val < k
    · simp only [hu, ↓reduceIte, τ, ↓reduceDIte]
      have hweq := hwEqEval ⟨u.val, hu⟩ r
      dsimp only at hweq
      rw [hweq]
      simp [eq_comm]
    · simp only [hu, ↓reduceIte]
      by_cases hr : r.val < k
      · simp only [hr, ↓reduceIte]
        have hweq := hwEqEval ⟨r.val, hr⟩ u
        dsimp only at hweq
        rw [hweq]
        by_cases hex : ∃ i : Fin k, w i = u
        · have hch := Classical.choose_spec hex
          simp only [τ, hu, ↓reduceDIte, hex]
          by_cases hEq : w ⟨r.val, hr⟩ = u
          · have hri : ⟨r.val, hr⟩ = Classical.choose hex := hwInj (hEq.trans hch.symm)
            have hrEq : r =
              ⟨(Classical.choose hex).val, lt_of_lt_of_le (Classical.choose hex).isLt hkN⟩ :=
              Fin.ext (congrArg (Fin.val : Fin k → ℕ) hri)
            rw [decide_eq_true hEq, decide_eq_true hrEq]
          · have hrNe : r ≠
            ⟨(Classical.choose hex).val, lt_of_lt_of_le (Classical.choose hex).isLt hkN⟩ := by
              intro h
              apply hEq
              have hri : ⟨r.val, hr⟩ = Classical.choose hex :=
                Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
              rw [hri]; exact hch
            simp [hEq, hrNe]
        · simp only [τ, hu, ↓reduceDIte, hex]
          have hneW : w ⟨r.val, hr⟩ ≠ u := fun h => hex ⟨⟨r.val, hr⟩, h⟩
          have hneR : r ≠ u := fun h => hu (h ▸ hr)
          simp [hneW, hneR]
      · simp only [hr, ↓reduceIte]
        by_cases hru : r.val = u.val
        · have hrEqU : r = u := Fin.ext hru
          subst hrEqU
          simp only [↓reduceIte, Circuit.eval_comp, eval_not1Gate]
          by_cases hex : ∃ i : Fin k, w i = r
          · obtain ⟨i₀, hi₀⟩ := hex
            have hoh : ∀ i : Fin k, (wEqCircuit N i.val r.val).eval interpretation x 0 =
                decide (i = i₀) := fun i => by
              rw [hwEqEval i r, ← hi₀, Bool.eq_iff_iff]
              simp only [decide_eq_true_eq]
              exact ⟨fun h => hwInj h, fun h => h ▸ rfl⟩
            have hmux := eval_muxOneHotCircuit (fun i : Fin k => wEqCircuit N i.val r.val)
              (fun _ => constBitCircuit L true) x i₀ hoh
            rw [hmux, eval_constBitCircuit]
            have hex' : ∃ i : Fin k, w i = r := ⟨i₀, hi₀⟩
            have hne : r ≠ τ r := by
              simp only [τ, hu, ↓reduceDIte, hex']
              intro h
              have hlt : (Classical.choose hex').val < k := (Classical.choose hex').isLt
              have hval : r.val = (Classical.choose hex').val := congrArg Fin.val h
              omega
            simp [hne]
          · have hallF : ∀ i : Fin k,
                (wEqCircuit N i.val r.val).eval interpretation x 0 = false :=
              fun i => by rw [hwEqEval i r]; exact decide_eq_false (fun h => hex ⟨i, h⟩)
            have hmuxF := eval_muxOneHotCircuit_all_false
              (fun i : Fin k => wEqCircuit N i.val r.val) (fun _ => constBitCircuit L true) x hallF
            rw [hmuxF]
            simp [τ, hu, hex]
        · simp only [hru, ↓reduceIte]
          rw [eval_constBitCircuit]
          symm
          apply decide_eq_false
          intro hEq
          by_cases hex : ∃ i : Fin k, w i = u
          · simp only [τ, hu, ↓reduceDIte, hex] at hEq
            have hlt : (Classical.choose hex).val < k := (Classical.choose hex).isLt
            have hval : r.val = (Classical.choose hex).val := congrArg Fin.val hEq
            omega
          · simp only [τ, hu, ↓reduceDIte, hex] at hEq
            exact hru (congrArg Fin.val hEq)
  refine ⟨x, List.ext_getElem (by simp [M, hyLen]) fun e he1 he2 => ?_⟩
  have heM : e < M := by simpa using he1
  rw [List.getElem_ofFn]
  change (ramseyCompressCircuit N).eval interpretation x ⟨e, heM⟩ = y[e]'he2
  unfold ramseyCompressCircuit
  dsimp only
  rw [Circuit.eval_pi]
  dsimp only
  obtain ⟨huvLt, hvN, huvTri⟩ := edgePairsList_spec N e heM
  set u : Fin N := ⟨((edgePairsList N).getD e (0, 0)).1, lt_trans huvLt hvN⟩
  set v : Fin N := ⟨((edgePairsList N).getD e (0, 0)).2, hvN⟩
  have huvNe : u ≠ v := fun h => by
    have hval : u.val = v.val := congrArg Fin.val h
    dsimp only [u, v] at hval
    omega
  have hτNe : τ u ≠ τ v := fun h => huvNe (hτInj h)
  set pVal := min (τ u).val (τ v).val
  set qVal := max (τ u).val (τ v).val
  have hpqLt : pVal < qVal := by
    have : (τ u).val ≠ (τ v).val := fun h => hτNe (Fin.ext h)
    omega
  have hqN : qVal < N := max_lt (τ u).isLt (τ v).isLt
  have hfStarLt : triIdx pVal qVal < M := triIdx_lt_numEdges hpqLt hqN
  let fStar : Fin M := ⟨triIdx pVal qVal, hfStarLt⟩
  have hevOr : ∀ c₁ c₂ : Circuit signature L 1,
      (or2Gate.comp (c₁.append c₂)).eval interpretation x 0 =
        (c₁.eval interpretation x 0 || c₂.eval interpretation x 0) := fun c₁ c₂ => by
    rw [Circuit.eval_comp, eval_or2Gate, Circuit.eval_append]
    have ha0 : Fin.append (c₁.eval interpretation x) (c₂.eval interpretation x) 0 =
        c₁.eval interpretation x 0 := Fin.append_left _ _ 0
    have ha1 : Fin.append (c₁.eval interpretation x) (c₂.eval interpretation x) 1 =
        c₂.eval interpretation x 0 := Fin.append_right _ _ 0
    rw [ha0, ha1]
  have hevAnd : ∀ c₁ c₂ : Circuit signature L 1,
      (and2Gate.comp (c₁.append c₂)).eval interpretation x 0 =
        (c₁.eval interpretation x 0 && c₂.eval interpretation x 0) := fun c₁ c₂ => by
    rw [Circuit.eval_comp, eval_and2Gate, Circuit.eval_append]
    have ha0 : Fin.append (c₁.eval interpretation x) (c₂.eval interpretation x) 0 =
        c₁.eval interpretation x 0 := Fin.append_left _ _ 0
    have ha1 : Fin.append (c₁.eval interpretation x) (c₂.eval interpretation x) 1 =
        c₂.eval interpretation x 0 := Fin.append_right _ _ 0
    rw [ha0, ha1]
  have hselOH : ∀ f : Fin M,
      (or2Gate.comp
        ((and2Gate.comp ((tauBitCircuit N u.val ((edgePairsList N).getD f.val (0, 0)).1).append
          (tauBitCircuit N v.val ((edgePairsList N).getD f.val (0, 0)).2))).append
         (and2Gate.comp ((tauBitCircuit N u.val ((edgePairsList N).getD f.val (0, 0)).2).append
          (tauBitCircuit N v.val ((edgePairsList N).getD f.val (0, 0)).1))))).eval
        interpretation x 0 = decide (f = fStar) := by
    intro f
    obtain ⟨hpqF, hqNF, htriF⟩ := edgePairsList_spec N f.val f.isLt
    let pF : Fin N := ⟨((edgePairsList N).getD f.val (0, 0)).1, lt_trans hpqF hqNF⟩
    let qF : Fin N := ⟨((edgePairsList N).getD f.val (0, 0)).2, hqNF⟩
    rw [hevOr, hevAnd, hevAnd, htauEval u pF, htauEval v qF, htauEval u qF, htauEval v pF]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff, fStar]
    constructor
    · rintro (⟨hpEq, hqEq⟩ | ⟨hqEq, hpEq⟩)
      · have h1 : pVal = pF.val := by
          dsimp only [pVal]; rw [← hpEq, ← hqEq]; exact Nat.min_eq_left hpqF.le
        have h2 : qVal = qF.val := by
          dsimp only [qVal]; rw [← hpEq, ← hqEq]; exact Nat.max_eq_right hpqF.le
        rw [h1, h2]; exact htriF.symm
      · have h1 : pVal = pF.val := by
          dsimp only [pVal]; rw [← hqEq, ← hpEq]; exact Nat.min_eq_right hpqF.le
        have h2 : qVal = qF.val := by
          dsimp only [qVal]; rw [← hqEq, ← hpEq]; exact Nat.max_eq_left hpqF.le
        rw [h1, h2]; exact htriF.symm
    · intro hfEq
      have hpair := edgePairsList_getD N pVal qVal hpqLt hqN
      rw [← hfEq] at hpair
      have h1 : pF.val = pVal := congrArg Prod.fst hpair
      have h2 : qF.val = qVal := congrArg Prod.snd hpair
      by_cases hle : (τ u).val ≤ (τ v).val
      · left
        have hp' : pVal = (τ u).val := Nat.min_eq_left hle
        have hq' : qVal = (τ v).val := Nat.max_eq_right hle
        exact ⟨by omega, by omega⟩
      · right
        have hp' : pVal = (τ v).val := Nat.min_eq_right (by omega)
        have hq' : qVal = (τ u).val := Nat.max_eq_left (by omega)
        exact ⟨by omega, by omega⟩
  rw [eval_muxOneHotCircuit _ _ x fStar hselOH, Circuit.eval_wiring]
  change x (if fStar.val < K then ⟨0, ramseyInLen_pos N⟩
    else if hlt : 1 + k * b + (fStar.val - K) < L then ⟨1 + k * b + (fStar.val - K), hlt⟩
    else ⟨0, ramseyInLen_pos N⟩) = y[e]'he2
  have hyGet : y[e]'he2 = y.getD (triIdx (min u.val v.val) (max u.val v.val)) false := by
    have hminU : min u.val v.val = u.val := Nat.min_eq_left huvLt.le
    have hmaxV : max u.val v.val = v.val := Nat.max_eq_right huvLt.le
    rw [hminU, hmaxV, huvTri, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he2,
      Option.getD_some]
  rw [hyGet]
  by_cases hfK : fStar.val < K
  · simp only [hfK, ↓reduceIte, x]
    have hqLtK : qVal < k := (triIdx_lt_iff hpqLt).mp hfK
    have hpLtK : pVal < k := lt_trans hpqLt hqLtK
    have hτuLt : (τ u).val < k := lt_of_le_of_lt (le_max_left _ _) hqLtK
    have hτvLt : (τ v).val < k := lt_of_le_of_lt (le_max_right _ _) hqLtK
    have huMem : u ∈ S := by
      have h1 := hτInvol u
      rw [← h1]
      simp only [τ, hτuLt, ↓reduceDIte]
      exact hwMem ⟨(τ u).val, hτuLt⟩
    have hvMem : v ∈ S := by
      have h1 := hτInvol v
      rw [← h1]
      simp only [τ, hτvLt, ↓reduceDIte]
      exact hwMem ⟨(τ v).val, hτvLt⟩
    exact (hmono u huMem v hvMem huvNe).symm
  · have hidxLt : 1 + k * b + (fStar.val - K) < L := by
      change 1 + k * b + (fStar.val - K) < 1 + k * b + (M - K)
      have := fStar.isLt
      omega
    have hnot0 : 1 + k * b + (fStar.val - K) ≠ 0 := by omega
    have hnotSmall : ¬ 1 + k * b + (fStar.val - K) < 1 + k * b := by omega
    simp only [hfK, ↓reduceIte, hidxLt, ↓reduceDIte, x, hnot0, hnotSmall]
    have hfBack : K + (1 + k * b + (fStar.val - K) - (1 + k * b)) = fStar.val := by omega
    rw [hfBack]
    have hpair := edgePairsList_getD N pVal qVal hpqLt hqN
    have hpN : pVal < N := lt_trans hpqLt hqN
    simp only [fStar, hpair, hpN, hqN, ↓reduceDIte]
    have hset : (min (τ ⟨pVal, hpN⟩).val (τ ⟨qVal, hqN⟩).val = min u.val v.val ∧
        max (τ ⟨pVal, hpN⟩).val (τ ⟨qVal, hqN⟩).val = max u.val v.val) := by
      by_cases hle : (τ u).val ≤ (τ v).val
      · have hp' : (⟨pVal, hpN⟩ : Fin N) = τ u := Fin.ext (Nat.min_eq_left hle)
        have hq' : (⟨qVal, hqN⟩ : Fin N) = τ v := Fin.ext (Nat.max_eq_right hle)
        rw [hp', hq', hτInvol u, hτInvol v]
        exact ⟨rfl, rfl⟩
      · have hp' : (⟨pVal, hpN⟩ : Fin N) = τ v := Fin.ext (Nat.min_eq_right (by omega))
        have hq' : (⟨qVal, hqN⟩ : Fin N) = τ u := Fin.ext (Nat.max_eq_left (by omega))
        rw [hp', hq', hτInvol u, hτInvol v]
        exact ⟨min_comm _ _, max_comm _ _⟩
    rw [hset.1, hset.2]

/-- Expanding De Morgan circuit instance for explicit Ramsey graphs on `N` vertices. -/
private def ramseyCircuitInst (N : ℕ) : CircuitInst :=
  if 16 ≤ N then
    ⟨(ramseyInLen N, numEdges N), ramseyCompressCircuit N⟩
  else
    ⟨(0, 1), constBitCircuit 0 false⟩

private theorem computableInPolyTime_ramseyCircuitInst :
    ComputableInPolyTime ramseyCircuitInst encUnary encCircuitInst := by
  have hN := ComputableInPolyTime.id' (encIn := encUnary)
  have hb := (ComputableInPolyTime.unary_clog_const 2).comp hN
  have hk := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hb)
    (.const 2)
  have hM : ComputableInPolyTime numEdges encUnary encUnary :=
    ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.unary_mul' hN (ComputableInPolyTime.unary_sub' hN (.const 1)))
        (.const 2)
  have hK := hM.comp hk
  have hLU : ComputableInPolyTime ramseyInLen encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (.const 1) (ComputableInPolyTime.unary_mul' hk hb))
      (ComputableInPolyTime.unary_sub' hM hK)
  have hramInst : ComputableInPolyTime
      (fun N => (⟨(ramseyInLen N, numEdges N), ramseyCompressCircuit N⟩ : CircuitInst))
      encUnary encCircuitInst :=
    ((hLU.prod hM).prod computableCircuitCode_ramseyCompress.computableInPolyTime).of_enc_eq
      fun _ => rfl
  have hcond := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 16).prod hN)
  have hite := ComputableInPolyTime.ite' hcond hramInst
    (.const ⟨(0, 1), constBitCircuit 0 false⟩)
  refine hite.of_enc_eq fun N => ?_
  congr 1
  unfold ramseyCircuitInst
  by_cases h : 16 ≤ N <;> simp [h]

/-- **Corollary 6 (Explicit Ramsey Graphs)** (`ECCC_4_4_2024.tex:109-111`): there is a
single-valued (zero-error pseudodeterministic) `FZPP^{NP}` algorithm constructing, on unary
input `N ≥ 16`, a canonical `N * (N - 1) / 2`-bit adjacency vector whose `SimpleGraph (Fin N)`
contains neither a clique nor an independent set of size `2 * ⌈log₂ N⌉ + 2`. -/
theorem singleValuedFZPPNP_ramseyGraph :
    SingleValuedFZPPNP encUnary IsRamseyAdjBits := by
  apply singleValuedFZPPNP_of_avoid_reduction ramseyCircuitInst
    computableInPolyTime_ramseyCircuitInst
  · intro N
    unfold ramseyCircuitInst
    split_ifs with h
    · exact (ramsey_params_valid h).2.2.2
    · decide
  · intro N y hni hN
    have hinst : ramseyCircuitInst N =
        ⟨(ramseyInLen N, numEdges N), ramseyCompressCircuit N⟩ := by
      unfold ramseyCircuitInst; simp [hN]
    rw [hinst] at hni
    refine ⟨hni.1, ?_, ?_⟩
    · intro S hS
      obtain ⟨x, hx⟩ := ramseyCompressCircuit_covers_monochromatic hN y hni.1 true S hS.card_eq
        fun u hu v hv hne => (hS.1 hu hv hne).2
      exact hni.2 x hx
    · intro S hS
      obtain ⟨x, hx⟩ := ramseyCompressCircuit_covers_monochromatic hN y hni.1 false S hS.card_eq
        fun u hu v hv hne => by
          cases hb : y.getD (triIdx (min u.val v.val) (max u.val v.val)) false
          · rfl
          · exact absurd ⟨hne, hb⟩ (hS.1 hu hv hne)
      exact hni.2 x hx

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses (`n ≥ 2`) -/

/-- Unconditional non-degenerate witness for `IsS2Verifier` and `S2P`: the nontrivial language
of non-empty bitstrings starting with `true` has a polynomial-time symmetric verifier with
nonzero witness length `n + 2`. -/
theorem nonvacuity_IsS2Verifier :
    let L : Set (List Bool) := {x | x.headD false = true}
    ([true, false] ∈ L ∧ [false, true] ∉ L) ∧ L ∈ S2P encBits := by
  refine ⟨⟨rfl, by simp⟩, Polynomial.X + Polynomial.C 2, fun p => p.1.headD false, ?_,
    fun a => ?_⟩
  · exact (ComputableInPolyTime.bitsGetDWithInput
      (ComputableInPolyTime.fst encBits (encPair encBits encBits)) (.const 0) false).of_enc_eq
      fun p => by cases p.1 <;> rfl
  · refine ⟨fun ha => ⟨List.replicate (a.length + 2) false, by simp, fun _ _ => ha⟩,
      fun ha => ⟨List.replicate (a.length + 2) false, by simp, fun _ _ => by
        cases h : a.headD false with
        | false => exact h
        | true => exact absurd h ha⟩⟩

/-- Unconditional non-degenerate witness for `avoidSearch` on a concrete expanding De Morgan
circuit `C : {0,1}^2 → {0,1}^3`: `[true, true, true]` is outside the image of `C`. -/
theorem nonvacuity_avoidSearch :
    ∃ c : CircuitInst, c.1 = (2, 3) ∧
      ∃ y : List Bool, avoidSearch c y ∧ IsNonImage c.2 y := by
  let C : Circuit signature 2 3 :=
    Circuit.pi ![Circuit.wiring signature (fun _ => 0),
      Circuit.wiring signature (fun _ => 1),
      constBitCircuit 2 false]
  refine ⟨⟨(2, 3), C⟩, rfl, [true, true, true], fun _ => ?_, ?_⟩
  · refine ⟨rfl, fun x hx => ?_⟩
    have h2 := congrArg (fun l : List Bool => l.getD 2 false) hx
    simp [C, Circuit.eval_pi, eval_constBitCircuit] at h2
  · refine ⟨rfl, fun x hx => ?_⟩
    have h2 := congrArg (fun l : List Bool => l.getD 2 false) hx
    simp [C, Circuit.eval_pi, eval_constBitCircuit] at h2

/-- Unconditional non-degenerate witness for `SolvesMissingString` and
`UniformDepth3MissingString` at `n = 4`, `m = 4`: the depth-3 `AC^0` circuit family from
Corollary 8 avoids all `4` input strings of length `4`. -/
theorem nonvacuity_missingString :
    ∃ (S : Depth3MissingStringSpec (fun n => if n < 2 then 0 else 2 ^ (n / 2))),
      (S.toCircuit 4).depthWith Unbounded.andOrCost ≤ 3 ∧
      SolvesMissingString 4 4
        (fun x => (S.toCircuit 4).eval Unbounded.interpretation x) := by
  obtain ⟨S, hS⟩ := missingString_depth3_AC0
  exact ⟨S, S.depthWith_toCircuit_le 4, hS 4⟩

end Papers.arxiv_2310_17762
