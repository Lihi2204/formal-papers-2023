module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Lin, "Skipping Scheme for Gate-hiding
   Garbled Circuits", arXiv:2312.02514v1, https://arxiv.org/abs/2312.02514v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02514.SecurityAnalysis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Concrete Patched `PointPermute` Garbling Scheme & Non-Vacuity Witness

Constructs a concrete patched garbling scheme `patchedPointPermuteScheme family`
(`fig:patched_garbling_scheme`, `main.tex:510-533`) on top of
`Cslib.Crypto.Garbling.PointPermute.scheme family` and proves:

* `patchedPointPermuteScheme_isCircuitScheme`: it is a valid circuit garbling scheme.
* `patchedPointPermuteScheme_correct`: it satisfies `Scheme.Correct` on every valid circuit and
  input.
* `patchedSkipEval_isSome_polyTime`: its skipping trigger test runs in deterministic polynomial
  time (`Turing.MultiTapeTM.ComputableInPolyTime`).
* `nonvacuity_patched_pointPermute_refutation`: non-vacuity witness for the Section 4.2
  refutation of Corollary `cor:security_ss` (`main.tex:912-915`), exhibiting a correct patched
  circuit scheme that fails `Scheme.PrvSimSecure phiTopo` even when the unpatched
  `PointPermute.scheme family` satisfies `Scheme.PrvSimSecure phiTopo`.
-/

public section

namespace Papers.arxiv_2312_02514

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Turing.MultiTapeTM

/-- Simple deterministic PSS gate check embedded in the patched garbled function for `and3Circuit`:
when `f = and3Circuit`, attach the two triggering wire-label pairs `(v₀, v₁)` (direct comparison on
`(k + 2)`-bit wire labels) together with the garbled output label `R` encrypted under each
triggering key pair; for circuits without skippable pairs (such as `xor3Circuit`), attach no skip
gate. -/
@[expose] def patchedFnWord (family : List Bool → List Bool → List Bool)
    (k : ℕ) (f : ValidCircuit) (coins : List Bool) : List Bool :=
  let base := PointPermute.fnWord family k f.1 coins
  let enc := PointPermute.encInfoWord k f.1 coins
  if f = and3Circuit then
    let tok00 := projectiveToken enc 3 0 false ++ projectiveToken enc 3 1 false
    let tok01 := projectiveToken enc 3 0 false ++ projectiveToken enc 3 1 true
    let outR := PointPermute.evalWord family base (projectiveEncode enc [false, false, false])
    encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits)))
      (base, (tok00, (tok01, (List.zipWith xor tok00 outR, List.zipWith xor tok01 outR))))
  else
    encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits)))
      (base, ([], ([], ([], []))))

/-- Decoder for `patchedFnWord`. -/
@[expose] def patchedFnDecoder :
    Decoder (encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits)))) :=
  .pair .bits (.pair .bits (.pair .bits (.pair .bits .bits)))

/-- Skipping evaluator `SS.Eval` for `patchedPointPermuteScheme`: tests whether the first two input
wire labels `(X₀, X₁)` match either triggering pair `tok00` or `tok01` (when nonempty) and
decrypts the corresponding ciphertext. -/
@[expose] def patchedSkipEval (F X : List Bool) : Option (List Bool) :=
  let (_, (tok00, (tok01, (ct0, ct1)))) := patchedFnDecoder.decode F
  if tok00.isEmpty then
    none
  else
    let pairX := X.take tok00.length
    if pairX = tok00 then
      some (List.zipWith xor tok00 ct0)
    else if pairX = tok01 then
      some (List.zipWith xor tok01 ct1)
    else
      none

/-- Concrete patched garbling scheme `GC^{SS}` (`fig:patched_garbling_scheme`, `main.tex:510-533`)
built directly on top of `PointPermute.scheme family`. -/
@[expose] def patchedPointPermuteScheme (family : List Bool → List Bool → List Bool) :
    Scheme ValidCircuit where
  inLen f := f.1.n
  outLen f := f.1.m
  size f := f.1.q
  ev f x := f.1.evalCirc x
  coinLen k n _ q := (n + q) * (2 * (k + 1) + 1)
  gb k f coins :=
    ⟨patchedFnWord family k f coins,
     PointPermute.encInfoWord k f.1 coins,
     PointPermute.decInfoWord f.1 coins⟩
  encode := projectiveEncode
  evalGarbled F X :=
    match patchedSkipEval F X with
    | some Y => Y
    | none => PointPermute.evalWord family (patchedFnDecoder.decode F).1 X
  decode := PointPermute.decodeWord

/-- `patchedPointPermuteScheme family` is a circuit garbling scheme. -/
theorem patchedPointPermuteScheme_isCircuitScheme (family : List Bool → List Bool → List Bool) :
    (patchedPointPermuteScheme family).IsCircuitScheme :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- The trigger test `(patchedSkipEval F X).isSome` is computable in polynomial time. -/
theorem patchedSkipEval_isSome_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => (patchedSkipEval p.1 p.2).isSome)
      (encPair encBits encBits) encBool := by
  have hdec : ComputableInPolyTime (fun p : List Bool × List Bool => patchedFnDecoder.decode p.1)
      (encPair encBits encBits)
      (encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits)))) := by
    have h1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := .fst _ _
    exact patchedFnDecoder.computableInPolyTime.comp h1
  have htok00 : ComputableInPolyTime
      (fun p : List Bool × List Bool => (patchedFnDecoder.decode p.1).2.1)
      (encPair encBits encBits) encBits := by
    have hproj : ComputableInPolyTime
        (fun x : List Bool × List Bool × List Bool × List Bool × List Bool => x.2.1)
        (encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits))))
        encBits := (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    exact hproj.comp hdec
  have htok01 : ComputableInPolyTime
      (fun p : List Bool × List Bool => (patchedFnDecoder.decode p.1).2.2.1)
      (encPair encBits encBits) encBits := by
    have hproj : ComputableInPolyTime
        (fun x : List Bool × List Bool × List Bool × List Bool × List Bool => x.2.2.1)
        (encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits))))
        encBits :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
    exact hproj.comp hdec
  have hX : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
      (encPair encBits encBits) encBits := .snd _ _
  have hlen : ComputableInPolyTime
      (fun p : List Bool × List Bool => (patchedFnDecoder.decode p.1).2.1.length)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp htok00
  have htake : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.2.take (patchedFnDecoder.decode p.1).2.1.length)
      (encPair encBits encBits) encBits :=
    hX.bitsTakeWithInput hlen
  have hemp : ComputableInPolyTime
      (fun p : List Bool × List Bool => (patchedFnDecoder.decode p.1).2.1.isEmpty)
      (encPair encBits encBits) encBool := by
    have h : (fun p : List Bool × List Bool => (patchedFnDecoder.decode p.1).2.1.isEmpty) =
        fun p => decide ((patchedFnDecoder.decode p.1).2.1 = []) := by
      funext p; cases (patchedFnDecoder.decode p.1).2.1 <;> rfl
    rw [h]
    exact htok00.decide_eq' (.const [])
  have heq0 : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        decide (p.2.take (patchedFnDecoder.decode p.1).2.1.length =
          (patchedFnDecoder.decode p.1).2.1))
      (encPair encBits encBits) encBool :=
    htake.decide_eq' htok00
  have heq1 : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        decide (p.2.take (patchedFnDecoder.decode p.1).2.1.length =
          (patchedFnDecoder.decode p.1).2.2.1))
      (encPair encBits encBits) encBool :=
    htake.decide_eq' htok01
  have heqFn : (fun p : List Bool × List Bool => (patchedSkipEval p.1 p.2).isSome) =
      fun p => if (patchedFnDecoder.decode p.1).2.1.isEmpty then false
        else if decide (p.2.take (patchedFnDecoder.decode p.1).2.1.length =
            (patchedFnDecoder.decode p.1).2.1) then true
        else decide (p.2.take (patchedFnDecoder.decode p.1).2.1.length =
            (patchedFnDecoder.decode p.1).2.2.1) := by
    funext ⟨F, X⟩
    dsimp only [patchedSkipEval]
    split_ifs <;> simp_all
  rw [heqFn]
  exact hemp.ite (.const false) (heq0.ite (.const true) heq1)

/-- Helper: the two wire labels of wire 0 in `PointPermute.encInfoWord` have different colour
bits (the last bit of each `(k + 2)`-bit label), hence are distinct for every coin string. -/
private theorem projectiveToken_and3_wire0_ne (k : ℕ) (coins : List Bool) :
    projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 false ≠
    projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 true := by
  have hlen := PointPermute.length_encInfoWord k and3Raw coins
  have hrow : ∀ j : Fin 6,
      BitString.listRow (k + 2) j.val (PointPermute.encInfoWord k and3Raw coins) =
        PointPermute.labelOf k (and3Raw.n + and3Raw.q) coins (j.val / 2)
          (j.val.testBit 0 ^^ PointPermute.permOf coins (j.val / 2)) := by
    intro j
    exact BitString.listRow_flatten_ofFn
      (fun idx : Fin 6 => PointPermute.labelOf k (3 + 2) coins (idx.val / 2)
        (idx.val.testBit 0 ^^ PointPermute.permOf coins (idx.val / 2)))
      (fun idx => PointPermute.length_labelOf k (3 + 2) coins _ _) j
  have hdiv : (PointPermute.encInfoWord k and3Raw coins).length / (2 * 3) = k + 2 := by
    rw [hlen]; change 2 * 3 * (k + 2) / (2 * 3) = k + 2; omega
  have ht0 : projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 false =
      PointPermute.labelOf k 5 coins 0 (false ^^ PointPermute.permOf coins 0) := by
    have h0 := hrow ⟨0, by decide⟩
    change BitString.listRow (k + 2) 0 (PointPermute.encInfoWord k and3Raw coins) =
      PointPermute.labelOf k 5 coins 0 (false ^^ PointPermute.permOf coins 0) at h0
    simpa [projectiveToken, hdiv] using h0
  have ht1 : projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 true =
      PointPermute.labelOf k 5 coins 0 (true ^^ PointPermute.permOf coins 0) := by
    have h1 := hrow ⟨1, by decide⟩
    change BitString.listRow (k + 2) 1 (PointPermute.encInfoWord k and3Raw coins) =
      PointPermute.labelOf k 5 coins 0 (true ^^ PointPermute.permOf coins 0) at h1
    simpa [projectiveToken, hdiv] using h1
  rw [ht0, ht1]
  intro heq
  have hlast := congrArg (fun l : List Bool => l.getD (k + 1) false) heq
  have hlenK : ∀ c : Bool, (PointPermute.keyOf k 5 coins 0 c).length = k + 1 := by
    intro c
    simp [PointPermute.keyOf, BitString.length_listRow]
  have hget : ∀ c : Bool, (PointPermute.labelOf k 5 coins 0 c).getD (k + 1) false = c := by
    intro c
    simp only [PointPermute.labelOf, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [hlenK c]), hlenK c, Nat.sub_self]
    rfl
  rw [hget, hget] at hlast
  cases hp : PointPermute.permOf coins 0 <;> simp [hp] at hlast

/-- Helper: matching wire-0 tokens force `b0 = false`. -/
private theorem projectiveToken_and3_pair_eq_false {k : ℕ} {coins : List Bool} {b0 b1 b1' : Bool}
    (h : projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 b0 ++
        projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 1 b1 =
      projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 false ++
        projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 1 b1') :
    b0 = false := by
  cases b0
  · rfl
  · exfalso
    have hlen0 : (projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 true).length =
        (projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 false).length := by
      simp [projectiveToken, BitString.length_listRow]
    exact (projectiveToken_and3_wire0_ne k coins).symm (List.append_inj_left h hlen0)

/-- Helper: bitwise XOR involution `a ⊕ (a ⊕ b) = b` whenever `b.length ≤ a.length`. -/
private theorem list_zipWith_xor_cancel_left {a b : List Bool} (hlen : b.length ≤ a.length) :
    List.zipWith xor a (List.zipWith xor a b) = b := by
  induction b generalizing a with
  | nil => simp
  | cons bh bt ih =>
    cases a with
    | nil => simp at hlen
    | cons ah at_ =>
      cases ah <;> cases bh <;> simp [ih (by simpa using hlen)]

/-- Helper: `PointPermute.evalWord` on `and3Raw` returns a bitstring of length at most `k + 2`. -/
private theorem length_evalWord_and3Raw_le (family : List Bool → List Bool → List Bool)
    (k : ℕ) (coins X : List Bool) :
    (PointPermute.evalWord family (PointPermute.fnWord family k and3Raw coins) X).length ≤
      k + 2 := by
  simp only [PointPermute.evalWord, PointPermute.fnWord, PointPermute.fnDecoder.decode_enc]
  generalize (List.ofFn fun g : Fin and3Raw.q =>
    BitString.lowBits (PointPermute.wireWidth and3Raw.n and3Raw.q) (and3Raw.A g) ++
    BitString.lowBits (PointPermute.wireWidth and3Raw.n and3Raw.q) (and3Raw.B g) ++
    (List.ofFn fun i : Fin 4 => PointPermute.rowWord family k and3Raw coins g i).flatten).flatten =
    body
  change ((List.foldl (PointPermute.evalGate family k (PointPermute.wireWidth 3 2) body)
      (BitString.listRows 3 (k + 2) X) [0, 1]).drop 4).flatten.length ≤ k + 2
  simp only [List.foldl_cons, List.foldl_nil]
  have h1 : (PointPermute.evalGate family k (PointPermute.wireWidth 3 2) body
      (BitString.listRows 3 (k + 2) X) 0).length = 4 := by
    simp [PointPermute.evalGate, BitString.length_listRows]
  conv_lhs => rw [PointPermute.evalGate]
  rw [List.drop_left' h1, List.flatten_singleton, List.length_zipWith]
  exact (Nat.min_le_left _ _).trans_eq (BitString.length_listRow (k + 2) _ _)

/-- Helper: concatenated wire-(0, 1) tokens of `and3Raw` have length `2 * (k + 2)`. -/
private theorem length_projectiveToken_and3_pair (k : ℕ) (coins : List Bool) (b0 b1 : Bool) :
    (projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 b0 ++
     projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 1 b1).length = 2 * (k + 2) := by
  have hlen := PointPermute.length_encInfoWord k and3Raw coins
  have hdiv : (PointPermute.encInfoWord k and3Raw coins).length / (2 * 3) = k + 2 := by
    rw [hlen]; change 2 * 3 * (k + 2) / (2 * 3) = k + 2; omega
  simp only [List.length_append, projectiveToken, hdiv, BitString.length_listRow]
  omega

/-- Helper: concatenated wire-(0, 1) tokens of `and3Raw` are nonempty. -/
private theorem isEmpty_projectiveToken_and3_pair (k : ℕ) (coins : List Bool) (b0 b1 : Bool) :
    (projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 b0 ++
     projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 1 b1).isEmpty = false := by
  rw [List.isEmpty_eq_false_iff]
  intro hnil
  have := length_projectiveToken_and3_pair k coins b0 b1
  simp [hnil] at this

/-- Helper: the first `2 * (k + 2)` bits of `projectiveEncode` on `and3Raw` equal wire-(0, 1)
tokens. -/
private theorem take_projectiveEncode_and3 (k : ℕ) (coins : List Bool) (b0 b1 b2 : Bool) :
    (projectiveEncode (PointPermute.encInfoWord k and3Raw coins) [b0, b1, b2]).take (2 * (k + 2)) =
      projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 b0 ++
      projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 1 b1 := by
  have hlen := PointPermute.length_encInfoWord k and3Raw coins
  have hdiv : (PointPermute.encInfoWord k and3Raw coins).length / (2 * 3) = k + 2 := by
    rw [hlen]; change 2 * 3 * (k + 2) / (2 * 3) = k + 2; omega
  simp only [projectiveEncode, List.length_cons, List.length_nil, List.range_succ,
    List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [List.take_left' (by
    simp only [List.length_append, projectiveToken, hdiv, BitString.length_listRow]; omega)]

/-- `patchedPointPermuteScheme family` satisfies `Scheme.Correct`: for every valid circuit `f` and
input `x`, decoding the evaluation of `encode e x` under the patched scheme recovers `f(x)`. -/
theorem patchedPointPermuteScheme_correct (family : List Bool → List Bool → List Bool) :
    (patchedPointPermuteScheme family).Correct := by
  intro k hk f x hx g hg
  rw [Scheme.mem_support_eval_garble_iff] at hg
  obtain ⟨coins, hcoins, rfl⟩ := hg
  have hbase : PointPermute.decodeWord (PointPermute.decInfoWord f.1 coins)
      (PointPermute.evalWord family (PointPermute.fnWord family k f.1 coins)
        (projectiveEncode (PointPermute.encInfoWord k f.1 coins) x)) = some (f.1.evalCirc x) := by
    have hmem : (PointPermute.scheme family).gb k f coins ∈
        (ProbComp.eval ((PointPermute.scheme family).garble k f)).support := by
      rw [Scheme.mem_support_eval_garble_iff]
      exact ⟨coins, hcoins, rfl⟩
    exact (PointPermute.scheme_isValid family).correct k hk f x hx _ hmem
  by_cases hf : f = and3Circuit
  · subst hf
    have hval : (and3Circuit : ConventionalCircuit) = and3Raw := rfl
    have hx3 : x.length = 3 := hx
    rcases x with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩
    · simp at hx3
    · simp at hx3
    · simp at hx3
    · have hbase0 : PointPermute.decodeWord (PointPermute.decInfoWord and3Raw coins)
          (PointPermute.evalWord family (PointPermute.fnWord family k and3Raw coins)
            (projectiveEncode (PointPermute.encInfoWord k and3Raw coins) [false, false, false])) =
          some [false] := by
        have hmem : (PointPermute.scheme family).gb k and3Circuit coins ∈
            (ProbComp.eval ((PointPermute.scheme family).garble k and3Circuit)).support := by
          rw [Scheme.mem_support_eval_garble_iff]
          exact ⟨coins, hcoins, rfl⟩
        have hc := (PointPermute.scheme_isValid family).correct k hk and3Circuit
          [false, false, false] rfl _ hmem
        simp only [PointPermute.scheme] at hc
        rw [evalCirc_and3Circuit] at hc
        exact hc
      have houtLen : (PointPermute.evalWord family (PointPermute.fnWord family k and3Raw coins)
          (projectiveEncode (PointPermute.encInfoWord k and3Raw coins)
            [false, false, false])).length ≤ 2 * (k + 2) :=
        (length_evalWord_and3Raw_le family k coins _).trans (by omega)
      simp only [patchedPointPermuteScheme, patchedFnWord, ↓reduceIte, patchedSkipEval,
        patchedFnDecoder.decode_enc, hval, isEmpty_projectiveToken_and3_pair, Bool.false_eq_true,
        length_projectiveToken_and3_pair, take_projectiveEncode_and3]
      by_cases h0 :
          projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 b0 ++
            projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 1 b1 =
          projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 false ++
            projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 1 false
      · have hb0 := projectiveToken_and3_pair_eq_false h0
        subst hb0
        simp only [h0, ↓reduceIte]
        rw [list_zipWith_xor_cancel_left
              (by rw [length_projectiveToken_and3_pair]; exact houtLen), hbase0]
        change some [false] = some (and3Circuit.1.evalCirc [false, b1, b2])
        rw [evalCirc_and3Circuit]; simp
      · by_cases h1 :
            projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 b0 ++
              projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 1 b1 =
            projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 false ++
              projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 1 true
        · have hb0 := projectiveToken_and3_pair_eq_false h1
          subst hb0
          simp only [h0, ↓reduceIte]
          simp only [h1, ↓reduceIte]
          rw [list_zipWith_xor_cancel_left
                (by rw [length_projectiveToken_and3_pair]; exact houtLen), hbase0]
          change some [false] = some (and3Circuit.1.evalCirc [false, b1, b2])
          rw [evalCirc_and3Circuit]; simp
        · simp only [h0, h1, ↓reduceIte]
          exact hbase
    · simp at hx3
  · simp only [patchedPointPermuteScheme, patchedFnWord, hf, ↓reduceIte, patchedSkipEval,
      patchedFnDecoder.decode_enc, List.isEmpty_nil]
    exact hbase

/-- **Non-vacuity & concrete `PointPermute` refutation of Corollary `cor:security_ss`
(`main.tex:912-915`)**: for every word family `family`, `patchedPointPermuteScheme family` is a
correct circuit garbling scheme that fails `PrvInd` (advantage `1`) and fails
`Scheme.PrvSimSecure phiTopo encValidCircuit encValidTopo`, whereas for every
`PseudorandomFunction family`, the unpatched `PointPermute.scheme family` satisfies
`Scheme.PrvSimSecure phiTopo encValidCircuit encValidTopo`. -/
theorem nonvacuity_patched_pointPermute_refutation
    (family : List Bool → List Bool → List Bool) :
    (patchedPointPermuteScheme family).IsCircuitScheme ∧
    (patchedPointPermuteScheme family).Correct ∧
    ¬ (patchedPointPermuteScheme family).PrvSimSecure phiTopo encValidCircuit encValidTopo ∧
    (PseudorandomFunction family →
      (PointPermute.scheme family).PrvSimSecure phiTopo encValidCircuit encValidTopo) := by
  have hval : (and3Circuit : ConventionalCircuit) = and3Raw := rfl
  have hTrig : ∀ k, 1 ≤ k →
      ∀ g ∈ (ProbComp.eval ((patchedPointPermuteScheme family).garble k and3Circuit)).support,
        (patchedSkipEval g.fn ((patchedPointPermuteScheme family).encode g.encInfo
          [false, false, false])).isSome = true := by
    intro k _ g hg
    rw [Scheme.mem_support_eval_garble_iff] at hg
    obtain ⟨coins, _, rfl⟩ := hg
    simp only [patchedPointPermuteScheme, patchedFnWord, ↓reduceIte, patchedSkipEval,
      patchedFnDecoder.decode_enc, hval, isEmpty_projectiveToken_and3_pair, Bool.false_eq_true,
      length_projectiveToken_and3_pair, take_projectiveEncode_and3]
    simp
  have hNoTrig : ∀ k, 1 ≤ k →
      ∀ g ∈ (ProbComp.eval ((patchedPointPermuteScheme family).garble k and3Circuit)).support,
        (patchedSkipEval g.fn ((patchedPointPermuteScheme family).encode g.encInfo
          [true, true, false])).isSome = false := by
    intro k _ g hg
    rw [Scheme.mem_support_eval_garble_iff] at hg
    obtain ⟨coins, _, rfl⟩ := hg
    have hneq : ∀ b1 : Bool,
        projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 true ++
        projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 1 true ≠
        projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 0 false ++
        projectiveToken (PointPermute.encInfoWord k and3Raw coins) 3 1 b1 := fun b1 h =>
      Bool.noConfusion (projectiveToken_and3_pair_eq_false h)
    simp only [patchedPointPermuteScheme, patchedFnWord, ↓reduceIte, patchedSkipEval,
      patchedFnDecoder.decode_enc, hval, isEmpty_projectiveToken_and3_pair, Bool.false_eq_true,
      length_projectiveToken_and3_pair, take_projectiveEncode_and3, hneq false, hneq true]
    rfl
  refine ⟨patchedPointPermuteScheme_isCircuitScheme family,
    patchedPointPermuteScheme_correct family,
    refute_security_ss_not_prvSimSecure (patchedPointPermuteScheme family)
      (patchedPointPermuteScheme_isCircuitScheme family)
      (fun F X => (patchedSkipEval F X).isSome)
      patchedSkipEval_isSome_polyTime hTrig hNoTrig,
    fun hprf => hprf.prvSim_pointPermute⟩

end Papers.arxiv_2312_02514
