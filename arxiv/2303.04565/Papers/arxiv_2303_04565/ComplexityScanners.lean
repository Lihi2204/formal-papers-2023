module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2303_04565.ComplexityEncoding

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polish Token Scanners and Subtree Boundary Extractors

This module constructs polynomial-time multi-stack Turing machine (`FinTM2` via
`ComputableInPolyTime`) scanners on prefix-free unary Polish bit-strings (`encodePrLuk2Form` and
`encodeFourLukProbForm`): token counters (`numTokens`), inner Belnap–Dunn subformula boundary
scanners (`bdTokenLen`), outer `PrLuk2` subtree boundary scanners (`prLuk2SubtreeEnd`), and
outer-operator Boolean masks (`outerMask`).

## Main declarations

- `Papers.«arxiv-2303.04565».numTokens`: number of unary tokens in a bit-string.
- `Papers.«arxiv-2303.04565».bdTokenLen`: token length of a `BDForm ℕ` subformula starting at a
  given token index.
- `Papers.«arxiv-2303.04565».prLuk2SubtreeEnd`: end token index of a `PrLuk2NatForm` subformula
  starting at a given token index.
- `Papers.«arxiv-2303.04565».outerMask`: Boolean mask marking outer-layer operator tokens vs.
  inner Belnap–Dunn tokens.
- `unaryUnit_eq_of_length`, `iterUnary_add_of_indep`: auxiliary unary iteration and length
  normalization lemmas used by the Polish scanners and syntactic compilers.

## Source correspondence

Supporting polynomial-time Polish parsing primitives for Theorem 5
(`\label{theorem:npcompleteness}`, `main.tex` lines 483–492).
-/

@[expose] public section

namespace Papers.arxiv_2303_04565

open Computability

section PolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
lemma pcons {f : α → Bool} {g : α → List Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons
lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
lemma plen {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))
lemma ptok {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ nthUnaryToken (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_nthUnaryToken
lemma pencNat {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeUnaryNat (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryNat
lemma pslice [Finite αΓ] (f : α → List Bool) (lo len : α → ℕ)
    (hf : ComputableInPolyTime ea id f) (hlo : ComputableInPolyTime ea unaryUnit lo)
    (hlen : ComputableInPolyTime ea unaryUnit len) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (len x)).map fun i ↦ (f x).getD (lo x + i) false) :=
  hlen.build_bool_list (pgetD (pfst.comp hf) (padd (pfst.comp hlo) psnd))

end PolyHelpers

/-! ### Section 1: Polish Token Scanners and Subtree Boundary Extractors -/

private lemma unaryUnit_eq_of_length {l : List Unit} {n : ℕ} (h : l.length = n) :
    l = unaryUnit n :=
  List.ext_getElem (by simp [h]) fun _ _ _ ↦ rfl

lemma iterUnary_add {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) (a b : ℕ) :
    iterUnary step init x (a + b) =
      iterUnary (fun p ↦ step ((p.1.1, a + p.1.2), p.2))
        (fun y ↦ iterUnary step init y a) x b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, iterUnary_succ, ih, iterUnary_succ]

private lemma iterUnary_add_of_indep {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (hindep : ∀ x a b st, step ((x, a + b), st) = step ((x, b), st))
    (init : α → List Bool) (x : α) (a b : ℕ) :
    iterUnary step init x (a + b) =
      iterUnary step (fun y ↦ iterUnary step init y a) x b := by
  rw [iterUnary_add]; congr 1; funext p; exact hindep p.1.1 a p.1.2 p.2

/-- Number of unary tokens (`false`-terminated blocks) in a bit-string. -/
def numTokens (L : List Bool) : ℕ :=
  (L.filterMap fun b ↦ if b then none else some ()).length

lemma computableInPolyTime_numTokens :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit numTokens :=
  (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode
    fun _ ↦ (unaryUnit_eq_of_length rfl).symm

lemma numTokens_flatMap_encodeUnaryNat (ts : List ℕ) :
    numTokens (ts.flatMap encodeUnaryNat) = ts.length := by
  induction ts with
  | nil => simp [numTokens]
  | cons k ts ih =>
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    simpa [numTokens, encodeUnaryNat_def, hrep] using ih

lemma numTokens_le_length (L : List Bool) : numTokens L ≤ L.length :=
  List.length_filterMap_le _ _

/-- Auxiliary stack state encoding `(need, consumed)` counters as `need` `true`s and `consumed`
`false`s. -/
def encodeNeedConsumed (need consumed : ℕ) : List Bool :=
  List.replicate need true ++ List.replicate consumed false

private lemma needOfNC (need consumed : ℕ) :
    ((encodeNeedConsumed need consumed).filter id).length = need := by
  induction need with
  | zero => induction consumed with | zero => rfl | succ c ih => simp [encodeNeedConsumed]
  | succ n ih => simp [encodeNeedConsumed]

private lemma consumedOfNC (need consumed : ℕ) :
    ((encodeNeedConsumed need consumed).filter Bool.not).length = consumed := by
  induction need with
  | zero =>
    induction consumed with
    | zero => rfl
    | succ c ih => simp [encodeNeedConsumed, List.replicate_succ]
  | succ n ih => simp [encodeNeedConsumed, List.replicate_succ]

private lemma length_encodeNeedConsumed (need consumed : ℕ) :
    (encodeNeedConsumed need consumed).length = need + consumed := by
  simp [encodeNeedConsumed]

private lemma length_filter_id_add_not : ∀ l : List Bool,
    (l.filter id).length + (l.filter Bool.not).length = l.length
  | [] => rfl
  | b :: bs => by
      have ih := length_filter_id_add_not bs
      cases b <;> simp <;> omega

private lemma computableInPolyTime_encodeNeedConsumed :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ encodeNeedConsumed p.1 p.2) :=
  papp ((pfst.prodMk (pconst true)).comp computableInPolyTime_list_replicate)
    ((psnd.prodMk (pconst false)).comp computableInPolyTime_list_replicate)

private lemma length_filterMap_bool (p : Bool → Bool) : ∀ L : List Bool,
    (L.filterMap fun b ↦ if p b then some () else none).length = (L.filter p).length
  | [] => rfl
  | b :: bs => by cases h : p b <;> simp [h, length_filterMap_bool p bs]

private lemma computableInPolyTime_countTrue :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ (L.filter id).length) :=
  (computableInPolyTime_filterMap (fun b : Bool ↦ if b then some () else none)).reencode fun L ↦
    (unaryUnit_eq_of_length (length_filterMap_bool id L)).symm

private lemma computableInPolyTime_countFalse :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ (L.filter Bool.not).length) :=
  (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode fun L ↦
    (unaryUnit_eq_of_length <| by
      dsimp only [id_eq]
      have heq : (L.filterMap fun b ↦ if b then none else some ()) =
          (L.filterMap fun b ↦ if !b then some () else none) := by
        congr 1; funext b; cases b <;> rfl
      rw [heq]; exact length_filterMap_bool Bool.not L).symm

/-- Single step of the Polish parser scanning a `BDForm ℕ` subformula. -/
def bdScanStep (q : ((List Bool × ℕ) × ℕ) × List Bool) : List Bool :=
  let L := q.1.1.1; let start := q.1.1.2; let st := q.2
  let need := (st.filter id).length
  let cons := (st.filter Bool.not).length
  if need = 0 then st
  else
    let u := nthUnaryToken L (start + cons)
    if u = 0 then encodeNeedConsumed (need - 1) (cons + 2)
    else if u = 1 then encodeNeedConsumed need (cons + 1)
    else encodeNeedConsumed (need + 1) (cons + 1)

/-- Number of Polish tokens in the `BDForm ℕ` subformula starting at token index `start` in `L`. -/
def bdTokenLen (L : List Bool) (start : ℕ) : ℕ :=
  ((iterUnary bdScanStep (fun _ ↦ encodeNeedConsumed 1 0) (L, start) (numTokens L)).filter
    Bool.not).length

lemma bdTokenLen_le (L : List Bool) (start : ℕ) : bdTokenLen L start ≤ 1 + 2 * numTokens L := by
  have hstepLen : ∀ j : ℕ,
      (iterUnary bdScanStep (fun _ ↦ encodeNeedConsumed 1 0) (L, start) j).length ≤ 1 + 2 * j := by
    intro j; induction j with
    | zero => simp [encodeNeedConsumed]
    | succ j ih =>
      rw [iterUnary_succ]; dsimp only [bdScanStep]
      have hsum := length_filter_id_add_not
        (iterUnary bdScanStep (fun _ ↦ encodeNeedConsumed 1 0) (L, start) j)
      split_ifs
      · exact ih.trans (by omega)
      · rw [length_encodeNeedConsumed]; omega
      · rw [length_encodeNeedConsumed]; omega
      · rw [length_encodeNeedConsumed]; omega
  dsimp only [bdTokenLen]
  exact (List.length_filter_le _ _).trans (hstepLen (numTokens L))

private def bdSteps : BDForm ℕ → ℕ
  | .var _ => 1
  | .neg φ => 1 + bdSteps φ
  | .conj φ ψ | .disj φ ψ => 1 + bdSteps φ + bdSteps ψ

private lemma bdSteps_le_length_tokens : ∀ φ : BDForm ℕ, bdSteps φ ≤ (bdFormTokens φ).length
  | .var _ => by simp [bdSteps]
  | .neg φ => by have := bdSteps_le_length_tokens φ; simp [bdSteps]; omega
  | .conj φ ψ | .disj φ ψ => by
      have := bdSteps_le_length_tokens φ; have := bdSteps_le_length_tokens ψ
      simp [bdSteps]; omega

private lemma iterUnary_bdScanStep_exact (L : List Bool) (start : ℕ) :
    ∀ (φ : BDForm ℕ) (pre rest : List ℕ) (need cons : ℕ)
      (initFn : List Bool × ℕ → List Bool),
      L = (pre ++ bdFormTokens φ ++ rest).flatMap encodeUnaryNat →
      start + cons = pre.length →
      initFn (L, start) = encodeNeedConsumed (need + 1) cons →
      iterUnary bdScanStep initFn (L, start) (bdSteps φ) =
        encodeNeedConsumed need (cons + (bdFormTokens φ).length)
  | .var p, pre, rest, need, cons, initFn, hL, hsc, hinit => by
      rw [bdSteps, iterUnary_succ, iterUnary_zero, hinit]; dsimp only [bdScanStep]
      rw [needOfNC, consumedOfNC, ite_eq_right_iff.mpr (by omega), hL, hsc,
        nthUnaryToken_flatMap_encodeUnaryNat]
      have hget : (pre ++ bdFormTokens (.var p) ++ rest).getD pre.length 0 = 0 := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget]; simp only [↓reduceIte]; congr 1
  | .neg φ, pre, rest, need, cons, initFn, hL, hsc, hinit => by
      rw [bdSteps, iterUnary_add_of_indep _ fun _ _ _ _ ↦ rfl]
      have hstep0 : iterUnary bdScanStep initFn (L, start) 1 =
          encodeNeedConsumed (need + 1) (cons + 1) := by
        rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [bdScanStep]
        rw [needOfNC, consumedOfNC, ite_eq_right_iff.mpr (by omega), hL, hsc,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ bdFormTokens φ.neg ++ rest).getD pre.length 0 = 1 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; simp only [Nat.one_ne_zero, ↓reduceIte]
      have h1 := iterUnary_bdScanStep_exact L start φ (pre ++ [1]) rest need (cons + 1)
        (fun y ↦ iterUnary bdScanStep initFn y 1)
        (by simpa [List.append_assoc] using hL) (by simp; omega) hstep0
      simpa [Nat.add_assoc, Nat.add_comm 1] using h1
  | .conj φ ψ, pre, rest, need, cons, initFn, hL, hsc, hinit => by
      rw [bdSteps, show 1 + bdSteps φ + bdSteps ψ = (1 + bdSteps φ) + bdSteps ψ by omega]
      conv_lhs => rw [iterUnary_add_of_indep _ fun _ _ _ _ ↦ rfl]
      have hstep0 : iterUnary bdScanStep initFn (L, start) 1 =
          encodeNeedConsumed (need + 2) (cons + 1) := by
        rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [bdScanStep]
        rw [needOfNC, consumedOfNC, ite_eq_right_iff.mpr (by omega), hL, hsc,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ bdFormTokens (φ.conj ψ) ++ rest).getD pre.length 0 = 2 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; simp only [Nat.reduceEqDiff, ↓reduceIte]
      have h1 : iterUnary bdScanStep initFn (L, start) (1 + bdSteps φ) =
          encodeNeedConsumed (need + 1) (cons + 1 + (bdFormTokens φ).length) := by
        rw [iterUnary_add_of_indep _ fun _ _ _ _ ↦ rfl]
        exact iterUnary_bdScanStep_exact L start φ (pre ++ [2]) (bdFormTokens ψ ++ rest)
          (need + 1) (cons + 1) (fun y ↦ iterUnary bdScanStep initFn y 1)
          (by simpa [List.append_assoc] using hL) (by simp; omega) hstep0
      have h2 := iterUnary_bdScanStep_exact L start ψ (pre ++ [2] ++ bdFormTokens φ) rest
        need (cons + 1 + (bdFormTokens φ).length)
        (fun y ↦ iterUnary bdScanStep initFn y (1 + bdSteps φ))
        (by simpa [List.append_assoc] using hL) (by simp; omega) h1
      simpa [Nat.add_assoc, Nat.add_comm 1] using h2
  | .disj φ ψ, pre, rest, need, cons, initFn, hL, hsc, hinit => by
      rw [bdSteps, show 1 + bdSteps φ + bdSteps ψ = (1 + bdSteps φ) + bdSteps ψ by omega]
      conv_lhs => rw [iterUnary_add_of_indep _ fun _ _ _ _ ↦ rfl]
      have hstep0 : iterUnary bdScanStep initFn (L, start) 1 =
          encodeNeedConsumed (need + 2) (cons + 1) := by
        rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [bdScanStep]
        rw [needOfNC, consumedOfNC, ite_eq_right_iff.mpr (by omega), hL, hsc,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ bdFormTokens (φ.disj ψ) ++ rest).getD pre.length 0 = 3 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; simp only [Nat.reduceEqDiff, ↓reduceIte]
      have h1 : iterUnary bdScanStep initFn (L, start) (1 + bdSteps φ) =
          encodeNeedConsumed (need + 1) (cons + 1 + (bdFormTokens φ).length) := by
        rw [iterUnary_add_of_indep _ fun _ _ _ _ ↦ rfl]
        exact iterUnary_bdScanStep_exact L start φ (pre ++ [3]) (bdFormTokens ψ ++ rest)
          (need + 1) (cons + 1) (fun y ↦ iterUnary bdScanStep initFn y 1)
          (by simpa [List.append_assoc] using hL) (by simp; omega) hstep0
      have h2 := iterUnary_bdScanStep_exact L start ψ (pre ++ [3] ++ bdFormTokens φ) rest
        need (cons + 1 + (bdFormTokens φ).length)
        (fun y ↦ iterUnary bdScanStep initFn y (1 + bdSteps φ))
        (by simpa [List.append_assoc] using hL) (by simp; omega) h1
      simpa [Nat.add_assoc, Nat.add_comm 1] using h2

private lemma iterUnary_bdScanStep_zero_noop (L : List Bool) (start cons m : ℕ)
    (initFn : List Bool × ℕ → List Bool) (hinit : initFn (L, start) = encodeNeedConsumed 0 cons) :
    iterUnary bdScanStep initFn (L, start) m = encodeNeedConsumed 0 cons := by
  induction m with
  | zero => rw [iterUnary_zero]; exact hinit
  | succ m ih =>
      rw [iterUnary_succ, ih]; dsimp only [bdScanStep]; rw [needOfNC]; simp only [↓reduceIte]

lemma bdTokenLen_spec (φ : BDForm ℕ) (pre rest : List ℕ) :
    bdTokenLen ((pre ++ bdFormTokens φ ++ rest).flatMap encodeUnaryNat) pre.length =
      (bdFormTokens φ).length := by
  let L := (pre ++ bdFormTokens φ ++ rest).flatMap encodeUnaryNat
  have hT : bdSteps φ ≤ numTokens L := by
    rw [numTokens_flatMap_encodeUnaryNat]
    have := bdSteps_le_length_tokens φ; simp; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hT
  dsimp only [bdTokenLen]; rw [hm, iterUnary_add_of_indep _ fun _ _ _ _ ↦ rfl]
  have h1 := iterUnary_bdScanStep_exact L pre.length φ pre rest 0 0
    (fun _ ↦ encodeNeedConsumed 1 0) rfl (Nat.add_zero _) rfl
  rw [Nat.zero_add] at h1
  rw [iterUnary_bdScanStep_zero_noop L pre.length _ m _ h1, consumedOfNC]

lemma computableInPolyTime_bdTokenLen :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ bdTokenLen p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hneed : ComputableInPolyTime encStep unaryUnit (fun q ↦ (q.2.filter id).length) :=
    psnd.comp computableInPolyTime_countTrue
  have hcons : ComputableInPolyTime encStep unaryUnit (fun q ↦ (q.2.filter Bool.not).length) :=
    psnd.comp computableInPolyTime_countFalse
  have hu : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ nthUnaryToken q.1.1.1 (q.1.1.2 + (q.2.filter Bool.not).length)) :=
    ptok (pfst.comp (pfst.comp pfst)) (padd (pfst.comp (pfst.comp psnd)) hcons)
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) bdScanStep :=
    (ComputableInPolyTime.ite (peq hneed (pconst 0)) psnd
      (ComputableInPolyTime.ite (peq hu (pconst 0))
        ((psub hneed (pconst 1)).prodMk (padd hcons (pconst 2)) |>.comp
          computableInPolyTime_encodeNeedConsumed)
        (ComputableInPolyTime.ite (peq hu (pconst 1))
          (hneed.prodMk (padd hcons (pconst 1)) |>.comp computableInPolyTime_encodeNeedConsumed)
          ((padd hneed (pconst 1)).prodMk (padd hcons (pconst 1)) |>.comp
            computableInPolyTime_encodeNeedConsumed)))).of_eq fun q ↦ by
      simp only [bdScanStep, decide_eq_true_eq, Function.comp_apply]
  have hlenBound : ∀ (p : List Bool × ℕ) (j : ℕ), j ≤ numTokens p.1 →
      (iterUnary bdScanStep (fun _ ↦ encodeNeedConsumed 1 0) p j).length ≤
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 1).eval (enc p).length := by
    intro p j hj
    have h1 : (iterUnary bdScanStep (fun _ ↦ encodeNeedConsumed 1 0) p j).length ≤
        1 + 2 * j := by
      induction j with
      | zero => simp [encodeNeedConsumed]
      | succ j ih =>
        rw [iterUnary_succ]; dsimp only [bdScanStep]
        have hsum := length_filter_id_add_not
          (iterUnary bdScanStep (fun _ ↦ encodeNeedConsumed 1 0) p j)
        split_ifs
        · exact (ih (by omega)).trans (by omega)
        · rw [length_encodeNeedConsumed]; omega
        · rw [length_encodeNeedConsumed]; omega
        · rw [length_encodeNeedConsumed]; omega
    refine h1.trans ?_
    have hj' : j ≤ p.1.length := hj.trans (numTokens_le_length p.1)
    dsimp only [enc]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      length_encodeProdList, id_eq, length_unaryUnit]
    omega
  exact ((pfst.comp computableInPolyTime_numTokens).iterate_unary
    (pconst (encodeNeedConsumed 1 0)) hstep _ hlenBound).comp computableInPolyTime_countFalse

/-- Single step of the Polish parser scanning a `PrLuk2NatForm` subformula. -/
def prLuk2ScanStep (q : ((List Bool × ℕ) × ℕ) × List Bool) : List Bool :=
  let L := q.1.1.1; let start := q.1.1.2; let st := q.2
  let need := (st.filter id).length
  let cons := (st.filter Bool.not).length
  if need = 0 then st
  else
    let u := nthUnaryToken L (start + cons)
    if u = 0 then encodeNeedConsumed (need - 1) (cons + 1 + bdTokenLen L (start + cons + 1))
    else if u = 4 then encodeNeedConsumed (need + 1) (cons + 1)
    else encodeNeedConsumed need (cons + 1)

/-- End token index of the `PrLuk2NatForm` subformula starting at token index `start` in `L`. -/
def prLuk2SubtreeEnd (L : List Bool) (start : ℕ) : ℕ :=
  start + ((iterUnary prLuk2ScanStep (fun _ ↦ encodeNeedConsumed 1 0) (L, start)
    (numTokens L)).filter Bool.not).length

lemma prLuk2SubtreeEnd_le (L : List Bool) (start : ℕ) :
    prLuk2SubtreeEnd L start ≤ start + 1 + numTokens L * (3 + 2 * numTokens L) := by
  have h1 : ((iterUnary prLuk2ScanStep (fun _ ↦ encodeNeedConsumed 1 0) (L, start)
      (numTokens L)).filter Bool.not).length ≤
      (iterUnary prLuk2ScanStep (fun _ ↦ encodeNeedConsumed 1 0) (L, start)
        (numTokens L)).length := List.length_filter_le _ _
  have h2 : ∀ j : ℕ, (iterUnary prLuk2ScanStep (fun _ ↦ encodeNeedConsumed 1 0)
      (L, start) j).length ≤ 1 + j * (3 + 2 * numTokens L) := by
    intro j; induction j with
    | zero => simp [encodeNeedConsumed]
    | succ j ih =>
      rw [iterUnary_succ]; dsimp only [prLuk2ScanStep]
      have hsum := length_filter_id_add_not
        (iterUnary prLuk2ScanStep (fun _ ↦ encodeNeedConsumed 1 0) (L, start) j)
      have hmul : (j + 1) * (3 + 2 * numTokens L) =
          j * (3 + 2 * numTokens L) + (3 + 2 * numTokens L) := by ring
      split_ifs
      · exact ih.trans (by omega)
      · rw [length_encodeNeedConsumed]
        have := bdTokenLen_le L (start + ((iterUnary prLuk2ScanStep
          (fun _ ↦ encodeNeedConsumed 1 0) (L, start) j).filter Bool.not).length + 1)
        omega
      · rw [length_encodeNeedConsumed]; omega
      · rw [length_encodeNeedConsumed]; omega
  dsimp only [prLuk2SubtreeEnd]; have := h1.trans (h2 (numTokens L)); omega

private lemma iterUnary_prLuk2ScanStep_exact (L : List Bool) (start : ℕ) :
    ∀ (α : PrLuk2NatForm) (pre rest : List ℕ) (need cons : ℕ)
      (initFn : List Bool × ℕ → List Bool),
      L = (pre ++ prLuk2Tokens α ++ rest).flatMap encodeUnaryNat →
      start + cons = pre.length →
      initFn (L, start) = encodeNeedConsumed (need + 1) cons →
      iterUnary prLuk2ScanStep initFn (L, start) α.outerSize =
        encodeNeedConsumed need (cons + (prLuk2Tokens α).length)
  | .prob φ, pre, rest, need, cons, initFn, hL, hsc, hinit => by
      rw [PrLuk2Form.outerSize_prob, iterUnary_succ, iterUnary_zero, hinit]
      dsimp only [prLuk2ScanStep]
      rw [needOfNC, consumedOfNC, ite_eq_right_iff.mpr (by omega), hL, hsc,
        nthUnaryToken_flatMap_encodeUnaryNat]
      have hget : (pre ++ prLuk2Tokens (.prob φ) ++ rest).getD pre.length 0 = 0 := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget]; simp only [↓reduceIte]
      have hbd : bdTokenLen ((pre ++ prLuk2Tokens (.prob φ) ++ rest).flatMap encodeUnaryNat)
          (pre.length + 1) = (bdFormTokens φ).length := by
        have hspec := bdTokenLen_spec φ (pre ++ [0]) rest
        simpa [List.append_assoc] using hspec
      rw [hbd]; congr 1; simp; omega
  | .sim α, pre, rest, need, cons, initFn, hL, hsc, hinit => by
      rw [PrLuk2Form.outerSize_sim, Nat.add_comm, iterUnary_add_of_indep _ fun _ _ _ _ ↦ rfl]
      have hstep0 : iterUnary prLuk2ScanStep initFn (L, start) 1 =
          encodeNeedConsumed (need + 1) (cons + 1) := by
        rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [prLuk2ScanStep]
        rw [needOfNC, consumedOfNC, ite_eq_right_iff.mpr (by omega), hL, hsc,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ prLuk2Tokens (.sim α) ++ rest).getD pre.length 0 = 1 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; simp only [Nat.reduceEqDiff, ↓reduceIte]
      have h1 := iterUnary_prLuk2ScanStep_exact L start α (pre ++ [1]) rest need (cons + 1)
        (fun y ↦ iterUnary prLuk2ScanStep initFn y 1)
        (by simpa [List.append_assoc] using hL) (by simp; omega) hstep0
      simpa [Nat.add_assoc, Nat.add_comm 1] using h1
  | .neg α, pre, rest, need, cons, initFn, hL, hsc, hinit => by
      rw [PrLuk2Form.outerSize_neg, Nat.add_comm, iterUnary_add_of_indep _ fun _ _ _ _ ↦ rfl]
      have hstep0 : iterUnary prLuk2ScanStep initFn (L, start) 1 =
          encodeNeedConsumed (need + 1) (cons + 1) := by
        rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [prLuk2ScanStep]
        rw [needOfNC, consumedOfNC, ite_eq_right_iff.mpr (by omega), hL, hsc,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ prLuk2Tokens (.neg α) ++ rest).getD pre.length 0 = 2 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; simp only [Nat.reduceEqDiff, ↓reduceIte]
      have h1 := iterUnary_prLuk2ScanStep_exact L start α (pre ++ [2]) rest need (cons + 1)
        (fun y ↦ iterUnary prLuk2ScanStep initFn y 1)
        (by simpa [List.append_assoc] using hL) (by simp; omega) hstep0
      simpa [Nat.add_assoc, Nat.add_comm 1] using h1
  | .tri α, pre, rest, need, cons, initFn, hL, hsc, hinit => by
      rw [PrLuk2Form.outerSize_tri, Nat.add_comm, iterUnary_add_of_indep _ fun _ _ _ _ ↦ rfl]
      have hstep0 : iterUnary prLuk2ScanStep initFn (L, start) 1 =
          encodeNeedConsumed (need + 1) (cons + 1) := by
        rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [prLuk2ScanStep]
        rw [needOfNC, consumedOfNC, ite_eq_right_iff.mpr (by omega), hL, hsc,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ prLuk2Tokens (.tri α) ++ rest).getD pre.length 0 = 3 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; simp only [Nat.reduceEqDiff, ↓reduceIte]
      have h1 := iterUnary_prLuk2ScanStep_exact L start α (pre ++ [3]) rest need (cons + 1)
        (fun y ↦ iterUnary prLuk2ScanStep initFn y 1)
        (by simpa [List.append_assoc] using hL) (by simp; omega) hstep0
      simpa [Nat.add_assoc, Nat.add_comm 1] using h1
  | .imp α α', pre, rest, need, cons, initFn, hL, hsc, hinit => by
      rw [PrLuk2Form.outerSize_imp, show α.outerSize + α'.outerSize + 1 =
        (1 + α.outerSize) + α'.outerSize by omega]
      conv_lhs => rw [iterUnary_add_of_indep _ fun _ _ _ _ ↦ rfl]
      have hstep0 : iterUnary prLuk2ScanStep initFn (L, start) 1 =
          encodeNeedConsumed (need + 2) (cons + 1) := by
        rw [iterUnary_succ, iterUnary_zero, hinit]; dsimp only [prLuk2ScanStep]
        rw [needOfNC, consumedOfNC, ite_eq_right_iff.mpr (by omega), hL, hsc,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ prLuk2Tokens (.imp α α') ++ rest).getD pre.length 0 = 4 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; simp only [Nat.reduceEqDiff, ↓reduceIte]
      have h1 : iterUnary prLuk2ScanStep initFn (L, start) (1 + α.outerSize) =
          encodeNeedConsumed (need + 1) (cons + 1 + (prLuk2Tokens α).length) := by
        rw [iterUnary_add_of_indep _ fun _ _ _ _ ↦ rfl]
        exact iterUnary_prLuk2ScanStep_exact L start α (pre ++ [4]) (prLuk2Tokens α' ++ rest)
          (need + 1) (cons + 1) (fun y ↦ iterUnary prLuk2ScanStep initFn y 1)
          (by simpa [List.append_assoc] using hL) (by simp; omega) hstep0
      have h2 := iterUnary_prLuk2ScanStep_exact L start α' (pre ++ [4] ++ prLuk2Tokens α) rest
        need (cons + 1 + (prLuk2Tokens α).length)
        (fun y ↦ iterUnary prLuk2ScanStep initFn y (1 + α.outerSize))
        (by simpa [List.append_assoc] using hL) (by simp; omega) h1
      simpa [Nat.add_assoc, Nat.add_comm 1] using h2

private lemma iterUnary_prLuk2ScanStep_zero_noop (L : List Bool) (start cons m : ℕ)
    (initFn : List Bool × ℕ → List Bool) (hinit : initFn (L, start) = encodeNeedConsumed 0 cons) :
    iterUnary prLuk2ScanStep initFn (L, start) m = encodeNeedConsumed 0 cons := by
  induction m with
  | zero => rw [iterUnary_zero]; exact hinit
  | succ m ih =>
      rw [iterUnary_succ, ih]; dsimp only [prLuk2ScanStep]; rw [needOfNC]; simp only [↓reduceIte]

lemma outerSize_le_length_tokens : ∀ α : PrLuk2NatForm, α.outerSize ≤ (prLuk2Tokens α).length
  | .prob _ => by simp
  | .sim α | .neg α | .tri α => by have := outerSize_le_length_tokens α; simp; omega
  | .imp α α' => by
      have := outerSize_le_length_tokens α; have := outerSize_le_length_tokens α'; simp; omega

lemma prLuk2SubtreeEnd_spec (α : PrLuk2NatForm) (pre rest : List ℕ) :
    prLuk2SubtreeEnd ((pre ++ prLuk2Tokens α ++ rest).flatMap encodeUnaryNat) pre.length =
      pre.length + (prLuk2Tokens α).length := by
  let L := (pre ++ prLuk2Tokens α ++ rest).flatMap encodeUnaryNat
  have hT : α.outerSize ≤ numTokens L := by
    rw [numTokens_flatMap_encodeUnaryNat]
    have := outerSize_le_length_tokens α; simp; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hT
  dsimp only [prLuk2SubtreeEnd]; rw [hm, iterUnary_add_of_indep _ fun _ _ _ _ ↦ rfl]
  have h1 := iterUnary_prLuk2ScanStep_exact L pre.length α pre rest 0 0
    (fun _ ↦ encodeNeedConsumed 1 0) rfl (Nat.add_zero _) rfl
  rw [Nat.zero_add] at h1
  rw [iterUnary_prLuk2ScanStep_zero_noop L pre.length _ m _ h1, consumedOfNC]

lemma computableInPolyTime_prLuk2SubtreeEnd :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ prLuk2SubtreeEnd p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hL : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ q.1.1.1) := pfst.comp (pfst.comp pfst)
  have hst : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.1.2) := pfst.comp (pfst.comp psnd)
  have hneed : ComputableInPolyTime encStep unaryUnit (fun q ↦ (q.2.filter id).length) :=
    psnd.comp computableInPolyTime_countTrue
  have hcons : ComputableInPolyTime encStep unaryUnit (fun q ↦ (q.2.filter Bool.not).length) :=
    psnd.comp computableInPolyTime_countFalse
  have hu : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ nthUnaryToken q.1.1.1 (q.1.1.2 + (q.2.filter Bool.not).length)) :=
    ptok hL (padd hst hcons)
  have hbd : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ bdTokenLen q.1.1.1 (q.1.1.2 + (q.2.filter Bool.not).length + 1)) :=
    (hL.prodMk (padd (padd hst hcons) (pconst 1))).comp computableInPolyTime_bdTokenLen
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) prLuk2ScanStep :=
    (ComputableInPolyTime.ite (peq hneed (pconst 0)) psnd
      (ComputableInPolyTime.ite (peq hu (pconst 0))
        ((psub hneed (pconst 1)).prodMk (padd (padd hcons (pconst 1)) hbd) |>.comp
          computableInPolyTime_encodeNeedConsumed)
        (ComputableInPolyTime.ite (peq hu (pconst 4))
          ((padd hneed (pconst 1)).prodMk (padd hcons (pconst 1)) |>.comp
            computableInPolyTime_encodeNeedConsumed)
          (hneed.prodMk (padd hcons (pconst 1)) |>.comp
            computableInPolyTime_encodeNeedConsumed)))).of_eq fun q ↦ by
      simp only [prLuk2ScanStep, decide_eq_true_eq, Function.comp_apply]
  have hlenBound : ∀ (p : List Bool × ℕ) (j : ℕ), j ≤ numTokens p.1 →
      (iterUnary prLuk2ScanStep (fun _ ↦ encodeNeedConsumed 1 0) p j).length ≤
        (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 1).eval
          (enc p).length := by
    intro p j hj
    have h1 : (iterUnary prLuk2ScanStep (fun _ ↦ encodeNeedConsumed 1 0) p j).length ≤
        1 + j * (3 + 2 * numTokens p.1) := by
      induction j with
      | zero => simp [encodeNeedConsumed]
      | succ j ih =>
        rw [iterUnary_succ]; dsimp only [prLuk2ScanStep]
        have hsum := length_filter_id_add_not
          (iterUnary prLuk2ScanStep (fun _ ↦ encodeNeedConsumed 1 0) p j)
        have hmul : (j + 1) * (3 + 2 * numTokens p.1) =
            j * (3 + 2 * numTokens p.1) + (3 + 2 * numTokens p.1) := by ring
        split_ifs
        · exact (ih (by omega)).trans (by omega)
        · rw [length_encodeNeedConsumed]
          have := bdTokenLen_le p.1 (p.2 + ((iterUnary prLuk2ScanStep
            (fun _ ↦ encodeNeedConsumed 1 0) p j).filter Bool.not).length + 1)
          omega
        · rw [length_encodeNeedConsumed]; omega
        · rw [length_encodeNeedConsumed]; omega
    refine h1.trans ?_
    have hj' : j ≤ p.1.length := hj.trans (numTokens_le_length p.1)
    have hnt : numTokens p.1 ≤ p.1.length := numTokens_le_length p.1
    have hmul : j * (3 + 2 * numTokens p.1) ≤ p.1.length * (3 + 2 * p.1.length) :=
      Nat.mul_le_mul hj' (by omega)
    dsimp only [enc]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, length_encodeProdList, id_eq, length_unaryUnit, sq]
    nlinarith
  exact padd psnd (((pfst.comp computableInPolyTime_numTokens).iterate_unary
    (pconst (encodeNeedConsumed 1 0)) hstep _ hlenBound).comp computableInPolyTime_countFalse)

/-! ### Section 2: Outer-Operator Boolean Masks -/

/-- Single step of the outer-operator mask builder over Polish bit-strings. -/
def outerMaskStep (isFour : Bool) (q : (List Bool × ℕ) × List Bool) : List Bool :=
  let L := q.1.1; let k := q.1.2; let st := q.2
  let skip := nthUnaryToken st 0
  let mask :=
    (List.range (st.length - (skip + 1))).map fun i ↦ st.getD (skip + 1 + i) false
  if 0 < skip then
    encodeUnaryNat (skip - 1) ++ mask ++ [false]
  else
    let t := nthUnaryToken L k
    let isAtom := if isFour then decide (t ≤ 3) else decide (t = 0)
    let newSkip := if isAtom then bdTokenLen L (k + 1) else 0
    encodeUnaryNat newSkip ++ mask ++ [true]

/-- Boolean mask marking outer-layer operator tokens (`true`) vs. inner Belnap–Dunn tokens
(`false`). -/
def outerMask (isFour : Bool) (L : List Bool) : List Bool :=
  let st := iterUnary (outerMaskStep isFour) (fun _ ↦ encodeUnaryNat 0) L (numTokens L)
  let skip := nthUnaryToken st 0
  (List.range (st.length - (skip + 1))).map fun i ↦ st.getD (skip + 1 + i) false

private lemma outerMaskStep_spec (isFour : Bool) (L : List Bool) (k skip : ℕ) (mask : List Bool) :
    let t := nthUnaryToken L k
    let isAtom := if isFour then decide (t ≤ 3) else decide (t = 0)
    let newSkip := if isAtom then bdTokenLen L (k + 1) else 0
    outerMaskStep isFour ((L, k), encodeUnaryNat skip ++ mask) =
      if 0 < skip then encodeUnaryNat (skip - 1) ++ mask ++ [false]
      else encodeUnaryNat newSkip ++ mask ++ [true] := by
  dsimp only [outerMaskStep]
  have hskip : nthUnaryToken (encodeUnaryNat skip ++ mask) 0 = skip :=
    nthUnaryToken_encodeUnaryNat_append skip mask 0
  have hlen : (encodeUnaryNat skip ++ mask).length - (skip + 1) = mask.length := by
    simp [length_encodeUnaryNat]
  have hmask : (List.range mask.length).map
      (fun i ↦ (encodeUnaryNat skip ++ mask).getD (skip + 1 + i) false) = mask := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    have hge : (encodeUnaryNat skip).length ≤ skip + 1 + i := by simp [length_encodeUnaryNat]
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_append_right hge, length_encodeUnaryNat, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hskip, hlen, hmask]

private lemma iterUnary_outerMaskStep_drain (isFour : Bool) (L : List Bool) (k n : ℕ)
    (mask : List Bool) (initFn : List Bool → List Bool)
    (hinit : initFn L = encodeUnaryNat n ++ mask) :
    ∀ m ≤ n,
      iterUnary (fun p ↦ outerMaskStep isFour ((p.1.1, k + p.1.2), p.2)) initFn L m =
        encodeUnaryNat (n - m) ++ (mask ++ List.replicate m false)
  | 0, _ => by simpa using hinit
  | m + 1, hm => by
      rw [iterUnary_succ, iterUnary_outerMaskStep_drain isFour L k n mask initFn hinit m (by omega),
        outerMaskStep_spec]
      have hpos : 0 < n - m := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), List.append_assoc]
      simp [List.replicate_succ', Nat.sub_sub]

/-- Expected outer-operator mask for `PrLuk2NatForm`. -/
def prLuk2OuterMask : PrLuk2NatForm → List Bool
  | .prob φ => true :: List.replicate (bdFormTokens φ).length false
  | .sim α | .neg α | .tri α => true :: prLuk2OuterMask α
  | .imp α α' => true :: (prLuk2OuterMask α ++ prLuk2OuterMask α')

@[simp, grind =] lemma prLuk2OuterMask_prob (φ : BDForm ℕ) :
    prLuk2OuterMask (.prob φ) = true :: List.replicate (bdFormTokens φ).length false := rfl
@[simp, grind =] lemma prLuk2OuterMask_sim (α : PrLuk2NatForm) :
    prLuk2OuterMask (.sim α) = true :: prLuk2OuterMask α := rfl
@[simp, grind =] lemma prLuk2OuterMask_neg (α : PrLuk2NatForm) :
    prLuk2OuterMask (.neg α) = true :: prLuk2OuterMask α := rfl
@[simp, grind =] lemma prLuk2OuterMask_tri (α : PrLuk2NatForm) :
    prLuk2OuterMask (.tri α) = true :: prLuk2OuterMask α := rfl
@[simp, grind =] lemma prLuk2OuterMask_imp (α α' : PrLuk2NatForm) :
    prLuk2OuterMask (.imp α α') = true :: (prLuk2OuterMask α ++ prLuk2OuterMask α') := rfl

private lemma iterUnary_outerMask_prLuk2 (L : List Bool) :
    ∀ (α : PrLuk2NatForm) (pre rest : List ℕ) (mask : List Bool)
      (initFn : List Bool → List Bool),
      L = (pre ++ prLuk2Tokens α ++ rest).flatMap encodeUnaryNat →
      initFn L = encodeUnaryNat 0 ++ mask →
      iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
        initFn L (prLuk2Tokens α).length =
        encodeUnaryNat 0 ++ (mask ++ prLuk2OuterMask α)
  | .prob φ, pre, rest, mask, initFn, hL, hinit => by
      rw [prLuk2Tokens_prob, List.length_cons,
        show (bdFormTokens φ).length + 1 = 1 + (bdFormTokens φ).length by omega, iterUnary_add]
      have hstep1 : iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
          initFn L 1 = encodeUnaryNat (bdFormTokens φ).length ++ (mask ++ [true]) := by
        rw [iterUnary_succ, iterUnary_zero, hinit, outerMaskStep_spec]
        simp only [Nat.lt_irrefl, ↓reduceIte, hL, Nat.add_zero,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ prLuk2Tokens (.prob φ) ++ rest).getD pre.length 0 = 0 := by
          simp [List.getD_eq_getElem?_getD]
        simp only [hget, decide_true]
        have hbd : bdTokenLen ((pre ++ prLuk2Tokens (.prob φ) ++ rest).flatMap encodeUnaryNat)
            (pre.length + 1) = (bdFormTokens φ).length := by
          have hspec := bdTokenLen_spec φ (pre ++ [0]) rest
          simpa [List.append_assoc] using hspec
        rw [hbd]; simp [List.append_assoc]
      have hdrain := iterUnary_outerMaskStep_drain false L (pre.length + 1)
        (bdFormTokens φ).length (mask ++ [true])
        (fun y ↦ iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
          initFn y 1)
        (by simpa [List.append_assoc] using hstep1) (bdFormTokens φ).length le_rfl
      rw [Nat.sub_self] at hdrain
      simpa [prLuk2OuterMask, Nat.add_assoc, List.append_assoc] using hdrain
  | .sim α, pre, rest, mask, initFn, hL, hinit => by
      rw [prLuk2Tokens_sim, List.length_cons,
        show (prLuk2Tokens α).length + 1 = 1 + (prLuk2Tokens α).length by omega, iterUnary_add]
      have hstep1 : iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
          initFn L 1 = encodeUnaryNat 0 ++ (mask ++ [true]) := by
        rw [iterUnary_succ, iterUnary_zero, hinit, outerMaskStep_spec]
        simp only [Nat.lt_irrefl, ↓reduceIte, hL, Nat.add_zero,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ prLuk2Tokens (.sim α) ++ rest).getD pre.length 0 = 1 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; rfl
      have hrec := iterUnary_outerMask_prLuk2 L α (pre ++ [1]) rest (mask ++ [true])
        (fun y ↦ iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
          initFn y 1)
        (by simpa [List.append_assoc] using hL) (by simpa [List.append_assoc] using hstep1)
      simpa [prLuk2OuterMask, Nat.add_assoc, List.append_assoc] using hrec
  | .neg α, pre, rest, mask, initFn, hL, hinit => by
      rw [prLuk2Tokens_neg, List.length_cons,
        show (prLuk2Tokens α).length + 1 = 1 + (prLuk2Tokens α).length by omega, iterUnary_add]
      have hstep1 : iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
          initFn L 1 = encodeUnaryNat 0 ++ (mask ++ [true]) := by
        rw [iterUnary_succ, iterUnary_zero, hinit, outerMaskStep_spec]
        simp only [Nat.lt_irrefl, ↓reduceIte, hL, Nat.add_zero,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ prLuk2Tokens (.neg α) ++ rest).getD pre.length 0 = 2 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; rfl
      have hrec := iterUnary_outerMask_prLuk2 L α (pre ++ [2]) rest (mask ++ [true])
        (fun y ↦ iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
          initFn y 1)
        (by simpa [List.append_assoc] using hL) (by simpa [List.append_assoc] using hstep1)
      simpa [prLuk2OuterMask, Nat.add_assoc, List.append_assoc] using hrec
  | .tri α, pre, rest, mask, initFn, hL, hinit => by
      rw [prLuk2Tokens_tri, List.length_cons,
        show (prLuk2Tokens α).length + 1 = 1 + (prLuk2Tokens α).length by omega, iterUnary_add]
      have hstep1 : iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
          initFn L 1 = encodeUnaryNat 0 ++ (mask ++ [true]) := by
        rw [iterUnary_succ, iterUnary_zero, hinit, outerMaskStep_spec]
        simp only [Nat.lt_irrefl, ↓reduceIte, hL, Nat.add_zero,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ prLuk2Tokens (.tri α) ++ rest).getD pre.length 0 = 3 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; rfl
      have hrec := iterUnary_outerMask_prLuk2 L α (pre ++ [3]) rest (mask ++ [true])
        (fun y ↦ iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
          initFn y 1)
        (by simpa [List.append_assoc] using hL) (by simpa [List.append_assoc] using hstep1)
      simpa [prLuk2OuterMask, Nat.add_assoc, List.append_assoc] using hrec
  | .imp α α', pre, rest, mask, initFn, hL, hinit => by
      rw [prLuk2Tokens_imp, List.length_cons, List.length_append,
        show (prLuk2Tokens α).length + (prLuk2Tokens α').length + 1 =
          (1 + (prLuk2Tokens α).length) + (prLuk2Tokens α').length by omega]
      conv_lhs => rw [iterUnary_add]
      have hstep1 : iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
          initFn L 1 = encodeUnaryNat 0 ++ (mask ++ [true]) := by
        rw [iterUnary_succ, iterUnary_zero, hinit, outerMaskStep_spec]
        simp only [Nat.lt_irrefl, ↓reduceIte, hL, Nat.add_zero,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ prLuk2Tokens (.imp α α') ++ rest).getD pre.length 0 = 4 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; rfl
      have h1 : iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
          initFn L (1 + (prLuk2Tokens α).length) =
          encodeUnaryNat 0 ++ (mask ++ true :: prLuk2OuterMask α) := by
        rw [iterUnary_add]
        have h1' := iterUnary_outerMask_prLuk2 L α (pre ++ [4]) (prLuk2Tokens α' ++ rest)
          (mask ++ [true])
          (fun y ↦ iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
            initFn y 1)
          (by simpa [List.append_assoc] using hL) (by simpa [List.append_assoc] using hstep1)
        simpa [Nat.add_assoc, List.append_assoc] using h1'
      have h2 := iterUnary_outerMask_prLuk2 L α' (pre ++ [4] ++ prLuk2Tokens α) rest
        (mask ++ [true] ++ prLuk2OuterMask α)
        (fun y ↦ iterUnary (fun p ↦ outerMaskStep false ((p.1.1, pre.length + p.1.2), p.2))
          initFn y (1 + (prLuk2Tokens α).length))
        (by simpa [List.append_assoc] using hL) (by simpa [List.append_assoc] using h1)
      dsimp only
      simp only [List.length_append, List.length_singleton] at h2
      have heq :
          (fun p : (List Bool × ℕ) × List Bool ↦
            outerMaskStep false
              ((p.1.1, pre.length + 1 + (prLuk2Tokens α).length + p.1.2), p.2)) =
          (fun p ↦
            outerMaskStep false
              ((p.1.1, pre.length + (1 + (prLuk2Tokens α).length + p.1.2)), p.2)) := by
        funext p; congr 3; omega
      rw [← heq]
      simpa [prLuk2OuterMask, Nat.add_assoc, List.append_assoc] using h2

lemma outerMask_prLuk2_eq (α : PrLuk2NatForm) :
    outerMask false (encodePrLuk2Form α) = prLuk2OuterMask α := by
  rw [encodePrLuk2Form_def]; dsimp only [outerMask]
  rw [numTokens_flatMap_encodeUnaryNat]
  have h := iterUnary_outerMask_prLuk2 ((prLuk2Tokens α).flatMap encodeUnaryNat) α [] [] []
    (fun _ ↦ encodeUnaryNat 0) (by simp) rfl
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at h
  rw [h, nthUnaryToken_encodeUnaryNat_append 0 (prLuk2OuterMask α) 0]
  have hlen : (encodeUnaryNat 0 ++ prLuk2OuterMask α).length - 1 = (prLuk2OuterMask α).length := by
    simp [length_encodeUnaryNat]
  rw [hlen]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  have hge : (encodeUnaryNat 0).length ≤ 1 + i := by simp [length_encodeUnaryNat]
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_append_right hge, length_encodeUnaryNat, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hi, Option.getD_some]

/-- Expected outer-operator mask for `FourLukProbNatForm`. -/
def fourLukProbOuterMask : FourLukProbNatForm → List Bool
  | .bl φ | .db φ | .cf φ | .uc φ => true :: List.replicate (bdFormTokens φ).length false
  | .sim β | .tri β => true :: fourLukProbOuterMask β
  | .imp β β' => true :: (fourLukProbOuterMask β ++ fourLukProbOuterMask β')

@[simp, grind =] lemma fourLukProbOuterMask_bl (φ : BDForm ℕ) :
    fourLukProbOuterMask (.bl φ) = true :: List.replicate (bdFormTokens φ).length false := rfl
@[simp, grind =] lemma fourLukProbOuterMask_db (φ : BDForm ℕ) :
    fourLukProbOuterMask (.db φ) = true :: List.replicate (bdFormTokens φ).length false := rfl
@[simp, grind =] lemma fourLukProbOuterMask_cf (φ : BDForm ℕ) :
    fourLukProbOuterMask (.cf φ) = true :: List.replicate (bdFormTokens φ).length false := rfl
@[simp, grind =] lemma fourLukProbOuterMask_uc (φ : BDForm ℕ) :
    fourLukProbOuterMask (.uc φ) = true :: List.replicate (bdFormTokens φ).length false := rfl
@[simp, grind =] lemma fourLukProbOuterMask_sim (β : FourLukProbNatForm) :
    fourLukProbOuterMask (.sim β) = true :: fourLukProbOuterMask β := rfl
@[simp, grind =] lemma fourLukProbOuterMask_tri (β : FourLukProbNatForm) :
    fourLukProbOuterMask (.tri β) = true :: fourLukProbOuterMask β := rfl
@[simp, grind =] lemma fourLukProbOuterMask_imp (β β' : FourLukProbNatForm) :
    fourLukProbOuterMask (.imp β β') =
      true :: (fourLukProbOuterMask β ++ fourLukProbOuterMask β') := rfl

private lemma iterUnary_outerMask_four_atom (L : List Bool) (tok : ℕ) (htok : tok ≤ 3)
    (φ : BDForm ℕ) (pre rest : List ℕ) (mask : List Bool) (initFn : List Bool → List Bool)
    (hL : L = (pre ++ (tok :: bdFormTokens φ) ++ rest).flatMap encodeUnaryNat)
    (hinit : initFn L = encodeUnaryNat 0 ++ mask) :
    iterUnary (fun p ↦ outerMaskStep true ((p.1.1, pre.length + p.1.2), p.2))
      initFn L (tok :: bdFormTokens φ).length =
      encodeUnaryNat 0 ++ (mask ++ (true :: List.replicate (bdFormTokens φ).length false)) := by
  rw [List.length_cons,
    show (bdFormTokens φ).length + 1 = 1 + (bdFormTokens φ).length by omega, iterUnary_add]
  have hstep1 : iterUnary (fun p ↦ outerMaskStep true ((p.1.1, pre.length + p.1.2), p.2))
      initFn L 1 = encodeUnaryNat (bdFormTokens φ).length ++ (mask ++ [true]) := by
    rw [iterUnary_succ, iterUnary_zero, hinit, outerMaskStep_spec]
    simp only [Nat.lt_irrefl, ↓reduceIte, hL, Nat.add_zero,
      nthUnaryToken_flatMap_encodeUnaryNat]
    have hget : (pre ++ (tok :: bdFormTokens φ) ++ rest).getD pre.length 0 = tok := by
      simp [List.getD_eq_getElem?_getD]
    simp only [hget, decide_eq_true htok, ite_true]
    have hbd : bdTokenLen ((pre ++ (tok :: bdFormTokens φ) ++ rest).flatMap encodeUnaryNat)
        (pre.length + 1) = (bdFormTokens φ).length := by
      have hspec := bdTokenLen_spec φ (pre ++ [tok]) rest
      simpa [List.append_assoc] using hspec
    rw [hbd]; simp [List.append_assoc]
  have hdrain := iterUnary_outerMaskStep_drain true L (pre.length + 1)
    (bdFormTokens φ).length (mask ++ [true])
    (fun y ↦ iterUnary (fun p ↦ outerMaskStep true ((p.1.1, pre.length + p.1.2), p.2))
      initFn y 1)
    (by simpa [List.append_assoc] using hstep1) (bdFormTokens φ).length le_rfl
  rw [Nat.sub_self] at hdrain
  simpa [Nat.add_assoc, List.append_assoc] using hdrain

private lemma iterUnary_outerMask_four (L : List Bool) :
    ∀ (β : FourLukProbNatForm) (pre rest : List ℕ) (mask : List Bool)
      (initFn : List Bool → List Bool),
      L = (pre ++ fourLukProbTokens β ++ rest).flatMap encodeUnaryNat →
      initFn L = encodeUnaryNat 0 ++ mask →
      iterUnary (fun p ↦ outerMaskStep true ((p.1.1, pre.length + p.1.2), p.2))
        initFn L (fourLukProbTokens β).length =
        encodeUnaryNat 0 ++ (mask ++ fourLukProbOuterMask β)
  | .bl φ, pre, rest, mask, initFn, hL, hinit =>
      iterUnary_outerMask_four_atom L 0 (by decide) φ pre rest mask initFn hL hinit
  | .db φ, pre, rest, mask, initFn, hL, hinit =>
      iterUnary_outerMask_four_atom L 1 (by decide) φ pre rest mask initFn hL hinit
  | .cf φ, pre, rest, mask, initFn, hL, hinit =>
      iterUnary_outerMask_four_atom L 2 (by decide) φ pre rest mask initFn hL hinit
  | .uc φ, pre, rest, mask, initFn, hL, hinit =>
      iterUnary_outerMask_four_atom L 3 (by decide) φ pre rest mask initFn hL hinit
  | .sim β, pre, rest, mask, initFn, hL, hinit => by
      rw [fourLukProbTokens_sim, List.length_cons,
        show (fourLukProbTokens β).length + 1 = 1 + (fourLukProbTokens β).length by omega,
        iterUnary_add]
      have hstep1 : iterUnary (fun p ↦ outerMaskStep true ((p.1.1, pre.length + p.1.2), p.2))
          initFn L 1 = encodeUnaryNat 0 ++ (mask ++ [true]) := by
        rw [iterUnary_succ, iterUnary_zero, hinit, outerMaskStep_spec]
        simp only [Nat.lt_irrefl, ↓reduceIte, hL, Nat.add_zero,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ fourLukProbTokens (.sim β) ++ rest).getD pre.length 0 = 4 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; rfl
      have hrec := iterUnary_outerMask_four L β (pre ++ [4]) rest (mask ++ [true])
        (fun y ↦ iterUnary (fun p ↦ outerMaskStep true ((p.1.1, pre.length + p.1.2), p.2))
          initFn y 1)
        (by simpa [List.append_assoc] using hL) (by simpa [List.append_assoc] using hstep1)
      simpa [fourLukProbOuterMask, Nat.add_assoc, List.append_assoc] using hrec
  | .tri β, pre, rest, mask, initFn, hL, hinit => by
      rw [fourLukProbTokens_tri, List.length_cons,
        show (fourLukProbTokens β).length + 1 = 1 + (fourLukProbTokens β).length by omega,
        iterUnary_add]
      have hstep1 : iterUnary (fun p ↦ outerMaskStep true ((p.1.1, pre.length + p.1.2), p.2))
          initFn L 1 = encodeUnaryNat 0 ++ (mask ++ [true]) := by
        rw [iterUnary_succ, iterUnary_zero, hinit, outerMaskStep_spec]
        simp only [Nat.lt_irrefl, ↓reduceIte, hL, Nat.add_zero,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ fourLukProbTokens (.tri β) ++ rest).getD pre.length 0 = 5 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; rfl
      have hrec := iterUnary_outerMask_four L β (pre ++ [5]) rest (mask ++ [true])
        (fun y ↦ iterUnary (fun p ↦ outerMaskStep true ((p.1.1, pre.length + p.1.2), p.2))
          initFn y 1)
        (by simpa [List.append_assoc] using hL) (by simpa [List.append_assoc] using hstep1)
      simpa [fourLukProbOuterMask, Nat.add_assoc, List.append_assoc] using hrec
  | .imp β β', pre, rest, mask, initFn, hL, hinit => by
      rw [fourLukProbTokens_imp, List.length_cons, List.length_append,
        show (fourLukProbTokens β).length + (fourLukProbTokens β').length + 1 =
          (1 + (fourLukProbTokens β).length) + (fourLukProbTokens β').length by omega]
      conv_lhs => rw [iterUnary_add]
      have hstep1 : iterUnary (fun p ↦ outerMaskStep true ((p.1.1, pre.length + p.1.2), p.2))
          initFn L 1 = encodeUnaryNat 0 ++ (mask ++ [true]) := by
        rw [iterUnary_succ, iterUnary_zero, hinit, outerMaskStep_spec]
        simp only [Nat.lt_irrefl, ↓reduceIte, hL, Nat.add_zero,
          nthUnaryToken_flatMap_encodeUnaryNat]
        have hget : (pre ++ fourLukProbTokens (.imp β β') ++ rest).getD pre.length 0 = 6 := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]; rfl
      have h1 : iterUnary (fun p ↦ outerMaskStep true ((p.1.1, pre.length + p.1.2), p.2))
          initFn L (1 + (fourLukProbTokens β).length) =
          encodeUnaryNat 0 ++ (mask ++ true :: fourLukProbOuterMask β) := by
        rw [iterUnary_add]
        have h1' := iterUnary_outerMask_four L β (pre ++ [6]) (fourLukProbTokens β' ++ rest)
          (mask ++ [true])
          (fun y ↦ iterUnary (fun p ↦ outerMaskStep true ((p.1.1, pre.length + p.1.2), p.2))
            initFn y 1)
          (by simpa [List.append_assoc] using hL) (by simpa [List.append_assoc] using hstep1)
        simpa [Nat.add_assoc, List.append_assoc] using h1'
      have h2 := iterUnary_outerMask_four L β' (pre ++ [6] ++ fourLukProbTokens β) rest
        (mask ++ [true] ++ fourLukProbOuterMask β)
        (fun y ↦ iterUnary (fun p ↦ outerMaskStep true ((p.1.1, pre.length + p.1.2), p.2))
          initFn y (1 + (fourLukProbTokens β).length))
        (by simpa [List.append_assoc] using hL) (by simpa [List.append_assoc] using h1)
      dsimp only
      simp only [List.length_append, List.length_singleton] at h2
      have heq :
          (fun p : (List Bool × ℕ) × List Bool ↦
            outerMaskStep true
              ((p.1.1, pre.length + 1 + (fourLukProbTokens β).length + p.1.2), p.2)) =
          (fun p ↦
            outerMaskStep true
              ((p.1.1, pre.length + (1 + (fourLukProbTokens β).length + p.1.2)), p.2)) := by
        funext p; congr 3; omega
      rw [← heq]
      simpa [fourLukProbOuterMask, Nat.add_assoc, List.append_assoc] using h2

lemma outerMask_four_eq (β : FourLukProbNatForm) :
    outerMask true (encodeFourLukProbForm β) = fourLukProbOuterMask β := by
  rw [encodeFourLukProbForm_def]; dsimp only [outerMask]
  rw [numTokens_flatMap_encodeUnaryNat]
  have h := iterUnary_outerMask_four ((fourLukProbTokens β).flatMap encodeUnaryNat) β [] [] []
    (fun _ ↦ encodeUnaryNat 0) (by simp) rfl
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at h
  rw [h, nthUnaryToken_encodeUnaryNat_append 0 (fourLukProbOuterMask β) 0]
  have hlen : (encodeUnaryNat 0 ++ fourLukProbOuterMask β).length - 1 =
      (fourLukProbOuterMask β).length := by
    simp [length_encodeUnaryNat]
  rw [hlen]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  have hge : (encodeUnaryNat 0).length ≤ 1 + i := by simp [length_encodeUnaryNat]
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_append_right hge, length_encodeUnaryNat, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hi, Option.getD_some]

lemma computableInPolyTime_outerMask (isFour : Bool) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (outerMask isFour) := by
  let encStep := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
    (id : List Bool → List Bool)
  have hL : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q ↦ q.1.1) :=
    pfst.comp pfst
  have hk : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hskip : ComputableInPolyTime encStep unaryUnit (fun q ↦ nthUnaryToken q.2 0) :=
    ptok psnd (pconst 0)
  have hmask : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ (List.range (q.2.length - (nthUnaryToken q.2 0 + 1))).map
        fun i ↦ q.2.getD (nthUnaryToken q.2 0 + 1 + i) false) :=
    pslice _ _ _ psnd (padd hskip (pconst 1)) (psub (plen psnd) (padd hskip (pconst 1)))
  have ht : ComputableInPolyTime encStep unaryUnit (fun q ↦ nthUnaryToken q.1.1 q.1.2) :=
    ptok hL hk
  have hisAtom : ComputableInPolyTime encStep encodeBool
      (fun q ↦ if isFour then decide (nthUnaryToken q.1.1 q.1.2 ≤ 3)
        else decide (nthUnaryToken q.1.1 q.1.2 = 0)) := by
    cases isFour
    · exact peq ht (pconst 0)
    · exact ple ht (pconst 3)
  have hbd : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ bdTokenLen q.1.1 (q.1.2 + 1)) :=
    (hL.prodMk (padd hk (pconst 1))).comp computableInPolyTime_bdTokenLen
  have hnewSkip : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ if (if isFour then decide (nthUnaryToken q.1.1 q.1.2 ≤ 3)
        else decide (nthUnaryToken q.1.1 q.1.2 = 0)) then bdTokenLen q.1.1 (q.1.2 + 1) else 0) :=
    (ComputableInPolyTime.ite hisAtom hbd (pconst 0)).of_eq fun _ ↦ rfl
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) (outerMaskStep isFour) :=
    (ComputableInPolyTime.ite (plt (pconst 0) hskip)
      (papp (papp (pencNat (psub hskip (pconst 1))) hmask) (pconst [false]))
      (papp (papp (pencNat hnewSkip) hmask) (pconst [true]))).of_eq fun q ↦ by
      simp only [outerMaskStep, decide_eq_true_eq]
  have hinv : ∀ (L : List Bool) (j : ℕ),
      ∃ (skip : ℕ) (mask : List Bool),
        iterUnary (outerMaskStep isFour) (fun _ ↦ encodeUnaryNat 0) L j =
          encodeUnaryNat skip ++ mask ∧ skip ≤ 1 + 2 * numTokens L ∧ mask.length = j := by
    intro L j; induction j with
    | zero => exact ⟨0, [], by simp, Nat.zero_le _, rfl⟩
    | succ j ih =>
      obtain ⟨skip, mask, hst, hskipLe, hmaskLen⟩ := ih
      rw [iterUnary_succ, hst, outerMaskStep_spec]
      split_ifs with h0 his hcond
      · exact ⟨skip - 1, mask ++ [false], by simp [List.append_assoc], by omega,
          by simp [hmaskLen]⟩
      · exact ⟨bdTokenLen L (j + 1), mask ++ [true], by simp [List.append_assoc],
          bdTokenLen_le L (j + 1), by simp [hmaskLen]⟩
      · exact ⟨0, mask ++ [true], by simp [List.append_assoc], Nat.zero_le _, by simp [hmaskLen]⟩
      · exact ⟨bdTokenLen L (j + 1), mask ++ [true], by simp [List.append_assoc],
          bdTokenLen_le L (j + 1), by simp [hmaskLen]⟩
      · exact ⟨0, mask ++ [true], by simp [List.append_assoc], Nat.zero_le _, by simp [hmaskLen]⟩
  have hlenBound : ∀ (L : List Bool) (j : ℕ), j ≤ numTokens L →
      (iterUnary (outerMaskStep isFour) (fun _ ↦ encodeUnaryNat 0) L j).length ≤
        (Polynomial.C 3 * Polynomial.X + Polynomial.C 2).eval L.length := by
    intro L j hj
    obtain ⟨skip, mask, hst, hskipLe, hmaskLen⟩ := hinv L j
    rw [hst, List.length_append, length_encodeUnaryNat, hmaskLen]
    have hnt : numTokens L ≤ L.length := numTokens_le_length L
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hiter := computableInPolyTime_numTokens.iterate_unary
    (pconst (encodeUnaryNat 0)) hstep _ hlenBound
  have hskipOut : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ nthUnaryToken
        (iterUnary (outerMaskStep isFour) (fun _ ↦ encodeUnaryNat 0) L (numTokens L)) 0) :=
    ptok hiter (pconst 0)
  exact pslice _ _ _
    hiter (padd hskipOut (pconst 1)) (psub (plen hiter) (padd hskipOut (pconst 1)))

end Papers.arxiv_2303_04565
