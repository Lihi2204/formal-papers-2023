module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, Nicolás Ciancaglini,
   Guido Bellomo, Santiago Figueira, Ariel Bendersky, "Towards exact algorithmic proofs of
   maximal mutually unbiased bases sets in arbitrary integer dimension", arXiv:2309.12399,
   https://arxiv.org/abs/2309.12399. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12399.MUBFormula
public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.ExistsReal
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Range
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Space
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.RealAlgebraic.Controlled
import CslibFrontier.Computability.Complexity.RealAlgebraic.ControlledBoundedSum
import CslibFrontier.Computability.Complexity.RealAlgebraic.ControlledFeasibility
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Logics.RealArithmetic.FormulaTokenDecoding
import CslibFrontier.Logics.RealArithmetic.TermTokenDecoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computational Complexity of the MUB Decision Problem (`∃ℝ`, `PSPACE`, `EXP`)

This module formalizes the complexity-theoretic claims of Section 4 (`main.tex:176-177`) and
Section 7 (`main.tex:272`) of `arXiv:2309.12399`:

- **MUB Decision Problem**: `MUBDecisionProblem := {p : ℕ × ℕ | 0 < p.2 ∧ ExistsMUB p.2 p.1}`
  (given `(k, d)` in unary so the polynomial system has polynomial size `O(k^2 d^3)` in the input
  length, decide whether `k` mutually unbiased bases exist in `ℂ^d`).
- **Membership in `∃ℝ`** (`Cslib.Complexity.ExistsReal`): polynomial-time many-one reduction
  producing the encoded existential real-arithmetic formula `mubETRFormula d k`.
- **Membership in `PSPACE` and `EXP`**: constructing `mubSumSqPoly d k` as a
  `Cslib.Complexity.RealAlgebraic.Controlled` integer polynomial family at counting level `2`,
  yielding `MUBDecisionProblem ∈ CountingLevel 28`, hence `∈ PSPACE` and `∈ EXP` under standard
  Lean axioms.
- **Exact finite-search reduction for `maxMUB d`**: computing `maxMUB d` reduces to `d` calls to
  `MUBDecisionProblem (k, d)` over `k ∈ {2, ..., d + 1}`.

## Main definitions

- `Papers.arxiv_2309_12399.MUBDecisionProblem`: the decision problem for existence of `k` MUBs
  in dimension `d > 0`.
- `Papers.arxiv_2309_12399.mubToETRWord`: polynomial-time many-one reduction from
  `MUBDecisionProblem` to `Cslib.Complexity.ETR`.

## Main results

- `Papers.arxiv_2309_12399.mubDecisionProblem_mem_ExistsReal`:
  `MUBDecisionProblem ∈ Cslib.Complexity.ExistsReal (encPair encUnary encUnary)`.
- `Papers.arxiv_2309_12399.mubDecisionProblem_mem_countingLevel`:
  `MUBDecisionProblem ∈ Cslib.Complexity.CountingLevel 28 (encPair encUnary encUnary)`.
- `Papers.arxiv_2309_12399.mubDecisionProblem_mem_PSPACE`:
  `MUBDecisionProblem ∈ Cslib.Complexity.PSPACE (encPair encUnary encUnary)`.
- `Papers.arxiv_2309_12399.mubDecisionProblem_mem_EXP`:
  `MUBDecisionProblem ∈ Cslib.Complexity.EXP (encPair encUnary encUnary)`.
- `Papers.arxiv_2309_12399.maxMUB_eq_findGreatest`: finite-search characterization of `maxMUB d`.
-/

public section

namespace Papers.arxiv_2309_12399

open MvPolynomial Cslib.Complexity Cslib.Complexity.RealAlgebraic
  Cslib.Logic.RealArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

/-- **The MUB Decision Problem** (`main.tex:176-177,272`):
for input `(k, d) : ℕ × ℕ`, accept iff `d > 0` and there exist `k` mutually unbiased bases in
`ℂ^d`. -/
@[expose] def MUBDecisionProblem : Set (ℕ × ℕ) :=
  {p | 0 < p.2 ∧ ExistsMUB p.2 p.1}

/-- Membership characterization of `MUBDecisionProblem`. -/
theorem mem_mubDecisionProblem_iff {k d : ℕ} :
    (k, d) ∈ MUBDecisionProblem ↔ 0 < d ∧ ExistsMUB d k :=
  Iff.rfl

section ExistsRealReduction

private def constTok (z : ℤ) : TermToken := Sum.inl z
private def varTok (i : ℕ) : TermToken := Sum.inr (Sum.inl i)
private def addTok : TermToken := Sum.inr (Sum.inr (Sum.inl ()))
private def mulTok : TermToken := Sum.inr (Sum.inr (Sum.inr ()))

/-- Flat prefix token list for `raFinSum` over `n` terms generated by `f : ℕ → List TermToken`. -/
private def sumToks (n : ℕ) (f : ℕ → List TermToken) : List TermToken :=
  List.replicate n addTok ++ [constTok 0] ++ (List.range n).flatMap f

/-- Raw variable index formula matching `mubVarIdx`. -/
private def rawVarIdx (d m i r part : ℕ) : ℕ :=
  ((m * d + i) * d + r) * 2 + part

private def innerReToks (d m n i j : ℕ) : List TermToken :=
  sumToks d fun r =>
    [addTok, mulTok, varTok (rawVarIdx d m i r 0), varTok (rawVarIdx d n j r 0),
     mulTok, varTok (rawVarIdx d m i r 1), varTok (rawVarIdx d n j r 1)]

private def innerImToks (d m n i j : ℕ) : List TermToken :=
  sumToks d fun r =>
    [addTok, mulTok, varTok (rawVarIdx d m i r 1), varTok (rawVarIdx d n j r 0),
     mulTok, constTok (-1), mulTok, varTok (rawVarIdx d m i r 0), varTok (rawVarIdx d n j r 1)]

private def mubEqToks (d m n i j : ℕ) : List TermToken :=
  let reT := innerReToks d m n i j
  let imT := innerImToks d m n i j
  let normT := [addTok, mulTok] ++ reT ++ reT ++ [mulTok] ++ imT ++ imT
  if m ≠ n then
    [addTok, mulTok, constTok (d : ℤ)] ++ normT ++ [constTok (-1)]
  else if i = j then
    [addTok] ++ normT ++ [constTok (-1)]
  else
    normT

private def mubSumSqToks (d k : ℕ) : List TermToken :=
  sumToks k fun m =>
    sumToks k fun n =>
      sumToks d fun i =>
        sumToks d fun j =>
          let t := mubEqToks d m n i j
          [mulTok] ++ t ++ t

/-- Explicit polynomial-time reduction emitting the encoded `ETR` formula word for `(k, d)`. -/
def mubToETRWord (p : ℕ × ℕ) : List Bool :=
  if p.2 = 0 then
    encList encFormulaToken [Sum.inl ()]
  else
    encList encFormulaToken [Sum.inr (Sum.inl (encList encTermToken (mubSumSqToks p.2 p.1)))]

private theorem encTerm_eq_encList {n : ℕ} (t : Term n) :
    encTerm n t = encList encTermToken ((encTerm_tokens n t).map TermToken.ofFin) := by
  have hdec := termTokensDecoder_decode_encTerm t
  exact ((termTokensDecoder.decode_eq_some_iff _ _).mp hdec).symm

private theorem encFormula_eq_encList {n : ℕ} (p : Formula n) :
    encFormula n p =
      encList encFormulaToken ((encFormula_tokens n p).map FormulaToken.encodeTerms) := by
  have hdec := formulaTokensDecoder_decode_encFormula p
  exact ((formulaTokensDecoder.decode_eq_some_iff _ _).mp hdec).symm

private theorem encTerm_tokens_mubSumSqRATerm (d k : ℕ) :
    (encTerm_tokens (2 * k * d ^ 2) (mubSumSqRATerm d k)).map TermToken.ofFin =
      mubSumSqToks d k := by
  -- Helper lemma matching `raFinSum` token streams against `sumToks`.
  have hraSum : ∀ {n : ℕ} (f : Fin n → Term (2 * k * d ^ 2)) (g : ℕ → List TermToken),
      (∀ i : Fin n, (encTerm_tokens (2 * k * d ^ 2) (f i)).map TermToken.ofFin = g i.1) →
      (encTerm_tokens (2 * k * d ^ 2) (raFinSum f)).map TermToken.ofFin = sumToks n g := by
    intro n
    induction n with
    | zero =>
      intro f g _
      rfl
    | succ n ih =>
      intro f g hfg
      have hih := ih (fun i => f i.castSucc) g (fun i => hfg i.castSucc)
      have hlast := hfg (Fin.last n)
      rw [raFinSum_succ]
      simp only [encTerm_tokens, List.map_cons, List.map_append, List.append_nil] at hih ⊢
      rw [hih, hlast]
      simp only [sumToks, List.replicate_succ, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append,
        List.append_assoc, Fin.val_last, TermToken.ofFin, Sum.map_inr, id_eq, addTok]
  have hre : ∀ (m n : Fin k) (i j : Fin d),
      (encTerm_tokens (2 * k * d ^ 2) (mubInnerReTerm d k m n i j)).map TermToken.ofFin =
        innerReToks d m.1 n.1 i.1 j.1 := by
    intro m n i j
    exact hraSum _ _ fun r => rfl
  have him : ∀ (m n : Fin k) (i j : Fin d),
      (encTerm_tokens (2 * k * d ^ 2) (mubInnerImTerm d k m n i j)).map TermToken.ofFin =
        innerImToks d m.1 n.1 i.1 j.1 := by
    intro m n i j
    exact hraSum _ _ fun r => rfl
  have heq : ∀ (m n : Fin k) (i j : Fin d),
      (encTerm_tokens (2 * k * d ^ 2) (mubEqRATerm d k m n i j)).map TermToken.ofFin =
        mubEqToks d m.1 n.1 i.1 j.1 := by
    intro m n i j
    dsimp only [mubEqToks]
    by_cases hmn : m ≠ n
    · have hmn' : m.1 ≠ n.1 := fun h => hmn (Fin.ext h)
      rw [mubEqRATerm_of_ne d k hmn i j, ite_eq_left hmn']
      simp only [encTerm_tokens, List.map_cons, List.map_append, List.map_nil,
        hre m n i j, him m n i j]
      simp only [TermToken.ofFin, Sum.map_inl, Sum.map_inr, id_eq, addTok, mulTok, constTok,
        List.cons_append, List.nil_append, List.append_nil, List.append_assoc]
    · have hmnEq : m = n := not_ne_iff.mp hmn
      have hmn' : ¬ (m.1 ≠ n.1) := fun h => hmn (fun h' => h (congrArg Fin.val h'))
      rw [ite_eq_right hmn']
      by_cases hij : i = j
      · have hij' : i.1 = j.1 := congrArg Fin.val hij
        rw [mubEqRATerm_of_eq_eq d k hmnEq hij, ite_eq_left hij']
        simp only [encTerm_tokens, List.map_cons, List.map_append, List.map_nil,
          hre m n i j, him m n i j]
        simp only [TermToken.ofFin, Sum.map_inl, Sum.map_inr, id_eq, addTok, mulTok, constTok,
          List.cons_append, List.nil_append, List.append_nil, List.append_assoc]
      · have hij' : ¬ (i.1 = j.1) := fun h => hij (Fin.ext h)
        rw [mubEqRATerm_of_eq_ne d k hmnEq hij, ite_eq_right hij']
        simp only [encTerm_tokens, List.map_cons, List.map_append, List.map_nil,
          hre m n i j, him m n i j]
        simp only [TermToken.ofFin, Sum.map_inr, id_eq, addTok, mulTok,
          List.cons_append, List.nil_append, List.append_nil, List.append_assoc]
  refine hraSum _ _ fun m => hraSum _ _ fun n => hraSum _ _ fun i => hraSum _ _ fun j => ?_
  simp only [encTerm_tokens, List.map_cons, List.map_append, List.map_nil, heq m n i j]
  simp only [TermToken.ofFin, Sum.map_inr, id_eq, mulTok, List.cons_append, List.nil_append,
    List.append_nil]

/-- Exact `ETR` equivalence for `mubToETRWord`. -/
theorem mubToETRWord_mem_ETR_iff (p : ℕ × ℕ) :
    mubToETRWord p ∈ ETR ↔ p ∈ MUBDecisionProblem := by
  rcases p with ⟨k, d⟩
  by_cases hd : d = 0
  · subst hd
    have hword : mubToETRWord (k, 0) = encFormula 0 .false := by
      simp only [mubToETRWord, ↓reduceIte]
      rw [encFormula_eq_encList]
      rfl
    rw [hword, encFormula_mem_ETR]
    simp [MUBDecisionProblem, Formula.solutionSet]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hword : mubToETRWord (k, d) = encFormula (2 * k * d ^ 2) (mubETRFormula d k) := by
      simp only [mubToETRWord, hd, ↓reduceIte]
      rw [encFormula_eq_encList, mubETRFormula_eq_eqZero]
      simp only [encFormula_tokens, List.map_cons, List.map_nil, FormulaToken.encodeTerms,
        Sum.map_inr, Sum.map_inl, encTerm_eq_encList, encTerm_tokens_mubSumSqRATerm]
    rw [hword, encFormula_mubETRFormula_mem_ETR_iff hdpos, mem_mubDecisionProblem_iff]
    exact (and_iff_right hdpos).symm

private theorem computableInPolyTime_mubToETRWord :
    ComputableInPolyTime mubToETRWord (encPair encUnary encUnary) encBits := by
  have hencTok : ComputableInPolyTime (encList encTermToken) (encList encTermToken) encBits :=
    of_eq fun _ => rfl
  have hencForm : ComputableInPolyTime (encList encFormulaToken)
    (encList encFormulaToken) encBits :=
    of_eq fun _ => rfl
  have hraw : ∀ {γ : Type} {encIn : γ ↪ List Bool} {d m i r part : γ → ℕ},
      ComputableInPolyTime d encIn encUnary →
      ComputableInPolyTime m encIn encUnary →
      ComputableInPolyTime i encIn encUnary →
      ComputableInPolyTime r encIn encUnary →
      ComputableInPolyTime part encIn encUnary →
      ComputableInPolyTime (fun x => rawVarIdx (d x) (m x) (i x) (r x) (part x))
        encIn encUnary := by
    intro γ encIn d m i r part hd hm hi hr hp
    unfold rawVarIdx
    fun_prop
  have hvarTok : ∀ {γ : Type} {encIn : γ ↪ List Bool} {idx : γ → ℕ},
      ComputableInPolyTime idx encIn encUnary →
      ComputableInPolyTime (fun x => varTok (idx x)) encIn encTermToken := by
    intro γ encIn idx hidx
    unfold varTok
    fun_prop
  have hconstTok : ∀ {γ : Type} {encIn : γ ↪ List Bool} {z : γ → ℤ},
      ComputableInPolyTime z encIn encIntBin →
      ComputableInPolyTime (fun x => constTok (z x)) encIn encTermToken := by
    intro γ encIn z hz
    unfold constTok
    fun_prop
  have hsumToks : ∀ {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
      {f : γ → ℕ → List TermToken},
      ComputableInPolyTime n encIn encUnary →
      ComputableInPolyTime (fun q : γ × ℕ => f q.1 q.2) (encPair encIn encUnary)
        (encList encTermToken) →
      ComputableInPolyTime (fun x => sumToks (n x) (f x)) encIn (encList encTermToken) := by
    intro γ encIn n f hn hf
    unfold sumToks
    fun_prop
  -- Build `innerReToks`, `innerImToks`, `mubEqToks`, `mubSumSqToks` step by step.
  let enc4 := encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
    encUnary) encUnary
  have hRe : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        innerReToks q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      enc4 (encList encTermToken) := by
    unfold innerReToks
    refine hsumToks (by fun_prop) ?_
    have hd : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.1.1.2) (encPair enc4 encUnary) encUnary := by fun_prop
    have hm : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.1.2) (encPair enc4 encUnary) encUnary := by fun_prop
    have hn : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.2) (encPair enc4 encUnary) encUnary := by fun_prop
    have hi : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.1.2) (encPair enc4 encUnary) encUnary := by fun_prop
    have hj : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.2) (encPair enc4 encUnary) encUnary := by fun_prop
    have hr : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.2) (encPair enc4 encUnary) encUnary := by fun_prop
    have hv1 := hvarTok (hraw hd hm hi hr (.const 0))
    have hv2 := hvarTok (hraw hd hn hj hr (.const 0))
    have hv3 := hvarTok (hraw hd hm hi hr (.const 1))
    have hv4 := hvarTok (hraw hd hn hj hr (.const 1))
    fun_prop
  have hIm : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        innerImToks q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      enc4 (encList encTermToken) := by
    unfold innerImToks
    refine hsumToks (by fun_prop) ?_
    have hd : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.1.1.2) (encPair enc4 encUnary) encUnary := by fun_prop
    have hm : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.1.2) (encPair enc4 encUnary) encUnary := by fun_prop
    have hn : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.2) (encPair enc4 encUnary) encUnary := by fun_prop
    have hi : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.1.2) (encPair enc4 encUnary) encUnary := by fun_prop
    have hj : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.2) (encPair enc4 encUnary) encUnary := by fun_prop
    have hr : ComputableInPolyTime (fun q : (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        q.2) (encPair enc4 encUnary) encUnary := by fun_prop
    have hv1 := hvarTok (hraw hd hm hi hr (.const 1))
    have hv2 := hvarTok (hraw hd hn hj hr (.const 0))
    have hv3 := hvarTok (hraw hd hm hi hr (.const 0))
    have hv4 := hvarTok (hraw hd hn hj hr (.const 1))
    fun_prop
  have happ : ∀ {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → List TermToken},
      ComputableInPolyTime a encIn (encList encTermToken) →
      ComputableInPolyTime b encIn (encList encTermToken) →
      ComputableInPolyTime (fun x => a x ++ b x) encIn (encList encTermToken) := by
    intro γ encIn a b ha hb
    fun_prop
  have hcons : ∀ {γ : Type} {encIn : γ ↪ List Bool} {a : γ → TermToken} {b : γ → List TermToken},
      ComputableInPolyTime a encIn encTermToken →
      ComputableInPolyTime b encIn (encList encTermToken) →
      ComputableInPolyTime (fun x => a x :: b x) encIn (encList encTermToken) := by
    intro γ encIn a b ha hb
    fun_prop
  have hEq : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        mubEqToks q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      enc4 (encList encTermToken) := by
    unfold mubEqToks
    have hnorm : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          let reT := innerReToks q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2
          let imT := innerImToks q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2
          [addTok, mulTok] ++ reT ++ reT ++ [mulTok] ++ imT ++ imT)
        enc4 (encList encTermToken) :=
      happ (happ (happ (happ (happ (.const [addTok, mulTok]) hRe) hRe) (.const [mulTok])) hIm) hIm
    have hdTok : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => constTok (q.1.1.1.1.2 : ℤ))
        enc4 encTermToken :=
      hconstTok (intBin_natCast_unary.comp (by fun_prop))
    have hmn : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => decide (q.1.1.1.2 ≠ q.1.1.2))
        enc4 encBool := by
      have hm4 : ComputableInPolyTime
          (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) enc4 encUnary := by fun_prop
      have hn4 : ComputableInPolyTime
          (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) enc4 encUnary := by fun_prop
      have heq := unary_beq hm4 hn4
      exact (bool_not.comp heq).of_enc_eq fun q =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
    have hij : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => decide (q.1.2 = q.2))
        enc4 encBool := by
      have hi4 : ComputableInPolyTime
          (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) enc4 encUnary := by fun_prop
      have hj4 : ComputableInPolyTime
          (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.2) enc4 encUnary := by fun_prop
      have heq := unary_beq hi4 hj4
      exact heq.of_enc_eq fun q => congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
    have hb1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          let reT := innerReToks q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2
          let imT := innerImToks q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2
          [addTok, mulTok, constTok (q.1.1.1.1.2 : ℤ)] ++
            ([addTok, mulTok] ++ reT ++ reT ++ [mulTok] ++ imT ++ imT) ++ [constTok (-1)])
        enc4 (encList encTermToken) :=
      happ (happ (hcons (.const addTok) (hcons (.const mulTok) (hcons hdTok (.const [])))) hnorm)
        (.const [constTok (-1)])
    have hb2 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          let reT := innerReToks q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2
          let imT := innerImToks q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2
          [addTok] ++ ([addTok, mulTok] ++ reT ++ reT ++ [mulTok] ++ imT ++ imT) ++ [constTok (-1)])
        enc4 (encList encTermToken) :=
      happ (happ (.const [addTok]) hnorm) (.const [constTok (-1)])
    exact ite_decide hmn hb1 (ite_decide hij hb2 hnorm)
  have hSumSq : ComputableInPolyTime (fun p : ℕ × ℕ => mubSumSqToks p.2 p.1)
      (encPair encUnary encUnary) (encList encTermToken) := by
    unfold mubSumSqToks
    refine hsumToks (by fun_prop) ?_
    refine hsumToks (by fun_prop) ?_
    refine hsumToks (by fun_prop) ?_
    refine hsumToks (by fun_prop) ?_
    exact happ (happ (.const [mulTok]) hEq) hEq
  have hTermBits : ComputableInPolyTime
      (fun p : ℕ × ℕ => encList encTermToken (mubSumSqToks p.2 p.1))
      (encPair encUnary encUnary) encBits :=
    hencTok.comp hSumSq
  have hFormNonzero : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        encList encFormulaToken [Sum.inr (Sum.inl (encList encTermToken (mubSumSqToks p.2 p.1)))])
      (encPair encUnary encUnary) encBits := by
    refine hencForm.comp ?_
    fun_prop
  have hdZero : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0))
      (encPair encUnary encUnary) encBool := by
    have hd2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
        (encPair encUnary encUnary) encUnary := by fun_prop
    have heq := unary_beq hd2 (.const 0)
    exact heq.of_enc_eq fun p => congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  exact ite_decide hdZero (.const (encList encFormulaToken [Sum.inl ()])) hFormNonzero

/-- **Existential Theory of the Reals membership (`∃ℝ`)** (`main.tex:177,272`):
deciding whether `k` MUBs exist in `ℂ^d` (with `(k, d)` encoded in unary) belongs to
`Cslib.Complexity.ExistsReal`. -/
theorem mubDecisionProblem_mem_ExistsReal :
    MUBDecisionProblem ∈ ExistsReal (encPair encUnary encUnary) :=
  ⟨mubToETRWord, computableInPolyTime_mubToETRWord, fun p => (mubToETRWord_mem_ETR_iff p).symm⟩

end ExistsRealReduction

section ControlledPSPACE

private abbrev encKD : (ℕ × ℕ) ↪ List Bool := encPair encUnary encUnary
private abbrev encKDQ : ((ℕ × ℕ) × ℕ) ↪ List Bool := encPair encKD encNat
private abbrev encKDQR : (((ℕ × ℕ) × ℕ) × ℕ) ↪ List Bool := encPair encKDQ encNat

/-- Padded variable count `2 * k * d ^ 2 + 1` (always positive, so `0 : Fin (mubArity w)`
exists). -/
private def mubArity (w : ℕ × ℕ) : ℕ :=
  2 * w.1 * w.2 ^ 2 + 1

private theorem computableInPolyTime_mubArity :
    ComputableInPolyTime mubArity encKD encUnary := by
  have h : mubArity = fun w : ℕ × ℕ => 2 * w.1 * (w.2 * w.2) + 1 := by
    funext ⟨k, d⟩; simp [mubArity, sq]
  rw [h]
  fun_prop

/-- Decode `(m, n, i, j)` from flat equation index `q < k * k * d * d` into unary-capped values. -/
private def decM (k d q : ℕ) : ℕ := min k (q / (k * d * d))
private def decN (k d q : ℕ) : ℕ := min k ((q / (d * d)) % k)
private def decI (d q : ℕ) : ℕ := min d ((q / d) % d)
private def decJ (d q : ℕ) : ℕ := min d (q % d)

private def safeMubIdx (w : ℕ × ℕ) (m i r part : ℕ) : Fin (mubArity w) :=
  ⟨min (((m * w.2 + i) * w.2 + r) * 2 + part) (2 * w.1 * w.2 ^ 2), by
    dsimp only [mubArity]
    omega⟩

private theorem safeMubIdx_val_eq {k d m i r part : ℕ}
    (hm : m < k) (hi : i < d) (hr : r < d) (hp : part < 2) :
    (safeMubIdx (k, d) m i r part).val =
      (mubVarIdx d k ⟨m, hm⟩ ⟨i, hi⟩ ⟨r, hr⟩ ⟨part, hp⟩).val := by
  have hlt := (mubVarIdx d k ⟨m, hm⟩ ⟨i, hi⟩ ⟨r, hr⟩ ⟨part, hp⟩).2
  rw [mubVarIdx_val] at hlt ⊢
  dsimp only [safeMubIdx]
  exact Nat.min_eq_left (Nat.le_of_lt hlt)

/-- Polynomial-time computability of the decoded unary indices `(decM, decN, decI, decJ)`. -/
private theorem computableInPolyTime_decM :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decM p.1.1 p.1.2 p.2) encKDQ encUnary := by
  unfold decM
  have hkU : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encKDQ encUnary := by fun_prop
  have hdU : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encKDQ encUnary := by fun_prop
  have hkB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encKDQ encNat :=
    unary_to_binary.comp hkU
  have hdB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encKDQ encNat :=
    unary_to_binary.comp hdU
  have hqB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encKDQ encNat := by fun_prop
  exact binary_min_unary' hkU (binary_div' hqB (binary_mul' (binary_mul' hkB hdB) hdB))

private theorem computableInPolyTime_decN :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decN p.1.1 p.1.2 p.2) encKDQ encUnary := by
  unfold decN
  have hkU : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encKDQ encUnary := by fun_prop
  have hdU : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encKDQ encUnary := by fun_prop
  have hkB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encKDQ encNat :=
    unary_to_binary.comp hkU
  have hdB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encKDQ encNat :=
    unary_to_binary.comp hdU
  have hqB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encKDQ encNat := by fun_prop
  exact binary_min_unary' hkU (binary_mod' (binary_div' hqB (binary_mul' hdB hdB)) hkB)

private theorem computableInPolyTime_decI :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decI p.1.2 p.2) encKDQ encUnary := by
  unfold decI
  have hdU : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encKDQ encUnary := by fun_prop
  have hdB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encKDQ encNat :=
    unary_to_binary.comp hdU
  have hqB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encKDQ encNat := by fun_prop
  exact binary_min_unary' hdU (binary_mod' (binary_div' hqB hdB) hdB)

private theorem computableInPolyTime_decJ :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decJ p.1.2 p.2) encKDQ encUnary := by
  unfold decJ
  have hdU : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encKDQ encUnary := by fun_prop
  have hdB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encKDQ encNat :=
    unary_to_binary.comp hdU
  have hqB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encKDQ encNat := by fun_prop
  exact binary_min_unary' hdU (binary_mod' hqB hdB)

/-- Summand polynomial for `innerRePoly` at flattened index `(((k, d), q), r)`. -/
private noncomputable def reSummandPoly (x : ((ℕ × ℕ) × ℕ) × ℕ) :
    MvPolynomial (Fin (mubArity x.1.1)) ℤ :=
  X (safeMubIdx x.1.1 (decM x.1.1.1 x.1.1.2 x.1.2) (decI x.1.1.2 x.1.2)
      (min x.1.1.2 x.2) 0) *
    X (safeMubIdx x.1.1 (decN x.1.1.1 x.1.1.2 x.1.2) (decJ x.1.1.2 x.1.2)
      (min x.1.1.2 x.2) 0) +
  X (safeMubIdx x.1.1 (decM x.1.1.1 x.1.1.2 x.1.2) (decI x.1.1.2 x.1.2)
      (min x.1.1.2 x.2) 1) *
    X (safeMubIdx x.1.1 (decN x.1.1.1 x.1.1.2 x.1.2) (decJ x.1.1.2 x.1.2)
      (min x.1.1.2 x.2) 1)

/-- Summand polynomial for `innerImPoly` at flattened index `(((k, d), q), r)`. -/
private noncomputable def imSummandPoly (x : ((ℕ × ℕ) × ℕ) × ℕ) :
    MvPolynomial (Fin (mubArity x.1.1)) ℤ :=
  X (safeMubIdx x.1.1 (decM x.1.1.1 x.1.1.2 x.1.2) (decI x.1.1.2 x.1.2)
      (min x.1.1.2 x.2) 1) *
    X (safeMubIdx x.1.1 (decN x.1.1.1 x.1.1.2 x.1.2) (decJ x.1.1.2 x.1.2)
      (min x.1.1.2 x.2) 0) +
  C (-1 : ℤ) *
    (X (safeMubIdx x.1.1 (decM x.1.1.1 x.1.1.2 x.1.2) (decI x.1.1.2 x.1.2)
        (min x.1.1.2 x.2) 0) *
      X (safeMubIdx x.1.1 (decN x.1.1.1 x.1.1.2 x.1.2) (decJ x.1.1.2 x.1.2)
        (min x.1.1.2 x.2) 1))

/-- Flattened real-part inner-product polynomial over `Fin (mubArity (k, d))`. -/
private noncomputable def flatInnerRePoly (p : (ℕ × ℕ) × ℕ) :
    MvPolynomial (Fin (mubArity p.1)) ℤ :=
  ∑ r ∈ Finset.range p.1.2, reSummandPoly (p, r)

/-- Flattened imaginary-part inner-product polynomial over `Fin (mubArity (k, d))`. -/
private noncomputable def flatInnerImPoly (p : (ℕ × ℕ) × ℕ) :
    MvPolynomial (Fin (mubArity p.1)) ℤ :=
  ∑ r ∈ Finset.range p.1.2, imSummandPoly (p, r)

/-- Flattened MUB equation polynomial at equation index `q`. -/
private noncomputable def flatEqPoly (p : (ℕ × ℕ) × ℕ) :
    MvPolynomial (Fin (mubArity p.1)) ℤ :=
  let k := p.1.1
  let d := p.1.2
  let q := p.2
  let m := decM k d q
  let n := decN k d q
  let i := decI d q
  let j := decJ d q
  let normSq := flatInnerRePoly p ^ 2 + flatInnerImPoly p ^ 2
  if decide (m ≠ n) then
    C (d : ℤ) * normSq + C (-1 : ℤ)
  else if decide (i = j) then
    normSq + C (-1 : ℤ)
  else
    normSq

/-- Final padded MUB feasibility polynomial over `Fin (mubArity (k, d))`:
equals `1` when `d = 0` (rejecting invalid dimension), and the sum of squares of all `k^2 d^2`
MUB equations when `d > 0`. -/
private noncomputable def paddedMUBPoly (w : ℕ × ℕ) : MvPolynomial (Fin (mubArity w)) ℤ :=
  if decide (0 < w.2) then
    ∑ q ∈ Finset.range (w.1 * w.1 * w.2 * w.2), flatEqPoly (w, q) ^ 2
  else
    C (1 : ℤ)

private theorem safeMubIdx_polyTime
    (mFunc iFunc : ((ℕ × ℕ) × ℕ) → ℕ) (part : ℕ)
    (hm : ComputableInPolyTime mFunc encKDQ encUnary)
    (hi : ComputableInPolyTime iFunc encKDQ encUnary) :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
        (safeMubIdx x.1.1 (mFunc x.1) (iFunc x.1) (min x.1.1.2 x.2) part).val)
      encKDQR encUnary := by
  have h1 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1) encKDQR encKDQ := by fun_prop
  have hk : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.1.1) encKDQR encUnary := by
    fun_prop
  have hd : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.1.2) encKDQR encUnary := by
    fun_prop
  have hr : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × ℕ => min x.1.1.2 x.2) encKDQR encUnary :=
    binary_min_unary' hd (by fun_prop)
  have hm' := hm.comp h1
  have hi' := hi.comp h1
  have hcap : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × ℕ => 2 * x.1.1.1 * (x.1.1.2 * x.1.1.2))
      encKDQR encUnary := by
    fun_prop
  have hraw : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
        ((mFunc x.1 * x.1.1.2 + iFunc x.1) * x.1.1.2 + min x.1.1.2 x.2) * 2 + part)
      encKDQR encUnary := by
    fun_prop
  have hmin : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
        min (((mFunc x.1 * x.1.1.2 + iFunc x.1) * x.1.1.2 + min x.1.1.2 x.2) * 2 + part)
          (2 * x.1.1.1 * (x.1.1.2 * x.1.1.2)))
      encKDQR encUnary :=
    unary_min.comp (hraw.prod hcap)
  exact hmin.of_enc_eq fun x => congrArg encUnary (by simp [safeMubIdx, sq])

private noncomputable def reSummandControlled :
    Controlled (n := fun x : ((ℕ × ℕ) × ℕ) × ℕ => mubArity x.1.1) reSummandPoly encKDQR 0 :=
  have harity : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × ℕ => mubArity x.1.1)
      encKDQR encUnary :=
    computableInPolyTime_mubArity.comp (by fun_prop)
  have h1 := safeMubIdx_polyTime (fun p => decM p.1.1 p.1.2 p.2) (fun p => decI p.1.2 p.2) 0
    computableInPolyTime_decM computableInPolyTime_decI
  have h2 := safeMubIdx_polyTime (fun p => decN p.1.1 p.1.2 p.2) (fun p => decJ p.1.2 p.2) 0
    computableInPolyTime_decN computableInPolyTime_decJ
  have h3 := safeMubIdx_polyTime (fun p => decM p.1.1 p.1.2 p.2) (fun p => decI p.1.2 p.2) 1
    computableInPolyTime_decM computableInPolyTime_decI
  have h4 := safeMubIdx_polyTime (fun p => decN p.1.1 p.1.2 p.2) (fun p => decJ p.1.2 p.2) 1
    computableInPolyTime_decN computableInPolyTime_decJ
  let c1 := Controlled.coordinate (a := 0) harity
    (fun x => safeMubIdx x.1.1 (decM x.1.1.1 x.1.1.2 x.1.2)
      (decI x.1.1.2 x.1.2) (min x.1.1.2 x.2) 0) h1
  let c2 := Controlled.coordinate (a := 0) harity
    (fun x => safeMubIdx x.1.1 (decN x.1.1.1 x.1.1.2 x.1.2)
      (decJ x.1.1.2 x.1.2) (min x.1.1.2 x.2) 0) h2
  let c3 := Controlled.coordinate (a := 0) harity
    (fun x => safeMubIdx x.1.1 (decM x.1.1.1 x.1.1.2 x.1.2)
      (decI x.1.1.2 x.1.2) (min x.1.1.2 x.2) 1) h3
  let c4 := Controlled.coordinate (a := 0) harity
    (fun x => safeMubIdx x.1.1 (decN x.1.1.1 x.1.1.2 x.1.2)
      (decJ x.1.1.2 x.1.2) (min x.1.1.2 x.2) 1) h4
  (c1.mul c2).add (c3.mul c4)

private noncomputable def imSummandControlled :
    Controlled (n := fun x : ((ℕ × ℕ) × ℕ) × ℕ => mubArity x.1.1) imSummandPoly encKDQR 0 :=
  have harity : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × ℕ => mubArity x.1.1)
      encKDQR encUnary :=
    computableInPolyTime_mubArity.comp (by fun_prop)
  have h1 := safeMubIdx_polyTime (fun p => decM p.1.1 p.1.2 p.2) (fun p => decI p.1.2 p.2) 1
    computableInPolyTime_decM computableInPolyTime_decI
  have h2 := safeMubIdx_polyTime (fun p => decN p.1.1 p.1.2 p.2) (fun p => decJ p.1.2 p.2) 0
    computableInPolyTime_decN computableInPolyTime_decJ
  have h3 := safeMubIdx_polyTime (fun p => decM p.1.1 p.1.2 p.2) (fun p => decI p.1.2 p.2) 0
    computableInPolyTime_decM computableInPolyTime_decI
  have h4 := safeMubIdx_polyTime (fun p => decN p.1.1 p.1.2 p.2) (fun p => decJ p.1.2 p.2) 1
    computableInPolyTime_decN computableInPolyTime_decJ
  let c1 := Controlled.coordinate (a := 0) harity
    (fun x => safeMubIdx x.1.1 (decM x.1.1.1 x.1.1.2 x.1.2)
      (decI x.1.1.2 x.1.2) (min x.1.1.2 x.2) 1) h1
  let c2 := Controlled.coordinate (a := 0) harity
    (fun x => safeMubIdx x.1.1 (decN x.1.1.1 x.1.1.2 x.1.2)
      (decJ x.1.1.2 x.1.2) (min x.1.1.2 x.2) 0) h2
  let c3 := Controlled.coordinate (a := 0) harity
    (fun x => safeMubIdx x.1.1 (decM x.1.1.1 x.1.1.2 x.1.2)
      (decI x.1.1.2 x.1.2) (min x.1.1.2 x.2) 0) h3
  let c4 := Controlled.coordinate (a := 0) harity
    (fun x => safeMubIdx x.1.1 (decN x.1.1.1 x.1.1.2 x.1.2)
      (decJ x.1.1.2 x.1.2) (min x.1.1.2 x.2) 1) h4
  let neg1 := Controlled.constant (a := 0) harity (fun _ => (-1 : ℤ)) (.const (-1))
  (c1.mul c2).add (neg1.mul (c3.mul c4))

private theorem reSummandPoly_bounds (x : ((ℕ × ℕ) × ℕ) × ℕ) :
    (reSummandPoly x).totalDegree ≤ 2 ∧ (reSummandPoly x).coeffNorm1 ≤ 2 ^ 1 := by
  dsimp only [reSummandPoly]
  constructor
  · exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_mul _ _).trans (by simp)))
  · exact (MvPolynomial.coeffNorm1_add_le _ _).trans (Nat.add_le_add
      ((MvPolynomial.coeffNorm1_mul_le _ _).trans (by simp))
      ((MvPolynomial.coeffNorm1_mul_le _ _).trans (by simp)))

private theorem imSummandPoly_bounds (x : ((ℕ × ℕ) × ℕ) × ℕ) :
    (imSummandPoly x).totalDegree ≤ 2 ∧ (imSummandPoly x).coeffNorm1 ≤ 2 ^ 1 := by
  dsimp only [imSummandPoly]
  constructor
  · exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]
        exact (totalDegree_mul _ _).trans (by simp))))
  · exact (MvPolynomial.coeffNorm1_add_le _ _).trans (Nat.add_le_add
      ((MvPolynomial.coeffNorm1_mul_le _ _).trans (by simp))
      ((MvPolynomial.coeffNorm1_mul_le _ _).trans (by
        rw [MvPolynomial.coeffNorm1_C]
        simpa using (MvPolynomial.coeffNorm1_mul_le _ _).trans (by simp))))

/-- Bounded sum with transparently exposed `cutoff := fun _ => 0` for composing nested sums. -/
private noncomputable def boundedSumZeroCutoff {α : Type} {n : α → ℕ} {enc : α ↪ List Bool} {a : ℕ}
    {P : (q : α × ℕ) → MvPolynomial (Fin (n q.1)) ℤ}
    (C : Controlled (n := fun q : α × ℕ => n q.1) P (encPair enc encNat) a) (E : Decoder enc)
    (hn : ComputableInPolyTime n enc encUnary) (N D b : α → ℕ)
    (hN : ComputableInPolyTime N enc encNat) (hD : ComputableInPolyTime D enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hdeg : ∀ w i, i < N w → (P (w, i)).totalDegree ≤ D w)
    (hmass : ∀ w i, i < N w → (P (w, i)).coeffNorm1 ≤ 2 ^ b w)
    (hcutoff : ∀ w i, i < N w → C.cutoff (w, i) ≤ 0) :
    Controlled (fun w => ∑ i ∈ Finset.range (N w), P (w, i)) enc (a + 1) where
  arity_computable := hn
  degreeBound := D
  degree_computable := hD
  degree_le w := totalDegree_finsetSum_le (fun i hi => hdeg w i (Finset.mem_range.mp hi))
  massExponent w := b w + (N w).size
  mass_computable := binary_add' hb (unary_to_binary.comp (binary_size.comp hN))
  mass_le w := by
    apply (MvPolynomial.coeffNorm1_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range (N w), 2 ^ b w :=
        Finset.sum_le_sum (fun i hi => hmass w i (Finset.mem_range.mp hi))
      _ = N w * 2 ^ b w := by simp
      _ ≤ 2 ^ (N w).size * 2 ^ b w := Nat.mul_le_mul_right _ (Nat.lt_size_self _).le
      _ = 2 ^ (b w + (N w).size) := by rw [pow_add, Nat.mul_comm]
  cutoff := fun _ => 0
  cutoff_computable := .const 0
  evaluate := fun (w, p, z) => (∑ i ∈ Finset.range (N w), C.evaluate ((w, i), p, z)) % p
  evaluate_mem := by
    have hterms : (fun ((w, p, z), i) => C.evaluate ((w, i), p, z)) ∈
        CountingFunction a (encPair (encEvaluation enc) encNat) encNat :=
      CountingFunction.preprocess C.evaluate_mem (by fun_prop)
    have hN' := hN.comp (fst enc (encPair encNat (encList encNat)))
    have hsum := CountingFunction.sum_range
      (Decoder.pair E (Decoder.pair Decoder.nat (Decoder.list Decoder.nat))) hterms hN'
    have hp : ComputableInPolyTime (fun (_, p, _) => p) (encEvaluation enc) encNat :=
      (fst encNat (encList encNat)).comp (snd enc (encPair encNat (encList encNat)))
    exact CountingFunction.nat_mod hsum (CountingFunction.of_polyTime hp)
  evaluate_eq w p z hp hc := by
    let : NeZero p := ⟨hp.ne_zero⟩
    have hcast : ((∑ i ∈ Finset.range (N w), C.evaluate ((w, i), p, z) : ℕ) : ZMod p) =
        eval₂ (Int.castRingHom (ZMod p)) (fun i : Fin (n w) => (z[i.val]?.getD 0 : ZMod p))
          (∑ i ∈ Finset.range (N w), P (w, i)) := by
      rw [Nat.cast_sum, MvPolynomial.eval₂_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [C.evaluate_eq (w, i) p z hp ((hcutoff w i (Finset.mem_range.mp hi)).trans_lt hc)]
      exact ZMod.natCast_zmod_val _
    simpa only [ZMod.val_natCast, evaluation] using congrArg ZMod.val hcast

private noncomputable def flatInnerReControlled :
    Controlled (n := fun p : (ℕ × ℕ) × ℕ => mubArity p.1) flatInnerRePoly encKDQ 1 :=
  have harity : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => mubArity p.1) encKDQ encUnary :=
    computableInPolyTime_mubArity.comp (by fun_prop)
  have hdB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encKDQ encNat :=
    unary_to_binary.comp (by fun_prop)
  boundedSumZeroCutoff (a := 0) reSummandControlled
    (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.nat)
    harity (fun p => p.1.2) (fun _ => 2) (fun _ => 1)
    hdB (.const 2) (.const 1)
    (fun p r _ => (reSummandPoly_bounds (p, r)).1)
    (fun p r _ => (reSummandPoly_bounds (p, r)).2)
    (fun _ _ _ => by
      simp [reSummandControlled, Controlled.add, Controlled.mul, Controlled.coordinate])

private noncomputable def flatInnerImControlled :
    Controlled (n := fun p : (ℕ × ℕ) × ℕ => mubArity p.1) flatInnerImPoly encKDQ 1 :=
  have harity : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => mubArity p.1) encKDQ encUnary :=
    computableInPolyTime_mubArity.comp (by fun_prop)
  have hdB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encKDQ encNat :=
    unary_to_binary.comp (by fun_prop)
  boundedSumZeroCutoff (a := 0) imSummandControlled
    (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.nat)
    harity (fun p => p.1.2) (fun _ => 2) (fun _ => 1)
    hdB (.const 2) (.const 1)
    (fun p r _ => (imSummandPoly_bounds (p, r)).1)
    (fun p r _ => (imSummandPoly_bounds (p, r)).2)
    (fun _ _ _ => by
      simp [imSummandControlled, Controlled.add, Controlled.mul, Controlled.coordinate,
        Controlled.constant])

private noncomputable def flatEqControlled :
    Controlled (n := fun p : (ℕ × ℕ) × ℕ => mubArity p.1) flatEqPoly encKDQ 1 := by
  have harity : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => mubArity p.1) encKDQ encUnary :=
    computableInPolyTime_mubArity.comp (by fun_prop)
  let normSq := (flatInnerReControlled.pow (fun _ => 2) (.const 2)).add
    (flatInnerImControlled.pow (fun _ => 2) (.const 2))
  let dConst := Controlled.constant (a := 1) harity (fun p : (ℕ × ℕ) × ℕ => (p.1.2 : ℤ))
    (intBin_natCast_unary.comp (by fun_prop))
  let neg1 := Controlled.constant (a := 1) harity (fun _ => (-1 : ℤ)) (.const (-1))
  let b1 := (dConst.mul normSq).add neg1
  let b2 := normSq.add neg1
  have hmn : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => decide (decM p.1.1 p.1.2 p.2 ≠ decN p.1.1 p.1.2 p.2))
      encKDQ encBool := by
    have heq := unary_beq computableInPolyTime_decM computableInPolyTime_decN
    exact (bool_not.comp heq).of_enc_eq fun p =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hij : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => decide (decI p.1.2 p.2 = decJ p.1.2 p.2))
      encKDQ encBool := by
    have heq := unary_beq computableInPolyTime_decI computableInPolyTime_decJ
    exact heq.of_enc_eq fun p => congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  exact b1.ite (b2.ite normSq _ hij) _ hmn

private theorem flatEqPoly_bounds (w : ℕ × ℕ) (q : ℕ) :
    (flatEqPoly (w, q)).totalDegree ≤ 4 ∧
    (flatEqPoly (w, q)).coeffNorm1 ≤ 2 ^ (3 * w.2.size + 4) ∧
    flatEqControlled.cutoff (w, q) ≤ 0 := by
  have hre_deg : (flatInnerRePoly (w, q)).totalDegree ≤ 2 :=
    totalDegree_finsetSum_le fun r _ => (reSummandPoly_bounds ((w, q), r)).1
  have him_deg : (flatInnerImPoly (w, q)).totalDegree ≤ 2 :=
    totalDegree_finsetSum_le fun r _ => (imSummandPoly_bounds ((w, q), r)).1
  have hre_mass : (flatInnerRePoly (w, q)).coeffNorm1 ≤ 2 ^ (1 + w.2.size) := by
    refine (MvPolynomial.coeffNorm1_sum_le _ _).trans ?_
    calc
      ∑ _r ∈ Finset.range w.2, (reSummandPoly ((w, q), _r)).coeffNorm1
        ≤ ∑ _r ∈ Finset.range w.2, 2 ^ 1 :=
          Finset.sum_le_sum fun r _ => (reSummandPoly_bounds ((w, q), r)).2
      _ = w.2 * 2 := by simp
      _ ≤ 2 ^ w.2.size * 2 := Nat.mul_le_mul_right 2 (Nat.lt_size_self w.2).le
      _ = 2 ^ (1 + w.2.size) := by rw [pow_add, pow_one, Nat.mul_comm]
  have him_mass : (flatInnerImPoly (w, q)).coeffNorm1 ≤ 2 ^ (1 + w.2.size) := by
    refine (MvPolynomial.coeffNorm1_sum_le _ _).trans ?_
    calc
      ∑ _r ∈ Finset.range w.2, (imSummandPoly ((w, q), _r)).coeffNorm1
        ≤ ∑ _r ∈ Finset.range w.2, 2 ^ 1 :=
          Finset.sum_le_sum fun r _ => (imSummandPoly_bounds ((w, q), r)).2
      _ = w.2 * 2 := by simp
      _ ≤ 2 ^ w.2.size * 2 := Nat.mul_le_mul_right 2 (Nat.lt_size_self w.2).le
      _ = 2 ^ (1 + w.2.size) := by rw [pow_add, pow_one, Nat.mul_comm]
  have hnorm_deg : (flatInnerRePoly (w, q) ^ 2 + flatInnerImPoly (w, q) ^ 2).totalDegree ≤ 4 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by omega)
    · exact (totalDegree_pow _ _).trans (by omega)
  have hnorm_mass :
      (flatInnerRePoly (w, q) ^ 2 + flatInnerImPoly (w, q) ^ 2).coeffNorm1 ≤
        2 ^ (2 * w.2.size + 3) := by
    refine (MvPolynomial.coeffNorm1_add_le _ _).trans ?_
    have h1 : (flatInnerRePoly (w, q) ^ 2).coeffNorm1 ≤ 2 ^ (2 * w.2.size + 2) := by
      refine (MvPolynomial.coeffNorm1_pow_le _ _).trans ?_
      refine (Nat.pow_le_pow_left hre_mass 2).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (flatInnerImPoly (w, q) ^ 2).coeffNorm1 ≤ 2 ^ (2 * w.2.size + 2) := by
      refine (MvPolynomial.coeffNorm1_pow_le _ _).trans ?_
      refine (Nat.pow_le_pow_left him_mass 2).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hsum := Nat.add_le_add h1 h2
    rw [show 2 ^ (2 * w.2.size + 3) = 2 ^ (2 * w.2.size + 2) + 2 ^ (2 * w.2.size + 2) by
      rw [pow_succ, Nat.mul_two]]
    exact hsum
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [flatEqPoly]
    split_ifs
    · refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact hnorm_deg
    · exact (totalDegree_add _ _).trans (max_le hnorm_deg (by simp))
    · exact hnorm_deg
  · dsimp only [flatEqPoly]
    have hle1 : 2 ^ (2 * w.2.size + 3) ≤ 2 ^ (3 * w.2.size + 3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hle2 : 2 ^ (3 * w.2.size + 3) + 1 ≤ 2 ^ (3 * w.2.size + 4) := by
      have hpos : 1 ≤ 2 ^ (3 * w.2.size + 3) := Nat.one_le_two_pow
      have hstep : 2 ^ (3 * w.2.size + 4) = 2 ^ (3 * w.2.size + 3) * 2 := by
        rw [show 3 * w.2.size + 4 = (3 * w.2.size + 3) + 1 by omega, pow_succ]
      omega
    split_ifs
    · refine (MvPolynomial.coeffNorm1_add_le _ _).trans ?_
      rw [MvPolynomial.coeffNorm1_C]
      have hmul : (C (w.2 : ℤ) * (flatInnerRePoly (w, q) ^ 2 +
        flatInnerImPoly (w, q) ^ 2)).coeffNorm1
          ≤ 2 ^ (3 * w.2.size + 3) := by
        refine (MvPolynomial.coeffNorm1_mul_le _ _).trans ?_
        rw [MvPolynomial.coeffNorm1_C]
        calc
          (w.2 : ℤ).natAbs * (flatInnerRePoly (w, q) ^ 2 + flatInnerImPoly (w, q) ^ 2).coeffNorm1
            ≤ 2 ^ w.2.size * 2 ^ (2 * w.2.size + 3) :=
              Nat.mul_le_mul (by simpa using (Nat.lt_size_self w.2).le) hnorm_mass
          _ = 2 ^ (3 * w.2.size + 3) := by rw [← pow_add]; congr 1; omega
      exact (Nat.add_le_add hmul (by decide : (-1 : ℤ).natAbs ≤ 1)).trans hle2
    · refine (MvPolynomial.coeffNorm1_add_le _ _).trans ?_
      rw [MvPolynomial.coeffNorm1_C]
      exact (Nat.add_le_add (hnorm_mass.trans hle1) (by decide : (-1 : ℤ).natAbs ≤ 1)).trans hle2
    · exact hnorm_mass.trans (hle1.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · simp [flatEqControlled, Controlled.cutoff_ite, Controlled.add, Controlled.mul, Controlled.pow,
      Controlled.constant, flatInnerReControlled, flatInnerImControlled, boundedSumZeroCutoff]

private noncomputable def paddedMUBControlled :
    Controlled (n := mubArity) paddedMUBPoly encKD 2 := by
  have hN : ComputableInPolyTime (fun w : ℕ × ℕ => w.1 * w.1 * w.2 * w.2) encKD encNat := by
    have hkB : ComputableInPolyTime (fun w : ℕ × ℕ => w.1) encKD encNat :=
      unary_to_binary.comp (by fun_prop)
    have hdB : ComputableInPolyTime (fun w : ℕ × ℕ => w.2) encKD encNat :=
      unary_to_binary.comp (by fun_prop)
    exact binary_mul' (binary_mul' (binary_mul' hkB hkB) hdB) hdB
  have hb : ComputableInPolyTime (fun w : ℕ × ℕ => 3 * w.2.size + 4) encKD encNat := by
    have hdB : ComputableInPolyTime (fun w : ℕ × ℕ => w.2) encKD encNat :=
      unary_to_binary.comp (by fun_prop)
    have hsizeB : ComputableInPolyTime (fun w : ℕ × ℕ => w.2.size) encKD encNat :=
      unary_to_binary.comp (binary_size.comp hdB)
    exact binary_add' (binary_mul' (.const 3) hsizeB) (.const 4)
  let sumSq := flatEqControlled.sumSquares (P := fun w q => flatEqPoly (w, q))
    (Decoder.pair Decoder.unary Decoder.unary) computableInPolyTime_mubArity
    (fun w => w.1 * w.1 * w.2 * w.2) (fun _ => 4) (fun w => 3 * w.2.size + 4) (fun _ => 0)
    hN (.const 4) hb (.const 0)
    (fun w q _ => (flatEqPoly_bounds w q).1)
    (fun w q _ => (flatEqPoly_bounds w q).2.1)
    (fun w q _ => (flatEqPoly_bounds w q).2.2)
  let cOne := Controlled.constant (a :=
    2) computableInPolyTime_mubArity (fun _ => (1 : ℤ)) (.const 1)
  have hdPos : ComputableInPolyTime (fun w : ℕ × ℕ => decide (0 < w.2)) encKD encBool := by
    have hzero : ComputableInPolyTime (fun w : ℕ × ℕ => (0 : ℕ) == w.2) encKD encBool :=
      unary_beq (.const 0) (by fun_prop)
    exact (bool_not.comp hzero).of_enc_eq fun w =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp; omega))
  exact sumSq.ite cOne _ hdPos

private theorem exists_zero_paddedMUBPoly_iff (w : ℕ × ℕ) :
    (∃ x : Fin (mubArity w) → ℝ,
      MvPolynomial.eval x ((paddedMUBPoly w).map (Int.castRingHom ℝ)) = 0) ↔
    w ∈ MUBDecisionProblem := by
  rcases w with ⟨k, d⟩
  rw [mem_mubDecisionProblem_iff]
  by_cases hd : 0 < d
  · simp only [paddedMUBPoly, hd, decide_true, ↓reduceIte, true_and]
    rw [← existsMUBOver_real_iff hd, existsMUBOver_iff_exists_mubSumSqPoly_eq_zero]
    by_cases hk : k = 0
    · subst hk
      constructor
      · intro _; exact ⟨fun i => absurd i.2 (by simp), by simp [mubSumSqPoly_zero_right]⟩
      · intro _; exact ⟨fun _ => 0, by simp⟩
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      -- For `0 < k` and `0 < d`, `paddedMUBPoly (k, d)` is `mubSumSqPoly d k` lifted to `Fin
      -- (2*k*d^2+1)`.
      let emb : Fin (2 * k * d ^ 2) → Fin (mubArity (k, d)) :=
        fun idx => ⟨idx.1, by dsimp [mubArity]; omega⟩
      have hflat : ∀ (m n : Fin k) (i j : Fin d),
          let q := ((m.1 * k + n.1) * d + i.1) * d + j.1
          flatEqPoly ((k, d), q) = MvPolynomial.rename emb (mubEqPoly d k m n i j) := by
        intro m n i j q
        have hq_div_d : q / d = (m.1 * k + n.1) * d + i.1 := by
          dsimp only [q]
          rw [add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt j.2, zero_add]
        have hq_mod_d : q % d = j.1 := by
          dsimp only [q]
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
        have hq_div_dd : q / (d * d) = m.1 * k + n.1 := by
          rw [← Nat.div_div_eq_div_mul, hq_div_d, add_comm, Nat.add_mul_div_right _ _ hd,
            Nat.div_eq_of_lt i.2, zero_add]
        have hq_div_kdd : q / (k * d * d) = m.1 := by
          rw [show k * d * d = (d * d) * k by ring, ← Nat.div_div_eq_div_mul, hq_div_dd,
            add_comm, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt n.2, zero_add]
        have hM : decM k d q = m.1 := by
          rw [decM, hq_div_kdd, Nat.min_eq_right m.2.le]
        have hN : decN k d q = n.1 := by
          rw [decN, hq_div_dd, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt n.2,
            Nat.min_eq_right n.2.le]
        have hI : decI d q = i.1 := by
          rw [decI, hq_div_d, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2,
            Nat.min_eq_right i.2.le]
        have hJ : decJ d q = j.1 := by
          rw [decJ, hq_mod_d, Nat.min_eq_right j.2.le]
        have hre : flatInnerRePoly ((k, d), q) =
            MvPolynomial.rename emb (innerRePoly d k m n i j) := by
          dsimp only [flatInnerRePoly]
          rw [rename_innerRePoly, Finset.sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrlt : r < d := Finset.mem_range.mp hr
          simp only [reSummandPoly, hM, hN, hI, hJ, Nat.min_eq_right hrlt.le, hrlt, ↓reduceDIte]
          have h1 : safeMubIdx (k, d) m.1 i.1 r 0 = emb (mubReIdx d k m i ⟨r, hrlt⟩) :=
            Fin.ext (safeMubIdx_val_eq m.2 i.2 hrlt (by decide))
          have h2 : safeMubIdx (k, d) n.1 j.1 r 0 = emb (mubReIdx d k n j ⟨r, hrlt⟩) :=
            Fin.ext (safeMubIdx_val_eq n.2 j.2 hrlt (by decide))
          have h3 : safeMubIdx (k, d) m.1 i.1 r 1 = emb (mubImIdx d k m i ⟨r, hrlt⟩) :=
            Fin.ext (safeMubIdx_val_eq m.2 i.2 hrlt (by decide))
          have h4 : safeMubIdx (k, d) n.1 j.1 r 1 = emb (mubImIdx d k n j ⟨r, hrlt⟩) :=
            Fin.ext (safeMubIdx_val_eq n.2 j.2 hrlt (by decide))
          rw [h1, h2, h3, h4]
        have him : flatInnerImPoly ((k, d), q) =
            MvPolynomial.rename emb (innerImPoly d k m n i j) := by
          dsimp only [flatInnerImPoly]
          rw [rename_innerImPoly, Finset.sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrlt : r < d := Finset.mem_range.mp hr
          simp only [imSummandPoly, hM, hN, hI, hJ, Nat.min_eq_right hrlt.le, hrlt, ↓reduceDIte]
          have h1 : safeMubIdx (k, d) m.1 i.1 r 1 = emb (mubImIdx d k m i ⟨r, hrlt⟩) :=
            Fin.ext (safeMubIdx_val_eq m.2 i.2 hrlt (by decide))
          have h2 : safeMubIdx (k, d) n.1 j.1 r 0 = emb (mubReIdx d k n j ⟨r, hrlt⟩) :=
            Fin.ext (safeMubIdx_val_eq n.2 j.2 hrlt (by decide))
          have h3 : safeMubIdx (k, d) m.1 i.1 r 0 = emb (mubReIdx d k m i ⟨r, hrlt⟩) :=
            Fin.ext (safeMubIdx_val_eq m.2 i.2 hrlt (by decide))
          have h4 : safeMubIdx (k, d) n.1 j.1 r 1 = emb (mubImIdx d k n j ⟨r, hrlt⟩) :=
            Fin.ext (safeMubIdx_val_eq n.2 j.2 hrlt (by decide))
          rw [h1, h2, h3, h4]
          simp [sub_eq_add_neg]
        dsimp only [flatEqPoly]
        rw [hM, hN, hI, hJ, hre, him]
        by_cases hmn : m ≠ n
        · have hmn' : m.1 ≠ n.1 := fun h => hmn (Fin.ext h)
          rw [ite_eq_left (decide_eq_true hmn'), rename_mubEqPoly_of_ne emb hmn]
        · have hmnEq : m = n := not_ne_iff.mp hmn
          have hmn' : ¬ (m.1 ≠ n.1) := fun h => hmn (fun h' => h (congrArg Fin.val h'))
          rw [ite_eq_right (by simp [hmn'])]
          by_cases hij : i = j
          · have hij' : i.1 = j.1 := congrArg Fin.val hij
            rw [ite_eq_left (decide_eq_true hij'), rename_mubEqPoly_of_eq_eq emb hmnEq hij]
          · have hij' : ¬ (i.1 = j.1) := fun h => hij (Fin.ext h)
            rw [ite_eq_right (by simp [hij']), rename_mubEqPoly_of_eq_ne emb hmnEq hij]
      have hpoly_eq : ∑ q ∈ Finset.range (k * k * d * d), flatEqPoly ((k, d), q) ^ 2 =
          MvPolynomial.rename emb (mubSumSqPoly d k) := by
        rw [rename_mubSumSqPoly]
        let idxMap : ((Fin k × Fin k) × Fin d) × Fin d → ℕ :=
          fun t => ((t.1.1.1.1 * k + t.1.1.2.1) * d + t.1.2.1) * d + t.2.1
        have hrange : Finset.range (k * k * d * d) = Finset.univ.image idxMap := by
          ext q
          simp only [Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and, idxMap]
          constructor
          · intro hq
            have hjlt : q % d < d := Nat.mod_lt q hd
            have hilt : (q / d) % d < d := Nat.mod_lt (q / d) hd
            have hnlt : (q / (d * d)) % k < k := Nat.mod_lt (q / (d * d)) hkpos
            have hmlt : q / (k * d * d) < k := by
              rw [Nat.div_lt_iff_lt_mul (by positivity)]
              linarith
            refine ⟨(((⟨q / (k * d * d), hmlt⟩, ⟨(q / (d * d)) % k, hnlt⟩),
              ⟨(q / d) % d, hilt⟩), ⟨q % d, hjlt⟩), ?_⟩
            have h1 : (q / (k * d * d)) * k + (q / (d * d)) % k = q / (d * d) := by
              have := Nat.div_add_mod (q / (d * d)) k
              rw [Nat.div_div_eq_div_mul, show d * d * k = k * d * d by ring] at this
              linarith
            have h2 : (q / (d * d)) * d + (q / d) % d = q / d := by
              have := Nat.div_add_mod (q / d) d
              rw [Nat.div_div_eq_div_mul] at this
              linarith
            have h3 := Nat.div_add_mod q d
            nlinarith
          · rintro ⟨⟨⟨⟨m, n⟩, i⟩, j⟩, rfl⟩
            have h1 : m.1 * k + n.1 + 1 ≤ k * k := by nlinarith [m.2, n.2]
            have h2 : (m.1 * k + n.1) * d + i.1 + 1 ≤ k * k * d := by nlinarith [i.2]
            nlinarith [j.2]
        have hinj : Function.Injective idxMap := by
          rintro ⟨⟨⟨m₁, n₁⟩, i₁⟩, j₁⟩ ⟨⟨⟨m₂, n₂⟩, i₂⟩, j₂⟩ h
          dsimp only [idxMap] at h
          have hj : j₁.1 = j₂.1 := by
            have := congrArg (· % d) h
            simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₁.2,
              Nat.mod_eq_of_lt j₂.2] at this
            exact this
          have h1 : (m₁.1 * k + n₁.1) * d + i₁.1 = (m₂.1 * k + n₂.1) * d + i₂.1 := by nlinarith
          have hi : i₁.1 = i₂.1 := by
            have := congrArg (· % d) h1
            simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₁.2,
              Nat.mod_eq_of_lt i₂.2] at this
            exact this
          have h2 : m₁.1 * k + n₁.1 = m₂.1 * k + n₂.1 := by nlinarith
          have hn : n₁.1 = n₂.1 := by
            have := congrArg (· % k) h2
            simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt n₁.2,
              Nat.mod_eq_of_lt n₂.2] at this
            exact this
          have hm : m₁.1 = m₂.1 := by nlinarith
          exact Prod.ext (Prod.ext (Prod.ext (Fin.ext hm) (Fin.ext hn)) (Fin.ext hi)) (Fin.ext hj)
        rw [hrange, Finset.sum_image (fun a _ b _ hab => hinj hab)]
        rw [← Finset.sum_product', Finset.univ_product_univ,
          ← Finset.sum_product', Finset.univ_product_univ,
          ← Finset.sum_product', Finset.univ_product_univ]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hflat t.1.1.1 t.1.1.2 t.1.2 t.2]
      rw [hpoly_eq]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x ∘ emb, ?_⟩
        simpa [MvPolynomial.eval_map, MvPolynomial.eval₂_rename, MvPolynomial.aeval_def] using hx
      · rintro ⟨x, hx⟩
        let x' : Fin (mubArity (k, d)) → ℝ := fun idx =>
          if h : idx.1 < 2 * k * d ^ 2 then x ⟨idx.1, h⟩ else 0
        refine ⟨x', ?_⟩
        have hcomp : x' ∘ emb = x := by
          ext idx
          simp [x', emb, idx.2]
        simpa [MvPolynomial.eval_map, MvPolynomial.eval₂_rename, MvPolynomial.aeval_def, hcomp]
          using hx
  · simp only [paddedMUBPoly, hd, decide_false, Bool.false_eq_true, ↓reduceIte, false_and,
    iff_false]
    rintro ⟨x, hx⟩
    simp at hx

/-- **Counting-hierarchy membership**: `MUBDecisionProblem` belongs to `CountingLevel 28`
(with unary `(k, d)`). -/
theorem mubDecisionProblem_mem_countingLevel :
    MUBDecisionProblem ∈ CountingLevel 28 (encPair encUnary encUnary) := by
  have hfeas := paddedMUBControlled.feasibility_mem (Decoder.pair Decoder.unary Decoder.unary)
  have hset : {w : ℕ × ℕ | ∃ x : Fin (mubArity w) → ℝ,
      MvPolynomial.eval x ((paddedMUBPoly w).map (Int.castRingHom ℝ)) = 0} =
      MUBDecisionProblem :=
    Set.ext exists_zero_paddedMUBPoly_iff
  rwa [hset] at hfeas

/-- **`PSPACE` membership** (`main.tex:177,272`):
deciding whether `k` mutually unbiased bases exist in dimension `d` (with `(k, d)` in unary)
is in `PSPACE`. -/
theorem mubDecisionProblem_mem_PSPACE :
    MUBDecisionProblem ∈ PSPACE (encPair encUnary encUnary) :=
  CountingLevel_subset_PSPACE 28 mubDecisionProblem_mem_countingLevel

/-- **Exponential-time (`EXP`) membership** (`main.tex:272`):
there exists a deterministic exponential-time algorithm deciding whether `k` mutually unbiased
bases exist in dimension `d` (with `(k, d)` in unary). -/
theorem mubDecisionProblem_mem_EXP :
    MUBDecisionProblem ∈ EXP (encPair encUnary encUnary) :=
  PSPACE_subset_EXP mubDecisionProblem_mem_PSPACE

/-- **Finite-search reduction for computing `maxMUB d`** (`main.tex:176-183`):
for every dimension `d ≥ 2`, `maxMUB d` is the largest `k ≤ d + 1` such that
`(k, d) ∈ MUBDecisionProblem`. -/
theorem maxMUB_eq_findGreatest {d : ℕ} (hd : 2 ≤ d) :
    let _ := Classical.propDecidable
    maxMUB d = Nat.findGreatest (fun k => (k, d) ∈ MUBDecisionProblem) (d + 1) := by
  classical
  have hle : maxMUB d ≤ d + 1 := maxMUB_le_succ hd
  have hmem : (maxMUB d, d) ∈ MUBDecisionProblem := ⟨by omega, existsMUB_maxMUB hd⟩
  apply le_antisymm
  · exact Nat.le_findGreatest hle hmem
  · exact le_maxMUB hd
      (Nat.findGreatest_spec (P := fun k => (k, d) ∈ MUBDecisionProblem) (m := maxMUB d)
        hle hmem).2

end ControlledPSPACE

end Papers.arxiv_2309_12399
