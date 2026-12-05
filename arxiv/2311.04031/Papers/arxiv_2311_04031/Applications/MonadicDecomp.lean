module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.Applications.MonadicDecompChar
public import Papers.arxiv_2311_04031.Applications.WQO
public import Papers.arxiv_2311_04031.Complexity.LIASat
public import Papers.arxiv_2311_04031.Complexity.LIRASat
public import Papers.arxiv_2311_04031.Complexity.LRASat
public import Papers.arxiv_2311_04031.Ramsey.MixedMainPolyTime
public import Papers.arxiv_2311_04031.Ramsey.PresburgerMainPolyTime
public import Papers.arxiv_2311_04031.Ramsey.RealMainPolyTime
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic.Linarith

/-!
# `coNP`-Completeness of Monadic Decomposability (**Corollary `corollary-mon-dec`**)

This module formalizes **Corollary `corollary-mon-dec`** (`main.tex:1815-1855`): deciding whether a
quantifier-free formula in LIA, LRA, or LIRA is monadically decomposable is `coNP`-complete.

## Main definitions

* `Papers.arxiv_2311_04031.MonadicDecompLIA`: language of monadically decomposable quantifier-free
  LIA formulas.
* `Papers.arxiv_2311_04031.MonadicDecompLRA`: language of monadically decomposable quantifier-free
  LRA formulas.
* `Papers.arxiv_2311_04031.MonadicDecompLIRA`: language of monadically decomposable
  quantifier-free LIRA formulas.

## Main results

* `Papers.arxiv_2311_04031.monadicDecompLIA_coNPComplete`: `coNP`-completeness for LIA
  (`main.tex:1822-1824`).
* `Papers.arxiv_2311_04031.monadicDecompLRA_coNPComplete`: `coNP`-completeness for LRA
  (`main.tex:1822-1824`).
* `Papers.arxiv_2311_04031.monadicDecompLIRA_coNPComplete`: `coNP`-completeness for LIRA
  (`main.tex:1822-1824`).
-/

public section

namespace Papers.arxiv_2311_04031

open Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Part 1: Decision Problem Languages -/

/-- Monadic decomposability decision problem for quantifier-free LIA (`main.tex:1822-1824`). -/
@[expose] def MonadicDecompLIA : Set QFLinFormula :=
  { φ | IsMonadicDecomposableLIA φ }

/-- Monadic decomposability decision problem for quantifier-free LRA (`main.tex:1822-1824`). -/
@[expose] def MonadicDecompLRA : Set QFLinFormula :=
  { φ | IsMonadicDecomposableLRA φ }

/-- Monadic decomposability decision problem for quantifier-free LIRA (`main.tex:1822-1824`). -/
@[expose] def MonadicDecompLIRA : Set QFLIRAFormula :=
  { φ | IsMonadicDecomposableLIRA φ }

/-! ### Part 2: Polynomial-Time Renaming Helpers -/

private theorem computableInPolyTime_binary_eq {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool := by
  have hlt1 := ComputableInPolyTime.binary_lt' hf hg
  have hlt2 := ComputableInPolyTime.binary_lt' hg hf
  have heq := ComputableInPolyTime.bool_and.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.bool_not.comp' hlt1)
      (ComputableInPolyTime.bool_not.comp' hlt2))
  refine heq.of_enc_eq fun x => congrArg encBool ?_
  by_cases h : f x = g x
  · simp [h]
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · simp [hlt, lt_asymm hlt, h]
    · simp [hgt, lt_asymm hgt, h]

private theorem computableInPolyTime_coordRen (slot : ℕ) :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => coordRen q.1.1 q.1.2 slot q.2)
      (encPair (encPair encNat encNat) encNat) encNat := by
  let enc := encPair (encPair encNat encNat) encNat
  have hn : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) enc encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp'
      (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
  have hi : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) enc encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp'
      (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
  have hv : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) enc encNat :=
    ComputableInPolyTime.snd (encPair encNat encNat) encNat
  have heq := computableInPolyTime_binary_eq hv hi
  have hlt := ComputableInPolyTime.binary_lt' hv hn
  have h2v := ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 2) hv
  have h2n := ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 2) hn
  have hite := ComputableInPolyTime.ite heq (ComputableInPolyTime.const slot)
    (ComputableInPolyTime.ite hlt h2v h2n)
  exact hite.of_enc_eq fun q => congrArg encNat (by simp [coordRen_eq])

private theorem tokens_liraTerm_rename (f : ℕ → ℕ) (t : LIRATerm) :
    (t.rename f).tokens = t.tokens.map (Sum.map id (Sum.map f id)) := by
  induction t with
  | const c => rfl
  | var v => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    simp [List.map_append, ih₁, ih₂]
  | neg t ih =>
    simp [ih]
  | floor t ih =>
    simp [ih]

private theorem computableInPolyTime_liraTerm_rename {π : Type} {encP : π ↪ List Bool}
    {ren : π → ℕ → ℕ}
    (hren : ComputableInPolyTime (fun q : π × ℕ => ren q.1 q.2) (encPair encP encNat) encNat) :
    ComputableInPolyTime (fun q : π × LIRATerm => q.2.rename (ren q.1))
      (encPair encP encLIRATerm) encLIRATerm := by
  have hinner : ComputableInPolyTime
      (fun q : π × (ℕ ⊕ Fin 3) => (Sum.inr (Sum.map (ren q.1) id q.2) : LIRATok))
      (encPair encP (encSum encNat (encFinEnum (Fin 3)))) encLIRATok := by
    have hsum := ComputableInPolyTime.sumElimSnd
      (ea := encNat) (eb := encFinEnum (Fin 3)) (eg := encP) (ed := encLIRATok)
      (left := fun p v => (Sum.inr (Sum.inl (ren p v)) : LIRATok))
      (right := fun _ tag => (Sum.inr (Sum.inr tag) : LIRATok))
      ((ComputableInPolyTime.sumInr encIntBin (encSum encNat (encFinEnum (Fin 3)))).comp'
        ((ComputableInPolyTime.sumInl encNat (encFinEnum (Fin 3))).comp' hren))
      ((ComputableInPolyTime.sumInr encIntBin (encSum encNat (encFinEnum (Fin 3)))).comp'
        ((ComputableInPolyTime.sumInr encNat (encFinEnum (Fin 3))).comp'
          (ComputableInPolyTime.snd encP (encFinEnum (Fin 3)))))
    refine hsum.of_enc_eq fun q => ?_
    cases q.2 <;> rfl
  have htok : ComputableInPolyTime
      (fun q : π × LIRATok => Sum.map id (Sum.map (ren q.1) id) q.2)
      (encPair encP encLIRATok) encLIRATok := by
    have hsum := ComputableInPolyTime.sumElimSnd
      (ea := encIntBin) (eb := encSum encNat (encFinEnum (Fin 3))) (eg := encP) (ed := encLIRATok)
      (left := fun _ c => (Sum.inl c : LIRATok))
      (right := fun p x => (Sum.inr (Sum.map (ren p) id x) : LIRATok))
      ((ComputableInPolyTime.sumInl encIntBin (encSum encNat (encFinEnum (Fin 3)))).comp'
        (ComputableInPolyTime.snd encP encIntBin))
      hinner
    refine hsum.of_enc_eq fun q => ?_
    cases q.2 <;> rfl
  have htoks : ComputableInPolyTime (fun q : π × LIRATerm => q.2.tokens)
      (encPair encP encLIRATerm) (encList encLIRATok) :=
    (ComputableInPolyTime.of_eq (f := LIRATerm.tokens) fun _ => rfl).comp'
      (ComputableInPolyTime.snd encP encLIRATerm)
  have hmapped := ComputableInPolyTime.mapWith htok
    (ComputableInPolyTime.fst encP encLIRATerm) htoks
  exact hmapped.of_enc_eq fun q =>
    congrArg (encList encLIRATok) (tokens_liraTerm_rename (ren q.1) q.2)

private theorem computableInPolyTime_liraAtom_rename {π : Type} {encP : π ↪ List Bool}
    {ren : π → ℕ → ℕ}
    (hren : ComputableInPolyTime (fun q : π × ℕ => ren q.1 q.2) (encPair encP encNat) encNat) :
    ComputableInPolyTime (fun q : π × LIRAAtom => q.2.rename (ren q.1))
      (encPair encP encLIRAAtom) encLIRAAtom := by
  have htr := computableInPolyTime_liraTerm_rename hren
  have hpair : ComputableInPolyTime
      (fun q : π × (LIRATerm × LIRATerm) => (q.2.1.rename (ren q.1), q.2.2.rename (ren q.1)))
      (encPair encP (encPair encLIRATerm encLIRATerm)) (encPair encLIRATerm encLIRATerm) :=
    ComputableInPolyTime.prod
      (htr.comp' (ComputableInPolyTime.prod
        (ComputableInPolyTime.fst encP (encPair encLIRATerm encLIRATerm))
        ((ComputableInPolyTime.fst encLIRATerm encLIRATerm).comp'
          (ComputableInPolyTime.snd encP (encPair encLIRATerm encLIRATerm)))))
      (htr.comp' (ComputableInPolyTime.prod
        (ComputableInPolyTime.fst encP (encPair encLIRATerm encLIRATerm))
        ((ComputableInPolyTime.snd encLIRATerm encLIRATerm).comp'
          (ComputableInPolyTime.snd encP (encPair encLIRATerm encLIRATerm)))))
  have hlt : ComputableInPolyTime
      (fun q : π × (LIRATerm × LIRATerm) =>
        LIRAAtom.lt (q.2.1.rename (ren q.1)) (q.2.2.rename (ren q.1)))
      (encPair encP (encPair encLIRATerm encLIRATerm)) encLIRAAtom :=
    ((ComputableInPolyTime.sumInl (encPair encLIRATerm encLIRATerm)
      (encPair encLIRATerm encLIRATerm)).comp' hpair).of_enc_eq fun _ => rfl
  have heq : ComputableInPolyTime
      (fun q : π × (LIRATerm × LIRATerm) =>
        LIRAAtom.eq (q.2.1.rename (ren q.1)) (q.2.2.rename (ren q.1)))
      (encPair encP (encPair encLIRATerm encLIRATerm)) encLIRAAtom :=
    ((ComputableInPolyTime.sumInr (encPair encLIRATerm encLIRATerm)
      (encPair encLIRATerm encLIRATerm)).comp' hpair).of_enc_eq fun _ => rfl
  have hsum := ComputableInPolyTime.sumElimSnd
    (ea := encPair encLIRATerm encLIRATerm) (eb := encPair encLIRATerm encLIRATerm)
    (eg := encP) (ed := encLIRAAtom)
    (left := fun p pair => LIRAAtom.lt (pair.1.rename (ren p)) (pair.2.rename (ren p)))
    (right := fun p pair => LIRAAtom.eq (pair.1.rename (ren p)) (pair.2.rename (ren p)))
    hlt heq
  have hto : ComputableInPolyTime (fun q : π × LIRAAtom => (q.1, q.2.toSum))
      (encPair encP encLIRAAtom)
      (encPair encP (encSum (encPair encLIRATerm encLIRATerm) (encPair encLIRATerm encLIRATerm))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (hsum.comp' hto).of_enc_eq fun q => ?_
  cases q.2 <;> rfl

/-! ### Part 3: `coNP` Upper Bound for LIA and LRA (`main.tex:1846-1853`) -/

/-- Closed Ramsey formula `∃^ram (x, x') ∃ y : ¬(φ(x, y) ↔ φ(x', y))` for coordinate `i`
(`main.tex:1849-1852`). -/
@[expose] def coordNonEquivRamseyLin (φ : QFLinFormula) (i : ℕ) : RamseyLinInput :=
  { dim := 1
    numFree := 0
    numBound := φ.numVars
    body := .not (.iff (φ.body.map (renameLinAtom (coordRen φ.numVars i 0)))
                       (φ.body.map (renameLinAtom (coordRen φ.numVars i 1)))) }

private theorem coordNonEquivRamseyLin_holds_iff {R : Type*} [CommRing R] [LT R]
    (φ : QFLinFormula) (i : Fin φ.numVars) :
    (coordNonEquivRamseyLin φ i.val).Holds R Fin.elim0 ↔
      HasInfiniteClique (fun a b : R => ¬equivAtLin R φ i a b) := by
  have hbody : ∀ (x y : Fin 1 → R),
      (∃ w : Fin φ.numVars → R,
        (coordNonEquivRamseyLin φ i.val).body.eval (LinAtom.eval (extend4 x y Fin.elim0 w))) ↔
      ¬equivAtLin R φ i (x 0) (y 0) := by
    intro x y
    simp only [equivAtLin_iff, not_forall, coordNonEquivRamseyLin,       BoolFormula.eval_not,
      BoolFormula.eval_iff, eval_map_renameLinAtom, QFLinFormula.eval_iff]
    refine exists_congr fun w => ?_
    have heq4 : extend4 x y Fin.elim0 w =
        fun v => if h : 2 ≤ v ∧ v < 2 + φ.numVars then w ⟨v - 2, by omega⟩
          else evalTwo (x 0) (y 0) v := by
      funext v
      by_cases hv0 : v = 0
      · subst hv0; simp
      · by_cases hv1 : v = 1
        · subst hv1; rw [extend4_of_y _ _ _ _ (by omega) (by omega)]; simp
        · by_cases hvb : v < 2 + φ.numVars
          · have h4 : v - (2 * 1 + 0) < φ.numVars := by omega
            have h5 : 2 ≤ v ∧ v < 2 + φ.numVars := by omega
            rw [extend4_of_w _ _ _ _ (by omega) h4]; simp [h5]
          · have h5 : ¬(2 ≤ v ∧ v < 2 + φ.numVars) := by omega
            rw [extend4_ge _ _ _ _ (by omega)]
            simp [h5, evalTwo_of_ge _ _ (by omega : 2 ≤ v)]
    rw [heq4, eval_coordRen_eq i (x 0) (y 0) w 0 (Or.inl rfl),
      eval_coordRen_eq i (x 0) (y 0) w 1 (Or.inr rfl)]
    simp
  constructor
  · rintro ⟨(f : ℕ → Fin 1 → R), hinj, hcl⟩
    refine ⟨fun n => f n 0, ?_, fun m n hmn => (hbody (f m) (f n)).mp (hcl hmn)⟩
    intro m n heq
    apply hinj
    funext k
    fin_cases k
    exact heq
  · rintro ⟨f, hinj, hcl⟩
    refine ⟨(fun n (_ : Fin 1) => f n), ?_,
      fun m n hmn => (hbody (fun _ => f m) (fun _ => f n)).mpr (hcl hmn)⟩
    intro m n heq
    exact hinj (congrFun heq ⟨0, Nat.zero_lt_one⟩)

/-- Disjunction of a list of closed existential linear formulas (`numFree = 0`) into a single
closed `ExLinFormula` by clamping out-of-range variables to the total bound count `B`. -/
@[expose] def disjClosedExLin (exs : List ExLinFormula) : ExLinFormula :=
  let B := (exs.flatMap fun e => List.replicate e.numBound false).length
  { numFree := 0
    numBound := B
    body := BoolFormula.disjList (exs.map fun e =>
      e.body.map (renameLinAtom (fun v => if v < e.numBound then v else B))) }

private theorem disjClosedExLin_isSat_iff {R : Type*} [CommRing R] [LT R]
    (exs : List ExLinFormula) (hclosed : ∀ e ∈ exs, e.numFree = 0) :
    (disjClosedExLin exs).IsSat R ↔ ∃ e ∈ exs, e.IsSat R := by
  let B := (exs.flatMap fun e => List.replicate e.numBound false).length
  have hleB : ∀ e ∈ exs, e.numBound ≤ B := by
    intro e he
    have hsub : (List.replicate e.numBound false).length ≤ B := by
      have hlen : ∀ l : List ExLinFormula, e ∈ l →
          (List.replicate e.numBound false).length ≤
            (l.flatMap fun e' => List.replicate e'.numBound false).length := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons hd tl ih =>
          simp only [List.mem_cons] at hl
          simp only [List.flatMap_cons, List.length_append]
          rcases hl with rfl | hl
          · omega
          · have := ih hl; omega
      exact hlen exs he
    simpa using hsub
  constructor
  · rintro ⟨(z0 : Fin 0 → R), (w : Fin B → R), hbody⟩
    simp only [disjClosedExLin, BoolFormula.eval_disjList, List.mem_map] at hbody
    obtain ⟨_, ⟨e, he, rfl⟩, heval⟩ := hbody
    have hnf : e.numFree = 0 := hclosed e he
    have hnb : e.numBound ≤ B := hleB e he
    rw [eval_map_renameLinAtom] at heval
    let we : Fin e.numBound → R := fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hnb⟩
    refine ⟨e, he, fun i => Fin.elim0 ⟨i.val, hnf ▸ i.isLt⟩, we, ?_⟩
    have hfun : (extend2 z0 w ∘ fun v => if v < e.numBound then v else B) =
        extend2 (fun i : Fin e.numFree => Fin.elim0 ⟨i.val, hnf ▸ i.isLt⟩) we := by
      funext v
      simp only [Function.comp_def]
      by_cases hv : v < e.numBound
      · simp only [hv, ↓reduceIte]
        have h1 : extend2 z0 w v = w ⟨v, by omega⟩ := by
          have := extend2_right z0 w (j := v) (by omega)
          simpa using this
        have h2 : extend2 (fun i : Fin e.numFree => Fin.elim0 ⟨i.val, hnf ▸ i.isLt⟩) we v =
            we ⟨v, hv⟩ := by
          have hv' : e.numFree + v = v := by omega
          conv_lhs => rw [← hv']
          exact extend2_right _ we hv
        rw [h1, h2]
      · simp only [hv, ↓reduceIte]
        rw [extend2_ge z0 w (by omega), extend2_ge _ we (by omega)]
    rwa [← hfun]
  · rintro ⟨e, he, ze, we, heval⟩
    have hnf : e.numFree = 0 := hclosed e he
    have hnb : e.numBound ≤ B := hleB e he
    let w : Fin B → R := fun j => if h : j.val < e.numBound then we ⟨j.val, h⟩ else 0
    refine ⟨Fin.elim0, w, ?_⟩
    simp only [disjClosedExLin, BoolFormula.eval_disjList, List.mem_map]
    refine ⟨_, ⟨e, he, rfl⟩, ?_⟩
    rw [eval_map_renameLinAtom]
    have hfun : (extend2 (Fin.elim0 : Fin 0 → R) w ∘ fun v => if v < e.numBound then v else B) =
        extend2 ze we := by
      funext v
      simp only [Function.comp_def]
      by_cases hv : v < e.numBound
      · simp only [hv, ↓reduceIte]
        have h1 : extend2 (Fin.elim0 : Fin 0 → R) w v = w ⟨v, by omega⟩ := by
          have := extend2_right (Fin.elim0 : Fin 0 → R) w (j := v) (by omega)
          simpa using this
        have h2 : extend2 ze we v = we ⟨v, hv⟩ := by
          have hv' : e.numFree + v = v := by omega
          conv_lhs => rw [← hv']
          exact extend2_right ze we hv
        rw [h1, h2]
        simp [w, hv]
      · simp only [hv, ↓reduceIte]
        rw [extend2_ge (Fin.elim0 : Fin 0 → R) w (by omega), extend2_ge ze we (by omega)]
    rwa [hfun]

private theorem computableInPolyTime_disjClosedExLin :
    ComputableInPolyTime disjClosedExLin (encList encExLinFormula) encExLinFormula := by
  have hgetNB : ComputableInPolyTime (fun e : ExLinFormula => e.numBound)
      encExLinFormula encUnary :=
    (ComputableInPolyTime.fst encUnary (encBoolFormula encLinAtom)).comp'
      ((ComputableInPolyTime.snd encUnary _).comp'
        (ComputableInPolyTime.of_eq (f := fun e : ExLinFormula => (e.numFree, e.numBound, e.body))
          fun _ => rfl))
  have hgetBody : ComputableInPolyTime (fun e : ExLinFormula => e.body)
      encExLinFormula (encBoolFormula encLinAtom) :=
    (ComputableInPolyTime.snd encUnary (encBoolFormula encLinAtom)).comp'
      ((ComputableInPolyTime.snd encUnary _).comp'
        (ComputableInPolyTime.of_eq (f := fun e : ExLinFormula => (e.numFree, e.numBound, e.body))
          fun _ => rfl))
  have hrep : ComputableInPolyTime (fun e : ExLinFormula => List.replicate e.numBound false)
      encExLinFormula (encList encBool) :=
    ComputableInPolyTime.replicate hgetNB (ComputableInPolyTime.const false)
  have hflat : ComputableInPolyTime
      (fun exs : List ExLinFormula => exs.flatMap fun e => List.replicate e.numBound false)
      (encList encExLinFormula) (encList encBool) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
      (hrep.comp' (ComputableInPolyTime.snd (encList encExLinFormula) encExLinFormula))
  have hBU : ComputableInPolyTime
      (fun exs : List ExLinFormula => (exs.flatMap fun e => List.replicate e.numBound false).length)
      (encList encExLinFormula) encUnary :=
    (ComputableInPolyTime.length_list encBool).comp' hflat
  have hB : ComputableInPolyTime
      (fun exs : List ExLinFormula => (exs.flatMap fun e => List.replicate e.numBound false).length)
      (encList encExLinFormula) encNat :=
    computableInPolyTime_unaryToNat.comp' hBU
  have hclamp : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => if q.2 < q.1.1 then q.2 else q.1.2)
      (encPair (encPair encNat encNat) encNat) encNat := by
    let enc := encPair (encPair encNat encNat) encNat
    have hnb := (ComputableInPolyTime.fst encNat encNat).comp'
      (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
    have hbv := (ComputableInPolyTime.snd encNat encNat).comp'
      (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
    have hv := ComputableInPolyTime.snd (encPair encNat encNat) encNat
    exact (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hv hnb) hv hbv).of_enc_eq
      fun _ => congrArg encNat (by simp)
  have hstep : ComputableInPolyTime
      (fun q : ℕ × ExLinFormula =>
        q.2.body.map (renameLinAtom (fun v => if v < q.2.numBound then v else q.1)))
      (encPair encNat encExLinFormula) (encBoolFormula encLinAtom) := by
    have hpar : ComputableInPolyTime (fun q : ℕ × ExLinFormula => (q.2.numBound, q.1))
        (encPair encNat encExLinFormula) (encPair encNat encNat) :=
      ComputableInPolyTime.prod
        (computableInPolyTime_unaryToNat.comp'
          (hgetNB.comp' (ComputableInPolyTime.snd encNat encExLinFormula)))
        (ComputableInPolyTime.fst encNat encExLinFormula)
    exact computableInPolyTime_boolFormula_mapWith
      (computableInPolyTime_renameLinAtom (ren := fun p v => if v < p.1 then v else p.2) hclamp)
      hpar (hgetBody.comp' (ComputableInPolyTime.snd encNat encExLinFormula))
  have hmapped := ComputableInPolyTime.mapWith hstep hB ComputableInPolyTime.id'
  have hdisj := (computableInPolyTime_boolFormula_disjList encLinAtom).comp' hmapped
  have hpack := ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encUnary) 0)
    (ComputableInPolyTime.prod hBU hdisj)
  exact hpack.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_coordNonEquivRamseyLin :
    ComputableInPolyTime (fun p : QFLinFormula × ℕ => coordNonEquivRamseyLin p.1 p.2)
      (encPair encQFLinFormula encUnary) encRamseyLinInput := by
  let enc := encPair encQFLinFormula encUnary
  have hφTup : ComputableInPolyTime (fun φ : QFLinFormula => (φ.numVars, φ.body))
      encQFLinFormula (encPair encUnary (encBoolFormula encLinAtom)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hnU : ComputableInPolyTime (fun p : QFLinFormula × ℕ => p.1.numVars) enc encUnary :=
    ((ComputableInPolyTime.fst encUnary (encBoolFormula encLinAtom)).comp' hφTup).comp'
      (ComputableInPolyTime.fst encQFLinFormula encUnary)
  have hbody : ComputableInPolyTime (fun p : QFLinFormula × ℕ => p.1.body)
      enc (encBoolFormula encLinAtom) :=
    ((ComputableInPolyTime.snd encUnary (encBoolFormula encLinAtom)).comp' hφTup).comp'
      (ComputableInPolyTime.fst encQFLinFormula encUnary)
  have hpar : ComputableInPolyTime (fun p : QFLinFormula × ℕ => (p.1.numVars, p.2))
      enc (encPair encNat encNat) :=
    ComputableInPolyTime.prod (computableInPolyTime_unaryToNat.comp' hnU)
      (computableInPolyTime_unaryToNat.comp' (ComputableInPolyTime.snd encQFLinFormula encUnary))
  have h0 := computableInPolyTime_boolFormula_mapWith
    (computableInPolyTime_renameLinAtom (ren := fun q v => coordRen q.1 q.2 0 v)
      (computableInPolyTime_coordRen 0)) hpar hbody
  have h1 := computableInPolyTime_boolFormula_mapWith
    (computableInPolyTime_renameLinAtom (ren := fun q v => coordRen q.1 q.2 1 v)
      (computableInPolyTime_coordRen 1)) hpar hbody
  have hiff := computableInPolyTime_boolFormula_not (computableInPolyTime_boolFormula_iff h0 h1)
  have hpack := ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encUnary) 1)
    (ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encUnary) 0)
      (ComputableInPolyTime.prod hnU hiff))
  exact hpack.of_enc_eq fun _ => rfl

/-- Polynomial-time reduction from non-monadic-decomposability in LIA to `ExistentialLIASat`
(`main.tex:1849-1853`). -/
@[expose] def monadicNonDecompToExLIA (φ : QFLinFormula) : ExLinFormula :=
  disjClosedExLin (((List.replicate φ.numVars false).zipIdx).map fun p =>
    elimRamseyLIA (coordNonEquivRamseyLin φ p.2))

/-- Polynomial-time reduction from non-monadic-decomposability in LRA to `ExistentialLRASat`
(`main.tex:1849-1853`). -/
@[expose] def monadicNonDecompToExLRA (φ : QFLinFormula) : ExLinFormula :=
  disjClosedExLin (((List.replicate φ.numVars false).zipIdx).map fun p =>
    elimRamseyLRA (coordNonEquivRamseyLin φ p.2))

private theorem mem_zipIdx_replicate_iff (n : ℕ) (p : Bool × ℕ) :
    p ∈ (List.replicate n false).zipIdx ↔ p.1 = false ∧ p.2 < n := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [List.length_zipIdx, List.length_replicate] at hk
    simp [hk]
  · rintro ⟨h1, h2⟩
    refine ⟨p.2, by simp [h2], ?_⟩
    rcases p with ⟨b, i⟩
    dsimp only at h1 h2
    subst h1
    simp

private theorem monadicNonDecompToExLIA_isSat_iff (φ : QFLinFormula) :
    (monadicNonDecompToExLIA φ).IsSat ℤ ↔ ¬IsMonadicDecomposableLIA φ := by
  rw [monadicNonDecompToExLIA, disjClosedExLin_isSat_iff]
  · rw [not_isMonadicDecomposableLIA_iff]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, z0, hsat⟩
      obtain ⟨_, hlt⟩ := (mem_zipIdx_replicate_iff φ.numVars p).mp hp
      have hz0 : z0 = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hz0
      have hholds := (elimRamseyLIA_sat_iff (coordNonEquivRamseyLin φ p.2) Fin.elim0).mp hsat
      exact ⟨⟨p.2, hlt⟩, (coordNonEquivRamseyLin_holds_iff φ ⟨p.2, hlt⟩).mp hholds⟩
    · rintro ⟨i, hcl⟩
      have hholds := (coordNonEquivRamseyLin_holds_iff φ i).mpr hcl
      have hsat := (elimRamseyLIA_sat_iff (coordNonEquivRamseyLin φ i.val) Fin.elim0).mpr hholds
      refine ⟨elimRamseyLIA (coordNonEquivRamseyLin φ i.val),
        ⟨(false, i.val), (mem_zipIdx_replicate_iff φ.numVars _).mpr ⟨rfl, i.isLt⟩, rfl⟩,
        Fin.elim0, hsat⟩
  · intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    rfl

private theorem monadicNonDecompToExLRA_isSat_iff (φ : QFLinFormula) :
    (monadicNonDecompToExLRA φ).IsSat ℝ ↔ ¬IsMonadicDecomposableLRA φ := by
  rw [monadicNonDecompToExLRA, disjClosedExLin_isSat_iff]
  · rw [not_isMonadicDecomposableLRA_iff]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, z0, hsat⟩
      obtain ⟨_, hlt⟩ := (mem_zipIdx_replicate_iff φ.numVars p).mp hp
      have hz0 : z0 = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hz0
      have hholds := (elimRamseyLRA_sat_iff_real (coordNonEquivRamseyLin φ p.2) Fin.elim0).mp hsat
      exact ⟨⟨p.2, hlt⟩, (coordNonEquivRamseyLin_holds_iff φ ⟨p.2, hlt⟩).mp hholds⟩
    · rintro ⟨i, hcl⟩
      have hholds := (coordNonEquivRamseyLin_holds_iff φ i).mpr hcl
      have hsat :=
        (elimRamseyLRA_sat_iff_real (coordNonEquivRamseyLin φ i.val) Fin.elim0).mpr hholds
      refine ⟨elimRamseyLRA (coordNonEquivRamseyLin φ i.val),
        ⟨(false, i.val), (mem_zipIdx_replicate_iff φ.numVars _).mpr ⟨rfl, i.isLt⟩, rfl⟩,
        Fin.elim0, hsat⟩
  · intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    rfl

private theorem computableInPolyTime_monadicNonDecompToExLin_gen
    (coord : QFLinFormula → ℕ → RamseyLinInput)
    (hcoord : ComputableInPolyTime (fun p : QFLinFormula × ℕ => coord p.1 p.2)
      (encPair encQFLinFormula encUnary) encRamseyLinInput)
    (disj : List ExLinFormula → ExLinFormula)
    (hdisj : ComputableInPolyTime disj (encList encExLinFormula) encExLinFormula)
    {elim : RamseyLinInput → ExLinFormula}
    (helim : ComputableInPolyTime elim encRamseyLinInput encExLinFormula) :
    ComputableInPolyTime
      (fun φ : QFLinFormula =>
        disj (((List.replicate φ.numVars false).zipIdx).map fun p =>
          elim (coord φ p.2)))
      encQFLinFormula encExLinFormula := by
  have hφTup : ComputableInPolyTime (fun φ : QFLinFormula => (φ.numVars, φ.body))
      encQFLinFormula (encPair encUnary (encBoolFormula encLinAtom)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hnU : ComputableInPolyTime (fun φ : QFLinFormula => φ.numVars) encQFLinFormula encUnary :=
    (ComputableInPolyTime.fst encUnary (encBoolFormula encLinAtom)).comp' hφTup
  have hrep : ComputableInPolyTime (fun φ : QFLinFormula => List.replicate φ.numVars false)
      encQFLinFormula (encList encBool) :=
    ComputableInPolyTime.replicate hnU (ComputableInPolyTime.const false)
  have hzip : ComputableInPolyTime (fun φ : QFLinFormula => (List.replicate φ.numVars false).zipIdx)
      encQFLinFormula (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp' hrep
  have hstep : ComputableInPolyTime
      (fun q : QFLinFormula × (Bool × ℕ) => elim (coord q.1 q.2.2))
      (encPair encQFLinFormula (encPair encBool encUnary)) encExLinFormula :=
    helim.comp' (hcoord.comp'
      (ComputableInPolyTime.prod
        (ComputableInPolyTime.fst encQFLinFormula (encPair encBool encUnary))
        ((ComputableInPolyTime.snd encBool encUnary).comp'
          (ComputableInPolyTime.snd encQFLinFormula (encPair encBool encUnary)))))
  have hlist : ComputableInPolyTime
      (fun φ : QFLinFormula =>
        ((List.replicate φ.numVars false).zipIdx).map fun p =>
          elim (coord φ p.2))
      encQFLinFormula (encList encExLinFormula) := by
    simpa [id_eq] using ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' hzip
  exact hdisj.comp' hlist

/-- `MonadicDecompLIA` is in `coNP` (`main.tex:1846-1853`). -/
theorem monadicDecompLIA_mem_coNP : MonadicDecompLIA ∈ coNP encQFLinFormula := by
  rw [mem_coNP]
  have hred : PolyTimeReducible encQFLinFormula encExLinFormula
      MonadicDecompLIAᶜ ExistentialLIASat :=
    ⟨monadicNonDecompToExLIA,
      computableInPolyTime_monadicNonDecompToExLin_gen coordNonEquivRamseyLin
        computableInPolyTime_coordNonEquivRamseyLin disjClosedExLin
        computableInPolyTime_disjClosedExLin computableInPolyTime_elimRamseyLIA,
      fun φ => (monadicNonDecompToExLIA_isSat_iff φ).symm⟩
  exact hred.mem_NP existentialLIASat_npComplete.1

/-- `MonadicDecompLRA` is in `coNP` (`main.tex:1846-1853`). -/
theorem monadicDecompLRA_mem_coNP : MonadicDecompLRA ∈ coNP encQFLinFormula := by
  rw [mem_coNP]
  have hred : PolyTimeReducible encQFLinFormula encExLinFormula
      MonadicDecompLRAᶜ ExistentialLRASat :=
    ⟨monadicNonDecompToExLRA,
      computableInPolyTime_monadicNonDecompToExLin_gen coordNonEquivRamseyLin
        computableInPolyTime_coordNonEquivRamseyLin disjClosedExLin
        computableInPolyTime_disjClosedExLin computableInPolyTime_elimRamseyLRA,
      fun φ => (monadicNonDecompToExLRA_isSat_iff φ).symm⟩
  exact hred.mem_NP existentialLRASat_npComplete.1

/-! ### Part 4: `coNP` Upper Bound for LIRA (`main.tex:1846-1853`) -/

/-- Closed LIRA Ramsey formula `∃^ram (x, x') ∃ y : ¬(φ(x, y) ↔ φ(x', y))` for coordinate `i` of
sort `s` (`main.tex:1849-1852`). -/
@[expose] def coordNonEquivRamseyLIRA (φ : QFLIRAFormula) (s : Bool) (i : ℕ) : RamseyLIRAInput :=
  { dimSorts := [s]
    freeSorts := []
    boundSorts := φ.sorts
    body := .not (.iff (φ.body.map (LIRAAtom.rename (coordRen φ.sorts.length i 0)))
                       (φ.body.map (LIRAAtom.rename (coordRen φ.sorts.length i 1)))) }

private theorem coordNonEquivRamseyLIRA_holds_iff (φ : QFLIRAFormula) (i : Fin φ.sorts.length) :
    (coordNonEquivRamseyLIRA φ φ.sorts[i.val] i.val).Holds ℝ Fin.elim0 ↔
      HasInfiniteClique (fun a b : SortDom φ.sorts[i.val] => ¬equivAtLIRA φ i a b) := by
  have hfree : RespectsSorts (coordNonEquivRamseyLIRA φ φ.sorts[i.val] i.val).freeSorts
      (Fin.elim0 : Fin 0 → ℝ) := fun j => Fin.elim0 j
  have hbody : ∀ (x y : { v : Fin 1 → ℝ // RespectsSorts [φ.sorts[i.val]] v }),
      (∃ w : Fin φ.sorts.length → ℝ, RespectsSorts φ.sorts w ∧
        (coordNonEquivRamseyLIRA φ φ.sorts[i.val] i.val).body.eval
          (LIRAAtom.eval (extend4 x.1 y.1 Fin.elim0 w))) ↔
      ¬equivAtLIRA φ i ⟨x.1 0, fun h => x.2 0 h⟩ ⟨y.1 0, fun h => y.2 0 h⟩ := by
    intro x y
    have hnot : ¬equivAtLIRA φ i ⟨x.1 0, fun h => x.2 0 h⟩ ⟨y.1 0, fun h => y.2 0 h⟩ ↔
        ∃ w : Fin φ.sorts.length → ℝ, RespectsSorts φ.sorts w ∧
          ¬(φ.Eval ℝ (Function.update w i (x.1 0)) ↔ φ.Eval ℝ (Function.update w i (y.1 0))) := by
      rw [equivAtLIRA_iff]
      push Not
      rfl
    rw [hnot]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    simp only [coordNonEquivRamseyLIRA,       BoolFormula.eval_not,         BoolFormula.eval_iff,
      BoolFormula.eval_map, QFLIRAFormula.eval_iff]
    have heq4 : extend4 x.1 y.1 Fin.elim0 w =
        fun v => if h : 2 ≤ v ∧ v < 2 + φ.sorts.length then w ⟨v - 2, by omega⟩
          else evalTwo (x.1 0) (y.1 0) v := by
      funext v
      by_cases hv0 : v = 0
      · subst hv0; simp
      · by_cases hv1 : v = 1
        · subst hv1; rw [extend4_of_y _ _ _ _ (by omega) (by omega)]; simp
        · by_cases hvb : v < 2 + φ.sorts.length
          · have h4 : v - (2 * 1 + 0) < φ.sorts.length := by omega
            have h5 : 2 ≤ v ∧ v < 2 + φ.sorts.length := by omega
            rw [extend4_of_w _ _ _ _ (by omega) h4]; simp [h5]
          · have h5 : ¬(2 ≤ v ∧ v < 2 + φ.sorts.length) := by omega
            rw [extend4_ge _ _ _ _ (by omega)]
            simp [h5, evalTwo_of_ge _ _ (by omega : 2 ≤ v)]
    have hc : ∀ slot : ℕ, slot = 0 ∨ slot = 1 →
        (LIRAAtom.eval (extend4 x.1 y.1 Fin.elim0 w) ∘
          LIRAAtom.rename (coordRen φ.sorts.length i.val slot)) =
          LIRAAtom.eval (extendFin (Function.update w i (if slot = 0 then x.1 0 else y.1 0))) := by
      intro slot hslot
      funext at'
      simp only [Function.comp_def, LIRAAtom.eval_rename, heq4]
      change at'.eval (((fun v => if h : 2 ≤ v ∧ v < 2 + φ.sorts.length then w ⟨v - 2, by omega⟩
        else evalTwo (x.1 0) (y.1 0) v) ∘ coordRen φ.sorts.length i.val slot)) = _
      rw [eval_coordRen_eq i (x.1 0) (y.1 0) w slot hslot]
    rw [hc 0 (Or.inl rfl), hc 1 (Or.inr rfl)]
    simp
  have hH := RamseyLIRAInput.holds_iff ℝ
    (coordNonEquivRamseyLIRA φ φ.sorts[i.val] i.val) Fin.elim0
  rw [hH]
  simp only [hfree, true_and]
  constructor
  · rintro ⟨(f : ℕ → { v : Fin 1 → ℝ // RespectsSorts [φ.sorts[i.val]] v }), hinj, hcl⟩
    refine ⟨fun n => ⟨(f n).1 0, fun h => (f n).2 0 h⟩, ?_, fun m n hmn =>
      (hbody (f m) (f n)).mp (hcl hmn)⟩
    intro m n heq
    apply hinj
    apply Subtype.ext
    funext k
    fin_cases k
    exact congrArg Subtype.val heq
  · rintro ⟨f, hinj, hcl⟩
    let g : ℕ → { v : Fin 1 → ℝ // RespectsSorts [φ.sorts[i.val]] v } :=
      fun n => ⟨fun _ => (f n).1, fun k hk => by fin_cases k; exact (f n).2 hk⟩
    refine ⟨g, ?_, fun m n hmn => (hbody (g m) (g n)).mpr (hcl hmn)⟩
    intro m n heq
    apply hinj
    exact Subtype.ext (congrFun (congrArg Subtype.val heq) 0)

/-- Disjunction of a list of closed existential LIRA formulas (`freeSorts = []`) into a single
closed `ExLIRAFormula` using `B` integer slots (`0..B-1`) and `B` real slots (`B..2*B-1`). -/
@[expose] def disjClosedExLIRA (exs : List ExLIRAFormula) : ExLIRAFormula :=
  let B := (exs.flatMap fun e => e.boundSorts).length
  { freeSorts := []
    boundSorts := List.replicate B true ++ List.replicate B false
    body := BoolFormula.disjList (exs.map fun e =>
      e.body.map (LIRAAtom.rename fun v =>
        if v < e.boundSorts.length then
          if e.boundSorts.getD v false then v else B + v
        else 2 * B)) }

private theorem disjClosedExLIRA_isSat_iff (exs : List ExLIRAFormula)
    (hclosed : ∀ e ∈ exs, e.freeSorts = []) :
    (disjClosedExLIRA exs).IsSat ℝ ↔ ∃ e ∈ exs, e.IsSat ℝ := by
  let B := (exs.flatMap fun e => e.boundSorts).length
  let bSorts := List.replicate B true ++ List.replicate B false
  have hbLen : bSorts.length = 2 * B := by simp [bSorts]; omega
  have hleB : ∀ e ∈ exs, e.boundSorts.length ≤ B := by
    intro e he
    have hlen : ∀ l : List ExLIRAFormula, e ∈ l →
        e.boundSorts.length ≤ (l.flatMap fun e' => e'.boundSorts).length := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons hd tl ih =>
        simp only [List.mem_cons] at hl
        simp only [List.flatMap_cons, List.length_append]
        rcases hl with rfl | hl
        · omega
        · have := ih hl; omega
    exact hlen exs he
  constructor
  · rintro ⟨(z0 : Fin 0 → ℝ), _, (w : Fin bSorts.length → ℝ), hwS, hbody⟩
    simp only [disjClosedExLIRA, BoolFormula.eval_disjList, List.mem_map] at hbody
    obtain ⟨_, ⟨e, he, rfl⟩, heval⟩ := hbody
    have hnf : e.freeSorts = [] := hclosed e he
    have hnfLen : e.freeSorts.length = 0 := by rw [hnf]; rfl
    have hnb : e.boundSorts.length ≤ B := hleB e he
    let we : Fin e.boundSorts.length → ℝ := fun j =>
      if e.boundSorts[j.val] then w ⟨j.val, by omega⟩ else w ⟨B + j.val, by omega⟩
    have hweS : RespectsSorts e.boundSorts we := by
      intro j hj
      simp only [we, hj, ↓reduceIte]
      have hslot : bSorts[j.val]'(by omega) = true := by
        have hltB : j.val < (List.replicate B true).length := by simp; omega
        have hltApp : j.val < (List.replicate B true ++ List.replicate B false).length := by
          simp; omega
        change (List.replicate B true ++ List.replicate B false)[j.val]'hltApp = true
        rw [List.getElem_append_left hltB]
        simp
      have hwS' : RespectsSorts bSorts w := hwS
      exact hwS' ⟨j.val, by omega⟩ hslot
    refine ⟨e, he, fun i => Fin.elim0 ⟨i.val, hnfLen ▸ i.isLt⟩,
      fun i => Fin.elim0 ⟨i.val, hnfLen ▸ i.isLt⟩, we, hweS, ?_⟩
    rw [BoolFormula.eval_map] at heval
    have hfun : (LIRAAtom.eval (extend2 z0 w) ∘ LIRAAtom.rename fun v =>
        if v < e.boundSorts.length then
          if e.boundSorts.getD v false then v else B + v
        else 2 * B) =
        LIRAAtom.eval (extend2 (fun i : Fin e.freeSorts.length =>
          Fin.elim0 ⟨i.val, hnfLen ▸ i.isLt⟩) we) := by
      funext at'
      simp only [Function.comp_def, LIRAAtom.eval_rename]
      congr 1
      funext v
      by_cases hv : v < e.boundSorts.length
      · have hgetD : e.boundSorts.getD v false = e.boundSorts[v] := by
          simp [List.getD_eq_getElem?_getD, hv]
        have hrhs : extend2 (fun i : Fin e.freeSorts.length =>
            Fin.elim0 ⟨i.val, hnfLen ▸ i.isLt⟩) we v = we ⟨v, hv⟩ := by
          have hv' : e.freeSorts.length + v = v := by omega
          conv_lhs => rw [← hv']
          exact extend2_right _ we hv
        by_cases hs : e.boundSorts[v] = true
        · have hlhs : extend2 z0 w v = w ⟨v, by omega⟩ := by
            have := extend2_right z0 w (j := v) (by omega)
            simpa using this
          simp only [hv, hgetD, hs, ↓reduceIte, hlhs, hrhs, we]
        · have hsf : e.boundSorts[v] = false := Bool.eq_false_iff.mpr hs
          have hlhs : extend2 z0 w (B + v) = w ⟨B + v, by omega⟩ := by
            have := extend2_right z0 w (j := B + v) (by omega)
            simpa using this
          simp only [hv, hgetD, hsf, Bool.false_eq_true, ↓reduceIte, hlhs, hrhs, we]
      · simp only [hv, ↓reduceIte]
        rw [extend2_ge z0 w (by omega), extend2_ge _ we (by omega)]
    rwa [← hfun]
  · rintro ⟨e, he, ze, _, we, hweS, heval⟩
    have hnf : e.freeSorts = [] := hclosed e he
    have hnfLen : e.freeSorts.length = 0 := by rw [hnf]; rfl
    have hnb : e.boundSorts.length ≤ B := hleB e he
    let w : Fin bSorts.length → ℝ := fun j =>
      if h1 : j.val < e.boundSorts.length then
        if e.boundSorts[j.val] then we ⟨j.val, h1⟩ else 0
      else if h2 : B ≤ j.val ∧ j.val - B < e.boundSorts.length then
        we ⟨j.val - B, h2.2⟩
      else 0
    have hwS : RespectsSorts bSorts w := by
      intro j hj
      dsimp only [w]
      by_cases h1 : j.val < e.boundSorts.length
      · simp only [h1, ↓reduceDIte]
        by_cases hs : e.boundSorts[j.val] = true
        · simp only [hs, ↓reduceIte]; exact hweS ⟨j.val, h1⟩ hs
        · simp [hs]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : B ≤ j.val ∧ j.val - B < e.boundSorts.length
        · exfalso
          have hfalse : bSorts[j.val] = false := by
            have hge : (List.replicate B true).length ≤ j.val := by simp [h2.1]
            simp [bSorts, List.getElem_append_right hge]
          rw [hfalse] at hj; cases hj
        · simp [h2]
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, w, hwS, ?_⟩
    simp only [disjClosedExLIRA, BoolFormula.eval_disjList, List.mem_map]
    refine ⟨_, ⟨e, he, rfl⟩, ?_⟩
    rw [BoolFormula.eval_map]
    have hfun : (LIRAAtom.eval (extend2 (Fin.elim0 : Fin 0 → ℝ) w) ∘ LIRAAtom.rename fun v =>
        if v < e.boundSorts.length then
          if e.boundSorts.getD v false then v else B + v
        else 2 * B) = LIRAAtom.eval (extend2 ze we) := by
      funext at'
      simp only [Function.comp_def, LIRAAtom.eval_rename]
      congr 1
      funext v
      by_cases hv : v < e.boundSorts.length
      · have hgetD : e.boundSorts.getD v false = e.boundSorts[v] := by
          simp [List.getD_eq_getElem?_getD, hv]
        have hrhs : extend2 ze we v = we ⟨v, hv⟩ := by
          have hv' : e.freeSorts.length + v = v := by omega
          conv_lhs => rw [← hv']
          exact extend2_right ze we hv
        by_cases hs : e.boundSorts[v] = true
        · have hlhs : extend2 (Fin.elim0 : Fin 0 → ℝ) w v = w ⟨v, by omega⟩ := by
            have := extend2_right (Fin.elim0 : Fin 0 → ℝ) w (j := v) (by omega)
            simpa using this
          simp only [hv, hgetD, hs, ↓reduceIte, hlhs, hrhs, w, ↓reduceDIte]
        · have hsf : e.boundSorts[v] = false := Bool.eq_false_iff.mpr hs
          have hlhs : extend2 (Fin.elim0 : Fin 0 → ℝ) w (B + v) = w ⟨B + v, by omega⟩ := by
            have := extend2_right (Fin.elim0 : Fin 0 → ℝ) w (j := B + v) (by omega)
            simpa using this
          have hnot1 : ¬(B + v < e.boundSorts.length) := by omega
          have hcond2 : B ≤ B + v ∧ B + v - B < e.boundSorts.length := by omega
          simp only [hv, hgetD, hsf, Bool.false_eq_true, ↓reduceIte, hlhs, hrhs, w, hnot1, hcond2,
            ↓reduceDIte]
          exact congrArg we (Fin.ext (by dsimp; omega))
      · simp only [hv, ↓reduceIte]
        rw [extend2_ge (Fin.elim0 : Fin 0 → ℝ) w (by omega), extend2_ge ze we (by omega)]
    rwa [hfun]

private theorem computableInPolyTime_disjClosedExLIRA :
    ComputableInPolyTime disjClosedExLIRA (encList encExLIRAFormula) encExLIRAFormula := by
  have hgetBS : ComputableInPolyTime (fun e : ExLIRAFormula => e.boundSorts)
      encExLIRAFormula (encList encBool) :=
    (ComputableInPolyTime.fst (encList encBool) (encBoolFormula encLIRAAtom)).comp'
      ((ComputableInPolyTime.snd (encList encBool) _).comp'
        (ComputableInPolyTime.of_eq
          (f := fun e : ExLIRAFormula => (e.freeSorts, e.boundSorts, e.body)) fun _ => rfl))
  have hgetBody : ComputableInPolyTime (fun e : ExLIRAFormula => e.body)
      encExLIRAFormula (encBoolFormula encLIRAAtom) :=
    (ComputableInPolyTime.snd (encList encBool) (encBoolFormula encLIRAAtom)).comp'
      ((ComputableInPolyTime.snd (encList encBool) _).comp'
        (ComputableInPolyTime.of_eq
          (f := fun e : ExLIRAFormula => (e.freeSorts, e.boundSorts, e.body)) fun _ => rfl))
  have hflat : ComputableInPolyTime
      (fun exs : List ExLIRAFormula => exs.flatMap fun e => e.boundSorts)
      (encList encExLIRAFormula) (encList encBool) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
      (hgetBS.comp' (ComputableInPolyTime.snd (encList encExLIRAFormula) encExLIRAFormula))
  have hBU : ComputableInPolyTime
      (fun exs : List ExLIRAFormula => (exs.flatMap fun e => e.boundSorts).length)
      (encList encExLIRAFormula) encUnary :=
    (ComputableInPolyTime.length_list encBool).comp' hflat
  have hB : ComputableInPolyTime
      (fun exs : List ExLIRAFormula => (exs.flatMap fun e => e.boundSorts).length)
      (encList encExLIRAFormula) encNat :=
    computableInPolyTime_unaryToNat.comp' hBU
  have hbSorts : ComputableInPolyTime
      (fun exs : List ExLIRAFormula =>
        let B := (exs.flatMap fun e => e.boundSorts).length
        List.replicate B true ++ List.replicate B false)
      (encList encExLIRAFormula) (encList encBool) :=
    (ComputableInPolyTime.listAppend encBool).comp'
      (ComputableInPolyTime.prod
        (ComputableInPolyTime.replicate hBU (ComputableInPolyTime.const true))
        (ComputableInPolyTime.replicate hBU (ComputableInPolyTime.const false)))
  have hren : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ =>
        if q.2 < q.1.1.length then
          if q.1.1.getD q.2 false then q.2 else q.1.2 + q.2
        else 2 * q.1.2)
      (encPair (encPair (encList encBool) encNat) encNat) encNat := by
    let enc := encPair (encPair (encList encBool) encNat) encNat
    have hbs := (ComputableInPolyTime.fst (encList encBool) encNat).comp'
      (ComputableInPolyTime.fst (encPair (encList encBool) encNat) encNat)
    have hbv := (ComputableInPolyTime.snd (encList encBool) encNat).comp'
      (ComputableInPolyTime.fst (encPair (encList encBool) encNat) encNat)
    have hv := ComputableInPolyTime.snd (encPair (encList encBool) encNat) encNat
    have hlen := computableInPolyTime_unaryToNat.comp'
      ((ComputableInPolyTime.length_list encBool).comp' hbs)
    have hlt := ComputableInPolyTime.binary_lt' hv hlen
    have hget := ComputableInPolyTime.listGetD_binary (encA := encBool) false hbs hv
    have hadd := ComputableInPolyTime.binary_add' hbv hv
    have h2b := ComputableInPolyTime.binary_add' hbv hbv
    refine (ComputableInPolyTime.ite hlt (ComputableInPolyTime.ite hget hv hadd) h2b).of_enc_eq
      fun q => congrArg encNat ?_
    have hmul : q.1.2 + q.1.2 = 2 * q.1.2 := by omega
    simp [hmul]
  have hstep : ComputableInPolyTime
      (fun q : ℕ × ExLIRAFormula =>
        q.2.body.map (LIRAAtom.rename fun v =>
          if v < q.2.boundSorts.length then
            if q.2.boundSorts.getD v false then v else q.1 + v
          else 2 * q.1))
      (encPair encNat encExLIRAFormula) (encBoolFormula encLIRAAtom) := by
    have hpar : ComputableInPolyTime (fun q : ℕ × ExLIRAFormula => (q.2.boundSorts, q.1))
        (encPair encNat encExLIRAFormula) (encPair (encList encBool) encNat) :=
      ComputableInPolyTime.prod
        (hgetBS.comp' (ComputableInPolyTime.snd encNat encExLIRAFormula))
        (ComputableInPolyTime.fst encNat encExLIRAFormula)
    exact computableInPolyTime_boolFormula_mapWith
      (computableInPolyTime_liraAtom_rename
        (ren := fun p v =>
          if v < p.1.length then if p.1.getD v false then v else p.2 + v else 2 * p.2) hren)
      hpar (hgetBody.comp' (ComputableInPolyTime.snd encNat encExLIRAFormula))
  have hmapped := ComputableInPolyTime.mapWith hstep hB ComputableInPolyTime.id'
  have hdisj := (computableInPolyTime_boolFormula_disjList encLIRAAtom).comp' hmapped
  have hpack := ComputableInPolyTime.prod
    (ComputableInPolyTime.const (encOut := encList encBool) ([] : List Bool))
    (ComputableInPolyTime.prod hbSorts hdisj)
  exact hpack.of_enc_eq fun _ => rfl

/-- Polynomial-time reduction from non-monadic-decomposability in LIRA to `ExistentialLIRASat`
(`main.tex:1849-1853`). -/
@[expose] def monadicNonDecompToExLIRA (φ : QFLIRAFormula) : ExLIRAFormula :=
  disjClosedExLIRA (φ.sorts.zipIdx.map fun p =>
    elimRamseyLIRA (coordNonEquivRamseyLIRA φ p.1 p.2))

private theorem monadicNonDecompToExLIRA_isSat_iff (φ : QFLIRAFormula) :
    (monadicNonDecompToExLIRA φ).IsSat ℝ ↔ ¬IsMonadicDecomposableLIRA φ := by
  rw [monadicNonDecompToExLIRA, disjClosedExLIRA_isSat_iff]
  · rw [not_isMonadicDecomposableLIRA_iff]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, z0, hsat⟩
      rw [List.mem_iff_getElem] at hp
      obtain ⟨k, hk, hpEq⟩ := hp
      simp only [List.length_zipIdx] at hk
      have hp' : p = (φ.sorts[k], k) := by
        rw [← hpEq]
        simp [List.getElem_zipIdx]
      rw [hp'] at hsat
      have hz0 : z0 = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hz0
      have hholds :=
        (elimRamseyLIRA_sat_iff_real (coordNonEquivRamseyLIRA φ φ.sorts[k] k) Fin.elim0).mp hsat
      exact ⟨⟨k, hk⟩, (coordNonEquivRamseyLIRA_holds_iff φ ⟨k, hk⟩).mp hholds⟩
    · rintro ⟨i, hcl⟩
      have hholds := (coordNonEquivRamseyLIRA_holds_iff φ i).mpr hcl
      have hsat :=
        (elimRamseyLIRA_sat_iff_real
          (coordNonEquivRamseyLIRA φ φ.sorts[i.val] i.val) Fin.elim0).mpr hholds
      have hmem : (φ.sorts[i.val], i.val) ∈ φ.sorts.zipIdx := by
        rw [List.mem_iff_getElem]
        exact ⟨i.val, by simp [i.isLt], by simp⟩
      exact ⟨elimRamseyLIRA (coordNonEquivRamseyLIRA φ φ.sorts[i.val] i.val),
        ⟨(φ.sorts[i.val], i.val), hmem, rfl⟩, Fin.elim0, hsat⟩
  · intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    rfl

private theorem computableInPolyTime_monadicNonDecompToExLIRA :
    ComputableInPolyTime monadicNonDecompToExLIRA encQFLIRAFormula encExLIRAFormula := by
  have hφTup : ComputableInPolyTime (fun φ : QFLIRAFormula => (φ.sorts, φ.body))
      encQFLIRAFormula (encPair (encList encBool) (encBoolFormula encLIRAAtom)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsorts : ComputableInPolyTime (fun φ : QFLIRAFormula => φ.sorts)
      encQFLIRAFormula (encList encBool) :=
    (ComputableInPolyTime.fst (encList encBool) (encBoolFormula encLIRAAtom)).comp' hφTup
  have hbody : ComputableInPolyTime (fun φ : QFLIRAFormula => φ.body)
      encQFLIRAFormula (encBoolFormula encLIRAAtom) :=
    (ComputableInPolyTime.snd (encList encBool) (encBoolFormula encLIRAAtom)).comp' hφTup
  have hzip : ComputableInPolyTime (fun φ : QFLIRAFormula => φ.sorts.zipIdx)
      encQFLIRAFormula (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp' hsorts
  have hcoord : ComputableInPolyTime
      (fun q : QFLIRAFormula × (Bool × ℕ) => coordNonEquivRamseyLIRA q.1 q.2.1 q.2.2)
      (encPair encQFLIRAFormula (encPair encBool encUnary)) encRamseyLIRAInput := by
    let enc := encPair encQFLIRAFormula (encPair encBool encUnary)
    have hqSorts := hsorts.comp'
      (ComputableInPolyTime.fst encQFLIRAFormula (encPair encBool encUnary))
    have hqBody := hbody.comp'
      (ComputableInPolyTime.fst encQFLIRAFormula (encPair encBool encUnary))
    have hs := (ComputableInPolyTime.fst encBool encUnary).comp'
      (ComputableInPolyTime.snd encQFLIRAFormula (encPair encBool encUnary))
    have hiU := (ComputableInPolyTime.snd encBool encUnary).comp'
      (ComputableInPolyTime.snd encQFLIRAFormula (encPair encBool encUnary))
    have hdimSorts : ComputableInPolyTime (fun q : QFLIRAFormula × (Bool × ℕ) => [q.2.1])
        enc (encList encBool) :=
      (ComputableInPolyTime.cons encBool).comp'
        (ComputableInPolyTime.prod hs (ComputableInPolyTime.const []))
    have hpar : ComputableInPolyTime
        (fun q : QFLIRAFormula × (Bool × ℕ) => (q.1.sorts.length, q.2.2))
        enc (encPair encNat encNat) :=
      ComputableInPolyTime.prod
        (computableInPolyTime_unaryToNat.comp'
          ((ComputableInPolyTime.length_list encBool).comp' hqSorts))
        (computableInPolyTime_unaryToNat.comp' hiU)
    have h0 := computableInPolyTime_boolFormula_mapWith
      (computableInPolyTime_liraAtom_rename (ren := fun p v => coordRen p.1 p.2 0 v)
        (computableInPolyTime_coordRen 0)) hpar hqBody
    have h1 := computableInPolyTime_boolFormula_mapWith
      (computableInPolyTime_liraAtom_rename (ren := fun p v => coordRen p.1 p.2 1 v)
        (computableInPolyTime_coordRen 1)) hpar hqBody
    have hiff := computableInPolyTime_boolFormula_not (computableInPolyTime_boolFormula_iff h0 h1)
    have hpack := ComputableInPolyTime.prod hdimSorts
      (ComputableInPolyTime.prod
        (ComputableInPolyTime.const (encOut := encList encBool) ([] : List Bool))
        (ComputableInPolyTime.prod hqSorts hiff))
    exact hpack.of_enc_eq fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun q : QFLIRAFormula × (Bool × ℕ) =>
        elimRamseyLIRA (coordNonEquivRamseyLIRA q.1 q.2.1 q.2.2))
      (encPair encQFLIRAFormula (encPair encBool encUnary)) encExLIRAFormula :=
    computableInPolyTime_elimRamseyLIRA.comp' hcoord
  exact computableInPolyTime_disjClosedExLIRA.comp'
    (ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' hzip)

/-- `MonadicDecompLIRA` is in `coNP` (`main.tex:1846-1853`). -/
theorem monadicDecompLIRA_mem_coNP : MonadicDecompLIRA ∈ coNP encQFLIRAFormula := by
  rw [mem_coNP]
  have hred : PolyTimeReducible encQFLIRAFormula encExLIRAFormula
      MonadicDecompLIRAᶜ ExistentialLIRASat :=
    ⟨monadicNonDecompToExLIRA, computableInPolyTime_monadicNonDecompToExLIRA,
      fun φ => (monadicNonDecompToExLIRA_isSat_iff φ).symm⟩
  exact hred.mem_NP existentialLIRASat_npComplete.1

/-! ### Part 5: `coNP`-Hardness for LIA, LRA, and LIRA (`main.tex:1827-1844`) -/

/-- Generic reduction `φ(x, y, z) := ¬ψ(x) ∨ y = z` from existential linear satisfiability to
non-monadic-decomposability (`main.tex:1829-1833`), clamping out-of-range variables of `ex` to
`d + 2`. -/
@[expose] def exLinToQFLinMonadic (ex : ExLinFormula) : QFLinFormula :=
  let d := ex.numFree + ex.numBound
  let clamped := ex.body.map (renameLinAtom (fun v => if v < d then v else d + 2))
  { numVars := d + 2
    body := .or (.not clamped) (.atom (LinAtom.mkEq (.var d) (.var (d + 1)))) }

/-- Reduction from `SAT` to `MonadicDecompLIAᶜ` and `MonadicDecompLRAᶜ` (`main.tex:1827-1844`). -/
@[expose] def satToQFLinMonadic (ψ : CNF ℕ) : QFLinFormula :=
  exLinToQFLinMonadic (cnfToExLin ψ)

private theorem exLinToQFLinMonadic_eval_iff {R : Type*} [CommRing R] [LT R]
    (ex : ExLinFormula) (x : Fin (ex.numFree + ex.numBound + 2) → R) :
    (exLinToQFLinMonadic ex).Eval R x ↔
      ¬ex.body.eval (LinAtom.eval
        (extend2 (fun i : Fin ex.numFree => x ⟨i.val, by omega⟩)
          (fun j : Fin ex.numBound => x ⟨ex.numFree + j.val, by omega⟩))) ∨
      x ⟨ex.numFree + ex.numBound, by omega⟩ = x ⟨ex.numFree + ex.numBound + 1, by omega⟩ := by
  have hd : extendFin x (ex.numFree + ex.numBound) = x ⟨ex.numFree + ex.numBound, by omega⟩ :=
    extendFin_of_lt x (by omega)
  have hd1 : extendFin x (ex.numFree + ex.numBound + 1) =
      x ⟨ex.numFree + ex.numBound + 1, by omega⟩ :=
    extendFin_of_lt x (by omega)
  have hfun : (extendFin x ∘ fun v => if v < ex.numFree + ex.numBound then v
        else ex.numFree + ex.numBound + 2) =
      extend2 (fun i : Fin ex.numFree => x ⟨i.val, by omega⟩)
        (fun j : Fin ex.numBound => x ⟨ex.numFree + j.val, by omega⟩) := by
    funext v
    simp only [Function.comp_def]
    by_cases h1 : v < ex.numFree
    · have hvd : v < ex.numFree + ex.numBound := by omega
      simp only [hvd, ↓reduceIte, extendFin_of_lt x (by omega : v < ex.numFree + ex.numBound + 2),
        extend2_left _ _ h1]
    · by_cases h2 : v - ex.numFree < ex.numBound
      · have hvd : v < ex.numFree + ex.numBound := by omega
        have hveq : ex.numFree + (v - ex.numFree) = v := by omega
        simp only [hvd, ↓reduceIte, extendFin_of_lt x (by omega : v < ex.numFree + ex.numBound + 2)]
        conv_rhs => rw [← hveq]
        rw [extend2_right _ _ h2]
        exact congrArg x (Fin.ext (by dsimp; omega))
      · have hvd : ¬(v < ex.numFree + ex.numBound) := by omega
        simp only [hvd, ↓reduceIte]
        rw [extendFin_of_ge x (le_refl (ex.numFree + ex.numBound + 2)),
          extend2_ge (fun i : Fin ex.numFree => x ⟨i.val, by omega⟩)
            (fun j : Fin ex.numBound => x ⟨ex.numFree + j.val, by omega⟩) (by omega)]
  simp only [QFLinFormula.eval_iff, exLinToQFLinMonadic, BoolFormula.eval_atom,
    BoolFormula.eval_not, BoolFormula.eval_or,
      eval_map_renameLinAtom,
    LinAtom.eval_eq, LinAtom.mkEq_eq_eq, LinExpr.eval_sub, LinExpr.eval_var,
      sub_eq_zero]
  rw [hd, hd1, hfun]

private theorem exLinToQFLinMonadic_clique_iff {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (ex : ExLinFormula) :
    (∃ i : Fin (exLinToQFLinMonadic ex).numVars,
      HasInfiniteClique (fun a b : R => ¬equivAtLin R (exLinToQFLinMonadic ex) i a b)) ↔
    ex.IsSat R := by
  rcases ex with ⟨nf, nb, body⟩
  let d := nf + nb
  constructor
  · rintro ⟨(i : Fin (nf + nb + 2)), f, _, hcl⟩
    by_contra hunsat
    apply hcl (Nat.zero_lt_one)
    intro (x : Fin (nf + nb + 2) → R)
    have h0 := exLinToQFLinMonadic_eval_iff ⟨nf, nb, body⟩ (Function.update x i (f 0))
    have h1 := exLinToQFLinMonadic_eval_iff ⟨nf, nb, body⟩ (Function.update x i (f 1))
    have hfalse : ∀ y : Fin (nf + nb + 2) → R,
        ¬body.eval (LinAtom.eval
          (extend2 (fun j : Fin nf => y ⟨j.val, by omega⟩)
            (fun j : Fin nb => y ⟨nf + j.val, by omega⟩))) := by
      intro y hy
      exact hunsat ⟨fun j : Fin nf => y ⟨j.val, by omega⟩,
        fun j : Fin nb => y ⟨nf + j.val, by omega⟩, hy⟩
    exact ⟨fun _ => h1.mpr (Or.inl (hfalse _)), fun _ => h0.mpr (Or.inl (hfalse _))⟩
  · rintro ⟨(z : Fin nf → R), (w : Fin nb → R), hsat⟩
    let iY : Fin (nf + nb + 2) := ⟨d, by omega⟩
    refine ⟨iY, fun n : ℕ => (n : R), fun m n hmn => Nat.cast_injective hmn, fun m n hmn heq => ?_⟩
    let base : Fin (nf + nb + 2) → R := fun k =>
      if h1 : k.val < nf then z ⟨k.val, h1⟩
      else if h2 : k.val - nf < nb then w ⟨k.val - nf, h2⟩
      else (m : R)
    have hm := exLinToQFLinMonadic_eval_iff ⟨nf, nb, body⟩ (Function.update base iY (m : R))
    have hn := exLinToQFLinMonadic_eval_iff ⟨nf, nb, body⟩ (Function.update base iY (n : R))
    have hiff : (¬body.eval (LinAtom.eval
          (extend2 (fun i : Fin nf => Function.update base iY (m : R) ⟨i.val, by omega⟩)
            (fun j : Fin nb => Function.update base iY (m : R) ⟨nf + j.val, by omega⟩))) ∨
        Function.update base iY (m : R) ⟨d, by omega⟩ =
          Function.update base iY (m : R) ⟨d + 1, by omega⟩) ↔
        (¬body.eval (LinAtom.eval
          (extend2 (fun i : Fin nf => Function.update base iY (n : R) ⟨i.val, by omega⟩)
            (fun j : Fin nb => Function.update base iY (n : R) ⟨nf + j.val, by omega⟩))) ∨
        Function.update base iY (n : R) ⟨d, by omega⟩ =
          Function.update base iY (n : R) ⟨d + 1, by omega⟩) :=
      hm.symm.trans ((heq base).trans hn)
    have hne : (⟨d + 1, by omega⟩ : Fin (nf + nb + 2)) ≠ iY := by
      intro h; have := congrArg Fin.val h; dsimp [iY] at this; omega
    have hiY_eq : (⟨d, by omega⟩ : Fin (nf + nb + 2)) = iY := rfl
    have hleft : ¬body.eval (LinAtom.eval
        (extend2 (fun i : Fin nf => Function.update base iY (m : R) ⟨i.val, by omega⟩)
          (fun j : Fin nb => Function.update base iY (m : R) ⟨nf + j.val, by omega⟩))) ∨
        Function.update base iY (m : R) ⟨d, by omega⟩ =
          Function.update base iY (m : R) ⟨d + 1, by omega⟩ := by
      right
      rw [hiY_eq, Function.update_self, Function.update_of_ne hne]
      dsimp only [base]
      have h1 : ¬(d + 1 < nf) := by omega
      have h2 : ¬(d + 1 - nf < nb) := by omega
      simp [h1, h2]
    rcases hiff.mp hleft with hnsat | hmnEq
    · apply hnsat
      have hzEq : (fun i : Fin nf => Function.update base iY (n : R) ⟨i.val, by omega⟩) = z := by
        funext i
        have hnei : (⟨i.val, by omega⟩ : Fin (nf + nb + 2)) ≠ iY := by
          intro h; have := congrArg Fin.val h; dsimp [iY] at this; omega
        simp [Function.update_of_ne hnei, base, i.isLt]
      have hwEq :
          (fun j : Fin nb => Function.update base iY (n : R) ⟨nf + j.val, by omega⟩) = w := by
        funext j
        have hnej : (⟨nf + j.val, by omega⟩ : Fin (nf + nb + 2)) ≠ iY := by
          intro h; have := congrArg Fin.val h; dsimp [iY] at this; omega
        have h1 : ¬(nf + j.val < nf) := by omega
        have h2 : nf + j.val - nf < nb := by omega
        simp only [Function.update_of_ne hnej, base, h1, h2, ↓reduceDIte]
        exact congrArg w (Fin.ext (by dsimp; omega))
      rwa [hzEq, hwEq]
    · rw [hiY_eq, Function.update_self, Function.update_of_ne hne] at hmnEq
      dsimp only [base] at hmnEq
      have h1 : ¬(d + 1 < nf) := by omega
      have h2 : ¬(d + 1 - nf < nb) := by omega
      simp only [h1, h2, ↓reduceDIte] at hmnEq
      exact (Nat.ne_of_gt hmn) (Nat.cast_injective hmnEq)

private theorem exLinToQFLinMonadic_not_monadic_lia_iff (ex : ExLinFormula) :
    ¬IsMonadicDecomposableLIA (exLinToQFLinMonadic ex) ↔ ex.IsSat ℤ := by
  rw [not_isMonadicDecomposableLIA_iff, exLinToQFLinMonadic_clique_iff]

private theorem exLinToQFLinMonadic_not_monadic_lra_iff (ex : ExLinFormula) :
    ¬IsMonadicDecomposableLRA (exLinToQFLinMonadic ex) ↔ ex.IsSat ℝ := by
  rw [not_isMonadicDecomposableLRA_iff, exLinToQFLinMonadic_clique_iff]

private theorem computableInPolyTime_satToQFLinMonadic :
    ComputableInPolyTime satToQFLinMonadic encCNF encQFLinFormula := by
  have hex := computableInPolyTime_cnfToExLin
  have htup : ComputableInPolyTime (fun e : ExLinFormula => (e.numFree, e.numBound, e.body))
      encExLinFormula (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hnfU := ((ComputableInPolyTime.fst encUnary _).comp' htup).comp' hex
  have hnbU := ((ComputableInPolyTime.fst encUnary _).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' htup)).comp' hex
  have hbody := ((ComputableInPolyTime.snd encUnary _).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' htup)).comp' hex
  have hdU := ComputableInPolyTime.unary_add' hnfU hnbU
  have hd2U := ComputableInPolyTime.unary_add' hdU
    (ComputableInPolyTime.const (encOut := encUnary) 2)
  have hd := computableInPolyTime_unaryToNat.comp' hdU
  have hd1 := ComputableInPolyTime.binary_add' hd (ComputableInPolyTime.const 1)
  have hclamp : ComputableInPolyTime (fun q : ℕ × ℕ => if q.2 < q.1 then q.2 else q.1 + 2)
      (encPair encNat encNat) encNat :=
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encNat encNat)
        (ComputableInPolyTime.fst encNat encNat))
      (ComputableInPolyTime.snd encNat encNat)
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.fst encNat encNat)
        (ComputableInPolyTime.const 2))).of_enc_eq fun _ => congrArg encNat (by simp)
  have hclamped := computableInPolyTime_boolFormula_mapWith
    (computableInPolyTime_renameLinAtom (ren := fun d v => if v < d then v else d + 2) hclamp)
    hd hbody
  have heqAtom := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hd)
      (computableInPolyTime_linExpr_var hd1))
  have hfull := computableInPolyTime_boolFormula_or
    (computableInPolyTime_boolFormula_not hclamped) heqAtom
  exact (ComputableInPolyTime.prod hd2U hfull).of_enc_eq fun _ => rfl

/-- Generic reduction `φ(x, y, z) := ¬ψ(x) ∨ y = z` from existential LIRA satisfiability to
LIRA non-monadic-decomposability (`main.tex:1829-1833`). -/
@[expose] def exLIRAToQFLIRAMonadic (ex : ExLIRAFormula) : QFLIRAFormula :=
  let d := ex.freeSorts.length + ex.boundSorts.length
  let clamped := ex.body.map (LIRAAtom.rename (fun v => if v < d then v else d + 2))
  { sorts := ex.freeSorts ++ ex.boundSorts ++ [false, false]
    body := .or (.not clamped) (.atom (.eq (.var d) (.var (d + 1)))) }

/-- Reduction from `SAT` to `MonadicDecompLIRAᶜ` (`main.tex:1827-1844`). -/
@[expose] def satToQFLIRAMonadic (ψ : CNF ℕ) : QFLIRAFormula :=
  exLIRAToQFLIRAMonadic (cnfToExLIRA ψ)

private theorem exLIRAToQFLIRAMonadic_not_monadic_iff (ex : ExLIRAFormula) :
    ¬IsMonadicDecomposableLIRA (exLIRAToQFLIRAMonadic ex) ↔ ex.IsSat ℝ := by
  rcases ex with ⟨fs, bs, body⟩
  let d := fs.length + bs.length
  let sAll := fs ++ bs ++ [false, false]
  have hsLen : sAll.length = d + 2 := by simp [sAll, d]; omega
  have hsExLen : (exLIRAToQFLIRAMonadic ⟨fs, bs, body⟩).sorts.length = d + 2 := hsLen
  have hsAppLen : ((fs ++ bs) ++ [false, false]).length = d + 2 := hsLen
  have heval : ∀ x : Fin sAll.length → ℝ,
      (exLIRAToQFLIRAMonadic ⟨fs, bs, body⟩).Eval ℝ x ↔
        ¬body.eval (LIRAAtom.eval
          (extend2 (fun i : Fin fs.length => x ⟨i.val, by omega⟩)
            (fun j : Fin bs.length => x ⟨fs.length + j.val, by omega⟩))) ∨
        x ⟨d, by omega⟩ = x ⟨d + 1, by omega⟩ := by
    intro x
    have hd : extendFin x (fs.length + bs.length) = x ⟨d, by omega⟩ := extendFin_of_lt x (by omega)
    have hd1 : extendFin x (fs.length + bs.length + 1) = x ⟨d + 1, by omega⟩ :=
      extendFin_of_lt x (by omega)
    have hfun : (LIRAAtom.eval (extendFin x) ∘
        LIRAAtom.rename (fun v => if v < fs.length + bs.length then v
          else fs.length + bs.length + 2)) =
        LIRAAtom.eval (extend2 (fun i : Fin fs.length => x ⟨i.val, by omega⟩)
          (fun j : Fin bs.length => x ⟨fs.length + j.val, by omega⟩)) := by
      funext at'
      simp only [Function.comp_def, LIRAAtom.eval_rename]
      congr 1
      funext v
      by_cases h1 : v < fs.length
      · have hvd : v < fs.length + bs.length := by omega
        simp only [hvd, ↓reduceIte,
          extendFin_of_lt x (by omega : v < sAll.length), extend2_left _ _ h1]
      · by_cases h2 : v - fs.length < bs.length
        · have hvd : v < fs.length + bs.length := by omega
          have hveq : fs.length + (v - fs.length) = v := by omega
          simp only [hvd, ↓reduceIte,
            extendFin_of_lt x (by omega : v < sAll.length)]
          conv_rhs => rw [← hveq]
          rw [extend2_right _ _ h2]
          exact congrArg x (Fin.ext (by dsimp; omega))
        · have hvd : ¬(v < fs.length + bs.length) := by omega
          simp only [hvd, ↓reduceIte]
          rw [extendFin_of_ge x (by omega : sAll.length ≤ fs.length + bs.length + 2),
            extend2_ge (fun i : Fin fs.length => x ⟨i.val, by omega⟩)
              (fun j : Fin bs.length => x ⟨fs.length + j.val, by omega⟩) (by omega)]
    simp only [QFLIRAFormula.eval_iff, exLIRAToQFLIRAMonadic, BoolFormula.eval_atom,
      BoolFormula.eval_not,         BoolFormula.eval_or, BoolFormula.eval_map,
      LIRAAtom.eval_eq, LIRATerm.eval_var,         ]
    rw [hd, hd1, hfun]
  constructor
  · intro hnot
    by_contra hunsat
    apply hnot
    refine ⟨.tt, fun a ha => by simp at ha,
      fun (x : Fin sAll.length → ℝ) hx => ?_⟩
    rw [heval x]
    simp only [BoolFormula.eval_tt,       iff_true]
    left
    intro hsat
    have hzS : RespectsSorts fs (fun i : Fin fs.length => x ⟨i.val, by omega⟩) := by
      intro i hi
      have hget : sAll[i.val]'(by omega) = true := by
        simp [sAll, List.append_assoc, List.getElem_append_left i.isLt, hi]
      exact hx ⟨i.val, by omega⟩ hget
    have hwS : RespectsSorts bs (fun j : Fin bs.length => x ⟨fs.length + j.val, by omega⟩) := by
      intro j hj
      have hget : sAll[fs.length + j.val]'(by omega) = true := by
        have h1 : fs.length + j.val < (fs ++ bs).length := by simp
        change ((fs ++ bs) ++ [false, false])[fs.length + j.val]'(by omega) = true
        rw [List.getElem_append_left h1, List.getElem_append_right (Nat.le_add_right _ _)]
        simpa using hj
      exact hx ⟨fs.length + j.val, by omega⟩ hget
    exact hunsat ⟨(fun i : Fin fs.length => x ⟨i.val, by omega⟩), hzS,
      (fun j : Fin bs.length => x ⟨fs.length + j.val, by omega⟩), hwS, hsat⟩
  · rintro ⟨(z : Fin fs.length → ℝ), hzS, (w : Fin bs.length → ℝ), hwS, hsat⟩
    rw [not_isMonadicDecomposableLIRA_iff]
    let iY : Fin sAll.length := ⟨d, by omega⟩
    have hiY_false : sAll[iY.val] = false := by
      have hge : (fs ++ bs).length ≤ d := by simp [d]
      change ((fs ++ bs) ++ [false, false])[d]'(by omega) = false
      rw [List.getElem_append_right hge]
      simp [d]
    have htriv : ∀ r : ℝ, sAll[iY.val] = true → (⌊r⌋ : ℝ) = r := fun _ h => by
      rw [hiY_false] at h; cases h
    refine ⟨iY, fun n : ℕ => ⟨(n : ℝ), htriv _⟩,
      fun m n hmn => Nat.cast_injective (congrArg Subtype.val hmn), fun m n hmn heq => ?_⟩
    let base : Fin sAll.length → ℝ := fun k =>
      if h1 : k.val < fs.length then z ⟨k.val, h1⟩
      else if h2 : k.val - fs.length < bs.length then w ⟨k.val - fs.length, h2⟩
      else (m : ℝ)
    have hbaseS : RespectsSorts sAll base := by
      intro k hk
      dsimp only [base]
      by_cases h1 : k.val < fs.length
      · simp only [h1, ↓reduceDIte]
        have hget : fs[k.val]'h1 = true := by
          have hlt' : k.val < (fs ++ (bs ++ [false, false])).length := by simp; omega
          have h := List.getElem_append_left (bs := bs ++ [false, false]) (h' := hlt') h1
          simp only [sAll, List.append_assoc] at hk
          exact h.symm.trans hk
        exact hzS ⟨k.val, h1⟩ hget
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : k.val - fs.length < bs.length
        · simp only [h2, ↓reduceDIte]
          have hlt : k.val < (fs ++ bs).length := by simp; omega
          have hget : bs[k.val - fs.length]'h2 = true := by
            have h := List.getElem_append_left (bs := [false, false]) (h' := k.isLt) hlt
            rw [List.getElem_append_right (Nat.le_of_not_lt h1)] at h
            exact h.symm.trans hk
          exact hwS ⟨k.val - fs.length, h2⟩ hget
        · simp only [h2, ↓reduceDIte, Int.floor_natCast, Int.cast_natCast]
    have hm := heval (Function.update base iY (m : ℝ))
    have hn := heval (Function.update base iY (n : ℝ))
    have hiff : (¬body.eval (LIRAAtom.eval
          (extend2 (fun i : Fin fs.length => Function.update base iY (m : ℝ) ⟨i.val, by omega⟩)
            (fun j : Fin bs.length =>
              Function.update base iY (m : ℝ) ⟨fs.length + j.val, by omega⟩))) ∨
        Function.update base iY (m : ℝ) ⟨d, by omega⟩ =
          Function.update base iY (m : ℝ) ⟨d + 1, by omega⟩) ↔
        (¬body.eval (LIRAAtom.eval
          (extend2 (fun i : Fin fs.length => Function.update base iY (n : ℝ) ⟨i.val, by omega⟩)
            (fun j : Fin bs.length =>
              Function.update base iY (n : ℝ) ⟨fs.length + j.val, by omega⟩))) ∨
        Function.update base iY (n : ℝ) ⟨d, by omega⟩ =
          Function.update base iY (n : ℝ) ⟨d + 1, by omega⟩) :=
      hm.symm.trans ((heq base hbaseS).trans hn)
    have hne : (⟨d + 1, by omega⟩ : Fin sAll.length) ≠ iY := by
      intro h; have := congrArg Fin.val h; dsimp [iY] at this; omega
    have hiY_eq : (⟨d, by omega⟩ : Fin sAll.length) = iY := rfl
    have hleft : ¬body.eval (LIRAAtom.eval
        (extend2 (fun i : Fin fs.length => Function.update base iY (m : ℝ) ⟨i.val, by omega⟩)
          (fun j : Fin bs.length =>
            Function.update base iY (m : ℝ) ⟨fs.length + j.val, by omega⟩))) ∨
        Function.update base iY (m : ℝ) ⟨d, by omega⟩ =
          Function.update base iY (m : ℝ) ⟨d + 1, by omega⟩ := by
      right
      rw [hiY_eq, Function.update_self, Function.update_of_ne hne]
      dsimp only [base]
      have h1 : ¬(d + 1 < fs.length) := by omega
      have h2 : ¬(d + 1 - fs.length < bs.length) := by omega
      simp [h1, h2]
    rcases hiff.mp hleft with hnsat | hmnEq
    · apply hnsat
      have hzEq :
          (fun i : Fin fs.length => Function.update base iY (n : ℝ) ⟨i.val, by omega⟩) = z := by
        funext i
        have hnei : (⟨i.val, by omega⟩ : Fin sAll.length) ≠ iY := by
          intro h; have := congrArg Fin.val h; dsimp [iY] at this; omega
        simp [Function.update_of_ne hnei, base, i.isLt]
      have hwEq : (fun j : Fin bs.length =>
          Function.update base iY (n : ℝ) ⟨fs.length + j.val, by omega⟩) = w := by
        funext j
        have hnej : (⟨fs.length + j.val, by omega⟩ : Fin sAll.length) ≠ iY := by
          intro h; have := congrArg Fin.val h; dsimp [iY] at this; omega
        have h1 : ¬(fs.length + j.val < fs.length) := by omega
        have h2 : fs.length + j.val - fs.length < bs.length := by omega
        simp only [Function.update_of_ne hnej, base, h1, h2, ↓reduceDIte]
        exact congrArg w (Fin.ext (by dsimp; omega))
      rwa [hzEq, hwEq]
    · rw [hiY_eq, Function.update_self, Function.update_of_ne hne] at hmnEq
      dsimp only [base] at hmnEq
      have h1 : ¬(d + 1 < fs.length) := by omega
      have h2 : ¬(d + 1 - fs.length < bs.length) := by omega
      simp only [h1, h2, ↓reduceDIte] at hmnEq
      have hcast : (n : ℝ) ≠ (m : ℝ) := by exact_mod_cast (Nat.ne_of_gt hmn)
      exact hcast hmnEq

private theorem computableInPolyTime_satToQFLIRAMonadic :
    ComputableInPolyTime satToQFLIRAMonadic encCNF encQFLIRAFormula := by
  have hex := computableInPolyTime_cnfToExLIRA
  have htup : ComputableInPolyTime
      (fun e : ExLIRAFormula => (e.freeSorts, e.boundSorts, e.body))
      encExLIRAFormula (encPair (encList encBool)
        (encPair (encList encBool) (encBoolFormula encLIRAAtom))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hfs := ((ComputableInPolyTime.fst (encList encBool) _).comp' htup).comp' hex
  have hbs := ((ComputableInPolyTime.fst (encList encBool) _).comp'
    ((ComputableInPolyTime.snd (encList encBool) _).comp' htup)).comp' hex
  have hbody := ((ComputableInPolyTime.snd (encList encBool) _).comp'
    ((ComputableInPolyTime.snd (encList encBool) _).comp' htup)).comp' hex
  have hfb := (ComputableInPolyTime.listAppend encBool).comp' (ComputableInPolyTime.prod hfs hbs)
  have hsorts := (ComputableInPolyTime.listAppend encBool).comp'
    (ComputableInPolyTime.prod hfb (ComputableInPolyTime.const [false, false]))
  have hdU : ComputableInPolyTime
      (fun ψ : CNF ℕ => (cnfToExLIRA ψ).freeSorts.length + (cnfToExLIRA ψ).boundSorts.length)
      encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list encBool).comp' hfs)
      ((ComputableInPolyTime.length_list encBool).comp' hbs)
  have hd := computableInPolyTime_unaryToNat.comp' hdU
  have hd1 := ComputableInPolyTime.binary_add' hd (ComputableInPolyTime.const 1)
  have hclamp : ComputableInPolyTime (fun q : ℕ × ℕ => if q.2 < q.1 then q.2 else q.1 + 2)
      (encPair encNat encNat) encNat :=
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encNat encNat)
        (ComputableInPolyTime.fst encNat encNat))
      (ComputableInPolyTime.snd encNat encNat)
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.fst encNat encNat)
        (ComputableInPolyTime.const 2))).of_enc_eq fun _ => congrArg encNat (by simp)
  have hclamped := computableInPolyTime_boolFormula_mapWith
    (computableInPolyTime_liraAtom_rename (ren := fun d v => if v < d then v else d + 2) hclamp)
    hd hbody
  have hmkVar : ∀ {f : CNF ℕ → ℕ}, ComputableInPolyTime f encCNF encNat →
      ComputableInPolyTime (fun ψ => LIRATerm.var (f ψ)) encCNF encLIRATerm := by
    intro f hf
    have htok : ComputableInPolyTime (fun ψ => (Sum.inr (Sum.inl (f ψ)) : LIRATok))
        encCNF encLIRATok :=
      (ComputableInPolyTime.sumInr encIntBin (encSum encNat (encFinEnum (Fin 3)))).comp'
        ((ComputableInPolyTime.sumInl encNat (encFinEnum (Fin 3))).comp' hf)
    exact ((ComputableInPolyTime.cons encLIRATok).comp'
      (ComputableInPolyTime.prod htok (ComputableInPolyTime.const []))).of_enc_eq fun _ => rfl
  have heqRaw : ComputableInPolyTime
      (fun ψ : CNF ℕ => LIRAAtom.eq
        (.var ((cnfToExLIRA ψ).freeSorts.length + (cnfToExLIRA ψ).boundSorts.length))
        (.var ((cnfToExLIRA ψ).freeSorts.length + (cnfToExLIRA ψ).boundSorts.length + 1)))
      encCNF encLIRAAtom :=
    ((ComputableInPolyTime.sumInr (encPair encLIRATerm encLIRATerm)
      (encPair encLIRATerm encLIRATerm)).comp'
        (ComputableInPolyTime.prod (hmkVar hd) (hmkVar hd1))).of_enc_eq fun _ => rfl
  have heqAtom := computableInPolyTime_boolFormula_atom heqRaw
  have hfull := computableInPolyTime_boolFormula_or
    (computableInPolyTime_boolFormula_not hclamped) heqAtom
  exact (ComputableInPolyTime.prod hsorts hfull).of_enc_eq fun _ => rfl

/-! ### Part 6: Headline Theorems (**Corollary `corollary-mon-dec`**) -/

/-- **Corollary `corollary-mon-dec` (LIA)** (`main.tex:1822-1824`):
Deciding monadic decomposability of quantifier-free LIA formulas is `coNP`-complete. -/
theorem monadicDecompLIA_coNPComplete : coNPComplete encQFLinFormula MonadicDecompLIA := by
  refine ⟨monadicDecompLIA_mem_coNP, ?_⟩
  have hred : PolyTimeReducible encCNF encQFLinFormula SAT MonadicDecompLIAᶜ :=
    ⟨satToQFLinMonadic, computableInPolyTime_satToQFLinMonadic, fun ψ => by
      change ψ ∈ SAT ↔ ¬IsMonadicDecomposableLIA (satToQFLinMonadic ψ)
      rw [satToQFLinMonadic, exLinToQFLinMonadic_not_monadic_lia_iff, cnfToExLin_sat_iff]⟩
  have hhard : NPHard encQFLinFormula MonadicDecompLIAᶜ := CookLevin.SAT_npHard.trans hred
  simpa [compl_compl] using hhard.compl

/-- **Corollary `corollary-mon-dec` (LRA)** (`main.tex:1822-1824`):
Deciding monadic decomposability of quantifier-free LRA formulas is `coNP`-complete. -/
theorem monadicDecompLRA_coNPComplete : coNPComplete encQFLinFormula MonadicDecompLRA := by
  refine ⟨monadicDecompLRA_mem_coNP, ?_⟩
  have hred : PolyTimeReducible encCNF encQFLinFormula SAT MonadicDecompLRAᶜ :=
    ⟨satToQFLinMonadic, computableInPolyTime_satToQFLinMonadic, fun ψ => by
      change ψ ∈ SAT ↔ ¬IsMonadicDecomposableLRA (satToQFLinMonadic ψ)
      rw [satToQFLinMonadic, exLinToQFLinMonadic_not_monadic_lra_iff, cnfToExLin_sat_iff]⟩
  have hhard : NPHard encQFLinFormula MonadicDecompLRAᶜ := CookLevin.SAT_npHard.trans hred
  simpa [compl_compl] using hhard.compl

/-- **Corollary `corollary-mon-dec` (LIRA)** (`main.tex:1822-1824`):
Deciding monadic decomposability of quantifier-free LIRA formulas is `coNP`-complete. -/
theorem monadicDecompLIRA_coNPComplete : coNPComplete encQFLIRAFormula MonadicDecompLIRA := by
  refine ⟨monadicDecompLIRA_mem_coNP, ?_⟩
  have hred : PolyTimeReducible encCNF encQFLIRAFormula SAT MonadicDecompLIRAᶜ :=
    ⟨satToQFLIRAMonadic, computableInPolyTime_satToQFLIRAMonadic, fun ψ => by
      change ψ ∈ SAT ↔ ¬IsMonadicDecomposableLIRA (satToQFLIRAMonadic ψ)
      rw [satToQFLIRAMonadic, exLIRAToQFLIRAMonadic_not_monadic_iff, cnfToExLIRA_sat_iff]⟩
  have hhard : NPHard encQFLIRAFormula MonadicDecompLIRAᶜ := CookLevin.SAT_npHard.trans hred
  simpa [compl_compl] using hhard.compl

end Papers.arxiv_2311_04031
