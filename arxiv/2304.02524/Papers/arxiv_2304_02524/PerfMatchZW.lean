module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
public import Papers.arxiv_2304_02524.TwoSAT

import CslibFrontier.Computability.Complexity.AcceptCount
import CslibFrontier.Computability.Complexity.FineGrained.CountingEncodings
import CslibFrontier.Computability.Complexity.Problems.Graph.CountingCNF
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq

/-!
# Appendix C: `#PERFECT-MATCHINGS`, `#XSAT`, and the ZW-Calculus

This module formalizes Appendix C (, `qpl_paper.tex:712–811`) of Laakkonen,
Meichanetzidis, and van de Wetering (`arXiv:2304.02524`):

1. **Definitions 5 & 6 (`#XSAT`, `#1-in-3SAT`, `#PERFECT-MATCHINGS` / `PerfMatch`)** and ZW-calculus
   spider fusion (`zw_w_spider_fusion`, `zw_z_spider_fusion`) and modular `Z_2` gadget identity
   (`zw_z2_mod_gadget_eq`).
2. **Lemma 14 (, `xsat_sharpPComplete`)**: `#XSAT` and `#1-in-3SAT` are
   `#P`-complete via a parsimonious polynomial-time reduction from `#2SAT`.
3. **Theorem 8 (, `perfMatch_sharpPComplete`)**: `PerfMatch` on
   `Cslib.Complexity.Graph` is `#P`-complete (both `SharpPMetricComplete` and
   `CountingTuringComplete`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Definitions 5 & 6 and ZW-Calculus Spider Fusion -/

/-- Exact-one Boolean evaluation of a clause `c`: `true` iff Hamming weight of satisfied literals is
`1` (`Definition 5`, `qpl_paper.tex:717–723`). -/
@[expose]
def evalExactOneClause (σ : ℕ → Bool) (c : Clause ℕ) : Bool :=
  (c.filter fun l ↦ σ l.1 == l.2).length == 1

/-- Exact-one Boolean evaluation of a `DeclaredCNF` on `x : Fin φ.numVars → Bool`. -/
@[expose]
def evalDeclaredXSAT (φ : DeclaredCNF) (x : Fin φ.numVars → Bool) : Bool :=
  φ.formula.all fun c ↦
    evalExactOneClause (fun v ↦ if h : v < φ.numVars then x ⟨v, h⟩ else false) c

/-- **Definition 5 (`#XSAT`, `qpl_paper.tex:717–723`)**: number of assignments `x ∈ 𝔹^n` under which
every clause of `φ` has exact Hamming weight `1` (`0` if `φ` is ill-formed). -/
@[expose]
def SharpDeclaredXSAT (φ : DeclaredCNF) : ℕ :=
  if φ.wellFormed then
    (Finset.univ.filter fun x : Fin φ.numVars → Bool ↦ evalDeclaredXSAT φ x = true).card
  else 0

/-- Domain of `1-in-3SAT` instances (`k_i = 3` for all clauses `i`, `Definition 5`). -/
@[expose]
def oneInThreeSATSet : Set DeclaredCNF :=
  {φ | φ.WellFormed ∧ ∀ c ∈ φ.formula, c.length = 3}

/-- **`#1-in-3SAT`** (`Definition 5` restricted to `oneInThreeSATSet`). -/
@[expose]
def SharpOneInThreeSAT (φ : {φ : DeclaredCNF // φ ∈ oneInThreeSATSet}) : ℕ :=
  SharpDeclaredXSAT φ.1

/-- **Definition 6 (`#PERFECT-MATCHINGS`, `qpl_paper.tex:725–727`)**: number of perfect matchings
`PerfMatch(G)` of an undirected simple graph `G` (`Cslib.Complexity.Graph`). -/
@[expose]
noncomputable def PerfMatch (G : Graph) : ℕ :=
  Nat.card {M : G.induced.Subgraph // M.IsPerfectMatching}

/-- **ZW-Calculus W-Spider Fusion (`\tikzfig{reductions/perfmatch-zwfusion}`,
`qpl_paper.tex:735`)**: contracting an `(m + 1)`-legged W-spider and an `(n + 1)`-legged W-spider
across a `2`-legged W-spider yields an `(m + n)`-legged W-spider. -/
theorem zw_w_spider_fusion (m n : ℕ) (x : Fin m → Bool) (y : Fin n → Bool) :
    (∑ u : Bool, ∑ v : Bool,
      wSpiderTensor (m + 1) (Fin.snoc (α := fun _ ↦ Bool) x u) * wSpiderTensor 2 ![u, v] *
        wSpiderTensor (n + 1) (Fin.cons v y)) =
      wSpiderTensor (m + n) (Fin.append x y) := by
  have hcard_snoc : ∀ u : Bool,
      (Finset.univ.filter fun i : Fin (m + 1) ↦
        Fin.snoc (α := fun _ ↦ Bool) x u i = true).card =
        (Finset.univ.filter fun i : Fin m ↦ x i = true).card + (if u = true then 1 else 0) := by
    intro u
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp
  have hcard_cons : ∀ v : Bool,
      (Finset.univ.filter fun j : Fin (n + 1) ↦
        Fin.cons (α := fun _ ↦ Bool) v y j = true).card =
        (if v = true then 1 else 0) + (Finset.univ.filter fun j : Fin n ↦ y j = true).card := by
    intro v
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp
  have hcard_app :
      (Finset.univ.filter fun k : Fin (m + n) ↦ Fin.append x y k = true).card =
        (Finset.univ.filter fun i : Fin m ↦ x i = true).card +
          (Finset.univ.filter fun j : Fin n ↦ y j = true).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [wSpiderTensor_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [wSpiderTensor_eq_ite, hcard_snoc, hcard_cons, hcard_app]
  set a := (Finset.univ.filter fun i : Fin m ↦ x i = true).card
  set b := (Finset.univ.filter fun j : Fin n ↦ y j = true).card
  rcases a with _ | _ | a <;> rcases b with _ | _ | b
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp; omega

/-- **ZW-Calculus Z-Spider Fusion (`\tikzfig{reductions/perfmatch-zwfusion}`,
`qpl_paper.tex:735`)**: contracting an `(m + 1)`-legged ZW Z-spider and an `(n + 1)`-legged ZW
Z-spider across a `2`-legged ZW Z-spider yields an `(m + n)`-legged ZW Z-spider. -/
theorem zw_z_spider_fusion (m n : ℕ) (x : Fin m → Bool) (y : Fin n → Bool) :
    (∑ u : Bool, ∑ v : Bool,
      zwZSpiderTensor (m + 1) (Fin.snoc (α := fun _ ↦ Bool) x u) * zwZSpiderTensor 2 ![u, v] *
        zwZSpiderTensor (n + 1) (Fin.cons v y)) =
      zwZSpiderTensor (m + n) (Fin.append x y) := by
  have hsnoc : ∀ (u b : Bool),
      (∀ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ Bool) x u i = b) ↔
        (∀ i : Fin m, x i = b) ∧ u = b := fun u b ↦ by
    rw [Fin.forall_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, and_comm]
  have hcons : ∀ (v b : Bool),
      (∀ j : Fin (n + 1), Fin.cons (α := fun _ ↦ Bool) v y j = b) ↔
        v = b ∧ (∀ j : Fin n, y j = b) := fun v b ↦ by
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have happ : ∀ b : Bool,
      (∀ k : Fin (m + n), Fin.append x y k = b) ↔
        (∀ i : Fin m, x i = b) ∧ (∀ j : Fin n, y j = b) := fun b ↦ by
    constructor
    · intro h
      exact ⟨fun i ↦ by simpa [Fin.append_left] using h (Fin.castAdd n i),
             fun j ↦ by simpa [Fin.append_right] using h (Fin.natAdd m j)⟩
    · rintro ⟨hx, hy⟩ k
      refine Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hx i)
        (fun j ↦ by simpa [Fin.append_right] using hy j) k
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [zwZSpiderTensor_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [zwZSpiderTensor_eq_ite, hsnoc, hcons, happ]
  rcases m with _ | m <;> rcases n with _ | n
  · simp
  · by_cases hy0 : ∀ j : Fin (n + 1), y j = false <;>
      by_cases hy1 : ∀ j : Fin (n + 1), y j = true
    · exact False.elim (Bool.false_ne_true ((hy0 0).symm.trans (hy1 0)))
    · simp [hy0]
    · simp [hy1]
    · simp [hy0, hy1]
  · by_cases hx0 : ∀ i : Fin (m + 1), x i = false <;>
      by_cases hx1 : ∀ i : Fin (m + 1), x i = true
    · exact False.elim (Bool.false_ne_true ((hx0 0).symm.trans (hx1 0)))
    · simp [hx0]
    · simp [hx1]
    · simp [hx0, hx1]
  · by_cases hx0 : ∀ i : Fin (m + 1), x i = false <;>
      by_cases hx1 : ∀ i : Fin (m + 1), x i = true
    · exact False.elim (Bool.false_ne_true ((hx0 0).symm.trans (hx1 0)))
    · by_cases hy0 : ∀ j : Fin (n + 1), y j = false <;>
        by_cases hy1 : ∀ j : Fin (n + 1), y j = true
      · exact False.elim (Bool.false_ne_true ((hy0 0).symm.trans (hy1 0)))
      · simp [hx0, hy0]
      · simp [hx0, hy1]
      · simp [hx0, hy0, hy1]
    · by_cases hy0 : ∀ j : Fin (n + 1), y j = false <;>
        by_cases hy1 : ∀ j : Fin (n + 1), y j = true
      · exact False.elim (Bool.false_ne_true ((hy0 0).symm.trans (hy1 0)))
      · simp [hx1, hy0]
      · simp [hx1, hy1]
      · simp [hx1, hy0, hy1]
    · by_cases hy0 : ∀ j : Fin (n + 1), y j = false <;>
        by_cases hy1 : ∀ j : Fin (n + 1), y j = true
      · exact False.elim (Bool.false_ne_true ((hy0 0).symm.trans (hy1 0)))
      · simp [hx0, hx1, hy0]
      · simp [hx0, hx1, hy1]
      · simp [hx0, hx1, hy0, hy1]

/-- **Modular `Z_2`-Spider Elimination (`qpl_paper.tex:788`, `\eqref{perfmatch-zident}`)**: `t`
copies in series of the `diag(1, 2)` W-spider gadget equal `diag(1, 2^t)`, which is congruent modulo
`2^t + 1` to the `2`-legged ZW Z-spider `diag(1, -1)`. -/
theorem zw_z2_mod_gadget_eq (t : ℕ) (x y : Bool) :
    (if x = y then (if x then (2 : ℤ) ^ t else 1) else 0) ≡
      (if x = y then (if x then (-1 : ℤ) else 1) else 0) [ZMOD ((2 : ℤ) ^ t + 1)] := by
  cases x <;> cases y <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · rfl
  · rfl
  · rfl
  · rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩

/-! ### 2. Lemma 14: `#XSAT` and `#1-in-3SAT` are `#P`-Complete -/

private def declaredXSATVerifier (p : DeclaredCNF × List Bool) : Bool :=
  p.1.wellFormed &&
    (p.1.formula.all fun c ↦
      (c.filter fun l ↦ p.2.getD l.1 false == l.2).length == 1)

private lemma acceptCount_declaredXSATVerifier (φ : DeclaredCNF) :
    acceptCount declaredXSATVerifier φ φ.numVars = SharpDeclaredXSAT φ := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    simp only [SharpDeclaredXSAT, hwft, ↓reduceIte, acceptCount]
    congr 1; ext x
    have hcongr : declaredXSATVerifier (φ, List.ofFn x) = evalDeclaredXSAT φ x := by
      simp only [declaredXSATVerifier, evalDeclaredXSAT, hwft, Bool.true_and, evalExactOneClause]
      by_cases hall : (φ.formula.all fun c ↦
          (c.filter fun l ↦ (List.ofFn x).getD l.1 false == l.2).length == 1) = true
      · have hrhs : (φ.formula.all fun c ↦
            (c.filter fun l ↦
              (if h : l.1 < φ.numVars then x ⟨l.1, h⟩ else false) == l.2).length == 1) = true := by
          rw [List.all_eq_true] at hall ⊢
          intro c hc
          have hfilt : (c.filter fun l ↦
              (if h : l.1 < φ.numVars then x ⟨l.1, h⟩ else false) == l.2) =
              (c.filter fun l ↦ (List.ofFn x).getD l.1 false == l.2) := by
            refine List.filter_congr fun l hl ↦ ?_
            have hlt : l.1 < φ.numVars := hwf l.1 (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)
            rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
            simp [hlt]
          rw [hfilt]
          exact hall c hc
        rw [hall, hrhs]
      · have hf1 := Bool.eq_false_iff.mpr hall
        have hf2 : (φ.formula.all fun c ↦
            (c.filter fun l ↦
              (if h : l.1 < φ.numVars then x ⟨l.1, h⟩ else false) == l.2).length == 1) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hrhs
          apply hall
          rw [List.all_eq_true] at hrhs ⊢
          intro c hc
          have hfilt : (c.filter fun l ↦ (List.ofFn x).getD l.1 false == l.2) =
              (c.filter fun l ↦
                (if h : l.1 < φ.numVars then x ⟨l.1, h⟩ else false) == l.2) := by
            refine List.filter_congr fun l hl ↦ ?_
            have hlt : l.1 < φ.numVars := hwf l.1 (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)
            rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
            simp [hlt]
          rw [hfilt]
          exact hrhs c hc
        rw [hf1, hf2]
    simp [hcongr]
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    rw [acceptCount_eq_zero_iff.mpr (fun _ ↦ by simp [declaredXSATVerifier, hwff])]
    simp [SharpDeclaredXSAT, hwff]

/-- `#XSAT` belongs to `#P`. -/
theorem SharpDeclaredXSAT_mem_SharpP :
    SharpDeclaredXSAT ∈ SharpP encUnaryDeclaredCNF := by
  have hV : ComputableInPolyTime declaredXSATVerifier
      (encPair encUnaryDeclaredCNF encBits) encBool := by
    let litTest : List Bool × Literal ℕ → Bool :=
      fun q ↦ q.1.getD (min q.1.length q.2.1) false == q.2.2
    have hbits : ComputableInPolyTime (fun q : List Bool × Literal ℕ ↦ q.1)
        (encPair encBits (encPair encNat encBool)) encBits :=
      ComputableInPolyTime.fst _ _
    have hlen : ComputableInPolyTime (fun q : List Bool × Literal ℕ ↦ q.1.length)
        (encPair encBits (encPair encNat encBool)) encUnary :=
      ComputableInPolyTime.length_bits_comp hbits
    have hvar : ComputableInPolyTime (fun q : List Bool × Literal ℕ ↦ q.2.1)
        (encPair encBits (encPair encNat encBool)) encNat :=
      (ComputableInPolyTime.fst encNat encBool).comp (ComputableInPolyTime.snd _ _)
    have hmin : ComputableInPolyTime (fun q : List Bool × Literal ℕ ↦ min q.1.length q.2.1)
        (encPair encBits (encPair encNat encBool)) encUnary :=
      ComputableInPolyTime.binary_min_unary' hlen hvar
    have hget : ComputableInPolyTime
        (fun q : List Bool × Literal ℕ ↦ q.1.getD (min q.1.length q.2.1) false)
        (encPair encBits (encPair encNat encBool)) encBool :=
      ComputableInPolyTime.bitsGetDWithInput hbits hmin false
    have hpol : ComputableInPolyTime (fun q : List Bool × Literal ℕ ↦ q.2.2)
        (encPair encBits (encPair encNat encBool)) encBool :=
      (ComputableInPolyTime.snd encNat encBool).comp (ComputableInPolyTime.snd _ _)
    have hlit : ComputableInPolyTime litTest
        (encPair encBits (encPair encNat encBool)) encBool :=
      (ComputableInPolyTime.of_finite (fun r : Bool × Bool ↦ r.1 == r.2)).comp (hget.prod hpol)
    have hfilt : ComputableInPolyTime
        (fun r : List Bool × Clause ℕ ↦ r.2.filter fun l ↦ litTest (r.1, l))
        (encPair encBits (encList (encPair encNat encBool)))
        (encList (encPair encNat encBool)) :=
      (ComputableInPolyTime.filterWithInput (ComputableInPolyTime.snd _ _)
        (hlit.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ ↦ rfl
    have hflenB : ComputableInPolyTime
        (fun r : List Bool × Clause ℕ ↦ (r.2.filter fun l ↦ litTest (r.1, l)).length)
        (encPair encBits (encList (encPair encNat encBool))) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list (encPair encNat encBool)).comp hfilt)
    have heq1 : ComputableInPolyTime (fun n : ℕ ↦ n == 1) encNat encBool := by
      have hlt2 := ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
        (ComputableInPolyTime.const 2)
      have hlt1 := ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
        (ComputableInPolyTime.const 1)
      exact ((ComputableInPolyTime.of_finite (fun q : Bool × Bool ↦ q.1 && !q.2)).comp
        (hlt2.prod hlt1)).of_enc_eq fun n ↦ by rcases n with _ | _ | k <;> rfl
    have hclause : ComputableInPolyTime
        (fun r : List Bool × Clause ℕ ↦ (r.2.filter fun l ↦ litTest (r.1, l)).length == 1)
        (encPair encBits (encList (encPair encNat encBool))) encBool :=
      heq1.comp hflenB
    have hform : ComputableInPolyTime (fun p : DeclaredCNF × List Bool ↦ p.1.formula)
        (encPair encUnaryDeclaredCNF encBits) (encList (encList (encPair encNat encBool))) :=
      (computableInPolyTime_declaredFormula.comp (ComputableInPolyTime.fst _ _)).of_enc_eq
        fun _ ↦ rfl
    have hall : ComputableInPolyTime
        (fun p : DeclaredCNF × List Bool ↦
          p.1.formula.all fun c ↦ (c.filter fun l ↦ litTest (p.2, l)).length == 1)
        (encPair encUnaryDeclaredCNF encBits) encBool :=
      ComputableInPolyTime.allWithEncoding hclause (ComputableInPolyTime.snd _ _) hform
    have hwf : ComputableInPolyTime (fun p : DeclaredCNF × List Bool ↦ p.1.wellFormed)
        (encPair encUnaryDeclaredCNF encBits) encBool :=
      computableInPolyTime_declaredWellFormed.comp (ComputableInPolyTime.fst _ _)
    refine ((ComputableInPolyTime.of_finite (encOut := encBool)
      (fun r : Bool × Bool ↦ r.1 && r.2)).comp (hwf.prod hall)).of_enc_eq fun ⟨φ, w⟩ ↦ ?_
    have hget_min : ∀ v : ℕ, w.getD (min w.length v) false = w.getD v false := fun v ↦ by
      rcases le_total v w.length with hle | hle
      · rw [min_eq_right hle]
      · rw [min_eq_left hle, List.getD_eq_default w false le_rfl,
          List.getD_eq_default w false hle]
    congr 1
    dsimp [declaredXSATVerifier, litTest]
    simp_rw [hget_min]
  have hm := mem_SharpP_of_polyTime_length (enc := encUnaryDeclaredCNF) hV
    computableInPolyTime_declaredNumVars
  convert hm using 1
  ext φ
  exact (acceptCount_declaredXSATVerifier φ).symm

/-- `#1-in-3SAT` belongs to `#P`. -/
theorem SharpOneInThreeSAT_mem_SharpP :
    SharpOneInThreeSAT ∈ SharpP (encRestricted oneInThreeSATSet) :=
  SharpP.comp_mem SharpDeclaredXSAT_mem_SharpP (ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl)

/-- Unsatisfiable `1-in-3SAT` gadget `⟨3, [[x₀, x₀, x₀], [¬x₀, ¬x₀, ¬x₀]]⟩` with `0` exact-one
models. -/
def unsatOneInThreeCNF : DeclaredCNF :=
  ⟨3, [[(0, true), (0, true), (0, true)], [(0, false), (0, false), (0, false)]]⟩

private lemma unsatOneInThreeCNF_mem : unsatOneInThreeCNF ∈ oneInThreeSATSet := by
  refine ⟨fun v hv ↦ ?_, fun c hc ↦ ?_⟩
  · dsimp only [unsatOneInThreeCNF] at hv ⊢
    rcases CNF.mem_vars.mp hv with ⟨c, hc, b, hb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> (simp at hb; omega)
  · simp only [unsatOneInThreeCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl

private lemma SharpDeclaredXSAT_unsatOneInThreeCNF :
    SharpDeclaredXSAT unsatOneInThreeCNF = 0 := by
  have hwf := unsatOneInThreeCNF_mem.1
  simp only [SharpDeclaredXSAT, unsatOneInThreeCNF.wellFormed_eq_true_iff.mpr hwf, ↓reduceIte,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left]
  intro x hx
  dsimp only [unsatOneInThreeCNF] at x hx
  simp only [evalDeclaredXSAT, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, evalExactOneClause, List.filter_cons, List.filter_nil] at hx
  cases hx0 : x 0 <;> simp [hx0] at hx

/-- Parsimonious compiler `twoSATToOneInThreeSAT` (`Lemma 14`, `qpl_paper.tex:748–751`): translates
any `2-SAT` instance `φ` into an exact width-`3` `#1-in-3SAT` instance using a `3`-variable pin
gadget `(p₀, p₁, p₂) = (false, false, true)` and one slack variable `(¬l₀, ¬l₁, s_q)` per `2`-clause
`(l₀ ∨ l₁)`. -/
def twoSATToOneInThreeSAT (φ : DeclaredCNF) : DeclaredCNF :=
  if φ.wellFormed && (φ.formula.all fun c ↦ decide (c.length ≤ 2)) then
    let Cs := normCNF φ.numVars φ.formula
    if Cs.any fun c ↦ c.isEmpty then
      unsatOneInThreeCNF
    else
      let n := φ.numVars
      let ones := Cs.filter fun c ↦ c.length == 1
      let twos := Cs.filter fun c ↦ c.length == 2
      let pinClauses : CNF ℕ :=
        [[(n, true), (n + 1, true), (n + 2, true)],
         [(n, false), (n + 1, true), (n + 2, false)],
         [(n, true), (n + 1, false), (n + 2, false)]]
      let oneClauses : CNF ℕ :=
        ones.map fun c ↦ [c.getD 0 (0, true), (n, true), (n + 1, true)]
      let twoClauses : CNF ℕ :=
        (List.range twos.length).map fun q ↦
          let c := twos.getD q []
          let l₀ := c.getD 0 (0, true)
          let l₁ := c.getD 1 (0, true)
          [(l₀.1, !l₀.2), (l₁.1, !l₁.2), (n + 3 + q, true)]
      ⟨n + 3 + twos.length, pinClauses ++ oneClauses ++ twoClauses⟩
  else
    unsatOneInThreeCNF

theorem twoSATToOneInThreeSAT_mem (φ : DeclaredCNF) :
    twoSATToOneInThreeSAT φ ∈ oneInThreeSATSet := by
  dsimp only [twoSATToOneInThreeSAT]
  split_ifs with hcond hemp
  · exact unsatOneInThreeCNF_mem
  · simp only [Bool.and_eq_true] at hcond
    have hwf := φ.wellFormed_eq_true_iff.mp hcond.1
    set Cs := normCNF φ.numVars φ.formula
    set n := φ.numVars
    set ones := Cs.filter fun c ↦ c.length == 1
    set twos := Cs.filter fun c ↦ c.length == 2
    have hCs_var : ∀ c ∈ Cs, ∀ l ∈ c, l.1 < n := fun c hc l hl ↦
      Finset.mem_range.mp (vars_normCNF_subset n φ.formula
        (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)))
    refine ⟨fun v hv ↦ ?_, fun c hc ↦ ?_⟩
    · dsimp only at hv ⊢
      obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
      simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hc
      rcases hc with (rfl | rfl | rfl) | ⟨c₁, hc₁, rfl⟩ | ⟨q, hq, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      · obtain ⟨hc_mem, hlen1⟩ := List.mem_filter.mp hc₁
        have hlen1' : c₁.length = 1 := by simpa using hlen1
        have h0 : 0 < c₁.length := by omega
        rw [List.getD_eq_getElem _ _ h0] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with h | h | h
        · have hv0 : (c₁[0]'h0).1 < n := hCs_var c₁ hc_mem _ (List.getElem_mem h0)
          have hveq : v = (c₁[0]'h0).1 := congrArg Prod.fst h
          omega
        · have hveq : v = n := congrArg Prod.fst h; omega
        · have hveq : v = n + 1 := congrArg Prod.fst h; omega
      · rw [List.getD_eq_getElem _ _ hq] at hb
        obtain ⟨hc_mem, hlen2⟩ := List.mem_filter.mp (List.getElem_mem hq : twos[q] ∈ twos)
        have hlen2' : (twos[q]).length = 2 := by simpa using hlen2
        rw [List.getD_eq_getElem _ _ (by omega : 0 < (twos[q]).length),
          List.getD_eq_getElem _ _ (by omega : 1 < (twos[q]).length)] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · have := hCs_var _ hc_mem _ (List.getElem_mem (by omega : 0 < (twos[q]).length)); omega
        · have := hCs_var _ hc_mem _ (List.getElem_mem (by omega : 1 < (twos[q]).length)); omega
        · omega
    · dsimp only at hc
      simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hc
      rcases hc with (rfl | rfl | rfl) | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · exact unsatOneInThreeCNF_mem

theorem computableInPolyTime_twoSATToOneInThreeSAT :
    ComputableInPolyTime twoSATToOneInThreeSAT encUnaryDeclaredCNF encUnaryDeclaredCNF := by
  let CsOf (φ : DeclaredCNF) : CNF ℕ := normCNF φ.numVars φ.formula
  let onesOf (φ : DeclaredCNF) : CNF ℕ := (CsOf φ).filter fun c ↦ c.length == 1
  let twosOf (φ : DeclaredCNF) : CNF ℕ := (CsOf φ).filter fun c ↦ c.length == 2
  have hCs : ComputableInPolyTime CsOf encUnaryDeclaredCNF encCNF :=
    computableInPolyTime_normCNF
  have hn : ComputableInPolyTime DeclaredCNF.numVars encUnaryDeclaredCNF encUnary :=
    computableInPolyTime_declaredNumVars
  have hnB : ComputableInPolyTime DeclaredCNF.numVars encUnaryDeclaredCNF encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  have hclLen : ComputableInPolyTime (fun c : Clause ℕ ↦ c.length) (encClause encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.length_list (encPair encNat encBool))
  have heq0 : ComputableInPolyTime (fun n : ℕ ↦ n == 0) encNat encBool :=
    (ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 1)).of_enc_eq fun n ↦ by rcases n with _ | k <;> rfl
  have heq1 : ComputableInPolyTime (fun n : ℕ ↦ n == 1) encNat encBool := by
    have hlt2 := ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 2)
    have hlt1 := ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 1)
    exact ((ComputableInPolyTime.of_finite (fun q : Bool × Bool ↦ q.1 && !q.2)).comp
      (hlt2.prod hlt1)).of_enc_eq fun n ↦ by rcases n with _ | _ | k <;> rfl
  have heq2 : ComputableInPolyTime (fun n : ℕ ↦ n == 2) encNat encBool := by
    have hlt3 := ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 3)
    have hlt2 := ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 2)
    exact ((ComputableInPolyTime.of_finite (fun q : Bool × Bool ↦ q.1 && !q.2)).comp
      (hlt3.prod hlt2)).of_enc_eq fun n ↦ by rcases n with _ | _ | _ | k <;> rfl
  have hall2 : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ φ.formula.all fun c ↦ decide (c.length ≤ 2))
      encUnaryDeclaredCNF encBool := by
    have hgt2 : ComputableInPolyTime (fun c : Clause ℕ ↦ !(decide (c.length ≤ 2)))
        (encClause encNat) encBool := by
      have hl := ComputableInPolyTime.length_list (encPair encNat encBool)
      fun_prop
    have hbad : ComputableInPolyTime
        (fun φ : DeclaredCNF ↦ φ.formula.filter fun c ↦ !(decide (c.length ≤ 2)))
        encUnaryDeclaredCNF encCNF :=
      ComputableInPolyTime.filterWithInput computableInPolyTime_declaredFormula
        (hgt2.comp (ComputableInPolyTime.snd _ _))
    have hbadLen := ComputableInPolyTime.unary_to_binary.comp
      (CNF.computableInPolyTime_length hbad)
    refine (heq0.comp hbadLen).of_enc_eq fun φ ↦ ?_
    congr 1
    by_cases h : (φ.formula.all fun c ↦ decide (c.length ≤ 2)) = true
    · have hemp : (φ.formula.filter fun c ↦ !decide (c.length ≤ 2)) = [] :=
        List.filter_eq_nil_iff.mpr fun c hc ↦ by simp [List.all_eq_true.mp h c hc]
      simp [h, hemp]
    · have hnot : ¬∀ c ∈ φ.formula, decide (c.length ≤ 2) = true := mt List.all_eq_true.mpr h
      push Not at hnot
      obtain ⟨c, hc, hnc⟩ := hnot
      have hne : (φ.formula.filter fun c ↦ !decide (c.length ≤ 2)) ≠ [] :=
        List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc, by simp [Bool.eq_false_iff.mpr hnc]⟩)
      have hpos : 0 < (φ.formula.filter fun c ↦ !decide (c.length ≤ 2)).length :=
        List.length_pos_of_ne_nil hne
      simp [Bool.eq_false_iff.mpr h, Nat.ne_of_gt hpos]
  have hcond : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ φ.wellFormed && (φ.formula.all fun c ↦ decide (c.length ≤ 2)))
      encUnaryDeclaredCNF encBool :=
    (ComputableInPolyTime.of_finite (fun q : Bool × Bool ↦ q.1 && q.2)).comp
      (computableInPolyTime_declaredWellFormed.prod hall2)
  have hanyEmp : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (CsOf φ).any fun c ↦ c.isEmpty)
      encUnaryDeclaredCNF encBool := by
    have hise : ComputableInPolyTime (List.isEmpty : Clause ℕ → Bool)
        (encClause encNat) encBool :=
      (heq0.comp hclLen).of_enc_eq fun c ↦ by cases c <;> rfl
    have hfiltE : ComputableInPolyTime
        (fun φ : DeclaredCNF ↦ (CsOf φ).filter fun c ↦ c.isEmpty)
        encUnaryDeclaredCNF encCNF :=
      ComputableInPolyTime.filterWithInput hCs (hise.comp (ComputableInPolyTime.snd _ _))
    have hlenE := ComputableInPolyTime.unary_to_binary.comp
      (CNF.computableInPolyTime_length hfiltE)
    refine ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) Bool.not).comp
      (heq0.comp hlenE)).of_enc_eq fun φ ↦ ?_
    congr 1
    by_cases h : ((CsOf φ).any fun c ↦ c.isEmpty) = true
    · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
      have hpos : 0 < ((CsOf φ).filter fun c ↦ c.isEmpty).length :=
        List.length_pos_of_ne_nil (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc, he⟩))
      simp [h, Nat.ne_of_gt hpos]
    · have hemp : ((CsOf φ).filter fun c ↦ c.isEmpty) = [] :=
        List.filter_eq_nil_iff.mpr fun c hc he ↦ h (List.any_eq_true.mpr ⟨c, hc, he⟩)
      simp [Bool.eq_false_iff.mpr h, hemp]
  have hones : ComputableInPolyTime onesOf encUnaryDeclaredCNF (encList (encClause encNat)) :=
    (ComputableInPolyTime.filterWithInput hCs
      ((heq1.comp hclLen).comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ ↦ rfl
  have htwos : ComputableInPolyTime twosOf encUnaryDeclaredCNF (encList (encClause encNat)) :=
    (ComputableInPolyTime.filterWithInput hCs
      ((heq2.comp hclLen).comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ ↦ rfl
  have htwosLen : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (twosOf φ).length)
      encUnaryDeclaredCNF encUnary :=
    (ComputableInPolyTime.length_list (encClause encNat)).comp htwos
  have hN' : ComputableInPolyTime (fun φ : DeclaredCNF ↦ φ.numVars + 3 + (twosOf φ).length)
      encUnaryDeclaredCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 3)) htwosLen
  have hn1B : ComputableInPolyTime (fun φ : DeclaredCNF ↦ φ.numVars + 1)
      encUnaryDeclaredCNF encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))
  have hthreeLit : ComputableInPolyTime
      (fun t : Literal ℕ × (Literal ℕ × Literal ℕ) ↦ ([t.1, t.2.1, t.2.2] : Clause ℕ))
      (encPair (encPair encNat encBool)
        (encPair (encPair encNat encBool) (encPair encNat encBool))) (encClause encNat) := by
    fun_prop
  have hpin : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦
        ([[(φ.numVars, true), (φ.numVars + 1, true), (φ.numVars + 2, true)],
          [(φ.numVars, false), (φ.numVars + 1, true), (φ.numVars + 2, false)],
          [(φ.numVars, true), (φ.numVars + 1, false), (φ.numVars + 2, false)]] : CNF ℕ))
      encUnaryDeclaredCNF encCNF := by
    fun_prop
  have honeStep : ComputableInPolyTime
      (fun p : DeclaredCNF × Clause ℕ ↦
        ([p.2.getD 0 (0, true), (p.1.numVars, true), (p.1.numVars + 1, true)] : Clause ℕ))
      (encPair encUnaryDeclaredCNF (encClause encNat)) (encClause encNat) := by
    have hc := ComputableInPolyTime.snd encUnaryDeclaredCNF (encClause encNat)
    have hp := ComputableInPolyTime.fst encUnaryDeclaredCNF (encClause encNat)
    have hl0 := ComputableInPolyTime.listGetDWithInput hc
      (ComputableInPolyTime.const (encOut := encUnary) 0) ((0, true) : Literal ℕ)
    have hv1 := (hnB.comp hp).prod (ComputableInPolyTime.const (encOut := encBool) true)
    have hv2 := (hn1B.comp hp).prod (ComputableInPolyTime.const (encOut := encBool) true)
    exact (hthreeLit.comp (hl0.prod (hv1.prod hv2))).of_enc_eq fun _ ↦ rfl
  have honeCl : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦
        (onesOf φ).map fun c ↦ ([c.getD 0 (0, true), (φ.numVars, true), (φ.numVars + 1, true)] :
          Clause ℕ))
      encUnaryDeclaredCNF encCNF :=
    (ComputableInPolyTime.mapWithInput hones honeStep).of_enc_eq fun _ ↦ rfl
  have htwoStep : ComputableInPolyTime
      (fun p : DeclaredCNF × ℕ ↦
        let c := (twosOf p.1).getD p.2 []
        let l₀ := c.getD 0 (0, true)
        let l₁ := c.getD 1 (0, true)
        ([(l₀.1, !l₀.2), (l₁.1, !l₁.2), (p.1.numVars + 3 + p.2, true)] : Clause ℕ))
      (encPair encUnaryDeclaredCNF encUnary) (encClause encNat) := by
    have hp := ComputableInPolyTime.fst encUnaryDeclaredCNF encUnary
    have hq := ComputableInPolyTime.snd encUnaryDeclaredCNF encUnary
    have hc := ComputableInPolyTime.listGetDWithInput (htwos.comp hp) hq ([] : Clause ℕ)
    have hl0 := ComputableInPolyTime.listGetDWithInput hc
      (ComputableInPolyTime.const (encOut := encUnary) 0) ((0, true) : Literal ℕ)
    have hl1 := ComputableInPolyTime.listGetDWithInput hc
      (ComputableInPolyTime.const (encOut := encUnary) 1) ((0, true) : Literal ℕ)
    have hnegLit : ComputableInPolyTime (fun l : Literal ℕ ↦ ((l.1, !l.2) : Literal ℕ))
        (encPair encNat encBool) (encPair encNat encBool) := by fun_prop
    have hsqU := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (hn.comp hp) (ComputableInPolyTime.const 3)) hq
    have hsq := (ComputableInPolyTime.unary_to_binary.comp hsqU).prod
      (ComputableInPolyTime.const (encOut := encBool) true)
    exact (hthreeLit.comp ((hnegLit.comp hl0).prod ((hnegLit.comp hl1).prod hsq))).of_enc_eq
      fun _ ↦ rfl
  have htwoCl : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦
        (List.range (twosOf φ).length).map fun q ↦
          let c := (twosOf φ).getD q []
          let l₀ := c.getD 0 (0, true)
          let l₁ := c.getD 1 (0, true)
          ([(l₀.1, !l₀.2), (l₁.1, !l₁.2), (φ.numVars + 3 + q, true)] : Clause ℕ))
      encUnaryDeclaredCNF encCNF := by
    have hrng : ComputableInPolyTime (fun φ : DeclaredCNF ↦ List.range (twosOf φ).length)
        encUnaryDeclaredCNF (encList encUnary) := by fun_prop
    exact (ComputableInPolyTime.mapWithInput hrng htwoStep).of_enc_eq fun _ ↦ rfl
  have hc12 := (ComputableInPolyTime.listAppend (encClause encNat)).comp (hpin.prod honeCl)
  have hallCl := (ComputableInPolyTime.listAppend (encClause encNat)).comp (hc12.prod htwoCl)
  have hmain := computableInPolyTime_declaredCNFMk hN' hallCl
  have hinner := hanyEmp.ite
    (ComputableInPolyTime.const (encOut := encUnaryDeclaredCNF) unsatOneInThreeCNF) hmain
  exact hcond.ite hinner
    (ComputableInPolyTime.const (encOut := encUnaryDeclaredCNF) unsatOneInThreeCNF)

/-- `twoSATToOneInThreeSAT` is parsimonious on `IsKSAT 2` instances. -/
theorem SharpDeclaredXSAT_twoSATToOneInThreeSAT {φ : DeclaredCNF} (hφ : IsKSAT 2 φ) :
    SharpDeclaredXSAT (twoSATToOneInThreeSAT φ) = SharpDeclaredSAT φ := by
  have hwf := hφ.1
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
  have hall2 : (φ.formula.all fun c ↦ decide (c.length ≤ 2)) = true :=
    List.all_eq_true.mpr fun c hc ↦ decide_eq_true (hφ.2 c hc)
  have hcond : (φ.wellFormed && (φ.formula.all fun c ↦ decide (c.length ≤ 2))) = true := by
    simp [hwft, hall2]
  rw [SharpDeclaredSAT_of_wellFormed hwf]
  let Cs := normCNF φ.numVars φ.formula
  by_cases hemp : (Cs.any fun c ↦ c.isEmpty) = true
  · have hφ'_eq : twoSATToOneInThreeSAT φ = unsatOneInThreeCNF := by
      simp [twoSATToOneInThreeSAT, hcond, Cs, hemp]
    rw [hφ'_eq, SharpDeclaredXSAT_unsatOneInThreeCNF]
    obtain ⟨c, hc_mem, hc_emp⟩ := List.any_eq_true.mp hemp
    have hnil : c = [] := List.isEmpty_iff.mp hc_emp
    rw [modelCount_eq_card_satisfying]
    symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have hev := (eval_normCNF_eq hwf
      (fun v ↦ if h : v < φ.numVars then x ⟨v, h⟩ else false)).trans hx
    have hnil_ev := (CNF.eval_eq_true_iff _ _).mp hev [] (hnil ▸ hc_mem)
    simp at hnil_ev
  · have hempf : (Cs.any fun c ↦ c.isEmpty) = false := Bool.eq_false_iff.mpr hemp
    let n := φ.numVars
    let ones := Cs.filter fun c ↦ c.length == 1
    let twos := Cs.filter fun c ↦ c.length == 2
    let Q := twos.length
    have hCs_len : ∀ c ∈ Cs, c.length = 1 ∨ c.length = 2 := by
      intro c hc
      have hle : c.length ≤ 2 := (cleanDeclaredCNF_isKSAT hφ).2 c
        (by simp [cleanDeclaredCNF_of_wellFormed hwft, Cs, hc])
      have hne0 : c.length ≠ 0 := by
        intro h0
        have he : c.isEmpty = true := List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero h0)
        exact hemp (List.any_eq_true.mpr ⟨c, hc, he⟩)
      omega
    have hCs_var : ∀ c ∈ Cs, ∀ l ∈ c, l.1 < n := fun c hc l hl ↦
      Finset.mem_range.mp (vars_normCNF_subset n φ.formula
        (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)))
    have hwf' := (twoSATToOneInThreeSAT_mem φ).1
    let ψ_out : DeclaredCNF :=
      ⟨n + 3 + Q,
       [[(n, true), (n + 1, true), (n + 2, true)],
        [(n, false), (n + 1, true), (n + 2, false)],
        [(n, true), (n + 1, false), (n + 2, false)]] ++
       (ones.map fun c ↦ [c.getD 0 (0, true), (n, true), (n + 1, true)]) ++
       ((List.range Q).map fun q ↦
         let c := twos.getD q []
         let l₀ := c.getD 0 (0, true)
         let l₁ := c.getD 1 (0, true)
         [(l₀.1, !l₀.2), (l₁.1, !l₁.2), (n + 3 + q, true)])⟩
    have hφ'_eq : twoSATToOneInThreeSAT φ = ψ_out := by
      simp [twoSATToOneInThreeSAT, hcond, hempf, Cs, n, ones, twos, Q, ψ_out]
    simp only [SharpDeclaredXSAT, (twoSATToOneInThreeSAT φ).wellFormed_eq_true_iff.mpr hwf',
      ↓reduceIte]
    rw [hφ'_eq, modelCount_eq_card_satisfying]
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    let splitV : (Fin (n + 3 + Q) → Bool) ≃
        (Fin n → Bool) × (Bool × Bool × Bool) × (Fin Q → Bool) :=
      { toFun := fun τ ↦
          (fun i ↦ τ ⟨i.1, by omega⟩,
           (τ ⟨n, by omega⟩, τ ⟨n + 1, by omega⟩, τ ⟨n + 2, by omega⟩),
           fun q ↦ τ ⟨n + 3 + q.1, by omega⟩)
        invFun := fun ⟨x, ⟨p₀, p₁, p₂⟩, s⟩ z ↦
          if h : z.1 < n then x ⟨z.1, h⟩
          else if h1 : z.1 = n then p₀
          else if h2 : z.1 = n + 1 then p₁
          else if h3 : z.1 = n + 2 then p₂
          else s ⟨z.1 - (n + 3), by have hz := z.2; dsimp only [n, Q] at hz h h1 h2 h3 ⊢; omega⟩
        left_inv := fun τ ↦ by
          ext ⟨z, hz⟩
          by_cases h0 : z < n
          · simp [h0]
          · by_cases h1 : z = n
            · subst h1; simp
            · by_cases h2 : z = n + 1
              · subst h2; simp [show ¬(n + 1 < n) by omega]
              · by_cases h3 : z = n + 2
                · subst h3; simp [show ¬(n + 2 < n) by omega]
                · simp only [h0, h1, h2, h3, ↓reduceDIte]
                  congr 1; ext; dsimp; omega
        right_inv := fun ⟨x, ⟨p₀, p₁, p₂⟩, s⟩ ↦ by
          refine Prod.ext (by ext i; simp [i.2]) (Prod.ext ?_ ?_)
          · simp [show ¬(n + 1 < n) by omega, show ¬(n + 2 < n) by omega]
          · ext q
            simp only [show ¬(n + 3 + q.1 < n) by omega, show n + 3 + q.1 ≠ n by omega,
              show n + 3 + q.1 ≠ n + 1 by omega, show n + 3 + q.1 ≠ n + 2 by omega,
              ↓reduceDIte]
            congr 1; ext; dsimp; omega }
    let sOf (x : Fin n → Bool) (q : Fin Q) : Bool :=
      let c := twos[q.1]'q.2
      have hc_mem : c ∈ Cs := (List.mem_filter.mp (List.getElem_mem q.2)).1
      have hlen2 : c.length = 2 := by
        simpa using (List.mem_filter.mp (List.getElem_mem q.2)).2
      let l₀ := c[0]'(by omega)
      let l₁ := c[1]'(by omega)
      have hv₀ : l₀.1 < n := hCs_var c hc_mem l₀ (List.getElem_mem _)
      have hv₁ : l₁.1 < n := hCs_var c hc_mem l₁ (List.getElem_mem _)
      (x ⟨l₀.1, hv₀⟩ == l₀.2) && (x ⟨l₁.1, hv₁⟩ == l₁.2)
    have heval_char : ∀ (x : Fin n → Bool) (p₀ p₁ p₂ : Bool) (s : Fin Q → Bool),
        evalDeclaredXSAT ψ_out (splitV.symm (x, (p₀, p₁, p₂), s)) = true ↔
        (p₀ = false ∧ p₁ = false ∧ p₂ = true ∧ evalDeclaredCNF φ x = true ∧ s = sOf x) := by
      intro x p₀ p₁ p₂ s
      let τ := splitV.symm (x, (p₀, p₁, p₂), s)
      let τNat (v : ℕ) : Bool := if h : v < n + 3 + Q then τ ⟨v, h⟩ else false
      have hτ_x : ∀ (v : ℕ) (hv : v < n), τNat v = x ⟨v, hv⟩ := fun v hv ↦ by
        simp [τNat, τ, splitV, hv, show v < n + 3 + Q by omega]
      have hτ_p0 : τNat n = p₀ := by
        simp [τNat, τ, splitV, show n < n + 3 + Q by omega]
      have hτ_p1 : τNat (n + 1) = p₁ := by
        simp [τNat, τ, splitV, show n + 1 < n + 3 + Q by omega, show ¬(n + 1 < n) by omega]
      have hτ_p2 : τNat (n + 2) = p₂ := by
        simp [τNat, τ, splitV, show n + 2 < n + 3 + Q by omega, show ¬(n + 2 < n) by omega]
      have hτ_s : ∀ q : Fin Q, τNat (n + 3 + q.1) = s q := fun q ↦ by
        simp only [τNat, show n + 3 + q.1 < n + 3 + Q by omega, ↓reduceDIte]
        exact congrFun (congrArg Prod.snd (congrArg Prod.snd
          (splitV.right_inv (x, (p₀, p₁, p₂), s)))) q
      unfold evalDeclaredXSAT
      change (ψ_out.formula.all (evalExactOneClause τNat) = true) ↔ _
      dsimp only [ψ_out]
      simp only [List.append_assoc, List.all_append, Bool.and_eq_true]
      have hpin_iff :
          ([[(n, true), (n + 1, true), (n + 2, true)],
            [(n, false), (n + 1, true), (n + 2, false)],
            [(n, true), (n + 1, false), (n + 2, false)]].all (evalExactOneClause τNat) = true) ↔
          (p₀ = false ∧ p₁ = false ∧ p₂ = true) := by
        simp only [List.all_cons, List.all_nil, Bool.and_true, evalExactOneClause,
          List.filter_cons, List.filter_nil, hτ_p0, hτ_p1, hτ_p2]
        cases p₀ <;> cases p₁ <;> cases p₂ <;> simp
      rw [hpin_iff]
      constructor
      · rintro ⟨⟨rfl, rfl, rfl⟩, hones_ev, htwos_ev⟩
        refine ⟨rfl, rfl, rfl, ?_, ?_⟩
        · have hev_Cs : Cs.eval (fun v ↦ if h : v < n then x ⟨v, h⟩ else false) = true := by
            rw [CNF.eval_eq_true_iff]
            intro c hc
            rcases hCs_len c hc with h1 | h2
            · have hc1 : c ∈ ones := List.mem_filter.mpr ⟨hc, by simp [h1]⟩
              have hcl := List.all_eq_true.mp hones_ev _ (List.mem_map.mpr ⟨c, hc1, rfl⟩)
              rcases List.length_eq_one_iff.mp h1 with ⟨l₀, rfl⟩
              have hv₀ : l₀.1 < n := hCs_var [l₀] hc l₀ (List.mem_singleton_self _)
              simp only [evalExactOneClause, List.getD_cons_zero, List.filter_cons,
                List.filter_nil, hτ_x l₀.1 hv₀, hτ_p0, hτ_p1] at hcl
              simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
                dite_eq_left hv₀]
              cases hb : (x ⟨l₀.1, hv₀⟩ == l₀.2) <;> simp [hb] at hcl ⊢
            · have hc2 : c ∈ twos := List.mem_filter.mpr ⟨hc, by simp [h2]⟩
              obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hc2
              have hcl := List.all_eq_true.mp htwos_ev _
                (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)
              rw [List.getD_eq_getElem _ _ hq,
                List.getD_eq_getElem _ _ (by omega : 0 < (twos[q]).length),
                List.getD_eq_getElem _ _ (by omega : 1 < (twos[q]).length)] at hcl
              set l₀ := (twos[q])[0]'(by omega)
              set l₁ := (twos[q])[1]'(by omega)
              have hv₀ : l₀.1 < n := hCs_var _ hc l₀ (List.getElem_mem _)
              have hv₁ : l₁.1 < n := hCs_var _ hc l₁ (List.getElem_mem _)
              have hc_pair : twos[q] = [l₀, l₁] := by
                rcases htwos_q : twos[q] with _ | ⟨a, _ | ⟨b, _ | tl⟩⟩ <;>
                  simp [htwos_q] at h2
                simp [l₀, l₁, htwos_q]
              simp only [evalExactOneClause, List.filter_cons, List.filter_nil,
                hτ_x l₀.1 hv₀, hτ_x l₁.1 hv₁, hτ_s ⟨q, hq⟩] at hcl
              have hbeq0 : (x ⟨l₀.1, hv₀⟩ == !l₀.2) = !(x ⟨l₀.1, hv₀⟩ == l₀.2) := by
                cases x ⟨l₀.1, hv₀⟩ <;> cases l₀.2 <;> rfl
              have hbeq1 : (x ⟨l₁.1, hv₁⟩ == !l₁.2) = !(x ⟨l₁.1, hv₁⟩ == l₁.2) := by
                cases x ⟨l₁.1, hv₁⟩ <;> cases l₁.2 <;> rfl
              rw [hc_pair]
              simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
                dite_eq_left hv₀, dite_eq_left hv₁]
              cases hb0 : (x ⟨l₀.1, hv₀⟩ == l₀.2) <;>
                cases hb1 : (x ⟨l₁.1, hv₁⟩ == l₁.2) <;>
                cases hs : s ⟨q, hq⟩ <;>
                simp [hbeq0, hbeq1, hb0, hb1, hs] at hcl ⊢
          exact (eval_normCNF_eq hwf _).symm.trans hev_Cs
        · ext q
          have hcl := List.all_eq_true.mp htwos_ev _
            (List.mem_map.mpr ⟨q.1, List.mem_range.mpr q.2, rfl⟩)
          have hlen2 : (twos[q.1]).length = 2 := by
            simpa using (List.mem_filter.mp (List.getElem_mem q.2)).2
          have hc_mem : twos[q.1] ∈ Cs := (List.mem_filter.mp (List.getElem_mem q.2)).1
          rw [List.getD_eq_getElem _ _ q.2,
            List.getD_eq_getElem _ _ (by omega : 0 < (twos[q.1]).length),
            List.getD_eq_getElem _ _ (by omega : 1 < (twos[q.1]).length)] at hcl
          set l₀ := (twos[q.1])[0]'(by omega)
          set l₁ := (twos[q.1])[1]'(by omega)
          have hv₀ : l₀.1 < n := hCs_var _ hc_mem l₀ (List.getElem_mem _)
          have hv₁ : l₁.1 < n := hCs_var _ hc_mem l₁ (List.getElem_mem _)
          simp only [evalExactOneClause, List.filter_cons, List.filter_nil,
            hτ_x l₀.1 hv₀, hτ_x l₁.1 hv₁, hτ_s q] at hcl
          dsimp only [sOf]
          have hbeq0 : (x ⟨l₀.1, hv₀⟩ == !l₀.2) = !(x ⟨l₀.1, hv₀⟩ == l₀.2) := by
            cases x ⟨l₀.1, hv₀⟩ <;> cases l₀.2 <;> rfl
          have hbeq1 : (x ⟨l₁.1, hv₁⟩ == !l₁.2) = !(x ⟨l₁.1, hv₁⟩ == l₁.2) := by
            cases x ⟨l₁.1, hv₁⟩ <;> cases l₁.2 <;> rfl
          cases hb0 : (x ⟨l₀.1, hv₀⟩ == l₀.2) <;>
            cases hb1 : (x ⟨l₁.1, hv₁⟩ == l₁.2) <;>
            cases hs : s q <;>
            simp [hbeq0, hbeq1, hb0, hb1, hs] at hcl ⊢
      · rintro ⟨rfl, rfl, rfl, hx_sat, rfl⟩
        have hev_Cs : Cs.eval (fun v ↦ if h : v < n then x ⟨v, h⟩ else false) = true :=
          (eval_normCNF_eq hwf _).trans hx_sat
        refine ⟨⟨rfl, rfl, rfl⟩, List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
        · intro c' hc'
          obtain ⟨c, hc1, rfl⟩ := List.mem_map.mp hc'
          obtain ⟨hc_mem, hlen1⟩ := List.mem_filter.mp hc1
          have hlen1' : c.length = 1 := by simpa using hlen1
          rcases List.length_eq_one_iff.mp hlen1' with ⟨l₀, rfl⟩
          have hv₀ : l₀.1 < n := hCs_var [l₀] hc_mem l₀ (List.mem_singleton_self _)
          have hsat0 := (CNF.eval_eq_true_iff _ _).mp hev_Cs [l₀] hc_mem
          simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
            dite_eq_left hv₀] at hsat0
          simp [evalExactOneClause, hτ_x l₀.1 hv₀, hτ_p0, hτ_p1, hsat0]
        · intro c' hc'
          obtain ⟨q, hqR, rfl⟩ := List.mem_map.mp hc'
          have hq : q < Q := List.mem_range.mp hqR
          obtain ⟨hc_mem, hlen2⟩ := List.mem_filter.mp (List.getElem_mem hq : twos[q] ∈ twos)
          have hlen2' : (twos[q]).length = 2 := by simpa using hlen2
          rw [List.getD_eq_getElem _ _ hq,
            List.getD_eq_getElem _ _ (by omega : 0 < (twos[q]).length),
            List.getD_eq_getElem _ _ (by omega : 1 < (twos[q]).length)]
          set l₀ := (twos[q])[0]'(by omega)
          set l₁ := (twos[q])[1]'(by omega)
          have hv₀ : l₀.1 < n := hCs_var _ hc_mem l₀ (List.getElem_mem _)
          have hv₁ : l₁.1 < n := hCs_var _ hc_mem l₁ (List.getElem_mem _)
          have hc_pair : twos[q] = [l₀, l₁] := by
            rcases htwos_q : twos[q] with _ | ⟨a, _ | ⟨b, _ | tl⟩⟩ <;>
              simp [htwos_q] at hlen2'
            simp [l₀, l₁, htwos_q]
          have hsat2 := (CNF.eval_eq_true_iff _ _).mp hev_Cs _ hc_mem
          rw [hc_pair] at hsat2
          simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
            dite_eq_left hv₀, dite_eq_left hv₁] at hsat2
          simp only [evalExactOneClause, List.filter_cons, List.filter_nil,
            hτ_x l₀.1 hv₀, hτ_x l₁.1 hv₁, hτ_s ⟨q, hq⟩, sOf]
          have hbeq0 : (x ⟨l₀.1, hv₀⟩ == !l₀.2) = !(x ⟨l₀.1, hv₀⟩ == l₀.2) := by
            cases x ⟨l₀.1, hv₀⟩ <;> cases l₀.2 <;> rfl
          have hbeq1 : (x ⟨l₁.1, hv₁⟩ == !l₁.2) = !(x ⟨l₁.1, hv₁⟩ == l₁.2) := by
            cases x ⟨l₁.1, hv₁⟩ <;> cases l₁.2 <;> rfl
          cases hb0 : (x ⟨l₀.1, hv₀⟩ == l₀.2) <;>
            cases hb1 : (x ⟨l₁.1, hv₁⟩ == l₁.2) <;>
            simp [hbeq0, hbeq1, hb0, hb1] at hsat2 ⊢
    refine Fintype.card_congr
      { toFun := fun ⟨τ, hτ⟩ ↦
          ⟨(splitV τ).1, by
            rcases h : splitV τ with ⟨x, ⟨p₀, p₁, p₂⟩, s⟩
            have hτ' : evalDeclaredXSAT ψ_out (splitV.symm (x, (p₀, p₁, p₂), s)) = true := by
              simpa [← h] using hτ
            exact ((heval_char x p₀ p₁ p₂ s).mp hτ').2.2.2.1⟩
        invFun := fun ⟨x, hx⟩ ↦
          ⟨splitV.symm (x, (false, false, true), sOf x),
           (heval_char x false false true (sOf x)).mpr ⟨rfl, rfl, rfl, hx, rfl⟩⟩
        left_inv := fun ⟨τ, hτ⟩ ↦ by
          apply Subtype.ext
          rcases h : splitV τ with ⟨x, ⟨p₀, p₁, p₂⟩, s⟩
          have hτ' : evalDeclaredXSAT ψ_out (splitV.symm (x, (p₀, p₁, p₂), s)) = true := by
            simpa [← h] using hτ
          obtain ⟨rfl, rfl, rfl, _, rfl⟩ := (heval_char x p₀ p₁ p₂ s).mp hτ'
          exact splitV.injective (by simp [h])
        right_inv := fun ⟨x, _⟩ ↦ by
          apply Subtype.ext
          simp }

private lemma SharpDeclaredXSAT_size_le (φ : DeclaredCNF) :
    (SharpDeclaredXSAT φ).size ≤ φ.numVars + 1 := by
  have hle : SharpDeclaredXSAT φ ≤ 2 ^ φ.numVars := by
    unfold SharpDeclaredXSAT
    split_ifs
    · exact (Finset.card_filter_le _ _).trans (by simp)
    · exact Nat.zero_le _
  exact (Nat.size_le_size hle).trans (by simp [Nat.size_pow])

/-- **Lemma 14 (, `qpl_paper.tex:742–765`)**: `#XSAT` and `#1-in-3SAT`
are `#P`-complete. -/
theorem xsat_sharpPComplete :
    CountingTuringComplete encUnaryDeclaredCNF SharpDeclaredXSAT ∧
    CountingTuringComplete (encRestricted oneInThreeSATSet) SharpOneInThreeSAT := by
  let r2 (φ : DeclaredCNF) : DeclaredCNF := twoSATToOneInThreeSAT (toTwoSATExact φ)
  have hr2 : ComputableInPolyTime r2 encUnaryDeclaredCNF encUnaryDeclaredCNF :=
    computableInPolyTime_twoSATToOneInThreeSAT.comp computableInPolyTime_toTwoSATExact
  have hbound2 : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (r2 φ).numVars + 1)
      encUnaryDeclaredCNF encUnary :=
    ComputableInPolyTime.unary_add' (computableInPolyTime_declaredNumVars.comp hr2)
      (ComputableInPolyTime.const 1)
  have hr2_spec : ∀ φ : DeclaredCNF,
      SharpDeclaredXSAT (r2 φ) % (2 ^ φ.numVars + 1) = SharpDeclaredSAT φ := fun φ ↦ by
    dsimp only [r2]
    have h2 : IsKSAT 2 (toTwoSATExact φ) := toTwoSATPowSucc_isKSAT le_rfl φ.numVars φ
    rw [SharpDeclaredXSAT_twoSATToOneInThreeSAT h2, SharpDeclaredSAT_eq_mod_toTwoSATExact]
  have hred_1in3 : CountingTuringReducible encUnaryDeclaredCNF (encRestricted oneInThreeSATSet)
      SharpDeclaredSAT SharpOneInThreeSAT :=
    countingTuringReducible_of_singleQuery
      (fun φ ↦ ⟨r2 φ, twoSATToOneInThreeSAT_mem _⟩)
      (fun φ ↦ (r2 φ).numVars + 1)
      (fun p ↦ p.2 % (2 ^ p.1.numVars + 1))
      (hr2.of_enc_eq fun _ ↦ rfl)
      hbound2 computableInPolyTime_postModTwoPowSucc
      (fun φ ↦ SharpDeclaredXSAT_size_le (r2 φ))
      hr2_spec
  have hred_xsat : CountingTuringReducible encUnaryDeclaredCNF encUnaryDeclaredCNF
      SharpDeclaredSAT SharpDeclaredXSAT :=
    countingTuringReducible_of_singleQuery r2 (fun φ ↦ (r2 φ).numVars + 1)
      (fun p ↦ p.2 % (2 ^ p.1.numVars + 1)) hr2 hbound2 computableInPolyTime_postModTwoPowSucc
      (fun φ ↦ SharpDeclaredXSAT_size_le (r2 φ))
      hr2_spec
  have hhard := (SharpModPComplete_zero_iff.mpr SharpDeclaredSAT_countingTuringComplete).2
  refine ⟨?_, ?_⟩
  · rw [← SharpModPComplete_zero_iff]
    exact ⟨by rw [SharpModP_zero]; exact SharpDeclaredXSAT_mem_SharpP,
      SharpModPHard.trans unaryDeclaredCNFDecoder hhard hred_xsat⟩
  · rw [← SharpModPComplete_zero_iff]
    exact ⟨by rw [SharpModP_zero]; exact SharpOneInThreeSAT_mem_SharpP,
      SharpModPHard.trans unaryDeclaredCNFDecoder hhard hred_1in3⟩

/-! ### 3. Theorem 8: `#PERFECT-MATCHINGS` is `#P`-Complete -/

private def graphToDeclaredPMCNF (G : Graph) : DeclaredCNF :=
  ⟨G.edgeList.length + G.perfectMatchingCircuit.gates.length, G.toPerfectMatchingCNF⟩

private lemma graphToDeclaredPMCNF_wellFormed (G : Graph) :
    (graphToDeclaredPMCNF G).WellFormed := fun _ hv ↦
  Finset.mem_range.mp (Graph.vars_toPerfectMatchingCNF_subset G (List.mem_toFinset.mpr hv))

private lemma SharpDeclaredSAT_graphToDeclaredPMCNF (G : Graph) :
    SharpDeclaredSAT (graphToDeclaredPMCNF G) = PerfMatch G := by
  rw [SharpDeclaredSAT_of_wellFormed (graphToDeclaredPMCNF_wellFormed G)]
  exact Graph.modelCountOn_toPerfectMatchingCNF G

/-- `PerfMatch` belongs to `#P` (`Theorem 8`, membership). -/
theorem PerfMatch_mem_SharpP : PerfMatch ∈ SharpP encGraph := by
  have hr : ComputableInPolyTime graphToDeclaredPMCNF encGraph encUnaryDeclaredCNF :=
    computableInPolyTime_declaredCNFMk
      CountingTransfer.computableInPolyTime_perfectMatchingDeclaredVars
      Graph.computableInPolyTime_toPerfectMatchingCNF
  have hm := SharpP.comp_mem SharpDeclaredSAT_mem_SharpP hr
  convert hm using 1
  ext G
  exact (SharpDeclaredSAT_graphToDeclaredPMCNF G).symm

/-- Realization of a Boolean biadjacency table `A : List (List Bool)` as an explicit undirected
graph `Cslib.Complexity.Graph` on `2 * A.length` vertices. -/
def bipartiteTableGraph (A : List (List Bool)) : Graph where
  vertices := List.range (2 * A.length)
  edges :=
    (List.range A.length).flatMap fun i ↦
      ((List.range A.length).filter fun j ↦ (A.getD i []).getD j false).map fun j ↦
        (i, A.length + j)

theorem computableInPolyTime_bipartiteTableGraph :
    ComputableInPolyTime bipartiteTableGraph encBoolTable encGraph := by
  have hn : ComputableInPolyTime (fun A : List (List Bool) ↦ A.length) encBoolTable encUnary :=
    ComputableInPolyTime.length_list (encList encBool)
  have h2n : ComputableInPolyTime (fun A : List (List Bool) ↦ 2 * A.length) encBoolTable encUnary :=
    (ComputableInPolyTime.unary_add' hn hn).of_enc_eq fun A ↦ by
      have : A.length + A.length = 2 * A.length := by omega
      rw [this]
  have hrng2n : ComputableInPolyTime (fun A : List (List Bool) ↦ List.range (2 * A.length))
      encBoolTable (encList encUnary) := by fun_prop
  have hverts : ComputableInPolyTime (fun A : List (List Bool) ↦ List.range (2 * A.length))
      encBoolTable (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hrng2n).of_enc_eq
      fun A ↦ by simp
  have hrngN : ComputableInPolyTime (fun A : List (List Bool) ↦ List.range A.length)
      encBoolTable (encList encUnary) := by fun_prop
  have hedges : ComputableInPolyTime
      (fun A : List (List Bool) ↦
        (List.range A.length).flatMap fun i ↦
          ((List.range A.length).filter fun j ↦ (A.getD i []).getD j false).map fun j ↦
            (i, A.length + j))
      encBoolTable (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrngN ?_
    have hA1 := ComputableInPolyTime.fst encBoolTable encUnary
    have hi := ComputableInPolyTime.snd encBoolTable encUnary
    have hrngJ : ComputableInPolyTime (fun q : List (List Bool) × ℕ ↦ List.range q.1.length)
        (encPair encBoolTable encUnary) (encList encUnary) := by
      have hn1 := hn.comp hA1
      fun_prop
    have hrow : ComputableInPolyTime (fun q : List (List Bool) × ℕ ↦ q.1.getD q.2 [])
        (encPair encBoolTable encUnary) (encList encBool) :=
      ComputableInPolyTime.listGetDWithInput hA1 hi ([] : List Bool)
    have hfiltJ : ComputableInPolyTime
        (fun q : List (List Bool) × ℕ ↦
          (List.range q.1.length).filter fun j ↦ (q.1.getD q.2 []).getD j false)
        (encPair encBoolTable encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput hrngJ ?_
      have hs1 := ComputableInPolyTime.fst (encPair encBoolTable encUnary) encUnary
      have hj := ComputableInPolyTime.snd (encPair encBoolTable encUnary) encUnary
      exact ComputableInPolyTime.listGetDWithInput (hrow.comp hs1) hj false
    refine ComputableInPolyTime.mapWithInput hfiltJ ?_
    have hs1 := ComputableInPolyTime.fst (encPair encBoolTable encUnary) encUnary
    have hj := ComputableInPolyTime.snd (encPair encBoolTable encUnary) encUnary
    have hiB := ComputableInPolyTime.unary_to_binary.comp (hi.comp hs1)
    have hnjB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (hn.comp (hA1.comp hs1)) hj)
    exact hiB.prod hnjB
  exact (encGraph_mk_polyTime hverts hedges).of_enc_eq fun A ↦ by
    simp [bipartiteTableGraph]

private def natCard_perfectMatching_iso {V₁ V₂ : Type*} {G₁ : _root_.SimpleGraph V₁}
    {G₂ : _root_.SimpleGraph V₂} (e : G₁ ≃g G₂) :
    {M : G₁.Subgraph // M.IsPerfectMatching} ≃ {M : G₂.Subgraph // M.IsPerfectMatching} where
  toFun := fun ⟨M, hM⟩ ↦
    ⟨{ verts := e '' M.verts
       Adj := fun u v ↦ M.Adj (e.symm u) (e.symm v)
       adj_sub := fun h ↦ by
         have h1 := e.map_rel_iff.mpr (M.adj_sub h)
         simpa using h1
       edge_vert := fun {u _} h ↦ ⟨e.symm u, M.edge_vert h, e.apply_symm_apply u⟩
       symm := ⟨fun _ _ h ↦ M.adj_symm h⟩ },
     by
       rw [_root_.SimpleGraph.Subgraph.isPerfectMatching_iff] at hM ⊢
       intro u
       obtain ⟨w, hw, huniq⟩ := hM (e.symm u)
       refine ⟨e w, by simpa using hw, fun y hy ↦ ?_⟩
       have := huniq (e.symm y) hy
       exact e.symm.injective (by simpa using this)⟩
  invFun := fun ⟨M, hM⟩ ↦
    ⟨{ verts := e.symm '' M.verts
       Adj := fun u v ↦ M.Adj (e u) (e v)
       adj_sub := fun h ↦ e.map_rel_iff.mp (M.adj_sub h)
       edge_vert := fun {u _} h ↦ ⟨e u, M.edge_vert h, e.symm_apply_apply u⟩
       symm := ⟨fun _ _ h ↦ M.adj_symm h⟩ },
     by
       rw [_root_.SimpleGraph.Subgraph.isPerfectMatching_iff] at hM ⊢
       intro u
       obtain ⟨w, hw, huniq⟩ := hM (e u)
       refine ⟨e.symm w, by simpa using hw, fun y hy ↦ ?_⟩
       have := huniq (e y) hy
       exact e.injective (by simpa using this)⟩
  left_inv := fun ⟨M, _⟩ ↦ by
    apply Subtype.ext; ext x y
    · simp
    · simp
  right_inv := fun ⟨M, _⟩ ↦ by
    apply Subtype.ext; ext x y
    · simp
    · simp

theorem PerfMatch_bipartiteTableGraph (A : List (List Bool)) :
    PerfMatch (bipartiteTableGraph A) = BipartitePerfectMatchingCount A := by
  let n := A.length
  let toSide (v : {v // v ∈ (bipartiteTableGraph A).vertices}) : Fin n ⊕ Fin n :=
    if h : v.1 < n then Sum.inl ⟨v.1, h⟩
    else Sum.inr ⟨v.1 - n, by
      have hv : v.1 < 2 * n := List.mem_range.mp v.2; omega⟩
  let iso : (bipartiteTableGraph A).induced ≃g bipartiteGraph A :=
    { toFun := toSide
      invFun := fun x ↦ match x with
        | Sum.inl i => ⟨i.1, List.mem_range.mpr (by omega)⟩
        | Sum.inr j => ⟨n + j.1, List.mem_range.mpr (by omega)⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext; dsimp only [toSide]
        by_cases h : v < n
        · simp [h]
        · simp [h]; omega
      right_inv := fun x ↦ by
        rcases x with i | j
        · dsimp only [toSide]
          have hi : i.1 < n := i.2
          simp [hi]
        · dsimp only [toSide]
          have hnot : ¬(n + j.1 < n) := by omega
          simp [hnot]
      map_rel_iff' := by
        intro u w
        let uN : ℕ := u.1
        let wN : ℕ := w.1
        have huw_ne : u.1 ≠ w.1 ↔ uN ≠ wN := Iff.rfl
        dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk, toSide]
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj, huw_ne]
        change (bipartiteGraph A).Adj
            (if h : uN < n then Sum.inl ⟨uN, h⟩ else Sum.inr ⟨uN - n, _⟩)
            (if h : wN < n then Sum.inl ⟨wN, h⟩ else Sum.inr ⟨wN - n, _⟩) ↔
          (uN ≠ wN ∧ ((uN, wN) ∈ (bipartiteTableGraph A).edges ∨
                      (wN, uN) ∈ (bipartiteTableGraph A).edges))
        dsimp only [bipartiteTableGraph]
        simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
        by_cases hu : uN < n <;> by_cases hw : wN < n
        · simp only [hu, hw, ↓reduceDIte, bipartiteGraph_adj, bipartiteAdj]
          constructor
          · intro h; exact h.elim
          · rintro ⟨_, ⟨i, _, j, _, h1⟩ | ⟨i, _, j, _, h2⟩⟩
            · have hw_eq : wN = A.length + j := (Prod.mk.inj h1).2.symm
              dsimp only [n] at hw; omega
            · have hu_eq : uN = A.length + j := (Prod.mk.inj h2).2.symm
              dsimp only [n] at hu; omega
        · have hw_lt : wN < 2 * n := List.mem_range.mp w.2
          simp only [hu, hw, ↓reduceDIte, bipartiteGraph_adj, bipartiteAdj]
          constructor
          · intro hA
            refine ⟨by omega,
              Or.inl ⟨uN, hu, wN - n, ⟨by omega, ?_⟩, Prod.ext rfl (by dsimp [n]; omega)⟩⟩
            rwa [List.getD_eq_getElem _ _ hu]
          · rintro ⟨_, ⟨i, hi, j, ⟨_, hA⟩, h1⟩ | ⟨i, _, j, _, h2⟩⟩
            · have hi_eq : i = uN := (Prod.mk.inj h1).1
              have hw_eq : A.length + j = wN := (Prod.mk.inj h1).2
              subst hi_eq
              have hj_eq : wN - n = j := by dsimp [n]; omega
              rw [List.getD_eq_getElem _ _ hi] at hA
              simpa [hj_eq] using hA
            · have hu_eq : A.length + j = uN := (Prod.mk.inj h2).2
              dsimp only [n] at hu; omega
        · have hu_lt : uN < 2 * n := List.mem_range.mp u.2
          simp only [hu, hw, ↓reduceDIte, bipartiteGraph_adj, bipartiteAdj]
          constructor
          · intro hA
            refine ⟨by omega,
              Or.inr ⟨wN, hw, uN - n, ⟨by omega, ?_⟩, Prod.ext rfl (by dsimp [n]; omega)⟩⟩
            rwa [List.getD_eq_getElem _ _ hw]
          · rintro ⟨_, ⟨i, _, j, _, h1⟩ | ⟨i, hi, j, ⟨_, hA⟩, h2⟩⟩
            · have hw_eq : A.length + j = wN := (Prod.mk.inj h1).2
              dsimp only [n] at hw; omega
            · have hi_eq : i = wN := (Prod.mk.inj h2).1
              have hu_eq : A.length + j = uN := (Prod.mk.inj h2).2
              subst hi_eq
              have hj_eq : uN - n = j := by dsimp [n]; omega
              rw [List.getD_eq_getElem _ _ hi] at hA
              simpa [hj_eq] using hA
        · have hu_lt : uN < 2 * n := List.mem_range.mp u.2
          have hw_lt : wN < 2 * n := List.mem_range.mp w.2
          simp only [hu, hw, ↓reduceDIte, bipartiteGraph_adj, bipartiteAdj]
          constructor
          · intro h; exact h.elim
          · rintro ⟨_, ⟨i, hi, j, _, h1⟩ | ⟨i, hi, j, _, h2⟩⟩
            · have hu_eq : i = uN := (Prod.mk.inj h1).1
              dsimp only [n] at hu; omega
            · have hw_eq : i = wN := (Prod.mk.inj h2).1
              dsimp only [n] at hw; omega }
  exact Nat.card_congr (natCard_perfectMatching_iso iso)

/-- **Theorem 8 (, `qpl_paper.tex:769–811`)**: `#PERFECT-MATCHINGS`
(`PerfMatch`) is `#P`-complete under both metric reductions (`SharpPMetricComplete`) and counting
Turing reductions (`CountingTuringComplete`). -/
theorem perfMatch_sharpPComplete :
    SharpPMetricComplete encGraph PerfMatch ∧
    CountingTuringComplete encGraph PerfMatch := by
  have hmet_red : MetricReducible encBoolTable encGraph encNat encNat
      BipartitePerfectMatchingCount PerfMatch :=
    ⟨bipartiteTableGraph, Prod.snd, computableInPolyTime_bipartiteTableGraph,
      ComputableInPolyTime.snd _ _, fun A ↦ (PerfMatch_bipartiteTableGraph A).symm⟩
  have hmet_comp : SharpPMetricComplete encGraph PerfMatch :=
    ⟨PerfMatch_mem_SharpP, bipartitePerfectMatchingCount_sharpPMetricComplete.2.trans hmet_red⟩
  refine ⟨hmet_comp, ?_⟩
  rw [← SharpModPComplete_zero_iff]
  refine ⟨by rw [SharpModP_zero]; exact PerfMatch_mem_SharpP, ?_⟩
  obtain ⟨r, post, hr, hpost, hspec⟩ :=
    hmet_comp.2 encUnaryDeclaredCNF SharpDeclaredSAT SharpDeclaredSAT_mem_SharpP
  have hbound : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦
        (r φ).edgeList.length + (r φ).perfectMatchingCircuit.gates.length + 1)
      encUnaryDeclaredCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (CountingTransfer.computableInPolyTime_perfectMatchingDeclaredVars.comp hr)
      (ComputableInPolyTime.const 1)
  have hred : CountingTuringReducible encUnaryDeclaredCNF encGraph SharpDeclaredSAT PerfMatch :=
    countingTuringReducible_of_singleQuery r
      (fun φ ↦ (r φ).edgeList.length + (r φ).perfectMatchingCircuit.gates.length + 1)
      post hr hbound hpost
      (fun φ ↦ by
        rw [← SharpDeclaredSAT_graphToDeclaredPMCNF (r φ)]
        exact SharpDeclaredSAT_size_le _)
      (fun φ ↦ (hspec φ).symm)
  exact SharpModPHard.trans unaryDeclaredCNFDecoder
    (SharpModPComplete_zero_iff.mpr SharpDeclaredSAT_countingTuringComplete).2 hred

end Papers.arxiv_2304_02524

end
