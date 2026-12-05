module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Vilmin, Pierre Faure--Giovagnoli,
   Jean-Marc Petit, Vasile-Marian Scuturici, "Functional Dependencies with Predicates: What
   Makes the $g_3$-error Easy to Compute?", arXiv:2306.09006, https://arxiv.org/abs/2306.09006.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2306_09006.Problem
public import Papers.arxiv_2306_09006.Structural
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.List.SelectDistinct
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Tractability of EVPP (Theorem 1, Proposition 1, Corollary 2)

Polynomial-time decision algorithms for tractable classes of the Error Validation Problem with
Predicates (`EVPP`) from Sections 3, 5, and 6 of `arXiv:2306.09006`:

## Main definitions

* `Papers.arxiv_2306_09006.symTraDecider`: polynomial-time decider for `EVPP_symTra` using
  the exact equivalence-class independence number formula `symTraIndepCard`.
* `Papers.arxiv_2306_09006.lhsTraRhsTotalDecider`: polynomial-time decider for
  `EVPP_lhsTraRhsTotal` reducing comparability-graph MIS to maximum bipartite matching via
  `Cslib.Complexity.BipartitePerfectMatching.maximumMatching` and the Dilworth–König bridge.
* `Papers.arxiv_2306_09006.FixedSchemeEVPPInstance`, `encFixedSchemeEVPPInstance`,
  `EVPPFixedScheme`, `EVPPFixedSchemeFD`: fixed-scheme `EVPP` over arbitrary black-box
  polynomial-time predicates on `ℕ` (Section 4, `main.tex:439`).

## Main results

* `Papers.arxiv_2306_09006.EVPP_symTra_mem_P`: **Theorem 1 (`thm:vpp-ref`)** — `EVPP` is in
  `P` when every attribute predicate is transitive and symmetric.
* `Papers.arxiv_2306_09006.EVP_equality_mem_P`: classical `EVP` with equality predicates is in
  `P` (Section 3, `main.tex:414`).
* `Papers.arxiv_2306_09006.EVPP_lhsTraRhsTotal_mem_P`: **Proposition 1 (`prop:total-order`)** —
  `EVPP` is in `P` for `X → A` when every predicate on `X` is transitive and the predicate on `A`
  is a total order.
* `Papers.arxiv_2306_09006.EVPP_totalOrder_mem_P`: **Corollary 2 (`cor:total-order`)** — `EVPP`
  is in `P` when every attribute predicate is a total order.
* `Papers.arxiv_2306_09006.EVPPFixedScheme_symTra_mem_P`,
  `EVPPFixedSchemeFD_lhsTraRhsTotal_mem_P`, `EVPPFixedScheme_totalOrder_mem_P`: black-box
  polynomial-time predicate versions of Theorem 1, Proposition 1, and Corollary 2.
-/

public section

namespace Papers.arxiv_2306_09006

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Shared polynomial-time helpers -/

private theorem computableInPolyTime_foldl_max {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {list : γ → List α} {f : γ × α → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encUnary)
    {B : γ → ℕ} (hB : PolyBounded (fun x => (encIn x).length) B)
    (hfle : ∀ x a, a ∈ list x → f (x, a) ≤ B x) :
    ComputableInPolyTime
      (fun x => (list x).foldl (fun best a => max best (f (x, a))) 0) encIn encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : (γ × ℕ) × α => max p.1.2 (f (p.1.1, p.2)))
      (encPair (encPair encIn encUnary) encA) encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.fst _ _).snd'.prod
        (hf.comp ((ComputableInPolyTime.fst _ _).fst'.prod (ComputableInPolyTime.snd _ _))))
  refine ComputableInPolyTime.foldlWith (encA := encA) (encL := encList encA)
    (encB := encUnary) (encP := encIn)
    (par := id) (list := list) (init := fun _ => 0) (step := fun x best a => max best (f (x, a)))
    ComputableInPolyTime.id' hlist (ComputableInPolyTime.const 0) hstep hB ?_
  intro x i _
  simp only [encUnary_apply, List.length_replicate, id_eq]
  have hbound : ∀ (l : List α) (init : ℕ),
      (∀ a ∈ l, f (x, a) ≤ B x) → init ≤ B x →
      l.foldl (fun best a => max best (f (x, a))) init ≤ B x := by
    intro l
    induction l with
    | nil => intro init _ hi; exact hi
    | cons a t ih =>
      intro init hl hi
      simp only [List.foldl_cons]
      exact ih _ (fun b hb => hl b (List.mem_cons_of_mem a hb))
        (max_le hi (hl a (List.mem_cons_self ..)))
  exact hbound ((list x).take i) 0
    (fun a ha => hfle x a (List.mem_of_mem_take ha)) (Nat.zero_le _)

private theorem computableInPolyTime_unary_sum :
    ComputableInPolyTime List.sum (encList encUnary) encNat := by
  have hmap : ComputableInPolyTime (fun l : List ℕ => l.map id) (encList encUnary)
      (encList encNat) :=
    ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.binary_sum.comp hmap).of_enc_eq fun l => by simp

private theorem indepNum_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum = H.indepNum := by
  classical
  apply le_antisymm
  · obtain ⟨S, hSind, hScard⟩ := G.exists_isNIndepSet_indepNum
    let T : Finset W := S.map e.toEquiv.toEmbedding
    have hTind : H.IsIndepSet (T : Set W) := by
      intro x hx y hy hne hadj
      simp only [T, Finset.mem_coe, Finset.mem_map, Equiv.toEmbedding_apply] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact hSind ha hb (fun h => hne (congrArg e h)) (e.map_rel_iff.mp hadj)
    rw [← hScard, ← Finset.card_map e.toEquiv.toEmbedding]
    exact hTind.card_le_indepNum
  · obtain ⟨T, hTind, hTcard⟩ := H.exists_isNIndepSet_indepNum
    let S : Finset V := T.map e.symm.toEquiv.toEmbedding
    have hSind : G.IsIndepSet (S : Set V) := by
      intro x hx y hy hne hadj
      simp only [S, Finset.mem_coe, Finset.mem_map, Equiv.toEmbedding_apply] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact hTind ha hb (fun h => hne (congrArg e.symm h)) (e.symm.map_rel_iff.mp hadj)
    rw [← hTcard, ← Finset.card_map e.symm.toEquiv.toEmbedding]
    exact hSind.card_le_indepNum

/-! ### Theorem 1 (`thm:vpp-ref`): `EVPP_symTra ∈ P` -/

/-- Pruned duplicate-free tuple list of `inst`: distinct tuples `t` that are not
self-counterexamples (`pairSatisfiesBool t t = true`). -/
def prunedTupleList (inst : EVPPInstance) : List (List ℕ) :=
  inst.distinctTuples.filter fun t => inst.pairSatisfiesBool t t

/-- Boolean LHS-agreement test on indexed tuples `i, j` of a tuple list `L`. -/
def simXAt (inst : EVPPInstance) (L : List (List ℕ)) (i j : ℕ) : Bool :=
  inst.lhs.all fun B =>
    (inst.preds.getD B default).eval ((L.getD i []).getD B 0) ((L.getD j []).getD B 0)

/-- Boolean RHS-agreement test on indexed tuples `i, j` of a tuple list `L`. -/
def simAAt (inst : EVPPInstance) (L : List (List ℕ)) (i j : ℕ) : Bool :=
  (inst.preds.getD inst.rhs default).eval
    ((L.getD i []).getD inst.rhs 0) ((L.getD j []).getD inst.rhs 0)

/-- Executable polynomial-time decider for `EVPP_symTra` (Theorem 1, `thm:vpp-ref`). -/
def symTraDecider (inst : EVPPInstance) : Bool :=
  inst.wellFormedBool && inst.allSymTraBool &&
    let L := prunedTupleList inst
    let maxSat := symTraIndepCard L.length (simXAt inst L) (simAAt inst L)
    decide ((1 : ℚ) - (maxSat : ℚ) / (inst.distinctTuples.length : ℚ) ≤ inst.threshold)

@[fun_prop]
private theorem computableInPolyTime_prunedTupleList :
    ComputableInPolyTime prunedTupleList encEVPPInstance (encList (encList encNat)) := by
  unfold prunedTupleList
  refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
  exact EVPPInstance.computableInPolyTime_pairSatisfiesBool.comp
    ((ComputableInPolyTime.id').prod (ComputableInPolyTime.snd _ _))

private theorem computableInPolyTime_simXAt :
    ComputableInPolyTime
      (fun q : ((EVPPInstance × List (List ℕ)) × ℕ) × ℕ =>
        simXAt q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encEVPPInstance (encList (encList encNat))) encUnary) encUnary)
      encBool := by
  unfold simXAt
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  have hp : ComputableInPolyTime
      (fun r : (((EVPPInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.1.1.preds.getD r.2 default)
      (encPair (encPair (encPair (encPair encEVPPInstance (encList (encList encNat))) encUnary)
        encUnary) encNat) encFinPredicate :=
    ComputableInPolyTime.listGetD_binary default (by fun_prop) (by fun_prop)
  have hi : ComputableInPolyTime
      (fun r : (((EVPPInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ =>
        (r.1.1.1.2.getD r.1.1.2 []).getD r.2 0)
      (encPair (encPair (encPair (encPair encEVPPInstance (encList (encList encNat))) encUnary)
        encUnary) encNat) encNat :=
    ComputableInPolyTime.listGetD_binary 0
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []) (by fun_prop)
  have hj : ComputableInPolyTime
      (fun r : (((EVPPInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ =>
        (r.1.1.1.2.getD r.1.2 []).getD r.2 0)
      (encPair (encPair (encPair (encPair encEVPPInstance (encList (encList encNat))) encUnary)
        encUnary) encNat) encNat :=
    ComputableInPolyTime.listGetD_binary 0
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []) (by fun_prop)
  exact FinPredicate.computableInPolyTime_eval.comp ((hp.prod hi).prod hj)

private theorem computableInPolyTime_simAAt :
    ComputableInPolyTime
      (fun q : ((EVPPInstance × List (List ℕ)) × ℕ) × ℕ =>
        simAAt q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encEVPPInstance (encList (encList encNat))) encUnary) encUnary)
      encBool := by
  unfold simAAt
  have hp : ComputableInPolyTime
      (fun q : ((EVPPInstance × List (List ℕ)) × ℕ) × ℕ =>
        q.1.1.1.preds.getD q.1.1.1.rhs default)
      (encPair (encPair (encPair encEVPPInstance (encList (encList encNat))) encUnary) encUnary)
      encFinPredicate :=
    ComputableInPolyTime.listGetD_binary default (by fun_prop) (by fun_prop)
  have hi : ComputableInPolyTime
      (fun q : ((EVPPInstance × List (List ℕ)) × ℕ) × ℕ =>
        (q.1.1.2.getD q.1.2 []).getD q.1.1.1.rhs 0)
      (encPair (encPair (encPair encEVPPInstance (encList (encList encNat))) encUnary) encUnary)
      encNat :=
    ComputableInPolyTime.listGetD_binary 0
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []) (by fun_prop)
  have hj : ComputableInPolyTime
      (fun q : ((EVPPInstance × List (List ℕ)) × ℕ) × ℕ =>
        (q.1.1.2.getD q.2 []).getD q.1.1.1.rhs 0)
      (encPair (encPair (encPair encEVPPInstance (encList (encList encNat))) encUnary) encUnary)
      encNat :=
    ComputableInPolyTime.listGetD_binary 0
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []) (by fun_prop)
  exact FinPredicate.computableInPolyTime_eval.comp ((hp.prod hi).prod hj)

private theorem computableInPolyTime_symTraEquivX :
    ComputableInPolyTime
      (fun q : ((EVPPInstance × List (List ℕ)) × ℕ) × ℕ =>
        symTraEquivX (simXAt q.1.1.1 q.1.1.2) q.1.2 q.2)
      (encPair (encPair (encPair encEVPPInstance (encList (encList encNat))) encUnary) encUnary)
      encBool := by
  have heq : ComputableInPolyTime
      (fun q : ((EVPPInstance × List (List ℕ)) × ℕ) × ℕ => decide (q.1.2 = q.2))
      (encPair (encPair (encPair encEVPPInstance (encList (encList encNat))) encUnary) encUnary)
      encBool :=
    ComputableInPolyTime.decide_eq'
      (encB := encUnary) (ComputableInPolyTime.fst _ _).snd' (ComputableInPolyTime.snd _ _)
  exact (ComputableInPolyTime.bool_or' heq computableInPolyTime_simXAt).of_enc_eq fun q => by
    rw [symTraEquivX_eq]

theorem computableInPolyTime_symTraDecider :
    ComputableInPolyTime symTraDecider encEVPPInstance encBool := by
  let encCtx : EVPPInstance × List (List ℕ) ↪ List Bool :=
    encPair encEVPPInstance (encList (encList encNat))
  have hctx : ComputableInPolyTime (fun inst : EVPPInstance => (inst, prunedTupleList inst))
      encEVPPInstance encCtx :=
    ComputableInPolyTime.id'.prod computableInPolyTime_prunedTupleList
  have hcls : ComputableInPolyTime
      (fun p : (EVPPInstance × List (List ℕ)) × ℕ =>
        (List.range p.1.2.length).filter fun j => symTraEquivX (simXAt p.1.1 p.1.2) p.2 j)
      (encPair encCtx encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (by fun_prop) computableInPolyTime_symTraEquivX
  have hcount : ComputableInPolyTime
      (fun q : ((EVPPInstance × List (List ℕ)) × ℕ) × ℕ =>
        ((List.range q.1.1.2.length).filter fun k =>
            symTraEquivX (simXAt q.1.1.1 q.1.1.2) q.1.2 k).countP
          fun k => decide (k = q.2) || simAAt q.1.1.1 q.1.1.2 q.2 k)
      (encPair (encPair encCtx encUnary) encUnary) encUnary := by
    refine ComputableInPolyTime.countPWithInput (hcls.comp (ComputableInPolyTime.fst _ _)) ?_
    have heq : ComputableInPolyTime
        (fun r : (((EVPPInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ => decide (r.2 = r.1.2))
        (encPair (encPair (encPair encCtx encUnary) encUnary) encUnary) encBool :=
      ComputableInPolyTime.decide_eq'
        (encB := encUnary) (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _).snd'
    have hsimA : ComputableInPolyTime
        (fun r : (((EVPPInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ =>
          simAAt r.1.1.1.1 r.1.1.1.2 r.1.2 r.2)
        (encPair (encPair (encPair encCtx encUnary) encUnary) encUnary) encBool :=
      computableInPolyTime_simAAt.comp
        ((((ComputableInPolyTime.fst _ _).fst'.fst'.prod
          (ComputableInPolyTime.fst _ _).snd')).prod (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.bool_or' heq hsimA
  have hlenCtx : ComputableInPolyTime (fun p : (EVPPInstance × List (List ℕ)) × ℕ => p.1.2.length)
      (encPair encCtx encUnary) encUnary := by fun_prop
  have hweight : ComputableInPolyTime
      (fun p : (EVPPInstance × List (List ℕ)) × ℕ =>
        let cls := (List.range p.1.2.length).filter fun j =>
          symTraEquivX (simXAt p.1.1 p.1.2) p.2 j
        cls.foldl (fun best j => max best (cls.countP fun k =>
          decide (k = j) || simAAt p.1.1 p.1.2 j k)) 0)
      (encPair encCtx encUnary) encUnary := by
    refine computableInPolyTime_foldl_max hcls hcount hlenCtx.polyBounded ?_
    intro p j _
    exact List.countP_le_length.trans ((List.length_filter_le _ _).trans (by simp))
  have hreps : ComputableInPolyTime
      (fun c : EVPPInstance × List (List ℕ) =>
        (List.range c.2.length).filter fun i =>
          (List.range i).all fun j => !(symTraEquivX (simXAt c.1 c.2) j i))
      encCtx (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.bool_not.comp ?_
    exact computableInPolyTime_symTraEquivX.comp
      ((((ComputableInPolyTime.fst _ _).fst'.prod (ComputableInPolyTime.snd _ _))).prod
        (ComputableInPolyTime.fst _ _).snd')
  have hweights : ComputableInPolyTime
      (fun c : EVPPInstance × List (List ℕ) =>
        ((List.range c.2.length).filter fun i =>
          (List.range i).all fun j => !(symTraEquivX (simXAt c.1 c.2) j i)).map fun i =>
        let cls := (List.range c.2.length).filter fun j => symTraEquivX (simXAt c.1 c.2) i j
        cls.foldl (fun best j => max best (cls.countP fun k =>
          decide (k = j) || simAAt c.1 c.2 j k)) 0)
      encCtx (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hreps hweight
  have hmaxSat : ComputableInPolyTime
      (fun inst : EVPPInstance =>
        let L := prunedTupleList inst
        symTraIndepCard L.length (simXAt inst L) (simAAt inst L))
      encEVPPInstance encNat :=
    (computableInPolyTime_unary_sum.comp (hweights.comp hctx)).of_enc_eq fun inst => by
      dsimp only [Function.comp_def]
      rw [symTraIndepCard_eq]
  have hratMax : ComputableInPolyTime
      (fun inst : EVPPInstance =>
        let L := prunedTupleList inst
        (symTraIndepCard L.length (simXAt inst L) (simAAt inst L) : ℚ))
      encEVPPInstance encRat :=
    ComputableInPolyTime.rat_natCast.comp hmaxSat
  have hratDen : ComputableInPolyTime
      (fun inst : EVPPInstance => (inst.distinctTuples.length : ℚ))
      encEVPPInstance encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have hcmp : ComputableInPolyTime
      (fun inst : EVPPInstance =>
        let L := prunedTupleList inst
        let maxSat := symTraIndepCard L.length (simXAt inst L) (simAAt inst L)
        decide ((1 : ℚ) - (maxSat : ℚ) / (inst.distinctTuples.length : ℚ) ≤ inst.threshold))
      encEVPPInstance encBool :=
    ComputableInPolyTime.rat_le'
      (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ))
        (ComputableInPolyTime.rat_div' hratMax hratDen))
      (by fun_prop)
  unfold symTraDecider
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (by fun_prop) (by fun_prop)) hcmp

private theorem symTraIndepCard_eq_maxSatisfyingCard {inst : EVPPInstance}
    (hwf : inst.WellFormed) (hsymTra : inst.AllSymTra) :
    let L := prunedTupleList inst
    symTraIndepCard L.length (simXAt inst L) (simAAt inst L) =
      maxSatisfyingCard inst.toPreds (inst.toRelation hwf) (inst.toFD hwf) := by
  intro L
  have hsymTra' := EVPPInstance.allSymTra_iff.mp hsymTra
  have hL_nodup : L.Nodup := inst.nodup_distinctTuples.filter _
  have hL_mem_tuples : ∀ t ∈ L, t ∈ inst.tuples := fun t ht =>
    inst.mem_distinctTuples.mp (List.mem_filter.mp ht).1
  have hL_getD_mem : ∀ i < L.length, L.getD i [] ∈ inst.tuples := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]
    exact hL_mem_tuples _ (List.getElem_mem hi)
  have hL_getD_self : ∀ i < L.length,
      inst.pairSatisfiesBool (L.getD i []) (L.getD i []) = true := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact (List.mem_filter.mp (List.getElem_mem hi)).2
  have hsymX : ∀ i < L.length, ∀ j < L.length,
      simXAt inst L i j = true → simXAt inst L j i = true := by
    intro i hi j hj hij
    simp only [simXAt, List.all_eq_true, FinPredicate.eval_eq_true_iff] at hij ⊢
    intro B hB
    have hBlt := hwf.lhs_lt B hB
    have hp := FinPredicate.isSymm_iff.mp (hsymTra' _ (List.getElem_mem hBlt)).1
    have hrel := hij B hB
    rw [List.getD_eq_getElem _ _ hBlt] at hrel ⊢
    exact hp _ (hwf.tuples_dom _ (hL_getD_mem i hi) B hBlt)
      _ (hwf.tuples_dom _ (hL_getD_mem j hj) B hBlt) hrel
  have htraX : ∀ i < L.length, ∀ j < L.length, ∀ k < L.length,
      simXAt inst L i j = true → simXAt inst L j k = true → simXAt inst L i k = true := by
    intro i hi j hj k hk hij hjk
    simp only [simXAt, List.all_eq_true, FinPredicate.eval_eq_true_iff] at hij hjk ⊢
    intro B hB
    have hBlt := hwf.lhs_lt B hB
    have hp := FinPredicate.isTrans_iff.mp (hsymTra' _ (List.getElem_mem hBlt)).2
    have h1 := hij B hB
    have h2 := hjk B hB
    rw [List.getD_eq_getElem _ _ hBlt] at h1 h2 ⊢
    exact hp _ (hwf.tuples_dom _ (hL_getD_mem i hi) B hBlt)
      _ (hwf.tuples_dom _ (hL_getD_mem j hj) B hBlt)
      _ (hwf.tuples_dom _ (hL_getD_mem k hk) B hBlt) h1 h2
  have hsymA : ∀ i < L.length, ∀ j < L.length,
      simAAt inst L i j = true → simAAt inst L j i = true := by
    intro i hi j hj hij
    simp only [simAAt, FinPredicate.eval_eq_true_iff] at hij ⊢
    have hp := FinPredicate.isSymm_iff.mp (hsymTra' _ (List.getElem_mem hwf.rhs_lt)).1
    rw [List.getD_eq_getElem _ _ hwf.rhs_lt] at hij ⊢
    exact hp _ (hwf.tuples_dom _ (hL_getD_mem i hi) inst.rhs hwf.rhs_lt)
      _ (hwf.tuples_dom _ (hL_getD_mem j hj) inst.rhs hwf.rhs_lt) hij
  have htraA : ∀ i < L.length, ∀ j < L.length, ∀ k < L.length,
      simAAt inst L i j = true → simAAt inst L j k = true → simAAt inst L i k = true := by
    intro i hi j hj k hk hij hjk
    simp only [simAAt, FinPredicate.eval_eq_true_iff] at hij hjk ⊢
    have hp := FinPredicate.isTrans_iff.mp (hsymTra' _ (List.getElem_mem hwf.rhs_lt)).2
    rw [List.getD_eq_getElem _ _ hwf.rhs_lt] at hij hjk ⊢
    exact hp _ (hwf.tuples_dom _ (hL_getD_mem i hi) inst.rhs hwf.rhs_lt)
      _ (hwf.tuples_dom _ (hL_getD_mem j hj) inst.rhs hwf.rhs_lt)
      _ (hwf.tuples_dom _ (hL_getD_mem k hk) inst.rhs hwf.rhs_lt) hij hjk
  have hpruned : ∀ i < L.length, simXAt inst L i i = true → simAAt inst L i i = true := by
    intro i hi hX
    have hsat := hL_getD_self i hi
    rw [inst.pairSatisfiesBool_eq] at hsat
    change !(simXAt inst L i i) || simAAt inst L i i = true at hsat
    rw [hX] at hsat
    simpa using hsat
  rw [← indepNum_symTraGraph_eq_symTraIndepCard L.length (simXAt inst L) (simAAt inst L)
    hsymX htraX hsymA htraA hpruned, maxSatisfyingCard_eq_indepNum_prunedConflictGraph]
  -- Build a graph isomorphism `symTraGraph ≃g prunedConflictGraph`.
  have hmem_pruned : ∀ i : Fin L.length,
      inst.toTuple hwf (L.getD i.1 []) (hL_getD_mem i.1 i.2) ∈
        prunedRelation inst.toPreds (inst.toRelation hwf) (inst.toFD hwf) := by
    intro i
    rw [mem_prunedRelation]
    refine ⟨(inst.mem_toRelation_iff hwf).mpr ⟨L.getD i.1 [], hL_getD_mem i.1 i.2, rfl⟩, ?_⟩
    rw [isCounterexample_iff]
    rintro ⟨hX, hA⟩
    exact hA ((inst.pairSatisfiesBool_eq_true_iff hwf (hL_getD_mem i.1 i.2)
      (hL_getD_mem i.1 i.2)).mp (hL_getD_self i.1 i.2) hX)
  let toFun : Fin L.length →
      {t // t ∈ prunedRelation inst.toPreds (inst.toRelation hwf) (inst.toFD hwf)} :=
    fun i => ⟨inst.toTuple hwf (L.getD i.1 []) (hL_getD_mem i.1 i.2), hmem_pruned i⟩
  have hinj : Function.Injective toFun := by
    intro i j hij
    have ht : L.getD i.1 [] = L.getD j.1 [] :=
      inst.toTuple_inj hwf (hL_getD_mem i.1 i.2) (hL_getD_mem j.1 j.2) (congrArg Subtype.val hij)
    rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at ht
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp ht)
  have hsurj : Function.Surjective toFun := by
    rintro ⟨u, hu⟩
    obtain ⟨huR, hnoce⟩ := mem_prunedRelation.mp hu
    rcases (inst.mem_toRelation_iff hwf).mp huR with ⟨t, ht, rfl⟩
    have hsat_tt : inst.pairSatisfiesBool t t = true := by
      rw [inst.pairSatisfiesBool_eq_true_iff hwf ht ht]
      intro hX
      by_contra hA
      exact hnoce (isCounterexample_iff.mpr ⟨hX, hA⟩)
    have htL : t ∈ L := List.mem_filter.mpr ⟨inst.mem_distinctTuples.mpr ht, hsat_tt⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem htL
    refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
    simp only [toFun]
    congr 1
    rw [List.getD_eq_getElem _ _ hidx]
    exact hget
  let eEquiv := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  have hsymPredX : ∀ B ∈ (inst.toFD hwf).lhs, PredSymm (inst.toPreds B) := by
    intro B _
    rw [predSymm_iff]
    intro x y hxy
    rw [EVPPInstance.toPreds_iff] at hxy ⊢
    exact FinPredicate.isSymm_iff.mp (hsymTra' _ (List.getElem_mem B.2)).1 x.1 x.2 y.1 y.2 hxy
  have hsymPredA : PredSymm (inst.toPreds (inst.toFD hwf).rhs) := by
    rw [predSymm_iff]
    intro x y hxy
    rw [EVPPInstance.toPreds_iff] at hxy ⊢
    exact FinPredicate.isSymm_iff.mp
      (hsymTra' _ (List.getElem_mem (inst.toFD hwf).rhs.2)).1 x.1 x.2 y.1 y.2 hxy
  let eIso : symTraGraph L.length (simXAt inst L) (simAAt inst L) hsymX hsymA ≃g
      prunedConflictGraph inst.toPreds (inst.toRelation hwf) (inst.toFD hwf) :=
    { toEquiv := eEquiv
      map_rel_iff' := by
        intro i j
        rw [prunedConflictGraph_adj_of_symm hsymPredX hsymPredA, symTraGraph_adj]
        change IsCounterexample inst.toPreds (inst.toFD hwf)
            (inst.toTuple hwf (L.getD i.1 []) (hL_getD_mem i.1 i.2))
            (inst.toTuple hwf (L.getD j.1 []) (hL_getD_mem j.1 j.2)) ↔
          i ≠ j ∧ simXAt inst L i.1 j.1 = true ∧ simAAt inst L i.1 j.1 = false
        have hnotPair : IsCounterexample inst.toPreds (inst.toFD hwf)
            (inst.toTuple hwf (L.getD i.1 []) (hL_getD_mem i.1 i.2))
            (inst.toTuple hwf (L.getD j.1 []) (hL_getD_mem j.1 j.2)) ↔
          inst.pairSatisfiesBool (L.getD i.1 []) (L.getD j.1 []) = false := by
          rw [Bool.eq_false_iff, ne_eq, inst.pairSatisfiesBool_eq_true_iff hwf
            (hL_getD_mem i.1 i.2) (hL_getD_mem j.1 j.2), isCounterexample_iff]
          push Not
          rfl
        rw [hnotPair, inst.pairSatisfiesBool_eq]
        change (!(simXAt inst L i.1 j.1) || simAAt inst L i.1 j.1) = false ↔ _
        constructor
        · intro h
          have hXA : simXAt inst L i.1 j.1 = true ∧ simAAt inst L i.1 j.1 = false := by
            cases hx : simXAt inst L i.1 j.1 <;> cases ha : simAAt inst L i.1 j.1 <;> simp_all
          refine ⟨?_, hXA.1, hXA.2⟩
          rintro rfl
          have := hpruned i.1 i.2 hXA.1
          rw [this] at hXA
          exact Bool.noConfusion hXA.2
        · rintro ⟨_, hX, hA⟩
          simp [hX, hA] }
  exact indepNum_eq_of_iso eIso

theorem symTraDecider_eq_true_iff (inst : EVPPInstance) :
    symTraDecider inst = true ↔ inst ∈ EVPP_symTra := by
  rw [mem_EVPP_symTra_iff, mem_EVPP_iff]
  simp only [symTraDecider, Bool.and_eq_true, EVPPInstance.wellFormedBool_eq_true_iff,
    EVPPInstance.allSymTraBool_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hwf, hsymTra⟩, hle⟩
    refine ⟨hsymTra, hwf, ?_⟩
    rw [g3ErrorWithPreds_of_nonempty (inst.toRelation_nonempty hwf),
      inst.card_toRelation hwf, ← symTraIndepCard_eq_maxSatisfyingCard hwf hsymTra]
    exact hle
  · rintro ⟨hsymTra, hwf, hg3⟩
    refine ⟨⟨hwf, hsymTra⟩, ?_⟩
    rw [g3ErrorWithPreds_of_nonempty (inst.toRelation_nonempty hwf),
      inst.card_toRelation hwf, ← symTraIndepCard_eq_maxSatisfyingCard hwf hsymTra] at hg3
    exact hg3

/-- **Theorem 1 (`thm:vpp-ref`, `main.tex:557-559`)**: the problem `EVPP` can be solved in
polynomial time if the predicates used on each attribute are transitive (`tra`) and symmetric
(`sym`). -/
theorem EVPP_symTra_mem_P : EVPP_symTra ∈ P encEVPPInstance :=
  mem_P.mpr ⟨symTraDecider, computableInPolyTime_symTraDecider,
    fun inst => (symTraDecider_eq_true_iff inst).symm⟩

/-- **Classical `EVP` is in `P`** (Section 3, `main.tex:414`): when every attribute uses equality,
`EVP_equality` is solvable in polynomial time as a special case of Theorem 1. -/
theorem EVP_equality_mem_P : EVP_equality ∈ P encEVPPInstance := by
  refine mem_P.mpr ⟨fun inst => inst.allEqualityBool && symTraDecider inst,
    ComputableInPolyTime.bool_and' (by fun_prop) computableInPolyTime_symTraDecider, ?_⟩
  intro inst
  rw [mem_EVP_equality_iff]
  simp only [Bool.and_eq_true, EVPPInstance.allEqualityBool_eq_true_iff,
    symTraDecider_eq_true_iff, mem_EVPP_symTra_iff]
  exact ⟨fun ⟨heq, hevpp⟩ => ⟨heq, heq.allSymTra, hevpp⟩, fun ⟨heq, _, hevpp⟩ => ⟨heq, hevpp⟩⟩

/-! ### Proposition 1 (`prop:total-order`) & Corollary 2 (`cor:total-order`) -/

/-- Row-major `n × n` adjacency word of the directed conflict graph on `inst.distinctTuples`. -/
def conflictBits (inst : EVPPInstance) : List Bool :=
  let L := inst.distinctTuples
  let n := L.length
  (List.range n).flatMap fun i =>
    (List.range n).map fun j => !(inst.pairSatisfiesBool (L.getD i []) (L.getD j []))

/-- Executable polynomial-time decider for `EVPP_lhsTraRhsTotal` (Proposition 1,
`prop:total-order`), reducing comparability-graph MIS to maximum bipartite matching. -/
def lhsTraRhsTotalDecider (inst : EVPPInstance) : Bool :=
  inst.wellFormedBool && inst.lhsTraRhsTotalBool &&
    let n := inst.distinctTuples.length
    let M := BipartitePerfectMatching.maximumMatching (conflictBits inst) n
    let Muniq := selectDistinct M (List.replicate M.length true)
    decide ((1 : ℚ) - ((n - Muniq.length : ℕ) : ℚ) / (n : ℚ) ≤ inst.threshold)

private theorem computableInPolyTime_conflictBits :
    ComputableInPolyTime conflictBits encEVPPInstance encBits := by
  have hlist : ComputableInPolyTime conflictBits encEVPPInstance (encList encBool) := by
    unfold conflictBits
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.bool_not.comp ?_
    have ht1 : ComputableInPolyTime
        (fun q : (EVPPInstance × ℕ) × ℕ => q.1.1.distinctTuples.getD q.1.2 [])
        (encPair (encPair encEVPPInstance encUnary) encUnary) (encList encNat) :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
    have ht2 : ComputableInPolyTime
        (fun q : (EVPPInstance × ℕ) × ℕ => q.1.1.distinctTuples.getD q.2 [])
        (encPair (encPair encEVPPInstance encUnary) encUnary) (encList encNat) :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
    exact EVPPInstance.computableInPolyTime_pairSatisfiesBool.comp
      ((((ComputableInPolyTime.fst _ _).fst').prod ht1).prod ht2)
  exact (bits_encList_polyTime encBool).2.comp hlist

theorem computableInPolyTime_lhsTraRhsTotalDecider :
    ComputableInPolyTime lhsTraRhsTotalDecider encEVPPInstance encBool := by
  have hn : ComputableInPolyTime (fun inst : EVPPInstance => inst.distinctTuples.length)
      encEVPPInstance encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp
      EVPPInstance.computableInPolyTime_distinctTuples
  have hM : ComputableInPolyTime
      (fun inst : EVPPInstance =>
        BipartitePerfectMatching.maximumMatching (conflictBits inst) inst.distinctTuples.length)
      encEVPPInstance BipartitePerfectMatching.encUnaryEdges :=
    (BipartitePerfectMatching.computableInPolyTime_maximumMatching.comp
      (computableInPolyTime_conflictBits.prod hn)).of_enc_eq fun _ => rfl
  have hMlen0 : ComputableInPolyTime
      (fun inst : EVPPInstance =>
        (BipartitePerfectMatching.maximumMatching (conflictBits inst)
          inst.distinctTuples.length).length)
      encEVPPInstance encUnary :=
    ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hM).of_enc_eq
      fun _ => rfl
  have hMmask : ComputableInPolyTime
      (fun inst : EVPPInstance =>
        List.replicate (BipartitePerfectMatching.maximumMatching (conflictBits inst)
          inst.distinctTuples.length).length true)
      encEVPPInstance encBits :=
    hMlen0.of_enc_eq fun _ => rfl
  have hMuniq : ComputableInPolyTime
      (fun inst : EVPPInstance =>
        let M := BipartitePerfectMatching.maximumMatching (conflictBits inst)
          inst.distinctTuples.length
        selectDistinct M (List.replicate M.length true))
      encEVPPInstance BipartitePerfectMatching.encUnaryEdges :=
    ((computableInPolyTime_selectDistinct (encPair encUnary encUnary)).comp
      (hM.prod hMmask)).of_enc_eq fun _ => rfl
  have hMlen : ComputableInPolyTime
      (fun inst : EVPPInstance =>
        let M := BipartitePerfectMatching.maximumMatching (conflictBits inst)
          inst.distinctTuples.length
        (selectDistinct M (List.replicate M.length true)).length)
      encEVPPInstance encUnary :=
    ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hMuniq).of_enc_eq
      fun _ => rfl
  have hnum : ComputableInPolyTime
      (fun inst : EVPPInstance =>
        let n := inst.distinctTuples.length
        let M := BipartitePerfectMatching.maximumMatching (conflictBits inst) n
        let Muniq := selectDistinct M (List.replicate M.length true)
        ((n - Muniq.length : ℕ) : ℚ))
      encEVPPInstance encRat :=
    (ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_sub' hn hMlen))).of_enc_eq fun _ => rfl
  have hden : ComputableInPolyTime
      (fun inst : EVPPInstance => (inst.distinctTuples.length : ℚ))
      encEVPPInstance encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn)
  have hcmp : ComputableInPolyTime
      (fun inst : EVPPInstance =>
        let n := inst.distinctTuples.length
        let M := BipartitePerfectMatching.maximumMatching (conflictBits inst) n
        let Muniq := selectDistinct M (List.replicate M.length true)
        decide ((1 : ℚ) - ((n - Muniq.length : ℕ) : ℚ) / (n : ℚ) ≤ inst.threshold))
      encEVPPInstance encBool :=
    (ComputableInPolyTime.rat_le'
      (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ))
        (ComputableInPolyTime.rat_div' hnum hden))
      (encEVPPInstance_threshold_polyTime ComputableInPolyTime.id')).of_enc_eq fun _ => rfl
  unfold lhsTraRhsTotalDecider
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' EVPPInstance.computableInPolyTime_wellFormedBool
      EVPPInstance.computableInPolyTime_lhsTraRhsTotalBool) hcmp

private theorem conflictBits_getD (inst : EVPPInstance) {u v : ℕ}
    (hu : u < inst.distinctTuples.length) (hv : v < inst.distinctTuples.length) :
    (conflictBits inst).getD (v + inst.distinctTuples.length * u) false =
      !(inst.pairSatisfiesBool
        (inst.distinctTuples.getD u []) (inst.distinctTuples.getD v [])) := by
  let L := inst.distinctTuples
  let n := L.length
  let row : ℕ → List Bool := fun i =>
    (List.range n).map fun j => !(inst.pairSatisfiesBool (L.getD i []) (L.getD j []))
  have hrow_len : ∀ i, (row i).length = n := fun i => by simp [row]
  have hflat_getD : ∀ (m : ℕ) (i j : ℕ), i < m → j < n →
      ((List.range m).flatMap row).getD (j + n * i) false = (row i).getD j false := by
    intro m
    induction m with
    | zero => intro _ _ hi; omega
    | succ m ih =>
      intro i j hi hj
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen_pre : ((List.range m).flatMap row).length = m * n := by
        rw [List.length_flatMap]
        have : (List.range m).map (fun x => (row x).length) = List.replicate m n := by
          apply List.ext_getElem (by simp)
          intro k hk _
          simp [hrow_len]
        rw [this, List.sum_replicate, smul_eq_mul]
      by_cases him : i < m
      · have hlt : j + n * i < ((List.range m).flatMap row).length := by
          rw [hlen_pre]
          have h1 : i + 1 ≤ m := him
          have h2 : n * (i + 1) ≤ m * n := by
            rw [Nat.mul_comm n (i + 1)]
            exact Nat.mul_le_mul_right n h1
          have h3 : n * i + n = n * (i + 1) := by ring
          omega
        rw [List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hlt (by simp)),
          List.getElem_append_left hlt, ← List.getD_eq_getElem _ _ hlt]
        exact ih i j him hj
      · have heqi : i = m := by omega
        subst heqi
        have hge : ((List.range i).flatMap row).length ≤ j + n * i := by
          rw [hlen_pre, Nat.mul_comm]
          omega
        have htot : j + n * i < ((List.range i).flatMap row ++ row i).length := by
          rw [List.length_append, hlen_pre, hrow_len, Nat.mul_comm]
          omega
        rw [List.getD_eq_getElem _ _ htot, List.getElem_append_right hge]
        have hsub : j + n * i - ((List.range i).flatMap row).length = j := by
          rw [hlen_pre, Nat.mul_comm]; omega
        rw [List.getD_eq_getElem _ _ (by rw [hrow_len]; exact hj)]
        simp only [hsub]
  change ((List.range n).flatMap row).getD (v + n * u) false = _
  rw [hflat_getD n u v hu hv, List.getD_eq_getElem _ _ (by rw [hrow_len]; exact hv)]
  simp only [row, List.getElem_map, List.getElem_range]
  rfl

private theorem lhsTraRhsTotal_maxSat_eq {inst : EVPPInstance}
    (hwf : inst.WellFormed) (hlt : inst.LhsTraRhsTotal) :
    let n := inst.distinctTuples.length
    let M := BipartitePerfectMatching.maximumMatching (conflictBits inst) n
    let Muniq := selectDistinct M (List.replicate M.length true)
    n - Muniq.length = maxSatisfyingCard inst.toPreds (inst.toRelation hwf) (inst.toFD hwf) := by
  intro n M Muniq
  have hlt' := EVPPInstance.lhsTraRhsTotal_iff.mp hlt
  let L := inst.distinctTuples
  have hL_nodup : L.Nodup := inst.nodup_distinctTuples
  have hL_mem : ∀ i : Fin n, L.getD i.1 [] ∈ inst.tuples := fun i => by
    rw [List.getD_eq_getElem _ _ i.2]
    exact inst.mem_distinctTuples.mp (List.getElem_mem i.2)
  have htraX : ∀ B ∈ (inst.toFD hwf).lhs, PredTrans (inst.toPreds B) := by
    intro B hB
    rw [predTrans_iff]
    intro x y z hxy hyz
    rw [EVPPInstance.toPreds_iff] at hxy hyz ⊢
    have hB' : B.1 ∈ inst.lhs := (inst.mem_toFD_lhs_iff hwf B).mp hB
    have htr := hlt'.1 B.1 hB'
    rw [List.getD_eq_getElem _ _ B.2] at htr
    exact FinPredicate.isTrans_iff.mp htr x.1 x.2 y.1 y.2 z.1 z.2 hxy hyz
  have htotA : PredTotalOrder (inst.toPreds (inst.toFD hwf).rhs) := by
    have hA := hlt'.2
    rw [List.getD_eq_getElem _ _ hwf.rhs_lt] at hA
    have hA' : (inst.preds[(inst.toFD hwf).rhs]).IsTotalOrder := by
      simpa [inst.toFD_rhs hwf] using hA
    obtain ⟨hpo, htot⟩ := FinPredicate.isTotalOrder_iff.mp hA'
    obtain ⟨hrefl, htr, hasym⟩ := FinPredicate.isPartialOrder_iff.mp hpo
    rw [predTotalOrder_iff, predPartialOrder_iff, predRefl_iff, predTrans_iff, predAntisymm_iff,
      predTotal_iff]
    refine ⟨⟨fun x => ?_, fun x y z hxy hyz => ?_, fun x y hxy hyx => ?_⟩, fun x y => ?_⟩
    · rw [EVPPInstance.toPreds_iff]
      exact FinPredicate.isRefl_iff.mp hrefl x.1 x.2
    · rw [EVPPInstance.toPreds_iff] at hxy hyz ⊢
      exact FinPredicate.isTrans_iff.mp htr x.1 x.2 y.1 y.2 z.1 z.2 hxy hyz
    · rw [EVPPInstance.toPreds_iff] at hxy hyx
      exact Subtype.ext (FinPredicate.isAntisymm_iff.mp hasym x.1 x.2 y.1 y.2 hxy hyx)
    · rw [EVPPInstance.toPreds_iff, EVPPInstance.toPreds_iff]
      exact FinPredicate.isTotal_iff.mp htot x.1 x.2 y.1 y.2
  let ltRel : Fin n → Fin n → Bool := fun u v =>
    BipartitePerfectMatching.graph (conflictBits inst) n (u, v)
  have hlt_eq : ∀ u v : Fin n,
      ltRel u v = true ↔
        IsCounterexample inst.toPreds (inst.toFD hwf)
          (inst.toTuple hwf (L.getD u.1 []) (hL_mem u))
          (inst.toTuple hwf (L.getD v.1 []) (hL_mem v)) := by
    intro u v
    simp only [ltRel, BipartitePerfectMatching.graph, BipartitePerfectMatching.adj]
    rw [conflictBits_getD inst u.2 v.2, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      inst.pairSatisfiesBool_eq_true_iff hwf (hL_mem u) (hL_mem v), isCounterexample_iff]
    push Not
    rfl
  have hirr : ∀ i : Fin n, ltRel i i = false := by
    intro i
    cases h : ltRel i i
    · rfl
    · exact (not_isCounterexample_self_of_refl htotA.refl _ ((hlt_eq i i).mp h)).elim
  have htrans : ∀ i j k : Fin n, ltRel i j = true → ltRel j k = true → ltRel i k = true := by
    intro i j k hij hjk
    have hce1 := (hlt_eq i j).mp hij
    have hce2 := (hlt_eq j k).mp hjk
    rw [hlt_eq i k, isCounterexample_iff]
    refine ⟨fun B hB => (htraX B hB).apply (hce1.lhs_holds hB) (hce2.lhs_holds hB), ?_⟩
    intro hAik
    have hAkj := (htotA.total.apply _ _).resolve_left hce2.not_rhs
    exact hce1.not_rhs (htotA.trans.apply hAik hAkj)
  have hMmax : Cslib.Algorithms.Lean.MaxFlow.IsMaxMatching (fun p : Fin n × Fin n => ltRel p.1 p.2)
      (BipartitePerfectMatching.edgeSet n M) :=
    BipartitePerfectMatching.isMaxMatching_maximumMatching (conflictBits inst) n
  have hMcard : Muniq.length = (BipartitePerfectMatching.edgeSet n M).card := by
    rw [length_selectDistinct_replicate]
    let f : Fin n × Fin n ↪ ℕ × ℕ :=
      ⟨fun e => (e.1.1, e.2.1), fun a b h => Prod.ext (Fin.ext (congrArg Prod.fst h))
        (Fin.ext (congrArg Prod.snd h))⟩
    have hmap : (BipartitePerfectMatching.edgeSet n M).map f = M.toFinset := by
      ext p
      rcases p with ⟨a, b⟩
      simp only [Finset.mem_map, BipartitePerfectMatching.mem_edgeSet, List.mem_toFinset]
      constructor
      · rintro ⟨⟨u, v⟩, huv, heq⟩
        have h1 : u.1 = a := congrArg Prod.fst heq
        have h2 : v.1 = b := congrArg Prod.snd heq
        simpa [h1, h2] using huv
      · intro hab
        have hltab := BipartitePerfectMatching.lt_of_mem_maximumMatching hab
        exact ⟨(⟨a, hltab.1⟩, ⟨b, hltab.2⟩), hab, rfl⟩
    rw [← hmap, Finset.card_map]
  rw [hMcard, ← indepNum_strictOrderGraph_eq_sub_maxMatching ltRel hirr htrans hMmax,
    maxSatisfyingCard_eq_indepNum_undirectedConflictGraph (inst.toRelation hwf) htotA.refl]
  -- Build a graph isomorphism `strictOrderGraph ltRel hirr ≃g undirectedConflictGraph`.
  let toFun : Fin n → {t // t ∈ inst.toRelation hwf} := fun i =>
    ⟨inst.toTuple hwf (L.getD i.1 []) (hL_mem i),
      (inst.mem_toRelation_iff hwf).mpr ⟨L.getD i.1 [], hL_mem i, rfl⟩⟩
  have hinj : Function.Injective toFun := by
    intro i j hij
    have ht := inst.toTuple_inj hwf (hL_mem i) (hL_mem j) (congrArg Subtype.val hij)
    rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at ht
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp ht)
  have hsurj : Function.Surjective toFun := by
    rintro ⟨u, hu⟩
    rcases (inst.mem_toRelation_iff hwf).mp hu with ⟨t, ht, rfl⟩
    have htL : t ∈ L := inst.mem_distinctTuples.mpr ht
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem htL
    refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
    simp only [toFun]
    congr 1
    rw [List.getD_eq_getElem _ _ hidx]
    exact hget
  let eIso : strictOrderGraph ltRel hirr ≃g
      undirectedConflictGraph inst.toPreds (inst.toRelation hwf) (inst.toFD hwf) :=
    { toEquiv := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
      map_rel_iff' := by
        intro u v
        rw [undirectedConflictGraph_adj, strictOrderGraph_adj]
        change (toFun u ≠ toFun v ∧
            (IsCounterexample inst.toPreds (inst.toFD hwf) (toFun u).1 (toFun v).1 ∨
              IsCounterexample inst.toPreds (inst.toFD hwf) (toFun v).1 (toFun u).1)) ↔
          (ltRel u v = true ∨ ltRel v u = true)
        rw [hlt_eq u v, hlt_eq v u]
        simp only [toFun, ne_eq, and_iff_right_iff_imp]
        rintro (h | h) heq
        · have huv : u = v := hinj heq
          subst huv
          exact not_isCounterexample_self_of_refl htotA.refl _ h
        · have huv : u = v := hinj heq
          subst huv
          exact not_isCounterexample_self_of_refl htotA.refl _ h }
  exact indepNum_eq_of_iso eIso

theorem lhsTraRhsTotalDecider_eq_true_iff (inst : EVPPInstance) :
    lhsTraRhsTotalDecider inst = true ↔ inst ∈ EVPP_lhsTraRhsTotal := by
  rw [mem_EVPP_lhsTraRhsTotal_iff, mem_EVPP_iff]
  simp only [lhsTraRhsTotalDecider, Bool.and_eq_true, EVPPInstance.wellFormedBool_eq_true_iff,
    EVPPInstance.lhsTraRhsTotalBool_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hwf, hlt⟩, hle⟩
    refine ⟨hlt, hwf, ?_⟩
    rw [g3ErrorWithPreds_of_nonempty (inst.toRelation_nonempty hwf),
      inst.card_toRelation hwf, ← lhsTraRhsTotal_maxSat_eq hwf hlt]
    exact hle
  · rintro ⟨hlt, hwf, hg3⟩
    refine ⟨⟨hwf, hlt⟩, ?_⟩
    rw [g3ErrorWithPreds_of_nonempty (inst.toRelation_nonempty hwf),
      inst.card_toRelation hwf, ← lhsTraRhsTotal_maxSat_eq hwf hlt] at hg3
    exact hg3

/-- **Proposition 1 (`prop:total-order`, `main.tex:777-781`)**: `EVPP` can be solved in polynomial
time for a functional dependency `X → A` if `φ_B` is transitive for each `B ∈ X` and `φ_A` is a
total order. -/
theorem EVPP_lhsTraRhsTotal_mem_P : EVPP_lhsTraRhsTotal ∈ P encEVPPInstance :=
  mem_P.mpr ⟨lhsTraRhsTotalDecider, computableInPolyTime_lhsTraRhsTotalDecider,
    fun inst => (lhsTraRhsTotalDecider_eq_true_iff inst).symm⟩

/-- **Corollary 2 (`cor:total-order`, `main.tex:839-842`)**: `EVPP` can be solved in polynomial
time if every predicate in `Φ` is a total order. -/
theorem EVPP_totalOrder_mem_P : EVPP_totalOrder ∈ P encEVPPInstance := by
  refine mem_P.mpr ⟨fun inst => inst.allTotalOrderBool && lhsTraRhsTotalDecider inst,
    ComputableInPolyTime.bool_and' (by fun_prop) computableInPolyTime_lhsTraRhsTotalDecider, ?_⟩
  intro inst
  rw [mem_EVPP_totalOrder_iff]
  simp only [Bool.and_eq_true, EVPPInstance.allTotalOrderBool_eq_true_iff,
    lhsTraRhsTotalDecider_eq_true_iff, mem_EVPP_lhsTraRhsTotal_iff]
  constructor
  · rintro ⟨htot, hevpp⟩
    rcases mem_EVPP_iff.mp hevpp with ⟨hwf, hg3⟩
    exact ⟨htot, htot.lhsTraRhsTotal hwf, mem_EVPP_iff.mpr ⟨hwf, hg3⟩⟩
  · rintro ⟨htot, _, hevpp⟩
    exact ⟨htot, hevpp⟩

/-! ### Black-box polynomial-time predicate schemes (Section 4, `main.tex:439`) -/

/-- An instance of `EVPP` for a fixed relation scheme `(Fin d, Φ)` whose predicates are black-box
polynomial-time computable functions `Φ : Fin d → ℕ → ℕ → Bool` on `ℕ`. -/
@[ext]
structure FixedSchemeEVPPInstance where
  /-- Tuples of the relation `r`. -/
  tuples : List (List ℕ)
  /-- Left-hand side attribute indices `X`. -/
  lhs : List ℕ
  /-- Right-hand side attribute index `A`. -/
  rhs : ℕ
  /-- Rational error threshold `k`. -/
  threshold : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `FixedSchemeEVPPInstance`. -/
enc_structure encFixedSchemeEVPPInstance : FixedSchemeEVPPInstance where
  tuples : (encList (encList encNat)),
  lhs : (encList encNat),
  rhs : encNat,
  threshold : encRat

/-- Tabulate a fixed family of predicates `Φ : Fin d → ℕ → ℕ → Bool` on the active domain of the
tuples of `x`, yielding an equivalent finite-predicate `EVPPInstance`. -/
def tabulateFixedScheme {d : ℕ} (Φ : Fin d → ℕ → ℕ → Bool)
    (x : FixedSchemeEVPPInstance) : EVPPInstance where
  preds := (List.finRange d).map fun i =>
    let dom := x.tuples.map fun t => t.getD i.1 0
    let pairs := dom.flatMap fun a => (dom.filter fun b => Φ i a b).map fun b => (a, b)
    ⟨dom, pairs⟩
  tuples := x.tuples
  lhs := x.lhs
  rhs := x.rhs
  threshold := x.threshold

/-- The `EVPP` language for a fixed scheme `(Fin d, Φ)` with predicates on `ℕ`: well-formed
`(r, X → A, k)` over `Fin d` whose $g_3$-error with respect to `Φ` is at most `k`. -/
def EVPPFixedScheme {d : ℕ} (Φ : Fin d → ℕ → ℕ → Bool) : Set FixedSchemeEVPPInstance :=
  {x | tabulateFixedScheme Φ x ∈ EVPP}

/-- Fixed-scheme `EVPP` restricted to a fixed functional dependency `X → A` (Proposition 1). -/
def EVPPFixedSchemeFD {d : ℕ} (Φ : Fin d → ℕ → ℕ → Bool) (X : List ℕ) (A : ℕ) :
    Set FixedSchemeEVPPInstance :=
  {x | x.lhs = X ∧ x.rhs = A ∧ x ∈ EVPPFixedScheme Φ}

private theorem computableInPolyTime_tabulateFixedScheme {d : ℕ}
    (Φ : Fin d → ℕ → ℕ → Bool)
    (hΦ : ∀ i : Fin d, ComputableInPolyTime (fun p : ℕ × ℕ => Φ i p.1 p.2)
      (encPair encNat encNat) encBool) :
    ComputableInPolyTime (tabulateFixedScheme Φ) encFixedSchemeEVPPInstance encEVPPInstance := by
  unfold tabulateFixedScheme
  refine encEVPPInstance_mk_polyTime ?_ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  refine ComputableInPolyTime.mapConst (List.finRange d) fun i _ => ?_
  have hdom : ComputableInPolyTime
      (fun x : FixedSchemeEVPPInstance => x.tuples.map fun t => t.getD i.1 0)
      encFixedSchemeEVPPInstance (encList encNat) :=
    ComputableInPolyTime.mapWithInput (by fun_prop)
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const i.1) 0)
  have hpairs : ComputableInPolyTime
      (fun x : FixedSchemeEVPPInstance =>
        let dom := x.tuples.map fun t => t.getD i.1 0
        dom.flatMap fun a => (dom.filter fun b => Φ i a b).map fun b => (a, b))
      encFixedSchemeEVPPInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hdom ?_
    refine ComputableInPolyTime.mapWithInput ?_
      ((ComputableInPolyTime.fst _ _).snd'.prod (ComputableInPolyTime.snd _ _))
    refine ComputableInPolyTime.filterWithInput
      (hdom.comp (ComputableInPolyTime.fst _ _)) ?_
    exact (hΦ i).comp
      ((ComputableInPolyTime.fst _ _).snd'.prod (ComputableInPolyTime.snd _ _))
  exact encFinPredicate_mk_polyTime hdom hpairs

private theorem mem_tabulate_pairs_iff {d : ℕ} (Φ : Fin d → ℕ → ℕ → Bool)
    (x : FixedSchemeEVPPInstance) (i : Fin d) {a b : ℕ}
    (ha : a ∈ (x.tuples.map fun t => t.getD i.1 0))
    (hb : b ∈ (x.tuples.map fun t => t.getD i.1 0)) :
    (a, b) ∈ ((x.tuples.map fun t => t.getD i.1 0).flatMap fun u =>
      ((x.tuples.map fun t => t.getD i.1 0).filter fun v => Φ i u v).map fun v => (u, v)) ↔
      Φ i a b = true := by
  let dom := x.tuples.map fun t => t.getD i.1 0
  change (a, b) ∈ (dom.flatMap fun u => (dom.filter fun v => Φ i u v).map fun v => (u, v)) ↔ _
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨u, _, v, ⟨_, huv⟩, rfl, rfl⟩
    exact huv
  · intro hab
    exact ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩

/-- **Theorem 1 (black-box polynomial-time predicate version)**: for any fixed relation scheme
`(Fin d, Φ)` with polynomial-time computable symmetric and transitive predicates on `ℕ`,
`EVPPFixedScheme Φ ∈ P`. -/
theorem EVPPFixedScheme_symTra_mem_P {d : ℕ} (Φ : Fin d → ℕ → ℕ → Bool)
    (hΦ : ∀ i : Fin d, ComputableInPolyTime (fun p : ℕ × ℕ => Φ i p.1 p.2)
      (encPair encNat encNat) encBool)
    (hsym : ∀ i : Fin d, PredSymm (fun a b => Φ i a b = true))
    (htra : ∀ i : Fin d, PredTrans (fun a b => Φ i a b = true)) :
    EVPPFixedScheme Φ ∈ P encFixedSchemeEVPPInstance := by
  have hred : PolyTimeReducible encFixedSchemeEVPPInstance encEVPPInstance
      (EVPPFixedScheme Φ) EVPP_symTra := by
    refine ⟨tabulateFixedScheme Φ, computableInPolyTime_tabulateFixedScheme Φ hΦ, fun x => ?_⟩
    rw [mem_EVPP_symTra_iff]
    simp only [EVPPFixedScheme, Set.mem_ofPred_eq, iff_and_self]
    intro _
    rw [EVPPInstance.allSymTra_iff]
    intro p hp
    simp only [tabulateFixedScheme, List.mem_map, List.mem_finRange, true_and] at hp
    rcases hp with ⟨i, rfl⟩
    rw [FinPredicate.isSymm_iff, FinPredicate.isTrans_iff]
    refine ⟨fun a ha b hb hab => ?_, fun a ha b hb c hc hab hbc => ?_⟩
    · rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i hb ha]
      rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i ha hb] at hab
      exact (hsym i).apply hab
    · rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i ha hc]
      rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i ha hb] at hab
      rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i hb hc] at hbc
      exact (htra i).apply hab hbc
  exact hred.mem_P EVPP_symTra_mem_P

/-- **Proposition 1 (black-box polynomial-time predicate version)**: for any fixed relation scheme
`(Fin d, Φ)` with polynomial-time predicates and a fixed FD `X → A` where `Φ B` is transitive for
all `B ∈ X` and `Φ A` is a total order, `EVPPFixedSchemeFD Φ X A ∈ P`. -/
theorem EVPPFixedSchemeFD_lhsTraRhsTotal_mem_P {d : ℕ} (Φ : Fin d → ℕ → ℕ → Bool)
    (hΦ : ∀ i : Fin d, ComputableInPolyTime (fun p : ℕ × ℕ => Φ i p.1 p.2)
      (encPair encNat encNat) encBool)
    (X : List ℕ) (A : ℕ) (hA : A < d) (hX : ∀ B ∈ X, B < d)
    (htraX : ∀ B (hB : B ∈ X), PredTrans (fun a b => Φ ⟨B, hX B hB⟩ a b = true))
    (htotA : PredTotalOrder (fun a b => Φ ⟨A, hA⟩ a b = true)) :
    EVPPFixedSchemeFD Φ X A ∈ P encFixedSchemeEVPPInstance := by
  let f : FixedSchemeEVPPInstance → EVPPInstance := fun x =>
    if decide (x.lhs = X) && decide (x.rhs = A) then tabulateFixedScheme Φ x else default
  have hf : ComputableInPolyTime f encFixedSchemeEVPPInstance encEVPPInstance := by
    have hcond : ComputableInPolyTime
        (fun x : FixedSchemeEVPPInstance => decide (x.lhs = X) && decide (x.rhs = A))
        encFixedSchemeEVPPInstance encBool :=
      ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.decide_eq' (encB := encList encNat) (by fun_prop)
          (ComputableInPolyTime.const X))
        (ComputableInPolyTime.decide_eq' (encB := encNat) (by fun_prop)
          (ComputableInPolyTime.const A))
    exact hcond.ite (computableInPolyTime_tabulateFixedScheme Φ hΦ) (ComputableInPolyTime.const _)
  have hdef_not : (default : EVPPInstance) ∉ EVPP_lhsTraRhsTotal := by
    intro h
    rcases mem_EVPP_iff.mp (mem_EVPP_lhsTraRhsTotal_iff.mp h).2 with ⟨hwf, _⟩
    exact hwf.tuples_ne_nil rfl
  have hpred_eq : ∀ (x : FixedSchemeEVPPInstance) (i : Fin d),
      (tabulateFixedScheme Φ x).preds[i.1]'(by simp [tabulateFixedScheme, i.2]) =
        { dom := x.tuples.map fun t => t.getD i.1 0
          pairs := (x.tuples.map fun t => t.getD i.1 0).flatMap fun a =>
            ((x.tuples.map fun t => t.getD i.1 0).filter fun b => Φ i a b).map fun b =>
              (a, b) } := by
    intro x i
    simp only [tabulateFixedScheme, List.getElem_map, List.getElem_finRange]
    rfl
  have hred : PolyTimeReducible encFixedSchemeEVPPInstance encEVPPInstance
      (EVPPFixedSchemeFD Φ X A) EVPP_lhsTraRhsTotal := by
    refine ⟨f, hf, fun x => ?_⟩
    by_cases hXA : x.lhs = X ∧ x.rhs = A
    · have hc : (decide (x.lhs = X) && decide (x.rhs = A)) = true := by simp [hXA]
      have hfx : f x = tabulateFixedScheme Φ x := by simp only [f, hc, ↓reduceIte]
      rw [hfx, mem_EVPP_lhsTraRhsTotal_iff]
      simp only [EVPPFixedSchemeFD, EVPPFixedScheme, Set.mem_ofPred_eq, hXA, true_and, iff_and_self]
      intro _
      rw [EVPPInstance.lhsTraRhsTotal_iff]
      refine ⟨fun B hB => ?_, ?_⟩
      · have hB' : B ∈ X := hXA.1 ▸ hB
        have hBlt : B < (tabulateFixedScheme Φ x).preds.length := by
          simp [tabulateFixedScheme, hX B hB']
        rw [List.getD_eq_getElem _ _ hBlt, hpred_eq x ⟨B, hX B hB'⟩, FinPredicate.isTrans_iff]
        intro a ha b hb c hc hab hbc
        rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x ⟨B, hX B hB'⟩ ha hc]
        rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x ⟨B, hX B hB'⟩ ha hb] at hab
        rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x ⟨B, hX B hB'⟩ hb hc] at hbc
        exact (htraX B hB').apply hab hbc
      · have hrr : (tabulateFixedScheme Φ x).rhs = A := hXA.2
        have hAlt : A < (tabulateFixedScheme Φ x).preds.length := by
          simp [tabulateFixedScheme, hA]
        rw [hrr, List.getD_eq_getElem _ _ hAlt, hpred_eq x ⟨A, hA⟩]
        rw [FinPredicate.isTotalOrder_iff, FinPredicate.isPartialOrder_iff, FinPredicate.isRefl_iff,
          FinPredicate.isTrans_iff, FinPredicate.isAntisymm_iff, FinPredicate.isTotal_iff]
        refine ⟨⟨fun a ha => ?_, fun a ha b hb c hc hab hbc => ?_,
          fun a ha b hb hab hba => ?_⟩, fun a ha b hb => ?_⟩
        · rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x ⟨A, hA⟩ ha ha]
          exact htotA.refl.apply a
        · rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x ⟨A, hA⟩ ha hc]
          rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x ⟨A, hA⟩ ha hb] at hab
          rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x ⟨A, hA⟩ hb hc] at hbc
          exact htotA.trans.apply hab hbc
        · rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x ⟨A, hA⟩ ha hb] at hab
          rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x ⟨A, hA⟩ hb ha] at hba
          exact htotA.antisymm.apply hab hba
        · rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x ⟨A, hA⟩ ha hb,
            FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x ⟨A, hA⟩ hb ha]
          exact htotA.total.apply a b
    · have hc : (decide (x.lhs = X) && decide (x.rhs = A)) = false := by
        simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
        intro h1 h2; exact hXA ⟨h1, h2⟩
      have hfx : f x = default := by simp only [f, hc, Bool.false_eq_true, ↓reduceIte]
      rw [hfx]
      simp only [EVPPFixedSchemeFD, Set.mem_ofPred_eq]
      exact ⟨fun h => (hXA ⟨h.1, h.2.1⟩).elim, fun h => (hdef_not h).elim⟩
  exact hred.mem_P EVPP_lhsTraRhsTotal_mem_P

/-- **Corollary 2 (black-box polynomial-time predicate version)**: for any fixed relation scheme
`(Fin d, Φ)` with polynomial-time computable total-order predicates on `ℕ`,
`EVPPFixedScheme Φ ∈ P`. -/
theorem EVPPFixedScheme_totalOrder_mem_P {d : ℕ} (Φ : Fin d → ℕ → ℕ → Bool)
    (hΦ : ∀ i : Fin d, ComputableInPolyTime (fun p : ℕ × ℕ => Φ i p.1 p.2)
      (encPair encNat encNat) encBool)
    (htot : ∀ i : Fin d, PredTotalOrder (fun a b => Φ i a b = true)) :
    EVPPFixedScheme Φ ∈ P encFixedSchemeEVPPInstance := by
  have hred : PolyTimeReducible encFixedSchemeEVPPInstance encEVPPInstance
      (EVPPFixedScheme Φ) EVPP_totalOrder := by
    refine ⟨tabulateFixedScheme Φ, computableInPolyTime_tabulateFixedScheme Φ hΦ, fun x => ?_⟩
    rw [mem_EVPP_totalOrder_iff]
    simp only [EVPPFixedScheme, Set.mem_ofPred_eq, iff_and_self]
    intro _
    rw [EVPPInstance.allTotalOrder_iff]
    intro p hp
    simp only [tabulateFixedScheme, List.mem_map, List.mem_finRange, true_and] at hp
    rcases hp with ⟨i, rfl⟩
    rw [FinPredicate.isTotalOrder_iff, FinPredicate.isPartialOrder_iff, FinPredicate.isRefl_iff,
      FinPredicate.isTrans_iff, FinPredicate.isAntisymm_iff, FinPredicate.isTotal_iff]
    refine ⟨⟨fun a ha => ?_, fun a ha b hb c hc hab hbc => ?_,
      fun a ha b hb hab hba => ?_⟩, fun a ha b hb => ?_⟩
    · rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i ha ha]
      exact (htot i).refl.apply a
    · rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i ha hc]
      rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i ha hb] at hab
      rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i hb hc] at hbc
      exact (htot i).trans.apply hab hbc
    · rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i ha hb] at hab
      rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i hb ha] at hba
      exact (htot i).antisymm.apply hab hba
    · rw [FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i ha hb,
        FinPredicate.rel_iff, mem_tabulate_pairs_iff Φ x i hb ha]
      exact (htot i).total.apply a b
  exact hred.mem_P EVPP_totalOrder_mem_P

end Papers.arxiv_2306_09006
