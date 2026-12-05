module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.MultiEdgeCover
public import Papers.arxiv_2311_17010.PolyTimeEdgeCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificate for Multigraph Minimum `N`-Edge Cover

Certifies `solveMultiNEdgeCoverTable` under `Turing.MultiTapeTM.ComputableInPolyTime` and proves
exact 1:1 equivalence with `solveMultiNEdgeCover`.

## Main definitions

* `Papers.arxiv_2311_17010.encWeightedEdge`: encoding of a weighted multigraph edge `(u, v, w)`.
* `Papers.arxiv_2311_17010.bestPosMultiIdx`: cheapest positive-cost edge index between `{u, v}`.
* `Papers.arxiv_2311_17010.solveMultiNEdgeCoverTable`: polynomial-time executable multigraph
  Minimum `N`-Edge Cover solver on binary `ℤ` edge costs.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_solveMultiNEdgeCoverTable`,
  `Papers.arxiv_2311_17010.solveMultiNEdgeCoverTable_eq`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

/-- Encoding of a weighted multigraph edge `(u, v, w) : ℕ × ℕ × ℤ`. -/
abbrev encWeightedEdge : (ℕ × ℕ × ℤ) ↪ List Bool :=
  encPair encUnary (encPair encUnary encIntBin)

private lemma polyEqME {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB :=
  (funext h) ▸ hf

private lemma anyPairME {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {p : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).any fun a => p (x, a)) encIn encBool :=
  anyWithInput (test := fun x a => p (x, a)) hlist hp

private lemma filterPairME {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {p : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).filter fun a => p (x, a)) encIn (encList encA) :=
  filterWithInput (test := fun x a => p (x, a)) hlist hp

private lemma mapPairME {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {list : γ → List α} {f : γ × α → β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (list x).map fun a => f (x, a)) encIn (encList encB) :=
  mapWithInput (f := fun x a => f (x, a)) hlist hf

private lemma optionElimPairME {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {opt : γ → Option α} {fb : γ → β} {f : γ × α → β}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    (hfb : ComputableInPolyTime fb encIn encB)
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (opt x).elim (fb x) fun a => f (x, a)) encIn encB :=
  optionElimWithInput (body := fun x a => f (x, a)) hopt hfb hf

private lemma optionMapPairME {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {opt : γ → Option α} {f : γ × α → β}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (opt x).map fun a => f (x, a)) encIn (encOption encB) :=
  computableInPolyTime_optionMapWithInput (f := fun x a => f (x, a)) hopt hf

/-- Single-step table reducer selecting a cheapest positive-cost edge incident to `{u, v}`. -/
@[expose] def bestPosMultiStep (par : List (ℕ × ℕ × ℤ) × ℕ × ℕ) (acc : Option ℕ) (i : ℕ) :
    Option ℕ :=
  let e := par.1.getD i (0, 0, 0)
  if ((e.1 == par.2.1 && e.2.1 == par.2.2) || (e.1 == par.2.2 && e.2.1 == par.2.1)) &&
      decide (0 < e.2.2) then
    acc.elim (some i) fun j =>
      if e.2.2 < (par.1.getD j (0, 0, 0)).2.2 then some i else some j
  else acc

/-- Index of a cheapest positive-cost edge between `{u, v}` in `edges`, or `none`. -/
@[expose] def bestPosMultiIdx (edges : List (ℕ × ℕ × ℤ)) (u v : ℕ) : Option ℕ :=
  (List.range edges.length).foldl (bestPosMultiStep (edges, u, v)) none

/-- Polynomial-time table-level multigraph Minimum `N`-Edge Cover solver returning the list of
selected edge indices. -/
@[expose] def solveMultiNEdgeCoverTable (n : ℕ) (edges : List (ℕ × ℕ × ℤ)) (req : List Bool) :
    Option (List ℕ) :=
  let negIdx := (List.range edges.length).filter fun i =>
    decide ((edges.getD i (0, 0, 0)).2.2 ≤ 0)
  let adj := (List.range n).map fun u =>
    (List.range n).map fun v => decide (u ≠ v) && (bestPosMultiIdx edges u v).isSome
  let req' := (List.range n).map fun v =>
    req.getD v false &&
      !(negIdx.any fun i =>
        let e := edges.getD i (0, 0, 0); e.1 == v || e.2.1 == v)
  let cost := (List.range n).map fun u =>
    (List.range n).map fun v =>
      (bestPosMultiIdx edges u v).elim 0 fun i => (edges.getD i (0, 0, 0)).2.2
  (solveNEdgeCoverTable adj req' cost).map fun fPos =>
    (List.range edges.length).filter fun i =>
      negIdx.contains i || fPos.any fun e => bestPosMultiIdx edges e.1 e.2 == some i

private lemma computableInPolyTime_bestPosMultiIdx :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ × ℤ) × ℕ × ℕ => bestPosMultiIdx p.1 p.2.1 p.2.2)
      (encPair (encList encWeightedEdge) (encPair encUnary encUnary)) (encOption encUnary) := by
  let encPar := encPair (encList encWeightedEdge) (encPair encUnary encUnary)
  have hedges : ComputableInPolyTime (fun p : _ × _ => p.1) encPar (encList encWeightedEdge) :=
    fst (encList encWeightedEdge) (encPair encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun q : ((List (ℕ × ℕ × ℤ) × ℕ × ℕ) × Option ℕ) × ℕ => bestPosMultiStep q.1.1 q.1.2 q.2)
      (encPair (encPair encPar (encOption encUnary)) encUnary) (encOption encUnary) := by
    let encQ := encPair (encPair encPar (encOption encUnary)) encUnary
    have hpar := (fst encPar (encOption encUnary)).comp
      (fst (encPair encPar (encOption encUnary)) encUnary)
    have hacc := (snd encPar (encOption encUnary)).comp
      (fst (encPair encPar (encOption encUnary)) encUnary)
    have hi := snd (encPair encPar (encOption encUnary)) encUnary
    have heList := (fst (encList encWeightedEdge) (encPair encUnary encUnary)).comp hpar
    have hu := (fst encUnary encUnary).comp ((snd (encList encWeightedEdge) _).comp hpar)
    have hv := (snd encUnary encUnary).comp ((snd (encList encWeightedEdge) _).comp hpar)
    have he := listGetDWithInput heList hi (0, 0, 0)
    have he1 := (fst encUnary (encPair encUnary encIntBin)).comp he
    have he2 := (fst encUnary encIntBin).comp ((snd encUnary (encPair encUnary encIntBin)).comp he)
    have hew := (snd encUnary encIntBin).comp ((snd encUnary (encPair encUnary encIntBin)).comp he)
    have hcond := bool_and.comp
      ((bool_or.comp
        ((bool_and.comp ((unary_beq he1 hu).prod (unary_beq he2 hv))).prod
         (bool_and.comp ((unary_beq he1 hv).prod (unary_beq he2 hu))))).prod
        (intBin_lt' (const (0 : ℤ)) hew))
    have hew' := hew.comp (fst encQ encUnary)
    have hj := snd encQ encUnary
    have hej := listGetDWithInput (heList.comp (fst encQ encUnary)) hj (0, 0, 0)
    have hejw := (snd encUnary encIntBin).comp
      ((snd encUnary (encPair encUnary encIntBin)).comp hej)
    have hbody0 := ComputableInPolyTime.ite (intBin_lt' hew' hejw)
      ((optionSome encUnary).comp (hi.comp (fst encQ encUnary)))
      ((optionSome encUnary).comp hj)
    have helim := optionElimWithInput
      (body := fun q j =>
        (if decide ((q.1.1.1.getD q.2 (0, 0, 0)).2.2 < (q.1.1.1.getD j (0, 0, 0)).2.2) = true
         then some q.2 else some j))
      hacc ((optionSome encUnary).comp hi)
      (polyEqME hbody0 fun _ => rfl)
    exact polyEqME (ComputableInPolyTime.ite hcond helim hacc) fun q => by
      simp only [bestPosMultiStep, Function.comp_apply, decide_eq_true_eq]
  exact (foldlWith_spec (encIn := encPar) (encP := encPar) (encA := encUnary)
    (encB := encOption encUnary) (encL := encList encUnary)
    (par := id) (list := fun p => List.range p.1.length) (init := fun _ => none)
    (step := bestPosMultiStep) id' (unary_range' ((length_list encWeightedEdge).comp hedges))
    (const (encOut := encOption encUnary) none) hstep
    (fun p _ st => ∀ i, st = some i → i < p.1.length)
    (fun _ _ h => by cases h)
    (fun p _ st i hpref hst => by
      have hi_lt : i < p.1.length := List.mem_range.mp (hpref.subset (by simp))
      unfold bestPosMultiStep; dsimp only
      split_ifs
      · cases st with
        | none => intro x hx; cases Option.some.inj hx; exact hi_lt
        | some j =>
          simp only [Option.elim_some]
          split_ifs
          · intro x hx; cases Option.some.inj hx; exact hi_lt
          · intro x hx; cases Option.some.inj hx; exact hst j rfl
      · exact hst)
    (size := fun p => (encPar p).length + 1)
    (by
      refine PolyBounded.of_forall_le 2 1 fun p => ?_
      have : ((encPar p).length + 1) ^ 1 = (encPar p).length + 1 := pow_one _
      omega)
    (fun p _ st _ hst => by
      cases st with
      | none => simp [encOption_none]
      | some i =>
        have hi_lt := hst i rfl
        have hlen : p.1.length ≤ (encPar p).length := by
          have h1 := SizedListEncoding.length_le (encA := encWeightedEdge)
            (encL := encList encWeightedEdge) p.1
          have h2 : (encList encWeightedEdge p.1).length ≤ (encPar p).length := by
            simp only [encPar, length_encPair]; omega
          omega
        simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
        omega)).1

/-- `solveMultiNEdgeCoverTable` is computable in polynomial time. -/
theorem computableInPolyTime_solveMultiNEdgeCoverTable :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ × ℤ) × List Bool => solveMultiNEdgeCoverTable p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encWeightedEdge) (encList encBool)))
      (encOption (encList encUnary)) := by
  let encIn := encPair encUnary (encPair (encList encWeightedEdge) (encList encBool))
  have hn := fst encUnary (encPair (encList encWeightedEdge) (encList encBool))
  have hedges := (fst (encList encWeightedEdge) (encList encBool)).comp (snd encUnary _)
  have hreq := (snd (encList encWeightedEdge) (encList encBool)).comp (snd encUnary _)
  have hnegIdx := filterPairME (unary_range' ((length_list encWeightedEdge).comp hedges))
    (intBin_le'
      ((snd encUnary encIntBin).comp
        ((snd encUnary (encPair encUnary encIntBin)).comp
          (listGetDWithInput (hedges.comp (fst encIn encUnary)) (snd encIn encUnary) (0, 0, 0))))
      (const (0 : ℤ)))
  let encU := encPair encIn encUnary
  let encUV := encPair encU encUnary
  have he2 := hedges.comp ((fst encIn encUnary).comp (fst encU encUnary))
  have hu2 := (snd encIn encUnary).comp (fst encU encUnary)
  have hv2 := snd encU encUnary
  have hadj := mapPairME (unary_range' hn)
    (mapPairME (unary_range' (hn.comp (fst encIn encUnary)))
      (bool_and.comp
        ((bool_not.comp (unary_eq' hu2 hv2)).prod
          (optionIsSome (computableInPolyTime_bestPosMultiIdx.comp (he2.prod (hu2.prod hv2)))))))
  have hreq1 := hreq.comp (fst encIn encUnary)
  have hedges1 := hedges.comp (fst encIn encUnary)
  have hneg1 := hnegIdx.comp (fst encIn encUnary)
  have hv1 := snd encIn encUnary
  have heV := listGetDWithInput (hedges1.comp (fst encU encUnary)) (snd encU encUnary) (0, 0, 0)
  have he1V := (fst encUnary (encPair encUnary encIntBin)).comp heV
  have he2V := (fst encUnary encIntBin).comp ((snd encUnary (encPair encUnary encIntBin)).comp heV)
  have hanyV := anyPairME hneg1
    (bool_or.comp ((unary_beq he1V (hv1.comp (fst encU encUnary))).prod
      (unary_beq he2V (hv1.comp (fst encU encUnary)))))
  have hreq' := mapPairME (unary_range' hn)
    (bool_and.comp ((listGetDWithInput hreq1 hv1 false).prod (bool_not.comp hanyV)))
  have hcost := mapPairME (unary_range' hn)
    (mapPairME (unary_range' (hn.comp (fst encIn encUnary)))
      (optionElimPairME (computableInPolyTime_bestPosMultiIdx.comp (he2.prod (hu2.prod hv2)))
        (const (0 : ℤ))
        ((snd encUnary encIntBin).comp ((snd encUnary (encPair encUnary encIntBin)).comp
          (listGetDWithInput (he2.comp (fst encUV encUnary)) (snd encUV encUnary) (0, 0, 0))))))
  have hsol := computableInPolyTime_solveNEdgeCoverTable.comp (hadj.prod (hreq'.prod hcost))
  let encF := encPair encIn encEdgeList
  let encFI := encPair encF encUnary
  have hedgesF := hedges.comp (fst encIn encEdgeList)
  have hnegF := hnegIdx.comp (fst encIn encEdgeList)
  have hfPos := snd encIn encEdgeList
  have hedgesFI := hedgesF.comp (fst encF encUnary)
  have hnegFI := hnegF.comp (fst encF encUnary)
  have hfPosFI := hfPos.comp (fst encF encUnary)
  have hiFI := snd encF encUnary
  have hanyF := anyPairME hfPosFI
    (beq (computableInPolyTime_bestPosMultiIdx.comp
        ((hedgesFI.comp (fst encFI encEdge)).prod (snd encFI encEdge)))
      ((optionSome encUnary).comp (hiFI.comp (fst encFI encEdge))))
  have hres := optionMapPairME hsol
    (filterPairME (unary_range' ((length_list encWeightedEdge).comp hedgesF))
      (bool_or.comp ((computableInPolyTime_listContains hnegFI hiFI).prod hanyF)))
  exact polyEqME hres fun _ => by
    simp only [solveMultiNEdgeCoverTable, Function.comp_apply, decide_not]

private lemma solveNEdgeCover_cast_eq {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (G₁ : SimpleGraph (Fin n₁)) [d1 : DecidableRel G₁.Adj] (R₁ : Finset (Fin n₁))
    (c₁ : Sym2 (Fin n₁) → ℤ)
    (G₂ : SimpleGraph (Fin n₂)) [d2 : DecidableRel G₂.Adj] (R₂ : Finset (Fin n₂))
    (c₂ : Sym2 (Fin n₂) → ℤ)
    (hG : ∀ u v : Fin n₁, G₁.Adj u v ↔ G₂.Adj (u.cast hn) (v.cast hn))
    (hR : ∀ v : Fin n₁, v ∈ R₁ ↔ v.cast hn ∈ R₂)
    (hc : ∀ u v : Fin n₁, c₁ s(u, v) = c₂ s(u.cast hn, v.cast hn)) :
    (@solveNEdgeCover ⟨n₁, G₁, R₁, c₁⟩ d1).map (fun F => F.image (Sym2.map (Fin.cast hn))) =
      @solveNEdgeCover ⟨n₂, G₂, R₂, c₂⟩ d2 := by
  subst hn
  have hGeq : G₁ = G₂ := SimpleGraph.ext (funext fun u => funext fun v => propext (hG u v))
  have hReq : R₁ = R₂ := by ext v; exact hR v
  have hceq : c₁ = c₂ := funext fun e => Sym2.ind (fun u v => hc u v) e
  subst hGeq; subst hReq; subst hceq
  obtain rfl : d1 = d2 := Subsingleton.elim _ _
  cases @solveNEdgeCover ⟨n₁, G₁, R₁, c₁⟩ d1 with
  | none => simp
  | some F => simp [Finset.image_id]

/-- Exact 1:1 correspondence between `solveMultiNEdgeCoverTable` and `solveMultiNEdgeCover` on any
`MultiNEdgeCoverInstance M`. -/
theorem solveMultiNEdgeCoverTable_eq (M : MultiNEdgeCoverInstance) :
    let edgesT := M.edges.map fun e => (e.1.1, e.2.1.1, e.2.2)
    let reqT := (List.range M.n).map fun v =>
      if h : v < M.n then decide (⟨v, h⟩ ∈ M.req) else false
    (solveMultiNEdgeCoverTable M.n edgesT reqT).map (fun idxs =>
      (idxs.filterMap fun i => if h : i < M.edges.length then some ⟨i, h⟩ else none).toFinset) =
      solveMultiNEdgeCover M := by
  let edgesT := M.edges.map fun e => (e.1.1, e.2.1.1, e.2.2)
  let reqT := (List.range M.n).map fun v =>
    if h : v < M.n then decide (⟨v, h⟩ ∈ M.req) else false
  have hlenE : edgesT.length = M.edges.length := List.length_map _
  have hgetE : ∀ i : Fin M.edges.length,
      edgesT.getD i.1 (0, 0, 0) = ((M.edges[i]).1.1, (M.edges[i]).2.1.1, (M.edges[i]).2.2) := by
    intro i
    rw [getD_eq_getElem_of_lt _ _ _ (by rw [hlenE]; exact i.2)]
    simp [edgesT]
  have hbp : ∀ u v : Fin M.n, bestPosMultiIdx edgesT u.1 v.1 =
    (bestPosEdgeIdx M u v).map Fin.val := by
    intro u v
    have hfinRange : (List.finRange M.edges.length).map Fin.val = List.range M.edges.length :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    unfold bestPosMultiIdx; simp only [bestPosEdgeIdx_eq]
    rw [hlenE, ← hfinRange]
    have haux : ∀ (is : List (Fin M.edges.length)) (acc : Option (Fin M.edges.length)),
        (is.map Fin.val).foldl (bestPosMultiStep (edgesT, u.1, v.1)) (acc.map Fin.val) =
        (is.foldl (bestPosEdgeStep M u v) acc).map Fin.val := by
      intro is; induction is with
      | nil => intro acc; rfl
      | cons i rest ih =>
        intro acc; simp only [List.map_cons, List.foldl_cons]
        have hstep : bestPosMultiStep (edgesT, u.1, v.1) (acc.map Fin.val) i.1 =
            (bestPosEdgeStep M u v acc i).map Fin.val := by
          unfold bestPosMultiStep; simp only [bestPosEdgeStep_eq]
          rw [hgetE i]
          have hcond : ((((M.edges[i]).1.1 == u.1 && (M.edges[i]).2.1.1 == v.1) ||
              ((M.edges[i]).1.1 == v.1 && (M.edges[i]).2.1.1 == u.1)) &&
              decide (0 < (M.edges[i]).2.2)) = true ↔
              s((M.edges[i]).1, (M.edges[i]).2.1) = s(u, v) ∧ 0 < (M.edges[i]).2.2 := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
              Sym2.eq_iff, Fin.ext_iff]
          by_cases hc : s((M.edges[i]).1, (M.edges[i]).2.1) = s(u, v) ∧ 0 < (M.edges[i]).2.2
          · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
            cases acc with
            | none => rfl
            | some j =>
              simp only [Option.map_some, Option.elim_some, hgetE j]
              split_ifs <;> rfl
          · have hcf : ((((M.edges[i]).1.1 == u.1 && (M.edges[i]).2.1.1 == v.1) ||
                ((M.edges[i]).1.1 == v.1 && (M.edges[i]).2.1.1 == u.1)) &&
                decide (0 < (M.edges[i]).2.2)) = false :=
              Bool.eq_false_iff.mpr fun h => hc (hcond.mp h)
            rw [ite_eq_right (by rw [hcf]; decide), ite_eq_right hc]
        rw [hstep]; exact ih _
    exact haux (List.finRange M.edges.length) none
  let negIdx := (List.range edgesT.length).filter fun i =>
    decide ((edgesT.getD i (0, 0, 0)).2.2 ≤ 0)
  let adj := (List.range M.n).map fun u =>
    (List.range M.n).map fun v => decide (u ≠ v) && (bestPosMultiIdx edgesT u v).isSome
  let req' := (List.range M.n).map fun v =>
    reqT.getD v false &&
      !(negIdx.any fun i => let e := edgesT.getD i (0, 0, 0); e.1 == v || e.2.1 == v)
  let cost := (List.range M.n).map fun u =>
    (List.range M.n).map fun v =>
      (bestPosMultiIdx edgesT u v).elim 0 fun i => (edgesT.getD i (0, 0, 0)).2.2
  have hadj_len : adj.length = M.n := by simp [adj]
  have hneg_mem : ∀ i : Fin M.edges.length, i.1 ∈ negIdx ↔ i ∈ negMultiEdgeIndices M := fun i => by
    simp only [negIdx, negMultiEdgeIndices_eq, List.mem_filter, List.mem_range, hlenE, i.2,
      true_and,
      decide_eq_true_eq, hgetE i, Finset.mem_filter, Finset.mem_univ]
  have hG : ∀ u v : Fin adj.length,
      (tableNEdgeCoverInst adj req' cost).graph.Adj u v ↔
        (multiToSimpleInst M).graph.Adj (u.cast hadj_len) (v.cast hadj_len) := by
    intro u v
    have hu : u.1 < M.n := by rw [← hadj_len]; exact u.2
    have hv : v.1 < M.n := by rw [← hadj_len]; exact v.2
    simp only [tableSimpleGraph_adj, adjAt_eq, adj,
      getD_map_range _ _ _ _ hu, getD_map_range _ _ _ _ hv, Bool.and_eq_true, decide_eq_true_eq]
    have hbp_uv : bestPosMultiIdx edgesT u.1 v.1 =
        (bestPosEdgeIdx M (u.cast hadj_len) (v.cast hadj_len)).map Fin.val :=
      hbp (u.cast hadj_len) (v.cast hadj_len)
    have hbp_vu : bestPosMultiIdx edgesT v.1 u.1 =
        (bestPosEdgeIdx M (v.cast hadj_len) (u.cast hadj_len)).map Fin.val :=
      hbp (v.cast hadj_len) (u.cast hadj_len)
    rw [hbp_uv, hbp_vu]
    simp only [Option.isSome_map]
    constructor
    · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · exact h
      · rw [bestPosEdgeIdx_symm] at h; exact h
    · intro h
      have hne : u ≠ v := by
        intro hEq; subst hEq
        cases hbi : bestPosEdgeIdx M (u.cast hadj_len) (u.cast hadj_len) with
        | none => rw [hbi] at h; cases h
        | some idx =>
          have h1 := ((bestPosEdgeIdx_spec M (u.cast hadj_len) (u.cast hadj_len)).1 idx hbi).1
          rw [Sym2.eq_iff] at h1
          have hnl := M.no_loops (M.edges[idx]) (List.getElem_mem _)
          rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact hnl (a.trans b.symm)
      exact ⟨hne, Or.inl ⟨Fin.val_ne_of_ne hne, h⟩⟩
  have hR : ∀ v : Fin adj.length,
      v ∈ (tableNEdgeCoverInst adj req' cost).req ↔
        v.cast hadj_len ∈ (multiToSimpleInst M).req := by
    intro v
    have hv : v.1 < M.n := by rw [← hadj_len]; exact v.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      req', getD_map_range _ _ _ _ hv, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, reqT, hv, ↓reduceDIte, decide_eq_true_eq, ne_eq, List.any_eq_true,
      Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hvM, hno⟩
      refine ⟨hvM, ?_⟩
      rintro ⟨i, hi, hvi⟩
      refine hno ⟨i.1, (hneg_mem i).mpr hi, ?_⟩
      rw [hgetE i]
      rcases hvi with h1 | h2
      · exact Or.inl (congrArg Fin.val h1).symm
      · exact Or.inr (congrArg Fin.val h2).symm
    · rintro ⟨hvM, hno⟩
      refine ⟨hvM, ?_⟩
      rintro ⟨i, hi, hvi⟩
      have hilt : i < M.edges.length := by
        have := (List.mem_filter.mp hi).1; rw [List.mem_range, hlenE] at this; exact this
      refine hno ⟨⟨i, hilt⟩, (hneg_mem ⟨i, hilt⟩).mp hi, ?_⟩
      rw [hgetE ⟨i, hilt⟩] at hvi
      rcases hvi with h1 | h2
      · exact Or.inl (Fin.ext h1.symm)
      · exact Or.inr (Fin.ext h2.symm)
  have hc : ∀ u v : Fin adj.length,
      (tableNEdgeCoverInst adj req' cost).cost s(u, v) =
        (multiToSimpleInst M).cost s(u.cast hadj_len, v.cast hadj_len) := by
    intro u v
    have hu : u.1 < M.n := by rw [← hadj_len]; exact u.2
    have hv : v.1 < M.n := by rw [← hadj_len]; exact v.2
    simp only [Sym2.lift_mk, symIntCostAt_eq, intCostAt_eq,
      cost, getD_map_range _ _ _ _ (lt_of_le_of_lt (min_le_left _ _) hu),
      getD_map_range _ _ _ _ (max_lt hu hv)]
    have hmin_max : bestPosEdgeIdx M ⟨min u.1 v.1, lt_of_le_of_lt (min_le_left _ _) hu⟩
        ⟨max u.1 v.1, max_lt hu hv⟩ = bestPosEdgeIdx M (u.cast hadj_len) (v.cast hadj_len) := by
      by_cases hle : u.1 ≤ v.1
      · simp [min_eq_left hle, max_eq_right hle]; rfl
      · simp only [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]
        exact bestPosEdgeIdx_symm M _ _
    have hbp_mm := hbp ⟨min u.1 v.1, lt_of_le_of_lt (min_le_left _ _) hu⟩
      ⟨max u.1 v.1, max_lt hu hv⟩
    change ((bestPosMultiIdx edgesT (min u.1 v.1) (max u.1 v.1)).elim 0 fun i =>
      (edgesT.getD i (0, 0, 0)).2.2) = _
    rw [hbp_mm, hmin_max]
    cases hbi : bestPosEdgeIdx M (u.cast hadj_len) (v.cast hadj_len) with
    | none => rfl
    | some idx => simp only [Option.map_some, Option.elim_some, hgetE idx]
  have hsol_tab := solveNEdgeCoverTable_eq adj req' cost
  have hcast := @solveNEdgeCover_cast_eq adj.length M.n hadj_len
    (tableNEdgeCoverInst adj req' cost).graph _ (tableNEdgeCoverInst adj req' cost).req
    (tableNEdgeCoverInst adj req' cost).cost
    (multiToSimpleInst M).graph (decMultiToSimple M) (multiToSimpleInst M).req
    (multiToSimpleInst M).cost hG hR hc
  have hsol_eq : (solveNEdgeCoverTable adj req' cost).map (fun E =>
      (edgeListToSym2Finset adj.length E).image (Sym2.map (Fin.cast hadj_len))) =
      @solveNEdgeCover (multiToSimpleInst M) (decMultiToSimple M) := by
    rw [← hcast, ← hsol_tab, Option.map_map]; rfl
  unfold solveMultiNEdgeCoverTable; simp only [solveMultiNEdgeCover_eq]
  change ((solveNEdgeCoverTable adj req' cost).map fun fPos => _).map _ = _
  rw [← hsol_eq]
  cases hst : solveNEdgeCoverTable adj req' cost with
  | none => rfl
  | some fPos =>
    simp only [Option.map_some, Option.some.injEq]
    ext i
    simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, List.mem_filterMap,
      List.mem_filter, List.mem_range, List.length_map, Bool.or_eq_true, List.contains_eq_mem,
      decide_eq_true_eq, List.any_eq_true, beq_iff_eq, Option.mem_toFinset, Option.mem_def,
      Finset.mem_image, edgeListToSym2Finset_eq]
    constructor
    · rintro ⟨j, ⟨hj, hcond⟩, hij⟩
      simp only [hj, ↓reduceDIte, Option.some.injEq] at hij
      subst hij
      rcases hcond with ⟨_, hneg⟩ | ⟨e, heF, hbe⟩
      · left
        exact (hneg_mem ⟨j, hj⟩).mp (List.mem_filter.mpr
          ⟨List.mem_range.mpr (by rw [hlenE]; exact hj), decide_eq_true hneg⟩)
      · right
        have he_dom : e.1 < M.n ∧ e.2 < M.n := by
          have hmem_e : ∀ (is : List ℕ) (acc : Option ℕ),
              (∀ k, acc = some k → ∃ hk : k < M.edges.length,
                (((M.edges[k]'hk).1.1 = e.1 ∧ (M.edges[k]'hk).2.1.1 = e.2) ∨
                 ((M.edges[k]'hk).1.1 = e.2 ∧ (M.edges[k]'hk).2.1.1 = e.1))) →
              (∀ k ∈ is, k < M.edges.length) →
              ∀ k, is.foldl (bestPosMultiStep (edgesT, e.1, e.2)) acc = some k →
                ∃ hk : k < M.edges.length,
                (((M.edges[k]'hk).1.1 = e.1 ∧ (M.edges[k]'hk).2.1.1 = e.2) ∨
                 ((M.edges[k]'hk).1.1 = e.2 ∧ (M.edges[k]'hk).2.1.1 = e.1)) := by
            intro is; induction is with
            | nil => intro acc hacc _ k hk; rw [List.foldl_nil] at hk; exact hacc k hk
            | cons a r ih =>
              intro acc hacc his k hk; simp only [List.foldl_cons] at hk
              refine ih _ ?_ (fun x hx => his x (List.mem_cons_of_mem a hx)) k hk
              intro m hm; unfold bestPosMultiStep at hm; dsimp only at hm
              have ha := his a List.mem_cons_self
              rw [hgetE ⟨a, ha⟩] at hm
              split_ifs at hm with hc
              · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                cases acc with
                | none => cases Option.some.inj hm; exact ⟨ha, hc.1⟩
                | some b =>
                  simp only [Option.elim_some] at hm; split_ifs at hm
                  · cases Option.some.inj hm; exact ⟨ha, hc.1⟩
                  · cases Option.some.inj hm; exact hacc m rfl
              · exact hacc m hm
          obtain ⟨_, hmatch⟩ := hmem_e (List.range edgesT.length) none (fun _ h => by cases h)
            (fun x hx => by rw [List.mem_range, hlenE] at hx; exact hx) j hbe
          rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ (M.edges[j]'hj).1.2, h2 ▸ (M.edges[j]'hj).2.1.2⟩
          · exact ⟨h2 ▸ (M.edges[j]'hj).2.1.2, h1 ▸ (M.edges[j]'hj).1.2⟩
        refine ⟨s(⟨e.1, he_dom.1⟩, ⟨e.2, he_dom.2⟩), ⟨s(⟨e.1, by omega⟩, ⟨e.2, by omega⟩),
          ⟨e, heF, by simp [show e.1 < adj.length by omega, show e.2 < adj.length by omega]⟩,
          rfl⟩, ?_⟩
        simp only [bestPosEdgeIdxSym2_mk]
        have hbp' := hbp ⟨e.1, he_dom.1⟩ ⟨e.2, he_dom.2⟩
        rw [hbe] at hbp'
        cases hbo : bestPosEdgeIdx M ⟨e.1, he_dom.1⟩ ⟨e.2, he_dom.2⟩ with
        | none => rw [hbo] at hbp'; cases hbp'
        | some k =>
          rw [hbo] at hbp'; simp only [Option.map_some, Option.some.injEq] at hbp'
          exact congrArg some (Fin.ext hbp'.symm)
    · rintro (hneg | ⟨s, ⟨s', ⟨e, heF, hs'⟩, rfl⟩, hbi⟩)
      · have hnm := (hneg_mem i).mpr hneg
        obtain ⟨_, hle0⟩ := List.mem_filter.mp hnm
        exact ⟨i.1, ⟨i.2, Or.inl ⟨i.2, of_decide_eq_true hle0⟩⟩, by simp [i.2]⟩
      · split_ifs at hs' with hlt
        cases Option.some.inj hs'
        have hbi' : bestPosEdgeIdx M ⟨e.1, by omega⟩ ⟨e.2, by omega⟩ = some i := hbi
        have hbp' := hbp ⟨e.1, by omega⟩ ⟨e.2, by omega⟩
        rw [hbi'] at hbp'
        exact ⟨i.1, ⟨i.2, Or.inr ⟨e, heF, hbp'⟩⟩, by simp [i.2]⟩

end Papers.arxiv_2311_17010
