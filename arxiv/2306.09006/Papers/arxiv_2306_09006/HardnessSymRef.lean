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

public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2306_09006.Problem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of EVPP with Symmetric Reflexive Predicates (Theorem 2)

Formalizes Theorem 2 (`thm:vpp-tra`, `main.tex:603-605`, proof in Appendix A, `main.tex:931-1035`)
and the general NP-completeness of `EVPP` (`main.tex:522`).

Given a graph `G` with `n` distinct vertices and `m` canonical undirected edges `e_0, ..., e_{m-1}`
and target clique size `k`, we construct an `EVPP` instance over `m + 1` attributes
`B_0, ..., B_{m-1}, A` where:
* each `B_ℓ` has domain `{0, 1, 2}` and reflexive symmetric predicate `ϕ(x, y) ↔ x = y ∨ x + y < 3`,
* `A` has domain `{0, ..., n - 1}` with equality,
* each vertex `u_i` produces a tuple `t_i` with `t_i[A] = i` and `t_i[B_ℓ] ∈ {0, 1, 2}` encoding
  whether `u_i` is absent from `e_ℓ`, the smaller endpoint, or the larger endpoint,
* the threshold is `1 - k / n`.

A subrelation satisfies `{B_0, ..., B_{m-1}} → A` if and only if its vertices form a clique in `G`.

## Main definitions

* `Papers.arxiv_2306_09006.canonicalEdges`: canonical undirected edge list on vertex indices.
* `Papers.arxiv_2306_09006.eqPredOnRange`: equality predicate on `{0, ..., n - 1}`.
* `Papers.arxiv_2306_09006.symRefEdgePred`: the reflexive symmetric predicate on `{0, 1, 2}`.
* `Papers.arxiv_2306_09006.cliqueToEVPP`: polynomial-time reduction from `Clique` to
  `EVPP_symRef`.

## Main results

* `Papers.arxiv_2306_09006.EVPP_symRef_npComplete`: **Theorem 2** (`thm:vpp-tra`),
  `EVPP_symRef` is `NP`-complete.
* `Papers.arxiv_2306_09006.EVPP_npComplete`: unrestricted `EVPP` is `NP`-complete.
-/

public section

namespace Papers.arxiv_2306_09006

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Canonical edges and reusable range/equality helpers -/

/-- Canonical undirected edges of `G` indexed by positions `0 ≤ i < j < G.distinctVertices.length`
in `G.distinctVertices`. -/
def canonicalEdges (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  (List.range V.length).flatMap fun i =>
    ((List.range V.length).filter fun j =>
      decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map fun j => (i, j)

theorem mem_canonicalEdges_iff {G : Graph} {i j : ℕ} :
    (i, j) ∈ canonicalEdges G ↔
      i < G.distinctVertices.length ∧ j < G.distinctVertices.length ∧ i < j ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) := by
  simp only [canonicalEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab, hadj⟩
  · rintro ⟨hi, hj, hij, hadj⟩
    exact ⟨i, hi, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩

theorem nodup_canonicalEdges (G : Graph) : (canonicalEdges G).Nodup := by
  unfold canonicalEdges
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · exact ((List.nodup_range.filter _).map fun a b h => (Prod.mk.inj h).2)
  · refine List.nodup_range.imp fun {i j} hij => ?_
    intro p hpi hpj
    simp only [List.mem_map] at hpi hpj
    rcases hpi with ⟨_, _, rfl⟩
    rcases hpj with ⟨_, _, heq⟩
    exact hij (Prod.mk.inj heq).1.symm

/-- Converting a list of unary-encoded naturals to binary-encoded naturals is polynomial-time. -/
theorem computableInPolyTime_list_unary_to_binary :
    ComputableInPolyTime (fun l : List ℕ => l) (encList encUnary) (encList encNat) := by
  have h : ComputableInPolyTime (fun l : List ℕ => l.map fun x => x)
      (encList encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  exact h.of_enc_eq fun l => by simp

/-- `List.range` producing binary-encoded naturals from a unary bound is polynomial-time. -/
theorem computableInPolyTime_range_binary :
    ComputableInPolyTime List.range encUnary (encList encNat) := by
  have hr : ComputableInPolyTime (fun n : ℕ => List.range n) encUnary (encList encUnary) := by
    fun_prop
  exact (computableInPolyTime_list_unary_to_binary.comp hr).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_canonicalEdges :
    ComputableInPolyTime canonicalEdges encGraph (encList (encPair encNat encNat)) := by
  let encCtx : Graph × List ℕ ↪ List Bool := encPair encGraph (encList encNat)
  have hctx : ComputableInPolyTime (fun G : Graph => (G, G.distinctVertices)) encGraph encCtx :=
    ComputableInPolyTime.id'.prod Graph.computableInPolyTime_distinctVertices
  have hrange : ComputableInPolyTime (fun c : Graph × List ℕ => List.range c.2.length)
      encCtx (encList encUnary) := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (List.range p.1.2.length).filter fun j =>
          decide (p.2 < j) && p.1.1.adjBool (p.1.2.getD p.2 0) (p.1.2.getD j 0))
      (encPair encCtx encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (hrange.comp (ComputableInPolyTime.fst _ _)) ?_
    have hi : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair encCtx encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.fst _ _).snd'
    have hj : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair encCtx encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hlt : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ => decide (q.1.2 < q.2))
        (encPair (encPair encCtx encUnary) encUnary) encBool :=
      ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hi)
        (ComputableInPolyTime.unary_to_binary.comp hj)
    have hV : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair encCtx encUnary) encUnary) (encList encNat) :=
      (ComputableInPolyTime.fst _ _).fst'.snd'
    have hG : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1)
        (encPair (encPair encCtx encUnary) encUnary) encGraph :=
      (ComputableInPolyTime.fst _ _).fst'.fst'
    have hVi : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.2.getD q.1.2 0)
        (encPair (encPair encCtx encUnary) encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput hV hi 0
    have hVj : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.2.getD q.2 0)
        (encPair (encPair encCtx encUnary) encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput hV hj 0
    have hadj : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
          q.1.1.1.adjBool (q.1.1.2.getD q.1.2 0) (q.1.1.2.getD q.2 0))
        (encPair (encPair encCtx encUnary) encUnary) encBool :=
      Graph.computableInPolyTime_adjBool_comp hG hVi hVj
    exact ComputableInPolyTime.bool_and' hlt hadj
  have hinner : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        ((List.range p.1.2.length).filter fun j =>
          decide (p.2 < j) && p.1.1.adjBool (p.1.2.getD p.2 0) (p.1.2.getD j 0)).map
          fun j => (p.2, j))
      (encPair encCtx encUnary) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _).snd').prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  have houter := ComputableInPolyTime.flatMapWithInput
    (f := fun (c : Graph × List ℕ) (i : ℕ) =>
      ((List.range c.2.length).filter fun j =>
        decide (i < j) && c.1.adjBool (c.2.getD i 0) (c.2.getD j 0)).map fun j => (i, j))
    hrange hinner
  exact (houter.comp hctx).of_enc_eq fun _ => rfl

/-- Equality predicate on `{0, ..., n - 1}`. -/
def eqPredOnRange (n : ℕ) : FinPredicate where
  dom := List.range n
  pairs := (List.range n).map fun i => (i, i)

theorem eqPredOnRange_dom (n : ℕ) : (eqPredOnRange n).dom = List.range n := by rfl

theorem eqPredOnRange_rel_iff {n a b : ℕ} :
    (eqPredOnRange n).Rel a b ↔ a < n ∧ a = b := by
  rw [FinPredicate.rel_iff]
  simp only [eqPredOnRange, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨a, ha, rfl, rfl⟩

theorem eqPredOnRange_isEquality (n : ℕ) : (eqPredOnRange n).IsEquality := by
  rw [FinPredicate.isEquality_iff]
  intro a ha b _
  rw [eqPredOnRange_dom, List.mem_range] at ha
  rw [eqPredOnRange_rel_iff]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

theorem eqPredOnRange_isSymm (n : ℕ) : (eqPredOnRange n).IsSymm := by
  rw [FinPredicate.isSymm_iff]
  intro a _ b _ hab
  rw [eqPredOnRange_rel_iff] at hab ⊢
  exact ⟨hab.2 ▸ hab.1, hab.2.symm⟩

theorem eqPredOnRange_isRefl (n : ℕ) : (eqPredOnRange n).IsRefl := by
  rw [FinPredicate.isRefl_iff]
  intro a ha
  rw [eqPredOnRange_dom, List.mem_range] at ha
  exact eqPredOnRange_rel_iff.mpr ⟨ha, rfl⟩

theorem eqPredOnRange_isPartialOrder (n : ℕ) : (eqPredOnRange n).IsPartialOrder := by
  rw [FinPredicate.isPartialOrder_iff, FinPredicate.isTrans_iff, FinPredicate.isAntisymm_iff]
  refine ⟨eqPredOnRange_isRefl n, fun a _ b _ c _ hab hbc => ?_, fun a _ b _ hab _ => ?_⟩
  · rw [eqPredOnRange_rel_iff] at hab hbc ⊢
    exact ⟨hab.1, hab.2.trans hbc.2⟩
  · exact (eqPredOnRange_rel_iff.mp hab).2

theorem computableInPolyTime_eqPredOnRange :
    ComputableInPolyTime eqPredOnRange encUnary encFinPredicate := by
  have hpairs : ComputableInPolyTime
      (fun n : ℕ => (List.range n).map fun i => (i, i))
      encUnary (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWithInput (by fun_prop)
      ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  exact (encFinPredicate_mk_polyTime computableInPolyTime_range_binary hpairs).of_enc_eq
    fun _ => rfl

/-! ### Reduction from `Clique` to `EVPP_symRef` (Theorem 2, Appendix A) -/

/-- The reflexive, symmetric (non-transitive) predicate on `{0, 1, 2}` from Appendix A
(`main.tex:948-953`): `ϕ(x, y) = true` iff `x = y` or `x + y < 3`. -/
def symRefEdgePred : FinPredicate where
  dom := [0, 1, 2]
  pairs := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)]

theorem symRefEdgePred_rel_iff {a b : ℕ} (ha : a ∈ symRefEdgePred.dom)
    (hb : b ∈ symRefEdgePred.dom) :
    symRefEdgePred.Rel a b ↔ a = b ∨ a + b < 3 := by
  rw [FinPredicate.rel_iff]
  simp only [symRefEdgePred, List.mem_cons, List.not_mem_nil, or_false] at ha hb ⊢
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

theorem symRefEdgePred_isSymm : symRefEdgePred.IsSymm := by
  rw [FinPredicate.isSymm_iff]
  intro a ha b hb hab
  rw [symRefEdgePred_rel_iff hb ha]
  rw [symRefEdgePred_rel_iff ha hb] at hab
  rcases hab with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (by omega)

theorem symRefEdgePred_isRefl : symRefEdgePred.IsRefl := by
  rw [FinPredicate.isRefl_iff]
  intro a ha
  exact (symRefEdgePred_rel_iff ha ha).mpr (Or.inl rfl)

theorem symRefEdgePred_not_isTrans : ¬symRefEdgePred.IsTrans := by
  rw [FinPredicate.isTrans_iff]
  push Not
  refine ⟨1, by simp [symRefEdgePred], 0, by simp [symRefEdgePred], 2, by simp [symRefEdgePred],
    ?_, ?_, ?_⟩
  · exact (symRefEdgePred_rel_iff (by simp [symRefEdgePred]) (by simp [symRefEdgePred])).mpr
      (Or.inr (by omega))
  · exact (symRefEdgePred_rel_iff (by simp [symRefEdgePred]) (by simp [symRefEdgePred])).mpr
      (Or.inr (by omega))
  · rw [symRefEdgePred_rel_iff (by simp [symRefEdgePred]) (by simp [symRefEdgePred])]
    omega

/-- Trivial well-formed 1-tuple `EVPP_symRef` YES instance (used when the input graph has no
declared vertices and `m = 0`). -/
def symRefYesInst : EVPPInstance where
  preds := [eqPredOnRange 1]
  tuples := [[0]]
  lhs := []
  rhs := 0
  threshold := 1

/-- Trivial well-formed 1-tuple `EVPP_symRef` NO instance (used when the input graph has no
declared vertices and `m > 0`). -/
def symRefNoInst : EVPPInstance where
  preds := [eqPredOnRange 1]
  tuples := [[0]]
  lhs := []
  rhs := 0
  threshold := -1

private theorem symRefYesInst_wellFormed : symRefYesInst.WellFormed := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro t ht
    simp only [symRefYesInst, List.mem_singleton] at ht
    subst ht; decide
  · intro t ht j hj
    simp only [symRefYesInst, List.mem_singleton, List.length_singleton] at ht hj
    subst ht
    have hj0 : j = 0 := by omega
    subst hj0
    simp [symRefYesInst, eqPredOnRange]

private theorem symRefNoInst_wellFormed : symRefNoInst.WellFormed := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro t ht
    simp only [symRefNoInst, List.mem_singleton] at ht
    subst ht; decide
  · intro t ht j hj
    simp only [symRefNoInst, List.mem_singleton, List.length_singleton] at ht hj
    subst ht
    have hj0 : j = 0 := by omega
    subst hj0
    simp [symRefNoInst, eqPredOnRange]

private theorem symRefYesInst_allSymRef : symRefYesInst.AllSymRef := by
  rw [EVPPInstance.allSymRef_iff]
  intro p hp
  simp only [symRefYesInst, List.mem_singleton] at hp
  subst hp
  exact ⟨eqPredOnRange_isSymm 1, eqPredOnRange_isRefl 1⟩

private theorem symRefNoInst_allSymRef : symRefNoInst.AllSymRef := by
  rw [EVPPInstance.allSymRef_iff]
  intro p hp
  simp only [symRefNoInst, List.mem_singleton] at hp
  subst hp
  exact ⟨eqPredOnRange_isSymm 1, eqPredOnRange_isRefl 1⟩

private theorem symRefYesInst_mem_EVPP_symRef : symRefYesInst ∈ EVPP_symRef := by
  rw [mem_EVPP_symRef_iff, mem_EVPP_iff]
  exact ⟨symRefYesInst_allSymRef, symRefYesInst_wellFormed,
    g3ErrorWithPreds_le_one _ _ _⟩

private theorem symRefNoInst_not_mem_EVPP_symRef : symRefNoInst ∉ EVPP_symRef := by
  intro h
  rw [mem_EVPP_symRef_iff, mem_EVPP_iff] at h
  rcases h.2 with ⟨hwf, hle⟩
  have hnn := g3ErrorWithPreds_nonneg symRefNoInst.toPreds
    (symRefNoInst.toRelation hwf) (symRefNoInst.toFD hwf)
  change g3ErrorWithPreds _ _ _ ≤ (-1 : ℚ) at hle
  linarith

/-- The tuple `t_i` encoding vertex index `i` in the reduction of Appendix A
(`main.tex:965-974`). -/
def cliqueTuple (E : List (ℕ × ℕ)) (i : ℕ) : List ℕ :=
  (E.map fun e => if decide (i = e.1) then 1 else if decide (i = e.2) then 2 else 0) ++ [i]

/-- Polynomial-time reduction from `Clique` to `EVPP_symRef` (Appendix A, `main.tex:937-980`). -/
def cliqueToEVPP (x : CliqueInstance) : EVPPInstance :=
  let G := x.graph
  let V := G.distinctVertices
  let n := V.length
  if V.isEmpty then
    if decide (x.m = 0) then symRefYesInst else symRefNoInst
  else
    let E := canonicalEdges G
    let m := E.length
    { preds := E.map (fun _ => symRefEdgePred) ++ [eqPredOnRange n]
      tuples := (List.range n).map (cliqueTuple E)
      lhs := List.range m
      rhs := m
      threshold := (1 : ℚ) - (x.m : ℚ) / (n : ℚ) }

theorem cliqueToEVPP_wellFormed (x : CliqueInstance) : (cliqueToEVPP x).WellFormed := by
  unfold cliqueToEVPP
  dsimp only
  split_ifs with hV hm
  · exact symRefYesInst_wellFormed
  · exact symRefNoInst_wellFormed
  · set G := x.graph
    set V := G.distinctVertices
    set n := V.length
    set E := canonicalEdges G
    set m := E.length
    have hn : 0 < n := by
      have hne : V ≠ [] := by simpa [List.isEmpty_iff] using hV
      exact List.length_pos_iff.mpr hne
    have hplen : (E.map (fun _ => symRefEdgePred) ++ [eqPredOnRange n]).length = m + 1 := by
      simp [m]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hplen]; omega
    · intro b hb
      rw [List.mem_range] at hb
      rw [hplen]; omega
    · intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_map, List.length_range, List.length_nil] at hlen
      omega
    · intro t ht
      rw [List.mem_map] at ht
      rcases ht with ⟨i, _, rfl⟩
      simp [cliqueTuple]
    · intro t ht j hj
      rw [List.mem_map] at ht
      rcases ht with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      rw [hplen] at hj
      by_cases hjm : j < m
      · have hjm' : j < (E.map fun _ => symRefEdgePred).length := by simp [m, hjm]
        rw [List.getElem_append_left hjm', List.getElem_map]
        have hjlt : j < (E.map fun e =>
            if decide (i = e.1) then 1 else if decide (i = e.2) then 2 else 0).length := by
          simp [m, hjm]
        have hget : (cliqueTuple E i).getD j 0 =
            (if decide (i = E[j].1) then 1 else if decide (i = E[j].2) then 2 else 0) := by
          unfold cliqueTuple
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hjlt,
            List.getElem_map]
        rw [hget]
        split_ifs <;> simp [symRefEdgePred]
      · have hjeq : j = m := by omega
        subst hjeq
        have hge : (E.map fun _ => symRefEdgePred).length ≤ m := by simp [m]
        rw [List.getElem_append_right hge]
        have hsub : m - (E.map fun _ => symRefEdgePred).length = 0 := by simp [m]
        simp only [hsub, List.getElem_singleton, eqPredOnRange_dom, List.mem_range]
        have hget : (cliqueTuple E i).getD m 0 = i := by
          unfold cliqueTuple
          rw [List.getD_eq_getElem _ _ (by simp [m]),
            List.getElem_append_right (by simp [m])]
          simp [m]
        rw [hget]
        exact hi

theorem cliqueToEVPP_allSymRef (x : CliqueInstance) : (cliqueToEVPP x).AllSymRef := by
  unfold cliqueToEVPP
  dsimp only
  split_ifs with hV hm
  · exact symRefYesInst_allSymRef
  · exact symRefNoInst_allSymRef
  · rw [EVPPInstance.allSymRef_iff]
    intro p hp
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨_, _, rfl⟩ | rfl
    · exact ⟨symRefEdgePred_isSymm, symRefEdgePred_isRefl⟩
    · exact ⟨eqPredOnRange_isSymm _, eqPredOnRange_isRefl _⟩

theorem cliqueToEVPP_mem_iff (x : CliqueInstance) :
    cliqueToEVPP x ∈ EVPP_symRef ↔ x ∈ Clique := by
  by_cases hV : x.graph.distinctVertices.isEmpty = true
  · have hVnil : x.graph.distinctVertices = [] := List.isEmpty_iff.mp hV
    have hverts : x.graph.vertices = [] := by
      cases h : x.graph.vertices with
      | nil => rfl
      | cons v vs =>
        have hv : v ∈ x.graph.distinctVertices := Graph.mem_distinctVertices.mpr (by simp [h])
        rw [hVnil] at hv
        exact (List.not_mem_nil hv).elim
    have hcliq : x ∈ Clique ↔ x.m = 0 := by
      rw [mem_Clique_iff]
      constructor
      · rintro ⟨S, hSV, hS⟩
        have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
          have := hSV v hv
          rw [hverts] at this
          exact List.not_mem_nil this
        subst hSe
        exact hS.2.symm
      · intro hm0
        refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
        rw [SimpleGraph.isNClique_iff]
        exact ⟨by simp [SimpleGraph.IsClique], by simp [hm0]⟩
    rw [hcliq]
    by_cases hm : x.m = 0
    · have hinst : cliqueToEVPP x = symRefYesInst := by
        simp [cliqueToEVPP, hV, hm]
      rw [hinst]
      exact iff_of_true symRefYesInst_mem_EVPP_symRef hm
    · have hinst : cliqueToEVPP x = symRefNoInst := by
        simp [cliqueToEVPP, hV, hm]
      rw [hinst]
      exact iff_of_false symRefNoInst_not_mem_EVPP_symRef hm
  · set G := x.graph
    set V := G.distinctVertices
    set n := V.length
    set E := canonicalEdges G
    set m := E.length
    have hVf : V.isEmpty = false := Bool.eq_false_iff.mpr hV
    have hn : 0 < n := List.length_pos_iff.mpr (List.isEmpty_eq_false_iff.mp hVf)
    set inst := cliqueToEVPP x
    have hinst_eq : inst =
        { preds := E.map (fun _ => symRefEdgePred) ++ [eqPredOnRange n]
          tuples := (List.range n).map (cliqueTuple E)
          lhs := List.range m
          rhs := m
          threshold := (1 : ℚ) - (x.m : ℚ) / (n : ℚ) } := by
      simp [inst, cliqueToEVPP, hVf, G, V, n, E, m]
    have hwf : inst.WellFormed := cliqueToEVPP_wellFormed x
    have hsr : inst.AllSymRef := cliqueToEVPP_allSymRef x
    have hplen : inst.preds.length = m + 1 := by simp [hinst_eq, m]
    have htuple_mem : ∀ i : Fin n, cliqueTuple E i.1 ∈ inst.tuples := fun i => by
      rw [hinst_eq]
      exact List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩
    have htuple_rhs : ∀ i : ℕ, (cliqueTuple E i).getD m 0 = i := fun i => by
      unfold cliqueTuple
      rw [List.getD_eq_getElem _ _ (by simp [m]), List.getElem_append_right (by simp [m])]
      simp [m]
    have htuple_lhs : ∀ (i : ℕ) (ℓ : Fin m),
        (cliqueTuple E i).getD ℓ.1 0 =
          if decide (i = E[ℓ.1].1) then 1 else if decide (i = E[ℓ.1].2) then 2 else 0 := by
      intro i ℓ
      unfold cliqueTuple
      have hℓ' : ℓ.1 < (E.map fun e =>
          if decide (i = e.1) then 1 else if decide (i = e.2) then 2 else 0).length := by
        simp [m, ℓ.2]
      rw [List.getD_eq_getElem _ _ (by simp [m, Nat.lt_succ_of_lt ℓ.2]),
        List.getElem_append_left hℓ', List.getElem_map]
    have htuples_nodup : inst.tuples.Nodup := by
      rw [hinst_eq]
      refine List.nodup_range.map fun a b hab => ?_
      have h := congrArg (fun t => t.getD m 0) hab
      simpa only [htuple_rhs] using h
    have hcard_rel : (inst.toRelation hwf).card = n := by
      rw [inst.card_toRelation hwf, inst.length_distinctTuples,
        List.toFinset_card_of_nodup htuples_nodup, hinst_eq]
      simp
    rw [mem_EVPP_symRef_iff, mem_EVPP_iff]
    simp only [hsr, true_and, hwf, exists_true_left]
    have hthr : inst.threshold = (1 : ℚ) - (x.m : ℚ) / ((inst.toRelation hwf).card : ℚ) := by
      rw [hcard_rel, hinst_eq]
    rw [hthr, g3ErrorWithPreds_le_sub_div_iff (inst.toRelation_nonempty hwf),
      le_maxSatisfyingCard_iff]
    -- Key pair equivalence: distinct tuples `t_i, t_j` satisfy `X → A` iff `(u_i, u_j)` is an edge
    let liftTuple : Fin n → Tuple inst.toDom := fun i =>
      inst.toTuple hwf (cliqueTuple E i.1) (htuple_mem i)
    have hlift_inj : Function.Injective liftTuple := by
      intro i j hij
      have h := inst.toTuple_inj hwf (htuple_mem i) (htuple_mem j) hij
      have hm_eq := congrArg (fun t => t.getD m 0) h
      simp only [htuple_rhs] at hm_eq
      exact Fin.ext hm_eq
    have hlift_mem : ∀ i : Fin n, liftTuple i ∈ inst.toRelation hwf := fun i =>
      (inst.mem_toRelation_iff hwf).mpr ⟨cliqueTuple E i.1, htuple_mem i, rfl⟩
    have hlift_surj : ∀ u ∈ inst.toRelation hwf, ∃ i : Fin n, liftTuple i = u := by
      intro u hu
      rcases (inst.mem_toRelation_iff hwf).mp hu with ⟨t, ht, rfl⟩
      have ht' : t ∈ (List.range n).map (cliqueTuple E) := by simpa [hinst_eq] using ht
      rcases List.mem_map.mp ht' with ⟨i, hi, rfl⟩
      exact ⟨⟨i, List.mem_range.mp hi⟩, rfl⟩
    have hpair_iff : ∀ i j : Fin n, i ≠ j →
        (((∀ B ∈ (inst.toFD hwf).lhs, inst.toPreds B (liftTuple i B) (liftTuple j B)) →
          inst.toPreds (inst.toFD hwf).rhs (liftTuple i (inst.toFD hwf).rhs)
            (liftTuple j (inst.toFD hwf).rhs)) ↔
          G.toSimpleGraph.Adj (V.getD i.1 0) (V.getD j.1 0)) := by
      intro i j hij
      have hrhs_false : ¬inst.toPreds (inst.toFD hwf).rhs
          (liftTuple i (inst.toFD hwf).rhs) (liftTuple j (inst.toFD hwf).rhs) := by
        rw [EVPPInstance.toPreds_iff]
        have hrhs_eq : (inst.toFD hwf).rhs = ⟨m, by rw [hplen]; omega⟩ := by
          rw [inst.toFD_rhs hwf]
          exact Fin.ext (by simp [hinst_eq])
        have hi_val : (liftTuple i (inst.toFD hwf).rhs).1 = i.1 := by
          rw [EVPPInstance.toTuple_val, hrhs_eq]
          exact htuple_rhs i.1
        have hj_val : (liftTuple j (inst.toFD hwf).rhs).1 = j.1 := by
          rw [EVPPInstance.toTuple_val, hrhs_eq]
          exact htuple_rhs j.1
        have hpred_rhs : inst.preds[(inst.toFD hwf).rhs] = eqPredOnRange n := by
          have : inst.preds[m]'(by rw [hplen]; omega) = eqPredOnRange n := by
            simp [hinst_eq, m]
          simpa [hrhs_eq] using this
        rw [hi_val, hj_val, hpred_rhs, eqPredOnRange_rel_iff]
        intro h
        exact hij (Fin.ext h.2)
      have hlhs_iff : (∀ B ∈ (inst.toFD hwf).lhs,
          inst.toPreds B (liftTuple i B) (liftTuple j B)) ↔
            ¬G.toSimpleGraph.Adj (V.getD i.1 0) (V.getD j.1 0) := by
        have hlhs_eq : inst.lhs = List.range m := by rw [hinst_eq]
        have hpred_lhs : ∀ ℓ : Fin m,
            inst.preds[(⟨ℓ.1, by rw [hplen]; omega⟩ : Fin inst.preds.length)] =
              symRefEdgePred := by
          intro ℓ
          have hℓ' : ℓ.1 < (E.map fun _ => symRefEdgePred).length := by simp [m, ℓ.2]
          have hget : (E.map (fun _ => symRefEdgePred) ++ [eqPredOnRange n])[ℓ.1]'(by
              simp [m, Nat.lt_succ_of_lt ℓ.2]) = symRefEdgePred := by
            rw [List.getElem_append_left hℓ', List.getElem_map]
          have hpreds_eq : inst.preds = E.map (fun _ => symRefEdgePred) ++ [eqPredOnRange n] := by
            rw [hinst_eq]
          simpa only [Fin.getElem_fin, hpreds_eq] using hget
        have hsingle : ∀ ℓ : Fin m,
            inst.toPreds ⟨ℓ.1, by rw [hplen]; omega⟩
              (liftTuple i ⟨ℓ.1, by rw [hplen]; omega⟩)
              (liftTuple j ⟨ℓ.1, by rw [hplen]; omega⟩) ↔
              ¬((i.1 = E[ℓ.1].1 ∧ j.1 = E[ℓ.1].2) ∨ (i.1 = E[ℓ.1].2 ∧ j.1 = E[ℓ.1].1)) := by
          intro ℓ
          have hrel := inst.toPreds_iff (i := ⟨ℓ.1, by rw [hplen]; omega⟩)
            (x := liftTuple i ⟨ℓ.1, by rw [hplen]; omega⟩)
            (y := liftTuple j ⟨ℓ.1, by rw [hplen]; omega⟩)
          rw [hrel]
          have hmem_i : (cliqueTuple E i.1).getD ℓ.1 0 ∈ symRefEdgePred.dom := by
            have := (liftTuple i ⟨ℓ.1, by rw [hplen]; omega⟩).2
            rw [EVPPInstance.toTuple_val, hpred_lhs ℓ] at this
            exact this
          have hmem_j : (cliqueTuple E j.1).getD ℓ.1 0 ∈ symRefEdgePred.dom := by
            have := (liftTuple j ⟨ℓ.1, by rw [hplen]; omega⟩).2
            rw [EVPPInstance.toTuple_val, hpred_lhs ℓ] at this
            exact this
          rw [EVPPInstance.toTuple_val, EVPPInstance.toTuple_val, hpred_lhs ℓ,
            symRefEdgePred_rel_iff hmem_i hmem_j, htuple_lhs i.1 ℓ, htuple_lhs j.1 ℓ]
          have he_lt : E[ℓ.1].1 < E[ℓ.1].2 :=
            (mem_canonicalEdges_iff.mp (List.getElem_mem ℓ.2)).2.2.1
          have he_ne : E[ℓ.1].2 ≠ E[ℓ.1].1 := Nat.ne_of_gt he_lt
          by_cases hi1 : i.1 = E[ℓ.1].1 <;> by_cases hi2 : i.1 = E[ℓ.1].2 <;>
            by_cases hj1 : j.1 = E[ℓ.1].1 <;> by_cases hj2 : j.1 = E[ℓ.1].2 <;>
            simp [hi1, hi2, hj1, hj2, he_ne, he_ne.symm]
        constructor
        · intro hall hadj
          have hmemE : (i.1, j.1) ∈ E ∨ (j.1, i.1) ∈ E := by
            rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
            · exact Or.inl (mem_canonicalEdges_iff.mpr ⟨i.2, j.2, hlt, hadj⟩)
            · exact Or.inr (mem_canonicalEdges_iff.mpr ⟨j.2, i.2, hgt, hadj.symm⟩)
          rcases hmemE with h1 | h2
          · obtain ⟨ℓ, hℓ, heq⟩ := List.getElem_of_mem h1
            have hBmem : (⟨ℓ, by rw [hplen]; omega⟩ : Fin inst.preds.length) ∈
                (inst.toFD hwf).lhs := by
              rw [inst.mem_toFD_lhs_iff hwf, hlhs_eq]
              exact List.mem_range.mpr hℓ
            have hfalse := (hsingle ⟨ℓ, hℓ⟩).mp (hall _ hBmem)
            exact hfalse (Or.inl ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩)
          · obtain ⟨ℓ, hℓ, heq⟩ := List.getElem_of_mem h2
            have hBmem : (⟨ℓ, by rw [hplen]; omega⟩ : Fin inst.preds.length) ∈
                (inst.toFD hwf).lhs := by
              rw [inst.mem_toFD_lhs_iff hwf, hlhs_eq]
              exact List.mem_range.mpr hℓ
            have hfalse := (hsingle ⟨ℓ, hℓ⟩).mp (hall _ hBmem)
            exact hfalse (Or.inr ⟨(Prod.mk.inj heq).2.symm, (Prod.mk.inj heq).1.symm⟩)
        · intro hnadj B hB
          have hBlhs : B.1 < m := by
            have := (inst.mem_toFD_lhs_iff hwf B).mp hB
            rw [hlhs_eq, List.mem_range] at this
            exact this
          have hsingleB := hsingle ⟨B.1, hBlhs⟩
          exact hsingleB.mpr (by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have hmem : (i.1, j.1) ∈ E := by
                rw [h1, h2]
                exact List.getElem_mem hBlhs
              exact hnadj (mem_canonicalEdges_iff.mp hmem).2.2.2
            · have hmem : (j.1, i.1) ∈ E := by
                rw [h1, h2]
                exact List.getElem_mem hBlhs
              exact hnadj (mem_canonicalEdges_iff.mp hmem).2.2.2.symm)
      rw [hlhs_iff]
      tauto
    -- Translate between satisfying subrelations of `inst` and cliques of `G`
    rw [mem_Clique_iff]
    constructor
    · rintro ⟨s, hsr, hsat, hcard⟩
      classical
      let I : Finset (Fin n) := Finset.univ.filter fun i => liftTuple i ∈ s
      have hs_eq : I.map ⟨liftTuple, hlift_inj⟩ = s := by
        ext u
        simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hu
          obtain ⟨i, rfl⟩ := hlift_surj u (hsr hu)
          exact ⟨i, hu, rfl⟩
      have hIcard : x.m ≤ I.card := by
        have := congrArg Finset.card hs_eq
        rw [Finset.card_map] at this
        omega
      let vEmbed : Fin n ↪ ℕ :=
        ⟨fun i => V.getD i.1 0, fun i j h => by
          have hi : V[i.1]'i.2 = V[j.1]'j.2 := by
            simpa only [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] using h
          exact Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hi)⟩
      let K := I.map vEmbed
      have hKcard : x.m ≤ K.card := by rwa [Finset.card_map]
      obtain ⟨K', hK'K, hK'card⟩ := Finset.exists_subset_card_eq hKcard
      refine ⟨K', fun v hv => ?_, ?_⟩
      · rcases Finset.mem_map.mp (hK'K hv) with ⟨i, _, rfl⟩
        change V.getD i.1 0 ∈ G.vertices
        rw [List.getD_eq_getElem _ _ i.2]
        exact Graph.mem_distinctVertices.mp (List.getElem_mem i.2)
      · rw [SimpleGraph.isNClique_iff]
        refine ⟨?_, hK'card⟩
        intro u hu v hv huv
        rcases Finset.mem_map.mp (hK'K hu) with ⟨i, hi, rfl⟩
        rcases Finset.mem_map.mp (hK'K hv) with ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun h => huv (by rw [h])
        have hi_s : liftTuple i ∈ s := (Finset.mem_filter.mp hi).2
        have hj_s : liftTuple j ∈ s := (Finset.mem_filter.mp hj).2
        exact (hpair_iff i j hij).mp ((satisfiesWithPreds_iff.mp hsat) _ hi_s _ hj_s)
    · rintro ⟨K, hKV, hK⟩
      rw [SimpleGraph.isNClique_iff] at hK
      classical
      let I : Finset (Fin n) := Finset.univ.filter fun i => V.getD i.1 0 ∈ K
      have hIcard : I.card = K.card := by
        let vEmbed : Fin n ↪ ℕ :=
          ⟨fun i => V.getD i.1 0, fun i j h => by
            have hi : V[i.1]'i.2 = V[j.1]'j.2 := by
              simpa only [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] using h
            exact Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hi)⟩
        have hmap : I.map vEmbed = K := by
          ext v
          simp only [I, vEmbed, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hv
            have hvV : v ∈ V := Graph.mem_distinctVertices.mpr (hKV v hv)
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hvV
            refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ hidx, hget]; exact hv
            · change V.getD idx 0 = v
              rw [List.getD_eq_getElem _ _ hidx]; exact hget
        rw [← hmap, Finset.card_map]
      refine ⟨I.map ⟨liftTuple, hlift_inj⟩, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_map.mp hu with ⟨i, _, rfl⟩
        exact hlift_mem i
      · rw [satisfiesWithPreds_iff]
        intro u hu v hv
        rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩
        rcases Finset.mem_map.mp hv with ⟨j, hj, rfl⟩
        by_cases hij : i = j
        · subst hij
          intro _
          change inst.toPreds (inst.toFD hwf).rhs
            (liftTuple i (inst.toFD hwf).rhs) (liftTuple i (inst.toFD hwf).rhs)
          rw [EVPPInstance.toPreds_iff]
          have hrhs_eq : (inst.toFD hwf).rhs = ⟨m, by rw [hplen]; omega⟩ := by
            rw [inst.toFD_rhs hwf]
            exact Fin.ext (by simp [hinst_eq])
          have hi_val : (liftTuple i (inst.toFD hwf).rhs).1 = i.1 := by
            rw [EVPPInstance.toTuple_val, hrhs_eq]
            exact htuple_rhs i.1
          rw [hi_val]
          have hpred_rhs : inst.preds[(inst.toFD hwf).rhs] = eqPredOnRange n := by
            have : inst.preds[m]'(by rw [hplen]; omega) = eqPredOnRange n := by
              simp [hinst_eq, m]
            simpa [hrhs_eq] using this
          rw [hpred_rhs, eqPredOnRange_rel_iff]
          exact ⟨i.2, rfl⟩
        · have hneV : V.getD i.1 0 ≠ V.getD j.1 0 := by
            intro h
            have heq : V[i.1]'i.2 = V[j.1]'j.2 := by
              simpa only [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] using h
            exact hij (Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq))
          have hadj : G.toSimpleGraph.Adj (V.getD i.1 0) (V.getD j.1 0) :=
            hK.1 (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hneV
          exact (hpair_iff i j hij).mpr hadj
      · rw [Finset.card_map, hIcard, hK.2]

@[fun_prop]
theorem computableInPolyTime_cliqueToEVPP :
    ComputableInPolyTime cliqueToEVPP encCliqueInstance encEVPPInstance := by
  have hV : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices)
      encCliqueInstance (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encUnary := by fun_prop
  have hE : ComputableInPolyTime (fun x : CliqueInstance => canonicalEdges x.graph)
      encCliqueInstance (encList (encPair encNat encNat)) := by fun_prop
  have hm : ComputableInPolyTime (fun x : CliqueInstance => (canonicalEdges x.graph).length)
      encCliqueInstance encUnary := by fun_prop
  have hcond1 : ComputableInPolyTime
      (fun x : CliqueInstance => x.graph.distinctVertices.isEmpty)
      encCliqueInstance encBool := by fun_prop
  have hcond2 : ComputableInPolyTime
      (fun x : CliqueInstance => decide (x.m = 0))
      encCliqueInstance encBool :=
    ComputableInPolyTime.decide_eq' (encB := encNat) (by fun_prop) (ComputableInPolyTime.const 0)
  have hthen : ComputableInPolyTime
      (fun x : CliqueInstance => if decide (x.m = 0) then symRefYesInst else symRefNoInst)
      encCliqueInstance encEVPPInstance :=
    hcond2.ite (ComputableInPolyTime.const symRefYesInst) (ComputableInPolyTime.const symRefNoInst)
  have hpreds : ComputableInPolyTime
      (fun x : CliqueInstance =>
        (canonicalEdges x.graph).map (fun _ => symRefEdgePred) ++
          [eqPredOnRange x.graph.distinctVertices.length])
      encCliqueInstance (encList encFinPredicate) := by
    have h1 : ComputableInPolyTime
        (fun x : CliqueInstance => (canonicalEdges x.graph).map (fun _ => symRefEdgePred))
        encCliqueInstance (encList encFinPredicate) :=
      ComputableInPolyTime.mapWithInput hE (ComputableInPolyTime.const symRefEdgePred)
    have h2 : ComputableInPolyTime
        (fun x : CliqueInstance => [eqPredOnRange x.graph.distinctVertices.length])
        encCliqueInstance (encList encFinPredicate) :=
      ComputableInPolyTime.cons' (computableInPolyTime_eqPredOnRange.comp hn)
        (ComputableInPolyTime.const [])
    exact ComputableInPolyTime.listAppend' h1 h2
  have htuples : ComputableInPolyTime
      (fun x : CliqueInstance =>
        (List.range x.graph.distinctVertices.length).map (cliqueTuple (canonicalEdges x.graph)))
      encCliqueInstance (encList (encList encNat)) := by
    let encCtx : List (ℕ × ℕ) × ℕ ↪ List Bool := encPair (encList (encPair encNat encNat)) encUnary
    have hrange : ComputableInPolyTime
        (fun x : CliqueInstance => List.range x.graph.distinctVertices.length)
        encCliqueInstance (encList encUnary) := by fun_prop
    have hbody : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ => cliqueTuple (canonicalEdges p.1.graph) p.2)
        (encPair encCliqueInstance encUnary) (encList encNat) := by
      have hEp : ComputableInPolyTime
          (fun p : CliqueInstance × ℕ => canonicalEdges p.1.graph)
          (encPair encCliqueInstance encUnary) (encList (encPair encNat encNat)) :=
        hE.comp (ComputableInPolyTime.fst _ _)
      have hprefix : ComputableInPolyTime
          (fun p : CliqueInstance × ℕ =>
            (canonicalEdges p.1.graph).map fun e =>
              if decide (p.2 = e.1) then 1 else if decide (p.2 = e.2) then 2 else 0)
          (encPair encCliqueInstance encUnary) (encList encNat) := by
        refine ComputableInPolyTime.mapWithInput hEp ?_
        have hi : ComputableInPolyTime
            (fun q : (CliqueInstance × ℕ) × (ℕ × ℕ) => q.1.2)
            (encPair (encPair encCliqueInstance encUnary) (encPair encNat encNat)) encNat :=
          ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _).snd'
        have he1 : ComputableInPolyTime
            (fun q : (CliqueInstance × ℕ) × (ℕ × ℕ) => q.2.1)
            (encPair (encPair encCliqueInstance encUnary) (encPair encNat encNat)) encNat :=
          (ComputableInPolyTime.snd _ _).fst'
        have he2 : ComputableInPolyTime
            (fun q : (CliqueInstance × ℕ) × (ℕ × ℕ) => q.2.2)
            (encPair (encPair encCliqueInstance encUnary) (encPair encNat encNat)) encNat :=
          (ComputableInPolyTime.snd _ _).snd'
        have hc1 := ComputableInPolyTime.decide_eq' (encB := encNat) hi he1
        have hc2 := ComputableInPolyTime.decide_eq' (encB := encNat) hi he2
        exact hc1.ite (ComputableInPolyTime.const 1)
          (hc2.ite (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 0))
      have hsing : ComputableInPolyTime
          (fun p : CliqueInstance × ℕ => [p.2])
          (encPair encCliqueInstance encUnary) (encList encNat) :=
        ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
          (ComputableInPolyTime.const [])
      exact (ComputableInPolyTime.listAppend' hprefix hsing).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.mapWithInput hrange hbody
  have hlhs : ComputableInPolyTime
      (fun x : CliqueInstance => List.range (canonicalEdges x.graph).length)
      encCliqueInstance (encList encNat) :=
    computableInPolyTime_range_binary.comp hm
  have hrhs : ComputableInPolyTime
      (fun x : CliqueInstance => (canonicalEdges x.graph).length)
      encCliqueInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp hm
  have hthr : ComputableInPolyTime
      (fun x : CliqueInstance =>
        (1 : ℚ) - (x.m : ℚ) / (x.graph.distinctVertices.length : ℚ))
      encCliqueInstance encRat :=
    ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ))
      (ComputableInPolyTime.rat_div'
        (ComputableInPolyTime.rat_natCast.comp (encCliqueInstance_m_polyTime
          ComputableInPolyTime.id'))
        (ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn)))
  have helse : ComputableInPolyTime
      (fun x : CliqueInstance =>
        { preds := (canonicalEdges x.graph).map (fun _ => symRefEdgePred) ++
            [eqPredOnRange x.graph.distinctVertices.length]
          tuples := (List.range x.graph.distinctVertices.length).map
            (cliqueTuple (canonicalEdges x.graph))
          lhs := List.range (canonicalEdges x.graph).length
          rhs := (canonicalEdges x.graph).length
          threshold := (1 : ℚ) - (x.m : ℚ) / (x.graph.distinctVertices.length : ℚ)
          : EVPPInstance })
      encCliqueInstance encEVPPInstance :=
    encEVPPInstance_mk_polyTime hpreds htuples hlhs hrhs hthr
  exact (hcond1.ite hthen helse).of_enc_eq fun _ => rfl

/-- Polynomial-time reduction from `Clique` to `EVPP_symRef`. -/
theorem polyTimeReducible_Clique_EVPP_symRef :
    PolyTimeReducible encCliqueInstance encEVPPInstance Clique EVPP_symRef :=
  ⟨cliqueToEVPP, computableInPolyTime_cliqueToEVPP, fun x => (cliqueToEVPP_mem_iff x).symm⟩

/-- **Theorem 2** (`thm:vpp-tra`, `main.tex:603-605`): `EVPP` is `NP`-complete when every
attribute predicate is symmetric (`sym`) and reflexive (`ref`). -/
theorem EVPP_symRef_npComplete :
    NPComplete encEVPPInstance EVPP_symRef :=
  ⟨EVPP_symRef_mem_NP, Clique_npHard.trans polyTimeReducible_Clique_EVPP_symRef⟩

/-- **General `EVPP` NP-completeness** (`main.tex:522`, Song et al. 2013): unrestricted `EVPP`
is `NP`-complete. -/
theorem EVPP_npComplete :
    NPComplete encEVPPInstance EVPP := by
  refine ⟨EVPP_mem_NP, Clique_npHard.trans ⟨cliqueToEVPP, computableInPolyTime_cliqueToEVPP, ?_⟩⟩
  intro x
  rw [← cliqueToEVPP_mem_iff x, mem_EVPP_symRef_iff]
  exact ⟨fun h => h.2, fun h => ⟨cliqueToEVPP_allSymRef x, h⟩⟩

end Papers.arxiv_2306_09006
