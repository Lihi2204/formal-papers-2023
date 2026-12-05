module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.Discrete
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Unconditional NP-Hardness of One-Sided-Tie `MAX-SMTI` (Manlove et al., 2002)

Self-contained polynomial-time reduction from `Cslib.Complexity.SAT` to `MaxSMTI_OneSided`
(simple bipartite instances with ties on side $W$ only), establishing the upstream hardness
foundation invoked in Theorem 2 (`main.tex:247`) of `arXiv:2310.12269` unconditionally under
standard Lean axioms.

## Construction

Given a CNF formula $\varphi$ with variable list `vs = φ.vars` ($V = |\mathrm{vs}|$),
$C = |\varphi|$ clauses, and $L$ flattened literal occurrences `occs`:
* If $\varphi$ contains an empty clause, output the no-instance $(\langle 1, 1, []\rangle, 1)$.
* Otherwise create $N = 3V + C + L$ agents on each side:
  - For each variable index $i < V$: three strict men $u_{i,0}, u_{i,1}, u_{i,2}$ and three women
    $v_{i,0}, v_{i,1}, v_{i,2}$ forming a 6-cycle with a single tie $[u_{i,1}, u_{i,2}]$ at
    $v_{i,1}$, so every complete matching selects either $M_T(i)$ ($v_{i,2}$ top, $v_{i,0}$
    bottom) or $M_F(i)$ ($v_{i,0}$ top, $v_{i,2}$ bottom).
  - For each clause $j < C$: strict man $h_j$ and tied woman $c_j$.
  - For each literal occurrence $l < L$ representing $(j, i, \mathrm{pol})$: strict man $p_l$
    with preference $q_l \succ t_l \succ c_j$ (where $t_l = v_{i,2}$ for positive literals and
    $t_l = v_{i,0}$ for negative literals), and woman $q_l$ tying $[p_l, h_j]$.
* Target matching size: $N$ (a complete weakly stable matching).

## Main results

* `Papers.arxiv_2310_12269.polyTimeReducible_SAT_maxSMTI_oneSided`: polynomial-time many-one
  reduction `SAT ≤_p MaxSMTI_OneSided`.
* `Papers.arxiv_2310_12269.maxSMTI_oneSided_npHard`: unconditional `Cslib.Complexity.NPHard`
  for `MaxSMTI_OneSided`.
-/

open Finset Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace Papers.arxiv_2310_12269

public section

/-! ### Reduction definition -/

/-- Flattened list of literal occurrences `(clauseIdx, varIdx, polarity)` of a CNF formula `φ`. -/
def satOccList (φ : CNF ℕ) : List (ℕ × ℕ × Bool) :=
  let vs := φ.vars
  φ.zipIdx.flatMap fun cj =>
    cj.1.map fun lit => (cj.2, vs.idxOf lit.1, lit.2)

/-- Six variable-gadget edges for variable index `i`. -/
def satVarGadgetEdges (i : ℕ) : List DiscreteEdge :=
  [(3 * i, 3 * i, 2, 0),
   (3 * i, 3 * i + 2, 1, 0),
   (3 * i + 1, 3 * i + 1, 2, 1),
   (3 * i + 1, 3 * i, 1, 2),
   (3 * i + 2, 3 * i + 1, 2, 1),
   (3 * i + 2, 3 * i + 2, 1, 2)]

/-- Variable-gadget edge list for `V` variables. -/
def satVarEdges (V : ℕ) : List DiscreteEdge :=
  (List.range V).flatMap satVarGadgetEdges

/-- Four occurrence-gadget edges for literal occurrence `l` with `(j, i, pol)`. -/
def satOccGadgetEdges (V C : ℕ) (ol : (ℕ × ℕ × Bool) × ℕ) : List DiscreteEdge :=
  let j := ol.1.1
  let i := ol.1.2.1
  let pol := ol.1.2.2
  let l := ol.2
  let t := if pol then 3 * i + 2 else 3 * i
  [(3 * V + j, 3 * V + C + l, l, 1),
   (3 * V + C + l, 3 * V + C + l, 3, 1),
   (3 * V + C + l, t, 2, 1),
   (3 * V + C + l, 3 * V + j, 1, 1)]

/-- Occurrence-gadget edge list for all flattened literal occurrences `occs`. -/
def satOccEdges (V C : ℕ) (occs : List (ℕ × ℕ × Bool)) : List DiscreteEdge :=
  occs.zipIdx.flatMap (satOccGadgetEdges V C)

/-- Underlying discrete preference instance built from a non-empty-clause formula `φ`. -/
def satToSMTIInstance (φ : CNF ℕ) : DiscretePrefInstance :=
  let V := φ.vars.length
  let C := φ.length
  let occs := satOccList φ
  let L := occs.length
  let N := 3 * V + C + L
  ⟨N, N, satVarEdges V ++ satOccEdges V C occs⟩

/-- Polynomial-time reduction from `SAT` to `MaxSMTI_OneSided`. -/
def satToSMTI (φ : CNF ℕ) : DiscretePrefInstance × ℕ :=
  if φ.any List.isEmpty then
    (⟨1, 1, []⟩, 1)
  else
    let I := satToSMTIInstance φ
    (I, I.nU)

/-! ### Structural properties of `satOccList` and `satToSMTIInstance` -/

private lemma mem_satOccList_iff {φ : CNF ℕ} {x : ℕ × ℕ × Bool} :
    x ∈ satOccList φ ↔
      ∃ (j : ℕ) (hj : j < φ.length) (lit : Literal ℕ),
        lit ∈ φ[j] ∧ x = (j, φ.vars.idxOf lit.1, lit.2) := by
  unfold satOccList
  simp only [List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨c, j⟩, hj, lit, hlit, rfl⟩
    dsimp only at hj
    rw [List.getElem?_eq_some_iff] at hj
    obtain ⟨hj', rfl⟩ := hj
    exact ⟨j, hj', lit, hlit, rfl⟩
  · rintro ⟨j, hj, lit, hlit, rfl⟩
    exact ⟨(φ[j], j), by simp [List.getElem?_eq_getElem hj], lit, hlit, rfl⟩

private lemma satOccList_bounds {φ : CNF ℕ} {x : ℕ × ℕ × Bool} (hx : x ∈ satOccList φ) :
    x.1 < φ.length ∧ x.2.1 < φ.vars.length := by
  obtain ⟨j, hj, lit, hlit, rfl⟩ := mem_satOccList_iff.1 hx
  refine ⟨hj, List.idxOf_lt_length_iff.2 ?_⟩
  exact CNF.mem_vars.2 ⟨φ[j], List.getElem_mem hj, lit.2, by rwa [Prod.mk.eta]⟩

private lemma satToSMTIInstance_wellFormed (φ : CNF ℕ) :
    (satToSMTIInstance φ).WellFormed := by
  intro e he
  change e ∈ satVarEdges φ.vars.length ++ satOccEdges φ.vars.length φ.length (satOccList φ) at he
  change e.1 < 3 * φ.vars.length + φ.length + (satOccList φ).length ∧
    e.2.1 < 3 * φ.vars.length + φ.length + (satOccList φ).length
  rw [List.mem_append] at he
  rcases he with hV | hO
  · unfold satVarEdges satVarGadgetEdges at hV
    rw [List.mem_flatMap] at hV
    obtain ⟨i, hi, he'⟩ := hV
    rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  · unfold satOccEdges satOccGadgetEdges at hO
    rw [List.mem_flatMap] at hO
    obtain ⟨⟨⟨j, i, pol⟩, l⟩, hl, he'⟩ := hO
    rw [List.mem_zipIdx_iff_getElem?] at hl
    dsimp only at hl
    have hmem : (j, i, pol) ∈ satOccList φ := List.mem_of_getElem? hl
    have hltL : l < (satOccList φ).length := (List.getElem?_eq_some_iff.1 hl).1
    have hb := satOccList_bounds hmem
    dsimp only at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl
    · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨by dsimp only; omega,
        by dsimp only; cases pol <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega⟩

private lemma satVarEdges_nodup (V : ℕ) :
    ((satVarEdges V).map fun e => (e.1, e.2.1)).Nodup := by
  unfold satVarEdges
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · unfold satVarGadgetEdges
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq, not_or, not_and, List.nodup_nil, and_true]
    repeat (first | constructor | intro _ | omega)
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_range]
    intro p hp1 hp2
    unfold satVarGadgetEdges at hp1 hp2
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hp2 with h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> omega

private lemma satOccEdges_nodup (V C : ℕ) (occs : List (ℕ × ℕ × Bool))
    (hb : ∀ x ∈ occs, x.1 < C ∧ x.2.1 < V) :
    ((satOccEdges V C occs).map fun e => (e.1, e.2.1)).Nodup := by
  unfold satOccEdges
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun ol hol => ?_, ?_⟩
  · rw [List.mem_zipIdx_iff_getElem?] at hol
    have hmem := List.mem_of_getElem? hol
    have hbi := hb _ hmem
    unfold satOccGadgetEdges
    rcases ol with ⟨⟨j, i, pol⟩, l⟩
    dsimp only at hbi ⊢
    cases pol <;>
      (simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq, not_or, not_and, List.nodup_nil, and_true, ↓reduceIte,
        Bool.false_eq_true];
       repeat (first | constructor | intro _ | omega))
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb' hab
    have hza : occs.zipIdx[a].2 = a := by simp
    have hzb : occs.zipIdx[b].2 = b := by simp
    have hba := hb _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1
      (List.getElem_mem ha)))
    have hbb := hb _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1
      (List.getElem_mem hb')))
    intro p hp1 hp2
    unfold satOccGadgetEdges at hp1 hp2
    rcases h1 : occs.zipIdx[a] with ⟨⟨j1, i1, pol1⟩, l1⟩
    rcases h2 : occs.zipIdx[b] with ⟨⟨j2, i2, pol2⟩, l2⟩
    rw [h1] at hp1 hza hba; rw [h2] at hp2 hzb hbb
    dsimp only at hza hzb hba hbb hp1 hp2
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with rfl | rfl | rfl | rfl <;>
      rcases hp2 with h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;>
      cases pol1 <;> cases pol2 <;>
      (try simp only [↓reduceIte, Bool.false_eq_true] at h) <;> omega

private lemma satToSMTIInstance_simple (φ : CNF ℕ) : (satToSMTIInstance φ).Simple := by
  have hnd : (((satToSMTIInstance φ).edges).map fun e => (e.1, e.2.1)).Nodup := by
    unfold satToSMTIInstance
    dsimp only
    rw [List.map_append, List.nodup_append]
    refine ⟨satVarEdges_nodup _, satOccEdges_nodup _ _ _ (fun _ h => satOccList_bounds h), ?_⟩
    intro p hp1 q hp2 hpq
    subst hpq
    rw [List.mem_map] at hp1 hp2
    obtain ⟨e1, he1, rfl⟩ := hp1
    obtain ⟨e2, he2, heq⟩ := hp2
    unfold satVarEdges satVarGadgetEdges at he1
    rw [List.mem_flatMap] at he1
    obtain ⟨i, hi, he1'⟩ := he1
    rw [List.mem_range] at hi
    unfold satOccEdges satOccGadgetEdges at he2
    rw [List.mem_flatMap] at he2
    obtain ⟨⟨⟨j, i2, pol2⟩, l⟩, _, he2'⟩ := he2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he1' he2'
    rcases he1' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases he2' with rfl | rfl | rfl | rfl <;>
      simp only [Prod.mk.injEq] at heq <;> omega
  intro e₁ e₂ hu hw
  apply Subtype.ext
  have h1 : (satToSMTIInstance φ).edges[e₁.1].1 = (satToSMTIInstance φ).edges[e₂.1].1 :=
    congrArg Fin.val hu
  have h2 : (satToSMTIInstance φ).edges[e₁.1].2.1 = (satToSMTIInstance φ).edges[e₂.1].2.1 :=
    congrArg Fin.val hw
  have hpair : (((satToSMTIInstance φ).edges).map fun e => (e.1, e.2.1))[e₁.1.val]'(by simp) =
      (((satToSMTIInstance φ).edges).map fun e => (e.1, e.2.1))[e₂.1.val]'(by simp) := by
    rw [List.getElem_map, List.getElem_map]
    exact Prod.ext h1 h2
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hpair)

private lemma satToSMTIInstance_oneSidedTies (φ : CNF ℕ) :
    (satToSMTIInstance φ).OneSidedTies := by
  have hSimp := satToSMTIInstance_simple φ
  intro e₁ e₂ hne hu hv
  have h1 : (satToSMTIInstance φ).edges[e₁.1].1 = (satToSMTIInstance φ).edges[e₂.1].1 :=
    congrArg Fin.val hu
  have hr : (satToSMTIInstance φ).edges[e₁.1].2.2.1 = (satToSMTIInstance φ).edges[e₂.1].2.2.1 :=
    Nat.cast_inj.1 hv
  have hneW : (satToSMTIInstance φ).edges[e₁.1].2.1 ≠ (satToSMTIInstance φ).edges[e₂.1].2.1 := by
    intro hw
    exact hne (hSimp e₁ e₂ hu (Fin.ext hw))
  have hm1 : (satToSMTIInstance φ).edges[e₁.1] ∈
      satVarEdges φ.vars.length ++ satOccEdges φ.vars.length φ.length (satOccList φ) :=
    List.getElem_mem e₁.1.isLt
  have hm2 : (satToSMTIInstance φ).edges[e₂.1] ∈
      satVarEdges φ.vars.length ++ satOccEdges φ.vars.length φ.length (satOccList φ) :=
    List.getElem_mem e₂.1.isLt
  rw [List.mem_append] at hm1 hm2
  rcases hm1 with hV1 | hO1 <;> rcases hm2 with hV2 | hO2
  · unfold satVarEdges satVarGadgetEdges at hV1 hV2
    rw [List.mem_flatMap] at hV1 hV2
    obtain ⟨i1, hi1, hd1⟩ := hV1
    obtain ⟨i2, hi2, hd2⟩ := hV2
    rw [List.mem_range] at hi1 hi2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1 hd2
    rcases hd1 with hd1 | hd1 | hd1 | hd1 | hd1 | hd1 <;>
      rcases hd2 with hd2 | hd2 | hd2 | hd2 | hd2 | hd2 <;>
      rw [hd1, hd2] at h1 hr hneW <;> dsimp only at h1 hr hneW <;> omega
  · unfold satVarEdges satVarGadgetEdges at hV1
    rw [List.mem_flatMap] at hV1
    obtain ⟨i1, hi1, hd1⟩ := hV1; rw [List.mem_range] at hi1
    unfold satOccEdges satOccGadgetEdges at hO2
    rw [List.mem_flatMap] at hO2
    obtain ⟨⟨⟨j2, i2, pol2⟩, l2⟩, _, hd2⟩ := hO2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1 hd2
    rcases hd1 with hd1 | hd1 | hd1 | hd1 | hd1 | hd1 <;>
      rcases hd2 with hd2 | hd2 | hd2 | hd2 <;>
      rw [hd1, hd2] at h1 <;> dsimp only at h1 <;> omega
  · unfold satVarEdges satVarGadgetEdges at hV2
    rw [List.mem_flatMap] at hV2
    obtain ⟨i2, hi2, hd2⟩ := hV2; rw [List.mem_range] at hi2
    unfold satOccEdges satOccGadgetEdges at hO1
    rw [List.mem_flatMap] at hO1
    obtain ⟨⟨⟨j1, i1, pol1⟩, l1⟩, _, hd1⟩ := hO1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1 hd2
    rcases hd2 with hd2 | hd2 | hd2 | hd2 | hd2 | hd2 <;>
      rcases hd1 with hd1 | hd1 | hd1 | hd1 <;>
      rw [hd1, hd2] at h1 <;> dsimp only at h1 <;> omega
  · unfold satOccEdges satOccGadgetEdges at hO1 hO2
    rw [List.mem_flatMap] at hO1 hO2
    obtain ⟨⟨⟨j1, i1, pol1⟩, l1⟩, hl1, hd1⟩ := hO1
    obtain ⟨⟨⟨j2, i2, pol2⟩, l2⟩, hl2, hd2⟩ := hO2
    have hb1 := satOccList_bounds (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hl1))
    have hb2 := satOccList_bounds (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hl2))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1 hd2
    rcases hd1 with hd1 | hd1 | hd1 | hd1 <;>
      rcases hd2 with hd2 | hd2 | hd2 | hd2 <;>
      rw [hd1, hd2] at h1 hr hneW <;> dsimp only at h1 hr hneW hb1 hb2
    all_goals try omega
    all_goals
      have hlEq : l1 = l2 := by omega
      subst hlEq
      have h1' := List.mem_zipIdx_iff_getElem?.1 hl1
      have h2' := List.mem_zipIdx_iff_getElem?.1 hl2
      dsimp only at h1' h2'
      have hEq := h1'.symm.trans h2'
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact hneW rfl

/-! ### Soundness & completeness of `satToSMTI` -/

private lemma edge_of_mem_satToSMTI {φ : CNF ℕ} {d : DiscreteEdge}
    (hd : d ∈ (satToSMTIInstance φ).edges) :
    ∃ e : (satToSMTIInstance φ).Edge, (satToSMTIInstance φ).edges[e.1] = d := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hd
  have hb := satToSMTIInstance_wellFormed φ d hd
  exact ⟨⟨⟨k, hk⟩, hget ▸ hb⟩, hget⟩

private lemma satToSMTI_varLock {φ : CNF ℕ}
    {M : Finset (satToSMTIInstance φ).Edge}
    (hM : (satToSMTIInstance φ).toPrefInstance.graph.IsMatching M)
    (hAllU : ∀ u : Fin (satToSMTIInstance φ).nU,
      ∃ e ∈ M, (satToSMTIInstance φ).toPrefInstance.graph.uEnd e = u)
    (i : ℕ) (hi : i < φ.vars.length) :
    (∃ e0 ∈ M, (satToSMTIInstance φ).edges[e0.1] = (3 * i, 3 * i, 2, 0)) ∧
      (∃ e2 ∈ M, (satToSMTIInstance φ).edges[e2.1] = (3 * i + 2, 3 * i + 2, 1, 2)) ∨
    (∃ e0 ∈ M, (satToSMTIInstance φ).edges[e0.1] = (3 * i, 3 * i + 2, 1, 0)) ∧
      (∃ e1 ∈ M, (satToSMTIInstance φ).edges[e1.1] = (3 * i + 1, 3 * i, 1, 2)) := by
  let I := satToSMTIInstance φ
  let V := φ.vars.length
  let C := φ.length
  let occs := satOccList φ
  let N := 3 * V + C + occs.length
  have hVarManEdge : ∀ (a : Fin 3) (e : I.Edge),
      (I.edges[e.1]).1 = 3 * i + a.val →
      (a = 0 ∧ (I.edges[e.1] = (3 * i, 3 * i, 2, 0) ∨
                I.edges[e.1] = (3 * i, 3 * i + 2, 1, 0))) ∨
      (a = 1 ∧ (I.edges[e.1] = (3 * i + 1, 3 * i + 1, 2, 1) ∨
                I.edges[e.1] = (3 * i + 1, 3 * i, 1, 2))) ∨
      (a = 2 ∧ (I.edges[e.1] = (3 * i + 2, 3 * i + 1, 2, 1) ∨
                I.edges[e.1] = (3 * i + 2, 3 * i + 2, 1, 2))) := by
    intro a e hu
    have hmem : I.edges[e.1] ∈ satVarEdges V ++ satOccEdges V C occs := List.getElem_mem e.1.isLt
    rw [List.mem_append] at hmem
    rcases hmem with hV | hO
    · unfold satVarEdges satVarGadgetEdges at hV
      rw [List.mem_flatMap] at hV
      obtain ⟨i', hi', hge⟩ := hV
      rw [List.mem_range] at hi'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hge
      rcases hge with h | h | h | h | h | h
      · rw [h] at hu ⊢; dsimp only at hu
        have hiEq : i' = i := by omega
        subst hiEq; fin_cases a <;> dsimp at hu <;> try omega
        exact Or.inl ⟨rfl, Or.inl rfl⟩
      · rw [h] at hu ⊢; dsimp only at hu
        have hiEq : i' = i := by omega
        subst hiEq; fin_cases a <;> dsimp at hu <;> try omega
        exact Or.inl ⟨rfl, Or.inr rfl⟩
      · rw [h] at hu ⊢; dsimp only at hu
        have hiEq : i' = i := by omega
        subst hiEq; fin_cases a <;> dsimp at hu <;> try omega
        exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · rw [h] at hu ⊢; dsimp only at hu
        have hiEq : i' = i := by omega
        subst hiEq; fin_cases a <;> dsimp at hu <;> try omega
        exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · rw [h] at hu ⊢; dsimp only at hu
        have hiEq : i' = i := by omega
        subst hiEq; fin_cases a <;> dsimp at hu <;> try omega
        exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
      · rw [h] at hu ⊢; dsimp only at hu
        have hiEq : i' = i := by omega
        subst hiEq; fin_cases a <;> dsimp at hu <;> try omega
        exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
    · exfalso
      unfold satOccEdges satOccGadgetEdges at hO
      rw [List.mem_flatMap] at hO
      obtain ⟨⟨⟨j, i', pol⟩, l⟩, _, hge⟩ := hO
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hge
      rcases hge with h | h | h | h <;> rw [h] at hu <;> dsimp only at hu <;> omega
  obtain ⟨e0, he0M, he0u⟩ := hAllU ⟨3 * i, by change 3 * i < N; omega⟩
  obtain ⟨e1, he1M, he1u⟩ := hAllU ⟨3 * i + 1, by change 3 * i + 1 < N; omega⟩
  obtain ⟨e2, he2M, he2u⟩ := hAllU ⟨3 * i + 2, by change 3 * i + 2 < N; omega⟩
  have c0 := hVarManEdge 0 e0 (congrArg Fin.val he0u)
  have c1 := hVarManEdge 1 e1 (congrArg Fin.val he1u)
  have c2 := hVarManEdge 2 e2 (congrArg Fin.val he2u)
  have h0 : I.edges[e0.1] = (3 * i, 3 * i, 2, 0) ∨ I.edges[e0.1] = (3 * i, 3 * i + 2, 1, 0) := by
    rcases c0 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; cases h; cases h]
  have h1 : I.edges[e1.1] = (3 * i + 1, 3 * i + 1, 2, 1) ∨
      I.edges[e1.1] = (3 * i + 1, 3 * i, 1, 2) := by
    rcases c1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [cases h; exact h; cases h]
  have h2 : I.edges[e2.1] = (3 * i + 2, 3 * i + 1, 2, 1) ∨
      I.edges[e2.1] = (3 * i + 2, 3 * i + 2, 1, 2) := by
    rcases c2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> [cases h; cases h; exact h]
  have hne01 : e0 ≠ e1 := fun h => by
    have := congrArg (fun e => (I.toPrefInstance.graph.uEnd e).val) h
    rw [he0u, he1u] at this; dsimp at this; omega
  have hne02 : e0 ≠ e2 := fun h => by
    have := congrArg (fun e => (I.toPrefInstance.graph.uEnd e).val) h
    rw [he0u, he2u] at this; dsimp at this; omega
  have hne12 : e1 ≠ e2 := fun h => by
    have := congrArg (fun e => (I.toPrefInstance.graph.uEnd e).val) h
    rw [he1u, he2u] at this; dsimp at this; omega
  rcases h0 with h0a | h0b
  · rcases h2 with h2a | h2b
    · rcases h1 with h1a | h1b
      · exfalso; apply hne12
        apply hM.wEnd_inj e1 he1M e2 he2M
        apply Fin.ext; change (I.edges[e1.1]).2.1 = (I.edges[e2.1]).2.1
        rw [h1a, h2a]
      · exfalso; apply hne01
        apply hM.wEnd_inj e0 he0M e1 he1M
        apply Fin.ext; change (I.edges[e0.1]).2.1 = (I.edges[e1.1]).2.1
        rw [h0a, h1b]
    · exact Or.inl ⟨⟨e0, he0M, h0a⟩, ⟨e2, he2M, h2b⟩⟩
  · rcases h1 with h1a | h1b
    · rcases h2 with h2a | h2b
      · exfalso; apply hne12
        apply hM.wEnd_inj e1 he1M e2 he2M
        apply Fin.ext; change (I.edges[e1.1]).2.1 = (I.edges[e2.1]).2.1
        rw [h1a, h2a]
      · exfalso; apply hne02
        apply hM.wEnd_inj e0 he0M e2 he2M
        apply Fin.ext; change (I.edges[e0.1]).2.1 = (I.edges[e2.1]).2.1
        rw [h0b, h2b]
    · exact Or.inr ⟨⟨e0, he0M, h0b⟩, ⟨e1, he1M, h1b⟩⟩

private lemma satToSMTI_sound {φ : CNF ℕ}
    {M : Finset (satToSMTIInstance φ).Edge}
    (hStab : (satToSMTIInstance φ).toPrefInstance.IsWeaklyStable M)
    (hCard : (satToSMTIInstance φ).nU ≤ M.card) :
    φ.Satisfiable := by
  classical
  let I := satToSMTIInstance φ
  let V := φ.vars.length
  let C := φ.length
  let occs := satOccList φ
  have hCardI : I.nU ≤ M.card := hCard
  have hM := hStab.isMatching
  -- Every vertex on both sides is matched since `|M| ≥ N = |U| = |W|`.
  have hAllU : ∀ u : Fin I.nU, ∃ e ∈ M, I.toPrefInstance.graph.uEnd e = u := by
    have hinj : Set.InjOn I.toPrefInstance.graph.uEnd (M : Set I.Edge) :=
      fun e₁ h₁ e₂ h₂ h => hM.uEnd_inj e₁ h₁ e₂ h₂ h
    have hcardImg : (M.image I.toPrefInstance.graph.uEnd).card = Fintype.card (Fin I.nU) := by
      have hle : (M.image I.toPrefInstance.graph.uEnd).card ≤ Fintype.card (Fin I.nU) :=
        Finset.card_le_univ _
      rw [Finset.card_image_of_injOn hinj] at hle ⊢
      have hN : Fintype.card (Fin I.nU) = I.nU := Fintype.card_fin _
      omega
    have hEq : M.image I.toPrefInstance.graph.uEnd = Finset.univ :=
      Finset.eq_univ_of_card _ hcardImg
    intro u
    have hu : u ∈ M.image I.toPrefInstance.graph.uEnd := by rw [hEq]; exact Finset.mem_univ u
    exact Finset.mem_image.1 hu
  have hAllW : ∀ w : Fin I.nW, ∃ e ∈ M, I.toPrefInstance.graph.wEnd e = w := by
    have hinj : Set.InjOn I.toPrefInstance.graph.wEnd (M : Set I.Edge) :=
      fun e₁ h₁ e₂ h₂ h => hM.wEnd_inj e₁ h₁ e₂ h₂ h
    have hcardImg : (M.image I.toPrefInstance.graph.wEnd).card = Fintype.card (Fin I.nW) := by
      have hle : (M.image I.toPrefInstance.graph.wEnd).card ≤ Fintype.card (Fin I.nW) :=
        Finset.card_le_univ _
      rw [Finset.card_image_of_injOn hinj] at hle ⊢
      have hN : Fintype.card (Fin I.nW) = I.nU := Fintype.card_fin _
      omega
    have hEq : M.image I.toPrefInstance.graph.wEnd = Finset.univ :=
      Finset.eq_univ_of_card _ hcardImg
    intro w
    have hw : w ∈ M.image I.toPrefInstance.graph.wEnd := by rw [hEq]; exact Finset.mem_univ w
    exact Finset.mem_image.1 hw
  have hVarLock := fun i hi => satToSMTI_varLock hM hAllU i hi
  -- Define truth assignment from the variable gadgets.
  let σ : ℕ → Bool := fun v =>
    decide (∃ e ∈ M, I.edges[e.1] = (3 * φ.vars.idxOf v + 2, 3 * φ.vars.idxOf v + 2, 1, 2))
  refine ⟨σ, ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
  -- Clause woman `c_j = 3 * V + j` is matched in `M`.
  obtain ⟨ec, hecM, hecw⟩ := hAllW ⟨3 * V + j, by change 3 * V + j < 3 * V + C + occs.length; omega⟩
  have hmemc : I.edges[ec.1] ∈ satVarEdges V ++ satOccEdges V C occs := List.getElem_mem ec.1.isLt
  have hecwVal : (I.edges[ec.1]).2.1 = 3 * V + j := congrArg Fin.val hecw
  rw [List.mem_append] at hmemc
  rcases hmemc with hV | hO
  · exfalso
    unfold satVarEdges satVarGadgetEdges at hV
    rw [List.mem_flatMap] at hV
    obtain ⟨i, hi, hge⟩ := hV; rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hge
    rcases hge with h | h | h | h | h | h <;> rw [h] at hecwVal <;> dsimp only at hecwVal <;> omega
  · unfold satOccEdges satOccGadgetEdges at hO
    rw [List.mem_flatMap] at hO
    obtain ⟨⟨⟨j', i, pol⟩, l⟩, hl, hge⟩ := hO
    have hl' := List.mem_zipIdx_iff_getElem?.1 hl
    have hoccMem : (j', i, pol) ∈ occs := List.mem_of_getElem? hl'
    have hb := satOccList_bounds hoccMem
    dsimp only at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hge
    have hge4 : I.edges[ec.1] = (3 * V + C + l, 3 * V + j', 1, 1) := by
      rcases hge with h | h | h | h
      · rw [h] at hecwVal; dsimp only at hecwVal; omega
      · rw [h] at hecwVal; dsimp only at hecwVal; omega
      · rw [h] at hecwVal; dsimp only at hecwVal
        cases pol <;> simp only [↓reduceIte, Bool.false_eq_true] at hecwVal <;> omega
      · exact h
    have hjEq : j' = j := by rw [hge4] at hecwVal; dsimp only at hecwVal; omega
    subst j'
    obtain ⟨j2, hj2, lit, hlit, heqOcc⟩ := mem_satOccList_iff.1 hoccMem
    simp only [Prod.mk.injEq] at heqOcc
    obtain ⟨hj2Eq, rfl, rfl⟩ := heqOcc
    subst j2
    -- Now `lit ∈ φ[j]` with `i = φ.vars.idxOf lit.1`, and `p_l` is matched to `c_j` (score 1).
    -- Consider the edge `(p_l, t_l, 2, 1)` where `t_l = if lit.2 then 3*i + 2 else 3*i`.
    let t := if lit.2 then 3 * φ.vars.idxOf lit.1 + 2 else 3 * φ.vars.idxOf lit.1
    have htMem : (3 * V + C + l, t, 2, 1) ∈ I.edges := by
      change (3 * V + C + l, t, 2, 1) ∈ satVarEdges V ++ satOccEdges V C occs
      rw [List.mem_append]; right
      unfold satOccEdges
      rw [List.mem_flatMap]
      refine ⟨((j, φ.vars.idxOf lit.1, lit.2), l), hl, ?_⟩
      simp [satOccGadgetEdges, t]
    obtain ⟨et, het⟩ := edge_of_mem_satToSMTI htMem
    have hetNotM : et ∉ M := by
      intro hmem
      have huEq : I.toPrefInstance.graph.uEnd et = I.toPrefInstance.graph.uEnd ec := by
        apply Fin.ext; change (I.edges[et.1]).1 = (I.edges[ec.1]).1
        rw [het, hge4]
      have hEq := hM.uEnd_inj et hmem ec hecM huEq
      have := congrArg (fun e => (I.edges[e.1]).2.2.1) hEq
      rw [het, hge4] at this; dsimp only at this; omega
    have huImp : I.toPrefInstance.valOptU (I.toPrefInstance.graph.uEnd et)
        (I.toPrefInstance.graph.partnerU M (I.toPrefInstance.graph.uEnd et)) <
        I.toPrefInstance.valU et := by
      have hpu : I.toPrefInstance.graph.partnerU M (I.toPrefInstance.graph.uEnd et) = some ec := by
        apply (I.toPrefInstance.graph.partnerU_eq_some_iff hM).2
        refine ⟨hecM, Fin.ext ?_⟩
        change (I.edges[ec.1]).1 = (I.edges[et.1]).1
        rw [hge4, het]
      rw [hpu, PrefInstance.valOptU_some]
      change ((I.edges[ec.1]).2.2.1 : ℝ) < ((I.edges[et.1]).2.2.1 : ℝ)
      rw [hge4, het]; norm_num
    -- By stability of `M`, `t_l` cannot strictly improve to `et` (score 1).
    have hwNotImp : ¬ I.toPrefInstance.valOptW (I.toPrefInstance.graph.wEnd et)
        (I.toPrefInstance.graph.partnerW M (I.toPrefInstance.graph.wEnd et)) <
        I.toPrefInstance.valW et := fun hwImp =>
      hStab.no_blocking et ⟨hetNotM, huImp, hwImp⟩
    -- Evaluate `σ lit.1 = lit.2` from `hVarLock`.
    rw [Clause.eval_eq_true_iff]
    refine ⟨lit, hlit, ?_⟩
    rcases hVarLock (φ.vars.idxOf lit.1) hb.2 with ⟨⟨e0, he0M, he0⟩, ⟨e2, he2M, he2⟩⟩ |
      ⟨⟨e0, he0M, he0⟩, ⟨e1, he1M, he1⟩⟩
    · have hσ : σ lit.1 = true := by
        simp only [σ, decide_eq_true_eq]
        exact ⟨e2, he2M, he2⟩
      cases hpol : lit.2
      · exfalso; apply hwNotImp
        have hpw : I.toPrefInstance.graph.partnerW M (I.toPrefInstance.graph.wEnd et) =
            some e0 := by
          apply (I.toPrefInstance.graph.partnerW_eq_some_iff hM).2
          refine ⟨he0M, Fin.ext ?_⟩
          change (I.edges[e0.1]).2.1 = (I.edges[et.1]).2.1
          rw [he0, het]; simp [t, hpol]
        rw [hpw, PrefInstance.valOptW_some]
        change ((I.edges[e0.1]).2.2.2 : ℝ) < ((I.edges[et.1]).2.2.2 : ℝ)
        rw [he0, het]; norm_num
      · exact hσ
    · have hσ : σ lit.1 = false := by
        simp only [σ, decide_eq_false_iff_not]
        rintro ⟨e2, he2M, he2⟩
        have hEq : e0 = e2 := hM.wEnd_inj e0 he0M e2 he2M (Fin.ext (by
          change (I.edges[e0.1]).2.1 = (I.edges[e2.1]).2.1; rw [he0, he2]))
        have := congrArg (fun e => (I.edges[e.1]).1) hEq
        rw [he0, he2] at this; dsimp only at this; omega
      cases hpol : lit.2
      · exact hσ
      · exfalso; apply hwNotImp
        have hpw : I.toPrefInstance.graph.partnerW M (I.toPrefInstance.graph.wEnd et) =
            some e0 := by
          apply (I.toPrefInstance.graph.partnerW_eq_some_iff hM).2
          refine ⟨he0M, Fin.ext ?_⟩
          change (I.edges[e0.1]).2.1 = (I.edges[et.1]).2.1
          rw [he0, het]; simp [t, hpol]
        rw [hpw, PrefInstance.valOptW_some]
        change ((I.edges[e0.1]).2.2.2 : ℝ) < ((I.edges[et.1]).2.2.2 : ℝ)
        rw [he0, het]; norm_num

private def satTargetEdge (V C : ℕ) (occs : List (ℕ × ℕ × Bool))
    (hb : ∀ x ∈ occs, x.1 < C ∧ x.2.1 < V)
    (varVal : Fin V → Bool) (wit : Fin C → Fin occs.length)
    (u : Fin (3 * V + C + occs.length)) : DiscreteEdge :=
  if h1 : u.val < 3 * V then
    let i : Fin V := ⟨u.val / 3, by omega⟩
    if u.val % 3 = 0 then
      if varVal i then (3 * i.val, 3 * i.val, 2, 0) else (3 * i.val, 3 * i.val + 2, 1, 0)
    else if u.val % 3 = 1 then
      if varVal i then (3 * i.val + 1, 3 * i.val + 1, 2, 1) else (3 * i.val + 1, 3 * i.val, 1, 2)
    else
      if varVal i then (3 * i.val + 2, 3 * i.val + 2, 1, 2)
      else (3 * i.val + 2, 3 * i.val + 1, 2, 1)
  else if h2 : u.val < 3 * V + C then
    let j : Fin C := ⟨u.val - 3 * V, by omega⟩
    (3 * V + j.val, 3 * V + C + (wit j).val, (wit j).val, 1)
  else
    let l : Fin occs.length := ⟨u.val - (3 * V + C), by omega⟩
    let j : Fin C := ⟨(occs[l]).1, (hb _ (List.getElem_mem l.isLt)).1⟩
    if l = wit j then (3 * V + C + l.val, 3 * V + j.val, 1, 1)
    else (3 * V + C + l.val, 3 * V + C + l.val, 3, 1)

private lemma satTargetEdge_var1 {V C : ℕ} {occs : List (ℕ × ℕ × Bool)}
    {hb : ∀ x ∈ occs, x.1 < C ∧ x.2.1 < V} {varVal : Fin V → Bool}
    {wit : Fin C → Fin occs.length} (i : Fin V) (h : 3 * i.val + 1 < 3 * V + C + occs.length) :
    satTargetEdge V C occs hb varVal wit ⟨3 * i.val + 1, h⟩ =
      if varVal i then (3 * i.val + 1, 3 * i.val + 1, 2, 1)
      else (3 * i.val + 1, 3 * i.val, 1, 2) := by
  unfold satTargetEdge
  have h1 : 3 * i.val + 1 < 3 * V := by omega
  have hm1 : (3 * i.val + 1) % 3 = 1 := by omega
  have hdivV : (3 * i.val + 1) / 3 = i.val := by omega
  simp only [h1, ↓reduceDIte, hm1, Nat.one_ne_zero, ↓reduceIte, hdivV]

private lemma satTargetEdge_var2 {V C : ℕ} {occs : List (ℕ × ℕ × Bool)}
    {hb : ∀ x ∈ occs, x.1 < C ∧ x.2.1 < V} {varVal : Fin V → Bool}
    {wit : Fin C → Fin occs.length} (i : Fin V) (h : 3 * i.val + 2 < 3 * V + C + occs.length) :
    satTargetEdge V C occs hb varVal wit ⟨3 * i.val + 2, h⟩ =
      if varVal i then (3 * i.val + 2, 3 * i.val + 2, 1, 2)
      else (3 * i.val + 2, 3 * i.val + 1, 2, 1) := by
  unfold satTargetEdge
  have h1 : 3 * i.val + 2 < 3 * V := by omega
  have hm0 : ¬ (3 * i.val + 2) % 3 = 0 := by omega
  have hm1 : ¬ (3 * i.val + 2) % 3 = 1 := by omega
  have hdivV : (3 * i.val + 2) / 3 = i.val := by omega
  simp only [h1, ↓reduceDIte, hm0, hm1, ↓reduceIte, hdivV]

private lemma satTargetEdge_clause {V C : ℕ} {occs : List (ℕ × ℕ × Bool)}
    {hb : ∀ x ∈ occs, x.1 < C ∧ x.2.1 < V} {varVal : Fin V → Bool}
    {wit : Fin C → Fin occs.length} (j : Fin C) (h : 3 * V + j.val < 3 * V + C + occs.length) :
    satTargetEdge V C occs hb varVal wit ⟨3 * V + j.val, h⟩ =
      (3 * V + j.val, 3 * V + C + (wit j).val, (wit j).val, 1) := by
  unfold satTargetEdge
  have h1 : ¬ 3 * V + j.val < 3 * V := by omega
  have h2 : 3 * V + j.val < 3 * V + C := by omega
  have hjV : 3 * V + j.val - 3 * V = j.val := by omega
  simp only [h1, h2, ↓reduceDIte, hjV]

private lemma satTargetEdge_occ {V C : ℕ} {occs : List (ℕ × ℕ × Bool)}
    {hb : ∀ x ∈ occs, x.1 < C ∧ x.2.1 < V} {varVal : Fin V → Bool}
    {wit : Fin C → Fin occs.length} (l : Fin occs.length)
    (h : 3 * V + C + l.val < 3 * V + C + occs.length) :
    satTargetEdge V C occs hb varVal wit ⟨3 * V + C + l.val, h⟩ =
      let j : Fin C := ⟨(occs[l]).1, (hb _ (List.getElem_mem l.isLt)).1⟩
      if l = wit j then (3 * V + C + l.val, 3 * V + j.val, 1, 1)
      else (3 * V + C + l.val, 3 * V + C + l.val, 3, 1) := by
  unfold satTargetEdge
  have h1 : ¬ 3 * V + C + l.val < 3 * V := by omega
  have h2 : ¬ 3 * V + C + l.val < 3 * V + C := by omega
  have hlV : 3 * V + C + l.val - (3 * V + C) = l.val := by omega
  simp only [h1, h2, ↓reduceDIte, hlV]

private lemma satTargetEdge_u {V C : ℕ} {occs : List (ℕ × ℕ × Bool)}
    {hb : ∀ x ∈ occs, x.1 < C ∧ x.2.1 < V} {varVal : Fin V → Bool}
    {wit : Fin C → Fin occs.length} (u : Fin (3 * V + C + occs.length)) :
    (satTargetEdge V C occs hb varVal wit u).1 = u.val := by
  unfold satTargetEdge; dsimp only
  split_ifs <;> dsimp only <;> omega

private lemma satTargetEdge_mem {V C : ℕ} {occs : List (ℕ × ℕ × Bool)}
    {hb : ∀ x ∈ occs, x.1 < C ∧ x.2.1 < V} {varVal : Fin V → Bool}
    {wit : Fin C → Fin occs.length} (hwit_clause : ∀ j : Fin C, (occs[wit j]).1 = j.val)
    (u : Fin (3 * V + C + occs.length)) :
    satTargetEdge V C occs hb varVal wit u ∈ satVarEdges V ++ satOccEdges V C occs := by
  unfold satTargetEdge; dsimp only
  split_ifs with h1 hmod0 hv0 hmod1 hv1 hv2 h2 hlw
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u.val / 3, List.mem_range.2 (by omega),
      by simp [satVarGadgetEdges]⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u.val / 3, List.mem_range.2 (by omega),
      by simp [satVarGadgetEdges]⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u.val / 3, List.mem_range.2 (by omega),
      by simp [satVarGadgetEdges]⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u.val / 3, List.mem_range.2 (by omega),
      by simp [satVarGadgetEdges]⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u.val / 3, List.mem_range.2 (by omega),
      by simp [satVarGadgetEdges]⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u.val / 3, List.mem_range.2 (by omega),
      by simp [satVarGadgetEdges]⟩)
  · let j : Fin C := ⟨u.val - 3 * V, by omega⟩
    have hlMem : (occs[wit j], (wit j).val) ∈ occs.zipIdx :=
      List.mem_zipIdx_iff_getElem?.2 (by simp)
    apply List.mem_append_right; unfold satOccEdges
    refine List.mem_flatMap.2 ⟨(occs[wit j], (wit j).val), hlMem, ?_⟩
    change (3 * V + j.val, 3 * V + C + (wit j).val, (wit j).val, 1) ∈
      satOccGadgetEdges V C (occs[wit j], (wit j).val)
    unfold satOccGadgetEdges
    rw [hwit_clause j]
    exact List.mem_cons_self
  · let l : Fin occs.length := ⟨u.val - (3 * V + C), by omega⟩
    have hlMem : (occs[l], l.val) ∈ occs.zipIdx :=
      List.mem_zipIdx_iff_getElem?.2 (by simp)
    apply List.mem_append_right; unfold satOccEdges
    refine List.mem_flatMap.2 ⟨(occs[l], l.val), hlMem, ?_⟩
    change (3 * V + C + l.val, 3 * V + (occs[l]).1, 1, 1) ∈
      satOccGadgetEdges V C (occs[l], l.val)
    unfold satOccGadgetEdges
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
  · let l : Fin occs.length := ⟨u.val - (3 * V + C), by omega⟩
    have hlMem : (occs[l], l.val) ∈ occs.zipIdx :=
      List.mem_zipIdx_iff_getElem?.2 (by simp)
    apply List.mem_append_right; unfold satOccEdges
    refine List.mem_flatMap.2 ⟨(occs[l], l.val), hlMem, ?_⟩
    change (3 * V + C + l.val, 3 * V + C + l.val, 3, 1) ∈
      satOccGadgetEdges V C (occs[l], l.val)
    unfold satOccGadgetEdges
    exact List.mem_cons_of_mem _ List.mem_cons_self

private lemma satTargetEdge_w_inj {V C : ℕ} {occs : List (ℕ × ℕ × Bool)}
    {hb : ∀ x ∈ occs, x.1 < C ∧ x.2.1 < V} {varVal : Fin V → Bool}
    {wit : Fin C → Fin occs.length} (hwit_clause : ∀ j : Fin C, (occs[wit j]).1 = j.val)
    {u₁ u₂ : Fin (3 * V + C + occs.length)}
    (hw : (satTargetEdge V C occs hb varVal wit u₁).2.1 =
      (satTargetEdge V C occs hb varVal wit u₂).2.1) : u₁ = u₂ := by
  have hvar : ∀ u : Fin (3 * V + C + occs.length), u.val < 3 * V →
      (satTargetEdge V C occs hb varVal wit u).2.1 < 3 * V := by
    intro u h1; unfold satTargetEdge; dsimp only; simp only [h1, ↓reduceDIte]
    split_ifs <;> dsimp only <;> omega
  have hocc : ∀ u : Fin (3 * V + C + occs.length), ¬ u.val < 3 * V →
      3 * V ≤ (satTargetEdge V C occs hb varVal wit u).2.1 := by
    intro u h1; unfold satTargetEdge; dsimp only; simp only [h1, ↓reduceDIte]
    split_ifs <;> dsimp only <;> omega
  by_cases h1a : u₁.val < 3 * V <;> by_cases h1b : u₂.val < 3 * V
  · unfold satTargetEdge at hw; dsimp only at hw
    simp only [h1a, h1b, ↓reduceDIte] at hw
    have hi : (⟨u₁.val / 3, by omega⟩ : Fin V) = ⟨u₂.val / 3, by omega⟩ := by
      apply Fin.ext; dsimp only
      split_ifs at hw <;> dsimp only at hw <;> omega
    rw [hi] at hw
    split_ifs at hw <;> dsimp only at hw <;>
      exact Fin.ext (by have := congrArg Fin.val hi; dsimp at this; omega)
  · exfalso; have := hvar u₁ h1a; have := hocc u₂ h1b; omega
  · exfalso; have := hocc u₁ h1a; have := hvar u₂ h1b; omega
  · by_cases h2a : u₁.val < 3 * V + C <;> by_cases h2b : u₂.val < 3 * V + C
    · let j₁ : Fin C := ⟨u₁.val - 3 * V, by omega⟩
      let j₂ : Fin C := ⟨u₂.val - 3 * V, by omega⟩
      have hu1 : u₁ = ⟨3 * V + j₁.val, by omega⟩ := Fin.ext (by dsimp only [j₁]; omega)
      have hu2 : u₂ = ⟨3 * V + j₂.val, by omega⟩ := Fin.ext (by dsimp only [j₂]; omega)
      rw [hu1, hu2, satTargetEdge_clause, satTargetEdge_clause] at hw
      dsimp only at hw
      have hwl : wit j₁ = wit j₂ := Fin.ext (by omega)
      have hjEq : j₁.val = j₂.val := by
        calc j₁.val = (occs[wit j₁]).1 := (hwit_clause j₁).symm
          _ = (occs[wit j₂]).1 := congrArg (fun l : Fin occs.length => (occs[l]).1) hwl
          _ = j₂.val := hwit_clause j₂
      exact Fin.ext (by dsimp only [j₁, j₂] at hjEq; omega)
    · let j₁ : Fin C := ⟨u₁.val - 3 * V, by omega⟩
      let l₂ : Fin occs.length := ⟨u₂.val - (3 * V + C), by omega⟩
      have hu1 : u₁ = ⟨3 * V + j₁.val, by omega⟩ := Fin.ext (by dsimp only [j₁]; omega)
      have hu2 : u₂ = ⟨3 * V + C + l₂.val, by omega⟩ := Fin.ext (by dsimp only [l₂]; omega)
      rw [hu1, hu2, satTargetEdge_clause, satTargetEdge_occ] at hw
      dsimp only at hw
      split_ifs at hw with hlw
      · dsimp only at hw; have hlt : (occs[l₂]).1 < C := (hb _ (List.getElem_mem l₂.isLt)).1; omega
      · dsimp only at hw
        have hlEq : l₂ = wit j₁ := Fin.ext (by omega)
        exfalso; apply hlw
        have hjEq : (⟨(occs[l₂]).1, (hb _ (List.getElem_mem l₂.isLt)).1⟩ : Fin C) = j₁ :=
          Fin.ext (by dsimp only; rw [congrArg (fun l : Fin occs.length => (occs[l]).1) hlEq,
            hwit_clause])
        rw [hjEq]; exact hlEq
    · let l₁ : Fin occs.length := ⟨u₁.val - (3 * V + C), by omega⟩
      let j₂ : Fin C := ⟨u₂.val - 3 * V, by omega⟩
      have hu1 : u₁ = ⟨3 * V + C + l₁.val, by omega⟩ := Fin.ext (by dsimp only [l₁]; omega)
      have hu2 : u₂ = ⟨3 * V + j₂.val, by omega⟩ := Fin.ext (by dsimp only [j₂]; omega)
      rw [hu1, hu2, satTargetEdge_occ, satTargetEdge_clause] at hw
      dsimp only at hw
      split_ifs at hw with hlw
      · dsimp only at hw; have hlt : (occs[l₁]).1 < C := (hb _ (List.getElem_mem l₁.isLt)).1; omega
      · dsimp only at hw
        have hlEq : l₁ = wit j₂ := Fin.ext (by omega)
        exfalso; apply hlw
        have hjEq : (⟨(occs[l₁]).1, (hb _ (List.getElem_mem l₁.isLt)).1⟩ : Fin C) = j₂ :=
          Fin.ext (by dsimp only; rw [congrArg (fun l : Fin occs.length => (occs[l]).1) hlEq,
            hwit_clause])
        rw [hjEq]; exact hlEq
    · let l₁ : Fin occs.length := ⟨u₁.val - (3 * V + C), by omega⟩
      let l₂ : Fin occs.length := ⟨u₂.val - (3 * V + C), by omega⟩
      have hu1 : u₁ = ⟨3 * V + C + l₁.val, by omega⟩ := Fin.ext (by dsimp only [l₁]; omega)
      have hu2 : u₂ = ⟨3 * V + C + l₂.val, by omega⟩ := Fin.ext (by dsimp only [l₂]; omega)
      rw [hu1, hu2, satTargetEdge_occ, satTargetEdge_occ] at hw
      dsimp only at hw
      split_ifs at hw with hlw1 hlw2 hlw2
      · dsimp only at hw
        have hjEq : (⟨(occs[l₁]).1, (hb _ (List.getElem_mem l₁.isLt)).1⟩ : Fin C) =
            ⟨(occs[l₂]).1, (hb _ (List.getElem_mem l₂.isLt)).1⟩ := Fin.ext (by dsimp only; omega)
        have hlEq : l₁ = l₂ := hlw1.trans ((congrArg wit hjEq).trans hlw2.symm)
        have hval := congrArg Fin.val hlEq
        exact Fin.ext (by dsimp only [l₁, l₂] at hval; omega)
      · dsimp only at hw; have hlt : (occs[l₁]).1 < C := (hb _ (List.getElem_mem l₁.isLt)).1; omega
      · dsimp only at hw; have hlt : (occs[l₂]).1 < C := (hb _ (List.getElem_mem l₂.isLt)).1; omega
      · dsimp only at hw
        have hval : l₁.val = l₂.val := by omega
        exact Fin.ext (by dsimp only [l₁, l₂] at hval; omega)

private lemma satToSMTI_complete_no_blocking {φ : CNF ℕ}
    {varVal : Fin φ.vars.length → Bool} {wit : Fin φ.length → Fin (satOccList φ).length}
    (hwit_true : ∀ j : Fin φ.length,
      varVal ⟨((satOccList φ)[wit j]).2.1,
        (satOccList_bounds (List.getElem_mem (wit j).isLt)).2⟩ = ((satOccList φ)[wit j]).2.2)
    {pickEdge : Fin (satToSMTIInstance φ).nU → (satToSMTIInstance φ).Edge}
    (hpick_eq : ∀ u : Fin (satToSMTIInstance φ).nU,
      (satToSMTIInstance φ).edges[(pickEdge u).1] =
        satTargetEdge φ.vars.length φ.length (satOccList φ)
          (fun _ h => satOccList_bounds h) varVal wit u)
    {M : Finset (satToSMTIInstance φ).Edge}
    (hM : (satToSMTIInstance φ).toPrefInstance.graph.IsMatching M)
    (hpartnerU : ∀ u : Fin (satToSMTIInstance φ).nU,
      (satToSMTIInstance φ).toPrefInstance.graph.partnerU M u = some (pickEdge u))
    (hAllW : ∀ w : Fin (satToSMTIInstance φ).nW,
      ∃ e ∈ M, (satToSMTIInstance φ).toPrefInstance.graph.wEnd e = w)
    (hWScore_var : ∀ (i : Fin φ.vars.length),
      (varVal i = true → ∃ e ∈ M,
        (satToSMTIInstance φ).toPrefInstance.graph.wEnd e =
          ⟨3 * i.val + 2,
            by change _ < 3 * φ.vars.length + φ.length + (satOccList φ).length; omega⟩ ∧
        (satToSMTIInstance φ).toPrefInstance.valW e = 2) ∧
      (varVal i = false → ∃ e ∈ M,
        (satToSMTIInstance φ).toPrefInstance.graph.wEnd e =
          ⟨3 * i.val,
            by change _ < 3 * φ.vars.length + φ.length + (satOccList φ).length; omega⟩ ∧
        (satToSMTIInstance φ).toPrefInstance.valW e = 2) ∧
      (∃ e ∈ M, (satToSMTIInstance φ).toPrefInstance.graph.wEnd e =
          ⟨3 * i.val + 1,
            by change _ < 3 * φ.vars.length + φ.length + (satOccList φ).length; omega⟩ ∧
        (satToSMTIInstance φ).toPrefInstance.valW e = 1))
    (hWScore_c : ∀ j : Fin φ.length,
      ∃ e ∈ M, (satToSMTIInstance φ).toPrefInstance.graph.wEnd e =
          ⟨3 * φ.vars.length + j.val,
            by change _ < 3 * φ.vars.length + φ.length + (satOccList φ).length; omega⟩ ∧
        (satToSMTIInstance φ).toPrefInstance.valW e = 1)
    (hWScore_q : ∀ l : Fin (satOccList φ).length,
      ∃ e ∈ M, (satToSMTIInstance φ).toPrefInstance.graph.wEnd e =
          ⟨3 * φ.vars.length + φ.length + l.val,
            by change _ < 3 * φ.vars.length + φ.length + (satOccList φ).length; omega⟩ ∧
        (satToSMTIInstance φ).toPrefInstance.valW e = 1) :
    ∀ e : (satToSMTIInstance φ).Edge,
      ¬ (satToSMTIInstance φ).toPrefInstance.IsBlockingEdge M e := by
  let I := satToSMTIInstance φ
  let V := φ.vars.length; let C := φ.length; let occs := satOccList φ
  let hbOcc : ∀ x ∈ occs, x.1 < C ∧ x.2.1 < V := fun _ h => satOccList_bounds h
  rintro e ⟨_, hu, hw⟩
  have hmem : I.edges[e.1] ∈ satVarEdges V ++ satOccEdges V C occs := List.getElem_mem e.1.isLt
  rw [List.mem_append] at hmem
  rcases hmem with hV | hO
  · unfold satVarEdges satVarGadgetEdges at hV
    rw [List.mem_flatMap] at hV
    obtain ⟨i, hi, hd⟩ := hV
    rw [List.mem_range] at hi
    let iFin : Fin V := ⟨i, hi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h
    · obtain ⟨ew, hewM, heww⟩ := hAllW (I.toPrefInstance.graph.wEnd e)
      have hp : I.toPrefInstance.graph.partnerW M (I.toPrefInstance.graph.wEnd e) = some ew :=
        (I.toPrefInstance.graph.partnerW_eq_some_iff hM).2 ⟨hewM, heww⟩
      rw [hp, PrefInstance.valOptW_some] at hw
      have h0 : I.toPrefInstance.valW e = 0 := by
        change ((I.edges[e.1]).2.2.2 : ℝ) = 0; rw [h]; norm_num
      linarith [I.toPrefInstance.valW_nonneg ew]
    · obtain ⟨ew, hewM, heww⟩ := hAllW (I.toPrefInstance.graph.wEnd e)
      have hp : I.toPrefInstance.graph.partnerW M (I.toPrefInstance.graph.wEnd e) = some ew :=
        (I.toPrefInstance.graph.partnerW_eq_some_iff hM).2 ⟨hewM, heww⟩
      rw [hp, PrefInstance.valOptW_some] at hw
      have h0 : I.toPrefInstance.valW e = 0 := by
        change ((I.edges[e.1]).2.2.2 : ℝ) = 0; rw [h]; norm_num
      linarith [I.toPrefInstance.valW_nonneg ew]
    · obtain ⟨ew, hewM, heww, hsc⟩ := (hWScore_var iFin).2.2
      have hwEq : I.toPrefInstance.graph.wEnd e =
          ⟨3 * i + 1, by change _ < 3 * V + C + occs.length; omega⟩ :=
        Fin.ext (by change (I.edges[e.1]).2.1 = _; rw [h])
      have hp : I.toPrefInstance.graph.partnerW M (I.toPrefInstance.graph.wEnd e) = some ew :=
        (I.toPrefInstance.graph.partnerW_eq_some_iff hM).2 ⟨hewM, heww.trans hwEq.symm⟩
      rw [hp, PrefInstance.valOptW_some, hsc] at hw
      have h1 : I.toPrefInstance.valW e = 1 := by
        change ((I.edges[e.1]).2.2.2 : ℝ) = 1; rw [h]; norm_num
      linarith
    · let u : Fin I.nU := I.toPrefInstance.graph.uEnd e
      have huEq : u.val = 3 * i + 1 := by change (I.edges[e.1]).1 = _; rw [h]
      rw [hpartnerU u, PrefInstance.valOptU_some] at hu
      have h1 : I.toPrefInstance.valU e = 1 := by
        change ((I.edges[e.1]).2.2.1 : ℝ) = 1; rw [h]; norm_num
      have hge : (1 : ℝ) ≤ I.toPrefInstance.valU (pickEdge u) := by
        change (1 : ℝ) ≤ ((I.edges[(pickEdge u).1]).2.2.1 : ℝ)
        have hpu : I.edges[(pickEdge u).1] =
            satTargetEdge V C occs hbOcc varVal wit ⟨3 * iFin.val + 1, by omega⟩ := by
          rw [hpick_eq u]; congr 1; exact Fin.ext huEq
        rw [hpu, satTargetEdge_var1]
        cases varVal iFin <;> norm_num
      linarith
    · obtain ⟨ew, hewM, heww, hsc⟩ := (hWScore_var iFin).2.2
      have hwEq : I.toPrefInstance.graph.wEnd e =
          ⟨3 * i + 1, by change _ < 3 * V + C + occs.length; omega⟩ :=
        Fin.ext (by change (I.edges[e.1]).2.1 = _; rw [h])
      have hp : I.toPrefInstance.graph.partnerW M (I.toPrefInstance.graph.wEnd e) = some ew :=
        (I.toPrefInstance.graph.partnerW_eq_some_iff hM).2 ⟨hewM, heww.trans hwEq.symm⟩
      rw [hp, PrefInstance.valOptW_some, hsc] at hw
      have h1 : I.toPrefInstance.valW e = 1 := by
        change ((I.edges[e.1]).2.2.2 : ℝ) = 1; rw [h]; norm_num
      linarith
    · let u : Fin I.nU := I.toPrefInstance.graph.uEnd e
      have huEq : u.val = 3 * i + 2 := by change (I.edges[e.1]).1 = _; rw [h]
      rw [hpartnerU u, PrefInstance.valOptU_some] at hu
      have h1 : I.toPrefInstance.valU e = 1 := by
        change ((I.edges[e.1]).2.2.1 : ℝ) = 1; rw [h]; norm_num
      have hge : (1 : ℝ) ≤ I.toPrefInstance.valU (pickEdge u) := by
        change (1 : ℝ) ≤ ((I.edges[(pickEdge u).1]).2.2.1 : ℝ)
        have hpu : I.edges[(pickEdge u).1] =
            satTargetEdge V C occs hbOcc varVal wit ⟨3 * iFin.val + 2, by omega⟩ := by
          rw [hpick_eq u]; congr 1; exact Fin.ext huEq
        rw [hpu, satTargetEdge_var2]
        cases varVal iFin <;> norm_num
      linarith
  · unfold satOccEdges satOccGadgetEdges at hO
    rw [List.mem_flatMap] at hO
    obtain ⟨⟨⟨j, i, pol⟩, l⟩, hl, hd⟩ := hO
    have hl' := List.mem_zipIdx_iff_getElem?.1 hl
    have hgetOcc := List.getElem?_eq_some_iff.1 hl'
    have hltL : l < occs.length := hgetOcc.1
    have hoccMem : (j, i, pol) ∈ occs := List.mem_of_getElem? hl'
    have hb := satOccList_bounds hoccMem
    dsimp only at hb
    let jFin : Fin C := ⟨j, hb.1⟩
    let iFin : Fin V := ⟨i, hb.2⟩
    let lFin : Fin occs.length := ⟨l, hltL⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h
    · obtain ⟨ew, hewM, heww, hsc⟩ := hWScore_q lFin
      have hwEq : I.toPrefInstance.graph.wEnd e =
          ⟨3 * V + C + l, by change _ < 3 * V + C + occs.length; omega⟩ :=
        Fin.ext (by change (I.edges[e.1]).2.1 = _; rw [h])
      have hp : I.toPrefInstance.graph.partnerW M (I.toPrefInstance.graph.wEnd e) = some ew :=
        (I.toPrefInstance.graph.partnerW_eq_some_iff hM).2 ⟨hewM, heww.trans hwEq.symm⟩
      rw [hp, PrefInstance.valOptW_some, hsc] at hw
      have h1 : I.toPrefInstance.valW e = 1 := by
        change ((I.edges[e.1]).2.2.2 : ℝ) = 1; rw [h]; norm_num
      linarith
    · obtain ⟨ew, hewM, heww, hsc⟩ := hWScore_q lFin
      have hwEq : I.toPrefInstance.graph.wEnd e =
          ⟨3 * V + C + l, by change _ < 3 * V + C + occs.length; omega⟩ :=
        Fin.ext (by change (I.edges[e.1]).2.1 = _; rw [h])
      have hp : I.toPrefInstance.graph.partnerW M (I.toPrefInstance.graph.wEnd e) = some ew :=
        (I.toPrefInstance.graph.partnerW_eq_some_iff hM).2 ⟨hewM, heww.trans hwEq.symm⟩
      rw [hp, PrefInstance.valOptW_some, hsc] at hw
      have h1 : I.toPrefInstance.valW e = 1 := by
        change ((I.edges[e.1]).2.2.2 : ℝ) = 1; rw [h]; norm_num
      linarith
    · by_cases hlw : lFin = wit jFin
      · have hEqOcc : (satOccList φ)[wit jFin] = (j, i, pol) :=
          (congrArg (fun x : Fin (satOccList φ).length => (satOccList φ)[x]) hlw.symm).trans
            hgetOcc.2
        have htrue := hwit_true jFin
        have hvv : varVal iFin = pol := by
          have h2 : (⟨((satOccList φ)[wit jFin]).2.1,
              (satOccList_bounds (List.getElem_mem (wit jFin).isLt)).2⟩ : Fin φ.vars.length) =
              iFin := Fin.ext (by dsimp only [iFin]; rw [hEqOcc])
          rw [h2, hEqOcc] at htrue; exact htrue
        cases hpol : pol
        · rw [hpol] at hvv
          obtain ⟨ew, hewM, heww, hsc⟩ := (hWScore_var iFin).2.1 hvv
          have hwEq : I.toPrefInstance.graph.wEnd e =
              ⟨3 * i, by change _ < 3 * V + C + occs.length; omega⟩ :=
            Fin.ext (by change (I.edges[e.1]).2.1 = _; rw [h, hpol]; simp)
          have hp : I.toPrefInstance.graph.partnerW M (I.toPrefInstance.graph.wEnd e) = some ew :=
            (I.toPrefInstance.graph.partnerW_eq_some_iff hM).2 ⟨hewM, heww.trans hwEq.symm⟩
          rw [hp, PrefInstance.valOptW_some, hsc] at hw
          have h1 : I.toPrefInstance.valW e = 1 := by
            change ((I.edges[e.1]).2.2.2 : ℝ) = 1; rw [h]; norm_num
          linarith
        · rw [hpol] at hvv
          obtain ⟨ew, hewM, heww, hsc⟩ := (hWScore_var iFin).1 hvv
          have hwEq : I.toPrefInstance.graph.wEnd e =
              ⟨3 * i + 2, by change _ < 3 * V + C + occs.length; omega⟩ :=
            Fin.ext (by change (I.edges[e.1]).2.1 = _; rw [h, hpol]; simp)
          have hp : I.toPrefInstance.graph.partnerW M (I.toPrefInstance.graph.wEnd e) = some ew :=
            (I.toPrefInstance.graph.partnerW_eq_some_iff hM).2 ⟨hewM, heww.trans hwEq.symm⟩
          rw [hp, PrefInstance.valOptW_some, hsc] at hw
          have h1 : I.toPrefInstance.valW e = 1 := by
            change ((I.edges[e.1]).2.2.2 : ℝ) = 1; rw [h]; norm_num
          linarith
      · let u : Fin I.nU := I.toPrefInstance.graph.uEnd e
        have huEq : u.val = 3 * V + C + l := by change (I.edges[e.1]).1 = _; rw [h]
        rw [hpartnerU u, PrefInstance.valOptU_some] at hu
        have h2 : I.toPrefInstance.valU e = 2 := by
          change ((I.edges[e.1]).2.2.1 : ℝ) = 2; rw [h]; norm_num
        have h3 : I.toPrefInstance.valU (pickEdge u) = 3 := by
          change ((I.edges[(pickEdge u).1]).2.2.1 : ℝ) = 3
          have hpu : I.edges[(pickEdge u).1] =
              satTargetEdge V C occs hbOcc varVal wit ⟨3 * V + C + lFin.val, by omega⟩ := by
            rw [hpick_eq u]; congr 1; exact Fin.ext huEq
          rw [hpu, satTargetEdge_occ]
          dsimp only
          have hjEq : (⟨(occs[lFin]).1, (hbOcc _ (List.getElem_mem lFin.isLt)).1⟩ : Fin C) =
              jFin := Fin.ext (by change (occs[l]).1 = j; rw [hgetOcc.2])
          rw [hjEq]; simp only [show ¬ lFin = wit jFin from hlw, ↓reduceIte]; norm_num
        linarith
    · obtain ⟨ew, hewM, heww, hsc⟩ := hWScore_c jFin
      have hwEq : I.toPrefInstance.graph.wEnd e =
          ⟨3 * V + j, by change _ < 3 * V + C + occs.length; omega⟩ :=
        Fin.ext (by change (I.edges[e.1]).2.1 = _; rw [h])
      have hp : I.toPrefInstance.graph.partnerW M (I.toPrefInstance.graph.wEnd e) = some ew :=
        (I.toPrefInstance.graph.partnerW_eq_some_iff hM).2 ⟨hewM, heww.trans hwEq.symm⟩
      rw [hp, PrefInstance.valOptW_some, hsc] at hw
      have h1 : I.toPrefInstance.valW e = 1 := by
        change ((I.edges[e.1]).2.2.2 : ℝ) = 1; rw [h]; norm_num
      linarith

private lemma satToSMTI_complete {φ : CNF ℕ} (hSat : φ.Satisfiable) :
    φ.any List.isEmpty = false ∧
      ∃ M : Finset (satToSMTIInstance φ).Edge,
        (satToSMTIInstance φ).toPrefInstance.IsWeaklyStable M ∧
        (satToSMTIInstance φ).nU ≤ M.card := by
  classical
  obtain ⟨σ, hσ⟩ := hSat
  have hnoEmpty : φ.any List.isEmpty = false := by
    rw [List.any_eq_false]
    intro c hc
    have hce := (CNF.eval_eq_true_iff _ _).1 hσ c hc
    obtain ⟨lit, hlit, _⟩ := (Clause.eval_eq_true_iff _ _).1 hce
    cases c with
    | nil => cases hlit
    | cons _ _ => simp
  refine ⟨hnoEmpty, ?_⟩
  let I := satToSMTIInstance φ
  let V := φ.vars.length
  let C := φ.length
  let occs := satOccList φ
  let L := occs.length
  let N := 3 * V + C + L
  have hClauseWit : ∀ j : Fin C, ∃ l : Fin L,
      (occs[l]).1 = j.val ∧
      σ (φ.vars[(occs[l]).2.1]'(satOccList_bounds (List.getElem_mem l.isLt)).2) =
        (occs[l]).2.2 := by
    intro j
    have hce := (CNF.eval_eq_true_iff _ _).1 hσ φ[j] (List.getElem_mem j.isLt)
    obtain ⟨lit, hlit, hlitT⟩ := (Clause.eval_eq_true_iff _ _).1 hce
    have hmem : (j.val, φ.vars.idxOf lit.1, lit.2) ∈ occs :=
      mem_satOccList_iff.2 ⟨j.val, j.isLt, lit, hlit, rfl⟩
    obtain ⟨l, hl, hget⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨⟨l, hl⟩, by simp [hget], ?_⟩
    have hvMem : lit.1 ∈ φ.vars :=
      CNF.mem_vars.2 ⟨φ[j], List.getElem_mem j.isLt, lit.2, by rwa [Prod.mk.eta]⟩
    have hgetV : φ.vars[φ.vars.idxOf lit.1]'(List.idxOf_lt_length_iff.2 hvMem) = lit.1 :=
      List.getElem_idxOf (List.idxOf_lt_length_iff.2 hvMem)
    simp only [Fin.getElem_fin, hget, hgetV, hlitT]
  let wit : Fin C → Fin L := fun j => Classical.choose (hClauseWit j)
  have hwit_clause : ∀ j : Fin C, (occs[wit j]).1 = j.val :=
    fun j => (Classical.choose_spec (hClauseWit j)).1
  have hwit_true : ∀ j : Fin C,
      σ (φ.vars[(occs[wit j]).2.1]'(satOccList_bounds (List.getElem_mem (wit j).isLt)).2) =
        (occs[wit j]).2.2 :=
    fun j => (Classical.choose_spec (hClauseWit j)).2
  let varVal (i : Fin V) : Bool := σ φ.vars[i]
  let hbOcc : ∀ x ∈ occs, x.1 < C ∧ x.2.1 < V := fun _ h => satOccList_bounds h
  let targetEdge : Fin N → DiscreteEdge := satTargetEdge V C occs hbOcc varVal wit
  have htarget_u : ∀ u : Fin N, (targetEdge u).1 = u.val := satTargetEdge_u
  have htarget_mem : ∀ u : Fin N, targetEdge u ∈ I.edges := satTargetEdge_mem hwit_clause
  have htarget_w_inj : ∀ u₁ u₂ : Fin N, (targetEdge u₁).2.1 = (targetEdge u₂).2.1 → u₁ = u₂ :=
    fun _ _ hw => satTargetEdge_w_inj hwit_clause hw
  let pickEdge : Fin N → I.Edge := fun u => Classical.choose (edge_of_mem_satToSMTI (htarget_mem u))
  have hpick_eq : ∀ u : Fin N, I.edges[(pickEdge u).1] = targetEdge u :=
    fun u => Classical.choose_spec (edge_of_mem_satToSMTI (htarget_mem u))
  have hpick_u : ∀ u : Fin N, (I.edges[(pickEdge u).1]).1 = u.val :=
    fun u => by rw [hpick_eq u, htarget_u u]
  let M : Finset I.Edge := Finset.univ.image pickEdge
  have hpick_inj : Function.Injective pickEdge := fun u₁ u₂ h => Fin.ext (by
    have h1 := congrArg (fun e : I.Edge => (I.edges[e.1]).1) h
    rwa [hpick_u u₁, hpick_u u₂] at h1)
  have hCardM : I.nU ≤ M.card := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_fin]; exact le_rfl
  have hM : I.toPrefInstance.graph.IsMatching M := by
    constructor
    · intro e₁ h₁ e₂ h₂ hu
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.1 h₁
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.1 h₂
      have hu' : u₁ = u₂ := Fin.ext (by
        have := congrArg Fin.val hu
        change (I.edges[(pickEdge u₁).1]).1 = (I.edges[(pickEdge u₂).1]).1 at this
        rwa [hpick_u u₁, hpick_u u₂] at this)
      rw [hu']
    · intro e₁ h₁ e₂ h₂ hw
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.1 h₁
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.1 h₂
      have hwVal : (targetEdge u₁).2.1 = (targetEdge u₂).2.1 := by
        rw [← hpick_eq u₁, ← hpick_eq u₂]; exact congrArg Fin.val hw
      rw [htarget_w_inj u₁ u₂ hwVal]
  have hpartnerU : ∀ u : Fin I.nU, I.toPrefInstance.graph.partnerU M u = some (pickEdge u) := by
    intro u
    exact (I.toPrefInstance.graph.partnerU_eq_some_iff hM).2
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Fin.ext (hpick_u u)⟩
  have hAllW : ∀ w : Fin I.nW, ∃ e ∈ M, I.toPrefInstance.graph.wEnd e = w := by
    have hinj : Set.InjOn I.toPrefInstance.graph.wEnd (M : Set I.Edge) :=
      fun e₁ h₁ e₂ h₂ h => hM.wEnd_inj e₁ h₁ e₂ h₂ h
    have hcardImg : (M.image I.toPrefInstance.graph.wEnd).card = Fintype.card (Fin I.nW) := by
      have hle : (M.image I.toPrefInstance.graph.wEnd).card ≤ Fintype.card (Fin I.nW) :=
        Finset.card_le_univ _
      rw [Finset.card_image_of_injOn hinj] at hle ⊢
      have hN : Fintype.card (Fin I.nW) = I.nU := Fintype.card_fin _
      omega
    have hEq : M.image I.toPrefInstance.graph.wEnd = Finset.univ :=
      Finset.eq_univ_of_card _ hcardImg
    intro w
    have hw : w ∈ M.image I.toPrefInstance.graph.wEnd := by rw [hEq]; exact Finset.mem_univ w
    exact Finset.mem_image.1 hw
  have hWScore_var : ∀ (i : Fin V),
      (varVal i = true → ∃ e ∈ M,
        I.toPrefInstance.graph.wEnd e = ⟨3 * i.val + 2, by change _ < N; omega⟩ ∧
        I.toPrefInstance.valW e = 2) ∧
      (varVal i = false → ∃ e ∈ M,
        I.toPrefInstance.graph.wEnd e = ⟨3 * i.val, by change _ < N; omega⟩ ∧
        I.toPrefInstance.valW e = 2) ∧
      (∃ e ∈ M, I.toPrefInstance.graph.wEnd e = ⟨3 * i.val + 1, by change _ < N; omega⟩ ∧
        I.toPrefInstance.valW e = 1) := by
    intro i
    refine ⟨fun hvt => ?_, fun hvf => ?_, ?_⟩
    · let u : Fin N := ⟨3 * i.val + 2, by omega⟩
      have hd : I.edges[(pickEdge u).1] = (3 * i.val + 2, 3 * i.val + 2, 1, 2) := by
        rw [hpick_eq u]; change satTargetEdge V C occs hbOcc varVal wit ⟨3 * i.val + 2, _⟩ = _
        rw [satTargetEdge_var2, hvt]; rfl
      exact ⟨pickEdge u, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Fin.ext (by change (I.edges[(pickEdge u).1]).2.1 = _; rw [hd]),
        by change ((I.edges[(pickEdge u).1]).2.2.2 : ℝ) = 2; rw [hd]; norm_num⟩
    · let u : Fin N := ⟨3 * i.val + 1, by omega⟩
      have hd : I.edges[(pickEdge u).1] = (3 * i.val + 1, 3 * i.val, 1, 2) := by
        rw [hpick_eq u]; change satTargetEdge V C occs hbOcc varVal wit ⟨3 * i.val + 1, _⟩ = _
        rw [satTargetEdge_var1, hvf]; rfl
      exact ⟨pickEdge u, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Fin.ext (by change (I.edges[(pickEdge u).1]).2.1 = _; rw [hd]),
        by change ((I.edges[(pickEdge u).1]).2.2.2 : ℝ) = 2; rw [hd]; norm_num⟩
    · by_cases hvt : varVal i = true
      · let u : Fin N := ⟨3 * i.val + 1, by omega⟩
        have hd : I.edges[(pickEdge u).1] = (3 * i.val + 1, 3 * i.val + 1, 2, 1) := by
          rw [hpick_eq u]; change satTargetEdge V C occs hbOcc varVal wit ⟨3 * i.val + 1, _⟩ = _
          rw [satTargetEdge_var1, hvt]; rfl
        exact ⟨pickEdge u, Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Fin.ext (by change (I.edges[(pickEdge u).1]).2.1 = _; rw [hd]),
          by change ((I.edges[(pickEdge u).1]).2.2.2 : ℝ) = 1; rw [hd]; norm_num⟩
      · have hvf : varVal i = false := Bool.eq_false_iff.2 hvt
        let u : Fin N := ⟨3 * i.val + 2, by omega⟩
        have hd : I.edges[(pickEdge u).1] = (3 * i.val + 2, 3 * i.val + 1, 2, 1) := by
          rw [hpick_eq u]; change satTargetEdge V C occs hbOcc varVal wit ⟨3 * i.val + 2, _⟩ = _
          rw [satTargetEdge_var2, hvf]; rfl
        exact ⟨pickEdge u, Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Fin.ext (by change (I.edges[(pickEdge u).1]).2.1 = _; rw [hd]),
          by change ((I.edges[(pickEdge u).1]).2.2.2 : ℝ) = 1; rw [hd]; norm_num⟩
  have hWScore_c : ∀ j : Fin C,
      ∃ e ∈ M, I.toPrefInstance.graph.wEnd e = ⟨3 * V + j.val, by change _ < N; omega⟩ ∧
        I.toPrefInstance.valW e = 1 := by
    intro j
    let u : Fin N := ⟨3 * V + C + (wit j).val, by omega⟩
    have hd : I.edges[(pickEdge u).1] = (3 * V + C + (wit j).val, 3 * V + j.val, 1, 1) := by
      rw [hpick_eq u]
      change satTargetEdge V C occs hbOcc varVal wit ⟨3 * V + C + (wit j).val, _⟩ = _
      rw [satTargetEdge_occ]
      dsimp only
      have hjEq : (⟨(occs[wit j]).1, (hbOcc _ (List.getElem_mem (wit j).isLt)).1⟩ : Fin C) = j :=
        Fin.ext (hwit_clause j)
      rw [hjEq]; simp only [↓reduceIte, hwit_clause j]
    exact ⟨pickEdge u, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Fin.ext (by change (I.edges[(pickEdge u).1]).2.1 = _; rw [hd]),
      by change ((I.edges[(pickEdge u).1]).2.2.2 : ℝ) = 1; rw [hd]; norm_num⟩
  have hWScore_q : ∀ l : Fin L,
      ∃ e ∈ M, I.toPrefInstance.graph.wEnd e = ⟨3 * V + C + l.val, by change _ < N; omega⟩ ∧
        I.toPrefInstance.valW e = 1 := by
    intro l
    let j : Fin C := ⟨(occs[l]).1, (hbOcc _ (List.getElem_mem l.isLt)).1⟩
    by_cases hlw : l = wit j
    · let u : Fin N := ⟨3 * V + j.val, by omega⟩
      have hd : I.edges[(pickEdge u).1] = (3 * V + j.val, 3 * V + C + l.val, l.val, 1) := by
        rw [hpick_eq u]; change satTargetEdge V C occs hbOcc varVal wit ⟨3 * V + j.val, _⟩ = _
        rw [satTargetEdge_clause, ← hlw]
      exact ⟨pickEdge u, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Fin.ext (by change (I.edges[(pickEdge u).1]).2.1 = _; rw [hd]),
        by change ((I.edges[(pickEdge u).1]).2.2.2 : ℝ) = 1; rw [hd]; norm_num⟩
    · let u : Fin N := ⟨3 * V + C + l.val, by omega⟩
      have hd : I.edges[(pickEdge u).1] = (3 * V + C + l.val, 3 * V + C + l.val, 3, 1) := by
        rw [hpick_eq u]; change satTargetEdge V C occs hbOcc varVal wit ⟨3 * V + C + l.val, _⟩ = _
        rw [satTargetEdge_occ]
        dsimp only
        have hne : ¬ l = wit ⟨(occs[l]).1, (hbOcc _ (List.getElem_mem l.isLt)).1⟩ := hlw
        simp only [hne, ↓reduceIte]
      exact ⟨pickEdge u, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Fin.ext (by change (I.edges[(pickEdge u).1]).2.1 = _; rw [hd]),
        by change ((I.edges[(pickEdge u).1]).2.2.2 : ℝ) = 1; rw [hd]; norm_num⟩
  -- Prove `M` is weakly stable: no edge in `I.edges` blocks `M`.
  refine ⟨M, ⟨hM, satToSMTI_complete_no_blocking hwit_true hpick_eq hM hpartnerU hAllW
    hWScore_var hWScore_c hWScore_q⟩, hCardM⟩

/-- Correctness equivalence of `satToSMTI`. -/
theorem satToSMTI_mem_iff (φ : CNF ℕ) :
    satToSMTI φ ∈ MaxSMTI_OneSided ↔ φ ∈ SAT := by
  unfold satToSMTI
  split_ifs with hEmpty
  · rw [mem_SAT, mem_maxSMTI_oneSided_iff]
    constructor
    · rintro ⟨_, _, M, _, hCard⟩
      have h0 : M.card = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun e _ =>
        absurd e.1.isLt (by simp))
      omega
    · intro hSat
      have := (satToSMTI_complete hSat).1
      rw [hEmpty] at this; cases this
  · rw [mem_SAT, mem_maxSMTI_oneSided_iff]
    simp only [Bool.not_eq_true] at hEmpty
    change ((satToSMTIInstance φ).Simple ∧ (satToSMTIInstance φ).OneSidedTies ∧
        ∃ M : Finset (satToSMTIInstance φ).Edge,
          (satToSMTIInstance φ).toPrefInstance.IsWeaklyStable M ∧
          (satToSMTIInstance φ).nU ≤ M.card) ↔ φ.Satisfiable
    constructor
    · rintro ⟨_, _, M, hStab, hCard⟩
      exact satToSMTI_sound hStab hCard
    · intro hSat
      exact ⟨satToSMTIInstance_simple φ, satToSMTIInstance_oneSidedTies φ,
        (satToSMTI_complete hSat).2⟩

/-! ### Polynomial-time computability of `satToSMTI` -/

private theorem computableInPolyTime_satOccList :
    ComputableInPolyTime satOccList encCNF
      (encList (encPair encUnary (encPair encUnary encBool))) := by
  unfold satOccList
  have hzip : ComputableInPolyTime (fun φ : CNF ℕ => φ.zipIdx) encCNF
      (encList (encPair (encList (encPair encNat encBool)) encUnary)) :=
    ComputableInPolyTime.zipIdx (encList (encPair encNat encBool))
  apply ComputableInPolyTime.flatMapWithInput hzip
  have hlist : ComputableInPolyTime
      (fun p : CNF ℕ × (Clause ℕ × ℕ) => p.2.1)
      (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
      (encList (encPair encNat encBool)) :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  apply ComputableInPolyTime.mapWithInput hlist
  have hj : ComputableInPolyTime
      (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.1.2.2)
      (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        (encPair encNat encBool)) encUnary :=
    ComputableInPolyTime.snd'
      (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
  have hvars : ComputableInPolyTime
      (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.1.1.vars)
      (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        (encPair encNat encBool)) (encList encNat) :=
    SAT.computableInPolyTime_vars.comp'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
  have hvar : ComputableInPolyTime
      (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.2.1)
      (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        (encPair encNat encBool)) encNat :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have hidx : ComputableInPolyTime
      (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.1.1.vars.idxOf q.2.1)
      (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        (encPair encNat encBool)) encUnary :=
    (ComputableInPolyTime.idxOf encNat).comp' (hvars.prod hvar)
  have hpol : ComputableInPolyTime
      (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.2.2)
      (encPair (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
        (encPair encNat encBool)) encBool :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  exact hj.prod (hidx.prod hpol)

private theorem computableInPolyTime_satVarEdges :
    ComputableInPolyTime satVarEdges encUnary (encList encDiscreteEdge) := by
  unfold satVarEdges
  have hr : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.range
  apply ComputableInPolyTime.flatMapWithInput hr
  unfold satVarGadgetEdges
  have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd' ComputableInPolyTime.id'
  have h3i : ComputableInPolyTime (fun p : ℕ × ℕ => 3 * p.2) (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hi)
  have h3i1 : ComputableInPolyTime (fun p : ℕ × ℕ => 3 * p.2 + 1)
      (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hi)
        (ComputableInPolyTime.const 1))
  have h3i2 : ComputableInPolyTime (fun p : ℕ × ℕ => 3 * p.2 + 2)
      (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hi)
        (ComputableInPolyTime.const 2))
  have mkE {fU fW fRU fRW : ℕ × ℕ → ℕ}
      (h1 : ComputableInPolyTime fU (encPair encUnary encUnary) encNat)
      (h2 : ComputableInPolyTime fW (encPair encUnary encUnary) encNat)
      (h3 : ComputableInPolyTime fRU (encPair encUnary encUnary) encNat)
      (h4 : ComputableInPolyTime fRW (encPair encUnary encUnary) encNat) :
      ComputableInPolyTime (fun p => (fU p, fW p, fRU p, fRW p))
        (encPair encUnary encUnary) encDiscreteEdge :=
    h1.prod (h2.prod (h3.prod h4))
  have he1 := mkE h3i h3i (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 0)
  have he2 := mkE h3i h3i2 (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  have he3 := mkE h3i1 h3i1 (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
  have he4 := mkE h3i1 h3i (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have he5 := mkE h3i2 h3i1 (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
  have he6 := mkE h3i2 h3i2 (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.cons' he1
    (ComputableInPolyTime.cons' he2
      (ComputableInPolyTime.cons' he3
        (ComputableInPolyTime.cons' he4
          (ComputableInPolyTime.cons' he5
            (ComputableInPolyTime.cons' he6 (ComputableInPolyTime.const []))))))

private theorem computableInPolyTime_satOccEdges :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ × Bool) => satOccEdges p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary)
        (encList (encPair encUnary (encPair encUnary encBool))))
      (encList encDiscreteEdge) := by
  unfold satOccEdges
  let encOcc : (ℕ × ℕ × Bool) ↪ List Bool := encPair encUnary (encPair encUnary encBool)
  let encIn : ((ℕ × ℕ) × List (ℕ × ℕ × Bool)) ↪ List Bool :=
    encPair (encPair encUnary encUnary) (encList encOcc)
  have hzip : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × ℕ × Bool) => p.2.zipIdx)
      encIn (encList (encPair encOcc encUnary)) :=
    (ComputableInPolyTime.zipIdx encOcc).comp' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  apply ComputableInPolyTime.flatMapWithInput hzip
  unfold satOccGadgetEdges
  let encDom := encPair encIn (encPair encOcc encUnary)
  have hV : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ × Bool)) × ((ℕ × ℕ × Bool) × ℕ) =>
      q.1.1.1) encDom encUnary :=
    ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
  have hC : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ × Bool)) × ((ℕ × ℕ × Bool) × ℕ) =>
      q.1.1.2) encDom encUnary :=
    ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
  have hj : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ × Bool)) × ((ℕ × ℕ × Bool) × ℕ) =>
      q.2.1.1) encDom encUnary :=
    ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id'))
  have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ × Bool)) × ((ℕ × ℕ × Bool) × ℕ) =>
      q.2.1.2.1) encDom encUnary :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')))
  have hpol : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (ℕ × ℕ × Bool)) × ((ℕ × ℕ × Bool) × ℕ) =>
        q.2.1.2.2) encDom encBool :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')))
  have hl : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ × Bool)) × ((ℕ × ℕ × Bool) × ℕ) =>
      q.2.2) encDom encUnary :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have h3V := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hV
  have h3Vj := ComputableInPolyTime.unary_to_binary.comp'
    (ComputableInPolyTime.unary_add' h3V hj)
  have h3VCl := ComputableInPolyTime.unary_to_binary.comp'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' h3V hC) hl)
  have hlBin := ComputableInPolyTime.unary_to_binary.comp' hl
  have h3i := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hi
  have ht : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ × Bool)) × ((ℕ × ℕ × Bool) × ℕ) =>
      if q.2.1.2.2 = true then 3 * q.2.1.2.1 + 2 else 3 * q.2.1.2.1) encDom encNat :=
    ComputableInPolyTime.ite' hpol
      (ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.unary_add' h3i (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.unary_to_binary.comp' h3i)
  have mkE {fU fW fRU fRW : ((ℕ × ℕ) × List (ℕ × ℕ × Bool)) × ((ℕ × ℕ × Bool) × ℕ) → ℕ}
      (h1 : ComputableInPolyTime fU encDom encNat)
      (h2 : ComputableInPolyTime fW encDom encNat)
      (h3 : ComputableInPolyTime fRU encDom encNat)
      (h4 : ComputableInPolyTime fRW encDom encNat) :
      ComputableInPolyTime (fun q => (fU q, fW q, fRU q, fRW q)) encDom encDiscreteEdge :=
    h1.prod (h2.prod (h3.prod h4))
  have he1 := mkE h3Vj h3VCl hlBin (ComputableInPolyTime.const 1)
  have he2 := mkE h3VCl h3VCl (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 1)
  have he3 := mkE h3VCl ht (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
  have he4 := mkE h3VCl h3Vj (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.cons' he1
    (ComputableInPolyTime.cons' he2
      (ComputableInPolyTime.cons' he3
        (ComputableInPolyTime.cons' he4 (ComputableInPolyTime.const []))))

/-- `satToSMTI` is computable in polynomial time. -/
theorem computableInPolyTime_satToSMTI :
    ComputableInPolyTime satToSMTI encCNF (encPair encDiscretePrefInstance encNat) := by
  unfold satToSMTI
  have hEmpty : ComputableInPolyTime (fun φ : CNF ℕ => φ.any List.isEmpty) encCNF encBool := by
    have htest : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.isEmpty)
        (encPair encCNF (encList (encPair encNat encBool))) encBool := by
      have hlen : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.length)
          (encPair encCNF (encList (encPair encNat encBool))) encUnary :=
        SAT.computableInPolyTime_clause_length
          (ComputableInPolyTime.snd' ComputableInPolyTime.id')
      have hbeq : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.length == 0)
          (encPair encCNF (encList (encPair encNat encBool))) encBool :=
        ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 0)
      have heq : (fun p : CNF ℕ × Clause ℕ => p.2.isEmpty) =
          (fun p : CNF ℕ × Clause ℕ => p.2.length == 0) := by
        funext ⟨_, c⟩; cases c <;> rfl
      rwa [heq]
    exact ComputableInPolyTime.anyWithInput ComputableInPolyTime.id' htest
  have hInst : ComputableInPolyTime satToSMTIInstance encCNF encDiscretePrefInstance := by
    unfold satToSMTIInstance
    have hV : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encUnary :=
      SAT.computableInPolyTime_vars_length ComputableInPolyTime.id'
    have hC : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
      SAT.computableInPolyTime_length ComputableInPolyTime.id'
    have hOcc := computableInPolyTime_satOccList
    have hL : ComputableInPolyTime (fun φ : CNF ℕ => (satOccList φ).length) encCNF encUnary :=
      (ComputableInPolyTime.length_list _).comp' hOcc
    have hN : ComputableInPolyTime
        (fun φ : CNF ℕ => 3 * φ.vars.length + φ.length + (satOccList φ).length)
        encCNF encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hV) hC) hL
    have hVE : ComputableInPolyTime (fun φ : CNF ℕ => satVarEdges φ.vars.length)
        encCNF (encList encDiscreteEdge) :=
      computableInPolyTime_satVarEdges.comp' hV
    have hOE : ComputableInPolyTime
        (fun φ : CNF ℕ => satOccEdges φ.vars.length φ.length (satOccList φ))
        encCNF (encList encDiscreteEdge) :=
      computableInPolyTime_satOccEdges.comp' ((hV.prod hC).prod hOcc)
    have hE := ComputableInPolyTime.listAppend' hVE hOE
    exact computableInPolyTime_discretePref_mk hN hN hE
  have hPair : ComputableInPolyTime
      (fun φ : CNF ℕ => (satToSMTIInstance φ, (satToSMTIInstance φ).nU))
      encCNF (encPair encDiscretePrefInstance encNat) :=
    hInst.prod (ComputableInPolyTime.unary_to_binary.comp'
      (computableInPolyTime_discretePref_nU hInst))
  exact ComputableInPolyTime.ite' hEmpty
    (ComputableInPolyTime.const ((⟨1, 1, []⟩ : DiscretePrefInstance), 1)) hPair

/-- Polynomial-time many-one reduction from `SAT` to `MaxSMTI_OneSided`. -/
theorem polyTimeReducible_SAT_maxSMTI_oneSided :
    PolyTimeReducible encCNF (encPair encDiscretePrefInstance encNat) SAT MaxSMTI_OneSided :=
  ⟨satToSMTI, computableInPolyTime_satToSMTI, fun φ => (satToSMTI_mem_iff φ).symm⟩

/-- **Manlove et al. (2002) (unconditional)** (`main.tex:247`): `MaxSMTI_OneSided` is NP-hard
under standard Lean axioms. -/
theorem maxSMTI_oneSided_npHard :
    NPHard (encPair encDiscretePrefInstance encNat) MaxSMTI_OneSided :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_maxSMTI_oneSided

end

end Papers.arxiv_2310_12269
