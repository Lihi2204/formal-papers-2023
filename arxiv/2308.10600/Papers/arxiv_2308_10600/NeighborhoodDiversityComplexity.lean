module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10600.VertexCoverTrimAlg

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_10600.ForbiddenClique
import Papers.arxiv_2308_10600.NeighborhoodDiversity

/-!
# Polynomial-Time Neighborhood-Diversity Kernelization, Corollary 3, and Witnesses

Constructs the explicit polynomial-time exact twin-partition kernelization `ndKernel` for `BRAC`
parameterized by `nd(G) + b` on multi-tape Turing machines, establishing `IsKernelization`,
`HasKernel`, `BRAC ∈ FPT encBRAC ndBendParam`, and **Corollary 3** (`main.tex:816`), together with
concrete non-degenerate `BRACInstance` witnesses (`k5InstanceBRAC`).

## Main definitions

* `areTwinOrEqBool`, `twinReps`, `twinClassLen`, `isCliqueClassBool`, `inNdCoverRep`, `ndCover`,
  `ndKernel`, `ndKernelSizeBound`: polynomial-time exact twin-partition kernelization.
* `k5InstanceBRAC`: concrete non-degenerate `K_5` yes-instance witness (`∈ BRAC`).

## Main results

* `ndKernel_polyTime`, `ndKernel_mem_iff`, `numEdges_ndKernel_le`, `ndKernel_isKernelization`,
  `brac_hasKernel_nd`, `brac_mem_FPT_nd`.
* `brac_decidableInTimeO_nd` (**Corollary 3**, `main.tex:816`):
  `2 ^ (b ^ O(nd(G))) + poly(|enc|)` deterministic multi-tape TM time bound.
* `mem_BRAC_k5InstanceBRAC`, `k5InstanceBRAC_params`: non-degenerate yes-instance witnesses.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Complexity Cslib.Polygonal Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### 2. Polynomial-Time Exact Twin-Partition Kernel (`ndKernel`) and Corollary 3 -/

/-- Boolean equivalence relation `u = v ∨ G.AreTwins u v` on vertex list `V`. -/
@[expose] def areTwinOrEqBool (G : Cslib.Complexity.Graph) (V : List ℕ) (u v : ℕ) : Bool :=
  V.all fun w => decide (w = u) || decide (w = v) || (G.adjBool u w == G.adjBool v w)

/-- First index in `0..V.length-1` of each twin equivalence class of `G` on `V`. -/
@[expose] def twinReps (G : Cslib.Complexity.Graph) (V : List ℕ) : List ℕ :=
  (List.range V.length).filter fun i =>
    !((List.range i).any fun j => areTwinOrEqBool G V (V.getD j 0) (V.getD i 0))

/-- Size of the twin equivalence class represented by index `r`. -/
@[expose] def twinClassLen (G : Cslib.Complexity.Graph) (V : List ℕ) (r : ℕ) : ℕ :=
  V.countP (areTwinOrEqBool G V (V.getD r 0))

/-- Boolean test whether the twin class of representative `r` is a clique in `G`. -/
@[expose] def isCliqueClassBool (G : Cslib.Complexity.Graph) (V : List ℕ) (r : ℕ) : Bool :=
  decide (twinClassLen G V r ≤ 1) ||
    V.any fun u => areTwinOrEqBool G V (V.getD r 0) u && G.adjBool (V.getD r 0) u

/-- Whether twin-class representative `r` is placed into the canonical twin-partition vertex
cover (clique classes plus the smaller class of every adjacent pair of independent classes). -/
@[expose] def inNdCoverRep (G : Cslib.Complexity.Graph) (V : List ℕ) (reps : List ℕ) (r : ℕ) :
    Bool :=
  isCliqueClassBool G V r ||
    reps.any fun r2 =>
      !(isCliqueClassBool G V r2) && decide (r ≠ r2) &&
        G.adjBool (V.getD r 0) (V.getD r2 0) &&
        (decide (twinClassLen G V r < twinClassLen G V r2) ||
          (decide (twinClassLen G V r = twinClassLen G V r2) && decide (r < r2)))

/-- Canonical polynomial-time vertex cover built from the exact twin partition of `G`. -/
@[expose] def ndCover (G : Cslib.Complexity.Graph) : List ℕ :=
  let V := G.distinctVertices
  let reps := twinReps G V
  V.filter fun v =>
    reps.any fun r => inNdCoverRep G V reps r && areTwinOrEqBool G V (V.getD r 0) v

/-- Polynomial-time neighborhood-diversity kernelization for `BRAC` (`main.tex:812-818`). -/
@[expose] def ndKernel (inst : BRACInstance) : BRACInstance :=
  let G := inst.graph
  let V := G.distinctVertices
  let reps := twinReps G V
  let C := ndCover G
  if decide (5 * reps.length + min (V.length + 1) inst.b < C.length) then noInstanceBRAC
  else vcTrimInstance inst C

section NdPolyTime

attribute [local fun_prop] listGetD_comp

private theorem areTwinOrEqBool_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {V : γ → List ℕ} {u v : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => areTwinOrEqBool (G x) (V x) (u x) (v x)) enc encBool := by
  unfold areTwinOrEqBool
  refine allWithInput hV ?_
  polytime

private theorem twinReps_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {V : γ → List ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hV : ComputableInPolyTime V enc (encList encNat)) :
    ComputableInPolyTime (fun x => twinReps (G x) (V x)) enc (encList encUnary) := by
  unfold twinReps
  refine filterWithInput (by polytime) ?_
  have hany : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (List.range p.2).any fun j =>
          areTwinOrEqBool (G p.1) (V p.1) ((V p.1).getD j 0) ((V p.1).getD p.2 0))
      (encPair enc encUnary) encBool := by
    refine anyWithInput (by polytime) ?_
    exact areTwinOrEqBool_polyTime (by polytime) (by polytime)
      (listGetDWithInput (by polytime) (ComputableInPolyTime.snd _ _) 0)
      (listGetDWithInput (by polytime)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) 0)
  exact bool_not.comp hany

private theorem twinClassLen_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {V : γ → List ℕ} {r : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => twinClassLen (G x) (V x) (r x)) enc encUnary := by
  unfold twinClassLen
  have htest : ComputableInPolyTime
      (fun p : γ × ℕ => areTwinOrEqBool (G p.1) (V p.1) ((V p.1).getD (r p.1) 0) p.2)
      (encPair enc encNat) encBool :=
    (areTwinOrEqBool_polyTime (hG.comp (ComputableInPolyTime.fst enc encNat))
      (hV.comp (ComputableInPolyTime.fst enc encNat))
      (listGetDWithInput (hV.comp (ComputableInPolyTime.fst enc encNat))
        (hr.comp (ComputableInPolyTime.fst enc encNat)) 0)
      (ComputableInPolyTime.snd enc encNat)).of_enc_eq fun _ => rfl
  have hfilt := filterWithInput
    (test := fun a b => areTwinOrEqBool (G a) (V a) ((V a).getD (r a) 0) b) hV htest
  have hlen : ComputableInPolyTime (fun L : List ℕ => L.length) (encList encNat) encUnary := by
    polytime
  exact (hlen.comp hfilt).of_enc_eq fun x => by
    congr 1; exact List.countP_eq_length_filter

private theorem isCliqueClassBool_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {V : γ → List ℕ} {r : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => isCliqueClassBool (G x) (V x) (r x)) enc encBool := by
  unfold isCliqueClassBool
  have hcl := twinClassLen_polyTime hG hV hr
  have hany : ComputableInPolyTime
      (fun x => (V x).any fun u =>
        areTwinOrEqBool (G x) (V x) ((V x).getD (r x) 0) u &&
          (G x).adjBool ((V x).getD (r x) 0) u)
      enc encBool := by
    refine anyWithInput hV ?_
    have hvr : ComputableInPolyTime (fun p : γ × ℕ => (V p.1).getD (r p.1) 0)
        (encPair enc encNat) encNat :=
      (listGetDWithInput (hV.comp (ComputableInPolyTime.fst enc encNat))
        (hr.comp (ComputableInPolyTime.fst enc encNat)) 0).of_enc_eq fun _ => rfl
    have htw : ComputableInPolyTime
        (fun p : γ × ℕ => areTwinOrEqBool (G p.1) (V p.1) ((V p.1).getD (r p.1) 0) p.2)
        (encPair enc encNat) encBool :=
      (areTwinOrEqBool_polyTime (hG.comp (ComputableInPolyTime.fst enc encNat))
        (hV.comp (ComputableInPolyTime.fst enc encNat)) hvr
        (ComputableInPolyTime.snd enc encNat)).of_enc_eq fun _ => rfl
    polytime
  polytime

private theorem inNdCoverRep_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {V : γ → List ℕ} {reps : γ → List ℕ} {r : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hreps : ComputableInPolyTime reps enc (encList encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => inNdCoverRep (G x) (V x) (reps x) (r x)) enc encBool := by
  unfold inNdCoverRep
  have hcl1 := isCliqueClassBool_polyTime hG hV hr
  have hany : ComputableInPolyTime
      (fun x => (reps x).any fun r2 =>
        !(isCliqueClassBool (G x) (V x) r2) && decide (r x ≠ r2) &&
          (G x).adjBool ((V x).getD (r x) 0) ((V x).getD r2 0) &&
          (decide (twinClassLen (G x) (V x) (r x) < twinClassLen (G x) (V x) r2) ||
            (decide (twinClassLen (G x) (V x) (r x) = twinClassLen (G x) (V x) r2) &&
              decide (r x < r2))))
      enc encBool := by
    refine anyWithInput hreps ?_
    have hcl2 : ComputableInPolyTime
        (fun p : γ × ℕ => isCliqueClassBool (G p.1) (V p.1) p.2)
        (encPair enc encUnary) encBool :=
      (isCliqueClassBool_polyTime (hG.comp (ComputableInPolyTime.fst enc encUnary))
        (hV.comp (ComputableInPolyTime.fst enc encUnary))
        (ComputableInPolyTime.snd enc encUnary)).of_enc_eq fun _ => rfl
    have hlen1 : ComputableInPolyTime
        (fun p : γ × ℕ => twinClassLen (G p.1) (V p.1) (r p.1))
        (encPair enc encUnary) encUnary :=
      (twinClassLen_polyTime (hG.comp (ComputableInPolyTime.fst enc encUnary))
        (hV.comp (ComputableInPolyTime.fst enc encUnary))
        (hr.comp (ComputableInPolyTime.fst enc encUnary))).of_enc_eq fun _ => rfl
    have hlen2 : ComputableInPolyTime
        (fun p : γ × ℕ => twinClassLen (G p.1) (V p.1) p.2)
        (encPair enc encUnary) encUnary :=
      (twinClassLen_polyTime (hG.comp (ComputableInPolyTime.fst enc encUnary))
        (hV.comp (ComputableInPolyTime.fst enc encUnary))
        (ComputableInPolyTime.snd enc encUnary)).of_enc_eq fun _ => rfl
    have hvr1 : ComputableInPolyTime (fun p : γ × ℕ => (V p.1).getD (r p.1) 0)
        (encPair enc encUnary) encNat :=
      (listGetDWithInput (hV.comp (ComputableInPolyTime.fst enc encUnary))
        (hr.comp (ComputableInPolyTime.fst enc encUnary)) 0).of_enc_eq fun _ => rfl
    have hvr2 : ComputableInPolyTime (fun p : γ × ℕ => (V p.1).getD p.2 0)
        (encPair enc encUnary) encNat :=
      (listGetDWithInput (hV.comp (ComputableInPolyTime.fst enc encUnary))
        (ComputableInPolyTime.snd enc encUnary) 0).of_enc_eq fun _ => rfl
    polytime
  polytime

/-- `ndCover` is computable in polynomial time. -/
theorem ndCover_polyTime {γ : Type} {enc : γ ↪ List Bool} {G : γ → Cslib.Complexity.Graph}
    (hG : ComputableInPolyTime G enc encGraph) :
    ComputableInPolyTime (fun x => ndCover (G x)) enc (encList encNat) := by
  unfold ndCover
  have hV : ComputableInPolyTime (fun x => (G x).distinctVertices) enc (encList encNat) := by
    polytime
  have hreps := twinReps_polyTime hG hV
  refine filterWithInput hV ?_
  refine anyWithInput ((hreps.comp (ComputableInPolyTime.fst enc encNat)).of_enc_eq fun _ => rfl) ?_
  have hinc : ComputableInPolyTime
      (fun q : (γ × ℕ) × ℕ =>
        inNdCoverRep (G q.1.1) (G q.1.1).distinctVertices
          (twinReps (G q.1.1) (G q.1.1).distinctVertices) q.2)
      (encPair (encPair enc encNat) encUnary) encBool :=
    (inNdCoverRep_polyTime
      (hG.comp ((ComputableInPolyTime.fst enc encNat).comp
        (ComputableInPolyTime.fst (encPair enc encNat) encUnary)))
      (hV.comp ((ComputableInPolyTime.fst enc encNat).comp
        (ComputableInPolyTime.fst (encPair enc encNat) encUnary)))
      (hreps.comp ((ComputableInPolyTime.fst enc encNat).comp
        (ComputableInPolyTime.fst (encPair enc encNat) encUnary)))
      (ComputableInPolyTime.snd (encPair enc encNat) encUnary)).of_enc_eq fun _ => rfl
  have htw : ComputableInPolyTime
      (fun q : (γ × ℕ) × ℕ =>
        areTwinOrEqBool (G q.1.1) (G q.1.1).distinctVertices
          ((G q.1.1).distinctVertices.getD q.2 0) q.1.2)
      (encPair (encPair enc encNat) encUnary) encBool :=
    (areTwinOrEqBool_polyTime
      (hG.comp ((ComputableInPolyTime.fst enc encNat).comp
        (ComputableInPolyTime.fst (encPair enc encNat) encUnary)))
      (hV.comp ((ComputableInPolyTime.fst enc encNat).comp
        (ComputableInPolyTime.fst (encPair enc encNat) encUnary)))
      (listGetDWithInput
        (hV.comp ((ComputableInPolyTime.fst enc encNat).comp
          (ComputableInPolyTime.fst (encPair enc encNat) encUnary)))
        (ComputableInPolyTime.snd (encPair enc encNat) encUnary) 0)
      ((ComputableInPolyTime.snd enc encNat).comp
        (ComputableInPolyTime.fst (encPair enc encNat) encUnary))).of_enc_eq fun _ => rfl
  polytime

/-- `ndKernel` is computable in polynomial time. -/
theorem ndKernel_polyTime : ComputableInPolyTime ndKernel encBRAC encBRAC := by
  unfold ndKernel
  have hG : ComputableInPolyTime (fun inst : BRACInstance => inst.graph) encBRAC encGraph :=
    encBRAC_graph_polyTime id'
  have hV : ComputableInPolyTime (fun inst : BRACInstance => inst.graph.distinctVertices)
      encBRAC (encList encNat) := by polytime
  have hreps := twinReps_polyTime hG hV
  have hC := ndCover_polyTime hG
  have hbCap : ComputableInPolyTime
      (fun inst : BRACInstance => min (inst.graph.distinctVertices.length + 1) inst.b)
      encBRAC encUnary :=
    binary_min_unary' (by polytime) (encBRAC_b_polyTime id')
  have hcond : ComputableInPolyTime
      (fun inst : BRACInstance =>
        decide (5 * (twinReps inst.graph inst.graph.distinctVertices).length +
          min (inst.graph.distinctVertices.length + 1) inst.b < (ndCover inst.graph).length))
      encBRAC encBool := by
    polytime
  exact ComputableInPolyTime.ite hcond (const noInstanceBRAC) (vcTrimInstance_polyTime id' hC)

end NdPolyTime

/-- Transitivity of `u = v ∨ G.AreTwins u v` on any simple graph. -/
private theorem eq_or_areTwins_trans {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h1 : u = v ∨ G.AreTwins u v) (h2 : v = w ∨ G.AreTwins v w) :
    u = w ∨ G.AreTwins u w := by
  rcases h1 with rfl | h1
  · exact h2
  rcases h2 with rfl | h2
  · exact Or.inr h1
  by_cases huw : u = w
  · exact Or.inl huw
  right
  refine SimpleGraph.areTwins_iff.mpr ⟨huw, fun x hxu hxw => ?_⟩
  by_cases hxv : x = v
  · subst hxv
    constructor
    · intro huv
      by_contra hvw
      have huw_adj : G.Adj u w := ((h2.adj_iff h1.ne huw).mp huv.symm).symm
      have hnot_uw : ¬ G.Adj u w :=
        mt (h1.adj_iff (Ne.symm huw) (Ne.symm h2.ne)).mp (fun h => hvw h.symm)
      exact hnot_uw huw_adj
    · intro hvw
      by_contra huv
      have huw_adj : G.Adj u w := (h1.adj_iff (Ne.symm huw) (Ne.symm h2.ne)).mpr hvw.symm
      have hnot_uw : ¬ G.Adj u w := fun h => huv ((h2.adj_iff h1.ne huw).mpr h.symm).symm
      exact hnot_uw huw_adj
  · exact (h1.adj_iff hxu hxv).trans (h2.adj_iff hxv hxw)

/-- Structural specification of `ndCover` and `twinReps`: `twinReps.length ≤ nd(G)`, `ndCover`
is a vertex cover of `G.induced`, `V \ ndCover` has at most `twinReps.length` distinct `vcType`s,
and if `inst ∈ BRAC` then `(ndCover G).length ≤ 5 * twinReps.length + inst.b`. -/
private theorem ndCover_spec (inst : BRACInstance) :
    let G := inst.graph
    let V := G.distinctVertices
    let reps := twinReps G V
    let C := ndCover G
    reps.length ≤ G.induced.neighborhoodDiversity ∧
    (∀ u v : {w // w ∈ G.vertices}, G.induced.Adj u v → u.1 ∈ C ∨ v.1 ∈ C) ∧
    (let V2S : Set {w // w ∈ G.vertices} := (twoCoreVerts G.induced : Set _)
     let G2 := G.induced.induce V2S
     let C2 : Finset V2S := Finset.univ.filter fun v => v.1.1 ∈ C
     ((Finset.univ \ C2).image (vcType G2 C2)).card ≤ reps.length) ∧
    (inst ∈ BRAC → C.length ≤ 5 * reps.length + inst.b) := by
  classical
  set G := inst.graph
  set V := G.distinctVertices
  set reps := twinReps G V
  set C := ndCover G
  have hV_nd : V.Nodup := G.nodup_distinctVertices
  have hV_mem : ∀ u, u ∈ V ↔ u ∈ G.vertices := fun u => Graph.mem_distinctVertices
  have htw_iff : ∀ u v : {w // w ∈ G.vertices},
      areTwinOrEqBool G V u.1 v.1 = true ↔ u = v ∨ G.induced.AreTwins u v := by
    intro u v
    simp only [areTwinOrEqBool, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, SimpleGraph.areTwins_iff, Subtype.ext_iff]
    constructor
    · intro hall
      by_cases huv : u.1 = v.1
      · exact Or.inl huv
      · right
        refine ⟨fun h => huv (congrArg Subtype.val h), fun w hwu hwv => ?_⟩
        have h := hall w.1 ((hV_mem w.1).mpr w.2)
        have hw1 : w.1 ≠ u.1 := fun hEq => hwu (Subtype.ext hEq)
        have hw2 : w.1 ≠ v.1 := fun hEq => hwv (Subtype.ext hEq)
        have hbeq : G.adjBool u.1 w.1 = G.adjBool v.1 w.1 := by tauto
        change G.toSimpleGraph.Adj u.1 w.1 ↔ G.toSimpleGraph.Adj v.1 w.1
        rw [← Graph.adjBool_eq_true_iff, ← Graph.adjBool_eq_true_iff, hbeq]
    · intro h w hwV
      have hw : w ∈ G.vertices := (hV_mem w).mp hwV
      rcases h with heq | ⟨_, hadj⟩
      · right; rw [heq]
      · by_cases hwu : w = u.1
        · left; left; exact hwu
        · by_cases hwv : w = v.1
          · left; right; exact hwv
          · right
            have hiff : G.toSimpleGraph.Adj u.1 w ↔ G.toSimpleGraph.Adj v.1 w :=
              hadj ⟨w, hw⟩ (fun hEq => hwu (congrArg Subtype.val hEq))
                (fun hEq => hwv (congrArg Subtype.val hEq))
            cases h1 : G.adjBool u.1 w <;> cases h2 : G.adjBool v.1 w
            · rfl
            · exfalso
              have := (Graph.adjBool_eq_true_iff G _ _).mpr
                (hiff.mpr ((Graph.adjBool_eq_true_iff G _ _).mp h2))
              rw [h1] at this; exact Bool.false_ne_true this
            · exfalso
              have := (Graph.adjBool_eq_true_iff G _ _).mpr
                (hiff.mp ((Graph.adjBool_eq_true_iff G _ _).mp h1))
              rw [h2] at this; exact Bool.false_ne_true this
            · rfl
  -- Map each representative index `i : Fin reps.length` to `repV i` and twin class `S i`.
  have hreps_nd : reps.Nodup := List.nodup_range.filter _
  have hreps_lt : ∀ i : Fin reps.length, reps[i.val] < V.length := fun i =>
    List.mem_range.mp (List.mem_of_mem_filter (List.getElem_mem i.isLt))
  let repV : Fin reps.length → {w // w ∈ G.vertices} := fun i =>
    ⟨V[reps[i.val]]'(hreps_lt i), (hV_mem _).mp (List.getElem_mem (hreps_lt i))⟩
  have hreps_pair_not_tw : ∀ i j : Fin reps.length, i ≠ j →
      ¬ (repV i = repV j ∨ G.induced.AreTwins (repV i) (repV j)) := by
    intro i j hij htw
    have hlt_or : reps[i.val] < reps[j.val] ∨ reps[j.val] < reps[i.val] :=
      Nat.lt_or_gt_of_ne fun hEq => hij (Fin.ext ((List.Nodup.getElem_inj_iff hreps_nd).mp hEq))
    rcases hlt_or with hlt | hlt
    · have hspec := (List.mem_filter.mp (List.getElem_mem j.isLt)).2
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
        List.mem_range] at hspec
      apply hspec
      refine ⟨reps[i.val], hlt, ?_⟩
      rw [List.getD_eq_getElem V 0 (hreps_lt i), List.getD_eq_getElem V 0 (hreps_lt j)]
      exact (htw_iff (repV i) (repV j)).mpr htw
    · have hspec := (List.mem_filter.mp (List.getElem_mem i.isLt)).2
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
        List.mem_range] at hspec
      apply hspec
      refine ⟨reps[j.val], hlt, ?_⟩
      rw [List.getD_eq_getElem V 0 (hreps_lt j), List.getD_eq_getElem V 0 (hreps_lt i)]
      exact (htw_iff (repV j) (repV i)).mpr
        (htw.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
  -- 1. `reps.length ≤ G.induced.neighborhoodDiversity`: every two distinct reps lie in different
  -- parts of any optimal twin partition.
  have hreps_le_nd : reps.length ≤ G.induced.neighborhoodDiversity := by
    obtain ⟨P, hP, _⟩ := G.induced.exists_isTwinPartition_neighborhoodDiversity
    let partOf : Fin reps.length → Fin G.induced.neighborhoodDiversity :=
      fun i => Classical.choose (hP.exists_unique_mem (repV i))
    have hinj : Function.Injective partOf := by
      intro i j heq
      by_contra hne
      have hi : repV i ∈ P (partOf i) := (Classical.choose_spec (hP.exists_unique_mem (repV i))).1
      have hj : repV j ∈ P (partOf j) := (Classical.choose_spec (hP.exists_unique_mem (repV j))).1
      rw [← heq] at hj
      exact hreps_pair_not_tw i j hne
        ((SimpleGraph.isTwinClass_iff_eq_or_areTwins.mp (hP.isTwinClass (partOf i))) hi hj)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective partOf hinj
  -- 2. Build the exact twin-class partition `S : Fin reps.length → Finset {w // w ∈ G.vertices}`.
  let S : Fin reps.length → Finset {w // w ∈ G.vertices} := fun i =>
    Finset.univ.filter fun v => repV i = v ∨ G.induced.AreTwins (repV i) v
  have hS_cov : ∀ v : {w // w ∈ G.vertices}, ∃ i : Fin reps.length, v ∈ S i := by
    intro v
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((hV_mem v.1).mpr v.2)
    have hex : ∃ k ≤ idx, (List.range V.length).getD k 0 < V.length ∧
        areTwinOrEqBool G V (V.getD k 0) v.1 = true := by
      refine ⟨idx, le_rfl, by rw [List.getD_eq_getElem _ _ (by simp [hidx])]; simp [hidx], ?_⟩
      rw [List.getD_eq_getElem V 0 hidx, hget]
      exact (htw_iff v v).mpr (Or.inl rfl)
    have hex_k : ∃ k, k < V.length ∧ areTwinOrEqBool G V (V.getD k 0) v.1 = true :=
      ⟨idx, hidx, by rw [List.getD_eq_getElem V 0 hidx, hget]; exact (htw_iff v v).mpr (Or.inl rfl)⟩
    let k0 := Nat.find hex_k
    have hk0_spec := Nat.find_spec hex_k
    have hk0_in_reps : k0 ∈ reps := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hk0_spec.1, ?_⟩
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range]
      rintro ⟨j, hj_lt, hj_tw⟩
      have hjV : j < V.length := lt_trans hj_lt hk0_spec.1
      let vj : {w // w ∈ G.vertices} := ⟨V[j], (hV_mem _).mp (List.getElem_mem hjV)⟩
      let vk : {w // w ∈ G.vertices} := ⟨V[k0], (hV_mem _).mp (List.getElem_mem hk0_spec.1)⟩
      rw [List.getD_eq_getElem V 0 hjV, List.getD_eq_getElem V 0 hk0_spec.1] at hj_tw
      have h1 := (htw_iff vj vk).mp hj_tw
      have h2 : vk = v ∨ G.induced.AreTwins vk v := by
        have h := hk0_spec.2
        rw [List.getD_eq_getElem V 0 hk0_spec.1] at h
        exact (htw_iff vk v).mp h
      have h3 := eq_or_areTwins_trans h1 h2
      have hmin := Nat.find_min hex_k hj_lt
      exact hmin ⟨hjV, by rw [List.getD_eq_getElem V 0 hjV]; exact (htw_iff vj v).mpr h3⟩
    obtain ⟨i, hi, hget_r⟩ := List.getElem_of_mem hk0_in_reps
    refine ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h := hk0_spec.2
    rw [List.getD_eq_getElem V 0 hk0_spec.1] at h
    have hrep_eq : (repV ⟨i, hi⟩).1 = V[k0]'(hk0_spec.1) := by
      dsimp only [repV]; simp [hget_r]
    rw [← hrep_eq] at h
    exact (htw_iff (repV ⟨i, hi⟩) v).mp h
  have hS_disj : Pairwise fun i j : Fin reps.length => Disjoint (S i) (S j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have h1 := (Finset.mem_filter.mp hvi).2
    have h2 := (Finset.mem_filter.mp hvj).2
    exact hreps_pair_not_tw i j hij
      (eq_or_areTwins_trans h1 (h2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)))
  have hS_tw : ∀ i : Fin reps.length, G.induced.IsTwinClass (S i : Set _) := fun i => by
    rw [SimpleGraph.isTwinClass_iff_eq_or_areTwins]
    intro u v hu hv
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hv).2
    exact eq_or_areTwins_trans (h1.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)) h2
  have hS_len : ∀ i : Fin reps.length, twinClassLen G V reps[i.val] = (S i).card := by
    intro i
    unfold twinClassLen
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hV_nd.filter _)]
    refine Finset.card_bij
      (fun u hu => ⟨u, (hV_mem u).mp (List.mem_of_mem_filter (List.mem_toFinset.mp hu))⟩)
      (fun u hu => by
        have h1 := List.mem_filter.mp (List.mem_toFinset.mp hu)
        rw [List.getD_eq_getElem V 0 (hreps_lt i)] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htw_iff (repV i) _).mp h1.2⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun v hv => ⟨v.1, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨(hV_mem v.1).mpr v.2, by
          rw [List.getD_eq_getElem V 0 (hreps_lt i)]
          exact (htw_iff (repV i) v).mpr (Finset.mem_filter.mp hv).2⟩), Subtype.eta v v.2⟩)
  have hcl_iff : ∀ i : Fin reps.length,
      isCliqueClassBool G V reps[i.val] = true ↔ G.induced.IsClique (S i : Set _) := by
    intro i
    simp only [isCliqueClassBool, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true, hS_len i, List.getD_eq_getElem V 0 (hreps_lt i)]
    constructor
    · rintro (hle1 | ⟨u, huV, htw, hadj⟩)
      · intro a ha b hb hne
        exfalso
        have h2 : 2 ≤ (S i).card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hne⟩
        omega
      · rcases (hS_tw i).isClique_or_isIndepSet with hcl | hind
        · exact hcl
        · exfalso
          let u' : {w // w ∈ G.vertices} := ⟨u, (hV_mem u).mp huV⟩
          have huS : u' ∈ S i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htw_iff (repV i) u').mp htw⟩
          have hrS : repV i ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
          have hadj' : G.induced.Adj (repV i) u' := (Graph.adjBool_eq_true_iff G _ _).mp hadj
          exact hind hrS huS hadj'.ne hadj'
    · intro hcl
      by_cases hle1 : (S i).card ≤ 1
      · exact Or.inl hle1
      · right
        have hgt1 : 1 < (S i).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
        have hrS : repV i ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        have hex_ne : ∃ u ∈ S i, u ≠ repV i := by
          by_cases h1 : a = repV i
          · exact ⟨b, hb, fun h => hab (h1.trans h.symm)⟩
          · exact ⟨a, ha, h1⟩
        obtain ⟨u, huS, hne⟩ := hex_ne
        exact ⟨u.1, (hV_mem u.1).mpr u.2,
          (htw_iff (repV i) u).mpr (Finset.mem_filter.mp huS).2,
          (Graph.adjBool_eq_true_iff G _ _).mpr (hcl hrS huS hne.symm)⟩
  let ltPart (i j : Fin reps.length) : Prop :=
    (S i).card < (S j).card ∨ ((S i).card = (S j).card ∧ reps[i.val] < reps[j.val])
  let isIndepPartner (i j : Fin reps.length) : Prop :=
    ¬ G.induced.IsClique (S j : Set _) ∧ i ≠ j ∧
      (∀ u ∈ S i, ∀ v ∈ S j, G.induced.Adj u v) ∧ ltPart i j
  have hinc_iff : ∀ i : Fin reps.length,
      inNdCoverRep G V reps reps[i.val] = true ↔
        G.induced.IsClique (S i : Set _) ∨ ∃ j : Fin reps.length, isIndepPartner i j := by
    intro i
    unfold inNdCoverRep
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, decide_eq_true_eq, hcl_iff i]
    constructor
    · rintro (hcl | ⟨r2, hr2_mem, ⟨⟨⟨hnc2, hne⟩, hadj⟩, hlt⟩⟩)
      · exact Or.inl hcl
      · right
        obtain ⟨j, hj, hget_r2⟩ := List.getElem_of_mem hr2_mem
        refine ⟨⟨j, hj⟩, ?_, ?_, ?_, ?_⟩
        · rw [← hcl_iff ⟨j, hj⟩, hget_r2]; exact hnc2
        · intro hEq; subst hEq; exact hne hget_r2
        · have hadj_rep : G.induced.Adj (repV i) (repV ⟨j, hj⟩) := by
            rw [List.getD_eq_getElem V 0 (hreps_lt i)] at hadj
            have hgr2 : V.getD r2 0 = (repV ⟨j, hj⟩).1 := by
              rw [← hget_r2, List.getD_eq_getElem V 0 (hreps_lt ⟨j, hj⟩)]
            rw [hgr2] at hadj
            exact (Graph.adjBool_eq_true_iff G _ _).mp hadj
          have hne_ij : i ≠ ⟨j, hj⟩ := fun h => hne (by rw [← hget_r2, h])
          rcases (hS_tw i).adj_between_disjoint (hS_tw ⟨j, hj⟩)
              (Finset.disjoint_coe.mpr (hS_disj hne_ij)) with hall | hno
          · exact fun u hu v hv => hall hu hv
          · exfalso
            exact hno (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩) hadj_rep
        · dsimp only [ltPart]
          rw [← hget_r2, hS_len i, hS_len ⟨j, hj⟩] at hlt
          exact hlt
    · rintro (hcl | ⟨j, hncj, hij, hall, hlt⟩)
      · exact Or.inl hcl
      · right
        refine ⟨reps[j.val], List.getElem_mem j.isLt, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
        · rw [hcl_iff j]; exact hncj
        · intro hEq; exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hreps_nd).mp hEq))
        · rw [List.getD_eq_getElem V 0 (hreps_lt i), List.getD_eq_getElem V 0 (hreps_lt j)]
          exact (Graph.adjBool_eq_true_iff G _ _).mpr
            (hall (repV i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
              (repV j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩))
        · rw [hS_len i, hS_len j]; exact hlt
  have hmemC_iff : ∀ i : Fin reps.length, ∀ v ∈ S i,
      v.1 ∈ C ↔ inNdCoverRep G V reps reps[i.val] = true := by
    intro i v hvS
    simp only [C, ndCover, List.mem_filter, Graph.mem_distinctVertices, v.2, true_and,
      List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨r, hr_mem, hinc, htw⟩
      obtain ⟨j, hj, hget_r⟩ := List.getElem_of_mem hr_mem
      rw [← hget_r, List.getD_eq_getElem V 0 (hreps_lt ⟨j, hj⟩)] at htw
      have hvSj : v ∈ S ⟨j, hj⟩ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htw_iff (repV ⟨j, hj⟩) v).mp htw⟩
      have hij : i = ⟨j, hj⟩ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hS_disj hne) hvS hvSj
      subst hij; rwa [hget_r]
    · intro hinc
      refine ⟨reps[i.val], List.getElem_mem i.isLt, hinc, ?_⟩
      rw [List.getD_eq_getElem V 0 (hreps_lt i)]
      exact (htw_iff (repV i) v).mpr (Finset.mem_filter.mp hvS).2
  -- 3. `C` is a vertex cover of `G.induced`.
  have hC_vc : ∀ u v : {w // w ∈ G.vertices}, G.induced.Adj u v → u.1 ∈ C ∨ v.1 ∈ C := by
    intro u v hadj
    obtain ⟨i, huS⟩ := hS_cov u
    obtain ⟨j, hvS⟩ := hS_cov v
    rw [hmemC_iff i u huS, hmemC_iff j v hvS, hinc_iff i, hinc_iff j]
    by_cases hij : i = j
    · subst hij
      left; left
      rcases (hS_tw i).isClique_or_isIndepSet with hcl | hind
      · exact hcl
      · exact absurd hadj (hind huS hvS hadj.ne)
    · by_cases hci : G.induced.IsClique (S i : Set _)
      · exact Or.inl (Or.inl hci)
      · by_cases hcj : G.induced.IsClique (S j : Set _)
        · exact Or.inr (Or.inl hcj)
        · have hall : ∀ a ∈ S i, ∀ b ∈ S j, G.induced.Adj a b := by
            rcases (hS_tw i).adj_between_disjoint (hS_tw j)
                (Finset.disjoint_coe.mpr (hS_disj hij)) with h | h
            · exact fun a ha b hb => h ha hb
            · exact absurd hadj (h huS hvS)
          rcases lt_trichotomy (S i).card (S j).card with h | h | h
          · exact Or.inl (Or.inr ⟨j, hcj, hij, hall, Or.inl h⟩)
          · have hne_r : reps[i.val] ≠ reps[j.val] := fun hEq =>
              hij (Fin.ext ((List.Nodup.getElem_inj_iff hreps_nd).mp hEq))
            rcases Nat.lt_or_gt_of_ne hne_r with hlt | hlt
            · exact Or.inl (Or.inr ⟨j, hcj, hij, hall, Or.inr ⟨h, hlt⟩⟩)
            · exact Or.inr (Or.inr ⟨i, hci, Ne.symm hij,
                fun a ha b hb => (hall b hb a ha).symm, Or.inr ⟨h.symm, hlt⟩⟩)
          · exact Or.inr (Or.inr ⟨i, hci, Ne.symm hij,
              fun a ha b hb => (hall b hb a ha).symm, Or.inl h⟩)
  -- 4. Distinct types outside `C2` in `G2` are bounded by `reps.length`.
  have htypes_le :
      let V2S : Set {w // w ∈ G.vertices} := (twoCoreVerts G.induced : Set _)
      let G2 := G.induced.induce V2S
      let C2 : Finset V2S := Finset.univ.filter fun v => v.1.1 ∈ C
      ((Finset.univ \ C2).image (vcType G2 C2)).card ≤ reps.length := by
    intro V2S G2 C2
    let partOf : V2S → Fin reps.length :=
      fun v => Classical.choose (hS_cov v.1)
    have hpart_mem : ∀ v, v.1 ∈ S (partOf v) := fun v => Classical.choose_spec (hS_cov v.1)
    have hsame_type : ∀ {u v : V2S},
        u ∉ C2 → v ∉ C2 → partOf u = partOf v → vcType G2 C2 u = vcType G2 C2 v := by
      intro u v huC hvC heq
      by_cases huv : u = v
      · subst huv; rfl
      · ext c
        simp only [mem_vcType_iff]
        constructor <;> rintro ⟨hcC, hadj⟩
        · refine ⟨hcC, ?_⟩
          have hne_cu : c.1 ≠ u.1 := fun h => huC (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h ▸ (Finset.mem_filter.mp hcC).2⟩)
          have hne_cv : c.1 ≠ v.1 := fun h => hvC (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h ▸ (Finset.mem_filter.mp hcC).2⟩)
          have htw := (SimpleGraph.isTwinClass_iff.mp (hS_tw (partOf u)))
            (hpart_mem u) (heq ▸ hpart_mem v) (fun h => huv (Subtype.ext h))
          exact (htw.adj_iff hne_cu hne_cv).mp hadj
        · refine ⟨hcC, ?_⟩
          have hne_cu : c.1 ≠ u.1 := fun h => huC (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h ▸ (Finset.mem_filter.mp hcC).2⟩)
          have hne_cv : c.1 ≠ v.1 := fun h => hvC (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h ▸ (Finset.mem_filter.mp hcC).2⟩)
          have htw := (SimpleGraph.isTwinClass_iff.mp (hS_tw (partOf u)))
            (hpart_mem u) (heq ▸ hpart_mem v) (fun h => huv (Subtype.ext h))
          exact (htw.adj_iff hne_cu hne_cv).mpr hadj
    let usedParts : Finset (Fin reps.length) := (Finset.univ \ C2).image partOf
    let typeOfPart : Fin reps.length → Finset V2S := fun i =>
      if h : ∃ v ∈ Finset.univ \ C2, partOf v = i then vcType G2 C2 (Classical.choose h) else ∅
    have hsub : (Finset.univ \ C2).image (vcType G2 C2) ⊆ usedParts.image typeOfPart := by
      intro T hT
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hT
      have hex : ∃ w ∈ Finset.univ \ C2, partOf w = partOf v := ⟨v, hv, rfl⟩
      refine Finset.mem_image.mpr ⟨partOf v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, ?_⟩
      simp only [typeOfPart, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      exact hsame_type (Finset.mem_sdiff.mp hspec.1).2 (Finset.mem_sdiff.mp hv).2 hspec.2
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (by simpa [Fintype.card_fin] using Finset.card_le_univ usedParts))
  -- 5. If `inst ∈ BRAC`, `C.length ≤ 5 * reps.length + inst.b`.
  have hC_bound : inst ∈ BRAC → C.length ≤ 5 * reps.length + inst.b := by
    intro hmem
    rw [mem_BRAC_iff] at hmem
    obtain ⟨D, hDbrac⟩ := (hasBRACDrawing_iff _ _ _).mp hmem
    let coverParts : Finset (Fin reps.length) :=
      Finset.univ.filter fun i => inNdCoverRep G V reps reps[i.val] = true
    have hC_card_eq : C.length = (coverParts.biUnion S).card := by
      have hC_nd : C.Nodup := G.nodup_distinctVertices.filter _
      rw [← List.toFinset_card_of_nodup hC_nd]
      refine Finset.card_bij
        (fun u hu => ⟨u, (hV_mem u).mp (List.mem_of_mem_filter (List.mem_toFinset.mp hu))⟩)
        (fun u hu => by
          let u' : {w // w ∈ G.vertices} :=
            ⟨u, (hV_mem u).mp (List.mem_of_mem_filter (List.mem_toFinset.mp hu))⟩
          obtain ⟨i, hiS⟩ := hS_cov u'
          have hinc := (hmemC_iff i u' hiS).mp (List.mem_toFinset.mp hu)
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, hiS⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun v hv => by
          obtain ⟨i, hiC, hvS⟩ := Finset.mem_biUnion.mp hv
          have hinc := (Finset.mem_filter.mp hiC).2
          exact ⟨v.1, List.mem_toFinset.mpr ((hmemC_iff i v hvS).mpr hinc), Subtype.eta v v.2⟩)
    let B : Fin reps.length → Finset G.induced.edgeSet := fun i =>
      if G.induced.IsClique (S i : Set _) then bentEdgesIn D (S i)
      else if h : ∃ j : Fin reps.length, isIndepPartner i j then
        bentEdgesBetween D (S i) (S (Classical.choose h))
      else ∅
    have hB_sub : ∀ i, B i ⊆ bentEdgeFinset D := fun i => by
      dsimp only [B]; split_ifs
      · exact fun e he => ((mem_bentEdgesIn_iff D _ e).mp he).1
      · exact fun e he => ((mem_bentEdgesBetween_iff D _ _ e).mp he).1
      · exact Finset.empty_subset _
    have hB_disj : Pairwise fun i j : Fin reps.length => Disjoint (B i) (B j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro e hei hej
      have hmem_of_in : ∀ k, ∀ v ∈ e.1, e ∈ bentEdgesIn D (S k) → v ∈ S k := fun k v hv he =>
        ((mem_bentEdgesIn_iff D (S k) e).mp he).2 v hv
      have hdisj_in_other : ∀ k₁ k₂, k₁ ≠ k₂ → e ∈ bentEdgesIn D (S k₁) →
          (∀ h : ∃ l, isIndepPartner k₂ l,
            e ∉ bentEdgesBetween D (S k₂) (S (Classical.choose h))) ∧
          e ∉ bentEdgesIn D (S k₂) := by
        intro k₁ k₂ hne he1
        refine ⟨fun h he2 => ?_, fun he2 => ?_⟩
        · obtain ⟨_, ⟨a, ha, hae⟩, _⟩ := (mem_bentEdgesBetween_iff D _ _ e).mp he2
          exact Finset.disjoint_left.mp (hS_disj hne) (hmem_of_in k₁ a hae he1) ha
        · rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ a c =>
          exact Finset.disjoint_left.mp (hS_disj hne)
            (hmem_of_in k₁ a (Sym2.mem_mk_left a c) he1)
            (hmem_of_in k₂ a (Sym2.mem_mk_left a c) he2)
      dsimp only [B] at hei hej
      split_ifs at hei with hci hi_ex
      · split_ifs at hej with hcj hj_ex
        · exact (hdisj_in_other i j hij hei).2 hej
        · exact (hdisj_in_other i j hij hei).1 hj_ex hej
        · exact Finset.notMem_empty e hej
      · split_ifs at hej with hcj hj_ex
        · exact (hdisj_in_other j i (Ne.symm hij) hej).1 hi_ex hei
        · obtain ⟨_, ⟨a₁, ha₁, ha₁e⟩, ⟨b₁, hb₁, hb₁e⟩⟩ := (mem_bentEdgesBetween_iff D _ _ e).mp hei
          obtain ⟨_, ⟨a₂, ha₂, ha₂e⟩, ⟨b₂, hb₂, hb₂e⟩⟩ := (mem_bentEdgesBetween_iff D _ _ e).mp hej
          have hspec_i := Classical.choose_spec hi_ex
          have hspec_j := Classical.choose_spec hj_ex
          have hne_a12 : a₁ ≠ a₂ := fun h =>
            Finset.disjoint_left.mp (hS_disj hij) ha₁ (h ▸ ha₂)
          have hpair : s(a₁, b₁) = e.1 ∧ s(a₂, b₂) = e.1 := by
            have hne1 : a₁ ≠ b₁ := fun h =>
              Finset.disjoint_left.mp (hS_disj hspec_i.2.1) ha₁ (h ▸ hb₁)
            have hne2 : a₂ ≠ b₂ := fun h =>
              Finset.disjoint_left.mp (hS_disj hspec_j.2.1) ha₂ (h ▸ hb₂)
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with | _ x y =>
            constructor
            · rcases Sym2.mem_iff.mp ha₁e with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hb₁e with rfl | rfl
              · exact (hne1 rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (hne1 rfl).elim
            · rcases Sym2.mem_iff.mp ha₂e with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hb₂e with rfl | rfl
              · exact (hne2 rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (hne2 rfl).elim
          rcases Sym2.eq_iff.mp (hpair.1.trans hpair.2.symm) with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hne_a12 h1
          · have hj_eq : Classical.choose hi_ex = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (hS_disj hne) hb₁ (h2 ▸ ha₂)
            have hi_eq : Classical.choose hj_ex = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (hS_disj hne) hb₂ (h1 ▸ ha₁)
            have hlt1 := hj_eq ▸ hspec_i.2.2.2
            have hlt2 := hi_eq ▸ hspec_j.2.2.2
            rcases hlt1 with hlt1 | ⟨he1, hl1⟩ <;> rcases hlt2 with hlt2 | ⟨he2, hl2⟩ <;> omega
        · exact Finset.notMem_empty e hej
      · exact Finset.notMem_empty e hei
    have hpart_le : ∀ i ∈ coverParts, (S i).card ≤ 5 + (B i).card := by
      intro i hi
      have hic := (hinc_iff i).mp (Finset.mem_filter.mp hi).2
      dsimp only [B]
      by_cases hci : G.induced.IsClique (S i : Set _)
      · simp only [hci, ↓reduceIte]
        exact card_clique_le_five_add_bent hDbrac.rac (S i) hci
      · simp only [hci, ↓reduceIte]
        have hi_ex : ∃ j : Fin reps.length, isIndepPartner i j := hic.resolve_left hci
        simp only [hi_ex, ↓reduceDIte]
        set j := Classical.choose hi_ex
        have hspec : isIndepPartner i j := Classical.choose_spec hi_ex
        by_cases hle3 : (S i).card ≤ 3
        · omega
        · have hcard_le : (S i).card ≤ (S j).card := by
            rcases hspec.2.2.2 with h | ⟨h, _⟩ <;> omega
          have hbip := card_bipartite_le_of_complete_bipartite hDbrac.rac (hS_disj hspec.2.1.symm)
            (fun a ha b hb => (hspec.2.2.1 b hb a ha).symm) (by omega : 3 ≤ (S j).card)
          have hsym : bentEdgesBetween D (S j) (S i) = bentEdgesBetween D (S i) (S j) := by
            ext e
            rw [mem_bentEdgesBetween_iff, mem_bentEdgesBetween_iff]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
          rw [hsym] at hbip
          have hmax : max 2 (7 - (S j).card) ≤ 3 := by omega
          omega
    rw [hC_card_eq]
    calc (coverParts.biUnion S).card
        ≤ ∑ i ∈ coverParts, (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ coverParts, (5 + (B i).card) := Finset.sum_le_sum hpart_le
      _ = 5 * coverParts.card + ∑ i ∈ coverParts, (B i).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 5 * reps.length + (coverParts.biUnion B).card := by
          rw [Finset.card_biUnion (fun i _ j _ hij => hB_disj hij)]
          exact Nat.add_le_add_right
            (Nat.mul_le_mul_left 5
              (by simpa [Fintype.card_fin] using Finset.card_le_univ coverParts)) _
      _ ≤ 5 * reps.length + (bentEdgeFinset D).card :=
          Nat.add_le_add_left
            (Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => hB_sub i)) _
      _ ≤ 5 * reps.length + D.totalBends :=
          Nat.add_le_add_left (card_bentEdgeFinset_le_totalBends D) _
      _ ≤ 5 * reps.length + inst.b := Nat.add_le_add_left hDbrac.total_le _
  exact ⟨hreps_le_nd, hC_vc, htypes_le, hC_bound⟩

/-- Exact `BRAC` equivalence for `ndKernel`. -/
theorem ndKernel_mem_iff (inst : BRACInstance) : ndKernel inst ∈ BRAC ↔ inst ∈ BRAC := by
  set G := inst.graph
  set V := G.distinctVertices
  set reps := twinReps G V
  set C := ndCover G
  have hspec := ndCover_spec inst
  have hC_le_V : C.length ≤ V.length := List.length_filter_le _ _
  have htrim := vcTrimInstance_spec inst C hspec.2.1
  unfold ndKernel
  change (if decide (5 * reps.length + min (V.length + 1) inst.b < C.length) then noInstanceBRAC
    else vcTrimInstance inst C) ∈ BRAC ↔ inst ∈ BRAC
  split_ifs with hbig
  · have hlt : 5 * reps.length + min (V.length + 1) inst.b < C.length := of_decide_eq_true hbig
    have hb_eq : min (V.length + 1) inst.b = inst.b := Nat.min_eq_right (by omega)
    rw [hb_eq] at hlt
    exact iff_of_false not_mem_BRAC_noInstanceBRAC fun hmem => by
      have hbd : C.length ≤ 5 * reps.length + inst.b := hspec.2.2.2 hmem
      omega
  · exact htrim.1

private theorem nd_size_arith (d b c t3 t2 : ℕ) (hc : c ≤ 5 * d + b) (ht : t3 + t2 ≤ d) :
    c + t3 * (4 + b) + t2 * (4 * c + 10 + 5 * b) ≤ 25 * (d + 1) ^ 2 + 10 * b * (d + 1) := by
  have h1 : t3 * (4 + b) ≤ t3 * (4 * c + 10 + 5 * b) := Nat.mul_le_mul_left t3 (by omega)
  have h2 : (t3 + t2) * (4 * c + 10 + 5 * b) ≤ d * (4 * (5 * d + b) + 10 + 5 * b) :=
    Nat.mul_le_mul ht (by omega)
  nlinarith

/-- Explicit polynomial vertex, edge, and encoding bounds for `ndKernel`. -/
private theorem ndKernel_bounds (inst : BRACInstance) :
    let d := inst.graph.induced.neighborhoodDiversity
    let b := inst.b
    let Nmax := 25 * (d + 1) ^ 2 + 10 * b * (d + 1)
    let Emax := max 15 ((5 * d + b) * Nmax)
    Fintype.card {v // v ∈ (ndKernel inst).graph.vertices} ≤ Nmax ∧
    numEdges (ndKernel inst) ≤ Emax ∧
    (encBRAC (ndKernel inst)).length ≤ 100 * (Nmax + Emax + 1) ^ 2 + 2000 := by
  classical
  set G := inst.graph
  set V := G.distinctVertices
  set reps := twinReps G V
  set C := ndCover G
  set d := G.induced.neighborhoodDiversity
  set b := inst.b
  have hspec := ndCover_spec inst
  have hreps_le : reps.length ≤ d := hspec.1
  have htrim := vcTrimInstance_spec inst C hspec.2.1
  have hC_le_V : C.length ≤ V.length := List.length_filter_le _ _
  have hno_bounds :
      Fintype.card {v // v ∈ noInstanceBRAC.graph.vertices} ≤ 25 * (d + 1) ^ 2 + 10 * b * (d + 1) ∧
      numEdges noInstanceBRAC ≤ max 15 ((5 * d + b) * (25 * (d + 1) ^ 2 + 10 * b * (d + 1))) ∧
      (encBRAC noInstanceBRAC).length ≤
        100 * (25 * (d + 1) ^ 2 + 10 * b * (d + 1) +
          max 15 ((5 * d + b) * (25 * (d + 1) ^ 2 + 10 * b * (d + 1))) + 1) ^ 2 + 2000 := by
    refine ⟨?_, ?_, length_encBRAC_noInstanceBRAC_le.trans (Nat.le_add_left _ _)⟩
    · rw [noInstanceBRAC_card_vertices]; nlinarith
    · rw [numEdges_noInstanceBRAC]; exact le_max_left _ _
  by_cases hbig : 5 * reps.length + min (V.length + 1) inst.b < C.length
  · have hK : ndKernel inst = noInstanceBRAC := by
      unfold ndKernel
      change (if decide (5 * reps.length + min (V.length + 1) inst.b < C.length) then noInstanceBRAC
        else vcTrimInstance inst C) = noInstanceBRAC
      simp [hbig]
    rw [hK]; exact hno_bounds
  · have hC_le : C.length ≤ 5 * d + b := by
      rcases le_total (V.length + 1) b with hle | hle
      · omega
      · rw [Nat.min_eq_right hle] at hbig; omega
    have hK_trim : ndKernel inst = vcTrimInstance inst C := by
      unfold ndKernel
      change (if decide (5 * reps.length + min (V.length + 1) inst.b < C.length) then noInstanceBRAC
        else vcTrimInstance inst C) = vcTrimInstance inst C
      simp [hbig]
    rw [hK_trim]
    by_cases hover : vcTrimOverflow inst C = true
    · rw [htrim.2.1 hover]; exact hno_bounds
    · have hnot : vcTrimOverflow inst C = false := Bool.eq_false_iff.mpr hover
      obtain ⟨hN_raw, hE_raw, hlen_raw⟩ := htrim.2.2 hnot
      let V2S : Set {w // w ∈ G.vertices} := (twoCoreVerts G.induced : Set _)
      set G2 := G.induced.induce V2S
      set C2 : Finset V2S := Finset.univ.filter fun v => v.1.1 ∈ C
      set T_used := (Finset.univ \ C2).image (vcType G2 C2)
      set N := (vcTrimKeptVerts inst C).length
      have hC2_le : C2.card ≤ 5 * d + b := by
        have hC_nd : C.Nodup := G.nodup_distinctVertices.filter _
        have hsub : C2.image (fun v : V2S => v.1.1) ⊆ C.toFinset :=
          fun x hx => by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
        have hinj : Function.Injective (fun v : V2S => v.1.1) := fun a b h =>
          Subtype.ext (Subtype.ext h)
        rw [← Finset.card_image_of_injective C2 hinj]
        exact (Finset.card_le_card hsub).trans ((List.toFinset_card_of_nodup hC_nd).le.trans hC_le)
      have hT_le : T_used.card ≤ d := hspec.2.2.1.trans hreps_le
      have hdisj_T : Disjoint (T_used.filter fun S => 3 ≤ S.card)
          (T_used.filter fun S => S.card = 2) :=
        Finset.disjoint_left.mpr fun S h1 h2 => by
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2; omega
      have hsum_T : (T_used.filter fun S => 3 ≤ S.card).card +
          (T_used.filter fun S => S.card = 2).card ≤ d := by
        rw [← Finset.card_union_of_disjoint hdisj_T]
        exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))).trans hT_le
      have hN_le : N ≤ 25 * (d + 1) ^ 2 + 10 * b * (d + 1) :=
        hN_raw.trans (nd_size_arith d b C2.card _ _ hC2_le hsum_T)
      have hE_le : numEdges (vcTrimInstance inst C) ≤
          (5 * d + b) * (25 * (d + 1) ^ 2 + 10 * b * (d + 1)) :=
        hE_raw.trans (Nat.mul_le_mul hC2_le hN_le)
      have hK_eq : vcTrimInstance inst C = rebuildKernelInstance inst (vcTrimKeptVerts inst C) :=
        vcTrimInstance_of_overflow_false hnot
      have hcard_V : Fintype.card {v // v ∈ (vcTrimInstance inst C).graph.vertices} = N := by
        rw [hK_eq]
        exact rebuildKernelInstance_card_vertices inst _
      refine ⟨hcard_V.le.trans hN_le, hE_le.trans (le_max_right _ _), ?_⟩
      have hCN : C2.card * N ≤ max 15 ((5 * d + b) * (25 * (d + 1) ^ 2 + 10 * b * (d + 1))) :=
        (Nat.mul_le_mul hC2_le hN_le).trans (le_max_right _ _)
      exact hlen_raw.trans ((Nat.mul_le_mul_left 100
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add hN_le hCN) 1) 2)).trans
        (Nat.le_add_right _ _))

/-- Edge count bound for `ndKernel`. -/
theorem numEdges_ndKernel_le (inst : BRACInstance) :
    let d := inst.graph.induced.neighborhoodDiversity
    let b := inst.b
    numEdges (ndKernel inst) ≤ max 15 ((5 * d + b) * (25 * (d + 1) ^ 2 + 10 * b * (d + 1))) :=
  (ndKernel_bounds inst).2.1

/-- Explicit polynomial kernel-size bound `g(k)` for `ndKernel` parameterized by `ndBendParam`. -/
@[expose] def ndKernelSizeBound (k : ℕ) : ℕ :=
  let Nmax := 25 * (k + 1) ^ 2 + 10 * k * (k + 1)
  let Emax := max 15 ((6 * k) * Nmax)
  100 * (Nmax + Emax + 1) ^ 2 + 2000

/-- `ndKernel` is a polynomial-time kernelization of `BRAC` parameterized by `nd(G) + b`. -/
theorem ndKernel_isKernelization :
    IsKernelization encBRAC ndBendParam BRAC ndKernel ndKernelSizeBound where
  polyTime := ndKernel_polyTime
  mem_iff := ndKernel_mem_iff
  length_le := fun inst => by
    have hb := (ndKernel_bounds inst).2.2
    set k := ndBendParam inst
    have hd : inst.graph.induced.neighborhoodDiversity ≤ k := Nat.le_add_right _ _
    have hbi : inst.b ≤ k := Nat.le_add_left _ _
    have hN_mono : 25 * (inst.graph.induced.neighborhoodDiversity + 1) ^ 2 +
          10 * inst.b * (inst.graph.induced.neighborhoodDiversity + 1) ≤
        25 * (k + 1) ^ 2 + 10 * k * (k + 1) := by nlinarith
    have hE_mono :
        max 15 ((5 * inst.graph.induced.neighborhoodDiversity + inst.b) *
          (25 * (inst.graph.induced.neighborhoodDiversity + 1) ^ 2 +
            10 * inst.b * (inst.graph.induced.neighborhoodDiversity + 1))) ≤
        max 15 (6 * k * (25 * (k + 1) ^ 2 + 10 * k * (k + 1))) :=
      max_le_max_left 15 (Nat.mul_le_mul (by omega) hN_mono)
    unfold ndKernelSizeBound
    exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 100
      (Nat.pow_le_pow_left (by omega) 2)) 2000)
  parameter_le := fun inst => by
    have hV := (ndKernel_bounds inst).1
    have hE := (ndKernel_bounds inst).2.1
    have hnd_le : (ndKernel inst).graph.induced.neighborhoodDiversity ≤
        Fintype.card {v // v ∈ (ndKernel inst).graph.vertices} :=
      SimpleGraph.neighborhoodDiversity_le_card _
    have hb_le : (ndKernel inst).b ≤ 3 * numEdges (ndKernel inst) := by
      unfold ndKernel
      dsimp only
      split_ifs
      · rw [noInstanceBRAC_b]; exact Nat.zero_le _
      · exact vcTrimInstance_b_le inst (ndCover inst.graph)
    set k := ndBendParam inst
    have hd : inst.graph.induced.neighborhoodDiversity ≤ k := Nat.le_add_right _ _
    have hbi : inst.b ≤ k := Nat.le_add_left _ _
    have hN_mono : 25 * (inst.graph.induced.neighborhoodDiversity + 1) ^ 2 +
          10 * inst.b * (inst.graph.induced.neighborhoodDiversity + 1) ≤
        25 * (k + 1) ^ 2 + 10 * k * (k + 1) := by nlinarith
    have hE_mono :
        max 15 ((5 * inst.graph.induced.neighborhoodDiversity + inst.b) *
          (25 * (inst.graph.induced.neighborhoodDiversity + 1) ^ 2 +
            10 * inst.b * (inst.graph.induced.neighborhoodDiversity + 1))) ≤
        max 15 (6 * k * (25 * (k + 1) ^ 2 + 10 * k * (k + 1))) :=
      max_le_max_left 15 (Nat.mul_le_mul (by omega) hN_mono)
    rw [ndBendParam_eq]
    unfold ndKernelSizeBound
    dsimp only
    set Nmax := 25 * (k + 1) ^ 2 + 10 * k * (k + 1)
    set Emax := max 15 (6 * k * Nmax)
    have hsq : Nmax + 3 * Emax ≤ 100 * (Nmax + Emax + 1) ^ 2 + 2000 := by nlinarith
    omega

/-- `BRAC` admits a kernel parameterized by `nd(G) + b`. -/
theorem brac_hasKernel_nd : HasKernel encBRAC ndBendParam BRAC :=
  ⟨ndKernel, ndKernelSizeBound, ndKernel_isKernelization⟩

/-- `BRAC` belongs to `FPT` parameterized by `nd(G) + b`. -/
theorem brac_mem_FPT_nd : BRAC ∈ FPT encBRAC ndBendParam := by
  obtain ⟨_, hDTIME⟩ := brac_mem_DTIME
  exact brac_hasKernel_nd.mem_FPT hDTIME

private theorem decidableInTimeO_of_bracKernel_nd {k : BRACInstance → BRACInstance}
    (hk_pt : ComputableInPolyTime k encBRAC encBRAC)
    (hk_iff : ∀ inst, k inst ∈ BRAC ↔ inst ∈ BRAC) :
    ∃ C₀ d : ℕ, 1 ≤ C₀ ∧
      DecidableInTimeO BRAC encBRAC fun inst =>
        (2 : ℝ) ^ (C₀ * bracPadExp (k inst)) + ((encBRAC inst).length + 1 : ℝ) ^ d :=
  decidableInTimeO_of_polyTime_with_expPad
    (decideBRACPadded_computableInPolyTime.comp
      ((hk_pt.comp (ComputableInPolyTime.fst encBRAC encBits)).prod
        (ComputableInPolyTime.snd encBRAC encBits)))
    (bracPadExp_polyTime hk_pt) fun inst => by
      dsimp only [Function.comp_apply]
      rw [← hk_iff inst]
      exact (decideBRACPadded_eq_true_iff (k inst)
        (expPad (bracPadExp (k inst))) (by rw [expPad_length])).symm

private theorem nd_exp_bound (nd b m C₀ : ℕ)
    (hm : m ≤ max 15 ((5 * nd + b) * (25 * (nd + 1) ^ 2 + 10 * b * (nd + 1)))) :
    C₀ * (1020 * (max 1 m) ^ 2 + 10) ≤
      (b + 2) ^ ((30 + Nat.size (1030 * C₀)) * (nd + 1)) := by
  set C := 30 + Nat.size (1030 * C₀)
  set B := b + 2
  have hB2 : 2 ≤ B := by omega
  have hnd1 : 1 ≤ nd + 1 := Nat.succ_pos _
  have hd_pow : nd + 1 ≤ B ^ (nd + 1) :=
    (Nat.lt_two_pow_self (n := nd + 1)).le.trans (Nat.pow_le_pow_left hB2 _)
  have hE_poly : max 1 m ≤ 200 * B ^ 2 * (nd + 1) ^ 3 := by
    have h1 : 1 ≤ 200 * B ^ 2 * (nd + 1) ^ 3 := by
      have : 1 ≤ B ^ 2 := by nlinarith
      have : 1 ≤ (nd + 1) ^ 3 := Nat.one_le_pow 3 _ hnd1
      nlinarith
    have h15 : 15 ≤ 200 * B ^ 2 * (nd + 1) ^ 3 := by
      have : 4 ≤ B ^ 2 := by nlinarith
      have : 1 ≤ (nd + 1) ^ 3 := Nat.one_le_pow 3 _ hnd1
      nlinarith
    have hmain : (5 * nd + b) * (25 * (nd + 1) ^ 2 + 10 * b * (nd + 1)) ≤
        200 * B ^ 2 * (nd + 1) ^ 3 := by
      have ha : 5 * nd + b ≤ 5 * B * (nd + 1) := by dsimp only [B]; nlinarith
      have hnd_sq : nd + 1 ≤ (nd + 1) ^ 2 := by nlinarith
      have hb_sq : b * (nd + 1) ≤ b * (nd + 1) ^ 2 := Nat.mul_le_mul_left b hnd_sq
      have hb : 25 * (nd + 1) ^ 2 + 10 * b * (nd + 1) ≤ 35 * B * (nd + 1) ^ 2 := by
        dsimp only [B]; nlinarith
      calc (5 * nd + b) * (25 * (nd + 1) ^ 2 + 10 * b * (nd + 1))
          ≤ (5 * B * (nd + 1)) * (35 * B * (nd + 1) ^ 2) := Nat.mul_le_mul ha hb
        _ = 175 * B ^ 2 * (nd + 1) ^ 3 := by ring
        _ ≤ 200 * B ^ 2 * (nd + 1) ^ 3 := by nlinarith
    exact max_le h1 (hm.trans (max_le h15 hmain))
  have hE_pow : max 1 m ≤ B ^ (10 + 3 * (nd + 1)) := by
    have h200 : 200 ≤ B ^ 8 := (by decide : 200 ≤ 2 ^ 8).trans (Nat.pow_le_pow_left hB2 8)
    have hd3 : (nd + 1) ^ 3 ≤ B ^ (3 * (nd + 1)) := by
      calc (nd + 1) ^ 3 ≤ (B ^ (nd + 1)) ^ 3 := Nat.pow_le_pow_left hd_pow 3
        _ = B ^ (3 * (nd + 1)) := by rw [← pow_mul]; congr 1; ring
    calc max 1 m
        ≤ 200 * B ^ 2 * (nd + 1) ^ 3 := hE_poly
      _ ≤ B ^ 8 * B ^ 2 * B ^ (3 * (nd + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h200 le_rfl) hd3
      _ = B ^ (10 + 3 * (nd + 1)) := by rw [← pow_add, ← pow_add]
  have hC0_pow : 1030 * C₀ ≤ B ^ (Nat.size (1030 * C₀)) :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_left hB2 _)
  have h1 : 1 ≤ (max 1 m) ^ 2 :=
    Nat.one_le_pow 2 _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have h2 : C₀ * (1020 * (max 1 m) ^ 2 + 10) ≤ (1030 * C₀) * (max 1 m) ^ 2 := by nlinarith
  have h3 : (max 1 m) ^ 2 ≤ B ^ (20 + 6 * (nd + 1)) := by
    calc (max 1 m) ^ 2 ≤ (B ^ (10 + 3 * (nd + 1))) ^ 2 := Nat.pow_le_pow_left hE_pow 2
      _ = B ^ (20 + 6 * (nd + 1)) := by rw [← pow_mul]; congr 1; ring
  calc C₀ * (1020 * (max 1 m) ^ 2 + 10)
      ≤ (1030 * C₀) * (max 1 m) ^ 2 := h2
    _ ≤ B ^ (Nat.size (1030 * C₀)) * B ^ (20 + 6 * (nd + 1)) := Nat.mul_le_mul hC0_pow h3
    _ = B ^ (Nat.size (1030 * C₀) + (20 + 6 * (nd + 1))) := (pow_add _ _ _).symm
    _ ≤ B ^ (C * (nd + 1)) := Nat.pow_le_pow_right (by omega) (by dsimp only [C]; nlinarith)

private theorem bracPadExp_eq_nd (x : BRACInstance) :
    bracPadExp x = 1020 * (max 1 (numEdges x)) ^ 2 + 10 := rfl

/-- **Corollary 3 (`main.tex:816`)**: `BRAC` is fixed-parameter tractable parameterized by
`nd(G) + b`, and in particular decidable on multi-tape Turing machines in time
`2 ^ (b ^ O(nd(G))) + poly(|enc|)`. -/
theorem brac_decidableInTimeO_nd :
    ∃ (C d : ℕ), 1 ≤ C ∧
      DecidableInTimeO BRAC encBRAC fun inst =>
        (2 : ℝ) ^ ((inst.b + 2) ^ (C * (inst.graph.induced.neighborhoodDiversity + 1))) +
          ((encBRAC inst).length + 1 : ℝ) ^ d := by
  obtain ⟨C₀, d, _, hdec⟩ :=
    decidableInTimeO_of_bracKernel_nd ndKernel_polyTime ndKernel_mem_iff
  refine ⟨30 + Nat.size (1030 * C₀), d, by omega,
    hdec.mono 1 (fun inst => ?_) (fun _ => by positivity)⟩
  have hpow : (2 : ℝ) ^ (C₀ * bracPadExp (ndKernel inst)) ≤
      (2 : ℝ) ^ ((inst.b + 2) ^
        ((30 + Nat.size (1030 * C₀)) * (inst.graph.induced.neighborhoodDiversity + 1))) := by
    rw [bracPadExp_eq_nd]
    exact pow_le_pow_right₀ (by norm_num)
      (nd_exp_bound inst.graph.induced.neighborhoodDiversity inst.b (numEdges (ndKernel inst)) C₀
        (numEdges_ndKernel_le inst))
  simp only [Nat.cast_one, one_mul]
  linarith

/-! ### 3. Concrete Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Concrete non-degenerate yes-instance `(K_5, 0, [])` of `BRAC`. -/
@[expose] def k5InstanceBRAC : BRACInstance :=
  { graph :=
      { vertices := List.range 5
        edges := (List.range 5).flatMap fun i =>
          ((List.range 5).filter fun j => decide (i < j)).map fun j => (i, j) }
    b := 0
    edgeCaps := [] }

/-- `k5InstanceBRAC` is a non-degenerate yes-instance (`∈ BRAC`, since `K_5` admits a
straight-line RAC drawing). -/
theorem mem_BRAC_k5InstanceBRAC : k5InstanceBRAC ∈ BRAC := by
  rw [mem_BRAC_iff]
  change HasBRACDrawing k5InstanceBRAC.graph.induced 0 k5InstanceBRAC.betaFn
  rw [← hasStraightLineRACDrawing_iff_hasBRACDrawing_zero]
  let iso : SimpleGraph.completeGraph (Fin 5) ≃g k5InstanceBRAC.graph.induced :=
    { toFun := fun i => ⟨i.val, by simp [k5InstanceBRAC, i.isLt]⟩
      invFun := fun v => ⟨v.1, by simpa [k5InstanceBRAC] using v.2⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := by
        intro i j
        change k5InstanceBRAC.graph.toSimpleGraph.Adj i.val j.val ↔ i ≠ j
        rw [Graph.toSimpleGraph_adj]
        have hi := i.isLt; have hj := j.isLt
        constructor
        · rintro ⟨hne, _⟩; exact fun h => hne (congrArg Fin.val h)
        · intro hne
          have hnev : i.val ≠ j.val := fun h => hne (Fin.ext h)
          refine ⟨hnev, ?_⟩
          rcases Nat.lt_or_gt_of_ne hnev with hlt | hlt
          · left
            simp only [k5InstanceBRAC, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_range, decide_eq_true_eq]
            exact ⟨i.val, hi, j.val, ⟨hj, hlt⟩, rfl⟩
          · right
            simp only [k5InstanceBRAC, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_range, decide_eq_true_eq]
            exact ⟨j.val, hj, i.val, ⟨hi, hlt⟩, rfl⟩ }
  exact (Iso.hasStraightLineRACDrawing_iff iso).mp hasStraightLineRACDrawing_completeGraph_five

/-- Concrete non-degenerate parameter witnesses on `k5InstanceBRAC`: `10` edges, `vcn = 4`, and
`neighborhoodDiversity = 1`. -/
theorem k5InstanceBRAC_params :
    numEdges k5InstanceBRAC = 10 ∧
    vcn k5InstanceBRAC.graph.induced = 4 ∧
    k5InstanceBRAC.graph.induced.neighborhoodDiversity = 1 := by
  let iso : SimpleGraph.completeGraph (Fin 5) ≃g k5InstanceBRAC.graph.induced :=
    { toFun := fun i => ⟨i.val, by simp [k5InstanceBRAC, i.isLt]⟩
      invFun := fun v => ⟨v.1, by simpa [k5InstanceBRAC] using v.2⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := by
        intro i j
        change k5InstanceBRAC.graph.toSimpleGraph.Adj i.val j.val ↔ i ≠ j
        rw [Graph.toSimpleGraph_adj]
        have hi := i.isLt; have hj := j.isLt
        constructor
        · rintro ⟨hne, _⟩; exact fun h => hne (congrArg Fin.val h)
        · intro hne
          have hnev : i.val ≠ j.val := fun h => hne (Fin.ext h)
          refine ⟨hnev, ?_⟩
          rcases Nat.lt_or_gt_of_ne hnev with hlt | hlt
          · left
            simp only [k5InstanceBRAC, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_range, decide_eq_true_eq]
            exact ⟨i.val, hi, j.val, ⟨hj, hlt⟩, rfl⟩
          · right
            simp only [k5InstanceBRAC, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_range, decide_eq_true_eq]
            exact ⟨j.val, hj, i.val, ⟨hi, hlt⟩, rfl⟩ }
  refine ⟨by decide, ?_, ?_⟩
  · rw [← Iso.vcn_eq iso]
    apply le_antisymm
    · refine vcn_le_card_of_isVertexCover (C := Finset.univ.erase (0 : Fin 5)) ?_
      intro u v huv
      by_cases hu : u = 0
      · right; exact Finset.mem_erase.mpr ⟨fun h => huv (hu.trans h.symm), Finset.mem_univ _⟩
      · left; exact Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
    · obtain ⟨C, hC, hcard⟩ :=
        exists_finset_isVertexCover_card_eq_vcn (SimpleGraph.completeGraph (Fin 5))
      rw [← hcard]
      by_contra hlt
      have hcomp : 2 ≤ (Finset.univ \ C).card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ C).card)
      rcases hC hab with haC | hbC
      · exact (Finset.mem_sdiff.mp ha).2 haC
      · exact (Finset.mem_sdiff.mp hb).2 hbC
  · rw [← SimpleGraph.Iso.neighborhoodDiversity_eq iso]
    exact SimpleGraph.neighborhoodDiversity_top_fin (by decide)

end Papers.arxiv_2308_10600
