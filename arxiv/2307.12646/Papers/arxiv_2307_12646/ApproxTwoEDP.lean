module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Dawod Kahba, "A
   1.5-pproximation algorithms for activating 2 disjoint $st$-paths", arXiv:2307.12646,
   https://arxiv.org/abs/2307.12646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12646.PathDecomp
public import Papers.arxiv_2307_12646.HamiltonianReduction
public import Papers.arxiv_2307_12646.ApproxTwoDP
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Approximation-preserving reduction from Activation 2-EDP to 2-DP and Theorem 1

Formalizes Lemma 2 (`\label{l:SM}`, Srinivas–Modiano / Alqahtani–Erlebach reduction,
`arXiv:2307.12646` §1, lines 213–218) showing that any polynomial-time `ρ`-approximation (`p/q`)
for *Activation 2-DP* yields a polynomial-time `ρ`-approximation for *Activation 2-EDP*, combines
it with `admitsPolyTimeExactAug` and `admitsPolyTimeApproxTwoDP_of_aug` to prove **Theorem 1**
(`\label{t1}`, lines 232–234), and establishes non-degenerate joint-hypothesis non-vacuity
witnesses for all three main problem carriers.

## Main definitions

* `edpSrcPairs`, `edpDstPairs`, `edpMidStep`, `edpMidPairs`, `edpEdgePairs`: weighted levels-block
  digraph paired with lifted original 2-DP block edge witnesses.
* `approxTwoEDPFromTwoDP`: polynomial-time approximation-preserving reduction from
  *Activation 2-EDP* to *Activation 2-DP*.

## Main results

* `admitsPolyTimeApproxTwoEDP_of_twoDP`: **Lemma 2** — if *Activation 2-DP*
  admits a polynomial-time `(p/q)`-approximation (`0 < q ≤ p`), then so does *Activation 2-EDP*.
* `theorem_1`: **Theorem 1** — *Activation 2-DP Augmentation* admits an exact
  polynomial-time algorithm, and both *Activation 2-DP* and *Activation 2-EDP* admit
  polynomial-time `1.5`-approximation (`3/2`) algorithms.
* `nonvacuity_activation_diamond`, `nonvacuity_threeCost_n3`: non-degenerate intended-domain
  joint-hypothesis non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2307_12646

open Graph Graph.Walk Turing.MultiTapeTM ComputableInPolyTime

/-! ### Weighted levels-block digraph reduction for Lemma 2 -/

/-- Source edges `S* → (s, l_s)` of weight `l_s` paired with empty witness lists. -/
@[expose] def edpSrcPairs (I : ActivationInstance) : List (WDigraphEdge × List ℕ) :=
  let nodes := levelNodes I
  let K := nodes.length
  nodes.zipIdx.flatMap fun a =>
    if a.1.1 == I.s then [(⟨K, a.2, a.1.2, 0⟩, [])] else []

/-- Sink edges `(t, l_t) → T*` of weight `0` paired with empty witness lists. -/
@[expose] def edpDstPairs (I : ActivationInstance) : List (WDigraphEdge × List ℕ) :=
  let nodes := levelNodes I
  let K := nodes.length
  nodes.zipIdx.flatMap fun a =>
    if a.1.1 == I.t then [(⟨a.2, K + 1, 0, 0⟩, [])] else []

/-- Single middle 2-DP block edge `(u, l_u) → (v, l_v)` (`u ≠ v`) of weight
`actCost(L_sub) + l_v` paired with the lifted original edge witness `origL`. -/
@[expose] def edpMidStep (twoDPSolve : ActivationInstance → Option (List ℕ))
    (I : ActivationInstance) (a b : (ℕ × ℕ) × ℕ) : List (WDigraphEdge × List ℕ) :=
  let u := a.1.1
  let l_u := a.1.2
  let v := b.1.1
  let l_v := b.1.2
  if u == v then []
  else
    let pairs := zeroEndsPairs I u v l_u l_v
    let I_uv : ActivationInstance := ⟨I.numVerts, pairs.map Prod.fst, u, v⟩
    (twoDPSolve I_uv).elim [] fun L_sub =>
      let w_uv := I_uv.actCostList L_sub + l_v
      let origL := liftZeroEnds I pairs L_sub
      [(⟨a.2, b.2, w_uv, 0⟩, origL)]

/-- All middle 2-DP block edges paired with their lifted original edge witnesses. -/
@[expose] def edpMidPairs (twoDPSolve : ActivationInstance → Option (List ℕ))
    (I : ActivationInstance) : List (WDigraphEdge × List ℕ) :=
  let nodes := levelNodes I
  nodes.zipIdx.flatMap fun a =>
    nodes.zipIdx.flatMap fun b =>
      edpMidStep twoDPSolve I a b

/-- Complete list of directed edges and lifted edge witnesses for the Lemma 2
digraph. -/
@[expose] def edpEdgePairs (twoDPSolve : ActivationInstance → Option (List ℕ))
    (I : ActivationInstance) : List (WDigraphEdge × List ℕ) :=
  edpSrcPairs I ++ edpDstPairs I ++ edpMidPairs twoDPSolve I

/-- Approximation-preserving reduction from *Activation 2-EDP* to *Activation 2-DP*
(Lemma 2). -/
@[expose] def approxTwoEDPFromTwoDP (twoDPSolve : ActivationInstance → Option (List ℕ))
    (I : ActivationInstance) : Option (List ℕ) :=
  let K := (levelNodes I).length
  let epairs := edpEdgePairs twoDPSolve I
  let D : WDigraph := ⟨K + 2, epairs.map Prod.fst⟩
  (bfSolve D K (K + 1)).map fun res =>
    let fwd := res.2.reverse
    let raw :=
      (fwd.filter fun idx => decide (idx < epairs.length)).flatMap fun idx =>
        (epairs.getD idx (defaultWEdge, [])).2
    I.normalizeEdges raw

/-! ### Helper lemmas on `levelNodes` and `edpEdgePairs` -/

private theorem mem_levelNodes_iff (I : ActivationInstance) (v l : ℕ) :
    (v, l) ∈ levelNodes I ↔ v < I.numVerts ∧ l ∈ levelsAt I v :=
  mem_levelNodes I v l

private theorem edpEdgePairs_spec
    {twoDPSolve : ActivationInstance → Option (List ℕ)} {p q : ℕ}
    (htwoDP : ∀ (J : ActivationInstance) (hJ : J.Valid),
      (∀ L, twoDPSolve J = some L →
        J.IsFeasibleTwoDP hJ (J.edgeFinset L) ∧
        ∀ F : Finset (Fin J.edges.length), J.IsFeasibleTwoDP hJ F →
          q * J.actCost (J.edgeFinset L) ≤ p * J.actCost F) ∧
      (twoDPSolve J = none → ∀ F : Finset (Fin J.edges.length), ¬ J.IsFeasibleTwoDP hJ F))
    {I : ActivationInstance} (hI : I.Valid)
    {we : WDigraphEdge} {origL : List ℕ}
    (hmem : (we, origL) ∈ edpEdgePairs twoDPSolve I) :
    let nodes := levelNodes I
    let K := nodes.length
    (we.src = K ∧ we.dst < K ∧ (nodes.getD we.dst (0, 0)).1 = I.s ∧
      we.weight = (nodes.getD we.dst (0, 0)).2 ∧ origL = []) ∨
    (we.src < K ∧ we.dst = K + 1 ∧ (nodes.getD we.src (0, 0)).1 = I.t ∧
      we.weight = 0 ∧ origL = []) ∨
    (we.src < K ∧ we.dst < K ∧
      let u := (nodes.getD we.src (0, 0)).1
      let l_u := (nodes.getD we.src (0, 0)).2
      let v := (nodes.getD we.dst (0, 0)).1
      let l_v := (nodes.getD we.dst (0, 0)).2
      ∃ hu : u < I.numVerts, ∃ hv : v < I.numVerts, u ≠ v ∧
        HasTwoInternallyDisjointPaths
          (I.toGraph (I.edgeFinset origL : Set (Fin I.edges.length))) ⟨u, hu⟩ ⟨v, hv⟩ ∧
        I.levelAt (I.edgeFinset origL) ⟨u, hu⟩ ≤ l_u ∧
        I.levelAt (I.edgeFinset origL) ⟨v, hv⟩ ≤ l_v ∧
        l_v + ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts => w.val ≠ u ∧ w.val ≠ v),
          I.levelAt (I.edgeFinset origL) w ≤ we.weight) := by
  intro nodes K
  simp only [edpEdgePairs, List.mem_append] at hmem
  rcases hmem with (hsrc | hdst) | hmid
  · left
    simp only [edpSrcPairs, List.mem_flatMap] at hsrc
    obtain ⟨a, ha_mem, hite⟩ := hsrc
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ha_mem
    rw [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx] at hget
    have ha1 : a.1 = nodes[k]'hk := (congrArg Prod.fst hget).symm
    have ha2 : a.2 = k := by simpa using (congrArg Prod.snd hget).symm
    by_cases hs : a.1.1 = I.s
    · simp only [hs, beq_self_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hite
      rcases hite with ⟨rfl, rfl⟩
      have hnd : nodes.getD a.2 (0, 0) = a.1 := by
        rw [ha2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, ← ha1]; rfl
      refine ⟨rfl, ha2 ▸ hk, ?_, ?_, rfl⟩
      · rw [hnd]; exact hs
      · rw [hnd]
    · have hbf : (a.1.1 == I.s) = false := beq_false_of_ne hs
      simp [hbf] at hite
  · right; left
    simp only [edpDstPairs, List.mem_flatMap] at hdst
    obtain ⟨a, ha_mem, hite⟩ := hdst
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ha_mem
    rw [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx] at hget
    have ha1 : a.1 = nodes[k]'hk := (congrArg Prod.fst hget).symm
    have ha2 : a.2 = k := by simpa using (congrArg Prod.snd hget).symm
    by_cases ht : a.1.1 = I.t
    · simp only [ht, beq_self_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hite
      rcases hite with ⟨rfl, rfl⟩
      have hnd : nodes.getD a.2 (0, 0) = a.1 := by
        rw [ha2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, ← ha1]; rfl
      refine ⟨ha2 ▸ hk, rfl, ?_, rfl, rfl⟩
      rw [hnd]; exact ht
    · have hbf : (a.1.1 == I.t) = false := beq_false_of_ne ht
      simp [hbf] at hite
  · right; right
    simp only [edpMidPairs, List.mem_flatMap] at hmid
    obtain ⟨a, ha_mem, b, hb_mem, hstep⟩ := hmid
    obtain ⟨ka, hka, hgeta⟩ := List.getElem_of_mem ha_mem
    obtain ⟨kb, hkb, hgetb⟩ := List.getElem_of_mem hb_mem
    rw [List.length_zipIdx] at hka hkb
    rw [List.getElem_zipIdx] at hgeta hgetb
    have ha1 : a.1 = nodes[ka]'hka := (congrArg Prod.fst hgeta).symm
    have ha2 : a.2 = ka := by simpa using (congrArg Prod.snd hgeta).symm
    have hb1 : b.1 = nodes[kb]'hkb := (congrArg Prod.fst hgetb).symm
    have hb2 : b.2 = kb := by simpa using (congrArg Prod.snd hgetb).symm
    have hnda : nodes.getD a.2 (0, 0) = a.1 := by
      rw [ha2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka, ← ha1]; rfl
    have hndb : nodes.getD b.2 (0, 0) = b.1 := by
      rw [hb2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkb, ← hb1]; rfl
    unfold edpMidStep at hstep
    dsimp only at hstep
    by_cases huv : a.1.1 = b.1.1
    · simp [huv] at hstep
    · have hbf : (a.1.1 == b.1.1) = false := beq_false_of_ne huv
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hstep
      set pairs := zeroEndsPairs I a.1.1 b.1.1 a.1.2 b.1.2
      set I_uv := zeroEndsInstance I a.1.1 b.1.1 a.1.2 b.1.2
      cases hsol : twoDPSolve I_uv with
      | none => simp [pairs, I_uv, hsol] at hstep
      | some L_sub =>
        simp only [pairs, I_uv, hsol, Option.elim_some, List.mem_singleton,
          Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have hu_lt : a.1.1 < I.numVerts :=
          ((mem_levelNodes_iff I a.1.1 a.1.2).1 (ha1 ▸ List.getElem_mem hka)).1
        have hv_lt : b.1.1 < I.numVerts :=
          ((mem_levelNodes_iff I b.1.1 b.1.2).1 (hb1 ▸ List.getElem_mem hkb)).1
        have hI_uv_valid : I_uv.Valid := zeroEndsInstance_valid hI hu_lt hv_lt huv
        obtain ⟨hfeas_sub, -⟩ := (htwoDP I_uv hI_uv_valid).1 L_sub hsol
        have hlift := liftZeroEnds_spec (l_u := a.1.2) (l_v := b.1.2) hu_lt hv_lt L_sub
        refine ⟨ha2 ▸ hka, hb2 ▸ hkb, ?_⟩
        dsimp only
        rw [hnda, hndb]
        refine ⟨hu_lt, hv_lt, huv, hlift.1 ((I_uv.isFeasibleTwoDP_iff hI_uv_valid _).1 hfeas_sub),
          hlift.2.1, hlift.2.2.1, ?_⟩
        rw [I_uv.actCostList_eq_actCost]
        have hsum_le : ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts =>
              w.val ≠ a.1.1 ∧ w.val ≠ b.1.1),
              I.levelAt (I.edgeFinset (liftZeroEnds I (zeroEndsPairs I a.1.1 b.1.1 a.1.2 b.1.2)
                L_sub)) w ≤
            I_uv.actCost (I_uv.edgeFinset L_sub) := by
          rw [I_uv.actCost_eq_sum]
          calc ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts =>
                  w.val ≠ a.1.1 ∧ w.val ≠ b.1.1),
                  I.levelAt (I.edgeFinset (liftZeroEnds I pairs L_sub)) w
              ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts =>
                  w.val ≠ a.1.1 ∧ w.val ≠ b.1.1),
                  I_uv.levelAt (I_uv.edgeFinset L_sub) w := by
                refine Finset.sum_le_sum fun w hw => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
                exact hlift.2.2.2 w hw.1 hw.2
            _ ≤ ∑ w : Fin I.numVerts, I_uv.levelAt (I_uv.edgeFinset L_sub) w :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega

/-- Correctness and approximation-ratio preservation of `approxTwoEDPFromTwoDP` (Lemma 2). -/
theorem approxTwoEDPFromTwoDP_spec
    {twoDPSolve : ActivationInstance → Option (List ℕ)} {p q : ℕ}
    (hqp : q ≤ p)
    (htwoDP : ∀ (J : ActivationInstance) (hJ : J.Valid),
      (∀ L, twoDPSolve J = some L →
        J.IsFeasibleTwoDP hJ (J.edgeFinset L) ∧
        ∀ F : Finset (Fin J.edges.length), J.IsFeasibleTwoDP hJ F →
          q * J.actCost (J.edgeFinset L) ≤ p * J.actCost F) ∧
      (twoDPSolve J = none → ∀ F : Finset (Fin J.edges.length), ¬ J.IsFeasibleTwoDP hJ F))
    {I : ActivationInstance} (hI : I.Valid) :
    (∀ L, approxTwoEDPFromTwoDP twoDPSolve I = some L →
      I.IsFeasibleTwoEDP hI (I.edgeFinset L) ∧
      ∀ F : Finset (Fin I.edges.length), I.IsFeasibleTwoEDP hI F →
        q * I.actCost (I.edgeFinset L) ≤ p * I.actCost F) ∧
    (approxTwoEDPFromTwoDP twoDPSolve I = none →
      ∀ F : Finset (Fin I.edges.length), ¬ I.IsFeasibleTwoEDP hI F) := by
  set nodes := levelNodes I
  set K := nodes.length
  set epairs := edpEdgePairs twoDPSolve I
  set D : WDigraph := ⟨K + 2, epairs.map Prod.fst⟩
  -- Forward direction: any 2-EDP feasible `F*` induces a `K → K + 1` directed walk in `D`
  -- with `q * D.walkWeight l ≤ p * I.actCost F*`.
  have hforward : ∀ Fstar : Finset (Fin I.edges.length), I.IsFeasibleTwoEDP hI Fstar →
      ∃ l : List ℕ, D.IsDirWalk K (K + 1) l ∧ q * D.walkWeight l ≤ p * I.actCost Fstar := by
    intro Fstar hFstar
    obtain ⟨ch, hdisj⟩ :=
      exists_twoDPChain_of_hasTwoEdgeDisjointPaths ((I.isFeasibleTwoEDP_iff hI Fstar).1 hFstar)
    have hnode_idx : ∀ v : Fin I.numVerts,
        ∃ idx, ∃ hidx : idx < K, nodes[idx]'hidx = (v.val, I.levelAt Fstar v) := by
      intro v
      have hmem : (v.val, I.levelAt Fstar v) ∈ nodes :=
        (mem_levelNodes_iff I v.val (I.levelAt Fstar v)).2
          ⟨v.isLt, mem_levelsAt_of_levelAt I Fstar v⟩
      exact List.getElem_of_mem hmem
    have hchain_walk : ∀ {a bEnd : Fin I.numVerts}
        (c : TwoDPChain (I.toGraph (Fstar : Set (Fin I.edges.length))) a bEnd),
        bEnd = I.dstFin hI → c.DisjointBlocks →
        ∀ (ia : ℕ) (hia : ia < K), nodes[ia]'hia = (a.val, I.levelAt Fstar a) →
        ∃ l : List ℕ, D.IsDirWalk ia (K + 1) l ∧
          q * D.walkWeight l ≤
            p * ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts => w ∈ c.vertices ∧ w ≠ a),
              I.levelAt Fstar w := by
      intro a bEnd c
      induction c with
      | nil t =>
        intro ht _ ia hia hna
        subst ht
        have hdst_mem : (⟨ia, K + 1, 0, 0⟩, []) ∈ epairs := by
          simp only [epairs, edpEdgePairs, List.mem_append]
          left; right
          simp only [edpDstPairs, List.mem_flatMap]
          refine ⟨((I.t, I.levelAt Fstar (I.dstFin hI)), ia), ?_, ?_⟩
          · have hlt : ia < nodes.zipIdx.length := by rw [List.length_zipIdx]; exact hia
            have hget : nodes.zipIdx[ia]'hlt = ((I.t, I.levelAt Fstar (I.dstFin hI)), ia) := by
              simp [List.getElem_zipIdx, hna]
            exact hget ▸ List.getElem_mem hlt
          · simp [K, nodes]
        obtain ⟨eidx, heidx, hget⟩ := List.getElem_of_mem hdst_mem
        have he_lt : eidx < D.edges.length := by simpa [D] using heidx
        have he_eq : D.edges[eidx]'he_lt = ⟨ia, K + 1, 0, 0⟩ := by
          change (epairs.map Prod.fst)[eidx]'he_lt = _
          rw [List.getElem_map, hget]
        have hnum : D.numVerts = K + 2 := rfl
        refine ⟨[eidx], ?_, ?_⟩
        · rw [WDigraph.isDirWalk_cons]
          refine ⟨he_lt, by simp [he_eq], by simp only [he_eq, hnum]; omega,
            by simp only [he_eq, hnum]; omega, ?_⟩
          rw [WDigraph.isDirWalk_nil]
          exact ⟨by simp [he_eq], by simp only [he_eq, hnum]; omega⟩
        · rw [WDigraph.walkWeight_cons, WDigraph.walkWeight_nil, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem he_lt]
          simp [he_eq]
      | @cons a b t hab blk rest ih =>
        intro ht ⟨hrest_disj, hsep⟩ ia hia hna
        obtain ⟨ib, hib, hnb⟩ := hnode_idx b
        obtain ⟨l_rest, hwalk_rest, hwt_rest⟩ := ih ht hrest_disj ib hib hnb
        -- Build edge subset `E_blk ⊆ Fstar` of the 2-DP block `blk`
        let E_blk : Finset (Fin I.edges.length) :=
          Finset.univ.filter fun j => j ∈ blk.p.edges ∨ j ∈ blk.q.edges
        have hwalk_edge_link : ∀ {x y : Fin I.numVerts}
            (w : (I.toGraph (Fstar : Set (Fin I.edges.length))).Walk x y)
            {j : Fin I.edges.length}, j ∈ w.edges →
            ∃ u' v' : Fin I.numVerts,
              (I.toGraph (Fstar : Set (Fin I.edges.length))).IsLink j u' v' ∧
              u' ∈ w.support ∧ v' ∈ w.support := by
          intro x y w
          induction w with
          | nil => intro _ hj; simp at hj
          | @cons x z y e he r ihr =>
            intro j hj
            rw [Graph.Walk.edges_cons, List.mem_cons] at hj
            rcases hj with rfl | hjr
            · exact ⟨x, z, he, by simp, by simp [r.start_mem_support]⟩
            · obtain ⟨u', v', hlk, hu', hv'⟩ := ihr hjr
              exact ⟨u', v', hlk, by simp [hu'], by simp [hv']⟩
        have hE_blk_sub : E_blk ⊆ Fstar := by
          intro j hj
          rcases (Finset.mem_filter.1 hj).2 with hp | hq'
          · obtain ⟨x, y, hlk, -, -⟩ := hwalk_edge_link blk.p hp
            exact (I.toGraph_isLink_iff _ _ _ _).1 hlk |>.1
          · obtain ⟨x, y, hlk, -, -⟩ := hwalk_edge_link blk.q hq'
            exact (I.toGraph_isLink_iff _ _ _ _).1 hlk |>.1
        have hblk_2dp : HasTwoInternallyDisjointPaths
            (I.toGraph (E_blk : Set (Fin I.edges.length))) a b := by
          have hlift_p : ∀ {x y : Fin I.numVerts}
              (w : (I.toGraph (Fstar : Set (Fin I.edges.length))).Walk x y),
              (∀ j ∈ w.edges, j ∈ E_blk) →
              ∃ w' : (I.toGraph (E_blk : Set (Fin I.edges.length))).Walk x y,
                w'.support = w.support ∧ w'.edges = w.edges := by
            intro x y w
            induction w with
            | nil => intro _; exact ⟨Graph.Walk.nil, by simp [Graph.Walk.support_nil], by simp⟩
            | @cons x z y j hj r ihr =>
              intro hmem
              obtain ⟨r', hsup, hed⟩ := ihr (fun j' h => hmem j' (by simp [h]))
              rw [I.toGraph_isLink_iff] at hj
              have hj' : (I.toGraph (E_blk : Set (Fin I.edges.length))).IsLink j x z := by
                rw [I.toGraph_isLink_iff]
                exact ⟨Finset.mem_coe.2 (hmem j (by simp)), hj.2⟩
              exact ⟨Graph.Walk.cons j hj' r', by simp [Graph.Walk.support_cons, hsup],
                by simp [Graph.Walk.edges_cons, hed]⟩
          obtain ⟨p', hp_sup, hp_ed⟩ := hlift_p blk.p
            (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl hj⟩)
          obtain ⟨q', hq_sup, hq_ed⟩ := hlift_p blk.q
            (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr hj⟩)
          rw [hasTwoInternallyDisjointPaths_iff]
          refine ⟨p', q',
            (Graph.Walk.isPath_def _).2 (hp_sup ▸ (Graph.Walk.isPath_def _).1 blk.hp),
            (Graph.Walk.isPath_def _).2 (hq_sup ▸ (Graph.Walk.isPath_def _).1 blk.hq),
            by rw [hp_ed, hq_ed]; exact blk.edge_disjoint, ?_⟩
          rw [Graph.Walk.internallyDisjoint_def]
          intro w hw1 hw2
          exact (Graph.Walk.internallyDisjoint_def.1 blk.internally_disjoint) w
            (hp_sup ▸ hw1) (hq_sup ▸ hw2)
        -- Project `E_blk` into `I_ab = zeroEndsInstance I a.val b.val (ℓ_F*(a)) (ℓ_F*(b))`
        have hab_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
        set l_a := I.levelAt Fstar a
        set l_b := I.levelAt Fstar b
        set I_ab := zeroEndsInstance I a.val b.val l_a l_b
        have hI_ab_valid : I_ab.Valid := zeroEndsInstance_valid hI a.isLt b.isLt hab_val
        obtain ⟨E_sub, hproj_2dp, hproj_lev, -⟩ :=
          project_to_zeroEndsInstance (l_u := l_a) (l_v := l_b) a.isLt b.isLt hab_val E_blk
            (I.levelAt_mono hE_blk_sub a) (I.levelAt_mono hE_blk_sub b)
        have hE_sub_feas : I_ab.IsFeasibleTwoDP hI_ab_valid E_sub :=
          (I_ab.isFeasibleTwoDP_iff hI_ab_valid E_sub).2 (hproj_2dp hblk_2dp)
        -- Bound `I_ab.actCost E_sub` by internal vertices of `blk`
        have hE_sub_cost : I_ab.actCost E_sub ≤
            ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts =>
              (w ∈ blk.p.support ∨ w ∈ blk.q.support) ∧ w ≠ a ∧ w ≠ b),
              I.levelAt Fstar w := by
          rw [I_ab.actCost_eq_sum]
          calc ∑ w : Fin I.numVerts, I_ab.levelAt E_sub w
              ≤ ∑ w : Fin I.numVerts,
                  if (w ∈ blk.p.support ∨ w ∈ blk.q.support) ∧ w ≠ a ∧ w ≠ b then
                    I.levelAt Fstar w
                  else 0 := by
                refine Finset.sum_le_sum fun w _ => ?_
                split_ifs with hcond
                · have hne_uv : ¬ (w.val = a.val ∨ w.val = b.val) := by
                    rintro (h | h)
                    · exact hcond.2.1 (Fin.ext h)
                    · exact hcond.2.2 (Fin.ext h)
                  have h1 := hproj_lev w
                  simp only [hne_uv, ↓reduceIte] at h1
                  exact h1.trans (I.levelAt_mono hE_blk_sub w)
                · by_cases huv_w : w.val = a.val ∨ w.val = b.val
                  · have h1 := hproj_lev w
                    simp only [huv_w, ↓reduceIte] at h1
                    exact h1
                  · have hnot_sup : w ∉ blk.p.support ∧ w ∉ blk.q.support := by
                      by_contra h
                      push Not at h
                      have ha_ne : w ≠ a := fun heq => huv_w (Or.inl (congrArg Fin.val heq))
                      have hb_ne : w ≠ b := fun heq => huv_w (Or.inr (congrArg Fin.val heq))
                      by_cases hp : w ∈ blk.p.support
                      · exact hcond ⟨Or.inl hp, ha_ne, hb_ne⟩
                      · exact hcond ⟨Or.inr (h hp), ha_ne, hb_ne⟩
                    have hzero_blk : I.levelAt E_blk w = 0 := by
                      apply Nat.le_zero.1
                      rw [I.levelAt_le_iff]
                      intro j hj
                      rcases (Finset.mem_filter.1 hj).2 with hp | hq'
                      · obtain ⟨x, y, hlk, hx, hy⟩ := hwalk_edge_link blk.p hp
                        obtain ⟨-, hends⟩ := (I.toGraph_isLink_iff _ _ _ _).1 hlk
                        have hne_u : w.val ≠ I.edges[j].u := fun heq => by
                          rcases hends with ⟨h1, _⟩ | ⟨_, h2⟩
                          · exact hnot_sup.1 (Fin.ext (heq.trans h1.symm) ▸ hx)
                          · exact hnot_sup.1 (Fin.ext (heq.trans h2.symm) ▸ hy)
                        have hne_v : w.val ≠ I.edges[j].v := fun heq => by
                          rcases hends with ⟨_, h2⟩ | ⟨h1, _⟩
                          · exact hnot_sup.1 (Fin.ext (heq.trans h2.symm) ▸ hy)
                          · exact hnot_sup.1 (Fin.ext (heq.trans h1.symm) ▸ hx)
                        rw [ActivationEdge.costAt_of_ne _ hne_u hne_v]
                      · obtain ⟨x, y, hlk, hx, hy⟩ := hwalk_edge_link blk.q hq'
                        obtain ⟨-, hends⟩ := (I.toGraph_isLink_iff _ _ _ _).1 hlk
                        have hne_u : w.val ≠ I.edges[j].u := fun heq => by
                          rcases hends with ⟨h1, _⟩ | ⟨_, h2⟩
                          · exact hnot_sup.2 (Fin.ext (heq.trans h1.symm) ▸ hx)
                          · exact hnot_sup.2 (Fin.ext (heq.trans h2.symm) ▸ hy)
                        have hne_v : w.val ≠ I.edges[j].v := fun heq => by
                          rcases hends with ⟨_, h2⟩ | ⟨h1, _⟩
                          · exact hnot_sup.2 (Fin.ext (heq.trans h2.symm) ▸ hy)
                          · exact hnot_sup.2 (Fin.ext (heq.trans h1.symm) ▸ hx)
                        rw [ActivationEdge.costAt_of_ne _ hne_u hne_v]
                    have h1 := hproj_lev w
                    simp only [huv_w, ↓reduceIte, hzero_blk] at h1
                    exact h1
            _ = ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts =>
                  (w ∈ blk.p.support ∨ w ∈ blk.q.support) ∧ w ≠ a ∧ w ≠ b),
                  I.levelAt Fstar w := by
                rw [Finset.sum_filter]
        -- Call `twoDPSolve I_ab`: must succeed and produce edge `ia → ib` in `epairs`
        cases hsol : twoDPSolve I_ab with
        | none => exact ((htwoDP I_ab hI_ab_valid).2 hsol E_sub hE_sub_feas).elim
        | some L_sub =>
          obtain ⟨-, hopt_sub⟩ := (htwoDP I_ab hI_ab_valid).1 L_sub hsol
          have happrox_sub : q * I_ab.actCost (I_ab.edgeFinset L_sub) ≤ p * I_ab.actCost E_sub :=
            hopt_sub E_sub hE_sub_feas
          let origL := liftZeroEnds I (zeroEndsPairs I a.val b.val l_a l_b) L_sub
          have hmid_mem : (⟨ia, ib, I_ab.actCostList L_sub + l_b, 0⟩, origL) ∈ epairs := by
            simp only [epairs, edpEdgePairs, List.mem_append]
            right
            simp only [edpMidPairs, List.mem_flatMap]
            refine ⟨((a.val, l_a), ia), ?_, ((b.val, l_b), ib), ?_, ?_⟩
            · have hlt : ia < nodes.zipIdx.length := by rw [List.length_zipIdx]; exact hia
              have hget : nodes.zipIdx[ia]'hlt = ((a.val, l_a), ia) := by
                simp [List.getElem_zipIdx, hna, l_a]
              exact hget ▸ List.getElem_mem hlt
            · have hlt : ib < nodes.zipIdx.length := by rw [List.length_zipIdx]; exact hib
              have hget : nodes.zipIdx[ib]'hlt = ((b.val, l_b), ib) := by
                simp [List.getElem_zipIdx, hnb, l_b]
              exact hget ▸ List.getElem_mem hlt
            · unfold edpMidStep
              dsimp only
              have hbf : (a.val == b.val) = false := beq_false_of_ne hab_val
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]
              change (WDigraphEdge.mk ia ib (I_ab.actCostList L_sub + l_b) 0, origL) ∈
                (twoDPSolve I_ab).elim ([] : List (WDigraphEdge × List ℕ)) fun L_sub =>
                  [(WDigraphEdge.mk ia ib (I_ab.actCostList L_sub + l_b) 0,
                    liftZeroEnds I (zeroEndsPairs I a.val b.val l_a l_b) L_sub)]
              rw [hsol]
              simp [origL]
          obtain ⟨eidx, heidx, hget⟩ := List.getElem_of_mem hmid_mem
          have he_lt : eidx < D.edges.length := by simpa [D] using heidx
          have he_eq : D.edges[eidx]'he_lt = ⟨ia, ib, I_ab.actCostList L_sub + l_b, 0⟩ := by
            change (epairs.map Prod.fst)[eidx]'he_lt = _
            rw [List.getElem_map, hget]
          have hnum : D.numVerts = K + 2 := rfl
          refine ⟨eidx :: l_rest, ?_, ?_⟩
          · rw [WDigraph.isDirWalk_cons]
            exact ⟨he_lt, by simp [he_eq], by simp only [he_eq, hnum]; omega,
              by simp only [he_eq, hnum]; omega, by simpa [he_eq] using hwalk_rest⟩
          · rw [WDigraph.walkWeight_cons, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem he_lt]
            simp only [Option.getD_some, he_eq, I_ab.actCostList_eq_actCost]
            -- Disjointness of `S_int`, `{b}`, and `S_rest` in `(cons hab blk rest).vertices \ {a}`
            let S_int := Finset.univ.filter (fun w : Fin I.numVerts =>
              (w ∈ blk.p.support ∨ w ∈ blk.q.support) ∧ w ≠ a ∧ w ≠ b)
            let S_rest := Finset.univ.filter (fun w : Fin I.numVerts =>
              w ∈ rest.vertices ∧ w ≠ b)
            let S_all := Finset.univ.filter (fun w : Fin I.numVerts =>
              w ∈ (TwoDPChain.cons hab blk rest).vertices ∧ w ≠ a)
            have hdisj_ib : Disjoint S_int {b} := by
              rw [Finset.disjoint_singleton_right]; simp [S_int]
            have hdisj_ir : Disjoint S_int S_rest := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              simp only [S_int, S_rest, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
              exact hw1.2.2 (hsep w hw1.1 hw2.1)
            have hdisj_br : Disjoint ({b} : Finset _) S_rest := by
              rw [Finset.disjoint_singleton_left]; simp [S_rest]
            have hsub_all : S_int ∪ {b} ∪ S_rest ⊆ S_all := by
              intro w hw
              simp only [S_all, S_int, S_rest, Finset.mem_union, Finset.mem_singleton,
                Finset.mem_filter, Finset.mem_univ, true_and, TwoDPChain.vertices_cons,
                List.mem_append] at hw ⊢
              rcases hw with (h1 | rfl) | h3
              · exact ⟨Or.inl h1.1, h1.2.1⟩
              · exact ⟨Or.inl (Or.inl blk.p.end_mem_support), hab.symm⟩
              · refine ⟨Or.inr h3.1, fun hwa => ?_⟩
                exact hab (hsep a (Or.inl blk.p.start_mem_support) (hwa ▸ h3.1))
            have hsum_part : (∑ w ∈ S_int, I.levelAt Fstar w) + l_b +
                (∑ w ∈ S_rest, I.levelAt Fstar w) ≤ ∑ w ∈ S_all, I.levelAt Fstar w := by
              have h1 : (∑ w ∈ S_int, I.levelAt Fstar w) + l_b =
                  ∑ w ∈ S_int ∪ {b}, I.levelAt Fstar w := by
                rw [Finset.sum_union hdisj_ib, Finset.sum_singleton]
              have h2 : Disjoint (S_int ∪ {b}) S_rest :=
                Finset.disjoint_union_left.2 ⟨hdisj_ir, hdisj_br⟩
              rw [h1, ← Finset.sum_union h2]
              exact Finset.sum_le_sum_of_subset hsub_all
            have hq_edge : q * (I_ab.actCost (I_ab.edgeFinset L_sub) + l_b) ≤
                p * ((∑ w ∈ S_int, I.levelAt Fstar w) + l_b) := by
              have h1 := happrox_sub.trans (Nat.mul_le_mul_left p hE_sub_cost)
              have h2 := Nat.mul_le_mul_right l_b hqp
              linarith
            have h3 := Nat.mul_le_mul_left p hsum_part
            linarith
    -- Prepend the source edge `K → (s, ℓ_F*(s))`
    obtain ⟨is, his, hns⟩ := hnode_idx (I.srcFin hI)
    obtain ⟨l_ch, hwalk_ch, hwt_ch⟩ := hchain_walk ch rfl hdisj is his hns
    have hsrc_mem : (⟨K, is, I.levelAt Fstar (I.srcFin hI), 0⟩, []) ∈ epairs := by
      simp only [epairs, edpEdgePairs, List.mem_append]
      left; left
      simp only [edpSrcPairs, List.mem_flatMap]
      refine ⟨((I.s, I.levelAt Fstar (I.srcFin hI)), is), ?_, ?_⟩
      · have hlt : is < nodes.zipIdx.length := by rw [List.length_zipIdx]; exact his
        have hget : nodes.zipIdx[is]'hlt = ((I.s, I.levelAt Fstar (I.srcFin hI)), is) := by
          simp [List.getElem_zipIdx, hns]
        exact hget ▸ List.getElem_mem hlt
      · simp [K, nodes]
    obtain ⟨esrc, hesrc, hget_src⟩ := List.getElem_of_mem hsrc_mem
    have he_lt : esrc < D.edges.length := by simpa [D] using hesrc
    have he_eq : D.edges[esrc]'he_lt = ⟨K, is, I.levelAt Fstar (I.srcFin hI), 0⟩ := by
      change (epairs.map Prod.fst)[esrc]'he_lt = _
      rw [List.getElem_map, hget_src]
    have hnum : D.numVerts = K + 2 := rfl
    refine ⟨esrc :: l_ch, ?_, ?_⟩
    · rw [WDigraph.isDirWalk_cons]
      exact ⟨he_lt, by simp [he_eq], by simp only [he_eq, hnum]; omega,
        by simp only [he_eq, hnum]; omega, by simpa [he_eq] using hwalk_ch⟩
    · rw [WDigraph.walkWeight_cons, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem he_lt]
      simp only [Option.getD_some, he_eq]
      have hdisj_s : Disjoint ({I.srcFin hI} : Finset _)
          (Finset.univ.filter fun w : Fin I.numVerts => w ∈ ch.vertices ∧ w ≠ I.srcFin hI) := by
        rw [Finset.disjoint_singleton_left]; simp
      have hsum_le : I.levelAt Fstar (I.srcFin hI) +
          ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts => w ∈ ch.vertices ∧ w ≠ I.srcFin hI),
            I.levelAt Fstar w ≤ I.actCost Fstar := by
        rw [I.actCost_eq_sum,
          ← Finset.sum_singleton (f := fun w => I.levelAt Fstar w) (I.srcFin hI),
          ← Finset.sum_union hdisj_s]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h1 := Nat.mul_le_mul_right (I.levelAt Fstar (I.srcFin hI)) hqp
      have h2 := Nat.mul_le_mul_left p hsum_le
      linarith
  -- Now prove both parts of `approxTwoEDPFromTwoDP_spec`
  constructor
  · intro L hsol
    unfold approxTwoEDPFromTwoDP at hsol
    dsimp only at hsol
    cases hbf : bfSolve D K (K + 1) with
    | none => simp [K, nodes, epairs, D, hbf] at hsol
    | some res =>
      simp only [K, nodes, epairs, D, hbf, Option.map_some, Option.some.injEq] at hsol
      obtain ⟨hwalk, hwt, -⟩ := bfSolve_sound hbf
      set fwd := res.2.reverse
      set F := I.edgeFinset L
      have hF_mem : ∀ j : Fin I.edges.length, j ∈ F ↔
          ∃ idx ∈ fwd, ∃ hidx : idx < epairs.length,
            j ∈ I.edgeFinset (epairs[idx]'hidx).2 := by
        intro j
        dsimp only [F]
        rw [← hsol, ActivationInstance.edgeFinset_normalizeEdges,
          ActivationInstance.mem_edgeFinset, List.mem_flatMap]
        constructor
        · rintro ⟨idx, hidx_f, hj_mem⟩
          rw [List.mem_filter, decide_eq_true_eq] at hidx_f
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_f.2] at hj_mem
          exact ⟨idx, hidx_f.1, hidx_f.2, I.mem_edgeFinset.2 hj_mem⟩
        · rintro ⟨idx, hidx_fwd, hidx_lt, hj_f⟩
          refine ⟨idx, List.mem_filter.2 ⟨hidx_fwd, decide_eq_true hidx_lt⟩, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]
          exact I.mem_edgeFinset.1 hj_f
      -- Feasibility via edge-Menger (`hasTwoEdgeDisjointPaths_iff_no_bridge`)
      have hnodes_def : levelNodes I = nodes := rfl
      have hK_def : nodes.length = K := rfl
      have hfeas : I.IsFeasibleTwoEDP hI F := by
        rw [I.isFeasibleTwoEDP_iff,
          hasTwoEdgeDisjointPaths_iff_no_bridge (fun h => hI.s_ne_t (congrArg Fin.val h))]
        have hreach_gen : ∀ (S : Set (Fin I.edges.length)),
            (S = ∅ ∨ ∃ eDel, S = {eDel}) →
            ∀ {u : ℕ} (w : List ℕ), D.IsDirWalk u (K + 1) w →
            (∀ idx ∈ w, idx ∈ fwd) →
            (u = K →
              ((I.toGraph (F : Set _)).deleteEdges S).Reachable
                (I.srcFin hI) (I.dstFin hI)) ∧
            (∀ v_u : Fin I.numVerts, u < K → (nodes.getD u (0, 0)).1 = v_u.val →
              ((I.toGraph (F : Set _)).deleteEdges S).Reachable v_u (I.dstFin hI)) := by
          intro S hS u w hw hsub
          induction w generalizing u with
          | nil =>
            rcases WDigraph.isDirWalk_nil.1 hw with ⟨rfl, _⟩
            exact ⟨fun h => by omega, fun _ hlt _ => by omega⟩
          | cons idx rest ih =>
            rcases WDigraph.isDirWalk_cons.1 hw with ⟨hidx, hsrc, -, -, hrest⟩
            have hidx_ep : idx < epairs.length := by simpa [D] using hidx
            have hmem_fwd : idx ∈ fwd := hsub idx List.mem_cons_self
            have hrest_sub : ∀ j ∈ rest, j ∈ fwd := fun j hj => hsub j (List.mem_cons_of_mem _ hj)
            have hde_eq : D.edges[idx]'hidx = (epairs[idx]'hidx_ep).1 := by
              change (epairs.map Prod.fst)[idx]'hidx = _; rw [List.getElem_map]
            have hsp := edpEdgePairs_spec htwoDP hI (List.getElem_mem hidx_ep)
            simp only [List.get_eq_getElem, hnodes_def, hK_def] at hsp
            rw [hde_eq] at hsrc hrest
            have ih' := ih hrest hrest_sub
            constructor
            · intro huK
              rcases hsp with ⟨_, hdst_lt, hdst_s, _, _⟩ | ⟨hsrc_lt, _, _, _, _⟩ |
                  ⟨hsrc_lt, _, _⟩
              · exact ih'.2 (I.srcFin hI) hdst_lt hdst_s
              · omega
              · omega
            · intro v_u hu_lt hvu
              rcases hsp with ⟨hsrcK, _, _, _, _⟩ | ⟨_, _, hsrc_t, _, _⟩ |
                  ⟨_, hdst_lt, hu_lt', hv_lt', _, h2dp_blk, _, _, _⟩
              · omega
              · have heq : v_u = I.dstFin hI := Fin.ext (hvu.symm.trans (hsrc ▸ hsrc_t))
                rw [heq]
                exact Graph.Reachable.refl (by simp)
              · have hv_eq : v_u = ⟨(nodes.getD (epairs[idx]'hidx_ep).1.src (0, 0)).1, hu_lt'⟩ :=
                  Fin.ext (by dsimp only; rw [← hvu, hsrc])
                have hblk_edp : HasTwoEdgeDisjointPaths
                    (I.toGraph (I.edgeFinset (epairs[idx]'hidx_ep).2 : Set _))
                    ⟨(nodes.getD (epairs[idx]'hidx_ep).1.src (0, 0)).1, hu_lt'⟩
                    ⟨(nodes.getD (epairs[idx]'hidx_ep).1.dst (0, 0)).1, hv_lt'⟩ :=
                  h2dp_blk.toEdgeDisjoint
                have hblk_del :
                    ((I.toGraph (I.edgeFinset (epairs[idx]'hidx_ep).2 : Set _)).deleteEdges
                      S).Reachable
                    ⟨(nodes.getD (epairs[idx]'hidx_ep).1.src (0, 0)).1, hu_lt'⟩
                    ⟨(nodes.getD (epairs[idx]'hidx_ep).1.dst (0, 0)).1, hv_lt'⟩ := by
                  rcases hS with rfl | ⟨eDel, rfl⟩
                  · rw [Graph.deleteEdges_empty]
                    obtain ⟨p1, -, -, -, -⟩ := hasTwoEdgeDisjointPaths_iff.1 hblk_edp
                    exact p1.reachable (by simp)
                  · exact hblk_edp.reachable_deleteEdges (by simp) eDel
                have hsub_F : I.edgeFinset (epairs[idx]'hidx_ep).2 ⊆ F := fun j hj =>
                  (hF_mem j).2 ⟨idx, hmem_fwd, hidx_ep, hj⟩
                have hle_del :
                    (I.toGraph (I.edgeFinset (epairs[idx]'hidx_ep).2 : Set _)).deleteEdges
                      S ≤ (I.toGraph (F : Set _)).deleteEdges S :=
                  Graph.deleteEdges_mono_left (I.toGraph_mono (Finset.coe_subset.2 hsub_F)) S
                obtain ⟨wb, -⟩ := hblk_del.exists_isPath
                have hstep_reach : ((I.toGraph (F : Set _)).deleteEdges S).Reachable
                    v_u ⟨(nodes.getD (epairs[idx]'hidx_ep).1.dst (0, 0)).1, hv_lt'⟩ := by
                  rw [hv_eq]
                  exact (wb.mapLe hle_del).reachable (by simp)
                exact hstep_reach.trans
                  (ih'.2 ⟨(nodes.getD (epairs[idx]'hidx_ep).1.dst (0, 0)).1, hv_lt'⟩ hdst_lt rfl)
        refine ⟨?_, fun eDel => (hreach_gen {eDel} (Or.inr ⟨eDel, rfl⟩) fwd hwalk
          (fun _ h => h)).1 rfl⟩
        have h0 := (hreach_gen ∅ (Or.inl rfl) fwd hwalk (fun _ h => h)).1 rfl
        rwa [Graph.deleteEdges_empty] at h0
      -- Cost bound `I.actCost F ≤ D.walkWeight fwd` via explicit level assignment
      let contrib (w : Fin I.numVerts) (idx : ℕ) : ℕ :=
        if hidx : idx < epairs.length then
          let we := (epairs[idx]'hidx).1
          let origL := (epairs[idx]'hidx).2
          if we.src = K ∧ we.dst < K then
            if (nodes.getD we.dst (0, 0)).1 = w.val then (nodes.getD we.dst (0, 0)).2 else 0
          else if we.src < K ∧ we.dst < K then
            let u := (nodes.getD we.src (0, 0)).1
            let v := (nodes.getD we.dst (0, 0)).1
            if w.val = v then (nodes.getD we.dst (0, 0)).2
            else if w.val ≠ u then I.levelAt (I.edgeFinset origL) w
            else 0
          else 0
        else 0
      let l_assign (w : Fin I.numVerts) : ℕ := (fwd.map (contrib w)).sum
      have hpaid_dst : ∀ (j : ℕ), j ∈ fwd → (hj : j < D.edges.length) →
          (D.edges[j]'hj).dst < K →
          ∀ w : Fin I.numVerts, (nodes.getD (D.edges[j]'hj).dst (0, 0)).1 = w.val →
          (nodes.getD (D.edges[j]'hj).dst (0, 0)).2 ≤ l_assign w := by
        intro j hj_mem hj_lt hjd w hdw
        have hj_ep : j < epairs.length := by simpa [D] using hj_lt
        have hde_eq : D.edges[j]'hj_lt = (epairs[j]'hj_ep).1 := by
          change (epairs.map Prod.fst)[j]'hj_lt = _; rw [List.getElem_map]
        have hsp := edpEdgePairs_spec htwoDP hI (List.getElem_mem hj_ep)
        simp only [List.get_eq_getElem, hnodes_def, hK_def] at hsp
        rw [hde_eq] at hjd hdw ⊢
        have hle_sum : contrib w j ≤ l_assign w :=
          List.le_sum_of_mem (List.mem_map.2 ⟨j, hj_mem, rfl⟩)
        have hcon : contrib w j = (nodes.getD (epairs[j]'hj_ep).1.dst (0, 0)).2 := by
          dsimp only [contrib]
          simp only [hj_ep, ↓reduceDIte]
          rcases hsp with ⟨hsrcK, _, _, _, _⟩ | ⟨_, hdstK1, _, _, _⟩ | ⟨hsrc_lt, _, _⟩
          · simp only [hsrcK, hjd, and_self, ↓reduceIte, hdw]
          · omega
          · have hsrc_neK : (epairs[j]'hj_ep).1.src ≠ K := by omega
            simp only [hsrc_neK, false_and, ↓reduceIte, hsrc_lt, hjd, and_self, hdw.symm]
        omega
      have hact : I.Activates l_assign F := by
        rw [I.activates_iff_levelAt_le]
        intro w
        rw [I.levelAt_le_iff]
        intro j hjF
        obtain ⟨idx, hidx_fwd, hidx_ep, hj_idx⟩ := (hF_mem j).1 hjF
        have hidx_lt : idx < D.edges.length := by simpa [D] using hidx_ep
        have hde_eq : D.edges[idx]'hidx_lt = (epairs[idx]'hidx_ep).1 := by
          change (epairs.map Prod.fst)[idx]'hidx_lt = _; rw [List.getElem_map]
        have hsp := edpEdgePairs_spec htwoDP hI (List.getElem_mem hidx_ep)
        simp only [List.get_eq_getElem, hnodes_def, hK_def] at hsp
        rcases hsp with ⟨_, _, _, _, hnil⟩ | ⟨_, _, _, _, hnil⟩ |
            ⟨hsrc_lt, hdst_lt, hu_lt, hv_lt, huv, _, hlu, hlv, _⟩
        · rw [hnil] at hj_idx; simp at hj_idx
        · rw [hnil] at hj_idx; simp at hj_idx
        · set u := (nodes.getD (epairs[idx]'hidx_ep).1.src (0, 0)).1
          set v := (nodes.getD (epairs[idx]'hidx_ep).1.dst (0, 0)).1
          by_cases hwv : w.val = v
          · have h1 : I.edges[j].costAt v ≤ I.levelAt (I.edgeFinset (epairs[idx]'hidx_ep).2)
                ⟨v, hv_lt⟩ := I.costAt_le_levelAt hj_idx ⟨v, hv_lt⟩
            have hpaid := hpaid_dst idx hidx_fwd hidx_lt (hde_eq.symm ▸ hdst_lt) w
              (by rw [hde_eq]; exact hwv.symm)
            rw [hde_eq] at hpaid
            rw [hwv]
            exact h1.trans (hlv.trans hpaid)
          · by_cases hwu : w.val = u
            · -- Find predecessor edge `ip ∈ fwd` entering `(epairs[idx]).1.src`
              have hprev : ∃ ip ∈ fwd, ∃ hp : ip < D.edges.length,
                  (D.edges[ip]'hp).dst = (epairs[idx]'hidx_ep).1.src := by
                have hfind : ∀ {a : ℕ} (w' : List ℕ), D.IsDirWalk a (K + 1) w' →
                    idx ∈ w' → a ≠ (epairs[idx]'hidx_ep).1.src →
                    ∃ ip ∈ w', ∃ hp : ip < D.edges.length,
                      (D.edges[ip]'hp).dst = (epairs[idx]'hidx_ep).1.src := by
                  intro a w' hw' hm hne
                  induction w' generalizing a with
                  | nil => simp at hm
                  | cons r rest ihr =>
                    rcases WDigraph.isDirWalk_cons.1 hw' with ⟨hr, hrsrc, -, -, hrest⟩
                    rcases List.mem_cons.1 hm with rfl | hmr
                    · exact (hne (by rw [← hde_eq]; exact hrsrc.symm)).elim
                    · by_cases hrd : (D.edges[r]'hr).dst = (epairs[idx]'hidx_ep).1.src
                      · exact ⟨r, List.mem_cons_self, hr, hrd⟩
                      · obtain ⟨ip, hip, hplt, hpd⟩ := ihr hrest hmr hrd
                        exact ⟨ip, List.mem_cons_of_mem _ hip, hplt, hpd⟩
                exact hfind fwd hwalk hidx_fwd (by omega)
              obtain ⟨ip, hip_fwd, hip_lt, hip_dst⟩ := hprev
              have h1 : I.edges[j].costAt u ≤ I.levelAt (I.edgeFinset (epairs[idx]'hidx_ep).2)
                  ⟨u, hu_lt⟩ := I.costAt_le_levelAt hj_idx ⟨u, hu_lt⟩
              have h2 := hpaid_dst ip hip_fwd hip_lt (hip_dst ▸ hsrc_lt) w
                (hip_dst ▸ hwu.symm)
              rw [hip_dst] at h2
              rw [hwu]
              exact h1.trans (hlu.trans h2)
            · have hle_sum : contrib w idx ≤ l_assign w :=
                List.le_sum_of_mem (List.mem_map.2 ⟨idx, hidx_fwd, rfl⟩)
              have hcon : contrib w idx = I.levelAt (I.edgeFinset (epairs[idx]'hidx_ep).2) w := by
                dsimp only [contrib]
                have hsrc_neK : (epairs[idx]'hidx_ep).1.src ≠ K := by omega
                simp only [hidx_ep, ↓reduceDIte, hsrc_neK, false_and, ↓reduceIte, hsrc_lt, hdst_lt,
                  and_self]
                change (if w.val = v then _ else if w.val ≠ u then
                  I.levelAt (I.edgeFinset (epairs[idx]'hidx_ep).2) w else 0) = _
                simp only [hwv, hwu, ne_eq, not_false_eq_true, ↓reduceIte]
              exact (I.costAt_le_levelAt hj_idx w).trans (hcon ▸ hle_sum)
      have hsum_l : ∑ w : Fin I.numVerts, l_assign w ≤ D.walkWeight fwd := by
        have hswap : ∑ w : Fin I.numVerts, l_assign w =
            (fwd.map fun idx => ∑ w : Fin I.numVerts, contrib w idx).sum := by
          dsimp only [l_assign]
          clear hact hpaid_dst hfeas hwalk hwt
          induction fwd with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        rw [hswap]
        clear hswap hact hpaid_dst hfeas hwalk hwt
        induction fwd with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, WDigraph.walkWeight_cons]
          refine Nat.add_le_add ?_ ih
          by_cases ha_ep : a < epairs.length
          · have ha_lt : a < D.edges.length := by simpa [D] using ha_ep
            have hde_eq : D.edges[a]'ha_lt = (epairs[a]'ha_ep).1 := by
              change (epairs.map Prod.fst)[a]'ha_lt = _; rw [List.getElem_map]
            have hgetD : D.edges.getD a defaultWEdge = (epairs[a]'ha_ep).1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt, hde_eq]; rfl
            rw [hgetD]
            have hsp := edpEdgePairs_spec htwoDP hI (List.getElem_mem ha_ep)
            simp only [List.get_eq_getElem, hnodes_def, hK_def] at hsp
            rcases hsp with ⟨hsrcK, hdst_lt, hdst_s, hwt_eq, _⟩ |
                ⟨hsrc_lt, hdstK1, _, _, _⟩ |
                ⟨hsrc_lt, hdst_lt, hu_lt, hv_lt, huv, _, _, _, hmid_wt⟩
            · -- Source edge: only `w = I.srcFin hI` contributes
              have hsingle : ∑ w : Fin I.numVerts, contrib w a = contrib (I.srcFin hI) a := by
                refine Finset.sum_eq_single (I.srcFin hI) (fun w _ hne => ?_)
                  (fun h => (h (Finset.mem_univ _)).elim)
                dsimp only [contrib]
                simp only [ha_ep, ↓reduceDIte, hsrcK, hdst_lt, and_self, ↓reduceIte, hdst_s]
                have : I.s ≠ w.val := fun heq => hne (Fin.ext heq.symm)
                simp only [this, ↓reduceIte]
              rw [hsingle]
              dsimp only [contrib]
              simp only [ha_ep, ↓reduceDIte, hsrcK, hdst_lt, and_self, ↓reduceIte, hdst_s,
                ActivationInstance.val_srcFin, hwt_eq, le_rfl]
            · -- Sink edge: every `w` contributes `0`
              have hzero : ∑ w : Fin I.numVerts, contrib w a = 0 := by
                refine Finset.sum_eq_zero fun w _ => ?_
                dsimp only [contrib]
                have h1 : ¬ ((epairs[a]'ha_ep).1.src = K ∧ (epairs[a]'ha_ep).1.dst < K) := by omega
                have h2 : ¬ ((epairs[a]'ha_ep).1.src < K ∧ (epairs[a]'ha_ep).1.dst < K) := by omega
                simp only [ha_ep, ↓reduceDIte, h1, h2, ↓reduceIte]
              omega
            · -- Middle edge: `v` contributes `l_v`, `u` contributes `0`, rest `I.levelAt origL w`
              set u := (nodes.getD (epairs[a]'ha_ep).1.src (0, 0)).1
              set v := (nodes.getD (epairs[a]'ha_ep).1.dst (0, 0)).1
              set l_v := (nodes.getD (epairs[a]'ha_ep).1.dst (0, 0)).2
              have hsrc_neK : (epairs[a]'ha_ep).1.src ≠ K := by omega
              have hsplit_v : ∑ w : Fin I.numVerts, contrib w a =
                  contrib ⟨v, hv_lt⟩ a +
                  ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts => w.val ≠ u ∧ w.val ≠ v),
                    contrib w a := by
                have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun w : Fin I.numVerts => w.val = u ∨ w.val = v) (fun w => contrib w a)).symm
                have hpair_set : Finset.univ.filter (fun w : Fin I.numVerts =>
                    w.val = u ∨ w.val = v) = {⟨u, hu_lt⟩, ⟨v, hv_lt⟩} := by
                  ext w; simp [Fin.ext_iff]
                rw [hpair_set, Finset.sum_pair (fun h => huv (congrArg Fin.val h))] at h1
                have hu_zero : contrib ⟨u, hu_lt⟩ a = 0 := by
                  dsimp only [contrib]
                  simp only [ha_ep, ↓reduceDIte, hsrc_neK, false_and, ↓reduceIte, hsrc_lt, hdst_lt,
                    and_self]
                  change (if u = v then l_v else if u ≠ u then _ else 0) = 0
                  simp only [huv, ne_eq, not_true_eq_false, ↓reduceIte]
                rw [hu_zero, Nat.zero_add] at h1
                have hflt_eq :
                    Finset.univ.filter (fun w : Fin I.numVerts => ¬ (w.val = u ∨ w.val = v)) =
                    Finset.univ.filter (fun w : Fin I.numVerts => w.val ≠ u ∧ w.val ≠ v) := by
                  ext w; simp [not_or]
                rw [hflt_eq] at h1
                exact h1
              rw [hsplit_v]
              have hv_val : contrib ⟨v, hv_lt⟩ a = l_v := by
                dsimp only [contrib]
                simp only [ha_ep, ↓reduceDIte, hsrc_neK, false_and, ↓reduceIte, hsrc_lt, hdst_lt,
                  and_self]
                change (if v = v then l_v else _) = l_v
                simp only [↓reduceIte]
              have hrest_eq : ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts =>
                    w.val ≠ u ∧ w.val ≠ v), contrib w a =
                  ∑ w ∈ Finset.univ.filter (fun w : Fin I.numVerts => w.val ≠ u ∧ w.val ≠ v),
                    I.levelAt (I.edgeFinset (epairs[a]'ha_ep).2) w := by
                refine Finset.sum_congr rfl fun w hw => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
                dsimp only [contrib]
                simp only [ha_ep, ↓reduceDIte, hsrc_neK, false_and, ↓reduceIte, hsrc_lt, hdst_lt,
                  and_self]
                change (if w.val = v then l_v else if w.val ≠ u then
                  I.levelAt (I.edgeFinset (epairs[a]'ha_ep).2) w else 0) = _
                simp only [hw.2, hw.1, ne_eq, not_false_eq_true, ↓reduceIte]
              rw [hv_val, hrest_eq]
              exact hmid_wt
          · have hzero : ∑ w : Fin I.numVerts, contrib w a = 0 := by
              refine Finset.sum_eq_zero fun w _ => ?_
              dsimp only [contrib]; simp only [ha_ep, ↓reduceDIte]
            omega
      have hcost_le : I.actCost F ≤ res.1 := by
        have hmin := (I.min_levelAssignment_eq_actCost F).2 l_assign hact
        omega
      refine ⟨hfeas, fun Fstar hFstar => ?_⟩
      obtain ⟨l_ch, hwalk_ch, hwt_ch⟩ := hforward Fstar hFstar
      obtain ⟨d', rp', hbf', hd'⟩ := bfSolve_complete hwalk_ch
      rw [hbf] at hbf'
      rcases Option.some.inj hbf' with ⟨rfl, rfl⟩
      have h1 := Nat.mul_le_mul_left q (hcost_le.trans hd')
      exact h1.trans hwt_ch
  · intro hnone Fstar hFstar
    obtain ⟨l_ch, hwalk_ch, -⟩ := hforward Fstar hFstar
    obtain ⟨d, rp, hbf, -⟩ := bfSolve_complete hwalk_ch
    unfold approxTwoEDPFromTwoDP at hnone
    simp [K, nodes, epairs, D, hbf] at hnone

/-! ### Polynomial-time certificate for `approxTwoEDPFromTwoDP` -/

private abbrev encNode : (ℕ × ℕ) ↪ List Bool := encPair encUnary encNat
private abbrev encNodeIdx : ((ℕ × ℕ) × ℕ) ↪ List Bool := encPair encNode encUnary
private abbrev encWEdgePair : (WDigraphEdge × List ℕ) ↪ List Bool :=
  encPair encWDigraphEdge encEdgeList

private theorem computableInPolyTime_edpSrcPairs :
    ComputableInPolyTime edpSrcPairs encActivationInstance (encList encWEdgePair) := by
  unfold edpSrcPairs
  dsimp only
  have hK : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).length)
      encActivationInstance encUnary :=
    (ComputableInPolyTime.length encNode).comp computableInPolyTime_levelNodes
  have hnz : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).zipIdx)
      encActivationInstance (encList encNodeIdx) :=
    (ComputableInPolyTime.zipIdx encNode).comp computableInPolyTime_levelNodes
  have hb : ComputableInPolyTime
      (fun r : ActivationInstance × ((ℕ × ℕ) × ℕ) =>
        if r.2.1.1 == r.1.s then [(⟨(levelNodes r.1).length, r.2.2, r.2.1.2, 0⟩, [])] else [])
      (encPair encActivationInstance encNodeIdx) (encList encWEdgePair) := by
    have h1 := fst encActivationInstance encNodeIdx
    have h2 := snd encActivationInstance encNodeIdx
    have hcond := unary_beq ((fst encUnary encNat).comp ((fst encNode encUnary).comp h2))
      (encActivationInstance_s_polyTime h1)
    have hedge := encWDigraphEdge_mk_polyTime (hK.comp h1) ((snd encNode encUnary).comp h2)
      ((snd encUnary encNat).comp ((fst encNode encUnary).comp h2)) (const 0)
    exact ite' hcond (cons' (hedge.prod (const [])) (const [])) (const [])
  exact flatMapWith hb id' hnz

private theorem computableInPolyTime_edpDstPairs :
    ComputableInPolyTime edpDstPairs encActivationInstance (encList encWEdgePair) := by
  unfold edpDstPairs
  dsimp only
  have hK : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).length)
      encActivationInstance encUnary :=
    (ComputableInPolyTime.length encNode).comp computableInPolyTime_levelNodes
  have hnz : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).zipIdx)
      encActivationInstance (encList encNodeIdx) :=
    (ComputableInPolyTime.zipIdx encNode).comp computableInPolyTime_levelNodes
  have hb : ComputableInPolyTime
      (fun r : ActivationInstance × ((ℕ × ℕ) × ℕ) =>
        if r.2.1.1 == r.1.t then [(⟨r.2.2, (levelNodes r.1).length + 1, 0, 0⟩, [])] else [])
      (encPair encActivationInstance encNodeIdx) (encList encWEdgePair) := by
    have h1 := fst encActivationInstance encNodeIdx
    have h2 := snd encActivationInstance encNodeIdx
    have hcond := unary_beq ((fst encUnary encNat).comp ((fst encNode encUnary).comp h2))
      (encActivationInstance_t_polyTime h1)
    have hK1 := unary_add.comp ((hK.comp h1).prod (const 1))
    have hedge := encWDigraphEdge_mk_polyTime ((snd encNode encUnary).comp h2) hK1
      (const 0) (const 0)
    exact ite' hcond (cons' (hedge.prod (const [])) (const [])) (const [])
  exact flatMapWith hb id' hnz

private theorem computableInPolyTime_edpMidStep
    {twoDPSolve : ActivationInstance → Option (List ℕ)}
    (htwoDP : ComputableInPolyTime twoDPSolve encActivationInstance encOptEdgeList) :
    ComputableInPolyTime
      (fun r : (ActivationInstance × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        edpMidStep twoDPSolve r.1.1 r.1.2 r.2)
      (encPair (encPair encActivationInstance encNodeIdx) encNodeIdx)
      (encList encWEdgePair) := by
  unfold edpMidStep
  dsimp only
  let encEP := encPair encActivationEdge encUnary
  let encR := encPair (encPair encActivationInstance encNodeIdx) encNodeIdx
  have hI : ComputableInPolyTime (fun r => r.1.1) encR encActivationInstance :=
    (fst encActivationInstance encNodeIdx).comp (fst _ encNodeIdx)
  have ha : ComputableInPolyTime (fun r => r.1.2) encR encNodeIdx :=
    (snd encActivationInstance encNodeIdx).comp (fst _ encNodeIdx)
  have hb : ComputableInPolyTime (fun r => r.2) encR encNodeIdx := snd _ encNodeIdx
  have hu : ComputableInPolyTime (fun r => r.1.2.1.1) encR encUnary :=
    (fst encUnary encNat).comp ((fst encNode encUnary).comp ha)
  have hlu : ComputableInPolyTime (fun r => r.1.2.1.2) encR encNat :=
    (snd encUnary encNat).comp ((fst encNode encUnary).comp ha)
  have hia : ComputableInPolyTime (fun r => r.1.2.2) encR encUnary :=
    (snd encNode encUnary).comp ha
  have hv : ComputableInPolyTime (fun r => r.2.1.1) encR encUnary :=
    (fst encUnary encNat).comp ((fst encNode encUnary).comp hb)
  have hlv : ComputableInPolyTime (fun r => r.2.1.2) encR encNat :=
    (snd encUnary encNat).comp ((fst encNode encUnary).comp hb)
  have hib : ComputableInPolyTime (fun r => r.2.2) encR encUnary :=
    (snd encNode encUnary).comp hb
  have hcond := unary_beq hu hv
  have hpairs : ComputableInPolyTime
      (fun r => zeroEndsPairs r.1.1 r.1.2.1.1 r.2.1.1 r.1.2.1.2 r.2.1.2) encR (encList encEP) :=
    computableInPolyTime_zeroEndsPairs.comp (hI.prod ((hu.prod hv).prod (hlu.prod hlv)))
  have hIuv : ComputableInPolyTime
      (fun r => (⟨r.1.1.numVerts,
        (zeroEndsPairs r.1.1 r.1.2.1.1 r.2.1.1 r.1.2.1.2 r.2.1.2).map Prod.fst,
        r.1.2.1.1, r.2.1.1⟩ : ActivationInstance))
      encR encActivationInstance :=
    encActivationInstance_mk_polyTime
      (encActivationInstance_numVerts_polyTime hI)
      ((ComputableInPolyTime.map (fst encActivationEdge encUnary)).comp hpairs)
      hu hv
  have hsol := htwoDP.comp hIuv
  have hbody : ComputableInPolyTime
      (fun q : ((ActivationInstance × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) × List ℕ =>
        let r := q.1
        let L_sub := q.2
        let pairs := zeroEndsPairs r.1.1 r.1.2.1.1 r.2.1.1 r.1.2.1.2 r.2.1.2
        let I_uv : ActivationInstance := ⟨r.1.1.numVerts, pairs.map Prod.fst, r.1.2.1.1, r.2.1.1⟩
        let w_uv := I_uv.actCostList L_sub + r.2.1.2
        let origL := liftZeroEnds r.1.1 pairs L_sub
        [(⟨r.1.2.2, r.2.2, w_uv, 0⟩, origL)])
      (encPair encR encEdgeList) (encList encWEdgePair) := by
    let encQ := encPair encR encEdgeList
    have hq1 : ComputableInPolyTime (fun q => q.1) encQ encR := fst encR encEdgeList
    have hL : ComputableInPolyTime (fun q => q.2) encQ encEdgeList := snd encR encEdgeList
    have hcost := computableInPolyTime_actCostList.comp ((hIuv.comp hq1).prod hL)
    have hw := binary_add.comp (hcost.prod (hlv.comp hq1))
    have hedge := encWDigraphEdge_mk_polyTime (hia.comp hq1) (hib.comp hq1) hw (const 0)
    have horigL := computableInPolyTime_liftZeroEnds.comp
      (((hI.comp hq1).prod (hpairs.comp hq1)).prod hL)
    exact cons' (hedge.prod horigL) (const [])
  exact ite' hcond (const []) (optionElimWithInput hsol (const []) hbody)

private theorem computableInPolyTime_edpEdgePairs
    {twoDPSolve : ActivationInstance → Option (List ℕ)}
    (htwoDP : ComputableInPolyTime twoDPSolve encActivationInstance encOptEdgeList) :
    ComputableInPolyTime (edpEdgePairs twoDPSolve) encActivationInstance
      (encList encWEdgePair) := by
  unfold edpEdgePairs edpMidPairs
  have hnz : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).zipIdx)
      encActivationInstance (encList encNodeIdx) :=
    (ComputableInPolyTime.zipIdx encNode).comp computableInPolyTime_levelNodes
  have hmid1 : ComputableInPolyTime
      (fun q : ActivationInstance × ((ℕ × ℕ) × ℕ) =>
        (levelNodes q.1).zipIdx.flatMap fun b => edpMidStep twoDPSolve q.1 q.2 b)
      (encPair encActivationInstance encNodeIdx) (encList encWEdgePair) :=
    flatMapWith (computableInPolyTime_edpMidStep htwoDP) id'
      (hnz.comp (fst encActivationInstance encNodeIdx))
  have hmid : ComputableInPolyTime
      (fun I : ActivationInstance =>
        (levelNodes I).zipIdx.flatMap fun a =>
          (levelNodes I).zipIdx.flatMap fun b => edpMidStep twoDPSolve I a b)
      encActivationInstance (encList encWEdgePair) :=
    flatMapWith hmid1 id' hnz
  exact (ComputableInPolyTime.listAppend encWEdgePair).comp
    (((ComputableInPolyTime.listAppend encWEdgePair).comp
      (computableInPolyTime_edpSrcPairs.prod computableInPolyTime_edpDstPairs)).prod hmid)

/-- Polynomial-time Turing reduction certificate for `approxTwoEDPFromTwoDP`. -/
theorem computableInPolyTime_approxTwoEDPFromTwoDP
    {twoDPSolve : ActivationInstance → Option (List ℕ)}
    (htwoDP : ComputableInPolyTime twoDPSolve encActivationInstance encOptEdgeList) :
    ComputableInPolyTime (approxTwoEDPFromTwoDP twoDPSolve)
      encActivationInstance encOptEdgeList := by
  unfold approxTwoEDPFromTwoDP
  dsimp only
  have hK : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).length)
      encActivationInstance encUnary :=
    (ComputableInPolyTime.length encNode).comp computableInPolyTime_levelNodes
  have hK1 : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).length + 1)
      encActivationInstance encUnary := unary_add.comp (hK.prod (const 1))
  have hK2 : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).length + 2)
      encActivationInstance encUnary := unary_add.comp (hK.prod (const 2))
  have hep := computableInPolyTime_edpEdgePairs htwoDP
  have hD : ComputableInPolyTime
      (fun I : ActivationInstance =>
        (⟨(levelNodes I).length + 2, (edpEdgePairs twoDPSolve I).map Prod.fst⟩ : WDigraph))
      encActivationInstance encWDigraph :=
    encWDigraph_mk_polyTime hK2
      ((ComputableInPolyTime.map (fst encWDigraphEdge encEdgeList)).comp hep)
  have hbf := computableInPolyTime_bfSolve.comp ((hD.prod hK).prod hK1)
  have hbody : ComputableInPolyTime
      (fun q : ActivationInstance × (ℕ × List ℕ) =>
        let epairs := edpEdgePairs twoDPSolve q.1
        let fwd := q.2.2.reverse
        let raw :=
          (fwd.filter fun idx => decide (idx < epairs.length)).flatMap fun idx =>
            (epairs.getD idx (defaultWEdge, [])).2
        q.1.normalizeEdges raw)
      (encPair encActivationInstance (encPair encNat encEdgeList)) encEdgeList := by
    let encQ := encPair encActivationInstance (encPair encNat encEdgeList)
    have hI : ComputableInPolyTime (fun q => q.1) encQ encActivationInstance :=
      fst encActivationInstance (encPair encNat encEdgeList)
    have hfwd : ComputableInPolyTime (fun q => q.2.2.reverse) encQ encEdgeList :=
      (ComputableInPolyTime.listReverse encUnary).comp
        ((snd encNat encEdgeList).comp (snd encActivationInstance (encPair encNat encEdgeList)))
    have hepQ := hep.comp hI
    have hfilt : ComputableInPolyTime
        (fun q => q.2.2.reverse.filter fun idx =>
          decide (idx < (edpEdgePairs twoDPSolve q.1).length))
        encQ encEdgeList :=
      filterWith
        (unary_lt' (snd (encList encWEdgePair) encUnary)
          ((ComputableInPolyTime.length encWEdgePair).comp (fst (encList encWEdgePair) encUnary)))
        hepQ hfwd
    have hraw : ComputableInPolyTime
        (fun q => (q.2.2.reverse.filter fun idx =>
            decide (idx < (edpEdgePairs twoDPSolve q.1).length)).flatMap fun idx =>
          ((edpEdgePairs twoDPSolve q.1).getD idx (defaultWEdge, [])).2)
        encQ encEdgeList :=
      flatMapWith
        ((snd encWDigraphEdge encEdgeList).comp
          (listGetDWithInput (fst (encList encWEdgePair) encUnary)
            (snd (encList encWEdgePair) encUnary) (defaultWEdge, [])))
        hepQ hfilt
    exact computableInPolyTime_normalizeEdges.comp (hI.prod hraw)
  exact optionMapWithInput hbf hbody

/-! ### Lemma 2 and Theorem 1 -/

/-- **Lemma 2 (`\label{l:SM}`, lines 216–218, Alqahtani & Erlebach / Srinivas & Modiano)**:
If *Activation 2-DP* admits a polynomial-time `(p/q)`-approximation (`q ≤ p`), then so does
*Activation 2-EDP*. -/
theorem admitsPolyTimeApproxTwoEDP_of_twoDP {p q : ℕ} (hqp : q ≤ p) :
    AdmitsPolyTimeApproxTwoDP p q → AdmitsPolyTimeApproxTwoEDP p q := by
  intro h2dp
  obtain ⟨twoDPSolve, hpoly, hspec⟩ := (admitsPolyTimeApproxTwoDP_iff p q).1 h2dp
  exact (admitsPolyTimeApproxTwoEDP_iff p q).2
    ⟨approxTwoEDPFromTwoDP twoDPSolve,
      computableInPolyTime_approxTwoEDPFromTwoDP hpoly,
      fun _ hI => approxTwoEDPFromTwoDP_spec hqp hspec hI⟩

/-- **Theorem 1 (`\label{t1}`, lines 232–234)**: *Activation 2-DP Augmentation* admits an exact
polynomial-time algorithm, and both *Activation 2-DP* and *Activation 2-EDP* admit
polynomial-time `1.5`-approximation (`3/2`) algorithms. -/
theorem theorem_1 :
    AdmitsPolyTimeExactAug ∧
    AdmitsPolyTimeApproxTwoDP 3 2 ∧
    AdmitsPolyTimeApproxTwoEDP 3 2 := by
  have hAug : AdmitsPolyTimeExactAug := admitsPolyTimeExactAug
  have hTwoDP : AdmitsPolyTimeApproxTwoDP 3 2 := admitsPolyTimeApproxTwoDP_of_aug hAug
  have hTwoEDP : AdmitsPolyTimeApproxTwoEDP 3 2 :=
    admitsPolyTimeApproxTwoEDP_of_twoDP (by omega) hTwoDP
  exact ⟨hAug, hTwoDP, hTwoEDP⟩

/-! ### Non-degenerate intended-domain joint-hypothesis non-vacuity witnesses -/

/-- Concrete 4-vertex diamond `ActivationInstance` with non-zero asymmetric activation costs
witnessing joint non-vacuity of `ActivationInstance.Valid`, `IsFeasibleTwoDP`, and
`IsFeasibleTwoEDP`. -/
abbrev diamondActivationInstance : ActivationInstance :=
  ⟨4, [⟨0, 1, 2, 3⟩, ⟨1, 3, 4, 1⟩, ⟨0, 2, 5, 2⟩, ⟨2, 3, 1, 6⟩], 0, 3⟩

/-- Joint non-vacuity witness for *Activation 2-DP* and *Activation 2-EDP* on a 4-vertex
non-degenerate diamond instance with asymmetric activation costs. -/
theorem nonvacuity_activation_diamond :
    ∃ hI : diamondActivationInstance.Valid,
      ∃ F : Finset (Fin diamondActivationInstance.edges.length),
        diamondActivationInstance.IsFeasibleTwoDP hI F ∧
        diamondActivationInstance.IsFeasibleTwoEDP hI F ∧
        diamondActivationInstance.actCost F = 17 := by
  have hI : diamondActivationInstance.Valid := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  have h2dp : diamondActivationInstance.IsFeasibleTwoDP hI Finset.univ := by
    rw [diamondActivationInstance.isFeasibleTwoDP_iff]
    have hsrc : diamondActivationInstance.srcFin hI = ⟨0, by decide⟩ := Fin.ext rfl
    have hdst : diamondActivationInstance.dstFin hI = ⟨3, by decide⟩ := Fin.ext rfl
    rw [hsrc, hdst, hasTwoInternallyDisjointPaths_iff]
    set G := diamondActivationInstance.toGraph ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))
    have h01 : G.IsLink ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ := by
      rw [diamondActivationInstance.toGraph_isLink_iff]
      exact ⟨Finset.mem_coe.2 (Finset.mem_univ _), by decide⟩
    have h13 : G.IsLink ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ := by
      rw [diamondActivationInstance.toGraph_isLink_iff]
      exact ⟨Finset.mem_coe.2 (Finset.mem_univ _), by decide⟩
    have h02 : G.IsLink ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ := by
      rw [diamondActivationInstance.toGraph_isLink_iff]
      exact ⟨Finset.mem_coe.2 (Finset.mem_univ _), by decide⟩
    have h23 : G.IsLink ⟨3, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ := by
      rw [diamondActivationInstance.toGraph_isLink_iff]
      exact ⟨Finset.mem_coe.2 (Finset.mem_univ _), by decide⟩
    let p1 : G.Walk ⟨0, by decide⟩ ⟨3, by decide⟩ :=
      Graph.Walk.cons ⟨0, by decide⟩ h01 (Graph.Walk.cons ⟨1, by decide⟩ h13 Graph.Walk.nil)
    let p2 : G.Walk ⟨0, by decide⟩ ⟨3, by decide⟩ :=
      Graph.Walk.cons ⟨2, by decide⟩ h02 (Graph.Walk.cons ⟨3, by decide⟩ h23 Graph.Walk.nil)
    have hp1_sup : p1.support = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩] := by
      simp [p1, Graph.Walk.support_cons, Graph.Walk.support_nil]
    have hp2_sup : p2.support = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by
      simp [p2, Graph.Walk.support_cons, Graph.Walk.support_nil]
    have hp1_ed : p1.edges = [⟨0, by decide⟩, ⟨1, by decide⟩] := by
      simp [p1, Graph.Walk.edges_cons, Graph.Walk.edges_nil]
    have hp2_ed : p2.edges = [⟨2, by decide⟩, ⟨3, by decide⟩] := by
      simp [p2, Graph.Walk.edges_cons, Graph.Walk.edges_nil]
    refine ⟨p1, p2, ?_, ?_, ?_, ?_⟩
    · rw [Graph.Walk.isPath_def, hp1_sup]; decide
    · rw [Graph.Walk.isPath_def, hp2_sup]; decide
    · rw [hp1_ed, hp2_ed]
      intro e h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact absurd h (by decide)
    · rw [Graph.Walk.internallyDisjoint_def, hp1_sup, hp2_sup]
      intro v h1 h2
      fin_cases v <;>
        first
        | exact Or.inl (by decide)
        | exact Or.inr (by decide)
        | (exfalso; revert h1 h2; decide)
  refine ⟨hI, Finset.univ, h2dp, ?_, ?_⟩
  · rw [diamondActivationInstance.isFeasibleTwoEDP_iff]
    exact ((diamondActivationInstance.isFeasibleTwoDP_iff hI Finset.univ).1 h2dp).toEdgeDisjoint
  · rw [diamondActivationInstance.actCost_eq_sum]
    have h0 : diamondActivationInstance.levelAt Finset.univ (0 : Fin 4) = 5 :=
      le_antisymm
        ((diamondActivationInstance.levelAt_le_iff _ _ _).2 fun i _ => by fin_cases i <;> decide)
        (Nat.le_trans (by decide : 5 ≤ diamondActivationInstance.edges[(2 : Fin 4)].costAt 0)
          (diamondActivationInstance.costAt_le_levelAt (Finset.mem_univ (2 : Fin 4)) (0 : Fin 4)))
    have h1 : diamondActivationInstance.levelAt Finset.univ (1 : Fin 4) = 4 :=
      le_antisymm
        ((diamondActivationInstance.levelAt_le_iff _ _ _).2 fun i _ => by fin_cases i <;> decide)
        (Nat.le_trans (by decide : 4 ≤ diamondActivationInstance.edges[(1 : Fin 4)].costAt 1)
          (diamondActivationInstance.costAt_le_levelAt (Finset.mem_univ (1 : Fin 4)) (1 : Fin 4)))
    have h2 : diamondActivationInstance.levelAt Finset.univ (2 : Fin 4) = 2 :=
      le_antisymm
        ((diamondActivationInstance.levelAt_le_iff _ _ _).2 fun i _ => by fin_cases i <;> decide)
        (Nat.le_trans (by decide : 2 ≤ diamondActivationInstance.edges[(2 : Fin 4)].costAt 2)
          (diamondActivationInstance.costAt_le_levelAt (Finset.mem_univ (2 : Fin 4)) (2 : Fin 4)))
    have h3 : diamondActivationInstance.levelAt Finset.univ (3 : Fin 4) = 6 :=
      le_antisymm
        ((diamondActivationInstance.levelAt_le_iff _ _ _).2 fun i _ => by fin_cases i <;> decide)
        (Nat.le_trans (by decide : 6 ≤ diamondActivationInstance.edges[(3 : Fin 4)].costAt 3)
          (diamondActivationInstance.costAt_le_levelAt (Finset.mem_univ (3 : Fin 4)) (3 : Fin 4)))
    rw [Fin.sum_univ_four, h0, h1, h2, h3]

/-- Concrete non-degenerate `n = 3` *3-Cost Hamiltonian Activation 2-DP Augmentation* instance
with 2 overlapping augmenting edges `{0-2, 1-3}` and non-zero endpoint and middle costs. -/
abbrev sampleThreeCostInstance : ThreeCostInstance :=
  ⟨3, [⟨0, 2, 1, 5, 3⟩, ⟨1, 3, 2, 4, 1⟩]⟩

/-- Joint non-vacuity witness for *3-Cost Hamiltonian Activation 2-DP Augmentation* (`n = 3`). -/
theorem nonvacuity_threeCost_n3 :
    sampleThreeCostInstance.Valid ∧
    ∃ F : Finset (Fin sampleThreeCostInstance.edges.length),
      sampleThreeCostInstance.IsFeasible F ∧
      sampleThreeCostInstance.totalCost F = 16 := by
  have hI : sampleThreeCostInstance.Valid := by
    refine ⟨by decide, ?_⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  refine ⟨hI, Finset.univ, ?_, ?_⟩
  · rw [ThreeCostInstance.isFeasible_iff_coversVerts hI (by decide),
      ThreeCostInstance.coversVerts_iff]
    intro z hz1 hz3
    dsimp only [sampleThreeCostInstance] at hz3
    have : z = 1 ∨ z = 2 := by omega
    rcases this with rfl | rfl
    · exact ⟨⟨0, by decide⟩, Finset.mem_univ _, by decide, by decide⟩
    · exact ⟨⟨1, by decide⟩, Finset.mem_univ _, by decide, by decide⟩
  · rw [sampleThreeCostInstance.totalCost_eq, sampleThreeCostInstance.actCost_eq_sum,
      sampleThreeCostInstance.midCostSum_eq_sum]
    have h0 : sampleThreeCostInstance.levelAt Finset.univ (0 : Fin 4) = 1 :=
      le_antisymm
        ((sampleThreeCostInstance.levelAt_le_iff _ _ _).2 fun i _ => by fin_cases i <;> decide)
        (Nat.le_trans (by decide : 1 ≤ sampleThreeCostInstance.edges[(0 : Fin 2)].costAt 0)
          (sampleThreeCostInstance.costAt_le_levelAt (Finset.mem_univ (0 : Fin 2)) (0 : Fin 4)))
    have h1 : sampleThreeCostInstance.levelAt Finset.univ (1 : Fin 4) = 2 :=
      le_antisymm
        ((sampleThreeCostInstance.levelAt_le_iff _ _ _).2 fun i _ => by fin_cases i <;> decide)
        (Nat.le_trans (by decide : 2 ≤ sampleThreeCostInstance.edges[(1 : Fin 2)].costAt 1)
          (sampleThreeCostInstance.costAt_le_levelAt (Finset.mem_univ (1 : Fin 2)) (1 : Fin 4)))
    have h2 : sampleThreeCostInstance.levelAt Finset.univ (2 : Fin 4) = 3 :=
      le_antisymm
        ((sampleThreeCostInstance.levelAt_le_iff _ _ _).2 fun i _ => by fin_cases i <;> decide)
        (Nat.le_trans (by decide : 3 ≤ sampleThreeCostInstance.edges[(0 : Fin 2)].costAt 2)
          (sampleThreeCostInstance.costAt_le_levelAt (Finset.mem_univ (0 : Fin 2)) (2 : Fin 4)))
    have h3 : sampleThreeCostInstance.levelAt Finset.univ (3 : Fin 4) = 1 :=
      le_antisymm
        ((sampleThreeCostInstance.levelAt_le_iff _ _ _).2 fun i _ => by fin_cases i <;> decide)
        (Nat.le_trans (by decide : 1 ≤ sampleThreeCostInstance.edges[(1 : Fin 2)].costAt 3)
          (sampleThreeCostInstance.costAt_le_levelAt (Finset.mem_univ (1 : Fin 2)) (3 : Fin 4)))
    have hmid : ∑ i : Fin sampleThreeCostInstance.edges.length,
        sampleThreeCostInstance.edges[i].midCost = 9 := by
      change ∑ i : Fin 2, sampleThreeCostInstance.edges[i].midCost = 9
      rw [Fin.sum_univ_two]; decide
    rw [Fin.sum_univ_four, h0, h1, h2, h3, hmid]

end Papers.arxiv_2307_12646
