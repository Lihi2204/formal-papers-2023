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

public import Papers.arxiv_2307_12646.HamiltonianReductionDefs
public import Papers.arxiv_2307_12646.ThreeCostPolyTime
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Exact polynomial-time Activation 2-DP Augmentation (§3 Corollary & Theorem 1 part 1)

Completes the reduction (`arXiv:2307.12646` §3, lines 385–425) from *Activation 2-DP Augmentation*
to *3-Cost Hamiltonian Activation 2-DP Augmentation*, proves polynomial-time computability of the
reduction, and combines it with `admitsPolyTimeExactThreeCost` to obtain the polynomial-time exact
algorithm for *Activation 2-DP Augmentation* (first claim of Theorem 1).

## Main results

* `solveAugFromThreeCost_spec`: exact feasibility and optimality of `solveAugFromThreeCost`.
* `computableInPolyTime_solveAugFromThreeCost`: polynomial-time Turing reduction certificate.
* `admitsPolyTimeExactAug_of_threeCost`: **Corollary (§3, lines 422–425)** — if *3-Cost
  Hamiltonian Activation 2-DP Augmentation* admits a polynomial-time algorithm, then so does
  *Activation 2-DP Augmentation*.
* `admitsPolyTimeExactAug`: **Theorem 1 (part 1)** — *Activation 2-DP Augmentation*
  admits an exact polynomial-time algorithm.
-/

public section

namespace Papers.arxiv_2307_12646

open Graph Graph.Walk ThreeCostInstance Turing.MultiTapeTM ComputableInPolyTime

/-! ### Lifting and composing the 3-cost reduction -/

/-- Lift a 3-cost edge-index list back to a normalized edge-index list in `A.graph`. -/
@[expose] def liftThreeCostSol (A : AugInstance)
    (hatPairs : List (ThreeCostEdge × List ℕ)) (hatL : List ℕ) : List ℕ :=
  let raw :=
    (hatL.filter fun i => decide (i < hatPairs.length)).flatMap fun i =>
      (hatPairs.getD i (defaultThreeCostEdge, [])).2
  A.graph.normalizeEdges raw

/-- Solve *Activation 2-DP Augmentation* by extracting a simple `st`-path `P ⊆ G₀`, reducing to
*3-Cost Hamiltonian Activation 2-DP Augmentation*, invoking `solve3`, and lifting the result. -/
@[expose] def solveAugFromThreeCost
    (solve3 : ThreeCostInstance → Option (List ℕ)) (A : AugInstance) : Option (List ℕ) :=
  (findSimplePath A).elim none fun vp =>
    let hatPairs := buildThreeCostPairs A vp.1 vp.2
    let hatI : ThreeCostInstance := ⟨vp.1.length - 1, hatPairs.map Prod.fst⟩
    (solve3 hatI).map fun hatL => liftThreeCostSol A hatPairs hatL

/-! ### Exactness and optimality of `solveAugFromThreeCost` -/

private theorem walk_cast_edges {V E : Type*} {G : Graph V E} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) :
    (ha ▸ hb ▸ w : G.Walk a' b').edges = w.edges := by
  subst ha; subst hb; rfl

private theorem walk_cast_support {V E : Type*} {G : Graph V E} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) :
    (ha ▸ hb ▸ w : G.Walk a' b').support = w.support := by
  subst ha; subst hb; rfl

private theorem walk_cast_right_support {V E : Type*} {G : Graph V E} {a b b' : V}
    (hb : b = b') (w : G.Walk a b) :
    (hb ▸ w : G.Walk a b').support = w.support := by
  subst hb; rfl

private theorem walk_cast_isPath {V E : Type*} {G : Graph V E} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) (hw : w.IsPath) :
    (ha ▸ hb ▸ w : G.Walk a' b').IsPath := by
  subst ha; subst hb; exact hw

private theorem walk_cast_length {V E : Type*} {G : Graph V E} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (w : G.Walk a b) :
    (ha ▸ hb ▸ w : G.Walk a' b').length = w.length := by
  subst ha; subst hb; rfl

private theorem solveAugFromThreeCost_forward {A : AugInstance} (hA : A.Valid)
    {verts pTags : List ℕ}
    (hnod : verts.Nodup) (hlen : verts.length = pTags.length + 1)
    (htags_pos : 1 ≤ pTags.length)
    (hv_lt : ∀ v ∈ verts, v < A.graph.numVerts)
    (htag_spec : ∀ idx ∈ pTags, idx ∈ A.zeroEdges ∧ idx < A.graph.edges.length)
    (hlink : ∀ (k : ℕ) (hk : k < pTags.length) (h1 : k < verts.length) (h2 : k + 1 < verts.length),
      let e := A.graph.edges.getD (pTags[k]'hk) defaultActEdge
      let u := verts[k]'h1
      let w := verts[k + 1]'h2
      (u = e.u ∧ w = e.v) ∨ (u = e.v ∧ w = e.u))
    (hv0 : verts[0]'(by omega) = A.graph.s)
    (hvn : verts[pTags.length]'(by omega) = A.graph.t)
    (F : Finset (Fin A.graph.edges.length)) (hF : A.IsFeasible hA F) :
    let hatPairs := buildThreeCostPairs A verts pTags
    let hatI : ThreeCostInstance := ⟨verts.length - 1, hatPairs.map Prod.fst⟩
    ∃ hatF : Finset (Fin hatI.edges.length),
      hatI.IsFeasible hatF ∧ hatI.totalCost hatF ≤ A.graph.actCost F := by
  intro hatPairs hatI
  have hn_eq : hatI.n = pTags.length := by simp [hatI, hlen]
  have hhatI_valid : hatI.Valid := by
    refine ⟨by omega, ?_⟩
    intro e he
    obtain ⟨⟨e', origNZ⟩, hmem, rfl⟩ := List.mem_map.1 he
    obtain ⟨hab, hb, -⟩ := mem_buildThreeCostPairs_spec hA hnod hv_lt hmem
    exact ⟨hab, by dsimp [hatI]; omega⟩
  · obtain ⟨-, h2dp⟩ := (A.isFeasible_iff hA F).1 hF
    set G := A.graph.toGraph ((A.zeroSet ∪ F : Finset _) : Set (Fin A.graph.edges.length))
    obtain ⟨p1, p2, hp1, hp2, hed, hid⟩ := hasTwoInternallyDisjointPaths_iff.1 h2dp
    by_cases hn1 : hatI.n = 1
    · have htags1 : pTags.length = 1 := by omega
      have hvlen2 : verts.length = 2 := by omega
      have hp_avoid : ∃ p : G.Walk (A.graph.srcFin hA.graph_valid) (A.graph.dstFin hA.graph_valid),
          ∀ e ∈ p.edges, e.val ∉ pTags := by
        have h0_mem : ∀ idx ∈ pTags, idx = pTags[0]'(by omega) := by
          intro idx hidx
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hidx
          have : k = 0 := by omega
          subst this; rfl
        by_cases h1 : ∃ e ∈ p1.edges, e.val = pTags[0]'(by omega)
        · obtain ⟨e1, he1, he1_eq⟩ := h1
          refine ⟨p2, fun e he heP => ?_⟩
          have he_eq : e = e1 := Fin.ext ((h0_mem e.val heP).trans he1_eq.symm)
          exact hed he1 (he_eq ▸ he)
        · push Not at h1
          exact ⟨p1, fun e he heP => h1 e he (h0_mem e.val heP)⟩
      obtain ⟨p, hp_notP⟩ := hp_avoid
      have hsrc_eq : (⟨verts[0]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ :
          Fin A.graph.numVerts) = A.graph.srcFin hA.graph_valid := Fin.ext hv0
      have hdst_eq : (⟨verts[1]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ :
          Fin A.graph.numVerts) = A.graph.dstFin hA.graph_valid :=
        Fin.ext (by change verts[1]'(by omega) = A.graph.t; simpa [htags1] using hvn)
      let q : G.Walk ⟨verts[0]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩
          ⟨verts[1]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ :=
        hsrc_eq.symm ▸ hdst_eq.symm ▸ p
      have hq_edges : q.edges = p.edges := walk_cast_edges hsrc_eq.symm hdst_eq.symm p
      have hq_sup : ∀ z ∈ q.support,
          z.val ∉ verts ∨ z.val = verts[0]'(by omega) ∨ z.val = verts[1]'(by omega) := by
        intro z _
        by_cases hz : z.val ∈ verts
        · obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hz
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · exact Or.inr (Or.inl hkz.symm)
          · exact Or.inr (Or.inr hkz.symm)
        · exact Or.inl hz
      obtain ⟨idx, hu, hv, hcu, hcv, hmid⟩ :=
        exists_threeCostEdge_of_attachWalk hA hnod hv_lt (a := 0) (b := 1) (by omega)
          (by omega) q hq_sup (fun e he => hp_notP e (hq_edges ▸ he))
      let iHat : Fin hatI.edges.length := ⟨idx.val, by simp [hatI, hatPairs]⟩
      have hiHat_eq : hatI.edges[iHat] = (buildThreeCostPairs A verts pTags)[idx].1 := by
        simp [hatI, hatPairs, iHat, List.getElem_map]
      refine ⟨{iHat},
        (isFeasible_of_n_eq_one hhatI_valid hn1 {iHat}).2 (Finset.singleton_nonempty _), ?_⟩
      rw [hatI.totalCost_eq, hatI.actCost_eq_sum, hatI.midCostSum_eq_sum, Finset.sum_singleton]
      have hsum_act : ∑ k : Fin (hatI.n + 1), hatI.levelAt {iHat} k =
          A.graph.levelAt F ⟨verts[0]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ +
          A.graph.levelAt F ⟨verts[1]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ := by
        have h01 : ∀ k : Fin (hatI.n + 1),
            k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ := fun k => by
          have hk : k.val = 0 ∨ k.val = 1 := by omega
          rcases hk with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have hset : (Finset.univ : Finset (Fin (hatI.n + 1))) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext k
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact h01 k
        rw [hset, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        rw [ThreeCostInstance.levelAt_singleton, ThreeCostInstance.levelAt_singleton, hiHat_eq]
        simp only [Fin.getElem_fin] at hu hv hcu hcv
        set eH : ThreeCostEdge := (buildThreeCostPairs A verts pTags)[idx].1
        have heu : (0 : ℕ) = eH.u := hu.symm
        have hev : (1 : ℕ) = eH.v := hv.symm
        have hne : (1 : ℕ) ≠ eH.u := by omega
        change eH.costAt 0 + eH.costAt 1 = _
        rw [eH.costAt_of_eq_u heu, eH.costAt_of_ne_u_eq_v hne hev]
        simp only [eH, Fin.getElem_fin, hcu, hcv]
      rw [hsum_act]
      have hVP_split : A.graph.actCost F =
          A.graph.actCostOn F (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∈ verts) +
          A.graph.actCostOn F
            (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∉ verts) := by
        rw [A.graph.actCost_eq_sum, A.graph.actCostOn_eq_sum, A.graph.actCostOn_eq_sum,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin A.graph.numVerts =>
            w.val ∈ verts)]
      have hVP_eq : A.graph.actCostOn F
          (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∈ verts) =
          A.graph.levelAt F ⟨verts[0]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ +
          A.graph.levelAt F ⟨verts[1]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ := by
        rw [A.graph.actCostOn_eq_sum]
        have hflt : (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∈ verts) =
            {⟨verts[0]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩,
             ⟨verts[1]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          constructor
          · intro hw
            obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl
            · exact Or.inl hkw.symm
            · exact Or.inr hkw.symm
          · rintro (h | h) <;> rw [h] <;> exact List.getElem_mem _
        rw [hflt, Finset.sum_pair]
        intro h
        have hv01 : verts[0]'(by omega) = verts[1]'(by omega) := congrArg Fin.val h
        have := List.nodup_iff_injective_getElem.1 hnod
          (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) hv01
        have : (0 : ℕ) = 1 := congrArg Fin.val this
        omega
      have hmid_le' : hatI.edges[iHat].midCost ≤
          A.graph.actCostOn F
            (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∉ verts) := by
        rw [hiHat_eq, A.graph.actCostOn_eq_sum]
        refine hmid.trans (Finset.sum_le_sum_of_subset fun w hw => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.2
      omega
    · have hn2 : 2 ≤ hatI.n := by omega
      let S : Set (Fin A.graph.numVerts) := {w | w.val ∈ verts}
      have hsS : A.graph.srcFin hA.graph_valid ∈ S := by
        change A.graph.s ∈ verts
        exact hv0 ▸ List.getElem_mem (by omega)
      have htS : A.graph.dstFin hA.graph_valid ∈ S := by
        change A.graph.t ∈ verts
        exact hvn ▸ List.getElem_mem (by omega)
      obtain ⟨ch1, hch1⟩ := exists_attachmentChain (S := S) p1 hp1 hsS htS
      obtain ⟨ch2, hch2⟩ := exists_attachmentChain (S := S) p2 hp2 hsS htS
      let vIdx (w : Fin A.graph.numVerts) : ℕ := verts.idxOf w.val
      have hvIdx_lt : ∀ w ∈ S, vIdx w < verts.length := fun w hw =>
        List.idxOf_lt_length_of_mem hw
      have hvIdx_get : ∀ w (hw : w ∈ S), verts[vIdx w]'(hvIdx_lt w hw) = w.val := fun w hw =>
        List.getElem_idxOf (hvIdx_lt w hw)
      have hvIdx_of_getElem : ∀ (k : ℕ) (hk : k < verts.length),
          vIdx ⟨verts[k]'hk, hv_lt _ (List.getElem_mem hk)⟩ = k := by
        intro k hk
        have hmem : verts[k]'hk ∈ verts := List.getElem_mem hk
        have hlt := List.idxOf_lt_length_of_mem hmem
        have hget : verts[verts.idxOf (verts[k]'hk)]'hlt = verts[k]'hk := List.getElem_idxOf hlt
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnod)
          (a₁ := ⟨verts.idxOf (verts[k]'hk), hlt⟩) (a₂ := ⟨k, hk⟩) hget)
      have hseg_to_edge : ∀ (s : Σ x y : Fin A.graph.numVerts, AttachmentSeg G S x y),
          min (vIdx s.1) (vIdx s.2.1) + 2 ≤ max (vIdx s.1) (vIdx s.2.1) →
          ∃ iHat : Fin hatI.edges.length,
            hatI.edges[iHat].u = min (vIdx s.1) (vIdx s.2.1) ∧
            hatI.edges[iHat].v = max (vIdx s.1) (vIdx s.2.1) ∧
            hatI.edges[iHat].costU =
              A.graph.levelAt F ⟨verts[min (vIdx s.1) (vIdx s.2.1)]'(by
                have := hvIdx_lt s.1 s.2.2.start_mem
                have := hvIdx_lt s.2.1 s.2.2.end_mem
                omega), hv_lt _ (List.getElem_mem (by
                  have := hvIdx_lt s.1 s.2.2.start_mem
                  have := hvIdx_lt s.2.1 s.2.2.end_mem
                  omega))⟩ ∧
            hatI.edges[iHat].costV =
              A.graph.levelAt F ⟨verts[max (vIdx s.1) (vIdx s.2.1)]'(by
                have := hvIdx_lt s.1 s.2.2.start_mem
                have := hvIdx_lt s.2.1 s.2.2.end_mem
                omega), hv_lt _ (List.getElem_mem (by
                  have := hvIdx_lt s.1 s.2.2.start_mem
                  have := hvIdx_lt s.2.1 s.2.2.end_mem
                  omega))⟩ ∧
            hatI.edges[iHat].midCost ≤
              ∑ w ∈ Finset.univ.filter (fun w : Fin A.graph.numVerts =>
                w ∈ s.2.2.walk.support ∧ w.val ∉ verts), A.graph.levelAt F w := by
        rintro ⟨x, y, seg⟩ hgap
        have hx_lt := hvIdx_lt x seg.start_mem
        have hy_lt := hvIdx_lt y seg.end_mem
        set a := min (vIdx x) (vIdx y)
        set b := max (vIdx x) (vIdx y)
        have hab : a < b := by omega
        have hb_lt : b < verts.length := by omega
        have ha_lt : a < verts.length := by omega
        have hnotP : ∀ e ∈ seg.walk.edges, e.val ∉ pTags := by
          intro e he heP
          obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem heP
          have hlk := hlink k hk (by omega) (by omega)
          have he_lt := (htag_spec e.val heP).2
          have hget : A.graph.edges.getD (pTags[k]'hk) defaultActEdge = A.graph.edges[e] := by
            rw [hkeq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he_lt]; rfl
          rw [hget] at hlk
          have hvk_link : G.IsLink e
              ⟨verts[k]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩
              ⟨verts[k + 1]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ := by
            rw [A.graph.toGraph_isLink_iff]
            exact ⟨Finset.mem_coe.2 (Finset.mem_union_left F
              (A.mem_zeroSet.2 (htag_spec e.val heP).1)), hlk⟩
          have hvk_mem := seg.walk.mem_support_of_isLink_of_mem_edges hvk_link he
          have hvk1_mem := seg.walk.mem_support_of_isLink_of_mem_edges hvk_link.symm he
          have hvk_xy : (⟨verts[k]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ :
              Fin A.graph.numVerts) = x ∨
              ⟨verts[k]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ = y := by
            by_contra h
            push Not at h
            exact seg.internally_disjoint_S _ hvk_mem h.1 h.2 (List.getElem_mem (by omega))
          have hvk1_xy : (⟨verts[k + 1]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ :
              Fin A.graph.numVerts) = x ∨
              ⟨verts[k + 1]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ = y := by
            by_contra h
            push Not at h
            exact seg.internally_disjoint_S _ hvk1_mem h.1 h.2 (List.getElem_mem (by omega))
          have hvk_ne : (⟨verts[k]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ :
              Fin A.graph.numVerts) ≠
              ⟨verts[k + 1]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ := by
            intro h
            have := List.nodup_iff_injective_getElem.1 hnod
              (a₁ := ⟨k, by omega⟩) (a₂ := ⟨k + 1, by omega⟩) (congrArg Fin.val h)
            have : k = k + 1 := congrArg Fin.val this
            omega
          have hidx_k := hvIdx_of_getElem k (by omega)
          have hidx_k1 := hvIdx_of_getElem (k + 1) (by omega)
          rcases hvk_xy with h1 | h1 <;> rcases hvk1_xy with h2 | h2
          · exact hvk_ne (h1.trans h2.symm)
          · have hvx : vIdx x = k := h1 ▸ hidx_k
            have hvy : vIdx y = k + 1 := h2 ▸ hidx_k1
            omega
          · have hvy : vIdx y = k := h1 ▸ hidx_k
            have hvx : vIdx x = k + 1 := h2 ▸ hidx_k1
            omega
          · exact hvk_ne (h1.trans h2.symm)
        rcases le_total (vIdx x) (vIdx y) with hxy | hyx
        · have ha_eq : a = vIdx x := Nat.min_eq_left hxy
          have hb_eq : b = vIdx y := Nat.max_eq_right hxy
          have hx_eq : (⟨verts[a]'ha_lt, hv_lt _ (List.getElem_mem ha_lt)⟩ :
              Fin A.graph.numVerts) = x :=
            Fin.ext (by simpa [ha_eq] using hvIdx_get x seg.start_mem)
          have hy_eq : (⟨verts[b]'hb_lt, hv_lt _ (List.getElem_mem hb_lt)⟩ :
              Fin A.graph.numVerts) = y := Fin.ext (by simpa [hb_eq] using hvIdx_get y seg.end_mem)
          let q : G.Walk ⟨verts[a]'ha_lt, hv_lt _ (List.getElem_mem ha_lt)⟩
              ⟨verts[b]'hb_lt, hv_lt _ (List.getElem_mem hb_lt)⟩ :=
            hx_eq.symm ▸ hy_eq.symm ▸ seg.walk
          have hq_sup_eq : q.support = seg.walk.support :=
            walk_cast_support hx_eq.symm hy_eq.symm seg.walk
          have hq_ed_eq : q.edges = seg.walk.edges :=
            walk_cast_edges hx_eq.symm hy_eq.symm seg.walk
          have hq_sup : ∀ z ∈ q.support,
              z.val ∉ verts ∨ z.val = verts[a]'ha_lt ∨ z.val = verts[b]'hb_lt := by
            intro z hz
            rw [hq_sup_eq] at hz
            by_cases hzx : z = x
            · exact Or.inr (Or.inl (congrArg Fin.val (hzx.trans hx_eq.symm)))
            · by_cases hzy : z = y
              · exact Or.inr (Or.inr (congrArg Fin.val (hzy.trans hy_eq.symm)))
              · exact Or.inl (seg.internally_disjoint_S z hz hzx hzy)
          obtain ⟨idx, hu, hv, hcu, hcv, hmid⟩ :=
            exists_threeCostEdge_of_attachWalk hA hnod hv_lt hab hb_lt q hq_sup
              (fun e he => hnotP e (hq_ed_eq ▸ he))
          let iHat : Fin hatI.edges.length := ⟨idx.val, by simp [hatI, hatPairs]⟩
          have hiHat_eq : hatI.edges[iHat] = (buildThreeCostPairs A verts pTags)[idx].1 := by
            simp [hatI, hatPairs, iHat, List.getElem_map]
          refine ⟨iHat, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hiHat_eq]; exact hu
          · rw [hiHat_eq]; exact hv
          · rw [hiHat_eq]; exact hcu
          · rw [hiHat_eq]; exact hcv
          · rw [hiHat_eq]; simpa [hq_sup_eq] using hmid
        · have ha_eq : a = vIdx y := Nat.min_eq_right hyx
          have hb_eq : b = vIdx x := Nat.max_eq_left hyx
          have hy_eq : (⟨verts[a]'ha_lt, hv_lt _ (List.getElem_mem ha_lt)⟩ :
              Fin A.graph.numVerts) = y := Fin.ext (by simpa [ha_eq] using hvIdx_get y seg.end_mem)
          have hx_eq : (⟨verts[b]'hb_lt, hv_lt _ (List.getElem_mem hb_lt)⟩ :
              Fin A.graph.numVerts) = x :=
            Fin.ext (by simpa [hb_eq] using hvIdx_get x seg.start_mem)
          let q : G.Walk ⟨verts[a]'ha_lt, hv_lt _ (List.getElem_mem ha_lt)⟩
              ⟨verts[b]'hb_lt, hv_lt _ (List.getElem_mem hb_lt)⟩ :=
            hy_eq.symm ▸ hx_eq.symm ▸ seg.walk.reverse
          have hq_sup_iff : ∀ z, z ∈ q.support ↔ z ∈ seg.walk.support := by
            intro z
            rw [walk_cast_support hy_eq.symm hx_eq.symm seg.walk.reverse,
              Graph.Walk.support_reverse, List.mem_reverse]
          have hq_ed_iff : ∀ e, e ∈ q.edges ↔ e ∈ seg.walk.edges := by
            intro e
            rw [walk_cast_edges hy_eq.symm hx_eq.symm seg.walk.reverse,
              Graph.Walk.edges_reverse, List.mem_reverse]
          have hq_sup : ∀ z ∈ q.support,
              z.val ∉ verts ∨ z.val = verts[a]'ha_lt ∨ z.val = verts[b]'hb_lt := by
            intro z hz
            rw [hq_sup_iff] at hz
            by_cases hzx : z = x
            · exact Or.inr (Or.inr (congrArg Fin.val (hzx.trans hx_eq.symm)))
            · by_cases hzy : z = y
              · exact Or.inr (Or.inl (congrArg Fin.val (hzy.trans hy_eq.symm)))
              · exact Or.inl (seg.internally_disjoint_S z hz hzx hzy)
          obtain ⟨idx, hu, hv, hcu, hcv, hmid⟩ :=
            exists_threeCostEdge_of_attachWalk hA hnod hv_lt hab hb_lt q hq_sup
              (fun e he => hnotP e ((hq_ed_iff e).1 he))
          let iHat : Fin hatI.edges.length := ⟨idx.val, by simp [hatI, hatPairs]⟩
          have hiHat_eq : hatI.edges[iHat] = (buildThreeCostPairs A verts pTags)[idx].1 := by
            simp [hatI, hatPairs, iHat, List.getElem_map]
          refine ⟨iHat, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hiHat_eq]; exact hu
          · rw [hiHat_eq]; exact hv
          · rw [hiHat_eq]; exact hcu
          · rw [hiHat_eq]; exact hcv
          · rw [hiHat_eq]; simpa [hq_sup_iff] using hmid
      let allSegs := (chainSegs ch1 ++ chainSegs ch2).filter
        fun s => decide (min (vIdx s.1) (vIdx s.2.1) + 2 ≤ max (vIdx s.1) (vIdx s.2.1))
      have hall_disj : allSegs.Pairwise fun s₁ s₂ =>
          ∀ w ∈ s₁.2.2.walk.support, w ∈ s₂.2.2.walk.support → w.val ∈ verts := by
        apply List.Pairwise.filter
        rw [List.pairwise_append]
        refine ⟨chainSegs_internal_disjoint ch1 (hch1.symm ▸ hp1),
          chainSegs_internal_disjoint ch2 (hch2.symm ▸ hp2), ?_⟩
        intro s1 hs1 s2 hs2 w hw1 hw2
        have hw_p1 : w ∈ p1.support := hch1 ▸ chainSegs_support_subset ch1 s1 hs1 w hw1
        have hw_p2 : w ∈ p2.support := hch2 ▸ chainSegs_support_subset ch2 s2 hs2 w hw2
        rcases Graph.Walk.internallyDisjoint_def.1 hid w hw_p1 hw_p2 with rfl | rfl
        · exact hsS
        · exact htS
      have hbuild_F : ∀ (l : List (Σ x y : Fin A.graph.numVerts, AttachmentSeg G S x y)),
          (∀ s ∈ l, min (vIdx s.1) (vIdx s.2.1) + 2 ≤ max (vIdx s.1) (vIdx s.2.1)) →
          l.Pairwise (fun s₁ s₂ =>
            ∀ w ∈ s₁.2.2.walk.support, w ∈ s₂.2.2.walk.support → w.val ∈ verts) →
          ∃ hatF : Finset (Fin hatI.edges.length),
            (∀ s ∈ l, ∃ i ∈ hatF,
              hatI.edges[i].u = min (vIdx s.1) (vIdx s.2.1) ∧
              hatI.edges[i].v = max (vIdx s.1) (vIdx s.2.1)) ∧
            (∀ i ∈ hatF, ∀ k : Fin (hatI.n + 1),
              hatI.edges[i].costAt k.val ≤
                A.graph.levelAt F ⟨verts[k.val]'(by omega),
                  hv_lt _ (List.getElem_mem (by omega))⟩) ∧
            hatI.midCostSum hatF ≤
              ∑ w ∈ Finset.univ.filter (fun w : Fin A.graph.numVerts =>
                w.val ∉ verts ∧ ∃ s ∈ l, w ∈ s.2.2.walk.support), A.graph.levelAt F w := by
        intro l
        induction l with
        | nil =>
          intro _ _
          exact ⟨∅, fun _ h => by simp at h, fun _ h => by simp at h,
            by rw [hatI.midCostSum_eq_sum]; simp⟩
        | cons s rest ih =>
          intro hgap hpw
          rw [List.pairwise_cons] at hpw
          obtain ⟨hatF', hcov', hlev', hmid'⟩ := ih
            (fun s' hs' => hgap s' (List.mem_cons_of_mem _ hs')) hpw.2
          obtain ⟨i0, hu0, hv0', hcu0, hcv0, hmid0⟩ := hseg_to_edge s (hgap s List.mem_cons_self)
          refine ⟨insert i0 hatF', ?_, ?_, ?_⟩
          · intro s' hs'
            rcases List.mem_cons.1 hs' with rfl | hrest
            · exact ⟨i0, Finset.mem_insert_self _ _, hu0, hv0'⟩
            · obtain ⟨i, hi, hu, hv⟩ := hcov' s' hrest
              exact ⟨i, Finset.mem_insert_of_mem hi, hu, hv⟩
          · intro i hi k
            rcases Finset.mem_insert.1 hi with rfl | hi'
            · by_cases h1 : k.val = hatI.edges[i].u
              · rw [(hatI.edges[i]).costAt_of_eq_u h1, hcu0]
                have hidx_eq : min (vIdx s.1) (vIdx s.2.1) = k.val := by omega
                have hk_eq : (⟨verts[min (vIdx s.1) (vIdx s.2.1)]'(by
                    have := hvIdx_lt s.1 s.2.2.start_mem
                    have := hvIdx_lt s.2.1 s.2.2.end_mem
                    omega), hv_lt _ (List.getElem_mem _)⟩ : Fin A.graph.numVerts) =
                    ⟨verts[k.val]'(by omega), hv_lt _ (List.getElem_mem _)⟩ :=
                  Fin.ext (by simp only [hidx_eq])
                rw [hk_eq]
              · by_cases h2 : k.val = hatI.edges[i].v
                · rw [(hatI.edges[i]).costAt_of_ne_u_eq_v h1 h2, hcv0]
                  have hidx_eq : max (vIdx s.1) (vIdx s.2.1) = k.val := by omega
                  have hk_eq : (⟨verts[max (vIdx s.1) (vIdx s.2.1)]'(by
                      have := hvIdx_lt s.1 s.2.2.start_mem
                      have := hvIdx_lt s.2.1 s.2.2.end_mem
                      omega), hv_lt _ (List.getElem_mem _)⟩ : Fin A.graph.numVerts) =
                      ⟨verts[k.val]'(by omega), hv_lt _ (List.getElem_mem _)⟩ :=
                    Fin.ext (by simp only [hidx_eq])
                  rw [hk_eq]
                · rw [(hatI.edges[i]).costAt_of_ne h1 h2]
                  exact Nat.zero_le _
            · exact hlev' i hi' k
          · have hsum_ins : hatI.midCostSum (insert i0 hatF') ≤
                hatI.edges[i0].midCost + hatI.midCostSum hatF' := by
              rw [hatI.midCostSum_eq_sum, hatI.midCostSum_eq_sum]
              by_cases hmem : i0 ∈ hatF'
              · rw [Finset.insert_eq_of_mem hmem]; exact Nat.le_add_left _ _
              · rw [Finset.sum_insert hmem]
            let Aset := Finset.univ.filter (fun w : Fin A.graph.numVerts =>
              w ∈ s.2.2.walk.support ∧ w.val ∉ verts)
            let Bset := Finset.univ.filter (fun w : Fin A.graph.numVerts =>
              w.val ∉ verts ∧ ∃ s' ∈ rest, w ∈ s'.2.2.walk.support)
            have hAB_disj : Disjoint Aset Bset := by
              rw [Finset.disjoint_left]
              intro w hwA hwB
              simp only [Aset, Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hwA hwB
              obtain ⟨s', hs', hws'⟩ := hwB.2
              exact hwA.2 (hpw.1 s' hs' w hwA.1 hws')
            have hAB_eq : Aset ∪ Bset = Finset.univ.filter (fun w : Fin A.graph.numVerts =>
                w.val ∉ verts ∧ ∃ s' ∈ s :: rest, w ∈ s'.2.2.walk.support) := by
              ext w
              simp only [Aset, Bset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                List.mem_cons]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, s', hs', h2⟩)
                · exact ⟨h2, s, Or.inl rfl, h1⟩
                · exact ⟨h1, s', Or.inr hs', h2⟩
              · rintro ⟨h1, s', rfl | hs', h2⟩
                · exact Or.inl ⟨h2, h1⟩
                · exact Or.inr ⟨h1, s', hs', h2⟩
            calc hatI.midCostSum (insert i0 hatF')
                ≤ hatI.edges[i0].midCost + hatI.midCostSum hatF' := hsum_ins
              _ ≤ (∑ w ∈ Aset, A.graph.levelAt F w) + (∑ w ∈ Bset, A.graph.levelAt F w) :=
                  Nat.add_le_add hmid0 hmid'
              _ = ∑ w ∈ Aset ∪ Bset, A.graph.levelAt F w :=
                  (Finset.sum_union hAB_disj).symm
              _ = _ := by rw [hAB_eq]
      obtain ⟨hatF, hcov_all, hlev_all, hmid_all⟩ := hbuild_F allSegs
        (fun s hs => by simp only [allSegs, List.mem_filter, decide_eq_true_eq] at hs; exact hs.2)
        hall_disj
      have hcovers : hatI.CoversVerts hatF 1 := by
        rw [hatI.coversVerts_iff]
        intro z hz1 hzn
        let vz : Fin A.graph.numVerts :=
          ⟨verts[z]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩
        have hvz_ne_s : vz ≠ A.graph.srcFin hA.graph_valid := fun h => by
          have := List.nodup_iff_injective_getElem.1 hnod
            (a₁ := ⟨z, by omega⟩) (a₂ := ⟨0, by omega⟩) ((congrArg Fin.val h).trans hv0.symm)
          have : z = 0 := congrArg Fin.val this
          omega
        have hvz_ne_t : vz ≠ A.graph.dstFin hA.graph_valid := fun h => by
          have := List.nodup_iff_injective_getElem.1 hnod
            (a₁ := ⟨z, by omega⟩) (a₂ := ⟨pTags.length, by omega⟩)
            ((congrArg Fin.val h).trans hvn.symm)
          have : z = pTags.length := congrArg Fin.val this
          omega
        have hv_src : vIdx (A.graph.srcFin hA.graph_valid) = 0 := by
          have : A.graph.srcFin hA.graph_valid =
              ⟨verts[0]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ := Fin.ext hv0.symm
          rw [this]; exact hvIdx_of_getElem 0 (by omega)
        have hv_dst : vIdx (A.graph.dstFin hA.graph_valid) = pTags.length := by
          have : A.graph.dstFin hA.graph_valid =
              ⟨verts[pTags.length]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ :=
            Fin.ext hvn.symm
          rw [this]; exact hvIdx_of_getElem pTags.length (by omega)
        have hex_seg : ∃ s ∈ allSegs, vIdx s.1 < z ∧ z < vIdx s.2.1 := by
          by_cases h1 : vz ∈ p1.support
          · have h2 : vz ∉ p2.support := fun h2 => by
              rcases Graph.Walk.internallyDisjoint_def.1 hid vz h1 h2 with h | h
              · exact hvz_ne_s h
              · exact hvz_ne_t h
            have havoid2 : ∀ w ∈ ch2.toWalk.support, w ∈ S → vIdx w ≠ z := by
              intro w hw hwS heq
              have hw_eq : w = vz := by
                ext; simpa [heq, vz] using (hvIdx_get w hwS).symm
              exact h2 (hch2 ▸ hw_eq ▸ hw)
            obtain ⟨s, hs, hs1, hs2⟩ :=
              chainSegs_exists_crossing vIdx ch2 z (by omega) (by omega) havoid2
            refine ⟨s, ?_, hs1, hs2⟩
            simp only [allSegs, List.mem_filter, List.mem_append, decide_eq_true_eq]
            exact ⟨Or.inr hs, by omega⟩
          · have havoid1 : ∀ w ∈ ch1.toWalk.support, w ∈ S → vIdx w ≠ z := by
              intro w hw hwS heq
              have hw_eq : w = vz := by
                ext; simpa [heq, vz] using (hvIdx_get w hwS).symm
              exact h1 (hch1 ▸ hw_eq ▸ hw)
            obtain ⟨s, hs, hs1, hs2⟩ :=
              chainSegs_exists_crossing vIdx ch1 z (by omega) (by omega) havoid1
            refine ⟨s, ?_, hs1, hs2⟩
            simp only [allSegs, List.mem_filter, List.mem_append, decide_eq_true_eq]
            exact ⟨Or.inl hs, by omega⟩
        obtain ⟨s, hs_all, hs1, hs2⟩ := hex_seg
        obtain ⟨i, hi, hu, hv⟩ := hcov_all s hs_all
        exact ⟨i, hi, by omega, by omega⟩
      refine ⟨hatF, (isFeasible_iff_coversVerts hhatI_valid hn2 hatF).2 hcovers, ?_⟩
      rw [hatI.totalCost_eq, hatI.actCost_eq_sum]
      have hact_le : ∑ k : Fin (hatI.n + 1), hatI.levelAt hatF k ≤
          A.graph.actCostOn F
            (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∈ verts) := by
        have hstep : ∑ k : Fin (hatI.n + 1), hatI.levelAt hatF k ≤
            ∑ k : Fin (hatI.n + 1),
              A.graph.levelAt F ⟨verts[k.val]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ :=
          Finset.sum_le_sum fun k _ => (hatI.levelAt_le_iff hatF k _).2 fun i hi => hlev_all i hi k
        refine hstep.trans (le_of_eq ?_)
        rw [A.graph.actCostOn_eq_sum]
        refine Finset.sum_nbij
          (fun k : Fin (hatI.n + 1) =>
            (⟨verts[k.val]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ :
              Fin A.graph.numVerts))
          (fun k _ => by simp [List.getElem_mem]) ?_ ?_ (fun _ _ => rfl)
        · intro k1 _ k2 _ heq
          have := List.nodup_iff_injective_getElem.1 hnod
            (a₁ := ⟨k1.val, by omega⟩) (a₂ := ⟨k2.val, by omega⟩) (congrArg Fin.val heq)
          exact Fin.ext (congrArg (Fin.val (n := verts.length)) this)
        · intro w hw
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
          obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw
          exact ⟨⟨k, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _), Fin.ext hkw⟩
      have hmid_le : hatI.midCostSum hatF ≤
          A.graph.actCostOn F
            (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∉ verts) := by
        rw [A.graph.actCostOn_eq_sum]
        refine hmid_all.trans (Finset.sum_le_sum_of_subset fun w hw => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.1
      have hsplit : A.graph.actCost F =
          A.graph.actCostOn F (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∈ verts) +
          A.graph.actCostOn F
            (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∉ verts) := by
        rw [A.graph.actCost_eq_sum, A.graph.actCostOn_eq_sum, A.graph.actCostOn_eq_sum,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin A.graph.numVerts =>
            w.val ∈ verts)]
      omega

private theorem solveAugFromThreeCost_backward {A : AugInstance} (hA : A.Valid)
    {verts pTags : List ℕ}
    (hnod : verts.Nodup) (hlen : verts.length = pTags.length + 1)
    (htags_pos : 1 ≤ pTags.length)
    (hv_lt : ∀ v ∈ verts, v < A.graph.numVerts)
    (htag_spec : ∀ idx ∈ pTags, idx ∈ A.zeroEdges ∧ idx < A.graph.edges.length)
    (hlink : ∀ (k : ℕ) (hk : k < pTags.length) (h1 : k < verts.length) (h2 : k + 1 < verts.length),
      let e := A.graph.edges.getD (pTags[k]'hk) defaultActEdge
      let u := verts[k]'h1
      let w := verts[k + 1]'h2
      (u = e.u ∧ w = e.v) ∨ (u = e.v ∧ w = e.u))
    (hv0 : verts[0]'(by omega) = A.graph.s)
    (hvn : verts[pTags.length]'(by omega) = A.graph.t)
    (hatL : List ℕ)
    (hhat_feas :
      let hatPairs := buildThreeCostPairs A verts pTags
      let hatI : ThreeCostInstance := ⟨verts.length - 1, hatPairs.map Prod.fst⟩
      hatI.IsFeasible (hatI.edgeFinset hatL)) :
    let hatPairs := buildThreeCostPairs A verts pTags
    let hatI : ThreeCostInstance := ⟨verts.length - 1, hatPairs.map Prod.fst⟩
    let L := liftThreeCostSol A hatPairs hatL
    A.IsFeasible hA (A.graph.edgeFinset L) ∧
      A.graph.actCost (A.graph.edgeFinset L) ≤ hatI.totalCost (hatI.edgeFinset hatL) := by
  intro hatPairs hatI L
  have hn_eq : hatI.n = pTags.length := by simp [hatI, hlen]
  have hhatI_valid : hatI.Valid := by
    refine ⟨by omega, ?_⟩
    intro e he
    obtain ⟨⟨e', origNZ⟩, hmem, rfl⟩ := List.mem_map.1 he
    obtain ⟨hab, hb, -⟩ := mem_buildThreeCostPairs_spec hA hnod hv_lt hmem
    exact ⟨hab, by dsimp [hatI]; omega⟩
  · · set hatF := hatI.edgeFinset hatL
      set F := A.graph.edgeFinset L
      have hF_mem : ∀ j : Fin A.graph.edges.length, j ∈ F ↔
          ∃ i : Fin hatI.edges.length, i ∈ hatF ∧
            j ∈ A.graph.edgeFinset (hatPairs[i.val]'(by simpa [hatI] using i.isLt)).2 := by
        intro j
        dsimp only [F, L]
        rw [liftThreeCostSol, ActivationInstance.edgeFinset_normalizeEdges,
          ActivationInstance.mem_edgeFinset, List.mem_flatMap]
        constructor
        · rintro ⟨idx, hidx_f, hj_mem⟩
          rw [List.mem_filter, decide_eq_true_eq] at hidx_f
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_f.2] at hj_mem
          refine ⟨⟨idx, by simpa [hatI] using hidx_f.2⟩, hatI.mem_edgeFinset.2 hidx_f.1,
            A.graph.mem_edgeFinset.2 hj_mem⟩
        · rintro ⟨i, hi_f, hj_f⟩
          have hi_lt : i.val < hatPairs.length := by simpa [hatI] using i.isLt
          refine ⟨i.val, List.mem_filter.2 ⟨hatI.mem_edgeFinset.1 hi_f, decide_eq_true hi_lt⟩, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
          exact A.graph.mem_edgeFinset.1 hj_f
      have hF_disj : Disjoint F A.zeroSet := by
        rw [Finset.disjoint_left]
        intro j hj h0
        obtain ⟨i, -, hj_i⟩ := (hF_mem j).1 hj
        have hi_lt : i.val < hatPairs.length := by simpa [hatI] using i.isLt
        have hdisj_i := (mem_buildThreeCostPairs_spec hA hnod hv_lt (List.getElem_mem hi_lt)).2.2.1
        exact Finset.disjoint_left.1 hdisj_i hj_i h0
      have hF_feas : A.IsFeasible hA F := by
        rw [A.isFeasible_iff]
        refine ⟨hF_disj, ?_⟩
        set G := A.graph.toGraph ((A.zeroSet ∪ F : Finset _) : Set (Fin A.graph.edges.length))
        have hsrc_eq : (⟨verts[0]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ :
            Fin A.graph.numVerts) = A.graph.srcFin hA.graph_valid := Fin.ext hv0
        have hdst_eq : (⟨verts[0 + pTags.length]'(by omega),
            hv_lt _ (List.getElem_mem (by omega))⟩ :
            Fin A.graph.numVerts) = A.graph.dstFin hA.graph_valid :=
          Fin.ext (by change verts[0 + pTags.length]'(by omega) = A.graph.t; simpa using hvn)
        let P0 := pathWalkSeg (F := F) hlen hv_lt htag_spec hlink 0 pTags.length (by omega)
        let P : G.Walk (A.graph.srcFin hA.graph_valid) (A.graph.dstFin hA.graph_valid) :=
          hsrc_eq ▸ hdst_eq ▸ P0
        have hP_isPath : P.IsPath :=
          walk_cast_isPath hsrc_eq hdst_eq P0
            (pathWalkSeg_isPath (F := F) hnod hlen hv_lt htag_spec hlink 0 pTags.length (by omega))
        have hP_len : P.length = pTags.length :=
          (walk_cast_length hsrc_eq hdst_eq P0).trans
            (pathWalkSeg_length (F := F) hlen hv_lt htag_spec hlink 0 pTags.length (by omega))
        have hP_edges : ∀ e ∈ P.edges, e.val ∈ pTags := by
          intro e he
          rw [walk_cast_edges hsrc_eq hdst_eq P0] at he
          exact mem_edges_pathWalkSeg_mem_pTags (F := F) hlen hv_lt htag_spec hlink 0
            pTags.length (by omega) e he
        have hP_sup : ∀ w, w ∈ P.support ↔
            ∃ k, k ≤ pTags.length ∧ ∃ hk : k < verts.length, verts[k]'hk = w.val := by
          intro w
          rw [walk_cast_support hsrc_eq hdst_eq P0,
            mem_support_pathWalkSeg_iff (F := F) hlen hv_lt htag_spec hlink 0 pTags.length
              (by omega) w]
          simp
        by_cases hn1 : hatI.n = 1
        · have hne := (isFeasible_of_n_eq_one hhatI_valid hn1 hatF).1 hhat_feas
          obtain ⟨i, hi_f⟩ := hne
          have hi_lt : i.val < hatPairs.length := by simpa [hatI] using i.isLt
          have hsp := mem_buildThreeCostPairs_spec hA hnod hv_lt (List.getElem_mem hi_lt)
          simp only [List.get_eq_getElem] at hsp
          obtain ⟨hab, hb_lt, -, ha_lt, hb_lt', -, -, -, -, q, -, hq_notP⟩ := hsp
          have ha0 : (hatPairs[i.val]'hi_lt).1.u = 0 := by omega
          have hb1 : (hatPairs[i.val]'hi_lt).1.v = 1 := by omega
          have hsub_F : A.graph.edgeFinset (hatPairs[i.val]'hi_lt).2 ⊆ F := fun j hj =>
            (hF_mem j).2 ⟨i, hi_f, hj⟩
          have hle_G : A.graph.toGraph ((A.zeroSet ∪ A.graph.edgeFinset
              (hatPairs[i.val]'hi_lt).2 : Finset _) : Set _) ≤ G :=
            A.graph.toGraph_mono (Finset.coe_subset.2 (Finset.union_subset_union_right hsub_F))
          have hu_s : (⟨verts[(hatPairs[i.val]'hi_lt).1.u]'ha_lt,
              hv_lt _ (List.getElem_mem ha_lt)⟩ : Fin A.graph.numVerts) =
              A.graph.srcFin hA.graph_valid :=
            Fin.ext (by
              change verts[(hatPairs[i.val]'hi_lt).1.u]'ha_lt = A.graph.s
              simpa [ha0] using hv0)
          have hv_t : (⟨verts[(hatPairs[i.val]'hi_lt).1.v]'hb_lt',
              hv_lt _ (List.getElem_mem hb_lt')⟩ : Fin A.graph.numVerts) =
              A.graph.dstFin hA.graph_valid := Fin.ext (by
                change verts[(hatPairs[i.val]'hi_lt).1.v]'hb_lt' = A.graph.t
                have hp1 : pTags.length = 1 := by omega
                simpa [hb1, hp1] using hvn)
          let qG : G.Walk (A.graph.srcFin hA.graph_valid) (A.graph.dstFin hA.graph_valid) :=
            hu_s ▸ hv_t ▸ q.mapLe hle_G
          have hqG_ed : ∀ e ∈ qG.edges, e.val ∉ pTags := by
            intro e he
            have : qG.edges = q.edges :=
              (walk_cast_edges hu_s hv_t (q.mapLe hle_G)).trans
                (Graph.Walk.edges_mapLe_eq_edges hle_G q)
            exact hq_notP e (this ▸ he)
          rw [hasTwoInternallyDisjointPaths_iff]
          refine ⟨P, qG.bypass, hP_isPath, qG.bypass_isPath, ?_, ?_⟩
          · intro e heP heQ
            exact hqG_ed e (qG.edges_bypass_subset_edges heQ) (hP_edges e heP)
          · rw [Graph.Walk.internallyDisjoint_def]
            intro w hwP _
            obtain ⟨k, hk, hk_lt, hkw⟩ := (hP_sup w).1 hwP
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl
            · exact Or.inl (Fin.ext (by change w.val = A.graph.s; exact hkw.symm.trans hv0))
            · exact Or.inr (Fin.ext (by
                change w.val = A.graph.t
                have hp1 : pTags.length = 1 := by omega
                exact hkw.symm.trans (by simpa [hp1] using hvn)))
        · have hn2 : 2 ≤ hatI.n := by omega
          have hcov := (hatI.coversVerts_iff hatF 1).1
            ((isFeasible_iff_coversVerts hhatI_valid hn2 hatF).1 hhat_feas)
          refine hasTwoInternallyDisjointPaths_of_path_ge_two P hP_isPath (by omega) ?_
          intro z hz_sup hzs hzt
          obtain ⟨k, hk_le, hk_lt, hkz⟩ := (hP_sup z).1 hz_sup
          have hk0 : k ≠ 0 := fun h => hzs (Fin.ext (by
            change z.val = A.graph.s; exact hkz.symm.trans (by simpa [h] using hv0)))
          have hkn : k ≠ pTags.length := fun h => hzt (Fin.ext (by
            change z.val = A.graph.t; exact hkz.symm.trans (by simpa [h] using hvn)))
          obtain ⟨i, hi_f, hiu, hiv⟩ := hcov k (by omega) (by omega)
          have hi_lt : i.val < hatPairs.length := by simpa [hatI] using i.isLt
          have hi_eq : hatI.edges[i] = (hatPairs[i.val]'hi_lt).1 := by
            simp [hatI, List.getElem_map]
          rw [hi_eq] at hiu hiv
          set a := (hatPairs[i.val]'hi_lt).1.u
          set b := (hatPairs[i.val]'hi_lt).1.v
          have hsp := mem_buildThreeCostPairs_spec hA hnod hv_lt (List.getElem_mem hi_lt)
          simp only [List.get_eq_getElem] at hsp
          obtain ⟨-, -, -, ha_lt, hb_lt, -, -, -, -, q, hq_sup, -⟩ := hsp
          have hreach1 : (G.deleteVerts {z}).Reachable (A.graph.srcFin hA.graph_valid)
              ⟨verts[a]'ha_lt, hv_lt _ (List.getElem_mem ha_lt)⟩ := by
            rw [reachable_deleteVerts_iff_exists_walk]
            have ha0 : (⟨verts[0 + a]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ :
                Fin A.graph.numVerts) = ⟨verts[a]'ha_lt, hv_lt _ (List.getElem_mem ha_lt)⟩ := by
              ext; simp
            let w10 := pathWalkSeg (F := F) hlen hv_lt htag_spec hlink 0 a (by omega)
            let w1 := hsrc_eq ▸ ha0 ▸ w10
            refine ⟨w1, by simp [G], fun w hw hmem => ?_⟩
            simp only [Set.mem_singleton_iff] at hmem
            rw [hmem] at hw
            have hw0 : z ∈ w10.support := (walk_cast_support hsrc_eq ha0 w10) ▸ hw
            rw [mem_support_pathWalkSeg_iff] at hw0
            obtain ⟨r, _, hra, hr_lt, hrz⟩ := hw0
            have := List.nodup_iff_injective_getElem.1 hnod
              (a₁ := ⟨r, hr_lt⟩) (a₂ := ⟨k, hk_lt⟩) (hrz.trans hkz.symm)
            have : r = k := congrArg Fin.val this
            omega
          have hreach2 : (G.deleteVerts {z}).Reachable
              ⟨verts[a]'ha_lt, hv_lt _ (List.getElem_mem ha_lt)⟩
              ⟨verts[b]'hb_lt, hv_lt _ (List.getElem_mem hb_lt)⟩ := by
            rw [reachable_deleteVerts_iff_exists_walk]
            have hsub_F : A.graph.edgeFinset (hatPairs[i.val]'hi_lt).2 ⊆ F := fun j hj =>
              (hF_mem j).2 ⟨i, hi_f, hj⟩
            have hle_G : A.graph.toGraph ((A.zeroSet ∪ A.graph.edgeFinset
                (hatPairs[i.val]'hi_lt).2 : Finset _) : Set _) ≤ G :=
              A.graph.toGraph_mono (Finset.coe_subset.2 (Finset.union_subset_union_right hsub_F))
            refine ⟨q.mapLe hle_G, by simp [G], fun w hw hmem => ?_⟩
            simp only [Set.mem_singleton_iff] at hmem
            rw [hmem, Graph.Walk.support_mapLe_eq_support] at hw
            rcases hq_sup z hw with hnot | hza | hzb
            · exact hnot (hkz ▸ List.getElem_mem hk_lt)
            · have := List.nodup_iff_injective_getElem.1 hnod
                (a₁ := ⟨k, hk_lt⟩) (a₂ := ⟨a, ha_lt⟩) (hkz.trans hza)
              have : k = a := congrArg Fin.val this
              omega
            · have := List.nodup_iff_injective_getElem.1 hnod
                (a₁ := ⟨k, hk_lt⟩) (a₂ := ⟨b, hb_lt⟩) (hkz.trans hzb)
              have : k = b := congrArg Fin.val this
              omega
          have hreach3 : (G.deleteVerts {z}).Reachable
              ⟨verts[b]'hb_lt, hv_lt _ (List.getElem_mem hb_lt)⟩
              (A.graph.dstFin hA.graph_valid) := by
            rw [reachable_deleteVerts_iff_exists_walk]
            have hbn : (⟨verts[b + (pTags.length - b)]'(by omega),
                hv_lt _ (List.getElem_mem (by omega))⟩ : Fin A.graph.numVerts) =
                A.graph.dstFin hA.graph_valid := by
              ext
              change verts[b + (pTags.length - b)]'(by omega) = A.graph.t
              have heq : b + (pTags.length - b) = pTags.length := by omega
              simpa [heq] using hvn
            let w30 := pathWalkSeg (F := F) hlen hv_lt htag_spec hlink b
              (pTags.length - b) (by omega)
            let w3 := hbn ▸ w30
            refine ⟨w3, by simp [G], fun w hw hmem => ?_⟩
            simp only [Set.mem_singleton_iff] at hmem
            rw [hmem] at hw
            have hw0 : z ∈ w30.support := (walk_cast_right_support hbn w30) ▸ hw
            rw [mem_support_pathWalkSeg_iff] at hw0
            obtain ⟨r, hbr, _, hr_lt, hrz⟩ := hw0
            have := List.nodup_iff_injective_getElem.1 hnod
              (a₁ := ⟨r, hr_lt⟩) (a₂ := ⟨k, hk_lt⟩) (hrz.trans hkz.symm)
            have : r = k := congrArg Fin.val this
            omega
          exact (hreach1.trans hreach2).trans hreach3
      have hF_cost : A.graph.actCost F ≤ hatI.totalCost hatF := by
        have hsplit : A.graph.actCost F =
            A.graph.actCostOn F (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∈ verts) +
            A.graph.actCostOn F
              (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∉ verts) := by
          rw [A.graph.actCost_eq_sum, A.graph.actCostOn_eq_sum, A.graph.actCostOn_eq_sum,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin A.graph.numVerts =>
              w.val ∈ verts)]
        have hVP_le : A.graph.actCostOn F
            (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∈ verts) ≤
            hatI.actCost hatF := by
          rw [hatI.actCost_eq_sum, A.graph.actCostOn_eq_sum]
          have hbij : ∑ w ∈ Finset.univ.filter (fun w : Fin A.graph.numVerts => w.val ∈ verts),
              A.graph.levelAt F w =
              ∑ k : Fin (hatI.n + 1),
                A.graph.levelAt F ⟨verts[k.val]'(by omega),
                  hv_lt _ (List.getElem_mem (by omega))⟩ := by
            symm
            refine Finset.sum_nbij
              (fun k : Fin (hatI.n + 1) =>
                (⟨verts[k.val]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩ :
                  Fin A.graph.numVerts))
              (fun k _ => by simp [List.getElem_mem]) ?_ ?_ (fun _ _ => rfl)
            · intro k1 _ k2 _ heq
              have := List.nodup_iff_injective_getElem.1 hnod
                (a₁ := ⟨k1.val, by omega⟩) (a₂ := ⟨k2.val, by omega⟩) (congrArg Fin.val heq)
              exact Fin.ext (congrArg (Fin.val (n := verts.length)) this)
            · intro w hw
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
              obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw
              exact ⟨⟨k, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _), Fin.ext hkw⟩
          rw [hbij]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [A.graph.levelAt_le_iff]
          intro j hj
          obtain ⟨i, hi_f, hj_i⟩ := (hF_mem j).1 hj
          have hi_lt : i.val < hatPairs.length := by simpa [hatI] using i.isLt
          have hsp := mem_buildThreeCostPairs_spec hA hnod hv_lt (List.getElem_mem hi_lt)
          simp only [List.get_eq_getElem] at hsp
          obtain ⟨hab, -, -, ha_lt, hb_lt, hlu, hlv, hlo, -, -⟩ := hsp
          set w : Fin A.graph.numVerts :=
            ⟨verts[k.val]'(by omega), hv_lt _ (List.getElem_mem (by omega))⟩
          have hj_le := A.graph.costAt_le_levelAt hj_i w
          have hi_eq : hatI.edges[i] = (hatPairs[i.val]'hi_lt).1 := by
            simp [hatI, List.getElem_map]
          have hci_le := hatI.costAt_le_levelAt hi_f k
          rw [hi_eq] at hci_le
          by_cases hku : k.val = (hatPairs[i.val]'hi_lt).1.u
          · have hwu : w.val = verts[(hatPairs[i.val]'hi_lt).1.u]'ha_lt := by
              simp only [w, hku]
            have h1 := hj_le.trans (hlu w hwu)
            rw [hku, ThreeCostEdge.costAt_u] at hci_le
            exact h1.trans hci_le
          · by_cases hkv : k.val = (hatPairs[i.val]'hi_lt).1.v
            · have hwv : w.val = verts[(hatPairs[i.val]'hi_lt).1.v]'hb_lt := by
                simp only [w, hkv]
              have h1 := hj_le.trans (hlv w hwv)
              rw [hkv, ThreeCostEdge.costAt_v _ (by omega)] at hci_le
              exact h1.trans hci_le
            · have hwu : w.val ≠ verts[(hatPairs[i.val]'hi_lt).1.u]'ha_lt := fun h => by
                have := List.nodup_iff_injective_getElem.1 hnod
                  (a₁ := ⟨k.val, by omega⟩) (a₂ := ⟨(hatPairs[i.val]'hi_lt).1.u, ha_lt⟩) h
                exact hku (congrArg Fin.val this)
              have hwv : w.val ≠ verts[(hatPairs[i.val]'hi_lt).1.v]'hb_lt := fun h => by
                have := List.nodup_iff_injective_getElem.1 hnod
                  (a₁ := ⟨k.val, by omega⟩) (a₂ := ⟨(hatPairs[i.val]'hi_lt).1.v, hb_lt⟩) h
                exact hkv (congrArg Fin.val this)
              have h0 := hlo w (List.getElem_mem (by omega)) hwu hwv
              omega
        have hOut_le : A.graph.actCostOn F
            (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∉ verts) ≤
            hatI.midCostSum hatF := by
          rw [A.graph.actCostOn_eq_sum, hatI.midCostSum_eq_sum]
          calc ∑ w ∈ Finset.univ.filter (fun w : Fin A.graph.numVerts => w.val ∉ verts),
                A.graph.levelAt F w
              ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin A.graph.numVerts => w.val ∉ verts),
                  ∑ i ∈ hatF, A.graph.levelAt
                    (A.graph.edgeFinset (hatPairs[i.val]'(by simpa [hatI] using i.isLt)).2) w := by
                refine Finset.sum_le_sum fun w _ => ?_
                rw [A.graph.levelAt_le_iff]
                intro j hj
                obtain ⟨i, hi_f, hj_i⟩ := (hF_mem j).1 hj
                exact (A.graph.costAt_le_levelAt hj_i w).trans
                  (Finset.single_le_sum
                    (f := fun i : Fin hatI.edges.length =>
                      A.graph.levelAt
                        (A.graph.edgeFinset (hatPairs[i.val]'(by simpa [hatI] using i.isLt)).2) w)
                    (fun _ _ => Nat.zero_le _) hi_f)
            _ = ∑ i ∈ hatF, A.graph.actCostOn
                  (A.graph.edgeFinset (hatPairs[i.val]'(by simpa [hatI] using i.isLt)).2)
                  (Finset.univ.filter fun w : Fin A.graph.numVerts => w.val ∉ verts) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => (A.graph.actCostOn_eq_sum _ _).symm
            _ ≤ ∑ i ∈ hatF, hatI.edges[i].midCost := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hi_lt : i.val < hatPairs.length := by simpa [hatI] using i.isLt
                have hsp := mem_buildThreeCostPairs_spec hA hnod hv_lt (List.getElem_mem hi_lt)
                have hi_eq : hatI.edges[i] = (hatPairs[i.val]'hi_lt).1 := by
                  simp [hatI, List.getElem_map]
                rw [hi_eq]
                exact hsp.2.2.2.2.2.2.2.2.1
        rw [hsplit, hatI.totalCost_eq]
        exact Nat.add_le_add hVP_le hOut_le
      exact ⟨hF_feas, hF_cost⟩

/-- Exactness and optimality of `solveAugFromThreeCost`: whenever `solve3` solves *3-Cost
Hamiltonian Activation 2-DP Augmentation* exactly on valid instances,
`solveAugFromThreeCost solve3` solves *Activation 2-DP Augmentation* exactly on valid instances. -/
theorem solveAugFromThreeCost_spec
    {solve3 : ThreeCostInstance → Option (List ℕ)}
    (hsolve3 : ∀ I : ThreeCostInstance, I.Valid →
      (∀ L, solve3 I = some L →
        I.IsFeasible (I.edgeFinset L) ∧
        ∀ F : Finset (Fin I.edges.length), I.IsFeasible F →
          I.totalCost (I.edgeFinset L) ≤ I.totalCost F) ∧
      (solve3 I = none → ∀ F : Finset (Fin I.edges.length), ¬ I.IsFeasible F))
    {A : AugInstance} (hA : A.Valid) :
    (∀ L, solveAugFromThreeCost solve3 A = some L →
      A.IsFeasible hA (A.graph.edgeFinset L) ∧
      ∀ F : Finset (Fin A.graph.edges.length), A.IsFeasible hA F →
        A.graph.actCost (A.graph.edgeFinset L) ≤ A.graph.actCost F) ∧
    (solveAugFromThreeCost solve3 A = none →
      ∀ F : Finset (Fin A.graph.edges.length), ¬ A.IsFeasible hA F) := by
  obtain ⟨verts, pTags, hfind, hnod, hlen, htags_pos, hhead, hlast, hv_lt, htag_spec, hlink⟩ :=
    findSimplePath_spec hA
  set hatPairs := buildThreeCostPairs A verts pTags
  set hatI : ThreeCostInstance := ⟨verts.length - 1, hatPairs.map Prod.fst⟩
  have hhatI_valid : hatI.Valid := by
    refine ⟨by simp [hatI, hlen]; omega, ?_⟩
    intro e he
    obtain ⟨⟨e', origNZ⟩, hmem, rfl⟩ := List.mem_map.1 he
    obtain ⟨hab, hb, -⟩ := mem_buildThreeCostPairs_spec hA hnod hv_lt hmem
    exact ⟨hab, by dsimp [hatI]; omega⟩
  have hv0 : verts[0]'(by omega) = A.graph.s := by
    cases verts with
    | nil => simp at hlen
    | cons v0 _ => simpa using hhead
  have hvn : verts[pTags.length]'(by omega) = A.graph.t := by
    have hne : verts ≠ [] := by intro h; simp [h] at hlen
    have hl := List.getLast?_eq_some_getLast hne
    rw [hlast] at hl
    have ht := (Option.some.inj hl).symm
    rw [List.getLast_eq_getElem] at ht
    simpa [hlen] using ht
  have hforward := solveAugFromThreeCost_forward hA hnod hlen htags_pos hv_lt htag_spec hlink
    hv0 hvn
  have hspec3 := hsolve3 hatI hhatI_valid
  constructor
  · intro L hsol
    unfold solveAugFromThreeCost at hsol
    rw [hfind] at hsol
    simp only [Option.elim_some] at hsol
    cases h3 : solve3 hatI with
    | none => simp [hatPairs, hatI, h3] at hsol
    | some hatL =>
      simp only [hatPairs, hatI, h3, Option.map_some, Option.some.injEq] at hsol
      obtain ⟨hhat_feas, hhat_opt⟩ := hspec3.1 hatL h3
      obtain ⟨hF_feas, hF_cost⟩ := solveAugFromThreeCost_backward hA hnod hlen htags_pos hv_lt
        htag_spec hlink hv0 hvn hatL hhat_feas
      rw [← hsol]
      refine ⟨hF_feas, fun F' hF' => ?_⟩
      obtain ⟨hatF', hhatF'_feas, hhatF'_cost⟩ := hforward F' hF'
      exact hF_cost.trans ((hhat_opt hatF' hhatF'_feas).trans hhatF'_cost)
  · intro hnone F' hF'
    unfold solveAugFromThreeCost at hnone
    rw [hfind] at hnone
    simp only [Option.elim_some] at hnone
    cases h3 : solve3 hatI with
    | none =>
      obtain ⟨hatF', hhatF'_feas, -⟩ := hforward F' hF'
      exact hspec3.2 h3 hatF' hhatF'_feas
    | some hatL =>
      simp [hatPairs, hatI, h3] at hnone

/-! ### Polynomial-time certificates for lifting and composing the reduction -/

private abbrev encVP : (AugInstance × (List ℕ × List ℕ)) ↪ List Bool :=
  encPair encAugInstance (encPair encEdgeList encEdgeList)

private abbrev encThreePair : (ThreeCostEdge × List ℕ) ↪ List Bool :=
  encPair encThreeCostEdge encEdgeList

private theorem computableInPolyTime_liftThreeCostSol :
    ComputableInPolyTime
      (fun q : (AugInstance × List (ThreeCostEdge × List ℕ)) × List ℕ =>
        liftThreeCostSol q.1.1 q.1.2 q.2)
      (encPair (encPair encAugInstance (encList encThreePair)) encEdgeList) encEdgeList := by
  unfold liftThreeCostSol
  dsimp only
  let encP := encPair encAugInstance (encList encThreePair)
  let encQ := encPair encP encEdgeList
  have hA : ComputableInPolyTime (fun q => q.1.1) encQ encAugInstance :=
    (fst encAugInstance _).comp (fst encP encEdgeList)
  have hpairs : ComputableInPolyTime (fun q => q.1.2) encQ (encList encThreePair) :=
    (snd encAugInstance _).comp (fst encP encEdgeList)
  have hL : ComputableInPolyTime (fun q => q.2) encQ encEdgeList := snd encP encEdgeList
  have hfilt : ComputableInPolyTime
      (fun q => q.2.filter fun i => decide (i < q.1.2.length)) encQ encEdgeList :=
    filterWith
      (unary_lt' (snd (encList encThreePair) encUnary)
        ((ComputableInPolyTime.length encThreePair).comp (fst (encList encThreePair) encUnary)))
      hpairs hL
  have hraw : ComputableInPolyTime
      (fun q => (q.2.filter fun i => decide (i < q.1.2.length)).flatMap fun i =>
        (q.1.2.getD i (defaultThreeCostEdge, [])).2) encQ encEdgeList :=
    flatMapWith
      ((snd encThreeCostEdge encEdgeList).comp
        (listGetDWithInput (fst (encList encThreePair) encUnary)
          (snd (encList encThreePair) encUnary) (defaultThreeCostEdge, [])))
      hpairs hfilt
  exact computableInPolyTime_normalizeEdges.comp
    ((encAugInstance_graph_polyTime hA).prod hraw)

/-- Polynomial-time Turing reduction certificate for `solveAugFromThreeCost`. -/
theorem computableInPolyTime_solveAugFromThreeCost
    {solve3 : ThreeCostInstance → Option (List ℕ)}
    (hsolve3 : ComputableInPolyTime solve3 encThreeCostInstance encOptEdgeList) :
    ComputableInPolyTime (solveAugFromThreeCost solve3) encAugInstance encOptEdgeList := by
  unfold solveAugFromThreeCost
  dsimp only
  have hbody : ComputableInPolyTime
      (fun vp : AugInstance × (List ℕ × List ℕ) =>
        let hatPairs := buildThreeCostPairs vp.1 vp.2.1 vp.2.2
        let hatI : ThreeCostInstance := ⟨vp.2.1.length - 1, hatPairs.map Prod.fst⟩
        (solve3 hatI).map fun hatL => liftThreeCostSol vp.1 hatPairs hatL)
      encVP encOptEdgeList := by
    have hA : ComputableInPolyTime (fun vp => vp.1) encVP encAugInstance := fst encAugInstance _
    have hpairs := computableInPolyTime_buildThreeCostPairs
    have hn : ComputableInPolyTime (fun vp => vp.2.1.length - 1) encVP encUnary :=
      unary_sub.comp (((ComputableInPolyTime.length encUnary).comp
        ((fst encEdgeList encEdgeList).comp (snd encAugInstance _))).prod (const 1))
    have hhatI : ComputableInPolyTime
        (fun vp => (⟨vp.2.1.length - 1, (buildThreeCostPairs vp.1 vp.2.1 vp.2.2).map Prod.fst⟩ :
          ThreeCostInstance)) encVP encThreeCostInstance :=
      encThreeCostInstance_mk_polyTime hn
        ((ComputableInPolyTime.map (fst encThreeCostEdge encEdgeList)).comp hpairs)
    have hres := hsolve3.comp hhatI
    have hlift : ComputableInPolyTime
        (fun q : (AugInstance × (List ℕ × List ℕ)) × List ℕ =>
          liftThreeCostSol q.1.1 (buildThreeCostPairs q.1.1 q.1.2.1 q.1.2.2) q.2)
        (encPair encVP encEdgeList) encEdgeList :=
      computableInPolyTime_liftThreeCostSol.comp
        (((hA.comp (fst encVP encEdgeList)).prod (hpairs.comp (fst encVP encEdgeList))).prod
          (snd encVP encEdgeList))
    exact optionMapWithInput hres hlift
  exact optionElimWithInput computableInPolyTime_findSimplePath (const none) hbody

/-! ### Section 3 Corollary and Theorem 1 (part 1) -/

/-- **Corollary (§3, lines 422–425)**: If *3-Cost Hamiltonian Activation 2-DP Augmentation* admits
an exact polynomial-time algorithm, then so does *Activation 2-DP Augmentation*. -/
theorem admitsPolyTimeExactAug_of_threeCost :
    AdmitsPolyTimeExactThreeCost → AdmitsPolyTimeExactAug := by
  intro h3
  obtain ⟨solve3, hpoly3, hspec3⟩ := admitsPolyTimeExactThreeCost_iff.1 h3
  exact admitsPolyTimeExactAug_iff.2
    ⟨solveAugFromThreeCost solve3,
      computableInPolyTime_solveAugFromThreeCost hpoly3,
      fun _ hA => solveAugFromThreeCost_spec hspec3 hA⟩

/-- **Theorem 1 (part 1)**: *Activation 2-DP Augmentation* admits an exact
polynomial-time algorithm. -/
theorem admitsPolyTimeExactAug : AdmitsPolyTimeExactAug :=
  admitsPolyTimeExactAug_of_threeCost admitsPolyTimeExactThreeCost

end Papers.arxiv_2307_12646
