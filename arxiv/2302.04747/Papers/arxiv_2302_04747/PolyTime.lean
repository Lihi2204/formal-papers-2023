module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.PolyTimeApprox
public import Papers.arxiv_2302_04747.Algorithm

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Multi-Tape Turing Machine Certificates for Planar DST and MR-DST

This module wires the distance-scaling reduction (`scaleMRDSTInstance`, Lemma 5), exact zero-cost
solver (`zeroCostMask`), explicit-stack Algorithm 1 (`algo1Scheme`, Lemmas 8 & 13), and
graph-preserving node-weighted reduction (`NatNodeWeightedMRDSTInstance.toNatEdgeWeighted`) into
end-to-end deterministic polynomial-time approximation algorithms certified under
`Turing.MultiTapeTM.ComputableInPolyTime`.

## Main definitions

* `Papers.arxiv_2302_04747.planarDSTApproxMask`: polynomial-time `(3/2)·(6·⌈log₂ k⌉ + 1)`-approx
  solver for edge-weighted planar Directed Steiner Tree.
* `Papers.arxiv_2302_04747.planarMRDSTApproxMask`: polynomial-time
  `(3/2)·(8·(R + ⌈log₂ k⌉) + 1)`-approx solver for edge-weighted planar Multi-Rooted DST.
* `Papers.arxiv_2302_04747.steinerNodesOfMask`,
  `Papers.arxiv_2302_04747.planarNodeWeightedDSTApprox`,
  `Papers.arxiv_2302_04747.planarNodeWeightedMRDSTApprox`: polynomial-time approximation solvers
  for node-weighted planar DST and MR-DST.

## Main results

* `Papers.arxiv_2302_04747.computableInPolyTime_planar_dst_approx`,
  `Papers.arxiv_2302_04747.computableInPolyTime_planar_dst_approx_logb` (**Theorem 1**,
  polynomial-time `ComputableInPolyTime` certificate).
* `Papers.arxiv_2302_04747.computableInPolyTime_planar_mrdst_approx`,
  `Papers.arxiv_2302_04747.computableInPolyTime_planar_mrdst_approx_logb` (**Theorem 2**,
  polynomial-time `ComputableInPolyTime` certificate).
* `Papers.arxiv_2302_04747.computableInPolyTime_planar_nodeWeighted_dst_approx`,
  `Papers.arxiv_2302_04747.computableInPolyTime_planar_nodeWeighted_mrdst_approx`
  (**Node-Weighted Planar DST & MR-DST**, polynomial-time `ComputableInPolyTime` certificates).
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Algorithms.StackRecursion Cslib.Algorithms.StackRecursion.Scheme
  Cslib.Complexity Cslib.Complexity.Graph Cslib.GenericRAM Turing.MultiTapeTM
open scoped Cslib.Complexity List

/-! ### Top-Level Root, Fuel, and Polynomial-Time Certification of Clocked Algorithm 1 -/

/-- Initial polynomial upper bound `est₀ = k · (2 · k · n' + n') + 1` on `optCost` after
`scaleMRDSTInstance I 2` (Lemma 5 with `ε = 1 / 2`). -/
@[expose] def algo1InitEst (W : WorkInst) : ℕ :=
  W.terminals.length * (2 * W.terminals.length * W.verts.length + W.verts.length) + 1

/-- Validity guard for the scaled working instance returned by `scaleMRDSTInstance I 2`. -/
def algo1RootCond (res : WorkInst × ℕ) : Bool :=
  decide (0 < res.2) && (res.1.roots.all fun r => memNat r res.1.verts) &&
    (res.1.terminals.all fun t => memNat t res.1.verts)

/-- Non-trivial root node constructor for Algorithm 1. -/
def algo1RootThen (p : NatMRDSTInstance × WorkInst) : RecNode :=
  (scaledCostTable p.1.graph.edges.length p.2.edges, { p.2 with est := algo1InitEst p.2 })

/-- Construct the root node of `algo1Scheme` from `(I, scaleMRDSTInstance I 2)`. -/
def algo1RootFromScaled (p : NatMRDSTInstance × (WorkInst × ℕ)) : RecNode :=
  if algo1RootCond p.2 then algo1RootThen (p.1, p.2.1)
  else ([], { verts := [], edges := [], roots := [], terminals := [], est := 0 })

/-- Root recursive node for Algorithm 1 on a concrete input `I : NatMRDSTInstance`. -/
def algo1Root (I : NatMRDSTInstance) : RecNode :=
  algo1RootFromScaled (I, scaleMRDSTInstance I 2)

/-- Step fuel for the explicit-stack run of Algorithm 1 on `I : NatMRDSTInstance`. -/
@[expose] def algo1FuelOfNode (x : RecNode) : ℕ :=
  2 * algo1NodeBound x.2.terminals.length x.2.est

/-- Polynomial step budget `2 · algo1NodeBound k est₀` for running `algo1Scheme` on `I`. -/
@[expose] def algo1Fuel (I : NatMRDSTInstance) : ℕ :=
  algo1FuelOfNode (algo1Root I)

/-- `algo1InitEst` is computable in polynomial time. -/
theorem computableInPolyTime_algo1InitEst :
    ComputableInPolyTime algo1InitEst encWorkInst encNat := by
  unfold algo1InitEst
  have hT := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp
      (encWorkInst_terminals_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))))
  have hV := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp
      (encWorkInst_verts_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))))
  have h2T := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hT)
  have h2TV := ComputableInPolyTime.binary_mul.comp (h2T.prod hV)
  have hsum := ComputableInPolyTime.binary_add.comp (h2TV.prod hV)
  have hprod := ComputableInPolyTime.binary_mul.comp (hT.prod hsum)
  exact ComputableInPolyTime.binary_add.comp (hprod.prod (ComputableInPolyTime.const 1))

/-- `algo1RootCond` is computable in polynomial time. -/
private theorem computableInPolyTime_algo1RootCond :
    ComputableInPolyTime algo1RootCond (encPair encWorkInst encNat) encBool := by
  unfold algo1RootCond
  let encS := encPair encWorkInst encNat
  have hW' := ComputableInPolyTime.fst encWorkInst encNat
  have hΔ := ComputableInPolyTime.snd encWorkInst encNat
  have hV' := encWorkInst_verts_polyTime hW'
  have hR' := encWorkInst_roots_polyTime hW'
  have hT' := encWorkInst_terminals_polyTime hW'
  have hposΔ : ComputableInPolyTime (fun res : WorkInst × ℕ => decide (0 < res.2)) encS encBool :=
    ComputableInPolyTime.binary_lt.comp ((ComputableInPolyTime.const 0).prod hΔ)
  have hallR : ComputableInPolyTime
      (fun res : WorkInst × ℕ => res.1.roots.all fun r => memNat r res.1.verts) encS encBool :=
    ComputableInPolyTime.allWithInput hR'
      (computableInPolyTime_memNat.comp
        ((ComputableInPolyTime.snd encS encNat).prod
          (hV'.comp (ComputableInPolyTime.fst encS encNat))))
  have hallT : ComputableInPolyTime
      (fun res : WorkInst × ℕ => res.1.terminals.all fun t => memNat t res.1.verts) encS encBool :=
    ComputableInPolyTime.allWithInput hT'
      (computableInPolyTime_memNat.comp
        ((ComputableInPolyTime.snd encS encNat).prod
          (hV'.comp (ComputableInPolyTime.fst encS encNat))))
  exact boolAndPoly (boolAndPoly hposΔ hallR) hallT

/-- `algo1RootThen` is computable in polynomial time. -/
private theorem computableInPolyTime_algo1RootThen :
    ComputableInPolyTime algo1RootThen (encPair encNatMRDSTInstance encWorkInst) encRecNode := by
  unfold algo1RootThen
  let encP := encPair encNatMRDSTInstance encWorkInst
  have hI := ComputableInPolyTime.fst encNatMRDSTInstance encWorkInst
  have hW' := ComputableInPolyTime.snd encNatMRDSTInstance encWorkInst
  have hG : ComputableInPolyTime (fun p : NatMRDSTInstance × WorkInst => p.1.graph)
      encP encGraph :=
    (by polytime : ComputableInPolyTime NatMRDSTInstance.graph
      encNatMRDSTInstance encGraph).comp hI
  have hm0 : ComputableInPolyTime (fun p : NatMRDSTInstance × WorkInst => p.1.graph.edges.length)
      encP encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp
      ((ComputableInPolyTime.snd (encList encNat) (encList (encPair encNat encNat))).comp hG)
  have hcosts := computableInPolyTime_scaledCostTable.comp
    (hm0.prod (encWorkInst_edges_polyTime hW'))
  have hW_est : ComputableInPolyTime
      (fun p : NatMRDSTInstance × WorkInst =>
        ({ p.2 with est := algo1InitEst p.2 } : WorkInst)) encP encWorkInst :=
    encWorkInst_mk_polyTime (encWorkInst_verts_polyTime hW') (encWorkInst_edges_polyTime hW')
      (encWorkInst_roots_polyTime hW') (encWorkInst_terminals_polyTime hW')
      (computableInPolyTime_algo1InitEst.comp hW')
  exact hcosts.prod hW_est

/-- `algo1RootFromScaled` is computable in polynomial time. -/
private theorem computableInPolyTime_algo1RootFromScaled :
    ComputableInPolyTime algo1RootFromScaled
      (encPair encNatMRDSTInstance (encPair encWorkInst encNat)) encRecNode := by
  unfold algo1RootFromScaled
  let encS := encPair encWorkInst encNat
  have hI := ComputableInPolyTime.fst encNatMRDSTInstance encS
  have hres := ComputableInPolyTime.snd encNatMRDSTInstance encS
  exact (computableInPolyTime_algo1RootCond.comp hres).ite
    (computableInPolyTime_algo1RootThen.comp (hI.prod hres.fst'))
    (ComputableInPolyTime.const
      (([], { verts := [], edges := [], roots := [], terminals := [], est := 0 }) : RecNode))

/-- `algo1Root` is computable in polynomial time. -/
theorem computableInPolyTime_algo1Root :
    ComputableInPolyTime algo1Root encNatMRDSTInstance encRecNode := by
  have hid : ComputableInPolyTime (fun I : NatMRDSTInstance => I)
      encNatMRDSTInstance encNatMRDSTInstance :=
    ComputableInPolyTime.id' (encIn := encNatMRDSTInstance)
  have htwo : ComputableInPolyTime (fun _ : NatMRDSTInstance => (2 : ℕ))
      encNatMRDSTInstance encNat :=
    ComputableInPolyTime.const (encIn := encNatMRDSTInstance) (encOut := encNat) 2
  have hbeta : ∀ (f : NatMRDSTInstance → ℕ → WorkInst × ℕ),
      (fun I => (fun p : NatMRDSTInstance × ℕ => f p.1 p.2) (I, 2)) =
        fun I => f I 2 := fun _ => rfl
  have hscale2 : ComputableInPolyTime (fun I : NatMRDSTInstance => scaleMRDSTInstance I 2)
      encNatMRDSTInstance (encPair encWorkInst encNat) :=
    hbeta scaleMRDSTInstance ▸ computableInPolyTime_scaleMRDSTInstance.comp (hid.prod htwo)
  have hpair : ComputableInPolyTime
      (fun I : NatMRDSTInstance => (I, scaleMRDSTInstance I 2))
      encNatMRDSTInstance (encPair encNatMRDSTInstance (encPair encWorkInst encNat)) :=
    hid.prod hscale2
  exact computableInPolyTime_algo1RootFromScaled.comp hpair

/-- `algo1FuelOfNode` is computable in polynomial time. -/
private theorem computableInPolyTime_algo1FuelOfNode :
    ComputableInPolyTime algo1FuelOfNode encRecNode encNat := by
  have hW := ComputableInPolyTime.snd (encList encNat) encWorkInst
  have hk := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp (encWorkInst_terminals_polyTime hW))
  have he := encWorkInst_est_polyTime hW
  have hk0 := natBeqPoly hk (ComputableInPolyTime.const 0)
  have he0 := natBeqPoly he (ComputableInPolyTime.const 0)
  have hor := hk0.ite (ComputableInPolyTime.const true) he0
  have hk2 := ComputableInPolyTime.binary_mul.comp (hk.prod hk)
  have he2 := ComputableInPolyTime.binary_mul.comp (he.prod he)
  have h2k2 := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hk2)
  have hnb := hor.ite (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.binary_mul.comp (h2k2.prod he2))
  have hres := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hnb)
  have heq : algo1FuelOfNode = fun x =>
      2 * (if (if (x.2.terminals.length == 0) then true else (x.2.est == 0)) then 1
        else 2 * (x.2.terminals.length * x.2.terminals.length) * (x.2.est * x.2.est)) := by
    funext x
    unfold algo1FuelOfNode
    by_cases h1 : x.2.terminals.length = 0
    · rw [h1, algo1NodeBound_zero_left]; simp
    · by_cases h2 : x.2.est = 0
      · rw [h2, algo1NodeBound_zero_right]; simp [h1]
      · have hb1 : (x.2.terminals.length == 0) = false := beq_eq_false_iff_ne.mpr h1
        have hb2 : (x.2.est == 0) = false := beq_eq_false_iff_ne.mpr h2
        rw [algo1NodeBound_pos h1 h2]
        simp [hb1, hb2, sq]
  rw [heq]
  exact hres

/-- `algo1Fuel` is computable in polynomial time. -/
theorem computableInPolyTime_algo1Fuel :
    ComputableInPolyTime algo1Fuel encNatMRDSTInstance encNat :=
  computableInPolyTime_algo1FuelOfNode.comp computableInPolyTime_algo1Root

/-- Unconditional reflexivity of `WorkInst.SubOf` on `(algo1Root I).2` for EVERY input
`I : NatMRDSTInstance`. -/
theorem algo1Root_subOf_self (I : NatMRDSTInstance) :
    (algo1Root I).2.SubOf (algo1Root I).2 := by
  unfold algo1Root algo1RootFromScaled algo1RootCond algo1RootThen
  dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, memNat_eq_true_iff] at hcond
    obtain ⟨⟨-, hR_V⟩, hT_V⟩ := hcond
    let res := scaleMRDSTInstance I 2
    let W' := res.1
    have hV_nd : W'.verts.Nodup := (nodup_dedupNat I.graph.vertices).filter _
    have hR_nd : W'.roots.Nodup := nodup_dedupNat I.roots
    have hT_nd : W'.terminals.Nodup := nodup_dedupNat I.terminals
    have hE_V : ∀ e ∈ W'.edges, e.1.1 ∈ W'.verts ∧ e.1.2 ∈ W'.verts :=
      scaleMRDSTInstance_edge_endpoints I 2
    have hR_len : W'.roots.length ≤ W'.verts.length := by
      have hcard := Finset.card_le_card (s := W'.roots.toFinset) (t := W'.verts.toFinset)
        fun r hr => List.mem_toFinset.mpr (hR_V r (List.mem_toFinset.mp hr))
      rwa [List.toFinset_card_of_nodup hR_nd, List.toFinset_card_of_nodup hV_nd] at hcard
    exact ⟨hV_nd, hR_nd, hT_nd, fun _ h => h, le_rfl, le_rfl,
      fun e he => ⟨(hE_V e he).1, (hE_V e he).2, e, he, rfl⟩,
      hR_V, hR_len, hT_V, le_rfl, le_rfl⟩
  · exact ⟨List.nodup_nil, List.nodup_nil, List.nodup_nil, (fun _ h => h), le_rfl, le_rfl,
      (fun _ h => by cases h), (fun _ h => by cases h), le_rfl, (fun _ h => by cases h),
      le_rfl, le_rfl⟩

/-- Explicit degree-8 polynomial bound on `algo1Fuel I` in `(encNatMRDSTInstance I).length`. -/
theorem polyBounded_algo1Fuel :
    PolyBounded (fun I => (encNatMRDSTInstance I).length) algo1Fuel := by
  refine PolyBounded.of_forall_le 66 8 fun I => ?_
  set L := (encNatMRDSTInstance I).length
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
  have h1_le_p8 : 1 ≤ (L + 1) ^ 8 := Nat.one_le_pow 8 (L + 1) hL1
  unfold algo1Fuel algo1FuelOfNode algo1Root algo1RootFromScaled algo1RootCond algo1RootThen
  dsimp only
  split_ifs with hcond
  · let W' := (scaleMRDSTInstance I 2).1
    have hV_le : W'.verts.length ≤ L := by
      have h1 : W'.verts.length ≤ (dedupNat I.graph.vertices).length := List.length_filter_le _ _
      have h2 : (dedupNat I.graph.vertices).length ≤ I.graph.vertices.length :=
        length_dedupNat_le I.graph.vertices
      have h3 : I.graph.vertices.length ≤ (encList encNat I.graph.vertices).length :=
        length_le_length_encList encNat I.graph.vertices
      have h4 : (encList encNat I.graph.vertices).length ≤ (encGraph I.graph).length := by
        rw [encGraph_apply, length_encPair]; dsimp only; omega
      exact h1.trans (h2.trans (h3.trans (h4.trans (encNatMRDSTInstance_graph_length_le I))))
    have hT_le : W'.terminals.length ≤ L := by
      have h1 : W'.terminals.length ≤ I.terminals.length := length_dedupNat_le I.terminals
      have h2 : I.terminals.length ≤ (encList encNat I.terminals).length :=
        length_le_length_encList encNat I.terminals
      exact h1.trans (h2.trans (encNatMRDSTInstance_terminals_length_le I))
    have hest_le : algo1InitEst W' ≤ 4 * (L + 1) ^ 3 := by
      unfold algo1InitEst
      have hT1 : W'.terminals.length ≤ L + 1 := by omega
      have hV1 : W'.verts.length ≤ L + 1 := by omega
      have hTV : W'.terminals.length * W'.verts.length ≤ (L + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hT1 hV1
      have hinner : 2 * W'.terminals.length * W'.verts.length + W'.verts.length ≤
          3 * (L + 1) ^ 2 := by
        have hV2 : W'.verts.length ≤ (L + 1) ^ 2 := by
          rw [sq]; exact hV1.trans (Nat.le_mul_of_pos_right _ hL1)
        rw [mul_assoc]
        omega
      have hmul : W'.terminals.length *
            (2 * W'.terminals.length * W'.verts.length + W'.verts.length) ≤
          3 * (L + 1) ^ 3 := by
        calc W'.terminals.length *
              (2 * W'.terminals.length * W'.verts.length + W'.verts.length)
            ≤ (L + 1) * (3 * (L + 1) ^ 2) := Nat.mul_le_mul hT1 hinner
          _ = 3 * (L + 1) ^ 3 := by ring
      have h13 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) hL1
      omega
    change 2 * algo1NodeBound W'.terminals.length (algo1InitEst W') ≤ 66 * (L + 1) ^ 8
    by_cases h0 : W'.terminals.length = 0
    · rw [h0, algo1NodeBound_zero_left]; omega
    · by_cases he0 : algo1InitEst W' = 0
      · rw [he0, algo1NodeBound_zero_right]; omega
      · rw [algo1NodeBound_pos h0 he0]
        have hk2 : W'.terminals.length ^ 2 ≤ (L + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega : W'.terminals.length ≤ L + 1) 2
        have he2 : (algo1InitEst W') ^ 2 ≤ 16 * (L + 1) ^ 6 := by
          calc (algo1InitEst W') ^ 2 ≤ (4 * (L + 1) ^ 3) ^ 2 := Nat.pow_le_pow_left hest_le 2
            _ = 16 * (L + 1) ^ 6 := by ring
        have hprod : W'.terminals.length ^ 2 * (algo1InitEst W') ^ 2 ≤ 16 * (L + 1) ^ 8 := by
          calc W'.terminals.length ^ 2 * (algo1InitEst W') ^ 2
              ≤ (L + 1) ^ 2 * (16 * (L + 1) ^ 6) := Nat.mul_le_mul hk2 he2
            _ = 16 * (L + 1) ^ 8 := by ring
        calc 2 * (2 * W'.terminals.length ^ 2 * (algo1InitEst W') ^ 2)
            = 4 * (W'.terminals.length ^ 2 * (algo1InitEst W') ^ 2) := by ring
          _ ≤ 4 * (16 * (L + 1) ^ 8) := Nat.mul_le_mul_left 4 hprod
          _ = 64 * (L + 1) ^ 8 := by ring
          _ ≤ 66 * (L + 1) ^ 8 := Nat.mul_le_mul_right _ (by decide)
  · change 2 * algo1NodeBound 0 0 ≤ 66 * (L + 1) ^ 8
    rw [algo1NodeBound_zero_left]
    omega

/-- **Polynomial-time certification of the clocked explicit-stack Algorithm 1**:
`(algo1Scheme isMulti).run algo1Fuel algo1Root` is `Turing.MultiTapeTM.ComputableInPolyTime` for
both single-rooted (`isMulti = false`) and multi-rooted (`isMulti = true`) modes. -/
theorem computableInPolyTime_algo1Run (isMulti : Bool) :
    ComputableInPolyTime ((algo1Scheme isMulti).run algo1Fuel algo1Root)
      encNatMRDSTInstance (encOption (encOption encBits)) := by
  let cleaf := NativeCertificate.ofPolyTime computableInPolyTime_algo1Leaf
  let cfuel := NativeCertificate.ofPolyTime computableInPolyTime_algo1Fuel
  let croot := NativeCertificate.ofPolyTime computableInPolyTime_algo1Root
  let cert := Scheme.certificate (algo1Scheme_polyTime isMulti) cleaf cfuel croot
  obtain ⟨K, hK⟩ := Scheme.certificate_le (algo1Scheme_polyTime isMulti) cleaf
  obtain ⟨p, hp, hpmono, hple⟩ := exists_mono_poly_cert computableInPolyTime_algo1Leaf
  let size : NatMRDSTInstance → ℕ := fun I => (encNatMRDSTInstance I).length
  let F : NatMRDSTInstance → ℕ := fun I => algo1FrameBound (algo1Root I).1 (algo1Root I).2
  let H : NatMRDSTInstance → ℕ := fun I =>
    (algo1Root I).2.est.size + (algo1Root I).2.terminals.length + 2
  have hroot_len : PolyBounded size (fun I => (encRecNode (algo1Root I)).length) :=
    computableInPolyTime_algo1Root.polyBounded_length
  have hF_poly : PolyBounded size F :=
    (((PolyBounded.const 2000).mul
      (((PolyBounded.const 2).mul hroot_len).add (PolyBounded.const 1) |>.pow 3))).mono
        fun I => algo1FrameBound_le_encRecNode (algo1Root I)
  have hH_poly : PolyBounded size H := by
    have hbd : ∀ I, H I ≤ 2 * (encRecNode (algo1Root I)).length + 2 := by
      intro I
      unfold H
      have hW : (encWorkInst (algo1Root I).2).length ≤ (encRecNode (algo1Root I)).length := by
        rw [length_encPair]; omega
      have he : (algo1Root I).2.est.size ≤ (encWorkInst (algo1Root I).2).length := by
        rw [← length_encNat_eq_size]; exact encWorkInst_est_length_le _
      have ht : (algo1Root I).2.terminals.length ≤ (encWorkInst (algo1Root I).2).length :=
        (length_le_length_encList encNat _).trans (encWorkInst_terminals_length_le _)
      omega
    exact (((PolyBounded.const 2).mul hroot_len).add (PolyBounded.const 2)).mono hbd
  have hpF_poly : PolyBounded size (fun I => p (F I)) :=
    (PolyBounded.of_polynomiallyBounded id hp).comp hF_poly
  have hfuel_len_poly : PolyBounded size (fun I => (encNat (algo1Fuel I)).length) :=
    polyBounded_algo1Fuel.mono fun I => length_encNat_le_self (algo1Fuel I)
  have hcfuel_poly := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_algo1Fuel
  have hcroot_poly := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_algo1Root
  have hbound : ∀ I,
      cert.time I ≤ cfuel.time I + croot.time I + 2 * size I +
        (algo1Fuel I + 1) * (K * ((H I + 1) * (F I + 1)) ^ K + p (F I) +
          ((encNat (algo1Fuel I)).length + 1) ^ 2) ∧
      cert.space I ≤ cfuel.space I + croot.space I + 2 * size I +
        K * ((H I + 1) * (F I + 1)) ^ K + p (F I) + (encNat (algo1Fuel I)).length := by
    intro I
    let x := algo1Root I
    obtain ⟨y, N, H', hev, -, hH'⟩ := algo1Scheme_eval_uncond isMulti x.1 x.2 x.2
      (algo1Root_subOf_self I)
    obtain ⟨hnode_len, hframe_len, hval_len⟩ := algo1Inv_encLength_le x.1 x.2
    have hcert_I := hK cfuel croot (algo1Inv x.1 x.2) (F I) (p (F I)) (p (F I))
      (fun z hz => ⟨hnode_len z hz, fun _ =>
        ⟨(hple z).1.trans (hpmono (hnode_len z hz)),
          (hple z).2.trans (hpmono (hnode_len z hz))⟩⟩)
      hframe_len hval_len I y N H' hev
    have hHpow : K * ((H' + 1) * (F I + 1)) ^ K ≤ K * ((H I + 1) * (F I + 1)) ^ K :=
      Nat.mul_le_mul_left K (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right (F I + 1) (Nat.add_le_add_right hH' 1)) K)
    refine ⟨hcert_I.1.trans ?_, hcert_I.2.trans ?_⟩
    · dsimp only [size]
      have hmul := Nat.mul_le_mul_left (algo1Fuel I + 1)
        (Nat.add_le_add_right (Nat.add_le_add_right hHpow (p (F I)))
          (((encNat (algo1Fuel I)).length + 1) ^ 2))
      omega
    · dsimp only [size]
      omega
  have hKterm : PolyBounded size (fun I => K * ((H I + 1) * (F I + 1)) ^ K) :=
    (PolyBounded.const K).mul
      (((hH_poly.add (PolyBounded.const 1)).mul (hF_poly.add (PolyBounded.const 1))).pow K)
  have hT_poly : PolyBounded size cert.time :=
    ((((hcfuel_poly.1.add hcroot_poly.1).add ((PolyBounded.const 2).mul PolyBounded.self)).add
      ((polyBounded_algo1Fuel.add (PolyBounded.const 1)).mul
        ((hKterm.add hpF_poly).add ((hfuel_len_poly.add (PolyBounded.const 1)).pow 2))))).mono
      fun I => (hbound I).1
  have hS_poly : PolyBounded size cert.space :=
    (((((hcfuel_poly.2.add hcroot_poly.2).add ((PolyBounded.const 2).mul PolyBounded.self)).add
      hKterm).add hpF_poly).add hfuel_len_poly).mono fun I => (hbound I).2
  exact cert.polyTime ⟨hT_poly, hS_poly⟩

/-! ### Top-Level Computable Edge-Weighted and Node-Weighted Approximation Solvers -/

/-- Unified polynomial-time planar approximation algorithm returning an edge bitmask:
uses `zeroCostMask` when `Δ = 0`, and otherwise runs the clocked explicit-stack Algorithm 1
(`isMulti = false` for single-rooted planar DST, `isMulti = true` for multi-rooted planar MR-DST).
-/
@[expose] def planarAlgo1Mask (isMulti : Bool) (I : NatMRDSTInstance) : List Bool :=
  if (scaleMRDSTInstance I 2).2 == 0 then
    zeroCostMask I
  else
    (((algo1Scheme isMulti).run algo1Fuel algo1Root I).getD none).getD
      (maskOfIds I.graph.edges.length [])

/-- Polynomial-time `(3/2)·(6·⌈log₂ k⌉ + 1)`-approximation solver for edge-weighted planar DST. -/
@[expose] def planarDSTApproxMask (I : NatMRDSTInstance) : List Bool :=
  planarAlgo1Mask false I

/-- Polynomial-time `(3/2)·(8·(R + ⌈log₂ k⌉) + 1)`-approximation solver for edge-weighted planar
MR-DST. -/
@[expose] def planarMRDSTApproxMask (I : NatMRDSTInstance) : List Bool :=
  planarAlgo1Mask true I

/-- Extract the deduplicated list of Steiner vertices (heads of selected edges outside
`roots ∪ terminals`) from an edge bitmask. -/
@[expose] def steinerNodesOfMask (I : NatNodeWeightedMRDSTInstance) (mask : List Bool) : List ℕ :=
  dedupNat (((I.graph.edges.zipIdx.filter fun p => mask.getD p.2 false).map fun p => p.1.2).filter
    fun v => !(memNat v I.roots || memNat v I.terminals))

/-- Polynomial-time `(3/2)·(6·⌈log₂ k⌉ + 1)`-approximation solver for node-weighted planar DST. -/
@[expose] def planarNodeWeightedDSTApprox (I : NatNodeWeightedMRDSTInstance) : List ℕ :=
  steinerNodesOfMask I (planarDSTApproxMask I.toNatEdgeWeighted)

/-- Polynomial-time `(3/2)·(8·(R + ⌈log₂ k⌉) + 1)`-approximation solver for node-weighted planar
MR-DST. -/
@[expose] def planarNodeWeightedMRDSTApprox (I : NatNodeWeightedMRDSTInstance) : List ℕ :=
  steinerNodesOfMask I (planarMRDSTApproxMask I.toNatEdgeWeighted)

/-- `planarAlgo1Mask isMulti` is computable in polynomial time. -/
theorem computableInPolyTime_planarAlgo1Mask (isMulti : Bool) :
    ComputableInPolyTime (planarAlgo1Mask isMulti) encNatMRDSTInstance encBits := by
  have hΔ0 : ComputableInPolyTime (fun I : NatMRDSTInstance => (scaleMRDSTInstance I 2).2 == 0)
      encNatMRDSTInstance encBool :=
    natBeqPoly
      ((computableInPolyTime_scaleMRDSTInstance.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2))).snd')
      (ComputableInPolyTime.const 0)
  have hrun := computableInPolyTime_algo1Run isMulti
  have hG : ComputableInPolyTime (fun I : NatMRDSTInstance => I.graph)
      encNatMRDSTInstance encGraph := by polytime
  have hfallback : ComputableInPolyTime
      (fun I : NatMRDSTInstance => maskOfIds I.graph.edges.length [])
      encNatMRDSTInstance encBits :=
    computableInPolyTime_maskOfIds.comp
      (((ComputableInPolyTime.length_list (encPair encNat encNat)).comp
        ((ComputableInPolyTime.snd (encList encNat)
          (encList (encPair encNat encNat))).comp hG)).prod
        (ComputableInPolyTime.const []))
  have hinner := ComputableInPolyTime.optionElimWithInput
    (encA := encNatMRDSTInstance) (encB := encOption encBits) (encC := encOption encBits)
    (body := fun _ x => x)
    hrun (ComputableInPolyTime.const none)
    (ComputableInPolyTime.snd encNatMRDSTInstance (encOption encBits))
  have helse := ComputableInPolyTime.optionElimWithInput
    (encA := encNatMRDSTInstance) (encB := encBits) (encC := encBits)
    (body := fun _ m => m)
    hinner hfallback
    (ComputableInPolyTime.snd encNatMRDSTInstance encBits)
  have hcomb := hΔ0.ite computableInPolyTime_zeroCostMask helse
  have heq : planarAlgo1Mask isMulti = fun I =>
      if (scaleMRDSTInstance I 2).2 == 0 then zeroCostMask I
      else (((algo1Scheme isMulti).run algo1Fuel algo1Root I).elim none fun x => x).elim
        (maskOfIds I.graph.edges.length []) fun m => m := by
    funext I
    unfold planarAlgo1Mask
    cases (algo1Scheme isMulti).run algo1Fuel algo1Root I with
    | none => rfl
    | some o => cases o <;> rfl
  rw [heq]
  exact hcomb

/-- `planarDSTApproxMask` is computable in polynomial time. -/
theorem computableInPolyTime_planarDSTApproxMask :
    ComputableInPolyTime planarDSTApproxMask encNatMRDSTInstance encBits :=
  computableInPolyTime_planarAlgo1Mask false

/-- `planarMRDSTApproxMask` is computable in polynomial time. -/
theorem computableInPolyTime_planarMRDSTApproxMask :
    ComputableInPolyTime planarMRDSTApproxMask encNatMRDSTInstance encBits :=
  computableInPolyTime_planarAlgo1Mask true

/-- `steinerNodesOfMask` is computable in polynomial time. -/
theorem computableInPolyTime_steinerNodesOfMask :
    ComputableInPolyTime (fun p : NatNodeWeightedMRDSTInstance × List Bool =>
        steinerNodesOfMask p.1 p.2)
      (encPair encNatNodeWeightedMRDSTInstance encBits) (encList encNat) := by
  unfold steinerNodesOfMask
  let encP := encPair encNatNodeWeightedMRDSTInstance encBits
  have hI := ComputableInPolyTime.fst encNatNodeWeightedMRDSTInstance encBits
  have hm := ComputableInPolyTime.snd encNatNodeWeightedMRDSTInstance encBits
  have hG : ComputableInPolyTime (fun p : NatNodeWeightedMRDSTInstance × List Bool => p.1.graph)
      encP encGraph :=
    (by polytime : ComputableInPolyTime NatNodeWeightedMRDSTInstance.graph
      encNatNodeWeightedMRDSTInstance encGraph).comp hI
  have hR : ComputableInPolyTime (fun p : NatNodeWeightedMRDSTInstance × List Bool => p.1.roots)
      encP (encList encNat) :=
    (by polytime : ComputableInPolyTime NatNodeWeightedMRDSTInstance.roots
      encNatNodeWeightedMRDSTInstance (encList encNat)).comp hI
  have hT : ComputableInPolyTime (fun p : NatNodeWeightedMRDSTInstance × List Bool => p.1.terminals)
      encP (encList encNat) :=
    (by polytime : ComputableInPolyTime NatNodeWeightedMRDSTInstance.terminals
      encNatNodeWeightedMRDSTInstance (encList encNat)).comp hI
  have hrawE := (ComputableInPolyTime.snd (encList encNat)
    (encList (encPair encNat encNat))).comp hG
  have hzip := (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hrawE
  let encE := encPair (encPair encNat encNat) encUnary
  have hfiltE_pred : ComputableInPolyTime
      (fun q : (NatNodeWeightedMRDSTInstance × List Bool) × ((ℕ × ℕ) × ℕ) =>
        q.1.2.getD q.2.2 false)
      (encPair encP encE) encBool :=
    ComputableInPolyTime.bitsGetDWithInput (hm.comp (ComputableInPolyTime.fst encP encE))
      (ComputableInPolyTime.snd encP encE).snd' false
  have hfiltE := ComputableInPolyTime.filterWithInput
    (test := fun p e => p.2.getD e.2 false) hzip hfiltE_pred
  have hheads := ComputableInPolyTime.mapWithInput
    (f := fun _ (e : (ℕ × ℕ) × ℕ) => e.1.2) hfiltE
    (ComputableInPolyTime.snd encP encE).fst'.snd'
  have hnotRT : ComputableInPolyTime
      (fun q : (NatNodeWeightedMRDSTInstance × List Bool) × ℕ =>
        !(memNat q.2 q.1.1.roots || memNat q.2 q.1.1.terminals))
      (encPair encP encNat) encBool := by
    have hmR := computableInPolyTime_memNat.comp
      ((ComputableInPolyTime.snd encP encNat).prod
        (hR.comp (ComputableInPolyTime.fst encP encNat)))
    have hmT := computableInPolyTime_memNat.comp
      ((ComputableInPolyTime.snd encP encNat).prod
        (hT.comp (ComputableInPolyTime.fst encP encNat)))
    have hor := hmR.ite (ComputableInPolyTime.const true) hmT
    have hnot := boolNotPoly hor
    have heq : (fun q : (NatNodeWeightedMRDSTInstance × List Bool) × ℕ =>
        !(memNat q.2 q.1.1.roots || memNat q.2 q.1.1.terminals)) =
        fun q => !(if memNat q.2 q.1.1.roots then true else memNat q.2 q.1.1.terminals) := by
      funext q; cases memNat q.2 q.1.1.roots <;> rfl
    rw [heq]; exact hnot
  have hfiltV := ComputableInPolyTime.filterWithInput
    (test := fun p v => !(memNat v p.1.roots || memNat v p.1.terminals)) hheads hnotRT
  exact computableInPolyTime_dedupNat.comp hfiltV

/-- `planarNodeWeightedDSTApprox` is computable in polynomial time. -/
theorem computableInPolyTime_planarNodeWeightedDSTApprox :
    ComputableInPolyTime planarNodeWeightedDSTApprox
      encNatNodeWeightedMRDSTInstance (encList encNat) :=
  computableInPolyTime_steinerNodesOfMask.comp
    (ComputableInPolyTime.id'.prod
      (computableInPolyTime_planarDSTApproxMask.comp computableInPolyTime_toNatEdgeWeighted))

/-- `planarNodeWeightedMRDSTApprox` is computable in polynomial time. -/
theorem computableInPolyTime_planarNodeWeightedMRDSTApprox :
    ComputableInPolyTime planarNodeWeightedMRDSTApprox
      encNatNodeWeightedMRDSTInstance (encList encNat) :=
  computableInPolyTime_steinerNodesOfMask.comp
    (ComputableInPolyTime.id'.prod
      (computableInPolyTime_planarMRDSTApproxMask.comp computableInPolyTime_toNatEdgeWeighted))

/-! ### Approximation Specifications and Flagship Polynomial-Time Theorems -/

/-- Upper bound on `optCost` of a `HasPolyBoundedIntDistances (1 / 2)` instance matching
`algo1InitEst`. -/
private theorem optCost_le_algo1InitEst {W' : WorkInst} {hwf' : W'.WellFormed}
    (hpoly : HasPolyBoundedIntDistances (1 / 2) (W'.toMRDSTInstance hwf')) :
    (W'.toMRDSTInstance hwf').optCost ≤ (algo1InitEst W' : ℝ) := by
  classical
  let M' := W'.toMRDSTInstance hwf'
  have hdist := ((hasPolyBoundedIntDistances_iff (1 / 2) M').mp hpoly).2
  have hcardV : (vertexFinset M'.graph).card = W'.verts.length := by
    have hset : vertexFinset M'.graph = W'.verts.toFinset := by
      ext x; simp [mem_vertexFinset, M', WorkInst.toMRDSTInstance_vertices]
    rw [hset, List.toFinset_card_of_nodup hwf'.1]
  have hcardT : M'.terminals.card = W'.terminals.length :=
    List.toFinset_card_of_nodup hwf'.2.2.2.2.2.2.1
  let D : ℕ := 2 * W'.terminals.length * W'.verts.length + W'.verts.length
  have hD_eq : (((M'.terminals.card * (vertexFinset M'.graph).card : ℕ) : ℝ) / (1 / 2 : ℝ) +
      ((vertexFinset M'.graph).card : ℝ)) = (D : ℝ) := by
    rw [hcardV, hcardT]; simp only [D]; push_cast; ring
  have hex_path : ∀ t ∈ M'.terminals, ∃ r ∈ M'.roots, ∃ p : List (Fin M'.graph.edges.length),
      IsDipath M'.graph Finset.univ r t p ∧ walkCost M'.cost p ≤ (D : ℝ) := by
    intro t ht
    have hdt : distFromSet M'.graph M'.cost M'.roots t ≤ ((D : ℝ) : WithTop ℝ) := by
      rw [← hD_eq]; exact hdist t (M'.terminals_sub t ht)
    obtain ⟨r, hr, hdeq⟩ :=
      exists_mem_distFromSet_eq (G := M'.graph) (c := M'.cost) M'.roots_nonempty t
    have hreach : Reachable M'.graph Finset.univ r t := by
      rw [← dist_ne_top_iff_reachable (c := M'.cost), ← hdeq]
      exact ne_top_of_le_ne_top WithTop.coe_ne_top hdt
    obtain ⟨p, hp, hpcost, -⟩ := exists_min_dipath_of_reachable M'.cost_nonneg hreach
    refine ⟨r, hr, p, hp, WithTop.coe_le_coe.mp (hpcost.le.trans (hdeq.symm.le.trans hdt))⟩
  let Funion : Finset (Fin M'.graph.edges.length) :=
    M'.terminals.attach.biUnion fun t =>
      (Classical.choose (Classical.choose_spec (hex_path t.1 t.2)).2).toFinset
  have hfeas : M'.IsFeasible Funion := by
    rw [MRDSTInstance.isFeasible_iff]
    intro t ht
    let spec := Classical.choose_spec (hex_path t ht)
    let p := Classical.choose spec.2
    have hp := (Classical.choose_spec spec.2).1
    refine ⟨Classical.choose (hex_path t ht), spec.1, Reachable.of_isDiwalk (p := p) ?_⟩
    have hgen : ∀ {u w : ℕ} {l : List (Fin M'.graph.edges.length)},
        IsDiwalk M'.graph Finset.univ u w l → (∀ e ∈ l, e ∈ Funion) →
        IsDiwalk M'.graph Funion u w l := by
      intro u w l hl hle
      induction l generalizing u with
      | nil => rw [isDiwalk_nil] at hl ⊢; exact hl
      | cons e es ih =>
        rw [isDiwalk_cons] at hl ⊢
        exact ⟨hle e List.mem_cons_self, hl.2.1,
          ih hl.2.2 fun x hx => hle x (List.mem_cons_of_mem e hx)⟩
    exact hgen hp.isDiwalk fun e he =>
      Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr he⟩
  have hcost : edgeSetCost M'.cost Funion ≤ ((W'.terminals.length * D : ℕ) : ℝ) := by
    have hgen : ∀ S : Finset {t // t ∈ M'.terminals},
        edgeSetCost M'.cost (S.biUnion fun t =>
          (Classical.choose (Classical.choose_spec (hex_path t.1 t.2)).2).toFinset) ≤
        (S.card : ℝ) * (D : ℝ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S' hx ih =>
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hx]
        have h1 := edgeSetCost_union_le M'.cost_nonneg
          (Classical.choose (Classical.choose_spec (hex_path x.1 x.2)).2).toFinset
          (S'.biUnion fun t =>
            (Classical.choose (Classical.choose_spec (hex_path t.1 t.2)).2).toFinset)
        have hspec := Classical.choose_spec (Classical.choose_spec (hex_path x.1 x.2)).2
        rw [← hspec.1.walkCost_eq_edgeSetCost] at h1
        have hcast : ((S'.card + 1 : ℕ) : ℝ) = (S'.card : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith [hspec.2]
    calc edgeSetCost M'.cost Funion
        ≤ (M'.terminals.attach.card : ℝ) * (D : ℝ) := hgen M'.terminals.attach
      _ = ((W'.terminals.length * D : ℕ) : ℝ) := by
          rw [Finset.card_attach, hcardT, Nat.cast_mul]
  have hle_init : ((W'.terminals.length * D : ℕ) : ℝ) ≤ (algo1InitEst W' : ℝ) := by
    unfold algo1InitEst; simp only [D]; push_cast; linarith
  exact (M'.optCost_le hfeas).trans (hcost.trans hle_init)

/-- Core lifting from a scaled-instance bitmask solution of `scaleMRDSTInstance I 2` back to
`I.toMRDSTInstance hwf`, yielding feasibility and the `(3 / 2) · α` approximation guarantee. -/
private theorem lift_scaled_mask_approx (I : NatMRDSTInstance) (hwf : I.WellFormed)
    (hP : IsPlanar I.graph) (hF : (I.toMRDSTInstance hwf).Feasible)
    (hΔ_pos : 0 < (scaleMRDSTInstance I 2).2)
    {W' : WorkInst} {hwf' : W'.WellFormed} (hW'eq : W' = (scaleMRDSTInstance I 2).1)
    {mask : List Bool} {F' : Finset (Fin (W'.toMRDSTInstance hwf').graph.edges.length)} {α : ℝ}
    (hα_nn : 0 ≤ α)
    (hrep : MaskRepresents W' hwf' I.graph.edges.length mask F')
    (hF'feas : (W'.toMRDSTInstance hwf').IsFeasible F')
    (hcost' : (maskCost (scaledCostTable I.graph.edges.length W'.edges) mask : ℝ) ≤
      α * (W'.toMRDSTInstance hwf').optCost) :
    let M := I.toMRDSTInstance hwf
    M.IsFeasible (maskToFinset I.graph mask) ∧
    edgeSetCost M.cost (maskToFinset I.graph mask) ≤ (3 / 2 : ℝ) * α * M.optCost := by
  subst hW'eq
  intro M
  obtain ⟨hwf'', -, -, hR_eq, hT_eq, -, hedge_spec, hn'_pos, hopt'_le, hΔ_le⟩ :=
    scaleMRDSTInstance_spec I hwf hP hF 2 (by decide) hΔ_pos
  let W' := (scaleMRDSTInstance I 2).1
  let Δ := (scaleMRDSTInstance I 2).2
  let M' := W'.toMRDSTInstance hwf'
  have hnd_ids : (W'.edges.map fun e => e.2.2).Nodup := scaleMRDSTInstance_origIds_nodup I 2
  have hids : W'.OrigIdsValid (scaledCostTable I.graph.edges.length W'.edges) :=
    ⟨hnd_ids, fun e he => by
      have hlt := (hedge_spec e he).1
      exact ⟨by simpa using hlt, getD_scaledCostTable_of_nodup _ _ hnd_ids he hlt⟩⟩
  let F : Finset (Fin M.graph.edges.length) := maskToFinset M.graph mask
  have hF_feas : M.IsFeasible F := by
    rw [MRDSTInstance.isFeasible_iff M F]
    intro t ht
    have ht' : t ∈ M'.terminals := hT_eq.symm ▸ ht
    obtain ⟨r, hr', hreach'⟩ := (MRDSTInstance.isFeasible_iff M' F').mp hF'feas t ht'
    refine ⟨r, hR_eq ▸ hr', ?_⟩
    obtain ⟨p', hp'⟩ := reachable_iff_exists_isDipath.mp hreach'
    have hlift : ∀ (a : ℕ) (l : List (Fin M'.graph.edges.length)),
        IsDiwalk M'.graph F' a t l → Reachable M.graph F a t := by
      intro a l hl
      induction l generalizing a with
      | nil => rw [isDiwalk_nil] at hl; subst hl; exact Reachable.refl _ _ _
      | cons e' es' ih =>
        rw [isDiwalk_cons] at hl
        have he'_lt : e'.val < W'.edges.length := by
          rw [← WorkInst.toMRDSTInstance_edges_length W' hwf']; exact e'.isLt
        obtain ⟨hid_lt, hge_orig, -, -⟩ := hedge_spec _ (List.getElem_mem he'_lt)
        let e : Fin M.graph.edges.length := ⟨(W'.edges[e'.val]'he'_lt).2.2, hid_lt⟩
        have heF : e ∈ F := by
          rw [mem_maskToFinset, hrep.2 e.val]
          exact ⟨e', hl.1, rfl⟩
        have hge : M.graph.edges[e] = M'.graph.edges[e'] := by
          have h1 : M'.graph.edges[e'] = (W'.edges[e'.val]'he'_lt).1 := List.getElem_map _
          rw [h1]; exact hge_orig
        have hstep : Reachable M.graph F a (M'.graph.edges[e']).2 :=
          Reachable.of_isDiwalk (p := [e]) (by
            rw [isDiwalk_cons, isDiwalk_nil]
            exact ⟨heF, (congrArg Prod.fst hge).trans hl.2.1, congrArg Prod.snd hge⟩)
        exact hstep.trans (ih _ hl.2.2)
    exact hlift r p' hp'.isDiwalk
  -- Compare original cost `edgeSetCost M.cost F` against scaled cost `edgeSetCost M'.cost F'`.
  have hcost_scaled : edgeSetCost M.cost F * ((W'.verts.length : ℝ) * 2 / (Δ : ℝ)) ≤
      edgeSetCost M'.cost F' := by
    have hF_img : F = F'.image (fun e' : Fin M'.graph.edges.length =>
        have he'_lt : e'.val < W'.edges.length := by
          rw [← WorkInst.toMRDSTInstance_edges_length W' hwf']; exact e'.isLt
        ⟨(W'.edges[e'.val]'he'_lt).2.2, (hedge_spec _ (List.getElem_mem he'_lt)).1⟩) := by
      ext e
      rw [mem_maskToFinset, Finset.mem_image, hrep.2 e.val]
      constructor
      · rintro ⟨e', he'F, heid⟩
        exact ⟨e', he'F, Fin.ext heid⟩
      · rintro ⟨e', he'F, rfl⟩
        exact ⟨e', he'F, rfl⟩
    let φ : Fin M'.graph.edges.length → Fin M.graph.edges.length := fun e' =>
      have he'_lt : e'.val < W'.edges.length := by
        rw [← WorkInst.toMRDSTInstance_edges_length W' hwf']; exact e'.isLt
      ⟨(W'.edges[e'.val]'he'_lt).2.2, (hedge_spec _ (List.getElem_mem he'_lt)).1⟩
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have h1 : a.val < W'.edges.length := by
        rw [← WorkInst.toMRDSTInstance_edges_length W' hwf']; exact a.isLt
      have h2 : b.val < W'.edges.length := by
        rw [← WorkInst.toMRDSTInstance_edges_length W' hwf']; exact b.isLt
      have hv : (W'.edges[a.val]'h1).2.2 = (W'.edges[b.val]'h2).2.2 := congrArg Fin.val hab
      exact Fin.ext ((hnd_ids.getElem_inj_iff
        (hi := by simpa using h1) (hj := by simpa using h2)).mp (by simpa using hv))
    rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum, hF_img,
      Finset.sum_image (fun _ _ _ _ h => hφ_inj h), Finset.sum_mul]
    refine Finset.sum_le_sum fun e' _ => ?_
    have he'_lt : e'.val < W'.edges.length := by
      rw [← WorkInst.toMRDSTInstance_edges_length W' hwf']; exact e'.isLt
    have hlb := (hedge_spec _ (List.getElem_mem he'_lt)).2.2.1
    change (I.costs.getD (W'.edges[e'.val]'he'_lt).2.2 0 : ℝ) *
        ((W'.verts.length : ℝ) * 2 / (Δ : ℝ)) ≤ ((W'.edges[e'.val]'he'_lt).2.1 : ℝ)
    have hmul_div : (I.costs.getD (W'.edges[e'.val]'he'_lt).2.2 0 : ℝ) *
        ((W'.verts.length : ℝ) * 2 / (Δ : ℝ)) =
        ((I.costs.getD (W'.edges[e'.val]'he'_lt).2.2 0 : ℝ) * (W'.verts.length : ℝ) * 2) /
          (Δ : ℝ) := by ring
    rw [hmul_div]
    simpa only [Nat.cast_ofNat] using hlb
  have hrep_len : MaskRepresents W' hwf' (scaledCostTable I.graph.edges.length W'.edges).length
      mask F' := by simpa using hrep
  have hmask_eq_F' := maskCost_eq_edgeSetCost_of_represents hids hrep_len
  have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
  have hn'R : (0 : ℝ) < (W'.verts.length : ℝ) := Nat.cast_pos.mpr hn'_pos
  have hscale_pos : (0 : ℝ) < (W'.verts.length : ℝ) * 2 / (Δ : ℝ) := by positivity
  have hF_cost_le : edgeSetCost M.cost F ≤ (3 / 2 : ℝ) * α * M.optCost := by
    have h1 : edgeSetCost M.cost F * ((W'.verts.length : ℝ) * 2 / (Δ : ℝ)) ≤
        α * (M.optCost * (W'.verts.length : ℝ) * 2 / (Δ : ℝ) + (W'.verts.length : ℝ)) := by
      have hopt'_eq : M'.optCost = (W'.toMRDSTInstance hwf'').optCost := rfl
      have h2 := hcost_scaled.trans (hmask_eq_F'.symm.le.trans hcost')
      have h3 : α * M'.optCost ≤
          α * (M.optCost * (W'.verts.length : ℝ) * 2 / (Δ : ℝ) + (W'.verts.length : ℝ)) := by
        rw [hopt'_eq]
        exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_ofNat] using hopt'_le) hα_nn
      exact h2.trans h3
    have h2 : edgeSetCost M.cost F ≤ α * (M.optCost + (Δ : ℝ) / 2) := by
      have hdiv : (α * (M.optCost * (W'.verts.length : ℝ) * 2 / (Δ : ℝ) +
            (W'.verts.length : ℝ))) / ((W'.verts.length : ℝ) * 2 / (Δ : ℝ)) =
          α * (M.optCost + (Δ : ℝ) / 2) := by
        field_simp
      rw [← hdiv]
      exact (le_div_iff₀ hscale_pos).mpr h1
    nlinarith
  exact ⟨hF_feas, hF_cost_le⟩

/-- **Exact approximation specification of `planarDSTApproxMask`** (single-rooted planar DST):
returns a feasible edge bitmask of cost at most `(3 / 2) · (6 · ⌈log₂ k⌉ + 1) · opt(I)`. -/
theorem planarDSTApproxMask_spec (I : NatMRDSTInstance) (hwf : I.WellFormed)
    (hP : IsPlanar I.graph) (hF : (I.toMRDSTInstance hwf).Feasible)
    (hR1 : (I.toMRDSTInstance hwf).roots.card = 1) :
    let M := I.toMRDSTInstance hwf
    let mask := planarDSTApproxMask I
    M.IsFeasible (maskToFinset I.graph mask) ∧
    edgeSetCost M.cost (maskToFinset I.graph mask) ≤
      (3 / 2 : ℝ) * (6 * (Nat.clog 2 M.terminals.card : ℝ) + 1) * M.optCost := by
  intro M mask
  by_cases hΔ0 : (scaleMRDSTInstance I 2).2 = 0
  · have hΔ1 : (scaleMRDSTInstance I 1).2 = 0 := hΔ0
    have hmask_eq : mask = zeroCostMask I := by
      dsimp only [mask, planarDSTApproxMask, planarAlgo1Mask]
      simp [hΔ0]
    obtain ⟨-, hfeas, hzero, -⟩ := zeroCostMask_spec I hwf hF hΔ1
    rw [hmask_eq]
    refine ⟨hfeas, ?_⟩
    have hcost0 : edgeSetCost M.cost (maskToFinset I.graph (zeroCostMask I)) = 0 := by
      have := maskCost_eq_edgeSetCost I.graph I.costs hwf.2.1 (zeroCostMask I)
      rw [hzero, Nat.cast_zero] at this
      exact this.symm
    rw [hcost0]
    exact mul_nonneg (by positivity) M.optCost_nonneg
  · have hΔ_pos : 0 < (scaleMRDSTInstance I 2).2 := Nat.pos_of_ne_zero hΔ0
    have hΔ_beq : ((scaleMRDSTInstance I 2).2 == 0) = false := beq_eq_false_iff_ne.mpr hΔ0
    obtain ⟨hwf', hP', hF', hR_eq, hT_eq, hpoly', hedge_spec, -, -, -⟩ :=
      scaleMRDSTInstance_spec I hwf hP hF 2 (by decide) hΔ_pos
    let W' := (scaleMRDSTInstance I 2).1
    let costs := scaledCostTable I.graph.edges.length W'.edges
    let W₀ : WorkInst := { W' with est := algo1InitEst W' }
    have hroot_eq : algo1Root I = (costs, W₀) := by
      unfold algo1Root algo1RootFromScaled algo1RootCond algo1RootThen
      have hcond : (decide (0 < (scaleMRDSTInstance I 2).2) &&
          (W'.roots.all fun r => memNat r W'.verts) &&
          (W'.terminals.all fun t => memNat t W'.verts)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, memNat_eq_true_iff]
        exact ⟨⟨hΔ_pos, hwf'.2.2.1⟩, hwf'.2.2.2.2.2.1⟩
      change (if (decide (0 < (scaleMRDSTInstance I 2).2) &&
          (W'.roots.all fun r => memNat r W'.verts) &&
          (W'.terminals.all fun t => memNat t W'.verts)) then (costs, W₀) else _) = _
      rw [hcond]; rfl
    have hwf₀ : W₀.WellFormed := hwf'
    have hsub₀ : W₀.SubOf W₀ := by
      have h := algo1Root_subOf_self I
      rwa [hroot_eq] at h
    have hnd_ids : (W₀.edges.map fun e => e.2.2).Nodup := scaleMRDSTInstance_origIds_nodup I 2
    have hids₀ : W₀.OrigIdsValid costs :=
      ⟨hnd_ids, fun e he => by
        have hlt := (hedge_spec e he).1
        exact ⟨by simpa [costs] using hlt, getD_scaledCostTable_of_nodup _ _ hnd_ids he hlt⟩⟩
    have hpos₀ : ∀ e ∈ W₀.edges, 1 ≤ e.2.1 := scaleMRDSTInstance_edge_cost_pos I 2
    have hTne₀ : W₀.terminals ≠ [] := by
      intro hnil
      have h0 : (scaleMRDSTInstance I 2).2 = 0 := by
        change (W₀.terminals.foldl _ 0) = 0; rw [hnil]; rfl
      omega
    have hR0 : ∃ r₀, W₀.roots = [r₀] := by
      have hcard : W₀.roots.length = 1 := by
        have h1 : W₀.roots.length = (W'.toMRDSTInstance hwf').roots.card :=
          (List.toFinset_card_of_nodup hwf'.2.2.2.2.1).symm
        rw [h1, hR_eq, hR1]
      cases hrl : W₀.roots with
      | nil => rw [hrl] at hcard; simp at hcard
      | cons r₀ rs =>
        rw [hrl] at hcard
        cases rs with
        | nil => exact ⟨r₀, rfl⟩
        | cons _ _ => simp at hcard
    obtain ⟨r₀, hR0_eq⟩ := hR0
    have hopt₀ : (W₀.toMRDSTInstance hwf₀).optCost ≤ (W₀.est : ℝ) :=
      optCost_le_algo1InitEst hpoly'
    obtain ⟨y, N, H, hev, hN_le, -⟩ := algo1Scheme_eval_uncond false costs W₀ W₀ hsub₀
    have hfuel_ge : 2 * N - 1 ≤ algo1Fuel I := by
      unfold algo1Fuel algo1FuelOfNode
      rw [hroot_eq]
      dsimp only
      omega
    have hrun_eq : (algo1Scheme false).run algo1Fuel algo1Root I = some y :=
      Scheme.run_eq_some (hroot_eq.symm ▸ hev) hfuel_ge
    obtain ⟨bm, F', hy_eq, hrep, hF'feas, hbm_cost⟩ :=
      algo1Scheme_approx_single costs W₀ W₀ hwf₀ hsub₀ hids₀ hR0_eq hP' hpos₀ hTne₀ hF' hopt₀ hev
    have hmask_eq : mask = bm := by
      dsimp only [mask, planarDSTApproxMask, planarAlgo1Mask]
      rw [hΔ_beq]; simp [hrun_eq, hy_eq]
    have hcardT : W₀.terminals.length = M.terminals.card := by
      have h1 : W₀.terminals.length = (W'.toMRDSTInstance hwf').terminals.card :=
        (List.toFinset_card_of_nodup hwf'.2.2.2.2.2.2.1).symm
      rw [h1, hT_eq]
    rw [hmask_eq]
    have hrep_len : MaskRepresents W' hwf' I.graph.edges.length bm F' :=
      ⟨by simpa [costs] using hrep.1, hrep.2⟩
    have hcost_M' : (maskCost costs bm : ℝ) ≤
        (6 * (Nat.clog 2 M.terminals.card : ℝ) + 1) * (W'.toMRDSTInstance hwf').optCost := by
      change (maskCost costs bm : ℝ) ≤
        (6 * (Nat.clog 2 M.terminals.card : ℝ) + 1) * (W₀.toMRDSTInstance hwf₀).optCost
      simpa only [hcardT] using hbm_cost
    exact lift_scaled_mask_approx I hwf hP hF hΔ_pos rfl (by positivity) hrep_len hF'feas hcost_M'

/-- **Exact approximation specification of `planarMRDSTApproxMask`** (multi-rooted planar MR-DST):
returns a feasible edge bitmask of cost at most `(3 / 2) · (8 · (R + ⌈log₂ k⌉) + 1) · opt(I)`. -/
theorem planarMRDSTApproxMask_spec (I : NatMRDSTInstance) (hwf : I.WellFormed)
    (hP : IsPlanar I.graph) (hF : (I.toMRDSTInstance hwf).Feasible) :
    let M := I.toMRDSTInstance hwf
    let mask := planarMRDSTApproxMask I
    M.IsFeasible (maskToFinset I.graph mask) ∧
    edgeSetCost M.cost (maskToFinset I.graph mask) ≤
      (3 / 2 : ℝ) * (8 * ((M.roots.card : ℝ) + (Nat.clog 2 M.terminals.card : ℝ)) + 1) *
        M.optCost := by
  intro M mask
  by_cases hΔ0 : (scaleMRDSTInstance I 2).2 = 0
  · have hΔ1 : (scaleMRDSTInstance I 1).2 = 0 := hΔ0
    have hmask_eq : mask = zeroCostMask I := by
      dsimp only [mask, planarMRDSTApproxMask, planarAlgo1Mask]
      simp [hΔ0]
    obtain ⟨-, hfeas, hzero, -⟩ := zeroCostMask_spec I hwf hF hΔ1
    rw [hmask_eq]
    refine ⟨hfeas, ?_⟩
    have hcost0 : edgeSetCost M.cost (maskToFinset I.graph (zeroCostMask I)) = 0 := by
      have := maskCost_eq_edgeSetCost I.graph I.costs hwf.2.1 (zeroCostMask I)
      rw [hzero, Nat.cast_zero] at this
      exact this.symm
    rw [hcost0]
    exact mul_nonneg (by positivity) M.optCost_nonneg
  · have hΔ_pos : 0 < (scaleMRDSTInstance I 2).2 := Nat.pos_of_ne_zero hΔ0
    have hΔ_beq : ((scaleMRDSTInstance I 2).2 == 0) = false := beq_eq_false_iff_ne.mpr hΔ0
    obtain ⟨hwf', hP', hF', hR_eq, hT_eq, hpoly', hedge_spec, -, -, -⟩ :=
      scaleMRDSTInstance_spec I hwf hP hF 2 (by decide) hΔ_pos
    let W' := (scaleMRDSTInstance I 2).1
    let costs := scaledCostTable I.graph.edges.length W'.edges
    let W₀ : WorkInst := { W' with est := algo1InitEst W' }
    have hroot_eq : algo1Root I = (costs, W₀) := by
      unfold algo1Root algo1RootFromScaled algo1RootCond algo1RootThen
      have hcond : (decide (0 < (scaleMRDSTInstance I 2).2) &&
          (W'.roots.all fun r => memNat r W'.verts) &&
          (W'.terminals.all fun t => memNat t W'.verts)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, memNat_eq_true_iff]
        exact ⟨⟨hΔ_pos, hwf'.2.2.1⟩, hwf'.2.2.2.2.2.1⟩
      change (if (decide (0 < (scaleMRDSTInstance I 2).2) &&
          (W'.roots.all fun r => memNat r W'.verts) &&
          (W'.terminals.all fun t => memNat t W'.verts)) then (costs, W₀) else _) = _
      rw [hcond]; rfl
    have hwf₀ : W₀.WellFormed := hwf'
    have hsub₀ : W₀.SubOf W₀ := by
      have h := algo1Root_subOf_self I
      rwa [hroot_eq] at h
    have hnd_ids : (W₀.edges.map fun e => e.2.2).Nodup := scaleMRDSTInstance_origIds_nodup I 2
    have hids₀ : W₀.OrigIdsValid costs :=
      ⟨hnd_ids, fun e he => by
        have hlt := (hedge_spec e he).1
        exact ⟨by simpa [costs] using hlt, getD_scaledCostTable_of_nodup _ _ hnd_ids he hlt⟩⟩
    have hpos₀ : ∀ e ∈ W₀.edges, 1 ≤ e.2.1 := scaleMRDSTInstance_edge_cost_pos I 2
    have hTne₀ : W₀.terminals ≠ [] := by
      intro hnil
      have h0 : (scaleMRDSTInstance I 2).2 = 0 := by
        change (W₀.terminals.foldl _ 0) = 0; rw [hnil]; rfl
      omega
    have hopt₀ : (W₀.toMRDSTInstance hwf₀).optCost ≤ (W₀.est : ℝ) :=
      optCost_le_algo1InitEst hpoly'
    obtain ⟨y, N, H, hev, hN_le, -⟩ := algo1Scheme_eval_uncond true costs W₀ W₀ hsub₀
    have hfuel_ge : 2 * N - 1 ≤ algo1Fuel I := by
      unfold algo1Fuel algo1FuelOfNode
      rw [hroot_eq]
      dsimp only
      omega
    have hrun_eq : (algo1Scheme true).run algo1Fuel algo1Root I = some y :=
      Scheme.run_eq_some (hroot_eq.symm ▸ hev) hfuel_ge
    obtain ⟨bm, F', hy_eq, hrep, hF'feas, hbm_cost⟩ :=
      algo1Scheme_approx_multi costs W₀ W₀ hwf₀ hsub₀ hids₀ hP' hpos₀ hTne₀ hF' hopt₀ hev
    have hmask_eq : mask = bm := by
      dsimp only [mask, planarMRDSTApproxMask, planarAlgo1Mask]
      rw [hΔ_beq]; simp [hrun_eq, hy_eq]
    have hcardR : W₀.roots.length = M.roots.card := by
      have h1 : W₀.roots.length = (W'.toMRDSTInstance hwf').roots.card :=
        (List.toFinset_card_of_nodup hwf'.2.2.2.2.1).symm
      rw [h1, hR_eq]
    have hcardT : W₀.terminals.length = M.terminals.card := by
      have h1 : W₀.terminals.length = (W'.toMRDSTInstance hwf').terminals.card :=
        (List.toFinset_card_of_nodup hwf'.2.2.2.2.2.2.1).symm
      rw [h1, hT_eq]
    rw [hmask_eq]
    have hrep_len : MaskRepresents W' hwf' I.graph.edges.length bm F' :=
      ⟨by simpa [costs] using hrep.1, hrep.2⟩
    have hcost_M' : (maskCost costs bm : ℝ) ≤
        (8 * ((M.roots.card : ℝ) + (Nat.clog 2 M.terminals.card : ℝ)) + 1) *
          (W'.toMRDSTInstance hwf').optCost := by
      change (maskCost costs bm : ℝ) ≤
        (8 * ((M.roots.card : ℝ) + (Nat.clog 2 M.terminals.card : ℝ)) + 1) *
          (W₀.toMRDSTInstance hwf₀).optCost
      simpa only [hcardR, hcardT] using hbm_cost
    exact lift_scaled_mask_approx I hwf hP hF hΔ_pos rfl (by positivity) hrep_len hF'feas hcost_M'

/-- Transport bitmask feasibility and approximation bound across equal `MRDSTInstance`s. -/
private theorem mrdst_mask_transport {M₁ M₂ : MRDSTInstance} (h : M₁ = M₂) (mask : List Bool)
    {C : ℝ}
    (h1 : M₁.IsFeasible (maskToFinset M₁.graph mask) ∧
      edgeSetCost M₁.cost (maskToFinset M₁.graph mask) ≤ C * M₁.optCost) :
    M₂.IsFeasible (maskToFinset M₂.graph mask) ∧
      edgeSetCost M₂.cost (maskToFinset M₂.graph mask) ≤ C * M₂.optCost := by
  subst h; exact h1

/-- Membership characterization of `(steinerNodesOfMask I mask).toFinset`. -/
private theorem mem_toFinset_steinerNodesOfMask (I : NatNodeWeightedMRDSTInstance)
    (hwf : I.WellFormed) (mask : List Bool) (v : ℕ) :
    v ∈ (steinerNodesOfMask I mask).toFinset ↔
      (∃ e ∈ maskToFinset I.graph mask, (I.graph.edges[e]).2 = v) ∧
        v ∉ (I.toNodeWeightedMRDSTInstance hwf).roots ∪
          (I.toNodeWeightedMRDSTInstance hwf).terminals := by
  simp only [steinerNodesOfMask, NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance_roots,
    NatNodeWeightedMRDSTInstance.toNodeWeightedMRDSTInstance_terminals,
    List.mem_toFinset, mem_dedupNat, List.mem_filter, List.mem_map, Bool.not_eq_true',
    Bool.or_eq_false_iff, Finset.mem_union, mem_maskToFinset]
  constructor
  · rintro ⟨⟨p, ⟨hp_zi, hp_m⟩, rfl⟩, hnotR, hnotT⟩
    have hzi := List.mem_zipIdx hp_zi
    have hlt : p.2 < I.graph.edges.length := by omega
    refine ⟨⟨⟨p.2, hlt⟩, hp_m, ?_⟩, ?_⟩
    · have h2 := congrArg Prod.snd hzi.2.2.symm
      simpa only [Nat.sub_zero, Fin.getElem_fin] using h2
    · rintro (hr | ht)
      · have := (memNat_eq_true_iff _ _).mpr hr; rw [hnotR] at this; cases this
      · have := (memNat_eq_true_iff _ _).mpr ht; rw [hnotT] at this; cases this
  · rintro ⟨⟨e, he_m, rfl⟩, hnotRT⟩
    have hp_zi : (I.graph.edges[e], e.val) ∈ I.graph.edges.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]; simp
    refine ⟨⟨(I.graph.edges[e], e.val), ⟨hp_zi, he_m⟩, rfl⟩, ?_, ?_⟩
    · cases hm : memNat (I.graph.edges[e]).2 I.roots with
      | false => rfl
      | true => exact (hnotRT (Or.inl ((memNat_eq_true_iff _ _).mp hm))).elim
    · cases hm : memNat (I.graph.edges[e]).2 I.terminals with
      | false => rfl
      | true => exact (hnotRT (Or.inr ((memNat_eq_true_iff _ _).mp hm))).elim

/-- `steinerNodesOfMask I mask` yields a feasible Steiner node subset of cost at most the edge
cost of `mask` in `N.toEdgeWeighted`. -/
theorem steinerNodesOfMask_feasible_and_le (I : NatNodeWeightedMRDSTInstance) (hwf : I.WellFormed)
    (mask : List Bool)
    (hF : (I.toNodeWeightedMRDSTInstance hwf).toEdgeWeighted.IsFeasible
      (maskToFinset I.graph mask)) :
    let N := I.toNodeWeightedMRDSTInstance hwf
    let S := (steinerNodesOfMask I mask).toFinset
    N.IsFeasible S ∧
      N.steinerCost S ≤ edgeSetCost N.toEdgeWeighted.cost (maskToFinset I.graph mask) := by
  classical
  intro N S
  let F : Finset (Fin N.graph.edges.length) := maskToFinset N.graph mask
  have hSsub : ∀ v ∈ S, v ∈ N.graph.vertices := by
    intro v hv
    obtain ⟨⟨e, -, rfl⟩, -⟩ := (mem_toFinset_steinerNodesOfMask I hwf mask v).mp hv
    exact (N.valid.endpoints_mem e).2
  have hSdisj : Disjoint S (N.roots ∪ N.terminals) := by
    rw [Finset.disjoint_left]
    intro v hv
    exact ((mem_toFinset_steinerNodesOfMask I hwf mask v).mp hv).2
  have hSreach : ∀ t ∈ N.terminals, ∃ r ∈ N.roots,
      Reachable N.graph (inducedEdges N.graph (N.roots ∪ N.terminals ∪ S)) r t := by
    intro t ht
    obtain ⟨r, hr, hreach⟩ := (MRDSTInstance.isFeasible_iff N.toEdgeWeighted F).mp hF t ht
    obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
    refine ⟨r, hr, Reachable.of_isDiwalk (p := p) ?_⟩
    have hmem : ∀ {u w : ℕ} {q : List (Fin N.graph.edges.length)},
        IsDiwalk N.graph F u w q → u ∈ N.roots ∪ N.terminals ∪ S →
        IsDiwalk N.graph (inducedEdges N.graph (N.roots ∪ N.terminals ∪ S)) u w q := by
      intro u w q hq hu
      induction q generalizing u with
      | nil => rw [isDiwalk_nil] at hq ⊢; exact hq
      | cons e es ih =>
        rw [isDiwalk_cons] at hq ⊢
        have hhead : (N.graph.edges[e]).2 ∈ N.roots ∪ N.terminals ∪ S := by
          by_cases hrt : (N.graph.edges[e]).2 ∈ N.roots ∪ N.terminals
          · exact Finset.mem_union_left _ hrt
          · exact Finset.mem_union_right _
              ((mem_toFinset_steinerNodesOfMask I hwf mask _).mpr ⟨⟨e, hq.1, rfl⟩, hrt⟩)
        exact ⟨(mem_inducedEdges_iff _ _ _).mpr ⟨hq.2.1 ▸ hu, hhead⟩, hq.2.1, ih hq.2.2 hhead⟩
    exact hmem hp.isDiwalk (Finset.mem_union_left _ (Finset.mem_union_left _ hr))
  have hcost : N.steinerCost S ≤ edgeSetCost N.toEdgeWeighted.cost F := by
    have hex : ∀ v ∈ S, ∃ e ∈ F, (N.graph.edges[e]).2 = v := fun v hv =>
      ((mem_toFinset_steinerNodesOfMask I hwf mask v).mp hv).1
    let chosen : Finset (Fin N.graph.edges.length) :=
      S.attach.image fun x => Classical.choose (hex x.1 x.2)
    have hchosen_sub : chosen ⊆ F := by
      intro e he
      obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.mp he
      exact (Classical.choose_spec (hex v hv)).1
    have hsum_eq : N.steinerCost S = ∑ e ∈ chosen, N.toEdgeWeighted.cost e := by
      rw [NodeWeightedMRDSTInstance.steinerCost_eq_sum]
      symm
      refine Finset.sum_bij (fun e _ => (N.graph.edges[e]).2) ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.mp he
        exact (Classical.choose_spec (hex v hv)).2.symm ▸ hv
      · intro e₁ he₁ e₂ he₂ heq
        obtain ⟨⟨v₁, hv₁⟩, -, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨⟨v₂, hv₂⟩, -, rfl⟩ := Finset.mem_image.mp he₂
        have hv_eq : v₁ = v₂ :=
          (Classical.choose_spec (hex v₁ hv₁)).2.symm.trans
            (heq.trans (Classical.choose_spec (hex v₂ hv₂)).2)
        subst hv_eq; rfl
      · intro v hv
        exact ⟨Classical.choose (hex v hv),
          Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩,
          (Classical.choose_spec (hex v hv)).2⟩
      · intro e he
        obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.mp he
        have hhead := (Classical.choose_spec (hex v hv)).2
        have hnot : (N.graph.edges[Classical.choose (hex v hv)]).2 ∉ N.roots ∪ N.terminals := by
          rw [hhead]; exact ((mem_toFinset_steinerNodesOfMask I hwf mask v).mp hv).2
        change (if (N.graph.edges[Classical.choose (hex v hv)]).2 ∈ N.roots ∪ N.terminals then 0
          else N.nodeCost (N.graph.edges[Classical.choose (hex v hv)]).2) = _
        exact ite_eq_right fun h => (hnot h).elim
    have hsum_edge : edgeSetCost N.toEdgeWeighted.cost chosen =
        ∑ e ∈ chosen, N.toEdgeWeighted.cost e :=
      edgeSetCost_eq_sum N.toEdgeWeighted.cost chosen
    rw [hsum_eq, ← hsum_edge]
    exact edgeSetCost_mono N.toEdgeWeighted.cost_nonneg hchosen_sub
  exact ⟨(N.isFeasible_iff S).mpr ⟨hSsub, hSdisj, hSreach⟩, hcost⟩

/-- **Theorem 1** (`\label{thm: planar DST}`, polynomial-time `ComputableInPolyTime` certificate,
sharp `Nat.clog 2 k` form):
there is a deterministic polynomial-time algorithm `planarDSTApproxMask` (certified under
`Turing.MultiTapeTM.ComputableInPolyTime`) that, on every well-formed feasible planar single-rooted
DST instance `I`, outputs a feasible solution of cost at most
`(3 / 2) · (6 · ⌈log₂ k⌉ + 1) · opt(I)`. -/
theorem computableInPolyTime_planar_dst_approx :
    ComputableInPolyTime planarDSTApproxMask encNatMRDSTInstance encBits ∧
    ∀ (I : NatMRDSTInstance) (hwf : I.WellFormed),
      IsPlanar I.graph →
      (I.toMRDSTInstance hwf).Feasible →
      (I.toMRDSTInstance hwf).roots.card = 1 →
      (I.toMRDSTInstance hwf).IsFeasible (maskToFinset I.graph (planarDSTApproxMask I)) ∧
      edgeSetCost (I.toMRDSTInstance hwf).cost (maskToFinset I.graph (planarDSTApproxMask I)) ≤
        (3 / 2 : ℝ) * (6 * (Nat.clog 2 (I.toMRDSTInstance hwf).terminals.card : ℝ) + 1) *
          (I.toMRDSTInstance hwf).optCost :=
  ⟨computableInPolyTime_planarDSTApproxMask,
    fun I hwf hP hF hR1 => planarDSTApproxMask_spec I hwf hP hF hR1⟩

/-- **Theorem 1** (`\label{thm: planar DST}`, polynomial-time `ComputableInPolyTime` certificate,
explicit `Real.logb 2 k` form):
for every well-formed feasible planar single-rooted DST instance `I` with `k ≥ 1` terminals,
`planarDSTApproxMask` runs in polynomial time and outputs a feasible solution of cost at most
`(9 · log₂ k + 21 / 2) · opt(I) = O(log k) · opt(I)`. -/
theorem computableInPolyTime_planar_dst_approx_logb :
    ComputableInPolyTime planarDSTApproxMask encNatMRDSTInstance encBits ∧
    ∀ (I : NatMRDSTInstance) (hwf : I.WellFormed),
      IsPlanar I.graph →
      (I.toMRDSTInstance hwf).Feasible →
      (I.toMRDSTInstance hwf).roots.card = 1 →
      (I.toMRDSTInstance hwf).terminals.Nonempty →
      (I.toMRDSTInstance hwf).IsFeasible (maskToFinset I.graph (planarDSTApproxMask I)) ∧
      edgeSetCost (I.toMRDSTInstance hwf).cost (maskToFinset I.graph (planarDSTApproxMask I)) ≤
        (9 * Real.logb 2 ((I.toMRDSTInstance hwf).terminals.card : ℝ) + 21 / 2) *
          (I.toMRDSTInstance hwf).optCost := by
  refine ⟨computableInPolyTime_planarDSTApproxMask, fun I hwf hP hF hR1 hXne => ?_⟩
  obtain ⟨hfeas, hcost⟩ := planarDSTApproxMask_spec I hwf hP hF hR1
  refine ⟨hfeas, hcost.trans ?_⟩
  have hlog := clog_two_le_logb_add_one (Finset.card_pos.mpr hXne)
  have hnn := (I.toMRDSTInstance hwf).optCost_nonneg
  nlinarith

/-- **Theorem 2** (`\label{thm: multi-rooted planar DST}`, polynomial-time `ComputableInPolyTime`
certificate, sharp `Nat.clog 2 k` form):
there is a deterministic polynomial-time algorithm `planarMRDSTApproxMask` (certified under
`Turing.MultiTapeTM.ComputableInPolyTime`) that, on every well-formed feasible planar MR-DST
instance `I` with `R` roots and `k` terminals, outputs a feasible solution of cost at most
`(3 / 2) · (8 · (R + ⌈log₂ k⌉) + 1) · opt(I)`. -/
theorem computableInPolyTime_planar_mrdst_approx :
    ComputableInPolyTime planarMRDSTApproxMask encNatMRDSTInstance encBits ∧
    ∀ (I : NatMRDSTInstance) (hwf : I.WellFormed),
      IsPlanar I.graph →
      (I.toMRDSTInstance hwf).Feasible →
      (I.toMRDSTInstance hwf).IsFeasible (maskToFinset I.graph (planarMRDSTApproxMask I)) ∧
      edgeSetCost (I.toMRDSTInstance hwf).cost (maskToFinset I.graph (planarMRDSTApproxMask I)) ≤
        (3 / 2 : ℝ) *
          (8 * (((I.toMRDSTInstance hwf).roots.card : ℝ) +
            (Nat.clog 2 (I.toMRDSTInstance hwf).terminals.card : ℝ)) + 1) *
          (I.toMRDSTInstance hwf).optCost :=
  ⟨computableInPolyTime_planarMRDSTApproxMask,
    fun I hwf hP hF => planarMRDSTApproxMask_spec I hwf hP hF⟩

/-- **Theorem 2** (`\label{thm: multi-rooted planar DST}`, polynomial-time `ComputableInPolyTime`
certificate, explicit `Real.logb 2 k` form):
for every well-formed feasible planar MR-DST instance `I` with `R` roots and `k ≥ 1` terminals,
`planarMRDSTApproxMask` runs in polynomial time and outputs a feasible solution of cost at most
`(12 · R + 12 · log₂ k + 27 / 2) · opt(I) = O(R + log k) · opt(I)`. -/
theorem computableInPolyTime_planar_mrdst_approx_logb :
    ComputableInPolyTime planarMRDSTApproxMask encNatMRDSTInstance encBits ∧
    ∀ (I : NatMRDSTInstance) (hwf : I.WellFormed),
      IsPlanar I.graph →
      (I.toMRDSTInstance hwf).Feasible →
      (I.toMRDSTInstance hwf).terminals.Nonempty →
      (I.toMRDSTInstance hwf).IsFeasible (maskToFinset I.graph (planarMRDSTApproxMask I)) ∧
      edgeSetCost (I.toMRDSTInstance hwf).cost (maskToFinset I.graph (planarMRDSTApproxMask I)) ≤
        (12 * ((I.toMRDSTInstance hwf).roots.card : ℝ) +
          12 * Real.logb 2 ((I.toMRDSTInstance hwf).terminals.card : ℝ) + 27 / 2) *
          (I.toMRDSTInstance hwf).optCost := by
  refine ⟨computableInPolyTime_planarMRDSTApproxMask, fun I hwf hP hF hXne => ?_⟩
  obtain ⟨hfeas, hcost⟩ := planarMRDSTApproxMask_spec I hwf hP hF
  refine ⟨hfeas, hcost.trans ?_⟩
  have hlog := clog_two_le_logb_add_one (Finset.card_pos.mpr hXne)
  have hnn := (I.toMRDSTInstance hwf).optCost_nonneg
  nlinarith

/-- **Node-Weighted Planar DST** (Abstract and Section 1, polynomial-time `ComputableInPolyTime`
certificate): `planarNodeWeightedDSTApprox` runs in polynomial time and outputs a feasible Steiner
node subset of cost at most `(3 / 2) · (6 · ⌈log₂ k⌉ + 1)` times every feasible Steiner node
subset's cost. -/
theorem computableInPolyTime_planar_nodeWeighted_dst_approx :
    ComputableInPolyTime planarNodeWeightedDSTApprox
      encNatNodeWeightedMRDSTInstance (encList encNat) ∧
    ∀ (I : NatNodeWeightedMRDSTInstance) (hwf : I.WellFormed),
      IsPlanar I.graph →
      (I.toNodeWeightedMRDSTInstance hwf).roots.card = 1 →
      (∃ S, (I.toNodeWeightedMRDSTInstance hwf).IsFeasible S) →
      let N := I.toNodeWeightedMRDSTInstance hwf
      let S := (planarNodeWeightedDSTApprox I).toFinset
      N.IsFeasible S ∧
      ∀ S' : Finset ℕ, N.IsFeasible S' →
        N.steinerCost S ≤
          (3 / 2 : ℝ) * (6 * (Nat.clog 2 N.terminals.card : ℝ) + 1) * N.steinerCost S' := by
  refine ⟨computableInPolyTime_planarNodeWeightedDSTApprox, fun I hwf hP hR1 hfeas => ?_⟩
  intro N S
  have hwfE := I.wellFormed_toNatEdgeWeighted hwf
  have hEq := I.toMRDSTInstance_toNatEdgeWeighted hwf
  obtain ⟨S₀, hS₀⟩ := hfeas
  obtain ⟨B₀, hB₀, -⟩ := N.exists_edgeSolution_le_steinerCost hS₀
  have hFeasE : (I.toNatEdgeWeighted.toMRDSTInstance hwfE).Feasible := by
    rw [hEq]; exact N.toEdgeWeighted.feasible_iff_exists.mpr ⟨B₀, hB₀⟩
  have hR1E : (I.toNatEdgeWeighted.toMRDSTInstance hwfE).roots.card = 1 := by
    rw [hEq]; exact hR1
  obtain ⟨hFfeas, hFcost⟩ := planarDSTApproxMask_spec I.toNatEdgeWeighted hwfE hP hFeasE hR1E
  have hT_eq : (I.toNatEdgeWeighted.toMRDSTInstance hwfE).terminals = N.terminals := by
    rw [hEq]; rfl
  obtain ⟨hFfeas', hFcost'⟩ := mrdst_mask_transport hEq
    (planarDSTApproxMask I.toNatEdgeWeighted)
    (C := (3 / 2 : ℝ) * (6 * (Nat.clog 2 N.terminals.card : ℝ) + 1))
    ⟨hFfeas, by
      change edgeSetCost (I.toNatEdgeWeighted.toMRDSTInstance hwfE).cost
          (maskToFinset I.toNatEdgeWeighted.graph (planarDSTApproxMask I.toNatEdgeWeighted)) ≤ _
      simpa only [hT_eq] using hFcost⟩
  obtain ⟨hSfeas, hScost⟩ :=
    steinerNodesOfMask_feasible_and_le I hwf (planarDSTApproxMask I.toNatEdgeWeighted) hFfeas'
  have hopt := (N.optCost_toEdgeWeighted ⟨S₀, hS₀⟩).1
  refine ⟨hSfeas, fun S' hS' => ?_⟩
  have hcoeff : 0 ≤ (3 / 2 : ℝ) * (6 * (Nat.clog 2 N.terminals.card : ℝ) + 1) := by positivity
  exact hScost.trans (hFcost'.trans (mul_le_mul_of_nonneg_left (hopt S' hS') hcoeff))

/-- **Node-Weighted Planar MR-DST** (Abstract and Section 1, polynomial-time `ComputableInPolyTime`
certificate): `planarNodeWeightedMRDSTApprox` runs in polynomial time and outputs a feasible
Steiner node subset of cost at most `(3 / 2) · (8 · (R + ⌈log₂ k⌉) + 1)` times every feasible
Steiner node subset's cost. -/
theorem computableInPolyTime_planar_nodeWeighted_mrdst_approx :
    ComputableInPolyTime planarNodeWeightedMRDSTApprox
      encNatNodeWeightedMRDSTInstance (encList encNat) ∧
    ∀ (I : NatNodeWeightedMRDSTInstance) (hwf : I.WellFormed),
      IsPlanar I.graph →
      (∃ S, (I.toNodeWeightedMRDSTInstance hwf).IsFeasible S) →
      let N := I.toNodeWeightedMRDSTInstance hwf
      let S := (planarNodeWeightedMRDSTApprox I).toFinset
      N.IsFeasible S ∧
      ∀ S' : Finset ℕ, N.IsFeasible S' →
        N.steinerCost S ≤
          (3 / 2 : ℝ) * (8 * ((N.roots.card : ℝ) + (Nat.clog 2 N.terminals.card : ℝ)) + 1) *
            N.steinerCost S' := by
  refine ⟨computableInPolyTime_planarNodeWeightedMRDSTApprox, fun I hwf hP hfeas => ?_⟩
  intro N S
  have hwfE := I.wellFormed_toNatEdgeWeighted hwf
  have hEq := I.toMRDSTInstance_toNatEdgeWeighted hwf
  obtain ⟨S₀, hS₀⟩ := hfeas
  obtain ⟨B₀, hB₀, -⟩ := N.exists_edgeSolution_le_steinerCost hS₀
  have hFeasE : (I.toNatEdgeWeighted.toMRDSTInstance hwfE).Feasible := by
    rw [hEq]; exact N.toEdgeWeighted.feasible_iff_exists.mpr ⟨B₀, hB₀⟩
  obtain ⟨hFfeas, hFcost⟩ := planarMRDSTApproxMask_spec I.toNatEdgeWeighted hwfE hP hFeasE
  have hR_eq : (I.toNatEdgeWeighted.toMRDSTInstance hwfE).roots = N.roots := by rw [hEq]; rfl
  have hT_eq : (I.toNatEdgeWeighted.toMRDSTInstance hwfE).terminals = N.terminals := by
    rw [hEq]; rfl
  obtain ⟨hFfeas', hFcost'⟩ := mrdst_mask_transport hEq
    (planarMRDSTApproxMask I.toNatEdgeWeighted)
    (C := (3 / 2 : ℝ) * (8 * ((N.roots.card : ℝ) + (Nat.clog 2 N.terminals.card : ℝ)) + 1))
    ⟨hFfeas, by
      change edgeSetCost (I.toNatEdgeWeighted.toMRDSTInstance hwfE).cost
          (maskToFinset I.toNatEdgeWeighted.graph (planarMRDSTApproxMask I.toNatEdgeWeighted)) ≤ _
      simpa only [hR_eq, hT_eq] using hFcost⟩
  obtain ⟨hSfeas, hScost⟩ :=
    steinerNodesOfMask_feasible_and_le I hwf (planarMRDSTApproxMask I.toNatEdgeWeighted) hFfeas'
  have hopt := (N.optCost_toEdgeWeighted ⟨S₀, hS₀⟩).1
  refine ⟨hSfeas, fun S' hS' => ?_⟩
  have hcoeff : 0 ≤
      (3 / 2 : ℝ) * (8 * ((N.roots.card : ℝ) + (Nat.clog 2 N.terminals.card : ℝ)) + 1) := by
    positivity
  exact hScost.trans (hFcost'.trans (mul_le_mul_of_nonneg_left (hopt S' hS') hcoeff))

end Papers.arxiv_2302_04747
