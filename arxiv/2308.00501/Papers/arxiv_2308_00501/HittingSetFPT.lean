module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2308_00501.HittingSetCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Proposition 4 (Hitting-Set FPT Algorithm for `d + i + j + k`)

This module proves **Proposition 4 (`\label{obs:hitting-set-case}`)**: \textsc{BFVD} can be
decided in $O^*(2^d \cdot (\max(1, i + j))^k)$ time (hence $O^*(4^d \cdot (\max(1, i + j))^k)$
time, coinciding with $O^*(4^d \cdot (i + j)^k)$ on all valid instances $1 \le i \le j$),
establishing fixed-parameter tractability with respect to $d + i + j + k$.

## Main results

* `Papers.«arxiv-2308.00501».bfvd_decidableInTimeO_hittingSet_sharp`: sharp
  $O^*(2^d \cdot (\max(1, i + j))^k)$ bound.
* `Papers.«arxiv-2308.00501».bfvd_decidableInTimeO_hittingSet`: Proposition 4
  (`\label{obs:hitting-set-case}`).
* `Papers.«arxiv-2308.00501».bfvd_mem_FPT_dkij`:
  `BFVD ∈ FPT encBFVD (fun x => graphDegeneracy x.graph + x.i + x.j + x.k)`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Proposition 4 (`obs:hitting-set-case`) helpers -/

private def hsValid (x : BFVDInstance) : Bool :=
  decide (1 ≤ x.i) && decide (x.i ≤ x.j)

private def hsTrivYes (x : BFVDInstance) : Bool :=
  let n := x.graph.distinctVertices.length
  let d := degenBound x.graph (degenOrder x.graph)
  decide (n < x.i + x.j) || decide (d < x.i) || decide (n ≤ x.k)

private abbrev hsEncP :=
  encPair (encPair encGraph (encPair encUnary encUnary))
    (encPair encNat (encPair encNat encNat))

private abbrev hsEncS :=
  encPair (encPair (encList encNat) (encPair encUnary (encList encNat)))
    (encPair (encPair encNat encUnary)
      (encPair encNat (encPair (encOption (encList encNat)) encBool)))

private abbrev hsEncSt := encPair hsEncP hsEncS

private def hsRounds (x : BFVDInstance) : ℕ :=
  if hsValid x && !hsTrivYes x then
    let n := x.graph.distinctVertices.length
    let d := degenBound x.graph (degenOrder x.graph)
    (x.i + x.j) ^ x.k * (x.k + 1) * (n * 2 ^ d + 1)
  else 0

private def hsInitSt (x : BFVDInstance) : ((Graph × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × HSState :=
  let n := x.graph.distinctVertices.length
  let d := degenBound x.graph (degenOrder x.graph)
  let iCap := min n x.i
  let jCap := min n x.j
  let kCap := min n x.k
  let pow2d := 2 ^ d
  let scanLim := n * pow2d
  (((x.graph, iCap, jCap), (x.i + x.j, pow2d, scanLim)),
    ((List.replicate kCap 0, 0, []), ((0, 0), (0, none, hsValid x && hsTrivYes x))))

private def hsStepSt (st : ((Graph × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × HSState) :=
  (st.1, hsStep st.1.1.1 st.1.1.2.1 st.1.1.2.2 st.1.2.1 st.1.2.2.1 st.1.2.2.2 st.2)

private theorem hsStepSt_iter (x : BFVDInstance) (t : ℕ) :
    (hsStepSt^[t] (hsInitSt x)).1 = (hsInitSt x).1 ∧
    (hsStepSt^[t] (hsInitSt x)).2 =
      (hsStep x.graph (min x.graph.distinctVertices.length x.i)
        (min x.graph.distinctVertices.length x.j) (x.i + x.j)
        (2 ^ degenBound x.graph (degenOrder x.graph))
        (x.graph.distinctVertices.length * 2 ^ degenBound x.graph (degenOrder x.graph)))^[t]
        (hsInitSt x).2 := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp only [hsStepSt]
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private theorem hsState_len_le (x : BFVDInstance) (t : ℕ) (ht : t ≤ hsRounds x) :
    (hsEncSt (hsStepSt^[t] (hsInitSt x))).length ≤ 256 * ((encBFVD x).length + 1) ^ 2 + 512 := by
  obtain ⟨h1, _⟩ := hsStepSt_iter x t
  have hG_le : (encGraph x.graph).length ≤ (encBFVD x).length := by enc_len [encBFVD_apply]
  have hi_le : (encNat x.i).length ≤ (encBFVD x).length := by enc_len [encBFVD_apply]
  have hj_le : (encNat x.j).length ≤ (encBFVD x).length := by enc_len [encBFVD_apply]
  set L := (encBFVD x).length
  set n := x.graph.distinctVertices.length
  set d := degenBound x.graph (degenOrder x.graph)
  have hn_le : n ≤ L := by
    have hdv_enc : (encList encNat x.graph.distinctVertices).length ≤ (encGraph x.graph).length :=
      length_encList_nodup_subset_vertices_le (Graph.nodup_distinctVertices x.graph)
        (fun _ hv => Graph.mem_distinctVertices.mp hv)
    exact ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
      x.graph.distinctVertices).trans hdv_enc).trans hG_le
  have hd_L : d ≤ L := (degenBound_le_encGraph x.graph).trans hG_le
  have hij_len : (encNat (x.i + x.j)).length ≤ 2 * L + 1 := by
    change (x.i + x.j).bits.length ≤ 2 * L + 1
    rw [Nat.size_eq_bits_len]
    have h1 : (x.i + x.j).size ≤ x.i.size + x.j.size + 1 := Nat.size_add_le x.i x.j
    have hi' : x.i.size ≤ L := by rwa [← Nat.size_eq_bits_len]
    have hj' : x.j.size ≤ L := by rwa [← Nat.size_eq_bits_len]
    omega
  have hpow_len : (encNat (2 ^ d)).length ≤ L + 1 := by
    change (2 ^ d).bits.length ≤ L + 1
    rw [Nat.size_eq_bits_len, Nat.size_pow]
    omega
  have hlim_len : (encNat (n * 2 ^ d)).length ≤ 2 * L + 2 := by
    change (n * 2 ^ d).bits.length ≤ 2 * L + 2
    rw [Nat.size_eq_bits_len]
    have hmul := Nat.size_mul_le n (2 ^ d)
    have hn_s : n.size ≤ n := Nat.size_le_self n
    have hp_s : (2 ^ d).size ≤ L + 1 := by rw [Nat.size_pow]; omega
    omega
  have hp1_len : (hsEncP (hsInitSt x).1).length ≤ 64 * L + 64 := by
    have hu1 : (encUnary (min n x.i)).length ≤ L := by
      simp only [encUnary_apply, List.length_replicate]; exact (Nat.min_le_left _ _).trans hn_le
    have hu2 : (encUnary (min n x.j)).length ≤ L := by
      simp only [encUnary_apply, List.length_replicate]; exact (Nat.min_le_left _ _).trans hn_le
    dsimp only [hsEncP, hsInitSt]
    simp only [length_encPair]
    change 2 * (2 * (encGraph x.graph).length + 1 +
        (2 * (encUnary (min n x.i)).length + 1 + (encUnary (min n x.j)).length)) + 1 +
      (2 * (encNat (x.i + x.j)).length + 1 +
        (2 * (encNat (2 ^ d)).length + 1 + (encNat (n * 2 ^ d)).length)) ≤ 64 * L + 64
    omega
  have hdyn : (hsEncS (hsStepSt^[t] (hsInitSt x)).2).length ≤ 128 * (L + 1) ^ 2 + 256 := by
    cases t with
    | zero =>
      rw [Function.iterate_zero_apply]
      have hrep : (encList encNat (List.replicate (min n x.k) 0)).length ≤ L := by
        have h0 : ∀ m, (encList encNat (List.replicate m 0)).length = m := by
          intro m; induction m with
          | zero => simp [encList_nil]
          | succ m ihm =>
            rw [List.replicate_succ, encList_cons, List.length_append, length_frame, ihm]
            change 2 * (0 : ℕ).bits.length + 1 + m = m + 1
            simp; omega
        rw [h0]
        exact (Nat.min_le_left _ _).trans hn_le
      dsimp only [hsEncS, hsInitSt]
      simp only [length_encPair, encUnary_apply, encList_nil, List.length_replicate,
        List.length_nil]
      have h0n : (encNat 0).length = 0 := by change (0 : ℕ).bits.length = 0; simp
      have hnone : (encOption (encList encNat) none).length = 0 := by rw [encOption_none]; rfl
      have hb : ∀ b : Bool, (encBool b).length = 1 := fun _ => rfl
      rw [h0n, hnone, hb]
      nlinarith
    | succ t' =>
      have hrun : (hsValid x && !hsTrivYes x) = true := by
        by_contra hc
        have h0 : hsRounds x = 0 := by
          have hcf := Bool.eq_false_iff.mpr hc
          simp only [hsRounds, hcf, Bool.false_eq_true, ↓reduceIte]
        omega
      have hval : 1 ≤ x.i ∧ x.i ≤ x.j := by
        simp only [Bool.and_eq_true, hsValid, decide_eq_true_eq] at hrun
        exact hrun.1
      have htriv_f : hsTrivYes x = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrun
        exact hrun.2
      have hbounds : x.i + x.j ≤ n ∧ x.i ≤ d ∧ x.k < n := by
        simp only [hsTrivYes, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt,
          not_le] at htriv_f
        exact ⟨htriv_f.1.1, htriv_f.1.2, htriv_f.2⟩
      have hinit2 : (hsInitSt x).2 =
          ((List.replicate x.k 0, 0, []), ((0, 0), (0, none, false))) := by
        have hmin : min x.graph.distinctVertices.length x.k = x.k := Nat.min_eq_right hbounds.2.2.le
        simp [hsInitSt, htriv_f, hmin]
      have hi_cap : min n x.i = x.i := Nat.min_eq_right (by omega)
      have hj_cap : min n x.j = x.j := Nat.min_eq_right (by omega)
      rw [(hsStepSt_iter x (t' + 1)).2, hinit2, hi_cap, hj_cap]
      have hsp := hsStep_spec x.graph x.i x.j (x.i + x.j) n d x.k (t' + 1)
      obtain ⟨hdig, hidx, hD, htick, hsr, hsm, hacc, _⟩ := hsp
      set st2 := (hsStep x.graph x.i x.j (x.i + x.j) (2 ^ d) (n * 2 ^ d))^[t' + 1]
        ((List.replicate x.k 0, 0, []), ((0, 0), (0, none, false)))
      have hdig_lt : ∀ c ∈ st2.1.1, c < x.i + x.j := by
        rw [hdig]
        exact iterate_nextOdometer_lt (by omega) _ fun c hc => by
          rw [(List.mem_replicate.mp hc).2]; omega
      have hdig_len : st2.1.1.length = x.k := by
        rw [hdig]
        simpa using length_iterate_nextOdometer (x.i + x.j) _ (List.replicate x.k 0)
      have hdig_enc : (encList encNat st2.1.1).length ≤ L * (2 * (2 * L + 1) + 1) := by
        calc (encList encNat st2.1.1).length
            ≤ st2.1.1.length * (2 * (encNat (x.i + x.j)).length + 1) :=
              length_encList_odom_le hdig_lt
          _ ≤ L * (2 * (2 * L + 1) + 1) :=
              Nat.mul_le_mul (by rw [hdig_len]; omega) (by omega)
      have hidx_le : st2.1.2.1 ≤ x.k := by
        rw [hidx]
        have hrem : (t' + 1) % ((n * 2 ^ d + 1) * (x.k + 1)) <
            (n * 2 ^ d + 1) * (x.k + 1) :=
          Nat.mod_lt (t' + 1) (Nat.mul_pos (Nat.succ_pos (n * 2 ^ d)) (Nat.succ_pos x.k))
        have hdiv : (t' + 1) % ((x.k + 1) * (n * 2 ^ d + 1)) / (n * 2 ^ d + 1) < x.k + 1 := by
          rw [Nat.mul_comm (x.k + 1) (n * 2 ^ d + 1)]
          exact Nat.div_lt_of_lt_mul hrem
        omega
      have hD_inv := hsBranchApply_foldl_inv (G := x.graph) (n := n) (d := d)
        hval.1 (hval.1.trans hval.2) le_rfl le_rfl
        (st2.1.1.take st2.1.2.1) [] List.nodup_nil (fun _ h => by cases h)
        (fun c hc => hdig_lt c (List.mem_of_mem_take hc))
      have hD' : st2.1.2.2 =
          (st2.1.1.take st2.1.2.1).foldl (hsBranchApply x.graph x.i x.j n d) [] := by
        rw [hD, ← hdig, ← hidx]
      have hD_enc : (encList encNat st2.1.2.2).length ≤ L := by
        rw [hD']
        exact (length_encList_nodup_subset_vertices_le hD_inv.1 hD_inv.2.1).trans hG_le
      have htick_le : st2.2.1.1 ≤ n * 2 ^ d := by
        rw [htick]
        exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos (n * 2 ^ d)))
      have htick_enc : (encNat st2.2.1.1).length ≤ 2 * L + 2 :=
        (length_encNat_mono htick_le).trans hlim_len
      have hpos_sc := hsScanStep_pos (deleteVerts x.graph st2.1.2.2)
        (degenOrder (deleteVerts x.graph st2.1.2.2)) x.i x.j (2 ^ d) (Nat.two_pow_pos d)
        st2.2.1.1
      have hsr_le : st2.2.1.2 ≤ n := by
        rw [hsr, ← hdig, ← hidx, ← hD', ← htick, hpos_sc.1]
        exact Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
      have hsm_le : st2.2.2.1 < 2 ^ d := by
        rw [hsm, ← hdig, ← hidx, ← hD', ← htick, hpos_sc.2]
        exact Nat.mod_lt _ (Nat.two_pow_pos d)
      have hsm_enc : (encNat st2.2.2.1).length ≤ L + 1 :=
        (length_encNat_mono hsm_le.le).trans hpow_len
      have hacc_enc : (encOption (encList encNat) st2.2.2.2.1).length ≤ L + 2 := by
        cases hopt : st2.2.2.2.1 with
        | none => rw [encOption_none]; simp
        | some bicL =>
          have hsound := hsScanStep_sound (G := deleteVerts x.graph st2.1.2.2)
            (pow2d := 2 ^ d) hval.1 (hval.1.trans hval.2) st2.2.1.1 bicL
            (by rw [hD, htick, ← hacc]; exact hopt)
          have hL_enc : (encList encNat bicL).length ≤ L :=
            (length_encList_nodup_subset_vertices_le hsound.1
              (fun v hv => (mem_deleteVerts_vertices.mp (hsound.2.2.1 v hv)).1)).trans hG_le
          rw [encOption_some, List.length_cons]
          omega
      have hbool : ∀ b : Bool, (encBool b).length = 1 := fun _ => rfl
      have hidx_u : (encUnary st2.1.2.1).length ≤ L := by
        simp only [encUnary_apply, List.length_replicate]; omega
      have hsr_u : (encUnary st2.2.1.2).length ≤ L := by
        simp only [encUnary_apply, List.length_replicate]; omega
      dsimp only [hsEncS]
      simp only [length_encPair, hbool]
      nlinarith
  have hst_len : (hsEncSt (hsStepSt^[t] (hsInitSt x))).length =
      2 * (hsEncP (hsInitSt x).1).length + 1 + (hsEncS (hsStepSt^[t] (hsInitSt x)).2).length := by
    dsimp only [hsEncSt]
    rw [length_encPair, h1]
  rw [hst_len]
  have hsq : L + 1 ≤ (L + 1) ^ 2 := by
    simpa using Nat.le_self_pow (n := 2) (by omega) (L + 1)
  linarith [hp1_len, hdyn, hsq]

private theorem hs_spec (x : BFVDInstance) :
    x ∈ BFVD ↔ (hsStepSt^[hsRounds x] (hsInitSt x)).2.2.2.2.2 = true := by
  rw [mem_BFVD_iff]
  by_cases hval : hsValid x = true
  · have hval' : 1 ≤ x.i ∧ x.i ≤ x.j := by simpa [hsValid] using hval
    by_cases htr : hsTrivYes x = true
    · have h0 : hsRounds x = 0 := by simp [hsRounds, hval, htr]
      rw [h0, Function.iterate_zero_apply]
      simp only [hsInitSt, hval, htr, Bool.and_self, iff_true]
      refine ⟨hval'.1, hval'.2, ?_⟩
      simp only [hsTrivYes, Bool.or_eq_true, decide_eq_true_eq] at htr
      rcases htr with (hcard | hdeg) | hkbig
      · rw [hasBFVDSolution_iff]
        refine ⟨∅, isBFVDSolution_iff.mpr ⟨by simp, ?_⟩⟩
        rw [isBicliqueFree_iff, hasBiclique_iff]
        rintro ⟨S, T, hST⟩
        obtain ⟨hdisj, hSc, hTc, _⟩ := isBiclique_iff.mp hST
        have hunion : (S ∪ T).card = x.i + x.j := by
          rw [Finset.card_union_of_disjoint hdisj, hSc, hTc]
        have hle_V : (S ∪ T).card ≤ x.graph.distinctVertices.length := by
          classical
          have hsub : (S ∪ T).image (fun v => v.1.1) ⊆ x.graph.distinctVertices.toFinset := by
            intro v hv
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
            exact List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr y.1.2)
          have hinj : Function.Injective
              (fun v : { u : { w // w ∈ x.graph.vertices } // u ∉ (∅ : Finset _) } => v.1.1) :=
            fun a b h => Subtype.ext (Subtype.ext h)
          calc (S ∪ T).card = ((S ∪ T).image (fun v => v.1.1)).card :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ x.graph.distinctVertices.toFinset.card := Finset.card_le_card hsub
            _ = x.graph.distinctVertices.length :=
                List.toFinset_card_of_nodup (Graph.nodup_distinctVertices x.graph)
        omega
      · rw [hasBFVDSolution_iff]
        refine ⟨∅, isBFVDSolution_iff.mpr ⟨by simp, ?_⟩⟩
        have hd_lt : x.graph.induced.degeneracy < x.i := by
          have heq := degenBound_eq_graphDegeneracy x.graph
          rw [graphDegeneracy_eq] at heq
          omega
        have hfree := isBicliqueFree_of_degeneracy_lt hd_lt hval'.2
        have hiso : x.graph.induced.induce ({ v | v ∉ (∅ : Finset _) }) ≃g x.graph.induced :=
          { toFun := fun v => v.1
            invFun := fun v => ⟨v, by simp⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        exact (isBicliqueFree_iso_iff hiso).mpr hfree
      · rw [hasBFVDSolution_induced_iff_exists_list]
        refine ⟨x.graph.distinctVertices, Graph.nodup_distinctVertices x.graph,
          fun _ hv => Graph.mem_distinctVertices.mp hv, hkbig,
          isBicliqueFree_of_edgeless hval'.1 (hval'.1.trans hval'.2) ?_⟩
        ext u v
        have := (mem_deleteVerts_vertices.mp u.2)
        exact (this.2 (Graph.mem_distinctVertices.mpr this.1)).elim
    · have htrf := Bool.eq_false_iff.mpr htr
      have hbounds : x.i + x.j ≤ x.graph.distinctVertices.length ∧
          x.i ≤ degenBound x.graph (degenOrder x.graph) ∧
          x.k < x.graph.distinctVertices.length := by
        simp only [hsTrivYes, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt,
          not_le] at htrf
        exact ⟨htrf.1.1, htrf.1.2, htrf.2⟩
      set n := x.graph.distinctVertices.length
      set d := degenBound x.graph (degenOrder x.graph)
      have hrounds_eq : hsRounds x = (x.i + x.j) ^ x.k * ((x.k + 1) * (n * 2 ^ d + 1)) := by
        simp only [hsRounds, hval, htrf, Bool.not_false, Bool.and_self, ↓reduceIte, n, d]
        ring
      have hinit2 : (hsInitSt x).2 =
          ((List.replicate x.k 0, 0, []), ((0, 0), (0, none, false))) := by
        have hmin : min x.graph.distinctVertices.length x.k = x.k := Nat.min_eq_right hbounds.2.2.le
        simp [hsInitSt, htrf, hmin]
      have hi_cap : min n x.i = x.i := Nat.min_eq_right (by omega)
      have hj_cap : min n x.j = x.j := Nat.min_eq_right (by omega)
      rw [(hsStepSt_iter x (hsRounds x)).2, hrounds_eq, hinit2, hi_cap, hj_cap]
      have hsp := hsStep_spec x.graph x.i x.j (x.i + x.j) n d x.k
        ((x.i + x.j) ^ x.k * ((x.k + 1) * (n * 2 ^ d + 1)))
      have hphase_pos : 0 < (x.k + 1) * (n * 2 ^ d + 1) :=
        Nat.mul_pos (Nat.succ_pos x.k) (Nat.succ_pos _)
      have hdiv : (x.i + x.j) ^ x.k * ((x.k + 1) * (n * 2 ^ d + 1)) /
          ((x.k + 1) * (n * 2 ^ d + 1)) = (x.i + x.j) ^ x.k :=
        Nat.mul_div_cancel _ hphase_pos
      rw [hsp.2.2.2.2.2.2.2, hdiv]
      have hfollow := hsFollow_spec (G := x.graph) (i := x.i) (j := x.j) (n := n) (d := d)
        (k := x.k) hval'.1 hval'.2 le_rfl le_rfl
      have hbase_pos : 1 ≤ x.i + x.j := by omega
      constructor
      · rintro ⟨_, _, hsol⟩
        obtain ⟨digits, hlen, hlt, hok⟩ := hfollow.mpr hsol
        obtain ⟨hq_lt, hq_eq⟩ := exists_iter_nextOdometer hbase_pos hlen hlt
        exact ⟨odomVal (x.i + x.j) digits, hq_lt, hq_eq.symm ▸ hok⟩
      · rintro ⟨q', _, hok⟩
        refine ⟨hval'.1, hval'.2, hfollow.mp ⟨(nextOdometer (x.i + x.j))^[q']
          (List.replicate x.k 0), ?_, ?_, hok⟩⟩
        · simpa using length_iterate_nextOdometer (x.i + x.j) q' (List.replicate x.k 0)
        · exact iterate_nextOdometer_lt hbase_pos q' fun c hc => by
            rw [(List.mem_replicate.mp hc).2]; omega
  · have hvalf := Bool.eq_false_iff.mpr hval
    have h0 : hsRounds x = 0 := by simp [hsRounds, hvalf]
    rw [h0, Function.iterate_zero_apply]
    simp only [hsInitSt, hvalf, Bool.false_and, Bool.false_eq_true, iff_false]
    intro h
    apply hval
    simp [hsValid, h.1, h.2.1]

private theorem hsRounds_le (x : BFVDInstance) :
    hsRounds x + 1 ≤
      4 * 2 ^ (graphDegeneracy x.graph) * (max 1 (x.i + x.j)) ^ x.k *
        ((encBFVD x).length + 1) ^ 2 := by
  have hG_le : (encGraph x.graph).length ≤ (encBFVD x).length := by enc_len [encBFVD_apply]
  set L := (encBFVD x).length
  have hn_le : x.graph.distinctVertices.length ≤ L := by
    have hdv_enc : (encList encNat x.graph.distinctVertices).length ≤ (encGraph x.graph).length :=
      length_encList_nodup_subset_vertices_le (Graph.nodup_distinctVertices x.graph)
        (fun _ hv => Graph.mem_distinctVertices.mp hv)
    exact ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
      x.graph.distinctVertices).trans hdv_enc).trans hG_le
  by_cases hrun : (hsValid x && !hsTrivYes x) = true
  · have hval' : 1 ≤ x.i := by
      simp only [Bool.and_eq_true, hsValid, decide_eq_true_eq] at hrun; exact hrun.1.1
    have hklt : x.k < x.graph.distinctVertices.length := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', hsTrivYes, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, not_le] at hrun
      exact hrun.2.2
    have hmax : max 1 (x.i + x.j) = x.i + x.j := Nat.max_eq_right (by omega)
    have hr_eq : hsRounds x =
        (x.i + x.j) ^ x.k * (x.k + 1) *
          (x.graph.distinctVertices.length * 2 ^ (graphDegeneracy x.graph) + 1) := by
      simp only [hsRounds, hrun, ↓reduceIte, degenBound_eq_graphDegeneracy]
    rw [hr_eq, hmax]
    have hk1 : x.k + 1 ≤ L + 1 := by omega
    have hpow_pos : 1 ≤ 2 ^ (graphDegeneracy x.graph) := Nat.two_pow_pos _
    have hb_pos : 1 ≤ (x.i + x.j) ^ x.k := Nat.one_le_pow _ _ (by omega)
    have hn1 : x.graph.distinctVertices.length * 2 ^ (graphDegeneracy x.graph) + 1 ≤
        (L + 1) * 2 ^ (graphDegeneracy x.graph) := by
      calc x.graph.distinctVertices.length * 2 ^ (graphDegeneracy x.graph) + 1
          ≤ L * 2 ^ (graphDegeneracy x.graph) + 2 ^ (graphDegeneracy x.graph) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hn_le) hpow_pos
        _ = (L + 1) * 2 ^ (graphDegeneracy x.graph) := by rw [Nat.add_mul, one_mul]
    have hprod : (x.i + x.j) ^ x.k * (x.k + 1) *
          (x.graph.distinctVertices.length * 2 ^ (graphDegeneracy x.graph) + 1) ≤
        2 ^ (graphDegeneracy x.graph) * (x.i + x.j) ^ x.k * (L + 1) ^ 2 := by
      calc (x.i + x.j) ^ x.k * (x.k + 1) *
            (x.graph.distinctVertices.length * 2 ^ (graphDegeneracy x.graph) + 1)
          ≤ (x.i + x.j) ^ x.k * (L + 1) * ((L + 1) * 2 ^ (graphDegeneracy x.graph)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hk1) hn1
        _ = 2 ^ (graphDegeneracy x.graph) * (x.i + x.j) ^ x.k * (L + 1) ^ 2 := by ring
    have h12 : 1 ≤ 2 ^ (graphDegeneracy x.graph) * (x.i + x.j) ^ x.k :=
      Nat.mul_pos hpow_pos hb_pos
    have h3 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have hpos_rhs : 1 ≤ 2 ^ (graphDegeneracy x.graph) * (x.i + x.j) ^ x.k * (L + 1) ^ 2 :=
      Nat.mul_pos h12 h3
    set P := 2 ^ (graphDegeneracy x.graph) * (x.i + x.j) ^ x.k * (L + 1) ^ 2
    have h4P : 4 * 2 ^ (graphDegeneracy x.graph) * (x.i + x.j) ^ x.k * (L + 1) ^ 2 = 4 * P := by
      dsimp only [P]; ring
    rw [h4P]; omega
  · have h0 : hsRounds x = 0 := by
      have hrunf := Bool.eq_false_iff.mpr hrun
      simp only [hsRounds, hrunf, Bool.false_eq_true, ↓reduceIte]
    rw [h0]
    have h1 : 1 ≤ 2 ^ (graphDegeneracy x.graph) := Nat.two_pow_pos _
    have h2 : 1 ≤ (max 1 (x.i + x.j)) ^ x.k := Nat.one_le_pow _ _ (le_max_left 1 _)
    have h3 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have h12 : 1 ≤ 2 ^ (graphDegeneracy x.graph) * (max 1 (x.i + x.j)) ^ x.k :=
      Nat.mul_pos h1 h2
    have h123 : 1 ≤ 2 ^ (graphDegeneracy x.graph) * (max 1 (x.i + x.j)) ^ x.k * (L + 1) ^ 2 :=
      Nat.mul_pos h12 h3
    set P := 2 ^ (graphDegeneracy x.graph) * (max 1 (x.i + x.j)) ^ x.k * (L + 1) ^ 2
    have h4P : 4 * 2 ^ (graphDegeneracy x.graph) * (max 1 (x.i + x.j)) ^ x.k * (L + 1) ^ 2 =
        4 * P := by dsimp only [P]; ring
    rw [h4P]; omega

/-! ### Proposition 4 (`obs:hitting-set-case`) -/

/-- **Proposition 4 (`\label{obs:hitting-set-case}`), sharp form**: \textsc{BFVD} is decidable in
$O^*(2^d \cdot (\max(1, i + j))^k)$ time, where $d$ is the degeneracy of $G$. -/
theorem bfvd_decidableInTimeO_hittingSet_sharp :
    ∃ e : ℕ, DecidableInTimeO BFVD encBFVD
      (fun x => (2 : ℝ) ^ (graphDegeneracy x.graph) * ((max 1 (x.i + x.j) : ℕ) : ℝ) ^ x.k *
        (((encBFVD x).length : ℝ) + 1) ^ e) := by
  have hGraph : ComputableInPolyTime BFVDInstance.graph encBFVD encGraph := by fun_prop
  have hI : ComputableInPolyTime BFVDInstance.i encBFVD encNat := by fun_prop
  have hJ : ComputableInPolyTime BFVDInstance.j encBFVD encNat := by fun_prop
  have hK : ComputableInPolyTime BFVDInstance.k encBFVD encNat := by fun_prop
  have hvalid : ComputableInPolyTime hsValid encBFVD encBool :=
    (bool_and.comp ((binary_le.comp ((const (encOut := encNat) 1).prod hI)).prod
      (binary_le.comp (hI.prod hJ)))).of_enc_eq fun _ => rfl
  have hn_u : ComputableInPolyTime (fun x : BFVDInstance => x.graph.distinctVertices.length)
      encBFVD encUnary :=
    ((length_list encNat).comp
      ((by fun_prop : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp
        hGraph)).of_enc_eq fun _ => rfl
  have hn_b : ComputableInPolyTime (fun x : BFVDInstance => x.graph.distinctVertices.length)
      encBFVD encNat := (unary_to_binary.comp hn_u).of_enc_eq fun _ => rfl
  have hord : ComputableInPolyTime (fun x : BFVDInstance => degenOrder x.graph)
      encBFVD (encList encNat) :=
    (computableInPolyTime_degenOrder.comp hGraph).of_enc_eq fun _ => rfl
  have hd_u : ComputableInPolyTime
      (fun x : BFVDInstance => degenBound x.graph (degenOrder x.graph)) encBFVD encUnary :=
    (computableInPolyTime_degenBound.comp (hGraph.prod hord)).of_enc_eq fun _ => rfl
  have hd_b : ComputableInPolyTime
      (fun x : BFVDInstance => degenBound x.graph (degenOrder x.graph)) encBFVD encNat :=
    (unary_to_binary.comp hd_u).of_enc_eq fun _ => rfl
  have hij : ComputableInPolyTime (fun x : BFVDInstance => x.i + x.j) encBFVD encNat :=
    (binary_add.comp (hI.prod hJ)).of_enc_eq fun _ => rfl
  have htriv : ComputableInPolyTime hsTrivYes encBFVD encBool :=
    (bool_or.comp ((bool_or.comp ((binary_lt.comp (hn_b.prod hij)).prod
      (binary_lt.comp (hd_b.prod hI)))).prod
      (binary_le.comp (hn_b.prod hK)))).of_enc_eq fun _ => rfl
  have hiCap : ComputableInPolyTime
      (fun x : BFVDInstance => min x.graph.distinctVertices.length x.i)
      encBFVD encUnary := (binary_min_unary' hn_u hI).of_enc_eq fun _ => rfl
  have hjCap : ComputableInPolyTime
      (fun x : BFVDInstance => min x.graph.distinctVertices.length x.j)
      encBFVD encUnary := (binary_min_unary' hn_u hJ).of_enc_eq fun _ => rfl
  have hkCap : ComputableInPolyTime
      (fun x : BFVDInstance => min x.graph.distinctVertices.length x.k)
      encBFVD encUnary := (binary_min_unary' hn_u hK).of_enc_eq fun _ => rfl
  have hpow2d : ComputableInPolyTime
      (fun x : BFVDInstance => 2 ^ degenBound x.graph (degenOrder x.graph)) encBFVD encNat :=
    (binary_two_pow.comp hd_u).of_enc_eq fun _ => rfl
  have hscanLim : ComputableInPolyTime
      (fun x : BFVDInstance =>
        x.graph.distinctVertices.length * 2 ^ degenBound x.graph (degenOrder x.graph))
      encBFVD encNat := (binary_mul.comp (hn_b.prod hpow2d)).of_enc_eq fun _ => rfl
  have hrounds : ComputableInPolyTime hsRounds encBFVD encNat := by
    have hpow := binary_pow.comp (hij.prod hkCap)
    have hk1 := binary_add.comp ((unary_to_binary.comp hkCap).prod (const (encOut := encNat) 1))
    have hbl := binary_add.comp (hscanLim.prod (const (encOut := encNat) 1))
    have hprod := binary_mul.comp ((binary_mul.comp (hpow.prod hk1)).prod hbl)
    refine (ComputableInPolyTime.ite (bool_and.comp (hvalid.prod (bool_not.comp htriv)))
      hprod (const (encOut := encNat) 0)).of_enc_eq fun x => ?_
    by_cases h : (hsValid x && !hsTrivYes x) = true
    · have hklt : x.k < x.graph.distinctVertices.length := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', hsTrivYes, Bool.or_eq_false_iff,
          decide_eq_false_iff_not, not_le] at h
        exact h.2.2
      simp only [Function.comp_apply, hsRounds, h, ↓reduceIte, Nat.min_eq_right hklt.le]
    · simp only [Function.comp_apply, hsRounds, Bool.eq_false_iff.mpr h,
        Bool.false_eq_true, ↓reduceIte]
  have hinit : ComputableInPolyTime hsInitSt encBFVD hsEncSt :=
    (((hGraph.prod (hiCap.prod hjCap)).prod (hij.prod (hpow2d.prod hscanLim))).prod
      (((ComputableInPolyTime.replicate hkCap (const (encOut := encNat) 0)).prod
        ((const (encOut := encUnary) 0).prod (const (encOut := encList encNat) []))).prod
        (((const (encOut := encNat) 0).prod (const (encOut := encUnary) 0)).prod
          ((const (encOut := encNat) 0).prod
            ((const (encOut := encOption (encList encNat)) none).prod
              (bool_and.comp (hvalid.prod htriv))))))).of_enc_eq fun _ => rfl
  have hstep : ComputableInPolyTime hsStepSt hsEncSt hsEncSt :=
    ((fst hsEncP hsEncS).prod computableInPolyTime_hsStep).of_enc_eq fun _ => rfl
  have hextract : ComputableInPolyTime
      (fun st : ((Graph × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × HSState => st.2.2.2.2.2) hsEncSt encBool :=
    ((snd (encOption (encList encNat)) encBool).comp
      ((snd encNat _).comp ((snd _ _).comp ((snd _ _).comp (snd hsEncP hsEncS))))).of_enc_eq
      fun _ => rfl
  have hB : PolyBounded (fun x : BFVDInstance => (encBFVD x).length)
      (fun x => 256 * ((encBFVD x).length + 1) ^ 2 + 512) :=
    PolyBounded.of_forall_le 768 2 (fun x => by
      have h1 : 1 ≤ ((encBFVD x).length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      nlinarith)
  obtain ⟨e, hdec⟩ := decidableInTimeO_of_iterate_polyStep hrounds hinit hstep hextract _ hB
    hsState_len_le hs_spec
  clear hGraph hI hJ hK hvalid hn_u hn_b hord hd_u hd_b hij htriv hiCap hjCap hkCap hpow2d
    hscanLim hrounds hinit hstep hextract hB
  refine ⟨e + 2, hdec.mono 4 (fun x => ?_) (fun _ => by positivity)⟩
  have hle_r : ((hsRounds x : ℝ) + 1) ≤
      4 * (2 : ℝ) ^ (graphDegeneracy x.graph) * ((max 1 (x.i + x.j) : ℕ) : ℝ) ^ x.k *
        (((encBFVD x).length : ℝ) + 1) ^ 2 := by
    exact_mod_cast hsRounds_le x
  have hmul := mul_le_mul_of_nonneg_right hle_r
    (by positivity : (0 : ℝ) ≤ (((encBFVD x).length : ℝ) + 1) ^ e)
  have hexp : (((encBFVD x).length : ℝ) + 1) ^ (e + 2) =
      (((encBFVD x).length : ℝ) + 1) ^ 2 * (((encBFVD x).length : ℝ) + 1) ^ e := by
    rw [pow_add]; ring
  rw [hexp, Nat.cast_ofNat]
  linarith

/-- **Proposition 4 (`\label{obs:hitting-set-case}`)**: \textsc{BFVD} is decidable in
$O^*(4^d \cdot (\max(1, i + j))^k)$ time (which equals $O^*(4^d \cdot (i + j)^k)$ on all valid
instances $1 \le i \le j$). -/
theorem bfvd_decidableInTimeO_hittingSet :
    ∃ e : ℕ, DecidableInTimeO BFVD encBFVD
      (fun x => (4 : ℝ) ^ (graphDegeneracy x.graph) * ((max 1 (x.i + x.j) : ℕ) : ℝ) ^ x.k *
        (((encBFVD x).length : ℝ) + 1) ^ e) := by
  obtain ⟨e, hdec⟩ := bfvd_decidableInTimeO_hittingSet_sharp
  refine ⟨e, hdec.mono 1 (fun x => ?_) (fun _ => by positivity)⟩
  have h24 : (2 : ℝ) ^ (graphDegeneracy x.graph) ≤ (4 : ℝ) ^ (graphDegeneracy x.graph) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right h24
    (by positivity : (0 : ℝ) ≤ ((max 1 (x.i + x.j) : ℕ) : ℝ) ^ x.k *
      (((encBFVD x).length : ℝ) + 1) ^ e)
  rw [Nat.cast_one, one_mul, mul_assoc, mul_assoc]
  linarith

/-- Corollary of Proposition 4: \textsc{BFVD} is fixed-parameter tractable in `d + i + j + k`. -/
theorem bfvd_mem_FPT_dkij :
    BFVD ∈ FPT encBFVD (fun x => graphDegeneracy x.graph + x.i + x.j + x.k) := by
  obtain ⟨e, hdec⟩ := bfvd_decidableInTimeO_hittingSet_sharp
  refine ⟨fun p => 2 ^ p * (p + 1) ^ p, e, hdec.mono 1 (fun x => ?_) (fun _ => by positivity)⟩
  set p := graphDegeneracy x.graph + x.i + x.j + x.k
  have h2 : (2 : ℝ) ^ (graphDegeneracy x.graph) ≤ (2 : ℝ) ^ p :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : ((max 1 (x.i + x.j) : ℕ) : ℝ) ^ x.k ≤ ((p + 1 : ℕ) : ℝ) ^ p := by
    have h1 : max 1 (x.i + x.j) ≤ p + 1 := by omega
    have h1r : ((max 1 (x.i + x.j) : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have hp1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
    calc ((max 1 (x.i + x.j) : ℕ) : ℝ) ^ x.k
        ≤ ((p + 1 : ℕ) : ℝ) ^ x.k := pow_le_pow_left₀ (by positivity) h1r x.k
      _ ≤ ((p + 1 : ℕ) : ℝ) ^ p := pow_le_pow_right₀ hp1 (by omega)
  have hprod : (2 : ℝ) ^ (graphDegeneracy x.graph) * ((max 1 (x.i + x.j) : ℕ) : ℝ) ^ x.k ≤
      ((2 ^ p * (p + 1) ^ p : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul h2 hb (by positivity) (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hprod
    (by positivity : (0 : ℝ) ≤ (((encBFVD x).length : ℝ) + 1) ^ e)
  rw [Nat.cast_one, one_mul]
  linarith

end Papers.arxiv_2308_00501
