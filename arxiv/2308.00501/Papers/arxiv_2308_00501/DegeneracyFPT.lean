module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2308_00501.DegeneracyStep

import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Theorem 7 (FPT Algorithm for Degeneracy plus Solution Size `d + k`)

This module proves **Theorem 7 (`main.tex:523–525`)**: \textsc{BFVD} can be decided in
$O^*(2^{20\,d(k+1)^2})$ time on all `k : ℕ`, exact $O^*(2^{80\,d k^2})$ on `BFVDPosK` (`1 ≤ k`,
matching `main.tex:328`), establishing fixed-parameter tractability with respect to
`graphDegeneracy x.graph + x.k`.

## Main results

* `Papers.«arxiv-2308.00501».bfvd_decidableInTimeO_dk`: **Theorem 7 (`main.tex:523–525`)**,
  extending to `k = 0`.
* `Papers.«arxiv-2308.00501».bfvdPosK_decidableInTimeO_dk`: **Theorem 7 (`main.tex:523–525`)**
  with exact exponent $80\,d k^2$ on `BFVDPosK` (`1 ≤ k`).
* `Papers.«arxiv-2308.00501».bfvd_mem_FPT_dk`: `BFVD ∈ FPT encBFVD (fun x => graphDegeneracy + k)`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem 7 (`main.tex:523–525`) helpers -/

private def dkValid (x : BFVDInstance) : Bool :=
  decide (1 ≤ x.i) && decide (x.i ≤ x.j)

private def dkTrivYes (x : BFVDInstance) : Bool :=
  let n := x.graph.distinctVertices.length
  let d := degenBound x.graph (degenOrder x.graph)
  decide (n < x.i + x.j) || decide (d < x.i) || decide (n ≤ x.k)

private abbrev dkEncSt := encPair encDKParam encDKState

private def dkRounds (x : BFVDInstance) : ℕ :=
  if dkValid x && !dkTrivYes x then
    let n := x.graph.distinctVertices.length
    let d := degenBound x.graph (degenOrder x.graph)
    let iCap := min n x.i
    let kCap := min n x.k
    let thresh := max 1 ((4 * d + 2) * kCap)
    let B := (8 * d + 4) * kCap + iCap
    let scanLim := n * 2 ^ d
    let vcLim := (1 + thresh + 2 ^ thresh) ^ kCap * 2 ^ thresh
    B ^ kCap * ((kCap + 1) * (scanLim + 1) + (vcLim + 1))
  else 0

private def dkInitSt (x : BFVDInstance) : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState :=
  let n := x.graph.distinctVertices.length
  let d := degenBound x.graph (degenOrder x.graph)
  let iCap := min n x.i
  let jCap := min n x.j
  let kCap := min n x.k
  let thresh := max 1 ((4 * d + 2) * kCap)
  let B := (8 * d + 4) * kCap + iCap
  let scanLim := n * 2 ^ d
  let vcLim := (1 + thresh + 2 ^ thresh) ^ kCap * 2 ^ thresh
  (((x.graph, iCap, jCap, thresh), (kCap, B, scanLim, vcLim)),
    ((List.replicate kCap 0, 0, []), (0, (0, 0, [])),
      ([], ([], 0, true, false), dkValid x && dkTrivYes x)))

private def dkStepSt (st : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState) :
    ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState :=
  (st.1, dkStep st.1.1.1 st.1.1.2.1 st.1.1.2.2.1 st.1.1.2.2.2
    st.1.2.1 st.1.2.2.1 st.1.2.2.2.1 st.1.2.2.2.2 st.2)

private theorem dkStepSt_iter (x : BFVDInstance) (t : ℕ) :
    (dkStepSt^[t] (dkInitSt x)).1 = (dkInitSt x).1 ∧
    (dkStepSt^[t] (dkInitSt x)).2 =
      (dkStep x.graph (min x.graph.distinctVertices.length x.i)
        (min x.graph.distinctVertices.length x.j)
        (max 1 ((4 * degenBound x.graph (degenOrder x.graph) + 2) *
          min x.graph.distinctVertices.length x.k))
        (min x.graph.distinctVertices.length x.k)
        ((8 * degenBound x.graph (degenOrder x.graph) + 4) *
          min x.graph.distinctVertices.length x.k + min x.graph.distinctVertices.length x.i)
        (x.graph.distinctVertices.length * 2 ^ degenBound x.graph (degenOrder x.graph))
        ((1 + max 1 ((4 * degenBound x.graph (degenOrder x.graph) + 2) *
            min x.graph.distinctVertices.length x.k) +
          2 ^ max 1 ((4 * degenBound x.graph (degenOrder x.graph) + 2) *
            min x.graph.distinctVertices.length x.k)) ^
          min x.graph.distinctVertices.length x.k *
          2 ^ max 1 ((4 * degenBound x.graph (degenOrder x.graph) + 2) *
            min x.graph.distinctVertices.length x.k)))^[t] (dkInitSt x).2 := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp only [dkStepSt]
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private theorem dk_scan_all_fn (G : Graph) (D : List ℕ) :
    (degenOrder (deleteVerts G D)).length *
      2 ^ degenBound (deleteVerts G D) (degenOrder (deleteVerts G D)) ≤
      G.distinctVertices.length * 2 ^ degenBound G (degenOrder G) := by
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega) ?_)
  · rw [length_degenOrder]; exact length_distinctVertices_deleteVerts_le G D
  · rw [degenBound_eq_graphDegeneracy, degenBound_eq_graphDegeneracy]
    exact graphDegeneracy_deleteVerts_le G D

private theorem dk_vc_all_fn (thresh k m : ℕ) (hm : m < thresh) (krem : ℕ) (hkrem : krem ≤ k) :
    (1 + m + 2 ^ m) ^ krem * 2 ^ m ≤ (1 + thresh + 2 ^ thresh) ^ k * 2 ^ thresh := by
  have h2 : 2 ^ m ≤ 2 ^ thresh := Nat.pow_le_pow_right (by omega) hm.le
  have hb : 1 + m + 2 ^ m ≤ 1 + thresh + 2 ^ thresh := by omega
  have hpos : 0 < 1 + thresh + 2 ^ thresh := by
    have := Nat.two_pow_pos thresh; omega
  have hpow : (1 + m + 2 ^ m) ^ krem ≤ (1 + thresh + 2 ^ thresh) ^ k :=
    (Nat.pow_le_pow_left hb krem).trans (Nat.pow_le_pow_right hpos hkrem)
  exact Nat.mul_le_mul hpow h2

private theorem dkState_len_le (x : BFVDInstance) (t : ℕ) (ht : t ≤ dkRounds x) :
    (dkEncSt (dkStepSt^[t] (dkInitSt x))).length ≤ 1024 * ((encBFVD x).length + 1) ^ 3 + 1024 := by
  have hG_le : (encGraph x.graph).length ≤ (encBFVD x).length := by enc_len [encBFVD_apply]
  set L := (encBFVD x).length
  set n := x.graph.distinctVertices.length
  set d := degenBound x.graph (degenOrder x.graph)
  set iCap := min n x.i
  set jCap := min n x.j
  set kCap := min n x.k
  set thresh := max 1 ((4 * d + 2) * kCap)
  set B := (8 * d + 4) * kCap + iCap
  set scanLim := n * 2 ^ d
  set vcLim := (1 + thresh + 2 ^ thresh) ^ kCap * 2 ^ thresh
  have hn_le : n ≤ L := by
    have hdv_enc : (encList encNat x.graph.distinctVertices).length ≤ (encGraph x.graph).length :=
      length_encList_nodup_subset_vertices_le (Graph.nodup_distinctVertices x.graph)
        (fun _ hv => Graph.mem_distinctVertices.mp hv)
    exact ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
      x.graph.distinctVertices).trans hdv_enc).trans hG_le
  have hd_le : d ≤ L := (degenBound_le_encGraph x.graph).trans hG_le
  have hi_le : iCap ≤ L := (Nat.min_le_left _ _).trans hn_le
  have hj_le : jCap ≤ L := (Nat.min_le_left _ _).trans hn_le
  have hk_le : kCap ≤ L := (Nat.min_le_left _ _).trans hn_le
  have hthr_le : thresh ≤ 6 * (L + 1) ^ 2 := by
    have h1 : (4 * d + 2) * kCap ≤ (4 * L + 2) * L :=
      Nat.mul_le_mul (by omega) hk_le
    have h2 : thresh ≤ max 1 ((4 * L + 2) * L) := max_le_max_left 1 h1
    have h3 : max 1 ((4 * L + 2) * L) ≤ 6 * (L + 1) ^ 2 := by
      apply Nat.max_le.mpr; constructor <;> nlinarith
    exact h2.trans h3
  have hB_le : B ≤ 13 * (L + 1) ^ 2 := by
    have h1 : (8 * d + 4) * kCap ≤ (8 * L + 4) * L := Nat.mul_le_mul (by omega) hk_le
    dsimp only [B]
    nlinarith
  have hB_bits : (encNat B).length ≤ 13 * (L + 1) ^ 2 := by
    change B.bits.length ≤ _
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_self B).trans hB_le
  have hpow2d_bits : (encNat (2 ^ d)).length ≤ L + 1 := by
    change (2 ^ d).bits.length ≤ _; rw [Nat.size_eq_bits_len, Nat.size_pow]; omega
  have hscan_bits : (encNat scanLim).length ≤ 2 * L + 2 := by
    change (n * 2 ^ d).bits.length ≤ _; rw [Nat.size_eq_bits_len]
    have h1 := Nat.size_mul_le n (2 ^ d)
    have h2 : n.size ≤ n := Nat.size_le_self n
    have h3 : (2 ^ d).size ≤ L + 1 := by rw [Nat.size_pow]; omega
    omega
  have hpowThr_bits : (encNat (2 ^ thresh)).length ≤ 6 * (L + 1) ^ 2 + 1 := by
    change (2 ^ thresh).bits.length ≤ _; rw [Nat.size_eq_bits_len, Nat.size_pow]; omega
  have hvcBase_bits : (encNat (1 + thresh + 2 ^ thresh)).length ≤ 6 * (L + 1) ^ 2 + 3 := by
    change (1 + thresh + 2 ^ thresh).bits.length ≤ _; rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    have hlt : thresh < 2 ^ thresh := Nat.lt_two_pow_self
    have hpos : 1 ≤ 2 ^ thresh := Nat.two_pow_pos thresh
    calc 1 + thresh + 2 ^ thresh < 4 * 2 ^ thresh := by omega
      _ = 2 ^ (thresh + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (6 * (L + 1) ^ 2 + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hvcLim_bits : (encNat vcLim).length ≤ 16 * (L + 1) ^ 3 := by
    change vcLim.bits.length ≤ _; rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    have hlt : thresh < 2 ^ thresh := Nat.lt_two_pow_self
    have hpos : 1 ≤ 2 ^ thresh := Nat.two_pow_pos thresh
    have hbase_le : 1 + thresh + 2 ^ thresh ≤ 2 ^ (thresh + 2) := by
      have : 2 ^ (thresh + 2) = 4 * 2 ^ thresh := by rw [pow_add]; ring
      omega
    calc vcLim ≤ (2 ^ (thresh + 2)) ^ kCap * 2 ^ thresh :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase_le kCap)
      _ = 2 ^ ((thresh + 2) * kCap + thresh) := by rw [← pow_mul, ← pow_add]
      _ < 2 ^ (16 * (L + 1) ^ 3) := by
          refine Nat.pow_lt_pow_right (by omega) ?_
          have h1 : (thresh + 2) * kCap ≤ (6 * (L + 1) ^ 2 + 2) * L :=
            Nat.mul_le_mul (by omega) hk_le
          nlinarith
  have hP_len : (encDKParam (dkInitSt x).1).length ≤ 128 * (L + 1) ^ 3 + 128 := by
    rw [length_encDKParam]
    dsimp only [dkInitSt]
    change 2 * (2 * (encGraph x.graph).length + 1 +
        (2 * iCap + 1 + (2 * jCap + 1 + thresh))) + 1 +
      (2 * kCap + 1 + (2 * (encNat B).length + 1 +
        (2 * (encNat scanLim).length + 1 + (encNat vcLim).length))) ≤
      128 * (L + 1) ^ 3 + 128
    have hsq : (L + 1) ^ 2 ≤ (L + 1) ^ 3 :=
      Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)
    nlinarith
  have hS_len : (encDKState (dkStepSt^[t] (dkInitSt x)).2).length ≤ 512 * (L + 1) ^ 3 + 512 := by
    cases t with
    | zero =>
      rw [Function.iterate_zero_apply]
      have hrep : (encList encNat (List.replicate kCap 0)).length ≤ L := by
        have h0 : ∀ m, (encList encNat (List.replicate m 0)).length = m := by
          intro m; induction m with
          | zero => simp [encList_nil]
          | succ m ihm =>
            rw [List.replicate_succ, encList_cons, List.length_append, length_frame, ihm]
            change 2 * (0 : ℕ).bits.length + 1 + m = m + 1; simp; omega
        rw [h0]; exact hk_le
      rw [length_encDKState]
      dsimp only [dkInitSt]
      simp only [encList_nil, List.length_nil]
      have h0n : (encNat 0).length = 0 := by change (0 : ℕ).bits.length = 0; simp
      have hb : ∀ b : Bool, (encBool b).length = 1 := fun _ => rfl
      simp only [h0n, hb]
      dsimp only [kCap, n] at hrep
      have hL3 : L ≤ (L + 1) ^ 3 :=
        (Nat.le_succ L).trans (by simpa using Nat.le_self_pow (n := 3) (by omega) (L + 1))
      omega
    | succ t' =>
      have hrun : (dkValid x && !dkTrivYes x) = true := by
        by_contra hc
        have h0 : dkRounds x = 0 := by
          have hcf := Bool.eq_false_iff.mpr hc
          simp only [dkRounds, hcf, Bool.false_eq_true, ↓reduceIte]
        omega
      have hval : 1 ≤ x.i ∧ x.i ≤ x.j := by
        simp only [Bool.and_eq_true, dkValid, decide_eq_true_eq] at hrun; exact hrun.1
      have htrf : dkTrivYes x = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrun; exact hrun.2
      have hbounds : x.i + x.j ≤ n ∧ x.i ≤ d ∧ x.k < n := by
        simp only [dkTrivYes, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt,
          not_le] at htrf
        exact ⟨htrf.1.1, htrf.1.2, htrf.2⟩
      have hi_eq : iCap = x.i := Nat.min_eq_right (by omega)
      have hj_eq : jCap = x.j := Nat.min_eq_right (by omega)
      have hk_eq : kCap = x.k := Nat.min_eq_right hbounds.2.2.le
      have hinit2 : (dkInitSt x).2 =
          ((List.replicate kCap 0, 0, []), (0, (0, 0, [])), ([], ([], 0, true, false), false)) := by
        simp [dkInitSt, htrf, kCap, n]
      rw [(dkStepSt_iter x (t' + 1)).2, hinit2]
      set brLen := (kCap + 1) * (scanLim + 1) + (vcLim + 1)
      have hbrPos : 0 < brLen := by omega
      set q := (t' + 1) / brLen
      set rem := (t' + 1) % brLen
      have hrem_lt : rem < brLen := Nat.mod_lt _ hbrPos
      have ht_eq : t' + 1 = rem + q * brLen := by
        have h := Nat.div_add_mod (t' + 1) brLen
        dsimp only [q, rem]
        rw [Nat.mul_comm, Nat.add_comm] at h
        exact h.symm
      obtain ⟨ans_q, hq_st, _⟩ := dkStep_branches_iter x.graph iCap jCap thresh kCap B scanLim
        vcLim (dk_scan_all_fn x.graph) (dk_vc_all_fn thresh kCap) q
      rw [ht_eq, Function.iterate_add_apply, hq_st]
      set digits := (nextOdometer B)^[q] (List.replicate kCap 0)
      have hdig_len : digits.length = kCap := by
        simpa [digits] using length_iterate_nextOdometer B q (List.replicate kCap 0)
      have hB_pos : 1 ≤ B := by omega
      have hdig_lt : ∀ c ∈ digits, c < B :=
        iterate_nextOdometer_lt hB_pos q fun c hc => by
          rw [(List.mem_replicate.mp hc).2]; omega
      obtain ⟨h1, h2, hDnd, hDmem, htk_le, hsr_le, hsm_lt, hXand, hXamem,
        hvcXnd, hvcXmem, _, hvcOlen, hvcOlt, hvcMlt⟩ :=
        dkStep_branch_mid_inv x.graph iCap jCap thresh kCap B scanLim vcLim
          (by omega) (by omega) (dk_scan_all_fn x.graph) digits hdig_len ans_q hrem_lt
      set st2 := (dkStep x.graph iCap jCap thresh kCap B scanLim vcLim)^[rem]
        ((digits, 0, []), (0, (0, 0, [])), ([], ([], 0, true, false), ans_q))
      have hdig_enc : (encList encNat st2.1.1).length ≤ L * (2 * (13 * (L + 1) ^ 2) + 1) := by
        rw [h1]
        calc (encList encNat digits).length
            ≤ digits.length * (2 * (encNat B).length + 1) := length_encList_odom_le hdig_lt
          _ ≤ L * (2 * (13 * (L + 1) ^ 2) + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
      have hD_enc : (encList encNat st2.1.2.2).length ≤ L :=
        (length_encList_nodup_subset_vertices_le hDnd hDmem).trans hG_le
      have htk_enc : (encNat st2.2.1.1).length ≤ 16 * (L + 1) ^ 3 + 2 := by
        rcases le_max_iff.mp htk_le with hs | hv
        · have hL3 : L + 1 ≤ (L + 1) ^ 3 := by
            simpa using Nat.le_self_pow (n := 3) (by omega) (L + 1)
          have h1 := (length_encNat_mono hs).trans hscan_bits
          omega
        · exact ((length_encNat_mono hv).trans hvcLim_bits).trans (by omega)
      have hsm_enc : (encNat st2.2.1.2.2.1).length ≤ L + 1 :=
        (length_encNat_mono hsm_lt.le).trans hpow2d_bits
      have hXa_enc : (encList encNat st2.2.1.2.2.2).length ≤ L :=
        (length_encList_nodup_subset_vertices_le hXand hXamem).trans hG_le
      have hvcX_enc : (encList encNat st2.2.2.1).length ≤ L :=
        (length_encList_nodup_subset_vertices_le hvcXnd hvcXmem).trans hG_le
      have hvcO_enc : (encList encNat st2.2.2.2.1.1).length ≤
          L * (2 * (6 * (L + 1) ^ 2 + 3) + 1) :=
        (length_encList_odom_le hvcOlt).trans (Nat.mul_le_mul (by omega) (by omega))
      have hvcM_enc : (encNat st2.2.2.2.1.2.1).length ≤ 6 * (L + 1) ^ 2 + 1 :=
        (length_encNat_mono hvcMlt.le).trans hpowThr_bits
      have hb : ∀ b : Bool, (encBool b).length = 1 := fun _ => rfl
      have hsq : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)
      have hL1 : L + 1 ≤ (L + 1) ^ 2 := by
        simpa using Nat.le_self_pow (n := 2) (by omega) (L + 1)
      have hL2pos : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      have h1_cub : L * (2 * (13 * (L + 1) ^ 2) + 1) ≤ 27 * (L + 1) ^ 3 := by
        calc L * (2 * (13 * (L + 1) ^ 2) + 1)
            ≤ (L + 1) * (27 * (L + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ L) (by omega)
          _ = 27 * (L + 1) ^ 3 := by ring
      have h2_cub : L * (2 * (6 * (L + 1) ^ 2 + 3) + 1) ≤ 19 * (L + 1) ^ 3 := by
        calc L * (2 * (6 * (L + 1) ^ 2 + 3) + 1)
            ≤ (L + 1) * (19 * (L + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ L) (by omega)
          _ = 19 * (L + 1) ^ 3 := by ring
      rw [length_encDKState]
      simp only [hb]
      omega
  dsimp only [dkEncSt]
  rw [length_encPair, (dkStepSt_iter x t).1]
  omega

private theorem dk_spec (x : BFVDInstance) :
    x ∈ BFVD ↔ (dkStepSt^[dkRounds x] (dkInitSt x)).2.2.2.2.2 = true := by
  rw [mem_BFVD_iff]
  by_cases hval : dkValid x = true
  · have hval' : 1 ≤ x.i ∧ x.i ≤ x.j := by simpa [dkValid] using hval
    by_cases htr : dkTrivYes x = true
    · have h0 : dkRounds x = 0 := by simp [dkRounds, hval, htr]
      rw [h0, Function.iterate_zero_apply]
      simp only [dkInitSt, hval, htr, Bool.and_self, iff_true]
      refine ⟨hval'.1, hval'.2, ?_⟩
      simp only [dkTrivYes, Bool.or_eq_true, decide_eq_true_eq] at htr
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
          rw [graphDegeneracy_eq] at heq; omega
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
        have := mem_deleteVerts_vertices.mp u.2
        exact (this.2 (Graph.mem_distinctVertices.mpr this.1)).elim
    · have htrf := Bool.eq_false_iff.mpr htr
      have hbounds : x.i + x.j ≤ x.graph.distinctVertices.length ∧
          x.i ≤ degenBound x.graph (degenOrder x.graph) ∧
          x.k < x.graph.distinctVertices.length := by
        simp only [dkTrivYes, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt,
          not_le] at htrf
        exact ⟨htrf.1.1, htrf.1.2, htrf.2⟩
      set n := x.graph.distinctVertices.length
      set d := degenBound x.graph (degenOrder x.graph)
      have hi_cap : min n x.i = x.i := Nat.min_eq_right (by omega)
      have hj_cap : min n x.j = x.j := Nat.min_eq_right (by omega)
      have hk_cap : min n x.k = x.k := Nat.min_eq_right hbounds.2.2.le
      set thresh := max 1 ((4 * d + 2) * x.k)
      set B := (8 * d + 4) * x.k + x.i
      set scanLim := n * 2 ^ d
      set vcLim := (1 + thresh + 2 ^ thresh) ^ x.k * 2 ^ thresh
      have hrounds_eq : dkRounds x = B ^ x.k * ((x.k + 1) * (scanLim + 1) + (vcLim + 1)) := by
        simp only [dkRounds, hval, htrf, Bool.not_false, Bool.and_self, ↓reduceIte,
          hi_cap, hk_cap, n, d, thresh, B, scanLim, vcLim]
      have hinit2 : (dkInitSt x).2 =
          ((List.replicate x.k 0, 0, []), (0, (0, 0, [])), ([], ([], 0, true, false), false)) := by
        simp [dkInitSt, htrf, hk_cap, n]
      rw [(dkStepSt_iter x (dkRounds x)).2, hrounds_eq, hinit2, hi_cap, hj_cap, hk_cap]
      obtain ⟨ans, hst_eq, hans⟩ := dkStep_branches_iter x.graph x.i x.j thresh x.k B scanLim
        vcLim (dk_scan_all_fn x.graph) (dk_vc_all_fn thresh x.k) (B ^ x.k)
      rw [hst_eq]
      dsimp only
      rw [hans]
      have hfol := dkFollow_spec (G := x.graph) (i := x.i) (j := x.j) (d := d) (k := x.k)
        hval'.1 hval'.2 (by dsimp only [d]; rw [degenBound_eq_graphDegeneracy])
      have hB_pos : 1 ≤ B := by omega
      constructor
      · rintro ⟨_, _, hsol⟩
        obtain ⟨digits, hlen, hlt, hok⟩ := hfol.mpr hsol
        obtain ⟨hq_lt, hq_eq⟩ := exists_iter_nextOdometer hB_pos hlen hlt
        exact ⟨odomVal B digits, hq_lt, hq_eq.symm ▸ hok⟩
      · rintro ⟨q', _, hok⟩
        refine ⟨hval'.1, hval'.2, hfol.mp
          ⟨(nextOdometer B)^[q'] (List.replicate x.k 0), ?_, ?_, hok⟩⟩
        · simpa using length_iterate_nextOdometer B q' (List.replicate x.k 0)
        · exact iterate_nextOdometer_lt hB_pos q' fun c hc => by
            rw [(List.mem_replicate.mp hc).2]; omega
  · have hvalf := Bool.eq_false_iff.mpr hval
    have h0 : dkRounds x = 0 := by simp [dkRounds, hvalf]
    rw [h0, Function.iterate_zero_apply]
    simp only [dkInitSt, hvalf, Bool.false_and, Bool.false_eq_true, iff_false]
    intro h
    apply hval
    simp [dkValid, h.1, h.2.1]

private theorem dkRounds_le (x : BFVDInstance) :
    dkRounds x + 1 ≤
      8 * 2 ^ (20 * graphDegeneracy x.graph * (x.k + 1) ^ 2) * ((encBFVD x).length + 1) ^ 2 := by
  have hG_le : (encGraph x.graph).length ≤ (encBFVD x).length := by enc_len [encBFVD_apply]
  set L := (encBFVD x).length
  have hn_le : x.graph.distinctVertices.length ≤ L := by
    have hdv_enc : (encList encNat x.graph.distinctVertices).length ≤ (encGraph x.graph).length :=
      length_encList_nodup_subset_vertices_le (Graph.nodup_distinctVertices x.graph)
        (fun _ hv => Graph.mem_distinctVertices.mp hv)
    exact ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
      x.graph.distinctVertices).trans hdv_enc).trans hG_le
  by_cases hrun : (dkValid x && !dkTrivYes x) = true
  · have hval : 1 ≤ x.i ∧ x.i ≤ x.j := by
      simp only [Bool.and_eq_true, dkValid, decide_eq_true_eq] at hrun; exact hrun.1
    have hbounds : x.i + x.j ≤ x.graph.distinctVertices.length ∧
        x.i ≤ degenBound x.graph (degenOrder x.graph) ∧
        x.k < x.graph.distinctVertices.length := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', dkTrivYes, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, not_lt, not_le] at hrun
      exact ⟨hrun.2.1.1, hrun.2.1.2, hrun.2.2⟩
    set n := x.graph.distinctVertices.length
    set d := graphDegeneracy x.graph
    have hd_eq : degenBound x.graph (degenOrder x.graph) = d := degenBound_eq_graphDegeneracy _
    have hd_pos : 1 ≤ d := by omega
    have hi_cap : min n x.i = x.i := Nat.min_eq_right (by omega)
    have hk_cap : min n x.k = x.k := Nat.min_eq_right hbounds.2.2.le
    set thresh := max 1 ((4 * d + 2) * x.k)
    set B := (8 * d + 4) * x.k + x.i
    set scanLim := n * 2 ^ d
    set vcLim := (1 + thresh + 2 ^ thresh) ^ x.k * 2 ^ thresh
    have hr_eq : dkRounds x = B ^ x.k * ((x.k + 1) * (scanLim + 1) + (vcLim + 1)) := by
      simp only [dkRounds, hrun, ↓reduceIte, hd_eq, hi_cap, hk_cap, n, d, thresh, B, scanLim, vcLim]
    rw [hr_eq]
    have hB_pow : B ^ x.k ≤ 2 ^ (6 * d * (x.k + 1) ^ 2) := by
      by_cases hk0 : x.k = 0
      · rw [hk0]; simp only [pow_zero]; exact Nat.two_pow_pos _
      · have hk1 : 1 ≤ x.k := by omega
        have hd2 : d < 2 ^ d := Nat.lt_two_pow_self
        have hk2 : x.k < 2 ^ x.k := Nat.lt_two_pow_self
        have hB_le1 : B ≤ 13 * d * x.k := by
          have : x.i ≤ d := by omega
          dsimp only [B]; nlinarith
        have hB_le2 : B ≤ 2 ^ (4 + d + x.k) := by
          calc B ≤ 13 * d * x.k := hB_le1
            _ ≤ 16 * 2 ^ d * 2 ^ x.k := by
                have h1 : 13 * d ≤ 16 * 2 ^ d := by nlinarith
                exact Nat.mul_le_mul h1 hk2.le
            _ = 2 ^ (4 + d + x.k) := by rw [pow_add, pow_add]; ring
        calc B ^ x.k ≤ (2 ^ (4 + d + x.k)) ^ x.k := Nat.pow_le_pow_left hB_le2 _
          _ = 2 ^ ((4 + d + x.k) * x.k) := (pow_mul _ _ _).symm
          _ ≤ 2 ^ (6 * d * (x.k + 1) ^ 2) := by
              refine Nat.pow_le_pow_right (by omega) ?_
              nlinarith
    have hthr_le : thresh ≤ (4 * d + 2) * x.k + 1 := by
      dsimp only [thresh]; apply Nat.max_le.mpr; constructor <;> omega
    have hvc_pow : vcLim ≤ 2 ^ (14 * d * (x.k + 1) ^ 2) := by
      have hlt : thresh < 2 ^ thresh := Nat.lt_two_pow_self
      have hpos : 1 ≤ 2 ^ thresh := Nat.two_pow_pos thresh
      have hbase_le : 1 + thresh + 2 ^ thresh ≤ 2 ^ (thresh + 2) := by
        have : 2 ^ (thresh + 2) = 4 * 2 ^ thresh := by rw [pow_add]; ring
        omega
      calc vcLim ≤ (2 ^ (thresh + 2)) ^ x.k * 2 ^ thresh :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase_le _)
        _ = 2 ^ ((thresh + 2) * x.k + thresh) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ (14 * d * (x.k + 1) ^ 2) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            have h1 : (thresh + 2) * x.k ≤ ((4 * d + 2) * x.k + 3) * x.k :=
              Nat.mul_le_mul_right _ (by omega)
            nlinarith
    have hscan_le : (x.k + 1) * (scanLim + 1) ≤ (L + 1) ^ 2 * 2 ^ (14 * d * (x.k + 1) ^ 2) := by
      have hk1 : x.k + 1 ≤ L + 1 := by omega
      have h2d_pos : 1 ≤ 2 ^ d := Nat.two_pow_pos d
      have hsn : scanLim + 1 ≤ (L + 1) * 2 ^ d := by
        calc n * 2 ^ d + 1 ≤ L * 2 ^ d + 2 ^ d :=
              Nat.add_le_add (Nat.mul_le_mul_right _ hn_le) h2d_pos
          _ = (L + 1) * 2 ^ d := by rw [Nat.add_mul, one_mul]
      have h2d_le : 2 ^ d ≤ 2 ^ (14 * d * (x.k + 1) ^ 2) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have : 1 ≤ (x.k + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
        nlinarith
      calc (x.k + 1) * (scanLim + 1)
          ≤ (L + 1) * ((L + 1) * 2 ^ d) := Nat.mul_le_mul hk1 hsn
        _ = (L + 1) ^ 2 * 2 ^ d := by ring
        _ ≤ (L + 1) ^ 2 * 2 ^ (14 * d * (x.k + 1) ^ 2) := Nat.mul_le_mul_left _ h2d_le
    have hL2 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have hvc1 : vcLim + 1 ≤ 2 * (L + 1) ^ 2 * 2 ^ (14 * d * (x.k + 1) ^ 2) := by
      have hpos : 1 ≤ 2 ^ (14 * d * (x.k + 1) ^ 2) := Nat.two_pow_pos _
      have h1 : 2 ^ (14 * d * (x.k + 1) ^ 2) ≤ (L + 1) ^ 2 * 2 ^ (14 * d * (x.k + 1) ^ 2) :=
        Nat.le_mul_of_pos_left _ hL2
      nlinarith
    have hph_le : (x.k + 1) * (scanLim + 1) + (vcLim + 1) ≤
        3 * (L + 1) ^ 2 * 2 ^ (14 * d * (x.k + 1) ^ 2) := by nlinarith
    have hprod : B ^ x.k * ((x.k + 1) * (scanLim + 1) + (vcLim + 1)) ≤
        3 * 2 ^ (20 * d * (x.k + 1) ^ 2) * (L + 1) ^ 2 := by
      calc B ^ x.k * ((x.k + 1) * (scanLim + 1) + (vcLim + 1))
          ≤ 2 ^ (6 * d * (x.k + 1) ^ 2) * (3 * (L + 1) ^ 2 * 2 ^ (14 * d * (x.k + 1) ^ 2)) :=
            Nat.mul_le_mul hB_pow hph_le
        _ = 3 * (2 ^ (6 * d * (x.k + 1) ^ 2) * 2 ^ (14 * d * (x.k + 1) ^ 2)) * (L + 1) ^ 2 := by
            ring
        _ = 3 * 2 ^ (20 * d * (x.k + 1) ^ 2) * (L + 1) ^ 2 := by
            rw [← pow_add]
            congr 2; congr 1; ring
    have hpos_rhs : 1 ≤ 2 ^ (20 * d * (x.k + 1) ^ 2) * (L + 1) ^ 2 :=
      Nat.mul_pos (Nat.two_pow_pos _) hL2
    set P := 2 ^ (20 * d * (x.k + 1) ^ 2) * (L + 1) ^ 2
    have h8P : 8 * 2 ^ (20 * d * (x.k + 1) ^ 2) * (L + 1) ^ 2 = 8 * P := by dsimp only [P]; ring
    have h3P : 3 * 2 ^ (20 * d * (x.k + 1) ^ 2) * (L + 1) ^ 2 = 3 * P := by dsimp only [P]; ring
    rw [h3P] at hprod; rw [h8P]; omega
  · have h0 : dkRounds x = 0 := by
      have hrunf := Bool.eq_false_iff.mpr hrun
      simp only [dkRounds, hrunf, Bool.false_eq_true, ↓reduceIte]
    rw [h0]
    have h1 : 1 ≤ 2 ^ (20 * graphDegeneracy x.graph * (x.k + 1) ^ 2) := Nat.two_pow_pos _
    have h2 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    have h12 : 1 ≤ 2 ^ (20 * graphDegeneracy x.graph * (x.k + 1) ^ 2) * (L + 1) ^ 2 :=
      Nat.mul_pos h1 h2
    set P := 2 ^ (20 * graphDegeneracy x.graph * (x.k + 1) ^ 2) * (L + 1) ^ 2
    have h8P : 8 * 2 ^ (20 * graphDegeneracy x.graph * (x.k + 1) ^ 2) * (L + 1) ^ 2 = 8 * P := by
      dsimp only [P]; ring
    rw [h8P]; omega

/-! ### Theorem 7 (`main.tex:523–525`) -/

/-- **Theorem 7 (`main.tex:523–525`)**: \textsc{BFVD} is decidable in
$O^*(2^{20\,d(k + 1)^2})$ time (hence $O^*(2^{80\,d k^2})$ on `BFVDPosK` for $k \ge 1$). -/
theorem bfvd_decidableInTimeO_dk :
    ∃ e : ℕ, DecidableInTimeO BFVD encBFVD
      (fun x => (2 : ℝ) ^ (20 * graphDegeneracy x.graph * (x.k + 1) ^ 2) *
        (((encBFVD x).length : ℝ) + 1) ^ e) := by
  have hGraph : ComputableInPolyTime BFVDInstance.graph encBFVD encGraph := by fun_prop
  have hI : ComputableInPolyTime BFVDInstance.i encBFVD encNat := by fun_prop
  have hJ : ComputableInPolyTime BFVDInstance.j encBFVD encNat := by fun_prop
  have hK : ComputableInPolyTime BFVDInstance.k encBFVD encNat := by fun_prop
  have hvalid : ComputableInPolyTime dkValid encBFVD encBool :=
    (bool_and.comp ((binary_le.comp ((const 1).prod hI)).prod
      (binary_le.comp (hI.prod hJ)))).of_enc_eq fun _ => rfl
  have hn_u : ComputableInPolyTime (fun x : BFVDInstance => x.graph.distinctVertices.length)
      encBFVD encUnary :=
    ((length_list encNat).comp
      ((by fun_prop : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp
        hGraph)).of_enc_eq fun _ => rfl
  have hn_b : ComputableInPolyTime (fun x : BFVDInstance => x.graph.distinctVertices.length)
      encBFVD encNat := (unary_to_binary.comp hn_u).of_enc_eq fun _ => rfl
  have hord := (computableInPolyTime_degenOrder.comp hGraph).of_enc_eq fun _ => rfl
  have hd_u : ComputableInPolyTime (fun x : BFVDInstance => degenBound x.graph (degenOrder x.graph))
      encBFVD encUnary := (computableInPolyTime_degenBound.comp (hGraph.prod hord)).of_enc_eq
        fun _ => rfl
  have hd_b : ComputableInPolyTime (fun x : BFVDInstance => degenBound x.graph (degenOrder x.graph))
      encBFVD encNat := (unary_to_binary.comp hd_u).of_enc_eq fun _ => rfl
  have hij := (binary_add.comp (hI.prod hJ)).of_enc_eq fun _ => rfl
  have htriv : ComputableInPolyTime dkTrivYes encBFVD encBool :=
    (bool_or.comp ((bool_or.comp ((binary_lt.comp (hn_b.prod hij)).prod
      (binary_lt.comp (hd_b.prod hI)))).prod (binary_le.comp (hn_b.prod hK)))).of_enc_eq
      fun _ => rfl
  have hiCap : ComputableInPolyTime
      (fun x : BFVDInstance => min x.graph.distinctVertices.length x.i)
      encBFVD encUnary := (binary_min_unary' hn_u hI).of_enc_eq fun _ => rfl
  have hjCap : ComputableInPolyTime
      (fun x : BFVDInstance => min x.graph.distinctVertices.length x.j)
      encBFVD encUnary := (binary_min_unary' hn_u hJ).of_enc_eq fun _ => rfl
  have hkCap : ComputableInPolyTime
      (fun x : BFVDInstance => min x.graph.distinctVertices.length x.k)
      encBFVD encUnary := (binary_min_unary' hn_u hK).of_enc_eq fun _ => rfl
  have hiCap_b := (unary_to_binary.comp hiCap).of_enc_eq fun _ => rfl
  have hkCap_b := (unary_to_binary.comp hkCap).of_enc_eq fun _ => rfl
  have h4d2_u : ComputableInPolyTime
      (fun x : BFVDInstance => (4 * degenBound x.graph (degenOrder x.graph) + 2) *
        min x.graph.distinctVertices.length x.k) encBFVD encUnary :=
    (unary_mul.comp ((unary_add.comp ((unary_mul.comp ((const 4).prod hd_u)).prod (const 2))).prod
      hkCap)).of_enc_eq fun _ => rfl
  have hthresh_u : ComputableInPolyTime
      (fun x : BFVDInstance => max 1 ((4 * degenBound x.graph (degenOrder x.graph) + 2) *
        min x.graph.distinctVertices.length x.k)) encBFVD encUnary :=
    (ComputableInPolyTime.ite (unary_le.comp ((const 1).prod h4d2_u)) h4d2_u (const 1)).of_enc_eq
      fun x => by
        by_cases h : 1 ≤ (4 * degenBound x.graph (degenOrder x.graph) + 2) *
            min x.graph.distinctVertices.length x.k
        · simp [h]
        · have h0 : (4 * degenBound x.graph (degenOrder x.graph) + 2) *
              min x.graph.distinctVertices.length x.k ≤ 1 := by omega
          simp [h, Nat.max_eq_left h0]
  have hthresh_b := (unary_to_binary.comp hthresh_u).of_enc_eq fun _ => rfl
  have hB_b : ComputableInPolyTime
      (fun x : BFVDInstance => (8 * degenBound x.graph (degenOrder x.graph) + 4) *
        min x.graph.distinctVertices.length x.k + min x.graph.distinctVertices.length x.i)
      encBFVD encNat :=
    (binary_add.comp ((binary_mul.comp
      ((binary_add.comp ((binary_mul.comp ((const 8).prod hd_b)).prod (const 4))).prod
        hkCap_b)).prod hiCap_b)).of_enc_eq fun _ => rfl
  have hpow2d := (binary_two_pow.comp hd_u).of_enc_eq fun _ => rfl
  have hscanLim := (binary_mul.comp (hn_b.prod hpow2d)).of_enc_eq fun _ => rfl
  have hpowThr := (binary_two_pow.comp hthresh_u).of_enc_eq fun _ => rfl
  have hvcBase := (binary_add.comp ((binary_add.comp ((const 1).prod hthresh_b)).prod
    hpowThr)).of_enc_eq fun _ => rfl
  have hvcLim : ComputableInPolyTime
      (fun x : BFVDInstance =>
        let thresh := max 1 ((4 * degenBound x.graph (degenOrder x.graph) + 2) *
          min x.graph.distinctVertices.length x.k)
        (1 + thresh + 2 ^ thresh) ^ min x.graph.distinctVertices.length x.k * 2 ^ thresh)
      encBFVD encNat :=
    (binary_mul.comp ((binary_pow.comp (hvcBase.prod hkCap)).prod hpowThr)).of_enc_eq
      fun _ => rfl
  have hrounds : ComputableInPolyTime dkRounds encBFVD encNat := by
    have hcond := bool_and.comp (hvalid.prod (bool_not.comp htriv))
    have hpowB := binary_pow.comp (hB_b.prod hkCap)
    have hphase := binary_add.comp
      ((binary_mul.comp ((binary_add.comp (hkCap_b.prod (const 1))).prod
        (binary_add.comp (hscanLim.prod (const 1))))).prod
      (binary_add.comp (hvcLim.prod (const 1))))
    exact (ComputableInPolyTime.ite hcond (binary_mul.comp (hpowB.prod hphase))
      (const 0)).of_enc_eq fun x => rfl
  have hinit : ComputableInPolyTime dkInitSt encBFVD dkEncSt := by
    let encScan := encPair encUnary (encPair encNat (encList encNat))
    let encVC := encPair (encList encNat) (encPair encNat (encPair encBool encBool))
    have hp := (hGraph.prod (hiCap.prod (hjCap.prod hthresh_u))).prod
      (hkCap.prod (hB_b.prod (hscanLim.prod hvcLim)))
    have hrep := ComputableInPolyTime.replicate hkCap (const (encOut := encNat) 0)
    have hs : ComputableInPolyTime (fun x : BFVDInstance => (dkInitSt x).2) encBFVD encDKState :=
      ((hrep.prod ((const (encOut := encUnary) 0).prod (const (encOut := encList encNat) []))).prod
        (((const (encOut := encNat) 0).prod (const (encOut := encScan) (0, 0, []))).prod
          ((const (encOut := encList encNat) []).prod
            ((const (encOut := encVC) ([], 0, true, false)).prod
              (bool_and.comp (hvalid.prod htriv)))))).of_enc_eq fun _ => rfl
    exact (hp.prod hs).of_enc_eq fun _ => rfl
  have hstep : ComputableInPolyTime dkStepSt dkEncSt dkEncSt :=
    ((fst encDKParam encDKState).prod computableInPolyTime_dkStep).of_enc_eq fun _ => rfl
  have hextract : ComputableInPolyTime (fun st : _ × DKState => st.2.2.2.2.2) dkEncSt encBool :=
    ((snd _ encBool).comp ((snd (encList encNat) _).comp ((snd _ _).comp
      ((snd _ _).comp (snd encDKParam encDKState))))).of_enc_eq fun _ => rfl
  have hB : PolyBounded (fun x : BFVDInstance => (encBFVD x).length)
      (fun x => 1024 * ((encBFVD x).length + 1) ^ 3 + 1024) :=
    PolyBounded.of_forall_le 2048 3 (fun x => by
      have h1 : 1 ≤ ((encBFVD x).length + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
      nlinarith)
  obtain ⟨e, hdec⟩ := decidableInTimeO_of_iterate_polyStep hrounds hinit hstep hextract _ hB
    dkState_len_le dk_spec
  clear hGraph hI hJ hK hvalid hn_u hn_b hord hd_u hd_b hij htriv hiCap hjCap hkCap hiCap_b hkCap_b
    h4d2_u hthresh_u hthresh_b hB_b hpow2d hscanLim hpowThr hvcBase hvcLim hrounds hinit hstep
    hextract hB
  refine ⟨e + 2, hdec.mono 8 (fun x => ?_) (fun _ => by positivity)⟩
  have hle_r : ((dkRounds x : ℝ) + 1) ≤
      8 * (2 : ℝ) ^ (20 * graphDegeneracy x.graph * (x.k + 1) ^ 2) *
        (((encBFVD x).length : ℝ) + 1) ^ 2 := by
    exact_mod_cast dkRounds_le x
  have hmul := mul_le_mul_of_nonneg_right hle_r
    (by positivity : (0 : ℝ) ≤ (((encBFVD x).length : ℝ) + 1) ^ e)
  have hexp : (((encBFVD x).length : ℝ) + 1) ^ (e + 2) =
      (((encBFVD x).length : ℝ) + 1) ^ 2 * (((encBFVD x).length : ℝ) + 1) ^ e := by
    rw [pow_add]; ring
  rw [hexp, Nat.cast_ofNat]
  linarith

/-- **Theorem 7 (`main.tex:523–525`), positive-`k` form (`main.tex:328`)**: on
`BFVDPosK` (`1 ≤ x.k`), \textsc{BFVD} is decidable in $O^*(2^{80\,d k^2})$ time with zero `+ 1`
offset in the exponent. -/
theorem bfvdPosK_decidableInTimeO_dk :
    ∃ e : ℕ, DecidableInTimeO BFVDPosK encBFVD
      (fun x => (2 : ℝ) ^ (80 * graphDegeneracy x.graph * x.k ^ 2) *
        (((encBFVD x).length : ℝ) + 1) ^ e) := by
  obtain ⟨e1, hdec1⟩ := bfvd_decidableInTimeO_dk
  have hp : ComputableInPolyTime (fun x : BFVDInstance => decide (1 ≤ x.k)) encBFVD encBool :=
    (binary_le.comp ((const (encOut := encNat) 1).prod
      (by fun_prop : ComputableInPolyTime BFVDInstance.k encBFVD encNat))).of_enc_eq fun _ => rfl
  obtain ⟨e2, hinter⟩ := hdec1.inter hp (fun _ => by positivity)
  have hset : { x : BFVDInstance | decide (1 ≤ x.k) = true } ∩ BFVD = BFVDPosK := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, decide_eq_true_eq, mem_BFVDPosK_iff]
  rw [hset] at hinter
  refine ⟨max e1 e2, hinter.mono 2 (fun x => ?_) (fun _ => by positivity)⟩
  set L : ℝ := ((encBFVD x).length : ℝ)
  set E : ℕ := max e1 e2
  have hL1 : (1 : ℝ) ≤ L + 1 := by linarith [(Nat.cast_nonneg (encBFVD x).length : (0 : ℝ) ≤ L)]
  have he1 : (L + 1) ^ e1 ≤ (L + 1) ^ E := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have he2 : (L + 1) ^ e2 ≤ (L + 1) ^ E := pow_le_pow_right₀ hL1 (le_max_right _ _)
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (80 * graphDegeneracy x.graph * x.k ^ 2) :=
    one_le_pow₀ (by norm_num)
  split_ifs with h
  · have hk : 1 ≤ x.k := by simpa using h
    have hexp : 20 * graphDegeneracy x.graph * (x.k + 1) ^ 2 ≤
        80 * graphDegeneracy x.graph * x.k ^ 2 := by
      have h1 : (x.k + 1) ^ 2 ≤ 4 * x.k ^ 2 := by nlinarith
      calc 20 * graphDegeneracy x.graph * (x.k + 1) ^ 2
          ≤ 20 * graphDegeneracy x.graph * (4 * x.k ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 80 * graphDegeneracy x.graph * x.k ^ 2 := by ring
    have hpow : (2 : ℝ) ^ (20 * graphDegeneracy x.graph * (x.k + 1) ^ 2) ≤
        (2 : ℝ) ^ (80 * graphDegeneracy x.graph * x.k ^ 2) := pow_le_pow_right₀ (by norm_num) hexp
    have hmul1 := mul_le_mul hpow he1 (by positivity) (by positivity)
    have hmul2 : (L + 1) ^ e2 ≤
        (2 : ℝ) ^ (80 * graphDegeneracy x.graph * x.k ^ 2) * (L + 1) ^ E := by
      nlinarith [he2, hpow1, show (0 : ℝ) ≤ (L + 1) ^ E by positivity]
    rw [Nat.cast_ofNat]; linarith
  · have hmul2 : (L + 1) ^ e2 ≤
        (2 : ℝ) ^ (80 * graphDegeneracy x.graph * x.k ^ 2) * (L + 1) ^ E := by
      nlinarith [he2, hpow1, show (0 : ℝ) ≤ (L + 1) ^ E by positivity]
    have hpos : (0 : ℝ) ≤
        (2 : ℝ) ^ (80 * graphDegeneracy x.graph * x.k ^ 2) * (L + 1) ^ E := by positivity
    rw [Nat.cast_ofNat]; linarith

/-- Corollary of **Theorem 7 (`main.tex:523–525`)**: \textsc{BFVD} is fixed-parameter
tractable when parameterized by degeneracy plus solution size `graphDegeneracy x.graph + x.k`. -/
theorem bfvd_mem_FPT_dk :
    BFVD ∈ FPT encBFVD (fun x => graphDegeneracy x.graph + x.k) := by
  obtain ⟨e, hdec⟩ := bfvd_decidableInTimeO_dk
  refine ⟨fun p => 2 ^ (20 * p * (p + 1) ^ 2), e,
    hdec.mono 1 (fun x => ?_) (fun _ => by positivity)⟩
  set p := graphDegeneracy x.graph + x.k
  have hexp : 20 * graphDegeneracy x.graph * (x.k + 1) ^ 2 ≤ 20 * p * (p + 1) ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 20 (by omega))
      (Nat.pow_le_pow_left (by omega) 2)
  have hpow : (2 : ℝ) ^ (20 * graphDegeneracy x.graph * (x.k + 1) ^ 2) ≤
      ((2 ^ (20 * p * (p + 1) ^ 2) : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hexp
  have hmul := mul_le_mul_of_nonneg_right hpow
    (by positivity : (0 : ℝ) ≤ (((encBFVD x).length : ℝ) + 1) ^ e)
  rw [Nat.cast_one, one_mul]
  linarith

end Papers.arxiv_2308_00501
