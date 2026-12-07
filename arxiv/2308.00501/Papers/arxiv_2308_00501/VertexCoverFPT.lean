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
public import Papers.arxiv_2308_00501.VertexCoverCore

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
# Section 2: Proposition 2 (FPT in Vertex Cover Number)

This module proves **Proposition 2 (`main.tex:435–448`)**: plugging the polynomial-time
2-approximation `approxVC G` into `vcStep` / `vcSolve` yields an
$O^*(2^{8\,\mathrm{vc}(G)(\min(k,\,2\mathrm{vc}(G)) + 1)})$-time decider for \textsc{BFVD},
hence $O^*(2^{8\,\mathrm{vc}(G)(k + 1)})$ on all `k : ℕ`, exact
$O^*(2^{16\,\mathrm{vc}(G) \cdot k})$ on `BFVDPosK` (`1 ≤ k`, matching `main.tex:328`), and
fixed-parameter tractability `BFVD ∈ FPT encBFVD (fun x => graphVC x.graph)`.

## Main results

* `Papers.«arxiv-2308.00501».bfvd_decidableInTimeO_vc_sharp`: sharp
  $O^*(2^{8\,\mathrm{vc}(G)(\min(k,\,2\mathrm{vc}(G)) + 1)})$ bound.
* `Papers.«arxiv-2308.00501».bfvd_decidableInTimeO_vc`: Proposition 2 (`main.tex:435–448`),
  extending to `k = 0`.
* `Papers.«arxiv-2308.00501».bfvdPosK_decidableInTimeO_vc`: Proposition 2 (`main.tex:435–448`)
  with exact exponent $16\,\mathrm{vc}(G) \cdot k$ on `BFVDPosK` (`1 ≤ k`).
* `Papers.«arxiv-2308.00501».bfvd_mem_FPT_vc`: `BFVD ∈ FPT encBFVD (fun x => graphVC x.graph)`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-- **Proposition 2 (`main.tex:435–448`), sharp form**: \textsc{BFVD} is decidable in
$O^*(2^{8\,\mathrm{vc}(G)(\min(k,\,2\mathrm{vc}(G)) + 1)})$ time. -/
theorem bfvd_decidableInTimeO_vc_sharp :
    ∃ e : ℕ, DecidableInTimeO BFVD encBFVD
      (fun x => (2 : ℝ) ^ (8 * graphVC x.graph * (min x.k (2 * graphVC x.graph) + 1)) *
        (((encBFVD x).length : ℝ) + 1) ^ e) := by
  let valid (x : BFVDInstance) : Bool := decide (1 ≤ x.i) && decide (x.i ≤ x.j)
  let trivYes (x : BFVDInstance) : Bool := decide ((approxVC x.graph).length ≤ x.k)
  let encSt := encPair (encPair (encPair encGraph (encList encNat))
      (encPair encNat (encPair encNat (encPair encNat encNat))))
    (encPair (encList encNat) (encPair encNat (encPair encBool encBool)))
  let rounds (x : BFVDInstance) : ℕ :=
    if valid x && !trivYes x then
      let m := (approxVC x.graph).length
      (1 + m + 2 ^ m) ^ x.k * 2 ^ m
    else 0
  let initSt (x : BFVDInstance) :
      ((Graph × List ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × ℕ × Bool × Bool) :=
    let X := approxVC x.graph
    let lim := 2 ^ X.length
    let base := 1 + X.length + lim
    let kCap := min X.length x.k
    (((x.graph, X), (x.i, x.j, base, lim)),
      (List.replicate kCap 0, 0, true, valid x && trivYes x))
  let stepSt (st : ((Graph × List ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × ℕ × Bool × Bool)) :=
    (st.1, vcStep st.1.1.1 st.1.1.2 st.1.2.1 st.1.2.2.1 st.1.2.2.2.1 st.1.2.2.2.2 st.2)
  have hGraph : ComputableInPolyTime BFVDInstance.graph encBFVD encGraph := by fun_prop
  have hI : ComputableInPolyTime BFVDInstance.i encBFVD encNat := by fun_prop
  have hJ : ComputableInPolyTime BFVDInstance.j encBFVD encNat := by fun_prop
  have hK : ComputableInPolyTime BFVDInstance.k encBFVD encNat := by fun_prop
  have hvalid : ComputableInPolyTime valid encBFVD encBool :=
    (bool_and.comp ((binary_le.comp ((const (encOut := encNat) 1).prod hI)).prod
      (binary_le.comp (hI.prod hJ)))).of_enc_eq fun _ => rfl
  have hX : ComputableInPolyTime (fun x : BFVDInstance => approxVC x.graph)
      encBFVD (encList encNat) :=
    (computableInPolyTime_approxVC.comp hGraph).of_enc_eq fun _ => rfl
  have hXm_u : ComputableInPolyTime (fun x : BFVDInstance => (approxVC x.graph).length)
      encBFVD encUnary := ((length_list encNat).comp hX).of_enc_eq fun _ => rfl
  have hXm_b : ComputableInPolyTime (fun x : BFVDInstance => (approxVC x.graph).length)
      encBFVD encNat := (unary_to_binary.comp hXm_u).of_enc_eq fun _ => rfl
  have htriv : ComputableInPolyTime trivYes encBFVD encBool :=
    (binary_le.comp (hXm_b.prod hK)).of_enc_eq fun _ => rfl
  have hlim : ComputableInPolyTime (fun x : BFVDInstance => 2 ^ (approxVC x.graph).length)
      encBFVD encNat := (binary_two_pow.comp hXm_u).of_enc_eq fun _ => rfl
  have hbase : ComputableInPolyTime
      (fun x : BFVDInstance => 1 + (approxVC x.graph).length + 2 ^ (approxVC x.graph).length)
      encBFVD encNat :=
    (binary_add.comp ((binary_add.comp ((const (encOut := encNat) 1).prod hXm_b)).prod
      hlim)).of_enc_eq fun _ => rfl
  have hkCap : ComputableInPolyTime (fun x : BFVDInstance => min (approxVC x.graph).length x.k)
      encBFVD encUnary := (binary_min_unary' hXm_u hK).of_enc_eq fun _ => rfl
  have hrounds : ComputableInPolyTime rounds encBFVD encNat := by
    have hpow := binary_pow.comp (hbase.prod hkCap)
    have hprod := binary_mul.comp (hpow.prod hlim)
    refine (ComputableInPolyTime.ite (bool_and.comp (hvalid.prod (bool_not.comp htriv)))
      hprod (const (encOut := encNat) 0)).of_enc_eq fun x => ?_
    dsimp only [Function.comp_apply, rounds, trivYes]
    split_ifs with h
    · have hlt : x.k < (approxVC x.graph).length := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h
        exact h.2
      simp [Nat.min_eq_right hlt.le]
    · rfl
  have hinit : ComputableInPolyTime initSt encBFVD encSt := by
    have hp1 := (hGraph.prod hX).prod (hI.prod (hJ.prod (hbase.prod hlim)))
    have hp2 := (ComputableInPolyTime.replicate hkCap (const (encOut := encNat) 0)).prod
      ((const (encOut := encNat) 0).prod
        ((const (encOut := encBool) true).prod (bool_and.comp (hvalid.prod htriv))))
    exact (hp1.prod hp2).of_enc_eq fun _ => rfl
  have hstep : ComputableInPolyTime stepSt encSt encSt :=
    (fst _ _).prod computableInPolyTime_vcStep
  have hextract : ComputableInPolyTime
      (fun st : ((Graph × List ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List ℕ × ℕ × Bool × Bool) => st.2.2.2.2)
      encSt encBool := (snd encBool encBool).comp ((snd encNat _).comp
        ((snd (encList encNat) _).comp (snd _ _)))
  have hiter_st : ∀ x t,
      (stepSt^[t] (initSt x)).1 = (initSt x).1 ∧
      (stepSt^[t] (initSt x)).2 =
        (vcStep x.graph (approxVC x.graph) x.i x.j
          (1 + (approxVC x.graph).length + 2 ^ (approxVC x.graph).length)
          (2 ^ (approxVC x.graph).length))^[t] (initSt x).2 := by
    intro x t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [stepSt]
      rw [ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  have hstate : ∀ x, ∀ t ≤ rounds x,
      (encSt (stepSt^[t] (initSt x))).length ≤
        32 * ((encBFVD x).length + 1) ^ 2 + 64 := by
    intro x t ht
    obtain ⟨h1, h2⟩ := hiter_st x t
    have hG_le : (encGraph x.graph).length ≤ (encBFVD x).length := by enc_len [encBFVD_apply]
    have hi_le : (encNat x.i).length ≤ (encBFVD x).length := by enc_len [encBFVD_apply]
    have hj_le : (encNat x.j).length ≤ (encBFVD x).length := by enc_len [encBFVD_apply]
    set L := (encBFVD x).length
    set X := approxVC x.graph
    have hX_enc : (encList encNat X).length ≤ L :=
      (length_encList_nodup_subset_vertices_le (nodup_approxVC x.graph)
        (fun _ hv => mem_approxVC_vertices hv)).trans hG_le
    have hXm_le : X.length ≤ L :=
      (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) X).trans hX_enc
    have hlim_len : (encNat (2 ^ X.length)).length ≤ L + 1 := by
      change (2 ^ X.length).bits.length ≤ L + 1
      rw [Nat.size_eq_bits_len, Nat.size_pow]
      omega
    have hbase_len : (encNat (1 + X.length + 2 ^ X.length)).length ≤ L + 3 := by
      change (1 + X.length + 2 ^ X.length).bits.length ≤ L + 3
      rw [Nat.size_eq_bits_len]
      have hle : 1 + X.length + 2 ^ X.length < 2 ^ (X.length + 3) := by
        have h1 : X.length < 2 ^ X.length := Nat.lt_two_pow_self
        have h2p : 2 ^ (X.length + 3) = 8 * 2 ^ X.length := by rw [pow_add]; ring
        have hpos : 1 ≤ 2 ^ X.length := Nat.two_pow_pos _
        omega
      exact (Nat.size_le.mpr hle).trans (by omega)
    have hp1_len : (encPair (encPair encGraph (encList encNat))
        (encPair encNat (encPair encNat (encPair encNat encNat))) (initSt x).1).length ≤
        16 * L + 24 := by
      simp only [initSt, length_encPair]
      change 2 * (2 * (encGraph x.graph).length + 1 + (encList encNat X).length) + 1 +
        (2 * (encNat x.i).length + 1 + (2 * (encNat x.j).length + 1 +
          (2 * (encNat (1 + X.length + 2 ^ X.length)).length + 1 +
            (encNat (2 ^ X.length)).length))) ≤ 16 * L + 24
      omega
    have hdig_lt : ∀ d ∈ (stepSt^[t] (initSt x)).2.1, d < 1 + X.length + 2 ^ X.length := by
      cases t with
      | zero =>
        intro d hd
        simp only [Function.iterate_zero_apply, initSt] at hd
        rw [(List.mem_replicate.mp hd).2]
        have hpos : 1 ≤ 2 ^ X.length := Nat.two_pow_pos _
        omega
      | succ t' =>
        have hcond : (valid x && !trivYes x) = true := by
          by_contra hc
          have h0 : rounds x = 0 := by
            have hcf := Bool.eq_false_iff.mpr hc
            simp only [rounds, hcf, Bool.false_eq_true, ↓reduceIte]
          omega
        have htriv_f : trivYes x = false := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; exact hcond.2
        have hlt_k : x.k < X.length := by
          simp only [trivYes, decide_eq_false_iff_not, not_le] at htriv_f; exact htriv_f
        have hinit2 : (initSt x).2 = (List.replicate x.k 0, 0, true, false) := by
          have hmin : min (approxVC x.graph).length x.k = x.k := Nat.min_eq_right hlt_k.le
          simp [initSt, htriv_f, hmin]
        rw [(hiter_st x (t' + 1)).2, hinit2]
        have hsp := vcStep_spec x.graph X x.i x.j (1 + X.length + 2 ^ X.length)
          (2 ^ X.length) x.k (Nat.two_pow_pos _) (t' + 1)
        rw [hsp.1]
        exact iterate_nextOdometer_lt (by omega) _ fun d hd => by
          rw [(List.mem_replicate.mp hd).2]; omega
    have hdig_len : (stepSt^[t] (initSt x)).2.1.length ≤ X.length := by
      rw [h2, vcStep_iterate_length]
      simp only [initSt, List.length_replicate]
      exact Nat.min_le_left _ _
    have hmask_lt : (stepSt^[t] (initSt x)).2.2.1 < 2 ^ X.length := by
      rw [h2]
      exact vcStep_iterate_mask_lt _ _ _ _ _ _ _ (Nat.two_pow_pos _) _ (Nat.two_pow_pos _)
    have hdig_enc : (encList encNat (stepSt^[t] (initSt x)).2.1).length ≤
        X.length * (2 * (L + 3) + 1) := by
      calc (encList encNat (stepSt^[t] (initSt x)).2.1).length
          ≤ (stepSt^[t] (initSt x)).2.1.length *
              (2 * (encNat (1 + X.length + 2 ^ X.length)).length + 1) :=
            length_encList_odom_le hdig_lt
        _ ≤ X.length * (2 * (L + 3) + 1) :=
            Nat.mul_le_mul hdig_len (by omega)
    have hmask_enc : (encNat (stepSt^[t] (initSt x)).2.2.1).length ≤ L + 1 :=
      (length_encNat_mono hmask_lt.le).trans hlim_len
    have hbool : ∀ b : Bool, (encBool b).length = 1 := fun _ => rfl
    have hst_len : (encSt (stepSt^[t] (initSt x))).length =
        2 * (encPair (encPair encGraph (encList encNat))
          (encPair encNat (encPair encNat (encPair encNat encNat))) (initSt x).1).length + 1 +
        (2 * (encList encNat (stepSt^[t] (initSt x)).2.1).length + 1 +
          (2 * (encNat (stepSt^[t] (initSt x)).2.2.1).length + 1 + (2 * 1 + 1 + 1))) := by
      dsimp only [encSt]
      rw [length_encPair, h1]
      congr 1
      simp only [length_encPair, hbool]
    rw [hst_len]
    have hquad : X.length * (2 * (L + 3) + 1) ≤ 7 * (L + 1) ^ 2 := by nlinarith
    nlinarith
  have hB : PolyBounded (fun x : BFVDInstance => (encBFVD x).length)
      (fun x => 32 * ((encBFVD x).length + 1) ^ 2 + 64) :=
    PolyBounded.of_forall_le 96 2 (fun x => by
      have h1 : 1 ≤ ((encBFVD x).length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      nlinarith)
  have hspec : ∀ x : BFVDInstance,
      x ∈ BFVD ↔ (stepSt^[rounds x] (initSt x)).2.2.2.2 = true := by
    intro x
    rw [mem_BFVD_iff]
    by_cases hval : valid x = true
    · have hval' : 1 ≤ x.i ∧ x.i ≤ x.j := by simpa [valid] using hval
      by_cases htr : trivYes x = true
      · have h0 : rounds x = 0 := by simp [rounds, hval, htr]
        rw [h0, Function.iterate_zero_apply]
        simp only [initSt, hval, htr, Bool.and_self, iff_true]
        have hXk : (approxVC x.graph).length ≤ x.k := by simpa [trivYes] using htr
        refine ⟨hval'.1, hval'.2, ?_⟩
        rw [← vcSolve_eq_true_iff (nodup_approxVC x.graph) (fun _ h => mem_approxVC_vertices h)
          (isVertexCover_approxVC x.graph) hval'.1 hval'.2]
        exact vcSolve_of_le _ _ _ _ _ hXk
      · have htrf := Bool.eq_false_iff.mpr htr
        have hlt_k : x.k < (approxVC x.graph).length := by
          simp only [trivYes, decide_eq_false_iff_not, not_le] at htrf; exact htrf
        have hrounds_eq : rounds x =
            (1 + (approxVC x.graph).length + 2 ^ (approxVC x.graph).length) ^ x.k *
              2 ^ (approxVC x.graph).length := by
          simp [rounds, hval, htrf]
        have hinit2 : (initSt x).2 = (List.replicate x.k 0, 0, true, false) := by
          simp [initSt, htrf, Nat.min_eq_right hlt_k.le]
        rw [(hiter_st x (rounds x)).2, hrounds_eq, hinit2]
        have hsol := vcSolve_eq_true_iff (G := x.graph) (X := approxVC x.graph) (i := x.i)
          (j := x.j) (k := x.k) (nodup_approxVC x.graph) (fun _ h => mem_approxVC_vertices h)
          (isVertexCover_approxVC x.graph) hval'.1 hval'.2
        rw [← vcSolve_of_lt _ _ _ _ _ hlt_k, hsol]
        exact ⟨fun h => h.2.2, fun h => ⟨hval'.1, hval'.2, h⟩⟩
    · have hvalf := Bool.eq_false_iff.mpr hval
      have h0 : rounds x = 0 := by simp [rounds, hvalf]
      rw [h0, Function.iterate_zero_apply]
      simp only [initSt, hvalf, Bool.false_and, Bool.false_eq_true, iff_false]
      intro h
      apply hval
      simp [valid, h.1, h.2.1]
  obtain ⟨e, hdec⟩ := decidableInTimeO_of_iterate_polyStep hrounds hinit hstep hextract _ hB
    hstate hspec
  refine ⟨e, hdec.mono 2 (fun x => ?_) (fun _ => by positivity)⟩
  have hrounds_le :
      rounds x + 1 ≤ 2 * 2 ^ (8 * graphVC x.graph * (min x.k (2 * graphVC x.graph) + 1)) := by
    by_cases hrun : (valid x && !trivYes x) = true
    · set m := (approxVC x.graph).length
      have hlt_k : x.k < m := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', trivYes, decide_eq_false_iff_not,
          not_le] at hrun
        exact hrun.2
      have hm_pos : 1 ≤ m := by omega
      have hvc_le : m ≤ 2 * graphVC x.graph := length_approxVC_le_two_mul_graphVC x.graph
      have hvc_pos : 1 ≤ graphVC x.graph := by omega
      have hmin_eq : min x.k (2 * graphVC x.graph) = x.k := Nat.min_eq_left (by omega)
      have hbase_le : 1 + m + 2 ^ m ≤ 2 ^ (m + 2) := by
        have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
        have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
        have hp : 1 ≤ 2 ^ m := Nat.two_pow_pos m
        omega
      have hr_eq : rounds x = (1 + m + 2 ^ m) ^ x.k * 2 ^ m := by
        simp only [rounds, hrun, ↓reduceIte, m]
      rw [hr_eq, hmin_eq]
      have hpow_le : (1 + m + 2 ^ m) ^ x.k * 2 ^ m ≤ 2 ^ (8 * graphVC x.graph * (x.k + 1)) := by
        calc (1 + m + 2 ^ m) ^ x.k * 2 ^ m
            ≤ (2 ^ (m + 2)) ^ x.k * 2 ^ m :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase_le _)
          _ = 2 ^ ((m + 2) * x.k + m) := by rw [← pow_mul, ← pow_add]
          _ ≤ 2 ^ (8 * graphVC x.graph * (x.k + 1)) := by
              refine Nat.pow_le_pow_right (by omega) ?_
              nlinarith
      have hpos : 1 ≤ 2 ^ (8 * graphVC x.graph * (x.k + 1)) := Nat.two_pow_pos _
      omega
    · have h0 : rounds x = 0 := by
        have hrunf := Bool.eq_false_iff.mpr hrun
        simp only [rounds, hrunf, Bool.false_eq_true, ↓reduceIte]
      rw [h0]
      have hpos : 1 ≤ 2 ^ (8 * graphVC x.graph * (min x.k (2 * graphVC x.graph) + 1)) :=
        Nat.two_pow_pos _
      omega
  have hle_r : ((rounds x : ℝ) + 1) ≤
      2 * (2 : ℝ) ^ (8 * graphVC x.graph * (min x.k (2 * graphVC x.graph) + 1)) := by
    exact_mod_cast hrounds_le
  have hmul := mul_le_mul_of_nonneg_right hle_r
    (by positivity : (0 : ℝ) ≤ (((encBFVD x).length : ℝ) + 1) ^ e)
  rw [Nat.cast_ofNat]
  linarith

/-- **Proposition 2 (`main.tex:435–448`)**: \textsc{BFVD} is decidable in
$O^*(2^{8\,\mathrm{vc}(G)(k + 1)})$ time (and $O^*(2^{16\,\mathrm{vc}(G) \cdot k})$ on `BFVDPosK`
for $k \ge 1$). -/
theorem bfvd_decidableInTimeO_vc :
    ∃ e : ℕ, DecidableInTimeO BFVD encBFVD
      (fun x => (2 : ℝ) ^ (8 * graphVC x.graph * (x.k + 1)) *
        (((encBFVD x).length : ℝ) + 1) ^ e) := by
  obtain ⟨e, hdec⟩ := bfvd_decidableInTimeO_vc_sharp
  refine ⟨e, hdec.mono 1 (fun x => ?_) (fun _ => by positivity)⟩
  have hexp : 8 * graphVC x.graph * (min x.k (2 * graphVC x.graph) + 1) ≤
      8 * graphVC x.graph * (x.k + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.min_le_left _ _) 1)
  have hpow : (2 : ℝ) ^ (8 * graphVC x.graph * (min x.k (2 * graphVC x.graph) + 1)) ≤
      (2 : ℝ) ^ (8 * graphVC x.graph * (x.k + 1)) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hmul := mul_le_mul_of_nonneg_right hpow
    (by positivity : (0 : ℝ) ≤ (((encBFVD x).length : ℝ) + 1) ^ e)
  rw [Nat.cast_one, one_mul]
  linarith

/-- **Proposition 2 (`main.tex:435–448`), positive-`k` form (`main.tex:328`)**: on
`BFVDPosK` (`1 ≤ x.k`), \textsc{BFVD} is decidable in $O^*(2^{16\,\mathrm{vc}(G) \cdot k})$ time
with zero `+ 1` offset in the exponent. -/
theorem bfvdPosK_decidableInTimeO_vc :
    ∃ e : ℕ, DecidableInTimeO BFVDPosK encBFVD
      (fun x => (2 : ℝ) ^ (16 * graphVC x.graph * x.k) *
        (((encBFVD x).length : ℝ) + 1) ^ e) := by
  obtain ⟨e1, hdec1⟩ := bfvd_decidableInTimeO_vc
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
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (16 * graphVC x.graph * x.k) := one_le_pow₀ (by norm_num)
  split_ifs with h
  · have hk : 1 ≤ x.k := by simpa using h
    have hexp : 8 * graphVC x.graph * (x.k + 1) ≤ 16 * graphVC x.graph * x.k := by
      have h1 : x.k + 1 ≤ 2 * x.k := by omega
      calc 8 * graphVC x.graph * (x.k + 1)
          ≤ 8 * graphVC x.graph * (2 * x.k) := Nat.mul_le_mul_left _ h1
        _ = 16 * graphVC x.graph * x.k := by ring
    have hpow : (2 : ℝ) ^ (8 * graphVC x.graph * (x.k + 1)) ≤
        (2 : ℝ) ^ (16 * graphVC x.graph * x.k) := pow_le_pow_right₀ (by norm_num) hexp
    have hmul1 := mul_le_mul hpow he1 (by positivity) (by positivity)
    have hmul2 : (L + 1) ^ e2 ≤ (2 : ℝ) ^ (16 * graphVC x.graph * x.k) * (L + 1) ^ E := by
      nlinarith [he2, hpow1, show (0 : ℝ) ≤ (L + 1) ^ E by positivity]
    rw [Nat.cast_ofNat]; linarith
  · have hmul2 : (L + 1) ^ e2 ≤ (2 : ℝ) ^ (16 * graphVC x.graph * x.k) * (L + 1) ^ E := by
      nlinarith [he2, hpow1, show (0 : ℝ) ≤ (L + 1) ^ E by positivity]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (16 * graphVC x.graph * x.k) * (L + 1) ^ E := by positivity
    rw [Nat.cast_ofNat]; linarith

/-- Corollary of Proposition 2: \textsc{BFVD} is fixed-parameter tractable in the vertex cover
number `graphVC x.graph` alone. -/
theorem bfvd_mem_FPT_vc : BFVD ∈ FPT encBFVD (fun x => graphVC x.graph) := by
  obtain ⟨e, hdec⟩ := bfvd_decidableInTimeO_vc_sharp
  refine ⟨fun vc => 2 ^ (8 * vc * (2 * vc + 1)), e,
    hdec.mono 1 (fun x => ?_) (fun _ => by positivity)⟩
  have hexp : 8 * graphVC x.graph * (min x.k (2 * graphVC x.graph) + 1) ≤
      8 * graphVC x.graph * (2 * graphVC x.graph + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.min_le_right _ _) 1)
  have hpow : (2 : ℝ) ^ (8 * graphVC x.graph * (min x.k (2 * graphVC x.graph) + 1)) ≤
      ((2 ^ (8 * graphVC x.graph * (2 * graphVC x.graph + 1)) : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hexp
  have hmul := mul_le_mul_of_nonneg_right hpow
    (by positivity : (0 : ℝ) ≤ (((encBFVD x).length : ℝ) + 1) ^ e)
  rw [Nat.cast_one, one_mul]
  linarith

end Papers.arxiv_2308_00501
