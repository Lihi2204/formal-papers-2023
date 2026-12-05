module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Computational.SIS.Ajtai
public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import Mathlib.Data.Holor
public import Papers.arxiv_2307_03529.Defs
public import Papers.arxiv_2307_03529.SISHardness
public import Papers.arxiv_2307_03529.SISHardnessVecMat

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.ValMinAbs

/-!
# SIS Collision-Avoidance Lemmas for RPCA and Tensors (Lemmas 4.9 and 4.13)

This module instantiates `sis_no_encoded_collision` to prove the remaining two cryptographic SIS
collision-avoidance lemmas of Feng and Woodruff (`arXiv:2307.03529`):

* `lem_rpca` (Lemma 4.9, `lem:rpca`): no low-rank + sparse collision under the sharp condition
  `r + k√m = o(n / log n)`, together with `lem_rpca_hyp_clarification` documenting why the
  source's weaker hypothesis `k ∈ o((n - r log n)/(√m log n))` permits `r = Θ(n / log n)`.
* `holorFlattenEquiv` and `lem_tensor` (Lemma 4.13, `lem:tensor`): no CP-rank-`k` tensor
  collision for `k(1 + n₁ + ⋯ + n_d) = o(n / log n)`.
-/

public section

namespace Papers.arxiv_2307_03529

open Cslib Cslib.Crypto Cslib.Probability Filter Topology Turing Turing.MultiTapeTM
open scoped BigOperators Matrix NNReal

/-! ### Part 1: Lemma 4.9 (`lem:rpca`) and Hypothesis Clarification -/

section LemmaRPCA

private def decodeRPCA (d k r p pBits idxBits magBits : ℕ) (w : List Bool) : List ℤ :=
  let matW := 2 * d * k * pBits
  let lList := decodeLowRankMat d k p pBits (w.take matW)
  let sList := decodeSparseVec (d * d) r idxBits magBits (w.drop matW)
  (List.range (d * d)).map fun j ↦ lList.getD j 0 + sList.getD j 0

private theorem computableInPolyTime_decodeRPCA :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × List Bool ↦
        decodeRPCA q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair encNat (encPair encUnary (encPair encUnary encUnary)))) encBits)
      (encList encIntBin) := by
  let encA := encPair encUnary (encPair encUnary encUnary)
  let encB := encPair encNat (encPair encUnary (encPair encUnary encUnary))
  let encP := encPair (encPair encA encB) encBits
  have hp := ComputableInPolyTime.id' (encIn := encP)
  have hd := hp.fst'.fst'.fst'
  have hk := hp.fst'.fst'.snd'.fst'
  have hr := hp.fst'.fst'.snd'.snd'
  have hpN := hp.fst'.snd'.fst'
  have hpB := hp.fst'.snd'.snd'.fst'
  have hidxB := hp.fst'.snd'.snd'.snd'.fst'
  have hmagB := hp.fst'.snd'.snd'.snd'.snd'
  have hw := hp.snd'
  have hdd := ComputableInPolyTime.unary_mul.comp (hd.prod hd)
  have hmatW : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × List Bool ↦
        2 * q.1.1.1 * q.1.1.2.1 * q.1.2.2.1) encP encUnary := by
    have h2d := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hd)
    have h2dk := ComputableInPolyTime.unary_mul.comp (h2d.prod hk)
    exact ComputableInPolyTime.unary_mul.comp (h2dk.prod hpB)
  have hlList := computableInPolyTime_decodeLowRankMat.comp
    ((hd.prod (hk.prod (hpN.prod hpB))).prod (ComputableInPolyTime.bitsTakeWithInput hw hmatW))
  have hsList := computableInPolyTime_decodeSparseVec.comp
    ((hdd.prod (hr.prod (hidxB.prod hmagB))).prod (ComputableInPolyTime.bitsDropWithInput hw hmatW))
  have hadd : ComputableInPolyTime
      (fun p : ℕ × List ℤ × List ℤ ↦
        (List.range p.1).map fun j ↦ p.2.1.getD j 0 + p.2.2.getD j 0)
      (encPair encUnary (encPair (encList encIntBin) (encList encIntBin)))
      (encList encIntBin) := by
    have hq := ComputableInPolyTime.id'
      (encIn := encPair encUnary (encPair (encList encIntBin) (encList encIntBin)))
    have hbody : ComputableInPolyTime
        (fun s : (ℕ × List ℤ × List ℤ) × ℕ ↦ s.1.2.1.getD s.2 0 + s.1.2.2.getD s.2 0)
        (encPair (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) encUnary)
        encIntBin := by
      have hs := ComputableInPolyTime.id'
        (encIn := encPair (encPair encUnary (encPair (encList encIntBin) (encList encIntBin)))
          encUnary)
      exact ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.listGetDWithInput hs.fst'.snd'.fst' hs.snd' (0 : ℤ))
        (ComputableInPolyTime.listGetDWithInput hs.fst'.snd'.snd' hs.snd' (0 : ℤ))
    exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hq.fst') hbody
  exact (hadd.comp (hdd.prod (hlList.prod hsList))).of_enc_eq fun _ ↦ rfl

/-- **Lemma 4.9 (`lem:rpca`, sharp hypothesis)**: Under Assumption 2.3 (`ExponentialSISHardness P`),
for `m = d²` and any `o(2^n)`-time adversary generating `X ∈ [-β_in(n), β_in(n)]^{d × d}` given a
uniformly random `A ∈ ℤ_q^{n × m}`, with probability at least `1 - negl(n)` there do not exist
`L, S ∈ [-β_in(n), β_in(n)]^{d × d}` with `rank(L) ≤ k(n)`, `nnz(S) ≤ r(n)`,
`X ≠ L + S (mod q)`, and `A vec(X) = A vec(L + S) (mod q)`, provided
`(r(n) + k(n) · d(n)) · log n = o(n)`. -/
theorem lem_rpca
    (P : SISParams) (hP : IsPolySISParams P) (hSIS : ExponentialSISHardness P)
    (hm_comp : ComputableInPolyTime P.m encUnary encUnary)
    (hq_comp : ComputableInPolyTime P.q encUnary encNat)
    (hβ_comp : ComputableInPolyTime P.β encUnary encNat)
    {d β_in k r : ℕ → ℕ}
    (hm_eq : ∀ n, P.m n = d n * d n)
    (hd_comp : ComputableInPolyTime d encUnary encUnary)
    (hβ_in_poly : PolynomiallyBounded β_in)
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encUnary)
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hr_comp : ComputableInPolyTime r encUnary encUnary)
    (hrkd_o : ∀ c : ℝ, 0 < c →
      ∀ᶠ n in atTop, ((r n + k n * d n : ℕ) : ℝ) * Real.log n ≤ c * (n : ℝ))
    (hnorm_le : ∀ n, 9 * P.m n * (β_in n) ^ 2 ≤ (P.β n) ^ 2)
    (Gen : (n : ℕ) → Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)) →
      ProbComp (Matrix (Fin (d n)) (Fin (d n)) ℤ))
    (hGen_bound : ∀ n A X, X ∈ (ProbComp.eval (Gen n A)).support → MatInEntryBound (β_in n) X)
    {t_adv : ℕ → ℕ} (ht_adv : IsSubexpStep t_adv)
    (hGen_time : ComputesInTimeOn P.encInput encBits (fun x ↦ t_adv x.secParam)
      (fun x ↦ (fun X ↦ SIS.encodeVec (m := P.m x.secParam)
        (fun idx ↦ matToVec X (Fin.cast (hm_eq x.secParam) idx))) <$> Gen x.secParam x.matrix)) :
    Negligible fun n ↦ Game.succProbability (ProbComp.eval do
      let A ← ProbComp.uniform (Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)))
      let X ← Gen n A
      return @decide (∃ L S : Matrix (Fin (d n)) (Fin (d n)) ℤ,
        MatInEntryBound (β_in n) L ∧ MatInEntryBound (β_in n) S ∧
        matRank L ≤ k n ∧ matNnz S ≤ r n ∧
        (Int.cast ∘ fun idx : Fin (P.m n) ↦ matToVec X (Fin.cast (hm_eq n) idx) :
          Fin (P.m n) → ZMod (P.q n)) ≠
          (Int.cast ∘ fun idx : Fin (P.m n) ↦ matToVec (L + S) (Fin.cast (hm_eq n) idx)) ∧
        ajtaiHash A (fun idx ↦ matToVec X (Fin.cast (hm_eq n) idx)) =
          ajtaiHash A (fun idx ↦ matToVec (L + S) (Fin.cast (hm_eq n) idx)))
        (Classical.propDecidable _)) := by
  let pFn : ℕ → ℕ := fun n ↦ nextPrimeAfter (2 * β_in n)
  let pBits : ℕ → ℕ := fun n ↦ Nat.clog 2 (pFn n + 1)
  let idxB : ℕ → ℕ := fun n ↦ Nat.clog 2 (d n * d n + 1)
  let magB : ℕ → ℕ := fun n ↦ Nat.clog 2 (β_in n + 1)
  let width : ℕ → ℕ := fun n ↦ 2 * d n * k n * pBits n + r n * (1 + idxB n + 1 + magB n)
  let decode : P.Input × List Bool → List ℤ := fun q ↦
    decodeRPCA (d q.1.secParam) (k q.1.secParam) (r q.1.secParam)
      (pFn q.1.secParam) (pBits q.1.secParam) (idxB q.1.secParam) (magB q.1.secParam) q.2
  have hpFn_compU : ComputableInPolyTime pFn encUnary encUnary :=
    computableInPolyTime_nextPrimeAfter.comp
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hβ_in_comp))
  have hpFn_compN : ComputableInPolyTime pFn encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hpFn_compU
  have hpBits_comp : ComputableInPolyTime pBits encUnary encUnary :=
    ComputableInPolyTime.binary_clog_two.comp
      (ComputableInPolyTime.binary_add' hpFn_compN (ComputableInPolyTime.const 1))
  have hdd_comp : ComputableInPolyTime (fun n ↦ d n * d n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp (hd_comp.prod hd_comp)
  have hidxB_comp : ComputableInPolyTime idxB encUnary encUnary :=
    ComputableInPolyTime.binary_clog_two.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp (hdd_comp.prod (ComputableInPolyTime.const 1))))
  have hmagB_comp : ComputableInPolyTime magB encUnary encUnary :=
    ComputableInPolyTime.binary_clog_two.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp (hβ_in_comp.prod (ComputableInPolyTime.const 1))))
  have hwidth_comp : ComputableInPolyTime width encUnary encUnary := by
    have h2d := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hd_comp)
    have h2dk := ComputableInPolyTime.unary_mul.comp (h2d.prod hk_comp)
    have hmat := ComputableInPolyTime.unary_mul.comp (h2dk.prod hpBits_comp)
    have ha1 := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.const 1).prod hidxB_comp)
    have ha2 := ComputableInPolyTime.unary_add.comp (ha1.prod (ComputableInPolyTime.const 1))
    have hslot := ComputableInPolyTime.unary_add.comp (ha2.prod hmagB_comp)
    have hsp := ComputableInPolyTime.unary_mul.comp (hr_comp.prod hslot)
    exact ComputableInPolyTime.unary_add.comp (hmat.prod hsp)
  have hpFn_poly : PolynomiallyBounded pFn := by
    have h4 : PolynomiallyBounded (fun n ↦ 4 * β_in n + 2) :=
      ((PolynomiallyBounded.const 4).mul hβ_in_poly).add (.const 2)
    rcases h4 with ⟨e, he⟩
    refine ⟨e, he.mono fun n hn ↦ ?_⟩
    have hspec := (nextPrimeAfter_spec (2 * β_in n)).2.2
    dsimp only [pFn] at hn ⊢
    omega
  have hdd_poly : PolynomiallyBounded (fun n ↦ d n * d n) := by
    rcases hP.m_poly with ⟨e, he⟩
    exact ⟨e, he.mono fun n hn ↦ by dsimp only at hn ⊢; rw [← hm_eq n]; exact hn⟩
  have hwidth_o : IsLittleOOf width id := by
    have hg : PolynomiallyBounded (fun n ↦ pFn n + d n * d n + β_in n) :=
      (hpFn_poly.add hdd_poly).add hβ_in_poly
    have h := isLittleOOf_id_of_clog_poly 2 0 hrkd_o hg (.const 1)
    refine isLittleOOf_mono (Eventually.of_forall fun n ↦ ?_) h
    dsimp only [width, pBits, idxB, magB]
    have h1 : Nat.clog 2 (pFn n + 1) ≤ Nat.clog 2 (pFn n + d n * d n + β_in n + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have h2 : Nat.clog 2 (d n * d n + 1) ≤ Nat.clog 2 (pFn n + d n * d n + β_in n + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have h3 : Nat.clog 2 (β_in n + 1) ≤ Nat.clog 2 (pFn n + d n * d n + β_in n + 1) :=
      Nat.clog_mono_right 2 (by omega)
    set C := Nat.clog 2 (pFn n + d n * d n + β_in n + 1)
    have hstep1 : 2 * d n * k n * Nat.clog 2 (pFn n + 1) ≤ k n * d n * (2 * C + 2) := by
      have : 2 * d n * k n * Nat.clog 2 (pFn n + 1) = k n * d n * (2 * Nat.clog 2 (pFn n + 1)) := by
        ring
      rw [this]
      exact Nat.mul_le_mul_left _ (by omega)
    have hstep2 : r n * (1 + Nat.clog 2 (d n * d n + 1) + 1 + Nat.clog 2 (β_in n + 1)) ≤
        r n * (2 * C + 2) := Nat.mul_le_mul_left _ (by omega)
    calc 2 * d n * k n * Nat.clog 2 (pFn n + 1) +
          r n * (1 + Nat.clog 2 (d n * d n + 1) + 1 + Nat.clog 2 (β_in n + 1))
        ≤ k n * d n * (2 * C + 2) + r n * (2 * C + 2) := Nat.add_le_add hstep1 hstep2
      _ = (r n + k n * d n) * (2 * C + 0 * Nat.clog 2 (1 + 1) + 2) := by ring
  have hdec_comp : ComputableInPolyTime decode (encPair P.encInput (encList encBool))
      (encList encIntBin) := by
    have hp := ComputableInPolyTime.id' (encIn := encPair P.encInput (encList encBool))
    have hsec := SISParams.computableInPolyTime_secParam.comp hp.fst'
    have hA := (hd_comp.comp hsec).prod ((hk_comp.comp hsec).prod (hr_comp.comp hsec))
    have hB := (hpFn_compN.comp hsec).prod
      ((hpBits_comp.comp hsec).prod ((hidxB_comp.comp hsec).prod (hmagB_comp.comp hsec)))
    have hbits := ComputableInPolyTime.listToBits.comp hp.snd'
    exact (computableInPolyTime_decodeRPCA.comp ((hA.prod hB).prod hbits)).of_enc_eq fun _ ↦ rfl
  let GenVec : (n : ℕ) → Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)) →
      ProbComp (Fin (P.m n) → ℤ) := fun n A ↦
    (fun X idx ↦ matToVec X (Fin.cast (hm_eq n) idx)) <$> Gen n A
  let Cand : (n : ℕ) → Set (Fin (P.m n) → ℤ) := fun n ↦
    { y | ∃ L S : Matrix (Fin (d n)) (Fin (d n)) ℤ,
      MatInEntryBound (β_in n) L ∧ MatInEntryBound (β_in n) S ∧
      matRank L ≤ k n ∧ matNnz S ≤ r n ∧
      y = fun idx ↦ matToVec (L + S) (Fin.cast (hm_eq n) idx) }
  have hGenVec_bound : ∀ n A x, x ∈ (ProbComp.eval (GenVec n A)).support →
      InEntryBound (β_in n) x := by
    intro n A x hx
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨X, hX, rfl⟩
    intro idx
    exact (matInEntryBound_iff_matToVec.mp (hGen_bound n A X hX)) (Fin.cast (hm_eq n) idx)
  have hGenVec_time : ComputesInTimeOn P.encInput encBits (fun x ↦ t_adv x.secParam)
      (fun x ↦ SIS.encodeVec <$> GenVec x.secParam x.matrix) := by
    simpa only [GenVec, Functor.map_map] using hGen_time
  have hmain := sis_no_encoded_collision P hP hSIS hm_comp hq_comp hβ_comp hβ_in_poly
    GenVec hGenVec_bound ht_adv hGenVec_time Cand width hwidth_comp hwidth_o decode hdec_comp
    (fun n _ y ⟨L, S, hLb, hSb, hLr, hSr, hy_eq⟩ ↦ by
      obtain ⟨wL, hwL_len, hwL_dec⟩ := exists_encode_lowRankMat L hLb hLr
      change wL.length = 2 * d n * k n * pBits n at hwL_len
      have hSv_b : InEntryBound (β_in n) (matToVec S) := matInEntryBound_iff_matToVec.mp hSb
      have hSv_s : IsKSparse (r n) (matToVec S) :=
        isKSparse_iff.mpr (by rwa [← matNnz_eq_vecL0_matToVec])
      obtain ⟨wS, hwS_len, hwS_dec⟩ := exists_encode_sparseVec (matToVec S) hSv_b hSv_s
      change wS.length = r n * (1 + idxB n + 1 + magB n) at hwS_len
      refine ⟨wL ++ wS, by simp [width, hwL_len, hwS_len], fun j ↦ ?_⟩
      have htake : (wL ++ wS).take (2 * d n * k n * pBits n) = wL := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdrop : (wL ++ wS).drop (2 * d n * k n * pBits n) = wS := by
        rw [List.drop_append,
          List.drop_eq_nil_of_le (by omega : wL.length ≤ 2 * d n * k n * pBits n),
          List.nil_append, show 2 * d n * k n * pBits n - wL.length = 0 by omega, List.drop_zero]
      have hjdd : j.val < d n * d n := by rw [← hm_eq n]; exact j.isLt
      simp only [decode, decodeRPCA, htake, hdrop, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hjdd, Option.map_some, Option.getD_some]
      rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
      have hL := hwL_dec (Fin.cast (hm_eq n) j)
      have hS := hwS_dec (Fin.cast (hm_eq n) j)
      simp only [Fin.val_cast] at hL hS
      dsimp only [pFn, pBits, idxB, magB]
      rw [hL, hS, hy_eq]
      dsimp only
      rw [matToVec_add, Pi.add_apply])
    (fun n x y hxb ⟨L, S, hLb, hSb, _, _, hy_eq⟩ ↦ by
      have hterm : ∀ j : Fin (P.m n), (x j - y j) ^ 2 ≤ (3 * (β_in n : ℤ)) ^ 2 := by
        intro j
        have hx1 := hxb j
        have hL1 := (matInEntryBound_iff_matToVec.mp hLb) (Fin.cast (hm_eq n) j)
        have hS1 := (matInEntryBound_iff_matToVec.mp hSb) (Fin.cast (hm_eq n) j)
        have hyj : y j = matToVec L (Fin.cast (hm_eq n) j) + matToVec S (Fin.cast (hm_eq n) j) := by
          rw [hy_eq]
          dsimp only
          rw [matToVec_add, Pi.add_apply]
        have habs : |x j - y j| ≤ 3 * (β_in n : ℤ) := by
          rw [hyj]
          have h1 : |x j - (matToVec L (Fin.cast (hm_eq n) j) +
                matToVec S (Fin.cast (hm_eq n) j))| ≤
              |x j| + |matToVec L (Fin.cast (hm_eq n) j) + matToVec S (Fin.cast (hm_eq n) j)| :=
            abs_sub _ _
          have h2 : |matToVec L (Fin.cast (hm_eq n) j) + matToVec S (Fin.cast (hm_eq n) j)| ≤
              |matToVec L (Fin.cast (hm_eq n) j)| + |matToVec S (Fin.cast (hm_eq n) j)| :=
            abs_add_le _ _
          linarith
        nlinarith [sq_abs (x j - y j), abs_nonneg (x j - y j)]
      calc ∑ j : Fin (P.m n), (x j - y j) ^ 2
          ≤ ∑ _j : Fin (P.m n), (3 * (β_in n : ℤ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (P.m n : ℤ) * (9 * (β_in n : ℤ) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ = ((9 * P.m n * (β_in n) ^ 2 : ℕ) : ℤ) := by push_cast; ring
        _ ≤ ((P.β n ^ 2 : ℕ) : ℤ) := by exact_mod_cast hnorm_le n
        _ = (P.β n : ℤ) ^ 2 := by push_cast; rfl)
  refine negligible_of_le hmain fun n ↦ ?_
  refine le_of_eq (congrArg (fun p ↦ Game.succProbability (ProbComp.eval p)) ?_)
  simp only [GenVec, bind_map_left]
  congr 1
  funext A
  congr 1
  funext X
  congr 1
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro ⟨L, S, hLb, hSb, hLr, hSr, hne, hhash⟩
    exact ⟨fun idx ↦ matToVec (L + S) (Fin.cast (hm_eq n) idx),
      ⟨L, S, hLb, hSb, hLr, hSr, rfl⟩, hne, hhash⟩
  · rintro ⟨_, ⟨L, S, hLb, hSb, hLr, hSr, rfl⟩, hne, hhash⟩
    exact ⟨L, S, hLb, hSb, hLr, hSr, hne, hhash⟩

/-- Formalization Note witness for Lemma 4.9 (`main.tex:843`): the source condition
`k ∈ o((n - r log n)/(√m log n))` allows `r = Θ(n / log n)` (with `k = 0`), where the sparse
enumeration count `(2β + 1)^r` already exceeds `2^n` whenever `2β + 1 ≥ n^4`, explaining why
the sharp hypothesis `r + k√m ∈ o(n / log n)` is required. -/
theorem lem_rpca_hyp_clarification :
    ∃ (r k d β : ℕ → ℕ),
      (∀ n ≥ 4, 2 * (r n : ℝ) * Real.log n ≤ (n : ℝ)) ∧
      (∀ c : ℝ, 0 < c → ∀ᶠ n in atTop,
        (k n : ℝ) * ((d n : ℝ) * Real.log n) ≤ c * ((n : ℝ) - (r n : ℝ) * Real.log n)) ∧
      (∀ᶠ n in atTop, (2 : ℝ) ^ n < ((2 * β n + 1 : ℕ) : ℝ) ^ (r n)) := by
  refine ⟨fun n ↦ n / (3 * (Nat.clog 2 (n + 2) + 1)), fun _ ↦ 0, fun n ↦ n, fun n ↦ n ^ 4,
    ?_, ?_, ?_⟩
  · intro n hn
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 2) := by
      exact_mod_cast (show n ≤ 2 ^ Nat.clog 2 (n + 2) by
        have := Nat.le_pow_clog one_lt_two (n + 2)
        omega)
    have hlog_le : Real.log n ≤ (Nat.clog 2 (n + 2) : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log (by positivity) hn2
      rwa [Real.log_pow] at h1
    have hlog2_lt : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hlog_le_clog : Real.log n ≤ (Nat.clog 2 (n + 2) : ℝ) + 1 := by
      have h1 : (Nat.clog 2 (n + 2) : ℝ) * Real.log 2 ≤ (Nat.clog 2 (n + 2) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2_lt (Nat.cast_nonneg _)
      linarith
    have hr_le : ((n / (3 * (Nat.clog 2 (n + 2) + 1)) : ℕ) : ℝ) *
        (3 * ((Nat.clog 2 (n + 2) : ℝ) + 1)) ≤ (n : ℝ) := by
      have hnat := Nat.div_mul_le_self n (3 * (Nat.clog 2 (n + 2) + 1))
      have hcast : ((n / (3 * (Nat.clog 2 (n + 2) + 1)) *
          (3 * (Nat.clog 2 (n + 2) + 1)) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hrnn : (0 : ℝ) ≤ ((n / (3 * (Nat.clog 2 (n + 2) + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlogn : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    nlinarith
  · intro c hc
    filter_upwards [eventually_ge_atTop 4] with n hn
    simp only [Nat.cast_zero, zero_mul]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 2) := by
      exact_mod_cast (show n ≤ 2 ^ Nat.clog 2 (n + 2) by
        have := Nat.le_pow_clog one_lt_two (n + 2)
        omega)
    have hlog_le : Real.log n ≤ (Nat.clog 2 (n + 2) : ℝ) + 1 := by
      have h1 := Real.log_le_log (by positivity) hn2
      rw [Real.log_pow] at h1
      have hlog2_lt : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have h2 : (Nat.clog 2 (n + 2) : ℝ) * Real.log 2 ≤ (Nat.clog 2 (n + 2) : ℝ) := by nlinarith
      linarith
    have hr_le : ((n / (3 * (Nat.clog 2 (n + 2) + 1)) : ℕ) : ℝ) *
        (3 * ((Nat.clog 2 (n + 2) : ℝ) + 1)) ≤ (n : ℝ) := by
      have hnat := Nat.div_mul_le_self n (3 * (Nat.clog 2 (n + 2) + 1))
      have hcast : ((n / (3 * (Nat.clog 2 (n + 2) + 1)) *
          (3 * (Nat.clog 2 (n + 2) + 1)) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hrnn : (0 : ℝ) ≤ ((n / (3 * (Nat.clog 2 (n + 2) + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsub : (0 : ℝ) ≤
        (n : ℝ) - ((n / (3 * (Nat.clog 2 (n + 2) + 1)) : ℕ) : ℝ) * Real.log n := by
      nlinarith
    exact mul_nonneg hc.le hsub
  · filter_upwards [eventually_ge_atTop (2 ^ 35)] with n hn
    set L := Nat.clog 2 (n + 2)
    have hL_ge : 35 ≤ L := by
      have : 2 ^ 34 < n + 2 := by omega
      have := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr this
      omega
    have hlt : 2 ^ (L - 1) < n + 2 := by
      by_contra hle
      push Not at hle
      have := (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
      omega
    have hbase : 2 ^ (4 * (L - 1)) < 2 * n ^ 4 + 1 := by
      have hpow : (2 ^ (L - 1)) ^ 4 < (n + 2) ^ 4 := Nat.pow_lt_pow_left hlt (by decide)
      have hmul : 2 ^ (4 * (L - 1)) = (2 ^ (L - 1)) ^ 4 := by
        rw [Nat.mul_comm, pow_mul]
      have hpoly : (n + 2) ^ 4 ≤ 2 * n ^ 4 + 1 := by
        have hexp : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
        have h1 : 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 ≤ n ^ 4 := by
          have : 1000 * n ^ 3 ≤ n ^ 4 := by
            rw [show n ^ 4 = n * n ^ 3 by ring]
            exact Nat.mul_le_mul_right _ (by omega)
          have : 24 * n ^ 2 ≤ 24 * n ^ 3 := Nat.mul_le_mul_left 24 (by nlinarith)
          have : 32 * n ≤ 32 * n ^ 3 := Nat.mul_le_mul_left 32 (by nlinarith)
          have : 16 ≤ n ^ 3 := by nlinarith
          omega
        omega
      omega
    have h2k : ∀ k : ℕ, 10 ≤ k → 16 * (k + 1) ≤ 2 ^ (k - 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le (show 10 ≤ m + 1 from hk) with h10 | hgt
        · have : m = 9 := by omega
          subst this; decide
        · have hm10 : 10 ≤ m := by omega
          have ihm := ih hm10
          have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [hsub, pow_succ]
          omega
    have hL_le : 16 * (L + 1) ≤ n + 1 := by
      have := h2k L (by omega)
      omega
    have hdiv : n < 4 * (L - 1) * (n / (3 * (L + 1))) := by
      set q := n / (3 * (L + 1))
      have hrem : n < 3 * (L + 1) * (q + 1) := by
        have hdm : 3 * (L + 1) * q + n % (3 * (L + 1)) = n := Nat.div_add_mod n (3 * (L + 1))
        have hmod := Nat.mod_lt n (show 0 < 3 * (L + 1) by omega)
        have hmul : 3 * (L + 1) * (q + 1) = 3 * (L + 1) * q + 3 * (L + 1) := by ring
        omega
      have h1 : 12 * (L + 1) ≤ n := by omega
      have hq_ge : 4 ≤ q := Nat.le_div_iff_mul_le (show 0 < 3 * (L + 1) by omega) |>.mpr (by omega)
      have hdiff : 3 * (L + 1) * (q + 1) ≤ 4 * (L - 1) * q := by
        have hstep1 : 3 * (L + 1) ≤ 4 * (L - 7) := by omega
        have hstep2 : 4 * (L - 7) ≤ (L - 7) * q := by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_left (L - 7) hq_ge
        have hrel : 4 * (L - 1) = 3 * (L + 1) + (L - 7) := by omega
        rw [hrel]
        nlinarith
      omega
    have hnat : 2 ^ n < (2 * n ^ 4 + 1) ^ (n / (3 * (L + 1))) := by
      have h1 : 2 ^ n < 2 ^ (4 * (L - 1) * (n / (3 * (L + 1)))) :=
        Nat.pow_lt_pow_right one_lt_two hdiv
      have h2 : 2 ^ (4 * (L - 1) * (n / (3 * (L + 1)))) =
          (2 ^ (4 * (L - 1))) ^ (n / (3 * (L + 1))) := by rw [pow_mul]
      have h3 : (2 ^ (4 * (L - 1))) ^ (n / (3 * (L + 1))) ≤
          (2 * n ^ 4 + 1) ^ (n / (3 * (L + 1))) := Nat.pow_le_pow_left hbase.le _
      omega
    exact_mod_cast hnat

end LemmaRPCA

/-! ### Part 2: Lemma 4.13 (`lem:tensor`) — Low CP-Rank Tensor Collision Avoidance -/

section LemmaTensor

/-- Row-major mixed-radix flattening of a multi-index list against dimension list `ds`. -/
@[expose] def flattenIdx : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _ :: ds, [] => flattenIdx ds []
  | _ :: ds, i :: is => i * ds.prod + flattenIdx ds is

/-- One right-to-left mixed-radix division/remainder step for `unflattenIdx`. -/
@[expose] def unflattenStep (acc : ℕ × List ℕ) (d : ℕ) : ℕ × List ℕ :=
  (acc.1 / d, (acc.1 % d) :: acc.2)

/-- Row-major mixed-radix unflattening of a flat index against dimension list `ds`. -/
@[expose] def unflattenIdx (ds : List ℕ) (flat : ℕ) : List ℕ :=
  (ds.reverse.foldl unflattenStep (flat, [])).2

private theorem flattenIdx_lt : ∀ {ds is : List ℕ}, List.Forall₂ (· < ·) is ds →
    flattenIdx ds is < ds.prod
  | [], [], _ => by simp [flattenIdx]
  | d :: ds, i :: is, List.Forall₂.cons hi his => by
    have ih := flattenIdx_lt his
    simp only [flattenIdx, List.prod_cons]
    have : (i + 1) * ds.prod ≤ d * ds.prod := Nat.mul_le_mul_right _ hi
    nlinarith

private theorem prod_pos_div_mod_lt {a : ℕ} {bs : List ℕ} {r : ℕ} (hr : r < (a :: bs).prod) :
    0 < a ∧ 0 < bs.prod ∧ r / bs.prod < a ∧ r % bs.prod < bs.prod := by
  simp only [List.prod_cons] at hr
  have hbs_pos : 0 < bs.prod := by
    by_contra h0
    have : bs.prod = 0 := by omega
    rw [this, Nat.mul_zero] at hr
    omega
  have ha_pos : 0 < a := by
    by_contra h0
    have : a = 0 := by omega
    rw [this, Nat.zero_mul] at hr
    omega
  exact ⟨ha_pos, hbs_pos, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt r hbs_pos⟩

private theorem unflattenStep_foldl_eq :
    ∀ (ds : List ℕ) (q r : ℕ) (acc : List ℕ), r < ds.prod →
      ds.reverse.foldl unflattenStep (q * ds.prod + r, acc) = (q, unflattenIdx ds r ++ acc)
  | [], q, r, acc, hr => by
    simp only [List.prod_nil, Nat.mul_one] at hr ⊢
    have hr0 : r = 0 := by omega
    subst hr0
    simp [unflattenIdx]
  | a :: bs, q, r, acc, hr => by
    obtain ⟨ha_pos, _, hdiv_lt, hmod_lt⟩ := prod_pos_div_mod_lt hr
    have hsplit : q * (a * bs.prod) + r = (q * a + r / bs.prod) * bs.prod + r % bs.prod := by
      have hdm := Nat.div_add_mod r bs.prod
      have : r / bs.prod * bs.prod + r % bs.prod = r := by rw [Nat.mul_comm]; exact hdm
      nlinarith
    have hdiv_eq : (q * a + r / bs.prod) / a = q := by
      rw [Nat.mul_comm q a, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt hdiv_lt, Nat.add_zero]
    have hmod_eq : (q * a + r / bs.prod) % a = r / bs.prod := by
      rw [Nat.mul_comm q a, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv_lt]
    have hunf_self : unflattenIdx (a :: bs) r = (r / bs.prod) :: unflattenIdx bs (r % bs.prod) := by
      unfold unflattenIdx
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hinner : bs.reverse.foldl unflattenStep (r, []) =
          (r / bs.prod, unflattenIdx bs (r % bs.prod) ++ []) := by
        have hr0 : (r / bs.prod) * bs.prod + r % bs.prod = r := by
          have hdm := Nat.div_add_mod r bs.prod
          nlinarith
        have hstep := unflattenStep_foldl_eq bs (r / bs.prod) (r % bs.prod) [] hmod_lt
        rwa [hr0] at hstep
      rw [hinner]
      dsimp only [unflattenStep]
      simp only [List.append_nil, Nat.mod_eq_of_lt hdiv_lt]
      rfl
    rw [List.prod_cons, hsplit, List.reverse_cons, List.foldl_append,
      unflattenStep_foldl_eq bs (q * a + r / bs.prod) (r % bs.prod) acc hmod_lt,
      List.foldl_cons, List.foldl_nil]
    dsimp only [unflattenStep]
    rw [hdiv_eq, hmod_eq, hunf_self, List.cons_append]

private theorem unflattenIdx_cons (a : ℕ) (bs : List ℕ) (r : ℕ) (hr : r < (a :: bs).prod) :
    unflattenIdx (a :: bs) r = (r / bs.prod) :: unflattenIdx bs (r % bs.prod) := by
  obtain ⟨_, _, hdiv_lt, hmod_lt⟩ := prod_pos_div_mod_lt hr
  unfold unflattenIdx
  rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hinner : bs.reverse.foldl unflattenStep (r, []) =
      (r / bs.prod, unflattenIdx bs (r % bs.prod) ++ []) := by
    have hr0 : (r / bs.prod) * bs.prod + r % bs.prod = r := by
      have hdm := Nat.div_add_mod r bs.prod
      nlinarith
    have hstep := unflattenStep_foldl_eq bs (r / bs.prod) (r % bs.prod) [] hmod_lt
    rwa [hr0] at hstep
  rw [hinner]
  dsimp only [unflattenStep]
  simp only [List.append_nil, Nat.mod_eq_of_lt hdiv_lt]
  rfl

private theorem unflattenIdx_forall₂ : ∀ (ds : List ℕ) (r : ℕ), r < ds.prod →
    List.Forall₂ (· < ·) (unflattenIdx ds r) ds
  | [], r, _ => by simp [unflattenIdx]
  | a :: bs, r, hr => by
    have hunf := unflattenIdx_cons a bs r hr
    obtain ⟨_, _, hdiv_lt, hmod_lt⟩ := prod_pos_div_mod_lt hr
    rw [hunf]
    exact List.Forall₂.cons hdiv_lt (unflattenIdx_forall₂ bs (r % bs.prod) hmod_lt)

private theorem unflattenIdx_flattenIdx : ∀ {ds is : List ℕ}, List.Forall₂ (· < ·) is ds →
    unflattenIdx ds (flattenIdx ds is) = is
  | [], [], _ => rfl
  | a :: bs, i :: is, List.Forall₂.cons hi his => by
    have hflt := flattenIdx_lt his
    have hstep := unflattenStep_foldl_eq bs i (flattenIdx bs is) [] hflt
    unfold unflattenIdx
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      show flattenIdx (a :: bs) (i :: is) = i * bs.prod + flattenIdx bs is from rfl,
      hstep]
    dsimp only [unflattenStep]
    simp only [List.append_nil, Nat.mod_eq_of_lt hi, unflattenIdx_flattenIdx his]

private theorem flattenIdx_unflattenIdx : ∀ (ds : List ℕ) (r : ℕ), r < ds.prod →
    flattenIdx ds (unflattenIdx ds r) = r
  | [], r, hr => by
    simp only [List.prod_nil] at hr
    simp only [flattenIdx]
    omega
  | a :: bs, r, hr => by
    have hunf := unflattenIdx_cons a bs r hr
    obtain ⟨_, _, _, hmod_lt⟩ := prod_pos_div_mod_lt hr
    rw [hunf, flattenIdx, flattenIdx_unflattenIdx bs (r % bs.prod) hmod_lt]
    have := Nat.div_add_mod r bs.prod
    nlinarith

/-- Explicit row-major equivalence `HolorIndex ds ≃ Fin ds.prod` between tensor multi-indices and
linearized vector coordinates. -/
def holorFlattenEquiv (ds : List ℕ) : HolorIndex ds ≃ Fin ds.prod where
  toFun idx := ⟨flattenIdx ds idx.1, flattenIdx_lt idx.2⟩
  invFun flat := ⟨unflattenIdx ds flat.val, unflattenIdx_forall₂ ds flat.val flat.isLt⟩
  left_inv idx := Subtype.ext (unflattenIdx_flattenIdx idx.2)
  right_inv flat := Fin.ext (flattenIdx_unflattenIdx ds flat.val flat.isLt)

theorem holorFlattenEquiv_symm_val (ds : List ℕ) (flat : Fin ds.prod) :
    ((holorFlattenEquiv ds).symm flat).1 = unflattenIdx ds flat.val := by
  unfold holorFlattenEquiv
  rfl

/-- Vectorization of a tensor `X : Holor R ds` into `Fin ds.prod → R`. -/
@[expose] def holorToVec {R : Type*} {ds : List ℕ} (X : Holor R ds) : Fin ds.prod → R :=
  fun flat ↦ X ((holorFlattenEquiv ds).symm flat)

theorem holorToVec_apply {R : Type*} {ds : List ℕ} (X : Holor R ds) (flat : Fin ds.prod) :
    holorToVec X flat = X ((holorFlattenEquiv ds).symm flat) := rfl

theorem holorToVec_injective {R : Type*} {ds : List ℕ} :
    Function.Injective (holorToVec (R := R) (ds := ds)) := fun X Y h ↦ by
  funext idx
  have h1 := congrFun h (holorFlattenEquiv ds idx)
  simpa only [holorToVec_apply, Equiv.symm_apply_apply] using h1

private def prefixSums : List ℕ → List ℕ
  | [] => []
  | d :: ds => 0 :: (prefixSums ds).map (· + d)

private theorem length_prefixSums (ds : List ℕ) : (prefixSums ds).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [prefixSums, ih]

private theorem getElem_prefixSums (ds : List ℕ) (r : ℕ) (hr : r < ds.length) :
    (prefixSums ds)[r]'(by rw [length_prefixSums]; exact hr) = (ds.take r).sum := by
  induction ds generalizing r with
  | nil => simp at hr
  | cons d ds ih =>
    rcases r with _ | r
    · simp [prefixSums]
    · simp only [prefixSums, List.getElem_cons_succ, List.getElem_map, List.take_succ_cons,
        List.sum_cons]
      rw [ih r (by simpa using hr)]
      omega

private theorem exists_rank1Factors {R : Type} [CommMonoid R] :
    ∀ {ds : List ℕ} {x : Holor R ds}, Holor.CPRankMax1 x →
      ∃ (sc : R) (vecs : List (List R)),
        vecs.length = ds.length ∧
        (∀ r (hr : r < ds.length), (vecs.getD r []).length = ds[r]) ∧
        ∀ idx : HolorIndex ds,
          x idx = sc * ((List.range ds.length).map fun r ↦
            (vecs.getD r []).getD (idx.1.getD r 0) 1).prod := by
  intro ds x hx
  induction hx with
  | nil x =>
    refine ⟨x ⟨[], List.Forall₂.nil⟩, [], rfl, by simp, fun idx ↦ ?_⟩
    have hnil : idx.1 = [] := List.forall₂_nil_right_iff.mp idx.2
    have hidx : idx = ⟨[], List.Forall₂.nil⟩ := Subtype.ext hnil
    subst hidx
    simp
  | @cons d ds u y hy ih =>
    obtain ⟨sc, rest, hlen, hsh, heval⟩ := ih
    let head : List R := List.ofFn fun i : Fin d ↦
      u ⟨[i.val], List.Forall₂.cons i.isLt List.Forall₂.nil⟩
    refine ⟨sc, head :: rest, by simp [hlen], ?_, ?_⟩
    · intro r hr
      rcases r with _ | r
      · simp [head]
      · simp only [List.getD_cons_succ]
        exact hsh r (by simpa using hr)
    · intro idx
      rcases idx with ⟨is, his⟩
      cases his with
      | cons hi his' =>
        rename_i i is'
        have hih := heval ⟨is', his'⟩
        have htake : HolorIndex.take (ds₁ := [d]) (ds₂ := ds)
            ⟨i :: is', List.Forall₂.cons hi his'⟩ =
            ⟨[i], List.Forall₂.cons hi List.Forall₂.nil⟩ :=
          Subtype.ext (by simp [HolorIndex.take])
        have hdrop : HolorIndex.drop (ds₁ := [d]) (ds₂ := ds)
            ⟨i :: is', List.Forall₂.cons hi his'⟩ = ⟨is', his'⟩ :=
          Subtype.ext (by simp [HolorIndex.drop])
        have hmul : (Holor.mul u y) ⟨i :: is', List.Forall₂.cons hi his'⟩ =
            u ⟨[i], List.Forall₂.cons hi List.Forall₂.nil⟩ * y ⟨is', his'⟩ := by
          unfold Holor.mul
          rw [htake, hdrop]
        rw [hmul, hih]
        rw [List.length_append, List.length_singleton, Nat.add_comm 1, List.range_succ_eq_map,
          List.map_cons, List.prod_cons, List.map_map]
        have h0 : ((head :: rest).getD 0 []).getD ((i :: is').getD 0 0) 1 =
            u ⟨[i], List.Forall₂.cons hi List.Forall₂.nil⟩ := by
          simp [head, List.getD_eq_getElem?_getD, hi]
        rw [h0]
        have htail : ((List.range ds.length).map
            ((fun r ↦ ((head :: rest).getD r []).getD ((i :: is').getD r 0) 1) ∘
              fun k ↦ k + 1)) =
            ((List.range ds.length).map fun r ↦ (rest.getD r []).getD (is'.getD r 0) 1) := by
          refine List.map_congr_left fun r _ ↦ ?_
          simp
        rw [htail]
        ac_rfl

private theorem cprankMax_exists_factors {R : Type} [CommSemiring R] {ds : List ℕ} {k : ℕ}
    {Y : Holor R ds} (hY : Holor.CPRankMax k Y) :
    ∃ terms : List (R × List (List R)),
      terms.length = k ∧
      (∀ t ∈ terms, t.2.length = ds.length ∧
        ∀ r (hr : r < ds.length), (t.2.getD r []).length = ds[r]) ∧
      ∀ idx : HolorIndex ds,
        Y idx = (terms.map fun t ↦
          t.1 * ((List.range ds.length).map fun r ↦
            (t.2.getD r []).getD (idx.1.getD r 0) 1).prod).sum := by
  induction hY with
  | zero =>
    exact ⟨[], rfl, by simp, fun _ ↦ rfl⟩
  | succ n x y hx hy ih =>
    obtain ⟨sc, vecs, hlen_v, hsh_v, heval_v⟩ := exists_rank1Factors hx
    obtain ⟨terms, hlen, hshape, heval⟩ := ih
    refine ⟨(sc, vecs) :: terms, by simp [hlen], ?_, fun idx ↦ ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hlen_v, hsh_v⟩
      · exact hshape t ht
    · simp only [List.map_cons, List.sum_cons, ← heval_v idx, ← heval idx]
      rfl

private def modProdList (q : ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun acc v ↦ if q = 0 then 0 else (acc * v) % q) (if q = 0 then 0 else 1 % q)

private theorem modProdList_eq (q : ℕ) [NeZero q] (l : List ℕ) :
    modProdList q l = (l.map (Nat.cast : ℕ → ZMod q)).prod.val := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hgen : ∀ (xs : List ℕ) (init : ZMod q),
      xs.foldl (fun acc v ↦ if q = 0 then 0 else (acc * v) % q) init.val =
      (init * (xs.map (Nat.cast : ℕ → ZMod q)).prod).val := by
    intro xs
    induction xs with
    | nil =>
      intro init
      rw [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]
    | cons a as ih =>
      intro init
      rw [List.foldl_cons, ite_eq_right hq0, List.map_cons, List.prod_cons, ← mul_assoc]
      have hstep : (init.val * a) % q = (init * (a : ZMod q)).val := by
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]
      rw [hstep, ih (init * (a : ZMod q))]
  have h1 : (1 : ZMod q).val = 1 % q := by
    rw [← Nat.cast_one, ZMod.val_natCast]
  simpa only [modProdList, ite_eq_right hq0, h1, one_mul] using hgen l 1

private def decodeTensor (ds : List ℕ) (k q qBits : ℕ) (w : List Bool) : List ℤ :=
  let stride := 1 + ds.sum
  let ps := prefixSums ds
  (List.range ds.prod).map fun flat ↦
    let coords := unflattenIdx ds flat
    let valMod := ((List.range k).map fun t ↦
      let base := t * stride
      let sc := sliceVal w (base * qBits) qBits
      let facVals := (List.range ds.length).map fun r ↦
        let pos := base + 1 + ps.getD r 0 + coords.getD r 0
        sliceVal w (pos * qBits) qBits
      (sc * modProdList q facVals) % q).sum % q
    centeredLift q valMod

private theorem computableInPolyTime_listSumUnary :
    ComputableInPolyTime (fun l : List ℕ ↦ l.sum) (encList encUnary) encUnary := by
  have hfold := ComputableInPolyTime.foldl' (encA := encUnary) (encB := encUnary)
    (list := id) (init := fun _ : List ℕ ↦ 0) (step := fun a b ↦ a + b)
    (ComputableInPolyTime.id' (encIn := encList encUnary))
    (ComputableInPolyTime.const 0)
    ComputableInPolyTime.unary_add
    (B := fun l ↦ (encList encUnary l).length) .self (by
      intro l i _
      have hsum_take : (l.take i).foldl (· + ·) 0 = (l.take i).sum := by
        simp [List.sum_eq_foldl]
      dsimp only [id]
      rw [encUnary_apply, List.length_replicate, hsum_take]
      have hle : (l.take i).sum ≤ l.sum := by
        have : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
        conv_rhs => rw [this]
        rw [List.sum_append]
        exact Nat.le_add_right _ _
      have hsum_enc : l.sum ≤ (encList encUnary l).length := by
        have := sum_length_le_length_encList encUnary l
        simpa [encUnary_apply] using this
      omega)
  exact hfold.of_enc_eq fun l ↦ by simp [List.sum_eq_foldl]

private theorem computableInPolyTime_unflattenIdx :
    ComputableInPolyTime (fun p : List ℕ × ℕ ↦ unflattenIdx p.1 p.2)
      (encPair (encList encUnary) encUnary) (encList encUnary) := by
  unfold unflattenIdx
  have hp := ComputableInPolyTime.id' (encIn := encPair (encList encUnary) encUnary)
  have hrev := (ComputableInPolyTime.listReverse encUnary).comp hp.fst'
  have hinit := hp.snd'.prod
    (ComputableInPolyTime.const (encIn := encPair (encList encUnary) encUnary)
      (encOut := encList encUnary) ([] : List ℕ))
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦ unflattenStep q.1 q.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary)
      (encPair encUnary (encList encUnary)) := by
    unfold unflattenStep
    have hq := ComputableInPolyTime.id'
      (encIn := encPair (encPair encUnary (encList encUnary)) encUnary)
    have hdiv := ComputableInPolyTime.unary_div.comp (hq.fst'.fst'.prod hq.snd')
    have hmod := ComputableInPolyTime.unary_mod.comp (hq.fst'.fst'.prod hq.snd')
    exact hdiv.prod ((ComputableInPolyTime.cons encUnary).comp (hmod.prod hq.fst'.snd'))
  let B : List ℕ × ℕ → ℕ := fun p ↦
    2 * p.2 + 2 + p.1.length * (2 * p.2 + 1)
  have hB_poly : PolyBounded (fun p : List ℕ × ℕ ↦ (encPair (encList encUnary) encUnary p).length)
      B := by
    have h1 : PolyBounded (fun p : List ℕ × ℕ ↦ (encPair (encList encUnary) encUnary p).length)
        (fun p ↦ p.2) := by
      simpa only [encUnary_apply, List.length_replicate] using hp.snd'.polyBounded_length
    have h2 : PolyBounded (fun p : List ℕ × ℕ ↦ (encPair (encList encUnary) encUnary p).length)
        (fun p ↦ p.1.length) := by
      have hl := (ComputableInPolyTime.length_list encUnary).comp hp.fst'
      simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using
        hl.polyBounded_length
    exact (((PolyBounded.const 2).mul h1).add (.const 2)).add
      (h2.mul (((PolyBounded.const 2).mul h1).add (.const 1)))
  have hfold := ComputableInPolyTime.foldl' hrev hinit hstep (B := B) hB_poly (by
    intro p i _
    have hinv : ∀ (l : List ℕ) (q : ℕ) (acc : List ℕ), q ≤ p.2 →
        (∀ x ∈ acc, x ≤ p.2) →
        (l.foldl unflattenStep (q, acc)).1 ≤ p.2 ∧
        (l.foldl unflattenStep (q, acc)).2.length = acc.length + l.length ∧
        (∀ x ∈ (l.foldl unflattenStep (q, acc)).2, x ≤ p.2) := by
      intro l
      induction l with
      | nil => intro q acc hq hacc; exact ⟨hq, by simp, hacc⟩
      | cons d ds ih =>
        intro q acc hq hacc
        simp only [List.foldl_cons, unflattenStep]
        have hq' : q / d ≤ p.2 := (Nat.div_le_self q d).trans hq
        have hm' : q % d ≤ p.2 := (Nat.mod_le q d).trans hq
        have hacc' : ∀ x ∈ (q % d) :: acc, x ≤ p.2 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hm'
          · exact hacc x hx
        obtain ⟨h1, h2, h3⟩ := ih (q / d) ((q % d) :: acc) hq' hacc'
        exact ⟨h1, by simp [h2]; omega, h3⟩
    obtain ⟨h1, h2, h3⟩ := hinv (p.1.reverse.take i) p.2 [] le_rfl (by simp)
    dsimp only [Function.comp_apply]
    rw [encPair_apply, List.length_append, length_frame, encUnary_apply, List.length_replicate,
      length_encList]
    have hsum_le : (((p.1.reverse.take i).foldl unflattenStep (p.2, [])).2.map
        fun a ↦ 2 * (encUnary a).length + 1).sum ≤
        ((p.1.reverse.take i).foldl unflattenStep (p.2, [])).2.length * (2 * p.2 + 1) := by
      have hgen : ∀ l : List ℕ, (∀ x ∈ l, x ≤ p.2) →
          (l.map fun a ↦ 2 * (encUnary a).length + 1).sum ≤ l.length * (2 * p.2 + 1) := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          have hx := hl x (by simp)
          have hxs := ih fun y hy ↦ hl y (by simp [hy])
          rw [List.map_cons, List.sum_cons, List.length_cons, encUnary_apply, List.length_replicate]
          have hmul_s : (xs.length + 1) * (2 * p.2 + 1) =
              xs.length * (2 * p.2 + 1) + (2 * p.2 + 1) := by
            ring
          rw [hmul_s]
          omega
      exact hgen _ h3
    have hlen_le : ((p.1.reverse.take i).foldl unflattenStep (p.2, [])).2.length ≤ p.1.length := by
      rw [h2]
      simp only [List.length_nil, Nat.zero_add, List.length_take, List.length_reverse]
      exact Nat.min_le_right _ _
    dsimp only [B]
    have hmul := Nat.mul_le_mul_right (2 * p.2 + 1) hlen_le
    omega)
  exact hfold.snd'

private theorem computableInPolyTime_modProdList :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ modProdList p.1 p.2)
      (encPair encNat (encList encNat)) encNat := by
  unfold modProdList
  have hp := ComputableInPolyTime.id' (encIn := encPair encNat (encList encNat))
  have hinitMod := ComputableInPolyTime.binary_mod.comp
    ((ComputableInPolyTime.const 1).prod hp.fst')
  have hinit : ComputableInPolyTime
      (fun p : ℕ × List ℕ ↦ if p.1 = 0 then 0 else 1 % p.1)
      (encPair encNat (encList encNat)) encNat :=
    (ComputableInPolyTime.decide_eq' hp.fst' (ComputableInPolyTime.const 0)).ite_decide
      (ComputableInPolyTime.const 0) hinitMod
  have hstep : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ ↦ if r.1.1 = 0 then 0 else (r.1.2 * r.2) % r.1.1)
      (encPair (encPair encNat encNat) encNat) encNat := by
    have hr := ComputableInPolyTime.id' (encIn := encPair (encPair encNat encNat) encNat)
    have hmod := ComputableInPolyTime.binary_mod.comp
      ((ComputableInPolyTime.binary_mul' hr.fst'.snd' hr.snd').prod hr.fst'.fst')
    exact (ComputableInPolyTime.decide_eq' hr.fst'.fst' (ComputableInPolyTime.const 0)).ite_decide
      (ComputableInPolyTime.const 0) hmod
  have hB : PolyBounded (fun p : ℕ × List ℕ ↦ (encPair encNat (encList encNat) p).length)
      (fun p ↦ (encNat p.1).length + 2) :=
    hp.fst'.polyBounded_length.add (.const 2)
  exact ComputableInPolyTime.foldlWith (encA := encNat) (encB := encNat)
    (encL := encList encNat) (encP := encNat)
    (step := fun q acc v ↦ if q = 0 then 0 else (acc * v) % q) hp.fst' hp.snd' hinit hstep hB (by
      intro p i _
      have hle : ∀ (l : List ℕ) (acc : ℕ), acc ≤ p.1 →
          l.foldl (fun a v ↦ if p.1 = 0 then 0 else (a * v) % p.1) acc ≤ p.1 := by
        intro l
        induction l with
        | nil => intro acc hacc; exact hacc
        | cons x xs ih =>
          intro acc hacc
          simp only [List.foldl_cons]
          exact ih _ (by
            by_cases h0 : p.1 = 0
            · simp [h0]
            · rw [ite_eq_right h0]
              exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le)
      have hval : (p.2.take i).foldl (fun a v ↦ if p.1 = 0 then 0 else (a * v) % p.1)
          (if p.1 = 0 then 0 else 1 % p.1) ≤ p.1 :=
        hle _ _ (by
          by_cases h0 : p.1 = 0
          · simp [h0]
          · rw [ite_eq_right h0]
            exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le)
      simp only [encNat_apply]
      have hsize : (((p.2.take i).foldl (fun a v ↦ if p.1 = 0 then 0 else (a * v) % p.1)
          (if p.1 = 0 then 0 else 1 % p.1)).bits).length ≤ p.1.bits.length := by
        simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hval
      omega)

private theorem computableInPolyTime_prefixSums :
    ComputableInPolyTime prefixSums (encList encUnary) (encList encUnary) := by
  have heq : ∀ ds : List ℕ, prefixSums ds =
      (List.range ds.length).map fun r ↦ (ds.take r).sum := by
    intro ds
    apply List.ext_getElem (by simp [length_prefixSums])
    intro r hr₁ _
    simp only [List.getElem_map, List.getElem_range]
    exact getElem_prefixSums ds r (by simpa [length_prefixSums] using hr₁)
  have hcomp : ComputableInPolyTime
      (fun ds : List ℕ ↦ (List.range ds.length).map fun r ↦ (ds.take r).sum)
      (encList encUnary) (encList encUnary) := by
    have hrange := ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list encUnary)
    have hbody := computableInPolyTime_listSumUnary.comp
      (ComputableInPolyTime.listTakeWithInput
        (ComputableInPolyTime.fst (encList encUnary) encUnary)
        (ComputableInPolyTime.snd (encList encUnary) encUnary))
    exact ComputableInPolyTime.mapWithInput (f := fun (ds : List ℕ) (r : ℕ) ↦ (ds.take r).sum)
      hrange hbody
  exact hcomp.of_enc_eq fun ds ↦ by rw [heq]

private theorem computableInPolyTime_decodeTensor
    (P : SISParams) (ds : ℕ → List ℕ) (k : ℕ → ℕ)
    (hm_eq : ∀ n, P.m n = (ds n).prod)
    (hm_comp : ComputableInPolyTime P.m encUnary encUnary)
    (hds_comp : ComputableInPolyTime ds encUnary (encList encUnary))
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hq_comp : ComputableInPolyTime P.q encUnary encNat) :
    ComputableInPolyTime
      (fun p : P.Input × List Bool ↦
        decodeTensor (ds p.1.secParam) (k p.1.secParam) (P.q p.1.secParam)
          (Nat.clog 2 (P.q p.1.secParam + 1)) p.2)
      (encPair P.encInput (encList encBool)) (encList encIntBin) := by
  let encP := encPair P.encInput (encList encBool)
  have hp := ComputableInPolyTime.id' (encIn := encP)
  have hsec := SISParams.computableInPolyTime_secParam.comp hp.fst'
  have hds := hds_comp.comp hsec
  have hk := hk_comp.comp hsec
  have hq := hq_comp.comp hsec
  have hqB : ComputableInPolyTime (fun p : P.Input × List Bool ↦ Nat.clog 2 (P.q p.1.secParam + 1))
      encP encUnary :=
    ComputableInPolyTime.binary_clog_two.comp
      (ComputableInPolyTime.binary_add' hq (ComputableInPolyTime.const 1))
  have hw := ComputableInPolyTime.listToBits.comp hp.snd'
  have hprod : ComputableInPolyTime (fun p : P.Input × List Bool ↦ (ds p.1.secParam).prod)
      encP encUnary :=
    (hm_comp.comp hsec).of_enc_eq fun p ↦ by simp only [Function.comp_apply, hm_eq]
  have hrange_prod := ComputableInPolyTime.range.comp hprod
  let facFn : (((P.Input × List Bool) × ℕ) × ℕ) → ℕ → ℕ := fun b r ↦
    let ds0 := ds b.1.1.1.secParam
    let qB0 := Nat.clog 2 (P.q b.1.1.1.secParam + 1)
    let pos := b.2 * (1 + ds0.sum) + 1 + (prefixSums ds0).getD r 0 +
      (unflattenIdx ds0 b.1.2).getD r 0
    sliceVal b.1.1.2 (pos * qB0) qB0
  let termFn : ((P.Input × List Bool) × ℕ) → ℕ → ℕ := fun a t ↦
    let ds0 := ds a.1.1.secParam
    let q0 := P.q a.1.1.secParam
    let qB0 := Nat.clog 2 (q0 + 1)
    let sc := sliceVal a.1.2 (t * (1 + ds0.sum) * qB0) qB0
    let facVals := (List.range ds0.length).map (facFn (a, t))
    (sc * modProdList q0 facVals) % q0
  let coordFn : (P.Input × List Bool) → ℕ → ℤ := fun p flat ↦
    let q0 := P.q p.1.secParam
    centeredLift q0 (((List.range (k p.1.secParam)).map (termFn (p, flat))).sum % q0)
  have hcoord : ComputableInPolyTime (fun a : (P.Input × List Bool) × ℕ ↦ coordFn a.1 a.2)
      (encPair encP encUnary) encIntBin := by
    let encA := encPair encP encUnary
    have ha := ComputableInPolyTime.id' (encIn := encA)
    have hkA := hk.comp ha.fst'
    have hqA := hq.comp ha.fst'
    have hrange_k := ComputableInPolyTime.range.comp hkA
    have hterm : ComputableInPolyTime
        (fun b : ((P.Input × List Bool) × ℕ) × ℕ ↦ termFn b.1 b.2)
        (encPair encA encUnary) encNat := by
      let encB := encPair encA encUnary
      have hb := ComputableInPolyTime.id' (encIn := encB)
      have hdsB := hds.comp hb.fst'.fst'
      have hqB_B := hqB.comp hb.fst'.fst'
      have hq_B := hq.comp hb.fst'.fst'
      have hwB := hw.comp hb.fst'.fst'
      have hflatB := hb.fst'.snd'
      have htB := hb.snd'
      have hstrideB := ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.const 1).prod (computableInPolyTime_listSumUnary.comp hdsB))
      have hbaseB := ComputableInPolyTime.unary_mul.comp (htB.prod hstrideB)
      have hscB := computableInPolyTime_sliceVal hwB
        (ComputableInPolyTime.unary_mul.comp (hbaseB.prod hqB_B)) hqB_B
      have hrange_len := ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encUnary).comp hdsB)
      have hfac : ComputableInPolyTime
          (fun c : (((P.Input × List Bool) × ℕ) × ℕ) × ℕ ↦ facFn c.1 c.2)
          (encPair encB encUnary) encNat := by
        let encC := encPair encB encUnary
        have hc := ComputableInPolyTime.id' (encIn := encC)
        have hdsC := hdsB.comp hc.fst'
        have hqBC := hqB_B.comp hc.fst'
        have hwC := hwB.comp hc.fst'
        have hbaseC := hbaseB.comp hc.fst'
        have hpsC := computableInPolyTime_prefixSums.comp hdsC
        have hcoordsC := computableInPolyTime_unflattenIdx.comp
          (hdsC.prod (hflatB.comp hc.fst'))
        have hrC := hc.snd'
        have hpsR := ComputableInPolyTime.listGetDWithInput hpsC hrC 0
        have hcoR := ComputableInPolyTime.listGetDWithInput hcoordsC hrC 0
        have hpos1 := ComputableInPolyTime.unary_add.comp
          (hbaseC.prod (ComputableInPolyTime.const 1))
        have hpos2 := ComputableInPolyTime.unary_add.comp (hpos1.prod hpsR)
        have hpos3 := ComputableInPolyTime.unary_add.comp (hpos2.prod hcoR)
        exact computableInPolyTime_sliceVal hwC
          (ComputableInPolyTime.unary_mul.comp (hpos3.prod hqBC)) hqBC
      have hfacVals := ComputableInPolyTime.mapWithInput (f := facFn) hrange_len hfac
      have hmp := computableInPolyTime_modProdList.comp (hq_B.prod hfacVals)
      exact ComputableInPolyTime.binary_mod.comp
        ((ComputableInPolyTime.binary_mul' hscB hmp).prod hq_B)
    have hterms := ComputableInPolyTime.mapWithInput (f := termFn) hrange_k hterm
    have htermsZ := (ComputableInPolyTime.map ComputableInPolyTime.intBin_natCast).comp hterms
    have hsumZ := ComputableInPolyTime.intBin_sum.comp htermsZ
    have hvalMod := ComputableInPolyTime.intBin_emodNat' hsumZ hqA
    have hvalMod_eq : ComputableInPolyTime
        (fun a : (P.Input × List Bool) × ℕ ↦
          ((List.range (k a.1.1.secParam)).map (termFn a)).sum % P.q a.1.1.secParam)
        encA encNat := by
      refine hvalMod.of_enc_eq fun a ↦ ?_
      congr 1
      have hsum_cast : ∀ (l : List ℕ) (q : ℕ),
          (((l.map fun x : ℕ ↦ (x : ℤ)).sum) % (q : ℤ)).toNat = l.sum % q := by
        intro l q
        have hs : (l.map fun x : ℕ ↦ (x : ℤ)).sum = (l.sum : ℤ) := by
          induction l with
          | nil => rfl
          | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]
        rw [hs, ← Int.natCast_emod, Int.toNat_natCast]
      exact (hsum_cast _ _).symm
    exact (computableInPolyTime_centeredLift.comp (hqA.prod hvalMod_eq)).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.mapWithInput (f := coordFn) hrange_prod hcoord).of_enc_eq fun _ ↦ rfl

private theorem exists_encode_lowRankTensor {ds : List ℕ} {k β q : ℕ} [NeZero q]
    (h2β : 2 * β < q) (Y : Holor ℤ ds)
    (hYb : ∀ idx : HolorIndex ds, |Y idx| ≤ (β : ℤ))
    (hYr : IsCPRankLe k (fun idx : HolorIndex ds ↦ (Y idx : ZMod q))) :
    let qBits := Nat.clog 2 (q + 1)
    ∃ w : List Bool, w.length = k * (1 + ds.sum) * qBits ∧
      ∀ flat : Fin ds.prod,
        (decodeTensor ds k q qBits w).getD flat.val 0 = holorToVec Y flat := by
  intro qBits
  obtain ⟨terms, hlen, hshape, heval⟩ := cprankMax_exists_factors hYr
  let stride := 1 + ds.sum
  let encodeTerm : ZMod q × List (List (ZMod q)) → List (List Bool) := fun t ↦
    Cslib.BitString.binaryWord qBits t.1.val ::
      t.2.flatten.map fun v ↦ Cslib.BitString.binaryWord qBits v.val
  let blocks : List (List Bool) := (terms.map encodeTerm).flatten
  let w : List Bool := blocks.flatten
  have hterm_len : ∀ t ∈ terms, (encodeTerm t).length = stride := by
    intro t ht
    obtain ⟨hveclen, hvecshapes⟩ := hshape t ht
    have hflat_len : t.2.flatten.length = ds.sum := by
      have : t.2.map List.length = ds := by
        apply List.ext_getElem (by simp [hveclen])
        intro r _ hr₂
        simp only [List.getElem_map]
        have hr1 : r < t.2.length := by rw [hveclen]; exact hr₂
        have hgetD : t.2.getD r [] = t.2[r]'hr1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1, Option.getD_some]
        rw [← hgetD]
        exact hvecshapes r hr₂
      rw [List.length_flatten, this]
    simp only [encodeTerm, stride, List.length_cons, List.length_map, hflat_len]
    omega
  have hblocks_len : ∀ b ∈ blocks, b.length = qBits := by
    intro b hb
    rcases List.mem_flatten.mp hb with ⟨bs, hbs, hb_in⟩
    rcases List.mem_map.mp hbs with ⟨t, _, rfl⟩
    simp only [encodeTerm, List.mem_cons, List.mem_map] at hb_in
    rcases hb_in with rfl | ⟨v, _, rfl⟩
    · exact Cslib.BitString.length_binaryWord (clog_two_add_one_bound (Nat.le_of_lt t.1.val_lt))
    · exact Cslib.BitString.length_binaryWord (clog_two_add_one_bound (Nat.le_of_lt v.val_lt))
  have hblocks_card : blocks.length = k * stride := by
    have : (terms.map encodeTerm).map List.length = List.replicate k stride := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi₁ _
      have hi : i < (terms.map encodeTerm).length := by simpa using hi₁
      simp only [List.getElem_map, List.getElem_replicate]
      exact hterm_len _ (List.getElem_mem (by simpa using hi))
    rw [show blocks = (terms.map encodeTerm).flatten from rfl, List.length_flatten, this,
      List.sum_replicate, smul_eq_mul]
  have hw_len : w.length = k * stride * qBits := by
    have : blocks.map List.length = List.replicate blocks.length qBits := by
      apply List.ext_getElem (by simp)
      intro i hi₁ _
      have hi : i < blocks.length := by simpa using hi₁
      simp only [List.getElem_map, List.getElem_replicate]
      exact hblocks_len _ (List.getElem_mem hi)
    rw [show w = blocks.flatten from rfl, List.length_flatten, this, List.sum_replicate,
      smul_eq_mul, hblocks_card]
  have hblock_get : ∀ (t : ℕ) (ht : t < k) (off : ℕ) (hoff : off < stride),
      blocks[t * stride + off]'(by rw [hblocks_card]; nlinarith) =
      (encodeTerm (terms[t]'(by omega)))[off]'(by
        rw [hterm_len _ (List.getElem_mem _)]; exact hoff) := by
    intro t ht off hoff
    have hgen : ∀ (ls : List (List (List Bool))) (t' off' : ℕ)
        (hall : ∀ l ∈ ls, l.length = stride) (ht' : t' < ls.length) (hoff' : off' < stride),
        ls.flatten[t' * stride + off']'(by
          have : ls.map List.length = List.replicate ls.length stride := by
            apply List.ext_getElem (by simp)
            intro i hi₁ _
            have hi : i < ls.length := by simpa using hi₁
            simp only [List.getElem_map, List.getElem_replicate]
            exact hall _ (List.getElem_mem hi)
          rw [List.length_flatten, this, List.sum_replicate, smul_eq_mul]
          nlinarith) =
        (ls[t']'ht')[off']'(by rw [hall _ (List.getElem_mem ht')]; exact hoff') := by
      intro ls
      induction ls with
      | nil => intro _ _ _ h; simp at h
      | cons hd tl ih =>
        intro t' off' hall ht' hoff'
        have hhd : hd.length = stride := hall hd (by simp)
        have htl : ∀ l ∈ tl, l.length = stride := fun l hl ↦ hall l (by simp [hl])
        rcases t' with _ | t'
        · simp [List.getElem_append_left, hhd, hoff']
        · have hge : hd.length ≤ (t' + 1) * stride + off' := by rw [hhd, Nat.succ_mul]; omega
          simp only [List.flatten_cons, List.getElem_append_right hge, hhd,
            show (t' + 1) * stride + off' - stride = t' * stride + off' by
              rw [Nat.succ_mul]; omega,
            List.getElem_cons_succ]
          exact ih t' off' htl (by simpa using ht') hoff'
    have hall : ∀ l ∈ terms.map encodeTerm, l.length = stride := by
      intro l hl
      rcases List.mem_map.mp hl with ⟨tm, htm, rfl⟩
      exact hterm_len tm htm
    have hgen_t := hgen (terms.map encodeTerm) t off hall (by simpa [hlen] using ht) hoff
    simpa only [blocks, List.getElem_map] using hgen_t
  refine ⟨w, hw_len, fun flat ↦ ?_⟩
  rw [decodeTensor, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range flat.isLt]
  simp only [Option.map_some, Option.getD_some]
  let idx : HolorIndex ds := (holorFlattenEquiv ds).symm flat
  have hcoords : unflattenIdx ds flat.val = idx.1 := (holorFlattenEquiv_symm_val ds flat).symm
  have hidx_len : idx.1.length = ds.length := List.Forall₂.length_eq idx.2
  have hvalMod :
      ((List.range k).map fun t ↦
        let base := t * stride
        let sc := sliceVal w (base * qBits) qBits
        let facVals := (List.range ds.length).map fun r ↦
          let pos := base + 1 + (prefixSums ds).getD r 0 + (unflattenIdx ds flat.val).getD r 0
          sliceVal w (pos * qBits) qBits
        (sc * modProdList q facVals) % q).sum % q =
      ((Y idx : ZMod q)).val := by
    have hterm_eq : ∀ t (ht : t < k),
        let base := t * stride
        let sc := sliceVal w (base * qBits) qBits
        let facVals := (List.range ds.length).map fun r ↦
          let pos := base + 1 + (prefixSums ds).getD r 0 + (unflattenIdx ds flat.val).getD r 0
          sliceVal w (pos * qBits) qBits
        (sc * modProdList q facVals) % q =
        ((terms[t]'(by omega)).1 *
          ((List.range ds.length).map fun r ↦
            ((terms[t]'(by omega)).2.getD r []).getD (idx.1.getD r 0) 1).prod).val := by
      intro t ht
      let tm := terms[t]'(by omega)
      have htm_shape := hshape tm (List.getElem_mem _)
      have hsc : sliceVal w (t * stride * qBits) qBits = tm.1.val := by
        have hstride_pos : 0 < stride := by dsimp only [stride]; omega
        have hs1 := sliceBits_concat_block blocks hblocks_len
          (idx := t * stride + 0) (by rw [hblocks_card]; nlinarith)
        have h0 := hblock_get t ht 0 hstride_pos
        simp only [Nat.add_zero] at hs1 h0
        change Cslib.BitString.binaryValue
          (sliceBits blocks.flatten (t * stride * qBits) qBits) = tm.1.val
        rw [hs1, h0]
        simp only [encodeTerm, List.getElem_cons_zero, Cslib.BitString.binaryValue_binaryWord]
        rfl
      have hfac_eq : ∀ r (hr : r < ds.length),
          sliceVal w ((t * stride + 1 + (prefixSums ds).getD r 0 +
            (unflattenIdx ds flat.val).getD r 0) * qBits) qBits =
          ((tm.2.getD r []).getD (idx.1.getD r 0) 1).val := by
        intro r hr
        have hps_r : (prefixSums ds).getD r 0 = (ds.take r).sum := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [length_prefixSums]; exact hr), Option.getD_some]
          exact getElem_prefixSums ds r hr
        have hco_r : (unflattenIdx ds flat.val).getD r 0 = idx.1[r]'(by omega) := by
          rw [hcoords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some]
        have hforall_lt : ∀ {a b : List ℕ} (hab : List.Forall₂ (· < ·) a b)
            (j : ℕ) (hj : j < b.length),
            a[j]'(by rw [List.Forall₂.length_eq hab]; exact hj) < b[j] := by
          intro a b hab
          induction hab with
          | nil => intro _ hj; simp at hj
          | cons h _ ih =>
            intro j hj
            rcases j with _ | j
            · exact h
            · exact ih j (by simpa using hj)
        have hco_lt : idx.1[r]'(by omega) < ds[r] := hforall_lt idx.2 r hr
        have hsum_take_le : ∀ (l : List ℕ) (j : ℕ) (hj : j < l.length),
            (l.take j).sum + l[j] ≤ l.sum := by
          intro l j hj
          have hsp : l = l.take (j + 1) ++ l.drop (j + 1) := (List.take_append_drop (j + 1) l).symm
          have ht1 : l.take (j + 1) = l.take j ++ [l[j]] := List.take_succ_eq_append_getElem hj
          conv_rhs => rw [hsp, ht1]
          simp only [List.sum_append, List.sum_singleton]
          omega
        have hsum_le : (ds.take r).sum + ds[r] ≤ ds.sum := hsum_take_le ds r hr
        have hoff_lt : 1 + (ds.take r).sum + idx.1[r]'(by omega) < stride := by
          dsimp only [stride]
          omega
        rw [hps_r, hco_r]
        have hpos_eq : t * stride + 1 + (ds.take r).sum + idx.1[r]'(by omega) =
            t * stride + (1 + (ds.take r).sum + idx.1[r]'(by omega)) := by omega
        rw [hpos_eq]
        have hs1 := sliceBits_concat_block blocks hblocks_len
          (idx := t * stride + (1 + (ds.take r).sum + idx.1[r]'(by omega)))
          (by rw [hblocks_card]; nlinarith)
        have hblk := hblock_get t ht (1 + (ds.take r).sum + idx.1[r]'(by omega)) hoff_lt
        have hflat_get : ∀ (vecs : List (List (ZMod q))) (ds' : List ℕ) (r' c' : ℕ)
            (hlenv : vecs.length = ds'.length)
            (hsh : ∀ j (hj : j < ds'.length), (vecs.getD j []).length = ds'[j])
            (hr' : r' < ds'.length) (hc' : c' < ds'[r']),
            (vecs.flatten)[(ds'.take r').sum + c']'(by
              have : vecs.map List.length = ds' := by
                apply List.ext_getElem (by simp [hlenv])
                intro j _ hj₂
                simp only [List.getElem_map]
                have hj1 : j < vecs.length := by rw [hlenv]; exact hj₂
                have hgd : vecs.getD j [] = vecs[j]'hj1 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
                rw [← hgd]
                exact hsh j hj₂
              rw [List.length_flatten, this]
              have := hsum_take_le ds' r' hr'
              omega) =
            (vecs[r']'(by omega))[c']'(by
              have hr1 : r' < vecs.length := by omega
              have hgd : vecs.getD r' [] = vecs[r']'hr1 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1, Option.getD_some]
              rw [← hgd, hsh r' hr']; exact hc') := by
          intro vecs
          induction vecs with
          | nil => intro ds' _ _ hlenv _ hr'; rw [← hlenv] at hr'; simp at hr'
          | cons vh vt ih =>
            intro ds' r' c' hlenv hsh hr' hc'
            cases ds' with
            | nil => simp at hlenv
            | cons dh dt =>
              have hvh : vh.length = dh := by
                have h0 := hsh 0 (by simp)
                simpa only [List.getD_cons_zero, List.getElem_cons_zero] using h0
              rcases r' with _ | r'
              · have hc_vh : c' < vh.length := by
                  simp only [List.getElem_cons_zero] at hc'; omega
                simp only [List.take_zero, List.sum_nil, Nat.zero_add, List.flatten_cons,
                  List.getElem_append_left hc_vh, List.getElem_cons_zero]
              · have hge : vh.length ≤ dh + ((dt.take r').sum + c') := by omega
                simp only [List.take_succ_cons, List.sum_cons, List.flatten_cons, Nat.add_assoc,
                  List.getElem_append_right hge, hvh, Nat.add_sub_cancel_left,
                  List.getElem_cons_succ]
                exact ih dt r' c' (by simpa using hlenv)
                  (fun j hj ↦ by
                    have h1 := hsh (j + 1) (by simpa using hj)
                    simpa only [List.getD_cons_succ, List.getElem_cons_succ] using h1)
                  (by simpa using hr') hc'
        have hfg := hflat_get tm.2 ds r (idx.1[r]'(by omega)) htm_shape.1 htm_shape.2 hr hco_lt
        have hr_tm : r < tm.2.length := by rw [htm_shape.1]; exact hr
        have htm_len_r : (tm.2[r]'hr_tm).length = ds[r] := by
          have hgd : tm.2.getD r [] = tm.2[r]'hr_tm := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_tm, Option.getD_some]
          rw [← hgd]
          exact htm_shape.2 r hr
        have htm_getD : (tm.2.getD r []).getD (idx.1.getD r 0) 1 =
            (tm.2[r]'hr_tm)[idx.1[r]'(by omega)]'(by rw [htm_len_r]; exact hco_lt) := by
          have hr1 : tm.2.getD r [] = tm.2[r]'hr_tm := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_tm, Option.getD_some]
          have hco_idx : idx.1.getD r 0 = idx.1[r]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [hr1, hco_idx, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [htm_len_r]; exact hco_lt), Option.getD_some]
        rw [htm_getD]
        change Cslib.BitString.binaryValue
          (sliceBits blocks.flatten
            ((t * stride + (1 + (ds.take r).sum + idx.1[r]'(by omega))) * qBits) qBits) = _
        rw [hs1, hblk]
        simp only [encodeTerm,
          show 1 + (ds.take r).sum + idx.1[r]'(by omega) =
            ((ds.take r).sum + idx.1[r]'(by omega)) + 1 by omega,
          List.getElem_cons_succ, List.getElem_map, Cslib.BitString.binaryValue_binaryWord]
        exact congrArg ZMod.val hfg
      dsimp only
      rw [hsc, modProdList_eq]
      have hmap_fac : (((List.range ds.length).map fun r ↦
            sliceVal w ((t * stride + 1 + (prefixSums ds).getD r 0 +
              (unflattenIdx ds flat.val).getD r 0) * qBits) qBits).map
            (Nat.cast : ℕ → ZMod q)) =
          ((List.range ds.length).map fun r ↦ (tm.2.getD r []).getD (idx.1.getD r 0) 1) := by
        apply List.ext_getElem (by simp)
        intro r hr₁ _
        have hr : r < ds.length := by simpa using hr₁
        simp only [List.getElem_map, List.getElem_range]
        rw [hfac_eq r hr, ZMod.natCast_zmod_val]
      rw [hmap_fac, ZMod.val_mul]
    have hmap_terms :
        ((List.range k).map fun t ↦
          let base := t * stride
          let sc := sliceVal w (base * qBits) qBits
          let facVals := (List.range ds.length).map fun r ↦
            let pos := base + 1 + (prefixSums ds).getD r 0 + (unflattenIdx ds flat.val).getD r 0
            sliceVal w (pos * qBits) qBits
          (sc * modProdList q facVals) % q) =
        (terms.map fun tm ↦
          (tm.1 * ((List.range ds.length).map fun r ↦
            (tm.2.getD r []).getD (idx.1.getD r 0) 1).prod).val) := by
      apply List.ext_getElem (by simp [hlen])
      intro t ht₁ _
      simp only [List.getElem_map, List.getElem_range]
      exact hterm_eq t (by simpa using ht₁)
    rw [hmap_terms, heval idx]
    have hsum_val : ∀ l : List (ZMod q), (l.map ZMod.val).sum % q = l.sum.val := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, ZMod.val_add]
        rw [Nat.add_mod, ih, Nat.mod_add_mod]
    simpa [List.map_map, Function.comp_def] using
      hsum_val (terms.map fun tm ↦
        tm.1 * ((List.range ds.length).map fun r ↦
          (tm.2.getD r []).getD (idx.1.getD r 0) 1).prod)
  rw [hvalMod, centeredLift_eq_valMinAbs]
  have hnat : 2 * (Y idx).natAbs < q := by
    have hle : (Y idx).natAbs ≤ β := Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hYb idx)
    omega
  exact TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt hnat

/-- **Lemma 4.13 (`lem:tensor`)**: Under Assumption 2.3 (`ExponentialSISHardness P`), for tensor
dimensions `ds(n) = [n₁, …, n_d]` with `∏ n_i = m(n)` and `2 β_in(n) < q(n)`, any `o(2^n)`-time
adversary generating a tensor `X ∈ [-β_in(n), β_in(n)]^{n₁ × ⋯ × n_d}` given a uniformly random
`A ∈ ℤ_q^{n × m}` fails except with negligible probability to produce a collision with any tensor
`Y ∈ [-β_in(n), β_in(n)]^{n₁ × ⋯ × n_d}` of CP-rank at most `k(n)` over `ℤ_q` (Definition 4.12),
provided `k(n) · (1 + ∑ n_i) · log n = o(n)`. -/
theorem lem_tensor
    (P : SISParams) (hP : IsPolySISParams P) (hSIS : ExponentialSISHardness P)
    (hm_comp : ComputableInPolyTime P.m encUnary encUnary)
    (hq_comp : ComputableInPolyTime P.q encUnary encNat)
    (hβ_comp : ComputableInPolyTime P.β encUnary encNat)
    {ds : ℕ → List ℕ} {β_in k : ℕ → ℕ}
    (hm_eq : ∀ n, P.m n = (ds n).prod)
    (hds_comp : ComputableInPolyTime ds encUnary (encList encUnary))
    (hβ_in_poly : PolynomiallyBounded β_in)
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hkd_o : ∀ c : ℝ, 0 < c →
      ∀ᶠ n in atTop, ((k n * (1 + (ds n).sum) : ℕ) : ℝ) * Real.log n ≤ c * (n : ℝ))
    (hq_gt : ∀ n, 2 * β_in n < P.q n)
    (hnorm_le : ∀ n, 4 * P.m n * (β_in n) ^ 2 ≤ (P.β n) ^ 2)
    (Gen : (n : ℕ) → Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)) →
      ProbComp (Holor ℤ (ds n)))
    (hGen_bound : ∀ n A X, X ∈ (ProbComp.eval (Gen n A)).support →
      ∀ idx : HolorIndex (ds n), |X idx| ≤ (β_in n : ℤ))
    {t_adv : ℕ → ℕ} (ht_adv : IsSubexpStep t_adv)
    (hGen_time : ComputesInTimeOn P.encInput encBits (fun x ↦ t_adv x.secParam)
      (fun x ↦ (fun X ↦ SIS.encodeVec (m := P.m x.secParam)
        (fun idx ↦ holorToVec X (Fin.cast (hm_eq x.secParam) idx))) <$> Gen x.secParam x.matrix)) :
    Negligible fun n ↦ Game.succProbability (ProbComp.eval do
      let A ← ProbComp.uniform (Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)))
      let X ← Gen n A
      return @decide (∃ Y : Holor ℤ (ds n),
        (∀ idx, |Y idx| ≤ (β_in n : ℤ)) ∧
        IsCPRankLe (k n) (fun idx : HolorIndex (ds n) ↦ (Y idx : ZMod (P.q n))) ∧
        (Int.cast ∘ fun idx : Fin (P.m n) ↦ holorToVec X (Fin.cast (hm_eq n) idx) :
          Fin (P.m n) → ZMod (P.q n)) ≠
          (Int.cast ∘ fun idx : Fin (P.m n) ↦ holorToVec Y (Fin.cast (hm_eq n) idx)) ∧
        ajtaiHash A (fun idx ↦ holorToVec X (Fin.cast (hm_eq n) idx)) =
          ajtaiHash A (fun idx ↦ holorToVec Y (Fin.cast (hm_eq n) idx)))
        (Classical.propDecidable _)) := by
  let qBits : ℕ → ℕ := fun n ↦ Nat.clog 2 (P.q n + 1)
  let width : ℕ → ℕ := fun n ↦ k n * (1 + (ds n).sum) * qBits n
  let decode : P.Input × List Bool → List ℤ := fun p ↦
    decodeTensor (ds p.1.secParam) (k p.1.secParam) (P.q p.1.secParam) (qBits p.1.secParam) p.2
  have hqBits_comp : ComputableInPolyTime qBits encUnary encUnary :=
    ComputableInPolyTime.binary_clog_two.comp
      (ComputableInPolyTime.binary_add' hq_comp (ComputableInPolyTime.const 1))
  have hwidth_comp : ComputableInPolyTime width encUnary encUnary := by
    have hstride := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.const 1).prod (computableInPolyTime_listSumUnary.comp hds_comp))
    have hks := ComputableInPolyTime.unary_mul.comp (hk_comp.prod hstride)
    exact ComputableInPolyTime.unary_mul.comp (hks.prod hqBits_comp)
  have hwidth_o : IsLittleOOf width id := by
    have h := isLittleOOf_id_of_clog_poly 1 0 hkd_o hP.q_poly (.const 1)
    refine isLittleOOf_mono (Eventually.of_forall fun n ↦ ?_) h
    dsimp only [width, qBits]
    exact Nat.mul_le_mul_left _ (by omega)
  have hdec_comp : ComputableInPolyTime decode (encPair P.encInput (encList encBool))
      (encList encIntBin) :=
    computableInPolyTime_decodeTensor P ds k hm_eq hm_comp hds_comp hk_comp hq_comp
  let GenVec : (n : ℕ) → Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)) →
      ProbComp (Fin (P.m n) → ℤ) := fun n A ↦
    (fun X idx ↦ holorToVec X (Fin.cast (hm_eq n) idx)) <$> Gen n A
  let Cand : (n : ℕ) → Set (Fin (P.m n) → ℤ) := fun n ↦
    { y | ∃ Y : Holor ℤ (ds n),
      (∀ idx, |Y idx| ≤ (β_in n : ℤ)) ∧
      IsCPRankLe (k n) (fun idx : HolorIndex (ds n) ↦ (Y idx : ZMod (P.q n))) ∧
      y = fun idx ↦ holorToVec Y (Fin.cast (hm_eq n) idx) }
  have hGenVec_bound : ∀ n A x, x ∈ (ProbComp.eval (GenVec n A)).support →
      InEntryBound (β_in n) x := by
    intro n A x hx
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨X, hX, rfl⟩
    intro idx
    exact hGen_bound n A X hX _
  have hGenVec_time : ComputesInTimeOn P.encInput encBits (fun x ↦ t_adv x.secParam)
      (fun x ↦ SIS.encodeVec <$> GenVec x.secParam x.matrix) := by
    simpa only [GenVec, Functor.map_map] using hGen_time
  have hmain := sis_no_encoded_collision P hP hSIS hm_comp hq_comp hβ_comp hβ_in_poly
    GenVec hGenVec_bound ht_adv hGenVec_time Cand width hwidth_comp hwidth_o decode hdec_comp
    (fun n _ y ⟨Y, hYb, hYr, hy_eq⟩ ↦ by
      obtain ⟨w, hwlen, hwdec⟩ := exists_encode_lowRankTensor (hq_gt n) Y hYb hYr
      refine ⟨w, hwlen, fun j ↦ ?_⟩
      rw [hy_eq]
      exact hwdec (Fin.cast (hm_eq n) j))
    (fun n x y hxb ⟨Y, hYb, _, hy_eq⟩ ↦ by
      have hyb : InEntryBound (β_in n) y := by
        rw [hy_eq]
        intro idx
        exact hYb _
      exact sum_sq_sub_le_of_entryBound hxb hyb (hnorm_le n))
  refine negligible_of_le hmain fun n ↦ ?_
  refine le_of_eq (congrArg (fun p ↦ Game.succProbability (ProbComp.eval p)) ?_)
  simp only [GenVec, bind_map_left]
  congr 1
  funext A
  congr 1
  funext X
  congr 1
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro ⟨Y, hYb, hYr, hne, hhash⟩
    exact ⟨fun idx ↦ holorToVec Y (Fin.cast (hm_eq n) idx), ⟨Y, hYb, hYr, rfl⟩, hne, hhash⟩
  · rintro ⟨_, ⟨Y, hYb, hYr, rfl⟩, hne, hhash⟩
    exact ⟨Y, hYb, hYr, hne, hhash⟩

end LemmaTensor

end Papers.arxiv_2307_03529
