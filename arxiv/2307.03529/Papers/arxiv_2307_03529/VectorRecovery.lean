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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2307_03529.DeterministicSparse
public import Papers.arxiv_2307_03529.WhiteBoxSIS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# White-Box Adversarially Robust Vector Recovery and `ℓ₀` Estimation (Section 3)

This module formalizes Section 3 and Theorem 1.2 of Ying Feng and David P. Woodruff,
*"Improved Algorithms for White-Box Adversarial Streams"* (`arXiv:2307.03529`), unconditionally
under Assumption 2.3 (`Assumption2_3`) and standard Lean axioms:

- **Algorithm 1 (`alg:k-rec`) and Theorem 3.1 (`recoverVector_whiteBox_robust`)**: `Õ(k)`-bit
  SIS sketch with brute-force `k`-sparse recovery, robust against `o(n^k)`-time white-box
  adversaries.
- **Remark 3.2 (`rem:vec`, `kSparse_pigeonhole_lower_bound`)**: pigeonhole lower bound showing
  that `< C(n, k')` states admit two `k'`-sparse vectors colliding in state, defeating exact
  sparse recovery after deleting one of them.
- **Algorithm 2 (`alg:fast`), Theorem 3.3 (`fastRecover_whiteBox_robust`), and Theorem 1.2
  (`thm_k_rec_1`)**: parallel Prony (`pronyStreamAlg`) + SIS sketch achieving `Õ(k)` bits,
  `ComputableInPolyTime` recovery, and `o(n^k)`-time white-box robustness.
- **Algorithm 3 (`alg:est`) and Theorem 3.4 (`estimateL0_whiteBox_robust`)**: `n^ε`-approximation
  to the `ℓ₀` norm in `Õ(n^{1 - ε})` bits and `poly(n)` time, robust against `o(n^{n^{1 - ε}})`
  white-box adversaries.
-/

open Filter Topology
open scoped NNReal BigOperators
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

namespace Papers.arxiv_2307_03529

public section

/-! ### Part 1: Algorithm 1 (`alg:k-rec`), Theorem 3.1, and Remark 3.2 (`rem:vec`) -/

section Alg1AndRemark

/-- Query correctness predicate for `k`-sparse recovery (Section 3): outputs `some x` when the
underlying stream vector `x` is `k`-sparse, and `none` otherwise. -/
@[expose] def SparseRecoveryQ (k : ℕ → ℕ) (n : ℕ) (s : List (TurnstileUpdate n))
    (out : Option (Fin n → ℤ)) : Prop :=
  out = if IsKSparse (k n) (streamVec s) then some (streamVec s) else none

/-- **Algorithm 1 (`alg:k-rec`, `Recover-Vector`)**: maintains the `r(n)`-coordinate Ajtai hash
`v = A x mod q` in the random oracle model and performs brute-force enumeration over all
`k(n)`-sparse vectors `y ∈ [-β_in(n), β_in(n)]^n` at query time. -/
noncomputable def recoverVectorAlg (k β_in B β_cap : ℕ → ℕ) :
    WhiteBoxStreamingAlg
      (fun n ↦ Matrix (Fin (vecSketchRows k n)) (Fin n)
        (ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
      (fun n ↦ Fin (vecSketchRows k n) → ZMod ((vecSISParams B β_cap).q (vecSketchRows k n)))
      (fun _ ↦ PUnit) TurnstileUpdate (fun n ↦ Option (Fin n → ℤ)) where
  init _ := 0
  step _ A v u _ := sisVecUpdate A v u
  query n A v :=
    @dite _ (∃ y : Fin n → ℤ, InEntryBound (β_in n) y ∧ IsKSparse (k n) y ∧ ajtaiHash A y = v)
      (Classical.propDecidable _)
      (fun h ↦ some (Classical.choose h))
      (fun _ ↦ none)

/-- **Space bound for Algorithm 1 (`alg:k-rec`)**: `recoverVectorAlg` stores only `v ∈ ℤ_q^{r(n)}`,
using `r(n) * ⌈log₂ q(n)⌉` bits (`Õ(k(n))` bits). -/
theorem recoverVectorAlg_spaceLE (k β_in B β_cap : ℕ → ℕ) (n m : ℕ) :
    (recoverVectorAlg k β_in B β_cap).SpaceLE n m
      (vecSketchRows k n * Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n))) := by
  refine WhiteBoxStreamingAlg.spaceLE_of_card_le _ ?_
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  calc ((vecSISParams B β_cap).q (vecSketchRows k n)) ^ (vecSketchRows k n)
      ≤ (2 ^ Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n))) ^ (vecSketchRows k n) :=
        Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
    _ = 2 ^ (vecSketchRows k n * Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n))) := by
        rw [← pow_mul, Nat.mul_comm]

theorem recoverVectorAlg_space_isTildeO {k B β_cap : ℕ → ℕ}
    (hk_le : ∀ n, k n ≤ n) (hB : PolynomiallyBounded B) (hβ : PolynomiallyBounded β_cap) :
    IsTildeO
      (fun n ↦ vecSketchRows k n * Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n)))
      (fun n ↦ k n + 1) := by
  have hP := isPolySISParams_vecSISParams hB hβ
  have hr_poly : PolynomiallyBounded (vecSketchRows k) := by
    have hclog_le : ∀ n, Nat.clog 2 (n + 2) ≤ n + 2 := fun n ↦
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
    exact polynomiallyBounded_of_le
      ((PolynomiallyBounded.id.add (.const 1)).mul ((PolynomiallyBounded.id.add (.const 2)).pow 2))
      fun n ↦ Nat.mul_le_mul (Nat.add_le_add_right (hk_le n) 1)
        (Nat.pow_le_pow_left (hclog_le n) 2)
  obtain ⟨Cq, hCq⟩ := exists_clog_le_mul_log2 (hP.q_poly.comp hr_poly)
  refine ⟨4 * Cq, 3, fun n ↦ ?_⟩
  have h1 := clog_two_add_two_le n
  have h2 := hCq n
  have hsq : (Nat.clog 2 (n + 2)) ^ 2 ≤ 4 * (Nat.log2 n + 1) ^ 2 := by
    calc (Nat.clog 2 (n + 2)) ^ 2 ≤ (2 * (Nat.log2 n + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 4 * (Nat.log2 n + 1) ^ 2 := by ring
  dsimp only
  rw [vecSketchRows_eq_mul_sq]
  calc (k n + 1) * (Nat.clog 2 (n + 2)) ^ 2 *
        Nat.clog 2 ((vecSISParams B β_cap).q ((k n + 1) * (Nat.clog 2 (n + 2)) ^ 2))
      ≤ (k n + 1) * (4 * (Nat.log2 n + 1) ^ 2) * (Cq * (Nat.log2 n + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (k n + 1) hsq) h2
    _ = 4 * Cq * (k n + 1) * (Nat.log2 n + 1) ^ 3 := by ring
    _ ≤ 4 * Cq * (k n + 1) * (Nat.log2 n + 1) ^ 3 + 4 * Cq := Nat.le_add_right _ _

private theorem whiteBoxWinProb_negligible_of_collision
    {k β_in rounds B β_cap : ℕ → ℕ}
    {State Output : ℕ → Type}
    (A : WhiteBoxStreamingAlg
      (fun n ↦ Matrix (Fin (vecSketchRows k n)) (Fin n)
        (ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
      State (fun _ ↦ PUnit) TurnstileUpdate Output)
    (Adv : WhiteBoxAdversary
      (fun n ↦ Matrix (Fin (vecSketchRows k n)) (Fin n)
        (ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
      State (fun _ ↦ PUnit) TurnstileUpdate Output)
    (Q : ∀ n, List (TurnstileUpdate n) → Output n → Prop)
    (hAdv_upd : ∀ n O hist u, u ∈ (ProbComp.eval (Adv n O hist)).support →
      |u.delta| ≤ (β_in n : ℤ))
    (hcoll : Negligible fun n ↦
      ∑ i ∈ Finset.range (rounds n),
        Game.succProbability (ProbComp.eval do
          let M ← ProbComp.uniform (Matrix (Fin (vecSketchRows k n)) (Fin n)
            (ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
          let s ← whiteBoxStreamGen A Adv rounds n M
          return @decide (StreamInEntryBound (β_in n) s ∧
            HasKSparseCollision M (β_in n) (k n) (streamVec (s.take (i + 1))))
            (Classical.propDecidable _)))
    (hpoint : ∀ (n : ℕ)
      (M : Matrix (Fin (vecSketchRows k n)) (Fin n)
        (ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
      (s : List (TurnstileUpdate n)) (i : ℕ),
      i < rounds n → s.length = rounds n →
      StreamInEntryBound (β_in n) s →
      ¬ Q n (s.take (i + 1)) ((A.toCslibAlg n M).run (s.take (i + 1))) →
      HasKSparseCollision M (β_in n) (k n) (streamVec (s.take (i + 1)))) :
    Negligible (whiteBoxWinProb A Adv rounds (fun n ↦ StreamInEntryBound (β_in n)) Q) := by
  classical
  refine negligible_of_le hcoll fun n ↦ ?_
  refine (whiteBoxWinProb_le_sum_rounds _ _ _ _ _ n).trans ?_
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_lt : i < rounds n := Finset.mem_range.mp hi
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun M _ ↦
    PMF.bind_apply_mono_on_support _ _ fun s hs ↦ ?_
  obtain ⟨hslen, _⟩ := whiteBoxStreamGen_length_and_mem A Adv rounds
    (fun n u ↦ |u.delta| ≤ (β_in n : ℤ)) hAdv_upd n M s hs
  simp only [PMF.pure_apply]
  by_cases hfail : StreamInEntryBound (β_in n) s ∧
      ¬ Q n (s.take (i + 1)) ((A.toCslibAlg n M).run (s.take (i + 1)))
  · have hcol : StreamInEntryBound (β_in n) s ∧
        HasKSparseCollision M (β_in n) (k n) (streamVec (s.take (i + 1))) :=
      ⟨hfail.1, hpoint n M s i hi_lt hslen hfail.1 hfail.2⟩
    simp [hfail, hcol]
  · simp [hfail]

/-- **Theorem 3.1 (`main.tex:606-608`)**: Under Assumption 2.3 (`Assumption2_3`), Algorithm 1
(`recoverVectorAlg`) is robust against every `o(n^{k(n)})`-time white-box adversary for `k`-sparse
vector recovery (returning `some x` when `x` is `k`-sparse and `none` otherwise), using `Õ(k(n))`
bits of space in the random oracle model. -/
theorem recoverVector_whiteBox_robust
    (hAsm : Assumption2_3)
    {k β_in rounds B β_cap : ℕ → ℕ}
    (hk_le : ∀ n, k n ≤ n)
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hB_poly : PolynomiallyBounded B)
    (hB_comp : ComputableInPolyTime B encUnary encUnary)
    (hB_ge : ∀ n, n ≤ B (vecSketchRows k n))
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encNat)
    (hβ_cap_poly : PolynomiallyBounded β_cap)
    (hβ_cap_comp : ComputableInPolyTime β_cap encUnary encNat)
    (hβ_le : ∀ κ n, n ≤ B κ → β_in n ≤ β_cap κ)
    (hrounds_poly : PolynomiallyBounded rounds)
    (hrounds_comp : ComputableInPolyTime rounds encUnary encUnary)
    (Adv : WhiteBoxAdversary
      (fun n ↦ Matrix (Fin (vecSketchRows k n)) (Fin n)
        (ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
      (fun n ↦ Fin (vecSketchRows k n) → ZMod ((vecSISParams B β_cap).q (vecSketchRows k n)))
      (fun _ ↦ PUnit) TurnstileUpdate (fun n ↦ Option (Fin n → ℤ)))
    (hAdv_upd : ∀ n O hist u, u ∈ (ProbComp.eval (Adv n O hist)).support →
      |u.delta| ≤ (β_in n : ℤ))
    {t_adv : ℕ → ℕ}
    (ht_adv : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop, (t_adv n : ℝ) ≤ c * (n : ℝ) ^ (k n))
    (hAdv_time : ComputesInTimeOn
      (encStreamSISOracle (vecSketchRows k)
        (fun n ↦ (vecSISParams B β_cap).q (vecSketchRows k n)))
      (encList (encPair encUnary encIntBin))
      (fun p ↦ t_adv p.1)
      (fun p ↦ (List.map encodeTurnstileUpdate) <$>
        whiteBoxStreamGen (recoverVectorAlg k β_in B β_cap) Adv rounds p.1 p.2)) :
    Negligible (whiteBoxWinProb (recoverVectorAlg k β_in B β_cap) Adv rounds
      (fun n ↦ StreamInEntryBound (β_in n)) (SparseRecoveryQ k)) := by
  classical
  have hcoll := whiteBox_no_kSparse_collision hAsm hk_le hk_comp hB_poly hB_comp hB_ge
    hβ_in_comp hβ_cap_poly hβ_cap_comp hβ_le hrounds_poly hrounds_comp
    (recoverVectorAlg k β_in B β_cap) Adv hAdv_upd ht_adv hAdv_time
  refine whiteBoxWinProb_negligible_of_collision (recoverVectorAlg k β_in B β_cap) Adv
    (SparseRecoveryQ k) hAdv_upd hcoll fun n A s i hi_lt hslen hvalid hnotQ ↦ ?_
  let pref := s.take (i + 1)
  let x := streamVec pref
  have hxb : InEntryBound (β_in n) x := hvalid (i + 1) (by omega)
  have hrun : ((recoverVectorAlg k β_in B β_cap).toCslibAlg n A).run pref =
      @dite _ (∃ y : Fin n → ℤ, InEntryBound (β_in n) y ∧ IsKSparse (k n) y ∧
          ajtaiHash A y = ajtaiHash A x) (Classical.propDecidable _)
        (fun h ↦ some (Classical.choose h)) (fun _ ↦ none) := by
    change (recoverVectorAlg k β_in B β_cap).query n A
        (pref.foldl (sisVecUpdate A) 0) = _
    rw [sisVecUpdate_foldl_eq]
    rfl
  rw [SparseRecoveryQ, hrun] at hnotQ
  by_cases hxs : IsKSparse (k n) x
  · have hex : ∃ y : Fin n → ℤ, InEntryBound (β_in n) y ∧ IsKSparse (k n) y ∧
        ajtaiHash A y = ajtaiHash A x := ⟨x, hxb, hxs, rfl⟩
    rw [dite_eq_left hex, ite_eq_left hxs] at hnotQ
    obtain ⟨hyb, hys, hyh⟩ := Classical.choose_spec hex
    have hyne : Classical.choose hex ≠ x := fun h ↦ hnotQ (congrArg some h)
    exact ⟨Classical.choose hex, hyb, hys, hyne, hyh.symm⟩
  · rw [ite_eq_right hxs] at hnotQ
    by_cases hex : ∃ y : Fin n → ℤ, InEntryBound (β_in n) y ∧ IsKSparse (k n) y ∧
        ajtaiHash A y = ajtaiHash A x
    · obtain ⟨hyb, hys, hyh⟩ := Classical.choose_spec hex
      have hyne : Classical.choose hex ≠ x := fun h ↦ hxs (h ▸ hys)
      exact ⟨Classical.choose hex, hyb, hys, hyne, hyh.symm⟩
    · rw [dite_eq_right hex] at hnotQ
      exact absurd rfl hnotQ

/-- **Remark 3.2 (`rem:vec`, `main.tex:643-646`)**: Any deterministic streaming algorithm with fewer
than `C(n, k')` states (`k' ≤ n`) admits two turnstile streams `s₁ = x ++ (-x)` and
`s₂ = x' ++ (-x)` (with `x, x'` distinct binary `k'`-sparse vectors) that reach the identical
memory state and output, yet `streamVec s₁ = 0` is `k`-sparse while `streamVec s₂ = x' - x ≠ 0`.
Hence no such algorithm can solve `k`-sparse recovery/detection (`SparseRecoveryQ k`). -/
theorem kSparse_pigeonhole_lower_bound {State : Type*} [Fintype State]
    {n k k' : ℕ}
    (Alg : Cslib.Streaming.Algorithm State (TurnstileUpdate n) (Option (Fin n → ℤ)))
    (hcard : Fintype.card State < n.choose k') :
    ∃ s₁ s₂ : List (TurnstileUpdate n),
      StreamInEntryBound 1 s₁ ∧ StreamInEntryBound 1 s₂ ∧
      streamVec s₁ = 0 ∧ streamVec s₂ ≠ 0 ∧
      Alg.state s₁ = Alg.state s₂ ∧ Alg.run s₁ = Alg.run s₂ ∧
      ¬ (SparseRecoveryQ (fun _ ↦ k) n s₁ (Alg.run s₁) ∧
        SparseRecoveryQ (fun _ ↦ k) n s₂ (Alg.run s₂)) := by
  classical
  let streamOfSet : Finset (Fin n) → List (TurnstileUpdate n) := fun S ↦
    S.toList.map fun i ↦ ⟨i, 1⟩
  have hvec_set : ∀ (S : Finset (Fin n)) (i : Fin n),
      streamVec (streamOfSet S) i = if i ∈ S then 1 else 0 := by
    intro S i
    have haux : ∀ l : List (Fin n), l.Nodup →
        streamVec (l.map fun j ↦ ⟨j, 1⟩) i = if i ∈ l then 1 else 0 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _; simp [streamVec_nil]
      | append_singleton l a ih =>
        intro hnd
        have hnd' := List.nodup_append.mp hnd
        rw [List.map_append, List.map_singleton, streamVec_concat_apply, ih hnd'.1]
        by_cases hia : i = a
        · subst hia
          have hnot : i ∉ l := fun hm ↦ hnd'.2.2 i hm i (by simp) rfl
          simp [hnot]
        · simp [hia]
    rw [haux S.toList S.nodup_toList]
    simp [Finset.mem_toList]
  have hbound_prefix : ∀ (S : Finset (Fin n)) (t : ℕ),
      InEntryBound 1 (streamVec ((streamOfSet S).take t)) := by
    intro S t i
    have hsub : (S.toList.take t).Nodup := S.nodup_toList.sublist (List.take_sublist t _)
    have htake : (streamOfSet S).take t = (S.toList.take t).map fun j ↦ ⟨j, 1⟩ := by
      simp [streamOfSet, List.map_take]
    have haux : ∀ l : List (Fin n), l.Nodup →
        streamVec (l.map fun j ↦ ⟨j, 1⟩) i = if i ∈ l then 1 else 0 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _; simp [streamVec_nil]
      | append_singleton l a ih =>
        intro hnd
        have hnd' := List.nodup_append.mp hnd
        rw [List.map_append, List.map_singleton, streamVec_concat_apply, ih hnd'.1]
        by_cases hia : i = a
        · subst hia
          have hnot : i ∉ l := fun hm ↦ hnd'.2.2 i hm i (by simp) rfl
          simp [hnot]
        · simp [hia]
    rw [htake, haux _ hsub]
    split_ifs <;> norm_num
  let Dom := { S : Finset (Fin n) // S ∈ Finset.powersetCard k' (Finset.univ : Finset (Fin n)) }
  have hDom_card : Fintype.card Dom = n.choose k' := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hlt : Fintype.card State < Fintype.card Dom := by rwa [hDom_card]
  obtain ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩, hne_sub, hst_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun d : Dom ↦ Alg.state (streamOfSet d.1)) hlt
  have hS_ne : S₁ ≠ S₂ := fun h ↦ hne_sub (Subtype.ext h)
  let negS₁ : List (TurnstileUpdate n) := S₁.toList.map fun i ↦ ⟨i, -1⟩
  have hneg_vec : ∀ (t : ℕ) (i : Fin n),
      streamVec (negS₁.take t) i = if i ∈ S₁.toList.take t then -1 else 0 := by
    intro t i
    have hsub : (S₁.toList.take t).Nodup := S₁.nodup_toList.sublist (List.take_sublist t _)
    have htake : negS₁.take t = (S₁.toList.take t).map fun j ↦ ⟨j, -1⟩ := by
      simp [negS₁, List.map_take]
    have haux : ∀ l : List (Fin n), l.Nodup →
        streamVec (l.map fun j ↦ ⟨j, -1⟩) i = if i ∈ l then -1 else 0 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _; simp [streamVec_nil]
      | append_singleton l a ih =>
        intro hnd
        have hnd' := List.nodup_append.mp hnd
        rw [List.map_append, List.map_singleton, streamVec_concat_apply, ih hnd'.1]
        by_cases hia : i = a
        · subst hia
          have hnot : i ∉ l := fun hm ↦ hnd'.2.2 i hm i (by simp) rfl
          simp [hnot]
        · simp [hia]
    rw [htake, haux _ hsub]
  have hneg_all : ∀ i : Fin n, streamVec negS₁ i = if i ∈ S₁ then -1 else 0 := by
    intro i
    have h1 := hneg_vec negS₁.length i
    rw [List.take_of_length_le le_rfl, List.take_of_length_le (by simp [negS₁])] at h1
    simpa [Finset.mem_toList] using h1
  let s₁ := streamOfSet S₁ ++ negS₁
  let s₂ := streamOfSet S₂ ++ negS₁
  have hstream_bound : ∀ S : Finset (Fin n), StreamInEntryBound 1 (streamOfSet S ++ negS₁) := by
    intro S t _ i
    by_cases ht : t ≤ (streamOfSet S).length
    · rw [List.take_append_of_le_length ht]
      exact hbound_prefix S t i
    · push Not at ht
      rw [List.take_append, List.take_of_length_le ht.le, streamVec_append, hvec_set S i,
        hneg_vec (t - (streamOfSet S).length) i]
      split_ifs <;> norm_num
  have hs₁_zero : streamVec s₁ = 0 := by
    funext i
    rw [streamVec_append, hvec_set S₁ i, hneg_all i]
    split_ifs <;> simp
  have hs₂_ne0 : streamVec s₂ ≠ 0 := by
    intro h0
    apply hS_ne
    ext i
    have hi := congrFun h0 i
    rw [streamVec_append, hvec_set S₂ i, hneg_all i] at hi
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp [h1, h2] at hi ⊢
  have hst_both : Alg.state s₁ = Alg.state s₂ := by
    rw [Alg.state_append, Alg.state_append, hst_eq]
  have hrun_both : Alg.run s₁ = Alg.run s₂ := by
    change Alg.output (Alg.state s₁) = Alg.output (Alg.state s₂)
    rw [hst_both]
  refine ⟨s₁, s₂, hstream_bound S₁, hstream_bound S₂, hs₁_zero, hs₂_ne0, hst_both, hrun_both, ?_⟩
  rintro ⟨hQ1, hQ2⟩
  rw [SparseRecoveryQ, hs₁_zero, ite_eq_left (isKSparse_zero k)] at hQ1
  rw [SparseRecoveryQ, ← hrun_both, hQ1] at hQ2
  by_cases hsp : IsKSparse k (streamVec s₂)
  · rw [ite_eq_left hsp] at hQ2
    exact hs₂_ne0 (Option.some.inj hQ2).symm
  · rw [ite_eq_right hsp] at hQ2
    cases hQ2

end Alg1AndRemark

/-! ### Part 2: Algorithm 2 (`alg:fast`), Theorem 3.3, and Theorem 1.2 (`thm:k-rec-1`) -/

section FastVectorRecovery

/-- Executable query phase of Algorithm 2 (`alg:fast`): runs `pronyRecover` on the `2k` Prony
syndromes, verifies `k`-sparsity, `[-β, β]` entry bound, and SIS hash `A y* = v (mod q)`,
returning `some y*` if all three hold and `none` otherwise. -/
def fastRecoverQueryList (n k β p q : ℕ) (Arows : List (List ℕ)) (syns vList : List ℕ) :
    Option (List ℤ) :=
  let y := pronyRecover n k p syns
  let nnz := (y.filter fun c ↦ !decide (c = 0)).length
  let inB := y.all fun c ↦ decide (-(β : ℤ) ≤ c ∧ c ≤ (β : ℤ))
  let hashOk := (List.range (min Arows.length vList.length)).all fun r ↦
    let row := Arows.getD r []
    let dot := ((List.range (min row.length y.length)).map fun j ↦
      (row.getD j 0 : ℤ) * y.getD j 0).sum
    decide (((dot % (q : ℤ)).toNat) = vList.getD r 0 % q)
  if nnz ≤ k ∧ inB ∧ hashOk then some y else none

/-- Input tuple type for `fastRecoverQueryList`. -/
abbrev FastQueryIn :=
  ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × (List (List ℕ) × (List ℕ × List ℕ))

/-- **Polynomial-time recovery certificate for Algorithm 2 (`alg:fast`, Theorem 3.3)**:
`fastRecoverQueryList` is `ComputableInPolyTime` (`poly(n)` recovery time). -/
theorem computableInPolyTime_fastRecoverQueryList :
    ComputableInPolyTime
      (fun inp : FastQueryIn ↦
        fastRecoverQueryList inp.1.1.1.1.1 inp.1.1.1.1.2 inp.1.1.1.2 inp.1.1.2 inp.1.2
          inp.2.1 inp.2.2.1 inp.2.2.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encNat) encNat) encNat)
        (encPair (encList (encList encNat)) (encPair (encList encNat) (encList encNat))))
      (encOption (encList encIntBin)) := by
  let encIn := encPair
    (encPair (encPair (encPair (encPair encUnary encUnary) encNat) encNat) encNat)
    (encPair (encList (encList encNat)) (encPair (encList encNat) (encList encNat)))
  have hi := ComputableInPolyTime.id' (encIn := encIn)
  have hn := hi.fst'.fst'.fst'.fst'.fst'
  have hk := hi.fst'.fst'.fst'.fst'.snd'
  have hβ := hi.fst'.fst'.fst'.snd'
  have hp := hi.fst'.fst'.snd'
  have hq := hi.fst'.snd'
  have hA := hi.snd'.fst'
  have hsyns := hi.snd'.snd'.fst'
  have hv := hi.snd'.snd'.snd'
  have hy := computableInPolyTime_pronyRecover.comp (((hn.prod hk).prod hp).prod hsyns)
  have hnot0 : ComputableInPolyTime (fun c : ℤ ↦ !decide (c = 0)) encIntBin encBool :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) Bool.not).comp
      ComputableInPolyTime.intBin_isZero
  have hnnz := (ComputableInPolyTime.length_list encIntBin).comp
    ((ComputableInPolyTime.filter hnot0).comp hy)
  have hc1 := ComputableInPolyTime.unary_le' hnnz hk
  let boundTest : FastQueryIn → ℤ → Bool := fun inp c ↦
    decide (-(inp.1.1.1.2 : ℤ) ≤ c ∧ c ≤ (inp.1.1.1.2 : ℤ))
  have hboundTest : ComputableInPolyTime (fun a : FastQueryIn × ℤ ↦ boundTest a.1 a.2)
      (encPair encIn encIntBin) encBool := by
    have ha := ComputableInPolyTime.id' (encIn := encPair encIn encIntBin)
    have hβz := ComputableInPolyTime.intBin_natCast.comp (hβ.comp ha.fst')
    have h1 := ComputableInPolyTime.intBin_le' (ComputableInPolyTime.intBin_neg.comp hβz) ha.snd'
    have h2 := ComputableInPolyTime.intBin_le' ha.snd' hβz
    exact (ComputableInPolyTime.bool_and' h1 h2).of_enc_eq fun _ ↦ by
      simp [boundTest]
  have hc2 := ComputableInPolyTime.allWithInput (test := boundTest) hy hboundTest
  have hrowLen := ComputableInPolyTime.unary_min.comp
    (((ComputableInPolyTime.length_list (encList encNat)).comp hA).prod
      ((ComputableInPolyTime.length_list encNat).comp hv))
  have hrowsRange := ComputableInPolyTime.range.comp hrowLen
  let rowTest : FastQueryIn → ℕ → Bool := fun inp r ↦
    let y := pronyRecover inp.1.1.1.1.1 inp.1.1.1.1.2 inp.1.1.2 inp.2.2.1
    let row := inp.2.1.getD r []
    let dot := ((List.range (min row.length y.length)).map fun j ↦
      (row.getD j 0 : ℤ) * y.getD j 0).sum
    decide (((dot % (inp.1.2 : ℤ)).toNat) = inp.2.2.2.getD r 0 % inp.1.2)
  have hrowTest : ComputableInPolyTime (fun a : FastQueryIn × ℕ ↦ rowTest a.1 a.2)
      (encPair encIn encUnary) encBool := by
    let encA := encPair encIn encUnary
    have ha := ComputableInPolyTime.id' (encIn := encA)
    have hrow := ComputableInPolyTime.listGetDWithInput (hA.comp ha.fst') ha.snd' []
    have hyA := hy.comp ha.fst'
    have hdotLen := ComputableInPolyTime.unary_min.comp
      (((ComputableInPolyTime.length_list encNat).comp hrow).prod
        ((ComputableInPolyTime.length_list encIntBin).comp hyA))
    have hterm : ComputableInPolyTime
        (fun b : (FastQueryIn × ℕ) × ℕ ↦
          ((b.1.1.2.1.getD b.1.2 []).getD b.2 0 : ℤ) *
            (pronyRecover b.1.1.1.1.1.1.1 b.1.1.1.1.1.1.2 b.1.1.1.1.2 b.1.1.2.2.1).getD b.2 0)
        (encPair encA encUnary) encIntBin := by
      have hb := ComputableInPolyTime.id' (encIn := encPair encA encUnary)
      have hrij := ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.listGetDWithInput (hrow.comp hb.fst') hb.snd' 0)
      have hyj := ComputableInPolyTime.listGetDWithInput (hyA.comp hb.fst') hb.snd' (0 : ℤ)
      exact ComputableInPolyTime.intBin_mul' hrij hyj
    have hterms := ComputableInPolyTime.mapWithInput
      (f := fun (a : FastQueryIn × ℕ) (j : ℕ) ↦
        ((a.1.2.1.getD a.2 []).getD j 0 : ℤ) *
          (pronyRecover a.1.1.1.1.1.1 a.1.1.1.1.1.2 a.1.1.1.2 a.1.2.2.1).getD j 0)
      (ComputableInPolyTime.range.comp hdotLen) hterm
    have hdot := ComputableInPolyTime.intBin_sum.comp hterms
    have hmodL := ComputableInPolyTime.intBin_emodNat' hdot (hq.comp ha.fst')
    have hvr := ComputableInPolyTime.listGetDWithInput (hv.comp ha.fst') ha.snd' 0
    have hmodR := ComputableInPolyTime.binary_mod.comp (hvr.prod (hq.comp ha.fst'))
    exact (ComputableInPolyTime.decide_eq' hmodL hmodR).of_enc_eq fun _ ↦ rfl
  have hc3 := ComputableInPolyTime.allWithInput (test := rowTest) hrowsRange hrowTest
  have hcond := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3
  have hsome := (ComputableInPolyTime.optionSome (encList encIntBin)).comp hy
  have hnone := ComputableInPolyTime.const (encIn := encIn)
    (encOut := encOption (encList encIntBin)) (none : Option (List ℤ))
  refine (ComputableInPolyTime.ite hcond hsome hnone).of_enc_eq fun inp ↦ ?_
  congr 1
  let y := pronyRecover inp.1.1.1.1.1 inp.1.1.1.1.2 inp.1.1.2 inp.2.2.1
  let b1 := decide ((y.filter fun c ↦ !decide (c = 0)).length ≤ inp.1.1.1.1.2)
  let b2 := y.all fun c ↦ decide (-(inp.1.1.1.2 : ℤ) ≤ c ∧ c ≤ (inp.1.1.1.2 : ℤ))
  let b3 := (List.range (min inp.2.1.length inp.2.2.2.length)).all fun r ↦
    decide ((((((List.range (min (inp.2.1.getD r []).length y.length)).map fun j ↦
      ((inp.2.1.getD r []).getD j 0 : ℤ) * y.getD j 0).sum) % (inp.1.2 : ℤ)).toNat) =
      inp.2.2.2.getD r 0 % inp.1.2)
  change (if (y.filter fun c ↦ !decide (c = 0)).length ≤ inp.1.1.1.1.2 ∧ b2 = true ∧ b3 = true then
      some y else none) =
    (if (b1 && b2 && b3) = true then some y else none)
  by_cases h : (y.filter fun c ↦ !decide (c = 0)).length ≤ inp.1.1.1.1.2 ∧ b2 = true ∧ b3 = true
  · have hb1 : b1 = true := decide_eq_true h.1
    rw [ite_eq_left h, hb1, h.2.1, h.2.2]; rfl
  · have hb : (b1 && b2 && b3) = false := by
      by_contra hne
      have ht := Bool.eq_true_of_not_eq_false hne
      simp only [Bool.and_eq_true] at ht
      exact h ⟨of_decide_eq_true ht.1.1, ht.1.2, ht.2⟩
    rw [ite_eq_right h, hb]; rfl

/-- **Algorithm 2 (`alg:fast`, `Fast-Recover`)**: runs `pronyStreamAlg` (Theorem 3.2) and the SIS
sketch `sisVecUpdate` in parallel, and validates the Prony candidate `y*` in `poly(n)` time via
`IsKSparse`, `InEntryBound`, and `ajtaiHash A y* = v`. -/
def fastRecoverAlg (k β_in B β_cap : ℕ → ℕ) :
    WhiteBoxStreamingAlg
      (fun n ↦ Matrix (Fin (vecSketchRows k n)) (Fin n)
        (ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
      (fun n ↦ (Fin (2 * k n) → ZMod (pronyPrime n (β_in n))) ×
        (Fin (vecSketchRows k n) → ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
      (fun _ ↦ PUnit) TurnstileUpdate (fun n ↦ Option (Fin n → ℤ)) where
  init _ := (0, 0)
  step _ A st u _ := (pronyUpdate st.1 u, sisVecUpdate A st.2 u)
  query n A st :=
    let yStar := (pronyStreamAlg n (k n) (β_in n)).output st.1
    if IsKSparse (k n) yStar ∧ InEntryBound (β_in n) yStar ∧ ajtaiHash A yStar = st.2 then
      some yStar
    else none

/-- Bit-space bound for Algorithm 2 (`alg:fast`): sum of Prony state and SIS sketch state. -/
theorem fastRecoverAlg_spaceLE (k β_in B β_cap : ℕ → ℕ) (n m : ℕ) :
    (fastRecoverAlg k β_in B β_cap).SpaceLE n m
      (2 * k n * Nat.clog 2 (pronyPrime n (β_in n)) +
        vecSketchRows k n * Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n))) := by
  have : NeZero (pronyPrime n (β_in n)) := ⟨(pronyPrime_spec n (β_in n)).1.ne_zero⟩
  refine WhiteBoxStreamingAlg.spaceLE_of_card_le _ ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ZMod.card, ZMod.card, pow_add]
  refine Nat.mul_le_mul ?_ ?_
  · calc (pronyPrime n (β_in n)) ^ (2 * k n)
        ≤ (2 ^ Nat.clog 2 (pronyPrime n (β_in n))) ^ (2 * k n) :=
          Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
      _ = 2 ^ (2 * k n * Nat.clog 2 (pronyPrime n (β_in n))) := by
          rw [← pow_mul, Nat.mul_comm]
  · calc ((vecSISParams B β_cap).q (vecSketchRows k n)) ^ (vecSketchRows k n)
        ≤ (2 ^ Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n))) ^ (vecSketchRows k n) :=
          Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
      _ = 2 ^ (vecSketchRows k n * Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n))) := by
          rw [← pow_mul, Nat.mul_comm]

theorem fastRecoverAlg_space_isTildeO {k β_in B β_cap : ℕ → ℕ}
    (hk_le : ∀ n, k n ≤ n) (hβ_in : PolynomiallyBounded β_in)
    (hB : PolynomiallyBounded B) (hβ : PolynomiallyBounded β_cap) :
    IsTildeO
      (fun n ↦ 2 * k n * Nat.clog 2 (pronyPrime n (β_in n)) +
        vecSketchRows k n * Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n)))
      (fun n ↦ k n + 1) := by
  obtain ⟨C₁, d₁, hT₁⟩ := recoverVectorAlg_space_isTildeO hk_le hB hβ
  have hp_poly : PolynomiallyBounded (fun n ↦ pronyPrime n (β_in n)) := by
    have h4 : PolynomiallyBounded (fun n ↦ 2 * n + 4 * β_in n + 2) :=
      (((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add
        ((PolynomiallyBounded.const 4).mul hβ_in)).add (.const 2)
    exact polynomiallyBounded_of_le h4 fun n ↦ by
      have hspec := (pronyPrime_spec n (β_in n)).2.2.2
      omega
  obtain ⟨Cp, hCp⟩ := exists_clog_le_mul_log2 hp_poly
  refine ⟨C₁ + 2 * Cp, max d₁ 1, fun n ↦ ?_⟩
  have hlog1 : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
  have hpow1 : (Nat.log2 n + 1) ^ d₁ ≤ (Nat.log2 n + 1) ^ max d₁ 1 :=
    Nat.pow_le_pow_right hlog1 (le_max_left _ _)
  have hpow2 : Nat.log2 n + 1 ≤ (Nat.log2 n + 1) ^ max d₁ 1 := by
    simpa [pow_one] using Nat.pow_le_pow_right hlog1 (le_max_right d₁ 1)
  have hterm1 : 2 * k n * Nat.clog 2 (pronyPrime n (β_in n)) ≤
      2 * Cp * (k n + 1) * (Nat.log2 n + 1) ^ max d₁ 1 := by
    calc 2 * k n * Nat.clog 2 (pronyPrime n (β_in n))
        ≤ 2 * (k n + 1) * (Cp * (Nat.log2 n + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_succ _)) (hCp n)
      _ = 2 * Cp * (k n + 1) * (Nat.log2 n + 1) := by ring
      _ ≤ 2 * Cp * (k n + 1) * (Nat.log2 n + 1) ^ max d₁ 1 :=
          Nat.mul_le_mul_left _ hpow2
  have hterm2 : vecSketchRows k n * Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n)) ≤
      C₁ * (k n + 1) * (Nat.log2 n + 1) ^ max d₁ 1 + C₁ :=
    (hT₁ n).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow1) C₁)
  calc 2 * k n * Nat.clog 2 (pronyPrime n (β_in n)) +
        vecSketchRows k n * Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n))
      ≤ 2 * Cp * (k n + 1) * (Nat.log2 n + 1) ^ max d₁ 1 +
          (C₁ * (k n + 1) * (Nat.log2 n + 1) ^ max d₁ 1 + C₁) := Nat.add_le_add hterm1 hterm2
    _ = (C₁ + 2 * Cp) * (k n + 1) * (Nat.log2 n + 1) ^ max d₁ 1 + C₁ := by ring
    _ ≤ (C₁ + 2 * Cp) * (k n + 1) * (Nat.log2 n + 1) ^ max d₁ 1 + (C₁ + 2 * Cp) := by omega

/-- **Theorem 3.3 (`main.tex:660-662`)**: Under Assumption 2.3 (`Assumption2_3`), Algorithm 2
(`fastRecoverAlg`) is robust against every `o(n^{k(n)})`-time white-box adversary for `k`-sparse
vector recovery, using `Õ(k(n))` bits of space (`fastRecoverAlg_space_isTildeO`) and `poly(n)`
recovery time (`computableInPolyTime_fastRecoverQueryList`) in the random oracle model. -/
theorem fastRecover_whiteBox_robust
    (hAsm : Assumption2_3)
    {k β_in rounds B β_cap : ℕ → ℕ}
    (hk_le : ∀ n, k n ≤ n)
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hB_poly : PolynomiallyBounded B)
    (hB_comp : ComputableInPolyTime B encUnary encUnary)
    (hB_ge : ∀ n, n ≤ B (vecSketchRows k n))
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encNat)
    (hβ_cap_poly : PolynomiallyBounded β_cap)
    (hβ_cap_comp : ComputableInPolyTime β_cap encUnary encNat)
    (hβ_le : ∀ κ n, n ≤ B κ → β_in n ≤ β_cap κ)
    (hrounds_poly : PolynomiallyBounded rounds)
    (hrounds_comp : ComputableInPolyTime rounds encUnary encUnary)
    (Adv : WhiteBoxAdversary
      (fun n ↦ Matrix (Fin (vecSketchRows k n)) (Fin n)
        (ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
      (fun n ↦ (Fin (2 * k n) → ZMod (pronyPrime n (β_in n))) ×
        (Fin (vecSketchRows k n) → ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
      (fun _ ↦ PUnit) TurnstileUpdate (fun n ↦ Option (Fin n → ℤ)))
    (hAdv_upd : ∀ n O hist u, u ∈ (ProbComp.eval (Adv n O hist)).support →
      |u.delta| ≤ (β_in n : ℤ))
    {t_adv : ℕ → ℕ}
    (ht_adv : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop, (t_adv n : ℝ) ≤ c * (n : ℝ) ^ (k n))
    (hAdv_time : ComputesInTimeOn
      (encStreamSISOracle (vecSketchRows k)
        (fun n ↦ (vecSISParams B β_cap).q (vecSketchRows k n)))
      (encList (encPair encUnary encIntBin))
      (fun p ↦ t_adv p.1)
      (fun p ↦ (List.map encodeTurnstileUpdate) <$>
        whiteBoxStreamGen (fastRecoverAlg k β_in B β_cap) Adv rounds p.1 p.2)) :
    Negligible (whiteBoxWinProb (fastRecoverAlg k β_in B β_cap) Adv rounds
      (fun n ↦ StreamInEntryBound (β_in n)) (SparseRecoveryQ k)) := by
  classical
  have hcoll := whiteBox_no_kSparse_collision hAsm hk_le hk_comp hB_poly hB_comp hB_ge
    hβ_in_comp hβ_cap_poly hβ_cap_comp hβ_le hrounds_poly hrounds_comp
    (fastRecoverAlg k β_in B β_cap) Adv hAdv_upd ht_adv hAdv_time
  refine whiteBoxWinProb_negligible_of_collision (fastRecoverAlg k β_in B β_cap) Adv
    (SparseRecoveryQ k) hAdv_upd hcoll fun n A s i hi_lt hslen hvalid hnotQ ↦ ?_
  let pref := s.take (i + 1)
  let x := streamVec pref
  have hxb : InEntryBound (β_in n) x := hvalid (i + 1) (by omega)
  have hst_fold : ((fastRecoverAlg k β_in B β_cap).toCslibAlg n A).state pref =
      (pref.foldl pronyUpdate 0, pref.foldl (sisVecUpdate A) 0) := by
    have hgen : ∀ (l : List (TurnstileUpdate n))
        (st₁ : Fin (2 * k n) → ZMod (pronyPrime n (β_in n)))
        (st₂ : Fin (vecSketchRows k n) →
          ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))),
        l.foldl (fun st u ↦ (pronyUpdate st.1 u, sisVecUpdate A st.2 u)) (st₁, st₂) =
        (l.foldl pronyUpdate st₁, l.foldl (sisVecUpdate A) st₂) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons u us ih => intro st₁ st₂; exact ih _ _
    exact hgen pref 0 0
  have hrun : ((fastRecoverAlg k β_in B β_cap).toCslibAlg n A).run pref =
      let yStar := (pronyStreamAlg n (k n) (β_in n)).run pref
      if IsKSparse (k n) yStar ∧ InEntryBound (β_in n) yStar ∧
          ajtaiHash A yStar = ajtaiHash A x then
        some yStar
      else none := by
    change (fastRecoverAlg k β_in B β_cap).query n A
        (((fastRecoverAlg k β_in B β_cap).toCslibAlg n A).state pref) = _
    rw [hst_fold, sisVecUpdate_foldl_eq]
    rfl
  rw [SparseRecoveryQ, hrun] at hnotQ
  dsimp only at hnotQ
  by_cases hxs : IsKSparse (k n) x
  · have hprony : (pronyStreamAlg n (k n) (β_in n)).run pref = x :=
      thm_fast n (k n) (β_in n) pref hxb hxs
    rw [hprony, ite_eq_left ⟨hxs, hxb, rfl⟩, ite_eq_left hxs] at hnotQ
    exact absurd rfl hnotQ
  · rw [ite_eq_right hxs] at hnotQ
    let yStar := (pronyStreamAlg n (k n) (β_in n)).run pref
    by_cases hok : IsKSparse (k n) yStar ∧ InEntryBound (β_in n) yStar ∧
        ajtaiHash A yStar = ajtaiHash A x
    · have hyne : yStar ≠ x := fun h ↦ hxs (h ▸ hok.1)
      exact ⟨yStar, hok.2.1, hok.1, hyne, hok.2.2.symm⟩
    · rw [ite_eq_right hok] at hnotQ
      exact absurd rfl hnotQ

/-- **Theorem 1.2 (`thm:k-rec-1`, `main.tex:498-501`)**: For any polytime sparsity schedule
`k(n) ≤ n` satisfying `k(n) ≥ a · n^c / log n` (in particular any `k(n) ≥ n^c`) for constants
`c, a > 0`, Algorithm 2 (`fastRecoverAlg`) achieves `Õ(k(n))`-bit space, `poly(n)` recovery, and
white-box robustness against `o(n^{k(n)})`-time adversaries under Assumption 2.3. -/
theorem thm_k_rec_1
    (hAsm : Assumption2_3)
    {k β_in rounds : ℕ → ℕ}
    {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hk_le : ∀ n, k n ≤ n)
    (hk_lb : ∀ᶠ (n : ℕ) in atTop, a * (n : ℝ) ^ c / Real.log n ≤ (k n : ℝ))
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hβ_in_poly : PolynomiallyBounded β_in)
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encNat)
    (hrounds_poly : PolynomiallyBounded rounds)
    (hrounds_comp : ComputableInPolyTime rounds encUnary encUnary) :
    ∃ (B β_cap : ℕ → ℕ) (space : ℕ → ℕ),
      IsTildeO space (fun n ↦ k n + 1) ∧
      (∀ n m, (fastRecoverAlg k β_in B β_cap).SpaceLE n m (space n)) ∧
      ∀ (Adv : WhiteBoxAdversary
          (fun n ↦ Matrix (Fin (vecSketchRows k n)) (Fin n)
            (ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
          (fun n ↦ (Fin (2 * k n) → ZMod (pronyPrime n (β_in n))) ×
            (Fin (vecSketchRows k n) → ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
          (fun _ ↦ PUnit) TurnstileUpdate (fun n ↦ Option (Fin n → ℤ)))
        (_hAdv_upd : ∀ n O hist u, u ∈ (ProbComp.eval (Adv n O hist)).support →
          |u.delta| ≤ (β_in n : ℤ))
        (t_adv : ℕ → ℕ)
        (_ht_adv : ∀ c' : ℝ, 0 < c' → ∀ᶠ (n : ℕ) in atTop,
          (t_adv n : ℝ) ≤ c' * (n : ℝ) ^ (k n))
        (_hAdv_time : ComputesInTimeOn
          (encStreamSISOracle (vecSketchRows k)
            (fun n ↦ (vecSISParams B β_cap).q (vecSketchRows k n)))
          (encList (encPair encUnary encIntBin))
          (fun p ↦ t_adv p.1)
          (fun p ↦ (List.map encodeTurnstileUpdate) <$>
            whiteBoxStreamGen (fastRecoverAlg k β_in B β_cap) Adv rounds p.1 p.2)),
        Negligible (whiteBoxWinProb (fastRecoverAlg k β_in B β_cap) Adv rounds
          (fun n ↦ StreamInEntryBound (β_in n)) (SparseRecoveryQ k)) := by
  obtain ⟨CB, EB, hCB⟩ := exists_poly_inv_of_rpow_div_log hc ha hk_lb
  obtain ⟨Cβ, Eβ, hCβ⟩ := polynomiallyBounded_iff_le.mp hβ_in_poly
  let B : ℕ → ℕ := fun κ ↦ CB * (κ + 1) ^ EB
  let β_cap : ℕ → ℕ := fun κ ↦ Cβ * (B κ + 1) ^ Eβ
  have hB_poly : PolynomiallyBounded B :=
    (PolynomiallyBounded.const CB).mul ((PolynomiallyBounded.id.add (.const 1)).pow EB)
  have hB_comp : ComputableInPolyTime B encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const CB)
      ((ComputableInPolyTime.unary_pow EB).comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
          (ComputableInPolyTime.const 1)))
  have hβ_cap_poly : PolynomiallyBounded β_cap :=
    (PolynomiallyBounded.const Cβ).mul ((hB_poly.add (.const 1)).pow Eβ)
  have hβ_cap_comp : ComputableInPolyTime β_cap encUnary encNat := by
    have hB1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hB_comp (ComputableInPolyTime.const 1))
    have hpow := ComputableInPolyTime.intBin_pow'
      (ComputableInPolyTime.intBin_natCast.comp hB1) (ComputableInPolyTime.const Eβ)
    have hnat := ComputableInPolyTime.intBin_toNat.comp hpow
    refine (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const Cβ) hnat).of_enc_eq
      fun κ ↦ by
        simp only [β_cap, Function.comp_apply, ← Int.natCast_pow, Int.toNat_natCast]
  have hβ_le : ∀ κ n, n ≤ B κ → β_in n ≤ β_cap κ := fun κ n hn ↦
    (hCβ n).trans (Nat.mul_le_mul_left Cβ (Nat.pow_le_pow_left (by omega) Eβ))
  refine ⟨B, β_cap,
    fun n ↦ 2 * k n * Nat.clog 2 (pronyPrime n (β_in n)) +
      vecSketchRows k n * Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n)),
    fastRecoverAlg_space_isTildeO hk_le hβ_in_poly hB_poly hβ_cap_poly,
    fastRecoverAlg_spaceLE k β_in B β_cap,
    fun Adv hAdv_upd t_adv ht_adv hAdv_time ↦
      fastRecover_whiteBox_robust hAsm hk_le hk_comp hB_poly hB_comp hCB hβ_in_comp
        hβ_cap_poly hβ_cap_comp hβ_le hrounds_poly hrounds_comp Adv hAdv_upd ht_adv hAdv_time⟩

end FastVectorRecovery

/-! ### Part 3: Algorithm 3 (`alg:est`), Theorem 3.4, and Informal `ℓ₀` Estimation -/

section EstimateL0

/-- Exact integer floor `⌊n^{a / b}⌋` computed via descending scan over `{0, ..., n}` for
`0 < a < b`. -/
def natRootPow (a b n : ℕ) : ℕ :=
  (((List.range (n + 1)).map fun i ↦ n - i).find? fun m ↦ decide (m ^ b ≤ n ^ a)).getD 0

theorem natRootPow_eq_floor {a b : ℕ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    natRootPow a b n = Nat.floor ((n : ℝ) ^ ((a : ℝ) / (b : ℝ))) := by
  have hb_pos : 0 < b := lt_trans ha hab
  have hiff : ∀ m : ℕ, m ≤ Nat.floor ((n : ℝ) ^ ((a : ℝ) / (b : ℝ))) ↔ m ^ b ≤ n ^ a := by
    intro m
    rw [Nat.le_floor_iff (by positivity)]
    have hpow : (m : ℝ) ≤ (n : ℝ) ^ ((a : ℝ) / (b : ℝ)) ↔
        (m : ℝ) ^ b ≤ ((n : ℝ) ^ ((a : ℝ) / (b : ℝ))) ^ b := by
      constructor
      · intro h; exact pow_le_pow_left₀ (Nat.cast_nonneg m) h b
      · intro h
        by_contra hlt
        push Not at hlt
        exact not_lt_of_ge h (pow_lt_pow_left₀ hlt (by positivity) hb_pos.ne')
    rw [hpow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n),
      div_mul_cancel₀ _ (by exact_mod_cast hb_pos.ne' : (b : ℝ) ≠ 0), Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  let target := Nat.floor ((n : ℝ) ^ ((a : ℝ) / (b : ℝ)))
  have htarget_le : target ≤ n := by
    by_cases hn0 : n = 0
    · subst hn0
      have hzero : ((0 : ℕ) : ℝ) ^ ((a : ℝ) / (b : ℝ)) = 0 := by
        rw [Nat.cast_zero, Real.zero_rpow (by positivity)]
      dsimp only [target]
      rw [hzero]
      simp
    · have h1 : (n : ℝ) ^ ((a : ℝ) / (b : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
          ((div_le_one (by exact_mod_cast hb_pos)).mpr (by exact_mod_cast hab.le))
      rw [Real.rpow_one] at h1
      exact Nat.floor_le_of_le h1
  have hfind : (((List.range (n + 1)).map fun i ↦ n - i).find? fun m ↦ decide (m ^ b ≤ n ^ a)) =
      some target := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [(hiff target).mp le_rfl], n - target, by simp,
      by simp only [List.getElem_map, List.getElem_range]; omega, fun j hj ↦ ?_⟩
    simp only [List.getElem_map, List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not]
    intro hle
    have := (hiff (n - j)).mpr hle
    omega
  rw [natRootPow, hfind]
  rfl

theorem computableInPolyTime_natRootPow (a b : ℕ) :
    ComputableInPolyTime (natRootPow a b) encUnary encUnary := by
  have hid := ComputableInPolyTime.id' (encIn := encUnary)
  have hcands : ComputableInPolyTime (fun n : ℕ ↦ (List.range (n + 1)).map fun i ↦ n - i)
      encUnary (encList encUnary) := by
    have hsub : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 - p.2)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_sub' (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.mapWithInput (f := fun n i ↦ n - i)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' hid (ComputableInPolyTime.const 1))) hsub
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.2 ^ b ≤ p.1 ^ a))
      (encPair encUnary encUnary) encBool := by
    have hp := ComputableInPolyTime.id' (encIn := encPair encUnary encUnary)
    have hmb := ComputableInPolyTime.intBin_pow'
      (ComputableInPolyTime.intBin_natCast_unary.comp hp.snd') (ComputableInPolyTime.const b)
    have hna := ComputableInPolyTime.intBin_pow'
      (ComputableInPolyTime.intBin_natCast_unary.comp hp.fst') (ComputableInPolyTime.const a)
    exact (ComputableInPolyTime.intBin_le' hmb hna).of_enc_eq fun p ↦ by
      congr 1
      simp only [Function.comp_apply, decide_eq_decide]
      exact_mod_cast Iff.rfl
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun n m ↦ decide (m ^ b ≤ n ^ a)) hcands htest
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : ℕ) (m : ℕ) ↦ m) hfind (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.snd encUnary encUnary)
  refine helim.of_enc_eq fun n ↦ ?_
  dsimp only [natRootPow]
  cases (((List.range (n + 1)).map fun i ↦ n - i).find? fun m ↦ decide (m ^ b ≤ n ^ a)) <;> rfl

/-- Sparsity threshold `k_ε(n) = ⌊n^{1 - ε}⌋` for rational `ε ∈ (0, 1)`. -/
def l0Threshold (ε : ℚ) (n : ℕ) : ℕ :=
  natRootPow (ε.den - ε.num.toNat) ε.den n

theorem l0Threshold_eq_floor {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    l0Threshold ε n = Nat.floor ((n : ℝ) ^ (1 - (ε : ℝ))) := by
  have hnum_pos : 0 < ε.num := Rat.num_pos.mpr hε0
  have hnum_lt : ε.num < (ε.den : ℤ) := by
    have h1 : (ε : ℝ) < 1 := by exact_mod_cast hε1
    rw [Rat.cast_def, div_lt_one (by exact_mod_cast ε.pos)] at h1
    exact_mod_cast h1
  have htoNat : (ε.num.toNat : ℤ) = ε.num := Int.toNat_of_nonneg hnum_pos.le
  have ha_pos : 0 < ε.den - ε.num.toNat := by omega
  have hab : ε.den - ε.num.toNat < ε.den := by omega
  have hrat : (((ε.den - ε.num.toNat : ℕ) : ℝ) / (ε.den : ℝ)) = 1 - (ε : ℝ) := by
    rw [Nat.cast_sub (by omega), Rat.cast_def]
    have hnum_R : (ε.num.toNat : ℝ) = (ε.num : ℝ) := by exact_mod_cast htoNat
    have hden_ne : (ε.den : ℝ) ≠ 0 := by exact_mod_cast ε.pos.ne'
    rw [hnum_R]
    field_simp [hden_ne]
  rw [l0Threshold, natRootPow_eq_floor ha_pos hab n, hrat]

theorem l0Threshold_le (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    l0Threshold ε n ≤ n := by
  rw [l0Threshold_eq_floor hε0 hε1 n]
  by_cases hn0 : n = 0
  · subst hn0
    have hpos : (0 : ℝ) < 1 - (ε : ℝ) := by
      have : (ε : ℝ) < 1 := by exact_mod_cast hε1
      linarith
    simp [Real.zero_rpow hpos.ne']
  · have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε0
    have h1 : (n : ℝ) ^ (1 - (ε : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
        (by linarith)
    rw [Real.rpow_one] at h1
    exact Nat.floor_le_of_le h1

/-- Multiplicative `n^ε`-approximation correctness predicate for `ℓ₀`-norm estimation
(Theorem 3.4, `main.tex:705-707`): for `n ≥ 1`, `out ≤ ℓ₀(x) ≤ n^ε · out` (exact for `n = 0`). -/
@[expose] def L0ApproxQ (ε : ℚ) (n : ℕ) (s : List (TurnstileUpdate n)) (out : ℕ) : Prop :=
  (out : ℝ) ≤ (vecL0 (streamVec s) : ℝ) ∧
    (vecL0 (streamVec s) : ℝ) ≤ (max 1 n : ℝ) ^ (ε : ℝ) * (out : ℝ)

/-- **Algorithm 3 (`alg:est`, `Estimate-L0`)**: calls Algorithm 2 (`fastRecoverAlg`) with sparsity
threshold `k_ε(n) = ⌊n^{1 - ε}⌋`; returns `vecL0 y*` when `Fast-Recover` returns `some y*`, and
returns `k_ε(n) + 1` (satisfying `n^{1-ε} < k_ε(n) + 1 ≤ ℓ₀(x) ≤ n`) when `Fast-Recover` returns
`none`. -/
def estimateL0Alg (ε : ℚ) (β_in B β_cap : ℕ → ℕ) :
    WhiteBoxStreamingAlg
      (fun n ↦ Matrix (Fin (vecSketchRows (l0Threshold ε) n)) (Fin n)
        (ZMod ((vecSISParams B β_cap).q (vecSketchRows (l0Threshold ε) n))))
      (fun n ↦ (Fin (2 * l0Threshold ε n) → ZMod (pronyPrime n (β_in n))) ×
        (Fin (vecSketchRows (l0Threshold ε) n) →
          ZMod ((vecSISParams B β_cap).q (vecSketchRows (l0Threshold ε) n))))
      (fun _ ↦ PUnit) TurnstileUpdate (fun _ ↦ ℕ) where
  init n := (fastRecoverAlg (l0Threshold ε) β_in B β_cap).init n
  step n A st u r := (fastRecoverAlg (l0Threshold ε) β_in B β_cap).step n A st u r
  query n A st :=
    match (fastRecoverAlg (l0Threshold ε) β_in B β_cap).query n A st with
    | some y => vecL0 y
    | none => l0Threshold ε n + 1

/-- Executable `poly(n)` query function for Algorithm 3 (`alg:est`). -/
def estimateL0QueryList (ε : ℚ) (n β p q : ℕ) (Arows : List (List ℕ)) (syns vList : List ℕ) : ℕ :=
  let k := l0Threshold ε n
  match fastRecoverQueryList n k β p q Arows syns vList with
  | some y => (y.filter fun c ↦ !decide (c = 0)).length
  | none => k + 1

theorem computableInPolyTime_estimateL0QueryList (ε : ℚ) :
    ComputableInPolyTime
      (fun inp : (((ℕ × ℕ) × ℕ) × ℕ) × (List (List ℕ) × (List ℕ × List ℕ)) ↦
        estimateL0QueryList ε inp.1.1.1.1 inp.1.1.1.2 inp.1.1.2 inp.1.2
          inp.2.1 inp.2.2.1 inp.2.2.2)
      (encPair (encPair (encPair (encPair encUnary encNat) encNat) encNat)
        (encPair (encList (encList encNat)) (encPair (encList encNat) (encList encNat))))
      encUnary := by
  let encIn := encPair (encPair (encPair (encPair encUnary encNat) encNat) encNat)
    (encPair (encList (encList encNat)) (encPair (encList encNat) (encList encNat)))
  have hi := ComputableInPolyTime.id' (encIn := encIn)
  have hn := hi.fst'.fst'.fst'.fst'
  have hk := (computableInPolyTime_natRootPow (ε.den - ε.num.toNat) ε.den).comp hn
  have hβ := hi.fst'.fst'.fst'.snd'
  have hp := hi.fst'.fst'.snd'
  have hq := hi.fst'.snd'
  have hres := computableInPolyTime_fastRecoverQueryList.comp
    (((((hn.prod hk).prod hβ).prod hp).prod hq).prod hi.snd')
  have hnot0 : ComputableInPolyTime (fun c : ℤ ↦ !decide (c = 0)) encIntBin encBool :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) Bool.not).comp
      ComputableInPolyTime.intBin_isZero
  have hnnz : ComputableInPolyTime
      (fun a : ((((ℕ × ℕ) × ℕ) × ℕ) × (List (List ℕ) × (List ℕ × List ℕ))) × List ℤ ↦
        (a.2.filter fun c ↦ !decide (c = 0)).length)
      (encPair encIn (encList encIntBin)) encUnary :=
    ((ComputableInPolyTime.length_list encIntBin).comp (ComputableInPolyTime.filter hnot0)).comp
      (ComputableInPolyTime.snd _ _)
  have hk1 := ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1)
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : (((ℕ × ℕ) × ℕ) × ℕ) × (List (List ℕ) × (List ℕ × List ℕ))) (y : List ℤ) ↦
      (y.filter fun c ↦ !decide (c = 0)).length) hres hk1 hnnz
  refine helim.of_enc_eq fun inp ↦ ?_
  dsimp only [estimateL0QueryList, l0Threshold, Function.comp_apply]
  generalize fastRecoverQueryList inp.1.1.1.1 (natRootPow (ε.den - ε.num.toNat) ε.den inp.1.1.1.1)
    inp.1.1.1.2 inp.1.1.2 inp.1.2 inp.2.1 inp.2.2.1 inp.2.2.2 = res
  cases res <;> rfl

/-- **Theorem 3.4 (`main.tex:705-707`) and Informal `ℓ₀` Theorem (`main.tex:527-529`)**:
Under Assumption 2.3 (`Assumption2_3`), for every rational constant `0 < ε < 1`, Algorithm 3
(`estimateL0Alg`) achieves an `n^ε`-multiplicative approximation to `ℓ₀(x)` using
`Õ(n^{1 - ε})` bits of space and `poly(n)` recovery time
(`computableInPolyTime_estimateL0QueryList`), robust against every `o(n^{⌊n^{1 - ε}⌋})`-time
white-box adversary. -/
theorem estimateL0_whiteBox_robust
    (hAsm : Assumption2_3)
    {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {β_in rounds : ℕ → ℕ}
    (hβ_in_poly : PolynomiallyBounded β_in)
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encNat)
    (hrounds_poly : PolynomiallyBounded rounds)
    (hrounds_comp : ComputableInPolyTime rounds encUnary encUnary) :
    ∃ (B β_cap : ℕ → ℕ) (space : ℕ → ℕ),
      IsTildeO space (fun n ↦ l0Threshold ε n + 1) ∧
      (∀ n m, (estimateL0Alg ε β_in B β_cap).SpaceLE n m (space n)) ∧
      ∀ (Adv : WhiteBoxAdversary
          (fun n ↦ Matrix (Fin (vecSketchRows (l0Threshold ε) n)) (Fin n)
            (ZMod ((vecSISParams B β_cap).q (vecSketchRows (l0Threshold ε) n))))
          (fun n ↦ (Fin (2 * l0Threshold ε n) → ZMod (pronyPrime n (β_in n))) ×
            (Fin (vecSketchRows (l0Threshold ε) n) →
              ZMod ((vecSISParams B β_cap).q (vecSketchRows (l0Threshold ε) n))))
          (fun _ ↦ PUnit) TurnstileUpdate (fun _ ↦ ℕ))
        (_hAdv_upd : ∀ n O hist u, u ∈ (ProbComp.eval (Adv n O hist)).support →
          |u.delta| ≤ (β_in n : ℤ))
        (t_adv : ℕ → ℕ)
        (_ht_adv : ∀ c' : ℝ, 0 < c' → ∀ᶠ (n : ℕ) in atTop,
          (t_adv n : ℝ) ≤ c' * (n : ℝ) ^ (l0Threshold ε n))
        (_hAdv_time : ComputesInTimeOn
          (encStreamSISOracle (vecSketchRows (l0Threshold ε))
            (fun n ↦ (vecSISParams B β_cap).q (vecSketchRows (l0Threshold ε) n)))
          (encList (encPair encUnary encIntBin))
          (fun p ↦ t_adv p.1)
          (fun p ↦ (List.map encodeTurnstileUpdate) <$>
            whiteBoxStreamGen (estimateL0Alg ε β_in B β_cap) Adv rounds p.1 p.2)),
        Negligible (whiteBoxWinProb (estimateL0Alg ε β_in B β_cap) Adv rounds
          (fun n ↦ StreamInEntryBound (β_in n)) (L0ApproxQ ε)) := by
  classical
  let k := l0Threshold ε
  have hk_le : ∀ n, k n ≤ n := l0Threshold_le ε hε0 hε1
  have hk_comp : ComputableInPolyTime k encUnary encUnary :=
    computableInPolyTime_natRootPow (ε.den - ε.num.toNat) ε.den
  have h1mε_pos : (0 : ℝ) < 1 - (ε : ℝ) := by
    have : (ε : ℝ) < 1 := by exact_mod_cast hε1
    linarith
  have hk_lb : ∀ᶠ (n : ℕ) in atTop,
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 - (ε : ℝ)) / Real.log n ≤ (k n : ℝ) := by
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - (ε : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop h1mε_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (3 : ℕ), htend.eventually_ge_atTop 2] with n hn3 hge2
    have hlog_ge1 : (1 : ℝ) ≤ Real.log n := by
      have h1 : Real.exp 1 ≤ (n : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
    have hfl : (n : ℝ) ^ (1 - (ε : ℝ)) - 1 < (k n : ℝ) := by
      rw [show k n = Nat.floor ((n : ℝ) ^ (1 - (ε : ℝ))) from l0Threshold_eq_floor hε0 hε1 n]
      exact Nat.sub_one_lt_floor _
    have hhalf : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - (ε : ℝ)) ≤ (n : ℝ) ^ (1 - (ε : ℝ)) - 1 := by linarith
    have hdiv : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - (ε : ℝ)) / Real.log n ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 - (ε : ℝ)) :=
      div_le_self (by positivity) hlog_ge1
    linarith
  obtain ⟨CB, EB, hCB⟩ := exists_poly_inv_of_rpow_div_log h1mε_pos (by norm_num) hk_lb
  obtain ⟨Cβ, Eβ, hCβ⟩ := polynomiallyBounded_iff_le.mp hβ_in_poly
  let B : ℕ → ℕ := fun κ ↦ CB * (κ + 1) ^ EB
  let β_cap : ℕ → ℕ := fun κ ↦ Cβ * (B κ + 1) ^ Eβ
  have hB_poly : PolynomiallyBounded B :=
    (PolynomiallyBounded.const CB).mul ((PolynomiallyBounded.id.add (.const 1)).pow EB)
  have hB_comp : ComputableInPolyTime B encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const CB)
      ((ComputableInPolyTime.unary_pow EB).comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
          (ComputableInPolyTime.const 1)))
  have hβ_cap_poly : PolynomiallyBounded β_cap :=
    (PolynomiallyBounded.const Cβ).mul ((hB_poly.add (.const 1)).pow Eβ)
  have hβ_cap_comp : ComputableInPolyTime β_cap encUnary encNat := by
    have hB1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hB_comp (ComputableInPolyTime.const 1))
    have hpow := ComputableInPolyTime.intBin_pow'
      (ComputableInPolyTime.intBin_natCast.comp hB1) (ComputableInPolyTime.const Eβ)
    have hnat := ComputableInPolyTime.intBin_toNat.comp hpow
    refine (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const Cβ) hnat).of_enc_eq
      fun κ ↦ by
        simp only [β_cap, Function.comp_apply, ← Int.natCast_pow, Int.toNat_natCast]
  have hβ_le : ∀ κ n, n ≤ B κ → β_in n ≤ β_cap κ := fun κ n hn ↦
    (hCβ n).trans (Nat.mul_le_mul_left Cβ (Nat.pow_le_pow_left (by omega) Eβ))
  refine ⟨B, β_cap,
    fun n ↦ 2 * k n * Nat.clog 2 (pronyPrime n (β_in n)) +
      vecSketchRows k n * Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n)),
    fastRecoverAlg_space_isTildeO hk_le hβ_in_poly hB_poly hβ_cap_poly,
    fun n m ↦ by
      have : NeZero (pronyPrime n (β_in n)) := ⟨(pronyPrime_spec n (β_in n)).1.ne_zero⟩
      refine WhiteBoxStreamingAlg.spaceLE_of_card_le _ ?_
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ZMod.card, ZMod.card, pow_add]
      refine Nat.mul_le_mul ?_ ?_
      · calc (pronyPrime n (β_in n)) ^ (2 * k n)
            ≤ (2 ^ Nat.clog 2 (pronyPrime n (β_in n))) ^ (2 * k n) :=
              Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
          _ = 2 ^ (2 * k n * Nat.clog 2 (pronyPrime n (β_in n))) := by
              rw [← pow_mul, Nat.mul_comm]
      · calc ((vecSISParams B β_cap).q (vecSketchRows k n)) ^ (vecSketchRows k n)
            ≤ (2 ^ Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n))) ^
                (vecSketchRows k n) :=
              Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
          _ = 2 ^ (vecSketchRows k n *
                Nat.clog 2 ((vecSISParams B β_cap).q (vecSketchRows k n))) := by
              rw [← pow_mul, Nat.mul_comm],
    fun Adv hAdv_upd t_adv ht_adv hAdv_time ↦ ?_⟩
  have hcoll := whiteBox_no_kSparse_collision hAsm hk_le hk_comp hB_poly hB_comp hCB hβ_in_comp
    hβ_cap_poly hβ_cap_comp hβ_le hrounds_poly hrounds_comp
    (estimateL0Alg ε β_in B β_cap) Adv hAdv_upd ht_adv hAdv_time
  refine whiteBoxWinProb_negligible_of_collision (estimateL0Alg ε β_in B β_cap) Adv
    (L0ApproxQ ε) hAdv_upd hcoll fun n A s i hi_lt hslen hvalid hnotQ ↦ ?_
  let pref := s.take (i + 1)
  let x := streamVec pref
  have hxb : InEntryBound (β_in n) x := hvalid (i + 1) (by omega)
  have hst_fold : ((estimateL0Alg ε β_in B β_cap).toCslibAlg n A).state pref =
      (pref.foldl pronyUpdate 0, pref.foldl (sisVecUpdate A) 0) := by
    have hgen : ∀ (l : List (TurnstileUpdate n))
        (st₁ : Fin (2 * l0Threshold ε n) → ZMod (pronyPrime n (β_in n)))
        (st₂ : Fin (vecSketchRows (l0Threshold ε) n) →
          ZMod ((vecSISParams B β_cap).q (vecSketchRows (l0Threshold ε) n))),
        l.foldl (fun st u ↦ (pronyUpdate st.1 u, sisVecUpdate A st.2 u)) (st₁, st₂) =
        (l.foldl pronyUpdate st₁, l.foldl (sisVecUpdate A) st₂) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons u us ih => intro st₁ st₂; exact ih _ _
    exact hgen pref 0 0
  have hfast_run : (fastRecoverAlg k β_in B β_cap).query n A
      (((estimateL0Alg ε β_in B β_cap).toCslibAlg n A).state pref) =
      let yStar := (pronyStreamAlg n (k n) (β_in n)).run pref
      if IsKSparse (k n) yStar ∧ InEntryBound (β_in n) yStar ∧
          ajtaiHash A yStar = ajtaiHash A x then
        some yStar
      else none := by
    rw [hst_fold, sisVecUpdate_foldl_eq]
    rfl
  have hrun : ((estimateL0Alg ε β_in B β_cap).toCslibAlg n A).run pref =
      match (fastRecoverAlg k β_in B β_cap).query n A
        (((estimateL0Alg ε β_in B β_cap).toCslibAlg n A).state pref) with
      | some y => vecL0 y
      | none => k n + 1 := rfl
  rw [L0ApproxQ, hrun, hfast_run] at hnotQ
  dsimp only at hnotQ
  have hge1_pow : (1 : ℝ) ≤ (max 1 n : ℝ) ^ (ε : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast le_max_left 1 n) (by exact_mod_cast hε0.le)
  by_cases hxs : IsKSparse (k n) x
  · have hprony : (pronyStreamAlg n (k n) (β_in n)).run pref = x :=
      thm_fast n (k n) (β_in n) pref hxb hxs
    rw [hprony, ite_eq_left ⟨hxs, hxb, rfl⟩] at hnotQ
    exfalso
    apply hnotQ
    exact ⟨le_rfl, by nlinarith [Nat.cast_nonneg (α := ℝ) (vecL0 x)]⟩
  · let yStar := (pronyStreamAlg n (k n) (β_in n)).run pref
    by_cases hok : IsKSparse (k n) yStar ∧ InEntryBound (β_in n) yStar ∧
        ajtaiHash A yStar = ajtaiHash A x
    · have hyne : yStar ≠ x := fun h ↦ hxs (h ▸ hok.1)
      exact ⟨yStar, hok.2.1, hok.1, hyne, hok.2.2.symm⟩
    · rw [ite_eq_right hok] at hnotQ
      exfalso
      apply hnotQ
      have hgt : k n < vecL0 x := Nat.lt_of_not_le hxs
      have hle_n : vecL0 x ≤ n := by simpa [Fintype.card_fin] using vecL0_le_card x
      have hn_pos : 1 ≤ n := by omega
      have hmax_eq : (max 1 n : ℝ) = (n : ℝ) :=
        max_eq_right (by exact_mod_cast hn_pos)
      have hlow : ((k n + 1 : ℕ) : ℝ) ≤ (vecL0 x : ℝ) := by exact_mod_cast hgt
      have hhigh : (vecL0 x : ℝ) ≤ (max 1 n : ℝ) ^ (ε : ℝ) * ((k n + 1 : ℕ) : ℝ) := by
        rw [hmax_eq]
        have hlt_fl : (n : ℝ) ^ (1 - (ε : ℝ)) < ((k n + 1 : ℕ) : ℝ) := by
          rw [show k n = Nat.floor ((n : ℝ) ^ (1 - (ε : ℝ))) from
            l0Threshold_eq_floor hε0 hε1 n]
          push_cast
          exact Nat.lt_floor_add_one _
        have hn_eq : (n : ℝ) = (n : ℝ) ^ (ε : ℝ) * (n : ℝ) ^ (1 - (ε : ℝ)) := by
          rw [← Real.rpow_add (by exact_mod_cast hn_pos : (0 : ℝ) < n)]
          simp
        have hvec_le : (vecL0 x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_n
        have hpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ (ε : ℝ) := by positivity
        calc (vecL0 x : ℝ) ≤ (n : ℝ) := hvec_le
          _ = (n : ℝ) ^ (ε : ℝ) * (n : ℝ) ^ (1 - (ε : ℝ)) := hn_eq
          _ ≤ (n : ℝ) ^ (ε : ℝ) * ((k n + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hlt_fl.le hpow_nn
      exact ⟨hlow, hhigh⟩

end EstimateL0

/-! ### Part 4: Concrete Non-Degenerate Joint-Hypothesis Witness -/

section NonVacuity

/-- Concrete non-degenerate instantiation showing that the standing hypotheses of Theorems 1.2,
3.1, 3.3, and 3.4 are jointly satisfiable on nontrivial parameters (`ε = 1/2`, `k(n) = ⌊√n⌋`,
`β_in(n) = n + 1`, `rounds(n) = n + 1`). -/
theorem vectorRecovery_hypotheses_nonvacuous :
    (0 : ℚ) < (1 / 2 : ℚ) ∧ (1 / 2 : ℚ) < 1 ∧
    (∀ n, l0Threshold (1 / 2 : ℚ) n ≤ n) ∧
    l0Threshold (1 / 2 : ℚ) 16 = 4 ∧
    ComputableInPolyTime (l0Threshold (1 / 2 : ℚ)) encUnary encUnary ∧
    PolynomiallyBounded (fun n ↦ n + 1) ∧
    ComputableInPolyTime (fun n ↦ n + 1) encUnary encNat ∧
    ComputableInPolyTime (fun n ↦ n + 1) encUnary encUnary := by
  have h0 : (0 : ℚ) < (1 / 2 : ℚ) := by norm_num
  have h1 : (1 / 2 : ℚ) < 1 := by norm_num
  refine ⟨h0, h1, l0Threshold_le (1 / 2 : ℚ) h0 h1, ?_,
    computableInPolyTime_natRootPow _ _,
    PolynomiallyBounded.id.add (.const 1),
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
        (ComputableInPolyTime.const 1)),
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.const 1)⟩
  rw [l0Threshold_eq_floor h0 h1 16]
  have h16 : ((16 : ℕ) : ℝ) ^ (1 - ((1 / 2 : ℚ) : ℝ)) = 4 := by
    have h4 : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
    push_cast
    rw [show (1 : ℝ) - 1 / 2 = (1 / 2 : ℝ) by norm_num, h4, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h16]
  norm_num

end NonVacuity

end

end Papers.arxiv_2307_03529
