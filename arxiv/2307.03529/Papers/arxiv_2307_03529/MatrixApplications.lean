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

public import Papers.arxiv_2307_03529.MatrixRecovery
public import Papers.arxiv_2307_03529.TutteMatching

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications of Low-Rank Matrix Recovery: Rank Decision & Maximum Matching (Section 4.2)

This module formalizes Section 4.2 and Theorem 1.6 (`thm:apps-1`) of Ying Feng and David P.
Woodruff, *"Improved Algorithms for White-Box Adversarial Streams"* (`arXiv:2307.03529`),
unconditionally under Assumption 2.3 (`Assumption2_3`) and standard Lean axioms:

- **Definition 4.4 (`RankDecisionQ`) and Theorem 4.5 (`rankDecision_whiteBox_robust`,
  `rankDecision_fixed_whiteBox_robust`)**: decides whether `rank(A) > k` in `Õ(n k)` bits of space
  against `o(n^{n k})`-time white-box adversaries by wrapping Algorithm 4 (`recoverMatrixAlg`).
- **Definition 4.6 (`MaxMatchingQ`), Theorem 4.7 (`maxMatching_whiteBox_robust`), and Theorem 1.6
  (`thm_apps_1`)**: white-box adversarially robust `Õ(n k')`-bit streaming algorithm returning
  either an exact maximum matching of size `≤ k'` or `none` when `ν(G) > k'`, against
  `o(n^{2 n k'})`-time adversaries via the deterministic unit Tutte matrix (`TutteMatching`).
-/

open Filter Topology
open scoped NNReal ENNReal BigOperators Matrix
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

namespace Papers.arxiv_2307_03529

public section

section RankDecision

/-- **Definition 4.4 (Rank Decision Problem, `main.tex:795-797`)**: given `k(n)` and a turnstile
stream defining an `n × n` integer matrix `A`, determine whether `rank(A) > k(n)`. -/
@[expose] def RankDecisionQ (k : ℕ → ℕ) (n : ℕ) (s : List (TurnstileUpdate (n * n)))
    (out : Bool) : Prop :=
  out = decide (k n < matRank (vecToMat (streamVec s)))

/-- White-box streaming algorithm for the Rank Decision Problem (Theorem 4.5, `main.tex:805`):
runs Algorithm 4 (`recoverMatrixAlg`) with parameter `k` and returns `true` iff Algorithm 4
returns `none` (declaring `rank(A) > k`). -/
noncomputable def rankDecisionAlg (k β_in : ℕ → ℕ) :
    WhiteBoxStreamingAlg
      (MatOracle k β_in)
      (fun n ↦
        (Fin (matSketchRows k n) → ZMod ((matSISParams k β_in).q (matSketchRows k n))) ×
          (Fin (matRIPRows k n) → ZMod (matBernMod β_in n)))
      (fun _ ↦ PUnit)
      (fun n ↦ TurnstileUpdate (n * n))
      (fun _ ↦ Bool) where
  init n := (recoverMatrixAlg k β_in).init n
  step n O st u r := (recoverMatrixAlg k β_in).step n O st u r
  query n O st := ((recoverMatrixAlg k β_in).query n O st).isNone

theorem rankDecisionAlg_spaceLE (k β_in : ℕ → ℕ) (n m : ℕ) :
    (rankDecisionAlg k β_in).SpaceLE n m
      (matSketchRows k n * Nat.clog 2 ((matSISParams k β_in).q (matSketchRows k n)) +
        matRIPRows k n * Nat.clog 2 (matBernMod β_in n)) :=
  recoverMatrixAlg_spaceLE k β_in n m

theorem rankDecisionAlg_space_isTildeO {k β_in : ℕ → ℕ}
    (hk_le : ∀ n, k n ≤ n) (hβ : PolynomiallyBounded β_in) :
    IsTildeO
      (fun n ↦
        matSketchRows k n * Nat.clog 2 ((matSISParams k β_in).q (matSketchRows k n)) +
          matRIPRows k n * Nat.clog 2 (matBernMod β_in n))
      (fun n ↦ (n + 1) * (k n + 1)) :=
  recoverMatrixAlg_space_isTildeO hk_le hβ

/-- **Theorem 4.5 (`main.tex:799-801`)**: Under Assumption 2.3 (`Assumption2_3`), `rankDecisionAlg`
solves the Rank Decision Problem using `Õ(n (k(n) + 1))` bits of space (`rankDecisionAlg_spaceLE`,
`rankDecisionAlg_space_isTildeO`) and is robust against every `o(n^{n k(n)})`-time white-box
adversary in the random oracle model. -/
theorem rankDecision_whiteBox_robust
    (hAsm : Assumption2_3)
    {k β_in rounds : ℕ → ℕ}
    (hk_mono : Monotone k)
    (hk_le : ∀ n, k n ≤ n)
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hβ_in_poly : PolynomiallyBounded β_in)
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encUnary)
    (hrounds_poly : PolynomiallyBounded rounds)
    (hrounds_comp : ComputableInPolyTime rounds encUnary encUnary)
    (Adv : WhiteBoxAdversary
      (MatOracle k β_in)
      (fun n ↦
        (Fin (matSketchRows k n) → ZMod ((matSISParams k β_in).q (matSketchRows k n))) ×
          (Fin (matRIPRows k n) → ZMod (matBernMod β_in n)))
      (fun _ ↦ PUnit)
      (fun n ↦ TurnstileUpdate (n * n))
      (fun _ ↦ Bool))
    (hAdv_upd : ∀ n O hist u, u ∈ (ProbComp.eval (Adv n O hist)).support →
      |u.delta| ≤ (β_in n : ℤ))
    {t_adv : ℕ → ℕ}
    (ht_adv : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop,
      (t_adv n : ℝ) ≤ c * (n : ℝ) ^ (n * k n))
    (hAdv_time : ComputesInTimeOn (encMatOracle k β_in)
      (encList (encPair encUnary encIntBin))
      (fun p ↦ t_adv p.1)
      (fun p ↦ (List.map encodeTurnstileUpdate) <$>
        whiteBoxStreamGen (rankDecisionAlg k β_in) Adv rounds p.1 p.2)) :
    Negligible (whiteBoxWinProb (rankDecisionAlg k β_in) Adv rounds
      (fun n ↦ StreamInEntryBound (β_in n)) (RankDecisionQ k)) := by
  have hcoll := whiteBox_no_lowRank_collision_gen hAsm hk_mono hk_le hk_comp hβ_in_poly hβ_in_comp
    hrounds_poly hrounds_comp
    (whiteBoxStreamGen (rankDecisionAlg k β_in) Adv rounds)
    (fun n O s hs ↦ by
      obtain ⟨hl, hu⟩ := whiteBoxStreamGen_length_and_mem (rankDecisionAlg k β_in) Adv rounds
        (fun n u ↦ |u.delta| ≤ (β_in n : ℤ)) hAdv_upd n O s hs
      exact ⟨hl.le, hu⟩)
    (isLittleOOf_two_pow_matSketchRows ht_adv) hAdv_time
  have hrip_neg : Negligible fun n ↦
      (rounds n : ℝ≥0) * Real.toNNReal (Real.exp (-(n : ℝ))) :=
    negligible_exp_neg.polynomiallyBounded_mul hrounds_poly
  refine negligible_of_le (hrip_neg.add hcoll) fun n ↦
    whiteBoxWinProb_le_rip_add_collision (rankDecisionAlg k β_in) Adv
      (fun n ↦ StreamInEntryBound (β_in n)) (RankDecisionQ k)
      (fun _ l ↦ vecToMat (streamVec l))
      (fun m O s i hi hslen hRIP hvalid hfail ↦ by
        have hXb : MatInEntryBound (β_in m) (vecToMat (streamVec (s.take (i + 1)))) := by
          rw [matInEntryBound_iff_matToVec, matToVec_vecToMat]
          exact hvalid (i + 1) (by omega)
        have hsound := recoverMatrixAlg_sound_of_isMatRIP (k := k) (β_in := β_in) hRIP hXb
        refine hsound.resolve_left fun hrec ↦ hfail ?_
        have hrun_eq : ((rankDecisionAlg k β_in).toCslibAlg m O).run (s.take (i + 1)) =
            (((recoverMatrixAlg k β_in).toCslibAlg m O).run (s.take (i + 1))).isNone := rfl
        rw [RankDecisionQ, hrun_eq, hrec]
        by_cases hle : matRank (vecToMat (streamVec (s.take (i + 1)))) ≤ k m
        · have hnot : ¬ k m < matRank (vecToMat (streamVec (s.take (i + 1)))) := by omega
          simp [hle, hnot]
        · have hgt : k m < matRank (vecToMat (streamVec (s.take (i + 1)))) := by omega
          simp [hle, hgt])
      (fun m O s hs ↦ (whiteBoxStreamGen_length_and_mem (rankDecisionAlg k β_in) Adv rounds
        (fun m u ↦ |u.delta| ≤ (β_in m : ℤ)) hAdv_upd m O s hs).1)
      n

/-- Fixed-parameter corollary of Theorem 4.5 (`main.tex:543-545`, `main.tex:799-801`) for any
constant integer parameter `k₀ : ℕ`. -/
theorem rankDecision_fixed_whiteBox_robust
    (hAsm : Assumption2_3)
    (k₀ : ℕ)
    {β_in rounds : ℕ → ℕ}
    (hβ_in_poly : PolynomiallyBounded β_in)
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encUnary)
    (hrounds_poly : PolynomiallyBounded rounds)
    (hrounds_comp : ComputableInPolyTime rounds encUnary encUnary) :
    ∃ (space : ℕ → ℕ),
      IsTildeO space (fun n ↦ (n + 1) * (min k₀ n + 1)) ∧
      (∀ n m, (rankDecisionAlg (fun n ↦ min k₀ n) β_in).SpaceLE n m (space n)) ∧
      ∀ (Adv : WhiteBoxAdversary
          (MatOracle (fun n ↦ min k₀ n) β_in)
          (fun n ↦
            (Fin (matSketchRows (fun n ↦ min k₀ n) n) →
              ZMod ((matSISParams (fun n ↦ min k₀ n) β_in).q
                (matSketchRows (fun n ↦ min k₀ n) n))) ×
              (Fin (matRIPRows (fun n ↦ min k₀ n) n) → ZMod (matBernMod β_in n)))
          (fun _ ↦ PUnit)
          (fun n ↦ TurnstileUpdate (n * n))
          (fun _ ↦ Bool))
        (_hAdv_upd : ∀ n O hist u, u ∈ (ProbComp.eval (Adv n O hist)).support →
          |u.delta| ≤ (β_in n : ℤ))
        (t_adv : ℕ → ℕ)
        (_ht_adv : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop,
          (t_adv n : ℝ) ≤ c * (n : ℝ) ^ (n * min k₀ n))
        (_hAdv_time : ComputesInTimeOn (encMatOracle (fun n ↦ min k₀ n) β_in)
          (encList (encPair encUnary encIntBin))
          (fun p ↦ t_adv p.1)
          (fun p ↦ (List.map encodeTurnstileUpdate) <$>
            whiteBoxStreamGen (rankDecisionAlg (fun n ↦ min k₀ n) β_in) Adv rounds p.1 p.2)),
        Negligible (whiteBoxWinProb (rankDecisionAlg (fun n ↦ min k₀ n) β_in) Adv rounds
          (fun n ↦ StreamInEntryBound (β_in n)) (RankDecisionQ (fun _ ↦ k₀))) := by
  let k : ℕ → ℕ := fun n ↦ min k₀ n
  have hk_mono : Monotone k := fun a b hab ↦ min_le_min_left k₀ hab
  have hk_le : ∀ n, k n ≤ n := fun n ↦ min_le_right k₀ n
  have hk_comp : ComputableInPolyTime k encUnary encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.const k₀).prod (ComputableInPolyTime.id' (encIn := encUnary)))
  refine ⟨_, rankDecisionAlg_space_isTildeO hk_le hβ_in_poly,
    rankDecisionAlg_spaceLE k β_in, fun Adv hAdv_upd t_adv ht_adv hAdv_time ↦ ?_⟩
  have hQ_eq : RankDecisionQ (fun _ ↦ k₀) = RankDecisionQ k := by
    funext n s out
    dsimp only [RankDecisionQ, k]
    have hrank_le : matRank (vecToMat (streamVec s)) ≤ n :=
      matRank_le_rows (vecToMat (streamVec s))
    have hiff : k₀ < matRank (vecToMat (streamVec s)) ↔
        min k₀ n < matRank (vecToMat (streamVec s)) :=
      ⟨fun h ↦ lt_of_le_of_lt (min_le_left _ _) h, fun h ↦ by omega⟩
    simp only [hiff]
  rw [hQ_eq]
  exact rankDecision_whiteBox_robust hAsm hk_mono hk_le hk_comp hβ_in_poly hβ_in_comp
    hrounds_poly hrounds_comp Adv hAdv_upd ht_adv hAdv_time

end RankDecision

section MaximumMatching

/-- **Definition 4.6 & Theorem 1.6 (`thm:apps-1`) correctness predicate**: given upper bound
`k'(n)` on the maximum matching size, output an exact maximum matching `some M` of `G` when
`maxMatchingSize G ≤ k'(n)`, and `none` (declaring `ν(G) > k'(n)`) when
`k'(n) < maxMatchingSize G`. -/
@[expose] def MaxMatchingQ (k' : ℕ → ℕ) (n : ℕ) (s : List (GraphEdgeUpdate n))
    (out : Option (Finset (Sym2 (Fin n)))) : Prop :=
  (maxMatchingSize (streamGraph s) ≤ k' n →
    ∃ M, out = some M ∧ IsGraphMatching (streamGraph s) M ∧
      M.card = maxMatchingSize (streamGraph s)) ∧
  (k' n < maxMatchingSize (streamGraph s) → out = none)

/-- **White-box streaming algorithm for Maximum Matching (Theorem 4.7, `main.tex:821-823`)**:
maintains the `Õ(n (k'(n) + 1))`-bit low-rank matrix recovery sketch (Algorithm 4 with rank
threshold `2 k'(n)` and `β_in = 1`) on the deterministic unit Tutte matrix `A'`. At query time,
if Algorithm 4 returns `none` it declares `ν(G) > k'(n)`; otherwise it reconstructs `G` from `A'`
and returns an exact maximum matching of `G` (or `none` if `ν(G) > k'(n)`). -/
noncomputable def maxMatchingAlg (k' : ℕ → ℕ) :
    WhiteBoxStreamingAlg
      (MatOracle (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1))
      (fun n ↦
        (Fin (matSketchRows (fun n ↦ min (2 * k' n) n) n) →
          ZMod ((matSISParams (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1)).q
            (matSketchRows (fun n ↦ min (2 * k' n) n) n))) ×
          (Fin (matRIPRows (fun n ↦ min (2 * k' n) n) n) →
            ZMod (matBernMod (fun _ ↦ 1) n)))
      (fun _ ↦ PUnit)
      GraphEdgeUpdate
      (fun n ↦ Option (Finset (Sym2 (Fin n)))) where
  init n := (recoverMatrixAlg (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1)).init n
  step n O st e _ :=
    (edgeUpdateToMatUpdates e).foldl
      (fun acc u ↦ (recoverMatrixAlg (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1)).step n O acc u ())
      st
  query n O st :=
    match (recoverMatrixAlg (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1)).query n O st with
    | none => none
    | some A' =>
      let G' := graphFromMatrix A'
      let M := (exists_maxMatching G').choose
      if M.card ≤ k' n then some M else none

theorem maxMatchingAlg_spaceLE (k' : ℕ → ℕ) (n m : ℕ) :
    (maxMatchingAlg k').SpaceLE n m
      (matSketchRows (fun n ↦ min (2 * k' n) n) n *
          Nat.clog 2 ((matSISParams (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1)).q
            (matSketchRows (fun n ↦ min (2 * k' n) n) n)) +
        matRIPRows (fun n ↦ min (2 * k' n) n) n * Nat.clog 2 (matBernMod (fun _ ↦ 1) n)) := by
  refine WhiteBoxStreamingAlg.spaceLE_of_card_le _ ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ZMod.card, ZMod.card, pow_add]
  refine Nat.mul_le_mul ?_ ?_
  · calc ((matSISParams (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1)).q
            (matSketchRows (fun n ↦ min (2 * k' n) n) n)) ^
          (matSketchRows (fun n ↦ min (2 * k' n) n) n)
        ≤ (2 ^ Nat.clog 2 ((matSISParams (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1)).q
            (matSketchRows (fun n ↦ min (2 * k' n) n) n))) ^
          (matSketchRows (fun n ↦ min (2 * k' n) n) n) :=
          Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
      _ = 2 ^ (matSketchRows (fun n ↦ min (2 * k' n) n) n *
            Nat.clog 2 ((matSISParams (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1)).q
              (matSketchRows (fun n ↦ min (2 * k' n) n) n))) := by
          rw [← pow_mul, Nat.mul_comm]
  · calc (matBernMod (fun _ ↦ 1) n) ^ (matRIPRows (fun n ↦ min (2 * k' n) n) n)
        ≤ (2 ^ Nat.clog 2 (matBernMod (fun _ ↦ 1) n)) ^
          (matRIPRows (fun n ↦ min (2 * k' n) n) n) :=
          Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
      _ = 2 ^ (matRIPRows (fun n ↦ min (2 * k' n) n) n *
            Nat.clog 2 (matBernMod (fun _ ↦ 1) n)) := by
          rw [← pow_mul, Nat.mul_comm]

theorem maxMatchingAlg_space_isTildeO (k' : ℕ → ℕ) :
    IsTildeO
      (fun n ↦
        matSketchRows (fun n ↦ min (2 * k' n) n) n *
            Nat.clog 2 ((matSISParams (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1)).q
              (matSketchRows (fun n ↦ min (2 * k' n) n) n)) +
          matRIPRows (fun n ↦ min (2 * k' n) n) n * Nat.clog 2 (matBernMod (fun _ ↦ 1) n))
      (fun n ↦ (n + 1) * (k' n + 1)) := by
  obtain ⟨C, d, hC⟩ := recoverMatrixAlg_space_isTildeO
    (k := fun n ↦ min (2 * k' n) n) (β_in := fun _ ↦ 1)
    (fun n ↦ min_le_right _ _) (.const 1)
  refine ⟨2 * C, d, fun n ↦ ?_⟩
  have h1 := hC n
  dsimp only at h1 ⊢
  have hmin : min (2 * k' n) n + 1 ≤ 2 * (k' n + 1) := by
    have : min (2 * k' n) n ≤ 2 * k' n := min_le_left _ _
    omega
  have hprod : C * ((n + 1) * (min (2 * k' n) n + 1)) * (Nat.log2 n + 1) ^ d ≤
      2 * C * ((n + 1) * (k' n + 1)) * (Nat.log2 n + 1) ^ d := by
    have h2 : (n + 1) * (min (2 * k' n) n + 1) ≤ 2 * ((n + 1) * (k' n + 1)) := by nlinarith
    have h3 := Nat.mul_le_mul_right ((Nat.log2 n + 1) ^ d) (Nat.mul_le_mul_left C h2)
    have heq : C * (2 * ((n + 1) * (k' n + 1))) * (Nat.log2 n + 1) ^ d =
        2 * C * ((n + 1) * (k' n + 1)) * (Nat.log2 n + 1) ^ d := by ring
    rwa [heq] at h3
  omega

/-- Executable polynomial-time translation of encoded graph edge updates into encoded matrix
turnstile updates. -/
private def translateEdgeList (n : ℕ) (l : List ((ℕ × ℕ) × ℤ)) : List (ℕ × ℤ) :=
  (List.range (2 * l.length)).map fun t ↦
    let e := l.getD (t / 2) ((0, 0), 0)
    if t % 2 = 0 then
      if e.1.1 < e.1.2 then (e.1.1 * n + e.1.2, e.2)
      else if e.1.2 < e.1.1 then (e.1.2 * n + e.1.1, e.2)
      else (e.1.1 * n + e.1.1, 0)
    else
      if e.1.1 < e.1.2 then (e.1.2 * n + e.1.1, -e.2)
      else if e.1.2 < e.1.1 then (e.1.1 * n + e.1.2, -e.2)
      else (e.1.1 * n + e.1.1, 0)

private theorem translateEdgeList_eq {n : ℕ} (s : List (GraphEdgeUpdate n)) :
    translateEdgeList n (s.map encodeGraphEdgeUpdate) =
      (edgeUpdatesToMatUpdates s).map encodeTurnstileUpdate := by
  have hlen : (translateEdgeList n (s.map encodeGraphEdgeUpdate)).length =
      ((edgeUpdatesToMatUpdates s).map encodeTurnstileUpdate).length := by
    simp [translateEdgeList, edgeUpdatesToMatUpdates_length]
  apply List.ext_getElem hlen
  intro t ht₁ ht₂
  have ht_lt : t < 2 * s.length := by simpa [translateEdgeList] using ht₁
  have hq_lt : t / 2 < s.length := by omega
  have hget_rhs : ((edgeUpdatesToMatUpdates s).map encodeTurnstileUpdate)[t]'ht₂ =
      encodeTurnstileUpdate ((edgeUpdateToMatUpdates (s[t / 2]'hq_lt))[t % 2]'(by
        rw [edgeUpdateToMatUpdates_length]; omega)) := by
    have haux : ∀ (l : List (GraphEdgeUpdate n)) (j : ℕ) (hj : j < 2 * l.length),
        (edgeUpdatesToMatUpdates l)[j]'(by rw [edgeUpdatesToMatUpdates_length]; exact hj) =
          (edgeUpdateToMatUpdates (l[j / 2]'(by omega)))[j % 2]'(by
            rw [edgeUpdateToMatUpdates_length]; omega) := by
      intro l
      induction l with
      | nil => intro j hj; simp at hj
      | cons a as ih =>
        intro j hj
        by_cases hj2 : j < 2
        · have hq0 : j / 2 = 0 := Nat.div_eq_of_lt hj2
          have hr : j % 2 = j := Nat.mod_eq_of_lt hj2
          simp only [edgeUpdatesToMatUpdates_cons]
          rw [List.getElem_append_left (by rw [edgeUpdateToMatUpdates_length]; exact hj2)]
          congr 1 <;> simp [hq0, hr]
        · have hjge : (edgeUpdateToMatUpdates a).length ≤ j := by
            rw [edgeUpdateToMatUpdates_length]; omega
          have hsub := ih (j - 2) (by simp at hj; omega)
          have hq : j / 2 = (j - 2) / 2 + 1 := by omega
          have hr : j % 2 = (j - 2) % 2 := by omega
          have hidx_eq : j - (edgeUpdateToMatUpdates a).length = j - 2 := by
            rw [edgeUpdateToMatUpdates_length]
          simp only [edgeUpdatesToMatUpdates_cons]
          rw [List.getElem_append_right hjge]
          trans (edgeUpdatesToMatUpdates as)[j - 2]'(by
              rw [edgeUpdatesToMatUpdates_length]; simp at hj; omega)
          · congr 1
          · rw [hsub]
            congr 1
            · simp [hq]
            · exact hr.symm
    rw [List.getElem_map]
    exact congrArg encodeTurnstileUpdate (haux s t ht_lt)
  rw [hget_rhs]
  simp only [translateEdgeList, List.getElem_map, List.getElem_range]
  have hgetD : (s.map encodeGraphEdgeUpdate).getD (t / 2) ((0, 0), 0) =
      encodeGraphEdgeUpdate (s[t / 2]'hq_lt) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hq_lt]),
      Option.getD_some, List.getElem_map]
  rw [hgetD]
  let e := s[t / 2]'hq_lt
  have hfin_val : ∀ a b : Fin n, (finProdFinEquiv (a, b)).val = a.val * n + b.val := fun a b ↦ by
    simp [finProdFinEquiv]; ring
  by_cases h1 : e.u < e.v
  · have he_eq : edgeUpdateToMatUpdates e =
        [⟨finProdFinEquiv (e.u, e.v), e.delta⟩, ⟨finProdFinEquiv (e.v, e.u), -e.delta⟩] :=
      edgeUpdateToMatUpdates_of_lt h1
    have h1' : e.u.val < e.v.val := h1
    by_cases hmod : t % 2 = 0
    · have he0 : (edgeUpdateToMatUpdates e)[t % 2]'(by rw [edgeUpdateToMatUpdates_length]; omega) =
          ⟨finProdFinEquiv (e.u, e.v), e.delta⟩ := by simp [he_eq, hmod]
      rw [he0]
      simp [encodeGraphEdgeUpdate_apply, encodeTurnstileUpdate_apply, hmod, h1', hfin_val, e]
    · have hmod1 : t % 2 = 1 := by omega
      have he1 : (edgeUpdateToMatUpdates e)[t % 2]'(by rw [edgeUpdateToMatUpdates_length]; omega) =
          ⟨finProdFinEquiv (e.v, e.u), -e.delta⟩ := by simp [he_eq, hmod1]
      rw [he1]
      simp [encodeGraphEdgeUpdate_apply, encodeTurnstileUpdate_apply, hmod, h1', hfin_val, e]
  · by_cases h2 : e.v < e.u
    · have he_eq : edgeUpdateToMatUpdates e =
          [⟨finProdFinEquiv (e.v, e.u), e.delta⟩, ⟨finProdFinEquiv (e.u, e.v), -e.delta⟩] :=
        edgeUpdateToMatUpdates_of_gt h2
      have h1' : ¬ e.u.val < e.v.val := h1
      have h2' : e.v.val < e.u.val := h2
      by_cases hmod : t % 2 = 0
      · have he0 : (edgeUpdateToMatUpdates e)[t % 2]'(by
            rw [edgeUpdateToMatUpdates_length]; omega) =
            ⟨finProdFinEquiv (e.v, e.u), e.delta⟩ := by simp [he_eq, hmod]
        rw [he0]
        simp [encodeGraphEdgeUpdate_apply, encodeTurnstileUpdate_apply, hmod, h1', h2', hfin_val, e]
      · have hmod1 : t % 2 = 1 := by omega
        have he1 : (edgeUpdateToMatUpdates e)[t % 2]'(by
            rw [edgeUpdateToMatUpdates_length]; omega) =
            ⟨finProdFinEquiv (e.u, e.v), -e.delta⟩ := by simp [he_eq, hmod1]
        rw [he1]
        simp [encodeGraphEdgeUpdate_apply, encodeTurnstileUpdate_apply, hmod, h1', h2', hfin_val, e]
    · have he_eq : edgeUpdateToMatUpdates e =
          [⟨finProdFinEquiv (e.u, e.u), 0⟩, ⟨finProdFinEquiv (e.u, e.u), 0⟩] :=
        edgeUpdateToMatUpdates_of_eq h1 h2
      have h1' : ¬ e.u.val < e.v.val := h1
      have h2' : ¬ e.v.val < e.u.val := h2
      by_cases hmod : t % 2 = 0
      · have he0 : (edgeUpdateToMatUpdates e)[t % 2]'(by
            rw [edgeUpdateToMatUpdates_length]; omega) =
            ⟨finProdFinEquiv (e.u, e.u), 0⟩ := by simp [he_eq, hmod]
        rw [he0]
        simp [encodeGraphEdgeUpdate_apply, encodeTurnstileUpdate_apply, hmod, h1', h2', hfin_val, e]
      · have hmod1 : t % 2 = 1 := by omega
        have he1 : (edgeUpdateToMatUpdates e)[t % 2]'(by
            rw [edgeUpdateToMatUpdates_length]; omega) =
            ⟨finProdFinEquiv (e.u, e.u), 0⟩ := by simp [he_eq, hmod1]
        rw [he1]
        simp [encodeGraphEdgeUpdate_apply, encodeTurnstileUpdate_apply, hmod, h1', h2', hfin_val, e]

private theorem computableInPolyTime_translateEdgeList :
    ComputableInPolyTime (fun p : ℕ × List ((ℕ × ℕ) × ℤ) ↦ translateEdgeList p.1 p.2)
      (encPair encUnary (encList (encPair (encPair encUnary encUnary) encIntBin)))
      (encList (encPair encUnary encIntBin)) := by
  let encE := encPair (encPair encUnary encUnary) encIntBin
  let encIn := encPair encUnary (encList encE)
  have hi := ComputableInPolyTime.id' (encIn := encIn)
  have hlen := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
    ((ComputableInPolyTime.length_list encE).comp hi.snd')
  have hrange := ComputableInPolyTime.range.comp hlen
  let stepFn : (ℕ × List ((ℕ × ℕ) × ℤ)) → ℕ → ℕ × ℤ := fun p t ↦
    let e := p.2.getD (t / 2) ((0, 0), 0)
    if t % 2 = 0 then
      if e.1.1 < e.1.2 then (e.1.1 * p.1 + e.1.2, e.2)
      else if e.1.2 < e.1.1 then (e.1.2 * p.1 + e.1.1, e.2)
      else (e.1.1 * p.1 + e.1.1, 0)
    else
      if e.1.1 < e.1.2 then (e.1.2 * p.1 + e.1.1, -e.2)
      else if e.1.2 < e.1.1 then (e.1.1 * p.1 + e.1.2, -e.2)
      else (e.1.1 * p.1 + e.1.1, 0)
  have hstep : ComputableInPolyTime (fun a : (ℕ × List ((ℕ × ℕ) × ℤ)) × ℕ ↦ stepFn a.1 a.2)
      (encPair encIn encUnary) (encPair encUnary encIntBin) := by
    let encA := encPair encIn encUnary
    have ha := ComputableInPolyTime.id' (encIn := encA)
    have hn := ha.fst'.fst'
    have hl := ha.fst'.snd'
    have ht := ha.snd'
    have hdiv := ComputableInPolyTime.unary_div' ht (ComputableInPolyTime.const 2)
    have hmod := ComputableInPolyTime.unary_eq'
      (ComputableInPolyTime.unary_mod' ht (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 0)
    have he := ComputableInPolyTime.listGetDWithInput hl hdiv ((0, 0), (0 : ℤ))
    have hu := he.fst'.fst'
    have hv := he.fst'.snd'
    have hd := he.snd'
    have hnegd := ComputableInPolyTime.intBin_neg.comp hd
    have hlt1 := ComputableInPolyTime.unary_lt' hu hv
    have hlt2 := ComputableInPolyTime.unary_lt' hv hu
    have huv := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hu hn) hv
    have hvu := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hv hn) hu
    have huu := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hu hn) hu
    have hzero := ComputableInPolyTime.const (encIn := encA) (encOut := encIntBin) (0 : ℤ)
    have heven :=
      hlt1.ite_decide (huv.prod hd) (hlt2.ite_decide (hvu.prod hd) (huu.prod hzero))
    have hodd :=
      hlt1.ite_decide (hvu.prod hnegd) (hlt2.ite_decide (huv.prod hnegd) (huu.prod hzero))
    exact (hmod.ite_decide heven hodd).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.mapWithInput (f := stepFn) hrange hstep).of_enc_eq fun _ ↦ rfl

/-- Time-complexity composition for translating white-box graph edge streams into turnstile matrix
streams (factored out for shallow kernel proof terms). -/
private theorem maxMatching_streamGen_time
    {k' rounds : ℕ → ℕ}
    (hrounds_poly : PolynomiallyBounded rounds)
    (Adv : WhiteBoxAdversary
      (MatOracle (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1))
      (fun n ↦
        (Fin (matSketchRows (fun n ↦ min (2 * k' n) n) n) →
          ZMod ((matSISParams (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1)).q
            (matSketchRows (fun n ↦ min (2 * k' n) n) n))) ×
          (Fin (matRIPRows (fun n ↦ min (2 * k' n) n) n) →
            ZMod (matBernMod (fun _ ↦ 1) n)))
      (fun _ ↦ PUnit)
      GraphEdgeUpdate
      (fun n ↦ Option (Finset (Sym2 (Fin n)))))
    (hAdv_upd : ∀ n O hist e, e ∈ (ProbComp.eval (Adv n O hist)).support → |e.delta| ≤ 1)
    {t_adv : ℕ → ℕ}
    (ht_adv : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop,
      (t_adv n : ℝ) ≤ c * (n : ℝ) ^ (n * min (2 * k' n) n))
    (hAdv_time : ComputesInTimeOn
      (encMatOracle (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1))
      (encList (encPair (encPair encUnary encUnary) encIntBin))
      (fun p ↦ t_adv p.1)
      (fun p ↦ (List.map encodeGraphEdgeUpdate) <$>
        whiteBoxStreamGen (maxMatchingAlg k') Adv rounds p.1 p.2)) :
    ∃ t_gen : ℕ → ℕ,
      IsLittleOOf t_gen (fun n ↦ 2 ^ (matSketchRows (fun n ↦ min (2 * k' n) n) n)) ∧
      ComputesInTimeOn
        (encMatOracle (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1))
        (encList (encPair encUnary encIntBin))
        (fun p ↦ t_gen p.1)
        (fun p ↦ (List.map encodeTurnstileUpdate) <$>
          (edgeUpdatesToMatUpdates <$>
            whiteBoxStreamGen (maxMatchingAlg k') Adv rounds p.1 p.2)) := by
  let k : ℕ → ℕ := fun n ↦ min (2 * k' n) n
  have hk_le : ∀ n, k n ≤ n := fun n ↦ min_le_right _ _
  obtain ⟨ck, dk, hkeep⟩ := computesInTimeOn_keep_input hAdv_time
  let encO := encMatOracle k (fun _ ↦ 1)
  let encGL := encList (encPair (encPair encUnary encUnary) encIntBin)
  have hdim_comp : ComputableInPolyTime
      (fun p : Σ n : ℕ, MatOracle k (fun _ ↦ 1) n ↦ p.1) encO encUnary := by
    refine (ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp
      (ComputableInPolyTime.of_eq
        (f := fun p : Σ n : ℕ, MatOracle k (fun _ ↦ 1) n ↦
          (p.1, (SIS.encodeMatrix p.2.1, encodeBernoulliBits p.2.2)))
        (encIn := encO) (encOut := encPair encUnary (encPair encBits encBits)) fun _ ↦ rfl)
  have htrans : ComputableInPolyTime
      (fun a : (Σ n : ℕ, MatOracle k (fun _ ↦ 1) n) × List ((ℕ × ℕ) × ℤ) ↦
        translateEdgeList a.1.1 a.2)
      (encPair encO encGL) (encList (encPair encUnary encIntBin)) :=
    computableInPolyTime_translateEdgeList.comp
      ((hdim_comp.comp (ComputableInPolyTime.fst encO encGL)).prod
        (ComputableInPolyTime.snd encO encGL))
  obtain ⟨Ttr, _, hTtr, _, htrO⟩ := htrans.exists_computableInO
  obtain ⟨c_tr, htr_ts, _⟩ := htrO
  obtain ⟨c_t, d_t, hTtr_le⟩ := hTtr.exists_le
  have hP := isPolySISParams_matSISParams (k := k) (.const 1)
  have hr_poly : PolynomiallyBounded (matSketchRows k) := by
    have hclog_le : ∀ n, Nat.clog 2 (n + 2) ≤ n + 2 := fun n ↦
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
    exact polynomiallyBounded_of_le
      (((PolynomiallyBounded.id.add (.const 1)).mul (PolynomiallyBounded.id.add (.const 1))).mul
        ((PolynomiallyBounded.id.add (.const 2)).pow 2))
      fun n ↦ Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right (hk_le n) 1) le_rfl)
        (Nat.pow_le_pow_left (hclog_le n) 2)
  have hq_poly : PolynomiallyBounded (fun n ↦ (matSISParams k (fun _ ↦ 1)).q (matSketchRows k n)) :=
    hP.q_poly.comp hr_poly
  have hrip_poly : PolynomiallyBounded (matRIPRows k) :=
    polynomiallyBounded_of_le
      ((PolynomiallyBounded.const bernoulliRIPConst).mul
        ((((PolynomiallyBounded.const 5).mul PolynomiallyBounded.id).mul
          (((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (.const 1))).add
          (PolynomiallyBounded.id.add (.const 1))))
      fun n ↦ Nat.mul_le_mul_left _ (by
        have hmin : min (5 * k n) n ≤ 5 * n := (min_le_right _ _).trans (by omega)
        have := Nat.mul_le_mul_right (2 * n + 1) hmin
        omega)
  let B_O : ℕ → ℕ := fun n ↦
    2 * n + 2 +
      2 * (matSketchRows k n * (2 * ((n * n) *
        (2 * ((matSISParams k (fun _ ↦ 1)).q (matSketchRows k n) + 1) + 2)) + 2)) +
      2 + matRIPRows k n * (n * n) + 4
  have hB_O_poly : PolynomiallyBounded B_O := by
    have hq1 := ((PolynomiallyBounded.const 2).mul (hq_poly.add (.const 1))).add (.const 2)
    have hnn := PolynomiallyBounded.id.mul PolynomiallyBounded.id
    have hrow := ((PolynomiallyBounded.const 2).mul (hnn.mul hq1)).add (.const 2)
    have hH := (PolynomiallyBounded.const 2).mul (hr_poly.mul hrow)
    exact ((((((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (.const 2)).add
      hH).add (.const 2)).add (hrip_poly.mul hnn)).add (.const 4)
  have hlen_encList : ∀ {α : Type} (enc : α ↪ List Bool) (B : ℕ) (l : List α),
      (∀ a ∈ l, (enc a).length ≤ B) → (encList enc l).length ≤ l.length * (2 * B + 2) := by
    intro α enc B l hl
    rw [length_encList]
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha := hl a (by simp)
      have has := ih fun b hb ↦ hl b (by simp [hb])
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  have hB_O : ∀ p : Σ n : ℕ, MatOracle k (fun _ ↦ 1) n, (encO p).length ≤ B_O p.1 := by
    intro ⟨n, H, ω⟩
    have hrow_len : ∀ i : Fin (matSketchRows k n),
        (encList encNat (List.ofFn fun j ↦ (H i j).val)).length ≤
          (n * n) * (2 * ((matSISParams k (fun _ ↦ 1)).q (matSketchRows k n) + 1) + 2) := fun i ↦ by
      simpa only [List.length_ofFn] using
        hlen_encList encNat ((matSISParams k (fun _ ↦ 1)).q (matSketchRows k n) + 1)
          (List.ofFn fun j ↦ (H i j).val) fun v hv ↦ by
            rcases List.mem_ofFn.mp hv with ⟨j, rfl⟩
            have hlt : (H i j).val < (matSISParams k (fun _ ↦ 1)).q (matSketchRows k n) :=
              ZMod.val_lt _
            have hsz := Nat.size_le_self (H i j).val
            simp only [encNat_apply, Nat.size_eq_bits_len] at hsz ⊢; omega
    have hH_len : (SIS.encodeMatrix H).length ≤
        matSketchRows k n * (2 * ((n * n) *
          (2 * ((matSISParams k (fun _ ↦ 1)).q (matSketchRows k n) + 1) + 2)) + 2) := by
      unfold SIS.encodeMatrix
      simpa only [List.length_ofFn] using
        hlen_encList (encList encNat) ((n * n) *
          (2 * ((matSISParams k (fun _ ↦ 1)).q (matSketchRows k n) + 1) + 2))
          (List.ofFn fun i ↦ List.ofFn fun j ↦ (H i j).val) fun row hr ↦ by
            rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩; exact hrow_len i
    have hω_len : (encodeBernoulliBits ω).length = matRIPRows k n * (n * n) :=
      encodeBernoulliBits_length ω
    simp only [encO, encMatOracle_apply, encPair_apply,
      List.length_append, length_frame, encUnary_apply, List.length_replicate, encBits,
      Function.Embedding.refl_apply, hω_len]
    dsimp only [B_O]; omega
  let B_gl : ℕ → ℕ := fun n ↦ rounds n * (2 * (6 * n + 10) + 2)
  have hB_gl_poly : PolynomiallyBounded B_gl :=
    hrounds_poly.mul (((PolynomiallyBounded.const 2).mul
      (((PolynomiallyBounded.const 6).mul PolynomiallyBounded.id).add (.const 10))).add (.const 2))
  let B_tr : ℕ → ℕ := fun n ↦ 2 * B_O n + 2 + B_gl n
  have hB_tr_poly : PolynomiallyBounded B_tr :=
    (((PolynomiallyBounded.const 2).mul hB_O_poly).add (.const 2)).add hB_gl_poly
  let poly_ov : ℕ → ℕ := fun n ↦
    2 * (ck * (B_O n + 1) ^ dk) + c_tr * (c_t * (B_tr n + 1) ^ d_t + 1) + 4
  have hpoly_ov : PolynomiallyBounded poly_ov :=
    (((PolynomiallyBounded.const 2).mul
      ((PolynomiallyBounded.const ck).mul ((hB_O_poly.add (.const 1)).pow dk))).add
      ((PolynomiallyBounded.const c_tr).mul
        (((PolynomiallyBounded.const c_t).mul ((hB_tr_poly.add (.const 1)).pow d_t)).add
          (.const 1)))).add (.const 4)
  let t_gen : ℕ → ℕ := fun n ↦ 2 * t_adv n + poly_ov n
  have hmap_time : ComputesInTimeOn encO (encList (encPair encUnary encIntBin))
      (fun p ↦ t_gen p.1)
      (fun p ↦ (List.map encodeTurnstileUpdate) <$>
        (edgeUpdatesToMatUpdates <$>
          whiteBoxStreamGen (maxMatchingAlg k') Adv rounds p.1 p.2)) := by
    have hmap_raw := hkeep.map htr_ts
      (tf' := fun p ↦ c_tr * (c_t * (B_tr p.1 + 1) ^ d_t + 1))
      fun p b hb ↦ by
        rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hb
        rcases hb with ⟨gsList, hgsList, rfl⟩
        rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hgsList
        rcases hgsList with ⟨gs, hgs, rfl⟩
        obtain ⟨hlen, hupd⟩ := whiteBoxStreamGen_length_and_mem (maxMatchingAlg k') Adv rounds
          (fun _ e ↦ |e.delta| ≤ 1) hAdv_upd p.1 p.2 gs hgs
        have hgl_len : (encGL (gs.map encodeGraphEdgeUpdate)).length ≤ B_gl p.1 := by
          have helem : ∀ q ∈ gs.map encodeGraphEdgeUpdate,
              (encPair (encPair encUnary encUnary) encIntBin q).length ≤ 6 * p.1 + 10 := by
            intro q hq
            rcases List.mem_map.mp hq with ⟨e, he, rfl⟩
            rw [encPair_apply, List.length_append, length_frame, encPair_apply, List.length_append,
              length_frame, encodeGraphEdgeUpdate_apply]
            have h1 : (encUnary e.u.val).length ≤ p.1 := by
              simp only [encUnary_apply, List.length_replicate]; exact Nat.le_of_lt e.u.isLt
            have h2 : (encUnary e.v.val).length ≤ p.1 := by
              simp only [encUnary_apply, List.length_replicate]; exact Nat.le_of_lt e.v.isLt
            have h3 : (encIntBin e.delta).length ≤ 4 := by
              have habs : e.delta.natAbs ≤ 1 :=
                Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hupd e he)
              have hsz : e.delta.natAbs.size ≤ e.delta.natAbs := Nat.size_le_self _
              have hlen_i : (encIntBin e.delta).length = e.delta.natAbs.size + 1 := by
                simp [encIntBin, encNat_apply, Nat.size_eq_bits_len]
              omega
            dsimp only; omega
          have h1 := hlen_encList (encPair (encPair encUnary encUnary) encIntBin)
            (6 * p.1 + 10) (gs.map encodeGraphEdgeUpdate) helem
          rw [List.length_map, hlen] at h1
          exact h1
        have hpair_len :
            (encPair encO encGL (p, gs.map encodeGraphEdgeUpdate)).length ≤ B_tr p.1 := by
          rw [encPair_apply, List.length_append, length_frame]
          have := hB_O p
          dsimp only [B_tr]; omega
        have hTle : Ttr (p, gs.map encodeGraphEdgeUpdate) ≤ c_t * (B_tr p.1 + 1) ^ d_t :=
          (hTtr_le _).trans (Nat.mul_le_mul_left c_t (Nat.pow_le_pow_left (by omega) d_t))
        exact Nat.mul_le_mul_left c_tr (Nat.add_le_add_right hTle 1)
    have hmono : ComputesInTimeOn encO (encList (encPair encUnary encIntBin)) (fun p ↦ t_gen p.1)
        (fun p ↦ (fun a : (Σ n : ℕ, MatOracle k (fun _ ↦ 1) n) × List ((ℕ × ℕ) × ℤ) ↦
          translateEdgeList a.1.1 a.2) <$> (fun gsList ↦ (p, gsList)) <$>
            (List.map encodeGraphEdgeUpdate) <$>
              whiteBoxStreamGen (maxMatchingAlg k') Adv rounds p.1 p.2) :=
      hmap_raw.mono fun p ↦ by
        have h1 : ck * ((encO p).length + 1) ^ dk ≤ ck * (B_O p.1 + 1) ^ dk :=
          Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (by have := hB_O p; omega) dk)
        dsimp only [t_gen, poly_ov, encO, k] at h1 ⊢; omega
    refine hmono.congr fun p ↦ ?_
    simp only [Functor.map_map, ProbComp.eval_map]
    congr 1; funext gs
    exact translateEdgeList_eq gs
  exact ⟨t_gen,
    isLittleOOf_add
      (isLittleOOf_const_mul 2 (isLittleOOf_two_pow_matSketchRows ht_adv))
      (polynomiallyBounded_isLittleOOf_two_pow_matSketchRows k hpoly_ov),
    hmap_time⟩

/-- Soundness of `maxMatchingAlg` on a good RIP realization: failing `MaxMatchingQ` on a valid
graph stream prefix forces a low-rank SIS collision on its unit Tutte matrix. -/
private theorem maxMatching_sound_of_isMatRIP
    {k' : ℕ → ℕ} {m : ℕ}
    {O : MatOracle (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1) m}
    {gs : List (GraphEdgeUpdate m)} {i : ℕ}
    (hi : i < gs.length)
    (hRIP : IsMatRIP (bernoulliSensingOp (matRIPRows (fun n ↦ min (2 * k' n) n) m) m O.2)
      (min (5 * min (2 * k' m) m) m) (1 / 11))
    (hvalid : ValidGraphStream gs)
    (hfail : ¬ MaxMatchingQ k' m (gs.take (i + 1))
      (((maxMatchingAlg k').toCslibAlg m O).run (gs.take (i + 1)))) :
    HasLowRankCollision O.1 1 (min (2 * k' m) m)
      (unitTutteMat (streamGraph (gs.take (i + 1)))) := by
  let k : ℕ → ℕ := fun n ↦ min (2 * k' n) n
  have hstate_eq : ∀ (l : List (GraphEdgeUpdate m)),
      ((maxMatchingAlg k').toCslibAlg m O).state l =
        ((recoverMatrixAlg k (fun _ ↦ 1)).toCslibAlg m O).state (edgeUpdatesToMatUpdates l) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l e ih =>
      have hflat : edgeUpdatesToMatUpdates (l ++ [e]) =
          edgeUpdatesToMatUpdates l ++ edgeUpdateToMatUpdates e := by
        rw [edgeUpdatesToMatUpdates_append, edgeUpdatesToMatUpdates_cons]
        exact congrArg (edgeUpdatesToMatUpdates l ++ ·) (List.append_nil _)
      rw [hflat, Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.state_append,
        ← ih]
      rfl
  let pref := gs.take (i + 1)
  let G := streamGraph pref
  let matPref := edgeUpdatesToMatUpdates pref
  have hmat_eq : vecToMat (streamVec matPref) = unitTutteMat G :=
    validGraphStream_mat_eq_unitTutteMat hvalid (i + 1) (by omega)
  have hXb : MatInEntryBound 1 (vecToMat (streamVec matPref)) := by
    rw [hmat_eq]; exact unitTutteMat_entryBound G
  have hrec_sound := recoverMatrixAlg_sound_of_isMatRIP (k := k) (β_in := fun _ ↦ 1) hRIP hXb
  refine (hmat_eq ▸ hrec_sound).resolve_left fun hrec ↦ hfail ?_
  have hrun_eq : ((maxMatchingAlg k').toCslibAlg m O).run pref =
      match ((recoverMatrixAlg k (fun _ ↦ 1)).toCslibAlg m O).run matPref with
      | none => none
      | some A' =>
        let G' := graphFromMatrix A'
        let M := (exists_maxMatching G').choose
        if M.card ≤ k' m then some M else none := by
    change (maxMatchingAlg k').query m O (((maxMatchingAlg k').toCslibAlg m O).state pref) = _
    rw [hstate_eq pref]
    rfl
  rw [MaxMatchingQ, hrun_eq, hrec, hmat_eq]
  by_cases hrank : matRank (unitTutteMat G) ≤ k m
  · rw [ite_eq_left hrank]
    dsimp only
    rw [graphFromMatrix_unitTutteMat G]
    obtain ⟨hM_match, hM_card⟩ := (exists_maxMatching G).choose_spec
    dsimp only [G, pref] at hM_card ⊢
    constructor
    · intro hle
      rw [ite_eq_left (by omega)]
      exact ⟨_, rfl, hM_match, hM_card⟩
    · intro hgt
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hrank]
    dsimp only
    have hgt : k' m < maxMatchingSize G := by
      have hlov := unitTutteMat_rank_le_two_mul_maxMatchingSize G
      have hrn : matRank (unitTutteMat G) ≤ m := matRank_le_rows (unitTutteMat G)
      have hnot2 : ¬ matRank (unitTutteMat G) ≤ 2 * k' m := fun h2 ↦
        hrank (le_min h2 hrn)
      omega
    exact ⟨fun hle ↦ absurd hle (not_le_of_gt hgt), fun _ ↦ rfl⟩

/-- Prefix-sum embedding from a length-`r` graph edge stream into its length-`2r` translated
turnstile matrix stream (polymorphic over an abstract `Oracle` for fast kernel verification). -/
private theorem graphStream_collision_sum_le
    {Oracle : Type} [Fintype Oracle] [Nonempty Oracle]
    {n r : ℕ}
    (gen : Oracle → ProbComp (List (GraphEdgeUpdate n)))
    (hLen : ∀ O gs, gs ∈ (ProbComp.eval (gen O)).support → gs.length = r)
    (P : Oracle → Matrix (Fin n) (Fin n) ℤ → Prop) :
    (∑ i ∈ Finset.range r,
      Game.succProbability (ProbComp.eval do
        let O ← ProbComp.uniform Oracle
        let gs ← gen O
        return @decide (ValidGraphStream gs ∧
          P O (unitTutteMat (streamGraph (gs.take (i + 1)))))
          (Classical.propDecidable _))) ≤
    (∑ j ∈ Finset.range (2 * r),
      Game.succProbability (ProbComp.eval do
        let O ← ProbComp.uniform Oracle
        let s ← edgeUpdatesToMatUpdates <$> gen O
        return @decide (StreamInEntryBound 1 s ∧
          P O (vecToMat (streamVec (s.take (j + 1)))))
          (Classical.propDecidable _))) := by
  have hterm_le : ∀ i ∈ Finset.range r,
      Game.succProbability (ProbComp.eval do
        let O ← ProbComp.uniform Oracle
        let gs ← gen O
        return @decide (ValidGraphStream gs ∧
          P O (unitTutteMat (streamGraph (gs.take (i + 1)))))
          (Classical.propDecidable _)) ≤
      Game.succProbability (ProbComp.eval do
        let O ← ProbComp.uniform Oracle
        let s ← edgeUpdatesToMatUpdates <$> gen O
        return @decide (StreamInEntryBound 1 s ∧
          P O (vecToMat (streamVec (s.take ((2 * i + 1) + 1)))))
          (Classical.propDecidable _)) := by
    intro i hi
    have hi_lt : i < r := Finset.mem_range.mp hi
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map]
    refine PMF.bind_apply_mono_on_support _ _ fun O _ ↦
      PMF.bind_apply_mono_on_support _ _ fun gs hgs ↦ ?_
    have hlen := hLen O gs hgs
    simp only [PMF.pure_apply, Function.comp_apply]
    by_cases hgood : ValidGraphStream gs ∧
        P O (unitTutteMat (streamGraph (gs.take (i + 1))))
    · have hvalid_mat : StreamInEntryBound 1 (edgeUpdatesToMatUpdates gs) :=
        validGraphStream_streamInEntryBound hgood.1
      have htake_eq : (edgeUpdatesToMatUpdates gs).take ((2 * i + 1) + 1) =
          edgeUpdatesToMatUpdates (gs.take (i + 1)) := by
        rw [show (2 * i + 1) + 1 = 2 * (i + 1) by omega]
        exact edgeUpdatesToMatUpdates_take gs (i + 1)
      have hmat_eq : vecToMat (streamVec ((edgeUpdatesToMatUpdates gs).take ((2 * i + 1) + 1))) =
          unitTutteMat (streamGraph (gs.take (i + 1))) := by
        rw [htake_eq]
        exact validGraphStream_mat_eq_unitTutteMat hgood.1 (i + 1) (by omega)
      have hcol_mat : StreamInEntryBound 1 (edgeUpdatesToMatUpdates gs) ∧
          P O (vecToMat (streamVec ((edgeUpdatesToMatUpdates gs).take ((2 * i + 1) + 1)))) :=
        ⟨hvalid_mat, hmat_eq ▸ hgood.2⟩
      simp [hgood, hcol_mat]
    · simp [hgood]
  calc ∑ i ∈ Finset.range r,
        Game.succProbability (ProbComp.eval do
          let O ← ProbComp.uniform Oracle
          let gs ← gen O
          return @decide (ValidGraphStream gs ∧
            P O (unitTutteMat (streamGraph (gs.take (i + 1)))))
            (Classical.propDecidable _))
      ≤ ∑ i ∈ Finset.range r,
          Game.succProbability (ProbComp.eval do
            let O ← ProbComp.uniform Oracle
            let s ← edgeUpdatesToMatUpdates <$> gen O
            return @decide (StreamInEntryBound 1 s ∧
              P O (vecToMat (streamVec (s.take ((2 * i + 1) + 1)))))
              (Classical.propDecidable _)) := Finset.sum_le_sum hterm_le
    _ = ∑ j ∈ (Finset.range r).image (fun i ↦ 2 * i + 1),
          Game.succProbability (ProbComp.eval do
            let O ← ProbComp.uniform Oracle
            let s ← edgeUpdatesToMatUpdates <$> gen O
            return @decide (StreamInEntryBound 1 s ∧
              P O (vecToMat (streamVec (s.take (j + 1)))))
              (Classical.propDecidable _)) := by
        rw [Finset.sum_image (f := fun j ↦ Game.succProbability (ProbComp.eval do
          let O ← ProbComp.uniform Oracle
          let s ← edgeUpdatesToMatUpdates <$> gen O
          return @decide (StreamInEntryBound 1 s ∧
            P O (vecToMat (streamVec (s.take (j + 1)))))
            (Classical.propDecidable _))) (g := fun i ↦ 2 * i + 1)
          (fun a _ b _ h ↦ by dsimp only at h; omega)]
    _ ≤ ∑ j ∈ Finset.range (2 * r),
          Game.succProbability (ProbComp.eval do
            let O ← ProbComp.uniform Oracle
            let s ← edgeUpdatesToMatUpdates <$> gen O
            return @decide (StreamInEntryBound 1 s ∧
              P O (vecToMat (streamVec (s.take (j + 1)))))
              (Classical.propDecidable _)) := by
        refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        have := Finset.mem_range.mp hi
        exact Finset.mem_range.mpr (by omega)

/-- **Theorem 4.7 (`main.tex:816-818`)**: Under Assumption 2.3 (`Assumption2_3`), for any monotone
computable upper-bound schedule `k'(n)` on the maximum matching size, `maxMatchingAlg k'` uses
`Õ(n (k'(n) + 1))` bits of space (`maxMatchingAlg_spaceLE`, `maxMatchingAlg_space_isTildeO`) and
is robust against every `o(n^{n · min(2 k'(n), n)})`-time (hence `o(n^{2 n k'(n)})`-time for
`2 k'(n) ≤ n`) white-box adversary in the random oracle model. -/
theorem maxMatching_whiteBox_robust
    (hAsm : Assumption2_3)
    {k' rounds : ℕ → ℕ}
    (hk'_mono : Monotone k')
    (hk'_comp : ComputableInPolyTime k' encUnary encUnary)
    (hrounds_poly : PolynomiallyBounded rounds)
    (hrounds_comp : ComputableInPolyTime rounds encUnary encUnary)
    (Adv : WhiteBoxAdversary
      (MatOracle (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1))
      (fun n ↦
        (Fin (matSketchRows (fun n ↦ min (2 * k' n) n) n) →
          ZMod ((matSISParams (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1)).q
            (matSketchRows (fun n ↦ min (2 * k' n) n) n))) ×
          (Fin (matRIPRows (fun n ↦ min (2 * k' n) n) n) →
            ZMod (matBernMod (fun _ ↦ 1) n)))
      (fun _ ↦ PUnit)
      GraphEdgeUpdate
      (fun n ↦ Option (Finset (Sym2 (Fin n)))))
    (hAdv_upd : ∀ n O hist e, e ∈ (ProbComp.eval (Adv n O hist)).support → |e.delta| ≤ 1)
    {t_adv : ℕ → ℕ}
    (ht_adv : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop,
      (t_adv n : ℝ) ≤ c * (n : ℝ) ^ (n * min (2 * k' n) n))
    (hAdv_time : ComputesInTimeOn
      (encMatOracle (fun n ↦ min (2 * k' n) n) (fun _ ↦ 1))
      (encList (encPair (encPair encUnary encUnary) encIntBin))
      (fun p ↦ t_adv p.1)
      (fun p ↦ (List.map encodeGraphEdgeUpdate) <$>
        whiteBoxStreamGen (maxMatchingAlg k') Adv rounds p.1 p.2)) :
    Negligible (whiteBoxWinProb (maxMatchingAlg k') Adv rounds
      (fun _ ↦ ValidGraphStream) (MaxMatchingQ k')) := by
  have hk_mono : Monotone (fun n ↦ min (2 * k' n) n) := fun a b hab ↦
    min_le_min (Nat.mul_le_mul_left 2 (hk'_mono hab)) hab
  have hk_le : ∀ n, min (2 * k' n) n ≤ n := fun n ↦ min_le_right _ _
  have hk_comp : ComputableInPolyTime (fun n ↦ min (2 * k' n) n) encUnary encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk'_comp).prod
        (ComputableInPolyTime.id' (encIn := encUnary)))
  have hGen_supp : ∀ n O s, s ∈ (ProbComp.eval
      (edgeUpdatesToMatUpdates <$> whiteBoxStreamGen (maxMatchingAlg k') Adv rounds n O)).support →
      s.length ≤ 2 * rounds n ∧ ∀ u ∈ s, |u.delta| ≤ ((1 : ℕ) : ℤ) := by
    intro n O s hs
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hs
    rcases hs with ⟨gs, hgs, rfl⟩
    obtain ⟨hlen, hupd⟩ := whiteBoxStreamGen_length_and_mem (maxMatchingAlg k') Adv rounds
      (fun _ e ↦ |e.delta| ≤ 1) hAdv_upd n O gs hgs
    refine ⟨by rw [edgeUpdatesToMatUpdates_length, hlen], fun u hu ↦ ?_⟩
    rcases List.mem_flatMap.mp hu with ⟨e, he, hue⟩
    have hed : |e.delta| ≤ 1 := hupd e he
    by_cases h1 : e.u < e.v
    · rw [edgeUpdateToMatUpdates_of_lt h1] at hue
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hue
      rcases hue with rfl | rfl <;> simpa using hed
    · by_cases h2 : e.v < e.u
      · rw [edgeUpdateToMatUpdates_of_gt h2] at hue
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hue
        rcases hue with rfl | rfl <;> simpa using hed
      · rw [edgeUpdateToMatUpdates_of_eq h1 h2] at hue
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hue
        rcases hue with rfl | rfl <;> simp
  obtain ⟨t_gen, ht_gen, hmap_time⟩ :=
    maxMatching_streamGen_time hrounds_poly Adv hAdv_upd ht_adv hAdv_time
  have hcoll := whiteBox_no_lowRank_collision_gen hAsm hk_mono hk_le hk_comp (.const 1)
    (ComputableInPolyTime.const 1)
    ((PolynomiallyBounded.const 2).mul hrounds_poly)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hrounds_comp)
    (fun n O ↦ edgeUpdatesToMatUpdates <$> whiteBoxStreamGen (maxMatchingAlg k') Adv rounds n O)
    hGen_supp ht_gen hmap_time
  have hrip_neg : Negligible fun n ↦
      (rounds n : ℝ≥0) * Real.toNNReal (Real.exp (-(n : ℝ))) :=
    negligible_exp_neg.polynomiallyBounded_mul hrounds_poly
  refine negligible_of_le (hrip_neg.add hcoll) fun n ↦
    (whiteBoxWinProb_le_rip_add_collision (maxMatchingAlg k') Adv
      (fun _ ↦ ValidGraphStream) (MaxMatchingQ k')
      (fun _ l ↦ unitTutteMat (streamGraph l))
      (fun m O gs i hi hslen hRIP hvalid hfail ↦
        maxMatching_sound_of_isMatRIP (hslen ▸ hi) hRIP hvalid hfail)
      (fun m O gs hgs ↦ (whiteBoxStreamGen_length_and_mem (maxMatchingAlg k') Adv rounds
        (fun _ e ↦ |e.delta| ≤ 1) hAdv_upd m O gs hgs).1) n).trans
      (add_le_add le_rfl (graphStream_collision_sum_le
        (whiteBoxStreamGen (maxMatchingAlg k') Adv rounds n)
        (fun O gs hgs ↦ (whiteBoxStreamGen_length_and_mem (maxMatchingAlg k') Adv rounds
          (fun _ e ↦ |e.delta| ≤ 1) hAdv_upd n O gs hgs).1)
        (fun O M ↦ HasLowRankCollision O.1 1 (min (2 * k' n) n) M)))

/-- **Theorem 1.6 (`thm:apps-1`, `main.tex:535-538`)**: Specialization of Theorem 4.7 to any fixed
integer upper bound `k₀ : ℕ` on the maximum matching size. -/
theorem thm_apps_1
    (hAsm : Assumption2_3)
    (k₀ : ℕ)
    {rounds : ℕ → ℕ}
    (hrounds_poly : PolynomiallyBounded rounds)
    (hrounds_comp : ComputableInPolyTime rounds encUnary encUnary) :
    ∃ (space : ℕ → ℕ),
      IsTildeO space (fun n ↦ (n + 1) * (k₀ + 1)) ∧
      (∀ n m, (maxMatchingAlg (fun _ ↦ k₀)).SpaceLE n m (space n)) ∧
      ∀ (Adv : WhiteBoxAdversary
          (MatOracle (fun n ↦ min (2 * k₀) n) (fun _ ↦ 1))
          (fun n ↦
            (Fin (matSketchRows (fun n ↦ min (2 * k₀) n) n) →
              ZMod ((matSISParams (fun n ↦ min (2 * k₀) n) (fun _ ↦ 1)).q
                (matSketchRows (fun n ↦ min (2 * k₀) n) n))) ×
              (Fin (matRIPRows (fun n ↦ min (2 * k₀) n) n) →
                ZMod (matBernMod (fun _ ↦ 1) n)))
          (fun _ ↦ PUnit)
          GraphEdgeUpdate
          (fun n ↦ Option (Finset (Sym2 (Fin n)))))
        (_hAdv_upd : ∀ n O hist e, e ∈ (ProbComp.eval (Adv n O hist)).support → |e.delta| ≤ 1)
        (t_adv : ℕ → ℕ)
        (_ht_adv : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop,
          (t_adv n : ℝ) ≤ c * (n : ℝ) ^ (n * min (2 * k₀) n))
        (_hAdv_time : ComputesInTimeOn
          (encMatOracle (fun n ↦ min (2 * k₀) n) (fun _ ↦ 1))
          (encList (encPair (encPair encUnary encUnary) encIntBin))
          (fun p ↦ t_adv p.1)
          (fun p ↦ (List.map encodeGraphEdgeUpdate) <$>
            whiteBoxStreamGen (maxMatchingAlg (fun _ ↦ k₀)) Adv rounds p.1 p.2)),
        Negligible (whiteBoxWinProb (maxMatchingAlg (fun _ ↦ k₀)) Adv rounds
          (fun _ ↦ ValidGraphStream) (MaxMatchingQ (fun _ ↦ k₀))) :=
  ⟨_, maxMatchingAlg_space_isTildeO (fun _ ↦ k₀), maxMatchingAlg_spaceLE (fun _ ↦ k₀),
    fun Adv hAdv_upd _ ht_adv hAdv_time ↦
      maxMatching_whiteBox_robust hAsm (fun _ _ _ ↦ le_rfl) (ComputableInPolyTime.const k₀)
        hrounds_poly hrounds_comp Adv hAdv_upd ht_adv hAdv_time⟩

/-- Concrete non-degenerate joint-hypothesis witness for Theorems 4.5, 4.7, and 1.6 on the
4-vertex path/matching graph `G` with two disjoint edges `{0, 1}` and `{2, 3}` (`ν(G) = 2`,
`matRank (unitTutteMat G) ≤ 4`). -/
theorem matrixApplications_hypotheses_nonvacuous :
    ∃ (G : SimpleGraph (Fin 4)) (M : Finset (Sym2 (Fin 4))),
      IsGraphMatching G M ∧ M.card = 2 ∧
      2 ≤ maxMatchingSize G ∧
      matRank (unitTutteMat G) ≤ 2 * maxMatchingSize G ∧
      MatInEntryBound 1 (unitTutteMat G) := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
      symm := ⟨by rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
      loopless := ⟨by intro i h; fin_cases i <;> simp at h⟩ }
  let M : Finset (Sym2 (Fin 4)) := {s((0 : Fin 4), 1), s((2 : Fin 4), 3)}
  have hM : IsGraphMatching G M := by
    constructor
    · intro e he
      simp only [M, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [G]
    · intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
      simp only [M, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact hne rfl
      · simp only [Sym2.mem_iff] at hv₁ hv₂; omega
      · simp only [Sym2.mem_iff] at hv₁ hv₂; omega
      · exact hne rfl
  have hcard : M.card = 2 := Finset.card_pair (by decide)
  exact ⟨G, M, hM, hcard, hcard ▸ card_le_maxMatchingSize hM,
    unitTutteMat_rank_le_two_mul_maxMatchingSize G, unitTutteMat_entryBound G⟩

end MaximumMatching

end

end Papers.arxiv_2307_03529
