module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "A New
   Upper Bound on the Maximal Error Resilience of Interactive Error-Correcting Codes",
   arXiv:2305.04376, https://arxiv.org/abs/2305.04376. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_04376.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_04376.Preliminaries

/-!
# Attack 3: Ramsey Large-Clique and Asymmetric Random-Feedback Attack

This module formalizes Section 4.3 (`lem:big-set`, `lem:12-0`, and `lem:attack3`) of Gupta
and Zhang (`arXiv:2305.04376`).

## Main results

* `Papers.arxiv_2305_04376.exists_close_uncorrupted_subset` (repaired `lem:big-set`): for
  `0 < ε ≤ 1` and any interactive protocol on `K` inputs, there exists a subset `Γ` of size at
  least `K ^ ε - 1 / ε` whose pairwise uncorrupted transcripts have Hamming distance at most
  `(1 / 2 + ε) * (A + B)`.
* `Papers.arxiv_2305_04376.exists_attack_half_zero` (repaired `lem:12-0`): for
  `0 < ε ≤ 1 / 4`, `3 / ε ≤ |X|`, and `3 * log(1 / ε) / ε^3 < A + B`, there exist two distinct
  inputs `x₁, x₂` (chosen solely from Alice's strategy, independent of Bob's strategy/advice)
  such that for any Bob strategy, there is a transcript achievable with at most
  `(1 / 2 + 2 * ε) * A + (1 / 2 + ε) * B` corruptions on `x₁` and at most
  `(ε / 8) * A + (1 / 2 + ε) * B` corruptions on `x₂`.
* `Papers.arxiv_2305_04376.attack3_succeeds` (`lem:attack3`): for `0 < ε < 1 / 10`,
  `141 * log(1 / ε) / (26 * ε^3) < k`, and `k ≤ A₁ + A₂`, Attack 3 succeeds with at most
  `max ((1 / 2 + 2 * ε) * A₂ + (1 / 2 + ε) * B₂)
       ((1 / 2 + ε) * A₁ + (1 / 2 + ε) * B₁ + (1 / 2 + ε) * B₂)` corruptions.
-/

public section

namespace Papers.arxiv_2305_04376

open Finset

/-! ### Lemma `lem:big-set` (repaired): Large clique of close uncorrupted transcripts -/

/-- Elementary binomial upper bound `a.choose b ≤ a ^ b`. -/
private theorem choose_le_pow_self (a b : ℕ) : a.choose b ≤ a ^ b := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow a b)

/-- Lemma `lem:big-set` (`arXiv:2305.04376`, main.tex:609 — repaired with `0 < ε ≤ 1`):
for any `0 < ε ≤ 1` and any interactive protocol on `K` inputs, there exists a subset `Γ` of
size at least `K ^ ε - 1 / ε` such that all pairs `x₁, x₂ ∈ Γ` have uncorrupted transcripts
within Hamming distance `(1 / 2 + ε) * (A + B)`. -/
theorem exists_close_uncorrupted_subset {X : Type*} [Fintype X] {n : ℕ}
    (P : InteractiveProtocol X n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Γ : Finset X,
      (Fintype.card X : ℝ) ^ ε - 1 / ε ≤ (Γ.card : ℝ) ∧
        ∀ x₁ ∈ Γ, ∀ x₂ ∈ Γ,
          (hammingDist (uncorruptedTranscript P x₁) (uncorruptedTranscript P x₂) : ℝ) ≤
            (1 / 2 + ε) * n := by
  classical
  set K := Fintype.card X
  by_cases hhalf : 1 / 2 ≤ ε
  · refine ⟨univ, ?_, fun x₁ _ x₂ _ ↦ ?_⟩
    · rw [card_univ]
      rcases Nat.eq_zero_or_pos K with hK0 | hKpos
      · rw [hK0, Nat.cast_zero, Real.zero_rpow (ne_of_gt hε0)]
        have : 0 < 1 / ε := by positivity
        linarith
      · have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
        have hrpow : (K : ℝ) ^ ε ≤ (K : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 hε1
        rw [Real.rpow_one] at hrpow
        have : 0 < 1 / ε := by positivity
        linarith
    · have hle : hammingDist (uncorruptedTranscript P x₁) (uncorruptedTranscript P x₂) ≤ n := by
        simpa [Fintype.card_fin] using
          hammingDist_le_card_fintype (x := uncorruptedTranscript P x₁)
            (y := uncorruptedTranscript P x₂)
      have hleR : (hammingDist (uncorruptedTranscript P x₁)
          (uncorruptedTranscript P x₂) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
  · push Not at hhalf
    by_cases hnonpos : (K : ℝ) ^ ε - 1 / ε ≤ 0
    · exact ⟨∅, by simpa using hnonpos, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
    · push Not at hnonpos
      have hKε_gt : 1 / ε < (K : ℝ) ^ ε := by linarith
      have h1ε_gt2 : (2 : ℝ) < 1 / ε := by
        rw [lt_div_iff₀ hε0]; linarith
      have hKε_gt1 : (1 : ℝ) < (K : ℝ) ^ ε := by linarith
      have hK_pos : 0 < K := by
        by_contra hK0
        have h0 : K = 0 := by omega
        rw [h0, Nat.cast_zero, Real.zero_rpow (ne_of_gt hε0)] at hKε_gt1
        linarith
      set q := ⌈(K : ℝ) ^ ε - 1 / ε⌉₊
      set r := ⌈1 / (2 * ε)⌉₊
      have hq_ge : (K : ℝ) ^ ε - 1 / ε ≤ (q : ℝ) := Nat.le_ceil _
      have hq_lt : (q : ℝ) < (K : ℝ) ^ ε - 1 / ε + 1 := Nat.ceil_lt_add_one (le_of_lt hnonpos)
      have hq_pos : 1 ≤ q := Nat.ceil_pos.mpr hnonpos
      have hr_lt : (r : ℝ) < 1 / (2 * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hr_pos : 1 ≤ r := Nat.ceil_pos.mpr (by positivity)
      have h1_lt : (1 : ℝ) < 1 / (2 * ε) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have hr_le : (r : ℝ) ≤ 1 / ε := by
        have hsum : 1 / (2 * ε) + 1 / (2 * ε) = 1 / ε := by field_simp; ring
        linarith
      have hqr_le : ((q + r - 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ ε := by
        have hsub : 1 ≤ q + r := by omega
        rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_one]
        have hdiff : 1 / ε - 1 / (2 * ε) = 1 / (2 * ε) := by field_simp; ring
        linarith
      have hpow_le : (((q + r - 1) ^ r : ℕ) : ℝ) ≤ (K : ℝ) := by
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have hbase_nn : (0 : ℝ) ≤ ((q + r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        calc
          (((q + r - 1) ^ r : ℕ) : ℝ)
              = (((q + r - 1 : ℕ) : ℝ)) ^ r := by rw [Nat.cast_pow]
          _ ≤ ((K : ℝ) ^ ε) ^ r := pow_le_pow_left₀ hbase_nn hqr_le r
          _ = ((K : ℝ) ^ ε) ^ (r : ℝ) := (Real.rpow_natCast _ r).symm
          _ ≤ ((K : ℝ) ^ ε) ^ (1 / ε) :=
                Real.rpow_le_rpow_of_exponent_le (le_of_lt hKε_gt1) hr_le
          _ = (K : ℝ) ^ (ε * (1 / ε)) := (Real.rpow_mul hK0 ε (1 / ε)).symm
          _ = (K : ℝ) := by
                rw [mul_one_div_cancel (ne_of_gt hε0), Real.rpow_one]
      have hpow_nat : (q + r - 1) ^ r ≤ K := by exact_mod_cast hpow_le
      have hram := ramsey_bound q (r + 1)
      have hram_le : SimpleGraph.ramseyNumber q (r + 1) ≤ K := by
        have hrb := hram.1
        have hidx1 : q + (r + 1) - 2 = q + r - 1 := by omega
        have hidx2 : r + 1 - 1 = r := by omega
        rw [hidx1, hidx2] at hrb
        exact hrb.trans ((choose_le_pow_self (q + r - 1) r).trans hpow_nat)
      let G := closeGraph (uncorruptedTranscript P) ε
      have hno_indep : G.IndepSetFree (r + 1) :=
        indepSetFree_closeGraph (uncorruptedTranscript P) hε0
      rcases hram.2 G hram_le with ⟨Γ, hΓ⟩ | ⟨s, hs⟩
      · refine ⟨Γ, ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
        · rw [hΓ.2]; exact hq_ge
        · by_cases heq : x₁ = x₂
          · subst heq
            rw [hammingDist_self, Nat.cast_zero]
            have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            nlinarith
          · exact ((closeGraph_adj (uncorruptedTranscript P) ε).mp (hΓ.1 hx₁ hx₂ heq)).2
      · exact (hno_indep s hs).elim

/-! ### Lemma `lem:12-0` (repaired): Asymmetric Section-2 attack independent of Bob's advice -/

/-- Double-counting ordered edges of a simple graph:
`#(univ.offDiag.filter G.Adj) = 2 * #G.edgeFinset`. -/
private theorem card_offDiag_adj_eq_two_mul_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((univ : Finset V).offDiag.filter fun p ↦ G.Adj p.1 p.2).card = 2 * G.edgeFinset.card := by
  classical
  have h1 : ((univ : Finset V).offDiag.filter fun p ↦ G.Adj p.1 p.2).card =
      ∑ v : V, G.degree v := by
    have hsum : ∑ v : V, G.degree v =
        ∑ v : V, ((univ : Finset V).filter fun w ↦ G.Adj v w).card := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hsum]
    have hcard_eq : ((univ : Finset V).offDiag.filter fun p ↦ G.Adj p.1 p.2).card =
        ∑ v : V, (((univ : Finset V).offDiag.filter fun p ↦ G.Adj p.1 p.2).filter
          fun p ↦ p.1 = v).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨u, w⟩
        simp only [mem_biUnion, mem_univ, mem_filter, true_and]
        exact ⟨fun h ↦ ⟨u, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
      · intro u _ v _ huv
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro p _ h1 h2
        exact huv (h1.symm.trans h2)
    rw [hcard_eq]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_offDiag] at hp
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [← hp.2]; exact hp.1.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨(v, w), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨⟨⟨Finset.mem_univ _, Finset.mem_univ _, G.ne_of_adj hw.2⟩, hw.2⟩, rfl⟩
  rw [h1, SimpleGraph.sum_degrees_eq_twice_card_edges]

/-- Lemma `lem:12-0` (`arXiv:2305.04376`, main.tex:617 — repaired with `0 < ε ≤ 1 / 4`,
`3 / ε ≤ |X|`, and `x₂` corruption bound `(ε / 8) * A + (1 / 2 + ε) * B`): given Alice's
schedule and strategy on `X`, there exist two distinct inputs `x₁ ≠ x₂` (independent of Bob's
strategy or advice) such that for every Bob strategy `bobSend`, there exists a transcript `T`
giving Bob identical views with at most `(1 / 2 + 2 * ε) * A + (1 / 2 + ε) * B` corruptions
for `x₁` and at most `(ε / 8) * A + (1 / 2 + ε) * B` corruptions for `x₂`. -/
theorem exists_attack_half_zero {X : Type*} [Fintype X] {n : ℕ}
    (speaker : Fin n → Party)
    (aliceSend : X → (t : Fin n) → (Fin t → Bool) → Bool)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hK : 3 / ε ≤ (Fintype.card X : ℝ))
    (hn : 3 * Real.log (1 / ε) / ε ^ 3 < (n : ℝ)) :
    ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧
      ∀ (bobSend : (t : Fin n) → (Fin t → Bool) → Bool),
        let P : InteractiveProtocol X n := ⟨speaker, aliceSend, bobSend⟩
        ∃ T₁ T₂ : Fin n → Bool,
          bobView P (OnlineAdversary.ofTarget T₁) x₁ =
            bobView P (OnlineAdversary.ofTarget T₂) x₂ ∧
          (corruptions P (OnlineAdversary.ofTarget T₁) x₁ : ℝ) ≤
            (1 / 2 + 2 * ε) * aliceCount speaker + (1 / 2 + ε) * bobCount speaker ∧
          (corruptions P (OnlineAdversary.ofTarget T₂) x₂ : ℝ) ≤
            (ε / 8) * aliceCount speaker + (1 / 2 + ε) * bobCount speaker := by
  classical
  set A := aliceCount speaker
  set B := bobCount speaker
  have hAB : A + B = n := aliceCount_add_bobCount speaker
  have hABR : (A : ℝ) + (B : ℝ) = (n : ℝ) := by exact_mod_cast hAB
  let P₀ : InteractiveProtocol X n := ⟨speaker, aliceSend, fun _ _ ↦ false⟩
  have halice_indep : ∀ (bobSend : (t : Fin n) → (Fin t → Bool) → Bool) (x : X)
      (b : Fin B → Bool),
      aliceString (⟨speaker, aliceSend, bobSend⟩ : InteractiveProtocol X n) x b =
        aliceString P₀ x b :=
    fun bobSend x b ↦ aliceString_bobSend_indep speaker aliceSend bobSend (fun _ _ ↦ false) x b
  by_cases hBsmall : (B : ℝ) ≤ (ε / 4) * (n : ℝ)
  · -- Case 1: `B ≤ (ε / 4) * (A + B)`. Fix `b₀ = 0` and pick any close pair from `cor:turan`.
    let b₀ : Fin B → Bool := fun _ ↦ false
    let s : X → Fin A → Bool := fun x ↦ aliceString P₀ x b₀
    have hedge := card_close_pairs_ge s hε0 hε1 hK
    have hKpos : (0 : ℝ) < (Fintype.card X : ℝ) := lt_of_lt_of_le (by positivity) hK
    have hpos : (0 : ℝ) < ((closeGraph s ε).edgeFinset.card : ℝ) :=
      lt_of_lt_of_le (by positivity) hedge
    obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x₁ x₂ =>
      have hadj := (closeGraph_adj s ε).mp he
      refine ⟨x₁, x₂, hadj.1, fun bobSend ↦ ?_⟩
      let P : InteractiveProtocol X n := ⟨speaker, aliceSend, bobSend⟩
      let a := s x₂
      let T := combineTranscript speaker a b₀
      refine ⟨T, T, bobView_ofTarget_eq_of_alice_eq P x₁ x₂ fun _ _ ↦ rfl, ?_, ?_⟩
      · rw [corruptions_ofTarget_combineTranscript P a b₀ x₁, halice_indep bobSend x₁ b₀,
          Nat.cast_add]
        have hbob_le : (hammingDist b₀ (bobString P a) : ℝ) ≤ (B : ℝ) := by
          have h1 : hammingDist b₀ (bobString P a) ≤ Fintype.card (Fin B) :=
            hammingDist_le_card_fintype
          rw [Fintype.card_fin] at h1
          exact Nat.cast_le.mpr h1
        have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
        have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
        have hdist : (hammingDist (s x₁) (s x₂) : ℝ) ≤ (1 / 2 + ε) * A := hadj.2
        nlinarith
      · rw [corruptions_ofTarget_combineTranscript P a b₀ x₂, halice_indep bobSend x₂ b₀,
          hammingDist_self, zero_add]
        have hbob_le : (hammingDist b₀ (bobString P a) : ℝ) ≤ (B : ℝ) := by
          have h1 : hammingDist b₀ (bobString P a) ≤ Fintype.card (Fin B) :=
            hammingDist_le_card_fintype
          rw [Fintype.card_fin] at h1
          exact Nat.cast_le.mpr h1
        have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
        nlinarith
  · -- Case 2: `B > (ε / 4) * (A + B)`. Average over `b` and apply Hoeffding for each `bobSend`.
    push Not at hBsmall
    set K := Fintype.card X
    have hK_ge2 : 2 ≤ K := by
      have h12 : (12 : ℝ) ≤ (K : ℝ) := by
        have : (12 : ℝ) ≤ 3 / ε := by
          rw [le_div_iff₀ hε0]; linarith
        linarith
      have : (2 : ℝ) ≤ (K : ℝ) := by linarith
      exact_mod_cast this
    let G : (Fin B → Bool) → SimpleGraph X := fun b ↦ closeGraph (fun x ↦ aliceString P₀ x b) ε
    have hsum_ge :
        (2 : ℝ) ^ B * (ε * (K : ℝ) ^ 2) ≤
          ∑ b : Fin B → Bool,
            (((univ : Finset X).offDiag.filter fun p ↦ (G b).Adj p.1 p.2).card : ℝ) := by
      have hpt : ∀ b : Fin B → Bool,
          ε * (K : ℝ) ^ 2 ≤
            (((univ : Finset X).offDiag.filter fun p ↦ (G b).Adj p.1 p.2).card : ℝ) := by
        intro b
        rw [card_offDiag_adj_eq_two_mul_edges (G b), Nat.cast_mul, Nat.cast_ofNat]
        have hge := card_close_pairs_ge (fun x ↦ aliceString P₀ x b) hε0 hε1 hK
        linarith
      calc
        (2 : ℝ) ^ B * (ε * (K : ℝ) ^ 2)
            = ∑ _b : Fin B → Bool, (ε * (K : ℝ) ^ 2) := by
              rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ∑ b : Fin B → Bool,
              (((univ : Finset X).offDiag.filter fun p ↦ (G b).Adj p.1 p.2).card : ℝ) :=
              Finset.sum_le_sum fun b _ ↦ hpt b
    have hdouble :
        (∑ b : Fin B → Bool,
            (((univ : Finset X).offDiag.filter fun p ↦ (G b).Adj p.1 p.2).card : ℝ)) =
          ∑ p ∈ (univ : Finset X).offDiag,
            (#{b : Fin B → Bool | (G b).Adj p.1 p.2} : ℝ) := by
      have hnat :
          (∑ b : Fin B → Bool,
              ((univ : Finset X).offDiag.filter fun p ↦ (G b).Adj p.1 p.2).card) =
            ∑ p ∈ (univ : Finset X).offDiag,
              #{b : Fin B → Bool | (G b).Adj p.1 p.2} := by
        calc
          (∑ b : Fin B → Bool,
              ((univ : Finset X).offDiag.filter fun p ↦ (G b).Adj p.1 p.2).card)
              = ∑ b : Fin B → Bool,
                  ∑ p ∈ (univ : Finset X).offDiag, if (G b).Adj p.1 p.2 then 1 else 0 := by
                refine Finset.sum_congr rfl fun b _ ↦ Finset.card_filter _ _
          _ = ∑ p ∈ (univ : Finset X).offDiag,
                ∑ b : Fin B → Bool, if (G b).Adj p.1 p.2 then 1 else 0 := Finset.sum_comm
          _ = ∑ p ∈ (univ : Finset X).offDiag,
                #{b : Fin B → Bool | (G b).Adj p.1 p.2} := by
                refine Finset.sum_congr rfl fun p _ ↦ (Finset.card_filter _ _).symm
      exact_mod_cast hnat
    have hoff_card : ((univ : Finset X).offDiag).card = K * K - K := by
      rw [Finset.offDiag_card, card_univ]
    have hoff_ne : ((univ : Finset X).offDiag).Nonempty := by
      rw [← Finset.card_pos, hoff_card]
      have : K < K * K := by nlinarith
      omega
    have hex_p : ∃ p ∈ (univ : Finset X).offDiag,
        ε * (2 : ℝ) ^ B ≤ (#{b : Fin B → Bool | (G b).Adj p.1 p.2} : ℝ) := by
      by_contra hno
      push Not at hno
      have hlt := Finset.sum_lt_sum_of_nonempty hoff_ne hno
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hoff_le : (((univ : Finset X).offDiag).card : ℝ) ≤ (K : ℝ) ^ 2 := by
        have hnat : ((univ : Finset X).offDiag).card ≤ K * K := by
          rw [hoff_card]; exact Nat.sub_le _ _
        have hR : (((univ : Finset X).offDiag).card : ℝ) ≤ (K : ℝ) * (K : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hpos2 : (0 : ℝ) ≤ ε * (2 : ℝ) ^ B := by positivity
      have hbound : (((univ : Finset X).offDiag).card : ℝ) * (ε * (2 : ℝ) ^ B) ≤
          (2 : ℝ) ^ B * (ε * (K : ℝ) ^ 2) := by nlinarith
      linarith
    obtain ⟨⟨x₁, x₂⟩, hp_mem, hp_cnt⟩ := hex_p
    rw [Finset.mem_offDiag] at hp_mem
    refine ⟨x₁, x₂, hp_mem.2.2, fun bobSend ↦ ?_⟩
    let P : InteractiveProtocol X n := ⟨speaker, aliceSend, bobSend⟩
    let aFn : (Fin B → Bool) → Fin A → Bool := fun b ↦ aliceString P x₂ b
    let β : (Fin B → Bool) → Fin B → Bool := fun b ↦ bobString P (aFn b)
    have hβ_causal := bobString_causal P aFn fun b₁ b₂ i hb ↦ aliceString_causal P x₂ hb
    have hhoeff := card_causal_hammingDist_gt_le_exp β hβ_causal (le_of_lt hε0)
    have hexp_lt : Real.exp (-2 * (B : ℝ) * ε ^ 2) < ε := by
      have hB_gt : 3 * Real.log (1 / ε) / (4 * ε ^ 2) < (B : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hn (by positivity : 0 < ε / 4)
        have h1 : (ε / 4) * (3 * Real.log (1 / ε) / ε ^ 3) =
            3 * Real.log (1 / ε) / (4 * ε ^ 2) := by field_simp
        linarith
      have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
      have harg : -2 * (B : ℝ) * ε ^ 2 < Real.log ε := by
        have hmul : 3 * Real.log (1 / ε) < 4 * (B : ℝ) * ε ^ 2 := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ε ^ 2)).mp hB_gt
          linarith
        have hlog1 : Real.log (1 / ε) = -Real.log ε := by
          rw [one_div, Real.log_inv]
        linarith
      calc
        Real.exp (-2 * (B : ℝ) * ε ^ 2) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr harg
        _ = ε := Real.exp_log hε0
    have hbad_lt_good :
        #{b : Fin B → Bool | ((1 / 2 + ε) * B : ℝ) < (hammingDist b (β b) : ℝ)} <
          #{b : Fin B → Bool | (G b).Adj x₁ x₂} := by
      have hR : (#{b : Fin B → Bool | ((1 / 2 + ε) * B : ℝ) < (hammingDist b (β b) : ℝ)} : ℝ) <
          (#{b : Fin B → Bool | (G b).Adj x₁ x₂} : ℝ) := by
        have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
        have h1 : Real.exp (-2 * (B : ℝ) * ε ^ 2) * (2 : ℝ) ^ B < ε * (2 : ℝ) ^ B :=
          mul_lt_mul_of_pos_right hexp_lt h2B
        linarith
      exact_mod_cast hR
    have hex_good_b : ∃ b : Fin B → Bool,
        (G b).Adj x₁ x₂ ∧ (hammingDist b (β b) : ℝ) ≤ (1 / 2 + ε) * B := by
      by_contra hno
      push Not at hno
      have hsub : (univ.filter fun b : Fin B → Bool ↦ (G b).Adj x₁ x₂) ⊆
          (univ.filter fun b : Fin B → Bool ↦
            ((1 / 2 + ε) * B : ℝ) < (hammingDist b (β b) : ℝ)) := by
        intro b hb
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨Finset.mem_univ _, hno b hb.2⟩
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨b, hb_adj, hb_dist⟩ := hex_good_b
    let T := combineTranscript speaker (aFn b) b
    refine ⟨T, T, bobView_ofTarget_eq_of_alice_eq P x₁ x₂ fun _ _ ↦ rfl, ?_, ?_⟩
    · rw [corruptions_ofTarget_combineTranscript P (aFn b) b x₁, Nat.cast_add]
      have hdist1 : (hammingDist (aliceString P x₁ b) (aFn b) : ℝ) ≤ (1 / 2 + ε) * A := by
        have h := ((closeGraph_adj (fun x ↦ aliceString P₀ x b) ε).mp hb_adj).2
        rw [← halice_indep bobSend x₁ b, ← halice_indep bobSend x₂ b] at h
        exact h
      have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
      have hB_dist' : (hammingDist b (bobString P (aFn b)) : ℝ) ≤ (1 / 2 + ε) * B := hb_dist
      nlinarith
    · rw [corruptions_ofTarget_combineTranscript P (aFn b) b x₂, hammingDist_self, zero_add]
      have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
      have hB_dist' : (hammingDist b (bobString P (aFn b)) : ℝ) ≤ (1 / 2 + ε) * B := hb_dist
      nlinarith

/-- Advice-indexed formulation of Lemma `lem:12-0` matching the source wording
("for any advice `α` that Bob receives at the beginning of the protocol"). -/
theorem exists_attack_half_zero_with_advice {X Adv : Type*} [Fintype X] {n : ℕ}
    (speaker : Fin n → Party)
    (aliceSend : X → (t : Fin n) → (Fin t → Bool) → Bool)
    (bobSend : Adv → (t : Fin n) → (Fin t → Bool) → Bool)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hK : 3 / ε ≤ (Fintype.card X : ℝ))
    (hn : 3 * Real.log (1 / ε) / ε ^ 3 < (n : ℝ)) :
    ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧
      ∀ α : Adv,
        let P : InteractiveProtocol X n := ⟨speaker, aliceSend, bobSend α⟩
        ∃ T₁ T₂ : Fin n → Bool,
          bobView P (OnlineAdversary.ofTarget T₁) x₁ =
            bobView P (OnlineAdversary.ofTarget T₂) x₂ ∧
          (corruptions P (OnlineAdversary.ofTarget T₁) x₁ : ℝ) ≤
            (1 / 2 + 2 * ε) * aliceCount speaker + (1 / 2 + ε) * bobCount speaker ∧
          (corruptions P (OnlineAdversary.ofTarget T₂) x₂ : ℝ) ≤
            (ε / 8) * aliceCount speaker + (1 / 2 + ε) * bobCount speaker := by
  obtain ⟨x₁, x₂, hne, hall⟩ := exists_attack_half_zero speaker aliceSend hε0 hε1 hK hn
  exact ⟨x₁, x₂, hne, fun α ↦ hall (bobSend α)⟩

/-! ### Lemma `lem:attack3`: Combining Section 1 (`lem:big-set`) and Section 2 (`lem:12-0`) -/

/-- Elementary lower bound `2 ≤ Real.log 10`. -/
private theorem two_le_log_ten' : (2 : ℝ) ≤ Real.log 10 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 < 10 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  rw [← Real.log_exp 2]
  exact le_of_lt (Real.log_lt_log (Real.exp_pos 2) h2)

/-- Elementary inequality `x / 2 ≤ 2 ^ x` for nonnegative reals `x ≥ 0` (via
`e^(x log 2) ≥ 1 + x log 2` and `1 / 2 ≤ log 2`). -/
private theorem half_le_two_rpow {x : ℝ} (hx : 0 ≤ x) : x / 2 ≤ (2 : ℝ) ^ x := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) < 2 := by
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact le_of_lt (Real.log_lt_log (Real.exp_pos _) hsq)
  have hexp : 1 + x * Real.log 2 ≤ Real.exp (x * Real.log 2) := by
    linarith [Real.add_one_le_exp (x * Real.log 2)]
  have hrpow : (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hrpow, mul_comm (Real.log 2) x]
  nlinarith

/-- Lemma `lem:attack3` (`arXiv:2305.04376`, main.tex:676): for `0 < ε < 1 / 10`,
`141 * log(1 / ε) / (26 * ε^3) < k`, and any protocol with `k ≤ A₁ + A₂` split at
`n₁ = 21 * n / 47`, Attack 3 succeeds with corrupting at most
`max ((1 / 2 + 2 * ε) * A₂ + (1 / 2 + ε) * B₂)
     ((1 / 2 + ε) * A₁ + (1 / 2 + ε) * B₁ + (1 / 2 + ε) * B₂)` bits. -/
theorem attack3_succeeds {k n : ℕ} (P : InteractiveProtocol (Fin k → Bool) n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hk : 141 * Real.log (1 / ε) / (26 * ε ^ 3) < (k : ℝ))
    (hA : k ≤ aliceCount P.speaker) :
    let n₁ := 21 * n / 47
    let hsplit : n₁ ≤ n := by omega
    let A₁ := aliceCount (splitFirst P hsplit).speaker
    let B₁ := bobCount (splitFirst P hsplit).speaker
    let A₂ := aliceCount (splitSecond P hsplit (fun _ _ ↦ false) (fun _ ↦ false)).speaker
    let B₂ := bobCount (splitSecond P hsplit (fun _ _ ↦ false) (fun _ ↦ false)).speaker
    AttackSucceedsWithBits P
      (max ((1 / 2 + 2 * ε) * A₂ + (1 / 2 + ε) * B₂)
        ((1 / 2 + ε) * A₁ + (1 / 2 + ε) * B₁ + (1 / 2 + ε) * B₂)) := by
  intro n₁ hsplit A₁ B₁ A₂ B₂
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (1 / ε) := by
    have h10 : (10 : ℝ) < 1 / ε := by
      rw [lt_div_iff₀ hε0]; linarith
    exact two_le_log_ten'.trans (le_of_lt (Real.log_lt_log (by norm_num) h10))
  have hn_ge_k : k ≤ n := by
    have htot := aliceCount_add_bobCount P.speaker
    omega
  have hn_large : 10 ≤ n := by
    have h10R : (10 : ℝ) < (k : ℝ) := by
      have hε3 : ε ^ 3 < 1 / 1000 := by
        have h1 : ε ^ 2 < 1 / 100 := by nlinarith
        nlinarith
      have hbound : (10 : ℝ) < 141 * Real.log (1 / ε) / (26 * ε ^ 3) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      linarith
    have hk_gt10 : 10 < k := by exact_mod_cast h10R
    omega
  let P₁ := splitFirst P hsplit
  have hε2_pos : 0 < ε / 2 := by linarith
  have hε2_le1 : ε / 2 ≤ 1 := by linarith
  obtain ⟨Γ, hΓ_card, hΓ_dist⟩ := exists_close_uncorrupted_subset P₁ hε2_pos hε2_le1
  have hΓ_ge : 3 / ε ≤ (Fintype.card Γ : ℝ) := by
    rw [Fintype.card_coe]
    have hcardX : (Fintype.card (Fin k → Bool) : ℝ) = (2 : ℝ) ^ k := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcardX] at hΓ_card
    have hpow : ((2 : ℝ) ^ k) ^ (ε / 2) = (2 : ℝ) ^ ((ε / 2) * k) := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    rw [hpow] at hΓ_card
    have hx_nonneg : 0 ≤ (ε / 2) * (k : ℝ) := by positivity
    have h2_ge := half_le_two_rpow hx_nonneg
    have hεk : (ε / 2) * (k : ℝ) / 2 ≥ 5 / ε := by
      have h1 : (ε / 2) * (141 * Real.log (1 / ε) / (26 * ε ^ 3)) / 2 =
          141 * Real.log (1 / ε) / (104 * ε ^ 2) := by field_simp; ring
      have h2 : 5 / ε ≤ 141 * Real.log (1 / ε) / (104 * ε ^ 2) := by
        rw [div_le_div_iff₀ hε0 (by positivity)]
        have h104 : 520 * ε ≤ 141 * Real.log (1 / ε) := by nlinarith
        have hrew : 5 * (104 * ε ^ 2) = (520 * ε) * ε := by ring
        rw [hrew]
        nlinarith
      have hmul : (ε / 2) * (141 * Real.log (1 / ε) / (26 * ε ^ 3)) / 2 <
          (ε / 2) * (k : ℝ) / 2 := by nlinarith
      linarith
    have hinv : 1 / (ε / 2) = 2 / ε := by field_simp
    have h523 : 5 / ε - 2 / ε = 3 / ε := by ring
    linarith
  have hn₂_gt : 3 * Real.log (1 / ε) / ε ^ 3 < ((n - n₁ : ℕ) : ℝ) := by
    have hge : (26 : ℝ) * n / 47 ≤ ((n - n₁ : ℕ) : ℝ) := by
      have hnat : 26 * n ≤ 47 * (n - n₁) := by dsimp only [n₁]; omega
      have hR : (26 : ℝ) * n ≤ 47 * ((n - n₁ : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge_k
    have h26k : 3 * Real.log (1 / ε) / ε ^ 3 < (26 : ℝ) * n / 47 := by
      have h1 : (26 : ℝ) * (141 * Real.log (1 / ε) / (26 * ε ^ 3)) / 47 =
          3 * Real.log (1 / ε) / ε ^ 3 := by field_simp; ring
      nlinarith
    linarith
  -- Condition Section 2 on Alice having seen `uncorruptedTranscript P₁ x` in Section 1.
  let aliceHist₁ : (Fin k → Bool) → Fin n₁ → Bool := fun x ↦ uncorruptedTranscript P₁ x
  let speaker₂ : Fin (n - n₁) → Party :=
    (splitSecond P hsplit aliceHist₁ (fun _ ↦ false)).speaker
  let aliceSend₂ : Γ → (t : Fin (n - n₁)) → (Fin t → Bool) → Bool :=
    fun x t hist ↦ (splitSecond P hsplit aliceHist₁ (fun _ ↦ false)).aliceSend x.1 t hist
  obtain ⟨u₁, u₂, hu_ne, hall⟩ :=
    exists_attack_half_zero speaker₂ aliceSend₂ hε0 (by linarith) hΓ_ge hn₂_gt
  let x₁ : Fin k → Bool := u₁.1
  let x₂ : Fin k → Bool := u₂.1
  have hx_ne : x₁ ≠ x₂ := fun h ↦ hu_ne (Subtype.ext h)
  let bobHist₁ : Fin n₁ → Bool := uncorruptedTranscript P₁ x₁
  let P₂ := splitSecond P hsplit aliceHist₁ bobHist₁
  have hP₂_sp : P₂.speaker = speaker₂ :=
    splitSecond_speaker_eq P hsplit aliceHist₁ aliceHist₁ bobHist₁ (fun _ ↦ false)
  have hP₂_alice : ∀ (u : Γ) (t : Fin (n - n₁)) (hist : Fin t → Bool),
      P₂.aliceSend u.1 t hist = aliceSend₂ u t hist := by
    intro u t hist
    have h := splitSecond_aliceSend_eq P hsplit aliceHist₁ bobHist₁ (fun _ ↦ false)
    exact congrFun (congrFun (congrFun h u.1) t) hist
  obtain ⟨T₂₁, T₂₂, hv₂_sub, hcor₂₁_sub, hcor₂₂_sub⟩ := hall P₂.bobSend
  -- Relate the subtype protocol `⟨speaker₂, aliceSend₂, P₂.bobSend⟩` to `P₂`.
  let P₂sub : InteractiveProtocol Γ (n - n₁) := ⟨speaker₂, aliceSend₂, P₂.bobSend⟩
  have hrun_sub : ∀ (adv : OnlineAdversary (n - n₁)) (u : Γ) (t : Fin (n - n₁)),
      run P₂sub adv u t = run P₂ adv u.1 t := by
    intro adv u t
    suffices hgen : ∀ (m : ℕ) (hm : m < n - n₁),
        run P₂sub adv u ⟨m, hm⟩ = run P₂ adv u.1 ⟨m, hm⟩ from hgen t.1 t.2
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let t₀ : Fin (n - n₁) := ⟨m, hm⟩
      have hfst : (run P₂sub adv u t₀).1 = (run P₂ adv u.1 t₀).1 := by
        cases hsp : P₂.speaker t₀
        · have hsp' : P₂sub.speaker t₀ = .alice := by
            dsimp only [P₂sub]; rw [← hP₂_sp]; exact hsp
          rw [run_fst_alice P₂sub _ u hsp', run_fst_alice P₂ _ u.1 hsp]
          have hal : P₂sub.aliceSend u t₀ = P₂.aliceSend u.1 t₀ :=
            funext fun hist ↦ (hP₂_alice u t₀ hist).symm
          rw [hal]
          congr 1; funext r
          have hr := ih r.1 r.2 (Nat.lt_trans r.2 hm)
          rw [hr]
          simp only [P₂sub, hP₂_sp]
        · have hsp' : P₂sub.speaker t₀ = .bob := by
            dsimp only [P₂sub]; rw [← hP₂_sp]; exact hsp
          rw [run_fst_bob P₂sub _ u hsp', run_fst_bob P₂ _ u.1 hsp]
          have hbb : P₂sub.bobSend t₀ = P₂.bobSend t₀ := rfl
          rw [hbb]
          congr 1; funext r
          have hr := ih r.1 r.2 (Nat.lt_trans r.2 hm)
          rw [hr]
          simp only [P₂sub, hP₂_sp]
      have hsnd : (run P₂sub adv u t₀).2 = (run P₂ adv u.1 t₀).2 := by
        rw [run_snd, run_snd, hfst]
        congr 1; funext r
        exact ih r.1 r.2 (Nat.lt_trans r.2 hm)
      exact Prod.ext hfst hsnd
  have hcor_sub_eq : ∀ (adv : OnlineAdversary (n - n₁)) (u : Γ),
      corruptions P₂sub adv u = corruptions P₂ adv u.1 :=
    fun adv u ↦ corruptions_eq_of_run_eq (hrun_sub adv u)
  have hv₂ : bobView P₂ (OnlineAdversary.ofTarget T₂₁) x₁ =
      bobView P₂ (OnlineAdversary.ofTarget T₂₂) x₂ := by
    rw [bobView_ofTarget_eq, bobView_ofTarget_eq]
    rw [bobView_ofTarget_eq, bobView_ofTarget_eq] at hv₂_sub
    simp only [hP₂_sp]
    exact hv₂_sub
  -- Assemble the full two-section adversaries for `x₁` and `x₂`.
  let adv₁_sec1 := OnlineAdversary.noCorruption n₁
  let T₁_mix := mixTranscript P₁.speaker (uncorruptedTranscript P₁ x₁)
    (uncorruptedTranscript P₁ x₂)
  let adv₂_sec1 := OnlineAdversary.ofTarget T₁_mix
  let adv₁ := concatAdversary hsplit adv₁_sec1 (OnlineAdversary.ofTarget T₂₁)
  let adv₂ := concatAdversary hsplit adv₂_sec1 (OnlineAdversary.ofTarget T₂₂)
  have hA₁_cond : ∀ r : Fin n₁, P₁.speaker r = .bob →
      transcript P₁ adv₁_sec1 x₁ r = aliceHist₁ x₁ r := fun r _ ↦
    congrFun (transcript_noCorruption P₁ x₁) r
  have hB₁_cond : ∀ r : Fin n₁, P₁.speaker r = .alice →
      transcript P₁ adv₁_sec1 x₁ r = bobHist₁ r := fun r _ ↦
    congrFun (transcript_noCorruption P₁ x₁) r
  have hA₂_cond : ∀ r : Fin n₁, P₁.speaker r = .bob →
      transcript P₁ adv₂_sec1 x₂ r = aliceHist₁ x₂ r := by
    intro r hr
    rw [transcript_ofTarget]
    exact mixTranscript_bob _ _ hr
  have hB₂_cond : ∀ r : Fin n₁, P₁.speaker r = .alice →
      transcript P₁ adv₂_sec1 x₂ r = bobHist₁ r := by
    intro r hr
    rw [transcript_ofTarget]
    exact mixTranscript_alice _ _ hr
  have hA₂_eq : aliceCount speaker₂ = A₂ := by
    dsimp only [speaker₂, A₂]
    rw [splitSecond_speaker_eq P hsplit aliceHist₁ (fun _ _ ↦ false)
      (fun _ ↦ false) (fun _ ↦ false)]
  have hB₂_eq : bobCount speaker₂ = B₂ := by
    dsimp only [speaker₂, B₂]
    rw [splitSecond_speaker_eq P hsplit aliceHist₁ (fun _ _ ↦ false)
      (fun _ ↦ false) (fun _ ↦ false)]
  have hcor₂₁ : (corruptions P₂ (OnlineAdversary.ofTarget T₂₁) x₁ : ℝ) ≤
      (1 / 2 + 2 * ε) * A₂ + (1 / 2 + ε) * B₂ := by
    rw [← hcor_sub_eq (OnlineAdversary.ofTarget T₂₁) u₁]
    simpa only [hA₂_eq, hB₂_eq] using hcor₂₁_sub
  have hcor₂₂ : (corruptions P₂ (OnlineAdversary.ofTarget T₂₂) x₂ : ℝ) ≤
      (ε / 8) * A₂ + (1 / 2 + ε) * B₂ := by
    rw [← hcor_sub_eq (OnlineAdversary.ofTarget T₂₂) u₂]
    simpa only [hA₂_eq, hB₂_eq] using hcor₂₂_sub
  have hA₂_le_2n₁ : (A₂ : ℝ) ≤ 2 * ((A₁ : ℝ) + (B₁ : ℝ)) := by
    have h1 : A₁ + B₁ = n₁ := aliceCount_add_bobCount P₁.speaker
    have h2 : A₂ + B₂ = n - n₁ := by
      rw [← hA₂_eq, ← hB₂_eq]; exact aliceCount_add_bobCount speaker₂
    have hnat : n - n₁ ≤ 2 * n₁ := by dsimp only [n₁]; omega
    have hnat2 : A₂ ≤ 2 * (A₁ + B₁) := by omega
    exact_mod_cast hnat2
  rw [attackSucceedsWithBits_iff]
  refine ⟨x₁, x₂, hx_ne, adv₁, adv₂, ?_, ?_, ?_⟩
  · rw [corruptions_concatAdversary P hsplit aliceHist₁ bobHist₁ adv₁_sec1
      (OnlineAdversary.ofTarget T₂₁) x₁ hA₁_cond hB₁_cond,
      corruptions_noCorruption, zero_add]
    exact hcor₂₁.trans (le_max_left _ _)
  · rw [corruptions_concatAdversary P hsplit aliceHist₁ bobHist₁ adv₂_sec1
      (OnlineAdversary.ofTarget T₂₂) x₂ hA₂_cond hB₂_cond,
      corruptions_ofTarget_mixTranscript P₁ x₁ x₂, Nat.cast_add]
    have hsec1 : (hammingDist (uncorruptedTranscript P₁ x₁)
        (uncorruptedTranscript P₁ x₂) : ℝ) ≤ (1 / 2 + ε / 2) * n₁ :=
      hΓ_dist x₁ u₁.2 x₂ u₂.2
    have hn₁_eq : (n₁ : ℝ) = (A₁ : ℝ) + (B₁ : ℝ) := by
      exact_mod_cast (aliceCount_add_bobCount P₁.speaker).symm
    rw [hn₁_eq] at hsec1
    have hsum_le :
        (hammingDist (uncorruptedTranscript P₁ x₁) (uncorruptedTranscript P₁ x₂) : ℝ) +
          (corruptions P₂ (OnlineAdversary.ofTarget T₂₂) x₂ : ℝ) ≤
          (1 / 2 + ε) * A₁ + (1 / 2 + ε) * B₁ + (1 / 2 + ε) * B₂ := by
      nlinarith
    exact hsum_le.trans (le_max_right _ _)
  · exact bobView_concatAdversary_eq P hsplit aliceHist₁ bobHist₁
      hA₁_cond hB₁_cond hA₂_cond hB₂_cond
      (bobView_noCorruption_eq_mixTranscript P₁ x₁ x₂ (uncorruptedTranscript P₁ x₂))
      hv₂

end Papers.arxiv_2305_04376

end
