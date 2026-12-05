module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binghui Peng, Aviad Rubinstein, "Fast swap
   regret minimization and applications to approximate correlated equilibria", arXiv:2310.19647,
   https://arxiv.org/abs/2310.19647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19647.Sparsification
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage-1 Two-Party Communication Protocol for Approximate Correlated Equilibria

This module formalizes the Stage-1 sampling communication protocol (`main.tex:761–786`, Section
4.2) of Binghui Peng and Aviad Rubinstein, *Fast swap regret minimization and applications to
approximate correlated equilibria* (`arXiv:2310.19647`). Alice runs swap-regret minimization
over quantized strategies, sends `K = O((log n)^2 / ε^3)` samples per round, and Bob replies
with his empirical best response `j_t`. After `T ≤ (log n)^{O(1/ε)}` rounds, the empirical
distribution `stage1EmpPMF` is an `(ε / 4)`-CE with column support size at most `T` and failure
probability at most `n^{-log n / ε}`.

## Main definitions

* `Papers.arxiv_2310_19647.bobBestResponse`, `Papers.arxiv_2310_19647.stage1State`:
  Bob best responses and deterministic Stage-1 state evolution from Alice private coins.
* `Papers.arxiv_2310_19647.commStage1Protocol`:
  `Cslib.Communication.Protocol` executing the `T` rounds of Stage 1.
* `Papers.arxiv_2310_19647.stage1EmpPMF`:
  the empirical Stage-1 joint distribution `p_q = (1 / T) ∑_{t < T} q_t ⊗ δ_{j_t}`.

## Main results

* `Papers.arxiv_2310_19647.stage1EmpPMF_isApproxCE_of_good`,
  `Papers.arxiv_2310_19647.stage1Good_failure_le`:
  deterministic correctness and sequential Hoeffding concentration bound for Stage 1.
* `Papers.arxiv_2310_19647.exists_stage1_aliceOutput_commProtocol`:
  Stage-1 Alice-output protocol (`main.tex:761–786`) using `(log n)^{O(1/ε)}` bits with error at
  most `n^{-log n / ε}`.
-/

public section

namespace Papers.arxiv_2310_19647

open Finset Function Real
open Cslib Cslib.GameTheory Cslib.Communication Cslib.Probability.PMF
open scoped ENNReal

section CommunicationComplexity

/-- Bob's best response to the empirical uniform strategy over `K` sampled actions of Alice
(`main.tex:765`). -/
noncomputable def bobBestResponse {n K : ℕ} (hn : 0 < n) (uB : Fin n → Fin n → ℝ)
    (samples : Fin K → Fin n) : Fin n :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  Classical.choose (exists_max_image (univ : Finset (Fin n))
    (fun j ↦ ∑ k : Fin K, uB (samples k) j) univ_nonempty)

theorem bobBestResponse_spec {n K : ℕ} (hn : 0 < n) (uB : Fin n → Fin n → ℝ)
    (samples : Fin K → Fin n) (j : Fin n) :
    ∑ k : Fin K, uB (samples k) j ≤
      ∑ k : Fin K, uB (samples k) (bobBestResponse hn uB samples) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := Classical.choose_spec (exists_max_image (univ : Finset (Fin n))
    (fun j' ↦ ∑ k : Fin K, uB (samples k) j') univ_nonempty)
  exact h.2 j (mem_univ j)

/-- Quantized bit-length `b_q` for sampling Alice's strategies with `L¹` error `≤ ε / 16`. -/
noncomputable def commQuantBits (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 (max 1 (Nat.ceil (32 * (n : ℝ) / ε)))

theorem commQuantBits_le (n : ℕ) (ε : ℝ) :
    commQuantBits n ε ≤ max 1 (Nat.ceil (32 * (n : ℝ) / ε)) := by
  unfold commQuantBits
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le

theorem commQuantBits_l1_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    2 * (n : ℝ) / (2 : ℝ) ^ commQuantBits n ε ≤ ε / 16 := by
  have hceil : 32 * (n : ℝ) / ε ≤ ((2 ^ commQuantBits n ε : ℕ) : ℝ) := by
    have h1 : 32 * (n : ℝ) / ε ≤ (max 1 (Nat.ceil (32 * (n : ℝ) / ε)) : ℕ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have h2 : max 1 (Nat.ceil (32 * (n : ℝ) / ε)) ≤ 2 ^ commQuantBits n ε :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    exact h1.trans (by exact_mod_cast h2)
  have hpow : 32 * (n : ℝ) / ε ≤ (2 : ℝ) ^ commQuantBits n ε := by simpa using hceil
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ ε / 16 by positivity)
  have hsimp : ε / 16 * (32 * (n : ℝ) / ε) = 2 * (n : ℝ) := by field_simp; ring
  linarith

/-- Stage-1 Alice strategy at round `t` given Alice's history `rHist`. -/
noncomputable def stage1AliceProb {n : ℕ} (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (rHist : ℕ → Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  alg (fun s i ↦ min 1 (max 0 (rHist s i))) t

theorem stage1AliceProb_nonneg {n : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (rHist : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) :
    0 ≤ stage1AliceProb alg rHist t i :=
  halg.nonneg (fun _ _ _ ↦ ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩) i

theorem sum_stage1AliceProb {n : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (rHist : ℕ → Fin n → ℝ) (t : ℕ) :
    ∑ i, stage1AliceProb alg rHist t i = 1 :=
  halg.sum_eq_one (fun _ _ _ ↦ ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩)

theorem stage1AliceProb_congr {n : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) {rHist rHist' : ℕ → Fin n → ℝ} {t : ℕ}
    (heq : ∀ s < t, rHist s = rHist' s) :
    stage1AliceProb alg rHist t = stage1AliceProb alg rHist' t :=
  halg.congr (fun _ _ _ ↦ ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩) fun s hs ↦ by
    funext j
    simp [heq s hs]

/-- Quantized Alice strategy `q_t = quantizePMF (p_t) b_q` at round `t`. -/
noncomputable def stage1QuantPMF {n : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (b_q : ℕ) (rHist : ℕ → Fin n → ℝ) (t : ℕ) : PMF (Fin n) :=
  quantizePMF (stage1AliceProb alg rHist t) (stage1AliceProb_nonneg halg rHist t)
    (sum_stage1AliceProb halg rHist t) b_q

/-- Empirical Stage-1 joint distribution `p_q = (1 / T) ∑_{t < T} q_t ⊗ δ_{j_t}` built from
Alice's quantized strategies `q_t` and Bob's responses `jVec : ℕ → Fin n`. -/
noncomputable def stage1EmpProb {n : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (b_q T : ℕ) (rHist : ℕ → Fin n → ℝ) (jVec : ℕ → Fin n)
    (x : Fin n × Fin n) : ℝ :=
  (∑ t ∈ range T, if jVec t = x.2 then (stage1QuantPMF halg b_q rHist t x.1).toReal else 0) / T

theorem stage1EmpProb_nonneg {n : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (b_q T : ℕ) (rHist : ℕ → Fin n → ℝ) (jVec : ℕ → Fin n)
    (x : Fin n × Fin n) :
    0 ≤ stage1EmpProb halg b_q T rHist jVec x := by
  unfold stage1EmpProb
  refine div_nonneg (sum_nonneg fun t _ ↦ ?_) (Nat.cast_nonneg T)
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem sum_stage1EmpProb {n : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (b_q : ℕ) {T : ℕ} (hT : 0 < T)
    (rHist : ℕ → Fin n → ℝ) (jVec : ℕ → Fin n) :
    ∑ x : Fin n × Fin n, stage1EmpProb halg b_q T rHist jVec x = 1 := by
  unfold stage1EmpProb
  rw [← sum_div, sum_comm]
  have hterm : ∀ t ∈ range T,
      (∑ x : Fin n × Fin n,
        if jVec t = x.2 then (stage1QuantPMF halg b_q rHist t x.1).toReal else 0) = 1 :=
    fun t _ ↦ by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n,
            if jVec t = j then (stage1QuantPMF halg b_q rHist t i).toReal else 0) =
            (stage1QuantPMF halg b_q rHist t i).toReal := fun i ↦ by
        simp
      simp_rw [hinner]
      exact sum_toReal _
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT))

/-- Empirical Stage-1 joint `PMF (Fin n × Fin n)`. -/
noncomputable def stage1EmpPMF {n : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (b_q : ℕ) {T : ℕ} (hT : 0 < T)
    (rHist : ℕ → Fin n → ℝ) (jVec : ℕ → Fin n) : PMF (Fin n × Fin n) :=
  pmfOfProb (stage1EmpProb halg b_q T rHist jVec) (stage1EmpProb_nonneg halg b_q T rHist jVec)
    (sum_stage1EmpProb halg b_q hT rHist jVec)

theorem stage1EmpPMF_toReal {n : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (b_q : ℕ) {T : ℕ} (hT : 0 < T)
    (rHist : ℕ → Fin n → ℝ) (jVec : ℕ → Fin n) (x : Fin n × Fin n) :
    (stage1EmpPMF halg b_q hT rHist jVec x).toReal =
      (∑ t ∈ range T,
        if jVec t = x.2 then (stage1QuantPMF halg b_q rHist t x.1).toReal else 0) / T := by
  rw [stage1EmpPMF, pmfOfProb_toReal, stage1EmpProb]

theorem stage1EmpPMF_apply {n : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (b_q : ℕ) {T : ℕ} (hT : 0 < T)
    (rHist : ℕ → Fin n → ℝ) (jVec : ℕ → Fin n) (x : Fin n × Fin n) :
    stage1EmpPMF halg b_q hT rHist jVec x =
      ENNReal.ofReal ((∑ t ∈ range T,
        if jVec t = x.2 then (stage1QuantPMF halg b_q rHist t x.1).toReal else 0) / T) := by
  rw [stage1EmpPMF, pmfOfProb_apply, stage1EmpProb]

theorem colSupport_stage1EmpPMF_subset {n : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (b_q : ℕ) {T : ℕ} (hT : 0 < T)
    (rHist : ℕ → Fin n → ℝ) (jVec : ℕ → Fin n) :
    colSupport (stage1EmpPMF halg b_q hT rHist jVec) ⊆ (range T).image jVec := by
  intro j hj
  rw [mem_colSupport_iff] at hj
  obtain ⟨i, hne⟩ := hj
  have hpos : (stage1EmpPMF halg b_q hT rHist jVec (i, j)).toReal ≠ 0 := by
    rw [ENNReal.toReal_ne_zero]
    exact ⟨hne, PMF.apply_ne_top _ _⟩
  rw [stage1EmpPMF, pmfOfProb_toReal, stage1EmpProb] at hpos
  have hsum_ne : (∑ t ∈ range T,
      if jVec t = j then (stage1QuantPMF halg b_q rHist t i).toReal else 0) ≠ 0 := fun hz ↦ by
    rw [hz, zero_div] at hpos
    exact hpos rfl
  obtain ⟨t, ht, hne_t⟩ := exists_ne_zero_of_sum_ne_zero hsum_ne
  have hjeq : jVec t = j := by
    by_contra hneq
    exact hne_t (by simp [hneq])
  exact mem_image.mpr ⟨t, ht, hjeq⟩

theorem card_colSupport_stage1EmpPMF_le {n : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (b_q : ℕ) {T : ℕ} (hT : 0 < T)
    (rHist : ℕ → Fin n → ℝ) (jVec : ℕ → Fin n) :
    (colSupport (stage1EmpPMF halg b_q hT rHist jVec)).card ≤ T := by
  calc (colSupport (stage1EmpPMF halg b_q hT rHist jVec)).card
      ≤ ((range T).image jVec).card := card_le_card (colSupport_stage1EmpPMF_subset halg b_q hT _ _)
    _ ≤ (range T).card := card_image_le
    _ = T := card_range T

/-- Deterministic Stage-1 state evolution from Alice's private coins
`c₁ : Fin T → Fin K → BitString b_q`: returns `(rHist, jVec)` after `t` rounds of Stage 1
(`main.tex:761–767`). -/
noncomputable def stage1State {n T K b_q : ℕ} (hn : 0 < n)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    (uA uB : Fin n → Fin n → ℝ) (c₁ : Fin T → Fin K → BitString b_q) :
    (t : ℕ) → t ≤ T → (ℕ → Fin n → ℝ) × (ℕ → Fin n)
  | 0, _ => (fun _ _ ↦ 0, fun _ ↦ ⟨0, hn⟩)
  | t + 1, ht =>
      let prev := stage1State hn alg halg uA uB c₁ t (by omega)
      let samples : Fin K → Fin n := fun k ↦
        quantizeDecode (stage1AliceProb alg prev.1 t) (stage1AliceProb_nonneg halg prev.1 t)
          (sum_stage1AliceProb halg prev.1 t) b_q (c₁ ⟨t, ht⟩ k)
      let j_t := bobBestResponse hn uB samples
      (update prev.1 t (fun i ↦ uA i j_t), update prev.2 t j_t)

private theorem stage1State_eq_of_eq {n T K b_q : ℕ} (hn : 0 < n)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    (uA uB : Fin n → Fin n → ℝ) (c₁ : Fin T → Fin K → BitString b_q)
    {t₁ t₂ : ℕ} (h : t₁ = t₂) (h₁ : t₁ ≤ T) (h₂ : t₂ ≤ T) :
    stage1State hn alg halg uA uB c₁ t₁ h₁ = stage1State hn alg halg uA uB c₁ t₂ h₂ := by
  subst h; rfl

/-- Auxiliary recursive step for `commStage1Protocol`, polymorphic in Alice's auxiliary state
`α`. -/
noncomputable def commStage1ProtocolGo {n T K b_q : ℕ} {α Z : Type*} (hn : 0 < n)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    (cont : (Fin T → Fin n) →
      Protocol ((Fin n → Fin n → ℝ) × (Fin T → Fin K → BitString b_q) × α)
        (Fin n → Fin n → ℝ) Z) :
    (rem : ℕ) → (rem ≤ T) → (ℕ → Fin n) →
      Protocol ((Fin n → Fin n → ℝ) × (Fin T → Fin K → BitString b_q) × α)
        (Fin n → Fin n → ℝ) Z
  | 0, _, jVec => cont fun t ↦ jVec t.1
  | rem + 1, hrem, jVec =>
      let t := T - (rem + 1)
      let ht : t < T := by omega
      aliceSendVec K n hn
        (fun x k ↦
          let rHist : ℕ → Fin n → ℝ := fun s i ↦ if s < t then x.1 i (jVec s) else 0
          quantizeDecode (stage1AliceProb alg rHist t) (stage1AliceProb_nonneg halg rHist t)
            (sum_stage1AliceProb halg rHist t) b_q (x.2.1 ⟨t, ht⟩ k))
        fun samples ↦
          bobSendFin n hn (fun uB ↦ bobBestResponse hn uB samples) fun j_t ↦
            commStage1ProtocolGo hn alg halg cont rem (by omega) (update jVec t j_t)

/-- Deterministic Stage-1 communication protocol (before Stage 2): Alice sends `K` quantized samples
per round, Bob replies with his best response `j_t`, and the protocol continues with `cont` given
Bob's full sequence `jVec : Fin T → Fin n` (`main.tex:761–767`). Note Alice's message depends ONLY
on `(uA, c₁)` and Bob's message depends ONLY on `uB`! -/
noncomputable def commStage1Protocol {n T K b_q : ℕ} {α Z : Type*} (hn : 0 < n)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    (cont : (Fin T → Fin n) →
      Protocol ((Fin n → Fin n → ℝ) × (Fin T → Fin K → BitString b_q) × α)
        (Fin n → Fin n → ℝ) Z) :
    Protocol ((Fin n → Fin n → ℝ) × (Fin T → Fin K → BitString b_q) × α)
      (Fin n → Fin n → ℝ) Z :=
  commStage1ProtocolGo hn alg halg cont T le_rfl (fun _ ↦ ⟨0, hn⟩)

theorem stage1State_rHist_eq {n T K b_q : ℕ} (hn : 0 < n)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    (uA uB : Fin n → Fin n → ℝ) (c₁ : Fin T → Fin K → BitString b_q) :
    ∀ (t : ℕ) (ht : t ≤ T) (s : ℕ),
      (stage1State hn alg halg uA uB c₁ t ht).1 s =
        if s < t then fun i ↦ uA i ((stage1State hn alg halg uA uB c₁ t ht).2 s) else 0
  | 0, _, s => by simp [stage1State]; rfl
  | t + 1, ht, s => by
    simp only [stage1State]
    by_cases hst : s = t
    · subst hst
      simp
    · rw [update_of_ne hst, update_of_ne hst,
        stage1State_rHist_eq hn alg halg uA uB c₁ t (by omega)]
      have hiff : (s < t) ↔ (s < t + 1) := by omega
      simp [hiff]

theorem stage1State_jVec_agree {n T K b_q : ℕ} (hn : 0 < n)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    (uA uB : Fin n → Fin n → ℝ) (c₁ : Fin T → Fin K → BitString b_q) :
    ∀ (t₁ t₂ : ℕ) (ht₁ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) (s : ℕ), s < t₁ →
      (stage1State hn alg halg uA uB c₁ t₁ (le_trans ht₁ ht₂)).2 s =
        (stage1State hn alg halg uA uB c₁ t₂ ht₂).2 s := by
  intro t₁ t₂ ht₁ ht₂ s hs
  induction t₂ with
  | zero => omega
  | succ t₂ ih =>
    by_cases heq : t₁ = t₂ + 1
    · subst heq; rfl
    · have hle : t₁ ≤ t₂ := by omega
      have hne : s ≠ t₂ := by omega
      simpa only [stage1State, update_of_ne hne] using ih hle (by omega)

theorem run_commStage1ProtocolGo {n T K b_q : ℕ} {α Z : Type*} (hn : 0 < n)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    (cont : (Fin T → Fin n) →
      Protocol ((Fin n → Fin n → ℝ) × (Fin T → Fin K → BitString b_q) × α)
        (Fin n → Fin n → ℝ) Z)
    (uA uB : Fin n → Fin n → ℝ) (c₁ : Fin T → Fin K → BitString b_q) (aux : α) :
    ∀ (rem : ℕ) (hrem : rem ≤ T) (jVec : ℕ → Fin n),
      (∀ s < T - rem,
        jVec s = (stage1State hn alg halg uA uB c₁ (T - rem) (Nat.sub_le T rem)).2 s) →
      (commStage1ProtocolGo hn alg halg cont rem hrem jVec).run (uA, c₁, aux) uB =
        (cont fun t ↦ (stage1State hn alg halg uA uB c₁ T le_rfl).2 t.1).run (uA, c₁, aux) uB
  | 0, _, jVec, hj => by
    simp only [commStage1ProtocolGo, Nat.sub_zero] at hj ⊢
    have hfun : (fun t : Fin T ↦ jVec t.1) =
        fun t : Fin T ↦ (stage1State hn alg halg uA uB c₁ T le_rfl).2 t.1 :=
      funext fun t ↦ hj t.1 t.2
    rw [hfun]
  | rem + 1, hrem, jVec, hj => by
    simp only [commStage1ProtocolGo, run_aliceSendVec, run_bobSendFin]
    set t := T - (rem + 1) with ht_def
    have ht : t < T := by omega
    have hstep : T - rem = t + 1 := by omega
    have hj' : ∀ s < t, jVec s = (stage1State hn alg halg uA uB c₁ t (by omega)).2 s := fun s hs ↦
      hj s (by omega)
    let rHist : ℕ → Fin n → ℝ := fun s i ↦ if s < t then uA i (jVec s) else 0
    have hr_eq : ∀ s < t, rHist s = (stage1State hn alg halg uA uB c₁ t (by omega)).1 s :=
      fun s hs ↦ by
        rw [stage1State_rHist_eq hn alg halg uA uB c₁ t (by omega) s]
        simp only [rHist, hs, ↓reduceIte, hj' s hs]
    have hprob_eq : stage1AliceProb alg rHist t =
        stage1AliceProb alg (stage1State hn alg halg uA uB c₁ t (by omega)).1 t :=
      stage1AliceProb_congr halg hr_eq
    have hsamp_eq : (fun k ↦ quantizeDecode (stage1AliceProb alg rHist t)
          (stage1AliceProb_nonneg halg rHist t) (sum_stage1AliceProb halg rHist t) b_q
          (c₁ ⟨t, ht⟩ k)) =
        (fun k ↦ quantizeDecode
          (stage1AliceProb alg (stage1State hn alg halg uA uB c₁ t (by omega)).1 t)
          (stage1AliceProb_nonneg halg _ t) (sum_stage1AliceProb halg _ t) b_q (c₁ ⟨t, ht⟩ k)) := by
      funext k
      congr 1
    refine run_commStage1ProtocolGo hn alg halg cont uA uB c₁ aux rem (by omega) _ fun s hs ↦ ?_
    rw [stage1State_eq_of_eq hn alg halg uA uB c₁ hstep (Nat.sub_le T rem) (by omega)]
    simp only [stage1State]
    by_cases hst : s = t
    · subst hst
      change update jVec t _ t = update (stage1State hn alg halg uA uB c₁ t (by omega)).2 t _ t
      rw [update_self, update_self]
      exact congrArg (bobBestResponse hn uB) hsamp_eq
    · have hst' : s ≠ T - (rem + 1) := by omega
      rw [update_of_ne hst', update_of_ne hst]
      exact hj' s (by omega)

theorem run_commStage1Protocol {n T K b_q : ℕ} {α Z : Type*} (hn : 0 < n)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    (cont : (Fin T → Fin n) →
      Protocol ((Fin n → Fin n → ℝ) × (Fin T → Fin K → BitString b_q) × α)
        (Fin n → Fin n → ℝ) Z)
    (uA uB : Fin n → Fin n → ℝ) (c₁ : Fin T → Fin K → BitString b_q) (aux : α) :
    (commStage1Protocol hn alg halg cont).run (uA, c₁, aux) uB =
      (cont fun t ↦ (stage1State hn alg halg uA uB c₁ T le_rfl).2 t.1).run (uA, c₁, aux) uB :=
  run_commStage1ProtocolGo hn alg halg cont uA uB c₁ aux T le_rfl _ (by simp)

theorem depth_commStage1ProtocolGo_le {n T K b_q d : ℕ} {α Z : Type*} (hn : 0 < n)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    {cont : (Fin T → Fin n) →
      Protocol ((Fin n → Fin n → ℝ) × (Fin T → Fin K → BitString b_q) × α)
        (Fin n → Fin n → ℝ) Z}
    (hcont : ∀ jVec, (cont jVec).depth ≤ d) :
    ∀ (rem : ℕ) (hrem : rem ≤ T) (jVec : ℕ → Fin n),
      (commStage1ProtocolGo hn alg halg cont rem hrem jVec).depth ≤
        rem * ((K + 1) * Nat.clog 2 n) + d
  | 0, _, _ => by simpa [commStage1ProtocolGo] using hcont _
  | rem + 1, hrem, jVec => by
    simp only [commStage1ProtocolGo]
    refine (depth_aliceSendVec_le hn fun samples ↦
      depth_bobSendFin_le hn fun j_t ↦
        depth_commStage1ProtocolGo_le hn alg halg hcont rem (by omega) (update jVec _ j_t)).trans ?_
    have : K * Nat.clog 2 n + (Nat.clog 2 n + (rem * ((K + 1) * Nat.clog 2 n) + d)) =
        (rem + 1) * ((K + 1) * Nat.clog 2 n) + d := by ring
    omega

theorem depth_commStage1Protocol_le {n T K b_q d : ℕ} {α Z : Type*} (hn : 0 < n)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    {cont : (Fin T → Fin n) →
      Protocol ((Fin n → Fin n → ℝ) × (Fin T → Fin K → BitString b_q) × α)
        (Fin n → Fin n → ℝ) Z}
    (hcont : ∀ jVec, (cont jVec).depth ≤ d) :
    (commStage1Protocol hn alg halg cont).depth ≤ T * ((K + 1) * Nat.clog 2 n) + d :=
  depth_commStage1ProtocolGo_le hn alg halg hcont T le_rfl _

/-- Stage-1 good concentration event for Bob: in every round `t < T` and for every action `j`,
Bob's empirical payoff estimate from Alice's `K` quantized samples is within `γ` of the true
expected payoff under `q_t = stage1QuantPMF halg b_q rHist t`. -/
def Stage1Good {n T K b_q : ℕ} (hn : 0 < n)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    (uA uB : Fin n → Fin n → ℝ) (γ : ℝ) (t : ℕ) (ht : t ≤ T)
    (c₁ : Fin T → Fin K → BitString b_q) : Prop :=
  ∀ s (hs : s < t) (j : Fin n),
    let rHist := (stage1State hn alg halg uA uB c₁ s (by omega)).1
    let q_s := stage1QuantPMF halg b_q rHist s
    let samples : Fin K → Fin n := fun k ↦
      quantizeDecode (stage1AliceProb alg rHist s) (stage1AliceProb_nonneg halg rHist s)
        (sum_stage1AliceProb halg rHist s) b_q (c₁ ⟨s, by omega⟩ k)
    |(∑ k : Fin K, uB (samples k) j) / K - ∑ i : Fin n, (q_s i).toReal * uB i j| ≤ γ

/-- Deterministic Stage-1 correctness (`main.tex:769–783`): on `Stage1Good` with `γ = ε / 16`, if
Alice's algorithm has swap regret `≤ (ε / 8) * T` and `2 n / 2^{b_q} ≤ ε / 16`, then `stage1EmpPMF`
is an `(ε / 4)`-CE with column support size at most `T`. -/
theorem stage1EmpPMF_isApproxCE_of_good {n T K b_q : ℕ} (hn : 0 < n) (hT : 0 < T) (hK : 0 < K)
    {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ} (halg : IsCausalOnlineAlg 1 alg)
    {uA uB : Fin n → Fin n → ℝ}
    (hA : ∀ i j, uA i j ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) (hq : 2 * (n : ℝ) / (2 : ℝ) ^ b_q ≤ ε / 16)
    (hswap : ∀ r : ℕ → Fin n → ℝ, (∀ t < T, ∀ i, r t i ∈ Set.Icc (0 : ℝ) 1) →
      @swapRegret (Fin n) _ ⟨⟨0, hn⟩⟩ (alg r) r T ≤ (ε / 8) * T)
    {c₁ : Fin T → Fin K → BitString b_q}
    (hgood : Stage1Good hn alg halg uA uB (ε / 16) T le_rfl c₁) :
    let st := stage1State hn alg halg uA uB c₁ T le_rfl
    (twoPlayerGame uA uB).IsApproxCE (ε / 4)
      (twoPlayerSimplex (stage1EmpPMF halg b_q hT st.1 st.2)) := by
  intro st
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [isApproxCE_twoPlayerSimplex_iff]
  have hr_mem : ∀ t < T, ∀ i, st.1 t i ∈ Set.Icc (0 : ℝ) 1 := fun t ht i ↦ by
    rw [stage1State_rHist_eq hn alg halg uA uB c₁ T le_rfl t]
    simp only [ht, ↓reduceIte]
    exact hA i (st.2 t)
  refine ⟨fun φA ↦ ?_, fun φB ↦ ?_⟩
  · -- Alice's swap gain on `p_q`: swap regret on `p_t` (`≤ ε / 8`) + quantization (`≤ ε / 16`).
    have halg_eq : ∀ t < T, stage1AliceProb alg st.1 t = alg st.1 t := fun t ht ↦
      halg.congr (fun _ _ _ ↦ ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩) fun s hs ↦ by
        funext j
        have hm := hr_mem s (lt_trans hs ht) j
        simp only [max_eq_right hm.1, min_eq_right hm.2]
    have hsum_eq : ∑ x : Fin n × Fin n,
          (stage1EmpPMF halg b_q hT st.1 st.2 x).toReal * (uA (φA x.1) x.2 - uA x.1 x.2) =
        (∑ t ∈ range T, ∑ i : Fin n,
          (stage1QuantPMF halg b_q st.1 t i).toReal * (st.1 t (φA i) - st.1 t i)) / T := by
      simp_rw [stage1EmpPMF, pmfOfProb_toReal, stage1EmpProb, div_mul_eq_mul_div, sum_mul,
        ← sum_div]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun t ht ↦ ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ ↦ ?_
      have hite : ∀ j : Fin n,
          (if st.2 t = j then (stage1QuantPMF halg b_q st.1 t i).toReal else 0) *
            (uA (φA i) j - uA i j) =
          if st.2 t = j then
            (stage1QuantPMF halg b_q st.1 t i).toReal * (uA (φA i) j - uA i j) else 0 :=
        fun j ↦ by split_ifs <;> ring
      simp_rw [hite]
      simp only [sum_ite_eq, mem_univ, ↓reduceIte]
      rw [stage1State_rHist_eq hn alg halg uA uB c₁ T le_rfl t]
      simp [st, mem_range.mp ht]
    rw [hsum_eq, div_le_iff₀ hTpos]
    have hdiff : (∑ t ∈ range T, ∑ i : Fin n,
          (stage1QuantPMF halg b_q st.1 t i).toReal * (st.1 t (φA i) - st.1 t i)) -
        swapRegretAt (alg st.1) st.1 T φA ≤ (ε / 16) * T := by
      rw [swapRegretAt_eq_sum_sub, ← sum_sub_distrib]
      calc ∑ t ∈ range T,
              ((∑ i : Fin n,
                  (stage1QuantPMF halg b_q st.1 t i).toReal * (st.1 t (φA i) - st.1 t i)) -
                ∑ i : Fin n, alg st.1 t i * (st.1 t (φA i) - st.1 t i))
          ≤ ∑ _t ∈ range T, (ε / 16) := by
            refine sum_le_sum fun t ht ↦ ?_
            rw [← sum_sub_distrib, ← halg_eq t (mem_range.mp ht)]
            calc ∑ i : Fin n,
                    ((stage1QuantPMF halg b_q st.1 t i).toReal * (st.1 t (φA i) - st.1 t i) -
                      stage1AliceProb alg st.1 t i * (st.1 t (φA i) - st.1 t i))
                = ∑ i : Fin n, ((stage1QuantPMF halg b_q st.1 t i).toReal -
                    stage1AliceProb alg st.1 t i) * (st.1 t (φA i) - st.1 t i) :=
                  sum_congr rfl fun _ _ ↦ by ring
              _ ≤ ∑ i : Fin n, |(stage1QuantPMF halg b_q st.1 t i).toReal -
                    stage1AliceProb alg st.1 t i| := by
                  refine sum_le_sum fun i _ ↦ ?_
                  have hbd : |st.1 t (φA i) - st.1 t i| ≤ 1 := by
                    rw [abs_le]
                    have h1 := hr_mem t (mem_range.mp ht) (φA i)
                    have h2 := hr_mem t (mem_range.mp ht) i
                    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
                  calc _ ≤ |_| := le_abs_self _
                    _ = |_| * |st.1 t (φA i) - st.1 t i| := abs_mul _ _
                    _ ≤ |_| * 1 := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
                    _ = |_| := mul_one _
              _ ≤ 2 * (n : ℝ) / (2 : ℝ) ^ b_q := quantizePMF_l1_le _ _ _ b_q
              _ ≤ ε / 16 := hq
        _ = (ε / 16) * T := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    have hreg := (swapRegretAt_le_swapRegret (alg st.1) st.1 T φA).trans (hswap st.1 hr_mem)
    nlinarith
  · -- Bob's swap gain on `p_q` (`main.tex:779–783`).
    have hsum_eq : ∑ x : Fin n × Fin n,
          (stage1EmpPMF halg b_q hT st.1 st.2 x).toReal * (uB x.1 (φB x.2) - uB x.1 x.2) =
        (∑ t ∈ range T, ∑ i : Fin n,
          (stage1QuantPMF halg b_q st.1 t i).toReal *
            (uB i (φB (st.2 t)) - uB i (st.2 t))) / T := by
      simp_rw [stage1EmpPMF, pmfOfProb_toReal, stage1EmpProb, div_mul_eq_mul_div, sum_mul,
        ← sum_div]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ ↦ ?_
      have hite : ∀ j : Fin n,
          (if st.2 t = j then (stage1QuantPMF halg b_q st.1 t i).toReal else 0) *
            (uB i (φB j) - uB i j) =
          if st.2 t = j then
            (stage1QuantPMF halg b_q st.1 t i).toReal * (uB i (φB j) - uB i j) else 0 :=
        fun j ↦ by split_ifs <;> ring
      simp_rw [hite]
      simp
    rw [hsum_eq, div_le_iff₀ hTpos]
    calc ∑ t ∈ range T, ∑ i : Fin n,
            (stage1QuantPMF halg b_q st.1 t i).toReal * (uB i (φB (st.2 t)) - uB i (st.2 t))
        ≤ ∑ _t ∈ range T, (ε / 8) := by
          refine sum_le_sum fun t ht ↦ ?_
          have htT : t < T := mem_range.mp ht
          -- By causality, `stage1QuantPMF` at round `t` depends only on the first `t` rounds.
          have hr_pre : ∀ s < t, st.1 s = (stage1State hn alg halg uA uB c₁ t (by omega)).1 s :=
            fun s hs ↦ by
              rw [stage1State_rHist_eq hn alg halg uA uB c₁ T le_rfl s,
                stage1State_rHist_eq hn alg halg uA uB c₁ t (by omega) s]
              simp only [lt_trans hs htT, hs, ↓reduceIte]
              have hj := stage1State_jVec_agree hn alg halg uA uB c₁ t T (by omega) le_rfl s hs
              rw [hj]
          have hq_eq : stage1QuantPMF halg b_q st.1 t =
              stage1QuantPMF halg b_q (stage1State hn alg halg uA uB c₁ t (by omega)).1 t := by
            unfold stage1QuantPMF
            have hp_eq := stage1AliceProb_congr halg hr_pre
            congr 1
          rw [hq_eq]
          let rHist_t := (stage1State hn alg halg uA uB c₁ t (by omega)).1
          let q_t := stage1QuantPMF halg b_q rHist_t t
          let samples_t : Fin K → Fin n := fun k ↦
            quantizeDecode (stage1AliceProb alg rHist_t t) (stage1AliceProb_nonneg halg rHist_t t)
              (sum_stage1AliceProb halg rHist_t t) b_q (c₁ ⟨t, htT⟩ k)
          have hjt : st.2 t = bobBestResponse hn uB samples_t := by
            have hj := stage1State_jVec_agree hn alg halg uA uB c₁ (t + 1) T (by omega) le_rfl t
              (Nat.lt_succ_self t)
            rw [← hj]
            simp [stage1State, rHist_t, samples_t]
          have hgood1 := abs_sub_le_iff.mp (hgood t htT (φB (st.2 t)))
          have hgood2 := abs_sub_le_iff.mp (hgood t htT (st.2 t))
          have hbr : (∑ k : Fin K, uB (samples_t k) (φB (st.2 t))) / K ≤
              (∑ k : Fin K, uB (samples_t k) (st.2 t)) / K := by
            rw [hjt]
            exact div_le_div_of_nonneg_right (bobBestResponse_spec hn uB samples_t _) hKpos.le
          have hsub_eq : ∑ i : Fin n, (q_t i).toReal * (uB i (φB (st.2 t)) - uB i (st.2 t)) =
              (∑ i : Fin n, (q_t i).toReal * uB i (φB (st.2 t))) -
                (∑ i : Fin n, (q_t i).toReal * uB i (st.2 t)) := by
            simp only [mul_sub, sum_sub_distrib]
          rw [hsub_eq]
          linarith [hgood1.2, hgood2.1, hbr]
      _ = (ε / 8) * T := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      _ ≤ (ε / 4) * T := by nlinarith

/-- Sequential Hoeffding failure bound for Stage 1 over uniform private coins
`c₁ : Fin T → Fin K → BitString b_q`: `Stage1Good` fails with probability at most
`t * n * 2 * exp (-2 * K * γ^2)`. -/
theorem stage1Good_failure_le {n T K b_q : ℕ} (hn : 0 < n) (hK : 0 < K)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    {uA uB : Fin n → Fin n → ℝ} (hB : ∀ i j, uB i j ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ (t : ℕ) (ht : t ≤ T),
      ((uniformOfFintype (Fin T → Fin K → BitString b_q)).toOuterMeasure
        {c₁ | ¬ Stage1Good hn alg halg uA uB γ t ht c₁}).toReal ≤
          (t : ℝ) * (n : ℝ) * (2 * exp (-2 * K * γ ^ 2))
  | 0, _ => by
    have hempty : {c₁ : Fin T → Fin K → BitString b_q |
        ¬ Stage1Good hn alg halg uA uB γ 0 (Nat.zero_le T) c₁} = ∅ := by
      ext c₁; simp [Stage1Good]
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    simp
  | t + 1, ht => by
    have ih := stage1Good_failure_le (T := T) (b_q := b_q) (uA := uA) hn hK alg halg hB hγ t
      (by omega)
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    -- Note `stage1State` up to step `t` depends ONLY on coordinates `s < t` of `c₁`, so replacing
    -- coordinate `⟨t, ht⟩` by a fresh independent uniform draw preserves the law.
    have hstate_upd : ∀ (c₁ : Fin T → Fin K → BitString b_q) (w : Fin K → BitString b_q)
        (s : ℕ) (hs : s ≤ t),
        stage1State hn alg halg uA uB (update c₁ ⟨t, ht⟩ w) s (by omega) =
          stage1State hn alg halg uA uB c₁ s (by omega) := by
      intro c₁ w s hs
      induction s with
      | zero => rfl
      | succ s ihs =>
        simp only [stage1State, ihs (by omega)]
        have hne : (⟨s, by omega⟩ : Fin T) ≠ ⟨t, ht⟩ := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        simp only [update_of_ne hne]
    have hgood_upd : ∀ (c₁ : Fin T → Fin K → BitString b_q) (w : Fin K → BitString b_q),
        Stage1Good hn alg halg uA uB γ t (by omega) (update c₁ ⟨t, ht⟩ w) ↔
          Stage1Good hn alg halg uA uB γ t (by omega) c₁ := by
      intro c₁ w
      constructor <;> intro h s hs j <;>
        have hne : (⟨s, by omega⟩ : Fin T) ≠ ⟨t, ht⟩ := by
          intro heq; have := congrArg Fin.val heq; simp at this; omega
      · have := h s hs j
        simpa only [hstate_upd c₁ w s (by omega), update_of_ne hne] using this
      · have := h s hs j
        simpa only [hstate_upd c₁ w s (by omega), update_of_ne hne] using this
    -- Rewrite uniform distribution on `c₁` by resampling coordinate `⟨t, ht⟩` independently!
    have hresamp : uniformOfFintype (Fin T → Fin K → BitString b_q) =
        (uniformOfFintype (Fin T → Fin K → BitString b_q)).bind fun c₁ ↦
          (uniformOfFintype (Fin K → BitString b_q)).map fun w ↦
            update c₁ ⟨t, ht⟩ w := by
      have h := uniformOfFintype_update (ι := Fin T) (γ := Fin K → BitString b_q) ⟨t, ht⟩
      conv_lhs => rw [← h]
      simp only [PMF.map, Function.comp_def]
      exact PMF.bind_comm _ _ _
    rw [hresamp]
    have hstep := toOuterMeasure_bind_failure_toReal_le
      (uniformOfFintype (Fin T → Fin K → BitString b_q))
      (fun c₁ ↦ (uniformOfFintype (Fin K → BitString b_q)).map fun w ↦ update c₁ ⟨t, ht⟩ w)
      {c₁ : Fin T → Fin K → BitString b_q | Stage1Good hn alg halg uA uB γ t (by omega) c₁}
      {c₁ : Fin T → Fin K → BitString b_q | ¬ Stage1Good hn alg halg uA uB γ (t + 1) ht c₁}
      (error := (n : ℝ) * (2 * exp (-2 * K * γ ^ 2)))
      (by positivity)
      (fun c₁ _ hgood_t ↦ ?_)
    · have hcompl : {c₁ : Fin T → Fin K → BitString b_q |
          Stage1Good hn alg halg uA uB γ t (by omega) c₁}ᶜ =
          {c₁ : Fin T → Fin K → BitString b_q |
            ¬ Stage1Good hn alg halg uA uB γ t (by omega) c₁} := rfl
      rw [hcompl] at hstep
      calc _ ≤ ((uniformOfFintype (Fin T → Fin K → BitString b_q)).toOuterMeasure
              {c₁ | ¬ Stage1Good hn alg halg uA uB γ t (by omega) c₁}).toReal +
              (n : ℝ) * (2 * exp (-2 * K * γ ^ 2)) := hstep
        _ ≤ (t : ℝ) * (n : ℝ) * (2 * exp (-2 * K * γ ^ 2)) +
              (n : ℝ) * (2 * exp (-2 * K * γ ^ 2)) := add_le_add ih le_rfl
        _ = ((t + 1 : ℕ) : ℝ) * (n : ℝ) * (2 * exp (-2 * K * γ ^ 2)) := by push_cast; ring
    · -- Single-round Hoeffding bound for coordinate `t` over uniform `Fin K → BitString b_q`.
      rw [PMF.toOuterMeasure_map_apply]
      let rHist := (stage1State hn alg halg uA uB c₁ t (by omega)).1
      let dec : BitString b_q → Fin n := quantizeDecode (stage1AliceProb alg rHist t)
        (stage1AliceProb_nonneg halg rHist t) (sum_stage1AliceProb halg rHist t) b_q
      let q_t := stage1QuantPMF halg b_q rHist t
      have hsub : (fun w ↦ update c₁ ⟨t, ht⟩ w) ⁻¹'
            {c' | ¬ Stage1Good hn alg halg uA uB γ (t + 1) ht c'} ⊆
          ⋃ j ∈ (univ : Finset (Fin n)),
            {w : Fin K → BitString b_q |
              γ ≤ |(∑ k : Fin K, uB (dec (w k)) j) / K -
                ∑ i : Fin n, (q_t i).toReal * uB i j|} := by
        intro w hnot
        have hnot_t : ¬ ∀ j : Fin n,
            |(∑ k : Fin K, uB (dec (w k)) j) / K - ∑ i : Fin n, (q_t i).toReal * uB i j| ≤ γ := by
          intro hall
          apply hnot
          intro s hs j
          by_cases hst : s = t
          · subst hst
            have h1 := hstate_upd c₁ w s le_rfl
            simpa only [h1, update_self] using hall j
          · have hlt : s < t := by omega
            have hg := (hgood_upd c₁ w).mpr hgood_t s hlt j
            exact hg
        push Not at hnot_t
        obtain ⟨j, hj⟩ := hnot_t
        exact Set.mem_biUnion (mem_univ j) hj.le
      refine (toOuterMeasure_mono_toReal _ hsub).trans ?_
      refine (toOuterMeasure_biUnion_toReal_le _ univ _).trans ?_
      calc ∑ j : Fin n, ((uniformOfFintype (Fin K → BitString b_q)).toOuterMeasure
              {w | γ ≤ |(∑ k : Fin K, uB (dec (w k)) j) / K -
                ∑ i : Fin n, (q_t i).toReal * uB i j|}).toReal
          ≤ ∑ _j : Fin n, 2 * exp (-2 * K * γ ^ 2) := by
            refine sum_le_sum fun j _ ↦ ?_
            -- Push uniform `Fin K → BitString b_q` through `dec` via `pi_uniformOfFintype`.
            rw [← pi_uniformOfFintype]
            have hhoeff := pi_sum_abs_sub_mean_ge_card_mul
              (fun _ : Fin K ↦ uniformOfFintype (BitString b_q))
              (fun _ w ↦ uB (dec w) j) (fun _ w _ ↦ hB (dec w) j) hγ
            simp only [Fintype.card_fin] at hhoeff
            have hmean : ∑ w : BitString b_q,
                  (uniformOfFintype (BitString b_q) w).toReal * uB (dec w) j =
                ∑ i : Fin n, (q_t i).toReal * uB i j := by
              rw [← sum_map_mul (uniformOfFintype (BitString b_q)) dec (fun i ↦ uB i j)]
              simp only [q_t, stage1QuantPMF, dec, quantizePMF_eq_map]
            simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hhoeff
            have hev : {w : Fin K → BitString b_q |
                γ ≤ |(∑ k : Fin K, uB (dec (w k)) j) / K - ∑ i : Fin n, (q_t i).toReal * uB i j|} =
                {w | (K : ℝ) * γ ≤ |(∑ k : Fin K, uB (dec (w k)) j) -
                  (K : ℝ) * ∑ i : Fin n, (q_t i).toReal * uB i j|} := by
              ext w
              simp only [Set.mem_ofPred_eq]
              have hd : (∑ k : Fin K, uB (dec (w k)) j) -
                  (K : ℝ) * ∑ i : Fin n, (q_t i).toReal * uB i j =
                  (K : ℝ) * ((∑ k : Fin K, uB (dec (w k)) j) / K -
                    ∑ i : Fin n, (q_t i).toReal * uB i j) := by field_simp
              rw [hd, abs_mul, abs_of_pos hKpos]
              exact (mul_le_mul_iff_right₀ hKpos).symm
            rw [hev]
            exact hhoeff
        _ = (n : ℝ) * (2 * exp (-2 * K * γ ^ 2)) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Stage-1 Alice-output protocol (`main.tex:761–786`)**: after exchanging
`T * (K + 1) * Nat.clog 2 n ≤ (log n)^{O(1/ε)}` bits (via `commStage1Protocol`), Alice knows an
`(ε / 4)`-approximate correlated equilibrium `stage1EmpPMF` with probability at least
`1 - n^{-log n / ε}`. -/
theorem exists_stage1_aliceOutput_commProtocol :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 3 ≤ n), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (T K b_q : ℕ) (hT : 0 < T) (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
          (halg : IsCausalOnlineAlg 1 alg),
          ((T * ((K + 1) * Nat.clog 2 n) : ℕ) : ℝ) ≤ (log (n : ℝ)) ^ (C / ε) ∧
          ∀ (uA uB : Fin n → Fin n → ℝ),
            (∀ i j, uA i j ∈ Set.Icc (0 : ℝ) 1) →
            (∀ i j, uB i j ∈ Set.Icc (0 : ℝ) 1) →
            1 - (n : ℝ) ^ (-log (n : ℝ) / ε) ≤
              ((uniformOfFintype (Fin T → Fin K → BitString b_q)).toOuterMeasure
                {c₁ |
                  let st := stage1State (by omega) alg halg uA uB c₁ T le_rfl
                  (twoPlayerGame uA uB).IsApproxCE (ε / 4)
                    (twoPlayerSimplex (stage1EmpPMF halg b_q hT st.1 st.2))}).toReal := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := fastSwapRegretT_le_log_pow
  set A : ℝ := 128 * (8 * C₀ + 4)
  set C : ℝ := 8 * C₀ + (16 * (A + 5) + 2) + 64
  refine ⟨C, by positivity, fun n hn ε hε0 hε1 ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set T := fastSwapRegretT n (ε / 8)
  set b_q := commQuantBits n ε
  set K := max 1 (Nat.ceil (A * (log (n : ℝ)) ^ 2 / ε ^ 3))
  have hT : 0 < T := fastSwapRegretT_pos n (ε / 8)
  have hK : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_gt1 : (1 : ℝ) < log (n : ℝ) := by
    have h1 := one_div_sixteen_le_log_log hn3R
    exact (Real.log_pos_iff hlog_pos.le).mp (by linarith)
  have hT_le : (T : ℝ) ≤ (log (n : ℝ)) ^ (8 * C₀ / ε) := by
    have h := hC₀ hn (show 0 < ε / 8 by linarith) (show ε / 8 ≤ 1 by linarith)
    simpa only [div_div_eq_mul_div, mul_comm (8 : ℝ) C₀] using h
  refine ⟨T, K, b_q, hT, fastSwapRegretAlg (ε / 8), fastSwapRegretAlg_isCausalOnlineAlg (ε / 8),
    ?_, fun uA uB hA hB ↦ ?_⟩
  · -- Bound `T * ((K + 1) * Nat.clog 2 n) ≤ (log n)^(C / ε)`.
    have hK_le : (K : ℝ) ≤ (log (n : ℝ)) ^ ((16 * (A + 5) + 2) / ε) := by
      have hK1 : (K : ℝ) ≤ (A + 1) * (log (n : ℝ)) ^ 2 / ε ^ 3 := by
        have hmax : (K : ℝ) = max (1 : ℝ) (Nat.ceil (A * (log (n : ℝ)) ^ 2 / ε ^ 3) : ℝ) := by
          simp only [K, Nat.cast_max, Nat.cast_one]
        rw [hmax]
        have h1le : (1 : ℝ) ≤ (log (n : ℝ)) ^ 2 / ε ^ 3 := by
          rw [le_div_iff₀ (pow_pos hε0 3)]
          have hsq : (1 : ℝ) ≤ (log (n : ℝ)) ^ 2 := by nlinarith
          have hcube : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
          linarith
        have hsplit : (A + 1) * (log (n : ℝ)) ^ 2 / ε ^ 3 =
            A * ((log (n : ℝ)) ^ 2 / ε ^ 3) + (log (n : ℝ)) ^ 2 / ε ^ 3 := by ring
        refine max_le (by nlinarith) ?_
        have hceil := (Nat.ceil_lt_add_one (a := A * (log (n : ℝ)) ^ 2 / ε ^ 3)
          (by positivity)).le
        have hsplit2 : A * ((log (n : ℝ)) ^ 2 / ε ^ 3) =
            A * (log (n : ℝ)) ^ 2 / ε ^ 3 := by ring
        linarith
      have hA_exp : A + 1 ≤ exp ((A + 1) / ε) :=
        ((Real.add_one_le_exp (A + 1)).trans' (by linarith)).trans
          (exp_le_exp.mpr (by rw [le_div_iff₀ hε0]; nlinarith))
      have hinv_exp : (1 / ε) ^ 3 ≤ exp (3 / ε) := by
        have h1 : 1 / ε ≤ exp (1 / ε) := (Real.add_one_le_exp (1 / ε)).trans' (by linarith)
        calc (1 / ε) ^ 3 ≤ (exp (1 / ε)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          _ = exp (3 / ε) := by rw [← exp_nat_mul]; congr 1; ring
      have hprod_exp : (A + 1) * (1 / ε) ^ 3 ≤ exp ((A + 5) / ε) := by
        calc (A + 1) * (1 / ε) ^ 3
            ≤ exp ((A + 1) / ε) * exp (3 / ε) :=
              mul_le_mul hA_exp hinv_exp (by positivity) (exp_pos _).le
          _ = exp ((A + 4) / ε) := by rw [← exp_add]; congr 1; ring
          _ ≤ exp ((A + 5) / ε) :=
              exp_le_exp.mpr (by rw [div_le_div_iff_of_pos_right hε0]; linarith)
      have hlog2 : (log (n : ℝ)) ^ 2 ≤ (log (n : ℝ)) ^ (2 / ε) := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le hlog_gt1.le (by rw [le_div_iff₀ hε0]; norm_num; linarith)
      calc (K : ℝ) ≤ (A + 1) * (log (n : ℝ)) ^ 2 / ε ^ 3 := hK1
        _ = ((A + 1) * (1 / ε) ^ 3) * (log (n : ℝ)) ^ 2 := by ring
        _ ≤ exp ((A + 5) / ε) * (log (n : ℝ)) ^ (2 / ε) :=
            mul_le_mul hprod_exp hlog2 (by positivity) (exp_pos _).le
        _ ≤ (log (n : ℝ)) ^ (16 * (A + 5) / ε) * (log (n : ℝ)) ^ (2 / ε) :=
            mul_le_mul_of_nonneg_right (exp_div_le_log_rpow hn3R (by positivity) hε0)
              (by positivity)
        _ = (log (n : ℝ)) ^ ((16 * (A + 5) + 2) / ε) := by
            rw [← rpow_add hlog_pos]; congr 1; ring
    have hclog_le : (Nat.clog 2 n : ℝ) ≤ 4 * log (n : ℝ) := by
      -- Since `2 ^ (clog 2 n - 1) < n` and `log 2 > 1 / 2`, `(clog 2 n - 1) / 2 < log n`.
      have hlog2 : (1 / 2 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
      by_cases hc : Nat.clog 2 n ≤ 1
      · have : (Nat.clog 2 n : ℝ) ≤ 1 := by exact_mod_cast hc
        linarith
      · have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
          by_contra hge
          have hle := (Nat.clog_le_iff_le_pow (b := 2) (x := n) (y := Nat.clog 2 n - 1)
            (by decide : 1 < 2)).mpr (by omega)
          omega
        have hltR : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < n := by exact_mod_cast hlt
        have hlog_lt := log_lt_log (by positivity) hltR
        rw [log_pow] at hlog_lt
        have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hsub] at hlog_lt
        nlinarith
    have h8_le : (8 : ℝ) * log (n : ℝ) ≤ (log (n : ℝ)) ^ (64 / ε) := by
      have h8e : (8 : ℝ) ≤ exp (3 / ε) := by
        have h83 : (8 : ℝ) ≤ exp 3 := by
          have := Real.exp_one_gt_d9
          have hp : (2.7182818283 : ℝ) ^ 3 ≤ exp 3 := by
            rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) this.le 3
          have h8' : (8 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 := by norm_num
          exact h8'.trans hp
        exact h83.trans (exp_le_exp.mpr (by rw [le_div_iff₀ hε0]; linarith))
      have hlog1 : log (n : ℝ) ≤ (log (n : ℝ)) ^ (16 / ε) := by
        calc log (n : ℝ) = (log (n : ℝ)) ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ (log (n : ℝ)) ^ (16 / ε) :=
              rpow_le_rpow_of_exponent_le hlog_gt1.le (by rw [le_div_iff₀ hε0]; linarith)
      have hexp := exp_div_le_log_rpow hn3R (a := 3) (by norm_num) hε0
      calc (8 : ℝ) * log (n : ℝ)
          ≤ exp (3 / ε) * (log (n : ℝ)) ^ (16 / ε) :=
            mul_le_mul h8e hlog1 hlog_pos.le (exp_pos _).le
        _ ≤ (log (n : ℝ)) ^ (16 * 3 / ε) * (log (n : ℝ)) ^ (16 / ε) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = (log (n : ℝ)) ^ (64 / ε) := by rw [← rpow_add hlog_pos]; congr 1; ring
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
      have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
      push_cast
      linarith
    calc ((T * ((K + 1) * Nat.clog 2 n) : ℕ) : ℝ)
        = (T : ℝ) * (((K + 1 : ℕ) : ℝ) * (Nat.clog 2 n : ℝ)) := by push_cast; rfl
      _ ≤ (T : ℝ) * ((2 * (K : ℝ)) * (4 * log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hK1 hclog_le (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg T)
      _ = (T : ℝ) * (K : ℝ) * (8 * log (n : ℝ)) := by ring
      _ ≤ (log (n : ℝ)) ^ (8 * C₀ / ε) * (log (n : ℝ)) ^ ((16 * (A + 5) + 2) / ε) *
            (log (n : ℝ)) ^ (64 / ε) := by
          have h1 := mul_le_mul hT_le hK_le (Nat.cast_nonneg K) (by positivity)
          exact mul_le_mul h1 h8_le (by positivity) (by positivity)
      _ = (log (n : ℝ)) ^ (C / ε) := by
          rw [← rpow_add hlog_pos, ← rpow_add hlog_pos]
          congr 1
          simp only [C]
          ring
  · -- Probability bound `≥ 1 - n^{-log n / ε}`.
    refine one_sub_le_toOuterMeasure_of_compl_le _ _ ?_
    have hswap : ∀ r : ℕ → Fin n → ℝ, (∀ t < T, ∀ i, r t i ∈ Set.Icc (0 : ℝ) 1) →
        @swapRegret (Fin n) _ ⟨⟨0, by omega⟩⟩ (fastSwapRegretAlg (ε / 8) r) r T ≤ (ε / 8) * T :=
      fun r hr ↦ by
        have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
        have h := fastSwapRegretAlg_swapRegret_le (ι := Fin n) (by omega)
          (show 0 < ε / 8 by linarith) (show ε / 8 ≤ 1 by linarith) (by simpa [hcard] using hr)
        simpa [hcard] using h
    let alg0 := fastSwapRegretAlg (ι := Fin n) (ε / 8)
    let halg0 := fastSwapRegretAlg_isCausalOnlineAlg (ι := Fin n) (ε / 8)
    refine (toOuterMeasure_mono_toReal _
      (t := {c₁ : Fin T → Fin K → BitString b_q |
        ¬ Stage1Good (by omega) alg0 halg0 uA uB (ε / 16) T le_rfl c₁}) ?_).trans ?_
    · intro c₁ hnot hgood
      exact hnot (stage1EmpPMF_isApproxCE_of_good (by omega) hT hK halg0 hA hε0
        (commQuantBits_l1_le hε0) hswap hgood)
    have hfail := stage1Good_failure_le (T := T) (b_q := b_q) (uA := uA) (by omega) hK alg0 halg0 hB
      (show 0 ≤ ε / 16 by linarith) T le_rfl
    refine hfail.trans ?_
    -- Show `T * n * 2 * exp (-2 * K * (ε / 16)^2) ≤ n ^ (-log n / ε)`.
    have hKge : A * (log (n : ℝ)) ^ 2 / ε ^ 3 ≤ K :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hKexp : (8 * C₀ + 4) * (log (n : ℝ)) ^ 2 / ε ≤ 2 * (K : ℝ) * (ε / 16) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hKge (show (0 : ℝ) ≤ 2 * (ε / 16) ^ 2 by positivity)
      have hsimp : A * (log (n : ℝ)) ^ 2 / ε ^ 3 * (2 * (ε / 16) ^ 2) =
          (8 * C₀ + 4) * (log (n : ℝ)) ^ 2 / ε := by simp only [A]; field_simp; ring
      have hsimp2 : (K : ℝ) * (2 * (ε / 16) ^ 2) = 2 * (K : ℝ) * (ε / 16) ^ 2 := by ring
      linarith
    have hT_exp : (T : ℝ) ≤ exp ((8 * C₀ / ε) * (log (n : ℝ)) ^ 2) := by
      rw [rpow_def_of_pos hlog_pos] at hT_le
      refine hT_le.trans (exp_le_exp.mpr ?_)
      have hll : log (log (n : ℝ)) ≤ log (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
      have hsq : log (n : ℝ) ≤ (log (n : ℝ)) ^ 2 := by nlinarith
      have hpos : 0 ≤ 8 * C₀ / ε := by positivity
      nlinarith
    have h2n_exp : 2 * (n : ℝ) ≤ exp (2 * (log (n : ℝ)) ^ 2 / ε) := by
      have h2le : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hpow_eq : (n : ℝ) ^ 2 = exp (2 * log (n : ℝ)) := by
        rw [← exp_log hn_pos, ← exp_nat_mul]; simp
      rw [hpow_eq] at h2le
      refine h2le.trans (exp_le_exp.mpr ?_)
      have hsq : log (n : ℝ) ≤ (log (n : ℝ)) ^ 2 := by nlinarith
      have hdiv : (log (n : ℝ)) ^ 2 ≤ (log (n : ℝ)) ^ 2 / ε := by rw [le_div_iff₀ hε0]; nlinarith
      have h2d : 2 * (log (n : ℝ)) ^ 2 / ε = 2 * ((log (n : ℝ)) ^ 2 / ε) := by ring
      linarith
    have hprod : (T : ℝ) * (n : ℝ) * (2 * exp (-2 * (K : ℝ) * (ε / 16) ^ 2)) =
        (T : ℝ) * (2 * (n : ℝ)) * exp (-2 * (K : ℝ) * (ε / 16) ^ 2) := by ring
    rw [hprod, rpow_def_of_pos hn_pos]
    have h1 := mul_le_mul hT_exp h2n_exp (by positivity) (exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-2 * (K : ℝ) * (ε / 16) ^ 2)).le
    refine h2.trans ?_
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have hr1 : (8 * C₀ / ε) * (log (n : ℝ)) ^ 2 + 2 * (log (n : ℝ)) ^ 2 / ε =
        (8 * C₀ + 2) * (log (n : ℝ)) ^ 2 / ε := by ring
    have hr2 : log (n : ℝ) * (-log (n : ℝ) / ε) = -((log (n : ℝ)) ^ 2 / ε) := by ring
    have hneg : -2 * (K : ℝ) * (ε / 16) ^ 2 = -(2 * (K : ℝ) * (ε / 16) ^ 2) := by ring
    rw [hr1, hr2, hneg]
    have hpos_sq : 0 ≤ (log (n : ℝ)) ^ 2 / ε := by positivity
    have hgap : (8 * C₀ + 2) * (log (n : ℝ)) ^ 2 / ε + (log (n : ℝ)) ^ 2 / ε ≤
        (8 * C₀ + 4) * (log (n : ℝ)) ^ 2 / ε := by
      have : (8 * C₀ + 4) * (log (n : ℝ)) ^ 2 / ε -
          ((8 * C₀ + 2) * (log (n : ℝ)) ^ 2 / ε + (log (n : ℝ)) ^ 2 / ε) =
          (log (n : ℝ)) ^ 2 / ε := by ring
      linarith
    linarith

end CommunicationComplexity

end Papers.arxiv_2310_19647
