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

public import Papers.arxiv_2310_19647.CommStage1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Complexity of Approximate Correlated Equilibria (Corollary 3)

This module formalizes Corollary 3 (`cor:communication`, Section 4.2) of Binghui Peng and Aviad
Rubinstein, *Fast swap regret minimization and applications to approximate correlated equilibria*
(`arXiv:2310.19647`), combining Stage 1 (`CommStage1`) with utility-oblivious sparsification
(`Sparsification`, Lemma `lem:sparsification`) and dyadic weight quantization into a complete
`Cslib.Communication.PrivateCoin` / `PublicCoin` protocol in which both Alice and Bob output the
exact same `ε`-approximate correlated equilibrium in `(log n)^{O(1/ε)}` bits with error at most
`n^{-log n / ε}`.

## Main definitions

* `Papers.arxiv_2310_19647.sparseTranscriptPMF`, `Papers.arxiv_2310_19647.aliceRowBuckets`:
  transcript-reconstructed sparse correlated equilibrium and quantized conditional round weights.
* `Papers.arxiv_2310_19647.commFullPrivateCoin`:
  full two-stage `Cslib.Communication.PrivateCoin` protocol.

## Main results

* `Papers.arxiv_2310_19647.exists_privateCoin_approxCE`,
  `Papers.arxiv_2310_19647.exists_publicCoin_approxCE`:
  Corollary 3 (`cor:communication`) — `PrivateCoin.ecomplexity` and `PublicCoin.ecomplexity` of
  two-player `ε`-approximate CE with error `n^{-log n / ε}` are at most `(log n)^{O(1/ε)}`.
-/

public section

namespace Papers.arxiv_2310_19647

open Finset Function Real
open Cslib Cslib.GameTheory Cslib.Communication Cslib.Probability.PMF
open scoped ENNReal

section TwoStageComm

/-! #### Full Two-Stage `PrivateCoin` / `PublicCoin` Protocol (Shared `ε`-CE Output) -/

/-- Canonical bijection splitting `BitString (T * K * b_q + D * b_R)` into independent Stage-1
private coins `Fin T → Fin K → BitString b_q` and Stage-2 private coins `Fin D → BitString b_R`. -/
def coinSplitEquiv (T K b_q D b_R : ℕ) :
    BitString (T * K * b_q + D * b_R) ≃
      (Fin T → Fin K → BitString b_q) × (Fin D → BitString b_R) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
      Equiv.prodCongr
        ((Equiv.arrowCongr
          ((finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))).trans
            (Equiv.prodAssoc (Fin T) (Fin K) (Fin b_q)))
          (Equiv.refl Bool)).trans
          ((Equiv.curry _ _ _).trans
            (Equiv.arrowCongr (Equiv.refl _) (Equiv.curry _ _ _))))
        ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _))

/-- Conditional round-weight vector `w_d(t) = q_t(i) / (∑_{t' < T} q_{t'}(i))` for a supported
row `i` of `stage1EmpPMF`. -/
noncomputable def condRoundWeight {n T : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (b_q : ℕ) (rHist : ℕ → Fin n → ℝ) (i : Fin n)
    (t : Fin T) : ℝ :=
  let denom := ∑ t' : Fin T, (stage1QuantPMF halg b_q rHist t'.1 i).toReal
  if denom = 0 then (T : ℝ)⁻¹ else (stage1QuantPMF halg b_q rHist t.1 i).toReal / denom

theorem condRoundWeight_nonneg {n T : ℕ} {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (b_q : ℕ) (rHist : ℕ → Fin n → ℝ) (i : Fin n) (t : Fin T) :
    0 ≤ condRoundWeight halg b_q rHist i t := by
  unfold condRoundWeight
  dsimp only
  split_ifs
  · positivity
  · exact div_nonneg ENNReal.toReal_nonneg (sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

theorem sum_condRoundWeight {n T : ℕ} (hT : 0 < T) {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) (b_q : ℕ) (rHist : ℕ → Fin n → ℝ) (i : Fin n) :
    ∑ t : Fin T, condRoundWeight halg b_q rHist i t = 1 := by
  unfold condRoundWeight
  by_cases h0 : (∑ t' : Fin T, (stage1QuantPMF halg b_q rHist t'.1 i).toReal) = 0
  · simp only [h0, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT))
  · simp only [h0, ↓reduceIte, ← sum_div]
    exact div_self h0

/-- Total transcript-reconstructed probability vector requiring `hT : 0 < T`. -/
noncomputable def sparseTranscriptProb {n T D b_w : ℕ} (hT : 0 < T) (jVec : Fin T → Fin n)
    (rows : Fin D → Fin n) (buckets : Fin D → Fin T → Fin (2 ^ b_w + 1))
    (x : Fin n × Fin n) : ℝ :=
  (∑ d : Fin D,
    if rows d = x.1 then
      let total : ℝ := ∑ t : Fin T, ((buckets d t).1 : ℝ)
      if total = 0 then (if jVec ⟨0, hT⟩ = x.2 then 1 else 0)
      else (∑ t : Fin T, if jVec t = x.2 then ((buckets d t).1 : ℝ) else 0) / total
    else 0) / D

theorem sparseTranscriptProb_nonneg {n T D b_w : ℕ} (hT : 0 < T) (jVec : Fin T → Fin n)
    (rows : Fin D → Fin n) (buckets : Fin D → Fin T → Fin (2 ^ b_w + 1))
    (x : Fin n × Fin n) :
    0 ≤ sparseTranscriptProb hT jVec rows buckets x := by
  unfold sparseTranscriptProb
  refine div_nonneg (sum_nonneg fun d _ ↦ ?_) (Nat.cast_nonneg D)
  dsimp only
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (sum_nonneg fun t _ ↦ by split_ifs <;> positivity)
      (sum_nonneg fun t _ ↦ Nat.cast_nonneg _)
  · exact le_rfl

theorem sum_sparseTranscriptProb {n T D b_w : ℕ} (hT : 0 < T) (hD : 0 < D)
    (jVec : Fin T → Fin n) (rows : Fin D → Fin n)
    (buckets : Fin D → Fin T → Fin (2 ^ b_w + 1)) :
    ∑ x : Fin n × Fin n, sparseTranscriptProb hT jVec rows buckets x = 1 := by
  unfold sparseTranscriptProb
  rw [← sum_div, sum_comm]
  have hterm : ∀ d : Fin D,
      (∑ x : Fin n × Fin n,
        if rows d = x.1 then
          let total : ℝ := ∑ t : Fin T, ((buckets d t).1 : ℝ)
          if total = 0 then (if jVec ⟨0, hT⟩ = x.2 then 1 else 0)
          else (∑ t : Fin T, if jVec t = x.2 then ((buckets d t).1 : ℝ) else 0) / total
        else 0) = 1 := fun d ↦ by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, if rows d = i then
          let total : ℝ := ∑ t : Fin T, ((buckets d t).1 : ℝ)
          if total = 0 then (if jVec ⟨0, hT⟩ = j then 1 else 0)
          else (∑ t : Fin T, if jVec t = j then ((buckets d t).1 : ℝ) else 0) / total
        else 0) =
        if rows d = i then
          let total : ℝ := ∑ t : Fin T, ((buckets d t).1 : ℝ)
          if total = 0 then ∑ j : Fin n, (if jVec ⟨0, hT⟩ = j then (1 : ℝ) else 0)
          else ∑ j : Fin n,
            (∑ t : Fin T, if jVec t = j then ((buckets d t).1 : ℝ) else 0) / total
        else 0 := fun i ↦ by by_cases h : rows d = i <;> simp [h]
    simp_rw [hinner]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    set total : ℝ := ∑ t : Fin T, ((buckets d t).1 : ℝ)
    by_cases ht0 : total = 0
    · simp [ht0]
    · simp only [ht0, ↓reduceIte, ← sum_div]
      rw [sum_comm]
      have hswap : (∑ t : Fin T, ∑ j : Fin n, if jVec t = j then ((buckets d t).1 : ℝ) else 0) =
          total := by
        simp [total]
      rw [hswap, div_self ht0]
  rw [sum_congr rfl fun d _ ↦ hterm d, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD))

/-- Joint `PMF (Fin n × Fin n)` reconstructed identically by both Alice and Bob from the Stage-2
transcript. -/
noncomputable def sparseTranscriptPMF {n T D b_w : ℕ} (hT : 0 < T) (hD : 0 < D)
    (jVec : Fin T → Fin n) (rows : Fin D → Fin n)
    (buckets : Fin D → Fin T → Fin (2 ^ b_w + 1)) : PMF (Fin n × Fin n) :=
  pmfOfProb (sparseTranscriptProb hT jVec rows buckets)
    (sparseTranscriptProb_nonneg hT jVec rows buckets)
    (sum_sparseTranscriptProb hT hD jVec rows buckets)

/-- Alice's quantized bucket vector for a single sampled row `i`. -/
noncomputable def aliceRowBuckets {n T : ℕ} (hT : 0 < T)
    {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ} (halg : IsCausalOnlineAlg 1 alg)
    (b_q b_w : ℕ) (rHist : ℕ → Fin n → ℝ) (i : Fin n) (t : Fin T) : Fin (2 ^ b_w + 1) :=
  ⟨quantizeCount (condRoundWeight halg b_q rHist i) (sum_condRoundWeight hT halg b_q rHist i) b_w t,
    Nat.lt_succ_of_le <| by
      have hle : quantizeCount (condRoundWeight halg b_q rHist i)
            (sum_condRoundWeight hT halg b_q rHist i) b_w t ≤
          ∑ t' : Fin T, quantizeCount (condRoundWeight halg b_q rHist i)
            (sum_condRoundWeight hT halg b_q rHist i) b_w t' :=
        single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ t)
      rwa [sum_quantizeCount (condRoundWeight_nonneg halg b_q rHist i)
        (sum_condRoundWeight hT halg b_q rHist i) b_w] at hle⟩

/-- `L¹` proximity between `sparseTranscriptPMF` (built from `aliceRowBuckets`) and exact
`sparsifySamplePMF` on `stage1EmpPMF`: at most `2 * T / 2 ^ b_w`. -/
theorem sparseTranscriptPMF_l1_le {n T D b_q b_w : ℕ} (hT : 0 < T) (hD : 0 < D)
    {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ} (halg : IsCausalOnlineAlg 1 alg)
    (rHist : ℕ → Fin n → ℝ) (jVec : ℕ → Fin n) (rows : Fin D → Fin n)
    (hrows : ∀ d, rows d ∈ (rowMarginal (stage1EmpPMF halg b_q hT rHist jVec)).support) :
    let p_q := stage1EmpPMF halg b_q hT rHist jVec
    let buckets : Fin D → Fin T → Fin (2 ^ b_w + 1) := fun d ↦
      aliceRowBuckets hT halg b_q b_w rHist (rows d)
    ∑ x : Fin n × Fin n,
      |(sparseTranscriptPMF hT hD (fun t : Fin T ↦ jVec t.1) rows buckets x).toReal -
        (sparsifySamplePMF p_q hD rows x).toReal| ≤
      2 * (T : ℝ) / (2 : ℝ) ^ b_w := by
  intro p_q buckets
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h2bw_pos : (0 : ℝ) < (2 : ℝ) ^ b_w := by positivity
  -- Identify row-conditional `(p_q (i, j) / R_i)` with `∑_{t: jVec t = j} condRoundWeight i t`.
  have hcond_eq : ∀ (d : Fin D) (j : Fin n),
      (p_q (rows d, j)).toReal / (rowMarginal p_q (rows d)).toReal =
        ∑ t : Fin T, if jVec t.1 = j then condRoundWeight halg b_q rHist (rows d) t else 0 := by
    intro d j
    have hRpos : 0 < (rowMarginal p_q (rows d)).toReal :=
      ENNReal.toReal_pos (hrows d) (PMF.apply_ne_top _ _)
    have hR_eq : (rowMarginal p_q (rows d)).toReal =
        (∑ t : Fin T, (stage1QuantPMF halg b_q rHist t.1 (rows d)).toReal) / T := by
      rw [rowMarginal_toReal]
      simp_rw [p_q, stage1EmpPMF_toReal]
      rw [← sum_div, sum_comm]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ (stage1QuantPMF halg b_q rHist t (rows d)).toReal)]
      refine sum_congr rfl fun t _ ↦ by simp
    have hdenom_ne : (∑ t : Fin T, (stage1QuantPMF halg b_q rHist t.1 (rows d)).toReal) ≠ 0 := by
      intro hz
      rw [hz, zero_div] at hR_eq
      linarith
    have hp_eq : (p_q (rows d, j)).toReal =
        (∑ t : Fin T, if jVec t.1 = j then
          (stage1QuantPMF halg b_q rHist t.1 (rows d)).toReal else 0) / T := by
      simp only [p_q, stage1EmpPMF_toReal]
      congr 1
      exact (Fin.sum_univ_eq_sum_range
        (fun t ↦ if jVec t = j then (stage1QuantPMF halg b_q rHist t (rows d)).toReal else 0)
        T).symm
    rw [hp_eq, hR_eq, div_div_div_cancel_right₀ hTpos.ne']
    simp only [condRoundWeight, hdenom_ne, ↓reduceIte]
    rw [sum_div]
    refine sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  have htot : ∀ d : Fin D, ∑ t : Fin T, ((buckets d t).1 : ℝ) = (2 : ℝ) ^ b_w := fun d ↦ by
    have h := sum_quantizeCount (condRoundWeight_nonneg halg b_q rHist (rows d))
      (sum_condRoundWeight hT halg b_q rHist (rows d)) b_w
    have hcast : ((∑ t : Fin T, quantizeCount (condRoundWeight halg b_q rHist (rows d))
        (sum_condRoundWeight hT halg b_q rHist (rows d)) b_w t : ℕ) : ℝ) =
        ((2 ^ b_w : ℕ) : ℝ) := by exact_mod_cast h
    simpa only [buckets, aliceRowBuckets, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using hcast
  -- Express pointwise difference as `(1 / D) ∑_d (row difference)` and apply triangle inequality.
  have hpt : ∀ x : Fin n × Fin n,
      |(sparseTranscriptPMF hT hD (fun t : Fin T ↦ jVec t.1) rows buckets x).toReal -
        (sparsifySamplePMF p_q hD rows x).toReal| ≤
      (∑ d : Fin D, if rows d = x.1 then
        ∑ t : Fin T, if jVec t.1 = x.2 then
          |((buckets d t).1 : ℝ) / (2 : ℝ) ^ b_w - condRoundWeight halg b_q rHist (rows d) t|
        else 0 else 0) / D := fun ⟨xi, xj⟩ ↦ by
    rw [sparseTranscriptPMF, pmfOfProb_toReal, sparseTranscriptProb,
      sparsifySamplePMF_toReal_of_support p_q hD hrows, ← sub_div, abs_div, abs_of_pos hDpos]
    refine div_le_div_of_nonneg_right ?_ hDpos.le
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ ↦ ?_)
    by_cases hdi : rows d = xi
    · simp only [hdi, ↓reduceIte, htot d, h2bw_pos.ne']
      rw [← hdi, hcond_eq d xj, sum_div, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ ↦ ?_)
      by_cases htj : jVec t.1 = xj
      · simp [htj]
      · simp [htj]
    · simp [hdi]
  calc ∑ x : Fin n × Fin n,
          |(sparseTranscriptPMF hT hD (fun t : Fin T ↦ jVec t.1) rows buckets x).toReal -
            (sparsifySamplePMF p_q hD rows x).toReal|
      ≤ ∑ x : Fin n × Fin n,
          (∑ d : Fin D, if rows d = x.1 then
            ∑ t : Fin T, if jVec t.1 = x.2 then
              |((buckets d t).1 : ℝ) / (2 : ℝ) ^ b_w - condRoundWeight halg b_q rHist (rows d) t|
            else 0 else 0) / D := sum_le_sum fun x _ ↦ hpt x
    _ = (∑ d : Fin D, ∑ t : Fin T,
          |((buckets d t).1 : ℝ) / (2 : ℝ) ^ b_w -
            condRoundWeight halg b_q rHist (rows d) t|) / D := by
        rw [← sum_div, sum_comm]
        congr 1
        refine sum_congr rfl fun d _ ↦ ?_
        rw [Fintype.sum_prod_type]
        have hinner : ∀ i : Fin n,
            (∑ j : Fin n, if rows d = i then
              ∑ t : Fin T, if jVec t.1 = j then
                |((buckets d t).1 : ℝ) / (2 : ℝ) ^ b_w - condRoundWeight halg b_q rHist (rows d) t|
              else 0 else 0) =
            if rows d = i then
              ∑ j : Fin n, ∑ t : Fin T, if jVec t.1 = j then
                |((buckets d t).1 : ℝ) / (2 : ℝ) ^ b_w - condRoundWeight halg b_q rHist (rows d) t|
              else 0 else 0 := fun i ↦ by by_cases h : rows d = i <;> simp [h]
        simp_rw [hinner]
        simp only [sum_ite_eq, mem_univ, ↓reduceIte]
        rw [sum_comm]
        refine sum_congr rfl fun t _ ↦ by simp
    _ ≤ (∑ _d : Fin D, 2 * (T : ℝ) / (2 : ℝ) ^ b_w) / D := by
        refine div_le_div_of_nonneg_right (sum_le_sum fun d _ ↦ ?_) hDpos.le
        have hl1 := quantizePMF_l1_le (condRoundWeight halg b_q rHist (rows d))
          (condRoundWeight_nonneg halg b_q rHist (rows d))
          (sum_condRoundWeight hT halg b_q rHist (rows d)) b_w
        refine (le_of_eq ?_).trans hl1
        refine sum_congr rfl fun t _ ↦ ?_
        rw [quantizePMF_toReal]
        rfl
    _ = 2 * (T : ℝ) / (2 : ℝ) ^ b_w := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hDpos.ne']


/-- **Full two-stage `Cslib.Communication.PrivateCoin` protocol** (`cor:communication` +
`lem:sparsification`): Alice holds `(uA, coins)` and Bob holds `(uB, emptyCoins)`. Stage 1 runs
`commStage1Protocol` to produce `jVec : Fin T → Fin n`; Stage 2 has Alice draw `D` rows from
`quantizeDecode (rowMarginal p_q) b_R` using her Stage-2 coins, quantize the conditional round
weights to `b_w` bits, and send `(rows, buckets)` to Bob so BOTH players output the exact same
`twoPlayerSimplex (sparseTranscriptPMF ...)`. -/
noncomputable def commFullPrivateCoin {n T K b_q D b_R b_w : ℕ}
    (hn : 0 < n) (hT : 0 < T) (hD : 0 < D)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg) :
    PrivateCoin (T * K * b_q + D * b_R) 0 (Fin n → Fin n → ℝ) (Fin n → Fin n → ℝ)
      (Convexity.StdSimplex ℝ (Fin 2 → Fin n)) :=
  let core : Protocol
      ((Fin n → Fin n → ℝ) × (Fin T → Fin K → BitString b_q) × (Fin D → BitString b_R))
      (Fin n → Fin n → ℝ) (Convexity.StdSimplex ℝ (Fin 2 → Fin n)) :=
    commStage1Protocol hn alg halg fun jVec ↦
      let mkEmp (uA : Fin n → Fin n → ℝ) : PMF (Fin n × Fin n) :=
        let rHist : ℕ → Fin n → ℝ := fun s i ↦ if hs : s < T then uA i (jVec ⟨s, hs⟩) else 0
        let jExt : ℕ → Fin n := fun s ↦ if hs : s < T then jVec ⟨s, hs⟩ else ⟨0, hn⟩
        stage1EmpPMF halg b_q hT rHist jExt
      aliceSendVec D n hn
        (fun x d ↦
          let p_q := mkEmp x.1
          quantizeDecode (fun i ↦ (rowMarginal p_q i).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
            (sum_toReal _) b_R (x.2.2 d))
        fun rows ↦
          aliceSendMatrix D T (2 ^ b_w + 1) (Nat.succ_pos _)
            (fun x d ↦
              let rHist : ℕ → Fin n → ℝ :=
                fun s i ↦ if hs : s < T then x.1 i (jVec ⟨s, hs⟩) else 0
              aliceRowBuckets hT halg b_q b_w rHist (rows d))
            fun buckets ↦
              Protocol.output (twoPlayerSimplex (sparseTranscriptPMF hT hD jVec rows buckets))
  core.comap (fun p ↦ (p.1, coinSplitEquiv T K b_q D b_R p.2)) Prod.fst

theorem depth_commFullPrivateCoin_le {n T K b_q D b_R b_w : ℕ}
    (hn : 0 < n) (hT : 0 < T) (hD : 0 < D)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg) :
    (commFullPrivateCoin (K := K) (b_q := b_q) (b_R := b_R) (b_w := b_w)
      hn hT hD alg halg).depth ≤
      T * ((K + 1) * Nat.clog 2 n) + D * Nat.clog 2 n +
        D * (T * Nat.clog 2 (2 ^ b_w + 1)) := by
  unfold commFullPrivateCoin
  rw [Protocol.depth_comap]
  refine (depth_commStage1Protocol_le hn alg halg fun jVec ↦
    depth_aliceSendVec_le hn fun rows ↦
      depth_aliceSendMatrix_le (d := 0) (Nat.succ_pos _) fun buckets ↦
        by simp).trans ?_
  simp only [Nat.succ_eq_add_one]
  omega

/-- Exact output of `commFullPrivateCoin` evaluated on `((uA, rA), (uB, rB))`. -/
theorem run_commFullPrivateCoin {n T K b_q D b_R b_w : ℕ}
    (hn : 0 < n) (hT : 0 < T) (hD : 0 < D)
    (alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ) (halg : IsCausalOnlineAlg 1 alg)
    (uA uB : Fin n → Fin n → ℝ)
    (rA : BitString (T * K * b_q + D * b_R)) (rB : BitString 0) :
    let c := coinSplitEquiv T K b_q D b_R rA
    let st := stage1State hn alg halg uA uB c.1 T le_rfl
    let p_q := stage1EmpPMF halg b_q hT st.1 st.2
    let rows : Fin D → Fin n := fun d ↦
      quantizeDecode (fun i ↦ (rowMarginal p_q i).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
        (sum_toReal _) b_R (c.2 d)
    (commFullPrivateCoin (K := K) (b_q := b_q) (b_R := b_R) (b_w := b_w)
      hn hT hD alg halg).run (uA, rA) (uB, rB) =
      twoPlayerSimplex (sparseTranscriptPMF hT hD (fun t : Fin T ↦ st.2 t.1) rows
        (fun d ↦ aliceRowBuckets hT halg b_q b_w st.1 (rows d))) := by
  intro c st p_q rows
  unfold commFullPrivateCoin
  rw [Protocol.run_comap, run_commStage1Protocol]
  simp only [run_aliceSendVec, run_aliceSendMatrix, Protocol.run_output]
  -- Show the reconstructed `(rHist, jExt)` matches `(st.1, st.2)` on all rounds `s < T`.
  let rHist' : ℕ → Fin n → ℝ := fun s i ↦ if hs : s < T then uA i (st.2 s) else 0
  let jExt' : ℕ → Fin n := fun s ↦ if hs : s < T then st.2 s else ⟨0, hn⟩
  have hr_eq : rHist' = st.1 := by
    funext s
    rw [stage1State_rHist_eq hn alg halg uA uB c.1 T le_rfl s]
    by_cases hs : s < T
    · simp only [rHist', st, hs, ↓reduceDIte, ↓reduceIte]
    · simp only [rHist', hs, ↓reduceDIte, ↓reduceIte]; rfl
  have hpq_eq : stage1EmpPMF halg b_q hT st.1 jExt' = p_q := by
    ext x
    simp only [p_q, stage1EmpPMF_apply]
    congr 2
    refine sum_congr rfl fun t ht ↦ ?_
    simp [jExt', mem_range.mp ht]
  change twoPlayerSimplex (sparseTranscriptPMF hT hD (fun t : Fin T ↦ st.2 t.1)
    (fun d ↦ quantizeDecode (fun i ↦ (rowMarginal (stage1EmpPMF halg b_q hT rHist' jExt') i).toReal)
      _ _ b_R (c.2 d))
    (fun d ↦ aliceRowBuckets hT halg b_q b_w rHist'
      (quantizeDecode (fun i ↦ (rowMarginal (stage1EmpPMF halg b_q hT rHist' jExt') i).toReal)
        _ _ b_R (c.2 d)))) = _
  simp only [hr_eq, hpq_eq, rows]

/-- Error probability bound for `commFullPrivateCoin` combining Stage-1 Hoeffding and Stage-2
quantized sparsification (`sparsifyCEWith_isApproxCE_prob_ge`) + bucket quantization
(`sparseTranscriptPMF_l1_le`). -/
theorem errorProb_commFullPrivateCoin_le {n T K b_q D b_R b_w : ℕ}
    (hn : 0 < n) (hT : 0 < T) (hK : 0 < K) (hD : 0 < D)
    {alg : (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ} (halg : IsCausalOnlineAlg 1 alg)
    {ε : ℝ} (hε : 0 < ε)
    (hq : 2 * (n : ℝ) / (2 : ℝ) ^ b_q ≤ ε / 16)
    (hR : 2 * (n : ℝ) / (2 : ℝ) ^ b_R ≤ ε / (16 * T))
    (hw : 2 * (T : ℝ) / (2 : ℝ) ^ b_w ≤ ε / 16)
    (hswap : ∀ r : ℕ → Fin n → ℝ, (∀ t < T, ∀ i, r t i ∈ Set.Icc (0 : ℝ) 1) →
      @swapRegret (Fin n) _ ⟨⟨0, hn⟩⟩ (alg r) r T ≤ (ε / 8) * T)
    {uA uB : Fin n → Fin n → ℝ}
    (hA : ∀ i j, uA i j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i j, uB i j ∈ Set.Icc (0 : ℝ) 1) :
    (commFullPrivateCoin (K := K) (b_q := b_q) (b_R := b_R) (b_w := b_w)
      hn hT hD alg halg).errorProb
        (fun x y σ ↦ (twoPlayerGame x y).IsApproxCE ε σ) uA uB ≤
      (T : ℝ) * (n : ℝ) * (2 * exp (-2 * K * (ε / 16) ^ 2)) +
      ((T : ℝ) * (n : ℝ) + 1) * exp (-(D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2)) := by
  unfold PrivateCoin.errorProb
  -- Map uniform `(BitString a × BitString 0)` to independent `(c₁, c₂)` via `coinSplitEquiv`.
  let μ₁ := uniformOfFintype (Fin T → Fin K → BitString b_q)
  let μ₂ := uniformOfFintype (Fin D → BitString b_R)
  have hlaw : (uniformOfFintype (BitString (T * K * b_q + D * b_R) × BitString 0)).map
        (fun r ↦ coinSplitEquiv T K b_q D b_R r.1) =
      μ₁.bind fun c₁ ↦ μ₂.map fun c₂ ↦ (c₁, c₂) := by
    have hprod : (uniformOfFintype (BitString (T * K * b_q + D * b_R) × BitString 0)).map
        Prod.fst = uniformOfFintype (BitString (T * K * b_q + D * b_R)) := by
      ext rA
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp [uniformOfFintype_apply, Fintype.card_prod, BitString]
    have heq : (uniformOfFintype (BitString (T * K * b_q + D * b_R))).map
        (coinSplitEquiv T K b_q D b_R) =
        uniformOfFintype ((Fin T → Fin K → BitString b_q) × (Fin D → BitString b_R)) :=
      uniformOfFintype_map_equiv (coinSplitEquiv T K b_q D b_R)
    have hbind : μ₁.bind (fun c₁ ↦ μ₂.map fun c₂ ↦ (c₁, c₂)) =
        uniformOfFintype ((Fin T → Fin K → BitString b_q) × (Fin D → BitString b_R)) := by
      ext ⟨c₁, c₂⟩
      rw [PMF.bind_apply, tsum_fintype]
      have hinner : ∀ a, μ₁ a * (μ₂.map fun c₂' ↦ (a, c₂')) (c₁, c₂) =
          if c₁ = a then μ₁ c₁ * μ₂ c₂ else 0 := fun a ↦ by
        rw [PMF.map_apply, tsum_fintype]
        by_cases ha : c₁ = a
        · subst ha; simp
        · simp [ha]
      simp_rw [hinner]
      simp [μ₁, μ₂, uniformOfFintype_apply, Fintype.card_prod, ENNReal.mul_inv]
    have hcomp : (uniformOfFintype (BitString (T * K * b_q + D * b_R) × BitString 0)).map
          (fun r ↦ coinSplitEquiv T K b_q D b_R r.1) =
        ((uniformOfFintype (BitString (T * K * b_q + D * b_R) × BitString 0)).map Prod.fst).map
          (coinSplitEquiv T K b_q D b_R) := by
      rw [PMF.map_comp]
      rfl
    rw [hcomp, hprod, heq, hbind]
  let badPair : Set ((Fin T → Fin K → BitString b_q) × (Fin D → BitString b_R)) :=
    {c | let st := stage1State hn alg halg uA uB c.1 T le_rfl
         let p_q := stage1EmpPMF halg b_q hT st.1 st.2
         let rows : Fin D → Fin n := fun d ↦
           quantizeDecode (fun i ↦ (rowMarginal p_q i).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
             (sum_toReal _) b_R (c.2 d)
         ¬ (twoPlayerGame uA uB).IsApproxCE ε
           (twoPlayerSimplex (sparseTranscriptPMF hT hD (fun t : Fin T ↦ st.2 t.1) rows
             (fun d ↦ aliceRowBuckets hT halg b_q b_w st.1 (rows d))))}
  have hev_eq : {r : BitString (T * K * b_q + D * b_R) × BitString 0 |
      ¬ (twoPlayerGame uA uB).IsApproxCE ε
        ((commFullPrivateCoin (K := K) (b_q := b_q) (b_R := b_R) (b_w := b_w)
          hn hT hD alg halg).run (uA, r.1) (uB, r.2))} =
      (fun r ↦ coinSplitEquiv T K b_q D b_R r.1) ⁻¹' badPair := by
    ext ⟨rA, rB⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, badPair,
      run_commFullPrivateCoin hn hT hD alg halg uA uB rA rB]
  rw [hev_eq, ← PMF.toOuterMeasure_map_apply, hlaw]
  have hstep := toOuterMeasure_bind_failure_toReal_le μ₁ (fun c₁ ↦ μ₂.map fun c₂ ↦ (c₁, c₂))
    {c₁ | Stage1Good hn alg halg uA uB (ε / 16) T le_rfl c₁}
    badPair
    (error := ((T : ℝ) * (n : ℝ) + 1) * exp (-(D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2)))
    (by positivity)
    (fun c₁ _ hgood ↦ ?_)
  · have hfail1 := stage1Good_failure_le (T := T) (b_q := b_q) (uA := uA) hn hK alg halg hB
      (show 0 ≤ ε / 16 by linarith) T le_rfl
    have hcompl : {c₁ : Fin T → Fin K → BitString b_q |
        Stage1Good hn alg halg uA uB (ε / 16) T le_rfl c₁}ᶜ =
        {c₁ : Fin T → Fin K → BitString b_q |
          ¬ Stage1Good hn alg halg uA uB (ε / 16) T le_rfl c₁} := rfl
    rw [hcompl] at hstep
    linarith
  · -- Conditioned on `Stage1Good c₁`, bound Stage-2 failure over `c₂ ~ μ₂`.
    rw [PMF.toOuterMeasure_map_apply]
    let st := stage1State hn alg halg uA uB c₁ T le_rfl
    let p_q := stage1EmpPMF halg b_q hT st.1 st.2
    have hpq_CE : (twoPlayerGame uA uB).IsApproxCE (ε / 4) (twoPlayerSimplex p_q) :=
      stage1EmpPMF_isApproxCE_of_good hn hT hK halg hA hε hq hswap hgood
    have hS_le : (colSupport p_q).card ≤ T := card_colSupport_stage1EmpPMF_le halg b_q hT st.1 st.2
    have hS_pos : 1 ≤ (colSupport p_q).card := one_le_card_colSupport p_q
    let decR : BitString b_R → Fin n :=
      quantizeDecode (fun i ↦ (rowMarginal p_q i).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
        (sum_toReal _) b_R
    let R' : PMF (Fin n) :=
      quantizePMF (fun i ↦ (rowMarginal p_q i).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
        (sum_toReal _) b_R
    have hsuppR : R'.support ⊆ (rowMarginal p_q).support := fun i hi ↦ by
      have hpos := quantizePMF_support_subset _ _ _ b_R hi
      intro hz
      rw [hz, ENNReal.toReal_zero] at hpos
      exact lt_irrefl 0 hpos
    have hl1R : ∑ i : Fin n, |(R' i).toReal - (rowMarginal p_q i).toReal| ≤ ε / (16 * T) :=
      (quantizePMF_l1_le _ _ _ b_R).trans hR
    -- Push `μ₂` through `fun c₂ d ↦ decR (c₂ d)` to get `pi fun _ ↦ R'`.
    have hpush : μ₂.map (fun c₂ d ↦ decR (c₂ d)) = Cslib.Probability.PMF.pi fun _ : Fin D ↦ R' := by
      rw [show μ₂ = Cslib.Probability.PMF.pi fun _ : Fin D ↦ uniformOfFintype (BitString b_R)
        from pi_uniformOfFintype.symm, ← pi_map]
      simp only [R', decR, quantizePMF_eq_map]
    have hsub : (fun c₂ ↦ (c₁, c₂)) ⁻¹' badPair ⊆
        (fun c₂ d ↦ decR (c₂ d)) ⁻¹'
          (sparsifySamplePMF p_q hD ⁻¹'
            {p' | (twoPlayerGame uA uB).IsApproxCE
              (ε / 4 + ε / 8 + ((colSupport p_q).card : ℝ) * (ε / (16 * T)))
              (twoPlayerSimplex p')}ᶜ) := by
      intro c₂ hnot hCE_sp
      apply hnot
      have hrows_supp : ∀ d, decR (c₂ d) ∈ (rowMarginal p_q).support := fun d ↦
        hsuppR (by
          rw [show R' = (uniformOfFintype (BitString b_R)).map decR from quantizePMF_eq_map _ _ _ _,
            PMF.mem_support_map_iff]
          exact ⟨c₂ d, by simp [PMF.mem_support_iff, uniformOfFintype_apply], rfl⟩)
      have hl1_tr : ∑ x : Fin n × Fin n,
            |(sparseTranscriptPMF hT hD (fun t : Fin T ↦ st.2 t.1) (fun d ↦ decR (c₂ d))
                (fun d ↦ aliceRowBuckets hT halg b_q b_w st.1 (decR (c₂ d))) x).toReal -
              (sparsifySamplePMF p_q hD (fun d ↦ decR (c₂ d)) x).toReal| ≤ ε / 16 :=
        (sparseTranscriptPMF_l1_le hT hD halg st.1 st.2 (fun d ↦ decR (c₂ d)) hrows_supp).trans hw
      have hce_tr := isApproxCE_twoPlayerSimplex_of_l1_le hA hB hCE_sp hl1_tr
      have hS_R : ((colSupport p_q).card : ℝ) * (ε / (16 * T)) ≤ ε / 16 := by
        have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
        have hle : ((colSupport p_q).card : ℝ) ≤ T := by exact_mod_cast hS_le
        calc ((colSupport p_q).card : ℝ) * (ε / (16 * T))
            ≤ (T : ℝ) * (ε / (16 * T)) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ε / 16 := by field_simp
      rw [isApproxCE_twoPlayerSimplex_iff] at hce_tr ⊢
      exact ⟨fun φA ↦ by linarith [hce_tr.1 φA], fun φB ↦ by linarith [hce_tr.2 φB]⟩
    refine (toOuterMeasure_mono_toReal μ₂ hsub).trans ?_
    rw [← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply, hpush,
      ← sparsifyCEWith_eq_map]
    have hsp := (sparsifyCEWith_isApproxCE_prob_ge hA hB hD (show 0 < ε / 8 by linarith)
      (by positivity) hpq_CE hsuppR hl1R).2
    have hcomp := toOuterMeasure_toReal_add_compl (sparsifyCEWith p_q R' D hD)
      {p' | (twoPlayerGame uA uB).IsApproxCE
        (ε / 4 + ε / 8 + ((colSupport p_q).card : ℝ) * (ε / (16 * T))) (twoPlayerSimplex p')}
    have hfail_sp : ((sparsifyCEWith p_q R' D hD).toOuterMeasure
        {p' | (twoPlayerGame uA uB).IsApproxCE
          (ε / 4 + ε / 8 + ((colSupport p_q).card : ℝ) * (ε / (16 * T)))
          (twoPlayerSimplex p')}ᶜ).toReal ≤
        (((colSupport p_q).card : ℝ) * (n : ℝ) + 1) *
          exp (-(D : ℝ) * (ε / 8) ^ 2 / (2 * ((colSupport p_q).card : ℝ) ^ 2)) := by
      linarith
    have hmono : (((colSupport p_q).card : ℝ) * (n : ℝ) + 1) *
          exp (-(D : ℝ) * (ε / 8) ^ 2 / (2 * ((colSupport p_q).card : ℝ) ^ 2)) ≤
        ((T : ℝ) * (n : ℝ) + 1) * exp (-(D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2)) := by
      have hSR : ((colSupport p_q).card : ℝ) ≤ T := by exact_mod_cast hS_le
      have hSposR : (0 : ℝ) < (colSupport p_q).card := Nat.cast_pos.mpr (by omega)
      have hTposR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      refine mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
      have hsq : 2 * ((colSupport p_q).card : ℝ) ^ 2 ≤ 2 * (T : ℝ) ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (D : ℝ) * (ε / 8) ^ 2 by positivity)
        (by positivity) hsq
      have h1 : -(D : ℝ) * (ε / 8) ^ 2 / (2 * ((colSupport p_q).card : ℝ) ^ 2) =
          -((D : ℝ) * (ε / 8) ^ 2 / (2 * ((colSupport p_q).card : ℝ) ^ 2)) := by ring
      have h2 : -(D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2) =
          -((D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2)) := by ring
      linarith
    exact hfail_sp.trans hmono

private theorem comm_errorProb_le_superpoly {C₀ : ℝ} (hC₀pos : 0 < C₀)
    {n T K D : ℕ} (hn : 3 ≤ n) (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hT_le : (T : ℝ) ≤ (log (n : ℝ)) ^ (8 * C₀ / ε))
    (hKge : 128 * (8 * C₀ + 5) * (log (n : ℝ)) ^ 2 / ε ^ 3 ≤ K)
    (hDge : 128 * (8 * C₀ + 5) * (T : ℝ) ^ 2 * (log (n : ℝ)) ^ 2 / ε ^ 3 ≤ D) :
    (T : ℝ) * (n : ℝ) * (2 * exp (-2 * K * (ε / 16) ^ 2)) +
      ((T : ℝ) * (n : ℝ) + 1) * exp (-(D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2)) ≤
      (n : ℝ) ^ (-log (n : ℝ) / ε) := by
  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_gt1 : (1 : ℝ) < log (n : ℝ) := by
    have h1 := one_div_sixteen_le_log_log hn3R
    exact (Real.log_pos_iff hlog_pos.le).mp (by linarith)
  have hsq : log (n : ℝ) ≤ (log (n : ℝ)) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right hlog_pos.le hlog_gt1.le
  have hT_exp : (T : ℝ) ≤ exp ((8 * C₀ / ε) * (log (n : ℝ)) ^ 2) := by
    rw [rpow_def_of_pos hlog_pos] at hT_le
    refine hT_le.trans (exp_le_exp.mpr ?_)
    have hll : log (log (n : ℝ)) ≤ log (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
    have hpos : 0 ≤ 8 * C₀ / ε := by positivity
    calc log (log (n : ℝ)) * (8 * C₀ / ε)
        = (8 * C₀ / ε) * log (log (n : ℝ)) := mul_comm _ _
      _ ≤ (8 * C₀ / ε) * (log (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (hll.trans hsq) hpos
  have h4n_exp : 4 * (n : ℝ) ≤ exp (3 * (log (n : ℝ)) ^ 2 / ε) := by
    have h4le : 4 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc 4 * (n : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right h4 hn_pos.le
        _ = (n : ℝ) ^ 3 := by ring
    have hpow_eq : (n : ℝ) ^ 3 = exp (3 * log (n : ℝ)) := by
      rw [← exp_log hn_pos, ← exp_nat_mul]; simp
    rw [hpow_eq] at h4le
    refine h4le.trans (exp_le_exp.mpr ?_)
    have hdiv : (log (n : ℝ)) ^ 2 ≤ (log (n : ℝ)) ^ 2 / ε := by
      rw [le_div_iff₀ hε0]
      exact mul_le_of_le_one_right (sq_nonneg _) hε1
    have h3d : 3 * (log (n : ℝ)) ^ 2 / ε = 3 * ((log (n : ℝ)) ^ 2 / ε) := by ring
    linarith
  have hpos_sq : 0 ≤ (log (n : ℝ)) ^ 2 / ε := by positivity
  have hgap : (8 * C₀ + 3) * (log (n : ℝ)) ^ 2 / ε + (log (n : ℝ)) ^ 2 / ε ≤
      (8 * C₀ + 5) * (log (n : ℝ)) ^ 2 / ε := by
    have hdiff : (8 * C₀ + 5) * (log (n : ℝ)) ^ 2 / ε -
        ((8 * C₀ + 3) * (log (n : ℝ)) ^ 2 / ε + (log (n : ℝ)) ^ 2 / ε) =
        (log (n : ℝ)) ^ 2 / ε := by ring
    linarith
  have hterm1 : (T : ℝ) * (n : ℝ) * (2 * exp (-2 * (K : ℝ) * (ε / 16) ^ 2)) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-log (n : ℝ) / ε) := by
    have hKexp : (8 * C₀ + 5) * (log (n : ℝ)) ^ 2 / ε ≤ 2 * (K : ℝ) * (ε / 16) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hKge (show (0 : ℝ) ≤ 2 * (ε / 16) ^ 2 by positivity)
      have hs1 : 128 * (8 * C₀ + 5) * (log (n : ℝ)) ^ 2 / ε ^ 3 * (2 * (ε / 16) ^ 2) =
          (8 * C₀ + 5) * (log (n : ℝ)) ^ 2 / ε := by field_simp; ring
      have hs2 : (K : ℝ) * (2 * (ε / 16) ^ 2) = 2 * (K : ℝ) * (ε / 16) ^ 2 := by ring
      linarith
    have hrew : (T : ℝ) * (n : ℝ) * (2 * exp (-2 * (K : ℝ) * (ε / 16) ^ 2)) =
        (1 / 2 : ℝ) * ((T : ℝ) * (4 * (n : ℝ)) * exp (-2 * (K : ℝ) * (ε / 16) ^ 2)) := by ring
    rw [hrew, rpow_def_of_pos hn_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 := mul_le_mul hT_exp h4n_exp (by positivity) (exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-2 * (K : ℝ) * (ε / 16) ^ 2)).le
    refine h2.trans ?_
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have hr1 : (8 * C₀ / ε) * (log (n : ℝ)) ^ 2 + 3 * (log (n : ℝ)) ^ 2 / ε =
        (8 * C₀ + 3) * (log (n : ℝ)) ^ 2 / ε := by ring
    have hr2 : log (n : ℝ) * (-log (n : ℝ) / ε) = -((log (n : ℝ)) ^ 2 / ε) := by ring
    have hneg : -2 * (K : ℝ) * (ε / 16) ^ 2 = -(2 * (K : ℝ) * (ε / 16) ^ 2) := by ring
    rw [hr1, hr2, hneg]
    linarith
  have hterm2 : ((T : ℝ) * (n : ℝ) + 1) * exp (-(D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2)) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-log (n : ℝ) / ε) := by
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hDexp : (8 * C₀ + 5) * (log (n : ℝ)) ^ 2 / ε ≤
        (D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right hDge
        (show (0 : ℝ) ≤ (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2) by positivity)
      have hs1 : 128 * (8 * C₀ + 5) * (T : ℝ) ^ 2 * (log (n : ℝ)) ^ 2 / ε ^ 3 *
          ((ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2)) = (8 * C₀ + 5) * (log (n : ℝ)) ^ 2 / ε := by
        field_simp; ring
      have hs2 : (D : ℝ) * ((ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2)) =
          (D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2) := by ring
      linarith
    have hTn1 : 2 * ((T : ℝ) * (n : ℝ) + 1) ≤ (T : ℝ) * (4 * (n : ℝ)) := by
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      nlinarith
    have hrew : ((T : ℝ) * (n : ℝ) + 1) * exp (-(D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2)) =
        (1 / 2 : ℝ) * (2 * ((T : ℝ) * (n : ℝ) + 1) *
          exp (-(D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2))) := by ring
    rw [hrew, rpow_def_of_pos hn_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 := mul_le_mul hT_exp h4n_exp (by positivity) (exp_pos _).le
    have h1' : 2 * ((T : ℝ) * (n : ℝ) + 1) ≤
        exp ((8 * C₀ / ε) * (log (n : ℝ)) ^ 2) * exp (3 * (log (n : ℝ)) ^ 2 / ε) :=
      hTn1.trans h1
    have h2 := mul_le_mul_of_nonneg_right h1'
      (exp_pos (-(D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2))).le
    refine h2.trans ?_
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have hr1 : (8 * C₀ / ε) * (log (n : ℝ)) ^ 2 + 3 * (log (n : ℝ)) ^ 2 / ε =
        (8 * C₀ + 3) * (log (n : ℝ)) ^ 2 / ε := by ring
    have hr2 : log (n : ℝ) * (-log (n : ℝ) / ε) = -((log (n : ℝ)) ^ 2 / ε) := by ring
    have hneg : -(D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2) =
        -((D : ℝ) * (ε / 8) ^ 2 / (2 * (T : ℝ) ^ 2)) := by ring
    rw [hr1, hr2, hneg]
    linarith
  linarith

/-- **Corollary 3 (`cor:communication`, Private-Coin Communication Complexity of Approximate CE)**
(`arXiv:2310.19647`, Section 4.2): for every `n ≥ 3` and `ε ∈ (0, 1]`, the two-party private-coin
communication complexity (`Cslib.Communication.PrivateCoin.ecomplexity`) of finding an
`ε`-approximate correlated equilibrium of a `[0, 1]`-bounded two-player `n × n` game with error
probability at most `n^{-log n / ε}` (`1 / n^{ω(1)}`) is at most `(log n)^{O(1/ε)}`. -/
theorem exists_privateCoin_approxCE :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ d : ℕ, (d : ℝ) ≤ (log (n : ℝ)) ^ (C / ε) ∧
          PrivateCoin.ecomplexity ((n : ℝ) ^ (-log (n : ℝ) / ε))
            (fun (uA uB : Fin n → Fin n → ℝ) (σ : Convexity.StdSimplex ℝ (Fin 2 → Fin n)) ↦
              (twoPlayerGame uA uB).IsApproxCE ε σ)
            {uA | ∀ i j, uA i j ∈ Set.Icc (0 : ℝ) 1}
            {uB | ∀ i j, uB i j ∈ Set.Icc (0 : ℝ) 1} ≤ d := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := fastSwapRegretT_le_log_pow
  set A₁ : ℝ := 128 * (8 * C₀ + 5)
  set A₂ : ℝ := 128 * (8 * C₀ + 5)
  set CK : ℝ := 16 * (A₁ + 5) + 2
  set CD : ℝ := 16 * C₀ + CK + 32
  set C : ℝ := 16 * C₀ + CD + 256
  refine ⟨C, by positivity, fun n hn ε hε0 hε1 ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn0 : 0 < n := by omega
  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_gt1 : (1 : ℝ) < log (n : ℝ) := by
    have h1 := one_div_sixteen_le_log_log hn3R
    exact (Real.log_pos_iff hlog_pos.le).mp (by linarith)
  set T := fastSwapRegretT n (ε / 8)
  have hT : 0 < T := fastSwapRegretT_pos n (ε / 8)
  have hT_le : (T : ℝ) ≤ (log (n : ℝ)) ^ (8 * C₀ / ε) := by
    have h := hC₀ hn (show 0 < ε / 8 by linarith) (show ε / 8 ≤ 1 by linarith)
    simpa only [div_div_eq_mul_div, mul_comm (8 : ℝ) C₀] using h
  set K := max 1 (Nat.ceil (A₁ * (log (n : ℝ)) ^ 2 / ε ^ 3))
  have hK : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  set b_q := commQuantBits n ε
  set b_R := Nat.clog 2 (max 1 (Nat.ceil (32 * (n : ℝ) * (T : ℝ) / ε)))
  set b_w := commQuantBits T ε
  set D := max 1 (Nat.ceil (A₂ * (T : ℝ) ^ 2 * (log (n : ℝ)) ^ 2 / ε ^ 3))
  have hD : 0 < D := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  set P := commFullPrivateCoin (K := K) (b_q := b_q) (b_R := b_R) (b_w := b_w)
    hn0 hT hD (fastSwapRegretAlg (ε / 8)) (fastSwapRegretAlg_isCausalOnlineAlg (ε / 8))
  refine ⟨P.depth, ?_, ?_⟩
  · -- Depth bound `P.depth ≤ (log n)^(C / ε)`.
    have hdepth := depth_commFullPrivateCoin_le (K := K) (b_q := b_q) (b_R := b_R) (b_w := b_w)
      hn0 hT hD (fastSwapRegretAlg (ε / 8)) (fastSwapRegretAlg_isCausalOnlineAlg (ε / 8))
    have hclog_le : ∀ m : ℕ, 3 ≤ m → (Nat.clog 2 m : ℝ) ≤ 4 * log (m : ℝ) := fun m hm ↦ by
      have hlog2 : (1 / 2 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
      have hlogm_gt1 : (1 : ℝ) < log (m : ℝ) := by
        have h1 := one_div_sixteen_le_log_log (x := (m : ℝ)) (by exact_mod_cast hm)
        have hp : 0 < log (m : ℝ) := log_pos (by exact_mod_cast (show 1 < m by omega))
        exact (Real.log_pos_iff hp.le).mp (by linarith)
      by_cases hc : Nat.clog 2 m ≤ 1
      · have : (Nat.clog 2 m : ℝ) ≤ 1 := by exact_mod_cast hc
        linarith
      · have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
          by_contra hge
          have hle := (Nat.clog_le_iff_le_pow (b := 2) (x := m) (y := Nat.clog 2 m - 1)
            (by decide : 1 < 2)).mpr (by omega)
          omega
        have hltR : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < m := by exact_mod_cast hlt
        have hlog_lt := log_lt_log (by positivity) hltR
        rw [log_pow] at hlog_lt
        have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hsub] at hlog_lt
        nlinarith
    have hclogn : (Nat.clog 2 n : ℝ) ≤ 4 * log (n : ℝ) := hclog_le n hn
    -- Bound `K ≤ (log n)^(CK / ε)` and `D ≤ T^2 * (log n)^(CK / ε) ≤ (log n)^(CD / ε)`.
    have hK_le : (K : ℝ) ≤ (log (n : ℝ)) ^ (CK / ε) := by
      have hK1 : (K : ℝ) ≤ (A₁ + 1) * (log (n : ℝ)) ^ 2 / ε ^ 3 := by
        have hmax : (K : ℝ) = max (1 : ℝ) (Nat.ceil (A₁ * (log (n : ℝ)) ^ 2 / ε ^ 3) : ℝ) := by
          simp only [K, Nat.cast_max, Nat.cast_one]
        rw [hmax]
        have h1le : (1 : ℝ) ≤ (log (n : ℝ)) ^ 2 / ε ^ 3 := by
          rw [le_div_iff₀ (pow_pos hε0 3)]
          have hsq : (1 : ℝ) ≤ (log (n : ℝ)) ^ 2 := by nlinarith
          have hcube : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
          linarith
        have hsplit : (A₁ + 1) * (log (n : ℝ)) ^ 2 / ε ^ 3 =
            A₁ * ((log (n : ℝ)) ^ 2 / ε ^ 3) + (log (n : ℝ)) ^ 2 / ε ^ 3 := by ring
        refine max_le (by nlinarith) ?_
        have hceil := (Nat.ceil_lt_add_one (a := A₁ * (log (n : ℝ)) ^ 2 / ε ^ 3)
          (by positivity)).le
        have hsplit2 : A₁ * ((log (n : ℝ)) ^ 2 / ε ^ 3) =
            A₁ * (log (n : ℝ)) ^ 2 / ε ^ 3 := by ring
        linarith
      have hA_exp : A₁ + 1 ≤ exp ((A₁ + 1) / ε) :=
        ((Real.add_one_le_exp (A₁ + 1)).trans' (by linarith)).trans
          (exp_le_exp.mpr (by rw [le_div_iff₀ hε0]; nlinarith))
      have hinv_exp : (1 / ε) ^ 3 ≤ exp (3 / ε) := by
        have h1 : 1 / ε ≤ exp (1 / ε) := (Real.add_one_le_exp (1 / ε)).trans' (by linarith)
        calc (1 / ε) ^ 3 ≤ (exp (1 / ε)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          _ = exp (3 / ε) := by rw [← exp_nat_mul]; congr 1; ring
      have hprod_exp : (A₁ + 1) * (1 / ε) ^ 3 ≤ exp ((A₁ + 5) / ε) := by
        calc (A₁ + 1) * (1 / ε) ^ 3
            ≤ exp ((A₁ + 1) / ε) * exp (3 / ε) :=
              mul_le_mul hA_exp hinv_exp (by positivity) (exp_pos _).le
          _ = exp ((A₁ + 4) / ε) := by rw [← exp_add]; congr 1; ring
          _ ≤ exp ((A₁ + 5) / ε) :=
              exp_le_exp.mpr (by rw [div_le_div_iff_of_pos_right hε0]; linarith)
      have hlog2 : (log (n : ℝ)) ^ 2 ≤ (log (n : ℝ)) ^ (2 / ε) := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le hlog_gt1.le (by rw [le_div_iff₀ hε0]; norm_num; linarith)
      calc (K : ℝ) ≤ (A₁ + 1) * (log (n : ℝ)) ^ 2 / ε ^ 3 := hK1
        _ = ((A₁ + 1) * (1 / ε) ^ 3) * (log (n : ℝ)) ^ 2 := by ring
        _ ≤ exp ((A₁ + 5) / ε) * (log (n : ℝ)) ^ (2 / ε) :=
            mul_le_mul hprod_exp hlog2 (by positivity) (exp_pos _).le
        _ ≤ (log (n : ℝ)) ^ (16 * (A₁ + 5) / ε) * (log (n : ℝ)) ^ (2 / ε) :=
            mul_le_mul_of_nonneg_right (exp_div_le_log_rpow hn3R (by positivity) hε0)
              (by positivity)
        _ = (log (n : ℝ)) ^ (CK / ε) := by
            rw [← rpow_add hlog_pos]; congr 1; simp only [CK]; ring
    have hD_le : (D : ℝ) ≤ (log (n : ℝ)) ^ (CD / ε) := by
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
      have hD_le_T2K : (D : ℝ) ≤ (T : ℝ) ^ 2 * (K : ℝ) + 1 := by
        have hmax : (D : ℝ) = max (1 : ℝ)
            (Nat.ceil (A₂ * (T : ℝ) ^ 2 * (log (n : ℝ)) ^ 2 / ε ^ 3) : ℝ) := by
          simp only [D, Nat.cast_max, Nat.cast_one]
        rw [hmax]
        refine max_le (by nlinarith) ?_
        have hceil := (Nat.ceil_lt_add_one
          (a := A₂ * (T : ℝ) ^ 2 * (log (n : ℝ)) ^ 2 / ε ^ 3) (by positivity)).le
        have hKge : A₁ * (log (n : ℝ)) ^ 2 / ε ^ 3 ≤ K :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
        have heqA : A₂ * (T : ℝ) ^ 2 * (log (n : ℝ)) ^ 2 / ε ^ 3 =
            (T : ℝ) ^ 2 * (A₁ * (log (n : ℝ)) ^ 2 / ε ^ 3) := by simp only [A₁, A₂]; ring
        rw [heqA] at hceil ⊢
        have hmul := mul_le_mul_of_nonneg_left hKge (sq_nonneg (T : ℝ))
        linarith
      have h2le : (2 : ℝ) ≤ (log (n : ℝ)) ^ (32 / ε) := by
        have h2e : (2 : ℝ) ≤ exp (2 / ε) := by
          have : (2 : ℝ) ≤ 1 + 2 / ε := by
            have : (1 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
            linarith
          exact this.trans (by linarith [Real.add_one_le_exp (2 / ε)])
        exact h2e.trans (by simpa [show 16 * (2 : ℝ) / ε = 32 / ε by ring] using
          exp_div_le_log_rpow hn3R (a := 2) (by norm_num) hε0)
      have hT2 : (T : ℝ) ^ 2 ≤ (log (n : ℝ)) ^ (16 * C₀ / ε) := by
        calc (T : ℝ) ^ 2 ≤ ((log (n : ℝ)) ^ (8 * C₀ / ε)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le 2
          _ = (log (n : ℝ)) ^ (16 * C₀ / ε) := by
              rw [← rpow_natCast, ← rpow_mul hlog_pos.le]; congr 1; ring
      calc (D : ℝ) ≤ 2 * ((T : ℝ) ^ 2 * (K : ℝ)) := by nlinarith
        _ ≤ (log (n : ℝ)) ^ (32 / ε) *
              ((log (n : ℝ)) ^ (16 * C₀ / ε) * (log (n : ℝ)) ^ (CK / ε)) :=
            mul_le_mul h2le (mul_le_mul hT2 hK_le (Nat.cast_nonneg K) (by positivity))
              (by positivity) (by positivity)
        _ = (log (n : ℝ)) ^ (CD / ε) := by
            rw [← rpow_add hlog_pos, ← rpow_add hlog_pos]
            congr 1; simp only [CD]; ring
    -- Bound `Nat.clog 2 (2^b_w + 1) ≤ b_w + 1 ≤ 32 * T / ε + 3 ≤ (log n)^((8 C₀ + 128) / ε)`.
    have hbw_le : (Nat.clog 2 (2 ^ b_w + 1) : ℝ) ≤ 32 * (T : ℝ) / ε + 3 := by
      have h1 : Nat.clog 2 (2 ^ b_w + 1) ≤ b_w + 1 := by
        rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_succ']
        have : 1 ≤ 2 ^ b_w := Nat.one_le_pow b_w 2 (by omega)
        omega
      have h2 : b_w ≤ max 1 (Nat.ceil (32 * (T : ℝ) / ε)) := commQuantBits_le T ε
      have h3 : (b_w : ℝ) ≤ 32 * (T : ℝ) / ε + 2 := by
        have h2R : (b_w : ℝ) ≤ (max 1 (Nat.ceil (32 * (T : ℝ) / ε)) : ℕ) := by exact_mod_cast h2
        rw [Nat.cast_max, Nat.cast_one] at h2R
        have hceil := (Nat.ceil_lt_add_one (a := 32 * (T : ℝ) / ε) (by positivity)).le
        refine h2R.trans (max_le ?_ ?_)
        · have : 0 ≤ 32 * (T : ℝ) / ε := by positivity
          linarith
        · linarith
      have h1R : (Nat.clog 2 (2 ^ b_w + 1) : ℝ) ≤ (b_w : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hbw_pow : (Nat.clog 2 (2 ^ b_w + 1) : ℝ) ≤
        (log (n : ℝ)) ^ ((8 * C₀ + 128) / ε) := by
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have h35 : 32 * (T : ℝ) / ε + 3 ≤ (35 / ε) * (T : ℝ) := by
        have : (3 : ℝ) ≤ (3 / ε) * (T : ℝ) := by
          have h1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
          have h2 : (3 / ε) * (T : ℝ) = 3 * (1 / ε) * (T : ℝ) := by ring
          nlinarith
        have h32 : (35 / ε) * (T : ℝ) = 32 * (T : ℝ) / ε + (3 / ε) * (T : ℝ) := by ring
        linarith
      have h35_exp : 35 / ε ≤ exp (8 / ε) := by
        have h1 : 1 / ε ≤ exp (1 / ε) := (Real.add_one_le_exp (1 / ε)).trans' (by linarith)
        have h35e : (35 : ℝ) ≤ exp (7 / ε) := by
          have h7 : (35 : ℝ) ≤ exp 7 := by
            have := Real.exp_one_gt_d9
            have hp : (2.7182818283 : ℝ) ^ 7 ≤ exp 7 := by
              rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, exp_nat_mul]
              exact pow_le_pow_left₀ (by norm_num) this.le 7
            have h35' : (35 : ℝ) ≤ (2.7182818283 : ℝ) ^ 7 := by norm_num
            exact h35'.trans hp
          exact h7.trans (exp_le_exp.mpr (by rw [le_div_iff₀ hε0]; linarith))
        calc 35 / ε = 35 * (1 / ε) := by ring
          _ ≤ exp (7 / ε) * exp (1 / ε) := mul_le_mul h35e h1 (by positivity) (exp_pos _).le
          _ = exp (8 / ε) := by rw [← exp_add]; congr 1; ring
      have hexp := exp_div_le_log_rpow hn3R (a := 8) (by norm_num) hε0
      have h128 : 16 * (8 : ℝ) / ε = 128 / ε := by ring
      rw [h128] at hexp
      calc (Nat.clog 2 (2 ^ b_w + 1) : ℝ) ≤ (35 / ε) * (T : ℝ) := hbw_le.trans h35
        _ ≤ (log (n : ℝ)) ^ (128 / ε) * (log (n : ℝ)) ^ (8 * C₀ / ε) :=
            mul_le_mul (h35_exp.trans hexp) hT_le (Nat.cast_nonneg T) (by positivity)
        _ = (log (n : ℝ)) ^ ((8 * C₀ + 128) / ε) := by rw [← rpow_add hlog_pos]; congr 1; ring
    -- Combine the 3 additive depth terms: each is `≤ (1/3) * (log n)^(C / ε)`, or bound sum by
    -- `12 * D * T * max(clog n, clog (2^b_w + 1))`.
    have hK_le_D : (K : ℝ) ≤ D := by
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
      have hle : max 1 (Nat.ceil (A₁ * (log (n : ℝ)) ^ 2 / ε ^ 3)) ≤
          max 1 (Nat.ceil (A₂ * (T : ℝ) ^ 2 * (log (n : ℝ)) ^ 2 / ε ^ 3)) := by
        refine max_le_max le_rfl (Nat.ceil_mono ?_)
        have heq : A₂ * (T : ℝ) ^ 2 * (log (n : ℝ)) ^ 2 / ε ^ 3 =
            (T : ℝ) ^ 2 * (A₁ * (log (n : ℝ)) ^ 2 / ε ^ 3) := by simp only [A₁, A₂]; ring
        rw [heq]
        have hsq : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
        nlinarith [show 0 ≤ A₁ * (log (n : ℝ)) ^ 2 / ε ^ 3 by positivity]
      exact Nat.cast_le.mpr hle
    have hclogn_pow : (Nat.clog 2 n : ℝ) ≤ (log (n : ℝ)) ^ ((8 * C₀ + 128) / ε) := by
      have h4e : (4 : ℝ) ≤ exp (2 / ε) := by
        have h42 : (4 : ℝ) ≤ exp 2 := by
          have := Real.exp_one_gt_d9
          have hp : (2.7182818283 : ℝ) ^ 2 ≤ exp 2 := by
            rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) this.le 2
          have h4' : (4 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 := by norm_num
          exact h4'.trans hp
        exact h42.trans (exp_le_exp.mpr (by rw [le_div_iff₀ hε0]; linarith))
      have hexp := exp_div_le_log_rpow hn3R (a := 2) (by norm_num) hε0
      have hlog1 : log (n : ℝ) ≤ (log (n : ℝ)) ^ (16 / ε) := by
        calc log (n : ℝ) = (log (n : ℝ)) ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ (log (n : ℝ)) ^ (16 / ε) :=
              rpow_le_rpow_of_exponent_le hlog_gt1.le (by rw [le_div_iff₀ hε0]; linarith)
      calc (Nat.clog 2 n : ℝ) ≤ 4 * log (n : ℝ) := hclogn
        _ ≤ (log (n : ℝ)) ^ (16 * 2 / ε) * (log (n : ℝ)) ^ (16 / ε) :=
            mul_le_mul (h4e.trans hexp) hlog1 hlog_pos.le (by positivity)
        _ = (log (n : ℝ)) ^ (48 / ε) := by rw [← rpow_add hlog_pos]; congr 1; ring
        _ ≤ (log (n : ℝ)) ^ ((8 * C₀ + 128) / ε) :=
            rpow_le_rpow_of_exponent_le hlog_gt1.le
              (div_le_div_of_nonneg_right (by linarith) hε0.le)
    have h4_pow : (4 : ℝ) ≤ (log (n : ℝ)) ^ (128 / ε) := by
      have h4e : (4 : ℝ) ≤ exp (8 / ε) := by
        have h42 : (4 : ℝ) ≤ exp 2 := by
          have := Real.exp_one_gt_d9
          have hp : (2.7182818283 : ℝ) ^ 2 ≤ exp 2 := by
            rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) this.le 2
          have h4' : (4 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 := by norm_num
          exact h4'.trans hp
        exact h42.trans (exp_le_exp.mpr (by rw [le_div_iff₀ hε0]; linarith))
      have hexp := exp_div_le_log_rpow hn3R (a := 8) (by norm_num) hε0
      have h128 : 16 * (8 : ℝ) / ε = 128 / ε := by ring
      rw [h128] at hexp
      exact h4e.trans hexp
    have hP_real : (P.depth : ℝ) ≤
        (T : ℝ) * (((K : ℝ) + 1) * (Nat.clog 2 n : ℝ)) + (D : ℝ) * (Nat.clog 2 n : ℝ) +
          (D : ℝ) * ((T : ℝ) * (Nat.clog 2 (2 ^ b_w + 1) : ℝ)) := by
      exact_mod_cast hdepth
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hterm_all : (P.depth : ℝ) ≤
        4 * ((T : ℝ) * (D : ℝ) * (log (n : ℝ)) ^ ((8 * C₀ + 128) / ε)) := by
      have ht1 : (T : ℝ) * (((K : ℝ) + 1) * (Nat.clog 2 n : ℝ)) ≤
          2 * ((T : ℝ) * (D : ℝ) * (log (n : ℝ)) ^ ((8 * C₀ + 128) / ε)) := by
        have hK1 : (K : ℝ) + 1 ≤ 2 * (D : ℝ) := by linarith
        have hmul := mul_le_mul hK1 hclogn_pow (Nat.cast_nonneg _) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg T)
        linarith
      have ht2 : (D : ℝ) * (Nat.clog 2 n : ℝ) ≤
          (T : ℝ) * (D : ℝ) * (log (n : ℝ)) ^ ((8 * C₀ + 128) / ε) := by
        have h1 := mul_le_mul_of_nonneg_left hclogn_pow (Nat.cast_nonneg D)
        nlinarith [show 0 ≤ (D : ℝ) * (log (n : ℝ)) ^ ((8 * C₀ + 128) / ε) by positivity]
      have ht3 : (D : ℝ) * ((T : ℝ) * (Nat.clog 2 (2 ^ b_w + 1) : ℝ)) ≤
          (T : ℝ) * (D : ℝ) * (log (n : ℝ)) ^ ((8 * C₀ + 128) / ε) := by
        have h1 := mul_le_mul_of_nonneg_left hbw_pow (Nat.cast_nonneg T)
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D)
        linarith
      linarith
    calc (P.depth : ℝ)
        ≤ 4 * ((T : ℝ) * (D : ℝ) * (log (n : ℝ)) ^ ((8 * C₀ + 128) / ε)) := hterm_all
      _ ≤ (log (n : ℝ)) ^ (128 / ε) *
            ((log (n : ℝ)) ^ (8 * C₀ / ε) * (log (n : ℝ)) ^ (CD / ε) *
              (log (n : ℝ)) ^ ((8 * C₀ + 128) / ε)) := by
          have hTD := mul_le_mul hT_le hD_le (Nat.cast_nonneg D) (by positivity)
          have hTD3 := mul_le_mul_of_nonneg_right hTD (by positivity :
            0 ≤ (log (n : ℝ)) ^ ((8 * C₀ + 128) / ε))
          exact mul_le_mul h4_pow hTD3 (by positivity) (by positivity)
      _ = (log (n : ℝ)) ^ (C / ε) := by
          rw [← rpow_add hlog_pos, ← rpow_add hlog_pos, ← rpow_add hlog_pos]
          congr 1; simp only [C]; ring
  · -- Prove `PrivateCoin.ecomplexity ≤ P.depth` by verifying `P.Solves`.
    refine PrivateCoin.ecomplexity_le_depth (P := P) fun uA huA uB huB ↦ ?_
    have hq_l1 : 2 * (n : ℝ) / (2 : ℝ) ^ b_q ≤ ε / 16 := commQuantBits_l1_le hε0
    have hw_l1 : 2 * (T : ℝ) / (2 : ℝ) ^ b_w ≤ ε / 16 := commQuantBits_l1_le hε0
    have hR_l1 : 2 * (n : ℝ) / (2 : ℝ) ^ b_R ≤ ε / (16 * T) := by
      have hceil : 32 * (n : ℝ) * (T : ℝ) / ε ≤ ((2 ^ b_R : ℕ) : ℝ) := by
        have h1 : 32 * (n : ℝ) * (T : ℝ) / ε ≤
            (max 1 (Nat.ceil (32 * (n : ℝ) * (T : ℝ) / ε)) : ℕ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
        have h2 : max 1 (Nat.ceil (32 * (n : ℝ) * (T : ℝ) / ε)) ≤ 2 ^ b_R :=
          Nat.le_pow_clog (by decide : 1 < 2) _
        exact h1.trans (by exact_mod_cast h2)
      have hpow : 32 * (n : ℝ) * (T : ℝ) / ε ≤ (2 : ℝ) ^ b_R := by simpa using hceil
      rw [div_le_iff₀ (by positivity)]
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ ε / (16 * T) by positivity)
      have hsimp : ε / (16 * T) * (32 * (n : ℝ) * (T : ℝ) / ε) = 2 * (n : ℝ) := by
        field_simp; ring
      linarith
    have hswap : ∀ r : ℕ → Fin n → ℝ, (∀ t < T, ∀ i, r t i ∈ Set.Icc (0 : ℝ) 1) →
        swapRegret (fastSwapRegretAlg (ε / 8) r) r T ≤ (ε / 8) * T := fun r hr ↦ by
      have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
      have h := fastSwapRegretAlg_swapRegret_le (ι := Fin n) (by omega)
        (show 0 < ε / 8 by linarith) (show ε / 8 ≤ 1 by linarith) (by simpa [hcard] using hr)
      simpa [hcard] using h
    have herr := errorProb_commFullPrivateCoin_le (K := K) (b_q := b_q) (b_R := b_R) (b_w := b_w)
      hn0 hT hK hD (fastSwapRegretAlg_isCausalOnlineAlg (ε / 8)) hε0 hq_l1 hR_l1 hw_l1 hswap
      huA huB
    refine herr.trans ?_
    exact comm_errorProb_le_superpoly hC₀pos hn hT hε0 hε1 hT_le
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))

/-- **Corollary 3 (`cor:communication`, Public-Coin Communication Complexity of Approximate CE)**:
follows immediately from `exists_privateCoin_approxCE` via
`Cslib.Communication.PublicCoin.ecomplexity_le_privateCoin`. -/
theorem exists_publicCoin_approxCE :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ d : ℕ, (d : ℝ) ≤ (log (n : ℝ)) ^ (C / ε) ∧
          PublicCoin.ecomplexity ((n : ℝ) ^ (-log (n : ℝ) / ε))
            (fun (uA uB : Fin n → Fin n → ℝ) (σ : Convexity.StdSimplex ℝ (Fin 2 → Fin n)) ↦
              (twoPlayerGame uA uB).IsApproxCE ε σ)
            {uA | ∀ i j, uA i j ∈ Set.Icc (0 : ℝ) 1}
            {uB | ∀ i j, uB i j ∈ Set.Icc (0 : ℝ) 1} ≤ d := by
  obtain ⟨C, hC, hpriv⟩ := exists_privateCoin_approxCE
  refine ⟨C, hC, fun n hn ε hε0 hε1 ↦ ?_⟩
  obtain ⟨d, hd, hcomp⟩ := hpriv n hn ε hε0 hε1
  exact ⟨d, hd, PublicCoin.ecomplexity_le_privateCoin.trans hcomp⟩


end TwoStageComm

end Papers.arxiv_2310_19647
