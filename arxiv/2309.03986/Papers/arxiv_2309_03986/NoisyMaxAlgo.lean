module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03986.NoisyMax
public import Papers.arxiv_2309_03986.ProdBernoulli
public import Papers.arxiv_2309_03986.SeqCompose
public import Papers.arxiv_2309_03986.TournamentSeq

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Actual Algorithm 6 (`NoisyMax`) Policy and Finite/Asymptotic Guarantees

Constructs the explicit `RandSeqPolicy (Fin n → Bool) (Fin n × Fin n) (Fin n)` realizations of
Algorithm 6 (`\textsc{NoisyMax}`, `noisyMaxPolicy` and `noisyMaxRescaledPolicy`) and the literal
empty-$\mathcal{S}$ variant `noisyMaxNaiveEmptyPolicy` from Zhu–Wang–Ghaddar–Jiao–Wang
(`arXiv:2309.03986v1`), proving:
- the empty-$\mathcal{S}$ counterexample `noisyMaxNaiveEmptyPolicy_empty_counterexample`;
- Lemma 4.3 worst-case error bounds (`noisyMaxPolicy_successProb_isMaxIndex_ge`,
  `noisyMaxPolicy_errorProb_le`);
- Lemma 4.4 finite expected-query bounds (`noisyMaxSharpExpectedQueriesBound`,
  `noisyMaxPolicy_expectedTotalQueries_sharp_le`, `noisyMaxPolicy_expectedTotalQueries_le`);
- the Theorem 2.4 summary (`thm_max_upper_summary`) and intended-domain witness
  (`exists_noisyMax_intended_domain_witness`).

## Source correspondence

- `journal_paper.tex`:
  - Section 2.3 (lines 260–266).
  - Section 4.2 (lines 584–693).

## Formalization Notes

- **Section 4.2, Algorithm 6 (lines 594–601)**:
  Line 5 omits an empty-$\mathcal{S}$ fallback. Returning index `0` on `S = []`
  (`noisyMaxNaiveEmptyPolicy`) gives error `> 3δ` at `n = 9, δ = 1/2000, p = 1/4, x = maxBaseSeq 9`
  (`noisyMaxNaiveEmptyPolicy_empty_counterexample`). Falling back to `tournamentMaxSeq δ p _ id`
  (`noisyMaxGivenSample`, `noisyMaxPolicy`) yields worst-case error `≤ 3δ` for all `n ≥ 3`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Active Index Lists, Sampling Probability, and Algorithm 6 Realizations -/

/-- Sampled index list $\mathcal{S}$ in Lines 2–4 of Algorithm 6 (`\textsc{NoisyMax}`). -/
def maxActiveIndices {n : ℕ} (v : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter fun i ↦ v i

theorem maxActiveIndices_def {n : ℕ} (v : Fin n → Bool) :
    maxActiveIndices v = (List.finRange n).filter fun i ↦ v i := (rfl)

theorem mem_maxActiveIndices_iff {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    i ∈ maxActiveIndices v ↔ v i = true := by simp [maxActiveIndices_def]

theorem maxActiveIndices_nodup {n : ℕ} (v : Fin n → Bool) : (maxActiveIndices v).Nodup := by
  rw [maxActiveIndices_def]; exact (List.nodup_finRange n).filter _

theorem maxActiveIndices_length {n : ℕ} (v : Fin n → Bool) :
    (maxActiveIndices v).length = boolCountTrue v := by
  rw [boolCountTrue_def, ← List.toFinset_card_of_nodup (maxActiveIndices_nodup v)]
  congr 1; ext i; simp [mem_maxActiveIndices_iff]

theorem maxActiveIndices_length_le {n : ℕ} (v : Fin n → Bool) :
    (maxActiveIndices v).length ≤ n := by
  rw [maxActiveIndices_length, boolCountTrue_def]
  simpa using (Finset.univ.filter fun i : Fin n ↦ v i = true).card_le_univ

private lemma maxActiveIndices_add_compl_length {n : ℕ} (v : Fin n → Bool) :
    (maxActiveIndices v).length + (maxActiveIndices fun u ↦ !v u).length = n := by
  rw [maxActiveIndices_length, maxActiveIndices_length, boolCountTrue_def, boolCountTrue_def]
  have hcompl : (Finset.univ.filter fun i : Fin n ↦ (!v i) = true) =
      Finset.univ.filter fun i : Fin n ↦ ¬ (v i = true) := by ext i; simp
  rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log n := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1)
        (exp_one_lt_three.trans_le (by exact_mod_cast hn))

/-- Per-coordinate sampling probability $1 / \log n$ in Line 3 of Algorithm 6. -/
noncomputable def noisyMaxSampleProb (n : ℕ) : ℝ := 1 / Real.log n

theorem noisyMaxSampleProb_def (n : ℕ) : noisyMaxSampleProb n = 1 / Real.log n := (rfl)

/-- Sampling probability $1 / \log n$ packaged in `unitInterval` for $n \ge 3$. -/
noncomputable def noisyMaxSampleUnit (n : ℕ) (hn : 3 ≤ n) : unitInterval :=
  ⟨1 / Real.log n,
    div_nonneg zero_le_one (zero_lt_one.trans (one_lt_log_of_three_le hn)).le,
    (div_le_one (zero_lt_one.trans (one_lt_log_of_three_le hn))).mpr
      (one_lt_log_of_three_le hn).le⟩

theorem noisyMaxSampleUnit_coe (n : ℕ) (hn : 3 ≤ n) :
    ((noisyMaxSampleUnit n hn : unitInterval) : ℝ) = 1 / Real.log n := (rfl)

/-- Deterministic sequential strategy executed by Algorithm 6 (`\textsc{NoisyMax}`) given subset
indicator `v : Fin n → Bool` (`S := maxActiveIndices v`).
When `S` is empty, falls back to `tournamentMaxSeq δ p _ id` on all `n` items. -/
noncomputable def noisyMaxGivenSample {n : ℕ} (hn : 3 ≤ n) (δ p : ℝ)
    (v : Fin n → Bool) : SeqStrategy (Fin n × Fin n) (Fin n) :=
  let S := maxActiveIndices v
  let Sc := maxActiveIndices fun u ↦ !v u
  if h0 : S.length = 0 then
    tournamentMaxSeq δ p (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) hn) id
  else
    have hpos : 1 ≤ S.length := Nat.pos_of_ne_zero h0
    (tournamentMaxSeq δ p hpos fun j ↦ S[j]).bind fun yHat ↦
      (SeqStrategy.seqFinM Sc.length fun j ↦ noisyCompareSeq δ p yHat Sc[j]).bind fun acc ↦
        let Zlist : List (Fin n) :=
          yHat :: ((List.finRange Sc.length).filter fun j ↦ acc j).map fun j ↦ Sc[j]
        tournamentMaxSeq δ p (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ Zlist.length)
          fun k ↦ Zlist[k]

theorem noisyMaxGivenSample_def {n : ℕ} (hn : 3 ≤ n) (δ p : ℝ) (v : Fin n → Bool) :
    noisyMaxGivenSample hn δ p v =
      let S := maxActiveIndices v
      let Sc := maxActiveIndices fun u ↦ !v u
      if h0 : S.length = 0 then
        tournamentMaxSeq δ p (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) hn) id
      else
        have hpos : 1 ≤ S.length := Nat.pos_of_ne_zero h0
        (tournamentMaxSeq δ p hpos fun j ↦ S[j]).bind fun yHat ↦
          (SeqStrategy.seqFinM Sc.length fun j ↦ noisyCompareSeq δ p yHat Sc[j]).bind
            fun acc ↦
              let Zlist : List (Fin n) :=
                yHat :: ((List.finRange Sc.length).filter fun j ↦ acc j).map fun j ↦ Sc[j]
              tournamentMaxSeq δ p (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ Zlist.length)
                fun k ↦ Zlist[k] :=
  (rfl)

private lemma noisyMaxGivenSample_of_empty {n : ℕ} (hn : 3 ≤ n) (δ p : ℝ) {v : Fin n → Bool}
    (h0 : (maxActiveIndices v).length = 0) :
    noisyMaxGivenSample hn δ p v =
      tournamentMaxSeq δ p (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) hn) id := by
  rw [noisyMaxGivenSample_def]; dsimp only; simp only [h0, ↓reduceDIte]

private lemma noisyMaxGivenSample_of_nonempty {n : ℕ} (hn : 3 ≤ n) (δ p : ℝ)
    {v : Fin n → Bool} (hpos : 1 ≤ (maxActiveIndices v).length) :
    noisyMaxGivenSample hn δ p v =
      let S := maxActiveIndices v; let Sc := maxActiveIndices fun u ↦ !v u
      (tournamentMaxSeq δ p hpos fun j ↦ S[j]).bind fun yHat ↦
        (SeqStrategy.seqFinM Sc.length fun j ↦ noisyCompareSeq δ p yHat Sc[j]).bind fun acc ↦
          let Zlist : List (Fin n) :=
            yHat :: ((List.finRange Sc.length).filter fun j ↦ acc j).map fun j ↦ Sc[j]
          tournamentMaxSeq δ p (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ Zlist.length)
            fun k ↦ Zlist[k] := by
  rw [noisyMaxGivenSample_def]; dsimp only
  simp only [show (maxActiveIndices v).length ≠ 0 by omega, ↓reduceDIte]

/-- Canonical `RandSeqPolicy (Fin n → Bool) (Fin n × Fin n) (Fin n)` realizing Algorithm 6
(`\textsc{NoisyMax}`) with i.i.d. `Bern(1 / log n)` sampling of `S`. -/
noncomputable def noisyMaxPolicy (n : ℕ) (hn : 3 ≤ n) (δ p : ℝ) :
    RandSeqPolicy (Fin n → Bool) (Fin n × Fin n) (Fin n) where
  μ := (prodBernoulliPMF n fun _ ↦ noisyMaxSampleUnit n hn).toMeasure
  isProb := PMF.toMeasure.isProbabilityMeasure _
  strategy := noisyMaxGivenSample hn δ p
  measurable_step := fun _ _ ↦ MeasurableSet.of_discrete

theorem noisyMaxPolicy_μ (n : ℕ) (hn : 3 ≤ n) (δ p : ℝ) :
    (noisyMaxPolicy n hn δ p).μ =
      (prodBernoulliPMF n fun _ ↦ noisyMaxSampleUnit n hn).toMeasure := (rfl)

theorem noisyMaxPolicy_strategy (n : ℕ) (hn : 3 ≤ n) (δ p : ℝ) :
    (noisyMaxPolicy n hn δ p).strategy = noisyMaxGivenSample hn δ p := (rfl)

/-- Rescaled Algorithm 6 policy `noisyMaxPolicy n hn (δ / 3) p` achieving overall error at most
`δ` for Theorem 2.4. -/
noncomputable def noisyMaxRescaledPolicy (n : ℕ) (hn : 3 ≤ n) (δ p : ℝ) :
    RandSeqPolicy (Fin n → Bool) (Fin n × Fin n) (Fin n) :=
  noisyMaxPolicy n hn (δ / 3) p

theorem noisyMaxRescaledPolicy_def (n : ℕ) (hn : 3 ≤ n) (δ p : ℝ) :
    noisyMaxRescaledPolicy n hn δ p = noisyMaxPolicy n hn (δ / 3) p := (rfl)

/-- Variant of `noisyMaxGivenSample` returning index `0` directly when `S` is empty instead of
falling back to `tournamentMaxSeq`. -/
noncomputable def noisyMaxNaiveEmptySample {n : ℕ} (hn : 3 ≤ n) (δ p : ℝ)
    (v : Fin n → Bool) : SeqStrategy (Fin n × Fin n) (Fin n) :=
  let S := maxActiveIndices v; let Sc := maxActiveIndices fun u ↦ !v u
  if h0 : S.length = 0 then
    SeqStrategy.pure ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩
  else
    have hpos : 1 ≤ S.length := Nat.pos_of_ne_zero h0
    (tournamentMaxSeq δ p hpos fun j ↦ S[j]).bind fun yHat ↦
      (SeqStrategy.seqFinM Sc.length fun j ↦ noisyCompareSeq δ p yHat Sc[j]).bind fun acc ↦
        let Zlist : List (Fin n) :=
          yHat :: ((List.finRange Sc.length).filter fun j ↦ acc j).map fun j ↦ Sc[j]
        tournamentMaxSeq δ p (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ Zlist.length)
          fun k ↦ Zlist[k]

theorem noisyMaxNaiveEmptySample_def {n : ℕ} (hn : 3 ≤ n) (δ p : ℝ) (v : Fin n → Bool) :
    noisyMaxNaiveEmptySample hn δ p v =
      let S := maxActiveIndices v; let Sc := maxActiveIndices fun u ↦ !v u
      if h0 : S.length = 0 then
        SeqStrategy.pure ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩
      else
        have hpos : 1 ≤ S.length := Nat.pos_of_ne_zero h0
        (tournamentMaxSeq δ p hpos fun j ↦ S[j]).bind fun yHat ↦
          (SeqStrategy.seqFinM Sc.length fun j ↦ noisyCompareSeq δ p yHat Sc[j]).bind
            fun acc ↦
              let Zlist : List (Fin n) :=
                yHat :: ((List.finRange Sc.length).filter fun j ↦ acc j).map fun j ↦ Sc[j]
              tournamentMaxSeq δ p (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ Zlist.length)
                fun k ↦ Zlist[k] :=
  (rfl)

private lemma noisyMaxNaiveEmptySample_of_empty {n : ℕ} (hn : 3 ≤ n) (δ p : ℝ)
    {v : Fin n → Bool} (h0 : (maxActiveIndices v).length = 0) :
    noisyMaxNaiveEmptySample hn δ p v =
      SeqStrategy.pure ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ := by
  rw [noisyMaxNaiveEmptySample_def]; dsimp only; simp only [h0, ↓reduceDIte]

/-- `RandSeqPolicy` packaging `noisyMaxNaiveEmptySample` for the empty-$\mathcal{S}$
counterexample. -/
noncomputable def noisyMaxNaiveEmptyPolicy (n : ℕ) (hn : 3 ≤ n) (δ p : ℝ) :
    RandSeqPolicy (Fin n → Bool) (Fin n × Fin n) (Fin n) where
  μ := (prodBernoulliPMF n fun _ ↦ noisyMaxSampleUnit n hn).toMeasure
  isProb := PMF.toMeasure.isProbabilityMeasure _
  strategy := noisyMaxNaiveEmptySample hn δ p
  measurable_step := fun _ _ ↦ MeasurableSet.of_discrete

theorem noisyMaxNaiveEmptyPolicy_μ (n : ℕ) (hn : 3 ≤ n) (δ p : ℝ) :
    (noisyMaxNaiveEmptyPolicy n hn δ p).μ =
      (prodBernoulliPMF n fun _ ↦ noisyMaxSampleUnit n hn).toMeasure := (rfl)

theorem noisyMaxNaiveEmptyPolicy_strategy (n : ℕ) (hn : 3 ≤ n) (δ p : ℝ) :
    (noisyMaxNaiveEmptyPolicy n hn δ p).strategy = noisyMaxNaiveEmptySample hn δ p := (rfl)

/-! ### Local Strategy Composition and Product-Bernoulli Helpers -/

private lemma maxQueryEnv_mem_Icc_algo {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → ℝ) (q : Fin n × Fin n) : maxQueryEnv p x q ∈ Set.Icc 0 1 := by
  rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _

private lemma max_sum_outputProb_eq_one_fin {Q α : Type*} [Fintype α] [DecidableEq α]
    (s : SeqStrategy Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (hfin : s.ennrealExpectedTotalQueries ν ≠ ⊤) : ∑ a : α, s.outputProb ν a = 1 := by
  have hbound : ∀ n : ℕ, (n : ℝ) * (s.evalTree n).outputProb ν none ≤
      s.expectedTotalQueries ν := fun n ↦ by
    rw [SeqStrategy.evalTree_def]
    exact (s.nat_mul_outputProb_none_le_expectedTotalQueries hν n []).trans
      ((SeqStrategy.evalTree_def s n) ▸ s.evalTree_expectedTotalQueries_le ν n hfin)
  have hdiv : Tendsto (fun n : ℕ ↦ s.expectedTotalQueries ν / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnone : Tendsto (fun n : ℕ ↦ (s.evalTree n).outputProb ν none) atTop (nhds 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ (s.evalTree n).outputProb_nonneg hν none) ?_ hdiv
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (le_div_iff₀' (Nat.cast_pos.mpr hn)).mpr (hbound n)
  have hsum := s.sum_ennrealOutputProb_eq_one_of_tendsto_none hν hnone
  simp_rw [SeqStrategy.outputProb_def]
  rw [← ENNReal.toReal_sum (fun a _ ↦ s.ennrealOutputProb_ne_top hν a), hsum, ENNReal.toReal_one]

private lemma max_sum_bool_outputProb_eq_one {Q : Type*} (s : SeqStrategy Q Bool) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (hfin : s.ennrealExpectedTotalQueries ν ≠ ⊤) :
    s.outputProb ν false + s.outputProb ν true = 1 := by
  have h := max_sum_outputProb_eq_one_fin s hν hfin; rwa [Fintype.sum_bool, add_comm] at h

private lemma max_seqFinM_single_coord_prob_sum {Q : Type*} {m : ℕ}
    (f : Fin m → SeqStrategy Q Bool) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (hfin : ∀ j : Fin m, (f j).ennrealExpectedTotalQueries ν ≠ ⊤)
    (j₀ : Fin m) (expected : Bool) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool ↦ v j₀ = expected),
        (SeqStrategy.seqFinM m f).outputProb ν v) = (f j₀).outputProb ν expected := by
  let g : Fin m → Bool → ℝ := fun j b ↦
    if j = j₀ then (if b = expected then (f j).outputProb ν b else 0) else (f j).outputProb ν b
  have hterm : ∀ v : Fin m → Bool,
      (if v j₀ = expected then (SeqStrategy.seqFinM m f).outputProb ν v else 0) =
        ∏ j : Fin m, g j (v j) := fun v ↦ by
    split_ifs with hv
    · rw [SeqStrategy.outputProb_seqFinM m f hν v]
      refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp only [g]
      by_cases hj : j = j₀
      · subst hj; simp [hv]
      · simp [hj]
    · symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [g, hv])
  rw [Finset.sum_filter]; simp_rw [hterm, ← Fintype.prod_sum g]
  have hcoord : ∀ j : Fin m, ∑ b : Bool, g j b =
      if j = j₀ then (f j₀).outputProb ν expected else 1 := fun j ↦ by
    rw [Fintype.sum_bool]; dsimp only [g]
    by_cases hj : j = j₀
    · subst hj; cases expected <;> simp
    · simp [hj, add_comm, max_sum_bool_outputProb_eq_one (f j) hν (hfin j)]
  simp_rw [hcoord, Finset.prod_ite_eq']; simp

private lemma max_bind_good_outputProb_ge {Q α β : Type*} [Finite α] [DecidableEq α] [Finite β]
    [DecidableEq β] (s : SeqStrategy Q α) (k : α → SeqStrategy Q β) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (goodA : Finset α) (goodB : Finset β)
    {e₁ e₂ : ℝ} (he₁_nn : 0 ≤ e₁) (he₂_nn : 0 ≤ e₂)
    (hs_good : 1 - e₁ ≤ ∑ a ∈ goodA, s.outputProb ν a)
    (hk_good : ∀ a ∈ goodA, 1 - e₂ ≤ ∑ b ∈ goodB, (k a).outputProb ν b) :
    1 - (e₁ + e₂) ≤ ∑ b ∈ goodB, (s.bind k).outputProb ν b := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  by_cases he₂_gt : 1 < e₂
  · linarith [Finset.sum_nonneg fun b (_ : b ∈ goodB) ↦ (s.bind k).outputProb_nonneg ν b]
  · have hprod : 1 - (e₁ + e₂) ≤ (1 - e₁) * (1 - e₂) := by nlinarith
    calc 1 - (e₁ + e₂)
      _ ≤ (∑ a ∈ goodA, s.outputProb ν a) * (1 - e₂) :=
          hprod.trans (mul_le_mul_of_nonneg_right hs_good (by linarith))
      _ = ∑ a ∈ goodA, s.outputProb ν a * (1 - e₂) := Finset.sum_mul _ _ _
      _ ≤ ∑ a ∈ goodA, s.outputProb ν a * ∑ b ∈ goodB, (k a).outputProb ν b :=
          Finset.sum_le_sum fun a ha ↦
            mul_le_mul_of_nonneg_left (hk_good a ha) (s.outputProb_nonneg ν a)
      _ ≤ ∑ a : α, s.outputProb ν a * ∑ b ∈ goodB, (k a).outputProb ν b :=
          Finset.sum_le_univ_sum_of_nonneg fun a ↦ mul_nonneg (s.outputProb_nonneg ν a)
            (Finset.sum_nonneg fun _ _ ↦ SeqStrategy.outputProb_nonneg _ ν _)
      _ = ∑ b ∈ goodB, ∑ a : α, s.outputProb ν a * (k a).outputProb ν b := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ b ∈ goodB, (s.bind k).outputProb ν b :=
          Finset.sum_congr rfl fun b _ ↦ (SeqStrategy.outputProb_bind s k hν b).symm

private lemma randSeqPolicy_prodBernoulli_outputProb {n : ℕ} {Q α : Type*} [DecidableEq α]
    (pol : RandSeqPolicy (Fin n → Bool) Q α) (q : Fin n → unitInterval)
    (hμ : pol.μ = (prodBernoulliPMF n q).toMeasure)
    {ν : Q → ℝ} (hν : ∀ q', ν q' ∈ Set.Icc 0 1) (a : α) :
    pol.outputProb ν a =
      ∑ v : Fin n → Bool,
        prodBernoulliWeight (fun i ↦ (q i : ℝ)) v * (pol.strategy v).outputProb ν a := by
  rw [RandSeqPolicy.outputProb_def, RandSeqPolicy.ennrealOutputProb_def, hμ,
    lintegral_prodBernoulliPMF,
    ENNReal.toReal_sum fun v _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((pol.strategy v).ennrealOutputProb_ne_top hν a)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (prodBernoulliWeight_nonneg
      (fun i ↦ (q i).property) v),
    SeqStrategy.outputProb_def]

private lemma randSeqPolicy_prodBernoulli_expectedTotalQueries {n : ℕ} {Q α : Type*}
    (pol : RandSeqPolicy (Fin n → Bool) Q α) (q : Fin n → unitInterval)
    (hμ : pol.μ = (prodBernoulliPMF n q).toMeasure) (ν : Q → ℝ)
    (hfin : ∀ v : Fin n → Bool, (pol.strategy v).ennrealExpectedTotalQueries ν ≠ ⊤) :
    pol.ennrealExpectedTotalQueries ν ≠ ⊤ ∧
    pol.expectedTotalQueries ν = ∑ v : Fin n → Bool,
      prodBernoulliWeight (fun i ↦ (q i : ℝ)) v * (pol.strategy v).expectedTotalQueries ν := by
  have hsum_eq : pol.ennrealExpectedTotalQueries ν =
      ∑ v : Fin n → Bool, ENNReal.ofReal (prodBernoulliWeight (fun i ↦ (q i : ℝ)) v) *
        (pol.strategy v).ennrealExpectedTotalQueries ν := by
    rw [RandSeqPolicy.ennrealExpectedTotalQueries_def, hμ]
    exact lintegral_prodBernoulliPMF q fun v ↦ (pol.strategy v).ennrealExpectedTotalQueries ν
  have hne : ∀ v ∈ (Finset.univ : Finset (Fin n → Bool)),
      ENNReal.ofReal (prodBernoulliWeight (fun i ↦ (q i : ℝ)) v) *
        (pol.strategy v).ennrealExpectedTotalQueries ν ≠ ⊤ := fun v _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin v)
  refine ⟨by rw [hsum_eq]; exact ENNReal.sum_ne_top.mpr hne, ?_⟩
  rw [RandSeqPolicy.expectedTotalQueries_def, hsum_eq, ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (prodBernoulliWeight_nonneg
      (fun i ↦ (q i).property) v),
    SeqStrategy.expectedTotalQueries_def]

private lemma tournamentMaxSeq_filter_prob_ge {n r : ℕ} {δ p : ℝ} (hδ0 : 0 < δ)
    (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → ℝ)
    (hr : 1 ≤ r) (ys : Fin r → Fin n) (T : Finset (Fin n))
    (hT : ∀ a, a ∈ Set.range ys → (∀ m : Fin r, x (ys m) ≤ x a) → a ∈ T) :
    1 - δ ≤ ∑ a ∈ T, (tournamentMaxSeq δ p hr ys).outputProb (maxQueryEnv p x) a := by
  have htour := tournamentMaxSeq_successProb_ge hδ0 hδ12 hp0 hp12 x hr ys
  obtain ⟨_, hbd, _⟩ := tournamentMax_error_and_queries_bounds r hδ0 hδ12 hp0 hp12
  have hsub : Finset.univ.filter
      (fun a : Fin n ↦ a ∈ Set.range ys ∧ ∀ m : Fin r, x (ys m) ≤ x a) ⊆ T := fun a ha ↦ by
    obtain ⟨_, ha_rng, ha_max⟩ := Finset.mem_filter.mp ha
    exact hT a ha_rng ha_max
  have hle : (∑ a ∈ Finset.univ.filter (fun a : Fin n ↦
        a ∈ Set.range ys ∧ ∀ m : Fin r, x (ys m) ≤ x a),
      (tournamentMaxSeq δ p hr ys).outputProb (maxQueryEnv p x) a) ≤
      ∑ a ∈ T, (tournamentMaxSeq δ p hr ys).outputProb (maxQueryEnv p x) a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ SeqStrategy.outputProb_nonneg _ _ _
  linarith

private lemma ite_indicator_mono {C : ℝ} {a b : ℕ} (h : a ≤ b) :
    (if C ≤ (a : ℝ) then (1 : ℝ) else 0) ≤ if C ≤ (b : ℝ) then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans (by exact_mod_cast h)) h2
  · exact zero_le_one
  · exact le_rfl

/-! ### Empty-$\mathcal{S}$ Counterexample (`noisyMaxNaiveEmptyPolicy`) -/

/-- **Counterexample to returning index `0` on `S = []` in Algorithm 6**:
at `n = 9`, `δ = 1 / 2000`, `p = 1 / 4`, and `x = maxBaseSeq 9` (`maxIndex x = 8`),
`noisyMaxNaiveEmptyPolicy` fails with probability `> (1 - 1 / log 9)^9 > 1 / 512 > 3δ`. -/
theorem noisyMaxNaiveEmptyPolicy_empty_counterexample :
    let n : ℕ := 9; let hn : 3 ≤ n := by decide
    let δ : ℝ := 1 / 2000; let p : ℝ := 1 / 4; let x : Fin n → ℝ := maxBaseSeq n
    0 < δ ∧ δ < 1 / 2 ∧ 0 < p ∧ p < 1 / 2 ∧
      3 * δ < (noisyMaxNaiveEmptyPolicy n hn δ p).errorProb (maxQueryEnv p x) (maxIndex x) := by
  dsimp only
  have hn : 3 ≤ (9 : ℕ) := by decide
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  let x : Fin 9 → ℝ := maxBaseSeq 9; let q : Fin 9 → unitInterval := fun _ ↦ noisyMaxSampleUnit 9 hn
  have hν : ∀ qu, maxQueryEnv (1 / 4) x qu ∈ Set.Icc 0 1 :=
    maxQueryEnv_mem_Icc_algo (by norm_num) (by norm_num) x
  have hout := randSeqPolicy_prodBernoulli_outputProb
    (noisyMaxNaiveEmptyPolicy 9 hn (1 / 2000) (1 / 4)) q
    (noisyMaxNaiveEmptyPolicy_μ 9 hn (1 / 2000) (1 / 4)) hν (maxIndex x)
  rw [RandSeqPolicy.errorProb_def, hout, noisyMaxNaiveEmptyPolicy_strategy]
  have herr_eq :
      1 - ∑ v : Fin 9 → Bool, prodBernoulliWeight (fun i ↦ (q i : ℝ)) v *
            (noisyMaxNaiveEmptySample hn (1 / 2000) (1 / 4) v).outputProb
              (maxQueryEnv (1 / 4) x) (maxIndex x) =
        ∑ v : Fin 9 → Bool, prodBernoulliWeight (fun i ↦ (q i : ℝ)) v *
          (1 - (noisyMaxNaiveEmptySample hn (1 / 2000) (1 / 4) v).outputProb
            (maxQueryEnv (1 / 4) x) (maxIndex x)) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_prodBernoulliWeight_eq_one]
  rw [herr_eq]
  let v₀ : Fin 9 → Bool := fun _ ↦ false
  have hsingle :
      prodBernoulliWeight (fun i ↦ (q i : ℝ)) v₀ *
          (1 - (noisyMaxNaiveEmptySample hn (1 / 2000) (1 / 4) v₀).outputProb
            (maxQueryEnv (1 / 4) x) (maxIndex x)) ≤
        ∑ v : Fin 9 → Bool, prodBernoulliWeight (fun i ↦ (q i : ℝ)) v *
          (1 - (noisyMaxNaiveEmptySample hn (1 / 2000) (1 / 4) v).outputProb
            (maxQueryEnv (1 / 4) x) (maxIndex x)) :=
    Finset.single_le_sum
      (fun v _ ↦ mul_nonneg (prodBernoulliWeight_nonneg (fun i ↦ (q i).property) v)
        (sub_nonneg.mpr (SeqStrategy.outputProb_le_one _ hν _))) (Finset.mem_univ v₀)
  have hne : (⟨0, by decide⟩ : Fin 9) ≠ maxIndex x := by
    rw [maxIndex_eq_lastIndex_of_strictMono (strictMono_maxBaseSeq 9), ne_eq, Fin.ext_iff,
      val_lastIndex]; decide
  have hout0 : (noisyMaxNaiveEmptySample hn (1 / 2000) (1 / 4) v₀).outputProb
      (maxQueryEnv (1 / 4) x) (maxIndex x) = 0 := by
    rw [noisyMaxNaiveEmptySample_of_empty hn _ _ (by simp [maxActiveIndices_def, v₀]),
      SeqStrategy.outputProb_pure]
    simp only [ite_eq_right_iff, one_ne_zero]; exact fun h ↦ absurd h hne
  have hw_eq : prodBernoulliWeight (fun i ↦ (q i : ℝ)) v₀ = (1 - 1 / Real.log 9) ^ 9 := by
    rw [prodBernoulliWeight_def]
    simp [v₀, q, noisyMaxSampleUnit_coe, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hexp2 : Real.exp 2 < (9 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    linarith [mul_lt_mul exp_one_lt_three exp_one_lt_three.le (Real.exp_pos 1)
      (by norm_num : (0 : ℝ) ≤ 3)]
  have hlog9 : (2 : ℝ) < Real.log 9 := by
    rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) hexp2
  have hhalf_lt : (1 / 2 : ℝ) < 1 - 1 / Real.log 9 := by
    linarith [(one_div_lt_one_div (by linarith : 0 < Real.log 9) (by norm_num)).mpr hlog9]
  have hpow_lt : (1 / 2 : ℝ) ^ (9 : ℕ) < (1 - 1 / Real.log 9) ^ (9 : ℕ) :=
    pow_lt_pow_left₀ hhalf_lt (by norm_num) (by decide)
  rw [hout0, sub_zero, mul_one, hw_eq] at hsingle
  linarith [show 3 * (1 / 2000 : ℝ) < (1 / 2 : ℝ) ^ (9 : ℕ) by norm_num]

/-! ### Lemma 4.3: Worst-Case Error Bound of `noisyMaxPolicy` -/

private lemma noisyMaxGivenSample_successProb_isMaxIndex_ge {n : ℕ} (hn : 3 ≤ n)
    {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) (v : Fin n → Bool) :
    1 - 3 * δ ≤
      ∑ a ∈ maxIndices x, (noisyMaxGivenSample hn δ p v).outputProb (maxQueryEnv p x) a := by
  have hν : ∀ q, maxQueryEnv p x q ∈ Set.Icc 0 1 :=
    maxQueryEnv_mem_Icc_algo hp0.le (by linarith) x
  let S := maxActiveIndices v; let Sc := maxActiveIndices fun u ↦ !v u
  by_cases h0 : S.length = 0
  · rw [noisyMaxGivenSample_of_empty hn δ p h0]
    have h1 := tournamentMaxSeq_filter_prob_ge hδ0 hδ12 hp0 hp12 x
      (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) hn) id (maxIndices x) fun a _ hmax ↦
      mem_maxIndices_iff.mpr hmax
    linarith
  · have hpos : 1 ≤ S.length := Nat.pos_of_ne_zero h0
    let s₁ := tournamentMaxSeq δ p hpos fun j ↦ S[j]
    let s₂ : Fin n → SeqStrategy (Fin n × Fin n) (Fin Sc.length → Bool) := fun yHat ↦
      SeqStrategy.seqFinM Sc.length fun j ↦ noisyCompareSeq δ p yHat Sc[j]
    let s₃ : Fin n → (Fin Sc.length → Bool) → SeqStrategy (Fin n × Fin n) (Fin n) :=
      fun yHat acc ↦
        let Zlist : List (Fin n) :=
          yHat :: ((List.finRange Sc.length).filter fun j ↦ acc j).map fun j ↦ Sc[j]
        tournamentMaxSeq δ p (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ Zlist.length)
          fun k ↦ Zlist[k]
    have hns_eq : noisyMaxGivenSample hn δ p v =
        s₁.bind (fun yHat ↦ (s₂ yHat).bind (s₃ yHat)) := by
      rw [noisyMaxGivenSample_of_nonempty hn δ p hpos]
    rw [hns_eq]
    let goodY : Finset (Fin n) := Finset.univ.filter fun yHat ↦ yHat ∈ S ∧ ∀ i ∈ S, x i ≤ x yHat
    have hs₁_prob : 1 - δ ≤ ∑ yHat ∈ goodY, s₁.outputProb (maxQueryEnv p x) yHat := by
      refine tournamentMaxSeq_filter_prob_ge hδ0 hδ12 hp0 hp12 x hpos (fun j ↦ S[j]) goodY ?_
      rintro a ⟨m₀, rfl⟩ hmax
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.getElem_mem m₀.isLt, fun i hi ↦ ?_⟩
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hi; exact hmax ⟨m, hm⟩
    have hk_prob : ∀ yHat ∈ goodY,
        1 - 2 * δ ≤
          ∑ a ∈ maxIndices x, ((s₂ yHat).bind (s₃ yHat)).outputProb (maxQueryEnv p x) a := by
      intro yHat hyHat
      obtain ⟨_, hyHat_S, hyHat_max⟩ := Finset.mem_filter.mp hyHat
      have hs₂_fin : (s₂ yHat).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ :=
        (SeqStrategy.expectedTotalQueries_seqFinM_le Sc.length _ hν fun j ↦
          (noisyCompareSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x yHat Sc[j]).left).left
      by_cases hhasMax : ∃ u ∈ S, u ∈ maxIndices x
      · rcases hhasMax with ⟨u, huS, huMax⟩
        have hyMax : yHat ∈ maxIndices x := mem_maxIndices_of_le huMax (hyHat_max u huS)
        have hbind := max_bind_good_outputProb_ge (e₁ := δ) (e₂ := δ) (s₂ yHat) (s₃ yHat) hν
          Finset.univ (maxIndices x) hδ0.le hδ0.le
          (by rw [max_sum_outputProb_eq_one_fin (s₂ yHat) hν hs₂_fin]; linarith) <| by
            intro acc _; dsimp only [s₃]
            let Zlist : List (Fin n) :=
              yHat :: ((List.finRange Sc.length).filter fun j ↦ acc j).map fun j ↦ Sc[j]
            refine tournamentMaxSeq_filter_prob_ge hδ0 hδ12 hp0 hp12 x
              (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ Zlist.length)
              (fun k ↦ Zlist[k]) (maxIndices x) fun a _ hmax ↦
              mem_maxIndices_of_le hyMax (hmax ⟨0, Nat.succ_pos _⟩)
        linarith
      · obtain ⟨xStar, hxStar_max⟩ :=
          exists_mem_maxIndices (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) x
        have hxStar_false : v xStar = false := Bool.eq_false_iff.mpr fun hv ↦
          hhasMax ⟨xStar, (mem_maxActiveIndices_iff v xStar).mpr hv, hxStar_max⟩
        have hxStar_memSc : xStar ∈ Sc := by simp [Sc, mem_maxActiveIndices_iff, hxStar_false]
        obtain ⟨jStar, hjStar_lt, hjStar_eq⟩ := List.getElem_of_mem hxStar_memSc
        let j₀ : Fin Sc.length := ⟨jStar, hjStar_lt⟩
        have hlt : x yHat < x Sc[j₀] := by
          change x yHat < x Sc[jStar]; rw [hjStar_eq]
          refine lt_of_le_of_ne (apply_le_of_mem_maxIndices hxStar_max yHat) fun heq ↦
            hhasMax ⟨yHat, hyHat_S, mem_maxIndices_of_le hxStar_max heq.ge⟩
        let goodAcc : Finset (Fin Sc.length → Bool) := Finset.univ.filter fun acc ↦ acc j₀ = true
        have hbind := max_bind_good_outputProb_ge (e₁ := δ) (e₂ := δ) (s₂ yHat) (s₃ yHat) hν
          goodAcc (maxIndices x) hδ0.le hδ0.le ?_ ?_
        · linarith
        · rw [max_seqFinM_single_coord_prob_sum _ hν
            (fun j ↦ (noisyCompareSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x yHat Sc[j]).left)
            j₀ true]
          have herr := noisyCompareSeq_errorProb_eq hδ0 hδ12 hp0 hp12 x yHat Sc[j₀]
          obtain ⟨_, hbd, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
          rw [decide_eq_true hlt, SeqStrategy.errorProb_def] at herr; linarith
        · intro acc hacc; dsimp only [s₃]
          let Zlist : List (Fin n) :=
            yHat :: ((List.finRange Sc.length).filter fun j ↦ acc j).map fun j ↦ Sc[j]
          have hmem_Z : xStar ∈ Zlist := List.mem_cons_of_mem yHat
            (List.mem_map.mpr ⟨j₀, by simp [(Finset.mem_filter.mp hacc).right], hjStar_eq⟩)
          obtain ⟨kStar, hkStar_lt, hkStar_eq⟩ := List.getElem_of_mem hmem_Z
          refine tournamentMaxSeq_filter_prob_ge hδ0 hδ12 hp0 hp12 x
            (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ Zlist.length)
            (fun k ↦ Zlist[k]) (maxIndices x) fun a _ hmax ↦ ?_
          have hk_le : x Zlist[kStar] ≤ x a := hmax ⟨kStar, hkStar_lt⟩
          rw [hkStar_eq] at hk_le; exact mem_maxIndices_of_le hxStar_max hk_le
    have hcomb := max_bind_good_outputProb_ge (e₁ := δ) (e₂ := 2 * δ) s₁
      (fun yHat ↦ (s₂ yHat).bind (s₃ yHat)) hν goodY (maxIndices x) hδ0.le (by linarith)
      hs₁_prob hk_prob
    linarith

/-- **Lemma 4.3 without injectivity**: for all $n \ge 3$,
$\delta, p \in (0, 1/2)$, and ANY input $x : \mathrm{Fin}\ n \to \mathbb{R}$, `noisyMaxPolicy`
returns an index attaining the maximum of $x$ with probability at least $1 - 3\delta$. -/
theorem noisyMaxPolicy_successProb_isMaxIndex_ge {n : ℕ} (hn : 3 ≤ n) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → ℝ) :
    1 - 3 * δ ≤
      ∑ a ∈ maxIndices x, (noisyMaxPolicy n hn δ p).outputProb (maxQueryEnv p x) a := by
  have hν : ∀ q, maxQueryEnv p x q ∈ Set.Icc 0 1 :=
    maxQueryEnv_mem_Icc_algo hp0.le (by linarith) x
  let q : Fin n → unitInterval := fun _ ↦ noisyMaxSampleUnit n hn
  simp_rw [randSeqPolicy_prodBernoulli_outputProb (noisyMaxPolicy n hn δ p) q
    (noisyMaxPolicy_μ n hn δ p) hν]
  rw [Finset.sum_comm]
  calc 1 - 3 * δ
    _ = (∑ v : Fin n → Bool, prodBernoulliWeight (fun i ↦ (q i : ℝ)) v) * (1 - 3 * δ) := by
        rw [sum_prodBernoulliWeight_eq_one, one_mul]
    _ = ∑ v : Fin n → Bool, prodBernoulliWeight (fun i ↦ (q i : ℝ)) v * (1 - 3 * δ) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ v : Fin n → Bool, prodBernoulliWeight (fun i ↦ (q i : ℝ)) v *
          ∑ a ∈ maxIndices x, (noisyMaxGivenSample hn δ p v).outputProb (maxQueryEnv p x) a :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
          (noisyMaxGivenSample_successProb_isMaxIndex_ge hn hδ0 hδ12 hp0 hp12 x v)
          (prodBernoulliWeight_nonneg (fun i ↦ (q i).property) v)
    _ = ∑ v : Fin n → Bool, ∑ a ∈ maxIndices x, prodBernoulliWeight (fun i ↦ (q i : ℝ)) v *
          ((noisyMaxPolicy n hn δ p).strategy v).outputProb (maxQueryEnv p x) a :=
        Finset.sum_congr rfl fun v _ ↦ by rw [Finset.mul_sum, noisyMaxPolicy_strategy]

/-- **Lemma 4.3** for inputs having a unique strict maximum. -/
theorem noisyMaxPolicy_errorProb_le_of_strictMaxIndex {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {δ p : ℝ} (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → ℝ} (hstrict : StrictMaxIndex x (maxIndex x)) :
    (noisyMaxPolicy n hn δ p).errorProb (maxQueryEnv p x) (maxIndex x) ≤ 3 * δ :=
  (noisyMaxPolicy n hn δ p).errorProb_le_of_strictMaxIndex_of_sum_maxIndices_ge hstrict
    (noisyMaxPolicy_successProb_isMaxIndex_ge hn hδ0 hδ12 hp0 hp12 x)

/-- **Lemma 4.3** for injective inputs `x : Fin n → ℝ`. -/
theorem noisyMaxPolicy_errorProb_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → ℝ} (hinj : Function.Injective x) :
    (noisyMaxPolicy n hn δ p).errorProb (maxQueryEnv p x) (maxIndex x) ≤ 3 * δ :=
  noisyMaxPolicy_errorProb_le_of_strictMaxIndex hn hδ0 hδ12 hp0 hp12
    (strictMaxIndex_maxIndex_of_injective hinj)

/-! ### Lemma 4.4: Finite-Sample Expected Query Complexity of `noisyMaxPolicy` -/

private lemma exists_topK_subset {n : ℕ} (x : Fin n → ℝ) :
    ∀ m : ℕ, m ≤ n → ∃ T : Finset (Fin n), T.card = m ∧ ∀ u ∈ T, ∀ w ∉ T, x w ≤ x u
  | 0, _ => ⟨∅, Finset.card_empty, fun _ hu ↦ by simp at hu⟩
  | m + 1, hm => by
    obtain ⟨S, hcard, hmax⟩ := exists_topK_subset x m (by omega)
    have hs_ne : (Finset.univ \ S).Nonempty := by
      rw [Finset.sdiff_nonempty]; intro hsub
      have hle := Finset.card_le_card hsub; rw [Finset.card_univ, Fintype.card_fin, hcard] at hle
      omega
    obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := Finset.exists_max_image (Finset.univ \ S) x hs_ne
    have hu₀_notS : u₀ ∉ S := (Finset.mem_sdiff.mp hu₀_mem).right
    refine ⟨insert u₀ S, by rw [Finset.card_insert_of_notMem hu₀_notS, hcard], fun u hu w hw ↦ ?_⟩
    have hw_notS : w ∉ S := fun h ↦ hw (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact hu₀_max w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notS⟩)
    · exact hmax u huS w hw_notS

private def maxZList {n : ℕ} (Sc : List (Fin n)) (yHat : Fin n) (acc : Fin Sc.length → Bool) :
    List (Fin n) :=
  yHat :: ((List.finRange Sc.length).filter fun j ↦ acc j).map fun j ↦ Sc[j]

private lemma maxZList_length_le {n : ℕ} (v : Fin n → Bool) (yHat : Fin n)
    (acc : Fin (maxActiveIndices fun u ↦ !v u).length → Bool)
    (hpos : 1 ≤ (maxActiveIndices v).length) :
    (maxZList (maxActiveIndices fun u ↦ !v u) yHat acc).length ≤ n := by
  let S := maxActiveIndices v; let Sc := maxActiveIndices fun u ↦ !v u
  have hadd := maxActiveIndices_add_compl_length v
  have hfilt := List.length_filter_le (fun j ↦ acc j) (List.finRange Sc.length)
  rw [List.length_finRange] at hfilt
  change (yHat :: ((List.finRange Sc.length).filter fun j ↦ acc j).map fun j ↦ Sc[j]).length ≤ n
  simp only [List.length_cons, List.length_map]; dsimp only [S, Sc] at *; omega

private lemma noisyMaxGivenSample_nonempty_expand {n : ℕ} (hn : 3 ≤ n) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) (v : Fin n → Bool) (hpos : 1 ≤ (maxActiveIndices v).length) :
    let S := maxActiveIndices v; let Sc := maxActiveIndices fun u ↦ !v u
    let s₁ := tournamentMaxSeq δ p hpos fun j ↦ S[j]
    let s₂ : Fin n → SeqStrategy (Fin n × Fin n) (Fin Sc.length → Bool) := fun yHat ↦
      SeqStrategy.seqFinM Sc.length fun j ↦ noisyCompareSeq δ p yHat Sc[j]
    let s₃ : Fin n → (Fin Sc.length → Bool) → SeqStrategy (Fin n × Fin n) (Fin n) :=
      fun yHat acc ↦ tournamentMaxSeq δ p
        (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ (maxZList Sc yHat acc).length)
        fun k ↦ (maxZList Sc yHat acc)[k]
    (noisyMaxGivenSample hn δ p v).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
    (noisyMaxGivenSample hn δ p v).expectedTotalQueries (maxQueryEnv p x) =
      ∑ yHat : Fin n, s₁.outputProb (maxQueryEnv p x) yHat *
        ∑ acc : Fin Sc.length → Bool, (s₂ yHat).outputProb (maxQueryEnv p x) acc *
          (s₁.expectedTotalQueries (maxQueryEnv p x) +
            (s₂ yHat).expectedTotalQueries (maxQueryEnv p x) +
            (s₃ yHat acc).expectedTotalQueries (maxQueryEnv p x)) ∧
    (∑ yHat : Fin n, s₁.outputProb (maxQueryEnv p x) yHat = 1) ∧
    (∀ yHat : Fin n, ∑ acc : Fin Sc.length → Bool, (s₂ yHat).outputProb (maxQueryEnv p x) acc = 1) ∧
    (∀ yHat : Fin n, ∀ acc : Fin Sc.length → Bool,
      s₁.expectedTotalQueries (maxQueryEnv p x) +
        (s₂ yHat).expectedTotalQueries (maxQueryEnv p x) +
        (s₃ yHat acc).expectedTotalQueries (maxQueryEnv p x) ≤
        noisyMaxConditionalQueries n S.length (maxZList Sc yHat acc).length δ p) := by
  have hν : ∀ q, maxQueryEnv p x q ∈ Set.Icc 0 1 :=
    maxQueryEnv_mem_Icc_algo hp0.le (by linarith) x
  let S := maxActiveIndices v; let Sc := maxActiveIndices fun u ↦ !v u
  let s₁ := tournamentMaxSeq δ p hpos fun j ↦ S[j]
  let s₂ : Fin n → SeqStrategy (Fin n × Fin n) (Fin Sc.length → Bool) := fun yHat ↦
    SeqStrategy.seqFinM Sc.length fun j ↦ noisyCompareSeq δ p yHat Sc[j]
  let s₃ : Fin n → (Fin Sc.length → Bool) → SeqStrategy (Fin n × Fin n) (Fin n) :=
    fun yHat acc ↦ tournamentMaxSeq δ p
      (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ (maxZList Sc yHat acc).length)
      fun k ↦ (maxZList Sc yHat acc)[k]
  have hns_eq : noisyMaxGivenSample hn δ p v =
      s₁.bind (fun yHat ↦ (s₂ yHat).bind (s₃ yHat)) := by
    rw [noisyMaxGivenSample_of_nonempty hn δ p hpos]; rfl
  have hs₁_fin : s₁.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ :=
    tournamentMaxSeq_ennrealExpectedTotalQueries_ne_top hδ0 hδ12 hp0 hp12 x hpos _
  have hs₂_fin : ∀ yHat : Fin n, (s₂ yHat).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ :=
    fun yHat ↦ (SeqStrategy.expectedTotalQueries_seqFinM_le Sc.length _ hν fun j ↦
      (noisyCompareSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x yHat Sc[j]).left).left
  have hs₃_fin : ∀ yHat acc, (s₃ yHat acc).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ :=
    fun yHat acc ↦ tournamentMaxSeq_ennrealExpectedTotalQueries_ne_top hδ0 hδ12 hp0 hp12 x _ _
  have hs₂₃ := fun yHat ↦ SeqStrategy.expectedTotalQueries_bind (s₂ yHat) (s₃ yHat) hν
    (hs₂_fin yHat) (hs₃_fin yHat)
  obtain ⟨htot_fin, htot_eq⟩ := SeqStrategy.expectedTotalQueries_bind s₁
    (fun yHat ↦ (s₂ yHat).bind (s₃ yHat)) hν hs₁_fin (fun yHat ↦ (hs₂₃ yHat).left)
  have hsum1 := max_sum_outputProb_eq_one_fin s₁ hν hs₁_fin
  have hsum2 : ∀ yHat, ∑ acc, (s₂ yHat).outputProb (maxQueryEnv p x) acc = 1 := fun yHat ↦
    max_sum_outputProb_eq_one_fin (s₂ yHat) hν (hs₂_fin yHat)
  have hSc_eq : Sc.length = n - S.length := by
    have := maxActiveIndices_add_compl_length v; dsimp only [S, Sc] at *; omega
  have hs₁_le := tournamentMaxSeq_expectedTotalQueries_le hδ0 hδ12 hp0 hp12 x hpos fun j ↦ S[j]
  have hs₂_le : ∀ yHat, (s₂ yHat).expectedTotalQueries (maxQueryEnv p x) ≤
      ((n - S.length : ℕ) : ℝ) * checkBitExpectedQueries δ p := fun yHat ↦ by
    refine (SeqStrategy.expectedTotalQueries_seqFinM_le Sc.length _ hν fun j ↦
      (noisyCompareSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x yHat Sc[j]).left).right.trans_eq
        ?_
    have hitem : ∀ j : Fin Sc.length,
        (noisyCompareSeq δ p yHat Sc[j]).expectedTotalQueries (maxQueryEnv p x) =
          checkBitExpectedQueries δ p := fun j ↦
      (noisyCompareSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x yHat Sc[j]).right
    simp_rw [hitem, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hSc_eq]
  refine ⟨by rw [hns_eq]; exact htot_fin, ?_, hsum1, hsum2, fun yHat acc ↦ ?_⟩
  · rw [hns_eq, htot_eq]
    calc s₁.expectedTotalQueries (maxQueryEnv p x) + ∑ yHat : Fin n,
          s₁.outputProb (maxQueryEnv p x) yHat *
            ((s₂ yHat).bind (s₃ yHat)).expectedTotalQueries (maxQueryEnv p x)
      _ = ∑ yHat : Fin n, s₁.outputProb (maxQueryEnv p x) yHat *
            (s₁.expectedTotalQueries (maxQueryEnv p x) +
              ((s₂ yHat).bind (s₃ yHat)).expectedTotalQueries (maxQueryEnv p x)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
      _ = _ := Finset.sum_congr rfl fun yHat _ ↦ by
          have h2 := hsum2 yHat; dsimp only [s₂, Sc] at h2
          rw [(hs₂₃ yHat).right]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          rw [h2, one_mul, one_mul]; dsimp only [s₁, s₂, s₃, S, Sc]; ring
  · have hq3 : (s₃ yHat acc).expectedTotalQueries (maxQueryEnv p x) ≤
        tournamentMaxExpectedQueries (maxZList Sc yHat acc).length δ p :=
      tournamentMaxSeq_expectedTotalQueries_le hδ0 hδ12 hp0 hp12 x
        (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ (maxZList Sc yHat acc).length)
        fun k ↦ (maxZList Sc yHat acc)[k]
    rw [noisyMaxConditionalQueries_def]; linarith [hs₂_le yHat]

private lemma noisyMaxConditionalQueries_le_sharp (n s t : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {A B : ℝ} (hs : (s : ℝ) ≤ A) (ht : (t : ℝ) ≤ B) :
    noisyMaxConditionalQueries n s t δ p ≤
      (n : ℝ) * checkBitExpectedQueries δ p +
        tournamentConst * ((A + B) / (1 - Real.binEntropy p) +
          (A + B) * Real.log (1 / δ) / bscKL p) := by
  obtain ⟨_, _, _, hs'⟩ := tournamentMax_error_and_queries_bounds s hδ0 hδ12 hp0 hp12
  obtain ⟨_, _, _, ht'⟩ := tournamentMax_error_and_queries_bounds t hδ0 hδ12 hp0 hp12
  obtain ⟨_, _, hcb, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  have hns : ((n - s : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n s
  have hmid := mul_le_mul_of_nonneg_right hns hcb
  have hent := one_sub_binEntropy_pos p; have hkl := bscKL_pos hp0 hp12
  have hlog := Real.log_pos ((one_lt_div hδ0).mpr (by linarith : δ < 1))
  have hC := tournamentConst_pos; have hst : (s : ℝ) + (t : ℝ) ≤ A + B := add_le_add hs ht
  have htour :
      tournamentConst * ((s : ℝ) / (1 - Real.binEntropy p) +
          (s : ℝ) * Real.log (1 / δ) / bscKL p) +
        tournamentConst * ((t : ℝ) / (1 - Real.binEntropy p) +
          (t : ℝ) * Real.log (1 / δ) / bscKL p) ≤
      tournamentConst * ((A + B) / (1 - Real.binEntropy p) +
        (A + B) * Real.log (1 / δ) / bscKL p) := by
    calc _ = tournamentConst * (((s : ℝ) + (t : ℝ)) / (1 - Real.binEntropy p) +
            ((s : ℝ) + (t : ℝ)) * Real.log (1 / δ) / bscKL p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
          (div_le_div_of_nonneg_right hst hent.le)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst hlog.le) hkl.le)) hC.le
  rw [noisyMaxConditionalQueries_def]; linarith

private lemma noisyMaxGivenSample_queries_fin_and_le {n : ℕ} (hn : 3 ≤ n) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → ℝ) (v : Fin n → Bool) :
    (noisyMaxGivenSample hn δ p v).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
    (noisyMaxGivenSample hn δ p v).expectedTotalQueries (maxQueryEnv p x) ≤
      (n : ℝ) * checkBitExpectedQueries δ p +
        2 * tournamentConst *
          ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p) := by
  let S := maxActiveIndices v; let Sc := maxActiveIndices fun u ↦ !v u
  by_cases h0 : S.length = 0
  · rw [noisyMaxGivenSample_of_empty hn δ p h0]
    refine ⟨tournamentMaxSeq_ennrealExpectedTotalQueries_ne_top hδ0 hδ12 hp0 hp12 x _ id, ?_⟩
    have hq := tournamentMaxSeq_expectedTotalQueries_le hδ0 hδ12 hp0 hp12 x
      (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) hn) id
    obtain ⟨_, _, ht_qnn, ht_qle⟩ := tournamentMax_error_and_queries_bounds n hδ0 hδ12 hp0 hp12
    obtain ⟨_, _, hcb_qnn, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
    have hns : 0 ≤ (n : ℝ) * checkBitExpectedQueries δ p :=
      mul_nonneg (Nat.cast_nonneg _) hcb_qnn
    have htc : 0 ≤ tournamentConst *
        ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p) :=
      ht_qnn.trans ht_qle
    linarith
  · have hpos : 1 ≤ S.length := Nat.pos_of_ne_zero h0
    obtain ⟨hfin, hexp, hsum1, hsum2, hcond_pt⟩ :=
      noisyMaxGivenSample_nonempty_expand hn hδ0 hδ12 hp0 hp12 x v hpos
    refine ⟨hfin, hexp.le.trans ?_⟩
    let B : ℝ := (n : ℝ) * checkBitExpectedQueries δ p + 2 * tournamentConst *
      ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p)
    calc _ ≤ ∑ yHat : Fin n,
            (tournamentMaxSeq δ p hpos fun j ↦ S[j]).outputProb (maxQueryEnv p x) yHat *
            ∑ acc : Fin Sc.length → Bool,
              (SeqStrategy.seqFinM Sc.length fun j ↦ noisyCompareSeq δ p yHat Sc[j]).outputProb
                (maxQueryEnv p x) acc * B := by
          refine Finset.sum_le_sum fun yHat _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun acc _ ↦ mul_le_mul_of_nonneg_left ?_
              (SeqStrategy.outputProb_nonneg _ _ _)) (SeqStrategy.outputProb_nonneg _ _ _)
          exact (hcond_pt yHat acc).trans ((noisyMaxConditionalQueries_le_sharp (A := n) (B := n)
            n S.length (maxZList Sc yHat acc).length hδ0 hδ12 hp0 hp12
            (by exact_mod_cast maxActiveIndices_length_le v)
            (by exact_mod_cast maxZList_length_le v yHat acc hpos)).trans_eq
              (by dsimp only [B]; ring))
      _ = B := by
          dsimp only [S, Sc]; simp_rw [← Finset.sum_mul, hsum2, one_mul]
          rw [← Finset.sum_mul, hsum1, one_mul]

private lemma prodBernoulli_marginal_eq {m : ℕ} (p₁ p₂ : Fin m → ℝ) (K : Finset (Fin m))
    (hp : ∀ j ∈ K, p₁ j = p₂ j) (f : (Fin m → Bool) → ℝ)
    (hf : ∀ acc : Fin m → Bool, f acc = f (fun j ↦ if j ∈ K then acc j else false)) :
    (∑ acc : Fin m → Bool, prodBernoulliWeight p₁ acc * f acc) =
      ∑ acc : Fin m → Bool, prodBernoulliWeight p₂ acc * f acc := by
  let proj : (Fin m → Bool) → (Fin m → Bool) := fun acc j ↦ if j ∈ K then acc j else false
  have hfib : ∀ p : Fin m → ℝ, (∑ acc, prodBernoulliWeight p acc * f acc) =
      ∑ y ∈ Finset.univ.image proj,
        (∑ acc ∈ Finset.univ.filter fun acc ↦ proj acc = y, prodBernoulliWeight p acc) * f y :=
    fun p ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ.image proj)
        fun acc _ ↦ Finset.mem_image_of_mem proj (Finset.mem_univ acc)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun acc hacc ↦ ?_
      rw [hf acc, show (fun j ↦ if j ∈ K then acc j else false) = proj acc from rfl,
        (Finset.mem_filter.mp hacc).right]
  have hslice : ∀ (p : Fin m → ℝ) (acc₀ : Fin m → Bool),
      (∑ acc ∈ Finset.univ.filter fun acc ↦ proj acc = proj acc₀, prodBernoulliWeight p acc) =
        ∏ j : Fin m, if j ∈ K then (if acc₀ j then p j else 1 - p j) else 1 := fun p acc₀ ↦ by
    let g : Fin m → Bool → ℝ := fun j b ↦
      if j ∈ K then (if b = acc₀ j then (if b then p j else 1 - p j) else 0)
      else (if b then p j else 1 - p j)
    have hterm : ∀ acc, (if proj acc = proj acc₀ then prodBernoulliWeight p acc else 0) =
        ∏ j : Fin m, g j (acc j) := fun acc ↦ by
      split_ifs with hacc
      · rw [prodBernoulliWeight_def]; refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [g]; by_cases hj : j ∈ K
        · have hyj : acc j = acc₀ j := by simpa [proj, hj] using congrFun hacc j
          simp [hj, hyj]
        · simp [hj]
      · symm; have hne : ∃ j ∈ K, acc j ≠ acc₀ j := by
          by_contra hnot; push Not at hnot; apply hacc; ext j
          by_cases hj : j ∈ K
          · simp only [proj, hj, ↓reduceIte]; exact hnot j hj
          · simp only [proj, hj, ↓reduceIte]
        rcases hne with ⟨j, hjK, hjne⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hjK, hjne])
    rw [Finset.sum_filter]; simp_rw [hterm, ← Fintype.prod_sum g]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_bool]; dsimp only [g]
    by_cases hj : j ∈ K
    · cases acc₀ j <;> simp [hj]
    · simp [hj]
  rw [hfib p₁, hfib p₂]; refine Finset.sum_congr rfl fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨acc₀, _, rfl⟩
  rw [hslice p₁ acc₀, hslice p₂ acc₀]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ K <;> simp [hj, hp]

private lemma prodBernoulli_pad_le {m n : ℕ} (hm : m ≤ n) (δ : unitInterval) (C : ℝ) :
    (∑ acc : Fin m → Bool, prodBernoulliWeight (fun _ ↦ (δ : ℝ)) acc *
        if C ≤ (boolCountTrue acc : ℝ) then (1 : ℝ) else 0) ≤
      Bin(n, δ).real {k : ℕ | C ≤ (k : ℝ)} := by
  let q_pad : Fin n → ℝ := fun i ↦ if i.val < m then (δ : ℝ) else 0
  let restrict : (Fin n → Bool) → (Fin m → Bool) := fun w j ↦ w (Fin.castLE hm j)
  let extend : (Fin m → Bool) → (Fin n → Bool) := fun acc i ↦
    if hi : i.val < m then acc ⟨i.val, hi⟩ else false
  let T : Finset (Fin n → Bool) :=
    Finset.univ.filter fun w ↦ ∀ i : Fin n, ¬ i.val < m → w i = false
  have hsum_T : (∑ acc : Fin m → Bool, prodBernoulliWeight (fun _ ↦ (δ : ℝ)) acc *
        if C ≤ (boolCountTrue acc : ℝ) then (1 : ℝ) else 0) =
      ∑ w : Fin n → Bool, prodBernoulliWeight q_pad w *
        if C ≤ (boolCountTrue (restrict w) : ℝ) then (1 : ℝ) else 0 := by
    have hsplit : (∑ w : Fin n → Bool, prodBernoulliWeight q_pad w *
          if C ≤ (boolCountTrue (restrict w) : ℝ) then (1 : ℝ) else 0) =
        ∑ w ∈ T, prodBernoulliWeight q_pad w *
          if C ≤ (boolCountTrue (restrict w) : ℝ) then (1 : ℝ) else 0 := by
      symm; refine Finset.sum_subset (Finset.subset_univ T) fun w _ hw ↦ ?_
      rw [Finset.mem_filter] at hw; push Not at hw
      rcases hw (Finset.mem_univ w) with ⟨i, hi_ge, hwi⟩
      rw [prodBernoulliWeight_def, Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [q_pad, hi_ge, Bool.eq_true_of_not_eq_false hwi]), zero_mul]
    rw [hsplit]; refine Finset.sum_bij (fun acc _ ↦ extend acc) ?_ ?_ ?_ ?_
    · exact fun acc _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [extend, hi]⟩
    · intro acc₁ _ acc₂ _ heq; ext j
      simpa [extend, j.isLt] using congrFun heq (Fin.castLE hm j)
    · intro w hw; rw [Finset.mem_filter] at hw
      refine ⟨restrict w, Finset.mem_univ _, funext fun i ↦ ?_⟩
      by_cases hi : i.val < m
      · simp [extend, restrict, hi]
      · simp [extend, hi, hw.right i hi]
    · intro acc _
      have hres : restrict (extend acc) = acc := funext fun j ↦ by simp [restrict, extend, j.isLt]
      have hw : prodBernoulliWeight q_pad (extend acc) =
          prodBernoulliWeight (fun _ ↦ (δ : ℝ)) acc := by
        rw [prodBernoulliWeight_def, prodBernoulliWeight_def,
          ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
            (p := fun i : Fin n ↦ i.val < m)]
        have htail : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < m),
            if extend acc i then q_pad i else 1 - q_pad i) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [extend, q_pad, (Finset.mem_filter.mp hi).right]
        rw [htail, mul_one]; symm
        refine Finset.prod_bij (fun j _ ↦ Fin.castLE hm j)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.castLE_inj.mp h)
          (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).right⟩, Finset.mem_univ _, rfl⟩)
          fun j _ ↦ by simp [extend, q_pad, j.isLt]
      rw [hres, hw]
  have hcnt_mono : ∀ w₁ w₂ : Fin n → Bool, w₁ ≤ w₂ →
      boolCountTrue (restrict w₁) ≤ boolCountTrue (restrict w₂) := fun w₁ w₂ hle ↦ by
    rw [boolCountTrue_def, boolCountTrue_def]
    exact Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Bool.eq_true_of_true_le (hj ▸ hle (Fin.castLE hm j))
  have hpad_mono := prodBernoulli_expectation_mono (p := q_pad) (q := fun _ ↦ (δ : ℝ))
    (fun i ↦ by dsimp only [q_pad]; split_ifs <;> [exact unitInterval.nonneg δ; exact le_rfl])
    (fun i ↦ by dsimp only [q_pad]; split_ifs <;> [exact le_rfl; exact unitInterval.nonneg δ])
    (fun _ ↦ unitInterval.le_one δ)
    (fun w₁ w₂ hle ↦ ite_indicator_mono (C := C) (hcnt_mono w₁ w₂ hle))
  have hcnt_le : ∀ w : Fin n → Bool, boolCountTrue (restrict w) ≤ boolCountTrue w := fun w ↦ by
    rw [boolCountTrue_def, boolCountTrue_def]
    exact Finset.card_le_card_of_injOn (fun j ↦ Fin.castLE hm j)
      (fun j hj ↦ by simpa using hj) (fun _ _ _ _ h ↦ Fin.castLE_inj.mp h)
  have hpt_le : (∑ w : Fin n → Bool, prodBernoulliWeight (fun _ ↦ (δ : ℝ)) w *
        if C ≤ (boolCountTrue (restrict w) : ℝ) then (1 : ℝ) else 0) ≤
      ∑ w : Fin n → Bool, prodBernoulliWeight (fun _ ↦ (δ : ℝ)) w *
        if C ≤ (boolCountTrue w : ℝ) then (1 : ℝ) else 0 :=
    Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (ite_indicator_mono (C := C) (hcnt_le w))
      (prodBernoulliWeight_nonneg (fun _ ↦ δ.property) w)
  rw [hsum_T]; refine (hpad_mono.trans hpt_le).trans_eq ?_
  rw [← prodBernoulli_countTrue_eq_binomial n δ {k : ℕ | C ≤ (k : ℝ)}]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [Set.mem_ofPred_eq]

private lemma noisyMax_stage3_tail_prob_le {n : ℕ} (hn : 3 ≤ n) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hδ_add : δ + (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → ℝ) (v : Fin n → Bool)
    (topK : Finset (Fin n)) (htop_card : topK.card = ⌈Real.sqrt n⌉₊)
    (htop_max : ∀ u ∈ topK, ∀ w ∉ topK, x w ≤ x u)
    {u₀ : Fin n} (hu₀_top : u₀ ∈ topK) (hu₀_v : v u₀ = true)
    {yHat : Fin n} (_hyHat_S : yHat ∈ maxActiveIndices v)
    (hyHat_max : ∀ i ∈ maxActiveIndices v, x i ≤ x yHat) :
    (∑ acc : Fin (maxActiveIndices fun u ↦ !v u).length → Bool,
      if noisyMaxEventBCutoff n δ < ((maxZList (maxActiveIndices fun u ↦ !v u) yHat acc).length : ℝ)
      then (SeqStrategy.seqFinM (maxActiveIndices fun u ↦ !v u).length
          fun j ↦ noisyCompareSeq δ p yHat
            (maxActiveIndices fun u ↦ !v u)[j]).outputProb (maxQueryEnv p x) acc
      else 0) ≤ Real.exp (-Real.sqrt n / 3) := by
  have hν : ∀ q, maxQueryEnv p x q ∈ Set.Icc 0 1 := maxQueryEnv_mem_Icc_algo hp0.le (by linarith) x
  let Sc := maxActiveIndices fun u ↦ !v u
  let s₂ := SeqStrategy.seqFinM Sc.length fun j ↦ noisyCompareSeq δ p yHat Sc[j]
  let q_sc : Fin Sc.length → ℝ := fun j ↦
    (noisyCompareSeq δ p yHat Sc[j]).outputProb (maxQueryEnv p x) true
  have hs₂_eq : ∀ acc : Fin Sc.length → Bool,
      s₂.outputProb (maxQueryEnv p x) acc = prodBernoulliWeight q_sc acc := fun acc ↦ by
    rw [SeqStrategy.outputProb_seqFinM _ _ hν, prodBernoulliWeight_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hsum := max_sum_bool_outputProb_eq_one (noisyCompareSeq δ p yHat Sc[j]) hν
      (noisyCompareSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x yHat Sc[j]).left
    cases acc j
    · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [q_sc]; linarith
    · simp only [↓reduceIte]; rfl
  let Jplus : Finset (Fin Sc.length) := Finset.univ.filter fun j ↦ x yHat < x Sc[j]
  have hJplus_card : (Jplus.card : ℝ) ≤ Real.sqrt n := by
    have hsub_card : Jplus.card ≤ (topK.erase u₀).card := by
      refine Finset.card_le_card_of_injOn (fun j ↦ Sc[j]) (fun j hj ↦ ?_)
        fun _ _ _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff (maxActiveIndices_nodup _)).mp h)
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      have hfalse : v Sc[j] = false := by
        simpa using (mem_maxActiveIndices_iff (fun u ↦ !v u) Sc[j]).mp (List.getElem_mem j.isLt)
      have hne_u0 : Sc[j] ≠ u₀ := fun heq ↦ by rw [heq, hu₀_v] at hfalse; cases hfalse
      have htop_mem : Sc[j] ∈ topK := by
        by_contra hnot
        have h1 := htop_max u₀ hu₀_top Sc[j] hnot
        have h2 := hyHat_max u₀ ((mem_maxActiveIndices_iff v u₀).mpr hu₀_v); linarith [hj.right]
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne_u0, htop_mem⟩)
    rw [Finset.card_erase_of_mem hu₀_top, htop_card] at hsub_card
    have hceil_sub : ((⌈Real.sqrt n⌉₊ - 1 : ℕ) : ℝ) ≤ Real.sqrt n := by
      by_cases h0 : ⌈Real.sqrt n⌉₊ = 0
      · simp [h0, Real.sqrt_nonneg]
      · exact (Nat.lt_ceil.mp (by omega : ⌈Real.sqrt n⌉₊ - 1 < ⌈Real.sqrt n⌉₊)).le
    exact (Nat.cast_le.mpr hsub_card).trans hceil_sub
  let C : ℝ := δ * (n : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) - 1
  let f : (Fin Sc.length → Bool) → ℝ := fun acc ↦
    if C ≤ ((Jplusᶜ.filter fun j ↦ acc j = true).card : ℝ) then 1 else 0
  have hpt_f : ∀ acc : Fin Sc.length → Bool,
      (if noisyMaxEventBCutoff n δ < ((maxZList Sc yHat acc).length : ℝ)
        then s₂.outputProb (maxQueryEnv p x) acc else 0) ≤
        prodBernoulliWeight q_sc acc * f acc := fun acc ↦ by
    rw [hs₂_eq acc]
    have hw_nn := prodBernoulliWeight_nonneg (p := q_sc)
      (fun j ↦ ⟨SeqStrategy.outputProb_nonneg _ _ _, SeqStrategy.outputProb_le_one _ hν _⟩) acc
    dsimp only [f]; split_ifs with hcut hC
    · exact (mul_one _).symm.le
    · exfalso; apply hC
      have hfilt_le : ((List.finRange Sc.length).filter fun j ↦ acc j).length ≤
          Jplus.card + (Jplusᶜ.filter fun j ↦ acc j = true).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange Sc.length).filter _)]
        refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hj
        by_cases hJ : j ∈ Jplus
        · exact Finset.mem_union_left _ hJ
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hJ, hj⟩)
      simp only [maxZList, List.length_cons, List.length_map] at hcut
      rw [noisyMaxEventBCutoff_def] at hcut
      have hcast : (((List.finRange Sc.length).filter fun j ↦ acc j).length : ℝ) ≤
          (Jplus.card : ℝ) + ((Jplusᶜ.filter fun j ↦ acc j = true).card : ℝ) := by
        exact_mod_cast hfilt_le
      push_cast at hcut; dsimp only [C]; linarith
    · exact mul_nonneg hw_nn zero_le_one
    · exact (mul_zero _).ge
  let p₂ : Fin Sc.length → ℝ := fun j ↦ if j ∈ Jplusᶜ then q_sc j else 0
  have hmarg : (∑ acc : Fin Sc.length → Bool, prodBernoulliWeight q_sc acc * f acc) =
      ∑ acc : Fin Sc.length → Bool, prodBernoulliWeight p₂ acc * f acc := by
    refine prodBernoulli_marginal_eq q_sc p₂ Jplusᶜ (fun j hj ↦ by dsimp only [p₂]; split_ifs; rfl)
      f fun acc ↦ ?_
    have hset : (Jplusᶜ.filter fun j ↦ acc j = true) =
        Jplusᶜ.filter fun j ↦ (if j ∈ Jplusᶜ then acc j else false) = true := by
      ext j; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hj, ha⟩ ↦ ⟨hj, by simpa [hj] using ha⟩,
        fun ⟨hj, ha⟩ ↦ ⟨hj, by simpa [hj] using ha⟩⟩
    dsimp only [f]; rw [hset]
  have hp₂_le : ∀ j : Fin Sc.length, p₂ j ≤ δ := fun j ↦ by
    dsimp only [p₂]; split_ifs with hj
    · have hj_not : ¬ x yHat < x Sc[j] := by simpa [Jplus] using Finset.mem_compl.mp hj
      have herr := noisyCompareSeq_errorProb_eq hδ0 hδ12 hp0 hp12 x yHat Sc[j]
      have hsum := max_sum_bool_outputProb_eq_one (noisyCompareSeq δ p yHat Sc[j]) hν
        (noisyCompareSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x yHat Sc[j]).left
      obtain ⟨_, hbd, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
      rw [decide_eq_false hj_not, SeqStrategy.errorProb_def] at herr; dsimp only [q_sc]; linarith
    · exact hδ0.le
  have hp₂_nn : ∀ j : Fin Sc.length, 0 ≤ p₂ j := fun j ↦ by
    dsimp only [p₂]; split_ifs <;> [exact SeqStrategy.outputProb_nonneg _ _ _; exact le_rfl]
  have hf_mono : Monotone f := fun acc₁ acc₂ hle ↦ ite_indicator_mono (C := C) <|
    Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.left, Bool.eq_true_of_true_le (hj.right ▸ hle j)⟩
  let δ_ui : unitInterval := ⟨δ, hδ0.le, by linarith⟩
  have hf_le_cnt : ∀ acc : Fin Sc.length → Bool,
      f acc ≤ if C ≤ (boolCountTrue acc : ℝ) then (1 : ℝ) else 0 := fun acc ↦
    ite_indicator_mono (C := C) <| by
      rw [boolCountTrue_def]; exact Finset.card_le_card fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.right
  calc (∑ acc : Fin Sc.length → Bool,
        if noisyMaxEventBCutoff n δ < ((maxZList Sc yHat acc).length : ℝ)
          then s₂.outputProb (maxQueryEnv p x) acc else 0)
    _ ≤ ∑ acc : Fin Sc.length → Bool, prodBernoulliWeight q_sc acc * f acc :=
        Finset.sum_le_sum fun acc _ ↦ hpt_f acc
    _ = ∑ acc : Fin Sc.length → Bool, prodBernoulliWeight p₂ acc * f acc := hmarg
    _ ≤ ∑ acc : Fin Sc.length → Bool, prodBernoulliWeight (fun _ ↦ (δ : ℝ)) acc * f acc :=
        prodBernoulli_expectation_mono hp₂_nn hp₂_le (fun _ ↦ by linarith) hf_mono
    _ ≤ ∑ acc : Fin Sc.length → Bool, prodBernoulliWeight (fun _ ↦ (δ : ℝ)) acc *
          if C ≤ (boolCountTrue acc : ℝ) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun acc _ ↦ mul_le_mul_of_nonneg_left (hf_le_cnt acc)
          (prodBernoulliWeight_nonneg (fun _ ↦ δ_ui.property) acc)
    _ ≤ Bin(n, δ_ui).real {k : ℕ | C ≤ (k : ℝ)} :=
        prodBernoulli_pad_le (maxActiveIndices_length_le (fun u ↦ !v u)) δ_ui C
    _ ≤ Real.exp (-Real.sqrt n / 3) := noisyMax_eventB_binom_tail_sub_one_kl hn δ_ui hδ0 hδ_add

/-- Tighter finite-sample expected-query bound for `noisyMaxPolicy` retaining
`checkBitExpectedQueries δ p` in the leading $n$-linear Stage 2 term. -/
noncomputable def noisyMaxSharpExpectedQueriesBound (n : ℕ) (δ p : ℝ) : ℝ :=
  ((n : ℝ) * checkBitExpectedQueries δ p + tournamentConst *
      ((noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ) / (1 - Real.binEntropy p) +
        (noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ) * Real.log (1 / δ) / bscKL p)) +
  ((n : ℝ) * checkBitExpectedQueries δ p + 2 * tournamentConst *
      ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p)) *
    noisyMaxBadEventProbBound n δ

/-- Definitional unfolding of `noisyMaxSharpExpectedQueriesBound`. -/
theorem noisyMaxSharpExpectedQueriesBound_def (n : ℕ) (δ p : ℝ) :
    noisyMaxSharpExpectedQueriesBound n δ p =
      ((n : ℝ) * checkBitExpectedQueries δ p + tournamentConst *
          ((noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ) / (1 - Real.binEntropy p) +
            (noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ) * Real.log (1 / δ) / bscKL p)) +
      ((n : ℝ) * checkBitExpectedQueries δ p + 2 * tournamentConst *
          ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p)) *
        noisyMaxBadEventProbBound n δ := (rfl)

/-- Comparison `noisyMaxSharpExpectedQueriesBound n δ p ≤ noisyMaxTotalExpectedQueriesBound n δ p`.
-/
theorem noisyMaxSharpExpectedQueriesBound_le (n : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    noisyMaxSharpExpectedQueriesBound n δ p ≤ noisyMaxTotalExpectedQueriesBound n δ p := by
  obtain ⟨_, _, _, hcb_q1, hcb_q2, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  have hle : (n : ℝ) * checkBitExpectedQueries δ p ≤
      (n : ℝ) * Real.log (1 / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) := by
    have hm := mul_le_mul_of_nonneg_left (hcb_q1.trans hcb_q2) (Nat.cast_nonneg n)
    linarith [show (n : ℝ) * (Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p)) =
      (n : ℝ) * Real.log (1 / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) by ring]
  have hbp : 0 ≤ noisyMaxBadEventProbBound n δ := by
    rw [noisyMaxBadEventProbBound_def]; positivity
  rw [noisyMaxSharpExpectedQueriesBound_def, noisyMaxTotalExpectedQueriesBound_def,
    noisyMaxGoodEventBound_def, noisyMaxBadEventBound_def]
  exact add_le_add (add_le_add hle le_rfl) (mul_le_mul_of_nonneg_right (add_le_add hle le_rfl) hbp)

/-- **Lemma 4.4 Sharp Finite Expected Query Bound**:
for all $n \ge 3$ with $\log n \le n^{1/4}$, $\delta \in (0, 1/2)$ with $\delta + n^{-1/4} \le 1$,
$p \in (0, 1/2)$, and any input $x : \mathrm{Fin}\ n \to \mathbb{R}$, `noisyMaxPolicy` has finite
expected queries bounded by `noisyMaxSharpExpectedQueriesBound n δ p`. -/
theorem noisyMaxPolicy_expectedTotalQueries_sharp_le {n : ℕ} (hn : 3 ≤ n)
    (hlog_le : Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ)) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hδ_add : δ + (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → ℝ) :
    (noisyMaxPolicy n hn δ p).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
    (noisyMaxPolicy n hn δ p).expectedTotalQueries (maxQueryEnv p x) ≤
      noisyMaxSharpExpectedQueriesBound n δ p := by
  classical
  let q : Fin n → unitInterval := fun _ ↦ noisyMaxSampleUnit n hn
  obtain ⟨hfin, hexp_eq⟩ := randSeqPolicy_prodBernoulli_expectedTotalQueries
    (noisyMaxPolicy n hn δ p) q (noisyMaxPolicy_μ n hn δ p) (maxQueryEnv p x)
    fun v ↦ (noisyMaxGivenSample_queries_fin_and_le hn hδ0 hδ12 hp0 hp12 x v).left
  refine ⟨hfin, hexp_eq.le.trans ?_⟩; simp_rw [noisyMaxPolicy_strategy]
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := Real.sqrt_le_iff.mpr
    ⟨Nat.cast_nonneg n, by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]⟩
  obtain ⟨topK, htop_card, htop_max⟩ :=
    exists_topK_subset x ⌈Real.sqrt n⌉₊ (Nat.ceil_le.mpr hsqrt_le)
  let goodV : (Fin n → Bool) → Prop := fun v ↦
    ((maxActiveIndices v).length : ℝ) ≤ noisyMaxEventACutoff n ∧ ∃ u ∈ topK, v u = true
  have hlog1 : 1 ≤ Real.log n := (one_lt_log_of_three_le hn).le
  have hbadV_prob :
      (∑ v : Fin n → Bool, if ¬ goodV v then prodBernoulliWeight (fun i ↦ (q i : ℝ)) v else 0) ≤
        Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n / 3)) +
          Real.exp (-Real.sqrt n / Real.log n) := by
    let q₀ : unitInterval := noisyMaxSampleUnit n hn
    have hpt : ∀ v : Fin n → Bool,
        (if ¬ goodV v then prodBernoulliWeight (fun i ↦ (q i : ℝ)) v else 0) ≤
          (if noisyMaxEventACutoff n < (boolCountTrue v : ℝ) then
            prodBernoulliWeight (fun _ ↦ (q₀ : ℝ)) v else 0) +
          (if ∀ u ∈ topK, v u = false then
            prodBernoulliWeight (fun _ ↦ (q₀ : ℝ)) v else 0) := fun v ↦ by
      have hw_nn := prodBernoulliWeight_nonneg (fun _ ↦ q₀.property) v
      change (if ¬ goodV v then prodBernoulliWeight (fun _ ↦ (q₀ : ℝ)) v else 0) ≤ _
      by_cases hgv : goodV v
      · simp only [hgv, not_true_eq_false, ↓reduceIte]; split_ifs <;> linarith
      · simp only [hgv, not_false_eq_true, ↓reduceIte]; dsimp only [goodV] at hgv; push Not at hgv
        by_cases hA : ((maxActiveIndices v).length : ℝ) ≤ noisyMaxEventACutoff n
        · have hB : ∀ u ∈ topK, v u = false := fun u hu ↦ Bool.eq_false_iff.mpr (hgv hA u hu)
          simp only [eq_true hB, ↓reduceIte]; split_ifs <;> linarith
        · have hA' : noisyMaxEventACutoff n < (boolCountTrue v : ℝ) := by
            rw [← maxActiveIndices_length v]; exact lt_of_not_ge hA
          simp only [eq_true hA', ↓reduceIte]; split_ifs <;> linarith
    have hA_eq : (∑ v : Fin n → Bool, if noisyMaxEventACutoff n < (boolCountTrue v : ℝ) then
          prodBernoulliWeight (fun _ ↦ (q₀ : ℝ)) v else 0) ≤
        Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n / 3)) := by
      have hbin := prodBernoulli_countTrue_eq_binomial n q₀
        {k : ℕ | noisyMaxEventACutoff n < (k : ℝ)}
      have heq : (∑ v : Fin n → Bool, if noisyMaxEventACutoff n < (boolCountTrue v : ℝ) then
            prodBernoulliWeight (fun _ ↦ (q₀ : ℝ)) v else 0) =
          Bin(n, q₀).real {k : ℕ | noisyMaxEventACutoff n < (k : ℝ)} := by
        rw [← hbin]; exact Finset.sum_congr rfl fun v _ ↦ by simp [Set.mem_ofPred_eq]
      rw [heq]
      obtain ⟨h1a, h1b⟩ := noisyMax_eventA_compl_prob_le hlog1 hlog_le (noisyMaxSampleUnit_coe n hn)
      exact h1a.trans h1b
    have hB_top : (∑ v : Fin n → Bool, if ∀ u ∈ topK, v u = false then
          prodBernoulliWeight (fun _ ↦ (q₀ : ℝ)) v else 0) ≤
        Real.exp (-Real.sqrt n / Real.log n) := by
      rw [prodBernoulli_avoid_subset (fun _ ↦ (q₀ : ℝ)) topK, Finset.prod_const, htop_card,
        noisyMaxSampleUnit_coe n hn]
      obtain ⟨h1a, h1b⟩ := noisyMax_eventB_top_unsampled_prob_le hlog1
      exact h1a.trans h1b
    calc _ ≤ ∑ v : Fin n → Bool,
          ((if noisyMaxEventACutoff n < (boolCountTrue v : ℝ) then
              prodBernoulliWeight (fun _ ↦ (q₀ : ℝ)) v else 0) +
            (if ∀ u ∈ topK, v u = false then
              prodBernoulliWeight (fun _ ↦ (q₀ : ℝ)) v else 0)) :=
          Finset.sum_le_sum fun v _ ↦ hpt v
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add hA_eq hB_top
  let goodB : ℝ := (n : ℝ) * checkBitExpectedQueries δ p + tournamentConst *
    ((noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ) / (1 - Real.binEntropy p) +
      (noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ) * Real.log (1 / δ) / bscKL p)
  let badB : ℝ := (n : ℝ) * checkBitExpectedQueries δ p + 2 * tournamentConst *
    ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p)
  have hgood_nn : 0 ≤ goodB := by
    have := one_sub_binEntropy_pos p; have := bscKL_pos hp0 hp12
    obtain ⟨_, _, hcb_qnn, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
    have := Real.log_pos ((one_lt_div hδ0).mpr (by linarith : δ < 1)); have := tournamentConst_pos
    have : 0 ≤ noisyMaxEventACutoff n := by rw [noisyMaxEventACutoff_def]; positivity
    have : 0 ≤ noisyMaxEventBCutoff n δ := by rw [noisyMaxEventBCutoff_def]; positivity
    dsimp only [goodB]; positivity
  have hbad_nn : 0 ≤ badB := by
    have := one_sub_binEntropy_pos p; have := bscKL_pos hp0 hp12
    obtain ⟨_, _, hcb_qnn, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
    have := Real.log_pos ((one_lt_div hδ0).mpr (by linarith : δ < 1)); have := tournamentConst_pos
    dsimp only [badB]; positivity
  have hgoodV_bound : ∀ v : Fin n → Bool, goodV v →
      (noisyMaxGivenSample hn δ p v).expectedTotalQueries (maxQueryEnv p x) ≤
        goodB + (Real.exp (-Real.sqrt n / 3) + δ) * badB := by
    intro v ⟨hS_cut, u₀, hu₀_top, hu₀_v⟩
    let S := maxActiveIndices v; let Sc := maxActiveIndices fun u ↦ !v u
    have hpos : 1 ≤ S.length := Nat.succ_le_of_lt
      (List.length_pos_iff_exists_mem.mpr ⟨u₀, (mem_maxActiveIndices_iff v u₀).mpr hu₀_v⟩)
    obtain ⟨_, hexp_expand, hsum1_s1, hsum1_s2, hcond_pt⟩ :=
      noisyMaxGivenSample_nonempty_expand hn hδ0 hδ12 hp0 hp12 x v hpos
    let s₁ := tournamentMaxSeq δ p hpos fun j ↦ S[j]
    let s₂ : Fin n → SeqStrategy (Fin n × Fin n) (Fin Sc.length → Bool) := fun yHat ↦
      SeqStrategy.seqFinM Sc.length fun j ↦ noisyCompareSeq δ p yHat Sc[j]
    let goodY : Fin n → Prop := fun yHat ↦ yHat ∈ S ∧ ∀ i ∈ S, x i ≤ x yHat
    let goodZ : Fin n → (Fin Sc.length → Bool) → Prop :=
      fun yHat acc ↦ ((maxZList Sc yHat acc).length : ℝ) ≤ noisyMaxEventBCutoff n δ
    have hbadY_prob :
        (∑ yHat : Fin n, if ¬ goodY yHat then s₁.outputProb (maxQueryEnv p x) yHat else 0) ≤ δ := by
      have hge := tournamentMaxSeq_filter_prob_ge hδ0 hδ12 hp0 hp12 x hpos (fun j ↦ S[j])
        (Finset.univ.filter goodY) <| by
          rintro a ⟨m₀, rfl⟩ hmax
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.getElem_mem m₀.isLt, fun i hi ↦ ?_⟩
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hi; exact hmax ⟨m, hm⟩
      have hpart : (∑ yHat ∈ Finset.univ.filter goodY, s₁.outputProb (maxQueryEnv p x) yHat) +
          (∑ yHat : Fin n, if ¬ goodY yHat then s₁.outputProb (maxQueryEnv p x) yHat else 0) =
          1 := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← hsum1_s1]
        refine Finset.sum_congr rfl fun yHat _ ↦ ?_; dsimp only [goodY]
        by_cases hy : yHat ∈ S ∧ ∀ i ∈ S, x i ≤ x yHat
        · simp only [eq_true hy, ↓reduceIte, not_true_eq_false, add_zero]; dsimp only [s₁, S]
        · simp only [eq_false hy, ↓reduceIte, not_false_eq_true, zero_add]; dsimp only [s₁, S]
      linarith
    have hbadZ_prob : ∀ yHat : Fin n, goodY yHat → (∑ acc : Fin Sc.length → Bool,
        if ¬ goodZ yHat acc then (s₂ yHat).outputProb (maxQueryEnv p x) acc else 0) ≤
        Real.exp (-Real.sqrt n / 3) := fun yHat hyHat ↦ by
      have htail := noisyMax_stage3_tail_prob_le hn hδ0 hδ12 hδ_add hp0 hp12 x v topK
        htop_card htop_max hu₀_top hu₀_v hyHat.left hyHat.right
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun acc _ ↦ ?_)) htail
      dsimp only [goodZ, s₂, Sc]; simp only [not_le]
    have hbad_pair_prob : (∑ yHat : Fin n, s₁.outputProb (maxQueryEnv p x) yHat *
        ∑ acc : Fin Sc.length → Bool, if ¬ (goodY yHat ∧ goodZ yHat acc) then
          (s₂ yHat).outputProb (maxQueryEnv p x) acc else 0) ≤
        Real.exp (-Real.sqrt n / 3) + δ := by
      calc _ ≤ ∑ yHat : Fin n, ((if ¬ goodY yHat then s₁.outputProb (maxQueryEnv p x) yHat else 0) +
              s₁.outputProb (maxQueryEnv p x) yHat * Real.exp (-Real.sqrt n / 3)) := by
            refine Finset.sum_le_sum fun yHat _ ↦ ?_
            by_cases hy : goodY yHat
            · simp only [hy, true_and, not_true_eq_false, ↓reduceIte, zero_add]
              exact mul_le_mul_of_nonneg_left (hbadZ_prob yHat hy) (s₁.outputProb_nonneg _ _)
            · simp only [hy, false_and, not_false_eq_true, ↓reduceIte]
              dsimp only [s₂]; rw [hsum1_s2 yHat, mul_one]
              linarith [mul_nonneg (s₁.outputProb_nonneg (maxQueryEnv p x) yHat)
                (Real.exp_pos (-Real.sqrt n / 3)).le]
        _ = (∑ yHat : Fin n, if ¬ goodY yHat then s₁.outputProb (maxQueryEnv p x) yHat else 0) +
              (∑ yHat : Fin n, s₁.outputProb (maxQueryEnv p x) yHat) *
                Real.exp (-Real.sqrt n / 3) := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ Real.exp (-Real.sqrt n / 3) + δ := by rw [hsum1_s1, one_mul]; linarith
    have hpt_pair : ∀ yHat acc,
        (tournamentMaxSeq δ p hpos (fun j ↦ S[j])).expectedTotalQueries (maxQueryEnv p x) +
          (s₂ yHat).expectedTotalQueries (maxQueryEnv p x) + (tournamentMaxSeq δ p
            (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ (maxZList Sc yHat acc).length)
            fun k ↦ (maxZList Sc yHat acc)[k]).expectedTotalQueries (maxQueryEnv p x) ≤
          goodB + (if ¬ (goodY yHat ∧ goodZ yHat acc) then badB else 0) := fun yHat acc ↦ by
      by_cases hgz : goodY yHat ∧ goodZ yHat acc
      · simp only [eq_true hgz, ↓reduceIte, not_true_eq_false, add_zero]
        exact (hcond_pt yHat acc).trans (noisyMaxConditionalQueries_le_sharp n S.length
          (maxZList Sc yHat acc).length hδ0 hδ12 hp0 hp12 hS_cut hgz.right)
      · simp only [eq_false hgz, ↓reduceIte, not_false_eq_true]
        have hb := (hcond_pt yHat acc).trans ((noisyMaxConditionalQueries_le_sharp (A := n) (B := n)
          n S.length (maxZList Sc yHat acc).length hδ0 hδ12 hp0 hp12
          (by exact_mod_cast maxActiveIndices_length_le v)
          (by exact_mod_cast maxZList_length_le v yHat acc hpos)).trans_eq
          (show (n : ℝ) * checkBitExpectedQueries δ p + tournamentConst *
              (((n : ℝ) + (n : ℝ)) / (1 - Real.binEntropy p) +
                ((n : ℝ) + (n : ℝ)) * Real.log (1 / δ) / bscKL p) = badB by
            dsimp only [badB]; ring))
        linarith
    rw [hexp_expand]
    calc _ ≤ ∑ yHat : Fin n, s₁.outputProb (maxQueryEnv p x) yHat *
            ∑ acc : Fin Sc.length → Bool, ((s₂ yHat).outputProb (maxQueryEnv p x) acc * goodB +
              (if ¬ (goodY yHat ∧ goodZ yHat acc) then
                (s₂ yHat).outputProb (maxQueryEnv p x) acc else 0) * badB) := by
          refine Finset.sum_le_sum fun yHat _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun acc _ ↦ (mul_le_mul_of_nonneg_left (hpt_pair yHat acc)
              ((s₂ yHat).outputProb_nonneg _ _)).trans_eq (by split_ifs <;> ring))
            (s₁.outputProb_nonneg _ _)
      _ = (∑ yHat : Fin n, s₁.outputProb (maxQueryEnv p x) yHat *
              ∑ acc : Fin Sc.length → Bool, (s₂ yHat).outputProb (maxQueryEnv p x) acc * goodB) +
            (∑ yHat : Fin n, s₁.outputProb (maxQueryEnv p x) yHat *
              ∑ acc : Fin Sc.length → Bool, if ¬ (goodY yHat ∧ goodZ yHat acc) then
                (s₂ yHat).outputProb (maxQueryEnv p x) acc else 0) * badB := by
          simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← mul_assoc, ← Finset.sum_mul]
      _ ≤ goodB + (Real.exp (-Real.sqrt n / 3) + δ) * badB := by
          have h1 : (∑ yHat : Fin n, s₁.outputProb (maxQueryEnv p x) yHat * ∑ acc,
              (s₂ yHat).outputProb (maxQueryEnv p x) acc * goodB) = goodB := by
            dsimp only [s₁, s₂, S, Sc]; dsimp only at hsum1_s1 hsum1_s2
            simp_rw [← Finset.sum_mul, hsum1_s2, one_mul, ← Finset.sum_mul, hsum1_s1, one_mul]
          rw [h1]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hbad_pair_prob hbad_nn)
  have hgoodV_w_le :
      (∑ v : Fin n →
        Bool, if goodV v then prodBernoulliWeight (fun i ↦ (q i : ℝ)) v else 0) ≤ 1 := by
    rw [← sum_prodBernoulliWeight_eq_one (fun i ↦ (q i : ℝ))]
    exact Finset.sum_le_sum fun v _ ↦ by
      split_ifs <;> [exact le_rfl; exact prodBernoulliWeight_nonneg
        (fun i ↦ (q i).property) v]
  have hw_pt : ∀ v : Fin n → Bool,
      prodBernoulliWeight (fun i ↦ (q i : ℝ)) v *
          (noisyMaxGivenSample hn δ p v).expectedTotalQueries (maxQueryEnv p x) ≤
        (if goodV v then prodBernoulliWeight (fun i ↦ (q i : ℝ)) v else 0) *
            (goodB + (Real.exp (-Real.sqrt n / 3) + δ) * badB) +
          (if ¬ goodV v then prodBernoulliWeight (fun i ↦ (q i : ℝ)) v else 0) * badB := fun v ↦ by
    have hw_nn := prodBernoulliWeight_nonneg (fun i ↦ (q i).property) v
    by_cases hv : goodV v
    · simp only [eq_true hv, ↓reduceIte, not_true_eq_false, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (hgoodV_bound v hv) hw_nn
    · simp only [eq_false hv, ↓reduceIte, not_false_eq_true, zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_left
        (noisyMaxGivenSample_queries_fin_and_le hn hδ0 hδ12 hp0 hp12 x v).right hw_nn
  calc (∑ v : Fin n → Bool, prodBernoulliWeight (fun i ↦ (q i : ℝ)) v *
        (noisyMaxGivenSample hn δ p v).expectedTotalQueries (maxQueryEnv p x))
    _ ≤ (∑ v : Fin n → Bool, if goodV v then prodBernoulliWeight (fun i ↦ (q i : ℝ)) v else 0) *
            (goodB + (Real.exp (-Real.sqrt n / 3) + δ) * badB) + (∑ v : Fin n → Bool,
            if ¬ goodV v then prodBernoulliWeight (fun i ↦ (q i : ℝ)) v else 0) * badB := by
        refine (Finset.sum_le_sum fun v _ ↦ hw_pt v).trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ 1 * (goodB + (Real.exp (-Real.sqrt n / 3) + δ) * badB) +
          (Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n / 3)) +
            Real.exp (-Real.sqrt n / Real.log n)) * badB :=
        add_le_add (mul_le_mul_of_nonneg_right hgoodV_w_le
          (add_nonneg hgood_nn (mul_nonneg (add_nonneg (Real.exp_pos _).le hδ0.le) hbad_nn)))
          (mul_le_mul_of_nonneg_right hbadV_prob hbad_nn)
    _ = noisyMaxSharpExpectedQueriesBound n δ p := by
        rw [noisyMaxSharpExpectedQueriesBound_def, noisyMaxBadEventProbBound_def]
        dsimp only [goodB, badB]; ring

/-- **Lemma 4.4 Finite Expected Query Bound**:
for all $n \ge 3$ with $\log n \le n^{1/4}$, $\delta \in (0, 1/2)$ with $\delta + n^{-1/4} \le 1$,
$p \in (0, 1/2)$, and any input $x : \mathrm{Fin}\ n \to \mathbb{R}$, `noisyMaxPolicy` has finite
expected queries bounded by `noisyMaxTotalExpectedQueriesBound n δ p`. -/
theorem noisyMaxPolicy_expectedTotalQueries_le {n : ℕ} (hn : 3 ≤ n)
    (hlog_le : Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ)) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hδ_add : δ + (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → ℝ) :
    (noisyMaxPolicy n hn δ p).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
    (noisyMaxPolicy n hn δ p).expectedTotalQueries (maxQueryEnv p x) ≤
      noisyMaxTotalExpectedQueriesBound n δ p :=
  let ⟨hfin, hq⟩ := noisyMaxPolicy_expectedTotalQueries_sharp_le hn hlog_le hδ0 hδ12 hδ_add
    hp0 hp12 x
  ⟨hfin, hq.trans (noisyMaxSharpExpectedQueriesBound_le n hδ0 hδ12 hp0 hp12)⟩

/-! ### Theorem 2.4 Joint Summary and Non-Vacuity Witness -/

private lemma eventually_log_le_rpow_one_fourth :
    ∀ᶠ m : ℕ in atTop, Real.log (m : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
  have hrpow18 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hrpow18.eventually_ge_atTop 8] with m hm1 hm8
  dsimp only [Function.comp_apply] at hm8
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrpow_pos : 0 < (m : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hlog : Real.log ((m : ℝ) ^ (1 / 8 : ℝ)) ≤ (m : ℝ) ^ (1 / 8 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hrpow_pos]
  rw [Real.log_rpow hm_pos] at hlog
  have hprod : (m : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ) = (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hm_pos]; norm_num
  linarith [mul_le_mul_of_nonneg_right hm8 hrpow_pos.le]

private lemma tendsto_noisyMax_rescaled_ratio_one {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {n : ℕ → ℕ} (hn_tendsto : Tendsto n atTop atTop)
    {δ : ℕ → ℝ} (hδ_pos : ∀ᶠ k in atTop, 0 < δ k) (hδ_tendsto : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) p /
      ((n k : ℝ) * Real.log (1 / δ k) / bscKL p)) atTop (nhds 1) := by
  have hkl_ne := (bscKL_pos hp0 hp12).ne'
  have h12_ne : 1 - 2 * p ≠ 0 := by linarith
  have hent_ne := (one_sub_binEntropy_pos p).ne'
  have hδ3_pos : ∀ᶠ k in atTop, 0 < δ k / 3 := hδ_pos.mono fun _ h ↦ div_pos h (by norm_num)
  have hδ3_tendsto : Tendsto (fun k ↦ δ k / 3) atTop (nhds 0) := by
    simpa using hδ_tendsto.div_const (3 : ℝ)
  have hlog_inv := tendsto_inv_log_one_div_zero hδ_pos hδ_tendsto
  have hlog3_inv := tendsto_inv_log_one_div_zero hδ3_pos hδ3_tendsto
  have hn_real : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_tendsto
  have hA_zero : Tendsto (fun k ↦ noisyMaxEventACutoff (n k) / (n k : ℝ)) atTop (nhds 0) := by
    have hlim : Tendsto (fun k ↦ (Real.log (n k : ℝ))⁻¹ + (n k : ℝ) ^ (-(1 / 4 : ℝ)))
        atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hn_real)).add
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn_real)
    refine hlim.congr' ?_
    filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1)] with k hnk
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk
    rw [noisyMaxEventACutoff_def, add_div, div_right_comm, div_self hn_pos.ne',
      one_div (Real.log (n k : ℝ)), show (-(1 / 4 : ℝ)) = 3 / 4 - 1 by norm_num,
      Real.rpow_sub hn_pos, Real.rpow_one]
  have hB_zero : Tendsto (fun k ↦ noisyMaxEventBCutoff (n k) (δ k / 3) / (n k : ℝ))
      atTop (nhds 0) := by
    have hlim : Tendsto (fun k ↦ (n k : ℝ) ^ (-(1 / 2 : ℝ)) + δ k / 3 + (n k : ℝ) ^ (-(1 / 4 : ℝ)))
        atTop (nhds 0) := by
      simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hn_real).add
        hδ3_tendsto).add ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn_real)
    refine hlim.congr' ?_
    filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1)] with k hnk
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk
    rw [noisyMaxEventBCutoff_def, add_div, add_div, mul_div_cancel_right₀ _ hn_pos.ne',
      Real.sqrt_eq_rpow, show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num,
      show (-(1 / 4 : ℝ)) = 3 / 4 - 1 by norm_num,
      Real.rpow_sub hn_pos, Real.rpow_sub hn_pos, Real.rpow_one]
  have hbad_prob : Tendsto (fun k ↦ noisyMaxBadEventProbBound (n k) (δ k / 3)) atTop (nhds 0) := by
    simpa [noisyMaxBadEventProbBound_def] using
      ((tendsto_noisyMaxBadEventProbBound_zero (tendsto_const_nhds (x := (0 : ℝ)))).comp
        hn_tendsto).add hδ3_tendsto
  let g : ℕ → ℝ := fun k ↦ 1 + (bscKL p / (1 - 2 * p)) * (Real.log (1 / (δ k / 3)))⁻¹ +
    tournamentConst * (noisyMaxEventACutoff (n k) / (n k : ℝ) +
      noisyMaxEventBCutoff (n k) (δ k / 3) / (n k : ℝ)) *
      ((bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / (δ k / 3)))⁻¹ + 1)
  let b : ℕ → ℝ := fun k ↦ 1 + (bscKL p / (1 - 2 * p)) * (Real.log (1 / (δ k / 3)))⁻¹ +
    2 * tournamentConst * ((bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / (δ k / 3)))⁻¹ + 1)
  have hg : Tendsto g atTop (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hlog3_inv.const_mul (bscKL p / (1 - 2 * p)))
    have h2 := (hlog3_inv.const_mul (bscKL p / (1 - Real.binEntropy p))).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [g] using h1.add (((hA_zero.add hB_zero).const_mul tournamentConst).mul h2)
  have hb : Tendsto b atTop (nhds (1 + 2 * tournamentConst)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hlog3_inv.const_mul (bscKL p / (1 - 2 * p)))
    have h2 := ((hlog3_inv.const_mul (bscKL p / (1 - Real.binEntropy p))).add
      (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (2 * tournamentConst)
    simpa [b] using h1.add h2
  have hr : Tendsto (fun k ↦ 1 + Real.log 3 * (Real.log (1 / δ k))⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_inv.const_mul (Real.log 3))
  have hcomb : Tendsto (fun k ↦ (g k + b k * noisyMaxBadEventProbBound (n k) (δ k / 3)) *
        (1 + Real.log 3 * (Real.log (1 / δ k))⁻¹)) atTop (nhds 1) := by
    simpa using (hg.add (hb.mul hbad_prob)).mul hr
  refine hcomb.congr' ?_
  filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1), hδ_pos,
    hδ_tendsto.eventually (gt_mem_nhds zero_lt_one)] with k hnk hδk0 hδk1
  have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (1 / δ k) ≠ 0 := (Real.log_pos ((one_lt_div hδk0).mpr hδk1)).ne'
  have hlog3_ne : Real.log (1 / (δ k / 3)) ≠ 0 :=
    (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))).ne'
  have hlog_eq : Real.log (1 / (δ k / 3)) = Real.log (1 / δ k) + Real.log 3 := by
    rw [show 1 / (δ k / 3) = (1 / δ k) * 3 by ring,
      Real.log_mul (div_pos one_pos hδk0).ne' (by norm_num)]
  dsimp only [g, b]
  rw [noisyMaxTotalExpectedQueriesBound_def, noisyMaxGoodEventBound_def,
    noisyMaxBadEventBound_def]
  rw [hlog_eq] at hlog3_ne ⊢
  field_simp [hn_ne, hkl_ne, hent_ne, h12_ne, hlog_ne, hlog3_ne]

/-- **Theorem 2.4 Joint Summary (Section 2.3 lines 260–266 &
Section 4.2)**: for any $p \in (0, 1/2)$, $n_k \to \infty$, and $\delta_k \to 0^+$ (eventually
positive), eventually `noisyMaxRescaledPolicy` returns a maximizing index with probability
$\ge 1 - \delta_k$ (error $\le \delta_k$ on injective inputs), achieves finite expected total
queries bounded by `noisyMaxSharpExpectedQueriesBound` (and `noisyMaxTotalExpectedQueriesBound`),
and satisfies
$\mathrm{noisyMaxTotalExpectedQueriesBound}(n_k, \delta_k/3, p) /
  (n_k \log(1/\delta_k) / D_{\mathsf{KL}}(p \| 1-p)) \to 1$. -/
theorem thm_max_upper_summary {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {n : ℕ → ℕ} (hn_tendsto : Tendsto n atTop atTop)
    {δ : ℕ → ℝ} (hδ_pos : ∀ᶠ k in atTop, 0 < δ k)
    (hδ_tendsto : Tendsto δ atTop (nhds 0)) :
    (∀ᶠ k in atTop,
      ∃ (pol : RandSeqPolicy (Fin (n k) → Bool) (Fin (n k) × Fin (n k)) (Fin (n k))),
        (∃ hk3 : 3 ≤ n k, pol = noisyMaxRescaledPolicy (n k) hk3 (δ k) p) ∧
        ∀ x : Fin (n k) → ℝ,
          1 - δ k ≤ ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv p x) a ∧
          (∀ [NeZero (n k)], Function.Injective x →
            pol.errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ k) ∧
          pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
          pol.expectedTotalQueries (maxQueryEnv p x) ≤
            noisyMaxSharpExpectedQueriesBound (n k) (δ k / 3) p ∧
          pol.expectedTotalQueries (maxQueryEnv p x) ≤
            noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) p) ∧
    Tendsto
      (fun k : ℕ ↦ noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) p /
        ((n k : ℝ) * Real.log (1 / δ k) / bscKL p))
      atTop (nhds 1) := by
  have hrpow : Tendsto (fun k ↦ (n k : ℝ) ^ (-1 / 4 : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def, show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp hn_tendsto)
  refine ⟨?_, tendsto_noisyMax_rescaled_ratio_one hp0 hp12 hn_tendsto hδ_pos hδ_tendsto⟩
  filter_upwards [hn_tendsto.eventually_ge_atTop 3, hδ_pos,
    hδ_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hn_tendsto.eventually eventually_log_le_rpow_one_fourth,
    (hrpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le] with
    k hk3 hk0 hk12 hlogk hrpowk
  have hδ3_pos : 0 < δ k / 3 := div_pos hk0 (by norm_num)
  have hδ3_lt : δ k / 3 < 1 / 2 := by linarith
  refine ⟨noisyMaxRescaledPolicy (n k) hk3 (δ k) p, ⟨hk3, rfl⟩, fun x ↦ ?_⟩
  obtain ⟨hq_fin, hq_sharp⟩ := noisyMaxPolicy_expectedTotalQueries_sharp_le hk3 hlogk hδ3_pos hδ3_lt
    (by linarith) hp0 hp12 x
  have hqt := hq_sharp.trans (noisyMaxSharpExpectedQueriesBound_le (n k) hδ3_pos hδ3_lt hp0 hp12)
  rw [noisyMaxRescaledPolicy_def]
  refine ⟨?_, fun [NeZero (n k)] hinj ↦ ?_, hq_fin, hq_sharp, hqt⟩
  · linarith [noisyMaxPolicy_successProb_isMaxIndex_ge hk3 hδ3_pos hδ3_lt hp0 hp12 x]
  · linarith [noisyMaxPolicy_errorProb_le hk3 hδ3_pos hδ3_lt hp0 hp12 hinj]

/-- Explicit intended-domain non-vacuity witness instantiating `noisyMaxPolicy` and
`noisyMaxRescaledPolicy` at `n = 65536 = 2^16`, `p = 1/4`, `δ = 1/16`. -/
theorem exists_noisyMax_intended_domain_witness :
    let n : ℕ := 65536; let hn : 3 ≤ n := by decide
    let δ : ℝ := 1 / 16; let p : ℝ := 1 / 4
    3 ≤ n ∧ 0 < δ ∧ δ < 1 / 2 ∧ 0 < p ∧ p < 1 / 2 ∧
      Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧ δ + (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 ∧
      δ / 3 + (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 ∧
      (∀ x : Fin n → ℝ,
        1 - 3 * δ ≤ ∑ a ∈ maxIndices x,
          (noisyMaxPolicy n hn δ p).outputProb (maxQueryEnv p x) a ∧
        (noisyMaxPolicy n hn δ p).expectedTotalQueries (maxQueryEnv p x) ≤
          noisyMaxTotalExpectedQueriesBound n δ p ∧
        1 - δ ≤ ∑ a ∈ maxIndices x,
          (noisyMaxRescaledPolicy n hn δ p).outputProb (maxQueryEnv p x) a ∧
        (noisyMaxRescaledPolicy n hn δ p).expectedTotalQueries (maxQueryEnv p x) ≤
          noisyMaxTotalExpectedQueriesBound n (δ / 3) p) := by
  dsimp only; have hn : 3 ≤ (65536 : ℕ) := by decide
  have hrpow14 : ((65536 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = 16 := by
    rw [show ((65536 : ℕ) : ℝ) = (16 : ℝ) ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast (16 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hrpow_neg14 : ((65536 : ℕ) : ℝ) ^ (-1 / 4 : ℝ) = 1 / 16 := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg (by norm_num), hrpow14, one_div]
  have hlog_le : Real.log ((65536 : ℕ) : ℝ) ≤ ((65536 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    have hlog2 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    rw [hrpow14, show ((65536 : ℕ) : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith
  have hδ_add : (1 / 16 : ℝ) + ((65536 : ℕ) : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 := by rw [hrpow_neg14]; norm_num
  have hδ3_add : (1 / 16 : ℝ) / 3 + ((65536 : ℕ) : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 := by
    rw [hrpow_neg14]; norm_num
  refine ⟨hn, by norm_num, by norm_num, by norm_num, by norm_num, hlog_le, hδ_add, hδ3_add,
    fun x ↦ ⟨noisyMaxPolicy_successProb_isMaxIndex_ge hn (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) x,
      (noisyMaxPolicy_expectedTotalQueries_le hn hlog_le (by norm_num) (by norm_num) hδ_add
        (by norm_num) (by norm_num) x).right, ?_, ?_⟩⟩
  · rw [noisyMaxRescaledPolicy_def]
    linarith [noisyMaxPolicy_successProb_isMaxIndex_ge hn (by norm_num : (0 : ℝ) < 1 / 16 / 3)
      (by norm_num : (1 / 16 : ℝ) / 3 < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) x]
  · rw [noisyMaxRescaledPolicy_def]
    exact (noisyMaxPolicy_expectedTotalQueries_le hn hlog_le (by norm_num) (by norm_num) hδ3_add
      (by norm_num) (by norm_num) x).right

end Papers.arxiv_2309_03986
