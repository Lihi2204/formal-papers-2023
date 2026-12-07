module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v2),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.BaseTester
public import Papers.arxiv_2302_09013.ProjectedMeanTesting
public import Papers.arxiv_2302_09013.Theorem15

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Parameters and Loop 1 Analysis for `SubCondUni`

Defines the random-restriction probability `subCondSigma`, the Loop 1 and Loop 2 repetition and
bucketing parameters, and the Loop 1 bias-detection subroutine `subCondLoop1` for Algorithm 1
(`\label{algo:subconduni}`, Section 2, `main.tex:442-532`) of Xi Chen and Cassandra Marcussen,
*"Uniformity Testing over Hypergrids with Subcube Conditioning"* (`arXiv:2302.09013v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Parameters**: `subCondSigma`, `subCondJ2`, `subCondS2`, `subCondR2`, and quantitative bounds
  for both loops (`subCond_loop2_param_bounds`).
- **Loop 1 subroutine** (`subCondLoop1`): iterates over dyadic bias scales using
  `projectedTestMeanAlg` on guarded random restrictions `ρ ~ D_σ(p)` with rescaled threshold
  `δ' = 2^{-(j+1)} √(n / |stars ρ|)` and majority amplification.
- **Loop 1 guarantees**: worst-case query bound (`subCondLoop1_queryCost_le`), completeness on
  `uniformPMF (Hypergrid m)` (`subCondLoop1_rejectProb_uniform_le`), and soundness when the
  projected distance expectation is at least `ε / 2` (`subCondLoop1_rejectProb_ge`).

## Main declarations

- `Papers.arxiv_2302_09013.subCondSigma`
- `Papers.arxiv_2302_09013.subCondLoop1`
- `Papers.arxiv_2302_09013.subCondLoop1_queryCost_le`
- `Papers.arxiv_2302_09013.subCondLoop1_rejectProb_uniform_le`
- `Papers.arxiv_2302_09013.subCondLoop1_rejectProb_ge`

## Source correspondence

- Section 2, Algorithm 1 (`\label{algo:subconduni}`, `main.tex:442-532`, Equations
  `\ref{eq:defc0}`–`\ref{equation15}`): `subCondSigma`, `subCondLoop1`.
- Appendix A (`main.tex:1578-1616`): `subCondLoop1_queryCost_le`,
  `subCondLoop1_rejectProb_uniform_le`, `subCondLoop1_rejectProb_ge`.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Elementary logarithm, exponential, and random-restriction helpers -/

section ElemHelpers

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma log_le_of_le_pow_two {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : x ≤ (2 : ℝ) ^ k) :
    Real.log x ≤ (k : ℝ) := by
  have hpow : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    have h1 := pow_le_pow_left₀ (by norm_num) two_le_exp_one k
    rwa [← Real.exp_nat_mul, mul_one] at h1
  rw [← Real.log_exp (k : ℝ)]
  exact Real.log_le_log hx (hk.trans hpow)

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h3 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog : 1 ≤ Real.log 4 := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h3
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  simpa using log_le_of_le_pow_two (by norm_num) (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℕ))

lemma exp_neg_three_le_one_eighth : Real.exp (-3 : ℝ) ≤ 1 / 8 := by
  have h23 : (8 : ℝ) ≤ Real.exp 3 := by
    have h1 := pow_le_pow_left₀ (by norm_num) two_le_exp_one 3
    rw [← Real.exp_nat_mul, mul_one] at h1; push_cast at h1; norm_num at h1; exact h1
  rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.exp_neg, ← one_div,
    div_le_iff₀ (Real.exp_pos 3)]
  linarith

private lemma three_le_log_of_ge_32 {x : ℝ} (hx : 32 ≤ x) : (3 : ℝ) ≤ Real.log x := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp3 : Real.exp 3 < 32 := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; have hp := Real.exp_pos 1; nlinarith [sq_nonneg (Real.exp 1)]
  rw [← Real.log_exp 3]
  exact Real.log_le_log (Real.exp_pos 3) (hexp3.le.trans hx)

private lemma two_le_nat_clog_of_four_le {M : ℕ} (hM : 4 ≤ M) : 2 ≤ Nat.clog 2 M := by
  by_contra hlt; push Not at hlt
  have hpow := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (Nat.lt_succ_iff.mp hlt)
  omega

private lemma pow_pred_clog_lt {M : ℕ} (hM : 2 ≤ M) : 2 ^ (Nat.clog 2 M - 1) < M := by
  have hpos : 1 ≤ Nat.clog 2 M := by
    by_contra h0
    have hpow := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp
      (show Nat.clog 2 M ≤ 0 by omega)
    omega
  by_contra hle; push Not at hle
  have hc := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle; omega

private lemma sum_inv_pow_two_le_one (J : ℕ) :
    ∑ k ∈ Finset.range J, (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := by
  have heq : ∀ K : ℕ, ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) = 1 - (2 : ℝ)⁻¹ ^ K := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq J]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) J]

lemma sum_pow_two_succ_lt (J : ℕ) :
    ∑ k ∈ Finset.range J, (2 : ℝ) ^ (k + 1) < 2 * (2 : ℝ) ^ J := by
  have heq : ∀ K : ℕ, ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) + 2 = 2 * (2 : ℝ) ^ K := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  linarith [heq J]

private lemma clog_ceil_four_mul_bounds {A : ℝ} (hA : 1 ≤ A) :
    let J := Nat.clog 2 ⌈4 * A⌉₊
    2 ≤ J ∧ (2 : ℝ) ^ J < 10 * A ∧ (J : ℝ) ≤ 2 * Real.log (5 * A) + 1 := by
  intro J
  have hApos : 0 < A := by linarith
  have hceil4 : 4 ≤ ⌈4 * A⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  have hJ2 : 2 ≤ J := two_le_nat_clog_of_four_le hceil4
  have hpow_lt : (2 : ℝ) ^ (J - 1) < 5 * A := by
    have hlt_n : 2 ^ (J - 1) < ⌈4 * A⌉₊ := pow_pred_clog_lt (by omega : 2 ≤ ⌈4 * A⌉₊)
    have hlt_r : (2 : ℝ) ^ (J - 1) < (⌈4 * A⌉₊ : ℝ) := by exact_mod_cast hlt_n
    have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * A)
    linarith
  have hpowJ_lt : (2 : ℝ) ^ J < 10 * A := by
    rw [show J = (J - 1) + 1 by omega, pow_succ]; linarith
  have hJ_ub : (J : ℝ) ≤ 2 * Real.log (5 * A) + 1 := by
    have hlog_lt := Real.log_lt_log (by positivity) hpow_lt
    rw [Real.log_pow] at hlog_lt
    have hJm1 := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (J - 1))
    have hJ_cast : (J : ℝ) = ((J - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ J)).symm
    linarith
  exact ⟨hJ2, hpowJ_lt, hJ_ub⟩

lemma acceptProb_sampleRandRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (next : Restriction m → SubcubeAlg m) (p : PMF (Hypergrid m)) :
    (SubcubeAlg.sampleRandRestriction σ hσ0 hσ1 next).acceptProb p =
      expectPMF (randRestrictionPMF σ hσ0 hσ1 p) fun ρ ↦ (next ρ).acceptProb p := by
  have hind (ν : PMF Bool) :
      expectPMF ν (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) = ν.toProbDist true := by
    rw [expectPMF_def, Fintype.sum_bool]; simp
  rw [SubcubeAlg.acceptProb_def, SubcubeAlg.eval_sampleRandRestriction, ← hind, expectPMF_bind]
  exact congrArg (expectPMF _) (funext fun ρ ↦ by rw [hind, SubcubeAlg.acceptProb_def])

lemma rejectProb_sampleRandRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (next : Restriction m → SubcubeAlg m) (p : PMF (Hypergrid m)) :
    (SubcubeAlg.sampleRandRestriction σ hσ0 hσ1 next).rejectProb p =
      expectPMF (randRestrictionPMF σ hσ0 hσ1 p) fun ρ ↦ (next ρ).rejectProb p := by
  have h1 := (SubcubeAlg.sampleRandRestriction σ hσ0 hσ1 next).acceptProb_add_rejectProb p
  have h2 : expectPMF (randRestrictionPMF σ hσ0 hσ1 p)
      (fun ρ ↦ (next ρ).acceptProb p + (next ρ).rejectProb p) = 1 := by
    simp_rw [SubcubeAlg.acceptProb_add_rejectProb, expectPMF_const]
  rw [expectPMF_add] at h2
  linarith [acceptProb_sampleRandRestriction σ hσ0 hσ1 next p]

lemma probEvent_randRestrictionPMF_stars {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (p : PMF (Hypergrid m)) (P : Finset ι → Prop) [DecidablePred P] :
    probEvent (randRestrictionPMF σ hσ0 hσ1 p) (univ.filter fun ρ ↦ P (stars ρ)) =
      probEvent (bernoulliSubsetPMF σ hσ0 hσ1) (univ.filter P) := by
  rw [probEvent_eq_expectPMF, probEvent_eq_expectPMF, randRestrictionPMF_def, expectPMF_bind]
  refine congrArg (expectPMF _) (funext fun S ↦ ?_)
  rw [expectPMF_map]
  simp_rw [Finset.mem_filter, mem_univ, true_and, stars_mkRestriction]
  rw [expectPMF_const]

lemma probEvent_bernoulliSubsetPMF_card_eq_zero_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    probEvent (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1) (univ.filter fun S ↦ S.card = 0) ≤
      Real.exp (-σ * (Fintype.card ι : ℝ)) := by
  have hfilt : (univ.filter fun S : Finset ι ↦ S.card = 0) = {∅} := by
    ext S; simp [Finset.card_eq_zero]
  rw [hfilt, probEvent_def, Finset.sum_singleton, toProbDist_bernoulliSubsetPMF hσ0 hσ1 ∅]
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.compl_empty, Finset.card_univ]
  calc (1 - σ) ^ Fintype.card ι
      ≤ (Real.exp (-σ)) ^ Fintype.card ι :=
        pow_le_pow_left₀ (sub_nonneg.mpr hσ1) (by linarith [Real.add_one_le_exp (-σ)]) _
    _ = Real.exp (-σ * (Fintype.card ι : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

end ElemHelpers

/-! ### 2. `SubCondUni` parameter definitions and quantitative bounds -/

section Parameters

/-- Random-restriction probability $\sigma(\varepsilon) = (2^{50} \log^4(16 / \varepsilon_0))^{-1}$
used by `subCondUniAlg` (`\label{eq:defc0}`, `main.tex:489-491`), where
$\varepsilon_0 = \min(\max(\varepsilon, 0), 1/2)$. -/
noncomputable def subCondSigma (ε : ℝ) : ℝ :=
  let ε₀ := min (max ε 0) (1 / 2)
  if ε₀ = 0 then 0 else ((2 ^ 50 : ℝ) * (Real.log (16 / ε₀)) ^ 4)⁻¹

lemma subCondSigma_def (ε : ℝ) :
    subCondSigma ε =
      let ε₀ := min (max ε 0) (1 / 2)
      if ε₀ = 0 then 0 else ((2 ^ 50 : ℝ) * (Real.log (16 / ε₀)) ^ 4)⁻¹ := by rfl

lemma subCondSigma_eq_of_pos_le_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    subCondSigma ε = ((2 ^ 50 : ℝ) * (Real.log (16 / ε)) ^ 4)⁻¹ := by
  rw [subCondSigma_def]; dsimp only
  have hε₀ : min (max ε 0) (1 / 2) = ε := by rw [max_eq_left hε0.le, min_eq_left hε1]
  simp only [hε₀, hε0.ne', ↓reduceIte]

lemma subCondSigma_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    0 < subCondSigma ε ∧ subCondSigma ε ≤ (2 ^ 50 : ℝ)⁻¹ ∧ subCondSigma ε ≤ 1 / 4 := by
  rw [subCondSigma_eq_of_pos_le_half hε0 hε1]
  have h32 : (32 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hlog3 : (3 : ℝ) ≤ Real.log (16 / ε) := three_le_log_of_ge_32 h32
  have hpow1 : (1 : ℝ) ≤ (Real.log (16 / ε)) ^ 4 := one_le_pow₀ (by linarith)
  have hpos : 0 < ((2 ^ 50 : ℝ) * (Real.log (16 / ε)) ^ 4)⁻¹ := by positivity
  have hle50 : ((2 ^ 50 : ℝ) * (Real.log (16 / ε)) ^ 4)⁻¹ ≤ (2 ^ 50 : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) hpow1)
  exact ⟨hpos, hle50, hle50.trans (by norm_num)⟩

lemma subCondSigma_nonneg (ε : ℝ) : 0 ≤ subCondSigma ε := by
  rw [subCondSigma_def]; dsimp only
  split_ifs with h0
  · exact le_rfl
  · have hε₀_pos : 0 < min (max ε 0) (1 / 2) :=
      lt_of_le_of_ne (le_min (le_max_right ε 0) (by norm_num)) (Ne.symm h0)
    have hε₀_le : min (max ε 0) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have h32 : (32 : ℝ) ≤ 16 / min (max ε 0) (1 / 2) := by rw [le_div_iff₀ hε₀_pos]; linarith
    have hlog3 := three_le_log_of_ge_32 h32
    positivity

lemma subCondSigma_le_quarter (ε : ℝ) : subCondSigma ε ≤ 1 / 4 := by
  rw [subCondSigma_def]; dsimp only
  split_ifs with h0
  · norm_num
  · have hε₀_pos : 0 < min (max ε 0) (1 / 2) :=
      lt_of_le_of_ne (le_min (le_max_right ε 0) (by norm_num)) (Ne.symm h0)
    have hε₀_le : min (max ε 0) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have h32 : (32 : ℝ) ≤ 16 / min (max ε 0) (1 / 2) := by rw [le_div_iff₀ hε₀_pos]; linarith
    have hlog3 := three_le_log_of_ge_32 h32
    have hpow1 : (1 : ℝ) ≤ (Real.log (16 / min (max ε 0) (1 / 2))) ^ 4 :=
      one_le_pow₀ (by linarith)
    exact (inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) hpow1)).trans
      (by norm_num)

lemma subCondSigma_le_one (ε : ℝ) : subCondSigma ε ≤ 1 :=
  (subCondSigma_le_quarter ε).trans (by norm_num)

private noncomputable def subCondL1 (n m_max : ℕ) (ε : ℝ) : ℝ :=
  let ε₀ := min (max ε 0) (1 / 2)
  let σ := subCondSigma ε
  (2 ^ 43 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) *
    (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε₀) + 1) ^ 7 / (σ * ε₀)

private noncomputable def subCondJ1 (n m_max : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 ⌈4 * subCondL1 n m_max ε⌉₊

private noncomputable def subCondS1 (n m_max : ℕ) (ε : ℝ) (j : ℕ) : ℕ :=
  ⌈16 * subCondL1 n m_max ε * (subCondJ1 n m_max ε : ℝ) / (2 : ℝ) ^ (j + 1)⌉₊

private noncomputable def subCondR1 (n m_max : ℕ) (ε : ℝ) : ℕ :=
  let J₁ := subCondJ1 n m_max ε
  let S₁ := ∑ j : Fin J₁, subCondS1 n m_max ε j.1
  ⌈9 * Real.log (24 * ((S₁ : ℝ) + 1))⌉₊

/-- Number of dyadic TV scales searched in Loop 2 of `subCondUniAlg`. -/
noncomputable def subCondJ2 (ε : ℝ) : ℕ :=
  let ε₀ := min (max ε 0) (1 / 2)
  Nat.clog 2 ⌈8 / ε₀⌉₊

/-- Number of random-restriction trials at Loop 2 dyadic scale `j`. -/
noncomputable def subCondS2 (ε : ℝ) (j : ℕ) : ℕ :=
  let ε₀ := min (max ε 0) (1 / 2)
  ⌈64 * (subCondJ2 ε : ℝ) / (ε₀ * (2 : ℝ) ^ (j + 1))⌉₊

/-- Majority-vote amplification half-count for Loop 2 recursive calls. -/
noncomputable def subCondR2 (ε : ℝ) : ℕ :=
  let J₂ := subCondJ2 ε
  let S₂ := ∑ j : Fin J₂, subCondS2 ε j.1
  ⌈9 * Real.log (24 * ((S₂ : ℝ) + 1))⌉₊

lemma subCondJ2_def (ε : ℝ) :
    subCondJ2 ε = Nat.clog 2 ⌈8 / min (max ε 0) (1 / 2)⌉₊ := by rfl

lemma subCondS2_def (ε : ℝ) (j : ℕ) :
    subCondS2 ε j =
      ⌈64 * (subCondJ2 ε : ℝ) / (min (max ε 0) (1 / 2) * (2 : ℝ) ^ (j + 1))⌉₊ := by rfl

lemma subCondR2_def (ε : ℝ) :
    subCondR2 ε =
      ⌈9 * Real.log (24 * (((∑ j : Fin (subCondJ2 ε), subCondS2 ε j.1 : ℕ) : ℝ) + 1))⌉₊ := by
  rfl

private lemma subCond_loop1_L1_J1_bounds {n m_max : ℕ} (hn1 : 1 ≤ n) (hm2 : 2 ≤ m_max)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let L₁ := subCondL1 n m_max ε
    let J₁ := subCondJ1 n m_max ε
    let L := Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1
    let X := (n : ℝ) * (m_max : ℝ) / ε
    1 ≤ L₁ ∧ 2 ≤ L ∧ L ≤ X ∧
      L₁ ≤ (2 ^ 113 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) / ε * L ^ 11 ∧
      L₁ ≤ (2 ^ 113 : ℝ) * X ^ 19 ∧
      2 ≤ J₁ ∧ (2 : ℝ) ^ J₁ < 10 * L₁ ∧ (J₁ : ℝ) ≤ 256 * L ∧
      (J₁ : ℝ) ≤ L₁ / √(n : ℝ) := by
  intro L₁ J₁ L X
  have hε₀ : min (max ε 0) (1 / 2) = ε := by rw [max_eq_left hε0.le, min_eq_left hε1]
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hm_r : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm2
  have hsqrt_n1 : 1 ≤ √(n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_r
  have hsqrt_n_pos : 0 < √(n : ℝ) := by linarith
  have hσ_eq := subCondSigma_eq_of_pos_le_half hε0 hε1
  have hX4 : 4 ≤ X := by dsimp [X]; rw [le_div_iff₀ hε0]; nlinarith
  have hXpos : 0 < X := by linarith
  have hlogX1 : 1 ≤ Real.log X := by
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [half_le_log_two]
    exact h4.trans (Real.log_le_log (by norm_num) hX4)
  have hL2 : 2 ≤ L := by change 2 ≤ Real.log X + 1; linarith
  have hLpos : 0 < L := by linarith
  have hL_le_X : L ≤ X := by
    have := Real.log_le_sub_one_of_pos hXpos; change Real.log X + 1 ≤ X; linarith
  have hlog8_le : Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1 ≤ 3 * L := by
    have hmul : 8 * (n : ℝ) * (m_max : ℝ) / ε = 8 * X := by dsimp [X]; ring
    rw [hmul, Real.log_mul (by norm_num) hXpos.ne']
    have h8 : Real.log 8 ≤ 3 := log_le_of_le_pow_two (by norm_num) (by norm_num)
    change Real.log 8 + Real.log X + 1 ≤ 3 * (Real.log X + 1); linarith
  have hlog8_ge1 : 1 ≤ Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1 := by
    have hge1 : 1 ≤ 8 * (n : ℝ) * (m_max : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
    linarith [Real.log_nonneg hge1]
  have h1X : 1 / ε ≤ X := by
    dsimp [X]; exact div_le_div_of_nonneg_right (by nlinarith) hε0.le
  have hlog16_le : Real.log (16 / ε) ≤ 4 * L := by
    have hmul : 16 / ε = 16 * (1 / ε) := by ring
    rw [hmul, Real.log_mul (by norm_num) (by positivity)]
    have h16 : Real.log 16 ≤ 4 := log_le_of_le_pow_two (by norm_num) (by norm_num)
    have hle := Real.log_le_log (by positivity) h1X
    change Real.log 16 + Real.log (1 / ε) ≤ 4 * (Real.log X + 1); linarith
  have hlog16_ge3 : 3 ≤ Real.log (16 / ε) :=
    three_le_log_of_ge_32 (by rw [le_div_iff₀ hε0]; linarith)
  have hL1_eq : L₁ = (2 ^ 93 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) / ε *
      (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7 * (Real.log (16 / ε)) ^ 4 := by
    dsimp [L₁, subCondL1]; rw [hε₀, hσ_eq]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hL1_ge1 : 1 ≤ L₁ := by
    rw [hL1_eq]
    have h1 : (1 : ℝ) ≤ (m_max : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7 :=
      one_le_pow₀ hlog8_ge1
    have h3 : (1 : ℝ) ≤ (Real.log (16 / ε)) ^ 4 := one_le_pow₀ (by linarith)
    have h4 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    have h293 : (1 : ℝ) ≤ (2 ^ 93 : ℝ) := one_le_pow₀ (by norm_num)
    have ha := one_le_mul_of_one_le_of_one_le h293 h1
    have hb := one_le_mul_of_one_le_of_one_le ha hsqrt_n1
    have hc : (1 : ℝ) ≤ (2 ^ 93 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) / ε := by
      rw [div_eq_mul_inv]; exact one_le_mul_of_one_le_of_one_le hb (by simpa [one_div] using h4)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc h2) h3
  have hL1_ub : L₁ ≤ (2 ^ 113 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) / ε * L ^ 11 := by
    rw [hL1_eq]
    have hp7 : (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7 ≤ (3 * L) ^ 7 :=
      pow_le_pow_left₀ (by linarith) hlog8_le 7
    have hp4 : (Real.log (16 / ε)) ^ 4 ≤ (4 * L) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hlog16_le 4
    have hprod : (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7 * (Real.log (16 / ε)) ^ 4 ≤
        (3 ^ 7 * 4 ^ 4 : ℝ) * L ^ 11 :=
      (mul_le_mul hp7 hp4 (by positivity) (by positivity)).trans_eq (by ring)
    have hconst : (2 ^ 93 : ℝ) * (3 ^ 7 * 4 ^ 4 : ℝ) ≤ (2 ^ 113 : ℝ) := by norm_num
    calc (2 ^ 93 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) / ε *
            (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7 * (Real.log (16 / ε)) ^ 4
        = ((2 ^ 93 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) / ε) *
            ((Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7 * (Real.log (16 / ε)) ^ 4) := by
          ring
      _ ≤ ((2 ^ 93 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) / ε) * ((3 ^ 7 * 4 ^ 4 : ℝ) * L ^ 11) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = ((2 ^ 93 : ℝ) * (3 ^ 7 * 4 ^ 4 : ℝ)) *
            ((m_max : ℝ) ^ 6 * √(n : ℝ) / ε * L ^ 11) := by ring
      _ ≤ (2 ^ 113 : ℝ) * ((m_max : ℝ) ^ 6 * √(n : ℝ) / ε * L ^ 11) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = (2 ^ 113 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) / ε * L ^ 11 := by ring
  obtain ⟨hJ1_ge2, hpowJ1_lt, hJ1_log⟩ := clog_ceil_four_mul_bounds hL1_ge1
  change 2 ≤ J₁ at hJ1_ge2
  change (2 : ℝ) ^ J₁ < 10 * L₁ at hpowJ1_lt
  change (J₁ : ℝ) ≤ 2 * Real.log (5 * L₁) + 1 at hJ1_log
  have hm_le_X : (m_max : ℝ) ≤ X := by dsimp [X]; rw [le_div_iff₀ hε0]; nlinarith
  have hsqn_le_X : √(n : ℝ) ≤ X := by
    have h1 : √(n : ℝ) ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have h2 : (n : ℝ) ≤ X := by dsimp [X]; rw [le_div_iff₀ hε0]; nlinarith
    linarith
  have hL1_le_X19 : L₁ ≤ (2 ^ 113 : ℝ) * X ^ 19 := by
    refine hL1_ub.trans ?_
    have h1 : (m_max : ℝ) ^ 6 ≤ X ^ 6 := pow_le_pow_left₀ (by positivity) hm_le_X 6
    have h2 : L ^ 11 ≤ X ^ 11 := pow_le_pow_left₀ (by positivity) hL_le_X 11
    calc (2 ^ 113 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) / ε * L ^ 11
        = (2 ^ 113 : ℝ) * ((m_max : ℝ) ^ 6 * (√(n : ℝ) * ((1 / ε) * L ^ 11))) := by ring
      _ ≤ (2 ^ 113 : ℝ) * (X ^ 6 * (X * (X * X ^ 11))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 (mul_le_mul hsqn_le_X
            (mul_le_mul h1X h2 (by positivity) (by positivity))
            (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity)
      _ = (2 ^ 113 : ℝ) * X ^ 19 := by ring
  have hJ1_ub : (J₁ : ℝ) ≤ 256 * L := by
    have h5L1 : 5 * L₁ ≤ (2 ^ 116 : ℝ) * X ^ 19 := by
      have h1 := mul_le_mul_of_nonneg_left hL1_le_X19 (by norm_num : (0 : ℝ) ≤ 5)
      have h2 : (5 : ℝ) * (2 ^ 113 : ℝ) ≤ (2 ^ 116 : ℝ) := by norm_num
      exact h1.trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (by positivity))
    have hlog5 : Real.log (5 * L₁) ≤ 116 + 19 * Real.log X := by
      have h1 := Real.log_le_log (by positivity) h5L1
      rw [Real.log_mul (by positivity : (2 ^ 116 : ℝ) ≠ 0) (by positivity),
        Real.log_pow, Real.log_pow] at h1
      push_cast at h1; nlinarith [log_two_le_one]
    change (J₁ : ℝ) ≤ 256 * (Real.log X + 1)
    linarith
  have hJ1_le_L1_div : (J₁ : ℝ) ≤ L₁ / √(n : ℝ) := by
    have hL_le_L8 : L ≤ Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1 := by
      have h1 : X ≤ 8 * (n : ℝ) * (m_max : ℝ) / ε := by
        have heq : 8 * (n : ℝ) * (m_max : ℝ) / ε = 8 * X := by dsimp [X]; ring
        rw [heq]; linarith
      change Real.log X + 1 ≤ _; linarith [Real.log_le_log hXpos h1]
    have hL_le_pow7 : L ≤ (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7 :=
      hL_le_L8.trans (le_self_pow₀ hlog8_ge1 (by norm_num))
    have hdiv_eq : L₁ / √(n : ℝ) = (2 ^ 93 : ℝ) * (m_max : ℝ) ^ 6 / ε *
        (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7 * (Real.log (16 / ε)) ^ 4 := by
      rw [hL1_eq]; field_simp [hsqrt_n_pos.ne']
    rw [hdiv_eq]
    have h1 : (1 : ℝ) ≤ (m_max : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    have h3 : (1 : ℝ) ≤ (Real.log (16 / ε)) ^ 4 := one_le_pow₀ (by linarith)
    have h4 : (2 ^ 93 : ℝ) ≤ (2 ^ 93 : ℝ) * (m_max : ℝ) ^ 6 / ε := by
      have ha : (2 ^ 93 : ℝ) ≤ (2 ^ 93 : ℝ) * (m_max : ℝ) ^ 6 :=
        le_mul_of_one_le_right (by positivity) h1
      rw [div_eq_mul_inv]
      exact ha.trans (le_mul_of_one_le_right (by positivity) (by simpa [one_div] using h2))
    have h5 : (2 ^ 93 : ℝ) * L ≤ (2 ^ 93 : ℝ) * (m_max : ℝ) ^ 6 / ε *
        (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7 :=
      mul_le_mul h4 hL_le_pow7 hLpos.le (by positivity)
    have h6 : (2 ^ 93 : ℝ) * L ≤ (2 ^ 93 : ℝ) * (m_max : ℝ) ^ 6 / ε *
        (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7 * (Real.log (16 / ε)) ^ 4 :=
      h5.trans (le_mul_of_one_le_right (by positivity) h3)
    have h256 : (256 : ℝ) * L ≤ (2 ^ 93 : ℝ) * L :=
      mul_le_mul_of_nonneg_right (by norm_num) hLpos.le
    exact (hJ1_ub.trans h256).trans h6
  exact ⟨hL1_ge1, hL2, hL_le_X, hL1_ub, hL1_le_X19, hJ1_ge2, hpowJ1_lt, hJ1_ub, hJ1_le_L1_div⟩

private lemma subCond_loop1_S1_r1_bounds {n m_max : ℕ} (hn1 : 1 ≤ n) (hm2 : 2 ≤ m_max)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let L₁ := subCondL1 n m_max ε
    let J₁ := subCondJ1 n m_max ε
    let S₁ := ∑ j : Fin J₁, subCondS1 n m_max ε j.1
    let r₁ := subCondR1 n m_max ε
    let L := Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1
    (∀ j : Fin J₁, (subCondS1 n m_max ε j.1 : ℝ) ≤
      32 * L₁ * (J₁ : ℝ) / (2 : ℝ) ^ (j.1 + 1)) ∧
    (S₁ : ℝ) ≤ 32 * L₁ * (J₁ : ℝ) ∧
    (2 * (r₁ : ℝ) + 1) ≤ (2 ^ 12 : ℝ) * L ∧
    Real.exp (-(2 * (r₁ : ℝ) + 1) / 18) ≤ (24 * ((S₁ : ℝ) + 1))⁻¹ := by
  intro L₁ J₁ S₁ r₁ L
  let X := (n : ℝ) * (m_max : ℝ) / ε
  obtain ⟨hL1_ge1, hL2, hL_le_X, _, hL1_le_X19, hJ1_ge2, hpowJ1_lt, hJ1_ub, _⟩ :=
    subCond_loop1_L1_J1_bounds hn1 hm2 hε0 hε1
  have hXpos : 0 < X := by linarith
  have hs1_ub (j : Fin J₁) : (subCondS1 n m_max ε j.1 : ℝ) ≤
      32 * L₁ * (J₁ : ℝ) / (2 : ℝ) ^ (j.1 + 1) := by
    dsimp [subCondS1]
    let x := 16 * L₁ * (J₁ : ℝ) / (2 : ℝ) ^ (j.1 + 1)
    have hpow_le : (2 : ℝ) ^ (j.1 + 1) ≤ (2 : ℝ) ^ J₁ := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) j.2
    have h1_le_x : 1 ≤ x := by
      dsimp [x]; rw [le_div_iff₀ (by positivity)]
      have hJ1_r : (2 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast hJ1_ge2
      nlinarith
    have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ x)
    linarith [show 32 * L₁ * (J₁ : ℝ) / (2 : ℝ) ^ (j.1 + 1) = 2 * x by dsimp [x]; ring]
  have hS1_ub : (S₁ : ℝ) ≤ 32 * L₁ * (J₁ : ℝ) := by
    have hsum_cast : (S₁ : ℝ) = ∑ j : Fin J₁, (subCondS1 n m_max ε j.1 : ℝ) := by
      dsimp [S₁]; push_cast; rfl
    have hsum1 : ∑ j : Fin J₁, (2 : ℝ)⁻¹ ^ (j.1 + 1) ≤ 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1))]
      exact sum_inv_pow_two_le_one J₁
    rw [hsum_cast]
    calc ∑ j : Fin J₁, (subCondS1 n m_max ε j.1 : ℝ)
        ≤ ∑ j : Fin J₁, (32 * L₁ * (J₁ : ℝ)) * (2 : ℝ)⁻¹ ^ (j.1 + 1) :=
          Finset.sum_le_sum fun j _ ↦ (hs1_ub j).trans_eq (by rw [inv_pow]; ring)
      _ = (32 * L₁ * (J₁ : ℝ)) * ∑ j : Fin J₁, (2 : ℝ)⁻¹ ^ (j.1 + 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 32 * L₁ * (J₁ : ℝ) :=
          (mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq (mul_one _)
  have hr1_ub : 2 * (r₁ : ℝ) + 1 ≤ (2 ^ 12 : ℝ) * L := by
    have hJ1_r : (2 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast hJ1_ge2
    have hS1_1 : (S₁ : ℝ) + 1 ≤ 33 * L₁ * (J₁ : ℝ) := by nlinarith
    have hJ1_X : (J₁ : ℝ) ≤ 256 * X := hJ1_ub.trans (by linarith)
    have h24S : 24 * ((S₁ : ℝ) + 1) ≤ (2 ^ 131 : ℝ) * X ^ 20 := by
      have hprod := mul_le_mul hL1_le_X19 hJ1_X (Nat.cast_nonneg J₁) (by positivity)
      calc 24 * ((S₁ : ℝ) + 1) ≤ 24 * (33 * (L₁ * (J₁ : ℝ))) := by linarith
        _ ≤ 24 * (33 * (((2 ^ 113 : ℝ) * X ^ 19) * (256 * X))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 33))
              (by norm_num : (0 : ℝ) ≤ 24)
        _ = (24 * 33 * 256 * (2 ^ 113 : ℝ)) * X ^ 20 := by ring
        _ ≤ (2 ^ 131 : ℝ) * X ^ 20 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hlogS : Real.log (24 * ((S₁ : ℝ) + 1)) ≤ 131 + 20 * Real.log X := by
      have h1 := Real.log_le_log (by positivity) h24S
      rw [Real.log_mul (by positivity : (2 ^ 131 : ℝ) ≠ 0) (by positivity),
        Real.log_pow, Real.log_pow] at h1
      push_cast at h1; nlinarith [log_two_le_one]
    have hr1_lt : (r₁ : ℝ) < 9 * Real.log (24 * ((S₁ : ℝ) + 1)) + 1 := by
      dsimp [r₁, subCondR1]
      exact Nat.ceil_lt_add_one (mul_nonneg (by norm_num)
        (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (S₁ : ℝ) from Nat.cast_nonneg S₁])))
    change 2 * (r₁ : ℝ) + 1 ≤ (2 ^ 12 : ℝ) * (Real.log X + 1)
    linarith
  have hexp_r1 : Real.exp (-(2 * (r₁ : ℝ) + 1) / 18) ≤ (24 * ((S₁ : ℝ) + 1))⁻¹ := by
    have hr1_ge : 9 * Real.log (24 * ((S₁ : ℝ) + 1)) ≤ (r₁ : ℝ) := by
      dsimp [r₁, subCondR1]; exact Nat.le_ceil _
    calc Real.exp (-(2 * (r₁ : ℝ) + 1) / 18) ≤ Real.exp (-Real.log (24 * ((S₁ : ℝ) + 1))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (24 * ((S₁ : ℝ) + 1))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  exact ⟨hs1_ub, hS1_ub, hr1_ub, hexp_r1⟩

/-- Quantitative parameter bounds for Loop 2 of `subCondUniAlg`. -/
lemma subCond_loop2_param_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let J₂ := subCondJ2 ε
    let S₂ := ∑ j : Fin J₂, subCondS2 ε j.1
    let r₂ := subCondR2 ε
    let L16 := Real.log (16 / ε)
    3 ≤ L16 ∧ 2 ≤ J₂ ∧ (2 : ℝ) ^ J₂ < 20 / ε ∧ (J₂ : ℝ) ≤ 4 * L16 ∧
      (∀ j : Fin J₂, (subCondS2 ε j.1 : ℝ) ≤ 128 * (J₂ : ℝ) / (ε * (2 : ℝ) ^ (j.1 + 1))) ∧
      (S₂ : ℝ) ≤ 128 * (J₂ : ℝ) / ε ∧
      (2 * (r₂ : ℝ) + 1) ≤ 128 * L16 ∧
      Real.exp (-(2 * (r₂ : ℝ) + 1) / 18) ≤ (24 * ((S₂ : ℝ) + 1))⁻¹ := by
  intro J₂ S₂ r₂ L16
  have hε₀ : min (max ε 0) (1 / 2) = ε := by rw [max_eq_left hε0.le, min_eq_left hε1]
  have h32 : (32 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hL16_ge3 : 3 ≤ L16 := three_le_log_of_ge_32 h32
  have hA2 : (1 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hJ2_eq : J₂ = Nat.clog 2 ⌈4 * (2 / ε)⌉₊ := by
    dsimp [J₂, subCondJ2]; rw [hε₀]; congr 2; ring
  obtain ⟨hJ2_ge2, hpowJ2_lt, hJ2_log⟩ := clog_ceil_four_mul_bounds hA2
  rw [← hJ2_eq] at hJ2_ge2 hpowJ2_lt hJ2_log
  have hpowJ2_20 : (2 : ℝ) ^ J₂ < 20 / ε := by
    linarith [show 10 * (2 / ε) = 20 / ε by ring]
  have hJ2_ub : (J₂ : ℝ) ≤ 4 * L16 := by
    have h10_le : 5 * (2 / ε) ≤ 16 / ε := by
      rw [show 5 * (2 / ε) = 10 / ε by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hε0.le
    have hlog_le := Real.log_le_log (by positivity) h10_le
    linarith
  have hs2_ub (j : Fin J₂) : (subCondS2 ε j.1 : ℝ) ≤
      128 * (J₂ : ℝ) / (ε * (2 : ℝ) ^ (j.1 + 1)) := by
    dsimp [subCondS2]; rw [hε₀]
    let x := 64 * (J₂ : ℝ) / (ε * (2 : ℝ) ^ (j.1 + 1))
    have hpow_le : (2 : ℝ) ^ (j.1 + 1) ≤ (2 : ℝ) ^ J₂ := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) j.2
    have h1_le_x : 1 ≤ x := by
      dsimp [x]; rw [le_div_iff₀ (by positivity)]
      have hJ2_r : (2 : ℝ) ≤ (J₂ : ℝ) := by exact_mod_cast hJ2_ge2
      have hprod : ε * (2 : ℝ) ^ (j.1 + 1) < 20 := by
        calc ε * (2 : ℝ) ^ (j.1 + 1) ≤ ε * (2 : ℝ) ^ J₂ :=
              mul_le_mul_of_nonneg_left hpow_le hε0.le
          _ < ε * (20 / ε) := mul_lt_mul_of_pos_left hpowJ2_20 hε0
          _ = 20 := by field_simp [hε0.ne']
      nlinarith
    have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ x)
    linarith [show 128 * (J₂ : ℝ) / (ε * (2 : ℝ) ^ (j.1 + 1)) = 2 * x by dsimp [x]; ring]
  have hS2_ub : (S₂ : ℝ) ≤ 128 * (J₂ : ℝ) / ε := by
    have hsum_cast : (S₂ : ℝ) = ∑ j : Fin J₂, (subCondS2 ε j.1 : ℝ) := by
      dsimp [S₂]; push_cast; rfl
    have hsum1 : ∑ j : Fin J₂, (2 : ℝ)⁻¹ ^ (j.1 + 1) ≤ 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1))]
      exact sum_inv_pow_two_le_one J₂
    rw [hsum_cast]
    calc ∑ j : Fin J₂, (subCondS2 ε j.1 : ℝ)
        ≤ ∑ j : Fin J₂, (128 * (J₂ : ℝ) / ε) * (2 : ℝ)⁻¹ ^ (j.1 + 1) :=
          Finset.sum_le_sum fun j _ ↦ (hs2_ub j).trans_eq (by rw [inv_pow]; ring)
      _ = (128 * (J₂ : ℝ) / ε) * ∑ j : Fin J₂, (2 : ℝ)⁻¹ ^ (j.1 + 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 128 * (J₂ : ℝ) / ε :=
          (mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq (mul_one _)
  have hr2_ub : 2 * (r₂ : ℝ) + 1 ≤ 128 * L16 := by
    have hJ2_r : (2 : ℝ) ≤ (J₂ : ℝ) := by exact_mod_cast hJ2_ge2
    have hS2_1 : (S₂ : ℝ) + 1 ≤ 129 * (J₂ : ℝ) / ε := by
      have h1 : (1 : ℝ) ≤ (J₂ : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
      linarith [show 129 * (J₂ : ℝ) / ε = 128 * (J₂ : ℝ) / ε + (J₂ : ℝ) / ε by ring]
    have hL16_le : L16 ≤ 16 / ε := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 16 / ε)
      dsimp [L16]; linarith
    have h24S : 24 * ((S₂ : ℝ) + 1) ≤ (16 / ε) ^ 6 := by
      have h32_4 : (1048576 : ℝ) ≤ (16 / ε) ^ 4 := by
        calc (1048576 : ℝ) = (32 : ℝ) ^ 4 := by norm_num
          _ ≤ (16 / ε) ^ 4 := pow_le_pow_left₀ (by norm_num) h32 4
      calc 24 * ((S₂ : ℝ) + 1) ≤ 24 * (129 * (4 * L16) / ε) := by
            have h1 := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hJ2_ub (by norm_num : (0 : ℝ) ≤ 129)) hε0.le)
              (by norm_num : (0 : ℝ) ≤ 24)
            linarith
        _ ≤ 24 * (129 * (4 * (16 / ε)) / ε) := by
            have h1 := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hL16_le (by norm_num : (0 : ℝ) ≤ 4))
                (by norm_num : (0 : ℝ) ≤ 129)) hε0.le
            linarith
        _ = 774 * (16 / ε) ^ 2 := by ring
        _ ≤ (16 / ε) ^ 4 * (16 / ε) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (16 / ε) ^ 6 := by ring
    have hlogS : Real.log (24 * ((S₂ : ℝ) + 1)) ≤ 6 * L16 := by
      have h1 := Real.log_le_log (by positivity) h24S
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have hr2_lt : (r₂ : ℝ) < 9 * Real.log (24 * ((S₂ : ℝ) + 1)) + 1 := by
      dsimp [r₂, subCondR2]
      exact Nat.ceil_lt_add_one (mul_nonneg (by norm_num)
        (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (S₂ : ℝ) from Nat.cast_nonneg S₂])))
    linarith
  have hexp_r2 : Real.exp (-(2 * (r₂ : ℝ) + 1) / 18) ≤ (24 * ((S₂ : ℝ) + 1))⁻¹ := by
    have hr2_ge : 9 * Real.log (24 * ((S₂ : ℝ) + 1)) ≤ (r₂ : ℝ) := by
      dsimp [r₂, subCondR2]; exact Nat.le_ceil _
    calc Real.exp (-(2 * (r₂ : ℝ) + 1) / 18) ≤ Real.exp (-Real.log (24 * ((S₂ : ℝ) + 1))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (24 * ((S₂ : ℝ) + 1))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  exact ⟨hL16_ge3, hJ2_ge2, hpowJ2_20, hJ2_ub, hs2_ub, hS2_ub, hr2_ub, hexp_r2⟩

end Parameters

/-! ### 3. Loop 1 construction and analysis -/

section Loop1Analysis

private noncomputable def subCondLoop1Single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (ε : ℝ) (j : ℕ) : SubcubeAlg m :=
  let n := Fintype.card ι
  let m_max := maxSide m
  let σ := subCondSigma ε
  let r₁ := subCondR1 n m_max ε
  SubcubeAlg.sampleRandRestriction σ (subCondSigma_nonneg ε) (subCondSigma_le_one ε) fun ρ ↦
    if _hguard : 0 < (stars ρ).card ∧ n ≤ 2 ^ (2 * (j + 1)) * (stars ρ).card then
      let δ' : ℝ := (2 : ℝ)⁻¹ ^ (j + 1) * √((n : ℝ) / ((stars ρ).card : ℝ))
      SubcubeAlg.majorityVote r₁
        (SubcubeAlg.ofSampleAlg ρ (projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ'))
    else .ret true

/-- Loop 1 bias-detection subroutine of Algorithm 1 (`\label{algo:subconduni}`, `main.tex:454-466`).
Samples random restrictions `ρ ~ D_σ(p)` at each dyadic bias scale `2^{-(j+1)}` and invokes
majority-amplified `projectedTestMeanAlg` with rescaled threshold `2^{-(j+1)} √(n / |stars ρ|)`. -/
noncomputable def subCondLoop1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (ε : ℝ) : SubcubeAlg m :=
  let n := Fintype.card ι
  let m_max := maxSide m
  SubcubeAlg.allFin (subCondJ1 n m_max ε) fun j ↦
    SubcubeAlg.allFin (subCondS1 n m_max ε j.1) fun _ ↦
      subCondLoop1Single m ε j.1

private lemma subCondLoop1Single_queryCost_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (j : Fin (subCondJ1 (Fintype.card ι) (maxSide m) ε)) :
    ((subCondLoop1Single m ε j.1).queryCost : ℝ) ≤
      (2 ^ 32 : ℝ) * (maxSide m : ℝ) ^ 4 *
        (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / ε) + 1) ^ 2 *
        ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(Fintype.card ι : ℝ) + (2 : ℝ) ^ (j.1 + 1)) := by
  let n := Fintype.card ι
  let m_max := maxSide m
  let r₁ := subCondR1 n m_max ε
  let L := Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm2 : 2 ≤ m_max := two_le_maxSide m
  have hm_r : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm2
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  obtain ⟨_, hL2, _, _, _, _, _, _, _⟩ := subCond_loop1_L1_J1_bounds hn1 hm2 hε0 hε1
  obtain ⟨_, _, hr1_ub, _⟩ := subCond_loop1_S1_r1_bounds hn1 hm2 hε0 hε1
  have hlog12 : Real.log (12 * (n : ℝ) * (m_max : ℝ)) ≤ 4 * L := by
    have h1 : 12 * (n : ℝ) * (m_max : ℝ) ≤ 12 * ((n : ℝ) * (m_max : ℝ) / ε) := by
      have h1ε : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
      calc 12 * (n : ℝ) * (m_max : ℝ) = 12 * ((n : ℝ) * (m_max : ℝ)) * 1 := by ring
        _ ≤ 12 * ((n : ℝ) * (m_max : ℝ)) * (1 / ε) :=
            mul_le_mul_of_nonneg_left h1ε (by positivity)
        _ = 12 * ((n : ℝ) * (m_max : ℝ) / ε) := by ring
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num : (12 : ℝ) ≠ 0)
      (by positivity : ((n : ℝ) * (m_max : ℝ) / ε) ≠ 0)] at h2
    have h12 : Real.log 12 ≤ 4 := log_le_of_le_pow_two (by norm_num) (by norm_num)
    change Real.log (12 * (n : ℝ) * (m_max : ℝ)) ≤
      4 * (Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1)
    linarith
  have hbranch (ρ : Restriction m) :
      (((if _hguard : 0 < (stars ρ).card ∧ n ≤ 2 ^ (2 * (j.1 + 1)) * (stars ρ).card then
          let δ' : ℝ := (2 : ℝ)⁻¹ ^ (j.1 + 1) * √((n : ℝ) / ((stars ρ).card : ℝ))
          SubcubeAlg.majorityVote r₁
            (SubcubeAlg.ofSampleAlg ρ (projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ'))
        else SubcubeAlg.ret true).queryCost : ℕ) : ℝ) ≤
        (2 * (r₁ : ℝ) + 1) * 130000 * (m_max : ℝ) ^ 4 * (4 * L) *
          ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) := by
    split_ifs with hguard
    · have _ : Nonempty (stars ρ) :=
        Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hguard.1)
      let k := (stars ρ).card
      have hk_eq : Fintype.card (stars ρ) = k := Fintype.card_coe _
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hguard.1
      have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (stars ρ).card_le_univ
      let δ' : ℝ := (2 : ℝ)⁻¹ ^ (j.1 + 1) * √((n : ℝ) / (k : ℝ))
      have hδ'_pos : 0 < δ' := by dsimp [δ']; positivity
      have hδ'_le1 : δ' ≤ 1 := by
        dsimp [δ']
        have h1 : (n : ℝ) / (k : ℝ) ≤ ((2 : ℝ) ^ (j.1 + 1)) ^ 2 := by
          rw [div_le_iff₀ hk_pos, ← pow_mul, mul_comm (j.1 + 1) 2]
          exact_mod_cast hguard.2
        have h2 : √((n : ℝ) / (k : ℝ)) ≤ (2 : ℝ) ^ (j.1 + 1) :=
          (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
        calc (2 : ℝ)⁻¹ ^ (j.1 + 1) * √((n : ℝ) / (k : ℝ))
            ≤ (2 : ℝ)⁻¹ ^ (j.1 + 1) * (2 : ℝ) ^ (j.1 + 1) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (by positivity)]
      have hperf := (projectedTestMean_performance_of_le_one
        (m := fun i : stars ρ ↦ m i.1) hδ'_pos hδ'_le1).1
      have hmaj_nat : (SubcubeAlg.majorityVote r₁
          (SubcubeAlg.ofSampleAlg ρ
            (projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ'))).queryCost ≤
          (2 * r₁ + 1) * (projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ').sampleCost :=
        (SubcubeAlg.queryCost_majorityVote_le r₁ _).trans_eq
          (by rw [SubcubeAlg.queryCost_ofSampleAlg])
      have hmaj_r : (((SubcubeAlg.majorityVote r₁
          (SubcubeAlg.ofSampleAlg ρ
            (projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ'))).queryCost : ℕ) : ℝ) ≤
          (2 * (r₁ : ℝ) + 1) *
            ((projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ').sampleCost : ℝ) := by
        exact_mod_cast hmaj_nat
      have hm_sub : (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) ≤ (m_max : ℝ) := by
        exact_mod_cast maxSide_sub_le m (stars ρ)
      have hlog_sub : Real.log (12 * (Fintype.card (stars ρ) : ℝ) *
          (maxSide (fun i : stars ρ ↦ m i.1) : ℝ)) ≤ 4 * L := by
        have h1 : 12 * (Fintype.card (stars ρ) : ℝ) *
            (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) ≤ 12 * (n : ℝ) * (m_max : ℝ) := by
          rw [hk_eq]
          have hmul := mul_le_mul hk_le_n hm_sub (Nat.cast_nonneg _) hn_pos.le
          have := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 12)
          linarith
        have hpos : 0 < 12 * (Fintype.card (stars ρ) : ℝ) *
            (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) := by
          rw [hk_eq]
          have hm2s : (2 : ℝ) ≤ (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) := by
            exact_mod_cast two_le_maxSide _
          positivity
        exact (Real.log_le_log hpos h1).trans hlog12
      have hmax_le : max (1 / (δ' ^ 2 * √(Fintype.card (stars ρ) : ℝ))) (1 / δ') ≤
          (2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1) := by
        rw [hk_eq]
        have hterm1 : 1 / (δ' ^ 2 * √(k : ℝ)) ≤ (2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) := by
          have heq : 1 / (δ' ^ 2 * √(k : ℝ)) =
              (2 : ℝ) ^ (2 * (j.1 + 1)) * √(k : ℝ) / (n : ℝ) := by
            dsimp [δ']
            rw [mul_pow, ← pow_mul, mul_comm (j.1 + 1) 2, inv_pow,
              Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) / (k : ℝ))]
            have hsqk : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
            have h2pos : ((2 : ℝ) ^ (2 * (j.1 + 1))) ≠ 0 := by positivity
            field_simp [hn_pos.ne', hk_pos.ne', hsqk, h2pos]
            rw [Real.sq_sqrt hk_pos.le]
          rw [heq]
          have hsq_le : √(k : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt hk_le_n
          calc (2 : ℝ) ^ (2 * (j.1 + 1)) * √(k : ℝ) / (n : ℝ)
              ≤ (2 : ℝ) ^ (2 * (j.1 + 1)) * √(n : ℝ) / (n : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hn_pos.le
            _ = (2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) := by
                rw [eq_div_iff hsqrt_n_pos.ne', div_mul_eq_mul_div, mul_assoc,
                  Real.mul_self_sqrt hn_pos.le, mul_div_cancel_right₀ _ hn_pos.ne']
        have hterm2 : 1 / δ' ≤ (2 : ℝ) ^ (j.1 + 1) := by
          have heq : 1 / δ' = (2 : ℝ) ^ (j.1 + 1) * √((k : ℝ) / (n : ℝ)) := by
            dsimp [δ']
            rw [Real.sqrt_div hk_pos.le, Real.sqrt_div hn_pos.le, inv_pow]
            have hsqk : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
            have h2pos : ((2 : ℝ) ^ (j.1 + 1)) ≠ 0 := by positivity
            field_simp [hsqrt_n_pos.ne', hsqk, h2pos]
          rw [heq]
          have hle1 : √((k : ℝ) / (n : ℝ)) ≤ 1 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((div_le_one hn_pos).mpr hk_le_n)
          exact (mul_le_mul_of_nonneg_left hle1 (by positivity)).trans_eq (mul_one _)
        exact max_le (le_add_of_le_of_nonneg hterm1 (by positivity))
          (le_add_of_nonneg_of_le (by positivity) hterm2)
      have hlog_sub_nn : 0 ≤ Real.log (12 * (Fintype.card (stars ρ) : ℝ) *
          (maxSide (fun i : stars ρ ↦ m i.1) : ℝ)) := by
        apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ (Fintype.card (stars ρ) : ℝ) := by
          rw [hk_eq]; exact_mod_cast hguard.1
        have h2 : (2 : ℝ) ≤ (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) := by
          exact_mod_cast two_le_maxSide _
        nlinarith
      have hcost_sub : ((projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ').sampleCost : ℝ) ≤
          130000 * (m_max : ℝ) ^ 4 * (4 * L) *
            ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) := by
        refine hperf.trans ?_
        have hm4 : (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) ^ 4 ≤ (m_max : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hm_sub 4
        have h12 : 130000 * (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) ^ 4 *
            Real.log (12 * (Fintype.card (stars ρ) : ℝ) *
              (maxSide (fun i : stars ρ ↦ m i.1) : ℝ)) ≤
            130000 * (m_max : ℝ) ^ 4 * (4 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm4 (by norm_num)) hlog_sub hlog_sub_nn
            (by positivity)
        exact mul_le_mul h12 hmax_le (by positivity) (by positivity)
      exact hmaj_r.trans ((mul_le_mul_of_nonneg_left hcost_sub (by positivity)).trans_eq
        (by ring))
    · simp only [SubcubeAlg.queryCost_ret, Nat.cast_zero]; positivity
  have hnat : (subCondLoop1Single m ε j.1).queryCost ≤
      1 + univ.sup fun ρ : Restriction m ↦
        (if _hguard : 0 < (stars ρ).card ∧ n ≤ 2 ^ (2 * (j.1 + 1)) * (stars ρ).card then
          let δ' : ℝ := (2 : ℝ)⁻¹ ^ (j.1 + 1) * √((n : ℝ) / ((stars ρ).card : ℝ))
          SubcubeAlg.majorityVote r₁
            (SubcubeAlg.ofSampleAlg ρ (projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ'))
        else SubcubeAlg.ret true).queryCost :=
    SubcubeAlg.queryCost_sampleRandRestriction_le _ _ _ _
  have hsup_le : ((univ.sup fun ρ : Restriction m ↦
      (if _hguard : 0 < (stars ρ).card ∧ n ≤ 2 ^ (2 * (j.1 + 1)) * (stars ρ).card then
        let δ' : ℝ := (2 : ℝ)⁻¹ ^ (j.1 + 1) * √((n : ℝ) / ((stars ρ).card : ℝ))
        SubcubeAlg.majorityVote r₁
          (SubcubeAlg.ofSampleAlg ρ (projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ'))
      else SubcubeAlg.ret true).queryCost : ℕ) : ℝ) ≤
      (2 * (r₁ : ℝ) + 1) * 130000 * (m_max : ℝ) ^ 4 * (4 * L) *
        ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) := by
    obtain ⟨ρ₀, _, hρ₀⟩ := Finset.exists_mem_eq_sup (univ : Finset (Restriction m))
      ⟨allStarsRestriction, mem_univ _⟩ (fun ρ : Restriction m ↦
        (if _hguard : 0 < (stars ρ).card ∧ n ≤ 2 ^ (2 * (j.1 + 1)) * (stars ρ).card then
          let δ' : ℝ := (2 : ℝ)⁻¹ ^ (j.1 + 1) * √((n : ℝ) / ((stars ρ).card : ℝ))
          SubcubeAlg.majorityVote r₁
            (SubcubeAlg.ofSampleAlg ρ (projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ'))
        else SubcubeAlg.ret true).queryCost)
    rw [hρ₀]; exact hbranch ρ₀
  have hnat_r : ((subCondLoop1Single m ε j.1).queryCost : ℝ) ≤
      1 + (2 * (r₁ : ℝ) + 1) * 130000 * (m_max : ℝ) ^ 4 * (4 * L) *
        ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) := by
    have hcast : ((subCondLoop1Single m ε j.1).queryCost : ℝ) ≤
        1 + ((univ.sup fun ρ : Restriction m ↦
          (if _hguard : 0 < (stars ρ).card ∧ n ≤ 2 ^ (2 * (j.1 + 1)) * (stars ρ).card then
            let δ' : ℝ := (2 : ℝ)⁻¹ ^ (j.1 + 1) * √((n : ℝ) / ((stars ρ).card : ℝ))
            SubcubeAlg.majorityVote r₁
              (SubcubeAlg.ofSampleAlg ρ (projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ'))
          else SubcubeAlg.ret true).queryCost : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have h1_le_term : 1 ≤ (m_max : ℝ) ^ 4 * L ^ 2 *
      ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) := by
    have h1 : (1 : ℝ) ≤ (m_max : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (j.1 + 1) := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1) := by
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) by positivity]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h4
  have hcoef_le : (2 * (r₁ : ℝ) + 1) * 130000 * (m_max : ℝ) ^ 4 * (4 * L) *
      ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) ≤
      ((2 ^ 32 : ℝ) - 1) * (m_max : ℝ) ^ 4 * L ^ 2 *
        ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) := by
    calc (2 * (r₁ : ℝ) + 1) * 130000 * (m_max : ℝ) ^ 4 * (4 * L) *
            ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1))
        ≤ ((2 ^ 12 : ℝ) * L) * 130000 * (m_max : ℝ) ^ 4 * (4 * L) *
            ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) := by
          have hmul := mul_le_mul_of_nonneg_right hr1_ub
            (show (0 : ℝ) ≤ 130000 * (m_max : ℝ) ^ 4 * (4 * L) *
              ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) by positivity)
          linarith
      _ = (520000 * (2 ^ 12 : ℝ)) * ((m_max : ℝ) ^ 4 * L ^ 2 *
            ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1))) := by ring
      _ ≤ ((2 ^ 32 : ℝ) - 1) * ((m_max : ℝ) ^ 4 * L ^ 2 *
            ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1))) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ((2 ^ 32 : ℝ) - 1) * (m_max : ℝ) ^ 4 * L ^ 2 *
            ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) := by ring
  linarith

/-- Worst-case query cost bound for Loop 1 (`main.tex:1614`, corrected to `1 / ε^2`). -/
theorem subCondLoop1_queryCost_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ((subCondLoop1 m ε).queryCost : ℝ) ≤
      (2 : ℝ) ^ 276 * (maxSide m : ℝ) ^ 21 * √(Fintype.card ι : ℝ) / ε ^ 2 *
        (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / ε) + 1) ^ 25 := by
  let n := Fintype.card ι
  let m_max := maxSide m
  let L₁ := subCondL1 n m_max ε
  let J₁ := subCondJ1 n m_max ε
  let L := Real.log ((n : ℝ) * (m_max : ℝ) / ε) + 1
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hm2 : 2 ≤ m_max := two_le_maxSide m
  have hm_r : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm2
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  obtain ⟨hL1_ge1, hL2, _, hL1_ub, _, _, hpowJ1_lt, hJ1_ub, hJ1_le_L1_div⟩ :=
    subCond_loop1_L1_J1_bounds hn1 hm2 hε0 hε1
  obtain ⟨hs1_ub, _, _, _⟩ := subCond_loop1_S1_r1_bounds hn1 hm2 hε0 hε1
  have htotal_nat : (subCondLoop1 m ε).queryCost ≤
      ∑ j : Fin J₁, subCondS1 n m_max ε j.1 * (subCondLoop1Single m ε j.1).queryCost := by
    dsimp [subCondLoop1]
    refine (SubcubeAlg.queryCost_allFin_le J₁ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (SubcubeAlg.queryCost_allFin_le _ _).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  have htotal_r : ((subCondLoop1 m ε).queryCost : ℝ) ≤
      ∑ j : Fin J₁, (subCondS1 n m_max ε j.1 : ℝ) *
        ((subCondLoop1Single m ε j.1).queryCost : ℝ) := by exact_mod_cast htotal_nat
  have hsum_pow : ∑ j : Fin J₁, (2 : ℝ) ^ (j.1 + 1) ≤ 20 * L₁ := by
    calc ∑ j : Fin J₁, (2 : ℝ) ^ (j.1 + 1)
        = ∑ j ∈ Finset.range J₁, (2 : ℝ) ^ (j + 1) :=
          Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ) ^ (k + 1)) J₁
      _ ≤ 2 * (2 : ℝ) ^ J₁ := (sum_pow_two_succ_lt J₁).le
      _ ≤ 20 * L₁ := by linarith
  have hsum_AB :
      ∑ j : Fin J₁, (32 * L₁ * (J₁ : ℝ) / (2 : ℝ) ^ (j.1 + 1)) *
          ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) ≤
        (2 ^ 10 : ℝ) * L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ) := by
    have hpt (j : Fin J₁) :
        (32 * L₁ * (J₁ : ℝ) / (2 : ℝ) ^ (j.1 + 1)) *
            ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) =
          (32 * L₁ * (J₁ : ℝ) / √(n : ℝ)) * (2 : ℝ) ^ (j.1 + 1) + 32 * L₁ * (J₁ : ℝ) := by
      rw [show (2 : ℝ) ^ (2 * (j.1 + 1)) = (2 : ℝ) ^ (j.1 + 1) * (2 : ℝ) ^ (j.1 + 1) by
        rw [← pow_add, two_mul]]
      field_simp [hsqrt_n_pos.ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j.1 + 1))]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hA : (32 * L₁ * (J₁ : ℝ) / √(n : ℝ)) * ∑ j : Fin J₁, (2 : ℝ) ^ (j.1 + 1) ≤
        640 * L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ) := by
      calc _ ≤ (32 * L₁ * (J₁ : ℝ) / √(n : ℝ)) * (20 * L₁) :=
            mul_le_mul_of_nonneg_left hsum_pow (by positivity)
        _ = 640 * L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ) := by ring
    have hB : (J₁ : ℝ) * (32 * L₁ * (J₁ : ℝ)) ≤ 32 * L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ) := by
      calc (J₁ : ℝ) * (32 * L₁ * (J₁ : ℝ))
          ≤ (L₁ / √(n : ℝ)) * (32 * L₁ * (J₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right hJ1_le_L1_div (by positivity)
        _ = 32 * L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ) := by ring
    have hB' : 32 * L₁ * ((J₁ : ℝ) * (J₁ : ℝ)) = (J₁ : ℝ) * (32 * L₁ * (J₁ : ℝ)) := by ring
    have hnn : 0 ≤ L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ) := by positivity
    linarith [
      show (2 ^ 10 : ℝ) * L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ) =
        1024 * (L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ)) by ring,
      show 640 * L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ) =
        640 * (L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ)) by ring,
      show 32 * L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ) =
        32 * (L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ)) by ring]
  have hL1_sq : L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ) ≤
      (2 ^ 234 : ℝ) * (m_max : ℝ) ^ 12 * √(n : ℝ) / ε ^ 2 * L ^ 23 := by
    have hsq : L₁ ^ 2 ≤ ((2 ^ 113 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) / ε * L ^ 11) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hL1_ub 2
    have hsq_eq : ((2 ^ 113 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) / ε * L ^ 11) ^ 2 =
        (2 ^ 226 : ℝ) * (m_max : ℝ) ^ 12 * (n : ℝ) / ε ^ 2 * L ^ 22 := by
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    rw [hsq_eq] at hsq
    calc L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ)
        ≤ ((2 ^ 226 : ℝ) * (m_max : ℝ) ^ 12 * (n : ℝ) / ε ^ 2 * L ^ 22) * (256 * L) / √(n : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hsq hJ1_ub (Nat.cast_nonneg J₁) (by positivity)) hsqrt_n_pos.le
      _ = (2 ^ 234 : ℝ) * (m_max : ℝ) ^ 12 * ((n : ℝ) / √(n : ℝ)) / ε ^ 2 * L ^ 23 := by ring
      _ = (2 ^ 234 : ℝ) * (m_max : ℝ) ^ 12 * √(n : ℝ) / ε ^ 2 * L ^ 23 := by
          rw [Real.div_sqrt]
  have hm16 : (m_max : ℝ) ^ 16 ≤ (m_max : ℝ) ^ 21 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2pow : (2 : ℝ) ^ 32 * (2 : ℝ) ^ 10 * (2 : ℝ) ^ 234 = (2 : ℝ) ^ 276 := by
    rw [← pow_add, ← pow_add]
  calc ((subCondLoop1 m ε).queryCost : ℝ)
      ≤ ∑ j : Fin J₁, (32 * L₁ * (J₁ : ℝ) / (2 : ℝ) ^ (j.1 + 1)) *
          ((2 ^ 32 : ℝ) * (m_max : ℝ) ^ 4 * L ^ 2 *
            ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1))) :=
        htotal_r.trans (Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hs1_ub j) (subCondLoop1Single_queryCost_le m hε0 hε1 j)
            (Nat.cast_nonneg _) (by positivity))
    _ = ((2 ^ 32 : ℝ) * (m_max : ℝ) ^ 4 * L ^ 2) *
          ∑ j : Fin J₁, (32 * L₁ * (J₁ : ℝ) / (2 : ℝ) ^ (j.1 + 1)) *
            ((2 : ℝ) ^ (2 * (j.1 + 1)) / √(n : ℝ) + (2 : ℝ) ^ (j.1 + 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ((2 ^ 32 : ℝ) * (m_max : ℝ) ^ 4 * L ^ 2) *
          ((2 ^ 10 : ℝ) * (L₁ ^ 2 * (J₁ : ℝ) / √(n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hsum_AB.trans_eq (by ring)) (by positivity)
    _ ≤ ((2 ^ 32 : ℝ) * (m_max : ℝ) ^ 4 * L ^ 2) *
          ((2 ^ 10 : ℝ) * ((2 ^ 234 : ℝ) * (m_max : ℝ) ^ 12 * √(n : ℝ) / ε ^ 2 * L ^ 23)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1_sq (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ 32 * (2 : ℝ) ^ 10 * (2 : ℝ) ^ 234) *
          (m_max : ℝ) ^ 16 * √(n : ℝ) / ε ^ 2 * L ^ 25 := by
        set a : ℝ := (2 : ℝ) ^ 32; set b : ℝ := (2 : ℝ) ^ 10; set c : ℝ := (2 : ℝ) ^ 234
        ring
    _ = (2 : ℝ) ^ 276 * (m_max : ℝ) ^ 16 * √(n : ℝ) / ε ^ 2 * L ^ 25 := by rw [h2pow]
    _ ≤ (2 : ℝ) ^ 276 * (m_max : ℝ) ^ 21 * √(n : ℝ) / ε ^ 2 * L ^ 25 := by
        have h1 : (2 : ℝ) ^ 276 * (m_max : ℝ) ^ 16 ≤ (2 : ℝ) ^ 276 * (m_max : ℝ) ^ 21 :=
          mul_le_mul_of_nonneg_left hm16 (by positivity)
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
            (sq_nonneg ε)) (by positivity)

/-- Completeness of Loop 1: rejects `uniformPMF (Hypergrid m)` with probability at most `1 / 6`. -/
theorem subCondLoop1_rejectProb_uniform_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (m : ι → ℕ) [∀ i, NeZero (m i)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (subCondLoop1 m ε).rejectProb (uniformPMF (Hypergrid m)) ≤ 1 / 6 := by
  let n := Fintype.card ι
  let m_max := maxSide m
  let J₁ := subCondJ1 n m_max ε
  let S₁ := ∑ j : Fin J₁, subCondS1 n m_max ε j.1
  let r₁ := subCondR1 n m_max ε
  let u := uniformPMF (Hypergrid m)
  obtain ⟨_, _, _, hexp_r1⟩ :=
    subCond_loop1_S1_r1_bounds (Fintype.card_pos (α := ι)) (two_le_maxSide m) hε0 hε1
  have hsingle_rej (j : Fin J₁) :
      (subCondLoop1Single m ε j.1).rejectProb u ≤ Real.exp (-(2 * (r₁ : ℝ) + 1) / 18) := by
    dsimp [subCondLoop1Single]
    rw [rejectProb_sampleRandRestriction]
    refine expectPMF_le_of_le _ fun ρ ↦ ?_
    split_ifs with hguard
    · have _ : Nonempty (stars ρ) :=
        Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hguard.1)
      let δ' : ℝ := (2 : ℝ)⁻¹ ^ (j.1 + 1) * √((n : ℝ) / ((stars ρ).card : ℝ))
      have hδ'_pos : 0 < δ' := by
        have hk_pos : (0 : ℝ) < ((stars ρ).card : ℝ) := by exact_mod_cast hguard.1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
        dsimp [δ']; positivity
      let A := SubcubeAlg.ofSampleAlg ρ (projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ')
      have hcomp :=
        (projectedTestMean_performance (ι := stars ρ) (m := fun i : stars ρ ↦ m i.1) hδ'_pos).2.1
      have hsub_acc : (2 / 3 : ℝ) ≤ A.acceptProb u := by
        dsimp [A]
        rw [SubcubeAlg.acceptProb_def, SubcubeAlg.eval_ofSampleAlg, condPMF_uniform,
          ← SampleAlg.acceptProb_def]
        exact hcomp
      have hmaj := SubcubeAlg.acceptProb_majorityVote_ge r₁ A u hsub_acc
      have hsum := (SubcubeAlg.majorityVote r₁ A).acceptProb_add_rejectProb u
      change (SubcubeAlg.majorityVote r₁ A).rejectProb u ≤ _
      linarith
    · simp only [SubcubeAlg.rejectProb_def, SubcubeAlg.eval_ret, PMF.toProbDist_apply,
        PMF.pure_apply, Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  dsimp [subCondLoop1]
  calc (SubcubeAlg.allFin J₁ fun j ↦ SubcubeAlg.allFin (subCondS1 n m_max ε j.1)
          fun _ ↦ subCondLoop1Single m ε j.1).rejectProb u
      ≤ ∑ j : Fin J₁, (SubcubeAlg.allFin (subCondS1 n m_max ε j.1)
          fun _ ↦ subCondLoop1Single m ε j.1).rejectProb u :=
        SubcubeAlg.rejectProb_allFin_le u J₁ _
    _ ≤ ∑ j : Fin J₁, ∑ _t : Fin (subCondS1 n m_max ε j.1),
          Real.exp (-(2 * (r₁ : ℝ) + 1) / 18) :=
        Finset.sum_le_sum fun j _ ↦
          (SubcubeAlg.rejectProb_allFin_le u _ _).trans (Finset.sum_le_sum fun _ _ ↦ hsingle_rej j)
    _ = (S₁ : ℝ) * Real.exp (-(2 * (r₁ : ℝ) + 1) / 18) := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.sum_mul]
        dsimp [S₁]; push_cast; rfl
    _ ≤ (S₁ : ℝ) * (24 * ((S₁ : ℝ) + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_r1 (Nat.cast_nonneg S₁)
    _ = ((S₁ : ℝ) / ((S₁ : ℝ) + 1)) / 24 := by rw [mul_inv]; ring
    _ ≤ 1 / 24 := div_le_div_of_nonneg_right
        (div_le_one_of_le₀ (by linarith) (by positivity)) (by norm_num)
    _ ≤ 1 / 6 := by norm_num

/-- Soundness of Loop 1: when Equation `(\ref{equation11})` holds and the expected projected
distance to uniformity is at least `ε / 2`, Loop 1 rejects with probability at least `2 / 3`. -/
theorem subCondLoop1_rejectProb_ge {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ValidSideLengths m) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (heq11 : Real.exp (-subCondSigma ε * (Fintype.card ι : ℝ) / 10) ≤ ε / 8)
    (p : PMF (Hypergrid m))
    (hproj : ε / 2 ≤ expectPMF (bernoulliSubsetPMF (subCondSigma ε)
      (subCondSigma_nonneg ε) (subCondSigma_le_one ε)) (fun S ↦ tvDistUniform (projPMF Sᶜ p))) :
    (2 / 3 : ℝ) ≤ (subCondLoop1 m ε).rejectProb p := by
  let n := Fintype.card ι
  let m_max := maxSide m
  let σ := subCondSigma ε
  let L₁ := subCondL1 n m_max ε
  let J₁ := subCondJ1 n m_max ε
  let S₁ := ∑ j : Fin J₁, subCondS1 n m_max ε j.1
  let r₁ := subCondR1 n m_max ε
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hm2 : 2 ≤ m_max := two_le_maxSide m
  have hm_pos : (0 : ℝ) < (m_max : ℝ) := by exact_mod_cast (by omega : 0 < m_max)
  obtain ⟨hσ0, _, hσq⟩ := subCondSigma_bounds hε0 hε1
  have hσhalf : σ ≤ 1 / 2 := hσq.trans (by norm_num)
  obtain ⟨hL1_ge1, _, _, _, _, hJ1_ge2, _, _, _⟩ := subCond_loop1_L1_J1_bounds hn1 hm2 hε0 hε1
  obtain ⟨_, _, _, hexp_r1⟩ := subCond_loop1_S1_r1_bounds hn1 hm2 hε0 hε1
  have hJ1_pos : (0 : ℝ) < (J₁ : ℝ) := by exact_mod_cast (by omega : 0 < J₁)
  have hL1_pos : 0 < L₁ := by linarith
  have hε₀ : min (max ε 0) (1 / 2) = ε := by rw [max_eq_left hε0.le, min_eq_left hε1]
  let μ := randRestrictionPMF σ (subCondSigma_nonneg ε) (subCondSigma_le_one ε) p
  let f : Restriction m → ℝ := fun ρ ↦ restrictedBiasNorm p ρ / ((m_max : ℝ) * √(n : ℝ))
  have hf1 : ∀ ρ, f ρ ≤ 1 := fun ρ ↦ by
    dsimp [f]; rw [div_le_one (by positivity), restrictedBiasNorm_def]
    have h1 := biasNorm_le_mul_sqrt (condPMF p ρ)
    have h2 : (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) ≤ (m_max : ℝ) := by
      exact_mod_cast maxSide_sub_le m (stars ρ)
    have h3 : √(Fintype.card (stars ρ) : ℝ) ≤ √(n : ℝ) := by
      rw [Fintype.card_coe]; exact Real.sqrt_le_sqrt (by exact_mod_cast (stars ρ).card_le_univ)
    exact h1.trans (mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by positivity))
  have hmean : 1 / L₁ ≤ expectPMF μ f := by
    have h15 := theorem1_5_of_eq11 hm (subCondSigma_nonneg ε) hσhalf hε0 heq11 p hproj
    have heq : 1 / L₁ = σ * ε / ((2 ^ 43 : ℝ) * (m_max : ℝ) ^ 6 * √(n : ℝ) *
        (Real.log (8 * (n : ℝ) * (m_max : ℝ) / ε) + 1) ^ 7) := by
      dsimp [L₁, subCondL1]; rw [hε₀, one_div_div]
    rw [heq]; exact h15
  have hbuck := exists_dyadic_bucket_prob_ge μ f hf1 (by positivity : 0 < 1 / L₁) hmean
  have hJ1_eq : Nat.clog 2 ⌈4 / (1 / L₁)⌉₊ = J₁ := by
    dsimp [J₁, subCondJ1]; congr 2; rw [div_eq_mul_inv, one_div, inv_inv]
  obtain ⟨jstar', hjstar'⟩ := hbuck
  let jstar : Fin J₁ := ⟨jstar'.1, hJ1_eq ▸ jstar'.2⟩
  let E_j : Finset (Restriction m) :=
    univ.filter fun ρ ↦ (2 : ℝ)⁻¹ ^ (jstar.1 + 1) ≤ f ρ
  let p_j : ℝ := (2 : ℝ) ^ (jstar.1 + 1) / (4 * L₁ * (J₁ : ℝ))
  have hpj_pos : 0 < p_j := by dsimp [p_j]; positivity
  have hprob_lb : p_j ≤ probEvent μ E_j := by
    have hJ_r : (Nat.clog 2 ⌈4 / (1 / L₁)⌉₊ : ℝ) = (J₁ : ℝ) := by exact_mod_cast hJ1_eq
    have h1 : (1 / L₁) * (2 : ℝ) ^ (jstar'.1 + 1) / (4 * (Nat.clog 2 ⌈4 / (1 / L₁)⌉₊ : ℝ)) =
        p_j := by
      rw [hJ_r]; dsimp [p_j, jstar]; ring
    rw [← h1]
    exact hjstar'
  have hexp_le : Real.exp (-(2 * (r₁ : ℝ) + 1) / 18) ≤ 1 / 24 := by
    refine hexp_r1.trans ?_; rw [← one_div, div_le_iff₀ (by positivity)]
    linarith [show (0 : ℝ) ≤ (S₁ : ℝ) from Nat.cast_nonneg S₁]
  have hpt_acc (ρ : Restriction m) :
      (if _hguard : 0 < (stars ρ).card ∧ n ≤ 2 ^ (2 * (jstar.1 + 1)) * (stars ρ).card then
          let δ' : ℝ := (2 : ℝ)⁻¹ ^ (jstar.1 + 1) * √((n : ℝ) / ((stars ρ).card : ℝ))
          SubcubeAlg.majorityVote r₁
            (SubcubeAlg.ofSampleAlg ρ (projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ'))
        else SubcubeAlg.ret true).acceptProb p ≤
        1 - (23 / 24 : ℝ) * (if ρ ∈ E_j then (1 : ℝ) else 0) := by
    by_cases hρ : ρ ∈ E_j
    · have hbias_lb : (2 : ℝ)⁻¹ ^ (jstar.1 + 1) * ((m_max : ℝ) * √(n : ℝ)) ≤
          biasNorm (condPMF p ρ) := by
        have hmem := (Finset.mem_filter.mp hρ).2
        dsimp [f] at hmem; rwa [le_div_iff₀ (by positivity), restrictedBiasNorm_def] at hmem
      have hguard : 0 < (stars ρ).card ∧ n ≤ 2 ^ (2 * (jstar.1 + 1)) * (stars ρ).card := by
        have hup : biasNorm (condPMF p ρ) ≤ (m_max : ℝ) * √((stars ρ).card : ℝ) := by
          have h1 := biasNorm_le_mul_sqrt (condPMF p ρ)
          have h2 : (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) ≤ (m_max : ℝ) := by
            exact_mod_cast maxSide_sub_le m (stars ρ)
          rw [Fintype.card_coe] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
        have hsq_lb : (2 : ℝ)⁻¹ ^ (jstar.1 + 1) * √(n : ℝ) ≤ √((stars ρ).card : ℝ) := by
          nlinarith [hm_pos]
        have hk_pos_r : 0 < √((stars ρ).card : ℝ) := lt_of_lt_of_le (by positivity) hsq_lb
        have hk_pos : 0 < (stars ρ).card := by
          by_contra h0; have h0' : (stars ρ).card = 0 := by omega
          rw [h0', Nat.cast_zero, Real.sqrt_zero] at hk_pos_r; exact lt_irrefl 0 hk_pos_r
        have hsq2 := pow_le_pow_left₀ (by positivity) hsq_lb 2
        rw [mul_pow, ← pow_mul, mul_comm (jstar.1 + 1) 2, inv_pow, Real.sq_sqrt hn_pos.le,
          Real.sq_sqrt (Nat.cast_nonneg _)] at hsq2
        have hnr : (n : ℝ) ≤ (2 : ℝ) ^ (2 * (jstar.1 + 1)) * ((stars ρ).card : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hsq2
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (jstar.1 + 1)))
          rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
        exact ⟨hk_pos, by exact_mod_cast hnr⟩
      simp only [hguard, hρ, ↓reduceIte, mul_one]
      have _ : Nonempty (stars ρ) :=
        Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hguard.1)
      let k := (stars ρ).card
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hguard.1
      let δ' : ℝ := (2 : ℝ)⁻¹ ^ (jstar.1 + 1) * √((n : ℝ) / (k : ℝ))
      have hδ'_pos : 0 < δ' := by dsimp [δ']; positivity
      have hthresh : δ' * (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) *
          √(Fintype.card (stars ρ) : ℝ) ≤ biasNorm (condPMF p ρ) := by
        rw [Fintype.card_coe]
        have hm_sub : (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) ≤ (m_max : ℝ) := by
          exact_mod_cast maxSide_sub_le m (stars ρ)
        have hsq_eq : δ' * √(k : ℝ) = (2 : ℝ)⁻¹ ^ (jstar.1 + 1) * √(n : ℝ) := by
          dsimp [δ']; rw [Real.sqrt_div hn_pos.le, mul_assoc,
            div_mul_cancel₀ _ (Real.sqrt_pos.mpr hk_pos).ne']
        calc δ' * (maxSide (fun i : stars ρ ↦ m i.1) : ℝ) * √(k : ℝ)
            ≤ δ' * (m_max : ℝ) * √(k : ℝ) := by
              have := mul_le_mul_of_nonneg_left hm_sub hδ'_pos.le
              exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
          _ = (δ' * √(k : ℝ)) * (m_max : ℝ) := by ring
          _ = (2 : ℝ)⁻¹ ^ (jstar.1 + 1) * ((m_max : ℝ) * √(n : ℝ)) := by rw [hsq_eq]; ring
          _ ≤ biasNorm (condPMF p ρ) := hbias_lb
      let A := SubcubeAlg.ofSampleAlg ρ (projectedTestMeanAlg (fun i : stars ρ ↦ m i.1) δ')
      have hsnd :=
        (projectedTestMean_performance (ι := stars ρ) (m := fun i : stars ρ ↦ m i.1) hδ'_pos).2.2
          (condPMF p ρ) hthresh
      have hsub_rej : (2 / 3 : ℝ) ≤ A.rejectProb p := by
        dsimp [A]
        rw [SubcubeAlg.rejectProb_def, SubcubeAlg.eval_ofSampleAlg, ← SampleAlg.rejectProb_def]
        exact hsnd
      have hmaj := SubcubeAlg.rejectProb_majorityVote_ge r₁ A p hsub_rej
      have hsum := (SubcubeAlg.majorityVote r₁ A).acceptProb_add_rejectProb p
      change (SubcubeAlg.majorityVote r₁ A).acceptProb p ≤ _
      linarith
    · simp only [hρ, ↓reduceIte, mul_zero, sub_zero]
      exact SubcubeAlg.acceptProb_le_one _ p
  have htrial_acc : (subCondLoop1Single m ε jstar.1).acceptProb p ≤ 1 - (23 / 24 : ℝ) * p_j := by
    dsimp [subCondLoop1Single]
    rw [acceptProb_sampleRandRestriction]
    refine (expectPMF_mono μ hpt_acc).trans ?_
    rw [expectPMF_sub, expectPMF_const, expectPMF_const_mul, ← probEvent_eq_expectPMF]
    linarith [hprob_lb]
  have hstage_acc :
      (SubcubeAlg.allFin (subCondS1 n m_max ε jstar.1)
        (fun _ ↦ subCondLoop1Single m ε jstar.1)).acceptProb p ≤ 1 / 3 := by
    rw [SubcubeAlg.acceptProb_allFin_const]
    have hsj_ge : 4 / p_j ≤ (subCondS1 n m_max ε jstar.1 : ℝ) := by
      dsimp [subCondS1]
      have heq : 4 / p_j = 16 * L₁ * (J₁ : ℝ) / (2 : ℝ) ^ (jstar.1 + 1) := by
        dsimp [p_j]; field_simp [hL1_pos.ne', hJ1_pos.ne']; ring
      rw [heq]; exact Nat.le_ceil _
    have hexp_pow : (Real.exp (-(23 / 24 : ℝ) * p_j)) ^ (subCondS1 n m_max ε jstar.1) ≤
        Real.exp (-3 : ℝ) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hsj_ge hpj_pos.le
      have h4 : (4 / p_j) * p_j = 4 := by field_simp [hpj_pos.ne']
      linarith
    calc ((subCondLoop1Single m ε jstar.1).acceptProb p) ^ (subCondS1 n m_max ε jstar.1)
        ≤ (Real.exp (-(23 / 24 : ℝ) * p_j)) ^ (subCondS1 n m_max ε jstar.1) :=
          pow_le_pow_left₀ ((subCondLoop1Single m ε jstar.1).acceptProb_nonneg p)
            (htrial_acc.trans (by linarith [Real.add_one_le_exp (-(23 / 24 : ℝ) * p_j)])) _
      _ ≤ Real.exp (-3 : ℝ) := hexp_pow
      _ ≤ 1 / 8 := exp_neg_three_le_one_eighth
      _ ≤ 1 / 3 := by norm_num
  have hstage_rej : (2 / 3 : ℝ) ≤
      (SubcubeAlg.allFin (subCondS1 n m_max ε jstar.1)
        (fun _ ↦ subCondLoop1Single m ε jstar.1)).rejectProb p := by
    linarith [(SubcubeAlg.allFin (subCondS1 n m_max ε jstar.1)
      (fun _ ↦ subCondLoop1Single m ε jstar.1)).acceptProb_add_rejectProb p]
  dsimp [subCondLoop1]
  exact hstage_rej.trans (SubcubeAlg.le_rejectProb_allFin p
    (fun j : Fin J₁ ↦ SubcubeAlg.allFin (subCondS1 n m_max ε j.1)
      (fun _ ↦ subCondLoop1Single m ε j.1)) jstar)

end Loop1Analysis

end Papers.arxiv_2302_09013
