module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fridolin Melong, Mahouton Norbert
   Hounkonnou, "Multi-parameter Fermi-Dirac and Bose-Einstein Stochastic Distributions",
   arXiv:2305.18194 (v1), https://arxiv.org/abs/2305.18194. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18194.HypergeometricSums
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathcal{R}(p, q)$-Fermi--Dirac Stochastic Model (Section 3, Sound Constructions)

This module formalizes the sound probabilistic constructions and identities in Section 3 of
`arXiv:2305.18194v1` using canonical `PMF`, `ProbabilityTheory.IsProbDist`, and
`ProbabilityTheory.prodPMF` carriers:

1. **Single-urn $(p, q)$-uniform distribution (`singleUrnWeight`, `singleUrnPMF`)**
   (`main.tex:376-391` repaired): normalization $\sum_{j=0}^{r-1} p^{r-1-j} q^j / [r]_{p,q} = 1$,
   canonical `PMF (Fin r)`, and Charalambides ($p = 1$) infinite geometric series realization.
2. **Independent $\mathcal{R}(p, q)$-Bernoulli trials (`bernoulliTrialPMF`, `bernoulliProdPMF`)**
   (`main.tex:419-436`): built from `ProbabilityTheory.IsProbDist.toPMF` and `prodPMF`.
3. **Exact sum law `pq_bernoulli_sum_law`** (repaired `main.tex:440`):
   proving $P(Y_{k+1} = n) = \binom{k+1}{n}_{p,q} \theta^n p^{\binom{k+1-n}{2}} q^{\binom{n}{2}} /
   \prod_{i=0}^k (p^i + \theta q^i)$.
4. **Exact Fermi--Dirac `PMF` and conditional characterization (`pqFermiDiracPMF`,
   `pq_bernoulli_cond_eq_fermiDirac`, `pq_bernoulli_filter_map_eq_fermiDirac`)**
   (`main.tex:448, 464` repaired): proving that conditioning `bernoulliProdPMF` on `binarySum z = n`
   via `PMF.filter` and projecting onto `Fin.init` equals `pqFermiDiracPMF` at `(p⁻¹, q⁻¹)`.
5. **Exact univariate and bivariate marginals & $(p, q)$-moments** (`pq_fermiDirac_marginal_fst`,
   `pq_fermiDirac_mean_fst`, `pq_fermiDirac_var_fst`, `pq_fermiDirac_bivariate_marginal`,
   `pq_fermiDirac_mixed_moment`, `pq_fermiDirac_cov`) (repaired `main.tex:474-732`) live in
   `Papers.«arxiv-2305.18194».FermiDiracMoments`.

Formal disproofs of Theorems 3.1--3.5 and Section 3.2(b) live in
`Papers.«arxiv-2305.18194».FermiDiracRefutations`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2305_18194

section SingleUrnUniform

/-- Canonical single-urn $(p, q)$-uniform weight
$p^{r - 1 - j} q^j / [r]_{p, q}$ on `Fin r` (repaired `main.tex:377-390`). -/
noncomputable def singleUrnWeight (p q : ℝ) (r : ℕ) (j : Fin r) : ℝ :=
  (p ^ (r - 1 - j.1) * q ^ j.1) / pqNumber p q r

lemma singleUrnWeight_def (p q : ℝ) (r : ℕ) (j : Fin r) :
    singleUrnWeight p q r j = (p ^ (r - 1 - j.1) * q ^ j.1) / pqNumber p q r :=
  rfl

/-- Verification that `singleUrnWeight p q r` satisfies `ProbabilityTheory.IsProbDist` for
$0 < p$, $0 \le q$, and $1 \le r$. -/
lemma isProbDist_singleUrnWeight {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {r : ℕ} (hr : 1 ≤ r) :
    ProbabilityTheory.IsProbDist (singleUrnWeight p q r) := by
  rw [ProbabilityTheory.isProbDist_iff]
  have hden : 0 < pqNumber p q r := pqNumber_pos hp hq hr
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [singleUrnWeight_def]
    exact div_nonneg (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg hq _)) hden.le
  · simp_rw [singleUrnWeight_def, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ p ^ (r - 1 - j) * q ^ j) r, ← pqNumber_def]
    exact div_self hden.ne'

/-- Canonical `PMF (Fin r)` for the single-urn $(p, q)$-uniform distribution (`main.tex:376-391`
repaired). -/
noncomputable def singleUrnPMF {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {r : ℕ} (hr : 1 ≤ r) :
    PMF (Fin r) :=
  (isProbDist_singleUrnWeight hp hq hr).toPMF

lemma toReal_singleUrnPMF_apply {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (j : Fin r) :
    ((singleUrnPMF hp hq hr) j).toReal = (p ^ (r - 1 - j.1) * q ^ j.1) / pqNumber p q r := by
  rw [singleUrnPMF,
    ProbabilityTheory.IsProbDist.toReal_toPMF_apply (isProbDist_singleUrnWeight hp hq hr),
    singleUrnWeight_def]

/-- In Charalambides' $p = 1$ case ($0 \le q < 1$), the first-passage geometric series
$\sum_{m=0}^\infty (1 - q) q^{j + m r}$ sums to `(singleUrnPMF one_pos hq hr j).toReal`
(`main.tex:377`). -/
theorem charalambides_singleUrn_hasSum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {r : ℕ}
    (hr : 1 ≤ r) (j : Fin r) :
    HasSum (fun m : ℕ ↦ (1 - q) * q ^ (j.1 + m * r))
      ((singleUrnPMF one_pos hq0 hr j).toReal) := by
  rw [toReal_singleUrnPMF_apply]
  simp only [one_pow, one_mul]
  have hqr0 : 0 ≤ q ^ r := pow_nonneg hq0 r
  have hqr1 : q ^ r < 1 := pow_lt_one₀ hq0 hq1 (Nat.pos_iff_ne_zero.mp hr)
  have hgeom := (hasSum_geometric_of_lt_one hqr0 hqr1).mul_left ((1 - q) * q ^ j.1)
  have hfun : (fun m : ℕ ↦ (1 - q) * q ^ j.1 * (q ^ r) ^ m) =
      fun m : ℕ ↦ (1 - q) * q ^ (j.1 + m * r) := by
    ext m
    rw [← pow_mul, mul_comm r m, pow_add, mul_assoc]
  rw [hfun] at hgeom
  convert hgeom using 1
  have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have h1q : 1 - q ^ r ≠ 0 := sub_ne_zero.mpr hqr1.ne'
  have hnum := sub_mul_pqNumber 1 q r
  simp only [one_pow] at hnum
  rw [← hnum]
  field_simp [hsub, h1q]

end SingleUrnUniform

section BernoulliTrialsAndSumLaw

/-- Success probability parameter $\frac{\theta \tau_2^i}{\tau_1^i + \theta \tau_2^i}$
for the $i$-th $\mathcal{R}(p, q)$-Bernoulli trial (`main.tex:420`, 0-based `i : ℕ`). -/
noncomputable def bernoulliSuccessProb (τ₁ τ₂ θ : ℝ) (i : ℕ) : ℝ :=
  (θ * τ₂ ^ i) / (τ₁ ^ i + θ * τ₂ ^ i)

lemma bernoulliSuccessProb_def (τ₁ τ₂ θ : ℝ) (i : ℕ) :
    bernoulliSuccessProb τ₁ τ₂ θ i = (θ * τ₂ ^ i) / (τ₁ ^ i + θ * τ₂ ^ i) :=
  rfl

lemma bernoulliSuccessProb_nonneg {τ₁ τ₂ θ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hθ : 0 < θ)
    (i : ℕ) : 0 ≤ bernoulliSuccessProb τ₁ τ₂ θ i := by
  rw [bernoulliSuccessProb_def]
  exact div_nonneg (mul_nonneg hθ.le (pow_nonneg hτ₂.le i))
    (add_pos (pow_pos hτ₁ i) (mul_pos hθ (pow_pos hτ₂ i))).le

lemma bernoulliSuccessProb_le_one {τ₁ τ₂ θ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hθ : 0 < θ)
    (i : ℕ) : bernoulliSuccessProb τ₁ τ₂ θ i ≤ 1 := by
  rw [bernoulliSuccessProb_def, div_le_one (add_pos (pow_pos hτ₁ i) (mul_pos hθ (pow_pos hτ₂ i)))]
  linarith [pow_pos hτ₁ i]

lemma one_sub_bernoulliSuccessProb {τ₁ τ₂ θ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hθ : 0 < θ)
    (i : ℕ) :
    1 - bernoulliSuccessProb τ₁ τ₂ θ i = τ₁ ^ i / (τ₁ ^ i + θ * τ₂ ^ i) := by
  rw [bernoulliSuccessProb_def]
  have hden : τ₁ ^ i + θ * τ₂ ^ i ≠ 0 :=
    (add_pos (pow_pos hτ₁ i) (mul_pos hθ (pow_pos hτ₂ i))).ne'
  field_simp
  ring

/-- Binary probability vector on `Fin 2` for the $i$-th $\mathcal{R}(p, q)$-Bernoulli trial
(`main.tex:420, 435`), reusing `ProbabilityTheory.binaryPrior`. -/
noncomputable def bernoulliTrialDist (τ₁ τ₂ θ : ℝ) (i : ℕ) : Fin 2 → ℝ :=
  ProbabilityTheory.binaryPrior (1 - bernoulliSuccessProb τ₁ τ₂ θ i)

lemma bernoulliTrialDist_def (τ₁ τ₂ θ : ℝ) (i : ℕ) :
    bernoulliTrialDist τ₁ τ₂ θ i =
      ProbabilityTheory.binaryPrior (1 - bernoulliSuccessProb τ₁ τ₂ θ i) :=
  rfl

lemma isProbDist_bernoulliTrialDist {τ₁ τ₂ θ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hθ : 0 < θ)
    (i : ℕ) : ProbabilityTheory.IsProbDist (bernoulliTrialDist τ₁ τ₂ θ i) := by
  rw [bernoulliTrialDist_def, ProbabilityTheory.isProbDist_binaryPrior_iff]
  have hp0 := bernoulliSuccessProb_nonneg hτ₁ hτ₂ hθ i
  have hp1 := bernoulliSuccessProb_le_one hτ₁ hτ₂ hθ i
  constructor <;> linarith

/-- Canonical `PMF (Fin 2)` for the $i$-th $\mathcal{R}(p, q)$-Bernoulli trial
(`main.tex:420, 435`), via `ProbabilityTheory.IsProbDist.toPMF` on `bernoulliTrialDist`. -/
noncomputable def bernoulliTrialPMF {τ₁ τ₂ θ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hθ : 0 < θ)
    (i : ℕ) : PMF (Fin 2) :=
  (isProbDist_bernoulliTrialDist hτ₁ hτ₂ hθ i).toPMF

lemma toReal_bernoulliTrialPMF_apply {τ₁ τ₂ θ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hθ : 0 < θ)
    (i : ℕ) (x : Fin 2) :
    ((bernoulliTrialPMF hτ₁ hτ₂ hθ i) x).toReal =
      (θ ^ (x : ℕ) * τ₂ ^ (i * (x : ℕ)) * τ₁ ^ (i * (1 - (x : ℕ)))) /
        (τ₁ ^ i + θ * τ₂ ^ i) := by
  rw [bernoulliTrialPMF,
    ProbabilityTheory.IsProbDist.toReal_toPMF_apply (isProbDist_bernoulliTrialDist hτ₁ hτ₂ hθ i),
    bernoulliTrialDist_def]
  fin_cases x
  · change ProbabilityTheory.binaryPrior (1 - bernoulliSuccessProb τ₁ τ₂ θ i) 0 = _
    rw [ProbabilityTheory.binaryPrior_zero, one_sub_bernoulliSuccessProb hτ₁ hτ₂ hθ i]
    simp
  · change ProbabilityTheory.binaryPrior (1 - bernoulliSuccessProb τ₁ τ₂ θ i) 1 = _
    rw [ProbabilityTheory.binaryPrior_one, sub_sub_cancel, bernoulliSuccessProb_def]
    simp only [pow_one, mul_one, Nat.sub_self, mul_zero, pow_zero]

lemma bernoulliTrialPMF_ne_zero {τ₁ τ₂ θ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hθ : 0 < θ)
    (i : ℕ) (x : Fin 2) : bernoulliTrialPMF hτ₁ hτ₂ hθ i x ≠ 0 := by
  intro hzero
  have htr : ((bernoulliTrialPMF hτ₁ hτ₂ hθ i) x).toReal = 0 := by simp [hzero]
  rw [toReal_bernoulliTrialPMF_apply hτ₁ hτ₂ hθ i x] at htr
  have hpos :
      0 < (θ ^ (x : ℕ) * τ₂ ^ (i * (x : ℕ)) * τ₁ ^ (i * (1 - (x : ℕ)))) /
        (τ₁ ^ i + θ * τ₂ ^ i) :=
    div_pos (mul_pos (mul_pos (pow_pos hθ _) (pow_pos hτ₂ _)) (pow_pos hτ₁ _))
      (add_pos (pow_pos hτ₁ i) (mul_pos hθ (pow_pos hτ₂ i)))
  exact hpos.ne' htr

/-- Joint product `PMF (Fin (k + 1) → Fin 2)` of $k + 1$ independent $\mathcal{R}(p, q)$-Bernoulli
trials, reusing `ProbabilityTheory.prodPMF`. -/
noncomputable def bernoulliProdPMF (k : ℕ) {τ₁ τ₂ θ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hθ : 0 < θ) : PMF (Fin (k + 1) → Fin 2) :=
  ProbabilityTheory.prodPMF fun i : Fin (k + 1) ↦ bernoulliTrialPMF hτ₁ hτ₂ hθ i.1

/-- Product normalizing denominator $\prod_{i=0}^k (\tau_1^i + \theta \tau_2^i)$ for the
$(k + 1)$ independent $\mathcal{R}(p, q)$-Bernoulli trials (`main.tex:440`, denoted
`(1 \oplus \theta)^{k+1}_{R(p,q)}`). -/
noncomputable def bernoulliSumDenom (τ₁ τ₂ θ : ℝ) (k : ℕ) : ℝ :=
  ∏ i : Fin (k + 1), (τ₁ ^ i.1 + θ * τ₂ ^ i.1)

lemma bernoulliSumDenom_def (τ₁ τ₂ θ : ℝ) (k : ℕ) :
    bernoulliSumDenom τ₁ τ₂ θ k = ∏ i : Fin (k + 1), (τ₁ ^ i.1 + θ * τ₂ ^ i.1) :=
  rfl

lemma bernoulliSumDenom_pos {τ₁ τ₂ θ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hθ : 0 < θ) (k : ℕ) :
    0 < bernoulliSumDenom τ₁ τ₂ θ k := by
  rw [bernoulliSumDenom_def]
  exact Finset.prod_pos fun i _ ↦ add_pos (pow_pos hτ₁ i.1) (mul_pos hθ (pow_pos hτ₂ i.1))

lemma toReal_bernoulliProdPMF_apply (k : ℕ) {τ₁ τ₂ θ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hθ : 0 < θ) (x : Fin (k + 1) → Fin 2) :
    ((bernoulliProdPMF k hτ₁ hτ₂ hθ) x).toReal =
      (∏ i : Fin (k + 1),
          (θ ^ (x i : ℕ) * τ₂ ^ (i.1 * (x i : ℕ)) * τ₁ ^ (i.1 * (1 - (x i : ℕ))))) /
        bernoulliSumDenom τ₁ τ₂ θ k := by
  rw [bernoulliProdPMF, ProbabilityTheory.toReal_prodPMF_apply]
  simp_rw [toReal_bernoulliTrialPMF_apply hτ₁ hτ₂ hθ, Finset.prod_div_distrib,
    ← bernoulliSumDenom_def]

lemma mem_support_bernoulliProdPMF (k : ℕ) {τ₁ τ₂ θ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hθ : 0 < θ) (x : Fin (k + 1) → Fin 2) :
    x ∈ (bernoulliProdPMF k hτ₁ hτ₂ hθ).support := by
  rw [PMF.mem_support_iff, bernoulliProdPMF, ProbabilityTheory.prodPMF_apply]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ bernoulliTrialPMF_ne_zero hτ₁ hτ₂ hθ i.1 (x i)

private lemma pqNumber_comm (p q : ℝ) (n : ℕ) : pqNumber p q n = pqNumber q p n := by
  rw [pqNumber_def, pqNumber_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hsub : n - 1 - (n - 1 - j) = j := by omega
  rw [hsub]
  ring

private lemma pqFactorial_comm (p q : ℝ) : ∀ n : ℕ, pqFactorial p q n = pqFactorial q p n
  | 0 => rfl
  | n + 1 => by rw [pqFactorial_succ, pqFactorial_succ, pqFactorial_comm p q n, pqNumber_comm]

private lemma pqBinom_comm {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ) :
    pqBinom p q m n = pqBinom q p m n := by
  rcases le_or_gt n m with hle | hlt
  · rw [pqBinom_eq_factorial_div hp hq.le hle, pqBinom_eq_factorial_div hq hp.le hle,
      pqFactorial_comm p q m, pqFactorial_comm p q n, pqFactorial_comm p q (m - n)]
  · rw [pqBinom_eq_zero_of_lt p q hlt, pqBinom_eq_zero_of_lt q p hlt]

private lemma sum_fin_val_eq_choose_two (k : ℕ) :
    ∑ i : Fin (k + 1), i.1 = (k + 1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, add_comm]

private lemma sum_fin_desc_eq_triangular (k : ℕ) :
    ∑ j : Fin k, (k - j.1) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
    have heq : (k + 1) * (k + 2) = 2 * (k + 1) + k * (k + 1) := by ring
    rw [heq, Nat.mul_add_div (by decide)]

private lemma prod_bernoulli_weights_factor (p q θ : ℝ) (hq : 0 < q) (k n : ℕ)
    (x : Fin (k + 1) → Fin 2) (hx : binarySum x = n) :
    (∏ i : Fin (k + 1),
        (θ ^ (x i : ℕ) * q ^ (i.1 * (x i : ℕ)) * p ^ (i.1 * (1 - (x i : ℕ))))) =
      θ ^ n * p ^ ((k + 1 - n).choose 2) * q ^ (n.choose 2) *
        (q ^ (n * (k + 1 - n)) *
          (p / q) ^ (weightedDescSum (fun j ↦ (x j : ℕ)) - (n * (n + 1)) / 2)) := by
  have hθ_prod : (∏ i : Fin (k + 1), θ ^ (x i : ℕ)) = θ ^ n := by
    rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ (x i : ℕ)) θ]
    exact congrArg (θ ^ ·) (by simpa [binarySum_def] using hx)
  have hq_exp : (∑ i : Fin (k + 1), i.1 * (x i : ℕ)) =
      (k + 1) * n - weightedDescSum (fun j ↦ (x j : ℕ)) := by
    have hsum_add : (∑ i : Fin (k + 1), i.1 * (x i : ℕ)) +
        weightedDescSum (fun j ↦ (x j : ℕ)) = (k + 1) * n := by
      rw [weightedDescSum_def, ← Finset.sum_add_distrib, ← hx, binarySum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 ≤ k + 1 := i.2.le
      zify [hi]
      ring
    omega
  have hsum_idx : ∑ i : Fin (k + 1), i.1 = (k + 1).choose 2 := sum_fin_val_eq_choose_two k
  have hp_exp : (∑ i : Fin (k + 1), i.1 * (1 - (x i : ℕ))) =
      (k + 1).choose 2 - ((k + 1) * n - weightedDescSum (fun j ↦ (x j : ℕ))) := by
    have htot : (∑ i : Fin (k + 1), i.1 * (1 - (x i : ℕ))) +
        ∑ i : Fin (k + 1), i.1 * (x i : ℕ) = ∑ i : Fin (k + 1), i.1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hxi : (x i : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (x i).2
      zify [hxi]
      ring
    omega
  have hnk : n ≤ k + 1 := by
    have hle : binarySum x ≤ k + 1 := by
      rw [binarySum_def]
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k + 1))))
        fun j _ ↦ Nat.lt_succ_iff.mp (x j).2
    omega
  have htri_min : n * (n + 1) / 2 ≤ weightedDescSum (fun j ↦ (x j : ℕ)) := by
    simpa [hx] using weightedDescSum_ge_triangular x
  have htri_max : weightedDescSum (fun j ↦ (x j : ℕ)) ≤ (k + 1) * n - n * (n - 1) / 2 := by
    let x' : Fin (k + 1) → Fin 2 := fun j ↦ ⟨1 - (x j : ℕ), by omega⟩
    have hcomp_bin : binarySum x' = k + 1 - n := by
      rw [binarySum_def]
      have hsum_add : (∑ j : Fin (k + 1), (x j : ℕ)) +
          ∑ j : Fin (k + 1), (x' j : ℕ) = k + 1 := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ j : Fin (k + 1), (x j : ℕ) + (x' j : ℕ) = 1 := fun j ↦ by
          have : (x j : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (x j).2
          dsimp [x']; omega
        simp [h1]
      have hx' : (∑ j : Fin (k + 1), (x j : ℕ)) = n := hx
      omega
    have htri' := weightedDescSum_ge_triangular x'
    rw [hcomp_bin] at htri'
    have hsum_w : weightedDescSum (fun j ↦ (x j : ℕ)) + weightedDescSum (fun j ↦ (x' j : ℕ)) =
        (k + 1) * (k + 2) / 2 := by
      rw [weightedDescSum_def, weightedDescSum_def, ← sum_fin_desc_eq_triangular (k + 1),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (x j : ℕ) + (x' j : ℕ) = 1 := by
        have : (x j : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (x j).2
        dsimp [x']; omega
      calc
        (k + 1 - j.1) * (x j : ℕ) + (k + 1 - j.1) * (x' j : ℕ)
          = (k + 1 - j.1) * ((x j : ℕ) + (x' j : ℕ)) := by ring
        _ = k + 1 - j.1 := by rw [h1, mul_one]
    have hev1 : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (k + 1))
    have hev2 : 2 * ((k + 1 - n) * (k + 1 - n + 1) / 2) = (k + 1 - n) * (k + 1 - n + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (k + 1 - n))
    have hev3 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      cases n with
      | zero => simp
      | succ m =>
        have hev : Even ((m + 1) * m) := mul_comm m (m + 1) ▸ Nat.even_mul_succ_self m
        simpa [Nat.add_sub_cancel] using Nat.two_mul_div_two_of_even hev
    have hle_mul : n * (n - 1) / 2 ≤ (k + 1) * n := by
      have h2 : n * (n - 1) ≤ 2 * ((k + 1) * n) := by
        have h1 : n - 1 ≤ k + 1 := by omega
        nlinarith
      omega
    have hsub1 : (k + 1 - n) * (k + 1 - n + 1) ≤ (k + 1) * (k + 2) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
    have hsub_tot : weightedDescSum (fun j ↦ (x' j : ℕ)) ≤ (k + 1) * (k + 2) / 2 := by omega
    have h2_upper : 2 * weightedDescSum (fun j ↦ (x j : ℕ)) ≤
        (k + 1) * (k + 2) - (k + 1 - n) * (k + 1 - n + 1) := by omega
    have hdiff_eq : (k + 1) * (k + 2) - (k + 1 - n) * (k + 1 - n + 1) =
        2 * ((k + 1) * n) - n * (n - 1) := by
      have hnn : n * (n - 1) ≤ 2 * ((k + 1) * n) := by
        have h1 : n - 1 ≤ k + 1 := by omega
        nlinarith
      zify [hnk, hsub1, hnn]
      cases n with
      | zero => simp; ring
      | succ m =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    have h2 : 2 * weightedDescSum (fun j ↦ (x j : ℕ)) ≤ 2 * ((k + 1) * n - n * (n - 1) / 2) := by
      omega
    omega
  have hsplit_prod :
      (∏ i : Fin (k + 1),
          (θ ^ (x i : ℕ) * q ^ (i.1 * (x i : ℕ)) * p ^ (i.1 * (1 - (x i : ℕ))))) =
        θ ^ n * p ^ ((k + 1).choose 2 - ((k + 1) * n - weightedDescSum (fun j ↦ (x j : ℕ)))) *
          q ^ ((k + 1) * n - weightedDescSum (fun j ↦ (x j : ℕ))) := by
    have hprod_mul :
        (∏ i : Fin (k + 1),
            (θ ^ (x i : ℕ) * q ^ (i.1 * (x i : ℕ)) * p ^ (i.1 * (1 - (x i : ℕ))))) =
          (∏ i : Fin (k + 1), θ ^ (x i : ℕ)) *
            (∏ i : Fin (k + 1), p ^ (i.1 * (1 - (x i : ℕ)))) *
            (∏ i : Fin (k + 1), q ^ (i.1 * (x i : ℕ))) := by
      simp only [Finset.prod_mul_distrib]
      ring
    rw [hprod_mul, hθ_prod, Finset.prod_pow_eq_pow_sum Finset.univ _ p,
      Finset.prod_pow_eq_pow_sum Finset.univ _ q, hp_exp, hq_exp]
  rw [hsplit_prod]
  set W := weightedDescSum (fun j ↦ (x j : ℕ))
  set E := W - n * (n + 1) / 2
  have hW_le : W ≤ (k + 1) * n := by
    have h1 : weightedDescSum (fun j ↦ (x j : ℕ)) ≤ (k + 1) * binarySum x := by
      rw [weightedDescSum_def, binarySum_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (by omega)
    dsimp [W]; omega
  have hcho_n : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
  have hcho_k : (k + 1).choose 2 = (k + 1) * k / 2 := by
    simpa using Nat.choose_two_right (k + 1)
  have hcho_kn : (k + 1 - n).choose 2 = (k + 1 - n) * (k - n) / 2 := by
    rw [Nat.choose_two_right]; congr 2; omega
  have hev_n_succ : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hev_n_pred : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      have hev : Even ((m + 1) * m) := mul_comm m (m + 1) ▸ Nat.even_mul_succ_self m
      simpa [Nat.add_sub_cancel] using Nat.two_mul_div_two_of_even hev
  have hev_k : 2 * ((k + 1) * k / 2) = (k + 1) * k := by
    have hev : Even ((k + 1) * k) := mul_comm k (k + 1) ▸ Nat.even_mul_succ_self k
    exact Nat.two_mul_div_two_of_even hev
  have hev_kn : 2 * ((k + 1 - n) * (k - n) / 2) = (k + 1 - n) * (k - n) := by
    cases hdiff : k + 1 - n with
    | zero => simp
    | succ m =>
      have hm : k - n = m := by omega
      rw [hm]
      have hev : Even ((m + 1) * m) := mul_comm m (m + 1) ▸ Nat.even_mul_succ_self m
      exact Nat.two_mul_div_two_of_even hev
  have h2W : n * (n + 1) ≤ 2 * W := by omega
  have h5 : 2 * ((k + 1) * n) ≤ (k + 1) * k + n * (n + 1) := by
    rcases eq_or_lt_of_le hnk with rfl | h_lt
    · nlinarith
    · have hnk' : n ≤ k := by omega
      zify [hnk']
      nlinarith [sq_nonneg ((k : ℤ) - n)]
  have hq_le : (k + 1) * n - W ≤ (k + 1).choose 2 := by
    rw [hcho_k]
    have h2 : 2 * ((k + 1) * n - W) ≤ (k + 1) * k := by omega
    omega
  have hp_sum : (k + 1).choose 2 - ((k + 1) * n - W) = (k + 1 - n).choose 2 + E := by
    rw [hcho_k, hcho_kn]
    have hsub_le : 2 * ((k + 1) * n - W) ≤ (k + 1) * k := by
      have := hq_le; rw [hcho_k] at this; omega
    have hstep1 : 2 * ((k + 1) * k / 2 - ((k + 1) * n - W)) =
        (k + 1) * k - 2 * ((k + 1) * n - W) := by omega
    have hstep2 : 2 * ((k + 1 - n) * (k - n) / 2 + E) =
        (k + 1 - n) * (k - n) + (2 * W - n * (n + 1)) := by omega
    have h2 : (k + 1) * k - 2 * ((k + 1) * n - W) =
        (k + 1 - n) * (k - n) + (2 * W - n * (n + 1)) := by
      have hle_eq1 : 2 * ((k + 1) * n - W) = 2 * ((k + 1) * n) - 2 * W := by omega
      have hle_eq2 : 2 * ((k + 1) * n) - 2 * W ≤ (k + 1) * k := by omega
      rcases eq_or_lt_of_le hnk with rfl | h_lt
      · have h_id : 2 * ((k + 1) * (k + 1)) = (k + 1) * k + (k + 1) * (k + 2) := by ring
        have htri_max' : 2 * W ≤ 2 * ((k + 1) * (k + 1)) - (k + 1) * k := by omega
        have hW_val : 2 * W = (k + 1) * (k + 2) := by omega
        have h1 : 2 * ((k + 1) * (k + 1)) - 2 * W = (k + 1) * k := by omega
        simp only [Nat.sub_self, zero_mul, zero_add]
        rw [hle_eq1, h1, hW_val]
        omega
      · have hnk' : n ≤ k := by omega
        zify [hnk, hnk', hW_le, h2W, hle_eq2, hsub_le]
        ring
    omega
  have hq_sum : (k + 1) * n - W + E = n.choose 2 + n * (k + 1 - n) := by
    rw [hcho_n]
    have hnn : n * (n + 1) ≤ 2 * ((k + 1) * n) := by
      have : n + 1 ≤ 2 * (k + 1) := by omega
      nlinarith
    have hstep1 : 2 * ((k + 1) * n - W + E) = 2 * ((k + 1) * n) - n * (n + 1) := by omega
    have hstep2 : 2 * (n * (n - 1) / 2 + n * (k + 1 - n)) =
        n * (n - 1) + 2 * (n * (k + 1 - n)) := by omega
    have h2 : 2 * ((k + 1) * n) - n * (n + 1) = n * (n - 1) + 2 * (n * (k + 1 - n)) := by
      zify [hnk, hnn]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    omega
  have hdiv : (p / q) ^ E = p ^ E / q ^ E := div_pow p q E
  have hqE : q ^ E ≠ 0 := pow_ne_zero E hq.ne'
  rw [hp_sum, hdiv, pow_add]
  calc
    θ ^ n * (p ^ (k + 1 - n).choose 2 * p ^ E) * q ^ ((k + 1) * n - W)
      = θ ^ n * p ^ (k + 1 - n).choose 2 * (q ^ ((k + 1) * n - W) * p ^ E) := by ring
    _ = θ ^ n * p ^ (k + 1 - n).choose 2 *
          ((q ^ ((k + 1) * n - W) * q ^ E) * (p ^ E / q ^ E)) := by
          congr 1
          field_simp [hqE]
    _ = θ ^ n * p ^ (k + 1 - n).choose 2 * q ^ n.choose 2 *
          (q ^ (n * (k + 1 - n)) * (p ^ E / q ^ E)) := by
          rw [← pow_add, hq_sum, pow_add]
          ring

/-- Exact sum law for $(p, q)$-Bernoulli trials (repaired `main.tex:440`):
for $n \le k + 1$, the probability that $Y_{k+1} = \sum_{i=0}^k X_i = n$ equals
$\binom{k+1}{n}_{p,q} \frac{\theta^n p^{\binom{k+1-n}{2}} q^{\binom{n}{2}}}
{\prod_{i=0}^k (p^i + \theta q^i)}$. -/
theorem pq_bernoulli_sum_law (p q θ : ℝ) (hp : 0 < p) (hq : 0 < q) (hθ : 0 < θ) :
    ∀ k n : ℕ, n ≤ k + 1 →
      ∑ x : Fin (k + 1) → Fin 2 with binarySum x = n,
        ((bernoulliProdPMF k hp hq hθ) x).toReal =
      pqBinom p q (k + 1) n *
        (θ ^ n * p ^ ((k + 1 - n).choose 2) * q ^ (n.choose 2)) /
        bernoulliSumDenom p q θ k := by
  intro k n _
  simp_rw [toReal_bernoulliProdPMF_apply, ← Finset.sum_div]
  congr 1
  have hsum_congr :
      (∑ x : Fin (k + 1) → Fin 2 with binarySum x = n,
        ∏ i : Fin (k + 1),
          θ ^ (x i : ℕ) * q ^ (i.1 * (x i : ℕ)) * p ^ (i.1 * (1 - (x i : ℕ)))) =
      (θ ^ n * p ^ (k + 1 - n).choose 2 * q ^ n.choose 2) *
        (q ^ (n * (k + 1 - n)) *
          ∑ x : Fin (k + 1) → Fin 2 with binarySum x = n,
            (p / q) ^ (weightedDescSum (fun j ↦ (x j : ℕ)) - (n * (n + 1)) / 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [prod_bernoulli_weights_factor p q θ hq k n x (Finset.mem_filter.mp hx).2]
  rw [hsum_congr, ← qBinom_eq_sum_binary_desc (p / q) (k + 1) n, ← qBinom_eq_qAnalogue_qBinom,
    ← pqBinom_eq_pow_mul_qBinom hq.ne' p, pqBinom_comm hq hp]
  ring

end BernoulliTrialsAndSumLaw

section FermiDiracBandPMF

/-- Canonical weight function of the $(p, q)$-Fermi--Dirac uniform distribution on $k$ urns with
$n$ balls (`main.tex:406` repaired: restricted to the sharp band $n - 1 \le \sum x_j \le n$ with
$\tau_1$-exponent $n(k+1-n) - (\sum (k-j+1) x_j - \binom{n}{2})$):
evaluates to
$\frac{p^{n(k + 1 - n) - (\sum (k-j+1) x_j - \binom{n}{2})}
q^{\sum (k-j+1) x_j - \binom{n}{2}}}{\binom{k+1}{n}_{p, q}}$ on the band and $0$ off it. -/
noncomputable def pqFermiDiracWeight (p q : ℝ) (k n : ℕ) (x : Fin k → Fin 2) : ℝ :=
  if n - 1 ≤ binarySum x ∧ binarySum x ≤ n then
    (p ^ (n * (k + 1 - n) - (weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2)) *
      q ^ (weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2)) / pqBinom p q (k + 1) n
  else 0

lemma pqFermiDiracWeight_def (p q : ℝ) (k n : ℕ) (x : Fin k → Fin 2) :
    pqFermiDiracWeight p q k n x =
      if n - 1 ≤ binarySum x ∧ binarySum x ≤ n then
        (p ^ (n * (k + 1 - n) - (weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2)) *
          q ^ (weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2)) /
          pqBinom p q (k + 1) n
      else 0 :=
  rfl

lemma isProbDist_pqFermiDiracWeight {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {k n : ℕ}
    (hnk : n ≤ k + 1) :
    ProbabilityTheory.IsProbDist (pqFermiDiracWeight p q k n) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [pqFermiDiracWeight_def]
    split_ifs
    · exact div_nonneg (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg hq _))
        (pqBinom_pos hp hq hnk).le
    · exact le_rfl
  · simp_rw [pqFermiDiracWeight_def, ← Finset.sum_filter, ← Finset.sum_div]
    rw [← pq_hs1_band_repaired hp.ne' q hnk, div_self (pqBinom_pos hp hq hnk).ne']

/-- Canonical `PMF (Fin k → Fin 2)` for the multivariate discrete $(p, q)$-Fermi--Dirac
distribution of the first kind (`main.tex:406` repaired), via
`ProbabilityTheory.IsProbDist.toPMF`. -/
noncomputable def pqFermiDiracPMF {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {k n : ℕ}
    (hnk : n ≤ k + 1) : PMF (Fin k → Fin 2) :=
  (isProbDist_pqFermiDiracWeight hp hq hnk).toPMF

lemma toReal_pqFermiDiracPMF_apply {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {k n : ℕ}
    (hnk : n ≤ k + 1) (x : Fin k → Fin 2) :
    ((pqFermiDiracPMF hp hq hnk) x).toReal = pqFermiDiracWeight p q k n x := by
  rw [pqFermiDiracPMF,
    ProbabilityTheory.IsProbDist.toReal_toPMF_apply (isProbDist_pqFermiDiracWeight hp hq hnk)]

lemma band_weightedDescSum_bounds {k n : ℕ} (hnk : n ≤ k + 1) (x : Fin k → Fin 2)
    (hx : n - 1 ≤ binarySum x ∧ binarySum x ≤ n) :
    n * (n - 1) / 2 ≤ weightedDescSum (fun j ↦ (x j : ℕ)) ∧
      weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2 ≤ n * (k + 1 - n) := by
  have hwt_tri : binarySum x * (binarySum x + 1) / 2 ≤ weightedDescSum (fun j ↦ (x j : ℕ)) :=
    weightedDescSum_ge_triangular x
  have htri_lower : n * (n - 1) / 2 ≤ binarySum x * (binarySum x + 1) / 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have hm : m ≤ binarySum x := hx.1
      rw [Nat.add_sub_cancel, mul_comm (m + 1) m]
      exact Nat.div_le_div_right (Nat.mul_le_mul hm (Nat.succ_le_succ hm))
  have hmin : n * (n - 1) / 2 ≤ weightedDescSum (fun j ↦ (x j : ℕ)) := htri_lower.trans hwt_tri
  have hbin_x_le : binarySum x ≤ k := by
    rw [binarySum_def]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      fun j _ ↦ Nat.lt_succ_iff.mp (x j).2
  let x' : Fin k → Fin 2 := fun j ↦ ⟨1 - (x j : ℕ), by omega⟩
  have hbin_comp : binarySum x' = k - binarySum x := by
    rw [binarySum_def]
    have hadd : (∑ j : Fin k, (x j : ℕ)) + ∑ j : Fin k, (x' j : ℕ) = k := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j : Fin k, (x j : ℕ) + (x' j : ℕ) = 1 := fun j ↦ by
        have : (x j : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (x j).2
        dsimp [x']; omega
      simp [h1]
    have hx'' : (∑ j : Fin k, (x j : ℕ)) = binarySum x := by rw [binarySum_def]
    omega
  have hsum_w : weightedDescSum (fun j ↦ (x j : ℕ)) + weightedDescSum (fun j ↦ (x' j : ℕ)) =
      k * (k + 1) / 2 := by
    rw [weightedDescSum_def, weightedDescSum_def, ← sum_fin_desc_eq_triangular k,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (x j : ℕ) + (x' j : ℕ) = 1 := by
      have : (x j : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (x j).2
      dsimp [x']; omega
    calc
      (k - j.1) * (x j : ℕ) + (k - j.1) * (x' j : ℕ)
        = (k - j.1) * ((x j : ℕ) + (x' j : ℕ)) := by ring
      _ = k - j.1 := by rw [h1, mul_one]
  have htri_comp := weightedDescSum_ge_triangular x'
  rw [hbin_comp] at htri_comp
  have hmax : weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2 ≤ n * (k + 1 - n) := by
    have hev_k := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
    have hev_c := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (k - binarySum x))
    have hev_n : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      cases n with
      | zero => simp
      | succ m =>
        have hev : Even ((m + 1) * m) := mul_comm m (m + 1) ▸ Nat.even_mul_succ_self m
        simpa [Nat.add_sub_cancel] using Nat.two_mul_div_two_of_even hev
    have hle_tri : (k - binarySum x) * (k - binarySum x + 1) ≤ k * (k + 1) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
    rcases hx with ⟨hle, hge⟩
    have h2 : 2 * (weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2) ≤
        2 * (n * (k + 1 - n)) := by
      cases n with
      | zero =>
        simp only [le_zero_iff] at hge
        have hc : k - binarySum x = k := by omega
        rw [hc] at hev_c htri_comp
        omega
      | succ m =>
        have hmin_m : (m + 1) * m / 2 ≤ weightedDescSum (fun j ↦ (x j : ℕ)) := by
          simpa using hmin
        have hevn_m : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
          simpa using hev_n
        have h2w : 2 * weightedDescSum (fun j ↦ (x j : ℕ)) ≤
            k * (k + 1) - (k - binarySum x) * (k - binarySum x + 1) := by omega
        have hdiff_le : k * (k + 1) - (k - binarySum x) * (k - binarySum x + 1) ≤
            (m + 1) * m + 2 * ((m + 1) * (k + 1 - (m + 1))) := by
          zify [hle, hge, hbin_x_le, hnk, hle_tri]
          nlinarith
        have h2mn : 2 * (weightedDescSum (fun j ↦ (x j : ℕ)) - (m + 1) * m / 2) =
            2 * weightedDescSum (fun j ↦ (x j : ℕ)) - (m + 1) * m := by omega
        simp only [Nat.add_sub_cancel]
        omega
    omega
  exact ⟨hmin, hmax⟩

/-- Exact conditional characterization of $(p, q)$-Bernoulli trials (repaired `main.tex:448, 464`):
for $x \in \{0, 1\}^k$ in the band $n - 1 \le \sum x_j \le n$, the conditional probability
$P(X_1 = x_1, \dots, X_k = x_k, X_{k+1} = n - \sum x_j) / P(Y_{k+1} = n)$ equals both
$p^{E_x} q^{n(k+1-n) - E_x} / \binom{k+1}{n}_{p, q}$ (where
$E_x = \sum_{j=1}^k (k - j + 1) x_j - \binom{n}{2}$) and the inverted-parameter Fermi--Dirac
mass `(pqFermiDiracPMF (inv_pos.mpr hp) (inv_pos.mpr hq).le hnk x).toReal`. -/
theorem pq_bernoulli_cond_eq_fermiDirac {p q θ : ℝ} (hp : 0 < p) (hq : 0 < q) (hθ : 0 < θ)
    {k n : ℕ} (hnk : n ≤ k + 1) (x : Fin k → Fin 2)
    (hx : n - 1 ≤ binarySum x ∧ binarySum x ≤ n) :
    ((bernoulliProdPMF k hp hq hθ)
        (Fin.snoc x ⟨n - binarySum x, by omega⟩)).toReal /
      (∑ z : Fin (k + 1) → Fin 2 with binarySum z = n,
        ((bernoulliProdPMF k hp hq hθ) z).toReal) =
      (p ^ (weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2) *
        q ^ (n * (k + 1 - n) - (weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2))) /
        pqBinom p q (k + 1) n ∧
    ((bernoulliProdPMF k hp hq hθ)
        (Fin.snoc x ⟨n - binarySum x, by omega⟩)).toReal /
      (∑ z : Fin (k + 1) → Fin 2 with binarySum z = n,
        ((bernoulliProdPMF k hp hq hθ) z).toReal) =
      ((pqFermiDiracPMF (inv_pos.mpr hp) (inv_pos.mpr hq).le hnk) x).toReal := by
  let xfull : Fin (k + 1) → Fin 2 := Fin.snoc x ⟨n - binarySum x, by omega⟩
  have hbin_full : binarySum xfull = n := by
    simp only [xfull, binarySum_snoc]
    omega
  have hwt_full : weightedDescSum (fun j ↦ (xfull j : ℕ)) =
      weightedDescSum (fun j ↦ (x j : ℕ)) + n := by
    simpa [xfull, hbin_full] using weightedDescSum_binary_snoc x ⟨n - binarySum x, by omega⟩
  obtain ⟨htri_x, hE_le⟩ := band_weightedDescSum_bounds hnk x hx
  have hev_n_succ : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hev_n_pred : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      have hev : Even ((m + 1) * m) := mul_comm m (m + 1) ▸ Nat.even_mul_succ_self m
      simpa [Nat.add_sub_cancel] using Nat.two_mul_div_two_of_even hev
  have hnn : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have h1 : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      have hdiv : (m + 1) * (m + 1 + 1) / 2 = (m + 1) * m / 2 + (m + 1) := by
        rw [h1, Nat.add_mul_div_left _ _ (by decide)]
      simp only [Nat.add_sub_cancel]
      omega
  have hE_eq : weightedDescSum (fun j ↦ (xfull j : ℕ)) - n * (n + 1) / 2 =
      weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2 := by
    omega
  set E := weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2
  have hnum_eval :
      ((bernoulliProdPMF k hp hq hθ) xfull).toReal =
        (θ ^ n * p ^ (k + 1 - n).choose 2 * q ^ n.choose 2 *
          (q ^ (n * (k + 1 - n)) * (p / q) ^ E)) / bernoulliSumDenom p q θ k := by
    rw [toReal_bernoulliProdPMF_apply, prod_bernoulli_weights_factor p q θ hq k n xfull hbin_full,
      hE_eq]
  have hsum_eval := pq_bernoulli_sum_law p q θ hp hq hθ k n hnk
  have hdirect :
      ((bernoulliProdPMF k hp hq hθ) xfull).toReal /
        (∑ z : Fin (k + 1) → Fin 2 with binarySum z = n,
          ((bernoulliProdPMF k hp hq hθ) z).toReal) =
        (p ^ E * q ^ (n * (k + 1 - n) - E)) / pqBinom p q (k + 1) n := by
    rw [hsum_eval, hnum_eval]
    have hden_ne : bernoulliSumDenom p q θ k ≠ 0 := (bernoulliSumDenom_pos hp hq hθ k).ne'
    have hfac_ne : θ ^ n * p ^ (k + 1 - n).choose 2 * q ^ n.choose 2 ≠ 0 := by positivity
    have hbin_ne : pqBinom p q (k + 1) n ≠ 0 := (pqBinom_pos hp hq.le hnk).ne'
    have hdiv_pow : (p / q) ^ E = p ^ E / q ^ E := div_pow p q E
    have hqE : q ^ E ≠ 0 := pow_ne_zero E hq.ne'
    have hadd : n * (k + 1 - n) = (n * (k + 1 - n) - E) + E := (Nat.sub_add_cancel hE_le).symm
    have hpow_simp : q ^ (n * (k + 1 - n)) * (p / q) ^ E =
        p ^ E * q ^ (n * (k + 1 - n) - E) := by
      rw [hdiv_pow]
      conv_lhs => rw [hadd, pow_add]
      field_simp [hqE]
    rw [hpow_simp]
    field_simp [hden_ne, hfac_ne, hbin_ne]
  refine ⟨hdirect, ?_⟩
  rw [hdirect, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def,
    ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), ← pqBinom_inv hp hq hnk]
  set F := n * (k + 1 - n) - E
  have hadd : n * (k + 1 - n) = F + E := (Nat.sub_add_cancel hE_le).symm
  have hbin_ne : pqBinom p q (k + 1) n ≠ 0 := (pqBinom_pos hp hq.le hnk).ne'
  have hp_ne : p ≠ 0 := hp.ne'
  have hq_ne : q ≠ 0 := hq.ne'
  change p ^ E * q ^ F / pqBinom p q (k + 1) n =
    p⁻¹ ^ F * q⁻¹ ^ E / ((p * q)⁻¹ ^ (n * (k + 1 - n)) * pqBinom p q (k + 1) n)
  rw [inv_pow, inv_pow, mul_inv, mul_pow, inv_pow, inv_pow, hadd, pow_add, pow_add]
  field_simp [hbin_ne, hp_ne, hq_ne]

/-- **Canonical `PMF.filter` + `PMF.map` conditional distribution identity** (`main.tex:427-466`
repaired): filtering `bernoulliProdPMF k hp hq hθ` onto `{z | binarySum z = n}` and projecting
via `Fin.init : (Fin (k + 1) → Fin 2) → (Fin k → Fin 2)` equals `pqFermiDiracPMF` at the
inverted parameters `(p⁻¹, q⁻¹)`. -/
theorem pq_bernoulli_filter_map_eq_fermiDirac {p q θ : ℝ} (hp : 0 < p) (hq : 0 < q) (hθ : 0 < θ)
    {k n : ℕ} (hnk : n ≤ k + 1)
    (hex : ∃ z ∈ {z : Fin (k + 1) → Fin 2 | binarySum z = n},
      z ∈ (bernoulliProdPMF k hp hq hθ).support) :
    ((bernoulliProdPMF k hp hq hθ).filter {z | binarySum z = n} hex).map Fin.init =
      pqFermiDiracPMF (inv_pos.mpr hp) (inv_pos.mpr hq).le hnk := by
  ext x
  have hne1 :
      (((bernoulliProdPMF k hp hq hθ).filter {z | binarySum z = n} hex).map Fin.init) x ≠ ⊤ :=
    PMF.apply_ne_top _ _
  have hne2 : (pqFermiDiracPMF (inv_pos.mpr hp) (inv_pos.mpr hq).le hnk) x ≠ ⊤ :=
    PMF.apply_ne_top _ _
  apply (ENNReal.toReal_eq_toReal_iff' hne1 hne2).mp
  have hsum_ind :
      (∑' a' : Fin (k + 1) → Fin 2,
        {z : Fin (k + 1) → Fin 2 | binarySum z = n}.indicator
          (bernoulliProdPMF k hp hq hθ) a') =
      ∑ z : Fin (k + 1) → Fin 2 with binarySum z = n, (bernoulliProdPMF k hp hq hθ) z := by
    rw [tsum_eq_sum (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : binarySum z = n
    · rw [Set.indicator_of_mem hz, ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]
    · rw [Set.indicator_of_notMem hz, ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
  have hsum_pos_real :
      0 < ∑ z : Fin (k + 1) → Fin 2 with binarySum z = n,
        ((bernoulliProdPMF k hp hq hθ) z).toReal := by
    rcases hex with ⟨z₀, hz₀, _⟩
    refine Finset.sum_pos' (fun _ _ ↦ ENNReal.toReal_nonneg) ⟨z₀, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀⟩
    · exact ENNReal.toReal_pos (mem_support_bernoulliProdPMF k hp hq hθ z₀) (PMF.apply_ne_top _ _)
  have hsum_ne_top :
      (∑ z : Fin (k + 1) → Fin 2 with binarySum z = n, (bernoulliProdPMF k hp hq hθ) z) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.apply_ne_top _ _
  have hsum_toReal :
      (∑ z : Fin (k + 1) → Fin 2 with binarySum z = n, (bernoulliProdPMF k hp hq hθ) z).toReal =
        ∑ z : Fin (k + 1) → Fin 2 with binarySum z = n,
          ((bernoulliProdPMF k hp hq hθ) z).toReal :=
    ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h),
    ENNReal.toReal_sum (fun z _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · simp)]
  by_cases hx : n - 1 ≤ binarySum x ∧ binarySum x ≤ n
  · let xfull : Fin (k + 1) → Fin 2 := Fin.snoc x ⟨n - binarySum x, by omega⟩
    have hxfull_init : Fin.init xfull = x := Fin.init_snoc _ _
    have hxfull_bin : binarySum xfull = n := by
      simp only [xfull, binarySum_snoc]
      omega
    have huniq : ∀ z : Fin (k + 1) → Fin 2,
        x = Fin.init z → binarySum z = n → z = xfull := by
      intro z hinit hbin
      have hz_last : (z (Fin.last k) : ℕ) = n - binarySum x := by
        have hsnoc := congrArg binarySum (Fin.snoc_init_self z)
        rw [binarySum_snoc, ← hinit] at hsnoc
        omega
      rw [← Fin.snoc_init_self z, ← hinit]
      congr 1
      ext
      exact hz_last
    rw [Finset.sum_eq_single xfull]
    · split_ifs with hinit
      · rw [PMF.filter_apply, Set.indicator_of_mem hxfull_bin, hsum_ind,
          ENNReal.toReal_mul, ENNReal.toReal_inv, hsum_toReal, ← div_eq_mul_inv]
        exact (pq_bernoulli_cond_eq_fermiDirac hp hq hθ hnk x hx).2
      · exact absurd hxfull_init.symm hinit
    · intro z _ hne
      split_ifs with hinit
      · by_cases hbin : binarySum z = n
        · exact absurd (huniq z hinit hbin) hne
        · rw [PMF.filter_apply_eq_zero_of_notMem _ hbin, ENNReal.toReal_zero]
      · rfl
    · intro hxmem
      exact absurd (Finset.mem_univ xfull) hxmem
  · rw [Finset.sum_eq_zero]
    · rw [toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    · intro z _
      split_ifs with hinit
      · have hnot : binarySum z ≠ n := by
          intro hbin
          have hsnoc := congrArg binarySum (Fin.snoc_init_self z)
          rw [binarySum_snoc, ← hinit] at hsnoc
          have hle : (z (Fin.last k) : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (z (Fin.last k)).2
          exact hx ⟨by omega, by omega⟩
        rw [PMF.filter_apply_eq_zero_of_notMem _ hnot, ENNReal.toReal_zero]
      · rfl

end FermiDiracBandPMF

end Papers.arxiv_2305_18194

