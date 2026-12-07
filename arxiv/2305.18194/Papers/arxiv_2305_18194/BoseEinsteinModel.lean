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

public import Papers.arxiv_2305_18194.Defs
public import Papers.arxiv_2305_18194.HypergeometricSums
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Distributions.Geometric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathcal{R}(p, q)$-Bose--Einstein Stochastic Model (Section 4, Sound Constructions)

This module formalizes the sound probabilistic constructions and identities in Section 4 of
`arXiv:2305.18194v1` using canonical `ProbabilityTheory.geometricMeasure`,
`MeasureTheory.Measure.toPMF`, `ProbabilityTheory.IsProbDist.toPMF`, `PMF.filter`, `PMF.map`,
`PMF.bind`, and `PMF.pure` carriers under standard Lean axioms:

1. **Independent $(p, q)$-geometric trials (`geomSuccessParam`, `geomTrialPMF`, `natProdPMF`,
   `geomProdPMF`)** (`main.tex:833, 850`): constructed from
   `ProbabilityTheory.geometricMeasure` and `MeasureTheory.Measure.toPMF`.
2. **Exact sum law `pq_geom_sum_law`** (repaired `main.tex:855`): exact evaluation of
   $P(\sum_{i=0}^k W_i = n)$ with the missing $\tau_1^{-(kn + k(k+1)/2)}$ factor restored.
3. **Repaired Bose--Einstein `PMF` and conditional characterization (`pqBoseEinsteinWeight`,
   `pqBoseEinsteinFinPMF`, `pqBoseEinsteinPMF`, `pq_geom_cond_eq_boseEinstein`,
   `pq_geom_filter_map_eq_boseEinstein`)** (`main.tex:823, 864, 880` repaired).
4. **Exact marginals, weighted factorial moments, covariance, and falling-factorial squaring**
   (`pq_boseEinstein_marginal_fst`, `pq_boseEinstein_fact_moment_fst`,
   `pq_boseEinstein_bivariate_marginal`, `pq_boseEinstein_weighted_snd`,
   `pq_boseEinstein_mixed_moment`, `pq_boseEinstein_cov`, `pqNumber_sq_eq`)
   (repaired `main.tex:892-1115`, `main.tex:1057`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2305_18194

section GeometricTrialsAndSumLaw

/-- Success probability $1 - \theta (\tau_2 / \tau_1)^j$ of the $j$-th $(p, q)$-geometric trial
(`main.tex:833`, 0-based `j : ℕ`). -/
noncomputable def geomSuccessProb (τ₁ τ₂ θ : ℝ) (j : ℕ) : ℝ := 1 - θ * (τ₂ / τ₁) ^ j

lemma geomSuccessProb_def (τ₁ τ₂ θ : ℝ) (j : ℕ) :
    geomSuccessProb τ₁ τ₂ θ j = 1 - θ * (τ₂ / τ₁) ^ j := by unfold geomSuccessProb; rfl

private lemma geomSuccessProb_pos {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (j : ℕ) : 0 < geomSuccessProb τ₁ τ₂ θ j := by
  have hτ₁ : 0 < τ₁ := hτ₂.trans_le hτ
  have hpow : (τ₂ / τ₁) ^ j ≤ 1 :=
    pow_le_one₀ (div_nonneg hτ₂.le hτ₁.le) ((div_le_one hτ₁).mpr hτ)
  have hmul : θ * (τ₂ / τ₁) ^ j < 1 := (mul_le_of_le_one_right hθ₀.le hpow).trans_lt hθ₁
  rw [geomSuccessProb_def]; linarith

private lemma geomSuccessProb_lt_one {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁)
    (hθ₀ : 0 < θ) (j : ℕ) : geomSuccessProb τ₁ τ₂ θ j < 1 := by
  have hpos := mul_pos hθ₀ (pow_pos (div_pos hτ₂ (hτ₂.trans_le hτ)) j)
  rw [geomSuccessProb_def]; linarith

/-- Unit-interval parameter `geomSuccessParam` for `ProbabilityTheory.geometricMeasure` at
success probability $1 - \theta (\tau_2 / \tau_1)^j$. -/
noncomputable def geomSuccessParam {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (j : ℕ) : unitInterval :=
  ⟨geomSuccessProb τ₁ τ₂ θ j,
    ⟨(geomSuccessProb_pos hτ₂ hτ hθ₀ hθ₁ j).le, (geomSuccessProb_lt_one hτ₂ hτ hθ₀ j).le⟩⟩

@[simp]
lemma coe_geomSuccessParam {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (j : ℕ) :
    ((geomSuccessParam hτ₂ hτ hθ₀ hθ₁ j : unitInterval) : ℝ) = 1 - θ * (τ₂ / τ₁) ^ j := by
  unfold geomSuccessParam geomSuccessProb; rfl

private lemma geomSuccessParam_ne_zero {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (j : ℕ) : geomSuccessParam hτ₂ hτ hθ₀ hθ₁ j ≠ 0 := by
  intro h
  have hcoe : ((geomSuccessParam hτ₂ hτ hθ₀ hθ₁ j : unitInterval) : ℝ) = 0 :=
    congrArg Subtype.val h
  have hpos := geomSuccessProb_pos hτ₂ hτ hθ₀ hθ₁ j
  rw [coe_geomSuccessParam, ← geomSuccessProb_def] at hcoe; linarith

/-- Canonical `PMF ℕ` for the $j$-th independent $(p, q)$-geometric trial (`main.tex:833, 850`),
constructed via `MeasureTheory.Measure.toPMF` on `ProbabilityTheory.geometricMeasure`. -/
noncomputable def geomTrialPMF {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (j : ℕ) : PMF ℕ :=
  (ProbabilityTheory.geometricMeasure (geomSuccessParam hτ₂ hτ hθ₀ hθ₁ j)).toPMF

lemma geomTrialPMF_def {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (j : ℕ) :
    geomTrialPMF hτ₂ hτ hθ₀ hθ₁ j =
      (ProbabilityTheory.geometricMeasure (geomSuccessParam hτ₂ hτ hθ₀ hθ₁ j)).toPMF := by
  unfold geomTrialPMF; rfl

/-- Exact real mass formula for `geomTrialPMF`:
$P(W_j = w) = (\theta (\tau_2 / \tau_1)^j)^w (1 - \theta (\tau_2 / \tau_1)^j)
= \tau_1^{-j(w+1)} (\theta \tau_2^j)^w (\tau_1^j - \theta \tau_2^j)$ (`main.tex:850`). -/
@[simp]
lemma toReal_geomTrialPMF_apply {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (j w : ℕ) :
    ((geomTrialPMF hτ₂ hτ hθ₀ hθ₁ j) w).toReal =
      (θ * (τ₂ / τ₁) ^ j) ^ w * (1 - θ * (τ₂ / τ₁) ^ j) := by
  rw [geomTrialPMF_def, MeasureTheory.Measure.toPMF_apply,
    ProbabilityTheory.geometricMeasure_singleton (geomSuccessParam_ne_zero hτ₂ hτ hθ₀ hθ₁ j),
    ENNReal.toReal_ofReal (ProbabilityTheory.geometricMeasure_nonneg _ _), coe_geomSuccessParam]
  ring

lemma toReal_geomTrialPMF_apply_eq {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (j w : ℕ) :
    ((geomTrialPMF hτ₂ hτ hθ₀ hθ₁ j) w).toReal =
      τ₁ ^ (-((j * (w + 1) : ℕ) : ℤ)) * (θ * τ₂ ^ j) ^ w * (τ₁ ^ j - θ * τ₂ ^ j) := by
  rw [toReal_geomTrialPMF_apply, zpow_neg, zpow_natCast, mul_pow, mul_add, mul_one, pow_add]
  simp_rw [div_pow, ← pow_mul]; field_simp [(hτ₂.trans_le hτ).ne']; ring

private lemma geomTrialPMF_ne_zero {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (j w : ℕ) : geomTrialPMF hτ₂ hτ hθ₀ hθ₁ j w ≠ 0 := by
  intro hzero
  have htr : ((geomTrialPMF hτ₂ hτ hθ₀ hθ₁ j) w).toReal = 0 := by simp [hzero]
  rw [toReal_geomTrialPMF_apply, ← geomSuccessProb_def] at htr
  have h1 := pow_pos (mul_pos hθ₀ (pow_pos (div_pos hτ₂ (hτ₂.trans_le hτ)) j)) w
  exact (mul_pos h1 (geomSuccessProb_pos hτ₂ hτ hθ₀ hθ₁ j)).ne' htr

/-- Recursive independent product `PMF (Fin m → ℕ)` built from `PMF.pure`, `PMF.bind`, and
`PMF.map` over `P : Fin m → PMF ℕ`. -/
noncomputable def natProdPMF : ∀ {m : ℕ}, (Fin m → PMF ℕ) → PMF (Fin m → ℕ)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, P => (P 0).bind fun hd ↦ (natProdPMF (Fin.tail P)).map (Fin.cons hd)

lemma natProdPMF_zero (P : Fin 0 → PMF ℕ) : natProdPMF P = PMF.pure Fin.elim0 := by
  unfold natProdPMF; rfl

lemma natProdPMF_succ {m : ℕ} (P : Fin (m + 1) → PMF ℕ) :
    natProdPMF P = (P 0).bind fun hd ↦ (natProdPMF (Fin.tail P)).map (Fin.cons hd) := by
  conv_lhs => rw [natProdPMF]

/-- Pointwise evaluation formula for `natProdPMF`. -/
@[simp, grind =]
theorem natProdPMF_apply : ∀ {m : ℕ} (P : Fin m → PMF ℕ) (f : Fin m → ℕ),
    natProdPMF P f = ∏ i : Fin m, P i (f i)
  | 0, _, f => by have hf := Subsingleton.elim f Fin.elim0; subst hf; simp [natProdPMF_zero]
  | m + 1, P, f => by
    classical
    rw [natProdPMF_succ, PMF.bind_apply]
    have hsplit : ∀ hd : ℕ, ((natProdPMF (Fin.tail P)).map (Fin.cons hd)) f =
        if hd = f 0 then natProdPMF (Fin.tail P) (Fin.tail f) else 0 := fun hd ↦ by
      rw [PMF.map_apply]
      by_cases hhd : hd = f 0
      · subst hhd; simp only [↓reduceIte]
        rw [tsum_eq_single (Fin.tail f)]
        · simp [Fin.cons_self_tail]
        · intro tl htl; split_ifs with heq
          · exact absurd (congrArg Fin.tail heq).symm (by simpa only [Fin.tail_cons] using htl)
          · rfl
      · simp only [hhd, ↓reduceIte]; refine tsum_eq_zero_iff.mpr fun tl ↦ ?_; split_ifs with heq
        · exact absurd (congrArg (fun g : Fin (m + 1) → ℕ ↦ g 0) heq).symm (by simpa using hhd)
        · rfl
    simp_rw [hsplit]
    rw [tsum_eq_single (f 0) (fun hd hhd ↦ by simp [hhd]), ite_eq_left_iff.mpr (by simp),
      natProdPMF_apply (Fin.tail P) (Fin.tail f), Fin.prod_univ_succ]; rfl

lemma toReal_natProdPMF_apply {m : ℕ} (P : Fin m → PMF ℕ) (f : Fin m → ℕ) :
    (natProdPMF P f).toReal = ∏ i : Fin m, (P i (f i)).toReal := by
  rw [natProdPMF_apply, ENNReal.toReal_prod]

/-- Joint product `PMF (Fin (k + 1) → ℕ)` of $k + 1$ independent $(p, q)$-geometric trials
(`main.tex:850`). -/
noncomputable def geomProdPMF (k : ℕ) {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) : PMF (Fin (k + 1) → ℕ) :=
  natProdPMF fun i : Fin (k + 1) ↦ geomTrialPMF hτ₂ hτ hθ₀ hθ₁ i.1

lemma geomProdPMF_def (k : ℕ) {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) :
    geomProdPMF k hτ₂ hτ hθ₀ hθ₁ =
      natProdPMF fun i : Fin (k + 1) ↦ geomTrialPMF hτ₂ hτ hθ₀ hθ₁ i.1 := by
  unfold geomProdPMF; rfl

@[simp]
lemma toReal_geomProdPMF_apply (k : ℕ) {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (w : Fin (k + 1) → ℕ) :
    ((geomProdPMF k hτ₂ hτ hθ₀ hθ₁) w).toReal =
      ∏ i : Fin (k + 1), ((θ * (τ₂ / τ₁) ^ i.1) ^ w i * (1 - θ * (τ₂ / τ₁) ^ i.1)) := by
  rw [geomProdPMF_def, toReal_natProdPMF_apply]; simp_rw [toReal_geomTrialPMF_apply]

lemma geomProdPMF_ne_zero (k : ℕ) {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (w : Fin (k + 1) → ℕ) :
    geomProdPMF k hτ₂ hτ hθ₀ hθ₁ w ≠ 0 := by
  rw [geomProdPMF_def, natProdPMF_apply]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ geomTrialPMF_ne_zero hτ₂ hτ hθ₀ hθ₁ i.1 (w i)

lemma mem_support_geomProdPMF (k : ℕ) {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (w : Fin (k + 1) → ℕ) :
    w ∈ (geomProdPMF k hτ₂ hτ hθ₀ hθ₁).support :=
  (PMF.mem_support_iff _ _).2 (geomProdPMF_ne_zero k hτ₂ hτ hθ₀ hθ₁ w)

private lemma sum_fin_val_eq_tri (k : ℕ) : ∑ i : Fin (k + 1), i.1 = k * (k + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) (k + 1), Finset.sum_range_id,
    Nat.add_sub_cancel, mul_comm]

private lemma geomProdPMF_weight_factor {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (k n : ℕ) (w : Fin (k + 1) → ℕ)
    (hw : ∑ i : Fin (k + 1), w i = n) :
    ((geomProdPMF k hτ₂ hτ hθ₀ hθ₁) w).toReal =
      θ ^ n * (∏ i : Fin (k + 1), (1 - θ * (τ₂ / τ₁) ^ i.1)) *
        (τ₂ / τ₁) ^ weightedAscSum (Fin.tail w) := by
  rw [toReal_geomProdPMF_apply]
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  have hpow : (∑ i : Fin (k + 1), i.1 * w i) = weightedAscSum (Fin.tail w) := by
    rw [Fin.sum_univ_succ, Fin.val_zero, zero_mul, zero_add]; rfl
  rw [hw, hpow]; ring

private lemma prod_one_sub_geom_eq (τ₁ τ₂ θ : ℝ) (hτ₁ : τ₁ ≠ 0) (k : ℕ) :
    (∏ i : Fin (k + 1), (1 - θ * (τ₂ / τ₁) ^ i.1)) =
      τ₁ ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * ∏ i : Fin (k + 1), (τ₁ ^ i.1 - θ * τ₂ ^ i.1) := by
  have hterm : ∀ i : Fin (k + 1),
      1 - θ * (τ₂ / τ₁) ^ i.1 = (τ₁ ^ i.1 - θ * τ₂ ^ i.1) / τ₁ ^ i.1 := fun i ↦ by
    rw [div_pow]; field_simp [pow_ne_zero i.1 hτ₁]
  simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_fin_val_eq_tri]
  rw [zpow_neg, zpow_natCast, div_eq_inv_mul]

/-- **Exact sum law for $(p, q)$-geometric trials** (repairing `main.tex:855` by restoring the
missing $\tau_1^{-(kn + k(k+1)/2)}$ normalization factor):
$P(\sum_{i=0}^k W_i = n) = \theta^n \binom{k + n}{n}_{\tau_2 / \tau_1}
\prod_{i=0}^k (1 - \theta (\tau_2 / \tau_1)^i)
= \theta^n \tau_1^{-(kn + k(k+1)/2)} \binom{k + n}{n}_{\tau_1, \tau_2}
\prod_{i=0}^k (\tau_1^i - \theta \tau_2^i)$. -/
theorem pq_geom_sum_law {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (k n : ℕ) :
    (∑ w : Fin (k + 1) → Fin (n + 1) with (∑ i : Fin (k + 1), (w i : ℕ)) = n,
        ((geomProdPMF k hτ₂ hτ hθ₀ hθ₁) (fun i ↦ (w i : ℕ))).toReal) =
      θ ^ n * QAnalogue.qBinom (τ₂ / τ₁) (k + n) n *
        ∏ i : Fin (k + 1), (1 - θ * (τ₂ / τ₁) ^ i.1) ∧
    (∑ w : Fin (k + 1) → Fin (n + 1) with (∑ i : Fin (k + 1), (w i : ℕ)) = n,
        ((geomProdPMF k hτ₂ hτ hθ₀ hθ₁) (fun i ↦ (w i : ℕ))).toReal) =
      θ ^ n * τ₁ ^ (-((k * n + k * (k + 1) / 2 : ℕ) : ℤ)) * QCalculus.pqBinom τ₁ τ₂ (k + n) n *
        ∏ i : Fin (k + 1), (τ₁ ^ i.1 - θ * τ₂ ^ i.1) := by
  have hsum_congr :
      (∑ w : Fin (k + 1) → Fin (n + 1) with (∑ i : Fin (k + 1), (w i : ℕ)) = n,
        ((geomProdPMF k hτ₂ hτ hθ₀ hθ₁) (fun i ↦ (w i : ℕ))).toReal) =
      θ ^ n * (∏ i : Fin (k + 1), (1 - θ * (τ₂ / τ₁) ^ i.1)) *
        ∑ w : Fin (k + 1) → Fin (n + 1) with (∑ i : Fin (k + 1), (w i : ℕ)) = n,
          (τ₂ / τ₁) ^ weightedAscSum (Fin.tail fun i ↦ (w i : ℕ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w hw ↦
      geomProdPMF_weight_factor hτ₂ hτ hθ₀ hθ₁ k n (fun i ↦ (w i : ℕ))
        (Finset.mem_filter.mp hw).2
  have hbij :
      (∑ w : Fin (k + 1) → Fin (n + 1) with (∑ i : Fin (k + 1), (w i : ℕ)) = n,
        (τ₂ / τ₁) ^ weightedAscSum (Fin.tail fun i ↦ (w i : ℕ))) =
      ∑ r : Fin k → Fin (n + 1) with (∑ j : Fin k, (r j : ℕ)) ≤ n,
        (τ₂ / τ₁) ^ weightedAscSum (fun j ↦ (r j : ℕ)) := by
    refine Finset.sum_nbij' (i := fun w ↦ Fin.tail w)
      (j := fun r ↦ Fin.cons ⟨n - ∑ j : Fin k, (r j : ℕ), by omega⟩ r)
      (fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp hw).2; rw [Fin.sum_univ_succ] at h
        simp only [Fin.tail]; omega⟩))
      (fun r hr ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp hr).2
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega⟩))
      (fun w hw ↦ by
        have h := (Finset.mem_filter.mp hw).2; rw [Fin.sum_univ_succ] at h
        ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
        change (n - ∑ j : Fin k, (w j.succ : ℕ)) = (w 0 : ℕ); omega)
      (fun _ _ ↦ by ext j; rfl) (fun _ _ ↦ rfl)
  have hq :
      (∑ w : Fin (k + 1) → Fin (n + 1) with (∑ i : Fin (k + 1), (w i : ℕ)) = n,
        ((geomProdPMF k hτ₂ hτ hθ₀ hθ₁) (fun i ↦ (w i : ℕ))).toReal) =
      θ ^ n * QAnalogue.qBinom (τ₂ / τ₁) (k + n) n *
        ∏ i : Fin (k + 1), (1 - θ * (τ₂ / τ₁) ^ i.1) := by
    rw [hsum_congr, hbij, charalambides_hs2]; ring
  refine ⟨hq, ?_⟩
  have hτ₁ : τ₁ ≠ 0 := (hτ₂.trans_le hτ).ne'
  rw [hq, prod_one_sub_geom_eq τ₁ τ₂ θ hτ₁ k,
    show QAnalogue.qBinom (τ₂ / τ₁) (k + n) n =
        τ₁ ^ (-((k * n : ℕ) : ℤ)) * QCalculus.pqBinom τ₁ τ₂ (k + n) n from by
      rw [pqBinom_eq_pow_mul_qBinom hτ₁ τ₂ (k + n) n, qBinom_eq_qAnalogue_qBinom,
        Nat.add_sub_cancel, mul_comm n k, zpow_neg, zpow_natCast,
        inv_mul_cancel_left₀ (pow_ne_zero _ hτ₁)],
    Nat.cast_add, neg_add, zpow_add₀ hτ₁]
  ring

private lemma tsum_indicator_sum_eq_fintype {k : ℕ} {α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] (f : (Fin (k + 1) → ℕ) → α) (n : ℕ) :
    (∑' w : Fin (k + 1) → ℕ, {w : Fin (k + 1) → ℕ | ∑ i : Fin (k + 1), w i = n}.indicator f w) =
      ∑ w : Fin (k + 1) → Fin (n + 1) with (∑ i : Fin (k + 1), (w i : ℕ)) = n,
        f (fun i ↦ (w i : ℕ)) := by
  classical
  let g : (Fin (k + 1) → Fin (n + 1)) → (Fin (k + 1) → ℕ) := fun w i ↦ (w i : ℕ)
  let F : Finset (Fin (k + 1) → Fin (n + 1)) :=
    Finset.univ.filter fun w ↦ (∑ i : Fin (k + 1), (w i : ℕ)) = n
  have hsupp : ∀ w : Fin (k + 1) → ℕ, w ∉ F.image g →
      {w : Fin (k + 1) → ℕ | ∑ i : Fin (k + 1), w i = n}.indicator f w = 0 := fun w hw ↦ by
    rw [Set.indicator_apply_eq_zero]; intro hsum; exfalso; apply hw; rw [Finset.mem_image]
    have hlt : ∀ i : Fin (k + 1), w i < n + 1 := fun i ↦ by
      have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (w j)) (Finset.mem_univ i)
      rw [Set.mem_ofPred_eq] at hsum; omega
    exact ⟨fun i ↦ ⟨w i, hlt i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩, rfl⟩
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun u _ v _ huv ↦ by ext i; exact congrFun huv i)]
  exact Finset.sum_congr rfl fun w hw ↦ Set.indicator_of_mem (Finset.mem_filter.mp hw).2 f

private lemma toReal_tsum_indicator_geomProdPMF (k n : ℕ) {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂)
    (hτ : τ₂ ≤ τ₁) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (∑' w : Fin (k + 1) → ℕ,
        {w : Fin (k + 1) → ℕ | ∑ i : Fin (k + 1), w i = n}.indicator
          (geomProdPMF k hτ₂ hτ hθ₀ hθ₁) w).toReal =
      ∑ w : Fin (k + 1) → Fin (n + 1) with (∑ i : Fin (k + 1), (w i : ℕ)) = n,
        ((geomProdPMF k hτ₂ hτ hθ₀ hθ₁) (fun i ↦ (w i : ℕ))).toReal := by
  rw [tsum_indicator_sum_eq_fintype (geomProdPMF k hτ₂ hτ hθ₀ hθ₁) n,
    ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _]

end GeometricTrialsAndSumLaw

section RepairedBoseEinsteinPMF

/-- Canonical weight function of the multivariate discrete $(p, q)$-Bose--Einstein uniform
distribution of the second kind on $k$ urns with $n$ balls (`main.tex:823` repaired):
evaluates to $p^{k n - \sum_{j=1}^k (k - j + 1) x_j} q^{\sum_{j=1}^k (k - j + 1) x_j} /
\binom{k + n}{n}_{p, q}$ for $\sum_{j=1}^k x_j \le n$ and $0$ otherwise. -/
noncomputable def pqBoseEinsteinWeight (p q : ℝ) (k n : ℕ) (x : Fin k → ℕ) : ℝ :=
  if (∑ j : Fin k, x j) ≤ n then
    (p ^ (k * n - weightedDescSum x) * q ^ weightedDescSum x) / QCalculus.pqBinom p q (k + n) n
  else 0

lemma pqBoseEinsteinWeight_def (p q : ℝ) (k n : ℕ) (x : Fin k → ℕ) :
    pqBoseEinsteinWeight p q k n x =
      if (∑ j : Fin k, x j) ≤ n then
        (p ^ (k * n - weightedDescSum x) * q ^ weightedDescSum x) / QCalculus.pqBinom p q (k + n) n
      else 0 := by unfold pqBoseEinsteinWeight; rfl

private lemma weightedDescSum_le_mul {k n : ℕ} {x : Fin k → ℕ}
    (hx : (∑ j : Fin k, x j) ≤ n) : weightedDescSum x ≤ k * n := by
  rw [weightedDescSum_def]
  calc
    ∑ j : Fin k, (k - j.1) * x j ≤ ∑ j : Fin k, k * x j :=
      Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (Nat.sub_le k j.1)
    _ = k * ∑ j : Fin k, x j := by rw [Finset.mul_sum]
    _ ≤ k * n := Nat.mul_le_mul_left k hx

/-- Verification that `pqBoseEinsteinWeight p q k n` restricted to `Fin k → Fin (n + 1)` satisfies
`ProbabilityTheory.IsProbDist` for $0 < p$ and $0 \le q$. -/
lemma isProbDist_pqBoseEinsteinWeight {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n : ℕ) :
    ProbabilityTheory.IsProbDist
      (fun x : Fin k → Fin (n + 1) ↦ pqBoseEinsteinWeight p q k n (fun j ↦ (x j : ℕ))) := by
  rw [ProbabilityTheory.isProbDist_iff]
  have hden : 0 < QCalculus.pqBinom p q (k + n) n :=
    pqBinom_pos_of_nonneg hp hq (Nat.le_add_left n k)
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [pqBoseEinsteinWeight_def]; split_ifs
    · exact div_nonneg (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg hq _)) hden.le
    · exact le_rfl
  · simp_rw [pqBoseEinsteinWeight_def, ← Finset.sum_filter, ← Finset.sum_div]
    have hsum_rev : ∀ x : Fin k → Fin (n + 1),
        (∑ j : Fin k, (x (Fin.rev j) : ℕ)) = ∑ j : Fin k, (x j : ℕ) := fun x ↦
      Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl)
    have hrev :
        (∑ x : Fin k → Fin (n + 1) with (∑ j : Fin k, (x j : ℕ)) ≤ n,
          p ^ (k * n - weightedDescSum (fun j ↦ (x j : ℕ))) *
            q ^ weightedDescSum (fun j ↦ (x j : ℕ))) =
        ∑ r : Fin k → Fin (n + 1) with (∑ j : Fin k, (r j : ℕ)) ≤ n,
          p ^ (k * n - weightedAscSum (fun j ↦ (r j : ℕ))) *
            q ^ weightedAscSum (fun j ↦ (r j : ℕ)) :=
      Finset.sum_nbij' (i := fun x j ↦ x (Fin.rev j)) (j := fun r j ↦ r (Fin.rev j))
        (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hsum_rev]; exact (Finset.mem_filter.mp hx).2⟩))
        (fun r hr ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hsum_rev]; exact (Finset.mem_filter.mp hr).2⟩))
        (fun _ _ ↦ by ext j; simp) (fun _ _ ↦ by ext j; simp)
        (fun x _ ↦ by have hwt := weightedAscSum_rev (fun j ↦ (x j : ℕ)); rw [hwt])
    rw [hrev, ← pq_hs2_repaired hp.ne' q k n, div_self hden.ne']

/-- Finite-domain `PMF (Fin k → Fin (n + 1))` for the repaired $(p, q)$-Bose--Einstein
distribution (`main.tex:823`). -/
noncomputable def pqBoseEinsteinFinPMF {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n : ℕ) :
    PMF (Fin k → Fin (n + 1)) :=
  (isProbDist_pqBoseEinsteinWeight hp hq k n).toPMF

lemma pqBoseEinsteinFinPMF_def {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n : ℕ) :
    pqBoseEinsteinFinPMF hp hq k n = (isProbDist_pqBoseEinsteinWeight hp hq k n).toPMF := by
  unfold pqBoseEinsteinFinPMF; rfl

@[simp]
lemma toReal_pqBoseEinsteinFinPMF_apply {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n : ℕ)
    (x : Fin k → Fin (n + 1)) :
    ((pqBoseEinsteinFinPMF hp hq k n) x).toReal =
      pqBoseEinsteinWeight p q k n (fun j ↦ (x j : ℕ)) := by
  rw [pqBoseEinsteinFinPMF_def,
    ProbabilityTheory.IsProbDist.toReal_toPMF_apply (isProbDist_pqBoseEinsteinWeight hp hq k n)]

/-- Canonical `PMF (Fin k → ℕ)` for the multivariate discrete $(p, q)$-Bose--Einstein
distribution of the second kind (`main.tex:823` repaired), via `PMF.map` from
`pqBoseEinsteinFinPMF`. -/
noncomputable def pqBoseEinsteinPMF {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n : ℕ) :
    PMF (Fin k → ℕ) :=
  (pqBoseEinsteinFinPMF hp hq k n).map (fun x j ↦ (x j : ℕ))

lemma pqBoseEinsteinPMF_def {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n : ℕ) :
    pqBoseEinsteinPMF hp hq k n =
      (pqBoseEinsteinFinPMF hp hq k n).map (fun x j ↦ (x j : ℕ)) := by
  unfold pqBoseEinsteinPMF; rfl

@[simp]
lemma toReal_pqBoseEinsteinPMF_apply {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n : ℕ)
    (x : Fin k → ℕ) :
    ((pqBoseEinsteinPMF hp hq k n) x).toReal = pqBoseEinsteinWeight p q k n x := by
  classical
  rw [pqBoseEinsteinPMF_def, PMF.map_apply, tsum_eq_sum (s := Finset.univ)
    (fun _ h ↦ absurd (Finset.mem_univ _) h),
    ENNReal.toReal_sum fun u _ ↦ by split_ifs <;> [exact PMF.apply_ne_top _ _; simp]]
  by_cases hx : (∑ j : Fin k, x j) ≤ n
  · have hlt : ∀ j : Fin k, x j < n + 1 := fun j ↦ by
      have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (x i)) (Finset.mem_univ j); omega
    let u₀ : Fin k → Fin (n + 1) := fun j ↦ ⟨x j, hlt j⟩
    rw [Finset.sum_eq_single u₀]
    · simp [u₀]
    · intro u _ hu; split_ifs with heq
      · exact absurd (by ext j; exact (congrFun heq j).symm) hu
      · rfl
    · intro hu; exact absurd (Finset.mem_univ u₀) hu
  · rw [Finset.sum_eq_zero]
    · rw [pqBoseEinsteinWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    · intro u _; split_ifs with heq
      · rw [toReal_pqBoseEinsteinFinPMF_apply, pqBoseEinsteinWeight_def, ← heq]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
      · rfl

/-- Exact conditional characterization of $(p, q)$-geometric trials (repairing
`main.tex:864, 880`): for $x \in \mathbb{N}^k$ with $\sum_{j=0}^{k-1} x_j \le n$, the
conditional probability $P(W_0 = x_0, \dots, W_{k-1} = x_{k-1}, W_k = n - \sum x_j) /
P(U_{k+1} = n)$ equals both $p^{W_x} q^{k n - W_x} / \binom{k + n}{n}_{p, q}$ (where
$W_x = \sum_{j=0}^{k-1} (k - j) x_j$) and the inverted-parameter Bose--Einstein mass
`(pqBoseEinsteinPMF (inv_pos.mpr hp) (inv_pos.mpr hq).le k n x).toReal`. -/
theorem pq_geom_cond_eq_boseEinstein {p q θ : ℝ} (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {k n : ℕ} (x : Fin k → ℕ)
    (hx : (∑ j : Fin k, x j) ≤ n) :
    ((geomProdPMF k hq hqp hθ₀ hθ₁) (Fin.snoc x (n - ∑ j : Fin k, x j))).toReal /
      (∑ z : Fin (k + 1) → Fin (n + 1) with (∑ i : Fin (k + 1), (z i : ℕ)) = n,
        ((geomProdPMF k hq hqp hθ₀ hθ₁) (fun i ↦ (z i : ℕ))).toReal) =
      (p ^ weightedDescSum x * q ^ (k * n - weightedDescSum x)) / QCalculus.pqBinom p q (k + n) n ∧
    ((geomProdPMF k hq hqp hθ₀ hθ₁) (Fin.snoc x (n - ∑ j : Fin k, x j))).toReal /
      (∑ z : Fin (k + 1) → Fin (n + 1) with (∑ i : Fin (k + 1), (z i : ℕ)) = n,
        ((geomProdPMF k hq hqp hθ₀ hθ₁) (fun i ↦ (z i : ℕ))).toReal) =
      ((pqBoseEinsteinPMF (inv_pos.mpr hp) (inv_pos.mpr hq).le k n) x).toReal := by
  set xfull : Fin (k + 1) → ℕ := Fin.snoc x (n - ∑ j : Fin k, x j)
  set S : ℝ := ∑ z : Fin (k + 1) → Fin (n + 1) with (∑ i : Fin (k + 1), (z i : ℕ)) = n,
    ((geomProdPMF k hq hqp hθ₀ hθ₁) (fun i ↦ (z i : ℕ))).toReal
  have hsum_full : (∑ i : Fin (k + 1), xfull i) = n := by
    simp only [xfull, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; omega
  have hW_le : weightedDescSum x ≤ k * n := weightedDescSum_le_mul hx
  have hwt_full : weightedAscSum (Fin.tail xfull) = k * n - weightedDescSum x := by
    have h1 : weightedAscSum (Fin.tail xfull) =
        (∑ j : Fin k, j.1 * x j) + k * (n - ∑ j : Fin k, x j) := by
      rw [show weightedAscSum (Fin.tail xfull) = ∑ i : Fin (k + 1), i.1 * xfull i from by
        rw [Fin.sum_univ_succ, Fin.val_zero, zero_mul, zero_add]; rfl]
      simp [xfull, Fin.sum_univ_castSucc]
    have hjoin : (∑ j : Fin k, j.1 * x j) + ∑ j : Fin k, (k - j.1) * x j =
        k * ∑ j : Fin k, x j := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_mul, Nat.add_sub_of_le j.2.le]
    have hmul_sub : k * ∑ j : Fin k, x j + k * (n - ∑ j : Fin k, x j) = k * n := by
      rw [← mul_add, Nat.add_sub_of_le hx]
    rw [h1, weightedDescSum_def]; omega
  have hbin_ne : QCalculus.pqBinom p q (k + n) n ≠ 0 :=
    (pqBinom_pos_of_nonneg hp hq.le (Nat.le_add_left n k)).ne'
  have hqbin_ne : QAnalogue.qBinom (q / p) (k + n) n ≠ 0 := fun h0 ↦ hbin_ne (by
    rw [pqBinom_eq_pow_mul_qBinom hp.ne' q (k + n) n, qBinom_eq_qAnalogue_qBinom, h0, mul_zero])
  have hprod_ne : (∏ i : Fin (k + 1), (1 - θ * (q / p) ^ i.1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (geomSuccessProb_pos hq hqp hθ₀ hθ₁ i.1).ne'
  set W := weightedDescSum x
  have hpadd : p ^ (k * n) = p ^ W * p ^ (k * n - W) := by rw [← pow_add, Nat.add_sub_of_le hW_le]
  have hqadd : q ^ (k * n) = q ^ W * q ^ (k * n - W) := by rw [← pow_add, Nat.add_sub_of_le hW_le]
  have hdirect : ((geomProdPMF k hq hqp hθ₀ hθ₁) xfull).toReal / S =
      (p ^ W * q ^ (k * n - W)) / QCalculus.pqBinom p q (k + n) n := by
    rw [geomProdPMF_weight_factor hq hqp hθ₀ hθ₁ k n xfull hsum_full, hwt_full,
      show S = θ ^ n * QAnalogue.qBinom (q / p) (k + n) n *
        ∏ i : Fin (k + 1), (1 - θ * (q / p) ^ i.1) from (pq_geom_sum_law hq hqp hθ₀ hθ₁ k n).1,
      show QCalculus.pqBinom p q (k + n) n =
          p ^ (k * n) * QAnalogue.qBinom (q / p) (k + n) n from by
        rw [pqBinom_eq_pow_mul_qBinom hp.ne' q (k + n) n, qBinom_eq_qAnalogue_qBinom,
          Nat.add_sub_cancel, mul_comm n k],
      hpadd, div_pow]
    field_simp [pow_ne_zero n hθ₀.ne', hprod_ne, hqbin_ne, hp.ne']
  refine ⟨hdirect, ?_⟩
  rw [hdirect, toReal_pqBoseEinsteinPMF_apply, pqBoseEinsteinWeight_def,
    ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), ← pqBinom_inv hp hq (Nat.le_add_left n k),
    Nat.add_sub_cancel, mul_comm n k, inv_pow, inv_pow, mul_inv, mul_pow, inv_pow, inv_pow,
    hpadd, hqadd]
  field_simp [hp.ne', hq.ne', hbin_ne]; rfl

/-- **Canonical `PMF.filter` + `PMF.map` conditional distribution identity** (`main.tex:864, 880`
repaired): filtering `geomProdPMF k hq hqp hθ₀ hθ₁` onto `{w | ∑ i, w i = n}` and projecting
via `Fin.init : (Fin (k + 1) → ℕ) → (Fin k → ℕ)` equals `pqBoseEinsteinPMF` at the inverted
parameters `(p⁻¹, q⁻¹)`. -/
theorem pq_geom_filter_map_eq_boseEinstein {p q θ : ℝ} (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (k n : ℕ)
    (hex : ∃ z ∈ {w : Fin (k + 1) → ℕ | ∑ i : Fin (k + 1), w i = n},
      z ∈ (geomProdPMF k hq hqp hθ₀ hθ₁).support) :
    ((geomProdPMF k hq hqp hθ₀ hθ₁).filter
        {w : Fin (k + 1) → ℕ | ∑ i : Fin (k + 1), w i = n} hex).map Fin.init =
      pqBoseEinsteinPMF (inv_pos.mpr hp) (inv_pos.mpr hq).le k n := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [PMF.map_apply]
  by_cases hx : (∑ j : Fin k, x j) ≤ n
  · let xfull : Fin (k + 1) → ℕ := Fin.snoc x (n - ∑ j : Fin k, x j)
    have hxfull_sum : ∑ i : Fin (k + 1), xfull i = n := by
      simp only [xfull, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; omega
    rw [tsum_eq_single xfull]
    · simp only [xfull, Fin.init_snoc, ↓reduceIte]
      rw [PMF.filter_apply,
        Set.indicator_of_mem (show xfull ∈ {w | ∑ i, w i = n} from hxfull_sum),
        ENNReal.toReal_mul, ENNReal.toReal_inv, toReal_tsum_indicator_geomProdPMF,
        ← div_eq_mul_inv]
      exact (pq_geom_cond_eq_boseEinstein hp hq hqp hθ₀ hθ₁ x hx).2
    · intro z hne; split_ifs with hinit
      · by_cases hsum : ∑ i : Fin (k + 1), z i = n
        · rw [Fin.sum_univ_castSucc, show ∑ i : Fin k, z i.castSucc = ∑ j : Fin k, x j from
            Finset.sum_congr rfl fun j _ ↦ (congrFun hinit j).symm] at hsum
          exact absurd (by
            rw [← Fin.snoc_init_self z, ← hinit,
              show z (Fin.last k) = n - ∑ j : Fin k, x j by omega]) hne
        · exact PMF.filter_apply_eq_zero_of_notMem _ hsum
      · rfl
  · rw [tsum_eq_zero_iff.mpr]
    · rw [ENNReal.toReal_zero, toReal_pqBoseEinsteinPMF_apply, pqBoseEinsteinWeight_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    · intro z; split_ifs with hinit
      · exact PMF.filter_apply_eq_zero_of_notMem _ fun hsum ↦ by
          change ∑ i, z i = n at hsum
          rw [Fin.sum_univ_castSucc, show ∑ i : Fin k, z i.castSucc = ∑ j : Fin k, x j from
            Finset.sum_congr rfl fun j _ ↦ (congrFun hinit j).symm] at hsum
          omega
      · rfl

end RepairedBoseEinsteinPMF

section MarginalsAndMoments

private lemma sum_weighted_desc_tail_le {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n m : ℕ)
    (hm : m ≤ n) :
    (∑ tl : Fin k → Fin (n + 1) with (∑ j : Fin k, (tl j : ℕ)) ≤ m,
      p ^ (k * m - weightedDescSum (fun j ↦ (tl j : ℕ))) *
        q ^ weightedDescSum (fun j ↦ (tl j : ℕ))) = QCalculus.pqBinom p q (k + m) m := by
  have h1 := (isProbDist_pqBoseEinsteinWeight hp hq k m).sum_eq_one
  simp_rw [pqBoseEinsteinWeight_def, ← Finset.sum_filter, ← Finset.sum_div] at h1
  rw [← (div_eq_one_iff_eq (pqBinom_pos_of_nonneg hp hq (Nat.le_add_left m k)).ne').mp h1]
  have hle : ∀ tl : Fin k → Fin (n + 1), (∑ j : Fin k, (tl j : ℕ)) ≤ m →
      ∀ j : Fin k, (tl j : ℕ) ≤ m := fun tl _ j ↦ by
    have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (tl i : ℕ)) (Finset.mem_univ j); omega
  refine Finset.sum_nbij'
    (i := fun tl j ↦ ⟨min (tl j : ℕ) m, Nat.lt_succ_of_le (min_le_right _ _)⟩)
    (j := fun tl j ↦ ⟨(tl j : ℕ), Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (tl j).2).trans hm)⟩)
    (fun tl htl ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hm := (Finset.mem_filter.mp htl).2; simp_rw [min_eq_left (hle tl hm _)]; exact hm⟩))
    (fun tl htl ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp htl).2⟩))
    (fun tl htl ↦ by ext j; simp [min_eq_left (hle tl (Finset.mem_filter.mp htl).2 j)])
    (fun tl _ ↦ by ext j; simp [Nat.lt_succ_iff.mp (tl j).2])
    (fun tl htl ↦ by
      have heq : (fun j ↦ min (tl j : ℕ) m) = fun j ↦ (tl j : ℕ) := by
        ext j; exact min_eq_left (hle tl (Finset.mem_filter.mp htl).2 j)
      change _ = p ^ (k * m - weightedDescSum (fun j ↦ min (tl j : ℕ) m)) *
        q ^ weightedDescSum (fun j ↦ min (tl j : ℕ) m); rw [heq])

private lemma toReal_map_apply_fintype {α β : Type*} [Fintype α] [DecidableEq β]
    (P : PMF α) (f : α → β) (b : β) :
    ((P.map f) b).toReal = ∑ a : α, if b = f a then (P a).toReal else 0 := by
  classical
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ absurd (Finset.mem_univ _) h),
    ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> [exact PMF.apply_ne_top _ _; simp]]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : b = f a <;> simp [h]

private lemma sum_fin_ite_val_eq {α : Type*} [AddCommMonoid α] (n a : ℕ) (f : Fin (n + 1) → α) :
    (∑ x : Fin (n + 1), if a = (x : ℕ) then f x else 0) =
      if h : a ≤ n then f ⟨a, Nat.lt_succ_of_le h⟩ else 0 := by
  split_ifs with ha
  · rw [Finset.sum_eq_single (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (n + 1))]
    · simp
    · intro x _ hx; exact ite_eq_right_iff.mpr fun h : a = (x : ℕ) ↦ absurd (Fin.ext h.symm) hx
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun x _ ↦
      ite_eq_right_iff.mpr fun h : a = (x : ℕ) ↦ absurd (h ▸ Nat.lt_succ_iff.mp x.2) ha

private lemma tsum_pqBoseEinsteinPMF_mul {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n : ℕ)
    (g : (Fin k → ℕ) → ℝ) :
    (∑' x : Fin k → ℕ, ((pqBoseEinsteinPMF hp hq k n) x).toReal * g x) =
      ∑ x : Fin k → Fin (n + 1),
        ((pqBoseEinsteinFinPMF hp hq k n) x).toReal * g (fun j ↦ (x j : ℕ)) := by
  classical
  let emb : (Fin k → Fin (n + 1)) → (Fin k → ℕ) := fun x j ↦ (x j : ℕ)
  have hsupp : ∀ x : Fin k → ℕ, x ∉ Finset.univ.image emb →
      ((pqBoseEinsteinPMF hp hq k n) x).toReal * g x = 0 := fun x hx ↦ by
    rw [toReal_pqBoseEinsteinPMF_apply, pqBoseEinsteinWeight_def]; split_ifs with hsum
    · have hlt : ∀ j : Fin k, x j < n + 1 := fun j ↦ by
        have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (x i)) (Finset.mem_univ j); omega
      exact absurd (Finset.mem_image.mpr
        ⟨(fun j ↦ ⟨x j, hlt j⟩ : Fin k → Fin (n + 1)), Finset.mem_univ _, rfl⟩) hx
    · simp
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun u _ v _ huv ↦ by ext j; exact congrFun huv j)]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [toReal_pqBoseEinsteinPMF_apply, toReal_pqBoseEinsteinFinPMF_apply]

private lemma pqDescFactorial_mul_pqFactorial (p q : ℝ) :
    ∀ {x i : ℕ}, i ≤ x →
      pqDescFactorial p q x i * QCalculus.pqFactorial p q (x - i) = QCalculus.pqFactorial p q x
  | _, 0, _ => by simp
  | x, i + 1, h => by
    have hsub : x - i = (x - (i + 1)) + 1 := by omega
    rw [pqDescFactorial_def, Finset.prod_range_succ, ← pqDescFactorial_def, mul_assoc,
      mul_comm (QCalculus.pqInt p q (x - i)), hsub, ← QCalculus.pqFactorial_succ, ← hsub]
    exact pqDescFactorial_mul_pqFactorial p q (Nat.le_of_succ_le h)

private lemma pqDescFactorial_eq_factorial_mul_binom {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    {x i : ℕ} (h : i ≤ x) :
    pqDescFactorial p q x i = QCalculus.pqFactorial p q i * QCalculus.pqBinom p q x i := by
  rw [pqBinom_eq_factorial_div_of_nonneg hp hq h, ← pqDescFactorial_mul_pqFactorial p q h]
  field_simp [(pqFactorial_pos_of_nonneg hp hq (x - i)).ne',
    (pqFactorial_pos_of_nonneg hp hq i).ne']

private lemma pqDescFactorial_eq_zero_of_lt (p q : ℝ) {x i : ℕ} (h : x < i) :
    pqDescFactorial p q x i = 0 := by
  rw [pqDescFactorial_def]; exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

private lemma pqBinom_ratio_eq_descFactorial {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    {m n i : ℕ} (hi : i ≤ n) :
    QCalculus.pqBinom p q (m + n) (n - i) / QCalculus.pqBinom p q (m + n) n =
      pqDescFactorial p q n i / pqDescFactorial p q (m + i) i := by
  rw [pqBinom_eq_factorial_div_of_nonneg hp hq (by omega),
    pqBinom_eq_factorial_div_of_nonneg hp hq (by omega),
    show m + n - (n - i) = m + i by omega, show m + n - n = m by omega]
  have hm := pqDescFactorial_mul_pqFactorial p q (show i ≤ m + i by omega)
  rw [Nat.add_sub_cancel] at hm
  have hdi : pqDescFactorial p q (m + i) i ≠ 0 := fun h0 ↦
    (pqFactorial_pos_of_nonneg hp hq (m + i)).ne' (by rw [← hm, h0, zero_mul])
  rw [← pqDescFactorial_mul_pqFactorial p q hi, ← hm]
  field_simp [(pqFactorial_pos_of_nonneg hp hq (n - i)).ne',
    (pqFactorial_pos_of_nonneg hp hq m).ne', (pqFactorial_pos_of_nonneg hp hq (m + n)).ne', hdi]

/-- **Univariate marginal of $X_1$ for `pqBoseEinsteinPMF`** (`main.tex:892, 1043` repaired):
$P(X_1 = x_1) = p^{n - x_1} q^{(k+1) x_1} \binom{k + n - x_1}{n - x_1}_{p,q} /
\binom{k + 1 + n}{n}_{p,q}$ for $x_1 \le n$ and $0$ otherwise. -/
theorem pq_boseEinstein_marginal_fst {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n x₁ : ℕ) :
    (((pqBoseEinsteinPMF hp hq (k + 1) n).map (fun x ↦ x 0)) x₁).toReal =
      if x₁ ≤ n then
        p ^ (n - x₁) * q ^ ((k + 1) * x₁) * QCalculus.pqBinom p q (k + (n - x₁)) (n - x₁) /
          QCalculus.pqBinom p q (k + 1 + n) n
      else 0 := by
  classical
  rw [pqBoseEinsteinPMF_def, PMF.map_comp, toReal_map_apply_fintype]
  simp_rw [Function.comp_apply, toReal_pqBoseEinsteinFinPMF_apply]
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (n + 1))).sum_comp, Fintype.sum_prod_type]
  have hcons : ∀ (hd : Fin (n + 1)) (tl : Fin k → Fin (n + 1)),
      (fun j ↦ ((Fin.consEquiv (fun _ ↦ Fin (n + 1)) (hd, tl)) j : ℕ)) =
        Fin.cons (hd : ℕ) fun j ↦ (tl j : ℕ) := fun _ _ ↦ by
    ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  simp_rw [show ∀ (hd : Fin (n + 1)) (tl : Fin k → Fin (n + 1)),
      ((Fin.consEquiv (fun _ ↦ Fin (n + 1)) (hd, tl)) 0 : ℕ) = (hd : ℕ) from fun _ _ ↦ rfl,
    hcons, show ∀ hd : Fin (n + 1), (∑ tl : Fin k → Fin (n + 1),
      if x₁ = (hd : ℕ) then pqBoseEinsteinWeight p q (k + 1) n
        (Fin.cons (hd : ℕ) fun j ↦ (tl j : ℕ)) else 0) = if x₁ = (hd : ℕ) then
      ∑ tl : Fin k → Fin (n + 1), pqBoseEinsteinWeight p q (k + 1) n
        (Fin.cons (hd : ℕ) fun j ↦ (tl j : ℕ)) else 0 from
    fun hd ↦ by by_cases h : x₁ = (hd : ℕ) <;> simp [h], sum_fin_ite_val_eq n x₁]
  by_cases hx₁ : x₁ ≤ n
  · simp only [hx₁, ↓reduceDIte, ↓reduceIte]
    have hsum_wt :
        (∑ tl : Fin k → Fin (n + 1),
          pqBoseEinsteinWeight p q (k + 1) n (Fin.cons x₁ fun j ↦ (tl j : ℕ))) =
        (p ^ (n - x₁) * q ^ ((k + 1) * x₁) / QCalculus.pqBinom p q (k + 1 + n) n) *
          ∑ tl : Fin k → Fin (n + 1) with (∑ j : Fin k, (tl j : ℕ)) ≤ n - x₁,
            p ^ (k * (n - x₁) - weightedDescSum (fun j ↦ (tl j : ℕ))) *
              q ^ weightedDescSum (fun j ↦ (tl j : ℕ)) := by
      rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun tl _ ↦ ?_
      rw [pqBoseEinsteinWeight_def, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, weightedDescSum_cons,
        show x₁ + ∑ j : Fin k, (tl j : ℕ) ≤ n ↔ ∑ j : Fin k, (tl j : ℕ) ≤ n - x₁ by omega]
      split_ifs with h2
      · have hW := weightedDescSum_le_mul h2
        have hk : k * x₁ + k * (n - x₁) = k * n := by rw [← mul_add, Nat.add_sub_of_le hx₁]
        rw [show (k + 1) * n - ((k + 1) * x₁ + weightedDescSum (fun j ↦ (tl j : ℕ))) =
            (n - x₁) + (k * (n - x₁) - weightedDescSum (fun j ↦ (tl j : ℕ))) by
          rw [add_mul, add_mul, one_mul]; omega, pow_add, pow_add]; ring
      · rfl
    rw [hsum_wt, sum_weighted_desc_tail_le hp hq k n (n - x₁) (Nat.sub_le n x₁)]; ring
  · simp only [hx₁, ↓reduceDIte, ↓reduceIte]

private lemma sum_pqBoseEinstein_fst_mul {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n : ℕ)
    (f : ℕ → ℝ) :
    (∑' x : Fin (k + 1) → ℕ, ((pqBoseEinsteinPMF hp hq (k + 1) n) x).toReal * f (x 0)) =
      ∑ x₁ ∈ Finset.range (n + 1),
        (p ^ (n - x₁) * q ^ ((k + 1) * x₁) * QCalculus.pqBinom p q (k + (n - x₁)) (n - x₁) /
          QCalculus.pqBinom p q (k + 1 + n) n) * f x₁ := by
  rw [tsum_pqBoseEinsteinPMF_mul hp hq (k + 1) n (fun x ↦ f (x 0)),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
      (g := fun x : Fin (k + 1) → Fin (n + 1) ↦ (x 0 : ℕ))
      (fun x _ ↦ Finset.mem_range.mpr (x 0).2)]
  refine Finset.sum_congr rfl fun x₁ hx₁ ↦ ?_
  have hm := pq_boseEinstein_marginal_fst hp hq k n x₁
  rw [pqBoseEinsteinPMF_def, PMF.map_comp, toReal_map_apply_fintype,
    ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx₁)) h] at hm
  simp only [Function.comp_apply] at hm
  rw [← hm, Finset.sum_mul, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases h : (x 0 : ℕ) = x₁ <;> simp [h, ne_comm.mp]

/-- **Exact $(p, q)$-factorial moment of $X_1$ for `pqBoseEinsteinPMF`** (`main.tex:1022`
repaired):
$E(p^{-i_1 X_1} [X_1]_{i_1, p, q}) = p^{-i_1 n} q^{(k+1) i_1} [i_1]!_{p,q}
[n]_{i_1, p, q} / [k + 1 + i_1]_{i_1, p, q}$. -/
theorem pq_boseEinstein_fact_moment_fst {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n i₁ : ℕ) :
    (∑' x : Fin (k + 1) → ℕ,
      ((pqBoseEinsteinPMF hp hq (k + 1) n) x).toReal *
        (p ^ (-((i₁ * x 0 : ℕ) : ℤ)) * pqDescFactorial p q (x 0) i₁)) =
      p ^ (-((i₁ * n : ℕ) : ℤ)) * q ^ ((k + 1) * i₁) * QCalculus.pqFactorial p q i₁ *
        pqDescFactorial p q n i₁ / pqDescFactorial p q (k + 1 + i₁) i₁ := by
  rw [sum_pqBoseEinstein_fst_mul hp hq k n
    (fun x₁ ↦ p ^ (-((i₁ * x₁ : ℕ) : ℤ)) * pqDescFactorial p q x₁ i₁)]
  by_cases hi₁ : i₁ ≤ n
  · rw [show n + 1 = i₁ + (n - i₁ + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun x₁ hx₁ ↦ by
        rw [pqDescFactorial_eq_zero_of_lt p q (Finset.mem_range.mp hx₁)]; ring, zero_add]
    have hsum_r :
        (∑ r ∈ Finset.range (n - i₁ + 1),
          (p ^ (n - (i₁ + r)) * q ^ ((k + 1) * (i₁ + r)) *
              QCalculus.pqBinom p q (k + (n - (i₁ + r))) (n - (i₁ + r)) /
              QCalculus.pqBinom p q (k + 1 + n) n) *
            (p ^ (-((i₁ * (i₁ + r) : ℕ) : ℤ)) * pqDescFactorial p q (i₁ + r) i₁)) =
        (p ^ (-((i₁ * n : ℕ) : ℤ)) * q ^ ((k + 1) * i₁) * QCalculus.pqFactorial p q i₁ /
            QCalculus.pqBinom p q (k + 1 + n) n) *
          ∑ r ∈ Finset.range (n - i₁ + 1),
            p ^ ((n - i₁ - r) * (i₁ + 1)) * q ^ ((k + 1) * r) *
              QCalculus.pqBinom p q ((i₁ + 1) + r - 1) r *
              QCalculus.pqBinom p q ((k + 1) + (n - i₁ - r) - 1) (n - i₁ - r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ n - i₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [pqDescFactorial_eq_factorial_mul_binom hp hq (by omega),
        ← QCalculus.pqBinom_sub_self p q (show i₁ ≤ i₁ + r by omega), Nat.add_sub_cancel_left i₁ r]
      have h4 : p ^ (n - i₁ - r) * p ^ (-((i₁ * (i₁ + r) : ℕ) : ℤ)) =
          p ^ (-((i₁ * n : ℕ) : ℤ)) * p ^ ((n - i₁ - r) * (i₁ + 1)) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp.ne', ← zpow_add₀ hp.ne']
        congr 1; zify [hi₁, hrle, show i₁ + r ≤ n by omega]; ring
      rw [show (i₁ + 1) + r - 1 = i₁ + r by omega,
        show (k + 1) + (n - i₁ - r) - 1 = k + (n - (i₁ + r)) by omega,
        show n - (i₁ + r) = n - i₁ - r by omega, mul_add, pow_add]
      calc _ = (p ^ (n - i₁ - r) * p ^ (-((i₁ * (i₁ + r) : ℕ) : ℤ))) *
            (q ^ ((k + 1) * i₁) * q ^ ((k + 1) * r) * QCalculus.pqFactorial p q i₁ *
              QCalculus.pqBinom p q (i₁ + r) r *
              QCalculus.pqBinom p q (k + (n - i₁ - r)) (n - i₁ - r)) /
            QCalculus.pqBinom p q (k + 1 + n) n := by ring
        _ = _ := by rw [h4]; ring
    rw [hsum_r, ← pq_multiset_vandermonde hp.ne' q (Nat.succ_pos i₁) (Nat.succ_pos k) (n - i₁),
      show (i₁ + 1) + (k + 1) - 1 + (n - i₁) = k + 1 + n by omega, div_mul_eq_mul_div,
      mul_div_assoc, pqBinom_ratio_eq_descFactorial hp hq (m := k + 1) hi₁]; ring
  · rw [pqDescFactorial_eq_zero_of_lt p q (Nat.lt_of_not_le hi₁), mul_zero, zero_div]
    exact Finset.sum_eq_zero fun x₁ hx₁ ↦ by
      rw [pqDescFactorial_eq_zero_of_lt p q
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hx₁)).trans_lt (Nat.lt_of_not_le hi₁))]; ring

/-- **Bivariate marginal of $(X_1, X_2)$ for `pqBoseEinsteinPMF`** (`main.tex:892, 1015`
repaired):
$P(X_1 = a, X_2 = b) = p^{2n - 2a - b} q^{(k+2) a + (k+1) b}
\binom{k + n - a - b}{n - a - b}_{p,q} / \binom{k + 2 + n}{n}_{p,q}$ for $a + b \le n$
and $0$ otherwise. -/
theorem pq_boseEinstein_bivariate_marginal {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n a b : ℕ) :
    (((pqBoseEinsteinPMF hp hq (k + 2) n).map (fun x ↦ (x 0, x 1))) (a, b)).toReal =
      if a + b ≤ n then
        p ^ (2 * n - 2 * a - b) * q ^ ((k + 2) * a + (k + 1) * b) *
          QCalculus.pqBinom p q (k + (n - a - b)) (n - a - b) / QCalculus.pqBinom p q (k + 2 + n) n
      else 0 := by
  classical
  rw [pqBoseEinsteinPMF_def, PMF.map_comp, toReal_map_apply_fintype]
  simp_rw [Function.comp_apply, toReal_pqBoseEinsteinFinPMF_apply]
  rw [← (Fin.consEquiv (fun _ : Fin (k + 2) ↦ Fin (n + 1))).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (n + 1))).sum_comp, Fintype.sum_prod_type]
  have h01 : ∀ (ad bd : Fin (n + 1)) (tl : Fin k → Fin (n + 1)),
      ((Fin.consEquiv (fun _ ↦ Fin (n + 1))
          (ad, Fin.consEquiv (fun _ ↦ Fin (n + 1)) (bd, tl)) 0 : ℕ),
        (Fin.consEquiv (fun _ ↦ Fin (n + 1))
          (ad, Fin.consEquiv (fun _ ↦ Fin (n + 1)) (bd, tl)) 1 : ℕ)) =
        ((ad : ℕ), (bd : ℕ)) := fun _ _ _ ↦ rfl
  have hcons2 : ∀ (ad bd : Fin (n + 1)) (tl : Fin k → Fin (n + 1)),
      (fun j ↦ (Fin.consEquiv (fun _ ↦ Fin (n + 1))
        (ad, Fin.consEquiv (fun _ ↦ Fin (n + 1)) (bd, tl)) j : ℕ)) =
        Fin.cons (ad : ℕ) (Fin.cons (bd : ℕ) fun j ↦ (tl j : ℕ)) := fun ad bd tl ↦ by
    ext j; change (Fin.cons (α := fun _ ↦ Fin (n + 1)) ad (Fin.cons bd tl) j : ℕ) = _
    exact Fin.cases rfl (fun j' ↦ Fin.cases rfl (fun _ ↦ rfl) j') j
  simp_rw [h01, hcons2, show ∀ ad : Fin (n + 1),
      (∑ bd : Fin (n + 1), ∑ tl : Fin k → Fin (n + 1), if (a, b) = ((ad : ℕ), (bd : ℕ)) then
        pqBoseEinsteinWeight p q (k + 2) n
          (Fin.cons (ad : ℕ) (Fin.cons (bd : ℕ) fun j ↦ (tl j : ℕ))) else 0) =
      if a = (ad : ℕ) then ∑ bd : Fin (n + 1), if b = (bd : ℕ) then
        ∑ tl : Fin k → Fin (n + 1), pqBoseEinsteinWeight p q (k + 2) n
          (Fin.cons (ad : ℕ) (Fin.cons (bd : ℕ) fun j ↦ (tl j : ℕ))) else 0 else 0 from
    fun ad ↦ by
      by_cases ha : a = (ad : ℕ)
      · simp only [ha, Prod.mk.injEq, true_and, ↓reduceIte]
        exact Finset.sum_congr rfl fun bd _ ↦ by by_cases hb : b = (bd : ℕ) <;> simp [hb]
      · simp [ha], sum_fin_ite_val_eq n a, sum_fin_ite_val_eq n b]
  by_cases hab : a + b ≤ n
  · simp only [hab, show a ≤ n by omega, show b ≤ n by omega, ↓reduceDIte, ↓reduceIte]
    have hsum_wt :
        (∑ tl : Fin k → Fin (n + 1),
          pqBoseEinsteinWeight p q (k + 2) n (Fin.cons a (Fin.cons b fun j ↦ (tl j : ℕ)))) =
        (p ^ (2 * n - 2 * a - b) * q ^ ((k + 2) * a + (k + 1) * b) /
            QCalculus.pqBinom p q (k + 2 + n) n) *
          ∑ tl : Fin k → Fin (n + 1) with (∑ j : Fin k, (tl j : ℕ)) ≤ n - a - b,
            p ^ (k * (n - a - b) - weightedDescSum (fun j ↦ (tl j : ℕ))) *
              q ^ weightedDescSum (fun j ↦ (tl j : ℕ)) := by
      rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun tl _ ↦ ?_
      rw [pqBoseEinsteinWeight_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, weightedDescSum_cons,
        show a + (b + ∑ j : Fin k, (tl j : ℕ)) ≤ n ↔ ∑ j : Fin k, (tl j : ℕ) ≤ n - a - b by
          omega]
      split_ifs with h2
      · have hW := weightedDescSum_le_mul h2
        have hk : k * a + k * b + k * (n - a - b) = k * n := by
          rw [← mul_add, ← mul_add, show a + b + (n - a - b) = n by omega]
        rw [← add_assoc, show k + 1 + 1 = k + 2 by omega, show (k + 2) * n -
              ((k + 2) * a + (k + 1) * b + weightedDescSum (fun j ↦ (tl j : ℕ))) =
            (2 * n - 2 * a - b) + (k * (n - a - b) - weightedDescSum (fun j ↦ (tl j : ℕ))) by
          rw [add_mul, add_mul, add_mul, one_mul]; omega, pow_add, pow_add]; ring
      · rfl
    rw [hsum_wt, sum_weighted_desc_tail_le hp hq k n (n - a - b) (by omega)]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    split_ifs <;> try rfl
    refine Finset.sum_eq_zero fun tl _ ↦ ?_
    rw [pqBoseEinsteinWeight_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hab

private lemma sum_pqBoseEinstein_biv_mul {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n : ℕ)
    (f : ℕ → ℕ → ℝ) :
    (∑' x : Fin (k + 2) → ℕ,
      ((pqBoseEinsteinPMF hp hq (k + 2) n) x).toReal * f (x 0) (x 1)) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1),
        (p ^ (2 * n - 2 * a - b) * q ^ ((k + 2) * a + (k + 1) * b) *
          QCalculus.pqBinom p q (k + (n - a - b)) (n - a - b) /
          QCalculus.pqBinom p q (k + 2 + n) n) * f a b := by
  rw [tsum_pqBoseEinsteinPMF_mul hp hq (k + 2) n (fun x ↦ f (x 0) (x 1)),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.range (n + 1) ×ˢ Finset.range (n + 1))
      (g := fun x : Fin (k + 2) → Fin (n + 1) ↦ ((x 0 : ℕ), (x 1 : ℕ)))
      (fun x _ ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (x 0).2,
        Finset.mem_range.mpr (x 1).2⟩), Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hale : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hfib : ∀ b : ℕ,
      (∑ y ∈ Finset.univ.filter (fun y : Fin (k + 2) → Fin (n + 1) ↦
          ((y 0 : ℕ), (y 1 : ℕ)) = (a, b)),
        ((pqBoseEinsteinFinPMF hp hq (k + 2) n) y).toReal * f (y 0 : ℕ) (y 1 : ℕ)) =
      (if a + b ≤ n then
        p ^ (2 * n - 2 * a - b) * q ^ ((k + 2) * a + (k + 1) * b) *
          QCalculus.pqBinom p q (k + (n - a - b)) (n - a - b) / QCalculus.pqBinom p q (k + 2 + n) n
      else 0) * f a b := fun b ↦ by
    have hm := pq_boseEinstein_bivariate_marginal hp hq k n a b
    rw [pqBoseEinsteinPMF_def, PMF.map_comp, toReal_map_apply_fintype] at hm
    simp only [Function.comp_apply] at hm; rw [← hm, Finset.sum_mul, Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ ↦ by
      by_cases h : ((y 0 : ℕ), (y 1 : ℕ)) = (a, b)
      · have h01 := Prod.mk.inj h; simp [h01.1, h01.2]
      · simp [h, ne_comm.mp h]
  simp_rw [hfib]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : n - a + 1 ≤ n + 1))]
  · exact Finset.sum_congr rfl fun b hb ↦ by
      simp [show a + b ≤ n by have := Finset.mem_range.mp hb; omega]
  · intro b _ hb
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) hb, zero_mul]

private lemma sum_triangle_diag {α : Type*} [AddCommMonoid α] (m : ℕ) (g : ℕ → ℕ → α) :
    (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m - a + 1), g a b) =
      ∑ c ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (c + 1), g a (c - a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit :
        (∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 1 - a + 1), g a b) =
          (∑ a ∈ Finset.range (m + 1),
            ((∑ b ∈ Finset.range (m - a + 1), g a b) + g a (m + 1 - a))) + g (m + 1) 0 := by
      rw [Finset.sum_range_succ, Nat.sub_self, zero_add, Finset.sum_range_one]; congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [show m + 1 - a + 1 = (m - a + 1) + 1 by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha); omega,
        Finset.sum_range_succ,
        show m - a + 1 = m + 1 - a by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha); omega]
    rw [hsplit, Finset.sum_add_distrib, ih, add_assoc]
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1; rw [Finset.sum_range_succ (fun x ↦ g x (m + 1 - x)) (m + 1), Nat.sub_self]

private lemma sum_double_triangle_shift {n i₁ i₂ : ℕ} (hi : i₁ + i₂ ≤ n) (g : ℕ → ℕ → ℝ)
    (hg : ∀ a b, a < i₁ ∨ b < i₂ → g a b = 0) :
    (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1), g a b) =
      ∑ c ∈ Finset.range (n - (i₁ + i₂) + 1),
        ∑ a' ∈ Finset.range (c + 1), g (i₁ + a') (i₂ + (c - a')) := by
  rw [show n + 1 = i₁ + (n - i₁ + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun b _ ↦
      hg x b (Or.inl (Finset.mem_range.mp hx)),
    zero_add, show n - i₁ + 1 = (n - (i₁ + i₂) + 1) + i₂ by omega, Finset.sum_range_add,
    show (∑ x ∈ Finset.range i₂,
        ∑ b ∈ Finset.range (n - (i₁ + (n - (i₁ + i₂) + 1 + x)) + 1),
          g (i₁ + (n - (i₁ + i₂) + 1 + x)) b) = 0 from
      Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun b hb ↦ hg _ _ (Or.inr (by
        have := Finset.mem_range.mp hx; have := Finset.mem_range.mp hb; omega)),
    add_zero, ← sum_triangle_diag (n - (i₁ + i₂)) (fun a' b' ↦ g (i₁ + a') (i₂ + b'))]
  refine Finset.sum_congr rfl fun a' ha' ↦ ?_
  rw [show n - (i₁ + a') + 1 = i₂ + (n - (i₁ + i₂) - a' + 1) by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha'); omega,
    Finset.sum_range_add, Finset.sum_eq_zero fun b hb ↦ hg _ _ (Or.inr (Finset.mem_range.mp hb)),
    zero_add]

/-- **Joint mixed $(p, q)$-factorial moment of $(X_1, X_2)$ for `pqBoseEinsteinPMF`**:
$E(p^{-i_1 X_1 - i_2 (X_1 + X_2)} q^{i_2 X_1} [X_1]_{i_1, p, q} [X_2]_{i_2, p, q})
= p^{i_1 i_2 + i_2 - (i_1 + i_2) n} q^{(k+1)(i_1 + i_2) + (i_2 + 1) i_1}
[i_1]!_{p,q} [i_2]!_{p,q} [n]_{i_1 + i_2, p, q} /
[k + 2 + i_1 + i_2]_{i_1 + i_2, p, q}$. -/
theorem pq_boseEinstein_mixed_moment {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n i₁ i₂ : ℕ) :
    (∑' x : Fin (k + 2) → ℕ,
      ((pqBoseEinsteinPMF hp hq (k + 2) n) x).toReal *
        (p ^ (-((i₁ * x 0 : ℕ) : ℤ)) * pqDescFactorial p q (x 0) i₁ *
          (p ^ (-((i₂ * (x 0 + x 1) : ℕ) : ℤ)) * q ^ (i₂ * x 0) *
            pqDescFactorial p q (x 1) i₂))) =
      p ^ ((i₁ * i₂ + i₂ : ℤ) - ((i₁ + i₂) * n : ℤ)) *
        q ^ ((k + 1) * (i₁ + i₂) + (i₂ + 1) * i₁) *
        QCalculus.pqFactorial p q i₁ * QCalculus.pqFactorial p q i₂ *
        pqDescFactorial p q n (i₁ + i₂) /
        pqDescFactorial p q (k + 2 + i₁ + i₂) (i₁ + i₂) := by
  rw [sum_pqBoseEinstein_biv_mul hp hq k n (fun a b ↦
    p ^ (-((i₁ * a : ℕ) : ℤ)) * pqDescFactorial p q a i₁ *
      (p ^ (-((i₂ * (a + b) : ℕ) : ℤ)) * q ^ (i₂ * a) * pqDescFactorial p q b i₂))]
  let T : ℕ → ℕ → ℝ := fun a b ↦
    (p ^ (2 * n - 2 * a - b) * q ^ ((k + 2) * a + (k + 1) * b) *
      QCalculus.pqBinom p q (k + (n - a - b)) (n - a - b) / QCalculus.pqBinom p q (k + 2 + n) n) *
      (p ^ (-((i₁ * a : ℕ) : ℤ)) * pqDescFactorial p q a i₁ *
        (p ^ (-((i₂ * (a + b) : ℕ) : ℤ)) * q ^ (i₂ * a) * pqDescFactorial p q b i₂))
  change (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1), T a b) = _
  by_cases hi : i₁ + i₂ ≤ n
  · rw [sum_double_triangle_shift hi T (by
      rintro a b (ha | hb) <;> dsimp only [T] <;>
        [rw [pqDescFactorial_eq_zero_of_lt p q ha]; rw [pqDescFactorial_eq_zero_of_lt p q hb]] <;>
        ring)]
    set C : ℝ := p ^ ((i₁ * i₂ + i₂ : ℤ) - ((i₁ + i₂) * n : ℤ)) *
      q ^ ((k + 1) * (i₁ + i₂) + (i₂ + 1) * i₁) *
      QCalculus.pqFactorial p q i₁ * QCalculus.pqFactorial p q i₂ /
      QCalculus.pqBinom p q (k + 2 + n) n
    have houter : ∀ c ∈ Finset.range (n - (i₁ + i₂) + 1),
        (∑ a' ∈ Finset.range (c + 1), T (i₁ + a') (i₂ + (c - a'))) =
        C * (p ^ ((n - (i₁ + i₂) - c) * (i₁ + i₂ + 2)) * q ^ ((k + 1) * c) *
          QCalculus.pqBinom p q ((i₁ + i₂ + 2) + c - 1) c *
          QCalculus.pqBinom p q ((k + 1) + (n - (i₁ + i₂) - c) - 1) (n - (i₁ + i₂) - c)) := by
      intro c hc
      have hcle : c ≤ n - (i₁ + i₂) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have hterm : ∀ a' ∈ Finset.range (c + 1), T (i₁ + a') (i₂ + (c - a')) =
          (C * (p ^ ((n - (i₁ + i₂) - c) * (i₁ + i₂ + 2)) * q ^ ((k + 1) * c) *
            QCalculus.pqBinom p q ((k + 1) + (n - (i₁ + i₂) - c) - 1) (n - (i₁ + i₂) - c))) *
            (p ^ ((c - a') * (i₁ + 1)) * q ^ ((i₂ + 1) * a') *
              QCalculus.pqBinom p q ((i₁ + 1) + a' - 1) a' *
              QCalculus.pqBinom p q ((i₂ + 1) + (c - a') - 1) (c - a')) := fun a' ha' ↦ by
        have ha'le : a' ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
        dsimp only [T]
        rw [pqDescFactorial_eq_factorial_mul_binom hp hq (by omega),
          pqDescFactorial_eq_factorial_mul_binom hp hq (by omega),
          ← QCalculus.pqBinom_sub_self p q (show i₁ ≤ i₁ + a' by omega),
          ← QCalculus.pqBinom_sub_self p q (show i₂ ≤ i₂ + (c - a') by omega),
          Nat.add_sub_cancel_left i₁ a', Nat.add_sub_cancel_left i₂ (c - a'),
          show QCalculus.pqBinom p q (k + (n - (i₁ + a') - (i₂ + (c - a'))))
              (n - (i₁ + a') - (i₂ + (c - a'))) =
              QCalculus.pqBinom p q ((k + 1) + (n - (i₁ + i₂) - c) - 1) (n - (i₁ + i₂) - c) from
            congrArg₂ (QCalculus.pqBinom p q) (by omega) (by omega),
          show (i₁ + 1) + a' - 1 = i₁ + a' by omega,
          show (i₂ + 1) + (c - a') - 1 = i₂ + (c - a') by omega]
        have hp_exp :
            p ^ (2 * n - 2 * (i₁ + a') - (i₂ + (c - a'))) *
                p ^ (-((i₁ * (i₁ + a') : ℕ) : ℤ)) *
                p ^ (-((i₂ * (i₁ + a' + (i₂ + (c - a'))) : ℕ) : ℤ)) =
              p ^ ((i₁ * i₂ + i₂ : ℤ) - ((i₁ + i₂) * n : ℤ)) *
                p ^ ((n - (i₁ + i₂) - c) * (i₁ + i₂ + 2)) * p ^ ((c - a') * (i₁ + 1)) := by
          simp_rw [← zpow_natCast, ← zpow_add₀ hp.ne']; congr 1
          zify [hi, hcle, ha'le, show i₁ + a' + (i₂ + (c - a')) ≤ n by omega,
            show 2 * (i₁ + a') ≤ 2 * n by omega,
            show i₂ + (c - a') ≤ 2 * n - 2 * (i₁ + a') by omega]; ring
        have hq_exp :
            q ^ ((k + 2) * (i₁ + a') + (k + 1) * (i₂ + (c - a'))) * q ^ (i₂ * (i₁ + a')) =
              q ^ ((k + 1) * (i₁ + i₂) + (i₂ + 1) * i₁) * q ^ ((k + 1) * c) *
                q ^ ((i₂ + 1) * a') := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; zify [ha'le]; ring
        calc _ = (p ^ (2 * n - 2 * (i₁ + a') - (i₂ + (c - a'))) *
                  p ^ (-((i₁ * (i₁ + a') : ℕ) : ℤ)) *
                  p ^ (-((i₂ * (i₁ + a' + (i₂ + (c - a'))) : ℕ) : ℤ))) *
                (q ^ ((k + 2) * (i₁ + a') + (k + 1) * (i₂ + (c - a'))) * q ^ (i₂ * (i₁ + a'))) *
                QCalculus.pqFactorial p q i₁ * QCalculus.pqFactorial p q i₂ *
                QCalculus.pqBinom p q ((k + 1) + (n - (i₁ + i₂) - c) - 1) (n - (i₁ + i₂) - c) *
                QCalculus.pqBinom p q (i₁ + a') a' *
                QCalculus.pqBinom p q (i₂ + (c - a')) (c - a') /
                QCalculus.pqBinom p q (k + 2 + n) n := by ring
          _ = _ := by rw [hp_exp, hq_exp]; dsimp only [C]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        ← pq_multiset_vandermonde hp.ne' q (Nat.succ_pos i₁) (Nat.succ_pos i₂) c,
        show (i₁ + 1) + (i₂ + 1) - 1 + c = (i₁ + i₂ + 2) + c - 1 by omega]; ring
    rw [Finset.sum_congr rfl houter, ← Finset.mul_sum,
      ← pq_multiset_vandermonde hp.ne' q (show 1 ≤ i₁ + i₂ + 2 by omega)
        (Nat.succ_pos k) (n - (i₁ + i₂)),
      show (i₁ + i₂ + 2) + (k + 1) - 1 + (n - (i₁ + i₂)) = k + 2 + n by omega,
      show k + 2 + i₁ + i₂ = k + 2 + (i₁ + i₂) by omega]
    dsimp only [C]; rw [div_mul_eq_mul_div, mul_div_assoc,
      pqBinom_ratio_eq_descFactorial hp hq (m := k + 2) hi]; ring
  · rw [pqDescFactorial_eq_zero_of_lt p q (Nat.lt_of_not_le hi), mul_zero, zero_div]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    have hab : a + b ≤ n := by
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
    dsimp only [T]
    rcases lt_or_ge a i₁ with h | _ <;>
      [rw [pqDescFactorial_eq_zero_of_lt p q h];
        rw [pqDescFactorial_eq_zero_of_lt p q (by omega : b < i₂)]] <;> ring

/-- **Weighted $(p, q)$-factorial moment of $X_2$ for `pqBoseEinsteinPMF`** (`main.tex:1030`
repaired):
$E(p^{-i_2 (X_1 + X_2)} q^{i_2 X_1} [X_2]_{i_2, p, q})
= p^{-i_2 (n - 1)} q^{(k+1) i_2} [i_2]!_{p,q} [n]_{i_2, p, q} / [k + 2 + i_2]_{i_2, p, q}$. -/
theorem pq_boseEinstein_weighted_snd {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n i₂ : ℕ) :
    (∑' x : Fin (k + 2) → ℕ,
      ((pqBoseEinsteinPMF hp hq (k + 2) n) x).toReal *
        (p ^ (-((i₂ * (x 0 + x 1) : ℕ) : ℤ)) * q ^ (i₂ * x 0) *
          pqDescFactorial p q (x 1) i₂)) =
      p ^ (-((i₂ * (n - 1) : ℕ) : ℤ)) * q ^ ((k + 1) * i₂) * QCalculus.pqFactorial p q i₂ *
        pqDescFactorial p q n i₂ / pqDescFactorial p q (k + 2 + i₂) i₂ := by
  have hmix := pq_boseEinstein_mixed_moment hp hq k n 0 i₂
  simp only [zero_mul, mul_zero, Nat.cast_zero, neg_zero, zpow_zero, pqDescFactorial_zero,
    mul_one, one_mul, zero_add, QCalculus.pqFactorial_zero, add_zero] at hmix
  rw [hmix]
  cases n with
  | zero => cases i₂ with
    | zero => simp
    | succ m => simp only [pqDescFactorial_eq_zero_of_lt p q (Nat.succ_pos m), mul_zero, zero_div]
  | succ m =>
    rw [show (i₂ : ℤ) - (i₂ : ℤ) * ((m + 1 : ℕ) : ℤ) = -((i₂ * (m + 1 - 1) : ℕ) : ℤ) by
      simp only [Nat.add_sub_cancel]; push_cast; ring]

/-- **$(p, q)$-Covariance of $X_1$ and $X_2$ for `pqBoseEinsteinPMF`** (`main.tex:1035`
repaired):
$\mathrm{Cov}(p^{-X_1} [X_1]_{p,q}, p^{-(X_1 + X_2)} q^{X_1} [X_2]_{p,q})
= p^{1 - 2n} q^{2k + 3} [n]_{p,q} (p q [n - 1]_{p,q} [k + 3]_{p,q} - [n]_{p,q} [k + 4]_{p,q})
/ ([k + 3]_{p,q}^2 [k + 4]_{p,q})$. -/
theorem pq_boseEinstein_cov {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n : ℕ) :
    (∑' x : Fin (k + 2) → ℕ,
      ((pqBoseEinsteinPMF hp hq (k + 2) n) x).toReal *
        ((p ^ (-((x 0 : ℕ) : ℤ)) * QCalculus.pqInt p q (x 0)) *
          (p ^ (-((x 0 + x 1 : ℕ) : ℤ)) * q ^ (x 0) * QCalculus.pqInt p q (x 1)))) -
      (∑' x : Fin (k + 2) → ℕ,
        ((pqBoseEinsteinPMF hp hq (k + 2) n) x).toReal *
          (p ^ (-((x 0 : ℕ) : ℤ)) * QCalculus.pqInt p q (x 0))) *
      (∑' x : Fin (k + 2) → ℕ,
        ((pqBoseEinsteinPMF hp hq (k + 2) n) x).toReal *
          (p ^ (-((x 0 + x 1 : ℕ) : ℤ)) * q ^ (x 0) * QCalculus.pqInt p q (x 1))) =
      p ^ (1 - (2 * n : ℤ)) * q ^ (2 * k + 3) * QCalculus.pqInt p q n *
        (p * q * QCalculus.pqInt p q (n - 1) * QCalculus.pqInt p q (k + 3) -
          QCalculus.pqInt p q n * QCalculus.pqInt p q (k + 4)) /
        ((QCalculus.pqInt p q (k + 3)) ^ 2 * QCalculus.pqInt p q (k + 4)) := by
  have h1 := pq_boseEinstein_fact_moment_fst hp hq (k + 1) n 1
  have h2 := pq_boseEinstein_weighted_snd hp hq k n 1
  have h12 := pq_boseEinstein_mixed_moment hp hq k n 1 1
  simp only [one_mul, mul_one, zero_add, one_add_one_eq_two, pqDescFactorial_one,
    QCalculus.pqFactorial_succ, QCalculus.pqFactorial_zero, QCalculus.pqInt_one_right,
    pqDescFactorial_two, show k + 1 + 1 + 1 = k + 3 by omega,
    show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 + 1 = k + 4 by omega] at h1 h2 h12
  rw [show (∑' x : Fin (k + 2) → ℕ,
      ((pqBoseEinsteinPMF hp hq (k + 2) n) x).toReal *
        ((p ^ (-((x 0 : ℕ) : ℤ)) * QCalculus.pqInt p q (x 0)) *
          (p ^ (-((x 0 + x 1 : ℕ) : ℤ)) * q ^ (x 0) * QCalculus.pqInt p q (x 1)))) =
      p ^ ((2 : ℤ) - ((2 * n : ℕ) : ℤ)) * q ^ ((k + 1) * 2 + 2) *
        (QCalculus.pqInt p q n * QCalculus.pqInt p q (n - 1)) /
        (QCalculus.pqInt p q (k + 4) * QCalculus.pqInt p q (k + 3)) from by
      convert h12 using 1; push_cast; ring, h1, h2]
  cases n with
  | zero => simp
  | succ m =>
    have hp3 : QCalculus.pqInt p q (k + 3) ≠ 0 := (pqInt_pos_of_nonneg hp hq (by omega)).ne'
    have hp4 : QCalculus.pqInt p q (k + 4) ≠ 0 := (pqInt_pos_of_nonneg hp hq (by omega)).ne'
    simp only [Nat.add_sub_cancel]; push_cast
    have hp1 : p ^ (1 - 2 * ((m : ℤ) + 1)) = p ^ (-((m : ℤ) + 1)) * p ^ (-(m : ℤ)) := by
      rw [← zpow_add₀ hp.ne']; congr 1; ring
    have hp2 : p ^ ((2 : ℤ) - 2 * ((m : ℤ) + 1)) = p ^ (1 - 2 * ((m : ℤ) + 1)) * p := by
      rw [show (2 : ℤ) - 2 * ((m : ℤ) + 1) = (1 - 2 * ((m : ℤ) + 1)) + 1 by ring,
        zpow_add₀ hp.ne', zpow_one]
    have hq1 : q ^ (2 * k + 3) = q ^ (k + 2) * q ^ (k + 1) := by rw [← pow_add]; congr 1; omega
    have hq2 : q ^ ((k + 1) * 2 + 2) = q ^ (2 * k + 3) * q := by rw [← pow_succ]; congr 1; omega
    rw [hp2, hp1, hq2, hq1]; field_simp [hp3, hp4]

/-- **Repaired falling-factorial squaring identity** (repairing `main.tex:1057`):
for all $p, q \in \mathbb{R}$ and $1 \le x$,
$[x]_{p, q}^2 = q \, [x]_{p, q} [x - 1]_{p, q} + p^{x - 1} [x]_{p, q}$. -/
theorem pqNumber_sq_eq (p q : ℝ) {x : ℕ} (hx : 1 ≤ x) :
    (QCalculus.pqInt p q x) ^ 2 =
      q * (QCalculus.pqInt p q x * QCalculus.pqInt p q (x - 1)) +
        p ^ (x - 1) * QCalculus.pqInt p q x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hx
  rw [Nat.add_sub_cancel, QCalculus.pqInt_succ']; ring

end MarginalsAndMoments

end Papers.arxiv_2305_18194
