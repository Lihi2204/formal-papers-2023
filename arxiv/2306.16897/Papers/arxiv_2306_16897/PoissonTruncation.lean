module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2306_16897.Model
public import Papers.arxiv_2306_16897.Roots
public import Papers.arxiv_2306_16897.Truncation

import Papers.arxiv_2306_16897.LawInvariance
import Papers.arxiv_2306_16897.TailEstimate
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Poisson Claim and Truncated-Premium Risk Model

Complex probability-generating functions of Poisson random variables, canonical product-space
realization of independent i.i.d. claims `X ~ Po(1)` and inter-occurrence premiums
`c θ ~ Po(101 / 100)` with truncations at `m = 10` and `m = 15`, preservation of strict net profit
with quantitative drift bounds, root multiplicities `9` and `14` inside the punctured unit disk,
survival monotonicity across truncations, and residual tail-error estimates, proved under standard
Lean axioms.

## Main declarations

- `summable_poisson_pow`, `natPgf_of_hasLaw_poissonMeasure`: infinite radius of convergence and
  complex PGF `Complex.exp (r * (s - 1))` for `X ~ Po(r)`.
- `poissonModelMeasure`, `poissonClaimSeq`, `poissonPremSeq`, `poissonPremTruncSeq`,
  `map_poissonPremTruncSeq`, `trunc_10_mass`, `trunc_15_mass`.
- `integral_poissonClaimSeq_sub_poissonPremSeq`, `poissonPremSeq_integral_sub_trunc_le`,
  `poissonTrunc10_net_profit`, `poissonTrunc15_net_profit`, `poissonTrunc_net_profit_of_ge_ten`.
- `stepGenFun_poissonTrunc_eq`, `poissonTrunc_roots_of_ge_ten`, `poissonTrunc10_roots`,
  `poissonTrunc15_roots`.
- `intSurvProb_poissonTrunc_mono`, `intSurvProb_poissonTrunc10_le_15`,
  `intSurvProb_poissonTrunc15_le_untruncated`, `intSurvProb_eq_poissonTrunc_of_hasLaw`,
  `poisson_ineq_est_10`, `poisson_ineq_est_15`.

## Source correspondence

Example 4 and Eqs. `(27)`–`(30)`, `(8)` (lines 165–182 and 836–910) in `sn-article.tex`.

## Formalization Notes

None in Example 4 itself; residual tail bounds instantiate `ineq_est_repaired` (`TailEstimate`).
-/

public section
noncomputable section
namespace Papers.arxiv_2306_16897

open Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped ENNReal MeasureTheory NNReal Nat

/-! ### 1. Complex probability-generating function and moments of a Poisson random variable -/
section PoissonPGF
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Point-mass formula `P(X = k) = exp (-r) * r ^ k / k!` for `X ~ Po(r)`. -/
theorem measureReal_eq_of_hasLaw_poissonMeasure {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0}
    (hX : HasLaw X (poissonMeasure r) P) (k : ℕ) :
    P.real {ω | X ω = k} = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) := by
  have heq := hX.measureReal_eq (p := (· = k)) (measurableSet_singleton k)
  rwa [show {x : ℕ | x = k} = {k} from rfl, poissonMeasure_real_singleton] at heq
/-- Power-series summability `∑' k, P(X = k) * R ^ k` for every `R : ℝ` when `X ~ Po(r)`. -/
theorem summable_poisson_pow {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0}
    (hX : HasLaw X (poissonMeasure r) P) (R : ℝ) :
    Summable fun k : ℕ ↦ P.real {ω | X ω = k} * R ^ k :=
  (TauCeti.Probability.hasSum_pow_poissonMeasure r R).summable.congr fun k ↦ by
    rw [measureReal_eq_of_hasLaw_poissonMeasure hX k]
/-- Complex probability-generating function `G_X(s) = exp (r * (s - 1))` of `X ~ Po(r)`. -/
theorem natPgf_of_hasLaw_poissonMeasure {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0}
    (hX : HasLaw X (poissonMeasure r) P) (s : ℂ) :
    natPgf P X s = Complex.exp ((r : ℂ) * (s - 1)) := by
  rw [natPgf_def]; refine HasSum.tsum_eq ?_
  convert (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * s)).mul_left
      (Complex.exp (-(r : ℂ))) using 1
  · funext k; rw [measureReal_eq_of_hasLaw_poissonMeasure hX k]; push_cast; rw [mul_pow]; ring
  · rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]; congr 1; ring
/-- Real cast integrability for `X ~ Po(r)`. -/
theorem integrable_natCast_of_hasLaw_poissonMeasure {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0}
    (hX : HasLaw X (poissonMeasure r) P) : Integrable (fun ω ↦ (X ω : ℝ)) P :=
  hX.integrable_comp <| by
    simpa [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
/-- Expectation `E[X] = r` for `X ~ Po(r)`. -/
theorem integral_natCast_of_hasLaw_poissonMeasure {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0}
    (hX : HasLaw X (poissonMeasure r) P) : ∫ ω, (X ω : ℝ) ∂P = (r : ℝ) :=
  (hX.integral_comp (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable).trans
    (TauCeti.Probability.integral_natCast_poissonMeasure r)
end PoissonPGF
/-! ### 2. Canonical Poisson product realization (`λ_X = 1`, `λ_Y = 101 / 100`) and truncations -/
section CanonicalRealization
/-- Canonical joint probability measure on `(ℕ → ℕ) × (ℕ → ℕ)` for independent i.i.d. claims
`Po(1)` and inter-occurrence premiums `Po(101 / 100)`. -/
@[nolint defsWithUnderscore]
def poissonModelMeasure : Measure ((ℕ → ℕ) × (ℕ → ℕ)) :=
  (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure 1).prod
    (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure (101 / 100))
/-- Definitional expansion of `poissonModelMeasure`. -/
theorem poissonModelMeasure_def :
    poissonModelMeasure = (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure 1).prod
      (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure (101 / 100)) := by rfl
/-- `poissonModelMeasure` is a probability measure. -/
instance instIsProbabilityMeasurePoissonModelMeasure :
    IsProbabilityMeasure poissonModelMeasure := by rw [poissonModelMeasure_def]; infer_instance

/-- Canonical claim coordinate sequence `X_n(ω) = ω.1 n` under `poissonModelMeasure`. -/
@[nolint defsWithUnderscore]
def poissonClaimSeq (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ := ω.1 n
/-- Definitional expansion of `poissonClaimSeq`. -/
theorem poissonClaimSeq_def :
    poissonClaimSeq = fun (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) ↦ ω.1 n := by rfl
/-- Pointwise evaluation of `poissonClaimSeq`. -/
@[simp, grind =] theorem poissonClaimSeq_apply (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) :
    poissonClaimSeq n ω = ω.1 n := by rfl
/-- Canonical untruncated premium sequence `Y_n(ω) = ω.2 n` under `poissonModelMeasure`. -/
@[nolint defsWithUnderscore]
def poissonPremSeq (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ := ω.2 n
/-- Definitional expansion of `poissonPremSeq`. -/
theorem poissonPremSeq_def :
    poissonPremSeq = fun (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) ↦ ω.2 n := by rfl
/-- Pointwise evaluation of `poissonPremSeq`. -/
@[simp, grind =] theorem poissonPremSeq_apply (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) :
    poissonPremSeq n ω = ω.2 n := by rfl
/-- Truncated premium sequence `Y_{m,n}(ω) = min (ω.2 n) m` at threshold `m`. -/
@[nolint defsWithUnderscore]
def poissonPremTruncSeq (m n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ := min (ω.2 n) m
/-- Definitional expansion of `poissonPremTruncSeq`. -/
theorem poissonPremTruncSeq_def (m : ℕ) :
    poissonPremTruncSeq m = fun (n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) ↦ min (ω.2 n) m := by rfl
/-- Pointwise evaluation of `poissonPremTruncSeq`. -/
@[simp, grind =] theorem poissonPremTruncSeq_apply (m n : ℕ) (ω : (ℕ → ℕ) × (ℕ → ℕ)) :
    poissonPremTruncSeq m n ω = min (ω.2 n) m := by rfl
private lemma measurable_claim (n : ℕ) : Measurable (poissonClaimSeq n) :=
  (measurable_pi_apply n).comp measurable_fst
private lemma measurable_prem (n : ℕ) : Measurable (poissonPremSeq n) :=
  (measurable_pi_apply n).comp measurable_snd
private lemma measurable_trunc (m n : ℕ) : Measurable (poissonPremTruncSeq m n) :=
  (measurable_of_countable (fun k : ℕ ↦ min k m)).comp (measurable_prem n)
/-- Marginal Poisson law `Po(1)` of `poissonClaimSeq n` under `poissonModelMeasure`. -/
theorem hasLaw_poissonClaimSeq (n : ℕ) :
    HasLaw (poissonClaimSeq n) (poissonMeasure 1) poissonModelMeasure :=
  ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ poissonMeasure 1) n).comp
    measurePreserving_fst).hasLaw
/-- Marginal Poisson law `Po(101 / 100)` of `poissonPremSeq n` under `poissonModelMeasure`. -/
theorem hasLaw_poissonPremSeq (n : ℕ) :
    HasLaw (poissonPremSeq n) (poissonMeasure (101 / 100)) poissonModelMeasure :=
  ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ poissonMeasure (101 / 100)) n).comp
    measurePreserving_snd).hasLaw
/-- Pushforward of `poissonPremTruncSeq m n` equals `(truncPmf ...).toMeasure`. -/
theorem map_poissonPremTruncSeq (m n : ℕ) :
    poissonModelMeasure.map (poissonPremTruncSeq m n) =
      (truncPmf (poissonMeasure (101 / 100)).toPMF m).toMeasure := by
  have hm_min : Measurable (fun k : ℕ ↦ min k m) := measurable_of_countable _
  change poissonModelMeasure.map ((fun k : ℕ ↦ min k m) ∘ poissonPremSeq n) = _
  rw [← Measure.map_map hm_min (measurable_prem n), (hasLaw_poissonPremSeq n).map_eq]
  conv_lhs => rw [← Measure.toPMF_toMeasure (μ := poissonMeasure (101 / 100))]
  rw [PMF.toMeasure_map _ _ hm_min, truncPmf_def]
/-- Marginal law of `poissonPremTruncSeq m n` via `truncPmf`. -/
theorem hasLaw_poissonPremTruncSeq (m n : ℕ) :
    HasLaw (poissonPremTruncSeq m n)
      (truncPmf (poissonMeasure (101 / 100)).toPMF m).toMeasure poissonModelMeasure :=
  ⟨(measurable_trunc m n).aemeasurable, map_poissonPremTruncSeq m n⟩
/-- Mutual independence of `poissonClaimSeq`. -/
theorem iIndepFun_poissonClaimSeq : iIndepFun poissonClaimSeq poissonModelMeasure := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun n ↦ (measurable_claim n).aemeasurable]
  exact measurePreserving_fst.map_eq.trans
    (congrArg _ (funext fun n ↦ ((hasLaw_poissonClaimSeq n).map_eq).symm))
/-- Mutual independence of `poissonPremSeq`. -/
theorem iIndepFun_poissonPremSeq : iIndepFun poissonPremSeq poissonModelMeasure := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun n ↦ (measurable_prem n).aemeasurable]
  exact measurePreserving_snd.map_eq.trans
    (congrArg _ (funext fun n ↦ ((hasLaw_poissonPremSeq n).map_eq).symm))
/-- Mutual independence of `poissonPremTruncSeq m`. -/
theorem iIndepFun_poissonPremTruncSeq (m : ℕ) :
    iIndepFun (poissonPremTruncSeq m) poissonModelMeasure :=
  iIndepFun_poissonPremSeq.comp (fun _ k ↦ min k m) fun _ ↦ measurable_of_countable _
/-- Sequence-level independence between `poissonClaimSeq` and `poissonPremSeq`. -/
theorem indepFun_poissonClaimSeq_poissonPremSeq :
    IndepFun (fun ω n ↦ poissonClaimSeq n ω) (fun ω n ↦ poissonPremSeq n ω) poissonModelMeasure :=
  indepFun_prod measurable_id measurable_id
/-- Sequence-level independence between `poissonClaimSeq` and `poissonPremTruncSeq m`. -/
theorem indepFun_poissonClaimSeq_poissonPremTruncSeq (m : ℕ) :
    IndepFun (fun ω n ↦ poissonClaimSeq n ω) (fun ω n ↦ poissonPremTruncSeq m n ω)
      poissonModelMeasure :=
  indepFun_poissonClaimSeq_poissonPremSeq.comp measurable_id <| measurable_pi_iff.2 fun n ↦
    (measurable_of_countable (fun k : ℕ ↦ min k m)).comp (measurable_pi_apply n)
private lemma indepFun_claim_trunc_apply (m n : ℕ) :
    IndepFun (poissonClaimSeq n) (poissonPremTruncSeq m n) poissonModelMeasure :=
  (indepFun_poissonClaimSeq_poissonPremTruncSeq m).comp (measurable_pi_apply n)
    (measurable_pi_apply n)
/-- Identical distribution along `poissonClaimSeq`. -/
theorem identDistrib_poissonClaimSeq (n : ℕ) :
    IdentDistrib (poissonClaimSeq n) (poissonClaimSeq 0)
      poissonModelMeasure poissonModelMeasure :=
  ⟨(measurable_claim n).aemeasurable, (measurable_claim 0).aemeasurable,
    by rw [(hasLaw_poissonClaimSeq n).map_eq, (hasLaw_poissonClaimSeq 0).map_eq]⟩
/-- Identical distribution along `poissonPremSeq`. -/
theorem identDistrib_poissonPremSeq (n : ℕ) :
    IdentDistrib (poissonPremSeq n) (poissonPremSeq 0) poissonModelMeasure poissonModelMeasure :=
  ⟨(measurable_prem n).aemeasurable, (measurable_prem 0).aemeasurable,
    by rw [(hasLaw_poissonPremSeq n).map_eq, (hasLaw_poissonPremSeq 0).map_eq]⟩
/-- Identical distribution along `poissonPremTruncSeq m`. -/
theorem identDistrib_poissonPremTruncSeq (m n : ℕ) :
    IdentDistrib (poissonPremTruncSeq m n) (poissonPremTruncSeq m 0)
      poissonModelMeasure poissonModelMeasure :=
  (identDistrib_poissonPremSeq n).comp (measurable_of_countable (fun k : ℕ ↦ min k m))
/-- Almost-sure upper bound `poissonPremTruncSeq m n ≤ m`. -/
theorem ae_poissonPremTruncSeq_le (m n : ℕ) :
    ∀ᵐ ω ∂poissonModelMeasure, poissonPremTruncSeq m n ω ≤ m :=
  Filter.Eventually.of_forall fun _ ↦ min_le_right _ _
/-- Exact point-mass formula `P(X_n = k) = exp (-1) / k!` for `poissonClaimSeq`. -/
theorem poissonClaimSeq_prob_eq (n k : ℕ) :
    poissonModelMeasure.real {ω | poissonClaimSeq n ω = k} = Real.exp (-1) / (k ! : ℝ) := by
  simpa using measureReal_eq_of_hasLaw_poissonMeasure (hasLaw_poissonClaimSeq n) k
/-- Exact point-mass formula `P(Y_n = k) = exp (-101/100) * (101/100)^k / k!`. -/
theorem poissonPremSeq_prob_eq (n k : ℕ) :
    poissonModelMeasure.real {ω | poissonPremSeq n ω = k} =
      Real.exp (-(101 / 100 : ℝ)) * (101 / 100 : ℝ) ^ k / (k ! : ℝ) := by
  simpa using measureReal_eq_of_hasLaw_poissonMeasure (hasLaw_poissonPremSeq n) k
/-- Below threshold `m`, `poissonPremTruncSeq m n` agrees in law with `poissonPremSeq n`. -/
theorem poissonPremTruncSeq_prob_lt {m n k : ℕ} (hk : k < m) :
    poissonModelMeasure.real {ω | poissonPremTruncSeq m n ω = k} =
      poissonModelMeasure.real {ω | poissonPremSeq n ω = k} := by
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, poissonPremTruncSeq_apply, poissonPremSeq_apply]
  omega
/-- At threshold `m`, `P(Y_{m,n} = m) = P(m ≤ Y_n)`. -/
theorem poissonPremTruncSeq_prob_eq (m n : ℕ) :
    poissonModelMeasure.real {ω | poissonPremTruncSeq m n ω = m} =
      poissonModelMeasure.real {ω | m ≤ poissonPremSeq n ω} := by
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, poissonPremTruncSeq_apply, poissonPremSeq_apply]
  omega
/-- Strictly above `m`, `poissonPremTruncSeq m n` has zero point mass. -/
theorem poissonPremTruncSeq_prob_gt {m n k : ℕ} (hk : m < k) :
    poissonModelMeasure.real {ω | poissonPremTruncSeq m n ω = k} = 0 := by
  suffices {ω | poissonPremTruncSeq m n ω = k} = ∅ by rw [this]; simp
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, poissonPremTruncSeq_apply]
  omega
/-- Strict positivity of the truncated top atom `P(Y_{m,n} = m) > 0`. -/
theorem poissonPremTruncSeq_prob_pos (m n : ℕ) :
    0 < poissonModelMeasure.real {ω | poissonPremTruncSeq m n ω = m} := by
  rw [poissonPremTruncSeq_prob_eq]
  have hpos : 0 < poissonModelMeasure.real {ω | poissonPremSeq n ω = m} := by
    rw [poissonPremSeq_prob_eq]; positivity
  exact hpos.trans_le (measureReal_mono fun _ (h : _ = m) ↦ h.symm.le)
private lemma trunc_mass_aux (m n : ℕ) :
    (∀ k < m, poissonModelMeasure.real {ω | poissonPremTruncSeq m n ω = k} =
        poissonModelMeasure.real {ω | poissonPremSeq n ω = k} ∧
      poissonModelMeasure.real {ω | poissonPremTruncSeq m n ω = k} =
        Real.exp (-(101 / 100 : ℝ)) * (101 / 100 : ℝ) ^ k / (k ! : ℝ)) ∧
    poissonModelMeasure.real {ω | poissonPremTruncSeq m n ω = m} =
      poissonModelMeasure.real {ω | m ≤ poissonPremSeq n ω} ∧
    (∀ k > m, poissonModelMeasure.real {ω | poissonPremTruncSeq m n ω = k} = 0) :=
  ⟨fun k hk ↦ ⟨poissonPremTruncSeq_prob_lt hk,
      (poissonPremTruncSeq_prob_lt hk).trans (poissonPremSeq_prob_eq n k)⟩,
    poissonPremTruncSeq_prob_eq m n, fun _ hk ↦ poissonPremTruncSeq_prob_gt hk⟩
/-- Complete point-mass characterization for the `m = 10` truncated Poisson premium law. -/
theorem trunc_10_mass (n : ℕ) :
    (∀ k < 10, poissonModelMeasure.real {ω | poissonPremTruncSeq 10 n ω = k} =
        poissonModelMeasure.real {ω | poissonPremSeq n ω = k} ∧
      poissonModelMeasure.real {ω | poissonPremTruncSeq 10 n ω = k} =
        Real.exp (-(101 / 100 : ℝ)) * (101 / 100 : ℝ) ^ k / (k ! : ℝ)) ∧
    poissonModelMeasure.real {ω | poissonPremTruncSeq 10 n ω = 10} =
      poissonModelMeasure.real {ω | 10 ≤ poissonPremSeq n ω} ∧
    (∀ k > 10, poissonModelMeasure.real {ω | poissonPremTruncSeq 10 n ω = k} = 0) :=
  trunc_mass_aux 10 n
/-- Complete point-mass characterization for the `m = 15` truncated Poisson premium law. -/
theorem trunc_15_mass (n : ℕ) :
    (∀ k < 15, poissonModelMeasure.real {ω | poissonPremTruncSeq 15 n ω = k} =
        poissonModelMeasure.real {ω | poissonPremSeq n ω = k} ∧
      poissonModelMeasure.real {ω | poissonPremTruncSeq 15 n ω = k} =
        Real.exp (-(101 / 100 : ℝ)) * (101 / 100 : ℝ) ^ k / (k ! : ℝ)) ∧
    poissonModelMeasure.real {ω | poissonPremTruncSeq 15 n ω = 15} =
      poissonModelMeasure.real {ω | 15 ≤ poissonPremSeq n ω} ∧
    (∀ k > 15, poissonModelMeasure.real {ω | poissonPremTruncSeq 15 n ω = k} = 0) :=
  trunc_mass_aux 15 n
end CanonicalRealization

/-! ### 3. Strict net profit before and after truncation (`m = 10`, `m = 15`, and `m ≥ 10`) -/

section NetProfit

private lemma integrable_trunc_cast (m n : ℕ) :
    Integrable (fun ω ↦ (poissonPremTruncSeq m n ω : ℝ)) poissonModelMeasure := by
  refine (integrable_const (m : ℝ)).mono' ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
    (measurable_trunc m n)).aestronglyMeasurable ?_
  filter_upwards [ae_poissonPremTruncSeq_le m n] with _ hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.2 hω

/-- Exact untruncated drift `E[X_0 - Y_0] = -1 / 100` (so `E[Y_0 - X_0] = 1 / 100 > 0`). -/
theorem integral_poissonClaimSeq_sub_poissonPremSeq :
    ∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremSeq 0 ω : ℝ)) ∂poissonModelMeasure =
      -1 / 100 := by
  rw [integral_sub (integrable_natCast_of_hasLaw_poissonMeasure (hasLaw_poissonClaimSeq 0))
      (integrable_natCast_of_hasLaw_poissonMeasure (hasLaw_poissonPremSeq 0)),
    integral_natCast_of_hasLaw_poissonMeasure (hasLaw_poissonClaimSeq 0),
    integral_natCast_of_hasLaw_poissonMeasure (hasLaw_poissonPremSeq 0)]
  norm_num
private lemma factorial_mul_pow_le (m : ℕ) : ∀ i : ℕ, m ! * (m + 1) ^ i ≤ (m + i)!
  | 0 => by simp
  | i + 1 => by
    rw [show m + (i + 1) = (m + i) + 1 by omega, Nat.factorial_succ, pow_succ]
    exact (by ring : m ! * ((m + 1) ^ i * (m + 1)) = (m + 1) * (m ! * (m + 1) ^ i)).trans_le
      (Nat.mul_le_mul (by omega) (factorial_mul_pow_le m i))
/-- Quantitative geometric-series bound on expectation loss `E[Y_0 - min(Y_0, m)]` for `1 ≤ m`. -/
theorem poissonPremSeq_integral_sub_trunc_le {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ ∫ ω, ((poissonPremSeq 0 ω : ℝ) - (poissonPremTruncSeq m 0 ω : ℝ)) ∂poissonModelMeasure ∧
      ∫ ω, ((poissonPremSeq 0 ω : ℝ) - (poissonPremTruncSeq m 0 ω : ℝ)) ∂poissonModelMeasure ≤
        (100 / 201 : ℝ) * ((101 / 100 : ℝ) ^ (m + 1) / (m ! : ℝ)) *
          (1 - 101 / (100 * (m + 1 : ℝ)))⁻¹ := by
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) - ((min k m : ℕ) : ℝ)
  refine ⟨integral_nonneg fun ω ↦ sub_nonneg.2 (Nat.cast_le.2 (min_le_left _ _)), ?_⟩
  change ∫ ω, (g ∘ poissonPremSeq 0) ω ∂poissonModelMeasure ≤ _
  rw [(hasLaw_poissonPremSeq 0).integral_comp (measurable_of_countable g).aestronglyMeasurable,
    integral_poissonMeasure]
  simp only [smul_eq_mul, NNReal.coe_div, NNReal.coe_ofNat]
  let a : ℕ → ℝ := fun k ↦ Real.exp (-(101 / 100 : ℝ)) * (101 / 100 : ℝ) ^ k / (k ! : ℝ) * g k
  let q : ℝ := (101 / 100 : ℝ) / (m + 1 : ℝ)
  let C : ℝ := (100 / 201 : ℝ) * ((101 / 100 : ℝ) ^ (m + 1) / (m ! : ℝ))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
    rw [div_lt_one (by linarith)]; linarith
  have hexp : Real.exp (-(101 / 100 : ℝ)) ≤ 100 / 201 := by
    have h1 : (201 / 100 : ℝ) ≤ Real.exp (101 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (101 / 100 : ℝ)]
    rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have hterm (i : ℕ) : a (i + (m + 1)) ≤ C * q ^ i := by
    have hg_eq : g (i + (m + 1)) = (i + 1 : ℝ) := by
      dsimp [g]; rw [min_eq_right (by omega : m ≤ i + (m + 1))]; push_cast; ring
    have hfac : (i + 1) * (m ! * (m + 1) ^ i) ≤ (i + (m + 1))! := by
      rw [show i + (m + 1) = (m + i) + 1 by omega, Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) (factorial_mul_pow_le m i)
    have hdiv : (i + 1 : ℝ) / ((i + (m + 1))! : ℝ) ≤ 1 / ((m ! : ℝ) * (m + 1 : ℝ) ^ i) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast hfac
    have hpow : (101 / 100 : ℝ) ^ (i + (m + 1)) / ((m ! : ℝ) * (m + 1 : ℝ) ^ i) =
        ((101 / 100 : ℝ) ^ (m + 1) / (m ! : ℝ)) * q ^ i := by
      dsimp [q]; rw [add_comm i (m + 1), pow_add, div_pow (101 / 100 : ℝ) (m + 1 : ℝ) i]
      field_simp
    calc a (i + (m + 1))
        = Real.exp (-(101 / 100 : ℝ)) * (101 / 100 : ℝ) ^ (i + (m + 1)) *
            ((i + 1 : ℝ) / ((i + (m + 1))! : ℝ)) := by simp only [a, hg_eq]; ring
      _ ≤ (100 / 201 : ℝ) * (101 / 100 : ℝ) ^ (i + (m + 1)) *
            (1 / ((m ! : ℝ) * (m + 1 : ℝ) ^ i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hexp (by positivity)) hdiv
            (by positivity) (by positivity)
      _ = C * q ^ i := by dsimp [C]; rw [mul_assoc, mul_one_div, hpow]; ring
  have hgeom := (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have hshift : Summable fun i : ℕ ↦ a (i + (m + 1)) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (by positivity) (sub_nonneg.2 (Nat.cast_le.2 (min_le_left _ _))))
      hterm hgeom
  change ∑' k : ℕ, a k ≤ _
  rw [← ((summable_nat_add_iff (m + 1)).1 hshift).sum_add_tsum_nat_add (m + 1),
    Finset.sum_eq_zero fun k hk ↦ by
      dsimp [a, g]
      rw [min_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), sub_self, mul_zero],
    zero_add]
  refine (hshift.tsum_le_tsum hterm hgeom).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]; dsimp [q]; rw [div_div]
private lemma drift_trunc_eq (m : ℕ) :
    ∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremTruncSeq m 0 ω : ℝ)) ∂poissonModelMeasure =
      -1 / 100 + ∫ ω, ((poissonPremSeq 0 ω : ℝ) - (poissonPremTruncSeq m 0 ω : ℝ))
        ∂poissonModelMeasure := by
  have hintX := integrable_natCast_of_hasLaw_poissonMeasure (hasLaw_poissonClaimSeq 0)
  have hintY := integrable_natCast_of_hasLaw_poissonMeasure (hasLaw_poissonPremSeq 0)
  have hintYm := integrable_trunc_cast m 0
  have h1 := integral_poissonClaimSeq_sub_poissonPremSeq; rw [integral_sub hintX hintY] at h1
  rw [integral_sub hintX hintYm, integral_sub hintY hintYm]; linarith
private lemma drift_trunc_antitone {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremTruncSeq m₂ 0 ω : ℝ)) ∂poissonModelMeasure ≤
      ∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremTruncSeq m₁ 0 ω : ℝ))
        ∂poissonModelMeasure := by
  have hintX := integrable_natCast_of_hasLaw_poissonMeasure (hasLaw_poissonClaimSeq 0)
  refine integral_mono (hintX.sub (integrable_trunc_cast m₂ 0))
    (hintX.sub (integrable_trunc_cast m₁ 0)) fun ω ↦ ?_
  simp only [poissonPremTruncSeq_apply]
  linarith [Nat.cast_le (α := ℝ).2 (min_le_min (le_refl (ω.2 0)) hm)]
private lemma integral_sub_neg_swap (m : ℕ) :
    ∫ ω, ((poissonPremTruncSeq m 0 ω : ℝ) - (poissonClaimSeq 0 ω : ℝ)) ∂poissonModelMeasure =
      -∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremTruncSeq m 0 ω : ℝ))
        ∂poissonModelMeasure := by
  rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Strict net profit and `< 10⁻⁶` drift accuracy for the `m = 10` Poisson truncation. -/
theorem poissonTrunc10_net_profit :
    ∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremTruncSeq 10 0 ω : ℝ)) ∂poissonModelMeasure < 0 ∧
      0 < ∫ ω, ((poissonPremTruncSeq 10 0 ω : ℝ) - (poissonClaimSeq 0 ω : ℝ))
        ∂poissonModelMeasure ∧
      |∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremTruncSeq 10 0 ω : ℝ))
          ∂poissonModelMeasure - (-1 / 100)| < (10 : ℝ) ^ (-6 : ℤ) := by
  obtain ⟨h0, hle⟩ := poissonPremSeq_integral_sub_trunc_le (m := 10) (by omega)
  have hlt := hle.trans_lt (show _ < (10 : ℝ) ^ (-6 : ℤ) by norm_num [Nat.factorial])
  have heq := drift_trunc_eq 10
  have hneg : ∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremTruncSeq 10 0 ω : ℝ))
      ∂poissonModelMeasure < 0 := by
    have : (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 := by norm_num
    linarith
  refine ⟨hneg, by rw [integral_sub_neg_swap]; linarith, ?_⟩
  rwa [heq, add_sub_cancel_left, abs_of_nonneg h0]

/-- Strict net profit, `< 10⁻¹²` drift accuracy, and comparison with `m = 10` for `m = 15`. -/
theorem poissonTrunc15_net_profit :
    ∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremTruncSeq 15 0 ω : ℝ)) ∂poissonModelMeasure ≤
      ∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremTruncSeq 10 0 ω : ℝ)) ∂poissonModelMeasure ∧
    ∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremTruncSeq 15 0 ω : ℝ)) ∂poissonModelMeasure < 0 ∧
      0 < ∫ ω, ((poissonPremTruncSeq 15 0 ω : ℝ) - (poissonClaimSeq 0 ω : ℝ))
        ∂poissonModelMeasure ∧
      |∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremTruncSeq 15 0 ω : ℝ))
          ∂poissonModelMeasure - (-1 / 100)| < (10 : ℝ) ^ (-12 : ℤ) := by
  obtain ⟨h0, hle⟩ := poissonPremSeq_integral_sub_trunc_le (m := 15) (by omega)
  have hlt := hle.trans_lt (show _ < (10 : ℝ) ^ (-12 : ℤ) by norm_num [Nat.factorial])
  have hmono := drift_trunc_antitone (by omega : 10 ≤ 15)
  have hneg := hmono.trans_lt poissonTrunc10_net_profit.1
  refine ⟨hmono, hneg, by rw [integral_sub_neg_swap]; linarith, ?_⟩
  rwa [drift_trunc_eq 15, add_sub_cancel_left, abs_of_nonneg h0]

/-- Strict net profit holds for every Poisson truncation threshold `m ≥ 10`. -/
theorem poissonTrunc_net_profit_of_ge_ten {m : ℕ} (hm : 10 ≤ m) :
    ∫ ω, ((poissonClaimSeq 0 ω : ℝ) - (poissonPremTruncSeq m 0 ω : ℝ)) ∂poissonModelMeasure < 0 ∧
      0 < ∫ ω, ((poissonPremTruncSeq m 0 ω : ℝ) - (poissonClaimSeq 0 ω : ℝ))
        ∂poissonModelMeasure := by
  have hneg := (drift_trunc_antitone hm).trans_lt poissonTrunc10_net_profit.1
  exact ⟨hneg, by rw [integral_sub_neg_swap]; linarith⟩

end NetProfit

/-! ### 4. Step generating-function equations, root multiplicities, and survival bounds -/

section RootsAndSurvival

/-- Explicit Laurent expansion of the `m`-truncated Poisson step generating function for `s ≠ 0`:
`exp (s - 1) * ((∑_{k < m} P(Y_0 = k) / s ^ k) + P(m ≤ Y_0) / s ^ m)`. -/
theorem stepGenFun_poissonTrunc_eq (m : ℕ) {s : ℂ} (hs : s ≠ 0) :
    stepGenFun poissonModelMeasure (poissonClaimSeq 0) (poissonPremTruncSeq m 0) s =
      Complex.exp (s - 1) *
        ((∑ k ∈ Finset.range m,
            (poissonModelMeasure.real {ω | poissonPremSeq 0 ω = k} : ℂ) / s ^ k) +
          (poissonModelMeasure.real {ω | m ≤ poissonPremSeq 0 ω} : ℂ) / s ^ m) := by
  have hexp : natPgf poissonModelMeasure (poissonClaimSeq 0) s = Complex.exp (s - 1) := by
    simpa using natPgf_of_hasLaw_poissonMeasure (hasLaw_poissonClaimSeq 0) s
  rw [stepGenFun_eq_mul_natPgf (indepFun_claim_trunc_apply m 0) (measurable_claim 0).aemeasurable
      (measurable_trunc m 0).aemeasurable (ae_poissonPremTruncSeq_le m 0) hs,
    hexp, natPgf_eq_sum_of_ae_le (ae_poissonPremTruncSeq_le m 0) s⁻¹,
    Finset.sum_range_succ, poissonPremTruncSeq_prob_eq]
  congr 1; rw [inv_pow, ← div_eq_mul_inv]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [poissonPremTruncSeq_prob_lt (Finset.mem_range.1 hk), inv_pow, ← div_eq_mul_inv]

private lemma poissonTrunc_shifted_prob_one_pos (m : ℕ) :
    0 < poissonModelMeasure.real
      {ω | poissonClaimSeq 0 ω + (m - poissonPremTruncSeq m 0 ω) = 1} := by
  let A : Set ((ℕ → ℕ) × (ℕ → ℕ)) := {ω | poissonClaimSeq 0 ω = 1}
  let B : Set ((ℕ → ℕ) × (ℕ → ℕ)) := {ω | poissonPremTruncSeq m 0 ω = m}
  have hsub : A ∩ B ⊆ {ω | poissonClaimSeq 0 ω + (m - poissonPremTruncSeq m 0 ω) = 1} :=
    fun ω ⟨h1, h2⟩ ↦ by simp only [A, B, Set.mem_ofPred_eq] at h1 h2 ⊢; omega
  have hind := IndepFun.measure_inter_preimage_eq_mul (indepFun_claim_trunc_apply m 0)
    (s := {1}) (t := {m}) (measurableSet_singleton 1) (measurableSet_singleton m)
  have hAB : poissonModelMeasure.real (A ∩ B) =
      poissonModelMeasure.real A * poissonModelMeasure.real B := by
    rw [measureReal_def, measureReal_def, measureReal_def]
    change (poissonModelMeasure ((poissonClaimSeq 0) ⁻¹' {1} ∩
      (poissonPremTruncSeq m 0) ⁻¹' {m})).toReal = _
    rw [hind, ENNReal.toReal_mul]; rfl
  have hA : 0 < poissonModelMeasure.real A := by
    change 0 < poissonModelMeasure.real {ω | poissonClaimSeq 0 ω = 1}
    rw [poissonClaimSeq_prob_eq]; positivity
  exact (mul_pos hA (poissonPremTruncSeq_prob_pos m 0)).trans_le (hAB ▸ measureReal_mono hsub)

/-- General root-counting theorem for every Poisson truncation threshold `m ≥ 10`: entire
analyticity, `stepPeriod = 1`, zero roots on `Metric.sphere 0 1 \ {1}`, and exact root
multiplicity `m - 1` in both `Metric.ball 0 1 \ {0}` and `{s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}`. -/
theorem poissonTrunc_roots_of_ge_ten {m : ℕ} (hm : 10 ≤ m) :
    let F : ℂ → ℂ := fun z ↦
      clearedStepGenFun poissonModelMeasure (poissonClaimSeq 0) (poissonPremTruncSeq m 0) m z -
        z ^ m
    AnalyticOnNhd ℂ F Set.univ ∧ AnalyticOnNhd ℂ F (Metric.closedBall 0 1) ∧
      stepPeriod poissonModelMeasure (poissonClaimSeq 0) (poissonPremTruncSeq m 0) m = 1 ∧
      (∀ s ∈ Metric.sphere (0 : ℂ) 1, s ≠ 1 → F s ≠ 0) ∧
      (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, analyticOrderNatAt F s) = m - 1 ∧
      (∑ᶠ s ∈ {s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}, analyticOrderNatAt F s) = m - 1 ∧
      (∀ s : ℂ, s ≠ 0 →
        (stepGenFun poissonModelMeasure (poissonClaimSeq 0) (poissonPremTruncSeq m 0) s = 1 ↔
          F s = 0)) := by
  intro F
  have hm1 : 1 ≤ m := by omega
  have hXY := indepFun_claim_trunc_apply m 0
  have hX : AEMeasurable (poissonClaimSeq 0) poissonModelMeasure :=
    (measurable_claim 0).aemeasurable
  have hY : AEMeasurable (poissonPremTruncSeq m 0) poissonModelMeasure :=
    (measurable_trunc m 0).aemeasurable
  have hae := ae_poissonPremTruncSeq_le m 0
  have hX0 : 0 < poissonModelMeasure.real {ω | poissonClaimSeq 0 ω = 0} := by
    rw [poissonClaimSeq_prob_eq]; positivity
  have hYm := poissonPremTruncSeq_prob_pos m 0
  have hnet := (poissonTrunc_net_profit_of_ge_ten hm).2
  obtain ⟨hana_cb, hcnt_cb, _⟩ := lem_roots_number_closedBall hXY hX hY hm1 hae hX0 hYm hnet
    ⟨2, by norm_num, summable_poisson_pow (hasLaw_poissonClaimSeq 0) 2⟩
  obtain ⟨hper, hcnt_ball, hbdy⟩ :=
    lem_roots_number_ball_of_prob_one_pos hXY hX hY hm1 hae hX0 hYm
      (integrable_natCast_of_hasLaw_poissonMeasure (hasLaw_poissonClaimSeq 0)) hnet
      (poissonTrunc_shifted_prob_one_pos m)
  have hana_univ : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦ by
    have hF_def : F = fun w ↦ Complex.exp (w - 1) * (∑ k ∈ Finset.range (m + 1),
        (poissonModelMeasure.real {ω | poissonPremTruncSeq m 0 ω = k} : ℂ) * w ^ (m - k)) -
        w ^ m := funext fun w ↦ by
      have hw : natPgf poissonModelMeasure (poissonClaimSeq 0) w = Complex.exp (w - 1) := by
        simpa using natPgf_of_hasLaw_poissonMeasure (hasLaw_poissonClaimSeq 0) w
      simp only [F, clearedStepGenFun_def, hw]
    rw [hF_def]
    exact (((analyticAt_id.sub analyticAt_const).cexp).mul
      (Finset.analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.mul (analyticAt_id.pow _))).sub
      (analyticAt_id.pow m)
  have hF0_ne : F 0 ≠ 0 := by
    simp only [F, clearedStepGenFun_zero, zero_pow (by omega : m ≠ 0), sub_zero,
      ← Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.2 (mul_pos hX0 hYm).ne'
  have hord0 : analyticOrderNatAt F 0 = 0 :=
    by_contra fun hne ↦ hF0_ne (apply_eq_zero_of_analyticOrderNatAt_ne_zero hne)
  have hcnt_punc : (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, analyticOrderNatAt F s) = m - 1 := by
    change (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt F s) = m - 1 at hcnt_ball
    refine (finsum_congr fun s ↦ ?_).trans hcnt_ball
    by_cases hs : s = 0 <;> simp [hs, hord0]
  refine ⟨hana_univ, hana_cb, hper, fun s hs hs1 hFs ↦ hbdy s hs hs1 (sub_eq_zero.1 hFs),
    hcnt_punc, hcnt_cb, fun s hs ↦ ?_⟩
  rw [stepGenFun_eq_one_iff hXY hX hY hae hs, sub_eq_zero]
/-- Root-counting theorem for the `m = 10` truncated Poisson step equation (`9` roots). -/
theorem poissonTrunc10_roots :
    let F : ℂ → ℂ := fun z ↦
      clearedStepGenFun poissonModelMeasure (poissonClaimSeq 0) (poissonPremTruncSeq 10 0) 10 z -
        z ^ 10
    AnalyticOnNhd ℂ F Set.univ ∧ AnalyticOnNhd ℂ F (Metric.closedBall 0 1) ∧
      stepPeriod poissonModelMeasure (poissonClaimSeq 0) (poissonPremTruncSeq 10 0) 10 = 1 ∧
      (∀ s ∈ Metric.sphere (0 : ℂ) 1, s ≠ 1 → F s ≠ 0) ∧
      (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, analyticOrderNatAt F s) = 9 ∧
      (∑ᶠ s ∈ {s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}, analyticOrderNatAt F s) = 9 ∧
      (∀ s : ℂ, s ≠ 0 → (Complex.exp (s - 1) * ((∑ k ∈ Finset.range 10,
          (poissonModelMeasure.real {ω | poissonPremSeq 0 ω = k} : ℂ) / s ^ k) +
          (poissonModelMeasure.real {ω | 10 ≤ poissonPremSeq 0 ω} : ℂ) / s ^ 10) = 1 ↔
        F s = 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := poissonTrunc_roots_of_ge_ten (m := 10) le_rfl
  exact ⟨h1, h2, h3, h4, h5, h6, fun s hs ↦ by
    rw [← stepGenFun_poissonTrunc_eq 10 hs]; exact h7 s hs⟩
/-- Root-counting theorem for the `m = 15` truncated Poisson step equation (`14` roots). -/
theorem poissonTrunc15_roots :
    let F : ℂ → ℂ := fun z ↦
      clearedStepGenFun poissonModelMeasure (poissonClaimSeq 0) (poissonPremTruncSeq 15 0) 15 z -
        z ^ 15
    AnalyticOnNhd ℂ F Set.univ ∧ AnalyticOnNhd ℂ F (Metric.closedBall 0 1) ∧
      stepPeriod poissonModelMeasure (poissonClaimSeq 0) (poissonPremTruncSeq 15 0) 15 = 1 ∧
      (∀ s ∈ Metric.sphere (0 : ℂ) 1, s ≠ 1 → F s ≠ 0) ∧
      (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, analyticOrderNatAt F s) = 14 ∧
      (∑ᶠ s ∈ {s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}, analyticOrderNatAt F s) = 14 ∧
      (∀ s : ℂ, s ≠ 0 → (Complex.exp (s - 1) * ((∑ k ∈ Finset.range 15,
          (poissonModelMeasure.real {ω | poissonPremSeq 0 ω = k} : ℂ) / s ^ k) +
          (poissonModelMeasure.real {ω | 15 ≤ poissonPremSeq 0 ω} : ℂ) / s ^ 15) = 1 ↔
        F s = 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := poissonTrunc_roots_of_ge_ten (m := 15) (by omega)
  exact ⟨h1, h2, h3, h4, h5, h6, fun s hs ↦ by
    rw [← stepGenFun_poissonTrunc_eq 15 hs]; exact h7 s hs⟩
/-- Monotonicity of ultimate-time survival probability with respect to truncation threshold. -/
theorem intSurvProb_poissonTrunc_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : ℕ) :
    intSurvProb poissonModelMeasure poissonClaimSeq (poissonPremTruncSeq m₁) u ≤
      intSurvProb poissonModelMeasure poissonClaimSeq (poissonPremTruncSeq m₂) u := by
  have heq : poissonPremTruncSeq m₁ = fun n ω ↦ min (poissonPremTruncSeq m₂ n ω) m₁ := by
    ext n ω; simp [min_assoc, min_eq_right hm]
  rw [heq]; exact intSurvProb_trunc_le poissonModelMeasure poissonClaimSeq _ m₁ u
/-- Truncating `c θ ~ Po(101 / 100)` at threshold `m` never increases survival probability. -/
theorem intSurvProb_poissonTrunc_le_untruncated (m u : ℕ) :
    intSurvProb poissonModelMeasure poissonClaimSeq (poissonPremTruncSeq m) u ≤
      intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq u :=
  intSurvProb_trunc_le poissonModelMeasure poissonClaimSeq poissonPremSeq m u
/-- Survival probability comparison `φ_{10}(u) ≤ φ_{15}(u)` for all `u : ℕ`. -/
theorem intSurvProb_poissonTrunc10_le_15 (u : ℕ) :
    intSurvProb poissonModelMeasure poissonClaimSeq (poissonPremTruncSeq 10) u ≤
      intSurvProb poissonModelMeasure poissonClaimSeq (poissonPremTruncSeq 15) u :=
  intSurvProb_poissonTrunc_mono (by omega) u
/-- Survival probability comparison `φ_{15}(u) ≤ φ(u)` against the untruncated Poisson model. -/
theorem intSurvProb_poissonTrunc15_le_untruncated (u : ℕ) :
    intSurvProb poissonModelMeasure poissonClaimSeq (poissonPremTruncSeq 15) u ≤
      intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq u :=
  intSurvProb_poissonTrunc_le_untruncated 15 u
/-- Law invariance identifying any independent i.i.d. realization of `Po(1)` claims and
`truncPmf`-truncated `Po(101 / 100)` premiums with the canonical survival probability. -/
theorem intSurvProb_eq_poissonTrunc_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℕ} {m : ℕ} (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hlawX : ∀ n, HasLaw (X n) (poissonMeasure 1) P)
    (hlawY : ∀ n, HasLaw (Y n) (truncPmf (poissonMeasure (101 / 100)).toPMF m).toMeasure P)
    (u : ℕ) :
    intSurvProb P X Y u =
      intSurvProb poissonModelMeasure poissonClaimSeq (poissonPremTruncSeq m) u :=
  intSurvProb_eq_of_identDistrib hX hY hXY iIndepFun_poissonClaimSeq
    (iIndepFun_poissonPremTruncSeq m) (indepFun_poissonClaimSeq_poissonPremTruncSeq m)
    (fun n ↦ ⟨(hlawX n).aemeasurable, (hlawX 0).aemeasurable,
      by rw [(hlawX n).map_eq, (hlawX 0).map_eq]⟩)
    (fun n ↦ ⟨(hlawY n).aemeasurable, (hlawY 0).aemeasurable,
      by rw [(hlawY n).map_eq, (hlawY 0).map_eq]⟩)
    identDistrib_poissonClaimSeq (identDistrib_poissonPremTruncSeq m)
    ⟨(hlawX 0).aemeasurable, (measurable_claim 0).aemeasurable,
      by rw [(hlawX 0).map_eq, (hasLaw_poissonClaimSeq 0).map_eq]⟩
    ⟨(hlawY 0).aemeasurable, (measurable_trunc m 0).aemeasurable,
      by rw [(hlawY 0).map_eq, map_poissonPremTruncSeq m 0]⟩ u
private lemma stepCdf_poisson_le_integral_sub_trunc (m : ℕ) :
    stepCdf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-(m : ℤ) - 1) ≤
      ∫ ω, ((poissonPremSeq 0 ω : ℝ) - (poissonPremTruncSeq m 0 ω : ℝ)) ∂poissonModelMeasure := by
  let S : Set ((ℕ → ℕ) × (ℕ → ℕ)) := {ω | m + 1 ≤ poissonPremSeq 0 ω}
  have hsub : {ω | (poissonClaimSeq 0 ω : ℤ) - (poissonPremSeq 0 ω : ℤ) ≤ -(m : ℤ) - 1} ⊆ S :=
    fun ω hω ↦ by simp only [Set.mem_ofPred_eq, S] at hω ⊢; omega
  have hmS : MeasurableSet S := measurableSet_Ici.preimage (measurable_prem 0)
  have hint := (integrable_natCast_of_hasLaw_poissonMeasure (hasLaw_poissonPremSeq 0)).sub
    (integrable_trunc_cast m 0)
  have hind_le : ∀ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ≤
      (poissonPremSeq 0 ω : ℝ) - (poissonPremTruncSeq m 0 ω : ℝ) := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have hm_le : m + 1 ≤ ω.2 0 := hω
      simp only [poissonPremSeq_apply, poissonPremTruncSeq_apply,
        min_eq_right (by omega : m ≤ ω.2 0)]
      linarith [show (m : ℝ) + 1 ≤ (ω.2 0 : ℝ) by exact_mod_cast hm_le]
    · rw [Set.indicator_of_notMem hω]; exact sub_nonneg.2 (Nat.cast_le.2 (min_le_left _ _))
  have hcdf_le :
      stepCdf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-(m : ℤ) - 1) ≤
        poissonModelMeasure.real S := by rw [stepCdf_def]; exact measureReal_mono hsub
  have h_ind_eq : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂poissonModelMeasure =
      poissonModelMeasure.real S := by
    rw [integral_indicator_const (1 : ℝ) hmS, smul_eq_mul, mul_one]
  exact hcdf_le.trans (h_ind_eq ▸ integral_mono ((integrable_const (1 : ℝ)).indicator hmS) hint
    hind_le)
private lemma poisson_ineq_est (m : ℕ) :
    intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq (m + 1) *
        stepCdf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-(m : ℤ) - 1) ≤
      intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq 0 -
        ∑ i ∈ Finset.Icc 1 m, intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq i *
          stepPmf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-(i : ℤ)) ∧
    intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq 0 -
        ∑ i ∈ Finset.Icc 1 m, intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq i *
          stepPmf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-(i : ℤ)) ≤
      stepCdf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-(m : ℤ) - 1) :=
  ineq_est_repaired poissonModelMeasure iIndepFun_poissonClaimSeq iIndepFun_poissonPremSeq
    indepFun_poissonClaimSeq_poissonPremSeq identDistrib_poissonClaimSeq
    identDistrib_poissonPremSeq m
/-- Repaired residual tail estimate at `m = 10` with quantitative `< 10⁻⁶` tail bound. -/
theorem poisson_ineq_est_10 :
    (intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq 11 *
        stepCdf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-11) ≤
      intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq 0 -
        ∑ i ∈ Finset.Icc 1 10, intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq i *
          stepPmf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-(i : ℤ))) ∧
    (intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq 0 -
        ∑ i ∈ Finset.Icc 1 10, intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq i *
          stepPmf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-(i : ℤ)) ≤
      stepCdf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-11)) ∧
    stepCdf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-11) <
      (10 : ℝ) ^ (-6 : ℤ) := by
  obtain ⟨hlow, hhigh⟩ := poisson_ineq_est 10
  have h11 : -((10 : ℕ) : ℤ) - 1 = -11 := by norm_num
  rw [show (10 + 1 : ℕ) = 11 from rfl] at hlow; rw [h11] at hlow hhigh
  refine ⟨hlow, hhigh, ?_⟩; rw [← h11]
  exact ((stepCdf_poisson_le_integral_sub_trunc 10).trans
    (poissonPremSeq_integral_sub_trunc_le (m := 10) (by omega)).2).trans_lt
    (by norm_num [Nat.factorial])
/-- Repaired residual tail estimate at `m = 15` with quantitative `< 10⁻¹²` tail bound. -/
theorem poisson_ineq_est_15 :
    (intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq 16 *
        stepCdf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-16) ≤
      intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq 0 -
        ∑ i ∈ Finset.Icc 1 15, intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq i *
          stepPmf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-(i : ℤ))) ∧
    (intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq 0 -
        ∑ i ∈ Finset.Icc 1 15, intSurvProb poissonModelMeasure poissonClaimSeq poissonPremSeq i *
          stepPmf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-(i : ℤ)) ≤
      stepCdf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-16)) ∧
    stepCdf poissonModelMeasure (poissonClaimSeq 0) (poissonPremSeq 0) (-16) <
      (10 : ℝ) ^ (-12 : ℤ) := by
  obtain ⟨hlow, hhigh⟩ := poisson_ineq_est 15
  have h16 : -((15 : ℕ) : ℤ) - 1 = -16 := by norm_num
  rw [show (15 + 1 : ℕ) = 16 from rfl] at hlow; rw [h16] at hlow hhigh
  refine ⟨hlow, hhigh, ?_⟩; rw [← h16]
  exact ((stepCdf_poisson_le_integral_sub_trunc 15).trans
    (poissonPremSeq_integral_sub_trunc_le (m := 15) (by omega)).2).trans_lt
    (by norm_num [Nat.factorial])
end RootsAndSurvival
end Papers.arxiv_2306_16897
