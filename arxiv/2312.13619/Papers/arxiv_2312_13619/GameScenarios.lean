module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Hamilton, Nicholas Tawn (Nick Tawn),
   and David Firth, "The many routes to the ubiquitous Bradley-Terry model", arXiv:2312.13619v2
   (2025-08-07 revision), https://arxiv.org/abs/2312.13619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2312_13619.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import PaperLib.Probability.MarkovProcess.ContinuousMixing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Game-Scenario Motivations for the Bradley–Terry Model

Formalization of Section 6 (§§6.1–6.4) of Ian Hamilton, Nicholas Tawn, and David Firth,
*The many routes to the ubiquitous Bradley-Terry model* (`arXiv:2312.13619v2`, 2025-08-07):
game-style derivations of the Bradley–Terry pairwise choice probabilities from Poisson scoring,
sudden-death and `r`-point-difference contests, an accumulated-win-ratio recurrence, and a
continuous-time two-state Markov process.

## Main declarations

- **§6.1 Poisson scoring**: `poisson_joint_eq`, `poisson_sum_eq`, `poisson_joint_one_zero`,
  `poisson_sum_one_prob`, `poisson_sum_one_prob_pos`, `poisson_scoring_btProb`,
  `poisson_cond_binomial`, `gammaMeasure_one_eq_expMeasure`, `gamma_one_rate_discriminal_btProb`,
  `gamma_one_scale_discriminal_btProb`.
- **§6.2 Sudden death & `r`-difference contests**: `suddenDeathRoundProb`,
  `suddenDeathRoundProb_succ_eq`, `hasSum_suddenDeathRoundProb`, `tsum_suddenDeathRoundProb`,
  `tsum_suddenDeathRoundProb_eq_btProb`, `diffContestCondProb_eq`, `tsum_diffContestCondProb_eq`,
  `diffContestMatrix`, `isStochasticMatrix_diffContestMatrix`, `diffContestHarmonic`,
  `diffContest_hitBeforeProb_mid`, `diffContest_hitBeforeProb_mid_eq_btProb`.
- **§6.3 Accumulated win ratio**: `accWinProb`, `accWinProb_eq_div`, `accWinProb_eq_btProb`,
  `accWinTransition`, `isStochasticMatrix_accWinTransition`,
  `isStationaryMeasure_accWinTransition`, `isUnichain_accWinTransition`.
- **§6.4 Continuous-time Bradley–Terry process**: `btProcessGenerator`,
  `isMarkovGenerator_btProcessGenerator`, `btProcessStationary`, `isProbDist_btProcessStationary`,
  `vecMul_btProcessGenerator_eq_zero`, `eq_btProcessStationary_of_vecMul_eq_zero`,
  `btProcessGenerator_sq`, `btProcessStationaryMatrix`, `exp_smul_btProcessGenerator`,
  `isProbDist_vecMul_exp_smul_btProcessGenerator`, `tendsto_exp_smul_btProcessGenerator_matrix`,
  `tendsto_exp_smul_btProcessGenerator_apply_zero`, `tendsto_exp_smul_btProcessGenerator_btProb`,
  `tendsto_vecMul_exp_smul_btProcessGenerator`, `tendsto_vecMul_exp_smul_btProcessGenerator_zero`.

## Source correspondence

Corresponds to `Bradley-Terry.tex` (`arXiv:2312.13619v2`,
2025-08-07): §§6.1–6.4.
-/

public section

namespace Papers.arxiv_2312_13619

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

/-! ### §6.1 Poisson scoring -/

section PoissonScoring

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Joint point probability for independent Poisson random variables `X_i ~ Po(r_i)` and
`X_j ~ Po(r_j)`. -/
theorem poisson_joint_eq {X_i X_j : Ω → ℕ} {r_i r_j : ℝ≥0} (hXY : IndepFun X_i X_j P)
    (hXi : HasLaw X_i Po(r_i) P) (hXj : HasLaw X_j Po(r_j) P) (a b : ℕ) :
    P.real {ω | X_i ω = a ∧ X_j ω = b} =
      (Real.exp (-(r_i : ℝ)) * (r_i : ℝ) ^ a / (Nat.factorial a : ℝ)) *
        (Real.exp (-(r_j : ℝ)) * (r_j : ℝ) ^ b / (Nat.factorial b : ℝ)) := by
  let _ : IsFiniteMeasure P := hXi.isFiniteMeasure
  have hprod : HasLaw (fun ω ↦ (X_i ω, X_j ω)) (Po(r_i).prod Po(r_j)) P :=
    hXY.hasLaw_prod hXi hXj
  have hmeas : MeasurableSet (({a} : Set ℕ) ×ˢ ({b} : Set ℕ)) :=
    (measurableSet_singleton a).prod (measurableSet_singleton b)
  have hrew : {ω | X_i ω = a ∧ X_j ω = b} =
      {ω | (fun ω' ↦ (X_i ω', X_j ω')) ω ∈ ({a} : Set ℕ) ×ˢ ({b} : Set ℕ)} := by
    ext ω; simp
  rw [hrew, hprod.measureReal_eq (p := (· ∈ ({a} : Set ℕ) ×ˢ ({b} : Set ℕ))) hmeas]
  change (Po(r_i).prod Po(r_j)).real (({a} : Set ℕ) ×ˢ ({b} : Set ℕ)) = _
  rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
    ← Measure.real_def, poissonMeasure_real_singleton, poissonMeasure_real_singleton]

/-- Sum probability `P(X_i + X_j = m)` for independent Poisson random variables `X_i ~ Po(r_i)`
and `X_j ~ Po(r_j)`. -/
theorem poisson_sum_eq {X_i X_j : Ω → ℕ} {r_i r_j : ℝ≥0} (hXY : IndepFun X_i X_j P)
    (hXi : HasLaw X_i Po(r_i) P) (hXj : HasLaw X_j Po(r_j) P) (m : ℕ) :
    P.real {ω | X_i ω + X_j ω = m} =
      Real.exp (-((r_i : ℝ) + (r_j : ℝ))) * ((r_i : ℝ) + (r_j : ℝ)) ^ m /
        (Nat.factorial m : ℝ) := by
  have hadd : HasLaw (X_i + X_j) Po(r_i + r_j) P := hXY.hasLaw_add_poissonMeasure hXi hXj
  have hrew : {ω | X_i ω + X_j ω = m} = {ω | (X_i + X_j) ω ∈ ({m} : Set ℕ)} := by ext ω; simp
  rw [hrew, hadd.measureReal_eq (p := (· ∈ ({m} : Set ℕ))) (measurableSet_singleton m)]
  change Po(r_i + r_j).real {m} = _
  rw [poissonMeasure_real_singleton]
  simp only [NNReal.coe_add]

/-- Joint event `P(X_i = 1, X_j = 0)` for independent Poisson counts at rates `π i` and `π j`
over positive time `t`. -/
theorem poisson_joint_one_zero {X_i X_j : Ω → ℕ} {π : ι → ℝ} {i j : ι} {t : ℝ}
    (hi : 0 < π i) (hj : 0 < π j) (ht : 0 < t) (hXY : IndepFun X_i X_j P)
    (hXi : HasLaw X_i Po((π i * t).toNNReal) P)
    (hXj : HasLaw X_j Po((π j * t).toNNReal) P) :
    P.real {ω | X_i ω = 1 ∧ X_j ω = 0} = (π i * t) * Real.exp (-(π i * t + π j * t)) := by
  rw [poisson_joint_eq hXY hXi hXj 1 0,
    Real.coe_toNNReal _ (mul_nonneg hi.le ht.le),
    Real.coe_toNNReal _ (mul_nonneg hj.le ht.le)]
  simp only [pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one]
  rw [show Real.exp (-(π i * t)) * (π i * t) * Real.exp (-(π j * t)) =
      (π i * t) * (Real.exp (-(π i * t)) * Real.exp (-(π j * t))) by ring,
    ← Real.exp_add, neg_add]

/-- Total-score probability `P(X_i + X_j = 1)` for independent Poisson counts at rates `π i` and
`π j` over positive time `t`. -/
theorem poisson_sum_one_prob {X_i X_j : Ω → ℕ} {π : ι → ℝ} {i j : ι} {t : ℝ}
    (hi : 0 < π i) (hj : 0 < π j) (ht : 0 < t) (hXY : IndepFun X_i X_j P)
    (hXi : HasLaw X_i Po((π i * t).toNNReal) P)
    (hXj : HasLaw X_j Po((π j * t).toNNReal) P) :
    P.real {ω | X_i ω + X_j ω = 1} = ((π i + π j) * t) * Real.exp (-(π i * t + π j * t)) := by
  rw [poisson_sum_eq hXY hXi hXj 1,
    Real.coe_toNNReal _ (mul_nonneg hi.le ht.le),
    Real.coe_toNNReal _ (mul_nonneg hj.le ht.le)]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  ring

/-- The conditioning event `X_i + X_j = 1` has strictly positive probability for positive rates
and positive horizon `t`. -/
theorem poisson_sum_one_prob_pos {X_i X_j : Ω → ℕ} {π : ι → ℝ} {i j : ι} {t : ℝ}
    (hi : 0 < π i) (hj : 0 < π j) (ht : 0 < t) (hXY : IndepFun X_i X_j P)
    (hXi : HasLaw X_i Po((π i * t).toNNReal) P)
    (hXj : HasLaw X_j Po((π j * t).toNNReal) P) :
    0 < P.real {ω | X_i ω + X_j ω = 1} := by
  rw [poisson_sum_one_prob hi hj ht hXY hXi hXj]
  positivity

/-- **Poisson scoring (§6.1)**: conditional on a single total score `X_i + X_j = 1`, the
probability that team `i` scored equals `btProb π i j`, independent of `t > 0`. -/
theorem poisson_scoring_btProb {X_i X_j : Ω → ℕ} {π : ι → ℝ} {i j : ι} {t : ℝ}
    (hi : 0 < π i) (hj : 0 < π j) (ht : 0 < t) (hXY : IndepFun X_i X_j P)
    (hXi : HasLaw X_i Po((π i * t).toNNReal) P)
    (hXj : HasLaw X_j Po((π j * t).toNNReal) P) :
    P.real {ω | X_i ω = 1 ∧ X_j ω = 0} / P.real {ω | X_i ω + X_j ω = 1} = btProb π i j := by
  rw [poisson_joint_one_zero hi hj ht hXY hXi hXj, poisson_sum_one_prob hi hj ht hXY hXi hXj,
    btProb_def]
  have hexp : Real.exp (-(π i * t + π j * t)) ≠ 0 := Real.exp_ne_zero _
  have hden : π i + π j ≠ 0 := (add_pos hi hj).ne'
  field_simp [ht.ne', hexp, hden]

/-- **Poisson thinning to Binomial (§6.1)**: conditional on total goals `X_i + X_j = m`, the count
`X_i` is Binomial with parameters `(m, btProb π i j)`. -/
theorem poisson_cond_binomial {X_i X_j : Ω → ℕ} {π : ι → ℝ} {i j : ι} {t : ℝ}
    (hi : 0 < π i) (hj : 0 < π j) (ht : 0 < t) (hXY : IndepFun X_i X_j P)
    (hXi : HasLaw X_i Po((π i * t).toNNReal) P)
    (hXj : HasLaw X_j Po((π j * t).toNNReal) P) {k m : ℕ} (hk : k ≤ m) :
    P.real {ω | X_i ω = k ∧ X_i ω + X_j ω = m} / P.real {ω | X_i ω + X_j ω = m} =
      (Nat.choose m k : ℝ) * btProb π i j ^ k * btProb π j i ^ (m - k) := by
  have hset : {ω | X_i ω = k ∧ X_i ω + X_j ω = m} = {ω | X_i ω = k ∧ X_j ω = m - k} := by
    ext ω; simp only [Set.mem_ofPred_eq]; omega
  rw [hset, poisson_joint_eq hXY hXi hXj k (m - k), poisson_sum_eq hXY hXi hXj m,
    Real.coe_toNNReal _ (mul_nonneg hi.le ht.le),
    Real.coe_toNNReal _ (mul_nonneg hj.le ht.le), btProb_def, btProb_def]
  have hchoose : (Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (m - k) : ℝ) =
      (Nat.factorial m : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hexp : Real.exp (-(π i * t)) * Real.exp (-(π j * t)) =
      Real.exp (-(π i * t + π j * t)) := by
    rw [← Real.exp_add, neg_add]
  have hm_eq : m = k + (m - k) := (Nat.add_sub_of_le hk).symm
  have hpow_den : (π i * t + π j * t) ^ m =
      (π i + π j) ^ k * (π j + π i) ^ (m - k) * t ^ k * t ^ (m - k) := by
    rw [show π i * t + π j * t = (π i + π j) * t by ring, mul_pow]
    conv_lhs => rw [hm_eq, pow_add, pow_add, add_comm (π i) (π j)]
    ring
  have hpow_num : (π i * t) ^ k * (π j * t) ^ (m - k) =
      π i ^ k * π j ^ (m - k) * t ^ k * t ^ (m - k) := by
    rw [mul_pow, mul_pow]; ring
  have hk_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk_ne : (Nat.factorial (m - k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hpi_ne : π i + π j ≠ 0 := (add_pos hi hj).ne'
  have hpj_ne : π j + π i ≠ 0 := (add_pos hj hi).ne'
  have hexp_ne : Real.exp (-(π i * t + π j * t)) ≠ 0 := Real.exp_ne_zero _
  have htk_ne : t ^ k ≠ 0 := pow_ne_zero k ht.ne'
  have htmk_ne : t ^ (m - k) ≠ 0 := pow_ne_zero (m - k) ht.ne'
  have hpi_k_ne : (π i + π j) ^ k ≠ 0 := pow_ne_zero k hpi_ne
  have hpj_mk_ne : (π j + π i) ^ (m - k) ≠ 0 := pow_ne_zero (m - k) hpj_ne
  rw [div_pow, div_pow]
  calc
    Real.exp (-(π i * t)) * (π i * t) ^ k / (Nat.factorial k : ℝ) *
        (Real.exp (-(π j * t)) * (π j * t) ^ (m - k) / (Nat.factorial (m - k) : ℝ)) /
        (Real.exp (-(π i * t + π j * t)) * (π i * t + π j * t) ^ m / (Nat.factorial m : ℝ))
      = (Real.exp (-(π i * t)) * Real.exp (-(π j * t))) *
          ((π i * t) ^ k * (π j * t) ^ (m - k)) /
          ((Nat.factorial k : ℝ) * (Nat.factorial (m - k) : ℝ)) /
          (Real.exp (-(π i * t + π j * t)) * (π i * t + π j * t) ^ m /
            (Nat.factorial m : ℝ)) := by ring
    _ = Real.exp (-(π i * t + π j * t)) *
          (π i ^ k * π j ^ (m - k) * t ^ k * t ^ (m - k)) /
          ((Nat.factorial k : ℝ) * (Nat.factorial (m - k) : ℝ)) /
          (Real.exp (-(π i * t + π j * t)) *
            ((π i + π j) ^ k * (π j + π i) ^ (m - k) * t ^ k * t ^ (m - k)) /
            (Nat.factorial m : ℝ)) := by
        rw [hexp, hpow_num, hpow_den]
    _ = (Nat.factorial m : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (m - k) : ℝ)) *
          (π i ^ k / (π i + π j) ^ k * (π j ^ (m - k) / (π j + π i) ^ (m - k))) := by
        field_simp [hk_ne, hmk_ne, hm_ne, hpi_k_ne, hpj_mk_ne, hexp_ne, htk_ne, htmk_ne]
    _ = (Nat.choose m k : ℝ) * (π i ^ k / (π i + π j) ^ k) *
          (π j ^ (m - k) / (π j + π i) ^ (m - k)) := by
        rw [← hchoose]; field_simp [hk_ne, hmk_ne]

/-- **Stern (1990) shape-1 Gamma identity**: a Gamma law with shape `1` and rate `r` is the
exponential law `expMeasure r`. -/
theorem gammaMeasure_one_eq_expMeasure (r : ℝ) : gammaMeasure 1 r = expMeasure r := by
  rfl

private lemma expMeasure_lt_prob {A B : Ω → ℝ} {rA rB : ℝ} (hrA : 0 < rA) (hrB : 0 < rB)
    (hAB : IndepFun A B P) (hA : HasLaw A (expMeasure rA) P) (hB : HasLaw B (expMeasure rB) P) :
    P.real {ω | A ω < B ω} = rA / (rA + rB) := by
  let _ : IsProbabilityMeasure (expMeasure rA) := isProbabilityMeasure_expMeasure hrA
  let _ : IsProbabilityMeasure (expMeasure rB) := isProbabilityMeasure_expMeasure hrB
  let _ : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦ (A ω, B ω)) ((expMeasure rA).prod (expMeasure rB)) P :=
    hAB.hasLaw_prod hA hB
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  rw [show {ω | A ω < B ω} = {ω | (fun p : ℝ × ℝ ↦ p.1 < p.2) (A ω, B ω)} by rfl,
    hprod.measureReal_eq hmeas, Measure.real_def, Measure.prod_apply hmeas]
  have hslice : ∀ y : ℝ, (expMeasure rB) (Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 < p.2}) =
      (expMeasure rB) (Set.Ioi y) := fun _ ↦ rfl
  simp_rw [hslice]
  have hae : (fun y : ℝ ↦ (expMeasure rB) (Set.Ioi y)) =ᵐ[expMeasure rA]
      fun y : ℝ ↦ ENNReal.ofReal (Real.exp ((-rB) * y)) := by
    filter_upwards [ae_pos_expMeasure rA] with y hy
    rw [measure_Ioi_expMeasure hrB y, ite_eq_left_iff.mpr fun h ↦ absurd hy.le h, neg_mul]
  rw [lintegral_congr_ae hae]
  have hint : Integrable (fun y : ℝ ↦ Real.exp ((-rB) * y)) (expMeasure rA) :=
    (integrable_exp_mul_expMeasure_iff hrA).mpr (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  have hmgf : ∫ y : ℝ, Real.exp ((-rB) * y) ∂expMeasure rA = mgf id (expMeasure rA) (-rB) := rfl
  rw [hmgf, mgf_id_expMeasure hrA (by linarith)]
  have hden : rA + rB ≠ 0 := (add_pos hrA hrB).ne'
  field_simp [hden]
  ring

/-- **Poisson interarrival realization (§6.1 / Stern 1990)**: if `T_i` and `T_j` are independent
shape-1 Gamma (Exponential) interarrival times with Poisson rates `π i` and `π j` (means
`(π i)⁻¹` and `(π j)⁻¹`), then `i` scores before `j` with probability `btProb π i j`. -/
theorem gamma_one_rate_discriminal_btProb {T_i T_j : Ω → ℝ} {π : ι → ℝ} {i j : ι}
    (hi : 0 < π i) (hj : 0 < π j) (hXY : IndepFun T_i T_j P)
    (hTi : HasLaw T_i (gammaMeasure 1 (π i)) P)
    (hTj : HasLaw T_j (gammaMeasure 1 (π j)) P) :
    P.real {ω | T_i ω < T_j ω} = btProb π i j := by
  rw [gammaMeasure_one_eq_expMeasure] at hTi hTj
  rw [expMeasure_lt_prob hi hj hXY hTi hTj, btProb_def]

/-- **Stern (1990) shape-1 Gamma scale realization**: independent shape-1 Gamma scores with scale
parameters `π i` and `π j` (rates `(π i)⁻¹` and `(π j)⁻¹`) yield `btProb π i j`. -/
theorem gamma_one_scale_discriminal_btProb {X_i X_j : Ω → ℝ} {π : ι → ℝ} {i j : ι}
    (hi : 0 < π i) (hj : 0 < π j) (hXY : IndepFun X_i X_j P)
    (hXi : HasLaw X_i (gammaMeasure 1 (π i)⁻¹) P)
    (hXj : HasLaw X_j (gammaMeasure 1 (π j)⁻¹) P) :
    P.real {ω | X_j ω < X_i ω} = btProb π i j := by
  rw [gammaMeasure_one_eq_expMeasure] at hXi hXj
  rw [expMeasure_lt_prob (inv_pos.mpr hj) (inv_pos.mpr hi) hXY.symm hXj hXi, btProb_def]
  have hden : π i + π j ≠ 0 := (add_pos hi hj).ne'
  field_simp [hi.ne', hj.ne', hden]

end PoissonScoring

/-! ### §6.2 Sudden death and `r`-point difference contests -/

section SuddenDeath

/-- Probability `P[(i ≻ j)_n]` that team `i` wins a single sudden-death shoot-out in round `n`
(`0` for `n = 0`, and the binomial expansion of tie rounds plus `i` winning in round `n` for
`n ≥ 1`). -/
noncomputable def suddenDeathRoundProb (p_i p_j : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    p_i * (1 - p_j) * ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * (p_i * p_j) ^ k * ((1 - p_i) * (1 - p_j)) ^ (n - k)

/-- Definitional unfolding of `suddenDeathRoundProb`. -/
theorem suddenDeathRoundProb_def (p_i p_j : ℝ) :
    suddenDeathRoundProb p_i p_j = fun n ↦
      match n with
      | 0 => 0
      | m + 1 =>
        p_i * (1 - p_j) * ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) * (p_i * p_j) ^ k * ((1 - p_i) * (1 - p_j)) ^ (m - k) := by
  rfl

/-- At round `0`, `suddenDeathRoundProb` vanishes. -/
@[simp]
theorem suddenDeathRoundProb_zero (p_i p_j : ℝ) : suddenDeathRoundProb p_i p_j 0 = 0 := by
  rfl

/-- Binomial sum formula at round `m + 1` for `suddenDeathRoundProb`. -/
theorem suddenDeathRoundProb_succ (p_i p_j : ℝ) (m : ℕ) :
    suddenDeathRoundProb p_i p_j (m + 1) =
      p_i * (1 - p_j) * ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * (p_i * p_j) ^ k * ((1 - p_i) * (1 - p_j)) ^ (m - k) := by
  rfl

/-- Binomial simplification of the round-`(m + 1)` sudden-death probability into a geometric
power of the tie probability `p_i * p_j + (1 - p_i) * (1 - p_j)`. -/
theorem suddenDeathRoundProb_succ_eq (p_i p_j : ℝ) (m : ℕ) :
    suddenDeathRoundProb p_i p_j (m + 1) =
      p_i * (1 - p_j) * (p_i * p_j + (1 - p_i) * (1 - p_j)) ^ m := by
  rw [suddenDeathRoundProb_succ, add_pow]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Series convergence (`HasSum`) of the sudden-death round probabilities to the Bradley–Terry
probability with odds strengths `p_i / (1 - p_i)` and `p_j / (1 - p_j)`. -/
theorem hasSum_suddenDeathRoundProb {p_i p_j : ℝ}
    (hi : p_i ∈ Set.Ioo (0 : ℝ) 1) (hj : p_j ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ suddenDeathRoundProb p_i p_j (m + 1))
      (btProb (fun x : Fin 2 ↦ if x = 0 then p_i / (1 - p_i) else p_j / (1 - p_j)) 0 1) := by
  set r : ℝ := p_i * p_j + (1 - p_i) * (1 - p_j)
  have h1i : 0 < 1 - p_i := sub_pos.mpr hi.2
  have h1j : 0 < 1 - p_j := sub_pos.mpr hj.2
  have hr0 : 0 ≤ r := add_nonneg (mul_nonneg hi.1.le hj.1.le) (mul_nonneg h1i.le h1j.le)
  have h1r : 1 - r = p_i * (1 - p_j) + p_j * (1 - p_i) := by dsimp [r]; ring
  have hr1 : r < 1 := by
    have hpos : 0 < p_i * (1 - p_j) + p_j * (1 - p_i) :=
      add_pos (mul_pos hi.1 h1j) (mul_pos hj.1 h1i)
    linarith
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (p_i * (1 - p_j))
  have hsum : HasSum (fun m : ℕ ↦ suddenDeathRoundProb p_i p_j (m + 1))
      (p_i * (1 - p_j) * (1 - r)⁻¹) :=
    hgeom.congr_fun fun m ↦ suddenDeathRoundProb_succ_eq p_i p_j m
  have hden : p_i * (1 - p_j) + p_j * (1 - p_i) ≠ 0 :=
    (add_pos (mul_pos hi.1 h1j) (mul_pos hj.1 h1i)).ne'
  have hbt : p_i * (1 - p_j) * (1 - r)⁻¹ =
      btProb (fun x : Fin 2 ↦ if x = 0 then p_i / (1 - p_i) else p_j / (1 - p_j)) 0 1 := by
    rw [h1r, btProb_def]
    simp only [ite_true, one_ne_zero, ite_false]
    field_simp [h1i.ne', h1j.ne', hden]
  rwa [hbt] at hsum

/-- **Single sudden-death contest (§6.2)**: summing `suddenDeathRoundProb p_i p_j (m + 1)` gives
the Bradley–Terry quotient `(p_i / (1 - p_i)) / (p_i / (1 - p_i) + p_j / (1 - p_j))`. -/
theorem tsum_suddenDeathRoundProb {p_i p_j : ℝ}
    (hi : p_i ∈ Set.Ioo (0 : ℝ) 1) (hj : p_j ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' m : ℕ, suddenDeathRoundProb p_i p_j (m + 1) =
      (p_i / (1 - p_i)) / (p_i / (1 - p_i) + p_j / (1 - p_j)) := by
  simpa [btProb_def] using (hasSum_suddenDeathRoundProb hi hj).tsum_eq

/-- Sudden-death win probability expressed via `btProb` with odds strengths `p / (1 - p)`. -/
theorem tsum_suddenDeathRoundProb_eq_btProb {p_i p_j : ℝ}
    (hi : p_i ∈ Set.Ioo (0 : ℝ) 1) (hj : p_j ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' m : ℕ, suddenDeathRoundProb p_i p_j (m + 1) =
      btProb (fun x : Fin 2 ↦ if x = 0 then p_i / (1 - p_i) else p_j / (1 - p_j)) 0 1 :=
  (hasSum_suddenDeathRoundProb hi hj).tsum_eq

/-- Exact conditional-ratio invariance for `r`-difference sudden-death contests: the common
factor `(q_i * q_j) ^ k` cancels, leaving `q_i ^ r / (q_i ^ r + q_j ^ r)` independent of `k`. -/
theorem diffContestCondProb_eq {q_i q_j : ℝ} (hq_i : 0 < q_i) (hq_j : 0 < q_j) (r k : ℕ) :
    (q_i ^ (r + k) * q_j ^ k) / (q_i ^ (r + k) * q_j ^ k + q_i ^ k * q_j ^ (r + k)) =
      q_i ^ r / (q_i ^ r + q_j ^ r) := by
  have h1 : q_i ^ (r + k) * q_j ^ k = q_i ^ r * (q_i * q_j) ^ k := by
    rw [pow_add, mul_pow]; ring
  have h2 : q_i ^ k * q_j ^ (r + k) = q_j ^ r * (q_i * q_j) ^ k := by
    rw [pow_add, mul_pow]; ring
  rw [h1, h2, ← add_mul]
  have hpow_ne : (q_i * q_j) ^ k ≠ 0 := pow_ne_zero k (mul_pos hq_i hq_j).ne'
  exact mul_div_mul_right _ _ hpow_ne

/-- Conditioning-sum identity for `r`-difference contests: any probability weights `pA` summing
to `1` yield `q_i ^ r / (q_i ^ r + q_j ^ r)`. -/
theorem tsum_diffContestCondProb_eq {q_i q_j : ℝ} (hq_i : 0 < q_i) (hq_j : 0 < q_j) (r : ℕ)
    {pA : ℕ → ℝ} (hpA : HasSum pA 1) :
    ∑' k : ℕ, ((q_i ^ (r + k) * q_j ^ k) /
        (q_i ^ (r + k) * q_j ^ k + q_i ^ k * q_j ^ (r + k))) * pA k =
      q_i ^ r / (q_i ^ r + q_j ^ r) := by
  simp_rw [diffContestCondProb_eq hq_i hq_j r]
  rw [tsum_mul_left, hpA.tsum_eq, mul_one]

/-- Transition matrix on `Fin (2 * r + 1)` modeling the score-difference random walk of an
`r`-difference contest (`0` represents `-r` where `j` wins; `Fin.last (2 * r)` represents `+r`
where `i` wins; interior state `m` jumps to `m + 1` with probability `s_i` and to `m - 1` with
probability `s_j`). -/
noncomputable def diffContestMatrix (r : ℕ) (s_i s_j : ℝ) :
    Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ :=
  Matrix.of fun m k ↦
    if m.val = 0 ∨ m.val = 2 * r then (if k = m then 1 else 0)
    else if k.val = m.val + 1 then s_i
    else if k.val + 1 = m.val then s_j
    else 0

/-- Definitional unfolding of `diffContestMatrix`. -/
theorem diffContestMatrix_def (r : ℕ) (s_i s_j : ℝ) :
    diffContestMatrix r s_i s_j = Matrix.of fun m k ↦
      if m.val = 0 ∨ m.val = 2 * r then (if k = m then 1 else 0)
      else if k.val = m.val + 1 then s_i
      else if k.val + 1 = m.val then s_j
      else 0 := by
  rfl

/-- Entrywise evaluation of `diffContestMatrix`. -/
@[simp, grind =]
theorem diffContestMatrix_apply (r : ℕ) (s_i s_j : ℝ) (m k : Fin (2 * r + 1)) :
    diffContestMatrix r s_i s_j m k =
      if m.val = 0 ∨ m.val = 2 * r then (if k = m then 1 else 0)
      else if k.val = m.val + 1 then s_i
      else if k.val + 1 = m.val then s_j
      else 0 := by
  rfl

/-- `diffContestMatrix r s_i s_j` is row-stochastic whenever `0 ≤ s_i`, `0 ≤ s_j`, and
`s_i + s_j = 1`. -/
theorem isStochasticMatrix_diffContestMatrix (r : ℕ) {s_i s_j : ℝ}
    (hi : 0 ≤ s_i) (hj : 0 ≤ s_j) (hsum : s_i + s_j = 1) :
    IsStochasticMatrix (diffContestMatrix r s_i s_j) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun m k ↦ ?_, fun m ↦ ?_⟩
  · rw [diffContestMatrix_apply]
    split_ifs <;> linarith
  · by_cases hm : m.val = 0 ∨ m.val = 2 * r
    · simp only [diffContestMatrix_apply, hm, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    · push Not at hm
      have hm_lt : m.val < 2 * r := by omega
      have hm_pos : 0 < m.val := Nat.pos_of_ne_zero hm.1
      let mp : Fin (2 * r + 1) := ⟨m.val + 1, by omega⟩
      let mm : Fin (2 * r + 1) := ⟨m.val - 1, by omega⟩
      have hne : mp ≠ mm := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [mp, mm] at hv; omega
      have hval (k : Fin (2 * r + 1)) : diffContestMatrix r s_i s_j m k =
          (if k = mp then s_i else 0) + (if k = mm then s_j else 0) := by
        rw [diffContestMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr hm))]
        by_cases h1 : k = mp
        · subst h1
          have hv1 : mp.val = m.val + 1 := rfl
          simp [hv1, hne]
        · have hv1 : k.val ≠ m.val + 1 := fun hk ↦ h1 (Fin.ext hk)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv1]
          by_cases h2 : k = mm
          · subst h2
            have hv2 : mm.val + 1 = m.val := by dsimp [mm]; omega
            simp [hv2, hne.symm]
          · have hv2 : k.val + 1 ≠ m.val := fun hk ↦ h2 (Fin.ext (by dsimp [mm]; omega))
            simp [hv2, h1, h2]
      calc ∑ k : Fin (2 * r + 1), diffContestMatrix r s_i s_j m k
          = ∑ k : Fin (2 * r + 1), ((if k = mp then s_i else 0) + (if k = mm then s_j else 0)) :=
            Finset.sum_congr rfl fun k _ ↦ hval k
        _ = (∑ k : Fin (2 * r + 1), if k = mp then s_i else 0) +
              (∑ k : Fin (2 * r + 1), if k = mm then s_j else 0) :=
            Finset.sum_add_distrib
        _ = s_i + s_j := by simp
        _ = 1 := hsum

/-- Normalized geometric partial-sum harmonic vector on `Fin (2 * r + 1)` solving the discrete
Dirichlet boundary problem for `diffContestMatrix r (q_i / (q_i + q_j)) (q_j / (q_i + q_j))`. -/
noncomputable def diffContestHarmonic (r : ℕ) (q_i q_j : ℝ) (m : Fin (2 * r + 1)) : ℝ :=
  (∑ t ∈ Finset.range m.val, (q_j / q_i) ^ t) / (∑ t ∈ Finset.range (2 * r), (q_j / q_i) ^ t)

/-- Definitional unfolding of `diffContestHarmonic`. -/
theorem diffContestHarmonic_def (r : ℕ) (q_i q_j : ℝ) (m : Fin (2 * r + 1)) :
    diffContestHarmonic r q_i q_j m =
      (∑ t ∈ Finset.range m.val, (q_j / q_i) ^ t) /
        (∑ t ∈ Finset.range (2 * r), (q_j / q_i) ^ t) := by
  rfl

private lemma sum_range_pos_of_pos {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) :
    0 < ∑ t ∈ Finset.range n, ρ ^ t :=
  Finset.sum_pos (fun _ _ ↦ pow_pos hρ _) ⟨0, Finset.mem_range.mpr hn⟩

private lemma diffContestMatrix_pow_last_pos {r : ℕ} {s_i s_j : ℝ}
    (hi : 0 < s_i) (hj : 0 ≤ s_j) (hsum : s_i + s_j = 1) :
    ∀ k : ℕ, ∀ x : Fin (2 * r + 1), 0 < x.val → 2 * r - x.val = k →
      0 < (diffContestMatrix r s_i s_j ^ k) x (Fin.last (2 * r)) := by
  intro k
  induction k with
  | zero =>
    intro x _ hkx
    have hx_eq : x = Fin.last (2 * r) := Fin.ext (by simp [Fin.val_last]; omega)
    subst hx_eq
    simp
  | succ k ih =>
    intro x hx_pos hkx
    have hx_lt : x.val < 2 * r := by omega
    let xp : Fin (2 * r + 1) := ⟨x.val + 1, by omega⟩
    have hxp_pos : 0 < xp.val := by dsimp [xp]; omega
    have hxp_rem : 2 * r - xp.val = k := by dsimp [xp]; omega
    have hih := ih xp hxp_pos hxp_rem
    have hPxp : diffContestMatrix r s_i s_j x xp = s_i := by
      rw [diffContestMatrix_apply, ite_eq_right_iff.mpr (by omega)]
      simp [xp]
    have hP_nn : ∀ y, 0 ≤ diffContestMatrix r s_i s_j x y := fun y ↦ by
      rw [diffContestMatrix_apply]
      split_ifs <;> linarith
    have hPow_nn : ∀ y, 0 ≤ (diffContestMatrix r s_i s_j ^ k) y (Fin.last (2 * r)) := fun y ↦
      ((isStochasticMatrix_diffContestMatrix r hi.le hj hsum).pow k).nonneg y (Fin.last (2 * r))
    rw [pow_succ', Matrix.mul_apply]
    refine lt_of_lt_of_le (mul_pos (hPxp ▸ hi) hih) ?_
    exact Finset.single_le_sum (fun y _ ↦ mul_nonneg (hP_nn y) (hPow_nn y)) (Finset.mem_univ xp)

private lemma diffContestHarmonic_step {r : ℕ} {q_i q_j : ℝ}
    (hq_i : 0 < q_i) (hq_j : 0 < q_j) {m : Fin (2 * r + 1)}
    (hm0 : m.val ≠ 0) (hm2r : m.val ≠ 2 * r) :
    diffContestHarmonic r q_i q_j m =
      (q_i / (q_i + q_j)) * diffContestHarmonic r q_i q_j ⟨m.val + 1, by omega⟩ +
        (q_j / (q_i + q_j)) * diffContestHarmonic r q_i q_j ⟨m.val - 1, by omega⟩ := by
  set ρ : ℝ := q_j / q_i
  have hm_pos : 0 < m.val := Nat.pos_of_ne_zero hm0
  have hS1 : ∑ t ∈ Finset.range (m.val + 1), ρ ^ t =
      (∑ t ∈ Finset.range m.val, ρ ^ t) + ρ ^ m.val :=
    Finset.sum_range_succ (fun t ↦ ρ ^ t) m.val
  have hS0 : ∑ t ∈ Finset.range m.val, ρ ^ t =
      (∑ t ∈ Finset.range (m.val - 1), ρ ^ t) + ρ ^ (m.val - 1) := by
    conv_lhs => rw [show m.val = (m.val - 1) + 1 by omega, Finset.sum_range_succ]
  have hpow : q_i * ρ ^ m.val = q_j * ρ ^ (m.val - 1) := by
    rw [show m.val = (m.val - 1) + 1 by omega, pow_succ']
    dsimp [ρ]
    field_simp [hq_i.ne']
  have hmk1 : (⟨m.val + 1, by omega⟩ : Fin (2 * r + 1)).val = m.val + 1 := rfl
  have hmk2 : (⟨m.val - 1, by omega⟩ : Fin (2 * r + 1)).val = m.val - 1 := rfl
  rw [diffContestHarmonic_def, diffContestHarmonic_def, diffContestHarmonic_def,
    hmk1, hmk2, hS1, hS0]
  have hs_sum : q_i / (q_i + q_j) + q_j / (q_i + q_j) = 1 := by
    field_simp [(add_pos hq_i hq_j).ne']
  have hnum : (q_i / (q_i + q_j)) * (((∑ t ∈ Finset.range (m.val - 1), ρ ^ t) + ρ ^ (m.val - 1)) +
        ρ ^ m.val) + (q_j / (q_i + q_j)) * (∑ t ∈ Finset.range (m.val - 1), ρ ^ t) =
      (∑ t ∈ Finset.range (m.val - 1), ρ ^ t) + ρ ^ (m.val - 1) := by
    have hs_diff : (q_i / (q_i + q_j)) * ρ ^ m.val =
        (q_j / (q_i + q_j)) * ρ ^ (m.val - 1) := by
      calc (q_i / (q_i + q_j)) * ρ ^ m.val
          = (q_i * ρ ^ m.val) / (q_i + q_j) := by ring
        _ = (q_j * ρ ^ (m.val - 1)) / (q_i + q_j) := by rw [hpow]
        _ = (q_j / (q_i + q_j)) * ρ ^ (m.val - 1) := by ring
    calc _ = (q_i / (q_i + q_j) + q_j / (q_i + q_j)) *
            ((∑ t ∈ Finset.range (m.val - 1), ρ ^ t) + ρ ^ (m.val - 1)) +
          ((q_i / (q_i + q_j)) * ρ ^ m.val - (q_j / (q_i + q_j)) * ρ ^ (m.val - 1)) := by ring
      _ = _ := by rw [hs_sum, one_mul, hs_diff, sub_self, add_zero]
  calc
    ((∑ t ∈ Finset.range (m.val - 1), ρ ^ t) + ρ ^ (m.val - 1)) /
        (∑ t ∈ Finset.range (2 * r), ρ ^ t) =
      ((q_i / (q_i + q_j)) *
          (((∑ t ∈ Finset.range (m.val - 1), ρ ^ t) + ρ ^ (m.val - 1)) + ρ ^ m.val) +
        (q_j / (q_i + q_j)) * (∑ t ∈ Finset.range (m.val - 1), ρ ^ t)) /
          (∑ t ∈ Finset.range (2 * r), ρ ^ t) := by rw [hnum]
    _ = _ := by ring

/-- **Explicit absorbing Markov chain realization of the `r`-difference contest (§6.2)**:
starting from score difference `0` (state `r` in `Fin (2 * r + 1)`), the exact probability of
hitting `+r` (`Fin.last (2 * r)`) before `-r` (`0`) equals `q_i ^ r / (q_i ^ r + q_j ^ r)`. -/
theorem diffContest_hitBeforeProb_mid {r : ℕ} (hr : 1 ≤ r) {q_i q_j : ℝ}
    (hq_i : 0 < q_i) (hq_j : 0 < q_j)
    (hP : IsStochasticMatrix (diffContestMatrix r (q_i / (q_i + q_j)) (q_j / (q_i + q_j)))) :
    (Matrix.rowStochastic.toKernel hP.toRowStochastic).hitBeforeProb
      {Fin.last (2 * r)} {0} ⟨r, by omega⟩ = q_i ^ r / (q_i ^ r + q_j ^ r) := by
  let P := diffContestMatrix r (q_i / (q_i + q_j)) (q_j / (q_i + q_j))
  let κ : Kernel (Fin (2 * r + 1)) (Fin (2 * r + 1)) :=
    Matrix.rowStochastic.toKernel hP.toRowStochastic
  let B : Set (Fin (2 * r + 1)) := {Fin.last (2 * r)}
  let C : Set (Fin (2 * r + 1)) := {0}
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  have hBC : Disjoint B C := by
    rw [Set.disjoint_iff]
    intro x ⟨hxB, hxC⟩
    have h1 : x = Fin.last (2 * r) := hxB
    have h2 : x = 0 := hxC
    have hv := congrArg Fin.val (h1.symm.trans h2)
    simp at hv
    omega
  have hs_i : 0 < q_i / (q_i + q_j) := div_pos hq_i (add_pos hq_i hq_j)
  have hs_j : 0 < q_j / (q_i + q_j) := div_pos hq_j (add_pos hq_i hq_j)
  have hs_sum : q_i / (q_i + q_j) + q_j / (q_i + q_j) = 1 := by
    field_simp [(add_pos hq_i hq_j).ne']
  have hreach : ∀ x : Fin (2 * r + 1), ∃ n : ℕ, 0 < (κ ^ n) x (B ∪ C) := by
    intro x
    by_cases hx0 : x.val = 0
    · refine ⟨0, ?_⟩
      have hxC : x ∈ C := Fin.ext hx0
      rw [pow_zero]
      change 0 < Measure.dirac x (B ∪ C)
      rw [Measure.dirac_apply' _ (hB.union hC), Set.indicator_of_mem (Or.inr hxC)]
      exact zero_lt_one
    · refine ⟨2 * r - x.val, ?_⟩
      have hpos : 0 < (P ^ (2 * r - x.val)) x (Fin.last (2 * r)) :=
        diffContestMatrix_pow_last_pos hs_i hs_j.le hs_sum (2 * r - x.val) x
          (Nat.pos_of_ne_zero hx0) rfl
      have hsub : ({Fin.last (2 * r)} : Set (Fin (2 * r + 1))) ⊆ B ∪ C := Set.subset_union_left
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
        SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
        hP.coe_toRowStochastic_pow_apply]
      exact hpos
  obtain ⟨m, hm_pos, hm_lt⟩ := κ.exists_maxHittingTail_lt_one_of_finite (hB.union hC) hreach
  have hmean_lt : (⨆ x : Fin (2 * r + 1), κ.meanSetHittingTime (B ∪ C) x) < ⊤ :=
    κ.iSup_meanSetHittingTime_lt_top_of_maxHittingTail_lt_one (hB.union hC) hm_pos hm_lt
  have hhit : ∀ x : Fin (2 * r + 1), markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun k ω ↦ ω k) (B ∪ C) 0 ω ≠ ⊤} = 1 := fun x ↦
    κ.hittingAfter_ne_top_of_meanSetHittingTime_ne_top (hB.union hC)
      ((le_iSup (κ.meanSetHittingTime (B ∪ C)) x).trans_lt hmean_lt).ne
  set u := diffContestHarmonic r q_i q_j
  have hρ : 0 < q_j / q_i := div_pos hq_j hq_i
  have hden_pos : 0 < ∑ t ∈ Finset.range (2 * r), (q_j / q_i) ^ t :=
    sum_range_pos_of_pos hρ (by omega)
  have hu_B : ∀ x ∈ B, u x = 1 := fun x hx ↦ by
    have hx' : x = Fin.last (2 * r) := hx
    subst hx'
    dsimp [u, diffContestHarmonic]
    simp [div_self hden_pos.ne']
  have hu_C : ∀ x ∈ C, u x = 0 := fun x hx ↦ by
    have hx' : x = 0 := hx
    subst hx'
    dsimp [u, diffContestHarmonic]
    simp
  have hu_harm : ∀ x ∉ B ∪ C, u x = ∫ y, u y ∂(κ x) := fun x hx ↦ by
    have hxB : x ≠ Fin.last (2 * r) := fun h ↦ hx (Or.inl h)
    have hxC : x ≠ 0 := fun h ↦ hx (Or.inr h)
    have hx0 : x.val ≠ 0 := fun h ↦ hxC (Fin.ext h)
    have hx2r : x.val ≠ 2 * r := fun h ↦ hxB (Fin.ext h)
    rw [integral_fintype Integrable.of_finite]
    have hterm (y : Fin (2 * r + 1)) : (κ x).real {y} • u y = P x y * u y := by
      rw [smul_eq_mul, Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton,
        ENNReal.coe_toReal, hP.coe_toRowStochastic_apply]
    simp_rw [hterm]
    let xp : Fin (2 * r + 1) := ⟨x.val + 1, by omega⟩
    let xm : Fin (2 * r + 1) := ⟨x.val - 1, by omega⟩
    have hne : xp ≠ xm := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [xp, xm] at hv; omega
    have hPx : ∀ y, P x y * u y =
        (if y = xp then (q_i / (q_i + q_j)) * u xp else 0) +
          (if y = xm then (q_j / (q_i + q_j)) * u xm else 0) := fun y ↦ by
      dsimp [P]
      rw [diffContestMatrix_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hx0, hx2r⟩))]
      by_cases h1 : y = xp
      · subst h1
        have hv1 : xp.val = x.val + 1 := rfl
        simp [hv1, hne]
      · have hv1 : y.val ≠ x.val + 1 := fun hy ↦ h1 (Fin.ext hy)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv1]
        by_cases h2 : y = xm
        · subst h2
          have hv2 : xm.val + 1 = x.val := by dsimp [xm]; omega
          simp [hv2, hne.symm]
        · have hv2 : y.val + 1 ≠ x.val := fun hy ↦ h2 (Fin.ext (by dsimp [xm]; omega))
          simp [hv2, h1, h2]
    calc u x
        = (q_i / (q_i + q_j)) * u xp + (q_j / (q_i + q_j)) * u xm :=
          diffContestHarmonic_step hq_i hq_j hx0 hx2r
      _ = (∑ y : Fin (2 * r + 1), if y = xp then (q_i / (q_i + q_j)) * u xp else 0) +
            (∑ y : Fin (2 * r + 1), if y = xm then (q_j / (q_i + q_j)) * u xm else 0) := by simp
      _ = ∑ y : Fin (2 * r + 1),
            ((if y = xp then (q_i / (q_i + q_j)) * u xp else 0) +
              (if y = xm then (q_j / (q_i + q_j)) * u xm else 0)) :=
          Finset.sum_add_distrib.symm
      _ = ∑ y : Fin (2 * r + 1), P x y * u y :=
          Finset.sum_congr rfl fun y _ ↦ (hPx y).symm
  obtain ⟨x_max, hx_max⟩ := Finite.exists_max (fun x ↦ |u x|)
  have hu_eq := κ.eq_hitBeforeProb_of_bounded hB hC hBC hhit Measurable.of_discrete
    ⟨|u x_max|, fun x ↦ hx_max x⟩ hu_B hu_C hu_harm ⟨r, by omega⟩
  rw [← hu_eq]
  dsimp [u, diffContestHarmonic]
  have hSr_pos : 0 < ∑ t ∈ Finset.range r, (q_j / q_i) ^ t := sum_range_pos_of_pos hρ hr
  have hS2r : ∑ t ∈ Finset.range (2 * r), (q_j / q_i) ^ t =
      (1 + (q_j / q_i) ^ r) * ∑ t ∈ Finset.range r, (q_j / q_i) ^ t := by
    rw [show 2 * r = r + r by omega, Finset.sum_range_add]
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    ring
  rw [hS2r, mul_comm (1 + (q_j / q_i) ^ r), div_mul_eq_div_div, div_self hSr_pos.ne', one_div]
  have hqi_ne : q_i ^ r ≠ 0 := pow_ne_zero r hq_i.ne'
  have hsum_ne : q_i ^ r + q_j ^ r ≠ 0 := (add_pos (pow_pos hq_i r) (pow_pos hq_j r)).ne'
  rw [div_pow]
  field_simp [hqi_ne, hsum_ne]

/-- Absorbing Markov-chain hit-before probability for the `r`-difference contest expressed as
`btProb` with strength parameters `q_i ^ r` and `q_j ^ r`. -/
theorem diffContest_hitBeforeProb_mid_eq_btProb {r : ℕ} (hr : 1 ≤ r) {q_i q_j : ℝ}
    (hq_i : 0 < q_i) (hq_j : 0 < q_j)
    (hP : IsStochasticMatrix (diffContestMatrix r (q_i / (q_i + q_j)) (q_j / (q_i + q_j)))) :
    (Matrix.rowStochastic.toKernel hP.toRowStochastic).hitBeforeProb
      {Fin.last (2 * r)} {0} ⟨r, by omega⟩ =
      btProb (fun x : Fin 2 ↦ if x = 0 then q_i ^ r else q_j ^ r) 0 1 := by
  simpa [btProb_def] using diffContest_hitBeforeProb_mid hr hq_i hq_j hP

end SuddenDeath

/-! ### §6.3 Accumulated win ratio -/

section AccumulatedWinRatio

/-- Probability `P[(i ≻ j)_n]` that team `i` wins the `n`-th match under the accumulated-win
ratio model (`0` at `n = 0`, `π_i / (π_i + π_j)` at `n = 1`, and the Markov recurrence at
`k + 1` for `k ≥ 1`). -/
noncomputable def accWinProb (π_i π_j : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => π_i / (π_i + π_j)
  | k + 2 =>
    ((π_i + 1) / (π_i + 1 + π_j)) * accWinProb π_i π_j (k + 1) +
      (π_i / (π_i + 1 + π_j)) * (1 - accWinProb π_i π_j (k + 1))

/-- Definitional unfolding of `accWinProb`. -/
theorem accWinProb_def (π_i π_j : ℝ) :
    accWinProb π_i π_j = fun n ↦
      match n with
      | 0 => 0
      | 1 => π_i / (π_i + π_j)
      | k + 2 =>
        ((π_i + 1) / (π_i + 1 + π_j)) * accWinProb π_i π_j (k + 1) +
          (π_i / (π_i + 1 + π_j)) * (1 - accWinProb π_i π_j (k + 1)) := by
  ext n
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => rfl

/-- At `n = 0`, `accWinProb` vanishes. -/
@[simp]
theorem accWinProb_zero (π_i π_j : ℝ) : accWinProb π_i π_j 0 = 0 := by
  rfl

/-- Base case `n = 1`: `accWinProb π_i π_j 1 = π_i / (π_i + π_j)`. -/
@[simp]
theorem accWinProb_one (π_i π_j : ℝ) : accWinProb π_i π_j 1 = π_i / (π_i + π_j) := by
  rfl

/-- Inductive recurrence for `accWinProb` at `k + 1` when `1 ≤ k`. -/
theorem accWinProb_succ (π_i π_j : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    accWinProb π_i π_j (k + 1) =
      ((π_i + 1) / (π_i + 1 + π_j)) * accWinProb π_i π_j k +
        (π_i / (π_i + 1 + π_j)) * (1 - accWinProb π_i π_j k) := by
  rcases k with _ | m
  · omega
  · rfl

/-- **Accumulated win ratio (§6.3)**: by induction on `n ≥ 1`, `accWinProb π_i π_j n` equals
`π_i / (π_i + π_j)` for all `n ≥ 1` whenever `0 < π_i` and `0 < π_j`. -/
theorem accWinProb_eq_div {π_i π_j : ℝ} (hi : 0 < π_i) (hj : 0 < π_j)
    {n : ℕ} (hn : 1 ≤ n) :
    accWinProb π_i π_j n = π_i / (π_i + π_j) := by
  rcases n with _ | m
  · omega
  · induction m with
    | zero => rfl
    | succ k ih =>
      rw [accWinProb_succ π_i π_j (Nat.succ_pos k), ih (Nat.succ_pos k)]
      have h1 : π_i + π_j ≠ 0 := (add_pos hi hj).ne'
      have h2 : π_i + 1 + π_j ≠ 0 := by positivity
      field_simp [h1, h2]
      ring

/-- **Accumulated win ratio equals `btProb` (§6.3)**: for all `n ≥ 1`,
`accWinProb (π i) (π j) n = btProb π i j`. -/
theorem accWinProb_eq_btProb {ι : Type*} (π : ι → ℝ) {i j : ι} (hi : 0 < π i) (hj : 0 < π j)
    {n : ℕ} (hn : 1 ≤ n) :
    accWinProb (π i) (π j) n = btProb π i j :=
  (accWinProb_eq_div hi hj hn).trans (btProb_def π i j).symm

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- Two-state Markov transition matrix on `Fin 2` (`0` = `i` won previous match, `1` = `j` won
previous match) for the accumulated-win-ratio recurrence. -/
noncomputable def accWinTransition (π_i π_j : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    if a = 0 then (if b = 0 then (π_i + 1) / (π_i + 1 + π_j) else π_j / (π_i + 1 + π_j))
    else (if b = 0 then π_i / (π_i + 1 + π_j) else (π_j + 1) / (π_i + 1 + π_j))

/-- Definitional unfolding of `accWinTransition`. -/
theorem accWinTransition_def (π_i π_j : ℝ) :
    accWinTransition π_i π_j =
      Matrix.of fun a b ↦
        if a = 0 then (if b = 0 then (π_i + 1) / (π_i + 1 + π_j) else π_j / (π_i + 1 + π_j))
        else (if b = 0 then π_i / (π_i + 1 + π_j) else (π_j + 1) / (π_i + 1 + π_j)) := by
  rfl

/-- Entrywise evaluation of `accWinTransition`. -/
@[simp, grind =]
theorem accWinTransition_apply (π_i π_j : ℝ) (a b : Fin 2) :
    accWinTransition π_i π_j a b =
      if a = 0 then (if b = 0 then (π_i + 1) / (π_i + 1 + π_j) else π_j / (π_i + 1 + π_j))
      else (if b = 0 then π_i / (π_i + 1 + π_j) else (π_j + 1) / (π_i + 1 + π_j)) := by
  rfl

/-- `accWinTransition π_i π_j` is row-stochastic for nonnegative strengths `π_i, π_j`. -/
theorem isStochasticMatrix_accWinTransition {π_i π_j : ℝ} (hi : 0 ≤ π_i) (hj : 0 ≤ π_j) :
    IsStochasticMatrix (accWinTransition π_i π_j) := by
  rw [isStochasticMatrix_iff]
  have hden : π_i + 1 + π_j ≠ 0 := by linarith
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · rcases fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      simp only [Fin.isValue, accWinTransition_apply, one_ne_zero, ↓reduceIte] <;>
      positivity
  · rcases fin2_eq_zero_or_one a with rfl | rfl
    · simp only [Fin.sum_univ_two, Fin.isValue, accWinTransition_apply, one_ne_zero, ↓reduceIte]
      field_simp [hden]
    · simp only [Fin.sum_univ_two, Fin.isValue, accWinTransition_apply, one_ne_zero, ↓reduceIte]
      field_simp [hden]; ring

/-- `(π_i / (π_i + π_j), π_j / (π_i + π_j))` is a stationary distribution for
`accWinTransition π_i π_j`. -/
theorem isStationaryMeasure_accWinTransition {π_i π_j : ℝ} (hi : 0 ≤ π_i) (hj : 0 ≤ π_j) :
    IsStationaryMeasure (accWinTransition π_i π_j)
      (fun a : Fin 2 ↦ if a = 0 then π_i / (π_i + π_j) else π_j / (π_i + π_j)) := by
  rw [isStationaryMeasure_iff]
  have hden : π_i + 1 + π_j ≠ 0 := by linarith
  ext b
  rcases fin2_eq_zero_or_one b with rfl | rfl
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, accWinTransition_apply,
      one_ne_zero, ↓reduceIte]
    by_cases hs : π_i + π_j = 0
    · have h0 : π_i = 0 := by linarith
      simp [h0]
    · field_simp [hs, hden]
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, accWinTransition_apply,
      one_ne_zero, ↓reduceIte]
    by_cases hs : π_i + π_j = 0
    · have h0 : π_j = 0 := by linarith
      simp [h0]
    · field_simp [hs, hden]; ring

/-- For strictly positive strengths `0 < π_i` and `0 < π_j`, `accWinTransition π_i π_j` is
unichain (every entry is positive in one step), so `(π_i / (π_i + π_j), π_j / (π_i + π_j))` is
its unique stationary probability distribution. -/
theorem isUnichain_accWinTransition {π_i π_j : ℝ} (hi : 0 < π_i) (hj : 0 < π_j) :
    (accWinTransition π_i π_j).IsUnichain := by
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos (isStochasticMatrix_accWinTransition hi.le hj.le)]
  refine ⟨0, fun x ↦ ⟨1, ?_⟩⟩
  rw [pow_one]
  rcases fin2_eq_zero_or_one x with rfl | rfl <;>
    simp only [Fin.isValue, accWinTransition_apply, one_ne_zero, ↓reduceIte] <;>
    positivity

end AccumulatedWinRatio

/-! ### §6.4 Continuous time state transition ("Bradley–Terry process") -/

section ContinuousTimeProcess

/-- Generator (intensity) matrix `Q` of the continuous-time Bradley–Terry process on `Fin 2`
(`0` = "`i` winning", `1` = "`j` winning"): rate `π_j` from `0` to `1`, and rate `π_i` from
`1` to `0`. -/
def btProcessGenerator (π_i π_j : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    if a = 0 then (if b = 0 then -π_j else π_j)
    else (if b = 0 then π_i else -π_i)

/-- Definitional unfolding of `btProcessGenerator`. -/
theorem btProcessGenerator_def (π_i π_j : ℝ) :
    btProcessGenerator π_i π_j = Matrix.of fun a b ↦
      if a = 0 then (if b = 0 then -π_j else π_j)
      else (if b = 0 then π_i else -π_i) := by
  rfl

/-- Entrywise evaluation of `btProcessGenerator`. -/
@[simp, grind =]
theorem btProcessGenerator_apply (π_i π_j : ℝ) (a b : Fin 2) :
    btProcessGenerator π_i π_j a b =
      if a = 0 then (if b = 0 then -π_j else π_j)
      else (if b = 0 then π_i else -π_i) := by
  rfl

/-- For nonnegative rates `0 ≤ π_i` and `0 ≤ π_j`, `btProcessGenerator π_i π_j` is a valid
`Matrix.IsMarkovGenerator`. -/
theorem isMarkovGenerator_btProcessGenerator {π_i π_j : ℝ} (hi : 0 ≤ π_i) (hj : 0 ≤ π_j) :
    (btProcessGenerator π_i π_j).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · rcases fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      simp_all
  · rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp [Fin.sum_univ_two]

/-- Equilibrium distribution `(π_i / (π_i + π_j), π_j / (π_i + π_j))` of the Bradley–Terry
process on `Fin 2`. -/
noncomputable def btProcessStationary (π_i π_j : ℝ) (a : Fin 2) : ℝ :=
  if a = 0 then π_i / (π_i + π_j) else π_j / (π_i + π_j)

/-- Definitional unfolding of `btProcessStationary`. -/
theorem btProcessStationary_def (π_i π_j : ℝ) :
    btProcessStationary π_i π_j = fun a : Fin 2 ↦
      if a = 0 then π_i / (π_i + π_j) else π_j / (π_i + π_j) := by
  rfl

/-- Coordinatewise evaluation of `btProcessStationary`. -/
@[simp, grind =]
theorem btProcessStationary_apply (π_i π_j : ℝ) (a : Fin 2) :
    btProcessStationary π_i π_j a =
      if a = 0 then π_i / (π_i + π_j) else π_j / (π_i + π_j) := by
  rfl

/-- `btProcessStationary π_i π_j` is a probability distribution whenever `0 ≤ π_i`, `0 ≤ π_j`,
and `0 < π_i + π_j`. -/
theorem isProbDist_btProcessStationary {π_i π_j : ℝ} (hi : 0 ≤ π_i) (hj : 0 ≤ π_j)
    (hs : 0 < π_i + π_j) :
    IsProbDist (btProcessStationary π_i π_j) := by
  rw [isProbDist_iff]
  refine ⟨fun a ↦ ?_, ?_⟩
  · rcases fin2_eq_zero_or_one a with rfl | rfl
    · simpa [btProcessStationary_apply] using div_nonneg hi hs.le
    · simpa [btProcessStationary_apply] using div_nonneg hj hs.le
  · simp only [Fin.sum_univ_two, btProcessStationary_apply, ite_true, one_ne_zero, ite_false]
    field_simp [hs.ne']

/-- Coordinate `0` (`"i winning"`) of `btProcessStationary` equals `btProb π i j`. -/
theorem btProcessStationary_zero_eq_btProb {ι : Type*} (π : ι → ℝ) (i j : ι) :
    btProcessStationary (π i) (π j) 0 = btProb π i j := by
  simp [btProcessStationary_apply, btProb_def]

/-- Equilibrium equation `p Q = 0` for `btProcessStationary π_i π_j` and
`btProcessGenerator π_i π_j`. -/
theorem vecMul_btProcessGenerator_eq_zero (π_i π_j : ℝ) :
    btProcessStationary π_i π_j ᵥ* btProcessGenerator π_i π_j = 0 := by
  ext a
  rcases fin2_eq_zero_or_one a with rfl | rfl <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, btProcessStationary_apply,
      btProcessGenerator_apply] <;>
    ring

/-- Uniqueness of the equilibrium probability distribution for `btProcessGenerator π_i π_j` when
`π_i + π_j ≠ 0`. -/
theorem eq_btProcessStationary_of_vecMul_eq_zero {π_i π_j : ℝ} (hs : π_i + π_j ≠ 0)
    {p : Fin 2 → ℝ} (hp_sum : ∑ a : Fin 2, p a = 1)
    (hp_stat : p ᵥ* btProcessGenerator π_i π_j = 0) :
    p = btProcessStationary π_i π_j := by
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp_sum
  have h0 : p 0 * (-π_j) + p 1 * π_i = 0 := by
    have hz := congrFun hp_stat 0
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, btProcessGenerator_apply] using hz
  have hmul : p 0 * (π_i + π_j) = π_i := by
    linear_combination -h0 + π_i * hsum
  have hp0 : p 0 = π_i / (π_i + π_j) := (eq_div_iff hs).mpr hmul
  have hp1 : p 1 = π_j / (π_i + π_j) := by
    rw [show p 1 = 1 - p 0 by linarith, hp0]
    field_simp [hs]
    ring
  ext a
  rcases fin2_eq_zero_or_one a with rfl | rfl
  · simpa [btProcessStationary_apply] using hp0
  · simpa [btProcessStationary_apply] using hp1

/-- Specialization of equilibrium uniqueness to `IsProbDist p` when `0 < π_i` and `0 < π_j`. -/
theorem eq_btProcessStationary_of_isProbDist {π_i π_j : ℝ} (hi : 0 < π_i) (hj : 0 < π_j)
    {p : Fin 2 → ℝ} (hp : IsProbDist p) (hp_stat : p ᵥ* btProcessGenerator π_i π_j = 0) :
    p = btProcessStationary π_i π_j :=
  eq_btProcessStationary_of_vecMul_eq_zero (add_pos hi hj).ne' hp.sum_eq_one hp_stat

/-- Spectral square identity `Q ^ 2 = -(π_i + π_j) • Q` for the Bradley–Terry generator. -/
theorem btProcessGenerator_sq (π_i π_j : ℝ) :
    btProcessGenerator π_i π_j ^ 2 = (-(π_i + π_j)) • btProcessGenerator π_i π_j := by
  ext a b
  rw [sq, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_one b with rfl | rfl <;>
    simp only [Fin.isValue, btProcessGenerator_apply, one_ne_zero, ↓reduceIte] <;>
    ring

/-- Rank-one equilibrium limit matrix `Pmat` whose rows equal `btProcessStationary π_i π_j`. -/
noncomputable def btProcessStationaryMatrix (π_i π_j : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ b ↦ btProcessStationary π_i π_j b

/-- Definitional unfolding of `btProcessStationaryMatrix`. -/
theorem btProcessStationaryMatrix_def (π_i π_j : ℝ) :
    btProcessStationaryMatrix π_i π_j = Matrix.of fun _ b ↦ btProcessStationary π_i π_j b := by
  rfl

/-- Entrywise evaluation of `btProcessStationaryMatrix`. -/
@[simp, grind =]
theorem btProcessStationaryMatrix_apply (π_i π_j : ℝ) (a b : Fin 2) :
    btProcessStationaryMatrix π_i π_j a b = btProcessStationary π_i π_j b := by
  rfl

private lemma btProcessStationaryMatrix_mul_self {π_i π_j : ℝ} (hs : π_i + π_j ≠ 0) :
    btProcessStationaryMatrix π_i π_j * btProcessStationaryMatrix π_i π_j =
      btProcessStationaryMatrix π_i π_j := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one b with rfl | rfl <;>
    simp only [Fin.isValue, btProcessStationaryMatrix_apply, btProcessStationary_apply,
      one_ne_zero, ↓reduceIte] <;>
    field_simp [hs]

private lemma btProcessGenerator_eq_smul_one_sub {π_i π_j : ℝ} (hs : π_i + π_j ≠ 0) :
    btProcessGenerator π_i π_j = (-(π_i + π_j)) • (1 - btProcessStationaryMatrix π_i π_j) := by
  ext a b
  rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.one_apply]
  rcases fin2_eq_zero_or_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_one b with rfl | rfl <;>
    simp only [Fin.isValue, btProcessGenerator_apply, btProcessStationaryMatrix_apply,
      btProcessStationary_apply, one_ne_zero, zero_ne_one, ↓reduceIte] <;>
    (field_simp [hs]; ring)

open scoped Matrix.Norms.Operator in
/-- **Exact transition matrix exponential (§6.4)**: when `π_i + π_j ≠ 0`,
`NormedSpace.exp (t • Q) = Pmat + exp (-(π_i + π_j) * t) • (1 - Pmat)`. -/
theorem exp_smul_btProcessGenerator {π_i π_j : ℝ} (hs : π_i + π_j ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • btProcessGenerator π_i π_j) =
      btProcessStationaryMatrix π_i π_j +
        Real.exp (-((π_i + π_j) * t)) • (1 - btProcessStationaryMatrix π_i π_j) := by
  set Pmat := btProcessStationaryMatrix π_i π_j
  set E : Matrix (Fin 2) (Fin 2) ℝ := 1 - Pmat
  have hP2 : Pmat * Pmat = Pmat := btProcessStationaryMatrix_mul_self hs
  have hE2 : E * E = E := by
    change (1 - Pmat) * (1 - Pmat) = 1 - Pmat
    calc (1 - Pmat) * (1 - Pmat)
      _ = 1 - Pmat - Pmat + Pmat * Pmat := by noncomm_ring
      _ = 1 - Pmat := by rw [hP2]; abel
  have hE_pow : ∀ n : ℕ, E ^ (n + 1) = E := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hE2]
  have hQ : btProcessGenerator π_i π_j = (-(π_i + π_j)) • E :=
    btProcessGenerator_eq_smul_one_sub hs
  set a : ℝ := -((π_i + π_j) * t)
  have htQ : t • btProcessGenerator π_i π_j = a • E := by
    rw [hQ, smul_smul]; congr 1; ring
  rw [htQ]
  have hexp_series :
      HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (a • E) ^ n) (NormedSpace.exp (a • E)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (a • E)
  have hscalar : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * a ^ n) • E) (Real.exp a • E) := by
    have hs_real := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).smul_const E
    rw [← Real.exp_eq_exp_ℝ] at hs_real
    refine hs_real.congr_fun fun n ↦ ?_
    simp only [smul_eq_mul]
  have hzero : HasSum (fun n : ℕ ↦ if n = 0 then Pmat else 0) Pmat := hasSum_ite_eq 0 Pmat
  have hcomb : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (a • E) ^ n)
      (Pmat + Real.exp a • E) := by
    refine (hzero.add hscalar).congr_fun fun n ↦ ?_
    cases n with
    | zero =>
      simp only [ite_true, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
        one_smul, E]
      abel
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, zero_add, smul_pow, hE_pow k, smul_smul]
  exact hexp_series.unique hcomb

/-- Forward evolution under `btProcessGenerator π_i π_j` preserves probability distributions for
nonnegative rates `π_i, π_j` and times `t ≥ 0`. -/
theorem isProbDist_vecMul_exp_smul_btProcessGenerator {π_i π_j : ℝ} (hi : 0 ≤ π_i)
    (hj : 0 ≤ π_j) {t : ℝ} (ht : 0 ≤ t) {μ : Fin 2 → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (μ ᵥ* NormedSpace.exp (t • btProcessGenerator π_i π_j)) :=
  Matrix.isProbDist_vecMul_exp_smul (isMarkovGenerator_btProcessGenerator hi hj) ht hμ

/-- **Continuous-time convergence of the Bradley–Terry process transition matrix (§6.4)**: when
`0 < π_i + π_j`, `exp (t • Q) → Pmat` as `t → ∞`. -/
theorem tendsto_exp_smul_btProcessGenerator_matrix {π_i π_j : ℝ} (hs : 0 < π_i + π_j) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • btProcessGenerator π_i π_j))
      atTop (𝓝 (btProcessStationaryMatrix π_i π_j)) := by
  have hcongr : (fun t : ℝ ↦ NormedSpace.exp (t • btProcessGenerator π_i π_j)) =
      fun t : ℝ ↦ btProcessStationaryMatrix π_i π_j +
        Real.exp (-((π_i + π_j) * t)) • (1 - btProcessStationaryMatrix π_i π_j) :=
    funext (exp_smul_btProcessGenerator hs.ne')
  rw [hcongr]
  have hneg : Tendsto (fun t : ℝ ↦ -((π_i + π_j) * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hs tendsto_id)
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-((π_i + π_j) * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hsmul :
      Tendsto (fun t : ℝ ↦ Real.exp (-((π_i + π_j) * t)) •
          (1 - btProcessStationaryMatrix π_i π_j)) atTop (𝓝 0) := by
    simpa using hexp0.smul_const (1 - btProcessStationaryMatrix π_i π_j)
  simpa using (tendsto_const_nhds (x := btProcessStationaryMatrix π_i π_j)).add hsmul

/-- From any initial state `s : Fin 2`, the probability of being in state `0` (`"i winning"`)
at time `t` converges to `π_i / (π_i + π_j)` as `t → ∞`. -/
theorem tendsto_exp_smul_btProcessGenerator_apply_zero {π_i π_j : ℝ} (hs : 0 < π_i + π_j)
    (s : Fin 2) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • btProcessGenerator π_i π_j) s 0)
      atTop (𝓝 (π_i / (π_i + π_j))) := by
  have hc0 : Continuous (fun r : Fin 2 → ℝ ↦ r 0) := continuous_apply (0 : Fin 2)
  have hcs : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A s) := continuous_apply s
  have ht := (hc0.comp hcs).continuousAt.tendsto.comp
    (tendsto_exp_smul_btProcessGenerator_matrix hs)
  change Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • btProcessGenerator π_i π_j) s 0)
    atTop (𝓝 (btProcessStationaryMatrix π_i π_j s 0)) at ht
  have hlim : btProcessStationaryMatrix π_i π_j s 0 = π_i / (π_i + π_j) := by
    simp [btProcessStationaryMatrix_apply, btProcessStationary_apply]
  rwa [hlim] at ht

/-- Bradley–Terry parameterization of the continuous-time state convergence: for any initial state
`s : Fin 2`, `exp (t • Q) s 0 → btProb π i j` as `t → ∞`. -/
theorem tendsto_exp_smul_btProcessGenerator_btProb {ι : Type*} {π : ι → ℝ} {i j : ι}
    (hi : 0 < π i) (hj : 0 < π j) (s : Fin 2) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • btProcessGenerator (π i) (π j)) s 0)
      atTop (𝓝 (btProb π i j)) := by
  rw [btProb_def]
  exact tendsto_exp_smul_btProcessGenerator_apply_zero (add_pos hi hj) s

/-- From any initial probability distribution `μ : Fin 2 → ℝ`, the state distribution
`μ ᵥ* exp (t • Q)` converges to `btProcessStationary π_i π_j` as `t → ∞`. -/
theorem tendsto_vecMul_exp_smul_btProcessGenerator {π_i π_j : ℝ} (hs : 0 < π_i + π_j)
    {μ : Fin 2 → ℝ} (hμ : IsProbDist μ) :
    Tendsto (fun t : ℝ ↦ μ ᵥ* NormedSpace.exp (t • btProcessGenerator π_i π_j))
      atTop (𝓝 (btProcessStationary π_i π_j)) := by
  have hcont : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ μ ᵥ* A) :=
    continuous_pi fun b ↦ continuous_finsetSum Finset.univ fun a _ ↦
      continuous_const.mul
        ((continuous_apply b : Continuous fun r : Fin 2 → ℝ ↦ r b).comp
          (continuous_apply a : Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A a))
  have ht := hcont.continuousAt.tendsto.comp (tendsto_exp_smul_btProcessGenerator_matrix hs)
  have hlim : μ ᵥ* btProcessStationaryMatrix π_i π_j = btProcessStationary π_i π_j := by
    ext b
    simp only [Matrix.vecMul, dotProduct, btProcessStationaryMatrix_apply, ← Finset.sum_mul,
      hμ.sum_eq_one, one_mul]
  rwa [hlim] at ht

/-- From any initial probability distribution `μ : Fin 2 → ℝ`, the probability of `"i winning"`
at time `t` converges to `btProb π i j` as `t → ∞`. -/
theorem tendsto_vecMul_exp_smul_btProcessGenerator_zero {ι : Type*} {π : ι → ℝ} {i j : ι}
    (hi : 0 < π i) (hj : 0 < π j) {μ : Fin 2 → ℝ} (hμ : IsProbDist μ) :
    Tendsto (fun t : ℝ ↦ (μ ᵥ* NormedSpace.exp (t • btProcessGenerator (π i) (π j))) 0)
      atTop (𝓝 (btProb π i j)) := by
  have ht := (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp
    (tendsto_vecMul_exp_smul_btProcessGenerator (add_pos hi hj) hμ)
  rw [btProcessStationary_zero_eq_btProb] at ht
  exact ht

end ContinuousTimeProcess

end Papers.arxiv_2312_13619
