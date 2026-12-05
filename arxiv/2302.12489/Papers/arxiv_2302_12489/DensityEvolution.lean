module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Ramesh Srivatsa, Chandra R. Murthy,
   "Channel State Information Based User Censoring in Irregular Repetition Slotted Aloha",
   arXiv:2302.12489 (v1), https://arxiv.org/abs/2302.12489. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12489.IntraSlotBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-!
# Density Evolution, Asymptotic Performance, and Inflection Loads

Formalization in Lean under standard Lean axioms of node- and edge-perspective user degree
distributions, the density evolution fixed-point recursion, asymptotic active and system packet
loss rates and throughput, active and system inflection loads, the truncated Soliton benchmark
distribution, and the below-threshold positive-PLR discrepancy in Section III of
`arXiv:2302.12489v1`.

## Main declarations

* `Papers.«arxiv-2302.12489».DegreeDistribution`,
  `Papers.«arxiv-2302.12489».DegreeDistribution.nodeDegreePoly`,
  `Papers.«arxiv-2302.12489».DegreeDistribution.avgRepetitionFactor`,
  `Papers.«arxiv-2302.12489».DegreeDistribution.edgeDegreeCoeff`,
  `Papers.«arxiv-2302.12489».DegreeDistribution.edgeDegreePoly`,
  `Papers.«arxiv-2302.12489».truncatedSolitonDist`: user repetition degree distributions
  `(\phi(x), \lambda(x), \bar{d})` and the truncated Soliton distribution
  `\phi(x) = 0.625 x^2 + 0.25 x^3 + 0.125 x^4`.
* `Papers.«arxiv-2302.12489».slotFailureMap`,
  `Papers.«arxiv-2302.12489».deSlotFailureSeq`,
  `Papers.«arxiv-2302.12489».deUserFailureSeq`,
  `Papers.«arxiv-2302.12489».deLimit`,
  `Papers.«arxiv-2302.12489».tendsto_deSlotFailureSeq`,
  `Papers.«arxiv-2302.12489».deLimit_fixedPoint`: density evolution recursion
  `q_i = \lambda(p_{i-1})`, `p_i = f(q_i)` and monotone convergence to `p_\infty`.
* `Papers.«arxiv-2302.12489».asymptoticActiveLoad`,
  `Papers.«arxiv-2302.12489».asymptoticActivePLR`,
  `Papers.«arxiv-2302.12489».asymptoticSystemPLR`,
  `Papers.«arxiv-2302.12489».asymptoticThroughput`,
  `Papers.«arxiv-2302.12489».asymptoticThroughput_eq_activeLoad_mul`,
  `Papers.«arxiv-2302.12489».activeInflectionLoad`,
  `Papers.«arxiv-2302.12489».systemInflectionLoad`,
  `Papers.«arxiv-2302.12489».asymptoticThroughput_eq_of_lt_systemInflectionLoad`: asymptotic PLR
  and throughput identities and zero-active-PLR operation below `L^*` when
  `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu`.
* `Papers.«arxiv-2302.12489».deLimit_pos_of_nu_lt`,
  `Papers.«arxiv-2302.12489».asymptoticActivePLR_pos_of_nu_lt`: whenever
  `0 \le \nu < \rho_0^{-1}\gamma_{\mathrm{th}}`, we have
  `1 - \exp(\nu - \rho_0^{-1}\gamma_{\mathrm{th}}) \le p_\infty`, `0 < p_\infty`, and
  `0 < \mathsf{PLR}_a` for all `0 \le L_a`.

## Source correspondence

From `UserCSISelfCensoringIRSAArxiv.tex`
(`arXiv:2302.12489v1`):

* Section III (Eqs. (4)--(10), lines 246--315):
  `DegreeDistribution`, `nodeDegreePoly`, `avgRepetitionFactor`, `edgeDegreeCoeff`,
  `edgeDegreePoly`, `slotFailureMap`, `deSlotFailureSeq`, `deUserFailureSeq`, `deLimit`,
  `asymptoticActiveLoad`, `asymptoticActivePLR`, `asymptoticSystemPLR`, `asymptoticThroughput`,
  `activeInflectionLoad`, `systemInflectionLoad`.
* Section IV (line 359): `truncatedSolitonDist`.

## Formalization notes

In Section III (lines 311--314) of `arXiv:2302.12489v1`, it is stated without restricting `\nu`
that `p_i` converges to `p_\infty = 0` (yielding `\mathsf{PLR}_a = 0` and `\mathcal{T} = L_a`)
whenever `L_a < L_a^*`. Whenever `0 \le \nu < \rho_0^{-1}\gamma_{\mathrm{th}}`, however,
`\theta_1(\nu) = \exp(\nu - \rho_0^{-1}\gamma_{\mathrm{th}}) < 1`, so
`1 - \theta_1(\nu) \le f(q)` for all `q \ge 0` (`deLimit_pos_of_nu_lt`), and `\mathsf{PLR}_a > 0`
for every `L_a \ge 0` (`asymptoticActivePLR_pos_of_nu_lt`). Zero active PLR below `L_a^*` holds
specifically when `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu`
(`asymptoticThroughput_eq_of_lt_systemInflectionLoad`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2302_12489

/-! ### User repetition degree distributions and truncated Soliton benchmark -/

/-- Node-perspective user repetition factor distribution `\{\phi_d\}_{d=2}^{d_{\max}}` supported
on `{2, ..., dMax}` with `2 \le dMax`. -/
@[ext]
structure DegreeDistribution where
  /-- Maximum user repetition factor `d_{\max} \ge 2`. -/
  dMax : ℕ
  /-- Minimum repetition factor bound `2 \le d_{\max}`. -/
  hdMax : 2 ≤ dMax
  /-- Node-perspective probability `\phi_d` of repetition factor `d`. -/
  phi : ℕ → ℝ
  /-- Nonnegativity of degree probabilities. -/
  phi_nonneg : ∀ d, 0 ≤ phi d
  /-- Support contained in `{2, ..., d_{\max}}`. -/
  phi_support : ∀ d, d ∉ Finset.Icc 2 dMax → phi d = 0
  /-- Normalization `\sum_{d=2}^{d_{\max}} \phi_d = 1`. -/
  phi_sum_eq_one : ∑ d ∈ Finset.Icc 2 dMax, phi d = 1

namespace DegreeDistribution

/-- Node-perspective degree polynomial `\phi(x) = \sum_{d=2}^{d_{\max}} \phi_d x^d`. -/
def nodeDegreePoly (D : DegreeDistribution) (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 D.dMax, D.phi d * x ^ d

/-- Definitional unfolding of `DegreeDistribution.nodeDegreePoly`. -/
theorem nodeDegreePoly_def (D : DegreeDistribution) (x : ℝ) :
    D.nodeDegreePoly x = ∑ d ∈ Finset.Icc 2 D.dMax, D.phi d * x ^ d := rfl

/-- Average user repetition factor `\bar{d} = \sum_{d=2}^{d_{\max}} d \phi_d = \phi'(1)`. -/
def avgRepetitionFactor (D : DegreeDistribution) : ℝ :=
  ∑ d ∈ Finset.Icc 2 D.dMax, (d : ℝ) * D.phi d

/-- Definitional unfolding of `DegreeDistribution.avgRepetitionFactor`. -/
theorem avgRepetitionFactor_def (D : DegreeDistribution) :
    D.avgRepetitionFactor = ∑ d ∈ Finset.Icc 2 D.dMax, (d : ℝ) * D.phi d := rfl

/-- Since every active repetition degree satisfies `d \ge 2`, `\bar{d} \ge 2`. -/
theorem two_le_avgRepetitionFactor (D : DegreeDistribution) :
    2 ≤ D.avgRepetitionFactor := by
  rw [avgRepetitionFactor_def]
  have hle : ∑ d ∈ Finset.Icc 2 D.dMax, 2 * D.phi d ≤
      ∑ d ∈ Finset.Icc 2 D.dMax, (d : ℝ) * D.phi d := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    exact mul_le_mul_of_nonneg_right hd2 (D.phi_nonneg d)
  rw [← Finset.mul_sum, D.phi_sum_eq_one, mul_one] at hle
  exact hle

/-- The average repetition factor `\bar{d}` is strictly positive. -/
theorem avgRepetitionFactor_pos (D : DegreeDistribution) :
    0 < D.avgRepetitionFactor := by
  linarith [D.two_le_avgRepetitionFactor]

/-- Edge-perspective user degree coefficient `\lambda_d = d \phi_d / \bar{d}`. -/
noncomputable def edgeDegreeCoeff (D : DegreeDistribution) (d : ℕ) : ℝ :=
  (d : ℝ) * D.phi d / D.avgRepetitionFactor

/-- Definitional unfolding of `DegreeDistribution.edgeDegreeCoeff`. -/
theorem edgeDegreeCoeff_def (D : DegreeDistribution) (d : ℕ) :
    D.edgeDegreeCoeff d = (d : ℝ) * D.phi d / D.avgRepetitionFactor := rfl

/-- Edge-perspective degree coefficients are nonnegative. -/
theorem edgeDegreeCoeff_nonneg (D : DegreeDistribution) (d : ℕ) :
    0 ≤ D.edgeDegreeCoeff d :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg d) (D.phi_nonneg d)) D.avgRepetitionFactor_pos.le

/-- Edge-perspective degree coefficients sum to `1`. -/
theorem edgeDegreeCoeff_sum_eq_one (D : DegreeDistribution) :
    ∑ d ∈ Finset.Icc 2 D.dMax, D.edgeDegreeCoeff d = 1 := by
  simp_rw [edgeDegreeCoeff_def, ← Finset.sum_div, ← avgRepetitionFactor_def]
  exact div_self D.avgRepetitionFactor_pos.ne'

/-- Edge-perspective degree polynomial `\lambda(x) = \sum_{d=2}^{d_{\max}} \lambda_d x^{d-1}`. -/
noncomputable def edgeDegreePoly (D : DegreeDistribution) (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 D.dMax, D.edgeDegreeCoeff d * x ^ (d - 1)

/-- Definitional unfolding of `DegreeDistribution.edgeDegreePoly`. -/
theorem edgeDegreePoly_def (D : DegreeDistribution) (x : ℝ) :
    D.edgeDegreePoly x = ∑ d ∈ Finset.Icc 2 D.dMax, D.edgeDegreeCoeff d * x ^ (d - 1) := rfl

/-- At `x = 0`, `\lambda(0) = 0`. -/
@[simp]
theorem edgeDegreePoly_zero (D : DegreeDistribution) :
    D.edgeDegreePoly 0 = 0 := by
  rw [edgeDegreePoly_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
  have hne : d - 1 ≠ 0 := by omega
  simp [hne]

/-- At `x = 1`, `\lambda(1) = 1`. -/
@[simp]
theorem edgeDegreePoly_one (D : DegreeDistribution) :
    D.edgeDegreePoly 1 = 1 := by
  rw [edgeDegreePoly_def]
  simp [D.edgeDegreeCoeff_sum_eq_one]

/-- `\lambda(x) \ge 0` for `x \ge 0`. -/
theorem edgeDegreePoly_nonneg (D : DegreeDistribution) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ D.edgeDegreePoly x := by
  rw [edgeDegreePoly_def]
  exact Finset.sum_nonneg fun d _ ↦
    mul_nonneg (D.edgeDegreeCoeff_nonneg d) (pow_nonneg hx _)

/-- `\lambda` is monotone nondecreasing on `[0, \infty)`. -/
theorem edgeDegreePoly_mono (D : DegreeDistribution) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    D.edgeDegreePoly x ≤ D.edgeDegreePoly y := by
  rw [edgeDegreePoly_def, edgeDegreePoly_def]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (D.edgeDegreeCoeff_nonneg d)

/-- `\lambda(x) \le 1` for `0 \le x \le 1`. -/
theorem edgeDegreePoly_le_one (D : DegreeDistribution) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    D.edgeDegreePoly x ≤ 1 :=
  (D.edgeDegreePoly_mono hx0 hx1).trans_eq D.edgeDegreePoly_one

/-- Since every active user repeats at least twice (`d - 1 \ge 1`), `\lambda(x) \le x` on
`[0, 1]`. -/
theorem edgeDegreePoly_le_self (D : DegreeDistribution) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    D.edgeDegreePoly x ≤ x := by
  rw [edgeDegreePoly_def]
  calc
    ∑ d ∈ Finset.Icc 2 D.dMax, D.edgeDegreeCoeff d * x ^ (d - 1)
      ≤ ∑ d ∈ Finset.Icc 2 D.dMax, D.edgeDegreeCoeff d * x := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd1 : 1 ≤ d - 1 := by
            have := (Finset.mem_Icc.mp hd).1
            omega
          have hpow : x ^ (d - 1) ≤ x := by
            simpa using pow_le_pow_of_le_one hx0 hx1 hd1
          exact mul_le_mul_of_nonneg_left hpow (D.edgeDegreeCoeff_nonneg d)
    _ = (∑ d ∈ Finset.Icc 2 D.dMax, D.edgeDegreeCoeff d) * x := (Finset.sum_mul _ _ _).symm
    _ = x := by rw [D.edgeDegreeCoeff_sum_eq_one, one_mul]

private lemma exists_pos_phi (D : DegreeDistribution) :
    ∃ d₀ ∈ Finset.Icc 2 D.dMax, 0 < D.phi d₀ := by
  have hsum_ne : ∑ d ∈ Finset.Icc 2 D.dMax, D.phi d ≠ 0 := by
    rw [D.phi_sum_eq_one]
    exact one_ne_zero
  obtain ⟨d₀, hd₀, hd₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  exact ⟨d₀, hd₀, lt_of_le_of_ne (D.phi_nonneg d₀) (Ne.symm hd₀_ne)⟩

/-- `\lambda(x) > 0` for every `x > 0`. -/
theorem edgeDegreePoly_pos_of_pos (D : DegreeDistribution) {x : ℝ} (hx : 0 < x) :
    0 < D.edgeDegreePoly x := by
  obtain ⟨d₀, hd₀, hd₀_pos⟩ := D.exists_pos_phi
  have hd₀_ge : (0 : ℝ) < (d₀ : ℝ) := by
    have := (Finset.mem_Icc.mp hd₀).1
    exact_mod_cast (by omega : 0 < d₀)
  have hterm_pos : 0 < D.edgeDegreeCoeff d₀ * x ^ (d₀ - 1) := by
    rw [edgeDegreeCoeff_def]
    exact mul_pos (div_pos (mul_pos hd₀_ge hd₀_pos) D.avgRepetitionFactor_pos) (pow_pos hx _)
  rw [edgeDegreePoly_def]
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (fun d _ ↦ mul_nonneg (D.edgeDegreeCoeff_nonneg d)
      (pow_nonneg hx.le (d - 1))) hd₀)

/-- Continuity of `\lambda`. -/
theorem edgeDegreePoly_continuous (D : DegreeDistribution) :
    Continuous D.edgeDegreePoly := by
  unfold DegreeDistribution.edgeDegreePoly
  fun_prop

/-- At `x = 0`, `\phi(0) = 0`. -/
@[simp]
theorem nodeDegreePoly_zero (D : DegreeDistribution) :
    D.nodeDegreePoly 0 = 0 := by
  rw [nodeDegreePoly_def]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
  have hne : d ≠ 0 := by omega
  simp [hne]

/-- At `x = 1`, `\phi(1) = 1`. -/
@[simp]
theorem nodeDegreePoly_one (D : DegreeDistribution) :
    D.nodeDegreePoly 1 = 1 := by
  rw [nodeDegreePoly_def]
  simp [D.phi_sum_eq_one]

/-- `\phi(x) \ge 0` for `x \ge 0`. -/
theorem nodeDegreePoly_nonneg (D : DegreeDistribution) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ D.nodeDegreePoly x := by
  rw [nodeDegreePoly_def]
  exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (D.phi_nonneg d) (pow_nonneg hx _)

/-- `\phi` is monotone nondecreasing on `[0, \infty)`. -/
theorem nodeDegreePoly_mono (D : DegreeDistribution) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    D.nodeDegreePoly x ≤ D.nodeDegreePoly y := by
  rw [nodeDegreePoly_def, nodeDegreePoly_def]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (D.phi_nonneg d)

/-- `\phi(x) \le 1` for `0 \le x \le 1`. -/
theorem nodeDegreePoly_le_one (D : DegreeDistribution) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    D.nodeDegreePoly x ≤ 1 :=
  (D.nodeDegreePoly_mono hx0 hx1).trans_eq D.nodeDegreePoly_one

/-- `\phi(x) > 0` for every `x > 0`. -/
theorem nodeDegreePoly_pos_of_pos (D : DegreeDistribution) {x : ℝ} (hx : 0 < x) :
    0 < D.nodeDegreePoly x := by
  obtain ⟨d₀, hd₀, hd₀_pos⟩ := D.exists_pos_phi
  have hterm_pos : 0 < D.phi d₀ * x ^ d₀ := mul_pos hd₀_pos (pow_pos hx _)
  rw [nodeDegreePoly_def]
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (fun d _ ↦ mul_nonneg (D.phi_nonneg d) (pow_nonneg hx.le d)) hd₀)

/-- Derivative of the node-perspective degree polynomial at `1`: `\phi'(1) = \bar{d}`. -/
theorem hasDerivAt_nodeDegreePoly_one (D : DegreeDistribution) :
    HasDerivAt D.nodeDegreePoly D.avgRepetitionFactor 1 := by
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ d ∈ Finset.Icc 2 D.dMax, D.phi d * x ^ d)
      (∑ d ∈ Finset.Icc 2 D.dMax, D.phi d * ((d : ℝ) * (1 : ℝ) ^ (d - 1))) 1 :=
    HasDerivAt.fun_sum fun d _ ↦ (hasDerivAt_pow d 1).const_mul (D.phi d)
  have heq_fn : (fun x : ℝ ↦ ∑ d ∈ Finset.Icc 2 D.dMax, D.phi d * x ^ d) = D.nodeDegreePoly :=
    funext fun x ↦ (D.nodeDegreePoly_def x).symm
  have heq_val : (∑ d ∈ Finset.Icc 2 D.dMax, D.phi d * ((d : ℝ) * (1 : ℝ) ^ (d - 1))) =
      D.avgRepetitionFactor := by
    rw [avgRepetitionFactor_def]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [mul_comm]
  rwa [heq_fn, heq_val] at hsum

end DegreeDistribution

/-- Truncated Soliton user degree distribution `\phi(x) = 0.625 x^2 + 0.25 x^3 + 0.125 x^4`. -/
noncomputable def truncatedSolitonDist : DegreeDistribution where
  dMax := 4
  hdMax := by norm_num
  phi := fun d ↦ if d = 2 then 5 / 8 else if d = 3 then 1 / 4 else if d = 4 then 1 / 8 else 0
  phi_nonneg := fun d ↦ by
    split_ifs <;> norm_num
  phi_support := fun d hd ↦ by
    have h2 : d ≠ 2 := fun h ↦ hd (by simp [h])
    have h3 : d ≠ 3 := fun h ↦ hd (by simp [h])
    have h4 : d ≠ 4 := fun h ↦ hd (by simp [h])
    simp [h2, h3, h4]
  phi_sum_eq_one := by
    have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
    rw [hIcc]
    norm_num

/-- Average repetition factor of `truncatedSolitonDist` equals `5 / 2` (`2.5`). -/
theorem avgRepetitionFactor_truncatedSolitonDist :
    truncatedSolitonDist.avgRepetitionFactor = 5 / 2 := by
  have hdMax : truncatedSolitonDist.dMax = 4 := rfl
  have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
  rw [DegreeDistribution.avgRepetitionFactor_def, hdMax, hIcc]
  norm_num [truncatedSolitonDist]

/-- Node-perspective polynomial evaluation for `truncatedSolitonDist`. -/
theorem nodeDegreePoly_truncatedSolitonDist (x : ℝ) :
    truncatedSolitonDist.nodeDegreePoly x =
      (5 / 8) * x ^ 2 + (1 / 4) * x ^ 3 + (1 / 8) * x ^ 4 := by
  have hdMax : truncatedSolitonDist.dMax = 4 := rfl
  have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
  rw [DegreeDistribution.nodeDegreePoly_def, hdMax, hIcc,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [truncatedSolitonDist]
  ring

/-- Edge-perspective polynomial evaluation for `truncatedSolitonDist`. -/
theorem edgeDegreePoly_truncatedSolitonDist (x : ℝ) :
    truncatedSolitonDist.edgeDegreePoly x =
      (1 / 2) * x + (3 / 10) * x ^ 2 + (1 / 5) * x ^ 3 := by
  have hdMax : truncatedSolitonDist.dMax = 4 := rfl
  have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
  have havg := avgRepetitionFactor_truncatedSolitonDist
  rw [DegreeDistribution.edgeDegreePoly_def, hdMax, hIcc,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [DegreeDistribution.edgeDegreeCoeff_def]
  rw [havg]
  norm_num [truncatedSolitonDist]
  ring

/-! ### Slot failure probability map `f(q)` and its analytic properties -/

private noncomputable def slotFailureSeries (ρ₀ γ_th ν x : ℝ) : ℝ :=
  ∑' n : ℕ, intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)

private lemma summable_slotFailureSeries (ρ₀ γ_th ν x : ℝ) :
    Summable fun n : ℕ ↦
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun n ↦ ?_
  have hnn : 0 ≤ intraSlotDecodingProb (n + 1) ρ₀ γ_th ν :=
    intraSlotDecodingProb_nonneg (n + 1) ρ₀ γ_th ν
  have hle1 : intraSlotDecodingProb (n + 1) ρ₀ γ_th ν ≤ 1 :=
    intraSlotDecodingProb_le_one (n + 1) ρ₀ γ_th ν
  rw [norm_div, norm_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _),
    norm_pow]
  calc
    intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * ‖x‖ ^ n / (Nat.factorial n : ℝ)
      ≤ 1 * ‖x‖ ^ n / (Nat.factorial n : ℝ) := by
          gcongr
    _ = ‖x‖ ^ n / (Nat.factorial n : ℝ) := by rw [one_mul]

private lemma hasDerivAt_slotFailureSeries (ρ₀ γ_th ν x : ℝ) :
    HasDerivAt (slotFailureSeries ρ₀ γ_th ν)
      (∑' n : ℕ, intraSlotDecodingProb (n + 2) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)) x := by
  let f : ℕ → ℝ → ℝ := fun n y ↦
    intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * y ^ n / (Nat.factorial n : ℝ)
  let f' : ℕ → ℝ → ℝ := fun n y ↦
    if n = 0 then 0 else intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * y ^ (n - 1) /
      (Nat.factorial (n - 1) : ℝ)
  let u : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else (|x| + 1) ^ (n - 1) / (Nat.factorial (n - 1) : ℝ)
  have hf : ∀ n : ℕ, ∀ y ∈ Metric.ball x 1, HasDerivAt (f n) (f' n y) y := by
    intro n y _
    rcases n with _ | m
    · simp only [f, f', ↓reduceIte, zero_add, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one]
      exact hasDerivAt_const y (intraSlotDecodingProb 1 ρ₀ γ_th ν)
    · have hderiv := ((hasDerivAt_pow (m + 1) y).const_mul
        (intraSlotDecodingProb (m + 2) ρ₀ γ_th ν)).div_const ((Nat.factorial (m + 1) : ℕ) : ℝ)
      have heq : intraSlotDecodingProb (m + 2) ρ₀ γ_th ν *
          (((m + 1 : ℕ) : ℝ) * y ^ (m + 1 - 1)) /
          ((Nat.factorial (m + 1) : ℕ) : ℝ) =
          f' (m + 1) y := by
        simp only [f', Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hmf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hm1, hmf]
      rwa [heq] at hderiv
  have hbound : ∀ n : ℕ, ∀ y ∈ Metric.ball x 1, ‖f' n y‖ ≤ u n := by
    intro n y hy
    rcases n with _ | m
    · simp [f', u]
    · simp only [f', u, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      have hy_le : |y| ≤ |x| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        calc
          |y| = |(y - x) + x| := by ring_nf
          _ ≤ |y - x| + |x| := abs_add_le _ _
          _ ≤ 1 + |x| := by linarith
          _ = |x| + 1 := add_comm 1 |x|
      have hnn : 0 ≤ intraSlotDecodingProb (m + 2) ρ₀ γ_th ν :=
        intraSlotDecodingProb_nonneg (m + 2) ρ₀ γ_th ν
      have hle1 : intraSlotDecodingProb (m + 2) ρ₀ γ_th ν ≤ 1 :=
        intraSlotDecodingProb_le_one (m + 2) ρ₀ γ_th ν
      rw [norm_div, norm_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _),
        norm_pow, Real.norm_eq_abs]
      calc
        intraSlotDecodingProb (m + 2) ρ₀ γ_th ν * |y| ^ m / (Nat.factorial m : ℝ)
          ≤ 1 * (|x| + 1) ^ m / (Nat.factorial m : ℝ) := by
              gcongr
        _ = (|x| + 1) ^ m / (Nat.factorial m : ℝ) := by rw [one_mul]
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (|x| + 1)) fun m ↦ ?_
    simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    have hnn : 0 ≤ (|x| + 1) ^ m / (Nat.factorial m : ℝ) := by positivity
    rw [Real.norm_of_nonneg hnn]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball x 1).isPreconnected hf hbound (Metric.mem_ball_self zero_lt_one)
    (summable_slotFailureSeries ρ₀ γ_th ν x) (Metric.mem_ball_self zero_lt_one)
  have hshift : (∑' n : ℕ, f' n x) =
      ∑' n : ℕ, intraSlotDecodingProb (n + 2) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ) := by
    have hf'_shift : Summable (fun n : ℕ ↦ f' (n + 1) x) := by
      refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun m ↦ ?_
      simp only [f', Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      have hnn := intraSlotDecodingProb_nonneg (m + 2) ρ₀ γ_th ν
      have hle1 := intraSlotDecodingProb_le_one (m + 2) ρ₀ γ_th ν
      rw [norm_div, norm_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _),
        norm_pow]
      calc
        intraSlotDecodingProb (m + 2) ρ₀ γ_th ν * ‖x‖ ^ m / (Nat.factorial m : ℝ)
          ≤ 1 * ‖x‖ ^ m / (Nat.factorial m : ℝ) := by gcongr
        _ = ‖x‖ ^ m / (Nat.factorial m : ℝ) := by rw [one_mul]
    rw [tsum_eq_zero_add' hf'_shift]
    simp [f']
  have hfun : (fun z ↦ ∑' n : ℕ, f n z) = slotFailureSeries ρ₀ γ_th ν := rfl
  rw [hshift, hfun] at htsum
  convert htsum

/-- Slot-to-user failure probability map
`f(q) = 1 - \exp(-L_a \bar{d} q) \sum_{r=1}^\infty \theta_r (L_a \bar{d} q)^{r-1} / (r-1)!`. -/
noncomputable def slotFailureMap (D : DegreeDistribution) (ρ₀ γ_th ν L_a q : ℝ) : ℝ :=
  1 - Real.exp (-L_a * D.avgRepetitionFactor * q) *
    ∑' n : ℕ, intraSlotDecodingProb (n + 1) ρ₀ γ_th ν *
      (L_a * D.avgRepetitionFactor * q) ^ n / (Nat.factorial n : ℝ)

/-- Definitional unfolding of `slotFailureMap`. -/
theorem slotFailureMap_def (D : DegreeDistribution) (ρ₀ γ_th ν L_a q : ℝ) :
    slotFailureMap D ρ₀ γ_th ν L_a q =
      1 - Real.exp (-L_a * D.avgRepetitionFactor * q) *
        ∑' n : ℕ, intraSlotDecodingProb (n + 1) ρ₀ γ_th ν *
          (L_a * D.avgRepetitionFactor * q) ^ n / (Nat.factorial n : ℝ) := rfl

private lemma slotFailureMap_eq_one_sub_exp_mul (D : DegreeDistribution) (ρ₀ γ_th ν L_a q : ℝ) :
    slotFailureMap D ρ₀ γ_th ν L_a q =
      1 - Real.exp (-(L_a * D.avgRepetitionFactor * q)) *
        slotFailureSeries ρ₀ γ_th ν (L_a * D.avgRepetitionFactor * q) := by
  rw [slotFailureMap_def, slotFailureSeries]
  ring_nf

/-- At `q = 0`, `f(0) = 1 - \theta_1(\nu)`. -/
@[simp]
theorem slotFailureMap_zero (D : DegreeDistribution) (ρ₀ γ_th ν L_a : ℝ) :
    slotFailureMap D ρ₀ γ_th ν L_a 0 = 1 - intraSlotDecodingProb 1 ρ₀ γ_th ν := by
  rw [slotFailureMap_def]
  simp only [mul_zero, Real.exp_zero, one_mul]
  have hsingle : (∑' n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * (0 : ℝ) ^ n / (Nat.factorial n : ℝ)) =
      intraSlotDecodingProb 1 ρ₀ γ_th ν := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  rw [hsingle]

/-- `slotFailureMap` is nonnegative for all `L_a \ge 0` and `q \ge 0`. -/
theorem slotFailureMap_nonneg (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ)
    {L_a q : ℝ} (hL : 0 ≤ L_a) (hq : 0 ≤ q) :
    0 ≤ slotFailureMap D ρ₀ γ_th ν L_a q := by
  rw [slotFailureMap_def]
  set x := L_a * D.avgRepetitionFactor * q
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg hL D.avgRepetitionFactor_pos.le) hq
  have hsum_le : (∑' n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)) ≤
      Real.exp x := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_slotFailureSeries ρ₀ γ_th ν x)
      (Real.summable_pow_div_factorial x)
    have hle1 : intraSlotDecodingProb (n + 1) ρ₀ γ_th ν ≤ 1 :=
      intraSlotDecodingProb_le_one (n + 1) ρ₀ γ_th ν
    have hpow : 0 ≤ x ^ n / (Nat.factorial n : ℝ) :=
      div_nonneg (pow_nonneg hx n) (Nat.cast_nonneg _)
    calc
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)
        = intraSlotDecodingProb (n + 1) ρ₀ γ_th ν *
            (x ^ n / (Nat.factorial n : ℝ)) := by ring
      _ ≤ 1 * (x ^ n / (Nat.factorial n : ℝ)) := mul_le_mul_of_nonneg_right hle1 hpow
      _ = x ^ n / (Nat.factorial n : ℝ) := by rw [one_mul]
  have hprod_le : Real.exp (-x) * (∑' n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)) ≤ 1 := by
    calc
      Real.exp (-x) * (∑' n : ℕ,
          intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ))
        ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hneg : Real.exp (-L_a * D.avgRepetitionFactor * q) = Real.exp (-x) := by
    congr 1
    dsimp only [x]
    ring
  rw [hneg]
  linarith

/-- `slotFailureMap` is at most `1` for all `L_a \ge 0` and `q \ge 0`. -/
theorem slotFailureMap_le_one (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ)
    {L_a q : ℝ} (hL : 0 ≤ L_a) (hq : 0 ≤ q) :
    slotFailureMap D ρ₀ γ_th ν L_a q ≤ 1 := by
  rw [slotFailureMap_def]
  set x := L_a * D.avgRepetitionFactor * q
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg hL D.avgRepetitionFactor_pos.le) hq
  have hsum_nn : 0 ≤ ∑' n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ) := by
    refine tsum_nonneg fun n ↦ ?_
    exact div_nonneg (mul_nonneg (intraSlotDecodingProb_nonneg _ _ _ _) (pow_nonneg hx n))
      (Nat.cast_nonneg _)
  have hprod_nn : 0 ≤ Real.exp (-L_a * D.avgRepetitionFactor * q) * (∑' n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le hsum_nn
  linarith

/-- Lower bound `1 - \theta_1(\nu) \le f(q)` for all `q \ge 0` and `L_a \ge 0`. -/
theorem slotFailureMap_lower_bound (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L_a q : ℝ} (hL : 0 ≤ L_a) (hq : 0 ≤ q) :
    1 - intraSlotDecodingProb 1 ρ₀ γ_th ν ≤ slotFailureMap D ρ₀ γ_th ν L_a q := by
  rw [slotFailureMap_def]
  set x := L_a * D.avgRepetitionFactor * q
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg hL D.avgRepetitionFactor_pos.le) hq
  have hsum_le : (∑' n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)) ≤
      intraSlotDecodingProb 1 ρ₀ γ_th ν * Real.exp x := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_slotFailureSeries ρ₀ γ_th ν x)
      ((Real.summable_pow_div_factorial x).mul_left _)
    have hant : intraSlotDecodingProb (n + 1) ρ₀ γ_th ν ≤ intraSlotDecodingProb 1 ρ₀ γ_th ν :=
      intraSlotDecodingProb_antitone hρ hγ hν le_rfl (Nat.le_add_left 1 n)
    have hpow : 0 ≤ x ^ n / (Nat.factorial n : ℝ) :=
      div_nonneg (pow_nonneg hx n) (Nat.cast_nonneg _)
    calc
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)
        = intraSlotDecodingProb (n + 1) ρ₀ γ_th ν *
            (x ^ n / (Nat.factorial n : ℝ)) := by ring
      _ ≤ intraSlotDecodingProb 1 ρ₀ γ_th ν * (x ^ n / (Nat.factorial n : ℝ)) :=
          mul_le_mul_of_nonneg_right hant hpow
  have hprod_le : Real.exp (-x) * (∑' n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)) ≤
      intraSlotDecodingProb 1 ρ₀ γ_th ν := by
    calc
      Real.exp (-x) * (∑' n : ℕ,
          intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ))
        ≤ Real.exp (-x) * (intraSlotDecodingProb 1 ρ₀ γ_th ν * Real.exp x) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = intraSlotDecodingProb 1 ρ₀ γ_th ν * (Real.exp (-x) * Real.exp x) := by ring
      _ = intraSlotDecodingProb 1 ρ₀ γ_th ν := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hneg : Real.exp (-L_a * D.avgRepetitionFactor * q) = Real.exp (-x) := by
    congr 1
    dsimp only [x]
    ring
  rw [hneg]
  linarith

private lemma theta_one_le_slotFailureSeries {ρ₀ γ_th ν x : ℝ} (hx : 0 ≤ x) :
    intraSlotDecodingProb 1 ρ₀ γ_th ν ≤
      ∑' n : ℕ, intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ) := by
  have hsingle :
      (∑ n ∈ ({0} : Finset ℕ),
        intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)) ≤
      ∑' n : ℕ, intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ) := by
    refine Summable.sum_le_tsum {0} (fun n _ ↦ ?_) (summable_slotFailureSeries ρ₀ γ_th ν x)
    exact div_nonneg (mul_nonneg (intraSlotDecodingProb_nonneg _ _ _ _) (pow_nonneg hx n))
      (Nat.cast_nonneg _)
  simpa using hsingle

private lemma slotFailureMap_one_lt_one (D : DegreeDistribution) {ρ₀ γ_th ν L_a : ℝ}
    (hL : 0 ≤ L_a) (htheta1 : 0 < intraSlotDecodingProb 1 ρ₀ γ_th ν) :
    slotFailureMap D ρ₀ γ_th ν L_a 1 < 1 := by
  rw [slotFailureMap_def]
  have hx : 0 ≤ L_a * D.avgRepetitionFactor * 1 :=
    mul_nonneg (mul_nonneg hL D.avgRepetitionFactor_pos.le) zero_le_one
  have hsum_pos : 0 < ∑' n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν *
        (L_a * D.avgRepetitionFactor * 1) ^ n / (Nat.factorial n : ℝ) :=
    lt_of_lt_of_le htheta1 (theta_one_le_slotFailureSeries hx)
  have hmul_pos : 0 < Real.exp (-L_a * D.avgRepetitionFactor * 1) * (∑' n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν *
        (L_a * D.avgRepetitionFactor * 1) ^ n / (Nat.factorial n : ℝ)) :=
    mul_pos (Real.exp_pos _) hsum_pos
  linarith

/-- When `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu` (so `\theta_1(\nu) = 1`), `f(q)` is upper
bounded by `1 - \exp(-L_a \bar{d} q)`. -/
theorem slotFailureMap_le_one_sub_exp (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hν : 0 ≤ ν) (hν1 : ρ₀⁻¹ * γ_th ≤ ν) {L_a q : ℝ} (hL : 0 ≤ L_a) (hq : 0 ≤ q) :
    slotFailureMap D ρ₀ γ_th ν L_a q ≤ 1 - Real.exp (-L_a * D.avgRepetitionFactor * q) := by
  rw [slotFailureMap_def]
  set x := L_a * D.avgRepetitionFactor * q
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg hL D.avgRepetitionFactor_pos.le) hq
  have h1 : (1 : ℝ) ≤ ∑' n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ) := by
    rw [← intraSlotDecodingProb_one_eq_one_of_le hρ hν hν1]
    exact theta_one_le_slotFailureSeries hx
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-L_a * D.avgRepetitionFactor * q)).le
  linarith

/-- Continuity of `q \mapsto slotFailureMap D \rho_0 \gamma_{\mathrm{th}} \nu L_a q`. -/
theorem slotFailureMap_continuous (D : DegreeDistribution) (ρ₀ γ_th ν L_a : ℝ) :
    Continuous (slotFailureMap D ρ₀ γ_th ν L_a) := by
  have heq : slotFailureMap D ρ₀ γ_th ν L_a = fun q : ℝ ↦
      1 - Real.exp (-(L_a * D.avgRepetitionFactor * q)) *
        slotFailureSeries ρ₀ γ_th ν (L_a * D.avgRepetitionFactor * q) :=
    funext (slotFailureMap_eq_one_sub_exp_mul D ρ₀ γ_th ν L_a)
  rw [heq]
  have hser : Continuous (slotFailureSeries ρ₀ γ_th ν) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_slotFailureSeries ρ₀ γ_th ν x).continuousAt
  fun_prop

private lemma exp_neg_mul_slotFailureSeries_antitone {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) :
    AntitoneOn (fun x : ℝ ↦ Real.exp (-x) * slotFailureSeries ρ₀ γ_th ν x) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x) * slotFailureSeries ρ₀ γ_th ν x
  let g' : ℝ → ℝ := fun x ↦ Real.exp (-x) *
    ((∑' n : ℕ, intraSlotDecodingProb (n + 2) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)) -
      slotFailureSeries ρ₀ γ_th ν x)
  have hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have hser := hasDerivAt_slotFailureSeries ρ₀ γ_th ν x
    have hmul : HasDerivAt (fun y : ℝ ↦ Real.exp (-y) * slotFailureSeries ρ₀ γ_th ν y)
        ((Real.exp (-x) * (-1)) * slotFailureSeries ρ₀ γ_th ν x +
          Real.exp (-x) *
            (∑' n : ℕ, intraSlotDecodingProb (n + 2) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)))
        x := hexp.mul hser
    have heq : (Real.exp (-x) * (-1)) * slotFailureSeries ρ₀ γ_th ν x +
        Real.exp (-x) *
          (∑' n : ℕ, intraSlotDecodingProb (n + 2) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)) =
        g' x := by
      dsimp only [g']
      ring
    rwa [heq] at hmul
  have hnonpos : ∀ x ∈ interior (Set.Ici (0 : ℝ)), deriv g x ≤ 0 := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hderiv x).deriv]
    have hsum_le :
        (∑' n : ℕ, intraSlotDecodingProb (n + 2) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)) ≤
          slotFailureSeries ρ₀ γ_th ν x := by
      rw [slotFailureSeries]
      have hs1 : Summable fun n : ℕ ↦
          intraSlotDecodingProb (n + 2) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ) := by
        refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun n ↦ ?_
        have hnn := intraSlotDecodingProb_nonneg (n + 2) ρ₀ γ_th ν
        have hle1 := intraSlotDecodingProb_le_one (n + 2) ρ₀ γ_th ν
        rw [norm_div, norm_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _),
          norm_pow]
        calc
          intraSlotDecodingProb (n + 2) ρ₀ γ_th ν * ‖x‖ ^ n / (Nat.factorial n : ℝ)
            ≤ 1 * ‖x‖ ^ n / (Nat.factorial n : ℝ) := by gcongr
          _ = ‖x‖ ^ n / (Nat.factorial n : ℝ) := by rw [one_mul]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hs1 (summable_slotFailureSeries ρ₀ γ_th ν x)
      have hant : intraSlotDecodingProb (n + 2) ρ₀ γ_th ν ≤
          intraSlotDecodingProb (n + 1) ρ₀ γ_th ν :=
        intraSlotDecodingProb_antitone hρ hγ hν (Nat.succ_pos n) (Nat.le_succ (n + 1))
      have hpow : 0 ≤ x ^ n / (Nat.factorial n : ℝ) :=
        div_nonneg (pow_nonneg hx.le n) (Nat.cast_nonneg _)
      calc
        intraSlotDecodingProb (n + 2) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)
          = intraSlotDecodingProb (n + 2) ρ₀ γ_th ν * (x ^ n / (Nat.factorial n : ℝ)) := by ring
        _ ≤ intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * (x ^ n / (Nat.factorial n : ℝ)) :=
            mul_le_mul_of_nonneg_right hant hpow
        _ = intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ) := by ring
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hsum_le)
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici (0 : ℝ))) :=
    fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn g (Set.Ici (0 : ℝ)) :=
    continuous_iff_continuousAt.mpr (fun x ↦ (hderiv x).continuousAt) |>.continuousOn
  exact antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff hnonpos

/-- `slotFailureMap` is monotone nondecreasing in `q \ge 0` for `L_a \ge 0`. -/
theorem slotFailureMap_mono (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L_a q₁ q₂ : ℝ}
    (hL : 0 ≤ L_a) (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) :
    slotFailureMap D ρ₀ γ_th ν L_a q₁ ≤ slotFailureMap D ρ₀ γ_th ν L_a q₂ := by
  rw [slotFailureMap_eq_one_sub_exp_mul, slotFailureMap_eq_one_sub_exp_mul]
  have hx₁ : 0 ≤ L_a * D.avgRepetitionFactor * q₁ :=
    mul_nonneg (mul_nonneg hL D.avgRepetitionFactor_pos.le) hq₁
  have hx₂ : 0 ≤ L_a * D.avgRepetitionFactor * q₂ :=
    mul_nonneg (mul_nonneg hL D.avgRepetitionFactor_pos.le) (hq₁.trans hq)
  have hx12 : L_a * D.avgRepetitionFactor * q₁ ≤ L_a * D.avgRepetitionFactor * q₂ :=
    mul_le_mul_of_nonneg_left hq (mul_nonneg hL D.avgRepetitionFactor_pos.le)
  have hant := exp_neg_mul_slotFailureSeries_antitone hρ hγ hν hx₁ hx₂ hx12
  linarith

/-- `slotFailureMap` is monotone nondecreasing in active load `L_a \ge 0` for `q \ge 0`. -/
theorem slotFailureMap_mono_activeLoad (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L₁ L₂ q : ℝ}
    (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) (hq : 0 ≤ q) :
    slotFailureMap D ρ₀ γ_th ν L₁ q ≤ slotFailureMap D ρ₀ γ_th ν L₂ q := by
  rw [slotFailureMap_eq_one_sub_exp_mul, slotFailureMap_eq_one_sub_exp_mul]
  have hx₁ : 0 ≤ L₁ * D.avgRepetitionFactor * q :=
    mul_nonneg (mul_nonneg hL₁ D.avgRepetitionFactor_pos.le) hq
  have hx₂ : 0 ≤ L₂ * D.avgRepetitionFactor * q :=
    mul_nonneg (mul_nonneg (hL₁.trans hL) D.avgRepetitionFactor_pos.le) hq
  have hx12 : L₁ * D.avgRepetitionFactor * q ≤ L₂ * D.avgRepetitionFactor * q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL D.avgRepetitionFactor_pos.le) hq
  have hant := exp_neg_mul_slotFailureSeries_antitone hρ hγ hν hx₁ hx₂ hx12
  linarith

/-- Above `\rho_0^{-1}\gamma_{\mathrm{th}}`, increasing `\nu` at fixed active load `L_a > 0`
and `q > 0` strictly increases `slotFailureMap` whenever `1 < \gamma_{\mathrm{th}}`. -/
theorem slotFailureMap_strictMono_nu_above (D : DegreeDistribution) {ρ₀ γ_th ν₁ ν₂ : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 < γ_th) (hν₁ : ρ₀⁻¹ * γ_th ≤ ν₁) (hν : ν₁ < ν₂)
    {L_a q : ℝ} (hL : 0 < L_a) (hq : 0 < q) :
    slotFailureMap D ρ₀ γ_th ν₁ L_a q < slotFailureMap D ρ₀ γ_th ν₂ L_a q := by
  rw [slotFailureMap_def, slotFailureMap_def]
  set x := L_a * D.avgRepetitionFactor * q
  have hx_pos : 0 < x := mul_pos (mul_pos hL D.avgRepetitionFactor_pos) hq
  have hle : ∀ n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν₂ * x ^ n / (Nat.factorial n : ℝ) ≤
        intraSlotDecodingProb (n + 1) ρ₀ γ_th ν₁ * x ^ n / (Nat.factorial n : ℝ) := by
    intro n
    have hant := intraSlotDecodingProb_antitone_nu_above (Nat.succ_pos n) hρ hγ.le hν₁ hν.le
    have hpow : 0 ≤ x ^ n / (Nat.factorial n : ℝ) :=
      div_nonneg (pow_nonneg hx_pos.le n) (Nat.cast_nonneg _)
    calc
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν₂ * x ^ n / (Nat.factorial n : ℝ)
        = intraSlotDecodingProb (n + 1) ρ₀ γ_th ν₂ * (x ^ n / (Nat.factorial n : ℝ)) := by ring
      _ ≤ intraSlotDecodingProb (n + 1) ρ₀ γ_th ν₁ * (x ^ n / (Nat.factorial n : ℝ)) :=
          mul_le_mul_of_nonneg_right hant hpow
      _ = intraSlotDecodingProb (n + 1) ρ₀ γ_th ν₁ * x ^ n / (Nat.factorial n : ℝ) := by ring
  have hlt1 :
      intraSlotDecodingProb (1 + 1) ρ₀ γ_th ν₂ * x ^ 1 / (Nat.factorial 1 : ℝ) <
        intraSlotDecodingProb (1 + 1) ρ₀ γ_th ν₁ * x ^ 1 / (Nat.factorial 1 : ℝ) := by
    have hlt2 := multiUserTheta_strictly_decreases_above_threshold le_rfl hρ hγ hν₁ hν
    have hpow_pos : 0 < x ^ 1 / (Nat.factorial 1 : ℝ) := by positivity
    calc
      intraSlotDecodingProb 2 ρ₀ γ_th ν₂ * x ^ 1 / (Nat.factorial 1 : ℝ)
        = intraSlotDecodingProb 2 ρ₀ γ_th ν₂ * (x ^ 1 / (Nat.factorial 1 : ℝ)) := by ring
      _ < intraSlotDecodingProb 2 ρ₀ γ_th ν₁ * (x ^ 1 / (Nat.factorial 1 : ℝ)) :=
          mul_lt_mul_of_pos_right hlt2 hpow_pos
      _ = intraSlotDecodingProb 2 ρ₀ γ_th ν₁ * x ^ 1 / (Nat.factorial 1 : ℝ) := by ring
  have hsum_lt := Summable.tsum_lt_tsum hle hlt1
    (summable_slotFailureSeries ρ₀ γ_th ν₂ x) (summable_slotFailureSeries ρ₀ γ_th ν₁ x)
  have hexp_pos : 0 < Real.exp (-L_a * D.avgRepetitionFactor * q) := Real.exp_pos _
  linarith [mul_lt_mul_of_pos_left hsum_lt hexp_pos]

/-! ### Density evolution recursion, convergence, and inflection loads -/

/-- Density evolution slot-to-user failure probability sequence `p_i` initialized at `p_0 = f(1)`
and updated via `p_{i+1} = f(\lambda(p_i))`. -/
noncomputable def deSlotFailureSeq (D : DegreeDistribution) (ρ₀ γ_th ν L_a : ℝ) : ℕ → ℝ
  | 0 => slotFailureMap D ρ₀ γ_th ν L_a 1
  | i + 1 => slotFailureMap D ρ₀ γ_th ν L_a (D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν L_a i))

/-- Density evolution user-to-slot failure probability sequence `q_i` with `q_0 = 1` and
`q_{i+1} = \lambda(p_i)`. -/
noncomputable def deUserFailureSeq (D : DegreeDistribution) (ρ₀ γ_th ν L_a : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν L_a i)

/-- Unfolding of `deUserFailureSeq` at step `i + 1`: `q_{i+1} = \lambda(p_i)`. -/
theorem deUserFailureSeq_succ (D : DegreeDistribution) (ρ₀ γ_th ν L_a : ℝ) (i : ℕ) :
    deUserFailureSeq D ρ₀ γ_th ν L_a (i + 1) =
      D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν L_a i) := rfl

/-- Unfolding of `deSlotFailureSeq` in terms of `deUserFailureSeq`: `p_i = f(q_i)`. -/
theorem deSlotFailureSeq_eq (D : DegreeDistribution) (ρ₀ γ_th ν L_a : ℝ) (i : ℕ) :
    deSlotFailureSeq D ρ₀ γ_th ν L_a i =
      slotFailureMap D ρ₀ γ_th ν L_a (deUserFailureSeq D ρ₀ γ_th ν L_a i) := by
  cases i <;> rfl

/-- Every iterate `p_i` of `deSlotFailureSeq` lies in `[0, 1]`. -/
theorem deSlotFailureSeq_mem_Icc (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ)
    {L_a : ℝ} (hL : 0 ≤ L_a) (i : ℕ) :
    0 ≤ deSlotFailureSeq D ρ₀ γ_th ν L_a i ∧ deSlotFailureSeq D ρ₀ γ_th ν L_a i ≤ 1 := by
  induction i with
  | zero =>
    rw [deSlotFailureSeq]
    exact ⟨slotFailureMap_nonneg D ρ₀ γ_th ν hL zero_le_one,
      slotFailureMap_le_one D ρ₀ γ_th ν hL zero_le_one⟩
  | succ k ih =>
    rw [deSlotFailureSeq]
    have hq0 : 0 ≤ D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν L_a k) :=
      D.edgeDegreePoly_nonneg ih.1
    exact ⟨slotFailureMap_nonneg D ρ₀ γ_th ν hL hq0,
      slotFailureMap_le_one D ρ₀ γ_th ν hL hq0⟩

/-- `deSlotFailureSeq` is monotone nonincreasing (`p_{i+1} \le p_i`) for `L_a \ge 0`. -/
theorem deSlotFailureSeq_antitone (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L_a : ℝ} (hL : 0 ≤ L_a) :
    Antitone (deSlotFailureSeq D ρ₀ γ_th ν L_a) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  induction i with
  | zero =>
    have h0 := deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν hL 0
    have hq0 := D.edgeDegreePoly_nonneg h0.1
    have hq1 := D.edgeDegreePoly_le_one h0.1 h0.2
    exact slotFailureMap_mono D hρ hγ hν hL hq0 hq1
  | succ k ih =>
    have hk := deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν hL k
    have hk1 := deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν hL (k + 1)
    have hq_mono := D.edgeDegreePoly_mono hk1.1 ih
    exact slotFailureMap_mono D hρ hγ hν hL (D.edgeDegreePoly_nonneg hk1.1) hq_mono

/-- Asymptotic slot-to-user failure probability `p_\infty = \lim_{i \to \infty} p_i`. -/
noncomputable def deLimit (D : DegreeDistribution) (ρ₀ γ_th ν L_a : ℝ) : ℝ :=
  ⨅ i : ℕ, deSlotFailureSeq D ρ₀ γ_th ν L_a i

/-- Definitional unfolding of `deLimit`. -/
theorem deLimit_def (D : DegreeDistribution) (ρ₀ γ_th ν L_a : ℝ) :
    deLimit D ρ₀ γ_th ν L_a = ⨅ i : ℕ, deSlotFailureSeq D ρ₀ γ_th ν L_a i := rfl

/-- Monotone convergence `p_i \to p_\infty` as `i \to \infty`. -/
theorem tendsto_deSlotFailureSeq (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L_a : ℝ} (hL : 0 ≤ L_a) :
    Tendsto (deSlotFailureSeq D ρ₀ γ_th ν L_a) atTop (nhds (deLimit D ρ₀ γ_th ν L_a)) := by
  rw [deLimit_def]
  refine tendsto_atTop_ciInf (deSlotFailureSeq_antitone D hρ hγ hν hL) ?_
  refine ⟨0, Set.forall_mem_range.mpr fun i ↦ (deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν hL i).1⟩

/-- The asymptotic failure probability `p_\infty` lies in `[0, 1]`. -/
theorem deLimit_mem_Icc (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ)
    {L_a : ℝ} (hL : 0 ≤ L_a) :
    0 ≤ deLimit D ρ₀ γ_th ν L_a ∧ deLimit D ρ₀ γ_th ν L_a ≤ 1 := by
  rw [deLimit_def]
  have hbdd : BddBelow (Set.range (deSlotFailureSeq D ρ₀ γ_th ν L_a)) :=
    ⟨0, Set.forall_mem_range.mpr fun i ↦ (deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν hL i).1⟩
  refine ⟨le_ciInf fun i ↦ (deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν hL i).1,
    (ciInf_le hbdd 0).trans (deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν hL 0).2⟩

/-- Fixed-point equation `f(\lambda(p_\infty)) = p_\infty` satisfied by `p_\infty`. -/
theorem deLimit_fixedPoint (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L_a : ℝ} (hL : 0 ≤ L_a) :
    slotFailureMap D ρ₀ γ_th ν L_a (D.edgeDegreePoly (deLimit D ρ₀ γ_th ν L_a)) =
      deLimit D ρ₀ γ_th ν L_a := by
  have ht := tendsto_deSlotFailureSeq D hρ hγ hν hL
  have ht_shift :
      Tendsto (fun i ↦ deSlotFailureSeq D ρ₀ γ_th ν L_a (i + 1)) atTop
        (nhds (deLimit D ρ₀ γ_th ν L_a)) :=
    (tendsto_add_atTop_iff_nat 1).mpr ht
  have hcomp_cont : Continuous (fun p : ℝ ↦ slotFailureMap D ρ₀ γ_th ν L_a (D.edgeDegreePoly p)) :=
    (slotFailureMap_continuous D ρ₀ γ_th ν L_a).comp D.edgeDegreePoly_continuous
  have ht_comp :
      Tendsto (fun i ↦ slotFailureMap D ρ₀ γ_th ν L_a
        (D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν L_a i))) atTop
        (nhds (slotFailureMap D ρ₀ γ_th ν L_a (D.edgeDegreePoly (deLimit D ρ₀ γ_th ν L_a)))) :=
    hcomp_cont.continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique ht_comp ht_shift

/-- Monotonicity of `deLimit` with respect to active load `L_a \ge 0`. -/
theorem deLimit_mono_activeLoad (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) :
    deLimit D ρ₀ γ_th ν L₁ ≤ deLimit D ρ₀ γ_th ν L₂ := by
  have hseq : ∀ i : ℕ,
      deSlotFailureSeq D ρ₀ γ_th ν L₁ i ≤ deSlotFailureSeq D ρ₀ γ_th ν L₂ i := by
    intro i
    induction i with
    | zero =>
      exact slotFailureMap_mono_activeLoad D hρ hγ hν hL₁ hL zero_le_one
    | succ k ih =>
      rw [deSlotFailureSeq, deSlotFailureSeq]
      have hk1 := deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν hL₁ k
      have hk2 := deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν (hL₁.trans hL) k
      calc
        slotFailureMap D ρ₀ γ_th ν L₁ (D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν L₁ k))
          ≤ slotFailureMap D ρ₀ γ_th ν L₁ (D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν L₂ k)) :=
              slotFailureMap_mono D hρ hγ hν hL₁ (D.edgeDegreePoly_nonneg hk1.1)
                (D.edgeDegreePoly_mono hk1.1 ih)
        _ ≤ slotFailureMap D ρ₀ γ_th ν L₂ (D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν L₂ k)) :=
              slotFailureMap_mono_activeLoad D hρ hγ hν hL₁ hL (D.edgeDegreePoly_nonneg hk2.1)
  rw [deLimit_def, deLimit_def]
  exact ciInf_mono
    ⟨0, Set.forall_mem_range.mpr fun i ↦ (deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν hL₁ i).1⟩
    hseq

/-- If `f(\lambda(p)) < p` for all `p \in (0, 1)`, then `p_\infty = 0`. -/
theorem deLimit_eq_zero_of_contraction (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L_a : ℝ} (hL : 0 ≤ L_a)
    (hcontract : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      slotFailureMap D ρ₀ γ_th ν L_a (D.edgeDegreePoly p) < p) :
    deLimit D ρ₀ γ_th ν L_a = 0 := by
  have hmem := deLimit_mem_Icc D ρ₀ γ_th ν hL
  by_contra hne
  have hpos : 0 < deLimit D ρ₀ γ_th ν L_a := lt_of_le_of_ne hmem.1 (Ne.symm hne)
  have hfix := deLimit_fixedPoint D hρ hγ hν hL
  rcases eq_or_lt_of_le hmem.2 with h1 | hlt1
  · rw [h1, D.edgeDegreePoly_one] at hfix
    have hmid : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hhalf : slotFailureMap D ρ₀ γ_th ν L_a (D.edgeDegreePoly (1 / 2)) < 1 / 2 :=
      hcontract (1 / 2) hmid
    have hlow : 1 - intraSlotDecodingProb 1 ρ₀ γ_th ν ≤
        slotFailureMap D ρ₀ γ_th ν L_a (D.edgeDegreePoly (1 / 2)) :=
      slotFailureMap_lower_bound D hρ hγ hν hL (D.edgeDegreePoly_nonneg (by norm_num))
    have htheta1_pos : 0 < intraSlotDecodingProb 1 ρ₀ γ_th ν := by linarith
    have hf1_lt := slotFailureMap_one_lt_one D hL htheta1_pos
    linarith
  · exact (hcontract _ ⟨hpos, hlt1⟩).ne hfix

/-- Whenever `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu` and `0 \le L_a \le \bar{d}^{-1}`, density
evolution converges to zero (`p_\infty = 0`). -/
theorem deLimit_eq_zero_of_le_inv_avgRep (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) (hν1 : ρ₀⁻¹ * γ_th ≤ ν)
    {L_a : ℝ} (hL0 : 0 ≤ L_a) (hL1 : L_a * D.avgRepetitionFactor ≤ 1) :
    deLimit D ρ₀ γ_th ν L_a = 0 := by
  refine deLimit_eq_zero_of_contraction D hρ hγ hν hL0 fun p hp ↦ ?_
  have hup := slotFailureMap_le_one_sub_exp D hρ hν hν1 hL0 (D.edgeDegreePoly_nonneg hp.1.le)
  rcases eq_or_lt_of_le hL0 with rfl | hL_pos
  · simp only [neg_zero, zero_mul, Real.exp_zero, sub_self] at hup
    linarith [hp.1]
  · set x := L_a * D.avgRepetitionFactor * D.edgeDegreePoly p
    have hx_pos : 0 < x := mul_pos (mul_pos hL_pos D.avgRepetitionFactor_pos)
      (D.edgeDegreePoly_pos_of_pos hp.1)
    have hexp : 1 - x < Real.exp (-x) := by
      have h1 := Real.add_one_lt_exp (neg_ne_zero.mpr hx_pos.ne')
      linarith
    have hx_le_lam : x ≤ D.edgeDegreePoly p := by
      calc
        L_a * D.avgRepetitionFactor * D.edgeDegreePoly p
          ≤ 1 * D.edgeDegreePoly p :=
              mul_le_mul_of_nonneg_right hL1 (D.edgeDegreePoly_nonneg hp.1.le)
        _ = D.edgeDegreePoly p := one_mul _
    have hlam_le_p : D.edgeDegreePoly p ≤ p := D.edgeDegreePoly_le_self hp.1.le hp.2.le
    have hx_neg_eq : -L_a * D.avgRepetitionFactor * D.edgeDegreePoly p = -x := by
      dsimp only [x]
      ring
    rw [hx_neg_eq] at hup
    linarith

private lemma exp_neg_mul_slotFailureSeries_le_half {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {x : ℝ} (hx : 16 ≤ x) :
    Real.exp (-x) * slotFailureSeries ρ₀ γ_th ν x ≤ 1 / 2 := by
  have hx0 : 0 ≤ x := by linarith
  let α : ℝ := (1 + γ_th)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (by linarith)
  have hα_le : α ≤ 1 / 2 := by
    dsimp only [α]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  let u : ℕ → ℝ := fun n ↦ (α * x) ^ n / (Nat.factorial n : ℝ)
  let v : ℕ → ℝ := fun n ↦ (n : ℝ) * ((α * x) ^ n / (Nat.factorial n : ℝ))
  have hu_sum : Summable u := Real.summable_pow_div_factorial (α * x)
  have heq_v : (fun n : ℕ ↦ v (n + 1)) = fun n : ℕ ↦ (α * x) * u n := by
    funext n
    dsimp only [v, u]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hnf : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hnf]
  have hv_sum_shift : Summable (fun n : ℕ ↦ v (n + 1)) := by
    rw [heq_v]
    exact hu_sum.mul_left (α * x)
  have hv_sum : Summable v := (summable_nat_add_iff 1).mp hv_sum_shift
  have hterm_le : ∀ n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ) ≤ u n + v n := by
    intro n
    have hgeom := intraSlotDecodingProb_le_geom (Nat.succ_pos n) hρ hγ hν
    have hpow : 0 ≤ x ^ n / (Nat.factorial n : ℝ) :=
      div_nonneg (pow_nonneg hx0 n) (Nat.cast_nonneg _)
    calc
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)
        = intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * (x ^ n / (Nat.factorial n : ℝ)) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * α ^ n * (x ^ n / (Nat.factorial n : ℝ)) :=
          mul_le_mul_of_nonneg_right hgeom hpow
      _ = ((n : ℝ) + 1) * ((α * x) ^ n / (Nat.factorial n : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one, mul_pow]
          ring
      _ = u n + v n := by
          dsimp only [u, v]
          ring
  have hu_tsum : (∑' n : ℕ, u n) = Real.exp (α * x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hv_tsum : (∑' n : ℕ, v n) = (α * x) * Real.exp (α * x) := by
    rw [tsum_eq_zero_add' hv_sum_shift]
    have hv0 : v 0 = 0 := by simp [v]
    rw [hv0, zero_add, heq_v, tsum_mul_left, hu_tsum]
  have hser_le : slotFailureSeries ρ₀ γ_th ν x ≤ (1 + α * x) * Real.exp (α * x) := by
    rw [slotFailureSeries]
    calc
      ∑' n : ℕ, intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)
        ≤ ∑' n : ℕ, (u n + v n) :=
            Summable.tsum_le_tsum hterm_le (summable_slotFailureSeries ρ₀ γ_th ν x)
              (hu_sum.add hv_sum)
      _ = (∑' n : ℕ, u n) + (∑' n : ℕ, v n) := hu_sum.tsum_add hv_sum
      _ = Real.exp (α * x) + (α * x) * Real.exp (α * x) := by rw [hu_tsum, hv_tsum]
      _ = (1 + α * x) * Real.exp (α * x) := by ring
  have hexp_le : Real.exp (-x) * Real.exp (α * x) ≤ Real.exp (-(x / 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hmul : α * x ≤ x / 2 := by nlinarith
    linarith
  have h1x_le : 1 + α * x ≤ 1 + x := by nlinarith
  have hprod1 : Real.exp (-x) * slotFailureSeries ρ₀ γ_th ν x ≤
      (1 + x) * Real.exp (-(x / 2)) := by
    calc
      Real.exp (-x) * slotFailureSeries ρ₀ γ_th ν x
        ≤ Real.exp (-x) * ((1 + α * x) * Real.exp (α * x)) :=
            mul_le_mul_of_nonneg_left hser_le (Real.exp_pos _).le
      _ = (1 + α * x) * (Real.exp (-x) * Real.exp (α * x)) := by ring
      _ ≤ (1 + x) * Real.exp (-(x / 2)) :=
            mul_le_mul h1x_le hexp_le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (by linarith)
  have hexp_half : 2 * (1 + x) ≤ Real.exp (x / 2) := by
    set t : ℝ := x / 8
    have ht : 2 ≤ t := by dsimp only [t]; linarith
    have hbase : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hpow4 : (1 + t) ^ 4 ≤ (Real.exp t) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hbase 4
    have hexp4 : (Real.exp t) ^ 4 = Real.exp (x / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [t]
      ring
    have hpoly : 2 * (1 + x) ≤ (1 + t) ^ 4 := by
      have hx8 : x = 8 * t := by dsimp only [t]; ring
      rw [hx8]
      nlinarith [sq_nonneg t]
    linarith
  have hdiv_le : (1 + x) * Real.exp (-(x / 2)) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    calc
      (1 + x) * (Real.exp (x / 2))⁻¹
        = (1 + x) / Real.exp (x / 2) := by ring
      _ ≤ (1 + x) / (2 * (1 + x)) := by gcongr
      _ = 1 / 2 := by
          have hne : 1 + x ≠ 0 := by linarith
          field_simp [hne]
  exact hprod1.trans hdiv_le

/-- For sufficiently large active load (`16 / (\bar{d} \lambda(1/2)) \le L_a`), density evolution
converges to a strictly positive failure probability `1 / 2 \le p_\infty`. -/
theorem exists_pos_deLimit_of_large_activeLoad (D : DegreeDistribution) {ρ₀ γ_th ν L_a : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν)
    (hL : 16 / (D.avgRepetitionFactor * D.edgeDegreePoly (1 / 2)) ≤ L_a) :
    1 / 2 ≤ deLimit D ρ₀ γ_th ν L_a := by
  have hd_pos : 0 < D.avgRepetitionFactor := D.avgRepetitionFactor_pos
  have hlam_pos : 0 < D.edgeDegreePoly (1 / 2) := D.edgeDegreePoly_pos_of_pos (by norm_num)
  have hden_pos : 0 < D.avgRepetitionFactor * D.edgeDegreePoly (1 / 2) :=
    mul_pos hd_pos hlam_pos
  have hL_pos : 0 < L_a := lt_of_lt_of_le (div_pos (by norm_num) hden_pos) hL
  have hx_ge : 16 ≤ L_a * (D.avgRepetitionFactor * D.edgeDegreePoly (1 / 2)) :=
    (div_le_iff₀ hden_pos).mp hL
  have hseq_ge : ∀ i : ℕ, 1 / 2 ≤ deSlotFailureSeq D ρ₀ γ_th ν L_a i := by
    intro i
    induction i with
    | zero =>
      rw [deSlotFailureSeq, slotFailureMap_eq_one_sub_exp_mul]
      have hlam_le1 : D.edgeDegreePoly (1 / 2) ≤ 1 :=
        D.edgeDegreePoly_le_one (by norm_num) (by norm_num)
      have hx_ge1 : 16 ≤ L_a * D.avgRepetitionFactor * 1 := by nlinarith
      linarith [exp_neg_mul_slotFailureSeries_le_half hρ hγ hν hx_ge1]
    | succ k ih =>
      rw [deSlotFailureSeq, slotFailureMap_eq_one_sub_exp_mul]
      have hlam_mono : D.edgeDegreePoly (1 / 2) ≤
          D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν L_a k) :=
        D.edgeDegreePoly_mono (by norm_num) ih
      have hx_ge_k : 16 ≤ L_a * D.avgRepetitionFactor *
          D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν L_a k) := by nlinarith
      linarith [exp_neg_mul_slotFailureSeries_le_half hρ hγ hν hx_ge_k]
  rw [deLimit_def]
  exact le_ciInf hseq_ge

/-! ### Asymptotic performance: active load, PLR, and throughput (Eqs. (6)--(8)) -/

/-- Asymptotic active load `L_a = L \bar{\mathrm{F}}(\nu) = L \exp(-\nu)`. -/
noncomputable def asymptoticActiveLoad (ν L : ℝ) : ℝ :=
  L * Real.exp (-ν)

/-- Definitional unfolding of `asymptoticActiveLoad`. -/
theorem asymptoticActiveLoad_def (ν L : ℝ) :
    asymptoticActiveLoad ν L = L * Real.exp (-ν) := rfl

/-- Asymptotic packet loss rate of active users
`\mathsf{PLR}_a = \phi(p_\infty) = \sum_{d=2}^{d_{\max}} \phi_d p_\infty^d`. -/
noncomputable def asymptoticActivePLR (D : DegreeDistribution) (ρ₀ γ_th ν L_a : ℝ) : ℝ :=
  D.nodeDegreePoly (deLimit D ρ₀ γ_th ν L_a)

/-- Definitional unfolding of `asymptoticActivePLR`. -/
theorem asymptoticActivePLR_def (D : DegreeDistribution) (ρ₀ γ_th ν L_a : ℝ) :
    asymptoticActivePLR D ρ₀ γ_th ν L_a = D.nodeDegreePoly (deLimit D ρ₀ γ_th ν L_a) := rfl

/-- `asymptoticActivePLR` is nonnegative for `0 \le L_a`. -/
theorem asymptoticActivePLR_nonneg (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ)
    {L_a : ℝ} (hL : 0 ≤ L_a) :
    0 ≤ asymptoticActivePLR D ρ₀ γ_th ν L_a :=
  D.nodeDegreePoly_nonneg (deLimit_mem_Icc D ρ₀ γ_th ν hL).1

/-- `asymptoticActivePLR` is at most `1` for `0 \le L_a`. -/
theorem asymptoticActivePLR_le_one (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ)
    {L_a : ℝ} (hL : 0 ≤ L_a) :
    asymptoticActivePLR D ρ₀ γ_th ν L_a ≤ 1 :=
  D.nodeDegreePoly_le_one (deLimit_mem_Icc D ρ₀ γ_th ν hL).1
    (deLimit_mem_Icc D ρ₀ γ_th ν hL).2

/-- `asymptoticActivePLR` is monotone nondecreasing in active load `L_a \ge 0`. -/
theorem asymptoticActivePLR_mono_activeLoad (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) :
    asymptoticActivePLR D ρ₀ γ_th ν L₁ ≤ asymptoticActivePLR D ρ₀ γ_th ν L₂ :=
  D.nodeDegreePoly_mono (deLimit_mem_Icc D ρ₀ γ_th ν hL₁).1
    (deLimit_mono_activeLoad D hρ hγ hν hL₁ hL)

/-- For `0 \le L_a`, `\mathsf{PLR}_a = 0` if and only if `p_\infty = 0`. -/
theorem asymptoticActivePLR_eq_zero_iff_deLimit_eq_zero (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ)
    {L_a : ℝ} (hL : 0 ≤ L_a) :
    asymptoticActivePLR D ρ₀ γ_th ν L_a = 0 ↔ deLimit D ρ₀ γ_th ν L_a = 0 := by
  rw [asymptoticActivePLR_def]
  constructor
  · intro hzero
    by_contra hp_ne
    have hp_pos : 0 < deLimit D ρ₀ γ_th ν L_a :=
      lt_of_le_of_ne (deLimit_mem_Icc D ρ₀ γ_th ν hL).1 (Ne.symm hp_ne)
    exact (D.nodeDegreePoly_pos_of_pos hp_pos).ne' hzero
  · intro hp0
    rw [hp0, D.nodeDegreePoly_zero]

/-- For `0 < \rho_0`, `0 \le \nu`, and `0 \le L_a`, the density evolution limit satisfies
`p_\infty < 1`. -/
theorem deLimit_lt_one (D : DegreeDistribution) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (γ_th : ℝ) {ν : ℝ}
    (hν : 0 ≤ ν) {L_a : ℝ} (hL : 0 ≤ L_a) :
    deLimit D ρ₀ γ_th ν L_a < 1 := by
  have htheta1_pos : 0 < intraSlotDecodingProb 1 ρ₀ γ_th ν := by
    rw [intraSlotDecodingProb_one hρ γ_th hν]
    split_ifs
    · exact Real.exp_pos _
    · exact zero_lt_one
  have hbdd : BddBelow (Set.range (deSlotFailureSeq D ρ₀ γ_th ν L_a)) :=
    ⟨0, Set.forall_mem_range.mpr fun i ↦ (deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν hL i).1⟩
  have hle0 : deLimit D ρ₀ γ_th ν L_a ≤ slotFailureMap D ρ₀ γ_th ν L_a 1 := by
    rw [deLimit_def]
    exact ciInf_le hbdd 0
  exact lt_of_le_of_lt hle0 (slotFailureMap_one_lt_one D hL htheta1_pos)

/-- For `0 < \rho_0`, `0 \le \nu`, and `0 \le L_a`, `\mathsf{PLR}_a < 1`. -/
theorem asymptoticActivePLR_lt_one (D : DegreeDistribution) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (γ_th : ℝ)
    {ν : ℝ} (hν : 0 ≤ ν) {L_a : ℝ} (hL : 0 ≤ L_a) :
    asymptoticActivePLR D ρ₀ γ_th ν L_a < 1 := by
  have hp_mem := deLimit_mem_Icc D ρ₀ γ_th ν hL
  have hp_lt1 := deLimit_lt_one D hρ γ_th hν hL
  obtain ⟨d₀, hd₀, hd₀_pos⟩ := D.exists_pos_phi
  have hd₀_ne0 : d₀ ≠ 0 := by
    have := (Finset.mem_Icc.mp hd₀).1
    omega
  rw [asymptoticActivePLR_def, DegreeDistribution.nodeDegreePoly_def, ← D.phi_sum_eq_one]
  refine Finset.sum_lt_sum (fun d _ ↦ ?_) ⟨d₀, hd₀, ?_⟩
  · have hpow : (deLimit D ρ₀ γ_th ν L_a) ^ d ≤ 1 := pow_le_one₀ hp_mem.1 hp_lt1.le
    calc
      D.phi d * (deLimit D ρ₀ γ_th ν L_a) ^ d ≤ D.phi d * 1 :=
        mul_le_mul_of_nonneg_left hpow (D.phi_nonneg d)
      _ = D.phi d := mul_one _
  · have hpow : (deLimit D ρ₀ γ_th ν L_a) ^ d₀ < 1 := pow_lt_one₀ hp_mem.1 hp_lt1 hd₀_ne0
    exact (mul_lt_mul_of_pos_left hpow hd₀_pos).trans_eq (mul_one _)

/-- Asymptotic effective system packet loss rate
`\mathsf{PLR} = \mathrm{F}(\nu) + \bar{\mathrm{F}}(\nu)\mathsf{PLR}_a
= (1 - \exp(-\nu)) + \exp(-\nu)\mathsf{PLR}_a`. -/
noncomputable def asymptoticSystemPLR (D : DegreeDistribution) (ρ₀ γ_th ν L : ℝ) : ℝ :=
  (1 - Real.exp (-ν)) + Real.exp (-ν) * asymptoticActivePLR D ρ₀ γ_th ν (asymptoticActiveLoad ν L)

/-- Definitional unfolding of `asymptoticSystemPLR`. -/
theorem asymptoticSystemPLR_def (D : DegreeDistribution) (ρ₀ γ_th ν L : ℝ) :
    asymptoticSystemPLR D ρ₀ γ_th ν L =
      (1 - Real.exp (-ν)) +
        Real.exp (-ν) * asymptoticActivePLR D ρ₀ γ_th ν (asymptoticActiveLoad ν L) := rfl

/-- Asymptotic system throughput `\mathcal{T} = L(1 - \mathsf{PLR})`. -/
noncomputable def asymptoticThroughput (D : DegreeDistribution) (ρ₀ γ_th ν L : ℝ) : ℝ :=
  L * (1 - asymptoticSystemPLR D ρ₀ γ_th ν L)

/-- Definitional unfolding of `asymptoticThroughput`. -/
theorem asymptoticThroughput_def (D : DegreeDistribution) (ρ₀ γ_th ν L : ℝ) :
    asymptoticThroughput D ρ₀ γ_th ν L = L * (1 - asymptoticSystemPLR D ρ₀ γ_th ν L) := rfl

/-- Equivalence `\mathcal{T} = L(1 - \mathsf{PLR}) = L_a(1 - \mathsf{PLR}_a)`. -/
theorem asymptoticThroughput_eq_activeLoad_mul (D : DegreeDistribution) (ρ₀ γ_th ν L : ℝ) :
    asymptoticThroughput D ρ₀ γ_th ν L =
      asymptoticActiveLoad ν L *
        (1 - asymptoticActivePLR D ρ₀ γ_th ν (asymptoticActiveLoad ν L)) := by
  rw [asymptoticThroughput_def, asymptoticSystemPLR_def, asymptoticActiveLoad_def]
  ring

/-- Lower bound `\mathsf{PLR} \ge \mathrm{F}(\nu) = 1 - \exp(-\nu)` for `0 \le L`. -/
theorem one_sub_exp_le_asymptoticSystemPLR (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ)
    {L : ℝ} (hL : 0 ≤ L) :
    1 - Real.exp (-ν) ≤ asymptoticSystemPLR D ρ₀ γ_th ν L := by
  rw [asymptoticSystemPLR_def]
  have hLa : 0 ≤ asymptoticActiveLoad ν L := mul_nonneg hL (Real.exp_pos _).le
  have hmul : 0 ≤ Real.exp (-ν) * asymptoticActivePLR D ρ₀ γ_th ν (asymptoticActiveLoad ν L) :=
    mul_nonneg (Real.exp_pos _).le (asymptoticActivePLR_nonneg D ρ₀ γ_th ν hLa)
  linarith

/-- Upper bound `\mathcal{T} \le L \bar{\mathrm{F}}(\nu) = L_a` for `0 \le L`. -/
theorem asymptoticThroughput_le_activeLoad (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ)
    {L : ℝ} (hL : 0 ≤ L) :
    asymptoticThroughput D ρ₀ γ_th ν L ≤ asymptoticActiveLoad ν L := by
  rw [asymptoticThroughput_eq_activeLoad_mul]
  have hLa : 0 ≤ asymptoticActiveLoad ν L := mul_nonneg hL (Real.exp_pos _).le
  have hplr_nn := asymptoticActivePLR_nonneg D ρ₀ γ_th ν hLa
  have hsub : 1 - asymptoticActivePLR D ρ₀ γ_th ν (asymptoticActiveLoad ν L) ≤ 1 := by linarith
  calc
    asymptoticActiveLoad ν L * (1 - asymptoticActivePLR D ρ₀ γ_th ν (asymptoticActiveLoad ν L))
      ≤ asymptoticActiveLoad ν L * 1 := mul_le_mul_of_nonneg_left hsub hLa
    _ = asymptoticActiveLoad ν L := mul_one _

/-! ### Active and system inflection loads `L_a^*` and `L^*` (lines 311--315) -/

/-- Set of nonnegative active loads achieving zero asymptotic active packet loss rate:
`\{L_a \ge 0 \mid \mathsf{PLR}_a(D, \rho_0, \gamma_{\mathrm{th}}, \nu, L_a) = 0\}`. -/
noncomputable def zeroActivePLRSet (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ) : Set ℝ :=
  {L_a : ℝ | 0 ≤ L_a ∧ asymptoticActivePLR D ρ₀ γ_th ν L_a = 0}

/-- Definitional unfolding of `zeroActivePLRSet`. -/
theorem zeroActivePLRSet_def (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ) :
    zeroActivePLRSet D ρ₀ γ_th ν =
      {L_a : ℝ | 0 ≤ L_a ∧ asymptoticActivePLR D ρ₀ γ_th ν L_a = 0} := rfl

/-- Active inflection load `L_a^*` defined as the supremum of active loads `L_a \ge 0` with
`\mathsf{PLR}_a = 0`. -/
noncomputable def activeInflectionLoad (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ) : ℝ :=
  sSup (zeroActivePLRSet D ρ₀ γ_th ν)

/-- Definitional unfolding of `activeInflectionLoad`. -/
theorem activeInflectionLoad_def (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ) :
    activeInflectionLoad D ρ₀ γ_th ν = sSup (zeroActivePLRSet D ρ₀ γ_th ν) := rfl

/-- System inflection load `L^* = L_a^* / \bar{\mathrm{F}}(\nu) = L_a^* / \exp(-\nu)`. -/
noncomputable def systemInflectionLoad (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ) : ℝ :=
  activeInflectionLoad D ρ₀ γ_th ν / Real.exp (-ν)

/-- Definitional unfolding of `systemInflectionLoad`. -/
theorem systemInflectionLoad_def (D : DegreeDistribution) (ρ₀ γ_th ν : ℝ) :
    systemInflectionLoad D ρ₀ γ_th ν =
      activeInflectionLoad D ρ₀ γ_th ν / Real.exp (-ν) := rfl

/-- For every degree distribution `D`, `0 < \rho_0`, `1 \le \gamma_{\mathrm{th}}`, and `0 \le \nu`,
`zeroActivePLRSet D \rho_0 \gamma_{\mathrm{th}} \nu` is bounded above. -/
theorem bddAbove_zeroActivePLRSet (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) :
    BddAbove (zeroActivePLRSet D ρ₀ γ_th ν) := by
  refine ⟨16 / (D.avgRepetitionFactor * D.edgeDegreePoly (1 / 2)), fun L_a hL_mem ↦ ?_⟩
  rcases hL_mem with ⟨hL0, hplr0⟩
  by_contra hnot
  have hgt : 16 / (D.avgRepetitionFactor * D.edgeDegreePoly (1 / 2)) ≤ L_a := (not_le.mp hnot).le
  have hp_ge := exists_pos_deLimit_of_large_activeLoad D hρ hγ hν hgt
  have hp_pos : 0 < deLimit D ρ₀ γ_th ν L_a := by linarith
  exact hp_pos.ne' ((asymptoticActivePLR_eq_zero_iff_deLimit_eq_zero D ρ₀ γ_th ν hL0).mp hplr0)

/-- When `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu`, the active inflection load satisfies
`\bar{d}^{-1} \le L_a^*`. -/
theorem inv_avgRepetitionFactor_le_activeInflectionLoad (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) (hν1 : ρ₀⁻¹ * γ_th ≤ ν) :
    (D.avgRepetitionFactor)⁻¹ ≤ activeInflectionLoad D ρ₀ γ_th ν := by
  have hd_pos : 0 < D.avgRepetitionFactor := D.avgRepetitionFactor_pos
  have hmem : (D.avgRepetitionFactor)⁻¹ ∈ zeroActivePLRSet D ρ₀ γ_th ν := by
    refine ⟨inv_nonneg.mpr hd_pos.le, ?_⟩
    have hmul1 : (D.avgRepetitionFactor)⁻¹ * D.avgRepetitionFactor ≤ 1 :=
      (inv_mul_cancel₀ hd_pos.ne').le
    have hp0 := deLimit_eq_zero_of_le_inv_avgRep D hρ hγ hν hν1 (inv_nonneg.mpr hd_pos.le) hmul1
    rw [asymptoticActivePLR_def, hp0, D.nodeDegreePoly_zero]
  rw [activeInflectionLoad_def]
  exact le_csSup (bddAbove_zeroActivePLRSet D hρ hγ hν) hmem

/-- When `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu`, both `L_a^* > 0` and `L^* > 0`. -/
theorem activeInflectionLoad_pos_of_le (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) (hν1 : ρ₀⁻¹ * γ_th ≤ ν) :
    0 < activeInflectionLoad D ρ₀ γ_th ν ∧ 0 < systemInflectionLoad D ρ₀ γ_th ν := by
  have hpos_a : 0 < activeInflectionLoad D ρ₀ γ_th ν :=
    lt_of_lt_of_le (inv_pos.mpr D.avgRepetitionFactor_pos)
      (inv_avgRepetitionFactor_le_activeInflectionLoad D hρ hγ hν hν1)
  rw [systemInflectionLoad_def]
  exact ⟨hpos_a, div_pos hpos_a (Real.exp_pos _)⟩

/-- Whenever `0 \le L_a < L_a^*`, density evolution converges to `p_\infty = 0`. -/
theorem deLimit_eq_zero_of_lt_activeInflectionLoad (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L_a : ℝ} (hL0 : 0 ≤ L_a)
    (hL_lt : L_a < activeInflectionLoad D ρ₀ γ_th ν) :
    deLimit D ρ₀ γ_th ν L_a = 0 := by
  have hne : (zeroActivePLRSet D ρ₀ γ_th ν).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsup0 : activeInflectionLoad D ρ₀ γ_th ν = 0 := by
      rw [activeInflectionLoad_def, hemp, Real.sSup_empty]
    linarith
  rw [activeInflectionLoad_def] at hL_lt
  obtain ⟨L₁, ⟨hL₁_0, hL₁_plr⟩, hLa_L1⟩ := exists_lt_of_lt_csSup hne hL_lt
  have hp1_0 : deLimit D ρ₀ γ_th ν L₁ = 0 :=
    (asymptoticActivePLR_eq_zero_iff_deLimit_eq_zero D ρ₀ γ_th ν hL₁_0).mp hL₁_plr
  have hmono := deLimit_mono_activeLoad D hρ hγ hν hL0 hLa_L1.le
  have hp0 := (deLimit_mem_Icc D ρ₀ γ_th ν hL0).1
  linarith

/-- Whenever `0 \le L_a < L_a^*`, the asymptotic active packet loss rate vanishes:
`\mathsf{PLR}_a = 0`. -/
theorem asymptoticActivePLR_eq_zero_of_lt_activeInflectionLoad (D : DegreeDistribution)
    {ρ₀ γ_th ν : ℝ} (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L_a : ℝ} (hL0 : 0 ≤ L_a)
    (hL_lt : L_a < activeInflectionLoad D ρ₀ γ_th ν) :
    asymptoticActivePLR D ρ₀ γ_th ν L_a = 0 :=
  (asymptoticActivePLR_eq_zero_iff_deLimit_eq_zero D ρ₀ γ_th ν hL0).mpr
    (deLimit_eq_zero_of_lt_activeInflectionLoad D hρ hγ hν hL0 hL_lt)

/-- Whenever `0 \le L < L^*`, the asymptotic system packet loss rate equals `\mathrm{F}(\nu)`:
`\mathsf{PLR} = 1 - \exp(-\nu)`. -/
theorem asymptoticSystemPLR_eq_of_lt_systemInflectionLoad (D : DegreeDistribution)
    {ρ₀ γ_th ν : ℝ} (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L : ℝ} (hL0 : 0 ≤ L)
    (hL_lt : L < systemInflectionLoad D ρ₀ γ_th ν) :
    asymptoticSystemPLR D ρ₀ γ_th ν L = 1 - Real.exp (-ν) := by
  rw [systemInflectionLoad_def, lt_div_iff₀ (Real.exp_pos _)] at hL_lt
  have hLa0 : 0 ≤ asymptoticActiveLoad ν L := mul_nonneg hL0 (Real.exp_pos _).le
  have hLa_lt : asymptoticActiveLoad ν L < activeInflectionLoad D ρ₀ γ_th ν := by
    rw [asymptoticActiveLoad_def]
    exact hL_lt
  have hplr0 := asymptoticActivePLR_eq_zero_of_lt_activeInflectionLoad D hρ hγ hν hLa0 hLa_lt
  rw [asymptoticSystemPLR_def, hplr0, mul_zero, add_zero]

/-- Whenever `0 \le L < L^*`, the asymptotic throughput achieves the full uncensored load:
`\mathcal{T} = L \bar{\mathrm{F}}(\nu) = L_a`. -/
theorem asymptoticThroughput_eq_of_lt_systemInflectionLoad (D : DegreeDistribution)
    {ρ₀ γ_th ν : ℝ} (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L : ℝ} (hL0 : 0 ≤ L)
    (hL_lt : L < systemInflectionLoad D ρ₀ γ_th ν) :
    asymptoticThroughput D ρ₀ γ_th ν L = asymptoticActiveLoad ν L := by
  have hplr := asymptoticSystemPLR_eq_of_lt_systemInflectionLoad D hρ hγ hν hL0 hL_lt
  rw [asymptoticThroughput_def, hplr, asymptoticActiveLoad_def]
  ring

/-- Whenever `L_a^* < L_a` and `0 \le L_a`, the asymptotic active packet loss rate is strictly
positive (`0 < \mathsf{PLR}_a`). -/
theorem asymptoticActivePLR_pos_of_activeInflectionLoad_lt (D : DegreeDistribution)
    {ρ₀ γ_th ν : ℝ} (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L_a : ℝ} (hL0 : 0 ≤ L_a)
    (hL_gt : activeInflectionLoad D ρ₀ γ_th ν < L_a) :
    0 < asymptoticActivePLR D ρ₀ γ_th ν L_a := by
  have hne : asymptoticActivePLR D ρ₀ γ_th ν L_a ≠ 0 := by
    intro hzero
    have hmem : L_a ∈ zeroActivePLRSet D ρ₀ γ_th ν := ⟨hL0, hzero⟩
    have hle := le_csSup (bddAbove_zeroActivePLRSet D hρ hγ hν) hmem
    rw [← activeInflectionLoad_def] at hle
    linarith
  exact lt_of_le_of_ne (asymptoticActivePLR_nonneg D ρ₀ γ_th ν hL0) (Ne.symm hne)

/-- Whenever `L^* < L` and `0 < L`, the asymptotic throughput is strictly below `L_a`:
`\mathcal{T} < L_a`. -/
theorem asymptoticThroughput_lt_activeLoad_of_activeInflectionLoad_lt (D : DegreeDistribution)
    {ρ₀ γ_th ν : ℝ} (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) {L : ℝ} (hL0 : 0 < L)
    (hL_gt : systemInflectionLoad D ρ₀ γ_th ν < L) :
    asymptoticThroughput D ρ₀ γ_th ν L < asymptoticActiveLoad ν L := by
  rw [systemInflectionLoad_def, div_lt_iff₀ (Real.exp_pos _)] at hL_gt
  have hLa_pos : 0 < asymptoticActiveLoad ν L := mul_pos hL0 (Real.exp_pos _)
  have hplr_pos : 0 < asymptoticActivePLR D ρ₀ γ_th ν (asymptoticActiveLoad ν L) :=
    asymptoticActivePLR_pos_of_activeInflectionLoad_lt D hρ hγ hν hLa_pos.le hL_gt
  rw [asymptoticThroughput_eq_activeLoad_mul]
  have hsub : 1 - asymptoticActivePLR D ρ₀ γ_th ν (asymptoticActiveLoad ν L) < 1 := by linarith
  calc
    asymptoticActiveLoad ν L * (1 - asymptoticActivePLR D ρ₀ γ_th ν (asymptoticActiveLoad ν L))
      < asymptoticActiveLoad ν L * 1 := mul_lt_mul_of_pos_left hsub hLa_pos
    _ = asymptoticActiveLoad ν L := mul_one _

/-! ### Below-threshold positive active PLR for `0 \le \nu < \rho_0^{-1}\gamma_{\mathrm{th}}` -/

/-- Whenever `0 \le \nu < \rho_0^{-1}\gamma_{\mathrm{th}}`, `\theta_1(\nu) < 1` so density
evolution stays strictly bounded away from zero for every `L_a \ge 0`:
`1 - \exp(\nu - \rho_0^{-1}\gamma_{\mathrm{th}}) \le p_\infty` and `0 < p_\infty`. -/
theorem deLimit_pos_of_nu_lt (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) (hν_lt : ν < ρ₀⁻¹ * γ_th)
    {L_a : ℝ} (hL : 0 ≤ L_a) :
    1 - Real.exp (ν - ρ₀⁻¹ * γ_th) ≤ deLimit D ρ₀ γ_th ν L_a ∧
      0 < deLimit D ρ₀ γ_th ν L_a := by
  have htheta1 : intraSlotDecodingProb 1 ρ₀ γ_th ν = Real.exp (ν - ρ₀⁻¹ * γ_th) := by
    rw [intraSlotDecodingProb_one hρ γ_th hν, ite_eq_left hν_lt.le]
  have hq_nn : ∀ i : ℕ, 0 ≤ deUserFailureSeq D ρ₀ γ_th ν L_a i := by
    intro i
    cases i with
    | zero => exact zero_le_one
    | succ m => exact D.edgeDegreePoly_nonneg (deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν hL m).1
  have hlb : 1 - Real.exp (ν - ρ₀⁻¹ * γ_th) ≤ deLimit D ρ₀ γ_th ν L_a := by
    rw [← htheta1, deLimit_def]
    refine le_ciInf fun i ↦ ?_
    rw [deSlotFailureSeq_eq]
    exact slotFailureMap_lower_bound D hρ hγ hν hL (hq_nn i)
  have hexp_lt : Real.exp (ν - ρ₀⁻¹ * γ_th) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact ⟨hlb, by linarith⟩

/-- Whenever `0 \le \nu < \rho_0^{-1}\gamma_{\mathrm{th}}`, the asymptotic active packet loss rate
is strictly positive for every `L_a \ge 0`, refuting zero active PLR below the inflection load. -/
theorem asymptoticActivePLR_pos_of_nu_lt (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) (hν_lt : ν < ρ₀⁻¹ * γ_th)
    {L_a : ℝ} (hL : 0 ≤ L_a) :
    0 < asymptoticActivePLR D ρ₀ γ_th ν L_a := by
  rw [asymptoticActivePLR_def]
  exact D.nodeDegreePoly_pos_of_pos (deLimit_pos_of_nu_lt D hρ hγ hν hν_lt hL).2

/-- When `0 \le \nu < \rho_0^{-1}\gamma_{\mathrm{th}}`, the set of zero-active-PLR loads is
empty (`L_a^* = 0`). -/
theorem zeroActivePLRSet_eq_empty_of_nu_lt (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) (hν_lt : ν < ρ₀⁻¹ * γ_th) :
    zeroActivePLRSet D ρ₀ γ_th ν = ∅ := by
  ext L_a
  simp only [zeroActivePLRSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hL0
  exact (asymptoticActivePLR_pos_of_nu_lt D hρ hγ hν hν_lt hL0).ne'

/-- When `0 \le \nu < \rho_0^{-1}\gamma_{\mathrm{th}}`, `activeInflectionLoad = 0`. -/
theorem activeInflectionLoad_eq_zero_of_nu_lt (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) (hν_lt : ν < ρ₀⁻¹ * γ_th) :
    activeInflectionLoad D ρ₀ γ_th ν = 0 := by
  rw [activeInflectionLoad_def, zeroActivePLRSet_eq_empty_of_nu_lt D hρ hγ hν hν_lt,
    Real.sSup_empty]

/-- When `0 \le \nu < \rho_0^{-1}\gamma_{\mathrm{th}}` and `0 < L`, asymptotic throughput is
strictly less than `L_a`: `\mathcal{T} < L_a`. -/
theorem asymptoticThroughput_lt_activeLoad_of_nu_lt (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) (hν_lt : ν < ρ₀⁻¹ * γ_th)
    {L : ℝ} (hL : 0 < L) :
    asymptoticThroughput D ρ₀ γ_th ν L < asymptoticActiveLoad ν L := by
  have hLa_pos : 0 < asymptoticActiveLoad ν L := mul_pos hL (Real.exp_pos _)
  have hplr_pos : 0 < asymptoticActivePLR D ρ₀ γ_th ν (asymptoticActiveLoad ν L) :=
    asymptoticActivePLR_pos_of_nu_lt D hρ hγ hν hν_lt hLa_pos.le
  rw [asymptoticThroughput_eq_activeLoad_mul]
  have hsub : 1 - asymptoticActivePLR D ρ₀ γ_th ν (asymptoticActiveLoad ν L) < 1 := by linarith
  calc
    asymptoticActiveLoad ν L * (1 - asymptoticActivePLR D ρ₀ γ_th ν (asymptoticActiveLoad ν L))
      < asymptoticActiveLoad ν L * 1 := mul_lt_mul_of_pos_left hsub hLa_pos
    _ = asymptoticActiveLoad ν L := mul_one _

end Papers.arxiv_2302_12489
