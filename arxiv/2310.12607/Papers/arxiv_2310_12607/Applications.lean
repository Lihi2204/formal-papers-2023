module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank, "Moment Generating Stirling
   Numbers of the first kind and Applications", arXiv:2310.12607,
   https://arxiv.org/abs/2310.12607. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.DiscretePhaseType.Basic
public import PaperLib.Probability.Distributions.DiscretePhaseType.Moments
public import Papers.arxiv_2310_12607.Basic

import Papers.arxiv_2310_12607.Inversion
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Moment Generating Stirling Numbers of the First Kind: Probabilistic Applications

This module formalizes Section 3 (*Applications*, lines 440–518) of Ludwig Frank, *Moment
Generating Stirling Numbers of the first kind and Applications* (`arXiv:2310.12607`), establishing
general moment-conversion formulas via moment generating Stirling numbers of the first and second
kind, together with closed-form applications to Poisson and discrete phase-type distributions and
their absorbing Markov chain realizations.

## Main declarations

- `Papers.arxiv_2310_12607.moment_eq_sum_msn2Nat_factorialMoment`,
  `Papers.arxiv_2310_12607.centralMoment_eq_sum_msn2Nat_factorialMoment`:
  representations of ordinary and central moments in terms of falling-factorial moments and
  `msn2Nat` (`\label{FmMm}` and `\label{CmFm}`).
- `Papers.arxiv_2310_12607.factorialMoment_eq_sum_msn1Nat_moment`,
  `Papers.arxiv_2310_12607.factorialMoment_eq_sum_msn1Nat_centralMoment`,
  `Papers.arxiv_2310_12607.moment_eq_sum_choose_centralMoment`,
  `Papers.arxiv_2310_12607.factorialMoment_natCast_eq_sum_msn1Nat_moment`,
  `Papers.arxiv_2310_12607.factorialMoment_natCast_eq_sum_msn1Nat_centralMoment`,
  `Papers.arxiv_2310_12607.moment_natCast_eq_sum_choose_centralMoment`,
  `Papers.arxiv_2310_12607.not_theorem3_1_c_with_inv_factorial`:
  inversion of raw and central moments into falling-factorial moments via `msn1Nat`, repaired
  binomial conversion of central moments into raw moments, `ℕ`-valued random variable
  specializations, and a Poisson counterexample to the printed `1 / j!` factor (Theorem 3.1).
- `Papers.arxiv_2310_12607.poisson_moment_eq_sum_msn2Nat`,
  `Papers.arxiv_2310_12607.poisson_factorialMoment_eq_pow`,
  `Papers.arxiv_2310_12607.hasLaw_poisson_moment_eq_sum_msn2Nat`,
  `Papers.arxiv_2310_12607.hasLaw_poisson_factorialMoment_eq_pow`:
  `msn2Nat` raw-moment expansion and `msn1Nat` inversion derivation of the falling-factorial
  moments $\lambda^m$ of the Poisson distribution, both on `Po(ℝ, r)` and under `HasLaw`
  (Example 3.2).
- `Papers.arxiv_2310_12607.msn2Nat_eq_fwdDiff_iter`,
  `Papers.arxiv_2310_12607.discretePhaseTypeMeasure_singleton_zero_eq_zero_iff`,
  `Papers.arxiv_2310_12607.phaseType_moment_eq_sum_msn2Nat`,
  `Papers.arxiv_2310_12607.phaseType_moment_eq_sum_msn2Nat_of_measure_zero`,
  `Papers.arxiv_2310_12607.phaseType_factorialMoment_eq`,
  `Papers.arxiv_2310_12607.phaseType_factorialMoment_eq_of_sum_eq_one`,
  `Papers.arxiv_2310_12607.not_phaseType_moment_without_inv`,
  `Papers.arxiv_2310_12607.hasLaw_phaseType_moment_eq_sum_msn2Nat`,
  `Papers.arxiv_2310_12607.hasLaw_phaseType_factorialMoment_eq`,
  `Papers.arxiv_2310_12607.absorbingChain_hittingTime_moments`:
  forward-difference representation of `msn2Nat`, characterization of $\mathbb{P}(X = 0) = 0$ for
  $\mathrm{PH}(p, P)$, repaired `msn2Nat` raw-moment expansion and geometric counterexample to
  omitting $(I - P)^{-1}$, falling-factorial moment formula (proved both unconditionally for
  $m \ge 1$ and via `msn1Nat`–`msn2Nat` matrix inversion when $\sum_i p_i = 1$), and `HasLaw` /
  absorbing Markov chain hitting-time moment identities.
- `Papers.arxiv_2310_12607.exists_phaseType_and_poisson_applications_witness`:
  joint non-vacuity witness on a two-state discrete phase-type law and `Po(ℝ, 2)`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.12607`, Section 3,
lines 440–518):

- Equations `(3.1)`–`(3.4)` (`\label{FmMm}` and `\label{CmFm}`, lines 443–458):
  `ProbabilityTheory.centralMoment_eq_sum_moment` and `ProbabilityTheory.factorialMoment`
  (imported from `PaperLib.Probability.Moments.Central`),
  `moment_eq_sum_msn2Nat_factorialMoment`, `centralMoment_eq_sum_msn2Nat_factorialMoment`.
- Theorem 3.1 (Equations `(3.5)`–`(3.7)`, lines 460–483):
  `factorialMoment_eq_sum_msn1Nat_moment`, `factorialMoment_eq_sum_msn1Nat_centralMoment`,
  `moment_eq_sum_choose_centralMoment`, `factorialMoment_natCast_eq_sum_msn1Nat_moment`,
  `factorialMoment_natCast_eq_sum_msn1Nat_centralMoment`,
  `moment_natCast_eq_sum_choose_centralMoment`, `not_theorem3_1_c_with_inv_factorial`.
- Example 3.2 (lines 485–498):
  `ProbabilityTheory.moment_id_map_cast_poissonMeasure` (imported from
  `PaperLib.Probability.Moments.Central`), `poisson_moment_eq_sum_msn2Nat`,
  `poisson_factorialMoment_eq_pow`, `hasLaw_poisson_moment_eq_sum_msn2Nat`,
  `hasLaw_poisson_factorialMoment_eq_pow`.
- Phase-type distribution $\mathrm{PH}(p, P)$ (Equations `(3.8)`–`(3.9)`, lines 499–508):
  `msn2Nat_eq_fwdDiff_iter`, `discretePhaseTypeMeasure_singleton_zero_eq_zero_iff`,
  `phaseType_moment_eq_sum_msn2Nat`, `phaseType_moment_eq_sum_msn2Nat_of_measure_zero`,
  `phaseType_factorialMoment_eq`, `phaseType_factorialMoment_eq_of_sum_eq_one`,
  `not_phaseType_moment_without_inv`, `hasLaw_phaseType_moment_eq_sum_msn2Nat`,
  `hasLaw_phaseType_factorialMoment_eq`, `absorbingChain_hittingTime_moments`,
  `exists_phaseType_and_poisson_applications_witness`.

## Formalization Notes

- **Theorem 3.1(c), Equation `(3.7)` (`main.tex`, line 464, `arXiv:2310.12607`)**:
  Line 464 displays
  $M_m(X) = \sum_{j=0}^{m} \binom{m}{j} \cdot \frac{1}{j!} \cdot (M_1(X))^{m - j} \cdot C_j(X)$
  with an extra factor $\frac{1}{j!}$, whereas the proof on lines 481–482 evaluates
  $\sum_{j=r}^{m} \frac{b_{m, j, 0}}{j!} c_{j, r, -M_1(X)} = \binom{m}{r} M_1(X)^{m - r}$ and
  concludes $\sum_{r=0}^{m} C_r(X) \binom{m}{r} M_1(X)^{m - r}$ without $\frac{1}{j!}$. For the
  unit-rate Poisson distribution $\mathrm{Po}(\mathbb{R}, 1)$ at $m = 2$, $M_2(X) = 2$ while the
  printed right-hand side with $\frac{1}{j!}$ equals $\frac{3}{2}$
  (`Papers.arxiv_2310_12607.not_theorem3_1_c_with_inv_factorial`). Formalized without
  $\frac{1}{j!}$ in `Papers.arxiv_2310_12607.moment_eq_sum_choose_centralMoment` and
  `Papers.arxiv_2310_12607.moment_natCast_eq_sum_choose_centralMoment`.
- **Phase-type raw moment formula, Equation `(3.8)` (`main.tex`, lines 500–503,
  `arXiv:2310.12607`)**:
  Lines 501–502 display
  $M_m(X) = \sum_{r=0}^{m} b_{m, r, 1} \cdot p \cdot (P \cdot (I - P))^r \cdot e$, omitting the
  inverse exponent $-1$ on $(I - P)$ from the cited formula of `[Fra3]` (compare Equation
  `(3.9)` on line 506, which carries $(I - P)^{-m}$). For the $1$-state geometric phase-type law
  on `Fin 1` with $p = (1)$ and $P = (1 / 2)$ (satisfying $\mathbb{P}(X = 0) = 0$,
  row-substochasticity, and $\rho(P) = 1 / 2 < 1$), at $m = 1$ we have $M_1(X) = 2$ while
  $\sum_{r=0}^{1} b_{1, r, 1}\, p (P (I - P))^r e = \frac{5}{4}$
  (`Papers.arxiv_2310_12607.not_phaseType_moment_without_inv`). Formalized with
  $(P (1 - P)^{-1})^r$ in `Papers.arxiv_2310_12607.phaseType_moment_eq_sum_msn2Nat` and
  `Papers.arxiv_2310_12607.phaseType_moment_eq_sum_msn2Nat_of_measure_zero`.
-/

public section

namespace Papers.arxiv_2310_12607

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal fwdDiff Matrix MeasureTheory NNReal ProbabilityTheory

/-! ### Auxiliary triangular summation and MSN1–MSN2 inversion lemmas -/

section InversionHelper

private lemma sum_range_mul_sum_range_of_lt_eq_zero (U : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (m : ℕ) (hL : ∀ j r, j < r → L j r = 0) :
    ∑ j ∈ Finset.range (m + 1), U j * ∑ r ∈ Finset.range (j + 1), L j r * c r =
      ∑ r ∈ Finset.range (m + 1), (∑ j ∈ Finset.Icc r m, U j * L j r) * c r := by
  have hext : ∀ j ∈ Finset.range (m + 1),
      ∑ r ∈ Finset.range (j + 1), L j r * c r = ∑ r ∈ Finset.range (m + 1), L j r * c r := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjm)) fun r _ hrj ↦ ?_
    have hjr : j < r :=
      Nat.lt_of_not_ge fun hle ↦ hrj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [hL j r hjr, zero_mul]
  calc
    ∑ j ∈ Finset.range (m + 1), U j * ∑ r ∈ Finset.range (j + 1), L j r * c r
        = ∑ j ∈ Finset.range (m + 1), U j * ∑ r ∈ Finset.range (m + 1), L j r * c r := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hext j hj]
    _ = ∑ r ∈ Finset.range (m + 1), (∑ j ∈ Finset.Icc r m, U j * L j r) * c r := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          have hsub : Finset.Icc r m ⊆ Finset.range (m + 1) := fun j hj ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
          refine (Finset.sum_subset hsub fun j hj hjIcc ↦ ?_).symm.trans
            (Finset.sum_congr rfl fun j _ ↦ ?_)
          · have hjr : j < r := by
              simp only [Finset.mem_range, Finset.mem_Icc, not_and_or] at hj hjIcc
              omega
            rw [hL j r hjr, zero_mul, mul_zero]
          · ring

private lemma sum_msn1Nat_mul_of_eq_sum_msn2Nat {A B : ℕ → ℝ} {m : ℕ} {k : ℝ}
    (hA : ∀ j ≤ m, A j =
      ∑ r ∈ Finset.range (j + 1), msn2Nat j r k * (1 / (r.factorial : ℝ)) * B r) :
    ∑ j ∈ Finset.range (m + 1), msn1Nat m j k * A j = B m := by
  calc
    ∑ j ∈ Finset.range (m + 1), msn1Nat m j k * A j
        = ∑ j ∈ Finset.range (m + 1),
            msn1Nat m j k *
              ∑ r ∈ Finset.range (j + 1), msn2Nat j r k * ((1 / (r.factorial : ℝ)) * B r) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hA j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          congr 1
          exact Finset.sum_congr rfl fun r _ ↦ mul_assoc _ _ _
    _ = ∑ r ∈ Finset.range (m + 1),
          (∑ j ∈ Finset.Icc r m, msn1Nat m j k * msn2Nat j r k) *
            ((1 / (r.factorial : ℝ)) * B r) :=
          sum_range_mul_sum_range_of_lt_eq_zero (fun j ↦ msn1Nat m j k)
            (fun j r ↦ msn2Nat j r k) (fun r ↦ (1 / (r.factorial : ℝ)) * B r) m
            fun _ _ hjr ↦ msn2Nat_eq_zero_of_lt hjr
    _ = ∑ r ∈ Finset.range (m + 1),
          (if m = r then (r.factorial : ℝ) else 0) * ((1 / (r.factorial : ℝ)) * B r) := by
          simp_rw [sum_msn1Nat_mul_msn2Nat]
    _ = B m := by
          rw [Finset.sum_eq_single m]
          · have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            rw [ite_eq_left rfl, ← mul_assoc, mul_one_div_cancel hfac, one_mul]
          · intro r _ hrm
            rw [ite_eq_right hrm.symm, zero_mul]
          · intro hm
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

end InversionHelper

/-! ### Moment conversions via `msn2Nat` and `msn1Nat` -/

section MomentConversions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Representation of the `m`-th raw moment in terms of falling-factorial moments and moment
generating Stirling numbers of the second kind at shift `0`:
$M_m(X) = \sum_{j=0}^{m} b_{m, j, 0} \frac{1}{j!} F_j(X)$. -/
theorem moment_eq_sum_msn2Nat_factorialMoment {X : Ω → ℝ} {μ : Measure Ω} {m : ℕ}
    (hpow : ∀ k ≤ m, Integrable (fun ω ↦ X ω ^ k) μ) :
    moment X m μ =
      ∑ j ∈ Finset.range (m + 1),
        msn2Nat m j (0 : ℝ) * (1 / (j.factorial : ℝ)) * factorialMoment X j μ := by
  rw [moment_eq_sum_stirlingSecond_factorialMoment hpow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [msn2Nat_zero_param]
  field_simp [hfac]

/-- Representation of the `m`-th central moment in terms of falling-factorial moments and moment
generating Stirling numbers of the second kind shifted by `-moment X 1 μ`:
$C_m(X) = \sum_{j=0}^{m} b_{m, j, -M_1(X)} \frac{1}{j!} F_j(X)$. -/
theorem centralMoment_eq_sum_msn2Nat_factorialMoment {X : Ω → ℝ} {μ : Measure Ω} {m : ℕ}
    (hpow : ∀ k ≤ m, Integrable (fun ω ↦ X ω ^ k) μ) :
    centralMoment X m μ =
      ∑ j ∈ Finset.range (m + 1),
        msn2Nat m j (-moment X 1 μ) * (1 / (j.factorial : ℝ)) * factorialMoment X j μ := by
  have hdesc := integrable_descPochhammer_eval hpow
  have hexp : ∀ ω, (X ω - μ[X]) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        (msn2Nat m j (-moment X 1 μ) * (1 / (j.factorial : ℝ))) *
          (descPochhammer ℝ j).eval (X ω) := by
    intro ω
    rw [← moment_one, sub_eq_add_neg, add_pow_eq_sum_msn2Nat_descPochhammer_eval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_one_div]
  rw [centralMoment]
  simp only [Pi.pow_apply, Pi.sub_apply]
  simp_rw [hexp]
  rw [integral_finsetSum (Finset.range (m + 1)) fun j hj ↦
    (hdesc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, factorialMoment_def]

/-- Conversion of ordinary moments into falling-factorial moments via moment generating Stirling
numbers of the first kind at shift `0`:
$F_m(X) = \sum_{j=0}^{m} c_{m, j, 0} M_j(X)$. -/
theorem factorialMoment_eq_sum_msn1Nat_moment {X : Ω → ℝ} {μ : Measure Ω} {m : ℕ}
    (hpow : ∀ k ≤ m, Integrable (fun ω ↦ X ω ^ k) μ) :
    factorialMoment X m μ =
      ∑ j ∈ Finset.range (m + 1), msn1Nat m j (0 : ℝ) * moment X j μ := by
  symm
  exact sum_msn1Nat_mul_of_eq_sum_msn2Nat fun j hjm ↦
    moment_eq_sum_msn2Nat_factorialMoment fun k hkj ↦ hpow k (hkj.trans hjm)

/-- Conversion of central moments into falling-factorial moments via moment generating Stirling
numbers of the first kind shifted by `-moment X 1 μ`:
$F_m(X) = \sum_{j=0}^{m} c_{m, j, -M_1(X)} C_j(X)$. -/
theorem factorialMoment_eq_sum_msn1Nat_centralMoment {X : Ω → ℝ} {μ : Measure Ω} {m : ℕ}
    (hpow : ∀ k ≤ m, Integrable (fun ω ↦ X ω ^ k) μ) :
    factorialMoment X m μ =
      ∑ j ∈ Finset.range (m + 1),
        msn1Nat m j (-moment X 1 μ) * centralMoment X j μ := by
  symm
  exact sum_msn1Nat_mul_of_eq_sum_msn2Nat fun j hjm ↦
    centralMoment_eq_sum_msn2Nat_factorialMoment fun k hkj ↦ hpow k (hkj.trans hjm)

/-- Conversion of central moments into ordinary moments, proved via `msn2Nat`–`msn1Nat` shifted
inversion: $M_m(X) = \sum_{j=0}^{m} \binom{m}{j} M_1(X)^{m - j} C_j(X)$. -/
theorem moment_eq_sum_choose_centralMoment {X : Ω → ℝ} {μ : Measure Ω} {m : ℕ}
    (hpow : ∀ k ≤ m, Integrable (fun ω ↦ X ω ^ k) μ) :
    moment X m μ =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * (moment X 1 μ) ^ (m - j) * centralMoment X j μ := by
  rw [moment_eq_sum_msn2Nat_factorialMoment hpow]
  calc
    ∑ j ∈ Finset.range (m + 1),
        msn2Nat m j (0 : ℝ) * (1 / (j.factorial : ℝ)) * factorialMoment X j μ
        = ∑ j ∈ Finset.range (m + 1),
            (msn2Nat m j (0 : ℝ) / (j.factorial : ℝ)) *
              ∑ r ∈ Finset.range (j + 1),
                msn1Nat j r (-moment X 1 μ) * centralMoment X r μ := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [factorialMoment_eq_sum_msn1Nat_centralMoment fun k hkj ↦
            hpow k (hkj.trans hjm), ← div_eq_mul_one_div]
    _ = ∑ r ∈ Finset.range (m + 1),
          (∑ j ∈ Finset.Icc r m,
            (msn2Nat m j (0 : ℝ) / (j.factorial : ℝ)) *
              msn1Nat j r (-moment X 1 μ)) * centralMoment X r μ :=
          sum_range_mul_sum_range_of_lt_eq_zero
            (fun j ↦ msn2Nat m j (0 : ℝ) / (j.factorial : ℝ))
            (fun j r ↦ msn1Nat j r (-moment X 1 μ))
            (fun r ↦ centralMoment X r μ) m
            fun _ _ hjr ↦ msn1Nat_eq_zero_of_lt hjr
    _ = ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℝ) * (moment X 1 μ) ^ (m - r) * centralMoment X r μ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sum_msn2Nat_div_factorial_mul_msn1Nat_shift, zero_sub, neg_neg]

/-- Conversion of ordinary moments into falling-factorial moments for a natural-number-valued
random variable `N : Ω → ℕ`: $F_m(N) = \sum_{j=0}^{m} c_{m, j, 0} M_j(N)$. -/
theorem factorialMoment_natCast_eq_sum_msn1Nat_moment {N : Ω → ℕ} {μ : Measure Ω} {m : ℕ}
    (hpow : ∀ k ≤ m, Integrable (fun ω ↦ (N ω : ℝ) ^ k) μ) :
    factorialMoment (fun ω ↦ (N ω : ℝ)) m μ =
      ∑ j ∈ Finset.range (m + 1), msn1Nat m j (0 : ℝ) * moment (fun ω ↦ (N ω : ℝ)) j μ :=
  factorialMoment_eq_sum_msn1Nat_moment hpow

/-- Conversion of central moments into falling-factorial moments for a natural-number-valued
random variable `N : Ω → ℕ`: $F_m(N) = \sum_{j=0}^{m} c_{m, j, -M_1(N)} C_j(N)$. -/
theorem factorialMoment_natCast_eq_sum_msn1Nat_centralMoment {N : Ω → ℕ} {μ : Measure Ω} {m : ℕ}
    (hpow : ∀ k ≤ m, Integrable (fun ω ↦ (N ω : ℝ) ^ k) μ) :
    factorialMoment (fun ω ↦ (N ω : ℝ)) m μ =
      ∑ j ∈ Finset.range (m + 1),
        msn1Nat m j (-moment (fun ω ↦ (N ω : ℝ)) 1 μ) *
          centralMoment (fun ω ↦ (N ω : ℝ)) j μ :=
  factorialMoment_eq_sum_msn1Nat_centralMoment hpow

/-- Conversion of central moments into ordinary moments for a natural-number-valued random
variable `N : Ω → ℕ`: $M_m(N) = \sum_{j=0}^{m} \binom{m}{j} M_1(N)^{m - j} C_j(N)$. -/
theorem moment_natCast_eq_sum_choose_centralMoment {N : Ω → ℕ} {μ : Measure Ω} {m : ℕ}
    (hpow : ∀ k ≤ m, Integrable (fun ω ↦ (N ω : ℝ) ^ k) μ) :
    moment (fun ω ↦ (N ω : ℝ)) m μ =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * (moment (fun ω ↦ (N ω : ℝ)) 1 μ) ^ (m - j) *
          centralMoment (fun ω ↦ (N ω : ℝ)) j μ :=
  moment_eq_sum_choose_centralMoment hpow

/-- Counterexample on the unit-rate Poisson law `Po(ℝ, 1)` at `m = 2` showing that inserting an
extra `1 / j!` factor into the binomial central-to-raw moment conversion fails (`2 ≠ 3 / 2`). -/
theorem not_theorem3_1_c_with_inv_factorial :
    moment id 2 Po(ℝ, 1) ≠
      ∑ j ∈ Finset.range 3,
        ((2 : ℕ).choose j : ℝ) * (1 / (j.factorial : ℝ)) *
          (moment id 1 Po(ℝ, 1)) ^ (2 - j) * centralMoment id j Po(ℝ, 1) := by
  have hm1 : moment id 1 Po(ℝ, 1) = 1 := by
    rw [moment_one]
    simp
  have hm2 : moment id 2 Po(ℝ, 1) = 2 := by
    rw [moment_id_map_cast_poissonMeasure]
    simp [Finset.sum_range_succ, Nat.stirlingSecond]
    norm_num
  have hc2 : centralMoment id 2 Po(ℝ, 1) = 1 := by
    have hLp : MemLp (id : ℝ → ℝ) 2 Po(ℝ, 1) := by
      simpa using TauCeti.Probability.memLp_id_map_cast_poissonMeasure 1 2
    rw [centralMoment_two_eq_variance hLp.aemeasurable,
      TauCeti.Probability.variance_id_map_cast_poissonMeasure]
    norm_num
  rw [hm2, hm1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, centralMoment_zero_right,
    probReal_univ, centralMoment_one, hc2]
  norm_num [Nat.choose, Nat.factorial]

end MomentConversions

/-! ### Poisson distribution moments via `msn2Nat` and `msn1Nat` -/

section PoissonMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma moment_eq_of_hasLaw {X : Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hX : HasLaw X ν μ) (m : ℕ) : moment X m μ = moment id m ν := by
  rw [moment_def, moment_def]
  simpa only [Pi.pow_apply, Function.comp_def, id_eq] using
    hX.integral_comp ((continuous_pow m).aestronglyMeasurable)

private lemma factorialMoment_eq_of_hasLaw {X : Ω → ℝ} {ν : Measure ℝ} {μ : Measure Ω}
    (hX : HasLaw X ν μ) (m : ℕ) : factorialMoment X m μ = factorialMoment id m ν :=
  factorialMoment_identDistrib
    ⟨hX.aemeasurable, aemeasurable_id, hX.map_eq.trans Measure.map_id.symm⟩ m

/-- Raw moment expansion of the Poisson distribution `Po(ℝ, r)` via moment generating Stirling
numbers of the second kind at shift `0`:
$M_m(X) = \sum_{j=0}^{m} b_{m, j, 0} \frac{r^j}{j!}$. -/
theorem poisson_moment_eq_sum_msn2Nat (r : ℝ≥0) (m : ℕ) :
    moment id m Po(ℝ, r) =
      ∑ j ∈ Finset.range (m + 1),
        msn2Nat m j (0 : ℝ) * ((r : ℝ) ^ j / (j.factorial : ℝ)) := by
  rw [moment_id_map_cast_poissonMeasure]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [msn2Nat_zero_param]
  field_simp [hfac]

/-- Falling-factorial moment formula $F_m(X) = r^m$ for the Poisson distribution `Po(ℝ, r)`,
derived via `factorialMoment_eq_sum_msn1Nat_moment` and `msn1Nat`–`msn2Nat` orthogonality. -/
theorem poisson_factorialMoment_eq_pow (r : ℝ≥0) (m : ℕ) :
    factorialMoment id m Po(ℝ, r) = (r : ℝ) ^ m := by
  have hLp : MemLp (id : ℝ → ℝ) (max m 1 : ℕ) Po(ℝ, r) := by
    simpa only [ENNReal.coe_natCast] using
      TauCeti.Probability.memLp_id_map_cast_poissonMeasure r (max m 1 : ℕ)
  rw [factorialMoment_eq_sum_msn1Nat_moment (integrable_pow_of_memLp_max hLp).2]
  refine sum_msn1Nat_mul_of_eq_sum_msn2Nat fun j _ ↦ ?_
  rw [poisson_moment_eq_sum_msn2Nat]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- `HasLaw` form of the `msn2Nat` raw-moment formula for a Poisson random variable `X` of rate
`r`. -/
theorem hasLaw_poisson_moment_eq_sum_msn2Nat {X : Ω → ℝ} {μ : Measure Ω} {r : ℝ≥0}
    (hX : HasLaw X Po(ℝ, r) μ) (m : ℕ) :
    moment X m μ =
      ∑ j ∈ Finset.range (m + 1),
        msn2Nat m j (0 : ℝ) * ((r : ℝ) ^ j / (j.factorial : ℝ)) := by
  rw [moment_eq_of_hasLaw hX m, poisson_moment_eq_sum_msn2Nat]

/-- `HasLaw` form of the falling-factorial moment formula $F_m(X) = r^m$ for a Poisson random
variable `X` of rate `r`. -/
theorem hasLaw_poisson_factorialMoment_eq_pow {X : Ω → ℝ} {μ : Measure Ω} {r : ℝ≥0}
    (hX : HasLaw X Po(ℝ, r) μ) (m : ℕ) :
    factorialMoment X m μ = (r : ℝ) ^ m := by
  rw [factorialMoment_eq_of_hasLaw hX m, poisson_factorialMoment_eq_pow]

end PoissonMoments

/-! ### Discrete phase-type distribution $\mathrm{PH}(p, P)$ and absorbing Markov chains -/

section PhaseTypeMoments

/-- Forward-difference representation of `msn2Nat` over `ℝ`:
$b_{m, r, k} = \Delta_1^r (t \mapsto (t + k)^m)(0)$. -/
theorem msn2Nat_eq_fwdDiff_iter (m r : ℕ) (k : ℝ) :
    msn2Nat m r k = Δ_[1]^[r] (fun t : ℝ ↦ (t + k) ^ m) 0 := by
  rw [msn2Nat_def, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

section FiniteState

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under the discrete phase-type law $\mathrm{PH}(p, P)$, the event $\{X = 0\}$ has zero measure
if and only if the initial sub-probability vector `p` has total mass `∑ i, p i = 1`. -/
theorem discretePhaseTypeMeasure_singleton_zero_eq_zero_iff {p : ι → ℝ} {P : Matrix ι ι ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic)
    (hρ : P.perronRoot < 1) :
    discretePhaseTypeMeasure p P hp0 hp1 hP hρ {0} = 0 ↔ ∑ i, p i = 1 := by
  rw [discretePhaseTypeMeasure_singleton, discretePhaseTypeProb_zero, ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `msn2Nat` raw-moment formula for a discrete phase-type distribution $\mathrm{PH}(p, P)$ with
`∑ i, p i = 1`:
$M_m(X) = \sum_{r=0}^{m} b_{m, r, 1} \, ((p \mathbin{{}_v*} (P (1 - P)^{-1})^r) \cdot_v 1)$. -/
theorem phaseType_moment_eq_sum_msn2Nat {p : ι → ℝ} {P : Matrix ι ι ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic)
    (hρ : P.perronRoot < 1) (hp_sum1 : ∑ i, p i = 1) (m : ℕ) :
    moment id m ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) =
      ∑ r ∈ Finset.range (m + 1),
        msn2Nat m r (1 : ℝ) * ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1) := by
  rw [moment_id_map_cast_discretePhaseTypeMeasure hp0 hp1 hp_sum1 hP hρ m]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [msn2Nat_eq_fwdDiff_iter]

/-- Equivalent form of `phaseType_moment_eq_sum_msn2Nat` stated directly under the
zero-mass-at-zero hypothesis `discretePhaseTypeMeasure p P hp0 hp1 hP hρ {0} = 0`
($\mathbb{P}(X = 0) = 0$). -/
theorem phaseType_moment_eq_sum_msn2Nat_of_measure_zero {p : ι → ℝ} {P : Matrix ι ι ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic)
    (hρ : P.perronRoot < 1) (h0 : discretePhaseTypeMeasure p P hp0 hp1 hP hρ {0} = 0) (m : ℕ) :
    moment id m ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) =
      ∑ r ∈ Finset.range (m + 1),
        msn2Nat m r (1 : ℝ) * ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1) :=
  phaseType_moment_eq_sum_msn2Nat hp0 hp1 hP hρ
    ((discretePhaseTypeMeasure_singleton_zero_eq_zero_iff hp0 hp1 hP hρ).mp h0) m

/-- Falling-factorial moments of a discrete phase-type distribution $\mathrm{PH}(p, P)$ for
`1 ≤ m`: $F_m(X) = m! \, ((p \mathbin{{}_v*} (P^{m - 1} (1 - P)^{-m})) \cdot_v 1)$. -/
theorem phaseType_factorialMoment_eq {p : ι → ℝ} {P : Matrix ι ι ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic)
    (hρ : P.perronRoot < 1) {m : ℕ} (hm : 1 ≤ m) :
    factorialMoment id m ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) =
      (m.factorial : ℝ) * ((p ᵥ* (P ^ (m - 1) * (1 - P)⁻¹ ^ m)) ⬝ᵥ 1) :=
  factorialMoment_id_map_cast_discretePhaseTypeMeasure hp0 hp1 hP hρ hm

/-- Algebraic derivation of the phase-type falling-factorial moment formula under `∑ i, p i = 1`
directly from `factorialMoment_eq_sum_msn1Nat_moment`, `phaseType_moment_eq_sum_msn2Nat`, and the
shifted product formula `sum_msn1Nat_mul_msn2Nat_le`. -/
theorem phaseType_factorialMoment_eq_of_sum_eq_one {p : ι → ℝ} {P : Matrix ι ι ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic)
    (hρ : P.perronRoot < 1) (hp_sum1 : ∑ i, p i = 1) {m : ℕ} (hm : 1 ≤ m) :
    factorialMoment id m ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) =
      (m.factorial : ℝ) * ((p ᵥ* (P ^ (m - 1) * (1 - P)⁻¹ ^ m)) ⬝ᵥ 1) := by
  let ν := (discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map (Nat.cast : ℕ → ℝ)
  have hLp : MemLp (id : ℝ → ℝ) (max m 1 : ℕ) ν := by
    simpa only [ENNReal.coe_natCast] using
      memLp_id_map_cast_discretePhaseTypeMeasure hp0 hp1 hP hρ (max m 1 : ℕ)
  rw [factorialMoment_eq_sum_msn1Nat_moment (integrable_pow_of_memLp_max hLp).2]
  have hswap :
      ∑ j ∈ Finset.range (m + 1), msn1Nat m j (0 : ℝ) * moment id j ν =
        ∑ r ∈ Finset.range (m + 1),
          ((m.factorial : ℝ) * (((1 : ℕ).choose (m - r) : ℕ) : ℝ)) *
            ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1) := by
    calc
      ∑ j ∈ Finset.range (m + 1), msn1Nat m j (0 : ℝ) * moment id j ν
          = ∑ j ∈ Finset.range (m + 1),
              msn1Nat m j (0 : ℝ) *
                ∑ r ∈ Finset.range (j + 1),
                  msn2Nat j r (1 : ℝ) * ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [phaseType_moment_eq_sum_msn2Nat hp0 hp1 hP hρ hp_sum1 j]
      _ = ∑ r ∈ Finset.range (m + 1),
            (∑ j ∈ Finset.Icc r m,
              msn1Nat m j (0 : ℝ) * msn2Nat j r (1 : ℝ)) *
              ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1) :=
            sum_range_mul_sum_range_of_lt_eq_zero
              (fun j ↦ msn1Nat m j (0 : ℝ))
              (fun j r ↦ msn2Nat j r (1 : ℝ))
              (fun r ↦ (p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1) m
              fun _ _ hjr ↦ msn2Nat_eq_zero_of_lt hjr
      _ = ∑ r ∈ Finset.range (m + 1),
            ((m.factorial : ℝ) * (((1 : ℕ).choose (m - r) : ℕ) : ℝ)) *
              ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hprod := sum_msn1Nat_mul_msn2Nat_le (R := ℝ) hrm
              (by omega : (0 : ℤ) ≤ 1)
            simp only [Int.cast_zero, Int.cast_one] at hprod
            rw [hprod]
            rfl
  rw [hswap]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Finset.sum_range_succ _ (d + 1), Finset.sum_range_succ _ d]
  have hlow :
      ∑ r ∈ Finset.range d,
        ((d + 1).factorial : ℝ) * (((1 : ℕ).choose (d + 1 - r) : ℕ) : ℝ) *
          ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrd : r < d := Finset.mem_range.mp hr
    rw [Nat.choose_eq_zero_of_lt (by omega : 1 < d + 1 - r), Nat.cast_zero, mul_zero, zero_mul]
  rw [hlow, zero_add, Nat.add_sub_cancel_left, Nat.sub_self, Nat.choose_self,
    Nat.choose_zero_right, Nat.cast_one, mul_one, ← mul_add, Nat.add_sub_cancel]
  congr 1
  rw [← add_dotProduct, ← Matrix.vecMul_add]
  have hinv : (1 - P) * (1 - P)⁻¹ = 1 :=
    (1 - P).mul_nonsing_inv ((1 - P).isUnit_iff_isUnit_det.mp
      (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ))
  have hd : P ^ d * (1 - P)⁻¹ ^ d =
      P ^ d * (1 - P)⁻¹ ^ (d + 1) - P ^ (d + 1) * (1 - P)⁻¹ ^ (d + 1) := by
    calc P ^ d * (1 - P)⁻¹ ^ d
        = P ^ d * (((1 - P) * (1 - P)⁻¹) * (1 - P)⁻¹ ^ d) := by rw [hinv, Matrix.one_mul]
      _ = P ^ d * ((1 - P) * (1 - P)⁻¹ ^ (d + 1)) := by rw [Matrix.mul_assoc, ← pow_succ']
      _ = P ^ d * (1 - P)⁻¹ ^ (d + 1) - P ^ (d + 1) * (1 - P)⁻¹ ^ (d + 1) := by
          rw [sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, ← pow_succ]
  have hmat : (P * (1 - P)⁻¹) ^ d + (P * (1 - P)⁻¹) ^ (d + 1) = P ^ d * (1 - P)⁻¹ ^ (d + 1) := by
    rw [mul_inv_one_sub_pow_of_perronRoot_lt_one hρ d,
      mul_inv_one_sub_pow_of_perronRoot_lt_one hρ (d + 1), hd]
    abel
  rw [hmat]

end FiniteState

/-- Counterexample on the `1`-state geometric phase-type law (`p = 1`, `P = (1 / 2)` on `Fin 1`,
satisfying `P.IsRowSubstochastic`, `P.perronRoot < 1`, `∑ i, p i = 1`, and `ℙ(X = 0) = 0`): at
`m = 1`, `M_1(X) = 2` whereas omitting the inverse in `(1 - P)⁻¹` gives `5 / 4`. -/
theorem not_phaseType_moment_without_inv :
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    ∃ (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic)
      (hρ : P.perronRoot < 1),
      ∑ i, p i = 1 ∧
        discretePhaseTypeMeasure p P hp0 hp1 hP hρ {0} = 0 ∧
        moment id 1 ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) ≠
          ∑ r ∈ Finset.range 2,
            msn2Nat 1 r (1 : ℝ) * ((p ᵥ* (P * (1 - P)) ^ r) ⬝ᵥ 1) := by
  intro p P
  have hp0 : ∀ i : Fin 1, 0 ≤ p i := fun _ ↦ by norm_num [p]
  have hp_sum : ∑ i : Fin 1, p i = 1 := by simp [p]
  have hp1 : ∑ i : Fin 1, p i ≤ 1 := hp_sum.le
  have hP : P.IsRowSubstochastic := by
    rw [Matrix.isRowSubstochastic_def]
    exact ⟨fun _ _ ↦ by norm_num [P], fun _ ↦ by simp [P]; norm_num⟩
  have hρ : P.perronRoot < 1 := by
    refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hP fun _ ↦
      ⟨1, Nat.one_pos, ?_⟩
    simp [P]
    norm_num
  have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - P)⁻¹ = Matrix.of fun _ _ ↦ (2 : ℝ) :=
    Matrix.inv_eq_right_inv <| by
      ext i j
      fin_cases i
      fin_cases j
      norm_num [P, Matrix.mul_apply]
  have hm1 : moment id 1 ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) = 2 := by
    rw [← factorialMoment_one, phaseType_factorialMoment_eq hp0 hp1 hP hρ le_rfl, hinv]
    simp [p, Matrix.vecMul, dotProduct]
  have hrhs :
      ∑ r ∈ Finset.range 2,
        msn2Nat 1 r (1 : ℝ) * ((p ᵥ* (P * (1 - P)) ^ r) ⬝ᵥ 1) = 5 / 4 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      msn2Nat_zero_right, msn2Nat_self, Nat.factorial_one,
      Nat.cast_one, one_mul, pow_zero, pow_one]
    norm_num [p, P, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  refine ⟨hp0, hp1, hP, hρ, hp_sum,
    (discretePhaseTypeMeasure_singleton_zero_eq_zero_iff hp0 hp1 hP hρ).mpr hp_sum, ?_⟩
  rw [hm1, hrhs]
  norm_num

section HasLawAndMarkovBridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

/-- `HasLaw` form of the `msn2Nat` raw-moment formula for a random variable `X : Ω → ℝ`
distributed according to the real-cast phase-type law $\mathrm{PH}(p, P)$ with `∑ i, p i = 1`. -/
theorem hasLaw_phaseType_moment_eq_sum_msn2Nat {p : ι → ℝ} {P : Matrix ι ι ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic)
    (hρ : P.perronRoot < 1) {X : Ω → ℝ} {μ : Measure Ω}
    (hX : HasLaw X ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) μ)
    (hp_sum1 : ∑ i, p i = 1) (m : ℕ) :
    moment X m μ =
      ∑ r ∈ Finset.range (m + 1),
        msn2Nat m r (1 : ℝ) * ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1) := by
  rw [moment_eq_of_hasLaw hX m, phaseType_moment_eq_sum_msn2Nat hp0 hp1 hP hρ hp_sum1 m]

/-- `HasLaw` form of the falling-factorial moment formula for a random variable `X : Ω → ℝ`
distributed according to the real-cast phase-type law $\mathrm{PH}(p, P)$ for `1 ≤ m`. -/
theorem hasLaw_phaseType_factorialMoment_eq {p : ι → ℝ} {P : Matrix ι ι ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic)
    (hρ : P.perronRoot < 1) {X : Ω → ℝ} {μ : Measure Ω}
    (hX : HasLaw X ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) μ)
    {m : ℕ} (hm : 1 ≤ m) :
    factorialMoment X m μ =
      (m.factorial : ℝ) * ((p ᵥ* (P ^ (m - 1) * (1 - P)⁻¹ ^ m)) ⬝ᵥ 1) := by
  rw [factorialMoment_eq_of_hasLaw hX m, phaseType_factorialMoment_eq hp0 hp1 hP hρ hm]

end HasLawAndMarkovBridge

section MarkovBridge

/-- **Absorbing Markov chain hitting-time moment formulas**: for the canonical absorbing Markov
chain on `Option ι` with initial distribution `phaseTypeInitPMF p hp0 hp1` and transition kernel
`absorbingTransitionMatrix P hP`, the absorption hitting time
`ω ↦ (ENat.toNat (hittingAfter (fun n x ↦ x n) {none} 0 ω) : ℝ)` satisfies both the `msn2Nat`
raw-moment expansion (when `∑ i, p i = 1`) and the matrix falling-factorial moment formula (for
all `1 ≤ m`). -/
theorem absorbingChain_hittingTime_moments ⦃ι : Type*⦄ [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]
    {p : ι → ℝ} {P : Matrix ι ι ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic)
    (hρ : P.perronRoot < 1) :
    (∑ i, p i = 1 → ∀ m : ℕ,
      moment (fun ω ↦ (ENat.toNat (hittingAfter (fun n x ↦ x n) {none} 0 ω) : ℝ)) m
          (TauCeti.Probability.markovChainLaw (phaseTypeInitPMF p hp0 hp1).toMeasure
            (Matrix.rowStochastic.toKernel (absorbingTransitionMatrix P hP))) =
        ∑ r ∈ Finset.range (m + 1),
          msn2Nat m r (1 : ℝ) * ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1)) ∧
      (∀ m : ℕ, 1 ≤ m →
        factorialMoment (fun ω ↦ (ENat.toNat (hittingAfter (fun n x ↦ x n) {none} 0 ω) : ℝ)) m
            (TauCeti.Probability.markovChainLaw (phaseTypeInitPMF p hp0 hp1).toMeasure
              (Matrix.rowStochastic.toKernel (absorbingTransitionMatrix P hP))) =
          (m.factorial : ℝ) * ((p ᵥ* (P ^ (m - 1) * (1 - P)⁻¹ ^ m)) ⬝ᵥ 1)) := by
  have hcast :
      HasLaw (Nat.cast : ℕ → ℝ)
        ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast)
        (discretePhaseTypeMeasure p P hp0 hp1 hP hρ) :=
    hasLaw_map Measurable.of_discrete.aemeasurable
  have hLaw := hcast.fun_comp (hasLaw_toNat_hittingAfter_markovChainLaw hp0 hp1 hP hρ)
  exact ⟨fun hp_sum1 m ↦ hasLaw_phaseType_moment_eq_sum_msn2Nat hp0 hp1 hP hρ hLaw hp_sum1 m,
    fun m hm ↦ hasLaw_phaseType_factorialMoment_eq hp0 hp1 hP hρ hLaw hm⟩

end MarkovBridge

/-! ### Joint non-vacuity witness for two-state phase-type and Poisson applications -/

/-- Joint non-vacuity witness on a reducible two-state discrete phase-type distribution on `Fin 2`
(`p = ![1 / 2, 1 / 2]`, `P = [[1 / 2, 1 / 4], [0, 1 / 3]]`) and the rate-`2` Poisson distribution
`Po(ℝ, 2)`, verifying zero mass at `0`, explicit `msn2Nat` raw moments (`17 / 8` and `27 / 4`),
matrix falling-factorial moment (`37 / 8`), and `msn1Nat` central-to-factorial conversion on
`Po(ℝ, 2)`. -/
theorem exists_phaseType_and_poisson_applications_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![0, 1 / 3]]
    let p : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    ∃ (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic)
      (hρ : P.perronRoot < 1),
      discretePhaseTypeMeasure p P hp0 hp1 hP hρ {0} = 0 ∧
        moment id 1 ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) = 17 / 8 ∧
        moment id 2 ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) = 27 / 4 ∧
        factorialMoment id 2 ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) =
          37 / 8 ∧
        moment id 2 Po(ℝ, 2) = 6 ∧
        factorialMoment id 2 Po(ℝ, 2) = 4 ∧
        ∑ j ∈ Finset.range 3,
          msn1Nat 2 j (-moment id 1 Po(ℝ, 2)) * centralMoment id j Po(ℝ, 2) = 4 := by
  intro P p
  have hp0 : ∀ i : Fin 2, 0 ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_sum : ∑ i : Fin 2, p i = 1 := by norm_num [p, Fin.sum_univ_two]
  have hp1 : ∑ i : Fin 2, p i ≤ 1 := hp_sum.le
  have hP : P.IsRowSubstochastic := by
    rw [Matrix.isRowSubstochastic_def]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
      fun i ↦ by fin_cases i <;> norm_num [P, Fin.sum_univ_two]⟩
  have hρ : P.perronRoot < 1 := by
    refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hP fun i ↦
      ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one]
    fin_cases i <;> norm_num [P, Fin.sum_univ_two]
  have hinv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - P)⁻¹ =
      Matrix.of ![![(2 : ℝ), 3 / 4], ![0, 3 / 2]] :=
    Matrix.inv_eq_right_inv <| by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  let ν := (discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map (Nat.cast : ℕ → ℝ)
  have hm1 : moment id 1 ν = 17 / 8 := by
    rw [← factorialMoment_one, phaseType_factorialMoment_eq hp0 hp1 hP hρ le_rfl, hinv]
    norm_num [p, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hf2 : factorialMoment id 2 ν = 37 / 8 := by
    rw [phaseType_factorialMoment_eq hp0 hp1 hP hρ (by omega),
      show 2 - 1 = 1 from rfl, pow_one, sq, hinv]
    norm_num [p, P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hm2 : moment id 2 ν = 27 / 4 := by
    have hLp : MemLp (id : ℝ → ℝ) 2 ν := by
      simpa using memLp_id_map_cast_discretePhaseTypeMeasure hp0 hp1 hP hρ 2
    have htwo := factorialMoment_two_of_memLp hLp
    linarith
  have hpo_Lp : MemLp (id : ℝ → ℝ) (max 2 1 : ℕ) Po(ℝ, 2) := by
    simpa only [ENNReal.coe_natCast] using
      TauCeti.Probability.memLp_id_map_cast_poissonMeasure 2 (max 2 1 : ℕ)
  have hpo_f2 : factorialMoment id 2 Po(ℝ, 2) = 4 := by
    rw [poisson_factorialMoment_eq_pow]
    norm_num
  have hpo_m2 : moment id 2 Po(ℝ, 2) = 6 := by
    rw [poisson_moment_eq_sum_msn2Nat]
    simp [Finset.sum_range_succ, Nat.stirlingSecond]
    norm_num
  have hpo_conv :
      ∑ j ∈ Finset.range 3,
        msn1Nat 2 j (-moment id 1 Po(ℝ, 2)) * centralMoment id j Po(ℝ, 2) = 4 := by
    rw [← factorialMoment_eq_sum_msn1Nat_centralMoment
      (integrable_pow_of_memLp_max hpo_Lp).2, hpo_f2]
  exact ⟨hp0, hp1, hP, hρ,
    (discretePhaseTypeMeasure_singleton_zero_eq_zero_iff hp0 hp1 hP hρ).mpr hp_sum,
    hm1, hm2, hf2, hpo_m2, hpo_f2, hpo_conv⟩

end PhaseTypeMoments

end Papers.arxiv_2310_12607
