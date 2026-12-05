module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jinbing Chen and Dmitry E. Pelinovsky, "Rogue waves arising on the standing periodic waves in
   the Ablowitz-Ladik equation", arXiv:2303.17052 (v1), https://arxiv.org/abs/2303.17052v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2303_17052.DarbouxTransform
public import Papers.arxiv_2303_17052.DispersionAndRoots
public import Papers.arxiv_2303_17052.LaxPair
public import Papers.arxiv_2303_17052.NonperiodicSolutions
public import Papers.arxiv_2303_17052.SpectralStability
public import Papers.arxiv_2303_17052.ThetaAndEndpoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Nonperiodic Darboux Formulas and Root Symmetries

Formalizes the general one-fold Darboux transformation with nonperiodic second Lax eigenfunctions
and spectral-parameter root symmetries (`ALwaves.tex` Sections 2.3 and 6, `\eqref{5.20}` and
L1129--1157):

* `nonperiodicTheta` and `nonperiodicSecondEigen`: canonical global nonperiodic second Lax
  eigenfunctions built from `canonicalStaticEigen{P,Q}` with $\theta_n(t) = \Theta_n + i t$ and
  $\Theta_0 = 0$, together with Lax-pair satisfaction, everywhere nonvanishing, Ablowitz--Ladik
  Darboux solution invariance, and unboundedness as $t \to \pm \infty$
  (`nonperiodicSecondEigen_spec`).
* `darbouxPotential_secondLaxAnsatz_at_zero` and `darbouxPotential_secondLaxAnsatz_at_zero_sqEigen`:
  exact evaluation `\eqref{5.20}` and rational squared-eigenfunction expansion (`ALwaves.tex`
  L1149--1155) at $\theta = 0$.
* Exact spectral-parameter symmetries across all eight band-endpoint roots on real standing-wave
  profiles: $\lambda \mapsto -\lambda$ (`darbouxPotentialSeq_nonperiodicSecondEigen_neg`),
  $\lambda \mapsto \bar{\lambda}^{-1}$ (`darbouxPotentialSeq_nonperiodicSecondEigen_inv_conj`), and
  $\lambda \mapsto \bar{\lambda}$ (`darbouxPotentialSeq_nonperiodicSecondEigen_conj`).

## Main declarations

* `Papers.arxiv_2303_17052.nonperiodicTheta`,
  `Papers.arxiv_2303_17052.nonperiodicSecondEigen`,
  `Papers.arxiv_2303_17052.nonperiodicSecondEigen_spec`: global nonperiodic Lax eigenfunctions.
* `Papers.arxiv_2303_17052.darbouxPotential_secondLaxAnsatz_at_zero`,
  `Papers.arxiv_2303_17052.darbouxPotential_secondLaxAnsatz_at_zero_sqEigen`: `\eqref{5.20}`
  and its squared-eigenfunction expansion.
* `Papers.arxiv_2303_17052.darbouxPotentialSeq_nonperiodicSecondEigen_neg`,
  `Papers.arxiv_2303_17052.darbouxPotentialSeq_nonperiodicSecondEigen_inv_conj`,
  `Papers.arxiv_2303_17052.darbouxPotentialSeq_nonperiodicSecondEigen_conj`: exact root
  symmetries of the one-fold nonperiodic Darboux potential.

## Source correspondence

* `ALwaves.tex` Section 2.3 (L300, L310--311) and Section 6 (L1129--1157, `\eqref{5.20}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_17052

open Complex Filter

/-! ### Canonical nonperiodic second Lax eigenfunctions -/

/-- Canonical phase function $\theta_n(t) = \Theta_n + i t$ with $\Theta_0 = 0$ built from
`thetaSpatialPrefix` on the canonical static separated Lax eigenfunction. -/
noncomputable def nonperiodicTheta (U : ℤ → ℂ) (ω : ℝ) (lam : ℂ) (σ1 : ℤ)
    (t : ℝ) (n : ℤ) : ℂ :=
  thetaSpatialPrefix
      (fun m ↦ thetaSpatialStep (U m) lam
        (canonicalStaticEigenP U ω lam σ1 m)
        (canonicalStaticEigenQ U ω lam σ1 m)) n +
    I * (t : ℂ)

theorem nonperiodicTheta_def (U : ℤ → ℂ) (ω : ℝ) (lam : ℂ) (σ1 : ℤ) (t : ℝ) (n : ℤ) :
    nonperiodicTheta U ω lam σ1 t n =
      thetaSpatialPrefix
          (fun m ↦ thetaSpatialStep (U m) lam
            (canonicalStaticEigenP U ω lam σ1 m)
            (canonicalStaticEigenQ U ω lam σ1 m)) n +
        I * (t : ℂ) := by
  rfl

@[simp]
theorem nonperiodicTheta_zero_zero (U : ℤ → ℂ) (ω : ℝ) (lam : ℂ) (σ1 : ℤ) :
    nonperiodicTheta U ω lam σ1 0 0 = 0 := by
  simp [nonperiodicTheta_def]

/-- Canonical global nonperiodic second Lax-pair eigenfunction constructed via
`separatedAnsatz`, `secondLaxAnsatz`, and `nonperiodicTheta`. -/
noncomputable def nonperiodicSecondEigen (U : ℤ → ℂ) (ω : ℝ) (lam : ℂ) (σ1 : ℤ) :
    ℝ → ℤ → Fin 2 → ℂ :=
  let P := canonicalStaticEigenP U ω lam σ1
  let Q := canonicalStaticEigenQ U ω lam σ1
  separatedAnsatz ω
    (secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1))
    (secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1))

theorem nonperiodicSecondEigen_def (U : ℤ → ℂ) (ω : ℝ) (lam : ℂ) (σ1 : ℤ) :
    nonperiodicSecondEigen U ω lam σ1 =
      separatedAnsatz ω
        (secondLaxAnsatzP (fun _ ↦ canonicalStaticEigenP U ω lam σ1)
          (fun _ ↦ canonicalStaticEigenQ U ω lam σ1) (nonperiodicTheta U ω lam σ1))
        (secondLaxAnsatzQ (fun _ ↦ canonicalStaticEigenP U ω lam σ1)
          (fun _ ↦ canonicalStaticEigenQ U ω lam σ1) (nonperiodicTheta U ω lam σ1)) := by
  rfl

@[simp]
theorem nonperiodicSecondEigen_apply (U : ℤ → ℂ) (ω : ℝ) (lam : ℂ) (σ1 : ℤ)
    (t : ℝ) (n : ℤ) :
    nonperiodicSecondEigen U ω lam σ1 t n =
      separatedAnsatz ω
        (secondLaxAnsatzP (fun _ ↦ canonicalStaticEigenP U ω lam σ1)
          (fun _ ↦ canonicalStaticEigenQ U ω lam σ1) (nonperiodicTheta U ω lam σ1))
        (secondLaxAnsatzQ (fun _ ↦ canonicalStaticEigenP U ω lam σ1)
          (fun _ ↦ canonicalStaticEigenQ U ω lam σ1) (nonperiodicTheta U ω lam σ1)) t n := by
  rfl

private theorem norm_separatedAnsatz_eq_max (ω : ℝ) (P Q : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) :
    ‖separatedAnsatz ω P Q t n‖ = max ‖P t n‖ ‖Q t n‖ := by
  have he1 : ‖exp (I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have he2 : ‖exp (-I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show -I * (ω : ℂ) * (t : ℂ) = ((-(ω * t) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  rw [Pi.norm_def]
  have h0 : ‖separatedAnsatz ω P Q t n 0‖ = ‖P t n‖ := by
    rw [separatedAnsatz_zero, norm_mul, he1, mul_one]
  have h1 : ‖separatedAnsatz ω P Q t n 1‖ = ‖Q t n‖ := by
    rw [separatedAnsatz_one, norm_mul, he2, mul_one]
  have hfin2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ‖separatedAnsatz ω P Q t n i‖₊) =
      max ‖separatedAnsatz ω P Q t n 0‖₊ ‖separatedAnsatz ω P Q t n 1‖₊ := by
    rw [hfin2, Finset.sup_insert, Finset.sup_singleton]
  rw [hsup, NNReal.coe_max, coe_nnNorm, coe_nnNorm, h0, h1]

/-- Complete specification of `nonperiodicSecondEigen`: it solves the non-standard Lax pair, is
everywhere nonzero, produces an Ablowitz--Ladik solution under the one-fold Darboux transformation,
and grows without bound as $t \to \pm \infty$ at every lattice site. -/
theorem nonperiodicSecondEigen_spec {U : ℤ → ℂ} {ω : ℝ} {lam : ℂ} {σ1 : ℤ}
    (hU : IsStandingWaveProfile U ω) (hlam : lam ≠ 0)
    (hPQ : IsStaticSeparatedLaxSolution U ω lam
      (canonicalStaticEigenP U ω lam σ1) (canonicalStaticEigenQ U ω lam σ1))
    (hnt : ∀ n : ℤ,
      canonicalStaticEigenP U ω lam σ1 n ≠ 0 ∨ canonicalStaticEigenQ U ω lam σ1 n ≠ 0)
    (hdth : ∀ n : ℤ, thetaTimeDeriv (U n) (U (n - 1)) lam
      (canonicalStaticEigenP U ω lam σ1 n) (canonicalStaticEigenQ U ω lam σ1 n) = I) :
    IsLaxPairSolution (standingWave U ω) lam (nonperiodicSecondEigen U ω lam σ1) ∧
    (∀ t n, nonperiodicSecondEigen U ω lam σ1 t n ≠ 0) ∧
    IsAblowitzLadikSolution
      (darbouxPotentialSeq (standingWave U ω) lam (nonperiodicSecondEigen U ω lam σ1)) ∧
    (∀ n : ℤ,
      Tendsto (fun t : ℝ ↦ ‖nonperiodicSecondEigen U ω lam σ1 t n‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ ‖nonperiodicSecondEigen U ω lam σ1 t n‖) atBot atTop) := by
  have hex := exists_theta_linear_in_t_of_thetaTimeDeriv_eq_I hlam hPQ hnt hdth
  have hsep : IsSeparatedLaxSolution U ω lam
      (secondLaxAnsatzP (fun _ ↦ canonicalStaticEigenP U ω lam σ1)
        (fun _ ↦ canonicalStaticEigenQ U ω lam σ1) (nonperiodicTheta U ω lam σ1))
      (secondLaxAnsatzQ (fun _ ↦ canonicalStaticEigenP U ω lam σ1)
        (fun _ ↦ canonicalStaticEigenQ U ω lam σ1) (nonperiodicTheta U ω lam σ1)) := hex.2.2.1
  have hlax : IsLaxPairSolution (standingWave U ω) lam (nonperiodicSecondEigen U ω lam σ1) := by
    rw [nonperiodicSecondEigen_def, isLaxPairSolution_standingWave_iff]
    exact hsep
  have hnz : ∀ t n, nonperiodicSecondEigen U ω lam σ1 t n ≠ 0 := by
    intro t n hz
    have h0 : secondLaxAnsatzP (fun _ ↦ canonicalStaticEigenP U ω lam σ1)
        (fun _ ↦ canonicalStaticEigenQ U ω lam σ1) (nonperiodicTheta U ω lam σ1) t n = 0 := by
      have hc := congrFun hz 0
      simp only [nonperiodicSecondEigen_apply, separatedAnsatz_zero, Pi.zero_apply,
        mul_eq_zero, Complex.exp_ne_zero, or_false] at hc
      exact hc
    have h1 : secondLaxAnsatzQ (fun _ ↦ canonicalStaticEigenP U ω lam σ1)
        (fun _ ↦ canonicalStaticEigenQ U ω lam σ1) (nonperiodicTheta U ω lam σ1) t n = 0 := by
      have hc := congrFun hz 1
      simp only [nonperiodicSecondEigen_apply, separatedAnsatz_one, Pi.zero_apply,
        mul_eq_zero, Complex.exp_ne_zero, or_false] at hc
      exact hc
    have hW := wronskian_secondLaxAnsatz
      (P := fun _ ↦ canonicalStaticEigenP U ω lam σ1)
      (Q := fun _ ↦ canonicalStaticEigenQ U ω lam σ1)
      (θ := nonperiodicTheta U ω lam σ1) (t := t) (n := n) (hnt n)
    rw [h0, h1, mul_zero, mul_zero, sub_self] at hW
    exact zero_ne_one hW
  have hAL : IsAblowitzLadikSolution
      (darbouxPotentialSeq (standingWave U ω) lam (nonperiodicSecondEigen U ω lam σ1)) :=
    isAblowitzLadikSolution_darboux ((isAblowitzLadikSolution_standingWave_iff _ _).2 hU)
      hlam hlax ⟨0, 0, hnz 0 0⟩
  have hbd : ∀ n : ℤ,
      Tendsto (fun t : ℝ ↦ ‖nonperiodicSecondEigen U ω lam σ1 t n‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ ‖nonperiodicSecondEigen U ω lam σ1 t n‖) atBot atTop := by
    intro n
    have hnorm : (fun t : ℝ ↦ ‖nonperiodicSecondEigen U ω lam σ1 t n‖) =
        fun t : ℝ ↦
          max ‖secondLaxAnsatzP (fun _ ↦ canonicalStaticEigenP U ω lam σ1)
                (fun _ ↦ canonicalStaticEigenQ U ω lam σ1)
                (nonperiodicTheta U ω lam σ1) t n‖
              ‖secondLaxAnsatzQ (fun _ ↦ canonicalStaticEigenP U ω lam σ1)
                (fun _ ↦ canonicalStaticEigenQ U ω lam σ1)
                (nonperiodicTheta U ω lam σ1) t n‖ :=
      funext fun t ↦ by rw [nonperiodicSecondEigen_apply, norm_separatedAnsatz_eq_max]
    rw [hnorm]
    exact hex.2.2.2 n
  exact ⟨hlax, hnz, hAL, hbd⟩

/-! ### Evaluation and rational expansion at $\theta = 0$ -/

/-- Substituting the nonperiodic second solution ansatz at $\theta = 0$ into the one-fold Darboux
transformation yields the explicit rational evaluation in terms of $(u, p, q)$. -/
theorem darbouxPotential_secondLaxAnsatz_at_zero {u lam1 p q : ℂ}
    (hlam1 : lam1 ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0) :
    let d : ℂ := (normSq p : ℂ) + (normSq q : ℂ)
    darbouxPotential u lam1 (-starRingEnd ℂ q / d) (starRingEnd ℂ p / d) =
      -(lam1 * ((normSq lam1 : ℂ) * (normSq p : ℂ) + (normSq q : ℂ))) /
          (starRingEnd ℂ lam1 * ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ))) * u -
        (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * p * starRingEnd ℂ q) /
          (starRingEnd ℂ lam1 ^ 2 * ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ))) := by
  dsimp only
  have hl1b : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam1
  have hD_pos : 0 < normSq p + normSq q := by
    rcases hpq with hp | hq
    · linarith [normSq_pos.2 hp, normSq_nonneg q]
    · linarith [normSq_nonneg p, normSq_pos.2 hq]
  have hD_ne : ((normSq p : ℂ) + (normSq q : ℂ)) ≠ 0 := by exact_mod_cast hD_pos.ne'
  have hS_pos : 0 < normSq p + normSq lam1 * normSq q := by
    have hnl : 0 < normSq lam1 := normSq_pos.2 hlam1
    rcases hpq with hp | hq
    · linarith [normSq_pos.2 hp, mul_nonneg hnl.le (normSq_nonneg q)]
    · linarith [normSq_nonneg p, mul_pos hnl (normSq_pos.2 hq)]
  have hS_ne : (normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ) ≠ 0 := by
    exact_mod_cast hS_pos.ne'
  have hnp : (normSq (-starRingEnd ℂ q / ((normSq p : ℂ) + (normSq q : ℂ))) : ℂ) =
      (normSq q : ℂ) / ((normSq p : ℂ) + (normSq q : ℂ)) ^ 2 := by
    rw [normSq_div, normSq_neg, normSq_conj]
    have hd : (normSq ((normSq p : ℂ) + (normSq q : ℂ)) : ℂ) =
        ((normSq p : ℂ) + (normSq q : ℂ)) ^ 2 := by
      rw [← ofReal_add, normSq_ofReal, ofReal_mul, sq]
    rw [ofReal_div, hd]
  have hnq : (normSq (starRingEnd ℂ p / ((normSq p : ℂ) + (normSq q : ℂ))) : ℂ) =
      (normSq p : ℂ) / ((normSq p : ℂ) + (normSq q : ℂ)) ^ 2 := by
    rw [normSq_div, normSq_conj]
    have hd : (normSq ((normSq p : ℂ) + (normSq q : ℂ)) : ℂ) =
        ((normSq p : ℂ) + (normSq q : ℂ)) ^ 2 := by
      rw [← ofReal_add, normSq_ofReal, ofReal_mul, sq]
    rw [ofReal_div, hd]
  have hprod :
      (-starRingEnd ℂ q / ((normSq p : ℂ) + (normSq q : ℂ))) *
          starRingEnd ℂ (starRingEnd ℂ p / ((normSq p : ℂ) + (normSq q : ℂ))) =
        -(p * starRingEnd ℂ q) / ((normSq p : ℂ) + (normSq q : ℂ)) ^ 2 := by
    rw [map_div₀, conj_conj, ← ofReal_add, conj_ofReal, ofReal_add, div_mul_div_comm, ← sq]
    congr 1
    ring
  rw [darbouxPotential_def, hnp, hnq, mul_assoc _ (-starRingEnd ℂ q / _), hprod]
  field_simp [hl1b, hD_ne, hS_ne]
  ring

/-- Rational squared-eigenfunction expansion of the $\theta = 0$ one-fold Darboux potential for
real standing-wave values $u, u_{-1} \in \mathbb{R}$. -/
theorem darbouxPotential_secondLaxAnsatz_at_zero_sqEigen {u um1 : ℝ} {lam1 S p q : ℂ}
    (hlam1 : lam1 ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hp2 : p ^ 2 = lam1 * (u : ℂ) - lam1⁻¹ * (um1 : ℂ))
    (hq2 : q ^ 2 = lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ))
    (hpq : p * q = S - (u : ℂ) * (um1 : ℂ)) :
    let d : ℂ := (normSq p : ℂ) + (normSq q : ℂ)
    let lamb : ℂ := starRingEnd ℂ lam1
    let den : ℂ :=
      (lamb * (u : ℂ) - lamb⁻¹ * (um1 : ℂ)) * (S - (u : ℂ) * (um1 : ℂ)) +
        (normSq lam1 : ℂ) * (lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ)) *
          (starRingEnd ℂ S - (u : ℂ) * (um1 : ℂ))
    den ≠ 0 ∧
    darbouxPotential (u : ℂ) lam1 (-starRingEnd ℂ q / d) (starRingEnd ℂ p / d) =
      -(lam1 / lamb) *
          ((normSq lam1 : ℂ) * (lamb * (u : ℂ) - lamb⁻¹ * (um1 : ℂ)) *
              (S - (u : ℂ) * (um1 : ℂ)) +
            (lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ)) *
              (starRingEnd ℂ S - (u : ℂ) * (um1 : ℂ))) / den * (u : ℂ) +
        (lam1 / lamb ^ 2) *
          (((normSq lam1 : ℂ) ^ 2 - 1) * (S - (u : ℂ) * (um1 : ℂ)) *
            (starRingEnd ℂ S - (u : ℂ) * (um1 : ℂ))) / den := by
  dsimp only
  have hl1b : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam1
  have hfac_ne : starRingEnd ℂ p * q ≠ 0 := mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hp) hq
  have hS_pos : 0 < normSq p + normSq lam1 * normSq q :=
    add_pos (normSq_pos.2 hp) (mul_pos (normSq_pos.2 hlam1) (normSq_pos.2 hq))
  have hS_ne : (normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ) ≠ 0 := by
    exact_mod_cast hS_pos.ne'
  have hp2c : starRingEnd ℂ p ^ 2 =
      starRingEnd ℂ lam1 * (u : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (um1 : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hp2
    simpa only [map_pow, map_sub, map_mul, map_inv₀, conj_ofReal] using hc
  have hpqc : starRingEnd ℂ p * starRingEnd ℂ q = starRingEnd ℂ S - (u : ℂ) * (um1 : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hpq
    simpa only [map_mul, map_sub, conj_ofReal] using hc
  have hnp_mul : (normSq p : ℂ) * (starRingEnd ℂ p * q) =
      (starRingEnd ℂ lam1 * (u : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (um1 : ℂ)) *
        (S - (u : ℂ) * (um1 : ℂ)) := by
    rw [← mul_conj p, ← hp2c, ← hpq]; ring
  have hnq_mul : (normSq q : ℂ) * (starRingEnd ℂ p * q) =
      (lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ)) * (starRingEnd ℂ S - (u : ℂ) * (um1 : ℂ)) := by
    rw [← mul_conj q, ← hq2, ← hpqc]; ring
  have hpq_mul : (p * starRingEnd ℂ q) * (starRingEnd ℂ p * q) =
      (S - (u : ℂ) * (um1 : ℂ)) * (starRingEnd ℂ S - (u : ℂ) * (um1 : ℂ)) := by
    calc (p * starRingEnd ℂ q) * (starRingEnd ℂ p * q)
        = (p * q) * (starRingEnd ℂ p * starRingEnd ℂ q) := by ring
      _ = (S - (u : ℂ) * (um1 : ℂ)) * (starRingEnd ℂ S - (u : ℂ) * (um1 : ℂ)) := by
          rw [hpq, hpqc]
  set den : ℂ :=
    (starRingEnd ℂ lam1 * (u : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (um1 : ℂ)) *
        (S - (u : ℂ) * (um1 : ℂ)) +
      (normSq lam1 : ℂ) * (lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ)) *
        (starRingEnd ℂ S - (u : ℂ) * (um1 : ℂ))
  have hden_rel : ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ)) *
      (starRingEnd ℂ p * q) = den := by
    dsimp only [den]
    calc ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ)) * (starRingEnd ℂ p * q)
        = (normSq p : ℂ) * (starRingEnd ℂ p * q) +
            (normSq lam1 : ℂ) * ((normSq q : ℂ) * (starRingEnd ℂ p * q)) := by ring
      _ = den := by rw [hnp_mul, hnq_mul]; dsimp only [den]; ring
  have hden_ne : den ≠ 0 := by
    rw [← hden_rel]
    exact mul_ne_zero hS_ne hfac_ne
  refine ⟨hden_ne, ?_⟩
  rw [darbouxPotential_secondLaxAnsatz_at_zero hlam1 (Or.inl hp)]
  apply mul_right_cancel₀ hden_ne
  conv_lhs => rw [← hden_rel]
  have hL :
      (-(lam1 * ((normSq lam1 : ℂ) * (normSq p : ℂ) + (normSq q : ℂ))) /
            (starRingEnd ℂ lam1 * ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ))) *
            (u : ℂ) -
          (lam1 * (1 - (normSq lam1 : ℂ) ^ 2) * p * starRingEnd ℂ q) /
            (starRingEnd ℂ lam1 ^ 2 *
              ((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ)))) *
        (((normSq p : ℂ) + (normSq lam1 : ℂ) * (normSq q : ℂ)) * (starRingEnd ℂ p * q)) =
      -(lam1 / starRingEnd ℂ lam1) *
          ((normSq lam1 : ℂ) * ((normSq p : ℂ) * (starRingEnd ℂ p * q)) +
            ((normSq q : ℂ) * (starRingEnd ℂ p * q))) * (u : ℂ) +
        (lam1 / starRingEnd ℂ lam1 ^ 2) *
          (((normSq lam1 : ℂ) ^ 2 - 1) * ((p * starRingEnd ℂ q) * (starRingEnd ℂ p * q))) := by
    field_simp [hl1b, hS_ne]
    ring
  have hR :
      (-(lam1 / starRingEnd ℂ lam1) *
            ((normSq lam1 : ℂ) *
                (starRingEnd ℂ lam1 * (u : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (um1 : ℂ)) *
                (S - (u : ℂ) * (um1 : ℂ)) +
              (lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ)) * (starRingEnd ℂ S - (u : ℂ) * (um1 : ℂ))) /
            den * (u : ℂ) +
          (lam1 / starRingEnd ℂ lam1 ^ 2) *
            (((normSq lam1 : ℂ) ^ 2 - 1) * (S - (u : ℂ) * (um1 : ℂ)) *
              (starRingEnd ℂ S - (u : ℂ) * (um1 : ℂ))) / den) * den =
      -(lam1 / starRingEnd ℂ lam1) *
          ((normSq lam1 : ℂ) *
              (starRingEnd ℂ lam1 * (u : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (um1 : ℂ)) *
              (S - (u : ℂ) * (um1 : ℂ)) +
            (lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ)) *
              (starRingEnd ℂ S - (u : ℂ) * (um1 : ℂ))) * (u : ℂ) +
        (lam1 / starRingEnd ℂ lam1 ^ 2) *
          (((normSq lam1 : ℂ) ^ 2 - 1) * (S - (u : ℂ) * (um1 : ℂ)) *
            (starRingEnd ℂ S - (u : ℂ) * (um1 : ℂ))) := by
    field_simp [hden_ne]
  rw [hL, hR, hnp_mul, hnq_mul, hpq_mul]
  ring

/-! ### General root symmetries of `nonperiodicSecondEigen` Darboux potentials -/

private theorem darbouxPotential_smul {u lam p q c : ℂ} (hc : c ≠ 0) :
    darbouxPotential u lam (c * p) (c * q) = darbouxPotential u lam p q := by
  rw [darbouxPotential_def, darbouxPotential_def, normSq_mul, normSq_mul, map_mul]
  have hnc : (normSq c : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos.2 hc).ne'
  have hcpq : (c * p) * (starRingEnd ℂ c * starRingEnd ℂ q) =
      (normSq c : ℂ) * (p * starRingEnd ℂ q) := by
    rw [← mul_conj c]; ring
  rw [mul_assoc _ (c * p), hcpq]
  simp only [ofReal_mul]
  field_simp [hnc]

private theorem darbouxPotential_pm_I_phase (u lam ε p q : ℂ) (hε : ε ^ 2 = 1) :
    darbouxPotential u (-lam) (I * ε * p) (-I * ε * q) = darbouxPotential u lam p q := by
  rw [darbouxPotential_def, darbouxPotential_def]
  have hεn : normSq ε = 1 := by
    have h : (normSq ε : ℂ) = 1 := by
      rw [normSq_eq_norm_sq]
      have hn : ‖ε‖ ^ 2 = 1 := by
        have h1 := congrArg norm hε
        rw [norm_pow, norm_one] at h1
        nlinarith [norm_nonneg ε]
      exact_mod_cast hn
    exact ofReal_inj.1 h
  have hnp : normSq (I * ε * p) = normSq p := by simp [normSq_mul, normSq_I, hεn]
  have hnq : normSq (-I * ε * q) = normSq q := by simp [normSq_mul, normSq_neg, normSq_I, hεn]
  have hεc : ε * starRingEnd ℂ ε = 1 := by
    simpa only [← mul_conj, ofReal_one] using congrArg ((↑) : ℝ → ℂ) hεn
  have hprod : (I * ε * p) * starRingEnd ℂ (-I * ε * q) = -(p * starRingEnd ℂ q) := by
    simp only [map_mul, map_neg, conj_I, neg_neg]
    rw [show (I * ε * p) * (I * starRingEnd ℂ ε * starRingEnd ℂ q) =
        I ^ 2 * (ε * starRingEnd ℂ ε) * (p * starRingEnd ℂ q) by ring, I_sq, hεc]
    ring
  rw [hnp, hnq, normSq_neg, map_neg, mul_assoc _ (I * ε * p), hprod]
  simp only [div_eq_mul_inv, neg_mul, mul_neg, inv_neg, neg_neg, neg_sq]
  ring

private theorem thetaSpatialStep_pm_I_phase (u lam ε p q : ℂ) (hε : ε ^ 2 = 1) :
    thetaSpatialStep u (-lam) (I * ε * p) (-I * ε * q) = thetaSpatialStep u lam p q := by
  have hεn : normSq ε = 1 := by
    rw [normSq_eq_norm_sq]
    have h1 := congrArg norm hε
    rw [norm_pow, norm_one] at h1
    nlinarith [norm_nonneg ε]
  have hnp : normSq (I * ε * p) = normSq p := by simp [normSq_mul, normSq_I, hεn]
  have hnq : normSq (-I * ε * q) = normSq q := by simp [normSq_mul, normSq_neg, normSq_I, hεn]
  have hεc : starRingEnd ℂ ε = ε := by
    have h : ε * starRingEnd ℂ ε = 1 := by
      simpa only [← mul_conj, ofReal_one] using congrArg ((↑) : ℝ → ℂ) hεn
    have h' := congrArg (ε * ·) h
    rw [← mul_assoc, ← sq, hε, one_mul, mul_one] at h'
    exact h'
  have h1 : starRingEnd ℂ (I * ε * p) * (-I * ε * q) = -(starRingEnd ℂ p * q) := by
    simp only [map_mul, conj_I, hεc]
    rw [show (-I * ε * starRingEnd ℂ p) * (-I * ε * q) =
        I ^ 2 * ε ^ 2 * (starRingEnd ℂ p * q) by ring, I_sq, hε]
    ring
  have h2 : (I * ε * p) * starRingEnd ℂ (-I * ε * q) = -(p * starRingEnd ℂ q) := by
    simp only [map_mul, map_neg, conj_I, neg_neg, hεc]
    rw [show (I * ε * p) * (I * ε * starRingEnd ℂ q) =
        I ^ 2 * ε ^ 2 * (p * starRingEnd ℂ q) by ring, I_sq, hε]
    ring
  have hDel : thetaDelta u (-lam) (I * ε * p) (-I * ε * q) = thetaDelta u lam p q := by
    rw [thetaDelta_def, thetaDelta_def, normSq_neg, map_neg, hnp, hnq,
      mul_assoc _ (starRingEnd ℂ (I * ε * p)), h1, mul_assoc _ (I * ε * p), h2]
    ring
  rw [thetaSpatialStep_def, thetaSpatialStep_def, hDel, hnp, hnq, normSq_neg, map_neg]
  have hp2 : starRingEnd ℂ (I * ε * p) ^ 2 = -starRingEnd ℂ p ^ 2 := by
    simp only [map_mul, conj_I, hεc]
    rw [show (-I * ε * starRingEnd ℂ p) ^ 2 = I ^ 2 * ε ^ 2 * starRingEnd ℂ p ^ 2 by ring,
      I_sq, hε]
    ring
  have hq2 : starRingEnd ℂ (-I * ε * q) ^ 2 = -starRingEnd ℂ q ^ 2 := by
    simp only [map_mul, map_neg, conj_I, neg_neg, hεc]
    rw [show (I * ε * starRingEnd ℂ q) ^ 2 = I ^ 2 * ε ^ 2 * starRingEnd ℂ q ^ 2 by ring,
      I_sq, hε]
    ring
  have hpq : starRingEnd ℂ (I * ε * p) * starRingEnd ℂ (-I * ε * q) =
      starRingEnd ℂ p * starRingEnd ℂ q := by
    simp only [map_mul, map_neg, conj_I, neg_neg, hεc]
    rw [show (-I * ε * starRingEnd ℂ p) * (I * ε * starRingEnd ℂ q) =
        -(I ^ 2) * ε ^ 2 * (starRingEnd ℂ p * starRingEnd ℂ q) by ring, I_sq, hε]
    ring
  congr 1
  rw [hp2, hq2, mul_assoc _ (starRingEnd ℂ (I * ε * p)), hpq, ← mul_assoc _ (starRingEnd ℂ p)]
  ring

private theorem smul_sq_eq_one_of_pair {c a b p q : ℂ}
    (ha : a ^ 2 = p ^ 2) (hb : b ^ 2 = q ^ 2) (hca : a = c * p) (hcb : b = c * q)
    (hpq : 0 < normSq p + normSq q) : c ^ 2 = 1 := by
  have hnz : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hz
    push Not at hz
    rw [hz.1, hz.2, map_zero, add_zero] at hpq
    exact lt_irrefl _ hpq
  rcases hnz with hp | hq
  · rw [hca, mul_pow] at ha
    have h0 : (c ^ 2 - 1) * p ^ 2 = 0 := by linear_combination ha
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (pow_ne_zero 2 hp))
  · rw [hcb, mul_pow] at hb
    have h0 : (c ^ 2 - 1) * q ^ 2 = 0 := by linear_combination hb
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (pow_ne_zero 2 hq))

private theorem thetaSpatialStep_smul_of_sq_eq_one (u lam c a b : ℂ) (hc2 : c ^ 2 = 1) :
    thetaSpatialStep u lam (c * a) (c * b) = thetaSpatialStep u lam a b := by
  rcases sq_eq_one_iff.1 hc2 with rfl | rfl
  · simp
  · simp only [thetaSpatialStep_def, thetaDelta_def, neg_one_mul, normSq_neg, map_neg]
    ring_nf

/-- Spectral sign reflection $\lambda \mapsto -\lambda$ preserves the one-fold Darboux solution
constructed from `nonperiodicSecondEigen` whenever the non-degeneracy guard holds. -/
theorem darbouxPotentialSeq_nonperiodicSecondEigen_neg {U : ℤ → ℂ} {ω : ℝ} {lam : ℂ} {σ1 : ℤ}
    (hU : IsStandingWaveProfile U ω) (hF0 : conservedF0 U 0 = 0) (hlam : lam ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1)
    (hω1 : (ω : ℂ) = 1 / 2 * (lam ^ 2 + lam⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt)
    (hnondeg2 : (-lam) * U 0 - (-lam)⁻¹ * U (-1) ≠ 0 ∨
      (-lam) * starRingEnd ℂ (U (-1)) - (-lam)⁻¹ * starRingEnd ℂ (U 0) ≠ 0)
    (t : ℝ) (n : ℤ) :
    darbouxPotentialSeq (standingWave U ω) (-lam)
        (nonperiodicSecondEigen U ω (-lam) σ1) t n =
      darbouxPotentialSeq (standingWave U ω) lam
        (nonperiodicSecondEigen U ω lam σ1) t n := by
  have hω2 : (ω : ℂ) = 1 / 2 * ((-lam) ^ 2 + (-lam)⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt := by
    simpa only [neg_sq, inv_neg] using hω1
  have hstat1 := (canonicalStaticEigen_spec hU hF0 hlam hσ hω1).1
  have hsq1 := (canonicalStaticEigen_spec hU hF0 hlam hσ hω1).2
  have hsq2 := (canonicalStaticEigen_spec hU hF0 (neg_ne_zero.2 hlam) hσ hω2).2
  set P := canonicalStaticEigenP U ω lam σ1
  set Q := canonicalStaticEigenQ U ω lam σ1
  set Pm := canonicalStaticEigenP U ω (-lam) σ1
  set Qm := canonicalStaticEigenQ U ω (-lam) σ1
  let altP : ℤ → ℂ := fun m ↦ I * (-1 : ℂ) ^ m * P m
  let altQ : ℤ → ℂ := fun m ↦ -I * (-1 : ℂ) ^ m * Q m
  have halt_stat : IsStaticSeparatedLaxSolution U ω (-lam) altP altQ := by
    rw [isStaticSeparatedLaxSolution_iff]
    obtain ⟨hsp1, htm1⟩ := (isStaticSeparatedLaxSolution_iff U ω lam P Q).1 hstat1
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨hPf, hQf⟩ := hsp1 m
      have hp1 : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by rw [zpow_add₀ (by norm_num)]; ring
      dsimp only [altP, altQ]
      rw [hp1, hPf, hQf]
      refine ⟨by ring, ?_⟩
      simp only [inv_neg]; ring
    · obtain ⟨hPt, hQt⟩ := htm1 m
      have hW : separatedLaxW U (-lam) m = separatedLaxW U lam m := by
        simp [separatedLaxW_def, inv_neg]
      dsimp only [altP, altQ]
      rw [hW]
      simp only [inv_neg]
      refine ⟨?_, ?_⟩
      · linear_combination I * (-1 : ℂ) ^ m * hPt
      · linear_combination -I * (-1 : ℂ) ^ m * hQt
  obtain ⟨c, hc⟩ := staticSeparatedLaxSolution_eq_smul_of_nondeg hU hF0 (neg_ne_zero.2 hlam)
    hσ hω2 hnondeg2 halt_stat
  have hc2 : c ^ 2 = 1 := smul_sq_eq_one_of_pair
    (by dsimp only [altP]; rw [zpow_zero, mul_one, mul_pow, I_sq, (hsq1 0).1, (hsq2 0).1]
        simp only [inv_neg]; ring)
    (by dsimp only [altQ]; rw [zpow_zero, mul_one, mul_pow, neg_sq, I_sq, (hsq1 0).2.1,
          (hsq2 0).2.1]
        simp only [inv_neg]; ring)
    (hc 0).1 (hc 0).2 (canonicalStaticEigen_normSq_add_pos hU hF0 (neg_ne_zero.2 hlam) hσ hω2
      hnondeg2 0)
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hc2; exact zero_ne_one hc2
  have hc_pm : c = 1 ∨ c = -1 := sq_eq_one_iff.1 hc2
  have hc_conj : starRingEnd ℂ c = c := by rcases hc_pm with rfl | rfl <;> simp
  have hnc : normSq c = 1 := by rcases hc_pm with rfl | rfl <;> simp
  have hm1_sq : ∀ k : ℤ, ((-1 : ℂ) ^ k) ^ 2 = 1 := fun k ↦ by
    rw [sq, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; simp
  have hstep : ∀ m, thetaSpatialStep (U m) (-lam) (Pm m) (Qm m) =
      thetaSpatialStep (U m) lam (P m) (Q m) := by
    intro m
    have hm := hc m
    have hPm : Pm m = c * altP m := by rw [hm.1, ← mul_assoc, ← sq, hc2, one_mul]
    have hQm : Qm m = c * altQ m := by rw [hm.2, ← mul_assoc, ← sq, hc2, one_mul]
    rw [hPm, hQm, thetaSpatialStep_smul_of_sq_eq_one _ _ _ _ _ hc2]
    exact thetaSpatialStep_pm_I_phase (U m) lam ((-1 : ℂ) ^ m) (P m) (Q m) (hm1_sq m)
  have hth : nonperiodicTheta U ω (-lam) σ1 t n = nonperiodicTheta U ω lam σ1 t n := by
    rw [nonperiodicTheta_def, nonperiodicTheta_def]
    congr 2
    ext m
    exact hstep m
  rw [darbouxPotentialSeq_apply, darbouxPotentialSeq_apply, nonperiodicSecondEigen_apply,
    nonperiodicSecondEigen_apply, standingWave_def, separatedAnsatz_zero, separatedAnsatz_one,
    separatedAnsatz_zero, separatedAnsatz_one]
  have hPm : Pm n = c * altP n := by rw [(hc n).1, ← mul_assoc, ← sq, hc2, one_mul]
  have hQm : Qm n = c * altQ n := by rw [(hc n).2, ← mul_assoc, ← sq, hc2, one_mul]
  have hPhat :
      secondLaxAnsatzP (fun _ ↦ Pm) (fun _ ↦ Qm) (nonperiodicTheta U ω (-lam) σ1) t n =
        c * (I * (-1 : ℂ) ^ n *
          secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) t n) := by
    simp only [secondLaxAnsatzP_apply, hPm, hQm, hth, hnc, one_mul, map_mul, hc_conj]
    have haltn : normSq (altP n) = normSq (P n) ∧ normSq (altQ n) = normSq (Q n) := by
      have h1 : normSq ((-1 : ℂ) ^ n) = 1 := by
        rw [normSq_eq_norm_sq, norm_zpow, norm_neg, norm_one, one_zpow, one_pow]
      exact ⟨by simp [altP, normSq_mul, normSq_I, h1],
        by simp [altQ, normSq_mul, normSq_neg, normSq_I, h1]⟩
    rw [haltn.1, haltn.2]
    dsimp only [altP, altQ]
    have hstar : starRingEnd ℂ (-I * (-1 : ℂ) ^ n * Q n) =
        I * (-1 : ℂ) ^ n * starRingEnd ℂ (Q n) := by
      have hre : starRingEnd ℂ ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
        simp only [map_zpow₀, map_neg, map_one]
      simp only [map_mul, map_neg, conj_I, hre]; ring
    rw [hstar]
    ring
  have hQhat :
      secondLaxAnsatzQ (fun _ ↦ Pm) (fun _ ↦ Qm) (nonperiodicTheta U ω (-lam) σ1) t n =
        c * (-I * (-1 : ℂ) ^ n *
          secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) t n) := by
    simp only [secondLaxAnsatzQ_apply, hPm, hQm, hth, hnc, one_mul, map_mul, hc_conj]
    have haltn : normSq (altP n) = normSq (P n) ∧ normSq (altQ n) = normSq (Q n) := by
      have h1 : normSq ((-1 : ℂ) ^ n) = 1 := by
        rw [normSq_eq_norm_sq, norm_zpow, norm_neg, norm_one, one_zpow, one_pow]
      exact ⟨by simp [altP, normSq_mul, normSq_I, h1],
        by simp [altQ, normSq_mul, normSq_neg, normSq_I, h1]⟩
    rw [haltn.1, haltn.2]
    dsimp only [altP, altQ]
    have hstar : starRingEnd ℂ (I * (-1 : ℂ) ^ n * P n) =
        -I * (-1 : ℂ) ^ n * starRingEnd ℂ (P n) := by
      have hre : starRingEnd ℂ ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
        simp only [map_zpow₀, map_neg, map_one]
      simp only [map_mul, conj_I, hre]
    rw [hstar]
    ring
  rw [hPhat, hQhat]
  have hfac : ∀ u₀ p₀ q₀ : ℂ,
      darbouxPotential u₀ (-lam)
        (c * (I * (-1 : ℂ) ^ n * p₀) * exp (I * (ω : ℂ) * (t : ℂ)))
        (c * (-I * (-1 : ℂ) ^ n * q₀) * exp (-I * (ω : ℂ) * (t : ℂ))) =
      darbouxPotential u₀ lam (p₀ * exp (I * (ω : ℂ) * (t : ℂ)))
        (q₀ * exp (-I * (ω : ℂ) * (t : ℂ))) := by
    intro u₀ p₀ q₀
    rw [show c * (I * (-1 : ℂ) ^ n * p₀) * exp (I * (ω : ℂ) * (t : ℂ)) =
        c * (I * (-1 : ℂ) ^ n * (p₀ * exp (I * (ω : ℂ) * (t : ℂ)))) by ring,
      show c * (-I * (-1 : ℂ) ^ n * q₀) * exp (-I * (ω : ℂ) * (t : ℂ)) =
        c * (-I * (-1 : ℂ) ^ n * (q₀ * exp (-I * (ω : ℂ) * (t : ℂ)))) by ring,
      darbouxPotential_smul hc_ne,
      darbouxPotential_pm_I_phase _ _ _ _ _ (hm1_sq n)]
  exact hfac _ _ _

private theorem darbouxPotential_inv_conj_swap (u : ℝ) {lam : ℂ} (hlam : lam ≠ 0) (p q : ℂ) :
    darbouxPotential (u : ℂ) (starRingEnd ℂ lam)⁻¹
      (-I * starRingEnd ℂ q) (I * starRingEnd ℂ p) =
    darbouxPotential (u : ℂ) lam p q := by
  have hlb : starRingEnd ℂ lam ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam
  have hnl : (normSq lam : ℂ) = lam * starRingEnd ℂ lam := (mul_conj lam).symm
  rw [darbouxPotential_def, darbouxPotential_def]
  have h1 : normSq (starRingEnd ℂ lam)⁻¹ = (normSq lam)⁻¹ := by
    rw [normSq_inv, normSq_conj]
  have h2 : normSq (-I * starRingEnd ℂ q) = normSq q := by
    simp [normSq_mul, normSq_neg, normSq_I, normSq_conj]
  have h3 : normSq (I * starRingEnd ℂ p) = normSq p := by
    simp [normSq_mul, normSq_I, normSq_conj]
  have h4 : starRingEnd ℂ (starRingEnd ℂ lam)⁻¹ = lam⁻¹ := by
    rw [map_inv₀, conj_conj]
  have h5 : (-I * starRingEnd ℂ q) * starRingEnd ℂ (I * starRingEnd ℂ p) =
      -(p * starRingEnd ℂ q) := by
    simp only [map_mul, conj_I, conj_conj]
    rw [show (-I * starRingEnd ℂ q) * (-I * p) = I ^ 2 * (p * starRingEnd ℂ q) by ring, I_sq]
    ring
  rw [h1, h2, h3, h4, ofReal_inv]
  rw [mul_assoc _ (-I * starRingEnd ℂ q), h5, hnl]
  field_simp [hlam, hlb]
  ring

private theorem thetaSpatialStep_inv_conj_real (u : ℝ) {lam : ℂ} (hlam : lam ≠ 0) (p q : ℂ) :
    thetaSpatialStep (u : ℂ) (starRingEnd ℂ lam)⁻¹
        (I * starRingEnd ℂ q) (-I * starRingEnd ℂ p) =
      -starRingEnd ℂ (thetaSpatialStep (u : ℂ) lam p q) := by
  have hlb : starRingEnd ℂ lam ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam
  have hnl : (normSq lam : ℂ) = lam * starRingEnd ℂ lam := (mul_conj lam).symm
  have h1 : normSq (starRingEnd ℂ lam)⁻¹ = (normSq lam)⁻¹ := by
    rw [normSq_inv, normSq_conj]
  have h2 : normSq (I * starRingEnd ℂ q) = normSq q := by
    simp [normSq_mul, normSq_I, normSq_conj]
  have h3 : normSq (-I * starRingEnd ℂ p) = normSq p := by
    simp [normSq_mul, normSq_neg, normSq_I, normSq_conj]
  have h4 : starRingEnd ℂ (starRingEnd ℂ lam)⁻¹ = lam⁻¹ := by
    rw [map_inv₀, conj_conj]
  have hDel : thetaDelta (u : ℂ) (starRingEnd ℂ lam)⁻¹
      (I * starRingEnd ℂ q) (-I * starRingEnd ℂ p) =
      (normSq lam : ℂ)⁻¹ ^ 2 * thetaDelta (u : ℂ) lam p q := by
    rw [thetaDelta_def, thetaDelta_def, h1, h2, h3, h4, ofReal_inv]
    simp only [map_mul, map_neg, conj_I, conj_conj, conj_ofReal]
    rw [hnl]
    field_simp [hlam, hlb]
    ring_nf
    rw [I_sq]
    ring
  rw [thetaSpatialStep_def, thetaSpatialStep_def, hDel, h1, h2, h3, h4, ofReal_inv]
  simp only [map_div₀, map_mul, map_sub, map_add, map_one, map_pow, conj_ofReal, conj_conj,
    conj_I, map_neg]
  have hDel_c : starRingEnd ℂ (thetaDelta (u : ℂ) lam p q) = thetaDelta (u : ℂ) lam p q := by
    rw [thetaDelta_def]
    simp only [map_add, map_mul, map_sub, map_one, map_pow, conj_ofReal, conj_conj]
    ring
  rw [hDel_c, hnl]
  field_simp [hlam, hlb]
  ring_nf
  rw [I_sq]
  ring

private theorem thetaSpatialPrefix_neg_conj (step : ℤ → ℂ) (n : ℤ) :
    thetaSpatialPrefix (fun m ↦ -starRingEnd ℂ (step m)) n =
      -starRingEnd ℂ (thetaSpatialPrefix step n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := thetaSpatialPrefix_step (fun m ↦ -starRingEnd ℂ (step m)) (k : ℤ)
    have h2 := congrArg (starRingEnd ℂ) (thetaSpatialPrefix_step step (k : ℤ))
    rw [map_sub] at h2
    linear_combination h1 + ih + h2
  | pred k ih =>
    have h1 := thetaSpatialPrefix_step (fun m ↦ -starRingEnd ℂ (step m)) (-(k : ℤ) - 1)
    have h2 := congrArg (starRingEnd ℂ) (thetaSpatialPrefix_step step (-(k : ℤ) - 1))
    simp only [sub_add_cancel, map_sub] at h1 h2
    linear_combination -h1 + ih - h2

private theorem thetaSpatialPrefix_conj (step : ℤ → ℂ) (n : ℤ) :
    thetaSpatialPrefix (fun m ↦ starRingEnd ℂ (step m)) n =
      starRingEnd ℂ (thetaSpatialPrefix step n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := thetaSpatialPrefix_step (fun m ↦ starRingEnd ℂ (step m)) (k : ℤ)
    have h2 := congrArg (starRingEnd ℂ) (thetaSpatialPrefix_step step (k : ℤ))
    rw [map_sub] at h2
    linear_combination h1 + ih - h2
  | pred k ih =>
    have h1 := thetaSpatialPrefix_step (fun m ↦ starRingEnd ℂ (step m)) (-(k : ℤ) - 1)
    have h2 := congrArg (starRingEnd ℂ) (thetaSpatialPrefix_step step (-(k : ℤ) - 1))
    simp only [sub_add_cancel, map_sub] at h1 h2
    linear_combination -h1 + ih + h2

/-- Spectral reflection $\lambda \mapsto \bar{\lambda}^{-1}$ preserves the one-fold Darboux
solution constructed from `nonperiodicSecondEigen` on any real standing-wave profile, where
$\sigma_2 = \sigma_1$ when $F_1 \ge 0$ (dnoidal, $r \mapsto r^{-1}$) and $\sigma_2 = -\sigma_1$ when
$F_1 \le 0$ (cnoidal, $\lambda_1 \mapsto \bar{\lambda}_1^{-1}$). -/
theorem darbouxPotentialSeq_nonperiodicSecondEigen_inv_conj {Ur : ℤ → ℝ} {ω : ℝ} {lam : ℂ}
    {σ1 σ2 : ℤ}
    (hU : IsStandingWaveProfile (fun m ↦ (Ur m : ℂ)) ω) (hlam : lam ≠ 0)
    (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1)
    (hσ_conj : (σ2 : ℂ) * ((conservedF1 (fun m ↦ (Ur m : ℂ)) ω 0 : ℂ)).sqrt =
      starRingEnd ℂ ((σ1 : ℂ) * ((conservedF1 (fun m ↦ (Ur m : ℂ)) ω 0 : ℂ)).sqrt))
    (hω1 : (ω : ℂ) = 1 / 2 * (lam ^ 2 + lam⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 (fun m ↦ (Ur m : ℂ)) ω 0 : ℂ)).sqrt)
    (hnondeg2 : (starRingEnd ℂ lam)⁻¹ * (Ur 0 : ℂ) -
        ((starRingEnd ℂ lam)⁻¹)⁻¹ * (Ur (-1) : ℂ) ≠ 0 ∨
      (starRingEnd ℂ lam)⁻¹ * starRingEnd ℂ (Ur (-1) : ℂ) -
        ((starRingEnd ℂ lam)⁻¹)⁻¹ * starRingEnd ℂ (Ur 0 : ℂ) ≠ 0)
    (t : ℝ) (n : ℤ) :
    let U : ℤ → ℂ := fun m ↦ (Ur m : ℂ)
    darbouxPotentialSeq (standingWave U ω) (starRingEnd ℂ lam)⁻¹
        (nonperiodicSecondEigen U ω (starRingEnd ℂ lam)⁻¹ σ2) t n =
      darbouxPotentialSeq (standingWave U ω) lam
        (nonperiodicSecondEigen U ω lam σ1) t n := by
  dsimp only
  set U : ℤ → ℂ := fun m ↦ (Ur m : ℂ)
  have hUc : ∀ m : ℤ, starRingEnd ℂ (U m) = U m := fun m ↦ conj_ofReal _
  have hF0 : conservedF0 U 0 = 0 := by simp [U, conservedF0_def]
  have hlb : starRingEnd ℂ lam ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam
  have hlam2 : (starRingEnd ℂ lam)⁻¹ ≠ 0 := inv_ne_zero hlb
  have hω2 : (ω : ℂ) = 1 / 2 * (((starRingEnd ℂ lam)⁻¹) ^ 2 + (((starRingEnd ℂ lam)⁻¹)⁻¹) ^ 2) +
      (σ2 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt := by
    have hc := congrArg (starRingEnd ℂ) hω1
    simp only [conj_ofReal, map_add, map_mul, map_div₀, map_one, map_ofNat, map_pow,
      map_inv₀, map_intCast] at hc
    have hσc := hσ_conj
    rw [map_mul, map_intCast] at hσc
    rw [← hσc] at hc
    rw [inv_inv, add_comm (((starRingEnd ℂ lam)⁻¹) ^ 2)]
    exact hc
  have hstat1 := (canonicalStaticEigen_spec hU hF0 hlam hσ1 hω1).1
  have hsq1 := (canonicalStaticEigen_spec hU hF0 hlam hσ1 hω1).2
  have hsq2 := (canonicalStaticEigen_spec hU hF0 hlam2 hσ2 hω2).2
  set P := canonicalStaticEigenP U ω lam σ1
  set Q := canonicalStaticEigenQ U ω lam σ1
  set P2 := canonicalStaticEigenP U ω (starRingEnd ℂ lam)⁻¹ σ2
  set Q2 := canonicalStaticEigenQ U ω (starRingEnd ℂ lam)⁻¹ σ2
  let altP : ℤ → ℂ := fun m ↦ I * starRingEnd ℂ (Q m)
  let altQ : ℤ → ℂ := fun m ↦ -I * starRingEnd ℂ (P m)
  have halt_stat : IsStaticSeparatedLaxSolution U ω (starRingEnd ℂ lam)⁻¹ altP altQ := by
    rw [isStaticSeparatedLaxSolution_iff]
    obtain ⟨hsp1, htm1⟩ := (isStaticSeparatedLaxSolution_iff U ω lam P Q).1 hstat1
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨hPf, hQf⟩ := hsp1 m
      have hPfc := congrArg (starRingEnd ℂ) hPf
      have hQfc := congrArg (starRingEnd ℂ) hQf
      simp only [map_mul, map_add, map_neg, map_inv₀, conj_ofReal, hUc] at hPfc hQfc
      dsimp only [altP, altQ]
      simp only [hUc]
      rw [hPfc, hQfc, inv_inv]
      refine ⟨by ring, by ring⟩
    · obtain ⟨hPt, hQt⟩ := htm1 m
      have hPtc := congrArg (starRingEnd ℂ) hPt
      have hQtc := congrArg (starRingEnd ℂ) hQt
      have hW_conj : starRingEnd ℂ (separatedLaxW U lam m) =
          separatedLaxW U (starRingEnd ℂ lam)⁻¹ m := by
        simp only [separatedLaxW_def, map_mul, map_div₀, map_one, map_ofNat, map_add,
          map_pow, map_inv₀, hUc, inv_inv]
        ring
      simp only [map_add, map_mul, map_sub, map_neg, map_inv₀, conj_ofReal, hUc,
        hW_conj, map_zero] at hPtc hQtc
      dsimp only [altP, altQ]
      simp only [hUc]
      rw [inv_inv]
      refine ⟨?_, ?_⟩
      · linear_combination -I * hQtc
      · linear_combination I * hPtc
  obtain ⟨c, hc⟩ := staticSeparatedLaxSolution_eq_smul_of_nondeg hU hF0 hlam2 hσ2 hω2
    hnondeg2 halt_stat
  have hc2 : c ^ 2 = 1 := smul_sq_eq_one_of_pair
    (by have hcQ := congrArg (starRingEnd ℂ) (hsq1 0).2.1
        simp only [map_pow, map_sub, map_mul, map_inv₀, hUc] at hcQ
        dsimp only [altP]; rw [mul_pow, I_sq, hcQ, (hsq2 0).1, inv_inv]; ring)
    (by have hcP := congrArg (starRingEnd ℂ) (hsq1 0).1
        simp only [map_pow, map_sub, map_mul, map_inv₀, hUc] at hcP
        have hq2 := (hsq2 0).2.1; simp only [hUc] at hq2
        dsimp only [altQ]; rw [mul_pow, neg_sq, I_sq, hcP, hq2, inv_inv]; ring)
    (hc 0).1 (hc 0).2 (canonicalStaticEigen_normSq_add_pos hU hF0 hlam2 hσ2 hω2 hnondeg2 0)
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hc2; exact zero_ne_one hc2
  have hc_pm : c = 1 ∨ c = -1 := sq_eq_one_iff.1 hc2
  have hc_conj : starRingEnd ℂ c = c := by rcases hc_pm with rfl | rfl <;> simp
  have hnc : normSq c = 1 := by rcases hc_pm with rfl | rfl <;> simp
  have hstep : ∀ m, thetaSpatialStep (U m) (starRingEnd ℂ lam)⁻¹ (P2 m) (Q2 m) =
      -starRingEnd ℂ (thetaSpatialStep (U m) lam (P m) (Q m)) := by
    intro m
    have hm := hc m
    have hP2 : P2 m = c * altP m := by rw [hm.1, ← mul_assoc, ← sq, hc2, one_mul]
    have hQ2 : Q2 m = c * altQ m := by rw [hm.2, ← mul_assoc, ← sq, hc2, one_mul]
    rw [hP2, hQ2, thetaSpatialStep_smul_of_sq_eq_one _ _ _ _ _ hc2]
    exact thetaSpatialStep_inv_conj_real (Ur m) hlam (P m) (Q m)
  have hth : nonperiodicTheta U ω (starRingEnd ℂ lam)⁻¹ σ2 t n =
      -starRingEnd ℂ (nonperiodicTheta U ω lam σ1 t n) := by
    rw [nonperiodicTheta_def, nonperiodicTheta_def]
    have hpref : thetaSpatialPrefix (fun m ↦
        thetaSpatialStep (U m) (starRingEnd ℂ lam)⁻¹ (P2 m) (Q2 m)) n =
        -starRingEnd ℂ (thetaSpatialPrefix
          (fun m ↦ thetaSpatialStep (U m) lam (P m) (Q m)) n) := by
      rw [show (fun m ↦ thetaSpatialStep (U m) (starRingEnd ℂ lam)⁻¹ (P2 m) (Q2 m)) =
          fun m ↦ -starRingEnd ℂ (thetaSpatialStep (U m) lam (P m) (Q m)) from funext hstep,
        thetaSpatialPrefix_neg_conj]
    rw [hpref, map_add, map_mul, conj_I, conj_ofReal]
    ring
  rw [darbouxPotentialSeq_apply, darbouxPotentialSeq_apply, nonperiodicSecondEigen_apply,
    nonperiodicSecondEigen_apply, standingWave_def, separatedAnsatz_zero, separatedAnsatz_one,
    separatedAnsatz_zero, separatedAnsatz_one]
  have hP2n : P2 n = c * altP n := by rw [(hc n).1, ← mul_assoc, ← sq, hc2, one_mul]
  have hQ2n : Q2 n = c * altQ n := by rw [(hc n).2, ← mul_assoc, ← sq, hc2, one_mul]
  have haltn : normSq (altP n) = normSq (Q n) ∧ normSq (altQ n) = normSq (P n) := by
    exact ⟨by simp [altP, normSq_mul, normSq_I, normSq_conj],
      by simp [altQ, normSq_mul, normSq_neg, normSq_I, normSq_conj]⟩
  have hden_eq : (normSq (P2 n) : ℂ) + (normSq (Q2 n) : ℂ) =
      (normSq (P n) : ℂ) + (normSq (Q n) : ℂ) := by
    have hp : normSq (P2 n) = normSq (Q n) := by rw [hP2n, normSq_mul, hnc, one_mul, haltn.1]
    have hq : normSq (Q2 n) = normSq (P n) := by rw [hQ2n, normSq_mul, hnc, one_mul, haltn.2]
    rw [hp, hq, add_comm]
  have hPhat :
      secondLaxAnsatzP (fun _ ↦ P2) (fun _ ↦ Q2)
          (nonperiodicTheta U ω (starRingEnd ℂ lam)⁻¹ σ2) t n =
        c * (-I * starRingEnd ℂ
          (secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) t n)) := by
    rw [secondLaxAnsatzP_apply, secondLaxAnsatzQ_apply, hden_eq, hP2n, hQ2n, hth]
    dsimp only [altP, altQ]
    simp only [map_add, map_div₀, map_mul, map_neg, conj_I, conj_conj, conj_ofReal, hc_conj]
    ring
  have hQhat :
      secondLaxAnsatzQ (fun _ ↦ P2) (fun _ ↦ Q2)
          (nonperiodicTheta U ω (starRingEnd ℂ lam)⁻¹ σ2) t n =
        c * (I * starRingEnd ℂ
          (secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) t n)) := by
    rw [secondLaxAnsatzQ_apply, secondLaxAnsatzP_apply, hden_eq, hP2n, hQ2n, hth]
    dsimp only [altP, altQ]
    simp only [map_sub, map_add, map_div₀, map_mul, conj_I, conj_conj, conj_ofReal, hc_conj]
    ring
  change darbouxPotential (U n * exp (2 * I * (ω : ℂ) * (t : ℂ))) (starRingEnd ℂ lam)⁻¹
      (secondLaxAnsatzP (fun _ ↦ P2) (fun _ ↦ Q2)
        (nonperiodicTheta U ω (starRingEnd ℂ lam)⁻¹ σ2) t n * exp (I * (ω : ℂ) * (t : ℂ)))
      (secondLaxAnsatzQ (fun _ ↦ P2) (fun _ ↦ Q2)
        (nonperiodicTheta U ω (starRingEnd ℂ lam)⁻¹ σ2) t n * exp (-I * (ω : ℂ) * (t : ℂ))) =
    darbouxPotential (U n * exp (2 * I * (ω : ℂ) * (t : ℂ))) lam
      (secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) t n *
        exp (I * (ω : ℂ) * (t : ℂ)))
      (secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) t n *
        exp (-I * (ω : ℂ) * (t : ℂ)))
  rw [hPhat, hQhat]
  have hfac_t : ∀ p₀ q₀ : ℂ,
      darbouxPotential ((Ur n : ℂ) * exp (2 * I * (ω : ℂ) * (t : ℂ))) (starRingEnd ℂ lam)⁻¹
        (c * (-I * starRingEnd ℂ q₀) * exp (I * (ω : ℂ) * (t : ℂ)))
        (c * (I * starRingEnd ℂ p₀) * exp (-I * (ω : ℂ) * (t : ℂ))) =
      darbouxPotential ((Ur n : ℂ) * exp (2 * I * (ω : ℂ) * (t : ℂ))) lam
        (p₀ * exp (I * (ω : ℂ) * (t : ℂ))) (q₀ * exp (-I * (ω : ℂ) * (t : ℂ))) := by
    intro p₀ q₀
    have hp' :
        c * (-I * starRingEnd ℂ q₀) * exp (I * (ω : ℂ) * (t : ℂ)) =
          c * (-I * starRingEnd ℂ (q₀ * exp (-I * (ω : ℂ) * (t : ℂ)))) := by
      simp only [map_mul, ← exp_conj, map_neg, conj_I, conj_ofReal, neg_neg]
      ring
    have hq' :
        c * (I * starRingEnd ℂ p₀) * exp (-I * (ω : ℂ) * (t : ℂ)) =
          c * (I * starRingEnd ℂ (p₀ * exp (I * (ω : ℂ) * (t : ℂ)))) := by
      simp only [map_mul, ← exp_conj, conj_I, conj_ofReal]
      ring
    rw [hp', hq', darbouxPotential_smul hc_ne]
    have hpull : ∀ (a b : ℂ),
        darbouxPotential ((Ur n : ℂ) * exp (2 * I * (ω : ℂ) * (t : ℂ))) (starRingEnd ℂ lam)⁻¹
          (-I * starRingEnd ℂ b) (I * starRingEnd ℂ a) =
        darbouxPotential ((Ur n : ℂ) * exp (2 * I * (ω : ℂ) * (t : ℂ))) lam a b := by
      intro a b
      rw [darbouxPotential_def, darbouxPotential_def]
      have h1 : normSq (starRingEnd ℂ lam)⁻¹ = (normSq lam)⁻¹ := by
        rw [normSq_inv, normSq_conj]
      have h2 : normSq (-I * starRingEnd ℂ b) = normSq b := by
        simp [normSq_mul, normSq_neg, normSq_I, normSq_conj]
      have h3 : normSq (I * starRingEnd ℂ a) = normSq a := by
        simp [normSq_mul, normSq_I, normSq_conj]
      have h4 : starRingEnd ℂ (starRingEnd ℂ lam)⁻¹ = lam⁻¹ := by
        rw [map_inv₀, conj_conj]
      have h5 : (-I * starRingEnd ℂ b) * starRingEnd ℂ (I * starRingEnd ℂ a) =
          -(a * starRingEnd ℂ b) := by
        simp only [map_mul, conj_I, conj_conj]
        rw [show (-I * starRingEnd ℂ b) * (-I * a) = I ^ 2 * (a * starRingEnd ℂ b) by ring,
          I_sq]
        ring
      rw [h1, h2, h3, h4, ofReal_inv, mul_assoc _ (-I * starRingEnd ℂ b), h5,
        show (normSq lam : ℂ) = lam * starRingEnd ℂ lam from (mul_conj lam).symm]
      field_simp [hlam, hlb]
      ring
    exact hpull _ _
  exact hfac_t _ _

/-- Spectral conjugation $\lambda \mapsto \bar{\lambda}$ reflects time $t \mapsto -t$ and conjugates
the one-fold Darboux solution constructed from `nonperiodicSecondEigen` on any real standing-wave
profile. -/
theorem darbouxPotentialSeq_nonperiodicSecondEigen_conj {Ur : ℤ → ℝ} {ω : ℝ} {lam : ℂ}
    {σ1 σ2 : ℤ}
    (hU : IsStandingWaveProfile (fun m ↦ (Ur m : ℂ)) ω) (hlam : lam ≠ 0)
    (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1)
    (hσ_conj : (σ2 : ℂ) * ((conservedF1 (fun m ↦ (Ur m : ℂ)) ω 0 : ℂ)).sqrt =
      starRingEnd ℂ ((σ1 : ℂ) * ((conservedF1 (fun m ↦ (Ur m : ℂ)) ω 0 : ℂ)).sqrt))
    (hω1 : (ω : ℂ) = 1 / 2 * (lam ^ 2 + lam⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 (fun m ↦ (Ur m : ℂ)) ω 0 : ℂ)).sqrt)
    (hnondeg2 : starRingEnd ℂ lam * (Ur 0 : ℂ) - (starRingEnd ℂ lam)⁻¹ * (Ur (-1) : ℂ) ≠ 0 ∨
      starRingEnd ℂ lam * starRingEnd ℂ (Ur (-1) : ℂ) -
        (starRingEnd ℂ lam)⁻¹ * starRingEnd ℂ (Ur 0 : ℂ) ≠ 0)
    (t : ℝ) (n : ℤ) :
    let U : ℤ → ℂ := fun m ↦ (Ur m : ℂ)
    darbouxPotentialSeq (standingWave U ω) (starRingEnd ℂ lam)
        (nonperiodicSecondEigen U ω (starRingEnd ℂ lam) σ2) t n =
      starRingEnd ℂ (darbouxPotentialSeq (standingWave U ω) lam
        (nonperiodicSecondEigen U ω lam σ1) (-t) n) := by
  dsimp only
  set U : ℤ → ℂ := fun m ↦ (Ur m : ℂ)
  have hUc : ∀ m : ℤ, starRingEnd ℂ (U m) = U m := fun m ↦ conj_ofReal _
  have hF0 : conservedF0 U 0 = 0 := by simp [U, conservedF0_def]
  have hlb : starRingEnd ℂ lam ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam
  have hω2 : (ω : ℂ) = 1 / 2 * (starRingEnd ℂ lam ^ 2 + (starRingEnd ℂ lam)⁻¹ ^ 2) +
      (σ2 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt := by
    have hc := congrArg (starRingEnd ℂ) hω1
    simp only [conj_ofReal, map_add, map_mul, map_div₀, map_one, map_ofNat, map_pow,
      map_inv₀, map_intCast] at hc
    have hσc := hσ_conj
    rw [map_mul, map_intCast] at hσc
    rw [← hσc] at hc
    exact hc
  have hstat1 := (canonicalStaticEigen_spec hU hF0 hlam hσ1 hω1).1
  have hsq1 := (canonicalStaticEigen_spec hU hF0 hlam hσ1 hω1).2
  have hsq2 := (canonicalStaticEigen_spec hU hF0 hlb hσ2 hω2).2
  set P := canonicalStaticEigenP U ω lam σ1
  set Q := canonicalStaticEigenQ U ω lam σ1
  set P2 := canonicalStaticEigenP U ω (starRingEnd ℂ lam) σ2
  set Q2 := canonicalStaticEigenQ U ω (starRingEnd ℂ lam) σ2
  let altP : ℤ → ℂ := fun m ↦ starRingEnd ℂ (P m)
  let altQ : ℤ → ℂ := fun m ↦ starRingEnd ℂ (Q m)
  have halt_stat : IsStaticSeparatedLaxSolution U ω (starRingEnd ℂ lam) altP altQ := by
    rw [isStaticSeparatedLaxSolution_iff]
    obtain ⟨hsp1, htm1⟩ := (isStaticSeparatedLaxSolution_iff U ω lam P Q).1 hstat1
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨hPf, hQf⟩ := hsp1 m
      have hPfc := congrArg (starRingEnd ℂ) hPf
      have hQfc := congrArg (starRingEnd ℂ) hQf
      simp only [map_mul, map_add, map_neg, map_inv₀, conj_ofReal, hUc] at hPfc hQfc
      simp only [hUc]
      exact ⟨hPfc, hQfc⟩
    · obtain ⟨hPt, hQt⟩ := htm1 m
      have hPtc := congrArg (starRingEnd ℂ) hPt
      have hQtc := congrArg (starRingEnd ℂ) hQt
      have hW_conj : starRingEnd ℂ (separatedLaxW U lam m) =
          separatedLaxW U (starRingEnd ℂ lam) m := by
        simp only [separatedLaxW_def, map_mul, map_div₀, map_one, map_ofNat, map_add,
          map_pow, map_inv₀, hUc]
      simp only [map_add, map_mul, map_sub, map_neg, map_inv₀, conj_ofReal, hUc,
        hW_conj, map_zero] at hPtc hQtc
      simp only [hUc]
      exact ⟨hPtc, hQtc⟩
  obtain ⟨c, hc⟩ := staticSeparatedLaxSolution_eq_smul_of_nondeg hU hF0 hlb hσ2 hω2
    hnondeg2 halt_stat
  have hc2 : c ^ 2 = 1 := smul_sq_eq_one_of_pair
    (by have hcP := congrArg (starRingEnd ℂ) (hsq1 0).1
        simp only [map_pow, map_sub, map_mul, map_inv₀, hUc] at hcP
        exact hcP.trans (hsq2 0).1.symm)
    (by have hcQ := congrArg (starRingEnd ℂ) (hsq1 0).2.1
        simp only [map_pow, map_sub, map_mul, map_inv₀, hUc] at hcQ
        have hq2 := (hsq2 0).2.1; simp only [hUc] at hq2
        exact hcQ.trans hq2.symm)
    (hc 0).1 (hc 0).2 (canonicalStaticEigen_normSq_add_pos hU hF0 hlb hσ2 hω2 hnondeg2 0)
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hc2; exact zero_ne_one hc2
  have hc_pm : c = 1 ∨ c = -1 := sq_eq_one_iff.1 hc2
  have hc_conj : starRingEnd ℂ c = c := by rcases hc_pm with rfl | rfl <;> simp
  have hnc : normSq c = 1 := by rcases hc_pm with rfl | rfl <;> simp
  have hstep : ∀ m, thetaSpatialStep (U m) (starRingEnd ℂ lam) (P2 m) (Q2 m) =
      starRingEnd ℂ (thetaSpatialStep (U m) lam (P m) (Q m)) := by
    intro m
    have hm := hc m
    have hP2 : P2 m = c * altP m := by rw [hm.1, ← mul_assoc, ← sq, hc2, one_mul]
    have hQ2 : Q2 m = c * altQ m := by rw [hm.2, ← mul_assoc, ← sq, hc2, one_mul]
    rw [hP2, hQ2, thetaSpatialStep_smul_of_sq_eq_one _ _ _ _ _ hc2]
    dsimp only [altP, altQ]
    have hDel_c : thetaDelta (U m) (starRingEnd ℂ lam) (starRingEnd ℂ (P m))
        (starRingEnd ℂ (Q m)) = starRingEnd ℂ (thetaDelta (U m) lam (P m) (Q m)) := by
      rw [thetaDelta_def, thetaDelta_def]
      simp only [map_add, map_mul, map_sub, map_one, map_pow, conj_ofReal, conj_conj,
        normSq_conj, hUc]
    rw [thetaSpatialStep_def, thetaSpatialStep_def, hDel_c]
    simp only [map_div₀, map_mul, map_sub, map_add, map_one, map_pow, conj_ofReal, conj_conj,
      normSq_conj, hUc]
  have hth : nonperiodicTheta U ω (starRingEnd ℂ lam) σ2 t n =
      starRingEnd ℂ (nonperiodicTheta U ω lam σ1 (-t) n) := by
    rw [nonperiodicTheta_def, nonperiodicTheta_def]
    have hpref : thetaSpatialPrefix (fun m ↦
        thetaSpatialStep (U m) (starRingEnd ℂ lam) (P2 m) (Q2 m)) n =
        starRingEnd ℂ (thetaSpatialPrefix
          (fun m ↦ thetaSpatialStep (U m) lam (P m) (Q m)) n) := by
      rw [show (fun m ↦ thetaSpatialStep (U m) (starRingEnd ℂ lam) (P2 m) (Q2 m)) =
          fun m ↦ starRingEnd ℂ (thetaSpatialStep (U m) lam (P m) (Q m)) from funext hstep,
        thetaSpatialPrefix_conj]
    rw [hpref, map_add, map_mul, conj_I, conj_ofReal, ofReal_neg]
    ring
  rw [darbouxPotentialSeq_apply, darbouxPotentialSeq_apply, nonperiodicSecondEigen_apply,
    nonperiodicSecondEigen_apply, standingWave_def, standingWave_def, separatedAnsatz_zero,
    separatedAnsatz_one, separatedAnsatz_zero, separatedAnsatz_one]
  have hP2n : P2 n = c * altP n := by rw [(hc n).1, ← mul_assoc, ← sq, hc2, one_mul]
  have hQ2n : Q2 n = c * altQ n := by rw [(hc n).2, ← mul_assoc, ← sq, hc2, one_mul]
  have hPhat :
      secondLaxAnsatzP (fun _ ↦ P2) (fun _ ↦ Q2)
          (nonperiodicTheta U ω (starRingEnd ℂ lam) σ2) t n =
        c * starRingEnd ℂ
          (secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) (-t) n) := by
    simp only [secondLaxAnsatzP_apply, hP2n, hQ2n, hth, normSq_mul, hnc, one_mul]
    dsimp only [altP, altQ]
    simp only [map_sub, map_div₀, map_mul, map_add, conj_ofReal, conj_conj, normSq_conj, hc_conj]
    ring
  have hQhat :
      secondLaxAnsatzQ (fun _ ↦ P2) (fun _ ↦ Q2)
          (nonperiodicTheta U ω (starRingEnd ℂ lam) σ2) t n =
        c * starRingEnd ℂ
          (secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) (-t) n) := by
    simp only [secondLaxAnsatzQ_apply, hP2n, hQ2n, hth, normSq_mul, hnc, one_mul]
    dsimp only [altP, altQ]
    simp only [map_add, map_div₀, map_mul, conj_ofReal, conj_conj, normSq_conj, hc_conj]
    ring
  change darbouxPotential (U n * exp (2 * I * (ω : ℂ) * (t : ℂ))) (starRingEnd ℂ lam)
      (secondLaxAnsatzP (fun _ ↦ P2) (fun _ ↦ Q2)
        (nonperiodicTheta U ω (starRingEnd ℂ lam) σ2) t n * exp (I * (ω : ℂ) * (t : ℂ)))
      (secondLaxAnsatzQ (fun _ ↦ P2) (fun _ ↦ Q2)
        (nonperiodicTheta U ω (starRingEnd ℂ lam) σ2) t n * exp (-I * (ω : ℂ) * (t : ℂ))) =
    starRingEnd ℂ (darbouxPotential (U n * exp (2 * I * (ω : ℂ) * ((-t : ℝ) : ℂ))) lam
      (secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) (-t) n *
        exp (I * (ω : ℂ) * ((-t : ℝ) : ℂ)))
      (secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) (-t) n *
        exp (-I * (ω : ℂ) * ((-t : ℝ) : ℂ))))
  rw [hPhat, hQhat]
  have hp' :
      c * starRingEnd ℂ
          (secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) (-t) n) *
          exp (I * (ω : ℂ) * (t : ℂ)) =
        c * starRingEnd ℂ
          (secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) (-t) n *
            exp (I * (ω : ℂ) * ((-t : ℝ) : ℂ))) := by
    rw [map_mul, ← exp_conj, map_mul, map_mul, conj_I, conj_ofReal, conj_ofReal, ofReal_neg]
    ring_nf
  have hq' :
      c * starRingEnd ℂ
          (secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) (-t) n) *
          exp (-I * (ω : ℂ) * (t : ℂ)) =
        c * starRingEnd ℂ
          (secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) (nonperiodicTheta U ω lam σ1) (-t) n *
            exp (-I * (ω : ℂ) * ((-t : ℝ) : ℂ))) := by
    rw [map_mul, ← exp_conj, map_mul, map_mul, map_neg, conj_I, conj_ofReal, conj_ofReal,
      ofReal_neg]
    ring_nf
  have hu' :
      U n * exp (2 * I * (ω : ℂ) * (t : ℂ)) =
        starRingEnd ℂ (U n * exp (2 * I * (ω : ℂ) * ((-t : ℝ) : ℂ))) := by
    rw [map_mul, hUc, ← exp_conj, map_mul, map_mul, map_mul, map_ofNat, conj_I,
      conj_ofReal, conj_ofReal]
    congr 2
    push_cast
    ring
  rw [hp', hq', hu', darbouxPotential_smul hc_ne]
  rw [darbouxPotential_def, darbouxPotential_def]
  simp only [map_add, map_div₀, map_neg, map_mul, map_sub, map_one, map_pow, conj_ofReal,
    conj_conj, normSq_conj]

end Papers.arxiv_2303_17052

end
