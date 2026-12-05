module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher, William Rundell,
   "Nonlinearity parameter imaging in the frequency domain", arXiv:2303.09796,
   https://arxiv.org/abs/2303.09796. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2303_09796.Defs

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Range Invariance and Fréchet Differentiability

Formalization of Section 3, Part 1 (Eqns. (14)–(17), lines 290–380 of
`BB16.tex`) of Kaltenbacher & Rundell (`arXiv:2303.09796`):

- **Quadratic expansion & Fréchet differentiability**: `tildeB_add`,
  `helmholtzNonlinearCoupling_add`, `norm_tildeB_le`, `norm_dTildeB_le`,
  `norm_helmholtzNonlinearCoupling_le`, `norm_helmholtzNonlinearCouplingDeriv_le`,
  `hasFDerivAt_tildeB`, `hasFDerivAt_helmholtzNonlinearCoupling`, and `hasFDerivAt_modelComponent`.
- **Differential range invariance (Eq. (16))**: `allAtOnceForward_sub_eq_deriv`.

## Source correspondence

- `BB16.tex`, lines 340–380 (`eqn:FDB`, `eqn:DBQVW`,
  `rangeinvar_diff`).
-/

open scoped ENNReal

namespace Papers.arxiv_2303_09796

public section

/-! ### 1. Quadratic Expansion, Norm Bounds, and Fréchet Differentiability -/

section CouplingAnalysis

variable {Q V W Y : Type*}
variable [NormedAddCommGroup Q] [NormedSpace ℂ Q] [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma add_sq_le_two_mul (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

private lemma norm_mulV_conjV_le (setup : MultiharmonicCouplingSetup Q V W) (u v : V) :
    ‖setup.mulV (setup.conjV u) v‖ ≤ ‖setup.mulV‖ * ‖u‖ * ‖v‖ := by
  calc
    ‖setup.mulV (setup.conjV u) v‖ ≤ ‖setup.mulV (setup.conjV u)‖ * ‖v‖ :=
      (setup.mulV _).le_opNorm v
    _ ≤ ‖setup.mulV‖ * ‖setup.conjV u‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_right (setup.mulV.le_opNorm _) (norm_nonneg v)
    _ ≤ ‖setup.mulV‖ * ‖u‖ * ‖v‖ := by
      gcongr
      exact setup.norm_conjV_le u

private lemma summable_norm_mulV_conjV (setup : MultiharmonicCouplingSetup Q V W)
    (p q : ℕ → V) (hp : Summable (fun r ↦ ‖p r‖ ^ 2)) (hq : Summable (fun r ↦ ‖q r‖ ^ 2))
    (m : ℕ) :
    Summable (fun r : ℕ ↦ ‖setup.mulV (setup.conjV (p r)) (q (r + m + 1))‖) := by
  have hq_shift : Summable (fun r : ℕ ↦ ‖q (r + m + 1)‖ ^ 2) := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff (m + 1)).mpr hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    ((hp.add hq_shift).mul_left (‖setup.mulV‖ / 2))
  have h1 := norm_mulV_conjV_le setup (p r) (q (r + m + 1))
  have h2 : ‖p r‖ * ‖q (r + m + 1)‖ ≤ (‖p r‖ ^ 2 + ‖q (r + m + 1)‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖p r‖ - ‖q (r + m + 1)‖)]
  calc
    ‖setup.mulV (setup.conjV (p r)) (q (r + m + 1))‖ ≤
        ‖setup.mulV‖ * (‖p r‖ * ‖q (r + m + 1)‖) := by simpa [mul_assoc] using h1
    _ ≤ ‖setup.mulV‖ * ((‖p r‖ ^ 2 + ‖q (r + m + 1)‖ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = (‖setup.mulV‖ / 2) * (‖p r‖ ^ 2 + ‖q (r + m + 1)‖ ^ 2) := by ring

private lemma summable_tail_coupling [CompleteSpace V] (setup : MultiharmonicCouplingSetup Q V W)
    (p q : ℕ → V) (hp : Summable (fun r ↦ ‖p r‖ ^ 2)) (hq : Summable (fun r ↦ ‖q r‖ ^ 2))
    (m : ℕ) :
    Summable (fun r : ℕ ↦ setup.mulV (setup.conjV (p r)) (q (r + m + 1))) :=
  Summable.of_norm (summable_norm_mulV_conjV setup p q hp hq m)

private lemma tsum_norm_mul_le_sqrt {a b : ℕ → ℝ} (ha0 : ∀ r, 0 ≤ a r) (hb0 : ∀ r, 0 ≤ b r)
    (ha : Summable (fun r ↦ a r ^ 2)) (hb : Summable (fun r ↦ b r ^ 2)) :
    ∑' r : ℕ, a r * b r ≤ Real.sqrt (∑' r : ℕ, a r ^ 2) * Real.sqrt (∑' r : ℕ, b r ^ 2) := by
  have hab : Summable (fun r : ℕ ↦ a r * b r) := by
    refine Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (ha0 r) (hb0 r)) (fun r ↦ ?_)
      ((ha.add hb).mul_left (1 / 2 : ℝ))
    nlinarith [sq_nonneg (a r - b r)]
  have hA : 0 ≤ ∑' r : ℕ, a r ^ 2 := tsum_nonneg fun r ↦ sq_nonneg _
  refine hab.tsum_le_of_sum_le fun s ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hle : (∑ r ∈ s, a r * b r) ^ 2 ≤ (∑' r : ℕ, a r ^ 2) * (∑' r : ℕ, b r ^ 2) :=
    hcs.trans (mul_le_mul (ha.sum_le_tsum s (fun _ _ ↦ sq_nonneg _))
      (hb.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hA)
  calc
    ∑ r ∈ s, a r * b r ≤ Real.sqrt ((∑ r ∈ s, a r * b r) ^ 2) :=
      ge_of_eq (Real.sqrt_sq (Finset.sum_nonneg fun r _ ↦ mul_nonneg (ha0 r) (hb0 r)))
    _ ≤ Real.sqrt ((∑' r : ℕ, a r ^ 2) * (∑' r : ℕ, b r ^ 2)) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (∑' r : ℕ, a r ^ 2) * Real.sqrt (∑' r : ℕ, b r ^ 2) := Real.sqrt_mul hA _

/-- Exact quadratic decomposition of `tildeBTruncated` at `p₀ + dp`. -/
theorem tildeBTruncated_add (setup : MultiharmonicCouplingSetup Q V W)
    (p₀ dp : ℕ → V) (m : ℕ) :
    tildeBTruncated setup (fun k ↦ p₀ k + dp k) m - tildeBTruncated setup p₀ m -
        dTildeBTruncated setup p₀ dp m =
      tildeBTruncated setup dp m := by
  rw [tildeBTruncated_def, tildeBTruncated_def, dTildeBTruncated_def, tildeBTruncated_def]
  have hsum :
      (∑ l ∈ Finset.range m, setup.mulV (p₀ l + dp l) (p₀ (m - 1 - l) + dp (m - 1 - l))) =
        (∑ l ∈ Finset.range m, setup.mulV (p₀ l) (p₀ (m - 1 - l))) +
          (∑ l ∈ Finset.range m,
            (setup.mulV (dp l) (p₀ (m - 1 - l)) + setup.mulV (p₀ l) (dp (m - 1 - l)))) +
          (∑ l ∈ Finset.range m, setup.mulV (dp l) (dp (m - 1 - l))) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [map_add, add_apply]; abel
  rw [hsum, smul_add, smul_add]; abel

/-- Exact quadratic decomposition of `tildeB` at `p₀ + dp` in both full and truncated modes. -/
theorem tildeB_add [CompleteSpace V] (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) {p₀ dp : ℕ → V}
    (hp₀ : Summable (fun r ↦ ‖p₀ r‖ ^ 2)) (hdp : Summable (fun r ↦ ‖dp r‖ ^ 2)) (m : ℕ) :
    tildeB setup mode (fun k ↦ p₀ k + dp k) m - tildeB setup mode p₀ m -
        dTildeB setup mode p₀ dp m =
      tildeB setup mode dp m := by
  cases mode with
  | truncated =>
    rw [tildeB_truncated, tildeB_truncated, dTildeB_truncated, tildeB_truncated]
    exact tildeBTruncated_add setup p₀ dp m
  | full =>
    rw [tildeB_full, tildeB_full, dTildeB_full, tildeB_full]
    have hs1 := summable_tail_coupling setup p₀ p₀ hp₀ hp₀ m
    have hs2 := summable_tail_coupling setup dp p₀ hdp hp₀ m
    have hs3 := summable_tail_coupling setup p₀ dp hp₀ hdp m
    have hs4 := summable_tail_coupling setup dp dp hdp hdp m
    have htsum :
        (∑' r : ℕ, setup.mulV (setup.conjV (p₀ r + dp r)) (p₀ (r + m + 1) + dp (r + m + 1))) =
          (∑' r : ℕ, setup.mulV (setup.conjV (p₀ r)) (p₀ (r + m + 1))) +
            (∑' r : ℕ,
              (setup.mulV (setup.conjV (dp r)) (p₀ (r + m + 1)) +
                setup.mulV (setup.conjV (p₀ r)) (dp (r + m + 1)))) +
            (∑' r : ℕ, setup.mulV (setup.conjV (dp r)) (dp (r + m + 1))) := by
      have hterm :
          (fun r : ℕ ↦ setup.mulV (setup.conjV (p₀ r + dp r)) (p₀ (r + m + 1) + dp (r + m + 1))) =
            fun r : ℕ ↦
              setup.mulV (setup.conjV (p₀ r)) (p₀ (r + m + 1)) +
                (setup.mulV (setup.conjV (dp r)) (p₀ (r + m + 1)) +
                  setup.mulV (setup.conjV (p₀ r)) (dp (r + m + 1))) +
                setup.mulV (setup.conjV (dp r)) (dp (r + m + 1)) := by
        ext r; simp only [map_add, add_apply]; abel
      rw [hterm, (hs1.add (hs2.add hs3)).tsum_add hs4, hs1.tsum_add (hs2.add hs3)]
    have htrunc := tildeBTruncated_add setup p₀ dp m
    rw [htsum, smul_add, smul_add]
    calc
      tildeBTruncated setup (fun k ↦ p₀ k + dp k) m +
          ((1 / 2 : ℂ) • ∑' r, setup.mulV (setup.conjV (p₀ r)) (p₀ (r + m + 1)) +
            (1 / 2 : ℂ) • ∑' r,
              (setup.mulV (setup.conjV (dp r)) (p₀ (r + m + 1)) +
                setup.mulV (setup.conjV (p₀ r)) (dp (r + m + 1))) +
            (1 / 2 : ℂ) • ∑' r, setup.mulV (setup.conjV (dp r)) (dp (r + m + 1))) -
          (tildeBTruncated setup p₀ m +
            (1 / 2 : ℂ) • ∑' r, setup.mulV (setup.conjV (p₀ r)) (p₀ (r + m + 1))) -
          (dTildeBTruncated setup p₀ dp m +
            (1 / 2 : ℂ) • ∑' r,
              (setup.mulV (setup.conjV (dp r)) (p₀ (r + m + 1)) +
                setup.mulV (setup.conjV (p₀ r)) (dp (r + m + 1)))) =
        (tildeBTruncated setup (fun k ↦ p₀ k + dp k) m - tildeBTruncated setup p₀ m -
          dTildeBTruncated setup p₀ dp m) +
          (1 / 2 : ℂ) • ∑' r, setup.mulV (setup.conjV (dp r)) (dp (r + m + 1)) := by abel
      _ = tildeBTruncated setup dp m +
            (1 / 2 : ℂ) • ∑' r, setup.mulV (setup.conjV (dp r)) (dp (r + m + 1)) := by rw [htrunc]

/-- Exact quadratic decomposition of `helmholtzNonlinearCoupling` (`B_m`) at `p₀ + dp`. -/
theorem helmholtzNonlinearCoupling_add [CompleteSpace V]
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) {p₀ dp : ℕ → V}
    (hp₀ : Summable (fun r ↦ ‖p₀ r‖ ^ 2)) (hdp : Summable (fun r ↦ ‖dp r‖ ^ 2)) (m : ℕ) :
    helmholtzNonlinearCoupling params setup mode (fun k ↦ p₀ k + dp k) m -
        helmholtzNonlinearCoupling params setup mode p₀ m -
        helmholtzNonlinearCouplingDeriv params setup mode p₀ dp m =
      helmholtzNonlinearCoupling params setup mode dp m := by
  rw [helmholtzNonlinearCoupling_def, helmholtzNonlinearCoupling_def,
    helmholtzNonlinearCouplingDeriv_def, helmholtzNonlinearCoupling_def,
    ← smul_sub, ← smul_sub, ← map_sub, ← map_sub, tildeB_add setup mode hp₀ hdp m]

/-- Difference remainder `B_m(p) - B_m(p₀) - dB_m(p₀)(p - p₀) = B_m(p - p₀)`. -/
theorem helmholtzNonlinearCoupling_sub [CompleteSpace V]
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) {p p₀ : ℕ → V}
    (hp : Summable (fun r ↦ ‖p r‖ ^ 2)) (hp₀ : Summable (fun r ↦ ‖p₀ r‖ ^ 2)) (m : ℕ) :
    helmholtzNonlinearCoupling params setup mode p m -
        helmholtzNonlinearCoupling params setup mode p₀ m -
        helmholtzNonlinearCouplingDeriv params setup mode p₀ (fun k ↦ p k - p₀ k) m =
      helmholtzNonlinearCoupling params setup mode (fun k ↦ p k - p₀ k) m := by
  have hdiff : Summable (fun r ↦ ‖p r - p₀ r‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun r ↦ ?_) ((hp.add hp₀).mul_left 2)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (p r) (p₀ r)) 2
    nlinarith [hsq, sq_nonneg (‖p r‖ - ‖p₀ r‖)]
  have h := helmholtzNonlinearCoupling_add params setup mode hp₀ hdiff m
  have hp_eq : (fun k ↦ p₀ k + (p k - p₀ k)) = p := by ext k; exact add_sub_cancel _ _
  simpa [hp_eq] using h

private lemma norm_sum_mulV_le (setup : MultiharmonicCouplingSetup Q V W)
    (p q : ℕ → V) (hp : Summable (fun r ↦ ‖p r‖ ^ 2)) (hq : Summable (fun r ↦ ‖q r‖ ^ 2))
    (m : ℕ) :
    ‖∑ l ∈ Finset.range m, setup.mulV (p l) (q (m - 1 - l))‖ ≤
      ‖setup.mulV‖ * Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖q r‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
    (fun l ↦ ‖p l‖) (fun l ↦ ‖q (m - 1 - l)‖)
  have hrefl : ∑ l ∈ Finset.range m, ‖q (m - 1 - l)‖ ^ 2 = ∑ l ∈ Finset.range m, ‖q l‖ ^ 2 :=
    Finset.sum_range_reflect (fun l ↦ ‖q l‖ ^ 2) m
  have hA : 0 ≤ ∑' r : ℕ, ‖p r‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hprod :
      (∑ l ∈ Finset.range m, ‖p l‖ * ‖q (m - 1 - l)‖) ^ 2 ≤
        (∑' r : ℕ, ‖p r‖ ^ 2) * (∑' r : ℕ, ‖q r‖ ^ 2) := by
    rw [hrefl] at hcs
    exact hcs.trans (mul_le_mul (hp.sum_le_tsum (Finset.range m) (fun _ _ ↦ sq_nonneg _))
      (hq.sum_le_tsum (Finset.range m) (fun _ _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hA)
  have hsum_le :
      ∑ l ∈ Finset.range m, ‖p l‖ * ‖q (m - 1 - l)‖ ≤
        Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖q r‖ ^ 2) := by
    calc
      ∑ l ∈ Finset.range m, ‖p l‖ * ‖q (m - 1 - l)‖ ≤
          Real.sqrt ((∑ l ∈ Finset.range m, ‖p l‖ * ‖q (m - 1 - l)‖) ^ 2) :=
        ge_of_eq (Real.sqrt_sq
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ ≤ Real.sqrt ((∑' r : ℕ, ‖p r‖ ^ 2) * (∑' r : ℕ, ‖q r‖ ^ 2)) := Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖q r‖ ^ 2) := Real.sqrt_mul hA _
  calc
    ‖∑ l ∈ Finset.range m, setup.mulV (p l) (q (m - 1 - l))‖ ≤
        ∑ l ∈ Finset.range m, ‖setup.mulV (p l) (q (m - 1 - l))‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ Finset.range m, ‖setup.mulV‖ * (‖p l‖ * ‖q (m - 1 - l)‖) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      calc
        ‖setup.mulV (p l) (q (m - 1 - l))‖ ≤ ‖setup.mulV (p l)‖ * ‖q (m - 1 - l)‖ :=
          (setup.mulV _).le_opNorm _
        _ ≤ ‖setup.mulV‖ * ‖p l‖ * ‖q (m - 1 - l)‖ :=
          mul_le_mul_of_nonneg_right (setup.mulV.le_opNorm _) (norm_nonneg _)
        _ = ‖setup.mulV‖ * (‖p l‖ * ‖q (m - 1 - l)‖) := mul_assoc _ _ _
    _ = ‖setup.mulV‖ * ∑ l ∈ Finset.range m, ‖p l‖ * ‖q (m - 1 - l)‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖setup.mulV‖ * (Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖q r‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum_le (norm_nonneg setup.mulV)
    _ = ‖setup.mulV‖ * Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖q r‖ ^ 2) := by ring

private lemma tsum_norm_mulV_conjV_le (setup : MultiharmonicCouplingSetup Q V W)
    (p q : ℕ → V) (hp : Summable (fun r ↦ ‖p r‖ ^ 2)) (hq : Summable (fun r ↦ ‖q r‖ ^ 2))
    (m : ℕ) :
    ∑' r : ℕ, ‖setup.mulV (setup.conjV (p r)) (q (r + m + 1))‖ ≤
      ‖setup.mulV‖ * Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖q r‖ ^ 2) := by
  have hq_shift : Summable (fun r : ℕ ↦ ‖q (r + m + 1)‖ ^ 2) := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff (m + 1)).mpr hq
  have hdom : Summable (fun r : ℕ ↦ ‖setup.mulV‖ * (‖p r‖ * ‖q (r + m + 1)‖)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
      ((hp.add hq_shift).mul_left (‖setup.mulV‖ / 2))
    have h2 : ‖p r‖ * ‖q (r + m + 1)‖ ≤ (‖p r‖ ^ 2 + ‖q (r + m + 1)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖p r‖ - ‖q (r + m + 1)‖)]
    calc
      ‖setup.mulV‖ * (‖p r‖ * ‖q (r + m + 1)‖) ≤
          ‖setup.mulV‖ * ((‖p r‖ ^ 2 + ‖q (r + m + 1)‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg setup.mulV)
      _ = (‖setup.mulV‖ / 2) * (‖p r‖ ^ 2 + ‖q (r + m + 1)‖ ^ 2) := by ring
  have hnorm_sum := summable_norm_mulV_conjV setup p q hp hq m
  have hcs := tsum_norm_mul_le_sqrt (fun r ↦ norm_nonneg (p r))
    (fun r ↦ norm_nonneg (q (r + m + 1))) hp hq_shift
  have hshift_le : ∑' r : ℕ, ‖q (r + m + 1)‖ ^ 2 ≤ ∑' r : ℕ, ‖q r‖ ^ 2 := by
    have heq : (fun r : ℕ ↦ ‖q (r + m + 1)‖ ^ 2) = fun r : ℕ ↦ ‖q (r + (m + 1))‖ ^ 2 := by
      ext r; simp [Nat.add_assoc]
    rw [heq]
    exact hq.sum_add_tsum_nat_add (m + 1) ▸ le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc
    ∑' r : ℕ, ‖setup.mulV (setup.conjV (p r)) (q (r + m + 1))‖ ≤
        ∑' r : ℕ, ‖setup.mulV‖ * (‖p r‖ * ‖q (r + m + 1)‖) :=
      hnorm_sum.tsum_le_tsum
        (fun r ↦ by simpa [mul_assoc] using norm_mulV_conjV_le setup (p r) (q (r + m + 1))) hdom
    _ = ‖setup.mulV‖ * ∑' r : ℕ, ‖p r‖ * ‖q (r + m + 1)‖ := tsum_mul_left
    _ ≤ ‖setup.mulV‖ *
          (Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖q (r + m + 1)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (norm_nonneg setup.mulV)
    _ ≤ ‖setup.mulV‖ *
          (Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖q r‖ ^ 2)) := by gcongr
    _ = ‖setup.mulV‖ * Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖q r‖ ^ 2) := by ring

private lemma norm_tsum_mulV_conjV_le (setup : MultiharmonicCouplingSetup Q V W)
    (p q : ℕ → V) (hp : Summable (fun r ↦ ‖p r‖ ^ 2)) (hq : Summable (fun r ↦ ‖q r‖ ^ 2))
    (m : ℕ) :
    ‖∑' r : ℕ, setup.mulV (setup.conjV (p r)) (q (r + m + 1))‖ ≤
      ‖setup.mulV‖ * Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖q r‖ ^ 2) :=
  (norm_tsum_le_tsum_norm (summable_norm_mulV_conjV setup p q hp hq m)).trans
    (tsum_norm_mulV_conjV_le setup p q hp hq m)

/-- Cauchy–Schwarz `ℓ²` norm bound on `tildeB`. -/
theorem norm_tildeB_le (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) {p : ℕ → V} (hp : Summable (fun r ↦ ‖p r‖ ^ 2)) (m : ℕ) :
    ‖tildeB setup mode p m‖ ≤ (3 / 4 : ℝ) * ‖setup.mulV‖ * ∑' r : ℕ, ‖p r‖ ^ 2 := by
  have hS : 0 ≤ ∑' r : ℕ, ‖p r‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hsq : Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) =
      ∑' r : ℕ, ‖p r‖ ^ 2 := Real.mul_self_sqrt hS
  have htrunc : ‖tildeBTruncated setup p m‖ ≤ (1 / 4 : ℝ) * ‖setup.mulV‖ * ∑' r : ℕ, ‖p r‖ ^ 2 := by
    rw [tildeBTruncated_def, norm_smul]
    have hc : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    rw [hc]
    have h1 := norm_sum_mulV_le setup p p hp hp m
    rw [mul_assoc, hsq] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  cases mode with
  | truncated =>
    rw [tildeB_truncated]; have hnn : 0 ≤ ‖setup.mulV‖ * ∑' r : ℕ, ‖p r‖ ^ 2 := by positivity
    linarith
  | full =>
    rw [tildeB_full]
    have htail :
        ‖((1 / 2 : ℂ)) • ∑' r : ℕ, setup.mulV (setup.conjV (p r)) (p (r + m + 1))‖ ≤
          (1 / 2 : ℝ) * ‖setup.mulV‖ * ∑' r : ℕ, ‖p r‖ ^ 2 := by
      rw [norm_smul]
      have hc : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hc]
      have h1 := norm_tsum_mulV_conjV_le setup p p hp hp m
      rw [mul_assoc, hsq] at h1
      linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (norm_add_le _ _).trans (by linarith)

/-- Cauchy–Schwarz `ℓ²` norm bound on `dTildeB`. -/
theorem norm_dTildeB_le (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) {p₀ dp : ℕ → V}
    (hp₀ : Summable (fun r ↦ ‖p₀ r‖ ^ 2)) (hdp : Summable (fun r ↦ ‖dp r‖ ^ 2)) (m : ℕ) :
    ‖dTildeB setup mode p₀ dp m‖ ≤
      (3 / 2 : ℝ) * ‖setup.mulV‖ *
        Real.sqrt (∑' r : ℕ, ‖p₀ r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖dp r‖ ^ 2) := by
  have hA : 0 ≤ Real.sqrt (∑' r : ℕ, ‖p₀ r‖ ^ 2) := Real.sqrt_nonneg _
  have hB : 0 ≤ Real.sqrt (∑' r : ℕ, ‖dp r‖ ^ 2) := Real.sqrt_nonneg _
  have htrunc :
      ‖dTildeBTruncated setup p₀ dp m‖ ≤
        (1 / 2 : ℝ) * ‖setup.mulV‖ *
          Real.sqrt (∑' r : ℕ, ‖p₀ r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖dp r‖ ^ 2) := by
    rw [dTildeBTruncated_def, norm_smul]
    have hc : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    rw [hc, Finset.sum_add_distrib]
    have htri := (norm_add_le _ _).trans
      (add_le_add (norm_sum_mulV_le setup dp p₀ hdp hp₀ m) (norm_sum_mulV_le setup p₀ dp hp₀ hdp m))
    calc
      (1 / 4 : ℝ) * _ ≤
          (1 / 4 : ℝ) *
            (‖setup.mulV‖ * Real.sqrt (∑' r, ‖dp r‖ ^ 2) * Real.sqrt (∑' r, ‖p₀ r‖ ^ 2) +
              ‖setup.mulV‖ * Real.sqrt (∑' r, ‖p₀ r‖ ^ 2) * Real.sqrt (∑' r, ‖dp r‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left htri (by norm_num)
      _ = (1 / 2 : ℝ) * ‖setup.mulV‖ *
            Real.sqrt (∑' r : ℕ, ‖p₀ r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖dp r‖ ^ 2) := by ring
  cases mode with
  | truncated =>
    rw [dTildeB_truncated]; have hnn : 0 ≤ ‖setup.mulV‖ * Real.sqrt (∑' r : ℕ, ‖p₀ r‖ ^ 2) *
        Real.sqrt (∑' r : ℕ, ‖dp r‖ ^ 2) := by positivity
    linarith
  | full =>
    rw [dTildeB_full]
    have hs1 := summable_norm_mulV_conjV setup dp p₀ hdp hp₀ m
    have hs2 := summable_norm_mulV_conjV setup p₀ dp hp₀ hdp m
    have hs12 : Summable (fun r : ℕ ↦
        ‖setup.mulV (setup.conjV (dp r)) (p₀ (r + m + 1)) +
          setup.mulV (setup.conjV (p₀ r)) (dp (r + m + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ norm_add_le _ _) (hs1.add hs2)
    have htsum_norm :
        ‖∑' r : ℕ,
          (setup.mulV (setup.conjV (dp r)) (p₀ (r + m + 1)) +
            setup.mulV (setup.conjV (p₀ r)) (dp (r + m + 1)))‖ ≤
          (∑' r : ℕ, ‖setup.mulV (setup.conjV (dp r)) (p₀ (r + m + 1))‖) +
            (∑' r : ℕ, ‖setup.mulV (setup.conjV (p₀ r)) (dp (r + m + 1))‖) :=
      (norm_tsum_le_tsum_norm hs12).trans
        ((hs12.tsum_le_tsum (fun r ↦ norm_add_le _ _) (hs1.add hs2)).trans_eq (hs1.tsum_add hs2))
    have hb1 := tsum_norm_mulV_conjV_le setup dp p₀ hdp hp₀ m
    have hb2 := tsum_norm_mulV_conjV_le setup p₀ dp hp₀ hdp m
    have htail :
        ‖((1 / 2 : ℂ)) • ∑' r : ℕ,
          (setup.mulV (setup.conjV (dp r)) (p₀ (r + m + 1)) +
            setup.mulV (setup.conjV (p₀ r)) (dp (r + m + 1)))‖ ≤
          ‖setup.mulV‖ * Real.sqrt (∑' r : ℕ, ‖p₀ r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖dp r‖ ^ 2) := by
      rw [norm_smul]; have hc : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hc]
      calc
        (1 / 2 : ℝ) * ‖∑' r : ℕ, (setup.mulV (setup.conjV (dp r)) (p₀ (r + m + 1)) +
            setup.mulV (setup.conjV (p₀ r)) (dp (r + m + 1)))‖ ≤
          (1 / 2 : ℝ) *
            (‖setup.mulV‖ * Real.sqrt (∑' r, ‖dp r‖ ^ 2) * Real.sqrt (∑' r, ‖p₀ r‖ ^ 2) +
              ‖setup.mulV‖ * Real.sqrt (∑' r, ‖p₀ r‖ ^ 2) * Real.sqrt (∑' r, ‖dp r‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (htsum_norm.trans (add_le_add hb1 hb2)) (by norm_num)
        _ = ‖setup.mulV‖ * Real.sqrt (∑' r, ‖p₀ r‖ ^ 2) * Real.sqrt (∑' r, ‖dp r‖ ^ 2) := by ring
    exact (norm_add_le _ _).trans (by linarith)

private lemma norm_harmonicCoeff (params : WesterveltParams) (m : ℕ) :
    ‖(((m + 1 : ℂ) ^ 2) * (params.ω : ℂ) ^ 2)‖ = ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 := by
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg params.hω.le]
  have h1 : (m + 1 : ℂ) = ((m + 1 : ℝ) : ℂ) := by norm_cast
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Operator norm bound on `helmholtzNonlinearCoupling` (`B_m(p)`). -/
theorem norm_helmholtzNonlinearCoupling_le (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    {p : ℕ → V} (hp : Summable (fun r ↦ ‖p r‖ ^ 2)) (m : ℕ) :
    ‖helmholtzNonlinearCoupling params setup mode p m‖ ≤
      (3 / 4 : ℝ) * ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 *
        ‖setup.multOp‖ * ‖setup.mulV‖ * ∑' r : ℕ, ‖p r‖ ^ 2 := by
  rw [helmholtzNonlinearCoupling_def, norm_smul, norm_harmonicCoeff]
  have h1 : ‖setup.multOp (tildeB setup mode p m)‖ ≤
      ‖setup.multOp‖ * ((3 / 4 : ℝ) * ‖setup.mulV‖ * ∑' r : ℕ, ‖p r‖ ^ 2) :=
    (setup.multOp.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_tildeB_le setup mode hp m) (norm_nonneg _))
  calc
    ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 * ‖setup.multOp (tildeB setup mode p m)‖ ≤
        ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 *
          (‖setup.multOp‖ * ((3 / 4 : ℝ) * ‖setup.mulV‖ * ∑' r : ℕ, ‖p r‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (3 / 4 : ℝ) * ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 *
          ‖setup.multOp‖ * ‖setup.mulV‖ * ∑' r : ℕ, ‖p r‖ ^ 2 := by ring

/-- Operator norm bound on `helmholtzNonlinearCouplingDeriv` (`dB_m(p₀)(dp)`). -/
theorem norm_helmholtzNonlinearCouplingDeriv_le (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    {p₀ dp : ℕ → V}
    (hp₀ : Summable (fun r ↦ ‖p₀ r‖ ^ 2)) (hdp : Summable (fun r ↦ ‖dp r‖ ^ 2)) (m : ℕ) :
    ‖helmholtzNonlinearCouplingDeriv params setup mode p₀ dp m‖ ≤
      (3 / 2 : ℝ) * ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 *
        ‖setup.multOp‖ * ‖setup.mulV‖ *
        Real.sqrt (∑' r : ℕ, ‖p₀ r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖dp r‖ ^ 2) := by
  rw [helmholtzNonlinearCouplingDeriv_def, norm_smul, norm_harmonicCoeff]
  have h1 : ‖setup.multOp (dTildeB setup mode p₀ dp m)‖ ≤
      ‖setup.multOp‖ * ((3 / 2 : ℝ) * ‖setup.mulV‖ *
        Real.sqrt (∑' r : ℕ, ‖p₀ r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖dp r‖ ^ 2)) :=
    (setup.multOp.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_dTildeB_le setup mode hp₀ hdp m) (norm_nonneg _))
  calc
    ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 * ‖setup.multOp (dTildeB setup mode p₀ dp m)‖ ≤
        ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 *
          (‖setup.multOp‖ * ((3 / 2 : ℝ) * ‖setup.mulV‖ *
            Real.sqrt (∑' r : ℕ, ‖p₀ r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖dp r‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (3 / 2 : ℝ) * ((m + 1 : ℝ) ^ 2) * params.ω ^ 2 *
          ‖setup.multOp‖ * ‖setup.mulV‖ *
          Real.sqrt (∑' r : ℕ, ‖p₀ r‖ ^ 2) * Real.sqrt (∑' r : ℕ, ‖dp r‖ ^ 2) := by ring

omit [NormedSpace ℂ V] in
private lemma lp_summable_norm_sq (p : lp (fun _ : ℕ ↦ V) 2) :
    Summable (fun r : ℕ ↦ ‖p r‖ ^ 2) := by
  have h := (lp.memℓp p).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa using h

omit [NormedSpace ℂ V] in
private lemma lp_tsum_norm_sq_eq (p : lp (fun _ : ℕ ↦ V) 2) :
    ∑' r : ℕ, ‖p r‖ ^ 2 = ‖p‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) p
  simpa using h.symm

omit [NormedSpace ℂ V] in
private lemma lp_sqrt_tsum_norm_sq_eq (p : lp (fun _ : ℕ ↦ V) 2) :
    Real.sqrt (∑' r : ℕ, ‖p r‖ ^ 2) = ‖p‖ := by
  rw [lp_tsum_norm_sq_eq, Real.sqrt_sq (norm_nonneg p)]

private lemma dTildeB_add_right [CompleteSpace V] (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ u v : ℕ → V)
    (hp₀ : Summable (fun r ↦ ‖p₀ r‖ ^ 2)) (hu : Summable (fun r ↦ ‖u r‖ ^ 2))
    (hv : Summable (fun r ↦ ‖v r‖ ^ 2)) (m : ℕ) :
    dTildeB setup mode p₀ (fun k ↦ u k + v k) m =
      dTildeB setup mode p₀ u m + dTildeB setup mode p₀ v m := by
  have htrunc :
      dTildeBTruncated setup p₀ (fun k ↦ u k + v k) m =
        dTildeBTruncated setup p₀ u m + dTildeBTruncated setup p₀ v m := by
    rw [dTildeBTruncated_def, dTildeBTruncated_def, dTildeBTruncated_def, ← smul_add,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [map_add, add_apply]; abel
  cases mode with
  | truncated =>
    rw [dTildeB_truncated, dTildeB_truncated, dTildeB_truncated]
    exact htrunc
  | full =>
    rw [dTildeB_full, dTildeB_full, dTildeB_full]
    have hs_u := (summable_tail_coupling setup u p₀ hu hp₀ m).add
      (summable_tail_coupling setup p₀ u hp₀ hu m)
    have hs_v := (summable_tail_coupling setup v p₀ hv hp₀ m).add
      (summable_tail_coupling setup p₀ v hp₀ hv m)
    have htail :
        (∑' r : ℕ,
          (setup.mulV (setup.conjV (u r + v r)) (p₀ (r + m + 1)) +
            setup.mulV (setup.conjV (p₀ r)) (u (r + m + 1) + v (r + m + 1)))) =
          (∑' r : ℕ,
            (setup.mulV (setup.conjV (u r)) (p₀ (r + m + 1)) +
              setup.mulV (setup.conjV (p₀ r)) (u (r + m + 1)))) +
          (∑' r : ℕ,
            (setup.mulV (setup.conjV (v r)) (p₀ (r + m + 1)) +
              setup.mulV (setup.conjV (p₀ r)) (v (r + m + 1)))) := by
      rw [← hs_u.tsum_add hs_v]
      congr 1; ext r; simp only [map_add, add_apply]; abel
    rw [htrunc, htail, smul_add]; abel

private lemma dTildeB_smul_right [CompleteSpace V] (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ u : ℕ → V)
    (hp₀ : Summable (fun r ↦ ‖p₀ r‖ ^ 2)) (hu : Summable (fun r ↦ ‖u r‖ ^ 2))
    (c : ℝ) (m : ℕ) :
    dTildeB setup mode p₀ (fun k ↦ c • u k) m = c • dTildeB setup mode p₀ u m := by
  have hsmul₁ : ∀ a b : V, setup.mulV (c • a) b = c • setup.mulV a b := fun a b ↦ by
    rw [← Complex.coe_smul c a, map_smul, smul_apply, Complex.coe_smul]
  have hsmul₂ : ∀ a b : V, setup.mulV a (c • b) = c • setup.mulV a b := fun a b ↦ by
    rw [← Complex.coe_smul c b, map_smul, Complex.coe_smul]
  have htrunc : dTildeBTruncated setup p₀ (fun k ↦ c • u k) m =
      c • dTildeBTruncated setup p₀ u m := by
    rw [dTildeBTruncated_def, dTildeBTruncated_def, smul_comm]
    refine congrArg (fun z : V ↦ (1 / 4 : ℂ) • z) ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [hsmul₁, hsmul₂, smul_add]
  cases mode with
  | truncated =>
    rw [dTildeB_truncated, dTildeB_truncated]
    exact htrunc
  | full =>
    rw [dTildeB_full, dTildeB_full]
    have hs_u := (summable_tail_coupling setup u p₀ hu hp₀ m).add
      (summable_tail_coupling setup p₀ u hp₀ hu m)
    have htail :
        (∑' r : ℕ,
          (setup.mulV (setup.conjV (c • u r)) (p₀ (r + m + 1)) +
            setup.mulV (setup.conjV (p₀ r)) (c • u (r + m + 1)))) =
          c • ∑' r : ℕ,
            (setup.mulV (setup.conjV (u r)) (p₀ (r + m + 1)) +
              setup.mulV (setup.conjV (p₀ r)) (u (r + m + 1))) := by
      rw [← hs_u.tsum_const_smul c]
      congr 1; ext r; simp only [setup.conjV.map_smul, hsmul₁, hsmul₂, smul_add]
    rw [htrunc, htail, smul_add, smul_comm (1 / 2 : ℂ) c]

/-- Continuous `ℝ`-linear Fréchet derivative of `p ↦ tildeB setup mode p m` on `ℓ²(ℕ; V)`. -/
noncomputable def tildeBFDeriv [CompleteSpace V] (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    lp (fun _ : ℕ ↦ V) 2 →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun dp ↦ dTildeB setup mode (fun k ↦ p₀ k) (fun k ↦ dp k) m
      map_add' := fun u v ↦ by
        have h : (fun k ↦ (u + v) k) = fun k ↦ u k + v k := by
          ext k; exact lp.coeFn_add u v ▸ rfl
        rw [h]
        exact dTildeB_add_right setup mode _ _ _
          (lp_summable_norm_sq p₀) (lp_summable_norm_sq u) (lp_summable_norm_sq v) m
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]
        have h : (fun k ↦ (c • u) k) = fun k ↦ c • u k := by
          ext k; exact lp.coeFn_smul c u ▸ rfl
        rw [h]
        exact dTildeB_smul_right setup mode _ _
          (lp_summable_norm_sq p₀) (lp_summable_norm_sq u) c m }
    ((3 / 2 : ℝ) * ‖setup.mulV‖ * ‖p₀‖)
    fun dp ↦ by
      have h1 := norm_dTildeB_le setup mode (lp_summable_norm_sq p₀) (lp_summable_norm_sq dp) m
      rwa [lp_sqrt_tsum_norm_sq_eq p₀, lp_sqrt_tsum_norm_sq_eq dp] at h1

@[simp]
theorem tildeBFDeriv_apply [CompleteSpace V] (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ dp : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    tildeBFDeriv setup mode p₀ m dp = dTildeB setup mode (fun k ↦ p₀ k) (fun k ↦ dp k) m := by
  simp [tildeBFDeriv]

/-- Fréchet differentiability of `p ↦ tildeB setup mode p m` on `ℓ²(ℕ; V)`. -/
theorem hasFDerivAt_tildeB [CompleteSpace V] (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    HasFDerivAt (fun p : lp (fun _ : ℕ ↦ V) 2 ↦ tildeB setup mode (fun k ↦ p k) m)
      (tildeBFDeriv setup mode p₀ m) p₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := (3 / 4 : ℝ) * ‖setup.mulV‖ + 1
  have hK : 0 < K := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨c / K, div_pos hc hK, fun {dp} hdp ↦ ?_⟩
  rw [dist_zero_right] at hdp
  have hrem := tildeB_add setup mode (lp_summable_norm_sq p₀) (lp_summable_norm_sq dp) m
  have hsum_eq : (fun k ↦ (p₀ + dp) k) = fun k ↦ p₀ k + dp k := rfl
  rw [hsum_eq, tildeBFDeriv_apply, hrem]
  have hb := norm_tildeB_le setup mode (lp_summable_norm_sq dp) m
  rw [lp_tsum_norm_sq_eq dp] at hb
  have hle1 : (3 / 4 : ℝ) * ‖setup.mulV‖ ≤ K := by dsimp [K]; linarith
  have hle2 : (3 / 4 : ℝ) * ‖setup.mulV‖ * ‖dp‖ ≤ K * (c / K) :=
    mul_le_mul hle1 hdp.le (norm_nonneg dp) hK.le
  calc
    ‖tildeB setup mode (fun k ↦ dp k) m‖ ≤ (3 / 4 : ℝ) * ‖setup.mulV‖ * ‖dp‖ ^ 2 := hb
    _ = ((3 / 4 : ℝ) * ‖setup.mulV‖ * ‖dp‖) * ‖dp‖ := by ring
    _ ≤ (K * (c / K)) * ‖dp‖ := mul_le_mul_of_nonneg_right hle2 (norm_nonneg dp)
    _ = c * ‖dp‖ := by field_simp [hK.ne']

/-- Continuous `ℝ`-linear Fréchet derivative of `p ↦ B_m(p)` on `ℓ²(ℕ; V)`. -/
noncomputable def helmholtzNonlinearCouplingFDeriv [CompleteSpace V]
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    lp (fun _ : ℕ ↦ V) 2 →L[ℝ] (Q →L[ℂ] W) :=
  ((((m + 1 : ℂ) ^ 2) * (params.ω : ℂ) ^ 2) • setup.multOp.restrictScalars ℝ).comp
    (tildeBFDeriv setup mode p₀ m)

@[simp]
theorem helmholtzNonlinearCouplingFDeriv_apply [CompleteSpace V]
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ dp : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    helmholtzNonlinearCouplingFDeriv params setup mode p₀ m dp =
      helmholtzNonlinearCouplingDeriv params setup mode (fun k ↦ p₀ k) (fun k ↦ dp k) m := by
  simp [helmholtzNonlinearCouplingFDeriv, helmholtzNonlinearCouplingDeriv_def]

/-- Fréchet differentiability of `p ↦ helmholtzNonlinearCoupling params setup mode p m`
on `ℓ²(ℕ; V)`. -/
theorem hasFDerivAt_helmholtzNonlinearCoupling [CompleteSpace V]
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    HasFDerivAt
      (fun p : lp (fun _ : ℕ ↦ V) 2 ↦
        helmholtzNonlinearCoupling params setup mode (fun k ↦ p k) m)
      (helmholtzNonlinearCouplingFDeriv params setup mode p₀ m) p₀ := by
  have h1 := HasFDerivAt.comp p₀
    (ContinuousLinearMap.hasFDerivAt
      ((((m + 1 : ℂ) ^ 2) * (params.ω : ℂ) ^ 2) • setup.multOp.restrictScalars ℝ))
    (hasFDerivAt_tildeB setup mode p₀ m)
  have hfn :
      (((((m + 1 : ℂ) ^ 2) * (params.ω : ℂ) ^ 2) • setup.multOp.restrictScalars ℝ) ∘
        fun p : lp (fun _ : ℕ ↦ V) 2 ↦ tildeB setup mode (fun k ↦ p k) m) =
      fun p : lp (fun _ : ℕ ↦ V) 2 ↦
        helmholtzNonlinearCoupling params setup mode (fun k ↦ p k) m := by
    ext p; simp [helmholtzNonlinearCoupling_def]
  rw [hfn] at h1
  refine h1.congr_fderiv ?_
  ext dp
  simp [helmholtzNonlinearCouplingFDeriv_apply, helmholtzNonlinearCouplingDeriv_def]

private noncomputable def lpEvalCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) : lp (fun _ : ℕ ↦ E) 2 →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f m
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun f ↦ by
      rw [one_mul]
      have h1 : ‖f m‖ ^ (2 : ℝ) ≤ ∑' r : ℕ, ‖f r‖ ^ (2 : ℝ) :=
        ((lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).le_tsum m
          (fun _ _ ↦ by positivity)
      have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
      norm_num at hnorm h1
      rw [← hnorm] at h1
      change ‖f m‖ ≤ ‖f‖
      nlinarith [h1, norm_nonneg (f m), norm_nonneg f]

private noncomputable def clmRestrictScalars : (Q →L[ℂ] W) →L[ℝ] (Q →L[ℝ] W) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.restrictScalars ℝ
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }
    1
    fun f ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ by
        simpa using f.le_opNorm x

private noncomputable def clmEvalAt (q : Q) : (Q →L[ℝ] W) →L[ℝ] W :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖q‖
    fun T ↦ by
      rw [mul_comm]
      exact T.le_opNorm q

/-- Continuous `ℝ`-linear Fréchet derivative of `(η, p) ↦ modelComponent ... η p m`
on `ℓ²(ℕ; Q) × ℓ²(ℕ; V)`. -/
noncomputable def modelComponentFDeriv [CompleteSpace V]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (η₀ : lp (fun _ : ℕ ↦ Q) 2) (p₀ : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    (lp (fun _ : ℕ ↦ Q) 2 × lp (fun _ : ℕ ↦ V) 2) →L[ℝ] W :=
  ((ops.diagOp params m).restrictScalars ℝ).comp
      ((lpEvalCLM V m).comp (ContinuousLinearMap.snd ℝ _ _)) +
    (clmEvalAt (η₀ m)).comp
      (clmRestrictScalars.comp
        ((helmholtzNonlinearCouplingFDeriv params setup mode p₀ m).comp
          (ContinuousLinearMap.snd ℝ _ _))) +
    ((helmholtzNonlinearCoupling params setup mode (fun k ↦ p₀ k) m).restrictScalars ℝ).comp
      ((lpEvalCLM Q m).comp (ContinuousLinearMap.fst ℝ _ _))

@[simp]
theorem modelComponentFDeriv_apply [CompleteSpace V]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (η₀ : lp (fun _ : ℕ ↦ Q) 2) (p₀ : lp (fun _ : ℕ ↦ V) 2)
    (dη : lp (fun _ : ℕ ↦ Q) 2) (dp : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    modelComponentFDeriv ops params setup mode η₀ p₀ m (dη, dp) =
      modelComponentDeriv ops params setup mode (fun k ↦ η₀ k) (fun k ↦ p₀ k)
        (fun k ↦ dη k) (fun k ↦ dp k) m := by
  simp only [modelComponentFDeriv, modelComponentDeriv_def, add_apply,
    ContinuousLinearMap.comp_apply, helmholtzNonlinearCouplingFDeriv_apply, clmEvalAt,
    clmRestrictScalars, lpEvalCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- Fréchet differentiability of `(η, p) ↦ modelComponent ops params setup mode η p m`
on `ℓ²(ℕ; Q) × ℓ²(ℕ; V)`. -/
theorem hasFDerivAt_modelComponent [CompleteSpace V]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (η₀ : lp (fun _ : ℕ ↦ Q) 2) (p₀ : lp (fun _ : ℕ ↦ V) 2) (m : ℕ) :
    HasFDerivAt
      (fun x : lp (fun _ : ℕ ↦ Q) 2 × lp (fun _ : ℕ ↦ V) 2 ↦
        modelComponent ops params setup mode (fun k ↦ x.1 k) (fun k ↦ x.2 k) m)
      (modelComponentFDeriv ops params setup mode η₀ p₀ m) (η₀, p₀) := by
  set L₁ : (lp (fun _ : ℕ ↦ Q) 2 × lp (fun _ : ℕ ↦ V) 2) →L[ℝ] W :=
    ((ops.diagOp params m).restrictScalars ℝ).comp
      ((lpEvalCLM V m).comp (ContinuousLinearMap.snd ℝ _ _))
  set Lη : (lp (fun _ : ℕ ↦ Q) 2 × lp (fun _ : ℕ ↦ V) 2) →L[ℝ] Q :=
    (lpEvalCLM Q m).comp (ContinuousLinearMap.fst ℝ _ _)
  have hB := HasFDerivAt.comp (η₀, p₀) (ContinuousLinearMap.hasFDerivAt clmRestrictScalars)
    ((hasFDerivAt_helmholtzNonlinearCoupling params setup mode p₀ m).comp (η₀, p₀)
      (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ _ _)))
  have htot := L₁.hasFDerivAt.add (hB.clm_apply Lη.hasFDerivAt)
  have hfn :
      (⇑L₁ + fun y : lp (fun _ : ℕ ↦ Q) 2 × lp (fun _ : ℕ ↦ V) 2 ↦
        ((⇑clmRestrictScalars ∘
          (fun p : lp (fun _ : ℕ ↦ V) 2 ↦
            helmholtzNonlinearCoupling params setup mode (fun k ↦ p k) m) ∘
          ⇑(ContinuousLinearMap.snd ℝ _ _)) y) (Lη y)) =
      fun x : lp (fun _ : ℕ ↦ Q) 2 × lp (fun _ : ℕ ↦ V) 2 ↦
        modelComponent ops params setup mode (fun k ↦ x.1 k) (fun k ↦ x.2 k) m := by
    ext x; cases x with | mk η p =>
    exact (modelComponent_def ops params setup mode (fun k ↦ η k) (fun k ↦ p k) m).symm
  rw [hfn] at htot
  refine htot.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dη, dp⟩ ↦ ?_
  dsimp only [L₁, Lη]
  simp only [modelComponentFDeriv_apply, modelComponentDeriv_def, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    helmholtzNonlinearCouplingFDeriv_apply, clmRestrictScalars, lpEvalCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
  change (ops.diagOp params m) (dp m) +
      ((helmholtzNonlinearCoupling params setup mode (fun k ↦ p₀ k) m) (dη m) +
        (helmholtzNonlinearCouplingDeriv params setup mode (fun k ↦ p₀ k) (fun k ↦ dp k) m)
          (η₀ m)) = _
  abel
end CouplingAnalysis
/-! ### 2. Differential Range Invariance Identity (Eq. (16)) -/

section RangeInvarianceIdentity

variable {Q V W Y : Type*}
variable [NormedAddCommGroup Q] [NormedSpace ℂ Q] [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Differential range invariance identity (Eq. (16) `rangeinvar_diff`):
`F(η⃗, p̂) - F(η⃗₀, p̂₀) = F'(η⃗₀, p̂₀) r(η⃗, p̂)`. -/
theorem allAtOnceForward_sub_eq_deriv
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (p₀ : ℕ → V) (B0Inv : ℕ → (W →L[ℂ] Q))
    (hB0Inv : ∀ m, (helmholtzNonlinearCoupling params setup mode p₀ m).comp (B0Inv m) =
      ContinuousLinearMap.id ℂ W)
    (η₀ η : ℕ → Q) (p : ℕ → V) :
    allAtOnceForward ops params setup mode η p -
        allAtOnceForward ops params setup mode η₀ p₀ =
      allAtOnceForwardDeriv ops params setup mode η₀ p₀
        (rangeInvarianceMap params setup mode p₀ B0Inv η₀ η p).1
        (rangeInvarianceMap params setup mode p₀ B0Inv η₀ η p).2 := by
  rw [allAtOnceForward_def, allAtOnceForward_def, allAtOnceForwardDeriv_def, rangeInvarianceMap_def]
  ext m
  · simp only [Prod.fst_sub, Pi.sub_apply, modelComponent_def, modelComponentDeriv_def]
    have hinv :
        helmholtzNonlinearCoupling params setup mode p₀ m
          (B0Inv m
            ((helmholtzNonlinearCoupling params setup mode p m -
                helmholtzNonlinearCoupling params setup mode p₀ m) (η m) -
              helmholtzNonlinearCouplingDeriv params setup mode p₀
                (fun k ↦ p k - p₀ k) m (η₀ m))) =
          (helmholtzNonlinearCoupling params setup mode p m -
              helmholtzNonlinearCoupling params setup mode p₀ m) (η m) -
            helmholtzNonlinearCouplingDeriv params setup mode p₀
              (fun k ↦ p k - p₀ k) m (η₀ m) :=
      DFunLike.congr_fun (hB0Inv m) _
    rw [map_sub, map_add, hinv]
    simp only [sub_apply, map_sub]
    abel
  · simp only [Prod.snd_sub, Pi.sub_apply, map_sub]

end RangeInvarianceIdentity

end

end Papers.arxiv_2303_09796
