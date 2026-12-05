module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rossen Nenov, Dang-Khoa Nguyen, Peter
   Balazs, Radu Ioan Bot, "Accelerated Griffin-Lim algorithm: A fast and provably converging
   numerical method for phase retrieval", arXiv:2306.12504, https://arxiv.org/abs/2306.12504.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12504.ObjectiveDescent

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Boundary Hypotheses in the Source Paper

Compiling counterexamples on genuine injective complex-Euclidean linear operators satisfying all
standing parameter and subspace hypotheses of Nenov, Nguyen, Balazs, and Bot (`arXiv:2306.12504`),
pinpointing the exact initialization and regularity hypotheses needed in the main convergence
results.

## Main declarations

- **Injective 2-to-3 linear frame witness**: `errataMap`, `errataMap_def`, `errataMap_apply`,
  `errataMap_injective`, `projC1_errataMap_target`, `projC1_errataMap_pos_target`.
- **Theorem `thm:Main` part (i) at `n = 1`**: `thmMain_part1_counterexample_at_one`.
- **Theorem `thm:Main` part (ii) at a cluster point in `D`**:
  `thmMain_part2_counterexample_in_nonregSet`.
- **Proposition `prop:Freg` part (i) at `n = 1`**: `propFreg_part1_counterexample_at_one`.
- **Corollary `thm:plot` part (i) at `n = 0`**: `thmPlot_part1_counterexample_at_zero`.

## Source correspondence

- Section 4 (`\ref{thm:Main}` part (i)): `thmMain_part1_counterexample_at_one`.
- Section 4 (`\ref{thm:Main}` part (ii)): `thmMain_part2_counterexample_in_nonregSet`.
- Section 5 (`\ref{prop:Freg}` part (i)): `propFreg_part1_counterexample_at_one`.
- Section 5 (`\ref{thm:plot}` part (i)): `thmPlot_part1_counterexample_at_zero`.

## Formalization Notes

- In Section 4 (`\ref{thm:Main}` part (i)), the energy descent inequality is stated for all
  `n ≥ 1`, which can fail at `n = 1` when `c₀ ≠ t₀` (even with `c₀, t₀, d₀ ∈ C₁`); the repaired
  statement holds for `n ≥ 2`, and for all `n ≥ 1` when `c₀ = t₀ = d₀ ∈ C₁`.
- In Section 4 (`\ref{thm:Main}` part (ii)), the single-valued fixed-point equation
  `P_{C₁}(P_{C₂}(c*)) = c*` can fail when a cluster point `c*` lies in the nonregularity locus
  `D` (even when `c₀ = t₀ = d₀ ∈ C₁` and no iterate `c_n` hits `D`); the repaired conclusion is
  the set-valued inclusion `∃ v ∈ \overline{P}_{C₂}(c*), P_{C₁}(v) = c*`, which reduces
  to `P_{C₁}(P_{C₂}(c*)) = c*` whenever `c* ∉ D`.
- In Section 5 (`\ref{prop:Freg}` part (i)), the regularized Lyapunov descent inequality is stated
  for all `n ≥ 1`, which can fail at `n = 1` when `d₀ ≠ t₀` (even with `c₀ = t₀ ∈ C₁` and
  `d₀ ∈ C₁`); the repaired statement holds for `n ≥ 2`, and for all `n ≥ 1`
  when `c₀ = t₀ = d₀ ∈ C₁`.
- In Section 5 (`\ref{thm:plot}` part (i)), the projected distance inequality
  `d_{C₂}²(y_n) ≤ d_{C₂}²(c_n) - ‖y_n - c_n‖²` is stated for all `n ≥ 0`, which can fail at
  `n = 0` when `c₀ ∉ C₁` (even when `t₀, d₀ ∈ C₁` and `c_n ∉ D` for every `n`); the repaired
  statement holds for `n ≥ 1`, and at `n = 0` when `c₀ ∈ C₁`.
-/

@[expose] public section

open Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2306_12504

/-! ### Counterexample for energy descent at `n = 1` when `c₀ ≠ t₀` -/

section ThmMainPart1

/-- Counterexample showing that the unshifted `n = 1` energy descent inequality can fail when
`c₀ ≠ t₀`, even under `Function.Injective witnessMap`, strictly positive magnitudes `s = ![1, 1]`,
strictly positive admissible parameters `(α, β, γ) = (1/4, 1, 1)`, and
`c₀, t₀, d₀ ∈ coeffSubspace witnessMap`. -/
theorem thmMain_part1_counterexample_at_one :
    Function.Injective witnessMap ∧
      (∀ i : Fin 2, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) i) ∧
      (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      BetaGammaCond 1 1 ∧ AlphaPosCond (1 / 4) 1 1 ∧
      (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℂ (Fin 2)) ∈ coeffSubspace witnessMap ∧
      (0 : EuclideanSpace ℂ (Fin 2)) ∈ coeffSubspace witnessMap ∧
      ¬ ∃ K₁ K₂ : ℝ, K₁ > K₂ ∧ K₂ > 0 ∧
        Metric.infDist
            (aglaC witnessMap ![1, 1] (1 / 4) 1 1 (WithLp.toLp 2 ![1, 1]) 0 0 1)
            (magSet ![1, 1]) ^ 2 +
          K₁ * aglaDelta witnessMap ![1, 1] (1 / 4) 1 1
            (WithLp.toLp 2 ![1, 1]) 0 0 1 ^ 2 ≤
        Metric.infDist
            (aglaC witnessMap ![1, 1] (1 / 4) 1 1 (WithLp.toLp 2 ![1, 1]) 0 0 0)
            (magSet ![1, 1]) ^ 2 +
          K₂ * aglaDelta witnessMap ![1, 1] (1 / 4) 1 1
            (WithLp.toLp 2 ![1, 1]) 0 0 0 ^ 2 := by
  let s : Fin 2 → ℝ := ![1, 1]
  let c₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hs : ∀ i : Fin 2, (0 : ℝ) < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hbg : BetaGammaCond 1 1 := betaGammaCond_one 1
  have ha : AlphaPosCond (1 / 4) 1 1 := (alphaPosCond_one_iff (1 / 4) 1).2 (by norm_num)
  have hc₀_sub : c₀ ∈ coeffSubspace witnessMap := by
    refine ⟨WithLp.toLp 2 ![1], ?_⟩
    ext i
    fin_cases i <;> rfl
  have h0_sub : (0 : EuclideanSpace ℂ (Fin 2)) ∈ coeffSubspace witnessMap :=
    (coeffSubspace witnessMap).zero_mem
  refine ⟨witnessMap_injective, hs, by norm_num, by norm_num, by norm_num, hbg, ha,
    hc₀_sub, h0_sub, ?_⟩
  rintro ⟨K₁, K₂, hK₁₂, hK₂₀, hineq⟩
  have hc₀_mag : c₀ ∈ magSet s := fun i ↦ by
    fin_cases i <;> simp [c₀, s]
  have hinf0 : Metric.infDist (aglaC witnessMap s (1 / 4) 1 1 c₀ 0 0 0) (magSet s) = 0 := by
    rw [aglaC_zero]
    exact Metric.infDist_zero_of_mem hc₀_mag
  have hproj2 : projC2 s c₀ = c₀ := by
    ext i
    fin_cases i <;> simp [projC2_apply, c₀, s]
  have hproj1 : projC1 witnessMap (projC2 s c₀) = c₀ := by
    rw [hproj2]
    exact projC1_eq_self_of_mem hc₀_sub
  have ht₁ : aglaT witnessMap s (1 / 4) 1 1 c₀ 0 0 1 = c₀ := by
    rw [aglaT_succ, aglaC_zero, hproj1]
    simp
  have hdelta1_sq : aglaDelta witnessMap s (1 / 4) 1 1 c₀ 0 0 1 ^ 2 = 2 := by
    rw [aglaDelta_succ, ht₁, aglaT_zero, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [c₀]
    norm_num
  have hrhs :
      Metric.infDist (aglaC witnessMap s (1 / 4) 1 1 c₀ 0 0 0) (magSet s) ^ 2 +
        K₂ * aglaDelta witnessMap s (1 / 4) 1 1 c₀ 0 0 0 ^ 2 = 0 := by
    rw [hinf0, aglaDelta_zero]
    ring
  have hlhs :
      2 * K₁ ≤
        Metric.infDist (aglaC witnessMap s (1 / 4) 1 1 c₀ 0 0 1) (magSet s) ^ 2 +
          K₁ * aglaDelta witnessMap s (1 / 4) 1 1 c₀ 0 0 1 ^ 2 := by
    rw [hdelta1_sq]
    have hsq : 0 ≤ Metric.infDist (aglaC witnessMap s (1 / 4) 1 1 c₀ 0 0 1) (magSet s) ^ 2 :=
      sq_nonneg _
    linarith
  have hK₁_pos : 0 < K₁ := hK₂₀.trans hK₁₂
  linarith

end ThmMainPart1

/-! ### Counterexample for cluster points in the nonregularity locus `D` -/

section ThmMainPart2

/-- Injective complex linear map `x ↦ (x₀, x₁, x₀ + x₁)` from `ℂ²` to `ℂ³`. -/
noncomputable def errataMap :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun x := WithLp.toLp 2 ![x 0, x 1, x 0 + x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_add_add_comm]
  map_smul' a x := by
    ext i
    fin_cases i <;> simp [mul_add]

/-- Definitional unfolding of `errataMap`. -/
theorem errataMap_def (x : EuclideanSpace ℂ (Fin 2)) :
    errataMap x = WithLp.toLp 2 ![x 0, x 1, x 0 + x 1] := rfl

/-- Coordinate evaluation of `errataMap`. -/
@[simp, grind =]
theorem errataMap_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 3) :
    errataMap x i = ![x 0, x 1, x 0 + x 1] i := rfl

/-- `errataMap` is injective. -/
theorem errataMap_injective : Function.Injective errataMap := by
  intro x y h
  ext i
  fin_cases i
  · exact congr_arg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h
  · exact congr_arg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) h

private theorem errataOrth_mem_orthogonal :
    (WithLp.toLp 2 ![1, 1, -1] : EuclideanSpace ℂ (Fin 3)) ∈ (coeffSubspace errataMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨x, rfl⟩ := (mem_coeffSubspace_iff).1 hu
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [errataMap_def]

/-- Exact orthogonal projection of `(3, -1, -1)` onto `coeffSubspace errataMap`. -/
theorem projC1_errataMap_target :
    projC1 errataMap (WithLp.toLp 2 ![3, -1, -1]) = WithLp.toLp 2 ![2, -2, 0] := by
  rw [projC1_eq_starProjection]
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · refine ⟨WithLp.toLp 2 ![2, -2], ?_⟩
    ext i
    fin_cases i <;> simp
  · have hdiff :
        (WithLp.toLp 2 ![3, -1, -1] : EuclideanSpace ℂ (Fin 3)) - WithLp.toLp 2 ![2, -2, 0] =
          WithLp.toLp 2 ![1, 1, -1] := by
      ext i
      fin_cases i <;> simp <;> norm_num
    rw [hdiff]
    exact errataOrth_mem_orthogonal

/-- Exact orthogonal projection of `(3, -1, 1)` onto `coeffSubspace errataMap`. -/
theorem projC1_errataMap_pos_target :
    projC1 errataMap (WithLp.toLp 2 ![3, -1, 1]) = WithLp.toLp 2 ![8 / 3, -4 / 3, 4 / 3] := by
  rw [projC1_eq_starProjection]
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · refine ⟨WithLp.toLp 2 ![8 / 3, -4 / 3], ?_⟩
    ext i
    fin_cases i <;> simp
    norm_num
  · have hdiff :
        (WithLp.toLp 2 ![3, -1, 1] : EuclideanSpace ℂ (Fin 3)) -
            WithLp.toLp 2 ![8 / 3, -4 / 3, 4 / 3] =
          ((1 / 3 : ℝ) : ℂ) • (WithLp.toLp 2 ![1, 1, -1] : EuclideanSpace ℂ (Fin 3)) := by
      ext i
      fin_cases i <;> simp <;> norm_num
    rw [hdiff]
    exact (coeffSubspace errataMap)ᗮ.smul_mem _ errataOrth_mem_orthogonal

private noncomputable def errataKappa (n : ℕ) : ℝ :=
  (7 / 4 : ℝ) * (1 / 2 : ℝ) ^ n - (3 / 4 : ℝ) * (1 / 3 : ℝ) ^ n

private noncomputable def errataA (n : ℕ) : ℝ :=
  (2 : ℝ) * (1 / 2 : ℝ) ^ n - (1 / 3 : ℝ) ^ n

private noncomputable def errataB (n : ℕ) : ℝ :=
  (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n

private theorem errataKappa_ge_pow (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ errataKappa n := by
  have hpow : (1 / 3 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n := by gcongr; norm_num
  have hdiff :
      errataKappa n - (1 / 2 : ℝ) ^ n = (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n - (1 / 3 : ℝ) ^ n) := by
    rw [errataKappa]
    ring
  linarith

private theorem errataKappa_pos (n : ℕ) : 0 < errataKappa n :=
  lt_of_lt_of_le (by positivity) (errataKappa_ge_pow n)

private theorem errata_projC2_of_pos {κ : ℝ} (hκ : 0 < κ) :
    projC2 ![3, 1, 1]
        ((WithLp.toLp 2 ![2, -2, 0] : EuclideanSpace ℂ (Fin 3)) +
          (κ : ℂ) • (WithLp.toLp 2 ![0, -1, -1] : EuclideanSpace ℂ (Fin 3))) =
      WithLp.toLp 2 ![3, -1, -1] := by
  let v : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 ![2, -2, 0] + (κ : ℂ) • WithLp.toLp 2 ![0, -1, -1]
  change projC2 ![3, 1, 1] v = WithLp.toLp 2 ![3, -1, -1]
  have hv0 : v 0 = (2 : ℂ) := by simp [v]
  have hv1 : v 1 = -((2 + κ : ℝ) : ℂ) := by
    simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hv2 : v 2 = -((κ : ℝ) : ℂ) := by
    simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h2k_pos : 0 < 2 + κ := by linarith
  ext i
  rw [projC2_apply]
  fin_cases i <;> dsimp <;> split_ifs with h0
  · rw [hv0] at h0
  · rw [hv0]
    norm_num
  · rw [hv1] at h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  · rw [hv1, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2k_pos]
    simp only [one_mul]
    have hden : ((2 + κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2k_pos.ne'
    field_simp [hden]
  · rw [hv2] at h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  · rw [hv2, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
    have hden : ((κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ.ne'
    field_simp [hden]

private theorem errata_inertial_step (p w : EuclideanSpace ℂ (Fin 3)) (a b c : ℝ) :
    (p + (b : ℂ) • w) + (c : ℂ) • ((p + (b : ℂ) • w) - (p + (a : ℂ) • w)) =
      p + ((b + c * (b - a) : ℝ) : ℂ) • w := by
  have hsub : (p + (b : ℂ) • w) - (p + (a : ℂ) • w) = ((b - a : ℝ) : ℂ) • w := by
    rw [add_sub_add_left_eq_sub, Complex.ofReal_sub, sub_smul]
  rw [hsub, smul_smul, ← Complex.ofReal_mul, add_assoc, ← add_smul, ← Complex.ofReal_add]

private theorem errata_seq_formula (n : ℕ) :
    let s : Fin 3 → ℝ := ![3, 1, 1]
    let p : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![2, -2, 0]
    let w : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![0, -1, -1]
    let c₀ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![2, -3, -1]
    aglaT errataMap s (1 / 8) (1 / 4) (1 / 3) c₀ c₀ c₀ n =
        p + (errataA n : ℂ) • w ∧
      aglaD errataMap s (1 / 8) (1 / 4) (1 / 3) c₀ c₀ c₀ n =
        p + (errataB n : ℂ) • w ∧
      aglaC errataMap s (1 / 8) (1 / 4) (1 / 3) c₀ c₀ c₀ n =
        p + (errataKappa n : ℂ) • w := by
  intro s p w c₀
  have hc₀_eq : c₀ = p + (1 : ℂ) • w := by
    ext i
    fin_cases i <;> simp [c₀, p, w]
    norm_num
  induction n with
  | zero =>
    have ha0 : errataA 0 = 1 := by norm_num [errataA]
    have hb0 : errataB 0 = 1 := by norm_num [errataB]
    have hk0 : errataKappa 0 = 1 := by norm_num [errataKappa]
    rw [aglaT_zero, aglaD_zero, aglaC_zero, ha0, hb0, hk0, Complex.ofReal_one]
    exact ⟨hc₀_eq, hc₀_eq, hc₀_eq⟩
  | succ k ih =>
    rcases ih with ⟨ihT, ihD, ihC⟩
    have hproj :
        projC1 errataMap
            (projC2 s (aglaC errataMap s (1 / 8) (1 / 4) (1 / 3) c₀ c₀ c₀ k)) = p := by
      rw [ihC, errata_projC2_of_pos (errataKappa_pos k)]
      exact projC1_errataMap_target
    have hA_rec : (1 - (1 / 3 : ℝ)) * errataB k = errataA (k + 1) := by
      simp only [errataB, errataA, pow_succ]
      ring
    have hB_rec :
        errataA (k + 1) + (1 / 4 : ℝ) * (errataA (k + 1) - errataA k) = errataB (k + 1) := by
      simp only [errataA, errataB, pow_succ]
      ring
    have hK_rec :
        errataA (k + 1) + (1 / 8 : ℝ) * (errataA (k + 1) - errataA k) = errataKappa (k + 1) := by
      simp only [errataA, errataKappa, pow_succ]
      ring
    have ht_next :
        aglaT errataMap s (1 / 8) (1 / 4) (1 / 3) c₀ c₀ c₀ (k + 1) =
          p + (errataA (k + 1) : ℂ) • w := by
      rw [aglaT_succ, hproj, ihD]
      have hid :
          ((1 - (1 / 3 : ℝ) : ℝ) : ℂ) • (p + (errataB k : ℂ) • w) + ((1 / 3 : ℝ) : ℂ) • p =
            p + (((1 - (1 / 3 : ℝ)) * errataB k : ℝ) : ℂ) • w := by
        rw [smul_add, smul_smul, ← Complex.ofReal_mul, add_right_comm, ← add_smul,
          ← Complex.ofReal_add]
        have hc1 : ((1 - (1 / 3 : ℝ) + (1 / 3 : ℝ) : ℝ) : ℂ) = 1 := by norm_num
        rw [hc1, one_smul]
      rw [hid, hA_rec]
    have hc_next :
        aglaC errataMap s (1 / 8) (1 / 4) (1 / 3) c₀ c₀ c₀ (k + 1) =
          p + (errataKappa (k + 1) : ℂ) • w := by
      rw [aglaC_succ, ht_next, ihT, errata_inertial_step, hK_rec]
    have hd_next :
        aglaD errataMap s (1 / 8) (1 / 4) (1 / 3) c₀ c₀ c₀ (k + 1) =
          p + (errataB (k + 1) : ℂ) • w := by
      rw [aglaD_succ, ht_next, ihT, errata_inertial_step, hB_rec]
    exact ⟨ht_next, hd_next, hc_next⟩

/-- Counterexample showing that a cluster point `c*` in the nonregularity locus `D` can fail the
single-valued fixed-point equation `projC1 T (projC2 s c*) = c*`, even under
`Function.Injective errataMap`, strictly positive `s`, strictly positive admissible parameters
`(α, β, γ) = (1/8, 1/4, 1/3)`, initialization `c₀ = t₀ = d₀ ∈ coeffSubspace errataMap`, and with
every iterate `c_n ∉ nonregSet s`. -/
theorem thmMain_part2_counterexample_in_nonregSet :
    Function.Injective errataMap ∧
      (∀ i : Fin 3, (0 : ℝ) < (![3, 1, 1] : Fin 3 → ℝ) i) ∧
      (0 : ℝ) < 1 / 8 ∧ (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 / 3 ∧
      BetaGammaCond (1 / 4) (1 / 3) ∧ AlphaPosCond (1 / 8) (1 / 4) (1 / 3) ∧
      (WithLp.toLp 2 ![2, -3, -1] : EuclideanSpace ℂ (Fin 3)) ∈ coeffSubspace errataMap ∧
      Tendsto
          (aglaC errataMap ![3, 1, 1] (1 / 8) (1 / 4) (1 / 3)
            (WithLp.toLp 2 ![2, -3, -1]) (WithLp.toLp 2 ![2, -3, -1])
            (WithLp.toLp 2 ![2, -3, -1]))
          atTop (𝓝 (WithLp.toLp 2 ![2, -2, 0])) ∧
      MapClusterPt (WithLp.toLp 2 ![2, -2, 0]) atTop
          (aglaC errataMap ![3, 1, 1] (1 / 8) (1 / 4) (1 / 3)
            (WithLp.toLp 2 ![2, -3, -1]) (WithLp.toLp 2 ![2, -3, -1])
            (WithLp.toLp 2 ![2, -3, -1])) ∧
      (∀ n : ℕ,
        aglaC errataMap ![3, 1, 1] (1 / 8) (1 / 4) (1 / 3)
            (WithLp.toLp 2 ![2, -3, -1]) (WithLp.toLp 2 ![2, -3, -1])
            (WithLp.toLp 2 ![2, -3, -1]) n ∉
          nonregSet ![3, 1, 1]) ∧
      (WithLp.toLp 2 ![2, -2, 0] : EuclideanSpace ℂ (Fin 3)) ∈ nonregSet ![3, 1, 1] ∧
      projC1 errataMap (projC2 ![3, 1, 1] (WithLp.toLp 2 ![2, -2, 0])) ≠
        WithLp.toLp 2 ![2, -2, 0] := by
  let s : Fin 3 → ℝ := ![3, 1, 1]
  let p : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![2, -2, 0]
  let w : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![0, -1, -1]
  let c₀ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![2, -3, -1]
  have hs : ∀ i : Fin 3, (0 : ℝ) < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hbg : BetaGammaCond (1 / 4) (1 / 3) :=
    (betaGammaCond_lt_one_iff (1 / 4) (by norm_num)).2 ⟨by norm_num, by norm_num, by norm_num⟩
  have ha : AlphaPosCond (1 / 8) (1 / 4) (1 / 3) :=
    (alphaPosCond_lt_one_iff (1 / 8) (1 / 4) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  have hc₀_sub : c₀ ∈ coeffSubspace errataMap := by
    refine ⟨WithLp.toLp 2 ![2, -3], ?_⟩
    ext i
    fin_cases i <;> simp [c₀]
    norm_num
  have hseq : ∀ n : ℕ, aglaC errataMap s (1 / 8) (1 / 4) (1 / 3) c₀ c₀ c₀ n =
      p + (errataKappa n : ℂ) • w := fun n ↦ (errata_seq_formula n).2.2
  have htend_kappa : Tendsto errataKappa atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcomb := ((h1.const_mul (7 / 4 : ℝ)).sub (h2.const_mul (3 / 4 : ℝ)))
    change Tendsto
      (fun n : ℕ ↦ (7 / 4 : ℝ) * (1 / 2 : ℝ) ^ n - (3 / 4 : ℝ) * (1 / 3 : ℝ) ^ n)
      atTop (𝓝 0)
    simpa only [mul_zero, sub_zero] using hcomb
  have htend :
      Tendsto (aglaC errataMap s (1 / 8) (1 / 4) (1 / 3) c₀ c₀ c₀) atTop (𝓝 p) := by
    have hsmul : Tendsto (fun n : ℕ ↦ (errataKappa n : ℂ) • w) atTop (𝓝 0) := by
      have hc : Tendsto (fun n : ℕ ↦ (errataKappa n : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp htend_kappa
      simpa only [Complex.ofReal_zero, zero_smul] using hc.smul_const w
    have hsum := (tendsto_const_nhds (x := p)).add hsmul
    rw [add_zero] at hsum
    exact hsum.congr fun n ↦ (hseq n).symm
  have hnot_nonreg : ∀ n : ℕ,
      aglaC errataMap s (1 / 8) (1 / 4) (1 / 3) c₀ c₀ c₀ n ∉ nonregSet s := by
    intro n hmem
    rw [hseq n, mem_nonregSet_iff] at hmem
    rcases hmem with ⟨i, hi, -⟩
    have hκ : 0 < errataKappa n := errataKappa_pos n
    fin_cases i
    · simp [p, w] at hi
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p, w] at hi
      have hre : ((-2 : ℝ) + errataKappa n * (-1 : ℝ)) = 0 := by
        simpa using congr_arg Complex.re hi
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p, w] at hi
      have hre : ((0 : ℝ) + errataKappa n * (-1 : ℝ)) = 0 := by
        simpa using congr_arg Complex.re hi
      linarith
  have hp_nonreg : p ∈ nonregSet s := by
    refine ⟨2, ?_, ?_⟩
    · simp [p]
    · norm_num [s]
  have hproj2_p : projC2 s p = WithLp.toLp 2 ![3, -1, 1] := by
    ext i
    rw [projC2_apply]
    fin_cases i <;> dsimp <;> split_ifs with h0
    · simp [p] at h0
    · simp [p, s]
    · simp [p] at h0
    · simp [p, s]
    · simp [s]
    · exact absurd (by simp [p]) h0
  have hneq : projC1 errataMap (projC2 s p) ≠ p := by
    rw [hproj2_p, projC1_errataMap_pos_target]
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) heq
    simp [p] at h0
    norm_num at h0
  exact ⟨errataMap_injective, hs, by norm_num, by norm_num, by norm_num, hbg, ha, hc₀_sub,
    htend, htend.mapClusterPt, hnot_nonreg, hp_nonreg, hneq⟩

end ThmMainPart2

/-! ### Counterexample for regularized Lyapunov descent at `n = 1` when `d₀ ≠ t₀` -/

section PropFregPart1

/-- Counterexample showing that the unshifted `n = 1` regularized Lyapunov descent inequality can
fail when `d₀ ≠ t₀`, even under `Function.Injective witnessMap`, `s = ![1, 1]`, strictly positive
admissible `(α, β, γ) = (1/4, 1/4, 1/2)`, `c₀ = t₀ ∈ coeffSubspace witnessMap`, and
`d₀ ∈ coeffSubspace witnessMap`. -/
theorem propFreg_part1_counterexample_at_one :
    Function.Injective witnessMap ∧
      (∀ i : Fin 2, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) i) ∧
      (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 / 2 ∧
      BetaGammaCond (1 / 4) (1 / 2) ∧ AlphaPosCond (1 / 4) (1 / 4) (1 / 2) ∧
      (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℂ (Fin 2)) ∈ coeffSubspace witnessMap ∧
      (0 : EuclideanSpace ℂ (Fin 2)) ∈ coeffSubspace witnessMap ∧
      ∀ K₂ κ₁ : ℝ, 0 ≤ K₂ → 0 < κ₁ →
        ¬ (regObjFun witnessMap ![1, 1] K₂ (1 / 4)
              (WithLp.toLp 2
                (complexToRealIso 2
                  (aglaC witnessMap ![1, 1] (1 / 4) (1 / 4) (1 / 2)
                    (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![1, 1]) 0 1),
                complexToRealIso 2
                  (aglaT witnessMap ![1, 1] (1 / 4) (1 / 4) (1 / 2)
                    (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![1, 1]) 0 1))) +
            (((κ₁ * aglaDelta witnessMap ![1, 1] (1 / 4) (1 / 4) (1 / 2)
              (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![1, 1]) 0 1 ^ 2 : ℝ) : EReal)) ≤
          regObjFun witnessMap ![1, 1] K₂ (1 / 4)
            (WithLp.toLp 2
              (complexToRealIso 2
                (aglaC witnessMap ![1, 1] (1 / 4) (1 / 4) (1 / 2)
                  (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![1, 1]) 0 0),
              complexToRealIso 2
                (aglaT witnessMap ![1, 1] (1 / 4) (1 / 4) (1 / 2)
                  (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![1, 1]) 0 0)))) := by
  let s : Fin 2 → ℝ := ![1, 1]
  let c₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hs : ∀ i : Fin 2, (0 : ℝ) < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hbg : BetaGammaCond (1 / 4) (1 / 2) :=
    (betaGammaCond_lt_one_iff (1 / 4) (by norm_num)).2 ⟨by norm_num, by norm_num, by norm_num⟩
  have ha : AlphaPosCond (1 / 4) (1 / 4) (1 / 2) :=
    (alphaPosCond_lt_one_iff (1 / 4) (1 / 4) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  have hc₀_sub : c₀ ∈ coeffSubspace witnessMap := by
    refine ⟨WithLp.toLp 2 ![1], ?_⟩
    ext i
    fin_cases i <;> rfl
  have h0_sub : (0 : EuclideanSpace ℂ (Fin 2)) ∈ coeffSubspace witnessMap :=
    (coeffSubspace witnessMap).zero_mem
  refine ⟨witnessMap_injective, hs, by norm_num, by norm_num, by norm_num, hbg, ha,
    hc₀_sub, h0_sub, ?_⟩
  intro K₂ κ₁ hK₂ hκ₁ hineq
  have hc₀_mag : c₀ ∈ magSet s := fun i ↦ by fin_cases i <;> simp [c₀, s]
  have hrhs_zero :
      regObjFun witnessMap s K₂ (1 / 4)
        (WithLp.toLp 2
          (complexToRealIso 2 (aglaC witnessMap s (1 / 4) (1 / 4) (1 / 2) c₀ c₀ 0 0),
          complexToRealIso 2 (aglaT witnessMap s (1 / 4) (1 / 4) (1 / 2) c₀ c₀ 0 0))) = 0 := by
    rw [aglaC_zero, aglaT_zero, regObjFun_def, WithLp.toLp_fst, WithLp.toLp_snd, sub_self,
      norm_zero, realObjFun_complexToRealIso, objFun_def,
      VariationalAnalysis.charIndicator_of_mem hc₀_sub, Metric.infDist_zero_of_mem hc₀_mag]
    simp
  have hproj2 : projC2 s c₀ = c₀ := by
    ext i
    fin_cases i <;> simp [projC2_apply, c₀, s]
  have hproj1 : projC1 witnessMap (projC2 s c₀) = c₀ := by
    rw [hproj2]
    exact projC1_eq_self_of_mem hc₀_sub
  have ht₁ : aglaT witnessMap s (1 / 4) (1 / 4) (1 / 2) c₀ c₀ 0 1 = (1 / 2 : ℂ) • c₀ := by
    rw [aglaT_succ, aglaC_zero, aglaD_zero, hproj1, smul_zero, zero_add]
    norm_num
  have hdelta1_sq : aglaDelta witnessMap s (1 / 4) (1 / 4) (1 / 2) c₀ c₀ 0 1 ^ 2 = 1 / 2 := by
    rw [aglaDelta_succ, ht₁, aglaT_zero]
    have hdiff : (1 / 2 : ℂ) • c₀ - c₀ = ((-1 / 2 : ℝ) : ℂ) • c₀ := by
      ext i
      simp [c₀]
      ring
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hc₀_sq : ‖c₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [c₀]
      norm_num
    rw [hc₀_sq]
    norm_num
  have hreg_nonneg :
      (0 : EReal) ≤
        regObjFun witnessMap s K₂ (1 / 4)
          (WithLp.toLp 2
            (complexToRealIso 2 (aglaC witnessMap s (1 / 4) (1 / 4) (1 / 2) c₀ c₀ 0 1),
            complexToRealIso 2 (aglaT witnessMap s (1 / 4) (1 / 4) (1 / 2) c₀ c₀ 0 1))) := by
    rw [regObjFun_def]
    refine add_nonneg (realObjFun_nonneg witnessMap s _) (EReal.coe_nonneg.2 ?_)
    positivity
  have hlhs_gt :
      (0 : EReal) <
        regObjFun witnessMap s K₂ (1 / 4)
            (WithLp.toLp 2
              (complexToRealIso 2 (aglaC witnessMap s (1 / 4) (1 / 4) (1 / 2) c₀ c₀ 0 1),
              complexToRealIso 2 (aglaT witnessMap s (1 / 4) (1 / 4) (1 / 2) c₀ c₀ 0 1))) +
          (((κ₁ * aglaDelta witnessMap s (1 / 4) (1 / 4) (1 / 2) c₀ c₀ 0 1 ^ 2 : ℝ) :
            EReal)) := by
    have hterm_pos :
        (0 : EReal) <
          (((κ₁ * aglaDelta witnessMap s (1 / 4) (1 / 4) (1 / 2) c₀ c₀ 0 1 ^ 2 : ℝ) :
            EReal)) := by
      rw [hdelta1_sq]
      exact EReal.coe_pos.2 (by positivity)
    exact lt_of_lt_of_le hterm_pos (le_add_of_nonneg_left hreg_nonneg)
  rw [hrhs_zero] at hineq
  exact not_le_of_gt hlhs_gt hineq

end PropFregPart1

/-! ### Counterexample for projected distance descent at `n = 0` when `c₀ ∉ C₁` -/

section ThmPlotPart1

private theorem projC1_witnessMap_one_I :
    projC1 witnessMap (WithLp.toLp 2 ![1, Complex.I]) =
      WithLp.toLp 2 ![(1 + Complex.I) / 2, (1 + Complex.I) / 2] := by
  rw [projC1_eq_starProjection]
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · refine ⟨WithLp.toLp 2 ![(1 + Complex.I) / 2], ?_⟩
    ext i
    fin_cases i <;> rfl
  · rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨x, rfl⟩ := (mem_coeffSubspace_iff).1 hu
    have hx0 : witnessMap x 0 = x 0 := rfl
    have hx1 : witnessMap x 1 = x 0 := rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Pi.star_apply, hx0, hx1, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring

private theorem norm_one_add_I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num

private theorem projC2_diag_one_add_I {r : ℝ} (hr : 0 < r) :
    projC2 ![1, 1]
        ((r : ℂ) • (WithLp.toLp 2 ![1 + Complex.I, 1 + Complex.I] : EuclideanSpace ℂ (Fin 2))) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (WithLp.toLp 2 ![1 + Complex.I, 1 + Complex.I] : EuclideanSpace ℂ (Fin 2)) := by
  let e : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 + Complex.I, 1 + Complex.I]
  have h1I : (1 : ℂ) + Complex.I ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hsq2_pos : 0 < Real.sqrt 2 := by positivity
  have hsq2C : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsq2_pos.ne'
  have hnorm : ‖(r : ℂ) * (1 + Complex.I)‖ = r * Real.sqrt 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, norm_one_add_I]
  ext i
  have hval : ((r : ℂ) • e) i = (r : ℂ) * (1 + Complex.I) := by
    fin_cases i <;> simp [e, mul_add]
  have hs1 : (![1, 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
  have he_i : (![1 + Complex.I, 1 + Complex.I] : Fin 2 → ℂ) i = 1 + Complex.I := by
    fin_cases i <;> rfl
  rw [projC2_apply]
  split_ifs with h0
  · rw [hval] at h0
    exact absurd h0 (mul_ne_zero hrC h1I)
  · rw [hval, hnorm, hs1]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul]
    rw [he_i]
    push_cast
    field_simp [hrC, hsq2C]

private theorem plot_projC2_c0 :
    projC2 ![1, 1] (WithLp.toLp 2 ![1, Complex.I]) = WithLp.toLp 2 ![1, Complex.I] := by
  ext i
  rw [projC2_apply]
  fin_cases i <;> dsimp <;> split_ifs with h0
  · simp at h0
  · simp
  · simp [Complex.I_ne_zero] at h0
  · simp

private theorem plot_aglaT_one :
    aglaT witnessMap ![1, 1] (1 / 4) (1 / 4) 1 (WithLp.toLp 2 ![1, Complex.I]) 0 0 1 =
      ((1 / 2 : ℝ) : ℂ) • (WithLp.toLp 2 ![1 + Complex.I, 1 + Complex.I] :
        EuclideanSpace ℂ (Fin 2)) := by
  rw [aglaT_succ, aglaC_zero, plot_projC2_c0, projC1_witnessMap_one_I]
  simp only [sub_self, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul]
  ext i
  fin_cases i <;> simp <;> ring

private theorem plot_aglaC_one :
    aglaC witnessMap ![1, 1] (1 / 4) (1 / 4) 1 (WithLp.toLp 2 ![1, Complex.I]) 0 0 1 =
      ((5 / 8 : ℝ) : ℂ) • (WithLp.toLp 2 ![1 + Complex.I, 1 + Complex.I] :
        EuclideanSpace ℂ (Fin 2)) := by
  rw [aglaC_succ, plot_aglaT_one, aglaT_zero, sub_zero, smul_smul, ← Complex.ofReal_mul,
    ← add_smul]
  congr 1
  push_cast
  ring

private theorem plot_agla_tail (m : ℕ) :
    let s : Fin 2 → ℝ := ![1, 1]
    let c₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
    let e : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 + Complex.I, 1 + Complex.I]
    aglaT witnessMap s (1 / 4) (1 / 4) 1 c₀ 0 0 (m + 2) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • e ∧
      ∃ r : ℝ, 0 < r ∧
        aglaC witnessMap s (1 / 4) (1 / 4) 1 c₀ 0 0 (m + 2) = (r : ℂ) • e := by
  intro s c₀ e
  have hu_sub : ((1 / Real.sqrt 2 : ℝ) : ℂ) • e ∈ coeffSubspace witnessMap := by
    refine ⟨WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I)], ?_⟩
    ext i
    fin_cases i <;> rfl
  have hstep_proj : ∀ {r : ℝ}, 0 < r →
      projC1 witnessMap (projC2 s ((r : ℂ) • e)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) • e := by
    intro r hr
    rw [projC2_diag_one_add_I hr]
    exact projC1_eq_self_of_mem hu_sub
  induction m with
  | zero =>
    have ht2 : aglaT witnessMap s (1 / 4) (1 / 4) 1 c₀ 0 0 2 =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • e := by
      rw [aglaT_succ, plot_aglaC_one, sub_self, Complex.ofReal_zero, zero_smul, zero_add,
        Complex.ofReal_one, one_smul]
      exact hstep_proj (by norm_num)
    have hsq2_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsq2_pos : 0 < Real.sqrt 2 := by positivity
    have hinv : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := one_div_lt_one_div_of_lt hsq2_pos hsq2_lt
    have hr0 : 0 < (5 / 4 : ℝ) * (1 / Real.sqrt 2) - 1 / 8 := by linarith
    refine ⟨ht2, (5 / 4 : ℝ) * (1 / Real.sqrt 2) - 1 / 8, hr0, ?_⟩
    rw [aglaC_succ, ht2, plot_aglaT_one]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  | succ k ih =>
    rcases ih with ⟨ihT, r, hr, ihC⟩
    have ht_next : aglaT witnessMap s (1 / 4) (1 / 4) 1 c₀ 0 0 (k + 3) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • e := by
      rw [aglaT_succ, ihC, sub_self, Complex.ofReal_zero, zero_smul, zero_add,
        Complex.ofReal_one, one_smul]
      exact hstep_proj hr
    refine ⟨ht_next, 1 / Real.sqrt 2, by positivity, ?_⟩
    rw [aglaC_succ, ht_next, ihT, sub_self, smul_zero, add_zero]

/-- Counterexample showing that the projected iterate distance inequality can fail at `n = 0` when
`c₀ ∉ coeffSubspace witnessMap`, even under `Function.Injective witnessMap`, `s = ![1, 1]`,
strictly positive admissible parameters `(α, β, γ) = (1/4, 1/4, 1)`,
`t₀ = d₀ ∈ coeffSubspace witnessMap`, and `aglaC ... n ∉ nonregSet s` for all `n : ℕ`. -/
theorem thmPlot_part1_counterexample_at_zero :
    Function.Injective witnessMap ∧
      (∀ i : Fin 2, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) i) ∧
      (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 ∧
      BetaGammaCond (1 / 4) 1 ∧ AlphaPosCond (1 / 4) (1 / 4) 1 ∧
      (0 : EuclideanSpace ℂ (Fin 2)) ∈ coeffSubspace witnessMap ∧
      (WithLp.toLp 2 ![1, Complex.I] : EuclideanSpace ℂ (Fin 2)) ∉ coeffSubspace witnessMap ∧
      (∀ n : ℕ,
        aglaC witnessMap ![1, 1] (1 / 4) (1 / 4) 1 (WithLp.toLp 2 ![1, Complex.I]) 0 0 n ∉
          nonregSet ![1, 1]) ∧
      ¬ (Metric.infDist
            (projC1 witnessMap
              (projC2 ![1, 1]
                (aglaC witnessMap ![1, 1] (1 / 4) (1 / 4) 1
                  (WithLp.toLp 2 ![1, Complex.I]) 0 0 0)))
            (magSet ![1, 1]) ^ 2 ≤
          Metric.infDist
              (aglaC witnessMap ![1, 1] (1 / 4) (1 / 4) 1
                (WithLp.toLp 2 ![1, Complex.I]) 0 0 0)
              (magSet ![1, 1]) ^ 2 -
            ‖projC1 witnessMap
                (projC2 ![1, 1]
                  (aglaC witnessMap ![1, 1] (1 / 4) (1 / 4) 1
                    (WithLp.toLp 2 ![1, Complex.I]) 0 0 0)) -
              aglaC witnessMap ![1, 1] (1 / 4) (1 / 4) 1
                (WithLp.toLp 2 ![1, Complex.I]) 0 0 0‖ ^ 2) := by
  let s : Fin 2 → ℝ := ![1, 1]
  let c₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
  let e : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 + Complex.I, 1 + Complex.I]
  have hs : ∀ i : Fin 2, (0 : ℝ) < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hbg : BetaGammaCond (1 / 4) 1 := betaGammaCond_one (1 / 4)
  have ha : AlphaPosCond (1 / 4) (1 / 4) 1 := (alphaPosCond_one_iff (1 / 4) (1 / 4)).2 (by norm_num)
  have h0_sub : (0 : EuclideanSpace ℂ (Fin 2)) ∈ coeffSubspace witnessMap :=
    (coeffSubspace witnessMap).zero_mem
  have hc₀_not : c₀ ∉ coeffSubspace witnessMap := by
    rintro ⟨x, hx⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hx
    have h1 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hx
    change x 0 = 1 at h0
    change x 0 = Complex.I at h1
    have hEq : (1 : ℂ) = Complex.I := h0.symm.trans h1
    have him := congr_arg Complex.im hEq
    norm_num at him
  have h1I_ne : (1 : ℂ) + Complex.I ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
  have hnot_nonreg_smul : ∀ {r : ℝ}, 0 < r → (r : ℂ) • e ∉ nonregSet s := by
    intro r hr hmem
    rw [mem_nonregSet_iff] at hmem
    rcases hmem with ⟨i, hi, -⟩
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    fin_cases i <;>
      · simp only [PiLp.smul_apply, smul_eq_mul, e] at hi
        exact mul_ne_zero hrC h1I_ne hi
  have hnot_nonreg : ∀ n : ℕ, aglaC witnessMap s (1 / 4) (1 / 4) 1 c₀ 0 0 n ∉ nonregSet s := by
    intro n
    rcases n with _ | _ | m
    · rw [aglaC_zero, mem_nonregSet_iff]
      rintro ⟨i, hi, -⟩
      fin_cases i
      · simp [c₀] at hi
      · simp [c₀, Complex.I_ne_zero] at hi
    · rw [plot_aglaC_one]
      exact hnot_nonreg_smul (by norm_num)
    · obtain ⟨-, r, hr, hc⟩ := plot_agla_tail m
      rw [hc]
      exact hnot_nonreg_smul hr
  refine ⟨witnessMap_injective, hs, by norm_num, by norm_num, by norm_num, hbg, ha,
    h0_sub, hc₀_not, hnot_nonreg, ?_⟩
  intro hineq
  have hc₀_mag : c₀ ∈ magSet s := fun i ↦ by
    fin_cases i <;> simp [c₀, s]
  have hinf0 : Metric.infDist c₀ (magSet s) = 0 := Metric.infDist_zero_of_mem hc₀_mag
  have hnorm_diff : ‖projC1 witnessMap (projC2 s c₀) - c₀‖ ^ 2 = 1 := by
    rw [plot_projC2_c0, projC1_witnessMap_one_I, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, c₀]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    norm_num
  rw [aglaC_zero, hinf0, hnorm_diff] at hineq
  have hlhs : 0 ≤ Metric.infDist (projC1 witnessMap (projC2 s c₀)) (magSet s) ^ 2 := sq_nonneg _
  linarith

end ThmPlotPart1

end Papers.arxiv_2306_12504
