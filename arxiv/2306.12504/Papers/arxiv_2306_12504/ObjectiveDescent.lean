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

public import Papers.arxiv_2306_12504.ParameterRegimes
public import Papers.arxiv_2306_12504.DistanceProj
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Objective Descent and Cluster Point Analysis for AGLA and FGLA

This module formalizes Section 4 (`\ref{thm:Main}`), the FGLA specialization (parts (i)--(ii)),
and the first part of Corollary `\ref{thm:plot}` of Nenov, Nguyen, Balazs, and Bot
(`arXiv:2306.12504`).

## Main declarations

- **Algebraic and Pythagorean descent identities**: `agla_projC1_identity`, `agla_pr2`, `agla_pr3`,
  `agla_pr4`, `agla_pr4_succ`, `agla_pr4_zero`, `agla_pr5`, `agla_pr5_zero`.
- **Descent constants and single-step inequalities**: `aglaK1`, `aglaK2`,
  `aglaK1_gt_aglaK2_of_alphaCond`, `aglaK1_gt_aglaK2_of_alphaPosCond`,
  `agla_descent_step_case1`, `agla_descent_step_case2`, `agla_descent_step_explicit`,
  `agla_descent_step_explicit_of_eq`, `agla_thmMain_descent`, `agla_thmMain_descent_of_eq`,
  `agla_thmMain_descent_pos`.
- **Asymptotics, boundedness, and cluster points**: `antitone_agla_energy`,
  `summable_aglaDelta_sq`, `tendsto_aglaDelta_zero`, `exists_tendsto_infDist_sq_aglaC`,
  `exists_tendsto_infDist_aglaC`, `exists_tendsto_infDist_sq_and_sqrt_aglaC`,
  `tendsto_aglaC_sub_aglaT_zero`, `tendsto_aglaC_sub_aglaD_zero`,
  `tendsto_projC1_projC2_sub_aglaC_zero`, `isBounded_range_aglaC`, `isBounded_range_aglaT`,
  `exists_clusterPt_aglaC`, `exists_mapClusterPt_aglaC`, `agla_clusterPt_mem_coeffSubspace`,
  `agla_clusterPt_projC2Set`, `agla_clusterPt_fixed_of_notMem_nonregSet`.
- **FGLA specialization (parts (i)--(ii))**: `fgla_thmMain_descent`, `fgla_thmMain_descent_of_eq`,
  `fgla_thmMain_descent_pos`, `summable_fglaDelta_sq`, `tendsto_fglaDelta_zero`,
  `exists_tendsto_infDist_sq_fglaC`, `exists_tendsto_infDist_fglaC`, `isBounded_range_fglaC`,
  `isBounded_range_fglaT`, `exists_clusterPt_fglaC`, `exists_mapClusterPt_fglaC`,
  `fgla_clusterPt_mem_coeffSubspace`, `fgla_clusterPt_projC2Set`,
  `fgla_clusterPt_fixed_of_notMem_nonregSet`.
- **Projected iterate distance descent**: `projC1_projC2_infDist_sq_le_of_mem`,
  `agla_proj_infDist_sq_le_of_mem`, `agla_proj_infDist_sq_le_succ`,
  `agla_proj_infDist_sq_le_of_pos`, `agla_proj_infDist_sq_le_zero`.

## Source correspondence

- Section 4 (`\eqref{PR1.5}`--`\eqref{PR7.5}`, `\eqref{ConvCrit}`, `\ref{thm:Main}`):
  `agla_projC1_identity`, `agla_pr4`, `agla_pr5`, `agla_thmMain_descent`,
  `antitone_agla_energy`, `summable_aglaDelta_sq`, `tendsto_aglaDelta_zero`,
  `exists_tendsto_infDist_sq_aglaC`, `tendsto_projC1_projC2_sub_aglaC_zero`,
  `isBounded_range_aglaC`, `exists_clusterPt_aglaC`, `agla_clusterPt_projC2Set`,
  `agla_clusterPt_fixed_of_notMem_nonregSet`.
- Section 5 (FGLA Corollary, parts (i)--(ii)): `fgla_thmMain_descent`, `summable_fglaDelta_sq`,
  `tendsto_fglaDelta_zero`, `exists_tendsto_infDist_sq_fglaC`, `isBounded_range_fglaC`,
  `fgla_clusterPt_projC2Set`, `fgla_clusterPt_fixed_of_notMem_nonregSet`.
- Section 5 (Corollary `\ref{thm:plot}`, part (i)): `agla_proj_infDist_sq_le_succ`,
  `agla_proj_infDist_sq_le_of_mem`.

## Formalization Notes

- In Section 4 (`\ref{thm:Main}` part (i)), the energy descent inequality is stated for `n ≥ 1`
  (relating `c_1, Δ_{t_1}` to `c_0, Δ_{t_0}`), which can fail at `n = 1` unless `c_0 = t_0 = d_0`
  and `c_0 ∈ C_1`; it holds unconditionally for `n ≥ 2` (`n + 1` and `n` with `n ≥ 1` here),
  and from `n ≥ 1` under `c_0 = t_0 ∧ d_0 = t_0 ∧ c_0 ∈ coeffSubspace T`.
- In Section 4 (`\ref{thm:Main}` part (ii)) and the FGLA corollary, cluster points `c*` in the
  nonregularity locus `D` satisfy the set-valued inclusion `∃ v ∈ projC2Set s c*, projC1 T v = c*`
  unconditionally, and the single-valued fixed-point equation `projC1 T (projC2 s c*) = c*` when
  `c* ∉ nonregSet s`.
- In Section 5 (`\ref{thm:plot}` part (i)), the projected distance inequality holds unconditionally
  for `n ≥ 1` and at `n = 0` when `c_0 ∈ coeffSubspace T`.
-/

@[expose] public section

open Filter Bornology
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2306_12504

/-! ### Algebraic and Pythagorean descent identities -/

section AlgebraicDescent

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (α β γ : ℝ) (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M))

/-- Rewritten AGLA `t`-update expressing `P_{C₁}(P_{C₂}(c_n))` as an affine combination of
`t_{n+1}` and `d_n` whenever `γ ≠ 0`. -/
theorem agla_projC1_identity (hγ : γ ≠ 0) (n : ℕ) :
    ((1 / γ : ℝ) : ℂ) • aglaT T s α β γ c₀ t₀ d₀ (n + 1) +
      (((γ - 1) / γ : ℝ) : ℂ) • aglaD T s α β γ c₀ t₀ d₀ n =
      projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)) := by
  rw [aglaT_succ]
  set d := aglaD T s α β γ c₀ t₀ d₀ n
  set p := projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n))
  have hc0 : (1 / γ) * (1 - γ) + (γ - 1) / γ = 0 := by
    field_simp
    ring
  have hc1 : (1 / γ) * γ = 1 := by
    field_simp
  calc
    ((1 / γ : ℝ) : ℂ) • (((1 - γ : ℝ) : ℂ) • d + (γ : ℂ) • p) +
        (((γ - 1) / γ : ℝ) : ℂ) • d
      = (((1 / γ) * (1 - γ) : ℝ) : ℂ) • d + (((1 / γ) * γ : ℝ) : ℂ) • p +
          (((γ - 1) / γ : ℝ) : ℂ) • d := by
        simp only [smul_add, smul_smul, ← Complex.ofReal_mul]
    _ = (((1 / γ) * (1 - γ) + (γ - 1) / γ : ℝ) : ℂ) • d + (((1 / γ) * γ : ℝ) : ℂ) • p := by
        rw [add_right_comm, ← add_smul, ← Complex.ofReal_add]
    _ = p := by
        rw [hc0, hc1, Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, zero_add]

/-- Generalized parallelogram expansion of `‖z - P_{C₁}(P_{C₂}(c_n))‖²` in terms of `t_{n+1}`
and `d_n`. -/
theorem agla_pr2 (hγ : γ ≠ 0) (n : ℕ) (z : EuclideanSpace ℂ (Fin M)) :
    ‖z - projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n))‖ ^ 2 =
      (1 / γ) * ‖z - aglaT T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 +
        ((γ - 1) / γ) * ‖z - aglaD T s α β γ c₀ t₀ d₀ n‖ ^ 2 -
        ((γ - 1) / γ ^ 2) *
          ‖aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaD T s α β γ c₀ t₀ d₀ n‖ ^ 2 := by
  set t1 := aglaT T s α β γ c₀ t₀ d₀ (n + 1)
  set d := aglaD T s α β γ c₀ t₀ d₀ n
  have hsum : 1 / γ + (γ - 1) / γ = 1 := by
    field_simp
    ring
  have hprod : (1 / γ) * ((γ - 1) / γ) = (γ - 1) / γ ^ 2 := by
    field_simp
  have hid :
      z - projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)) =
        ((1 / γ : ℝ) : ℂ) • (z - t1) + (((γ - 1) / γ : ℝ) : ℂ) • (z - d) := by
    rw [← agla_projC1_identity T s α β γ c₀ t₀ d₀ hγ n]
    have hz : ((1 / γ + (γ - 1) / γ : ℝ) : ℂ) • z = z := by
      rw [hsum, Complex.ofReal_one, one_smul]
    calc
      z - (((1 / γ : ℝ) : ℂ) • t1 + (((γ - 1) / γ : ℝ) : ℂ) • d)
        = ((1 / γ + (γ - 1) / γ : ℝ) : ℂ) • z -
            (((1 / γ : ℝ) : ℂ) • t1 + (((γ - 1) / γ : ℝ) : ℂ) • d) := by rw [hz]
      _ = ((1 / γ : ℝ) : ℂ) • (z - t1) + (((γ - 1) / γ : ℝ) : ℂ) • (z - d) := by
          rw [Complex.ofReal_add, add_smul, smul_sub, smul_sub]
          abel
  have hdiff : (z - t1) - (z - d) = d - t1 := by abel
  rw [hid, generalized_parallelogram_complex, hsum, hprod, hdiff, norm_sub_rev d t1]
  field_simp

/-- Combined Pythagorean and parallelogram identity for arbitrary `z ∈ coeffSubspace T`. -/
theorem agla_pr3 (hγ : γ ≠ 0) (n : ℕ) {z : EuclideanSpace ℂ (Fin M)}
    (hz : z ∈ coeffSubspace T) :
    ‖projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)) -
          projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)‖ ^ 2 -
        ((γ - 1) / γ ^ 2) *
          ‖aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaD T s α β γ c₀ t₀ d₀ n‖ ^ 2 =
      ‖z - projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)‖ ^ 2 -
        (1 / γ) * ‖z - aglaT T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 -
        ((γ - 1) / γ) * ‖z - aglaD T s α β γ c₀ t₀ d₀ n‖ ^ 2 := by
  have hpyth := norm_sq_projC1_sub (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)) hz
  have hpr2 := agla_pr2 T s α β γ c₀ t₀ d₀ hγ n z
  linarith

/-- Equated difference identity for `c_n, c_{n+1} ∈ coeffSubspace T`. -/
theorem agla_pr4 (hs : ∀ i, 0 ≤ s i) (hγ : γ ≠ 0) (n : ℕ)
    (hcₙ : aglaC T s α β γ c₀ t₀ d₀ n ∈ coeffSubspace T)
    (hcₙ₁ : aglaC T s α β γ c₀ t₀ d₀ (n + 1) ∈ coeffSubspace T) :
    ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)‖ ^ 2 -
        (1 / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 -
        ((γ - 1) / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaD T s α β γ c₀ t₀ d₀ n‖ ^ 2 =
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 -
        (1 / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 -
        ((γ - 1) / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ n - aglaD T s α β γ c₀ t₀ d₀ n‖ ^ 2 := by
  have h1 := agla_pr3 T s α β γ c₀ t₀ d₀ hγ n hcₙ₁
  have h0 := agla_pr3 T s α β γ c₀ t₀ d₀ hγ n hcₙ
  rw [infDist_magSet_eq_norm_sub_projC2 hs (aglaC T s α β γ c₀ t₀ d₀ n)]
  linarith

/-- Unconditional equated difference identity at step `n + 1` when `t₀, d₀ ∈ coeffSubspace T`. -/
theorem agla_pr4_succ (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T)
    (hd₀ : d₀ ∈ coeffSubspace T) (hγ : γ ≠ 0) (n : ℕ) :
    ‖aglaC T s α β γ c₀ t₀ d₀ (n + 2) - projC2 s (aglaC T s α β γ c₀ t₀ d₀ (n + 1))‖ ^ 2 -
        (1 / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ (n + 2) - aglaT T s α β γ c₀ t₀ d₀ (n + 2)‖ ^ 2 -
        ((γ - 1) / γ) *
          ‖aglaC T s α β γ c₀ t₀ d₀ (n + 2) - aglaD T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 =
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 -
        (1 / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ (n + 2)‖ ^ 2 -
        ((γ - 1) / γ) *
          ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaD T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 :=
  agla_pr4 T s α β γ c₀ t₀ d₀ hs hγ (n + 1)
    (aglaC_mem_coeffSubspace_succ T s α β γ ht₀ hd₀ n)
    (aglaC_mem_coeffSubspace_succ T s α β γ ht₀ hd₀ (n + 1))

/-- Equated difference identity at `n = 0` when `c₀, t₀, d₀ ∈ coeffSubspace T`. -/
theorem agla_pr4_zero (hs : ∀ i, 0 ≤ s i) (hc₀ : c₀ ∈ coeffSubspace T)
    (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) (hγ : γ ≠ 0) :
    ‖aglaC T s α β γ c₀ t₀ d₀ 1 - projC2 s (aglaC T s α β γ c₀ t₀ d₀ 0)‖ ^ 2 -
        (1 / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ 1 - aglaT T s α β γ c₀ t₀ d₀ 1‖ ^ 2 -
        ((γ - 1) / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ 1 - aglaD T s α β γ c₀ t₀ d₀ 0‖ ^ 2 =
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ 0) (magSet s) ^ 2 -
        (1 / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ 0 - aglaT T s α β γ c₀ t₀ d₀ 1‖ ^ 2 -
        ((γ - 1) / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ 0 - aglaD T s α β γ c₀ t₀ d₀ 0‖ ^ 2 :=
  agla_pr4 T s α β γ c₀ t₀ d₀ hs hγ 0 hc₀ (aglaC_mem_coeffSubspace_succ T s α β γ ht₀ hd₀ 0)

private theorem agla_pr5_aux (hs : ∀ i, 0 ≤ s i) (hγ : γ ≠ 0) (n : ℕ)
    (hcₙ : aglaC T s α β γ c₀ t₀ d₀ n ∈ coeffSubspace T)
    (hcₙ₁ : aglaC T s α β γ c₀ t₀ d₀ (n + 1) ∈ coeffSubspace T)
    (hcd : ‖aglaC T s α β γ c₀ t₀ d₀ n - aglaD T s α β γ c₀ t₀ d₀ n‖ =
      |α - β| * aglaDelta T s α β γ c₀ t₀ d₀ n) :
    Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 -
        (α ^ 2 / γ) * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 -
        ((γ - 1) / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaD T s α β γ c₀ t₀ d₀ n‖ ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 -
        (1 / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 -
        ((γ - 1) / γ) * (α - β) ^ 2 * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 := by
  have hpr4 := agla_pr4 T s α β γ c₀ t₀ d₀ hs hγ n hcₙ hcₙ₁
  have hdist :
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 ≤
        ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)‖ ^ 2 := by
    have hle :
        Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ≤
          ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (projC2_mem hs _)
    exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
  have hct :
      (1 / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 =
        (α ^ 2 / γ) * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 := by
    rw [norm_aglaC_sub_aglaT_succ, mul_pow, sq_abs]
    ring
  have hcd_sq :
      ((γ - 1) / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ n - aglaD T s α β γ c₀ t₀ d₀ n‖ ^ 2 =
        ((γ - 1) / γ) * (α - β) ^ 2 * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 := by
    rw [hcd, mul_pow, sq_abs]
    ring
  linarith

/-- One-step distance inequality at step `n + 1` (relating `n + 2` and `n + 1`) for arbitrary
`c₀` and `t₀, d₀ ∈ coeffSubspace T`. -/
theorem agla_pr5 (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    (hγ : γ ≠ 0) (n : ℕ) :
    Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 2)) (magSet s) ^ 2 -
        (α ^ 2 / γ) * aglaDelta T s α β γ c₀ t₀ d₀ (n + 2) ^ 2 -
        ((γ - 1) / γ) *
          ‖aglaC T s α β γ c₀ t₀ d₀ (n + 2) - aglaD T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 -
        (1 / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ (n + 2)‖ ^ 2 -
        ((γ - 1) / γ) * (α - β) ^ 2 * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 :=
  agla_pr5_aux T s α β γ c₀ t₀ d₀ hs hγ (n + 1)
    (aglaC_mem_coeffSubspace_succ T s α β γ ht₀ hd₀ n)
    (aglaC_mem_coeffSubspace_succ T s α β γ ht₀ hd₀ (n + 1))
    (norm_aglaC_sub_aglaD_succ T s α β γ c₀ t₀ d₀ n)

/-- One-step distance inequality at `n = 0` (relating `1` and `0`) when `c₀ = t₀`, `d₀ = t₀`, and
`t₀ ∈ coeffSubspace T`. -/
theorem agla_pr5_zero (hs : ∀ i, 0 ≤ s i) (hc₀t₀ : c₀ = t₀) (hd₀t₀ : d₀ = t₀)
    (ht₀ : t₀ ∈ coeffSubspace T) (hγ : γ ≠ 0) :
    Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ 1) (magSet s) ^ 2 -
        (α ^ 2 / γ) * aglaDelta T s α β γ c₀ t₀ d₀ 1 ^ 2 -
        ((γ - 1) / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ 1 - aglaD T s α β γ c₀ t₀ d₀ 0‖ ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ 0) (magSet s) ^ 2 -
        (1 / γ) * ‖aglaC T s α β γ c₀ t₀ d₀ 0 - aglaT T s α β γ c₀ t₀ d₀ 1‖ ^ 2 -
        ((γ - 1) / γ) * (α - β) ^ 2 * aglaDelta T s α β γ c₀ t₀ d₀ 0 ^ 2 := by
  have hc₀ : aglaC T s α β γ c₀ t₀ d₀ 0 ∈ coeffSubspace T := by simpa [hc₀t₀] using ht₀
  have hd₀ : d₀ ∈ coeffSubspace T := by simpa [hd₀t₀] using ht₀
  have hc₁ : aglaC T s α β γ c₀ t₀ d₀ 1 ∈ coeffSubspace T :=
    aglaC_mem_coeffSubspace_succ T s α β γ ht₀ hd₀ 0
  have hcd :
      ‖aglaC T s α β γ c₀ t₀ d₀ 0 - aglaD T s α β γ c₀ t₀ d₀ 0‖ =
        |α - β| * aglaDelta T s α β γ c₀ t₀ d₀ 0 := by
    simp [hc₀t₀, hd₀t₀]
  exact agla_pr5_aux T s α β γ c₀ t₀ d₀ hs hγ 0 hc₀ hc₁ hcd

end AlgebraicDescent

/-! ### Descent constants and single-step inequalities for Theorem `thm:Main` -/

section DescentStep

/-- Explicit leading descent constant `K₁` matching the regime `γ ≤ 1` (`k1Case1`) or `1 < γ`
(`k1Case2`). -/
noncomputable def aglaK1 (α β γ : ℝ) : ℝ :=
  if γ ≤ 1 then k1Case1 α β γ else k1Case2 α β γ

/-- Explicit trailing descent constant `K₂` matching the regime `γ ≤ 1` (`k2Case1`) or `1 < γ`
(`k2Case2`). -/
noncomputable def aglaK2 (α β γ : ℝ) : ℝ :=
  if γ ≤ 1 then k2Case1 α β γ else k2Case2 α β γ

/-- Definitional unfolding of `aglaK1`. -/
theorem aglaK1_def (α β γ : ℝ) :
    aglaK1 α β γ = if γ ≤ 1 then k1Case1 α β γ else k1Case2 α β γ := rfl

/-- Definitional unfolding of `aglaK2`. -/
theorem aglaK2_def (α β γ : ℝ) :
    aglaK2 α β γ = if γ ≤ 1 then k2Case1 α β γ else k2Case2 α β γ := rfl

/-- Evaluation of `aglaK1` in the regime `γ ≤ 1`. -/
@[simp, grind =]
theorem aglaK1_le_one (α β : ℝ) {γ : ℝ} (hγ : γ ≤ 1) :
    aglaK1 α β γ = k1Case1 α β γ := by
  rw [aglaK1_def, ite_eq_left_iff]
  exact fun h ↦ absurd hγ h

/-- Evaluation of `aglaK1` in the regime `1 < γ`. -/
@[simp, grind =]
theorem aglaK1_gt_one (α β : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    aglaK1 α β γ = k1Case2 α β γ := by
  rw [aglaK1_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le_of_gt hγ)

/-- Evaluation of `aglaK2` in the regime `γ ≤ 1`. -/
@[simp, grind =]
theorem aglaK2_le_one (α β : ℝ) {γ : ℝ} (hγ : γ ≤ 1) :
    aglaK2 α β γ = k2Case1 α β γ := by
  rw [aglaK2_def, ite_eq_left_iff]
  exact fun h ↦ absurd hγ h

/-- Evaluation of `aglaK2` in the regime `1 < γ`. -/
@[simp, grind =]
theorem aglaK2_gt_one (α β : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    aglaK2 α β γ = k2Case2 α β γ := by
  rw [aglaK2_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le_of_gt hγ)

/-- Under `BetaGammaCond β γ` and `AlphaCond α β γ`, `aglaK1 α β γ > aglaK2 α β γ ≥ 0`. -/
theorem aglaK1_gt_aglaK2_of_alphaCond {α β γ : ℝ} (hβγ : BetaGammaCond β γ)
    (hα : AlphaCond α β γ) : aglaK1 α β γ > aglaK2 α β γ ∧ aglaK2 α β γ ≥ 0 := by
  rcases hβγ with ⟨hγ0, hγ2, hβ0, hβ1⟩
  rcases hα with ⟨hα0, hα1⟩
  by_cases hγ1 : γ ≤ 1
  · rw [aglaK1_le_one α β hγ1, aglaK2_le_one α β hγ1]
    rw [alphaUpperBound_le_one β hγ1] at hα1
    exact lem_para_case1_nonneg hγ0 hγ1 hβ0 hβ1 hα0 hα1
  · have h1γ : 1 < γ := lt_of_not_ge hγ1
    rw [aglaK1_gt_one α β h1γ, aglaK2_gt_one α β h1γ]
    rw [alphaUpperBound_gt_one β h1γ] at hα1
    exact lem_para_case2_nonneg h1γ hγ2 hβ0 hβ1 hα0 hα1

/-- Under `BetaGammaCond β γ` and `AlphaPosCond α β γ`, `aglaK1 α β γ > aglaK2 α β γ > 0`. -/
theorem aglaK1_gt_aglaK2_of_alphaPosCond {α β γ : ℝ} (hβγ : BetaGammaCond β γ)
    (hα : AlphaPosCond α β γ) : aglaK1 α β γ > aglaK2 α β γ ∧ aglaK2 α β γ > 0 := by
  rcases hβγ with ⟨hγ0, hγ2, hβ0, hβ1⟩
  rcases hα with ⟨hα0, hα1⟩
  by_cases hγ1 : γ ≤ 1
  · rw [aglaK1_le_one α β hγ1, aglaK2_le_one α β hγ1]
    rw [alphaUpperBound_le_one β hγ1] at hα1
    exact lem_para_case1 hγ0 hγ1 hβ0 hβ1 hα0 hα1
  · have h1γ : 1 < γ := lt_of_not_ge hγ1
    rw [aglaK1_gt_one α β h1γ, aglaK2_gt_one α β h1γ]
    rw [alphaUpperBound_gt_one β h1γ] at hα1
    exact lem_para_case2 h1γ hγ2 hβ0 hβ1 hα0 hα1

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (α β γ : ℝ) (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M))

private theorem agla_t_succ_sub_c_expand (n : ℕ)
    (hinit : n = 0 → c₀ = t₀) :
    aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaC T s α β γ c₀ t₀ d₀ n =
      (1 : ℂ) • (aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n) +
        ((-α : ℝ) : ℂ) • (aglaT T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n - 1)) := by
  cases n with
  | zero =>
    simp [hinit rfl]
  | succ k =>
    rw [aglaC_succ, Nat.add_sub_cancel]
    simp only [Complex.ofReal_neg, neg_smul, one_smul]
    abel

private theorem agla_c_succ_sub_d_expand (n : ℕ)
    (hinit : n = 0 → d₀ = t₀) :
    aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaD T s α β γ c₀ t₀ d₀ n =
      ((1 + α : ℝ) : ℂ) • (aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n) +
        ((-β : ℝ) : ℂ) • (aglaT T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n - 1)) := by
  cases n with
  | zero =>
    simp [hinit rfl, Complex.ofReal_add, add_smul]
    abel
  | succ k =>
    rw [aglaC_succ, aglaD_succ, Nat.add_sub_cancel]
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg, add_smul, one_smul,
      neg_smul]
    abel

private theorem norm_sq_agla_c_sub_t_succ_ge (hα : 0 ≤ α) (n : ℕ) (hinit : n = 0 → c₀ = t₀) :
    (1 - α) * (aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 -
        α * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2) ≤
      ‖aglaC T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 := by
  rw [norm_sub_rev, agla_t_succ_sub_c_expand T s α β γ c₀ t₀ d₀ n hinit]
  have hpar :=
    generalized_parallelogram_complex
      (aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n)
      (aglaT T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n - 1))
      1 (-α)
  simp only [Complex.ofReal_one] at hpar
  rw [hpar, ← aglaDelta_succ, ← aglaDelta_def]
  have hnonneg :
      0 ≤ α * ‖(aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n) -
          (aglaT T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n - 1))‖ ^ 2 :=
    mul_nonneg hα (sq_nonneg _)
  linarith

private theorem norm_sq_agla_c_succ_sub_d_ge (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ)
    (hinit : n = 0 → d₀ = t₀) :
    (1 + α - β) * ((1 + α) * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 -
        β * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2) ≤
      ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaD T s α β γ c₀ t₀ d₀ n‖ ^ 2 := by
  rw [agla_c_succ_sub_d_expand T s α β γ c₀ t₀ d₀ n hinit]
  have hpar :=
    generalized_parallelogram_complex
      (aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n)
      (aglaT T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n - 1))
      (1 + α) (-β)
  rw [hpar, ← aglaDelta_succ, ← aglaDelta_def]
  have hnonneg :
      0 ≤ (1 + α) * β * ‖(aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n) -
          (aglaT T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n - 1))‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hβ) (sq_nonneg _)
  linarith

private theorem norm_sq_agla_c_succ_sub_d_le (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ)
    (hinit : n = 0 → d₀ = t₀) :
    ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaD T s α β γ c₀ t₀ d₀ n‖ ^ 2 ≤
      (1 + α + β) * ((1 + α) * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 +
        β * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2) := by
  rw [agla_c_succ_sub_d_expand T s α β γ c₀ t₀ d₀ n hinit]
  have hneg :
      ((-β : ℝ) : ℂ) • (aglaT T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n - 1)) =
        (β : ℂ) • (-(aglaT T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n - 1))) := by
    rw [Complex.ofReal_neg, neg_smul, smul_neg]
  rw [hneg]
  have hpar :=
    generalized_parallelogram_complex
      (aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n)
      (-(aglaT T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n - 1)))
      (1 + α) β
  rw [hpar, norm_neg, ← aglaDelta_succ, ← aglaDelta_def]
  have hnonneg :
      0 ≤ (1 + α) * β * ‖(aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n) -
          (-(aglaT T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ (n - 1)))‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hβ) (sq_nonneg _)
  linarith

private theorem descent_case1_core {α β γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : γ ≠ 1 → 0 ≤ β) {d1 d0 D1 D0 cd ct : ℝ}
    (hpr5 : d1 - (α ^ 2 / γ) * D1 - ((γ - 1) / γ) * cd ≤
      d0 - (1 / γ) * ct - ((γ - 1) / γ) * (α - β) ^ 2 * D0)
    (hct : (1 - α) * (D1 - α * D0) ≤ ct)
    (hcd : 0 ≤ β → (1 + α - β) * ((1 + α) * D1 - β * D0) ≤ cd) :
    d1 + k1Case1 α β γ * D1 ≤ d0 + k2Case1 α β γ * D0 := by
  have hγ_ne : γ ≠ 0 := hγ0.ne'
  have h1γ_inv : 0 < 1 / γ := one_div_pos.2 hγ0
  have hct_term : (1 / γ) * ((1 - α) * (D1 - α * D0)) ≤ (1 / γ) * ct :=
    mul_le_mul_of_nonneg_left hct h1γ_inv.le
  by_cases hγ_eq : γ = 1
  · subst hγ_eq
    rw [k1Case1_def, k2Case1_def]
    simp only [sub_self, zero_mul, zero_add, div_one, one_mul] at hpr5 ⊢
    linarith
  · have hβ0 : 0 ≤ β := hβ hγ_eq
    have h1γ : 0 ≤ (1 - γ) / γ := div_nonneg (sub_nonneg.2 hγ1) hγ0.le
    have hcd_term :
        ((1 - γ) / γ) * ((1 + α - β) * ((1 + α) * D1 - β * D0)) ≤ ((1 - γ) / γ) * cd :=
      mul_le_mul_of_nonneg_left (hcd hβ0) h1γ
    have hid1 :
        k1Case1 α β γ =
          -(α ^ 2 / γ) + ((1 - γ) / γ) * ((1 + α - β) * (1 + α)) + (1 / γ) * (1 - α) := by
      rw [k1Case1_def]
      field_simp
      ring
    have hid2 :
        k2Case1 α β γ =
          ((1 - γ) / γ) * ((1 + α - β) * β) + (1 / γ) * ((1 - α) * α) +
            ((1 - γ) / γ) * (α - β) ^ 2 := by
      rw [k2Case1_def]
      field_simp
      ring
    rw [show (γ - 1) / γ = -((1 - γ) / γ) by ring] at hpr5
    rw [hid1, hid2]
    linarith

private theorem descent_case2_core {α β γ : ℝ} (hγ1 : 1 < γ)
    {d1 d0 D1 D0 cd ct : ℝ}
    (hpr5 : d1 - (α ^ 2 / γ) * D1 - ((γ - 1) / γ) * cd ≤
      d0 - (1 / γ) * ct - ((γ - 1) / γ) * (α - β) ^ 2 * D0)
    (hct : (1 - α) * (D1 - α * D0) ≤ ct)
    (hcd : cd ≤ (1 + α + β) * ((1 + α) * D1 + β * D0)) :
    d1 + k1Case2 α β γ * D1 ≤ d0 + k2Case2 α β γ * D0 := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have hγ_ne : γ ≠ 0 := hγ0.ne'
  have h1γ_inv : 0 < 1 / γ := one_div_pos.2 hγ0
  have hγ_sub : 0 ≤ (γ - 1) / γ := div_nonneg (sub_nonneg.2 hγ1.le) hγ0.le
  have hct_term : (1 / γ) * ((1 - α) * (D1 - α * D0)) ≤ (1 / γ) * ct :=
    mul_le_mul_of_nonneg_left hct h1γ_inv.le
  have hcd_term :
      ((γ - 1) / γ) * cd ≤ ((γ - 1) / γ) * ((1 + α + β) * ((1 + α) * D1 + β * D0)) :=
    mul_le_mul_of_nonneg_left hcd hγ_sub
  have hid1 :
      k1Case2 α β γ =
        -(α ^ 2 / γ) - ((γ - 1) / γ) * ((1 + α + β) * (1 + α)) + (1 / γ) * (1 - α) := by
    rw [k1Case2_def]
    field_simp
    ring
  have hid2 :
      k2Case2 α β γ =
        ((γ - 1) / γ) * ((1 + α + β) * β) + (1 / γ) * ((1 - α) * α) -
          ((γ - 1) / γ) * (α - β) ^ 2 := by
    rw [k2Case2_def]
    field_simp
    ring
  rw [hid1, hid2]
  linarith

/-- Explicit Case 1 (`0 < γ ≤ 1`) descent inequality for `n ≥ 1` (relating `n + 1` and `n`). -/
theorem agla_descent_step_case1 (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hα : 0 ≤ α)
    (hβ : γ ≠ 1 → 0 ≤ β) (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T)
    (hd₀ : d₀ ∈ coeffSubspace T) {n : ℕ} (hn : 1 ≤ n) :
    Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 +
        k1Case1 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
        k2Case1 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine descent_case1_core hγ0 hγ1 hβ
    (agla_pr5 T s α β γ c₀ t₀ d₀ hs ht₀ hd₀ hγ0.ne' m)
    (norm_sq_agla_c_sub_t_succ_ge T s α β γ c₀ t₀ d₀ hα (m + 1) fun h ↦ by omega)
    (fun hβ0 ↦ norm_sq_agla_c_succ_sub_d_ge T s α β γ c₀ t₀ d₀ hα hβ0 (m + 1) fun h ↦ by omega)

/-- Explicit Case 1 (`0 < γ ≤ 1`) descent inequality for all `n` when `c₀ = t₀`, `d₀ = t₀`, and
`c₀ ∈ coeffSubspace T`. -/
theorem agla_descent_step_case1_of_eq (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hα : 0 ≤ α)
    (hβ : γ ≠ 1 → 0 ≤ β) (hs : ∀ i, 0 ≤ s i) (hc₀t₀ : c₀ = t₀) (hd₀t₀ : d₀ = t₀)
    (hc₀ : c₀ ∈ coeffSubspace T) (n : ℕ) :
    Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 +
        k1Case1 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
        k2Case1 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 := by
  have ht₀ : t₀ ∈ coeffSubspace T := hc₀t₀ ▸ hc₀
  have hd₀ : d₀ ∈ coeffSubspace T := hd₀t₀ ▸ ht₀
  cases n with
  | zero =>
    exact descent_case1_core hγ0 hγ1 hβ
      (agla_pr5_zero T s α β γ c₀ t₀ d₀ hs hc₀t₀ hd₀t₀ ht₀ hγ0.ne')
      (norm_sq_agla_c_sub_t_succ_ge T s α β γ c₀ t₀ d₀ hα 0 fun _ ↦ hc₀t₀)
      (fun hβ0 ↦ norm_sq_agla_c_succ_sub_d_ge T s α β γ c₀ t₀ d₀ hα hβ0 0 fun _ ↦ hd₀t₀)
  | succ m =>
    exact agla_descent_step_case1 T s α β γ c₀ t₀ d₀ hγ0 hγ1 hα hβ hs ht₀ hd₀
      (Nat.succ_le_succ (Nat.zero_le m))

/-- Explicit Case 2 (`1 < γ`) descent inequality for `n ≥ 1` (relating `n + 1` and `n`). -/
theorem agla_descent_step_case2 (hγ1 : 1 < γ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) {n : ℕ} (hn : 1 ≤ n) :
    Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 +
        k1Case2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
        k2Case2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hγ_ne : γ ≠ 0 := (zero_lt_one.trans hγ1).ne'
  refine descent_case2_core hγ1
    (agla_pr5 T s α β γ c₀ t₀ d₀ hs ht₀ hd₀ hγ_ne m)
    (norm_sq_agla_c_sub_t_succ_ge T s α β γ c₀ t₀ d₀ hα (m + 1) fun h ↦ by omega)
    (norm_sq_agla_c_succ_sub_d_le T s α β γ c₀ t₀ d₀ hα hβ (m + 1) fun h ↦ by omega)

/-- Explicit Case 2 (`1 < γ`) descent inequality for all `n` when `c₀ = t₀`, `d₀ = t₀`, and
`c₀ ∈ coeffSubspace T`. -/
theorem agla_descent_step_case2_of_eq (hγ1 : 1 < γ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : ∀ i, 0 ≤ s i) (hc₀t₀ : c₀ = t₀) (hd₀t₀ : d₀ = t₀)
    (hc₀ : c₀ ∈ coeffSubspace T) (n : ℕ) :
    Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 +
        k1Case2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
        k2Case2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 := by
  have ht₀ : t₀ ∈ coeffSubspace T := hc₀t₀ ▸ hc₀
  have hd₀ : d₀ ∈ coeffSubspace T := hd₀t₀ ▸ ht₀
  have hγ_ne : γ ≠ 0 := (zero_lt_one.trans hγ1).ne'
  cases n with
  | zero =>
    exact descent_case2_core hγ1
      (agla_pr5_zero T s α β γ c₀ t₀ d₀ hs hc₀t₀ hd₀t₀ ht₀ hγ_ne)
      (norm_sq_agla_c_sub_t_succ_ge T s α β γ c₀ t₀ d₀ hα 0 fun _ ↦ hc₀t₀)
      (norm_sq_agla_c_succ_sub_d_le T s α β γ c₀ t₀ d₀ hα hβ 0 fun _ ↦ hd₀t₀)
  | succ m =>
    exact agla_descent_step_case2 T s α β γ c₀ t₀ d₀ hγ1 hα hβ hs ht₀ hd₀
      (Nat.succ_le_succ (Nat.zero_le m))

/-- Explicit descent inequality with `aglaK1` and `aglaK2` for all `n ≥ 1`. -/
theorem agla_descent_step_explicit (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    {n : ℕ} (hn : 1 ≤ n) :
    Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 +
        aglaK1 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
        aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 := by
  have hγ0 : 0 < γ := hβγ.1
  have hα0 : 0 ≤ α := hα.1
  by_cases hγ1 : γ ≤ 1
  · rw [aglaK1_le_one α β hγ1, aglaK2_le_one α β hγ1]
    exact agla_descent_step_case1 T s α β γ c₀ t₀ d₀ hγ0 hγ1 hα0
      (fun hne ↦ betaGammaCond_nonneg_beta hβγ hne) hs ht₀ hd₀ hn
  · have h1γ : 1 < γ := lt_of_not_ge hγ1
    rw [aglaK1_gt_one α β h1γ, aglaK2_gt_one α β h1γ]
    exact agla_descent_step_case2 T s α β γ c₀ t₀ d₀ h1γ hα0
      (betaGammaCond_nonneg_beta hβγ h1γ.ne') hs ht₀ hd₀ hn

/-- Explicit descent inequality with `aglaK1` and `aglaK2` for all `n` when `c₀ = t₀`, `d₀ = t₀`,
and `c₀ ∈ coeffSubspace T`. -/
theorem agla_descent_step_explicit_of_eq (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (hc₀t₀ : c₀ = t₀) (hd₀t₀ : d₀ = t₀)
    (hc₀ : c₀ ∈ coeffSubspace T) (n : ℕ) :
    Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 +
        aglaK1 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
        aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 := by
  have hγ0 : 0 < γ := hβγ.1
  have hα0 : 0 ≤ α := hα.1
  by_cases hγ1 : γ ≤ 1
  · rw [aglaK1_le_one α β hγ1, aglaK2_le_one α β hγ1]
    exact agla_descent_step_case1_of_eq T s α β γ c₀ t₀ d₀ hγ0 hγ1 hα0
      (fun hne ↦ betaGammaCond_nonneg_beta hβγ hne) hs hc₀t₀ hd₀t₀ hc₀ n
  · have h1γ : 1 < γ := lt_of_not_ge hγ1
    rw [aglaK1_gt_one α β h1γ, aglaK2_gt_one α β h1γ]
    exact agla_descent_step_case2_of_eq T s α β γ c₀ t₀ d₀ h1γ hα0
      (betaGammaCond_nonneg_beta hβγ h1γ.ne') hs hc₀t₀ hd₀t₀ hc₀ n

/-- Existential energy descent inequality for all `n ≥ 1` (relating `n + 1` and `n`). -/
theorem agla_thmMain_descent (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    ∃ K₁ K₂ : ℝ, K₁ > K₂ ∧ K₂ > 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 +
            K₁ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 ≤
          Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
            K₂ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 := by
  obtain ⟨K₁, K₂, h12, h20, hle, hgt⟩ := lem_para_exists_of_cond hβγ hα
  refine ⟨K₁, K₂, h12, h20, fun n hn ↦ ?_⟩
  have hstep := agla_descent_step_explicit T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hn
  have hK1 : K₁ = aglaK1 α β γ := by
    by_cases hγ1 : γ ≤ 1
    · rw [aglaK1_le_one α β hγ1]
      exact (hle hγ1).1
    · have h1γ : 1 < γ := lt_of_not_ge hγ1
      rw [aglaK1_gt_one α β h1γ]
      exact (hgt h1γ).1
  have hK2 : aglaK2 α β γ ≤ K₂ := by
    by_cases hγ1 : γ ≤ 1
    · rw [aglaK2_le_one α β hγ1]
      exact (hle hγ1).2
    · have h1γ : 1 < γ := lt_of_not_ge hγ1
      rw [aglaK2_gt_one α β h1γ]
      exact (hgt h1γ).2
  have hmul : aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 ≤
      K₂ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 :=
    mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)
  rw [hK1]
  linarith

/-- Existential energy descent inequality for all `n` when `c₀ = t₀`, `d₀ = t₀`, and
`c₀ ∈ coeffSubspace T`. -/
theorem agla_thmMain_descent_of_eq (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (hc₀t₀ : c₀ = t₀) (hd₀t₀ : d₀ = t₀)
    (hc₀ : c₀ ∈ coeffSubspace T) :
    ∃ K₁ K₂ : ℝ, K₁ > K₂ ∧ K₂ > 0 ∧
      ∀ n : ℕ,
        Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 +
            K₁ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 ≤
          Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
            K₂ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 := by
  obtain ⟨K₁, K₂, h12, h20, hle, hgt⟩ := lem_para_exists_of_cond hβγ hα
  refine ⟨K₁, K₂, h12, h20, fun n ↦ ?_⟩
  have hstep := agla_descent_step_explicit_of_eq T s α β γ c₀ t₀ d₀ hβγ hα hs hc₀t₀ hd₀t₀ hc₀ n
  have hK1 : K₁ = aglaK1 α β γ := by
    by_cases hγ1 : γ ≤ 1
    · rw [aglaK1_le_one α β hγ1]
      exact (hle hγ1).1
    · have h1γ : 1 < γ := lt_of_not_ge hγ1
      rw [aglaK1_gt_one α β h1γ]
      exact (hgt h1γ).1
  have hK2 : aglaK2 α β γ ≤ K₂ := by
    by_cases hγ1 : γ ≤ 1
    · rw [aglaK2_le_one α β hγ1]
      exact (hle hγ1).2
    · have h1γ : 1 < γ := lt_of_not_ge hγ1
      rw [aglaK2_gt_one α β h1γ]
      exact (hgt h1γ).2
  have hmul : aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 ≤
      K₂ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 :=
    mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)
  rw [hK1]
  linarith

/-- Under `BetaGammaCond β γ` and `AlphaPosCond α β γ`, `aglaK1 α β γ > aglaK2 α β γ > 0` and
the explicit descent inequality holds for all `n ≥ 1`. -/
theorem agla_thmMain_descent_pos (hβγ : BetaGammaCond β γ) (hα : AlphaPosCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    aglaK1 α β γ > aglaK2 α β γ ∧ aglaK2 α β γ > 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 +
            aglaK1 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 ≤
          Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
            aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2 := by
  obtain ⟨h12, h20⟩ := aglaK1_gt_aglaK2_of_alphaPosCond hβγ hα
  exact ⟨h12, h20, fun n hn ↦
    agla_descent_step_explicit T s α β γ c₀ t₀ d₀ hβγ hα.alphaCond hs ht₀ hd₀ hn⟩

end DescentStep

/-! ### Asymptotics, boundedness, and cluster points (`thm:Main`) -/

section AsymptoticsAndClusterPoints

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (α β γ : ℝ) (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M))

/-- Monotonicity of the shifted AGLA energy `n ↦ d_{C₂}(c_{n+1})² + aglaK2 * Δ_{t_{n+1}}²`. -/
theorem antitone_agla_energy (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    Antitone (fun n : ℕ ↦
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 +
        aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hstep := agla_descent_step_explicit T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀
    (Nat.succ_le_succ (Nat.zero_le n))
  have h12 := (aglaK1_gt_aglaK2_of_alphaCond hβγ hα).1
  have hmul :
      aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 2) ^ 2 ≤
        aglaK1 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 2) ^ 2 :=
    mul_le_mul_of_nonneg_right h12.le (sq_nonneg _)
  linarith

/-- Under `c₀ = t₀`, `d₀ = t₀`, and `c₀ ∈ coeffSubspace T`, the unshifted AGLA energy
`n ↦ d_{C₂}(c_n)² + aglaK2 * Δ_{t_n}²` is antitone on all of `ℕ`. -/
theorem antitone_agla_energy_of_eq (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (hc₀t₀ : c₀ = t₀) (hd₀t₀ : d₀ = t₀)
    (hc₀ : c₀ ∈ coeffSubspace T) :
    Antitone (fun n : ℕ ↦
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 +
        aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hstep :=
    agla_descent_step_explicit_of_eq T s α β γ c₀ t₀ d₀ hβγ hα hs hc₀t₀ hd₀t₀ hc₀ n
  have h12 := (aglaK1_gt_aglaK2_of_alphaCond hβγ hα).1
  have hmul :
      aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 ≤
        aglaK1 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right h12.le (sq_nonneg _)
  linarith

/-- Square summability of the AGLA step differences `Δ_{t_n}²`. -/
theorem summable_aglaDelta_sq (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    Summable (fun n : ℕ ↦ aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2) := by
  obtain ⟨h12, hk2⟩ := aglaK1_gt_aglaK2_of_alphaCond hβγ hα
  have hdiff_pos : 0 < aglaK1 α β γ - aglaK2 α β γ := sub_pos.2 h12
  let E : ℕ → ℝ := fun k ↦
    Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (k + 1)) (magSet s) ^ 2 +
      aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (k + 1) ^ 2
  have hE_nonneg : ∀ k, 0 ≤ E k := fun k ↦
    add_nonneg (sq_nonneg _) (mul_nonneg hk2 (sq_nonneg _))
  have hstep : ∀ k : ℕ,
      (aglaK1 α β γ - aglaK2 α β γ) * aglaDelta T s α β γ c₀ t₀ d₀ (k + 2) ^ 2 ≤
        E k - E (k + 1) := by
    intro k
    have hd := agla_descent_step_explicit T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀
      (n := k + 1) (Nat.le_add_left 1 k)
    change (aglaK1 α β γ - aglaK2 α β γ) * aglaDelta T s α β γ c₀ t₀ d₀ (k + 1 + 1) ^ 2 ≤
      (Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (k + 1)) (magSet s) ^ 2 +
        aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (k + 1) ^ 2) -
      (Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (k + 1 + 1)) (magSet s) ^ 2 +
        aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (k + 1 + 1) ^ 2)
    linarith only [hd]
  have hsum_shift : Summable (fun k : ℕ ↦ aglaDelta T s α β γ c₀ t₀ d₀ (k + 2) ^ 2) := by
    refine summable_of_sum_range_le (c := E 0 / (aglaK1 α β γ - aglaK2 α β γ))
      (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    have hmul :
        (aglaK1 α β γ - aglaK2 α β γ) *
            ∑ k ∈ Finset.range N, aglaDelta T s α β γ c₀ t₀ d₀ (k + 2) ^ 2 ≤
          E 0 := by
      calc
        (aglaK1 α β γ - aglaK2 α β γ) *
            ∑ k ∈ Finset.range N, aglaDelta T s α β γ c₀ t₀ d₀ (k + 2) ^ 2
          = ∑ k ∈ Finset.range N,
              (aglaK1 α β γ - aglaK2 α β γ) * aglaDelta T s α β γ c₀ t₀ d₀ (k + 2) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ Finset.range N, (E k - E (k + 1)) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
        _ = E 0 - E N := Finset.sum_range_sub' E N
        _ ≤ E 0 := sub_le_self _ (hE_nonneg N)
    exact (le_div_iff₀' hdiff_pos).2 hmul
  exact (summable_nat_add_iff 2).1 hsum_shift

/-- The AGLA step differences `Δ_{t_n}` converge to `0`. -/
theorem tendsto_aglaDelta_zero (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    Tendsto (aglaDelta T s α β γ c₀ t₀ d₀) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2) atTop (𝓝 0) :=
    (summable_aglaDelta_sq T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀).tendsto_atTop_zero
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (aglaDelta T s α β γ c₀ t₀ d₀ n ^ 2)) atTop (𝓝 0) :=
    (Real.sqrt_zero ▸ Real.continuous_sqrt.tendsto 0).comp hsq
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (aglaDelta_nonneg T s α β γ c₀ t₀ d₀ n)

/-- The squared distance `d_{C₂}(c_n)²` converges to a nonnegative limit `L`. -/
theorem exists_tendsto_infDist_sq_aglaC (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n : ℕ ↦ Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2)
        atTop (𝓝 L) := by
  have hk2 : 0 ≤ aglaK2 α β γ := (aglaK1_gt_aglaK2_of_alphaCond hβγ hα).2
  let E : ℕ → ℝ := fun k ↦
    Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (k + 1)) (magSet s) ^ 2 +
      aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (k + 1) ^ 2
  have hanti : Antitone E := antitone_agla_energy T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀
  have hE_nonneg : ∀ k, 0 ≤ E k := fun k ↦
    add_nonneg (sq_nonneg _) (mul_nonneg hk2 (sq_nonneg _))
  have hbdd : BddBelow (Set.range E) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hE_nonneg k⟩
  have hE_tend : Tendsto E atTop (𝓝 (⨅ k, E k)) := tendsto_atTop_ciInf hanti hbdd
  have hL_nonneg : 0 ≤ ⨅ k, E k := le_ciInf hE_nonneg
  have hdelta_sq : Tendsto (fun k : ℕ ↦ aglaDelta T s α β γ c₀ t₀ d₀ (k + 1) ^ 2) atTop (𝓝 0) :=
    ((summable_aglaDelta_sq T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀).tendsto_atTop_zero).comp
      (tendsto_add_atTop_nat 1)
  have hterm :
      Tendsto (fun k : ℕ ↦ aglaK2 α β γ * aglaDelta T s α β γ c₀ t₀ d₀ (k + 1) ^ 2)
        atTop (𝓝 0) := by
    simpa only [mul_zero] using hdelta_sq.const_mul (aglaK2 α β γ)
  have hshift :
      Tendsto (fun k : ℕ ↦ Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (k + 1)) (magSet s) ^ 2)
        atTop (𝓝 (⨅ k, E k)) := by
    have hsub := hE_tend.sub hterm
    simpa only [E, add_sub_cancel_right, sub_zero] using hsub
  exact ⟨⨅ k, E k, hL_nonneg, (tendsto_add_atTop_iff_nat 1).1 hshift⟩

/-- The distance `d_{C₂}(c_n)` converges to a nonnegative limit. -/
theorem exists_tendsto_infDist_aglaC (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    ∃ d : ℝ, 0 ≤ d ∧
      Tendsto (fun n : ℕ ↦ Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s))
        atTop (𝓝 d) := by
  obtain ⟨L, -, hL⟩ := exists_tendsto_infDist_sq_aglaC T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀
  refine ⟨Real.sqrt L, Real.sqrt_nonneg L, ?_⟩
  have hsqrt := (Real.continuous_sqrt.tendsto L).comp hL
  refine hsqrt.congr fun n ↦ ?_
  exact Real.sqrt_sq Metric.infDist_nonneg

/-- Joint convergence of `d_{C₂}(c_n)² → L` and `d_{C₂}(c_n) → √L` for a nonnegative limit `L`. -/
theorem exists_tendsto_infDist_sq_and_sqrt_aglaC (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n : ℕ ↦ Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2)
        atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ ↦ Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s))
        atTop (𝓝 (Real.sqrt L)) := by
  obtain ⟨L, hL0, hL⟩ := exists_tendsto_infDist_sq_aglaC T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀
  refine ⟨L, hL0, hL, ?_⟩
  exact ((Real.continuous_sqrt.tendsto L).comp hL).congr fun n ↦ Real.sqrt_sq Metric.infDist_nonneg

/-- The norm `‖c_n - t_n‖` converges to `0`. -/
theorem tendsto_norm_aglaC_sub_aglaT_zero (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    Tendsto (fun n : ℕ ↦ ‖aglaC T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ n‖)
      atTop (𝓝 0) := by
  have hdelta := tendsto_aglaDelta_zero T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀
  have hshift :
      Tendsto (fun n : ℕ ↦ ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ (n + 1)‖)
        atTop (𝓝 0) := by
    have hmul :
        Tendsto (fun n : ℕ ↦ |α| * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1)) atTop (𝓝 0) := by
      simpa [mul_zero] using (hdelta.comp (tendsto_add_atTop_nat 1)).const_mul |α|
    refine hmul.congr fun n ↦ (norm_aglaC_sub_aglaT_succ T s α β γ c₀ t₀ d₀ n).symm
  exact (tendsto_add_atTop_iff_nat 1).1 hshift

/-- The difference `c_n - t_n` converges to `0`. -/
theorem tendsto_aglaC_sub_aglaT_zero (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    Tendsto (fun n : ℕ ↦ aglaC T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ n)
      atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2
    (tendsto_norm_aglaC_sub_aglaT_zero T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀)

/-- The norm `‖c_n - d_n‖` converges to `0`. -/
theorem tendsto_norm_aglaC_sub_aglaD_zero (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    Tendsto (fun n : ℕ ↦ ‖aglaC T s α β γ c₀ t₀ d₀ n - aglaD T s α β γ c₀ t₀ d₀ n‖)
      atTop (𝓝 0) := by
  have hdelta := tendsto_aglaDelta_zero T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀
  have hshift :
      Tendsto (fun n : ℕ ↦ ‖aglaC T s α β γ c₀ t₀ d₀ (n + 1) - aglaD T s α β γ c₀ t₀ d₀ (n + 1)‖)
        atTop (𝓝 0) := by
    have hmul :
        Tendsto (fun n : ℕ ↦ |α - β| * aglaDelta T s α β γ c₀ t₀ d₀ (n + 1)) atTop (𝓝 0) := by
      simpa [mul_zero] using (hdelta.comp (tendsto_add_atTop_nat 1)).const_mul |α - β|
    refine hmul.congr fun n ↦ (norm_aglaC_sub_aglaD_succ T s α β γ c₀ t₀ d₀ n).symm
  exact (tendsto_add_atTop_iff_nat 1).1 hshift

/-- The difference `c_n - d_n` converges to `0`. -/
theorem tendsto_aglaC_sub_aglaD_zero (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    Tendsto (fun n : ℕ ↦ aglaC T s α β γ c₀ t₀ d₀ n - aglaD T s α β γ c₀ t₀ d₀ n)
      atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2
    (tendsto_norm_aglaC_sub_aglaD_zero T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀)

/-- Asymptotic fixed-point residual convergence: `P_{C₁}(P_{C₂}(c_n)) - c_n → 0` as `n → ∞`. -/
theorem tendsto_projC1_projC2_sub_aglaC_zero (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    Tendsto (fun n : ℕ ↦
        projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)) - aglaC T s α β γ c₀ t₀ d₀ n)
      atTop (𝓝 0) := by
  have hγ : γ ≠ 0 := hβγ.1.ne'
  have hdt :
      Tendsto (fun n : ℕ ↦ aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n)
        atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hdelta := tendsto_aglaDelta_zero T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀
    exact (hdelta.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
  have htc :
      Tendsto (fun n : ℕ ↦ aglaT T s α β γ c₀ t₀ d₀ n - aglaC T s α β γ c₀ t₀ d₀ n)
        atTop (𝓝 0) := by
    have h := (tendsto_aglaC_sub_aglaT_zero T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀).neg
    simpa only [neg_sub, neg_zero] using h
  have hdc :
      Tendsto (fun n : ℕ ↦ aglaD T s α β γ c₀ t₀ d₀ n - aglaC T s α β γ c₀ t₀ d₀ n)
        atTop (𝓝 0) := by
    have h := (tendsto_aglaC_sub_aglaD_zero T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀).neg
    simpa only [neg_sub, neg_zero] using h
  have hcomb :=
    ((hdt.const_smul ((1 / γ : ℝ) : ℂ)).add (htc.const_smul ((1 / γ : ℝ) : ℂ))).add
      (hdc.const_smul (((γ - 1) / γ : ℝ) : ℂ))
  simp only [smul_zero, add_zero] at hcomb
  refine hcomb.congr fun n ↦ ?_
  rw [← agla_projC1_identity T s α β γ c₀ t₀ d₀ hγ n]
  have hc_coeff : 1 / γ + (γ - 1) / γ = 1 := by
    field_simp
    ring
  have hc_smul :
      ((1 / γ + (γ - 1) / γ : ℝ) : ℂ) • aglaC T s α β γ c₀ t₀ d₀ n =
        aglaC T s α β γ c₀ t₀ d₀ n := by
    rw [hc_coeff, Complex.ofReal_one, one_smul]
  calc
    ((1 / γ : ℝ) : ℂ) • (aglaT T s α β γ c₀ t₀ d₀ (n + 1) - aglaT T s α β γ c₀ t₀ d₀ n) +
        ((1 / γ : ℝ) : ℂ) • (aglaT T s α β γ c₀ t₀ d₀ n - aglaC T s α β γ c₀ t₀ d₀ n) +
        (((γ - 1) / γ : ℝ) : ℂ) • (aglaD T s α β γ c₀ t₀ d₀ n - aglaC T s α β γ c₀ t₀ d₀ n)
      = ((1 / γ : ℝ) : ℂ) • aglaT T s α β γ c₀ t₀ d₀ (n + 1) +
          (((γ - 1) / γ : ℝ) : ℂ) • aglaD T s α β γ c₀ t₀ d₀ n -
          ((1 / γ + (γ - 1) / γ : ℝ) : ℂ) • aglaC T s α β γ c₀ t₀ d₀ n := by
        rw [Complex.ofReal_add, add_smul, smul_sub, smul_sub, smul_sub]
        abel
    _ = ((1 / γ : ℝ) : ℂ) • aglaT T s α β γ c₀ t₀ d₀ (n + 1) +
          (((γ - 1) / γ : ℝ) : ℂ) • aglaD T s α β γ c₀ t₀ d₀ n - aglaC T s α β γ c₀ t₀ d₀ n := by
        rw [hc_smul]

/-- The AGLA iterate sequence `(c_n)` is bounded. -/
theorem isBounded_range_aglaC (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    IsBounded (Set.range (aglaC T s α β γ c₀ t₀ d₀)) := by
  obtain ⟨d, -, hd⟩ := exists_tendsto_infDist_aglaC T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_range_of_tendsto _ hd).exists_norm_le
  obtain ⟨R₂, hR₂⟩ := (isCompact_magSet s).isBounded.exists_norm_le
  refine Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨R₁ + R₂, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖aglaC T s α β γ c₀ t₀ d₀ n - projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)‖ ≤ R₁ := by
    rw [← infDist_magSet_eq_norm_sub_projC2 hs]
    simpa only [Real.norm_of_nonneg Metric.infDist_nonneg] using hR₁ _ ⟨n, rfl⟩
  have h2 : ‖projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)‖ ≤ R₂ := hR₂ _ (projC2_mem hs _)
  calc
    ‖aglaC T s α β γ c₀ t₀ d₀ n‖
      = ‖(aglaC T s α β γ c₀ t₀ d₀ n - projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)) +
          projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)‖ := by rw [sub_add_cancel]
    _ ≤ ‖aglaC T s α β γ c₀ t₀ d₀ n - projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)‖ +
          ‖projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)‖ := norm_add_le _ _
    _ ≤ R₁ + R₂ := add_le_add h1 h2

/-- The AGLA projected sequence `(t_n)` is bounded. -/
theorem isBounded_range_aglaT (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    IsBounded (Set.range (aglaT T s α β γ c₀ t₀ d₀)) := by
  obtain ⟨Rc, hRc⟩ :=
    (isBounded_range_aglaC T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀).exists_norm_le
  obtain ⟨Rd, hRd⟩ :=
    (Metric.isBounded_range_of_tendsto _
      (tendsto_aglaC_sub_aglaT_zero T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀)).exists_norm_le
  refine Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨Rc + Rd, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖aglaT T s α β γ c₀ t₀ d₀ n‖
      = ‖aglaC T s α β γ c₀ t₀ d₀ n -
          (aglaC T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ n)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖aglaC T s α β γ c₀ t₀ d₀ n‖ +
          ‖aglaC T s α β γ c₀ t₀ d₀ n - aglaT T s α β γ c₀ t₀ d₀ n‖ := norm_sub_le _ _
    _ ≤ Rc + Rd := add_le_add (hRc _ ⟨n, rfl⟩) (hRd _ ⟨n, rfl⟩)

/-- Existence of a convergent subsequence (hence a cluster point) of the AGLA iterates `(c_n)`. -/
theorem exists_clusterPt_aglaC (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    ∃ cstar : EuclideanSpace ℂ (Fin M), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ Tendsto (fun k ↦ aglaC T s α β γ c₀ t₀ d₀ (σ k)) atTop (𝓝 cstar) := by
  obtain ⟨cstar, -, σ, hσ, hlim⟩ :=
    tendsto_subseq_of_bounded
      (isBounded_range_aglaC T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀) Set.mem_range_self
  exact ⟨cstar, σ, hσ, hlim⟩

/-- Existence of a cluster point of the AGLA coefficient sequence `(c_n)`. -/
theorem exists_mapClusterPt_aglaC (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) :
    ∃ cstar : EuclideanSpace ℂ (Fin M), MapClusterPt cstar atTop (aglaC T s α β γ c₀ t₀ d₀) := by
  obtain ⟨cstar, σ, hσ, hlim⟩ :=
    exists_clusterPt_aglaC T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀
  exact ⟨cstar, ClusterPt.mono hlim.mapClusterPt (Filter.map_mono hσ.tendsto_atTop)⟩

/-- Every limit of a convergent subsequence of `(aglaC ...)` lies in `coeffSubspace T`. -/
theorem agla_clusterPt_mem_coeffSubspace_of_subseq (ht₀ : t₀ ∈ coeffSubspace T)
    (hd₀ : d₀ ∈ coeffSubspace T) {cstar : EuclideanSpace ℂ (Fin M)} {σ : ℕ → ℕ}
    (hσ : StrictMono σ)
    (hlim : Tendsto (fun k ↦ aglaC T s α β γ c₀ t₀ d₀ (σ k)) atTop (𝓝 cstar)) :
    cstar ∈ coeffSubspace T := by
  refine (isClosed_coeffSubspace T).mem_of_tendsto hlim ?_
  refine Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
  have hpos : 1 ≤ σ k := hk.trans (hσ.id_le k)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
  rw [hm]
  exact aglaC_mem_coeffSubspace_succ T s α β γ ht₀ hd₀ m

/-- Every cluster point of `(aglaC ...)` lies in `coeffSubspace T`. -/
theorem agla_clusterPt_mem_coeffSubspace (ht₀ : t₀ ∈ coeffSubspace T)
    (hd₀ : d₀ ∈ coeffSubspace T) {cstar : EuclideanSpace ℂ (Fin M)}
    (hc : MapClusterPt cstar atTop (aglaC T s α β γ c₀ t₀ d₀)) :
    cstar ∈ coeffSubspace T := by
  obtain ⟨σ, hσ, hlim⟩ := hc.tendsto_subseq
  exact agla_clusterPt_mem_coeffSubspace_of_subseq T s α β γ c₀ t₀ d₀ ht₀ hd₀ hσ hlim

/-- Subsequential cluster-point optimality: every limit `c*` of a convergent subsequence of
`(c_n)` satisfies `∃ v ∈ projC2Set s c*, projC1 T v = c*`, unconditionally including `c* ∈ D`. -/
theorem agla_clusterPt_projC2Set_of_subseq (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    {cstar : EuclideanSpace ℂ (Fin M)} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : Tendsto (fun k ↦ aglaC T s α β γ c₀ t₀ d₀ (σ k)) atTop (𝓝 cstar)) :
    ∃ v ∈ projC2Set s cstar, projC1 T v = cstar := by
  let vSeq : ℕ → EuclideanSpace ℂ (Fin M) := fun k ↦ projC2 s (aglaC T s α β γ c₀ t₀ d₀ (σ k))
  obtain ⟨vstar, hvstar, τ, hτ, hvτ⟩ :=
    (isCompact_magSet s).tendsto_subseq fun k ↦ projC2_mem hs (aglaC T s α β γ c₀ t₀ d₀ (σ k))
  have hστ : StrictMono (σ ∘ τ) := hσ.comp hτ
  have hcστ : Tendsto (fun j ↦ aglaC T s α β γ c₀ t₀ d₀ (σ (τ j))) atTop (𝓝 cstar) :=
    hlim.comp hτ.tendsto_atTop
  have hdist_eq : dist cstar vstar = Metric.infDist cstar (magSet s) := by
    have h1 :
        Tendsto (fun j ↦ dist (aglaC T s α β γ c₀ t₀ d₀ (σ (τ j))) (vSeq (τ j)))
          atTop (𝓝 (dist cstar vstar)) :=
      hcστ.dist hvτ
    have h2 :
        Tendsto (fun j ↦ Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (σ (τ j))) (magSet s))
          atTop (𝓝 (Metric.infDist cstar (magSet s))) :=
      ((Metric.continuous_infDist_pt (magSet s)).tendsto cstar).comp hcστ
    have h2' :
        Tendsto (fun j ↦ dist (aglaC T s α β γ c₀ t₀ d₀ (σ (τ j))) (vSeq (τ j)))
          atTop (𝓝 (Metric.infDist cstar (magSet s))) := by
      refine h2.congr fun j ↦ ?_
      rw [dist_eq_norm, infDist_magSet_eq_norm_sub_projC2 hs]
    exact tendsto_nhds_unique h1 h2'
  have hv_proj : vstar ∈ projC2Set s cstar := by
    refine (mem_projC2Set_iff).2 ⟨hvstar, fun z hz ↦ ?_⟩
    rw [hdist_eq]
    exact Metric.infDist_le_dist_of_mem hz
  have hcrit :
      Tendsto (fun j ↦ projC1 T (vSeq (τ j)) - aglaC T s α β γ c₀ t₀ d₀ (σ (τ j)))
        atTop (𝓝 0) :=
    (tendsto_projC1_projC2_sub_aglaC_zero T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀).comp
      hστ.tendsto_atTop
  have hlim1 : Tendsto (fun j ↦ projC1 T (vSeq (τ j))) atTop (𝓝 (projC1 T vstar)) :=
    ((continuous_projC1 T).tendsto vstar).comp hvτ
  have hlim2 : Tendsto (fun j ↦ projC1 T (vSeq (τ j))) atTop (𝓝 cstar) := by
    have hsum := hcrit.add hcστ
    simpa only [sub_add_cancel, zero_add] using hsum
  exact ⟨vstar, hv_proj, tendsto_nhds_unique hlim1 hlim2⟩

/-- Cluster-point optimality: every cluster point `c*` of `(aglaC ...)` satisfies
`∃ v ∈ projC2Set s c*, projC1 T v = c*`, unconditionally including `c* ∈ D`. -/
theorem agla_clusterPt_projC2Set (hβγ : BetaGammaCond β γ) (hα : AlphaCond α β γ)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T)
    {cstar : EuclideanSpace ℂ (Fin M)}
    (hc : MapClusterPt cstar atTop (aglaC T s α β γ c₀ t₀ d₀)) :
    ∃ v ∈ projC2Set s cstar, projC1 T v = cstar := by
  obtain ⟨σ, hσ, hlim⟩ := hc.tendsto_subseq
  exact agla_clusterPt_projC2Set_of_subseq T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hσ hlim

/-- Subsequential fixed-point equation outside `nonregSet s`: if a convergent subsequence of
`(c_n)` converges to `c* ∉ nonregSet s`, then `projC1 T (projC2 s c*) = c*`. -/
theorem agla_clusterPt_fixed_of_notMem_nonregSet_of_subseq (hβγ : BetaGammaCond β γ)
    (hα : AlphaCond α β γ) (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T)
    (hd₀ : d₀ ∈ coeffSubspace T) {cstar : EuclideanSpace ℂ (Fin M)} {σ : ℕ → ℕ}
    (hσ : StrictMono σ)
    (hlim : Tendsto (fun k ↦ aglaC T s α β γ c₀ t₀ d₀ (σ k)) atTop (𝓝 cstar))
    (hreg : cstar ∉ nonregSet s) :
    projC1 T (projC2 s cstar) = cstar := by
  obtain ⟨v, hv, hproj⟩ :=
    agla_clusterPt_projC2Set_of_subseq T s α β γ c₀ t₀ d₀ hβγ hα hs ht₀ hd₀ hσ hlim
  rw [projC2Set_eq_singleton_of_notMem_nonregSet hs hreg, Set.mem_singleton_iff] at hv
  rwa [← hv]

/-- Fixed-point equation outside the nonregularity locus: every cluster point `c* ∉ nonregSet s`
satisfies `projC1 T (projC2 s c*) = c*`. -/
theorem agla_clusterPt_fixed_of_notMem_nonregSet (hβγ : BetaGammaCond β γ)
    (hα : AlphaCond α β γ) (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T)
    (hd₀ : d₀ ∈ coeffSubspace T) {cstar : EuclideanSpace ℂ (Fin M)}
    (hc : MapClusterPt cstar atTop (aglaC T s α β γ c₀ t₀ d₀)) (hreg : cstar ∉ nonregSet s) :
    projC1 T (projC2 s cstar) = cstar := by
  obtain ⟨σ, hσ, hlim⟩ := hc.tendsto_subseq
  exact agla_clusterPt_fixed_of_notMem_nonregSet_of_subseq T s α β γ c₀ t₀ d₀
    hβγ hα hs ht₀ hd₀ hσ hlim hreg

end AsymptoticsAndClusterPoints

/-! ### FGLA Corollary (parts (i)--(ii)) -/

section FGLACorollary

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (α : ℝ) (c₀ t₀ : EuclideanSpace ℂ (Fin M))

/-- FGLA descent inequality for `n ≥ 1` with explicit constants `1 - α - α²` and `α - α²`. -/
theorem fgla_descent_step (hα0 : 0 ≤ α) (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T)
    {n : ℕ} (hn : 1 ≤ n) :
    Metric.infDist (fglaC T s α c₀ t₀ (n + 1)) (magSet s) ^ 2 +
        (1 - α - α ^ 2) * fglaDelta T s α c₀ t₀ (n + 1) ^ 2 ≤
      Metric.infDist (fglaC T s α c₀ t₀ n) (magSet s) ^ 2 +
        (α - α ^ 2) * fglaDelta T s α c₀ t₀ n ^ 2 := by
  have h := agla_descent_step_case1 T s α 0 1 c₀ t₀ t₀
    zero_lt_one le_rfl hα0 (fun hne ↦ absurd rfl hne) hs ht₀ ht₀ hn
  simp only [aglaC_eq_fglaC_of_gamma_eq_one, aglaDelta_eq_fglaDelta_of_gamma_eq_one] at h
  have hk1 : k1Case1 α 0 1 = 1 - α - α ^ 2 := by rw [k1Case1_def]; ring
  have hk2 : k2Case1 α 0 1 = α - α ^ 2 := by rw [k2Case1_def]; ring
  rwa [hk1, hk2] at h

/-- FGLA descent inequality for all `n` when `c₀ = t₀ ∈ coeffSubspace T`. -/
theorem fgla_descent_step_of_eq (hα0 : 0 ≤ α) (hs : ∀ i, 0 ≤ s i)
    (hc₀t₀ : c₀ = t₀) (hc₀ : c₀ ∈ coeffSubspace T) (n : ℕ) :
    Metric.infDist (fglaC T s α c₀ t₀ (n + 1)) (magSet s) ^ 2 +
        (1 - α - α ^ 2) * fglaDelta T s α c₀ t₀ (n + 1) ^ 2 ≤
      Metric.infDist (fglaC T s α c₀ t₀ n) (magSet s) ^ 2 +
        (α - α ^ 2) * fglaDelta T s α c₀ t₀ n ^ 2 := by
  have h := agla_descent_step_case1_of_eq T s α 0 1 c₀ t₀ t₀
    zero_lt_one le_rfl hα0 (fun hne ↦ absurd rfl hne) hs hc₀t₀ rfl hc₀ n
  simp only [aglaC_eq_fglaC_of_gamma_eq_one, aglaDelta_eq_fglaDelta_of_gamma_eq_one] at h
  have hk1 : k1Case1 α 0 1 = 1 - α - α ^ 2 := by rw [k1Case1_def]; ring
  have hk2 : k2Case1 α 0 1 = α - α ^ 2 := by rw [k2Case1_def]; ring
  rwa [hk1, hk2] at h

/-- Existential FGLA descent inequality (part (i)) for `0 ≤ α < 1 / 2` and all `n ≥ 1`. -/
theorem fgla_thmMain_descent (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) :
    ∃ K₁ K₂ : ℝ, K₁ > K₂ ∧ K₂ > 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        Metric.infDist (fglaC T s α c₀ t₀ (n + 1)) (magSet s) ^ 2 +
            K₁ * fglaDelta T s α c₀ t₀ (n + 1) ^ 2 ≤
          Metric.infDist (fglaC T s α c₀ t₀ n) (magSet s) ^ 2 +
            K₂ * fglaDelta T s α c₀ t₀ n ^ 2 := by
  have hα : AlphaCond α 0 1 := (alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩
  obtain ⟨K₁, K₂, h12, h20, hstep⟩ :=
    agla_thmMain_descent T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0) hα hs ht₀ ht₀
  refine ⟨K₁, K₂, h12, h20, fun n hn ↦ ?_⟩
  simpa only [aglaC_eq_fglaC_of_gamma_eq_one, aglaDelta_eq_fglaDelta_of_gamma_eq_one] using
    hstep n hn

/-- Existential FGLA descent inequality for all `n` when `0 ≤ α < 1 / 2` and
`c₀ = t₀ ∈ coeffSubspace T`. -/
theorem fgla_thmMain_descent_of_eq (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (hc₀t₀ : c₀ = t₀) (hc₀ : c₀ ∈ coeffSubspace T) :
    ∃ K₁ K₂ : ℝ, K₁ > K₂ ∧ K₂ > 0 ∧
      ∀ n : ℕ,
        Metric.infDist (fglaC T s α c₀ t₀ (n + 1)) (magSet s) ^ 2 +
            K₁ * fglaDelta T s α c₀ t₀ (n + 1) ^ 2 ≤
          Metric.infDist (fglaC T s α c₀ t₀ n) (magSet s) ^ 2 +
            K₂ * fglaDelta T s α c₀ t₀ n ^ 2 := by
  have hα : AlphaCond α 0 1 := (alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩
  obtain ⟨K₁, K₂, h12, h20, hstep⟩ :=
    agla_thmMain_descent_of_eq T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0) hα hs hc₀t₀ rfl hc₀
  refine ⟨K₁, K₂, h12, h20, fun n ↦ ?_⟩
  simpa only [aglaC_eq_fglaC_of_gamma_eq_one, aglaDelta_eq_fglaDelta_of_gamma_eq_one] using
    hstep n

/-- Explicit FGLA descent inequality (part (i)) for `0 < α < 1 / 2` with `K₁ = 1 - α - α²` and
`K₂ = α - α²`. -/
theorem fgla_thmMain_descent_pos (hα0 : 0 < α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) :
    (1 - α - α ^ 2) > (α - α ^ 2) ∧ (α - α ^ 2) > 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        Metric.infDist (fglaC T s α c₀ t₀ (n + 1)) (magSet s) ^ 2 +
            (1 - α - α ^ 2) * fglaDelta T s α c₀ t₀ (n + 1) ^ 2 ≤
          Metric.infDist (fglaC T s α c₀ t₀ n) (magSet s) ^ 2 +
            (α - α ^ 2) * fglaDelta T s α c₀ t₀ n ^ 2 := by
  have hα : AlphaPosCond α 0 1 := (alphaPosCond_one_iff α 0).2 ⟨hα0, hα1⟩
  obtain ⟨h12, h20, hstep⟩ :=
    agla_thmMain_descent_pos T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0) hα hs ht₀ ht₀
  simp_rw [aglaK1_le_one α 0 le_rfl, aglaK2_le_one α 0 le_rfl] at h12 h20 hstep
  have hk1 : k1Case1 α 0 1 = 1 - α - α ^ 2 := by rw [k1Case1_def]; ring
  have hk2 : k2Case1 α 0 1 = α - α ^ 2 := by rw [k2Case1_def]; ring
  simp_rw [hk1, hk2] at h12 h20 hstep
  refine ⟨h12, h20, fun n hn ↦ ?_⟩
  simpa only [aglaC_eq_fglaC_of_gamma_eq_one, aglaDelta_eq_fglaDelta_of_gamma_eq_one] using
    hstep n hn

/-- Square summability of the FGLA step differences `Δ_{t_n}²` for `0 ≤ α < 1 / 2`. -/
theorem summable_fglaDelta_sq (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) :
    Summable (fun n : ℕ ↦ fglaDelta T s α c₀ t₀ n ^ 2) := by
  have h := summable_aglaDelta_sq T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀
  simpa only [aglaDelta_eq_fglaDelta_of_gamma_eq_one] using h

/-- Convergence of the FGLA step differences `Δ_{t_n} → 0` for `0 ≤ α < 1 / 2`. -/
theorem tendsto_fglaDelta_zero (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) :
    Tendsto (fglaDelta T s α c₀ t₀) atTop (𝓝 0) := by
  have hDelta : aglaDelta T s α 0 1 c₀ t₀ t₀ = fglaDelta T s α c₀ t₀ :=
    funext (aglaDelta_eq_fglaDelta_of_gamma_eq_one T s α 0 c₀ t₀ t₀)
  rw [← hDelta]
  exact tendsto_aglaDelta_zero T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀

/-- Convergence of the squared distance `d_{C₂}(c_n)²` for FGLA when `0 ≤ α < 1 / 2`. -/
theorem exists_tendsto_infDist_sq_fglaC (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n : ℕ ↦ Metric.infDist (fglaC T s α c₀ t₀ n) (magSet s) ^ 2)
        atTop (𝓝 L) := by
  have h := exists_tendsto_infDist_sq_aglaC T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀
  simpa only [aglaC_eq_fglaC_of_gamma_eq_one] using h

/-- Convergence of the distance `d_{C₂}(c_n)` for FGLA when `0 ≤ α < 1 / 2`. -/
theorem exists_tendsto_infDist_fglaC (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) :
    ∃ d : ℝ, 0 ≤ d ∧
      Tendsto (fun n : ℕ ↦ Metric.infDist (fglaC T s α c₀ t₀ n) (magSet s)) atTop (𝓝 d) := by
  have h := exists_tendsto_infDist_aglaC T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀
  simpa only [aglaC_eq_fglaC_of_gamma_eq_one] using h

/-- The FGLA difference `c_n - t_n` converges to `0` for `0 ≤ α < 1 / 2`. -/
theorem tendsto_fglaC_sub_fglaT_zero (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) :
    Tendsto (fun n : ℕ ↦ fglaC T s α c₀ t₀ n - fglaT T s α c₀ t₀ n) atTop (𝓝 0) := by
  have h := tendsto_aglaC_sub_aglaT_zero T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀
  simpa only [aglaC_eq_fglaC_of_gamma_eq_one, aglaT_eq_fglaT_of_gamma_eq_one] using h

/-- For FGLA with `0 ≤ α < 1 / 2`, `P_{C₁}(P_{C₂}(c_n)) - c_n → 0`. -/
theorem tendsto_projC1_projC2_sub_fglaC_zero (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) :
    Tendsto (fun n : ℕ ↦ projC1 T (projC2 s (fglaC T s α c₀ t₀ n)) - fglaC T s α c₀ t₀ n)
      atTop (𝓝 0) := by
  have h := tendsto_projC1_projC2_sub_aglaC_zero T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀
  simpa only [aglaC_eq_fglaC_of_gamma_eq_one] using h

/-- The FGLA coefficient sequence `(c_n)` is bounded for `0 ≤ α < 1 / 2`. -/
theorem isBounded_range_fglaC (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) :
    IsBounded (Set.range (fglaC T s α c₀ t₀)) := by
  have hC : aglaC T s α 0 1 c₀ t₀ t₀ = fglaC T s α c₀ t₀ :=
    funext (aglaC_eq_fglaC_of_gamma_eq_one T s α 0 c₀ t₀ t₀)
  rw [← hC]
  exact isBounded_range_aglaC T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀

/-- The FGLA projected sequence `(t_n)` is bounded for `0 ≤ α < 1 / 2`. -/
theorem isBounded_range_fglaT (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) :
    IsBounded (Set.range (fglaT T s α c₀ t₀)) := by
  have hT : aglaT T s α 0 1 c₀ t₀ t₀ = fglaT T s α c₀ t₀ :=
    funext (aglaT_eq_fglaT_of_gamma_eq_one T s α 0 c₀ t₀ t₀)
  rw [← hT]
  exact isBounded_range_aglaT T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀

/-- Existence of a convergent subsequence (hence a cluster point) of the FGLA iterates `(c_n)`. -/
theorem exists_clusterPt_fglaC (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) :
    ∃ cstar : EuclideanSpace ℂ (Fin M), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ Tendsto (fun k ↦ fglaC T s α c₀ t₀ (σ k)) atTop (𝓝 cstar) := by
  have h := exists_clusterPt_aglaC T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀
  simpa only [aglaC_eq_fglaC_of_gamma_eq_one] using h

/-- Existence of a cluster point of the FGLA coefficient sequence `(c_n)`. -/
theorem exists_mapClusterPt_fglaC (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) :
    ∃ cstar : EuclideanSpace ℂ (Fin M), MapClusterPt cstar atTop (fglaC T s α c₀ t₀) := by
  obtain ⟨cstar, σ, hσ, hlim⟩ := exists_clusterPt_fglaC T s α c₀ t₀ hα0 hα1 hs ht₀
  exact ⟨cstar, ClusterPt.mono hlim.mapClusterPt (Filter.map_mono hσ.tendsto_atTop)⟩

/-- Every cluster point of `(fglaC ...)` lies in `coeffSubspace T`. -/
theorem fgla_clusterPt_mem_coeffSubspace (ht₀ : t₀ ∈ coeffSubspace T)
    {cstar : EuclideanSpace ℂ (Fin M)} (hc : MapClusterPt cstar atTop (fglaC T s α c₀ t₀)) :
    cstar ∈ coeffSubspace T := by
  have hC : aglaC T s α 0 1 c₀ t₀ t₀ = fglaC T s α c₀ t₀ :=
    funext (aglaC_eq_fglaC_of_gamma_eq_one T s α 0 c₀ t₀ t₀)
  rw [← hC] at hc
  exact agla_clusterPt_mem_coeffSubspace T s α 0 1 c₀ t₀ t₀ ht₀ ht₀ hc

/-- Unconditional cluster-point optimality for FGLA: every cluster point `c*` satisfies
`∃ v ∈ projC2Set s c*, projC1 T v = c*`, including `c* ∈ D`. -/
theorem fgla_clusterPt_projC2Set (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) {cstar : EuclideanSpace ℂ (Fin M)}
    (hc : MapClusterPt cstar atTop (fglaC T s α c₀ t₀)) :
    ∃ v ∈ projC2Set s cstar, projC1 T v = cstar := by
  have hC : aglaC T s α 0 1 c₀ t₀ t₀ = fglaC T s α c₀ t₀ :=
    funext (aglaC_eq_fglaC_of_gamma_eq_one T s α 0 c₀ t₀ t₀)
  rw [← hC] at hc
  exact agla_clusterPt_projC2Set T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀ hc

/-- Subsequential cluster-point optimality for FGLA. -/
theorem fgla_clusterPt_projC2Set_of_subseq (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) {cstar : EuclideanSpace ℂ (Fin M)} {σ : ℕ → ℕ}
    (hσ : StrictMono σ) (hlim : Tendsto (fun k ↦ fglaC T s α c₀ t₀ (σ k)) atTop (𝓝 cstar)) :
    ∃ v ∈ projC2Set s cstar, projC1 T v = cstar := by
  have hlim' : Tendsto (fun k ↦ aglaC T s α 0 1 c₀ t₀ t₀ (σ k)) atTop (𝓝 cstar) := by
    simpa only [aglaC_eq_fglaC_of_gamma_eq_one] using hlim
  exact agla_clusterPt_projC2Set_of_subseq T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀ hσ hlim'

/-- Repaired fixed-point equation for FGLA: every cluster point `c* ∉ nonregSet s` satisfies
`projC1 T (projC2 s c*) = c*`. -/
theorem fgla_clusterPt_fixed_of_notMem_nonregSet (hα0 : 0 ≤ α) (hα1 : α < 1 / 2)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) {cstar : EuclideanSpace ℂ (Fin M)}
    (hc : MapClusterPt cstar atTop (fglaC T s α c₀ t₀)) (hreg : cstar ∉ nonregSet s) :
    projC1 T (projC2 s cstar) = cstar := by
  have hC : aglaC T s α 0 1 c₀ t₀ t₀ = fglaC T s α c₀ t₀ :=
    funext (aglaC_eq_fglaC_of_gamma_eq_one T s α 0 c₀ t₀ t₀)
  rw [← hC] at hc
  exact agla_clusterPt_fixed_of_notMem_nonregSet T s α 0 1 c₀ t₀ t₀ (betaGammaCond_one 0)
    ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀ hc hreg

/-- Subsequential fixed-point equation for FGLA outside `nonregSet s`. -/
theorem fgla_clusterPt_fixed_of_notMem_nonregSet_of_subseq (hα0 : 0 ≤ α) (hα1 : α < 1 / 2)
    (hs : ∀ i, 0 ≤ s i) (ht₀ : t₀ ∈ coeffSubspace T) {cstar : EuclideanSpace ℂ (Fin M)}
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : Tendsto (fun k ↦ fglaC T s α c₀ t₀ (σ k)) atTop (𝓝 cstar))
    (hreg : cstar ∉ nonregSet s) :
    projC1 T (projC2 s cstar) = cstar := by
  have hlim' : Tendsto (fun k ↦ aglaC T s α 0 1 c₀ t₀ t₀ (σ k)) atTop (𝓝 cstar) := by
    simpa only [aglaC_eq_fglaC_of_gamma_eq_one] using hlim
  exact agla_clusterPt_fixed_of_notMem_nonregSet_of_subseq T s α 0 1 c₀ t₀ t₀
    (betaGammaCond_one 0) ((alphaCond_one_iff α 0).2 ⟨hα0, hα1⟩) hs ht₀ ht₀ hσ hlim' hreg

end FGLACorollary

/-! ### Projected iterate distance descent (Corollary `thm:plot` part (i)) -/

section ProjectedDistanceDescent

variable {L M : ℕ}

/-- For any `c ∈ coeffSubspace T` and nonnegative magnitudes `s`, the projected vector
`y = P_{C₁}(P_{C₂}(c))` satisfies `d_{C₂}(y)² ≤ d_{C₂}(c)² - ‖y - c‖²`. -/
theorem projC1_projC2_infDist_sq_le_of_mem
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)} {s : Fin M → ℝ}
    (hs : ∀ i, 0 ≤ s i) {c : EuclideanSpace ℂ (Fin M)} (hc : c ∈ coeffSubspace T) :
    Metric.infDist (projC1 T (projC2 s c)) (magSet s) ^ 2 ≤
      Metric.infDist c (magSet s) ^ 2 - ‖projC1 T (projC2 s c) - c‖ ^ 2 := by
  set x := projC2 s c
  set y := projC1 T x
  have hpyth : ‖y - x‖ ^ 2 + ‖c - y‖ ^ 2 = ‖c - x‖ ^ 2 := norm_sq_projC1_sub x hc
  have hdist_y : Metric.infDist y (magSet s) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hle : Metric.infDist y (magSet s) ≤ ‖y - x‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (projC2_mem hs c)
    exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
  have hdist_c : Metric.infDist c (magSet s) = ‖c - x‖ :=
    infDist_magSet_eq_norm_sub_projC2 hs c
  rw [← hdist_c, norm_sub_rev c y] at hpyth
  linarith

/-- Projected iterate distance descent for `aglaC ... n` when
`aglaC ... n ∈ coeffSubspace T`. -/
theorem agla_proj_infDist_sq_le_of_mem
    (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) (s : Fin M → ℝ) (α β γ : ℝ)
    (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M)) (hs : ∀ i, 0 ≤ s i) (n : ℕ)
    (hcₙ : aglaC T s α β γ c₀ t₀ d₀ n ∈ coeffSubspace T) :
    Metric.infDist (projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n))) (magSet s) ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 -
        ‖projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)) - aglaC T s α β γ c₀ t₀ d₀ n‖ ^ 2 :=
  projC1_projC2_infDist_sq_le_of_mem hs hcₙ

/-- Projected iterate distance descent for `y_{n+1} = P_{C₁}(P_{C₂}(c_{n+1}))` unconditionally for
all `n : ℕ` when `t₀, d₀ ∈ coeffSubspace T`. -/
theorem agla_proj_infDist_sq_le_succ
    (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) (s : Fin M → ℝ) (α β γ : ℝ)
    (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M)) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) (n : ℕ) :
    Metric.infDist (projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ (n + 1)))) (magSet s) ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ (n + 1)) (magSet s) ^ 2 -
        ‖projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ (n + 1))) -
          aglaC T s α β γ c₀ t₀ d₀ (n + 1)‖ ^ 2 :=
  agla_proj_infDist_sq_le_of_mem T s α β γ c₀ t₀ d₀ hs (n + 1)
    (aglaC_mem_coeffSubspace_succ T s α β γ ht₀ hd₀ n)

/-- Projected iterate distance descent for all `n ≥ 1` unconditionally when
`t₀, d₀ ∈ coeffSubspace T`. -/
theorem agla_proj_infDist_sq_le_of_pos
    (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) (s : Fin M → ℝ) (α β γ : ℝ)
    (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M)) (hs : ∀ i, 0 ≤ s i)
    (ht₀ : t₀ ∈ coeffSubspace T) (hd₀ : d₀ ∈ coeffSubspace T) {n : ℕ} (hn : 1 ≤ n) :
    Metric.infDist (projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n))) (magSet s) ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ n) (magSet s) ^ 2 -
        ‖projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ n)) - aglaC T s α β γ c₀ t₀ d₀ n‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact agla_proj_infDist_sq_le_succ T s α β γ c₀ t₀ d₀ hs ht₀ hd₀ m

/-- Projected iterate distance descent at `n = 0` when `c₀ ∈ coeffSubspace T`. -/
theorem agla_proj_infDist_sq_le_zero
    (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) (s : Fin M → ℝ) (α β γ : ℝ)
    (c₀ t₀ d₀ : EuclideanSpace ℂ (Fin M)) (hs : ∀ i, 0 ≤ s i)
    (hc₀ : c₀ ∈ coeffSubspace T) :
    Metric.infDist (projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ 0))) (magSet s) ^ 2 ≤
      Metric.infDist (aglaC T s α β γ c₀ t₀ d₀ 0) (magSet s) ^ 2 -
        ‖projC1 T (projC2 s (aglaC T s α β γ c₀ t₀ d₀ 0)) - aglaC T s α β γ c₀ t₀ d₀ 0‖ ^ 2 :=
  agla_proj_infDist_sq_le_of_mem T s α β γ c₀ t₀ d₀ hs 0 hc₀

end ProjectedDistanceDescent

end Papers.arxiv_2306_12504
