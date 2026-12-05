module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, Boyan Zlatanov, "On the UC
   and UC* properties and the existence of best proximity points in metric spaces",
   arXiv:2303.05850 (v2), https://arxiv.org/abs/2303.05850. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.UniformConvex
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2303_05850.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# $\ell^2$-Direct Sum of $\ell^{n+2}_2$ Spaces: Strict Convexity Without $UC$, $BUC$, or Uniform
Convexity

This module formalizes the infinite-dimensional $\ell^2$-direct-sum counterexample of Zhelinski
and Zlatanov (`arXiv:2303.05850v2`), constructed as the $\ell^2$-sum
$X = \bigl(\bigoplus_{n=0}^{\infty} (\mathbb{R}^2, \|\cdot\|_{n+2})\bigr)_{\ell^2}$ of
two-dimensional $\ell^{n+2}$ spaces.

## Main declarations

- `example50Summand`, `Example50Space`: the component Banach spaces
  $E_n = (\mathbb{R}^2, \|\cdot\|_{n+2})$ and their $\ell^2$-direct sum $X$.
- `instStrictConvexSpaceExample50Summand`, `instStrictConvexSpaceExample50Space`: strict
  convexity of each component space $E_n$ and of the $\ell^2$-direct sum $X$.
- `example50SeqX`, `example50SeqZ`, `example50SeqY`: the explicit approximating sequences
  $\{x_n\}, \{z_n\} \subset \overline{B}_X(0, 1)$ and
  $\{y_n\} \subset \{x \in X : \|x\| \ge 2\}$ supported at the $n$-th summand, together with
  their norm, membership, and distance-limit lemmas.
- `setDist_closedBall_example50`:
  $\mathrm{dist}(\overline{B}_X(0, 1), \{x \in X : \|x\| \ge 2\}) = 1$.
- `not_hasUC_example50`, `not_hasBUC_example50`: the ordered pair
  $(\overline{B}_X(0, 1), \{x \in X : \|x\| \ge 2\})$ fails both property $UC$ and
  property $BUC$.
- `not_uniformConvexSpace_example50`: $X$ is not a uniformly convex Banach space.
- `not_exists_isUniformlyConvexSetAbout_closedBall_example50`: $\overline{B}_X(0, 1)$ is not
  uniformly convex about any gauge function $\phi$.

## Source correspondence

- `Annual_FMI_Zhelinski-Zlatanov-revised.tex` (`arXiv:2303.05850v2`):
  - `\label{Example:50}` (lines 1073–1118): `example50Summand`, `Example50Space`,
    `instStrictConvexSpaceExample50Summand`, `instStrictConvexSpaceExample50Space`,
    `example50SeqX`, `example50SeqZ`, `example50SeqY`, `setDist_closedBall_example50`,
    `tendsto_dist_example50SeqX_seqY`, `tendsto_dist_example50SeqZ_seqY`,
    `tendsto_dist_example50SeqX_seqZ`, `not_hasUC_example50`, `not_hasBUC_example50`,
    `not_uniformConvexSpace_example50`, `not_exists_isUniformlyConvexSetAbout_closedBall_example50`.

## Indexing note

The source indexes $E_n$ starting at $n = 2$ and sequences at $n \ge 1$, which we reindex cleanly
from $n = 0$ via $E_{n+2}$ without changing any mathematical statement.
-/

@[expose] public section

namespace Papers.arxiv_2303_05850

open Filter Metric Set
open scoped Topology ENNReal

local instance instFactExample50Exponent (n : ℕ) : Fact (1 ≤ ((n + 2 : ℕ) : ℝ≥0∞)) :=
  ⟨by exact_mod_cast (by omega : 1 ≤ n + 2)⟩

/-- The $n$-th component space $(\mathbb{R}^2, \|\cdot\|_{n+2})$ in the $\ell^2$-direct sum. -/
abbrev example50Summand (n : ℕ) :=
  PiLp ((n + 2 : ℕ) : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)

/-- Normed abelian group structure on `example50Summand n`. -/
noncomputable local instance instNormedAddCommGroupExample50Summand (n : ℕ) :
    NormedAddCommGroup (example50Summand n) :=
  PiLp.normedAddCommGroup ((n + 2 : ℕ) : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)

/-- Normed real vector space structure on `example50Summand n`. -/
noncomputable local instance instNormedSpaceExample50Summand (n : ℕ) :
    NormedSpace ℝ (example50Summand n) :=
  PiLp.normedSpace ((n + 2 : ℕ) : ℝ≥0∞) ℝ (fun _ : Fin 2 ↦ ℝ)

section SpaceAndStrictConvexity

/-- The $\ell^2$-direct sum
$X = \bigl(\bigoplus_{n=0}^{\infty} (\mathbb{R}^2, \|\cdot\|_{n+2})\bigr)_{\ell^2}$. -/
noncomputable abbrev Example50Space :=
  lp example50Summand 2

/-- Each finite-dimensional component space $(\mathbb{R}^2, \|\cdot\|_{n+2})$ is strictly
convex. -/
scoped instance instStrictConvexSpaceExample50Summand (n : ℕ) :
    StrictConvexSpace ℝ (example50Summand n) := by
  refine StrictConvexSpace.of_norm_add_ne_two fun f g hf hg hfg h2 ↦ hfg ?_
  have hq : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hq0 : 0 < (n : ℝ) + 2 := zero_lt_one.trans hq
  have htoReal : (((n + 2 : ℕ) : ℝ≥0∞)).toReal = (n : ℝ) + 2 := by
    rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_ofNat]
  have hsp (u : example50Summand n) :
      ∑ i : Fin 2, ‖u i‖ ^ ((n : ℝ) + 2) = ‖u‖ ^ ((n : ℝ) + 2) := by
    rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hq0), htoReal, one_div,
      Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hq0.ne']
  have hmid : ‖(2⁻¹ : ℝ) • (f + g)‖ = 1 := by
    rw [norm_smul, h2, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hconv := TauCeti.strictConvexOn_norm_rpow (E := ℝ) hq
  have hle_pt (i : Fin 2) :
      ‖((2⁻¹ : ℝ) • (f + g)) i‖ ^ ((n : ℝ) + 2) ≤
        2⁻¹ * ‖f i‖ ^ ((n : ℝ) + 2) + 2⁻¹ * ‖g i‖ ^ ((n : ℝ) + 2) := by
    simpa only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] using
      hconv.convexOn.2 (mem_univ (f i)) (mem_univ (g i)) (by norm_num) (by norm_num) (by norm_num)
  have heq_pt := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle_pt i).1 <| by
    rw [hsp, hmid, Real.one_rpow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsp, hsp, hf, hg, Real.one_rpow]
    norm_num
  ext i
  by_contra hne
  have hlt := hconv.2 (mem_univ (f i)) (mem_univ (g i)) hne (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hpt := heq_pt i (Finset.mem_univ i)
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] at hpt hlt
  linarith

private lemma two_pos_toReal : (0 : ℝ) < ((2 : ℝ≥0∞)).toReal := by
  norm_num

private lemma two_toReal_eq : ((2 : ℝ≥0∞)).toReal = 2 := by
  norm_num

/-- The $\ell^2$-direct sum `Example50Space` is strictly convex, because each summand is strictly
convex and equality in the $\ell^2$ triangle inequality forces coordinatewise norm equality and
coordinatewise triangle equality. -/
scoped instance instStrictConvexSpaceExample50Space :
    StrictConvexSpace ℝ Example50Space := by
  refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hne h2 ↦ hne ?_
  have hsum_x : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa only [two_toReal_eq, Real.rpow_two] using (lp.memℓp x).summable two_pos_toReal
  have hsum_y : Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) := by
    simpa only [two_toReal_eq, Real.rpow_two] using (lp.memℓp y).summable two_pos_toReal
  have hsum_xy : Summable (fun n : ℕ ↦ ‖x n + y n‖ ^ 2) := by
    simpa only [two_toReal_eq, Real.rpow_two, lp.coeFn_add, Pi.add_apply] using
      (lp.memℓp (x + y)).summable two_pos_toReal
  have htsum_x : ∑' n : ℕ, ‖x n‖ ^ 2 = 1 := by
    have h := lp.norm_rpow_eq_tsum two_pos_toReal x
    simp only [two_toReal_eq, Real.rpow_two, hx, one_pow] at h
    exact h.symm
  have htsum_y : ∑' n : ℕ, ‖y n‖ ^ 2 = 1 := by
    have h := lp.norm_rpow_eq_tsum two_pos_toReal y
    simp only [two_toReal_eq, Real.rpow_two, hy, one_pow] at h
    exact h.symm
  have htsum_xy : ∑' n : ℕ, ‖x n + y n‖ ^ 2 = 4 := by
    have h := lp.norm_rpow_eq_tsum two_pos_toReal (x + y)
    simp only [two_toReal_eq, Real.rpow_two, h2, lp.coeFn_add, Pi.add_apply] at h
    norm_num at h
    exact h.symm
  let deficit : ℕ → ℝ := fun n ↦
    (‖x n‖ - ‖y n‖) ^ 2 + ((‖x n‖ + ‖y n‖) ^ 2 - ‖x n + y n‖ ^ 2)
  have hdeficit_eq : ∀ n : ℕ,
      deficit n = 2 * ‖x n‖ ^ 2 + 2 * ‖y n‖ ^ 2 - ‖x n + y n‖ ^ 2 := by
    intro n
    dsimp [deficit]
    ring
  have hdeficit_nonneg : ∀ n : ℕ, 0 ≤ deficit n := by
    intro n
    dsimp [deficit]
    have hsq1 : 0 ≤ (‖x n‖ - ‖y n‖) ^ 2 := sq_nonneg _
    have htri : ‖x n + y n‖ ^ 2 ≤ (‖x n‖ + ‖y n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    linarith
  have hsum_def : Summable deficit := by
    have hlin : Summable (fun n : ℕ ↦ 2 * ‖x n‖ ^ 2 + 2 * ‖y n‖ ^ 2 - ‖x n + y n‖ ^ 2) :=
      ((hsum_x.mul_left 2).add (hsum_y.mul_left 2)).sub hsum_xy
    exact hlin.congr fun n ↦ (hdeficit_eq n).symm
  have htsum_def : ∑' n : ℕ, deficit n = 0 := by
    calc ∑' n : ℕ, deficit n
        = ∑' n : ℕ, (2 * ‖x n‖ ^ 2 + 2 * ‖y n‖ ^ 2 - ‖x n + y n‖ ^ 2) := by
          simp_rw [hdeficit_eq]
      _ = ∑' n : ℕ, (2 * ‖x n‖ ^ 2 + 2 * ‖y n‖ ^ 2) - ∑' n : ℕ, ‖x n + y n‖ ^ 2 :=
          ((hsum_x.mul_left 2).add (hsum_y.mul_left 2)).tsum_sub hsum_xy
      _ = 2 * (∑' n : ℕ, ‖x n‖ ^ 2) + 2 * (∑' n : ℕ, ‖y n‖ ^ 2) - ∑' n : ℕ, ‖x n + y n‖ ^ 2 := by
          rw [(hsum_x.mul_left 2).tsum_add (hsum_y.mul_left 2), tsum_mul_left, tsum_mul_left]
      _ = 2 * 1 + 2 * 1 - 4 := by rw [htsum_x, htsum_y, htsum_xy]
      _ = 0 := by norm_num
  refine lp.ext (funext fun n ↦ ?_)
  have hn : deficit n = 0 := by
    have hle := hsum_def.le_tsum n fun k _ ↦ hdeficit_nonneg k
    linarith [hdeficit_nonneg n]
  dsimp [deficit] at hn
  have hsq_nn : 0 ≤ (‖x n‖ - ‖y n‖) ^ 2 := sq_nonneg _
  have htri_nn : 0 ≤ (‖x n‖ + ‖y n‖) ^ 2 - ‖x n + y n‖ ^ 2 := by
    nlinarith [norm_add_le (x n) (y n), norm_nonneg (x n + y n),
      norm_nonneg (x n), norm_nonneg (y n)]
  have hnorm_eq : ‖x n‖ = ‖y n‖ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hadd_sq : (‖x n‖ + ‖y n‖) ^ 2 = ‖x n + y n‖ ^ 2 := by linarith
  have hnorm_add : ‖x n + y n‖ = ‖x n‖ + ‖y n‖ := by
    nlinarith [norm_add_le (x n) (y n), norm_nonneg (x n + y n),
      norm_nonneg (x n), norm_nonneg (y n)]
  exact eq_of_norm_eq_of_norm_add_eq hnorm_eq hnorm_add

/-- `Example50Space` is a complete normed space (Banach space). -/
theorem completeSpace_example50Space : CompleteSpace Example50Space := inferInstance

end SpaceAndStrictConvexity

section WitnessSequences

private noncomputable def example50Scale (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(1 : ℝ) / ((n : ℝ) + 2))

private lemma example50Scale_pos (n : ℕ) : 0 < example50Scale n :=
  Real.rpow_pos_of_pos two_pos _

private lemma example50Scale_lt_one (n : ℕ) : example50Scale n < 1 := by
  dsimp [example50Scale]
  have hneg : -(1 : ℝ) / ((n : ℝ) + 2) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg

private lemma example50Scale_rpow_eq (n : ℕ) :
    example50Scale n ^ ((n : ℝ) + 2) = 1 / 2 := by
  dsimp [example50Scale]
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hn, Real.rpow_neg zero_le_two,
    Real.rpow_one, one_div]

private lemma tendsto_example50Scale : Tendsto example50Scale atTop (𝓝 1) := by
  have hexp : Tendsto (fun n : ℕ ↦ -(1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (-0)) := h1.neg
    rw [neg_zero] at h2
    refine h2.congr fun n ↦ ?_
    push_cast
    ring
  exact ((Real.continuousAt_const_rpow two_pos.ne').tendsto.comp hexp).trans_eq
    (congrArg 𝓝 (Real.rpow_zero 2))

private lemma example50Summand_norm_eq (n : ℕ) (a b : ℝ) :
    ‖(WithLp.toLp ((n + 2 : ℕ) : ℝ≥0∞) ![a, b] : example50Summand n)‖ =
      (|a| ^ ((n : ℝ) + 2) + |b| ^ ((n : ℝ) + 2)) ^ (1 / ((n : ℝ) + 2)) := by
  have htoReal : (((n + 2 : ℕ) : ℝ≥0∞)).toReal = (n : ℝ) + 2 := by
    rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_ofNat]
  rw [PiLp.norm_eq_sum (by rw [htoReal]; positivity), htoReal]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

/-- The first approximating sequence $\{x_n\} \subset \overline{B}_X(0, 1)$, supported at coordinate
$n$ with value $(2^{-1/(n+2)}, 2^{-1/(n+2)}) \in E_n$. -/
noncomputable def example50SeqX (n : ℕ) : Example50Space :=
  lp.single 2 n
    (WithLp.toLp _ ![((2 : ℝ) ^ (-(1 : ℝ) / (n + 2))), ((2 : ℝ) ^ (-(1 : ℝ) / (n + 2)))])

/-- The second approximating sequence $\{z_n\} \subset \overline{B}_X(0, 1)$, supported at
coordinate $n$ with value $(2^{-1/(n+2)}, -2^{-1/(n+2)}) \in E_n$. -/
noncomputable def example50SeqZ (n : ℕ) : Example50Space :=
  lp.single 2 n
    (WithLp.toLp _ ![((2 : ℝ) ^ (-(1 : ℝ) / (n + 2))), -((2 : ℝ) ^ (-(1 : ℝ) / (n + 2)))])

/-- The target approximating sequence $\{y_n\} \subset \{x \in X : \|x\| \ge 2\}$, supported at
coordinate $n$ with value $(2, 0) \in E_n$. -/
noncomputable def example50SeqY (n : ℕ) : Example50Space :=
  lp.single 2 n (WithLp.toLp _ ![(2 : ℝ), 0])

/-- Value of `example50SeqX n` at its support coordinate `n`. -/
@[simp]
theorem example50SeqX_apply_self (n : ℕ) :
    (example50SeqX n) n =
      WithLp.toLp _ ![((2 : ℝ) ^ (-(1 : ℝ) / (n + 2))), ((2 : ℝ) ^ (-(1 : ℝ) / (n + 2)))] :=
  lp.single_apply_self _ _ _

/-- Value of `example50SeqX n` away from coordinate `n`. -/
@[simp]
theorem example50SeqX_apply_ne (n : ℕ) {k : ℕ} (hk : k ≠ n) :
    (example50SeqX n) k = 0 :=
  lp.single_apply_ne _ _ _ hk

/-- Value of `example50SeqZ n` at its support coordinate `n`. -/
@[simp]
theorem example50SeqZ_apply_self (n : ℕ) :
    (example50SeqZ n) n =
      WithLp.toLp _ ![((2 : ℝ) ^ (-(1 : ℝ) / (n + 2))), -((2 : ℝ) ^ (-(1 : ℝ) / (n + 2)))] :=
  lp.single_apply_self _ _ _

/-- Value of `example50SeqZ n` away from coordinate `n`. -/
@[simp]
theorem example50SeqZ_apply_ne (n : ℕ) {k : ℕ} (hk : k ≠ n) :
    (example50SeqZ n) k = 0 :=
  lp.single_apply_ne _ _ _ hk

/-- Value of `example50SeqY n` at its support coordinate `n`. -/
@[simp]
theorem example50SeqY_apply_self (n : ℕ) :
    (example50SeqY n) n = WithLp.toLp _ ![(2 : ℝ), 0] :=
  lp.single_apply_self _ _ _

/-- Value of `example50SeqY n` away from coordinate `n`. -/
@[simp]
theorem example50SeqY_apply_ne (n : ℕ) {k : ℕ} (hk : k ≠ n) :
    (example50SeqY n) k = 0 :=
  lp.single_apply_ne _ _ _ hk

/-- Each vector `example50SeqX n` has unit norm in `Example50Space`. -/
@[simp]
theorem norm_example50SeqX (n : ℕ) : ‖example50SeqX n‖ = 1 := by
  dsimp [example50SeqX]
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), example50Summand_norm_eq]
  change (|example50Scale n| ^ ((n : ℝ) + 2) + |example50Scale n| ^ ((n : ℝ) + 2)) ^
    (1 / ((n : ℝ) + 2)) = 1
  rw [abs_of_pos (example50Scale_pos n), example50Scale_rpow_eq]
  norm_num

/-- Each vector `example50SeqZ n` has unit norm in `Example50Space`. -/
@[simp]
theorem norm_example50SeqZ (n : ℕ) : ‖example50SeqZ n‖ = 1 := by
  dsimp [example50SeqZ]
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), example50Summand_norm_eq]
  change (|example50Scale n| ^ ((n : ℝ) + 2) + |-example50Scale n| ^ ((n : ℝ) + 2)) ^
    (1 / ((n : ℝ) + 2)) = 1
  rw [abs_neg, abs_of_pos (example50Scale_pos n), example50Scale_rpow_eq]
  norm_num

/-- Each vector `example50SeqY n` has norm `2` in `Example50Space`. -/
@[simp]
theorem norm_example50SeqY (n : ℕ) : ‖example50SeqY n‖ = 2 := by
  dsimp [example50SeqY]
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), example50Summand_norm_eq]
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [abs_of_pos two_pos, abs_zero, Real.zero_rpow hn, add_zero,
    ← Real.rpow_mul zero_le_two, mul_one_div_cancel hn, Real.rpow_one]

/-- Every term `example50SeqX n` lies in the closed unit ball of `Example50Space`. -/
theorem example50SeqX_mem_closedBall (n : ℕ) :
    example50SeqX n ∈ closedBall (0 : Example50Space) 1 := by
  simp

/-- Every term `example50SeqZ n` lies in the closed unit ball of `Example50Space`. -/
theorem example50SeqZ_mem_closedBall (n : ℕ) :
    example50SeqZ n ∈ closedBall (0 : Example50Space) 1 := by
  simp

/-- Every term `example50SeqY n` lies in `{x : Example50Space | 2 ≤ ‖x‖}`. -/
theorem example50SeqY_mem_target (n : ℕ) :
    example50SeqY n ∈ {x : Example50Space | 2 ≤ ‖x‖} := by
  simp

/-- The set distance between the closed unit ball $\overline{B}_X(0, 1)$ and
$\{x \in X : \|x\| \ge 2\}$ in `Example50Space` equals $1$. -/
theorem setDist_closedBall_example50 :
    setDist (closedBall (0 : Example50Space) 1) {x : Example50Space | 2 ≤ ‖x‖} = 1 := by
  have hA : (closedBall (0 : Example50Space) 1).Nonempty := ⟨0, by simp⟩
  have hB : {x : Example50Space | 2 ≤ ‖x‖}.Nonempty := ⟨example50SeqY 0, example50SeqY_mem_target 0⟩
  apply le_antisymm
  · have hhalf : (2 : ℝ)⁻¹ • example50SeqY 0 ∈ closedBall (0 : Example50Space) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (by positivity), norm_example50SeqY]
      norm_num
    calc setDist (closedBall (0 : Example50Space) 1) {x : Example50Space | 2 ≤ ‖x‖}
        ≤ dist ((2 : ℝ)⁻¹ • example50SeqY 0) (example50SeqY 0) :=
          setDist_le_dist hhalf (example50SeqY_mem_target 0)
      _ = ‖(2 : ℝ)⁻¹ • example50SeqY 0 - example50SeqY 0‖ := dist_eq_norm _ _
      _ = ‖(-(2 : ℝ)⁻¹) • example50SeqY 0‖ := by
          congr 1; rw [neg_smul]; module
      _ = 1 := by
          rw [norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg, norm_example50SeqY]
          norm_num
  · rw [le_setDist_iff hA hB]
    intro x hx y hy
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_ofPred_eq] at hy
    rw [dist_eq_norm_sub']
    linarith [norm_sub_norm_le y x]

private lemma dist_example50SeqX_seqY_eq (n : ℕ) :
    dist (example50SeqX n) (example50SeqY n) =
      ((2 - example50Scale n) ^ ((n : ℝ) + 2) + 1 / 2) ^ (1 / ((n : ℝ) + 2)) := by
  rw [dist_eq_norm]
  have hsub : example50SeqX n - example50SeqY n =
      lp.single 2 n (WithLp.toLp ((n + 2 : ℕ) : ℝ≥0∞)
        ![example50Scale n - 2, example50Scale n]) := by
    dsimp [example50SeqX, example50SeqY, example50Scale]
    rw [← lp.single_sub]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hsub, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), example50Summand_norm_eq]
  have hneg : |example50Scale n - 2| = 2 - example50Scale n := by
    rw [abs_of_neg (by linarith [example50Scale_lt_one n]), neg_sub]
  rw [hneg, abs_of_pos (example50Scale_pos n), example50Scale_rpow_eq]

private lemma dist_example50SeqZ_seqY_eq (n : ℕ) :
    dist (example50SeqZ n) (example50SeqY n) = dist (example50SeqX n) (example50SeqY n) := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsubZ : example50SeqZ n - example50SeqY n =
      lp.single 2 n (WithLp.toLp ((n + 2 : ℕ) : ℝ≥0∞)
        ![example50Scale n - 2, -example50Scale n]) := by
    dsimp [example50SeqZ, example50SeqY, example50Scale]
    rw [← lp.single_sub]
    congr 1
    ext i
    fin_cases i <;> simp
  have hsubX : example50SeqX n - example50SeqY n =
      lp.single 2 n (WithLp.toLp ((n + 2 : ℕ) : ℝ≥0∞)
        ![example50Scale n - 2, example50Scale n]) := by
    dsimp [example50SeqX, example50SeqY, example50Scale]
    rw [← lp.single_sub]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hsubZ, hsubX, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), example50Summand_norm_eq,
    example50Summand_norm_eq, abs_neg]

/-- $\lim_{n \to \infty} \|x_n - y_n\| = 1$. -/
theorem tendsto_dist_example50SeqX_seqY :
    Tendsto (fun n ↦ dist (example50SeqX n) (example50SeqY n)) atTop (𝓝 1) := by
  simp_rw [dist_example50SeqX_seqY_eq]
  have hlow : ∀ n : ℕ, 2 - example50Scale n ≤
      ((2 - example50Scale n) ^ ((n : ℝ) + 2) + 1 / 2) ^ (1 / ((n : ℝ) + 2)) := by
    intro n
    have hbase : 0 ≤ 2 - example50Scale n := by linarith [example50Scale_lt_one n]
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    calc 2 - example50Scale n
        = ((2 - example50Scale n) ^ ((n : ℝ) + 2)) ^ (1 / ((n : ℝ) + 2)) := by
          rw [← Real.rpow_mul hbase, mul_one_div_cancel hn, Real.rpow_one]
      _ ≤ ((2 - example50Scale n) ^ ((n : ℝ) + 2) + 1 / 2) ^ (1 / ((n : ℝ) + 2)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hbase _) (by linarith) (by positivity)
  have hhigh : ∀ n : ℕ,
      ((2 - example50Scale n) ^ ((n : ℝ) + 2) + 1 / 2) ^ (1 / ((n : ℝ) + 2)) ≤
        (2 : ℝ) ^ (1 / ((n : ℝ) + 2)) * (2 - example50Scale n) := by
    intro n
    have hbase1 : 1 ≤ 2 - example50Scale n := by linarith [example50Scale_lt_one n]
    have hbase0 : 0 ≤ 2 - example50Scale n := zero_le_one.trans hbase1
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    have hhalf : (1 / 2 : ℝ) ≤ (2 - example50Scale n) ^ ((n : ℝ) + 2) := by
      calc (1 / 2 : ℝ) ≤ 1 := by norm_num
        _ = (2 - example50Scale n) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (2 - example50Scale n) ^ ((n : ℝ) + 2) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 (by positivity)
    calc ((2 - example50Scale n) ^ ((n : ℝ) + 2) + 1 / 2) ^ (1 / ((n : ℝ) + 2))
        ≤ (2 * (2 - example50Scale n) ^ ((n : ℝ) + 2)) ^ (1 / ((n : ℝ) + 2)) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = (2 : ℝ) ^ (1 / ((n : ℝ) + 2)) *
            ((2 - example50Scale n) ^ ((n : ℝ) + 2)) ^ (1 / ((n : ℝ) + 2)) :=
          Real.mul_rpow zero_le_two (Real.rpow_nonneg hbase0 _)
      _ = (2 : ℝ) ^ (1 / ((n : ℝ) + 2)) * (2 - example50Scale n) := by
          rw [← Real.rpow_mul hbase0, mul_one_div_cancel hn, Real.rpow_one]
  have hlim_low : Tendsto (fun n : ℕ ↦ 2 - example50Scale n) atTop (𝓝 1) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_example50Scale
  have hlim_exp : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have hlim_pow2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (1 / ((n : ℝ) + 2))) atTop (𝓝 1) :=
    ((Real.continuousAt_const_rpow two_pos.ne').tendsto.comp hlim_exp).trans_eq
      (congrArg 𝓝 (Real.rpow_zero 2))
  have hlim_high : Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ (1 / ((n : ℝ) + 2)) * (2 - example50Scale n)) atTop (𝓝 1) := by
    simpa only [mul_one] using hlim_pow2.mul hlim_low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low hlim_high hlow hhigh

/-- $\lim_{n \to \infty} \|z_n - y_n\| = 1$. -/
theorem tendsto_dist_example50SeqZ_seqY :
    Tendsto (fun n ↦ dist (example50SeqZ n) (example50SeqY n)) atTop (𝓝 1) := by
  simp_rw [dist_example50SeqZ_seqY_eq]
  exact tendsto_dist_example50SeqX_seqY

private lemma dist_example50SeqX_seqZ_eq (n : ℕ) :
    dist (example50SeqX n) (example50SeqZ n) = 2 * example50Scale n := by
  rw [dist_eq_norm]
  have hsub : example50SeqX n - example50SeqZ n =
      lp.single 2 n (WithLp.toLp ((n + 2 : ℕ) : ℝ≥0∞) ![0, 2 * example50Scale n]) := by
    dsimp [example50SeqX, example50SeqZ, example50Scale]
    rw [← lp.single_sub]
    congr 1
    ext i
    fin_cases i <;> simp [two_mul]
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [hsub, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), example50Summand_norm_eq,
    abs_zero, Real.zero_rpow hn, zero_add, abs_of_pos (mul_pos two_pos (example50Scale_pos n)),
    ← Real.rpow_mul (mul_pos two_pos (example50Scale_pos n)).le,
    mul_one_div_cancel hn, Real.rpow_one]

/-- $\lim_{n \to \infty} \|x_n - z_n\| = 2$. -/
theorem tendsto_dist_example50SeqX_seqZ :
    Tendsto (fun n ↦ dist (example50SeqX n) (example50SeqZ n)) atTop (𝓝 2) := by
  simp_rw [dist_example50SeqX_seqZ_eq]
  simpa only [mul_one] using tendsto_example50Scale.const_mul 2

end WitnessSequences

section CounterexampleConclusions

/-- The ordered pair $(\overline{B}_X(0, 1), \{x \in X : \|x\| \ge 2\})$ in `Example50Space`
does not satisfy property $BUC$, witnessed by the bounded sequences `example50SeqX` and
`example50SeqZ` together with `example50SeqY`. -/
theorem not_hasBUC_example50 :
    ¬ HasBUC (closedBall (0 : Example50Space) 1) {x : Example50Space | 2 ≤ ‖x‖} := by
  intro hBUC
  have hbx : Bornology.IsBounded (range example50SeqX) :=
    isBounded_closedBall.subset (range_subset_iff.mpr example50SeqX_mem_closedBall)
  have hbz : Bornology.IsBounded (range example50SeqZ) :=
    isBounded_closedBall.subset (range_subset_iff.mpr example50SeqZ_mem_closedBall)
  have hxy : Tendsto (fun n ↦ dist (example50SeqX n) (example50SeqY n)) atTop
      (𝓝 (setDist (closedBall (0 : Example50Space) 1) {x : Example50Space | 2 ≤ ‖x‖})) := by
    rw [setDist_closedBall_example50]
    exact tendsto_dist_example50SeqX_seqY
  have hzy : Tendsto (fun n ↦ dist (example50SeqZ n) (example50SeqY n)) atTop
      (𝓝 (setDist (closedBall (0 : Example50Space) 1) {x : Example50Space | 2 ≤ ‖x‖})) := by
    rw [setDist_closedBall_example50]
    exact tendsto_dist_example50SeqZ_seqY
  have hxz0 := hBUC.2.2 example50SeqX example50SeqZ example50SeqY
    example50SeqX_mem_closedBall example50SeqZ_mem_closedBall example50SeqY_mem_target
    hbx hbz hxy hzy
  have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_dist_example50SeqX_seqZ hxz0
  norm_num at h20

/-- The ordered pair $(\overline{B}_X(0, 1), \{x \in X : \|x\| \ge 2\})$ in `Example50Space`
does not satisfy property $UC$. -/
theorem not_hasUC_example50 :
    ¬ HasUC (closedBall (0 : Example50Space) 1) {x : Example50Space | 2 ≤ ‖x‖} :=
  fun hUC ↦ not_hasBUC_example50 hUC.hasBUC

private lemma midpoint_example50SeqX_seqZ_eq (n : ℕ) :
    (2 : ℝ)⁻¹ • (example50SeqX n + example50SeqZ n) =
      lp.single 2 n (WithLp.toLp ((n + 2 : ℕ) : ℝ≥0∞) ![example50Scale n, 0]) := by
  dsimp [example50SeqX, example50SeqZ, example50Scale]
  rw [← lp.single_add, ← lp.single_smul]
  congr 1
  ext i
  fin_cases i
  · simp; ring
  · simp

private lemma norm_midpoint_example50SeqX_seqZ (n : ℕ) :
    ‖(2 : ℝ)⁻¹ • (example50SeqX n + example50SeqZ n)‖ = example50Scale n := by
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [midpoint_example50SeqX_seqZ_eq, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
    example50Summand_norm_eq, abs_zero, Real.zero_rpow hn, add_zero,
    abs_of_pos (example50Scale_pos n),
    ← Real.rpow_mul (example50Scale_pos n).le, mul_one_div_cancel hn, Real.rpow_one]

/-- `Example50Space` is not a uniformly convex Banach space: the midpoints of `example50SeqX n`
and `example50SeqZ n` have norms $2^{-1/(n+2)} \to 1$ while $\|x_n - z_n\| \to 2$. -/
theorem not_uniformConvexSpace_example50 : ¬ UniformConvexSpace Example50Space := by
  intro huc
  obtain ⟨δ, hδ, hmid⟩ :=
    (uniformConvexSpace_iff_exists_midpoint_lt.mp huc) 1 ⟨zero_lt_one, by norm_num⟩
  have hev_sep : ∀ᶠ n : ℕ in atTop, 1 ≤ ‖example50SeqX n - example50SeqZ n‖ := by
    have hlt :=
      tendsto_dist_example50SeqX_seqZ.eventually (eventually_gt_nhds (by norm_num : (1 : ℝ) < 2))
    refine hlt.mono fun n hn ↦ ?_
    rw [dist_eq_norm] at hn
    exact hn.le
  have hev_bound : ∀ᶠ n : ℕ in atTop, example50Scale n ≤ 1 - δ := by
    refine hev_sep.mono fun n hsep ↦ ?_
    rw [← norm_midpoint_example50SeqX_seqZ]
    exact (hmid (norm_example50SeqX n).le (norm_example50SeqZ n).le hsep).le
  have hle : 1 ≤ 1 - δ := le_of_tendsto tendsto_example50Scale hev_bound
  linarith

/-- The closed unit ball $\overline{B}_X(0, 1)$ of `Example50Space` is not uniformly convex about
any gauge function $\phi : X \to \mathbb{R} \to \mathbb{R}$: on the bounded set of midpoints
$m_n = \frac{1}{2}(x_n + z_n)$, any positive-property gauge satisfies $\phi(m_n, 1) \ge \delta > 0$,
whereas for large $n$ we have $\|x_n - z_n\| \ge 1$ and $B(m_n, \delta)$ escapes the unit ball. -/
theorem not_exists_isUniformlyConvexSetAbout_closedBall_example50 :
    ¬ ∃ φ : Example50Space → ℝ → ℝ,
      IsUniformlyConvexSetAbout (closedBall (0 : Example50Space) 1) φ := by
  rintro ⟨φ, hpos, hball⟩
  let m : ℕ → Example50Space := fun n ↦ (2 : ℝ)⁻¹ • (example50SeqX n + example50SeqZ n)
  have hm_mem : ∀ n : ℕ, m n ∈ closedBall (0 : Example50Space) 1 := by
    intro n
    rw [mem_closedBall_zero_iff]
    dsimp [m]
    rw [norm_midpoint_example50SeqX_seqZ]
    exact (example50Scale_lt_one n).le
  have hm_sub : range m ⊆ closedBall (0 : Example50Space) 1 :=
    range_subset_iff.mpr hm_mem
  have hm_bdd : Bornology.IsBounded (range m) :=
    isBounded_closedBall.subset hm_sub
  obtain ⟨δ, hδ, hφ⟩ := hpos.2 (range m) hm_sub hm_bdd 1 zero_lt_one
  have hev_sep : ∀ᶠ n : ℕ in atTop, 1 ≤ ‖example50SeqX n - example50SeqZ n‖ := by
    have hlt :=
      tendsto_dist_example50SeqX_seqZ.eventually (eventually_gt_nhds (by norm_num : (1 : ℝ) < 2))
    refine hlt.mono fun n hn ↦ ?_
    rw [dist_eq_norm] at hn
    exact hn.le
  have hev_le : ∀ᶠ n : ℕ in atTop, example50Scale n + δ / 2 ≤ 1 := by
    refine hev_sep.mono fun n hsep ↦ ?_
    have hφ_n : δ ≤ φ (m n) 1 := hφ (m n) (mem_range_self n) 1 le_rfl
    have hsub_n : ball (m n) (φ (m n) 1) ⊆ closedBall (0 : Example50Space) 1 :=
      (hball 1 zero_lt_one (example50SeqX n) (example50SeqX_mem_closedBall n)
        (example50SeqZ n) (example50SeqZ_mem_closedBall n) hsep).2
    have ha_pos : 0 < example50Scale n := example50Scale_pos n
    let c : ℝ := 1 + (δ / 2) / example50Scale n
    have hc_pos : 0 < c := by dsimp [c]; positivity
    let w : Example50Space := c • m n
    have hw_dist : dist w (m n) < φ (m n) 1 := by
      have hw_norm_sub : dist w (m n) = δ / 2 := by
        rw [dist_eq_norm]
        have hw_sub : w - m n = ((δ / 2) / example50Scale n) • m n := by
          dsimp [w, c]
          rw [add_smul, one_smul, add_sub_cancel_left]
        rw [hw_sub, norm_smul_of_nonneg (by positivity)]
        dsimp [m]
        rw [norm_midpoint_example50SeqX_seqZ, div_mul_cancel₀ _ ha_pos.ne']
      linarith [hδ, hφ_n]
    have hw_ball : w ∈ closedBall (0 : Example50Space) 1 := hsub_n (mem_ball.mpr hw_dist)
    rw [mem_closedBall_zero_iff] at hw_ball
    have hw_norm : ‖w‖ = example50Scale n + δ / 2 := by
      dsimp [w, m]
      rw [norm_smul_of_nonneg hc_pos.le, norm_midpoint_example50SeqX_seqZ]
      dsimp [c]
      rw [add_mul, one_mul, div_mul_cancel₀ _ ha_pos.ne']
    linarith
  have hlim_plus : Tendsto (fun n : ℕ ↦ example50Scale n + δ / 2) atTop (𝓝 (1 + δ / 2)) :=
    tendsto_example50Scale.add_const (δ / 2)
  have h1 : 1 + δ / 2 ≤ 1 := le_of_tendsto hlim_plus hev_le
  linarith

end CounterexampleConclusions

end Papers.arxiv_2303_05850
