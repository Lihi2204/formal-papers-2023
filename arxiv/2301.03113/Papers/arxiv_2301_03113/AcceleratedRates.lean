module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Yang Luo, "Randomized
   Block-Coordinate Optimistic Gradient Algorithms for Root-Finding Problems", arXiv:2301.03113v5,
   https://arxiv.org/abs/2301.03113v5, DOI: https://doi.org/10.1287/moor.2024.0414. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03113.Basic
public import Papers.arxiv_2301_03113.AcceleratedKey

import PaperLib.Analysis.FormalizedPaper.FejerMonotone
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Accelerated Summable Bounds and $O(1/k^2)$ / $o(1/k^2)$ Convergence Rates for ARCOG

This module establishes the third and fourth summable bounds, auxiliary conditional-expectation
recurrences with summable additive noise, and the $\mathcal{O}(1/k^2)$ and $o(1/k^2)$ last-iterate
convergence rates in expectation for the Accelerated Randomized Block-Coordinate Optimistic
Gradient (ARCOG) algorithm of Quoc Tran-Dinh and Yang Luo, *Randomized Block-Coordinate Optimistic
Gradient Algorithms for Root-Finding Problems* (`arXiv:2301.03113v5`,
DOI `10.1287/moor.2024.0414`).

## Main declarations

- **Auxiliary residual-step combination and recurrence**: `arcogAuxVec`, `arcogAuxVec_def`,
  `arcogAuxVec_self`, `arcog_condExp_auxVec_le`, `arcog_auxVec_bound`, `arcog_sum_auxVec_le`,
  `arcog_summable_auxVec`, `arcog_summable_aux_noise`.
- **Third summable bound (weighted expected squared residual)**: `arcog_sum_residual_le`,
  `arcog_summable_residual`, `arcog_tsum_residual_le`.
- **Step-difference recurrence and fourth summable bound**: `arcog_condExp_step_sq_le`,
  `arcog_step_and_grad_diff_bound`, `arcog_summable_grad_diff`, `arcog_tsum_grad_diff_le`,
  `arcog_summable_step_noise`.
- **Last-iterate $\mathcal{O}(1/k^2)$ and $o(1/k^2)$ convergence rates**: `arcog_rate_step_bigO`,
  `arcog_rate_residual_bigO`, `arcog_rate_step_littleO`, `arcog_rate_residual_littleO`.

## Source correspondence

Anchored to `ARBC_Method_AcceptedVersion.tex`
(`arXiv:2301.03113v5`, DOI `10.1287/moor.2024.0414`):
- , ,
  , : `arcogAuxVec`,
  `arcog_condExp_auxVec_le`, `arcog_auxVec_bound`, `arcog_sum_auxVec_le`, `arcog_summable_auxVec`,
  `arcog_summable_aux_noise`.
-  and third line of :
  `arcog_sum_residual_le`, `arcog_summable_residual`, `arcog_tsum_residual_le`.
- , , and fourth line of
  : `arcog_condExp_step_sq_le`, `arcog_step_and_grad_diff_bound`,
  `arcog_summable_grad_diff`, `arcog_tsum_grad_diff_le`, `arcog_summable_step_noise`.
- : `arcog_rate_step_bigO`, `arcog_rate_residual_bigO`
  (retaining the $1/\omega^2$ factor on $C_0$), `arcog_rate_step_littleO`,
  `arcog_rate_residual_littleO`. See `Papers/arxiv_2301_03113/README.md`.
-/

public section

namespace Papers.arxiv_2301_03113

open scoped InnerProductSpace MeasureTheory

/-! ### Auxiliary Residual-Step Combination -/

section AuxVec

variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- Auxiliary residual-step combination
$x - x_{\mathrm{prev}} + \omega \eta_{k-1} G x_{\mathrm{prev}}$ used in the accelerated
convergence-rate analysis of ARCOG. -/
noncomputable def arcogAuxVec (G : PiLp 2 E → PiLp 2 E) (ω ν : ℝ) (k : ℕ)
    (x xPrev : PiLp 2 E) : PiLp 2 E :=
  x - xPrev + (ω * arcogEtaPrev ν k) • G xPrev

/-- Definitional equality for `arcogAuxVec`. -/
theorem arcogAuxVec_def (G : PiLp 2 E → PiLp 2 E) (ω ν : ℝ) (k : ℕ)
    (x xPrev : PiLp 2 E) :
    arcogAuxVec G ω ν k x xPrev = x - xPrev + (ω * arcogEtaPrev ν k) • G xPrev :=
  by rfl

/-- Evaluation of `arcogAuxVec` when both iterate arguments coincide (`x = xPrev`). -/
@[simp, grind =]
theorem arcogAuxVec_self (G : PiLp 2 E → PiLp 2 E) (ω ν : ℝ) (k : ℕ) (x : PiLp 2 E) :
    arcogAuxVec G ω ν k x x = (ω * arcogEtaPrev ν k) • G x := by
  simp only [arcogAuxVec_def, sub_self, zero_add]

end AuxVec

/-! ### Deterministic Inner-Product and Sequence Helpers -/

section DetHelpers

private lemma convex_norm_sq_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (v w : H) :
    ‖a • v + (1 - a) • w‖ ^ 2 ≤ a * ‖v‖ ^ 2 + (1 - a) * ‖w‖ ^ 2 := by
  have hDiff : a * ‖v‖ ^ 2 + (1 - a) * ‖w‖ ^ 2 - ‖a • v + (1 - a) • w‖ ^ 2 =
      a * (1 - a) * ‖v - w‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  linarith [mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha1)) (sq_nonneg ‖v - w‖)]

private lemma norm_sub_sq_le_young {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : ℝ} (hc : 0 < c) (a b : H) :
    ‖a - b‖ ^ 2 ≤ (1 + c) * ‖a‖ ^ 2 + (1 + 1 / c) * ‖b‖ ^ 2 := by
  have hSq : 0 ≤ ‖c • a + b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left] at hSq
  simp only [conj_trivial] at hSq
  have hDiv := div_nonneg hSq hc.le
  have hEq : (c ^ 2 * ‖a‖ ^ 2 + 2 * (c * ⟪a, b⟫_ℝ) + ‖b‖ ^ 2) / c =
      c * ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + (1 / c) * ‖b‖ ^ 2 := by field_simp [hc.ne']
  rw [norm_sub_sq_real]
  linarith

private lemma aux_noise_nonneg {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {p : ι → ℝ} {ν ω : ℝ}
    (hp : ∀ i, 0 < p i) (hpSum : ∑ i, p i = 1) (hν : 3 < ν) (k : ℕ)
    (G : PiLp 2 E → PiLp 2 E) (u v : PiLp 2 E) :
    0 ≤ 4 * (ν - 1) * ((k : ℝ) + ν) * ‖u - v‖ ^ 2 +
      ω ^ 2 * ((k : ℝ) + ν) ^ 2 *
        ∑ i : ι, ((1 - p i) / p i) * ‖arcogEta ν k • G u i - arcogTheta ν k • G v i‖ ^ 2 := by
  refine add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (sq_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_))
  have hpiLe : p i ≤ 1 := hpSum ▸ Finset.single_le_sum (fun j _ ↦ (hp j).le) (Finset.mem_univ i)
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hpiLe) (hp i).le) (sq_nonneg _)

private lemma step_noise_nonneg {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {p : ι → ℝ} {ν ω : ℝ}
    (hp : ∀ i, 0 < p i) (hν : 0 < ν) (k : ℕ) (G : PiLp 2 E → PiLp 2 E) (u v : PiLp 2 E) :
    0 ≤ (ω ^ 2 * ν * ((k : ℝ) + 1) / 2) * ‖G u‖ ^ 2 +
      ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∑ i : ι, (ω ^ 2 / p i) * ‖arcogEta ν k • G u i - arcogTheta ν k • G v i‖ ^ 2 :=
  add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (sq_nonneg ω) (hp i).le) (sq_nonneg _)))

private lemma block_variance_identity {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hpSum : ∑ i, p i = 1) (ω : ℝ) (z d u : PiLp 2 E) :
    ∑ i : ι, p i * ‖z - (ω / p i) • blockProj i d - u‖ ^ 2 =
      ‖z - ω • d - u‖ ^ 2 + ω ^ 2 * ∑ i : ι, ((1 - p i) / p i) * ‖d i‖ ^ 2 := by
  have hterm : ∀ i : ι, p i * ‖z - (ω / p i) • blockProj i d - u‖ ^ 2 =
      p i * ‖z - u‖ ^ 2 - 2 * ω * ⟪(z - u) i, d i⟫_ℝ + (ω ^ 2 / p i) * ‖d i‖ ^ 2 := fun i ↦ by
    rw [show z - (ω / p i) • blockProj i d - u = (z - u) - (ω / p i) • blockProj i d by abel,
      norm_sub_sq_real, inner_smul_right, inner_blockProj_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, norm_blockProj_sq]
    field_simp [(hp i).ne']
  have hNorm : ‖z - ω • d - u‖ ^ 2 =
      ‖z - u‖ ^ 2 - 2 * ω * (∑ i : ι, ⟪(z - u) i, d i⟫_ℝ) + ω ^ 2 * ∑ i : ι, ‖d i‖ ^ 2 := by
    rw [show z - ω • d - u = (z - u) - ω • d by abel, norm_sub_sq_real, inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2 E d]
    ring
  have hVar : ∑ i : ι, (ω ^ 2 / p i) * ‖d i‖ ^ 2 =
      ω ^ 2 * ∑ i : ι, ‖d i‖ ^ 2 + ω ^ 2 * ∑ i : ι, ((1 - p i) / p i) * ‖d i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [(hp i).ne']; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hpSum, one_mul, hVar, hNorm]; ring

private lemma auxVec_one_step_det {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {G : PiLp 2 E → PiLp 2 E} {p : ι → ℝ} {ω ν : ℝ}
    (hp : ∀ i, 0 < p i) (hpSum : ∑ i, p i = 1) (hν : 3 < ν) (k : ℕ) (x xPrev : PiLp 2 E) :
    ((k : ℝ) + ν) ^ 2 *
        ∑ i : ι, p i *
          ‖arcogAuxVec G ω ν (k + 1)
            (x + arcogTheta ν k • (x - xPrev) -
              (ω / p i) • blockProj i (arcogEta ν k • G x - arcogTheta ν k • G xPrev)) x‖ ^ 2 ≤
      ((k : ℝ) + ν - 1) ^ 2 * ‖arcogAuxVec G ω ν k x xPrev‖ ^ 2 -
        ((ν - 3) * ((k : ℝ) + ν) + 1) * ‖arcogAuxVec G ω ν k x xPrev‖ ^ 2 +
        4 * (ν - 1) * ((k : ℝ) + ν) * ‖x - xPrev‖ ^ 2 +
        ω ^ 2 * ((k : ℝ) + ν) ^ 2 *
          ∑ i : ι, ((1 - p i) / p i) * ‖arcogEta ν k • G x i - arcogTheta ν k • G xPrev i‖ ^ 2 := by
  have hνPos : 0 < ν := by linarith
  set θ := arcogTheta ν k; set η := arcogEta ν k; set ηP := arcogEtaPrev ν k
  set z := x + θ • (x - xPrev); set d := η • G x - θ • G xPrev; set u := x - (ω * η) • G x
  have hηPPos : 0 < ηP := arcogEtaPrev_pos hνPos k
  have hRatioPos : 0 < θ / ηP := arcog_theta_div_etaPrev_pos hνPos k
  have hRatioLt : θ / ηP < 1 := arcog_theta_div_etaPrev_lt_one (by linarith) k
  have hDiffPos : 0 < ηP - θ := sub_pos.mpr ((div_lt_one hηPPos).mp hRatioLt)
  have hVar : ∑ i : ι, p i * ‖arcogAuxVec G ω ν (k + 1) (z - (ω / p i) • blockProj i d) x‖ ^ 2 =
      ‖z - ω • d - u‖ ^ 2 +
        ω ^ 2 * ∑ i : ι, ((1 - p i) / p i) * ‖η • G x i - θ • G xPrev i‖ ^ 2 := by
    have hRew : ∀ i : ι, arcogAuxVec G ω ν (k + 1) (z - (ω / p i) • blockProj i d) x =
        z - (ω / p i) • blockProj i d - u := fun i ↦ by
      rw [arcogAuxVec_def, arcogEtaPrev_succ]; simp only [u]; abel
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hRew i], block_variance_identity hp hpSum ω z d u]
    simp only [d, PiLp.sub_apply, PiLp.smul_apply]
  have hConvEq : z - ω • d - u = (θ / ηP) • arcogAuxVec G ω ν k x xPrev +
      (1 - θ / ηP) • ((θ * (1 - ηP) / (ηP - θ)) • (xPrev - x)) := by
    rw [show z - ω • d - u = θ • (x - xPrev) + (ω * θ) • G xPrev by
        simp only [z, d, u, smul_sub, smul_smul]; abel,
      arcogAuxVec_def, smul_add, smul_smul, show (θ / ηP) * (ω * ηP) = ω * θ by
        field_simp [hηPPos.ne'], smul_smul, show xPrev - x = -(x - xPrev) by abel, smul_neg,
      add_right_comm, ← sub_eq_add_neg, ← sub_smul,
      show θ / ηP - (1 - θ / ηP) * (θ * (1 - ηP) / (ηP - θ)) = θ by
        field_simp [hηPPos.ne', hDiffPos.ne']; ring]
  have hBarLe : ‖z - ω • d - u‖ ^ 2 ≤
      (((k : ℝ) + 1) / ((k : ℝ) + ν)) * ‖arcogAuxVec G ω ν k x xPrev‖ ^ 2 +
        (4 * (ν - 1) / ((k : ℝ) + ν)) * ‖x - xPrev‖ ^ 2 := by
    rw [hConvEq]
    have h1 := convex_norm_sq_real hRatioPos.le hRatioLt.le (arcogAuxVec G ω ν k x xPrev)
      ((θ * (1 - ηP) / (ηP - θ)) • (xPrev - x))
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev, ← mul_assoc] at h1
    linarith [mul_le_mul_of_nonneg_right (arcog_theta_div_etaPrev_le hνPos k)
        (sq_nonneg ‖arcogAuxVec G ω ν k x xPrev‖),
      mul_le_mul_of_nonneg_right (arcog_convex_coeff_bound hν k) (sq_nonneg ‖x - xPrev‖)]
  have hMul := mul_le_mul_of_nonneg_left
    (show ∑ i : ι, p i * ‖arcogAuxVec G ω ν (k + 1) (z - (ω / p i) • blockProj i d) x‖ ^ 2 ≤
        (((k : ℝ) + 1) / ((k : ℝ) + ν)) * ‖arcogAuxVec G ω ν k x xPrev‖ ^ 2 +
          (4 * (ν - 1) / ((k : ℝ) + ν)) * ‖x - xPrev‖ ^ 2 +
          ω ^ 2 * ∑ i : ι, ((1 - p i) / p i) * ‖η • G x i - θ • G xPrev i‖ ^ 2 by
      rw [hVar]; linarith) (sq_nonneg ((k : ℝ) + ν))
  have hknNe : (k : ℝ) + ν ≠ 0 := by positivity
  rw [mul_add, mul_add, ← mul_assoc,
    show ((k : ℝ) + ν) ^ 2 * (((k : ℝ) + 1) / ((k : ℝ) + ν)) =
      ((k : ℝ) + ν - 1) ^ 2 - ((ν - 3) * ((k : ℝ) + ν) + 1) by field_simp [hknNe]; ring,
    ← mul_assoc,
    show ((k : ℝ) + ν) ^ 2 * (4 * (ν - 1) / ((k : ℝ) + ν)) =
      4 * (ν - 1) * ((k : ℝ) + ν) by field_simp [hknNe]] at hMul
  linarith

private lemma step_sq_one_step_det {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {G : PiLp 2 E → PiLp 2 E} {βBar p : ι → ℝ} {ω ν : ℝ}
    (hG : IsWeightedCocoercive G βBar) (hp : ∀ i, 0 < p i) (hpSum : ∑ i, p i = 1)
    (hν : 0 < ν) (hω : 0 ≤ ω) (k : ℕ) (x xPrev : PiLp 2 E) :
    ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∑ i : ι, p i *
          ‖x + arcogTheta ν k • (x - xPrev) -
            (ω / p i) • blockProj i (arcogEta ν k • G x - arcogTheta ν k • G xPrev) - x‖ ^ 2 ≤
      ((k : ℝ) + 2 * ν + 1) ^ 2 * ‖x - xPrev‖ ^ 2 -
        2 * ν * ((k : ℝ) + 2 * ν + 1) * ‖x - xPrev‖ ^ 2 -
        2 * ω * ((k : ℝ) + 1) ^ 2 * ∑ i : ι, βBar i * ‖G x i - G xPrev i‖ ^ 2 +
        (ω ^ 2 * ν * ((k : ℝ) + 1) / 2) * ‖G x‖ ^ 2 +
        ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ∑ i : ι, (ω ^ 2 / p i) * ‖arcogEta ν k • G x i - arcogTheta ν k • G xPrev i‖ ^ 2 := by
  set θ := arcogTheta ν k; set η := arcogEta ν k
  set d := η • G x - θ • G xPrev; set v := x - xPrev
  obtain ⟨hId1, hId2, hId3⟩ := arcog_step_e_identities hν k
  have hEtaSubTheta : 0 ≤ θ * (η - θ) := by
    have hDenPos : 0 < ((k : ℝ) + 2 * ν + 2) ^ 2 := by positivity
    nlinarith [show (0 : ℝ) < ν * ((k : ℝ) + 1) by positivity]
  have hAvg :
      ∑ i : ι, p i * ‖x + θ • v - (ω / p i) • blockProj i d - x‖ ^ 2 =
        θ ^ 2 * ‖v‖ ^ 2 - 2 * ω * θ * ⟪v, d⟫_ℝ +
          ∑ i : ι, (ω ^ 2 / p i) * ‖η • G x i - θ • G xPrev i‖ ^ 2 := by
    have hterm : ∀ i : ι, p i * ‖x + θ • v - (ω / p i) • blockProj i d - x‖ ^ 2 =
        p i * (θ ^ 2 * ‖v‖ ^ 2) - 2 * ω * θ * ⟪v i, d i⟫_ℝ +
          (ω ^ 2 / p i) * ‖η • G x i - θ • G xPrev i‖ ^ 2 := by
      intro i
      have hEq : x + θ • v - (ω / p i) • blockProj i d - x =
          θ • v - (ω / p i) • blockProj i d := by abel
      have hdi : d i = η • G x i - θ • G xPrev i := by
        simp only [d, PiLp.sub_apply, PiLp.smul_apply]
      rw [hEq, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, norm_blockProj_sq, inner_smul_left, inner_smul_right,
        inner_blockProj_right, hdi]
      simp only [conj_trivial]; field_simp [(hp i).ne']
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hpSum, one_mul, PiLp.inner_apply]
  have hInnerSplit : ⟪v, d⟫_ℝ = θ * ⟪G x - G xPrev, v⟫_ℝ + (η - θ) * ⟪G x, v⟫_ℝ := by
    have hDecomp : d = θ • (G x - G xPrev) + (η - θ) • G x := by
      simp only [d, smul_sub, sub_smul]; abel
    rw [hDecomp, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm v (G x - G xPrev), real_inner_comm v (G x)]
  have hCo := mul_le_mul_of_nonneg_left ((isWeightedCocoercive_iff.mp hG) x xPrev)
    (show (0 : ℝ) ≤ 2 * ω * θ ^ 2 by positivity)
  have hYoung : -2 * ω * θ * (η - θ) * ⟪G x, v⟫_ℝ ≤
      (ω ^ 2 * (θ * (η - θ)) / 2) * ‖G x‖ ^ 2 + 2 * (θ * (η - θ)) * ‖v‖ ^ 2 := by
    have hSq : 0 ≤ ‖ω • G x + (2 : ℝ) • v‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right] at hSq
    simp only [conj_trivial] at hSq
    linarith [mul_le_mul_of_nonneg_left
      (show -2 * ω * ⟪G x, v⟫_ℝ ≤ (ω ^ 2 / 2) * ‖G x‖ ^ 2 + 2 * ‖v‖ ^ 2 by linarith) hEtaSubTheta]
  have hScaled := mul_le_mul_of_nonneg_left
    (show ∑ i : ι, p i * ‖x + θ • v - (ω / p i) • blockProj i d - x‖ ^ 2 ≤
        (θ ^ 2 + 2 * θ * (η - θ)) * ‖v‖ ^ 2 + (ω ^ 2 * (θ * (η - θ)) / 2) * ‖G x‖ ^ 2 -
          2 * ω * θ ^ 2 * ∑ i : ι, βBar i * ‖G x i - G xPrev i‖ ^ 2 +
          ∑ i : ι, (ω ^ 2 / p i) * ‖η • G x i - θ • G xPrev i‖ ^ 2 by
      rw [hAvg, hInnerSplit]; linarith) (sq_nonneg ((k : ℝ) + 2 * ν + 2))
  rw [mul_add, mul_sub, mul_add,
    show ((k : ℝ) + 2 * ν + 2) ^ 2 * ((θ ^ 2 + 2 * θ * (η - θ)) * ‖v‖ ^ 2) =
      ((k : ℝ) + 2 * ν + 1) ^ 2 * ‖v‖ ^ 2 - 2 * ν * ((k : ℝ) + 2 * ν + 1) * ‖v‖ ^ 2 by
        rw [← mul_assoc, hId1]; ring,
    show ((k : ℝ) + 2 * ν + 2) ^ 2 * ((ω ^ 2 * (θ * (η - θ)) / 2) * ‖G x‖ ^ 2) =
      (ω ^ 2 * ν * ((k : ℝ) + 1) / 2) * ‖G x‖ ^ 2 by
        rw [← mul_assoc, show ((k : ℝ) + 2 * ν + 2) ^ 2 * (ω ^ 2 * (θ * (η - θ)) / 2) =
          ω ^ 2 * (((k : ℝ) + 2 * ν + 2) ^ 2 * (θ * (η - θ))) / 2 by ring, hId2]; ring,
    show ((k : ℝ) + 2 * ν + 2) ^ 2 *
        (2 * ω * θ ^ 2 * ∑ i : ι, βBar i * ‖G x i - G xPrev i‖ ^ 2) =
      2 * ω * ((k : ℝ) + 1) ^ 2 * ∑ i : ι, βBar i * ‖G x i - G xPrev i‖ ^ 2 by
        rw [← mul_assoc, show ((k : ℝ) + 2 * ν + 2) ^ 2 * (2 * ω * θ ^ 2) =
          2 * ω * (((k : ℝ) + 2 * ν + 2) ^ 2 * θ ^ 2) by ring, hId3]] at hScaled
  linarith

private lemma tendsto_zero_of_tendsto_of_summable_div {u : ℕ → ℝ} {c L : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hc : 0 < c) (hLim : Filter.Tendsto u Filter.atTop (nhds L))
    (hSum : Summable (fun k : ℕ ↦ u k / ((k : ℝ) + c))) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  suffices hEq : L = 0 by rwa [hEq] at hLim
  by_contra hNe
  have hLPos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hLim hu) (Ne.symm hNe)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hLim.eventually (Ici_mem_nhds (half_lt_self hLPos)))
  let M : ℕ := max N (max (Nat.ceil c) 1)
  have hBound : ∀ k : ℕ,
      (L / 4) * ((k + M : ℕ) : ℝ)⁻¹ ≤ u (k + M) / (((k + M : ℕ) : ℝ) + c) := fun k ↦ by
    have hkN : N ≤ k + M := le_trans (le_max_left _ _) (Nat.le_add_left M k)
    have hkC : c ≤ ((k + M : ℕ) : ℝ) := (Nat.le_ceil c).trans (Nat.cast_le.mpr
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_add_left M k)))
    have hkPos : (0 : ℝ) < ((k + M : ℕ) : ℝ) := Nat.cast_pos.mpr
      (lt_of_lt_of_le zero_lt_one (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (Nat.le_add_left M k)))
    have hDenPos : (0 : ℝ) < ((k + M : ℕ) : ℝ) + c := by linarith
    calc (L / 4) * ((k + M : ℕ) : ℝ)⁻¹
        = (L / 2) / (2 * ((k + M : ℕ) : ℝ)) := by field_simp [hkPos.ne']; ring
      _ ≤ (L / 2) / (((k + M : ℕ) : ℝ) + c) :=
          div_le_div_of_nonneg_left (by positivity) hDenPos (by linarith)
      _ ≤ u (k + M) / (((k + M : ℕ) : ℝ) + c) :=
          div_le_div_of_nonneg_right (hN (k + M) hkN) hDenPos.le
  have hInvShift := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hBound
    (hSum.comp_injective (add_left_injective M))
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff M).mp
    ((hInvShift.mul_left (4 / L)).congr fun k ↦ by field_simp [hLPos.ne']))

private lemma tendsto_zero_of_quasi_fejer_summable_div {u ε : ℕ → ℝ} {c : ℝ}
    (hu : ∀ m, 0 ≤ u m) (hε : ∀ k, 0 ≤ ε k) (hc : 0 < c)
    (hRec : ∀ k, u (k + 1) ≤ u k - 0 + ε k) (hSumε : Summable ε)
    (hSumDiv : Summable (fun k : ℕ ↦ u k / ((k : ℝ) + c))) :
    Filter.Tendsto (fun k : ℕ ↦ u (k + 1)) Filter.atTop (nhds 0) := by
  obtain ⟨_, _, _, _, hLim⟩ := quasi_fejer_additive hu (fun _ ↦ le_rfl) hε hRec hSumε
  exact (tendsto_zero_of_tendsto_of_summable_div hu hc hLim hSumDiv).comp
    (Filter.tendsto_add_atTop_nat 1)

end DetHelpers

/-! ### Conditional-Expectation Recurrences for `arcogAuxVec` and Step Differences -/

section CondExpRecurrences

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}

/-- Conditional-expectation recurrence for the weighted squared norm of `arcogAuxVec` under
the standard ARCOG schedule with $\nu > 3$. -/
theorem arcog_condExp_auxVec_le {G : PiLp 2 E → PiLp 2 E} {p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hν : 3 < ν) (k : ℕ) :
    μ[fun ω' ↦ ((k : ℝ) + ν) ^ 2 *
          ‖arcogAuxVec G ω ν (k + 1)
            (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') (k + 1))
            (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω' ↦
        ((k : ℝ) + ν - 1) ^ 2 *
            ‖arcogAuxVec G ω ν k
              (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k)
              (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k)‖ ^ 2 -
          ((ν - 3) * ((k : ℝ) + ν) + 1) *
            ‖arcogAuxVec G ω ν k
              (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k)
              (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k)‖ ^ 2 +
          4 * (ν - 1) * ((k : ℝ) + ν) *
            ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
              arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k‖ ^ 2 +
          ω ^ 2 * ((k : ℝ) + ν) ^ 2 *
            ∑ i : ι, ((1 - p i) / p i) *
              ‖arcogEta ν k •
                  G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                    (fun j ↦ iSeq j ω') k) i -
                arcogTheta ν k •
                  G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                    (fun j ↦ iSeq j ω') k) i‖ ^ 2 := by
  obtain ⟨hPair, hhPair⟩ :=
    exists_hist_arcogPair G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ iSeq k
  let f : (Fin k → ι) → ι → ℝ := fun v i ↦
    let st := hPair v
    ((k : ℝ) + ν) ^ 2 *
      ‖arcogAuxVec G ω ν (k + 1)
        (st.1 + arcogTheta ν k • (st.1 - st.2) -
          (ω / p i) • blockProj i (arcogEta ν k • G st.1 - arcogTheta ν k • G st.2)) st.1‖ ^ 2
  have hFunEq :
      (fun ω' ↦ ((k : ℝ) + ν) ^ 2 *
          ‖arcogAuxVec G ω ν (k + 1)
            (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') (k + 1))
            (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k)‖ ^ 2) =
        fun ω' ↦ f (histMap iSeq k ω') (iSeq k ω') := by
    ext ω'; simp only [f, arcogSeq_succ, blockProj_sub, blockProj_smul, arcogSeq_def,
      arcogPrev_def, hhPair ω']
  rw [hFunEq]
  refine (hSamp.condExp_step_eq_sum k f).le.trans (Filter.Eventually.of_forall fun ω' ↦ ?_)
  set xk := arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k
  set xPk := arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k
  have hSumEq : ∑ i : ι, p i * f (histMap iSeq k ω') i =
      ((k : ℝ) + ν) ^ 2 * ∑ i : ι, p i * ‖arcogAuxVec G ω ν (k + 1)
        (xk + arcogTheta ν k • (xk - xPk) -
          (ω / p i) • blockProj i (arcogEta ν k • G xk - arcogTheta ν k • G xPk)) xk‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, xk, xPk, arcogSeq_def, arcogPrev_def, hhPair ω']; ring
  dsimp only; rw [hSumEq]
  exact auxVec_one_step_det (G := G) (ω := ω) hSamp.pos hSamp.sum_eq_one hν k xk xPk

/-- Conditional-expectation recurrence for the weighted squared step difference
$(k + 2\nu + 2)^2 \|x^{k+1} - x^k\|^2$ under weighted cocoercivity and the standard ARCOG
schedule. -/
theorem arcog_condExp_step_sq_le {G : PiLp 2 E → PiLp 2 E} {βBar p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hν : 0 < ν) (hω : 0 ≤ ω) (k : ℕ) :
    μ[fun ω' ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') (k + 1) -
            arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω' ↦
        ((k : ℝ) + 2 * ν + 1) ^ 2 *
            ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
              arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k‖ ^ 2 -
          2 * ν * ((k : ℝ) + 2 * ν + 1) *
            ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
              arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k‖ ^ 2 -
          2 * ω * ((k : ℝ) + 1) ^ 2 *
            ∑ i : ι, βBar i *
              ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i -
                G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i‖ ^ 2 +
          (ω ^ 2 * ν * ((k : ℝ) + 1) / 2) *
            ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k)‖ ^ 2 +
          ((k : ℝ) + 2 * ν + 2) ^ 2 *
            ∑ i : ι, (ω ^ 2 / p i) *
              ‖arcogEta ν k •
                  G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                    (fun j ↦ iSeq j ω') k) i -
                arcogTheta ν k •
                  G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                    (fun j ↦ iSeq j ω') k) i‖ ^ 2 := by
  obtain ⟨hPair, hhPair⟩ :=
    exists_hist_arcogPair G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ iSeq k
  let f : (Fin k → ι) → ι → ℝ := fun v i ↦
    let st := hPair v
    ((k : ℝ) + 2 * ν + 2) ^ 2 *
      ‖st.1 + arcogTheta ν k • (st.1 - st.2) -
        (ω / p i) • blockProj i (arcogEta ν k • G st.1 - arcogTheta ν k • G st.2) - st.1‖ ^ 2
  have hFunEq :
      (fun ω' ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') (k + 1) -
            arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k‖ ^ 2) =
        fun ω' ↦ f (histMap iSeq k ω') (iSeq k ω') := by
    ext ω'; simp only [f, arcogSeq_succ, blockProj_sub, blockProj_smul, arcogSeq_def,
      arcogPrev_def, hhPair ω']
  rw [hFunEq]
  refine (hSamp.condExp_step_eq_sum k f).le.trans (Filter.Eventually.of_forall fun ω' ↦ ?_)
  set xk := arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k
  set xPk := arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k
  have hSumEq : ∑ i : ι, p i * f (histMap iSeq k ω') i =
      ((k : ℝ) + 2 * ν + 2) ^ 2 * ∑ i : ι, p i *
        ‖xk + arcogTheta ν k • (xk - xPk) -
          (ω / p i) • blockProj i (arcogEta ν k • G xk - arcogTheta ν k • G xPk) - xk‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, xk, xPk, arcogSeq_def, arcogPrev_def, hhPair ω']; ring
  dsimp only; rw [hSumEq]
  exact step_sq_one_step_det hG hSamp.pos hSamp.sum_eq_one hν hω k xk xPk

private lemma residual_sq_le_young {G : PiLp 2 E → PiLp 2 E} {p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν c : ℝ} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hν : 0 < ν) (hω : 0 < ω) (hc : 0 < c) (k : ℕ) :
    ∫ ω', ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
        (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
      (4 * (1 + c) / ω ^ 2) *
          ∫ ω', ‖arcogAuxVec G ω ν (k + 1)
            (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') (k + 1))
            (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ +
        (4 * (1 + 1 / c) / ω ^ 2) *
          ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') (k + 1) -
            arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ := by
  set x : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  have hPt : ∀ ω' : Ω, ‖G (x k ω')‖ ^ 2 ≤
      (4 * (1 + c) / ω ^ 2) * ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')‖ ^ 2 +
        (4 * (1 + 1 / c) / ω ^ 2) * ‖x (k + 1) ω' - x k ω'‖ ^ 2 := fun ω' ↦ by
    have hEq : (ω * arcogEta ν k) • G (x k ω') =
        arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω') - (x (k + 1) ω' - x k ω') := by
      rw [arcogAuxVec_def, arcogEtaPrev_succ]; abel
    have hSq : ω ^ 2 / 4 ≤ (ω * arcogEta ν k) ^ 2 := by
      have hPow := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (arcogEta_ge_half hν k) hω.le) 2
      linarith
    have h1 : (ω ^ 2 / 4) * ‖G (x k ω')‖ ^ 2 ≤ ‖(ω * arcogEta ν k) • G (x k ω')‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right hSq (sq_nonneg _)
    have h2 := norm_sub_sq_le_young hc
      (arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')) (x (k + 1) ω' - x k ω')
    rw [← hEq] at h2
    have hMul := mul_le_mul_of_nonneg_left (h1.trans h2) (show (0 : ℝ) ≤ 4 / ω ^ 2 by positivity)
    rw [show (4 / ω ^ 2) * ((ω ^ 2 / 4) * ‖G (x k ω')‖ ^ 2) = ‖G (x k ω')‖ ^ 2 by
      field_simp [hω.ne'], mul_add] at hMul
    linarith [show (4 / ω ^ 2) * ((1 + c) *
          ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')‖ ^ 2) =
        (4 * (1 + c) / ω ^ 2) * ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')‖ ^ 2 by ring,
      show (4 / ω ^ 2) * ((1 + 1 / c) * ‖x (k + 1) ω' - x k ω'‖ ^ 2) =
        (4 * (1 + 1 / c) / ω ^ 2) * ‖x (k + 1) ω' - x k ω'‖ ^ 2 by ring]
  have hIntG : MeasureTheory.Integrable (fun ω' ↦ ‖G (x k ω')‖ ^ 2) μ :=
    hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
      (fun st ↦ ‖G st.1‖ ^ 2)
  have hIntA : MeasureTheory.Integrable
      (fun ω' ↦ ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')‖ ^ 2) μ :=
    hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (k + 1)
      (fun st ↦ ‖arcogAuxVec G ω ν (k + 1) st.1 st.2‖ ^ 2)
  have hIntS : MeasureTheory.Integrable (fun ω' ↦ ‖x (k + 1) ω' - x k ω'‖ ^ 2) μ :=
    hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (k + 1)
      (fun st ↦ ‖st.1 - st.2‖ ^ 2)
  have hMono := MeasureTheory.integral_mono hIntG ((hIntA.const_mul _).add (hIntS.const_mul _)) hPt
  simp only [Pi.add_apply] at hMono
  rwa [MeasureTheory.integral_add (hIntA.const_mul _) (hIntS.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hMono

private lemma arcog_exp_auxVec_step {G : PiLp 2 E → PiLp 2 E} {p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hν : 3 < ν) (k : ℕ) :
    ((k : ℝ) + ν) ^ 2 *
        ∫ ω', ‖arcogAuxVec G ω ν (k + 1)
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') (k + 1))
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
      ((k : ℝ) + ν - 1) ^ 2 *
          ∫ ω', ‖arcogAuxVec G ω ν k
            (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
            (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ -
        ((ν - 3) * ((k : ℝ) + ν) + 1) *
          ∫ ω', ‖arcogAuxVec G ω ν k
            (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
            (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ +
        ∫ ω', (4 * (ν - 1) * ((k : ℝ) + ν) *
            ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
              arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k‖ ^ 2 +
          ω ^ 2 * ((k : ℝ) + ν) ^ 2 *
            ∑ i : ι, ((1 - p i) / p i) *
              ‖arcogEta ν k •
                  G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                    (fun j ↦ iSeq j ω') k) i -
                arcogTheta ν k •
                  G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                    (fun j ↦ iSeq j ω') k) i‖ ^ 2) ∂μ := by
  set x : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set xP : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set fMain : Ω → ℝ := fun ω' ↦
    ((k : ℝ) + ν - 1) ^ 2 * ‖arcogAuxVec G ω ν k (x k ω') (xP k ω')‖ ^ 2 -
      ((ν - 3) * ((k : ℝ) + ν) + 1) * ‖arcogAuxVec G ω ν k (x k ω') (xP k ω')‖ ^ 2
  set fNoise : Ω → ℝ := fun ω' ↦ 4 * (ν - 1) * ((k : ℝ) + ν) * ‖x k ω' - xP k ω'‖ ^ 2 +
    ω ^ 2 * ((k : ℝ) + ν) ^ 2 * ∑ i : ι, ((1 - p i) / p i) *
      ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2
  have hIntW : MeasureTheory.Integrable
      (fun ω' ↦ ‖arcogAuxVec G ω ν k (x k ω') (xP k ω')‖ ^ 2) μ :=
    hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
      (fun st ↦ ‖arcogAuxVec G ω ν k st.1 st.2‖ ^ 2)
  have hIntMain : MeasureTheory.Integrable fMain μ := (hIntW.const_mul _).sub (hIntW.const_mul _)
  have hIntNoise : MeasureTheory.Integrable fNoise μ :=
    hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
      (fun st ↦ 4 * (ν - 1) * ((k : ℝ) + ν) * ‖st.1 - st.2‖ ^ 2 +
        ω ^ 2 * ((k : ℝ) + ν) ^ 2 *
          ∑ i : ι, ((1 - p i) / p i) * ‖arcogEta ν k • G st.1 i - arcogTheta ν k • G st.2 i‖ ^ 2)
  have hCE : μ[fun ω' ↦ ((k : ℝ) + ν) ^ 2 *
        ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω' ↦ fMain ω' + fNoise ω' :=
    (arcog_condExp_auxVec_le (G := G) (ω := ω) x₀ hSamp hν k).trans
      (Filter.Eventually.of_forall fun ω' ↦ le_of_eq (by dsimp only [fMain, fNoise]; ring))
  have hMono := MeasureTheory.integral_mono_ae MeasureTheory.integrable_condExp
    (hIntMain.add hIntNoise) hCE
  simp only [Pi.add_apply] at hMono
  rw [MeasureTheory.integral_condExp (ℱ.le k), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add hIntMain hIntNoise] at hMono
  dsimp only [fMain] at hMono
  rwa [MeasureTheory.integral_sub (hIntW.const_mul _) (hIntW.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hMono

private lemma arcog_exp_step_sq_step {G : PiLp 2 E → PiLp 2 E} {βBar p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hν : 0 < ν) (hω : 0 ≤ ω) (k : ℕ) :
    ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ ≤
      ((k : ℝ) + 2 * ν + 1) ^ 2 *
          ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k -
            arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ -
        2 * ν * ((k : ℝ) + 2 * ν + 1) *
          ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k -
            arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ -
        2 * ω * ((k : ℝ) + 1) ^ 2 *
          ∑ i : ι, βBar i *
            ∫ ω', ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k) i -
              G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ +
        ∫ ω', ((ω ^ 2 * ν * ((k : ℝ) + 1) / 2) *
            ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k)‖ ^ 2 +
          ((k : ℝ) + 2 * ν + 2) ^ 2 *
            ∑ i : ι, (ω ^ 2 / p i) *
              ‖arcogEta ν k •
                  G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                    (fun j ↦ iSeq j ω') k) i -
                arcogTheta ν k •
                  G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                    (fun j ↦ iSeq j ω') k) i‖ ^ 2) ∂μ := by
  set x : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set xP : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set fStep : Ω → ℝ := fun ω' ↦ ((k : ℝ) + 2 * ν + 1) ^ 2 * ‖x k ω' - xP k ω'‖ ^ 2 -
    2 * ν * ((k : ℝ) + 2 * ν + 1) * ‖x k ω' - xP k ω'‖ ^ 2
  set fGBlk : Ω → ℝ := fun ω' ↦ 2 * ω * ((k : ℝ) + 1) ^ 2 *
    ∑ i : ι, βBar i * ‖G (x k ω') i - G (xP k ω') i‖ ^ 2
  set fNoise : Ω → ℝ := fun ω' ↦ (ω ^ 2 * ν * ((k : ℝ) + 1) / 2) * ‖G (x k ω')‖ ^ 2 +
    ((k : ℝ) + 2 * ν + 2) ^ 2 * ∑ i : ι, (ω ^ 2 / p i) *
      ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2
  have hIntStep : MeasureTheory.Integrable (fun ω' ↦ ‖x k ω' - xP k ω'‖ ^ 2) μ :=
    hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
      (fun st ↦ ‖st.1 - st.2‖ ^ 2)
  have hIntGDiff : ∀ i : ι,
      MeasureTheory.Integrable (fun ω' ↦ ‖G (x k ω') i - G (xP k ω') i‖ ^ 2) μ := fun i ↦
    hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
      (fun st ↦ ‖G st.1 i - G st.2 i‖ ^ 2)
  have hIntStepDiff : MeasureTheory.Integrable fStep μ :=
    (hIntStep.const_mul _).sub (hIntStep.const_mul _)
  have hIntGBlk : MeasureTheory.Integrable fGBlk μ :=
    (MeasureTheory.integrable_finsetSum _ fun i _ ↦ (hIntGDiff i).const_mul _).const_mul _
  have hIntMain : MeasureTheory.Integrable (fun ω' ↦ fStep ω' - fGBlk ω') μ :=
    hIntStepDiff.sub hIntGBlk
  have hIntNoise : MeasureTheory.Integrable fNoise μ :=
    hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
      (fun st ↦ (ω ^ 2 * ν * ((k : ℝ) + 1) / 2) * ‖G st.1‖ ^ 2 +
        ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ∑ i : ι, (ω ^ 2 / p i) * ‖arcogEta ν k • G st.1 i - arcogTheta ν k • G st.2 i‖ ^ 2)
  have hCE : μ[fun ω' ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 * ‖x (k + 1) ω' - x k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω' ↦ (fStep ω' - fGBlk ω') + fNoise ω' :=
    (arcog_condExp_step_sq_le (ω := ω) x₀ hSamp hG hν hω k).trans
      (Filter.Eventually.of_forall fun ω' ↦ le_of_eq (by dsimp only [fStep, fGBlk, fNoise]; ring))
  have hMono := MeasureTheory.integral_mono_ae MeasureTheory.integrable_condExp
    (hIntMain.add hIntNoise) hCE
  simp only [Pi.add_apply] at hMono
  rw [MeasureTheory.integral_condExp (ℱ.le k), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add hIntMain hIntNoise,
    MeasureTheory.integral_sub hIntStepDiff hIntGBlk] at hMono
  dsimp only [fStep, fGBlk] at hMono
  rw [MeasureTheory.integral_sub (hIntStep.const_mul _) (hIntStep.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ (hIntGDiff i).const_mul _] at hMono
  rwa [show (∑ i : ι, ∫ ω', βBar i * ‖G (x k ω') i - G (xP k ω') i‖ ^ 2 ∂μ) =
      ∑ i : ι, βBar i * ∫ ω', ‖G (x k ω') i - G (xP k ω') i‖ ^ 2 ∂μ from
    Finset.sum_congr rfl fun i _ ↦ MeasureTheory.integral_const_mul _ _] at hMono

end CondExpRecurrences

/-! ### Third and Fourth Summable Bounds and Convergence Rates -/

section SummableAndRates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}
  {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ} {iSeq : ℕ → Ω → ι} {ω ν : ℝ}
  {xStar : PiLp 2 E}

private lemma arcog_sum_aux_noise_le (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) (K : ℕ) :
    ∑ k ∈ Finset.range K,
        ∫ ω', (4 * (ν - 1) * ((k : ℝ) + ν) *
            ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
              arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k‖ ^ 2 +
          ω ^ 2 * ((k : ℝ) + ν) ^ 2 *
            ∑ i : ι, ((1 - p i) / p i) *
              ‖arcogEta ν k •
                  G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                    (fun j ↦ iSeq j ω') k) i -
                arcogTheta ν k •
                  G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                    (fun j ↦ iSeq j ω') k) i‖ ^ 2) ∂μ ≤
      2 * (1 + ω * arcogLambda0 βBar) *
        (2 * ν * (ν - 1) + ω * ν ^ 2 * arcogLambda2 p β ω) * ‖x₀ - xStar‖ ^ 2 := by
  set x : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set xP : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  have hL2Nonneg : 0 ≤ arcogLambda2 p β ω := arcogLambda2_nonneg hSamp.pos hSamp.sum_eq_one hωβ
  have hSplit : ∀ k : ℕ, ∫ ω', (4 * (ν - 1) * ((k : ℝ) + ν) * ‖x k ω' - xP k ω'‖ ^ 2 +
        ω ^ 2 * ((k : ℝ) + ν) ^ 2 * ∑ i : ι, ((1 - p i) / p i) *
          ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) ∂μ =
      4 * (ν - 1) * ((k : ℝ) + ν) * ∫ ω', ‖x k ω' - xP k ω'‖ ^ 2 ∂μ +
        ω ^ 2 * ((k : ℝ) + ν) ^ 2 * ∑ i : ι, ((1 - p i) / p i) *
          ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ := fun k ↦ by
    have hIntStep : MeasureTheory.Integrable (fun ω' ↦ ‖x k ω' - xP k ω'‖ ^ 2) μ :=
      hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
        x₀ k (fun st ↦ ‖st.1 - st.2‖ ^ 2)
    have hIntDiff : ∀ i : ι, MeasureTheory.Integrable
        (fun ω' ↦ ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) μ := fun i ↦
      hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
        (fun st ↦ ‖arcogEta ν k • G st.1 i - arcogTheta ν k • G st.2 i‖ ^ 2)
    have hIntBlk : MeasureTheory.Integrable (fun ω' ↦ ω ^ 2 * ((k : ℝ) + ν) ^ 2 *
        ∑ i : ι, ((1 - p i) / p i) *
          ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) μ :=
      (MeasureTheory.integrable_finsetSum _ fun i _ ↦ (hIntDiff i).const_mul _).const_mul _
    rw [MeasureTheory.integral_add (hIntStep.const_mul _) hIntBlk,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ ↦ (hIntDiff i).const_mul _]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ MeasureTheory.integral_const_mul _ _
  rw [Finset.sum_congr rfl fun k _ ↦ hSplit k, Finset.sum_add_distrib]
  have hPart1 :
      ∑ k ∈ Finset.range K, 4 * (ν - 1) * ((k : ℝ) + ν) * ∫ ω', ‖x k ω' - xP k ω'‖ ^ 2 ∂μ ≤
      4 * ν * (ν - 1) * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2 := by
    have hLe : ∑ k ∈ Finset.range K, 4 * (ν - 1) * ((k : ℝ) + ν) * ∫ ω', ‖x k ω' - xP k ω'‖ ^ 2 ∂μ ≤
        4 * (ν - 1) * ∑ k ∈ Finset.range K, ((k : ℝ) + ν + 1) *
          ∫ ω', ‖x k ω' - xP k ω'‖ ^ 2 ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
        (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)) (by linarith)
    linarith [mul_le_mul_of_nonneg_left
      (arcog_sum_step_le x₀ hSamp hG hxStar hβPos hβ (show (1 : ℝ) ≤ ν by linarith) hω
        (fun i ↦ (hωβ i).le) K)
      (show (0 : ℝ) ≤ 4 * (ν - 1) by linarith)]
  have hPart2 : ∑ k ∈ Finset.range K, ω ^ 2 * ((k : ℝ) + ν) ^ 2 * ∑ i : ι, ((1 - p i) / p i) *
        ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ ≤
      2 * (1 + ω * arcogLambda0 βBar) * (ω * ν ^ 2 * arcogLambda2 p β ω) * ‖x₀ - xStar‖ ^ 2 := by
    have hLe : ∑ k ∈ Finset.range K, ω ^ 2 * ((k : ℝ) + ν) ^ 2 * ∑ i : ι, ((1 - p i) / p i) *
          ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ ≤
        (ω ^ 2 * arcogLambda2 p β ω) * ∑ k ∈ Finset.range K, ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ∑ i : ι, ((2 * β i * p i - ω) / p i) *
            ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hInner : ∑ i : ι, ((1 - p i) / p i) *
            ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ ≤
          arcogLambda2 p β ω * ∑ i : ι, ((2 * β i * p i - ω) / p i) *
            ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hM : 0 < 2 * β i * p i - ω := sub_pos.mpr (hωβ i)
        have hRatio : (1 - p i) / p i ≤ arcogLambda2 p β ω * ((2 * β i * p i - ω) / p i) := by
          rw [show (1 - p i) / p i =
              ((1 - p i) / (2 * β i * p i - ω)) * ((2 * β i * p i - ω) / p i) by
            rw [div_mul_div_comm, mul_comm (2 * β i * p i - ω) (p i),
              mul_div_mul_right _ _ hM.ne']]
          exact mul_le_mul_of_nonneg_right (le_arcogLambda2 p β ω i)
            (div_nonneg hM.le (hSamp.pos i).le)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hRatio (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
      have hNonneg : 0 ≤ ∑ i : ι, ((2 * β i * p i - ω) / p i) *
          ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (sub_pos.mpr (hωβ i)).le
          (hSamp.pos i).le) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hInner
        (show (0 : ℝ) ≤ ω ^ 2 * ((k : ℝ) + ν) ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (show (k : ℝ) + ν ≤ (k : ℝ) + 2 * ν + 2 by linarith) 2)
        hNonneg) (show 0 ≤ ω ^ 2 * arcogLambda2 p β ω by positivity)
      linarith
    have hMul := mul_le_mul_of_nonneg_left
      (arcog_sum_weighted_diff_G_le x₀ hSamp hG hxStar hβPos hβ (show (1 : ℝ) ≤ ν by linarith)
        hω K)
      (show 0 ≤ ω ^ 2 * arcogLambda2 p β ω by positivity)
    have hSimp : (ω ^ 2 * arcogLambda2 p β ω) *
        ((ν ^ 2 / ω) * (2 * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2)) =
        2 * (1 + ω * arcogLambda0 βBar) * (ω * ν ^ 2 * arcogLambda2 p β ω) * ‖x₀ - xStar‖ ^ 2 := by
      field_simp [hω.ne']
    linarith
  linarith

private lemma arcog_auxVec_telescope (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) (K : ℕ) :
    ((K : ℝ) + ν - 1) ^ 2 *
        ∫ ω', ‖arcogAuxVec G ω ν K
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') K)
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') K)‖ ^ 2 ∂μ +
      (ν - 3) * ∑ k ∈ Finset.range K, ((k : ℝ) + ν) *
        ∫ ω', ‖arcogAuxVec G ω ν k
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
      arcogC0 p βBar β ω ν * ‖x₀ - xStar‖ ^ 2 := by
  set x : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set xP : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set W : ℕ → ℝ := fun m ↦
    ((m : ℝ) + ν - 1) ^ 2 * ∫ ω', ‖arcogAuxVec G ω ν m (x m ω') (xP m ω')‖ ^ 2 ∂μ
  set noise : ℕ → ℝ := fun k ↦ ∫ ω', (4 * (ν - 1) * ((k : ℝ) + ν) * ‖x k ω' - xP k ω'‖ ^ 2 +
    ω ^ 2 * ((k : ℝ) + ν) ^ 2 * ∑ i : ι, ((1 - p i) / p i) *
      ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) ∂μ
  have hStep : ∀ k : ℕ, (ν - 3) * (((k : ℝ) + ν) *
      ∫ ω', ‖arcogAuxVec G ω ν k (x k ω') (xP k ω')‖ ^ 2 ∂μ) ≤ (W k - W (k + 1)) + noise k :=
    fun k ↦ by
      have hExp := arcog_exp_auxVec_step (G := G) (ω := ω) x₀ hSamp hν k
      have hWSucc : W (k + 1) = ((k : ℝ) + ν) ^ 2 *
          ∫ ω', ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')‖ ^ 2 ∂μ := by
        dsimp only [W]; rw [show ((k + 1 : ℕ) : ℝ) + ν - 1 = (k : ℝ) + ν by push_cast; ring]; rfl
      have hIntNonneg : 0 ≤ ∫ ω', ‖arcogAuxVec G ω ν k (x k ω') (xP k ω')‖ ^ 2 ∂μ :=
        MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
      rw [hWSucc]; dsimp only [W, noise]; nlinarith
  have hTel : (ν - 3) * ∑ k ∈ Finset.range K, ((k : ℝ) + ν) *
        ∫ ω', ‖arcogAuxVec G ω ν k (x k ω') (xP k ω')‖ ^ 2 ∂μ ≤
      W 0 - W K + ∑ k ∈ Finset.range K, noise k := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ ↦ hStep k).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_range_sub' W K])
  have hW0 : W 0 ≤ (ω ^ 2 * (ν - 1) ^ 2 * arcogLambda0 βBar ^ 2 / 4) * ‖x₀ - xStar‖ ^ 2 := by
    have hνPos : 0 < ν := by linarith
    have hConst : (fun ω' ↦ ‖arcogAuxVec G ω ν 0 (x 0 ω') (xP 0 ω')‖ ^ 2) =
        fun _ ↦ ‖(ω * arcogEtaPrev ν 0) • G x₀‖ ^ 2 := by
      ext ω'; simp only [x, xP, arcogSeq_zero, arcogPrev_zero, arcogAuxVec_self]
    have hW0Eq : W 0 = (ν - 1) ^ 2 * (ω ^ 2 * (arcogEtaPrev ν 0 ^ 2 * ‖G x₀‖ ^ 2)) := by
      simp only [W, hConst, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
        Nat.cast_zero, zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hEtaSq : arcogEtaPrev ν 0 ^ 2 ≤ 1 / 4 := by
      have h1 := arcogEtaPrev_pos hνPos 0; have h2 := arcogEtaPrev_zero_le_half hνPos; nlinarith
    have hG0 : ‖G x₀‖ ^ 2 ≤ arcogLambda0 βBar ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have hNorm := hG.norm_le_of_zero (fun i ↦ (hβPos i).trans_le (hβ i)) hxStar x₀
      rw [← arcogLambda0_def] at hNorm
      exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq (mul_pow _ _ 2)
    rw [hW0Eq]
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul hEtaSq hG0 (sq_nonneg _) (by positivity)) (sq_nonneg ω)) (sq_nonneg (ν - 1))]
  have hNoise := arcog_sum_aux_noise_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ K
  rw [arcogC0_def]; dsimp only [W, noise] at hTel hW0 hNoise ⊢; linarith

/-- Uniform quadratic-weight bound on the expected squared norm of `arcogAuxVec`:
$(K + \nu - 1)^2 \mathbb{E}[\|x^K - x^{K-1} + \omega \eta_{K-1} G x^{K-1}\|^2] \le
C_0 \|x_0 - x^\star\|^2$ for all $K \in \mathbb{N}$. -/
theorem arcog_auxVec_bound (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) (K : ℕ) :
    ((K : ℝ) + ν - 1) ^ 2 *
        ∫ ω', ‖arcogAuxVec G ω ν K
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') K)
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') K)‖ ^ 2 ∂μ ≤
      arcogC0 p βBar β ω ν * ‖x₀ - xStar‖ ^ 2 := by
  have hTel := arcog_auxVec_telescope x₀ hSamp hG hxStar hβPos hβ hν hω hωβ K
  have hNonneg : 0 ≤ (ν - 3) * ∑ k ∈ Finset.range K, ((k : ℝ) + ν) * ∫ ω', ‖arcogAuxVec G ω ν k
      (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
      (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
        (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
  linarith

/-- Finite-horizon weighted sum bound for the expected squared norm of `arcogAuxVec`:
$\sum_{k=0}^{K-1} (k + \nu) \mathbb{E}[\|x^k - x^{k-1} + \omega \eta_{k-1} G x^{k-1}\|^2] \le
\frac{C_0}{\nu - 3} \|x_0 - x^\star\|^2$. -/
theorem arcog_sum_auxVec_le (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + ν) *
        ∫ ω', ‖arcogAuxVec G ω ν k
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
      (arcogC0 p βBar β ω ν / (ν - 3)) * ‖x₀ - xStar‖ ^ 2 := by
  have hTel := arcog_auxVec_telescope x₀ hSamp hG hxStar hβPos hβ hν hω hωβ K
  have hWKNonneg : 0 ≤ ((K : ℝ) + ν - 1) ^ 2 * ∫ ω', ‖arcogAuxVec G ω ν K
      (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') K)
      (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
        (fun j ↦ iSeq j ω') K)‖ ^ 2 ∂μ :=
    mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  rw [← mul_div_right_comm, le_div_iff₀' (show (0 : ℝ) < ν - 3 by linarith)]; linarith

/-- Summability of the weighted expected squared norm of `arcogAuxVec`. -/
theorem arcog_summable_auxVec (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + ν) *
      ∫ ω', ‖arcogAuxVec G ω ν k
        (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
        (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) := by
  have hνPos : 0 < ν := by linarith
  exact summable_of_sum_range_le
    (fun k ↦ mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
    (arcog_sum_auxVec_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)

/-- Summability of the expected additive noise process appearing in `arcog_condExp_auxVec_le`. -/
theorem arcog_summable_aux_noise (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    Summable (fun k : ℕ ↦
      ∫ ω', (4 * (ν - 1) * ((k : ℝ) + ν) *
          ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
            arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k‖ ^ 2 +
        ω ^ 2 * ((k : ℝ) + ν) ^ 2 *
          ∑ i : ι, ((1 - p i) / p i) *
            ‖arcogEta ν k •
                G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i -
              arcogTheta ν k •
                G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i‖ ^ 2) ∂μ) :=
  summable_of_sum_range_le
    (fun k ↦ MeasureTheory.integral_nonneg fun _ ↦
      aux_noise_nonneg hSamp.pos hSamp.sum_eq_one hν k G _ _)
    (arcog_sum_aux_noise_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)

/-- Finite-horizon third summable bound for ARCOG:
$\sum_{k=0}^{K-1} (k + \nu + 1) \mathbb{E}[\|G x^k\|^2] \le C_1 \|x_0 - x^\star\|^2$. -/
theorem arcog_sum_residual_le (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + ν + 1) *
        ∫ ω', ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
      arcogC1 p βBar β ω ν * ‖x₀ - xStar‖ ^ 2 := by
  have hνPos : 0 < ν := by linarith
  set x : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set xP : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  have hTerm : ∀ k : ℕ, ((k : ℝ) + ν + 1) * ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ ≤
      (6 / ω ^ 2) * (((k + 1 : ℕ) : ℝ) + ν) *
          ∫ ω', ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (xP (k + 1) ω')‖ ^ 2 ∂μ +
        (12 / ω ^ 2) * (((k + 1 : ℕ) : ℝ) + ν + 1) *
          ∫ ω', ‖x (k + 1) ω' - xP (k + 1) ω'‖ ^ 2 ∂μ := fun k ↦ by
    have hMul := mul_le_mul_of_nonneg_left (residual_sq_le_young (G := G) (ω := ω) (c := 1 / 2) x₀
      hSamp hνPos hω (by norm_num) k) (show (0 : ℝ) ≤ (k : ℝ) + ν + 1 by positivity)
    rw [show 4 * (1 + (1 / 2 : ℝ)) / ω ^ 2 = 6 / ω ^ 2 by ring,
      show 4 * (1 + 1 / (1 / 2 : ℝ)) / ω ^ 2 = 12 / ω ^ 2 by ring, mul_add] at hMul
    have hPart2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show ((k : ℝ) + ν + 1) ≤ ((k + 1 : ℕ) : ℝ) + ν + 1 by push_cast; linarith)
      (MeasureTheory.integral_nonneg (μ := μ) fun ω' ↦ sq_nonneg ‖x (k + 1) ω' - x k ω'‖))
      (show (0 : ℝ) ≤ 12 / ω ^ 2 by positivity)
    simp only [xP, arcogPrev_succ]
    have hShift : ((k : ℝ) + ν + 1) = ((k + 1 : ℕ) : ℝ) + ν := by push_cast; ring
    linarith [show ((k : ℝ) + ν + 1) *
        ((6 / ω ^ 2) * ∫ ω', ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')‖ ^ 2 ∂μ) =
        (6 / ω ^ 2) * (((k + 1 : ℕ) : ℝ) + ν) *
          ∫ ω', ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')‖ ^ 2 ∂μ by rw [hShift]; ring]
  have hSumA : ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) + ν) *
        ∫ ω', ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (xP (k + 1) ω')‖ ^ 2 ∂μ ≤
      (arcogC0 p βBar β ω ν / (ν - 3)) * ‖x₀ - xStar‖ ^ 2 := by
    have h0 : 0 ≤ ((0 : ℕ) + ν) * ∫ ω', ‖arcogAuxVec G ω ν 0 (x 0 ω') (xP 0 ω')‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    have hShift := Finset.sum_range_succ'
      (fun m ↦ ((m : ℝ) + ν) * ∫ ω', ‖arcogAuxVec G ω ν m (x m ω') (xP m ω')‖ ^ 2 ∂μ) K
    linarith [arcog_sum_auxVec_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ (K + 1)]
  have hSumS : ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) + ν + 1) *
        ∫ ω', ‖x (k + 1) ω' - xP (k + 1) ω'‖ ^ 2 ∂μ ≤
      ν * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2 := by
    have h0 : 0 ≤ ((0 : ℕ) + ν + 1) * ∫ ω', ‖x 0 ω' - xP 0 ω'‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    have hShift := Finset.sum_range_succ'
      (fun m ↦ ((m : ℝ) + ν + 1) * ∫ ω', ‖x m ω' - xP m ω'‖ ^ 2 ∂μ) K
    linarith [arcog_sum_step_le x₀ hSamp hG hxStar hβPos hβ (show (1 : ℝ) ≤ ν by linarith) hω
      (fun i ↦ (hωβ i).le) (K + 1)]
  have hC0Ge : 4 * ν * (ν - 3) * (1 + ω * arcogLambda0 βBar) ≤ arcogC0 p βBar β ω ν := by
    rw [arcogC0_def]
    have hL0 := arcogLambda0_pos (fun i ↦ (hβPos i).trans_le (hβ i))
    have hL2 := arcogLambda2_nonneg hSamp.pos hSamp.sum_eq_one hωβ
    have h1 : 0 ≤ 1 + ω * arcogLambda0 βBar := by positivity
    have h2 : 0 ≤ ω * ν ^ 2 * arcogLambda2 p β ω := by positivity
    have h3 : 0 ≤ ω ^ 2 * (ν - 1) ^ 2 * arcogLambda0 βBar ^ 2 / 4 := by positivity
    nlinarith [show 2 * ν * (ν - 3) ≤ 2 * ν * (ν - 1) + ω * ν ^ 2 * arcogLambda2 p β ω by nlinarith]
  have hConstLe : (6 / ω ^ 2) * (arcogC0 p βBar β ω ν / (ν - 3)) +
      (12 / ω ^ 2) * (ν * (1 + ω * arcogLambda0 βBar)) ≤ arcogC1 p βBar β ω ν := by
    rw [arcogC1_def]
    have hDenPos : 0 < (ν - 3) * ω ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hω)
    have hDiff : 4 * (2 * arcogC0 p βBar β ω ν + ν * (ν - 3) * (1 + ω * arcogLambda0 βBar)) /
          ((ν - 3) * ω ^ 2) - ((6 / ω ^ 2) * (arcogC0 p βBar β ω ν / (ν - 3)) +
            (12 / ω ^ 2) * (ν * (1 + ω * arcogLambda0 βBar))) =
        2 * (arcogC0 p βBar β ω ν - 4 * ν * (ν - 3) * (1 + ω * arcogLambda0 βBar)) /
          ((ν - 3) * ω ^ 2) := by field_simp [hω.ne', (show ν - 3 ≠ 0 by linarith)]; ring
    linarith [div_nonneg (show 0 ≤ 2 * (arcogC0 p βBar β ω ν -
      4 * ν * (ν - 3) * (1 + ω * arcogLambda0 βBar)) by linarith) hDenPos.le]
  calc ∑ k ∈ Finset.range K, ((k : ℝ) + ν + 1) * ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ
      ≤ (6 / ω ^ 2) * ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) + ν) *
            ∫ ω', ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (xP (k + 1) ω')‖ ^ 2 ∂μ +
          (12 / ω ^ 2) * ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) + ν + 1) *
            ∫ ω', ‖x (k + 1) ω' - xP (k + 1) ω'‖ ^ 2 ∂μ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ ↦ by linarith [hTerm k]
    _ ≤ ((6 / ω ^ 2) * (arcogC0 p βBar β ω ν / (ν - 3)) +
          (12 / ω ^ 2) * (ν * (1 + ω * arcogLambda0 βBar))) * ‖x₀ - xStar‖ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hSumA (show (0 : ℝ) ≤ 6 / ω ^ 2 by positivity),
          mul_le_mul_of_nonneg_left hSumS (show (0 : ℝ) ≤ 12 / ω ^ 2 by positivity)]
    _ ≤ arcogC1 p βBar β ω ν * ‖x₀ - xStar‖ ^ 2 := mul_le_mul_of_nonneg_right hConstLe (sq_nonneg _)

/-- Summability of the weighted expected squared residual series
$\sum_{k=0}^\infty (k + \nu + 1) \mathbb{E}[\|G x^k\|^2]$. -/
theorem arcog_summable_residual (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 1) *
      ∫ ω', ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
        (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) := by
  have hνPos : 0 < ν := by linarith
  exact summable_of_sum_range_le
    (fun k ↦ mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
    (arcog_sum_residual_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)

/-- Third summable bound of the ARCOG convergence theorem:
$\sum_{k=0}^\infty (k + \nu + 1) \mathbb{E}[\|G x^k\|^2] \le C_1 \|x_0 - x^\star\|^2$. -/
theorem arcog_tsum_residual_le (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∑' k : ℕ, ((k : ℝ) + ν + 1) *
        ∫ ω', ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
      arcogC1 p βBar β ω ν * ‖x₀ - xStar‖ ^ 2 := by
  have hνPos : 0 < ν := by linarith
  exact Real.tsum_le_of_sum_range_le
    (fun k ↦ mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
    (arcog_sum_residual_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)

private lemma arcog_sum_step_noise_le (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) (K : ℕ) :
    ∑ k ∈ Finset.range K,
        ∫ ω', ((ω ^ 2 * ν * ((k : ℝ) + 1) / 2) *
            ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k)‖ ^ 2 +
          ((k : ℝ) + 2 * ν + 2) ^ 2 *
            ∑ i : ι, (ω ^ 2 / p i) *
              ‖arcogEta ν k •
                  G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                    (fun j ↦ iSeq j ω') k) i -
                arcogTheta ν k •
                  G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                    (fun j ↦ iSeq j ω') k) i‖ ^ 2) ∂μ ≤
      2 * ω * arcogC2 p βBar β ω ν * ‖x₀ - xStar‖ ^ 2 := by
  set x : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set xP : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  have hL3Pos : 0 < arcogLambda3 p β ω := arcogLambda3_pos hωβ
  have hSplit : ∀ k : ℕ, ∫ ω', ((ω ^ 2 * ν * ((k : ℝ) + 1) / 2) * ‖G (x k ω')‖ ^ 2 +
        ((k : ℝ) + 2 * ν + 2) ^ 2 * ∑ i : ι, (ω ^ 2 / p i) *
          ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) ∂μ =
      (ω ^ 2 * ν / 2) * (((k : ℝ) + 1) * ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ) +
        ω ^ 2 * (((k : ℝ) + 2 * ν + 2) ^ 2 * ∑ i : ι, (1 / p i) *
          ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ) := fun k ↦ by
    have hIntG : MeasureTheory.Integrable (fun ω' ↦ ‖G (x k ω')‖ ^ 2) μ :=
      hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
        (fun st ↦ ‖G st.1‖ ^ 2)
    have hIntOpt : ∀ i : ι, MeasureTheory.Integrable
        (fun ω' ↦ ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) μ := fun i ↦
      hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
        (fun st ↦ ‖arcogEta ν k • G st.1 i - arcogTheta ν k • G st.2 i‖ ^ 2)
    have hIntBlk : MeasureTheory.Integrable (fun ω' ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∑ i : ι, (ω ^ 2 / p i) *
          ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) μ :=
      (MeasureTheory.integrable_finsetSum _ fun i _ ↦ (hIntOpt i).const_mul _).const_mul _
    rw [MeasureTheory.integral_add (hIntG.const_mul _) hIntBlk, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ ↦ (hIntOpt i).const_mul _,
      show (∑ i : ι, ∫ ω', (ω ^ 2 / p i) *
          ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ) =
        ω ^ 2 * ∑ i : ι, (1 / p i) *
          ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MeasureTheory.integral_const_mul]; ring]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hSplit k, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hPart1 : (ω ^ 2 * ν / 2) * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ ≤
      (ω ^ 2 * ν * arcogC1 p βBar β ω ν / 2) * ‖x₀ - xStar‖ ^ 2 := by
    have hLe : ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ ≤
        ∑ k ∈ Finset.range K, ((k : ℝ) + ν + 1) * ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ :=
      Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (by linarith)
        (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left
      (hLe.trans (arcog_sum_residual_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ K))
      (show (0 : ℝ) ≤ ω ^ 2 * ν / 2 by positivity)]
  have hPart2 : ω ^ 2 * ∑ k ∈ Finset.range K, ((k : ℝ) + 2 * ν + 2) ^ 2 * ∑ i : ι, (1 / p i) *
        ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ ≤
      (2 * ω * ν ^ 2 * (1 + ω * arcogLambda0 βBar) / arcogLambda3 p β ω) * ‖x₀ - xStar‖ ^ 2 := by
    have hLe : ∑ k ∈ Finset.range K, ((k : ℝ) + 2 * ν + 2) ^ 2 * ∑ i : ι, (1 / p i) *
          ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ ≤
        (1 / arcogLambda3 p β ω) * ∑ k ∈ Finset.range K, ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ∑ i : ι, ((2 * β i * p i - ω) / p i) *
            ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hInner : ∑ i : ι, (1 / p i) *
            ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ ≤
          (1 / arcogLambda3 p β ω) * ∑ i : ι, ((2 * β i * p i - ω) / p i) *
            ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hM : 0 < 2 * β i * p i - ω := sub_pos.mpr (hωβ i)
        have hInv : 1 / p i ≤ (1 / arcogLambda3 p β ω) * ((2 * β i * p i - ω) / p i) := by
          rw [show 1 / p i = (1 / (2 * β i * p i - ω)) * ((2 * β i * p i - ω) / p i) by
            rw [div_mul_div_comm, one_mul, div_mul_eq_div_div, div_self hM.ne']]
          exact mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le hL3Pos (arcogLambda3_le p β ω i))
            (div_nonneg hM.le (hSamp.pos i).le)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hInv (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hInner (sq_nonneg ((k : ℝ) + 2 * ν + 2))]
    have hMul := mul_le_mul_of_nonneg_left (hLe.trans (mul_le_mul_of_nonneg_left
      (arcog_sum_weighted_diff_G_le x₀ hSamp hG hxStar hβPos hβ (show (1 : ℝ) ≤ ν by linarith)
        hω K)
      (show 0 ≤ 1 / arcogLambda3 p β ω by positivity))) (sq_nonneg ω)
    have hSimp : ω ^ 2 * ((1 / arcogLambda3 p β ω) *
        ((ν ^ 2 / ω) * (2 * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2))) =
        (2 * ω * ν ^ 2 * (1 + ω * arcogLambda0 βBar) / arcogLambda3 p β ω) * ‖x₀ - xStar‖ ^ 2 := by
      field_simp [hω.ne', hL3Pos.ne']
    linarith
  rw [arcogC2_def]
  linarith [show 2 * ω * (ν ^ 2 * (1 + ω * arcogLambda0 βBar) / arcogLambda3 p β ω +
      ω * ν * arcogC1 p βBar β ω ν / 4) * ‖x₀ - xStar‖ ^ 2 =
    (ω ^ 2 * ν * arcogC1 p βBar β ω ν / 2) * ‖x₀ - xStar‖ ^ 2 +
      (2 * ω * ν ^ 2 * (1 + ω * arcogLambda0 βBar) / arcogLambda3 p β ω) * ‖x₀ - xStar‖ ^ 2 by ring]

/-- Joint finite-horizon bound for the weighted expected squared step difference and weighted
expected squared gradient-difference sum:
$(K + 2\nu + 1)^2 \mathbb{E}[\|x^K - x^{K-1}\|^2] + 2\omega \sum_{k=0}^{K-1} (k + 1)^2
\sum_i \bar{\beta}_i \mathbb{E}[\|[Gx^k]_i - [Gx^{k-1}]_i\|^2] \le 2\omega C_2 \|x_0 - x^\star\|^2$.
-/
theorem arcog_step_and_grad_diff_bound (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) (K : ℕ) :
    ((K : ℝ) + 2 * ν + 1) ^ 2 *
        ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') K -
          arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') K‖ ^ 2 ∂μ +
      2 * ω * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ 2 *
        ∑ i : ι, βBar i *
          ∫ ω', ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k) i -
            G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ ≤
      2 * ω * arcogC2 p βBar β ω ν * ‖x₀ - xStar‖ ^ 2 := by
  set x : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set xP : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set V : ℕ → ℝ := fun m ↦ ((m : ℝ) + 2 * ν + 1) ^ 2 * ∫ ω', ‖x m ω' - xP m ω'‖ ^ 2 ∂μ
  set noise : ℕ → ℝ := fun k ↦ ∫ ω', ((ω ^ 2 * ν * ((k : ℝ) + 1) / 2) * ‖G (x k ω')‖ ^ 2 +
    ((k : ℝ) + 2 * ν + 2) ^ 2 * ∑ i : ι, (ω ^ 2 / p i) *
      ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) ∂μ
  have hStep : ∀ k : ℕ, 2 * ω * (((k : ℝ) + 1) ^ 2 * ∑ i : ι, βBar i *
        ∫ ω', ‖G (x k ω') i - G (xP k ω') i‖ ^ 2 ∂μ) ≤ (V k - V (k + 1)) + noise k := fun k ↦ by
    have hνPos : 0 < ν := by linarith
    have hExp := arcog_exp_step_sq_step (ω := ω) x₀ hSamp hG hνPos hω.le k
    have hVSucc : V (k + 1) = ((k : ℝ) + 2 * ν + 2) ^ 2 * ∫ ω', ‖x (k + 1) ω' - x k ω'‖ ^ 2 ∂μ := by
      dsimp only [V]; rw [show ((k + 1 : ℕ) : ℝ) + 2 * ν + 1 = (k : ℝ) + 2 * ν + 2 by
        push_cast; ring]; rfl
    have hDissNonneg : 0 ≤ 2 * ν * ((k : ℝ) + 2 * ν + 1) * ∫ ω', ‖x k ω' - xP k ω'‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    rw [hVSucc]; dsimp only [V, noise]; linarith
  have hV0 : V 0 = 0 := by
    have hZero : (fun ω' ↦ ‖x 0 ω' - xP 0 ω'‖ ^ 2) = fun _ ↦ 0 := by ext ω'; simp [x, xP]
    simp [V, hZero]
  have hTel : 2 * ω * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ 2 * ∑ i : ι, βBar i *
        ∫ ω', ‖G (x k ω') i - G (xP k ω') i‖ ^ 2 ∂μ ≤
      V 0 - V K + ∑ k ∈ Finset.range K, noise k := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ ↦ hStep k).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_range_sub' V K])
  have hNoise := arcog_sum_step_noise_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ K
  rw [hV0] at hTel; dsimp only [V, noise] at hTel hNoise ⊢; linarith

private lemma arcog_sum_grad_diff_le (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ 2 *
        ∑ i : ι, βBar i *
          ∫ ω', ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k) i -
            G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ ≤
      arcogC2 p βBar β ω ν * ‖x₀ - xStar‖ ^ 2 := by
  have hBd := arcog_step_and_grad_diff_bound x₀ hSamp hG hxStar hβPos hβ hν hω hωβ K
  have hVNonneg : 0 ≤ ((K : ℝ) + 2 * ν + 1) ^ 2 * ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν)
      (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') K - arcogPrev G p ω (arcogTheta ν) (arcogEta ν)
      (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') K‖ ^ 2 ∂μ :=
    mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  exact le_of_mul_le_mul_left (by linarith) (show (0 : ℝ) < 2 * ω by linarith)

/-- Summability of the weighted block gradient-difference series
$\sum_{k=0}^\infty (k + 1)^2 \sum_i \bar{\beta}_i \mathbb{E}[\|[Gx^k]_i - [Gx^{k-1}]_i\|^2]$. -/
theorem arcog_summable_grad_diff (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 *
      ∑ i : ι, βBar i *
        ∫ ω', ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k) i -
          G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ) :=
  summable_of_sum_range_le
    (fun _ ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((hβPos i).trans_le (hβ i)).le
        (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)))
    (arcog_sum_grad_diff_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)

/-- Fourth summable bound of the ARCOG convergence theorem:
$\sum_{k=0}^\infty (k + 1)^2 \sum_i \bar{\beta}_i \mathbb{E}[\|[Gx^k]_i - [Gx^{k-1}]_i\|^2] \le
C_2 \|x_0 - x^\star\|^2$ (the $k = 0$ term vanishes since $x^0 = x^{-1}$). -/
theorem arcog_tsum_grad_diff_le (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 *
        ∑ i : ι, βBar i *
          ∫ ω', ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k) i -
            G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ ≤
      arcogC2 p βBar β ω ν * ‖x₀ - xStar‖ ^ 2 :=
  Real.tsum_le_of_sum_range_le
    (fun _ ↦ mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((hβPos i).trans_le (hβ i)).le
        (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)))
    (arcog_sum_grad_diff_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)

/-- Summability of the expected additive noise process appearing in `arcog_condExp_step_sq_le`. -/
theorem arcog_summable_step_noise (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    Summable (fun k : ℕ ↦
      ∫ ω', ((ω ^ 2 * ν * ((k : ℝ) + 1) / 2) *
          ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k)‖ ^ 2 +
        ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ∑ i : ι, (ω ^ 2 / p i) *
            ‖arcogEta ν k •
                G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i -
              arcogTheta ν k •
                G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i‖ ^ 2) ∂μ) :=
  summable_of_sum_range_le
    (fun k ↦ MeasureTheory.integral_nonneg fun _ ↦
      step_noise_nonneg hSamp.pos (by linarith) k G _ _)
    (arcog_sum_step_noise_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)

/-! ### $\mathcal{O}(1/k^2)$ and $o(1/k^2)$ Last-Iterate Convergence Rates -/

/-- $\mathcal{O}(1/k^2)$ last-iterate convergence rate for the expected squared step difference:
$\mathbb{E}[\|x^{k+1} - x^k\|^2] \le \frac{2\omega C_2}{(k + 2\nu + 2)^2} \|x_0 - x^\star\|^2$.
-/
theorem arcog_rate_step_bigO (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) (k : ℕ) :
    ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') (k + 1) -
        arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ ≤
      2 * ω * arcogC2 p βBar β ω ν / ((k : ℝ) + 2 * ν + 2) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
  have hBd := arcog_step_and_grad_diff_bound x₀ hSamp hG hxStar hβPos hβ hν hω hωβ (k + 1)
  have hSumNonneg : 0 ≤ 2 * ω * ∑ m ∈ Finset.range (k + 1), ((m : ℝ) + 1) ^ 2 * ∑ i : ι, βBar i *
      ∫ ω', ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') m) i -
        G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') m) i‖ ^ 2 ∂μ :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg ((hβPos i).trans_le (hβ i)).le
        (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)))
  have hCast : (((k + 1 : ℕ) : ℝ) + 2 * ν + 1) ^ 2 = ((k : ℝ) + 2 * ν + 2) ^ 2 := by
    push_cast; ring
  simp only [arcogPrev_succ, hCast] at hBd
  rw [← mul_div_right_comm, le_div_iff₀' (show (0 : ℝ) < ((k : ℝ) + 2 * ν + 2) ^ 2 by positivity)]
  linarith

/-- $\mathcal{O}(1/k^2)$ last-iterate convergence rate for the expected squared residual:
$\mathbb{E}[\|G x^k\|^2] \le \frac{8(C_0 + 2\omega C_2)}{\omega^2 (k + \nu)^2} \|x_0 - x^\star\|^2$.
-/
theorem arcog_rate_residual_bigO (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) (k : ℕ) :
    ∫ ω', ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
        (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
      8 * (arcogC0 p βBar β ω ν + 2 * ω * arcogC2 p βBar β ω ν) /
        (ω ^ 2 * ((k : ℝ) + ν) ^ 2) * ‖x₀ - xStar‖ ^ 2 := by
  have hνPos : 0 < ν := by linarith
  have hRes := residual_sq_le_young (G := G) (ω := ω) (c := 1) x₀ hSamp hνPos hω zero_lt_one k
  have hAux := arcog_auxVec_bound x₀ hSamp hG hxStar hβPos hβ hν hω hωβ (k + 1)
  have hCast : (((k + 1 : ℕ) : ℝ) + ν - 1) ^ 2 = ((k : ℝ) + ν) ^ 2 := by push_cast; ring
  have hknPos : 0 < ((k : ℝ) + ν) ^ 2 := by positivity
  simp only [arcogPrev_succ, hCast] at hAux
  have hAuxDiv := (le_div_iff₀' hknPos).mpr hAux; rw [mul_div_right_comm] at hAuxDiv
  have hC2Pos := arcogC2_pos hSamp.pos hSamp.sum_eq_one
    (fun i ↦ (hβPos i).trans_le (hβ i)) hν hω hωβ
  have hStepLe := (arcog_rate_step_bigO x₀ hSamp hG hxStar hβPos hβ hν hω hωβ k).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hknPos
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)) (sq_nonneg _))
  rw [show 4 * (1 + (1 : ℝ)) / ω ^ 2 = 8 / ω ^ 2 by ring,
    show 4 * (1 + 1 / (1 : ℝ)) / ω ^ 2 = 8 / ω ^ 2 by ring] at hRes
  have hComb : (8 / ω ^ 2) * (arcogC0 p βBar β ω ν / ((k : ℝ) + ν) ^ 2 * ‖x₀ - xStar‖ ^ 2) +
      (8 / ω ^ 2) * (2 * ω * arcogC2 p βBar β ω ν / ((k : ℝ) + ν) ^ 2 * ‖x₀ - xStar‖ ^ 2) =
      8 * (arcogC0 p βBar β ω ν + 2 * ω * arcogC2 p βBar β ω ν) /
        (ω ^ 2 * ((k : ℝ) + ν) ^ 2) * ‖x₀ - xStar‖ ^ 2 := by field_simp [hω.ne', hknPos.ne']
  linarith [mul_le_mul_of_nonneg_left hAuxDiv (show (0 : ℝ) ≤ 8 / ω ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hStepLe (show (0 : ℝ) ≤ 8 / ω ^ 2 by positivity)]

/-- $o(1/k^2)$ last-iterate convergence rate for the expected squared step difference:
$(k + 2\nu + 2)^2 \mathbb{E}[\|x^{k+1} - x^k\|^2] \to 0$ as $k \to \infty$. -/
theorem arcog_rate_step_littleO (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ)
      Filter.atTop (nhds 0) := by
  set x : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set xP : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set V : ℕ → ℝ := fun m ↦ ((m : ℝ) + 2 * ν + 1) ^ 2 * ∫ ω', ‖x m ω' - xP m ω'‖ ^ 2 ∂μ
  set ε : ℕ → ℝ := fun k ↦ ∫ ω', ((ω ^ 2 * ν * ((k : ℝ) + 1) / 2) * ‖G (x k ω')‖ ^ 2 +
    ((k : ℝ) + 2 * ν + 2) ^ 2 * ∑ i : ι, (ω ^ 2 / p i) *
      ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) ∂μ
  have hνPos : 0 < ν := by linarith
  have hVNonneg : ∀ m, 0 ≤ V m := fun _ ↦
    mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  have hVSucc : ∀ k, V (k + 1) =
      ((k : ℝ) + 2 * ν + 2) ^ 2 * ∫ ω', ‖x (k + 1) ω' - x k ω'‖ ^ 2 ∂μ := fun k ↦ by
    dsimp only [V]; rw [show ((k + 1 : ℕ) : ℝ) + 2 * ν + 1 = (k : ℝ) + 2 * ν + 2 by
      push_cast; ring]; rfl
  have hRec : ∀ k, V (k + 1) ≤ V k - 0 + ε k := fun k ↦ by
    have hExp := arcog_exp_step_sq_step (ω := ω) x₀ hSamp hG hνPos hω.le k
    have hD1 : 0 ≤ 2 * ν * ((k : ℝ) + 2 * ν + 1) * ∫ ω', ‖x k ω' - xP k ω'‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    have hD2 : 0 ≤ 2 * ω * ((k : ℝ) + 1) ^ 2 * ∑ i : ι, βBar i *
        ∫ ω', ‖G (x k ω') i - G (xP k ω') i‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg
        ((hβPos i).trans_le (hβ i)).le (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
    rw [hVSucc k]; dsimp only [V, ε]; linarith
  have hSumDiv : Summable (fun k : ℕ ↦ V k / ((k : ℝ) + (2 * ν + 1))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hVNonneg k) (by positivity)) (fun k ↦ ?_)
      ((arcog_summable_step x₀ hSamp hG hxStar hβPos hβ (show (1 : ℝ) ≤ ν by linarith) hω
        (fun i ↦ (hωβ i).le)).mul_left 2)
    have hDenPos : (0 : ℝ) < (k : ℝ) + 2 * ν + 1 := by positivity
    have hDivEq : V k / ((k : ℝ) + (2 * ν + 1)) =
        ((k : ℝ) + 2 * ν + 1) * ∫ ω', ‖x k ω' - xP k ω'‖ ^ 2 ∂μ := by
      dsimp only [V]
      rw [show (k : ℝ) + (2 * ν + 1) = (k : ℝ) + 2 * ν + 1 by ring, sq, mul_assoc,
        mul_div_cancel_left₀ _ hDenPos.ne']
    rw [hDivEq]
    linarith [mul_le_mul_of_nonneg_right
      (show (k : ℝ) + 2 * ν + 1 ≤ 2 * ((k : ℝ) + ν + 1) by linarith)
      (MeasureTheory.integral_nonneg (μ := μ) fun ω' ↦ sq_nonneg ‖x k ω' - xP k ω'‖)]
  exact (tendsto_zero_of_quasi_fejer_summable_div hVNonneg
    (fun k ↦ MeasureTheory.integral_nonneg fun _ ↦ step_noise_nonneg hSamp.pos hνPos k G _ _)
    (by positivity) hRec (arcog_summable_step_noise x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)
    hSumDiv).congr hVSucc

/-- $o(1/k^2)$ last-iterate convergence rate for the expected squared residual:
$(k + \nu + 1)^2 \mathbb{E}[\|G x^k\|^2] \to 0$ as $k \to \infty$. -/
theorem arcog_rate_residual_littleO (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + ν + 1) ^ 2 *
        ∫ ω', ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ)
      Filter.atTop (nhds 0) := by
  set x : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set xP : ℕ → Ω → PiLp 2 E := fun m ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') m
  set W : ℕ → ℝ := fun m ↦
    ((m : ℝ) + ν - 1) ^ 2 * ∫ ω', ‖arcogAuxVec G ω ν m (x m ω') (xP m ω')‖ ^ 2 ∂μ
  set ε : ℕ → ℝ := fun k ↦ ∫ ω', (4 * (ν - 1) * ((k : ℝ) + ν) * ‖x k ω' - xP k ω'‖ ^ 2 +
    ω ^ 2 * ((k : ℝ) + ν) ^ 2 * ∑ i : ι, ((1 - p i) / p i) *
      ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) ∂μ
  have hνPos : 0 < ν := by linarith
  have hWNonneg : ∀ m, 0 ≤ W m := fun _ ↦
    mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  have hWSucc : ∀ k, W (k + 1) = ((k : ℝ) + ν) ^ 2 *
      ∫ ω', ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')‖ ^ 2 ∂μ := fun k ↦ by
    dsimp only [W]; rw [show ((k + 1 : ℕ) : ℝ) + ν - 1 = (k : ℝ) + ν by push_cast; ring]; rfl
  have hRec : ∀ k, W (k + 1) ≤ W k - 0 + ε k := fun k ↦ by
    have hExp := arcog_exp_auxVec_step (G := G) (ω := ω) x₀ hSamp hν k
    have hDiss : 0 ≤ ((ν - 3) * ((k : ℝ) + ν) + 1) *
        ∫ ω', ‖arcogAuxVec G ω ν k (x k ω') (xP k ω')‖ ^ 2 ∂μ :=
      mul_nonneg (by nlinarith) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    rw [hWSucc k]; dsimp only [W, ε]; linarith
  have hSumDiv : Summable (fun k : ℕ ↦ W k / ((k : ℝ) + ν)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hWNonneg k) (by positivity))
      (fun k ↦ ?_) (arcog_summable_auxVec x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)
    have hknPos : (0 : ℝ) < (k : ℝ) + ν := by positivity
    dsimp only [W]; rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith)
      (show (k : ℝ) + ν - 1 ≤ (k : ℝ) + ν by linarith) 2) hknPos.le)
      (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq
      (by rw [sq, mul_div_cancel_left₀ _ hknPos.ne'])
  have hWShift := (tendsto_zero_of_quasi_fejer_summable_div hWNonneg
    (fun k ↦ MeasureTheory.integral_nonneg fun _ ↦
      aux_noise_nonneg hSamp.pos hSamp.sum_eq_one hν k G _ _)
    hνPos hRec (arcog_summable_aux_noise x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)
    hSumDiv).congr hWSucc
  have hUpperLim := (hWShift.const_mul (32 / ω ^ 2)).add
    ((arcog_rate_step_littleO x₀ hSamp hG hxStar hβPos hβ hν hω hωβ).const_mul (8 / ω ^ 2))
  simp only [mul_zero, add_zero] at hUpperLim
  refine squeeze_zero
    (fun _ ↦ mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
    (fun k ↦ ?_) hUpperLim
  have hRes := residual_sq_le_young (G := G) (ω := ω) (c := 1) x₀ hSamp hνPos hω zero_lt_one k
  rw [show 4 * (1 + (1 : ℝ)) / ω ^ 2 = 8 / ω ^ 2 by ring,
    show 4 * (1 + 1 / (1 : ℝ)) / ω ^ 2 = 8 / ω ^ 2 by ring] at hRes
  have hMul := mul_le_mul_of_nonneg_left hRes (sq_nonneg ((k : ℝ) + ν + 1))
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hP1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show ((k : ℝ) + ν + 1) ^ 2 ≤ 4 * ((k : ℝ) + ν) ^ 2 by nlinarith)
    (MeasureTheory.integral_nonneg (μ := μ) fun ω' ↦ sq_nonneg
      ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')‖)) (show (0 : ℝ) ≤ 8 / ω ^ 2 by positivity)
  have hP2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (show (k : ℝ) + ν + 1 ≤ (k : ℝ) + 2 * ν + 2 by linarith) 2)
    (MeasureTheory.integral_nonneg (μ := μ) fun ω' ↦ sq_nonneg ‖x (k + 1) ω' - x k ω'‖))
    (show (0 : ℝ) ≤ 8 / ω ^ 2 by positivity)
  have hRearr1 : (8 / ω ^ 2) * (4 * ((k : ℝ) + ν) ^ 2 *
      ∫ ω', ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')‖ ^ 2 ∂μ) =
    (32 / ω ^ 2) * (((k : ℝ) + ν) ^ 2 *
      ∫ ω', ‖arcogAuxVec G ω ν (k + 1) (x (k + 1) ω') (x k ω')‖ ^ 2 ∂μ) := by ring
  rw [mul_add] at hMul; linarith

end SummableAndRates

end Papers.arxiv_2301_03113
