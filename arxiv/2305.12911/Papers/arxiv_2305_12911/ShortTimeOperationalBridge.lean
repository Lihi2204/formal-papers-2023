module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2305_12911.LaplaceDomain
public import Papers.arxiv_2305_12911.LaplaceSystemSolution
public import Papers.arxiv_2305_12911.Problem
public import Papers.arxiv_2305_12911.ShortTimeBoundaryApprox
public import Papers.arxiv_2305_12911.ShortTimeLaplace

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operational Bridge Between Exact Cramer Solutions and Short-Time Asymptotics

Formalization under standard Lean axioms connecting the exact Section 4 operational boundary
traces (`cramerUL1`, `cramerUxL1`, `cramerUL2`, `cramerUxL2`) and operational interior solution
`laplaceExactOperationalSol` (`Papers.arxiv_2305_12911.LaplaceSystemSolution`) to the Section 5
reduced system $\mathcal{S}^a(p)$, super-polynomial interior expansion (eq. 42), and Cases 1--4
boundary asymptotics (`Papers.arxiv_2305_12911.ShortTimeLaplace` and
`Papers.arxiv_2305_12911.ShortTimeBoundaryApprox`).

## Main declarations

* `Papers.arxiv_2305_12911.reducedCramerVec`,
  `Papers.arxiv_2305_12911.mulVec_reducedCramerVec`,
  `Papers.arxiv_2305_12911.cramerVec_sub_reducedCramerVec_eq`: exact Cramer solution of the
  reduced system $\mathcal{S}^a(p)$ and algebraic perturbation formula for the difference between
  the full system $\mathcal{S}(p)$ and $\mathcal{S}^a(p)$.
* `Papers.arxiv_2305_12911.exists_pos_eventually_le_abs_det_reducedSystemMatrix`,
  `Papers.arxiv_2305_12911.exists_pos_eventually_le_abs_det_systemMatrix`,
  `Papers.arxiv_2305_12911.cramerUL1_isBigO`, `Papers.arxiv_2305_12911.cramerUxL1_isBigO`,
  `Papers.arxiv_2305_12911.cramerUL2_isBigO`, `Papers.arxiv_2305_12911.cramerUxL2_isBigO`:
  $O(p^{-1})$ lower bounds on $|\det(\mathcal{S}^a(p))|$ and $|\det(\mathcal{S}(p))|$ and
  $O(p)$ polynomial upper bounds on all four Cramer boundary traces as $p \to +\infty$.
* `Papers.arxiv_2305_12911.laplaceExactOperationalSol_sub_interiorApprox_isLittleO`: direct
  instantiation of eq. (42) (`laplaceInteriorApprox_isLittleO`) on `laplaceExactOperationalSol`.
* `Papers.arxiv_2305_12911.cramerUL1_sub_reducedCramerVec_isLittleO`,
  `Papers.arxiv_2305_12911.cramerUxL1_sub_reducedCramerVec_isLittleO`,
  `Papers.arxiv_2305_12911.cramerUL2_sub_reducedCramerVec_isLittleO`,
  `Papers.arxiv_2305_12911.cramerUxL2_sub_reducedCramerVec_isLittleO`: super-polynomial
  $o(p^{-n})$ proximity of the exact Section 4 Cramer traces to the reduced-system solution.
* `Papers.arxiv_2305_12911.cramer_case1_isBigO`, `Papers.arxiv_2305_12911.cramer_case2_isBigO`,
  `Papers.arxiv_2305_12911.cramer_case3_isBigO`, `Papers.arxiv_2305_12911.cramer_case4_isBigO`:
  Section 5 Cases 1--4 asymptotic expansions stated directly on `cramerUL1`, `cramerUxL1`,
  `cramerUL2`, and `cramerUxL2`.

## Source correspondence

* Compiled `template.tex`, Section 5 (`\label{sec:5}`,
  lines 472--801, eqs. 41--42 and Cases 1--4), `arXiv:2305.12911`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Asymptotics Filter MeasureTheory Set Topology

/-!
### Section 1: Reduced Cramer Solution and Algebraic Perturbation Identity
-/

/-- Exact Cramer determinant solution vector for the reduced $4 \times 4$ boundary system
$\mathcal{S}^a(p) x = [G_1, G_2, R_{l_1}, R_{l_2}]^{\top}$. -/
def reducedCramerVec (P : ReactionDiffusionParams) (p G₁ G₂ R_l1 R_l2 : ℝ) : Fin 4 → ℝ :=
  (Matrix.det (reducedSystemMatrix P p))⁻¹ •
    Matrix.cramer (reducedSystemMatrix P p) ![G₁, G₂, R_l1, R_l2]

/-- Unfolding lemma for `reducedCramerVec`. -/
theorem reducedCramerVec_def (P : ReactionDiffusionParams) (p G₁ G₂ R_l1 R_l2 : ℝ) :
    reducedCramerVec P p G₁ G₂ R_l1 R_l2 =
      (Matrix.det (reducedSystemMatrix P p))⁻¹ •
        Matrix.cramer (reducedSystemMatrix P p) ![G₁, G₂, R_l1, R_l2] := rfl

/-- Verification that `reducedCramerVec` solves `reducedSystemMatrix P p` whenever
$\det(\mathcal{S}^a(p)) \ne 0$. -/
theorem mulVec_reducedCramerVec (P : ReactionDiffusionParams) {p : ℝ}
    (hdet : Matrix.det (reducedSystemMatrix P p) ≠ 0) (G₁ G₂ R_l1 R_l2 : ℝ) :
    Matrix.mulVec (reducedSystemMatrix P p) (reducedCramerVec P p G₁ G₂ R_l1 R_l2) =
      ![G₁, G₂, R_l1, R_l2] := by
  rw [reducedCramerVec_def, Matrix.mulVec_smul, Matrix.mulVec_cramer,
    smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Uniqueness of `Matrix.mulVec (reducedSystemMatrix P p) x = ![G₁, G₂, R_l1, R_l2]` whenever
$\det(\mathcal{S}^a(p)) \ne 0$. -/
theorem eq_reducedCramerVec_of_mulVec (P : ReactionDiffusionParams) {p : ℝ}
    (hdet : Matrix.det (reducedSystemMatrix P p) ≠ 0) {x : Fin 4 → ℝ} {G₁ G₂ R_l1 R_l2 : ℝ}
    (hx : Matrix.mulVec (reducedSystemMatrix P p) x = ![G₁, G₂, R_l1, R_l2]) :
    x = reducedCramerVec P p G₁ G₂ R_l1 R_l2 := by
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det (reducedSystemMatrix P p)).mpr (isUnit_iff_ne_zero.mpr hdet))
  rw [hx, mulVec_reducedCramerVec P hdet]

/-- Exact algebraic perturbation identity expressing the difference between the full Cramer
solution vector (`cramerUL1`, `cramerUxL1`, `cramerUL2`, `cramerUxL2`) and `reducedCramerVec` in
terms of the coupling residual `(systemMatrix P p - reducedSystemMatrix P p) *ᵥ x_exact`. -/
theorem cramerVec_sub_reducedCramerVec_eq (P : ReactionDiffusionParams) {p : ℝ}
    (hdet_sys : Matrix.det (systemMatrix P p) ≠ 0)
    (hdet_red : Matrix.det (reducedSystemMatrix P p) ≠ 0) (G₁ G₂ R_l1 R_l2 : ℝ) :
    ![cramerUL1 P p G₁ G₂ R_l1 R_l2, cramerUxL1 P p G₁ G₂ R_l1 R_l2,
        cramerUL2 P p G₁ G₂ R_l1 R_l2, cramerUxL2 P p G₁ G₂ R_l1 R_l2] -
      reducedCramerVec P p G₁ G₂ R_l1 R_l2 =
      -(Matrix.det (reducedSystemMatrix P p))⁻¹ •
        Matrix.cramer (reducedSystemMatrix P p)
          (Matrix.mulVec (systemMatrix P p - reducedSystemMatrix P p)
            ![cramerUL1 P p G₁ G₂ R_l1 R_l2, cramerUxL1 P p G₁ G₂ R_l1 R_l2,
              cramerUL2 P p G₁ G₂ R_l1 R_l2, cramerUxL2 P p G₁ G₂ R_l1 R_l2]) := by
  set x_ex : Fin 4 → ℝ :=
    ![cramerUL1 P p G₁ G₂ R_l1 R_l2, cramerUxL1 P p G₁ G₂ R_l1 R_l2,
      cramerUL2 P p G₁ G₂ R_l1 R_l2, cramerUxL2 P p G₁ G₂ R_l1 R_l2]
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det (reducedSystemMatrix P p)).mpr
      (isUnit_iff_ne_zero.mpr hdet_red))
  have h1 : Matrix.mulVec (reducedSystemMatrix P p) (x_ex - reducedCramerVec P p G₁ G₂ R_l1 R_l2) =
      -(Matrix.mulVec (systemMatrix P p - reducedSystemMatrix P p) x_ex) := by
    rw [Matrix.mulVec_sub, mulVec_reducedCramerVec P hdet_red,
      ← mulVec_cramerSystemSolution P hdet_sys G₁ G₂ R_l1 R_l2, Matrix.sub_mulVec]
    abel
  have h2 : Matrix.mulVec (reducedSystemMatrix P p)
      (-(Matrix.det (reducedSystemMatrix P p))⁻¹ •
        Matrix.cramer (reducedSystemMatrix P p)
          (Matrix.mulVec (systemMatrix P p - reducedSystemMatrix P p) x_ex)) =
      -(Matrix.mulVec (systemMatrix P p - reducedSystemMatrix P p) x_ex) := by
    rw [Matrix.mulVec_smul, neg_smul, Matrix.mulVec_cramer,
      smul_smul, inv_mul_cancel₀ hdet_red, one_smul]
  rw [h1, h2]

/-!
### Section 2: Determinant Lower Bounds and Polynomial Cramer Growth
-/

private lemma exists_pos_eventually_le_abs_linear_sqrt_aux (b c d : ℝ) (hcd : c ^ 2 + d ^ 2 ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ᶠ p : ℝ in atTop, δ ≤ |d * Real.sqrt (b + p) + c| := by
  by_cases hd : d = 0
  · exact ⟨|c|, abs_pos.mpr fun h0 ↦ hcd (by simp [h0, hd]),
      Eventually.of_forall fun p ↦ by simp [hd]⟩
  · have hd_pos : 0 < |d| := abs_pos.mpr hd
    refine ⟨|d| / 2, half_pos hd_pos,
      eventually_atTop.mpr ⟨(2 * |c| / |d| + 1) ^ 2 - b, fun p hp ↦ ?_⟩⟩
    have hs_ge : 2 * |c| / |d| + 1 ≤ Real.sqrt (b + p) := Real.le_sqrt_of_sq_le (by linarith)
    have hmul_ge : 2 * |c| + |d| ≤ |d| * Real.sqrt (b + p) := by
      have h1 := mul_le_mul_of_nonneg_left hs_ge hd_pos.le
      have h2 : |d| * (2 * |c| / |d| + 1) = 2 * |c| + |d| := by field_simp [hd_pos.ne']
      linarith
    have htri : |d| * Real.sqrt (b + p) - |c| ≤ |d * Real.sqrt (b + p) + c| := by
      have hsub := abs_sub_abs_le_abs_sub (d * Real.sqrt (b + p)) (-c)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_neg, sub_neg_eq_add] at hsub
      exact hsub
    linarith [abs_nonneg c]

private lemma exists_det_lower_bounds (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P] :
    ∃ c > (0 : ℝ), ∀ᶠ p : ℝ in atTop,
      c * p ^ (-1 : ℤ) ≤ |Matrix.det (reducedSystemMatrix P p)| ∧
        (c / 2) * p ^ (-1 : ℤ) ≤ |Matrix.det (systemMatrix P p)| := by
  have ha_pos : 0 < P.a := hP.a_pos
  have hleft_nd : (-P.a * P.α₁) ^ 2 + P.β₁ ^ 2 ≠ 0 := fun h0 ↦ by
    have h1 : P.a * P.α₁ = 0 := by nlinarith [sq_nonneg (-P.a * P.α₁), sq_nonneg P.β₁]
    have h2 : P.β₁ = 0 := by nlinarith [sq_nonneg (-P.a * P.α₁), sq_nonneg P.β₁]
    exact hP.left_nondeg (by simp [(mul_eq_zero.mp h1).resolve_left ha_pos.ne', h2])
  have hright_nd : (P.a * P.α₂) ^ 2 + P.β₂ ^ 2 ≠ 0 := fun h0 ↦ by
    have h1 : P.a * P.α₂ = 0 := by nlinarith [sq_nonneg (P.a * P.α₂), sq_nonneg P.β₂]
    have h2 : P.β₂ = 0 := by nlinarith [sq_nonneg (P.a * P.α₂), sq_nonneg P.β₂]
    exact hP.right_nondeg (by simp [(mul_eq_zero.mp h1).resolve_left ha_pos.ne', h2])
  obtain ⟨δ₁, _, hδ₁_ev⟩ :=
    exists_pos_eventually_le_abs_linear_sqrt_aux P.b (-P.a * P.α₁) P.β₁ hleft_nd
  obtain ⟨δ₂, hδ₂_pos, hδ₂_ev⟩ :=
    exists_pos_eventually_le_abs_linear_sqrt_aux P.b (P.a * P.α₂) P.β₂ hright_nd
  let c₀ : ℝ := (δ₁ * δ₂) / 8
  have hc₀_pos : 0 < c₀ := by positivity
  let M : ℝ := ((P.a / 2) * |P.α₁| + |P.β₁| / 2) * ((P.a / 2) * |P.α₂| + |P.β₂| / 2) + 1
  have hM_pos : 0 < M := by positivity
  have hlen2 : 0 < 2 * (P.l₂ - P.l₁) := mul_pos two_pos hP.l₂_sub_l₁_pos
  have hchi_small : ∀ᶠ p : ℝ in atTop, p * chi P.a P.b (2 * (P.l₂ - P.l₁)) p ≤ (c₀ / 2) / M :=
    ((tendsto_pow_mul_chi_atTop (b := P.b) ha_pos hlen2 1).eventually
      (gt_mem_nhds (div_pos (half_pos hc₀_pos) hM_pos))).mono fun p hp ↦ by simpa using hp.le
  refine ⟨c₀, hc₀_pos, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop P.b, eventually_ge_atTop (1 - P.b),
    hδ₁_ev, hδ₂_ev, hchi_small] with p hp_pos hp1 hpb hp1b hL hR hchi
  have hbp : 0 < P.b + p := hP.b_add_pos hp_pos
  have hL' : δ₁ ≤ |P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁| := by
    simpa [sub_eq_add_neg, neg_mul] using hL
  have hred_mul : c₀ ≤ p * |Matrix.det (reducedSystemMatrix P p)| := by
    rw [det_reducedSystemMatrix_eq_neg_div P hbp, abs_div, abs_neg, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * (P.b + p))]
    have hnum := mul_le_mul hL' hR hδ₂_pos.le (abs_nonneg _)
    calc c₀ = p * ((δ₁ * δ₂) / (8 * p)) := by dsimp [c₀]; field_simp [hp_pos.ne']
      _ ≤ p * ((|P.β₁ * Real.sqrt (P.b + p) - P.a * P.α₁| *
            |P.β₂ * Real.sqrt (P.b + p) + P.a * P.α₂|) / (4 * (P.b + p))) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity)
            (by linarith)) hp_pos.le
  have hquot_pos : 0 < P.a / (2 * Real.sqrt (P.b + p)) := by positivity
  have ha_le : P.a / (2 * Real.sqrt (P.b + p)) ≤ P.a / 2 := by
    have hs1 : 1 ≤ Real.sqrt (P.b + p) := Real.one_le_sqrt.mpr (by linarith)
    calc P.a / (2 * Real.sqrt (P.b + p)) = (P.a / 2) / Real.sqrt (P.b + p) := by ring
      _ ≤ (P.a / 2) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hs1
      _ = P.a / 2 := div_one _
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have hf1 : |(P.a / (2 * Real.sqrt (P.b + p))) * P.α₁ + (1 / 2 : ℝ) * P.β₁| ≤
      (P.a / 2) * |P.α₁| + |P.β₁| / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hquot_pos, hhalf]
    linarith [mul_le_mul_of_nonneg_right ha_le (abs_nonneg P.α₁)]
  have hf2 : |(-P.a / (2 * Real.sqrt (P.b + p))) * P.α₂ + (1 / 2 : ℝ) * P.β₂| ≤
      (P.a / 2) * |P.α₂| + |P.β₂| / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos ha_pos,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt (P.b + p)), hhalf]
    linarith [mul_le_mul_of_nonneg_right ha_le (abs_nonneg P.α₂)]
  have hrem_ub : p * |Matrix.det (systemMatrix P p) - Matrix.det (reducedSystemMatrix P p)| ≤
      c₀ / 2 := by
    rw [det_systemMatrix_eq_det_reducedSystemMatrix_add, add_sub_cancel_left,
      abs_mul, abs_mul, abs_of_pos (chi_pos _ _ _ _)]
    have hprod_le : |(P.a / (2 * Real.sqrt (P.b + p))) * P.α₁ + (1 / 2 : ℝ) * P.β₁| *
        |(-P.a / (2 * Real.sqrt (P.b + p))) * P.α₂ + (1 / 2 : ℝ) * P.β₂| ≤ M := by
      have hmul := mul_le_mul hf1 hf2 (abs_nonneg _) (by positivity)
      dsimp [M]; linarith
    calc _ = (|(P.a / (2 * Real.sqrt (P.b + p))) * P.α₁ + (1 / 2 : ℝ) * P.β₁| *
            |(-P.a / (2 * Real.sqrt (P.b + p))) * P.α₂ + (1 / 2 : ℝ) * P.β₂|) *
            (p * chi P.a P.b (2 * (P.l₂ - P.l₁)) p) := by ring
      _ ≤ M * (p * chi P.a P.b (2 * (P.l₂ - P.l₁)) p) :=
          mul_le_mul_of_nonneg_right hprod_le (mul_nonneg hp_pos.le (chi_pos _ _ _ _).le)
      _ ≤ M * ((c₀ / 2) / M) := mul_le_mul_of_nonneg_left hchi hM_pos.le
      _ = c₀ / 2 := by field_simp [hM_pos.ne']
  have htri : |Matrix.det (reducedSystemMatrix P p)| -
      |Matrix.det (systemMatrix P p) - Matrix.det (reducedSystemMatrix P p)| ≤
      |Matrix.det (systemMatrix P p)| := by
    have hsub := abs_sub_abs_le_abs_sub (Matrix.det (reducedSystemMatrix P p))
      (Matrix.det (systemMatrix P p))
    rw [abs_sub_comm] at hsub
    linarith
  have hsys_mul : c₀ / 2 ≤ p * |Matrix.det (systemMatrix P p)| := by
    nlinarith [mul_le_mul_of_nonneg_left htri hp_pos.le]
  have hp_inv : p ^ (-1 : ℤ) = p⁻¹ := zpow_neg_one p
  refine ⟨?_, ?_⟩
  · rw [hp_inv, ← div_eq_mul_inv, div_le_iff₀ hp_pos, mul_comm]; exact hred_mul
  · rw [hp_inv, ← div_eq_mul_inv, div_le_iff₀ hp_pos, mul_comm]; exact hsys_mul

/-- Lower bound $|\det(\mathcal{S}^a(p))| \ge c \, p^{-1}$ as $p \to +\infty$ for any admissible
parameters `P`. -/
theorem exists_pos_eventually_le_abs_det_reducedSystemMatrix
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P] :
    ∃ c > (0 : ℝ), ∀ᶠ p : ℝ in atTop,
      c * p ^ (-1 : ℤ) ≤ |Matrix.det (reducedSystemMatrix P p)| := by
  obtain ⟨c, hc, hev⟩ := exists_det_lower_bounds P
  exact ⟨c, hc, hev.mono fun _ h ↦ h.1⟩

/-- Lower bound $|\det(\mathcal{S}(p))| \ge c \, p^{-1}$ as $p \to +\infty$ for any admissible
parameters `P`. -/
theorem exists_pos_eventually_le_abs_det_systemMatrix
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P] :
    ∃ c > (0 : ℝ), ∀ᶠ p : ℝ in atTop,
      c * p ^ (-1 : ℤ) ≤ |Matrix.det (systemMatrix P p)| := by
  obtain ⟨c, hc, hev⟩ := exists_det_lower_bounds P
  exact ⟨c / 2, half_pos hc, hev.mono fun _ h ↦ h.2⟩

private lemma abs_det_updateCol_le {A : Matrix (Fin 4) (Fin 4) ℝ} {B C : ℝ}
    (_hB : 0 ≤ B) (hC : 0 ≤ C) (hA : ∀ i k, |A i k| ≤ B) (j : Fin 4) {v : Fin 4 → ℝ}
    (hv : ∀ i, |v i| ≤ C) :
    |Matrix.det (A.updateCol j v)| ≤ 24 * B ^ 3 * C := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      |Equiv.Perm.sign σ • ∏ i : Fin 4, (A.updateCol j v) (σ i) i| ≤ B ^ 3 * C := by
    intro σ
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [Units.smul_def, zsmul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hj : |(A.updateCol j v) (σ j) j| ≤ C := by
      rw [Matrix.updateCol_self]; exact hv (σ j)
    have hrest : ∏ i ∈ Finset.univ.erase j, |(A.updateCol j v) (σ i) i| ≤ B ^ 3 := by
      have hcard : (Finset.univ.erase j).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; decide
      calc ∏ i ∈ Finset.univ.erase j, |(A.updateCol j v) (σ i) i|
          ≤ ∏ _i ∈ Finset.univ.erase j, B := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦ ?_
            rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
            exact hA (σ i) i
        _ = B ^ 3 := by rw [Finset.prod_const, hcard]
    calc |(A.updateCol j v) (σ j) j| * ∏ i ∈ Finset.univ.erase j, |(A.updateCol j v) (σ i) i|
        ≤ C * B ^ 3 := mul_le_mul hj hrest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hC
      _ = B ^ 3 * C := mul_comm _ _
  calc ∑ σ : Equiv.Perm (Fin 4), |Equiv.Perm.sign σ • ∏ i : Fin 4, (A.updateCol j v) (σ i) i|
      ≤ ∑ _σ : Equiv.Perm (Fin 4), B ^ 3 * C := Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = 24 * B ^ 3 * C := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      norm_num [Nat.factorial]; ring

private lemma systemMatrix_entries_eventually_bounded
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P] :
    ∃ B > (0 : ℝ), ∀ᶠ p : ℝ in atTop,
      (∀ i j, |systemMatrix P p i j| ≤ B) ∧ (∀ i j, |reducedSystemMatrix P p i j| ≤ B) := by
  have ha_pos : 0 < P.a := hP.a_pos
  let B : ℝ := max (max |P.α₁| |P.β₁|) (max |P.α₂| |P.β₂|) + P.a / 2 + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨B, hB_pos, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 - P.b)] with p hp hp1b
  have hbp : 0 < P.b + p := hP.b_add_pos hp
  have hs1 : 1 ≤ Real.sqrt (P.b + p) := Real.one_le_sqrt.mpr (by linarith)
  have ha_le : P.a / (2 * Real.sqrt (P.b + p)) ≤ P.a / 2 := by
    calc P.a / (2 * Real.sqrt (P.b + p)) = (P.a / 2) / Real.sqrt (P.b + p) := by ring
      _ ≤ (P.a / 2) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hs1
      _ = P.a / 2 := div_one _
  have hχ_pos : 0 < chi P.a P.b (P.l₂ - P.l₁) p := chi_pos _ _ _ _
  have hχ_le : chi P.a P.b (P.l₂ - P.l₁) p ≤ 1 := by
    rw [chi_def, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP.l₂_sub_l₁_pos.le) (Real.sqrt_nonneg _))
      ha_pos.le
  have hhalf_χ : |chi P.a P.b (P.l₂ - P.l₁) p / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos hχ_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have ha_χ : |(P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))| ≤ P.a / 2 := by
    rw [abs_div, abs_mul, abs_of_pos ha_pos, abs_of_pos hχ_pos,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt (P.b + p))]
    calc (P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))
        ≤ (P.a * 1) / (2 * Real.sqrt (P.b + p)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hχ_le ha_pos.le) (by positivity)
      _ = P.a / (2 * Real.sqrt (P.b + p)) := by ring
      _ ≤ P.a / 2 := ha_le
  have hα₁ : |P.α₁| ≤ B := by
    have := (le_max_left |P.α₁| |P.β₁|).trans
      (le_max_left (max |P.α₁| |P.β₁|) (max |P.α₂| |P.β₂|))
    dsimp [B]; linarith
  have hβ₁ : |P.β₁| ≤ B := by
    have := (le_max_right |P.α₁| |P.β₁|).trans
      (le_max_left (max |P.α₁| |P.β₁|) (max |P.α₂| |P.β₂|))
    dsimp [B]; linarith
  have hα₂ : |P.α₂| ≤ B := by
    have := (le_max_left |P.α₂| |P.β₂|).trans
      (le_max_right (max |P.α₁| |P.β₁|) (max |P.α₂| |P.β₂|))
    dsimp [B]; linarith
  have hβ₂ : |P.β₂| ≤ B := by
    have := (le_max_right |P.α₂| |P.β₂|).trans
      (le_max_right (max |P.α₁| |P.β₁|) (max |P.α₂| |P.β₂|))
    dsimp [B]; linarith
  have hmax_nn : 0 ≤ max (max |P.α₁| |P.β₁|) (max |P.α₂| |P.β₂|) :=
    (abs_nonneg P.α₁).trans
      ((le_max_left |P.α₁| |P.β₁|).trans
        (le_max_left (max |P.α₁| |P.β₁|) (max |P.α₂| |P.β₂|)))
  have h12 : |(1 / 2 : ℝ)| ≤ B := by
    rw [abs_of_pos (by norm_num)]; dsimp [B]; linarith
  have ha_B : |P.a / (2 * Real.sqrt (P.b + p))| ≤ B := by
    rw [abs_of_pos (by positivity)]; dsimp [B]; linarith
  have ha_neg_B : |-P.a / (2 * Real.sqrt (P.b + p))| ≤ B := by
    rw [neg_div, abs_neg]; exact ha_B
  have hχ_B : |chi P.a P.b (P.l₂ - P.l₁) p / 2| ≤ B := by
    dsimp [B]; linarith
  have hχ_neg_B : |-chi P.a P.b (P.l₂ - P.l₁) p / 2| ≤ B := by
    rw [neg_div, abs_neg]; exact hχ_B
  have haχ_B : |(P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))| ≤ B := by
    dsimp [B]; linarith
  have haχ_neg_B : |-(P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))| ≤ B := by
    rw [neg_div, abs_neg]; exact haχ_B
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact hα₁ | exact hβ₁ | exact hα₂ | exact hβ₂ | exact h12 |
        exact ha_B | exact ha_neg_B | exact hχ_neg_B |
        exact haχ_B | exact haχ_neg_B | simp [systemMatrix_apply, hB_pos.le]
  · fin_cases i <;> fin_cases j <;>
      first | exact hα₁ | exact hβ₁ | exact hα₂ | exact hβ₂ | exact h12 |
        exact ha_B | exact ha_neg_B | simp [reducedSystemMatrix_apply, hB_pos.le]

private lemma cramer_coord_isBigO (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (j : Fin 4) :
    (fun p : ℝ ↦
      Matrix.det ((systemMatrix P p).updateCol j ![G₁ p, G₂ p, R_l1 p, R_l2 p]) /
        Matrix.det (systemMatrix P p)) =O[atTop] (fun p : ℝ ↦ p ^ (1 : ℤ)) := by
  obtain ⟨c, hc, hdet_lb⟩ := exists_pos_eventually_le_abs_det_systemMatrix P
  obtain ⟨B, hB, hmat_ub⟩ := systemMatrix_entries_eventually_bounded P
  obtain ⟨C₁, hC₁⟩ := hG₁.bound
  obtain ⟨C₂, hC₂⟩ := hG₂.bound
  obtain ⟨C₃, hC₃⟩ := hRl1.bound
  obtain ⟨C₄, hC₄⟩ := hRl2.bound
  let C : ℝ := max (max C₁ C₂) (max C₃ C₄) + 1
  have hC : 0 ≤ C := by
    have : 0 ≤ C₁ := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp hC₁
      have := hN N le_rfl; simp only [Real.norm_eq_abs, norm_one, mul_one] at this
      exact (abs_nonneg _).trans this
    dsimp [C]; linarith [le_max_left C₁ C₂, le_max_left (max C₁ C₂) (max C₃ C₄)]
  refine IsBigO.of_bound ((24 * B ^ 3 * C) / c) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hdet_lb, hmat_ub, hC₁, hC₂, hC₃, hC₄] with
    p hp hdet hmat h1 h2 h3 h4
  simp only [Real.norm_eq_abs, norm_one, mul_one] at h1 h2 h3 h4
  have hv : ∀ i : Fin 4, |(![G₁ p, G₂ p, R_l1 p, R_l2 p] : Fin 4 → ℝ) i| ≤ C := by
    intro i; fin_cases i <;> dsimp [C] <;>
      linarith [le_max_left C₁ C₂, le_max_right C₁ C₂, le_max_left C₃ C₄,
        le_max_right C₃ C₄, le_max_left (max C₁ C₂) (max C₃ C₄),
        le_max_right (max C₁ C₂) (max C₃ C₄)]
  have hnum : |Matrix.det ((systemMatrix P p).updateCol j ![G₁ p, G₂ p, R_l1 p, R_l2 p])| ≤
      24 * B ^ 3 * C := abs_det_updateCol_le hB.le hC hmat.1 j hv
  have hden_pos : 0 < c * p ^ (-1 : ℤ) := mul_pos hc (zpow_pos hp _)
  have hden_lt : 0 < |Matrix.det (systemMatrix P p)| := hden_pos.trans_le hdet
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (zpow_pos hp _)]
  calc |Matrix.det ((systemMatrix P p).updateCol j ![G₁ p, G₂ p, R_l1 p, R_l2 p])| /
        |Matrix.det (systemMatrix P p)|
      ≤ (24 * B ^ 3 * C) / (c * p ^ (-1 : ℤ)) :=
        div_le_div₀ (by positivity) hnum hden_pos hdet
    _ = ((24 * B ^ 3 * C) / c) * p ^ (1 : ℤ) := by
        rw [zpow_neg_one, zpow_one]; field_simp [hc.ne', hp.ne']

/-- Polynomial $O(p)$ growth bound for `cramerUL1` as $p \to +\infty$ when the Laplace boundary
and free-space data are $O(1)$. -/
theorem cramerUL1_isBigO (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun p : ℝ ↦ cramerUL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p)) =O[atTop]
      (fun p : ℝ ↦ p ^ (1 : ℤ)) :=
  cramer_coord_isBigO P hG₁ hG₂ hRl1 hRl2 0

/-- Polynomial $O(p)$ growth bound for `cramerUxL1` as $p \to +\infty$ when the Laplace boundary
and free-space data are $O(1)$. -/
theorem cramerUxL1_isBigO (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun p : ℝ ↦ cramerUxL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p)) =O[atTop]
      (fun p : ℝ ↦ p ^ (1 : ℤ)) :=
  cramer_coord_isBigO P hG₁ hG₂ hRl1 hRl2 1

/-- Polynomial $O(p)$ growth bound for `cramerUL2` as $p \to +\infty$ when the Laplace boundary
and free-space data are $O(1)$. -/
theorem cramerUL2_isBigO (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun p : ℝ ↦ cramerUL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p)) =O[atTop]
      (fun p : ℝ ↦ p ^ (1 : ℤ)) :=
  cramer_coord_isBigO P hG₁ hG₂ hRl1 hRl2 2

/-- Polynomial $O(p)$ growth bound for `cramerUxL2` as $p \to +\infty$ when the Laplace boundary
and free-space data are $O(1)$. -/
theorem cramerUxL2_isBigO (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun p : ℝ ↦ cramerUxL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p)) =O[atTop]
      (fun p : ℝ ↦ p ^ (1 : ℤ)) :=
  cramer_coord_isBigO P hG₁ hG₂ hRl1 hRl2 3

/-!
### Section 3: Direct Eq. (42) Interior Expansion for `laplaceExactOperationalSol`
-/

/-- Direct interior short-time Laplace expansion (eq. 42) for the exact Section 4 operational
solution `laplaceExactOperationalSol`: for `x ∈ (P.l₁, P.l₂)` and $O(1)$ Laplace data
`G₁, G₂, R P.l₁, R P.l₂`, `laplaceExactOperationalSol P R G₁ G₂ x p - laplaceInteriorApprox R x p =
o(p^{-n})` for every `n : ℕ`. -/
theorem laplaceExactOperationalSol_sub_interiorApprox_isLittleO
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {R : ℝ → ℝ → ℝ} {G₁ G₂ : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioo P.l₁ P.l₂)
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : (fun p : ℝ ↦ R P.l₁ p) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl2 : (fun p : ℝ ↦ R P.l₂ p) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (n : ℕ) :
    (fun p : ℝ ↦ laplaceExactOperationalSol P R G₁ G₂ x p - laplaceInteriorApprox R x p)
      =o[atTop] (fun p : ℝ ↦ p ^ (-(n : ℤ))) :=
  laplaceInteriorApprox_isLittleO P hx (Eventually.of_forall fun _ ↦ rfl)
    (cramerUL1_isBigO P hG₁ hG₂ hRl1 hRl2) (cramerUL2_isBigO P hG₁ hG₂ hRl1 hRl2)
    (cramerUxL1_isBigO P hG₁ hG₂ hRl1 hRl2) (cramerUxL2_isBigO P hG₁ hG₂ hRl1 hRl2) n

/-!
### Section 4: Super-Polynomial Proximity of Cramer Traces to `reducedCramerVec`
-/

private lemma sub_systemMatrix_mulVec (P : ReactionDiffusionParams) (p : ℝ) (x : Fin 4 → ℝ) :
    Matrix.mulVec (systemMatrix P p - reducedSystemMatrix P p) x =
      ![0,
        0,
        -(chi P.a P.b (P.l₂ - P.l₁) p / 2) * x 2 -
          ((P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))) * x 3,
        -(chi P.a P.b (P.l₂ - P.l₁) p / 2) * x 0 +
          ((P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))) * x 1] := by
  rw [Matrix.sub_mulVec, systemMatrix_mulVec, reducedSystemMatrix_mulVec]
  ext i; fin_cases i <;> simp; ring

private lemma isLittleO_poly_mul_chi_bridge {a b eta : ℝ} (ha : 0 < a) (heta : 0 < eta)
    {f : ℝ → ℝ} {k : ℤ} (hf : f =O[atTop] (fun p : ℝ ↦ p ^ k)) (n : ℕ) :
    (fun p : ℝ ↦ f p * chi a b eta p) =o[atTop] (fun p : ℝ ↦ p ^ (-(n : ℤ))) := by
  let m : ℕ := (n + k).toNat
  have hm_ge : (n : ℤ) + k ≤ (m : ℤ) := Int.self_le_toNat _
  refine (hf.mul_isLittleO (isLittleO_chi_atTop (b := b) ha heta m)).trans_isBigO
    (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp1
  have hp_pos : 0 < p := by linarith
  let d : ℕ := ((m : ℤ) - (n : ℤ) - k).toNat
  have hd : (-(d : ℤ)) = k - (m : ℤ) + (n : ℤ) := by omega
  have hinv : p ^ (-(d : ℤ)) = (p ^ d)⁻¹ := by simp
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos (zpow_pos hp_pos _) (zpow_pos hp_pos _)),
    abs_of_pos (zpow_pos hp_pos _), ← zpow_add₀ hp_pos.ne',
    show k + -(m : ℤ) = -(n : ℤ) + (k - (m : ℤ) + (n : ℤ)) by ring,
    zpow_add₀ hp_pos.ne', ← hd, hinv]
  exact mul_le_of_le_one_right (zpow_pos hp_pos _).le (inv_le_one_of_one_le₀ (one_le_pow₀ hp1))

private lemma isBigO_diffusive_prefactor_bridge (a b : ℝ) (ha : 0 < a) :
    (fun p : ℝ ↦ a / (2 * Real.sqrt (b + p))) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (a / 2) ?_
  filter_upwards [eventually_ge_atTop (max 1 (1 - b))] with p hp
  have hs1 : 1 ≤ Real.sqrt (b + p) :=
    Real.one_le_sqrt.mpr (by linarith [(le_max_right 1 (1 - b)).trans hp])
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_pos (by positivity),
    show a / (2 * Real.sqrt (b + p)) = (a / 2) / Real.sqrt (b + p) by ring]
  exact div_le_self (by positivity) hs1

private lemma cramer_coord_sub_reducedCramerVec_isLittleO
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (j : Fin 4) (n : ℕ) :
    (fun p : ℝ ↦
      ![cramerUL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p),
        cramerUxL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p),
        cramerUL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p),
        cramerUxL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p)] j -
      reducedCramerVec P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) j) =o[atTop]
      (fun p : ℝ ↦ p ^ (-(n : ℤ))) := by
  let x_ex : ℝ → Fin 4 → ℝ := fun p ↦
    ![cramerUL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p),
      cramerUxL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p),
      cramerUL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p),
      cramerUxL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p)]
  let w : ℝ → Fin 4 → ℝ := fun p ↦
    Matrix.mulVec (systemMatrix P p - reducedSystemMatrix P p) (x_ex p)
  have hx_bound : ∀ i : Fin 4, (fun p : ℝ ↦ x_ex p i) =O[atTop] (fun p : ℝ ↦ p ^ (1 : ℤ)) := by
    intro i; fin_cases i
    · exact cramerUL1_isBigO P hG₁ hG₂ hRl1 hRl2
    · exact cramerUxL1_isBigO P hG₁ hG₂ hRl1 hRl2
    · exact cramerUL2_isBigO P hG₁ hG₂ hRl1 hRl2
    · exact cramerUxL2_isBigO P hG₁ hG₂ hRl1 hRl2
  have hw_littleO : ∀ i : Fin 4,
      (fun p : ℝ ↦ w p i) =o[atTop] (fun p : ℝ ↦ p ^ (-((n + 1 : ℕ) : ℤ))) := by
    intro i
    have hchi1 : ∀ {u : ℝ → ℝ}, u =O[atTop] (fun p : ℝ ↦ p ^ (1 : ℤ)) →
        (fun p : ℝ ↦ (chi P.a P.b (P.l₂ - P.l₁) p / 2) * u p) =o[atTop]
          (fun p : ℝ ↦ p ^ (-((n + 1 : ℕ) : ℤ))) := fun {u} hu ↦ by
      have hsub :=
        (isLittleO_poly_mul_chi_bridge (b := P.b) hP.a_pos hP.l₂_sub_l₁_pos hu
          (n + 1)).const_mul_left (1 / 2)
      refine hsub.congr' (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      ring
    have hchi2 : ∀ {u : ℝ → ℝ}, u =O[atTop] (fun p : ℝ ↦ p ^ (1 : ℤ)) →
        (fun p : ℝ ↦
          ((P.a * chi P.a P.b (P.l₂ - P.l₁) p) / (2 * Real.sqrt (P.b + p))) * u p) =o[atTop]
          (fun p : ℝ ↦ p ^ (-((n + 1 : ℕ) : ℤ))) := fun {u} hu ↦ by
      have hmul : (fun p : ℝ ↦ (P.a / (2 * Real.sqrt (P.b + p))) * u p) =O[atTop]
          (fun p : ℝ ↦ p ^ (1 : ℤ)) := by
        simpa using (isBigO_diffusive_prefactor_bridge P.a P.b hP.a_pos).mul hu
      have hsub :=
        isLittleO_poly_mul_chi_bridge (b := P.b) hP.a_pos hP.l₂_sub_l₁_pos hmul (n + 1)
      refine hsub.congr' (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      ring
    fin_cases i
    · refine (isLittleO_zero _ _).congr' (Eventually.of_forall fun p ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      dsimp [w]; rw [sub_systemMatrix_mulVec]; simp
    · refine (isLittleO_zero _ _).congr' (Eventually.of_forall fun p ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      dsimp [w]; rw [sub_systemMatrix_mulVec]; simp
    · refine ((hchi1 (hx_bound 2)).neg_left.sub (hchi2 (hx_bound 3))).congr'
        (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      dsimp [w]; rw [sub_systemMatrix_mulVec]; simp [neg_mul]
    · refine ((hchi1 (hx_bound 0)).neg_left.add (hchi2 (hx_bound 1))).congr'
        (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      dsimp [w]; rw [sub_systemMatrix_mulVec]; simp [neg_mul]
  obtain ⟨c, hc, hdet_red_lb⟩ := exists_pos_eventually_le_abs_det_reducedSystemMatrix P
  obtain ⟨_, _, hdet_sys_lb⟩ := exists_pos_eventually_le_abs_det_systemMatrix P
  obtain ⟨B, hB, hmat_ub⟩ := systemMatrix_entries_eventually_bounded P
  rw [isLittleO_iff]
  intro ε hε
  have hB3_pos : 0 < 24 * B ^ 3 := by positivity
  let δ : ℝ := (ε * c) / (24 * B ^ 3)
  have hδ : 0 < δ := by positivity
  have hw0 := (isLittleO_iff.mp (hw_littleO 0)) hδ
  have hw1 := (isLittleO_iff.mp (hw_littleO 1)) hδ
  have hw2 := (isLittleO_iff.mp (hw_littleO 2)) hδ
  have hw3 := (isLittleO_iff.mp (hw_littleO 3)) hδ
  filter_upwards [eventually_gt_atTop (0 : ℝ), hdet_red_lb, hdet_sys_lb, hmat_ub,
    hw0, hw1, hw2, hw3] with p hp hred_lb hsys_lb hmat h0 h1 h2 h3
  have hred_pos : 0 < |Matrix.det (reducedSystemMatrix P p)| :=
    (mul_pos hc (zpow_pos hp _)).trans_le hred_lb
  have hsys_pos : 0 < |Matrix.det (systemMatrix P p)| :=
    (mul_pos (by positivity) (zpow_pos hp _)).trans_le hsys_lb
  have heq_vec := cramerVec_sub_reducedCramerVec_eq P (abs_pos.mp hsys_pos) (abs_pos.mp hred_pos)
    (G₁ p) (G₂ p) (R_l1 p) (R_l2 p)
  have heq_j : x_ex p j - reducedCramerVec P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) j =
      -(Matrix.det (reducedSystemMatrix P p))⁻¹ *
        Matrix.det ((reducedSystemMatrix P p).updateCol j (w p)) := by
    have := congrFun heq_vec j
    simpa [x_ex, w, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Matrix.cramer_apply] using this
  have hw_all : ∀ i : Fin 4, |w p i| ≤ δ * p ^ (-((n + 1 : ℕ) : ℤ)) := by
    intro i; fin_cases i
    · simpa [Real.norm_eq_abs, abs_of_pos hp] using h0
    · simpa [Real.norm_eq_abs, abs_of_pos hp] using h1
    · simpa [Real.norm_eq_abs, abs_of_pos hp] using h2
    · simpa [Real.norm_eq_abs, abs_of_pos hp] using h3
  have hnum : |Matrix.det ((reducedSystemMatrix P p).updateCol j (w p))| ≤
      24 * B ^ 3 * (δ * p ^ (-((n + 1 : ℕ) : ℤ))) :=
    abs_det_updateCol_le hB.le (mul_nonneg hδ.le (zpow_pos hp _).le) hmat.2 j hw_all
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq_j, abs_mul, abs_neg, abs_inv,
    abs_of_pos (zpow_pos hp _)]
  calc |Matrix.det (reducedSystemMatrix P p)|⁻¹ *
        |Matrix.det ((reducedSystemMatrix P p).updateCol j (w p))|
      ≤ (c * p ^ (-1 : ℤ))⁻¹ * (24 * B ^ 3 * (δ * p ^ (-((n + 1 : ℕ) : ℤ)))) :=
        mul_le_mul (inv_anti₀ (mul_pos hc (zpow_pos hp _)) hred_lb) hnum
          (abs_nonneg _) (inv_nonneg.mpr (mul_pos hc (zpow_pos hp _)).le)
    _ = ε * p ^ (-(n : ℤ)) := by
        have hz : p ^ (-((n + 1 : ℕ) : ℤ)) = p ^ (-1 : ℤ) * p ^ (-(n : ℤ)) := by
          rw [← zpow_add₀ hp.ne']; congr 1; push_cast; ring
        rw [hz, mul_inv]
        dsimp [δ]
        have h1 : (p ^ (-1 : ℤ))⁻¹ * p ^ (-1 : ℤ) = 1 := inv_mul_cancel₀ (zpow_ne_zero _ hp.ne')
        calc c⁻¹ * (p ^ (-1 : ℤ))⁻¹ * (24 * B ^ 3 * ((ε * c / (24 * B ^ 3)) *
              (p ^ (-1 : ℤ) * p ^ (-(n : ℤ)))))
            = ((p ^ (-1 : ℤ))⁻¹ * p ^ (-1 : ℤ)) * (c⁻¹ * c) *
                ((24 * B ^ 3) / (24 * B ^ 3)) * (ε * p ^ (-(n : ℤ))) := by ring
          _ = 1 * 1 * 1 * (ε * p ^ (-(n : ℤ))) := by
              rw [h1, inv_mul_cancel₀ hc.ne', div_self hB3_pos.ne']
          _ = ε * p ^ (-(n : ℤ)) := by ring

/-- Super-polynomial proximity `cramerUL1 - reducedCramerVec 0 = o(p^{-n})` as $p \to +\infty$. -/
theorem cramerUL1_sub_reducedCramerVec_isLittleO
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (n : ℕ) :
    (fun p : ℝ ↦
      cramerUL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        reducedCramerVec P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) 0) =o[atTop]
      (fun p : ℝ ↦ p ^ (-(n : ℤ))) :=
  cramer_coord_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 0 n

/-- Super-polynomial proximity `cramerUxL1 - reducedCramerVec 1 = o(p^{-n})` as $p \to +\infty$. -/
theorem cramerUxL1_sub_reducedCramerVec_isLittleO
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (n : ℕ) :
    (fun p : ℝ ↦
      cramerUxL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        reducedCramerVec P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) 1) =o[atTop]
      (fun p : ℝ ↦ p ^ (-(n : ℤ))) :=
  cramer_coord_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 1 n

/-- Super-polynomial proximity `cramerUL2 - reducedCramerVec 2 = o(p^{-n})` as $p \to +\infty$. -/
theorem cramerUL2_sub_reducedCramerVec_isLittleO
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (n : ℕ) :
    (fun p : ℝ ↦
      cramerUL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        reducedCramerVec P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) 2) =o[atTop]
      (fun p : ℝ ↦ p ^ (-(n : ℤ))) :=
  cramer_coord_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 2 n

/-- Super-polynomial proximity `cramerUxL2 - reducedCramerVec 3 = o(p^{-n})` as $p \to +\infty$. -/
theorem cramerUxL2_sub_reducedCramerVec_isLittleO
    (P : ReactionDiffusionParams) [hP : IsAdmissibleParams P]
    {G₁ G₂ R_l1 R_l2 : ℝ → ℝ}
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (n : ℕ) :
    (fun p : ℝ ↦
      cramerUxL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        reducedCramerVec P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) 3) =o[atTop]
      (fun p : ℝ ↦ p ^ (-(n : ℤ))) :=
  cramer_coord_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 3 n

/-!
### Section 5: Section 5 Cases 1--4 Asymptotics Directly on Exact Cramer Boundary Traces
-/

private lemma eventually_mulVec_reducedCramerVec (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (G₁ G₂ R_l1 R_l2 : ℝ → ℝ) :
    ∀ᶠ p : ℝ in atTop,
      Matrix.mulVec (reducedSystemMatrix P p)
        (reducedCramerVec P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p)) =
      ![G₁ p, G₂ p, R_l1 p, R_l2 p] :=
  (det_reducedSystemMatrix_ne_zero_eventually P).mono fun p hdet ↦
    mulVec_reducedCramerVec P hdet (G₁ p) (G₂ p) (R_l1 p) (R_l2 p)

private lemma isBigO_realLaplaceTransform_of_ftc {g g' : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g' (volume.restrict (Ioi 0)))
    (hg_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g' volume 0 t)
    (hg_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * g' t) (Ioi 0))
    (hg_ftc : ∀ t > (0 : ℝ), g t = g 0 + ∫ τ in (0 : ℝ)..t, g' τ)
    (hGq : LaplaceTransform.realLaplaceTransform g' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    LaplaceTransform.realLaplaceTransform g =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h1 : (fun p : ℝ ↦ g 0 / p) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound |g 0| ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp1
    have hp : 0 < p := by linarith
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_div, abs_of_pos hp]
    exact div_le_self (abs_nonneg _) hp1
  have h2 : (fun p : ℝ ↦ LaplaceTransform.realLaplaceTransform g' p / p) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    obtain ⟨C, hC⟩ := hGq.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), hC] with p hp1 hpC
    have hp : 0 < p := by linarith
    simp only [Real.norm_eq_abs, norm_one, mul_one] at hpC ⊢
    rw [abs_div, abs_of_pos hp]
    exact (div_le_self (abs_nonneg _) hp1).trans hpC
  refine (h1.add h2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hg_ev] with p hp hp_int
  rw [(LaplaceTransform.realLaplaceTransform_add_intervalIntegral
    hg_meas hg_int hp_int hp hg_ftc).2]
  ring

private lemma zpow_neg_three_isBigO_rpow_neg_five_halves :
    (fun p : ℝ ↦ p ^ (-3 : ℤ)) =O[atTop] (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp1
  have hp : 0 < p := by linarith
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (zpow_pos hp _), abs_of_pos (Real.rpow_pos_of_pos hp _),
    ← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)

/-- Section 5 Case 1 ($\beta_1 \ne 0$, $\beta_2 \ne 0$) boundary approximation theorem directly
for the exact Section 4 Cramer traces `cramerUL1`, `cramerUxL1`, `cramerUL2`, `cramerUxL2`. -/
theorem cramer_case1_isBigO (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ ≠ 0) (hβ₂ : P.β₂ ≠ 0)
    {G₁ G₂ R_l1 R_l2 G₁q Rq_l1 G₂q Rq_l2 : ℝ → ℝ} (g₁0 rl1_0 g₂0 rl2_0 : ℝ)
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun p : ℝ ↦
      cramerUL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUL1 P.a P.b P.α₁ P.β₁ G₁ R_l1 p) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) ∧
    (fun p : ℝ ↦
      cramerUxL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUxL1 P.a P.b P.α₁ P.β₁ G₁ R_l1 G₁q Rq_l1 g₁0 rl1_0 p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-2 : ℤ)) ∧
    (fun p : ℝ ↦
      cramerUL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUL2 P.a P.b P.α₂ P.β₂ G₂ R_l2 p) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) ∧
    (fun p : ℝ ↦
      cramerUxL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUxL2 P.a P.b P.α₂ P.β₂ G₂ R_l2 G₂q Rq_l2 g₂0 rl2_0 p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-2 : ℤ)) := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ :=
    laplaceApprox_case1_isBigO P hβ₁ hβ₂ g₁0 rl1_0 g₂0 rl2_0 hG₁ hRl1 hG₂ hRl2
      (eventually_mulVec_reducedCramerVec P G₁ G₂ R_l1 R_l2)
  have h2 : (fun p : ℝ ↦ p ^ (-(2 : ℕ) : ℤ)) = (fun p : ℝ ↦ p ^ (-2 : ℤ)) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h2]; simpa only [sub_add_sub_cancel] using
      (cramerUL1_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 2).isBigO.add hr1
  · rw [← h2]; simpa only [sub_add_sub_cancel] using
      (cramerUxL1_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 2).isBigO.add hr2
  · rw [← h2]; simpa only [sub_add_sub_cancel] using
      (cramerUL2_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 2).isBigO.add hr3
  · rw [← h2]; simpa only [sub_add_sub_cancel] using
      (cramerUxL2_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 2).isBigO.add hr4

/-- Section 5 Case 2 ($\beta_1 \ne 0$, $\beta_2 = 0$) boundary approximation theorem directly
for the exact Section 4 Cramer traces `cramerUL1`, `cramerUxL1`, `cramerUL2`, `cramerUxL2`. -/
theorem cramer_case2_isBigO (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ ≠ 0) (hβ₂ : P.β₂ = 0)
    {G₁ R_l1 G₁q Rq_l1 g₂ g₂' r_l2 r_l2' : ℝ → ℝ} (g₁0 rl1_0 : ℝ)
    (hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hg₂_meas : AEStronglyMeasurable g₂' (volume.restrict (Ioi 0)))
    (hg₂_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g₂' volume 0 t)
    (hg₂_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * g₂' t) (Ioi 0))
    (hg₂_ftc : ∀ t > (0 : ℝ), g₂ t = g₂ 0 + ∫ τ in (0 : ℝ)..t, g₂' τ)
    (hr₂_meas : AEStronglyMeasurable r_l2' (volume.restrict (Ioi 0)))
    (hr₂_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable r_l2' volume 0 t)
    (hr₂_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * r_l2' t) (Ioi 0))
    (hr₂_ftc : ∀ t > (0 : ℝ), r_l2 t = r_l2 0 + ∫ τ in (0 : ℝ)..t, r_l2' τ)
    (hG₂q : LaplaceTransform.realLaplaceTransform g₂' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hR₂q : LaplaceTransform.realLaplaceTransform r_l2' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    let G₂ : ℝ → ℝ := LaplaceTransform.realLaplaceTransform g₂
    let R_l2 : ℝ → ℝ := LaplaceTransform.realLaplaceTransform r_l2
    (fun p : ℝ ↦
      cramerUL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUL1 P.a P.b P.α₁ P.β₁ G₁ R_l1 p) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) ∧
    (fun p : ℝ ↦
      cramerUxL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUxL1 P.a P.b P.α₁ P.β₁ G₁ R_l1 G₁q Rq_l1 g₁0 rl1_0 p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-2 : ℤ)) ∧
    (∀ n : ℕ, (fun p : ℝ ↦
      cramerUL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUL2 P.a P.b P.α₂ 0 G₂ R_l2 p) =o[atTop] (fun p : ℝ ↦ p ^ (-(n : ℤ)))) ∧
    (fun p : ℝ ↦
      cramerUxL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUxL2 P.a P.b P.α₂ 0 G₂ R_l2
          (LaplaceTransform.realLaplaceTransform g₂')
          (LaplaceTransform.realLaplaceTransform r_l2') (g₂ 0) (r_l2 0) p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) := by
  intro G₂ R_l2
  have hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_realLaplaceTransform_of_ftc hg₂_meas hg₂_int hg₂_ev hg₂_ftc hG₂q
  have hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_realLaplaceTransform_of_ftc hr₂_meas hr₂_int hr₂_ev hr₂_ftc hR₂q
  obtain ⟨hr1, hr2, hr3, hr4⟩ :=
    laplaceApprox_case2_isBigO P hβ₁ hβ₂ g₁0 rl1_0 hG₁ hRl1
      hg₂_meas hg₂_int hg₂_ev hg₂_ftc hr₂_meas hr₂_int hr₂_ev hr₂_ftc hG₂q hR₂q
      (eventually_mulVec_reducedCramerVec P G₁ G₂ R_l1 R_l2)
  have h2 : (fun p : ℝ ↦ p ^ (-(2 : ℕ) : ℤ)) = (fun p : ℝ ↦ p ^ (-2 : ℤ)) := rfl
  refine ⟨?_, ?_, fun n ↦ ?_, ?_⟩
  · rw [← h2]; simpa only [sub_add_sub_cancel] using
      (cramerUL1_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 2).isBigO.add hr1
  · rw [← h2]; simpa only [sub_add_sub_cancel] using
      (cramerUxL1_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 2).isBigO.add hr2
  · refine (cramerUL2_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 n).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hr3] with p hp; rw [hp]
  · have h3 :=
      (cramerUxL2_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 3).trans_isBigO
        zpow_neg_three_isBigO_rpow_neg_five_halves
    simpa only [sub_add_sub_cancel] using h3.isBigO.add hr4

/-- Section 5 Case 3 ($\beta_1 = 0$, $\beta_2 \ne 0$) boundary approximation theorem directly
for the exact Section 4 Cramer traces `cramerUL1`, `cramerUxL1`, `cramerUL2`, `cramerUxL2`. -/
theorem cramer_case3_isBigO (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ = 0) (hβ₂ : P.β₂ ≠ 0)
    {g₁ g₁' r_l1 r_l1' G₂ R_l2 G₂q Rq_l2 : ℝ → ℝ} (g₂0 rl2_0 : ℝ)
    (hg₁_meas : AEStronglyMeasurable g₁' (volume.restrict (Ioi 0)))
    (hg₁_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g₁' volume 0 t)
    (hg₁_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * g₁' t) (Ioi 0))
    (hg₁_ftc : ∀ t > (0 : ℝ), g₁ t = g₁ 0 + ∫ τ in (0 : ℝ)..t, g₁' τ)
    (hr₁_meas : AEStronglyMeasurable r_l1' (volume.restrict (Ioi 0)))
    (hr₁_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable r_l1' volume 0 t)
    (hr₁_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * r_l1' t) (Ioi 0))
    (hr₁_ftc : ∀ t > (0 : ℝ), r_l1 t = r_l1 0 + ∫ τ in (0 : ℝ)..t, r_l1' τ)
    (hG₁q : LaplaceTransform.realLaplaceTransform g₁' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hR₁q : LaplaceTransform.realLaplaceTransform r_l1' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) (hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    let G₁ : ℝ → ℝ := LaplaceTransform.realLaplaceTransform g₁
    let R_l1 : ℝ → ℝ := LaplaceTransform.realLaplaceTransform r_l1
    (∀ n : ℕ, (fun p : ℝ ↦
      cramerUL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUL1 P.a P.b P.α₁ 0 G₁ R_l1 p) =o[atTop] (fun p : ℝ ↦ p ^ (-(n : ℤ)))) ∧
    (fun p : ℝ ↦
      cramerUxL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUxL1 P.a P.b P.α₁ 0 G₁ R_l1
          (LaplaceTransform.realLaplaceTransform g₁')
          (LaplaceTransform.realLaplaceTransform r_l1') (g₁ 0) (r_l1 0) p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) ∧
    (fun p : ℝ ↦
      cramerUL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUL2 P.a P.b P.α₂ P.β₂ G₂ R_l2 p) =O[atTop] (fun p : ℝ ↦ p ^ (-2 : ℤ)) ∧
    (fun p : ℝ ↦
      cramerUxL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUxL2 P.a P.b P.α₂ P.β₂ G₂ R_l2 G₂q Rq_l2 g₂0 rl2_0 p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-2 : ℤ)) := by
  intro G₁ R_l1
  have hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_realLaplaceTransform_of_ftc hg₁_meas hg₁_int hg₁_ev hg₁_ftc hG₁q
  have hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_realLaplaceTransform_of_ftc hr₁_meas hr₁_int hr₁_ev hr₁_ftc hR₁q
  obtain ⟨hr1, hr2, hr3, hr4⟩ :=
    laplaceApprox_case3_isBigO P hβ₁ hβ₂ g₂0 rl2_0
      hg₁_meas hg₁_int hg₁_ev hg₁_ftc hr₁_meas hr₁_int hr₁_ev hr₁_ftc hG₁q hR₁q hG₂ hRl2
      (eventually_mulVec_reducedCramerVec P G₁ G₂ R_l1 R_l2)
  have h2 : (fun p : ℝ ↦ p ^ (-(2 : ℕ) : ℤ)) = (fun p : ℝ ↦ p ^ (-2 : ℤ)) := rfl
  refine ⟨fun n ↦ ?_, ?_, ?_, ?_⟩
  · refine (cramerUL1_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 n).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hr1] with p hp; rw [hp]
  · have h2' :=
      (cramerUxL1_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 3).trans_isBigO
        zpow_neg_three_isBigO_rpow_neg_five_halves
    simpa only [sub_add_sub_cancel] using h2'.isBigO.add hr2
  · rw [← h2]; simpa only [sub_add_sub_cancel] using
      (cramerUL2_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 2).isBigO.add hr3
  · rw [← h2]; simpa only [sub_add_sub_cancel] using
      (cramerUxL2_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 2).isBigO.add hr4

/-- Section 5 Case 4 ($\beta_1 = 0$, $\beta_2 = 0$) boundary approximation theorem directly
for the exact Section 4 Cramer traces `cramerUL1`, `cramerUxL1`, `cramerUL2`, `cramerUxL2`. -/
theorem cramer_case4_isBigO (P : ReactionDiffusionParams)
    [hP : IsAdmissibleParams P] (hβ₁ : P.β₁ = 0) (hβ₂ : P.β₂ = 0)
    {g₁ g₁' r_l1 r_l1' g₂ g₂' r_l2 r_l2' : ℝ → ℝ}
    (hg₁_meas : AEStronglyMeasurable g₁' (volume.restrict (Ioi 0)))
    (hg₁_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g₁' volume 0 t)
    (hg₁_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * g₁' t) (Ioi 0))
    (hg₁_ftc : ∀ t > (0 : ℝ), g₁ t = g₁ 0 + ∫ τ in (0 : ℝ)..t, g₁' τ)
    (hr₁_meas : AEStronglyMeasurable r_l1' (volume.restrict (Ioi 0)))
    (hr₁_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable r_l1' volume 0 t)
    (hr₁_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * r_l1' t) (Ioi 0))
    (hr₁_ftc : ∀ t > (0 : ℝ), r_l1 t = r_l1 0 + ∫ τ in (0 : ℝ)..t, r_l1' τ)
    (hG₁q : LaplaceTransform.realLaplaceTransform g₁' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hR₁q : LaplaceTransform.realLaplaceTransform r_l1' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hg₂_meas : AEStronglyMeasurable g₂' (volume.restrict (Ioi 0)))
    (hg₂_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable g₂' volume 0 t)
    (hg₂_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * g₂' t) (Ioi 0))
    (hg₂_ftc : ∀ t > (0 : ℝ), g₂ t = g₂ 0 + ∫ τ in (0 : ℝ)..t, g₂' τ)
    (hr₂_meas : AEStronglyMeasurable r_l2' (volume.restrict (Ioi 0)))
    (hr₂_int : ∀ t ≥ (0 : ℝ), IntervalIntegrable r_l2' volume 0 t)
    (hr₂_ev : ∀ᶠ p : ℝ in atTop, IntegrableOn (fun t ↦ Real.exp (-p * t) * r_l2' t) (Ioi 0))
    (hr₂_ftc : ∀ t > (0 : ℝ), r_l2 t = r_l2 0 + ∫ τ in (0 : ℝ)..t, r_l2' τ)
    (hG₂q : LaplaceTransform.realLaplaceTransform g₂' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hR₂q : LaplaceTransform.realLaplaceTransform r_l2' =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    let G₁ : ℝ → ℝ := LaplaceTransform.realLaplaceTransform g₁
    let G₂ : ℝ → ℝ := LaplaceTransform.realLaplaceTransform g₂
    let R_l1 : ℝ → ℝ := LaplaceTransform.realLaplaceTransform r_l1
    let R_l2 : ℝ → ℝ := LaplaceTransform.realLaplaceTransform r_l2
    (∀ n : ℕ, (fun p : ℝ ↦
      cramerUL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUL1 P.a P.b P.α₁ 0 G₁ R_l1 p) =o[atTop] (fun p : ℝ ↦ p ^ (-(n : ℤ)))) ∧
    (fun p : ℝ ↦
      cramerUxL1 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUxL1 P.a P.b P.α₁ 0 G₁ R_l1
          (LaplaceTransform.realLaplaceTransform g₁')
          (LaplaceTransform.realLaplaceTransform r_l1') (g₁ 0) (r_l1 0) p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) ∧
    (∀ n : ℕ, (fun p : ℝ ↦
      cramerUL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUL2 P.a P.b P.α₂ 0 G₂ R_l2 p) =o[atTop] (fun p : ℝ ↦ p ^ (-(n : ℤ)))) ∧
    (fun p : ℝ ↦
      cramerUxL2 P p (G₁ p) (G₂ p) (R_l1 p) (R_l2 p) -
        laplaceApproxUxL2 P.a P.b P.α₂ 0 G₂ R_l2
          (LaplaceTransform.realLaplaceTransform g₂')
          (LaplaceTransform.realLaplaceTransform r_l2') (g₂ 0) (r_l2 0) p) =O[atTop]
      (fun p : ℝ ↦ p ^ (-(5 / 2 : ℝ))) := by
  intro G₁ G₂ R_l1 R_l2
  have hG₁ : G₁ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_realLaplaceTransform_of_ftc hg₁_meas hg₁_int hg₁_ev hg₁_ftc hG₁q
  have hRl1 : R_l1 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_realLaplaceTransform_of_ftc hr₁_meas hr₁_int hr₁_ev hr₁_ftc hR₁q
  have hG₂ : G₂ =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_realLaplaceTransform_of_ftc hg₂_meas hg₂_int hg₂_ev hg₂_ftc hG₂q
  have hRl2 : R_l2 =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_realLaplaceTransform_of_ftc hr₂_meas hr₂_int hr₂_ev hr₂_ftc hR₂q
  obtain ⟨hr1, hr2, hr3, hr4⟩ :=
    laplaceApprox_case4_isBigO P hβ₁ hβ₂
      hg₁_meas hg₁_int hg₁_ev hg₁_ftc hr₁_meas hr₁_int hr₁_ev hr₁_ftc hG₁q hR₁q
      hg₂_meas hg₂_int hg₂_ev hg₂_ftc hr₂_meas hr₂_int hr₂_ev hr₂_ftc hG₂q hR₂q
      (eventually_mulVec_reducedCramerVec P G₁ G₂ R_l1 R_l2)
  refine ⟨fun n ↦ ?_, ?_, fun n ↦ ?_, ?_⟩
  · refine (cramerUL1_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 n).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hr1] with p hp; rw [hp]
  · have h2 :=
      (cramerUxL1_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 3).trans_isBigO
        zpow_neg_three_isBigO_rpow_neg_five_halves
    simpa only [sub_add_sub_cancel] using h2.isBigO.add hr2
  · refine (cramerUL2_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 n).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hr3] with p hp; rw [hp]
  · have h4 :=
      (cramerUxL2_sub_reducedCramerVec_isLittleO P hG₁ hG₂ hRl1 hRl2 3).trans_isBigO
        zpow_neg_three_isBigO_rpow_neg_five_halves
    simpa only [sub_add_sub_cancel] using h4.isBigO.add hr4

end Papers.arxiv_2305_12911
