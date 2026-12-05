module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15459.POptimAlgebra
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 3 Classification for Pointwise P-Optimization

Formalizes Case 3 (generic symmetric data `¬(d₁₁ = d₂₂ ∧ dₛ = 0)` and `d₁₁ ≠ -d₂₂`) of the
pointwise Frobenius matrix optimization problem from Section 2.2 of Bertens, Anthonissen, ten
Thije Boonkkamp, and IJzerman (arXiv:2303.15459): proof that `λ ≠ ±1` and `det(Λ_mat(λ)) ≠ 0`,
exact KKT coordinate bijection, and unconditional IVT root and KKT solution existence in
`(-1, 1)` and `(1, ∞)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_15459

noncomputable section

open scoped Matrix

/-! ### 3. Case 3: Generic Symmetric Data (`¬(d₁₁ = d₂₂ ∧ dₛ = 0) ∧ d₁₁ ≠ -d₂₂`) -/

/-- Value of `quarticLambdaPoly` at `λ = -1`: `(d₁₁ + d₂₂)²`. -/
theorem case3_quartic_at_neg_one (d₁₁ d₂₂ dₛ f : ℝ) :
    quarticLambdaPoly d₁₁ d₂₂ dₛ f (-1) = (d₁₁ + d₂₂) ^ 2 := by
  rw [quarticLambdaPoly_apply]; ring

/-- Value of `quarticLambdaPoly` at `λ = 1`: `-((d₁₁ - d₂₂)² + 4 dₛ²)`. -/
theorem case3_quartic_at_one (d₁₁ d₂₂ dₛ f : ℝ) :
    quarticLambdaPoly d₁₁ d₂₂ dₛ f 1 = -((d₁₁ - d₂₂) ^ 2 + 4 * dₛ ^ 2) := by
  rw [quarticLambdaPoly_apply]; ring

/-- In Case 3, every root `λ` of `quarticLambdaPoly` satisfies `λ ≠ 1`, `λ ≠ -1`, and
`det(Λ_mat(λ)) ≠ 0`. -/
theorem case3_lambda_ne_pm_one {d₁₁ d₂₂ dₛ f lam : ℝ}
    (hc1 : ¬(d₁₁ = d₂₂ ∧ dₛ = 0)) (hc2 : d₁₁ ≠ -d₂₂)
    (hq : quarticLambdaPoly d₁₁ d₂₂ dₛ f lam = 0) :
    lam ≠ 1 ∧ lam ≠ -1 ∧ (lambdaMatrix lam).det ≠ 0 := by
  have h1 : lam ≠ 1 := by
    intro h; subst h; rw [case3_quartic_at_one] at hq
    have hds_sq : dₛ ^ 2 = 0 := by linarith [sq_nonneg (d₁₁ - d₂₂), sq_nonneg dₛ]
    have hd_sq : (d₁₁ - d₂₂) ^ 2 = 0 := by linarith [sq_nonneg (d₁₁ - d₂₂), sq_nonneg dₛ]
    exact hc1 ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hd_sq), sq_eq_zero_iff.mp hds_sq⟩
  have h2 : lam ≠ -1 := by
    intro h; subst h; rw [case3_quartic_at_neg_one] at hq
    exact hc2 (by linarith [sq_eq_zero_iff.mp hq])
  exact ⟨h1, h2, (det_lambdaMatrix_ne_zero_iff lam).mpr ⟨h1, h2⟩⟩

/-- Exact KKT bijection in Case 3: `(p₁₁, p₂₂, p₁₂, λ)` satisfies `IsPKKT` iff `λ` is a root of
`quarticLambdaPoly` and `(p₁₁, p₂₂, p₁₂)` equals `Λ_mat(λ)⁻¹ *ᵥ d`. -/
theorem case3_isPKKT_iff {d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam : ℝ}
    (hc1 : ¬(d₁₁ = d₂₂ ∧ dₛ = 0)) (hc2 : d₁₁ ≠ -d₂₂) :
    IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam ↔
      quarticLambdaPoly d₁₁ d₂₂ dₛ f lam = 0 ∧
        p₁₁ = (lam * d₂₂ - d₁₁) / (lam ^ 2 - 1) ∧
        p₂₂ = (lam * d₁₁ - d₂₂) / (lam ^ 2 - 1) ∧
        p₁₂ = dₛ / (1 - lam) := by
  constructor
  · intro hpk
    have hq := quarticLambdaPoly_eq_zero_of_isPKKT hpk
    obtain ⟨h1, h2, _⟩ := case3_lambda_ne_pm_one hc1 hc2 hq
    have hlin := ((isPKKT_iff_lambdaMatrix d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam).mp hpk).1
    rw [lambdaMatrix_mulVec_eq_iff_coords h1 h2] at hlin
    exact ⟨hq, hlin⟩
  · rintro ⟨hq, hp11, hp22, hp12⟩
    obtain ⟨h1, h2, _⟩ := case3_lambda_ne_pm_one hc1 hc2 hq
    rw [isPKKT_iff_lambdaMatrix]
    refine ⟨(lambdaMatrix_mulVec_eq_iff_coords h1 h2 p₁₁ p₂₂ p₁₂ d₁₁ d₂₂ dₛ).mpr
      ⟨hp11, hp22, hp12⟩, ?_⟩
    have hne : lam ^ 2 - 1 ≠ 0 := by
      rw [show lam ^ 2 - 1 = (lam - 1) * (lam + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (by intro h; apply h2; linarith)
    have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hident : (lam ^ 2 - 1) ^ 2 * (p₁₁ * p₂₂ - p₁₂ ^ 2 + f ^ 2) =
        quarticLambdaPoly d₁₁ d₂₂ dₛ f lam := by
      rw [hp11, hp22, hp12, quarticLambdaPoly_apply]; field_simp [hne, h1m]; ring
    rw [hq] at hident
    linarith [(mul_eq_zero.mp hident).resolve_left (pow_ne_zero 2 hne)]

/-- Unconditional root existence in Case 3 for `f ≠ 0`: `quarticLambdaPoly` has a root in
`(-1, 1)` and a root in `(1, ∞)`. -/
theorem case3_exists_roots_in_intervals {d₁₁ d₂₂ dₛ f : ℝ}
    (hc1 : ¬(d₁₁ = d₂₂ ∧ dₛ = 0)) (hc2 : d₁₁ ≠ -d₂₂) (hf : f ≠ 0) :
    (∃ lam₁ ∈ Set.Ioo (-1 : ℝ) 1, quarticLambdaPoly d₁₁ d₂₂ dₛ f lam₁ = 0) ∧
      (∃ lam₂ ∈ Set.Ioi (1 : ℝ), quarticLambdaPoly d₁₁ d₂₂ dₛ f lam₂ = 0) := by
  let Q : ℝ → ℝ := fun lam ↦ quarticLambdaPoly d₁₁ d₂₂ dₛ f lam
  have hcont : Continuous Q := by
    simp only [Q]; simp_rw [quarticLambdaPoly_def]
    refine ((continuous_const.mul (((continuous_id.pow 2).sub continuous_const).pow 2)).add
      (continuous_const.mul ((continuous_id.add continuous_const).pow 2))).sub
      (continuous_const.mul continuous_id)
  have hQm1 : 0 < Q (-1) := by
    simp only [Q, case3_quartic_at_neg_one]
    exact sq_pos_of_ne_zero (by intro h; apply hc2; linarith)
  have hQ1 : Q 1 < 0 := by
    simp only [Q, case3_quartic_at_one]
    have hpos : 0 < (d₁₁ - d₂₂) ^ 2 + 4 * dₛ ^ 2 := by
      by_contra hle
      have hds_sq : dₛ ^ 2 = 0 := by linarith [sq_nonneg (d₁₁ - d₂₂), sq_nonneg dₛ]
      have hd_sq : (d₁₁ - d₂₂) ^ 2 = 0 := by linarith [sq_nonneg (d₁₁ - d₂₂), sq_nonneg dₛ]
      exact hc1 ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hd_sq), sq_eq_zero_iff.mp hds_sq⟩
    linarith
  have hroot1 : ∃ lam₁ ∈ Set.Ioo (-1 : ℝ) 1, Q lam₁ = 0 := by
    obtain ⟨lam₁, hIcc, hzero⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
      hcont.continuousOn ⟨le_of_lt hQ1, le_of_lt hQm1⟩
    exact ⟨lam₁, ⟨lt_of_le_of_ne hIcc.1 (fun h ↦ by rw [← h] at hzero; linarith),
      lt_of_le_of_ne hIcc.2 (fun h ↦ by rw [h] at hzero; linarith)⟩, hzero⟩
  have hroot2 : ∃ lam₂ ∈ Set.Ioi (1 : ℝ), Q lam₂ = 0 := by
    let K : ℝ := 4 * |d₁₁ * d₂₂ - dₛ ^ 2| + (d₁₁ + d₂₂) ^ 2
    let M : ℝ := 2 + 2 * (K + 1) / f ^ 2
    have hf2 : 0 < f ^ 2 := sq_pos_of_ne_zero hf
    have hK : 0 ≤ K := add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_nonneg _)
    have hM2 : 2 ≤ M := by
      have hdiv : 0 ≤ 2 * (K + 1) / f ^ 2 :=
        div_nonneg (mul_nonneg (by norm_num) (by linarith)) hf2.le
      linarith
    have hQM : 0 < Q M := by
      have hM_nonneg : 0 ≤ M := by linarith
      have hM_sq_diff : (M + 1) ^ 2 ≤ 4 * M ^ 2 := by
        have hfac : 0 ≤ (3 * M + 1) * (M - 1) := mul_nonneg (by linarith) (by linarith)
        linarith [show 4 * M ^ 2 - (M + 1) ^ 2 = (3 * M + 1) * (M - 1) by ring]
      have hbd_b : -(4 * |d₁₁ * d₂₂ - dₛ ^ 2| * M ^ 2) ≤ (d₁₁ * d₂₂ - dₛ ^ 2) * (M + 1) ^ 2 := by
        have h2 : -(d₁₁ * d₂₂ - dₛ ^ 2) * (M + 1) ^ 2 ≤ |d₁₁ * d₂₂ - dₛ ^ 2| * (4 * M ^ 2) :=
          mul_le_mul (neg_le_abs _) hM_sq_diff (sq_nonneg _) (abs_nonneg _)
        linarith
      have hbd_c : (d₁₁ + d₂₂) ^ 2 * M ≤ (d₁₁ + d₂₂) ^ 2 * M ^ 2 := by
        have hMle : M ≤ M ^ 2 := by
          have hfac : 0 ≤ M * (M - 1) := mul_nonneg hM_nonneg (by linarith)
          linarith [show M ^ 2 - M = M * (M - 1) by ring]
        exact mul_le_mul_of_nonneg_left hMle (sq_nonneg _)
      have hdom : K < (1 / 2 : ℝ) * f ^ 2 * M ^ 2 := by
        have hmul : 2 * (K + 1) ≤ f ^ 2 * M := by
          rw [mul_comm (f ^ 2) M]
          exact (div_le_iff₀ hf2).mp (by linarith : 2 * (K + 1) / f ^ 2 ≤ M)
        have h2M : 2 * M ≤ M ^ 2 := by
          have hfac : 0 ≤ M * (M - 2) := mul_nonneg hM_nonneg (by linarith)
          linarith [show M ^ 2 - 2 * M = M * (M - 2) by ring]
        have hmul2 : (1 / 2 : ℝ) * f ^ 2 * (2 * M) ≤ (1 / 2 : ℝ) * f ^ 2 * M ^ 2 :=
          mul_le_mul_of_nonneg_left h2M (mul_nonneg (by norm_num) hf2.le)
        have hhalf_eq : (1 / 2 : ℝ) * f ^ 2 * (2 * M) = f ^ 2 * M := by ring
        linarith
      have hf_term : (1 / 2 : ℝ) * f ^ 2 * M ^ 4 ≤ f ^ 2 * (M ^ 2 - 1) ^ 2 := by
        have hM2_ge4 : 4 ≤ M ^ 2 := by
          have hfac : 0 ≤ (M - 2) * (M + 2) := mul_nonneg (by linarith) (by linarith)
          linarith [show M ^ 2 - 4 = (M - 2) * (M + 2) by ring]
        have hfac1 : (3 / 4 : ℝ) * M ^ 2 ≤ M ^ 2 - 1 := by linarith
        have hfac2 : (1 / 2 : ℝ) * M ^ 4 ≤ (M ^ 2 - 1) ^ 2 := by
          have hsq : ((3 / 4 : ℝ) * M ^ 2) ^ 2 ≤ (M ^ 2 - 1) ^ 2 := by
            simpa only [sq] using
              mul_self_le_mul_self (mul_nonneg (by norm_num) (sq_nonneg M)) hfac1
          have hpow4 : (1 / 2 : ℝ) * M ^ 4 ≤ ((3 / 4 : ℝ) * M ^ 2) ^ 2 := by
            have h0 : 0 ≤ (1 / 16 : ℝ) * (M ^ 2) ^ 2 :=
              mul_nonneg (by norm_num) (sq_nonneg (M ^ 2))
            linarith [show ((3 / 4 : ℝ) * M ^ 2) ^ 2 - (1 / 2 : ℝ) * M ^ 4 =
              (1 / 16 : ℝ) * (M ^ 2) ^ 2 by ring]
          linarith
        calc
          (1 / 2 : ℝ) * f ^ 2 * M ^ 4 = f ^ 2 * ((1 / 2 : ℝ) * M ^ 4) := by ring
          _ ≤ f ^ 2 * (M ^ 2 - 1) ^ 2 := mul_le_mul_of_nonneg_left hfac2 hf2.le
      have hQ_lb : M ^ 2 * ((1 / 2 : ℝ) * f ^ 2 * M ^ 2 - K) ≤ Q M := by
        have hexp1 : M ^ 2 * ((1 / 2 : ℝ) * f ^ 2 * M ^ 2 - K) =
            (1 / 2 : ℝ) * f ^ 2 * M ^ 4 - 4 * |d₁₁ * d₂₂ - dₛ ^ 2| * M ^ 2 -
              (d₁₁ + d₂₂) ^ 2 * M ^ 2 := by
          dsimp only [K]; ring
        have hexp2 : Q M = f ^ 2 * (M ^ 2 - 1) ^ 2 + (d₁₁ * d₂₂ - dₛ ^ 2) * (M + 1) ^ 2 -
            (d₁₁ + d₂₂) ^ 2 * M := by
          simp only [Q, quarticLambdaPoly_apply]
        linarith
      exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)) hQ_lb
    obtain ⟨lam₂, hIcc, hzero⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ M)
      hcont.continuousOn ⟨le_of_lt hQ1, le_of_lt hQM⟩
    exact ⟨lam₂, lt_of_le_of_ne hIcc.1 (fun h ↦ by rw [← h] at hzero; linarith), hzero⟩
  exact ⟨hroot1, hroot2⟩

private theorem isPKKT_lam_unique {d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam₁ lam₂ : ℝ} (hf : f ≠ 0)
    (h1 : IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam₁)
    (h2 : IsPKKT d₁₁ d₂₂ dₛ f p₁₁ p₂₂ p₁₂ lam₂) : lam₁ = lam₂ := by
  rw [isPKKT_iff] at h1 h2
  rcases h1 with ⟨a1, a2, a3, a4⟩; rcases h2 with ⟨b1, b2, b3, _⟩
  by_contra hne
  have hd : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
  have hp22 : p₂₂ = 0 := (mul_eq_zero.mp (by linarith : (lam₁ - lam₂) * p₂₂ = 0)).resolve_left hd
  have hp11 : p₁₁ = 0 := (mul_eq_zero.mp (by linarith : (lam₁ - lam₂) * p₁₁ = 0)).resolve_left hd
  have hp12 : p₁₂ = 0 := (mul_eq_zero.mp (by linarith : (lam₁ - lam₂) * p₁₂ = 0)).resolve_left hd
  rw [hp11, hp22, hp12] at a4
  exact hf (sq_eq_zero_iff.mp (by linarith))

/-- Corollary: unconditionally in Case 3 with `f ≠ 0`, at least two distinct `IsPKKT` solutions
exist (one with `λ₁ ∈ (-1, 1)` and one with `λ₂ ∈ (1, ∞)`). -/
theorem case3_exists_isPKKT {d₁₁ d₂₂ dₛ f : ℝ}
    (hc1 : ¬(d₁₁ = d₂₂ ∧ dₛ = 0)) (hc2 : d₁₁ ≠ -d₂₂) (hf : f ≠ 0) :
    ∃ lam₁ lam₂ p₁₁₁ p₂₂₁ p₁₂₁ p₁₁₂ p₂₂₂ p₁₂₂ : ℝ,
      lam₁ ∈ Set.Ioo (-1 : ℝ) 1 ∧ lam₂ ∈ Set.Ioi (1 : ℝ) ∧ lam₁ ≠ lam₂ ∧
      (p₁₁₁, p₂₂₁, p₁₂₁) ≠ (p₁₁₂, p₂₂₂, p₁₂₂) ∧
      IsPKKT d₁₁ d₂₂ dₛ f p₁₁₁ p₂₂₁ p₁₂₁ lam₁ ∧
      IsPKKT d₁₁ d₂₂ dₛ f p₁₁₂ p₂₂₂ p₁₂₂ lam₂ := by
  obtain ⟨⟨lam₁, hIoo, hq₁⟩, ⟨lam₂, hIoi, hq₂⟩⟩ :=
    case3_exists_roots_in_intervals hc1 hc2 hf
  have hpk₁ : IsPKKT d₁₁ d₂₂ dₛ f ((lam₁ * d₂₂ - d₁₁) / (lam₁ ^ 2 - 1))
      ((lam₁ * d₁₁ - d₂₂) / (lam₁ ^ 2 - 1)) (dₛ / (1 - lam₁)) lam₁ :=
    (case3_isPKKT_iff hc1 hc2).mpr ⟨hq₁, rfl, rfl, rfl⟩
  have hpk₂ : IsPKKT d₁₁ d₂₂ dₛ f ((lam₂ * d₂₂ - d₁₁) / (lam₂ ^ 2 - 1))
      ((lam₂ * d₁₁ - d₂₂) / (lam₂ ^ 2 - 1)) (dₛ / (1 - lam₂)) lam₂ :=
    (case3_isPKKT_iff hc1 hc2).mpr ⟨hq₂, rfl, rfl, rfl⟩
  have hlam_ne : lam₁ ≠ lam₂ := by linarith [hIoo.2, show 1 < lam₂ from hIoi]
  have hp_ne : ((lam₁ * d₂₂ - d₁₁) / (lam₁ ^ 2 - 1), (lam₁ * d₁₁ - d₂₂) / (lam₁ ^ 2 - 1),
      dₛ / (1 - lam₁)) ≠ ((lam₂ * d₂₂ - d₁₁) / (lam₂ ^ 2 - 1),
      (lam₂ * d₁₁ - d₂₂) / (lam₂ ^ 2 - 1), dₛ / (1 - lam₂)) := by
    intro heq
    simp only [Prod.mk.injEq] at heq
    rw [heq.1, heq.2.1, heq.2.2] at hpk₁
    exact hlam_ne (isPKKT_lam_unique hf hpk₁ hpk₂)
  exact ⟨lam₁, lam₂, _, _, _, _, _, _, hIoo, hIoi, hlam_ne, hp_ne, hpk₁, hpk₂⟩

end

end Papers.arxiv_2303_15459
