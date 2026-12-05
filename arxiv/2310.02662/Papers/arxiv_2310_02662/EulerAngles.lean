module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilun Li, "Dynamics and Probability in the
   Toss of a Coin with Symmetric Inhomogeneous Density", arXiv:2310.02662,
   https://arxiv.org/abs/2310.02662. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerEquations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2310_02662.Kinematics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

/-!
# Global Euler-Angle Trajectories and Uniqueness for a Non-Uniform Coin

Global existence, smoothness, uniqueness, and literal Eq. (8) counterexample for Section 3.1 of
Shilun Li, *"Dynamics and Probability in the Toss of a Coin with Symmetric Inhomogeneous Density"*
(`arXiv:2310.02662v1`), under standard Lean axioms.

## Main declarations

- `coinAngMomUnit`, `coinTheta`, `coinPhi`, `coinPsi`: canonical global smooth Euler-angle and
  unit angular-momentum trajectories solving Eq. (9) on $\mathbb{R}$.
- `eq_of_isBodyAngMomSolution_eq_at`: global uniqueness for Eq. (8).
- `isEulerAngleSolution_coinAngles`, `eq_coinAngles_of_isEulerAngleSolution`,
  `existsUnique_isEulerAngleSolution`: global Cauchy existence and uniqueness for Eq. (9) on
  $\theta_0 \in (0, \pi)$ for both `IsUniform` and `IsNonUniform` coins.
- `literal_eq8_violates_norm_and_eq9`: explicit counterexample showing the literal Section 3.1
  Eq. (8) typo fails norm conservation and contradicts Eq. (9).

## Source correspondence

- Section 3.1 (`\label{sec::normal vec}`):
  - `\label{dynamic_equation_L}` (Eq. (8)): `eq_of_isBodyAngMomSolution_eq_at`,
    `literal_eq8_violates_norm_and_eq9`.
  - `\label{dynamic_euqation_angles}` (Eq. (9)): `coinAngMomUnit`, `coinTheta`, `coinPhi`,
    `coinPsi`, `isEulerAngleSolution_coinAngles`, `eq_coinAngles_of_isEulerAngleSolution`,
    `existsUnique_isEulerAngleSolution`.

## Formalization notes

- **Section 3.1, Eq. (8) (`\label{dynamic_equation_L}`, line 234)**:
  `literal_eq8_violates_norm_and_eq9` verifies on `americanHalfDollar` ($0 < I_x < I_y < I_z$) at
  $(\varphi_0, \theta_0) = (\frac{\pi}{6}, \frac{\pi}{3})$ that the exact Eq. (9) trajectory solves
  `IsBodyAngMomSolution` with constant norm $1$ while violating `IsLiteralEq8Solution`, and that
  any solution to the literal Eq. (8) fails to conserve $\|\bm{L}^b(t)\|^2$.
-/

@[expose] public section

namespace Papers.arxiv_2310_02662

private lemma eq_const_of_hasDerivAt_zero (f : ℝ → ℝ) (hf : ∀ t, HasDerivAt f 0 t) (t₁ t₂ : ℝ) :
    f t₁ = f t₂ :=
  is_const_of_deriv_eq_zero (fun t ↦ (hf t).differentiableAt) (fun t ↦ (hf t).deriv) t₁ t₂

/-- Existence of a global unit-norm body angular-momentum trajectory solving `IsBodyAngMomSolution`
for any physical coin (`c.IsUniform ∨ c.IsNonUniform`) and initial orientation
$(\varphi_0, \theta_0)$ with unit speed (`normL = 1`). -/
private lemma exists_unit_isBodyAngMomSolution {c : CoinInertia}
    (hc : c.IsUniform ∨ c.IsNonUniform) (φ₀ θ₀ : ℝ) :
    ∃ l : ℝ → Fin 3 → ℝ, IsBodyAngMomSolution c l ∧ l 0 = unitAngMomBody φ₀ θ₀ := by
  obtain ⟨hx, hy, hz⟩ :=
    hc.elim CoinInertia.IsUniform.isPhysical CoinInertia.IsNonUniform.isPhysical
  let Ω₀ : Fin 3 → ℝ :=
    ![unitAngMomBody φ₀ θ₀ 0 / c.Ix, unitAngMomBody φ₀ θ₀ 1 / c.Iy,
      unitAngMomBody φ₀ θ₀ 2 / c.Iz]
  suffices hΩ : ∃ Ω : ℝ → Fin 3 → ℝ, Dynamics.IsPrincipalEulerSolution c.vec Ω ∧ Ω 0 = Ω₀ by
    obtain ⟨Ω, hsol, h0⟩ := hΩ
    refine ⟨fun t i ↦ c.vec i * Ω t i, ?_, ?_⟩
    · rw [isBodyAngMomSolution_iff_isPrincipalEulerSolution ⟨hx, hy, hz⟩]
      have heq : (fun t i ↦ c.vec i * Ω t i / c.vec i) = Ω := by
        ext t i; fin_cases i <;> simp [hx.ne', hy.ne', hz.ne']
      rwa [heq]
    · ext i; fin_cases i <;> simp [h0, Ω₀, mul_div_cancel₀, hx.ne', hy.ne', hz.ne']
  rcases hc with hunif | ⟨_, hxy, hyz⟩
  · let k : ℝ := ((c.Iz - c.Ix) / c.Ix) * Ω₀ 2
    let Ω : ℝ → Fin 3 → ℝ := fun t ↦
      ![Ω₀ 0 * Real.cos (k * t) - Ω₀ 1 * Real.sin (k * t),
        Ω₀ 0 * Real.sin (k * t) + Ω₀ 1 * Real.cos (k * t), Ω₀ 2]
    refine ⟨Ω, Dynamics.isPrincipalEulerSolution_iff_coords.mpr fun t ↦ ?_,
      by ext i; fin_cases i <;> simp [Ω]⟩
    have hm : HasDerivAt (fun s ↦ k * s) k t := by simpa using (hasDerivAt_id t).const_mul k
    have hcos := (Real.hasDerivAt_cos (k * t)).comp t hm
    have hsin := (Real.hasDerivAt_sin (k * t)).comp t hm
    refine ⟨((hcos.const_mul (Ω₀ 0)).sub (hsin.const_mul (Ω₀ 1))).congr_deriv ?_,
      ((hsin.const_mul (Ω₀ 0)).add (hcos.const_mul (Ω₀ 1))).congr_deriv ?_,
      (hasDerivAt_const t (Ω₀ 2)).congr_deriv ?_⟩ <;>
      simp only [CoinInertia.vec_zero, CoinInertia.vec_one, CoinInertia.vec_two, Ω,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ← hunif.2.1, k] <;> ring
  · let twoK := Dynamics.rotKineticEnergyTwo c.vec Ω₀
    have hC : Dynamics.angularMomentumNormSq c.vec Ω₀ = 1 := by
      simp only [Dynamics.angularMomentumNormSq_apply, CoinInertia.vec_zero, CoinInertia.vec_one,
        CoinInertia.vec_two, Ω₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hdot := unitAngMomBody_dot_self φ₀ θ₀
      simp only [dotProduct, Fin.sum_univ_three] at hdot
      field_simp [hx.ne', hy.ne', hz.ne']; linarith
    have hbds := Dynamics.kineticEnergy_mul_le_normSq_angularMomentum (I := c.vec) (Ω := Ω₀)
      hx.le hxy.le hyz.le
    change c.Ix * twoK ≤ Dynamics.angularMomentumNormSq c.vec Ω₀ ∧
      Dynamics.angularMomentumNormSq c.vec Ω₀ ≤ c.Iz * twoK at hbds
    rw [hC] at hbds
    have hconst_sol : (Ω₀ 1 = 0 ∧ Ω₀ 2 = 0) ∨ (Ω₀ 0 = 0 ∧ Ω₀ 1 = 0) ∨ (Ω₀ 0 = 0 ∧ Ω₀ 2 = 0) →
        ∃ Ω : ℝ → Fin 3 → ℝ, Dynamics.IsPrincipalEulerSolution c.vec Ω ∧ Ω 0 = Ω₀ := by
      rintro (⟨h1, h2⟩ | ⟨h0, h1⟩ | ⟨h0, h2⟩) <;> refine ⟨fun _ ↦ Ω₀, ?_, rfl⟩ <;>
        rw [Dynamics.isPrincipalEulerSolution_iff_coords] <;> intro t <;> simp [*, hasDerivAt_const]
    rcases hbds.1.eq_or_lt with hlow_eq | hlow
    · exact hconst_sol (Or.inl (Dynamics.eq_zero_of_normSq_angularMomentum_eq_mul_zero (I := c.vec)
        (Ω := Ω₀) hx hxy hyz (by
          change Dynamics.angularMomentumNormSq c.vec Ω₀ = c.Ix * twoK
          rw [hC]; exact hlow_eq.symm)))
    rcases hbds.2.eq_or_lt with hhigh_eq | hhigh
    · exact hconst_sol (Or.inr (Or.inl (Dynamics.eq_zero_of_normSq_angularMomentum_eq_mul_two
        (I := c.vec) (Ω := Ω₀) hx hxy hyz (by
          change Dynamics.angularMomentumNormSq c.vec Ω₀ = c.Iz * twoK
          rw [hC]; exact hhigh_eq))))
    by_cases hmid : c.Iy * Ω₀ 1 ^ 2 = twoK
    · exact hconst_sol (Or.inr (Or.inr (Dynamics.eq_zero_of_kineticEnergy_eq_mid (I := c.vec)
        (Ω := Ω₀) hx hz hmid.symm)))
    set k := Dynamics.ellipticModulus c.vec twoK 1
    set A₀ := Dynamics.eulerAmp₀ c.vec twoK 1
    set A₁ := Dynamics.eulerAmp₁ c.vec twoK 1
    set A₂ := Dynamics.eulerAmp₂ c.vec twoK 1
    have hA₀ := Dynamics.eulerAmp₀_pos (I := c.vec) hx hxy hyz hhigh
    have hA₁ := Dynamics.eulerAmp₁_pos (I := c.vec) hx hxy hyz hhigh
    have hA₂ := Dynamics.eulerAmp₂_pos (I := c.vec) hx hxy hyz hlow
    have hsq0 := Dynamics.sq_zero_eq_of_energy_angularMomentum c.vec Ω₀
    have hsq2 := Dynamics.sq_two_eq_of_energy_angularMomentum c.vec Ω₀
    change c.Ix * (c.Iz - c.Ix) * Ω₀ 0 ^ 2 = c.Iz * twoK -
      Dynamics.angularMomentumNormSq c.vec Ω₀ - c.Iy * (c.Iz - c.Iy) * Ω₀ 1 ^ 2 at hsq0
    change c.Iz * (c.Iz - c.Ix) * Ω₀ 2 ^ 2 =
      Dynamics.angularMomentumNormSq c.vec Ω₀ - c.Ix * twoK -
        c.Iy * (c.Iy - c.Ix) * Ω₀ 1 ^ 2 at hsq2
    rw [hC] at hsq0 hsq2
    have hA₀_sq : A₀ ^ 2 = (c.Iz * twoK - 1) / (c.Ix * (c.Iz - c.Ix)) := by
      rw [show A₀ = Dynamics.eulerAmp₀ c.vec twoK 1 from rfl, Dynamics.eulerAmp₀_apply]
      exact Real.sq_sqrt (div_nonneg (sub_pos.mpr hhigh).le
        (mul_nonneg hx.le (sub_pos.mpr (hxy.trans hyz)).le))
    have hA₁_sq : A₁ ^ 2 = (c.Iz * twoK - 1) / (c.Iy * (c.Iz - c.Iy)) := by
      rw [show A₁ = Dynamics.eulerAmp₁ c.vec twoK 1 from rfl, Dynamics.eulerAmp₁_apply]
      exact Real.sq_sqrt (div_nonneg (sub_pos.mpr hhigh).le (mul_nonneg hy.le (sub_pos.mpr hyz).le))
    have hA₂_sq : A₂ ^ 2 = (1 - c.Ix * twoK) / (c.Iz * (c.Iz - c.Ix)) := by
      rw [show A₂ = Dynamics.eulerAmp₂ c.vec twoK 1 from rfl, Dynamics.eulerAmp₂_apply]
      exact Real.sq_sqrt (div_nonneg (sub_pos.mpr hlow).le
        (mul_nonneg hz.le (sub_pos.mpr (hxy.trans hyz)).le))
    have h12ne := (sub_pos.mpr hyz).ne'; have h02ne := (sub_pos.mpr (hxy.trans hyz)).ne'
    have hlowne := (sub_pos.mpr hlow).ne'; have hhighne := (sub_pos.mpr hhigh).ne'
    have hlv1 : (Ω₀ 1 / A₁) ^ 2 + (Ω₀ 0 / A₀) ^ 2 = 1 := by
      rw [div_pow, div_pow, hA₁_sq, hA₀_sq]; field_simp [hx.ne', hy.ne', h12ne, h02ne, hhighne]
      linarith
    have hlv2 : (Ω₀ 2 / A₂) ^ 2 + k ^ 2 * (Ω₀ 1 / A₁) ^ 2 = 1 := by
      have hk_sq : k ^ 2 =
          ((c.Iy - c.Ix) * (c.Iz * twoK - 1)) / ((c.Iz - c.Iy) * (1 - c.Ix * twoK)) := by
        rw [show k = Dynamics.ellipticModulus c.vec twoK 1 from rfl,
          Dynamics.ellipticModulus_sq hxy hyz hlow hhigh, Dynamics.ellipticModulusSq_apply]; rfl
      rw [div_pow, div_pow, hA₂_sq, hA₁_sq, hk_sq]
      have hhighne' : twoK * c.Iz - 1 ≠ 0 := by linarith
      field_simp [hy.ne', hz.ne', h12ne, h02ne, hlowne, hhighne, hhighne']; linarith
    have hsign_sq : ∀ x : ℝ, (if 0 ≤ x then (1 : ℝ) else -1) ^ 2 = 1 := fun x ↦ by
      split_ifs <;> norm_num
    have hsign_eq : ∀ {p x : ℝ}, 0 < p → p ^ 2 = x ^ 2 →
        (if 0 ≤ x then (1 : ℝ) else -1) * p = x := fun {p x} hp hsq ↦ by
      rw [← Real.sqrt_sq hp.le, hsq, Real.sqrt_sq_eq_abs]
      split_ifs with hxp
      · rw [abs_of_nonneg hxp, one_mul]
      · rw [abs_of_neg (not_le.mp hxp)]; ring
    have hmk : ∀ (sx sz u₀ : ℝ), sx ^ 2 = 1 → sz ^ 2 = 1 →
        sx * A₀ * TauCeti.Real.jacobiCnExt k u₀ = Ω₀ 0 →
        A₁ * TauCeti.Real.jacobiSnExt k u₀ = Ω₀ 1 →
        sz * A₂ * TauCeti.Real.jacobiDnExt k u₀ = Ω₀ 2 →
        ∃ Ω : ℝ → Fin 3 → ℝ, Dynamics.IsPrincipalEulerSolution c.vec Ω ∧ Ω 0 = Ω₀ := by
      intro sx sz u₀ hsx hsz m0 m1 m2
      refine ⟨Dynamics.eulerJacobiCurve c.vec twoK 1 sx sz u₀,
        Dynamics.isPrincipalEulerSolution_eulerJacobiCurve hx hxy hyz hlow hhigh hsx hsz u₀, ?_⟩
      ext i; fin_cases i
      · change sx * A₀ * TauCeti.Real.jacobiCnExt k (sx * sz * _ * 0 + u₀) = Ω₀ 0
        rwa [mul_zero, zero_add]
      · change A₁ * TauCeti.Real.jacobiSnExt k (sx * sz * _ * 0 + u₀) = Ω₀ 1
        rwa [mul_zero, zero_add]
      · change sz * A₂ * TauCeti.Real.jacobiDnExt k (sx * sz * _ * 0 + u₀) = Ω₀ 2
        rwa [mul_zero, zero_add]
    have hcn_sq_of : ∀ {u₀}, TauCeti.Real.jacobiSnExt k u₀ = Ω₀ 1 / A₁ →
        (A₀ * TauCeti.Real.jacobiCnExt k u₀) ^ 2 = Ω₀ 0 ^ 2 := fun {u₀} hsn ↦ by
      have hid := TauCeti.Real.jacobiSnExt_sq_add_jacobiCnExt_sq k u₀; rw [hsn] at hid
      rw [mul_pow, show TauCeti.Real.jacobiCnExt k u₀ ^ 2 = (Ω₀ 0 / A₀) ^ 2 by linarith,
        div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hA₀.ne')]
    have hdn_sq_of : ∀ {u₀}, TauCeti.Real.jacobiSnExt k u₀ = Ω₀ 1 / A₁ →
        (A₂ * TauCeti.Real.jacobiDnExt k u₀) ^ 2 = Ω₀ 2 ^ 2 := fun {u₀} hsn ↦ by
      have hid := TauCeti.Real.jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k u₀; rw [hsn] at hid
      rw [mul_pow, show TauCeti.Real.jacobiDnExt k u₀ ^ 2 = (Ω₀ 2 / A₂) ^ 2 by linarith,
        div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hA₂.ne')]
    rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
    · obtain ⟨u₀, hsn, hcn⟩ := TauCeti.Real.exists_jacobiSnExt_cnExt_eq_of_sq_lt_one hk hlv1
      exact hmk 1 (if 0 ≤ Ω₀ 2 then 1 else -1) u₀ (one_pow 2) (hsign_sq _)
        (by rw [one_mul, hcn, mul_div_cancel₀ _ hA₀.ne']) (by rw [hsn, mul_div_cancel₀ _ hA₁.ne'])
        (by rw [mul_assoc]; exact hsign_eq (mul_pos hA₂
          (TauCeti.Real.jacobiDnExt_pos_of_sq_le_one hk.le u₀)) (hdn_sq_of hsn))
    · set y : ℝ := Ω₀ 1 / A₁
      have hlt_one : |y| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]; by_contra hge
        have h0_z : Ω₀ 0 / A₀ = 0 := by nlinarith [sq_nonneg (Ω₀ 0 / A₀)]
        have h2_z : Ω₀ 2 / A₂ = 0 := by
          have hlv2' := hlv2; rw [hk, one_mul] at hlv2'; nlinarith [sq_nonneg (Ω₀ 2 / A₂)]
        apply hmid
        simp [twoK, Dynamics.rotKineticEnergyTwo_apply,
          (div_eq_zero_iff.mp h0_z).resolve_right hA₀.ne',
          (div_eq_zero_iff.mp h2_z).resolve_right hA₂.ne']
      obtain ⟨y_gt, y_lt⟩ := abs_lt.mp hlt_one
      let u₀ : ℝ := Real.log ((1 + y) / (1 - y)) / 2
      have hsn : TauCeti.Real.jacobiSnExt k u₀ = y := by
        rw [TauCeti.Real.jacobiSnExt_of_sq_eq_one hk, Real.tanh_eq,
          div_eq_iff (add_pos (Real.exp_pos u₀) (Real.exp_pos (-u₀))).ne']
        have hm : 0 < 1 - y := by linarith
        have hexp2 : (1 - y) * Real.exp u₀ ^ 2 = 1 + y := by
          rw [sq, ← Real.exp_add, ← two_mul, show 2 * u₀ = Real.log ((1 + y) / (1 - y)) by ring,
            Real.exp_log (div_pos (by linarith) hm), mul_div_cancel₀ _ hm.ne']
        have hprod : Real.exp u₀ * Real.exp (-u₀) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        apply mul_left_cancel₀ (Real.exp_pos u₀).ne'
        dsimp only [y] at hexp2 ⊢; linear_combination hexp2 - (1 + Ω₀ 1 / A₁) * hprod
      exact hmk (if 0 ≤ Ω₀ 0 then 1 else -1) (if 0 ≤ Ω₀ 2 then 1 else -1) u₀
        (hsign_sq _) (hsign_sq _)
        (by rw [mul_assoc]; exact hsign_eq (mul_pos hA₀
          (TauCeti.Real.jacobiCnExt_pos_of_one_le_sq hk.ge u₀)) (hcn_sq_of hsn))
        (by rw [hsn, mul_div_cancel₀ _ hA₁.ne'])
        (by rw [mul_assoc]; exact hsign_eq (mul_pos hA₂
          (TauCeti.Real.jacobiDnExt_pos_of_sq_le_one hk.le u₀)) (hdn_sq_of hsn))
    · obtain ⟨u₀, hsn, hdn⟩ := TauCeti.Real.exists_jacobiSnExt_dnExt_eq_of_one_lt_sq hk hlv2
      exact hmk (if 0 ≤ Ω₀ 0 then 1 else -1) 1 u₀ (hsign_sq _) (one_pow 2)
        (by rw [mul_assoc]; exact hsign_eq (mul_pos hA₀
          (TauCeti.Real.jacobiCnExt_pos_of_one_le_sq hk.le u₀)) (hcn_sq_of hsn))
        (by rw [hsn, mul_div_cancel₀ _ hA₁.ne']) (by rw [one_mul, hdn, mul_div_cancel₀ _ hA₂.ne'])

/-- Canonical global unit-norm body angular-momentum trajectory $\bm{l}^b(t)$ for any coin `c`,
angular-momentum magnitude `normL`, and initial orientation $(\varphi_0, \theta_0)$. -/
noncomputable def coinAngMomUnit (c : CoinInertia) (normL φ₀ θ₀ t : ℝ) : Fin 3 → ℝ :=
  Classical.epsilon
    (fun l : ℝ → Fin 3 → ℝ ↦
      l 0 = unitAngMomBody φ₀ θ₀ ∧ (c.IsUniform ∨ c.IsNonUniform → IsBodyAngMomSolution c l))
    (normL * t)

theorem coinAngMomUnit_def (c : CoinInertia) (normL φ₀ θ₀ t : ℝ) :
    coinAngMomUnit c normL φ₀ θ₀ t =
      Classical.epsilon
        (fun l : ℝ → Fin 3 → ℝ ↦
          l 0 = unitAngMomBody φ₀ θ₀ ∧ (c.IsUniform ∨ c.IsNonUniform → IsBodyAngMomSolution c l))
        (normL * t) := rfl

private lemma coinAngMomUnit_spec (c : CoinInertia) (φ₀ θ₀ : ℝ) :
    let l₁ := Classical.epsilon (fun l : ℝ → Fin 3 → ℝ ↦
      l 0 = unitAngMomBody φ₀ θ₀ ∧ (c.IsUniform ∨ c.IsNonUniform → IsBodyAngMomSolution c l))
    l₁ 0 = unitAngMomBody φ₀ θ₀ ∧ (c.IsUniform ∨ c.IsNonUniform → IsBodyAngMomSolution c l₁) := by
  intro l₁
  exact Classical.epsilon_spec (p := fun l : ℝ → Fin 3 → ℝ ↦
    l 0 = unitAngMomBody φ₀ θ₀ ∧ (c.IsUniform ∨ c.IsNonUniform → IsBodyAngMomSolution c l)) (by
    by_cases hc : c.IsUniform ∨ c.IsNonUniform
    · obtain ⟨l, hl, hl0⟩ := exists_unit_isBodyAngMomSolution hc φ₀ θ₀
      exact ⟨l, hl0, fun _ ↦ hl⟩
    · exact ⟨fun _ ↦ unitAngMomBody φ₀ θ₀, rfl, fun hc' ↦ absurd hc' hc⟩)

/-- At $t = 0$, `coinAngMomUnit c normL φ₀ θ₀ 0 = unitAngMomBody φ₀ θ₀`. -/
@[simp]
theorem coinAngMomUnit_zero (c : CoinInertia) (normL φ₀ θ₀ : ℝ) :
    coinAngMomUnit c normL φ₀ θ₀ 0 = unitAngMomBody φ₀ θ₀ := by
  rw [coinAngMomUnit_def, mul_zero]
  exact (coinAngMomUnit_spec c φ₀ θ₀).1

/-- Time-scaling `coinAngMomUnit c normL φ₀ θ₀ t = coinAngMomUnit c 1 φ₀ θ₀ (normL * t)`. -/
theorem coinAngMomUnit_eq_one_mul (c : CoinInertia) (normL φ₀ θ₀ t : ℝ) :
    coinAngMomUnit c normL φ₀ θ₀ t = coinAngMomUnit c 1 φ₀ θ₀ (normL * t) := by
  simp only [coinAngMomUnit_def, one_mul]

/-- Uniqueness of `IsBodyAngMomSolution` for any physical coin (`c.IsPhysical`). -/
theorem eq_of_isBodyAngMomSolution_eq_at {c : CoinInertia} (hc : c.IsPhysical)
    {L₁ L₂ : ℝ → Fin 3 → ℝ} (h₁ : IsBodyAngMomSolution c L₁) (h₂ : IsBodyAngMomSolution c L₂)
    {t₀ : ℝ} (heq : L₁ t₀ = L₂ t₀) (t : ℝ) : L₁ t = L₂ t := by
  have hΩ₁ := (isBodyAngMomSolution_iff_isPrincipalEulerSolution hc L₁).mp h₁
  have hΩ₂ := (isBodyAngMomSolution_iff_isPrincipalEulerSolution hc L₂).mp h₂
  obtain ⟨hx, hy, hz⟩ := hc
  have hΩ_eq := Dynamics.eq_of_isPrincipalEulerSolution_eq_at hΩ₁ hΩ₂ (t₀ := t₀)
    (by ext i; simp [heq]) t
  ext i
  have hi := congrFun hΩ_eq i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    CoinInertia.vec_zero, CoinInertia.vec_one, CoinInertia.vec_two] at hi <;>
    [exact (div_left_inj₀ hx.ne').mp hi; exact (div_left_inj₀ hy.ne').mp hi;
      exact (div_left_inj₀ hz.ne').mp hi]

/-- For `c.IsUniform ∨ c.IsNonUniform`, `t ↦ normL • coinAngMomUnit c normL φ₀ θ₀ t` solves
`IsBodyAngMomSolution c`, and `coinAngMomUnit` has unit norm everywhere. -/
theorem isBodyAngMomSolution_smul_coinAngMomUnit {c : CoinInertia}
    (hc : c.IsUniform ∨ c.IsNonUniform) (normL φ₀ θ₀ : ℝ) :
    IsBodyAngMomSolution c (fun t ↦ normL • coinAngMomUnit c normL φ₀ θ₀ t) ∧
      (∀ t, HasDerivAt (fun s ↦ coinAngMomUnit c normL φ₀ θ₀ s 0)
        (normL * (c.Iz⁻¹ - c.Iy⁻¹) * coinAngMomUnit c normL φ₀ θ₀ t 1 *
          coinAngMomUnit c normL φ₀ θ₀ t 2) t ∧
        HasDerivAt (fun s ↦ coinAngMomUnit c normL φ₀ θ₀ s 1)
          (normL * (c.Ix⁻¹ - c.Iz⁻¹) * coinAngMomUnit c normL φ₀ θ₀ t 2 *
            coinAngMomUnit c normL φ₀ θ₀ t 0) t ∧
        HasDerivAt (fun s ↦ coinAngMomUnit c normL φ₀ θ₀ s 2)
          (normL * (c.Iy⁻¹ - c.Ix⁻¹) * coinAngMomUnit c normL φ₀ θ₀ t 0 *
            coinAngMomUnit c normL φ₀ θ₀ t 1) t) ∧
      (∀ t, coinAngMomUnit c normL φ₀ θ₀ t ⬝ᵥ coinAngMomUnit c normL φ₀ θ₀ t = 1) := by
  obtain ⟨hl₁0, hl₁_imp⟩ := coinAngMomUnit_spec c φ₀ θ₀
  have hl₁ := hl₁_imp hc
  let l₁ := Classical.epsilon (fun l : ℝ → Fin 3 → ℝ ↦
    l 0 = unitAngMomBody φ₀ θ₀ ∧ (c.IsUniform ∨ c.IsNonUniform → IsBodyAngMomSolution c l))
  have hl_eq : ∀ s, coinAngMomUnit c normL φ₀ θ₀ s = l₁ (normL * s) := fun _ ↦ rfl
  have hunit_deriv : ∀ t,
      HasDerivAt (fun s ↦ coinAngMomUnit c normL φ₀ θ₀ s 0)
        (normL * (c.Iz⁻¹ - c.Iy⁻¹) * coinAngMomUnit c normL φ₀ θ₀ t 1 *
          coinAngMomUnit c normL φ₀ θ₀ t 2) t ∧
      HasDerivAt (fun s ↦ coinAngMomUnit c normL φ₀ θ₀ s 1)
        (normL * (c.Ix⁻¹ - c.Iz⁻¹) * coinAngMomUnit c normL φ₀ θ₀ t 2 *
          coinAngMomUnit c normL φ₀ θ₀ t 0) t ∧
      HasDerivAt (fun s ↦ coinAngMomUnit c normL φ₀ θ₀ s 2)
        (normL * (c.Iy⁻¹ - c.Ix⁻¹) * coinAngMomUnit c normL φ₀ θ₀ t 0 *
          coinAngMomUnit c normL φ₀ θ₀ t 1) t := by
    intro t
    obtain ⟨d0, d1, d2⟩ := hl₁ (normL * t)
    have hm : HasDerivAt (fun s ↦ normL * s) normL t := by
      simpa using (hasDerivAt_id t).const_mul normL
    simp only [hl_eq]
    exact ⟨(d0.comp t hm).congr_deriv (by ring), (d1.comp t hm).congr_deriv (by ring),
      (d2.comp t hm).congr_deriv (by ring)⟩
  refine ⟨?_, hunit_deriv, fun t ↦ ?_⟩
  · rw [isBodyAngMomSolution_iff]
    intro t
    obtain ⟨d0, d1, d2⟩ := hunit_deriv t
    exact ⟨(d0.const_mul normL).congr_deriv (by simp only [Pi.smul_apply, smul_eq_mul]; ring),
      (d1.const_mul normL).congr_deriv (by simp only [Pi.smul_apply, smul_eq_mul]; ring),
      (d2.const_mul normL).congr_deriv (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩
  · rw [hl_eq t, hl₁.normSq_const (normL * t) 0, hl₁0, unitAngMomBody_dot_self]

/-- Strictly positive equatorial norm $l_x^b(t)^2 + l_y^b(t)^2 > 0$ (hence $|l_z^b(t)| < 1$)
globally on $\mathbb{R}$ whenever $\theta_0 \in (0, \pi)$ and `c.IsUniform ∨ c.IsNonUniform`. -/
theorem coinAngMomUnit_xy_pos {c : CoinInertia} (hc : c.IsUniform ∨ c.IsNonUniform)
    (normL φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    0 < coinAngMomUnit c normL φ₀ θ₀ t 0 ^ 2 + coinAngMomUnit c normL φ₀ θ₀ t 1 ^ 2 ∧
      |coinAngMomUnit c normL φ₀ θ₀ t 2| < 1 := by
  let l₁ := coinAngMomUnit c 1 φ₀ θ₀
  obtain ⟨hl₁_sol, _, hl₁_unit⟩ := isBodyAngMomSolution_smul_coinAngMomUnit hc 1 φ₀ θ₀
  have hl₁_sol' : IsBodyAngMomSolution c l₁ := by simpa [l₁, one_smul] using hl₁_sol
  have hE := hl₁_sol'.rotEnergy_const (normL * t) 0
  have hS := hl₁_unit (normL * t)
  have h0 : l₁ 0 = unitAngMomBody φ₀ θ₀ := coinAngMomUnit_zero c 1 φ₀ θ₀
  have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2
  have hphys : c.IsPhysical := hc.elim CoinInertia.IsUniform.isPhysical
    CoinInertia.IsNonUniform.isPhysical
  obtain ⟨hx, _, _⟩ := hphys
  have hiz_lt_ix : c.Iz⁻¹ < c.Ix⁻¹ := by
    rcases hc with hu | hn
    · exact inv_strictAnti₀ hx (hu.2.1.trans_lt hu.2.2)
    · exact hn.inv_iz_lt_inv_iy.trans hn.inv_iy_lt_inv_ix
  have hiz_lt_iy_strict : c.Iz⁻¹ < c.Iy⁻¹ := by
    rcases hc with hu | hn
    · rw [← hu.2.1]; exact hiz_lt_ix
    · exact hn.inv_iz_lt_inv_iy
  let s := normL * t
  have hcomb : (c.Ix⁻¹ - c.Iz⁻¹) * l₁ s 0 ^ 2 + (c.Iy⁻¹ - c.Iz⁻¹) * l₁ s 1 ^ 2 =
      ((c.Ix⁻¹ - c.Iz⁻¹) * Real.cos φ₀ ^ 2 + (c.Iy⁻¹ - c.Iz⁻¹) * Real.sin φ₀ ^ 2) *
        Real.sin θ₀ ^ 2 := by
    have hS' : l₁ s 0 ^ 2 + l₁ s 1 ^ 2 + l₁ s 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hS
    have hS0 : Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₀
    have hSθ : Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
    simp only [rotEnergy_apply, h0, unitAngMomBody_zero, unitAngMomBody_one, unitAngMomBody_two,
      div_eq_mul_inv] at hE
    linear_combination 2 * hE - c.Iz⁻¹ * hS' + c.Iz⁻¹ * hSθ +
      c.Iz⁻¹ * Real.sin θ₀ ^ 2 * hS0
  have hpos_rhs : 0 < ((c.Ix⁻¹ - c.Iz⁻¹) * Real.cos φ₀ ^ 2 +
      (c.Iy⁻¹ - c.Iz⁻¹) * Real.sin φ₀ ^ 2) * Real.sin θ₀ ^ 2 := by
    have hmin_pos : 0 < min (c.Ix⁻¹ - c.Iz⁻¹) (c.Iy⁻¹ - c.Iz⁻¹) :=
      lt_min (sub_pos.mpr hiz_lt_ix) (sub_pos.mpr hiz_lt_iy_strict)
    have hsum_ge : min (c.Ix⁻¹ - c.Iz⁻¹) (c.Iy⁻¹ - c.Iz⁻¹) ≤
        (c.Ix⁻¹ - c.Iz⁻¹) * Real.cos φ₀ ^ 2 + (c.Iy⁻¹ - c.Iz⁻¹) * Real.sin φ₀ ^ 2 := by
      calc
        min (c.Ix⁻¹ - c.Iz⁻¹) (c.Iy⁻¹ - c.Iz⁻¹) =
            min (c.Ix⁻¹ - c.Iz⁻¹) (c.Iy⁻¹ - c.Iz⁻¹) * (Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
        _ ≤ (c.Ix⁻¹ - c.Iz⁻¹) * Real.cos φ₀ ^ 2 + (c.Iy⁻¹ - c.Iz⁻¹) * Real.sin φ₀ ^ 2 := by
          nlinarith [min_le_left (c.Ix⁻¹ - c.Iz⁻¹) (c.Iy⁻¹ - c.Iz⁻¹),
            min_le_right (c.Ix⁻¹ - c.Iz⁻¹) (c.Iy⁻¹ - c.Iz⁻¹),
            sq_nonneg (Real.cos φ₀), sq_nonneg (Real.sin φ₀)]
    exact mul_pos (hmin_pos.trans_le hsum_ge) (pow_pos hsin_pos 2)
  have hxy_pos : 0 < l₁ s 0 ^ 2 + l₁ s 1 ^ 2 := by
    by_contra hle
    have hz0 : l₁ s 0 ^ 2 = 0 := by nlinarith [sq_nonneg (l₁ s 0), sq_nonneg (l₁ s 1)]
    have hz1 : l₁ s 1 ^ 2 = 0 := by nlinarith [sq_nonneg (l₁ s 0), sq_nonneg (l₁ s 1)]
    rw [hz0, hz1] at hcomb
    linarith
  rw [coinAngMomUnit_eq_one_mul]
  refine ⟨hxy_pos, ?_⟩
  rw [← sq_lt_one_iff_abs_lt_one]
  have hS' : l₁ s 0 ^ 2 + l₁ s 1 ^ 2 + l₁ s 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hS
  linarith

/-- Canonical global nutation angle $\theta_t = \arccos(l_z^b(t))$. -/
noncomputable def coinTheta (c : CoinInertia) (normL φ₀ θ₀ t : ℝ) : ℝ :=
  Real.arccos (coinAngMomUnit c normL φ₀ θ₀ t 2)

theorem coinTheta_def (c : CoinInertia) (normL φ₀ θ₀ t : ℝ) :
    coinTheta c normL φ₀ θ₀ t = Real.arccos (coinAngMomUnit c normL φ₀ θ₀ t 2) := rfl

/-- Canonical global intrinsic angle
$\varphi_t = \varphi_0 + \int_0^t \|\bm{L}\|\,l_z^b(s)
\bigl(\frac{l_x^b(s)^2 / I_x + l_y^b(s)^2 / I_y}{1 - l_z^b(s)^2} -
\frac{1}{I_z}\bigr)\,\mathrm{d}s$. -/
noncomputable def coinPhi (c : CoinInertia) (normL φ₀ θ₀ t : ℝ) : ℝ :=
  φ₀ + ∫ s in (0 : ℝ)..t,
    normL * coinAngMomUnit c normL φ₀ θ₀ s 2 *
      ((coinAngMomUnit c normL φ₀ θ₀ s 0 ^ 2 / c.Ix +
        coinAngMomUnit c normL φ₀ θ₀ s 1 ^ 2 / c.Iy) /
          (1 - coinAngMomUnit c normL φ₀ θ₀ s 2 ^ 2) - 1 / c.Iz)

theorem coinPhi_def (c : CoinInertia) (normL φ₀ θ₀ t : ℝ) :
    coinPhi c normL φ₀ θ₀ t =
      φ₀ + ∫ s in (0 : ℝ)..t,
        normL * coinAngMomUnit c normL φ₀ θ₀ s 2 *
          ((coinAngMomUnit c normL φ₀ θ₀ s 0 ^ 2 / c.Ix +
            coinAngMomUnit c normL φ₀ θ₀ s 1 ^ 2 / c.Iy) /
              (1 - coinAngMomUnit c normL φ₀ θ₀ s 2 ^ 2) - 1 / c.Iz) := rfl

/-- Canonical global precession angle
$\psi_t = \psi_0 + \int_0^t \|\bm{L}\|
\bigl(\frac{\cos^2\varphi_s}{I_x} + \frac{\sin^2\varphi_s}{I_y}\bigr)\,\mathrm{d}s$. -/
noncomputable def coinPsi (c : CoinInertia) (normL φ₀ θ₀ ψ₀ t : ℝ) : ℝ :=
  ψ₀ + ∫ s in (0 : ℝ)..t,
    normL * (Real.cos (coinPhi c normL φ₀ θ₀ s) ^ 2 / c.Ix +
      Real.sin (coinPhi c normL φ₀ θ₀ s) ^ 2 / c.Iy)

theorem coinPsi_def (c : CoinInertia) (normL φ₀ θ₀ ψ₀ t : ℝ) :
    coinPsi c normL φ₀ θ₀ ψ₀ t =
      ψ₀ + ∫ s in (0 : ℝ)..t,
        normL * (Real.cos (coinPhi c normL φ₀ θ₀ s) ^ 2 / c.Ix +
          Real.sin (coinPhi c normL φ₀ θ₀ s) ^ 2 / c.Iy) := rfl

/-- Initial values `(coinPhi, coinTheta, coinPsi)` at $t = 0$ for $\theta_0 \in [0, \pi]$. -/
theorem coinAngles_zero (c : CoinInertia) (normL φ₀ : ℝ) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Icc 0 Real.pi) (ψ₀ : ℝ) :
    coinPhi c normL φ₀ θ₀ 0 = φ₀ ∧
      coinTheta c normL φ₀ θ₀ 0 = θ₀ ∧
      coinPsi c normL φ₀ θ₀ ψ₀ 0 = ψ₀ := by
  refine ⟨by simp [coinPhi_def], ?_, by simp [coinPsi_def]⟩
  rw [coinTheta_def, coinAngMomUnit_zero, unitAngMomBody_two, Real.arccos_cos hθ₀.1 hθ₀.2]

/-- **Global smoothness and spherical reconstruction of `(coinPhi, coinTheta, coinPsi)`**:
for any uniform or non-uniform coin and $\theta_0 \in (0, \pi)$, `(coinPhi, coinTheta, coinPsi)`
satisfies `IsEulerAngleSolution c normL`, stays strictly inside $\theta_t \in (0, \pi)$, and
reconstructs `coinAngMomUnit c normL φ₀ θ₀ t = unitAngMomBody (coinPhi ...) (coinTheta ...)`. -/
theorem isEulerAngleSolution_coinAngles {c : CoinInertia} (hc : c.IsUniform ∨ c.IsNonUniform)
    (normL φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (ψ₀ : ℝ) :
    IsEulerAngleSolution c normL
        (coinPhi c normL φ₀ θ₀) (coinTheta c normL φ₀ θ₀) (coinPsi c normL φ₀ θ₀ ψ₀) ∧
      (∀ t, coinTheta c normL φ₀ θ₀ t ∈ Set.Ioo 0 Real.pi) ∧
      (∀ t, unitAngMomBody (coinPhi c normL φ₀ θ₀ t) (coinTheta c normL φ₀ θ₀ t) =
        coinAngMomUnit c normL φ₀ θ₀ t) := by
  let l := coinAngMomUnit c normL φ₀ θ₀
  let φ := coinPhi c normL φ₀ θ₀
  let θ := coinTheta c normL φ₀ θ₀
  let ψ := coinPsi c normL φ₀ θ₀ ψ₀
  obtain ⟨_, hl_deriv, hl_unit⟩ := isBodyAngMomSolution_smul_coinAngMomUnit hc normL φ₀ θ₀
  have hl_cont : ∀ i, Continuous (fun s ↦ l s i) := fun i ↦
    continuous_iff_continuousAt.mpr fun s ↦ by
      fin_cases i
      · exact (hl_deriv s).1.continuousAt
      · exact (hl_deriv s).2.1.continuousAt
      · exact (hl_deriv s).2.2.continuousAt
  have hlt1 : ∀ s, |l s 2| < 1 := fun s ↦ (coinAngMomUnit_xy_pos hc normL φ₀ hθ₀ s).2
  have h1sub_pos : ∀ s, 0 < 1 - l s 2 ^ 2 := fun s ↦
    sub_pos.mpr ((sq_lt_one_iff_abs_lt_one (l s 2)).mpr (hlt1 s))
  have hθ_mem : ∀ s, θ s ∈ Set.Ioo 0 Real.pi := fun s ↦ by
    obtain ⟨hgt, hlt⟩ := abs_lt.mp (hlt1 s)
    exact ⟨Real.arccos_pos.mpr hlt, Real.arccos_lt_pi.mpr hgt⟩
  have hcosθ : ∀ s, Real.cos (θ s) = l s 2 := fun s ↦ by
    obtain ⟨hgt, hlt⟩ := abs_lt.mp (hlt1 s)
    exact Real.cos_arccos hgt.le hlt.le
  have hsinθ : ∀ s, Real.sin (θ s) = √(1 - l s 2 ^ 2) := fun s ↦ Real.sin_arccos (l s 2)
  have hsinθ_pos : ∀ s, 0 < Real.sin (θ s) := fun s ↦ by
    rw [hsinθ s]; exact Real.sqrt_pos.mpr (h1sub_pos s)
  have hφ_int_cont : Continuous (fun s ↦ normL * l s 2 *
      ((l s 0 ^ 2 / c.Ix + l s 1 ^ 2 / c.Iy) / (1 - l s 2 ^ 2) - 1 / c.Iz)) := by
    refine ((continuous_const.mul (hl_cont 2)).mul ((((((hl_cont 0).pow 2).div_const c.Ix).add
      (((hl_cont 1).pow 2).div_const c.Iy)).div
      (continuous_const.sub ((hl_cont 2).pow 2)) fun s ↦ (h1sub_pos s).ne').sub continuous_const))
  have hφ_deriv : ∀ t, HasDerivAt φ (normL * l t 2 *
      ((l t 0 ^ 2 / c.Ix + l t 1 ^ 2 / c.Iy) / (1 - l t 2 ^ 2) - 1 / c.Iz)) t := fun t ↦ by
    have hd := (intervalIntegral.integral_hasDerivAt_right (hφ_int_cont.intervalIntegrable 0 t)
      hφ_int_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hφ_int_cont.continuousAt
      ).const_add φ₀
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
  have hψ_int_cont : Continuous (fun s ↦ normL * (Real.cos (φ s) ^ 2 / c.Ix +
      Real.sin (φ s) ^ 2 / c.Iy)) :=
    continuous_const.mul ((((Real.continuous_cos.comp hφ_cont).pow 2).div_const c.Ix).add
      (((Real.continuous_sin.comp hφ_cont).pow 2).div_const c.Iy))
  have hψ_deriv : ∀ t, HasDerivAt ψ
      (normL * (Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy)) t := fun t ↦ by
    have hd := (intervalIntegral.integral_hasDerivAt_right (hψ_int_cont.intervalIntegrable 0 t)
      hψ_int_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hψ_int_cont.continuousAt
      ).const_add ψ₀
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hrecon_xy : ∀ t,
      l t 0 * Real.cos (φ t) + l t 1 * Real.sin (φ t) = Real.sin (θ t) ∧
      -l t 0 * Real.sin (φ t) + l t 1 * Real.cos (φ t) = 0 := by
    let p : ℝ → ℝ := fun s ↦ l s 0 * Real.cos (φ s) + l s 1 * Real.sin (φ s)
    let v : ℝ → ℝ := fun s ↦ -l s 0 * Real.sin (φ s) + l s 1 * Real.cos (φ s)
    have hpyth : ∀ s, p s ^ 2 + v s ^ 2 = 1 - l s 2 ^ 2 := fun s ↦ by
      have hu := hl_unit s
      simp only [dotProduct, Fin.sum_univ_three] at hu
      have hsc := Real.cos_sq_add_sin_sq (φ s)
      dsimp only [p, v, l] at hu ⊢
      linear_combination (l s 0 ^ 2 + l s 1 ^ 2) * hsc + hu
    let F_coef : ℝ → ℝ := fun s ↦
      normL * l s 2 * (c.Ix⁻¹ - c.Iy⁻¹) * l s 0 * l s 1 / (1 - l s 2 ^ 2)
    have hv_deriv : ∀ s, HasDerivAt v (F_coef s * v s) s := by
      intro s
      obtain ⟨d0, d1, _⟩ := hl_deriv s
      have hcφ := (Real.hasDerivAt_cos (φ s)).comp s (hφ_deriv s)
      have hsφ := (Real.hasDerivAt_sin (φ s)).comp s (hφ_deriv s)
      have hv_d : HasDerivAt v _ s :=
        (((d0.const_mul (-1)).mul hsφ).add (d1.mul hcφ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ by
            simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, l, v]; ring)
      refine hv_d.congr_deriv ?_
      have hu := hl_unit s
      simp only [dotProduct, Fin.sum_univ_three] at hu
      have h1_ne : 1 - l s 2 ^ 2 ≠ 0 := (h1sub_pos s).ne'
      have h12 : l s 0 ^ 2 + l s 1 ^ 2 = 1 - l s 2 ^ 2 := by dsimp only [l] at hu ⊢; nlinarith
      simp only [Function.comp_apply, F_coef, v, l, div_eq_mul_inv]
      field_simp [h1_ne]
      rw [← h12]
      have hnz : l s 0 ^ 2 + l s 1 ^ 2 ≠ 0 := by rw [h12]; exact h1_ne
      field_simp [hnz]
      ring
    have hv_zero : ∀ t, v t = 0 := by
      have hv0 : v 0 = 0 := by
        have hφ0 : φ 0 = φ₀ := (coinAngles_zero c normL φ₀ ⟨hθ₀.1.le, hθ₀.2.le⟩ ψ₀).1
        have hl0 : l 0 = unitAngMomBody φ₀ θ₀ := coinAngMomUnit_zero c normL φ₀ θ₀
        simp only [v, hφ0, hl0, unitAngMomBody_zero, unitAngMomBody_one]; ring
      have hcont_K : Continuous (fun s ↦ |F_coef s|) :=
        ((((continuous_const.mul (hl_cont 2)).mul continuous_const).mul
          (hl_cont 0)).mul (hl_cont 1) |>.div
          (continuous_const.sub ((hl_cont 2).pow 2)) fun s ↦ (h1sub_pos s).ne').abs
      have hpos_dir : ∀ {w : ℝ → ℝ} {G : ℝ → ℝ}, w 0 = 0 → Continuous (fun r ↦ |G r|) →
          (∀ r, HasDerivAt w (G r * w r) r) → ∀ τ ≥ 0, w τ = 0 := by
        intro w G hw0 hG_cont hw_d τ hτ
        let C := sSup ((fun r ↦ |G r|) '' Set.Icc 0 τ)
        have hbdd : BddAbove ((fun r ↦ |G r|) '' Set.Icc 0 τ) :=
          (isCompact_Icc.image hG_cont).bddAbove
        let g : ℝ → ℝ := fun r ↦ -(Real.exp (-2 * C * r) * w r ^ 2)
        have hg_d : ∀ r, HasDerivAt g
            (2 * Real.exp (-2 * C * r) * (C - G r) * w r ^ 2) r := fun r ↦ by
          have hexp := (Real.hasDerivAt_exp (-2 * C * r)).comp r
            ((hasDerivAt_id r).const_mul (-2 * C))
          exact (hexp.mul ((hw_d r).pow 2)).neg.congr_deriv (by
            simp only [Function.comp_apply, Pi.pow_apply]; ring)
        have hmono : MonotoneOn g (Set.Icc 0 τ) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
            (fun r _ ↦ (hg_d r).continuousAt.continuousWithinAt)
            (fun r _ ↦ (hg_d r).differentiableAt.differentiableWithinAt)
            fun r hr ↦ by
              rw [(hg_d r).deriv]
              have hle : G r ≤ C := (le_abs_self _).trans
                (le_csSup hbdd (Set.mem_image_of_mem _ (interior_subset hr)))
              exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
                (sub_nonneg.mpr hle)) (sq_nonneg _)
        have h0le := hmono ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
        dsimp only [g] at h0le; rw [hw0] at h0le
        have hw2 : w τ ^ 2 ≤ 0 := by
          by_contra hgt; push Not at hgt
          linarith [mul_pos (Real.exp_pos (-2 * C * τ)) hgt]
        exact sq_eq_zero_iff.mp (le_antisymm hw2 (sq_nonneg _))
      intro t
      rcases le_total 0 t with ht | ht
      · exact hpos_dir hv0 hcont_K hv_deriv t ht
      · have hneg_d : ∀ r, HasDerivAt (fun u ↦ v (-u)) (-F_coef (-r) * v (-r)) r := fun r ↦
          ((hv_deriv (-r)).comp r (hasDerivAt_id r).neg).congr_deriv (by ring)
        have hneg_cont : Continuous (fun r ↦ |-F_coef (-r)|) := by
          have hc' : Continuous ((fun s ↦ |F_coef s|) ∘ fun r ↦ -r) := hcont_K.comp continuous_neg
          exact hc'.congr fun r ↦ (abs_neg (F_coef (-r))).symm
        simpa using hpos_dir (by simpa using hv0) hneg_cont hneg_d (-t) (neg_nonneg.mpr ht)
    have hp_pos : ∀ t, 0 < p t := by
      have hp_ne : ∀ s, p s ≠ 0 := fun s hp0 ↦ by
        have hpv := hpyth s; rw [hp0, hv_zero s] at hpv; linarith [h1sub_pos s]
      have hp_cont : Continuous p :=
        ((hl_cont 0).mul (Real.continuous_cos.comp hφ_cont)).add
          ((hl_cont 1).mul (Real.continuous_sin.comp hφ_cont))
      have hp0 : 0 < p 0 := by
        have hφ0 : φ 0 = φ₀ := (coinAngles_zero c normL φ₀ ⟨hθ₀.1.le, hθ₀.2.le⟩ ψ₀).1
        have hl0 : l 0 = unitAngMomBody φ₀ θ₀ := coinAngMomUnit_zero c normL φ₀ θ₀
        have hp0_eq : p 0 = Real.sin θ₀ := by
          simp only [p, hφ0, hl0, unitAngMomBody_zero, unitAngMomBody_one]
          linear_combination Real.sin θ₀ * Real.cos_sq_add_sin_sq φ₀
        rw [hp0_eq]; exact Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2
      intro t
      by_contra hle; push Not at hle
      have hlt : p t < 0 := lt_of_le_of_ne hle (hp_ne t)
      rcases lt_or_gt_of_ne (by rintro rfl; linarith : t ≠ 0) with hneg | hpos
      · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc hneg.le hp_cont.continuousOn ⟨hlt.le, hp0.le⟩
        exact hp_ne s hs0
      · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc' hpos.le hp_cont.continuousOn ⟨hlt.le, hp0.le⟩
        exact hp_ne s hs0
    intro t
    have hvt := hv_zero t
    have hp_sq : p t ^ 2 = Real.sin (θ t) ^ 2 := by
      have hpv := hpyth t; rw [hvt] at hpv
      rw [hsinθ t, Real.sq_sqrt (h1sub_pos t).le]; linarith
    have hp_eq : p t = Real.sin (θ t) := by
      rw [← Real.sqrt_sq (hp_pos t).le, hp_sq, Real.sqrt_sq (hsinθ_pos t).le]
    exact ⟨hp_eq, hvt⟩
  have hrecon : ∀ t, unitAngMomBody (φ t) (θ t) = l t := by
    intro t
    obtain ⟨h1, h2⟩ := hrecon_xy t
    have hsc : Real.cos (φ t) ^ 2 + Real.sin (φ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ t)
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, unitAngMomBody_zero]
      linear_combination -Real.cos (φ t) * h1 + Real.sin (φ t) * h2 + l t 0 * hsc
    · simp only [Fin.mk_one, Fin.isValue, unitAngMomBody_one]
      linear_combination -Real.sin (φ t) * h1 - Real.cos (φ t) * h2 + l t 1 * hsc
    · simp only [Fin.reduceFinMk, Fin.isValue, unitAngMomBody_two, hcosθ t]
  refine ⟨⟨hψ_deriv, ?_, ?_⟩, hθ_mem, hrecon⟩
  · intro t
    refine (hφ_deriv t).congr_deriv ?_
    have hr := hrecon t
    have hr0 : l t 0 = Real.cos (φ t) * Real.sin (θ t) := (congrFun hr 0).symm
    have hr1 : l t 1 = Real.sin (φ t) * Real.sin (θ t) := (congrFun hr 1).symm
    have hr2 : l t 2 = Real.cos (θ t) := (congrFun hr 2).symm
    have hs2 : 1 - Real.cos (θ t) ^ 2 = Real.sin (θ t) ^ 2 := Real.sin_sq (θ t) ▸ rfl
    have hsn_ne : Real.sin (θ t) ≠ 0 := (hsinθ_pos t).ne'
    change normL * l t 2 *
        ((l t 0 ^ 2 / c.Ix + l t 1 ^ 2 / c.Iy) / (1 - l t 2 ^ 2) - 1 / c.Iz) =
      normL * Real.cos (θ t) * (Real.cos (φ t) ^ 2 / c.Ix + Real.sin (φ t) ^ 2 / c.Iy - 1 / c.Iz)
    rw [hr0, hr1, hr2, hs2]
    field_simp [hsn_ne]
  · intro t
    obtain ⟨hgt, hlt⟩ := abs_lt.mp (hlt1 t)
    have harc := (Real.hasDerivAt_arccos hgt.ne' hlt.ne).comp t (hl_deriv t).2.2
    refine harc.congr_deriv ?_
    have hr := hrecon t
    have hr0 : l t 0 = Real.cos (φ t) * Real.sin (θ t) := (congrFun hr 0).symm
    have hr1 : l t 1 = Real.sin (φ t) * Real.sin (θ t) := (congrFun hr 1).symm
    have hrt : √(1 - l t 2 ^ 2) = Real.sin (θ t) := (hsinθ t).symm
    have hsn_ne : Real.sin (θ t) ≠ 0 := (hsinθ_pos t).ne'
    change -(1 / √(1 - l t 2 ^ 2)) * (normL * (c.Iy⁻¹ - c.Ix⁻¹) * l t 0 * l t 1) =
      normL / 2 * (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin (θ t) * Real.sin (2 * φ t)
    rw [hrt, hr0, hr1, Real.sin_two_mul]
    field_simp [hsn_ne]
    ring

/-- **Global uniqueness of Euler-angle trajectories**: for `c.IsUniform ∨ c.IsNonUniform`, any
solution $(\varphi, \theta, \psi)$ of `IsEulerAngleSolution c normL` with initial values
$(\varphi_0, \theta_0, \psi_0)$ and $\theta_0 \in (0, \pi)$ coincides everywhere on $\mathbb{R}$
with `(coinPhi, coinTheta, coinPsi)`. -/
theorem eq_coinAngles_of_isEulerAngleSolution {c : CoinInertia} (hc : c.IsUniform ∨ c.IsNonUniform)
    {normL φ₀ θ₀ ψ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    {φ θ ψ : ℝ → ℝ} (hsol : IsEulerAngleSolution c normL φ θ ψ)
    (h0 : φ 0 = φ₀ ∧ θ 0 = θ₀ ∧ ψ 0 = ψ₀) :
    ∀ t, φ t = coinPhi c normL φ₀ θ₀ t ∧
      θ t = coinTheta c normL φ₀ θ₀ t ∧
      ψ t = coinPsi c normL φ₀ θ₀ ψ₀ t := by
  have hphys : c.IsPhysical := hc.elim CoinInertia.IsUniform.isPhysical
    CoinInertia.IsNonUniform.isPhysical
  obtain ⟨hcanon, hθc_mem, hrecon⟩ := isEulerAngleSolution_coinAngles hc normL φ₀ hθ₀ ψ₀
  obtain ⟨hc0_φ, hc0_θ, hc0_ψ⟩ := coinAngles_zero c normL φ₀ ⟨hθ₀.1.le, hθ₀.2.le⟩ ψ₀
  by_cases hL : normL = 0
  · subst hL
    have hφ_c : ∀ t, φ t = φ₀ := fun t ↦
      (eq_const_of_hasDerivAt_zero φ (fun s ↦ by simpa using (hsol.2.1 s)) t 0).trans h0.1
    have hθ_c : ∀ t, θ t = θ₀ := fun t ↦
      (eq_const_of_hasDerivAt_zero θ (fun s ↦ by simpa using (hsol.2.2 s)) t 0).trans h0.2.1
    have hψ_c : ∀ t, ψ t = ψ₀ := fun t ↦
      (eq_const_of_hasDerivAt_zero ψ (fun s ↦ by simpa using (hsol.1 s)) t 0).trans h0.2.2
    have hφ'_c : ∀ t, coinPhi c 0 φ₀ θ₀ t = φ₀ := fun t ↦
      (eq_const_of_hasDerivAt_zero _ (fun s ↦ by simpa using (hcanon.2.1 s)) t 0).trans hc0_φ
    have hθ'_c : ∀ t, coinTheta c 0 φ₀ θ₀ t = θ₀ := fun t ↦
      (eq_const_of_hasDerivAt_zero _ (fun s ↦ by simpa using (hcanon.2.2 s)) t 0).trans hc0_θ
    have hψ'_c : ∀ t, coinPsi c 0 φ₀ θ₀ ψ₀ t = ψ₀ := fun t ↦
      (eq_const_of_hasDerivAt_zero _ (fun s ↦ by simpa using (hcanon.1 s)) t 0).trans hc0_ψ
    exact fun t ↦ ⟨(hφ_c t).trans (hφ'_c t).symm, (hθ_c t).trans (hθ'_c t).symm,
      (hψ_c t).trans (hψ'_c t).symm⟩
  · have hLb_eq : ∀ t, normL • unitAngMomBody (φ t) (θ t) =
        normL • coinAngMomUnit c normL φ₀ θ₀ t :=
      eq_of_isBodyAngMomSolution_eq_at hphys hsol.isBodyAngMomSolution
        (isBodyAngMomSolution_smul_coinAngMomUnit hc normL φ₀ θ₀).1 (t₀ := 0)
        (by rw [h0.1, h0.2.1, coinAngMomUnit_zero])
    have hl_eq : ∀ t, unitAngMomBody (φ t) (θ t) = unitAngMomBody (coinPhi c normL φ₀ θ₀ t)
        (coinTheta c normL φ₀ θ₀ t) := fun t ↦ by
      rw [hrecon t]; ext i; exact mul_left_cancel₀ hL (congrFun (hLb_eq t) i)
    have hθ_in : ∀ t, θ t ∈ Set.Ioo 0 Real.pi := by
      let S : Set ℝ := {t | θ t ∈ Set.Ioo 0 Real.pi}
      have hS_open : IsOpen S :=
        isOpen_Ioo.preimage (continuous_iff_continuousAt.mpr fun t ↦ (hsol.2.2 t).continuousAt)
      have hS_closed : IsClosed S := by
        rw [← isOpen_compl_iff, isOpen_iff_eventually]
        intro t ht
        have hcos_eq : Real.cos (θ t) = coinAngMomUnit c normL φ₀ θ₀ t 2 := by
          have := congrFun (hl_eq t) 2
          rwa [hrecon t] at this
        have habs_lt : |Real.cos (θ t)| < 1 := by
          rw [hcos_eq]; exact (coinAngMomUnit_xy_pos hc normL φ₀ hθ₀ t).2
        have hcontθ : ContinuousAt θ t := (hsol.2.2 t).continuousAt
        have hnot_bd : θ t ≠ 0 ∧ θ t ≠ Real.pi :=
          ⟨fun h ↦ by simp [h] at habs_lt, fun h ↦ by simp [h] at habs_lt⟩
        have hout : θ t < 0 ∨ Real.pi < θ t := by
          by_contra hmid_in; push Not at hmid_in
          exact ht ⟨lt_of_le_of_ne hmid_in.1 hnot_bd.1.symm, lt_of_le_of_ne hmid_in.2 hnot_bd.2⟩
        rcases hout with hneg | hgtpi
        · filter_upwards [hcontθ.eventually (gt_mem_nhds hneg)] with s hs hmem; linarith [hmem.1]
        · filter_upwards [hcontθ.eventually (lt_mem_nhds hgtpi)] with s hs hmem; linarith [hmem.2]
      have huniv : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩
        ⟨0, by simpa [S, h0.2.1] using hθ₀⟩
      exact fun t ↦ Set.eq_univ_iff_forall.mp huniv t
    have hθ_eq : ∀ t, θ t = coinTheta c normL φ₀ θ₀ t := fun t ↦ by
      rw [← Real.arccos_cos (hθ_in t).1.le (hθ_in t).2.le,
        show Real.cos (θ t) = Real.cos (coinTheta c normL φ₀ θ₀ t) from congrFun (hl_eq t) 2,
        Real.arccos_cos (hθc_mem t).1.le (hθc_mem t).2.le]
    have hcs_φ : ∀ t, Real.cos (φ t) = Real.cos (coinPhi c normL φ₀ θ₀ t) ∧
        Real.sin (φ t) = Real.sin (coinPhi c normL φ₀ θ₀ t) := fun t ↦ by
      have hsn_ne := (Real.sin_pos_of_pos_of_lt_pi (hθc_mem t).1 (hθc_mem t).2).ne'
      have h0e := congrFun (hl_eq t) 0; have h1e := congrFun (hl_eq t) 1
      simp only [unitAngMomBody_zero, unitAngMomBody_one, hθ_eq t] at h0e h1e
      exact ⟨mul_right_cancel₀ hsn_ne h0e, mul_right_cancel₀ hsn_ne h1e⟩
    have hφ_eq : ∀ t, φ t = coinPhi c normL φ₀ θ₀ t := fun t ↦ by
      have hconst := eq_const_of_hasDerivAt_zero (fun r ↦ φ r - coinPhi c normL φ₀ θ₀ r)
        (fun s ↦ ((hsol.2.1 s).sub (hcanon.2.1 s)).congr_deriv
          (by rw [hθ_eq s, (hcs_φ s).1, (hcs_φ s).2, sub_self])) t 0
      rw [h0.1, hc0_φ, sub_self] at hconst; exact sub_eq_zero.mp hconst
    have hψ_eq : ∀ t, ψ t = coinPsi c normL φ₀ θ₀ ψ₀ t := fun t ↦ by
      have hconst := eq_const_of_hasDerivAt_zero (fun r ↦ ψ r - coinPsi c normL φ₀ θ₀ ψ₀ r)
        (fun s ↦ ((hsol.1 s).sub (hcanon.1 s)).congr_deriv (by rw [hφ_eq s, sub_self])) t 0
      rw [h0.2.2, hc0_ψ, sub_self] at hconst; exact sub_eq_zero.mp hconst
    exact fun t ↦ ⟨hφ_eq t, hθ_eq t, hψ_eq t⟩

/-- **Global Cauchy existence and uniqueness for Eq. (9)**: for every uniform or non-uniform coin
and initial angles $(\varphi_0, \theta_0, \psi_0)$ with $\theta_0 \in (0, \pi)$, there exists a
unique trajectory $(\varphi, \theta, \psi) : \mathbb{R} \to \mathbb{R}^3$ solving
`IsEulerAngleSolution c normL` with $(\varphi_0, \theta_0, \psi_0)$ at $t = 0$. -/
theorem existsUnique_isEulerAngleSolution {c : CoinInertia} (hc : c.IsUniform ∨ c.IsNonUniform)
    (normL φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (ψ₀ : ℝ) :
    ∃! angles : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ),
      IsEulerAngleSolution c normL angles.1 angles.2.1 angles.2.2 ∧
        angles.1 0 = φ₀ ∧ angles.2.1 0 = θ₀ ∧ angles.2.2 0 = ψ₀ := by
  refine ⟨⟨coinPhi c normL φ₀ θ₀, coinTheta c normL φ₀ θ₀, coinPsi c normL φ₀ θ₀ ψ₀⟩,
    ⟨(isEulerAngleSolution_coinAngles hc normL φ₀ hθ₀ ψ₀).1,
      coinAngles_zero c normL φ₀ ⟨hθ₀.1.le, hθ₀.2.le⟩ ψ₀⟩, ?_⟩
  rintro ⟨φ, θ, ψ⟩ ⟨hsol, h0⟩
  have heq := eq_coinAngles_of_isEulerAngleSolution hc hθ₀ hsol h0
  ext t <;> [exact (heq t).1; exact (heq t).2.1; exact (heq t).2.2]

/-- **Counterexample to literal Section 3.1 Eq. (8) (`\label{dynamic_equation_L}`, line 234)**:
on `americanHalfDollar` ($0 < I_x < I_y < I_z$) with $\|\bm{L}\| = 1$ and interior initial angles
$\varphi_0 = \frac{\pi}{6}$, $\theta_0 = \frac{\pi}{3}$, $\psi_0 = 0$:
(1) the smooth trajectory $\bm{L}^b(t) = \bm{l}^b(\varphi_t, \theta_t)$ generated by Eq. (9)
satisfies `IsBodyAngMomSolution` and conserves $\|\bm{L}^b(t)\|^2 = 1$, yet violates
`IsLiteralEq8Solution`; and
(2) any trajectory satisfying `IsLiteralEq8Solution` with the same initial state fails to conserve
$\|\bm{L}^b(t)\|^2$. -/
theorem literal_eq8_violates_norm_and_eq9 :
    let c := americanHalfDollar
    let φ₀ := Real.pi / 6
    let θ₀ := Real.pi / 3
    let Lb : ℝ → Fin 3 → ℝ := fun t ↦
      unitAngMomBody (coinPhi c 1 φ₀ θ₀ t) (coinTheta c 1 φ₀ θ₀ t)
    c.IsNonUniform ∧
      IsBodyAngMomSolution c Lb ∧
      (∀ t, Lb t ⬝ᵥ Lb t = 1) ∧
      ¬ IsLiteralEq8Solution c Lb ∧
      ∀ L_lit : ℝ → Fin 3 → ℝ, IsLiteralEq8Solution c L_lit → L_lit 0 = Lb 0 →
        ¬ ∀ t, L_lit t ⬝ᵥ L_lit t = L_lit 0 ⬝ᵥ L_lit 0 := by
  intro c φ₀ θ₀ Lb
  have hc : c.IsNonUniform := isNonUniform_americanHalfDollar
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi := ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
  obtain ⟨hsol_ang, _, hrecon⟩ := isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ₀ 0
  have hLb_sol : IsBodyAngMomSolution c Lb := by
    simpa [Lb, one_smul] using hsol_ang.isBodyAngMomSolution
  have hLb_zero : Lb 0 = unitAngMomBody φ₀ θ₀ :=
    (hrecon 0).trans (coinAngMomUnit_zero c 1 φ₀ θ₀)
  have hrt3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0_simp : Lb 0 0 = 3 / 4 := by
    rw [hLb_zero, unitAngMomBody_zero, Real.cos_pi_div_six, Real.sin_pi_div_three]; nlinarith [hrt3]
  have h1_val : Lb 0 1 = 1 / 2 * (√3 / 2) := by
    rw [hLb_zero, unitAngMomBody_one, Real.sin_pi_div_six, Real.sin_pi_div_three]
  have h2_val : Lb 0 2 = 1 / 2 := by
    rw [hLb_zero, unitAngMomBody_two, Real.cos_pi_div_three]
  have h1_ne_0 : Lb 0 1 ≠ Lb 0 0 := by
    rw [h1_val, h0_simp]; intro heq; nlinarith [hrt3]
  have hiz_ne : c.Iz⁻¹ - c.Iy⁻¹ ≠ 0 := by
    simp only [c, americanHalfDollar_iz, americanHalfDollar_iy]; norm_num
  have h2_ne : Lb 0 2 ≠ 0 := by rw [h2_val]; norm_num
  refine ⟨hc, hLb_sol, fun _ ↦ unitAngMomBody_dot_self _ _, ?_, ?_⟩
  · intro hlit
    exact h1_ne_0 (mul_left_cancel₀ hiz_ne (mul_right_cancel₀ h2_ne
      ((hLb_sol 0).1.unique (hlit 0).1)))
  · intro L_lit hlit hinit hconst
    obtain ⟨d0, d1, d2⟩ := hlit 0
    have hsum_eq : (fun s ↦ L_lit s ⬝ᵥ L_lit s) =
        fun s ↦ L_lit s 0 ^ 2 + L_lit s 1 ^ 2 + L_lit s 2 ^ 2 := by
      ext s; simp [dotProduct, Fin.sum_univ_three, sq]
    have hd_norm : HasDerivAt (fun s ↦ L_lit s ⬝ᵥ L_lit s)
        (2 * (c.Iz⁻¹ - c.Iy⁻¹) * L_lit 0 0 * L_lit 0 2 * (L_lit 0 0 - L_lit 0 1)) 0 := by
      rw [hsum_eq]; exact (((d0.pow 2).add (d1.pow 2)).add (d2.pow 2)).congr_deriv (by ring)
    have hd_zero : HasDerivAt (fun s ↦ L_lit s ⬝ᵥ L_lit s) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (L_lit 0 ⬝ᵥ L_lit 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hconst)
    have hz := hd_norm.unique hd_zero; rw [hinit] at hz
    have h0_ne : Lb 0 0 ≠ 0 := by rw [h0_simp]; norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hiz_ne) h0_ne) h2_ne)
      (sub_ne_zero.mpr h1_ne_0.symm) hz

end Papers.arxiv_2310_02662
