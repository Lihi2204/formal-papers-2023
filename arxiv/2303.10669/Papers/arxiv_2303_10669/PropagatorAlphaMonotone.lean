module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravshan Ashurov and Oqila Mukhiddinova, "Inverse problem of determining the order of the
fractional derivative in the Rayleigh-Stokes equation", arXiv:2303.10669 (v1),
https://arxiv.org/abs/2303.10669. Original paper copyright (c) 2023 Ravshan Ashurov and Oqila
Mukhiddinova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_10669.PropagatorAlphaDeriv

/-!
# Large-Time Negativity of $\partial_\alpha B_\alpha(\lambda, t_0)$ and Strict Monotonicity

This module formalizes Section 3 (`\label{mainT0}`, lines 322--327) and Section 5 (lines 519--636)
of Ravshan Ashurov and Oqila Mukhiddinova, *"Inverse problem of determining the order of the
fractional derivative in the Rayleigh-Stokes equation"* (`arXiv:2303.10669v1`): splitting the five
derivative integrals $I_1, \dots, I_5$ at $\xi = c_0 t_0$, proving the dominant negative estimate on
$J_0 = I_{1, 0} + I_{3, 0}$ and the $O(\lambda^{-1} t_0^{-\alpha - 1})$ remainder estimates on
$I_{2, 0}, I_{4, 0}, I_{5, 0}, J_\infty, I_{2, \infty}, I_{4, \infty}, I_{5, \infty}$ uniformly
for $\alpha \in [\alpha_0, \alpha_1] \subset (0, 1)$ and $\lambda \ge \lambda_1 > 0$, and
deducing $\partial_\alpha B_\alpha(\lambda, t_0) < 0$ and strict decrease of
$\alpha \mapsto B_\alpha(\lambda, t_0)$ on $[\alpha_0, \alpha_1]$ for all
$t_0 \ge T_0(\gamma, \alpha_0, \alpha_1, \lambda_1)$.

## Main declarations

* `thresholdTime` and `one_le_thresholdTime`: explicit large-time threshold
  $T_0(\gamma, \alpha_0, \alpha_1, \lambda_1) \ge 1$.
* `deriv_propagator_alpha_neg` and `strictAntiOn_propagator_alpha`: Main Lemma
  establishing $\partial_\alpha B_\alpha(\lambda, t_0) < 0$ and strict decrease of
  $\alpha \mapsto B_\alpha(\lambda, t_0)$ on $[\alpha_0, \alpha_1]$ for $t_0 \ge T_0$ and
  $\lambda \ge \lambda_1$.

## Formalization Notes

* In Section 5 (line 532), the intermediate constant in $J_0 \le -\frac{3\gamma \sin(\alpha\pi)}
  {25\lambda\pi} t_0^{-\alpha-1} \ln t_0 \int_0^{c_0 t_0} e^{-\xi}\xi^\alpha\,d\xi$ used the
  overstated $-\frac{3}{4}$ bound from `\label{Festimate}`; using the sharp bound
  $F \le -\frac{1}{4}\lambda^2 t_0^{2\alpha}$ (`principalNumer_le`) yields the valid coefficient
  $\frac{\gamma \sin(\alpha\pi)}{25\lambda\pi}$ with the same sign and asymptotic form.
* In Section 3 (`\label{mainT0}`, line 322), $T_0 = T_0(\gamma, \alpha, \lambda_1) \ge 1$ depends
  on $\alpha$ (uniformly on any compact subinterval $[\alpha_0, \alpha_1] \subset (0, 1)$, as
  captured by `thresholdTime γ α₀ α₁ lam₁`), because $\sin(\alpha\pi) \to 0$ and the second-branch
  cutoff $c_0 \to 0$ as $\alpha \to 0^+$ or $\alpha \to 1^-$.
-/

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2303_10669

/-! ### 3. Short-Range and Tail Estimates and the Main Lemma -/

/-- Truncation threshold $R_0 > 0$ for the incomplete Gamma tail bound at $s = 1$. -/
noncomputable def gammaTailCut : ℝ :=
  (exists_integral_exp_neg_mul_rpow_le 1 one_pos).choose

theorem gammaTailCut_def :
    gammaTailCut = (exists_integral_exp_neg_mul_rpow_le 1 one_pos).choose := rfl

/-- Tail constant $C_1 > 0$ for the incomplete Gamma tail bound at $s = 1$. -/
noncomputable def gammaTailConst : ℝ :=
  (exists_integral_exp_neg_mul_rpow_le 1 one_pos).choose_spec.2.choose

theorem gammaTailConst_def :
    gammaTailConst =
      (exists_integral_exp_neg_mul_rpow_le 1 one_pos).choose_spec.2.choose := rfl

private lemma gammaTailConst_pos : 0 < gammaTailConst :=
  (exists_integral_exp_neg_mul_rpow_le 1 one_pos).choose_spec.2.choose_spec.1

private lemma gammaTail_spec {R : ℝ} (hR : gammaTailCut < R) :
    |∫ r in Set.Ioi R, Real.exp (-r) * r ^ (1 : ℝ)| ≤ gammaTailConst * R ^ (-(1 : ℝ)) :=
  (exists_integral_exp_neg_mul_rpow_le 1 one_pos).choose_spec.2.choose_spec.2 R hR

/-- Explicit large-time threshold $T_0(\gamma, \alpha_0, \alpha_1, \lambda_1) \ge 1$ for
strict negativity of $\partial_\alpha B_\alpha(\lambda, t_0)$ on $[\alpha_0, \alpha_1]$ and
$\lambda \ge \lambda_1$. -/
noncomputable def thresholdTime (γ α₀ α₁ lam₁ : ℝ) : ℝ :=
  let c₀ : ℝ := cutoffConst γ α₀ lam₁
  let sMin : ℝ := min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi))
  let M : ℝ := max 1 c₀⁻¹
  let C₀₀ : ℝ := ((γ * sMin) / (25 * Real.pi)) *
    ∫ ξ in Set.Ioc (0 : ℝ) c₀, Real.exp (-ξ) * min 1 (ξ ^ α₁)
  let Mint : ℝ := ∫ ξ in Set.Ioi (0 : ℝ),
    Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)
  let Kshort : ℝ :=
    ((4 * γ / Real.pi) + (48 * γ ^ 2 / Real.pi) + (32 * γ ^ 3 / Real.pi)) * (2 + Real.pi) * Mint
  let Ktail : ℝ :=
    (4 / (Real.pi * γ * sMin ^ 2)) * (2 + Real.pi) * M * gammaTailConst * c₀⁻¹
  let KJ1 : ℝ := (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * sMin ^ 3)) * M * (2 / c₀ ^ 2)
  let KJ2 : ℝ := (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam₁ ^ 2 * sMin ^ 3)) * (M ^ 3) *
    (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) * (1 / α₀)
  max 1 (max c₀⁻¹ (max ((gammaTailCut + 1) / c₀)
    (Real.exp ((Kshort + Ktail + KJ1 + KJ2 + 1) / C₀₀) + 1)))

theorem thresholdTime_def (γ α₀ α₁ lam₁ : ℝ) :
    thresholdTime γ α₀ α₁ lam₁ =
      let c₀ : ℝ := cutoffConst γ α₀ lam₁
      let sMin : ℝ := min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi))
      let M : ℝ := max 1 c₀⁻¹
      let C₀₀ : ℝ := ((γ * sMin) / (25 * Real.pi)) *
        ∫ ξ in Set.Ioc (0 : ℝ) c₀, Real.exp (-ξ) * min 1 (ξ ^ α₁)
      let Mint : ℝ := ∫ ξ in Set.Ioi (0 : ℝ),
        Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)
      let Kshort : ℝ :=
        ((4 * γ / Real.pi) + (48 * γ ^ 2 / Real.pi) + (32 * γ ^ 3 / Real.pi)) *
          (2 + Real.pi) * Mint
      let Ktail : ℝ :=
        (4 / (Real.pi * γ * sMin ^ 2)) * (2 + Real.pi) * M * gammaTailConst * c₀⁻¹
      let KJ1 : ℝ := (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * sMin ^ 3)) * M * (2 / c₀ ^ 2)
      let KJ2 : ℝ := (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam₁ ^ 2 * sMin ^ 3)) * (M ^ 3) *
        (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) * (1 / α₀)
      max 1 (max c₀⁻¹ (max ((gammaTailCut + 1) / c₀)
        (Real.exp ((Kshort + Ktail + KJ1 + KJ2 + 1) / C₀₀) + 1))) := rfl

/-- The threshold time $T_0(\gamma, \alpha_0, \alpha_1, \lambda_1)$ is always at least $1$. -/
theorem one_le_thresholdTime (γ α₀ α₁ lam₁ : ℝ) : 1 ≤ thresholdTime γ α₀ α₁ lam₁ := by
  rw [thresholdTime_def]
  exact le_max_left _ _

private lemma rpow_neg_mul_log_le_inv {t₀ α₀ : ℝ} (ht₀ : 1 ≤ t₀) (hα₀ : 0 < α₀) :
    t₀ ^ (-α₀) * Real.log t₀ ≤ 1 / α₀ := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀
  have hlog : Real.log (t₀ ^ α₀) ≤ t₀ ^ α₀ :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht₀_pos α₀)).trans (by linarith)
  rw [Real.log_rpow ht₀_pos] at hlog
  have h1 : Real.log t₀ ≤ (1 / α₀) * t₀ ^ α₀ := by
    rw [one_div_mul_eq_div, le_div_iff₀' hα₀]; exact hlog
  calc t₀ ^ (-α₀) * Real.log t₀
      ≤ t₀ ^ (-α₀) * ((1 / α₀) * t₀ ^ α₀) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht₀_pos.le _)
    _ = (1 / α₀) * (t₀ ^ (-α₀) * t₀ ^ α₀) := by ring
    _ = 1 / α₀ := by rw [← Real.rpow_add ht₀_pos, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma rpow_mul_exp_neg_mul_log_le {t₀ α₁ c₀ : ℝ} (ht₀ : 1 ≤ t₀) (hα₁ : α₁ ≤ 1)
    (hc₀ : 0 < c₀) :
    t₀ ^ α₁ * Real.exp (-c₀ * t₀) * Real.log t₀ ≤ 2 / c₀ ^ 2 := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀
  have hlog_nn : 0 ≤ Real.log t₀ := Real.log_nonneg ht₀
  have hlog_le : Real.log t₀ ≤ t₀ := (Real.log_le_sub_one_of_pos ht₀_pos).trans (by linarith)
  have htα : t₀ ^ α₁ ≤ t₀ :=
    (Real.rpow_le_rpow_of_exponent_le ht₀ hα₁).trans_eq (Real.rpow_one t₀)
  have hexp_sum := Real.sum_le_exp_of_nonneg (mul_nonneg hc₀.le ht₀_pos.le) 3
  have hquad : (c₀ * t₀) ^ 2 / 2 ≤ Real.exp (c₀ * t₀) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp_sum
    norm_num at hexp_sum
    linarith [mul_nonneg hc₀.le ht₀_pos.le]
  have hexp_bound : t₀ ^ 2 * Real.exp (-c₀ * t₀) ≤ 2 / c₀ ^ 2 := by
    have hmul : (c₀ * t₀) ^ 2 * Real.exp (-c₀ * t₀) ≤ 2 := by
      have h1 : (c₀ * t₀) ^ 2 ≤ 2 * Real.exp (c₀ * t₀) := by linarith
      calc (c₀ * t₀) ^ 2 * Real.exp (-c₀ * t₀)
          ≤ (2 * Real.exp (c₀ * t₀)) * Real.exp (-c₀ * t₀) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 2 * (Real.exp (c₀ * t₀) * Real.exp (-(c₀ * t₀))) := by
            rw [show -c₀ * t₀ = -(c₀ * t₀) by ring]; ring
        _ = 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc t₀ ^ 2 * Real.exp (-c₀ * t₀)
        = ((c₀ * t₀) ^ 2 * Real.exp (-c₀ * t₀)) / c₀ ^ 2 := by field_simp
      _ ≤ 2 / c₀ ^ 2 := div_le_div_of_nonneg_right hmul (sq_nonneg c₀)
  calc t₀ ^ α₁ * Real.exp (-c₀ * t₀) * Real.log t₀
      = (t₀ ^ α₁ * Real.log t₀) * Real.exp (-c₀ * t₀) := by ring
    _ ≤ (t₀ * t₀) * Real.exp (-c₀ * t₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul htα hlog_le hlog_nn ht₀_pos.le) (Real.exp_pos _).le
    _ = t₀ ^ 2 * Real.exp (-c₀ * t₀) := by ring
    _ ≤ 2 / c₀ ^ 2 := hexp_bound

private lemma main_lemma_rem_bound {γ α₀ α₁ α lam₁ lam t₀ : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα : α ∈ Set.Icc α₀ α₁) (hlam₁ : 0 < lam₁)
    (hlam : lam₁ ≤ lam) (ht₀_ge_one : 1 ≤ t₀) (ht₀_ge_cinv : (cutoffConst γ α₀ lam₁)⁻¹ ≤ t₀)
    (ht₀_ge_cut : (gammaTailCut + 1) / cutoffConst γ α₀ lam₁ ≤ t₀)
    (hp1 : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * derivPiece1 γ α lam t₀ ξ) (Set.Ioi 0))
    (hp3 : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * derivPiece3 γ α lam t₀ ξ) (Set.Ioi 0))
    (hp4 : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * derivPiece4 γ α lam t₀ ξ) (Set.Ioi 0)) :
    let c₀ : ℝ := cutoffConst γ α₀ lam₁
    let sMin : ℝ := min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi))
    let M : ℝ := max 1 c₀⁻¹
    let Mint : ℝ := ∫ ξ in Set.Ioi (0 : ℝ),
      Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)
    let Kshort : ℝ :=
      ((4 * γ / Real.pi) + (48 * γ ^ 2 / Real.pi) + (32 * γ ^ 3 / Real.pi)) * (2 + Real.pi) * Mint
    let Ktail : ℝ :=
      (4 / (Real.pi * γ * sMin ^ 2)) * (2 + Real.pi) * M * gammaTailConst * c₀⁻¹
    derivTerm2 γ α lam t₀ + derivTerm4 γ α lam t₀ + derivTerm5 γ α lam t₀ ≤
      ((Kshort + Ktail) / lam) * t₀ ^ (-α - 1) := by
  intro c₀ sMin M Mint Kshort Ktail
  have hα₀₁ : α₀ ≤ α₁ := hα.1.trans hα.2
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα.1, hα.2.trans_lt hα₁⟩
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  have hc₀_pos : 0 < c₀ := cutoffConst_pos hγ hlam₁
  have hc₀_cut : IsCutoffConst γ α lam₁ c₀ :=
    isCutoffConst_cutoffConst hγ hlam₁ hα₀ hα.1
  have hsMin : 0 < sMin := sin_min_pos hα₀ hα₁ hα₀₁
  have hsin : sMin ≤ Real.sin (α * Real.pi) := sin_mul_pi_ge_min hα₀ hα₁ hα
  have hM_one : 1 ≤ M := le_max_left _ _
  have hM_inv : c₀⁻¹ ≤ M := le_max_right _ _
  have hM_pow : c₀ ^ (-α) ≤ M := by
    by_cases hc₁ : c₀ ≤ 1
    · have h1 : c₀ ^ (-α) ≤ c₀ ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hc₀_pos hc₁ (by linarith [hα_Ioo.2])
      rw [Real.rpow_neg_one] at h1
      exact h1.trans hM_inv
    · push Not at hc₁
      exact (Real.rpow_le_one_of_one_le_of_nonpos hc₁.le (neg_nonpos.mpr hα_Ioo.1.le)).trans hM_one
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀_ge_one
  have hc₀t₀_pos : 0 < c₀ * t₀ := mul_pos hc₀_pos ht₀_pos
  have hc₀t₀_ge_one : 1 ≤ c₀ * t₀ := by
    calc (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc₀_pos.ne').symm
      _ ≤ c₀ * t₀ := mul_le_mul_of_nonneg_left ht₀_ge_cinv hc₀_pos.le
  have hint_Mint : IntegrableOn
      (fun ξ ↦ Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)) (Set.Ioi 0) := by
    have hi1 : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * ξ ^ (α₀ - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent hα₀
    have hi2 : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * ξ ^ (3 * α₁ + 1)) (Set.Ioi 0) :=
      (Real.GammaIntegral_convergent (by linarith : 0 < 3 * α₁ + 2)).congr_fun
        (fun ξ _ ↦ by ring_nf) measurableSet_Ioi
    have hi3 : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * (1 : ℝ)) (Set.Ioi 0) := by
      simpa using Real.GammaIntegral_convergent zero_lt_one
    exact ((hi1.add hi2).add hi3).congr_fun (fun ξ _ ↦ by dsimp [Pi.add_apply]; ring)
      measurableSet_Ioi
  have hMint_nn : 0 ≤ Mint := setIntegral_nonneg measurableSet_Ioi fun ξ hξ ↦
    mul_nonneg (Real.exp_pos _).le (by
      have := Real.rpow_nonneg (Set.mem_Ioi.mp hξ).le (α₀ - 1)
      have := Real.rpow_nonneg (Set.mem_Ioi.mp hξ).le (3 * α₁ + 1)
      positivity)
  have hshort_dom : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ ξ > (0 : ℝ),
      ξ ^ ((k : ℝ) * α) * (|Real.log ξ| + Real.pi) ≤
        (2 + Real.pi) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1) := by
    intro k hk1 hk3 ξ hξ
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hk3' : (k : ℝ) ≤ 3 := Nat.cast_le.mpr hk3
    have hlog := abs_log_add_pi_le hξ
    by_cases hξ1 : ξ ≤ 1
    · have hkα_ge : α₀ ≤ (k : ℝ) * α := by
        calc α₀ = 1 * α₀ := (one_mul _).symm
          _ ≤ (k : ℝ) * α := mul_le_mul hk1' hα.1 hα₀.le (by positivity)
      have hpow : ξ ^ ((k : ℝ) * α) ≤ ξ ^ α₀ :=
        Real.rpow_le_rpow_of_exponent_ge hξ hξ1 hkα_ge
      have h1 : ξ ^ ((k : ℝ) * α) * ξ⁻¹ ≤ ξ ^ (α₀ - 1) := by
        calc ξ ^ ((k : ℝ) * α) * ξ⁻¹ ≤ ξ ^ α₀ * ξ⁻¹ :=
              mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hξ.le)
          _ = ξ ^ (α₀ - 1) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hξ]; ring_nf
      have h2 : ξ ^ ((k : ℝ) * α) * (ξ + Real.pi) ≤ (2 + Real.pi) * 1 := by
        calc ξ ^ ((k : ℝ) * α) * (ξ + Real.pi)
            ≤ 1 * (1 + Real.pi) :=
              mul_le_mul (Real.rpow_le_one hξ.le hξ1 (mul_nonneg (Nat.cast_nonneg k) hα_Ioo.1.le))
                (by linarith) (by positivity) zero_le_one
          _ ≤ (2 + Real.pi) * 1 := by linarith [Real.pi_pos]
      calc ξ ^ ((k : ℝ) * α) * (|Real.log ξ| + Real.pi)
          ≤ ξ ^ ((k : ℝ) * α) * (ξ⁻¹ + ξ + Real.pi) :=
            mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hξ.le _)
        _ = ξ ^ ((k : ℝ) * α) * ξ⁻¹ + ξ ^ ((k : ℝ) * α) * (ξ + Real.pi) := by ring
        _ ≤ ξ ^ (α₀ - 1) + (2 + Real.pi) * 1 := add_le_add h1 h2
        _ ≤ (2 + Real.pi) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1) := by
            have hle1 : ξ ^ (α₀ - 1) ≤ (2 + Real.pi) * ξ ^ (α₀ - 1) :=
              le_mul_of_one_le_left (Real.rpow_nonneg hξ.le _) (by linarith [Real.pi_pos])
            have hle2 : 0 ≤ (2 + Real.pi) * ξ ^ (3 * α₁ + 1) :=
              mul_nonneg (by linarith [Real.pi_pos]) (Real.rpow_nonneg hξ.le _)
            linarith
    · push Not at hξ1
      have hkα_le : (k : ℝ) * α ≤ 3 * α₁ :=
        mul_le_mul hk3' hα.2 hα_Ioo.1.le (by norm_num)
      have hpow : ξ ^ ((k : ℝ) * α) ≤ ξ ^ (3 * α₁) :=
        Real.rpow_le_rpow_of_exponent_le hξ1.le hkα_le
      have hlog2 : ξ⁻¹ + ξ + Real.pi ≤ (2 + Real.pi) * ξ := by
        have hinv_le : ξ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hξ1.le
        have hpi_mul : 1 + Real.pi ≤ (1 + Real.pi) * ξ :=
          le_mul_of_one_le_right (by linarith [Real.pi_pos]) hξ1.le
        linarith
      have h1 : ξ ^ ((k : ℝ) * α) * (ξ⁻¹ + ξ + Real.pi) ≤
          (2 + Real.pi) * ξ ^ (3 * α₁ + 1) := by
        calc ξ ^ ((k : ℝ) * α) * (ξ⁻¹ + ξ + Real.pi)
            ≤ ξ ^ (3 * α₁) * ((2 + Real.pi) * ξ) :=
              mul_le_mul hpow hlog2 (by positivity) (Real.rpow_nonneg hξ.le _)
          _ = (2 + Real.pi) * (ξ ^ (3 * α₁) * ξ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = (2 + Real.pi) * ξ ^ (3 * α₁ + 1) := by rw [← Real.rpow_add hξ]
      calc ξ ^ ((k : ℝ) * α) * (|Real.log ξ| + Real.pi)
          ≤ ξ ^ ((k : ℝ) * α) * (ξ⁻¹ + ξ + Real.pi) :=
            mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hξ.le _)
        _ ≤ (2 + Real.pi) * ξ ^ (3 * α₁ + 1) := h1
        _ ≤ (2 + Real.pi) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1) := by
            have hle1 : 0 ≤ (2 + Real.pi) * ξ ^ (α₀ - 1) :=
              mul_nonneg (by linarith [Real.pi_pos]) (Real.rpow_nonneg hξ.le _)
            linarith [Real.pi_pos]
  have htail_lin_bound : (∫ ξ in Set.Ioi (c₀ * t₀), Real.exp (-ξ) * ξ) ≤
      gammaTailConst * c₀⁻¹ * t₀⁻¹ := by
    have hgt : gammaTailCut < c₀ * t₀ := by
      have : gammaTailCut + 1 ≤ c₀ * t₀ := by
        calc gammaTailCut + 1 = c₀ * ((gammaTailCut + 1) / c₀) := by field_simp
          _ ≤ c₀ * t₀ := mul_le_mul_of_nonneg_left ht₀_ge_cut hc₀_pos.le
      exact lt_of_lt_of_le (lt_add_one gammaTailCut) this
    have h1 := gammaTail_spec hgt
    have heq : (fun r : ℝ ↦ Real.exp (-r) * r ^ (1 : ℝ)) = (fun r : ℝ ↦ Real.exp (-r) * r) :=
      funext fun r ↦ by rw [Real.rpow_one]
    rw [heq] at h1
    have hnn : 0 ≤ ∫ r in Set.Ioi (c₀ * t₀), Real.exp (-r) * r :=
      setIntegral_nonneg measurableSet_Ioi fun r hr ↦
        mul_nonneg (Real.exp_pos _).le (hc₀t₀_pos.trans (Set.mem_Ioi.mp hr)).le
    rw [abs_of_nonneg hnn, Real.rpow_neg_one, mul_inv] at h1
    calc (∫ ξ in Set.Ioi (c₀ * t₀), Real.exp (-ξ) * ξ)
        ≤ gammaTailConst * (c₀⁻¹ * t₀⁻¹) := h1
      _ = gammaTailConst * c₀⁻¹ * t₀⁻¹ := by ring
  have hsum_eq : derivTerm2 γ α lam t₀ + derivTerm4 γ α lam t₀ + derivTerm5 γ α lam t₀ =
      t₀ ^ (α - 1) * ∫ ξ in Set.Ioi (0 : ℝ),
        Real.exp (-ξ) * (derivPiece1 γ α lam t₀ ξ -
          derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ) := by
    have heq_f :
        (fun ξ ↦ Real.exp (-ξ) * (derivPiece1 γ α lam t₀ ξ -
          derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ)) =
        (fun ξ ↦ Real.exp (-ξ) * derivPiece1 γ α lam t₀ ξ -
          Real.exp (-ξ) * derivPiece3 γ α lam t₀ ξ -
          Real.exp (-ξ) * derivPiece4 γ α lam t₀ ξ) := by
      ext ξ; ring
    have hsub1 :
        (∫ ξ in Set.Ioi (0 : ℝ),
          Real.exp (-ξ) * derivPiece1 γ α lam t₀ ξ -
            Real.exp (-ξ) * derivPiece3 γ α lam t₀ ξ -
            Real.exp (-ξ) * derivPiece4 γ α lam t₀ ξ) =
        (∫ ξ in Set.Ioi (0 : ℝ),
          Real.exp (-ξ) * derivPiece1 γ α lam t₀ ξ -
            Real.exp (-ξ) * derivPiece3 γ α lam t₀ ξ) -
        (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * derivPiece4 γ α lam t₀ ξ) :=
      integral_sub (hp1.sub hp3) hp4
    have hsub2 :
        (∫ ξ in Set.Ioi (0 : ℝ),
          Real.exp (-ξ) * derivPiece1 γ α lam t₀ ξ -
            Real.exp (-ξ) * derivPiece3 γ α lam t₀ ξ) =
        (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * derivPiece1 γ α lam t₀ ξ) -
        (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * derivPiece3 γ α lam t₀ ξ) :=
      integral_sub hp1 hp3
    have ht2 : derivTerm2 γ α lam t₀ =
        t₀ ^ (α - 1) * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * derivPiece1 γ α lam t₀ ξ := by
      rw [derivTerm2_def, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
      rw [derivPiece1_def]
      ring
    have ht4 : derivTerm4 γ α lam t₀ =
        -(t₀ ^ (α - 1) * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * derivPiece3 γ α lam t₀ ξ) := by
      rw [derivTerm4_def, ← neg_mul, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
      rw [derivPiece3_def]
      ring
    have ht5 : derivTerm5 γ α lam t₀ =
        -(t₀ ^ (α - 1) * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * derivPiece4 γ α lam t₀ ξ) := by
      rw [derivTerm5_def, ← neg_mul, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
      rw [derivPiece4_def]
      ring
    rw [heq_f, hsub1, hsub2, ht2, ht4, ht5]
    ring
  have hint_rem : IntegrableOn (fun ξ ↦ Real.exp (-ξ) *
      (derivPiece1 γ α lam t₀ ξ - derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ))
      (Set.Ioi 0) :=
    ((hp1.sub hp3).sub hp4).congr_fun (fun ξ _ ↦ by dsimp [Pi.sub_apply]; ring) measurableSet_Ioi
  rw [hsum_eq, ← Set.Ioc_union_Ioi_eq_Ioi hc₀t₀_pos.le,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_rem.mono_set Set.Ioc_subset_Ioi_self)
      (hint_rem.mono_set (Set.Ioi_subset_Ioi hc₀t₀_pos.le)), mul_add]
  have hshort_piece : t₀ ^ (α - 1) * ∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀),
      Real.exp (-ξ) * (derivPiece1 γ α lam t₀ ξ -
        derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ) ≤
      (Kshort / lam) * t₀ ^ (-α - 1) := by
    let C_s : ℝ := ((4 * γ / Real.pi) + (48 * γ ^ 2 / Real.pi) + (32 * γ ^ 3 / Real.pi)) *
      (2 + Real.pi) * (lam⁻¹ * t₀ ^ (-2 * α))
    have hpt_s : ∀ ξ ∈ Set.Ioc (0 : ℝ) (c₀ * t₀),
        Real.exp (-ξ) * (derivPiece1 γ α lam t₀ ξ -
          derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ) ≤
        C_s * (Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)) := by
      intro ξ hξ
      have hξ_pos : 0 < ξ := hξ.1
      have hD_ge := rescaledDenom_ge hγ hα_Ioo hlam₁ hlam ht₀_pos hc₀_cut hξ.1.le hξ.2
      have hd_pos : 0 < rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 :=
        rescaledDenom_pos hγ hα_Ioo hlam_pos hξ_pos
      have hdens_le := rescaledDensity_le hγ hα_Ioo hlam₁ hlam ht₀_pos hc₀_cut hξ.1.le hξ.2
      have hdens_nn := rescaledDensity_nonneg hγ hα_Ioo hlam_pos ht₀_pos hξ_pos.le
      have hf_le := rescaledShift_le hγ hα_Ioo hlam₁ hlam ht₀_pos hc₀_cut hξ.1.le hξ.2
      have hf_ge := rescaledShift_ge hγ hα_Ioo hlam₁ hlam ht₀_pos hc₀_cut hξ.1.le hξ.2
      have hf_abs : |rescaledShift γ α lam t₀ ξ| ≤ (3 / 2) * lam * t₀ ^ α := by
        rw [abs_of_nonneg ((by positivity : 0 ≤ (1 / 2) * lam * t₀ ^ α).trans hf_ge)]
        exact hf_le
      have hg_le : rescaledNum γ α lam ξ ≤ lam * γ * ξ ^ α := by
        rw [rescaledNum_def]
        exact mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)
      have hg_nn := (rescaledNum_pos hγ hα_Ioo hlam_pos hξ_pos).le
      have htrig1 : |Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi)| ≤
          |Real.log ξ| + Real.pi := by
        calc _ ≤ |Real.log ξ * Real.sin (α * Real.pi)| + |Real.pi * Real.cos (α * Real.pi)| :=
              abs_add_le _ _
          _ = |Real.log ξ| * |Real.sin (α * Real.pi)| + Real.pi * |Real.cos (α * Real.pi)| := by
              rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
          _ ≤ |Real.log ξ| * 1 + Real.pi * 1 := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact Real.abs_cos_le_one _
          _ = |Real.log ξ| + Real.pi := by ring
      have htrig2 : |Real.log ξ * Real.cos (α * Real.pi) - Real.pi * Real.sin (α * Real.pi)| ≤
          |Real.log ξ| + Real.pi := by
        calc _ ≤ |Real.log ξ * Real.cos (α * Real.pi)| + |Real.pi * Real.sin (α * Real.pi)| :=
              abs_sub _ _
          _ = |Real.log ξ| * |Real.cos (α * Real.pi)| + Real.pi * |Real.sin (α * Real.pi)| := by
              rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
          _ ≤ |Real.log ξ| * 1 + Real.pi * 1 := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_sin_le_one _
          _ = |Real.log ξ| + Real.pi := by ring
      have hD_inv : (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)⁻¹ ≤
          4 * lam⁻¹ ^ 2 * t₀ ^ (-2 * α) := by
        have h1 : ((1 / 4) * (lam * t₀ ^ α) ^ 2)⁻¹ = 4 * lam⁻¹ ^ 2 * t₀ ^ (-2 * α) := by
          have ht2α : (t₀ ^ α) ^ 2 = t₀ ^ (2 * α) := by
            rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul ht₀_pos.le]; ring_nf
          rw [mul_pow, ht2α, show -2 * α = -(2 * α) by ring, Real.rpow_neg ht₀_pos.le (2 * α)]
          field_simp
        exact (inv_anti₀ (by positivity) hD_ge).trans_eq h1
      have hP1 : |derivPiece1 γ α lam t₀ ξ| ≤
          (4 * γ / Real.pi) * lam⁻¹ * t₀ ^ (-2 * α) * (ξ ^ α * (|Real.log ξ| + Real.pi)) := by
        rw [derivPiece1_def, abs_mul, abs_of_pos (div_pos hγ Real.pi_pos), abs_div,
          abs_of_pos hd_pos, abs_mul, abs_mul, abs_of_pos hlam_pos,
          abs_of_nonneg (Real.rpow_nonneg hξ_pos.le α), div_eq_mul_inv]
        calc (γ / Real.pi) * (lam * ξ ^ α *
              |Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi)| *
              (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)⁻¹)
            ≤ (γ / Real.pi) * (lam * ξ ^ α * (|Real.log ξ| + Real.pi) *
                (4 * lam⁻¹ ^ 2 * t₀ ^ (-2 * α))) := by gcongr
          _ = (4 * γ / Real.pi) * (lam * lam⁻¹ ^ 2) * t₀ ^ (-2 * α) *
                (ξ ^ α * (|Real.log ξ| + Real.pi)) := by ring
          _ = (4 * γ / Real.pi) * lam⁻¹ * t₀ ^ (-2 * α) *
                (ξ ^ α * (|Real.log ξ| + Real.pi)) := by
              have : lam * lam⁻¹ ^ 2 = lam⁻¹ := by field_simp
              rw [this]
      have hP3 : |derivPiece3 γ α lam t₀ ξ| ≤
          (48 * γ ^ 2 / Real.pi) * lam⁻¹ * t₀ ^ (-3 * α) *
            (ξ ^ (2 * α) * (|Real.log ξ| + Real.pi)) := by
        rw [derivPiece3_def, abs_mul, abs_of_nonneg hdens_nn, abs_div, abs_of_pos hd_pos,
          abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
          abs_of_pos hlam_pos, abs_of_pos hγ,
          abs_of_nonneg (Real.rpow_nonneg hξ_pos.le α), div_eq_mul_inv]
        have hξ2α : ξ ^ α * ξ ^ α = ξ ^ (2 * α) := by
          rw [← Real.rpow_add hξ_pos]; ring_nf
        have ht3α : t₀ ^ (-2 * α) * t₀ ^ α * t₀ ^ (-2 * α) = t₀ ^ (-3 * α) := by
          rw [← Real.rpow_add ht₀_pos, ← Real.rpow_add ht₀_pos]; ring_nf
        calc rescaledDensity γ α lam t₀ ξ *
              (2 * |rescaledShift γ α lam t₀ ξ| * lam * γ * ξ ^ α *
                |Real.log ξ * Real.cos (α * Real.pi) - Real.pi * Real.sin (α * Real.pi)| *
                (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)⁻¹)
            ≤ ((4 * γ / Real.pi) * (ξ ^ α / (lam * t₀ ^ (2 * α)))) *
                (2 * ((3 / 2) * lam * t₀ ^ α) * lam * γ * ξ ^ α *
                  (|Real.log ξ| + Real.pi) * (4 * lam⁻¹ ^ 2 * t₀ ^ (-2 * α))) := by gcongr
          _ = (48 * γ ^ 2 / Real.pi) * (lam⁻¹ * (lam * lam * lam⁻¹ ^ 2)) *
                (t₀ ^ (-2 * α) * t₀ ^ α * t₀ ^ (-2 * α)) *
                ((ξ ^ α * ξ ^ α) * (|Real.log ξ| + Real.pi)) := by
              simp only [div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg ht₀_pos.le]; ring
          _ = (48 * γ ^ 2 / Real.pi) * lam⁻¹ * t₀ ^ (-3 * α) *
                (ξ ^ (2 * α) * (|Real.log ξ| + Real.pi)) := by
              have : lam⁻¹ * (lam * lam * lam⁻¹ ^ 2) = lam⁻¹ := by field_simp
              rw [this, ht3α, hξ2α]
      have hP4 : |derivPiece4 γ α lam t₀ ξ| ≤
          (32 * γ ^ 3 / Real.pi) * lam⁻¹ * t₀ ^ (-4 * α) *
            (ξ ^ (3 * α) * (|Real.log ξ| + Real.pi)) := by
        rw [derivPiece4_def, abs_mul, abs_of_nonneg hdens_nn, abs_div, abs_of_pos hd_pos,
          abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
          abs_of_nonneg hg_nn, abs_of_pos hlam_pos, abs_of_pos hγ,
          abs_of_nonneg (Real.rpow_nonneg hξ_pos.le α), div_eq_mul_inv]
        have hξ3α : ξ ^ α * ξ ^ α * ξ ^ α = ξ ^ (3 * α) := by
          rw [← Real.rpow_add hξ_pos, ← Real.rpow_add hξ_pos]; ring_nf
        have ht4α : t₀ ^ (-2 * α) * t₀ ^ (-2 * α) = t₀ ^ (-4 * α) := by
          rw [← Real.rpow_add ht₀_pos]; ring_nf
        calc rescaledDensity γ α lam t₀ ξ *
              (2 * rescaledNum γ α lam ξ * lam * γ * ξ ^ α *
                |Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi)| *
                (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)⁻¹)
            ≤ ((4 * γ / Real.pi) * (ξ ^ α / (lam * t₀ ^ (2 * α)))) *
                (2 * (lam * γ * ξ ^ α) * lam * γ * ξ ^ α *
                  (|Real.log ξ| + Real.pi) * (4 * lam⁻¹ ^ 2 * t₀ ^ (-2 * α))) := by gcongr
          _ = (32 * γ ^ 3 / Real.pi) * (lam⁻¹ * (lam * lam * lam⁻¹ ^ 2)) *
                (t₀ ^ (-2 * α) * t₀ ^ (-2 * α)) *
                ((ξ ^ α * ξ ^ α * ξ ^ α) * (|Real.log ξ| + Real.pi)) := by
              simp only [div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg ht₀_pos.le]; ring
          _ = (32 * γ ^ 3 / Real.pi) * lam⁻¹ * t₀ ^ (-4 * α) *
                (ξ ^ (3 * α) * (|Real.log ξ| + Real.pi)) := by
              have : lam⁻¹ * (lam * lam * lam⁻¹ ^ 2) = lam⁻¹ := by field_simp
              rw [this, ht4α, hξ3α]
      have ht3_le : t₀ ^ (-3 * α) ≤ t₀ ^ (-2 * α) :=
        Real.rpow_le_rpow_of_exponent_le ht₀_ge_one (by linarith [hα_Ioo.1])
      have ht4_le : t₀ ^ (-4 * α) ≤ t₀ ^ (-2 * α) :=
        Real.rpow_le_rpow_of_exponent_le ht₀_ge_one (by linarith [hα_Ioo.1])
      have hd1 := hshort_dom 1 le_rfl (by norm_num) ξ hξ_pos
      have hd2 := hshort_dom 2 (by norm_num) (by norm_num) ξ hξ_pos
      have hd3 := hshort_dom 3 (by norm_num) le_rfl ξ hξ_pos
      simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hd1 hd2 hd3
      have htri :
          derivPiece1 γ α lam t₀ ξ - derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ ≤
          |derivPiece1 γ α lam t₀ ξ| + |derivPiece3 γ α lam t₀ ξ| +
            |derivPiece4 γ α lam t₀ ξ| := by
        linarith [le_abs_self (derivPiece1 γ α lam t₀ ξ),
          neg_le_abs (derivPiece3 γ α lam t₀ ξ), neg_le_abs (derivPiece4 γ α lam t₀ ξ)]
      have hsum_le : |derivPiece1 γ α lam t₀ ξ| + |derivPiece3 γ α lam t₀ ξ| +
          |derivPiece4 γ α lam t₀ ξ| ≤
          C_s * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1) := by
        have h1 : |derivPiece1 γ α lam t₀ ξ| ≤
            (4 * γ / Real.pi) * (2 + Real.pi) * (lam⁻¹ * t₀ ^ (-2 * α)) *
              (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1) := by
          calc |derivPiece1 γ α lam t₀ ξ|
              ≤ (4 * γ / Real.pi) * lam⁻¹ * t₀ ^ (-2 * α) *
                  ((2 + Real.pi) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)) :=
                hP1.trans (mul_le_mul_of_nonneg_left hd1 (by positivity))
            _ = _ := by ring
        have h3 : |derivPiece3 γ α lam t₀ ξ| ≤
            (48 * γ ^ 2 / Real.pi) * (2 + Real.pi) * (lam⁻¹ * t₀ ^ (-2 * α)) *
              (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1) := by
          calc |derivPiece3 γ α lam t₀ ξ|
              ≤ (48 * γ ^ 2 / Real.pi) * lam⁻¹ * t₀ ^ (-3 * α) *
                  ((2 + Real.pi) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)) :=
                hP3.trans (mul_le_mul_of_nonneg_left hd2 (by positivity))
            _ ≤ (48 * γ ^ 2 / Real.pi) * lam⁻¹ * t₀ ^ (-2 * α) *
                  ((2 + Real.pi) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)) := by gcongr
            _ = _ := by ring
        have h4 : |derivPiece4 γ α lam t₀ ξ| ≤
            (32 * γ ^ 3 / Real.pi) * (2 + Real.pi) * (lam⁻¹ * t₀ ^ (-2 * α)) *
              (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1) := by
          calc |derivPiece4 γ α lam t₀ ξ|
              ≤ (32 * γ ^ 3 / Real.pi) * lam⁻¹ * t₀ ^ (-4 * α) *
                  ((2 + Real.pi) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)) :=
                hP4.trans (mul_le_mul_of_nonneg_left hd3 (by positivity))
            _ ≤ (32 * γ ^ 3 / Real.pi) * lam⁻¹ * t₀ ^ (-2 * α) *
                  ((2 + Real.pi) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)) := by gcongr
            _ = _ := by ring
        dsimp only [C_s]; linarith
      calc Real.exp (-ξ) * (derivPiece1 γ α lam t₀ ξ -
            derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ)
          ≤ Real.exp (-ξ) * (C_s * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)) :=
            mul_le_mul_of_nonneg_left (htri.trans hsum_le) (Real.exp_pos _).le
        _ = C_s * (Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)) := by ring
    have hmono := setIntegral_mono_on (hint_rem.mono_set Set.Ioc_subset_Ioi_self)
      ((hint_Mint.mono_set Set.Ioc_subset_Ioi_self).const_mul C_s) measurableSet_Ioc hpt_s
    rw [integral_const_mul] at hmono
    have hMint_sub : (∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀),
        Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)) ≤ Mint := by
      refine setIntegral_mono_set hint_Mint ?_ (Eventually.of_forall Set.Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have hξ_pos : 0 < ξ := Set.mem_Ioi.mp hξ
      exact mul_nonneg (Real.exp_pos _).le (by
        have := Real.rpow_nonneg hξ_pos.le (α₀ - 1)
        have := Real.rpow_nonneg hξ_pos.le (3 * α₁ + 1)
        positivity)
    have hp : t₀ ^ (α - 1) * t₀ ^ (-2 * α) = t₀ ^ (-α - 1) := by
      rw [← Real.rpow_add ht₀_pos]; ring_nf
    calc t₀ ^ (α - 1) * ∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀),
          Real.exp (-ξ) * (derivPiece1 γ α lam t₀ ξ -
            derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ)
        ≤ t₀ ^ (α - 1) * (C_s * Mint) :=
          mul_le_mul_of_nonneg_left
            (hmono.trans (mul_le_mul_of_nonneg_left hMint_sub (by positivity)))
            (Real.rpow_nonneg ht₀_pos.le _)
      _ = (Kshort / lam) * (t₀ ^ (α - 1) * t₀ ^ (-2 * α)) := by
          dsimp only [Kshort, C_s]; rw [div_eq_mul_inv]; ring
      _ = (Kshort / lam) * t₀ ^ (-α - 1) := by rw [hp]
  have htail_piece : t₀ ^ (α - 1) * ∫ ξ in Set.Ioi (c₀ * t₀),
      Real.exp (-ξ) * (derivPiece1 γ α lam t₀ ξ -
        derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ) ≤
      (Ktail / lam) * t₀ ^ (-α - 1) := by
    let C_t : ℝ := (4 / (Real.pi * γ * lam * sMin ^ 2)) * (2 + Real.pi) * M * t₀ ^ (-α)
    have hint_exp1 : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * ξ) (Set.Ioi 0) := by
      have hi := Real.GammaIntegral_convergent two_pos
      exact hi.congr_fun (fun ξ _ ↦ by norm_num) measurableSet_Ioi
    have hpt_t : ∀ ξ ∈ Set.Ioi (c₀ * t₀),
        Real.exp (-ξ) * (derivPiece1 γ α lam t₀ ξ -
          derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ) ≤
        C_t * (Real.exp (-ξ) * ξ) := by
      intro ξ hξ
      have hξ_gt : c₀ * t₀ < ξ := Set.mem_Ioi.mp hξ
      have hξ_pos : 0 < ξ := hc₀t₀_pos.trans hξ_gt
      have hξ_gt_one : 1 < ξ := hc₀t₀_ge_one.trans_lt hξ_gt
      set f : ℝ := rescaledShift γ α lam t₀ ξ
      set g : ℝ := rescaledNum γ α lam ξ
      set D : ℝ := f ^ 2 + g ^ 2
      have hg_pos : 0 < g := rescaledNum_pos hγ hα_Ioo hlam_pos hξ_pos
      have hd_pos : 0 < D := rescaledDenom_pos hγ hα_Ioo hlam_pos hξ_pos
      have hdens := rescaledDensity_le_of_gt hγ hα_Ioo hlam_pos ht₀_pos hc₀_cut hξ_gt
      have hdens_nn := rescaledDensity_nonneg hγ hα_Ioo hlam_pos ht₀_pos hξ_pos.le
      have hdens' : rescaledDensity γ α lam t₀ ξ ≤
          1 / (Real.pi * γ * lam * sMin) * (1 / ξ ^ α) :=
        hdens.trans (mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (by positivity) (by gcongr)) (by positivity))
      have h2fg_D : 2 * |f| * g / D ≤ 1 := by
        rw [div_le_one hd_pos]
        calc 2 * |f| * g ≤ |f| ^ 2 + g ^ 2 := two_mul_le_add_sq |f| g
          _ = f ^ 2 + g ^ 2 := by rw [sq_abs]
          _ = D := rfl
      have h2gg_D : 2 * g * g / D ≤ 2 := by
        rw [div_le_iff₀ hd_pos]
        calc 2 * g * g = 2 * (0 + g ^ 2) := by ring
          _ ≤ 2 * (f ^ 2 + g ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add_left (sq_nonneg f) _) zero_le_two
          _ = 2 * D := rfl
      have htrig1 : |Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi)| ≤
          |Real.log ξ| + Real.pi := by
        calc _ ≤ |Real.log ξ * Real.sin (α * Real.pi)| + |Real.pi * Real.cos (α * Real.pi)| :=
              abs_add_le _ _
          _ = |Real.log ξ| * |Real.sin (α * Real.pi)| + Real.pi * |Real.cos (α * Real.pi)| := by
              rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
          _ ≤ |Real.log ξ| * 1 + Real.pi * 1 := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact Real.abs_cos_le_one _
          _ = |Real.log ξ| + Real.pi := by ring
      have htrig2 : |Real.log ξ * Real.cos (α * Real.pi) - Real.pi * Real.sin (α * Real.pi)| ≤
          |Real.log ξ| + Real.pi := by
        calc _ ≤ |Real.log ξ * Real.cos (α * Real.pi)| + |Real.pi * Real.sin (α * Real.pi)| :=
              abs_sub _ _
          _ = |Real.log ξ| * |Real.cos (α * Real.pi)| + Real.pi * |Real.sin (α * Real.pi)| := by
              rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
          _ ≤ |Real.log ξ| * 1 + Real.pi * 1 := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_sin_le_one _
          _ = |Real.log ξ| + Real.pi := by ring
      have hT1 : |derivPiece1 γ α lam t₀ ξ| ≤
          rescaledDensity γ α lam t₀ ξ * ((|Real.log ξ| + Real.pi) / sMin) := by
        rw [derivPiece1_def]
        have hsin_ne : Real.sin (α * Real.pi) ≠ 0 := (hsMin.trans_le hsin).ne'
        have heq : (γ / Real.pi) *
            ((lam * ξ ^ α *
                (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi))) / D) =
            rescaledDensity γ α lam t₀ ξ *
              ((Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi)) /
                Real.sin (α * Real.pi)) := by
          rw [rescaledDensity_def, rescaledNum_def]
          change (γ / Real.pi) *
              ((lam * ξ ^ α *
                  (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi))) / D) =
              (1 / Real.pi) * ((lam * γ * ξ ^ α * Real.sin (α * Real.pi)) / D) *
                ((Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi)) /
                  Real.sin (α * Real.pi))
          field_simp [hd_pos.ne', hsin_ne]
          rw [mul_div_cancel_left₀ _ (by simpa [mul_comm] using hsin_ne)]
        rw [heq, abs_mul, abs_of_nonneg hdens_nn, abs_div,
          abs_of_pos (hsMin.trans_le hsin)]
        exact mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_left (abs_nonneg _) hsMin hsin).trans
            (div_le_div_of_nonneg_right htrig1 hsMin.le)) hdens_nn
      have hT3 : |derivPiece3 γ α lam t₀ ξ| ≤
          rescaledDensity γ α lam t₀ ξ * ((|Real.log ξ| + Real.pi) / sMin) := by
        rw [derivPiece3_def]
        have hsin_ne : Real.sin (α * Real.pi) ≠ 0 := (hsMin.trans_le hsin).ne'
        have heq : (2 * f * lam * γ * ξ ^ α *
            (Real.log ξ * Real.cos (α * Real.pi) - Real.pi * Real.sin (α * Real.pi))) / D =
            (2 * f * g / D) *
              ((Real.log ξ * Real.cos (α * Real.pi) - Real.pi * Real.sin (α * Real.pi)) /
                Real.sin (α * Real.pi)) := by
          rw [show g = lam * γ * ξ ^ α * Real.sin (α * Real.pi) from rescaledNum_def γ α lam ξ,
            div_mul_div_comm]
          refine (div_eq_div_iff hd_pos.ne' (mul_ne_zero hd_pos.ne' hsin_ne)).mpr ?_
          ring
        rw [heq, abs_mul, abs_mul, abs_of_nonneg hdens_nn, abs_div, abs_of_pos hd_pos,
          abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hg_pos, abs_div,
          abs_of_pos (hsMin.trans_le hsin)]
        have hfac : (2 * |f| * g / D) *
            (|Real.log ξ * Real.cos (α * Real.pi) - Real.pi * Real.sin (α * Real.pi)| /
              Real.sin (α * Real.pi)) ≤ 1 * ((|Real.log ξ| + Real.pi) / sMin) :=
          mul_le_mul h2fg_D ((div_le_div_of_nonneg_left (abs_nonneg _) hsMin hsin).trans
            (div_le_div_of_nonneg_right htrig2 hsMin.le))
            (div_nonneg (abs_nonneg _) (hsMin.trans_le hsin).le) zero_le_one
        linarith [mul_le_mul_of_nonneg_left hfac hdens_nn]
      have hT4 : |derivPiece4 γ α lam t₀ ξ| ≤
          rescaledDensity γ α lam t₀ ξ * (2 * ((|Real.log ξ| + Real.pi) / sMin)) := by
        rw [derivPiece4_def]
        have hsin_ne : Real.sin (α * Real.pi) ≠ 0 := (hsMin.trans_le hsin).ne'
        have heq : (2 * g * lam * γ * ξ ^ α *
            (Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi))) / D =
            (2 * g * g / D) *
              ((Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi)) /
                Real.sin (α * Real.pi)) := by
          rw [show g = lam * γ * ξ ^ α * Real.sin (α * Real.pi) from rescaledNum_def γ α lam ξ,
            div_mul_div_comm]
          refine (div_eq_div_iff hd_pos.ne' (mul_ne_zero hd_pos.ne' hsin_ne)).mpr ?_
          ring
        rw [heq, abs_mul, abs_mul, abs_of_nonneg hdens_nn, abs_div, abs_of_pos hd_pos,
          abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hg_pos, abs_div,
          abs_of_pos (hsMin.trans_le hsin)]
        have hfac : (2 * g * g / D) *
            (|Real.log ξ * Real.sin (α * Real.pi) + Real.pi * Real.cos (α * Real.pi)| /
              Real.sin (α * Real.pi)) ≤ 2 * ((|Real.log ξ| + Real.pi) / sMin) :=
          mul_le_mul h2gg_D ((div_le_div_of_nonneg_left (abs_nonneg _) hsMin hsin).trans
            (div_le_div_of_nonneg_right htrig1 hsMin.le))
            (div_nonneg (abs_nonneg _) (hsMin.trans_le hsin).le) zero_le_two
        exact mul_le_mul_of_nonneg_left hfac hdens_nn
      have hlog_xi : |Real.log ξ| + Real.pi ≤ (2 + Real.pi) * ξ := by
        have hlog := abs_log_add_pi_le hξ_pos
        have hinv : ξ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hξ_gt_one.le
        have hpi_mul : Real.pi ≤ Real.pi * ξ :=
          le_mul_of_one_le_right Real.pi_pos.le hξ_gt_one.le
        linarith
      have hξ_neg_α : 1 / ξ ^ α ≤ M * t₀ ^ (-α) := by
        rw [one_div, ← Real.rpow_neg hξ_pos.le]
        have h1 : (c₀ * t₀) ^ (-α) ≤ M * t₀ ^ (-α) := by
          rw [Real.mul_rpow hc₀_pos.le ht₀_pos.le]
          exact mul_le_mul_of_nonneg_right hM_pow (Real.rpow_nonneg ht₀_pos.le _)
        exact (Real.rpow_le_rpow_of_nonpos hc₀t₀_pos hξ_gt.le
          (neg_nonpos.mpr hα_Ioo.1.le)).trans h1
      have htri :
          derivPiece1 γ α lam t₀ ξ - derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ ≤
          |derivPiece1 γ α lam t₀ ξ| + |derivPiece3 γ α lam t₀ ξ| +
            |derivPiece4 γ α lam t₀ ξ| := by
        linarith [le_abs_self (derivPiece1 γ α lam t₀ ξ),
          neg_le_abs (derivPiece3 γ α lam t₀ ξ), neg_le_abs (derivPiece4 γ α lam t₀ ξ)]
      have hsum_t : |derivPiece1 γ α lam t₀ ξ| + |derivPiece3 γ α lam t₀ ξ| +
          |derivPiece4 γ α lam t₀ ξ| ≤ C_t * ξ := by
        calc |derivPiece1 γ α lam t₀ ξ| + |derivPiece3 γ α lam t₀ ξ| + |derivPiece4 γ α lam t₀ ξ|
            ≤ rescaledDensity γ α lam t₀ ξ * (4 * ((|Real.log ξ| + Real.pi) / sMin)) := by
              linarith
          _ ≤ (1 / (Real.pi * γ * lam * sMin) * (M * t₀ ^ (-α))) *
                (4 * (((2 + Real.pi) * ξ) / sMin)) :=
              mul_le_mul (hdens'.trans (mul_le_mul_of_nonneg_left hξ_neg_α (by positivity)))
                (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_xi hsMin.le)
                  zero_le_four)
                (by positivity) (by positivity)
          _ = C_t * ξ := by dsimp [C_t]; ring
      calc Real.exp (-ξ) * (derivPiece1 γ α lam t₀ ξ -
            derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ)
          ≤ Real.exp (-ξ) * (C_t * ξ) :=
            mul_le_mul_of_nonneg_left (htri.trans hsum_t) (Real.exp_pos _).le
        _ = C_t * (Real.exp (-ξ) * ξ) := by ring
    have hmono := setIntegral_mono_on (hint_rem.mono_set (Set.Ioi_subset_Ioi hc₀t₀_pos.le))
      ((hint_exp1.mono_set (Set.Ioi_subset_Ioi hc₀t₀_pos.le)).const_mul C_t)
      measurableSet_Ioi hpt_t
    rw [integral_const_mul] at hmono
    have hp : t₀ ^ (α - 1) * t₀ ^ (-α) * t₀⁻¹ ≤ t₀ ^ (-α - 1) := by
      calc t₀ ^ (α - 1) * t₀ ^ (-α) * t₀⁻¹
          = t₀ ^ (α - 1) * t₀ ^ (-α) * t₀ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        _ = t₀ ^ (α - 1 + -α) * t₀ ^ (-1 : ℝ) := by rw [← Real.rpow_add ht₀_pos]
        _ = t₀ ^ (α - 1 + -α + -1) := by rw [← Real.rpow_add ht₀_pos]
        _ ≤ t₀ ^ (-α - 1) :=
            Real.rpow_le_rpow_of_exponent_le ht₀_ge_one (by linarith [hα_Ioo.2])
    have hKtail_nn : 0 ≤ Ktail / lam := by
      dsimp only [Ktail]
      have := gammaTailConst_pos
      positivity
    calc t₀ ^ (α - 1) * ∫ ξ in Set.Ioi (c₀ * t₀),
          Real.exp (-ξ) * (derivPiece1 γ α lam t₀ ξ -
            derivPiece3 γ α lam t₀ ξ - derivPiece4 γ α lam t₀ ξ)
        ≤ t₀ ^ (α - 1) * (C_t * (gammaTailConst * c₀⁻¹ * t₀⁻¹)) :=
          mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left htail_lin_bound
            (by positivity))) (Real.rpow_nonneg ht₀_pos.le _)
      _ = (Ktail / lam) * (t₀ ^ (α - 1) * t₀ ^ (-α) * t₀⁻¹) := by
          dsimp only [Ktail, C_t]; rw [div_eq_mul_inv]; ring
      _ ≤ (Ktail / lam) * t₀ ^ (-α - 1) :=
          mul_le_mul_of_nonneg_left hp hKtail_nn
  exact add_le_add hshort_piece htail_piece |>.trans_eq (by ring)

private lemma main_lemma_tail_bound {γ α₀ α₁ α lam₁ lam t₀ : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα : α ∈ Set.Icc α₀ α₁) (hlam₁ : 0 < lam₁)
    (hlam : lam₁ ≤ lam) (ht₀_ge_one : 1 ≤ t₀) (ht₀_ge_cinv : (cutoffConst γ α₀ lam₁)⁻¹ ≤ t₀)
    (hintJ : IntegrableOn
      (fun ξ ↦ Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
        (principalNumer γ α lam t₀ ξ /
          (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)))
      (Set.Ioi 0)) :
    t₀ ^ (α - 1) * Real.log t₀ *
      (∫ ξ in Set.Ioi (cutoffConst γ α₀ lam₁ * t₀),
        Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
          (principalNumer γ α lam t₀ ξ /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))) ≤
    (((2 * (γ + max 1 (cutoffConst γ α₀ lam₁)⁻¹) ^ 2 /
          (Real.pi * γ ^ 3 *
            (min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi))) ^ 3)) *
        max 1 (cutoffConst γ α₀ lam₁)⁻¹ * (2 / (cutoffConst γ α₀ lam₁) ^ 2) +
      (2 * (γ + max 1 (cutoffConst γ α₀ lam₁)⁻¹) ^ 2 /
          (Real.pi * γ ^ 3 * lam₁ ^ 2 *
            (min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi))) ^ 3)) *
        (max 1 (cutoffConst γ α₀ lam₁)⁻¹ ^ 3) *
        (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) * (1 / α₀)) / lam) *
      t₀ ^ (-α - 1) := by
  have hα₀₁ : α₀ ≤ α₁ := hα.1.trans hα.2
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα.1, hα.2.trans_lt hα₁⟩
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  let c₀ : ℝ := cutoffConst γ α₀ lam₁
  have hc₀_pos : 0 < c₀ := cutoffConst_pos hγ hlam₁
  have hc₀_cut : IsCutoffConst γ α lam₁ c₀ :=
    isCutoffConst_cutoffConst hγ hlam₁ hα₀ hα.1
  let sMin : ℝ := min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi))
  have hsMin : 0 < sMin := sin_min_pos hα₀ hα₁ hα₀₁
  have hsin : sMin ≤ Real.sin (α * Real.pi) := sin_mul_pi_ge_min hα₀ hα₁ hα
  let M : ℝ := max 1 c₀⁻¹
  have hM_one : 1 ≤ M := le_max_left _ _
  have hM_inv : c₀⁻¹ ≤ M := le_max_right _ _
  have hM_pow : c₀ ^ (-α) ≤ M := by
    by_cases hc₁ : 1 ≤ c₀
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hc₁ (by linarith [hα_Ioo.1])).trans hM_one
    · push Not at hc₁
      have h1 : c₀ ^ (-α) ≤ c₀ ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hc₀_pos hc₁.le (by linarith [hα_Ioo.2])
      rw [Real.rpow_neg_one] at h1
      exact h1.trans hM_inv
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀_ge_one
  have hlogt₀_nn : 0 ≤ Real.log t₀ := Real.log_nonneg ht₀_ge_one
  have hc₀t₀_pos : 0 < c₀ * t₀ := mul_pos hc₀_pos ht₀_pos
  have hc₀t₀_ge_one : 1 ≤ c₀ * t₀ := by
    calc (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc₀_pos.ne').symm
      _ ≤ c₀ * t₀ := mul_le_mul_of_nonneg_left ht₀_ge_cinv hc₀_pos.le
  let Jint : ℝ → ℝ := fun ξ ↦ Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
    (principalNumer γ α lam t₀ ξ /
      (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))
  let KJ1 : ℝ := (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * sMin ^ 3)) * M * (2 / c₀ ^ 2)
  let KJ2 : ℝ := (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam₁ ^ 2 * sMin ^ 3)) * (M ^ 3) *
    (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) * (1 / α₀)
  have hint_Jtail := hintJ.mono_set (Set.Ioi_subset_Ioi hc₀t₀_pos.le)
  let A1 : ℝ := (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam * sMin ^ 3)) * M * t₀ ^ (-α)
  let A2 : ℝ :=
    (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam ^ 3 * sMin ^ 3)) * (M ^ 3) * t₀ ^ (-3 * α)
  have hint_exp0 : IntegrableOn (fun ξ ↦ Real.exp (-ξ)) (Set.Ioi 0) := by
    simpa using Real.GammaIntegral_convergent zero_lt_one
  have hint_exp2 : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * ξ ^ (2 : ℝ)) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3)).congr_fun
      (fun ξ _ ↦ by norm_num) measurableSet_Ioi
  have hdom_int : IntegrableOn (fun ξ ↦ A1 * Real.exp (-ξ) + A2 * (Real.exp (-ξ) * ξ ^ (2 : ℝ)))
      (Set.Ioi (c₀ * t₀)) :=
    IntegrableOn.mono_set ((hint_exp0.const_mul A1).add (hint_exp2.const_mul A2))
      (Set.Ioi_subset_Ioi hc₀t₀_pos.le)
  have hpt : ∀ ξ ∈ Set.Ioi (c₀ * t₀),
      Jint ξ ≤ A1 * Real.exp (-ξ) + A2 * (Real.exp (-ξ) * ξ ^ (2 : ℝ)) := by
    intro ξ hξ
    have hξ_gt : c₀ * t₀ < ξ := Set.mem_Ioi.mp hξ
    have hξ_pos : 0 < ξ := hc₀t₀_pos.trans hξ_gt
    have hdens := rescaledDensity_le_of_gt hγ hα_Ioo hlam_pos ht₀_pos hc₀_cut hξ_gt
    have hF_abs := abs_principalNumer_le_of_gt hγ hα_Ioo hlam₁ hlam ht₀_ge_one hc₀_cut hξ_gt
    have hF_abs_le : |principalNumer γ α lam t₀ ξ| ≤
        2 * (γ + M) ^ 2 * (lam ^ 2 * ξ ^ (2 * α) + ξ ^ 2) := by
      have hM_eq : max 1 (c₀ ^ (-α)) ≤ M := max_le hM_one hM_pow
      exact hF_abs.trans (by gcongr)
    have hg_ge : lam * γ * ξ ^ α * sMin ≤ rescaledNum γ α lam ξ := by
      rw [rescaledNum_def]
      have : 0 ≤ lam * γ * ξ ^ α := by positivity
      gcongr
    have hD_ge : (lam * γ * ξ ^ α * sMin) ^ 2 ≤
        rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hg_ge 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    have hD_pos : 0 < (lam * γ * ξ ^ α * sMin) ^ 2 := by positivity
    have hdens' : rescaledDensity γ α lam t₀ ξ ≤
        1 / (Real.pi * γ * lam * sMin) * (1 / ξ ^ α) :=
      hdens.trans (mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (by gcongr)) (by positivity))
    have hdens_nn := rescaledDensity_nonneg hγ hα_Ioo hlam_pos ht₀_pos hξ_pos.le
    have hquot : |principalNumer γ α lam t₀ ξ| /
        (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2) ≤
        (2 * (γ + M) ^ 2 * (lam ^ 2 * ξ ^ (2 * α) + ξ ^ 2)) /
          (lam * γ * ξ ^ α * sMin) ^ 2 :=
      (div_le_div_of_nonneg_right hF_abs_le (hD_pos.trans_le hD_ge).le).trans
        (div_le_div_of_nonneg_left (by positivity) hD_pos hD_ge)
    have hξ_neg_α : ξ ^ (-α) ≤ M * t₀ ^ (-α) := by
      have h1 : (c₀ * t₀) ^ (-α) ≤ M * t₀ ^ (-α) := by
        rw [Real.mul_rpow hc₀_pos.le ht₀_pos.le]
        exact mul_le_mul_of_nonneg_right hM_pow (Real.rpow_nonneg ht₀_pos.le _)
      exact (Real.rpow_le_rpow_of_nonpos hc₀t₀_pos hξ_gt.le
        (neg_nonpos.mpr hα_Ioo.1.le)).trans h1
    have hξ_neg_3α : ξ ^ (-3 * α) ≤ M ^ 3 * t₀ ^ (-3 * α) := by
      have h1 : ξ ^ (-3 * α) = (ξ ^ (-α)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hξ_pos.le]; ring_nf
      have h2 : (M * t₀ ^ (-α)) ^ (3 : ℕ) = M ^ 3 * t₀ ^ (-3 * α) := by
        rw [mul_pow, ← Real.rpow_natCast (t₀ ^ (-α)), Nat.cast_ofNat, ← Real.rpow_mul ht₀_pos.le,
          show -α * 3 = -3 * α by ring]
      rw [h1, ← h2]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hξ_pos.le _) hξ_neg_α 3
    have hsplit_alg :
        (1 / (Real.pi * γ * lam * sMin) * (1 / ξ ^ α)) *
          ((2 * (γ + M) ^ 2 * (lam ^ 2 * ξ ^ (2 * α) + ξ ^ 2)) /
            (lam * γ * ξ ^ α * sMin) ^ 2) =
        (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam * sMin ^ 3)) * ξ ^ (-α) +
          (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam ^ 3 * sMin ^ 3)) *
            (ξ ^ (-3 * α) * ξ ^ (2 : ℝ)) := by
      have hξα_ne : ξ ^ α ≠ 0 := (Real.rpow_pos_of_pos hξ_pos α).ne'
      have hξ2α : ξ ^ (2 * α) = (ξ ^ α) ^ 2 := by
        rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hξ_pos.le]; ring_nf
      have hξnα : ξ ^ (-α) = (ξ ^ α)⁻¹ := Real.rpow_neg hξ_pos.le α
      have hξn3α : ξ ^ (-3 * α) = ((ξ ^ α) ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hξ_pos.le,
          ← Real.rpow_neg hξ_pos.le]; ring_nf
      have hξ2 : ξ ^ (2 : ℝ) = ξ ^ 2 := Real.rpow_two ξ
      rw [hξ2α, hξnα, hξn3α, hξ2]
      field_simp
    have hprod : rescaledDensity γ α lam t₀ ξ *
        (principalNumer γ α lam t₀ ξ /
          (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) ≤
        A1 + A2 * ξ ^ (2 : ℝ) := by
      have h1 : principalNumer γ α lam t₀ ξ /
          (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2) ≤
          |principalNumer γ α lam t₀ ξ| /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2) :=
        div_le_div_of_nonneg_right (le_abs_self _) (hD_pos.trans_le hD_ge).le
      calc rescaledDensity γ α lam t₀ ξ *
            (principalNumer γ α lam t₀ ξ /
              (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))
          ≤ rescaledDensity γ α lam t₀ ξ *
              (|principalNumer γ α lam t₀ ξ| /
                (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hdens_nn
        _ ≤ (1 / (Real.pi * γ * lam * sMin) * (1 / ξ ^ α)) *
              ((2 * (γ + M) ^ 2 * (lam ^ 2 * ξ ^ (2 * α) + ξ ^ 2)) /
                (lam * γ * ξ ^ α * sMin) ^ 2) :=
            mul_le_mul hdens' hquot (by positivity) (by positivity)
        _ = (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam * sMin ^ 3)) * ξ ^ (-α) +
              (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam ^ 3 * sMin ^ 3)) *
                (ξ ^ (-3 * α) * ξ ^ (2 : ℝ)) := hsplit_alg
        _ ≤ (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam * sMin ^ 3)) * (M * t₀ ^ (-α)) +
              (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam ^ 3 * sMin ^ 3)) *
                ((M ^ 3 * t₀ ^ (-3 * α)) * ξ ^ (2 : ℝ)) := by gcongr
        _ = A1 + A2 * ξ ^ (2 : ℝ) := by dsimp [A1, A2]; ring
    dsimp only [Jint]
    calc Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
          (principalNumer γ α lam t₀ ξ /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))
        = Real.exp (-ξ) * (rescaledDensity γ α lam t₀ ξ *
            (principalNumer γ α lam t₀ ξ /
              (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))) := by ring
      _ ≤ Real.exp (-ξ) * (A1 + A2 * ξ ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = A1 * Real.exp (-ξ) + A2 * (Real.exp (-ξ) * ξ ^ (2 : ℝ)) := by ring
  have hint_mono := setIntegral_mono_on hint_Jtail hdom_int measurableSet_Ioi hpt
  rw [integral_add ((hint_exp0.mono_set (Set.Ioi_subset_Ioi hc₀t₀_pos.le)).const_mul A1)
      ((hint_exp2.mono_set (Set.Ioi_subset_Ioi hc₀t₀_pos.le)).const_mul A2),
    integral_const_mul, integral_const_mul] at hint_mono
  have htail0 : (∫ ξ in Set.Ioi (c₀ * t₀), Real.exp (-ξ)) = Real.exp (-c₀ * t₀) := by
    have := integral_exp_neg_Ioi (c₀ * t₀)
    simpa [neg_mul] using this
  have htail2 : (∫ ξ in Set.Ioi (c₀ * t₀), Real.exp (-ξ) * ξ ^ (2 : ℝ)) ≤
      ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ) := by
    refine setIntegral_mono_set hint_exp2 ?_
      (Eventually.of_forall (Set.Ioi_subset_Ioi hc₀t₀_pos.le))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hξ).le _)
  have hterm1_bound : t₀ ^ (α - 1) * Real.log t₀ * (A1 * Real.exp (-c₀ * t₀)) ≤
      (KJ1 / lam) * t₀ ^ (-α - 1) := by
    have hα_le_one : α ≤ 1 := hα.2.trans hα₁.le
    have hexp := rpow_mul_exp_neg_mul_log_le ht₀_ge_one hα_le_one hc₀_pos
    have hp : t₀ ^ (α - 1) * t₀ ^ (-α) = t₀ ^ (-α - 1) * t₀ ^ α := by
      rw [← Real.rpow_add ht₀_pos, ← Real.rpow_add ht₀_pos,
        show α - 1 + -α = -α - 1 + α by ring]
    have hc_nn : 0 ≤ (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam * sMin ^ 3)) * M := by positivity
    calc t₀ ^ (α - 1) * Real.log t₀ * (A1 * Real.exp (-c₀ * t₀))
        = ((2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam * sMin ^ 3)) * M) *
            ((t₀ ^ (α - 1) * t₀ ^ (-α)) * Real.log t₀ * Real.exp (-c₀ * t₀)) := by
          dsimp [A1]; ring
      _ = ((2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam * sMin ^ 3)) * M) *
            (t₀ ^ (-α - 1) * (t₀ ^ α * Real.exp (-c₀ * t₀) * Real.log t₀)) := by
          rw [hp]; ring
      _ ≤ ((2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam * sMin ^ 3)) * M) *
            (t₀ ^ (-α - 1) * (2 / c₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht₀_pos.le _)) hc_nn
      _ = (KJ1 / lam) * t₀ ^ (-α - 1) := by dsimp [KJ1]; ring
  have hterm2_bound : t₀ ^ (α - 1) * Real.log t₀ *
      (A2 * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) ≤
      (KJ2 / lam) * t₀ ^ (-α - 1) := by
    have hlogb := rpow_neg_mul_log_le_inv ht₀_ge_one hα₀
    have hp : t₀ ^ (α - 1) * t₀ ^ (-3 * α) = t₀ ^ (-α - 1) * t₀ ^ (-α) := by
      calc t₀ ^ (α - 1) * t₀ ^ (-3 * α)
          = t₀ ^ (α - 1 + -3 * α) := (Real.rpow_add ht₀_pos _ _).symm
        _ = t₀ ^ (-α - 1 + -α) := by congr 1; ring
        _ = t₀ ^ (-α - 1) * t₀ ^ (-α) := Real.rpow_add ht₀_pos _ _
    have ht_neg2 : t₀ ^ (-α) ≤ t₀ ^ (-α₀) :=
      Real.rpow_le_rpow_of_exponent_le ht₀_ge_one (by linarith [hα.1])
    have hI2_nn : 0 ≤ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ) :=
      setIntegral_nonneg measurableSet_Ioi fun ξ hξ ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hξ).le _)
    have hlam_sq : lam₁ ^ 2 ≤ lam ^ 2 := sq_le_sq' (by linarith) hlam
    have hlam_inv : 1 / (Real.pi * γ ^ 3 * lam ^ 3 * sMin ^ 3) ≤
        1 / (Real.pi * γ ^ 3 * (lam * lam₁ ^ 2) * sMin ^ 3) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc Real.pi * γ ^ 3 * (lam * lam₁ ^ 2) * sMin ^ 3
          ≤ Real.pi * γ ^ 3 * (lam * lam ^ 2) * sMin ^ 3 := by gcongr
        _ = Real.pi * γ ^ 3 * lam ^ 3 * sMin ^ 3 := by ring
    calc t₀ ^ (α - 1) * Real.log t₀ *
          (A2 * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ))
        = (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam ^ 3 * sMin ^ 3)) * (M ^ 3) *
            (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) *
            ((t₀ ^ (α - 1) * t₀ ^ (-3 * α)) * Real.log t₀) := by dsimp [A2]; ring
      _ ≤ (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * (lam * lam₁ ^ 2) * sMin ^ 3)) * (M ^ 3) *
            (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) *
            (t₀ ^ (-α - 1) * (t₀ ^ (-α₀) * Real.log t₀)) := by
          rw [hp]
          have h1 : t₀ ^ (-α - 1) * t₀ ^ (-α) * Real.log t₀ ≤
              t₀ ^ (-α - 1) * (t₀ ^ (-α₀) * Real.log t₀) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ht_neg2 hlogt₀_nn)
              (Real.rpow_nonneg ht₀_pos.le (-α - 1))
          refine mul_le_mul ?_ h1
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht₀_pos.le _)
              (Real.rpow_nonneg ht₀_pos.le _))
              hlogt₀_nn)
            (by positivity)
          have hcoeff_le : 2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam ^ 3 * sMin ^ 3) ≤
              2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * (lam * lam₁ ^ 2) * sMin ^ 3) := by
            simpa [div_eq_mul_inv] using
              mul_le_mul_of_nonneg_left hlam_inv (by positivity : 0 ≤ 2 * (γ + M) ^ 2)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)) hI2_nn
      _ ≤ (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * (lam * lam₁ ^ 2) * sMin ^ 3)) * (M ^ 3) *
            (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) *
            (t₀ ^ (-α - 1) * (1 / α₀)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlogb (Real.rpow_nonneg ht₀_pos.le _)) (by positivity)
      _ = (KJ2 / lam) * t₀ ^ (-α - 1) := by dsimp [KJ2]; ring
  have hint_upper : (∫ ξ in Set.Ioi (c₀ * t₀), Jint ξ) ≤
      A1 * Real.exp (-c₀ * t₀) + A2 * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ) := by
    have hA2_nn : 0 ≤ A2 := by dsimp [A2]; positivity
    rw [htail0] at hint_mono
    exact hint_mono.trans (add_le_add_right (mul_le_mul_of_nonneg_left htail2 hA2_nn) _)
  calc t₀ ^ (α - 1) * Real.log t₀ * (∫ ξ in Set.Ioi (c₀ * t₀), Jint ξ)
      ≤ t₀ ^ (α - 1) * Real.log t₀ *
          (A1 * Real.exp (-c₀ * t₀) + A2 * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hint_upper
          (mul_nonneg (Real.rpow_nonneg ht₀_pos.le _) hlogt₀_nn)
    _ = t₀ ^ (α - 1) * Real.log t₀ * (A1 * Real.exp (-c₀ * t₀)) +
          t₀ ^ (α - 1) * Real.log t₀ *
            (A2 * ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) := by ring
    _ ≤ (KJ1 / lam) * t₀ ^ (-α - 1) + (KJ2 / lam) * t₀ ^ (-α - 1) :=
        add_le_add hterm1_bound hterm2_bound
    _ = ((KJ1 + KJ2) / lam) * t₀ ^ (-α - 1) := by ring

private lemma main_lemma_integral_bound {γ α₀ α₁ α lam₁ lam t₀ : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα : α ∈ Set.Icc α₀ α₁) (hlam₁ : 0 < lam₁)
    (hlam : lam₁ ≤ lam) (ht₀ : thresholdTime γ α₀ α₁ lam₁ ≤ t₀) :
    derivTerm1 γ α lam t₀ + derivTerm2 γ α lam t₀ + derivTerm3 γ α lam t₀ +
      derivTerm4 γ α lam t₀ + derivTerm5 γ α lam t₀ < 0 := by
  have hα₀₁ : α₀ ≤ α₁ := hα.1.trans hα.2
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα.1, hα.2.trans_lt hα₁⟩
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  let c₀ : ℝ := cutoffConst γ α₀ lam₁
  have hc₀_pos : 0 < c₀ := cutoffConst_pos hγ hlam₁
  have hc₀_cut : IsCutoffConst γ α lam₁ c₀ :=
    isCutoffConst_cutoffConst hγ hlam₁ hα₀ hα.1
  let sMin : ℝ := min (Real.sin (α₀ * Real.pi)) (Real.sin (α₁ * Real.pi))
  have hsMin : 0 < sMin := sin_min_pos hα₀ hα₁ hα₀₁
  have hsin : sMin ≤ Real.sin (α * Real.pi) := sin_mul_pi_ge_min hα₀ hα₁ hα
  let M : ℝ := max 1 c₀⁻¹
  have hM_one : 1 ≤ M := le_max_left _ _
  have hM_inv : c₀⁻¹ ≤ M := le_max_right _ _
  have hM_pow : c₀ ^ (-α) ≤ M := by
    by_cases hc₁ : 1 ≤ c₀
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hc₁ (by linarith [hα_Ioo.1])).trans hM_one
    · push Not at hc₁
      have h1 : c₀ ^ (-α) ≤ c₀ ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hc₀_pos hc₁.le (by linarith [hα_Ioo.2])
      rw [Real.rpow_neg_one] at h1
      exact h1.trans hM_inv
  rw [thresholdTime_def] at ht₀
  dsimp only at ht₀
  have ht₀_ge_one : 1 ≤ t₀ := (le_max_left _ _).trans ht₀
  have ht₀_ge_cinv : c₀⁻¹ ≤ t₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ht₀
  have ht₀_ge_cut : (gammaTailCut + 1) / c₀ ≤ t₀ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht₀
  have ht₀_gt_exp : Real.exp
      (((((4 * γ / Real.pi) + (48 * γ ^ 2 / Real.pi) + (32 * γ ^ 3 / Real.pi)) * (2 + Real.pi) *
          (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1))) +
        ((4 / (Real.pi * γ * sMin ^ 2)) * (2 + Real.pi) * M * gammaTailConst * c₀⁻¹) +
        ((2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * sMin ^ 3)) * M * (2 / c₀ ^ 2)) +
        ((2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam₁ ^ 2 * sMin ^ 3)) * (M ^ 3) *
          (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) * (1 / α₀)) + 1) /
        (((γ * sMin) / (25 * Real.pi)) *
          ∫ ξ in Set.Ioc (0 : ℝ) c₀, Real.exp (-ξ) * min 1 (ξ ^ α₁))) < t₀ := by
    have h1 := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht₀
    linarith
  clear ht₀
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀_ge_one
  have hlogt₀_nn : 0 ≤ Real.log t₀ := Real.log_nonneg ht₀_ge_one
  have hc₀t₀_pos : 0 < c₀ * t₀ := mul_pos hc₀_pos ht₀_pos
  have hc₀t₀_ge_one : 1 ≤ c₀ * t₀ := by
    calc (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc₀_pos.ne').symm
      _ ≤ c₀ * t₀ := mul_le_mul_of_nonneg_left ht₀_ge_cinv hc₀_pos.le
  have hint1 := integrableOn_exp_neg_mul_rescaledDensity hγ hα_Ioo hlam_pos ht₀_pos
  obtain ⟨hp1, hp2, hp3, hp4⟩ := integrableOn_derivPieces hγ hα_Ioo hlam_pos ht₀_pos
  let Jint : ℝ → ℝ := fun ξ ↦ Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
    (principalNumer γ α lam t₀ ξ /
      (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))
  have hJint_eq : Set.EqOn Jint
      (fun ξ ↦ Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ -
        Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
          ((2 * rescaledShift γ α lam t₀ ξ * (-ξ * t₀ ^ (α - 1) + lam * t₀ ^ α)) /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)))
      (Set.Ioi 0) := by
    intro ξ hξ
    have hd_ne : rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 ≠ 0 :=
      (rescaledDenom_pos hγ hα_Ioo hlam_pos hξ).ne'
    dsimp only [Jint]; rw [principalNumer_def]; field_simp [hd_ne]
  let C₀₀ : ℝ := ((γ * sMin) / (25 * Real.pi)) *
    ∫ ξ in Set.Ioc (0 : ℝ) c₀, Real.exp (-ξ) * min 1 (ξ ^ α₁)
  have hC₀₀_pos : 0 < C₀₀ := by
    dsimp only [C₀₀]
    refine mul_pos (by positivity) ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Set.Ioo 0 c₀ ⊆
          Function.support (fun ξ ↦ Real.exp (-ξ) * min 1 (ξ ^ α₁)) ∩ Set.Ioc 0 c₀ := by
        intro ξ hξ
        have h1 : 0 < Real.exp (-ξ) * min 1 (ξ ^ α₁) :=
          mul_pos (Real.exp_pos _) (lt_min zero_lt_one (Real.rpow_pos_of_pos hξ.1 _))
        exact ⟨Function.mem_support.mpr h1.ne', Set.Ioo_subset_Ioc_self hξ⟩
      exact (isOpen_Ioo.measure_pos volume
        ⟨c₀ / 2, half_pos hc₀_pos, half_lt_self hc₀_pos⟩).trans_le (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      exact mul_nonneg (Real.exp_pos _).le (le_min zero_le_one (Real.rpow_nonneg hξ.1.le _))
    · refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Ioi_self
      refine (Real.GammaIntegral_convergent zero_lt_one).mono'
        (((Real.measurable_exp.comp measurable_neg).mul
          (measurable_const.min (measurable_id.pow_const α₁))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have hξ_pos : 0 < ξ := Set.mem_Ioi.mp hξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-ξ)),
        abs_of_nonneg (le_min zero_le_one (Real.rpow_nonneg hξ_pos.le _))]
      simp only [sub_self, Real.rpow_zero, mul_one]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left _ _)
  have hlogt₀_pos : 0 < Real.log t₀ := by
    have hnum_pos : 0 < (((4 * γ / Real.pi) + (48 * γ ^ 2 / Real.pi) + (32 * γ ^ 3 / Real.pi)) *
        (2 + Real.pi) *
          (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1))) +
        ((4 / (Real.pi * γ * sMin ^ 2)) * (2 + Real.pi) * M * gammaTailConst * c₀⁻¹) +
        ((2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * sMin ^ 3)) * M * (2 / c₀ ^ 2)) +
        ((2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam₁ ^ 2 * sMin ^ 3)) * (M ^ 3) *
          (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) * (1 / α₀)) + 1 := by
      have h1 : 0 ≤ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1) :=
        setIntegral_nonneg measurableSet_Ioi fun ξ hξ ↦ mul_nonneg (Real.exp_pos _).le (by
          have := Real.rpow_nonneg (Set.mem_Ioi.mp hξ).le (α₀ - 1)
          have := Real.rpow_nonneg (Set.mem_Ioi.mp hξ).le (3 * α₁ + 1)
          positivity)
      have h2 : 0 ≤ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ) :=
        setIntegral_nonneg measurableSet_Ioi fun ξ hξ ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hξ).le _)
      have ht1 : 0 ≤ (((4 * γ / Real.pi) + (48 * γ ^ 2 / Real.pi) + (32 * γ ^ 3 / Real.pi)) *
          (2 + Real.pi)) *
          (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)) :=
        mul_nonneg (by positivity) h1
      have ht2 : 0 ≤ ((4 / (Real.pi * γ * sMin ^ 2)) * (2 + Real.pi) * M) *
          gammaTailConst * c₀⁻¹ :=
        mul_nonneg (mul_nonneg (by positivity) gammaTailConst_pos.le) (inv_nonneg.mpr hc₀_pos.le)
      have ht3 : 0 ≤ (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * sMin ^ 3)) * M * (2 / c₀ ^ 2) := by
        positivity
      have ht4 : 0 ≤ ((2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam₁ ^ 2 * sMin ^ 3)) * (M ^ 3)) *
          (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) * (1 / α₀) :=
        mul_nonneg (mul_nonneg (by positivity) h2) (by positivity)
      linarith
    have ht₀_gt_one : 1 < t₀ :=
      (Real.one_lt_exp_iff.mpr (div_pos hnum_pos hC₀₀_pos)).trans ht₀_gt_exp
    exact Real.log_pos ht₀_gt_one
  have hint_p2_unscaled : IntegrableOn
      (fun ξ ↦ Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
        ((2 * rescaledShift γ α lam t₀ ξ * (-ξ * t₀ ^ (α - 1) + lam * t₀ ^ α)) /
          (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hp2.const_mul (Real.log t₀)⁻¹)
      (fun ξ _ ↦ by rw [derivPiece2_def]; field_simp [hlogt₀_pos.ne']) measurableSet_Ioi
  have hintJ : IntegrableOn Jint (Set.Ioi 0) :=
    (hint1.sub hint_p2_unscaled).congr_fun hJint_eq.symm measurableSet_Ioi
  have hI13 : derivTerm1 γ α lam t₀ + derivTerm3 γ α lam t₀ =
      t₀ ^ (α - 1) * Real.log t₀ * ∫ ξ in Set.Ioi (0 : ℝ), Jint ξ := by
    rw [derivTerm1_def, derivTerm3_def, setIntegral_congr_fun measurableSet_Ioi hJint_eq,
      integral_sub hint1 hint_p2_unscaled]
    ring
  have hJ_split : (∫ ξ in Set.Ioi (0 : ℝ), Jint ξ) =
      (∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀), Jint ξ) +
      (∫ ξ in Set.Ioi (c₀ * t₀), Jint ξ) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintJ.mono_set Set.Ioc_subset_Ioi_self)
      (hintJ.mono_set (Set.Ioi_subset_Ioi hc₀t₀_pos.le)),
      Set.Ioc_union_Ioi_eq_Ioi hc₀t₀_pos.le]
  have hJ0_int_le : (∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀), Jint ξ) ≤
      -(C₀₀ / lam) * t₀ ^ (-2 * α) := by
    have hpt_le : ∀ ξ ∈ Set.Ioc (0 : ℝ) (c₀ * t₀),
        Jint ξ ≤ -((γ * sMin) / (25 * Real.pi * lam * t₀ ^ (2 * α))) *
          (Real.exp (-ξ) * ξ ^ α) := by
      intro ξ hξ
      have hF := principalNumer_le hγ hα_Ioo hlam₁ hlam ht₀_pos hc₀_cut hξ.1.le hξ.2
      have hD_le := rescaledDenom_le hγ hα_Ioo hlam₁ hlam ht₀_pos hc₀_cut hξ.1.le hξ.2
      have hD_pos : 0 < rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2 :=
        rescaledDenom_pos hγ hα_Ioo hlam_pos hξ.1
      have hdens := rescaledDensity_ge hγ hα_Ioo hlam₁ hlam ht₀_pos hc₀_cut hξ.1.le hξ.2
      have hdens_nn := rescaledDensity_nonneg hγ hα_Ioo hlam_pos ht₀_pos hξ.1.le
      have hquot : principalNumer γ α lam t₀ ξ /
          (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2) ≤ -(1 / 10) := by
        rw [div_le_iff₀ hD_pos]
        have hsq : (lam * t₀ ^ α) ^ 2 = lam ^ 2 * t₀ ^ (2 * α) := by
          rw [mul_pow, ← Real.rpow_natCast (t₀ ^ α), Nat.cast_ofNat, ← Real.rpow_mul ht₀_pos.le]
          congr 1; ring
        nlinarith [show 0 < lam ^ 2 * t₀ ^ (2 * α) by positivity]
      have hdens' : (4 * γ * sMin) / (10 * Real.pi) * (ξ ^ α / (lam * t₀ ^ (2 * α))) ≤
          rescaledDensity γ α lam t₀ ξ := by
        calc _ ≤ (4 * γ * Real.sin (α * Real.pi)) / (10 * Real.pi) *
                (ξ ^ α / (lam * t₀ ^ (2 * α))) :=
              mul_le_mul_of_nonneg_right (by gcongr)
                (div_nonneg (Real.rpow_nonneg hξ.1.le _)
                  (mul_nonneg hlam_pos.le (Real.rpow_nonneg ht₀_pos.le _)))
          _ ≤ rescaledDensity γ α lam t₀ ξ := hdens
      dsimp only [Jint]
      have h1 : rescaledDensity γ α lam t₀ ξ *
          (principalNumer γ α lam t₀ ξ /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2)) ≤
          rescaledDensity γ α lam t₀ ξ * (-(1 / 10)) :=
        mul_le_mul_of_nonneg_left hquot hdens_nn
      have h2 : rescaledDensity γ α lam t₀ ξ * (-(1 / 10)) ≤
          ((4 * γ * sMin) / (10 * Real.pi) * (ξ ^ α / (lam * t₀ ^ (2 * α)))) * (-(1 / 10)) := by
        nlinarith
      have h3 : Real.exp (-ξ) * (rescaledDensity γ α lam t₀ ξ *
          (principalNumer γ α lam t₀ ξ /
            (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))) ≤
          Real.exp (-ξ) * (((4 * γ * sMin) / (10 * Real.pi) *
            (ξ ^ α / (lam * t₀ ^ (2 * α)))) * (-(1 / 10))) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
      calc Real.exp (-ξ) * rescaledDensity γ α lam t₀ ξ *
            (principalNumer γ α lam t₀ ξ /
              (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))
          = Real.exp (-ξ) * (rescaledDensity γ α lam t₀ ξ *
              (principalNumer γ α lam t₀ ξ /
                (rescaledShift γ α lam t₀ ξ ^ 2 + rescaledNum γ α lam ξ ^ 2))) := by ring
        _ ≤ Real.exp (-ξ) * (((4 * γ * sMin) / (10 * Real.pi) *
              (ξ ^ α / (lam * t₀ ^ (2 * α)))) * (-(1 / 10))) := h3
        _ = -((γ * sMin) / (25 * Real.pi * lam * t₀ ^ (2 * α))) *
              (Real.exp (-ξ) * ξ ^ α) := by ring
    have hint_rhs : IntegrableOn
        (fun ξ ↦ -((γ * sMin) / (25 * Real.pi * lam * t₀ ^ (2 * α))) *
          (Real.exp (-ξ) * ξ ^ α)) (Set.Ioc 0 (c₀ * t₀)) := by
      refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Ioi_self
      have hi : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * ξ ^ α) (Set.Ioi 0) :=
        (Real.GammaIntegral_convergent (by linarith [hα_Ioo.1] : 0 < α + 1)).congr_fun
          (fun ξ _ ↦ by ring_nf) measurableSet_Ioi
      exact hi.const_mul (-((γ * sMin) / (25 * Real.pi * lam * t₀ ^ (2 * α))))
    have hmono1 : (∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀), Jint ξ) ≤
        ∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀),
          -((γ * sMin) / (25 * Real.pi * lam * t₀ ^ (2 * α))) * (Real.exp (-ξ) * ξ ^ α) :=
      setIntegral_mono_on (hintJ.mono_set Set.Ioc_subset_Ioi_self) hint_rhs measurableSet_Ioc hpt_le
    rw [integral_const_mul] at hmono1
    have hsub : Set.Ioc (0 : ℝ) c₀ ⊆ Set.Ioc (0 : ℝ) (c₀ * t₀) :=
      Set.Ioc_subset_Ioc_right (by nlinarith)
    have hmono2 : (∫ ξ in Set.Ioc (0 : ℝ) c₀, Real.exp (-ξ) * min 1 (ξ ^ α₁)) ≤
        ∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀), Real.exp (-ξ) * ξ ^ α := by
      have hint_a : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * ξ ^ α) (Set.Ioc 0 (c₀ * t₀)) :=
        ((Real.GammaIntegral_convergent (by linarith [hα_Ioo.1] : 0 < α + 1)).congr_fun
          (fun ξ _ ↦ by ring_nf) measurableSet_Ioi).mono_set Set.Ioc_subset_Ioi_self
      have hint_min : IntegrableOn (fun ξ ↦ Real.exp (-ξ) * min 1 (ξ ^ α₁)) (Set.Ioc 0 c₀) := by
        refine (Real.GammaIntegral_convergent zero_lt_one).mono_set Set.Ioc_subset_Ioi_self |>.mono'
          (((Real.measurable_exp.comp measurable_neg).mul
            (measurable_const.min (measurable_id.pow_const α₁))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-ξ)),
          abs_of_nonneg (le_min zero_le_one (Real.rpow_nonneg hξ.1.le _))]
        simp only [sub_self, Real.rpow_zero, mul_one]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left _ _)
      calc (∫ ξ in Set.Ioc (0 : ℝ) c₀, Real.exp (-ξ) * min 1 (ξ ^ α₁))
          ≤ ∫ ξ in Set.Ioc (0 : ℝ) c₀, Real.exp (-ξ) * ξ ^ α := by
            refine setIntegral_mono_on hint_min (hint_a.mono_set hsub) measurableSet_Ioc
              fun ξ hξ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            by_cases hξ1 : ξ ≤ 1
            · exact (min_le_right _ _).trans
                (Real.rpow_le_rpow_of_exponent_ge hξ.1 hξ1 hα.2)
            · push Not at hξ1
              exact (min_le_left _ _).trans (Real.one_le_rpow hξ1.le hα_Ioo.1.le)
        _ ≤ ∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀), Real.exp (-ξ) * ξ ^ α := by
            refine setIntegral_mono_set hint_a ?_ (Eventually.of_forall hsub)
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
            exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hξ.1.le _)
    have hcoeff_eq : ((γ * sMin) / (25 * Real.pi * lam * t₀ ^ (2 * α))) *
        (∫ ξ in Set.Ioc (0 : ℝ) c₀, Real.exp (-ξ) * min 1 (ξ ^ α₁)) =
        (C₀₀ / lam) * t₀ ^ (-2 * α) := by
      dsimp only [C₀₀]
      rw [show -2 * α = -(2 * α) by ring, Real.rpow_neg ht₀_pos.le]
      field_simp
    have hfac_nn : 0 ≤ (γ * sMin) / (25 * Real.pi * lam * t₀ ^ (2 * α)) := by positivity
    calc ∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀), Jint ξ
        ≤ -((γ * sMin) / (25 * Real.pi * lam * t₀ ^ (2 * α))) *
            ∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀), Real.exp (-ξ) * ξ ^ α := hmono1
      _ ≤ -((γ * sMin) / (25 * Real.pi * lam * t₀ ^ (2 * α))) *
            ∫ ξ in Set.Ioc (0 : ℝ) c₀, Real.exp (-ξ) * min 1 (ξ ^ α₁) := by
          rw [neg_mul, neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_left hmono2 hfac_nn)
      _ = -(C₀₀ / lam) * t₀ ^ (-2 * α) := by
          rw [neg_mul, hcoeff_eq, ← neg_mul]
  have hJ0_le : t₀ ^ (α - 1) * Real.log t₀ * (∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀), Jint ξ) ≤
      -(C₀₀ / lam) * t₀ ^ (-α - 1) * Real.log t₀ := by
    have h1 := mul_le_mul_of_nonneg_left hJ0_int_le
      (mul_nonneg (Real.rpow_nonneg ht₀_pos.le (α - 1)) hlogt₀_nn)
    have hp : t₀ ^ (α - 1) * t₀ ^ (-2 * α) = t₀ ^ (-α - 1) := by
      rw [← Real.rpow_add ht₀_pos]; ring_nf
    calc t₀ ^ (α - 1) * Real.log t₀ * (∫ ξ in Set.Ioc (0 : ℝ) (c₀ * t₀), Jint ξ)
        ≤ t₀ ^ (α - 1) * Real.log t₀ * (-(C₀₀ / lam) * t₀ ^ (-2 * α)) := h1
      _ = -(C₀₀ / lam) * (t₀ ^ (α - 1) * t₀ ^ (-2 * α)) * Real.log t₀ := by ring
      _ = -(C₀₀ / lam) * t₀ ^ (-α - 1) * Real.log t₀ := by rw [hp]
  let KJ1 : ℝ := (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * sMin ^ 3)) * M * (2 / c₀ ^ 2)
  let KJ2 : ℝ := (2 * (γ + M) ^ 2 / (Real.pi * γ ^ 3 * lam₁ ^ 2 * sMin ^ 3)) * (M ^ 3) *
    (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ (2 : ℝ)) * (1 / α₀)
  have hJinf_le : t₀ ^ (α - 1) * Real.log t₀ * (∫ ξ in Set.Ioi (c₀ * t₀), Jint ξ) ≤
      ((KJ1 + KJ2) / lam) * t₀ ^ (-α - 1) :=
    main_lemma_tail_bound hγ hα₀ hα₁ hα hlam₁ hlam ht₀_ge_one ht₀_ge_cinv hintJ
  let Mint : ℝ := ∫ ξ in Set.Ioi (0 : ℝ),
    Real.exp (-ξ) * (ξ ^ (α₀ - 1) + ξ ^ (3 * α₁ + 1) + 1)
  let Kshort : ℝ :=
    ((4 * γ / Real.pi) + (48 * γ ^ 2 / Real.pi) + (32 * γ ^ 3 / Real.pi)) * (2 + Real.pi) * Mint
  let Ktail : ℝ :=
    (4 / (Real.pi * γ * sMin ^ 2)) * (2 + Real.pi) * M * gammaTailConst * c₀⁻¹
  have hrem_bound : derivTerm2 γ α lam t₀ + derivTerm4 γ α lam t₀ + derivTerm5 γ α lam t₀ ≤
      ((Kshort + Ktail) / lam) * t₀ ^ (-α - 1) :=
    main_lemma_rem_bound hγ hα₀ hα₁ hα hlam₁ hlam ht₀_ge_one ht₀_ge_cinv ht₀_ge_cut hp1 hp3 hp4
  have hlog_gt : ((((4 * γ / Real.pi) + (48 * γ ^ 2 / Real.pi) + (32 * γ ^ 3 / Real.pi)) *
        (2 + Real.pi) * Mint) + Ktail + KJ1 + KJ2 + 1) / C₀₀ < Real.log t₀ := by
    rw [← Real.exp_lt_exp, Real.exp_log ht₀_pos]
    exact ht₀_gt_exp
  clear ht₀_gt_exp
  -- Final combination: `-C₀₀ * Real.log t₀ + (Kshort + Ktail + KJ1 + KJ2) < 0`
  have hfinal_neg :
      -(C₀₀ / lam) * t₀ ^ (-α - 1) * Real.log t₀ +
        ((KJ1 + KJ2) / lam) * t₀ ^ (-α - 1) +
        ((Kshort + Ktail) / lam) * t₀ ^ (-α - 1) < 0 := by
    have h1 : Kshort + Ktail + KJ1 + KJ2 < C₀₀ * Real.log t₀ := by
      have := (div_lt_iff₀ hC₀₀_pos).mp hlog_gt
      dsimp only [Kshort]; linarith
    have hfac : 0 < t₀ ^ (-α - 1) / lam := div_pos (Real.rpow_pos_of_pos ht₀_pos _) hlam_pos
    have heq : -(C₀₀ / lam) * t₀ ^ (-α - 1) * Real.log t₀ +
        ((KJ1 + KJ2) / lam) * t₀ ^ (-α - 1) +
        ((Kshort + Ktail) / lam) * t₀ ^ (-α - 1) =
        (t₀ ^ (-α - 1) / lam) * (Kshort + Ktail + KJ1 + KJ2 - C₀₀ * Real.log t₀) := by ring
    rw [heq]
    exact mul_neg_of_pos_of_neg hfac (sub_neg.mpr h1)
  have htotal : derivTerm1 γ α lam t₀ + derivTerm2 γ α lam t₀ + derivTerm3 γ α lam t₀ +
      derivTerm4 γ α lam t₀ + derivTerm5 γ α lam t₀ =
      (derivTerm1 γ α lam t₀ + derivTerm3 γ α lam t₀) +
        (derivTerm2 γ α lam t₀ + derivTerm4 γ α lam t₀ + derivTerm5 γ α lam t₀) := by ring
  rw [htotal, hI13, hJ_split, mul_add]
  linarith

/-- **Main Lemma, derivative sign:** for $\gamma > 0$, $0 < \alpha_0 \le
\alpha_1 < 1$, $\lambda_1 > 0$, $t_0 \ge T_0(\gamma, \alpha_0, \alpha_1, \lambda_1)$, $\lambda
\ge \lambda_1$, and $\alpha \in [\alpha_0, \alpha_1]$, the parameter derivative satisfies
$\partial_\alpha B_\alpha(\lambda, t_0) < 0$. -/
theorem deriv_propagator_alpha_neg {γ α₀ α₁ α lam₁ lam t₀ : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hα : α ∈ Set.Icc α₀ α₁) (hlam₁ : 0 < lam₁)
    (hlam : lam₁ ≤ lam) (ht₀ : thresholdTime γ α₀ α₁ lam₁ ≤ t₀) :
    deriv (fun β ↦ propagator γ β lam t₀) α < 0 := by
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨hα₀.trans_le hα.1, hα.2.trans_lt hα₁⟩
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ((one_le_thresholdTime γ α₀ α₁ lam₁).trans ht₀)
  rw [(hasDerivAt_propagator_alpha hγ hα_Ioo hlam_pos ht₀_pos).deriv]
  exact main_lemma_integral_bound hγ hα₀ hα₁ hα hlam₁ hlam ht₀

/-- **Main Lemma, strict monotonicity in $\alpha$:** for $\gamma > 0$,
$0 < \alpha_0 \le \alpha_1 < 1$, $\lambda_1 > 0$, $t_0 \ge T_0(\gamma, \alpha_0, \alpha_1,
\lambda_1)$, and $\lambda \ge \lambda_1$, the function $\alpha \mapsto B_\alpha(\lambda, t_0)$
is strictly decreasing on $[\alpha_0, \alpha_1]$. -/
theorem strictAntiOn_propagator_alpha {γ α₀ α₁ lam₁ lam t₀ : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α₀) (hα₁ : α₁ < 1) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam)
    (ht₀ : thresholdTime γ α₀ α₁ lam₁ ≤ t₀) :
    StrictAntiOn (fun α ↦ propagator γ α lam t₀) (Set.Icc α₀ α₁) := by
  have hlam_pos : 0 < lam := hlam₁.trans_le hlam
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ((one_le_thresholdTime γ α₀ α₁ lam₁).trans ht₀)
  refine strictAntiOn_of_deriv_neg (convex_Icc α₀ α₁)
    ((continuousOn_propagator_alpha hγ hlam_pos ht₀_pos).mono
      (Set.Icc_subset_Ioo hα₀ hα₁)) fun α hα ↦ ?_
  rw [interior_Icc] at hα
  exact deriv_propagator_alpha_neg hγ hα₀ hα₁ (Set.Ioo_subset_Icc_self hα) hlam₁ hlam ht₀

end Papers.arxiv_2303_10669
