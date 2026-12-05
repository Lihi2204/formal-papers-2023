module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.DifferentialInequalities

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Off-Diagonal Second-Derivative Estimate (Proposition 4.2)

Section 4 of Bildhauer & Fuchs (`arXiv:2301.01072v1`): combining the
integration-by-parts starting inequality (`starting_inequality`), the weighted Caccioppoli
inequality (`splitting_weighted_caccioppoli`), and fractional power domination
(`poly_weight_rpow_bound_real`) to absorb the diagonal second-derivative term and bound
$\int_V f_i(\partial_i u) \Gamma^{1+\gamma_i}(|\partial_i u|) \eta^{2k}\,dx$ solely by off-diagonal
second derivatives $j \ne i$.

## Main declarations

* `Papers.arxiv_2301_01072.off_diagonal_hessian_bound`: Proposition 4.2.
* `Papers.arxiv_2301_01072.off_diagonal_hessian_bound_additive_const_necessary`: necessity of
  the additive constant in Proposition 4.2 (`n = 1`, empty off-diagonal sum).

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 4 (Proposition `\label{proof prop 2}`, `(\ref{proof 7})`–`(\ref{proof 16})`):
    `off_diagonal_hessian_bound`, `off_diagonal_hessian_bound_additive_const_necessary`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

section Proposition42

private lemma continuous_piLp_apply_od {n : ℕ} (j : Fin n) :
    Continuous (fun Z : EuclideanSpace ℝ (Fin n) ↦ Z j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).continuous

private lemma abs_le_norm_piLp_od {n : ℕ} (Z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |Z j| ≤ ‖Z‖ := by
  have h : ‖Z j‖ ≤ ‖Z‖ := PiLp.norm_apply_le Z j
  rwa [Real.norm_eq_abs] at h

private lemma amgm_weighted_sq_bound {a d y g1 g2 h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    d * y * (g1 * g2) * h ≤ a * d ^ 2 * h * g1 ^ 2 + (a⁻¹ * y ^ 2 * g2 ^ 2) * h := by
  have hsq : 0 ≤ (Real.sqrt a * d * g1 - Real.sqrt a⁻¹ * y * g2) ^ 2 +
      (Real.sqrt a * d * g1) ^ 2 + (Real.sqrt a⁻¹ * y * g2) ^ 2 := by positivity
  have hcancel : Real.sqrt a * Real.sqrt a⁻¹ = 1 := by
    rw [← Real.sqrt_mul ha.le, mul_inv_cancel₀ ha.ne', Real.sqrt_one]
  have hexp : (Real.sqrt a * d * g1 - Real.sqrt a⁻¹ * y * g2) ^ 2 +
      (Real.sqrt a * d * g1) ^ 2 + (Real.sqrt a⁻¹ * y * g2) ^ 2 =
      2 * (a * d ^ 2 * g1 ^ 2 + a⁻¹ * y ^ 2 * g2 ^ 2 - d * y * (g1 * g2)) := by
    calc
      (Real.sqrt a * d * g1 - Real.sqrt a⁻¹ * y * g2) ^ 2 +
          (Real.sqrt a * d * g1) ^ 2 + (Real.sqrt a⁻¹ * y * g2) ^ 2
        = 2 * ((Real.sqrt a) ^ 2 * d ^ 2 * g1 ^ 2 + (Real.sqrt a⁻¹) ^ 2 * y ^ 2 * g2 ^ 2 -
            (Real.sqrt a * Real.sqrt a⁻¹) * (d * y * (g1 * g2))) := by ring
      _ = 2 * (a * d ^ 2 * g1 ^ 2 + a⁻¹ * y ^ 2 * g2 ^ 2 - d * y * (g1 * g2)) := by
            rw [Real.sq_sqrt ha.le, Real.sq_sqrt (inv_nonneg.mpr ha.le), hcancel]; ring
  have hbase : d * y * (g1 * g2) ≤ a * d ^ 2 * g1 ^ 2 + a⁻¹ * y ^ 2 * g2 ^ 2 := by linarith
  calc
    d * y * (g1 * g2) * h
      ≤ (a * d ^ 2 * g1 ^ 2 + a⁻¹ * y ^ 2 * g2 ^ 2) * h := mul_le_mul_of_nonneg_right hbase hh
    _ = a * d ^ 2 * h * g1 ^ 2 + (a⁻¹ * y ^ 2 * g2 ^ 2) * h := by ring

private lemma young_cutoff_step {ρ C M ε ψt φt h : ℝ} (hρ : 1 < ρ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hε : 0 < ε) (hψ : 0 ≤ ψt) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hφ : φt ≤ ψt ^ (1 / ρ) + (C + M)) :
    φt * h ≤ ε * (ψt * h) + (ε ^ (-(1 / (ρ - 1))) + (C + M)) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hh_rpow : h ≤ h ^ (1 / ρ) := by
    have h1 : (1 / ρ : ℝ) ≤ 1 := (div_le_one hρ_pos).mpr hρ.le
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hh0 hh1
      (div_nonneg zero_le_one hρ_pos.le) h1
  have hyoung := weighted_young_rpow hρ (mul_nonneg hψ hh0) zero_le_one hε
  calc
    φt * h ≤ (ψt ^ (1 / ρ) + (C + M)) * h := mul_le_mul_of_nonneg_right hφ hh0
    _ = ψt ^ (1 / ρ) * h + (C + M) * h := by ring
    _ ≤ ψt ^ (1 / ρ) * h ^ (1 / ρ) + (C + M) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hh_rpow (Real.rpow_nonneg hψ _))
          (mul_le_mul_of_nonneg_left hh1 (add_nonneg hC hM))
    _ = (ψt * h) ^ (1 / ρ) * 1 + (C + M) := by
        rw [← Real.mul_rpow hψ hh0, mul_one, mul_one]
    _ ≤ (ε * (ψt * h) + ε ^ (-(1 / (ρ - 1))) * (1 : ℝ) ^ (ρ / (ρ - 1))) + (C + M) :=
        add_le_add_left hyoung (C + M)
    _ = ε * (ψt * h) + (ε ^ (-(1 / (ρ - 1))) + (C + M)) := by
        rw [Real.one_rpow]; ring

private lemma integral_add_add_const {E : Type*} [MeasureSpace E] {Vs : Set E}
    (hV_fin : volume Vs < ⊤) {A B : E → ℝ} (hA : IntegrableOn A Vs volume)
    (hB : IntegrableOn B Vs volume) (c : ℝ) :
    (∫ x in Vs, (A x + B x + c)) = (∫ x in Vs, A x) + (∫ x in Vs, B x) + c * volume.real Vs := by
  have hc : IntegrableOn (fun _ : E ↦ c) Vs volume :=
    integrableOn_const (hs := hV_fin.ne) (hC := eNorm_ne_top)
  have h1 : (∫ x in Vs, ((A x + B x) + c)) = (∫ x in Vs, (A x + B x)) + ∫ _ in Vs, c :=
    integral_add (hA.add hB) hc
  have h2 : (∫ x in Vs, (A x + B x)) = (∫ x in Vs, A x) + ∫ x in Vs, B x :=
    integral_add hA hB
  rw [h1, h2, setIntegral_const, smul_eq_mul, mul_comm (volume.real Vs) c]

private lemma exists_three_rpow_bounds {fi : ℝ → ℝ} {del tht qP qN eps_i gamma_i : ℝ}
    (hfi : IsRegularGrowthComponent fi del tht qP qN)
    (heps_lo : tht < eps_i) (heps_hi : eps_i < 1 - del) :
    ∃ (ρ1 ρ2 ρ3 C1 C2 C3 M1' M2' M3' : ℝ),
      1 < ρ1 ∧ 1 < ρ2 ∧ 1 < ρ3 ∧
      0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧
      0 ≤ M1' ∧ 0 ≤ M2' ∧ 0 ≤ M3' ∧
      (∀ t : ℝ, (deriv (deriv fi) t)⁻¹ * fi t ^ 2 * gammaWeight |t| ^ (gamma_i - eps_i) ≤
        (fi t * gammaWeight |t| ^ (1 + gamma_i)) ^ (1 / ρ1) + (C1 + M1')) ∧
      (∀ t : ℝ, (deriv (deriv fi) t)⁻¹ * (deriv fi t) ^ 2 *
          gammaWeight |t| ^ (1 + gamma_i - eps_i) ≤
        (fi t * gammaWeight |t| ^ (1 + gamma_i)) ^ (1 / ρ2) + (C2 + M2')) ∧
      (∀ t : ℝ, deriv (deriv fi) t * gammaWeight |t| ^ (1 + (gamma_i + eps_i)) ≤
        (fi t * gammaWeight |t| ^ (1 + gamma_i)) ^ (1 / ρ3) + (C3 + M3')) := by
  have hfi_spec := (isRegularGrowthComponent_def fi del tht qP qN).mp hfi
  have hfi0 : ∀ t, 0 ≤ fi t := hfi_spec.1
  have hfic2 : ContDiff ℝ 2 fi := hfi_spec.2.1
  have hfipos : ∀ t, 0 < deriv (deriv fi) t := hfi_spec.2.2.1
  obtain ⟨s_p, hs_p, c_p, hc_p, T_p, hT_p, hpoly_i⟩ := hfi_spec.2.2.2.2.2.1
  obtain ⟨c1, hc1, c2, hc2, c3, hc3, T1, _, hstr_i⟩ :=
    hfi_spec.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Cf, hCf, hfi_gam⟩ :=
    exists_le_mul_gammaWeight_rpow_of_poly hfi0 hfic2.continuous hs_p hc_p hT_p hpoly_i
  let ψ : ℝ → ℝ := fun t ↦ fi t * gammaWeight |t| ^ (1 + gamma_i)
  have hψ0 : ∀ t, 0 ≤ ψ t := fun t ↦ mul_nonneg (hfi0 t) (gammaWeight_rpow_pos _ _).le
  let τ : ℝ := s_p / 2 + max (1 + gamma_i) 0
  have hτ : 0 < τ := add_pos_of_pos_of_nonneg (half_pos hs_p) (le_max_right _ _)
  have hψ_poly : ∀ t, ψ t ≤ Cf * gammaWeight |t| ^ τ := fun t ↦ by
    dsimp [ψ]
    calc
      fi t * gammaWeight |t| ^ (1 + gamma_i)
        ≤ (Cf * gammaWeight |t| ^ (s_p / 2)) * gammaWeight |t| ^ max (1 + gamma_i) 0 :=
            mul_le_mul (hfi_gam t) (gammaWeight_rpow_le_gammaWeight_rpow (le_max_left _ _) _)
              (gammaWeight_rpow_pos _ _).le
              (mul_nonneg hCf.le (gammaWeight_rpow_pos _ _).le)
      _ = Cf * gammaWeight |t| ^ τ := by
            rw [mul_assoc, ← Real.rpow_add (gammaWeight_pos |t|)]
  have hfic2_cont : Continuous (deriv (deriv fi)) :=
    (((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hfic2).2.2).continuous_deriv le_rfl
  have hdfi_cont : Continuous (deriv fi) :=
    ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hfic2).2.2.continuous
  let φ1 : ℝ → ℝ := fun t ↦
    (deriv (deriv fi) t)⁻¹ * fi t ^ 2 * gammaWeight |t| ^ (gamma_i - eps_i)
  have hφ1_0 : ∀ t, 0 ≤ φ1 t := fun t ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (hfipos t).le) (sq_nonneg _))
      (gammaWeight_rpow_pos _ _).le
  have hφ1_cont : Continuous φ1 :=
    ((hfic2_cont.inv₀ fun t ↦ (hfipos t).ne').mul (hfic2.continuous.pow 2)).mul
      (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
        fun t ↦ Or.inl (gammaWeight_pos |t|).ne')
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := -T1) (b := T1)).exists_bound_of_continuousOn
    hφ1_cont.continuousOn
  let M1' : ℝ := max M1 0
  have hφ1_bound : ∀ t, φ1 t ≤ c2 * gammaWeight |t| ^ (-(eps_i - tht)) * ψ t + M1' := fun t ↦ by
    by_cases ht : T1 ≤ |t|
    · obtain ⟨_, h_upper, _⟩ := hstr_i t ht
      have hdiv : (deriv (deriv fi) t)⁻¹ * fi t ≤ c2 * gammaWeight |t| ^ (1 + tht) := by
        rw [inv_mul_le_iff₀ (hfipos t)]; linarith
      have hmain : φ1 t ≤ c2 * gammaWeight |t| ^ (-(eps_i - tht)) * ψ t := by
        dsimp [φ1, ψ]
        calc
          (deriv (deriv fi) t)⁻¹ * fi t ^ 2 * gammaWeight |t| ^ (gamma_i - eps_i)
            = ((deriv (deriv fi) t)⁻¹ * fi t) * fi t * gammaWeight |t| ^ (gamma_i - eps_i) := by
                ring
          _ ≤ (c2 * gammaWeight |t| ^ (1 + tht)) * fi t * gammaWeight |t| ^ (gamma_i - eps_i) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (hfi0 t))
                (gammaWeight_rpow_pos _ _).le
          _ = c2 * fi t * (gammaWeight |t| ^ (1 + tht) * gammaWeight |t| ^ (gamma_i - eps_i)) := by
                ring
          _ = c2 * fi t * (gammaWeight |t| ^ (-(eps_i - tht)) *
                gammaWeight |t| ^ (1 + gamma_i)) := by
              rw [← Real.rpow_add (gammaWeight_pos |t|), ← Real.rpow_add (gammaWeight_pos |t|)]
              congr 2; ring
          _ = c2 * gammaWeight |t| ^ (-(eps_i - tht)) *
                (fi t * gammaWeight |t| ^ (1 + gamma_i)) := by
              ring
      exact hmain.trans (le_add_of_nonneg_right (le_max_right _ _))
    · push Not at ht
      have h1 : φ1 t ≤ M1' := by
        have := hM1 t (abs_le.mp ht.le)
        rw [Real.norm_of_nonneg (hφ1_0 t)] at this
        exact this.trans (le_max_left _ _)
      exact h1.trans (le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg hc2.le (gammaWeight_rpow_pos _ _).le) (hψ0 t)))
  let φ2 : ℝ → ℝ := fun t ↦
    (deriv (deriv fi) t)⁻¹ * (deriv fi t) ^ 2 * gammaWeight |t| ^ (1 + gamma_i - eps_i)
  have hφ2_0 : ∀ t, 0 ≤ φ2 t := fun t ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (hfipos t).le) (sq_nonneg _))
      (gammaWeight_rpow_pos _ _).le
  have hφ2_cont : Continuous φ2 :=
    ((hfic2_cont.inv₀ fun t ↦ (hfipos t).ne').mul (hdfi_cont.pow 2)).mul
      (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
        fun t ↦ Or.inl (gammaWeight_pos |t|).ne')
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -T1) (b := T1)).exists_bound_of_continuousOn
    hφ2_cont.continuousOn
  let M2' : ℝ := max M2 0
  have hφ2_bound : ∀ t, φ2 t ≤ c3 * gammaWeight |t| ^ (-(eps_i - tht)) * ψ t + M2' := fun t ↦ by
    by_cases ht : T1 ≤ |t|
    · obtain ⟨_, _, h_grad⟩ := hstr_i t ht
      have hdiv : (deriv (deriv fi) t)⁻¹ * (deriv fi t) ^ 2 ≤
          c3 * fi t * gammaWeight |t| ^ tht := by
        rw [inv_mul_le_iff₀ (hfipos t)]; linarith
      have hmain : φ2 t ≤ c3 * gammaWeight |t| ^ (-(eps_i - tht)) * ψ t := by
        dsimp [φ2, ψ]
        calc
          (deriv (deriv fi) t)⁻¹ * (deriv fi t) ^ 2 * gammaWeight |t| ^ (1 + gamma_i - eps_i)
            ≤ (c3 * fi t * gammaWeight |t| ^ tht) * gammaWeight |t| ^ (1 + gamma_i - eps_i) :=
              mul_le_mul_of_nonneg_right hdiv (gammaWeight_rpow_pos _ _).le
          _ = c3 * fi t * (gammaWeight |t| ^ tht * gammaWeight |t| ^ (1 + gamma_i - eps_i)) := by
                ring
          _ = c3 * fi t * (gammaWeight |t| ^ (-(eps_i - tht)) *
                gammaWeight |t| ^ (1 + gamma_i)) := by
              rw [← Real.rpow_add (gammaWeight_pos |t|), ← Real.rpow_add (gammaWeight_pos |t|)]
              congr 2; ring
          _ = c3 * gammaWeight |t| ^ (-(eps_i - tht)) *
                (fi t * gammaWeight |t| ^ (1 + gamma_i)) := by
              ring
      exact hmain.trans (le_add_of_nonneg_right (le_max_right _ _))
    · push Not at ht
      have h1 : φ2 t ≤ M2' := by
        have := hM2 t (abs_le.mp ht.le)
        rw [Real.norm_of_nonneg (hφ2_0 t)] at this
        exact this.trans (le_max_left _ _)
      exact h1.trans (le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg hc3.le (gammaWeight_rpow_pos _ _).le) (hψ0 t)))
  let φ3 : ℝ → ℝ := fun t ↦ deriv (deriv fi) t * gammaWeight |t| ^ (1 + (gamma_i + eps_i))
  have hφ3_0 : ∀ t, 0 ≤ φ3 t := fun t ↦
    mul_nonneg (hfipos t).le (gammaWeight_rpow_pos _ _).le
  have hφ3_cont : Continuous φ3 :=
    hfic2_cont.mul (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
      fun t ↦ Or.inl (gammaWeight_pos |t|).ne')
  obtain ⟨M3, hM3⟩ := (isCompact_Icc (a := -T1) (b := T1)).exists_bound_of_continuousOn
    hφ3_cont.continuousOn
  let M3' : ℝ := max M3 0
  have hφ3_bound : ∀ t,
      φ3 t ≤ c1⁻¹ * gammaWeight |t| ^ (-(1 - del - eps_i)) * ψ t + M3' := fun t ↦ by
    by_cases ht : T1 ≤ |t|
    · obtain ⟨h_lower, _, _⟩ := hstr_i t ht
      have hgam_pos : 0 < gammaWeight |t| ^ (1 - del) := gammaWeight_rpow_pos _ _
      have hfpp_le : deriv (deriv fi) t ≤ c1⁻¹ * fi t * gammaWeight |t| ^ (-(1 - del)) := by
        rw [Real.rpow_neg (gammaWeight_pos |t|).le,
          show c1⁻¹ * fi t * (gammaWeight |t| ^ (1 - del))⁻¹ =
            fi t / (c1 * gammaWeight |t| ^ (1 - del)) by field_simp [hc1.ne', hgam_pos.ne'],
          le_div_iff₀ (mul_pos hc1 hgam_pos)]
        linarith
      have hmain : φ3 t ≤ c1⁻¹ * gammaWeight |t| ^ (-(1 - del - eps_i)) * ψ t := by
        dsimp [φ3, ψ]
        calc
          deriv (deriv fi) t * gammaWeight |t| ^ (1 + (gamma_i + eps_i))
            ≤ (c1⁻¹ * fi t * gammaWeight |t| ^ (-(1 - del))) *
                gammaWeight |t| ^ (1 + (gamma_i + eps_i)) :=
              mul_le_mul_of_nonneg_right hfpp_le (gammaWeight_rpow_pos _ _).le
          _ = c1⁻¹ * fi t * (gammaWeight |t| ^ (-(1 - del)) *
                gammaWeight |t| ^ (1 + (gamma_i + eps_i))) := by ring
          _ = c1⁻¹ * fi t * (gammaWeight |t| ^ (-(1 - del - eps_i)) *
                gammaWeight |t| ^ (1 + gamma_i)) := by
              rw [← Real.rpow_add (gammaWeight_pos |t|), ← Real.rpow_add (gammaWeight_pos |t|)]
              congr 2; ring
          _ = c1⁻¹ * gammaWeight |t| ^ (-(1 - del - eps_i)) *
                (fi t * gammaWeight |t| ^ (1 + gamma_i)) := by ring
      exact hmain.trans (le_add_of_nonneg_right (le_max_right _ _))
    · push Not at ht
      have h1 : φ3 t ≤ M3' := by
        have := hM3 t (abs_le.mp ht.le)
        rw [Real.norm_of_nonneg (hφ3_0 t)] at this
        exact this.trans (le_max_left _ _)
      exact h1.trans (le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr hc1.le) (gammaWeight_rpow_pos _ _).le) (hψ0 t)))
  obtain ⟨ρ1, hρ1, C1_42, hC1_42, hlem1⟩ := poly_weight_rpow_bound_real
    hψ0 hCf hτ hψ_poly hc2 (sub_pos.mpr heps_lo)
    (fun t ↦ max_le (sub_le_iff_le_add.mpr (hφ1_bound t))
      (mul_nonneg (mul_nonneg hc2.le (gammaWeight_rpow_pos _ _).le) (hψ0 t)))
  obtain ⟨ρ2, hρ2, C2_42, hC2_42, hlem2⟩ := poly_weight_rpow_bound_real
    hψ0 hCf hτ hψ_poly hc3 (sub_pos.mpr heps_lo)
    (fun t ↦ max_le (sub_le_iff_le_add.mpr (hφ2_bound t))
      (mul_nonneg (mul_nonneg hc3.le (gammaWeight_rpow_pos _ _).le) (hψ0 t)))
  obtain ⟨ρ3, hρ3, C3_42, hC3_42, hlem3⟩ := poly_weight_rpow_bound_real
    hψ0 hCf hτ hψ_poly (inv_pos.mpr hc1) (by linarith)
    (fun t ↦ max_le (sub_le_iff_le_add.mpr (hφ3_bound t))
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr hc1.le) (gammaWeight_rpow_pos _ _).le) (hψ0 t)))
  refine ⟨ρ1, ρ2, ρ3, C1_42, C2_42, C3_42, M1', M2', M3',
    hρ1, hρ2, hρ3, hC1_42, hC2_42, hC3_42, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have := hlem1 t; have hsub := le_max_left (φ1 t - M1') 0; dsimp [φ1, ψ] at this hsub ⊢; linarith
  · have := hlem2 t; have hsub := le_max_left (φ2 t - M2') 0; dsimp [φ2, ψ] at this hsub ⊢; linarith
  · have := hlem3 t; have hsub := le_max_left (φ3 t - M3') 0; dsimp [φ3, ψ] at this hsub ⊢; linarith

private lemma integrableOn_prop42_terms {n : ℕ} {fi : ℝ → ℝ}
    (hfi0 : ∀ t, 0 ≤ fi t) (hfic2 : ContDiff ℝ 2 fi) (hfipos : ∀ t, 0 < deriv (deriv fi) t)
    {D V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)
    (hV_fin : volume (V : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {u : W1p volume D 1} {Mu : ℝ}
    (hgrad_u_bound : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient u x‖ ≤ Mu)
    (i : Fin n) (di : W1p volume V 2)
    (η : 𝓓(V, ℝ)) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (gamma_i eps_i : ℝ) (k : ℕ) :
    IntegrableOn (fun x ↦ fi (W1p.gradient u x i) *
        gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k))
      (V : Set (EuclideanSpace ℝ (Fin n))) volume ∧
    IntegrableOn (fun x ↦ deriv (deriv fi) (W1p.gradient u x i) * (W1p.gradient di x i) ^ 2 *
        (η x) ^ (2 * k) * gammaWeight |W1p.gradient u x i| ^ (gamma_i + eps_i))
      (V : Set (EuclideanSpace ℝ (Fin n))) volume ∧
    IntegrableOn (fun x ↦ |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ gamma_i *
        fi (W1p.gradient u x i) * (η x) ^ (2 * k))
      (V : Set (EuclideanSpace ℝ (Fin n))) volume ∧
    IntegrableOn (fun x ↦ |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
        gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + gamma_i) * (η x) ^ (2 * k))
      (V : Set (EuclideanSpace ℝ (Fin n))) volume ∧
    IntegrableOn (fun x ↦ deriv (deriv fi) (W1p.gradient u x i) *
        (η x) ^ (2 * k - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + (gamma_i + eps_i)))
      (V : Set (EuclideanSpace ℝ (Fin n))) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  have hV_sub_D : V ≤ D := subset_closure.trans hVD
  let β_i : ℝ := gamma_i + eps_i
  have hfic2_cont : Continuous (deriv (deriv fi)) :=
    (((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hfic2).2.2).continuous_deriv le_rfl
  have hdfi_cont : Continuous (deriv fi) :=
    ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hfic2).2.2.continuous
  let G_gam : ℝ → ℝ := fun p ↦ gammaWeight Mu ^ max p 0
  have hgam_le : ∀ p : ℝ, ∀ x, |W1p.gradient u x i| ≤ Mu →
      gammaWeight |W1p.gradient u x i| ^ p ≤ G_gam p := fun p x hux ↦ by
    have h1 := gammaWeight_rpow_le_gammaWeight_rpow (le_max_left p 0) |W1p.gradient u x i|
    have h2 : gammaWeight |W1p.gradient u x i| ≤ gammaWeight Mu := by
      rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
      have hsq : |W1p.gradient u x i| ^ 2 ≤ Mu ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hux 2
      rw [sq_abs] at hsq
      linarith
    exact h1.trans (Real.rpow_le_rpow (gammaWeight_pos _).le h2 (le_max_right p 0))
  obtain ⟨Mfi, hMfi⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
    hfic2.continuous.continuousOn
  obtain ⟨Mdfi, hMdfi⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
    hdfi_cont.continuousOn
  obtain ⟨Mfppi, hMfppi⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
    hfic2_cont.continuousOn
  let Mfi0 : ℝ := max Mfi 0
  let Mdfi0 : ℝ := max Mdfi 0
  let Mfppi0 : ℝ := max Mfppi 0
  have hgrad_i_aem : AEMeasurable (fun x ↦ W1p.gradient u x i) (volume.restrict Vs) :=
    (continuous_piLp_apply_od i).measurable.comp_aemeasurable
      ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
        (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable
  have hgam_aesm : ∀ p : ℝ, AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ p)
      (volume.restrict Vs) := fun p ↦
    (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
      fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable hgrad_i_aem
  have hdi_abs_aesm : AEStronglyMeasurable (fun x ↦ |W1p.gradient di x i|) (volume.restrict Vs) :=
    ((continuous_piLp_apply_od i).norm.measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable (W1p.gradient di)).aemeasurable).aestronglyMeasurable
  have hdi_int : IntegrableOn (fun x ↦ |W1p.gradient di x i|) Vs volume := by
    have : Fact (volume Vs < ⊤) := ⟨hV_fin⟩
    have hmem1 : MemLp (W1p.gradient di) 1 (volume.restrict Vs) :=
      (Lp.memLp (W1p.gradient di)).mono_exponent one_le_two
    refine hmem1.norm.integrable_norm_rpow one_ne_zero (by norm_num) |>.mono' hdi_abs_aesm ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
      ENNReal.toReal_one, Real.rpow_one]
    exact abs_le_norm_piLp_od (W1p.gradient di x) i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (integrableOn_const (C := Mfi0 * G_gam (1 + gamma_i))
      (hs := hV_fin.ne) (hC := eNorm_ne_top)).mono'
      (((hfic2.continuous.aestronglyMeasurable.comp_aemeasurable hgrad_i_aem).mul
        (hgam_aesm (1 + gamma_i))).mul
        (η.contDiff.pow (2 * k)).continuous.aestronglyMeasurable) ?_
    filter_upwards [hgrad_u_bound] with x hux
    have hi_abs : |W1p.gradient u x i| ≤ Mu := (abs_le_norm_piLp_od (W1p.gradient u x) i).trans hux
    have hfi_le : fi (W1p.gradient u x i) ≤ Mfi0 :=
      (Real.norm_of_nonneg (hfi0 _)).symm.trans_le
        ((hMfi _ (abs_le.mp hi_abs)).trans (le_max_left Mfi 0))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hfi0 _) (gammaWeight_rpow_pos _ _).le)
      (pow_nonneg (hη0 x) _))]
    calc
      fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) * (η x) ^ (2 * k)
        ≤ (Mfi0 * G_gam (1 + gamma_i)) * 1 :=
            mul_le_mul (mul_le_mul hfi_le (hgam_le (1 + gamma_i) x hi_abs)
              (gammaWeight_rpow_pos _ _).le (le_max_right _ _))
              (pow_le_one₀ (hη0 x) (hη1 x)) (pow_nonneg (hη0 x) _)
              (mul_nonneg (le_max_right Mfi 0) (gammaWeight_rpow_pos _ _).le)
      _ = Mfi0 * G_gam (1 + gamma_i) := mul_one _
  · have hdi_sq_aesm : AEStronglyMeasurable (fun x ↦ (W1p.gradient di x i) ^ 2)
        (volume.restrict Vs) :=
      (((continuous_piLp_apply_od i).pow 2).measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (W1p.gradient di)).aemeasurable).aestronglyMeasurable
    refine (((Lp.memLp (W1p.gradient di)).norm.integrable_sq).const_mul
      (Mfppi0 * G_gam β_i)).mono'
      ((((hfic2_cont.aestronglyMeasurable.comp_aemeasurable hgrad_i_aem).mul hdi_sq_aesm).mul
        (η.contDiff.pow (2 * k)).continuous.aestronglyMeasurable).mul (hgam_aesm β_i)) ?_
    filter_upwards [hgrad_u_bound] with x hux
    have hi_abs : |W1p.gradient u x i| ≤ Mu := (abs_le_norm_piLp_od (W1p.gradient u x) i).trans hux
    have hfppi_le : deriv (deriv fi) (W1p.gradient u x i) ≤ Mfppi0 :=
      (Real.norm_of_nonneg (hfipos _).le).symm.trans_le
        ((hMfppi _ (abs_le.mp hi_abs)).trans (le_max_left Mfppi 0))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hfipos _).le (sq_nonneg _))
      (pow_nonneg (hη0 x) _)) (gammaWeight_rpow_pos _ _).le)]
    have hdi_sq : (W1p.gradient di x i) ^ 2 ≤ ‖W1p.gradient di x‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_norm_piLp_od (W1p.gradient di x) i) 2
    calc
      deriv (deriv fi) (W1p.gradient u x i) * (W1p.gradient di x i) ^ 2 *
          (η x) ^ (2 * k) * gammaWeight |W1p.gradient u x i| ^ β_i
        ≤ Mfppi0 * ‖W1p.gradient di x‖ ^ 2 * 1 * G_gam β_i :=
            mul_le_mul (mul_le_mul (mul_le_mul hfppi_le hdi_sq (sq_nonneg _) (le_max_right _ _))
              (pow_le_one₀ (hη0 x) (hη1 x)) (pow_nonneg (hη0 x) _)
              (mul_nonneg (le_max_right Mfppi 0) (sq_nonneg _)))
              (hgam_le β_i x hi_abs) (gammaWeight_rpow_pos _ _).le
              (mul_nonneg (mul_nonneg (le_max_right Mfppi 0) (sq_nonneg _)) zero_le_one)
      _ = Mfppi0 * G_gam β_i * ‖W1p.gradient di x‖ ^ 2 := by ring
  · refine (hdi_int.const_mul (G_gam gamma_i * Mfi0)).mono'
      (((hdi_abs_aesm.mul (hgam_aesm gamma_i)).mul
        (hfic2.continuous.aestronglyMeasurable.comp_aemeasurable hgrad_i_aem)).mul
        (η.contDiff.pow (2 * k)).continuous.aestronglyMeasurable) ?_
    filter_upwards [hgrad_u_bound] with x hux
    have hi_abs : |W1p.gradient u x i| ≤ Mu := (abs_le_norm_piLp_od (W1p.gradient u x) i).trans hux
    have hfi_le : fi (W1p.gradient u x i) ≤ Mfi0 :=
      (Real.norm_of_nonneg (hfi0 _)).symm.trans_le
        ((hMfi _ (abs_le.mp hi_abs)).trans (le_max_left Mfi 0))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
      (gammaWeight_rpow_pos _ _).le) (hfi0 _)) (pow_nonneg (hη0 x) _))]
    calc
      |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ gamma_i *
          fi (W1p.gradient u x i) * (η x) ^ (2 * k)
        ≤ |W1p.gradient di x i| * G_gam gamma_i * Mfi0 * 1 :=
            mul_le_mul (mul_le_mul
              (mul_le_mul_of_nonneg_left (hgam_le gamma_i x hi_abs) (abs_nonneg _))
              hfi_le (hfi0 _) (mul_nonneg (abs_nonneg _) (gammaWeight_rpow_pos _ _).le))
              (pow_le_one₀ (hη0 x) (hη1 x)) (pow_nonneg (hη0 x) _)
              (mul_nonneg (mul_nonneg (abs_nonneg _) (gammaWeight_rpow_pos _ _).le)
                (le_max_right Mfi 0))
      _ = G_gam gamma_i * Mfi0 * |W1p.gradient di x i| := by ring
  · refine (hdi_int.const_mul (Mdfi0 * G_gam ((1 : ℝ) / 2 + gamma_i))).mono'
      (((hdi_abs_aesm.mul (hdfi_cont.norm.aestronglyMeasurable.comp_aemeasurable hgrad_i_aem)).mul
        (hgam_aesm ((1 : ℝ) / 2 + gamma_i))).mul
        (η.contDiff.pow (2 * k)).continuous.aestronglyMeasurable) ?_
    filter_upwards [hgrad_u_bound] with x hux
    have hi_abs : |W1p.gradient u x i| ≤ Mu := (abs_le_norm_piLp_od (W1p.gradient u x) i).trans hux
    have hdfi_le : |deriv fi (W1p.gradient u x i)| ≤ Mdfi0 :=
      (Real.norm_eq_abs _).symm.trans_le ((hMdfi _ (abs_le.mp hi_abs)).trans (le_max_left Mdfi 0))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _))]
    calc
      |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
          gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + gamma_i) * (η x) ^ (2 * k)
        ≤ |W1p.gradient di x i| * Mdfi0 * G_gam ((1 : ℝ) / 2 + gamma_i) * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hdfi_le (abs_nonneg _))
              (hgam_le _ x hi_abs) (gammaWeight_rpow_pos _ _).le
              (mul_nonneg (abs_nonneg _) (le_max_right Mdfi 0)))
              (pow_le_one₀ (hη0 x) (hη1 x)) (pow_nonneg (hη0 x) _)
              (mul_nonneg (mul_nonneg (abs_nonneg _) (le_max_right Mdfi 0))
                (gammaWeight_rpow_pos _ _).le)
      _ = Mdfi0 * G_gam ((1 : ℝ) / 2 + gamma_i) * |W1p.gradient di x i| := by ring
  · refine (integrableOn_const (C := Mfppi0 * G_gam (1 + β_i))
      (hs := hV_fin.ne) (hC := eNorm_ne_top)).mono'
      (((hfic2_cont.aestronglyMeasurable.comp_aemeasurable hgrad_i_aem).mul
        (η.contDiff.pow (2 * k - 2)).continuous.aestronglyMeasurable).mul
        (hgam_aesm (1 + β_i))) ?_
    filter_upwards [hgrad_u_bound] with x hux
    have hi_abs : |W1p.gradient u x i| ≤ Mu := (abs_le_norm_piLp_od (W1p.gradient u x) i).trans hux
    have hfppi_le : deriv (deriv fi) (W1p.gradient u x i) ≤ Mfppi0 :=
      (Real.norm_of_nonneg (hfipos _).le).symm.trans_le
        ((hMfppi _ (abs_le.mp hi_abs)).trans (le_max_left Mfppi 0))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hfipos _).le (pow_nonneg (hη0 x) _))
      (gammaWeight_rpow_pos _ _).le)]
    calc
      deriv (deriv fi) (W1p.gradient u x i) *
          (η x) ^ (2 * k - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β_i)
        ≤ Mfppi0 * 1 * G_gam (1 + β_i) :=
            mul_le_mul (mul_le_mul hfppi_le
              (pow_le_one₀ (hη0 x) (hη1 x)) (pow_nonneg (hη0 x) _) (le_max_right _ _))
              (hgam_le (1 + β_i) x hi_abs) (gammaWeight_rpow_pos _ _).le
              (mul_nonneg (le_max_right Mfppi 0) zero_le_one)
      _ = Mfppi0 * G_gam (1 + β_i) := by ring

/-- **Proposition 4.2: Off-diagonal second-derivative estimate.**
Under Assumption 2.1 (`IsRegularGrowthComponent`) for each component $f_j$, let
$\overline{V} \subseteq D$ have finite measure, let $\eta \in C_c^\infty(V)$ satisfy
$0 \le \eta \le 1$ and $\|\nabla \eta\| \le c_\eta / r$, fix $i \in \{1, \dots, n\}$,
$\varepsilon_i \in (\theta_i, 1 - \delta_i)$ with $\beta_i := \gamma_i + \varepsilon_i > -1/2$,
and $M_0 \ge 0$. Then there exist $k_0 \in \mathbb{N}$ and, for every $k \ge k_0$, a uniform
constant $C > 0$ such that for every regular local minimizer $u$ on $D$ with
$\|u\|_{L^\infty(D)} \le M_0$,
$$\int_V f_i(\partial_i u) \Gamma^{1+\gamma_i}(|\partial_i u|) \eta^{2k}\,dx \le
C \Bigg[1 + \sum_{j \ne i} \int_V f_j''(\partial_j u) \Gamma^{1+\beta_i}(|\partial_i u|)
\eta^{2k-2}\,dx\Bigg].$$
(The additive `1` covers both the $n = 1$ empty-sum case and the lower-order constants from
Lemma 4.2.) -/
theorem off_diagonal_hessian_bound {n : ℕ}
    {f : Fin n → ℝ → ℝ} {delta theta qPos qNeg : Fin n → ℝ}
    (hf : ∀ j : Fin n, IsRegularGrowthComponent (f j) (delta j) (theta j) (qPos j) (qNeg j))
    {D V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)
    (hV_fin : volume (V : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (i : Fin n)
    (η : 𝓓(V, ℝ)) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    {cη r : ℝ} (hcη : 0 ≤ cη) (hr : 0 < r)
    (hgradη : ∀ x, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ cη / r)
    {eps_i gamma_i : ℝ} (heps_lo : theta i < eps_i) (heps_hi : eps_i < 1 - delta i)
    (hbeta : -(1 / 2 : ℝ) < gamma_i + eps_i)
    {M0 : ℝ} (hM0 : 0 ≤ M0) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∃ C > (0 : ℝ),
      ∀ {u : W1p volume D 1} (_hreg : IsRegularSobolevFun D u)
        (_hmin : IsLocalMinimizer f D u)
        (_hu_linf : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
          |W1p.value u x| ≤ M0)
        {u22 : Wkp volume V 2 2}
        (_hu22 : Wkp.value 2 u22 =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
          W1p.value u)
        {di : W1p volume V 2}
        (_hdi : HasWeakLineDerivOn volume V (Wkp.value 2 u22) (W1p.value di)
          (EuclideanSpace.single i 1)),
        (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
          f i (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + gamma_i) *
            (η x) ^ (2 * k)) ≤
          C * (1 + ∑ j ∈ Finset.univ.erase i,
            ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
              deriv (deriv (f j)) (W1p.gradient u x j) *
                gammaWeight |W1p.gradient u x i| ^ (1 + (gamma_i + eps_i)) *
                (η x) ^ (2 * k - 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  let β_i : ℝ := gamma_i + eps_i
  have hfi_spec := (isRegularGrowthComponent_def (f i) (delta i) (theta i) (qPos i) (qNeg i)).mp
    (hf i)
  have hfi0 : ∀ t, 0 ≤ f i t := hfi_spec.1
  have hfic2 : ContDiff ℝ 2 (f i) := hfi_spec.2.1
  have hfipos : ∀ t, 0 < deriv (deriv (f i)) t := hfi_spec.2.2.1
  obtain ⟨s_p, hs_p, c_p, hc_p, T_p, hT_p, hpoly_i⟩ := hfi_spec.2.2.2.2.2.1
  let ψ : ℝ → ℝ := fun t ↦ f i t * gammaWeight |t| ^ (1 + gamma_i)
  have hψ0 : ∀ t, 0 ≤ ψ t := fun t ↦ mul_nonneg (hfi0 t) (gammaWeight_rpow_pos _ _).le
  obtain ⟨ρ1, ρ2, ρ3, C1_42, C2_42, C3_42, M1', M2', M3',
    hρ1, hρ2, hρ3, hC1_42, hC2_42, hC3_42, hM1', hM2', hM3', hlem1, hlem2, hlem3⟩ :=
    exists_three_rpow_bounds (hf i) heps_lo heps_hi
  have hpoly_nat : ∃ s > 0, ∃ c > 0, ∃ T ≥ (1 : ℝ), ∀ t : ℝ, T ≤ |t| → f i t ≤ c * |t| ^ s := by
    refine ⟨Nat.ceil s_p, Nat.ceil_pos.mpr hs_p, c_p, hc_p,
      max T_p 1, le_max_right _ _, fun t ht ↦ ?_⟩
    have h1 : |t| ^ s_p ≤ |t| ^ (Nat.ceil s_p : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ((le_max_right T_p 1).trans ht) (Nat.le_ceil s_p)
    exact (hpoly_i t ((le_max_left T_p 1).trans ht)).trans
      (mul_le_mul_of_nonneg_left h1 hc_p.le)
  obtain ⟨k1, hk1⟩ := starting_inequality hfi0 hfic2
    hpoly_nat hVD hV_fin i η hη0 hη1 hcη hr hgradη gamma_i hM0
  let ρ3s : ℝ := ρ3 / (ρ3 - 1)
  have hρ3_pos : 0 < ρ3 := zero_lt_one.trans hρ3
  have hρ3m1 : 0 < ρ3 - 1 := sub_pos.mpr hρ3
  have hρ3s_pos : 0 < ρ3s := div_pos hρ3_pos hρ3m1
  let k0 : ℕ := max (max k1 1) (Nat.ceil ρ3s + 1)
  refine ⟨k0, fun k hk ↦ ?_⟩
  have hk_ge_k1 : k1 ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk_ge1 : 1 ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk_gt_ceil3 : Nat.ceil ρ3s < k :=
    Nat.lt_of_succ_le ((le_max_right _ _).trans hk)
  have hρ3s_le_km1 : ρ3s ≤ (k : ℝ) - 1 := by
    have hceil_le : (Nat.ceil ρ3s : ℝ) ≤ (k : ℝ) - 1 := by
      have : Nat.ceil ρ3s ≤ k - 1 := Nat.le_sub_one_of_lt hk_gt_ceil3
      have := Nat.cast_le (α := ℝ).mpr this
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    exact (Nat.le_ceil ρ3s).trans hceil_le
  obtain ⟨C_start, hC_start, hstart_all⟩ := hk1 k hk_ge_k1
  let C_cacc : ℝ := 4 * (k : ℝ) ^ 2 * (cη / r) ^ 2 / (min 1 (1 + 2 * β_i)) ^ 2
  have hC_cacc_nn : 0 ≤ C_cacc := by positivity
  let ε_abs1 : ℝ := 1 / (4 * C_start)
  have hε_abs1_pos : 0 < ε_abs1 := by positivity
  let C_I1_const : ℝ := (ε_abs1 ^ (-(1 / (ρ1 - 1))) + (C1_42 + M1')) * volume.real Vs
  let C_I2_const : ℝ := (ε_abs1 ^ (-(1 / (ρ2 - 1))) + (C2_42 + M2')) * volume.real Vs
  let ε_abs3 : ℝ := 1 / (4 * (2 * C_start * C_cacc + 1))
  have hε_abs3_pos : 0 < ε_abs3 := by positivity
  let C_diag_const : ℝ := (ε_abs3 ^ (-(1 / (ρ3 - 1))) + (C3_42 + M3')) * volume.real Vs
  have hcoeff3 : 2 * C_start * C_cacc * ε_abs3 ≤ 1 / 4 := by
    dsimp [ε_abs3]
    have hpos : 0 < 4 * (2 * C_start * C_cacc + 1) := by positivity
    rw [show 2 * C_start * C_cacc * (1 / (4 * (2 * C_start * C_cacc + 1))) =
        (2 * C_start * C_cacc) / (4 * (2 * C_start * C_cacc + 1)) by ring,
      div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
    have hnn : 0 ≤ 2 * C_start * C_cacc := by positivity
    linarith
  let K_tot : ℝ := C_start * (1 + C_I1_const + C_I2_const) + 2 * C_start * C_cacc * C_diag_const
  let C : ℝ := max (4 * max K_tot (2 * C_start * C_cacc)) 1
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hC_k : 4 * K_tot ≤ C :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans (le_max_left _ _)
  have hC_s : 4 * (2 * C_start * C_cacc) ≤ C :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (le_max_left _ _)
  refine ⟨C, hC_pos, fun {u} hreg hmin hu_linf {u22} hu22 {di} hdi ↦ ?_⟩
  obtain ⟨Mu, _, hgrad_u_bound⟩ := hreg.exists_grad_bound_of_closure_subset hVD
  have hstart := hstart_all hreg hu_linf hu22 hdi
  have hcacc := splitting_weighted_caccioppoli (fun j ↦ (hf j).contDiff)
    (fun j t ↦ ((hf j).secondDeriv_pos t).le)
    hreg hmin hVD hV_fin hu22 i hdi η hη0 hη1 hcη hr hgradη hk_ge1 hbeta
  have hsum_split : (∑ j : Fin n, ∫ x in Vs,
        deriv (deriv (f j)) (W1p.gradient u x j) *
          (η x) ^ (2 * k - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β_i)) =
      (∫ x in Vs, deriv (deriv (f i)) (W1p.gradient u x i) *
        (η x) ^ (2 * k - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β_i)) +
      ∑ j ∈ Finset.univ.erase i, ∫ x in Vs,
        deriv (deriv (f j)) (W1p.gradient u x j) *
          (η x) ^ (2 * k - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β_i) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  obtain ⟨hint_L, hint_H, hint_I1, hint_I2, hint_diag_rhs⟩ :=
    integrableOn_prop42_terms hfi0 hfic2 hfipos hVD hV_fin hgrad_u_bound i di η hη0 hη1
      gamma_i eps_i k
  -- Step A: Estimate `I_{1,i}` (`\ref{proof 9}`–`\ref{proof 10}`).
  have hI1_bound : (∫ x in Vs, |W1p.gradient di x i| *
        gammaWeight |W1p.gradient u x i| ^ gamma_i * f i (W1p.gradient u x i) * (η x) ^ (2 * k)) ≤
      (∫ x in Vs, deriv (deriv (f i)) (W1p.gradient u x i) * (W1p.gradient di x i) ^ 2 *
        (η x) ^ (2 * k) * gammaWeight |W1p.gradient u x i| ^ β_i) +
      ε_abs1 * (∫ x in Vs, ψ (W1p.gradient u x i) * (η x) ^ (2 * k)) + C_I1_const := by
    let rhs1 : E → ℝ := fun x ↦
      deriv (deriv (f i)) (W1p.gradient u x i) * (W1p.gradient di x i) ^ 2 *
        (η x) ^ (2 * k) * gammaWeight |W1p.gradient u x i| ^ β_i +
      ε_abs1 * (ψ (W1p.gradient u x i) * (η x) ^ (2 * k)) +
      (ε_abs1 ^ (-(1 / (ρ1 - 1))) + (C1_42 + M1'))
    have hpt1 : ∀ x, |W1p.gradient di x i| *
        gammaWeight |W1p.gradient u x i| ^ gamma_i * f i (W1p.gradient u x i) * (η x) ^ (2 * k) ≤
        rhs1 x := fun x ↦ by
      set t : ℝ := W1p.gradient u x i
      set d : ℝ := |W1p.gradient di x i|
      set h : ℝ := (η x) ^ (2 * k)
      have hh_nn : 0 ≤ h := pow_nonneg (hη0 x) _
      have hh_le1 : h ≤ 1 := pow_le_one₀ (hη0 x) (hη1 x)
      have hg1_sq : (gammaWeight |t| ^ (β_i / 2)) ^ 2 = gammaWeight |t| ^ β_i := by
        rw [← Real.rpow_natCast (gammaWeight |t| ^ (β_i / 2)) 2,
          ← Real.rpow_mul (gammaWeight_pos |t|).le]
        have : β_i / 2 * (2 : ℕ) = β_i := by push_cast; ring
        rw [this]
      have hg2_sq : (gammaWeight |t| ^ ((gamma_i - eps_i) / 2)) ^ 2 =
          gammaWeight |t| ^ (gamma_i - eps_i) := by
        rw [← Real.rpow_natCast (gammaWeight |t| ^ ((gamma_i - eps_i) / 2)) 2,
          ← Real.rpow_mul (gammaWeight_pos |t|).le]
        have : (gamma_i - eps_i) / 2 * (2 : ℕ) = gamma_i - eps_i := by push_cast; ring
        rw [this]
      have hamgm1 := amgm_weighted_sq_bound (d := d) (y := f i t)
        (g1 := gammaWeight |t| ^ (β_i / 2)) (g2 := gammaWeight |t| ^ ((gamma_i - eps_i) / 2))
        (hfipos t) hh_nn
      have hgam_split : gammaWeight |t| ^ (β_i / 2) * gammaWeight |t| ^ ((gamma_i - eps_i) / 2) =
          gammaWeight |t| ^ gamma_i := by
        rw [← Real.rpow_add (gammaWeight_pos |t|)]
        dsimp [β_i]; congr 1; ring
      rw [hgam_split, hg1_sq, hg2_sq] at hamgm1
      have hφ1h_le := young_cutoff_step hρ1 hC1_42.le hM1' hε_abs1_pos
        (hψ0 t) hh_nn hh_le1 (hlem1 t)
      dsimp [rhs1, d, h]
      have hd_sq : |W1p.gradient di x i| ^ 2 = (W1p.gradient di x i) ^ 2 := sq_abs _
      rw [hd_sq] at hamgm1
      linarith [hamgm1, hφ1h_le]
    have hint_rhs1 : IntegrableOn rhs1 Vs volume :=
      (hint_H.add (hint_L.const_mul ε_abs1)).add
        (integrableOn_const (C := ε_abs1 ^ (-(1 / (ρ1 - 1))) + (C1_42 + M1'))
          (hs := hV_fin.ne) (hC := eNorm_ne_top))
    have h1_int := integral_mono hint_I1 hint_rhs1 hpt1
    have h1_eq := integral_add_add_const hV_fin hint_H (hint_L.const_mul ε_abs1)
      (ε_abs1 ^ (-(1 / (ρ1 - 1))) + (C1_42 + M1'))
    rw [integral_const_mul] at h1_eq
    exact h1_int.trans_eq h1_eq
  -- Step B: Estimate `I_{2,i}` (`\ref{proof 12}`–`\ref{proof 13}`).
  have hI2_bound : (∫ x in Vs, |W1p.gradient di x i| * |deriv (f i) (W1p.gradient u x i)| *
        gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + gamma_i) * (η x) ^ (2 * k)) ≤
      (∫ x in Vs, deriv (deriv (f i)) (W1p.gradient u x i) * (W1p.gradient di x i) ^ 2 *
        (η x) ^ (2 * k) * gammaWeight |W1p.gradient u x i| ^ β_i) +
      ε_abs1 * (∫ x in Vs, ψ (W1p.gradient u x i) * (η x) ^ (2 * k)) + C_I2_const := by
    let rhs2 : E → ℝ := fun x ↦
      deriv (deriv (f i)) (W1p.gradient u x i) * (W1p.gradient di x i) ^ 2 *
        (η x) ^ (2 * k) * gammaWeight |W1p.gradient u x i| ^ β_i +
      ε_abs1 * (ψ (W1p.gradient u x i) * (η x) ^ (2 * k)) +
      (ε_abs1 ^ (-(1 / (ρ2 - 1))) + (C2_42 + M2'))
    have hpt2 : ∀ x, |W1p.gradient di x i| * |deriv (f i) (W1p.gradient u x i)| *
        gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + gamma_i) * (η x) ^ (2 * k) ≤
        rhs2 x := fun x ↦ by
      set t : ℝ := W1p.gradient u x i
      set d : ℝ := |W1p.gradient di x i|
      set h : ℝ := (η x) ^ (2 * k)
      have hh_nn : 0 ≤ h := pow_nonneg (hη0 x) _
      have hh_le1 : h ≤ 1 := pow_le_one₀ (hη0 x) (hη1 x)
      have hg1_sq : (gammaWeight |t| ^ (β_i / 2)) ^ 2 = gammaWeight |t| ^ β_i := by
        rw [← Real.rpow_natCast (gammaWeight |t| ^ (β_i / 2)) 2,
          ← Real.rpow_mul (gammaWeight_pos |t|).le]
        have : β_i / 2 * (2 : ℕ) = β_i := by push_cast; ring
        rw [this]
      have hg2_sq : (gammaWeight |t| ^ ((1 + gamma_i - eps_i) / 2)) ^ 2 =
          gammaWeight |t| ^ (1 + gamma_i - eps_i) := by
        rw [← Real.rpow_natCast (gammaWeight |t| ^ ((1 + gamma_i - eps_i) / 2)) 2,
          ← Real.rpow_mul (gammaWeight_pos |t|).le]
        have : (1 + gamma_i - eps_i) / 2 * (2 : ℕ) = 1 + gamma_i - eps_i := by push_cast; ring
        rw [this]
      have hamgm2 := amgm_weighted_sq_bound (d := d) (y := |deriv (f i) t|)
        (g1 := gammaWeight |t| ^ (β_i / 2)) (g2 := gammaWeight |t| ^ ((1 + gamma_i - eps_i) / 2))
        (hfipos t) hh_nn
      have hgam_split : gammaWeight |t| ^ (β_i / 2) *
          gammaWeight |t| ^ ((1 + gamma_i - eps_i) / 2) =
          gammaWeight |t| ^ ((1 : ℝ) / 2 + gamma_i) := by
        rw [← Real.rpow_add (gammaWeight_pos |t|)]
        dsimp [β_i]; congr 1; ring
      rw [hgam_split, hg1_sq, hg2_sq, sq_abs] at hamgm2
      have hφ2h_le := young_cutoff_step hρ2 hC2_42.le hM2' hε_abs1_pos
        (hψ0 t) hh_nn hh_le1 (hlem2 t)
      rw [← sq_abs (deriv (f i) t)] at hφ2h_le
      dsimp [rhs2, d, h]
      linarith [hamgm2, hφ2h_le]
    have hint_rhs2 : IntegrableOn rhs2 Vs volume :=
      (hint_H.add (hint_L.const_mul ε_abs1)).add
        (integrableOn_const (C := ε_abs1 ^ (-(1 / (ρ2 - 1))) + (C2_42 + M2'))
          (hs := hV_fin.ne) (hC := eNorm_ne_top))
    have h2_int := integral_mono hint_I2 hint_rhs2 hpt2
    have h2_eq := integral_add_add_const hV_fin hint_H (hint_L.const_mul ε_abs1)
      (ε_abs1 ^ (-(1 / (ρ2 - 1))) + (C2_42 + M2'))
    rw [integral_const_mul] at h2_eq
    exact h2_int.trans_eq h2_eq
  -- Step C: Estimate the diagonal `j = i` term on the RHS of Caccioppoli (`\ref{proof 16}`).
  have hdiag_bound : (∫ x in Vs, deriv (deriv (f i)) (W1p.gradient u x i) *
        (η x) ^ (2 * k - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β_i)) ≤
      ε_abs3 * (∫ x in Vs, ψ (W1p.gradient u x i) * (η x) ^ (2 * k)) + C_diag_const := by
    let rhs3 : E → ℝ := fun x ↦
      ε_abs3 * (ψ (W1p.gradient u x i) * (η x) ^ (2 * k)) +
      (ε_abs3 ^ (-(1 / (ρ3 - 1))) + (C3_42 + M3'))
    have hpt3 : ∀ x, deriv (deriv (f i)) (W1p.gradient u x i) *
        (η x) ^ (2 * k - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β_i) ≤ rhs3 x := fun x ↦ by
      set t : ℝ := W1p.gradient u x i
      have hη_rpow : (η x) ^ (2 * k - 2) =
          ((η x) ^ (2 * k)) ^ (1 / ρ3) * (η x) ^ ((2 : ℝ) * ((k : ℝ) - ρ3s) / ρ3s) := by
        have hpos_exp : 0 ≤ (2 : ℝ) * ((k : ℝ) - ρ3s) / ρ3s := by
          have : 0 ≤ (k : ℝ) - ρ3s := by linarith
          positivity
        rw [← Real.rpow_natCast (η x) (2 * k - 2), ← Real.rpow_natCast (η x) (2 * k),
          ← Real.rpow_mul (hη0 x), ← Real.rpow_add_of_nonneg (hη0 x)
            (mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one hρ3_pos.le)) hpos_exp]
        congr 1
        rw [Nat.cast_sub (by omega)]
        push_cast
        have hinv_sum : 1 / ρ3 + 1 / ρ3s = 1 := by
          dsimp [ρ3s]
          field_simp [hρ3_pos.ne', hρ3m1.ne']
          ring
        have h2k_eq : (2 : ℝ) * (k : ℝ) * (1 / ρ3) + (2 : ℝ) * (k : ℝ) * (1 / ρ3s) =
            (2 : ℝ) * (k : ℝ) := by
          calc
            (2 : ℝ) * (k : ℝ) * (1 / ρ3) + (2 : ℝ) * (k : ℝ) * (1 / ρ3s)
              = (2 : ℝ) * (k : ℝ) * (1 / ρ3 + 1 / ρ3s) := by ring
            _ = (2 : ℝ) * (k : ℝ) * 1 := by rw [hinv_sum]
            _ = (2 : ℝ) * (k : ℝ) := mul_one _
        calc
          (2 : ℝ) * (k : ℝ) - 2
            = ((2 : ℝ) * (k : ℝ) * (1 / ρ3) + (2 : ℝ) * (k : ℝ) * (1 / ρ3s)) - 2 := by rw [h2k_eq]
          _ = (2 : ℝ) * (k : ℝ) * (1 / ρ3) + (2 : ℝ) * ((k : ℝ) - ρ3s) / ρ3s := by
                field_simp [hρ3s_pos.ne']
                ring
      have hη_rem_le1 : (η x) ^ ((2 : ℝ) * ((k : ℝ) - ρ3s) / ρ3s) ≤ 1 := by
        have hpos_exp : 0 ≤ (2 : ℝ) * ((k : ℝ) - ρ3s) / ρ3s := by
          have : 0 ≤ (k : ℝ) - ρ3s := by linarith
          positivity
        exact Real.rpow_le_one (hη0 x) (hη1 x) hpos_exp
      have hprod_le : ψ t ^ (1 / ρ3) * (η x) ^ (2 * k - 2) ≤
          (ψ t * (η x) ^ (2 * k)) ^ (1 / ρ3) := by
        rw [hη_rpow, ← mul_assoc, ← Real.mul_rpow (hψ0 t) (pow_nonneg (hη0 x) _)]
        exact mul_le_of_le_one_right
          (Real.rpow_nonneg (mul_nonneg (hψ0 t) (pow_nonneg (hη0 x) _)) _) hη_rem_le1
      have hyoung3 := weighted_young_rpow hρ3
        (mul_nonneg (hψ0 t) (pow_nonneg (hη0 x) (2 * k))) zero_le_one hε_abs3_pos
      have hη_le1 : (η x) ^ (2 * k - 2) ≤ 1 := pow_le_one₀ (hη0 x) (hη1 x)
      have hlem3_x := mul_le_mul_of_nonneg_right (hlem3 t) (pow_nonneg (hη0 x) (2 * k - 2))
      dsimp [rhs3]
      calc
        deriv (deriv (f i)) t * (η x) ^ (2 * k - 2) * gammaWeight |t| ^ (1 + β_i)
          = (deriv (deriv (f i)) t * gammaWeight |t| ^ (1 + (gamma_i + eps_i))) *
              (η x) ^ (2 * k - 2) := by dsimp [β_i]; ring
        _ ≤ ((f i t * gammaWeight |t| ^ (1 + gamma_i)) ^ (1 / ρ3) + (C3_42 + M3')) *
              (η x) ^ (2 * k - 2) := hlem3_x
        _ = ψ t ^ (1 / ρ3) * (η x) ^ (2 * k - 2) + (C3_42 + M3') * (η x) ^ (2 * k - 2) := by
              dsimp [ψ]; ring
        _ ≤ (ψ t * (η x) ^ (2 * k)) ^ (1 / ρ3) * 1 + (C3_42 + M3') := by
              have h1 : (C3_42 + M3') * (η x) ^ (2 * k - 2) ≤ C3_42 + M3' :=
                mul_le_of_le_one_right (add_nonneg hC3_42.le hM3') hη_le1
              have h2 : ψ t ^ (1 / ρ3) * (η x) ^ (2 * k - 2) ≤
                  (ψ t * (η x) ^ (2 * k)) ^ (1 / ρ3) * 1 := by
                rwa [mul_one]
              exact add_le_add h2 h1
        _ ≤ (ε_abs3 * (ψ t * (η x) ^ (2 * k)) +
              ε_abs3 ^ (-(1 / (ρ3 - 1))) * (1 : ℝ) ^ (ρ3 / (ρ3 - 1))) + (C3_42 + M3') :=
              add_le_add_left hyoung3 (C3_42 + M3')
        _ = ε_abs3 * (ψ t * (η x) ^ (2 * k)) +
              (ε_abs3 ^ (-(1 / (ρ3 - 1))) + (C3_42 + M3')) := by
              rw [Real.one_rpow]; ring
    have hint_rhs3 : IntegrableOn rhs3 Vs volume :=
      (hint_L.const_mul ε_abs3).add
        (integrableOn_const (C := ε_abs3 ^ (-(1 / (ρ3 - 1))) + (C3_42 + M3'))
          (hs := hV_fin.ne) (hC := eNorm_ne_top))
    have h3_int := integral_mono hint_diag_rhs hint_rhs3 hpt3
    have h3_eq : (∫ x in Vs, rhs3 x) =
        ε_abs3 * (∫ x in Vs, ψ (W1p.gradient u x i) * (η x) ^ (2 * k)) + C_diag_const := by
      dsimp [rhs3, C_diag_const]
      rw [integral_add (hint_L.const_mul ε_abs3)
          (integrableOn_const (C := _) (hs := hV_fin.ne) (hC := eNorm_ne_top)),
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real Vs)]
    exact h3_int.trans_eq h3_eq
  -- Step D: Combine `hstart`, `hI1_bound`, `hI2_bound`, `hcacc`, and `hdiag_bound` and absorb.
  let L : ℝ := ∫ x in Vs, ψ (W1p.gradient u x i) * (η x) ^ (2 * k)
  let H_int : ℝ := ∫ x in Vs, deriv (deriv (f i)) (W1p.gradient u x i) *
    (W1p.gradient di x i) ^ 2 * (η x) ^ (2 * k) * gammaWeight |W1p.gradient u x i| ^ β_i
  let S_off : ℝ := ∑ j ∈ Finset.univ.erase i, ∫ x in Vs,
    deriv (deriv (f j)) (W1p.gradient u x j) *
      gammaWeight |W1p.gradient u x i| ^ (1 + β_i) * (η x) ^ (2 * k - 2)
  have hS_off_eq : (∑ j ∈ Finset.univ.erase i, ∫ x in Vs,
        deriv (deriv (f j)) (W1p.gradient u x j) *
          (η x) ^ (2 * k - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β_i)) = S_off :=
    Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hL_nn : 0 ≤ L := integral_nonneg fun x ↦ mul_nonneg (hψ0 _) (pow_nonneg (hη0 x) _)
  have hS_off_nn : 0 ≤ S_off := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun x ↦
    mul_nonneg (mul_nonneg ((hf j).secondDeriv_pos _).le (gammaWeight_rpow_pos _ _).le)
      (pow_nonneg (hη0 x) _)
  have hL_step1 : L ≤ C_start * (1 + C_I1_const + C_I2_const) +
      (1 / 2 : ℝ) * L + 2 * C_start * H_int := by
    have hsum12 : (∫ x in Vs, |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ gamma_i *
          f i (W1p.gradient u x i) * (η x) ^ (2 * k)) +
        (∫ x in Vs, |W1p.gradient di x i| * |deriv (f i) (W1p.gradient u x i)| *
          gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + gamma_i) * (η x) ^ (2 * k)) ≤
        2 * H_int + (2 * ε_abs1) * L + (C_I1_const + C_I2_const) := by
      have h1 : (∫ x in Vs, |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ gamma_i *
            f i (W1p.gradient u x i) * (η x) ^ (2 * k)) ≤
          H_int + ε_abs1 * L + C_I1_const := hI1_bound
      have h2 : (∫ x in Vs, |W1p.gradient di x i| * |deriv (f i) (W1p.gradient u x i)| *
            gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + gamma_i) * (η x) ^ (2 * k)) ≤
          H_int + ε_abs1 * L + C_I2_const := hI2_bound
      linarith
    have h1 : C_start * (2 * ε_abs1) = 1 / 2 := by
      dsimp [ε_abs1]
      field_simp [hC_start.ne']
      ring
    have hstart_reassoc : L ≤ C_start * (1 +
        ((∫ x in Vs, |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ gamma_i *
            f i (W1p.gradient u x i) * (η x) ^ (2 * k)) +
          (∫ x in Vs, |W1p.gradient di x i| * |deriv (f i) (W1p.gradient u x i)| *
            gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + gamma_i) * (η x) ^ (2 * k)))) := by
      calc
        L ≤ C_start * ((1 +
              ∫ x in Vs, |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ gamma_i *
                f i (W1p.gradient u x i) * (η x) ^ (2 * k)) +
              ∫ x in Vs, |W1p.gradient di x i| * |deriv (f i) (W1p.gradient u x i)| *
                gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + gamma_i) * (η x) ^ (2 * k)) :=
            hstart
        _ = C_start * (1 +
              ((∫ x in Vs, |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ gamma_i *
                  f i (W1p.gradient u x i) * (η x) ^ (2 * k)) +
                (∫ x in Vs, |W1p.gradient di x i| * |deriv (f i) (W1p.gradient u x i)| *
                  gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + gamma_i) *
                    (η x) ^ (2 * k)))) := by
            ring
    calc
      L ≤ C_start * (1 +
            ((∫ x in Vs, |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ gamma_i *
                f i (W1p.gradient u x i) * (η x) ^ (2 * k)) +
              (∫ x in Vs, |W1p.gradient di x i| * |deriv (f i) (W1p.gradient u x i)| *
                gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + gamma_i) * (η x) ^ (2 * k)))) :=
          hstart_reassoc
      _ ≤ C_start * (1 + (2 * H_int + (2 * ε_abs1) * L + (C_I1_const + C_I2_const))) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hsum12 1) hC_start.le
      _ = C_start * (1 + C_I1_const + C_I2_const) + (C_start * (2 * ε_abs1)) * L +
            2 * C_start * H_int := by ring
      _ = C_start * (1 + C_I1_const + C_I2_const) + (1 / 2 : ℝ) * L + 2 * C_start * H_int := by
          rw [h1]
  have hcacc' : H_int ≤ C_cacc * (ε_abs3 * L + C_diag_const + S_off) := by
    have hd : (∫ x in Vs, deriv (deriv (f i)) (W1p.gradient u x i) *
          (η x) ^ (2 * k - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β_i)) ≤
        ε_abs3 * L + C_diag_const := hdiag_bound
    calc
      H_int ≤ C_cacc *
          ((∫ x in Vs, deriv (deriv (f i)) (W1p.gradient u x i) *
            (η x) ^ (2 * k - 2) * gammaWeight |W1p.gradient u x i| ^ (1 + β_i)) + S_off) := by
          rw [← hS_off_eq, ← hsum_split]
          exact hcacc
      _ ≤ C_cacc * ((ε_abs3 * L + C_diag_const) + S_off) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hd S_off) hC_cacc_nn
      _ = C_cacc * (ε_abs3 * L + C_diag_const + S_off) := by ring
  have hL_absorbed : (1 / 4 : ℝ) * L ≤ K_tot + (2 * C_start * C_cacc) * S_off := by
    have hstep : L ≤ K_tot + (2 * C_start * C_cacc * ε_abs3) * L +
        (1 / 2 : ℝ) * L + (2 * C_start * C_cacc) * S_off := by
      calc
        L ≤ C_start * (1 + C_I1_const + C_I2_const) + (1 / 2 : ℝ) * L + 2 * C_start * H_int :=
            hL_step1
        _ ≤ C_start * (1 + C_I1_const + C_I2_const) + (1 / 2 : ℝ) * L +
              2 * C_start * (C_cacc * (ε_abs3 * L + C_diag_const + S_off)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hcacc'
              (mul_nonneg zero_le_two hC_start.le)) _
        _ = K_tot + (2 * C_start * C_cacc * ε_abs3) * L +
              (1 / 2 : ℝ) * L + (2 * C_start * C_cacc) * S_off := by
            dsimp [K_tot]; ring
    have hmul_l : (2 * C_start * C_cacc * ε_abs3) * L ≤ (1 / 4 : ℝ) * L :=
      mul_le_mul_of_nonneg_right hcoeff3 hL_nn
    linarith [hstep, hmul_l]
  change L ≤ C * (1 + S_off)
  have hCs_off := mul_le_mul_of_nonneg_right hC_s hS_off_nn
  linarith [show C * (1 + S_off) = C + C * S_off by ring]

/-- Necessity of the additive constant in `off_diagonal_hessian_bound`: for dimension `n = 1`,
$f_0(t) = 1 + t^2$, the constant minimizer $u \equiv 0$ on $D = B_2(0) \supset V = B_1(0)$, and
any nonnegative smooth cutoff $\eta \in C_c^\infty(V)$ with $\eta(0) = 1$, the off-diagonal sum
over `Finset.univ.erase 0` is identically zero while the left-hand integral is strictly positive,
so no purely multiplicative bound without an additive constant can hold. -/
theorem off_diagonal_hessian_bound_additive_const_necessary
    (η : 𝓓((⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin 1))), ℝ))
    (hη0 : ∀ x, 0 ≤ η x) (hη_zero : η 0 = 1) (gamma_i : ℝ) (k : ℕ) :
    let f : Fin 1 → ℝ → ℝ := fun _ t ↦ 1 + t ^ 2
    let V : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, isOpen_ball⟩
    (∑ j ∈ (Finset.univ : Finset (Fin 1)).erase 0,
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin 1))),
        deriv (deriv (f j)) 0 * gammaWeight |(0 : ℝ)| ^ (1 + gamma_i) *
          (η x) ^ (2 * k - 2)) = 0 ∧
    0 < ∫ x in (V : Set (EuclideanSpace ℝ (Fin 1))),
      f 0 0 * gammaWeight |(0 : ℝ)| ^ (1 + gamma_i) * (η x) ^ (2 * k) ∧
    ∀ C : ℝ, ¬ ((∫ x in (V : Set (EuclideanSpace ℝ (Fin 1))),
      f 0 0 * gammaWeight |(0 : ℝ)| ^ (1 + gamma_i) * (η x) ^ (2 * k)) ≤
      C * ∑ j ∈ (Finset.univ : Finset (Fin 1)).erase 0,
        ∫ x in (V : Set (EuclideanSpace ℝ (Fin 1))),
          deriv (deriv (f j)) 0 * gammaWeight |(0 : ℝ)| ^ (1 + gamma_i) *
            (η x) ^ (2 * k - 2)) := by
  intro f V
  have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  have hsum0 : (∑ j ∈ (Finset.univ : Finset (Fin 1)).erase 0,
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin 1))),
        deriv (deriv (f j)) 0 * gammaWeight |(0 : ℝ)| ^ (1 + gamma_i) *
          (η x) ^ (2 * k - 2)) = 0 := by
    rw [herase, Finset.sum_empty]
  have hpos : 0 < ∫ x in (V : Set (EuclideanSpace ℝ (Fin 1))),
      f 0 0 * gammaWeight |(0 : ℝ)| ^ (1 + gamma_i) * (η x) ^ (2 * k) := by
    have hsimp : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        f 0 0 * gammaWeight |(0 : ℝ)| ^ (1 + gamma_i) * (η x) ^ (2 * k)) =
        fun x ↦ (η x) ^ (2 * k) := by
      ext x; simp [f]
    rw [hsimp]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ (η x) ^ (2 * k)) :=
      (η.contDiff.pow (2 * k)).continuous
    have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ (η x) ^ (2 * k))
        (V : Set (EuclideanSpace ℝ (Fin 1))) volume :=
      (hcont.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).mono_set ball_subset_closedBall
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ pow_nonneg (hη0 x) _)
      hint]
    have hopen : IsOpen (Function.support (fun x : EuclideanSpace ℝ (Fin 1) ↦ (η x) ^ (2 * k)) ∩
        (V : Set (EuclideanSpace ℝ (Fin 1)))) :=
      (isOpen_ne_fun hcont continuous_const).inter V.isOpen
    have hmem : (0 : EuclideanSpace ℝ (Fin 1)) ∈
        Function.support (fun x ↦ (η x) ^ (2 * k)) ∩ (V : Set (EuclideanSpace ℝ (Fin 1))) :=
      ⟨by simp [Function.mem_support, hη_zero], mem_ball_self zero_lt_one⟩
    exact hopen.measure_pos volume ⟨0, hmem⟩
  exact ⟨hsum0, hpos, fun C hle ↦ by rw [hsum0, mul_zero] at hle; linarith⟩

end Proposition42

end Papers.arxiv_2301_01072
