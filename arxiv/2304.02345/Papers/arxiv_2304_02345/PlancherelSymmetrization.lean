module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.AntipodalSymmetrization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Plancherel Identity and Antipodal Symmetrization Inequality

Formalization of the Plancherel identity and the antipodal symmetrization inequality (Steps 1–2
of the Carneiro–Foschi–Oliveira e Silva–Thiele 2017 program, Section 2, lines 136–144) of
Lars Becker, *Sharp Fourier extension for functions with localized support on the circle*
(`arXiv:2304.02345`):

1. **Plancherel identity** (`integral_norm_circleExtension_pow_six_eq`):
   for every bounded measurable `2π`-periodic `g : ℝ → ℂ`,
   `∫ ξ, ‖E g ξ‖^6 = (2π)^2 ∫ x, ‖T(g^{⊗ 3}) x‖^2`.
2. **Antipodal symmetrization inequality**
   (`integral_norm_triplePushforward_sq_le_symmetrizeAntipodal`):
   `∫ x, ‖T(g^{⊗ 3}) x‖^2 ≤ ∫ x, ‖T(g_#^{⊗ 3}) x‖^2`.

## Main declarations

- `Papers.arxiv_2304_02345.integral_norm_circleExtension_pow_six_eq`
- `Papers.arxiv_2304_02345.integral_norm_triplePushforward_sq_le_symmetrizeAntipodal`

## Source correspondence

In `main.tex`:
- Section 2, Steps 1–2 (lines 136–142).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2304_02345

/-- **Plancherel identity** for the circle Fourier extension operator (`arXiv:2304.02345`,
Section 2): for every bounded measurable `2π`-periodic `g : ℝ → ℂ`,
`∫ ξ, ‖E g ξ‖^6 = (2π)^2 ∫ x, ‖T(g^{⊗ 3}) x‖^2`. -/
theorem integral_norm_circleExtension_pow_six_eq {g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg_m : Measurable g) (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ) (hg_bdd : ∀ θ, ‖g θ‖ ≤ M) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension g ξ‖ ^ 6 =
      (2 * Real.pi) ^ 2 *
        ∫ x : EuclideanSpace ℝ (Fin 2),
          ‖triplePushforward (fun θ ↦ g (θ 0) * g (θ 1) * g (θ 2)) x‖ ^ 2 := by
  let G : (Fin 3 → ℝ) → ℂ := fun θ ↦ g (θ 0) * g (θ 1) * g (θ 2)
  have hG_m : Measurable G :=
    ((hg_m.comp (measurable_pi_apply 0)).mul (hg_m.comp (measurable_pi_apply 1))).mul
      (hg_m.comp (measurable_pi_apply 2))
  have hG_per : IsTwoPiPeriodic3 G := by
    intro θ i; fin_cases i <;> simp [G, hg_per]
  have hG_bdd : ∀ θ, ‖G θ‖ ≤ M ^ 3 := fun θ ↦ by
    dsimp only [G]; rw [norm_mul, norm_mul]
    calc
      ‖g (θ 0)‖ * ‖g (θ 1)‖ * ‖g (θ 2)‖ ≤ M * M * M :=
        mul_le_mul (mul_le_mul (hg_bdd _) (hg_bdd _) (norm_nonneg _) hM)
          (hg_bdd _) (norm_nonneg _) (mul_nonneg hM hM)
      _ = M ^ 3 := by ring
  obtain ⟨hTG_int, hTG_L2⟩ :=
    integrable_and_memLp_triplePushforward_of_bdd (by positivity) hG_m hG_per hG_bdd
  have hfourier : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      bochnerFourier (triplePushforward G) ξ =
        ((2 * Real.pi : ℂ)⁻¹) * (circleExtension g ξ) ^ 3 := by
    intro ξ
    rw [bochnerFourier_def]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simp [finrank_euclideanSpace]
    rw [hfin]
    have hcoeff : ((2 * Real.pi) ^ (-(2 : ℕ) / 2 : ℝ) : ℝ) = (2 * Real.pi)⁻¹ := by
      rw [show -(2 : ℕ) / (2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hcoeff, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    have hint_push := integral_mul_triplePushforward_eq (Ψ := fun x ↦
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) zero_le_one
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (continuous_id.inner continuous_const).measurable).neg.mul measurable_const))
      (fun x ↦ by
        rw [show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
      (by positivity) hG_m hG_per hG_bdd
    have hsmul_eq : (∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • triplePushforward G x) =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * triplePushforward G x := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul]
    rw [hsmul_eq, hint_push]
    have hfactor : ∀ t₁ t₂ t₃ : ℝ,
        Complex.exp (-(⟪sumThree ![t₁, t₂, t₃], ξ⟫_ℝ : ℂ) * Complex.I) * G ![t₁, t₂, t₃] =
        (g t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
          ((g t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            (g t₃ * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)))) := by
      intro t₁ t₂ t₃
      have hinner : ⟪sumThree ![t₁, t₂, t₃], ξ⟫_ℝ =
          ⟪circlePoint t₁, ξ⟫_ℝ + ⟪circlePoint t₂, ξ⟫_ℝ + ⟪circlePoint t₃, ξ⟫_ℝ := by
        simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          inner_add_left]
      rw [hinner]
      have hexp : Complex.exp (-(↑(⟪circlePoint t₁, ξ⟫_ℝ + ⟪circlePoint t₂, ξ⟫_ℝ +
            ⟪circlePoint t₃, ξ⟫_ℝ) : ℂ) * Complex.I) =
          Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp]; dsimp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hrew_f : (∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
        ∫ t₃ in Ioo 0 (2 * Real.pi),
          Complex.exp (-(⟪sumThree ![t₁, t₂, t₃], ξ⟫_ℝ : ℂ) * Complex.I) * G ![t₁, t₂, t₃]) =
        ∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
          ∫ t₃ in Ioo 0 (2 * Real.pi),
            (g t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
              ((g t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
                (g t₃ * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)))) :=
      setIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦
        setIntegral_congr_fun measurableSet_Ioo fun t₂ _ ↦
          setIntegral_congr_fun measurableSet_Ioo fun t₃ _ ↦ hfactor t₁ t₂ t₃
    rw [hrew_f]
    have hstep3 : ∀ t₁ t₂ : ℝ,
        (∫ t₃ in Ioo 0 (2 * Real.pi),
          (g t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((g t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              (g t₃ * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))))) =
        (g t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
          ((g t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            circleExtension g ξ) := fun t₁ t₂ ↦ by
      rw [integral_const_mul, integral_const_mul, ← circleExtension_def]
    have hstep2 : ∀ t₁ : ℝ,
        (∫ t₂ in Ioo 0 (2 * Real.pi),
          (g t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((g t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              circleExtension g ξ)) =
        (g t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
          (circleExtension g ξ * circleExtension g ξ) := fun t₁ ↦ by
      rw [integral_const_mul, integral_mul_const, ← circleExtension_def]
    simp_rw [hstep3, hstep2]
    rw [integral_mul_const, ← circleExtension_def]
    ring
  have hpl := hTG_int.integral_norm_sq_bochnerFourier_eq hTG_L2
  simp_rw [hfourier, norm_mul, norm_pow, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hpl
  have hrew : (∫ ξ : EuclideanSpace ℝ (Fin 2), ((2 * Real.pi)⁻¹ * ‖circleExtension g ξ‖ ^ 3) ^ 2) =
      ((2 * Real.pi) ^ 2)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension g ξ‖ ^ 6 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    ring
  rw [hrew] at hpl
  have hpi2_ne : (2 * Real.pi) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  calc
    ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension g ξ‖ ^ 6
      = (2 * Real.pi) ^ 2 * (((2 * Real.pi) ^ 2)⁻¹ *
          ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension g ξ‖ ^ 6) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpi2_ne, one_mul]
    _ = (2 * Real.pi) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), ‖triplePushforward G x‖ ^ 2 := by
        rw [hpl]

/-! ### 4. Antipodal Symmetrization Inequality `‖T(g^{⊗ 3})‖_{L²} ≤ ‖T(g_#^{⊗ 3})‖_{L²}` -/

private lemma ennreal_two_by_two_symm_le (A B p q r s : ℝ≥0∞) :
    A * (p * q + r * s) + B * (r * q + p * s) ≤
      2 * (A + B) * ((p ^ 2 + r ^ 2) / 2) ^ (1 / 2 : ℝ) * ((q ^ 2 + s ^ 2) / 2) ^ (1 / 2 : ℝ) := by
  have hrpow_ne : ∀ u v : ℝ≥0∞, ¬ (u = 0 ∧ v = 0) →
      ((u ^ 2 + v ^ 2) / 2) ^ (1 / 2 : ℝ) ≠ 0 := by
    intro u v huv h
    rw [ENNReal.rpow_eq_zero_iff] at h
    rcases h with ⟨hdiv, _⟩ | ⟨_, hle⟩
    · have hsum : u ^ 2 + v ^ 2 = 0 := by simpa using ENNReal.div_eq_zero_iff.mp hdiv
      exact huv ⟨by simpa [sq] using (add_eq_zero.mp hsum).1,
        by simpa [sq] using (add_eq_zero.mp hsum).2⟩
    · linarith
  have hrhs_top : ∀ X Y u v w z : ℝ≥0∞, (X = ⊤ ∨ Y = ⊤) →
      ¬ (u = 0 ∧ w = 0) → ¬ (v = 0 ∧ z = 0) →
      2 * (X + Y) * ((u ^ 2 + w ^ 2) / 2) ^ (1 / 2 : ℝ) *
        ((v ^ 2 + z ^ 2) / 2) ^ (1 / 2 : ℝ) = ⊤ := by
    intro X Y u v w z hXY huw hvz
    have hXY_top : X + Y = ⊤ := by
      rcases hXY with rfl | rfl
      · exact top_add (a := Y)
      · exact add_top (a := X)
    rw [hXY_top, ENNReal.mul_top two_ne_zero, ENNReal.top_mul (hrpow_ne u w huw),
      ENNReal.top_mul (hrpow_ne v z hvz)]
  have htop_left : ∀ X Y c d : ℝ≥0∞, X + Y ≠ 0 → d ≠ 0 →
      2 * (X + Y) * ((⊤ ^ 2 + c ^ 2) / 2) ^ (1 / 2 : ℝ) * d = ⊤ := by
    intro X Y c d hXY hd
    have h3 : ((⊤ : ℝ≥0∞) ^ 2 + c ^ 2) / 2 = ⊤ := by
      simp [sq, ENNReal.div_eq_inv_mul, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)]
    rw [h3, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (mul_ne_zero two_ne_zero hXY), ENNReal.top_mul hd]
  cases A with
  | top =>
    by_cases h0 : (p * q + r * s) = 0 ∧ (r * q + p * s) = 0
    · simp [h0.1, h0.2]
    · push Not at h0
      have hpq : ¬ (p = 0 ∧ r = 0) := fun ⟨hp, hr⟩ ↦ by simp [hp, hr] at h0
      have hqs : ¬ (q = 0 ∧ s = 0) := fun ⟨hq, hs⟩ ↦ by simp [hq, hs] at h0
      rw [hrhs_top ⊤ B p q r s (Or.inl rfl) hpq hqs]
      exact le_top
  | coe a =>
    cases B with
    | top =>
      by_cases h0 : (r * q + p * s) = 0
      · by_cases hpq0 : p * q + r * s = 0
        · simp [h0, hpq0]
        · have hpq : ¬ (p = 0 ∧ r = 0) := fun ⟨hp, hr⟩ ↦ by simp [hp, hr] at hpq0
          have hqs : ¬ (q = 0 ∧ s = 0) := fun ⟨hq, hs⟩ ↦ by simp [hq, hs] at hpq0
          rw [hrhs_top (↑a) ⊤ p q r s (Or.inr rfl) hpq hqs]
          exact le_top
      · have hpq : ¬ (p = 0 ∧ r = 0) := fun ⟨hp, hr⟩ ↦ by simp [hp, hr] at h0
        have hqs : ¬ (q = 0 ∧ s = 0) := fun ⟨hq, hs⟩ ↦ by simp [hq, hs] at h0
        rw [hrhs_top (↑a) ⊤ p q r s (Or.inr rfl) hpq hqs]
        exact le_top
    | coe b =>
      cases p with
      | top =>
        cases q with
        | top =>
          by_cases hab : a = 0 ∧ b = 0
          · rcases hab with ⟨rfl, rfl⟩; simp
          · have hab' : (a : ℝ≥0∞) + ↑b ≠ 0 := by
              intro h; exact hab ⟨by exact_mod_cast (add_eq_zero.mp h).1,
                by exact_mod_cast (add_eq_zero.mp h).2⟩
            rw [htop_left (↑a) (↑b) r _ hab' (hrpow_ne ⊤ s (by simp))]
            exact le_top
        | coe q =>
          cases s with
          | top =>
            by_cases hab : a = 0 ∧ b = 0
            · rcases hab with ⟨rfl, rfl⟩; simp
            · have hab' : (a : ℝ≥0∞) + ↑b ≠ 0 := by
                intro h; exact hab ⟨by exact_mod_cast (add_eq_zero.mp h).1,
                  by exact_mod_cast (add_eq_zero.mp h).2⟩
              rw [htop_left (↑a) (↑b) r _ hab' (hrpow_ne ↑q ⊤ (by simp))]
              exact le_top
          | coe s =>
            by_cases hqs : q = 0 ∧ s = 0
            · rcases hqs with ⟨rfl, rfl⟩; simp
            · have h2 : (((q : ℝ≥0∞) ^ 2 + ↑s ^ 2) / 2) ^ (1 / 2 : ℝ) ≠ 0 :=
                hrpow_ne _ _ fun ⟨hq, hs⟩ ↦ hqs ⟨by exact_mod_cast hq, by exact_mod_cast hs⟩
              by_cases hab : a = 0 ∧ b = 0
              · rcases hab with ⟨rfl, rfl⟩; simp
              · have hab' : (a : ℝ≥0∞) + ↑b ≠ 0 := by
                  intro h; exact hab ⟨by exact_mod_cast (add_eq_zero.mp h).1,
                    by exact_mod_cast (add_eq_zero.mp h).2⟩
                rw [htop_left (↑a) (↑b) r _ hab' h2]
                exact le_top
      | coe p =>
        cases q with
        | top =>
          cases r with
          | top =>
            by_cases hab : a = 0 ∧ b = 0
            · rcases hab with ⟨rfl, rfl⟩; simp
            · have hab' : (a : ℝ≥0∞) + ↑b ≠ 0 := by
                intro h; exact hab ⟨by exact_mod_cast (add_eq_zero.mp h).1,
                  by exact_mod_cast (add_eq_zero.mp h).2⟩
              rw [add_comm ((p : ℝ≥0∞) ^ 2),
                htop_left (↑a) (↑b) ↑p _ hab' (hrpow_ne ⊤ s (by simp))]
              exact le_top
          | coe r =>
            by_cases hpr : p = 0 ∧ r = 0
            · rcases hpr with ⟨rfl, rfl⟩; simp
            · have h1 : (((p : ℝ≥0∞) ^ 2 + ↑r ^ 2) / 2) ^ (1 / 2 : ℝ) ≠ 0 :=
                hrpow_ne _ _ fun ⟨hp, hr⟩ ↦ hpr ⟨by exact_mod_cast hp, by exact_mod_cast hr⟩
              by_cases hab : a = 0 ∧ b = 0
              · rcases hab with ⟨rfl, rfl⟩; simp
              · have hab' : (a : ℝ≥0∞) + ↑b ≠ 0 := by
                  intro h; exact hab ⟨by exact_mod_cast (add_eq_zero.mp h).1,
                    by exact_mod_cast (add_eq_zero.mp h).2⟩
                rw [mul_right_comm (2 * ((a : ℝ≥0∞) + ↑b)),
                  htop_left (↑a) (↑b) s _ hab' h1]
                exact le_top
        | coe q =>
          cases r with
          | top =>
            cases s with
            | top =>
              by_cases hab : a = 0 ∧ b = 0
              · rcases hab with ⟨rfl, rfl⟩; simp
              · have hab' : (a : ℝ≥0∞) + ↑b ≠ 0 := by
                  intro h; exact hab ⟨by exact_mod_cast (add_eq_zero.mp h).1,
                    by exact_mod_cast (add_eq_zero.mp h).2⟩
                rw [add_comm ((p : ℝ≥0∞) ^ 2),
                  htop_left (↑a) (↑b) ↑p _ hab' (hrpow_ne ↑q ⊤ (by simp))]
                exact le_top
            | coe s =>
              by_cases hqs : q = 0 ∧ s = 0
              · rcases hqs with ⟨rfl, rfl⟩; simp
              · have h2 : (((q : ℝ≥0∞) ^ 2 + ↑s ^ 2) / 2) ^ (1 / 2 : ℝ) ≠ 0 :=
                  hrpow_ne _ _ fun ⟨hq, hs⟩ ↦ hqs ⟨by exact_mod_cast hq, by exact_mod_cast hs⟩
                by_cases hab : a = 0 ∧ b = 0
                · rcases hab with ⟨rfl, rfl⟩; simp
                · have hab' : (a : ℝ≥0∞) + ↑b ≠ 0 := by
                    intro h; exact hab ⟨by exact_mod_cast (add_eq_zero.mp h).1,
                      by exact_mod_cast (add_eq_zero.mp h).2⟩
                  rw [add_comm ((p : ℝ≥0∞) ^ 2), htop_left (↑a) (↑b) ↑p _ hab' h2]
                  exact le_top
          | coe r =>
            cases s with
            | top =>
              by_cases hpr : p = 0 ∧ r = 0
              · rcases hpr with ⟨rfl, rfl⟩; simp
              · have h1 : (((p : ℝ≥0∞) ^ 2 + ↑r ^ 2) / 2) ^ (1 / 2 : ℝ) ≠ 0 :=
                  hrpow_ne _ _ fun ⟨hp, hr⟩ ↦ hpr ⟨by exact_mod_cast hp, by exact_mod_cast hr⟩
                by_cases hab : a = 0 ∧ b = 0
                · rcases hab with ⟨rfl, rfl⟩; simp
                · have hab' : (a : ℝ≥0∞) + ↑b ≠ 0 := by
                    intro h; exact hab ⟨by exact_mod_cast (add_eq_zero.mp h).1,
                      by exact_mod_cast (add_eq_zero.mp h).2⟩
                  rw [add_comm ((q : ℝ≥0∞) ^ 2),
                    mul_right_comm (2 * ((a : ℝ≥0∞) + ↑b)),
                    htop_left (↑a) (↑b) ↑q _ hab' h1]
                  exact le_top
            | coe s =>
              have hcs1 : (p : ℝ) * q + r * s ≤
                  2 * Real.sqrt (((p : ℝ) ^ 2 + r ^ 2) / 2) *
                    Real.sqrt (((q : ℝ) ^ 2 + s ^ 2) / 2) := by
                have hsq_lhs : 0 ≤ (p : ℝ) * q + r * s := by positivity
                have hsq : ((p : ℝ) * q + r * s) ^ 2 ≤
                    (2 * Real.sqrt (((p : ℝ) ^ 2 + r ^ 2) / 2) *
                      Real.sqrt (((q : ℝ) ^ 2 + s ^ 2) / 2)) ^ 2 := by
                  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
                  nlinarith [sq_nonneg ((p : ℝ) * s - r * q)]
                exact (sq_le_sq₀ hsq_lhs (by positivity)).mp hsq
              have hcs2 : (r : ℝ) * q + p * s ≤
                  2 * Real.sqrt (((p : ℝ) ^ 2 + r ^ 2) / 2) *
                    Real.sqrt (((q : ℝ) ^ 2 + s ^ 2) / 2) := by
                have hsq_lhs : 0 ≤ (r : ℝ) * q + p * s := by positivity
                have hsq : ((r : ℝ) * q + p * s) ^ 2 ≤
                    (2 * Real.sqrt (((p : ℝ) ^ 2 + r ^ 2) / 2) *
                      Real.sqrt (((q : ℝ) ^ 2 + s ^ 2) / 2)) ^ 2 := by
                  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
                  nlinarith [sq_nonneg ((r : ℝ) * s - p * q)]
                exact (sq_le_sq₀ hsq_lhs (by positivity)).mp hsq
              have hreal : (a : ℝ) * ((p : ℝ) * q + r * s) + (b : ℝ) * ((r : ℝ) * q + p * s) ≤
                  2 * ((a : ℝ) + b) * Real.sqrt (((p : ℝ) ^ 2 + r ^ 2) / 2) *
                    Real.sqrt (((q : ℝ) ^ 2 + s ^ 2) / 2) := by
                nlinarith [NNReal.coe_nonneg a, NNReal.coe_nonneg b]
              have henn := ENNReal.ofReal_le_ofReal hreal
              have hconv : ∀ u v : ℝ≥0,
                  ENNReal.ofReal (Real.sqrt (((u : ℝ) ^ 2 + (v : ℝ) ^ 2) / 2)) =
                    (((u : ℝ≥0∞) ^ 2 + (v : ℝ≥0∞) ^ 2) / 2) ^ (1 / 2 : ℝ) := by
                intro u v
                rw [Real.sqrt_eq_rpow,
                  ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                  ENNReal.ofReal_div_of_pos zero_lt_two,
                  ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
                  ENNReal.ofReal_pow (NNReal.coe_nonneg _),
                  ENNReal.ofReal_pow (NNReal.coe_nonneg _),
                  ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (NNReal.coe_nonneg a), ENNReal.ofReal_mul (NNReal.coe_nonneg b),
                ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (NNReal.coe_nonneg p), ENNReal.ofReal_mul (NNReal.coe_nonneg r),
                ENNReal.ofReal_mul (NNReal.coe_nonneg r), ENNReal.ofReal_mul (NNReal.coe_nonneg p),
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_add (NNReal.coe_nonneg a) (NNReal.coe_nonneg b),
                ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
                ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
                ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
                hconv p r, hconv q s] at henn
              exact henn

private lemma lintegral_triplePushforwardENNReal_sq_symm_third
    {u₀ u₁ v : ℝ → ℝ≥0∞} (hu₀ : Measurable u₀) (hu₁ : Measurable u₁) (hv : Measurable v)
    (hv_per : ∀ t, v (t + 2 * Real.pi) = v t) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (triplePushforwardENNReal (fun θ ↦ u₀ (θ 0) * u₁ (θ 1) * v (θ 2)) x) ^ 2 ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (triplePushforwardENNReal
          (fun θ ↦ u₀ (θ 0) * u₁ (θ 1) *
            (((v (θ 2) ^ 2 + v (θ 2 + Real.pi) ^ 2) / 2) ^ (1 / 2 : ℝ))) x) ^ 2 := by
  let U : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun y ↦
    if ‖y‖ < 2 then
      (u₀ (twoCircleAngleMinus y) * u₁ (twoCircleAnglePlus y) +
        u₀ (twoCircleAnglePlus y) * u₁ (twoCircleAngleMinus y)) *
        ENNReal.ofReal (twoCircleJacobian y)⁻¹
    else 0
  have hU_m : Measurable U := by
    refine Measurable.ite
      (measurableSet_lt continuous_norm.measurable measurable_const) ?_ measurable_const
    exact (((hu₀.comp measurable_twoCircleAngleMinus).mul
        (hu₁.comp measurable_twoCircleAnglePlus)).add
      ((hu₀.comp measurable_twoCircleAnglePlus).mul
        (hu₁.comp measurable_twoCircleAngleMinus))).mul
      (Measurable.ennreal_ofReal measurable_twoCircleJacobian.inv)
  let W : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), U (x - circlePoint p.1) * U (x - circlePoint p.2)
  have hU_shift_m : Measurable fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ U (q.1 - circlePoint q.2) :=
    hU_m.comp (measurable_fst.sub (measurable_circlePoint.comp measurable_snd))
  have hW_m : Measurable W := by
    have hprod : Measurable fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
        U (q.2 - circlePoint q.1.1) * U (q.2 - circlePoint q.1.2) :=
      (hU_m.comp
          (measurable_snd.sub
            (measurable_circlePoint.comp (measurable_fst.comp measurable_fst)))).mul
        (hU_m.comp
          (measurable_snd.sub
            (measurable_circlePoint.comp (measurable_snd.comp measurable_fst))))
    exact hprod.lintegral_prod_right'
  have hW_sym1 : ∀ t s : ℝ, W (t + Real.pi, s + Real.pi) = W (t, s) := by
    intro t s
    dsimp only [W]
    have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (-circlePoint t - circlePoint s)
    rw [← hmp.lintegral_comp'
      (f := fun x ↦ U (x - circlePoint (t + Real.pi)) * U (x - circlePoint (s + Real.pi)))
      ((hU_m.comp (measurable_id.sub measurable_const)).mul
        (hU_m.comp (measurable_id.sub measurable_const))).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have h1 : x + (-circlePoint t - circlePoint s) - circlePoint (t + Real.pi) =
        x - circlePoint s := by
      rw [circlePoint_add_pi]; abel
    have h2 : x + (-circlePoint t - circlePoint s) - circlePoint (s + Real.pi) =
        x - circlePoint t := by
      rw [circlePoint_add_pi]; abel
    rw [h1, h2, mul_comm]
  have hW_sym2 : ∀ t s : ℝ, W (t + Real.pi, s) = W (t, s + Real.pi) := by
    intro t s
    dsimp only [W]
    have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (-circlePoint t + circlePoint s)
    rw [← hmp.lintegral_comp'
      (f := fun x ↦ U (x - circlePoint (t + Real.pi)) * U (x - circlePoint s))
      ((hU_m.comp (measurable_id.sub measurable_const)).mul
        (hU_m.comp (measurable_id.sub measurable_const))).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have h1 : x + (-circlePoint t + circlePoint s) - circlePoint (t + Real.pi) =
        x - circlePoint (s + Real.pi) := by
      rw [circlePoint_add_pi, circlePoint_add_pi]; abel
    have h2 : x + (-circlePoint t + circlePoint s) - circlePoint s = x - circlePoint t := by abel
    rw [h1, h2, mul_comm]
  have hexpand : ∀ (w : ℝ → ℝ≥0∞), Measurable w →
      (∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (triplePushforwardENNReal (fun θ ↦ u₀ (θ 0) * u₁ (θ 1) * w (θ 2)) x) ^ 2) =
      ∫⁻ t in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 (2 * Real.pi), W (t, s) * (w t * w s) := by
    intro w hw
    have hsq_x : ∀ x : EuclideanSpace ℝ (Fin 2),
        (triplePushforwardENNReal (fun θ ↦ u₀ (θ 0) * u₁ (θ 1) * w (θ 2)) x) ^ 2 =
        ∫⁻ t in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 (2 * Real.pi),
          (U (x - circlePoint t) * U (x - circlePoint s)) * (w t * w s) := by
      intro x
      have hx_eq : triplePushforwardENNReal (fun θ ↦ u₀ (θ 0) * u₁ (θ 1) * w (θ 2)) x =
          ∫⁻ t in Ioo 0 (2 * Real.pi), U (x - circlePoint t) * w t := by
        rw [triplePushforwardENNReal_def]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        dsimp only [U]
        split_ifs
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · simp
      rw [hx_eq, sq]
      have hm_t : Measurable fun t : ℝ ↦ U (x - circlePoint t) * w t :=
        (hU_m.comp (measurable_const.sub measurable_circlePoint)).mul hw
      rw [← lintegral_mul_const _ hm_t]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [← lintegral_const_mul _ hm_t]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
    simp_rw [hsq_x]
    have hm1 : Measurable fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ ↦
        U (q.1.1 - circlePoint q.1.2) * U (q.1.1 - circlePoint q.2) * (w q.1.2 * w q.2) :=
      ((hU_shift_m.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_fst))).mul
        (hU_shift_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        ((hw.comp (measurable_snd.comp measurable_fst)).mul (hw.comp measurable_snd))
    rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' hm1).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have hm2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        U (p.1 - circlePoint t) * U (p.1 - circlePoint p.2) * (w t * w p.2) :=
      ((hU_m.comp (measurable_fst.sub measurable_const)).mul
        (hU_shift_m.comp (measurable_fst.prodMk measurable_snd))).mul
        (measurable_const.mul (hw.comp measurable_snd))
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have hm_x : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
        U (x - circlePoint t) * U (x - circlePoint s) :=
      (hU_m.comp (measurable_id.sub measurable_const)).mul
        (hU_m.comp (measurable_id.sub measurable_const))
    rw [lintegral_mul_const (w t * w s) hm_x]
  let v_sharp : ℝ → ℝ≥0∞ := fun t ↦ ((v t ^ 2 + v (t + Real.pi) ^ 2) / 2) ^ (1 / 2 : ℝ)
  have hv_sharp_m : Measurable v_sharp :=
    (((hv.pow_const 2).add ((hv.comp (measurable_id.add_const _)).pow_const 2)).div_const
      2).pow_const _
  have hv_sharp_pi : ∀ t : ℝ, v_sharp (t + Real.pi) = v_sharp t := by
    intro t; dsimp only [v_sharp]
    rw [show t + Real.pi + Real.pi = t + 2 * Real.pi by ring, hv_per t, add_comm]
  rw [hexpand v hv, hexpand v_sharp hv_sharp_m]
  have hfold_pi : ∀ (G : ℝ × ℝ → ℝ≥0∞), Measurable G →
      (∫⁻ t in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 (2 * Real.pi), G (t, s)) =
      ∫⁻ t in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 Real.pi,
        (G (t, s) + G (t + Real.pi, s + Real.pi) + G (t + Real.pi, s) + G (t, s + Real.pi)) := by
    intro G hG
    have hsplit1 : ∀ (ψ : ℝ → ℝ≥0∞),
        ∫⁻ x in Ioo 0 (2 * Real.pi), ψ x =
          (∫⁻ x in Ioo 0 Real.pi, ψ x) + ∫⁻ x in Ioo 0 Real.pi, ψ (x + Real.pi) := by
      intro ψ
      have hae : (Ioo (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume]
          (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi) : Set ℝ) := by
        rw [ae_eq_set]
        constructor
        · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton Real.pi)
          simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hx ⊢
          rcases hx with ⟨⟨hx0, hx2pi⟩, h1, h2⟩
          exact mem_singleton_iff.mpr
            (le_antisymm (h2.resolve_right (not_le.mpr hx2pi)) (h1.resolve_left (not_le.mpr hx0)))
        · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
          simp only [Set.mem_sdiff, mem_empty_iff_false] at hx ⊢
          rcases hx with ⟨⟨hx0, hxp⟩ | ⟨hxp, hx2pi⟩, hnot⟩
          · exact hnot ⟨hx0, by linarith [Real.pi_pos]⟩
          · exact hnot ⟨by linarith [Real.pi_pos], hx2pi⟩
      rw [setLIntegral_congr hae, lintegral_union measurableSet_Ioo
        (Set.disjoint_left.mpr fun x (h1 : x ∈ Ioo 0 Real.pi)
          (h2 : x ∈ Ioo Real.pi (2 * Real.pi)) ↦ lt_asymm h1.2 h2.1)]
      congr 1
      have hmp := measurePreserving_add_right (volume : Measure ℝ) Real.pi
      have hemb := (Homeomorph.addRight Real.pi).measurableEmbedding
      have himg : (· + Real.pi) '' Ioo (0 : ℝ) Real.pi = Ioo Real.pi (2 * Real.pi) := by
        ext β; simp only [mem_image, mem_Ioo]
        exact ⟨fun ⟨θ, ⟨h0, h1⟩, hβ⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h0, h1⟩ ↦ ⟨β - Real.pi, ⟨by linarith, by linarith⟩, sub_add_cancel β Real.pi⟩⟩
      rw [← himg, ← hmp.setLIntegral_comp_emb hemb]
    have hinner_s : ∀ t : ℝ,
        (∫⁻ s in Ioo 0 (2 * Real.pi), G (t, s)) =
        ∫⁻ s in Ioo 0 Real.pi, (G (t, s) + G (t, s + Real.pi)) := by
      intro t
      have hm_s : Measurable fun s : ℝ ↦ G (t, s) :=
        hG.comp (measurable_const.prodMk measurable_id)
      rw [hsplit1 (fun s ↦ G (t, s)), ← lintegral_add_left hm_s]
    simp_rw [hinner_s]
    have hm_t_inner :
        Measurable fun t : ℝ ↦ ∫⁻ s in Ioo 0 Real.pi, (G (t, s) + G (t, s + Real.pi)) :=
      Measurable.lintegral_prod_right'
        ((hG.comp (measurable_fst.prodMk measurable_snd)).add
          (hG.comp (measurable_fst.prodMk (measurable_snd.add_const _))))
    rw [hsplit1 (fun t ↦ ∫⁻ s in Ioo 0 Real.pi, (G (t, s) + G (t, s + Real.pi))),
      ← lintegral_add_left hm_t_inner]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have hm_s2 : Measurable fun s : ℝ ↦ G (t, s) + G (t, s + Real.pi) :=
      (hG.comp (measurable_const.prodMk measurable_id)).add
        (hG.comp (measurable_const.prodMk (measurable_id.add_const _)))
    rw [← lintegral_add_left hm_s2]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by abel
  rw [hfold_pi (fun p ↦ W p * (v p.1 * v p.2))
      (hW_m.mul ((hv.comp measurable_fst).mul (hv.comp measurable_snd))),
    hfold_pi (fun p ↦ W p * (v_sharp p.1 * v_sharp p.2))
      (hW_m.mul ((hv_sharp_m.comp measurable_fst).mul (hv_sharp_m.comp measurable_snd)))]
  refine setLIntegral_mono' measurableSet_Ioo fun t _ ↦
    setLIntegral_mono' measurableSet_Ioo fun s _ ↦ ?_
  rw [hW_sym1 t s, hW_sym2 t s, hv_sharp_pi t, hv_sharp_pi s]
  have hlhs_eq :
      W (t, s) * (v t * v s) + W (t, s) * (v (t + Real.pi) * v (s + Real.pi)) +
        W (t, s + Real.pi) * (v (t + Real.pi) * v s) +
        W (t, s + Real.pi) * (v t * v (s + Real.pi)) =
      W (t, s) * (v t * v s + v (t + Real.pi) * v (s + Real.pi)) +
        W (t, s + Real.pi) * (v (t + Real.pi) * v s + v t * v (s + Real.pi)) := by ring
  have hrhs_eq :
      W (t, s) * (v_sharp t * v_sharp s) + W (t, s) * (v_sharp t * v_sharp s) +
        W (t, s + Real.pi) * (v_sharp t * v_sharp s) +
        W (t, s + Real.pi) * (v_sharp t * v_sharp s) =
      2 * (W (t, s) + W (t, s + Real.pi)) * v_sharp t * v_sharp s := by ring
  rw [hlhs_eq, hrhs_eq]
  exact ennreal_two_by_two_symm_le (W (t, s)) (W (t, s + Real.pi)) (v t) (v s)
    (v (t + Real.pi)) (v (s + Real.pi))

private lemma triplePushforwardENNReal_perm_012 {a b c : ℝ → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (ha_per : ∀ t, a (t + 2 * Real.pi) = a t)
    (hb_per : ∀ t, b (t + 2 * Real.pi) = b t)
    (hc_per : ∀ t, c (t + 2 * Real.pi) = c t) :
    triplePushforwardENNReal (fun θ ↦ a (θ 0) * b (θ 1) * c (θ 2)) =ᵐ[volume]
      triplePushforwardENNReal (fun θ ↦ c (θ 0) * a (θ 1) * b (θ 2)) := by
  let F₁ : (Fin 3 → ℝ) → ℝ≥0∞ := fun θ ↦ a (θ 0) * b (θ 1) * c (θ 2)
  let F₂ : (Fin 3 → ℝ) → ℝ≥0∞ := fun θ ↦ c (θ 0) * a (θ 1) * b (θ 2)
  have hF₁_m : Measurable F₁ :=
    ((ha.comp (measurable_pi_apply 0)).mul (hb.comp (measurable_pi_apply 1))).mul
      (hc.comp (measurable_pi_apply 2))
  have hF₂_m : Measurable F₂ :=
    ((hc.comp (measurable_pi_apply 0)).mul (ha.comp (measurable_pi_apply 1))).mul
      (hb.comp (measurable_pi_apply 2))
  have hF₁_per : ∀ θ (i : Fin 3), F₁ (Function.update θ i (θ i + 2 * Real.pi)) = F₁ θ := by
    intro θ i; fin_cases i <;> simp [F₁, ha_per, hb_per, hc_per]
  have hF₂_per : ∀ θ (i : Fin 3), F₂ (Function.update θ i (θ i + 2 * Real.pi)) = F₂ θ := by
    intro θ i; fin_cases i <;> simp [F₂, ha_per, hb_per, hc_per]
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := volume)
    (measurable_triplePushforwardENNReal hF₁_m)
    (measurable_triplePushforwardENNReal hF₂_m) fun S hS _ ↦ ?_
  have hindS : Measurable (S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)) :=
    measurable_const.indicator hS
  have h1 := lintegral_triplePushforwardENNReal_mul hindS hF₁_m hF₁_per
  have h2 := lintegral_triplePushforwardENNReal_mul hindS hF₂_m hF₂_per
  have hpull : ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞),
      (∫⁻ x, S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x * g x) = ∫⁻ x in S, g x := by
    intro g
    have heq :
        (fun x ↦ S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x * g x) = S.indicator g := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [heq, lintegral_indicator hS]
  change
    (∫⁻ x, S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x * triplePushforwardENNReal F₁ x) =
    _ at h1
  change
    (∫⁻ x, S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x * triplePushforwardENNReal F₂ x) =
    _ at h2
  rw [hpull] at h1 h2
  rw [h1, h2]
  have hswap12 : ∀ t₁ t₂ : ℝ,
      (∫⁻ t₃ in Ioo 0 (2 * Real.pi),
        S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (sumThree ![t₁, t₂, t₃]) *
          F₁ ![t₁, t₂, t₃]) =
      ∫⁻ t₃ in Ioo 0 (2 * Real.pi),
        S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (sumThree ![t₃, t₁, t₂]) *
          F₂ ![t₃, t₁, t₂] := by
    intro t₁ t₂
    refine setLIntegral_congr_fun measurableSet_Ioo fun t₃ _ ↦ ?_
    have hsum : sumThree ![t₁, t₂, t₃] = sumThree ![t₃, t₁, t₂] := by
      simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; abel
    have hval : F₁ ![t₁, t₂, t₃] = F₂ ![t₃, t₁, t₂] := by
      simp only [F₁, F₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hsum, hval]
  have hlhs_swap :
      (∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
        ∫⁻ t₃ in Ioo 0 (2 * Real.pi),
          S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (sumThree ![t₁, t₂, t₃]) *
            F₁ ![t₁, t₂, t₃]) =
      ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
        ∫⁻ t₃ in Ioo 0 (2 * Real.pi),
          S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (sumThree ![t₃, t₁, t₂]) *
            F₂ ![t₃, t₁, t₂] :=
    setLIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦
      setLIntegral_congr_fun measurableSet_Ioo fun t₂ _ ↦ hswap12 t₁ t₂
  rw [hlhs_swap]
  have hsum : Measurable sumThree := by
    have heq : sumThree = fun θ ↦ circlePoint (θ 0) + circlePoint (θ 1) + circlePoint (θ 2) :=
      funext sumThree_def
    rw [heq]; fun_prop
  have hv2 : Measurable fun q : (ℝ × ℝ) × ℝ ↦ ![q.2, q.1.1, q.1.2] :=
    measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_snd
      · exact measurable_fst.comp measurable_fst
      · exact measurable_snd.comp measurable_fst
  have hm2 : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (sumThree ![q.2, q.1.1, q.1.2]) *
        F₂ ![q.2, q.1.1, q.1.2] :=
    (hindS.comp (hsum.comp hv2)).mul (hF₂_m.comp hv2)
  rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' hm2).aemeasurable]
  have hstep2 : ∀ t₂ : ℝ,
      (∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₃ in Ioo 0 (2 * Real.pi),
        S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (sumThree ![t₃, t₁, t₂]) *
          F₂ ![t₃, t₁, t₂]) =
      ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ∫⁻ t₁ in Ioo 0 (2 * Real.pi),
        S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (sumThree ![t₃, t₁, t₂]) *
          F₂ ![t₃, t₁, t₂] := by
    intro t₂
    have hv3 : Measurable fun q : ℝ × ℝ ↦ ![q.2, q.1, t₂] :=
      measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_snd
        · exact measurable_fst
        · exact measurable_const
    have hm3 : Measurable fun q : ℝ × ℝ ↦
        S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (sumThree ![q.2, q.1, t₂]) *
          F₂ ![q.2, q.1, t₂] :=
      (hindS.comp (hsum.comp hv3)).mul (hF₂_m.comp hv3)
    exact lintegral_lintegral_swap hm3.aemeasurable
  simp_rw [hstep2]
  have hv4 : Measurable fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.2, q.2, q.1.1] :=
    measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_snd.comp measurable_fst
      · exact measurable_snd
      · exact measurable_fst.comp measurable_fst
  have hm4 : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (sumThree ![q.1.2, q.2, q.1.1]) *
        F₂ ![q.1.2, q.2, q.1.1] :=
    (hindS.comp (hsum.comp hv4)).mul (hF₂_m.comp hv4)
  rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' hm4).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  have hv5 : Measurable fun q : ℝ × ℝ ↦ ![y, q.2, q.1] :=
    measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_const
      · exact measurable_snd
      · exact measurable_fst
  have hm5 : Measurable fun q : ℝ × ℝ ↦
      S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (sumThree ![y, q.2, q.1]) *
        F₂ ![y, q.2, q.1] :=
    (hindS.comp (hsum.comp hv5)).mul (hF₂_m.comp hv5)
  exact lintegral_lintegral_swap hm5.aemeasurable

/-- **Antipodal symmetrization inequality** (`arXiv:2304.02345`, Section 2, line 140):
replacing `g` by `g_# = symmetrizeAntipodal g` does not decrease
`∫ x, ‖T(g^{⊗ 3}) x‖^2`. -/
theorem integral_norm_triplePushforward_sq_le_symmetrizeAntipodal {g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg_m : Measurable g) (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ) (hg_bdd : ∀ θ, ‖g θ‖ ≤ M) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        ‖triplePushforward (fun θ ↦ g (θ 0) * g (θ 1) * g (θ 2)) x‖ ^ 2 ≤
      ∫ x : EuclideanSpace ℝ (Fin 2),
        ‖triplePushforward
          (fun θ ↦ (symmetrizeAntipodal g (θ 0) * symmetrizeAntipodal g (θ 1) *
            symmetrizeAntipodal g (θ 2) : ℂ)) x‖ ^ 2 := by
  let a : ℝ → ℝ≥0∞ := fun θ ↦ ‖g θ‖ₑ
  let b : ℝ → ℝ≥0∞ := fun θ ↦ ((a θ ^ 2 + a (θ + Real.pi) ^ 2) / 2) ^ (1 / 2 : ℝ)
  have ha_m : Measurable a := hg_m.eNorm
  have ha_per : ∀ θ, a (θ + 2 * Real.pi) = a θ := fun θ ↦ by simp [a, hg_per θ]
  have hb_m : Measurable b :=
    (((ha_m.pow_const 2).add ((ha_m.comp (measurable_id.add_const _)).pow_const 2)).div_const
      2).pow_const _
  have hb_per : ∀ θ, b (θ + 2 * Real.pi) = b θ := fun θ ↦ by
    dsimp only [b]; rw [show θ + 2 * Real.pi + Real.pi = (θ + Real.pi) + 2 * Real.pi by ring,
      ha_per θ, ha_per (θ + Real.pi)]
  have hstep1 := lintegral_triplePushforwardENNReal_sq_symm_third ha_m ha_m ha_m ha_per
  have hperm1 :
      ∫⁻ x, (triplePushforwardENNReal (fun θ ↦ a (θ 0) * a (θ 1) * b (θ 2)) x) ^ 2 =
      ∫⁻ x, (triplePushforwardENNReal (fun θ ↦ b (θ 0) * a (θ 1) * a (θ 2)) x) ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [triplePushforwardENNReal_perm_012 ha_m ha_m hb_m ha_per ha_per hb_per] with x hx
    rw [hx]
  have hstep2 := lintegral_triplePushforwardENNReal_sq_symm_third hb_m ha_m ha_m ha_per
  have hperm2 :
      ∫⁻ x, (triplePushforwardENNReal (fun θ ↦ b (θ 0) * a (θ 1) * b (θ 2)) x) ^ 2 =
      ∫⁻ x, (triplePushforwardENNReal (fun θ ↦ b (θ 0) * b (θ 1) * a (θ 2)) x) ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [triplePushforwardENNReal_perm_012 hb_m ha_m hb_m hb_per ha_per hb_per] with x hx
    rw [hx]
  have hstep3 := lintegral_triplePushforwardENNReal_sq_symm_third hb_m hb_m ha_m ha_per
  have henn_chain :
      ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ‖triplePushforward (fun θ ↦ g (θ 0) * g (θ 1) * g (θ 2)) x‖ₑ ^ 2 ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (triplePushforwardENNReal (fun θ ↦ b (θ 0) * b (θ 1) * b (θ 2)) x) ^ 2 := by
    have hdom_g : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ‖triplePushforward (fun θ ↦ g (θ 0) * g (θ 1) * g (θ 2)) x‖ₑ ^ 2 ≤
        ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          (triplePushforwardENNReal (fun θ ↦ a (θ 0) * a (θ 1) * a (θ 2)) x) ^ 2 := by
      refine lintegral_mono fun x ↦ ?_
      have hpt : ‖triplePushforward (fun θ ↦ g (θ 0) * g (θ 1) * g (θ 2)) x‖ₑ ≤
          triplePushforwardENNReal (fun θ ↦ a (θ 0) * a (θ 1) * a (θ 2)) x := by
        refine (enorm_triplePushforward_le _ x).trans_eq ?_
        rw [triplePushforwardENNReal_def]; dsimp only [a]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        split_ifs <;> simp [eNorm_mul, mul_assoc]
      exact pow_le_pow_left' hpt 2
    exact hdom_g.trans (hstep1.trans (hperm1.trans_le (hstep2.trans (hperm2.trans_le hstep3))))
  let G_sharp : (Fin 3 → ℝ) → ℂ := fun θ ↦
    (symmetrizeAntipodal g (θ 0) * symmetrizeAntipodal g (θ 1) * symmetrizeAntipodal g (θ 2) : ℂ)
  have hb_eq_enn : ∀ θ : ℝ, b θ = ENNReal.ofReal (symmetrizeAntipodal g θ) := by
    intro θ
    dsimp only [b, a]
    rw [symmetrizeAntipodal_def, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_div_of_pos zero_lt_two,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ofReal_norm, ENNReal.ofReal_ofNat]
  have hG_sharp_m : Measurable G_sharp :=
    ((Complex.measurable_ofReal.comp
        ((measurable_symmetrizeAntipodal hg_m).comp (measurable_pi_apply 0))).mul
      (Complex.measurable_ofReal.comp
        ((measurable_symmetrizeAntipodal hg_m).comp (measurable_pi_apply 1)))).mul
      (Complex.measurable_ofReal.comp
        ((measurable_symmetrizeAntipodal hg_m).comp (measurable_pi_apply 2)))
  have hG_sharp_per : IsTwoPiPeriodic3 G_sharp := by
    intro θ i; fin_cases i <;> simp [G_sharp, symmetrizeAntipodal_add_two_pi hg_per]
  have hG_sharp_bdd : ∀ θ, ‖G_sharp θ‖ ≤ M ^ 3 := fun θ ↦ by
    dsimp only [G_sharp]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (symmetrizeAntipodal_nonneg _ _),
      abs_of_nonneg (symmetrizeAntipodal_nonneg _ _),
      abs_of_nonneg (symmetrizeAntipodal_nonneg _ _)]
    calc
      symmetrizeAntipodal g (θ 0) * symmetrizeAntipodal g (θ 1) * symmetrizeAntipodal g (θ 2)
        ≤ M * M * M :=
          mul_le_mul (mul_le_mul (symmetrizeAntipodal_le_of_norm_le hM hg_bdd _)
            (symmetrizeAntipodal_le_of_norm_le hM hg_bdd _) (symmetrizeAntipodal_nonneg _ _) hM)
            (symmetrizeAntipodal_le_of_norm_le hM hg_bdd _) (symmetrizeAntipodal_nonneg _ _)
            (mul_nonneg hM hM)
      _ = M ^ 3 := by ring
  have hP_sharp := integrable_triplePushforward_of_nonneg
    (((measurable_symmetrizeAntipodal hg_m).comp (measurable_pi_apply 0) |>.mul
      ((measurable_symmetrizeAntipodal hg_m).comp (measurable_pi_apply 1))).mul
      ((measurable_symmetrizeAntipodal hg_m).comp (measurable_pi_apply 2)))
    (fun θ ↦ mul_nonneg (mul_nonneg (symmetrizeAntipodal_nonneg _ _)
      (symmetrizeAntipodal_nonneg _ _)) (symmetrizeAntipodal_nonneg _ _))
    (fun θ i ↦ by fin_cases i <;> simp [symmetrizeAntipodal_add_two_pi hg_per])
    (by
      have hle_c : ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
          ∫⁻ t₃ in Ioo 0 (2 * Real.pi),
            ENNReal.ofReal (symmetrizeAntipodal g t₁ * symmetrizeAntipodal g t₂ *
              symmetrizeAntipodal g t₃) ≤
          ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * Real.pi) *
            (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (M ^ 3))) := by
        refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (2 * Real.pi) *
            (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (M ^ 3)))
          measurableSet_Ioo fun t₁ _ ↦ ?_).trans ?_
        · refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (2 * Real.pi) *
              ENNReal.ofReal (M ^ 3))
            measurableSet_Ioo fun t₂ _ ↦ ?_).trans ?_
          · refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (M ^ 3))
              measurableSet_Ioo fun t₃ _ ↦ ?_).trans ?_
            · refine ENNReal.ofReal_le_ofReal ?_
              have h1 := symmetrizeAntipodal_le_of_norm_le hM hg_bdd t₁
              have h2 := symmetrizeAntipodal_le_of_norm_le hM hg_bdd t₂
              have h3 := symmetrizeAntipodal_le_of_norm_le hM hg_bdd t₃
              have hnn1 := symmetrizeAntipodal_nonneg g t₁
              have hnn2 := symmetrizeAntipodal_nonneg g t₂
              have hnn3 := symmetrizeAntipodal_nonneg g t₃
              calc
                symmetrizeAntipodal g t₁ * symmetrizeAntipodal g t₂ * symmetrizeAntipodal g t₃
                  ≤ M * M * M := mul_le_mul (mul_le_mul h1 h2 hnn2 hM) h3 hnn3 (mul_nonneg hM hM)
                _ = M ^ 3 := by ring
            · rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
          · rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
        · rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
      exact lt_of_le_of_lt hle_c (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))))
  have hrhs_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin 2),
      (triplePushforwardENNReal (fun θ ↦ b (θ 0) * b (θ 1) * b (θ 2)) x) ^ 2 =
      ‖triplePushforward G_sharp x‖ₑ ^ 2 := by
    filter_upwards [hP_sharp.1, triplePushforwardENNReal_one_ae_eq_rhoFormula] with x hxeq hrho_x
    have hb_push : triplePushforwardENNReal (fun θ ↦ b (θ 0) * b (θ 1) * b (θ 2)) x =
        triplePushforwardENNReal (fun θ ↦ ENNReal.ofReal
          (symmetrizeAntipodal g (θ 0) * symmetrizeAntipodal g (θ 1) *
            symmetrizeAntipodal g (θ 2))) x := by
      rw [triplePushforwardENNReal_def]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      split_ifs with hlt
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hb_eq_enn]
        have hmul_enn : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w →
            ENNReal.ofReal u * ENNReal.ofReal v * ENNReal.ofReal w =
              ENNReal.ofReal (u * v * w) := by
          intro u v w hu hv hw
          rw [← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul (mul_nonneg hu hv)]
        rw [hmul_enn _ _ _ (symmetrizeAntipodal_nonneg _ _) (symmetrizeAntipodal_nonneg _ _)
            (symmetrizeAntipodal_nonneg _ _),
          hmul_enn _ _ _ (symmetrizeAntipodal_nonneg _ _) (symmetrizeAntipodal_nonneg _ _)
            (symmetrizeAntipodal_nonneg _ _)]
      · rfl
    rw [hb_push]
    have hfin_b : triplePushforwardENNReal (fun θ ↦ ENNReal.ofReal
        (symmetrizeAntipodal g (θ 0) * symmetrizeAntipodal g (θ 1) *
          symmetrizeAntipodal g (θ 2))) x ≠ ⊤ := by
      have hle1 : triplePushforwardENNReal (fun θ ↦ ENNReal.ofReal
          (symmetrizeAntipodal g (θ 0) * symmetrizeAntipodal g (θ 1) *
            symmetrizeAntipodal g (θ 2))) x ≤
          ENNReal.ofReal (M ^ 3) * triplePushforwardENNReal (fun _ ↦ 1) x := by
        rw [triplePushforwardENNReal_def, triplePushforwardENNReal_def]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_
        split_ifs with hlt
        · set y := x - circlePoint t
          have hb1 : ENNReal.ofReal
              (symmetrizeAntipodal g (![twoCircleAngleMinus y, twoCircleAnglePlus y, t] 0) *
                symmetrizeAntipodal g (![twoCircleAngleMinus y, twoCircleAnglePlus y, t] 1) *
                symmetrizeAntipodal g (![twoCircleAngleMinus y, twoCircleAnglePlus y, t] 2)) ≤
              ENNReal.ofReal (M ^ 3) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc
              symmetrizeAntipodal g (![twoCircleAngleMinus y, twoCircleAnglePlus y, t] 0) *
                  symmetrizeAntipodal g (![twoCircleAngleMinus y, twoCircleAnglePlus y, t] 1) *
                  symmetrizeAntipodal g (![twoCircleAngleMinus y, twoCircleAnglePlus y, t] 2)
                ≤ M * M * M :=
                  mul_le_mul (mul_le_mul (symmetrizeAntipodal_le_of_norm_le hM hg_bdd _)
                    (symmetrizeAntipodal_le_of_norm_le hM hg_bdd _)
                    (symmetrizeAntipodal_nonneg _ _) hM)
                    (symmetrizeAntipodal_le_of_norm_le hM hg_bdd _)
                    (symmetrizeAntipodal_nonneg _ _) (mul_nonneg hM hM)
              _ = M ^ 3 := by ring
          have hb2 : ENNReal.ofReal
              (symmetrizeAntipodal g (![twoCircleAnglePlus y, twoCircleAngleMinus y, t] 0) *
                symmetrizeAntipodal g (![twoCircleAnglePlus y, twoCircleAngleMinus y, t] 1) *
                symmetrizeAntipodal g (![twoCircleAnglePlus y, twoCircleAngleMinus y, t] 2)) ≤
              ENNReal.ofReal (M ^ 3) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc
              symmetrizeAntipodal g (![twoCircleAnglePlus y, twoCircleAngleMinus y, t] 0) *
                  symmetrizeAntipodal g (![twoCircleAnglePlus y, twoCircleAngleMinus y, t] 1) *
                  symmetrizeAntipodal g (![twoCircleAnglePlus y, twoCircleAngleMinus y, t] 2)
                ≤ M * M * M :=
                  mul_le_mul (mul_le_mul (symmetrizeAntipodal_le_of_norm_le hM hg_bdd _)
                    (symmetrizeAntipodal_le_of_norm_le hM hg_bdd _)
                    (symmetrizeAntipodal_nonneg _ _) hM)
                    (symmetrizeAntipodal_le_of_norm_le hM hg_bdd _)
                    (symmetrizeAntipodal_nonneg _ _) (mul_nonneg hM hM)
              _ = M ^ 3 := by ring
          calc
            (ENNReal.ofReal
                  (symmetrizeAntipodal g (![twoCircleAngleMinus y, twoCircleAnglePlus y, t] 0) *
                    symmetrizeAntipodal g (![twoCircleAngleMinus y, twoCircleAnglePlus y, t] 1) *
                    symmetrizeAntipodal g (![twoCircleAngleMinus y, twoCircleAnglePlus y, t] 2)) +
                ENNReal.ofReal
                  (symmetrizeAntipodal g (![twoCircleAnglePlus y, twoCircleAngleMinus y, t] 0) *
                    symmetrizeAntipodal g (![twoCircleAnglePlus y, twoCircleAngleMinus y, t] 1) *
                    symmetrizeAntipodal g (![twoCircleAnglePlus y, twoCircleAngleMinus y, t] 2))) *
              ENNReal.ofReal (twoCircleJacobian y)⁻¹
              ≤ (ENNReal.ofReal (M ^ 3) + ENNReal.ofReal (M ^ 3)) *
                  ENNReal.ofReal (twoCircleJacobian y)⁻¹ :=
                mul_le_mul_of_nonneg_right (add_le_add hb1 hb2) zero_le
            _ = ENNReal.ofReal (M ^ 3) *
                  (((1 : ℝ≥0∞) + 1) * ENNReal.ofReal (twoCircleJacobian y)⁻¹) := by ring
        · simp
      rw [hrho_x, ← ENNReal.ofReal_mul (by positivity)] at hle1
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle1
    have hG_eq : G_sharp = fun θ ↦
        ↑((((symmetrizeAntipodal g ∘ fun f : Fin 3 → ℝ ↦ f 0) *
          (symmetrizeAntipodal g ∘ fun f : Fin 3 → ℝ ↦ f 1)) *
          (symmetrizeAntipodal g ∘ fun f : Fin 3 → ℝ ↦ f 2)) θ) := by
      ext θ; simp only [G_sharp, Pi.mul_apply, Function.comp_apply, Complex.ofReal_mul]
    have hG_x : triplePushforward G_sharp x =
        ((triplePushforwardENNReal (fun θ ↦ ENNReal.ofReal
          (symmetrizeAntipodal g (θ 0) * symmetrizeAntipodal g (θ 1) *
            symmetrizeAntipodal g (θ 2))) x).toReal : ℂ) := by
      rw [hG_eq]; exact hxeq
    rw [hG_x, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin_b]
  rw [lintegral_congr_ae hrhs_ae] at henn_chain
  let G0 : (Fin 3 → ℝ) → ℂ := fun θ ↦ g (θ 0) * g (θ 1) * g (θ 2)
  have hG0_m : Measurable G0 :=
    ((hg_m.comp (measurable_pi_apply 0)).mul (hg_m.comp (measurable_pi_apply 1))).mul
      (hg_m.comp (measurable_pi_apply 2))
  have hG0_per : IsTwoPiPeriodic3 G0 := fun θ i ↦ by fin_cases i <;> simp [G0, hg_per]
  have hG0_bdd : ∀ θ, ‖G0 θ‖ ≤ M ^ 3 := fun θ ↦ by
    dsimp only [G0]; rw [norm_mul, norm_mul]
    calc
      ‖g (θ 0)‖ * ‖g (θ 1)‖ * ‖g (θ 2)‖ ≤ M * M * M :=
        mul_le_mul (mul_le_mul (hg_bdd _) (hg_bdd _) (norm_nonneg _) hM)
          (hg_bdd _) (norm_nonneg _) (mul_nonneg hM hM)
      _ = M ^ 3 := by ring
  obtain ⟨hTG0_int, hTG0_L2⟩ :=
    integrable_and_memLp_triplePushforward_of_bdd (by positivity) hG0_m hG0_per hG0_bdd
  obtain ⟨hTGs_int, hTGs_L2⟩ :=
    integrable_and_memLp_triplePushforward_of_bdd
      (by positivity) hG_sharp_m hG_sharp_per hG_sharp_bdd
  have hsq0_int :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖triplePushforward G0 x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hTG0_int.1).mp hTG0_L2
  have hsqs_int :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖triplePushforward G_sharp x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hTGs_int.1).mp hTGs_L2
  have hof0 := ofReal_integral_eq_lintegral_ofReal hsq0_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hofs := ofReal_integral_eq_lintegral_ofReal hsqs_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hconv_enn : ∀ (F : EuclideanSpace ℝ (Fin 2) → ℂ),
      (fun x ↦ ENNReal.ofReal (‖F x‖ ^ 2)) = fun x ↦ ‖F x‖ₑ ^ 2 := fun F ↦ by
    ext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hconv_enn] at hof0 hofs
  change ∫⁻ x, ‖triplePushforward G0 x‖ₑ ^ 2 ≤
    ∫⁻ x, ‖triplePushforward G_sharp x‖ₑ ^ 2 at henn_chain
  rw [← hof0, ← hofs] at henn_chain
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp henn_chain

end Papers.arxiv_2304_02345
