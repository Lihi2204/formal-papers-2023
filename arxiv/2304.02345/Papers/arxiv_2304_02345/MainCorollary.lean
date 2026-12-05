module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.LocalizedStep5

/-!
# Corollary 3: Sharp Fourier Extension for Localized Functions

Complete formalization of Corollary 3 (`\label{cor main}`, Section 1, lines 95–105, and
Section 2, lines 135–145) of Lars Becker, *Sharp Fourier extension for functions with localized
support on the circle* (`arXiv:2304.02345`):

1. **Bounded Corollary 3** (`main_corollary_bounded_pow_six`, `main_corollary_bounded`):
   combining antipodal symmetrization `g_#`, Theorem 2 (`main_theorem_of_le`), Foschi's Laplacian
   identity (`quadraticQ_ofReal_antipodal_tensorCube_eq`), and localized Step 5
   (`localized_step5_ineq`) gives
   `‖E g‖_{L⁶(ℝ²)} / ‖g‖_{L²(0, 2π)} ≤ ‖E 1‖_{L⁶(ℝ²)} / ‖1‖_{L²(0, 2π)}`
   for every bounded measurable `2π`-periodic `g : ℝ → ℂ` supported in `(-ε', ε') + π ℤ`
   (`ε' = √(3 / 8) ε`, `0 < ε ≤ 1 / 20`).
2. **Full `L²` Corollary 3** (`main_corollary_of_le_pow_six`,
   `main_corollary_of_le`, `main_corollary`):
   truncating `g_N(θ) = if ‖g(θ)‖ ≤ N then g(θ) else 0` and passing to `N → ∞` via dominated
   convergence and Fatou's lemma yields Corollary 3 for all `g ∈ L²(0, 2π)` supported in
   `(-ε', ε') + π ℤ`.
3. **Rotated interval corollary and sharpness** (`main_corollary_interval`,
   `extensionRatio_const_eq`):
   rotation symmetry extends Corollary 3 to functions supported in `(θ₀ - ε', θ₀ + ε') + π ℤ`
   for any `θ₀ : ℝ`, and scale invariance holds at nonzero constants `c · 1`.

## Main declarations

- `Papers.arxiv_2304_02345.main_corollary_bounded_pow_six`
- `Papers.arxiv_2304_02345.main_corollary_bounded`
- `Papers.arxiv_2304_02345.main_corollary_of_le_pow_six`
- `Papers.arxiv_2304_02345.main_corollary_of_le`
- `Papers.arxiv_2304_02345.main_corollary`
- `Papers.arxiv_2304_02345.main_corollary_interval`
- `Papers.arxiv_2304_02345.extensionRatio_const_eq`

## Source correspondence

In `main.tex`:
- Section 1 (`\label{cor main}`, lines 95–105): `main_corollary`, `main_corollary_of_le`,
  `main_corollary_interval`, `extensionRatio_const_eq`.
- Section 2 (lines 135–145): `main_corollary_bounded_pow_six`, `main_corollary_bounded`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2304_02345

/-! ### 1. Sharpness and Bounded Case of Corollary 3 -/

private lemma rpow_six_ratio_le {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C)
    (hD : 0 < D) (h : A ≤ (B / D) ^ 3 * C) :
    A ^ ((1 : ℝ) / 6) / B ^ ((1 : ℝ) / 2) ≤ C ^ ((1 : ℝ) / 6) / D ^ ((1 : ℝ) / 2) := by
  have h1 : A ^ ((1 : ℝ) / 6) ≤ ((B / D) ^ 3 * C) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow hA h (by norm_num)
  rw [Real.mul_rpow (by positivity) hC, ← Real.rpow_natCast (B / D) 3,
    ← Real.rpow_mul (by positivity)] at h1
  have h36 : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 6) = (1 : ℝ) / 2 := by norm_num
  rw [h36, Real.div_rpow hB.le hD.le] at h1
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hB _) (Real.rpow_pos_of_pos hD _)]
  calc
    A ^ ((1 : ℝ) / 6) * D ^ ((1 : ℝ) / 2)
      ≤ (B ^ ((1 : ℝ) / 2) / D ^ ((1 : ℝ) / 2) * C ^ ((1 : ℝ) / 6)) * D ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hD.le _)
    _ = C ^ ((1 : ℝ) / 6) * B ^ ((1 : ℝ) / 2) := by
        field_simp [(Real.rpow_pos_of_pos hD _).ne']

private lemma eLpNorm_toReal_eq_rpow_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} {n : ℕ} (hn : n ≠ 0) (hf_m : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun x ↦ ‖f x‖ ^ n) μ) :
    (eLpNorm f n μ).toReal = (∫ x, ‖f x‖ ^ n ∂μ) ^ ((1 : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnetop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  rw [eLpNorm_eq_eLpNorm' hne0 hnetop hf_m, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_natCast]
  have hpt : (fun a : α ↦ ‖f a‖ₑ ^ (n : ℝ)) = fun a ↦ ENNReal.ofReal (‖f a‖ ^ n) := by
    ext a
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hn_pos.le,
      Real.rpow_natCast]
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) n),
    ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) n)]

private lemma integral_symmetrizeAntipodal_sq_eq {g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg_m : Measurable g) (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (hg_bdd : ∀ θ, ‖g θ‖ ≤ M) :
    (∫ θ in Ioo 0 (2 * Real.pi), symmetrizeAntipodal g θ ^ 2) =
      ∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2 := by
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have he := eLpNorm_symmetrizeAntipodal_two_eq hg_m hg_per
  have hm_s : Measurable (fun θ ↦ (symmetrizeAntipodal g θ : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_symmetrizeAntipodal hg_m)
  have hs_sq_int : Integrable (fun θ ↦ ‖(symmetrizeAntipodal g θ : ℂ)‖ ^ 2)
      (volume.restrict (Ioo 0 (2 * Real.pi))) :=
    (memLp_two_iff_integrable_sq_norm hm_s.aestronglyMeasurable).mp
      (MemLp.of_bound hm_s.aestronglyMeasurable M (ae_of_all _ fun θ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (symmetrizeAntipodal_nonneg g θ)]
        exact symmetrizeAntipodal_le_of_norm_le hM hg_bdd θ))
  have hg_sq_int : Integrable (fun θ ↦ ‖g θ‖ ^ 2)
      (volume.restrict (Ioo 0 (2 * Real.pi))) :=
    (memLp_two_iff_integrable_sq_norm hg_m.aestronglyMeasurable).mp
      (MemLp.of_bound hg_m.aestronglyMeasurable M (ae_of_all _ hg_bdd))
  have he_toReal := congrArg ENNReal.toReal he
  have h_s2 := eLpNorm_toReal_eq_rpow_integral (n := 2) (by norm_num)
    hm_s.aestronglyMeasurable hs_sq_int
  have h_g2 := eLpNorm_toReal_eq_rpow_integral (n := 2) (by norm_num)
    hg_m.aestronglyMeasurable hg_sq_int
  norm_num at h_s2 h_g2
  rw [h_s2, h_g2] at he_toReal
  have hsq := congrArg (fun r : ℝ ↦ r ^ 2) he_toReal
  have hs_nn : 0 ≤ ∫ θ in Ioo 0 (2 * Real.pi), symmetrizeAntipodal g θ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hg_nn : 0 ≤ ∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_nn,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hg_nn] at hsq
  have h22 : ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [h22, Real.rpow_one, Real.rpow_one] at hsq
  exact hsq

private lemma integrable_circleExtension_pow_six_of_bdd {g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg_m : Measurable g) (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (hg_bdd : ∀ θ, ‖g θ‖ ≤ M) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖circleExtension g ξ‖ ^ 6) volume := by
  let G : (Fin 3 → ℝ) → ℂ := fun θ ↦ g (θ 0) * g (θ 1) * g (θ 2)
  have hG_m : Measurable G :=
    ((hg_m.comp (measurable_pi_apply 0)).mul (hg_m.comp (measurable_pi_apply 1))).mul
      (hg_m.comp (measurable_pi_apply 2))
  have hG_per : IsTwoPiPeriodic3 G := fun θ i ↦ by fin_cases i <;> simp [G, hg_per]
  have hG_bdd : ∀ θ : Fin 3 → ℝ, ‖G θ‖ ≤ M ^ 3 := fun θ ↦ by
    dsimp only [G]; rw [norm_mul, norm_mul]
    calc
      ‖g (θ 0)‖ * ‖g (θ 1)‖ * ‖g (θ 2)‖ ≤ M * M * M :=
        mul_le_mul (mul_le_mul (hg_bdd _) (hg_bdd _) (norm_nonneg _) hM)
          (hg_bdd _) (norm_nonneg _) (mul_nonneg hM hM)
      _ = M ^ 3 := by ring
  obtain ⟨hT_int, hT_L2⟩ :=
    integrable_and_memLp_triplePushforward_of_bdd (pow_nonneg hM 3) hG_m hG_per hG_bdd
  have hF_L2 := hT_int.memLp_bochnerFourier_two hT_L2
  have hF_sq : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖bochnerFourier (triplePushforward G) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF_L2.aestronglyMeasurable).mp hF_L2
  have hbf : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ‖circleExtension g ξ‖ ^ 6 =
        (2 * Real.pi) ^ 2 * ‖bochnerFourier (triplePushforward G) ξ‖ ^ 2 := by
    intro ξ
    rw [bochnerFourier_def]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simp [finrank_euclideanSpace]
    rw [hfin]
    have hcoeff : ((2 * Real.pi) ^ (-(2 : ℕ) / 2 : ℝ) : ℝ) = (2 * Real.pi)⁻¹ := by
      rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [hcoeff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
    have hint_eq : (∫ x : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • triplePushforward G x) =
        (circleExtension g ξ) ^ 3 := by
      have hsmul : (∫ x : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • triplePushforward G x) =
          ∫ x : EuclideanSpace ℝ (Fin 2),
            Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * triplePushforward G x := by
        refine integral_congr_ae (.of_forall fun _ ↦ smul_eq_mul _ _)
      rw [hsmul]
      have hpush := integral_mul_triplePushforward_eq (Ψ := fun x ↦
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) zero_le_one
        (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            (continuous_id.inner continuous_const).measurable).neg.mul measurable_const))
        (fun x ↦ by
          rw [show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I =
              ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I])
        (pow_nonneg hM 3) hG_m hG_per hG_bdd
      rw [hpush]
      have hpt : ∀ t₁ t₂ t₃ : ℝ,
          Complex.exp (-(⟪sumThree ![t₁, t₂, t₃], ξ⟫_ℝ : ℂ) * Complex.I) * G ![t₁, t₂, t₃] =
          (g t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
          ((g t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
          (g t₃ * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)))) := by
        intro t₁ t₂ t₃
        have hinner : ⟪sumThree ![t₁, t₂, t₃], ξ⟫_ℝ =
            ⟪circlePoint t₁, ξ⟫_ℝ + ⟪circlePoint t₂, ξ⟫_ℝ + ⟪circlePoint t₃, ξ⟫_ℝ := by
          simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            inner_add_left]
        rw [hinner,
          show -((⟪circlePoint t₁, ξ⟫_ℝ + ⟪circlePoint t₂, ξ⟫_ℝ +
              ⟪circlePoint t₃, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I =
            (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ)) +
            (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ)) +
            (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)) by push_cast; ring,
          Complex.exp_add, Complex.exp_add]
        dsimp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have hrew : (∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
          ∫ t₃ in Ioo 0 (2 * Real.pi),
            Complex.exp (-(⟪sumThree ![t₁, t₂, t₃], ξ⟫_ℝ : ℂ) * Complex.I) * G ![t₁, t₂, t₃]) =
          ∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
            ∫ t₃ in Ioo 0 (2 * Real.pi),
              (g t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
              ((g t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
              (g t₃ * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ)))) :=
        setIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦
          setIntegral_congr_fun measurableSet_Ioo fun t₂ _ ↦
            setIntegral_congr_fun measurableSet_Ioo fun t₃ _ ↦ hpt t₁ t₂ t₃
      rw [hrew]
      have h3 : ∀ t₁ t₂ : ℝ,
          (∫ t₃ in Ioo 0 (2 * Real.pi),
            (g t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((g t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            (g t₃ * Complex.exp (-Complex.I * (⟪circlePoint t₃, ξ⟫_ℝ : ℂ))))) =
          (g t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
          ((g t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
          circleExtension g ξ) := fun t₁ t₂ ↦ by
        rw [integral_const_mul, integral_const_mul, ← circleExtension_def]
      have h2 : ∀ t₁ : ℝ,
          (∫ t₂ in Ioo 0 (2 * Real.pi),
            (g t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
            ((g t₂ * Complex.exp (-Complex.I * (⟪circlePoint t₂, ξ⟫_ℝ : ℂ))) *
            circleExtension g ξ)) =
          (g t₁ * Complex.exp (-Complex.I * (⟪circlePoint t₁, ξ⟫_ℝ : ℂ))) *
          (circleExtension g ξ * circleExtension g ξ) := fun t₁ ↦ by
        rw [integral_const_mul, integral_mul_const, ← circleExtension_def]
      simp_rw [h3, h2]
      rw [integral_mul_const, ← circleExtension_def]
      ring
    rw [hint_eq, norm_pow]
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [hpi]
  rw [show (fun ξ ↦ ‖circleExtension g ξ‖ ^ 6) =
      fun ξ ↦ (2 * Real.pi) ^ 2 * ‖bochnerFourier (triplePushforward G) ξ‖ ^ 2 from
    funext hbf]
  exact hF_sq.const_mul _

private lemma continuous_circleExtension_of_integrableOn {g : ℝ → ℂ}
    (hg_int : IntegrableOn g (Ioo 0 (2 * Real.pi)) volume) :
    Continuous (circleExtension g) := by
  have hdef : circleExtension g = fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ∫ θ in Ioo 0 (2 * Real.pi), g θ * Complex.exp (-Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ)) :=
    funext (circleExtension_def g)
  rw [hdef]
  refine continuous_of_dominated (bound := fun θ : ℝ ↦ ‖g θ‖)
    (fun ξ ↦ (hg_int.1.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (continuous_circlePoint.inner continuous_const).measurable))).aestronglyMeasurable))
    (fun ξ ↦ ae_of_all _ fun θ ↦ by
      rw [norm_mul,
        show -Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ) =
          ((-⟪circlePoint θ, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])
    hg_int.norm
    (ae_of_all _ fun θ ↦ continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))))

private lemma rotE2_measurePreserving (θ₀ : ℝ) :
    MeasurePreserving (rotE2 θ₀) volume volume := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := rotE2 θ₀
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [rotE2_apply_zero, rotE2_apply_one] <;> ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp [rotE2_apply_zero, rotE2_apply_one] <;> ring
      invFun := rotE2 (-θ₀)
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, rotE2_apply_zero, rotE2_apply_one,
            Real.cos_neg, Real.sin_neg]
          linear_combination x 0 * Real.cos_sq_add_sin_sq θ₀
        · simp only [Fin.mk_one, Fin.isValue, rotE2_apply_zero, rotE2_apply_one,
            Real.cos_neg, Real.sin_neg]
          linear_combination x 1 * Real.cos_sq_add_sin_sq θ₀
      right_inv := fun x ↦ by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, rotE2_apply_zero, rotE2_apply_one,
            Real.cos_neg, Real.sin_neg]
          linear_combination x 0 * Real.cos_sq_add_sin_sq θ₀
        · simp only [Fin.mk_one, Fin.isValue, rotE2_apply_zero, rotE2_apply_one,
            Real.cos_neg, Real.sin_neg]
          linear_combination x 1 * Real.cos_sq_add_sin_sq θ₀ }
  let L_iso : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ⟨L, fun x ↦ by
      have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          rotE2_apply_zero, rotE2_apply_one]
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ₀
      nlinarith [norm_nonneg (L x), norm_nonneg x]⟩
  exact L_iso.measurePreserving

/-- Sixth-power form of Corollary 3 for bounded measurable `2π`-periodic `g : ℝ → ℂ`. -/
theorem main_corollary_bounded_pow_six {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg_m : Measurable g) (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (hg_bdd : ∀ θ, ‖g θ‖ ≤ M)
    (hg_supp : ∀ θ, (¬ ∃ k : ℤ, |θ - (k : ℝ) * Real.pi| < epsilonPrime ε) → g θ = 0) :
    (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension g ξ‖ ^ 6) ≤
      ((∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2) / (2 * Real.pi)) ^ 3 *
        ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension (fun _ ↦ 1) ξ‖ ^ 6 := by
  let u : ℝ → ℝ := symmetrizeAntipodal g
  have hu_m : Measurable u := measurable_symmetrizeAntipodal hg_m
  have hu_nn : ∀ θ, 0 ≤ u θ := symmetrizeAntipodal_nonneg g
  have hu_anti : ∀ θ, u (θ + Real.pi) = u θ := symmetrizeAntipodal_add_pi hg_per
  have hu_per : ∀ θ, u (θ + 2 * Real.pi) = u θ := symmetrizeAntipodal_add_two_pi hg_per
  have hu_bdd : ∀ θ, |u θ| ≤ M := fun θ ↦ by
    rw [abs_of_nonneg (hu_nn θ)]
    exact symmetrizeAntipodal_le_of_norm_le hM hg_bdd θ
  have hu_supp : ∀ θ, (¬ ∃ k : ℤ, |θ - (k : ℝ) * Real.pi| < epsilonPrime ε) → u θ = 0 := by
    intro θ hnot
    exact symmetrizeAntipodal_eq_zero_of_support
      (fun t ht ↦ hg_supp t (not_exists.mpr fun k hlt ↦ (ht k).not_gt hlt))
      θ (fun k ↦ le_of_not_gt fun hlt ↦ hnot ⟨k, hlt⟩)
  let U3 : (Fin 3 → ℝ) → ℂ := fun θ ↦ ((u (θ 0) * u (θ 1) * u (θ 2) : ℝ) : ℂ)
  -- 1. `U3 ∈ subspaceVeps ε`, so `0 ≤ quadraticQ U3` by Theorem 2 (`main_theorem_of_le`)
  have hU3_mem : U3 ∈ subspaceVeps ε := by
    refine ⟨fun _ ↦ Complex.ofReal_im _, ?_, ?_, ?_⟩
    · intro θ i
      dsimp only [U3]
      fin_cases i <;> simp [hu_anti]
    · intro θ hnot
      dsimp only [U3]
      by_contra hne
      have hreal_ne : u (θ 0) * u (θ 1) * u (θ 2) ≠ 0 := fun hz ↦ hne (congrArg ((↑) : ℝ → ℂ) hz)
      have h0 : u (θ 0) ≠ 0 := fun hz ↦ hreal_ne (by simp [hz])
      have h1 : u (θ 1) ≠ 0 := fun hz ↦ hreal_ne (by simp [hz])
      have h2 : u (θ 2) ≠ 0 := fun hz ↦ hreal_ne (by simp [hz])
      have hcoord : ∀ i : Fin 3, ∃ k : ℤ,
          |θ i - (k : ℝ) * Real.pi| < Real.sqrt (3 / 8) * ε := by
        intro i
        have hi : u (θ i) ≠ 0 := by fin_cases i <;> assumption
        by_contra hnot_i
        exact hi (hu_supp (θ i) (by simpa [epsilonPrime_def] using hnot_i))
      exact hnot (mem_periodicCylinder_of_coord_nhds hε0 hcoord)
    · have : IsFiniteMeasure (volume.restrict cube2Pi3) := ⟨by
        rw [Measure.restrict_apply_univ, cube2Pi3_def, volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ by
          rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top⟩
      have hU3_eq' : U3 = fun θ : Fin 3 → ℝ ↦ ((u (θ 0) * u (θ 1) * u (θ 2) : ℝ) : ℂ) := rfl
      refine MemLp.of_bound (Complex.measurable_ofReal.comp
        (((hu_m.comp (measurable_pi_apply 0)).mul (hu_m.comp (measurable_pi_apply 1))).mul
          (hu_m.comp (measurable_pi_apply 2)))).aestronglyMeasurable
        (M ^ 3) (ae_of_all _ fun θ ↦ ?_)
      dsimp only [U3]
      rw [Complex.norm_real]
      calc
        |u (θ 0) * u (θ 1) * u (θ 2)| = |u (θ 0)| * |u (θ 1)| * |u (θ 2)| := by
          rw [abs_mul, abs_mul]
        _ ≤ M * M * M :=
          mul_le_mul (mul_le_mul (hu_bdd _) (hu_bdd _) (abs_nonneg _) hM)
            (hu_bdd _) (abs_nonneg _) (mul_nonneg hM hM)
        _ = M ^ 3 := by ring
  have hQ_nn : 0 ≤ quadraticQ U3 := main_theorem_of_le hε hU3_mem
  -- 2. Apply Foschi's identity (`quadraticQ_ofReal_antipodal_tensorCube_eq`) to `U3` and to `1`
  have hQ_U3 := quadraticQ_ofReal_antipodal_tensorCube_eq hM hu_m hu_per hu_anti hu_bdd
  have hQ_one := quadraticQ_ofReal_antipodal_tensorCube_eq (u := fun _ : ℝ ↦ (1 : ℝ)) zero_le_one
    measurable_const (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by norm_num)
  have h1_cube : (fun _ : Fin 3 → ℝ ↦ ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) =
      fun _ ↦ (1 : ℂ) := by ext; simp
  rw [h1_cube, quadraticQ_const 1] at hQ_one
  have h1_wt : (∫ θ in cube2Pi3,
      radialKernelWeight ‖sumThree θ‖ * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) =
      ∫ θ in cube2Pi3, radialKernelWeight ‖sumThree θ‖ := by
    refine setIntegral_congr_fun measurableSet_cube2Pi3 fun _ _ ↦ by ring
  rw [h1_wt] at hQ_one
  -- 3. Apply localized Step 5 (`localized_step5_ineq`) to `h := fun θ ↦ u θ ^ 2`
  have hstep5 := localized_step5_ineq hε0.le hε (h := fun θ ↦ u θ ^ 2) (M := M ^ 2) (sq_nonneg M)
    (hu_m.pow_const 2) (fun _ ↦ sq_nonneg _)
    (fun θ ↦ by rw [hu_anti θ])
    (fun θ ↦ by
      have h1 := hu_bdd θ
      rw [abs_of_nonneg (hu_nn θ)] at h1
      nlinarith [hu_nn θ])
    (fun θ hnot ↦ by simp [hu_supp θ hnot])
  have hL2_eq : (∫ θ in Ioo 0 (2 * Real.pi), u θ ^ 2) =
      ∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2 :=
    integral_symmetrizeAntipodal_sq_eq hM hg_m hg_per hg_bdd
  rw [hL2_eq] at hstep5
  -- 4. Combine `hQ_nn`, `hQ_U3`, `hstep5`, `hQ_one` with Plancherel & antipodal symmetrization
  have hU3_eq : (fun θ : Fin 3 → ℝ ↦ (u (θ 0) : ℂ) * (u (θ 1) : ℂ) * (u (θ 2) : ℂ)) = U3 := by
    ext θ; simp [U3]
  rw [hU3_eq] at hQ_U3
  have hT_ineq : (4 / 5 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2) ≤
      ((∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2) / (2 * Real.pi)) ^ 3 *
        ((4 / 5 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 2),
          (triplePushforward (fun _ ↦ (1 : ℂ)) x).re ^ 2) := by
    have hK1_eq : (∫ θ in cube2Pi3, radialKernelWeight ‖sumThree θ‖) =
        (4 / 5 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 2),
          (triplePushforward (fun _ ↦ (1 : ℂ)) x).re ^ 2 := by linarith [hQ_one]
    have hKU_le : (4 / 5 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2 ≤
        ∫ θ in cube2Pi3,
          radialKernelWeight ‖sumThree θ‖ * u (θ 0) ^ 2 * u (θ 1) ^ 2 * u (θ 2) ^ 2 := by
      linarith [hQ_nn, hQ_U3]
    exact hKU_le.trans (hstep5.trans_eq (by rw [hK1_eq]))
  have hpl_g := integral_norm_circleExtension_pow_six_eq hM hg_m hg_per hg_bdd
  have hpl_1 := integral_norm_circleExtension_pow_six_eq (g := fun _ : ℝ ↦ (1 : ℂ)) zero_le_one
    measurable_const (fun _ ↦ rfl) (fun _ ↦ by norm_num)
  have hsym := integral_norm_triplePushforward_sq_le_symmetrizeAntipodal hM hg_m hg_per hg_bdd
  have hre_U3 : (∫ x : EuclideanSpace ℝ (Fin 2), ‖triplePushforward U3 x‖ ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2 := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have him0 : (triplePushforward U3 x).im = 0 := by
      rw [triplePushforward_def]
      have hcongr : (∫ t in Ioo 0 (2 * Real.pi),
          if ‖x - circlePoint t‖ < 2 then
            let y := x - circlePoint t
            (U3 ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] +
              U3 ![twoCircleAnglePlus y, twoCircleAngleMinus y, t]) *
              ((twoCircleJacobian y)⁻¹ : ℝ)
          else 0) =
          ∫ t in Ioo 0 (2 * Real.pi), Complex.ofRealCLM (if ‖x - circlePoint t‖ < 2 then
            let y := x - circlePoint t
            (u (twoCircleAngleMinus y) * u (twoCircleAnglePlus y) * u t +
              u (twoCircleAnglePlus y) * u (twoCircleAngleMinus y) * u t) *
              (twoCircleJacobian y)⁻¹
          else 0) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
        split_ifs <;> simp [U3]
      rw [hcongr]
      by_cases hint : IntegrableOn (fun t : ℝ ↦ if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (u (twoCircleAngleMinus y) * u (twoCircleAnglePlus y) * u t +
            u (twoCircleAnglePlus y) * u (twoCircleAngleMinus y) * u t) *
            (twoCircleJacobian y)⁻¹
        else 0) (Ioo 0 (2 * Real.pi)) volume
      · rw [Complex.ofRealCLM.integral_comp_comm hint]; simp
      · have hint2 : ¬ IntegrableOn (fun t : ℝ ↦ Complex.ofRealCLM (if ‖x - circlePoint t‖ < 2 then
            let y := x - circlePoint t
            (u (twoCircleAngleMinus y) * u (twoCircleAnglePlus y) * u t +
              u (twoCircleAnglePlus y) * u (twoCircleAngleMinus y) * u t) *
              (twoCircleJacobian y)⁻¹
          else 0)) (Ioo 0 (2 * Real.pi)) volume := by
          intro h2
          refine hint ((Complex.reCLM.integrable_comp h2).congr (ae_of_all _ fun _ ↦ by simp))
        have hzu : (∫ t in Ioo 0 (2 * Real.pi),
            Complex.ofRealCLM (if ‖x - circlePoint t‖ < 2 then
              let y := x - circlePoint t
              (u (twoCircleAngleMinus y) * u (twoCircleAnglePlus y) * u t +
                u (twoCircleAnglePlus y) * u (twoCircleAngleMinus y) * u t) *
                (twoCircleJacobian y)⁻¹
            else 0)) = 0 := integral_undef hint2
        rw [hzu]; simp
    dsimp only
    rw [Complex.sq_norm, Complex.normSq_apply, him0]; ring
  have hre_1 : (∫ x : EuclideanSpace ℝ (Fin 2), ‖triplePushforward (fun _ ↦ (1 : ℂ)) x‖ ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward (fun _ ↦ (1 : ℂ)) x).re ^ 2 := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have him0 : (triplePushforward (fun _ ↦ (1 : ℂ)) x).im = 0 := by
      rw [triplePushforward_def]
      have hcongr : (∫ t in Ioo 0 (2 * Real.pi),
          if ‖x - circlePoint t‖ < 2 then
            let y := x - circlePoint t
            ((1 : ℂ) + 1) * ((twoCircleJacobian y)⁻¹ : ℝ)
          else 0) =
          ∫ t in Ioo 0 (2 * Real.pi), Complex.ofRealCLM (if ‖x - circlePoint t‖ < 2 then
            let y := x - circlePoint t
            (1 + 1) * (twoCircleJacobian y)⁻¹
          else 0) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
        split_ifs <;> simp
      rw [hcongr]
      by_cases hint : IntegrableOn (fun t : ℝ ↦ if ‖x - circlePoint t‖ < 2 then
          let y := x - circlePoint t
          (1 + 1) * (twoCircleJacobian y)⁻¹
        else 0) (Ioo 0 (2 * Real.pi)) volume
      · rw [Complex.ofRealCLM.integral_comp_comm hint]; simp
      · have hint2 : ¬ IntegrableOn (fun t : ℝ ↦ Complex.ofRealCLM (if ‖x - circlePoint t‖ < 2 then
            let y := x - circlePoint t
            (1 + 1) * (twoCircleJacobian y)⁻¹
          else 0)) (Ioo 0 (2 * Real.pi)) volume := by
          intro h2
          refine hint ((Complex.reCLM.integrable_comp h2).congr (ae_of_all _ fun _ ↦ by simp))
        have hzu : (∫ t in Ioo 0 (2 * Real.pi),
            Complex.ofRealCLM (if ‖x - circlePoint t‖ < 2 then
              let y := x - circlePoint t
              (1 + 1) * (twoCircleJacobian y)⁻¹
            else 0)) = 0 := integral_undef hint2
        rw [hzu]; simp
    dsimp only
    rw [Complex.sq_norm, Complex.normSq_apply, him0]; ring
  have h1_prod : (fun _ : Fin 3 → ℝ ↦ (1 : ℂ) * 1 * 1) = fun _ ↦ (1 : ℂ) := by ext; simp
  rw [h1_prod, hre_1] at hpl_1
  have hsym' : (∫ x : EuclideanSpace ℝ (Fin 2),
      ‖triplePushforward (fun θ ↦ g (θ 0) * g (θ 1) * g (θ 2)) x‖ ^ 2) ≤
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖triplePushforward U3 x‖ ^ 2 := by
    have hU3_mul : (fun θ : Fin 3 → ℝ ↦ (u (θ 0) : ℂ) * (u (θ 1) : ℂ) * (u (θ 2) : ℂ)) = U3 :=
      hU3_eq
    simpa only [u, ← hU3_mul] using hsym
  rw [hre_U3] at hsym'
  have hpi2_pos : 0 < (2 * Real.pi) ^ 2 := by positivity
  calc
    (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension g ξ‖ ^ 6)
      = (2 * Real.pi) ^ 2 *
          ∫ x : EuclideanSpace ℝ (Fin 2),
            ‖triplePushforward (fun θ ↦ g (θ 0) * g (θ 1) * g (θ 2)) x‖ ^ 2 := hpl_g
    _ ≤ (2 * Real.pi) ^ 2 *
          ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2 :=
        mul_le_mul_of_nonneg_left hsym' hpi2_pos.le
    _ = ((2 * Real.pi) ^ 2 * (5 / 4 : ℝ)) *
          ((4 / 5 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 2), (triplePushforward U3 x).re ^ 2) := by ring
    _ ≤ ((2 * Real.pi) ^ 2 * (5 / 4 : ℝ)) *
          (((∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2) / (2 * Real.pi)) ^ 3 *
            ((4 / 5 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 2),
              (triplePushforward (fun _ ↦ (1 : ℂ)) x).re ^ 2)) :=
        mul_le_mul_of_nonneg_left hT_ineq (by positivity)
    _ = ((∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2) / (2 * Real.pi)) ^ 3 *
          ((2 * Real.pi) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2),
            (triplePushforward (fun _ ↦ (1 : ℂ)) x).re ^ 2) := by ring
    _ = ((∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2) / (2 * Real.pi)) ^ 3 *
          ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension (fun _ ↦ 1) ξ‖ ^ 6 := by
        rw [← hpl_1]

/-- Ratio form of Corollary 3 for nonzero bounded measurable `2π`-periodic `g : ℝ → ℂ`. -/
theorem main_corollary_bounded {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg_m : Measurable g) (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (hg_bdd : ∀ θ, ‖g θ‖ ≤ M)
    (hg_supp : ∀ θ, (¬ ∃ k : ℤ, |θ - (k : ℝ) * Real.pi| < epsilonPrime ε) → g θ = 0)
    (hg_nz : 0 < ∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2) :
    extensionRatio g ≤ extensionRatio (fun _ ↦ 1) := by
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hg_sq_int : Integrable (fun θ ↦ ‖g θ‖ ^ 2) (volume.restrict (Ioo 0 (2 * Real.pi))) := by
    have hL2 : MemLp g 2 (volume.restrict (Ioo 0 (2 * Real.pi))) :=
      MemLp.of_bound hg_m.aestronglyMeasurable M (ae_of_all _ hg_bdd)
    exact (memLp_two_iff_integrable_sq_norm hg_m.aestronglyMeasurable).mp hL2
  have h1_sq_int :
      Integrable (fun θ ↦ ‖(1 : ℂ)‖ ^ 2) (volume.restrict (Ioo 0 (2 * Real.pi))) := by
    simp
  have hg_ce_int :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖circleExtension g ξ‖ ^ 6) volume :=
    integrable_circleExtension_pow_six_of_bdd hM hg_m hg_per hg_bdd
  have h1_ce_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖circleExtension (fun _ ↦ 1) ξ‖ ^ 6) volume :=
    integrable_circleExtension_pow_six_of_bdd zero_le_one measurable_const
      (fun _ ↦ rfl) (fun _ ↦ by norm_num)
  have hg_ce_c : Continuous (circleExtension g) :=
    continuous_circleExtension_of_integrableOn
      (MemLp.integrable one_le_two
        (MemLp.of_bound hg_m.aestronglyMeasurable M (ae_of_all _ hg_bdd)))
  have h1_ce_c : Continuous (circleExtension (fun _ ↦ 1)) :=
    continuous_circleExtension_of_integrableOn
      (MemLp.integrable one_le_two
        (MemLp.of_bound measurable_const.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by norm_num)))
  rw [extensionRatio_def, extensionRatio_def]
  have he_g6 := eLpNorm_toReal_eq_rpow_integral (n := 6) (by norm_num)
    hg_ce_c.aestronglyMeasurable hg_ce_int
  have he_g2 := eLpNorm_toReal_eq_rpow_integral (n := 2) (by norm_num)
    hg_m.aestronglyMeasurable hg_sq_int
  have he_16 := eLpNorm_toReal_eq_rpow_integral (n := 6) (by norm_num)
    h1_ce_c.aestronglyMeasurable h1_ce_int
  have he_12 := eLpNorm_toReal_eq_rpow_integral (n := 2) (by norm_num)
    measurable_const.aestronglyMeasurable h1_sq_int
  norm_num at he_g6 he_g2 he_16 he_12
  rw [he_g6, he_g2, he_16, he_12, max_eq_left Real.two_pi_pos.le]
  exact rpow_six_ratio_le (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 6) hg_nz
    (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 6) Real.two_pi_pos
    (main_corollary_bounded_pow_six hε0 hε hM hg_m hg_per hg_bdd hg_supp)

/-! ### 2. Full `L²` Corollary 3 via Truncation -/

private lemma integrable_circleExtension_pow_six_of_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {g : ℝ → ℂ} (hg_m : Measurable g) (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (hg_L2 : MemLp g 2 (volume.restrict (Ioo 0 (2 * Real.pi))))
    (hg_supp : ∀ θ, (¬ ∃ k : ℤ, |θ - (k : ℝ) * Real.pi| < epsilonPrime ε) → g θ = 0) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖circleExtension g ξ‖ ^ 6) volume ∧
      (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension g ξ‖ ^ 6) ≤
        ((∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2) / (2 * Real.pi)) ^ 3 *
          ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension (fun _ ↦ 1) ξ‖ ^ 6 := by
  let gN : ℕ → ℝ → ℂ := fun N θ ↦ if ‖g θ‖ ≤ (N : ℝ) then g θ else 0
  have hgN_m : ∀ N : ℕ, Measurable (gN N) := fun N ↦
    Measurable.ite (measurableSet_Iic.preimage hg_m.norm) hg_m measurable_const
  have hgN_per : ∀ (N : ℕ) (θ : ℝ), gN N (θ + 2 * Real.pi) = gN N θ := fun N θ ↦ by
    dsimp only [gN]; rw [hg_per θ]
  have hgN_bdd : ∀ (N : ℕ) (θ : ℝ), ‖gN N θ‖ ≤ (N : ℝ) := fun N θ ↦ by
    dsimp only [gN]; split_ifs with hle
    · exact hle
    · simp
  have hgN_supp : ∀ (N : ℕ) (θ : ℝ),
      (¬ ∃ k : ℤ, |θ - (k : ℝ) * Real.pi| < epsilonPrime ε) → gN N θ = 0 := fun N θ hnot ↦ by
    dsimp only [gN]; simp [hg_supp θ hnot]
  have hg_sq_int : IntegrableOn (fun θ : ℝ ↦ ‖g θ‖ ^ 2) (Ioo 0 (2 * Real.pi)) volume :=
    (memLp_two_iff_integrable_sq_norm hg_m.aestronglyMeasurable).mp hg_L2
  have hgN_L2_le : ∀ N : ℕ,
      (∫ θ in Ioo 0 (2 * Real.pi), ‖gN N θ‖ ^ 2) ≤ ∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2 := by
    intro N
    have hgN_sq_int : IntegrableOn (fun θ : ℝ ↦ ‖gN N θ‖ ^ 2) (Ioo 0 (2 * Real.pi)) volume := by
      refine hg_sq_int.mono' ((hgN_m N).norm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [gN]; split_ifs <;> simp
    refine setIntegral_mono_on hgN_sq_int hg_sq_int measurableSet_Ioo fun θ _ ↦ ?_
    dsimp only [gN]; split_ifs <;> simp
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hg_int_L1 : IntegrableOn g (Ioo 0 (2 * Real.pi)) volume := hg_L2.integrable one_le_two
  have hce_lim : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun N : ℕ ↦ circleExtension (gN N) ξ) atTop (nhds (circleExtension g ξ)) := by
    intro ξ
    simp_rw [circleExtension_def]
    refine tendsto_integral_of_dominated_convergence (fun θ : ℝ ↦ ‖g θ‖)
      (fun N ↦ ((hgN_m N).mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (continuous_circlePoint.inner continuous_const).measurable)))).aestronglyMeasurable)
      hg_int_L1.norm
      (fun N ↦ ae_of_all _ fun θ ↦ ?_)
      (ae_of_all _ fun θ ↦ ?_)
    · rw [norm_mul,
        show -Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ) =
          ((-⟪circlePoint θ, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      dsimp only [gN]; split_ifs <;> simp
    · obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖g θ‖
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      have hle : ‖g θ‖ ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr hN)
      simp [gN, hle]
  let R_rhs : ℝ := ((∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2) / (2 * Real.pi)) ^ 3 *
    ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension (fun _ ↦ 1) ξ‖ ^ 6
  have hR_nn : 0 ≤ R_rhs := mul_nonneg (pow_nonneg (div_nonneg
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) Real.two_pi_pos.le) 3)
    (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 6)
  have hN_enn : ∀ N : ℕ,
      (∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖circleExtension (gN N) ξ‖ ^ 6)) ≤
        ENNReal.ofReal R_rhs := by
    intro N
    have hN_real := (main_corollary_bounded_pow_six hε0 hε (Nat.cast_nonneg N)
      (hgN_m N) (hgN_per N) (hgN_bdd N) (hgN_supp N)).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
          Real.two_pi_pos.le)
          (div_le_div_of_nonneg_right (hgN_L2_le N) Real.two_pi_pos.le) 3)
        (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 6))
    have hN_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖circleExtension (gN N) ξ‖ ^ 6)
        volume :=
      integrable_circleExtension_pow_six_of_bdd (Nat.cast_nonneg N) (hgN_m N) (hgN_per N)
        (hgN_bdd N)
    rw [← ofReal_integral_eq_lintegral_ofReal hN_int
      (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) 6)]
    exact ENNReal.ofReal_le_ofReal hN_real
  have hgN_int_L1 : ∀ N : ℕ, IntegrableOn (gN N) (Ioo 0 (2 * Real.pi)) volume := fun N ↦
    MemLp.integrable one_le_two
      (MemLp.of_bound (hgN_m N).aestronglyMeasurable N (ae_of_all _ (hgN_bdd N)))
  have hfatou := MeasureTheory.lintegral_liminf_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (f := fun (N : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) ↦
      ENNReal.ofReal (‖circleExtension (gN N) ξ‖ ^ 6))
    (u := (atTop : Filter ℕ))
    (fun N ↦ (ENNReal.measurable_ofReal.comp
      (((continuous_circleExtension_of_integrableOn (hgN_int_L1 N)).norm.pow 6)).measurable))
  have hliminf_eq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      liminf (fun N : ℕ ↦ ENNReal.ofReal (‖circleExtension (gN N) ξ‖ ^ 6))
        (atTop : Filter ℕ)) =
      fun ξ ↦ ENNReal.ofReal (‖circleExtension g ξ‖ ^ 6) := by
    ext ξ
    exact ((ENNReal.continuous_ofReal.tendsto _).comp
      (((hce_lim ξ).norm).pow 6)).liminf_eq
  rw [hliminf_eq] at hfatou
  have hliminf_le : liminf (fun N : ℕ ↦
      ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖circleExtension (gN N) ξ‖ ^ 6)) atTop ≤
      ENNReal.ofReal R_rhs :=
    liminf_le_of_frequently_le
      (Eventually.frequently (eventually_atTop.mpr ⟨0, fun N _ ↦ hN_enn N⟩)) (by isBoundedDefault)
  have henn_bound : (∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖circleExtension g ξ‖ ^ 6)) ≤
      ENNReal.ofReal R_rhs := hfatou.trans hliminf_le
  have hg_int_6 :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖circleExtension g ξ‖ ^ 6) volume := by
    refine ⟨((continuous_circleExtension_of_integrableOn
      hg_int_L1).norm.pow 6).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖‖circleExtension g ξ‖ ^ 6‖ₑ) =
        fun ξ ↦ ENNReal.ofReal (‖circleExtension g ξ‖ ^ 6) := by
      ext ξ; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 6)]
    rw [heq]
    exact lt_of_le_of_lt henn_bound ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int_6
    (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) 6)] at henn_bound
  exact ⟨hg_int_6, (ENNReal.ofReal_le_ofReal_iff hR_nn).mp henn_bound⟩

/-- Sixth-power form of Corollary 3 for all `g ∈ L²(0, 2π)` supported in
`(-ε', ε') + π ℤ` (`0 < ε ≤ 1 / 20`). -/
theorem main_corollary_of_le_pow_six {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {g : ℝ → ℂ} (hg_m : Measurable g) (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (hg_L2 : MemLp g 2 (volume.restrict (Ioo 0 (2 * Real.pi))))
    (hg_supp : ∀ θ, (¬ ∃ k : ℤ, |θ - (k : ℝ) * Real.pi| < epsilonPrime ε) → g θ = 0) :
    (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension g ξ‖ ^ 6) ≤
      ((∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2) / (2 * Real.pi)) ^ 3 *
        ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖circleExtension (fun _ ↦ 1) ξ‖ ^ 6 :=
  (integrable_circleExtension_pow_six_of_le hε0 hε hg_m hg_per hg_L2 hg_supp).2

/-- Generalized **Corollary 3** (`\label{cor main}`, `arXiv:2304.02345`, lines 98–102):
for any `0 < ε ≤ 1 / 20` and `ε' = √(3 / 8) ε`, every nonzero `g ∈ L²(0, 2π)` supported in
`(-ε', ε') + π ℤ` satisfies `Φ(g) ≤ Φ(1)`. -/
theorem main_corollary_of_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {g : ℝ → ℂ} (hg_m : Measurable g) (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (hg_L2 : MemLp g 2 (volume.restrict (Ioo 0 (2 * Real.pi))))
    (hg_supp : ∀ θ, (¬ ∃ k : ℤ, |θ - (k : ℝ) * Real.pi| < epsilonPrime ε) → g θ = 0)
    (hg_nz : 0 < ∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2) :
    extensionRatio g ≤ extensionRatio (fun _ ↦ 1) := by
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hg_sq_int : Integrable (fun θ ↦ ‖g θ‖ ^ 2) (volume.restrict (Ioo 0 (2 * Real.pi))) :=
    (memLp_two_iff_integrable_sq_norm hg_m.aestronglyMeasurable).mp hg_L2
  have h1_sq_int :
      Integrable (fun θ ↦ ‖(1 : ℂ)‖ ^ 2) (volume.restrict (Ioo 0 (2 * Real.pi))) := by
    simp
  have hg_ce_c : Continuous (circleExtension g) :=
    continuous_circleExtension_of_integrableOn (hg_L2.integrable one_le_two)
  have h1_ce_c : Continuous (circleExtension (fun _ ↦ 1)) :=
    continuous_circleExtension_of_integrableOn
      (MemLp.integrable one_le_two
        (MemLp.of_bound measurable_const.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by norm_num)))
  have h1_ce_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖circleExtension (fun _ ↦ 1) ξ‖ ^ 6) volume :=
    integrable_circleExtension_pow_six_of_bdd zero_le_one measurable_const
      (fun _ ↦ rfl) (fun _ ↦ by norm_num)
  obtain ⟨hg_ce_int, hpow⟩ :=
    integrable_circleExtension_pow_six_of_le hε0 hε hg_m hg_per hg_L2 hg_supp
  rw [extensionRatio_def, extensionRatio_def]
  have he_g6 := eLpNorm_toReal_eq_rpow_integral (n := 6) (by norm_num)
    hg_ce_c.aestronglyMeasurable hg_ce_int
  have he_g2 := eLpNorm_toReal_eq_rpow_integral (n := 2) (by norm_num)
    hg_m.aestronglyMeasurable hg_sq_int
  have he_16 := eLpNorm_toReal_eq_rpow_integral (n := 6) (by norm_num)
    h1_ce_c.aestronglyMeasurable h1_ce_int
  have he_12 := eLpNorm_toReal_eq_rpow_integral (n := 2) (by norm_num)
    measurable_const.aestronglyMeasurable h1_sq_int
  norm_num at he_g6 he_g2 he_16 he_12
  rw [he_g6, he_g2, he_16, he_12, max_eq_left Real.two_pi_pos.le]
  exact rpow_six_ratio_le (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 6) hg_nz
    (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 6) Real.two_pi_pos hpow

/-- **Corollary 3** (`\label{cor main}`, `arXiv:2304.02345`, lines 98–102):
Let `ε = 1 / 20` and `ε' = √(3 / 8) ε`. Suppose `g ∈ L²(0, 2π)` is nonzero and supported in
`(-ε', ε') + π ℤ`. Then `Φ(g) ≤ Φ(1)`, where `1` is the constant `1` function on `S¹`. -/
theorem main_corollary {g : ℝ → ℂ}
    (hg_m : Measurable g) (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (hg_L2 : MemLp g 2 (volume.restrict (Ioo 0 (2 * Real.pi))))
    (hg_supp : ∀ θ, (¬ ∃ k : ℤ, |θ - (k : ℝ) * Real.pi| < epsilonPrime (1 / 20)) → g θ = 0)
    (hg_nz : 0 < ∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2) :
    extensionRatio g ≤ extensionRatio (fun _ ↦ 1) :=
  main_corollary_of_le (by norm_num) le_rfl hg_m hg_per hg_L2 hg_supp hg_nz

/-! ### 3. Rotation-Invariant Interval Corollary and Scale Invariance at Constants -/

/-- **Rotated Interval Corollary** (`arXiv:2304.02345`, Section 1, line 104):
by rotation symmetry on `S¹`, the sharp Fourier extension bound `Φ(g) ≤ Φ(1)` holds when
`g(e^{iθ})` is supported in `(θ₀ - ε', θ₀ + ε') + π ℤ` for any interval of length `2 ε'`. -/
theorem main_corollary_interval {ε θ₀ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {g : ℝ → ℂ} (hg_m : Measurable g) (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (hg_L2 : MemLp g 2 (volume.restrict (Ioo 0 (2 * Real.pi))))
    (hg_supp : ∀ θ, (¬ ∃ k : ℤ, |θ - (θ₀ + (k : ℝ) * Real.pi)| < epsilonPrime ε) → g θ = 0)
    (hg_nz : 0 < ∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2) :
    extensionRatio g ≤ extensionRatio (fun _ ↦ 1) := by
  let g₀ : ℝ → ℂ := fun θ ↦ g (θ + θ₀)
  have hg₀_m : Measurable g₀ := hg_m.comp (measurable_id.add measurable_const)
  have hg₀_per : ∀ θ, g₀ (θ + 2 * Real.pi) = g₀ θ := fun θ ↦ by
    dsimp only [g₀]
    rw [show θ + 2 * Real.pi + θ₀ = (θ + θ₀) + 2 * Real.pi by ring, hg_per]
  have hg₀_supp : ∀ θ, (¬ ∃ k : ℤ, |θ - (k : ℝ) * Real.pi| < epsilonPrime ε) → g₀ θ = 0 := by
    intro θ hnot
    refine hg_supp (θ + θ₀) fun ⟨k, hk⟩ ↦ hnot ⟨k, ?_⟩
    convert hk using 2; ring
  have hshift_int : ∀ (F : ℝ → ℂ), (∀ θ, F (θ + 2 * Real.pi) = F θ) →
      (∫ θ in Ioo 0 (2 * Real.pi), F (θ + θ₀)) = ∫ θ in Ioo 0 (2 * Real.pi), F θ := by
    intro F hF_per
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_comp_add_right F θ₀]
    have hper : Function.Periodic F (2 * Real.pi) := fun θ ↦ hF_per θ
    have hper_eq := hper.intervalIntegral_add_eq θ₀ 0
    rw [add_comm θ₀ (2 * Real.pi)] at hper_eq
    simpa [zero_add] using hper_eq
  have hshift_real : ∀ (F : ℝ → ℝ), (∀ θ, F (θ + 2 * Real.pi) = F θ) →
      (∫ θ in Ioo 0 (2 * Real.pi), F (θ + θ₀)) = ∫ θ in Ioo 0 (2 * Real.pi), F θ := by
    intro F hF_per
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_comp_add_right F θ₀]
    have hper : Function.Periodic F (2 * Real.pi) := fun θ ↦ hF_per θ
    have hper_eq := hper.intervalIntegral_add_eq θ₀ 0
    rw [add_comm θ₀ (2 * Real.pi)] at hper_eq
    simpa [zero_add] using hper_eq
  have hg₀_L2_eq : (∫ θ in Ioo 0 (2 * Real.pi), ‖g₀ θ‖ ^ 2) =
      ∫ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ ^ 2 :=
    hshift_real (fun θ ↦ ‖g θ‖ ^ 2) (fun θ ↦ by rw [hg_per])
  have hg₀_L2 : MemLp g₀ 2 (volume.restrict (Ioo 0 (2 * Real.pi))) := by
    rw [memLp_two_iff_integrable_sq_norm hg₀_m.aestronglyMeasurable]
    have hsq := (memLp_two_iff_integrable_sq_norm hg_m.aestronglyMeasurable).mp hg_L2
    change IntegrableOn (fun θ ↦ ‖g θ‖ ^ 2) (Ioo 0 (2 * Real.pi)) volume at hsq
    change IntegrableOn (fun θ ↦ ‖g₀ θ‖ ^ 2) (Ioo 0 (2 * Real.pi)) volume
    have hsq_ioc : IntegrableOn (fun θ ↦ ‖g θ‖ ^ 2) (Ioc 0 (2 * Real.pi)) volume :=
      hsq.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hsq_int : IntervalIntegrable (fun θ ↦ ‖g θ‖ ^ 2) volume 0 (2 * Real.pi) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr hsq_ioc
    have hcomp := (hsq_int.comp_add_right θ₀ (h := by simp))
    have hshift_ii : IntervalIntegrable (fun θ ↦ ‖g (θ + θ₀)‖ ^ 2) volume 0 (0 + 2 * Real.pi) := by
      have hper_shift : Function.Periodic (fun θ : ℝ ↦ ‖g (θ + θ₀)‖ ^ 2) (2 * Real.pi) :=
        fun θ ↦ by dsimp only; rw [show θ + 2 * Real.pi + θ₀ = (θ + θ₀) + 2 * Real.pi by ring,
          hg_per]
      have heq := hper_shift.intervalIntegrable_iff (t₁ := 0) (t₂ := -θ₀)
      rw [neg_add_eq_sub, sub_eq_add_neg, add_comm (2 * Real.pi) (-θ₀)] at heq
      rw [heq]
      simpa [sub_eq_add_neg, add_comm] using hcomp
    rw [zero_add] at hshift_ii
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      hshift_ii).congr_set_ae Ioo_ae_eq_Ioc
  have hce_rot : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      circleExtension g₀ ξ = circleExtension g (rotE2 θ₀ ξ) := by
    intro ξ
    rw [circleExtension_def, circleExtension_def]
    have hcongr : (∫ θ in Ioo 0 (2 * Real.pi),
        g₀ θ * Complex.exp (-Complex.I * (⟪circlePoint θ, ξ⟫_ℝ : ℂ))) =
        ∫ θ in Ioo 0 (2 * Real.pi),
          g (θ + θ₀) *
            Complex.exp (-Complex.I * (⟪circlePoint (θ + θ₀), rotE2 θ₀ ξ⟫_ℝ : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      have hip : ⟪circlePoint (θ + θ₀), rotE2 θ₀ ξ⟫_ℝ = ⟪circlePoint θ, ξ⟫_ℝ := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [circlePoint_apply_zero, circlePoint_apply_one, rotE2_apply_zero,
          rotE2_apply_one, RCLike.inner_apply, conj_trivial, Real.cos_add, Real.sin_add]
        linear_combination (ξ.ofLp 0 * Real.cos θ + ξ.ofLp 1 * Real.sin θ) *
          Real.cos_sq_add_sin_sq θ₀
      rw [hip]
    rw [hcongr]
    exact hshift_int (fun θ ↦ g θ * Complex.exp (-Complex.I * (⟪circlePoint θ, rotE2 θ₀ ξ⟫_ℝ : ℂ)))
      (fun θ ↦ by simp [hg_per, circlePoint_add_two_pi])
  have hrot_mp : MeasurePreserving (rotE2 θ₀) volume volume := rotE2_measurePreserving θ₀
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hg₀_ce_c : Continuous (circleExtension g₀) :=
    continuous_circleExtension_of_integrableOn (hg₀_L2.integrable one_le_two)
  have hg_ce_c : Continuous (circleExtension g) :=
    continuous_circleExtension_of_integrableOn (hg_L2.integrable one_le_two)
  have hLp6_eq : eLpNorm (circleExtension g₀) 6 volume =
      eLpNorm (circleExtension g) 6 volume := by
    have hfun : circleExtension g₀ = (circleExtension g) ∘ rotE2 θ₀ := funext hce_rot
    rw [hfun]
    exact eLpNorm_comp_measurePreserving hg_ce_c.aestronglyMeasurable hrot_mp
  have hLp2_eq : eLpNorm g₀ 2 (volume.restrict (Ioo 0 (2 * Real.pi))) =
      eLpNorm g 2 (volume.restrict (Ioo 0 (2 * Real.pi))) := by
    have hg₀_sq : Integrable (fun θ ↦ ‖g₀ θ‖ ^ 2) (volume.restrict (Ioo 0 (2 * Real.pi))) :=
      (memLp_two_iff_integrable_sq_norm hg₀_m.aestronglyMeasurable).mp hg₀_L2
    have hg_sq : Integrable (fun θ ↦ ‖g θ‖ ^ 2) (volume.restrict (Ioo 0 (2 * Real.pi))) :=
      (memLp_two_iff_integrable_sq_norm hg_m.aestronglyMeasurable).mp hg_L2
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg₀_m.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg_m.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat]
    have hcongr_l : (∫⁻ θ in Ioo 0 (2 * Real.pi), ‖g₀ θ‖ₑ ^ (2 : ℝ)) =
        ∫⁻ θ in Ioo 0 (2 * Real.pi), ‖g θ‖ₑ ^ (2 : ℝ) := by
      have hpt0 : (fun θ ↦ ‖g₀ θ‖ₑ ^ (2 : ℝ)) = fun θ ↦ ENNReal.ofReal (‖g₀ θ‖ ^ 2) := by
        ext θ; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two]
      have hpt : (fun θ ↦ ‖g θ‖ₑ ^ (2 : ℝ)) = fun θ ↦ ENNReal.ofReal (‖g θ‖ ^ 2) := by
        ext θ; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two]
      rw [hpt0, hpt,
        ← ofReal_integral_eq_lintegral_ofReal hg₀_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hg_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
        hg₀_L2_eq]
    rw [hcongr_l]
  have hratio_eq : extensionRatio g₀ = extensionRatio g := by
    rw [extensionRatio_def, extensionRatio_def, hLp6_eq, hLp2_eq]
  rw [← hratio_eq]
  exact main_corollary_of_le hε0 hε hg₀_m hg₀_per hg₀_L2 hg₀_supp (by rwa [hg₀_L2_eq])

/-- Scale invariance of the extension ratio at nonzero constant functions `c • 1`:
`Φ(c · 1) = Φ(1)` for every `c : ℂ` with `c ≠ 0`. -/
theorem extensionRatio_const_eq {c : ℂ} (hc : c ≠ 0) :
    extensionRatio (fun _ ↦ c) = extensionRatio (fun _ ↦ 1) := by
  rw [extensionRatio_def, extensionRatio_def]
  have hce : circleExtension (fun _ ↦ c) = c • circleExtension (fun _ ↦ 1) := by
    ext ξ
    rw [Pi.smul_apply, smul_eq_mul, circleExtension_def, circleExtension_def]
    simp_rw [one_mul, integral_const_mul]
  have hc_fun : (fun _ : ℝ ↦ c) = c • (fun _ : ℝ ↦ (1 : ℂ)) := by
    ext _; simp
  rw [hce, hc_fun, eLpNorm_const_smul, eLpNorm_const_smul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)

end Papers.arxiv_2304_02345
