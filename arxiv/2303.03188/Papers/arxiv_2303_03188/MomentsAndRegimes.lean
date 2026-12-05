module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. S. Fa, C. -L. Ho, Y. B. Matos, M. G. E
   da Luz, "Asymmetric space-dependent systems: Partial stabilization through the addition of
   noise and exact solutions for the corresponding nonlinear Langevin equations",
   arXiv:2303.03188 (v2), https://arxiv.org/abs/2303.03188. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03188.Defs
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Normalization Constants, Generalized Moments, and Parameter-Space Stabilization Regimes

Formalizes the Gamma-function normalization integral (Eqs. `eq:integral`, `eqCN2`), the
closed-form generalized `n`-moments `⟨G^n(x)⟩` and their convergence conditions (Eq. `eq1D4`),
and the qualitative dynamical parameter-space comparison between the deterministic and stochastic
models (Section 3.3, Eqs. `eq:teste`–`eq:cond1`) of `arXiv:2303.03188v2`.

## Main declarations

- `integral_similarityProfile_rpow_Ioi`, `integral_similarityProfile_rpow_Iio`: exact half-line
  Gamma-function moment integrals of `similarityProfile`.
- `normalizable_iff_param_domain`: equivalence between Gamma-argument positivity and the
  normalizability parameter region (`μ < 1 - |a|/b` or `μ > 1 + |a|/b`, failing on `[1, 2)`).
- `integral_similarityProfile_eq_one`: unit normalization `∫ Φ(z) dz = 1` for
  `C = similarityNormConst a b μ` (Eqs. `eq:integral`, `eqCN2`).
- `generalizedMoment_convergence_iff`, `generalizedMoment_eq`: convergence criterion and closed
  form for `∫ G(x)^n ρ(x, t) dx` (Eq. `eq1D4`).
- `qualitative_decomposition`: noise-factorized Langevin decomposition (Eq. `eq:teste`).
- `regime_one_le_mu_lt_two_unstable`, `regime_mu_gt_two_stabilization`,
  `regime_mu_lt_one_stabilization`: parameter-space classification of partial stabilization
  windows and non-normalizable biased-drift regimes (Section 3.3).

## Source correspondence

Corresponds to `Langevin_KHML_v2.tex` (Section 3.1 lines 582–664 and
Section 3.3 lines 723–844).
-/

namespace Papers.arxiv_2303_03188

open MeasureTheory Set

public section

private lemma scale_K_pos {b μ : ℝ} (hb : 0 < b) (hμ : μ ≠ 2) :
    0 < b * (2 - μ) ^ 2 :=
  mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hμ)))

private lemma rpow_scale_map_injOn {K p : ℝ} (hK : 0 < K) (hp : p ≠ 0) :
    InjOn (fun u : ℝ ↦ (K * u) ^ p) (Ioi 0) := by
  intro u hu v hv huv
  have h1 : ((K * u) ^ p) ^ p⁻¹ = ((K * v) ^ p) ^ p⁻¹ := congrArg (fun x ↦ x ^ p⁻¹) huv
  rw [← Real.rpow_mul (mul_pos hK hu).le, ← Real.rpow_mul (mul_pos hK hv).le,
    mul_inv_cancel₀ hp, Real.rpow_one, Real.rpow_one] at h1
  exact mul_left_cancel₀ hK.ne' h1

private lemma rpow_scale_map_image {K p : ℝ} (hK : 0 < K) (hp : p ≠ 0) :
    (fun u : ℝ ↦ (K * u) ^ p) '' Ioi 0 = Ioi 0 := by
  ext z
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Real.rpow_pos_of_pos (mul_pos hK hu) p
  · intro hz
    refine ⟨z ^ p⁻¹ / K, div_pos (Real.rpow_pos_of_pos hz p⁻¹) hK, ?_⟩
    rw [mul_div_cancel₀ _ hK.ne', ← Real.rpow_mul hz.le, inv_mul_cancel₀ hp, Real.rpow_one]

private lemma rpow_scale_map_hasDerivWithinAt {K p u : ℝ} (hK : 0 < K) (hu : 0 < u) :
    HasDerivWithinAt (fun v : ℝ ↦ (K * v) ^ p) (p * K ^ p * u ^ (p - 1)) (Ioi 0) u := by
  have hKu : 0 < K * u := mul_pos hK hu
  have h1 : HasDerivAt (fun v : ℝ ↦ K * v) K u := by
    simpa using (hasDerivAt_id u).const_mul K
  have h2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hKu.ne')).comp u h1
  have h2a : HasDerivAt (fun v : ℝ ↦ (K * v) ^ p) (p * (K * u) ^ (p - 1) * K) u :=
    h2.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq rfl)
  refine (h2a.congr_deriv ?_).hasDerivWithinAt
  rw [Real.mul_rpow hK.le hu.le]
  have hK1 : K ^ (p - 1) * K = K ^ p := by
    rw [← Real.rpow_add_one hK.ne', sub_add_cancel]
  linear_combination (p * u ^ (p - 1)) * hK1

private lemma div_pos_iff_of_neg {x y : ℝ} (hy : y < 0) : 0 < x / y ↔ x < 0 := by
  constructor
  · intro h
    by_contra hx
    push Not at hx
    exact not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hx hy.le) h
  · intro hx
    exact div_pos_of_neg_of_neg hx hy

/-- Positive half-line generalized moment integral `∫_{0}^{∞} z^n Φ(z) dz` (Eq. `eq1D4`). -/
theorem integral_similarityProfile_rpow_Ioi {a b μ C : ℝ} (hb : 0 < b) (hμ : μ ≠ 2) (n : ℕ)
    (hs : 0 < ((n : ℝ) + 1 - μ + a / b) / (2 - μ)) :
    IntegrableOn (fun z : ℝ ↦ z ^ n * similarityProfile a b μ C z) (Ioi 0) ∧
      ∫ z in Ioi (0 : ℝ), z ^ n * similarityProfile a b μ C z =
        C * |2 - μ| * (b * (2 - μ) ^ 2) ^ (((n : ℝ) - 1 + a / b) / (2 - μ)) *
          Real.Gamma (((n : ℝ) + 1 - μ + a / b) / (2 - μ)) := by
  set K := b * (2 - μ) ^ 2
  set p := (1 : ℝ) / (2 - μ)
  set s := ((n : ℝ) + 1 - μ + a / b) / (2 - μ)
  set coeff := C * |2 - μ| * K ^ (((n : ℝ) - 1 + a / b) / (2 - μ))
  have hK : 0 < K := scale_K_pos hb hμ
  have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  have hp : p ≠ 0 := one_div_ne_zero h2μ
  have hImg : (fun u : ℝ ↦ (K * u) ^ p) '' Ioi 0 = Ioi 0 := rpow_scale_map_image hK hp
  have hImgSymm : Ioi 0 = (fun u : ℝ ↦ (K * u) ^ p) '' Ioi 0 := hImg.symm
  have hEq : EqOn (fun u : ℝ ↦ |p * K ^ p * u ^ (p - 1)| *
      (((K * u) ^ p) ^ n * similarityProfile a b μ C ((K * u) ^ p)))
      (fun u : ℝ ↦ coeff * (Real.exp (-u) * u ^ (s - 1))) (Ioi 0) := by
    intro u hu
    dsimp only
    have hu0 : 0 < u := hu
    have hKu : 0 < K * u := mul_pos hK hu0
    have hgu : 0 < (K * u) ^ p := Real.rpow_pos_of_pos hKu p
    have habs_gu : |(K * u) ^ p| = (K * u) ^ p := abs_of_pos hgu
    have hsign_gu : signReal ((K * u) ^ p) = 1 := signReal_of_pos hgu
    have hpow2 : ((K * u) ^ p) ^ (2 - μ) = K * u := by
      rw [← Real.rpow_mul hKu.le]
      simp only [p, one_div, inv_mul_cancel₀ h2μ, Real.rpow_one]
    have habs_deriv : |p * K ^ p * u ^ (p - 1)| = (1 / |2 - μ|) * K ^ p * u ^ (p - 1) := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hK p),
        abs_of_pos (Real.rpow_pos_of_pos hu0 (p - 1))]
      simp only [p, one_div, abs_inv]
    rw [similarityProfile_apply, habs_gu, hsign_gu, hpow2, habs_deriv]
    have hK_mul : K * u / K = u := mul_div_cancel_left₀ u hK.ne'
    have hexp_arg : -(K * u) / (b * (2 - μ) ^ 2) = -u := by
      change -(K * u) / K = -u
      rw [neg_div, hK_mul]
    rw [hexp_arg, ← Real.rpow_natCast ((K * u) ^ p) n, mul_one]
    have hrpow_prod :
        ((K * u) ^ p) ^ (n : ℝ) * ((K * u) ^ p) ^ (a / b - μ) =
          (K * u) ^ (p * ((n : ℝ) + a / b - μ)) := by
      rw [← Real.rpow_add hgu, ← Real.rpow_mul hKu.le]
      ring_nf
    have hK_exp : K ^ p * K ^ (p * ((n : ℝ) + a / b - μ)) =
        K ^ (((n : ℝ) - 1 + a / b) / (2 - μ)) * K := by
      rw [← Real.rpow_add hK]
      have hexpK : p + p * ((n : ℝ) + a / b - μ) = ((n : ℝ) - 1 + a / b) / (2 - μ) + 1 := by
        simp only [p]
        field_simp [h2μ]
        ring
      rw [hexpK, Real.rpow_add hK, Real.rpow_one]
    have hu_exp : u ^ (p - 1) * u ^ (p * ((n : ℝ) + a / b - μ)) = u ^ (s - 1) := by
      rw [← Real.rpow_add hu0]
      congr 1
      simp only [p, s]
      field_simp [h2μ]
      ring
    calc
      1 / |2 - μ| * K ^ p * u ^ (p - 1) *
          (((K * u) ^ p) ^ (n : ℝ) *
            (C * (((K * u) ^ p) ^ (a / b - μ) / b) * Real.exp (-u)))
        = 1 / |2 - μ| * K ^ p * u ^ (p - 1) *
            (C * (((K * u) ^ p) ^ (n : ℝ) * ((K * u) ^ p) ^ (a / b - μ)) / b) *
            Real.exp (-u) := by ring
      _ = 1 / |2 - μ| * K ^ p * u ^ (p - 1) *
            (C * (K ^ (p * ((n : ℝ) + a / b - μ)) * u ^ (p * ((n : ℝ) + a / b - μ))) / b) *
            Real.exp (-u) := by rw [hrpow_prod, Real.mul_rpow hK.le hu0.le]
      _ = C * (1 / |2 - μ| * (K / b)) *
            (K ^ (((n : ℝ) - 1 + a / b) / (2 - μ))) *
            (Real.exp (-u) * u ^ (s - 1)) := by
          linear_combination
            (C * (1 / |2 - μ|) / b * u ^ (p - 1) * u ^ (p * ((n : ℝ) + a / b - μ)) *
              Real.exp (-u)) * hK_exp +
            (C * (1 / |2 - μ|) / b * K ^ (((n : ℝ) - 1 + a / b) / (2 - μ)) * K *
              Real.exp (-u)) * hu_exp
      _ = coeff * (Real.exp (-u) * u ^ (s - 1)) := by
          have hKb : 1 / |2 - μ| * (K / b) = |2 - μ| := by
            simp only [K]
            rw [mul_div_cancel_left₀ _ hb.ne', ← sq_abs]
            field_simp [abs_ne_zero.mpr h2μ]
          rw [hKb]
  have hGamInt : IntegrableOn (fun u : ℝ ↦ coeff * (Real.exp (-u) * u ^ (s - 1))) (Ioi 0) :=
    (Real.GammaIntegral_convergent hs).const_mul coeff
  have hRHSInt : IntegrableOn (fun u : ℝ ↦ |p * K ^ p * u ^ (p - 1)| *
      (((K * u) ^ p) ^ n * similarityProfile a b μ C ((K * u) ^ p))) (Ioi 0) :=
    hGamInt.congr_fun hEq.symm measurableSet_Ioi
  have hInt : IntegrableOn (fun z : ℝ ↦ z ^ n * similarityProfile a b μ C z) (Ioi 0) := by
    rw [hImgSymm]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u hu ↦ rpow_scale_map_hasDerivWithinAt hK hu) (rpow_scale_map_injOn hK hp)
      (fun z : ℝ ↦ z ^ n * similarityProfile a b μ C z)).mpr
      (by simpa [smul_eq_mul] using hRHSInt)
  refine ⟨hInt, ?_⟩
  rw [hImgSymm, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu ↦ rpow_scale_map_hasDerivWithinAt hK hu) (rpow_scale_map_injOn hK hp)]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul, ← Real.Gamma_eq_integral hs]

/-- Negative half-line generalized moment integral `∫_{-∞}^{0} z^n Φ(z) dz` (Eq. `eq1D4`). -/
theorem integral_similarityProfile_rpow_Iio {a b μ C : ℝ} (hb : 0 < b) (hμ : μ ≠ 2) (n : ℕ)
    (hs : 0 < ((n : ℝ) + 1 - μ - a / b) / (2 - μ)) :
    IntegrableOn (fun z : ℝ ↦ z ^ n * similarityProfile a b μ C z) (Iio 0) ∧
      ∫ z in Iio (0 : ℝ), z ^ n * similarityProfile a b μ C z =
        C * |2 - μ| * (b * (2 - μ) ^ 2) ^ (((n : ℝ) - 1 - a / b) / (2 - μ)) *
          (-1 : ℝ) ^ n * Real.Gamma (((n : ℝ) + 1 - μ - a / b) / (2 - μ)) := by
  have hPos := integral_similarityProfile_rpow_Ioi (a := -a) (C := C) hb hμ n (by
    convert hs using 2; ring)
  have hNegIoi : (Neg.neg : ℝ → ℝ) '' Ioi 0 = Iio 0 := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Iio]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ neg_lt_zero.mpr hu,
      fun hx ↦ ⟨-x, neg_pos.mpr hx, neg_neg x⟩⟩
  have hMap : Iio (0 : ℝ) = (Neg.neg : ℝ → ℝ) '' Ioi 0 := hNegIoi.symm
  have hDeriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (Neg.neg : ℝ → ℝ) (-1) (Ioi 0) u :=
    fun u _ ↦ (hasDerivAt_neg u).hasDerivWithinAt
  have hInj : InjOn (Neg.neg : ℝ → ℝ) (Ioi 0) := neg_injective.injOn
  have hEq : EqOn (fun u : ℝ ↦ |-1| * ((-u) ^ n * similarityProfile a b μ C (-u)))
      (fun u : ℝ ↦ (-1 : ℝ) ^ n * (u ^ n * similarityProfile (-a) b μ C u)) (Ioi 0) := by
    intro u hu
    dsimp only
    have hu0 : 0 < u := hu
    rw [abs_neg, abs_one, one_mul, neg_pow, similarityProfile_apply, similarityProfile_apply,
      abs_neg, signReal_of_neg (neg_lt_zero.mpr hu0), signReal_of_pos hu0]
    have harg : -a / b * 1 - μ = a / b * -1 - μ := by ring
    rw [harg]
    ring
  have hPosConst : IntegrableOn
      (fun u : ℝ ↦ (-1 : ℝ) ^ n * (u ^ n * similarityProfile (-a) b μ C u)) (Ioi 0) :=
    hPos.1.const_mul ((-1 : ℝ) ^ n)
  have hRHSInt : IntegrableOn
      (fun u : ℝ ↦ |-1| * ((-u) ^ n * similarityProfile a b μ C (-u))) (Ioi 0) :=
    hPosConst.congr_fun hEq.symm measurableSet_Ioi
  have hInt : IntegrableOn (fun z : ℝ ↦ z ^ n * similarityProfile a b μ C z) (Iio 0) := by
    rw [hMap]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hDeriv hInj (fun z : ℝ ↦ z ^ n * similarityProfile a b μ C z)).mpr
      (by simpa [smul_eq_mul] using hRHSInt)
  refine ⟨hInt, ?_⟩
  rw [hMap, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInj]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul, hPos.2]
  have hneg_a : -a / b = -(a / b) := neg_div b a
  rw [hneg_a]
  have harg1 : (((n : ℝ) - 1 + -(a / b)) / (2 - μ)) = (((n : ℝ) - 1 - a / b) / (2 - μ)) := by
    ring
  have harg2 : (((n : ℝ) + 1 - μ + -(a / b)) / (2 - μ)) =
      (((n : ℝ) + 1 - μ - a / b) / (2 - μ)) := by
    ring
  rw [harg1, harg2]
  ring

/-- Normalizability parameter domain for `μ ≠ 2` (Section 3.1, lines 604–618):
the Gamma arguments `(1 - μ ± a/b)/(2 - μ)` are both positive iff `μ < 1 - |a|/b` (with `μ < 1`)
or `μ > 1 + |a|/b` (with `μ > 2`), and never when `1 ≤ μ < 2`. -/
theorem normalizable_iff_param_domain {a b μ : ℝ} (hb : 0 < b) (hμ : μ ≠ 2) :
    (0 < (1 - μ - a / b) / (2 - μ) ∧ 0 < (1 - μ + a / b) / (2 - μ)) ↔
      ((μ < 1 ∧ μ < 1 - |a| / b) ∨ (2 < μ ∧ 1 + |a| / b < μ)) := by
  have hab : |a| / b = |a / b| := by rw [abs_div, abs_of_pos hb]
  rw [hab]
  rcases lt_or_gt_of_ne hμ with hlt2 | hgt2
  · have h2μ : 0 < 2 - μ := sub_pos.mpr hlt2
    rw [div_pos_iff_of_pos_right h2μ, div_pos_iff_of_pos_right h2μ]
    constructor
    · rintro ⟨h1, h2⟩
      left
      have habs : |a / b| < 1 - μ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h0 : 0 ≤ |a / b| := abs_nonneg _
      exact ⟨by linarith, by linarith⟩
    · rintro (⟨_, hlt⟩ | ⟨hgt, _⟩)
      · have habs : |a / b| < 1 - μ := by linarith
        rcases abs_lt.mp habs with ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      · linarith
  · have h2μ : 2 - μ < 0 := sub_neg.mpr hgt2
    rw [div_pos_iff_of_neg h2μ, div_pos_iff_of_neg h2μ]
    constructor
    · rintro ⟨h1, h2⟩
      right
      have habs : |a / b| < μ - 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      exact ⟨hgt2, by linarith⟩
    · rintro (⟨hlt, _⟩ | ⟨_, hgt⟩)
      · linarith
      · have habs : |a / b| < μ - 1 := by linarith
        rcases abs_lt.mp habs with ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩

/-- In particular, `1 ≤ μ < 2` is excluded from the normalizability parameter region. -/
theorem not_normalizable_of_one_le_lt_two {a b μ : ℝ} (hb : 0 < b) (h1 : 1 ≤ μ) (h2 : μ < 2) :
    ¬ (0 < (1 - μ - a / b) / (2 - μ) ∧ 0 < (1 - μ + a / b) / (2 - μ)) := by
  rw [normalizable_iff_param_domain hb h2.ne]
  rintro (⟨hlt, _⟩ | ⟨hgt, _⟩) <;> linarith

/-- Unit normalization `∫_{-∞}^{∞} Φ(z) dz = 1` for `C = similarityNormConst a b μ`
(Eqs. `eq:integral` and `eqCN2`). -/
theorem integral_similarityProfile_eq_one {a b μ : ℝ} (hb : 0 < b) (hμ : μ ≠ 2)
    (hdom : (μ < 1 ∧ μ < 1 - |a| / b) ∨ (2 < μ ∧ 1 + |a| / b < μ)) :
    0 < similarityNormConst a b μ ∧
      Integrable (similarityProfile a b μ (similarityNormConst a b μ)) ∧
      ∫ z : ℝ, similarityProfile a b μ (similarityNormConst a b μ) z = 1 := by
  have ⟨hs_neg, hs_pos⟩ := (normalizable_iff_param_domain hb hμ).mpr hdom
  have hs_neg' : 0 < ((0 : ℕ) + 1 - μ - a / b) / (2 - μ) := by simpa using hs_neg
  have hs_pos' : 0 < ((0 : ℕ) + 1 - μ + a / b) / (2 - μ) := by simpa using hs_pos
  set K := b * (2 - μ) ^ 2
  have hK : 0 < K := scale_K_pos hb hμ
  have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  have hGamNeg : 0 < Real.Gamma ((1 - μ - a / b) / (2 - μ)) := Real.Gamma_pos_of_pos hs_neg
  have hGamPos : 0 < Real.Gamma ((1 - μ + a / b) / (2 - μ)) := Real.Gamma_pos_of_pos hs_pos
  have hDenomPos : 0 < |2 - μ| *
      (K ^ (-a / (b * (2 - μ))) * Real.Gamma ((1 - μ - a / b) / (2 - μ)) +
        K ^ (a / (b * (2 - μ))) * Real.Gamma ((1 - μ + a / b) / (2 - μ))) :=
    mul_pos (abs_pos.mpr h2μ) (add_pos
      (mul_pos (Real.rpow_pos_of_pos hK _) hGamNeg)
      (mul_pos (Real.rpow_pos_of_pos hK _) hGamPos))
  have hCPos : 0 < similarityNormConst a b μ := by
    rw [similarityNormConst_def]
    exact div_pos (Real.rpow_pos_of_pos hK _) hDenomPos
  set C := similarityNormConst a b μ
  have hIoi := integral_similarityProfile_rpow_Ioi (C := C) hb hμ 0 hs_pos'
  have hIio := integral_similarityProfile_rpow_Iio (C := C) hb hμ 0 hs_neg'
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at hIoi hIio
  have hSingFin : volume ({0} : Set ℝ) < ⊤ := by simp
  have hSingInt : IntegrableOn (similarityProfile a b μ C) {0} :=
    integrableOn_singleton (hx := hSingFin)
  have hInt : Integrable (similarityProfile a b μ C) := by
    rw [← integrableOn_univ, ← Iio_union_Ici, integrableOn_union]
    refine ⟨hIio.1, ?_⟩
    rw [← Ioi_union_left, integrableOn_union]
    exact ⟨hIoi.1, hSingInt⟩
  refine ⟨hCPos, hInt, ?_⟩
  rw [← setIntegral_univ, ← Iio_union_Ici,
    MeasureTheory.setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici hIio.1
      (by rw [← Ioi_union_left, integrableOn_union]; exact ⟨hIoi.1, hSingInt⟩),
    ← Ioi_union_left,
    MeasureTheory.setIntegral_union (by simp) (measurableSet_singleton (0 : ℝ)) hIoi.1 hSingInt,
    integral_singleton, Measure.real_def, measure_singleton, ENNReal.toReal_zero, zero_smul,
    add_zero, hIio.2, hIoi.2]
  have hK1 : K ^ (((0 : ℝ) - 1 - a / b) / (2 - μ)) =
      K ^ (-(1 : ℝ) / (2 - μ)) * K ^ (-a / (b * (2 - μ))) := by
    rw [← Real.rpow_add hK]
    congr 1
    field_simp [hb.ne', h2μ]
    ring
  have hK2 : K ^ (((0 : ℝ) - 1 + a / b) / (2 - μ)) =
      K ^ (-(1 : ℝ) / (2 - μ)) * K ^ (a / (b * (2 - μ))) := by
    rw [← Real.rpow_add hK]
    congr 1
    field_simp [hb.ne', h2μ]
    ring
  rw [hK1, hK2]
  have hC_inv : C * |2 - μ| * K ^ (-(1 : ℝ) / (2 - μ)) *
      (K ^ (-a / (b * (2 - μ))) * Real.Gamma ((1 - μ - a / b) / (2 - μ)) +
        K ^ (a / (b * (2 - μ))) * Real.Gamma ((1 - μ + a / b) / (2 - μ))) = 1 := by
    simp only [C, similarityNormConst_def]
    have hK_prod : K ^ ((1 : ℝ) / (2 - μ)) * K ^ (-(1 : ℝ) / (2 - μ)) = 1 := by
      rw [← Real.rpow_add hK]
      simp only [one_div, neg_div, add_neg_cancel, Real.rpow_zero]
    calc
      K ^ ((1 : ℝ) / (2 - μ)) /
          (|2 - μ| * (K ^ (-a / (b * (2 - μ))) * Real.Gamma ((1 - μ - a / b) / (2 - μ)) +
            K ^ (a / (b * (2 - μ))) * Real.Gamma ((1 - μ + a / b) / (2 - μ)))) *
          |2 - μ| * K ^ (-(1 : ℝ) / (2 - μ)) *
          (K ^ (-a / (b * (2 - μ))) * Real.Gamma ((1 - μ - a / b) / (2 - μ)) +
            K ^ (a / (b * (2 - μ))) * Real.Gamma ((1 - μ + a / b) / (2 - μ)))
        = (K ^ ((1 : ℝ) / (2 - μ)) * K ^ (-(1 : ℝ) / (2 - μ))) *
            (|2 - μ| * (K ^ (-a / (b * (2 - μ))) * Real.Gamma ((1 - μ - a / b) / (2 - μ)) +
              K ^ (a / (b * (2 - μ))) * Real.Gamma ((1 - μ + a / b) / (2 - μ))) /
              (|2 - μ| * (K ^ (-a / (b * (2 - μ))) * Real.Gamma ((1 - μ - a / b) / (2 - μ)) +
                K ^ (a / (b * (2 - μ))) * Real.Gamma ((1 - μ + a / b) / (2 - μ))))) := by ring
      _ = 1 * 1 := by rw [hK_prod, div_self hDenomPos.ne']
      _ = 1 := mul_one 1
  linear_combination hC_inv

/-- Finiteness condition for the generalized `n`-moment (Section 3.1, lines 651–663):
`n + 1 > μ + |a|/b` for `μ < 2`, and `n + 1 < μ - |a|/b` for `μ > 2`. -/
theorem generalizedMoment_convergence_iff {a b μ : ℝ} (hb : 0 < b) (hμ : μ ≠ 2) (n : ℕ) :
    (0 < ((n : ℝ) + 1 - μ - a / b) / (2 - μ) ∧
        0 < ((n : ℝ) + 1 - μ + a / b) / (2 - μ)) ↔
      ((μ < 2 ∧ μ + |a| / b < (n : ℝ) + 1) ∨ (2 < μ ∧ (n : ℝ) + 1 < μ - |a| / b)) := by
  have hab : |a| / b = |a / b| := by rw [abs_div, abs_of_pos hb]
  rw [hab]
  rcases lt_or_gt_of_ne hμ with hlt2 | hgt2
  · have h2μ : 0 < 2 - μ := sub_pos.mpr hlt2
    rw [div_pos_iff_of_pos_right h2μ, div_pos_iff_of_pos_right h2μ]
    constructor
    · rintro ⟨h1, h2⟩
      left
      have habs : |a / b| < (n : ℝ) + 1 - μ := abs_lt.mpr ⟨by linarith, by linarith⟩
      exact ⟨hlt2, by linarith⟩
    · rintro (⟨_, hlt⟩ | ⟨hgt, _⟩)
      · have habs : |a / b| < (n : ℝ) + 1 - μ := by linarith
        rcases abs_lt.mp habs with ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      · linarith
  · have h2μ : 2 - μ < 0 := sub_neg.mpr hgt2
    rw [div_pos_iff_of_neg h2μ, div_pos_iff_of_neg h2μ]
    constructor
    · rintro ⟨h1, h2⟩
      right
      have habs : |a / b| < μ - ((n : ℝ) + 1) := abs_lt.mpr ⟨by linarith, by linarith⟩
      exact ⟨hgt2, by linarith⟩
    · rintro (⟨hlt, _⟩ | ⟨_, hgt⟩)
      · linarith
      · have habs : |a / b| < μ - ((n : ℝ) + 1) := by linarith
        rcases abs_lt.mp habs with ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩

/-- Closed-form generalized `n`-moment `⟨G^n(x)⟩ = ∫ G(x)^n ρ(x, t) dx` (Eq. `eq1D4`). -/
theorem generalizedMoment_eq {a b μ C t : ℝ} {D G : ℝ → ℝ} (hb : 0 < b) (hμ : μ ≠ 2)
    (ht : 0 < t) (n : ℕ)
    (hconv : (μ < 2 ∧ μ + |a| / b < (n : ℝ) + 1) ∨ (2 < μ ∧ (n : ℝ) + 1 < μ - |a| / b))
    (hG_bij : Function.Bijective G)
    (hG_deriv : ∀ x : ℝ, HasDerivAt G (1 / D x) x ∧ 0 < D x) :
    ∫ x : ℝ, (G x) ^ n * similarityPdf a b μ C D G x t =
      generalizedMomentFormula a b μ C t n := by
  have ⟨hs_neg, hs_pos⟩ := (generalizedMoment_convergence_iff hb hμ n).mpr hconv
  set α := (1 : ℝ) / (2 - μ)
  have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  set ψ : ℝ → ℝ := fun x ↦ G x * t ^ (-α)
  have hψ_inj : InjOn ψ univ := by
    intro x _ y _ hxy
    exact hG_bij.1 (mul_right_cancel₀ (Real.rpow_pos_of_pos ht (-α)).ne' hxy)
  have hψ_img : ψ '' univ = univ := by
    ext z
    simp only [image_univ, mem_range, mem_univ, iff_true, ψ]
    obtain ⟨x, hx⟩ := hG_bij.2 (z * t ^ α)
    refine ⟨x, ?_⟩
    rw [hx, mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]
  have hψ_deriv : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt ψ (t ^ (-α) / D x) univ x := by
    intro x _
    have h1 : HasDerivWithinAt (fun y : ℝ ↦ G y * t ^ (-α)) (1 / D x * t ^ (-α)) univ x :=
      ((hG_deriv x).1.mul_const (t ^ (-α))).hasDerivWithinAt
    convert h1 using 1
    ring
  have hEq : EqOn (fun x : ℝ ↦ |t ^ (-α) / D x| *
      ((ψ x) ^ n * similarityProfile a b μ C (ψ x)))
      (fun x : ℝ ↦ t ^ (-((n : ℝ) / (2 - μ))) *
        ((G x) ^ n * similarityPdf a b μ C D G x t)) univ := by
    intro x _
    dsimp only
    have hDx : 0 < D x := (hG_deriv x).2
    have habs_d : |t ^ (-α) / D x| = t ^ (-α) / D x :=
      abs_of_pos (div_pos (Real.rpow_pos_of_pos ht (-α)) hDx)
    rw [habs_d, similarityProfile_apply, similarityPdf_apply]
    simp only [ψ]
    have habs_mul : |G x * t ^ (-α)| = |G x| * t ^ (-α) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht (-α))]
    have hsign_mul : signReal (G x * t ^ (-α)) = signReal (G x) := by
      rcases lt_trichotomy (G x) 0 with hneg | hzero | hpos
      · rw [signReal_of_neg hneg,
          signReal_of_neg (mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos ht (-α)))]
      · simp [hzero]
      · rw [signReal_of_pos hpos,
          signReal_of_pos (mul_pos hpos (Real.rpow_pos_of_pos ht (-α)))]
    rw [habs_mul, hsign_mul, mul_pow,
      Real.mul_rpow (abs_nonneg _) (Real.rpow_pos_of_pos ht (-α)).le,
      Real.mul_rpow (abs_nonneg _) (Real.rpow_pos_of_pos ht (-α)).le]
    have hexp_inner : (t ^ (-α)) ^ (2 - μ) = t⁻¹ := by
      rw [← Real.rpow_mul ht.le, neg_mul]
      simp only [α, one_div, inv_mul_cancel₀ h2μ, Real.rpow_neg_one]
    rw [hexp_inner]
    have hexp_gauss : -(|G x| ^ (2 - μ) * t⁻¹) / (b * (2 - μ) ^ 2) =
        -|G x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t) := by
      field_simp [hb.ne', h2μ, ht.ne']
    rw [hexp_gauss]
    have ht_pow_1 : (t ^ (-α)) ^ (a / b * signReal (G x) - μ) =
        t ^ (-α * (a / b * signReal (G x) - μ)) := by
      rw [← Real.rpow_mul ht.le]
    have ht_pow_n : (t ^ (-α)) ^ n = t ^ (-α * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    rw [ht_pow_1, ht_pow_n]
    have ht_combine : t ^ (-α) * (t ^ (-α * (n : ℝ)) * t ^ (-α * (a / b * signReal (G x) - μ))) =
        t ^ (-((n : ℝ) / (2 - μ))) *
          (t ^ ((1 - μ + a / b * signReal (G x)) / (2 - μ)))⁻¹ := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
      congr 1
      simp only [α]
      field_simp [h2μ]
      ring
    calc
      t ^ (-α) / D x * ((G x) ^ n * t ^ (-α * (n : ℝ)) *
          (C * (|G x| ^ (a / b * signReal (G x) - μ) *
            t ^ (-α * (a / b * signReal (G x) - μ)) / b) *
            Real.exp (-|G x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t))))
        = (t ^ (-α) * (t ^ (-α * (n : ℝ)) * t ^ (-α * (a / b * signReal (G x) - μ)))) *
            ((G x) ^ n * (C * (|G x| ^ (a / b * signReal (G x) - μ) / (b * D x)) *
              Real.exp (-|G x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t)))) := by ring
      _ = (t ^ (-((n : ℝ) / (2 - μ))) *
            (t ^ ((1 - μ + a / b * signReal (G x)) / (2 - μ)))⁻¹) *
            ((G x) ^ n * (C * (|G x| ^ (a / b * signReal (G x) - μ) / (b * D x)) *
              Real.exp (-|G x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t)))) := by rw [ht_combine]
      _ = t ^ (-((n : ℝ) / (2 - μ))) *
            ((G x) ^ n * (C * (|G x| ^ (a / b * signReal (G x) - μ) /
              (b * D x * t ^ ((1 - μ + a / b * signReal (G x)) / (2 - μ)))) *
              Real.exp (-|G x| ^ (2 - μ) / (b * (2 - μ) ^ 2 * t)))) := by
          field_simp [hb.ne', hDx.ne',
            (Real.rpow_pos_of_pos ht ((1 - μ + a / b * signReal (G x)) / (2 - μ))).ne']
  have hIoi := integral_similarityProfile_rpow_Ioi (C := C) hb hμ n hs_pos
  have hIio := integral_similarityProfile_rpow_Iio (C := C) hb hμ n hs_neg
  have hSingFin : volume ({0} : Set ℝ) < ⊤ := by simp
  have hSingInt : IntegrableOn (fun z : ℝ ↦ z ^ n * similarityProfile a b μ C z) {0} :=
    integrableOn_singleton (hx := hSingFin)
  have hΦ_val : ∫ z : ℝ, z ^ n * similarityProfile a b μ C z =
      C * |2 - μ| * (b * (2 - μ) ^ 2) ^ (((n : ℝ) - 1 - a / b) / (2 - μ)) *
        ((-1 : ℝ) ^ n * Real.Gamma (((n : ℝ) + 1 - μ - a / b) / (2 - μ)) +
          (b * (2 - μ) ^ 2) ^ (2 * (a / b) / (2 - μ)) *
            Real.Gamma (((n : ℝ) + 1 - μ + a / b) / (2 - μ))) := by
    rw [← setIntegral_univ, ← Iio_union_Ici,
      MeasureTheory.setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici hIio.1
        (by rw [← Ioi_union_left, integrableOn_union]; exact ⟨hIoi.1, hSingInt⟩),
      ← Ioi_union_left,
      MeasureTheory.setIntegral_union (by simp) (measurableSet_singleton (0 : ℝ)) hIoi.1 hSingInt,
      integral_singleton, Measure.real_def, measure_singleton, ENNReal.toReal_zero, zero_smul,
      add_zero, hIio.2, hIoi.2]
    set K := b * (2 - μ) ^ 2
    have hK : 0 < K := scale_K_pos hb hμ
    have hK_split : K ^ (((n : ℝ) - 1 + a / b) / (2 - μ)) =
        K ^ (((n : ℝ) - 1 - a / b) / (2 - μ)) * K ^ (2 * (a / b) / (2 - μ)) := by
      rw [← Real.rpow_add hK]
      congr 1
      ring
    rw [hK_split]
    ring
  have hCov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hψ_deriv hψ_inj
    (fun z : ℝ ↦ z ^ n * similarityProfile a b μ C z)
  rw [hψ_img, setIntegral_univ, setIntegral_univ] at hCov
  simp only [smul_eq_mul] at hCov
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hEq (mem_univ x)),
    integral_const_mul] at hCov
  have hmul : ∫ x : ℝ, (G x) ^ n * similarityPdf a b μ C D G x t =
      t ^ ((n : ℝ) / (2 - μ)) * ∫ z : ℝ, z ^ n * similarityProfile a b μ C z := by
    have h1 : t ^ (-((n : ℝ) / (2 - μ))) *
        ∫ x : ℝ, (G x) ^ n * similarityPdf a b μ C D G x t =
        ∫ z : ℝ, z ^ n * similarityProfile a b μ C z := hCov.symm
    calc
      ∫ x : ℝ, (G x) ^ n * similarityPdf a b μ C D G x t
        = t ^ ((n : ℝ) / (2 - μ)) * (t ^ (-((n : ℝ) / (2 - μ))) *
            ∫ x : ℝ, (G x) ^ n * similarityPdf a b μ C D G x t) := by
          rw [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = t ^ ((n : ℝ) / (2 - μ)) * ∫ z : ℝ, z ^ n * similarityProfile a b μ C z := by rw [h1]
  rw [hmul, hΦ_val, generalizedMomentFormula_def]
  ring

/-- Factorization `detDrift = qualitativeF * qualitativeG` (Section 3.3, Eq. `eq:teste`). -/
theorem qualitative_decomposition {a b μ : ℝ} {D G : ℝ → ℝ} {x : ℝ} (hb : 0 < b)
    (hG : G x ≠ 0) :
    qualitativeF b μ D G x * qualitativeG a b μ G x = detDrift a b μ D G x := by
  rw [qualitativeF_apply, qualitativeG_apply, detDrift_apply]
  have habs : 0 < |G x| := abs_pos.mpr hG
  have hpow : |G x| ^ (μ / 2) * |G x| ^ (μ / 2 - 1) = |G x| ^ (μ - 1) := by
    rw [← Real.rpow_add habs]
    congr 1
    ring
  calc
    b * |G x| ^ (μ / 2) * D x * ((a / b - μ / 2 * signReal (G x)) * |G x| ^ (μ / 2 - 1))
      = (b * (a / b - μ / 2 * signReal (G x))) *
          (|G x| ^ (μ / 2) * |G x| ^ (μ / 2 - 1)) * D x := by ring
    _ = (a - b * μ * (signReal (G x) / 2)) * |G x| ^ (μ - 1) * D x := by
        rw [hpow, mul_sub, mul_div_cancel₀ _ hb.ne']
        ring

private lemma qualitativeG_sign_of_half_lt {a b μ : ℝ} {G : ℝ → ℝ} {x : ℝ}
    (hGx : G x ≠ 0) (hhalf : |μ| / 2 < |a| / b) :
    (0 < a → 0 < qualitativeG a b μ G x) ∧ (a < 0 → qualitativeG a b μ G x < 0) := by
  rw [qualitativeG_apply]
  have habs_pos : 0 < |G x| ^ (μ / 2 - 1) := Real.rpow_pos_of_pos (abs_pos.mpr hGx) _
  have hsign_sq : |signReal (G x)| = 1 := by
    rcases lt_trichotomy (G x) 0 with hneg | hzero | hpos
    · simp [hneg]
    · exact absurd hzero hGx
    · simp [hpos]
  have hterm_bd : |μ / 2 * signReal (G x)| = |μ| / 2 := by
    rw [abs_mul, hsign_sq, mul_one, abs_div, abs_two]
  have hrel : |μ / 2 * signReal (G x)| < |a| / b := by
    rw [hterm_bd]
    exact hhalf
  rcases abs_lt.mp hrel with ⟨hlo, hhi⟩
  constructor
  · intro ha
    rw [abs_of_pos ha] at hhi
    exact mul_pos (by linarith) habs_pos
  · intro ha
    rw [abs_of_neg ha] at hlo
    have hlo' : a / b < μ / 2 * signReal (G x) := by linarith [neg_div b a]
    exact mul_neg_of_neg_of_pos (by linarith) habs_pos

/-- When `1 ≤ μ < 2` and `|a|/b > |μ|/2` (Section 3.3, lines 802–816):
the PDF is non-normalizable, `-1/2 ≤ μ/2 - 1 < 0`, and `qualitativeG` has constant sign
matching `a` everywhere `G x ≠ 0`. -/
theorem regime_one_le_mu_lt_two_unstable {a b μ : ℝ} {G : ℝ → ℝ} (hb : 0 < b)
    (h1 : 1 ≤ μ) (h2 : μ < 2) (hmono : |μ| / 2 < |a| / b) :
    ¬ (0 < (1 - μ - a / b) / (2 - μ) ∧ 0 < (1 - μ + a / b) / (2 - μ)) ∧
      (-1 / 2 ≤ μ / 2 - 1 ∧ μ / 2 - 1 < 0) ∧
      (∀ x : ℝ, G x ≠ 0 →
        (0 < a → 0 < qualitativeG a b μ G x) ∧ (a < 0 → qualitativeG a b μ G x < 0)) :=
  ⟨not_normalizable_of_one_le_lt_two hb h1 h2, ⟨by linarith, by linarith⟩,
    fun _ hGx ↦ qualitativeG_sign_of_half_lt hGx hmono⟩

/-- Parameter-space classification for `μ > 2` (Section 3.3, lines 818–833):
(1) on `1 + |a|/b < μ ≤ 2 * |a|/b`, the deterministic system is in the monotonic regime while
the stochastic PDF is normalizable (partial stabilization);
(2) on `2 < μ < 1 + |a|/b`, the stochastic PDF is non-normalizable and `qualitativeG` has
constant sign on `{x | G x ≠ 0}`. -/
theorem regime_mu_gt_two_stabilization {a b μ : ℝ} {G : ℝ → ℝ} (hb : 0 < b) (hgt2 : 2 < μ) :
    ((1 + |a| / b < μ ∧ μ ≤ 2 * |a| / b) →
        (|μ| / 2 ≤ |a| / b ∧
          (0 < (1 - μ - a / b) / (2 - μ) ∧ 0 < (1 - μ + a / b) / (2 - μ)))) ∧
      ((2 < μ ∧ μ < 1 + |a| / b) →
        (¬ (0 < (1 - μ - a / b) / (2 - μ) ∧ 0 < (1 - μ + a / b) / (2 - μ)) ∧
          ∀ x : ℝ, G x ≠ 0 →
            (0 < a → 0 < qualitativeG a b μ G x) ∧ (a < 0 → qualitativeG a b μ G x < 0))) := by
  have hμ_abs : |μ| = μ := abs_of_pos (by linarith)
  have h2ab : 2 * |a| / b = 2 * (|a| / b) := mul_div_assoc 2 |a| b
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (normalizable_iff_param_domain hb hgt2.ne').mpr (Or.inr ⟨hgt2, h1⟩)⟩
    rw [hμ_abs]
    linarith
  · rintro ⟨_, h2⟩
    refine ⟨?_, fun _ hGx ↦ qualitativeG_sign_of_half_lt hGx (by rw [hμ_abs]; linarith)⟩
    rw [normalizable_iff_param_domain hb hgt2.ne']
    rintro (⟨hlt, _⟩ | ⟨_, hgt⟩) <;> linarith

/-- Parameter-space classification for `μ < 1` (Section 3.3, lines 835–844):
(1) on `-2 * |a|/b < μ < min (1 - |a|/b) (2 * |a|/b)`, the deterministic system is in the
monotonic regime while the stochastic PDF is normalizable (partial stabilization);
(2) on `1 - |a|/b < μ < min (2 * |a|/b) 1`, the stochastic PDF is non-normalizable and
`qualitativeG` has constant sign on `{x | G x ≠ 0}`. -/
theorem regime_mu_lt_one_stabilization {a b μ : ℝ} {G : ℝ → ℝ} (hb : 0 < b) (hlt1 : μ < 1) :
    ((-2 * |a| / b < μ ∧ μ < min (1 - |a| / b) (2 * |a| / b)) →
        (|μ| / 2 < |a| / b ∧
          (0 < (1 - μ - a / b) / (2 - μ) ∧ 0 < (1 - μ + a / b) / (2 - μ)))) ∧
      ((1 - |a| / b < μ ∧ μ < min (2 * |a| / b) 1) →
        (¬ (0 < (1 - μ - a / b) / (2 - μ) ∧ 0 < (1 - μ + a / b) / (2 - μ)) ∧
          ∀ x : ℝ, G x ≠ 0 →
            (0 < a → 0 < qualitativeG a b μ G x) ∧ (a < 0 → qualitativeG a b μ G x < 0))) := by
  have hne2 : μ ≠ 2 := by linarith
  have h2ab : 2 * |a| / b = 2 * (|a| / b) := mul_div_assoc 2 |a| b
  have hn2ab : -2 * |a| / b = -(2 * (|a| / b)) := by ring
  constructor
  · rintro ⟨h1, h2⟩
    have hm := lt_min_iff.mp h2
    refine ⟨?_, (normalizable_iff_param_domain hb hne2).mpr (Or.inl ⟨hlt1, hm.1⟩)⟩
    have habs_μ : |μ| < 2 * (|a| / b) := abs_lt.mpr ⟨by linarith, by linarith [hm.2]⟩
    linarith
  · rintro ⟨h1, h2⟩
    have hm := lt_min_iff.mp h2
    have hab_nonneg : 0 ≤ |a| / b := div_nonneg (abs_nonneg a) hb.le
    have habs_μ : |μ| < 2 * (|a| / b) := abs_lt.mpr ⟨by linarith, by linarith [hm.1]⟩
    refine ⟨?_, fun _ hGx ↦ qualitativeG_sign_of_half_lt hGx (by linarith)⟩
    rw [normalizable_iff_param_domain hb hne2]
    rintro (⟨_, hlt⟩ | ⟨hgt, _⟩) <;> linarith

end

end Papers.arxiv_2303_03188
