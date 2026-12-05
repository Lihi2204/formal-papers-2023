module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trinh Tuan, "Boundedness in $L_p$ spaces
   for the Hartley-Fourier convolutions operator and their applications", arXiv:2306.12378,
   https://arxiv.org/abs/2306.12378, DOI: https://doi.org/10.1007/s10958-023-06422-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12378.Defs
import PaperLib.Analysis.Fourier.WienerResolvent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Wiener–Lévy Resolvent Lemma and Integral/Integro-Differential Equations

Formalizes Lemma 2.1 (Wiener–Lévy resolvent lemma for Hartley transforms) and Theorems 4.3, 4.4,
and 4.5 (Fredholm, Barbashin, and Cauchy-type equations) from `arXiv:2306.12378v2`, under standard
Lean axioms.
-/
public section
namespace Papers.arxiv_2306_12378
open MeasureTheory Filter Set
open scoped FourierTransform Topology ContDiff
/-! ### 1. Wiener–Lévy Resolvent Theorems for Fourier and Hartley Transforms -/
/-- Wiener–Lévy resolvent theorem for the $(2\pi)^{-1/2}$-normalized Fourier transform. -/
theorem wiener_levy_fourierTransform {ξ : ℝ → ℂ} (hξ : Integrable ξ volume) :
    (∀ y : ℝ, 1 + fourierTransform ξ y ≠ 0) ↔ ∃ k : ℝ → ℂ, Integrable k volume ∧
      ∀ y : ℝ, fourierTransform k y = fourierTransform ξ y / (1 + fourierTransform ξ y) := by
  let c : ℂ := 1 / √(2 * Real.pi); have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsqrt : (√(2 * Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hfour (f : ℝ → ℂ) (z : ℝ) : 𝓕 (c • f) z = fourierTransform f (2 * Real.pi * z) := by
    rw [fourier_eq_fourierTransform, fourierTransform_smul]; dsimp only [c]; field_simp [hsqrt]
  refine ⟨fun hne ↦ ?_, fun ⟨k, hk, hk_eq⟩ y ↦ ?_⟩
  · obtain ⟨k', hk', hk'_eq⟩ := (hξ.smul c).exists_fourier_eq_div_one_add_iff.mp fun z ↦ by
      rw [hfour]; exact hne (2 * Real.pi * z)
    refine ⟨(√(2 * Real.pi) : ℂ) • k', hk'.smul _, fun y ↦ ?_⟩
    rw [fourierTransform_smul, fourierTransform_eq_fourier, ← mul_assoc,
      show (√(2 * Real.pi) : ℂ) * c = 1 by dsimp only [c]; field_simp [hsqrt], one_mul,
      hk'_eq (y / (2 * Real.pi)), hfour, mul_div_cancel₀ y hpi]
  · simpa only [hfour, mul_div_cancel₀ y hpi] using
      (hξ.smul c).exists_fourier_eq_div_one_add_iff.mpr
        ⟨c • k, hk.smul c, fun z ↦ by rw [hfour, hfour, hk_eq]⟩ (y / (2 * Real.pi))
/-- **Wiener–Lévy resolvent theorem for the Hartley transforms** $H_1$ and $H_2$ on $L^1$. -/
theorem wiener_levy_hartleyTransform (k : HartleyKind) {φ : ℝ → ℂ} (hφ : Integrable φ volume) :
    (∀ y : ℝ, 1 + hartleyTransform k φ y ≠ 0) ↔ ∃ ℓ : ℝ → ℂ, Integrable ℓ volume ∧ ∀ y : ℝ,
      hartleyTransform k ℓ y = hartleyTransform k φ y / (1 + hartleyTransform k φ y) := by
  let ξ (x : ℝ) : ℂ := ((1 + (k.sign : ℂ) * Complex.I) / 2) * φ x +
    ((1 - (k.sign : ℂ) * Complex.I) / 2) * φ (-x)
  have hξ : Integrable ξ volume := (hφ.const_mul _).add (hφ.comp_neg.const_mul _)
  have hHφ := hartleyTransform_eq_fourierTransform k hφ
  refine ⟨fun hne ↦ ?_, fun ⟨ℓ, hℓ, hℓ_eq⟩ y ↦ ?_⟩
  · obtain ⟨m, hm, hm_eq⟩ := (wiener_levy_fourierTransform hξ).mp fun y ↦ hHφ y ▸ hne y
    have hm_pm : Integrable (fun x ↦ m (k.sign * x)) ∧ Integrable (fun x ↦ m (-k.sign * x)) := by
      cases k <;> simp [hm, hm.comp_neg]
    exact ⟨fun x ↦ ((1 - Complex.I) / 2) * m (k.sign * x) +
        ((1 + Complex.I) / 2) * m (-k.sign * x), (hm_pm.1.const_mul _).add (hm_pm.2.const_mul _),
      fun y ↦ by rw [← fourierTransform_eq_hartleyTransform k hm y, hm_eq y, hHφ y]⟩
  · rw [hHφ y]; exact (wiener_levy_fourierTransform hξ).mpr
      ⟨fun x ↦ ((1 + (k.sign : ℂ) * Complex.I) / 2) * ℓ x + ((1 - (k.sign : ℂ) * Complex.I) / 2) *
        ℓ (-x), (hℓ.const_mul _).add (hℓ.comp_neg.const_mul _),
        fun w ↦ by rw [← hartleyTransform_eq_fourierTransform k hℓ w, hℓ_eq w, hHφ w]⟩ y
/-! ### 2. $L^1$ Norm Bounds for Generalized Convolutions -/
private theorem integral_add4_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ f₃ f₄ : ℝ → E} (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃)
    (h₄ : Integrable f₄) :
    (∫ x, f₁ x + f₂ x + f₃ x + f₄ x) = (∫ x, f₁ x) + (∫ x, f₂ x) + (∫ x, f₃ x) + ∫ x, f₄ x := by
  rw [integral_add (f := fun x ↦ f₁ x + f₂ x + f₃ x) ((h₁.add h₂).add h₃) h₄,
    integral_add (f := fun x ↦ f₁ x + f₂ x) (h₁.add h₂) h₃, integral_add h₁ h₂]
private theorem norm_add4_le (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
private theorem integral_norm_fourShift_le {c₁ c₂ c₃ c₄ : ℂ} (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1)
    (hc₃ : ‖c₃‖ = 1) (hc₄ : ‖c₄‖ = 1) {φ ψ H : ℝ → ℂ} (hφ : Integrable φ) (hψ : Integrable ψ)
    (hH_int : Integrable H) (hH_eq : ∀ x, H x = (1 / (2 * √(2 * Real.pi)) : ℂ) *
      ∫ y, φ y * (c₁ * ψ (x + y) + c₂ * ψ (x - y) + c₃ * ψ (-x + y) + c₄ * ψ (-x - y))) :
    (∫ x, ‖H x‖) ≤ √(2 / Real.pi) * (∫ y, ‖φ y‖) * ∫ u, ‖ψ u‖ := by
  have hp {ψ' : ℝ → ℝ} (hψ' : Integrable ψ') :
      Integrable (fun p : ℝ × ℝ ↦ ‖φ p.2‖ * ψ' (p.1 - p.2)) (volume.prod volume) ∧
        Integrable (fun p : ℝ × ℝ ↦ ‖φ p.2‖ * ψ' (-p.1 - p.2)) (volume.prod volume) := by
    have h0 : Integrable (fun p : ℝ × ℝ ↦ ‖φ p.2‖ * ψ' (p.1 - p.2)) (volume.prod volume) :=
      by simpa using hφ.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hψ'
    exact ⟨h0, ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))).integrable_comp_of_integrable h0⟩
  obtain ⟨hp2, hp4⟩ := hp hψ.norm; obtain ⟨hp3, hp1⟩ := hp hψ.comp_neg.norm
  have hprod : Integrable (fun p : ℝ × ℝ ↦ ‖φ p.2‖ * (‖ψ (p.1 + p.2)‖ + ‖ψ (p.1 - p.2)‖ +
      ‖ψ (-p.1 + p.2)‖ + ‖ψ (-p.1 - p.2)‖)) (volume.prod volume) :=
    (((hp1.add hp2).add hp3).add hp4).congr <| Eventually.of_forall fun p ↦ by
      dsimp only [Pi.add_apply, Function.comp_apply]
      rw [show -(-p.1 - p.2) = p.1 + p.2 by ring, show -(p.1 - p.2) = -p.1 + p.2 by ring]; ring
  have hpt : ∀ᵐ x ∂volume, ‖H x‖ ≤ (1 / (2 * √(2 * Real.pi))) * ∫ y : ℝ,
      ‖φ y‖ * (‖ψ (x + y)‖ + ‖ψ (x - y)‖ + ‖ψ (-x + y)‖ + ‖ψ (-x - y)‖) := by
    filter_upwards [hprod.prod_right_ae] with x hx
    rw [hH_eq x, norm_mul, one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← one_div]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hx
        (Eventually.of_forall fun y ↦ ?_))) (by positivity)
    dsimp only; rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa only [norm_mul, hc₁, hc₂, hc₃, hc₄, one_mul] using
      norm_add4_le (c₁ * ψ (x + y)) (c₂ * ψ (x - y)) (c₃ * ψ (-x + y)) (c₄ * ψ (-x - y))
  refine (integral_mono_ae hH_int.norm (hprod.integral_prod_left.const_mul _) hpt).trans_eq ?_
  rw [integral_const_mul, integral_integral_swap hprod]
  have hinner (y : ℝ) : (∫ x : ℝ, ‖φ y‖ * (‖ψ (x + y)‖ + ‖ψ (x - y)‖ + ‖ψ (-x + y)‖ +
      ‖ψ (-x - y)‖)) = 4 * ‖φ y‖ * ∫ u : ℝ, ‖ψ u‖ := by
    rw [integral_const_mul, integral_add4_aux (hψ.norm.comp_add_right y)
      (hψ.norm.comp_sub_right y) ((hψ.norm.comp_add_right y).comp_neg)
      ((hψ.norm.comp_sub_right y).comp_neg), integral_neg_eq_self (fun u ↦ ‖ψ (u + y)‖) volume,
      integral_neg_eq_self (fun u ↦ ‖ψ (u - y)‖) volume, integral_add_right_eq_self (‖ψ ·‖) y,
      integral_sub_right_eq_self (‖ψ ·‖) y]; ring
  simp_rw [hinner, integral_mul_const, integral_const_mul]
  have hconst : (1 / (2 * √(2 * Real.pi))) * 4 = √(2 / Real.pi) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, Real.sqrt_ne_zero'.mpr Real.pi_pos]
    linarith [Real.sq_sqrt zero_le_two]
  linarith [congrArg (fun c : ℝ ↦ c * (∫ y : ℝ, ‖φ y‖) * ∫ u : ℝ, ‖ψ u‖) hconst]
private theorem lpNorm_one_hartleyFourierConv_le {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) :
    lpNorm 1 (hartleyFourierConv f g) ≤ √(2 / Real.pi) * lpNorm 1 f * lpNorm 1 g := by
  rw [lpNorm_one_eq_integral_norm (integrable_hartleyFourierConv hf hg),
    lpNorm_one_eq_integral_norm hf, lpNorm_one_eq_integral_norm hg, mul_right_comm]
  refine integral_norm_fourShift_le (norm_one : ‖(1 : ℂ)‖ = 1) norm_one
    ((norm_neg _).trans Complex.norm_I) Complex.norm_I hg hf (integrable_hartleyFourierConv hf hg)
    fun x ↦ ?_
  rw [hartleyFourierConv_apply]
  exact congrArg _ (integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring))
private theorem lpNorm_one_hartleyConv_le {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    lpNorm 1 (hartleyConv f g) ≤ √(2 / Real.pi) * lpNorm 1 f * lpNorm 1 g := by
  rw [lpNorm_one_eq_integral_norm (integrable_hartleyConv hf hg), lpNorm_one_eq_integral_norm hf,
    lpNorm_one_eq_integral_norm hg]
  refine integral_norm_fourShift_le (norm_one : ‖(1 : ℂ)‖ = 1) norm_one norm_one
    ((norm_neg _).trans norm_one) hf hg (integrable_hartleyConv hf hg) fun x ↦ ?_
  rw [hartleyConv_apply]
  exact congrArg _ (integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring))
/-! ### 3. Fredholm Integral Equation of the Second Kind -/
private theorem fredholm_hartley_core (k : HartleyKind) {φ R f₀ Ψ : ℝ → ℂ} (hφ : Integrable φ)
    (hR : Integrable R) (hf₀ : Integrable f₀) (h_ne : ∀ y, 1 + hartleyTransform k φ y ≠ 0)
    (hHR : ∀ y, hartleyTransform k R y = hartleyTransform k φ y * Ψ y) (hHf₀ : ∀ y,
      hartleyTransform k f₀ y = (hartleyTransform k φ y / (1 + hartleyTransform k φ y)) * Ψ y) :
    (f₀ + hartleyConv f₀ φ =ᵐ[volume] R) ∧ ∀ f : ℝ → ℂ, Integrable f →
      ((f + hartleyConv f φ =ᵐ[volume] R) ↔ f =ᵐ[volume] f₀) := by
  have hf₀_sol : f₀ + hartleyConv f₀ φ =ᵐ[volume] R :=
    (ae_eq_zero_of_hartleyTransform_eq_zero k ((hf₀.add (integrable_hartleyConv hf₀ hφ)).sub hR)
      fun y ↦ by
        rw [hartleyTransform_sub k (hf₀.add (integrable_hartleyConv hf₀ hφ)) hR,
          hartleyTransform_add k hf₀ (integrable_hartleyConv hf₀ hφ),
          hartleyTransform_hartleyConv k hf₀ hφ, hHf₀ y, hHR y]
        have h1 := h_ne y; field_simp [h1]; ring).mono fun _ ↦ sub_eq_zero.mp
  refine ⟨hf₀_sol, fun f hf ↦ ⟨fun hsol ↦ (ae_eq_zero_of_hartleyTransform_eq_zero k (hf.sub hf₀)
    fun y ↦ ?_).mono fun _ ↦ sub_eq_zero.mp, fun hae ↦ ?_⟩⟩
  · have hH := hartleyTransform_congr_ae k hsol y
    rw [hartleyTransform_add k hf (integrable_hartleyConv hf hφ),
      hartleyTransform_hartleyConv k hf hφ, hHR y] at hH
    rw [hartleyTransform_sub k hf hf₀, sub_eq_zero, hHf₀ y, div_mul_eq_mul_div,
      eq_div_iff (h_ne y)]; linear_combination hH
  · filter_upwards [hae, hf₀_sol] with x hx hsol
    rw [Pi.add_apply, hx, hartleyConv_congr_ae hae (EventuallyEq.refl _ φ) x]; exact hsol
/-- **Existence, uniqueness, and $L^1$-norm estimate for the Fredholm integral equation**
$f + f \underset{H_1}{*} \varphi = \varphi \underset{H_1, F}{*} \xi$ in $L^1(\mathbb{R})$. -/
theorem exists_unique_fredholm_l1 {φ ξ : ℝ → ℂ} (hφ : Integrable φ volume)
    (hξ : Integrable ξ volume) (h_ne : ∀ y : ℝ, 1 + hartleyTransform .H1 φ y ≠ 0) :
    (∃ ℓ : ℝ → ℂ, Integrable ℓ volume ∧ (∀ y : ℝ, hartleyTransform .H1 ℓ y =
      hartleyTransform .H1 φ y / (1 + hartleyTransform .H1 φ y)) ∧ ∀ ℓ' : ℝ → ℂ,
      Integrable ℓ' volume → (∀ y : ℝ, hartleyTransform .H1 ℓ' y =
        hartleyTransform .H1 φ y / (1 + hartleyTransform .H1 φ y)) → ℓ' =ᵐ[volume] ℓ) ∧
    ∀ ℓ : ℝ → ℂ, Integrable ℓ volume → (∀ y : ℝ, hartleyTransform .H1 ℓ y =
      hartleyTransform .H1 φ y / (1 + hartleyTransform .H1 φ y)) →
      let f₀ := hartleyFourierConv ℓ ξ
      Integrable f₀ volume ∧ (f₀ + hartleyConv f₀ φ =ᵐ[volume] hartleyFourierConv φ ξ) ∧
        (∀ f : ℝ → ℂ, Integrable f volume →
          ((f + hartleyConv f φ =ᵐ[volume] hartleyFourierConv φ ξ) ↔ f =ᵐ[volume] f₀)) ∧
        lpNorm 1 f₀ ≤ √(2 / Real.pi) * lpNorm 1 ℓ * lpNorm 1 ξ := by
  refine ⟨?_, fun ℓ hℓ hℓ_eq ↦ ?_⟩
  · obtain ⟨ℓ, hℓ, hℓ_eq⟩ := (wiener_levy_hartleyTransform .H1 hφ).mp h_ne
    exact ⟨ℓ, hℓ, hℓ_eq, fun ℓ' hℓ' hℓ'_eq ↦ (ae_eq_zero_of_hartleyTransform_eq_zero .H1
      (hℓ'.sub hℓ) fun y ↦ by rw [hartleyTransform_sub .H1 hℓ' hℓ, hℓ'_eq y, hℓ_eq y, sub_self]
      ).mono fun _ ↦ sub_eq_zero.mp⟩
  · obtain ⟨hsol, huniq⟩ := fredholm_hartley_core .H1 hφ (integrable_hartleyFourierConv hφ hξ)
      (integrable_hartleyFourierConv hℓ hξ) h_ne (hartley1_hartleyFourierConv hφ hξ) fun y ↦ by
        rw [hartley1_hartleyFourierConv hℓ hξ, hℓ_eq y]
    exact ⟨integrable_hartleyFourierConv hℓ hξ, hsol, huniq,
      lpNorm_one_hartleyFourierConv_le hℓ hξ⟩
/-! ### 4. Green's Operator Calculus for `stdExpKernel` -/
/-- Green's operator $(G u)(x) = \frac{1}{2} \int_{\mathbb{R}} e^{-|x - y|} u(y)\,dy$ on $L^1$. -/
noncomputable def greenOp (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ y : ℝ, (Real.exp (-|x - y|) : ℂ) * u y
/-- Unapplied unfolding equation for `greenOp`. -/
theorem greenOp_def (u : ℝ → ℂ) :
    greenOp u = fun x ↦ (1 / 2 : ℂ) * ∫ y : ℝ, (Real.exp (-|x - y|) : ℂ) * u y := by rfl
/-- Pointwise evaluation of `greenOp`. -/
@[simp, grind =] theorem greenOp_apply (u : ℝ → ℂ) (x : ℝ) :
    greenOp u x = (1 / 2 : ℂ) * ∫ y : ℝ, (Real.exp (-|x - y|) : ℂ) * u y := by rfl
private theorem sqrt_pi_div_two_mul_inv_sqrt_two_pi :
    (1 / (2 * √(2 * Real.pi)) : ℂ) * (2 * (√(Real.pi / 2) : ℂ)) = (1 / 2 : ℂ) := by
  simpa using congrArg Complex.ofReal <| show (1 / (2 * √(2 * Real.pi))) * (2 * √(Real.pi / 2)) =
      1 / 2 by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_div Real.pi_pos.le]
    field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, Real.sqrt_ne_zero'.mpr Real.pi_pos]
    linarith [Real.sq_sqrt zero_le_two]
private theorem norm_cexp_neg_abs_le_one (t : ℝ) : ‖(Real.exp (-|t|) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg t))
private theorem norm_greenOp_le {u : ℝ → ℂ} (hu : Integrable u) (x : ℝ) :
    ‖greenOp u x‖ ≤ ∫ y : ℝ, ‖u y‖ := by
  simp only [greenOp_apply, one_div, norm_mul, norm_inv, Complex.norm_ofNat]
  have hle := (norm_integral_le_integral_norm fun y ↦ (Real.exp (-|x - y|) : ℂ) * u y).trans <|
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hu.norm <|
      Eventually.of_forall fun y ↦ by
        dsimp only; rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_neg_abs_le_one (x - y))
  linarith [norm_nonneg (∫ y : ℝ, (Real.exp (-|x - y|) : ℂ) * u y)]
/-- Right Hartley convolution against `stdExpKernel` reduces to `greenOp`. -/
theorem hartleyConv_stdExpKernel_right (u : ℝ → ℂ) (x : ℝ) :
    hartleyConv u stdExpKernel x = (1 / 2 : ℂ) * ∫ y : ℝ, (Real.exp (-|x - y|) : ℂ) * u y := by
  rw [hartleyConv_apply, show (∫ y : ℝ, u y * (stdExpKernel (x + y) + stdExpKernel (x - y) +
      stdExpKernel (-x + y) - stdExpKernel (-x - y))) =
      (2 * (√(Real.pi / 2) : ℂ)) * ∫ y : ℝ, (Real.exp (-|x - y|) : ℂ) * u y by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [show -x - y = -(x + y) by ring, show -x + y = -(x - y) by ring,
      stdExpKernel_neg, stdExpKernel_neg, stdExpKernel_apply (x - y), Complex.ofReal_mul]; ring,
    ← mul_assoc, sqrt_pi_div_two_mul_inv_sqrt_two_pi]
/-- Right Hartley–Fourier convolution against `stdExpKernel` reduces to `greenOp` on $L^1$. -/
theorem hartleyFourierConv_stdExpKernel_right {u : ℝ → ℂ} (hu : Integrable u volume) (x : ℝ) :
    hartleyFourierConv u stdExpKernel x = (1 / 2 : ℂ) * ∫ y, (Real.exp (-|x - y|) : ℂ) * u y := by
  have hint {v : ℝ → ℂ} (hv : Integrable v) : Integrable (fun y ↦ stdExpKernel y * v y) :=
    hv.bdd_mul (by rw [stdExpKernel_def]; fun_prop : Continuous stdExpKernel).aestronglyMeasurable
      <| Eventually.of_forall fun y ↦ by
        rw [stdExpKernel_apply, Complex.ofReal_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (norm_cexp_neg_abs_le_one y)
  have h12 (s : ℝ) : (∫ y, stdExpKernel y * u (s - y)) = ∫ y, stdExpKernel y * u (s + y) := by
    rw [← integral_neg_eq_self (fun y : ℝ ↦ stdExpKernel y * u (s + y)) volume]
    exact integral_congr_ae <| Eventually.of_forall fun y ↦ by
      dsimp only; rw [stdExpKernel_neg, sub_eq_add_neg]
  rw [hartleyFourierConv_apply, show (∫ y : ℝ, stdExpKernel y * (u (x + y) + u (x - y) +
      Complex.I * u (-x - y) - Complex.I * u (-x + y))) = 2 * ∫ y, stdExpKernel y * u (x - y) by
    rw [show (fun y : ℝ ↦ stdExpKernel y * (u (x + y) + u (x - y) + Complex.I * u (-x - y) -
        Complex.I * u (-x + y))) = fun y ↦ stdExpKernel y * u (x + y) + stdExpKernel y * u (x - y)
        + Complex.I * (stdExpKernel y * u (-x - y)) +
        (-Complex.I) * (stdExpKernel y * u (-x + y)) by ext y; ring,
      integral_add4_aux (hint (hu.comp_add_left x)) (hint (hu.comp_sub_left x))
        ((hint (hu.comp_sub_left (-x))).const_mul _) ((hint (hu.comp_add_left (-x))).const_mul _),
      integral_const_mul, integral_const_mul, ← h12 x, show (fun y ↦ stdExpKernel y * u (-x - y))
        = fun y ↦ stdExpKernel y * u ((-x) - y) from rfl, h12 (-x)]; ring,
    ← integral_sub_left_eq_self (fun y : ℝ ↦ stdExpKernel y * u (x - y)) volume x,
    show (∫ y, stdExpKernel (x - y) * u (x - (x - y))) =
        (√(Real.pi / 2) : ℂ) * ∫ y : ℝ, (Real.exp (-|x - y|) : ℂ) * u y by
      rw [← integral_const_mul]; exact integral_congr_ae <| Eventually.of_forall fun y ↦ by
        dsimp only; rw [sub_sub_cancel, stdExpKernel_apply, Complex.ofReal_mul]; ring,
    ← mul_assoc, ← mul_assoc, mul_assoc (1 / _ : ℂ), sqrt_pi_div_two_mul_inv_sqrt_two_pi]
private theorem integrable_greenOp {u : ℝ → ℂ} (hu : Integrable u) : Integrable (greenOp u) := by
  rw [greenOp_def, ← funext (hartleyFourierConv_stdExpKernel_right hu)]
  exact integrable_hartleyFourierConv hu integrable_stdExpKernel
private theorem hartley1_greenOp {u : ℝ → ℂ} (hu : Integrable u) (y : ℝ) :
    hartleyTransform .H1 (greenOp u) y =
      hartleyTransform .H1 u y * fourierTransform stdExpKernel y := by
  rw [greenOp_def, ← funext (hartleyFourierConv_stdExpKernel_right hu)]
  exact hartley1_hartleyFourierConv hu integrable_stdExpKernel y
private theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h {s t : ℝ} (_ : 0 ≤ s) (hst : s ≤ t) : |Real.exp (-s) - Real.exp (-t)| ≤ |s - t| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    have hm := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith : s - t ≤ 0)))
    have he : Real.exp (-s) * (1 - Real.exp (s - t)) = Real.exp (-s) - Real.exp (-t) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    linarith [Real.add_one_le_exp (s - t)]
  exact (le_total a b).elim (h ha) fun hba ↦ by simpa only [abs_sub_comm] using h hb hba
private noncomputable def greenDerivKer (x y : ℝ) : ℂ :=
  if y < x then -(Real.exp (-|x - y|) : ℂ) else (Real.exp (-|x - y|) : ℂ)
private theorem measurable_greenDerivKer (x : ℝ) : Measurable (greenDerivKer x) :=
  Measurable.ite measurableSet_Iio (Complex.continuous_ofReal.comp (by fun_prop)).measurable.neg
    (Complex.continuous_ofReal.comp (by fun_prop)).measurable
private theorem norm_greenDerivKer (x y : ℝ) : ‖greenDerivKer x y‖ = Real.exp (-|x - y|) := by
  dsimp only [greenDerivKer]; split_ifs <;> simp [Complex.norm_exp]
private theorem integrable_exp_neg_abs_mul {u : ℝ → ℂ} (hu : Integrable u) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (Real.exp (-|x - y|) : ℂ) * u y) volume :=
  hu.bdd_mul (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ norm_cexp_neg_abs_le_one (x - y))
private theorem integrable_greenDerivKer_mul {u : ℝ → ℂ} (hu : Integrable u) (x : ℝ) :
    Integrable (fun y : ℝ ↦ greenDerivKer x y * u y) volume :=
  hu.bdd_mul (measurable_greenDerivKer x).aestronglyMeasurable (Eventually.of_forall
    fun _ ↦ by rw [norm_greenDerivKer]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by simp)))
private theorem integrableOn_cexp_mul_Iic {u : ℝ → ℂ} (hu : Integrable u) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Complex.exp y * u y) (Iic x) volume :=
  hu.integrableOn.bdd_mul
    (Complex.continuous_exp.comp Complex.continuous_ofReal).aestronglyMeasurable.restrict <| by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      rw [Complex.norm_exp, Complex.ofReal_re]; exact Real.exp_le_exp.mpr hy
private theorem integral_Ioi_cexp_neg_eq_Iic (u : ℝ → ℂ) (x : ℝ) :
    (∫ y in Ioi x, Complex.exp (-y) * u y) = ∫ y in Iic (-x), Complex.exp y * u (-y) := by
  rw [← setIntegral_congr_set Iio_ae_eq_Iic, ← integral_indicator measurableSet_Iio,
    ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self _ volume]
  exact integral_congr_ae <| Eventually.of_forall fun y ↦ by
    simp only [indicator_apply, mem_Ioi, mem_Iio, lt_neg, Complex.ofReal_neg, neg_neg]
private theorem hasDerivAt_greenOp_raw {u : ℝ → ℂ} (hu : Integrable u) (x₀ : ℝ) :
    HasDerivAt (greenOp u) ((1 / 2 : ℂ) * ∫ y : ℝ, greenDerivKer x₀ y * u y) x₀ := by
  let F (x y : ℝ) : ℂ := (Real.exp (-|x - y|) : ℂ) * u y
  have h_lip : ∀ᵐ y ∂volume, LipschitzOnWith (Real.nnabs ‖u y‖) (fun x ↦ F x y) univ :=
    Eventually.of_forall fun y x₁ _ x₂ _ ↦ by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]; refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.coe_nnabs, abs_norm, dist_eq_norm, dist_eq_norm, ← sub_mul, norm_mul,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖u y‖]
      exact mul_le_mul_of_nonneg_right ((abs_exp_neg_sub_exp_neg_le (abs_nonneg _)
        (abs_nonneg _)).trans (by
          simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x₁ - y) (x₂ - y)))
        (norm_nonneg _)
  have h_diff : ∀ᵐ y ∂volume, HasDerivAt (fun x ↦ F x y) (greenDerivKer x₀ y * u y) x₀ := by
    filter_upwards [(by simp [ae_iff] : ∀ᵐ y ∂volume, y ≠ x₀)] with y hy
    let s : ℝ := if y < x₀ then -1 else 1
    have hev : (fun x : ℝ ↦ Real.exp (-|x - y|)) =ᶠ[𝓝 x₀] fun x ↦ Real.exp (s * (x - y)) := by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · filter_upwards [Ioi_mem_nhds hlt] with x hx; dsimp only [s]
        rw [ite_eq_left_iff.mpr (absurd hlt), abs_of_pos (sub_pos.mpr hx)]; ring_nf
      · filter_upwards [Iio_mem_nhds hgt] with x hx; dsimp only [s]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
          abs_of_neg (sub_neg.mpr hx)]; ring_nf
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (s * (x - y))) (s * Real.exp (s * (x₀ - y))) x₀ :=
      by simpa [mul_comm, mul_one] using (((hasDerivAt_id x₀).sub_const y).const_mul s).exp
    refine ((hd.congr_of_eventuallyEq hev).ofReal_comp.mul_const (u y)).congr_deriv ?_
    dsimp only [greenDerivKer, s]; split_ifs with hlt
    · simp [abs_of_pos (sub_pos.mpr hlt)]
    · simp [abs_of_neg (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hlt) hy.symm))]
  simpa only [greenOp_def] using ((hasDerivAt_integral_of_dominated_loc_of_lip (F := F)
    (F' := fun y ↦ greenDerivKer x₀ y * u y) (bound := fun y ↦ ‖u y‖) univ_mem
    (Eventually.of_forall fun x ↦ (integrable_exp_neg_abs_mul hu x).aestronglyMeasurable)
    (integrable_exp_neg_abs_mul hu x₀) ((measurable_greenDerivKer x₀).aestronglyMeasurable.mul
      hu.aestronglyMeasurable) h_lip hu.norm h_diff).2).const_mul (1 / 2 : ℂ)
private theorem split_green_integral {u K : ℝ → ℂ} (c_le : ℂ) (x : ℝ)
    (hK_int : Integrable (fun y ↦ K y * u y))
    (h_lt : ∀ y < x, K y = c_le * (Real.exp (-|x - y|) : ℂ))
    (h_gt : ∀ y > x, K y = (Real.exp (-|x - y|) : ℂ)) : (1 / 2 : ℂ) * (∫ y : ℝ, K y * u y) =
      (1 / 2 : ℂ) * c_le * Complex.exp (-x) * (∫ y in Iic x, Complex.exp y * u y) +
        (1 / 2 : ℂ) * Complex.exp x * (∫ y in Ioi x, Complex.exp (-y) * u y) := by
  rw [← compl_Iic (a := x), (integral_add_compl measurableSet_Iic hK_int).symm, compl_Iic,
    show (∫ y in Iic x, K y * u y) =
        c_le * Complex.exp (-x) * ∫ y in Iic x, Complex.exp y * u y by
      rw [← integral_const_mul]; refine setIntegral_congr_ae measurableSet_Iic ?_
      filter_upwards [(by simp [ae_iff] : ∀ᵐ y ∂volume, y ≠ x)] with y hne hy
      rw [h_lt y (lt_of_le_of_ne hy hne), abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hy hne)),
        show -(x - y) = -x + y by ring, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_exp, Complex.ofReal_neg]; ring,
    show (∫ y in Ioi x, K y * u y) = Complex.exp x * ∫ y in Ioi x, Complex.exp (-y) * u y by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [h_gt y hy, abs_of_neg (sub_neg.mpr hy), show -(-(x - y)) = x + -y by ring, Real.exp_add,
        Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg]; ring]
  ring
/-- Explicit derivative formula for the Green's operator `greenOp u` of an integrable function. -/
theorem hasDerivAt_greenOp {u : ℝ → ℂ} (hu : Integrable u volume) (x : ℝ) :
    HasDerivAt (greenOp u) (-(1 / 2 : ℂ) * Complex.exp (-x) * (∫ y in Iic x, Complex.exp y * u y)
      + (1 / 2 : ℂ) * Complex.exp x * (∫ y in Ioi x, Complex.exp (-y) * u y)) x :=
  (hasDerivAt_greenOp_raw hu x).congr_deriv <| by
    simpa only [mul_neg_one] using split_green_integral (-1) x (integrable_greenDerivKer_mul hu x)
      (fun y hy ↦ by dsimp only [greenDerivKer]; rw [ite_eq_left_iff.mpr (absurd hy)]; ring)
      (fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy.le))
/-- `greenOp u` is everywhere differentiable for every $u \in L^1(\mathbb{R})$. -/
theorem differentiable_greenOp {u : ℝ → ℂ} (hu : Integrable u volume) :
    Differentiable ℝ (greenOp u) := fun x ↦ (hasDerivAt_greenOp hu x).differentiableAt
/-- Explicit formula for `deriv (greenOp u)`. -/
theorem deriv_greenOp {u : ℝ → ℂ} (hu : Integrable u volume) (x : ℝ) :
    deriv (greenOp u) x = -(1 / 2 : ℂ) * Complex.exp (-x) * (∫ y in Iic x, Complex.exp y * u y) +
      (1 / 2 : ℂ) * Complex.exp x * (∫ y in Ioi x, Complex.exp (-y) * u y) :=
  (hasDerivAt_greenOp hu x).deriv
private theorem integral_Iic_cexp_eq {u : ℝ → ℂ} (hu : Integrable u) (x : ℝ) :
    (∫ y in Iic x, Complex.exp y * u y) =
      (∫ y in Iic (0 : ℝ), Complex.exp y * u y) + ∫ y in (0 : ℝ)..x, Complex.exp y * u y := by
  have hsp {a b : ℝ} (hab : a ≤ b) : (∫ y in Iic b, Complex.exp y * u y) =
      (∫ y in Iic a, Complex.exp y * u y) + ∫ y in a..b, Complex.exp y * u y := by
    rw [intervalIntegral.integral_of_le hab, ← Iic_union_Ioc_eq_Iic hab]
    exact setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr h1) h2.1)
      measurableSet_Ioc (integrableOn_cexp_mul_Iic hu a)
      ((integrableOn_cexp_mul_Iic hu b).mono_set Ioc_subset_Iic_self)
  exact (le_total 0 x).elim hsp fun hx ↦ by rw [intervalIntegral.integral_symm x 0, hsp hx]; abel
/-- `greenOp u` is $C^1$ on $\mathbb{R}$ for every $u \in L^1(\mathbb{R})$. -/
theorem contDiff_one_greenOp {u : ℝ → ℂ} (hu : Integrable u volume) :
    ContDiff ℝ 1 (greenOp u) := by
  have hcIic {v : ℝ → ℂ} (hv : Integrable v) :
      Continuous (fun x : ℝ ↦ ∫ y in Iic x, Complex.exp y * v y) := by
    rw [funext (integral_Iic_cexp_eq hv)]; refine continuous_const.add ?_
    exact intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_iff.mpr
      ((integrableOn_cexp_mul_Iic hv (max a b)).mono_set fun _ h ↦ h.2)) 0
  rw [contDiff_one_iff_deriv]; refine ⟨differentiable_greenOp hu, ?_⟩
  rw [funext (deriv_greenOp hu)]; simp_rw [integral_Ioi_cexp_neg_eq_Iic u]
  exact ((continuous_const.mul (Complex.continuous_exp.comp Complex.continuous_ofReal.neg)).mul
    (hcIic hu)).add ((continuous_const.mul (Complex.continuous_exp.comp
      Complex.continuous_ofReal)).mul ((hcIic hu.comp_neg).comp continuous_neg))
private theorem tendsto_greenOp_and_deriv {u : ℝ → ℂ} (hu : Integrable u) {l : Filter ℝ}
    [l.IsCountablyGenerated] (hl : Tendsto (fun x : ℝ ↦ |x|) l atTop) :
    Tendsto (greenOp u) l (𝓝 0) ∧ Tendsto (deriv (greenOp u)) l (𝓝 0) := by
  have hexp (y : ℝ) : Tendsto (fun x : ℝ ↦ Real.exp (-|x - y|)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <| tendsto_atTop_mono
      (fun x : ℝ ↦ by linarith [abs_sub_abs_le_abs_sub x y])
      (hl.atTop_add (tendsto_const_nhds (x := -|y|)))
  have hdom (K : ℝ → ℝ → ℂ) (hmeas : ∀ x, AEStronglyMeasurable (fun y ↦ K x y * u y) volume)
      (hnorm : ∀ x y, ‖K x y‖ = Real.exp (-|x - y|)) :
      Tendsto (fun x : ℝ ↦ (1 / 2 : ℂ) * ∫ y : ℝ, K x y * u y) l (𝓝 0) := by
    simpa only [integral_zero, mul_zero] using (tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ ‖u y‖) (Eventually.of_forall hmeas)
      (Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦ by
        rw [norm_mul, hnorm]; exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (x - y)]))) hu.norm
      (Eventually.of_forall fun y ↦ squeeze_zero_norm (fun x ↦ by rw [norm_mul, hnorm])
        (by simpa only [zero_mul] using (hexp y).mul_const ‖u y‖))).const_mul (1 / 2 : ℂ)
  refine ⟨hdom (fun x y ↦ (Real.exp (-|x - y|) : ℂ))
    (fun x ↦ (integrable_exp_neg_abs_mul hu x).aestronglyMeasurable)
    (fun _ _ ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]), ?_⟩
  rw [show deriv (greenOp u) = fun x : ℝ ↦ (1 / 2 : ℂ) * ∫ y : ℝ, greenDerivKer x y * u y from
    funext fun x ↦ (hasDerivAt_greenOp_raw hu x).deriv]
  exact hdom greenDerivKer (fun x ↦ (integrable_greenDerivKer_mul hu x).aestronglyMeasurable)
    norm_greenDerivKer
/-- `greenOp u x → 0` as `x → +∞` for every $u \in L^1(\mathbb{R})$. -/
theorem tendsto_greenOp_atTop {u : ℝ → ℂ} (hu : Integrable u volume) :
    Tendsto (greenOp u) atTop (𝓝 0) := (tendsto_greenOp_and_deriv hu tendsto_abs_atTop_atTop).1
/-- `greenOp u x → 0` as `x → -∞` for every $u \in L^1(\mathbb{R})$. -/
theorem tendsto_greenOp_atBot {u : ℝ → ℂ} (hu : Integrable u volume) :
    Tendsto (greenOp u) atBot (𝓝 0) := (tendsto_greenOp_and_deriv hu tendsto_abs_atBot_atTop).1
/-- `deriv (greenOp u) x → 0` as `x → +∞` for every $u \in L^1(\mathbb{R})$. -/
theorem tendsto_deriv_greenOp_atTop {u : ℝ → ℂ} (hu : Integrable u volume) :
    Tendsto (deriv (greenOp u)) atTop (𝓝 0) :=
  (tendsto_greenOp_and_deriv hu tendsto_abs_atTop_atTop).2
/-- `deriv (greenOp u) x → 0` as `x → -∞` for every $u \in L^1(\mathbb{R})$. -/
theorem tendsto_deriv_greenOp_atBot {u : ℝ → ℂ} (hu : Integrable u volume) :
    Tendsto (deriv (greenOp u)) atBot (𝓝 0) :=
  (tendsto_greenOp_and_deriv hu tendsto_abs_atBot_atTop).2
private theorem hasDerivAt_deriv_greenOp_at {u : ℝ → ℂ} (hu : Integrable u) {x : ℝ}
    (hd1 : HasDerivAt (fun t : ℝ ↦ ∫ y in 0..t, Complex.exp y * u y) (Complex.exp x * u x) x)
    (hd2 : HasDerivAt (fun t : ℝ ↦ ∫ y in 0..t, Complex.exp y * u (-y))
      (Complex.exp ((-x : ℝ) : ℂ) * u (-(-x))) (-x)) :
    HasDerivAt (deriv (greenOp u)) (greenOp u x - u x) x := by
  have hIic {v : ℝ → ℂ} (hv : Integrable v) {s : ℝ} {c : ℂ}
      (hd : HasDerivAt (fun t : ℝ ↦ ∫ y in 0..t, Complex.exp y * v y) c s) :
      HasDerivAt (fun t : ℝ ↦ ∫ y in Iic t, Complex.exp y * v y) c s := by
    rw [funext (integral_Iic_cexp_eq hv)]; exact ((hasDerivAt_const s _).add hd).congr_deriv
      (zero_add _)
  have hR : HasDerivAt (fun t : ℝ ↦ ∫ y in Ioi t, Complex.exp (-y) * u y)
      (-(Complex.exp (-x) * u x)) x := by
    rw [funext (integral_Ioi_cexp_neg_eq_Iic u)]; exact (((hIic hu.comp_neg (by
      simpa only [Complex.ofReal_neg, neg_neg] using hd2)).scomp x (hasDerivAt_neg x)
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  rw [funext (deriv_greenOp hu)]
  refine (((show HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℂ) * Complex.exp (-t))
      ((1 / 2 : ℂ) * Complex.exp (-x)) x by simpa [mul_assoc] using
      (((Complex.ofRealCLM.hasDerivAt (x := x)).neg).cexp.const_mul (-(1 / 2 : ℂ)))).mul
      (hIic hu hd1)).add
    ((show HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℂ) * Complex.exp t) ((1 / 2 : ℂ) * Complex.exp x) x
      by simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).cexp.const_mul (1 / 2 : ℂ))).mul
      hR)).congr_deriv ?_
  have hg0 : greenOp u x = (1 / 2 : ℂ) * Complex.exp (-x) * (∫ y in Iic x, Complex.exp y * u y) +
      (1 / 2 : ℂ) * Complex.exp x * (∫ y in Ioi x, Complex.exp (-y) * u y) := by
    simpa only [greenOp_apply, mul_one] using split_green_integral 1 x
      (integrable_exp_neg_abs_mul hu x) (fun _ _ ↦ (one_mul _).symm) (fun _ _ ↦ rfl)
  have he : Complex.exp (-x) * Complex.exp x = 1 := by rw [← Complex.exp_add]; simp
  linear_combination -hg0 - (u x) * he
/-- Almost-everywhere Green's identity $(1 - \frac{d^2}{dx^2})(G u)(x) = u(x)$ on $L^1$. -/
theorem greenOp_sub_deriv_deriv_ae {u : ℝ → ℂ} (hu : Integrable u volume) :
    (fun x : ℝ ↦ greenOp u x - deriv (deriv (greenOp u)) x) =ᵐ[volume] u := by
  have hloc {v : ℝ → ℂ} (hv : Integrable v) :
      LocallyIntegrable (fun y : ℝ ↦ Complex.exp y * v y) :=
    fun x ↦ ⟨Iic (x + 1), Iic_mem_nhds (by linarith), integrableOn_cexp_mul_Iic hv (x + 1)⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (hloc hu),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (LocallyIntegrable.ae_hasDerivAt_integral (hloc (v := fun y ↦ u (-y)) hu.comp_neg))]
    with x hx1 hx2; rw [(hasDerivAt_deriv_greenOp_at hu (hx1 0) (hx2 0)).deriv]; ring
private theorem hasDerivAt_deriv_greenOp_of_continuous {u : ℝ → ℂ} (hu_cont : Continuous u)
    (hu : Integrable u) (x : ℝ) : HasDerivAt (deriv (greenOp u)) (greenOp u x - u x) x := by
  have hftc {v : ℝ → ℂ} (hv : Continuous v) (z : ℝ) :
      HasDerivAt (fun t : ℝ ↦ ∫ y in 0..t, Complex.exp y * v y) (Complex.exp z * v z) z := by
    have hf := (Complex.continuous_exp.comp Complex.continuous_ofReal).mul hv
    exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 z)
      (hf.stronglyMeasurableAtFilter volume (𝓝 z)) hf.continuousAt
  exact hasDerivAt_deriv_greenOp_at hu (hftc hu_cont x)
    (hftc (v := fun y ↦ u (-y)) (hu_cont.comp continuous_neg) (-x))
/-- For continuous $u \in L^1(\mathbb{R})$, `greenOp u` is $C^2$ on $\mathbb{R}$. -/
theorem contDiff_two_greenOp_of_continuous {u : ℝ → ℂ} (hu_cont : Continuous u)
    (hu : Integrable u volume) : ContDiff ℝ 2 (greenOp u) := by
  have hd2 := hasDerivAt_deriv_greenOp_of_continuous hu_cont hu
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨differentiable_greenOp hu, by simp, contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hd2 x).differentiableAt, ?_⟩⟩
  rw [show deriv (deriv (greenOp u)) = fun x ↦ greenOp u x - u x from
    funext fun x ↦ (hd2 x).deriv]
  exact (differentiable_greenOp hu).continuous.sub hu_cont
/-- For continuous $u \in L^1(\mathbb{R})$, $(1 - \frac{d^2}{dx^2})(G u)(x) = u(x)$ everywhere. -/
theorem greenOp_sub_deriv_deriv_of_continuous {u : ℝ → ℂ} (hu_cont : Continuous u)
    (hu : Integrable u volume) (x : ℝ) : greenOp u x - deriv (deriv (greenOp u)) x = u x := by
  rw [(hasDerivAt_deriv_greenOp_of_continuous hu_cont hu x).deriv]; ring
/-! ### 5. $L^1$-Solutions for Barbashin's Equations -/
private theorem hartleyConv_stdExp_sub_dd_ae {f : ℝ → ℂ} (hf : Integrable f) :
    (fun x : ℝ ↦ hartleyConv f stdExpKernel x -
      deriv (deriv (hartleyConv f stdExpKernel)) x) =ᵐ[volume] f := by
  rw [funext (hartleyConv_stdExpKernel_right f)]; exact greenOp_sub_deriv_deriv_ae hf
/-- Spectral identity for $(1 - \frac{d^2}{dx^2})(f \underset{H_k}{*} \sqrt{\pi/2}\,e^{-|t|})$. -/
theorem hartleyTransform_one_sub_deriv_deriv_hartleyConv_stdExpKernel (k : HartleyKind)
    {f : ℝ → ℂ} (hf : Integrable f volume) (y : ℝ) :
    hartleyTransform k (fun x : ℝ ↦ hartleyConv f stdExpKernel x -
      deriv (deriv (hartleyConv f stdExpKernel)) x) y =
      (1 + (y : ℂ) ^ 2) * hartleyTransform k (hartleyConv f stdExpKernel) y := by
  have h1y : (1 : ℂ) + (y : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
    have h := congrArg Complex.re h0; simp [← Complex.ofReal_pow] at h; nlinarith [sq_nonneg y]
  rw [hartleyTransform_congr_ae k (hartleyConv_stdExp_sub_dd_ae hf),
    hartleyTransform_hartleyConv k hf integrable_stdExpKernel,
    hartleyTransform_stdExpKernel k y]; field_simp [h1y]
/-- **Existence, uniqueness, and $L^1$-norm estimate for Barbashin's equation** in $L^1$. -/
theorem exists_unique_barbashin_l1 (k : HartleyKind) {ξ h : ℝ → ℂ} (hξ : Integrable ξ volume)
    (hh : Integrable h volume) (h_ne : ∀ y : ℝ, 1 + hartleyTransform k h y ≠ 0) :
    (∃ η : ℝ → ℂ, Integrable η volume ∧
      ∀ y : ℝ, hartleyTransform k η y = hartleyTransform k h y / (1 + hartleyTransform k h y)) ∧
    ∀ η : ℝ → ℂ, Integrable η volume →
      (∀ y : ℝ, hartleyTransform k η y = hartleyTransform k h y / (1 + hartleyTransform k h y)) →
      let f₀ := hartleyConv η ξ
      Integrable f₀ volume ∧ ((fun x : ℝ ↦ hartleyConv f₀ stdExpKernel x -
        deriv (deriv (hartleyConv f₀ stdExpKernel)) x) + hartleyConv f₀ h =ᵐ[volume]
        hartleyConv h ξ) ∧ (∀ f : ℝ → ℂ, Integrable f volume →
        (((fun x : ℝ ↦ hartleyConv f stdExpKernel x -
          deriv (deriv (hartleyConv f stdExpKernel)) x) + hartleyConv f h =ᵐ[volume]
          hartleyConv h ξ) ↔ f =ᵐ[volume] f₀)) ∧
      lpNorm 1 f₀ ≤ √(2 / Real.pi) * lpNorm 1 η * lpNorm 1 ξ := by
  refine ⟨(wiener_levy_hartleyTransform k hh).mp h_ne, fun η hη hη_eq ↦ ?_⟩
  have hred {f : ℝ → ℂ} (hf : Integrable f) : ((fun x : ℝ ↦ hartleyConv f stdExpKernel x -
      deriv (deriv (hartleyConv f stdExpKernel)) x) + hartleyConv f h =ᵐ[volume]
      hartleyConv h ξ) ↔ (f + hartleyConv f h =ᵐ[volume] hartleyConv h ξ) := by
    have hs := (hartleyConv_stdExp_sub_dd_ae hf).add (EventuallyEq.refl _ (hartleyConv f h))
    exact ⟨hs.symm.trans, hs.trans⟩
  obtain ⟨hf₀_base, huniq⟩ := fredholm_hartley_core k hh (integrable_hartleyConv hh hξ)
    (integrable_hartleyConv hη hξ) h_ne (hartleyTransform_hartleyConv k hh hξ) fun y ↦ by
      rw [hartleyTransform_hartleyConv k hη hξ, hη_eq y]
  exact ⟨integrable_hartleyConv hη hξ, (hred (integrable_hartleyConv hη hξ)).mpr hf₀_base,
    fun f hf ↦ (hred hf).trans (huniq f hf), lpNorm_one_hartleyConv_le hη hξ⟩
/-! ### 6. The Cauchy-Type Initial Value Problem -/
/-- Solution predicate for the Cauchy-type initial value problem on $\mathbb{R}$. -/
def IsCauchyTypeSolution (g h f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 f ∧ Integrable f volume ∧ ContDiff ℝ 2 (hartleyFourierConv f g) ∧
    (∀ x : ℝ, f x - deriv (deriv f) x + (hartleyFourierConv f g x -
      deriv (deriv (hartleyFourierConv f g)) x) = hartleyFourierConv h g x) ∧
    Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) ∧ Tendsto (deriv f) atTop (𝓝 0) ∧
    Tendsto (deriv f) atBot (𝓝 0)
/-- Unapplied unfolding equation for `IsCauchyTypeSolution`. -/
theorem isCauchyTypeSolution_def (g h : ℝ → ℂ) : IsCauchyTypeSolution g h = fun f ↦
    ContDiff ℝ 2 f ∧ Integrable f volume ∧ ContDiff ℝ 2 (hartleyFourierConv f g) ∧
    (∀ x : ℝ, f x - deriv (deriv f) x + (hartleyFourierConv f g x -
      deriv (deriv (hartleyFourierConv f g)) x) = hartleyFourierConv h g x) ∧
    Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) ∧ Tendsto (deriv f) atTop (𝓝 0) ∧
    Tendsto (deriv f) atBot (𝓝 0) := by rfl
/-- Characterization of `IsCauchyTypeSolution`. -/
@[simp, grind =] theorem isCauchyTypeSolution_iff (g h f : ℝ → ℂ) :
    IsCauchyTypeSolution g h f ↔ ContDiff ℝ 2 f ∧ Integrable f volume ∧
      ContDiff ℝ 2 (hartleyFourierConv f g) ∧ (∀ x : ℝ, f x - deriv (deriv f) x +
        (hartleyFourierConv f g x - deriv (deriv (hartleyFourierConv f g)) x) =
        hartleyFourierConv h g x) ∧ Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) ∧
      Tendsto (deriv f) atTop (𝓝 0) ∧ Tendsto (deriv f) atBot (𝓝 0) := by rfl
private theorem continuous_and_bdd_hartleyFourierConv {u v : ℝ → ℂ} (hu_cont : Continuous u)
    {M : ℝ} (hu_bdd : ∀ x, ‖u x‖ ≤ M) (hv : Integrable v) :
    Continuous (hartleyFourierConv u v) ∧ ∃ C : ℝ, ∀ x, ‖hartleyFourierConv u v x‖ ≤ C := by
  let F (x y : ℝ) : ℂ :=
    v y * (u (x + y) + u (x - y) + Complex.I * u (-x - y) - Complex.I * u (-x + y))
  have hF_bd (x y : ℝ) : ‖F x y‖ ≤ 4 * M * ‖v y‖ := by
    dsimp only [F]; rw [norm_mul, mul_comm (4 * M)]; refine mul_le_mul_of_nonneg_left ?_ (by simp)
    have h4 := norm_add4_le (u (x + y)) (u (x - y)) (Complex.I * u (-x - y))
      (-(Complex.I * u (-x + y)))
    rw [← sub_eq_add_neg] at h4; simp only [norm_neg, norm_mul, Complex.norm_I, one_mul] at h4
    linarith [hu_bdd (x + y), hu_bdd (x - y), hu_bdd (-x - y), hu_bdd (-x + y)]
  have hcont_int : Continuous (fun x : ℝ ↦ ∫ y : ℝ, F x y) :=
    continuous_of_dominated (bound := fun y ↦ 4 * M * ‖v y‖)
      (fun x ↦ hv.aestronglyMeasurable.mul (by fun_prop : Continuous fun y ↦
        u (x + y) + u (x - y) + Complex.I * u (-x - y) - Complex.I * u (-x + y)
        ).aestronglyMeasurable) (fun x ↦ Eventually.of_forall (hF_bd x))
      (hv.norm.const_mul (4 * M)) (Eventually.of_forall fun y ↦ by dsimp only [F]; fun_prop)
  refine ⟨by rw [hartleyFourierConv_def]; exact continuous_const.mul hcont_int,
    ‖(1 / (2 * √(2 * Real.pi)) : ℂ)‖ * ∫ y : ℝ, 4 * M * ‖v y‖, fun x ↦ ?_⟩
  rw [hartleyFourierConv_apply, norm_mul]; exact mul_le_mul_of_nonneg_left
    ((norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hv.norm.const_mul (4 * M))
      (Eventually.of_forall (hF_bd x)))) (norm_nonneg _)
private theorem diffs_of_contDiff_two {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) :
    Differentiable ℝ w ∧ Differentiable ℝ (deriv w) := by
  obtain ⟨hw1, -, hw1_cd⟩ := contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) w
    from hw)
  exact ⟨hw1, (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (deriv w)
    from hw1_cd)).1⟩
private theorem deriv_deriv_add_sub_of_contDiff_two {u v : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (x : ℝ) :
    deriv (deriv (u + v)) x = deriv (deriv u) x + deriv (deriv v) x ∧
      deriv (deriv (u - v)) x = deriv (deriv u) x - deriv (deriv v) x := by
  obtain ⟨u1, u2⟩ := diffs_of_contDiff_two hu; obtain ⟨v1, v2⟩ := diffs_of_contDiff_two hv
  exact ⟨by rw [show deriv (u + v) = _ from funext fun t ↦ deriv_add (u1 t) (v1 t)]
            exact deriv_add (u2 x) (v2 x),
    by rw [show deriv (u - v) = _ from funext fun t ↦ deriv_sub (u1 t) (v1 t)]
       exact deriv_sub (u2 x) (v2 x)⟩
private theorem eq_zero_of_contDiff_two_sub_deriv_deriv_eq_zero {v : ℝ → ℂ}
    (hv_smooth : ContDiff ℝ 2 v) (hv_int : Integrable v)
    (hv_eq : ∀ x, v x - deriv (deriv v) x = 0) : v = 0 := by
  obtain ⟨hv_diff, hv'_diff⟩ := diffs_of_contDiff_two hv_smooth
  let g_s (s : ℝ) (x : ℝ) : ℂ := Complex.exp (s * x) * (v x - s * deriv v x)
  have hg_const {s : ℝ} (hs : s ^ 2 = 1) (x : ℝ) : g_s s x = g_s s 0 := by
    have hd (t : ℝ) : HasDerivAt (g_s s) 0 t := by
      refine ((show HasDerivAt (fun r : ℝ ↦ Complex.exp (s * r)) ((s : ℂ) * Complex.exp (s * t)) t
        by simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (s : ℂ)).cexp).mul ((hv_diff t).hasDerivAt.sub
          ((hv'_diff t).hasDerivAt.const_mul (s : ℂ)))).congr_deriv ?_
      have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
      change (s : ℂ) * Complex.exp (s * t) * (v t - s * deriv v t) +
        Complex.exp (s * t) * (deriv v t - s * deriv (deriv v) t) = 0
      linear_combination (s : ℂ) * Complex.exp (s * t) * hv_eq t -
        Complex.exp (s * t) * deriv v t * hsC
    exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) x 0
  have hrep (x : ℝ) : 2 * v x = g_s (-1) 0 * Complex.exp x + g_s 1 0 * Complex.exp (-x) := by
    rw [← hg_const (by norm_num) x, ← hg_const (by norm_num) x]; dsimp only [g_s]; push_cast
    have he : Complex.exp (-x) * Complex.exp x = 1 := by rw [← Complex.exp_add]; simp
    simp only [neg_one_mul, one_mul]; linear_combination -2 * v x * he
  have hvanish (c₁ c₂ : ℂ) (w : ℝ → ℂ) (hw : Integrable w)
      (hw_rep : ∀ x : ℝ, 2 * w x = c₁ * Complex.exp x + c₂ * Complex.exp (-x)) : c₁ = 0 := by
    by_contra hc₁
    have hexp_int : IntegrableOn (fun x : ℝ ↦ c₂ * Complex.exp (-x)) (Ici (0 : ℝ)) :=
      ((integrable_exp_neg_mul_abs zero_lt_one).const_mul c₂).integrableOn.congr_fun (fun x hx ↦
        by dsimp only; rw [one_mul, abs_of_nonneg hx, Complex.ofReal_exp, Complex.ofReal_neg])
        measurableSet_Ici
    have hexp_pos : IntegrableOn (fun x : ℝ ↦ Complex.exp x) (Ici (0 : ℝ)) :=
      (show IntegrableOn _ (Ici (0 : ℝ)) volume from
        (((hw.const_mul 2).integrableOn.sub hexp_int).const_mul c₁⁻¹)).congr_fun (fun x _ ↦ by
          change c₁⁻¹ * (2 * w x - c₂ * Complex.exp (-x)) = _
          rw [hw_rep x, add_sub_cancel_right, inv_mul_cancel_left₀ hc₁]) measurableSet_Ici
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici (0 : ℝ)) :=
      hexp_pos.norm.mono' aemeasurable_const.aestronglyMeasurable <| by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 0 ≤ x)
        rw [Real.norm_of_nonneg zero_le_one, Complex.norm_exp, Complex.ofReal_re]
        exact Real.one_le_exp hx
    exact absurd hconst (by simp)
  have ha0 := hvanish (g_s (-1) 0) (g_s 1 0) v hv_int hrep
  have hb0 := hvanish (g_s 1 0) (g_s (-1) 0) (fun x ↦ v (-x)) hv_int.comp_neg fun x ↦ by
    simpa [neg_neg, add_comm] using hrep (-x)
  ext x; simpa [ha0, hb0] using hrep x
private theorem eq_of_continuous_of_hartley1_eq {u v : ℝ → ℂ} (hu_c : Continuous u)
    (hv_c : Continuous v) (hu : Integrable u) (hv : Integrable v)
    (hH : ∀ y : ℝ, hartleyTransform .H1 u y = hartleyTransform .H1 v y) : u = v :=
  sub_eq_zero.mp <| eq_zero_of_continuous_of_hartleyTransform_eq_zero .H1 (hu_c.sub hv_c)
    (hu.sub hv) fun y ↦ by rw [hartleyTransform_sub .H1 hu hv, hH y, sub_self]
private theorem cauchyTypeSolution_core {g h ξ : ℝ → ℂ} (hg : Integrable g) (hh : Integrable h)
    (h_ne : ∀ y, 1 + fourierTransform g y ≠ 0) (hξ : Integrable ξ)
    (hξ_eq : ∀ y, fourierTransform ξ y = fourierTransform g y / (1 + fourierTransform g y))
    (hG_c : Continuous (hartleyFourierConv h ξ)) {MG : ℝ}
    (hMG : ∀ x, ‖hartleyFourierConv h ξ x‖ ≤ MG) (hhg_c : Continuous (hartleyFourierConv h g)) :
    let f₀ := hartleyFourierConv (hartleyFourierConv h ξ) stdExpKernel
    IsCauchyTypeSolution g h f₀ ∧ (∀ f : ℝ → ℂ, IsCauchyTypeSolution g h f ↔ f = f₀) ∧
      lpNorm 1 f₀ ≤ 2 * √(2 / Real.pi) * lpNorm 1 h * lpNorm 1 ξ := by
  let G := hartleyFourierConv h ξ; let f₀ := hartleyFourierConv G stdExpKernel
  have hG := integrable_hartleyFourierConv hh hξ; have hGg := integrable_hartleyFourierConv hG hg
  have hhg := integrable_hartleyFourierConv hh hg
  obtain ⟨hGg_c, -, -⟩ := continuous_and_bdd_hartleyFourierConv hG_c hMG hg
  have hf₀_eq : f₀ = greenOp G := funext (hartleyFourierConv_stdExpKernel_right hG)
  have hf₀i : Integrable f₀ := hf₀_eq ▸ integrable_greenOp hG
  have hf₀s : ContDiff ℝ 2 f₀ := hf₀_eq ▸ contDiff_two_greenOp_of_continuous hG_c hG
  have hf₀g_eq : hartleyFourierConv f₀ g = greenOp (hartleyFourierConv G g) :=
    eq_of_continuous_of_hartley1_eq (continuous_and_bdd_hartleyFourierConv hf₀s.continuous
      (fun x ↦ hf₀_eq ▸ norm_greenOp_le hG x) hg).1
      (contDiff_two_greenOp_of_continuous hGg_c hGg).continuous
      (integrable_hartleyFourierConv hf₀i hg) (integrable_greenOp hGg) fun y ↦ by
        rw [hartley1_hartleyFourierConv hf₀i hg, hf₀_eq, hartley1_greenOp hG,
          hartley1_greenOp hGg, hartley1_hartleyFourierConv hG hg]; ring
  have hG_add : ∀ x : ℝ, G x + hartleyFourierConv G g x = hartleyFourierConv h g x :=
    congr_fun <| eq_of_continuous_of_hartley1_eq (u := G + hartleyFourierConv G g)
      (hG_c.add hGg_c) hhg_c (hG.add hGg) hhg fun y ↦ by
        rw [hartleyTransform_add .H1 hG hGg, hartley1_hartleyFourierConv hG hg,
          hartley1_hartleyFourierConv hh hξ, hartley1_hartleyFourierConv hh hg, hξ_eq y]
        have h1 := h_ne y; field_simp [h1]
  have hf₀_sol : IsCauchyTypeSolution g h f₀ := (isCauchyTypeSolution_iff g h f₀).mpr
    ⟨hf₀s, hf₀i, hf₀g_eq ▸ contDiff_two_greenOp_of_continuous hGg_c hGg,
      fun x ↦ by rw [hf₀g_eq, greenOp_sub_deriv_deriv_of_continuous hGg_c hGg x, hf₀_eq,
        greenOp_sub_deriv_deriv_of_continuous hG_c hG x, hG_add x],
      hf₀_eq ▸ tendsto_greenOp_atTop hG, hf₀_eq ▸ tendsto_greenOp_atBot hG,
      hf₀_eq ▸ tendsto_deriv_greenOp_atTop hG, hf₀_eq ▸ tendsto_deriv_greenOp_atBot hG⟩
  have hnorm : lpNorm 1 f₀ ≤ 2 * √(2 / Real.pi) * lpNorm 1 h * lpNorm 1 ξ := by
    have hstd : √(2 / Real.pi) * lpNorm 1 stdExpKernel = 2 := by
      rw [lpNorm_one_eq_integral_norm integrable_stdExpKernel, integral_norm_stdExpKernel,
        ← Real.sqrt_mul (by positivity), show 2 / Real.pi * (2 * Real.pi) = 2 ^ 2 by
          have := Real.pi_ne_zero; field_simp, Real.sqrt_sq zero_le_two]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (lpNorm_one_hartleyFourierConv_le hh hξ) (by positivity : 0 ≤ √(2 / Real.pi)))
      (lpNorm_nonneg 1 stdExpKernel)
    linarith [lpNorm_one_hartleyFourierConv_le hG integrable_stdExpKernel,
      congrArg (fun c ↦ c * (√(2 / Real.pi) * lpNorm 1 h * lpNorm 1 ξ)) hstd]
  refine ⟨hf₀_sol, fun f ↦ ⟨fun hf_sol ↦ ?_, fun hEq ↦ hEq ▸ hf₀_sol⟩, hnorm⟩
  rcases (isCauchyTypeSolution_iff g h f).mp hf_sol with ⟨hf_s, hf_i, hfg_s, hfeq, -⟩
  let u := f + hartleyFourierConv f g; have hu_s : ContDiff ℝ 2 u := hf_s.add hfg_s
  have hgr_s := contDiff_two_greenOp_of_continuous hhg_c hhg
  have hu_eq : u = greenOp (hartleyFourierConv h g) :=
    sub_eq_zero.mp <| eq_zero_of_contDiff_two_sub_deriv_deriv_eq_zero (hu_s.sub hgr_s)
      ((hf_i.add (integrable_hartleyFourierConv hf_i hg)).sub (integrable_greenOp hhg)) fun x ↦ by
        rw [(deriv_deriv_add_sub_of_contDiff_two hu_s hgr_s x).2]
        dsimp only [u, Pi.add_apply, Pi.sub_apply]
        linear_combination hfeq x - (deriv_deriv_add_sub_of_contDiff_two hf_s hfg_s x).1 -
          greenOp_sub_deriv_deriv_of_continuous hhg_c hhg x
  refine eq_of_continuous_of_hartley1_eq hf_s.continuous hf₀s.continuous hf_i hf₀i fun y ↦ ?_
  have hHu := congrArg (fun fn ↦ hartleyTransform .H1 fn y) hu_eq; dsimp only [u] at hHu
  rw [hartleyTransform_add .H1 hf_i (integrable_hartleyFourierConv hf_i hg),
    hartley1_hartleyFourierConv hf_i hg, hartley1_greenOp hhg,
    hartley1_hartleyFourierConv hh hg] at hHu
  rw [hartley1_hartleyFourierConv hG integrable_stdExpKernel,
    hartley1_hartleyFourierConv hh hξ, hξ_eq y]
  have h1 := h_ne y; apply mul_right_cancel₀ h1; field_simp [h1]; linear_combination hHu
/-- Sharp existence, uniqueness, and $L^1$-norm bound for bounded continuous $h \in L^1$. -/
theorem existsUnique_cauchyTypeSolution_of_continuous {g h : ℝ → ℂ} (hg : Integrable g volume)
    (hh_cont : Continuous h) (hh_int : Integrable h volume) (hh_bdd : ∃ M : ℝ, ∀ x : ℝ, ‖h x‖ ≤ M)
    (h_ne : ∀ y : ℝ, 1 + fourierTransform g y ≠ 0) : (∃ ξ : ℝ → ℂ, Integrable ξ volume ∧
      ∀ y : ℝ, fourierTransform ξ y = fourierTransform g y / (1 + fourierTransform g y)) ∧
    ∀ ξ : ℝ → ℂ, Integrable ξ volume →
      (∀ y : ℝ, fourierTransform ξ y = fourierTransform g y / (1 + fourierTransform g y)) →
      let f₀ := hartleyFourierConv (hartleyFourierConv h ξ) stdExpKernel
      IsCauchyTypeSolution g h f₀ ∧ (∀ f : ℝ → ℂ, IsCauchyTypeSolution g h f ↔ f = f₀) ∧
        lpNorm 1 f₀ ≤ 2 * √(2 / Real.pi) * lpNorm 1 h * lpNorm 1 ξ := by
  refine ⟨(wiener_levy_fourierTransform hg).mp h_ne, fun ξ hξ hξ_eq ↦ ?_⟩
  obtain ⟨Mh, hMh⟩ := hh_bdd; obtain ⟨hG_c, _, hMG⟩ := continuous_and_bdd_hartleyFourierConv
    hh_cont hMh hξ
  exact cauchyTypeSolution_core hg hh_int h_ne hξ hξ_eq hG_c hMG
    (continuous_and_bdd_hartleyFourierConv hh_cont hMh hg).1
/-- **Existence, uniqueness, and $L^1$-norm bound for the Cauchy-type IVP** in $C^2 \cap L^1$. -/
theorem existsUnique_cauchyTypeSolution {g h : ℝ → ℂ} (hg : Integrable g volume)
    (hh_smooth : ContDiff ℝ 2 h) (hh_int : Integrable h volume)
    (hh' : Integrable (deriv h) volume) (hh'' : Integrable (deriv (deriv h)) volume)
    (h_ne : ∀ y : ℝ, 1 + fourierTransform g y ≠ 0) : (∃ ξ : ℝ → ℂ, Integrable ξ volume ∧
      ∀ y : ℝ, fourierTransform ξ y = fourierTransform g y / (1 + fourierTransform g y)) ∧
    ∀ ξ : ℝ → ℂ, Integrable ξ volume →
      (∀ y : ℝ, fourierTransform ξ y = fourierTransform g y / (1 + fourierTransform g y)) →
      let f₀ := hartleyFourierConv (hartleyFourierConv h ξ) stdExpKernel
      IsCauchyTypeSolution g h f₀ ∧ (∀ f : ℝ → ℂ, IsCauchyTypeSolution g h f ↔ f = f₀) ∧
        lpNorm 1 f₀ ≤ 2 * √(2 / Real.pi) * lpNorm 1 h * lpNorm 1 ξ := by
  refine ⟨(wiener_levy_fourierTransform hg).mp h_ne, fun ξ hξ hξ_eq ↦ ?_⟩
  have hG_diff := differentiable_hartleyFourierConv hh_smooth hh' hh'' hξ
  have hG_deriv := integrable_deriv_hartleyFourierConv hh_smooth hh' hh'' hξ
  have hMG (x : ℝ) : ‖hartleyFourierConv h ξ x‖ ≤
      ‖hartleyFourierConv h ξ 0‖ + ∫ t : ℝ, ‖deriv (hartleyFourierConv h ξ) t‖ := by
    have hle := (intervalIntegral.norm_integral_le_integral_norm_uIoc (a := 0) (b := x)).trans
      (setIntegral_le_integral hG_deriv.norm (Eventually.of_forall fun _ ↦ norm_nonneg _))
    rw [← sub_add_cancel (hartleyFourierConv h ξ x) (hartleyFourierConv h ξ 0), add_comm,
      ← intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hG_diff t) hG_deriv.intervalIntegrable]
    exact (norm_add_le _ _).trans (by linarith)
  exact cauchyTypeSolution_core hg hh_int h_ne hξ hξ_eq hG_diff.continuous hMG
    (differentiable_hartleyFourierConv hh_smooth hh' hh'' hg).continuous
end Papers.arxiv_2306_12378
