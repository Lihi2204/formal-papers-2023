module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anvar Reyimberganov, "Integration of the
   nonlinear Schrödinger equation with a self-consistent source and nonzero boundary
   conditions", arXiv:2301.04588v1, https://arxiv.org/abs/2301.04588. Original paper copyright (c)
   2023 Anvar Reyimberganov, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04588.ScatteringEvolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# Section 4.1: Evolution of Scattering Data under Condition (A) and Theorem 1

Formalization of `arXiv:2301.04588v1` (2023), Section 4.1 (`main.tex`, lines 334–450): extended
source pairings, half-line auxiliary integrals
Eq. (38), eigenfunction orthogonality and bound-state evolution
(`\label{ZEqnNum863995}`–`\label{ZEqnNum487278}`, including `curlyHm_eq_eigenvalue_smul`,
`curlyHm_eq_integral_sum`, `curlyHm_eq_caseA`, `deriv_c_caseA`, `evolution_c_caseA`), and
**Theorem 1** (`\label{thm1}`, `theorem1_evolution_caseA`). All results use standard Lean axioms.
-/

namespace Papers.arxiv_2301_04588

open Complex Matrix MeasureTheory Filter Topology

public section
noncomputable section

/-! ### Extended source pairings and conjugate-pair integrals (lines 337–343) -/

/-- Right scalar homogeneity $G^T (c F) = c (G^T F)$. -/
@[simp] theorem vecDot_smul_right (G F : Fin 2 → ℂ) (c : ℂ) :
    vecDot G (c • F) = c * vecDot G F := by simp only [vecDot_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Vanishing of $G^T 0$. -/
@[simp] theorem vecDot_zero_right (G : Fin 2 → ℂ) : vecDot G 0 = 0 := by simp [vecDot_def]

/-- The vector involution fixes the zero vector. -/
@[simp] theorem vecInvolution_zero_vec : vecInvolution (0 : Fin 2 → ℂ) = 0 := by
  ext i; fin_cases i <;> simp

/-- Conjugation law $G_{N+m}^T F_{N+m} = (G_m^T F_m)^*$ (lines 337–343). -/
@[simp] theorem vecDot_vecInvolution (G F : Fin 2 → ℂ) :
    vecDot (vecInvolution G) (vecInvolution F) = star (vecDot G F) := by
  simp only [vecDot_def, vecInvolution_zero, vecInvolution_one, star_add, star_mul]; ring

/-- Integral conjugation identity for involuted source pairs. -/
theorem integral_vecDot_vecInvolution (G F : ℝ → Fin 2 → ℂ) :
    (∫ s : ℝ, vecDot (vecInvolution (G s)) (vecInvolution (F s))) =
      star (∫ s : ℝ, vecDot (G s) (F s)) := by
  rw [show (fun s : ℝ ↦ vecDot (vecInvolution (G s)) (vecInvolution (F s))) =
      fun s : ℝ ↦ starRingEnd ℂ (vecDot (G s) (F s)) from
    funext fun s ↦ by rw [vecDot_vecInvolution, Complex.star_def], integral_conj, Complex.star_def]

/-- Conjugate-pair source integral $\int_{-\infty}^\infty G_{N+m}^T F_{N+m}\,ds = A_m^*(t)$. -/
theorem integral_vecDot_extSourceVec_inr {N : ℕ} (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ)
    (A : Fin N → ℝ → ℂ) (m : Fin N) (t : ℝ) (hA : (∫ s : ℝ, vecDot (G m s t) (F m s t)) = A m t) :
    (∫ s : ℝ, vecDot (extSourceVec G (Sum.inr m) s t) (extSourceVec F (Sum.inr m) s t)) =
      star (A m t) := by simp only [extSourceVec_inr]; rw [integral_vecDot_vecInvolution, hA]

/-! ### Half-line auxiliary integrals Eq. (38) and regularity -/

/-- Left half-line scalar auxiliary integral $\phi_{1,k}^-(x, t) = \int_{-\infty}^x G_k^T f\,ds$. -/
def auxPhiMinusVec {N : ℕ} (G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (f : ℝ → ℝ → Fin 2 → ℂ)
    (k : Fin N ⊕ Fin N) (x t : ℝ) : ℂ := ∫ s in Set.Iic x, vecDot (extSourceVec G k s t) (f s t)

theorem auxPhiMinusVec_def {N : ℕ} (G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (f : ℝ → ℝ → Fin 2 → ℂ)
    (k : Fin N ⊕ Fin N) (x t : ℝ) :
    auxPhiMinusVec G f k x t = ∫ s in Set.Iic x, vecDot (extSourceVec G k s t) (f s t) := by rfl

/-- Right half-line scalar auxiliary integral $\phi_{2,k}^+(x, t) = -\int_x^\infty G_k^T f\,ds$. -/
def auxPhiPlusVec {N : ℕ} (G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (f : ℝ → ℝ → Fin 2 → ℂ)
    (k : Fin N ⊕ Fin N) (x t : ℝ) : ℂ := -(∫ s in Set.Ici x, vecDot (extSourceVec G k s t) (f s t))

theorem auxPhiPlusVec_def {N : ℕ} (G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (f : ℝ → ℝ → Fin 2 → ℂ)
    (k : Fin N ⊕ Fin N) (x t : ℝ) :
    auxPhiPlusVec G f k x t = -(∫ s in Set.Ici x, vecDot (extSourceVec G k s t) (f s t)) := by rfl

/-- Left half-line row-vector auxiliary integral $\phi_k^-(x, \xi, t)$ (Eq. (38)). -/
def auxPhiMinusMat {N : ℕ} (G : Fin N → ℝ → ℝ → Fin 2 → ℂ)
    (f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin N ⊕ Fin N) (x t : ℝ) : Fin 2 → ℂ :=
  vecTwo (auxPhiMinusVec G (fun y s ↦ col0 (f y s)) k x t)
    (auxPhiMinusVec G (fun y s ↦ col1 (f y s)) k x t)

theorem auxPhiMinusMat_def {N : ℕ} (G : Fin N → ℝ → ℝ → Fin 2 → ℂ)
    (f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin N ⊕ Fin N) (x t : ℝ) :
    auxPhiMinusMat G f k x t = vecTwo (auxPhiMinusVec G (fun y s ↦ col0 (f y s)) k x t)
      (auxPhiMinusVec G (fun y s ↦ col1 (f y s)) k x t) := by rfl

/-- Right half-line row-vector auxiliary integral $\phi_k^+(x, \xi, t)$ (Eq. (38)). -/
def auxPhiPlusMat {N : ℕ} (G : Fin N → ℝ → ℝ → Fin 2 → ℂ)
    (f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin N ⊕ Fin N) (x t : ℝ) : Fin 2 → ℂ :=
  vecTwo (auxPhiPlusVec G (fun y s ↦ col0 (f y s)) k x t)
    (auxPhiPlusVec G (fun y s ↦ col1 (f y s)) k x t)

theorem auxPhiPlusMat_def {N : ℕ} (G : Fin N → ℝ → ℝ → Fin 2 → ℂ)
    (f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin N ⊕ Fin N) (x t : ℝ) :
    auxPhiPlusMat G f k x t = vecTwo (auxPhiPlusVec G (fun y s ↦ col0 (f y s)) k x t)
      (auxPhiPlusVec G (fun y s ↦ col1 (f y s)) k x t) := by rfl

/-- Mixed partial derivative compatibility $\partial_x (\partial_t f) = \partial_t (U f)$. -/
def HasZSMixedDerivAt (u : ℝ → ℝ → ℂ) (ξ : ℂ) (f : ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) : Prop :=
  ∀ i : Fin 2, HasDerivAt (fun y ↦ deriv (fun s ↦ f y s i) t)
    ((entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t *ᵥ f x t + zsSpatialMatrix u ξ x t *ᵥ
      vecTwo (deriv (fun s ↦ f x s 0) t) (deriv (fun s ↦ f x s 1) t)) i) x

theorem hasZSMixedDerivAt_iff (u : ℝ → ℝ → ℂ) (ξ : ℂ) (f : ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    HasZSMixedDerivAt u ξ f x t ↔ ∀ i : Fin 2, HasDerivAt (fun y ↦ deriv (fun s ↦ f y s i) t)
      ((entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t *ᵥ f x t + zsSpatialMatrix u ξ x t *ᵥ
        vecTwo (deriv (fun s ↦ f x s 0) t) (deriv (fun s ↦ f x s 1) t)) i) x := by rfl

/-- Splitting the full-line Bochner integral into $(-\infty, x]$ and $[x, \infty)$. -/
theorem integral_Iic_add_integral_Ici {g : ℝ → ℂ} (hg : Integrable g volume) (x : ℝ) :
    (∫ s in Set.Iic x, g s) + (∫ s in Set.Ici x, g s) = ∫ s : ℝ, g s := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
    ← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg.integrableOn hg.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]

/-- Difference of left and right bound-state auxiliary integrals Eq. (38) (lines 425–427). -/
theorem phiMinus_sub_smul_phiPlus_eq_integral {G φm ψm : ℝ → Fin 2 → ℂ} {cm : ℂ}
    (hprop : ∀ s : ℝ, φm s = cm • ψm s)
    (hint : Integrable (fun s : ℝ ↦ vecDot (G s) (φm s)) volume) (x : ℝ) :
    (∫ s in Set.Iic x, vecDot (G s) (φm s)) - cm * (-(∫ s in Set.Ici x, vecDot (G s) (ψm s))) =
      ∫ s : ℝ, vecDot (G s) (φm s) := by
  rw [mul_neg, sub_neg_eq_add, show cm * (∫ s in Set.Ici x, vecDot (G s) (ψm s)) =
    ∫ s in Set.Ici x, vecDot (G s) (φm s) by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; exact funext fun s ↦ by rw [hprop s, vecDot_smul_right]]
  exact integral_Iic_add_integral_Ici hint x

/-- Derivative of the left half-line integral $\frac{d}{dx}\int_{-\infty}^x g(s)\,ds = g(x)$. -/
theorem hasDerivAt_setIntegral_Iic {g : ℝ → ℂ} (hg_int : Integrable g volume)
    (hg_cont : Continuous g) (x : ℝ) : HasDerivAt (fun y : ℝ ↦ ∫ s in Set.Iic y, g s) (g x) x := by
  have hadd : ∀ a b : ℝ, a ≤ b → (∫ s in Set.Iic a, g s) + (∫ s in Set.Ioc a b, g s) =
      ∫ s in Set.Iic b, g s := fun a b hab ↦ by
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hg_int.integrableOn hg_int.integrableOn, Set.Iic_union_Ioc_eq_Iic hab]
  rw [show (fun y : ℝ ↦ ∫ s in Set.Iic y, g s) =
      fun y : ℝ ↦ (∫ s in Set.Iic (0 : ℝ), g s) + ∫ s in (0 : ℝ)..y, g s from funext fun y ↦ by
    rcases le_total 0 y with hy | hy
    · rw [intervalIntegral.integral_of_le hy, hadd 0 y hy]
    · rw [intervalIntegral.integral_of_ge hy]; linear_combination hadd y 0 hy]
  simpa using (intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := x)
    hg_int.intervalIntegrable (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x))
    hg_cont.continuousAt).const_add (∫ s in Set.Iic (0 : ℝ), g s)

/-- Derivative of the negated right half-line integral $\frac{d}{dx}(-\int_x^\infty g) = g(x)$. -/
theorem hasDerivAt_neg_setIntegral_Ici {g : ℝ → ℂ} (hg_int : Integrable g volume)
    (hg_cont : Continuous g) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -(∫ s in Set.Ici y, g s)) (g x) x := by
  rw [show (fun y : ℝ ↦ -(∫ s in Set.Ici y, g s)) =
      fun y : ℝ ↦ (∫ s in Set.Iic y, g s) - ∫ s : ℝ, g s from
    funext fun y ↦ by linear_combination -(integral_Iic_add_integral_Ici hg_int y)]
  exact (hasDerivAt_setIntegral_Iic hg_int hg_cont x).sub_const _

private theorem tendsto_setIntegral_zero {g : ℝ → ℂ} (hg_int : Integrable g volume)
    (S : ℝ → Set ℝ) (l : Filter ℝ) [l.IsCountablyGenerated]
    (hSm : ∀ x, MeasurableSet (S x)) (hSev : ∀ s : ℝ, ∀ᶠ x in l, s ∉ S x) :
    Tendsto (fun x : ℝ ↦ ∫ s in S x, g s) l (nhds 0) := by
  rw [show (fun x : ℝ ↦ ∫ s in S x, g s) = fun x : ℝ ↦ ∫ s : ℝ, (S x).indicator g s from
    funext fun x ↦ (MeasureTheory.integral_indicator (hSm x)).symm]
  simpa using MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun x s ↦ (S x).indicator g s) (f := fun _ ↦ (0 : ℂ)) (bound := fun s ↦ ‖g s‖)
    (l := l) (μ := volume)
    (Filter.Eventually.of_forall fun x ↦ hg_int.aestronglyMeasurable.indicator (hSm x))
    (Filter.Eventually.of_forall fun x ↦ Filter.Eventually.of_forall fun s ↦ by
      rw [norm_indicator_eq_indicator_norm]
      exact Set.indicator_le_self' (fun _ _ ↦ norm_nonneg _) s)
    hg_int.norm (Filter.Eventually.of_forall fun s ↦ tendsto_const_nhds.congr' (by
      filter_upwards [hSev s] with x hx; rw [Set.indicator_of_notMem hx]))

/-- Vanishing of the left half-line integral as $x \to -\infty$ (Eq. `\label{ZEqnNum380423}`). -/
theorem tendsto_setIntegral_Iic_atBot {g : ℝ → ℂ} (hg_int : Integrable g volume) :
    Tendsto (fun x : ℝ ↦ ∫ s in Set.Iic x, g s) atBot (nhds 0) :=
  tendsto_setIntegral_zero hg_int Set.Iic atBot (fun _ ↦ measurableSet_Iic)
    fun s ↦ by filter_upwards [eventually_lt_atBot s] with x hx; exact not_le.mpr hx

/-- Vanishing of the negated right half-line integral as $x \to +\infty$. -/
theorem tendsto_neg_setIntegral_Ici_atTop {g : ℝ → ℂ} (hg_int : Integrable g volume) :
    Tendsto (fun x : ℝ ↦ -(∫ s in Set.Ici x, g s)) atTop (nhds 0) := by
  simpa using (tendsto_setIntegral_zero hg_int Set.Ici atTop (fun _ ↦ measurableSet_Ici)
    fun s ↦ by filter_upwards [eventually_gt_atTop s] with x hx; exact not_le.mpr hx).neg

/-! ### Eigenfunction orthogonality and bound-state source evaluation (lines 419–439) -/

/-- **Orthogonality of eigenfunctions for distinct eigenvalues** (Section 4.1, lines 429–430). -/
theorem integral_vecDot_eq_zero_of_ne (u : ℝ → ℝ → ℂ) {ξm ξn : ℂ} (hne : ξm ≠ ξn)
    (G φ : ℝ → Fin 2 → ℂ) (t : ℝ)
    (hG : ∀ x : ℝ, SatisfiesAdjointSpectralVecAt u ξn G x t)
    (hφ : ∀ x : ℝ, SatisfiesSpectralVecAt u ξm φ x t)
    (hint : Integrable (fun s : ℝ ↦ vecDot (G s) (φ s)) volume)
    (hlim_bot : Tendsto (fun x : ℝ ↦ sigma3Pairing (G x) (φ x)) atBot (nhds 0))
    (hlim_top : Tendsto (fun x : ℝ ↦ sigma3Pairing (G x) (φ x)) atTop (nhds 0)) :
    (∫ s : ℝ, vecDot (G s) (φ s)) = 0 := by
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (fun x ↦ hasDerivAt_sigma3Pairing_of_spectral u ξm ξn G φ x t (hG x) (hφ x))
    (hint.const_mul (-I * (ξm - ξn))) hlim_bot hlim_top
  rw [sub_self, MeasureTheory.integral_const_mul] at hftc
  exact (mul_eq_zero.mp hftc).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (sub_ne_zero.mpr hne))

/-- Primary-index bound-state source evaluation ($n = m$, lines 431–439). -/
theorem smul_integral_vecDot_inl {Gm Fm φm ψm : ℝ → Fin 2 → ℂ} {cm αm Am : ℂ}
    (hcm : cm ≠ 0) (hφ : ∀ s : ℝ, φm s = cm • ψm s) (hF : ∀ s : ℝ, Fm s = αm • ψm s)
    (hA : (∫ s : ℝ, vecDot (Gm s) (Fm s)) = Am) (x : ℝ) :
    (∫ s : ℝ, vecDot (Gm s) (φm s)) • Fm x = Am • φm x := by
  by_cases hα : αm = 0
  · subst hα; have hF0 : ∀ s, Fm s = 0 := fun s ↦ by rw [hF s, zero_smul]
    rw [hF0 x, show Am = 0 by rw [← hA]; simp [hF0], smul_zero, zero_smul]
  · rw [show (fun s : ℝ ↦ vecDot (Gm s) (φm s)) = fun s ↦ (cm / αm) * vecDot (Gm s) (Fm s) from
      funext fun s ↦ by rw [← vecDot_smul_right, hF s, hφ s, smul_smul, div_mul_cancel₀ _ hα],
      MeasureTheory.integral_const_mul, hA,
      show Fm x = (αm / cm) • φm x by rw [hF x, hφ x, smul_smul, div_mul_cancel₀ _ hcm], smul_smul]
    congr 1; field_simp [hcm, hα]

/-- Conjugate-index bound-state source evaluation ($n = N + m$, lines 431–439). -/
theorem smul_integral_vecDot_inr {Gm Fm φm ψm : ℝ → Fin 2 → ℂ} {cm αm lm Am : ℂ}
    (hcm : cm ≠ 0) (hlm : lm ≠ 0) (hφ : ∀ s : ℝ, φm s = cm • ψm s) (hF : ∀ s : ℝ, Fm s = αm • ψm s)
    (hinv : ∀ s : ℝ, vecInvolution (φm s) = lm • φm s)
    (hA : (∫ s : ℝ, vecDot (Gm s) (Fm s)) = Am) (x : ℝ) :
    (∫ s : ℝ, vecDot (vecInvolution (Gm s)) (φm s)) • vecInvolution (Fm x) = star Am • φm x := by
  by_cases hα : αm = 0
  · subst hα; have hF0 : ∀ s, Fm s = 0 := fun s ↦ by rw [hF s, zero_smul]
    rw [hF0 x, show Am = 0 by rw [← hA]; simp [hF0], vecInvolution_zero_vec, star_zero, smul_zero,
      zero_smul]
  · have hcm_s : star cm ≠ 0 := star_ne_zero.mpr hcm
    have hα_s : star αm ≠ 0 := star_ne_zero.mpr hα
    have hinv_ψ : ∀ s, vecInvolution (ψm s) = (lm / star cm) • φm s := fun s ↦ by
      rw [← one_smul ℂ (vecInvolution (ψm s)), ← inv_mul_cancel₀ hcm_s, mul_smul,
        ← vecInvolution_propor (hφ s), hinv s, smul_smul, div_eq_inv_mul]
    rw [show (fun s : ℝ ↦ vecDot (vecInvolution (Gm s)) (φm s)) = fun s ↦
        (star cm / (lm * star αm)) * vecDot (vecInvolution (Gm s)) (vecInvolution (Fm s)) from
      funext fun s ↦ by
        rw [← vecDot_smul_right, vecInvolution_propor (hF s), hinv_ψ s, smul_smul, smul_smul,
          show star cm / (lm * star αm) * star αm * (lm / star cm) = 1 by
            field_simp [hcm_s, hlm, hα_s], one_smul], MeasureTheory.integral_const_mul,
      integral_vecDot_vecInvolution, hA, vecInvolution_propor (hF x), hinv_ψ x, smul_smul,
      smul_smul]
    congr 1; field_simp [hcm_s, hlm, hα_s]

/-- **Equation `\label{ZEqnNum654365}`** (Section 4.1, lines 420–424). -/
theorem curlyHm_eq_eigenvalue_smul {φm ψm H1Minus H2Plus : Fin 2 → ℂ} {cm ρ ξm pm : ℂ}
    (hprop : φm = cm • ψm) (hH1 : H1Minus = (-I * ρ ^ 2 - 2 * I * ξm * pm) • φm)
    (hH2 : H2Plus = (I * ρ ^ 2 + 2 * I * ξm * pm) • ψm) :
    H1Minus - cm • H2Plus = (-2 * I * ρ ^ 2 - 4 * I * ξm * pm) • φm := by
  rw [hH1, hH2, smul_smul, mul_comm cm _, ← smul_smul, ← hprop, ← sub_smul]; congr 1; ring

/-- **Equation `\label{ZEqnNum737308}`** (Section 4.1, lines 425–428). -/
theorem curlyHm_eq_integral_sum (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (φm ψm : ℝ → ℝ → Fin 2 → ℂ)
    (φ1Minus φ2Plus : (Fin N ⊕ Fin N) → ℝ → ℝ → ℂ) (cm : ℝ → ℂ) (x t : ℝ)
    (hprop_t : ∀ s : ℝ, φm x s = cm s • ψm x s) (hprop_x : ∀ y : ℝ, φm y t = cm t • ψm y t)
    (hcm_d : DifferentiableAt ℝ cm t) (hψ_d : ∀ i, DifferentiableAt ℝ (fun s ↦ ψm x s i) t)
    (hφ1 : ∀ k : Fin N ⊕ Fin N, φ1Minus k x t = auxPhiMinusVec G φm k x t)
    (hφ2 : ∀ k : Fin N ⊕ Fin N, φ2Plus k x t = auxPhiPlusVec G ψm k x t)
    (hint : ∀ k : Fin N ⊕ Fin N,
      Integrable (fun s : ℝ ↦ vecDot (extSourceVec G k s t) (φm s t)) volume) :
    laxEvolutionVec N u ξ F φm φ1Minus x t - cm t • laxEvolutionVec N u ξ F ψm φ2Plus x t =
      deriv cm t • ψm x t +
        ∑ k : Fin N ⊕ Fin N,
          (∫ s : ℝ, vecDot (extSourceVec G k s t) (φm s t)) • extSourceVec F k x t := by
  have hd : ∀ i : Fin 2, deriv (fun s ↦ φm x s i) t =
      deriv cm t * ψm x t i + cm t * deriv (fun s ↦ ψm x s i) t := fun i ↦ by
    rw [show (fun s ↦ φm x s i) = fun s ↦ cm s * ψm x s i from
      funext fun s ↦ by rw [hprop_t s, Pi.smul_apply, smul_eq_mul]]
    exact (hcm_d.hasDerivAt.mul (hψ_d i).hasDerivAt).deriv
  have hsum : (∑ k, φ1Minus k x t • extSourceVec F k x t) -
      cm t • (∑ k, φ2Plus k x t • extSourceVec F k x t) =
      ∑ k, (∫ s : ℝ, vecDot (extSourceVec G k s t) (φm s t)) • extSourceVec F k x t := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, ← sub_smul, hφ1 k, hφ2 k, auxPhiMinusVec_def, auxPhiPlusVec_def,
      phiMinus_sub_smul_phiPlus_eq_integral hprop_x (hint k) x]
  have hdt : vecTwo (deriv (fun s ↦ φm x s 0) t) (deriv (fun s ↦ φm x s 1) t) -
      cm t • vecTwo (deriv (fun s ↦ ψm x s 0) t) (deriv (fun s ↦ ψm x s 1) t) =
      deriv cm t • ψm x t := by
    rw [vecTwo_ext_iff]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecTwo_zero, vecTwo_one, hd 0, hd 1]
    exact ⟨by ring, by ring⟩
  rw [laxEvolutionVec_def, laxEvolutionVec_def, smul_add, smul_sub,
    show zsTimeMatrix u ξ x t *ᵥ φm x t = cm t • (zsTimeMatrix u ξ x t *ᵥ ψm x t) by
      rw [hprop_x x, Matrix.mulVec_smul], ← hdt, ← hsum]; abel

/-- **Equation `\label{ZEqnNum487278}`** (Section 4.1, lines 429–434). -/
theorem curlyHm_eq_caseA (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : Fin N → ℝ → ℝ)
    (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (A : Fin N → ℝ → ℂ) (c : Fin N → ℝ → ℂ)
    (φm ψm : ℝ → ℝ → Fin 2 → ℂ) (φ1Minus φ2Plus : (Fin N ⊕ Fin N) → ℝ → ℝ → ℂ)
    (m : Fin N) (x t : ℝ) {αm lm : ℂ} (hcm_ne : c m t ≠ 0) (hlm_ne : lm ≠ 0)
    (hinj : Function.Injective (fun n : Fin N ↦ ξ n t))
    (hprop_t : ∀ s : ℝ, φm x s = c m s • ψm x s) (hprop_x : ∀ y : ℝ, φm y t = c m t • ψm y t)
    (hcm_d : DifferentiableAt ℝ (c m) t)
    (hψ_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun s ↦ ψm x s i) t)
    (hφ_spec : ∀ y : ℝ, SatisfiesSpectralVecAt u (ξ m t : ℂ) (fun s ↦ φm s t) y t)
    (hG_spec : ∀ (n : Fin N) (y : ℝ),
      SatisfiesAdjointSpectralVecAt u (ξ n t : ℂ) (fun s ↦ G n s t) y t)
    (hF_prop : ∀ y : ℝ, F m y t = αm • ψm y t)
    (hφ_inv : ∀ y : ℝ, vecInvolution (φm y t) = lm • φm y t)
    (hA : (∫ s : ℝ, vecDot (G m s t) (F m s t)) = A m t)
    (hφ1 : ∀ k : Fin N ⊕ Fin N, φ1Minus k x t = auxPhiMinusVec G φm k x t)
    (hφ2 : ∀ k : Fin N ⊕ Fin N, φ2Plus k x t = auxPhiPlusVec G ψm k x t)
    (hint : ∀ k : Fin N ⊕ Fin N,
      Integrable (fun s : ℝ ↦ vecDot (extSourceVec G k s t) (φm s t)) volume)
    (hlim_bot : ∀ k : Fin N ⊕ Fin N,
      Tendsto (fun y : ℝ ↦ sigma3Pairing (extSourceVec G k y t) (φm y t)) atBot (nhds 0))
    (hlim_top : ∀ k : Fin N ⊕ Fin N,
      Tendsto (fun y : ℝ ↦ sigma3Pairing (extSourceVec G k y t) (φm y t)) atTop (nhds 0)) :
    laxEvolutionVec N u (ξ m t : ℂ) F φm φ1Minus x t -
        c m t • laxEvolutionVec N u (ξ m t : ℂ) F ψm φ2Plus x t =
      deriv (c m) t • ψm x t + (A m t + star (A m t)) • φm x t := by
  rw [curlyHm_eq_integral_sum N u (ξ m t : ℂ) F G φm ψm φ1Minus φ2Plus (c m) x t
    hprop_t hprop_x hcm_d hψ_d hφ1 hφ2 hint]; congr 1
  have horth : ∀ k, extEigenvalue ξ k t ≠ ξ m t →
      (∫ s : ℝ, vecDot (extSourceVec G k s t) (φm s t)) = 0 := fun k hne ↦
    integral_vecDot_eq_zero_of_ne u (Complex.ofReal_injective.ne hne.symm)
      (fun s ↦ extSourceVec G k s t) (fun s ↦ φm s t) t
      (fun y ↦ satisfiesAdjointSpectralVecAt_extSourceVec u ξ G y t (fun n ↦ hG_spec n y) k)
      hφ_spec (hint k) (hlim_bot k) (hlim_top k)
  rw [Fintype.sum_sum_type,
    Finset.sum_eq_single m (fun n _ hnm ↦ by
      rw [horth (Sum.inl n) (fun h ↦ by rw [extEigenvalue_inl] at h; exact hnm (hinj h)),
        zero_smul]) (fun hm ↦ absurd (Finset.mem_univ m) hm),
    Finset.sum_eq_single m (fun n _ hnm ↦ by
      rw [horth (Sum.inr n) (fun h ↦ by rw [extEigenvalue_inr] at h; exact hnm (hinj h)),
        zero_smul]) (fun hm ↦ absurd (Finset.mem_univ m) hm)]
  simp only [extSourceVec_inl, extSourceVec_inr]
  rw [smul_integral_vecDot_inl hcm_ne hprop_x hF_prop hA x,
    smul_integral_vecDot_inr hcm_ne hlm_ne hprop_x hF_prop hφ_inv hA x, add_smul]

/-- **Bound-state proportionality ODE under Condition (A)** (Section 4.1, line 439). -/
theorem deriv_c_caseA {ρ : ℝ} {ξm pm cm cm' Am : ℂ} {φm ψm H1Minus H2Plus : Fin 2 → ℂ}
    (hψ_ne : ψm ≠ 0) (hprop : φm = cm • ψm)
    (hH1 : H1Minus = (-I * (ρ : ℂ) ^ 2 - 2 * I * ξm * pm) • φm)
    (hH2 : H2Plus = (I * (ρ : ℂ) ^ 2 + 2 * I * ξm * pm) • ψm)
    (hHm : H1Minus - cm • H2Plus = cm' • ψm + (Am + star Am) • φm) :
    cm' = (-2 * I * (ρ : ℂ) ^ 2 - 4 * I * ξm * pm - Am - star Am) * cm := by
  have h1 := curlyHm_eq_eigenvalue_smul hprop hH1 hH2
  rw [hHm, hprop, smul_smul, smul_smul] at h1
  have h2 : (cm' - (-2 * I * (ρ : ℂ) ^ 2 - 4 * I * ξm * pm - Am - star Am) * cm) • ψm = 0 := by
    convert (show cm' • ψm + ((Am + star Am) * cm) • ψm -
      ((-2 * I * (ρ : ℂ) ^ 2 - 4 * I * ξm * pm) * cm) • ψm = 0 by rw [h1, sub_self]) using 1
    rw [← add_smul, ← sub_smul]; congr 1; ring
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hψ_ne)

/-- **Integrated bound-state evolution under Condition (A)** (Theorem 1, line 448). -/
theorem evolution_c_caseA (P : BoundaryParams) {c Am : ℝ → ℂ} {ξm : ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hA_cont : Continuous Am) (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) t))
    (hc : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt c
      ((-2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξm : ℂ) * discreteP P.ρ ξm - Am s - star (Am s)) *
        c s) s) :
    c t = c 0 * Complex.exp
      (-2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ) - 4 * I * (ξm : ℂ) * discreteP P.ρ ξm * (t : ℂ) -
        ∫ τ in (0 : ℝ)..t, (Am τ + star (Am τ))) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let c₀ : ℂ := -2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξm : ℂ) * discreteP P.ρ ξm
  let q : ℝ → ℂ := fun s ↦ c₀ - (Am s + star (Am s))
  have hq : Continuous q := continuous_const.sub (hA_cont.add (continuous_star.comp hA_cont))
  let G : ℝ → ℂ := fun s ↦ ∫ τ in (0 : ℝ)..s, q τ
  let w : ℝ → ℂ := fun s ↦ c s * Complex.exp (-G s)
  have hG_d : ∀ s, HasDerivAt G (q s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 s)
      (hq.stronglyMeasurableAtFilter volume (𝓝 s)) hq.continuousAt
  have hw_d : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt w 0 s := fun s hs ↦ by
    convert (hc s hs).mul (hG_d s).neg.cexp using 1; simp only [q, c₀]; ring
  have hw_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) t, w s = w (t / 2) := fun s hs ↦
    (convex_Ioo (0 : ℝ) t).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hw_d r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by rw [(hw_d r hr).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
        (isOpen_Ioo.uniqueDiffWithinAt hr)]; ext; simp) hs ⟨by linarith, by linarith⟩
  have hcl : ∀ a ∈ Set.Icc (0 : ℝ) t, w a = w (t / 2) := fun a ha ↦ by
    have _ : (𝓝[Set.Ioo (0 : ℝ) t] a).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo htpos.ne]; exact ha)
    have hwc : ContinuousOn w (Set.Icc (0 : ℝ) t) := hc_cont.mul (Complex.continuous_exp.comp
      (continuous_iff_continuousAt.mpr fun s ↦ (hG_d s).continuousAt).neg).continuousOn
    exact tendsto_nhds_unique ((hwc a ha).mono_left (nhdsWithin_mono a Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs; exact (hw_Ioo s hs).symm))
  have hsol : c t = c 0 * Complex.exp (G t) := by
    have hwt : w t = c 0 := by
      rw [hcl t (Set.right_mem_Icc.mpr ht), ← hcl 0 (Set.left_mem_Icc.mpr ht)]; simp [w, G]
    rw [← hwt]; simp only [w, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      mul_one]
  rw [hsol, show G t = c₀ * (t : ℂ) - ∫ τ in (0 : ℝ)..t, (Am τ + star (Am τ)) by
    rw [show G t = ∫ τ in (0 : ℝ)..t, (c₀ - (Am τ + star (Am τ))) from rfl,
      intervalIntegral.integral_sub (f := fun _ ↦ c₀) (g := fun τ ↦ Am τ + star (Am τ))
        intervalIntegrable_const ((hA_cont.add (continuous_star.comp hA_cont)).intervalIntegrable
          0 t), intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_comm]]
  congr 2; simp only [c₀]; ring

/-! ### Spectral momentum, ODE uniqueness, and upper-half-plane continuation -/

/-- On $\Sigma$ with $\rho \ge 0$, $p(\xi)^2 = \xi^2 - \rho^2$. -/
theorem spectralP_sq {ρ ξ : ℝ} (hρ : 0 ≤ ρ) (hξ : ξ ∈ continuousSpectrum ρ) :
    (spectralP ρ ξ : ℂ) ^ 2 = (ξ : ℂ) ^ 2 - (ρ : ℂ) ^ 2 := by
  have hnn : 0 ≤ ξ ^ 2 - ρ ^ 2 := by
    rcases mem_continuousSpectrum_iff.mp hξ with h | h <;> nlinarith
  exact_mod_cast (show (spectralP ρ ξ) ^ 2 = ξ ^ 2 - ρ ^ 2 by
    rw [spectralP_def]; split_ifs <;> simp [Real.sq_sqrt hnn])

/-- On the discrete gap $\xi_m \in (-\rho, \rho)$, $p_m^2 = \xi_m^2 - \rho^2$. -/
theorem discreteP_sq {ρ ξm : ℝ} (hξ : ξm ∈ Set.Ioo (-ρ) ρ) :
    discreteP ρ ξm ^ 2 = (ξm : ℂ) ^ 2 - (ρ : ℂ) ^ 2 := by
  have hnn : 0 ≤ ρ ^ 2 - ξm ^ 2 := by rcases hξ with ⟨h1, h2⟩; nlinarith
  rw [discreteP_def, mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hnn]; push_cast; ring

/-- Continuity of $\xi \mapsto p(\xi)$ on $\Sigma$ for $\rho > 0$. -/
theorem continuousOn_spectralP {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (spectralP ρ) (continuousSpectrum ρ) := by
  rw [show continuousSpectrum ρ = Set.Iic (-ρ) ∪ Set.Ici ρ from
    Set.ext fun _ ↦ mem_continuousSpectrum_iff]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · exact (((continuous_pow 2).sub (continuous_const (y := ρ ^ 2))).sqrt.neg).continuousOn.congr
      fun ξ hξ ↦ by rw [spectralP_def, ite_eq_right_iff.mpr fun h0 ↦
        False.elim (by linarith [Set.mem_Iic.mp hξ])]; rfl
  · exact (((continuous_pow 2).sub (continuous_const (y := ρ ^ 2))).sqrt).continuousOn.congr
      fun ξ hξ ↦ by rw [spectralP_def, ite_eq_left_iff.mpr fun h0 ↦
        False.elim (h0 (by linarith [Set.mem_Ici.mp hξ]))]; rfl

/-- Uniqueness for Eq. (3): continuous $u(\cdot, t)$ and $w(x_0) = 0$ imply
$w = 0$ on $\mathbb{R}$. -/
theorem vec_eq_zero_of_satisfiesSpectralVecAt_of_zero_at (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (w : ℝ → Fin 2 → ℂ) (t x₀ : ℝ) (hu_cont : Continuous (fun y : ℝ ↦ u y t))
    (hw : ∀ x : ℝ, SatisfiesSpectralVecAt u ξ w x t) (hw0 : w x₀ = 0) :
    ∀ x : ℝ, w x = 0 := fun x ↦ by
  set a := min x₀ x - 1; set b := max x₀ x + 1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu_cont.continuousOn (s := Set.Icc a b))
  set K : NNReal := ⟨‖ξ‖ + max M 0, add_nonneg (norm_nonneg ξ) (le_max_right M 0)⟩
  let v : ℝ → (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun y z ↦ zsSpatialMatrix u ξ y t *ᵥ z
  have hv_comp : ∀ y z, v y z 0 = -I * ξ * z 0 + star (u y t) * z 1 ∧
      v y z 1 = u y t * z 0 + I * ξ * z 1 := fun y z ↦
    ⟨by conv_lhs => rw [show v y z = zsSpatialMatrix u ξ y t *ᵥ z from rfl,
          zsSpatialMatrix_def, ← eta_vecTwo z, matrixTwo_mulVec_vecTwo, vecTwo_zero],
     by conv_lhs => rw [show v y z = zsSpatialMatrix u ξ y t *ᵥ z from rfl,
          zsSpatialMatrix_def, ← eta_vecTwo z, matrixTwo_mulVec_vecTwo, vecTwo_one]⟩
  have hv_lip : ∀ y ∈ Set.Ioo a b, LipschitzOnWith K (v y) Set.univ := fun y hy ↦ by
    rw [lipschitzOnWith_univ, lipschitzWith_iff_norm_sub_le]; intro z₁ z₂
    have huM : ‖u y t‖ ≤ max M 0 := le_trans (hM y (Set.Ioo_subset_Icc_self hy)) (le_max_left M 0)
    rw [show v y z₁ - v y z₂ = v y (z₁ - z₂) from (Matrix.mulVec_sub _ _ _).symm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))).mpr fun i ↦ ?_
    have h0 := norm_le_pi_norm (z₁ - z₂) 0; have h1 := norm_le_pi_norm (z₁ - z₂) 1
    have hK : (K : ℝ) = ‖ξ‖ + max M 0 := rfl
    fin_cases i
    · rw [Fin.zero_eta, (hv_comp y _).1, hK]
      have ha := norm_add_le (-I * ξ * (z₁ - z₂) 0) (star (u y t) * (z₁ - z₂) 1)
      simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_star] at ha
      nlinarith [norm_nonneg ξ, norm_nonneg ((z₁ - z₂) 0), norm_nonneg ((z₁ - z₂) 1),
        le_max_right M 0]
    · rw [Fin.mk_one, (hv_comp y _).2, hK]
      have ha := norm_add_le (u y t * (z₁ - z₂) 0) (I * ξ * (z₁ - z₂) 1)
      simp only [norm_mul, Complex.norm_I, one_mul] at ha
      nlinarith [norm_nonneg ξ, norm_nonneg ((z₁ - z₂) 0), norm_nonneg ((z₁ - z₂) 1),
        le_max_right M 0]
  have hw_d : ∀ y : ℝ, HasDerivAt w (v y (w y)) y := fun y ↦ by
    rw [hasDerivAt_pi]; have hwy := (satisfiesSpectralVecAt_iff_deriv_eq u ξ w y t).mp (hw y)
    intro i; fin_cases i
    · rw [Fin.zero_eta, (hv_comp y (w y)).1, ← hwy.2.1]; exact (hwy.1 0).hasDerivAt
    · rw [Fin.mk_one, (hv_comp y (w y)).2, ← hwy.2.2]; exact (hwy.1 1).hasDerivAt
  exact ODE_solution_unique_of_mem_Icc hv_lip
    ⟨by linarith [min_le_left x₀ x], by linarith [le_max_left x₀ x]⟩
    (continuous_iff_continuousAt.mpr fun y ↦ (hw_d y).continuousAt).continuousOn
    (fun y _ ↦ hw_d y) (fun _ _ ↦ Set.mem_univ _) continuous_const.continuousOn
    (fun y _ ↦ by rw [show v y 0 = 0 from Matrix.mulVec_zero _]; exact hasDerivAt_const y 0)
    (fun _ _ ↦ Set.mem_univ _) hw0
    ⟨by linarith [min_le_right x₀ x], by linarith [le_max_right x₀ x]⟩

/-- **Equation `\label{ZEqnNum863995}` (bound-state asymptotic identification)**:
identifies $H = \omega \varphi$ from Eq. (3) and scaled ray-filter asymptotics. -/
theorem eq_smul_of_satisfiesSpectralVecAt_of_tendsto (u : ℝ → ℝ → ℂ) (ξ ω : ℂ)
    (H φ : ℝ → Fin 2 → ℂ) (scale : ℝ → ℂ) (v₀ : Fin 2 → ℂ) (i₀ : Fin 2) (t : ℝ)
    (l : Filter ℝ) [l.NeBot] (hl_ray : ∀ U ∈ l, ∃ S ⊆ U, IsOpen S ∧ Convex ℝ S ∧ S ∈ l)
    (hu_cont : Continuous (fun y : ℝ ↦ u y t))
    (hφ : ∀ x : ℝ, SatisfiesSpectralVecAt u ξ φ x t)
    (hH : ∀ x : ℝ, SatisfiesSpectralVecAt u ξ H x t)
    (hscale : Tendsto (fun x : ℝ ↦ ‖scale x‖) l atTop) (hv₀ : v₀ i₀ ≠ 0)
    (hφ_lim : ∀ i : Fin 2, Tendsto (fun x : ℝ ↦ scale x * φ x i) l (nhds (v₀ i)))
    (hH_lim : ∀ i : Fin 2, Tendsto (fun x : ℝ ↦ scale x * (H x i - ω * φ x i)) l (nhds 0)) :
    ∀ x : ℝ, H x = ω • φ x := by
  let w : ℝ → Fin 2 → ℂ := fun x ↦ H x - ω • φ x
  have hw_spec : ∀ x, SatisfiesSpectralVecAt u ξ w x t := fun x ↦ by
    rw [satisfiesSpectralVecAt_iff_deriv_eq]
    rcases (satisfiesSpectralVecAt_iff_deriv_eq _ _ _ _ _).mp (hH x) with ⟨hHd, hH0, hH1⟩
    rcases (satisfiesSpectralVecAt_iff_deriv_eq _ _ _ _ _).mp (hφ x) with ⟨hφd, hφ0, hφ1⟩
    have hd : ∀ i, HasDerivAt (fun y ↦ w y i)
        (deriv (fun y ↦ H y i) x - ω * deriv (fun y ↦ φ y i) x) x :=
      fun i ↦ (hHd i).hasDerivAt.sub ((hφd i).hasDerivAt.const_mul ω)
    exact ⟨fun i ↦ (hd i).differentiableAt,
      by rw [(hd 0).deriv, hH0, hφ0]; simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
      by rw [(hd 1).deriv, hH1, hφ1]; simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have hW_const : ∀ x, wronskian (w x) (φ x) = wronskian (w 0) (φ 0) := fun x ↦ by
    simpa only [wronskian_def] using det_eq_of_satisfiesSpectralMatAt u ξ
      (fun z ↦ fromCols (w z) (φ z)) t (fun y ↦ (satisfiesSpectralMatAt_iff_cols _ _ _ _ _).mpr
        (by simpa only [col0_fromCols, col1_fromCols] using ⟨hw_spec y, hφ y⟩)) x 0
  have hW_zero : wronskian (w 0) (φ 0) = 0 := by
    by_contra hne
    have hlim0 : Tendsto (fun x : ℝ ↦ ‖(scale x) ^ 2 * wronskian (w 0) (φ 0)‖) l (nhds 0) := by
      have hp : Tendsto (fun x : ℝ ↦ (scale x) ^ 2 * wronskian (w 0) (φ 0)) l (nhds 0) := by
        rw [show (fun x ↦ (scale x) ^ 2 * wronskian (w 0) (φ 0)) = fun x ↦
            (scale x * (H x 0 - ω * φ x 0)) * (scale x * φ x 1) -
            (scale x * (H x 1 - ω * φ x 1)) * (scale x * φ x 0) from funext fun x ↦ by
          rw [← hW_const x, wronskian_apply]
          simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
        simpa using ((hH_lim 0).mul (hφ_lim 1)).sub ((hH_lim 1).mul (hφ_lim 0))
      simpa using hp.norm
    have htop : Tendsto (fun x : ℝ ↦ ‖(scale x) ^ 2 * wronskian (w 0) (φ 0)‖) l atTop := by
      rw [show (fun x ↦ ‖(scale x) ^ 2 * wronskian (w 0) (φ 0)‖) =
          fun x ↦ (‖scale x‖ * ‖scale x‖) * ‖wronskian (w 0) (φ 0)‖ from
        funext fun x ↦ by rw [norm_mul, norm_pow, sq]]
      exact (hscale.atTop_mul_atTop₀ hscale).atTop_mul_const (norm_pos_iff.mpr hne)
    obtain ⟨x, hx1, hx2⟩ := ((hlim0.eventually (Iio_mem_nhds zero_lt_one)).and
      (htop.eventually (Ici_mem_atTop (1 : ℝ)))).exists; linarith
  have hW_all : ∀ x, wronskian (w x) (φ x) = 0 := fun x ↦ (hW_const x).trans hW_zero
  obtain ⟨S, hS_sub, hS_open, hS_conv, hS_mem⟩ := hl_ray {x | φ x i₀ ≠ 0} (by
    filter_upwards [(hφ_lim i₀).eventually (isOpen_ne.mem_nhds hv₀)] with x hx
    exact right_ne_zero_of_mul hx)
  obtain ⟨x₁, hx₁⟩ := l.nonempty_of_mem hS_mem
  have hr_d : ∀ x ∈ S, HasDerivAt (fun y ↦ w y i₀ / φ y i₀) 0 x := fun x hx ↦ by
    have hw_x := (satisfiesSpectralVecAt_iff_deriv_eq u ξ w x t).mp (hw_spec x)
    have hφ_x := (satisfiesSpectralVecAt_iff_deriv_eq u ξ φ x t).mp (hφ x)
    have hW := hW_all x; rw [wronskian_apply] at hW
    convert (hw_x.1 i₀).hasDerivAt.div (hφ_x.1 i₀).hasDerivAt (hS_sub hx) using 1
    symm; rw [div_eq_zero_iff]; left
    fin_cases i₀
    · rw [Fin.zero_eta, hw_x.2.1, hφ_x.2.1]; linear_combination -star (u x t) * hW
    · rw [Fin.mk_one, hw_x.2.2, hφ_x.2.2]; linear_combination u x t * hW
  have hr_const : ∀ x ∈ S, w x i₀ / φ x i₀ = w x₁ i₀ / φ x₁ i₀ := fun x hx ↦
    hS_conv.is_const_of_fderivWithin_eq_zero
      (fun y hy ↦ (hr_d y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by rw [(hr_d y hy).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
        (hS_open.uniqueDiffWithinAt hy)]; ext; simp) hx hx₁
  have hwi₀ : w x₁ i₀ = 0 := by
    have hr_lim : Tendsto (fun x : ℝ ↦ w x i₀ / φ x i₀) l (nhds 0) := by
      have hq := (hH_lim i₀).div (hφ_lim i₀) hv₀; rw [zero_div] at hq
      exact hq.congr' (by
        filter_upwards [hscale.eventually (Ioi_mem_atTop (0 : ℝ))] with x hx
        simpa [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
          mul_div_mul_left (w x i₀) (φ x i₀) (norm_pos_iff.mp hx))
    exact (div_eq_zero_iff.mp (tendsto_nhds_unique (tendsto_const_nhds.congr'
      (by filter_upwards [hS_mem] with x hx; exact (hr_const x hx).symm)) hr_lim)).resolve_right
      (hS_sub hx₁)
  have hw_x₁ : w x₁ = 0 := by
    have hW := hW_all x₁; rw [wronskian_apply] at hW; have hφne : φ x₁ i₀ ≠ 0 := hS_sub hx₁
    ext i; fin_cases i₀ <;> fin_cases i
    · exact hwi₀
    · rw [Fin.zero_eta] at hwi₀ hφne; rw [hwi₀, zero_mul, zero_sub, neg_eq_zero] at hW
      exact (mul_eq_zero.mp hW).resolve_right hφne
    · rw [Fin.mk_one] at hwi₀ hφne; rw [hwi₀, zero_mul, sub_zero] at hW
      exact (mul_eq_zero.mp hW).resolve_right hφne
    · exact hwi₀
  exact fun x ↦ sub_eq_zero.mp (vec_eq_zero_of_satisfiesSpectralVecAt_of_zero_at u ξ w t x₁
    hu_cont hw_spec hw_x₁ x)

/-- Upper-half-plane boundary uniqueness for the uniformized transmission coefficient $a(z, t)$
(Section 3, lines 250–272, and Section 4.1, line 405). -/
theorem scattering_a_const_of_upperHalfPlane (P : BoundaryParams) (a aU : ℂ → ℝ → ℂ)
    (t : ℝ) (ha_contSpec : ∀ ξ : ℝ, ξ ∈ continuousSpectrum P.ρ → a (ξ : ℂ) t = a (ξ : ℂ) 0)
    (haU_holo : ∀ s : ℝ, s = t ∨ s = 0 → DifferentiableOn ℂ (fun z ↦ aU z s) {z : ℂ | 0 < z.im})
    (haU_cont : ∀ s : ℝ, s = t ∨ s = 0 →
      ContinuousOn (fun z ↦ aU z s) {z : ℂ | 0 < z.im ∨ (z.im = 0 ∧ P.ρ < |z.re|)})
    (haU_sigma : ∀ (ξ s : ℝ), s = t ∨ s = 0 → ξ ∈ continuousSpectrum P.ρ →
      a (ξ : ℂ) s = aU ((ξ : ℂ) + (spectralP P.ρ ξ : ℂ)) s)
    (haU_gap : ∀ (ξ s : ℝ), s = t ∨ s = 0 → ξ ∈ Set.Ioo (-P.ρ) P.ρ →
      a (ξ : ℂ) s = aU ((ξ : ℂ) + discreteP P.ρ ξ) s) :
    (∀ ξ : ℝ, a (ξ : ℂ) t = a (ξ : ℂ) 0) ∧
      (∀ z : ℂ, 0 < z.im → aU z t = aU z 0) := by
  let Ω : Set ℂ := {z : ℂ | z.im ≠ 0 ∨ P.ρ < |z.re|}
  have hconv : ∀ (L : ℂ →ₗ[ℝ] ℝ) (c : ℝ), IsPreconnected {z : ℂ | c < L z} := fun L c ↦
    (convex_iff_forall_pos.mpr fun x hx y hy a b ha hb hab ↦ by
      have h1 := mul_lt_mul_of_pos_left (show c < L x from hx) ha
      have h2 := mul_lt_mul_of_pos_left (show c < L y from hy) hb
      have h3 : a * c + b * c = c := by linear_combination c * hab
      change c < L (a • x + b • y); rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith).isPreconnected
  have hΩ_conn : IsPreconnected Ω := by
    have hU := (((hconv Complex.imCLM.toLinearMap 0).union'
      ⟨⟨2 * P.ρ, 1⟩, by simp, by simp [P.hρ]⟩ (hconv Complex.reCLM.toLinearMap P.ρ)).union'
      ⟨⟨2 * P.ρ, -1⟩, Or.inr (by simp [P.hρ]), by simp⟩
      (hconv (-Complex.imCLM.toLinearMap) 0)).union'
      ⟨⟨-2 * P.ρ, 1⟩, Or.inl (Or.inl (by simp)), by simp; linarith [P.hρ]⟩
      (hconv (-Complex.reCLM.toLinearMap) P.ρ)
    convert hU using 1; ext z
    simp only [Ω, Set.mem_ofPred_eq, Set.mem_union, lt_abs, LinearMap.neg_apply,
      ContinuousLinearMap.coe_coe, Complex.imCLM_apply, Complex.reCLM_apply, neg_pos, lt_neg]
    exact ⟨fun h ↦ h.elim (fun hi ↦ (lt_or_gt_of_ne hi).elim (fun h ↦ Or.inl (Or.inr h))
        (fun h ↦ Or.inl (Or.inl (Or.inl h))))
        (fun hr ↦ hr.elim (fun h ↦ Or.inl (Or.inl (Or.inr h))) (fun h ↦ Or.inr (by linarith))),
      fun h ↦ h.elim (fun h ↦ h.elim (fun h ↦ h.elim (fun h ↦ Or.inl h.ne')
        (fun h ↦ Or.inr (Or.inl h))) (fun h ↦ Or.inl h.ne)) (fun h ↦ Or.inr (Or.inr (by linarith)))⟩
  have hΩ_nonneg : Ω ∩ {z : ℂ | 0 ≤ z.im} = {z : ℂ | 0 < z.im ∨ (z.im = 0 ∧ P.ρ < |z.re|)} := by
    ext z; simp only [Ω, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ Or.inl (lt_of_le_of_ne h2 h.symm))
      (fun h ↦ (eq_or_lt_of_le h2).elim (fun h0 ↦ Or.inr ⟨h0.symm, h⟩) Or.inl),
      fun h ↦ h.elim (fun hp ↦ ⟨Or.inl hp.ne', hp.le⟩) (fun ⟨h0, hr⟩ ↦ ⟨Or.inr hr, h0.symm.le⟩)⟩
  have hf_zero : Set.EqOn (fun z : ℂ ↦ aU z t - aU z 0) 0 (Ω ∩ {z : ℂ | 0 ≤ z.im}) := by
    refine TauCeti.eqOn_zero_of_zero_on_real_axis
      ((isOpen_ne_fun Complex.continuous_im continuous_const).union
        (isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_re))) hΩ_conn
      (fun z hz ↦ hz.elim (fun h ↦ Or.inl (by simpa using h)) (fun h ↦ Or.inr (by simpa using h)))
      (x := 2 * P.ρ) (Or.inr (by simp [abs_of_pos P.hρ, P.hρ]))
      (by rw [hΩ_nonneg]; exact (haU_cont t (Or.inl rfl)).sub (haU_cont 0 (Or.inr rfl)))
      (by rw [Set.inter_eq_right.mpr (show {z : ℂ | 0 < z.im} ⊆ Ω from fun z hz ↦ Or.inl hz.ne')]
          exact (haU_holo t (Or.inl rfl)).sub (haU_holo 0 (Or.inr rfl))) ?_
    intro z hz hzim
    have hzre : P.ρ < |z.re| := hz.resolve_left (not_not.mpr hzim)
    set r : ℝ := z.re; set ξ : ℝ := (r + P.ρ ^ 2 / r) / 2
    have hr_ne : r ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hzre; linarith [P.hρ]
    have hdiff_sq : ξ ^ 2 - P.ρ ^ 2 = ((r - P.ρ ^ 2 / r) / 2) ^ 2 := by
      simp only [ξ]; field_simp [hr_ne]; ring
    have hnum_eq : (r - P.ρ ^ 2 / r) / 2 = (r ^ 2 - P.ρ ^ 2) / (2 * r) := by field_simp [hr_ne]
    have hsq_pos : 0 < r ^ 2 - P.ρ ^ 2 := by
      have : P.ρ ^ 2 < |r| ^ 2 := by nlinarith [P.hρ]
      rw [sq_abs] at this; linarith
    have hξ_mem : ξ ∈ continuousSpectrum P.ρ ∧ ξ + spectralP P.ρ ξ = r := by
      rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
      · have hle : ξ ≤ -P.ρ := by
          have := div_nonpos_of_nonneg_of_nonpos (sq_nonneg (r + P.ρ)) (by linarith : 2 * r ≤ 0)
          have h2 : ξ + P.ρ = (r + P.ρ) ^ 2 / (2 * r) := by simp only [ξ]; field_simp [hr_ne]; ring
          linarith
        have hnp : (r - P.ρ ^ 2 / r) / 2 ≤ 0 := by
          rw [hnum_eq]; exact div_nonpos_of_nonneg_of_nonpos hsq_pos.le (by linarith)
        refine ⟨mem_continuousSpectrum_iff.mpr (Or.inl hle), ?_⟩
        rw [spectralP_def, hdiff_sq, ite_eq_right_iff.mpr fun h0 ↦ False.elim (by linarith [P.hρ]),
          Real.sqrt_sq_eq_abs, abs_of_nonpos hnp]; simp only [ξ]; ring
      · have hge : P.ρ ≤ ξ := by
          have := div_nonneg (sq_nonneg (r - P.ρ)) (by linarith : 0 ≤ 2 * r)
          have h2 : ξ - P.ρ = (r - P.ρ) ^ 2 / (2 * r) := by simp only [ξ]; field_simp [hr_ne]; ring
          linarith
        have hnn : 0 ≤ (r - P.ρ ^ 2 / r) / 2 := by
          rw [hnum_eq]; exact div_nonneg hsq_pos.le (by linarith)
        refine ⟨mem_continuousSpectrum_iff.mpr (Or.inr hge), ?_⟩
        rw [spectralP_def, hdiff_sq,
          ite_eq_left_iff.mpr fun h0 ↦ False.elim (h0 (by linarith [P.hρ])), Real.sqrt_sq hnn]
        simp only [ξ]; ring
    rw [show z = (ξ : ℂ) + (spectralP P.ρ ξ : ℂ) from
        Complex.ext (by simp [r, hξ_mem.2]) (by simp [hzim]),
      ← haU_sigma ξ t (Or.inl rfl) hξ_mem.1, ← haU_sigma ξ 0 (Or.inr rfl) hξ_mem.1,
      ha_contSpec ξ hξ_mem.1, sub_self]
  refine ⟨fun ξ ↦ ?_, fun z hz ↦ sub_eq_zero.mp (hf_zero (by rw [hΩ_nonneg]; exact Or.inl hz))⟩
  by_cases hmem : ξ ∈ continuousSpectrum P.ρ
  · exact ha_contSpec ξ hmem
  · have hgap : ξ ∈ Set.Ioo (-P.ρ) P.ρ := by
      rw [mem_continuousSpectrum_iff, not_or, not_le, not_le] at hmem; exact hmem
    have hzim : 0 < ((ξ : ℂ) + discreteP P.ρ ξ).im := by
      simp only [discreteP_def, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul,
        one_mul, zero_add]; exact Real.sqrt_pos.mpr (by rcases hgap with ⟨h1, h2⟩; nlinarith)
    rw [haU_gap ξ t (Or.inl rfl) hgap, haU_gap ξ 0 (Or.inr rfl) hgap]
    exact sub_eq_zero.mp (hf_zero ⟨Or.inl hzim.ne', hzim.le⟩)

/-- Upper-half-plane boundary uniqueness on the real $\xi$-axis for the transmission coefficient
$a(\xi, t)$ (Section 3, lines 250–272, and Section 4.1, line 405). -/
theorem scattering_a_const_on_real_of_upperHalfPlane (P : BoundaryParams) (a aU : ℂ → ℝ → ℂ)
    (t : ℝ) (ha_contSpec : ∀ ξ : ℝ, ξ ∈ continuousSpectrum P.ρ → a (ξ : ℂ) t = a (ξ : ℂ) 0)
    (haU_holo : ∀ s : ℝ, s = t ∨ s = 0 → DifferentiableOn ℂ (fun z ↦ aU z s) {z : ℂ | 0 < z.im})
    (haU_cont : ∀ s : ℝ, s = t ∨ s = 0 →
      ContinuousOn (fun z ↦ aU z s) {z : ℂ | 0 < z.im ∨ (z.im = 0 ∧ P.ρ < |z.re|)})
    (haU_sigma : ∀ (ξ s : ℝ), s = t ∨ s = 0 → ξ ∈ continuousSpectrum P.ρ →
      a (ξ : ℂ) s = aU ((ξ : ℂ) + (spectralP P.ρ ξ : ℂ)) s)
    (haU_gap : ∀ (ξ s : ℝ), s = t ∨ s = 0 → ξ ∈ Set.Ioo (-P.ρ) P.ρ →
      a (ξ : ℂ) s = aU ((ξ : ℂ) + discreteP P.ρ ξ) s) :
    ∀ ξ : ℝ, a (ξ : ℂ) t = a (ξ : ℂ) 0 :=
  (scattering_a_const_of_upperHalfPlane P a aU t ha_contSpec haU_holo haU_cont haU_sigma
    haU_gap).1

/-! ### Private helpers and Headline Theorem 1 (`\label{thm1}`, `main.tex:443–449`) -/

private theorem lemma1_auxPhi_rel {N : ℕ} (u : ℝ → ℝ → ℂ) (ξ : ℂ) (ξn : Fin N → ℝ → ℝ)
    (G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (f : ℝ → ℝ → Fin 2 → ℂ) (k : Fin N ⊕ Fin N) (t : ℝ)
    (hG : ∀ y, SatisfiesAdjointSpectralVecAt u (extEigenvalue ξn k t : ℂ)
      (fun z ↦ extSourceVec G k z t) y t)
    (hf : ∀ y, SatisfiesSpectralVecAt u ξ (fun z ↦ f z t) y t)
    (hint : Integrable (fun s ↦ vecDot (extSourceVec G k s t) (f s t)) volume) :
    (Tendsto (fun y ↦ sigma3Pairing (extSourceVec G k y t) (f y t)) atBot (nhds 0) →
      ∀ y, HasDerivAt (fun z ↦ auxPhiMinusVec G f k z t) (vecDot (extSourceVec G k y t) (f y t)) y
        ∧ sigma3Pairing (extSourceVec G k y t) (f y t) +
          I * (ξ - (extEigenvalue ξn k t : ℂ)) * auxPhiMinusVec G f k y t = 0) ∧
    (Tendsto (fun y ↦ sigma3Pairing (extSourceVec G k y t) (f y t)) atTop (nhds 0) →
      ∀ y, HasDerivAt (fun z ↦ auxPhiPlusVec G f k z t) (vecDot (extSourceVec G k y t) (f y t)) y
        ∧ sigma3Pairing (extSourceVec G k y t) (f y t) +
          I * (ξ - (extEigenvalue ξn k t : ℂ)) * auxPhiPlusVec G f k y t = 0) := by
  have hcont : Continuous (fun s ↦ vecDot (extSourceVec G k s t) (f s t)) := by
    have hGc : ∀ i, Continuous (fun z ↦ extSourceVec G k z t i) := fun i ↦
      continuous_iff_continuousAt.mpr fun z ↦
        (((satisfiesAdjointSpectralVecAt_iff _ _ _ _ _).mp (hG z)).1 i).continuousAt
    have hfc : ∀ i, Continuous (fun z ↦ f z t i) := fun i ↦
      continuous_iff_continuousAt.mpr fun z ↦
        (((satisfiesSpectralVecAt_iff _ _ _ _ _).mp (hf z)).1 i).continuousAt
    rw [show (fun s ↦ vecDot (extSourceVec G k s t) (f s t)) =
      fun s ↦ extSourceVec G k s t 0 * f s t 0 + extSourceVec G k s t 1 * f s t 1 from
      funext fun s ↦ vecDot_def _ _]
    exact ((hGc 0).mul (hfc 0)).add ((hGc 1).mul (hfc 1))
  refine ⟨fun hlim y ↦ ?_, fun hlim y ↦ ?_⟩
  · have hd := fun z ↦ by
      simpa only [auxPhiMinusVec_def] using hasDerivAt_setIntegral_Iic hint hcont z
    exact ⟨hd y, lemma1_eq30_of_tendsto_zero u ξ (extEigenvalue ξn k t : ℂ) _ _ _ t atBot hG hf hd
      (by simpa only [auxPhiMinusVec_def, mul_zero, add_zero] using
        hlim.add ((tendsto_setIntegral_Iic_atBot hint).const_mul _)) y⟩
  · have hd := fun z ↦ by
      simpa only [auxPhiPlusVec_def] using hasDerivAt_neg_setIntegral_Ici hint hcont z
    exact ⟨hd y, lemma1_eq30_of_tendsto_zero u ξ (extEigenvalue ξn k t : ℂ) _ _ _ t atTop hG hf hd
      (by simpa only [auxPhiPlusVec_def, mul_zero, add_zero] using
        hlim.add ((tendsto_neg_setIntegral_Ici_atTop hint).const_mul _)) y⟩

private theorem det_tendsto_of_entry_tendsto {ρ α ξ p s : ℝ} {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {l : Filter ℝ} (hlim : ∀ i j,
      Tendsto (fun x ↦ (f x - jostModelMatrix ρ α (ξ : ℂ) (p : ℂ) x s) i j) l (nhds 0)) :
    Tendsto (fun x ↦ (f x).det - (jostModelMatrix ρ α (ξ : ℂ) (p : ℂ) x s).det) l (nhds 0) := by
  set E := fun x ↦ jostModelMatrix ρ α (ξ : ℂ) (p : ℂ) x s
  have hp0 : ∀ {g₁ g₂ : ℝ → ℂ} {c : ℝ}, (∀ x, ‖g₂ x‖ ≤ c) → Tendsto g₁ l (nhds 0) →
      Tendsto (fun x ↦ g₁ x * g₂ x) l (nhds 0) := fun {g₁ g₂ c} hc hg₁ ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hp : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
    filter_upwards [Metric.tendsto_nhds.mp hg₁ (ε / max c 1) (div_pos hε hp)] with x hx
    rw [dist_zero_right] at hx ⊢
    calc ‖g₁ x * g₂ x‖ = ‖g₁ x‖ * ‖g₂ x‖ := norm_mul _ _
      _ ≤ ‖g₁ x‖ * max c 1 := mul_le_mul_of_nonneg_left (le_trans (hc x) (le_max_left _ _))
          (norm_nonneg _)
      _ < (ε / max c 1) * max c 1 := mul_lt_mul_of_pos_right hx hp
      _ = ε := div_mul_cancel₀ ε hp.ne'
  rw [show (fun x ↦ (f x).det - (E x).det) = fun x ↦
      (f x - E x) 0 0 * (f x - E x) 1 1 + (f x - E x) 0 0 * E x 1 1 + (f x - E x) 1 1 * E x 0 0 -
      ((f x - E x) 0 1 * (f x - E x) 1 0 + (f x - E x) 0 1 * E x 1 0 +
        (f x - E x) 1 0 * E x 0 1) from funext fun x ↦ by
    rw [← eta_matrixTwo (f x), ← eta_matrixTwo (E x), det_matrixTwo, det_matrixTwo]
    simp only [Matrix.sub_apply, matrixTwo_zero_zero, matrixTwo_zero_one, matrixTwo_one_zero,
      matrixTwo_one_one]; ring]
  have hb := fun x i j ↦ norm_jostModelMatrix_le_of_real ρ α ξ p x s i j
  simpa using (((hlim 0 0).mul (hlim 1 1)).add (hp0 (fun x ↦ hb x 1 1) (hlim 0 0)) |>.add
    (hp0 (fun x ↦ hb x 0 0) (hlim 1 1))).sub (((hlim 0 1).mul (hlim 1 0)).add
    (hp0 (fun x ↦ hb x 1 0) (hlim 0 1)) |>.add (hp0 (fun x ↦ hb x 0 1) (hlim 1 0)))

/-- **Theorem 1** (`\label{thm1}`, `main.tex`, lines 443–449):
Under Condition (A), the scattering data satisfy for all $t \ge 0$:
1. $a(\xi, t) = a(\xi, 0)$ for all $\xi \in \mathbb{R}$ (and $a_U(z, t) = a_U(z, 0)$ on the upper
   half-plane $\mathrm{Im}\,z > 0$, corresponding to $\Gamma_+$);
2. $b(\xi, t) = b(\xi, 0)\exp(-2i\rho^2 t - 4i\xi p(\xi) t)$ for $\xi \in \Sigma$;
3. $\xi_k(t) = \xi_k(0)$ for $k = 1, \dots, N$;
4. $c_k(t) = c_k(0)\exp(-2i\rho^2 t - 4i\xi_k(0) p_k t -
   \int_0^t (A_k(\tau) + A_k^*(\tau))\,d\tau)$. -/
theorem theorem1_evolution_caseA (P : BoundaryParams) (N : ℕ)
    (u : ℝ → ℝ → ℂ) (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (A : Fin N → ℝ → ℂ)
    (fMinus fPlus : ℂ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (D : ScatteringData N) (aU : ℂ → ℝ → ℂ)
    (hnls : ∀ x t : ℝ, 0 ≤ t → SatisfiesNLSWithSourceAt N u F G x t)
    (hcondA : SatisfiesConditionA N u (fun n t ↦ (D.ξ n t : ℂ)) F G A)
    (hscat : IsScatteringDataFor P N u fMinus fPlus D)
    (hu_reg : ∀ x t : ℝ, 0 ≤ t → DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hab_cont : ∀ t : ℝ, 0 ≤ t →
      ContinuousOn (fun ξ : ℝ ↦ D.a (ξ : ℂ) t) (continuousSpectrum P.ρ) ∧
      ContinuousOn (fun ξ : ℝ ↦ D.b (ξ : ℂ) t) (continuousSpectrum P.ρ))
    (hcont_diff : ∀ ξ : ℝ, P.ρ < |ξ| → ∀ t : ℝ, 0 ≤ t →
      DifferentiableAt ℝ (fun s ↦ D.a (ξ : ℂ) s) t ∧ DifferentiableAt ℝ (fun s ↦ D.b (ξ : ℂ) s) t ∧
      ∀ i j : Fin 2, DifferentiableAt ℝ (fun s ↦ fPlus (ξ : ℂ) 0 s i j) t)
    (hcont_mixed : ∀ ξ : ℝ, P.ρ < |ξ| → ∀ x t : ℝ, 0 ≤ t →
      HasZSMixedDerivAt u (ξ : ℂ) (fun y s ↦ col0 (fMinus (ξ : ℂ) y s)) x t ∧
      HasZSMixedDerivAt u (ξ : ℂ) (fun y s ↦ col1 (fMinus (ξ : ℂ) y s)) x t ∧
      HasZSMixedDerivAt u (ξ : ℂ) (fun y s ↦ col0 (fPlus (ξ : ℂ) y s)) x t ∧
      HasZSMixedDerivAt u (ξ : ℂ) (fun y s ↦ col1 (fPlus (ξ : ℂ) y s)) x t)
    (hGF_cont_int : ∀ ξ : ℝ, P.ρ < |ξ| → ∀ (k : Fin N ⊕ Fin N) (t : ℝ), 0 ≤ t →
      Integrable (fun s ↦ vecDot (extSourceVec G k s t) (col0 (fMinus (ξ : ℂ) s t))) volume ∧
      Integrable (fun s ↦ vecDot (extSourceVec G k s t) (col1 (fMinus (ξ : ℂ) s t))) volume ∧
      Integrable (fun s ↦ vecDot (extSourceVec G k s t) (col0 (fPlus (ξ : ℂ) s t))) volume ∧
      Integrable (fun s ↦ vecDot (extSourceVec G k s t) (col1 (fPlus (ξ : ℂ) s t))) volume)
    (hGF_cont_lim : ∀ ξ : ℝ, P.ρ < |ξ| → ∀ (k : Fin N ⊕ Fin N) (t : ℝ), 0 ≤ t →
      Tendsto (fun y ↦ sigma3Pairing (extSourceVec G k y t) (col0 (fMinus (ξ : ℂ) y t)))
        atBot (nhds 0) ∧
      Tendsto (fun y ↦ sigma3Pairing (extSourceVec G k y t) (col1 (fMinus (ξ : ℂ) y t)))
        atBot (nhds 0) ∧
      Tendsto (fun y ↦ sigma3Pairing (extSourceVec G k y t) (col0 (fPlus (ξ : ℂ) y t)))
        atTop (nhds 0) ∧
      Tendsto (fun y ↦ sigma3Pairing (extSourceVec G k y t) (col1 (fPlus (ξ : ℂ) y t)))
        atTop (nhds 0))
    (hf_cont_lim : ∀ ξ : ℝ, P.ρ < |ξ| → ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin 2,
      Tendsto (fun x ↦ (fMinus (ξ : ℂ) x t -
        P.jostModelMinus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atBot (nhds 0) ∧
      Tendsto (fun x ↦ (fPlus (ξ : ℂ) x t -
        P.jostModelPlus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atTop (nhds 0))
    (hH_cont_lim : ∀ ξ : ℝ, P.ρ < |ξ| → ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin 2,
      Tendsto (fun x ↦
        (laxEvolutionMat N u (ξ : ℂ) F (fMinus (ξ : ℂ)) (auxPhiMinusMat G (fMinus (ξ : ℂ))) x t -
          P.jostModelMinus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t *
            (-(I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ)) • pauli3)) i j)
        atBot (nhds 0) ∧
      Tendsto (fun x ↦
        (laxEvolutionMat N u (ξ : ℂ) F (fPlus (ξ : ℂ)) (auxPhiPlusMat G (fPlus (ξ : ℂ))) x t -
          P.jostModelPlus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t *
            (-(I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ)) • pauli3)) i j)
        atTop (nhds 0))
    (haU_holo : ∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (fun z ↦ aU z t) {z : ℂ | 0 < z.im})
    (haU_cont : ∀ t : ℝ, 0 ≤ t →
      ContinuousOn (fun z ↦ aU z t) {z : ℂ | 0 < z.im ∨ (z.im = 0 ∧ P.ρ < |z.re|)})
    (haU_sigma : ∀ (ξ t : ℝ), 0 ≤ t → ξ ∈ continuousSpectrum P.ρ →
      D.a (ξ : ℂ) t = aU ((ξ : ℂ) + (spectralP P.ρ ξ : ℂ)) t)
    (haU_gap : ∀ (ξ t : ℝ), 0 ≤ t → ξ ∈ Set.Ioo (-P.ρ) P.ρ →
      D.a (ξ : ℂ) t = aU ((ξ : ℂ) + discreteP P.ρ ξ) t)
    (hξ_cont : ∀ k : Fin N, ContinuousOn (D.ξ k) (Set.Ici 0))
    (ha_isol : ∀ x : ℝ, D.a (x : ℂ) 0 = 0 → ∀ᶠ y : ℝ in 𝓝 x, D.a (y : ℂ) 0 = 0 → y = x)
    (hξ_inj : Function.Injective (fun n : Fin N ↦ D.ξ n 0))
    (hc_reg : ∀ (m : Fin N) (t : ℝ), 0 ≤ t → D.c m t ≠ 0 ∧ DifferentiableAt ℝ (D.c m) t)
    (hdisc_reg : ∀ (m : Fin N) (x t : ℝ), 0 ≤ t →
      (∀ i : Fin 2, DifferentiableAt ℝ (fun s ↦ col1 (fPlus (D.ξ m 0 : ℂ) x s) i) t) ∧
      SatisfiesSpectralVecAt u (D.ξ m 0 : ℂ) (fun y ↦ col0 (fMinus (D.ξ m 0 : ℂ) y t)) x t ∧
      SatisfiesSpectralVecAt u (D.ξ m 0 : ℂ) (fun y ↦ col1 (fPlus (D.ξ m 0 : ℂ) y t)) x t)
    (hdisc_mixed : ∀ (m : Fin N) (x t : ℝ), 0 < t →
      HasZSMixedDerivAt u (D.ξ m 0 : ℂ) (fun y s ↦ col0 (fMinus (D.ξ m 0 : ℂ) y s)) x t ∧
      HasZSMixedDerivAt u (D.ξ m 0 : ℂ) (fun y s ↦ col1 (fPlus (D.ξ m 0 : ℂ) y s)) x t)
    (hF_prop : ∀ (m : Fin N) (t : ℝ), 0 ≤ t →
      ∃ αm : ℂ, ∀ y : ℝ, F m y t = αm • col1 (fPlus (D.ξ m t : ℂ) y t))
    (hφ_inv : ∀ (m : Fin N) (t : ℝ), 0 ≤ t → ∃ lm : ℂ, ∀ y : ℝ,
      vecInvolution (col0 (fMinus (D.ξ m t : ℂ) y t)) = lm • col0 (fMinus (D.ξ m t : ℂ) y t))
    (hGF_disc_int : ∀ (m : Fin N) (k : Fin N ⊕ Fin N) (t : ℝ), 0 ≤ t →
      Integrable (fun s ↦ vecDot (extSourceVec G k s t) (col0 (fMinus (D.ξ m 0 : ℂ) s t))) volume ∧
      Integrable (fun s ↦ vecDot (extSourceVec G k s t) (col1 (fPlus (D.ξ m 0 : ℂ) s t))) volume)
    (hGF_disc_lim : ∀ (m : Fin N) (k : Fin N ⊕ Fin N) (t : ℝ), 0 ≤ t →
      Tendsto (fun y ↦ sigma3Pairing (extSourceVec G k y t) (col0 (fMinus (D.ξ m 0 : ℂ) y t)))
        atBot (nhds 0) ∧
      Tendsto (fun y ↦ sigma3Pairing (extSourceVec G k y t) (col0 (fMinus (D.ξ m 0 : ℂ) y t)))
        atTop (nhds 0) ∧
      Tendsto (fun y ↦ sigma3Pairing (extSourceVec G k y t) (col1 (fPlus (D.ξ m 0 : ℂ) y t)))
        atTop (nhds 0))
    (hdisc_lim : ∀ (m : Fin N) (t : ℝ), 0 ≤ t → ∀ i : Fin 2,
      Tendsto (fun x : ℝ ↦ Complex.exp (I * discreteP P.ρ (D.ξ m 0) * (x : ℂ)) *
        (col0 (fMinus (D.ξ m 0 : ℂ) x t) i -
          col0 (P.jostModelMinus (D.ξ m 0 : ℂ) (discreteP P.ρ (D.ξ m 0)) x t) i)) atBot (nhds 0) ∧
      Tendsto (fun x : ℝ ↦ Complex.exp (-I * discreteP P.ρ (D.ξ m 0) * (x : ℂ)) *
        (col1 (fPlus (D.ξ m 0 : ℂ) x t) i -
          col1 (P.jostModelPlus (D.ξ m 0 : ℂ) (discreteP P.ρ (D.ξ m 0)) x t) i)) atTop (nhds 0))
    (hH_disc_lim : ∀ (m : Fin N) (t : ℝ), 0 < t → ∀ i : Fin 2,
      Tendsto (fun x : ℝ ↦ Complex.exp (I * discreteP P.ρ (D.ξ m 0) * (x : ℂ)) *
        (laxEvolutionVec N u (D.ξ m 0 : ℂ) F (fun y s ↦ col0 (fMinus (D.ξ m 0 : ℂ) y s))
          (auxPhiMinusVec G (fun y s ↦ col0 (fMinus (D.ξ m 0 : ℂ) y s))) x t i -
          (-I * (P.ρ : ℂ) ^ 2 - 2 * I * (D.ξ m 0 : ℂ) * discreteP P.ρ (D.ξ m 0)) *
            col0 (P.jostModelMinus (D.ξ m 0 : ℂ) (discreteP P.ρ (D.ξ m 0)) x t) i))
        atBot (nhds 0) ∧
      Tendsto (fun x : ℝ ↦ Complex.exp (-I * discreteP P.ρ (D.ξ m 0) * (x : ℂ)) *
        (laxEvolutionVec N u (D.ξ m 0 : ℂ) F (fun y s ↦ col1 (fPlus (D.ξ m 0 : ℂ) y s))
          (auxPhiPlusVec G (fun y s ↦ col1 (fPlus (D.ξ m 0 : ℂ) y s))) x t i -
          (I * (P.ρ : ℂ) ^ 2 + 2 * I * (D.ξ m 0 : ℂ) * discreteP P.ρ (D.ξ m 0)) *
            col1 (P.jostModelPlus (D.ξ m 0 : ℂ) (discreteP P.ρ (D.ξ m 0)) x t) i))
        atTop (nhds 0)) :
    ∀ t : ℝ, 0 ≤ t →
      ((∀ ξ : ℝ, D.a (ξ : ℂ) t = D.a (ξ : ℂ) 0) ∧
        (∀ z : ℂ, 0 < z.im → aU z t = aU z 0)) ∧
      (∀ ξ ∈ continuousSpectrum P.ρ, D.b (ξ : ℂ) t = D.b (ξ : ℂ) 0 *
        Complex.exp (-2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ) -
          4 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ) * (t : ℂ))) ∧
      (∀ k : Fin N, D.ξ k t = D.ξ k 0) ∧
      (∀ k : Fin N, D.c k t = D.c k 0 *
        Complex.exp (-2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ) -
          4 * I * (D.ξ k 0 : ℂ) * discreteP P.ρ (D.ξ k 0) * (t : ℂ) -
          ∫ τ in (0 : ℝ)..t, (A k τ + star (A k τ)))) := by
  rw [satisfiesConditionA_iff] at hcondA; rw [isScatteringDataFor_iff] at hscat
  have hab_gt : ∀ ξ : ℝ, P.ρ < |ξ| → ∀ t : ℝ, 0 ≤ t → D.a (ξ : ℂ) t = D.a (ξ : ℂ) 0 ∧
      D.b (ξ : ℂ) t = D.b (ξ : ℂ) 0 * Complex.exp (-2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ) -
        4 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ) * (t : ℂ)) := fun ξ hξ_gt t ht ↦ by
    have hξ_mem : ξ ∈ continuousSpectrum P.ρ := mem_continuousSpectrum_iff.mpr
      ((lt_abs.mp hξ_gt).elim (fun h ↦ Or.inr h.le) (fun h ↦ Or.inl (by linarith)))
    set p := spectralP P.ρ ξ; set ω := I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) * (p : ℂ)
    have hp_sq := spectralP_sq P.hρ.le hξ_mem
    have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
      have hpos : 0 < ξ ^ 2 - P.ρ ^ 2 := by nlinarith [abs_nonneg ξ, sq_abs ξ, P.hρ]
      simp only [p, spectralP_def]; split_ifs
      · exact (Real.sqrt_pos.mpr hpos).ne'
      · exact neg_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
    have hdetE_ne : (2 * (p : ℂ) * ((ξ : ℂ) - (p : ℂ)) / (P.ρ : ℂ) ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp_ne) fun h0 ↦ by
        rw [(sub_eq_zero.mp h0).symm] at hp_sq
        exact (Complex.ofReal_ne_zero.mpr P.hρ.ne') (sq_eq_zero_iff.mp (by
          linear_combination hp_sq))) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr P.hρ.ne'))
    have hode : ∀ s, 0 ≤ s → deriv (fun r ↦ D.a (ξ : ℂ) r) s = 0 ∧
        deriv (fun r ↦ D.b (ξ : ℂ) r) s = -2 * ω * D.b (ξ : ℂ) s := fun s hs ↦ by
      have hfM_s := fun y ↦ (hscat.1 ξ hξ_mem y s).1
      have hfP_s := fun y ↦ (hscat.1 ξ hξ_mem y s).2.1
      have hG_s := fun k y ↦ satisfiesAdjointSpectralVecAt_extSourceVec u D.ξ G y s
        (fun n ↦ (hcondA.2 n s hs).2.2.2.1 y) k
      have hφM0 := fun k y ↦ (lemma1_auxPhi_rel u (ξ : ℂ) D.ξ G
        (fun z r ↦ col0 (fMinus (ξ : ℂ) z r)) k s (hG_s k)
        (fun z ↦ ((satisfiesSpectralMatAt_iff_cols _ _ _ _ _).mp (hfM_s z)).1)
        (hGF_cont_int ξ hξ_gt k s hs).1).1 (hGF_cont_lim ξ hξ_gt k s hs).1 y
      have hφM1 := fun k y ↦ (lemma1_auxPhi_rel u (ξ : ℂ) D.ξ G
        (fun z r ↦ col1 (fMinus (ξ : ℂ) z r)) k s (hG_s k)
        (fun z ↦ ((satisfiesSpectralMatAt_iff_cols _ _ _ _ _).mp (hfM_s z)).2)
        (hGF_cont_int ξ hξ_gt k s hs).2.1).1 (hGF_cont_lim ξ hξ_gt k s hs).2.1 y
      have hφP0 := fun k y ↦ (lemma1_auxPhi_rel u (ξ : ℂ) D.ξ G (fun z r ↦ col0 (fPlus (ξ : ℂ) z r))
        k s (hG_s k) (fun z ↦ ((satisfiesSpectralMatAt_iff_cols _ _ _ _ _).mp (hfP_s z)).1)
        (hGF_cont_int ξ hξ_gt k s hs).2.2.1).2 (hGF_cont_lim ξ hξ_gt k s hs).2.2.1 y
      have hφP1 := fun k y ↦ (lemma1_auxPhi_rel u (ξ : ℂ) D.ξ G (fun z r ↦ col1 (fPlus (ξ : ℂ) z r))
        k s (hG_s k) (fun z ↦ ((satisfiesSpectralMatAt_iff_cols _ _ _ _ _).mp (hfP_s z)).2)
        (hGF_cont_int ξ hξ_gt k s hs).2.2.2).2 (hGF_cont_lim ξ hξ_gt k s hs).2.2.2 y
      have hHM_s := fun y ↦ lemma1_laxEvolutionMat_satisfiesSpectralMatAt N u (ξ : ℂ) D.ξ F G
        (fMinus (ξ : ℂ)) (auxPhiMinusMat G (fMinus (ξ : ℂ))) y s (hu_reg y s hs).1
        (hu_reg y s hs).2.1 (hu_reg y s hs).2.2 (hnls y s hs) (fun n ↦ (hcondA.2 n s hs).2.2.1 y)
        (hfM_s y) ((hasZSMixedDerivAt_iff _ _ _ _ _).mp (hcont_mixed ξ hξ_gt y s hs).1)
        ((hasZSMixedDerivAt_iff _ _ _ _ _).mp (hcont_mixed ξ hξ_gt y s hs).2.1)
        (fun k ↦ by simpa only [auxPhiMinusMat_def, vecTwo_zero] using hφM0 k y)
        (fun k ↦ by simpa only [auxPhiMinusMat_def, vecTwo_one] using hφM1 k y)
      have hHP_s := fun y ↦ lemma1_laxEvolutionMat_satisfiesSpectralMatAt N u (ξ : ℂ) D.ξ F G
        (fPlus (ξ : ℂ)) (auxPhiPlusMat G (fPlus (ξ : ℂ))) y s (hu_reg y s hs).1
        (hu_reg y s hs).2.1 (hu_reg y s hs).2.2 (hnls y s hs) (fun n ↦ (hcondA.2 n s hs).2.2.1 y)
        (hfP_s y) ((hasZSMixedDerivAt_iff _ _ _ _ _).mp (hcont_mixed ξ hξ_gt y s hs).2.2.1)
        ((hasZSMixedDerivAt_iff _ _ _ _ _).mp (hcont_mixed ξ hξ_gt y s hs).2.2.2)
        (fun k ↦ by simpa only [auxPhiPlusMat_def, vecTwo_zero] using hφP0 k y)
        (fun k ↦ by simpa only [auxPhiPlusMat_def, vecTwo_one] using hφP1 k y)
      have hfM_l : ∀ i j, Tendsto (fun x ↦ (fMinus (ξ : ℂ) x s -
          jostModelMatrix P.ρ P.αMinus (ξ : ℂ) (p : ℂ) x s) i j) atBot (nhds 0) := fun i j ↦ by
        simpa only [BoundaryParams.jostModelMinus_def] using (hf_cont_lim ξ hξ_gt s hs i j).1
      have hfP_l : ∀ i j, Tendsto (fun x ↦ (fPlus (ξ : ℂ) x s -
          jostModelMatrix P.ρ P.αPlus (ξ : ℂ) (p : ℂ) x s) i j) atTop (nhds 0) := fun i j ↦ by
        simpa only [BoundaryParams.jostModelPlus_def] using (hf_cont_lim ξ hξ_gt s hs i j).2
      have hdetM : (fMinus (ξ : ℂ) 0 s).det ≠ 0 := by
        rw [det_jostSolution_of_tendsto u _ s atBot P.hρ.ne' hp_sq hfM_s
          (det_tendsto_of_entry_tendsto hfM_l) 0]; exact hdetE_ne
      have hdetP : (fPlus (ξ : ℂ) 0 s).det ≠ 0 := by
        rw [det_jostSolution_of_tendsto u _ s atTop P.hρ.ne' hp_sq hfP_s
          (det_tendsto_of_entry_tendsto hfP_l) 0]; exact hdetE_ne
      have hHM_eq := eq_mul_of_satisfiesSpectralMatAt_of_tendsto u (ξ : ℂ) _ _ _ ((-ω) • pauli3) s
        atBot hfM_s hHM_s hdetM ⟨max 1 (|ξ - p| / |P.ρ|), Filter.Eventually.of_forall fun z i j ↦
          norm_jostModelMatrix_le_of_real P.ρ P.αMinus ξ p z s i j⟩ hfM_l (fun i j ↦ by
            simpa only [BoundaryParams.jostModelMinus_def] using (hH_cont_lim ξ hξ_gt s hs i j).1) 0
      have hHP_eq := eq_mul_of_satisfiesSpectralMatAt_of_tendsto u (ξ : ℂ) _ _ _ ((-ω) • pauli3) s
        atTop hfP_s hHP_s hdetP ⟨max 1 (|ξ - p| / |P.ρ|), Filter.Eventually.of_forall fun z i j ↦
          norm_jostModelMatrix_le_of_real P.ρ P.αPlus ξ p z s i j⟩ hfP_l (fun i j ↦ by
            simpa only [BoundaryParams.jostModelPlus_def] using (hH_cont_lim ξ hξ_gt s hs i j).2) 0
      have hS_d : ∀ i j : Fin 2,
          DifferentiableAt ℝ (fun r ↦ scatteringMatrix (D.a (ξ : ℂ) r) (D.b (ξ : ℂ) r) i j) s := by
        intro i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
          scatteringMatrix_zero_zero, scatteringMatrix_zero_one, scatteringMatrix_one_zero,
          scatteringMatrix_one_one]
        · exact (hcont_diff ξ hξ_gt s hs).1
        · exact Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp s
            (hcont_diff ξ hξ_gt s hs).2.1
        · exact (hcont_diff ξ hξ_gt s hs).2.1
        · exact Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp s
            (hcont_diff ξ hξ_gt s hs).1
      have hξ_ne : ∀ k : Fin N ⊕ Fin N, (ξ : ℂ) - (extEigenvalue D.ξ k s : ℂ) ≠ 0 := fun k ↦ by
        have hg : extEigenvalue D.ξ k s ∈ Set.Ioo (-P.ρ) P.ρ := by
          cases k with
          | inl n => rw [extEigenvalue_inl]; exact (hscat.2 n s).1
          | inr n => rw [extEigenvalue_inr]; exact (hscat.2 n s).1
        exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (by
          rcases hg with ⟨h1, h2⟩; rcases lt_abs.mp hξ_gt with h | h <;> linarith))
      exact scatteringMatrix_ode_of_lax hdetP
        ((curlyH_eq_fPlus_mul_deriv_S N u (ξ : ℂ) D.ξ F G (fMinus (ξ : ℂ)) (fPlus (ξ : ℂ))
          (auxPhiMinusMat G (fMinus (ξ : ℂ))) (auxPhiPlusMat G (fPlus (ξ : ℂ)))
          (fun r ↦ scatteringMatrix (D.a (ξ : ℂ) r) (D.b (ξ : ℂ) r)) 0 s
          (fun r ↦ (hscat.1 ξ hξ_mem 0 r).2.2) (hcont_diff ξ hξ_gt s hs).2.2 hS_d hξ_ne
          (fun k ↦ ⟨by simpa only [auxPhiMinusMat_def, vecTwo_zero] using (hφM0 k 0).2,
            by simpa only [auxPhiMinusMat_def, vecTwo_one] using (hφM1 k 0).2⟩)
          (fun k ↦ ⟨by simpa only [auxPhiPlusMat_def, vecTwo_zero] using (hφP0 k 0).2,
            by simpa only [auxPhiPlusMat_def, vecTwo_one] using (hφP1 k 0).2⟩)).symm.trans
          (curlyH_eq_commutator (hscat.1 ξ hξ_mem 0 s).2.2
            (by rwa [Matrix.mul_smul] at hHM_eq) (by rwa [Matrix.mul_smul] at hHP_eq)))
    exact ⟨scattering_a_const_of_deriv_zero ht fun s hs ↦ by
        rw [← (hode s hs.1).1]; exact (hcont_diff ξ hξ_gt s hs.1).1.hasDerivAt,
      scattering_b_evolution ht fun s hs ↦ by
        rw [show -2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξ : ℂ) * (p : ℂ) = -2 * ω by dsimp [ω]; ring,
          ← (hode s hs.1).2]; exact (hcont_diff ξ hξ_gt s hs.1).2.1.hasDerivAt⟩
  have hab_sigma : ∀ t, 0 ≤ t → (∀ ξ ∈ continuousSpectrum P.ρ, D.a (ξ : ℂ) t = D.a (ξ : ℂ) 0) ∧
      (∀ ξ ∈ continuousSpectrum P.ρ, D.b (ξ : ℂ) t = D.b (ξ : ℂ) 0 *
        Complex.exp (-2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ) -
          4 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ) * (t : ℂ))) := fun t ht ↦ by
    have hcl : ∀ ξ ∈ continuousSpectrum P.ρ, ξ ∈ closure {η : ℝ | P.ρ < |η|} := fun ξ hξ ↦ by
      rw [Metric.mem_closure_iff]; intro ε hε
      rcases mem_continuousSpectrum_iff.mp hξ with hle | hge
      · exact ⟨ξ - ε / 2, by rw [Set.mem_ofPred_eq, abs_of_neg (by linarith [P.hρ])]; linarith, by
          rw [Real.dist_eq, show ξ - (ξ - ε / 2) = ε / 2 by ring, abs_of_pos (half_pos hε)]
          exact half_lt_self hε⟩
      · exact ⟨ξ + ε / 2, by rw [Set.mem_ofPred_eq, abs_of_pos (by linarith [P.hρ])]; linarith, by
          rw [Real.dist_eq, show ξ - (ξ + ε / 2) = -(ε / 2) by ring, abs_neg,
            abs_of_pos (half_pos hε)]; exact half_lt_self hε⟩
    have hsub : {η : ℝ | P.ρ < |η|} ⊆ continuousSpectrum P.ρ := fun η hη ↦
      mem_continuousSpectrum_iff.mpr
        ((lt_abs.mp hη).elim (fun h ↦ Or.inr h.le) (fun h ↦ Or.inl (by linarith)))
    refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
    · have _ : (𝓝[{η : ℝ | P.ρ < |η|}] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl ξ hξ)
      exact tendsto_nhds_unique (((hab_cont t ht).1 ξ hξ).mono_left (nhdsWithin_mono ξ hsub))
        ((((hab_cont 0 le_rfl).1 ξ hξ).mono_left (nhdsWithin_mono ξ hsub)).congr'
          (by filter_upwards [self_mem_nhdsWithin] with η hη; exact (hab_gt η hη t ht).1.symm))
    · have _ : (𝓝[{η : ℝ | P.ρ < |η|}] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl ξ hξ)
      have hrhs : ContinuousOn (fun η : ℝ ↦ D.b (η : ℂ) 0 * Complex.exp (-2 * I * (P.ρ : ℂ) ^ 2 *
          (t : ℂ) - 4 * I * (η : ℂ) * (spectralP P.ρ η : ℂ) * (t : ℂ))) (continuousSpectrum P.ρ) :=
        (hab_cont 0 le_rfl).2.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.sub
          (((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
            (Complex.continuous_ofReal.comp_continuousOn (continuousOn_spectralP P.hρ))).mul
            continuousOn_const)))
      exact tendsto_nhds_unique (((hab_cont t ht).2 ξ hξ).mono_left (nhdsWithin_mono ξ hsub))
        (((hrhs ξ hξ).mono_left (nhdsWithin_mono ξ hsub)).congr'
          (by filter_upwards [self_mem_nhdsWithin] with η hη; exact (hab_gt η hη t ht).2.symm))
  have ha_both : ∀ (t : ℝ), 0 ≤ t →
      (∀ ξ : ℝ, D.a (ξ : ℂ) t = D.a (ξ : ℂ) 0) ∧ (∀ z : ℂ, 0 < z.im → aU z t = aU z 0) :=
    fun t ht ↦ scattering_a_const_of_upperHalfPlane P D.a aU t (hab_sigma t ht).1
      (fun s hs ↦ hs.elim (fun h ↦ h ▸ haU_holo t ht) (fun h ↦ h ▸ haU_holo 0 le_rfl))
      (fun s hs ↦ hs.elim (fun h ↦ h ▸ haU_cont t ht) (fun h ↦ h ▸ haU_cont 0 le_rfl))
      (fun η s hs hη ↦ hs.elim (fun h ↦ h ▸ haU_sigma η t ht hη)
        (fun h ↦ h ▸ haU_sigma η 0 le_rfl hη))
      (fun η s hs hη ↦ hs.elim (fun h ↦ h ▸ haU_gap η t ht hη)
        (fun h ↦ h ▸ haU_gap η 0 le_rfl hη))
  have ha_all : ∀ (ξ t : ℝ), 0 ≤ t → D.a (ξ : ℂ) t = D.a (ξ : ℂ) 0 := fun ξ t ht ↦
    (ha_both t ht).1 ξ
  have hξ_const : ∀ (k : Fin N) (t : ℝ), 0 ≤ t → D.ξ k t = D.ξ k 0 := fun k ↦
    discrete_eigenvalue_const_of_isolated_zeros ha_all (hξ_cont k)
      (fun s _ ↦ (hscat.2 k s).2.1) ha_isol
  refine fun t ht ↦ ⟨ha_both t ht, (hab_sigma t ht).2, fun k ↦ hξ_const k t ht, fun m ↦ ?_⟩
  set ξm := D.ξ m 0; set pm := discreteP P.ρ ξm; set κ := Real.sqrt (P.ρ ^ 2 - ξm ^ 2)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by rcases (hscat.2 m 0).1 with ⟨h1, h2⟩; nlinarith)
  let φm : ℝ → ℝ → Fin 2 → ℂ := fun y s ↦ col0 (fMinus (ξm : ℂ) y s)
  let ψm : ℝ → ℝ → Fin 2 → ℂ := fun y s ↦ col1 (fPlus (ξm : ℂ) y s)
  refine evolution_c_caseA P ht (hcondA.1 m)
    (fun s hs ↦ (hc_reg m s hs.1).2.continuousAt.continuousWithinAt) fun s hs_Ioo ↦ ?_
  have hs_pos : 0 < s := hs_Ioo.1; have hs : 0 ≤ s := hs_pos.le
  have hG_s := fun k y ↦ satisfiesAdjointSpectralVecAt_extSourceVec u D.ξ G y s
    (fun n ↦ (hcondA.2 n s hs).2.2.2.1 y) k
  have hH1_s := fun y ↦ lemma1_laxEvolutionVec_satisfiesSpectralVecAt N u (ξm : ℂ) D.ξ F G
    φm (auxPhiMinusVec G φm) y s (hu_reg y s hs).1 (hu_reg y s hs).2.1 (hu_reg y s hs).2.2
    (hnls y s hs) (fun n ↦ (hcondA.2 n s hs).2.2.1 y) (hdisc_reg m y s hs).2.1
    ((hasZSMixedDerivAt_iff _ _ _ _ _).mp (hdisc_mixed m y s hs_pos).1)
    (fun k ↦ (lemma1_auxPhi_rel u (ξm : ℂ) D.ξ G φm k s (hG_s k)
      (fun z ↦ (hdisc_reg m z s hs).2.1) (hGF_disc_int m k s hs).1).1 (hGF_disc_lim m k s hs).1 y)
  have hH2_s := fun y ↦ lemma1_laxEvolutionVec_satisfiesSpectralVecAt N u (ξm : ℂ) D.ξ F G
    ψm (auxPhiPlusVec G ψm) y s (hu_reg y s hs).1 (hu_reg y s hs).2.1 (hu_reg y s hs).2.2
    (hnls y s hs) (fun n ↦ (hcondA.2 n s hs).2.2.1 y) (hdisc_reg m y s hs).2.2
    ((hasZSMixedDerivAt_iff _ _ _ _ _).mp (hdisc_mixed m y s hs_pos).2)
    (fun k ↦ (lemma1_auxPhi_rel u (ξm : ℂ) D.ξ G ψm k s (hG_s k)
      (fun z ↦ (hdisc_reg m z s hs).2.2) (hGF_disc_int m k s hs).2).2
        (hGF_disc_lim m k s hs).2.2 y)
  have hu_c : Continuous (fun y : ℝ ↦ u y s) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hu_reg y s hs).2.1.continuousAt
  have hexpL : ∀ x : ℝ, Complex.exp (I * pm * (x : ℂ)) * Complex.exp (-I * pm * (x : ℂ)) = 1 :=
    fun x ↦ by rw [← Complex.exp_add, show I * pm * (x : ℂ) + -I * pm * (x : ℂ) = 0 by ring,
      Complex.exp_zero]
  have hexpR : ∀ x : ℝ, Complex.exp (-I * pm * (x : ℂ)) * Complex.exp (I * pm * (x : ℂ)) = 1 :=
    fun x ↦ by rw [mul_comm, hexpL x]
  set vL := vecTwo 1 (I * ((ξm : ℂ) - pm) / (P.ρ : ℂ) *
    Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (s : ℂ)))
  set vR := vecTwo (-I * ((ξm : ℂ) - pm) / (P.ρ : ℂ) *
    Complex.exp (-I * (P.αPlus : ℂ) + 2 * I * (P.ρ : ℂ) ^ 2 * (s : ℂ))) 1
  have hEL : ∀ (x : ℝ) (i : Fin 2), Complex.exp (I * pm * (x : ℂ)) *
      col0 (P.jostModelMinus (ξm : ℂ) pm x s) i = vL i := fun x i ↦ by
    rw [BoundaryParams.jostModelMinus_def, jostModelMatrix_def, matrixTwo_mul]; fin_cases i
    · simp only [Fin.zero_eta, col0_zero, matrixTwo_zero_zero, mul_zero, add_zero, one_mul, vL,
        vecTwo_zero, hexpL x]
    · simp only [Fin.mk_one, col0_one, matrixTwo_one_zero, mul_zero, add_zero, vL, vecTwo_one]
      rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, hexpL x, mul_one]
  have hER : ∀ (x : ℝ) (i : Fin 2), Complex.exp (-I * pm * (x : ℂ)) *
      col1 (P.jostModelPlus (ξm : ℂ) pm x s) i = vR i := fun x i ↦ by
    rw [BoundaryParams.jostModelPlus_def, jostModelMatrix_def, matrixTwo_mul]; fin_cases i
    · simp only [Fin.zero_eta, col1_zero, matrixTwo_zero_one, mul_zero, zero_add, vR, vecTwo_zero]
      rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, hexpR x, mul_one]
    · simp only [Fin.mk_one, col1_one, matrixTwo_one_one, mul_zero, zero_add, one_mul, vR,
        vecTwo_one, hexpR x]
  have hscL : Tendsto (fun x : ℝ ↦ ‖Complex.exp (I * pm * (x : ℂ))‖) atBot atTop := by
    rw [show (fun x : ℝ ↦ ‖Complex.exp (I * pm * (x : ℂ))‖) = fun x : ℝ ↦ Real.exp (-κ * x) from
      funext fun x ↦ by rw [Complex.norm_exp]; simp [pm, discreteP_def, κ]]
    exact Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atBot_of_neg (neg_lt_zero.mpr hκ_pos) tendsto_id)
  have hscR : Tendsto (fun x : ℝ ↦ ‖Complex.exp (-I * pm * (x : ℂ))‖) atTop atTop := by
    rw [show (fun x : ℝ ↦ ‖Complex.exp (-I * pm * (x : ℂ))‖) = fun x : ℝ ↦ Real.exp (κ * x) from
      funext fun x ↦ by rw [Complex.norm_exp]; simp [pm, discreteP_def, κ]]
    exact Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hκ_pos tendsto_id)
  have hψ_vR : ∀ i : Fin 2, Tendsto (fun x : ℝ ↦ Complex.exp (-I * pm * (x : ℂ)) * ψm x s i)
      atTop (nhds (vR i)) := fun i ↦ by
    rw [show (fun x : ℝ ↦ Complex.exp (-I * pm * (x : ℂ)) * ψm x s i) = fun x : ℝ ↦
      Complex.exp (-I * pm * (x : ℂ)) * (ψm x s i - col1 (P.jostModelPlus (ξm : ℂ) pm x s) i) +
        vR i from funext fun x ↦ by rw [mul_sub, hER x i, sub_add_cancel]]
    simpa only [zero_add, ψm, ξm, pm] using
      (hdisc_lim m s hs i).2.add (tendsto_const_nhds (x := vR i))
  have hcomb : ∀ {l : Filter ℝ} {sc h f e : ℝ → ℂ} {ω : ℂ},
      Tendsto (fun x ↦ sc x * (h x - ω * e x)) l (nhds 0) →
      Tendsto (fun x ↦ sc x * (f x - e x)) l (nhds 0) →
      Tendsto (fun x ↦ sc x * (h x - ω * f x)) l (nhds 0) := fun {l sc h f e ω} h1 h2 ↦ by
    rw [show (fun x ↦ sc x * (h x - ω * f x)) =
      fun x ↦ sc x * (h x - ω * e x) - ω * (sc x * (f x - e x)) from funext fun _ ↦ by ring]
    simpa using h1.sub (h2.const_mul ω)
  have hH1_eq := eq_smul_of_satisfiesSpectralVecAt_of_tendsto u (ξm : ℂ)
    (-I * (P.ρ : ℂ) ^ 2 - 2 * I * (ξm : ℂ) * pm)
    (fun y ↦ laxEvolutionVec N u (ξm : ℂ) F φm (auxPhiMinusVec G φm) y s) (fun y ↦ φm y s)
    (fun x : ℝ ↦ Complex.exp (I * pm * (x : ℂ))) vL 0 s atBot
    (fun U hU ↦ by obtain ⟨a, ha⟩ := mem_atBot_sets.mp hU
                   exact ⟨Set.Iio a, fun x hx ↦ ha x hx.le, isOpen_Iio, convex_Iio a,
                     Iio_mem_atBot a⟩)
    hu_c (fun y ↦ (hdisc_reg m y s hs).2.1) hH1_s hscL (by simp [vL])
    (fun i ↦ by
      rw [show (fun x : ℝ ↦ Complex.exp (I * pm * (x : ℂ)) * φm x s i) = fun x : ℝ ↦
        Complex.exp (I * pm * (x : ℂ)) * (φm x s i - col0 (P.jostModelMinus (ξm : ℂ) pm x s) i) +
          vL i from funext fun x ↦ by rw [mul_sub, hEL x i, sub_add_cancel]]
      simpa only [zero_add, φm, ξm, pm] using
        (hdisc_lim m s hs i).1.add (tendsto_const_nhds (x := vL i)))
    (fun i ↦ hcomb (hH_disc_lim m s hs_pos i).1 (hdisc_lim m s hs i).1)
  have hH2_eq := eq_smul_of_satisfiesSpectralVecAt_of_tendsto u (ξm : ℂ)
    (I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξm : ℂ) * pm)
    (fun y ↦ laxEvolutionVec N u (ξm : ℂ) F ψm (auxPhiPlusVec G ψm) y s) (fun y ↦ ψm y s)
    (fun x : ℝ ↦ Complex.exp (-I * pm * (x : ℂ))) vR 1 s atTop
    (fun U hU ↦ by obtain ⟨a, ha⟩ := mem_atTop_sets.mp hU
                   exact ⟨Set.Ioi a, fun x hx ↦ ha x hx.le, isOpen_Ioi, convex_Ioi a,
                     Ioi_mem_atTop a⟩)
    hu_c (fun y ↦ (hdisc_reg m y s hs).2.2) hH2_s hscR (by simp [vR]) hψ_vR
    (fun i ↦ hcomb (hH_disc_lim m s hs_pos i).2 (hdisc_lim m s hs i).2)
  obtain ⟨x₀, hx₀⟩ :=
    ((hψ_vR 1).eventually (isOpen_ne.mem_nhds (show vR 1 ≠ 0 by simp [vR]))).exists
  have hx₀_ne : ψm x₀ s ≠ 0 := fun h0 ↦ right_ne_zero_of_mul hx₀ (by rw [h0]; rfl)
  have hprop_x : ∀ y, φm y s = D.c m s • ψm y s := fun y ↦ by
    have h := (hscat.2 m s).2.2 y; rwa [hξ_const m s hs] at h
  have hprop_nhds : ∀ᶠ r in 𝓝 s, φm x₀ r = D.c m r • ψm x₀ r := by
    filter_upwards [Ici_mem_nhds hs_pos] with r hr
    have h := (hscat.2 m r).2.2 x₀; rwa [hξ_const m r hr] at h
  obtain ⟨αm, hαm⟩ := hF_prop m s hs; obtain ⟨lm, hlm⟩ := hφ_inv m s hs
  have hαm' : ∀ y, F m y s = αm • ψm y s := fun y ↦ by have h := hαm y; rwa [hξ_const m s hs] at h
  have hlm' : ∀ y, vecInvolution (φm y s) = lm • φm y s := fun y ↦ by
    have h := hlm y; rwa [hξ_const m s hs] at h
  have hlm_ne : lm ≠ 0 := fun h0 ↦ by
    have hinv0 := hlm' x₀; rw [h0, zero_smul] at hinv0
    have := congrArg vecInvolution hinv0
    rw [vecInvolution_vecInvolution, vecInvolution_zero_vec, hprop_x x₀] at this
    exact smul_ne_zero (hc_reg m s hs).1 hx₀_ne this
  let φmAux : ℝ → ℝ → Fin 2 → ℂ := fun y r ↦ D.c m r • ψm y r
  have hφAux : ∀ y, φmAux y s = φm y s := fun y ↦ (hprop_x y).symm
  have hH1_aux : laxEvolutionVec N u (ξm : ℂ) F φm (auxPhiMinusVec G φm) x₀ s =
      laxEvolutionVec N u (ξm : ℂ) F φmAux (auxPhiMinusVec G φm) x₀ s := by
    have hd : ∀ i, deriv (fun r ↦ φm x₀ r i) s = deriv (fun r ↦ φmAux x₀ r i) s := fun i ↦
      Filter.EventuallyEq.deriv_eq (by filter_upwards [hprop_nhds] with r hr; simp [φmAux, hr])
    rw [laxEvolutionVec_def, laxEvolutionVec_def, hd 0, hd 1, hφAux x₀]
  have hinj_s : Function.Injective (fun n : Fin N ↦ D.ξ n s) := fun n₁ n₂ heq ↦ by
    dsimp only at heq; rw [hξ_const n₁ s hs, hξ_const n₂ s hs] at heq; exact hξ_inj heq
  have hHm := curlyHm_eq_caseA N u D.ξ F G A D.c φmAux ψm (auxPhiMinusVec G φm)
    (auxPhiPlusVec G ψm) m x₀ s (hc_reg m s hs).1 hlm_ne hinj_s (fun _ ↦ rfl) (fun _ ↦ rfl)
    (hc_reg m s hs).2 (hdisc_reg m x₀ s hs).1
    (fun y ↦ by rw [hξ_const m s hs]; convert (hdisc_reg m y s hs).2.1 using 1; exact funext hφAux)
    (fun n y ↦ (hcondA.2 n s hs).2.2.2.1 y) hαm' (fun y ↦ by rw [hφAux y]; exact hlm' y)
    (hcondA.2 m s hs).2.2.2.2 (fun k ↦ by simp only [auxPhiMinusVec_def, hφAux]) (fun _ ↦ rfl)
    (fun k ↦ by simpa only [hφAux] using (hGF_disc_int m k s hs).1)
    (fun k ↦ by simpa only [hφAux] using (hGF_disc_lim m k s hs).1)
    (fun k ↦ by simpa only [hφAux] using (hGF_disc_lim m k s hs).2.1)
  rw [hξ_const m s hs, ← hH1_aux, hφAux x₀] at hHm
  rw [← deriv_c_caseA hx₀_ne (hprop_x x₀) (hH1_eq x₀) (hH2_eq x₀) hHm]
  exact (hc_reg m s hs).2.hasDerivAt

end
end

end Papers.arxiv_2301_04588
