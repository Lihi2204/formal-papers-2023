module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Hyeong Lee, "Chemical Integration of
   ODEs using Idealized Abstract Solutions", arXiv:2301.09987 (v1),
   https://arxiv.org/abs/2301.09987v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09987.KineticTransformations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Bifurcations, Shifted Pendulum, and Chaotic Attractor Networks

Formalizes Step `(B2)` (affine coordinate shifts), the supercritical Hopf bifurcation network,
the shifted pendulum Hamiltonian and Taylor polynomialization, and the Rössler and Lorenz
reaction networks from Chapter 6 (`chapter7.tex`), Appendix D (`appendix4.tex`), and Appendix F
(`appendix4andhalf.tex`) of Su Hyeong Lee, *Chemical Integration of ODEs using Idealized Abstract
Solutions* (`arXiv:2301.09987v1`).

## Source correspondence
- `chapter7.tex` (12–105; , , ,
  , ): `translateField`, `affineConjugateField`,
  `hopfDrift`, `hopfLimitCycle`, `shiftedPendulumDrift`, `pendulumHamiltonian`,
  `shiftedPendulumTaylorPoly`, `rosslerDrift`, `lorenzDrift`.
- `appendix4.tex` (13–62; ):
  `hasNoCrossNegIn_shiftedLorenzPoly_zero`.
- `appendix4andhalf.tex` (223–313; –, ,
  , ): `shiftedHopfPoly`,
  `hopfRepairedNetwork`, `shiftedRosslerPoly`, `rosslerRepairedNetwork`, `shiftedLorenzPoly`,
  `lorenzRepairedNetwork`.

## Formalization Notes
3. **Appendix F, `\eqref{hopfnetwork}` (`appendix4andhalf.tex` 255–275, `arXiv:2301.09987v1`)**:
   `r₁` is printed as `∅ →[k₁] X₁` (`k₁ = ξ - 3 T₁² - T₂² = -134 < 0` at `ξ = 10, T₁ = T₂ = 6`)
   instead of `X₁ →[3 T₁² + T₂² - ξ] ∅`, and `r₉` as `X₂ →[k₉] 2 X₂` (`k₉ = -134`) instead of
   `X₂ →[3 T₂² + T₁² - ξ] ∅` (`hopfPrintedNetwork_counterexample`,
   `hopfRepairedNetwork_properties`).
4. **Appendix F, `\eqref{rosslernetwork}` (`appendix4andhalf.tex` 277–294, `arXiv:2301.09987v1`)**:
   `r₂` is printed as self-loop `X₁ + X₃ + Y₁ →[1] X₁ + X₃ + Y₁` instead of `→ X₃ + Y₁`, `r₃` has
   rate `T₁ + T₃` instead of `T₂ + T₃`, and `r₇`–`r₁₁` invert the signs of `(x₃ - T₃)(x₁ - T₁ - c)`
   (`rosslerPrintedNetwork_counterexample`, `rosslerRepairedNetwork_properties`).
5. **Appendix F, `\eqref{lorenznetwork}` (`appendix4andhalf.tex` 296–313, `arXiv:2301.09987v1`)**:
   `X₂ →[1] ∅` is omitted, `k₆` is printed as `ρ T₁ + T₁ T₃` instead of `T₁(ρ + T₃) - T₂`
   (`T(ρ + T₃ - 1)` when `T₁ = T₂ = T`), and `r₉` has source `X₁ + X₃ + Y₃` instead of
   `X₂ + X₃ + Y₃` (`lorenzPrintedNetwork_counterexample`, `lorenzRepairedNetwork_properties`).
-/

public section
open Filter Finset MvPolynomial ODE Set
open scoped Topology
namespace Papers.arxiv_2301_09987

private lemma isLeeReactionNetwork_of_cols {n c r : ℕ} (cols : Fin c → Fin n → ℕ)
    (src tgt : Fin r → Fin c) (k : Fin r → ℝ) (h : (∀ u v, (∀ i, cols u i = cols v i) → u = v) ∧
      (∀ i, ∃ u, cols u i ≠ 0) ∧ (∀ j, src j ≠ tgt j) ∧ (∀ u, ∃ j, src j = u ∨ tgt j = u)) :
    IsLeeReactionNetwork ⟨Matrix.of fun i u ↦ cols u i, src, tgt, k⟩ := by
  rw [isLeeReactionNetwork_def, MassActionNetwork.hasDistinctComplexes_iff_forall]; exact h
private lemma drift_of_cols {n c r : ℕ} (cols : Fin c → Fin n → ℕ) (src tgt : Fin r → Fin c)
    (k : Fin r → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (⟨Matrix.of fun a u ↦ cols u a, src, tgt, k⟩ :
        MassActionNetwork (Fin n) (Fin c) (Fin r) ℝ).massActionDrift x i =
      ∑ j : Fin r, ((cols (tgt j) i : ℝ) - (cols (src j) i : ℝ)) *
        (k j * ∏ a : Fin n, x a ^ cols (src j) a) := by
  simp [MassActionNetwork.massActionDrift_apply, MassActionNetwork.massActionFlux_def,
    MassActionNetwork.complexMonomial_def, MassActionNetwork.stoichiometricMatrixRing_apply]
private lemma coeff_X_mul_eq_zero {σ : Type*} (s : σ) (q : MvPolynomial σ ℝ) {α : σ →₀ ℕ}
    (h : α s = 0) : (X s * q).coeff α = 0 := by
  classical simp [coeff_X_mul', Finsupp.mem_support_iff, h]
private lemma X_mul_X_eq_monomial {σ : Type*} (i j : σ) :
    (X i * X j : MvPolynomial σ ℝ) = monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
  rw [X, X, monomial_mul_monomial, mul_one]
private lemma hasNoCrossNegIn_sq_X {σ : Type*} (s j : σ) :
    HasNoCrossNegIn s ((X j : MvPolynomial σ ℝ) ^ 2) := by
  rw [hasNoCrossNegIn_def]; intro α _; classical rw [X_pow_eq_monomial, coeff_monomial]
  split_ifs <;> norm_num
private lemma hasNoCrossNegIn_X_mul_X {σ : Type*} (s i j : σ) :
    HasNoCrossNegIn s (X i * X j : MvPolynomial σ ℝ) := by
  rw [hasNoCrossNegIn_def]; intro α _; classical rw [X_mul_X_eq_monomial, coeff_monomial]
  split_ifs <;> norm_num
private lemma crossNeg_of_monomial {σ : Type*} (P : PolyVectorField σ ℝ) (s : σ)
    (K : MvPolynomial σ ℝ) (d : σ →₀ ℕ) (c : ℝ) (hP : P s = K - monomial d c)
    (hK : HasNoCrossNegIn s K) (hc : 0 ≤ c) (hd : d s = 0) (hKd : K.coeff d = 0) :
    crossNegativePart P s = monomial d c := by
  classical exact (crossNegativePart_eq_of_decomp P s K (monomial d c) hP hK
    (fun α ↦ by rw [coeff_monomial]; split_ifs; exacts [hc, le_rfl])
    (fun α hα ↦ by rw [coeff_monomial, ite_eq_right_iff]; rintro rfl; exact absurd hd hα)
    fun α _ ↦ if h : d = α then Or.inl (h ▸ hKd)
      else Or.inr (by rw [coeff_monomial, ite_eq_right h])).1
private lemma crossNeg_of_two_monomials {σ : Type*} (P : PolyVectorField σ ℝ) (s : σ)
    (K : MvPolynomial σ ℝ) (d₁ d₂ : σ →₀ ℕ) (c₁ c₂ : ℝ)
    (hP : P s = K - (monomial d₁ c₁ + monomial d₂ c₂)) (hK : HasNoCrossNegIn s K)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hd₁ : d₁ s = 0) (hd₂ : d₂ s = 0)
    (hK₁ : K.coeff d₁ = 0) (hK₂ : K.coeff d₂ = 0) :
    crossNegativePart P s = monomial d₁ c₁ + monomial d₂ c₂ := by
  classical exact (crossNegativePart_eq_of_decomp P s K (monomial d₁ c₁ + monomial d₂ c₂) hP hK
    (fun α ↦ by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial]
                split_ifs <;> linarith)
    (fun α hα ↦ by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      coeff_monomial, ite_eq_right (by rintro rfl; exact hα hd₁),
      ite_eq_right (by rintro rfl; exact hα hd₂), add_zero])
    fun α _ ↦ if h1 : d₁ = α then Or.inl (h1 ▸ hK₁) else if h2 : d₂ = α then Or.inl (h2 ▸ hK₂)
      else Or.inr (by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
        coeff_monomial, ite_eq_right h1, ite_eq_right h2, add_zero])).1
/-! ## 1. Step (B2): Affine Transformations and Positivity Push -/
section AffineTransformation
/-- Coordinate translation `f(x - T_x)` mapping an ODE system under `x ← x - T_x` (`(B2)`). -/
def translateField {σ : Type*} (T_x : σ → ℝ) (f : (σ → ℝ) → (σ → ℝ)) (x : σ → ℝ) : σ → ℝ :=
  f (fun i ↦ x i - T_x i)
@[simp] theorem translateField_apply {σ : Type*} (T_x : σ → ℝ) (f : (σ → ℝ) → (σ → ℝ))
    (x : σ → ℝ) (i : σ) : translateField T_x f x i = f (fun j ↦ x j - T_x j) i := by rfl
/-- General invertible affine conjugacy `A⁻¹(f(A x - T_x))` under `x ← A x - T_x` (`(B2)`). -/
def affineConjugateField {σ : Type*} (A : (σ → ℝ) ≃L[ℝ] (σ → ℝ)) (T_x : σ → ℝ)
    (f : (σ → ℝ) → (σ → ℝ)) (x : σ → ℝ) : σ → ℝ := A.symm (f (A x - T_x))
@[simp] theorem affineConjugateField_apply {σ : Type*} (A : (σ → ℝ) ≃L[ℝ] (σ → ℝ)) (T_x : σ → ℝ)
    (f : (σ → ℝ) → (σ → ℝ)) (x : σ → ℝ) :
    affineConjugateField A T_x f x = A.symm (f (A x - T_x)) := by rfl
/-- Coordinatewise trajectory conjugacy: `u` solves `f` iff `u + T_x` solves `translateField`. -/
theorem hasDerivAt_translateField_iff {σ : Type*} (T_x : σ → ℝ) (f : (σ → ℝ) → (σ → ℝ))
    (u : ℝ → σ → ℝ) (t : ℝ) : (∀ i : σ, HasDerivAt (fun τ ↦ u τ i) (f (u t) i) t) ↔
      (∀ i : σ, HasDerivAt (fun τ ↦ u τ i + T_x i)
        (translateField T_x f (fun j ↦ u t j + T_x j) i) t) := by
  rw [show translateField T_x f (fun j ↦ u t j + T_x j) = f (u t) by ext i; simp]
  exact forall_congr' fun i ↦ (hasDerivAt_add_const_iff (T_x i)).symm
/-- Vector ODE trajectory conjugacy for `translateField` on finite coordinate spaces. -/
theorem hasDerivAt_vec_translateField_iff {σ : Type*} [Finite σ] (T_x : σ → ℝ)
    (f : (σ → ℝ) → (σ → ℝ)) (u : ℝ → σ → ℝ) (t : ℝ) : HasDerivAt u (f (u t)) t ↔
      HasDerivAt (fun τ ↦ u τ + T_x) (translateField T_x f (u t + T_x)) t := by
  have := Fintype.ofFinite σ; rw [show translateField T_x f (u t + T_x) = f (u t) by ext i; simp]
  exact (hasDerivAt_add_const_iff T_x).symm
/-- Vector ODE trajectory conjugacy for `affineConjugateField` under `x ← A x - T_x`. -/
theorem hasDerivAt_affineConjugateField_iff {σ : Type*} [Finite σ]
    (A : (σ → ℝ) ≃L[ℝ] (σ → ℝ)) (T_x : σ → ℝ) (f : (σ → ℝ) → (σ → ℝ)) (u : ℝ → σ → ℝ) (t : ℝ) :
    HasDerivAt u (f (u t)) t ↔ HasDerivAt (fun τ ↦ A.symm (u τ + T_x))
      (affineConjugateField A T_x f (A.symm (u t + T_x))) t := by
  have := Fintype.ofFinite σ
  rw [show affineConjugateField A T_x f (A.symm (u t + T_x)) = A.symm (f (u t)) by simp]
  refine ⟨fun hu ↦ A.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_add_const_iff T_x).2 hu), fun hy ↦ (hasDerivAt_add_const_iff T_x).1 ?_⟩
  simpa [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hy
/-- Positivity push: if `|u i| < T_x i` in every coordinate, then `u + T_x` lies in `ℝ_{>0}^σ`. -/
theorem positivity_push_of_abs_lt {σ : Type*} {T_x u : σ → ℝ} (h : ∀ i, |u i| < T_x i) :
    ∀ i, 0 < u i + T_x i := fun i ↦ by linarith [(abs_lt.mp (h i)).1]
end AffineTransformation
/-! ## 2. Supercritical Hopf Bifurcation System and Erratum #3 -/
section HopfBifurcation
/-- Supercritical Hopf bifurcation vector field `\eqref{hopfbifuraction}`. -/
def hopfDrift (ξ ζ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![ξ * x 0 - ζ * x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2), ζ * x 0 + ξ * x 1 - x 1 * (x 0 ^ 2 + x 1 ^ 2)]
/-- Polar-to-Cartesian lift (`\eqref{polarform}` to `\eqref{hopfbifuraction}`). -/
theorem hopfPolarLift_hasDerivAt (ξ ζ : ℝ) {r θ : ℝ → ℝ} {t : ℝ}
    (hr : HasDerivAt r (ξ * r t - r t ^ 3) t) (hθ : HasDerivAt θ ζ t) :
    HasDerivAt (fun τ ↦ ![r τ * Real.cos (θ τ), r τ * Real.sin (θ τ)])
      (hopfDrift ξ ζ ![r t * Real.cos (θ t), r t * Real.sin (θ t)]) t := by
  have hc : HasDerivAt (fun τ ↦ Real.cos (θ τ)) (-Real.sin (θ t) * ζ) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hs : HasDerivAt (fun τ ↦ Real.sin (θ τ)) (Real.cos (θ t) * ζ) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ
  have hsq : (r t * Real.cos (θ t)) ^ 2 + (r t * Real.sin (θ t)) ^ 2 = r t ^ 2 := by
    linear_combination r t ^ 2 * Real.cos_sq_add_sin_sq (θ t)
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp [hopfDrift] <;> rw [hsq]
  · convert hr.mul hc using 1; ring
  · convert hr.mul hs using 1; ring
/-- Radial Lyapunov identity `(x₀² + x₁²)' = 2 (x₀² + x₁²) (ξ - (x₀² + x₁²))` along `hopfDrift`. -/
theorem hopf_radial_lyapunov_hasDerivAt (ξ ζ : ℝ) {x : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (hopfDrift ξ ζ (x t)) t) : HasDerivAt (fun τ ↦ x τ 0 ^ 2 + x τ 1 ^ 2)
      (2 * (x t 0 ^ 2 + x t 1 ^ 2) * (ξ - (x t 0 ^ 2 + x t 1 ^ 2))) t := by
  convert (((hasDerivAt_pi.mp hx) 0).pow 2).add (((hasDerivAt_pi.mp hx) 1).pow 2) using 1
  simp [hopfDrift]; ring
/-- Subcritical/critical regime (`ξ ≤ 0`): strictly negative radial derivative off `0`, unique
equilibrium at `0`, and radial decay along solutions on `[t₀, t₁]`. -/
theorem hopf_subcritical_dichotomy {ξ : ℝ} (ζ : ℝ) (hξ : ξ ≤ 0) :
    (∀ x : Fin 2 → ℝ, x ≠ 0 → 2 * (x 0 ^ 2 + x 1 ^ 2) * (ξ - (x 0 ^ 2 + x 1 ^ 2)) < 0) ∧
    (∀ x : Fin 2 → ℝ, hopfDrift ξ ζ x = 0 ↔ x = 0) ∧
    (∀ {t₀ t₁ : ℝ} {x : ℝ → Fin 2 → ℝ},
      (∀ t ∈ Icc t₀ t₁, HasDerivAt x (hopfDrift ξ ζ (x t)) t) →
      AntitoneOn (fun τ ↦ x τ 0 ^ 2 + x τ 1 ^ 2) (Icc t₀ t₁)) := by
  have hpos_of_ne : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x 0 ^ 2 + x 1 ^ 2 := fun x hx ↦ by
    by_contra hle; have hz : x 0 ^ 2 + x 1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have h0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have h1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    exact hx (by ext i; fin_cases i <;> assumption)
  refine ⟨fun x hx ↦ by have := hpos_of_ne x hx; nlinarith, fun x ↦ ⟨fun h ↦ ?_, fun h ↦ by
      subst h; ext i; fin_cases i <;> simp [hopfDrift]⟩, fun {t₀ t₁ x} hx ↦ ?_⟩
  · by_contra hx0; have hp := hpos_of_ne x hx0
    have hd0 : hopfDrift ξ ζ x 0 = 0 := congrFun h 0
    have hd1 : hopfDrift ξ ζ x 1 = 0 := congrFun h 1
    simp only [hopfDrift, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hd0 hd1
    nlinarith [show (x 0 ^ 2 + x 1 ^ 2) * (ξ - (x 0 ^ 2 + x 1 ^ 2)) = 0 by
      linear_combination x 0 * hd0 + x 1 * hd1]
  · refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
      (fun t ht ↦ (hopf_radial_lyapunov_hasDerivAt ξ ζ (hx t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hopf_radial_lyapunov_hasDerivAt ξ ζ
        (hx t (interior_subset ht))).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hopf_radial_lyapunov_hasDerivAt ξ ζ (hx t (interior_subset ht))).deriv]
    nlinarith [sq_nonneg (x t 0), sq_nonneg (x t 1)]
/-- Explicit circular limit cycle `![√ξ cos(ζ t), √ξ sin(ζ t)]` for `ξ > 0`. -/
noncomputable def hopfLimitCycle (ξ ζ t : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt ξ * Real.cos (ζ * t), Real.sqrt ξ * Real.sin (ζ * t)]
/-- Supercritical regime (`ξ > 0`, `ζ ≠ 0`): `hopfLimitCycle ξ ζ` solves `hopfDrift ξ ζ`
everywhere with constant radius `√ξ` and fundamental (minimal positive) period `2π / |ζ|`. -/
theorem hopfLimitCycle_properties {ξ ζ : ℝ} (hξ : 0 < ξ) (hζ : ζ ≠ 0) :
    (∀ t : ℝ, HasDerivAt (hopfLimitCycle ξ ζ) (hopfDrift ξ ζ (hopfLimitCycle ξ ζ t)) t) ∧
    (∀ t : ℝ, hopfLimitCycle ξ ζ t 0 ^ 2 + hopfLimitCycle ξ ζ t 1 ^ 2 = ξ) ∧
    Function.Periodic (hopfLimitCycle ξ ζ) (2 * Real.pi / |ζ|) ∧
    (∀ p : ℝ, 0 < p → hopfLimitCycle ξ ζ p = hopfLimitCycle ξ ζ 0 → 2 * Real.pi / |ζ| ≤ p) := by
  have hsq : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ.le
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun p hp hper ↦ ?_⟩
  · have hr : HasDerivAt (fun _ : ℝ ↦ Real.sqrt ξ) (ξ * Real.sqrt ξ - Real.sqrt ξ ^ 3) t := by
      rw [show ξ * Real.sqrt ξ - Real.sqrt ξ ^ 3 = 0 by linear_combination Real.sqrt ξ * hsq.symm]
      exact hasDerivAt_const t (Real.sqrt ξ)
    exact hopfPolarLift_hasDerivAt ξ ζ hr (by simpa using (hasDerivAt_id t).const_mul ζ)
  · simp only [hopfLimitCycle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination Real.sqrt ξ ^ 2 * Real.cos_sq_add_sin_sq (ζ * t) + hsq
  · let m : ℤ := if 0 < ζ then 1 else -1
    have hshift : ζ * (t + 2 * Real.pi / |ζ|) = ζ * t + (m : ℝ) * (2 * Real.pi) := by
      dsimp only [m]; split_ifs with hpos
      · rw [abs_of_pos hpos]; push_cast; field_simp [hpos.ne']
      · have hneg : ζ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hζ
        rw [abs_of_neg hneg]; push_cast; field_simp [hneg.ne']
    ext i; fin_cases i <;> dsimp [hopfLimitCycle] <;> rw [hshift] <;>
      first | rw [Real.cos_add_int_mul_two_pi] | rw [Real.sin_add_int_mul_two_pi]
  · have h0 := congrFun hper 0
    simp only [hopfLimitCycle, Matrix.cons_val_zero, mul_zero, Real.cos_zero, mul_one] at h0
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (ζ * p)).1
      (mul_left_cancel₀ (Real.sqrt_pos.mpr hξ).ne' (by simpa only [mul_one] using h0))
    have hne : n ≠ 0 := by rintro rfl; exact (mul_ne_zero hζ hp.ne') (by simpa using hn.symm)
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hge : (1 : ℝ) ≤ n := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; exact hge
    have habs : 2 * Real.pi ≤ |ζ| * p := by
      have h1 : 2 * Real.pi ≤ |(n : ℝ)| * (2 * Real.pi) := by nlinarith [Real.two_pi_pos]
      rwa [← abs_of_pos Real.two_pi_pos, ← abs_mul, hn, abs_of_pos Real.two_pi_pos,
        abs_mul, abs_of_pos hp] at h1
    exact (div_le_iff₀ (abs_pos.mpr hζ)).2 (by linarith)
/-- Expanded polynomial vector field for the translated Hopf system `\eqref{f1}`–`\eqref{f2}`. -/
noncomputable def shiftedHopfPoly (ξ ζ T₁ T₂ : ℝ) : PolyVectorField (Fin 2) ℝ :=
  ![C (ξ - 3 * T₁ ^ 2 - T₂ ^ 2) * X 0 + C (3 * T₁) * X 0 ^ 2 + C (-ζ - 2 * T₁ * T₂) * X 1 -
      X 0 * X 1 ^ 2 + C (2 * T₂) * X 0 * X 1 + C T₁ * X 1 ^ 2 - X 0 ^ 3 +
      C (-ξ * T₁ + ζ * T₂ + T₁ ^ 3 + T₁ * T₂ ^ 2),
    C (ξ - 3 * T₂ ^ 2 - T₁ ^ 2) * X 1 + C (3 * T₂) * X 1 ^ 2 + C (ζ - 2 * T₂ * T₁) * X 0 -
      X 1 * X 0 ^ 2 + C (2 * T₁) * X 0 * X 1 + C T₂ * X 0 ^ 2 - X 1 ^ 3 +
      C (-ξ * T₂ - ζ * T₁ + T₂ ^ 3 + T₂ * T₁ ^ 2)]
/-- `shiftedHopfPoly` evaluates to `translateField ![T₁, T₂] (hopfDrift ξ ζ)`. -/
theorem eval_shiftedHopfPoly (ξ ζ T₁ T₂ : ℝ) (x : Fin 2 → ℝ) :
    (fun i ↦ MvPolynomial.eval x (shiftedHopfPoly ξ ζ T₁ T₂ i)) =
      translateField ![T₁, T₂] (hopfDrift ξ ζ) x := by
  ext i; fin_cases i <;> simp [shiftedHopfPoly, translateField, hopfDrift] <;> ring
/-- Exact cross-negative decomposition of `shiftedHopfPoly ξ ζ T₁ T₂` under `|ζ| < 2 T₁ T₂`. -/
theorem crossNegativePart_shiftedHopfPoly {ξ ζ T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hζ : |ζ| < 2 * T₁ * T₂) (hk₈ : 0 ≤ -ξ * T₁ + ζ * T₂ + T₁ ^ 3 + T₁ * T₂ ^ 2)
    (hk₁₆ : 0 ≤ -ξ * T₂ - ζ * T₁ + T₂ ^ 3 + T₂ * T₁ ^ 2) :
    crossNegativePart (shiftedHopfPoly ξ ζ T₁ T₂) 0 = C (ζ + 2 * T₁ * T₂) * X 1 ∧
    crossNegativePart (shiftedHopfPoly ξ ζ T₁ T₂) 1 = C (2 * T₁ * T₂ - ζ) * X 0 := by
  obtain ⟨hz1, hz2⟩ := abs_lt.mp hζ
  let K (i j : Fin 2) (Tᵢ Tⱼ c : ℝ) : MvPolynomial (Fin 2) ℝ :=
    X i * (C (ξ - 3 * Tᵢ ^ 2 - Tⱼ ^ 2) + C (3 * Tᵢ) * X i - X j ^ 2 + C (2 * Tⱼ) * X j - X i ^ 2) +
      C Tᵢ * X j ^ 2 + C c
  have hK (i j : Fin 2) (hij : i ≠ j) (Tᵢ Tⱼ c : ℝ) (hTi : 0 ≤ Tᵢ) (hc : 0 ≤ c) :
      HasNoCrossNegIn i (K i j Tᵢ Tⱼ c) ∧ (K i j Tᵢ Tⱼ c).coeff (Finsupp.single j 1) = 0 := by
    refine ⟨hasNoCrossNegIn_add (hasNoCrossNegIn_add (hasNoCrossNegIn_X_self_mul i _)
      (hasNoCrossNegIn_C_mul hTi (hasNoCrossNegIn_sq_X i j))) (hasNoCrossNegIn_C i hc), ?_⟩
    dsimp only [K]; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_X_mul_eq_zero i _ (Finsupp.single_eq_of_ne hij), coeff_C_mul,
      coeff_single_X_pow, coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero) _]; norm_num
  obtain ⟨hK0, hK0c⟩ := hK 0 1 (by decide) T₁ T₂ _ hT₁ hk₈
  obtain ⟨hK1, hK1c⟩ := hK 1 0 (by decide) T₂ T₁ _ hT₂ hk₁₆
  refine ⟨?_, ?_⟩
  · rw [C_mul_X_eq_monomial]; refine crossNeg_of_monomial _ 0 _ _ _ ?_ hK0 (by linarith) (by simp)
      hK0c
    rw [← C_mul_X_eq_monomial]; simp [shiftedHopfPoly, K, map_add, map_sub, map_mul, map_pow]; ring
  · rw [C_mul_X_eq_monomial]; refine crossNeg_of_monomial _ 1 _ _ _ ?_ hK1 (by linarith) (by simp)
      hK1c
    rw [← C_mul_X_eq_monomial]; simp [shiftedHopfPoly, K, map_add, map_sub, map_mul, map_pow]; ring
private def hopfComplexCol : Fin 18 → Fin 4 → ℕ :=
  ![![0,0,0,0], ![1,0,0,0], ![2,0,0,0], ![3,0,0,0], ![0,1,0,0], ![0,2,0,0], ![0,3,0,0], ![1,1,0,0],
    ![2,1,0,0], ![1,2,0,0], ![1,1,1,0], ![0,1,1,0], ![1,1,0,1], ![1,0,0,1], ![0,0,1,0], ![1,0,1,0],
    ![0,0,0,1], ![0,1,0,1]]
/-- Verbatim 20-reaction Hopf network printed in `\eqref{hopfnetwork}`. -/
noncomputable def hopfPrintedNetwork (ξ ζ T₁ T₂ μ : ℝ) :
    MassActionNetwork (Fin 4) (Fin 18) (Fin 20) ℝ :=
  ⟨Matrix.of fun i u ↦ hopfComplexCol u i,
    ![0, 2, 10, 9, 7, 5, 3, 0, 4, 5, 12, 8, 7, 2, 6, 0, 0, 15, 0, 17],
    ![1, 3, 11, 5, 8, 9, 2, 1, 5, 6, 13, 2, 9, 8, 5, 4, 14, 1, 16, 4],
    ![ξ - 3 * T₁ ^ 2 - T₂ ^ 2, 3 * T₁, ζ + 2 * T₁ * T₂, 1, 2 * T₂, T₁, 1,
      -ξ * T₁ + ζ * T₂ + T₁ ^ 3 + T₁ * T₂ ^ 2, ξ - 3 * T₂ ^ 2 - T₁ ^ 2, 3 * T₂, -ζ + 2 * T₂ * T₁,
      1, 2 * T₁, T₂, 1, -ξ * T₂ - ζ * T₁ + T₂ ^ 3 + T₂ * T₁ ^ 2, μ⁻¹, μ⁻¹, μ⁻¹, μ⁻¹]⟩
/-- Repaired 20-reaction Hopf network (`r₁ : X₁ →[3 T₁² + T₂² - ξ] ∅`,
`r₉ : X₂ →[3 T₂² + T₁² - ξ] ∅`). -/
noncomputable def hopfRepairedNetwork (ξ ζ T₁ T₂ μ : ℝ) :
    MassActionNetwork (Fin 4) (Fin 18) (Fin 20) ℝ :=
  ⟨Matrix.of fun i u ↦ hopfComplexCol u i,
    ![1, 2, 10, 9, 7, 5, 3, 0, 4, 5, 12, 8, 7, 2, 6, 0, 0, 15, 0, 17],
    ![0, 3, 11, 5, 8, 9, 2, 1, 0, 6, 13, 2, 9, 8, 5, 4, 14, 1, 16, 4],
    ![3 * T₁ ^ 2 + T₂ ^ 2 - ξ, 3 * T₁, ζ + 2 * T₁ * T₂, 1, 2 * T₂, T₁, 1,
      -ξ * T₁ + ζ * T₂ + T₁ ^ 3 + T₁ * T₂ ^ 2, 3 * T₂ ^ 2 + T₁ ^ 2 - ξ, 3 * T₂, -ζ + 2 * T₂ * T₁,
      1, 2 * T₁, T₂, 1, -ξ * T₂ - ζ * T₁ + T₂ ^ 3 + T₂ * T₁ ^ 2, μ⁻¹, μ⁻¹, μ⁻¹, μ⁻¹]⟩
/-- Species evaluation embedding `(X₁, X₂, Y₁, Y₂) : Fin 4 → ℝ` into `Fin 2 ⊕ univ`. -/
def hopfQsstEval (x : Fin 4 → ℝ) : Fin 2 ⊕ (univ : Finset (Fin 2)) → ℝ :=
  Sum.elim ![x 0, x 1] (fun s ↦ ![x 2, x 3] s.1)
/-- Erratum #3 counterexample at `(ξ, ζ, T₁, T₂, μ) = (10, 1, 6, 6, 10⁻⁶)`: `hopfPrintedNetwork`
fails `HasPosRates` (`k₁ = k₉ = -134 < 0`) and disagrees with `qsstPolyField` at `![2, 1, 1, 1]`. -/
theorem hopfPrintedNetwork_counterexample :
    ¬ (hopfPrintedNetwork 10 1 6 6 (10⁻¹ ^ 6)).HasPosRates ∧
    (hopfPrintedNetwork 10 1 6 6 (10⁻¹ ^ 6)).massActionDrift ![2, 1, 1, 1] 0 ≠
      MvPolynomial.eval (hopfQsstEval ![2, 1, 1, 1])
        (qsstPolyField (shiftedHopfPoly 10 1 6 6) univ (10⁻¹ ^ 6) 1 1 (Sum.inl 0)) := by
  have hcross := crossNegativePart_shiftedHopfPoly (ξ := 10) (ζ := 1) (T₁ := 6) (T₂ := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun hpos ↦ by have h0 := hpos 0; norm_num [hopfPrintedNetwork] at h0, ?_⟩
  have hmem : (0 : Fin 2) ∈ (univ : Finset (Fin 2)) := mem_univ 0
  dsimp only [hopfQsstEval, hopfPrintedNetwork]
  rw [drift_of_cols, eval_qsstPolyField_inl_of_mem _ _ _ _ _ _ _ hmem, kineticPart_def, map_add,
    hcross.1, congrFun (eval_shiftedHopfPoly 10 1 6 6 ![![2, 1, 1, 1] 0, ![2, 1, 1, 1] 1]) 0]
  simp [hopfComplexCol, Fin.sum_univ_succ, Fin.prod_univ_four, translateField, hopfDrift]; norm_num
/-- `hopfRepairedNetwork` satisfies `IsLeeReactionNetwork`, `HasPosRates`, and exact RRE
agreement with `\eqref{f3}`–`\eqref{f5}` (`qsstPolyField (shiftedHopfPoly ξ ζ T₁ T₂)`). -/
theorem hopfRepairedNetwork_properties {ξ ζ T₁ T₂ μ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hζ : |ζ| < 2 * T₁ * T₂) (hk₁ : 0 < 3 * T₁ ^ 2 + T₂ ^ 2 - ξ) (hk₉ : 0 < 3 * T₂ ^ 2 + T₁ ^ 2 - ξ)
    (hk₈ : 0 < -ξ * T₁ + ζ * T₂ + T₁ ^ 3 + T₁ * T₂ ^ 2)
    (hk₁₆ : 0 < -ξ * T₂ - ζ * T₁ + T₂ ^ 3 + T₂ * T₁ ^ 2) (hμ : 0 < μ) :
    IsLeeReactionNetwork (hopfRepairedNetwork ξ ζ T₁ T₂ μ) ∧
    (hopfRepairedNetwork ξ ζ T₁ T₂ μ).HasPosRates ∧
    (∀ x : Fin 4 → ℝ,
      (∀ i : Fin 2, (hopfRepairedNetwork ξ ζ T₁ T₂ μ).massActionDrift x (Fin.castAdd 2 i) =
        MvPolynomial.eval (hopfQsstEval x)
          (qsstPolyField (shiftedHopfPoly ξ ζ T₁ T₂) univ μ 1 1 (Sum.inl i))) ∧
      (∀ i : Fin 2, (hopfRepairedNetwork ξ ζ T₁ T₂ μ).massActionDrift x (Fin.natAdd 2 i) =
        MvPolynomial.eval (hopfQsstEval x)
          (qsstPolyField (shiftedHopfPoly ξ ζ T₁ T₂) univ μ 1 1 (Sum.inr ⟨i, mem_univ i⟩)))) := by
  have hcross := crossNegativePart_shiftedHopfPoly hT₁.le hT₂.le hζ hk₈.le hk₁₆.le
  obtain ⟨hz1, hz2⟩ := abs_lt.mp hζ
  refine ⟨isLeeReactionNetwork_of_cols _ _ _ _ (by decide), fun j ↦ ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · fin_cases j <;> dsimp [hopfRepairedNetwork] <;> linarith [inv_pos.mpr hμ, zero_lt_one' ℝ]
  · intro i; have hP := congrFun (eval_shiftedHopfPoly ξ ζ T₁ T₂ ![x 0, x 1])
    have hm (k : Fin 2) : k ∈ (univ : Finset (Fin 2)) := mem_univ k
    dsimp only [hopfQsstEval, hopfRepairedNetwork]; rw [drift_of_cols]; fin_cases i <;> dsimp <;>
      first | rw [eval_qsstPolyField_inl_of_mem _ _ _ _ _ _ _ (hm 0), kineticPart_def, map_add,
                hcross.1, hP 0]
            | rw [eval_qsstPolyField_inl_of_mem _ _ _ _ _ _ _ (hm 1), kineticPart_def, map_add,
                hcross.2, hP 1]
    all_goals simp [hopfComplexCol, Fin.sum_univ_succ, Fin.prod_univ_four, translateField,
      hopfDrift]; ring
  · intro i; dsimp only [hopfQsstEval, hopfRepairedNetwork]; rw [drift_of_cols,
      eval_qsstPolyField_inr]
    fin_cases i <;> simp [hopfComplexCol, Fin.sum_univ_succ, Fin.prod_univ_four] <;> ring
/-- Verification across the standing Hopf box `ξ, ζ ∈ [-10, 10]`, `T₁ = T₂ = 6`, `μ > 0`. -/
theorem hopfRepairedNetwork_standingBox {ξ ζ μ : ℝ}
    (hξ : ξ ∈ Icc (-10 : ℝ) 10) (hζ : ζ ∈ Icc (-10 : ℝ) 10) (hμ : 0 < μ) :
    IsLeeReactionNetwork (hopfRepairedNetwork ξ ζ 6 6 μ) ∧
      (hopfRepairedNetwork ξ ζ 6 6 μ).HasPosRates := by
  obtain ⟨hξl, hξu⟩ := hξ; obtain ⟨hζl, hζu⟩ := hζ
  have h := hopfRepairedNetwork_properties (ξ := ξ) (ζ := ζ) (T₁ := 6) (T₂ := 6) (μ := μ)
    (by norm_num) (by norm_num) (abs_lt.mpr ⟨by linarith, by linarith⟩) (by linarith)
    (by linarith) (by linarith) (by linarith) hμ
  exact ⟨h.1, h.2.1⟩
end HopfBifurcation

/-! ## 3. Shifted Pendulum, Hamiltonian Conservation, and Taylor Polynomialization -/
section ShiftedPendulum
/-- Shifted pendulum vector field `\eqref{pendulum}` (`ẋ₁ = x₂ - T₂`, `ẋ₂ = cos(x₁ - T₁)`). -/
noncomputable def shiftedPendulumDrift (T₁ T₂ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1 - T₂, Real.cos (x 0 - T₁)]
/-- `shiftedPendulumDrift T₁ T₂` is the `translateField ![T₁, T₂]` shift of the pendulum. -/
theorem shiftedPendulumDrift_eq_translateField (T₁ T₂ : ℝ) :
    shiftedPendulumDrift T₁ T₂ = translateField ![T₁, T₂] (fun u ↦ ![u 1, Real.cos (u 0)]) := by
  ext x i; fin_cases i <;> simp [shiftedPendulumDrift, translateField]
/-- Hamiltonian `H(x₁, x₂) = (1 / 2)(x₂ - T₂)² - sin(x₁ - T₁)` of the shifted pendulum. -/
noncomputable def pendulumHamiltonian (T₁ T₂ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * (x 1 - T₂) ^ 2 - Real.sin (x 0 - T₁)
/-- `pendulumHamiltonian T₁ T₂` has zero derivative along any solution of `shiftedPendulumDrift`. -/
theorem hasDerivAt_pendulumHamiltonian_eq_zero (T₁ T₂ : ℝ) {x : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (shiftedPendulumDrift T₁ T₂ (x t)) t) :
    HasDerivAt (fun τ ↦ pendulumHamiltonian T₁ T₂ (x τ)) 0 t := by
  have hx0 : HasDerivAt (fun τ ↦ x τ 0) (x t 1 - T₂) t := by
    simpa [shiftedPendulumDrift] using (hasDerivAt_pi.mp hx) 0
  have hx1 : HasDerivAt (fun τ ↦ x τ 1) (Real.cos (x t 0 - T₁)) t := by
    simpa [shiftedPendulumDrift] using (hasDerivAt_pi.mp hx) 1
  convert (((hx1.sub_const T₂).pow 2).const_mul (1 / 2 : ℝ)).sub
    ((Real.hasDerivAt_sin (x t 0 - T₁)).comp t (hx0.sub_const T₁)) using 1
  · ext τ; simp [pendulumHamiltonian]
  · ring
/-- `pendulumHamiltonian T₁ T₂` is constant along any solution on `[a, b]`. -/
theorem pendulumHamiltonian_const_on_Icc (T₁ T₂ : ℝ) {a b : ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (shiftedPendulumDrift T₁ T₂ (x t)) t) :
    ∀ t ∈ Icc a b, pendulumHamiltonian T₁ T₂ (x t) = pendulumHamiltonian T₁ T₂ (x a) := by
  intro t ht; set g := fun τ ↦ pendulumHamiltonian T₁ T₂ (x τ)
  have hg : ∀ τ ∈ Icc a b, HasDerivAt g 0 τ := fun τ hτ ↦
    hasDerivAt_pendulumHamiltonian_eq_zero T₁ T₂ (hx τ hτ)
  have hc : ContinuousOn g (Icc a b) := fun τ hτ ↦ (hg τ hτ).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ g (interior (Icc a b)) := fun τ hτ ↦
    (hg τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
  exact le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Icc a b) hc hd (fun τ hτ ↦
      ((hg τ (interior_subset hτ)).deriv).le) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)
    (monotoneOn_of_deriv_nonneg (convex_Icc a b) hc hd (fun τ hτ ↦
      ((hg τ (interior_subset hτ)).deriv).ge) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)
/-- `2m`-term Taylor polynomial approximation of `shiftedPendulumDrift T₁ T₂`. -/
noncomputable def shiftedPendulumTaylorPoly (T₁ T₂ : ℝ) (m : ℕ) : PolyVectorField (Fin 2) ℝ :=
  ![X 1 - C T₂,
    ∑ k ∈ Finset.range m, C ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) * (X 0 - C T₁) ^ (2 * k)]
private lemma iteratedDeriv_cos_even_odd (k : ℕ) :
    (iteratedDeriv (2 * k) Real.cos = fun x ↦ (-1 : ℝ) ^ k * Real.cos x) ∧
    (iteratedDeriv (2 * k + 1) Real.cos = fun x ↦ (-1 : ℝ) ^ k * (-Real.sin x)) := by
  induction k with
  | zero => refine ⟨by simp, ?_⟩; rw [iteratedDeriv_succ]; ext x; simp
  | succ k hk =>
    have heven : iteratedDeriv (2 * (k + 1)) Real.cos =
        fun x ↦ (-1 : ℝ) ^ (k + 1) * Real.cos x := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, iteratedDeriv_succ, hk.2]; ext x
      have hd : HasDerivAt (fun y ↦ (-1 : ℝ) ^ k * -Real.sin y) ((-1 : ℝ) ^ k * -Real.cos x) x :=
        ((Real.hasDerivAt_sin x).neg).const_mul ((-1 : ℝ) ^ k)
      rw [hd.deriv, pow_succ]; ring
    refine ⟨heven, ?_⟩; rw [iteratedDeriv_succ, heven]; ext x
    exact ((Real.hasDerivAt_cos x).const_mul ((-1 : ℝ) ^ (k + 1))).deriv
private lemma taylorWithinEval_cos_zero (m : ℕ) (u : ℝ) :
    taylorWithinEval Real.cos (2 * m) univ 0 u =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) * u ^ (2 * k) := by
  rw [taylor_within_apply]; simp_rw [iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
  induction m with
  | zero => simp
  | succ m hm =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, hm, Finset.sum_range_succ (n := m + 1),
      (iteratedDeriv_cos_even_odd m).2, show (2 * m + 2) = 2 * (m + 1) by ring,
      (iteratedDeriv_cos_even_odd (m + 1)).1]
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, mul_zero, add_zero, mul_one]; ring
/-- Lagrange remainder error bound `|P_{2m}(x) - cos(x₁ - T₁)| ≤ |x₁ - T₁|^(2m) / (2m)!`. -/
theorem shiftedPendulumTaylorPoly_error_le (T₁ T₂ : ℝ) (m : ℕ) (x : Fin 2 → ℝ) :
    |MvPolynomial.eval x (shiftedPendulumTaylorPoly T₁ T₂ m 1) -
        shiftedPendulumDrift T₁ T₂ x 1| ≤ |x 0 - T₁| ^ (2 * m) / ((2 * m).factorial : ℝ) := by
  set u : ℝ := x 0 - T₁
  rw [show MvPolynomial.eval x (shiftedPendulumTaylorPoly T₁ T₂ m 1) =
    ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) * u ^ (2 * k) by
      simp [shiftedPendulumTaylorPoly, u, map_sum],
    show shiftedPendulumDrift T₁ T₂ x 1 = Real.cos u from rfl]
  cases m with
  | zero => simp [Real.abs_cos_le_one]
  | succ m =>
    by_cases hu0 : u = 0
    · simp [hu0, Finset.sum_range_succ']
    · have hu : taylorWithinEval Real.cos (2 * m) univ 0 u =
          taylorWithinEval Real.cos (2 * m + 1) univ 0 u := by
        rw [taylorWithinEval_succ, iteratedDerivWithin_univ, (iteratedDeriv_cos_even_odd m).2]; simp
      have hpoly : ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) * u ^ (2 * k) =
          taylorWithinEval Real.cos (2 * m + 1) (uIcc 0 u) 0 u := by
        rw [← taylorWithinEval_cos_zero m u, hu]; simp only [taylor_within_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDerivWithin_eq_iteratedDeriv
          (uniqueDiffOn_uIcc (Ne.symm hu0)) (Real.contDiff_cos.contDiffAt.of_le le_top)
          left_mem_uIcc, iteratedDerivWithin_univ]
      obtain ⟨c, _, hc⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := Real.cos)
        (x := u) (x₀ := 0) (n := 2 * m + 1) (Ne.symm hu0)
        (Real.contDiff_cos.of_le le_top).contDiffOn
      rw [hpoly, abs_sub_comm, hc, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
        (iteratedDeriv_cos_even_odd (m + 1)).1, sub_zero, abs_div, abs_mul, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_pow, Nat.abs_cast]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (pow_nonneg (abs_nonneg u) _) (Real.abs_cos_le_one c))
        (Nat.cast_pos.mpr (Nat.factorial_pos _)).le
/-- Pointwise convergence of `shiftedPendulumTaylorPoly T₁ T₂ m` to `shiftedPendulumDrift`. -/
theorem tendsto_shiftedPendulumTaylorPoly_eval (T₁ T₂ : ℝ) (x : Fin 2 → ℝ) :
    Tendsto (fun m ↦ MvPolynomial.eval x (shiftedPendulumTaylorPoly T₁ T₂ m 1))
      atTop (𝓝 (shiftedPendulumDrift T₁ T₂ x 1)) := by
  have hsum := (Real.hasSum_cos (x 0 - T₁)).summable.tendsto_atTop_zero.norm
  rw [norm_zero] at hsum
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ shiftedPendulumTaylorPoly_error_le T₁ T₂ m x) <|
      hsum.congr fun m ↦ by rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_pow, Nat.abs_cast]
end ShiftedPendulum

/-! ## 4. Rössler Attractor Network and Erratum #4 -/
section RosslerAttractor
/-- Rössler strange attractor ODE `\eqref{rosslerode}`. -/
def rosslerDrift (a b c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1 - x 2, x 0 + a * x 1, b + x 2 * (x 0 - c)]
/-- Shifted Rössler polynomial vector field under `x ← x - T`. -/
noncomputable def shiftedRosslerPoly (a b c T₁ T₂ T₃ : ℝ) : PolyVectorField (Fin 3) ℝ :=
  ![C (T₂ + T₃) - X 1 - X 2, X 0 + C a * X 1 - C (T₁ + a * T₂),
    C (b + T₃ * (T₁ + c)) + X 0 * X 2 - C (T₁ + c) * X 2 - C T₃ * X 0]
/-- `shiftedRosslerPoly` evaluates to `translateField ![T₁, T₂, T₃] (rosslerDrift a b c)`. -/
theorem eval_shiftedRosslerPoly (a b c T₁ T₂ T₃ : ℝ) (x : Fin 3 → ℝ) :
    (fun i ↦ MvPolynomial.eval x (shiftedRosslerPoly a b c T₁ T₂ T₃ i)) =
      translateField ![T₁, T₂, T₃] (rosslerDrift a b c) x := by
  ext i; fin_cases i <;> simp [shiftedRosslerPoly, translateField, rosslerDrift] <;> ring
/-- Exact cross-negative part of `shiftedRosslerPoly` for nonnegative parameters. -/
theorem crossNegativePart_shiftedRosslerPoly {a b c T₁ T₂ T₃ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hT₃ : 0 ≤ T₃) :
    crossNegativePart (shiftedRosslerPoly a b c T₁ T₂ T₃) 0 = X 1 + X 2 ∧
    crossNegativePart (shiftedRosslerPoly a b c T₁ T₂ T₃) 1 = C (T₁ + a * T₂) ∧
    crossNegativePart (shiftedRosslerPoly a b c T₁ T₂ T₃) 2 = C T₃ * X 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [X, X]; refine crossNeg_of_two_monomials _ 0 (C (T₂ + T₃)) (Finsupp.single 1 1)
      (Finsupp.single 2 1) 1 1 ?_ (hasNoCrossNegIn_C 0 (add_nonneg hT₂ hT₃)) zero_le_one
      zero_le_one (by simp) (by simp) (coeff_C_of_ne_zero (by simp) _)
      (coeff_C_of_ne_zero (by simp) _)
    rw [← X, ← X]; simp [shiftedRosslerPoly]; ring
  · change _ = monomial 0 (T₁ + a * T₂)
    refine crossNeg_of_monomial _ 1 (X 0 + X 1 * C a) 0 (T₁ + a * T₂)
      (by change _ = _ - C (T₁ + a * T₂); simp [shiftedRosslerPoly]; ring)
      (hasNoCrossNegIn_add (hasNoCrossNegIn_X 1 0) (hasNoCrossNegIn_X_self_mul 1 _))
      (add_nonneg hT₁ (mul_nonneg ha hT₂)) rfl ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_X_mul_eq_zero 1 _ (Finsupp.zero_apply), add_zero, X, coeff_monomial,
      ite_eq_right (by simp)]
  · rw [C_mul_X_eq_monomial]
    let K₂ : MvPolynomial (Fin 3) ℝ := C (b + T₃ * (T₁ + c)) + X 2 * X 0 - X 2 * C (T₁ + c)
    refine crossNeg_of_monomial _ 2 K₂ (Finsupp.single 0 1) T₃
      (by rw [← C_mul_X_eq_monomial]; simp [shiftedRosslerPoly, K₂, map_add, map_mul]; ring)
      (hasNoCrossNegIn_sub_X_self_mul (hasNoCrossNegIn_add
        (hasNoCrossNegIn_C 2 (by positivity)) (hasNoCrossNegIn_X_mul_X 2 2 0)) _) hT₃ (by simp) ?_
    dsimp only [K₂]; rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_C_of_ne_zero (by simp) _, coeff_X_mul_eq_zero 2 _ (by simp),
      coeff_X_mul_eq_zero 2 _ (by simp), add_zero, sub_zero]
private def rosslerPrintedComplexCol : Fin 17 → Fin 6 → ℕ :=
  ![![0,0,0,0,0,0], ![1,0,0,0,0,0], ![0,1,0,0,0,0], ![0,2,0,0,0,0], ![0,0,1,0,0,0], ![0,0,2,0,0,0],
    ![1,1,0,0,0,0], ![1,0,1,0,0,0], ![0,0,0,1,0,0], ![1,0,0,1,0,0], ![0,1,0,1,0,0], ![1,1,0,1,0,0],
    ![1,0,1,1,0,0], ![0,0,0,0,1,0], ![0,1,0,0,1,0], ![0,0,0,0,0,1], ![0,0,1,0,0,1]]
/-- Verbatim 17-reaction Rössler network printed in `\eqref{rosslernetwork}`. -/
noncomputable def rosslerPrintedNetwork (a b c T₁ T₂ T₃ μ : ℝ) :
    MassActionNetwork (Fin 6) (Fin 17) (Fin 17) ℝ :=
  ⟨Matrix.of fun i u ↦ rosslerPrintedComplexCol u i,
    ![11, 12, 0, 1, 2, 14, 0, 7, 4, 1, 16, 0, 9, 0, 14, 0, 16],
    ![10, 12, 1, 6, 3, 13, 4, 1, 5, 7, 15, 8, 1, 13, 2, 15, 4],
    ![1, 1, T₁ + T₃, 1, a, T₁ + a * T₂, b, 1, T₁ + c, T₃, T₃ * (T₁ + c),
      μ⁻¹, μ⁻¹, μ⁻¹, μ⁻¹, μ⁻¹, μ⁻¹]⟩
private def rosslerRepairedComplexCol : Fin 20 → Fin 6 → ℕ :=
  ![![0,0,0,0,0,0], ![1,0,0,0,0,0], ![0,1,0,0,0,0], ![0,2,0,0,0,0], ![0,0,1,0,0,0], ![1,1,0,0,0,0],
    ![1,0,1,0,0,0], ![1,0,2,0,0,0], ![0,0,0,1,0,0], ![1,0,0,1,0,0], ![0,1,0,1,0,0], ![0,0,1,1,0,0],
    ![1,1,0,1,0,0], ![1,0,1,1,0,0], ![0,0,0,0,1,0], ![0,1,0,0,1,0], ![0,0,0,0,0,1], ![0,0,1,0,0,1],
    ![1,0,0,0,0,1], ![1,0,1,0,0,1]]
/-- Repaired 16-reaction canonical QSST Rössler network for `a, b, c, T₁, T₂, T₃, μ > 0`. -/
noncomputable def rosslerRepairedNetwork (a b c T₁ T₂ T₃ μ : ℝ) :
    MassActionNetwork (Fin 6) (Fin 20) (Fin 16) ℝ :=
  ⟨Matrix.of fun i u ↦ rosslerRepairedComplexCol u i,
    ![12, 13, 0, 1, 2, 15, 0, 6, 4, 19, 0, 9, 0, 15, 0, 17],
    ![10, 11, 1, 5, 3, 14, 4, 7, 0, 18, 8, 1, 14, 2, 16, 4],
    ![1, 1, T₂ + T₃, 1, a, T₁ + a * T₂, b + T₃ * (T₁ + c), 1, T₁ + c, T₃,
      μ⁻¹, μ⁻¹, μ⁻¹, μ⁻¹, μ⁻¹, μ⁻¹]⟩
/-- Species evaluation embedding `(X₁, X₂, X₃, Y₁, Y₂, Y₃) : Fin 6 → ℝ` into `Fin 3 ⊕ univ`. -/
def rosslerQsstEval (x : Fin 6 → ℝ) : Fin 3 ⊕ (univ : Finset (Fin 3)) → ℝ :=
  Sum.elim ![x 0, x 1, x 2] (fun s ↦ ![x 3, x 4, x 5] s.1)
/-- Erratum #4 counterexample at `a = b = 1/5, c = 8, T₁ = T₂ = T₃ = 10, μ = 10⁻⁶`:
`rosslerPrintedNetwork` has self-loop `r₂` (`¬ IsLoopless`) and disagrees with `qsstPolyField`. -/
theorem rosslerPrintedNetwork_counterexample :
    ¬ (rosslerPrintedNetwork (1 / 5) (1 / 5) 8 10 10 10 (10⁻¹ ^ 6)).IsLoopless ∧
    (rosslerPrintedNetwork (1 / 5) (1 / 5) 8 10 10 10 (10⁻¹ ^ 6)).massActionDrift
        ![1, 1, 1, 1, 1, 1] 2 ≠ MvPolynomial.eval (rosslerQsstEval ![1, 1, 1, 1, 1, 1])
          (qsstPolyField (shiftedRosslerPoly (1 / 5) (1 / 5) 8 10 10 10) univ (10⁻¹ ^ 6) 1 1
            (Sum.inl 2)) := by
  have hcross := crossNegativePart_shiftedRosslerPoly (a := 1 / 5) (b := 1 / 5) (c := 8)
    (T₁ := 10) (T₂ := 10) (T₃ := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨fun hloop ↦ hloop 1 (by decide), ?_⟩
  have hm2 : (2 : Fin 3) ∈ (univ : Finset (Fin 3)) := mem_univ 2
  dsimp only [rosslerQsstEval, rosslerPrintedNetwork]
  rw [drift_of_cols, eval_qsstPolyField_inl_of_mem _ _ _ _ _ _ _ hm2, kineticPart_def, map_add,
    hcross.2.2, congrFun (eval_shiftedRosslerPoly (1 / 5) (1 / 5) 8 10 10 10 _) 2]
  simp [rosslerPrintedComplexCol, Fin.sum_univ_succ, Fin.prod_univ_six, translateField,
    rosslerDrift]; norm_num
/-- `rosslerRepairedNetwork` satisfies `IsLeeReactionNetwork`, `HasPosRates`, and exact RRE
agreement with `qsstPolyField (shiftedRosslerPoly a b c T₁ T₂ T₃) univ μ 1 1`. -/
theorem rosslerRepairedNetwork_properties {a b c T₁ T₂ T₃ μ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) (hμ : 0 < μ) :
    IsLeeReactionNetwork (rosslerRepairedNetwork a b c T₁ T₂ T₃ μ) ∧
    (rosslerRepairedNetwork a b c T₁ T₂ T₃ μ).HasPosRates ∧
    (∀ x : Fin 6 → ℝ,
      (∀ i : Fin 3, (rosslerRepairedNetwork a b c T₁ T₂ T₃ μ).massActionDrift x
        (Fin.castAdd 3 i) = MvPolynomial.eval (rosslerQsstEval x)
          (qsstPolyField (shiftedRosslerPoly a b c T₁ T₂ T₃) univ μ 1 1 (Sum.inl i))) ∧
      (∀ i : Fin 3, (rosslerRepairedNetwork a b c T₁ T₂ T₃ μ).massActionDrift x
        (Fin.natAdd 3 i) = MvPolynomial.eval (rosslerQsstEval x)
          (qsstPolyField (shiftedRosslerPoly a b c T₁ T₂ T₃) univ μ 1 1
            (Sum.inr ⟨i, mem_univ i⟩)))) := by
  have hcross := crossNegativePart_shiftedRosslerPoly ha.le hb.le hc.le hT₁.le hT₂.le hT₃.le
  refine ⟨isLeeReactionNetwork_of_cols _ _ _ _ (by decide),
    fun j ↦ by fin_cases j <;> dsimp [rosslerRepairedNetwork] <;> positivity, fun x ↦ ⟨?_, ?_⟩⟩
  · intro i; have hPi := congrFun (eval_shiftedRosslerPoly a b c T₁ T₂ T₃ ![x 0, x 1, x 2])
    have hm (k : Fin 3) : k ∈ (univ : Finset (Fin 3)) := mem_univ k
    dsimp only [rosslerQsstEval, rosslerRepairedNetwork]; rw [drift_of_cols]; fin_cases i <;>
      dsimp <;> first
      | rw [eval_qsstPolyField_inl_of_mem _ _ _ _ _ _ _ (hm 0), kineticPart_def, map_add, hcross.1,
          hPi 0]
      | rw [eval_qsstPolyField_inl_of_mem _ _ _ _ _ _ _ (hm 1), kineticPart_def, map_add,
          hcross.2.1, hPi 1]
      | rw [eval_qsstPolyField_inl_of_mem _ _ _ _ _ _ _ (hm 2), kineticPart_def, map_add,
          hcross.2.2, hPi 2]
    all_goals simp [rosslerRepairedComplexCol, Fin.sum_univ_succ, Fin.prod_univ_six,
      translateField, rosslerDrift]; ring
  · intro i; dsimp only [rosslerQsstEval, rosslerRepairedNetwork]
    rw [drift_of_cols, eval_qsstPolyField_inr]
    fin_cases i <;> simp [rosslerRepairedComplexCol, Fin.sum_univ_succ, Fin.prod_univ_six] <;> ring
end RosslerAttractor
/-! ## 5. Lorenz Attractor Network, Divergence, Symmetry, and Erratum #5 -/
section LorenzAttractor
/-- Lorenz strange attractor ODE `\eqref{lorenzode}`. -/
def lorenzDrift (σ_p ρ_p β_p : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ_p * (x 1 - x 0), x 0 * (ρ_p - x 2) - x 1, x 0 * x 1 - β_p * x 2]
/-- `ℤ₂` involution `(-x₁, -x₂, x₃)` of the Lorenz system. -/
def lorenzSym (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![-x 0, -x 1, x 2]
/-- `lorenzDrift` is equivariant under `lorenzSym`. -/
theorem lorenzDrift_sym (σ_p ρ_p β_p : ℝ) (x : Fin 3 → ℝ) :
    lorenzDrift σ_p ρ_p β_p (lorenzSym x) = lorenzSym (lorenzDrift σ_p ρ_p β_p x) := by
  ext i; fin_cases i <;> simp [lorenzDrift, lorenzSym] <;> ring
/-- Jacobian continuous linear map of `lorenzDrift σ_p ρ_p β_p` at `x`. -/
def lorenzJac (σ_p ρ_p β_p : ℝ) (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toLinearMap := {
    toFun := fun v ↦ ![σ_p * (v 1 - v 0), (ρ_p - x 2) * v 0 - v 1 - x 0 * v 2,
      x 1 * v 0 + x 0 * v 1 - β_p * v 2]
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
  cont := continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
/-- Fréchet differentiability of `lorenzDrift σ_p ρ_p β_p` with derivative `lorenzJac`. -/
theorem hasFDerivAt_lorenzDrift (σ_p ρ_p β_p : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (lorenzDrift σ_p ρ_p β_p) (lorenzJac σ_p ρ_p β_p x) x := by
  rw [hasFDerivAt_pi']; intro i
  have hp (k : Fin 3) : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y k) (ContinuousLinearMap.proj k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt
  fin_cases i <;> dsimp [lorenzDrift]
  · convert ((hp 1).sub (hp 0)).const_smul σ_p using 1; ext v; simp [lorenzJac]
  · convert (((hp 0).mul ((hasFDerivAt_const ρ_p x).sub (hp 2))).sub (hp 1)) using 1
    ext v; simp [lorenzJac]; ring
  · convert (((hp 0).mul (hp 1)).sub ((hp 2).const_smul β_p)) using 1; ext v; simp [lorenzJac]; ring
/-- Constant negative divergence `div(lorenzDrift) = -σ - 1 - β` everywhere. -/
theorem lorenzDrift_divergence (σ_p ρ_p β_p : ℝ) (x : Fin 3 → ℝ) :
    ∑ i : Fin 3, (fderiv ℝ (lorenzDrift σ_p ρ_p β_p) x (Pi.single i 1)) i = -σ_p - 1 - β_p := by
  rw [(hasFDerivAt_lorenzDrift σ_p ρ_p β_p x).fderiv]; simp [Fin.sum_univ_three, lorenzJac]; ring
/-- Expanded polynomial vector field for the translated Lorenz system. -/
noncomputable def shiftedLorenzPoly (σ_p ρ_p β_p T₁ T₂ T₃ : ℝ) : PolyVectorField (Fin 3) ℝ :=
  ![C σ_p * X 1 - C σ_p * X 0 + C (σ_p * (T₁ - T₂)),
    C (ρ_p + T₃) * X 0 - X 0 * X 2 + C T₁ * X 2 - X 1 - C (T₁ * (ρ_p + T₃) - T₂),
    C (T₁ * T₂ + β_p * T₃) + X 0 * X 1 - C β_p * X 2 - C T₂ * X 0 - C T₁ * X 1]
/-- `shiftedLorenzPoly` evaluates to `translateField ![T₁, T₂, T₃] (lorenzDrift σ_p ρ_p β_p)`. -/
theorem eval_shiftedLorenzPoly (σ_p ρ_p β_p T₁ T₂ T₃ : ℝ) (x : Fin 3 → ℝ) :
    (fun i ↦ MvPolynomial.eval x (shiftedLorenzPoly σ_p ρ_p β_p T₁ T₂ T₃ i)) =
      translateField ![T₁, T₂, T₃] (lorenzDrift σ_p ρ_p β_p) x := by
  ext i; fin_cases i <;> simp [shiftedLorenzPoly, translateField, lorenzDrift] <;> ring
/-- When `T₁ = T₂` and `0 ≤ σ_p`, `shiftedLorenzPoly` has no cross-negative terms in `X₁`
(`appendix4.tex:53`), so `S₂ = {1, 2}` suffices and `Y₁` is omitted. -/
theorem hasNoCrossNegIn_shiftedLorenzPoly_zero (σ_p ρ_p β_p T T₃ : ℝ) (hσ : 0 ≤ σ_p) :
    HasNoCrossNegIn 0 (shiftedLorenzPoly σ_p ρ_p β_p T T T₃ 0) := by
  rw [show shiftedLorenzPoly σ_p ρ_p β_p T T T₃ 0 = C σ_p * X 1 - X 0 * C σ_p by
    simp [shiftedLorenzPoly]; ring]
  exact hasNoCrossNegIn_sub_X_self_mul (hasNoCrossNegIn_C_mul hσ (hasNoCrossNegIn_X 0 1)) _
/-- Exact cross-negative decomposition of `shiftedLorenzPoly` (`T(ρ_p + T₃ - 1)` = `532`). -/
theorem crossNegativePart_shiftedLorenzPoly {σ_p ρ_p β_p T T₃ : ℝ} (hσ : 0 ≤ σ_p)
    (hβ : 0 ≤ β_p) (hT : 0 ≤ T) (hT₃ : 0 ≤ T₃) (hρ : 1 < ρ_p + T₃) :
    crossNegativePart (shiftedLorenzPoly σ_p ρ_p β_p T T T₃) 0 = 0 ∧
    crossNegativePart (shiftedLorenzPoly σ_p ρ_p β_p T T T₃) 1 =
      X 0 * X 2 + C (T * (ρ_p + T₃ - 1)) ∧
    crossNegativePart (shiftedLorenzPoly σ_p ρ_p β_p T T T₃) 2 = C T * X 0 + C T * X 1 := by
  let K₁ : MvPolynomial (Fin 3) ℝ := C (ρ_p + T₃) * X 0 + C T * X 2 - X 1 * 1
  let K₂ : MvPolynomial (Fin 3) ℝ := C (T ^ 2 + β_p * T₃) + X 1 * X 0 - X 2 * C β_p
  refine ⟨(crossNegativePart_eq_of_decomp _ 0 (shiftedLorenzPoly σ_p ρ_p β_p T T T₃ 0) 0 (by ring)
      (hasNoCrossNegIn_shiftedLorenzPoly_zero σ_p ρ_p β_p T T₃ hσ) (fun _ ↦ by simp)
      (fun _ _ ↦ by simp) fun _ _ ↦ Or.inr (by simp)).1, ?_, ?_⟩
  · rw [X_mul_X_eq_monomial]; change _ =
      monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 + monomial 0 (T * (ρ_p + T₃ - 1))
    refine crossNeg_of_two_monomials _ 1 K₁ (Finsupp.single 0 1 + Finsupp.single 2 1) 0 1
      (T * (ρ_p + T₃ - 1)) (by change _ = K₁ - (monomial _ 1 + C _); rw [← X_mul_X_eq_monomial]
                               simp [shiftedLorenzPoly, K₁, map_add, map_sub, map_mul]; ring)
      (hasNoCrossNegIn_sub_X_self_mul (hasNoCrossNegIn_add (hasNoCrossNegIn_C_mul (by linarith)
        (hasNoCrossNegIn_X 1 0)) (hasNoCrossNegIn_C_mul hT (hasNoCrossNegIn_X 1 2))) _)
      zero_le_one (mul_nonneg hT (by linarith)) (by simp) rfl ?_ ?_ <;> dsimp only [K₁] <;>
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, coeff_C_mul, coeff_C_mul, X, X, coeff_monomial, coeff_monomial]
    · rw [coeff_X_mul_eq_zero 1 _ (by simp), ite_eq_right (fun e ↦ by
        simpa using DFunLike.congr_fun e 2), ite_eq_right (fun e ↦ by
        simpa using DFunLike.congr_fun e 0)]; ring
    · rw [coeff_X_mul_eq_zero 1 _ (Finsupp.zero_apply), ite_eq_right (by simp),
        ite_eq_right (by simp)]; ring
  · rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
    refine crossNeg_of_two_monomials _ 2 K₂ (Finsupp.single 0 1) (Finsupp.single 1 1) T T
      (by rw [← C_mul_X_eq_monomial, ← C_mul_X_eq_monomial]; simp [shiftedLorenzPoly, K₂,
        map_add, map_mul]; ring) (hasNoCrossNegIn_sub_X_self_mul (hasNoCrossNegIn_add
          (hasNoCrossNegIn_C 2 (by positivity)) (hasNoCrossNegIn_X_mul_X 2 1 0)) _)
      hT hT (by simp) (by simp) ?_ ?_ <;> dsimp only [K₂] <;>
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, coeff_C_of_ne_zero (by simp) _, coeff_X_mul_eq_zero 2 _ (by simp)]
    · rw [coeff_X_mul_eq_zero 1 _ (by simp)]; ring
    · rw [X_mul_X_eq_monomial, coeff_monomial,
        ite_eq_right (fun e ↦ by simpa using DFunLike.congr_fun e 0)]; ring
private def lorenzComplexCol : Fin 17 → Fin 5 → ℕ :=
  ![![0,0,0,0,0], ![1,0,0,0,0], ![0,1,0,0,0], ![0,0,1,0,0], ![1,1,0,0,0], ![0,1,1,0,0],
    ![1,1,1,0,0], ![0,0,0,1,0], ![0,1,0,1,0], ![1,0,1,1,0], ![1,1,1,1,0], ![0,0,0,0,1],
    ![0,0,1,0,1], ![1,0,0,0,1], ![1,0,1,0,1], ![0,1,0,0,1], ![0,1,1,0,1]]
/-- Verbatim 15-reaction Lorenz network printed in `\eqref{lorenznetwork}`. -/
noncomputable def lorenzPrintedNetwork (σ_p ρ_p β_p T₁ T₂ T₃ μ : ℝ) :
    MassActionNetwork (Fin 5) (Fin 16) (Fin 15) ℝ :=
  ⟨Matrix.of fun i (u : Fin 16) ↦ lorenzComplexCol u.castSucc i,
    ![2, 1, 1, 3, 10, 8, 4, 14, 14, 3, 0, 0, 8, 0, 12],
    ![4, 0, 4, 5, 9, 7, 6, 13, 15, 0, 3, 7, 2, 11, 3],
    ![σ_p, σ_p, ρ_p + T₃, T₁, 1, ρ_p * T₁ + T₁ * T₃, 1, T₂, T₁, β_p,
      T₁ * T₂ + β_p * T₃, μ⁻¹, μ⁻¹, μ⁻¹, μ⁻¹]⟩
/-- Repaired 16-reaction canonical QSST Lorenz network (`S₂ = {1, 2}`), matching `qsstPolyField`
on `shiftedLorenzPoly σ_p ρ_p β_p T T T₃` with `X₂ →[1] ∅`, `X₂ + Y₂ →[T(ρ + T₃ - 1)] Y₂`, and
`X₂ + X₃ + Y₃ →[T] X₂ + Y₃`. -/
noncomputable def lorenzRepairedNetwork (σ_p ρ_p β_p T T₃ μ : ℝ) :
    MassActionNetwork (Fin 5) (Fin 17) (Fin 16) ℝ :=
  ⟨Matrix.of fun i u ↦ lorenzComplexCol u i,
    ![2, 1, 1, 3, 10, 8, 4, 14, 16, 3, 0, 0, 8, 0, 12, 2],
    ![4, 0, 4, 5, 9, 7, 6, 13, 15, 0, 3, 7, 2, 11, 3, 0],
    ![σ_p, σ_p, ρ_p + T₃, T, 1, T * (ρ_p + T₃ - 1), 1, T, T, β_p,
      T ^ 2 + β_p * T₃, μ⁻¹, μ⁻¹, μ⁻¹, μ⁻¹, 1]⟩
/-- Kineticization index set `S₂ = {1, 2}` for the shifted Lorenz system (`appendix4.tex:53`). -/
def lorenzS2 : Finset (Fin 3) := {1, 2}
/-- Species evaluation embedding `(X₁, X₂, X₃, Y₂, Y₃) : Fin 5 → ℝ` into `Fin 3 ⊕ lorenzS2`. -/
def lorenzQsstEval (x : Fin 5 → ℝ) : Fin 3 ⊕ lorenzS2 → ℝ :=
  Sum.elim ![x 0, x 1, x 2] (fun s ↦ if s.1 = 1 then x 3 else x 4)
/-- Erratum #5 counterexample at `σ = 10, ρ = 28, β = 8/3, T₁ = T₂ = 19, T₃ = 1, μ = 10⁻⁶`:
`lorenzPrintedNetwork` disagrees with `qsstPolyField` in `X₁` and `X₂`. -/
theorem lorenzPrintedNetwork_counterexample :
    (lorenzPrintedNetwork 10 28 (8 / 3) 19 19 1 (10⁻¹ ^ 6)).massActionDrift ![1, 1, 1, 1, 1] 0 ≠
      MvPolynomial.eval (lorenzQsstEval ![1, 1, 1, 1, 1]) (qsstPolyField
        (shiftedLorenzPoly 10 28 (8 / 3) 19 19 1) lorenzS2 (10⁻¹ ^ 6) 1 1 (Sum.inl 0)) ∧
    (lorenzPrintedNetwork 10 28 (8 / 3) 19 19 1 (10⁻¹ ^ 6)).massActionDrift ![1, 1, 1, 1, 1] 1 ≠
      MvPolynomial.eval (lorenzQsstEval ![1, 1, 1, 1, 1]) (qsstPolyField
        (shiftedLorenzPoly 10 28 (8 / 3) 19 19 1) lorenzS2 (10⁻¹ ^ 6) 1 1 (Sum.inl 1)) := by
  have h0_not : (0 : Fin 3) ∉ lorenzS2 := by decide
  have h1_mem : (1 : Fin 3) ∈ lorenzS2 := by decide
  have hcross := crossNegativePart_shiftedLorenzPoly (σ_p := 10) (ρ_p := 28) (β_p := 8 / 3)
    (T := 19) (T₃ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only [lorenzQsstEval, lorenzPrintedNetwork]; refine ⟨?_, ?_⟩
  · rw [drift_of_cols, eval_qsstPolyField_inl_of_notMem _ _ _ _ _ _ _ h0_not,
      congrFun (eval_shiftedLorenzPoly 10 28 (8 / 3) 19 19 1 _) 0]
    simp [lorenzComplexCol, Fin.sum_univ_succ, Fin.prod_univ_five, translateField, lorenzDrift]
  · rw [drift_of_cols, eval_qsstPolyField_inl_of_mem _ _ _ _ _ _ _ h1_mem, kineticPart_def,
      map_add, hcross.2.1, congrFun (eval_shiftedLorenzPoly 10 28 (8 / 3) 19 19 1 _) 1]
    simp [lorenzComplexCol, Fin.sum_univ_succ, Fin.prod_univ_five, translateField, lorenzDrift]
    norm_num
/-- `lorenzRepairedNetwork` satisfies `IsLeeReactionNetwork`, `HasPosRates` (`k₆ = T(ρ + T₃ - 1)`),
and exact RRE agreement with `qsstPolyField`. -/
theorem lorenzRepairedNetwork_properties {σ_p ρ_p β_p T T₃ μ : ℝ}
    (hσ : 0 < σ_p) (hρ : 1 < ρ_p + T₃) (hβ : 0 < β_p) (hT : 0 < T) (hT₃ : 0 ≤ T₃) (hμ : 0 < μ) :
    IsLeeReactionNetwork (lorenzRepairedNetwork σ_p ρ_p β_p T T₃ μ) ∧
    (lorenzRepairedNetwork σ_p ρ_p β_p T T₃ μ).HasPosRates ∧
    (∀ x : Fin 5 → ℝ,
      (∀ i : Fin 3, (lorenzRepairedNetwork σ_p ρ_p β_p T T₃ μ).massActionDrift x
          (Fin.castAdd 2 i) = MvPolynomial.eval (lorenzQsstEval x)
            (qsstPolyField (shiftedLorenzPoly σ_p ρ_p β_p T T T₃) lorenzS2 μ 1 1 (Sum.inl i))) ∧
      (lorenzRepairedNetwork σ_p ρ_p β_p T T₃ μ).massActionDrift x 3 =
        MvPolynomial.eval (lorenzQsstEval x) (qsstPolyField
          (shiftedLorenzPoly σ_p ρ_p β_p T T T₃) lorenzS2 μ 1 1 (Sum.inr ⟨1, by decide⟩)) ∧
      (lorenzRepairedNetwork σ_p ρ_p β_p T T₃ μ).massActionDrift x 4 =
        MvPolynomial.eval (lorenzQsstEval x) (qsstPolyField
          (shiftedLorenzPoly σ_p ρ_p β_p T T T₃) lorenzS2 μ 1 1 (Sum.inr ⟨2, by decide⟩))) := by
  have h0 : (0 : Fin 3) ∉ lorenzS2 := by decide
  have h1 : (1 : Fin 3) ∈ lorenzS2 := by decide
  have h2 : (2 : Fin 3) ∈ lorenzS2 := by decide
  have hcross := crossNegativePart_shiftedLorenzPoly hσ.le hβ.le hT.le hT₃ hρ
  refine ⟨isLeeReactionNetwork_of_cols _ _ _ _ (by decide), ?_, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · have : 0 < ρ_p + T₃ - 1 := by linarith
    have : 0 < ρ_p + T₃ := by linarith
    exact fun j ↦ by fin_cases j <;> dsimp [lorenzRepairedNetwork] <;> positivity
  · intro i; have hPi := congrFun (eval_shiftedLorenzPoly σ_p ρ_p β_p T T T₃ ![x 0, x 1, x 2])
    dsimp only [lorenzQsstEval, lorenzRepairedNetwork]; rw [drift_of_cols]; fin_cases i <;>
      dsimp <;> first
      | rw [eval_qsstPolyField_inl_of_notMem _ _ _ _ _ _ _ h0, hPi 0]
      | rw [eval_qsstPolyField_inl_of_mem _ _ _ _ _ _ _ h1, kineticPart_def, map_add,
          hcross.2.1, hPi 1]
      | rw [eval_qsstPolyField_inl_of_mem _ _ _ _ _ _ _ h2, kineticPart_def, map_add,
          hcross.2.2, hPi 2]
    all_goals simp [lorenzComplexCol, Fin.sum_univ_succ, Fin.prod_univ_five, translateField,
      lorenzDrift]; ring
  all_goals dsimp only [lorenzQsstEval, lorenzRepairedNetwork]; rw [drift_of_cols,
    eval_qsstPolyField_inr]; simp [lorenzComplexCol, Fin.sum_univ_succ, Fin.prod_univ_five]; ring
end LorenzAttractor
end Papers.arxiv_2301_09987
