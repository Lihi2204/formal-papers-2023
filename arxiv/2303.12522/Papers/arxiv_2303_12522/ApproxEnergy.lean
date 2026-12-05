module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.Defs

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Total Energy Conservation for Half-Galerkin Approximations (`arXiv:2303.12522`)

This module establishes weighted Galerkin ODE differentiation helpers, the Poincaré/H¹₀ mode
equivalence for finite sine Galerkin expansions, and exact total energy conservation with an
`n`-independent initial-data bound along any `IsApproxSolution1D`.

## Main declarations

* `Papers.«arxiv-2303.12522».galerkin_h10_norm_sq_le`: equivalence of the `H¹₀` and gradient
  norms on `intervalSineGalerkinW1p0`.
* `Papers.«arxiv-2303.12522».galerkin_weighted_energy_hasDerivAt`: derivative identity for
  weighted Galerkin mode energies `(1/2) ∑ k, (w₁ k (c'_k)² + w₂ k c_k²)`.
* `Papers.«arxiv-2303.12522».approx_total_energy_conservation`: exact conservation of total
  mechanical and thermal energy along `IsApproxSolution1D`, bounded independently of `n` by
  the initial data energy.

## Source correspondence

* `main.tex`:
  * Proposition 1.1 (`\label{energy_cons}`) and Section 4.2 (`\label{twosz}`, application of
    Proposition 1.1 to `(u_n, θ_n)`): `approx_total_energy_conservation`.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

/-! ### Section 1: Galerkin Helpers -/

section GalerkinHelpers

private lemma isFiniteMeasure_Ioo_en (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma memLp_two_Ioo_of_continuous_en {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have := isFiniteMeasure_Ioo_en a b
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound ((hf.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma intervalIntegral_eq_setIntegral_Ioo_en {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma inner_lp_eq_intervalIntegral_en {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) : ⟪f, g⟫_ℝ = ∫ x in a..b, f x * g x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo_en hab]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma intervalSineEigenvalue_ge_zero {a b : ℝ} (hab : a < b) (k : ℕ) :
    intervalSineEigenvalue a b 0 ≤ intervalSineEigenvalue a b k := by
  rw [intervalSineEigenvalue_def, intervalSineEigenvalue_def]
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
  have h2 : (1 : ℝ) * π / (b - a) ≤ ((k + 1 : ℕ) : ℝ) * π / (b - a) := by gcongr
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    simpa only [Nat.cast_zero, zero_add, Nat.cast_one] using h2)

/-- Poincaré bound `λ₀ ‖u‖_{L²}² ≤ ‖u_x‖_{L²}²` on finite Dirichlet sine expansions. -/
lemma galerkin_value_norm_sq_le_gradient_norm_sq {a b : ℝ} (hab : a < b) {n : ℕ}
    (d : Fin n → ℝ) :
    intervalSineEigenvalue a b 0 * ‖W1p0.valueL (intervalSineGalerkinW1p0 hab d)‖ ^ 2 ≤
      ‖W1p.gradient
        (intervalSineGalerkinW1p0 hab d : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
  rw [norm_value_intervalSineGalerkinW1p0_sq, norm_gradient_intervalSineGalerkinW1p0_sq,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (intervalSineEigenvalue_ge_zero hab k.1) (sq_nonneg _)

/-- Full `H¹₀(a, b)` norm equivalence `‖u‖_{H¹}² ≤ (1 + λ₀⁻¹) ‖u_x‖_{L²}²` on finite
Dirichlet sine expansions. -/
lemma galerkin_h10_norm_sq_le {a b : ℝ} (hab : a < b) {n : ℕ} (d : Fin n → ℝ) :
    ‖intervalSineGalerkinW1p0 hab d‖ ^ 2 ≤
      (1 + (intervalSineEigenvalue a b 0)⁻¹) *
        ‖W1p.gradient
          (intervalSineGalerkinW1p0 hab d : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
  let u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := intervalSineGalerkinW1p0 hab d
  change ‖(u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 ≤ _
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← W1p0.valueL_apply]
  have hlam : 0 < intervalSineEigenvalue a b 0 := intervalSineEigenvalue_pos hab 0
  have hp := galerkin_value_norm_sq_le_gradient_norm_sq hab d
  have hval : ‖W1p0.valueL u‖ ^ 2 ≤
      (intervalSineEigenvalue a b 0)⁻¹ *
        ‖W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hlam.le)
    rwa [inv_mul_cancel_left₀ hlam.ne'] at h1
  linarith

/-- First derivative of a `C²` Galerkin mode coefficient `s ↦ c s k`. -/
lemma coeff_hasDerivAt_first {n : ℕ} {c : ℝ → Fin n → ℝ} (hc : ContDiff ℝ 2 c)
    (k : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ c s k) (deriv (fun s ↦ c s k) t) t :=
  (((contDiff_pi.mp hc k).differentiable (by norm_num) t).hasDerivAt)

/-- Second derivative of a `C²` Galerkin mode coefficient `s ↦ c s k`. -/
lemma coeff_hasDerivAt_second {n : ℕ} {c : ℝ → Fin n → ℝ} (hc : ContDiff ℝ 2 c)
    (k : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ c r k) s) (iteratedDeriv 2 (fun r ↦ c r k) t) t := by
  have hd1 : ContDiff ℝ 1 (deriv (fun r ↦ c r k)) :=
    ((contDiff_pi.mp hc k).deriv' (n := 1))
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hd1.differentiable one_ne_zero t).hasDerivAt

/-- Continuity and `C¹` regularity of mode velocity `deriv (fun r ↦ c r k)`. -/
lemma coeff_contDiff_deriv {n : ℕ} {c : ℝ → Fin n → ℝ} (hc : ContDiff ℝ 2 c)
    (k : Fin n) : ContDiff ℝ 1 (deriv (fun r ↦ c r k)) :=
  (contDiff_pi.mp hc k).deriv' (n := 1)

/-- Time-derivative identity for any weighted Galerkin mode energy
`(1/2) ∑ k, (w₁ k * c'(s, k)² + w₂ k * c(s, k)²)` with nonvanishing weights `w₁`. -/
lemma galerkin_weighted_energy_hasDerivAt {n : ℕ} (w₁ w₂ : Fin n → ℝ)
    (hw₁ : ∀ k : Fin n, w₁ k ≠ 0) {c : ℝ → Fin n → ℝ} (hc : ContDiff ℝ 2 c) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * ∑ k : Fin n,
        (w₁ k * deriv (fun r ↦ c r k) s ^ 2 + w₂ k * c s k ^ 2))
      (∑ k : Fin n, w₁ k * deriv (fun r ↦ c r k) t *
        (iteratedDeriv 2 (fun r ↦ c r k) t + (w₂ k / w₁ k) * c t k)) t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ k : Fin n, (w₁ k * deriv (fun r ↦ c r k) s ^ 2 + w₂ k * c s k ^ 2))
      (∑ k : Fin n,
        (w₁ k * (2 * deriv (fun r ↦ c r k) t * iteratedDeriv 2 (fun r ↦ c r k) t) +
          w₂ k * (2 * c t k * deriv (fun r ↦ c r k) t))) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have h1 := ((coeff_hasDerivAt_second hc k t).pow 2).const_mul (w₁ k)
    have h2 := ((coeff_hasDerivAt_first hc k t).pow 2).const_mul (w₂ k)
    convert h1.add h2 using 1
    simp only [Nat.add_one_sub_one, pow_one]; ring
  convert hsum.const_mul (1 / 2 : ℝ) using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hw := hw₁ k
  field_simp

end GalerkinHelpers

/-! ### Section 2: Approximate Total Energy Conservation -/

/-- **Total energy conservation and `n`-independent energy bound for half-Galerkin approximations:**
Along any `IsApproxSolution1D`, the approximate total energy
`(1/2) ‖u_{n,t}(t)‖_{L²}² + (1/2) ‖u_{n,x}(t)‖_{L²}² + ∫_a^b θ_n(t) dx`
is conserved in time on `[0, T]` and bounded independently of `n` by
`(1/2) ‖v₀‖² + (1/2) ‖Wkp.firstOrder 1 u₀‖² + ∫_a^b θ₀ dx`. -/
theorem approx_total_energy_conservation {a b T μ : ℝ} (hab : a < b)
    {n : ℕ} {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu₀ : Wkp.firstOrder 1 u₀ ∈ W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {c : ℝ → Fin n → ℝ}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (happrox : IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ((1 / 2 : ℝ) * ‖W1p0.valueL
        (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t))‖ ^ 2 +
      (1 / 2 : ℝ) * ‖W1p.gradient
        (intervalSineGalerkinW1p0 hab (c t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
      ∫ x in a..b, (W1p.value (θ_n t) : ℝ → ℝ) x =
    (1 / 2 : ℝ) * ‖W1p0.valueL
        (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) 0))‖ ^ 2 +
      (1 / 2 : ℝ) * ‖W1p.gradient
        (intervalSineGalerkinW1p0 hab (c 0) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
      ∫ x in a..b, (W1p.value θ₀ : ℝ → ℝ) x) ∧
    (1 / 2 : ℝ) * ‖W1p0.valueL
        (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t))‖ ^ 2 +
      (1 / 2 : ℝ) * ‖W1p.gradient
        (intervalSineGalerkinW1p0 hab (c t) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
      ∫ x in a..b, (W1p.value (θ_n t) : ℝ → ℝ) x ≤
    (1 / 2 : ℝ) * ‖v₀‖ ^ 2 + (1 / 2 : ℝ) * ‖Wkp.firstOrder 1 u₀‖ ^ 2 +
      ∫ x in a..b, (W1p.value θ₀ : ℝ → ℝ) x := by
  have := isFiniteMeasure_Ioo_en a b
  rcases happrox with ⟨hc_c2, hc0, hode, hθ_cont, hθ0, hθnt_mem, hθ_ftc, hθ_weak⟩
  let M : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * ∑ k : Fin n,
      (deriv (fun r ↦ c r k) s ^ 2 + intervalSineEigenvalue a b k.1 * c s k ^ 2)
  have hM_eq : ∀ s : ℝ,
      (1 / 2 : ℝ) * ‖W1p0.valueL
          (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun r ↦ c r k) s))‖ ^ 2 +
        (1 / 2 : ℝ) * ‖W1p.gradient
          (intervalSineGalerkinW1p0 hab (c s) : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 =
      M s := fun s ↦ by
    dsimp only [M]
    rw [norm_value_intervalSineGalerkinW1p0_sq, norm_gradient_intervalSineGalerkinW1p0_sq,
      ← mul_add, ← Finset.sum_add_distrib]
  let coupl : ℝ → ℝ := fun s ↦
    μ * ∫ x in a..b,
      (W1p.value (θ_n s) : ℝ → ℝ) x *
        deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x
  have hsum_int : ∀ s : ℝ,
      (∑ k : Fin n, deriv (fun r ↦ c r k) s *
        ∫ x in a..b, (W1p.value (θ_n s) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x) =
      ∫ x in a..b,
        (W1p.value (θ_n s) : ℝ → ℝ) x *
          deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x := by
    intro s
    have hint_k : ∀ k : Fin n, Integrable
        (fun x ↦ deriv (fun r ↦ c r k) s *
          ((W1p.value (θ_n s) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x))
        (volume.restrict (Ioo a b)) := fun k ↦ by
      have hm : MemLp
          (fun x ↦ deriv (fun r ↦ c r k) s * deriv (intervalSineMode a b k.1) x) 2
          (volume.restrict (Ioo a b)) :=
        memLp_two_Ioo_of_continuous_en (a := a) (b := b)
          ((continuous_const : Continuous fun _ : ℝ ↦ deriv (fun r ↦ c r k) s).mul
            ((contDiff_intervalSineMode a b k.1).continuous_deriv (by simp)))
      exact ((Lp.memLp (W1p.value (θ_n s))).integrable_mul hm).congr (.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply]; ring)
    simp_rw [← intervalIntegral.integral_const_mul, intervalIntegral_eq_setIntegral_Ioo_en hab.le]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [deriv_intervalSineGalerkinFun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hM_deriv : ∀ s ∈ Icc 0 T, HasDerivAt M (-coupl s) s := fun s hs ↦ by
    have hbase := galerkin_weighted_energy_hasDerivAt (fun _ ↦ (1 : ℝ))
      (fun k ↦ intervalSineEigenvalue a b k.1) (fun _ ↦ one_ne_zero) hc_c2 s
    have hM_eqfun : (fun r ↦ (1 / 2 : ℝ) * ∑ k : Fin n,
        (1 * deriv (fun q ↦ c q k) r ^ 2 + intervalSineEigenvalue a b k.1 * c r k ^ 2)) = M := by
      ext r; dsimp only [M]; simp only [one_mul]
    rw [hM_eqfun] at hbase
    refine hbase.congr_deriv ?_
    have hsum_ode :
        (∑ k : Fin n, deriv (fun r ↦ c r k) s *
          (iteratedDeriv 2 (fun r ↦ c r k) s + intervalSineEigenvalue a b k.1 * c s k)) =
        -μ * ∑ k : Fin n, deriv (fun r ↦ c r k) s *
          ∫ x in a..b, (W1p.value (θ_n s) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hode s hs k]; ring
    have h1 : (∑ k : Fin n, 1 * deriv (fun r ↦ c r k) s *
        (iteratedDeriv 2 (fun r ↦ c r k) s + intervalSineEigenvalue a b k.1 / 1 * c s k)) =
        ∑ k : Fin n, deriv (fun r ↦ c r k) s *
          (iteratedDeriv 2 (fun r ↦ c r k) s + intervalSineEigenvalue a b k.1 * c s k) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, hsum_ode, hsum_int s]; dsimp only [coupl]; ring
  have hcoupl_cont : ContinuousOn coupl (Icc 0 T) := by
    have hval_cont : ContinuousOn (fun s ↦ W1p.value (θ_n s)) (Icc 0 T) :=
      ((W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (p := 2)).continuous.comp_continuousOn hθ_cont).congr
          fun s _ ↦ (W1p.valueL_apply (θ_n s)).symm
    have hlin_cont : Continuous (fun w : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦
        fun k : Fin n ↦ ∫ x in a..b, (w : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x) := by
      refine continuous_pi fun k ↦ ?_
      let mk : MemLp (deriv (intervalSineMode a b k.1)) 2 (volume.restrict (Ioo a b)) :=
        memLp_two_Ioo_of_continuous_en
          ((contDiff_intervalSineMode a b k.1).continuous_deriv (by simp))
      refine ((innerSL ℝ (mk.toLp (deriv (intervalSineMode a b k.1)))).continuous).congr fun w ↦ ?_
      change ⟪mk.toLp _, w⟫_ℝ = _
      rw [inner_lp_eq_intervalIntegral_en hab.le,
        intervalIntegral_eq_setIntegral_Ioo_en hab.le,
        intervalIntegral_eq_setIntegral_Ioo_en hab.le]
      exact integral_congr_ae (mk.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, mul_comm])
    have hc'_cont : Continuous (fun s ↦ fun k : Fin n ↦ deriv (fun r ↦ c r k) s) :=
      continuous_pi fun k ↦ (coeff_contDiff_deriv hc_c2 k).continuous
    have hsum_cont : ContinuousOn
        (fun s ↦ μ * ∑ k : Fin n, deriv (fun r ↦ c r k) s *
          ∫ x in a..b, (W1p.value (θ_n s) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x)
        (Icc 0 T) :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ ↦
        ((continuous_apply k).comp_continuousOn hc'_cont.continuousOn).mul
          ((continuous_apply k).comp_continuousOn (hlin_cont.comp_continuousOn hval_cont)))
    exact hsum_cont.congr fun s _ ↦ by dsimp only [coupl]; rw [hsum_int s]
  have hM_ftc : M t - M 0 = -∫ s in (0 : ℝ)..t, coupl s := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs ↦ (hM_deriv s (Icc_subset_Icc_right ht.2 hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hM_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      ((hcoupl_cont.mono (Icc_subset_Icc_right ht.2)).neg.intervalIntegrable_of_Icc ht.1)
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  let oneLp : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    Lp.const 2 (volume.restrict (Ioo a b)) (1 : ℝ)
  have hL_eq : ∀ w : Lp ℝ 2 (volume.restrict (Ioo a b)),
      ⟪oneLp, w⟫_ℝ = ∫ x in a..b, (w : ℝ → ℝ) x := fun w ↦ by
    rw [inner_lp_eq_intervalIntegral_en hab.le, intervalIntegral_eq_setIntegral_Ioo_en hab.le,
      intervalIntegral_eq_setIntegral_Ioo_en hab.le]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo a b)) (1 : ℝ)] with x hx
    dsimp only [oneLp]
    rw [hx, Function.const_apply, one_mul]
  have hint_θnt : IntervalIntegrable θ_nt volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hθnt_mem.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hQ_chain : (∫ x in a..b, (W1p.value (θ_n t) : ℝ → ℝ) x) =
      (∫ x in a..b, (W1p.value θ₀ : ℝ → ℝ) x) + ∫ s in (0 : ℝ)..t, ⟪oneLp, θ_nt s⟫_ℝ := by
    rw [← hL_eq (W1p.value (θ_n t)), ← hL_eq (W1p.value θ₀), hθ_ftc t ht, inner_add_right]
    congr 1
    exact ((innerSL ℝ oneLp).intervalIntegral_comp_comm hint_θnt).symm
  have hQ_rhs : (∫ s in (0 : ℝ)..t, ⟪oneLp, θ_nt s⟫_ℝ) = ∫ s in (0 : ℝ)..t, coupl s := by
    rw [intervalIntegral_eq_setIntegral_Ioo_en ht.1, intervalIntegral_eq_setIntegral_Ioo_en ht.1]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hθ_weak)] with s hs hs_mem
    have htest := hs hs_mem (W1p.const 1)
    have hgrad0 : (∫ x in a..b,
        (W1p.gradient (θ_n s) : ℝ → ℝ) x *
          (W1p.gradient (W1p.const 1 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ) x) = 0 := by
      rw [intervalIntegral_eq_setIntegral_Ioo_en hab.le]
      refine integral_eq_zero_of_ae ?_
      have hg0 : (W1p.gradient (W1p.const 1 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo a b)] 0 := by
        rw [W1p.gradient_const]; exact Lp.coeFn_zero ℝ 2 _
      filter_upwards [hg0] with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    have hval1 : (∫ x in a..b,
        (θ_nt s : ℝ → ℝ) x *
          (W1p.value (W1p.const 1 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ) x) =
        ⟪oneLp, θ_nt s⟫_ℝ := by
      rw [hL_eq (θ_nt s), intervalIntegral_eq_setIntegral_Ioo_en hab.le,
        intervalIntegral_eq_setIntegral_Ioo_en hab.le]
      refine integral_congr_ae ?_
      have hv1 : (W1p.value (W1p.const 1 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo a b)] fun _ ↦ 1 := by
        rw [W1p.value_const]; exact Lp.coeFn_const 2 _ 1
      filter_upwards [hv1] with x h1
      rw [h1, mul_one]
    have hrhs1 : (μ * ∫ x in a..b,
        (W1p.value (θ_n s) : ℝ → ℝ) x *
          deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x *
          (W1p.value (W1p.const 1 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ) x) =
        coupl s := by
      dsimp only [coupl]
      congr 1
      rw [intervalIntegral_eq_setIntegral_Ioo_en hab.le,
        intervalIntegral_eq_setIntegral_Ioo_en hab.le]
      refine integral_congr_ae ?_
      have hv1 : (W1p.value (W1p.const 1 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo a b)] fun _ ↦ 1 := by
        rw [W1p.value_const]; exact Lp.coeFn_const 2 _ 1
      filter_upwards [hv1] with x h1
      rw [h1, mul_one]
    linarith
  have hcons : M t + (∫ x in a..b, (W1p.value (θ_n t) : ℝ → ℝ) x) =
      M 0 + ∫ x in a..b, (W1p.value θ₀ : ℝ → ℝ) x := by
    linarith
  rw [hM_eq t, hM_eq 0]
  refine ⟨hcons, ?_⟩
  rw [hcons]
  have hv₀_bd : ∑ k : Fin n, deriv (fun s ↦ c s k) 0 ^ 2 ≤ ‖v₀‖ ^ 2 := by
    simp_rw [(hc0 _).2]
    exact (sum_intervalSineProjCoeff_sq_le hab (W1p.value v₀.1) n).trans
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (W1p.norm_value_le v₀.1))
  have hu₀_bd : ∑ k : Fin n, intervalSineEigenvalue a b k.1 * c 0 k ^ 2 ≤
      ‖Wkp.firstOrder 1 u₀‖ ^ 2 := by
    let wu₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := ⟨Wkp.firstOrder 1 u₀, hu₀⟩
    have hcoeff : ∀ k : Fin n, c 0 k = intervalSineProjCoeff hab (W1p0.valueL wu₀) k.1 :=
      fun k ↦ by rw [(hc0 k).1, W1p0.valueL_apply, Wkp.value_firstOrder]
    simp_rw [hcoeff]
    exact (sum_intervalSineEigenvalue_mul_projCoeff_sq_le hab wu₀ n).trans
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (W1p.norm_gradient_le (Wkp.firstOrder 1 u₀)))
  dsimp only [M]
  have hsum_split :
      (1 / 2 : ℝ) * ∑ k : Fin n,
        (deriv (fun r ↦ c r k) 0 ^ 2 + intervalSineEigenvalue a b k.1 * c 0 k ^ 2) =
      (1 / 2 : ℝ) * ∑ k : Fin n, deriv (fun r ↦ c r k) 0 ^ 2 +
        (1 / 2 : ℝ) * ∑ k : Fin n, intervalSineEigenvalue a b k.1 * c 0 k ^ 2 := by
    rw [Finset.sum_add_distrib, mul_add]
  linarith

end Papers.arxiv_2303_12522
