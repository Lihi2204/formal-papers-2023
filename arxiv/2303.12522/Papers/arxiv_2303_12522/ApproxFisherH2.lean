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

public import Papers.arxiv_2303_12522.ApproxEnergy
public import Papers.arxiv_2303_12522.ApproxFisherEvolution

import PaperLib.Analysis.Sobolev.IntervalEmbedding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Second-Order Galerkin Energy Identity and `L²` Fisher Variation (`arXiv:2303.12522`)

This module proves the time-integrated second-order Galerkin identity for
`‖u_{n,tx}(t)‖² + ‖u_{n,xx}(t)‖²` along `IsApproxSolution1D` and establishes
`L²(0, T; L²(a, b))` membership of the Euler–Lagrange first variation `fisherEL` along a lifted
approximate heat trajectory `U : ℝ → W^{2,2}(a, b)`.

## Main declarations

* `Papers.«arxiv-2303.12522».approx_u_h2_energy_identity`: time-integrated `H²` Galerkin energy
  identity.
* `Papers.«arxiv-2303.12522».fisherEL_approx_memLp`: `L²(0, T; L²(a, b))` measurability and
  norm bound for `fisherEL`.

## Source correspondence

* `main.tex`:
  * Section 4.2, proof of Theorem 4.3 (`\label{twosz}`): second-order displacement energy step and
    parabolic Fisher regularity.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

private lemma isFiniteMeasure_Ioo_fh (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma memLp_two_Ioo_of_continuous_fh {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have := isFiniteMeasure_Ioo_fh a b
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound ((hf.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma memLp_two_Ioo_of_continuousOn_fh {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have := isFiniteMeasure_Ioo_fh a b
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma intervalIntegral_eq_setIntegral_Ioo_fh {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma inner_lp_eq_intervalIntegral_fh {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo_fh hab]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma norm_clm_one_fh (A : ℝ →L[ℝ] ℝ) : ‖A‖ = |A 1| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_)
    (by simpa only [Real.norm_eq_abs, norm_one, mul_one] using A.le_opNorm (1 : ℝ))
  have hx : A x = x • A 1 := by simpa only [smul_eq_mul, mul_one] using map_smul A x (1 : ℝ)
  rw [hx, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]

private lemma norm_le_linear_comb_fh {a b L₁ L₂ : ℝ} (hL1 : 0 ≤ L₁) (hL2 : 0 ≤ L₂)
    (f g₁ g₂ : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hpt : ∀ᵐ x ∂volume.restrict (Ioo a b),
      |(f : ℝ → ℝ) x| ≤ L₁ * |(g₁ : ℝ → ℝ) x| + L₂ * |(g₂ : ℝ → ℝ) x|) :
    ‖f‖ ≤ L₁ * ‖g₁‖ + L₂ * ‖g₂‖ := by
  let a₁ : Lp ℝ 2 (volume.restrict (Ioo a b)) := (Lp.memLp g₁).abs.toLp _
  let a₂ : Lp ℝ 2 (volume.restrict (Ioo a b)) := (Lp.memLp g₂).abs.toLp _
  have h1 : ‖a₁‖ = ‖g₁‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ((Lp.memLp g₁).abs.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only [a₁]; rw [hx, Pi.abs_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have h2 : ‖a₂‖ = ‖g₂‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ((Lp.memLp g₂).abs.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only [a₂]; rw [hx, Pi.abs_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hle : ‖f‖ ≤ ‖L₁ • a₁ + L₂ • a₂‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hpt, Lp.coeFn_add (L₁ • a₁) (L₂ • a₂), Lp.coeFn_smul L₁ a₁,
      Lp.coeFn_smul L₂ a₂, (Lp.memLp g₁).abs.coeFn_toLp,
      (Lp.memLp g₂).abs.coeFn_toLp] with x hx ha hs1 hs2 ha1 ha2
    rw [ha, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul,
      ha1, ha2, Pi.abs_apply, Pi.abs_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (mul_nonneg hL1 (abs_nonneg _)) (mul_nonneg hL2 (abs_nonneg _)))]
    exact hx
  calc ‖f‖ ≤ ‖L₁ • a₁ + L₂ • a₂‖ := hle
    _ ≤ ‖L₁ • a₁‖ + ‖L₂ • a₂‖ := norm_add_le _ _
    _ = L₁ * ‖g₁‖ + L₂ * ‖g₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hL1, abs_of_nonneg hL2, h1, h2]

/-! ### Section 1: Second-Order Galerkin Energy Identity -/

private lemma ibp_galerkin_mode_neumann_fh {a b : ℝ} (hab : a < b)
    (ψ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (k : ℕ) :
    intervalSineEigenvalue a b k *
        (∫ x in a..b, (W1p.value ψ : ℝ → ℝ) x * deriv (intervalSineMode a b k) x) =
      ∫ x in a..b, (W1p.gradient ψ : ℝ → ℝ) x * deriv (deriv (intervalSineMode a b k)) x := by
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab
    (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) ψ
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab (intervalSineW1p0 hab k).2
  have htr1 : (W1p.intervalTraceL hab
      (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)).1 = 0 :=
    congrArg Prod.fst htr
  have htr2 : (W1p.intervalTraceL hab
      (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)).2 = 0 :=
    congrArg Prod.snd htr
  rw [htr1, htr2, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have h1 : (∫ x in a..b,
      W1p.intervalRepresentativeL hab
        (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
        (projIcc a b hab.le x) * (W1p.gradient ψ : ℝ → ℝ) x) =
      ∫ x in a..b, intervalSineMode a b k x * (W1p.gradient ψ : ℝ → ℝ) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_fh hab.le,
      intervalIntegral_eq_setIntegral_Ioo_fh hab.le]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab
        (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      value_intervalSineW1p0_ae hab k] with x h1 h2
    rw [← h1, h2]
  have h2 : (∫ x in a..b,
      (W1p.gradient
        (intervalSineW1p0 hab k : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : ℝ → ℝ) x *
      W1p.intervalRepresentativeL hab ψ (projIcc a b hab.le x)) =
      ∫ x in a..b, (W1p.value ψ : ℝ → ℝ) x * deriv (intervalSineMode a b k) x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_fh hab.le,
      intervalIntegral_eq_setIntegral_Ioo_fh hab.le]
    refine integral_congr_ae ?_
    filter_upwards [gradient_intervalSineW1p0_ae hab k,
      W1p.value_ae_eq_intervalRepresentativeL hab ψ] with x h1 h2
    rw [h1, ← h2, mul_comm]
  rw [h1, h2] at hibp
  have hrhs_eq :
      ∫ x in a..b, (W1p.gradient ψ : ℝ → ℝ) x * deriv (deriv (intervalSineMode a b k)) x =
      -intervalSineEigenvalue a b k *
        ∫ x in a..b, intervalSineMode a b k x * (W1p.gradient ψ : ℝ → ℝ) x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [deriv_deriv_intervalSineMode]; ring
  rw [hrhs_eq, hibp]; ring

/-- Time-integrated second-order Galerkin identity along any `IsApproxSolution1D`:
`(‖u_{n,tx}(t₂)‖² + ‖u_{n,xx}(t₂)‖²) - (‖u_{n,tx}(t₁)‖² + ‖u_{n,xx}(t₁)‖²) =
2 μ ∫_{t₁}^{t₂} ∫_a^b U_{xx}(s, x) u_{n,tx}(s, x) dx ds`. -/
theorem approx_u_h2_energy_identity {a b T μ : ℝ} (hab : a < b)
    {n : ℕ} {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {c : ℝ → Fin n → ℝ}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (happrox : IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt)
    {U : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hU_lo : ∀ᵐ s ∂volume.restrict (Ioo 0 T), Wkp.lowerOrder 1 (U s) = θ_n s)
    (hU_ha : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Wkp.derivIntervalRepresentativeL hab (U s) ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hU_hb : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Wkp.derivIntervalRepresentativeL hab (U s) ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (ht12 : t₁ ≤ t₂) :
    (‖W1p.gradient
        (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t₂) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
      ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t₂))‖ ^ 2) -
    (‖W1p.gradient
        (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c s k) t₁) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
      ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t₁))‖ ^ 2) =
    2 * μ * ∫ s in Ioo t₁ t₂, ∫ x in a..b,
      Wkp.iteratedGradient 1 (U s) x 1 *
        deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)) x := by
  have := isFiniteMeasure_Ioo_fh a b
  rcases happrox with ⟨hc, _, hode, hθ_cont, _, _, _, _⟩
  let Q : ℝ → ℝ := fun s ↦
    ∑ k : Fin n, (intervalSineEigenvalue a b k.1 * deriv (fun r ↦ c r k) s ^ 2 +
      intervalSineEigenvalue a b k.1 ^ 2 * c s k ^ 2)
  have hQ_eq : ∀ s, ‖W1p.gradient
        (intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun r ↦ c r k) s) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ ^ 2 +
      ‖Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c s))‖ ^ 2 = Q s := fun s ↦ by
    rw [norm_gradient_intervalSineGalerkinW1p0_sq,
      norm_iteratedGradient_intervalSineGalerkinWkpTwo_sq, ← Finset.sum_add_distrib]
  let rhs : ℝ → ℝ := fun s ↦
    -2 * μ * ∫ x in a..b, (W1p.gradient (θ_n s) : ℝ → ℝ) x *
      deriv (deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s))) x
  have hderiv : ∀ s ∈ Icc 0 T, HasDerivAt Q (rhs s) s := fun s hs ↦ by
    have hbase := galerkin_weighted_energy_hasDerivAt
      (fun k : Fin n ↦ intervalSineEigenvalue a b k.1)
      (fun k : Fin n ↦ intervalSineEigenvalue a b k.1 ^ 2)
      (fun k ↦ (intervalSineEigenvalue_pos hab k.1).ne') hc s
    have h2 := hbase.const_mul 2
    have hQ_fun : (fun r ↦ 2 * ((1 / 2 : ℝ) * ∑ k : Fin n,
        (intervalSineEigenvalue a b k.1 * deriv (fun q ↦ c q k) r ^ 2 +
          intervalSineEigenvalue a b k.1 ^ 2 * c r k ^ 2))) = Q := by
      ext r; dsimp only [Q]; ring
    rw [hQ_fun] at h2
    refine h2.congr_deriv ?_
    have hode_sum :
        (2 * ∑ k : Fin n, intervalSineEigenvalue a b k.1 * deriv (fun r ↦ c r k) s *
          (iteratedDeriv 2 (fun r ↦ c r k) s +
            (intervalSineEigenvalue a b k.1 ^ 2 / intervalSineEigenvalue a b k.1) * c s k)) =
        -2 * μ * ∑ k : Fin n, deriv (fun r ↦ c r k) s *
          (intervalSineEigenvalue a b k.1 * ∫ x in a..b,
            (W1p.value (θ_n s) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hlam := (intervalSineEigenvalue_pos hab k.1).ne'
      rw [show intervalSineEigenvalue a b k.1 ^ 2 / intervalSineEigenvalue a b k.1 =
        intervalSineEigenvalue a b k.1 by field_simp, hode s hs k]
      ring
    have hint_k : ∀ k : Fin n, Integrable
        (fun x ↦ deriv (fun r ↦ c r k) s * ((W1p.gradient (θ_n s) : ℝ → ℝ) x *
          deriv (deriv (intervalSineMode a b k.1)) x)) (volume.restrict (Ioo a b)) := fun k ↦ by
      have hc2 : Continuous (fun x ↦ deriv (fun r ↦ c r k) s *
          deriv (deriv (intervalSineMode a b k.1)) x) := by
        simp_rw [deriv_deriv_intervalSineMode]
        exact continuous_const.mul
          (continuous_const.mul (contDiff_intervalSineMode a b k.1).continuous)
      exact ((Lp.memLp (W1p.gradient (θ_n s))).integrable_mul
        (memLp_two_Ioo_of_continuous_fh hc2)).congr (.of_forall fun _ ↦ by
          dsimp only [Pi.mul_apply]; ring)
    rw [hode_sum]
    simp_rw [ibp_galerkin_mode_neumann_fh hab (θ_n s), ← intervalIntegral.integral_const_mul,
      intervalIntegral_eq_setIntegral_Ioo_fh hab.le]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    dsimp only [rhs]
    rw [intervalIntegral_eq_setIntegral_Ioo_fh hab.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [deriv_deriv_intervalSineGalerkinFun, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [deriv_deriv_intervalSineMode]; ring
  have hrhs_cont : ContinuousOn rhs (Icc 0 T) := by
    have hg_cont : ContinuousOn (fun s ↦ W1p.gradient (θ_n s)) (Icc 0 T) :=
      ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (p := 2)).continuous.comp_continuousOn hθ_cont).congr fun _ _ ↦ (W1p.gradientL_apply _).symm
    have hc'_cont : Continuous (fun s ↦ fun k : Fin n ↦ deriv (fun r ↦ c r k) s) :=
      continuous_pi fun k ↦ (coeff_contDiff_deriv hc k).continuous
    have hmode0 : ∀ k : Fin n, MemLp (intervalSineMode a b k.1) 2 (volume.restrict (Ioo a b)) :=
      fun k ↦ memLp_two_Ioo_of_continuous_fh (contDiff_intervalSineMode a b k.1).continuous
    have hlin0 : Continuous (fun w : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦ fun k : Fin n ↦
        ∫ x in a..b, (w : ℝ → ℝ) x * intervalSineMode a b k.1 x) := by
      refine continuous_pi fun k ↦ ((innerSL ℝ ((hmode0 k).toLp _)).continuous).congr fun w ↦ ?_
      change ⟪(hmode0 k).toLp _, w⟫_ℝ = _
      rw [inner_lp_eq_intervalIntegral_fh hab.le, intervalIntegral_eq_setIntegral_Ioo_fh hab.le,
        intervalIntegral_eq_setIntegral_Ioo_fh hab.le]
      exact integral_congr_ae ((hmode0 k).coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx, mul_comm])
    have hsum_cont : ContinuousOn (fun s ↦ -2 * μ * ∑ k : Fin n,
        (-intervalSineEigenvalue a b k.1 * deriv (fun r ↦ c r k) s) *
          ∫ x in a..b, (W1p.gradient (θ_n s) : ℝ → ℝ) x * intervalSineMode a b k.1 x)
        (Icc 0 T) :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ ↦
        (continuousOn_const.mul ((continuous_apply k).comp_continuousOn hc'_cont.continuousOn)).mul
          ((continuous_apply k).comp_continuousOn (hlin0.comp_continuousOn hg_cont)))
    refine hsum_cont.congr fun s _ ↦ ?_
    dsimp only [rhs]; congr 1
    have hint_k : ∀ k : Fin n, Integrable
        (fun x ↦ (-intervalSineEigenvalue a b k.1 * deriv (fun r ↦ c r k) s) *
          ((W1p.gradient (θ_n s) : ℝ → ℝ) x * intervalSineMode a b k.1 x))
        (volume.restrict (Ioo a b)) := fun k ↦
      ((Lp.memLp (W1p.gradient (θ_n s))).integrable_mul
        (memLp_two_Ioo_of_continuous_fh (contDiff_intervalSineMode a b k.1).continuous)).const_mul _
    simp_rw [← intervalIntegral.integral_const_mul, intervalIntegral_eq_setIntegral_Ioo_fh hab.le]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [deriv_deriv_intervalSineGalerkinFun, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsub12 : Icc t₁ t₂ ⊆ Icc 0 T := fun s hs ↦ ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht12
    (fun s hs ↦ (hderiv s (hsub12 hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s (hsub12 ⟨hs.1.le, hs.2.le⟩))
    ((hrhs_cont.mono hsub12).intervalIntegrable_of_Icc ht12)
  rw [hQ_eq t₂, hQ_eq t₁, ← hftc, intervalIntegral_eq_setIntegral_Ioo_fh ht12]
  have hrhs_neg : ∀ s, rhs s =
      (2 * μ) * -∫ x in a..b, (W1p.gradient (θ_n s) : ℝ → ℝ) x *
        deriv (deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s))) x :=
    fun s ↦ by dsimp only [rhs]; ring
  simp_rw [hrhs_neg]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hsub_oo : Ioo t₁ t₂ ⊆ Ioo 0 T := fun s hs ↦ ⟨ht₁.1.trans_lt hs.1, hs.2.trans_le ht₂.2⟩
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset hsub_oo hU_lo),
    (ae_restrict_iff' measurableSet_Ioo).mp (ae_restrict_of_ae_restrict_of_subset hsub_oo hU_ha),
    (ae_restrict_iff' measurableSet_Ioo).mp (ae_restrict_of_ae_restrict_of_subset hsub_oo hU_hb)]
    with s hlo_fn hha_fn hhb_fn hs_mem
  have hlo : Wkp.lowerOrder 1 (U s) = θ_n s := hlo_fn hs_mem
  have hha : Wkp.derivIntervalRepresentativeL hab (U s) ⟨a, left_mem_Icc.2 hab.le⟩ = 0 :=
    hha_fn hs_mem
  have hhb : Wkp.derivIntervalRepresentativeL hab (U s) ⟨b, right_mem_Icc.2 hab.le⟩ = 0 :=
    hhb_fn hs_mem
  let G : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 (U s)) (projIcc a b hab.le x)
  let V' : ℝ → ℝ := deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s))
  have hG_ac : AbsolutelyContinuousOnInterval G a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 (U s))
  have hV'_cd : ContDiff ℝ 1 V' :=
    ((contDiff_intervalSineGalerkinFun a b (fun k ↦ deriv (fun r ↦ c r k) s)).of_le
      (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).deriv'
  have hV'_ac : AbsolutelyContinuousOnInterval V' a b :=
    hV'_cd.contDiffOn.absolutelyContinuousOnInterval
  have hG_der : ∀ᵐ x, x ∈ Ι a b → HasDerivAt G (Wkp.iteratedGradient 1 (U s) x 1) x := by
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 (U s)),
      (ae_restrict_iff' measurableSet_Ioo).mp (Wkp.gradient_derivW1pL_ae (U s)),
      volume.ae_ne b] with x hdx hgrad hxb hxI
    have hx_ioo : x ∈ Ioo a b := ⟨(uIoc_of_le hab.le ▸ hxI).1,
      lt_of_le_of_ne (uIoc_of_le hab.le ▸ hxI).2 hxb⟩
    have h1 := hdx hxI; rw [hgrad hx_ioo] at h1
    exact h1
  have hV'_der : ∀ᵐ x, x ∈ Ι a b → HasDerivAt V' (deriv V' x) x :=
    Eventually.of_forall fun x _ ↦ (hV'_cd.differentiable one_ne_zero x).hasDerivAt
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hG_ac hV'_ac hG_der hV'_der
  have hGa : G a = 0 := by
    dsimp only [G]
    rw [projIcc_left hab.le, ← Wkp.derivIntervalRepresentativeL_def]
    exact hha
  have hGb : G b = 0 := by
    dsimp only [G]
    rw [projIcc_right hab.le, ← Wkp.derivIntervalRepresentativeL_def]
    exact hhb
  rw [hGa, hGb, zero_mul, zero_mul, sub_self] at hibp
  have hlhs_eq : (∫ x in a..b, (W1p.gradient (θ_n s) : ℝ → ℝ) x * deriv V' x) =
      ∫ x in a..b, G x * deriv V' x := by
    rw [intervalIntegral_eq_setIntegral_Ioo_fh hab.le,
      intervalIntegral_eq_setIntegral_Ioo_fh hab.le]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 (U s))] with
      x hx
    have hgrad_eq : W1p.gradient (Wkp.lowerOrder 1 (U s)) = W1p.gradient (θ_n s) :=
      congrArg W1p.gradient hlo
    have hgx : (W1p.gradient (θ_n s) : ℝ → ℝ) x =
        (W1p.value (Wkp.derivW1pL a b 2 (U s)) : ℝ → ℝ) x := by
      rw [Wkp.value_derivW1pL, hgrad_eq]
    rw [hgx, hx]
  rw [hlhs_eq]
  have hneg_eq : ∫ x in a..b, G x * deriv V' x =
      -∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 * V' x := by
    have : ∫ x in a..b, Wkp.iteratedGradient 1 (U s) x 1 * V' x =
        ∫ x in a..b, V' x * Wkp.iteratedGradient 1 (U s) x 1 :=
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    linarith [hibp, this]
  change -∫ x in a..b, G x * deriv V' x = _
  rw [hneg_eq, neg_neg]

/-! ### Section 2: `L²(0, T; L²(a, b))` Membership of `fisherEL` -/

private lemma continuousOn_lp_div_rep_mode_fh {a b T θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hcont : ContinuousOn θ_n (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x)
    (k : ℕ) :
    ∃ φ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)), ContinuousOn φ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (φ t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦
        -2 * (intervalSineMode a b k x /
          W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x)) := by
  have := isFiniteMeasure_Ioo_fh a b
  let r : ℝ → C(Icc a b, ℝ) := fun t ↦ W1p.intervalRepresentativeL hab (θ_n t)
  have hr_cont : ContinuousOn r (Icc 0 T) :=
    (W1p.intervalRepresentativeL hab).continuous.comp_continuousOn hcont
  let mem_t : ∀ t : ℝ, MemLp (fun x ↦ if t ∈ Icc 0 T then
      -2 * (intervalSineMode a b k x / r t (projIcc a b hab.le x)) else 0) 2
      (volume.restrict (Ioo a b)) := fun t ↦ by
    by_cases ht : t ∈ Icc 0 T
    · simp only [ht, ↓reduceIte]
      exact memLp_two_Ioo_of_continuous_fh (continuous_const.mul
        ((contDiff_intervalSineMode a b k).continuous.div
          ((r t).continuous.comp continuous_projIcc) fun x ↦
            (hθ.trans_le (hpos t ht (projIcc a b hab.le x))).ne'))
    · simp only [ht, ↓reduceIte]; exact MemLp.zero
  let φ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦ (mem_t t).toLp _
  refine ⟨φ, ?_, fun t ht ↦ ?_⟩
  · let M_mode : ℝ := Real.sqrt (2 / (b - a))
    have hM_mode : ∀ x, |intervalSineMode a b k x| ≤ M_mode := fun x ↦ by
      rw [intervalSineMode_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
    have hdiff_le : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ‖φ s - φ t‖ ≤ (2 * M_mode * Real.sqrt (b - a) / θ_hat ^ 2) * ‖r s - r t‖ := by
      intro s hs t ht
      let C : ℝ := (2 * M_mode / θ_hat ^ 2) * ‖r s - r t‖
      have hC_nn : 0 ≤ C := by positivity
      have hbound : ‖φ s - φ t‖ ≤ ‖Lp.const 2 (volume.restrict (Ioo a b)) C‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [Lp.coeFn_sub (φ s) (φ t), (mem_t s).coeFn_toLp, (mem_t t).coeFn_toLp,
          Lp.coeFn_const 2 (volume.restrict (Ioo a b)) C] with x hsub h1 h2 hc
        rw [hsub, Pi.sub_apply, h1, h2, hc, Function.const_apply]
        simp only [hs, ht, ↓reduceIte]
        set p := projIcc a b hab.le x
        have hs_pos : 0 < r s p := hθ.trans_le (hpos s hs p)
        have ht_pos : 0 < r t p := hθ.trans_le (hpos t ht p)
        have hid : -2 * (intervalSineMode a b k x / r s p) -
            (-2 * (intervalSineMode a b k x / r t p)) =
            (-2 * intervalSineMode a b k x) * ((r t p - r s p) / (r s p * r t p)) := by
          field_simp; ring
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC_nn, hid, abs_mul, abs_mul,
          abs_neg, show |(2 : ℝ)| = 2 by norm_num, abs_div, abs_of_pos (mul_pos hs_pos ht_pos)]
        have hnum : |r t p - r s p| ≤ ‖r s - r t‖ := by
          rw [abs_sub_comm]; exact ContinuousMap.norm_coe_le_norm (r s - r t) p
        have hden : θ_hat ^ 2 ≤ r s p * r t p := by nlinarith [hpos s hs p, hpos t ht p]
        calc (2 * |intervalSineMode a b k x|) * (|r t p - r s p| / (r s p * r t p))
            ≤ (2 * M_mode) * (‖r s - r t‖ / θ_hat ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hM_mode x) (by norm_num))
                (div_le_div₀ (norm_nonneg _) hnum (by positivity) hden)
                (by positivity) (by positivity)
          _ = C := by dsimp only [C]; ring
      have hconst_norm :
          ‖Lp.const 2 (volume.restrict (Ioo a b)) C‖ = C * Real.sqrt (b - a) := by
        have hsq :
            ‖Lp.const 2 (volume.restrict (Ioo a b)) C‖ ^ 2 = (C * Real.sqrt (b - a)) ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq]
          have hint :
              ∫ x in Ioo a b, ‖(Lp.const 2 (volume.restrict (Ioo a b)) C : ℝ → ℝ) x‖ ^ 2 =
              ∫ _ in Ioo a b, C ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo a b)) C] with x hx
            rw [hx, Function.const_apply, Real.norm_eq_abs, sq_abs]
          rw [hint, setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.2 hab).le]
          dsimp only [C]
          rw [mul_pow, mul_pow, Real.sq_sqrt (sub_pos.2 hab).le]; ring
        nlinarith [norm_nonneg (Lp.const 2 (volume.restrict (Ioo a b)) C),
          mul_nonneg hC_nn (Real.sqrt_nonneg (b - a))]
      rw [hconst_norm] at hbound
      exact hbound.trans_eq (by dsimp only [C]; ring)
    intro t₀ ht₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hr0 := tendsto_iff_norm_sub_tendsto_zero.mp (hr_cont t₀ ht₀)
    have hmul0 : Tendsto (fun s ↦ (2 * M_mode * Real.sqrt (b - a) / θ_hat ^ 2) * ‖r s - r t₀‖)
        (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hr0
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hmul0
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hdiff_le s hs t₀ ht₀
  · dsimp only [φ]
    filter_upwards [(mem_t t).coeFn_toLp] with x hx
    simpa only [ht, ↓reduceIte] using hx

private lemma continuousOn_mode_div_rep_sq_integral_fh {a b T θ_hat : ℝ} (hab : a < b)
    (hθ : 0 < θ_hat) {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hcont : ContinuousOn θ_n (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x)
    (k : ℕ) :
    ContinuousOn (fun t ↦ ∫ x in Ioo a b,
      (intervalSineMode a b k x /
        W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x) ^ 2) *
        (W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2) (Icc 0 T) := by
  have := isFiniteMeasure_Ioo_fh a b
  let g : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦ W1p.gradient (θ_n t)
  let r : ℝ → C(Icc a b, ℝ) := fun t ↦ W1p.intervalRepresentativeL hab (θ_n t)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).continuous.comp_continuousOn hcont).congr fun _ _ ↦ (W1p.gradientL_apply _).symm
  have hr_cont : ContinuousOn r (Icc 0 T) :=
    (W1p.intervalRepresentativeL hab).continuous.comp_continuousOn hcont
  let M_mode : ℝ := Real.sqrt (2 / (b - a))
  have hM_mode : ∀ x, |intervalSineMode a b k x| ≤ M_mode := fun x ↦ by
    rw [intervalSineMode_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  have hi_s : ∀ s ∈ Icc 0 T, Integrable (fun x ↦
      (intervalSineMode a b k x / r s (projIcc a b hab.le x) ^ 2) * (g s : ℝ → ℝ) x ^ 2)
      (volume.restrict (Ioo a b)) := fun s hs ↦ by
    have hinv : Continuous (fun x ↦ intervalSineMode a b k x / r s (projIcc a b hab.le x) ^ 2) :=
      (contDiff_intervalSineMode a b k).continuous.div
        (((r s).continuous.comp continuous_projIcc).pow 2) fun x ↦
          (pow_pos (hθ.trans_le (hpos s hs (projIcc a b hab.le x))) 2).ne'
    refine ((Lp.memLp (g s)).integrable_sq.const_mul (M_mode / θ_hat ^ 2)).mono'
      (hinv.aestronglyMeasurable.mul ((Lp.memLp (g s)).aestronglyMeasurable.pow 2)) ?_
    filter_upwards with x
    set p := projIcc a b hab.le x
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow,
      abs_of_pos (hθ.trans_le (hpos s hs p)), sq_abs]
    exact mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) (hM_mode x) (by positivity)
        (pow_le_pow_left₀ hθ.le (hpos s hs p) 2)) (sq_nonneg _)
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hdiff_le : ∀ s ∈ Icc 0 T,
      |(∫ x in Ioo a b, (intervalSineMode a b k x / r s (projIcc a b hab.le x) ^ 2) *
          (g s : ℝ → ℝ) x ^ 2) -
        ∫ x in Ioo a b, (intervalSineMode a b k x / r t₀ (projIcc a b hab.le x) ^ 2) *
          (g t₀ : ℝ → ℝ) x ^ 2| ≤
        (M_mode / θ_hat ^ 2) * (‖g s - g t₀‖ * (‖g s - g t₀‖ + 2 * ‖g t₀‖)) +
          (M_mode * (‖r s‖ + ‖r t₀‖) / θ_hat ^ 4) * ‖r s - r t₀‖ * ‖g t₀‖ ^ 2 := by
    intro s hs
    have hpt_le : ∀ᵐ x ∂volume.restrict (Ioo a b),
        |(intervalSineMode a b k x / r s (projIcc a b hab.le x) ^ 2) * (g s : ℝ → ℝ) x ^ 2 -
          (intervalSineMode a b k x / r t₀ (projIcc a b hab.le x) ^ 2) *
            (g t₀ : ℝ → ℝ) x ^ 2| ≤
        (M_mode / θ_hat ^ 2) * (|((g s - g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x| *
          |((g s + g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x|) +
          (M_mode * (‖r s‖ + ‖r t₀‖) / θ_hat ^ 4) * ‖r s - r t₀‖ * (g t₀ : ℝ → ℝ) x ^ 2 := by
      filter_upwards [Lp.coeFn_sub (g s) (g t₀), Lp.coeFn_add (g s) (g t₀)] with x hsub hadd
      set p := projIcc a b hab.le x
      have hs_pos : 0 < r s p := hθ.trans_le (hpos s hs p)
      have ht_pos : 0 < r t₀ p := hθ.trans_le (hpos t₀ ht₀ p)
      have hid : (intervalSineMode a b k x / r s p ^ 2) * (g s : ℝ → ℝ) x ^ 2 -
          (intervalSineMode a b k x / r t₀ p ^ 2) * (g t₀ : ℝ → ℝ) x ^ 2 =
          (intervalSineMode a b k x / r s p ^ 2) *
            (((g s : ℝ → ℝ) x - (g t₀ : ℝ → ℝ) x) * ((g s : ℝ → ℝ) x + (g t₀ : ℝ → ℝ) x)) +
            intervalSineMode a b k x * ((r t₀ p - r s p) * (r t₀ p + r s p) /
              (r s p ^ 2 * r t₀ p ^ 2)) * (g t₀ : ℝ → ℝ) x ^ 2 := by
        field_simp; ring
      rw [hid, hsub, hadd, Pi.sub_apply, Pi.add_apply]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_pow, abs_of_pos hs_pos, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (div_le_div₀ (by positivity) (hM_mode x) (by positivity)
            (pow_le_pow_left₀ hθ.le (hpos s hs p) 2)) (by positivity)
      · rw [abs_mul, abs_mul, abs_div, abs_mul, abs_pow, sq_abs,
          abs_of_pos (mul_pos (pow_pos hs_pos 2) (pow_pos ht_pos 2))]
        have hnum1 : |r t₀ p - r s p| ≤ ‖r s - r t₀‖ := by
          rw [abs_sub_comm]; exact ContinuousMap.norm_coe_le_norm (r s - r t₀) p
        have hnum2 : |r t₀ p + r s p| ≤ ‖r s‖ + ‖r t₀‖ :=
          (abs_add_le _ _).trans (by
            rw [add_comm]; exact add_le_add (ContinuousMap.norm_coe_le_norm (r s) p)
              (ContinuousMap.norm_coe_le_norm (r t₀) p))
        have hden : θ_hat ^ 4 ≤ r s p ^ 2 * r t₀ p ^ 2 := by
          have h1 : θ_hat ^ 2 ≤ r s p ^ 2 := pow_le_pow_left₀ hθ.le (hpos s hs p) 2
          have h2 : θ_hat ^ 2 ≤ r t₀ p ^ 2 := pow_le_pow_left₀ hθ.le (hpos t₀ ht₀ p) 2
          calc θ_hat ^ 4 = θ_hat ^ 2 * θ_hat ^ 2 := by ring
            _ ≤ r s p ^ 2 * r t₀ p ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have hfrac : |r t₀ p - r s p| * |r t₀ p + r s p| / (r s p ^ 2 * r t₀ p ^ 2) ≤
            ‖r s - r t₀‖ * (‖r s‖ + ‖r t₀‖) / θ_hat ^ 4 :=
          div_le_div₀ (by positivity) (mul_le_mul hnum1 hnum2 (abs_nonneg _) (norm_nonneg _))
            (by positivity) hden
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul (hM_mode x) hfrac (by positivity) (Real.sqrt_nonneg _))
          (sq_nonneg _)).trans_eq (by ring)
    have hi_b1 : Integrable (fun x ↦ (M_mode / θ_hat ^ 2) *
        (|((g s - g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x| *
          |((g s + g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x|))
        (volume.restrict (Ioo a b)) :=
      ((Lp.memLp (g s - g t₀)).abs.integrable_mul (Lp.memLp (g s + g t₀)).abs).const_mul _
    have hi_b2 : Integrable (fun x ↦
        (M_mode * (‖r s‖ + ‖r t₀‖) / θ_hat ^ 4) * ‖r s - r t₀‖ * (g t₀ : ℝ → ℝ) x ^ 2)
        (volume.restrict (Ioo a b)) :=
      (Lp.memLp (g t₀)).integrable_sq.const_mul _
    have hcs1 : ∫ x in Ioo a b,
        |((g s - g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x| *
          |((g s + g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x| ≤
        ‖g s - g t₀‖ * ‖g s + g t₀‖ := by
      have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (Lp.memLp (g s - g t₀)).abs (Lp.memLp (g s + g t₀)).abs
      simp only [Pi.abs_apply] at hsq
      have h1 : ∫ x in Ioo a b,
          |((g s - g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x| ^ 2 =
          ‖g s - g t₀‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq_abs])
      have h2 : ∫ x in Ioo a b,
          |((g s + g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x| ^ 2 =
          ‖g s + g t₀‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq_abs])
      rw [h1, h2] at hsq
      have hsq' : (∫ x in Ioo a b,
          |((g s - g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x| *
            |((g s + g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x|) ^ 2 ≤
          (‖g s - g t₀‖ * ‖g s + g t₀‖) ^ 2 := by
        simpa [mul_pow] using hsq
      exact (abs_le_of_sq_le_sq' hsq' (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    have hcs2 : ‖g s + g t₀‖ ≤ ‖g s - g t₀‖ + 2 * ‖g t₀‖ := by
      have hrew : g s + g t₀ = (g s - g t₀) + (2 : ℝ) • g t₀ := by rw [two_smul]; abel
      rw [hrew]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    calc |(∫ x in Ioo a b, (intervalSineMode a b k x / r s (projIcc a b hab.le x) ^ 2) *
            (g s : ℝ → ℝ) x ^ 2) -
          ∫ x in Ioo a b, (intervalSineMode a b k x / r t₀ (projIcc a b hab.le x) ^ 2) *
            (g t₀ : ℝ → ℝ) x ^ 2|
        ≤ ∫ x in Ioo a b,
            |(intervalSineMode a b k x / r s (projIcc a b hab.le x) ^ 2) * (g s : ℝ → ℝ) x ^ 2 -
              (intervalSineMode a b k x / r t₀ (projIcc a b hab.le x) ^ 2) *
                (g t₀ : ℝ → ℝ) x ^ 2| := by
          rw [← integral_sub (hi_s s hs) (hi_s t₀ ht₀)]; exact abs_integral_le_integral_abs
      _ ≤ ∫ x in Ioo a b,
            ((M_mode / θ_hat ^ 2) *
              (|((g s - g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x| *
                |((g s + g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x|) +
              (M_mode * (‖r s‖ + ‖r t₀‖) / θ_hat ^ 4) * ‖r s - r t₀‖ *
                (g t₀ : ℝ → ℝ) x ^ 2) :=
          integral_mono_ae ((hi_s s hs).sub (hi_s t₀ ht₀)).norm (hi_b1.add hi_b2) hpt_le
      _ = (M_mode / θ_hat ^ 2) * (∫ x in Ioo a b,
            |((g s - g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x| *
              |((g s + g t₀ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x|) +
            (M_mode * (‖r s‖ + ‖r t₀‖) / θ_hat ^ 4) * ‖r s - r t₀‖ * ‖g t₀‖ ^ 2 := by
          rw [integral_add hi_b1 hi_b2, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul, ← Lp.integral_norm_sq_eq_norm_sq]
          simp [Real.norm_eq_abs, sq_abs]
      _ ≤ (M_mode / θ_hat ^ 2) * (‖g s - g t₀‖ * (‖g s - g t₀‖ + 2 * ‖g t₀‖)) +
            (M_mode * (‖r s‖ + ‖r t₀‖) / θ_hat ^ 4) * ‖r s - r t₀‖ * ‖g t₀‖ ^ 2 := by
          gcongr
          exact hcs1.trans (mul_le_mul_of_nonneg_left hcs2 (norm_nonneg _))
  have hg0 := tendsto_iff_norm_sub_tendsto_zero.mp (hg_cont t₀ ht₀)
  have hr0 := tendsto_iff_norm_sub_tendsto_zero.mp (hr_cont t₀ ht₀)
  have hr_norm : Tendsto (fun s ↦ ‖r s‖) (𝓝[Icc 0 T] t₀) (𝓝 ‖r t₀‖) := (hr_cont t₀ ht₀).norm
  have h_tend0 : Tendsto (fun s ↦
      (M_mode / θ_hat ^ 2) * (‖g s - g t₀‖ * (‖g s - g t₀‖ + 2 * ‖g t₀‖)) +
        (M_mode * (‖r s‖ + ‖r t₀‖) / θ_hat ^ 4) * ‖r s - r t₀‖ * ‖g t₀‖ ^ 2)
      (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    convert (tendsto_const_nhds.mul (hg0.mul (hg0.add tendsto_const_nhds))).add
      ((((tendsto_const_nhds.mul (hr_norm.add tendsto_const_nhds)).div_const (θ_hat ^ 4)).mul
        hr0).mul tendsto_const_nhds) using 2
    ring
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h_tend0
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hdiff_le s hs

/-- `L²(0, T; L²(a, b))` membership of the Euler–Lagrange first variation `fisherEL` along an
approximate heat solution `θ_n` lifted to `U(t) ∈ H²(a, b)`. -/
lemma fisherEL_approx_memLp {a b T θ_hat : ℝ} (hab : a < b) (hθ : 0 < θ_hat)
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hsol : IsIntervalNeumannHeatSol a b T 1 θ₀ f θ_n θ_nt)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x)
    (U : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hU_spec : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Wkp.lowerOrder 1 (U t) = θ_n t ∧
      (fun x ↦ Wkp.iteratedGradient 1 (U t) x 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ -(f t - 1 • θ_nt t) x) ∧
      Wkp.derivIntervalRepresentativeL hab (U t) ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
      Wkp.derivIntervalRepresentativeL hab (U t) ⟨b, right_mem_Icc.2 hab.le⟩ = 0 ∧
      ‖Wkp.iteratedGradient 1 (U t)‖ = ‖f t - 1 • θ_nt t‖)
    (E : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hE_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∃ hpos_U : ∀ x : Icc a b,
        θ_hat ≤ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U t)) x,
        E t = fisherEL hab hθ (U t) hpos_U) :
    MemLp E 2 (volume.restrict (Ioo 0 T)) := by
  have := isFiniteMeasure_Ioo_fh a b
  have := isFiniteMeasure_Ioo_fh 0 T
  let B := intervalSineHilbertBasis hab
  have hmeas : AEStronglyMeasurable E (volume.restrict (Ioo 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ ?_)
      (.of_forall fun t ↦ ((B.hasSum_repr (E t)).congr_fun fun k ↦ by
        rw [B.repr_apply_apply, real_inner_comm]).tendsto_sum_nat)
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ ?_
    refine AEStronglyMeasurable.smul_const ?_ (B k)
    obtain ⟨φ_k, hφ_cont, hφ_ae⟩ := continuousOn_lp_div_rep_mode_fh hab hθ hsol.1 hpos k
    let G_k : ℝ → ℝ := fun t ↦ ⟪φ_k t, θ_nt t - f t⟫_ℝ + ∫ x in Ioo a b,
      (intervalSineMode a b k x /
        W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x) ^ 2) *
        (W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2
    have hf_mem : MemLp f 2 (volume.restrict (Ioo 0 T)) :=
      memLp_two_Ioo_of_continuousOn_fh hf_cont
    have hφ_am : AEStronglyMeasurable φ_k (volume.restrict (Ioo 0 T)) :=
      (hφ_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self
    have hdiff_am : AEStronglyMeasurable (fun t ↦ θ_nt t - f t) (volume.restrict (Ioo 0 T)) :=
      (hsol.2.2.1.sub hf_mem).aestronglyMeasurable
    have hG2_cont := continuousOn_mode_div_rep_sq_integral_fh hab hθ hsol.1 hpos k
    have hG_am : AEStronglyMeasurable G_k (volume.restrict (Ioo 0 T)) :=
      (hφ_am.inner hdiff_am).add
        ((hG2_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)
    refine hG_am.congr ?_
    filter_upwards [hE_ae, hU_spec, ae_restrict_mem measurableSet_Ioo] with
      t ⟨hpos_U, hEt⟩ ⟨hlo, hUd2, _, _, _⟩ ht_oo
    have ht_mem : t ∈ Icc 0 T := Ioo_subset_Icc_self ht_oo
    dsimp only [G_k]
    rw [hEt, inner_lp_eq_intervalIntegral_fh hab.le, intervalIntegral_eq_setIntegral_Ioo_fh hab.le,
      real_inner_comm, inner_lp_eq_intervalIntegral_fh hab.le,
      intervalIntegral_eq_setIntegral_Ioo_fh hab.le]
    have hi1 : Integrable (fun x ↦ (-2 * (intervalSineMode a b k x /
        W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x))) *
        ((θ_nt t - f t : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x)
        (volume.restrict (Ioo a b)) :=
      ((Lp.memLp (φ_k t)).ae_eq (hφ_ae t ht_mem)).integrable_mul (Lp.memLp (θ_nt t - f t))
    have hi2 : Integrable (fun x ↦ (intervalSineMode a b k x /
        W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x) ^ 2) *
        (W1p.gradient (θ_n t) : ℝ → ℝ) x ^ 2) (volume.restrict (Ioo a b)) := by
      have hinv : Continuous (fun x ↦ intervalSineMode a b k x /
          W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x) ^ 2) :=
        (contDiff_intervalSineMode a b k).continuous.div
          (((W1p.intervalRepresentativeL hab (θ_n t)).continuous.comp continuous_projIcc).pow 2)
          fun x ↦ (pow_pos (hθ.trans_le (hpos t ht_mem (projIcc a b hab.le x))) 2).ne'
      have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |intervalSineMode a b k x| ≤ M :=
        ⟨Real.sqrt (2 / (b - a)), Real.sqrt_nonneg _, fun x ↦ by
          rw [intervalSineMode_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)⟩
      obtain ⟨M, hM_nn, hMx⟩ := hM
      refine ((Lp.memLp (W1p.gradient (θ_n t))).integrable_sq.const_mul (M / θ_hat ^ 2)).mono'
        (hinv.aestronglyMeasurable.mul
          ((Lp.memLp (W1p.gradient (θ_n t))).aestronglyMeasurable.pow 2)) ?_
      filter_upwards with x
      set p := projIcc a b hab.le x
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow,
        abs_of_pos (hθ.trans_le (hpos t ht_mem p)), sq_abs]
      exact mul_le_mul_of_nonneg_right (div_le_div₀ hM_nn (hMx x) (by positivity)
        (pow_le_pow_left₀ hθ.le (hpos t ht_mem p) 2)) (sq_nonneg _)
    have h1_eq : (∫ x in Ioo a b, (φ_k t : ℝ → ℝ) x *
        ((θ_nt t - f t : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x) =
        ∫ x in Ioo a b, (-2 * (intervalSineMode a b k x /
          W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x))) *
          ((θ_nt t - f t : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x :=
      integral_congr_ae ((hφ_ae t ht_mem).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [h1_eq, ← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_intervalSineHilbertBasis hab k,
      fisherEL_ae hab hθ (U t) hpos_U, hUd2, Lp.coeFn_sub (θ_nt t) (f t),
      Lp.coeFn_sub (f t) (θ_nt t),
      W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 (U t))] with
      x hBk hEL hUd2x hsubx hsubx2 hGx
    have hrep_eq : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U t)) =
        W1p.intervalRepresentativeL hab (θ_n t) :=
      congrArg (W1p.intervalRepresentativeL hab) hlo
    have hgrad_eq : W1p.gradient (Wkp.lowerOrder 1 (U t)) = W1p.gradient (θ_n t) :=
      congrArg W1p.gradient hlo
    rw [hBk, hEL, hsubx, Pi.sub_apply, hUd2x, one_smul, hsubx2, Pi.sub_apply,
      Wkp.derivIntervalRepresentativeL_def, ← hGx, Wkp.value_derivW1pL, hrep_eq, hgrad_eq]
    have hF0 : W1p.intervalRepresentativeL hab (θ_n t) (projIcc a b hab.le x) ≠ 0 :=
      (hθ.trans_le (hpos t ht_mem (projIcc a b hab.le x))).ne'
    field_simp; ring
  have hgrad_bd : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ t ∈ Icc 0 T, ‖W1p.gradient (θ_n t)‖ ≤ M_g := by
    have hg_cont : ContinuousOn (fun t ↦ ‖W1p.gradient (θ_n t)‖) (Icc 0 T) :=
      ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (p := 2)).continuous.norm.comp_continuousOn hsol.1).congr fun _ _ ↦
        congrArg norm (W1p.gradientL_apply _).symm
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    exact ⟨max M 0, le_max_right _ _, fun t ht ↦
      (le_abs_self _).trans ((hM t ht).trans (le_max_left _ _))⟩
  obtain ⟨M_g, _, hMg⟩ := hgrad_bd
  let C_sob : ℝ := sobolevIntervalConst (b - a)
  let A : ℝ := (C_sob / θ_hat ^ 2) * M_g ^ 2
  let B : ℝ := 2 / θ_hat + (C_sob / θ_hat ^ 2) * M_g
  have hf_mem : MemLp f 2 (volume.restrict (Ioo 0 T)) :=
    memLp_two_Ioo_of_continuousOn_fh hf_cont
  have hbound_mem : MemLp (fun t ↦ A + B * ‖f t - θ_nt t‖) 2 (volume.restrict (Ioo 0 T)) :=
    (memLp_const A).add ((hf_mem.sub hsol.2.2.1).norm.const_mul B)
  refine hbound_mem.mono' hmeas ?_
  filter_upwards [hE_ae, hU_spec, ae_restrict_mem measurableSet_Ioo] with
    t ⟨hpos_U, hEt⟩ ⟨hlo, _, _, _, hnorm⟩ ht_oo
  have ht_mem : t ∈ Icc 0 T := Ioo_subset_Icc_self ht_oo
  rw [hEt]
  have hU_deriv_norm : ‖Wkp.derivW1pL a b 2 (U t)‖ ≤ M_g + ‖f t - θ_nt t‖ := by
    have hsq : ‖Wkp.derivW1pL a b 2 (U t)‖ ^ 2 =
        ‖W1p.gradient (θ_n t)‖ ^ 2 + ‖Wkp.iteratedGradient 1 (U t)‖ ^ 2 := by
      have hgrad_eq : W1p.gradient (Wkp.lowerOrder 1 (U t)) = W1p.gradient (θ_n t) :=
        congrArg W1p.gradient hlo
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, Wkp.value_derivW1pL, hgrad_eq]
      congr 1
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ((Wkp.gradient_derivW1pL_ae (U t)).mono fun x hx ↦ ?_)
      dsimp only; rw [hx, Real.norm_eq_abs, norm_clm_one_fh]
    rw [hnorm, one_smul] at hsq
    have hsum_le : ‖Wkp.derivW1pL a b 2 (U t)‖ ^ 2 ≤ (M_g + ‖f t - θ_nt t‖) ^ 2 := by
      have h1 : ‖W1p.gradient (θ_n t)‖ ^ 2 ≤ M_g ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hMg t ht_mem) 2
      have h2 : 0 ≤ 2 * M_g * ‖f t - θ_nt t‖ := by positivity
      linarith
    exact (abs_le_of_sq_le_sq' hsum_le (by positivity)).2
  have hG_sup : ∀ x : Icc a b,
      |Wkp.derivIntervalRepresentativeL hab (U t) x| ≤ C_sob * (M_g + ‖f t - θ_nt t‖) :=
    fun x ↦ by
      rw [Wkp.derivIntervalRepresentativeL_def]
      exact (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab
        (Wkp.derivW1pL a b 2 (U t)) x).trans
        (mul_le_mul_of_nonneg_left hU_deriv_norm (sobolevIntervalConst_nonneg _))
  have hnorm_E : ‖fisherEL hab hθ (U t) hpos_U‖ ≤
      (2 / θ_hat) * ‖Wkp.iteratedGradient 1 (U t)‖ +
      (C_sob / θ_hat ^ 2) * (M_g + ‖f t - θ_nt t‖) * M_g := by
    have hpt_E : ∀ᵐ x ∂volume.restrict (Ioo a b),
        |(fisherEL hab hθ (U t) hpos_U : ℝ → ℝ) x| ≤
          (2 / θ_hat) * |Wkp.iteratedGradient 1 (U t) x 1| +
          (C_sob / θ_hat ^ 2) * (M_g + ‖f t - θ_nt t‖) *
            |(W1p.gradient (θ_n t) : ℝ → ℝ) x| := by
      filter_upwards [fisherEL_ae hab hθ (U t) hpos_U,
        W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 (U t))] with x hEL hGx
      rw [hEL]
      set p := projIcc a b hab.le x
      have hx_pos : 0 < W1p.intervalRepresentativeL hab (θ_n t) p := hθ.trans_le (hpos t ht_mem p)
      have heq_lo : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U t)) p =
          W1p.intervalRepresentativeL hab (θ_n t) p :=
        congrFun (congrArg DFunLike.coe (congrArg (W1p.intervalRepresentativeL hab) hlo)) p
      have hid : -2 * (Wkp.iteratedGradient 1 (U t) x 1 /
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U t)) p -
          Wkp.derivIntervalRepresentativeL hab (U t) p ^ 2 /
            (2 * W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (U t)) p ^ 2)) =
          -(2 / W1p.intervalRepresentativeL hab (θ_n t) p) * Wkp.iteratedGradient 1 (U t) x 1 +
          (Wkp.derivIntervalRepresentativeL hab (U t) p ^ 2 /
            W1p.intervalRepresentativeL hab (θ_n t) p ^ 2) := by
        rw [heq_lo]; have h0 := hx_pos.ne'; field_simp; ring
      rw [hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hx_pos]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) hθ (hpos t ht_mem p)) (abs_nonneg _)
      · have hC_nn : 0 ≤ C_sob := sobolevIntervalConst_nonneg _
        rw [abs_div, abs_pow, abs_pow, abs_of_pos hx_pos]
        have hgrad_eq : W1p.gradient (Wkp.lowerOrder 1 (U t)) = W1p.gradient (θ_n t) :=
          congrArg W1p.gradient hlo
        have hG_eq : |Wkp.derivIntervalRepresentativeL hab (U t) p| =
            |(W1p.gradient (θ_n t) : ℝ → ℝ) x| := by
          rw [Wkp.derivIntervalRepresentativeL_def, ← hGx, Wkp.value_derivW1pL, hgrad_eq]
        have hnum_le : |Wkp.derivIntervalRepresentativeL hab (U t) p| ^ 2 ≤
            (C_sob * (M_g + ‖f t - θ_nt t‖)) * |(W1p.gradient (θ_n t) : ℝ → ℝ) x| := by
          rw [sq, ← hG_eq]
          exact mul_le_mul_of_nonneg_right (hG_sup p) (abs_nonneg _)
        have hdiv_le : |Wkp.derivIntervalRepresentativeL hab (U t) p| ^ 2 /
            W1p.intervalRepresentativeL hab (θ_n t) p ^ 2 ≤
            (C_sob * (M_g + ‖f t - θ_nt t‖) * |(W1p.gradient (θ_n t) : ℝ → ℝ) x|) / θ_hat ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (by positivity)
            (pow_le_pow_left₀ hθ.le (hpos t ht_mem p) 2)
        refine hdiv_le.trans_eq ?_
        ring
    have hU_mem : MemLp (fun x ↦ Wkp.iteratedGradient 1 (U t) x 1) 2
        (volume.restrict (Ioo a b)) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_memLp' (Lp.memLp (Wkp.iteratedGradient 1 (U t)))
    let g1 : Lp ℝ 2 (volume.restrict (Ioo a b)) := hU_mem.toLp _
    let g2 : Lp ℝ 2 (volume.restrict (Ioo a b)) := W1p.gradient (θ_n t)
    have hg1_norm : ‖g1‖ = ‖Wkp.iteratedGradient 1 (U t)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae (hU_mem.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only [g1]; rw [hx, norm_clm_one_fh, Real.norm_eq_abs]
    let c₁ : ℝ := 2 / θ_hat
    let c₂ : ℝ := (C_sob / θ_hat ^ 2) * (M_g + ‖f t - θ_nt t‖)
    have hc1_nn : 0 ≤ c₁ := by positivity
    have hc2_nn : 0 ≤ c₂ := by have := sobolevIntervalConst_nonneg (b - a); positivity
    have hpt_abs : ∀ᵐ x ∂volume.restrict (Ioo a b),
        |(fisherEL hab hθ (U t) hpos_U : ℝ → ℝ) x| ≤
          c₁ * |(g1 : ℝ → ℝ) x| + c₂ * |(g2 : ℝ → ℝ) x| := by
      filter_upwards [hpt_E, hU_mem.coeFn_toLp] with x hx hg1x
      dsimp only [g1, g2, c₁, c₂]; rwa [hg1x]
    have hnorm_sum := norm_le_linear_comb_fh hc1_nn hc2_nn
      (fisherEL hab hθ (U t) hpos_U) g1 g2 hpt_abs
    rw [hg1_norm] at hnorm_sum
    exact hnorm_sum.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hMg t ht_mem) hc2_nn))
  rw [hnorm, one_smul] at hnorm_E
  exact hnorm_E.trans (le_of_eq (by dsimp only [A, B]; ring))

end Papers.arxiv_2303_12522
