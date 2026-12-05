module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MagneticSchrodinger.FormOperator
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Low-Energy Spectral Projections, Unitary Dynamics, Thermal Semigroups, and Operator Jensen

This module develops the Hilbert-space spectral and convex-analytic foundations for low-energy
locality bounds in Lean with standard axioms, supporting both unbounded continuum operators and
bounded single-particle and many-body lattice operators.

## Main declarations

* **Low-energy spectral projections** (`lowEnergyProj`):
  * `lowEnergyProj`, `lowEnergyProj_def`, `isSelfAdjoint_lowEnergyProj`, `lowEnergyProj_comp_self`,
    `lowEnergyProj_apply_self`, `norm_lowEnergyProj_apply_le`, `inner_lowEnergyProj_self`,
    `re_inner_lowEnergyProj_self`.
  * `lowEnergyProj_apply_of_eigenstate`, `lowEnergyProj_ne_zero_of_re_inner_lt`: eigenstate
    indicator action and Rayleigh-quotient criterion for nontrivial low-energy projection.
  * `realSpectralPVM_proj_Iio_zero`, `lowEnergyProj_eq_proj_Icc`, `lowEnergyProj_mem_domain`,
    `re_inner_apply_lowEnergyProj_nonneg`, `re_inner_apply_lowEnergyProj_le`,
    `im_inner_apply_lowEnergyProj_eq_zero`, `norm_inner_apply_lowEnergyProj_le`,
    `norm_apply_lowEnergyProj_le`, `exists_formPreimage_lowEnergyProj`: spectral support on
    `[0, ∞)`, automatic domain membership, energy bounds, and Kato form-operator lifting.
* **Unitary Schrödinger evolution and Heisenberg observables** (`timeEvolution`, `heisenbergObs`):
  * `timeEvolution`, `timeEvolution_def`, `timeEvolution_zero`, `timeEvolution_add`,
    `norm_timeEvolution_apply`, `inner_timeEvolution_apply`, `adjoint_timeEvolution`,
    `commute_timeEvolution_lowEnergyProj`.
  * `heisenbergObs`, `heisenbergObs_def`, `heisenbergObs_apply`,
    `inner_lowEnergyProj_heisenbergObs_eq`.
  * `timeEvolution_lowEnergyProj_mem_domain`, `hasDerivAt_timeEvolution_lowEnergyProj`,
    `hasDerivAt_inner_timeEvolution_lowEnergyProj`: norm differentiability and Ehrenfest theorem
    on the low-energy subspace.
* **Thermal contraction semigroup** (`thermalSemigroup`):
  * `expNegClampedBBF`, `thermalSemigroup`, `thermalSemigroup_zero`, `thermalSemigroup_add`,
    `isSelfAdjoint_thermalSemigroup`, `norm_thermalSemigroup_le_one`,
    `thermalSemigroup_eq_cfc_of_bounded`, `hasDerivAt_thermalSemigroup_bounded`,
    `thermalSemigroup_mem_domain`, `hasDerivAt_thermalSemigroup`.
* **Operator Jensen inequalities, multiplier power interpolation, and concave maximization**:
  * `rpow_integral_le_integral_rpow`, `integrable_pow_sub_of_integrable_pow`,
    `integral_pow_sub_le_rpow_integral_pow`: probability-measure Jensen and finite-measure
    integer-power moment interpolation.
  * `re_inner_pow_ge_pow_re_inner`, `re_inner_pow_sub_le`, `re_inner_pow_sub_le_of_mul_le`:
    bounded positive self-adjoint operator Jensen and power interpolation.
  * `mem_mulRealLp_domain_pow_sub`, `norm_sq_mulRealLp_pow_sub_le`,
    `norm_sq_mulRealLp_pow_sub_le_of_mul_le`, `norm_mulRealLp_pow_sub_le_of_mul_le`: unbounded
    real-multiplier power interpolation.
  * `sum_rpow_lowEnergy_le`, `sum_rpow_lowEnergy_eq_of_const`,
    `sqrt_mul_rpow_div_eq`, `sqrt_div_mul_rpow_div_eq`: concave sum maximization and
    butterfly-velocity prefactor exponent identities.
* **Concrete non-vacuity witnesses**: `exists_unbounded_lowEnergy_witness`.

## Source correspondence

Corresponds to `main.tex`:
* Section 2.1: low-energy projector,
  operator Jensen moment bounds, Ehrenfest derivative, and prefactor identities.
* Section 3: bounded positive operator power interpolation.
* Section 4: concave finite-sum maximization over
  single-particle energies.
* Appendix A: thermal contraction semigroup `e^{-\beta H}` and its
  `\beta`-derivative.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LinearPMap

namespace Papers.arxiv_2310_02856

/-! ### 1. Low-Energy Spectral Projections -/

section LowEnergyProj

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Orthogonal spectral projection `ℙ_ε = 1_{(-∞, ε]}(H)` onto states of energy at most `ε` for a
self-adjoint operator `H : ℋ →ₗ.[ℂ] ℋ`. -/
def lowEnergyProj (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) : ℋ →L[ℂ] ℋ :=
  (H.realSpectralPVM hH).proj (Set.Iic ε) measurableSet_Iic

/-- Definitional unfolding of `lowEnergyProj`. -/
theorem lowEnergyProj_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) :
    lowEnergyProj H hH ε = (H.realSpectralPVM hH).proj (Set.Iic ε) measurableSet_Iic := (rfl)

/-- Every low-energy spectral projection is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_lowEnergyProj (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) :
    IsSelfAdjoint (lowEnergyProj H hH ε) :=
  (H.realSpectralPVM hH).isSelfAdjoint_proj (Set.Iic ε) measurableSet_Iic

/-- Idempotence of `lowEnergyProj` under operator composition. -/
@[simp]
theorem lowEnergyProj_comp_self (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) :
    (lowEnergyProj H hH ε).comp (lowEnergyProj H hH ε) = lowEnergyProj H hH ε :=
  (H.realSpectralPVM hH).proj_idem (Set.Iic ε) measurableSet_Iic

/-- Idempotence of `lowEnergyProj` applied to a vector. -/
@[simp]
theorem lowEnergyProj_apply_self (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) (ψ : ℋ) :
    lowEnergyProj H hH ε (lowEnergyProj H hH ε ψ) = lowEnergyProj H hH ε ψ :=
  (H.realSpectralPVM hH).proj_apply_proj (Set.Iic ε) measurableSet_Iic ψ

/-- `lowEnergyProj` is a norm contraction on vectors. -/
theorem norm_lowEnergyProj_apply_le (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) (ψ : ℋ) :
    ‖lowEnergyProj H hH ε ψ‖ ≤ ‖ψ‖ :=
  (H.realSpectralPVM hH).norm_proj_apply_le (Set.Iic ε) measurableSet_Iic ψ

/-- Expectation value of `lowEnergyProj` in `ψ` equals `‖lowEnergyProj H hH ε ψ‖ ^ 2` in `ℂ`. -/
theorem inner_lowEnergyProj_self (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) (ψ : ℋ) :
    ⟪ψ, lowEnergyProj H hH ε ψ⟫_ℂ = ((‖lowEnergyProj H hH ε ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [lowEnergyProj_def, (H.realSpectralPVM hH).inner_proj_eq_inner_proj_proj,
    inner_self_eq_norm_sq_to_K]
  simp

/-- Real part of `⟪ψ, lowEnergyProj H hH ε ψ⟫_ℂ` equals `‖lowEnergyProj H hH ε ψ‖ ^ 2`. -/
theorem re_inner_lowEnergyProj_self (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) (ψ : ℋ) :
    (⟪ψ, lowEnergyProj H hH ε ψ⟫_ℂ).re = ‖lowEnergyProj H hH ε ψ‖ ^ 2 := by
  rw [inner_lowEnergyProj_self, Complex.ofReal_re]

private lemma integrable_id_realSpectralPVM_diag {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (u : H.domain) : Integrable (fun t : ℝ ↦ t) ((H.realSpectralPVM hH).diag (u : ℋ)) := by
  have hsq := (H.mem_domain_iff_integrable_sq_realSpectralPVM hH (u : ℋ)).mp u.2
  refine ((integrable_const (1 : ℝ)).add hsq).mono' measurable_id.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_abs t, sq_nonneg (|t| - 1)]

/-- Exact action of `lowEnergyProj` on an eigenstate `H ψ = E • ψ`: it acts as the indicator of
`E ≤ ε`. -/
theorem lowEnergyProj_apply_of_eigenstate {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H) (ε E : ℝ)
    (ψ : H.domain) (hψ : H ψ = (E : ℂ) • (ψ : ℋ)) :
    lowEnergyProj H hH ε (ψ : ℋ) = if E ≤ ε then (ψ : ℋ) else 0 := by
  set P := H.realSpectralPVM hH
  have hint_sq : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag (ψ : ℋ)) :=
    (H.mem_domain_iff_integrable_sq_realSpectralPVM hH (ψ : ℋ)).mp ψ.2
  have hint_lin : Integrable (fun t : ℝ ↦ t) (P.diag (ψ : ℋ)) :=
    integrable_id_realSpectralPVM_diag hH ψ
  have hint_sub : Integrable (fun t : ℝ ↦ (t - E) ^ 2) (P.diag (ψ : ℋ)) := by
    have heq : (fun t : ℝ ↦ (t - E) ^ 2) = fun t : ℝ ↦ t ^ 2 - 2 * E * t + E ^ 2 := by ext t; ring
    rw [heq]
    exact (hint_sq.sub (hint_lin.const_mul (2 * E))).add (integrable_const (E ^ 2))
  have hinner_re : ∫ t : ℝ, t ∂(P.diag (ψ : ℋ)) = E * ‖(ψ : ℋ)‖ ^ 2 := by
    have hre := congrArg Complex.re (H.inner_self_apply_eq_integral_realSpectralPVM hH ψ)
    rw [integral_complex_ofReal, Complex.ofReal_re, hψ, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    rw [← hre]
    congr 1
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ψ : ℋ)).symm
  have hnorm_sq : ∫ t : ℝ, t ^ 2 ∂(P.diag (ψ : ℋ)) = E ^ 2 * ‖(ψ : ℋ)‖ ^ 2 := by
    rw [← H.norm_sq_apply_eq_integral_realSpectralPVM hH ψ, hψ, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hint_zero : ∫ t : ℝ, (t - E) ^ 2 ∂(P.diag (ψ : ℋ)) = 0 := by
    calc ∫ t : ℝ, (t - E) ^ 2 ∂(P.diag (ψ : ℋ))
        = ∫ t : ℝ, ((t ^ 2 - 2 * E * t) + E ^ 2) ∂(P.diag (ψ : ℋ)) :=
          integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
      _ = ∫ t : ℝ, (t ^ 2 - 2 * E * t) ∂(P.diag (ψ : ℋ)) + ∫ _ : ℝ, E ^ 2 ∂(P.diag (ψ : ℋ)) :=
          integral_add (hint_sq.sub (hint_lin.const_mul (2 * E))) (integrable_const (E ^ 2))
      _ = (∫ t : ℝ, t ^ 2 ∂(P.diag (ψ : ℋ)) - ∫ t : ℝ, 2 * E * t ∂(P.diag (ψ : ℋ))) +
            ∫ _ : ℝ, E ^ 2 ∂(P.diag (ψ : ℋ)) := by
          rw [integral_sub hint_sq (hint_lin.const_mul (2 * E))]
      _ = 0 := by
          rw [integral_const_mul, integral_const, smul_eq_mul, P.diag_real_univ, hnorm_sq,
            hinner_re]
          ring
  have hae : ∀ᵐ t ∂(P.diag (ψ : ℋ)), t = E := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sub).mp hint_zero
    filter_upwards [h0] with t ht
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ht)
  have hcompl0 : P.diag (ψ : ℋ) ({E} : Set ℝ)ᶜ = 0 := mem_ae_iff.mpr hae
  by_cases hE : E ≤ ε
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hE), lowEnergyProj_def]
    refine (P.proj_apply_eq_self_iff_diag_compl_eq_zero measurableSet_Iic (ψ : ℋ)).mpr ?_
    have hsub : (Set.Iic ε)ᶜ ⊆ ({E} : Set ℝ)ᶜ := fun t ht htE ↦
      ht (by simpa [mem_singleton_iff.mp htE] using hE)
    exact measure_mono_null hsub hcompl0
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hE h), lowEnergyProj_def]
    refine (P.diag_apply_eq_zero_iff measurableSet_Iic (ψ : ℋ)).mp ?_
    have hsub : Set.Iic ε ⊆ ({E} : Set ℝ)ᶜ := fun t ht htE ↦
      hE (by simpa [mem_singleton_iff.mp htE] using ht)
    exact measure_mono_null hsub hcompl0

/-- Variational criterion for nontrivial low-energy projection: if `H` is self-adjoint and
`u : H.domain` satisfies `Re ⟪u, H u⟫ < ε * ‖u‖ ^ 2`, then `lowEnergyProj H hH ε u ≠ 0` (and is
fixed by `lowEnergyProj H hH ε`). -/
theorem lowEnergyProj_ne_zero_of_re_inner_lt {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {ε : ℝ} (u : H.domain) (hlt : (⟪(u : ℋ), H u⟫_ℂ).re < ε * ‖(u : ℋ)‖ ^ 2) :
    lowEnergyProj H hH ε (u : ℋ) ≠ 0 := by
  intro h0
  set P := H.realSpectralPVM hH
  have hdiag0 : P.diag (u : ℋ) (Set.Iic ε) = 0 :=
    (P.diag_apply_eq_zero_iff measurableSet_Iic (u : ℋ)).mpr h0
  have hae : ∀ᵐ t ∂(P.diag (u : ℋ)), ε ≤ t :=
    ae_iff.mpr (measure_mono_null (fun _ ht ↦ (not_le.mp ht).le) hdiag0)
  have hle : ε * ‖(u : ℋ)‖ ^ 2 ≤ (⟪(u : ℋ), H u⟫_ℂ).re := by
    rw [H.inner_self_apply_eq_integral_realSpectralPVM hH u, integral_complex_ofReal,
      Complex.ofReal_re]
    calc ε * ‖(u : ℋ)‖ ^ 2
        = ∫ _ : ℝ, ε ∂(P.diag (u : ℋ)) := by
          rw [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm]
      _ ≤ ∫ t : ℝ, t ∂(P.diag (u : ℋ)) :=
          integral_mono_ae (integrable_const ε) (integrable_id_realSpectralPVM_diag hH u) hae
  exact not_lt_of_ge hle hlt

/-- Spectral support of a nonnegative self-adjoint operator lies in `[0, ∞)`: its spectral
projection onto `(-∞, 0)` vanishes. -/
theorem realSpectralPVM_proj_Iio_zero {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) :
    (H.realSpectralPVM hH).proj (Set.Iio 0) measurableSet_Iio = 0 := by
  refine H.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hH measurableSet_Iio ?_
  rw [Set.disjoint_left]
  intro μ (hμ : μ < 0) hspec
  have hres : (μ : ℂ) ∈ H.resolventSet := by
    refine hH.mem_resolventSet_of_norm_le (c := -μ) (neg_pos.mpr hμ) fun x ↦ ?_
    rw [norm_sub_rev]
    have hb := hH0.mul_norm_le_norm_sub_smul μ x
    rw [zero_sub] at hb
    exact hb
  exact (H.mem_spectrum_iff (μ : ℂ)).mp hspec hres

/-- For a nonnegative self-adjoint operator `H` and `0 ≤ ε`, `lowEnergyProj H hH ε` coincides with
the spectral projection onto `[0, ε]`. -/
theorem lowEnergyProj_eq_proj_Icc {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {ε : ℝ} (hε : 0 ≤ ε) :
    lowEnergyProj H hH ε = (H.realSpectralPVM hH).proj (Set.Icc 0 ε) measurableSet_Icc := by
  have hunion : Set.Iic ε = Set.Iio 0 ∪ Set.Icc 0 ε := by
    ext t; simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
    exact ⟨fun ht ↦ (lt_or_ge t 0).imp id fun hge ↦ ⟨hge, ht⟩,
      fun h ↦ h.elim (fun hlt ↦ hlt.le.trans hε) And.right⟩
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 ε) :=
    Set.disjoint_left.mpr fun _ ht1 ht2 ↦ not_le.mpr ht1 ht2.1
  rw [lowEnergyProj_def,
    (H.realSpectralPVM hH).proj_congr hunion measurableSet_Iic
      (measurableSet_Iio.union measurableSet_Icc),
    (H.realSpectralPVM hH).proj_union measurableSet_Iio measurableSet_Icc hdisj,
    realSpectralPVM_proj_Iio_zero hH hH0, zero_add]

/-- For a nonnegative self-adjoint operator `H` and `0 ≤ ε`, every low-energy projected vector lies
in `H.domain`. -/
theorem lowEnergyProj_mem_domain {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H) (hH0 : H.IsNonnegative)
    {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℋ) :
    lowEnergyProj H hH ε ψ ∈ H.domain := by
  rw [H.mem_domain_iff_integrable_sq_realSpectralPVM hH, lowEnergyProj_eq_proj_Icc hH hH0 hε,
    (H.realSpectralPVM hH).diag_proj measurableSet_Icc]
  refine Integrable.of_bound (continuous_pow 2).aestronglyMeasurable (ε ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg t)]
  exact pow_le_pow_left₀ ht.1 ht.2 2

private lemma diag_lowEnergyProj_eq_restrict {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℋ) :
    (H.realSpectralPVM hH).diag (lowEnergyProj H hH ε ψ) =
      ((H.realSpectralPVM hH).diag ψ).restrict (Set.Icc 0 ε) := by
  rw [lowEnergyProj_eq_proj_Icc hH hH0 hε, (H.realSpectralPVM hH).diag_proj measurableSet_Icc]

private lemma inner_apply_lowEnergyProj_eq_real_integral {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℋ) :
    ⟪lowEnergyProj H hH ε ψ,
        H ⟨lowEnergyProj H hH ε ψ, lowEnergyProj_mem_domain hH hH0 hε ψ⟩⟫_ℂ =
      ((∫ t : ℝ, t ∂((H.realSpectralPVM hH).diag (lowEnergyProj H hH ε ψ)) : ℝ) : ℂ) := by
  set φ := lowEnergyProj H hH ε ψ
  rw [H.inner_self_apply_eq_integral_realSpectralPVM hH ⟨φ, lowEnergyProj_mem_domain hH hH0 hε ψ⟩]
  exact integral_complex_ofReal

/-- Nonnegativity of the quadratic form of `H` on `lowEnergyProj H hH ε ψ`. -/
theorem re_inner_apply_lowEnergyProj_nonneg {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℋ) :
    0 ≤ (⟪lowEnergyProj H hH ε ψ,
      H ⟨lowEnergyProj H hH ε ψ, lowEnergyProj_mem_domain hH hH0 hε ψ⟩⟫_ℂ).re :=
  hH0.re_inner_nonneg ⟨lowEnergyProj H hH ε ψ, lowEnergyProj_mem_domain hH hH0 hε ψ⟩

/-- Upper energy bound on the low-energy subspace:
`Re ⟪ℙ_ε ψ, H (ℙ_ε ψ)⟫ ≤ ε * ‖ℙ_ε ψ‖ ^ 2`. -/
theorem re_inner_apply_lowEnergyProj_le {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℋ) :
    (⟪lowEnergyProj H hH ε ψ,
        H ⟨lowEnergyProj H hH ε ψ, lowEnergyProj_mem_domain hH hH0 hε ψ⟩⟫_ℂ).re ≤
      ε * ‖lowEnergyProj H hH ε ψ‖ ^ 2 := by
  rw [inner_apply_lowEnergyProj_eq_real_integral hH hH0 hε ψ, Complex.ofReal_re]
  set P := H.realSpectralPVM hH
  set φ := lowEnergyProj H hH ε ψ
  have hae : ∀ᵐ t ∂(P.diag φ), t ∈ Set.Icc 0 ε := by
    rw [diag_lowEnergyProj_eq_restrict hH hH0 hε ψ]
    exact ae_restrict_mem measurableSet_Icc
  calc ∫ t : ℝ, t ∂(P.diag φ)
      ≤ ∫ _ : ℝ, ε ∂(P.diag φ) := by
        refine integral_mono_of_nonneg (hae.mono fun _ ht ↦ ht.1) (integrable_const ε)
          (hae.mono fun _ ht ↦ ht.2)
    _ = ε * ‖φ‖ ^ 2 := by
        rw [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm]

/-- Vanishing imaginary part of `⟪ℙ_ε ψ, H (ℙ_ε ψ)⟫_ℂ`. -/
theorem im_inner_apply_lowEnergyProj_eq_zero {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℋ) :
    (⟪lowEnergyProj H hH ε ψ,
      H ⟨lowEnergyProj H hH ε ψ, lowEnergyProj_mem_domain hH hH0 hε ψ⟩⟫_ℂ).im = 0 := by
  rw [inner_apply_lowEnergyProj_eq_real_integral hH hH0 hε ψ, Complex.ofReal_im]

/-- Norm bound `‖⟪ℙ_ε ψ, H (ℙ_ε ψ)⟫_ℂ‖ ≤ ε * ‖ℙ_ε ψ‖ ^ 2` on the low-energy subspace. -/
theorem norm_inner_apply_lowEnergyProj_le {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℋ) :
    ‖⟪lowEnergyProj H hH ε ψ,
        H ⟨lowEnergyProj H hH ε ψ, lowEnergyProj_mem_domain hH hH0 hε ψ⟩⟫_ℂ‖ ≤
      ε * ‖lowEnergyProj H hH ε ψ‖ ^ 2 := by
  have hnn := re_inner_apply_lowEnergyProj_nonneg hH hH0 hε ψ
  have hre_eq : ⟪lowEnergyProj H hH ε ψ,
        H ⟨lowEnergyProj H hH ε ψ, lowEnergyProj_mem_domain hH hH0 hε ψ⟩⟫_ℂ =
      (((⟪lowEnergyProj H hH ε ψ,
        H ⟨lowEnergyProj H hH ε ψ, lowEnergyProj_mem_domain hH hH0 hε ψ⟩⟫_ℂ).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [im_inner_apply_lowEnergyProj_eq_zero hH hH0 hε ψ])
  rw [hre_eq, Complex.norm_real, Real.norm_of_nonneg hnn]
  exact re_inner_apply_lowEnergyProj_le hH hH0 hε ψ

/-- Operator-norm bound `‖H (ℙ_ε ψ)‖ ≤ ε * ‖ℙ_ε ψ‖` on the low-energy subspace. -/
theorem norm_apply_lowEnergyProj_le {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℋ) :
    ‖H ⟨lowEnergyProj H hH ε ψ, lowEnergyProj_mem_domain hH hH0 hε ψ⟩‖ ≤
      ε * ‖lowEnergyProj H hH ε ψ‖ := by
  set φ := lowEnergyProj H hH ε ψ
  set P := H.realSpectralPVM hH
  have hae : ∀ᵐ t ∂(P.diag φ), t ∈ Set.Icc 0 ε := by
    rw [diag_lowEnergyProj_eq_restrict hH hH0 hε ψ]
    exact ae_restrict_mem measurableSet_Icc
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp ?_
  rw [H.norm_sq_apply_eq_integral_realSpectralPVM hH ⟨φ, lowEnergyProj_mem_domain hH hH0 hε ψ⟩,
    mul_pow]
  calc ∫ t : ℝ, t ^ 2 ∂(P.diag φ)
      ≤ ∫ _ : ℝ, ε ^ 2 ∂(P.diag φ) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const (ε ^ 2)) (hae.mono fun t ht ↦ pow_le_pow_left₀ ht.1 ht.2 2)
    _ = ε ^ 2 * ‖φ‖ ^ 2 := by
        rw [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm]

/-- **Kato `formOperator` low-energy preimage bridge**: for a nonnegative sesquilinear form `q`
with injective dense embedding `ι : V →L[ℂ] ℋ` and self-adjoint `formOperator`, every low-energy
projected state lifts to `v : V` with `ι v = lowEnergyProj ... ε ψ` and
`(q v v).re ≤ ε * ‖lowEnergyProj ... ε ψ‖ ^ 2`. -/
theorem exists_formPreimage_lowEnergyProj {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {ι : V →L[ℂ] ℋ} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι) (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hSA : IsSelfAdjoint (MagneticSchrodinger.formOperator ι q hι_inj hι_dense)) (ψ : ℋ) :
    ∃ v : V,
      ι v = lowEnergyProj (MagneticSchrodinger.formOperator ι q hι_inj hι_dense) hSA ε ψ ∧
      (q v v).re ≤
        ε * ‖lowEnergyProj (MagneticSchrodinger.formOperator ι q hι_inj hι_dense) hSA ε ψ‖ ^ 2 := by
  set H := MagneticSchrodinger.formOperator ι q hι_inj hι_dense
  have hH0 : H.IsNonnegative := MagneticSchrodinger.formOperator_nonneg hι_inj hι_dense hq_nonneg
  have hmem := lowEnergyProj_mem_domain hSA hH0 hε ψ
  obtain ⟨v, hv, hqv⟩ :=
    MagneticSchrodinger.exists_preimage_formOperator hι_inj hι_dense ⟨_, hmem⟩
  refine ⟨v, hv, ?_⟩
  have hre : (q v v).re = (⟪lowEnergyProj H hSA ε ψ, H ⟨lowEnergyProj H hSA ε ψ, hmem⟩⟫_ℂ).re := by
    rw [hqv v, hv]
  rw [hre]
  exact re_inner_apply_lowEnergyProj_le hSA hH0 hε ψ

end LowEnergyProj

/-! ### 2. Unitary Schrödinger Evolution and Heisenberg Conjugation -/

section TimeEvolution

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Unitary Schrödinger time-evolution operator `e^{-i H t}` of a self-adjoint operator `H`,
defined via the spectral unitary group at parameter `-t`. -/
def timeEvolution (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (t : ℝ) : ℋ →L[ℂ] ℋ :=
  (H.realSpectralPVM hH).integral (TauCeti.ProjValMeasure.expISymbol (-t))

/-- Definitional bridge from `timeEvolution` to `TauCeti.ProjValMeasure.pvmUnitaryGroup` at `-t`. -/
theorem timeEvolution_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (t : ℝ) (ψ : ℋ) :
    timeEvolution H hH t ψ = TauCeti.ProjValMeasure.pvmUnitaryGroup (H.realSpectralPVM hH) (-t) ψ :=
  (TauCeti.ProjValMeasure.pvmUnitaryGroup_apply (H.realSpectralPVM hH) (-t) ψ).symm

/-- At `t = 0`, `timeEvolution` is the identity operator. -/
@[simp]
theorem timeEvolution_zero (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) :
    timeEvolution H hH 0 = ContinuousLinearMap.id ℂ ℋ := by
  rw [timeEvolution, neg_zero, TauCeti.ProjValMeasure.expISymbol_zero, map_one,
    ContinuousLinearMap.one_def]

/-- Group law `timeEvolution H hH (s + t) = (timeEvolution H hH s).comp (timeEvolution H hH t)`. -/
theorem timeEvolution_add (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (s t : ℝ) :
    timeEvolution H hH (s + t) = (timeEvolution H hH s).comp (timeEvolution H hH t) := by
  rw [timeEvolution, timeEvolution, timeEvolution, neg_add,
    TauCeti.ProjValMeasure.expISymbol_add, map_mul, ContinuousLinearMap.mul_def]

/-- `timeEvolution` preserves vector norms. -/
@[simp]
theorem norm_timeEvolution_apply (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (t : ℝ) (ψ : ℋ) :
    ‖timeEvolution H hH t ψ‖ = ‖ψ‖ := by
  rw [timeEvolution_def]
  exact (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup (H.realSpectralPVM hH)).norm_map (-t) ψ

/-- `timeEvolution` preserves complex inner products. -/
@[simp]
theorem inner_timeEvolution_apply (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (t : ℝ) (ψ φ : ℋ) :
    ⟪timeEvolution H hH t ψ, timeEvolution H hH t φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [timeEvolution_def, timeEvolution_def]
  exact (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup
    (H.realSpectralPVM hH)).inner_map_map (-t) ψ φ

/-- The Hilbert-space adjoint of `timeEvolution H hH t` is `timeEvolution H hH (-t)`. -/
@[simp]
theorem adjoint_timeEvolution (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (t : ℝ) :
    ContinuousLinearMap.adjoint (timeEvolution H hH t) = timeEvolution H hH (-t) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, timeEvolution, timeEvolution, ← map_star,
    TauCeti.ProjValMeasure.star_expISymbol]

/-- `timeEvolution` commutes with every `lowEnergyProj`. -/
theorem commute_timeEvolution_lowEnergyProj (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (t ε : ℝ) :
    Commute (timeEvolution H hH t) (lowEnergyProj H hH ε) := by
  rw [timeEvolution, lowEnergyProj_def, ← (H.realSpectralPVM hH).integral_indicator]
  exact (Commute.all _ _).map (H.realSpectralPVM hH).integral

/-- Heisenberg-picture observable `A(t) = e^{i H t} A e^{-i H t}` for bounded `A : ℋ →L[ℂ] ℋ`. -/
def heisenbergObs (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (A : ℋ →L[ℂ] ℋ) (t : ℝ) : ℋ →L[ℂ] ℋ :=
  (timeEvolution H hH (-t)).comp (A.comp (timeEvolution H hH t))

/-- Definitional unfolding of `heisenbergObs`. -/
theorem heisenbergObs_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (A : ℋ →L[ℂ] ℋ) (t : ℝ) :
    heisenbergObs H hH A t = (timeEvolution H hH (-t)).comp (A.comp (timeEvolution H hH t)) :=
  (rfl)

/-- Pointwise evaluation of `heisenbergObs`. -/
@[simp]
theorem heisenbergObs_apply (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (A : ℋ →L[ℂ] ℋ) (t : ℝ)
    (ψ : ℋ) :
    heisenbergObs H hH A t ψ = timeEvolution H hH (-t) (A (timeEvolution H hH t ψ)) := (rfl)

/-- Low-energy projected Heisenberg expectation value identity:
`⟪ψ, ℙ_ε (A(t) (ℙ_ε ψ))⟫ = ⟪e^{-i H t} ℙ_ε ψ, A (e^{-i H t} ℙ_ε ψ)⟫`. -/
theorem inner_lowEnergyProj_heisenbergObs_eq (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (A : ℋ →L[ℂ] ℋ) (t ε : ℝ) (ψ : ℋ) :
    ⟪ψ, lowEnergyProj H hH ε (heisenbergObs H hH A t (lowEnergyProj H hH ε ψ))⟫_ℂ =
      ⟪timeEvolution H hH t (lowEnergyProj H hH ε ψ),
        A (timeEvolution H hH t (lowEnergyProj H hH ε ψ))⟫_ℂ := by
  have hadj := (isSelfAdjoint_lowEnergyProj H hH ε).adjoint_eq
  calc ⟪ψ, lowEnergyProj H hH ε (heisenbergObs H hH A t (lowEnergyProj H hH ε ψ))⟫_ℂ
      = ⟪lowEnergyProj H hH ε ψ, heisenbergObs H hH A t (lowEnergyProj H hH ε ψ)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
    _ = ⟪lowEnergyProj H hH ε ψ,
          timeEvolution H hH (-t) (A (timeEvolution H hH t (lowEnergyProj H hH ε ψ)))⟫_ℂ := rfl
    _ = ⟪timeEvolution H hH t (lowEnergyProj H hH ε ψ),
          A (timeEvolution H hH t (lowEnergyProj H hH ε ψ))⟫_ℂ := by
          rw [← adjoint_timeEvolution H hH t, ContinuousLinearMap.adjoint_inner_right]

/-- `timeEvolution H hH t` preserves `H.domain` for every `t : ℝ`. -/
theorem timeEvolution_mem_domain {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H) (t : ℝ)
    {φ : ℋ} (hφ : φ ∈ H.domain) :
    timeEvolution H hH t φ ∈ H.domain := by
  set U := TauCeti.ProjValMeasure.pvmUnitaryGroup (H.realSpectralPVM hH)
  have hU := TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup (H.realSpectralPVM hH)
  have hgen := H.complexGenerator_pvmUnitaryGroup_realSpectralPVM hH
  have hdom : H.domain = U.complexDomain hU := by
    rw [← U.complexGenerator_domain hU, hgen, LinearPMap.smul_domain]
  have hφU : φ ∈ U.domain := (U.mem_complexDomain_iff hU φ).mp (hdom ▸ hφ)
  have htU : U (-t) φ ∈ U.domain := U.map_mem_domain ⟨φ, hφU⟩ (-t)
  rw [timeEvolution_def, hdom, U.mem_complexDomain_iff hU]
  exact htU

/-- For nonnegative self-adjoint `H` and `0 ≤ ε`, `timeEvolution H hH t (lowEnergyProj H hH ε ψ)`
belongs to `H.domain` for every `t : ℝ` and `ψ : ℋ`. -/
theorem timeEvolution_lowEnergyProj_mem_domain {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℋ) (t : ℝ) :
    timeEvolution H hH t (lowEnergyProj H hH ε ψ) ∈ H.domain :=
  timeEvolution_mem_domain hH t (lowEnergyProj_mem_domain hH hH0 hε ψ)

/-- Strong Schrödinger differentiability on `H.domain`:
`d/ds (e^{-i H s} φ)|_{s = t} = -i • H (e^{-i H t} φ)`. -/
theorem hasDerivAt_timeEvolution {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H) (φ : H.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ timeEvolution H hH s (φ : ℋ))
      ((-Complex.I) • H ⟨timeEvolution H hH t (φ : ℋ), timeEvolution_mem_domain hH t φ.2⟩) t := by
  set U := TauCeti.ProjValMeasure.pvmUnitaryGroup (H.realSpectralPVM hH)
  have hU := TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup (H.realSpectralPVM hH)
  have hgen := H.complexGenerator_pvmUnitaryGroup_realSpectralPVM hH
  have hdom : H.domain = (U.complexGenerator hU).domain := by
    rw [hgen, LinearPMap.smul_domain]
  have hφU : (φ : ℋ) ∈ U.domain :=
    (U.mem_complexDomain_iff hU _).mp (U.complexGenerator_domain hU ▸ hdom ▸ φ.2)
  have hd : HasDerivAt (fun s : ℝ ↦ U s (φ : ℋ))
      (U (-t) (U.generator ⟨(φ : ℋ), by rw [U.generator_domain]; exact hφU⟩)) (-t) :=
    U.hasDerivAt ⟨(φ : ℋ), hφU⟩ (-t)
  have hcomp : HasDerivAt (fun s : ℝ ↦ U (-s) (φ : ℋ))
      (-(U (-t) (U.generator ⟨(φ : ℋ), by rw [U.generator_domain]; exact hφU⟩))) t := by
    simpa [Function.comp_def, neg_smul, one_smul] using hd.scomp t (hasDerivAt_id t).neg
  have hfun : (fun s : ℝ ↦ timeEvolution H hH s (φ : ℋ)) = fun s : ℝ ↦ U (-s) (φ : ℋ) :=
    funext fun s ↦ timeEvolution_def H hH s (φ : ℋ)
  rw [hfun]
  refine hcomp.congr_deriv ?_
  rw [← U.generator_map ⟨(φ : ℋ), hφU⟩ (-t)]
  set ψt := timeEvolution H hH t (φ : ℋ)
  have hψt_eq : U (-t) (φ : ℋ) = ψt := (timeEvolution_def H hH t (φ : ℋ)).symm
  have hψt_cg : ψt ∈ (U.complexGenerator hU).domain := hdom ▸ timeEvolution_mem_domain hH t φ.2
  have hsub : (⟨U (-t) (φ : ℋ), by
      rw [U.generator_domain]; exact U.map_mem_domain ⟨(φ : ℋ), hφU⟩ (-t)⟩ : U.generator.domain) =
      ⟨ψt, by
        rw [U.generator_domain, ← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU]
        exact hψt_cg⟩ := Subtype.ext hψt_eq
  rw [hsub, ← U.complexGenerator_apply hU ⟨ψt, hψt_cg⟩]
  have hsmul_eq : U.complexGenerator hU ⟨ψt, hψt_cg⟩ =
      Complex.I • H ⟨ψt, timeEvolution_mem_domain hH t φ.2⟩ :=
    (show ∀ (G : ℋ →ₗ.[ℂ] ℋ) (_ : G = Complex.I • H) (hz : ψt ∈ G.domain),
      G ⟨ψt, hz⟩ = Complex.I • H ⟨ψt, timeEvolution_mem_domain hH t φ.2⟩ by
      rintro _ rfl hz; exact LinearPMap.smul_apply Complex.I H ⟨ψt, hz⟩) _ hgen hψt_cg
  rw [hsmul_eq, ← neg_smul]

/-- Norm differentiability of unitary Schrödinger evolution on the low-energy subspace. -/
theorem hasDerivAt_timeEvolution_lowEnergyProj {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℋ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ timeEvolution H hH s (lowEnergyProj H hH ε ψ))
      ((-Complex.I) • H ⟨timeEvolution H hH t (lowEnergyProj H hH ε ψ),
        timeEvolution_lowEnergyProj_mem_domain hH hH0 hε ψ t⟩) t :=
  hasDerivAt_timeEvolution hH ⟨lowEnergyProj H hH ε ψ, lowEnergyProj_mem_domain hH hH0 hε ψ⟩ t

/-- **Bounded-observable Ehrenfest derivative** on the low-energy subspace:
`d/ds ⟪ψ_s, B ψ_s⟫|_{s = t} = i * ⟪H ψ_t, B ψ_t⟫ - i * ⟪ψ_t, B (H ψ_t)⟫`. -/
theorem hasDerivAt_inner_timeEvolution_lowEnergyProj {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {ε : ℝ} (hε : 0 ≤ ε) (B : ℋ →L[ℂ] ℋ) (ψ : ℋ) (t : ℝ) :
    let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε ψ)
    let hψ_t := timeEvolution_lowEnergyProj_mem_domain hH hH0 hε ψ t
    HasDerivAt (fun s : ℝ ↦
        ⟪timeEvolution H hH s (lowEnergyProj H hH ε ψ),
          B (timeEvolution H hH s (lowEnergyProj H hH ε ψ))⟫_ℂ)
      (Complex.I * ⟪H ⟨ψ_t, hψ_t⟩, B ψ_t⟫_ℂ - Complex.I * ⟪ψ_t, B (H ⟨ψ_t, hψ_t⟩)⟫_ℂ) t := by
  intro ψ_t hψ_t
  have hd := hasDerivAt_timeEvolution_lowEnergyProj hH hH0 hε ψ t
  have hdB : HasDerivAt (fun s : ℝ ↦ B (timeEvolution H hH s (lowEnergyProj H hH ε ψ)))
      (B ((-Complex.I) • H ⟨ψ_t, hψ_t⟩)) t :=
    (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  refine (hd.inner ℂ hdB).congr_deriv ?_
  rw [ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_right]
  simp only [map_neg, Complex.conj_I, neg_neg, sub_eq_add_neg]
  ring

end TimeEvolution

/-! ### 3. Thermal Contraction Semigroup -/

section ThermalSemigroup

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Bounded Borel symbol `λ ↦ exp(-β * max λ 0)` on `ℝ` for `0 ≤ β`. -/
def expNegClampedBBF (β : ℝ) (hβ : 0 ≤ β) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun t : ℝ ↦ ((Real.exp (-β * max t 0) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.max continuous_const)))).measurable
    ⟨1, zero_le_one, fun t ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right t 0])⟩

@[simp]
theorem expNegClampedBBF_apply (β : ℝ) (hβ : 0 ≤ β) (t : ℝ) :
    expNegClampedBBF β hβ t = ((Real.exp (-β * max t 0) : ℝ) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

@[simp]
theorem expNegClampedBBF_zero : expNegClampedBBF 0 le_rfl = 1 := by
  ext t; simp

theorem expNegClampedBBF_add {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    expNegClampedBBF (β₁ + β₂) (add_nonneg hβ₁ hβ₂) =
      expNegClampedBBF β₁ hβ₁ * expNegClampedBBF β₂ hβ₂ := by
  ext t
  simp only [expNegClampedBBF_apply, TauCeti.BoundedBorelFunction.mul_apply, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 2; ring

@[simp]
theorem star_expNegClampedBBF (β : ℝ) (hβ : 0 ≤ β) :
    star (expNegClampedBBF β hβ) = expNegClampedBBF β hβ := by
  ext t
  rw [TauCeti.BoundedBorelFunction.star_apply, expNegClampedBBF_apply, RCLike.star_def,
    Complex.conj_ofReal]

/-- Unnormalized thermal contraction semigroup `e^{-β H}` (clamped to `max β 0` and `max λ 0`) of a
self-adjoint operator `H : ℋ →ₗ.[ℂ] ℋ`. -/
def thermalSemigroup (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) : ℋ →L[ℂ] ℋ :=
  (H.realSpectralPVM hH).integral (expNegClampedBBF (max β 0) (le_max_right β 0))

/-- Definitional unfolding of `thermalSemigroup`. -/
theorem thermalSemigroup_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) :
    thermalSemigroup H hH β =
      (H.realSpectralPVM hH).integral (expNegClampedBBF (max β 0) (le_max_right β 0)) :=
  (rfl)

/-- For `0 ≤ β`, `thermalSemigroup H hH β` integrates `expNegClampedBBF β hβ`. -/
theorem thermalSemigroup_eq_of_nonneg (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β : ℝ}
    (hβ : 0 ≤ β) :
    thermalSemigroup H hH β = (H.realSpectralPVM hH).integral (expNegClampedBBF β hβ) := by
  rw [thermalSemigroup_def]
  congr 1; ext t; simp [max_eq_left hβ]

/-- At `β = 0`, `thermalSemigroup` is the identity operator. -/
@[simp]
theorem thermalSemigroup_zero (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) :
    thermalSemigroup H hH 0 = ContinuousLinearMap.id ℂ ℋ := by
  rw [thermalSemigroup_eq_of_nonneg H hH le_rfl, expNegClampedBBF_zero, map_one,
    ContinuousLinearMap.one_def]

/-- Semigroup law for nonnegative inverse temperatures `0 ≤ β₁` and `0 ≤ β₂`. -/
theorem thermalSemigroup_add (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    thermalSemigroup H hH (β₁ + β₂) =
      (thermalSemigroup H hH β₁).comp (thermalSemigroup H hH β₂) := by
  rw [thermalSemigroup_eq_of_nonneg H hH (add_nonneg hβ₁ hβ₂),
    thermalSemigroup_eq_of_nonneg H hH hβ₁, thermalSemigroup_eq_of_nonneg H hH hβ₂,
    expNegClampedBBF_add hβ₁ hβ₂, map_mul, ContinuousLinearMap.mul_def]

/-- `thermalSemigroup H hH β` is self-adjoint for every `β : ℝ`. -/
@[simp]
theorem isSelfAdjoint_thermalSemigroup (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) :
    IsSelfAdjoint (thermalSemigroup H hH β) := by
  change star (thermalSemigroup H hH β) = thermalSemigroup H hH β
  rw [thermalSemigroup_def, ← map_star, star_expNegClampedBBF]

/-- `thermalSemigroup H hH β` is a contraction (`‖thermalSemigroup H hH β‖ ≤ 1`). -/
theorem norm_thermalSemigroup_le_one (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) :
    ‖thermalSemigroup H hH β‖ ≤ 1 := by
  rw [thermalSemigroup_def]
  refine (H.realSpectralPVM hH).norm_integral_le zero_le_one fun t ↦ ?_
  rw [expNegClampedBBF_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right β 0, le_max_right t 0])

/-- Compatibility of `thermalSemigroup` on `B.toPMap ⊤` with the operator exponential
`NormedSpace.exp (-(β : ℂ) • B)` for a bounded positive operator `B : ℋ →L[ℂ] ℋ` and `0 ≤ β`. -/
theorem thermalSemigroup_eq_cfc_of_bounded {B : ℋ →L[ℂ] ℋ} (hB : B.IsPositive) {β : ℝ}
    (hβ : 0 ≤ β) :
    thermalSemigroup ((B : ℋ →ₗ[ℂ] ℋ).toPMap ⊤)
        (LinearPMap.isSelfAdjoint_toPMap_top hB.isSelfAdjoint) β =
      NormedSpace.exp (-(β : ℂ) • B) := by
  have hBsa := hB.isSelfAdjoint
  have := hBsa.isStarNormal
  have hBnn : (0 : ℋ →L[ℂ] ℋ) ≤ B := ContinuousLinearMap.nonneg_iff_isPositive.mpr hB
  rw [thermalSemigroup_eq_of_nonneg _ _ hβ, LinearPMap.realSpectralPVM_toPMap_top hBsa,
    B.integral_realSpectralPVM hBsa]
  let f : ℂ → ℂ := fun z ↦ Complex.exp (-(β : ℂ) * z)
  have hf_cont : ContinuousOn f (_root_.spectrum ℂ B) :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
      (fun z : _root_.spectrum ℂ B ↦ (z : ℂ).re)
      (Complex.continuous_re.measurable.comp measurable_subtype_coe)
      (expNegClampedBBF β hβ) =
      TauCeti.BoundedBorelFunction.ofContinuousMap
        ⟨(_root_.spectrum ℂ B).domRestrict f, hf_cont.domRestrict⟩ := by
    ext z
    simp only [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply, expNegClampedBBF_apply,
      TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk,
      Set.domRestrict_apply, f]
    have hz_real : ((z : ℂ).re : ℂ) = (z : ℂ) := (hBsa.mem_spectrum_eq_re z.2).symm
    have hz_mem_R : (z : ℂ).re ∈ _root_.spectrum ℝ B := by
      rw [← spectrum.algebraMap_mem_iff ℂ]
      change (((z : ℂ).re : ℝ) : ℂ) ∈ _root_.spectrum ℂ B
      rw [hz_real]
      exact z.2
    have hz_nonneg : 0 ≤ (z : ℂ).re := spectrum_nonneg_of_nonneg hBnn hz_mem_R
    rw [max_eq_left hz_nonneg, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, hz_real]
  rw [hcomp, B.borelCalculus_ofContinuousMap_domRestrict f hf_cont]
  have hid : -(β : ℂ) • B = cfc (fun z : ℂ ↦ -(β : ℂ) * z) B := by
    conv_lhs => rw [← cfc_id' ℂ B]
    exact (cfc_const_mul (-(β : ℂ)) (fun z : ℂ ↦ z) B).symm
  have hcfc : cfc f B = cfc Complex.exp (-(β : ℂ) • B) := by
    have hc := cfc_comp' Complex.exp (fun z : ℂ ↦ -(β : ℂ) * z) B
      Complex.continuous_exp.continuousOn (continuous_const.mul continuous_id).continuousOn
    rwa [← hid] at hc
  rw [hcfc, CFC.complex_exp_eq_normedSpace_exp]

private lemma real_mul_exp_neg_le_one (x : ℝ) :
    x * Real.exp (-x) ≤ 1 := by
  have h1 : x ≤ Real.exp x := (Real.add_one_le_exp x).trans' (by linarith)
  calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma ae_nonneg_realSpectralPVM_of_isNonnegative {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) :
    ∀ᶠ t : ℝ in (H.realSpectralPVM hH).ae, 0 ≤ t := by
  have h0 := realSpectralPVM_proj_Iio_zero hH hH0
  have hmem := ((H.realSpectralPVM hH).proj_eq_zero_iff_compl_mem_ae (Set.Iio 0)
    measurableSet_Iio).mp h0
  filter_upwards [hmem] with t ht
  exact not_lt.mp ht

/-- Smoothing property of `thermalSemigroup`: for nonnegative self-adjoint `H` and `0 < β`, every
vector `thermalSemigroup H hH β ψ` belongs to `H.domain`. -/
theorem thermalSemigroup_mem_domain {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {β : ℝ} (hβ : 0 < β) (ψ : ℋ) :
    thermalSemigroup H hH β ψ ∈ H.domain := by
  set P := H.realSpectralPVM hH
  rw [H.mem_domain_iff_integrable_sq_realSpectralPVM hH,
    thermalSemigroup_eq_of_nonneg H hH hβ.le, P.diag_integral_apply]
  have hmeas : AEMeasurable
      (fun x : ℝ ↦ ENNReal.ofReal (‖expNegClampedBBF β hβ.le x‖ ^ 2)) (P.diag ψ) :=
    ((expNegClampedBBF β hβ.le).measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable
  rw [integrable_withDensity_iff_integrable_smul₀' hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hae : ∀ᵐ x : ℝ ∂(P.diag ψ), 0 ≤ x :=
    P.ae_diag_of_ae ψ (ae_nonneg_realSpectralPVM_of_isNonnegative hH hH0)
  have hsmul_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ (ENNReal.ofReal (‖expNegClampedBBF β hβ.le x‖ ^ 2)).toReal • x ^ 2)
      (P.diag ψ) := by
    refine (((expNegClampedBBF β hβ.le).measurable.norm.pow_const 2).ennreal_ofReal.ennreal_toReal
      |>.aestronglyMeasurable).smul (continuous_pow 2).aestronglyMeasurable
  refine Integrable.of_bound hsmul_meas ((1 / β) ^ 2) ?_
  filter_upwards [hae] with t ht
  rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, expNegClampedBBF_apply, max_eq_left ht,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hbt : (β * t) * Real.exp (-(β * t)) ≤ 1 :=
    real_mul_exp_neg_le_one (β * t)
  have hle : t * Real.exp (-β * t) ≤ 1 / β := by
    rw [le_div_iff₀' hβ]
    simpa only [neg_mul, mul_assoc] using hbt
  calc Real.exp (-β * t) ^ 2 * t ^ 2
      = (t * Real.exp (-β * t)) ^ 2 := by ring
    _ ≤ (1 / β) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2

private def negLinearExpBBF (β : ℝ) (hβ : 0 < β) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun t : ℝ ↦ ((-(max t 0) * Real.exp (-β * max t 0) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp
      (((continuous_id.max continuous_const).neg).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.max continuous_const))))).measurable
    ⟨1 / β, by positivity, fun t ↦ by
      have ht : 0 ≤ max t 0 := le_max_right t 0
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ht,
        abs_of_pos (Real.exp_pos _), le_div_iff₀' hβ]
      simpa only [neg_mul, mul_assoc] using
        real_mul_exp_neg_le_one (β * max t 0)⟩

private lemma negLinearExpBBF_apply (β : ℝ) (hβ : 0 < β) (t : ℝ) :
    negLinearExpBBF β hβ t = ((-(max t 0) * Real.exp (-β * max t 0) : ℝ) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

private lemma integral_negLinearExpBBF_eq_neg_apply {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {β : ℝ} (hβ : 0 < β) (ψ : ℋ) :
    (H.realSpectralPVM hH).integral (negLinearExpBBF β hβ) ψ =
      -H ⟨thermalSemigroup H hH β ψ, thermalSemigroup_mem_domain hH hH0 hβ ψ⟩ := by
  set P := H.realSpectralPVM hH
  set φ : H.domain := ⟨thermalSemigroup H hH β ψ, thermalSemigroup_mem_domain hH hH0 hβ ψ⟩
  have hnegI := hH.neg_I_mem_resolventSet
  have hz_im : (-Complex.I).im ≠ 0 := by simp
  let r : TauCeti.BoundedBorelFunction ℝ :=
    TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) hz_im
  have hres : H.resolvent (-Complex.I) = P.integral r :=
    H.resolvent_eq_integral_realSpectralPVM hH hz_im
  have hae_nonneg : ∀ᶠ t : ℝ in P.ae, 0 ≤ t :=
    ae_nonneg_realSpectralPVM_of_isNonnegative hH hH0
  have hmul_ae : ⇑(r * ((-Complex.I) • expNegClampedBBF β hβ.le + negLinearExpBBF β hβ))
      =ᶠ[P.ae] ⇑(expNegClampedBBF β hβ.le) := by
    filter_upwards [hae_nonneg] with t ht
    rw [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.add_apply,
      TauCeti.BoundedBorelFunction.smul_apply]
    change TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) hz_im t *
        ((-Complex.I) * expNegClampedBBF β hβ.le t + negLinearExpBBF β hβ t) =
      expNegClampedBBF β hβ.le t
    rw [TauCeti.ProjValMeasure.resolventSymbol_apply, expNegClampedBBF_apply,
      negLinearExpBBF_apply, max_eq_left ht]
    have hne : -Complex.I - (t : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
    push_cast
    field_simp [hne]
    ring
  have hop_clm : H.resolvent (-Complex.I) *
      ((-Complex.I) • P.integral (expNegClampedBBF β hβ.le) + P.integral (negLinearExpBBF β hβ)) =
      P.integral (expNegClampedBBF β hβ.le) := by
    rw [hres, ← _root_.map_smul P.integral, ← _root_.map_add P.integral, ← map_mul P.integral]
    exact P.integral_congr_ae hmul_ae
  set u : ℋ := (-Complex.I) • (φ : ℋ) + P.integral (negLinearExpBBF β hβ) ψ
  have hRu : H.resolvent (-Complex.I) u = (φ : ℋ) := by
    have hc := congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T ψ) hop_clm
    simpa only [u, φ, thermalSemigroup_eq_of_nonneg H hH hβ.le, mul_apply_eq_comp,
      add_apply, smul_apply] using hc
  have hsub : (⟨H.resolvent (-Complex.I) u, LinearPMap.resolvent_mem_domain hnegI u⟩ : H.domain) =
      φ := Subtype.ext hRu
  have hs := LinearPMap.smul_sub_apply_resolvent hnegI u
  have hs' : (-Complex.I) • (φ : ℋ) - H φ = u := by
    calc (-Complex.I) • (φ : ℋ) - H φ
        = (-Complex.I) • H.resolvent (-Complex.I) u -
            H ⟨H.resolvent (-Complex.I) u, LinearPMap.resolvent_mem_domain hnegI u⟩ := by
          rw [hsub, hRu]
      _ = u := hs
  linear_combination (norm := module) -hs'

private lemma hasDerivAt_exp_neg_mul_const (u t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x * t)) (-t * Real.exp (-u * t)) u := by
  have hd : HasDerivAt (fun x : ℝ ↦ -x * t) (-1 * t) u :=
    ((hasDerivAt_id u).neg).mul_const t
  exact (hd.exp).congr_deriv (by ring)

private lemma exp_slope_bound {β s t : ℝ} (hβ : 0 < β) (hs : β / 2 ≤ s) (ht : 0 ≤ t) :
    ‖((s - β : ℝ) : ℂ)⁻¹ *
      (((Real.exp (-s * max t 0) : ℝ) : ℂ) - ((Real.exp (-β * max t 0) : ℝ) : ℂ))‖ ≤ 2 / β := by
  by_cases hne : s = β
  · subst hne; simp [le_of_lt (div_pos two_pos hβ)]
  rw [max_eq_left ht, ← Complex.ofReal_sub, norm_mul, norm_inv, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hcont_mvt : ContinuousOn (fun u : ℝ ↦ Real.exp (-u * t)) (Set.Icc (min s β) (max s β)) :=
    (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousOn
  obtain ⟨c, hc_mem, hderiv⟩ := exists_hasDerivAt_eq_slope
    (fun u : ℝ ↦ Real.exp (-u * t))
    (fun u : ℝ ↦ -t * Real.exp (-u * t))
    (min_lt_max.mpr hne) hcont_mvt
    (fun u _ ↦ hasDerivAt_exp_neg_mul_const u t)
  have hc_ge : β / 2 ≤ c := le_trans (le_min hs (by linarith)) hc_mem.1.le
  have hslope : (s - β)⁻¹ * (Real.exp (-s * t) - Real.exp (-β * t)) =
      -t * Real.exp (-c * t) := by
    rw [inv_mul_eq_div]
    rcases lt_trichotomy s β with hlt | rfl | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hderiv
      rw [div_eq_iff (sub_ne_zero.mpr hne)]
      have hd := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hderiv.symm
      linear_combination -hd
    · exact False.elim (hne rfl)
    · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hderiv
      exact hderiv.symm
  rw [← abs_inv, ← abs_mul, hslope, abs_mul, abs_neg, abs_of_nonneg ht,
    abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-c * t) ≤ Real.exp (-(β / 2) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hbt : ((β / 2) * t) * Real.exp (-((β / 2) * t)) ≤ 1 :=
    real_mul_exp_neg_le_one ((β / 2) * t)
  have hfac : ((β / 2) * t) * Real.exp (-((β / 2) * t)) =
      (β / 2) * (t * Real.exp (-(β / 2) * t)) := by
    rw [show -((β / 2) * t) = -(β / 2) * t by ring]; ring
  have hle : t * Real.exp (-(β / 2) * t) ≤ 2 / β := by
    rw [le_div_iff₀' hβ]
    linarith [hbt, hfac]
  exact (mul_le_mul_of_nonneg_left hexp_le ht).trans hle

/-- Two-sided `β`-derivative of `thermalSemigroup` for any nonnegative self-adjoint operator `H`
at every `β > 0`:
`d/ds (thermalSemigroup H hH s ψ)|_{s = β} = -H (thermalSemigroup H hH β ψ)`. -/
theorem hasDerivAt_thermalSemigroup {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH0 : H.IsNonnegative) {β : ℝ} (hβ : 0 < β) (ψ : ℋ) :
    HasDerivAt (fun s : ℝ ↦ thermalSemigroup H hH s ψ)
      (-H ⟨thermalSemigroup H hH β ψ, thermalSemigroup_mem_domain hH hH0 hβ ψ⟩) β := by
  set P := H.realSpectralPVM hH
  rw [hasDerivAt_iff_tendsto_slope, ← integral_negLinearExpBBF_eq_neg_apply hH hH0 hβ ψ]
  let F : ℝ → TauCeti.BoundedBorelFunction ℝ := fun s ↦
    ((s - β : ℝ) : ℂ)⁻¹ • (expNegClampedBBF (max s 0) (le_max_right s 0) -
      expNegClampedBBF β hβ.le)
  have hlim : Tendsto (fun s : ℝ ↦ P.integral (F s) ψ) (𝓝[≠] β)
      (𝓝 (P.integral (negLinearExpBBF β hβ) ψ)) := by
    refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := 2 / β) ?_ ?_ ψ
    · have hnhds : Set.Ioi (β / 2) ∈ 𝓝[≠] β :=
        eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (half_lt_self hβ))
      filter_upwards [hnhds] with s (hs : β / 2 < s)
      filter_upwards [ae_nonneg_realSpectralPVM_of_isNonnegative hH hH0] with t ht
      have hs0 : 0 ≤ s := le_trans (by positivity) hs.le
      simp only [F, TauCeti.BoundedBorelFunction.smul_apply,
        TauCeti.BoundedBorelFunction.sub_apply, expNegClampedBBF_apply, max_eq_left hs0]
      exact exp_slope_bound hβ hs.le ht
    · filter_upwards [ae_nonneg_realSpectralPVM_of_isNonnegative hH hH0] with t _
      have hd_real : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * max t 0))
          (-(max t 0) * Real.exp (-β * max t 0)) β :=
        hasDerivAt_exp_neg_mul_const β (max t 0)
      have hd : HasDerivAt (fun s : ℝ ↦ ((Real.exp (-s * max t 0) : ℝ) : ℂ))
          (negLinearExpBBF β hβ t) β := by
        have hdc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt β hd_real
        exact (hdc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by rw [negLinearExpBBF_apply]; rfl)
      have hslope_pt := hasDerivAt_iff_tendsto_slope.mp hd
      have hev : (fun s : ℝ ↦ slope (fun u : ℝ ↦ ((Real.exp (-u * max t 0) : ℝ) : ℂ)) β s)
          =ᶠ[𝓝[≠] β] fun s : ℝ ↦ F s t := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hβ)] with s hs
        rw [slope_def_module]
        simp only [F, TauCeti.BoundedBorelFunction.smul_apply,
          TauCeti.BoundedBorelFunction.sub_apply, expNegClampedBBF_apply,
          max_eq_left (le_of_lt hs), Complex.real_smul, Complex.ofReal_inv]
      exact hslope_pt.congr' hev
  refine hlim.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hβ)] with s _
  rw [slope_def_module, thermalSemigroup_def, thermalSemigroup_eq_of_nonneg H hH hβ.le]
  simp only [F, _root_.map_smul, _root_.map_sub, smul_apply, sub_apply]
  rw [← Complex.coe_smul, Complex.ofReal_inv]

/-- Two-sided `β`-derivative of `thermalSemigroup` on `B.toPMap ⊤` for a bounded positive operator
`B : ℋ →L[ℂ] ℋ` and `0 < β`. -/
theorem hasDerivAt_thermalSemigroup_bounded {B : ℋ →L[ℂ] ℋ} (hB : B.IsPositive) {β : ℝ}
    (hβ : 0 < β) (ψ : ℋ) :
    HasDerivAt
      (fun s : ℝ ↦ thermalSemigroup ((B : ℋ →ₗ[ℂ] ℋ).toPMap ⊤)
        (LinearPMap.isSelfAdjoint_toPMap_top hB.isSelfAdjoint) s ψ)
      (-B (thermalSemigroup ((B : ℋ →ₗ[ℂ] ℋ).toPMap ⊤)
        (LinearPMap.isSelfAdjoint_toPMap_top hB.isSelfAdjoint) β ψ)) β := by
  have hH0 : ((B : ℋ →ₗ[ℂ] ℋ).toPMap ⊤).IsNonnegative := fun x ↦ by
    change 0 * ‖(x : ℋ)‖ ^ 2 ≤ RCLike.re ⟪(x : ℋ), B (x : ℋ)⟫_ℂ
    rw [zero_mul]
    exact hB.re_inner_nonneg_right (x : ℋ)
  exact hasDerivAt_thermalSemigroup
    (LinearPMap.isSelfAdjoint_toPMap_top hB.isSelfAdjoint) hH0 hβ ψ

end ThermalSemigroup

/-! ### 4. Operator Jensen Inequalities, Multiplier Power Interpolation, and Concave Maximization -/

section JensenAndInterpolation

/-- **Real-power Jensen inequality** on `[0, ∞)` for a probability measure `μ`: if `1 ≤ p`,
`f ≥ 0` `μ`-a.e., and both `f` and `f ^ p` are `μ`-integrable, then
`(∫ x, f x ∂μ) ^ p ≤ ∫ x, (f x) ^ p ∂μ`. -/
theorem rpow_integral_le_integral_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {p : ℝ} (hp : 1 ≤ p) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hfi : Integrable f μ) (hfpi : Integrable (fun x ↦ (f x) ^ p) μ) :
    (∫ x, f x ∂μ) ^ p ≤ ∫ x, (f x) ^ p ∂μ := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := convexOn_rpow hp
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Ici (0 : ℝ)) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hp)
  exact hconv.map_integral_le hcont isClosed_Ici hf0 hfi hfpi

/-- Pointwise Young-type domination on a finite measure space: for `m ≤ n` and any finite
measure `μ`, integrability of `x ↦ (f x) ^ n` with `f ≥ 0` `μ`-a.e. implies integrability of
`x ↦ (f x) ^ m`. -/
theorem integrable_pow_of_integrable_pow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hfm : AEStronglyMeasurable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hfin : Integrable (fun x ↦ (f x) ^ n) μ) :
    Integrable (fun x ↦ (f x) ^ m) μ := by
  refine ((integrable_const (1 : ℝ)).add hfin).mono' (hfm.pow m) ?_
  filter_upwards [hf0] with x hx
  rw [Real.norm_of_nonneg (pow_nonneg hx m), Pi.add_apply]
  by_cases hx1 : f x ≤ 1
  · linarith [pow_le_one₀ (n := m) hx hx1, pow_nonneg hx n]
  · push Not at hx1
    linarith [pow_le_pow_right₀ hx1.le hmn]

/-- Special case `m = α - 1`, `n = α` of `integrable_pow_of_integrable_pow`. -/
theorem integrable_pow_sub_of_integrable_pow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {α : ℕ} (hfm : AEStronglyMeasurable f μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hfi : Integrable (fun x ↦ (f x) ^ α) μ) :
    Integrable (fun x ↦ (f x) ^ (α - 1)) μ :=
  integrable_pow_of_integrable_pow (Nat.sub_le α 1) hfm hf0 hfi

/-- **Finite-measure moment interpolation**: for a finite measure `μ`, `1 ≤ k ≤ n`, `f ≥ 0`
`μ`-a.e., and `f ^ n` integrable,
`∫ x, (f x) ^ k ∂μ ≤ (μ.real univ) ^ (1 - k / n) * (∫ x, (f x) ^ n ∂μ) ^ (k / n)`. -/
theorem integral_pow_le_rpow_integral_pow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hfm : AEStronglyMeasurable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hfin : Integrable (fun x ↦ (f x) ^ n) μ) :
    ∫ x, (f x) ^ k ∂μ ≤
      (μ.real Set.univ) ^ (1 - (k : ℝ) / (n : ℝ)) *
        (∫ x, (f x) ^ n ∂μ) ^ ((k : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hkn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn_real : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  by_cases hμ0 : μ Set.univ = 0
  · rw [Measure.measure_univ_eq_zero.mp hμ0]
    simp only [integral_zero_measure, measureReal_zero_apply]; positivity
  have hM_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ0 (measure_ne_top μ Set.univ)
  let p : ℝ := (n : ℝ) / (k : ℝ)
  have hp : 1 ≤ p := (one_le_div hk_pos).mpr hkn_real
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := convexOn_rpow hp
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Ici (0 : ℝ)) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hp)
  have hfk_int : Integrable (fun x ↦ (f x) ^ k) μ :=
    integrable_pow_of_integrable_pow hkn hfm hf0 hfin
  have hcomp_ae : (fun x ↦ ((f x) ^ k) ^ p) =ᵐ[μ] fun x ↦ (f x) ^ n := by
    filter_upwards [hf0] with x hx
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1; dsimp only [p]; field_simp [hk_pos.ne']
  have hcomp_int : Integrable ((fun t : ℝ ↦ t ^ p) ∘ fun x ↦ (f x) ^ k) μ :=
    hfin.congr hcomp_ae.symm
  have hjensen := hconv.map_set_average_le hcont isClosed_Ici hμ0 (measure_ne_top μ Set.univ)
    (by rw [Measure.restrict_univ]; exact hf0.mono fun x hx ↦ pow_nonneg hx k)
    (by rwa [integrableOn_univ]) (by rwa [integrableOn_univ])
  rw [Measure.restrict_univ, average_eq, average_eq, integral_congr_ae hcomp_ae,
    smul_eq_mul, smul_eq_mul] at hjensen
  have hIk_nn : 0 ≤ ∫ x, (f x) ^ k ∂μ := integral_nonneg_of_ae (hf0.mono fun x hx ↦ pow_nonneg hx k)
  have hIn_nn : 0 ≤ ∫ x, (f x) ^ n ∂μ := integral_nonneg_of_ae (hf0.mono fun x hx ↦ pow_nonneg hx n)
  have hrpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hM_pos.le) hIk_nn) p)
    hjensen (div_nonneg hk_pos.le hn_pos.le)
  have hp_inv : p * ((k : ℝ) / (n : ℝ)) = 1 := by
    dsimp only [p]; field_simp [hk_pos.ne', hn_pos.ne']
  rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hM_pos.le) hIk_nn), hp_inv, Real.rpow_one,
    Real.mul_rpow (inv_nonneg.mpr hM_pos.le) hIn_nn] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow hM_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul, ← mul_assoc] at hmul
  refine hmul.trans_eq ?_
  congr 1
  rw [Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
  calc (μ.real Set.univ) * (μ.real Set.univ) ^ (-((k : ℝ) / (n : ℝ)))
      = (μ.real Set.univ) ^ (1 : ℝ) * (μ.real Set.univ) ^ (-((k : ℝ) / (n : ℝ))) := by
        rw [Real.rpow_one]
    _ = (μ.real Set.univ) ^ (1 - (k : ℝ) / (n : ℝ)) := by
        rw [← Real.rpow_add hM_pos]; congr 1

/-- Special case `k = α - 1`, `n = α` for `2 ≤ α` of `integral_pow_le_rpow_integral_pow`:
`∫ f^(α - 1) dμ ≤ (μ.real univ)^(1 / α) * (∫ f^α dμ)^(1 - 1 / α)`. -/
theorem integral_pow_sub_le_rpow_integral_pow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {α : ℕ} (hα : 2 ≤ α) (hfm : AEStronglyMeasurable f μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hfi : Integrable (fun x ↦ (f x) ^ α) μ) :
    ∫ x, (f x) ^ (α - 1) ∂μ ≤
      (μ.real Set.univ) ^ (1 / (α : ℝ)) *
        (∫ x, (f x) ^ α ∂μ) ^ (1 - 1 / (α : ℝ)) := by
  have h := integral_pow_le_rpow_integral_pow (k := α - 1) (n := α) (by omega) (Nat.sub_le α 1)
    hfm hf0 hfi
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((α - 1 : ℕ) : ℝ) / (α : ℝ) = 1 - 1 / (α : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hα_pos.ne']
  refine h.trans_eq ?_
  rw [hcast]
  congr 2; ring

section BoundedOperatorJensen

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

private lemma re_inner_pow_eq_integral_realSpectralPVM {F : ℋ →L[ℂ] ℋ} (hF : F.IsPositive)
    (k : ℕ) (ψ : ℋ) :
    (⟪ψ, (F ^ k) ψ⟫_ℂ).re = ∫ t : ℝ, t ^ k ∂((F.realSpectralPVM hF.isSelfAdjoint).diag ψ) := by
  have hFsa := hF.isSelfAdjoint
  have := hFsa.isStarNormal
  let f₀ : ℝ → ℂ := (Set.Icc (-‖F‖) ‖F‖).indicator fun x : ℝ ↦ (x : ℂ)
  have hf₀_meas : Measurable f₀ := Complex.continuous_ofReal.measurable.indicator measurableSet_Icc
  have hf₀_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖f₀ x‖ ≤ M := ⟨‖F‖, norm_nonneg F, fun x ↦ by
    by_cases hx : x ∈ Set.Icc (-‖F‖) ‖F‖
    · simp only [f₀, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx
    · simp [f₀, indicator_of_notMem hx, norm_nonneg F]⟩
  let g : TauCeti.BoundedBorelFunction ℝ :=
    TauCeti.BoundedBorelFunction.ofFunction f₀ hf₀_meas hf₀_bound
  have hg_spec : ∀ z : _root_.spectrum ℂ F, g (z : ℂ).re = ((z : ℂ).re : ℂ) := fun z ↦ by
    by_cases hH : Nontrivial ℋ
    · have hzIcc : (z : ℂ).re ∈ Set.Icc (-‖F‖) ‖F‖ :=
        abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.2))
      dsimp only [g]; rw [TauCeti.BoundedBorelFunction.ofFunction_apply]
      simp only [f₀, indicator_of_mem hzIcc]
    · have : Subsingleton ℋ := not_nontrivial_iff_subsingleton.1 hH
      exact False.elim (by simpa [spectrum.of_subsingleton] using z.2)
  have hg1 : (F.realSpectralPVM hFsa).integral g = F := by
    rw [F.integral_realSpectralPVM hFsa g]
    have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
        (fun z : _root_.spectrum ℂ F ↦ (z : ℂ).re)
        (Complex.continuous_re.measurable.comp measurable_subtype_coe) g =
        TauCeti.BoundedBorelFunction.ofContinuousMap
          ((ContinuousMap.id ℂ).restrict (_root_.spectrum ℂ F)) := by
      ext z
      rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply, hg_spec z,
        TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply]
      exact (hFsa.mem_spectrum_eq_re z.2).symm
    rw [hcomp, F.borelCalculus_restrict_id]
  have hgk : F ^ k = (F.realSpectralPVM hFsa).integral (g ^ k) := by rw [map_pow, hg1]
  have hinner : ⟪ψ, (F ^ k) ψ⟫_ℂ = ∫ t : ℝ, (g ^ k) t ∂((F.realSpectralPVM hFsa).diag ψ) := by
    rw [hgk, ← (F.realSpectralPVM hFsa).integral_diag_eq_inner_integral (g ^ k) ψ]
  rw [hinner, F.realSpectralPVM_diag hFsa ψ]
  have hmeas_re : Measurable (fun z : _root_.spectrum ℂ F ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [integral_map hmeas_re.aemeasurable (g ^ k).measurable.aestronglyMeasurable,
    integral_map hmeas_re.aemeasurable (continuous_pow k).aestronglyMeasurable]
  have hpow_g (z : _root_.spectrum ℂ F) : (g ^ k) (z : ℂ).re = (((z : ℂ).re ^ k : ℝ) : ℂ) := by
    have hpow_eval : ∀ m : ℕ, (g ^ m) (z : ℂ).re = (g (z : ℂ).re) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ, TauCeti.BoundedBorelFunction.mul_apply, ih]
    rw [hpow_eval k, hg_spec z, Complex.ofReal_pow]
  rw [integral_congr_ae (Eventually.of_forall hpow_g), integral_complex_ofReal, Complex.ofReal_re]

private lemma ae_nonneg_realSpectralPVM_of_isPositive {F : ℋ →L[ℂ] ℋ} (hF : F.IsPositive)
    (ψ : ℋ) :
    ∀ᵐ t : ℝ ∂((F.realSpectralPVM hF.isSelfAdjoint).diag ψ), 0 ≤ t := by
  have hFsa := hF.isSelfAdjoint
  have hH0 : ((F : ℋ →ₗ[ℂ] ℋ).toPMap ⊤).IsNonnegative := fun x ↦ by
    change 0 * ‖(x : ℋ)‖ ^ 2 ≤ RCLike.re ⟪(x : ℋ), F (x : ℋ)⟫_ℂ
    rw [zero_mul]; exact hF.re_inner_nonneg_right (x : ℋ)
  have hae := ae_nonneg_realSpectralPVM_of_isNonnegative
    (LinearPMap.isSelfAdjoint_toPMap_top hFsa) hH0
  rw [LinearPMap.realSpectralPVM_toPMap_top hFsa] at hae
  exact (F.realSpectralPVM hFsa).ae_diag_of_ae ψ hae

private lemma integrable_pow_realSpectralPVM_diag {F : ℋ →L[ℂ] ℋ} (hF : F.IsPositive)
    (k : ℕ) (ψ : ℋ) :
    Integrable (fun t : ℝ ↦ t ^ k) ((F.realSpectralPVM hF.isSelfAdjoint).diag ψ) := by
  have hFsa := hF.isSelfAdjoint
  have := hFsa.isStarNormal
  rw [F.realSpectralPVM_diag hFsa ψ]
  have hmeas_re : Measurable (fun z : _root_.spectrum ℂ F ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [integrable_map_measure (continuous_pow k).aestronglyMeasurable hmeas_re.aemeasurable]
  refine Integrable.of_bound ((continuous_pow k).comp
      (Complex.continuous_re.comp continuous_subtype_val)).aestronglyMeasurable (‖F‖ ^ k)
      (Eventually.of_forall fun z ↦ ?_)
  by_cases hH : Nontrivial ℋ
  · rw [Function.comp_apply, Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.2)) k
  · have : Subsingleton ℋ := not_nontrivial_iff_subsingleton.1 hH
    exact False.elim (by simpa [spectrum.of_subsingleton] using z.2)

/-- **Bounded positive operator Jensen inequality** for unit states `‖ψ‖ = 1`:
`((⟪ψ, F ψ⟫_ℂ).re) ^ k ≤ (⟪ψ, (F ^ k) ψ⟫_ℂ).re` for `1 ≤ k`. -/
theorem re_inner_pow_ge_pow_re_inner {F : ℋ →L[ℂ] ℋ} (hF : F.IsPositive) {k : ℕ} (hk : 1 ≤ k)
    {ψ : ℋ} (hψ : ‖ψ‖ = 1) :
    ((⟪ψ, F ψ⟫_ℂ).re) ^ k ≤ (⟪ψ, (F ^ k) ψ⟫_ℂ).re := by
  have h1 := integral_pow_le_rpow_integral_pow (μ := (F.realSpectralPVM hF.isSelfAdjoint).diag ψ)
    (f := fun t : ℝ ↦ t) (k := 1) (n := k) le_rfl hk measurable_id.aestronglyMeasurable
    (ae_nonneg_realSpectralPVM_of_isPositive hF ψ)
    (integrable_pow_realSpectralPVM_diag hF k ψ)
  have hmass : ((F.realSpectralPVM hF.isSelfAdjoint).diag ψ).real Set.univ = 1 := by
    rw [(F.realSpectralPVM hF.isSelfAdjoint).diag_real_univ, hψ, one_pow]
  simp only [pow_one, Nat.cast_one, hmass, Real.one_rpow, one_mul] at h1
  have hF1 : (⟪ψ, F ψ⟫_ℂ).re = ∫ t : ℝ, t ∂((F.realSpectralPVM hF.isSelfAdjoint).diag ψ) := by
    simpa only [pow_one] using re_inner_pow_eq_integral_realSpectralPVM hF 1 ψ
  have hFk := re_inner_pow_eq_integral_realSpectralPVM hF k ψ
  rw [← hF1, ← hFk] at h1
  have hnnk : 0 ≤ (⟪ψ, (F ^ k) ψ⟫_ℂ).re := by
    rw [hFk]
    exact integral_nonneg_of_ae
      ((ae_nonneg_realSpectralPVM_of_isPositive hF ψ).mono fun t ht ↦ pow_nonneg ht k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp := pow_le_pow_left₀ (hF.re_inner_nonneg_right ψ) h1 k
  rwa [← Real.rpow_natCast ((⟪ψ, (F ^ k) ψ⟫_ℂ).re ^ (1 / (k : ℝ))) k,
    ← Real.rpow_mul hnnk, one_div_mul_cancel hk_pos.ne', Real.rpow_one] at hp

/-- **Bounded positive operator power interpolation** for arbitrary vectors `ψ : ℋ` and `2 ≤ α`:
`Re ⟪ψ, F^(α - 1) ψ⟫ ≤ ‖ψ‖ ^ (2 / α) * (Re ⟪ψ, F^α ψ⟫) ^ (1 - 1 / α)`. -/
theorem re_inner_pow_sub_le {F : ℋ →L[ℂ] ℋ} (hF : F.IsPositive) {α : ℕ} (hα : 2 ≤ α) (ψ : ℋ) :
    (⟪ψ, (F ^ (α - 1)) ψ⟫_ℂ).re ≤
      ‖ψ‖ ^ ((2 : ℝ) / (α : ℝ)) * ((⟪ψ, (F ^ α) ψ⟫_ℂ).re) ^ (1 - 1 / (α : ℝ)) := by
  rw [re_inner_pow_eq_integral_realSpectralPVM hF (α - 1) ψ,
    re_inner_pow_eq_integral_realSpectralPVM hF α ψ]
  refine (integral_pow_sub_le_rpow_integral_pow hα measurable_id.aestronglyMeasurable
    (ae_nonneg_realSpectralPVM_of_isPositive hF ψ)
    (integrable_pow_realSpectralPVM_diag hF α ψ)).trans_eq ?_
  congr 1
  rw [(F.realSpectralPVM hF.isSelfAdjoint).diag_real_univ, ← Real.rpow_natCast ‖ψ‖ 2,
    ← Real.rpow_mul (norm_nonneg ψ)]
  congr 1; ring

private lemma rpow_two_div_mul_rpow_two_mul_one_sub {α : ℕ} (hα : 2 ≤ α) (r : ℝ) (hr : 0 ≤ r) :
    r ^ ((2 : ℝ) / (α : ℝ)) * r ^ (((2 : ℕ) : ℝ) * (1 - 1 / (α : ℝ))) = r ^ 2 := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hr0 : r = 0
  · subst hr0; rw [Real.zero_rpow (by positivity), zero_mul, sq, zero_mul]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [← Real.rpow_add hr_pos, ← Real.rpow_natCast r 2]
    congr 1; push_cast; field_simp [hα_pos.ne']; ring

/-- **Form-dominated bounded operator power interpolation**: if `0 < a`, `2 ≤ α`, `0 ≤ E`, and
`a * Re ⟪ψ, F^α ψ⟫ ≤ E * ‖ψ‖ ^ 2`, then
`Re ⟪ψ, F^(α - 1) ψ⟫ ≤ (E / a) ^ (1 - 1 / α) * ‖ψ‖ ^ 2`. -/
theorem re_inner_pow_sub_le_of_mul_le {F : ℋ →L[ℂ] ℋ} (hF : F.IsPositive) {α : ℕ} (hα : 2 ≤ α)
    {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) (ψ : ℋ)
    (hdom : a * (⟪ψ, (F ^ α) ψ⟫_ℂ).re ≤ E * ‖ψ‖ ^ 2) :
    (⟪ψ, (F ^ (α - 1)) ψ⟫_ℂ).re ≤ (E / a) ^ (1 - 1 / (α : ℝ)) * ‖ψ‖ ^ 2 := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_nn : 0 ≤ 1 - 1 / (α : ℝ) := by
    linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (α : ℝ) by exact_mod_cast (show 1 ≤ α by omega))
      hα_pos.le]
  have hFα_nn : 0 ≤ (⟪ψ, (F ^ α) ψ⟫_ℂ).re := by
    rw [re_inner_pow_eq_integral_realSpectralPVM hF α ψ]
    exact integral_nonneg_of_ae
      ((ae_nonneg_realSpectralPVM_of_isPositive hF ψ).mono fun t ht ↦ pow_nonneg ht α)
  have hdiv_le : (⟪ψ, (F ^ α) ψ⟫_ℂ).re ≤ (E / a) * ‖ψ‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' ha]; exact hdom
  calc (⟪ψ, (F ^ (α - 1)) ψ⟫_ℂ).re
      ≤ ‖ψ‖ ^ ((2 : ℝ) / (α : ℝ)) * ((⟪ψ, (F ^ α) ψ⟫_ℂ).re) ^ (1 - 1 / (α : ℝ)) :=
        re_inner_pow_sub_le hF hα ψ
    _ ≤ ‖ψ‖ ^ ((2 : ℝ) / (α : ℝ)) * ((E / a) * ‖ψ‖ ^ 2) ^ (1 - 1 / (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hFα_nn hdiv_le hexp_nn)
          (Real.rpow_nonneg (norm_nonneg ψ) _)
    _ = (E / a) ^ (1 - 1 / (α : ℝ)) * ‖ψ‖ ^ 2 := by
        rw [Real.mul_rpow (div_nonneg hE ha.le) (sq_nonneg ‖ψ‖)]
        conv_lhs => rw [← Real.rpow_natCast ‖ψ‖ 2, ← Real.rpow_mul (norm_nonneg ψ)]
        have h := rpow_two_div_mul_rpow_two_mul_one_sub hα ‖ψ‖ (norm_nonneg ψ)
        linear_combination (E / a) ^ (1 - 1 / (α : ℝ)) * h

end BoundedOperatorJensen

section UnboundedMultiplierInterpolation

variable {X : Type*} [MeasurableSpace X]

/-- Domain inclusion for real-multiplier powers on `L²(X, μ)`: if `k` is measurable and
`u ∈ (mulRealLp μ (fun x ↦ (k x) ^ α)).domain`, then
`u ∈ (mulRealLp μ (fun x ↦ (k x) ^ (α - 1))).domain`. -/
theorem mem_mulRealLp_domain_pow_sub (μ : Measure X) {k : X → ℝ} (hk : Measurable k)
    {α : ℕ} {u : Lp ℂ 2 μ} (hu : u ∈ (mulRealLp μ (fun x ↦ (k x) ^ α)).domain) :
    u ∈ (mulRealLp μ (fun x ↦ (k x) ^ (α - 1))).domain := by
  rw [mem_mulRealLp_domain_iff] at hu ⊢
  have hu_sq : Integrable (fun x ↦ ‖(u : X → ℂ) x‖ ^ 2) μ := memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable u) |>.mp (Lp.memLp u)
  have hu_α : Integrable (fun x ↦ |(k x) ^ α| ^ 2 * ‖(u : X → ℂ) x‖ ^ 2) μ := by
    refine (memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable)).mp hu |>.congr
      (Eventually.of_forall fun x ↦ ?_)
    simp [Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (((k x) ^ (α - 1) : ℝ) : ℂ) * (u : X → ℂ) x) μ :=
    (Complex.continuous_ofReal.measurable.comp (hk.pow_const (α - 1))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (hu_sq.add hu_α).mono'
    (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable hmeas)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, abs_pow, abs_pow]
  by_cases hkx : |k x| ≤ 1
  · have h1 : (|k x| ^ (α - 1)) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg (abs_nonneg _) _)
      (pow_le_one₀ (abs_nonneg _) hkx)
    nlinarith [sq_nonneg ‖(u : X → ℂ) x‖, pow_nonneg (pow_nonneg (abs_nonneg (k x)) α) 2]
  · push Not at hkx
    have h2 : (|k x| ^ (α - 1)) ^ 2 ≤ (|k x| ^ α) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _)
        (pow_le_pow_right₀ hkx.le (Nat.sub_le α 1)) 2
    nlinarith [sq_nonneg ‖(u : X → ℂ) x‖]

/-- **Unbounded real-multiplier power interpolation** on `L²(X, μ)` (`2 ≤ α`):
`‖mulRealLp μ (k^(α - 1)) u‖ ^ 2 ≤ ‖u‖ ^ (2 / α) * (‖mulRealLp μ (k^α) u‖ ^ 2) ^ (1 - 1 / α)`. -/
theorem norm_sq_mulRealLp_pow_sub_le (μ : Measure X) {k : X → ℝ} (hk : Measurable k)
    {α : ℕ} (hα : 2 ≤ α) {u : Lp ℂ 2 μ}
    (hu : u ∈ (mulRealLp μ (fun x ↦ (k x) ^ α)).domain) :
    ‖mulRealLp μ (fun x ↦ (k x) ^ (α - 1)) ⟨u, mem_mulRealLp_domain_pow_sub μ hk hu⟩‖ ^ 2 ≤
      ‖u‖ ^ ((2 : ℝ) / (α : ℝ)) *
        (‖mulRealLp μ (fun x ↦ (k x) ^ α) ⟨u, hu⟩‖ ^ 2) ^ (1 - 1 / (α : ℝ)) := by
  let ν : Measure X := μ.withDensity (fun x ↦ ENNReal.ofReal (‖(u : X → ℂ) x‖ ^ 2))
  have hdens_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (‖(u : X → ℂ) x‖ ^ 2)) μ :=
    ((Lp.aestronglyMeasurable u).norm.pow 2).aemeasurable.ennreal_ofReal
  have hν_univ : ν Set.univ = ‖u‖ₑ ^ 2 := by
    have h1 : (ν.map k) Set.univ = ν Set.univ := by
      rw [Measure.map_apply hk MeasurableSet.univ, preimage_univ]
    rw [← h1, ← mulRealLpPVM_diag μ k hk u, (mulRealLpPVM μ k hk).diag_univ]
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.pow_lt_top (eNorm_lt_top)⟩
  have hν_real : ν.real Set.univ = ‖u‖ ^ 2 := by
    rw [measureReal_def, hν_univ, ENNReal.toReal_pow, toReal_eNorm]
  let f : X → ℝ := fun x ↦ (k x) ^ 2
  have hf_meas : Measurable f := hk.pow_const 2
  have hf0 : ∀ᵐ x ∂ν, 0 ≤ f x := Eventually.of_forall fun x ↦ sq_nonneg (k x)
  have hnorm_eq (m : ℕ) (hm : u ∈ (mulRealLp μ (fun x ↦ (k x) ^ m)).domain) :
      ‖mulRealLp μ (fun x ↦ (k x) ^ m) ⟨u, hm⟩‖ ^ 2 = ∫ x, (f x) ^ m ∂ν := by
    rw [norm_sq_mulRealLp_eq_integral_diag μ (fun x ↦ (k x) ^ m) (hk.pow_const m) ⟨u, hm⟩,
      mulRealLpPVM_diag,
      integral_map (hk.pow_const m).aemeasurable (continuous_pow 2).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [f]; ring)
  have hfα_int : Integrable (fun x ↦ (f x) ^ α) ν := by
    rw [integrable_withDensity_iff_integrable_smul₀' hdens_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hmem := (mem_mulRealLp_domain_iff μ (fun x ↦ (k x) ^ α) u).mp hu
    have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    refine hint.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f]
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hnorm_eq (α - 1) (mem_mulRealLp_domain_pow_sub μ hk hu), hnorm_eq α hu]
  refine (integral_pow_sub_le_rpow_integral_pow hα hf_meas.aestronglyMeasurable hf0
    hfα_int).trans_eq ?_
  congr 1
  rw [hν_real, ← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u)]
  congr 1; ring

/-- **Form-dominated unbounded multiplier squared-norm interpolation**: if `0 < a`, `2 ≤ α`,
`0 ≤ E`, and `a * ‖mulRealLp μ (k^α) u‖ ^ 2 ≤ E * ‖u‖ ^ 2`, then
`‖mulRealLp μ (k^(α - 1)) u‖ ^ 2 ≤ (E / a) ^ (1 - 1 / α) * ‖u‖ ^ 2`. -/
theorem norm_sq_mulRealLp_pow_sub_le_of_mul_le (μ : Measure X) {k : X → ℝ} (hk : Measurable k)
    {α : ℕ} (hα : 2 ≤ α) {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) {u : Lp ℂ 2 μ}
    (hu : u ∈ (mulRealLp μ (fun x ↦ (k x) ^ α)).domain)
    (hdom : a * ‖mulRealLp μ (fun x ↦ (k x) ^ α) ⟨u, hu⟩‖ ^ 2 ≤ E * ‖u‖ ^ 2) :
    ‖mulRealLp μ (fun x ↦ (k x) ^ (α - 1)) ⟨u, mem_mulRealLp_domain_pow_sub μ hk hu⟩‖ ^ 2 ≤
      (E / a) ^ (1 - 1 / (α : ℝ)) * ‖u‖ ^ 2 := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_nn : 0 ≤ 1 - 1 / (α : ℝ) := by
    linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (α : ℝ) by exact_mod_cast (show 1 ≤ α by omega))
      hα_pos.le]
  have hdiv_le : ‖mulRealLp μ (fun x ↦ (k x) ^ α) ⟨u, hu⟩‖ ^ 2 ≤ (E / a) * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' ha]; exact hdom
  calc ‖mulRealLp μ (fun x ↦ (k x) ^ (α - 1)) ⟨u, mem_mulRealLp_domain_pow_sub μ hk hu⟩‖ ^ 2
      ≤ ‖u‖ ^ ((2 : ℝ) / (α : ℝ)) *
          (‖mulRealLp μ (fun x ↦ (k x) ^ α) ⟨u, hu⟩‖ ^ 2) ^ (1 - 1 / (α : ℝ)) :=
        norm_sq_mulRealLp_pow_sub_le μ hk hα hu
    _ ≤ ‖u‖ ^ ((2 : ℝ) / (α : ℝ)) * ((E / a) * ‖u‖ ^ 2) ^ (1 - 1 / (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _) hdiv_le hexp_nn)
          (Real.rpow_nonneg (norm_nonneg u) _)
    _ = (E / a) ^ (1 - 1 / (α : ℝ)) * ‖u‖ ^ 2 := by
        rw [Real.mul_rpow (div_nonneg hE ha.le) (sq_nonneg ‖u‖)]
        conv_lhs => rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u)]
        have h := rpow_two_div_mul_rpow_two_mul_one_sub hα ‖u‖ (norm_nonneg u)
        linear_combination (E / a) ^ (1 - 1 / (α : ℝ)) * h

/-- **Form-dominated unbounded multiplier norm interpolation**: square-root form of
`norm_sq_mulRealLp_pow_sub_le_of_mul_le`. -/
theorem norm_mulRealLp_pow_sub_le_of_mul_le (μ : Measure X) {k : X → ℝ} (hk : Measurable k)
    {α : ℕ} (hα : 2 ≤ α) {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) {u : Lp ℂ 2 μ}
    (hu : u ∈ (mulRealLp μ (fun x ↦ (k x) ^ α)).domain)
    (hdom : a * ‖mulRealLp μ (fun x ↦ (k x) ^ α) ⟨u, hu⟩‖ ^ 2 ≤ E * ‖u‖ ^ 2) :
    ‖mulRealLp μ (fun x ↦ (k x) ^ (α - 1)) ⟨u, mem_mulRealLp_domain_pow_sub μ hk hu⟩‖ ≤
      ((E / a) ^ (1 - 1 / (α : ℝ))).sqrt * ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Real.rpow_nonneg (div_nonneg hE ha.le) _)]
  exact norm_sq_mulRealLp_pow_sub_le_of_mul_le μ hk hα ha hE hu hdom

end UnboundedMultiplierInterpolation

section ConcaveSumAndPrefactors

/-- **Concave finite-sum maximization** for many-body low-energy typical velocity: for `N ≥ 1`,
`0 ≤ p ≤ 1`, nonnegative single-particle energies `ε : Fin N → ℝ`, and `∑ i, ε i ≤ E`,
`∑ i, (ε i) ^ p ≤ N * (E / N) ^ p`. -/
theorem sum_rpow_lowEnergy_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ε : Fin N → ℝ} (hε : ∀ i, 0 ≤ ε i) {E : ℝ} (hsum : ∑ i, ε i ≤ E) :
    ∑ i, (ε i) ^ p ≤ (N : ℝ) * (E / (N : ℝ)) ^ p := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := Real.concaveOn_rpow hp0 hp1
  let w : Fin N → ℝ := fun _ ↦ 1 / (N : ℝ)
  have hw1 : ∑ i ∈ Finset.univ, w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hj := hconc.le_map_sum (fun _ _ ↦ by dsimp only [w]; positivity) hw1 (fun i _ ↦ hε i)
  simp only [w, smul_eq_mul, ← Finset.mul_sum] at hj
  have havg_nn : 0 ≤ (1 / (N : ℝ)) * ∑ i, ε i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hε i)
  have havg_le : (1 / (N : ℝ)) * ∑ i, ε i ≤ E / (N : ℝ) := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hsum hN_pos.le
  have hmul := mul_le_mul_of_nonneg_left (hj.trans (Real.rpow_le_rpow havg_nn havg_le hp0))
    hN_pos.le
  rwa [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul] at hmul

/-- Attainment of the concave upper bound at equal single-particle energies `ε i = E / N`. -/
theorem sum_rpow_lowEnergy_eq_of_const {N : ℕ} (p E : ℝ) :
    ∑ _ : Fin N, (E / (N : ℝ)) ^ p = (N : ℝ) * (E / (N : ℝ)) ^ p := by
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Exact continuum butterfly-velocity prefactor identity (`a > 0`, `1 ≤ α`, `0 ≤ ε`):
`Real.sqrt (a * ε) * (ε / a) ^ ((α - 1) / (2 * α)) = a ^ (1 / (2 * α)) * ε ^ (1 - 1 / (2 * α))`. -/
theorem sqrt_mul_rpow_div_eq {a α ε : ℝ} (ha : 0 < a) (hα : 1 ≤ α) (hε : 0 ≤ ε) :
    Real.sqrt (a * ε) * (ε / a) ^ ((α - 1) / (2 * α)) =
      a ^ (1 / (2 * α)) * ε ^ (1 - 1 / (2 * α)) := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hexp_ne : 1 - 1 / (2 * α) ≠ 0 := by
    linarith [one_div_le_one_div_of_le two_pos (by linarith : (2 : ℝ) ≤ 2 * α)]
  by_cases hε0 : ε = 0
  · subst hε0; rw [mul_zero, Real.sqrt_zero, zero_mul, Real.zero_rpow hexp_ne, mul_zero]
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  rw [Real.sqrt_eq_rpow, Real.mul_rpow ha.le hε, Real.div_rpow hε ha.le,
    Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha,
    Real.rpow_def_of_pos hε_pos, Real.rpow_def_of_pos hε_pos, Real.rpow_def_of_pos hε_pos]
  calc (Real.exp (Real.log a * (1 / 2)) * Real.exp (Real.log ε * (1 / 2))) *
        (Real.exp (Real.log ε * ((α - 1) / (2 * α))) /
          Real.exp (Real.log a * ((α - 1) / (2 * α))))
      = (Real.exp (Real.log a * (1 / 2)) / Real.exp (Real.log a * ((α - 1) / (2 * α)))) *
          (Real.exp (Real.log ε * (1 / 2)) * Real.exp (Real.log ε * ((α - 1) / (2 * α)))) := by
        ring
    _ = Real.exp (Real.log a * (1 / (2 * α))) * Real.exp (Real.log ε * (1 - 1 / (2 * α))) := by
        rw [← Real.exp_sub, ← Real.exp_add]; congr 2 <;> (field_simp [hα_pos.ne']; ring)

/-- Exact lattice butterfly-velocity prefactor identity (`a > 0`, `1 ≤ α`, `0 ≤ ε`):
`Real.sqrt (ε / a) * (ε / a) ^ (1 - 1 / α) = a ^ (1 / α - 3 / 2) * ε ^ (3 / 2 - 1 / α)`. -/
theorem sqrt_div_mul_rpow_div_eq {a α ε : ℝ} (ha : 0 < a) (hα : 1 ≤ α) (hε : 0 ≤ ε) :
    Real.sqrt (ε / a) * (ε / a) ^ (1 - 1 / α) =
      a ^ (1 / α - 3 / 2) * ε ^ (3 / 2 - 1 / α) := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hexp_ne : (3 : ℝ) / 2 - 1 / α ≠ 0 := by linarith [div_le_one_of_le₀ hα hα_pos.le]
  by_cases hε0 : ε = 0
  · subst hε0; rw [zero_div, Real.sqrt_zero, zero_mul, Real.zero_rpow hexp_ne, mul_zero]
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  rw [Real.sqrt_eq_rpow, Real.div_rpow hε ha.le, Real.div_rpow hε ha.le,
    Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha,
    Real.rpow_def_of_pos hε_pos, Real.rpow_def_of_pos hε_pos, Real.rpow_def_of_pos hε_pos]
  calc (Real.exp (Real.log ε * (1 / 2)) / Real.exp (Real.log a * (1 / 2))) *
        (Real.exp (Real.log ε * (1 - 1 / α)) / Real.exp (Real.log a * (1 - 1 / α)))
      = (1 / (Real.exp (Real.log a * (1 / 2)) * Real.exp (Real.log a * (1 - 1 / α)))) *
          (Real.exp (Real.log ε * (1 / 2)) * Real.exp (Real.log ε * (1 - 1 / α))) := by
        ring
    _ = Real.exp (Real.log a * (1 / α - 3 / 2)) * Real.exp (Real.log ε * (3 / 2 - 1 / α)) := by
        rw [← Real.exp_add, one_div, ← Real.exp_neg, ← Real.exp_add]
        congr 2 <;> (field_simp [hα_pos.ne']; ring)

end ConcaveSumAndPrefactors

end JensenAndInterpolation

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma isNonnegative_mulRealLp_sq (μ : Measure ℝ) :
    (mulRealLp μ (fun x : ℝ ↦ x ^ 2)).IsNonnegative := by
  intro u
  change 0 * ‖(u : Lp ℂ 2 μ)‖ ^ 2 ≤ (⟪(u : Lp ℂ 2 μ), mulRealLp μ (fun x : ℝ ↦ x ^ 2) u⟫_ℂ).re
  rw [zero_mul,
    inner_mulRealLp_eq_integral_diag μ (fun x : ℝ ↦ x ^ 2) (continuous_pow 2).measurable,
    integral_complex_ofReal, Complex.ofReal_re, mulRealLpPVM_diag,
    integral_map (f := fun t : ℝ ↦ t) (continuous_pow 2).aemeasurable
      measurable_id.aestronglyMeasurable]
  exact integral_nonneg fun x ↦ sq_nonneg x

/-- Concrete intended-domain non-vacuity witness on the infinite-dimensional Hilbert space
`L²((0, ∞), dx)` for the unbounded nonnegative self-adjoint multiplication Hamiltonian
`H₀(x) = x ^ 2`: `H₀` is self-adjoint and nonnegative, and there exists a nonzero state `ψ` fixed
by `lowEnergyProj H₀ _ 1` satisfying the low-energy bound, unitary domain invariance, and thermal
smoothing. -/
theorem exists_unbounded_lowEnergy_witness :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    let H₀ := mulRealLp μ₀ (fun x : ℝ ↦ x ^ 2)
    have hH₀ : IsSelfAdjoint H₀ := isSelfAdjoint_mulRealLp μ₀ _ (continuous_pow 2).aemeasurable
    Nontrivial (Lp ℂ 2 μ₀) ∧
      ∃ hH₀_nn : H₀.IsNonnegative,
      ∃ ψ : Lp ℂ 2 μ₀,
        ψ ≠ 0 ∧
        lowEnergyProj H₀ hH₀ 1 ψ = ψ ∧
        (⟪lowEnergyProj H₀ hH₀ 1 ψ,
          H₀ ⟨lowEnergyProj H₀ hH₀ 1 ψ,
            lowEnergyProj_mem_domain hH₀ hH₀_nn zero_le_one ψ⟩⟫_ℂ).re ≤ ‖ψ‖ ^ 2 ∧
        (∀ t : ℝ, timeEvolution H₀ hH₀ t ψ ∈ H₀.domain) ∧
        (∀ β : ℝ, 0 < β → thermalSemigroup H₀ hH₀ β ψ ∈ H₀.domain) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let H₀ := mulRealLp μ₀ (fun x : ℝ ↦ x ^ 2)
  have hH₀ : IsSelfAdjoint H₀ := isSelfAdjoint_mulRealLp μ₀ _ (continuous_pow 2).aemeasurable
  have hH₀_nn : H₀.IsNonnegative := isNonnegative_mulRealLp_sq μ₀
  have hfin : μ₀ (Set.Ioc 0 1) ≠ ∞ := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]; simp
  let u₀ : Lp ℂ 2 μ₀ := indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℂ)
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hnorm : ‖u₀‖ = 0 := by rw [h0, norm_zero]
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul] at hnorm
    have hreal : μ₀.real (Set.Ioc 0 1) = 1 := by
      rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self, Real.volume_Ioc]
      norm_num
    rw [hreal, Real.one_rpow] at hnorm; norm_num at hnorm
  have hpvm_eq : H₀.realSpectralPVM hH₀ = mulRealLpPVM μ₀ (fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).measurable := by
    symm
    refine H₀.eq_realSpectralPVM_of_integral_resolvent hH₀ (hz := by simp) ?_
    exact (resolvent_mulRealLp_eq_integral_mulRealLpPVM μ₀ (fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).measurable (by simp)).symm
  have hproj_u₀ : lowEnergyProj H₀ hH₀ 1 u₀ = u₀ := by
    rw [lowEnergyProj_def, hpvm_eq]
    refine Lp.ext ?_
    filter_upwards [mulRealLpPVM_proj_apply_ae μ₀ (fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).measurable measurableSet_Iic u₀,
      indicatorConstLp_coeFn (p := 2) (μ := μ₀) (hs := measurableSet_Ioc) (hμs := hfin)
        (c := (1 : ℂ))] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · have hmem : x ∈ (fun y : ℝ ↦ y ^ 2) ⁻¹' Set.Iic 1 := by
        simp only [mem_preimage, mem_Iic]; nlinarith [hx.1, hx.2]
      rw [indicator_of_mem hmem]
    · have hu0x : (u₀ : ℝ → ℂ) x = 0 := by
        change (indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℂ) : ℝ → ℂ) x = 0
        rw [h2, indicator_of_notMem hx]
      by_cases hm : x ∈ (fun y : ℝ ↦ y ^ 2) ⁻¹' Set.Iic 1
      · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm, hu0x]
  refine ⟨nontrivial_lp_two_volume_Ioi_zero, hH₀_nn, u₀, hu₀_ne, hproj_u₀, ?_,
    fun t ↦ timeEvolution_mem_domain hH₀ t
      (hproj_u₀ ▸ lowEnergyProj_mem_domain hH₀ hH₀_nn zero_le_one u₀),
    fun _ hβ ↦ thermalSemigroup_mem_domain hH₀ hH₀_nn hβ u₀⟩
  exact (re_inner_apply_lowEnergyProj_le hH₀ hH₀_nn zero_le_one u₀).trans_eq
    (by rw [hproj_u₀, one_mul])

end NonVacuityWitnesses

end Papers.arxiv_2310_02856
