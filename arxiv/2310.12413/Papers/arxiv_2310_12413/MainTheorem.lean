module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengle Zhang, Jiazu Zhou, "An affine
   isoperimetric inequality for log-concave functions", arXiv:2310.12413,
   https://arxiv.org/abs/2310.12413, DOI: https://doi.org/10.1016/j.aam.2025.102956. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12413.CenteredSimplex
public import Papers.arxiv_2310_12413.TransportEquality

import PaperLib.Geometry.Convex.LpProjectionBody.Bodies
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Functional LYZ Polar Inequality (Theorem 5.1) and Polar-Simplex Rigidity

This module establishes the main functional affine isoperimetric inequality of Zengle Zhang and
Jiazu Zhou, *An affine isoperimetric inequality for log-concave functions* (`arXiv:2310.12413`,
Section 1 `L140--156` and Section 5 `L788--865`):

- **Critical level $t$ (`L141`, `L792`)**: `polarSupportSup`
  $\sup \{\varphi^*(x / \varphi^*(x)) : x \in \mathrm{supp}(\mu_f)\}$, `criticalPolarLevel`
  $t = \exp(-\mathrm{polarSupportSup}\,\varphi)$ (`0` when the supremum is $+\infty$), and sharp
  lower-bound constant `functionalLyzLowerBound`.
- **Main Theorem**:
  - Level-generalized inequality and polar-simplex rigidity
    (`functional_lyz_polar_inequality_of_level`).
  - Real-valued inequality `functional_lyz_polar_inequality` for finite `polarSupportSup φ`.

The strict infinite-product theorem (`polarSupportSup φ = ⊤`), the unconditional extended-real
inequality, the classical Lutwak--Yang--Zhang polar inequality, the equality
characterizations (`L863--931`), and the radial-splitting counterexample witnessing
`README.md#formalization-notes`
Discrepancy 2 are proved in `Papers.arxiv_2310_12413.EqualityAndPolar`.

## Main declarations

- `Papers.arxiv_2310_12413.polarSupportSup`, `Papers.arxiv_2310_12413.criticalPolarLevel`,
  `Papers.arxiv_2310_12413.functionalLyzLowerBound`
- `Papers.arxiv_2310_12413.criticalPolarLevel_nonneg_and_bound`
- `Papers.arxiv_2310_12413.functional_lyz_polar_inequality_of_level`,
  `Papers.arxiv_2310_12413.functional_lyz_polar_inequality`

## Source correspondence

Corresponds to `Functional-LYZ-Inequality.tex` (`arXiv:2310.12413`), Section 1 (`L140--156`) and
Section 5 (`L788--865`).

## Formalization Notes

See `Papers.arxiv_2310_12413.EqualityAndPolar` and `README.md#formalization-notes` for
Discrepancy 2 (`L863` equality step).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_12413

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal Gradient InnerProductSpace Matrix Pointwise RealInnerProductSpace
  Topology

/-! ### 1. Critical level $t$ and sharp lower-bound constant -/

/-- Supremum $\sup \{\varphi^*(x / \varphi^*(x)) : x \in \mathrm{supp}(\mu_f)\}$ in `EReal`
(`L141`, `L792`). -/
def polarSupportSup {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) : EReal :=
  ⨆ x ∈ (surfaceAreaMeasure φ).support,
    legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x)

/-- Definitional unfolding of `polarSupportSup`. -/
theorem polarSupportSup_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    polarSupportSup φ =
      ⨆ x ∈ (surfaceAreaMeasure φ).support,
        legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x) := by
  rfl

/-- Critical upper-level-set threshold $t \in [0, \infty)$ defined by
$-\log t = \sup \{\varphi^*(x / \varphi^*(x)) : x \in \mathrm{supp}(\mu_f)\}$ (`L141`, `L792`), with
$t = 0$ when the supremum is $+\infty$. -/
def criticalPolarLevel {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  if polarSupportSup φ = ⊤ then 0 else Real.exp (-(polarSupportSup φ).toReal)

/-- Definitional unfolding of `criticalPolarLevel`. -/
theorem criticalPolarLevel_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    criticalPolarLevel φ =
      if polarSupportSup φ = ⊤ then 0 else Real.exp (-(polarSupportSup φ).toReal) := by
  rfl

/-- Sharp right-hand side constant of inequality `(1.4)` / `(5.5)`:
$$C_{\mathrm{LYZ}}(n)
  = \frac{8^{n/2} (n + 1)^{(n+1)/2} \Gamma(n/2 + 1) \omega_n}{n! \, n^n}.$$ -/
def functionalLyzLowerBound (n : ℕ) : ℝ :=
  (8 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) *
    Real.Gamma ((n : ℝ) / 2 + 1) * unitBallVolume n /
      ((n.factorial : ℝ) * (n : ℝ) ^ n)

/-- Definitional unfolding of `functionalLyzLowerBound`. -/
theorem functionalLyzLowerBound_def (n : ℕ) :
    functionalLyzLowerBound n =
      (8 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) *
        Real.Gamma ((n : ℝ) / 2 + 1) * unitBallVolume n /
          ((n.factorial : ℝ) * (n : ℝ) ^ n) := by
  rfl

/-- Strict positivity of `functionalLyzLowerBound n` for $n \ge 1$. -/
theorem functionalLyzLowerBound_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < functionalLyzLowerBound n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [functionalLyzLowerBound_def]
  positivity

/-- Nonnegativity and support bound for `criticalPolarLevel φ`. -/
theorem criticalPolarLevel_nonneg_and_bound {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ) :
    0 ≤ criticalPolarLevel φ ∧
      ((polarSupportSup φ ≠ ⊤ ↔ 0 < criticalPolarLevel φ) ∧
        (0 < criticalPolarLevel φ → ∀ x ∈ (surfaceAreaMeasure φ).support,
          legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x) ≤
            (-Real.log (criticalPolarLevel φ) : ℝ))) := by
  have hsupp_ne : (surfaceAreaMeasure φ).support.Nonempty := by
    have : IsFiniteMeasure (surfaceAreaMeasure φ) := (isFiniteMeasure_surfaceAreaMeasure hφ).1
    have hpos : 0 < (surfaceAreaMeasure φ) Set.univ := by
      rw [surfaceAreaMeasure_def, Measure.map_apply
        (measurable_gradient φ)
        MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
      have hpos_vol : 0 < ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-φ x) := by
        rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hφ.integrable]
        have hsupp_e : Function.support (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-φ x)) =
            Set.univ := Set.ext fun x ↦ by simp [(Real.exp_pos _).ne']
        rw [hsupp_e]
        exact isOpen_univ.measure_pos volume ⟨0, trivial⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hφ.integrable
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_pos.mpr hpos_vol
    obtain ⟨x₀, _, hx₀⟩ := Measure.nonempty_inter_support_of_pos hpos
    exact ⟨x₀, hx₀⟩
  have hne_bot : polarSupportSup φ ≠ ⊥ := by
    obtain ⟨x₀, hx₀⟩ := hsupp_ne
    intro hbot
    have hle : legendreTransform φ (((legendreTransform φ x₀).toReal)⁻¹ • x₀) ≤
        polarSupportSup φ :=
      le_biSup (fun x ↦ legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x)) hx₀
    rw [hbot, le_bot_iff] at hle
    exact legendreTransform_ne_bot φ _ hle
  refine ⟨by rw [criticalPolarLevel]; split_ifs <;> positivity, ⟨?_, ?_⟩⟩
  · rw [criticalPolarLevel]
    by_cases htop : polarSupportSup φ = ⊤
    · simp [htop]
    · simp [htop, Real.exp_pos]
  · intro ht_pos x hx
    have htop : polarSupportSup φ ≠ ⊤ := by
      intro ht; simp [criticalPolarLevel, ht] at ht_pos
    rw [criticalPolarLevel]
    simp only [htop, ↓reduceIte, Real.log_exp, neg_neg, EReal.coe_toReal htop hne_bot]
    exact le_biSup (fun z ↦ legendreTransform φ (((legendreTransform φ z).toReal)⁻¹ • z)) hx

/-! ### 2. Automatic $\mu_f$-a.e. finiteness, moment integrability, and isotropic reduction -/

private lemma legendreTransform_ne_top_ae_surfaceAreaMeasure {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ) :
    ∀ᵐ x ∂(surfaceAreaMeasure φ), legendreTransform φ x ≠ ⊤ := by
  have hmeas_top : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | legendreTransform φ x = ⊤} := by
    have heq : {x : EuclideanSpace ℝ (Fin n) | legendreTransform φ x = ⊤} =
        ⋂ k : ℕ, ({x | legendreTransform φ x ≤ (k : ℝ)})ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, not_le]
      constructor
      · intro hx k; rw [hx]; exact EReal.coe_lt_top k
      · intro hall
        by_contra hne
        lift legendreTransform φ x to ℝ using ⟨hne, legendreTransform_ne_bot φ x⟩ with r hr
        obtain ⟨k, hk⟩ := exists_nat_gt r
        exact not_lt_of_ge (EReal.coe_le_coe_iff.mpr hk.le) (hall k)
    rw [heq]
    exact MeasurableSet.iInter fun k ↦
      ((lowerSemicontinuous_legendreTransform φ).isClosed_preimage
        (k : ℝ)).isOpen_compl.measurableSet
  have hset_eq : {x : EuclideanSpace ℝ (Fin n) | ¬legendreTransform φ x ≠ ⊤} =
      {x | legendreTransform φ x = ⊤} := by ext x; simp
  rw [ae_iff, hset_eq]
  rw [surfaceAreaMeasure_def, Measure.map_apply
    (measurable_gradient φ) hmeas_top,
    withDensity_apply _
      (hmeas_top.preimage
        (measurable_gradient φ))]
  have hnull : volume ((gradient φ) ⁻¹' {x | legendreTransform φ x = ⊤}) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_)
      (ae_iff.mp (ae_differentiableAt_of_convexOn_univ hφ.convexOn))
    intro hd
    change legendreTransform φ (gradient φ y) = ⊤ at hy
    rw [legendreTransform_gradient_eq hφ.convexOn hd] at hy
    exact EReal.coe_ne_top _ hy
  exact setLIntegral_measure_zero _ _ hnull

private lemma integrable_norm_sq_inv_legendre_of_pos_level {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < legendreTransform φ x)
    {t : ℝ} (ht : 0 < t)
    (hsupp : ∀ x ∈ (surfaceAreaMeasure φ).support,
      legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x) ≤ (-Real.log t : ℝ)) :
    Integrable (fun x ↦ ‖x‖ ^ 2 * ((legendreTransform φ x).toReal)⁻¹)
      (surfaceAreaMeasure φ) := by
  obtain ⟨hcpt, _⟩ := isCompact_and_convex_upperLevelSet_polarLogConcave hφ.convexOn ht
  obtain ⟨R, hR_pos, hR⟩ := hcpt.isBounded.exists_pos_norm_le
  have hlsc_int := integrable_legendreTransform_surfaceAreaMeasure hφ
  have hfn_meas : Measurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 * ((legendreTransform φ x).toReal)⁻¹) :=
    (continuous_norm.pow 2).measurable.mul
      ((lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal.inv)
  refine (hlsc_int.norm.const_mul (R ^ 2)).mono' hfn_meas.aestronglyMeasurable ?_
  filter_upwards [(surfaceAreaMeasure φ).support_mem_ae,
    legendreTransform_ne_top_ae_surfaceAreaMeasure hφ] with x hx_supp hx_fin
  by_cases hx0 : x = 0
  · subst hx0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · have hs_pos : 0 < (legendreTransform φ x).toReal := EReal.toReal_pos (hpos x hx0) hx_fin
    have hw_mem : ((legendreTransform φ x).toReal)⁻¹ • x ∈
        upperLevelSet (polarLogConcave φ) t :=
      (mem_upperLevelSet_polarLogConcave_iff φ ht).mpr (hsupp x hx_supp)
    have hw_le : ‖((legendreTransform φ x).toReal)⁻¹ • x‖ ≤ R := hR _ hw_mem
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)] at hw_le
    have hx_le : ‖x‖ ≤ R * (legendreTransform φ x).toReal := by
      have h1 := mul_le_mul_of_nonneg_left hw_le hs_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, mul_comm] at h1
    have hsq_le : ‖x‖ ^ 2 ≤ R ^ 2 * (legendreTransform φ x).toReal ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg x) hx_le 2).trans_eq (mul_pow _ _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hs_pos.le)),
      Real.norm_of_nonneg hs_pos.le]
    calc ‖x‖ ^ 2 * ((legendreTransform φ x).toReal)⁻¹
        ≤ (R ^ 2 * (legendreTransform φ x).toReal ^ 2) *
            ((legendreTransform φ x).toReal)⁻¹ :=
          mul_le_mul_of_nonneg_right hsq_le (inv_nonneg.mpr hs_pos.le)
      _ = R ^ 2 * (legendreTransform φ x).toReal := by
          field_simp [hs_pos.ne']

/-- Surface area measure equivariance under $T \in \mathrm{GL}(n)$:
$\mu_{f \circ T} = |(\det T)^{-1}| \cdot (T^t)_\# \mu_f$. -/
private lemma surfaceAreaMeasure_comp_linearEquiv {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    surfaceAreaMeasure (φ ∘ T) =
      ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹| •
        (surfaceAreaMeasure φ).map (invAdjointEquiv T).symm := by
  have hdet : LinearMap.det T.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' T).ne_zero
  have hgrad_m : Measurable (gradient φ) :=
    measurable_gradient φ
  have hgradT_m : Measurable (gradient (φ ∘ T)) := measurable_gradient (φ ∘ T)
  have hS_m : Measurable
      ((invAdjointEquiv T).symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (invAdjointEquiv T).symm.toContinuousLinearEquiv.continuous.measurable
  have hT_m : Measurable (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    T.toContinuousLinearEquiv.continuous.measurable
  have hw_m : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (Real.exp (-φ z))) :=
    (Real.continuous_exp.comp
      (continuous_of_convexOn_univ hφ.convexOn).neg).measurable.ennreal_ofReal
  have hae_grad : gradient (φ ∘ T) =ᵐ[volume.withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp (-(φ ∘ T) y)))]
      fun y ↦ (invAdjointEquiv T).symm (gradient φ (T y)) :=
    withDensity_absolutelyContinuous _ _ (gradient_comp_linearEquiv_ae hφ.convexOn T)
  ext A hA
  rw [surfaceAreaMeasure_def, Measure.map_congr hae_grad,
    show (fun y ↦ (invAdjointEquiv T).symm (gradient φ (T y))) =
      ((invAdjointEquiv T).symm ∘ gradient φ) ∘ T from rfl,
    ← Measure.map_map (hS_m.comp hgrad_m) hT_m,
    Measure.map_apply (hS_m.comp hgrad_m) hA,
    smul_apply, Measure.map_apply hS_m hA, surfaceAreaMeasure_def,
    Measure.map_apply hgrad_m (hS_m hA)]
  -- Compare `(volume.withDensity (exp ∘ (-φ ∘ T))).map T` with `|det T|⁻¹ • volume.withDensity ...`
  have hmap_vol : Measure.map (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume =
      ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹| • volume :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).map_linearMap_addHaar_eq_smul_addHaar hdet
  let B := gradient φ ⁻¹' ((invAdjointEquiv T).symm ⁻¹' A)
  have hB : MeasurableSet B := (hS_m hA).preimage hgrad_m
  change (Measure.map (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-φ (T y)))))) B =
    ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹| •
      (volume.withDensity (fun z ↦ ENNReal.ofReal (Real.exp (-φ z)))) B
  rw [Measure.map_apply hT_m hB, withDensity_apply _ (hB.preimage hT_m),
    ← setLIntegral_map hB hw_m hT_m, hmap_vol, Measure.restrict_smul,
    lintegral_smul_measure, withDensity_apply _ hB]

/-- Linear normalization: for any $n \ge 1$ and positive-definite `lyzMatrix φ`, there exists
$T \in \mathrm{GL}(n)$ such that `lyzExponent (φ ∘ T) x = ‖x‖ ^ 2 / 2` for all $x \in \mathbb{R}^n$.
-/
private lemma exists_linearEquiv_isotropic_lyz {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < legendreTransform φ x)
    (hint : Integrable (fun x ↦ ‖x‖ ^ 2 * ((legendreTransform φ x).toReal)⁻¹)
      (surfaceAreaMeasure φ))
    (hM : (lyzMatrix φ).PosDef) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : EuclideanSpace ℝ (Fin n), lyzExponent (φ ∘ T) x = ‖x‖ ^ 2 / 2 := by
  let b := hM.isHermitian.eigenvectorBasis
  let ev := hM.isHermitian.eigenvalues
  have hev_pos : ∀ i : Fin n, 0 < ev i := fun i ↦ hM.eigenvalues_pos i
  let s : Fin n → ℝ := fun i ↦ Real.sqrt (2 * ev i)
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i ↦ Real.sqrt_pos.mpr (mul_pos two_pos (hev_pos i))
  let D : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x i / s i)
      map_add' := fun x y ↦ by ext i; simp [add_div]
      map_smul' := fun c x ↦ by ext i; simp [mul_div_assoc]
      invFun := fun z ↦ WithLp.toLp 2 (fun i ↦ s i * z i)
      left_inv := fun x ↦ by ext i; simp [mul_div_cancel₀ _ (hs_pos i).ne']
      right_inv := fun z ↦ by ext i; simp [mul_div_cancel_left₀ _ (hs_pos i).ne'] }
  let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    D.trans b.repr.symm.toLinearEquiv
  refine ⟨T, fun x ↦ ?_⟩
  rw [lyzExponent_comp_linearEquiv hφ T x, ← dotProduct_mulVec_lyzMatrix hpos hint (T x)]
  have hTx : T x = ∑ i : Fin n, (x i / s i) • b i := by
    apply b.repr.injective
    ext k
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    have h1 : b.repr (T x) = D x := b.repr.apply_symm_apply (D x)
    rw [h1]
    simp only [D, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      map_smul, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply,
      orthonormal_iff_ite.mp b.orthonormal]
    simp
  have hmul : lyzMatrix φ *ᵥ (T x).ofLp = ∑ i : Fin n, ((x i / s i) * ev i) • (b i).ofLp := by
    rw [hTx, WithLp.ofLp_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change lyzMatrix φ *ᵥ ((x i / s i) • (b i).ofLp) = ((x i / s i) * ev i) • (b i).ofLp
    rw [Matrix.mulVec_smul, hM.isHermitian.mulVec_eigenvectorBasis i, smul_smul]
  have hinner : dotProduct (T x).ofLp (lyzMatrix φ *ᵥ (T x).ofLp) =
      ⟪T x, WithLp.toLp 2 (lyzMatrix φ *ᵥ (T x).ofLp)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hinner, hmul]
  have htoLp_sum : WithLp.toLp 2 (∑ i : Fin n, ((x i / s i) * ev i) • (b i).ofLp) =
      ∑ i : Fin n, ((x i / s i) * ev i) • b i := by
    ext k; simp
  rw [htoLp_sum, hTx, sum_inner]
  have hsum_terms : (∑ i : Fin n,
      ⟪(x i / s i) • b i, ∑ j : Fin n, ((x j / s j) * ev j) • b j⟫) =
      ∑ i : Fin n, (x i) ^ 2 / 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum (𝕜 := ℝ), Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i i]
      simp only [↓reduceIte, mul_one]
      have hsq : s i * s i = 2 * ev i := Real.mul_self_sqrt (mul_pos two_pos (hev_pos i)).le
      have hev_ne : ev i ≠ 0 := (hev_pos i).ne'
      have hs_ne : s i ≠ 0 := (hs_pos i).ne'
      calc x i / s i * (x i / s i * ev i)
          = (x i) ^ 2 * ev i / (s i * s i) := by ring
        _ = (x i) ^ 2 / 2 := by rw [hsq]; field_simp [hev_ne]
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
      simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum_terms, ← Finset.sum_div, EuclideanSpace.norm_sq_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (Real.norm_eq_abs _ ▸ sq_abs _).symm

/-! ### 3. Core isotropic proof (`\Gamma_{-2} \psi = \gamma_n`) and polar-simplex rigidity -/

/-- Lift $(z, s) \in \mathbb{R}^n \times \mathbb{R}$ to $\mathbb{R}^{n+1}$. -/
private def liftCoord {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun k : Fin n ↦ z k) s)

private lemma liftCoord_castSucc {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) (k : Fin n) :
    liftCoord z s k.castSucc = z k := by
  simp [liftCoord, Fin.snoc_castSucc]

private lemma liftCoord_last {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    liftCoord z s (Fin.last n) = s := by
  simp [liftCoord, Fin.snoc_last]

private lemma projFirstCoords_liftCoord {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    projFirstCoords (liftCoord z s) = z := by
  ext k; simp [projFirstCoords_def, liftCoord_castSucc]

private lemma inner_liftCoord {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1)))
    (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ⟪y, liftCoord z s⟫ = ⟪projFirstCoords y, z⟫ + y (Fin.last n) * s := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct, dotProduct, Fin.sum_univ_castSucc,
    liftCoord_last, mul_comm s]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [liftCoord_castSucc, projFirstCoords_def, WithLp.ofLp_toLp]

private lemma norm_sq_liftCoord {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ‖liftCoord z s‖ ^ 2 = ‖z‖ ^ 2 + s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_liftCoord, projFirstCoords_liftCoord, liftCoord_last,
    real_inner_self_eq_norm_sq, ← sq s]

/-- Cone integral $\int_D e^{-z_{n+1}} \, \mathrm{d}z = (n/2)^n n! \, |A|$ (`L850--856`). -/
private lemma lintegral_cone_exp_neg_last {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_closed : IsClosed A) :
    let D : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      {w | 0 < w (Fin.last n) ∧ projFirstCoords w ∈ (((n : ℝ) / 2) * w (Fin.last n)) • A}
    MeasurableSet D ∧
      (∫⁻ w in D, ENNReal.ofReal (Real.exp (-w (Fin.last n)))) =
        ENNReal.ofReal (((n : ℝ) / 2) ^ n * (n.factorial : ℝ)) * volume A := by
  intro D
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hD_eq : D = {w | 0 < w (Fin.last n) ∧
      (((n : ℝ) / 2) * w (Fin.last n))⁻¹ • projFirstCoords w ∈ A} := by
    ext w
    simp only [D, mem_ofPred_eq]
    refine and_congr_right fun hw ↦ ?_
    have hc : (((n : ℝ) / 2) * w (Fin.last n)) ≠ 0 :=
      mul_ne_zero (div_ne_zero hn_pos.ne' two_ne_zero) hw.ne'
    exact mem_smul_set_iff_inv_smul_mem₀ hc A (projFirstCoords w)
  have hproj_cont : Continuous (projFirstCoords (n := n)) := by
    rw [show (projFirstCoords (n := n)) =
      fun y ↦ WithLp.toLp 2 (fun k : Fin n ↦ y k.castSucc) from funext projFirstCoords_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k ↦ (EuclideanSpace.proj k.castSucc).continuous)
  have hD_meas : MeasurableSet D := by
    rw [hD_eq]
    exact (measurableSet_lt measurable_const
        (EuclideanSpace.proj (Fin.last n)).continuous.measurable).inter
      (hA_closed.measurableSet.preimage
        (((measurable_const.mul (EuclideanSpace.proj (Fin.last n)).continuous.measurable).inv).smul
          hproj_cont.measurable))
  refine ⟨hD_meas, ?_⟩
  -- Measure-preserving equivalence `EuclideanSpace ℝ (Fin n) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin (n + 1))`
  let e_pi : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  let Γ : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    (((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)).trans
      (MeasurableEquiv.prodComm.trans e_pi.symm)).trans
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
  have hΓ_mp : MeasurePreserving Γ (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm.comp
        (Measure.measurePreserving_swap.comp
          ((PiLp.volume_preserving_ofLp (Fin n)).prod (MeasurePreserving.id volume))))
  have hΓ_apply : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, Γ p = liftCoord p.1 p.2 := by
    rintro ⟨v, r⟩
    ext m
    refine Fin.lastCases ?_ (fun k ↦ ?_) m
    · simp [Γ, e_pi, liftCoord, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
    · simp [Γ, e_pi, liftCoord, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  let g_ind : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ :=
    D.indicator fun w ↦ ENNReal.ofReal (Real.exp (-w (Fin.last n)))
  have hg_ind_meas : Measurable g_ind :=
    ((Real.continuous_exp.measurable.comp
      ((EuclideanSpace.proj (Fin.last n)).continuous.measurable.neg)).ennreal_ofReal).indicator
        hD_meas
  rw [← lintegral_indicator hD_meas]
  change (∫⁻ w, g_ind w) = _
  rw [← hΓ_mp.lintegral_comp hg_ind_meas]
  have hcomp_eq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g_ind (Γ p)) =
      fun p ↦ if 0 < p.2 ∧ p.1 ∈ (((n : ℝ) / 2) * p.2) • A then
        ENNReal.ofReal (Real.exp (-p.2)) else 0 := by
    ext ⟨v, r⟩
    have hmem : liftCoord v r ∈ D ↔ 0 < r ∧ v ∈ (((n : ℝ) / 2) * r) • A := by
      simp [D, liftCoord_last, projFirstCoords_liftCoord]
    by_cases h : 0 < r ∧ v ∈ (((n : ℝ) / 2) * r) • A
    · simp [g_ind, hΓ_apply, indicator_of_mem (hmem.mpr h), h, liftCoord_last]
    · simp [g_ind, hΓ_apply, indicator_of_notMem (h ∘ hmem.mp), h]
  have hprod_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      if 0 < p.2 ∧ p.1 ∈ (((n : ℝ) / 2) * p.2) • A then
        ENNReal.ofReal (Real.exp (-p.2)) else 0) := by
    rw [← hcomp_eq]; exact hg_ind_meas.comp Γ.measurable
  rw [hcomp_eq, MeasureTheory.lintegral_prod _ hprod_meas.aemeasurable, lintegral_lintegral_swap
    hprod_meas.aemeasurable]
  have hslice : ∀ r : ℝ,
      (∫⁻ v : EuclideanSpace ℝ (Fin n),
        if 0 < r ∧ v ∈ (((n : ℝ) / 2) * r) • A then ENNReal.ofReal (Real.exp (-r)) else 0) =
      (Ioi (0 : ℝ)).indicator (fun r ↦
        ENNReal.ofReal ((((n : ℝ) / 2) ^ n) * (r ^ n * Real.exp (-r))) * volume A) r := by
    intro r
    by_cases hr : 0 < r
    · rw [indicator_of_mem hr]
      have hc_pos : 0 < ((n : ℝ) / 2) * r := mul_pos (div_pos hn_pos two_pos) hr
      have hind_v : (fun v : EuclideanSpace ℝ (Fin n) ↦
          if 0 < r ∧ v ∈ (((n : ℝ) / 2) * r) • A then ENNReal.ofReal (Real.exp (-r)) else 0) =
          ((((n : ℝ) / 2) * r) • A).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-r))) := by
        ext v; by_cases hv : v ∈ (((n : ℝ) / 2) * r) • A <;> simp [hr, hv]
      have hmeas_sA : MeasurableSet ((((n : ℝ) / 2) * r) • A) := by
        have hpre : ((LinearMap.lsmul ℝ _ (((n : ℝ) / 2) * r)⁻¹) ⁻¹' A) =
            (((n : ℝ) / 2) * r) • A := by
          ext v; exact (mem_smul_set_iff_inv_smul_mem₀ hc_pos.ne' A v).symm
        rw [← hpre]
        exact hA_closed.measurableSet.preimage (continuous_const_smul _).measurable
      rw [hind_v, lintegral_indicator hmeas_sA, setLIntegral_const,
        Measure.addHaar_smul_of_nonneg volume hc_pos.le, finrank_euclideanSpace_fin,
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 2
      rw [mul_pow]; ring
    · rw [indicator_of_notMem hr]
      simp [hr]
  simp_rw [hslice]
  have hr_meas : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (((n : ℝ) / 2) ^ n * (r ^ n * Real.exp (-r)))) :=
    (measurable_const.mul
      ((measurable_id.pow_const n).mul
        (Real.continuous_exp.measurable.comp measurable_neg))).ennreal_ofReal
  rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ hr_meas]
  congr 1
  have hpull : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (((n : ℝ) / 2) ^ n * (r ^ n * Real.exp (-r))) =
        ENNReal.ofReal (((n : ℝ) / 2) ^ n) * ENNReal.ofReal (r ^ n * Real.exp (-r)) :=
    fun r _ ↦ ENNReal.ofReal_mul (pow_nonneg (div_nonneg hn_pos.le zero_le_two) n)
  have hgam_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ n * Real.exp (-r))) :=
    ((measurable_id.pow_const n).mul
      (Real.continuous_exp.measurable.comp measurable_neg)).ennreal_ofReal
  rw [setLIntegral_congr_fun measurableSet_Ioi hpull, lintegral_const_mul _ hgam_meas]
  have hs_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hgamma : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n * Real.exp (-r))) =
      ENNReal.ofReal (n.factorial : ℝ) := by
    have hcongr : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ n * Real.exp (-r)) =
          ENNReal.ofReal (Real.exp (-r) * r ^ (((n : ℝ) + 1) - 1)) := fun r _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hs_pos)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hr) _)),
      ← Real.Gamma_eq_integral hs_pos, Real.Gamma_nat_eq_factorial]
  rw [hgamma, ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hn_pos.le zero_le_two) n)]

/-- If an origin-interior `ConvexBody` $K_0$ is contained in a compact convex set $A$ of equal
Lebesgue volume, then $K_0 = A$. -/
private lemma eq_of_subset_of_volume_real_eq {n : ℕ}
    {K₀ : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K₀ : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K₀ : Set (EuclideanSpace ℝ (Fin n))))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hcpt : IsCompact A) (hconv : Convex ℝ A)
    (hsub : (K₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ A)
    (hvol : volume.real A = volume.real (K₀ : Set (EuclideanSpace ℝ (Fin n)))) :
    (K₀ : Set (EuclideanSpace ℝ (Fin n))) = A := by
  let E := EuclideanSpace ℝ (Fin n)
  refine Subset.antisymm hsub fun x hx ↦ ?_
  by_contra hx_not
  have hcont_seg : Continuous (fun t : ℝ ↦ (1 - t) • x) :=
    (continuous_const.sub continuous_id).smul continuous_const
  have hopen_t : IsOpen ((fun t : ℝ ↦ (1 - t) • x) ⁻¹' (K₀ : Set E)ᶜ) :=
    K₀.isClosed.isOpen_compl.preimage hcont_seg
  have h0_mem : (0 : ℝ) ∈ (fun t : ℝ ↦ (1 - t) • x) ⁻¹' (K₀ : Set E)ᶜ := by
    simpa using hx_not
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_t 0 h0_mem
  set t₀ : ℝ := min (δ / 2) (1 / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ) (by norm_num)
  have ht₀_lt1 : t₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht₀_out : (1 - t₀) • x ∈ (K₀ : Set E)ᶜ := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  let φ_aff : E → E := fun w ↦ t₀⁻¹ • (w - (1 - t₀) • x)
  have hφ_cont : Continuous φ_aff :=
    (continuous_id.sub continuous_const).const_smul t₀⁻¹
  let V : Set E := (φ_aff ⁻¹' interior (K₀ : Set E)) ∩ (K₀ : Set E)ᶜ
  have hV_open : IsOpen V :=
    (isOpen_interior.preimage hφ_cont).inter K₀.isClosed.isOpen_compl
  have hpt_V : (1 - t₀) • x ∈ V :=
    ⟨by simpa [φ_aff] using h0K₀, ht₀_out⟩
  have hV_sub : V ⊆ A \ (K₀ : Set E) := fun w ⟨hw_in, hw_out⟩ ↦ by
    refine ⟨?_, hw_out⟩
    have hw_decomp : w = (1 - t₀) • x + t₀ • φ_aff w := by
      dsimp [φ_aff]
      rw [smul_inv_smul₀ ht₀_pos.ne']
      abel
    rw [hw_decomp]
    exact hconv hx (hsub (interior_subset hw_in))
      (sub_nonneg.mpr ht₀_lt1.le) ht₀_pos.le (sub_add_cancel 1 t₀)
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨(1 - t₀) • x, hpt_V⟩
  have hdiff_pos : 0 < volume (A \ (K₀ : Set E)) := hV_pos.trans_le (measure_mono hV_sub)
  have hdiff_lt_top : volume (A \ (K₀ : Set E)) < ⊤ :=
    (measure_mono sdiff_subset).trans_lt hcpt.measure_lt_top
  have hA_eq : volume A = volume (K₀ : Set E) + volume (A \ (K₀ : Set E)) := by
    conv_lhs => rw [← union_sdiff_cancel hsub]
    exact measure_union disjoint_sdiff_self_right
      (hcpt.isClosed.measurableSet.diff K₀.isClosed.measurableSet)
  have hreal_add : volume.real A =
      volume.real (K₀ : Set E) + (volume (A \ (K₀ : Set E))).toReal := by
    rw [measureReal_def, measureReal_def, hA_eq,
      ENNReal.toReal_add K₀.isCompact.measure_lt_top.ne hdiff_lt_top.ne]
  have htoReal_pos : 0 < (volume (A \ (K₀ : Set E))).toReal :=
    ENNReal.toReal_pos hdiff_pos.ne' hdiff_lt_top.ne
  linarith

/-- If the pushforward $\bar{h}_\# \nu_1$ on $S^n$ is $\sum_{j=1}^{n+1} \delta_{u_j}$ for an
orthonormal basis $u$ with $(u_j)_{n+1} = (n + 1)^{-1/2}$ and `transportMap` lands in the cone over
$A_{\mathrm{pol}}$, then `orthonormalSimplexBody hn u hu_orth hu_last ⊆ A_pol`. -/
private lemma orthonormalSimplex_subset_of_sum_dirac {n : ℕ} (hn : 1 ≤ n)
    {A_pol : Set (EuclideanSpace ℝ (Fin n))} (hcpt : IsCompact A_pol) (hconv : Convex ℝ A_pol)
    {ν₁ : Measure (EuclideanSpace ℝ (Fin n))}
    {h_bar : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh_bar_meas : Measurable h_bar)
    (hrange_sub : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      projFirstCoords (transportMap ν₁ h_bar (Fin.last n) y) ∈
        (((n : ℝ) / 2) * (transportMap ν₁ h_bar (Fin.last n) y) (Fin.last n)) • A_pol)
    {u : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hu_orth : Orthonormal ℝ (fun j ↦ (u j).1))
    (hu_last : ∀ j : Fin (n + 1), (u j).1 (Fin.last n) = (Real.sqrt ((n : ℝ) + 1))⁻¹)
    (hmap_sum : ν₁.map h_bar = ∑ j : Fin (n + 1), Measure.dirac (u j)) :
    (orthonormalSimplexBody hn u hu_orth hu_last : Set (EuclideanSpace ℝ (Fin n))) ⊆ A_pol := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set sN : ℝ := Real.sqrt ((n : ℝ) + 1)
  have hsN_pos : 0 < sN := Real.sqrt_pos.mpr (by positivity)
  have hae_last : ∀ᵐ z ∂ν₁, (h_bar z).1 (Fin.last n) = sN⁻¹ := by
    let S_bad : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      {w | w.1 (Fin.last n) ≠ sN⁻¹}
    have hm_bad : MeasurableSet S_bad :=
      (isOpen_ne_fun ((EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val)
        continuous_const).measurableSet
    rw [ae_iff]
    change ν₁ (h_bar ⁻¹' S_bad) = 0
    rw [← Measure.map_apply hh_bar_meas hm_bad, hmap_sum, measure_finset_sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Measure.dirac_apply' _ hm_bad, Set.indicator_of_notMem]
    intro hm; exact hm (hu_last j)
  have hT_eval : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      transportMap ν₁ h_bar (Fin.last n) y =
        ∑ j : Fin (n + 1), (transportTau ⟪y, (u j).1⟫ * sN) • (u j).1 := fun y ↦ by
    let g_y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1)) :=
      fun w ↦ (transportTau ⟪y, w.1⟫ * sN) • w.1
    have hg_cont : Continuous g_y :=
      ((continuous_transportTau_and_derivs.1.comp
        (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val)).mul
          continuous_const).smul continuous_subtype_val
    rw [transportMap_def]
    have hae_g :
        (fun z ↦ (transportTau ⟪y, (h_bar z).1⟫ / (h_bar z).1 (Fin.last n)) • (h_bar z).1) =ᵐ[ν₁]
          fun z ↦ g_y (h_bar z) :=
      hae_last.mono fun z hz ↦ by dsimp [g_y]; rw [hz, div_inv_eq_mul]
    rw [integral_congr_ae hae_g,
      ← integral_map hh_bar_meas.aemeasurable hg_cont.aestronglyMeasurable, hmap_sum,
      (integrable_and_integral_finset_sum_dirac Finset.univ u hg_cont.stronglyMeasurable).2]
  -- Every strict convex combination of vertices lies in `A_pol`
  have hcomb_mem : ∀ c : Fin (n + 1) → ℝ, (∀ j, 0 < c j) → ∑ j : Fin (n + 1), c j = 1 →
      (∑ j : Fin (n + 1), c j • orthonormalSimplexVertex u j) ∈ A_pol := by
    intro c hc_pos hc_sum
    have hex_t : ∀ j : Fin (n + 1), ∃ t : ℝ, transportTau t = c j := fun j ↦ by
      have hm : c j ∈ Set.range transportTau := by rw [range_transportTau]; exact hc_pos j
      exact hm
    choose t ht using hex_t
    let y : EuclideanSpace ℝ (Fin (n + 1)) := ∑ j : Fin (n + 1), t j • (u j).1
    have hy_inner : ∀ k : Fin (n + 1), ⟪y, (u k).1⟫ = t k := fun k ↦ by
      dsimp [y]
      rw [sum_inner]
      simp_rw [real_inner_smul_left, orthonormal_iff_ite.mp hu_orth]
      simp
    have hTy : transportMap ν₁ h_bar (Fin.last n) y =
        ∑ j : Fin (n + 1), (c j * sN) • (u j).1 := by
      rw [hT_eval y]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hy_inner j, ht j]
    have hlast1 : (transportMap ν₁ h_bar (Fin.last n) y) (Fin.last n) = 1 := by
      rw [hTy, WithLp.ofLp_sum, Finset.sum_apply]
      have h1 : ∀ j : Fin (n + 1), ((c j * sN) • (u j).1).ofLp (Fin.last n) = c j := fun j ↦ by
        change (c j * sN) * (u j).1 (Fin.last n) = c j
        rw [hu_last j, mul_assoc, mul_inv_cancel₀ hsN_pos.ne', mul_one]
      simp_rw [h1, hc_sum]
    have hproj_comb : projFirstCoords (transportMap ν₁ h_bar (Fin.last n) y) =
        ((n : ℝ) / 2) • ∑ j : Fin (n + 1), c j • orthonormalSimplexVertex u j := by
      rw [hTy]
      ext r
      simp only [projFirstCoords_def, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul, orthonormalSimplexVertex_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [sN]
      field_simp [hn_pos.ne']
    have hmem := hrange_sub y
    rw [hlast1, mul_one, hproj_comb] at hmem
    have hc_ne : ((n : ℝ) / 2) ≠ 0 := div_ne_zero hn_pos.ne' two_ne_zero
    rw [mem_smul_set_iff_inv_smul_mem₀ hc_ne, inv_smul_smul₀ hc_ne] at hmem
    exact hmem
  -- Send weights to each vertex `k` and pass to the limit in closed `A_pol`
  have hvert_mem : ∀ k : Fin (n + 1), orthonormalSimplexVertex u k ∈ A_pol := fun k ↦ by
    let ε_seq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + (n : ℝ) + 2)
    let c_seq : ℕ → Fin (n + 1) → ℝ :=
      fun m j ↦ if j = k then 1 - (n : ℝ) * ε_seq m else ε_seq m
    have hε_pos : ∀ m : ℕ, 0 < ε_seq m := fun m ↦ div_pos one_pos (by positivity)
    have hc_pos : ∀ (m : ℕ) (j : Fin (n + 1)), 0 < c_seq m j := fun m j ↦ by
      dsimp [c_seq]
      split_ifs with hjk
      · rw [sub_pos]
        dsimp [ε_seq]
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      · exact hε_pos m
    have hc_sum : ∀ m : ℕ, ∑ j : Fin (n + 1), c_seq m j = 1 := fun m ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c_seq m j) (Finset.mem_univ k)]
      have hck : c_seq m k = 1 - (n : ℝ) * ε_seq m := by simp [c_seq]
      have her : ∑ j ∈ Finset.univ.erase k, c_seq m j = (n : ℝ) * ε_seq m := by
        have hcongr : ∀ j ∈ Finset.univ.erase k, c_seq m j = ε_seq m :=
          fun j hj ↦ by simp [c_seq, Finset.ne_of_mem_erase hj]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
      rw [hck, her, sub_add_cancel]
    have hseq_mem : ∀ m : ℕ,
        (∑ j : Fin (n + 1), c_seq m j • orthonormalSimplexVertex u j) ∈ A_pol :=
      fun m ↦ hcomb_mem (c_seq m) (hc_pos m) (hc_sum m)
    have hε_tendsto : Tendsto ε_seq atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
      refine ⟨M, fun m hm ↦ ?_⟩
      have hden : (1 : ℝ) / δ < (m : ℝ) + (n : ℝ) + 2 := by
        have hmM : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos m)]
      have hlt := div_lt_div_of_pos_left one_pos (div_pos one_pos hδ) hden
      rwa [one_div_one_div] at hlt
    have hc_tendsto : ∀ j : Fin (n + 1),
        Tendsto (fun m : ℕ ↦ c_seq m j) atTop (𝓝 (if j = k then (1 : ℝ) else 0)) := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        simp only [c_seq, ↓reduceIte]
        simpa using tendsto_const_nhds.sub (hε_tendsto.const_mul (n : ℝ))
      · simp only [c_seq, hjk, ↓reduceIte]
        exact hε_tendsto
    have hsum_tendsto : Tendsto
        (fun m : ℕ ↦ ∑ j : Fin (n + 1), c_seq m j • orthonormalSimplexVertex u j) atTop
        (𝓝 (orthonormalSimplexVertex u k)) := by
      have hlim_eq : (∑ j : Fin (n + 1),
          (if j = k then (1 : ℝ) else 0) • orthonormalSimplexVertex u j) =
          orthonormalSimplexVertex u k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [← hlim_eq]
      exact Finset.induction_on Finset.univ (by simp) fun j s hjs ih ↦ by
        simp only [Finset.sum_insert hjs]
        exact ((hc_tendsto j).smul_const _).add ih
    exact hcpt.isClosed.mem_of_tendsto hsum_tendsto (Eventually.of_forall hseq_mem)
  rw [coe_orthonormalSimplexBody]
  exact convexHull_min (by rintro _ ⟨k, rfl⟩; exact hvert_mem k) hconv

/-- Isotropic core theorem: if `∀ x, lyzExponent ψ x = ‖x‖ ^ 2 / 2` and `0 < t` satisfies the
polar-support bound, then `((n + 1)^((n+1)/2)) / ((n / 2)^n * n!) ≤ volume.real (K_t(ψ^∘))`, and
equality forces `K_t(ψ^∘)` to equal an origin-centered simplex (`IsCenteredSimplex`). -/
private theorem isotropic_core_inequality_and_rigidity {n : ℕ} (hn : 1 ≤ n)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : IsLogConcavePotential ψ)
    (hpos : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → 0 < legendreTransform ψ z)
    (hiso_lyz : ∀ x : EuclideanSpace ℝ (Fin n), lyzExponent ψ x = ‖x‖ ^ 2 / 2)
    {t : ℝ} (ht : 0 < t)
    (hsupp : ∀ z ∈ (surfaceAreaMeasure ψ).support,
      legendreTransform ψ (((legendreTransform ψ z).toReal)⁻¹ • z) ≤ (-Real.log t : ℝ)) :
    (2 / (n : ℝ)) ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (n.factorial : ℝ) ≤
        volume.real (upperLevelSet (polarLogConcave ψ) t) ∧
      (volume.real (upperLevelSet (polarLogConcave ψ) t) =
          (2 / (n : ℝ)) ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (n.factorial : ℝ) →
        ∃ (K_pol : ConvexBody (EuclideanSpace ℝ (Fin n))),
          (K_pol : Set (EuclideanSpace ℝ (Fin n))) = upperLevelSet (polarLogConcave ψ) t ∧
          IsCenteredSimplex K_pol) := by
  let E := EuclideanSpace ℝ (Fin n)
  let E1 := EuclideanSpace ℝ (Fin (n + 1))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfv_pos : 0 < firstVariation ψ ψ := firstVariation_self_pos hn hψ hpos
  obtain ⟨hcpt, hconv⟩ := isCompact_and_convex_upperLevelSet_polarLogConcave hψ.convexOn ht
  obtain ⟨R, hR_pos, hR⟩ := hcpt.isBounded.exists_pos_norm_le
  set c_n : ℝ := 2 / (n : ℝ)
  have hcn_pos : 0 < c_n := div_pos two_pos hn_pos
  let μ := surfaceAreaMeasure ψ
  have : IsFiniteMeasure μ := (isFiniteMeasure_surfaceAreaMeasure hψ).1
  set α_fv : ℝ := ((n : ℝ) ^ 2) / (4 * firstVariation ψ ψ)
  have hα_pos : 0 < α_fv := div_pos (pow_pos hn_pos 2) (mul_pos (by norm_num) hfv_pos)
  let H : E → E1 := fun z ↦ liftCoord z (c_n * (legendreTransform ψ z).toReal)
  have hH_meas : Measurable H := by
    rw [show H = fun z : E ↦
      WithLp.toLp 2 (Fin.snoc (fun k : Fin n ↦ z k) (c_n * (legendreTransform ψ z).toReal))
      from rfl]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun m ↦ ?_)
    refine Fin.lastCases ?_ (fun k ↦ ?_) m
    · simp only [Fin.snoc_last]
      exact measurable_const.mul
        ((lowerSemicontinuous_legendreTransform ψ).measurable.ereal_toReal)
    · simp only [Fin.snoc_castSucc]
      exact (EuclideanSpace.proj k).continuous.measurable
  let w_ν₁ : E → ℝ := fun z ↦
    α_fv * ((legendreTransform ψ z).toReal)⁻¹ * ‖H z‖ ^ 2
  have hw_ν₁_meas : Measurable w_ν₁ :=
    ((measurable_const.mul
      ((lowerSemicontinuous_legendreTransform ψ).measurable.ereal_toReal.inv)).mul
        (continuous_norm.pow 2 |>.measurable.comp hH_meas))
  have h0_nn : 0 ≤ ((legendreTransform ψ 0).toReal)⁻¹ :=
    inv_nonneg.mpr (EReal.toReal_nonneg (legendreTransform_zero_nonneg_of_pos_ne_zero hn hψ hpos))
  have hw_ν₁_nn : ∀ z : E, 0 ≤ w_ν₁ z := fun z ↦ by
    dsimp [w_ν₁]
    refine mul_nonneg (mul_nonneg hα_pos.le ?_) (sq_nonneg _)
    by_cases hz0 : z = 0
    · rw [hz0]; exact h0_nn
    · exact inv_nonneg.mpr (EReal.toReal_nonneg (hpos z hz0).le)
  let ν₁ : Measure E := μ.withDensity (fun z ↦ ENNReal.ofReal (w_ν₁ z))
  have hae_good_μ : ∀ᵐ z ∂μ,
      legendreTransform ψ z ≠ ⊤ ∧ (z ≠ 0 → 0 < (legendreTransform ψ z).toReal ∧
        ‖z‖ ≤ R * (legendreTransform ψ z).toReal) := by
    filter_upwards [μ.support_mem_ae, legendreTransform_ne_top_ae_surfaceAreaMeasure hψ]
      with z hz_supp hz_fin
    refine ⟨hz_fin, fun hz0 ↦ ?_⟩
    have hs_pos : 0 < (legendreTransform ψ z).toReal := EReal.toReal_pos (hpos z hz0) hz_fin
    have hw_mem : ((legendreTransform ψ z).toReal)⁻¹ • z ∈
        upperLevelSet (polarLogConcave ψ) t :=
      (mem_upperLevelSet_polarLogConcave_iff ψ ht).mpr (hsupp z hz_supp)
    have hw_le : ‖((legendreTransform ψ z).toReal)⁻¹ • z‖ ≤ R := hR _ hw_mem
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)] at hw_le
    have hz_le : ‖z‖ ≤ R * (legendreTransform ψ z).toReal := by
      have h1 := mul_le_mul_of_nonneg_left hw_le hs_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, mul_comm] at h1
    exact ⟨hs_pos, hz_le⟩
  have hzero_s_null : ν₁ {z : E | (legendreTransform ψ z).toReal = 0} = 0 := by
    have hm_set : MeasurableSet {z : E | (legendreTransform ψ z).toReal = 0} :=
      measurableSet_eq_fun
        ((lowerSemicontinuous_legendreTransform ψ).measurable.ereal_toReal) measurable_const
    rw [withDensity_apply _ hm_set]
    have hae0 : (fun z : E ↦ ENNReal.ofReal (w_ν₁ z)) =ᵐ[μ.restrict
        {z : E | (legendreTransform ψ z).toReal = 0}] 0 := by
      filter_upwards [ae_restrict_mem hm_set] with z hz
      have hs0 : (legendreTransform ψ z).toReal = 0 := hz
      dsimp [w_ν₁]
      rw [hs0, inv_zero, mul_zero, zero_mul, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hae0]; simp
  have hae_good_ν₁ : ∀ᵐ z ∂ν₁,
      0 < (legendreTransform ψ z).toReal ∧ ‖z‖ ≤ R * (legendreTransform ψ z).toReal := by
    have hae1 : ∀ᵐ z ∂ν₁,
        legendreTransform ψ z ≠ ⊤ ∧ (z ≠ 0 → 0 < (legendreTransform ψ z).toReal ∧
          ‖z‖ ≤ R * (legendreTransform ψ z).toReal) :=
      withDensity_absolutelyContinuous _ _ hae_good_μ
    have hae2 : ∀ᵐ z ∂ν₁, (legendreTransform ψ z).toReal ≠ 0 :=
      ae_iff.mpr (by simpa [compl_ofPred] using hzero_s_null)
    filter_upwards [hae1, hae2] with z ⟨_, hz_imp⟩ hs_ne0
    by_cases hz0 : z = 0
    · subst hz0
      have hnn := legendreTransform_zero_nonneg_of_pos_ne_zero hn hψ hpos
      have hs_pos : 0 < (legendreTransform ψ 0).toReal :=
        lt_of_le_of_ne (EReal.toReal_nonneg hnn) hs_ne0.symm
      exact ⟨hs_pos, by simp [mul_nonneg hR_pos.le hs_pos.le]⟩
    · exact hz_imp hz0
  classical
  let h_bar : E → Metric.sphere (0 : E1) 1 := fun z ↦
    if hcond : 0 < (legendreTransform ψ z).toReal ∧ ‖z‖ ≤ R * (legendreTransform ψ z).toReal then
      ⟨‖H z‖⁻¹ • H z, by
        have hHz_pos : 0 < ‖H z‖ := by
          have hsq : 0 < ‖H z‖ ^ 2 := by
            dsimp only [H]; rw [norm_sq_liftCoord]
            have : 0 < c_n * (legendreTransform ψ z).toReal := mul_pos hcn_pos hcond.1
            positivity
          exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hsq
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hHz_pos.le),
          inv_mul_cancel₀ hHz_pos.ne']⟩
    else
      ⟨EuclideanSpace.single (Fin.last n) 1,
        mem_sphere_zero_iff_norm.mpr (EuclideanSpace.orthonormal_single.1 (Fin.last n))⟩
  have hh_bar_meas : Measurable h_bar := by
    classical
    have hm_cond : MeasurableSet
        {z : E | 0 < (legendreTransform ψ z).toReal ∧
          ‖z‖ ≤ R * (legendreTransform ψ z).toReal} :=
      (measurableSet_lt measurable_const
        ((lowerSemicontinuous_legendreTransform ψ).measurable.ereal_toReal)).inter
        (measurableSet_le continuous_norm.measurable
          (measurable_const.mul
            ((lowerSemicontinuous_legendreTransform ψ).measurable.ereal_toReal)))
    have hfun_eq : (fun z : E ↦ (h_bar z).1) = fun z ↦
        if z ∈ {z : E | 0 < (legendreTransform ψ z).toReal ∧
          ‖z‖ ≤ R * (legendreTransform ψ z).toReal}
        then ‖H z‖⁻¹ • H z else EuclideanSpace.single (Fin.last n) 1 := by
      ext z m
      by_cases hc : 0 < (legendreTransform ψ z).toReal ∧
          ‖z‖ ≤ R * (legendreTransform ψ z).toReal <;>
        simp [h_bar, hc]
    have hval_meas : Measurable (fun z : E ↦ (h_bar z).1) := by
      rw [hfun_eq]
      exact Measurable.ite hm_cond ((continuous_norm.measurable.comp hH_meas).inv.smul hH_meas)
        measurable_const
    exact hval_meas.subtype_mk
  set c_low : ℝ := c_n / Real.sqrt (R ^ 2 + c_n ^ 2)
  have hclow_pos : 0 < c_low := div_pos hcn_pos (Real.sqrt_pos.mpr (by positivity))
  have hh_bar_last_ge : ∀ z : E, c_low ≤ (h_bar z).1 (Fin.last n) := fun z ↦ by
    classical
    dsimp [h_bar]
    split_ifs with hcond
    · dsimp only [H]
      rw [PiLp.smul_apply, smul_eq_mul, liftCoord_last]
      set s_z := (legendreTransform ψ z).toReal
      have hs_pos : 0 < s_z := hcond.1
      have hH_le : ‖H z‖ ≤ s_z * Real.sqrt (R ^ 2 + c_n ^ 2) := by
        have hsq : ‖H z‖ ^ 2 ≤ (s_z * Real.sqrt (R ^ 2 + c_n ^ 2)) ^ 2 := by
          dsimp only [H]
          rw [norm_sq_liftCoord, mul_pow s_z, Real.sq_sqrt (by positivity)]
          have hz_sq : ‖z‖ ^ 2 ≤ R ^ 2 * s_z ^ 2 :=
            (pow_le_pow_left₀ (norm_nonneg z) hcond.2 2).trans_eq (mul_pow _ _ _)
          nlinarith
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
      have hH_pos : 0 < ‖H z‖ := by
        have hsq : 0 < ‖H z‖ ^ 2 := by
          dsimp only [H]; rw [norm_sq_liftCoord]
          have : 0 < c_n * s_z := mul_pos hcn_pos hs_pos
          positivity
        exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hsq
      calc c_low = (c_n * s_z) / (s_z * Real.sqrt (R ^ 2 + c_n ^ 2)) := by
            dsimp [c_low]; field_simp [hs_pos.ne']
        _ ≤ (c_n * s_z) / ‖H z‖ :=
            div_le_div_of_nonneg_left (by positivity) hH_pos hH_le
        _ = ‖H z‖⁻¹ * (c_n * s_z) := div_eq_inv_mul _ _
    · simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
      dsimp [c_low]
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hint_norm_sq : Integrable (fun z : E ↦ ‖z‖ ^ 2 * ((legendreTransform ψ z).toReal)⁻¹) μ :=
    integrable_norm_sq_inv_legendre_of_pos_level hψ hpos ht hsupp
  have hint_w_ν₁ : Integrable w_ν₁ μ := by
    have heq : w_ν₁ = fun z : E ↦
        α_fv * (‖z‖ ^ 2 * ((legendreTransform ψ z).toReal)⁻¹) +
          (α_fv * c_n ^ 2) *
            ((legendreTransform ψ z).toReal ^ 2 * ((legendreTransform ψ z).toReal)⁻¹) := by
      ext z; dsimp [w_ν₁, H]; rw [norm_sq_liftCoord]; ring
    rw [heq]
    refine (hint_norm_sq.const_mul α_fv).add ?_
    refine ((integrable_legendreTransform_surfaceAreaMeasure hψ).norm.const_mul
      (α_fv * c_n ^ 2)).mono'
      (measurable_const.mul
        (((lowerSemicontinuous_legendreTransform ψ).measurable.ereal_toReal.pow_const 2).mul
          ((lowerSemicontinuous_legendreTransform ψ).measurable.ereal_toReal.inv))
        |>.aestronglyMeasurable) ?_
    filter_upwards [hae_good_μ] with z ⟨_, hz_imp⟩
    by_cases hz0 : z = 0
    · subst hz0
      have hnn := EReal.toReal_nonneg (legendreTransform_zero_nonneg_of_pos_ne_zero hn hψ hpos)
      by_cases hs0 : (legendreTransform ψ 0).toReal = 0
      · simp [hs0]
      · have hs_pos : 0 < (legendreTransform ψ 0).toReal := lt_of_le_of_ne hnn (Ne.symm hs0)
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hs_pos.le]
        exact le_of_eq (by field_simp [hs_pos.ne'])
    · obtain ⟨hs_pos, _⟩ := hz_imp hz0
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hs_pos.le]
      exact le_of_eq (by field_simp [hs_pos.ne'])
  have hν₁_fin : IsFiniteMeasure ν₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_w_ν₁ (ae_of_all _ hw_ν₁_nn)]
    exact ENNReal.ofReal_lt_top
  have hh_iso : IsMeasurableIsotropicEmbedding ν₁ h_bar := by
    refine ⟨hh_bar_meas, fun y ↦ ?_⟩
    have hy_norm : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    dsimp only [ν₁]
    rw [integral_withDensity_eq_integral_toReal_smul hw_ν₁_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    set z_y : E := projFirstCoords y.1
    set s_y : ℝ := y.1 (Fin.last n)
    have hae_expand :
        (fun z : E ↦ (ENNReal.ofReal (w_ν₁ z)).toReal • |⟪y.1, (h_bar z).1⟫| ^ 2) =ᵐ[μ]
        fun z : E ↦
          α_fv * (|⟪z_y, z⟫| ^ 2 * ((legendreTransform ψ z).toReal)⁻¹) +
            (2 * α_fv * s_y * c_n) * ⟪z_y, z⟫ +
            (α_fv * s_y ^ 2 * c_n ^ 2) * (legendreTransform ψ z).toReal := by
      filter_upwards [hae_good_μ] with z ⟨_, hz_imp⟩
      rw [ENNReal.toReal_ofReal (hw_ν₁_nn z), smul_eq_mul]
      by_cases hs0 : (legendreTransform ψ z).toReal = 0
      · have hz0 : z = 0 := by
          by_contra hne
          exact (hz_imp hne).1.ne' hs0
        subst hz0
        simp [w_ν₁, hs0]
      · have hcond : 0 < (legendreTransform ψ z).toReal ∧
            ‖z‖ ≤ R * (legendreTransform ψ z).toReal := by
          by_cases hz0 : z = 0
          · subst hz0
            have hnn := EReal.toReal_nonneg
              (legendreTransform_zero_nonneg_of_pos_ne_zero hn hψ hpos)
            have hs_pos := lt_of_le_of_ne hnn (Ne.symm hs0)
            exact ⟨hs_pos, by simp [mul_nonneg hR_pos.le hs_pos.le]⟩
          · exact hz_imp hz0
        have hH_ne : ‖H z‖ ≠ 0 := by
          intro h0
          have hsq : ‖H z‖ ^ 2 = 0 := by simp [h0]
          dsimp only [H] at hsq; rw [norm_sq_liftCoord] at hsq
          have : 0 < (c_n * (legendreTransform ψ z).toReal) ^ 2 :=
            pow_pos (mul_pos hcn_pos hcond.1) 2
          nlinarith [sq_nonneg ‖z‖]
        have hh_bar_eq : (h_bar z).1 = ‖H z‖⁻¹ • H z := by classical simp [h_bar, hcond]
        rw [hh_bar_eq, real_inner_smul_right, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow, inv_pow]
        dsimp [w_ν₁]
        have hcancel : ‖H z‖ ^ 2 * (‖H z‖ ^ 2)⁻¹ = 1 :=
          mul_inv_cancel₀ (pow_ne_zero 2 hH_ne)
        have hin_H : ⟪y.1, H z⟫ = ⟪z_y, z⟫ + s_y * (c_n * (legendreTransform ψ z).toReal) :=
          inner_liftCoord y.1 z _
        rw [sq_abs, sq_abs, hin_H]
        have hs_ne : (legendreTransform ψ z).toReal ≠ 0 := hcond.1.ne'
        calc α_fv * ((legendreTransform ψ z).toReal)⁻¹ * ‖H z‖ ^ 2 *
              ((‖H z‖ ^ 2)⁻¹ * (⟪z_y, z⟫ + s_y * (c_n * (legendreTransform ψ z).toReal)) ^ 2)
            = (‖H z‖ ^ 2 * (‖H z‖ ^ 2)⁻¹) *
                (α_fv * ((legendreTransform ψ z).toReal)⁻¹ *
                  (⟪z_y, z⟫ + s_y * (c_n * (legendreTransform ψ z).toReal)) ^ 2) := by ring
          _ = α_fv * (⟪z_y, z⟫ ^ 2 * ((legendreTransform ψ z).toReal)⁻¹) +
                (2 * α_fv * s_y * c_n) * ⟪z_y, z⟫ +
                (α_fv * s_y ^ 2 * c_n ^ 2) * (legendreTransform ψ z).toReal := by
              rw [hcancel, one_mul]
              field_simp [hs_ne]
              ring
    rw [integral_congr_ae hae_expand]
    have hint1 : Integrable (fun z : E ↦
        α_fv * (|⟪z_y, z⟫| ^ 2 * ((legendreTransform ψ z).toReal)⁻¹)) μ := by
      have hm1 : Measurable
          (fun z : E ↦ |⟪z_y, z⟫| ^ 2 * ((legendreTransform ψ z).toReal)⁻¹) :=
        (((continuous_abs.comp
          (continuous_const.inner (𝕜 := ℝ) continuous_id)).measurable).pow_const 2).mul
          ((lowerSemicontinuous_legendreTransform ψ).measurable.ereal_toReal.inv)
      refine ((hint_norm_sq.const_mul (‖z_y‖ ^ 2)).mono' hm1.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)).const_mul α_fv
      by_cases hz0 : z = 0
      · simp [hz0]
      · have hnn : 0 ≤ ((legendreTransform ψ z).toReal)⁻¹ :=
          inv_nonneg.mpr (EReal.toReal_nonneg (hpos z hz0).le)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hnn
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z_y z) 2).trans_eq
          (mul_pow _ _ _)
    have hint2 : Integrable (fun z : E ↦ (2 * α_fv * s_y * c_n) * ⟪z_y, z⟫) μ :=
      (((integrable_norm_surfaceAreaMeasure hψ).const_mul ‖z_y‖).mono'
        (continuous_const.inner (𝕜 := ℝ) continuous_id).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm z_y z)).const_mul _
    have hint3 : Integrable (fun z : E ↦
        (α_fv * s_y ^ 2 * c_n ^ 2) * (legendreTransform ψ z).toReal) μ :=
      (integrable_legendreTransform_surfaceAreaMeasure hψ).const_mul _
    have hint12 : Integrable (fun z : E ↦
        α_fv * (|⟪z_y, z⟫| ^ 2 * ((legendreTransform ψ z).toReal)⁻¹) +
          (2 * α_fv * s_y * c_n) * ⟪z_y, z⟫) μ := hint1.add hint2
    rw [integral_add hint12 hint3, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hterm1 : α_fv * ∫ z, |⟪z_y, z⟫| ^ 2 * ((legendreTransform ψ z).toReal)⁻¹ ∂μ =
        ‖z_y‖ ^ 2 := by
      have hlyz := hiso_lyz z_y
      rw [lyzExponent_def] at hlyz
      have hα_rel : α_fv = 2 * (((n : ℝ) ^ 2) / (8 * firstVariation ψ ψ)) := by
        dsimp [α_fv]; ring
      rw [hα_rel, mul_assoc, hlyz]; ring
    have hterm2 : ∫ z : E, ⟪z_y, z⟫ ∂μ = 0 := by
      have hid_int : Integrable (id : E → E) μ :=
        (integrable_norm_surfaceAreaMeasure hψ).mono' continuous_id.aestronglyMeasurable
          (ae_of_all _ fun _ ↦ le_rfl)
      have hclm := (innerSL ℝ z_y).integral_comp_comm hid_int
      change ∫ z : E, (innerSL ℝ z_y) (id z) ∂μ = 0
      rw [hclm, show (∫ x, id x ∂μ) = ∫ x, x ∂μ from rfl,
        integral_id_surfaceAreaMeasure_eq_zero hψ, map_zero]
    have hterm3 : (α_fv * s_y ^ 2 * c_n ^ 2) * ∫ z, (legendreTransform ψ z).toReal ∂μ =
        s_y ^ 2 := by
      rw [← firstVariation_def]
      dsimp [α_fv, c_n]
      field_simp [hn_pos.ne', hfv_pos.ne']
      ring
    have hnorm_split : ‖z_y‖ ^ 2 + s_y ^ 2 = 1 := by
      have h1 : y.1 = liftCoord z_y s_y := by
        ext m; refine Fin.lastCases ?_ (fun k ↦ ?_) m
        · simp [s_y, liftCoord_last]
        · simp [z_y, projFirstCoords_def, liftCoord_castSucc]
      have h2 := congrArg (· ^ 2) hy_norm
      rw [h1, norm_sq_liftCoord, one_pow] at h2
      exact h2
    rw [hterm1, hterm2, mul_zero, add_zero, hterm3, hnorm_split]
  have hi_pos : ∀ z ∈ ν₁.support, 0 < (h_bar z).1 (Fin.last n) :=
    fun z _ ↦ lt_of_lt_of_le hclow_pos (hh_bar_last_ge z)
  have hi_inv_int : Integrable (fun z ↦ ((h_bar z).1 (Fin.last n))⁻¹) ν₁ := by
    have hm : Measurable (fun z : E ↦ ((h_bar z).1 (Fin.last n))⁻¹) :=
      (((EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val).measurable.comp
        hh_bar_meas).inv
    refine Integrable.of_bound hm.aestronglyMeasurable c_low⁻¹ (ae_of_all _ fun z ↦ ?_)
    have hge := hh_bar_last_ge z
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (lt_of_lt_of_le hclow_pos hge).le)]
    exact inv_anti₀ hclow_pos hge
  let A_pol := upperLevelSet (polarLogConcave ψ) t
  let D : Set E1 :=
    {w : E1 | 0 < w (Fin.last n) ∧ projFirstCoords w ∈ (((n : ℝ) / 2) * w (Fin.last n)) • A_pol}
  obtain ⟨hD_meas, hD_lint⟩ := lintegral_cone_exp_neg_last hn hcpt.isClosed
  have hrange_sub_D : Set.range (transportMap ν₁ h_bar (Fin.last n)) ⊆ D := by
    rintro _ ⟨y, rfl⟩
    let τ_y : E → ℝ := fun z ↦ transportTau ⟪y, (h_bar z).1⟫
    have hτ_meas : Measurable τ_y :=
      continuous_transportTau_and_derivs.1.measurable.comp
        ((continuous_const.inner (𝕜 := ℝ) continuous_subtype_val).measurable.comp hh_bar_meas)
    have hτ_bdd : ∃ M_τ : ℝ, ∀ z : E, τ_y z ≤ M_τ := by
      refine ⟨transportTau ‖y‖, fun z ↦ strictMono_transportTau.monotone ?_⟩
      have h1 := abs_real_inner_le_norm y (h_bar z).1
      rw [mem_sphere_zero_iff_norm.mp (h_bar z).2, mul_one] at h1
      exact (le_abs_self _).trans h1
    obtain ⟨M_τ, hM_τ⟩ := hτ_bdd
    have hτ_int : Integrable τ_y ν₁ :=
      Integrable.of_bound hτ_meas.aestronglyMeasurable M_τ
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (transportTau_pos _).le]; exact hM_τ z)
    have hint_vec : Integrable
        (fun z : E ↦ (τ_y z / (h_bar z).1 (Fin.last n)) • (h_bar z).1) ν₁ := by
      have hm_vec : Measurable
          (fun z : E ↦ (τ_y z / (h_bar z).1 (Fin.last n)) • (h_bar z).1) :=
        (hτ_meas.div
          (((EuclideanSpace.proj (Fin.last n)).continuous.comp
            continuous_subtype_val).measurable.comp hh_bar_meas)).smul
          (continuous_subtype_val.measurable.comp hh_bar_meas)
      refine Integrable.of_bound hm_vec.aestronglyMeasurable (M_τ * c_low⁻¹)
        (ae_of_all _ fun z ↦ ?_)
      have hge := hh_bar_last_ge z
      have hpos_z := lt_of_lt_of_le hclow_pos hge
      rw [norm_smul, mem_sphere_zero_iff_norm.mp (h_bar z).2, mul_one,
        Real.norm_of_nonneg (div_nonneg (transportTau_pos _).le hpos_z.le), div_eq_mul_inv]
      exact mul_le_mul (hM_τ z) (inv_anti₀ hclow_pos hge)
        (inv_nonneg.mpr hpos_z.le) (lt_of_lt_of_le (transportTau_pos _) (hM_τ z)).le
    have hlast_eq : (transportMap ν₁ h_bar (Fin.last n) y) (Fin.last n) = ∫ z, τ_y z ∂ν₁ := by
      rw [transportMap_def]
      have hclm := (EuclideanSpace.proj (Fin.last n)).integral_comp_comm hint_vec
      change (EuclideanSpace.proj (Fin.last n)) (∫ z, _ ∂ν₁) = _
      rw [← hclm]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      change (τ_y z / (h_bar z).1 (Fin.last n)) * (h_bar z).1 (Fin.last n) = τ_y z
      exact div_mul_cancel₀ _ (lt_of_lt_of_le hclow_pos (hh_bar_last_ge z)).ne'
    have hν₁_mass : ν₁ Set.univ = ((n + 1 : ℕ) : ℝ≥0∞) := hh_iso.measure_univ.2
    have hr_pos : 0 < ∫ z, τ_y z ∂ν₁ := by
      have hmin_τ : ∀ z : E, transportTau (-‖y‖) ≤ τ_y z := fun z ↦ by
        refine strictMono_transportTau.monotone ?_
        have h1 := abs_real_inner_le_norm y (h_bar z).1
        rw [mem_sphere_zero_iff_norm.mp (h_bar z).2, mul_one] at h1
        exact neg_le_of_abs_le h1
      have hle_int : ∫ _ : E, transportTau (-‖y‖) ∂ν₁ ≤ ∫ z, τ_y z ∂ν₁ :=
        integral_mono (integrable_const _) hτ_int hmin_τ
      rw [integral_const, smul_eq_mul, measureReal_def, hν₁_mass, ENNReal.toReal_natCast] at hle_int
      have hpos_lhs : 0 < ((n + 1 : ℕ) : ℝ) * transportTau (-‖y‖) :=
        mul_pos (by positivity) (transportTau_pos _)
      exact lt_of_lt_of_le hpos_lhs hle_int
    let μ_y : Measure E := ν₁.withDensity (fun z ↦ ENNReal.ofReal (τ_y z))
    have hμ_y_univ : μ_y Set.univ = ENNReal.ofReal (∫ z, τ_y z ∂ν₁) := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hτ_int
          (ae_of_all _ fun _ ↦ (transportTau_pos _).le)]
    have hμ_y_fin : IsFiniteMeasure μ_y := ⟨by rw [hμ_y_univ]; exact ENNReal.ofReal_lt_top⟩
    have hμ_y_ne0 : μ_y Set.univ ≠ 0 := by
      rw [hμ_y_univ]; exact (ENNReal.ofReal_pos.mpr hr_pos).ne'
    have hsupp_sub : μ_y.support ⊆ μ.support :=
      (Measure.AbsolutelyContinuous.support_mono (withDensity_absolutelyContinuous _ _)).trans
        (Measure.AbsolutelyContinuous.support_mono (withDensity_absolutelyContinuous _ _))
    have hlem51 := integral_inv_legendreTransform_smul_mem_smul_upperLevelSet hψ μ_y hμ_y_ne0
      ht.le (fun _ z hz ↦ hsupp z (hsupp_sub hz))
    rw [hμ_y_univ, ENNReal.toReal_ofReal hr_pos.le] at hlem51
    have hproj_eq : projFirstCoords (transportMap ν₁ h_bar (Fin.last n) y) =
        ((n : ℝ) / 2) • ∫ z, ((legendreTransform ψ z).toReal)⁻¹ • z ∂μ_y := by
      have hw_meas_E : Measurable (fun z : E ↦ ((legendreTransform ψ z).toReal)⁻¹ • z) :=
        ((lowerSemicontinuous_legendreTransform ψ).measurable.ereal_toReal.inv).smul measurable_id
      dsimp only [μ_y]
      rw [integral_withDensity_eq_integral_toReal_smul hτ_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hτ_toReal : (fun z : E ↦ (ENNReal.ofReal (τ_y z)).toReal •
          (((legendreTransform ψ z).toReal)⁻¹ • z)) =
          fun z : E ↦ τ_y z • (((legendreTransform ψ z).toReal)⁻¹ • z) := by
        ext z m
        rw [ENNReal.toReal_ofReal (transportTau_pos _).le]
      rw [hτ_toReal]
      have hint_z : Integrable
          (fun z : E ↦ τ_y z • (((legendreTransform ψ z).toReal)⁻¹ • z)) ν₁ := by
        refine Integrable.of_bound (hτ_meas.smul hw_meas_E).aestronglyMeasurable (M_τ * R) ?_
        filter_upwards [hae_good_ν₁] with z ⟨hs_pos, hz_le⟩
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (transportTau_pos _).le,
          Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
        have h1 : ((legendreTransform ψ z).toReal)⁻¹ * ‖z‖ ≤ R :=
          (inv_mul_le_iff₀ hs_pos).mpr (by linarith)
        exact mul_le_mul (hM_τ z) h1 (by positivity)
          (lt_of_lt_of_le (transportTau_pos _) (hM_τ z)).le
      ext k
      rw [projFirstCoords_def, WithLp.ofLp_toLp, transportMap_def, PiLp.smul_apply, smul_eq_mul]
      have hclm1 := (EuclideanSpace.proj k.castSucc).integral_comp_comm hint_vec
      have hclm2 := (EuclideanSpace.proj k).integral_comp_comm hint_z
      change (EuclideanSpace.proj k.castSucc) (∫ z, _ ∂ν₁) =
        ((n : ℝ) / 2) * (EuclideanSpace.proj k) (∫ z, _ ∂ν₁)
      rw [← hclm1, ← hclm2, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae_good_ν₁] with z ⟨hs_pos, hz_le⟩
      have hcond : 0 < (legendreTransform ψ z).toReal ∧
          ‖z‖ ≤ R * (legendreTransform ψ z).toReal := ⟨hs_pos, hz_le⟩
      have hh_bar_eq : (h_bar z).1 = ‖H z‖⁻¹ • H z := by classical simp [h_bar, hs_pos, hz_le]
      have hH_ne : ‖H z‖ ≠ 0 := by
        intro h0
        have hsq : ‖H z‖ ^ 2 = 0 := by simp [h0]
        dsimp only [H] at hsq; rw [norm_sq_liftCoord] at hsq
        have : 0 < (c_n * (legendreTransform ψ z).toReal) ^ 2 :=
          pow_pos (mul_pos hcn_pos hcond.1) 2
        nlinarith [sq_nonneg ‖z‖]
      have hlast_H : (H z) (Fin.last n) = (2 / (n : ℝ)) * (legendreTransform ψ z).toReal :=
        liftCoord_last z _
      have hcast_H : (H z) k.castSucc = z k := liftCoord_castSucc z _ k
      change (τ_y z / (h_bar z).1 (Fin.last n)) * (h_bar z).1 k.castSucc =
        ((n : ℝ) / 2) * (τ_y z * (((legendreTransform ψ z).toReal)⁻¹ * z k))
      rw [hh_bar_eq, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hlast_H, hcast_H]
      have hs_ne : (legendreTransform ψ z).toReal ≠ 0 := hs_pos.ne'
      field_simp [hn_pos.ne', hs_ne, hH_ne]
    refine ⟨hlast_eq ▸ hr_pos, ?_⟩
    rw [hlast_eq, hproj_eq, ← smul_smul]
    exact Set.smul_mem_smul_set hlem51
  -- Deduce inequality and equality rigidity from `lemma_5_3_lintegral` and
  -- `lemma_5_3_sphere_rigidity`
  have hA_vol : volume A_pol = ENNReal.ofReal (volume.real A_pol) :=
    (ENNReal.ofReal_toReal hcpt.measure_lt_top.ne).symm
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcone_fac_pos : 0 < ((n : ℝ) / 2) ^ n * (n.factorial : ℝ) := by positivity
  have hD_lint_real : (∫⁻ w in D, ENNReal.ofReal (Real.exp (-w (Fin.last n)))) =
      ENNReal.ofReal ((((n : ℝ) / 2) ^ n * (n.factorial : ℝ)) * volume.real A_pol) := by
    rw [hD_lint, hA_vol, ← ENNReal.ofReal_mul hcone_fac_pos.le]
  have hlem53 := (lemma_5_3_lintegral hh_iso hi_pos hi_inv_int).2
  have hle_enn : ENNReal.ofReal (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ≤
      ENNReal.ofReal ((((n : ℝ) / 2) ^ n * (n.factorial : ℝ)) * volume.real A_pol) :=
    hlem53.trans ((lintegral_mono_set hrange_sub_D).trans_eq hD_lint_real)
  have hle_real : ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) ≤
      (((n : ℝ) / 2) ^ n * (n.factorial : ℝ)) * volume.real A_pol :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hcone_fac_pos.le measureReal_nonneg)).mp hle_enn
  have hineq : (2 / (n : ℝ)) ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (n.factorial : ℝ) ≤
      volume.real A_pol := by
    have hle_comm : ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) ≤
        volume.real A_pol * (((n : ℝ) / 2) ^ n * (n.factorial : ℝ)) := by
      simpa [mul_comm] using hle_real
    have hdiv := (div_le_iff₀ hcone_fac_pos).mpr hle_comm
    refine le_trans (le_of_eq ?_) hdiv
    rw [div_pow, div_pow]
    field_simp [hn_pos.ne', hfac_pos.ne']
  refine ⟨hineq, fun heq_vol ↦ ?_⟩
  have hD_val : (((n : ℝ) / 2) ^ n * (n.factorial : ℝ)) * volume.real A_pol =
      ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) := by
    rw [heq_vol, div_pow, div_pow]
    field_simp [hn_pos.ne', hfac_pos.ne']
  have hint_range : IntegrableOn (fun z : E1 ↦ Real.exp (-z (Fin.last n)))
      (Set.range (transportMap ν₁ h_bar (Fin.last n))) volume :=
    ⟨(Real.continuous_exp.comp
        ((EuclideanSpace.proj (Fin.last n)).continuous.neg)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mpr
        ((lintegral_mono_set hrange_sub_D).trans_lt
          (by rw [hD_lint_real, hD_val]; exact ENNReal.ofReal_lt_top))⟩
  have hrange_lint_eq :
      (∫⁻ z in Set.range (transportMap ν₁ h_bar (Fin.last n)),
        ENNReal.ofReal (Real.exp (-z (Fin.last n)))) =
        ENNReal.ofReal (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) :=
    le_antisymm
      ((lintegral_mono_set hrange_sub_D).trans_eq (by rw [hD_lint_real, hD_val]))
      hlem53
  have hrange_int_eq :
      (∫ z in Set.range (transportMap ν₁ h_bar (Fin.last n)), Real.exp (-z (Fin.last n))) =
        ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_range
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at hrange_lint_eq
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (by positivity)).mp hrange_lint_eq
  obtain ⟨u, hu_orth, hu_last, hmap_sum⟩ :=
    (lemma_5_3_sphere_rigidity hh_iso hi_pos hi_inv_int hint_range).mp hrange_int_eq
  let K_pol := orthonormalSimplexBody hn u hu_orth hu_last
  have hK_simp : IsCenteredSimplex K_pol :=
    isCenteredSimplex_orthonormalSimplexBody hn u hu_orth hu_last
  have hsub_pol : (K_pol : Set E) ⊆ A_pol :=
    orthonormalSimplex_subset_of_sum_dirac hn hcpt hconv hh_bar_meas
      (fun y ↦ (hrange_sub_D ⟨y, rfl⟩).2) hu_orth hu_last hmap_sum
  have hK_eq_A : (K_pol : Set E) = A_pol :=
    eq_of_subset_of_volume_real_eq (zero_mem_interior_of_isCenteredSimplex hK_simp)
      hcpt hconv hsub_pol
      (heq_vol.trans (volume_real_orthonormalSimplexBody hn u hu_orth hu_last).symm)
  exact ⟨K_pol, hK_eq_A, hK_simp⟩

/-- Total mass of `functionalLyzEllipsoid ψ` when `∀ x, lyzExponent ψ x = ‖x‖ ^ 2 / 2`. -/
private lemma totalMass_functionalLyzEllipsoid_of_isotropic {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hiso_lyz : ∀ x : EuclideanSpace ℝ (Fin n), lyzExponent ψ x = ‖x‖ ^ 2 / 2) :
    Integrable (functionalLyzEllipsoid ψ) volume ∧
      totalMass (functionalLyzEllipsoid ψ) =
        (2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) * unitBallVolume n := by
  have hgauge_ball : ∀ y : EuclideanSpace ℝ (Fin n),
      gauge (ConvexBody.unitBall n : Set (EuclideanSpace ℝ (Fin n))) y = ‖y‖ := fun y ↦ by
    rw [(ConvexBody.unitBall n).gauge_eq_innerSupportFun_polarBody
      (ConvexBody.zero_mem_interior_unitBall n)]
    have hpol : (ConvexBody.unitBall n).polarBody (ConvexBody.zero_mem_interior_unitBall n) =
        ConvexBody.unitBall n := by
      apply ConvexBody.ext; ext z
      change z ∈ (ConvexBody.unitBall n).polarBody _ ↔ z ∈ ConvexBody.unitBall n
      rw [ConvexBody.mem_polarBody, ConvexBody.mem_unitBall]
      constructor
      · intro hz
        by_cases hz0 : z = 0
        · simp [hz0]
        · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have hm : ‖z‖⁻¹ • z ∈ ConvexBody.unitBall n := by
            rw [ConvexBody.mem_unitBall, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
          have hle := hz _ hm
          rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
            inv_mul_cancel_left₀ hz_pos.ne'] at hle
      · intro hz w hw
        rw [ConvexBody.mem_unitBall] at hw
        calc ⟪w, z⟫ ≤ ‖w‖ * ‖z‖ := real_inner_le_norm w z
          _ ≤ 1 * 1 := mul_le_mul hw hz (norm_nonneg z) zero_le_one
          _ = 1 := one_mul 1
    rw [hpol, ConvexBody.innerSupportFun_unitBall]
  have hbase := integral_exp_neg_mul_gauge_sq (ConvexBody.unitBall n)
    (ConvexBody.zero_mem_interior_unitBall n) (c := 1 / 2) (by norm_num)
  have hfn_eq : functionalLyzEllipsoid ψ =
      fun y : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(1 / 2 : ℝ) *
          gauge (ConvexBody.unitBall n : Set (EuclideanSpace ℝ (Fin n))) y ^ 2) := by
    ext y
    rw [functionalLyzEllipsoid_def, hiso_lyz y, hgauge_ball y]
    congr 1; ring
  have hpow : (1 / 2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_div, neg_neg]
  have hvol_ball : volume.real (ConvexBody.unitBall n : Set (EuclideanSpace ℝ (Fin n))) =
      unitBallVolume n := by
    rw [ConvexBody.volume_real_unitBall_eq n, ConvexBody.unitBallVol_def, volume_real_unitBall_eq n]
  rw [hfn_eq, totalMass_def]
  exact ⟨hbase.1, by rw [hbase.2, hpow, hvol_ball]⟩

/-! ### 4. Main Functional LYZ Polar Inequality and Centered-Simplex Rigidity -/

/-- **Theorem 5.1 (level-generalized form with polar-simplex rigidity)**: for any $n \ge 1$,
any integrable convex potential $\varphi$ with $\varphi^*(x) > 0$ for all $x \ne 0$, and any $t > 0$
such that $\varphi^*(x / \varphi^*(x)) \le -\log t$ on $\mathrm{supp}(\mu_f)$, $\Gamma_{-2} f$ is
integrable on $\mathbb{R}^n$,
$$C_{\mathrm{LYZ}}(n) \le |K_t(f^\circ)| \, J(\Gamma_{-2} f),$$
and equality forces $K_t(f^\circ)$ to be an origin-centered simplex (`IsCenteredSimplex`). -/
theorem functional_lyz_polar_inequality_of_level {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < legendreTransform φ x)
    {t : ℝ} (ht : 0 < t)
    (hsupp : ∀ x ∈ (surfaceAreaMeasure φ).support,
      legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x) ≤ (-Real.log t : ℝ)) :
    Integrable (functionalLyzEllipsoid φ) volume ∧
      functionalLyzLowerBound n ≤
        volume.real (upperLevelSet (polarLogConcave φ) t) *
          totalMass (functionalLyzEllipsoid φ) ∧
      (volume.real (upperLevelSet (polarLogConcave φ) t) *
          totalMass (functionalLyzEllipsoid φ) = functionalLyzLowerBound n →
        ∃ K_pol : ConvexBody (EuclideanSpace ℝ (Fin n)),
          (K_pol : Set (EuclideanSpace ℝ (Fin n))) = upperLevelSet (polarLogConcave φ) t ∧
          IsCenteredSimplex K_pol) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint_φ := integrable_norm_sq_inv_legendre_of_pos_level hφ hpos ht hsupp
  have hpd := posDef_lyzMatrix hn hφ hpos hint_φ
  have hint_lyz := (totalMass_functionalLyzEllipsoid hn hφ hpos hint_φ).1
  obtain ⟨T, hT_iso⟩ := exists_linearEquiv_isotropic_lyz hφ hpos hint_φ hpd
  let ψ : E → ℝ := φ ∘ T
  have hψ : IsLogConcavePotential ψ := hφ.comp_linearEquiv T
  have hpos_ψ : ∀ z : E, z ≠ 0 → 0 < legendreTransform ψ z := fun z hz ↦ by
    rw [legendreTransform_comp_linearEquiv]
    exact hpos (invAdjointEquiv T z) ((invAdjointEquiv T).map_ne_zero_iff.mpr hz)
  have hsupp_ψ : ∀ z ∈ (surfaceAreaMeasure ψ).support,
      legendreTransform ψ (((legendreTransform ψ z).toReal)⁻¹ • z) ≤ (-Real.log t : ℝ) := by
    intro z hz
    have hw_supp : invAdjointEquiv T z ∈ (surfaceAreaMeasure φ).support := by
      by_contra hnot
      let U : Set E := (surfaceAreaMeasure φ).supportᶜ
      have hU_open : IsOpen U := Measure.isOpen_compl_support
      have hU_zero : (surfaceAreaMeasure φ) U = 0 := Measure.measure_compl_support
      let V : Set E := (invAdjointEquiv T) ⁻¹' U
      have hV_open : IsOpen V :=
        hU_open.preimage (invAdjointEquiv T).toContinuousLinearEquiv.continuous
      have hV_zero : (surfaceAreaMeasure ψ) V = 0 := by
        have hS_m : Measurable ((invAdjointEquiv T).symm : E → E) :=
          (invAdjointEquiv T).symm.toContinuousLinearEquiv.continuous.measurable
        have hpre_eq : (invAdjointEquiv T).symm ⁻¹' V = U := by
          ext u; simp [V]
        rw [surfaceAreaMeasure_comp_linearEquiv hφ T, smul_apply,
          Measure.map_apply hS_m hV_open.measurableSet, hpre_eq, hU_zero, smul_zero]
      exact notMem_support_of_isOpen_measure_zero hV_open hV_zero hnot hz
    rw [legendreTransform_comp_linearEquiv, legendreTransform_comp_linearEquiv, map_smul]
    exact hsupp (invAdjointEquiv T z) hw_supp
  obtain ⟨hcore_le, hcore_eq⟩ :=
    isotropic_core_inequality_and_rigidity hn hψ hpos_ψ hT_iso ht hsupp_ψ
  have hmass_ψ := (totalMass_functionalLyzEllipsoid_of_isotropic hT_iso).2
  have hinv_prod := volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv hφ T t
  set M_ψ : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) * unitBallVolume n
  have hM_ψ_pos : 0 < M_ψ := mul_pos
    (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by positivity)))
    (unitBallVolume_pos n)
  have hlb_eq : ((2 / (n : ℝ)) ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (n.factorial : ℝ)) *
      M_ψ = functionalLyzLowerBound n := by
    have h28 : (2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) / 2) = (8 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos,
        show (n : ℝ) + (n : ℝ) / 2 = 3 * ((n : ℝ) / 2) by ring,
        Real.rpow_mul zero_le_two, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
    dsimp [M_ψ]
    rw [functionalLyzLowerBound_def, div_pow]
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnpow_ne : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n hn_pos.ne'
    calc (2 : ℝ) ^ n / (n : ℝ) ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (n.factorial : ℝ) *
          ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) * unitBallVolume n)
        = ((2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) / 2)) *
            ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) *
            unitBallVolume n / ((n.factorial : ℝ) * (n : ℝ) ^ n) := by
          field_simp [hfac_ne, hnpow_ne]
      _ = (8 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) *
            Real.Gamma ((n : ℝ) / 2 + 1) * unitBallVolume n /
            ((n.factorial : ℝ) * (n : ℝ) ^ n) := by rw [h28]
  have hineq_φ : functionalLyzLowerBound n ≤
      volume.real (upperLevelSet (polarLogConcave φ) t) *
        totalMass (functionalLyzEllipsoid φ) := by
    rw [← hinv_prod, hmass_ψ, ← hlb_eq]
    exact mul_le_mul_of_nonneg_right hcore_le hM_ψ_pos.le
  refine ⟨hint_lyz, hineq_φ, fun heq_φ ↦ ?_⟩
  have heq_ψ : volume.real (upperLevelSet (polarLogConcave ψ) t) =
      (2 / (n : ℝ)) ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (n.factorial : ℝ) := by
    rw [← hinv_prod, hmass_ψ, ← hlb_eq] at heq_φ
    exact mul_right_cancel₀ hM_ψ_pos.ne' heq_φ
  obtain ⟨K_ψ, hK_ψ_set, hK_ψ_simp⟩ := hcore_eq heq_ψ
  refine ⟨mapLinearEquiv (invAdjointEquiv T) K_ψ, ?_,
    (isCenteredSimplex_mapLinearEquiv_iff (invAdjointEquiv T) K_ψ).mpr hK_ψ_simp⟩
  rw [coe_mapLinearEquiv, hK_ψ_set, upperLevelSet_polarLogConcave_comp_linearEquiv]
  ext x
  simp only [mem_image]
  exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
    fun hx ↦ ⟨(invAdjointEquiv T).symm x, ⟨x, hx, rfl⟩, LinearEquiv.apply_symm_apply _ x⟩⟩

/-- **Main Theorem** for finite
`polarSupportSup φ`: for every $n \ge 1$ and every $f = e^{-\varphi} \in \mathrm{LC}_n$ with
$\varphi^*(x) > 0$ for $x \ne 0$ and `polarSupportSup φ ≠ ⊤`, `0 < criticalPolarLevel φ`,
`functionalLyzEllipsoid φ` is integrable, and
$$\frac{8^{n/2} (n + 1)^{(n+1)/2} \Gamma(n/2 + 1) \omega_n}{n! \, n^n}
  \le |K_t(f^\circ)| \, J(\Gamma_{-2} f)$$
at $t = \mathrm{criticalPolarLevel}\,\varphi$. -/
theorem functional_lyz_polar_inequality {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < legendreTransform φ x)
    (hfin : polarSupportSup φ ≠ ⊤) :
    0 < criticalPolarLevel φ ∧
      Integrable (functionalLyzEllipsoid φ) volume ∧
      functionalLyzLowerBound n ≤
        volume.real (upperLevelSet (polarLogConcave φ) (criticalPolarLevel φ)) *
          totalMass (functionalLyzEllipsoid φ) := by
  obtain ⟨_, hiff, hbound⟩ := criticalPolarLevel_nonneg_and_bound hφ
  have ht : 0 < criticalPolarLevel φ := hiff.mp hfin
  obtain ⟨hint, hineq, _⟩ :=
    functional_lyz_polar_inequality_of_level hn hφ hpos ht (hbound ht)
  exact ⟨ht, hint, hineq⟩

end Papers.arxiv_2310_12413
