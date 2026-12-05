module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwei Ma, Yahong Guo, Zhenqiu Zhang,
   "Radial symmetry and Liouville theorem for master equations", arXiv:2306.11554,
   https://arxiv.org/abs/2306.11554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11554.Definitions
public import Papers.arxiv_2306_11554.OperatorProperties

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kernel Bounds, Antisymmetric Half-Space Estimates, and Gamma Identities

Analytic estimates and structural identities for the space-time fractional heat kernel
$K_{n,s}(x,t;y,\tau) = (t-\tau)^{-(n/2+1+s)} \exp(-\|x-y\|^2/(4(t-\tau)))$ used throughout
Sections 1, 3, and 4 of Lingwei Ma, Yahong Guo, and Zhenqiu Zhang,
*Radial symmetry and Liouville theorem for master equations* (`arXiv:2306.11554`):

## Main declarations

- `Papers.arxiv_2306_11554.integrable_gaussian_euclidean`: integrability of Gaussian kernels
  $y \mapsto \exp(-a \|x - y\|^2)$ on $\mathbb{R}^n$ for $a > 0$.
- `Papers.arxiv_2306_11554.volume_hyperplane_eq_zero`: Lebesgue nullity of every affine
  hyperplane $T_{\nu,\lambda}$ ($\|\nu\| = 1$).
- `Papers.arxiv_2306_11554.isSlowlyIncreasing_of_bounded`: every measurable globally bounded
  function belongs to $\mathcal{L}(\mathbb{R}^n \times \mathbb{R})$.
- `Papers.arxiv_2306_11554.fractionalHeatKernel_reflectAcross_lt`: strict kernel decay across
  a reflecting hyperplane $K_{n,s}(x,t;y^{\nu,\lambda},\tau) < K_{n,s}(x,t;y,\tau)$ for
  $x, y \in \Sigma_{\nu,\lambda}$.
- `Papers.arxiv_2306_11554.spatialIntegral_halfSpace_antisymm`,
  `Papers.arxiv_2306_11554.fractionalHeatOp_min_le_of_antisymm`,
  `Papers.arxiv_2306_11554.fractionalHeatOp_max_ge_of_antisymm`,
  `Papers.arxiv_2306_11554.fractionalHeatOp_strict_zero_of_antisymm`: half-space reflection
  folding, minimum/maximum point kernel inequalities (`\eqref{NRP7}`, `\eqref{MPUB7}`,
  `\eqref{MR8}`), and strong zero-propagation (`\eqref{NRP9}`, `\eqref{w=0}`, `\eqref{MR12}`).
- `Papers.arxiv_2306_11554.integral_Iio_fractionalHeatKernel`: exact temporal Gamma identity
  $C_{n,s} \int_{-\infty}^t K_{n,s}(x,t;z,\tau)\,d\tau =
  \frac{4^s \Gamma(n/2+s)}{\pi^{n/2}|\Gamma(-s)|} \|x - z\|^{-(n+2s)}$.
- `Papers.arxiv_2306_11554.integrableOn_leftHalfSpace_rpow`,
  `Papers.arxiv_2306_11554.integral_leftHalfSpace_rpow_ge`: integrability and quantitative slab
  lower bound $\int_{\Sigma_{\nu,\lambda}} \|x - y^{\nu,\lambda}\|^{-(n+2s)}\,dy \ge
  c_{\mathrm{slab}} / d^{2s}$ for $x \in \Sigma_{\nu,\lambda}$ within distance $d > 0$ of
  $T_{\nu,\lambda}$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter Topology

/-! ### Gaussian Integrability and Hyperplane Nullity -/

/-- Integrability of the $n$-dimensional Gaussian $y \mapsto \exp(-a \|x - y\|^2)$ for $a > 0$. -/
theorem integrable_gaussian_euclidean (n : ℕ) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖x - y‖ ^ 2)) := by
  have hrev : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖x - y‖ ^ 2)) =
      fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖y - x‖ ^ 2) := by
    ext y; rw [norm_sub_rev]
  rw [hrev]
  have hshift := (measurePreserving_sub_right volume x).integrable_comp_emb
    (Homeomorph.subRight x).measurableEmbedding
    (g := fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖y‖ ^ 2))
  have hpi := (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (g := fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖y‖ ^ 2))
  refine hshift.mpr (hpi.mp ?_)
  have hprod : ((fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖y‖ ^ 2)) ∘
      WithLp.toLp 2) =
      fun z : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-a * (z i) ^ 2) := by
    ext z; simp only [Function.comp_apply]; rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  exact Integrable.fintype_prod (fun (_ : Fin n) ↦ integrable_exp_neg_mul_sq ha)

/-- Every affine hyperplane $T_{\nu,\lambda} = \{x \mid \langle x, \nu \rangle = \lambda\}$
normal to a unit vector $\nu$ has $n$-dimensional Lebesgue measure zero. -/
theorem volume_hyperplane_eq_zero {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (lam : ℝ) :
    volume (hyperplane ν lam) = 0 := by
  have hν_inner : inner ℝ ν ν = 1 := by
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    AffineSubspace.mk' (lam • ν) (LinearMap.ker (innerSL ℝ ν).toLinearMap)
  have hS_eq : (S : Set (EuclideanSpace ℝ (Fin n))) = hyperplane ν lam := by
    ext x
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, vsub_eq_sub, inner_sub_right,
      inner_smul_right, hν_inner, mul_one, hyperplane_def, mem_ofPred_eq, sub_eq_zero,
      real_inner_comm]
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hmem : lam • ν + ν ∈ (S : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [htop]; trivial
    rw [hS_eq, hyperplane_def, mem_ofPred_eq, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hν_inner] at hmem
    linarith
  rw [← hS_eq]
  exact Measure.addHaar_affineSubspace volume S hS_ne_top

/-! ### Slowly Increasing Criterion for Bounded Functions -/

/-- Any measurable globally bounded function $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$
belongs to the slowly increasing space $\mathcal{L}(\mathbb{R}^n \times \mathbb{R})$ for every
$s > 0$. -/
theorem isSlowlyIncreasing_of_bounded {n : ℕ} {s : ℝ} (hs0 : 0 < s)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u) volume)
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), |u x t| ≤ M) :
    IsSlowlyIncreasing n s u := by
  obtain ⟨M, hM0, hM⟩ := hu_bdd
  refine ⟨fun K hK ↦ ?_, fun t ↦ ?_⟩
  · refine IntegrableOn.mono_set ?_ (subset_refl K)
    exact (integrableOn_const (C := M) (hs := hK.measure_lt_top.ne)).mono'
      hu_meas.restrict (by
        filter_upwards with p
        rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
        exact hM p.1 p.2)
  · have hmeas_p : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          |u p.1 p.2| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
            (1 + (t - p.2) ^ ((n : ℝ) / 2 + 1 + s))) volume := by
      refine (hu_meas.norm.mul (Real.measurable_exp.comp
        ((measurable_fst.norm.pow_const 2).neg.mul
          (measurable_inv.comp
            (measurable_const.mul
              (measurable_const.sub measurable_snd))))).aestronglyMeasurable).mul
        (measurable_inv.comp (measurable_const.add
          ((measurable_const.sub measurable_snd).pow_const _))).aestronglyMeasurable
    have hsplit : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Iio t =
        (Set.univ ×ˢ Set.Iic (t - 1)) ∪ (Set.univ ×ˢ Set.Ioo (t - 1) t) := by
      ext p; simp only [mem_prod, mem_univ, true_and, mem_Iio, mem_union, mem_Iic, mem_Ioo]
      constructor
      · intro h
        by_cases h1 : p.2 ≤ t - 1
        · exact Or.inl h1
        · exact Or.inr ⟨by linarith, h⟩
      · rintro (h | ⟨_, h⟩) <;> linarith
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hdom_far : IntegrableOn
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            M * Real.exp (-(1 / (4 * (t - p.2))) * ‖(0 : EuclideanSpace ℝ (Fin n)) - p.1‖ ^ 2) /
              (t - p.2) ^ ((n : ℝ) / 2 + 1 + s))
          (Set.univ ×ˢ Set.Iic (t - 1)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
          Measure.restrict_univ, integrable_prod_iff']
        · refine ⟨?_, ?_⟩
          · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Iic] with τ hτ
            simp only [mem_Iic] at hτ
            have hdt : 0 < t - τ := by linarith
            have ha : 0 < 1 / (4 * (t - τ)) := by positivity
            have h1 := (integrable_gaussian_euclidean n ha 0).const_mul M
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
              h1.div_const ((t - τ) ^ ((n : ℝ) / 2 + 1 + s))
          · have hint_t : IntegrableOn (fun τ : ℝ ↦
                M * (4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ (-1 - s)) (Set.Iic (t - 1)) := by
              have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (t - 1) := by
                ext τ; simp only [mem_preimage, mem_Ici, mem_Iic]
                constructor <;> intro h <;> linarith
              rw [← hpre]
              exact ((Measure.measurePreserving_sub_left volume t).integrableOn_comp_preimage
                (measurableEmbedding_subLeft t)).mpr
                (((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).congr_set_ae
                  Ioi_ae_eq_Ici.symm).const_mul _)
            refine hint_t.congr_fun (fun τ hτ ↦ ?_) measurableSet_Iic
            simp only [mem_Iic] at hτ
            have hdt : 0 < t - τ := by linarith
            have ha : 0 < 1 / (4 * (t - τ)) := by positivity
            have heval : (∫ y : EuclideanSpace ℝ (Fin n),
                M * Real.exp (-(1 / (4 * (t - τ))) * ‖(0 : EuclideanSpace ℝ (Fin n)) - y‖ ^ 2) /
                  (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) =
                M * (4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ (-1 - s) := by
              simp_rw [div_eq_mul_inv, mul_assoc]
              rw [integral_const_mul, integral_mul_const, one_mul,
                ← one_div (4 * (t - τ)), ← div_eq_mul_inv (n : ℝ) 2,
                integral_gaussian_euclidean n ha 0]
              have hpi : Real.pi / (1 / (4 * (t - τ))) = (4 * Real.pi) * (t - τ) := by field_simp
              rw [hpi, Real.mul_rpow (by positivity) hdt.le]
              have hpow : (t - τ) ^ ((n : ℝ) / 2 + 1 + s) =
                  (t - τ) ^ ((n : ℝ) / 2) * (t - τ) ^ (1 + s) := by
                rw [← Real.rpow_add hdt]; ring_nf
              have hneg : (t - τ) ^ (-1 - s) = ((t - τ) ^ (1 + s))⁻¹ := by
                rw [show (-1 - s : ℝ) = -(1 + s) by ring, Real.rpow_neg hdt.le]
              rw [hpow, hneg]
              have hne : (t - τ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
              field_simp
            have hnorm_in : (∫ x : EuclideanSpace ℝ (Fin n),
                ‖M * Real.exp
                    (-(1 / (4 * (t - (x, τ).2))) *
                      ‖(0 : EuclideanSpace ℝ (Fin n)) - (x, τ).1‖ ^ 2) /
                  (t - (x, τ).2) ^ ((n : ℝ) / 2 + 1 + s)‖) =
                ∫ y : EuclideanSpace ℝ (Fin n),
                  M * Real.exp (-(1 / (4 * (t - τ))) * ‖(0 : EuclideanSpace ℝ (Fin n)) - y‖ ^ 2) /
                    (t - τ) ^ ((n : ℝ) / 2 + 1 + s) :=
              integral_congr_ae
                (Filter.Eventually.of_forall fun y ↦ Real.norm_of_nonneg (by positivity))
            rw [hnorm_in, heval]
        · simp_rw [div_eq_mul_inv, one_mul]
          exact ((measurable_const.mul (Real.measurable_exp.comp
            ((measurable_inv.comp
              (measurable_const.mul (measurable_const.sub measurable_snd))).neg.mul
              ((measurable_const.sub measurable_fst).norm.pow_const 2)))).mul
            (measurable_inv.comp
              (((measurable_const (a := t)).sub
                  (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ))).pow_const
                ((n : ℝ) / 2 + 1 + s)))).aestronglyMeasurable
      refine hdom_far.mono' hmeas_p.restrict ?_
      filter_upwards
        [ae_restrict_mem (MeasurableSet.prod MeasurableSet.univ measurableSet_Iic)] with p hp
      simp only [mem_prod, mem_univ, true_and, mem_Iic] at hp
      have hdt : 0 < t - p.2 := by linarith
      have hden : (t - p.2) ^ ((n : ℝ) / 2 + 1 + s) ≤
          1 + (t - p.2) ^ ((n : ℝ) / 2 + 1 + s) := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc |u p.1 p.2| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
              (1 + (t - p.2) ^ ((n : ℝ) / 2 + 1 + s))
          ≤ M * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
              (1 + (t - p.2) ^ ((n : ℝ) / 2 + 1 + s)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hM p.1 p.2) (Real.exp_pos _).le) (by positivity)
        _ ≤ M * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
              (t - p.2) ^ ((n : ℝ) / 2 + 1 + s) :=
            div_le_div_of_nonneg_left (mul_nonneg hM0 (Real.exp_pos _).le)
              (rpow_pos_of_pos hdt _) hden
        _ = M * Real.exp (-(1 / (4 * (t - p.2))) * ‖(0 : EuclideanSpace ℝ (Fin n)) - p.1‖ ^ 2) /
              (t - p.2) ^ ((n : ℝ) / 2 + 1 + s) := by
            simp only [zero_sub, norm_neg]
            congr 1; field_simp [hdt.ne']
    · have hdom_near : IntegrableOn
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            (M * Real.exp (-(1 / 4 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin n)) - p.1‖ ^ 2)) * (1 : ℝ))
          (Set.univ ×ˢ Set.Ioo (t - 1) t) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact ((integrable_gaussian_euclidean n (by positivity : (0 : ℝ) < 1 / 4) 0).const_mul
          M).integrableOn.mul_prod
          (integrableOn_const (C := 1) (hs := measure_Ioo_lt_top.ne))
      refine hdom_near.mono' hmeas_p.restrict ?_
      filter_upwards
        [ae_restrict_mem (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioo)] with p hp
      simp only [mem_prod, mem_univ, true_and, mem_Ioo] at hp
      have hdt0 : 0 < t - p.2 := by linarith
      have hdt1 : t - p.2 < 1 := by linarith
      have hden1 : (1 : ℝ) ≤ 1 + (t - p.2) ^ ((n : ℝ) / 2 + 1 + s) := by
        linarith [rpow_nonneg hdt0.le ((n : ℝ) / 2 + 1 + s)]
      have hexp_le : -‖p.1‖ ^ 2 / (4 * (t - p.2)) ≤
          -(1 / 4 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin n)) - p.1‖ ^ 2 := by
        simp only [zero_sub, norm_neg]
        have h1 : ‖p.1‖ ^ 2 / 4 ≤ ‖p.1‖ ^ 2 / (4 * (t - p.2)) := by
          gcongr; linarith
        have h2 : (1 / 4 : ℝ) * ‖p.1‖ ^ 2 = ‖p.1‖ ^ 2 / 4 := by ring
        rw [neg_div]; linarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc |u p.1 p.2| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
              (1 + (t - p.2) ^ ((n : ℝ) / 2 + 1 + s))
          ≤ M * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
              (1 + (t - p.2) ^ ((n : ℝ) / 2 + 1 + s)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hM p.1 p.2) (Real.exp_pos _).le) (by positivity)
        _ ≤ M * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) :=
            div_le_self (mul_nonneg hM0 (Real.exp_pos _).le) hden1
        _ ≤ (M * Real.exp (-(1 / 4 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin n)) - p.1‖ ^ 2)) * 1 := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hM0

/-! ### Antisymmetric Half-Space Representation and Kernel Monotonicity -/

/-- Strict monotonicity of the space-time fractional heat kernel under hyperplane reflection:
for $x, y \in \Sigma_{\nu,\lambda}$ ($\|\nu\| = 1$) and $\tau < t$,
$K_{n,s}(x,t;y^{\nu,\lambda},\tau) < K_{n,s}(x,t;y,\tau)$. -/
theorem fractionalHeatKernel_reflectAcross_lt {n : ℕ} (s : ℝ)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {lam : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ leftHalfSpace ν lam) (hy : y ∈ leftHalfSpace ν lam)
    {t τ : ℝ} (hτ : τ < t) :
    fractionalHeatKernel n s x t (reflectAcross ν lam y) τ <
      fractionalHeatKernel n s x t y τ := by
  have hdt : 0 < t - τ := sub_pos.mpr hτ
  have hdist : ‖x - y‖ < ‖x - reflectAcross ν lam y‖ :=
    norm_sub_lt_norm_sub_reflectAcross hν hx hy
  have hsq : ‖x - y‖ ^ 2 < ‖x - reflectAcross ν lam y‖ ^ 2 := by
    nlinarith [norm_nonneg (x - y), norm_nonneg (x - reflectAcross ν lam y)]
  simp only [fractionalHeatKernel_def]
  refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) (rpow_pos_of_pos hdt _)
  exact div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity)

/-- Spatial integrability of $y \mapsto K_{n,s}(x,t;y^{\nu,\lambda},\tau)$ on
$\Sigma_{\nu,\lambda}$ for $x \in \Sigma_{\nu,\lambda}$ and $\tau < t$. -/
theorem integrableOn_fractionalHeatKernel_reflect {n : ℕ} (s : ℝ)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ leftHalfSpace ν lam)
    {t τ : ℝ} (hτ : τ < t) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) (leftHalfSpace ν lam) := by
  have hH_meas : MeasurableSet (leftHalfSpace ν lam) :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const |>.measurableSet
  have hrefl_cont : Continuous (reflectAcross ν lam) :=
    (isometry_reflectAcross hν lam).continuous
  have hker_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) := by
    simp only [fractionalHeatKernel_def]
    exact (Real.continuous_exp.comp
      (((continuous_const.sub hrefl_cont).norm.pow 2).neg.div_const _)).div_const _
  have hdt : 0 < t - τ := sub_pos.mpr hτ
  have ha : 0 < 1 / (4 * (t - τ)) := by positivity
  have hdom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
        Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2)) (leftHalfSpace ν lam) :=
    ((integrable_gaussian_euclidean n ha x).const_mul _).integrableOn
  refine hdom.mono' hker_cont.measurable.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem hH_meas] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (fractionalHeatKernel_pos n s x _ hτ)]
  refine le_trans (fractionalHeatKernel_reflectAcross_lt s hν hx hy hτ).le ?_
  simp only [fractionalHeatKernel_def]
  have hexp : -‖x - y‖ ^ 2 / (4 * (t - τ)) = -(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2 := by ring
  rw [hexp]; ring_nf; exact le_rfl

/-- For an antisymmetric function $w(y^{\nu,\lambda}, \tau) = -w(y,\tau)$ ($\|\nu\| = 1$),
the spatial integral against the fractional heat kernel folds onto the half-space
$\Sigma_{\nu,\lambda}$ as
$\int_{\Sigma_{\nu,\lambda}} [(w(x,t) - w(y,\tau)) K(x,t;y,\tau) +
(w(x,t) + w(y,\tau)) K(x,t;y^{\nu,\lambda},\tau)]\,dy$. -/
theorem spatialIntegral_halfSpace_antisymm {n : ℕ} (s : ℝ)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_anti : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
      w (reflectAcross ν lam y) τ = -w y τ)
    (x : EuclideanSpace ℝ (Fin n)) (t τ : ℝ)
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (w x t - w y τ) * fractionalHeatKernel n s x t y τ)) :
    (∫ y : EuclideanSpace ℝ (Fin n),
      (w x t - w y τ) * fractionalHeatKernel n s x t y τ) =
    ∫ y in leftHalfSpace ν lam,
      ((w x t - w y τ) * fractionalHeatKernel n s x t y τ +
       (w x t + w y τ) * fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) := by
  have hH_meas : MeasurableSet (leftHalfSpace ν lam) :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const |>.measurableSet
  have hT_meas : MeasurableSet (hyperplane ν lam) :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const |>.measurableSet
  have hR_img : (reflectAcross ν lam) '' leftHalfSpace ν lam =
      {y | lam < inner ℝ y ν} := by
    ext y; simp only [mem_image, leftHalfSpace_def, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [inner_reflectAcross hν]
      linarith
    · intro hy
      refine ⟨reflectAcross ν lam y, ?_, reflectAcross_involutive hν lam y⟩
      rw [inner_reflectAcross hν]
      linarith
  have hR_meas : MeasurableSet ((reflectAcross ν lam) '' leftHalfSpace ν lam) := by
    rw [hR_img]
    exact isOpen_lt continuous_const (continuous_id.inner continuous_const) |>.measurableSet
  have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) =
      leftHalfSpace ν lam ∪ (hyperplane ν lam ∪ (reflectAcross ν lam) '' leftHalfSpace ν lam) := by
    ext y; rw [hR_img]
    simp only [mem_univ, mem_union, leftHalfSpace_def, hyperplane_def, mem_ofPred_eq, true_iff]
    rcases lt_trichotomy (inner ℝ y ν) lam with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hdisj1 : Disjoint (leftHalfSpace ν lam)
      (hyperplane ν lam ∪ (reflectAcross ν lam) '' leftHalfSpace ν lam) := by
    rw [hR_img, Set.disjoint_left]; intro y hy1 hy2
    simp only [leftHalfSpace_def, hyperplane_def, mem_union, mem_ofPred_eq] at hy1 hy2
    rcases hy2 with h2 | h3 <;> linarith
  have hdisj2 : Disjoint (hyperplane ν lam) ((reflectAcross ν lam) '' leftHalfSpace ν lam) := by
    rw [hR_img, Set.disjoint_left]; intro y hy1 hy2
    simp only [hyperplane_def, mem_ofPred_eq] at hy1 hy2
    linarith
  rw [← setIntegral_univ, huniv,
    setIntegral_union hdisj1 (hT_meas.union hR_meas) hint.integrableOn hint.integrableOn,
    setIntegral_union hdisj2 hR_meas hint.integrableOn hint.integrableOn,
    setIntegral_measure_zero _ (volume_hyperplane_eq_zero hν lam), zero_add]
  have hrefl_int :
      (∫ y in (reflectAcross ν lam) '' leftHalfSpace ν lam,
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ) =
      ∫ y in leftHalfSpace ν lam,
        (w x t + w y τ) * fractionalHeatKernel n s x t (reflectAcross ν lam y) τ := by
    rw [(measurePreserving_reflectAcross hν lam).setIntegral_image_emb
      (measurableEmbedding_reflectAcross hν lam)]
    refine setIntegral_congr_fun hH_meas fun y _ ↦ ?_
    rw [hw_anti y τ]
    ring
  rw [hrefl_int, ← integral_add hint.integrableOn ?_]
  have hcomp_int : Integrable
      ((fun z : EuclideanSpace ℝ (Fin n) ↦
        (w x t - w z τ) * fractionalHeatKernel n s x t z τ) ∘ reflectAcross ν lam) :=
    ((measurePreserving_reflectAcross hν lam).integrable_comp_emb
      (measurableEmbedding_reflectAcross hν lam)).mpr hint
  refine hcomp_int.integrableOn.congr_fun (fun y _ ↦ ?_) hH_meas
  simp only [Function.comp_apply, hw_anti]
  ring

/-- Minimum-point inequality (`\eqref{NRP7}` / `\eqref{MR8}`): if $w$ is antisymmetric across
$T_{\nu,\lambda}$, $x \in \Sigma_{\nu,\lambda}$, and $w(x,t) \le w(y,\tau)$ for all
$y \in \Sigma_{\nu,\lambda}$ and $\tau < t$, then
$(\partial_t - \Delta)^s w(x,t) \le 2 C_{n,s} w(x,t)
\int_{-\infty}^t \int_{\Sigma_{\nu,\lambda}} K_{n,s}(x,t;y^{\nu,\lambda},\tau)\,dy\,d\tau$. -/
theorem fractionalHeatOp_min_le_of_antisymm {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_anti : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
      w (reflectAcross ν lam y) τ = -w y τ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ leftHalfSpace ν lam) (t : ℝ)
    (hmin : ∀ y ∈ leftHalfSpace ν lam, ∀ τ ∈ Set.Iio t, w x t ≤ w y τ)
    (hint_y : ∀ τ ∈ Set.Iio t, Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ))
    (hint_t_lhs : IntegrableOn
      (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ) (Set.Iio t))
    (hint_t_rhs : IntegrableOn
      (fun τ : ℝ ↦ ∫ y in leftHalfSpace ν lam,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) (Set.Iio t)) :
    fractionalHeatOp n s w x t ≤
      2 * fractionalHeatConst n s * w x t *
        ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
          fractionalHeatKernel n s x t (reflectAcross ν lam y) τ := by
  have hH_meas : MeasurableSet (leftHalfSpace ν lam) :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const |>.measurableSet
  have hC_pos := fractionalHeatConst_pos n hs0 hs1
  rw [fractionalHeatOp_def]
  have hstep : (∫ τ in Set.Iio t, ∫ y : EuclideanSpace ℝ (Fin n),
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ) ≤
      (2 * w x t) * ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_t_lhs (hint_t_rhs.const_mul _) measurableSet_Iio fun τ hτ ↦ ?_
    rw [spatialIntegral_halfSpace_antisymm s hν lam hw_anti x t τ (hint_y τ hτ)]
    have hK_int := integrableOn_fractionalHeatKernel_reflect s hν lam hx hτ
    have hint1 : IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (w x t - w y τ) * fractionalHeatKernel n s x t y τ +
          (w x t + w y τ) * fractionalHeatKernel n s x t (reflectAcross ν lam y) τ)
        (leftHalfSpace ν lam) := by
      refine (hint_y τ hτ).integrableOn.add ?_
      have hcomp_int : Integrable
          ((fun z : EuclideanSpace ℝ (Fin n) ↦
            (w x t - w z τ) * fractionalHeatKernel n s x t z τ) ∘ reflectAcross ν lam) :=
        ((measurePreserving_reflectAcross hν lam).integrable_comp_emb
          (measurableEmbedding_reflectAcross hν lam)).mpr (hint_y τ hτ)
      refine hcomp_int.integrableOn.congr_fun (fun y _ ↦ ?_) hH_meas
      simp only [Function.comp_apply, hw_anti]; ring
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint1 (hK_int.const_mul _) hH_meas fun y hy ↦ ?_
    have hdiff_nonpos : w x t - w y τ ≤ 0 := sub_nonpos.mpr (hmin y hy τ hτ)
    have hK_lt := (fractionalHeatKernel_reflectAcross_lt s hν hx hy hτ).le
    have h1 : (w x t - w y τ) * fractionalHeatKernel n s x t y τ ≤
        (w x t - w y τ) * fractionalHeatKernel n s x t (reflectAcross ν lam y) τ :=
      mul_le_mul_of_nonpos_left hK_lt hdiff_nonpos
    linarith
  calc fractionalHeatConst n s *
        ∫ τ in Set.Iio t, ∫ y : EuclideanSpace ℝ (Fin n),
          (w x t - w y τ) * fractionalHeatKernel n s x t y τ
      ≤ fractionalHeatConst n s *
          ((2 * w x t) * ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
            fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) :=
        mul_le_mul_of_nonneg_left hstep hC_pos.le
    _ = 2 * fractionalHeatConst n s * w x t *
          ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
            fractionalHeatKernel n s x t (reflectAcross ν lam y) τ := by ring

/-- Maximum-point inequality (`\eqref{MPUB7}`): if $w$ is antisymmetric across $T_{\nu,\lambda}$,
$x \in \Sigma_{\nu,\lambda}$, and $w(y,\tau) \le w(x,t)$ for all $y \in \Sigma_{\nu,\lambda}$ and
$\tau < t$, then
$(\partial_t - \Delta)^s w(x,t) \ge 2 C_{n,s} w(x,t)
\int_{-\infty}^t \int_{\Sigma_{\nu,\lambda}} K_{n,s}(x,t;y^{\nu,\lambda},\tau)\,dy\,d\tau$. -/
theorem fractionalHeatOp_max_ge_of_antisymm {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_anti : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
      w (reflectAcross ν lam y) τ = -w y τ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ leftHalfSpace ν lam) (t : ℝ)
    (hmax : ∀ y ∈ leftHalfSpace ν lam, ∀ τ ∈ Set.Iio t, w y τ ≤ w x t)
    (hint_y : ∀ τ ∈ Set.Iio t, Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ))
    (hint_t_lhs : IntegrableOn
      (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ) (Set.Iio t))
    (hint_t_rhs : IntegrableOn
      (fun τ : ℝ ↦ ∫ y in leftHalfSpace ν lam,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) (Set.Iio t)) :
    2 * fractionalHeatConst n s * w x t *
      ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ ≤
      fractionalHeatOp n s w x t := by
  have hH_meas : MeasurableSet (leftHalfSpace ν lam) :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const |>.measurableSet
  have hC_pos := fractionalHeatConst_pos n hs0 hs1
  rw [fractionalHeatOp_def]
  have hstep : (2 * w x t) * ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ ≤
      ∫ τ in Set.Iio t, ∫ y : EuclideanSpace ℝ (Fin n),
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_t_rhs.const_mul _) hint_t_lhs measurableSet_Iio fun τ hτ ↦ ?_
    rw [spatialIntegral_halfSpace_antisymm s hν lam hw_anti x t τ (hint_y τ hτ)]
    have hK_int := integrableOn_fractionalHeatKernel_reflect s hν lam hx hτ
    have hint1 : IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (w x t - w y τ) * fractionalHeatKernel n s x t y τ +
          (w x t + w y τ) * fractionalHeatKernel n s x t (reflectAcross ν lam y) τ)
        (leftHalfSpace ν lam) := by
      refine (hint_y τ hτ).integrableOn.add ?_
      have hcomp_int : Integrable
          ((fun z : EuclideanSpace ℝ (Fin n) ↦
            (w x t - w z τ) * fractionalHeatKernel n s x t z τ) ∘ reflectAcross ν lam) :=
        ((measurePreserving_reflectAcross hν lam).integrable_comp_emb
          (measurableEmbedding_reflectAcross hν lam)).mpr (hint_y τ hτ)
      refine hcomp_int.integrableOn.congr_fun (fun y _ ↦ ?_) hH_meas
      simp only [Function.comp_apply, hw_anti]; ring
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hK_int.const_mul _) hint1 hH_meas fun y hy ↦ ?_
    have hdiff_nonneg : 0 ≤ w x t - w y τ := sub_nonneg.mpr (hmax y hy τ hτ)
    have hK_lt := (fractionalHeatKernel_reflectAcross_lt s hν hx hy hτ).le
    have h1 : (w x t - w y τ) * fractionalHeatKernel n s x t (reflectAcross ν lam y) τ ≤
        (w x t - w y τ) * fractionalHeatKernel n s x t y τ :=
      mul_le_mul_of_nonneg_left hK_lt hdiff_nonneg
    linarith
  calc 2 * fractionalHeatConst n s * w x t *
        ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
          fractionalHeatKernel n s x t (reflectAcross ν lam y) τ
      = fractionalHeatConst n s *
          ((2 * w x t) * ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
            fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) := by ring
    _ ≤ fractionalHeatConst n s *
          ∫ τ in Set.Iio t, ∫ y : EuclideanSpace ℝ (Fin n),
            (w x t - w y τ) * fractionalHeatKernel n s x t y τ :=
        mul_le_mul_of_nonneg_left hstep hC_pos.le

/-- Strong zero-propagation identity (`\eqref{NRP9}` / `\eqref{w=0}` / `\eqref{MR12}`):
if $w$ is antisymmetric across $T_{\nu,\lambda}$, $x^0 \in \Sigma_{\nu,\lambda}$,
$w(x^0, t_0) = 0$, $w \ge 0$ on $\Sigma_{\nu,\lambda} \times (-\infty, t_0)$, and
$(\partial_t - \Delta)^s w(x^0, t_0) = 0$, then for every $\tau < t_0$ (outside a null set),
$w(y, \tau) = 0$ for almost every $y \in \Sigma_{\nu,\lambda}$. -/
theorem fractionalHeatOp_strict_zero_of_antisymm {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_anti : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
      w (reflectAcross ν lam y) τ = -w y τ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ leftHalfSpace ν lam) (t₀ : ℝ)
    (hw_zero_pt : w x₀ t₀ = 0)
    (hw_nonneg : ∀ y ∈ leftHalfSpace ν lam, ∀ τ ∈ Set.Iio t₀, 0 ≤ w y τ)
    (hop_zero : fractionalHeatOp n s w x₀ t₀ = 0)
    (hint_y : ∀ τ ∈ Set.Iio t₀, Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (w x₀ t₀ - w y τ) * fractionalHeatKernel n s x₀ t₀ y τ))
    (hint_t : IntegrableOn
      (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (w x₀ t₀ - w y τ) * fractionalHeatKernel n s x₀ t₀ y τ) (Set.Iio t₀)) :
    ∀ᵐ τ ∂(volume.restrict (Set.Iio t₀)), ∀ᵐ y ∂(volume.restrict (leftHalfSpace ν lam)),
      w y τ = 0 := by
  have hH_open : IsOpen (leftHalfSpace ν lam) :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hH_meas : MeasurableSet (leftHalfSpace ν lam) := hH_open.measurableSet
  have hC_pos := fractionalHeatConst_pos n hs0 hs1
  have hfold : ∀ τ ∈ Set.Iio t₀,
      -(∫ y : EuclideanSpace ℝ (Fin n),
        (w x₀ t₀ - w y τ) * fractionalHeatKernel n s x₀ t₀ y τ) =
      ∫ y in leftHalfSpace ν lam,
        w y τ * (fractionalHeatKernel n s x₀ t₀ y τ -
          fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ) := by
    intro τ hτ
    rw [spatialIntegral_halfSpace_antisymm s hν lam hw_anti x₀ t₀ τ (hint_y τ hτ), ← integral_neg]
    refine setIntegral_congr_fun hH_meas fun y _ ↦ ?_
    rw [hw_zero_pt]
    ring
  have hint_pos_t : IntegrableOn
      (fun τ : ℝ ↦ ∫ y in leftHalfSpace ν lam,
        w y τ * (fractionalHeatKernel n s x₀ t₀ y τ -
          fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ)) (Set.Iio t₀) :=
    hint_t.neg.congr_fun hfold measurableSet_Iio
  have hnonneg_t : ∀ τ ∈ Set.Iio t₀,
      0 ≤ ∫ y in leftHalfSpace ν lam,
        w y τ * (fractionalHeatKernel n s x₀ t₀ y τ -
          fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ) := by
    intro τ hτ
    refine setIntegral_nonneg hH_meas fun y hy ↦ ?_
    exact mul_nonneg (hw_nonneg y hy τ hτ)
      (sub_nonneg.mpr (fractionalHeatKernel_reflectAcross_lt s hν hx₀ hy hτ).le)
  have hint_zero_t : (∫ τ in Set.Iio t₀,
      ∫ y in leftHalfSpace ν lam,
        w y τ * (fractionalHeatKernel n s x₀ t₀ y τ -
          fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ)) = 0 := by
    rw [← setIntegral_congr_fun measurableSet_Iio hfold, integral_neg]
    rw [fractionalHeatOp_def] at hop_zero
    have h1 : (∫ τ in Set.Iio t₀, ∫ y : EuclideanSpace ℝ (Fin n),
        (w x₀ t₀ - w y τ) * fractionalHeatKernel n s x₀ t₀ y τ) = 0 :=
      (mul_eq_zero.mp hop_zero).resolve_left hC_pos.ne'
    simp [h1]
  have hae_t := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun τ ↦ by
      by_cases hτ : τ ∈ Set.Iio t₀
      · simp [Set.indicator_of_mem hτ, hnonneg_t τ hτ]
      · simp [Set.indicator_of_notMem hτ])
    (hint_pos_t.integrable_indicator measurableSet_Iio)).mp (by
      rw [integral_indicator measurableSet_Iio]; exact hint_zero_t)
  rw [ae_restrict_iff' measurableSet_Iio]
  filter_upwards [hae_t] with τ hτ_zero hτ
  simp only [Pi.zero_apply, Set.indicator_of_mem hτ] at hτ_zero
  have hint_pos_y : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        w y τ * (fractionalHeatKernel n s x₀ t₀ y τ -
          fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ)) (leftHalfSpace ν lam) := by
    have heq_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
        w y τ * (fractionalHeatKernel n s x₀ t₀ y τ -
          fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ)) =
        fun y ↦ -((w x₀ t₀ - w y τ) * fractionalHeatKernel n s x₀ t₀ y τ +
          (w x₀ t₀ + w y τ) * fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ) := by
      ext y; rw [hw_zero_pt]; ring
    rw [heq_y]
    refine ((hint_y τ hτ).integrableOn.add ?_).neg
    have hcomp_int : Integrable
        ((fun z : EuclideanSpace ℝ (Fin n) ↦
          (w x₀ t₀ - w z τ) * fractionalHeatKernel n s x₀ t₀ z τ) ∘ reflectAcross ν lam) :=
      ((measurePreserving_reflectAcross hν lam).integrable_comp_emb
        (measurableEmbedding_reflectAcross hν lam)).mpr (hint_y τ hτ)
    refine hcomp_int.integrableOn.congr_fun (fun y _ ↦ ?_) hH_meas
    simp only [Function.comp_apply, hw_anti]; ring
  have hae_y := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ leftHalfSpace ν lam
      · simp only [Pi.zero_apply, Set.indicator_of_mem hy]
        exact mul_nonneg (hw_nonneg y hy τ hτ)
          (sub_nonneg.mpr (fractionalHeatKernel_reflectAcross_lt s hν hx₀ hy hτ).le)
      · simp [Set.indicator_of_notMem hy])
    (hint_pos_y.integrable_indicator hH_meas)).mp (by
      rw [integral_indicator hH_meas]; exact hτ_zero)
  rw [ae_restrict_iff' hH_meas]
  filter_upwards [hae_y] with y hy_zero hy
  simp only [Pi.zero_apply, Set.indicator_of_mem hy] at hy_zero
  have hker_pos : 0 < fractionalHeatKernel n s x₀ t₀ y τ -
      fractionalHeatKernel n s x₀ t₀ (reflectAcross ν lam y) τ :=
    sub_pos.mpr (fractionalHeatKernel_reflectAcross_lt s hν hx₀ hy hτ)
  exact (mul_eq_zero.mp hy_zero).resolve_right hker_pos.ne'

/-! ### Temporal Gamma Identity and Half-Space Slab Lower Bound -/

/-- Exact temporal Gamma identity (`\eqref{NRP7}`–`\eqref{NRP7-1}` / `\eqref{MPUB7}`):
for $x \ne z$, $n \in \mathbb{N}$, and $0 < s < 1$,
$$C_{n,s} \int_{-\infty}^t K_{n,s}(x,t;z,\tau)\,d\tau =
\frac{4^s \Gamma(n/2+s)}{\pi^{n/2}|\Gamma(-s)|} \|x - z\|^{-(n+2s)}.$$ -/
theorem integral_Iio_fractionalHeatKernel (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {x z : EuclideanSpace ℝ (Fin n)} (hxz : x ≠ z) (t : ℝ) :
    fractionalHeatConst n s *
      ∫ τ in Set.Iio t, fractionalHeatKernel n s x t z τ =
    (4 ^ s * Real.Gamma ((n : ℝ) / 2 + s)) /
      (Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-s)|) *
      ‖x - z‖ ^ (-((n : ℝ) + 2 * s)) := by
  have hdist_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  set c : ℝ := ‖x - z‖ ^ 2 / 4
  have hc_pos : 0 < c := by positivity
  set φ : ℝ → ℝ := fun τ ↦ c / (t - τ)
  have hφ_img : φ '' Set.Iio t = Set.Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Iio, mem_Ioi, φ]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact div_pos hc_pos (sub_pos.mpr hτ)
    · intro hu
      refine ⟨t - c / u, by linarith [div_pos hc_pos hu], ?_⟩
      have hsub : t - (t - c / u) = c / u := by ring
      rw [hsub, div_div_eq_mul_div, mul_div_cancel_left₀ u hc_pos.ne']
  have hφ_inj : InjOn φ (Set.Iio t) := by
    intro τ₁ hτ₁ τ₂ hτ₂ heq
    have h1 : 0 < t - τ₁ := sub_pos.mpr hτ₁
    have h2 : 0 < t - τ₂ := sub_pos.mpr hτ₂
    simp only [φ] at heq
    have hmul : c * (t - τ₂) = c * (t - τ₁) := (div_eq_div_iff h1.ne' h2.ne').mp heq
    have : t - τ₂ = t - τ₁ := mul_left_cancel₀ hc_pos.ne' hmul
    linarith
  have hφ_deriv : ∀ τ ∈ Set.Iio t, HasDerivWithinAt φ (c / (t - τ) ^ 2) (Set.Iio t) τ := by
    intro τ hτ
    have hdt : t - τ ≠ 0 := (sub_pos.mpr hτ).ne'
    have hd : HasDerivAt φ (c / (t - τ) ^ 2) τ := by
      have h1 : HasDerivAt (fun r : ℝ ↦ t - r) (-1) τ := (hasDerivAt_id τ).const_sub t
      have h2 := (h1.inv hdt).const_mul c
      convert h2 using 1
      · ext r; exact div_eq_mul_inv c (t - r)
      · ring
    exact hd.hasDerivWithinAt
  have hgamma_pos : 0 < (n : ℝ) / 2 + s := by positivity
  have hgamma_int : (∫ u in Set.Ioi (0 : ℝ),
      Real.exp (-u) * u ^ ((n : ℝ) / 2 + s - 1)) =
      Real.Gamma ((n : ℝ) / 2 + s) :=
    (Real.Gamma_eq_integral hgamma_pos).symm
  rw [← hφ_img,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Iio hφ_deriv hφ_inj] at hgamma_int
  have hrew : (∫ τ in Set.Iio t,
      |c / (t - τ) ^ 2| • (Real.exp (-φ τ) * (φ τ) ^ ((n : ℝ) / 2 + s - 1))) =
      c ^ ((n : ℝ) / 2 + s) * ∫ τ in Set.Iio t, fractionalHeatKernel n s x t z τ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iio fun τ hτ ↦ ?_
    have hdt : 0 < t - τ := sub_pos.mpr hτ
    rw [smul_eq_mul, abs_of_pos (div_pos hc_pos (sq_pos_of_pos hdt))]
    have hexp : -(φ τ) = -‖x - z‖ ^ 2 / (4 * (t - τ)) := by
      simp only [φ, c]; field_simp [hdt.ne']
    rw [hexp]
    simp only [φ, fractionalHeatKernel_def]
    rw [Real.div_rpow hc_pos.le hdt.le]
    have hpow_num : c ^ ((n : ℝ) / 2 + s) = c * c ^ ((n : ℝ) / 2 + s - 1) := by
      have hexp1 : (n : ℝ) / 2 + s = 1 + ((n : ℝ) / 2 + s - 1) := by ring
      conv_lhs => rw [hexp1, Real.rpow_add hc_pos, Real.rpow_one]
    have hpow_den : (t - τ) ^ ((n : ℝ) / 2 + 1 + s) =
        (t - τ) ^ 2 * (t - τ) ^ ((n : ℝ) / 2 + s - 1) := by
      rw [← Real.rpow_natCast (t - τ) 2, ← Real.rpow_add hdt]
      congr 1; simp; ring
    rw [hpow_num, hpow_den]
    have hne1 : (t - τ) ^ 2 ≠ 0 := (sq_pos_of_pos hdt).ne'
    have hne2 : (t - τ) ^ ((n : ℝ) / 2 + s - 1) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
    field_simp
  rw [hrew] at hgamma_int
  have hc_pow : c ^ ((n : ℝ) / 2 + s) =
      ‖x - z‖ ^ ((n : ℝ) + 2 * s) / (4 ^ ((n : ℝ) / 2) * 4 ^ s) := by
    have h4 : (4 : ℝ) ^ ((n : ℝ) / 2 + s) = 4 ^ ((n : ℝ) / 2) * 4 ^ s :=
      Real.rpow_add (by positivity) _ _
    have hexp2 : (2 : ℝ) * ((n : ℝ) / 2 + s) = (n : ℝ) + 2 * s := by ring
    simp only [c]
    rw [Real.div_rpow (sq_nonneg _) (by positivity),
      ← Real.rpow_natCast ‖x - z‖ 2, ← Real.rpow_mul hdist_pos.le,
      Nat.cast_ofNat, hexp2, h4]
  have hint_val : (∫ τ in Set.Iio t, fractionalHeatKernel n s x t z τ) =
      Real.Gamma ((n : ℝ) / 2 + s) * (4 ^ ((n : ℝ) / 2) * 4 ^ s) *
        ‖x - z‖ ^ (-((n : ℝ) + 2 * s)) := by
    have h1 : (∫ τ in Set.Iio t, fractionalHeatKernel n s x t z τ) =
        Real.Gamma ((n : ℝ) / 2 + s) / c ^ ((n : ℝ) / 2 + s) := by
      rw [← hgamma_int, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hc_pos _).ne']
    rw [h1, hc_pow, Real.rpow_neg hdist_pos.le]
    have hne4 : (4 : ℝ) ^ ((n : ℝ) / 2) * 4 ^ s ≠ 0 := by positivity
    have hned : ‖x - z‖ ^ ((n : ℝ) + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hdist_pos _).ne'
    field_simp
  rw [hint_val, fractionalHeatConst_def, Real.mul_rpow (by positivity) Real.pi_pos.le]
  have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h4_ne : (4 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hg_ne : |Real.Gamma (-s)| ≠ 0 := (abs_gamma_neg_pos hs0 hs1).ne'
  field_simp

/-- Integrability of $y \mapsto \|x - y^{\nu,\lambda}\|^{-(n+2s)}$ on the open half-space
$\Sigma_{\nu,\lambda}$ whenever $x \in \Sigma_{\nu,\lambda}$ and $s > 0$. -/
theorem integrableOn_leftHalfSpace_rpow (n : ℕ) {s : ℝ} (hs0 : 0 < s)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ leftHalfSpace ν lam) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖x - reflectAcross ν lam y‖ ^ (-((n : ℝ) + 2 * s))) (leftHalfSpace ν lam) := by
  have hn : 0 < n := by
    by_contra h0
    simp only [not_lt, Nat.le_zero] at h0
    subst h0
    rw [Subsingleton.elim ν 0, norm_zero] at hν
    norm_num at hν
  have hH_open : IsOpen (leftHalfSpace ν lam) :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hH_meas : MeasurableSet (leftHalfSpace ν lam) := hH_open.measurableSet
  have hrefl_cont : Continuous (reflectAcross ν lam) :=
    (isometry_reflectAcross hν lam).continuous
  have hδ_pos : 0 < lam - inner ℝ x ν := sub_pos.mpr hx
  have hlower : ∀ y ∈ leftHalfSpace ν lam, lam - inner ℝ x ν ≤ ‖x - reflectAcross ν lam y‖ := by
    intro y hy
    have hdist_eq : ‖x - reflectAcross ν lam y‖ = ‖reflectAcross ν lam x - y‖ := by
      have h := (isometry_reflectAcross hν lam).dist_eq x (reflectAcross ν lam y)
      rw [dist_eq_norm, dist_eq_norm, reflectAcross_involutive hν] at h
      exact h.symm
    rw [hdist_eq]
    have hinner : lam - inner ℝ x ν ≤ inner ℝ (reflectAcross ν lam x - y) ν := by
      rw [inner_sub_left, inner_reflectAcross hν]
      have hy_lt : inner ℝ y ν < lam := hy
      linarith
    have hcs : |inner ℝ (reflectAcross ν lam x - y) ν| ≤ ‖reflectAcross ν lam x - y‖ := by
      simpa [hν] using abs_real_inner_le_norm (reflectAcross ν lam x - y) ν
    exact le_trans hinner ((le_abs_self _).trans hcs)
  set p : ℝ := 1 + 2 * s / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp_gt : 1 < p := by
    have : 0 < 2 * s / (n : ℝ) := by positivity
    linarith
  have hint_1d : Integrable (fun t : ℝ ↦ 1 / (1 + |t| ^ p)) := by
    have hmeas_1d : AEStronglyMeasurable (fun t : ℝ ↦ 1 / (1 + |t| ^ p)) volume :=
      (measurable_const.div (measurable_const.add
        (measurable_id.norm.pow_const p))).aestronglyMeasurable
    have huniv_1d : (Set.univ : Set ℝ) = Set.Iic (-1) ∪ (Set.Ioo (-1) 1 ∪ Set.Ici 1) := by
      ext t; simp only [mem_univ, mem_union, mem_Iic, mem_Ioo, mem_Ici, true_iff]
      rcases le_or_gt t (-1) with h1 | h1
      · exact Or.inl h1
      · rcases lt_or_ge t 1 with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)
    rw [← MeasureTheory.integrableOn_univ, huniv_1d]
    refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
    · have hdom_neg : IntegrableOn (fun t : ℝ ↦ (-t) ^ (-p)) (Set.Iic (-1)) := by
        have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (-1) := by
          ext t; simp only [mem_preimage, mem_Ici, mem_Iic]
          constructor <;> intro h <;> linarith
        rw [← hpre]
        exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).mpr
          ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).congr_set_ae
            Ioi_ae_eq_Ici.symm)
      refine hdom_neg.mono' hmeas_1d.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      simp only [mem_Iic] at ht
      have ht_pos : 0 < -t := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (1 + |t| ^ p)),
        abs_of_neg (by linarith : t < 0), Real.rpow_neg ht_pos.le, one_div]
      exact inv_anti₀ (rpow_pos_of_pos ht_pos p) (by linarith)
    · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
        hmeas_1d.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      have hnn : 0 ≤ |t| ^ p := rpow_nonneg (abs_nonneg t) p
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (1 + |t| ^ p))]
      exact (div_le_one (by positivity : 0 < 1 + |t| ^ p)).mpr (by linarith)
    · have hdom_pos : IntegrableOn (fun t : ℝ ↦ t ^ (-p)) (Set.Ici 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).congr_set_ae Ioi_ae_eq_Ici.symm
      refine hdom_pos.mono' hmeas_1d.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      simp only [mem_Ici] at ht
      have ht_pos : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (1 + |t| ^ p)),
        abs_of_pos ht_pos, Real.rpow_neg ht_pos.le, one_div]
      exact inv_anti₀ (rpow_pos_of_pos ht_pos p) (by linarith)
  set z : EuclideanSpace ℝ (Fin n) := reflectAcross ν lam x
  have hprod_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∏ i : Fin n, (1 / (1 + |(y - z) i| ^ p))) := by
    have hshift := (measurePreserving_sub_right volume z).integrable_comp_emb
      (Homeomorph.subRight z).measurableEmbedding
      (g := fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, (1 / (1 + |y i| ^ p)))
    have hpi := (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
      (g := fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, (1 / (1 + |y i| ^ p)))
    refine hshift.mpr (hpi.mp ?_)
    exact Integrable.fintype_prod (fun (_ : Fin n) ↦ hint_1d)
  set C_dom : ℝ := (1 + 1 / (lam - inner ℝ x ν) ^ 2) ^ ((n : ℝ) / 2 + s) * (2 : ℝ) ^ n
  refine ((hprod_int.const_mul C_dom).integrableOn).mono'
    ((continuous_const.sub hrefl_cont).norm.measurable.pow_const _).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem hH_meas] with y hy
  have hdist_eq : ‖x - reflectAcross ν lam y‖ = ‖y - z‖ := by
    have h := (isometry_reflectAcross hν lam).dist_eq x (reflectAcross ν lam y)
    rw [dist_eq_norm, dist_eq_norm, reflectAcross_involutive hν] at h
    rw [← h, norm_sub_rev]
  have hyz_pos : 0 < ‖y - z‖ := by
    rw [← hdist_eq]; exact lt_of_lt_of_le hδ_pos (hlower y hy)
  have hyz_ge : lam - inner ℝ x ν ≤ ‖y - z‖ := by
    rw [← hdist_eq]; exact hlower y hy
  have h1_add_le : 1 + ‖y - z‖ ^ 2 ≤
      (1 + 1 / (lam - inner ℝ x ν) ^ 2) * ‖y - z‖ ^ 2 := by
    have hsq : (lam - inner ℝ x ν) ^ 2 ≤ ‖y - z‖ ^ 2 := by nlinarith
    have hdiv : 1 ≤ ‖y - z‖ ^ 2 / (lam - inner ℝ x ν) ^ 2 :=
      (one_le_div (sq_pos_of_pos hδ_pos)).mpr hsq
    calc 1 + ‖y - z‖ ^ 2
        ≤ ‖y - z‖ ^ 2 / (lam - inner ℝ x ν) ^ 2 + ‖y - z‖ ^ 2 := by linarith
      _ = (1 + 1 / (lam - inner ℝ x ν) ^ 2) * ‖y - z‖ ^ 2 := by ring
  have hrpow_le1 : ‖y - z‖ ^ (-((n : ℝ) + 2 * s)) ≤
      (1 + 1 / (lam - inner ℝ x ν) ^ 2) ^ ((n : ℝ) / 2 + s) *
        (1 + ‖y - z‖ ^ 2) ^ (-((n : ℝ) / 2 + s)) := by
    have hpow1 :=
      Real.rpow_le_rpow (by positivity) h1_add_le (by positivity : 0 ≤ (n : ℝ) / 2 + s)
    have hexp_n : (2 : ℝ) * ((n : ℝ) / 2 + s) = (n : ℝ) + 2 * s := by ring
    rw [Real.mul_rpow (by positivity) (sq_nonneg _),
      ← Real.rpow_natCast ‖y - z‖ 2, ← Real.rpow_mul hyz_pos.le,
      Nat.cast_ofNat, hexp_n] at hpow1
    have hpos_den : 0 < (1 + ‖y - z‖ ^ 2) ^ ((n : ℝ) / 2 + s) := by positivity
    rw [Real.rpow_neg hyz_pos.le, Real.rpow_neg (by positivity)]
    rw [inv_eq_one_div, inv_eq_one_div, div_le_iff₀ (rpow_pos_of_pos hyz_pos _),
      mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hpos_den, one_mul]
    simpa only [Real.rpow_two] using hpow1
  have hcoord_le : ∀ i : Fin n,
      1 + |(y - z) i| ^ p ≤ 2 * (1 + ‖y - z‖ ^ 2) ^ (p / 2) := by
    intro i
    have hi : |(y - z) i| ≤ ‖y - z‖ := PiLp.norm_apply_le (y - z) i
    have h1 : |(y - z) i| ^ p ≤ ‖y - z‖ ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hi (by positivity)
    have h2 : ‖y - z‖ ^ p ≤ (1 + ‖y - z‖ ^ 2) ^ (p / 2) := by
      have hsq_eq : ‖y - z‖ ^ p = (‖y - z‖ ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast ‖y - z‖ 2, ← Real.rpow_mul hyz_pos.le]
        congr 1; simp; ring
      rw [hsq_eq]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
    have h3 : (1 : ℝ) ≤ (1 + ‖y - z‖ ^ 2) ^ (p / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖y - z‖]) (by positivity)
    linarith
  have hprod_le : (∏ i : Fin n, (1 + |(y - z) i| ^ p)) ≤
      (2 : ℝ) ^ n * (1 + ‖y - z‖ ^ 2) ^ ((n : ℝ) / 2 + s) := by
    have hfin : ∀ s : Finset (Fin n),
        (∏ i ∈ s, (1 + |(y - z) i| ^ p)) ≤ ∏ _ ∈ s, (2 * (1 + ‖y - z‖ ^ 2) ^ (p / 2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hcoord_le a) ih
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    calc (∏ i : Fin n, (1 + |(y - z) i| ^ p))
        ≤ ∏ _ : Fin n, (2 * (1 + ‖y - z‖ ^ 2) ^ (p / 2)) := hfin Finset.univ
      _ = (2 : ℝ) ^ n * ((1 + ‖y - z‖ ^ 2) ^ (p / 2)) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      _ = (2 : ℝ) ^ n * (1 + ‖y - z‖ ^ 2) ^ ((n : ℝ) / 2 + s) := by
          congr 1
          rw [← Real.rpow_natCast ((1 + ‖y - z‖ ^ 2) ^ (p / 2)) n,
            ← Real.rpow_mul (by positivity)]
          congr 1
          simp only [p]
          field_simp
  have hprod_inv : (1 + ‖y - z‖ ^ 2) ^ (-((n : ℝ) / 2 + s)) ≤
      (2 : ℝ) ^ n * ∏ i : Fin n, (1 / (1 + |(y - z) i| ^ p)) := by
    rw [Real.rpow_neg (by positivity), inv_eq_one_div,
      div_le_iff₀ (by positivity : 0 < (1 + ‖y - z‖ ^ 2) ^ ((n : ℝ) / 2 + s))]
    have hprod_pos : 0 < ∏ i : Fin n, (1 + |(y - z) i| ^ p) :=
      Finset.prod_pos fun _ _ ↦ by positivity
    have hprod_inv_eq : (∏ i : Fin n, (1 / (1 + |(y - z) i| ^ p))) =
        (∏ i : Fin n, (1 + |(y - z) i| ^ p))⁻¹ := by
      simp_rw [one_div]; rw [Finset.prod_inv_distrib]
    rw [hprod_inv_eq]
    calc (1 : ℝ) = (∏ i : Fin n, (1 + |(y - z) i| ^ p)) *
          (∏ i : Fin n, (1 + |(y - z) i| ^ p))⁻¹ := (mul_inv_cancel₀ hprod_pos.ne').symm
      _ ≤ ((2 : ℝ) ^ n * (1 + ‖y - z‖ ^ 2) ^ ((n : ℝ) / 2 + s)) *
          (∏ i : Fin n, (1 + |(y - z) i| ^ p))⁻¹ :=
          mul_le_mul_of_nonneg_right hprod_le (inv_nonneg.mpr hprod_pos.le)
      _ = ((2 : ℝ) ^ n * (∏ i : Fin n, (1 + |(y - z) i| ^ p))⁻¹) *
          (1 + ‖y - z‖ ^ 2) ^ ((n : ℝ) / 2 + s) := by ring
  rw [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos (lt_of_lt_of_le hδ_pos (hlower y hy)) _),
    hdist_eq]
  calc ‖y - z‖ ^ (-((n : ℝ) + 2 * s))
      ≤ (1 + 1 / (lam - inner ℝ x ν) ^ 2) ^ ((n : ℝ) / 2 + s) *
          (1 + ‖y - z‖ ^ 2) ^ (-((n : ℝ) / 2 + s)) := hrpow_le1
    _ ≤ (1 + 1 / (lam - inner ℝ x ν) ^ 2) ^ ((n : ℝ) / 2 + s) *
          ((2 : ℝ) ^ n * ∏ i : Fin n, (1 / (1 + |(y - z) i| ^ p))) :=
          mul_le_mul_of_nonneg_left hprod_inv (by positivity)
    _ = C_dom * ∏ i : Fin n, (1 / (1 + |(y - z) i| ^ p)) := by simp only [C_dom]; ring

/-- Quantitative half-space slab lower bound (`\eqref{NRP7-1}` / `\eqref{MPUB7}` / `\eqref{MR8}`):
for any $n \in \mathbb{N}$ and $s > 0$, there exists an explicit positive constant
$c_{\mathrm{slab}} > 0$ depending only on $(n, s)$ such that for every unit vector $\nu$,
$\lambda \in \mathbb{R}$, $x \in \Sigma_{\nu,\lambda}$, and $d > 0$ with
$\lambda - \langle x, \nu \rangle \le d$,
$\int_{\Sigma_{\nu,\lambda}} \|x - y^{\nu,\lambda}\|^{-(n+2s)}\,dy \ge
c_{\mathrm{slab}} / d^{2s}$. -/
theorem integral_leftHalfSpace_rpow_ge (n : ℕ) {s : ℝ} (hs0 : 0 < s) :
    ∃ c_slab : ℝ, 0 < c_slab ∧
      ∀ {ν : EuclideanSpace ℝ (Fin n)}, ‖ν‖ = 1 → ∀ (lam : ℝ)
        {x : EuclideanSpace ℝ (Fin n)}, x ∈ leftHalfSpace ν lam →
        ∀ {d : ℝ}, 0 < d → lam - inner ℝ x ν ≤ d →
        c_slab / d ^ (2 * s) ≤
          ∫ y in leftHalfSpace ν lam, ‖x - reflectAcross ν lam y‖ ^ (-((n : ℝ) + 2 * s)) := by
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hball_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have hball_real_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos hball_pos.ne' hball_lt_top.ne
  set c_slab : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
    (1 / 6 : ℝ) ^ n * (3 : ℝ) ^ (-((n : ℝ) + 2 * s))
  refine ⟨c_slab, by positivity, fun {ν} hν lam {x} hx {d} hd0 hxd ↦ ?_⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨ν, 0, fun h ↦ by simp [h] at hν⟩⟩
  have hν_inner : inner ℝ ν ν = 1 := by
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
  let x₀ : EuclideanSpace ℝ (Fin n) := x + ((lam - d / 2) - inner ℝ x ν) • ν
  have hx₀_inner : inner ℝ x₀ ν = lam - d / 2 := by
    simp only [x₀, inner_add_left, inner_smul_left, RCLike.conj_to_real, hν_inner]
    ring
  have hx_x₀_norm : ‖x - x₀‖ ≤ d / 2 := by
    have hdiff : x - x₀ = (-((lam - d / 2) - inner ℝ x ν)) • ν := by
      simp only [x₀]; module
    rw [hdiff, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_le]
    have hx_lt : inner ℝ x ν < lam := hx
    constructor <;> linarith
  have hball_sub : Metric.ball x₀ (d / 6) ⊆ leftHalfSpace ν lam := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hinner_diff : |inner ℝ (y - x₀) ν| ≤ ‖y - x₀‖ := by
      simpa [hν] using abs_real_inner_le_norm (y - x₀) ν
    rw [inner_sub_left, hx₀_inner, abs_le] at hinner_diff
    rw [leftHalfSpace_def, mem_ofPred_eq]
    linarith
  have hpt_bound : ∀ y ∈ Metric.ball x₀ (d / 6),
      (3 * d) ^ (-((n : ℝ) + 2 * s)) ≤
        ‖x - reflectAcross ν lam y‖ ^ (-((n : ℝ) + 2 * s)) := by
    intro y hy
    have hyH : y ∈ leftHalfSpace ν lam := hball_sub hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hinner_diff : |inner ℝ (y - x₀) ν| ≤ ‖y - x₀‖ := by
      simpa [hν] using abs_real_inner_le_norm (y - x₀) ν
    rw [inner_sub_left, hx₀_inner, abs_le] at hinner_diff
    have hyd : lam - inner ℝ y ν ≤ d := by linarith
    have hy_pos : 0 < lam - inner ℝ y ν := sub_pos.mpr hyH
    have hx_pos : 0 < lam - inner ℝ x ν := sub_pos.mpr hx
    have hxy_norm : ‖x - y‖ ≤ d := by
      calc ‖x - y‖ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := norm_sub_le_norm_sub_add_norm_sub x x₀ y
        _ = ‖x - x₀‖ + ‖y - x₀‖ := by rw [norm_sub_rev x₀ y]
        _ ≤ d / 2 + d / 6 := add_le_add hx_x₀_norm hy.le
        _ ≤ d := by linarith
    have hrefl_pos : 0 < ‖x - reflectAcross ν lam y‖ :=
      lt_of_le_of_lt (norm_nonneg _) (norm_sub_lt_norm_sub_reflectAcross hν hx hyH)
    have hrefl_sq : ‖x - reflectAcross ν lam y‖ ^ 2 ≤ (3 * d) ^ 2 := by
      have hsq := norm_sub_reflectAcross_sq hν lam x y
      have h1 : ‖x - y‖ ^ 2 ≤ d ^ 2 := by nlinarith [norm_nonneg (x - y)]
      have h2 : 4 * (lam - inner ℝ x ν) * (lam - inner ℝ y ν) ≤ 4 * d * d := by nlinarith
      nlinarith [sq_nonneg d]
    have hrefl_le : ‖x - reflectAcross ν lam y‖ ≤ 3 * d := by nlinarith
    have hexp_nonpos : -((n : ℝ) + 2 * s) ≤ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact Real.rpow_le_rpow_of_nonpos hrefl_pos hrefl_le hexp_nonpos
  have hvol_ball : volume.real (Metric.ball x₀ (d / 6)) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * (d / 6) ^ n := by
    rw [Measure.real, Measure.addHaar_ball volume x₀ (by positivity : 0 ≤ d / 6),
      finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by positivity) n), mul_comm]
    rfl
  have hint_half := integrableOn_leftHalfSpace_rpow n hs0 hν lam hx
  have hint_ball : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - reflectAcross ν lam y‖ ^ (-((n : ℝ) + 2 * s)))
      (Metric.ball x₀ (d / 6)) :=
    hint_half.mono_set hball_sub
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦
      (3 * d) ^ (-((n : ℝ) + 2 * s))) (Metric.ball x₀ (d / 6)) :=
    integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)
  calc c_slab / d ^ (2 * s)
      = volume.real (Metric.ball x₀ (d / 6)) * (3 * d) ^ (-((n : ℝ) + 2 * s)) := by
        rw [hvol_ball]
        dsimp only [c_slab]
        rw [div_pow, one_pow, Real.mul_rpow (by positivity) hd0.le,
          Real.rpow_neg hd0.le, Real.rpow_add hd0, Real.rpow_natCast]
        have hd_ne : d ≠ 0 := hd0.ne'
        have hdn_ne : d ^ n ≠ 0 := pow_ne_zero n hd_ne
        have hd2s_ne : d ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
        have h6_ne : (6 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        field_simp
        rw [← mul_pow]; congr 1; ring
    _ = ∫ _ in Metric.ball x₀ (d / 6), (3 * d) ^ (-((n : ℝ) + 2 * s)) := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in Metric.ball x₀ (d / 6),
          ‖x - reflectAcross ν lam y‖ ^ (-((n : ℝ) + 2 * s)) :=
        setIntegral_mono_on hconst_int hint_ball measurableSet_ball hpt_bound
    _ ≤ ∫ y in leftHalfSpace ν lam,
          ‖x - reflectAcross ν lam y‖ ^ (-((n : ℝ) + 2 * s)) := by
        refine setIntegral_mono_set hint_half ?_ hball_sub.eventuallySubset
        filter_upwards with y
        exact rpow_nonneg (norm_nonneg _) _

end Papers.arxiv_2306_11554
