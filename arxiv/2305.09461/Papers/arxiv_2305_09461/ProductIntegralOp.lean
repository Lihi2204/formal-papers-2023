module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zunwei Fu, Zhongci Hang, "Sharp
   constants for a class of linear integral operators on higher-dimensional product spaces",
   arXiv:2305.09461, https://arxiv.org/abs/2305.09461. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09461.InterpolationAndConv
public import Papers.arxiv_2305_09461.SphericalSlice
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Sharp `L^p → L^p` norm for product-space linear integral operators

This module formalizes Definition 1, Lemma 1 (`lem:main_1`), and Theorem 1 (`thm:main_2`) of
Xiang Li, Zunwei Fu, and Zhongci Hang (*Sharp constants for a class of linear integral operators
on higher-dimensional product spaces*, `arXiv:2305.09461`).

## Main declarations

* `productIntegralOp` (`T_m`, Definition 1, eq. `(78)`): the multi-factor linear integral operator
  `(T_m f) x = ∫_{∏ᵢ ℝ^{nᵢ}} (∏ᵢ K_i(x_i, y_i)) f(y) dy` on `ProdSpace n = ∏ᵢ ℝ^{nᵢ}`.
* `eLpNorm_productIntegralOp_le`: the `L^p(∏ᵢ ℝ^{nᵢ}) → L^p(∏ᵢ ℝ^{nᵢ})` upper bound
  `‖T_m f‖_p ≤ C ‖f‖_p` for `1 < p < ∞` (eqs. `(86)` and `(main_32)`).
* `productIntegralOpENNReal` and `enorm_productIntegralOp_le`: extended-real dominating integral
  operator and pointwise domination.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2305_09461

section ProductOperatorDefinitions

/-- Multi-factor linear integral operator `T_m` on `ProdSpace n = ∏ᵢ ℝ^{nᵢ}` with factor kernels
`Kᵢ : ℝ^{nᵢ} × ℝ^{nᵢ} → ℝ` (Definition 1, eq. `(78)`):
`(T_m f) x = ∫ y : ProdSpace n, (∏ i : Fin m, K i (x i) (y i)) * f y ∂prodVolume n`. -/
def productIntegralOp {m : ℕ} {n : Fin m → ℕ}
    (K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (f : ProdSpace n → ℝ) (x : ProdSpace n) : ℝ :=
  ∫ y : ProdSpace n, (∏ i : Fin m, K i (x i) (y i)) * f y ∂prodVolume n

/-- Unfolding lemma for `productIntegralOp`. -/
theorem productIntegralOp_def {m : ℕ} {n : Fin m → ℕ}
    (K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (f : ProdSpace n → ℝ) :
    productIntegralOp K f =
      fun x : ProdSpace n =>
        ∫ y : ProdSpace n, (∏ i : Fin m, K i (x i) (y i)) * f y ∂prodVolume n :=
  rfl

/-- Pointwise evaluation of `productIntegralOp`. -/
@[simp]
theorem productIntegralOp_apply {m : ℕ} {n : Fin m → ℕ}
    (K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (f : ProdSpace n → ℝ) (x : ProdSpace n) :
    productIntegralOp K f x =
      ∫ y : ProdSpace n, (∏ i : Fin m, K i (x i) (y i)) * f y ∂prodVolume n :=
  rfl

theorem productIntegralOp_nonneg {m : ℕ} {n : Fin m → ℕ}
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_nonneg : ∀ i x y, 0 ≤ K i x y) {f : ProdSpace n → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y)
    (x : ProdSpace n) :
    0 ≤ productIntegralOp K f x := by
  refine integral_nonneg fun y => mul_nonneg ?_ (hf_nonneg y)
  exact Finset.prod_nonneg fun i _ => hK_nonneg i _ _

theorem aestronglyMeasurable_productIntegralOp {m : ℕ} {n : Fin m → ℕ}
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_cont : ∀ i, ContinuousOn (Function.uncurry (K i)) {q | q ≠ 0})
    {f : ProdSpace n → ℝ} (hf : AEStronglyMeasurable f (prodVolume n)) :
    AEStronglyMeasurable (productIntegralOp K f) (prodVolume n) := by
  have hK_meas : ∀ i, Measurable (Function.uncurry (K i)) := fun i =>
    measurable_of_continuousOn_compl_zero (hK_cont i)
  have hprod_meas : Measurable fun p : ProdSpace n × ProdSpace n =>
      ∏ i : Fin m, K i (p.1 i) (p.2 i) :=
    Finset.measurable_prod _ fun i _ =>
      (hK_meas i).comp (f := fun p : ProdSpace n × ProdSpace n => (p.1 i, p.2 i))
        ((measurable_pi_apply i).comp measurable_fst
          |>.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact (hprod_meas.aestronglyMeasurable.mul hf.comp_snd).integral_prod_right'

/-- Extended nonnegative multi-factor integral operator on `ProdSpace n`. -/
def productIntegralOpENNReal {m : ℕ} {n : Fin m → ℕ}
    (K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (g : ProdSpace n → ℝ≥0∞) (x : ProdSpace n) : ℝ≥0∞ :=
  ∫⁻ y : ProdSpace n, ENNReal.ofReal (∏ i : Fin m, K i (x i) (y i)) * g y ∂prodVolume n

theorem enorm_productIntegralOp_le {m : ℕ} {n : Fin m → ℕ}
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_nonneg : ∀ i x y, 0 ≤ K i x y) (f : ProdSpace n → ℝ) (x : ProdSpace n) :
    ‖productIntegralOp K f x‖ₑ ≤ productIntegralOpENNReal K (fun y => ‖f y‖ₑ) x := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  refine lintegral_congr fun y => ?_
  rw [eNorm_mul, Real.eNorm_eq_ofReal (Finset.prod_nonneg fun i _ => hK_nonneg i _ _)]

end ProductOperatorDefinitions

section UpperBoundProof

private lemma radial_scaling_exponent {p : ℝ} (hp1 : 1 < p) (d : ℕ) (s t : PosReal) :
    (s : ℝ) ^ d * (t : ℝ) ^ (-(d : ℝ)) =
      ((s * t⁻¹ : PosReal) : ℝ) ^ ((d : ℝ) / Real.conjExponent p) *
        ((s * t⁻¹ : PosReal) : ℝ) ^ ((d : ℝ) / p) := by
  have hp_conj : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
  have hr_pos : 0 < ((s * t⁻¹ : PosReal) : ℝ) := (s * t⁻¹).2
  have hinv_sum : 1 / Real.conjExponent p + 1 / p = 1 := by
    have hinv := hp_conj.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have hexp : (d : ℝ) / Real.conjExponent p + (d : ℝ) / p = (d : ℝ) := by
    calc (d : ℝ) / Real.conjExponent p + (d : ℝ) / p
        = (d : ℝ) * (1 / Real.conjExponent p + 1 / p) := by ring
      _ = (d : ℝ) := by rw [hinv_sum, mul_one]
  rw [← Real.rpow_add hr_pos, hexp, Real.rpow_natCast,
    ← Real.rpow_natCast (s : ℝ), Real.rpow_neg t.2.le (d : ℝ), ← Real.inv_rpow t.2.le,
    ← Real.mul_rpow s.2.le (inv_nonneg.mpr t.2.le), Real.rpow_natCast]
  rfl

private lemma radial_scaling_exponent_with_target {p : ℝ} (hp1 : 1 < p) (d : ℕ) (s t : PosReal) :
    (t : ℝ) ^ ((d : ℝ) / p) * ((s : ℝ) ^ d * (t : ℝ) ^ (-(d : ℝ))) =
      ((s * t⁻¹ : PosReal) : ℝ) ^ ((d : ℝ) / Real.conjExponent p) *
        (s : ℝ) ^ ((d : ℝ) / p) := by
  rw [radial_scaling_exponent hp1 d s t]
  have hr_eq : ((s * t⁻¹ : PosReal) : ℝ) = (s : ℝ) * (t : ℝ)⁻¹ := rfl
  have hp2 : ((s * t⁻¹ : PosReal) : ℝ) ^ ((d : ℝ) / p) =
      (s : ℝ) ^ ((d : ℝ) / p) * ((t : ℝ) ^ ((d : ℝ) / p))⁻¹ := by
    rw [hr_eq, Real.mul_rpow s.2.le (inv_nonneg.mpr t.2.le), Real.inv_rpow t.2.le]
  rw [hp2]
  have ht_ne : (t : ℝ) ^ ((d : ℝ) / p) ≠ 0 := (Real.rpow_pos_of_pos t.2 _).ne'
  calc (t : ℝ) ^ ((d : ℝ) / p) *
        (((s * t⁻¹ : PosReal) : ℝ) ^ ((d : ℝ) / Real.conjExponent p) *
          ((s : ℝ) ^ ((d : ℝ) / p) * ((t : ℝ) ^ ((d : ℝ) / p))⁻¹))
      = ((s * t⁻¹ : PosReal) : ℝ) ^ ((d : ℝ) / Real.conjExponent p) *
          (s : ℝ) ^ ((d : ℝ) / p) *
          ((t : ℝ) ^ ((d : ℝ) / p) * ((t : ℝ) ^ ((d : ℝ) / p))⁻¹) := by ring
    _ = ((s * t⁻¹ : PosReal) : ℝ) ^ ((d : ℝ) / Real.conjExponent p) *
          (s : ℝ) ^ ((d : ℝ) / p) := by
        rw [mul_inv_cancel₀ ht_ne, mul_one]

private lemma productIntegralOpENNReal_radialSphereScale {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) {p : ℝ} (hp1 : 1 < p)
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_cont : ∀ i, ContinuousOn (Function.uncurry (K i)) {q | q ≠ 0})
    (hK_homog : ∀ (i : Fin m) {δ : ℝ}, 0 < δ → ∀ x y,
      K i (δ • x) (δ • y) = δ ^ (-(n i : ℝ)) * K i x y)
    {g : ProdSpace n → ℝ≥0∞} (hg : Measurable g)
    (t : Fin m → PosReal) (u : ProdSphere n) :
    (∏ i : Fin m, ENNReal.ofReal ((t i : ℝ) ^ ((n i : ℝ) / p))) *
      productIntegralOpENNReal K g (radialSphereScale t u) =
    ∫⁻ s : Fin m → PosReal,
      sphericalSliceENNReal p K (s * t⁻¹)
        (fun v => (∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ ((n i : ℝ) / p))) *
          g (radialSphereScale s v)) u
      ∂multHaarPi m := by
  have hK_meas : ∀ i, Measurable (Function.uncurry (K i)) := fun i =>
    measurable_of_continuousOn_compl_zero (hK_cont i)
  have hm_integrand : Measurable fun y : ProdSpace n =>
      ENNReal.ofReal (∏ i : Fin m, K i ((radialSphereScale t u) i) (y i)) * g y := by
    refine (Finset.measurable_prod _ fun i _ => ?_).ennreal_ofReal.mul hg
    exact (hK_meas i).comp (f := fun y : ProdSpace n => ((radialSphereScale t u) i, y i))
      (measurable_const.prodMk (measurable_pi_apply i))
  rw [productIntegralOpENNReal, lintegral_prodVolume_eq_multHaarPi_prodSphere hn hm_integrand,
    ← lintegral_const_mul _ (by
      have hm_s : Measurable fun s : Fin m → PosReal =>
          ENNReal.ofReal (∏ i : Fin m, (s i : ℝ) ^ n i) *
            ∫⁻ v : ProdSphere n,
              ENNReal.ofReal (∏ i : Fin m, K i ((radialSphereScale t u) i)
                ((radialSphereScale s v) i)) * g (radialSphereScale s v)
              ∂prodSphereMeasure n := by
        refine ((Finset.measurable_prod _ fun i _ =>
          (measurable_subtype_coe.comp (measurable_pi_apply i)).pow_const _).ennreal_ofReal).mul ?_
        refine Measurable.lintegral_prod_right'
          (f := fun q : (Fin m → PosReal) × ProdSphere n =>
            ENNReal.ofReal (∏ i : Fin m, K i ((radialSphereScale t u) i)
              ((radialSphereScale q.1 q.2) i)) * g (radialSphereScale q.1 q.2)) ?_
        have h1 : Measurable fun q : (Fin m → PosReal) × ProdSphere n =>
            ENNReal.ofReal (∏ i : Fin m, K i ((radialSphereScale t u) i)
              ((radialSphereScale q.1 q.2) i)) := by
          refine (Finset.measurable_prod _ fun i _ => ?_).ennreal_ofReal
          exact (hK_meas i).comp
            (f := fun q : (Fin m → PosReal) × ProdSphere n =>
              ((radialSphereScale t u) i, (radialSphereScale q.1 q.2) i))
            (measurable_const.prodMk ((measurable_pi_apply i).comp
              ((measurable_radialSphereScale n).comp
                (measurable_fst.prodMk measurable_snd))))
        exact h1.mul (hg.comp ((measurable_radialSphereScale n).comp
          (measurable_fst.prodMk measurable_snd)))
      exact hm_s)]
  refine lintegral_congr fun s => ?_
  have hm_v : Measurable fun v : ProdSphere n =>
      ENNReal.ofReal (∏ i : Fin m, K i ((radialSphereScale t u) i) ((radialSphereScale s v) i)) *
        g (radialSphereScale s v) := by
    have h1 : Measurable fun v : ProdSphere n =>
        ENNReal.ofReal (∏ i : Fin m, K i ((radialSphereScale t u) i)
          ((radialSphereScale s v) i)) := by
      refine (Finset.measurable_prod _ fun i _ => ?_).ennreal_ofReal
      exact (hK_meas i).comp
        (f := fun v : ProdSphere n => ((radialSphereScale t u) i, (radialSphereScale s v) i))
        (measurable_const.prodMk ((measurable_pi_apply i).comp
          ((measurable_radialSphereScale n).comp (measurable_const.prodMk measurable_id))))
    exact h1.mul (hg.comp ((measurable_radialSphereScale n).comp
      (measurable_const.prodMk measurable_id)))
  rw [← mul_assoc, ← lintegral_const_mul _ hm_v, sphericalSliceENNReal_apply]
  refine lintegral_congr fun v => ?_
  have hhom_prod : (∏ i : Fin m, K i ((radialSphereScale t u) i) ((radialSphereScale s v) i)) =
      (∏ i : Fin m, (t i : ℝ) ^ (-(n i : ℝ))) *
        (∏ i : Fin m, K i (u i).1 (((s * t⁻¹) i : ℝ) • (v i).1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsmul : (s i : ℝ) • (v i).1 = (t i : ℝ) • (((s * t⁻¹) i : ℝ) • (v i).1) := by
      rw [smul_smul]
      congr 1
      change (s i : ℝ) = (t i : ℝ) * ((s i : ℝ) * (t i : ℝ)⁻¹)
      have ht_ne : (t i : ℝ) ≠ 0 := (t i).2.ne'
      field_simp [ht_ne]
    simp only [radialSphereScale_apply]
    rw [hsmul, hK_homog i (t i).2]
  rw [hhom_prod, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (t i).2.le _),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (t i).2.le _),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => pow_nonneg (s i).2.le _)]
  have hcoeff :
      (∏ i : Fin m, ENNReal.ofReal ((t i : ℝ) ^ ((n i : ℝ) / p))) *
          (∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ n i)) *
          (∏ i : Fin m, ENNReal.ofReal ((t i : ℝ) ^ (-(n i : ℝ)))) =
        (∏ i : Fin m, ENNReal.ofReal (((s * t⁻¹) i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p))) *
          (∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ ((n i : ℝ) / p))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (t i).2.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (t i).2.le _) (pow_nonneg (s i).2.le _)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ((s * t⁻¹) i).2.le _), mul_assoc,
      radial_scaling_exponent_with_target hp1 (n i) (s i) (t i)]
    rfl
  have hrhs_prod :
      ENNReal.ofReal (∏ i : Fin m,
        ((s * t⁻¹) i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) *
          K i (u i).1 (((s * t⁻¹) i : ℝ) • (v i).1)) =
      (∏ i : Fin m, ENNReal.ofReal (((s * t⁻¹) i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p))) *
        ENNReal.ofReal (∏ i : Fin m, K i (u i).1 (((s * t⁻¹) i : ℝ) • (v i).1)) := by
    rw [Finset.prod_mul_distrib,
      ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ =>
        Real.rpow_nonneg ((s * t⁻¹) i).2.le _),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg ((s * t⁻¹) i).2.le _)]
  rw [hrhs_prod]
  calc (∏ i : Fin m, ENNReal.ofReal ((t i : ℝ) ^ ((n i : ℝ) / p))) *
          (∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ n i)) *
          ((∏ i : Fin m, ENNReal.ofReal ((t i : ℝ) ^ (-(n i : ℝ)))) *
            ENNReal.ofReal (∏ i : Fin m, K i (u i).1 (((s * t⁻¹) i : ℝ) • (v i).1)) *
            g (radialSphereScale s v))
      = ((∏ i : Fin m, ENNReal.ofReal ((t i : ℝ) ^ ((n i : ℝ) / p))) *
          (∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ n i)) *
          (∏ i : Fin m, ENNReal.ofReal ((t i : ℝ) ^ (-(n i : ℝ))))) *
          ENNReal.ofReal (∏ i : Fin m, K i (u i).1 (((s * t⁻¹) i : ℝ) • (v i).1)) *
          g (radialSphereScale s v) := by ring
    _ = ((∏ i : Fin m, ENNReal.ofReal (((s * t⁻¹) i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p))) *
          (∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ ((n i : ℝ) / p)))) *
          ENNReal.ofReal (∏ i : Fin m, K i (u i).1 (((s * t⁻¹) i : ℝ) • (v i).1)) *
          g (radialSphereScale s v) := by rw [hcoeff]
    _ = ((∏ i : Fin m, ENNReal.ofReal (((s * t⁻¹) i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p))) *
          ENNReal.ofReal (∏ i : Fin m, K i (u i).1 (((s * t⁻¹) i : ℝ) • (v i).1))) *
          ((∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ ((n i : ℝ) / p))) *
            g (radialSphereScale s v)) := by ring

/-- **Upper bound in Theorem 1 (`thm:main_2`, eqs. `(86)` and `(main_32)`)**: for `1 < p < ∞` and
nonnegative kernels `K_i` continuous away from `(0, 0)`, homogeneous of degree `-n_i`, and
satisfying `SphericalSliceSymmetric`, the product integral operator `T_m = productIntegralOp K`
satisfies `‖T_m f‖_{L^p(∏ᵢ ℝ^{nᵢ})} ≤ C ‖f‖_{L^p(∏ᵢ ℝ^{nᵢ})}` where
`C = productSteinWeissConst hn p K`. -/
theorem eLpNorm_productIntegralOp_le {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) {p : ℝ} (hp1 : 1 < p)
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_nonneg : ∀ i x y, 0 ≤ K i x y)
    (hK_cont : ∀ i, ContinuousOn (Function.uncurry (K i)) {q | q ≠ 0})
    (hK_homog : ∀ (i : Fin m) {δ : ℝ}, 0 < δ → ∀ x y,
      K i (δ • x) (δ • y) = δ ^ (-(n i : ℝ)) * K i x y)
    (hK_symm : ∀ i, SphericalSliceSymmetric (hn i) (K i))
    (hC_int : Integrable (fun y : ProdSpace n =>
      (∏ i : Fin m, K i (unitBasisZero (hn i)).1 (y i)) *
        (∏ i : Fin m, ‖y i‖ ^ (-(n i : ℝ) / p))) (prodVolume n))
    {f : ProdSpace n → ℝ} (hf : AEStronglyMeasurable f (prodVolume n)) :
    eLpNorm (productIntegralOp K f) (ENNReal.ofReal p) (prodVolume n) ≤
      ENNReal.ofReal (productSteinWeissConst hn p K) *
        eLpNorm f (ENNReal.ofReal p) (prodVolume n) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_enn1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hK_meas : ∀ i, Measurable (Function.uncurry (K i)) := fun i =>
    measurable_of_continuousOn_compl_zero (hK_cont i)
  let G : ProdSpace n → ℝ≥0∞ := Classical.choose hf.eNorm
  have hG_meas : Measurable G := (Classical.choose_spec hf.eNorm).1
  have hG_ae : (fun y => ‖f y‖ₑ) =ᵐ[prodVolume n] G := (Classical.choose_spec hf.eNorm).2
  have hTf_meas : AEStronglyMeasurable (productIntegralOp K f) (prodVolume n) :=
    aestronglyMeasurable_productIntegralOp hK_cont hf
  have hG_norm : (∫⁻ y : ProdSpace n, G y ^ p ∂prodVolume n) ^ (1 / p) =
      eLpNorm f (ENNReal.ofReal p) (prodVolume n) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hf, ENNReal.toReal_ofReal hp0.le]
    congr 1
    refine lintegral_congr_ae (hG_ae.mono fun y hy => ?_)
    change G y ^ p = ‖f y‖ₑ ^ p
    rw [← hy]
  have hTf_le_G : eLpNorm (productIntegralOp K f) (ENNReal.ofReal p) (prodVolume n) ≤
      (∫⁻ x : ProdSpace n, productIntegralOpENNReal K G x ^ p ∂prodVolume n) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hTf_meas,
      ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
    refine ENNReal.rpow_le_rpow ((enorm_productIntegralOp_le hK_nonneg f x).trans_eq ?_) hp0.le
    refine lintegral_congr_ae (hG_ae.mono fun y hy => ?_)
    exact congrArg (ENNReal.ofReal (∏ i, K i (x i) (y i)) * ·) hy
  have hm_TG : Measurable (productIntegralOpENNReal K G) := by
    refine Measurable.lintegral_prod_right'
      (f := fun q : ProdSpace n × ProdSpace n =>
        ENNReal.ofReal (∏ i : Fin m, K i (q.1 i) (q.2 i)) * G q.2) ?_
    have h1 : Measurable fun q : ProdSpace n × ProdSpace n =>
        ENNReal.ofReal (∏ i : Fin m, K i (q.1 i) (q.2 i)) := by
      refine (Finset.measurable_prod _ fun i _ => ?_).ennreal_ofReal
      exact (hK_meas i).comp (f := fun q : ProdSpace n × ProdSpace n => (q.1 i, q.2 i))
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    exact h1.mul (hG_meas.comp measurable_snd)
  let h_enn : (Fin m → PosReal) → ℝ≥0∞ := fun s =>
    (∫⁻ v : ProdSphere n,
      ((∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ ((n i : ℝ) / p))) *
        G (radialSphereScale s v)) ^ p ∂prodSphereMeasure n) ^ (1 / p)
  have hm_h_enn : Measurable h_enn := by
    refine (Measurable.lintegral_prod_right'
      (f := fun q : (Fin m → PosReal) × ProdSphere n =>
        ((∏ i : Fin m, ENNReal.ofReal ((q.1 i : ℝ) ^ ((n i : ℝ) / p))) *
          G (radialSphereScale q.1 q.2)) ^ p) ?_).pow_const _
    have h1 : Measurable fun q : (Fin m → PosReal) × ProdSphere n =>
        ∏ i : Fin m, ENNReal.ofReal ((q.1 i : ℝ) ^ ((n i : ℝ) / p)) :=
      Finset.measurable_prod _ fun i _ =>
        ((measurable_subtype_coe.comp ((measurable_pi_apply i).comp
          measurable_fst)).pow_const _).ennreal_ofReal
    have h2 : Measurable fun q : (Fin m → PosReal) × ProdSphere n =>
        G (radialSphereScale q.1 q.2) :=
      hG_meas.comp ((measurable_radialSphereScale n).comp (measurable_fst.prodMk measurable_snd))
    exact (h1.mul h2).pow_const p
  have hG_polar : (∫⁻ y : ProdSpace n, G y ^ p ∂prodVolume n) ^ (1 / p) =
      (∫⁻ s : Fin m → PosReal, h_enn s ^ p ∂multHaarPi m) ^ (1 / p) := by
    rw [lintegral_prodVolume_eq_multHaarPi_prodSphere hn (hG_meas.pow_const p)]
    congr 1
    refine lintegral_congr fun s => ?_
    dsimp only [h_enn]
    have hpow_s : ENNReal.ofReal (∏ i : Fin m, (s i : ℝ) ^ n i) =
        (∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ ((n i : ℝ) / p))) ^ p := by
      have hreal : (∏ i : Fin m, (s i : ℝ) ^ n i) =
          (∏ i : Fin m, (s i : ℝ) ^ ((n i : ℝ) / p)) ^ p := by
        have hprod_rpow : ∀ (I : Finset (Fin m)) (g : Fin m → ℝ), (∀ i ∈ I, 0 ≤ g i) →
            (∏ i ∈ I, g i) ^ p = ∏ i ∈ I, g i ^ p := by
          intro I g hg
          induction I using Finset.induction_on with
          | empty => simp [Real.one_rpow]
          | insert a I ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha,
              Real.mul_rpow (hg a (Finset.mem_insert_self a I))
                (Finset.prod_nonneg fun i hi => hg i (Finset.mem_insert_of_mem hi)),
              ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]
        rw [hprod_rpow _ _ (fun i _ => Real.rpow_nonneg (s i).2.le _)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (s i).2.le, div_mul_cancel₀ _ hp0.ne']
      rw [hreal, ← ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun i _ =>
        Real.rpow_nonneg (s i).2.le _) hp0.le,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (s i).2.le _)]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, hpow_s,
      ← lintegral_const_mul _ (f := fun v : ProdSphere n => G (radialSphereScale s v) ^ p)
        ((hG_meas.comp ((measurable_radialSphereScale n).comp
          (measurable_const.prodMk measurable_id))).pow_const p)]
    refine lintegral_congr fun v => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  have h_outer_step : ∀ t : Fin m → PosReal,
      ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) *
          ∫⁻ u : ProdSphere n, productIntegralOpENNReal K G (radialSphereScale t u) ^ p
            ∂prodSphereMeasure n ≤
        (∫⁻ s : Fin m → PosReal,
          ENNReal.ofReal (reducedRadialKernel hn p K (s * t⁻¹)) * h_enn s ∂multHaarPi m) ^ p := by
    intro t
    have hpow_t : ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) =
        (∏ i : Fin m, ENNReal.ofReal ((t i : ℝ) ^ ((n i : ℝ) / p))) ^ p := by
      have hreal : (∏ i : Fin m, (t i : ℝ) ^ n i) =
          (∏ i : Fin m, (t i : ℝ) ^ ((n i : ℝ) / p)) ^ p := by
        have hprod_rpow : ∀ (I : Finset (Fin m)) (g : Fin m → ℝ), (∀ i ∈ I, 0 ≤ g i) →
            (∏ i ∈ I, g i) ^ p = ∏ i ∈ I, g i ^ p := by
          intro I g hg
          induction I using Finset.induction_on with
          | empty => simp [Real.one_rpow]
          | insert a I ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha,
              Real.mul_rpow (hg a (Finset.mem_insert_self a I))
                (Finset.prod_nonneg fun i hi => hg i (Finset.mem_insert_of_mem hi)),
              ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]
        rw [hprod_rpow _ _ (fun i _ => Real.rpow_nonneg (t i).2.le _)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (t i).2.le, div_mul_cancel₀ _ hp0.ne']
      rw [hreal, ← ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun i _ =>
        Real.rpow_nonneg (t i).2.le _) hp0.le,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (t i).2.le _)]
    rw [hpow_t, ← lintegral_const_mul _
      (f := fun u : ProdSphere n => productIntegralOpENNReal K G (radialSphereScale t u) ^ p)
      ((hm_TG.comp ((measurable_radialSphereScale n).comp
        (measurable_const.prodMk measurable_id))).pow_const p)]
    have h_rewrite :
        (∫⁻ u : ProdSphere n,
          (∏ i : Fin m, ENNReal.ofReal ((t i : ℝ) ^ ((n i : ℝ) / p))) ^ p *
            productIntegralOpENNReal K G (radialSphereScale t u) ^ p ∂prodSphereMeasure n) =
        ∫⁻ u : ProdSphere n,
          (∫⁻ s : Fin m → PosReal,
            sphericalSliceENNReal p K (s * t⁻¹)
              (fun v => (∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ ((n i : ℝ) / p))) *
                G (radialSphereScale s v)) u
            ∂multHaarPi m) ^ p ∂prodSphereMeasure n := by
      refine lintegral_congr fun u => ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        productIntegralOpENNReal_radialSphereScale hn hp1 hK_cont hK_homog hG_meas t u]
    rw [h_rewrite]
    have hm_mink : Measurable (Function.uncurry fun (u : ProdSphere n) (s : Fin m → PosReal) =>
        sphericalSliceENNReal p K (s * t⁻¹)
          (fun v => (∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ ((n i : ℝ) / p))) *
            G (radialSphereScale s v)) u) := by
      refine Measurable.lintegral_prod_right'
        (f := fun q : (ProdSphere n × (Fin m → PosReal)) × ProdSphere n =>
          ENNReal.ofReal (∏ i : Fin m,
            ((q.1.2 * t⁻¹) i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) *
              K i (q.1.1 i).1 (((q.1.2 * t⁻¹) i : ℝ) • (q.2 i).1)) *
          ((∏ i : Fin m, ENNReal.ofReal ((q.1.2 i : ℝ) ^ ((n i : ℝ) / p))) *
            G (radialSphereScale q.1.2 q.2))) ?_
      have h_mul_inv : Measurable fun s : Fin m → PosReal => s * t⁻¹ :=
        measurable_mul_const t⁻¹
      have h1 : Measurable fun q : (ProdSphere n × (Fin m → PosReal)) × ProdSphere n =>
          ENNReal.ofReal (∏ i : Fin m,
            ((q.1.2 * t⁻¹) i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) *
              K i (q.1.1 i).1 (((q.1.2 * t⁻¹) i : ℝ) • (q.2 i).1)) := by
        refine (Finset.measurable_prod _ fun i _ => ?_).ennreal_ofReal
        have hr_i : Measurable fun q : (ProdSphere n × (Fin m → PosReal)) × ProdSphere n =>
            ((q.1.2 * t⁻¹) i : ℝ) :=
          measurable_subtype_coe.comp ((measurable_pi_apply i).comp
            (h_mul_inv.comp (measurable_snd.comp measurable_fst)))
        have hu_i : Measurable fun q : (ProdSphere n × (Fin m → PosReal)) × ProdSphere n =>
            (q.1.1 i).1 :=
          measurable_subtype_coe.comp ((measurable_pi_apply i).comp
            (measurable_fst.comp measurable_fst))
        have hv_i : Measurable fun q : (ProdSphere n × (Fin m → PosReal)) × ProdSphere n =>
            (q.2 i).1 :=
          measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)
        exact (hr_i.pow_const _).mul ((hK_meas i).comp (hu_i.prodMk (hr_i.smul hv_i)))
      have h2 : Measurable fun q : (ProdSphere n × (Fin m → PosReal)) × ProdSphere n =>
          ∏ i : Fin m, ENNReal.ofReal ((q.1.2 i : ℝ) ^ ((n i : ℝ) / p)) :=
        Finset.measurable_prod _ fun i _ =>
          ((measurable_subtype_coe.comp ((measurable_pi_apply i).comp
            (measurable_snd.comp measurable_fst))).pow_const _).ennreal_ofReal
      have h3 : Measurable fun q : (ProdSphere n × (Fin m → PosReal)) × ProdSphere n =>
          G (radialSphereScale q.1.2 q.2) :=
        hG_meas.comp ((measurable_radialSphereScale n).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact h1.mul (h2.mul h3)
    have hmink := TauCeti.lintegral_Lp_lintegral_le
      (μ := prodSphereMeasure n) (ν := multHaarPi m) hm_mink.aemeasurable hp1.le
    have hmink_pow :
        (∫⁻ u : ProdSphere n,
          (∫⁻ s : Fin m → PosReal,
            sphericalSliceENNReal p K (s * t⁻¹)
              (fun v => (∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ ((n i : ℝ) / p))) *
                G (radialSphereScale s v)) u
            ∂multHaarPi m) ^ p ∂prodSphereMeasure n) ≤
        (∫⁻ s : Fin m → PosReal,
          (∫⁻ u : ProdSphere n,
            sphericalSliceENNReal p K (s * t⁻¹)
              (fun v => (∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ ((n i : ℝ) / p))) *
                G (radialSphereScale s v)) u ^ p ∂prodSphereMeasure n) ^ (1 / p)
          ∂multHaarPi m) ^ p := by
      have hr := ENNReal.rpow_le_rpow hmink hp0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hr
    refine hmink_pow.trans (ENNReal.rpow_le_rpow (lintegral_mono fun s => ?_) hp0.le)
    have hm_slice_arg : Measurable fun v : ProdSphere n =>
        (∏ i : Fin m, ENNReal.ofReal ((s i : ℝ) ^ ((n i : ℝ) / p))) *
          G (radialSphereScale s v) :=
      measurable_const.mul (hG_meas.comp ((measurable_radialSphereScale n).comp
        (measurable_const.prodMk measurable_id)))
    exact eLpNorm_sphericalSliceENNReal_le hn hp1 hK_nonneg hK_cont hK_symm (s * t⁻¹)
      hm_slice_arg.aemeasurable
  let H := reducedRadialKernel hn p K
  have hH_meas : Measurable H := measurable_reducedRadialKernel hn p hK_meas
  have hH_nn : ∀ r, 0 ≤ H r := reducedRadialKernel_nonneg hn p hK_nonneg
  obtain ⟨hH_int, hH_eq_C⟩ :=
    integrable_reducedRadialKernel_and_integral_eq hn hp1 hK_nonneg hK_cont hC_int
  have hH_lint : (∫⁻ r : Fin m → PosReal, ENNReal.ofReal (H r) ∂multHaarPi m) =
      ENNReal.ofReal (productSteinWeissConst hn p K) := by
    rw [← hH_eq_C,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hH_nn) hH_meas.aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    exact (lintegral_ofReal_ne_top_iff_integrable hH_meas.aestronglyMeasurable
      (ae_of_all _ hH_nn)).mpr hH_int
  let K_mul : (Fin m → PosReal) → (Fin m → PosReal) → ℝ≥0∞ := fun t s =>
    ENNReal.ofReal (H (s * t⁻¹))
  have hK_mul_meas : Measurable (Function.uncurry K_mul) :=
    (hH_meas.comp (measurable_snd.mul measurable_fst.inv)).ennreal_ofReal
  have hrow_mul : ∀ t : Fin m → PosReal,
      (∫⁻ s : Fin m → PosReal, K_mul t s ∂multHaarPi m) ≤
        ENNReal.ofReal (productSteinWeissConst hn p K) := by
    intro t
    refine le_of_eq ?_
    have hcomm : (fun s : Fin m → PosReal => ENNReal.ofReal (H (s * t⁻¹))) =
        fun s : Fin m → PosReal => ENNReal.ofReal (H (t⁻¹ * s)) := by
      ext s; rw [mul_comm]
    simp only [K_mul, hcomm]
    rw [← lintegral_map (f := fun x : Fin m → PosReal => ENNReal.ofReal (H x))
      hH_meas.ennreal_ofReal (measurable_const_mul t⁻¹), multHaarPi_map_mul_left, hH_lint]
  have hcol_mul : ∀ s : Fin m → PosReal,
      (∫⁻ t : Fin m → PosReal, K_mul t s ∂multHaarPi m) ≤
        ENNReal.ofReal (productSteinWeissConst hn p K) := by
    intro s
    refine le_of_eq ?_
    have hinv_eq : (fun t : Fin m → PosReal => ENNReal.ofReal (H (s * t⁻¹))) =
        fun t : Fin m → PosReal => ENNReal.ofReal (H ((s⁻¹ * t)⁻¹)) := by
      ext t
      congr 2
      rw [mul_inv, inv_inv, mul_comm]
    simp only [K_mul, hinv_eq]
    rw [← lintegral_map (f := fun x : Fin m → PosReal => ENNReal.ofReal (H x⁻¹))
        (hH_meas.ennreal_ofReal.comp measurable_inv) (measurable_const_mul s⁻¹),
      multHaarPi_map_mul_left,
      ← lintegral_map (f := fun x : Fin m → PosReal => ENNReal.ofReal (H x))
        hH_meas.ennreal_ofReal measurable_inv,
      multHaarPi_map_inv m, hH_lint]
  have hschur :
      (∫⁻ t : Fin m → PosReal,
        (∫⁻ s : Fin m → PosReal, K_mul t s * h_enn s ∂multHaarPi m) ^ p ∂multHaarPi m) ^ (1 / p) ≤
        ENNReal.ofReal (productSteinWeissConst hn p K) *
          (∫⁻ s : Fin m → PosReal, h_enn s ^ p ∂multHaarPi m) ^ (1 / p) := by
    simpa [lpNormENNReal_of_ne_top, hp_ne_top, ENNReal.toReal_ofReal hp0.le] using
      schur_test_nnreal_kernel hK_mul_meas hrow_mul hcol_mul hp_enn1 hm_h_enn
  calc eLpNorm (productIntegralOp K f) (ENNReal.ofReal p) (prodVolume n)
      ≤ (∫⁻ x : ProdSpace n, productIntegralOpENNReal K G x ^ p ∂prodVolume n) ^ (1 / p) :=
        hTf_le_G
    _ = (∫⁻ t : Fin m → PosReal,
          ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) *
            ∫⁻ u : ProdSphere n, productIntegralOpENNReal K G (radialSphereScale t u) ^ p
              ∂prodSphereMeasure n ∂multHaarPi m) ^ (1 / p) := by
        rw [lintegral_prodVolume_eq_multHaarPi_prodSphere hn (hm_TG.pow_const p)]
    _ ≤ (∫⁻ t : Fin m → PosReal,
          (∫⁻ s : Fin m → PosReal, K_mul t s * h_enn s ∂multHaarPi m) ^ p
            ∂multHaarPi m) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono h_outer_step) (by positivity)
    _ ≤ ENNReal.ofReal (productSteinWeissConst hn p K) *
          (∫⁻ s : Fin m → PosReal, h_enn s ^ p ∂multHaarPi m) ^ (1 / p) := hschur
    _ = ENNReal.ofReal (productSteinWeissConst hn p K) *
          eLpNorm f (ENNReal.ofReal p) (prodVolume n) := by
        rw [← hG_polar, hG_norm]

end UpperBoundProof


end Papers.arxiv_2305_09461
