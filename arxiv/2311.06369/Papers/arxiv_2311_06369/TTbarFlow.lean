module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "New classical integrable systems from generalized $T\bar{T}$-deformations",
   arXiv:2311.06369 (v1), https://arxiv.org/abs/2311.06369v1, DOI:
   https://doi.org/10.1103/PhysRevLett.132.251602. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2311_06369.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Generalized $T\bar{T}$-Deformations and Canonical Flow

Formalization of the generalized $T\bar{T}$-deformation flow (`\label{genTTbarsummary}`, Eq. 6)
for semiclassical Bethe systems in Doyon, Hübner, and Yoshimura (`arXiv:2311.06369v1`,
`main.tex` lines 241–258).

## Main declarations

- `hasDerivAt_ttbarDeformedKernel_x`, `partialX_ttbarDeformedKernel`,
  `isSymmetricKernel_ttbarDeformedKernel`: spatial derivative
  $\partial_x \psi^\lambda(x, \theta) = 2\lambda w(x, \theta)$ and kernel inversion symmetry.
- `ttbarGenerator`, `deriv_theta_lam`, `deriv_deformedHamiltonian_lam`,
  `ttbar_bilinear_current_density_flow`: canonical flow generator, $\lambda$-flow equations for
  asymptotic momenta and $H^{[\psi^\lambda]}$, and the discrete bilinear current-density identity.

## Source correspondence

- `main.tex` lines 241–258 (`\label{genTTbarsummary}`, Eq. 6).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06369

open MeasureTheory Filter Topology
open scoped InnerProductSpace Matrix

noncomputable section

/-! ### Generalized $T\bar{T}$-deformations and canonical flow -/

private lemma measurable_realSign_sub (x : ℝ) : Measurable (fun x' : ℝ ↦ realSign (x - x')) := by
  simp_rw [realSign_def]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
    measurable_const
    (Measurable.ite (measurableSet_lt (measurable_const.sub measurable_id) measurable_const)
      measurable_const measurable_const)

private lemma abs_realSign_le_one (u : ℝ) : |realSign u| ≤ 1 := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · simp [realSign_neg h]
  · simp
  · simp [realSign_pos h]

private lemma integral_realSign_sub_mul {w : ℝ × ℝ → ℝ} {θ : ℝ}
    (hw_cont : Continuous (fun u ↦ w (u, θ))) (hw_int : Integrable (fun u ↦ w (u, θ))) (x : ℝ) :
    (∫ x' : ℝ, realSign (x - x') * w (x', θ)) =
      2 * (∫ x' in Set.Iic x, w (x', θ)) - ∫ x' : ℝ, w (x', θ) := by
  have hint_prod : Integrable (fun x' : ℝ ↦ realSign (x - x') * w (x', θ)) := by
    refine hw_int.norm.mono'
      ((measurable_realSign_sub x).aestronglyMeasurable.mul hw_cont.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x' ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_realSign_le_one _) (abs_nonneg _)).trans_eq (one_mul _)
  have hsplit1 := integral_add_compl (measurableSet_Iic (a := x)) hint_prod
  have hsplit2 := integral_add_compl (measurableSet_Iic (a := x)) hw_int
  have h_iic :
      (∫ x' in Set.Iic x, realSign (x - x') * w (x', θ)) = ∫ x' in Set.Iic x, w (x', θ) := by
    rw [integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio]
    refine setIntegral_congr_fun measurableSet_Iio fun x' hx' ↦ ?_
    simp [realSign_pos (sub_pos.mpr hx')]
  have h_ioi :
      (∫ x' in (Set.Iic x)ᶜ, realSign (x - x') * w (x', θ)) =
        -∫ x' in (Set.Iic x)ᶜ, w (x', θ) := by
    rw [Set.compl_Iic, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x' hx' ↦ ?_
    simp [realSign_neg (sub_neg.mpr hx')]
  linarith

/-- Spatial derivative of the generalized $T\bar{T}$-deformed kernel (`main.tex` Eq. 6). -/
theorem hasDerivAt_ttbarDeformedKernel_x {w : ℝ × ℝ → ℝ} {θ : ℝ}
    (hw_cont : Continuous (fun u ↦ w (u, θ))) (hw_int : Integrable (fun u ↦ w (u, θ)))
    (lam x : ℝ) :
    HasDerivAt (fun u ↦ ttbarDeformedKernel w lam u θ) (2 * lam * w (x, θ)) x := by
  have h_eq : (fun u ↦ ttbarDeformedKernel w lam u θ) =
      fun u ↦ lam * (2 * ((∫ x' in Set.Iic (0 : ℝ), w (x', θ)) +
        ∫ x' in (0 : ℝ)..u, w (x', θ)) - ∫ x' : ℝ, w (x', θ)) := by
    ext u
    rw [ttbarDeformedKernel_def, integral_realSign_sub_mul hw_cont hw_int u]
    congr 2
    rcases le_total 0 u with hu | hu
    · have h0u : (∫ x' in Set.Iic u, w (x', θ)) =
          (∫ x' in Set.Iic (0 : ℝ), w (x', θ)) + ∫ x' in Set.Ioc 0 u, w (x', θ) := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hw_int.integrableOn hw_int.integrableOn, Set.Iic_union_Ioc_eq_Iic hu]
      rw [intervalIntegral.integral_of_le hu, h0u]
    · have hu0 : (∫ x' in Set.Iic (0 : ℝ), w (x', θ)) =
          (∫ x' in Set.Iic u, w (x', θ)) + ∫ x' in Set.Ioc u 0, w (x', θ) := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hw_int.integrableOn hw_int.integrableOn, Set.Iic_union_Ioc_eq_Iic hu]
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hu]
      linarith
  rw [h_eq]
  have hftc : HasDerivAt (fun u ↦ ∫ x' in (0 : ℝ)..u, w (x', θ)) (w (x, θ)) x :=
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 x)
      hw_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hw_cont.continuousAt
  convert (((hftc.const_add (∫ x' in Set.Iic (0 : ℝ), w (x', θ))).const_mul 2).sub_const
    (∫ x' : ℝ, w (x', θ))).const_mul lam using 1
  ring

/-- Exact formula $\partial_x \psi^\lambda(x, \theta) = 2\lambda w(x, \theta)$
(`main.tex` Eq. 6). -/
theorem partialX_ttbarDeformedKernel {w : ℝ × ℝ → ℝ} {θ : ℝ}
    (hw_cont : Continuous (fun u ↦ w (u, θ))) (hw_int : Integrable (fun u ↦ w (u, θ)))
    (lam x : ℝ) :
    partialX (Function.uncurry (ttbarDeformedKernel w lam)) x θ = 2 * lam * w (x, θ) := by
  rw [partialX_def]
  exact (hasDerivAt_ttbarDeformedKernel_x hw_cont hw_int lam x).deriv

/-- Antisymmetry $w(-x, -\theta) = -w(x, \theta)$ implies kernel inversion symmetry
$\psi^\lambda(-x, -\theta) = \psi^\lambda(x, \theta)$. -/
theorem isSymmetricKernel_ttbarDeformedKernel {w : ℝ × ℝ → ℝ}
    (hw_odd : ∀ x θ : ℝ, w (-x, -θ) = -w (x, θ)) (lam : ℝ) :
    IsSymmetricKernel (Function.uncurry (ttbarDeformedKernel w lam)) := by
  intro x θ
  simp only [Function.uncurry_apply_pair, ttbarDeformedKernel_def]
  congr 1
  rw [← (Measure.measurePreserving_neg volume).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x' : ℝ ↦ realSign (-x - x') * w (x', -θ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
  dsimp only
  rw [show -x - -x' = -(x - x') by ring, realSign_neg_arg, hw_odd]
  ring

/-- Canonical flow generator
$G^{[\psi]}(\bm{x}, \bm{p}) = \frac{1}{2}\sum_{i, j} \psi(x_i - x_j, \theta_i(\bm{x}, \bm{p}) -
\theta_j(\bm{x}, \bm{p}))$ inducing the generalized $T\bar{T}$-deformation. -/
@[expose] def ttbarGenerator {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)) (xp : PhaseSpace N) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
    ψ (xp.1.ofLp i - xp.1.ofLp j, (θMap xp).ofLp i - (θMap xp).ofLp j)

lemma ttbarGenerator_def {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)) (xp : PhaseSpace N) :
    ttbarGenerator ψ θMap xp =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        ψ (xp.1.ofLp i - xp.1.ofLp j, (θMap xp).ofLp i - (θMap xp).ofLp j) :=
  rfl

private lemma contDiff_partialX_of_two {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (Function.uncurry (partialX ψ)) := by
  have h_eq : Function.uncurry (partialX ψ) = fun z : ℝ × ℝ ↦ fderiv ℝ ψ z (1, 0) := by
    ext ⟨x, θ⟩
    rw [Function.uncurry_apply_pair, partialX_def]
    have hd : HasDerivAt (fun u : ℝ ↦ ψ (u, θ)) (fderiv ℝ ψ (x, θ) (1, 0)) x := by
      have hpair : HasDerivAt (fun u : ℝ ↦ (u, θ)) (1, 0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x θ)
      exact (hψ.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt x hpair
    exact hd.deriv
  rw [h_eq]
  exact (hψ.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

private lemma partialX_const_mul {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (lam x θ : ℝ) :
    partialX (fun u ↦ lam * ψ u) x θ = lam * partialX ψ x θ := by
  rw [partialX_def, partialX_def]
  exact (((hψ.differentiable (by decide)).comp
    (differentiable_id.prodMk (differentiable_const θ))) x).hasDerivAt.const_mul lam |>.deriv

private lemma partialX_neg_of_symm {ψ : ℝ × ℝ → ℝ} (hSymm : IsSymmetricKernel ψ)
    (hDiff : ∀ θ, Differentiable ℝ (fun u ↦ ψ (u, θ))) (x θ : ℝ) :
    partialX ψ (-x) (-θ) = -partialX ψ x θ := by
  have ha : HasDerivAt (fun u ↦ ψ (u, -θ)) (partialX ψ (-x) (-θ)) (-x) := by
    rw [partialX_def]; exact (hDiff (-θ) (-x)).hasDerivAt
  have h1 : HasDerivAt (fun u ↦ ψ (-u, -θ)) (-partialX ψ (-x) (-θ)) x := by
    simpa [Function.comp_def] using ha.comp x (hasDerivAt_id x).neg
  rw [show (fun u ↦ ψ (-u, -θ)) = fun u ↦ ψ (u, θ) from funext fun u ↦ hSymm u θ] at h1
  have h3 : partialX ψ x θ = -partialX ψ (-x) (-θ) := by rw [partialX_def]; exact h1.deriv
  linarith

private lemma partialTheta_neg_of_symm {ψ : ℝ × ℝ → ℝ} (hSymm : IsSymmetricKernel ψ)
    (hDiff : ∀ x, Differentiable ℝ (fun v ↦ ψ (x, v))) (x θ : ℝ) :
    partialTheta ψ (-x) (-θ) = -partialTheta ψ x θ := by
  have ha : HasDerivAt (fun v ↦ ψ (-x, v)) (partialTheta ψ (-x) (-θ)) (-θ) := by
    rw [partialTheta_def]; exact (hDiff (-x) (-θ)).hasDerivAt
  have h1 : HasDerivAt (fun v ↦ ψ (-x, -v)) (-partialTheta ψ (-x) (-θ)) θ := by
    simpa [Function.comp_def] using ha.comp θ (hasDerivAt_id θ).neg
  rw [show (fun v ↦ ψ (-x, -v)) = fun v ↦ ψ (x, v) from funext fun v ↦ hSymm x v] at h1
  have h3 : partialTheta ψ x θ = -partialTheta ψ (-x) (-θ) := by
    rw [partialTheta_def]; exact h1.deriv
  linarith

private lemma mixedPartial_neg_of_symm {ψ : ℝ × ℝ → ℝ} (hSymm : IsSymmetricKernel ψ)
    (hψ : ContDiff ℝ 2 ψ) (x θ : ℝ) :
    mixedPartial ψ (-x) (-θ) = mixedPartial ψ x θ := by
  have hpx_diff : Differentiable ℝ (Function.uncurry (partialX ψ)) :=
    (contDiff_partialX_of_two hψ).differentiable one_ne_zero
  have hdiff_u : ∀ v, Differentiable ℝ (fun u ↦ ψ (u, v)) := fun v ↦
    (hψ.differentiable (by decide)).comp (differentiable_id.prodMk (differentiable_const v))
  have hd : HasDerivAt (fun v ↦ partialX ψ (-x) v) (mixedPartial ψ (-x) (-θ)) (-θ) := by
    rw [mixedPartial_def, partialTheta_def]
    exact ((hpx_diff.comp ((differentiable_const (-x)).prodMk differentiable_id)) (-θ)).hasDerivAt
  have h1 : HasDerivAt (fun v ↦ partialX ψ (-x) (-v)) (-mixedPartial ψ (-x) (-θ)) θ := by
    simpa [Function.comp_def] using hd.comp θ (hasDerivAt_id θ).neg
  rw [show (fun v ↦ partialX ψ (-x) (-v)) = fun v ↦ -partialX ψ x v from
    funext fun v ↦ partialX_neg_of_symm hSymm hdiff_u x v] at h1
  have h3 : HasDerivAt (fun v ↦ -partialX ψ x v) (-mixedPartial ψ x θ) θ := by
    rw [mixedPartial_def, partialTheta_def]
    exact ((hpx_diff.comp ((differentiable_const x).prodMk differentiable_id)) θ).hasDerivAt.neg
  linarith [h1.unique h3]

private lemma partialXX_neg_of_symm {ψ : ℝ × ℝ → ℝ} (hSymm : IsSymmetricKernel ψ)
    (hψ : ContDiff ℝ 2 ψ) (x θ : ℝ) :
    partialX (Function.uncurry (partialX ψ)) (-x) (-θ) =
      partialX (Function.uncurry (partialX ψ)) x θ := by
  have hpx_diff : Differentiable ℝ (Function.uncurry (partialX ψ)) :=
    (contDiff_partialX_of_two hψ).differentiable one_ne_zero
  have hdiff_u : ∀ v, Differentiable ℝ (fun u ↦ ψ (u, v)) := fun v ↦
    (hψ.differentiable (by decide)).comp (differentiable_id.prodMk (differentiable_const v))
  have hd : HasDerivAt (fun u ↦ partialX ψ u (-θ))
      (partialX (Function.uncurry (partialX ψ)) (-x) (-θ)) (-x) := by
    rw [partialX_def]
    exact ((hpx_diff.comp (differentiable_id.prodMk (differentiable_const (-θ)))) (-x)).hasDerivAt
  have h1 : HasDerivAt (fun u ↦ partialX ψ (-u) (-θ))
      (-partialX (Function.uncurry (partialX ψ)) (-x) (-θ)) x := by
    simpa [Function.comp_def] using hd.comp x (hasDerivAt_id x).neg
  rw [show (fun u ↦ partialX ψ (-u) (-θ)) = fun u ↦ -partialX ψ u θ from
    funext fun u ↦ partialX_neg_of_symm hSymm hdiff_u u θ] at h1
  have h3 : HasDerivAt (fun u ↦ -partialX ψ u θ)
      (-partialX (Function.uncurry (partialX ψ)) x θ) x := by
    rw [partialX_def]
    exact ((hpx_diff.comp (differentiable_id.prodMk (differentiable_const θ))) x).hasDerivAt.neg
  linarith [h1.unique h3]

private lemma fderiv_pair_real {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (x θ dx dθ : ℝ) :
    fderiv ℝ g (x, θ) (dx, dθ) = partialX g x θ * dx + partialTheta g x θ * dθ := by
  have hcomp : HasFDerivAt g (fderiv ℝ g (x, θ)) (x, θ) := (hg (x, θ)).hasFDerivAt
  have hlin : fderiv ℝ g (x, θ) (dx, dθ) =
      fderiv ℝ g (x, θ) (dx • (1, 0) + dθ • (0, 1)) := by congr 1; ext <;> simp
  have hpx : partialX g x θ = fderiv ℝ g (x, θ) (1, 0) := by
    rw [partialX_def]
    have hpair : HasDerivAt (fun u : ℝ ↦ (u, θ)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x θ)
    exact (hcomp.comp_hasDerivAt x hpair).deriv
  have pθ : partialTheta g x θ = fderiv ℝ g (x, θ) (0, 1) := by
    rw [partialTheta_def]
    have hpair : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) θ :=
      (hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)
    exact (hcomp.comp_hasDerivAt θ hpair).deriv
  rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hpx, ← pθ,
    mul_comm dx, mul_comm dθ]

private def tbaJacobianMat {N : ℕ} (lam : ℝ) (ψ : ℝ × ℝ → ℝ)
    (x θ : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      1 + lam * ∑ k ∈ Finset.univ.erase i,
        mixedPartial ψ (x.ofLp i - x.ofLp k) (θ.ofLp i - θ.ofLp k)
    else -lam * mixedPartial ψ (x.ofLp i - x.ofLp j) (θ.ofLp i - θ.ofLp j)

private def tbaSpatialHessMat {N : ℕ} (ψ : ℝ × ℝ → ℝ)
    (x θ : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      ∑ k ∈ Finset.univ.erase i,
        partialX (Function.uncurry (partialX ψ)) (x.ofLp i - x.ofLp k) (θ.ofLp i - θ.ofLp k)
    else -partialX (Function.uncurry (partialX ψ)) (x.ofLp i - x.ofLp j) (θ.ofLp i - θ.ofLp j)

private def momJacMat {N : ℕ} (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N))
    (xp : PhaseSpace N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun z : PhaseSpace N ↦ (θMap z).ofLp i) xp (0, EuclideanSpace.single j 1)

private def posJacMat {N : ℕ} (θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N))
    (xp : PhaseSpace N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun z : PhaseSpace N ↦ (θMap z).ofLp i) xp (EuclideanSpace.single j 1, 0)

private lemma tbaJacobianMat_transpose {N : ℕ} (lam : ℝ) {ψ : ℝ × ℝ → ℝ}
    (hSymm : IsSymmetricKernel ψ) (hψ : ContDiff ℝ 2 ψ)
    (x θ : EuclideanSpace ℝ (Fin N)) :
    (tbaJacobianMat lam ψ x θ)ᵀ = tbaJacobianMat lam ψ x θ := by
  ext i j; simp only [Matrix.transpose_apply, tbaJacobianMat, Matrix.of_apply]
  split_ifs with hij hji hji
  · subst hij; rfl
  · exact False.elim (hji hij.symm)
  · exact False.elim (hij hji.symm)
  · congr 1
    rw [show x.ofLp j - x.ofLp i = -(x.ofLp i - x.ofLp j) by ring,
      show θ.ofLp j - θ.ofLp i = -(θ.ofLp i - θ.ofLp j) by ring,
      mixedPartial_neg_of_symm hSymm hψ]

private lemma tbaSpatialHessMat_transpose {N : ℕ} {ψ : ℝ × ℝ → ℝ}
    (hSymm : IsSymmetricKernel ψ) (hψ : ContDiff ℝ 2 ψ)
    (x θ : EuclideanSpace ℝ (Fin N)) :
    (tbaSpatialHessMat ψ x θ)ᵀ = tbaSpatialHessMat ψ x θ := by
  ext i j; simp only [Matrix.transpose_apply, tbaSpatialHessMat, Matrix.of_apply]
  split_ifs with hij hji hji
  · subst hij; rfl
  · exact False.elim (hji hij.symm)
  · exact False.elim (hij hji.symm)
  · congr 1
    rw [show x.ofLp j - x.ofLp i = -(x.ofLp i - x.ofLp j) by ring,
      show θ.ofLp j - θ.ofLp i = -(θ.ofLp i - θ.ofLp j) by ring,
      partialXX_neg_of_symm hSymm hψ]

private lemma hasDerivAt_comp_ofLp {N : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (i : Fin N) :
    HasDerivAt (fun μ ↦ (f μ).ofLp i) ((EuclideanSpace.proj i) (fderiv ℝ f t 1)) t := by
  simpa [Function.comp_def, PiLp.proj_apply] using
    (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt

private lemma hasFDerivAt_comp_ofLp {N : ℕ} {f : PhaseSpace N → EuclideanSpace ℝ (Fin N)}
    {xp : PhaseSpace N} (hf : DifferentiableAt ℝ f xp) (i : Fin N) :
    HasFDerivAt (fun z ↦ (f z).ofLp i) ((EuclideanSpace.proj i).comp (fderiv ℝ f xp)) xp := by
  simpa [Function.comp_def, PiLp.proj_apply] using
    (EuclideanSpace.proj i).hasFDerivAt.comp xp hf.hasFDerivAt

private lemma hasFDerivAt_diff_pos {N : ℕ} (xp : PhaseSpace N) (i j : Fin N) :
    HasFDerivAt (fun z : PhaseSpace N ↦ z.1.ofLp i - z.1.ofLp j)
      (((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)) -
       ((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _))) xp := by
  have hi : HasFDerivAt (fun z : PhaseSpace N ↦ z.1.ofLp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)) xp :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp xp
      (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N)) (F := EuclideanSpace ℝ (Fin N)))
  have hj : HasFDerivAt (fun z : PhaseSpace N ↦ z.1.ofLp j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _)) xp :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp xp
      (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N)) (F := EuclideanSpace ℝ (Fin N)))
  exact hi.sub hj

private lemma hasFDerivAt_diff_mom {N : ℕ} {θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)}
    {xp : PhaseSpace N} (hDiff : DifferentiableAt ℝ θMap xp) (i j : Fin N) :
    HasFDerivAt (fun z : PhaseSpace N ↦ (θMap z).ofLp i - (θMap z).ofLp j)
      ((fderiv ℝ (fun z ↦ (θMap z).ofLp i) xp) -
       (fderiv ℝ (fun z ↦ (θMap z).ofLp j) xp)) xp := by
  have hi := hasFDerivAt_comp_ofLp hDiff i; have hj := hasFDerivAt_comp_ofLp hDiff j
  rw [hi.fderiv, hj.fderiv]; exact hi.sub hj

private lemma fderiv_phaseSpace_expand {N : ℕ} (F : PhaseSpace N → ℝ) (xp v : PhaseSpace N) :
    fderiv ℝ F xp v =
      (∑ i : Fin N, fderiv ℝ F xp (EuclideanSpace.single i 1, 0) * v.1.ofLp i) +
      (∑ i : Fin N, fderiv ℝ F xp (0, EuclideanSpace.single i 1) * v.2.ofLp i) := by
  have hv1 : v.1 = ∑ i : Fin N, v.1.ofLp i • EuclideanSpace.single i 1 := by
    ext j; simp [Pi.single_apply]
  have hv2 : v.2 = ∑ i : Fin N, v.2.ofLp i • EuclideanSpace.single i 1 := by
    ext j; simp [Pi.single_apply]
  have hv : v =
      (∑ i : Fin N, v.1.ofLp i • (EuclideanSpace.single i 1, (0 : EuclideanSpace ℝ (Fin N)))) +
      (∑ i : Fin N, v.2.ofLp i • ((0 : EuclideanSpace ℝ (Fin N)), EuclideanSpace.single i 1)) := by
    ext j
    · simpa [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, PiLp.add_apply, smul_eq_mul] using
        congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u.ofLp j) hv1
    · simpa [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, PiLp.add_apply, smul_eq_mul] using
        congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u.ofLp j) hv2
  conv_lhs => rw [hv]
  rw [map_add, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [map_smul, smul_eq_mul, mul_comm]
  · rw [map_smul, smul_eq_mul, mul_comm]

private lemma poissonBracket_phaseSpace {N : ℕ} (F G : PhaseSpace N → ℝ) (xp : PhaseSpace N) :
    (phaseSymplecticForm N).poissonBracket F G xp =
      ∑ i : Fin N,
        (fderiv ℝ F xp (EuclideanSpace.single i 1, 0) *
           fderiv ℝ G xp (0, EuclideanSpace.single i 1) -
         fderiv ℝ F xp (0, EuclideanSpace.single i 1) *
           fderiv ℝ G xp (EuclideanSpace.single i 1, 0)) := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
  set u : PhaseSpace N :=
    (WithLp.toLp 2 fun i : Fin N ↦ fderiv ℝ G xp (0, EuclideanSpace.single i 1),
     WithLp.toLp 2 fun i : Fin N ↦ -fderiv ℝ G xp (EuclideanSpace.single i 1, 0))
  have hu : u = (phaseSymplecticForm N).hamiltonianVectorField G xp := by
    rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
    intro v
    rw [phaseSymplecticForm_apply, fderiv_phaseSpace_expand G xp v]
    simp only [u, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
  rw [← hu, fderiv_phaseSpace_expand F xp u]
  simp only [u]
  have hsum :
      (∑ i : Fin N,
        (fderiv ℝ F xp (EuclideanSpace.single i 1, 0) *
            fderiv ℝ G xp (0, EuclideanSpace.single i 1) +
          fderiv ℝ F xp (0, EuclideanSpace.single i 1) *
            (-fderiv ℝ G xp (EuclideanSpace.single i 1, 0)))) =
      (∑ i : Fin N,
        fderiv ℝ F xp (EuclideanSpace.single i 1, 0) *
          fderiv ℝ G xp (0, EuclideanSpace.single i 1)) +
      ∑ i : Fin N,
        fderiv ℝ F xp (0, EuclideanSpace.single i 1) *
          (-fderiv ℝ G xp (EuclideanSpace.single i 1, 0)) :=
    Finset.sum_add_distrib
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma deriv_theta_system_lam {N : ℕ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {θFamily : ℝ → PhaseSpace N → EuclideanSpace ℝ (Fin N)} {lam : ℝ} {xp : PhaseSpace N}
    (hSol : ∀ᶠ μ in 𝓝 lam, physicalMomMap (fun u ↦ μ * ψ u) xp.1 (θFamily μ xp) = xp.2)
    (hDiff : DifferentiableAt ℝ (fun μ ↦ θFamily μ xp) lam) :
    (tbaJacobianMat lam ψ xp.1 (θFamily lam xp)).mulVec
        (fun i ↦ deriv (fun μ ↦ (θFamily μ xp).ofLp i) lam) =
      fun i ↦ -∑ j ∈ Finset.univ.erase i,
        partialX ψ (xp.1.ofLp i - xp.1.ofLp j)
          ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) := by
  have hpx_diff : Differentiable ℝ (Function.uncurry (partialX ψ)) :=
    (contDiff_partialX_of_two hψ).differentiable one_ne_zero
  ext i
  have hconst : HasDerivAt
      (fun μ ↦ (physicalMomMap (fun u ↦ μ * ψ u) xp.1 (θFamily μ xp)).ofLp i) 0 lam :=
    (hasDerivAt_const lam (xp.2.ofLp i)).congr_of_eventuallyEq
      (hSol.mono fun μ hμ ↦ congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i) hμ)
  have hcomp : HasDerivAt
      (fun μ ↦ (physicalMomMap (fun u ↦ μ * ψ u) xp.1 (θFamily μ xp)).ofLp i)
      (deriv (fun μ ↦ (θFamily μ xp).ofLp i) lam +
        ∑ j ∈ Finset.univ.erase i,
          (partialX ψ (xp.1.ofLp i - xp.1.ofLp j)
              ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) +
            lam * mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp j)
              ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) *
              (deriv (fun μ ↦ (θFamily μ xp).ofLp i) lam -
               deriv (fun μ ↦ (θFamily μ xp).ofLp j) lam))) lam := by
    simp only [physicalMomMap_ofLp]
    refine (hasDerivAt_comp_ofLp hDiff i).deriv ▸ (hasDerivAt_comp_ofLp hDiff i).add ?_
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    simp_rw [partialX_const_mul hψ]
    have hd_ij : HasDerivAt
        (fun μ ↦ (θFamily μ xp).ofLp i - (θFamily μ xp).ofLp j)
        (deriv (fun μ ↦ (θFamily μ xp).ofLp i) lam -
         deriv (fun μ ↦ (θFamily μ xp).ofLp j) lam) lam := by
      have hi := hasDerivAt_comp_ofLp hDiff i; have hj := hasDerivAt_comp_ofLp hDiff j
      rw [hi.deriv, hj.deriv]; exact hi.sub hj
    have hd_px : HasDerivAt
        (fun μ ↦ partialX ψ (xp.1.ofLp i - xp.1.ofLp j)
          ((θFamily μ xp).ofLp i - (θFamily μ xp).ofLp j))
        (mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp j)
          ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) *
          (deriv (fun μ ↦ (θFamily μ xp).ofLp i) lam -
           deriv (fun μ ↦ (θFamily μ xp).ofLp j) lam)) lam := by
      have hm : HasDerivAt
          (fun v ↦ partialX ψ (xp.1.ofLp i - xp.1.ofLp j) v)
          (mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp j)
            ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j))
          ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) := by
        rw [mixedPartial_def, partialTheta_def]
        exact ((hpx_diff.comp ((differentiable_const _).prodMk differentiable_id)) _).hasDerivAt
      exact hm.comp lam hd_ij
    have hmul : HasDerivAt
        (fun μ ↦ μ * partialX ψ (xp.1.ofLp i - xp.1.ofLp j)
          ((θFamily μ xp).ofLp i - (θFamily μ xp).ofLp j))
        (1 * partialX ψ (xp.1.ofLp i - xp.1.ofLp j)
          ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) +
         lam * (mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp j)
          ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) *
          (deriv (fun μ ↦ (θFamily μ xp).ofLp i) lam -
           deriv (fun μ ↦ (θFamily μ xp).ofLp j) lam))) lam :=
      (hasDerivAt_id lam).mul hd_px
    refine hmul.congr_deriv ?_
    rw [(hasDerivAt_comp_ofLp hDiff i).deriv]; ring
  have heq0 := hconst.unique hcomp
  simp only [Matrix.mulVec, dotProduct, tbaJacobianMat, Matrix.of_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have herase_eq :
      (∑ j ∈ Finset.univ.erase i,
        (if i = j then
          1 + lam * ∑ k ∈ Finset.univ.erase i,
            mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp k)
              ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp k)
        else
          -lam * mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp j)
            ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j)) *
        deriv (fun μ ↦ (θFamily μ xp).ofLp j) lam) =
      -∑ j ∈ Finset.univ.erase i,
        lam * mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp j)
          ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) *
          deriv (fun μ ↦ (θFamily μ xp).ofLp j) lam := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hj h.symm)]; ring
  rw [herase_eq]
  rw [Finset.sum_add_distrib] at heq0
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib] at heq0 ⊢
  rw [add_mul, one_mul, Finset.sum_mul] at *
  have hfactor :
      (∑ x ∈ Finset.univ.erase i,
        lam * mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp x)
          ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp x)) *
        deriv (fun μ ↦ (θFamily μ xp).ofLp i) lam =
      ∑ x ∈ Finset.univ.erase i,
        lam * mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp x)
          ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp x) *
          deriv (fun μ ↦ (θFamily μ xp).ofLp i) lam := by
    rw [Finset.sum_mul]
  rw [hfactor] at *
  linarith

private lemma physicalMomMap_fderiv_eval {N : ℕ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)} {lam : ℝ} {xp : PhaseSpace N}
    (hDiff : DifferentiableAt ℝ θMap xp) (i : Fin N) (v : PhaseSpace N) :
    fderiv ℝ (fun z : PhaseSpace N ↦
        (physicalMomMap (fun u ↦ lam * ψ u) z.1 (θMap z)).ofLp i) xp v =
      (∑ j : Fin N, tbaJacobianMat lam ψ xp.1 (θMap xp) i j *
        fderiv ℝ (fun z ↦ (θMap z).ofLp j) xp v) +
      lam * (∑ j : Fin N, tbaSpatialHessMat ψ xp.1 (θMap xp) i j * v.1.ofLp j) := by
  have hpx_diff : Differentiable ℝ (Function.uncurry (partialX ψ)) :=
    (contDiff_partialX_of_two hψ).differentiable one_ne_zero
  have hd_lhs : HasFDerivAt
      (fun z : PhaseSpace N ↦ (physicalMomMap (fun u ↦ lam * ψ u) z.1 (θMap z)).ofLp i)
      ((fderiv ℝ (fun z ↦ (θMap z).ofLp i) xp) +
        ∑ j ∈ Finset.univ.erase i,
          lam • ((partialX (Function.uncurry (partialX ψ)) (xp.1.ofLp i - xp.1.ofLp j)
              ((θMap xp).ofLp i - (θMap xp).ofLp j)) •
            (((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)) -
             ((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _))) +
            (mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp j)
              ((θMap xp).ofLp i - (θMap xp).ofLp j)) •
            ((fderiv ℝ (fun z ↦ (θMap z).ofLp i) xp) -
             (fderiv ℝ (fun z ↦ (θMap z).ofLp j) xp)))) xp := by
    simp only [physicalMomMap_ofLp]
    have hi0 := hasFDerivAt_comp_ofLp hDiff i
    rw [hi0.fderiv]
    refine hi0.add (HasFDerivAt.fun_sum fun j _ ↦ ?_)
    simp_rw [partialX_const_mul hψ]
    have hcomp := (hpx_diff _).hasFDerivAt.comp xp
      ((hasFDerivAt_diff_pos xp i j).prodMk (hasFDerivAt_diff_mom hDiff i j))
    refine (hcomp.const_smul lam).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      add_apply, sub_apply, PiLp.proj_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    have hi_eq : ((fderiv ℝ θMap xp) w).ofLp i = fderiv ℝ (fun z ↦ (θMap z).ofLp i) xp w := by
      have h1 := congrArg (fun L : PhaseSpace N →L[ℝ] ℝ ↦ L w) hi0.fderiv
      exact h1.symm
    rw [hi_eq]
    congr 1
    simpa [mixedPartial_def] using
      fderiv_pair_real hpx_diff (xp.1.ofLp i - xp.1.ofLp j) ((θMap xp).ofLp i - (θMap xp).ofLp j)
        (w.1.ofLp i - w.1.ofLp j)
        (fderiv ℝ (fun z ↦ (θMap z).ofLp i) xp w - fderiv ℝ (fun z ↦ (θMap z).ofLp j) xp w)
  rw [hd_lhs.fderiv]
  simp only [add_apply, sum_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
    tbaJacobianMat, tbaSpatialHessMat, Matrix.of_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have h1 :
      (∑ j ∈ Finset.univ.erase i,
        (if i = j then
          1 + lam * ∑ k ∈ Finset.univ.erase i,
            mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp k) ((θMap xp).ofLp i - (θMap xp).ofLp k)
        else
          -lam * mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp j)
            ((θMap xp).ofLp i - (θMap xp).ofLp j)) *
        fderiv ℝ (fun z ↦ (θMap z).ofLp j) xp v) =
      -∑ j ∈ Finset.univ.erase i,
        lam * mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp j)
          ((θMap xp).ofLp i - (θMap xp).ofLp j) *
          fderiv ℝ (fun z ↦ (θMap z).ofLp j) xp v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hj h.symm)]; ring
  have h2 :
      (∑ j ∈ Finset.univ.erase i,
        (if i = j then
          ∑ k ∈ Finset.univ.erase i,
            partialX (Function.uncurry (partialX ψ)) (xp.1.ofLp i - xp.1.ofLp k)
              ((θMap xp).ofLp i - (θMap xp).ofLp k)
        else
          -partialX (Function.uncurry (partialX ψ)) (xp.1.ofLp i - xp.1.ofLp j)
            ((θMap xp).ofLp i - (θMap xp).ofLp j)) *
        v.1.ofLp j) =
      -∑ j ∈ Finset.univ.erase i,
        partialX (Function.uncurry (partialX ψ)) (xp.1.ofLp i - xp.1.ofLp j)
          ((θMap xp).ofLp i - (θMap xp).ofLp j) * v.1.ofLp j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hj h.symm)]; ring
  rw [h1, h2]
  simp only [Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    add_mul, Finset.sum_mul]
  have hreord1 :
      (∑ x ∈ Finset.univ.erase i,
        lam * (partialX (Function.uncurry (partialX ψ)) (xp.1.ofLp i - xp.1.ofLp x)
          ((θMap xp).ofLp i - (θMap xp).ofLp x) * v.1.ofLp i)) =
      ∑ x ∈ Finset.univ.erase i,
        lam * v.1.ofLp i * partialX (Function.uncurry (partialX ψ)) (xp.1.ofLp i - xp.1.ofLp x)
          ((θMap xp).ofLp i - (θMap xp).ofLp x) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  have hreord2 :
      (∑ x ∈ Finset.univ.erase i,
        lam * (mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp x)
          ((θMap xp).ofLp i - (θMap xp).ofLp x) *
          fderiv ℝ (fun z ↦ (θMap z).ofLp i) xp v)) =
      ∑ x ∈ Finset.univ.erase i,
        fderiv ℝ (fun z ↦ (θMap z).ofLp i) xp v * lam *
          mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp x) ((θMap xp).ofLp i - (θMap xp).ofLp x) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  have hreord3 :
      (∑ x ∈ Finset.univ.erase i,
        lam * (mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp x)
          ((θMap xp).ofLp i - (θMap xp).ofLp x) *
          fderiv ℝ (fun z ↦ (θMap z).ofLp x) xp v)) =
      ∑ x ∈ Finset.univ.erase i,
        lam * mixedPartial ψ (xp.1.ofLp i - xp.1.ofLp x)
          ((θMap xp).ofLp i - (θMap xp).ofLp x) *
          fderiv ℝ (fun z ↦ (θMap z).ofLp x) xp v :=
    Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
  have hreord4 :
      (∑ x ∈ Finset.univ.erase i,
        lam * (partialX (Function.uncurry (partialX ψ)) (xp.1.ofLp i - xp.1.ofLp x)
          ((θMap xp).ofLp i - (θMap xp).ofLp x) * v.1.ofLp x)) =
      lam * ∑ x ∈ Finset.univ.erase i,
        partialX (Function.uncurry (partialX ψ)) (xp.1.ofLp i - xp.1.ofLp x)
          ((θMap xp).ofLp i - (θMap xp).ofLp x) * v.1.ofLp x := by
    rw [Finset.mul_sum]
  rw [hreord1, hreord2, hreord3, hreord4]
  ring

private lemma momJac_and_posJac_eqns {N : ℕ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)} {lam : ℝ} {xp : PhaseSpace N}
    (hSol : ∀ᶠ z in 𝓝 xp, physicalMomMap (fun u ↦ lam * ψ u) z.1 (θMap z) = z.2)
    (hDiff : DifferentiableAt ℝ θMap xp) :
    tbaJacobianMat lam ψ xp.1 (θMap xp) * momJacMat θMap xp = 1 ∧
    tbaJacobianMat lam ψ xp.1 (θMap xp) * posJacMat θMap xp =
      -lam • tbaSpatialHessMat ψ xp.1 (θMap xp) := by
  have hproj_snd : ∀ i : Fin N, HasFDerivAt
      (fun z : PhaseSpace N ↦ (physicalMomMap (fun u ↦ lam * ψ u) z.1 (θMap z)).ofLp i)
      ((EuclideanSpace.proj i).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))) xp :=
    fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp xp
      (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N)) (F := EuclideanSpace ℝ (Fin N)))
      ).congr_of_eventuallyEq
      (hSol.mono fun z hz ↦ congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i) hz)
  constructor
  · ext i l
    have heval := physicalMomMap_fderiv_eval (lam := lam) hψ hDiff i (0, EuclideanSpace.single l 1)
    rw [(hproj_snd i).fderiv] at heval
    simp only [Matrix.mul_apply, momJacMat, Matrix.of_apply, Matrix.one_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', PiLp.proj_apply,
      PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at heval ⊢
    simpa [PiLp.single_apply, eq_comm] using heval.symm
  · ext i l
    have heval := physicalMomMap_fderiv_eval (lam := lam) hψ hDiff i (EuclideanSpace.single l 1, 0)
    rw [(hproj_snd i).fderiv] at heval
    simp only [Matrix.mul_apply, posJacMat, Matrix.of_apply, Matrix.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', PiLp.proj_apply,
      PiLp.zero_apply, smul_eq_mul] at heval ⊢
    have hsum :
        (∑ x : Fin N, tbaSpatialHessMat ψ xp.1 (θMap xp) i x *
          (EuclideanSpace.single l (1 : ℝ)).ofLp x) =
        tbaSpatialHessMat ψ xp.1 (θMap xp) i l := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hbl; simp [hbl]
      · intro h; exact False.elim (h (Finset.mem_univ l))
    rw [hsum] at heval
    have hneg : -lam * tbaSpatialHessMat ψ xp.1 (θMap xp) i l =
        -(lam * tbaSpatialHessMat ψ xp.1 (θMap xp) i l) := by ring
    rw [hneg]
    linarith

/-- Flow equation for each asymptotic momentum $\theta_i(\bm{x}, \bm{p}; \lambda)$ along
$\psi^\lambda = \lambda \psi$ (`main.tex` line 252). -/
theorem deriv_theta_lam {N : ℕ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {θFamily : ℝ → PhaseSpace N → EuclideanSpace ℝ (Fin N)} {lam : ℝ} {xp : PhaseSpace N}
    (hSol_lam : ∀ᶠ μ in 𝓝 lam, physicalMomMap (fun u ↦ μ * ψ u) xp.1 (θFamily μ xp) = xp.2)
    (hSol_xp : ∀ᶠ z in 𝓝 xp, physicalMomMap (fun u ↦ lam * ψ u) z.1 (θFamily lam z) = z.2)
    (hDiff_lam : DifferentiableAt ℝ (fun μ ↦ θFamily μ xp) lam)
    (hDiff_xp : DifferentiableAt ℝ (θFamily lam) xp) (i : Fin N) :
    deriv (fun μ ↦ (θFamily μ xp).ofLp i) lam =
      -∑ j : Fin N,
        fderiv ℝ (fun z : PhaseSpace N ↦ (θFamily lam z).ofLp i) xp
          (0, EuclideanSpace.single j 1) *
        ∑ k ∈ Finset.univ.erase j,
          partialX ψ (xp.1.ofLp j - xp.1.ofLp k)
            ((θFamily lam xp).ofLp j - (θFamily lam xp).ofLp k) := by
  have hsys := deriv_theta_system_lam hψ hSol_lam hDiff_lam
  have hDJ : momJacMat (θFamily lam) xp * tbaJacobianMat lam ψ xp.1 (θFamily lam xp) = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin N) (Fin N) ℝ rfl).mp
      (momJac_and_posJac_eqns hψ hSol_xp hDiff_xp).1
  have h1 := congrArg (fun v : Fin N → ℝ ↦ (momJacMat (θFamily lam) xp).mulVec v i) hsys
  rw [Matrix.mulVec_mulVec, hDJ, Matrix.one_mulVec] at h1
  simp only [Matrix.mulVec, dotProduct, momJacMat, Matrix.of_apply, mul_neg,
    Finset.sum_neg_distrib] at h1
  exact h1

private lemma sum_antisymm_sub {N : ℕ} {a : Fin N → Fin N → ℝ}
    (ha : ∀ i j, a j i = -a i j) (u : Fin N → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, a i j * (u i - u j) =
      ∑ i : Fin N, (∑ j ∈ Finset.univ.erase i, a i j) * u i := by
  have hdiag : ∀ i : Fin N, a i i = 0 := fun i ↦ by have h := ha i i; linarith
  have hswap : (∑ i : Fin N, ∑ j : Fin N, a i j * u j) =
      -∑ i : Fin N, ∑ j : Fin N, a i j * u i := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [ha j i]; ring
  have herase : ∀ i : Fin N, (∑ j : Fin N, a i j) = ∑ j ∈ Finset.univ.erase i, a i j := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, zero_add]
  simp only [mul_sub, Finset.sum_sub_distrib, hswap, ← Finset.sum_mul, herase]
  ring

private lemma fderiv_deformedHamiltonian_eval {N : ℕ}
    {θMap : PhaseSpace N → EuclideanSpace ℝ (Fin N)} {xp : PhaseSpace N}
    (hDiff : DifferentiableAt ℝ θMap xp) (v : PhaseSpace N) :
    fderiv ℝ (deformedHamiltonian θMap) xp v =
      ∑ k : Fin N, (θMap xp).ofLp k * fderiv ℝ (fun z ↦ (θMap z).ofLp k) xp v := by
  have hd : HasFDerivAt (deformedHamiltonian θMap)
      (∑ k : Fin N, (θMap xp).ofLp k • fderiv ℝ (fun z ↦ (θMap z).ofLp k) xp) xp := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hk := hasFDerivAt_comp_ofLp hDiff k
    rw [hk.fderiv]
    refine (((hk.pow 2).const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_inv_mul])).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [hd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]

private lemma deriv_deformedHamiltonian_lam_eq {N : ℕ}
    {θFamily : ℝ → PhaseSpace N → EuclideanSpace ℝ (Fin N)} {lam : ℝ} {xp : PhaseSpace N}
    (hDiff_lam : DifferentiableAt ℝ (fun μ ↦ θFamily μ xp) lam) :
    deriv (fun μ ↦ deformedHamiltonian (θFamily μ) xp) lam =
      ∑ k : Fin N, (θFamily lam xp).ofLp k * deriv (fun μ ↦ (θFamily μ xp).ofLp k) lam := by
  have hd : HasDerivAt (fun μ ↦ deformedHamiltonian (θFamily μ) xp)
      (∑ k : Fin N, (θFamily lam xp).ofLp k * deriv (fun μ ↦ (θFamily μ xp).ofLp k) lam) lam := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk := hasDerivAt_comp_ofLp hDiff_lam k
    rw [hk.deriv]; convert (hk.pow 2).div_const 2 using 1; ring
  exact hd.deriv

/-- Canonical Poisson-bracket flow equation
$\partial_\lambda H^{[\psi^\lambda]} = \{H^{[\psi^\lambda]}, G^{[\psi]}\}$
(`main.tex` lines 244–257). -/
theorem deriv_deformedHamiltonian_lam {N : ℕ} {ψ : ℝ × ℝ → ℝ}
    (hSymm : IsSymmetricKernel ψ) (hψ : ContDiff ℝ 2 ψ)
    {θFamily : ℝ → PhaseSpace N → EuclideanSpace ℝ (Fin N)} {lam : ℝ} {xp : PhaseSpace N}
    (hSol_lam : ∀ᶠ μ in 𝓝 lam, physicalMomMap (fun u ↦ μ * ψ u) xp.1 (θFamily μ xp) = xp.2)
    (hSol_xp : ∀ᶠ z in 𝓝 xp, physicalMomMap (fun u ↦ lam * ψ u) z.1 (θFamily lam z) = z.2)
    (hDiff_lam : DifferentiableAt ℝ (fun μ ↦ θFamily μ xp) lam)
    (hDiff_xp : DifferentiableAt ℝ (θFamily lam) xp) :
    deriv (fun μ ↦ deformedHamiltonian (θFamily μ) xp) lam =
      (phaseSymplecticForm N).poissonBracket
        (deformedHamiltonian (θFamily lam)) (ttbarGenerator ψ (θFamily lam)) xp := by
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hdiff_u : ∀ v, Differentiable ℝ (fun u ↦ ψ (u, v)) := fun v ↦
    hψ_diff.comp (differentiable_id.prodMk (differentiable_const v))
  have hdiff_v : ∀ u, Differentiable ℝ (fun v ↦ ψ (u, v)) := fun u ↦
    hψ_diff.comp ((differentiable_const u).prodMk differentiable_id)
  set θ₀ := θFamily lam xp
  set J := tbaJacobianMat lam ψ xp.1 θ₀
  set B := tbaSpatialHessMat ψ xp.1 θ₀
  set D := momJacMat (θFamily lam) xp
  set X := posJacMat (θFamily lam) xp
  set P : Fin N → ℝ := fun l ↦
    ∑ m ∈ Finset.univ.erase l, partialX ψ (xp.1.ofLp l - xp.1.ofLp m) (θ₀.ofLp l - θ₀.ofLp m)
  set Y : Fin N → ℝ := fun k ↦
    ∑ m ∈ Finset.univ.erase k,
      partialTheta ψ (xp.1.ofLp k - xp.1.ofLp m) (θ₀.ofLp k - θ₀.ofLp m)
  obtain ⟨hJD, hJX⟩ := momJac_and_posJac_eqns hψ hSol_xp hDiff_xp
  have hDJ : D * J = 1 := (Matrix.mul_eq_one_comm_of_card_eq (Fin N) (Fin N) ℝ rfl).mp hJD
  have hJT : Jᵀ = J := tbaJacobianMat_transpose lam hSymm hψ xp.1 θ₀
  have hBT : Bᵀ = B := tbaSpatialHessMat_transpose hSymm hψ xp.1 θ₀
  have hDT : Dᵀ = D := by
    calc Dᵀ = Dᵀ * (J * D) := by rw [hJD, Matrix.mul_one]
      _ = (Jᵀ * D)ᵀ * D := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = D := by rw [hJT, hJD, Matrix.transpose_one, Matrix.one_mul]
  have hX_eq : X = -lam • (D * B) := by
    calc X = (D * J) * X := by rw [hDJ, Matrix.one_mul]
      _ = D * (-lam • B) := by rw [Matrix.mul_assoc, hJX]
      _ = -lam • (D * B) := Matrix.mul_smul _ _ _
  have hXD_symm : X * Dᵀ = D * Xᵀ := by
    rw [hX_eq, hDT, Matrix.transpose_smul, Matrix.transpose_mul, hBT, hDT,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [deriv_deformedHamiltonian_lam_eq hDiff_lam]
  simp_rw [deriv_theta_lam hψ hSol_lam hSol_xp hDiff_lam hDiff_xp]
  rw [poissonBracket_phaseSpace]
  have hG_fderiv : ∀ v : PhaseSpace N,
      fderiv ℝ (ttbarGenerator ψ (θFamily lam)) xp v =
        (∑ l : Fin N, P l * v.1.ofLp l) +
        (∑ k : Fin N, Y k * fderiv ℝ (fun z ↦ (θFamily lam z).ofLp k) xp v) := by
    intro v
    have hd : HasFDerivAt (ttbarGenerator ψ (θFamily lam))
        ((1 / 2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N,
          ((partialX ψ (xp.1.ofLp i - xp.1.ofLp j) (θ₀.ofLp i - θ₀.ofLp j)) •
            (((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)) -
             ((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _))) +
           (partialTheta ψ (xp.1.ofLp i - xp.1.ofLp j) (θ₀.ofLp i - θ₀.ofLp j)) •
            ((fderiv ℝ (fun z ↦ (θFamily lam z).ofLp i) xp) -
             (fderiv ℝ (fun z ↦ (θFamily lam z).ofLp j) xp)))) xp := by
      refine (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_).const_smul
        (1 / 2 : ℝ)
      refine ((hψ_diff _).hasFDerivAt.comp xp
        ((hasFDerivAt_diff_pos xp i j).prodMk (hasFDerivAt_diff_mom hDiff_xp i j))).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        add_apply, sub_apply, smul_apply, PiLp.proj_apply, ContinuousLinearMap.coe_fst',
        smul_eq_mul]
      exact fderiv_pair_real hψ_diff _ _ _ _
    rw [hd.fderiv]
    simp only [smul_apply, sum_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, Finset.sum_add_distrib, mul_add]
    congr 1
    · exact sum_antisymm_sub (fun i j ↦ by
        rw [show xp.1.ofLp i - xp.1.ofLp j = -(xp.1.ofLp j - xp.1.ofLp i) by ring,
          show θ₀.ofLp i - θ₀.ofLp j = -(θ₀.ofLp j - θ₀.ofLp i) by ring,
          partialX_neg_of_symm hSymm hdiff_u]; ring) v.1.ofLp
    · exact sum_antisymm_sub (fun i j ↦ by
        rw [show xp.1.ofLp i - xp.1.ofLp j = -(xp.1.ofLp j - xp.1.ofLp i) by ring,
          show θ₀.ofLp i - θ₀.ofLp j = -(θ₀.ofLp j - θ₀.ofLp i) by ring,
          partialTheta_neg_of_symm hSymm hdiff_v]; ring)
        (fun i ↦ fderiv ℝ (fun z ↦ (θFamily lam z).ofLp i) xp v)
  have hG_x : ∀ l : Fin N,
      fderiv ℝ (ttbarGenerator ψ (θFamily lam)) xp (EuclideanSpace.single l 1, 0) =
        P l + ∑ k : Fin N, Y k * X k l := fun l ↦ by
    rw [hG_fderiv]; simp [X, posJacMat, Matrix.of_apply, mul_comm]
  have hG_p : ∀ l : Fin N,
      fderiv ℝ (ttbarGenerator ψ (θFamily lam)) xp (0, EuclideanSpace.single l 1) =
        ∑ k : Fin N, Y k * D k l := fun l ↦ by
    rw [hG_fderiv]; simp [D, momJacMat, Matrix.of_apply, mul_comm]
  have hH_x : ∀ l : Fin N,
      fderiv ℝ (deformedHamiltonian (θFamily lam)) xp (EuclideanSpace.single l 1, 0) =
        ∑ r : Fin N, θ₀.ofLp r * X r l := fun l ↦ fderiv_deformedHamiltonian_eval hDiff_xp _
  have hH_p : ∀ l : Fin N,
      fderiv ℝ (deformedHamiltonian (θFamily lam)) xp (0, EuclideanSpace.single l 1) =
        ∑ r : Fin N, θ₀.ofLp r * D r l := fun l ↦ fderiv_deformedHamiltonian_eval hDiff_xp _
  simp_rw [hG_x, hG_p, hH_x, hH_p]
  have hinner : ∀ r k : Fin N, (∑ l : Fin N, (X r l * D k l - D r l * X k l)) = 0 := by
    intro r k
    have hentry : (X * Dᵀ) r k = (D * Xᵀ) r k := congrFun (congrFun hXD_symm r) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hentry
    rw [Finset.sum_sub_distrib, hentry, sub_self]
  have hrhs_simp :
      (∑ l : Fin N,
        ((∑ r : Fin N, θ₀.ofLp r * X r l) * (∑ k : Fin N, Y k * D k l) -
         (∑ r : Fin N, θ₀.ofLp r * D r l) * (P l + ∑ k : Fin N, Y k * X k l))) =
      (∑ r : Fin N, ∑ k : Fin N,
        θ₀.ofLp r * Y k * (∑ l : Fin N, (X r l * D k l - D r l * X k l))) -
      ∑ r : Fin N, θ₀.ofLp r * ∑ l : Fin N, D r l * P l := by
    generalize hP : P = P', hY : Y = Y'
    have hs1 :
        (∑ l : Fin N, (∑ r : Fin N, θ₀.ofLp r * X r l) * (∑ k : Fin N, Y' k * D k l)) =
        ∑ r : Fin N, ∑ k : Fin N, θ₀.ofLp r * Y' k * ∑ l : Fin N, X r l * D k l := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hs2 :
        (∑ l : Fin N,
          (∑ r : Fin N, θ₀.ofLp r * D r l) * (P' l + ∑ k : Fin N, Y' k * X k l)) =
        (∑ r : Fin N, θ₀.ofLp r * ∑ l : Fin N, D r l * P' l) +
        ∑ r : Fin N, ∑ k : Fin N, θ₀.ofLp r * Y' k * ∑ l : Fin N, D r l * X k l := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_sub_distrib, hs1, hs2, sub_add_eq_sub_sub, sub_right_comm]
    congr 1
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, Finset.sum_sub_distrib]
  rw [hrhs_simp]
  simp only [hinner, mul_zero, Finset.sum_const_zero, zero_sub]
  simp only [D, momJacMat, Matrix.of_apply, P, θ₀, mul_neg, Finset.sum_neg_distrib]

/-- Discrete bilinear current-density representation of the generalized $T\bar{T}$-flow
(`main.tex` `\label{genTTbarsummary}`):
$\partial_\lambda H^{[\psi^\lambda]} = \sum_{i, j} w(x_i - x_j, \theta_i - \theta_j)(v_j - v_i)$
where $v_i = \partial H^{[\psi^\lambda]} / \partial p_i$ is the canonical particle velocity. -/
theorem ttbar_bilinear_current_density_flow {N : ℕ} {w : ℝ × ℝ → ℝ}
    (hw_cont : ∀ θ : ℝ, Continuous (fun x ↦ w (x, θ)))
    (hw_int : ∀ θ : ℝ, Integrable (fun x ↦ w (x, θ)))
    (hw_odd : ∀ x θ : ℝ, w (-x, -θ) = -w (x, θ))
    (hw_smooth : ContDiff ℝ 2 (Function.uncurry (ttbarDeformedKernel w 1)))
    {θFamily : ℝ → PhaseSpace N → EuclideanSpace ℝ (Fin N)} {lam : ℝ} {xp : PhaseSpace N}
    (hSol_lam : ∀ᶠ μ in 𝓝 lam,
      physicalMomMap (Function.uncurry (ttbarDeformedKernel w μ)) xp.1 (θFamily μ xp) = xp.2)
    (hSol_xp : ∀ᶠ z in 𝓝 xp,
      physicalMomMap (Function.uncurry (ttbarDeformedKernel w lam)) z.1 (θFamily lam z) = z.2)
    (hDiff_lam : DifferentiableAt ℝ (fun μ ↦ θFamily μ xp) lam)
    (hDiff_xp : DifferentiableAt ℝ (θFamily lam) xp) :
    let vel : Fin N → ℝ := fun i ↦
      fderiv ℝ (deformedHamiltonian (θFamily lam)) xp (0, EuclideanSpace.single i 1)
    deriv (fun μ ↦ deformedHamiltonian (θFamily μ) xp) lam =
      ∑ i : Fin N, ∑ j : Fin N,
        w (xp.1.ofLp i - xp.1.ofLp j,
            (θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) *
          (vel j - vel i) := by
  intro vel
  set ψ := Function.uncurry (ttbarDeformedKernel w 1)
  have hscale : ∀ μ : ℝ, Function.uncurry (ttbarDeformedKernel w μ) = fun u ↦ μ * ψ u :=
    fun μ ↦ by ext ⟨x, θ⟩; simp [ψ, ttbarDeformedKernel_def]
  have hSol_lam' : ∀ᶠ μ in 𝓝 lam, physicalMomMap (fun u ↦ μ * ψ u) xp.1 (θFamily μ xp) = xp.2 := by
    simpa only [hscale] using hSol_lam
  have hSol_xp' : ∀ᶠ z in 𝓝 xp, physicalMomMap (fun u ↦ lam * ψ u) z.1 (θFamily lam z) = z.2 := by
    simpa only [hscale] using hSol_xp
  have hflow : deriv (fun μ ↦ deformedHamiltonian (θFamily μ) xp) lam =
      -∑ i : Fin N, vel i * ∑ j ∈ Finset.univ.erase i,
        partialX ψ (xp.1.ofLp i - xp.1.ofLp j)
          ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) := by
    rw [deriv_deformedHamiltonian_lam_eq hDiff_lam]
    simp_rw [deriv_theta_lam hw_smooth hSol_lam' hSol_xp' hDiff_lam hDiff_xp]
    have hvel : ∀ j : Fin N,
        ∑ k : Fin N, (θFamily lam xp).ofLp k *
          fderiv ℝ (fun z ↦ (θFamily lam z).ofLp k) xp (0, EuclideanSpace.single j 1) = vel j :=
      fun j ↦ (fderiv_deformedHamiltonian_eval hDiff_xp (0, EuclideanSpace.single j 1)).symm
    simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hswap2 :
        (∑ x : Fin N, ∑ i ∈ Finset.univ.erase j,
          (θFamily lam xp).ofLp x *
            (fderiv ℝ (fun z ↦ (θFamily lam z).ofLp x) xp (0, EuclideanSpace.single j 1) *
              partialX ψ (xp.1.ofLp j - xp.1.ofLp i)
                ((θFamily lam xp).ofLp j - (θFamily lam xp).ofLp i))) =
        ∑ i ∈ Finset.univ.erase j,
          (∑ x : Fin N, (θFamily lam xp).ofLp x *
            fderiv ℝ (fun z ↦ (θFamily lam z).ofLp x) xp (0, EuclideanSpace.single j 1)) *
            partialX ψ (xp.1.ofLp j - xp.1.ofLp i)
              ((θFamily lam xp).ofLp j - (θFamily lam xp).ofLp i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hswap2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hvel j]
  rw [hflow]
  have hpx : ∀ i j : Fin N,
      partialX ψ (xp.1.ofLp i - xp.1.ofLp j)
        ((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) =
      2 * w (xp.1.ofLp i - xp.1.ofLp j,
        (θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) := fun i j ↦ by
    simpa [ψ] using partialX_ttbarDeformedKernel (hw_cont _) (hw_int _) 1
      (xp.1.ofLp i - xp.1.ofLp j)
  have hanti := sum_antisymm_sub (a := fun i j ↦
    2 * w (xp.1.ofLp i - xp.1.ofLp j, (θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j))
    (fun i j ↦ by
      rw [show xp.1.ofLp j - xp.1.ofLp i = -(xp.1.ofLp i - xp.1.ofLp j) by ring,
        show (θFamily lam xp).ofLp j - (θFamily lam xp).ofLp i =
          -((θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) by ring, hw_odd]; ring) vel
  simp_rw [hpx]
  have hmul2 : (∑ i : Fin N, ∑ j : Fin N,
      w (xp.1.ofLp i - xp.1.ofLp j, (θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j) *
        (vel j - vel i)) =
      -((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        (2 * w (xp.1.ofLp i - xp.1.ofLp j,
          (θFamily lam xp).ofLp i - (θFamily lam xp).ofLp j)) * (vel i - vel j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul2, hanti]
  simp only [mul_comm (vel _)]

end

end Papers.arxiv_2311_06369
