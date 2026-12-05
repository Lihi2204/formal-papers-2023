module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, Fabián Ramírez, Emilio
   Porcu, "Hybrid Parametric Classes of Isotropic Covariance Functions for Spatial Random
   Fields", arXiv:2301.05602, https://arxiv.org/abs/2301.05602. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05602.Basic
public import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Instances.Matrix

/-!
# Conclusions and Perspectives: Multivariate and Spherical Hybrid Covariance Models

This module formalizes Section 5 of Alegría, Ramírez,
and Porcu (`arXiv:2301.05602`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Multivariate positive-definite bridges**: equivalence between
   `ProbabilityTheory.IsCovarianceKernel` on `E × Fin p`, `Matrix.PosSemidef` on `E × Fin p`,
   and Hermitian symmetry `Φ (-h) = (Φ h)ᵀ` plus finite multivariate quadratic forms.
2. **Multivariate hybrid covariance models** (`\label{expresion1}`, Proposition 4 of
   Porcu & Zastavnyi 2011): `hybridMatrixProfile` and `hybridMatrixKernel`, continuity,
   Bochner matrix-integral identification, scalar reduction, multivariate covariance-kernel
   validity via `Matrix.PosSemidef.hadamard`, canonical multivariate `gaussianProcessLaw`
   realization, and a non-trivial `p = 2` coupled Gaussian process witness.
3. **Hybrid covariance models on spheres** (`\widetilde{\beta}_\ell`): geodesic distance
   `geodesicDist` on `Metric.sphere (0 : E) 1`, Schoenberg's spherical power-series sufficiency
   via `TauCeti.continuous_and_posSemidef_powerSeriesKernel`, the piecewise hybrid coefficient
   sequence `hybridSphericalCoeff`, continuity and covariance-kernel validity of
   `hybridSphericalKernel`, and a concrete `S²` witness.

## Main declarations

* `Papers.arxiv_2301_05602.IsMatrixPositiveDefiniteSub`,
  `Papers.arxiv_2301_05602.isMatrixPositiveDefiniteSub_iff_posSemidef`,
  `Papers.arxiv_2301_05602.isMatrixPositiveDefiniteSub_iff_forall_sum_nonneg`.
* `Papers.arxiv_2301_05602.hybridMatrixProfile`,
  `Papers.arxiv_2301_05602.hybridMatrixKernel`,
  `Papers.arxiv_2301_05602.continuous_hybridMatrixKernel`,
  `Papers.arxiv_2301_05602.isMatrixPositiveDefiniteSub_hybridMatrixKernel`,
  `Papers.arxiv_2301_05602.isCovarianceKernel_hybridMatrixKernel`,
  `Papers.arxiv_2301_05602.hybridMatrixProfile_eq_bochnerIntegral`,
  `Papers.arxiv_2301_05602.hybridMatrixGaussianLaw`,
  `Papers.arxiv_2301_05602.bivariateWitnessG₁_def`,
  `Papers.arxiv_2301_05602.bivariateWitnessG₂_def`,
  `Papers.arxiv_2301_05602.exists_bivariateHybridGaussianProcess`.
* `Papers.arxiv_2301_05602.geodesicDist`,
  `Papers.arxiv_2301_05602.sphericalPowerProfile`,
  `Papers.arxiv_2301_05602.sphericalPowerKernel`,
  `Papers.arxiv_2301_05602.continuous_sphericalPowerKernel`,
  `Papers.arxiv_2301_05602.isCovarianceKernel_sphericalPowerKernel`,
  `Papers.arxiv_2301_05602.hybridSphericalCoeff`,
  `Papers.arxiv_2301_05602.hybridSphericalProfile`,
  `Papers.arxiv_2301_05602.hybridSphericalKernel`,
  `Papers.arxiv_2301_05602.continuous_hybridSphericalKernel`,
  `Papers.arxiv_2301_05602.isCovarianceKernel_hybridSphericalKernel`,
  `Papers.arxiv_2301_05602.sphereHybridGaussianLaw`,
  `Papers.arxiv_2301_05602.exists_sphereTwoHybridGaussianProcess`.

## Source correspondence

* `ARP2022-updated.tex`, Section 5, lines 666–688:
  - Subsection *Multivariate Hybrid Covariance Models* and Equation `(\ref{expresion1})`,
    lines 675–682.
  - Subsection *Hybrid Covariance Models on Spheres* and sequence `\widetilde{\beta}_\ell`,
    lines 685–687.

## Formalization Notes

None for Section 5.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2301_05602

/-! ### 1. Kernel and Matrix-Valued Positive-Definite Bridges -/

section MultivariateBridges

/-- Equivalence between `ProbabilityTheory.IsCovarianceKernel K` and `Matrix.PosSemidef K` on any
index type `T`. -/
theorem isCovarianceKernel_iff_posSemidef {T : Type*} {K : T → T → ℝ} :
    IsCovarianceKernel K ↔ Matrix.PosSemidef K := by
  rw [isCovarianceKernel_iff]
  refine ⟨fun hK ↦ TauCeti.posSemidef_of_support_posSemidef K ?_ fun x ↦ hK x.support,
    fun hK I ↦ hK.submatrix Subtype.val⟩
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  have hcov : IsCovarianceKernel K := isCovarianceKernel_iff.mpr hK
  simpa using hcov.symm j i

/-- A matrix-valued translation-invariant kernel `Φ : E → Matrix (Fin p) (Fin p) ℝ` is
positive semidefinite if the scalar kernel `((x, i), (y, j)) ↦ Φ (x - y) i j` on `E × Fin p`
is a `ProbabilityTheory.IsCovarianceKernel`. -/
def IsMatrixPositiveDefiniteSub {E : Type*} [AddCommGroup E] {p : ℕ}
    (Φ : E → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  IsCovarianceKernel (fun a b : E × Fin p ↦ Φ (a.1 - b.1) a.2 b.2)

/-- Unfolding lemma for `IsMatrixPositiveDefiniteSub`. -/
theorem isMatrixPositiveDefiniteSub_def {E : Type*} [AddCommGroup E] {p : ℕ}
    (Φ : E → Matrix (Fin p) (Fin p) ℝ) :
    IsMatrixPositiveDefiniteSub Φ =
      IsCovarianceKernel (fun a b : E × Fin p ↦ Φ (a.1 - b.1) a.2 b.2) := by rfl

/-- Characterization of `IsMatrixPositiveDefiniteSub` via `IsCovarianceKernel`. -/
@[simp, grind =]
theorem isMatrixPositiveDefiniteSub_iff_isCovarianceKernel {E : Type*} [AddCommGroup E] {p : ℕ}
    (Φ : E → Matrix (Fin p) (Fin p) ℝ) :
    IsMatrixPositiveDefiniteSub Φ ↔
      IsCovarianceKernel (fun a b : E × Fin p ↦ Φ (a.1 - b.1) a.2 b.2) := Iff.rfl

/-- Characterization of `IsMatrixPositiveDefiniteSub` via `Matrix.PosSemidef` on `E × Fin p`. -/
theorem isMatrixPositiveDefiniteSub_iff_posSemidef {E : Type*} [AddCommGroup E] {p : ℕ}
    (Φ : E → Matrix (Fin p) (Fin p) ℝ) :
    IsMatrixPositiveDefiniteSub Φ ↔
      Matrix.PosSemidef (fun a b : E × Fin p ↦ Φ (a.1 - b.1) a.2 b.2) :=
  (isMatrixPositiveDefiniteSub_iff_isCovarianceKernel Φ).trans isCovarianceKernel_iff_posSemidef

/-- Equivalence between `IsMatrixPositiveDefiniteSub Φ`, cross-covariance symmetry
`Φ (-h) = (Φ h)ᵀ`, and nonnegativity of all finite multivariate quadratic forms. -/
theorem isMatrixPositiveDefiniteSub_iff_forall_sum_nonneg {E : Type*} [AddCommGroup E] {p : ℕ}
    (Φ : E → Matrix (Fin p) (Fin p) ℝ) :
    IsMatrixPositiveDefiniteSub Φ ↔
      (∀ h : E, Φ (-h) = (Φ h)ᵀ) ∧
        ∀ (n : ℕ) (s : Fin n → E) (c : Fin n → Fin p → ℝ),
          0 ≤ ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin p, ∑ j : Fin p,
            c a i * c b j * Φ (s a - s b) i j := by
  rw [isMatrixPositiveDefiniteSub_iff_posSemidef, TauCeti.posSemidef_iff_finite_sum]
  constructor
  · rintro ⟨hsymm, hpos⟩
    refine ⟨fun h ↦ ?_, fun n s c ↦ ?_⟩
    · ext i j
      have hij := hsymm (0, i) (h, j)
      simpa using hij
    · have hquad := hpos (fun q : Fin n × Fin p ↦ (s q.1, q.2))
        (fun q : Fin n × Fin p ↦ c q.1 q.2)
      refine hquad.trans_eq ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [star_trivial]; ring
  · rintro ⟨hsymm, hpos⟩
    refine ⟨fun a b ↦ ?_, fun {ι : Type} _ v x ↦ ?_⟩
    · have h := congrFun (congrFun (hsymm (a.1 - b.1)) b.2) a.2
      simp only [neg_sub, Matrix.transpose_apply, star_trivial] at h ⊢
      exact h.symm
    · classical
      let m : ℕ := Fintype.card ι
      let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
      let s : Fin m → E := fun a ↦ (v (e a)).1
      let c : Fin m → Fin p → ℝ := fun a i ↦ if i = (v (e a)).2 then x (e a) else 0
      refine (hpos m s c).trans_eq ?_
      have hcollapse : (∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin p, ∑ j : Fin p,
          c a i * c b j * Φ (s a - s b) i j) =
          ∑ a : Fin m, ∑ b : Fin m,
            star (x (e a)) * Φ ((v (e a)).1 - (v (e b)).1) (v (e a)).2 (v (e b)).2 * x (e b) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hinner : (∑ i : Fin p, ∑ j : Fin p, c a i * c b j * Φ (s a - s b) i j) =
            c a (v (e a)).2 * c b (v (e b)).2 * Φ (s a - s b) (v (e a)).2 (v (e b)).2 := by
          rw [Finset.sum_eq_single (v (e a)).2]
          · rw [Finset.sum_eq_single (v (e b)).2]
            · intro j _ hj; simp [c, hj]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [c, hi]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hinner]
        simp only [c, s, ite_true, star_trivial]
        ring
      rw [hcollapse]
      refine Fintype.sum_equiv e _
        (fun i ↦ ∑ j : ι, star (x i) * Φ ((v i).1 - (v j).1) (v i).2 (v j).2 * x j) fun a ↦ ?_
      exact Fintype.sum_equiv e _
        (fun j ↦ star (x (e a)) * Φ ((v (e a)).1 - (v j).1) (v (e a)).2 (v j).2 * x j)
        fun _ ↦ rfl

end MultivariateBridges

/-! ### 2. Multivariate Hybrid Covariance Models -/

section MultivariateHybrid

/-- Radial multivariate hybrid covariance profile:
`Φ̃(r)_{i,j} = ω₁ ∫_{0}^{ξ₁} exp(-u r²) G₁(u)_{i,j} du + ω₂ ∫_{ξ₂}^{∞} exp(-u r²) G₂(u)_{i,j} du`.
-/
def hybridMatrixProfile {p : ℕ} (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ) (r : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    (ω₁ * ∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) * G₁ u i j) +
      (ω₂ * ∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * G₂ u i j)

/-- Unfolding lemma for `hybridMatrixProfile`. -/
theorem hybridMatrixProfile_def {p : ℕ} (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ) (r : ℝ) :
    hybridMatrixProfile ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ r = Matrix.of fun i j ↦
      (ω₁ * ∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) * G₁ u i j) +
        (ω₂ * ∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * G₂ u i j) := by rfl

/-- Entrywise evaluation of `hybridMatrixProfile`. -/
@[simp, grind =]
theorem hybridMatrixProfile_apply {p : ℕ} (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ) (r : ℝ) (i j : Fin p) :
    hybridMatrixProfile ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ r i j =
      (ω₁ * ∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) * G₁ u i j) +
        (ω₂ * ∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * G₂ u i j) := by rfl

/-- Symmetry of `hybridMatrixProfile` under sign reversal of the radial argument. -/
@[simp, grind =]
theorem hybridMatrixProfile_neg {p : ℕ} (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ) (r : ℝ) :
    hybridMatrixProfile ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ (-r) =
      hybridMatrixProfile ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ r := by
  ext i j
  simp only [hybridMatrixProfile_apply, neg_sq]

/-- Value of `hybridMatrixProfile` at `r = 0`. -/
theorem hybridMatrixProfile_zero {p : ℕ} (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ) :
    hybridMatrixProfile ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ 0 = Matrix.of fun i j ↦
      (ω₁ * ∫ u in Ioc 0 ξ₁, G₁ u i j) + (ω₂ * ∫ u in Ioi ξ₂, G₂ u i j) := by
  ext i j
  simp [hybridMatrixProfile_apply]

/-- When `G₁ u` and `G₂ u` are symmetric matrices on their respective integration domains,
`hybridMatrixProfile ... r` is a symmetric matrix. -/
theorem hybridMatrixProfile_transpose {p : ℕ} (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (hG₁ : ∀ u ∈ Ioc 0 ξ₁, (G₁ u)ᵀ = G₁ u)
    (hG₂ : ∀ u ∈ Ioi ξ₂, (G₂ u)ᵀ = G₂ u) (r : ℝ) :
    (hybridMatrixProfile ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ r)ᵀ =
      hybridMatrixProfile ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ r := by
  ext i j
  simp only [Matrix.transpose_apply, hybridMatrixProfile_apply]
  have h1 : (∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) * G₁ u j i) =
      ∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) * G₁ u i j :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      rw [← Matrix.transpose_apply (G₁ u) i j, hG₁ u hu]
  have h2 : (∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * G₂ u j i) =
      ∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * G₂ u i j :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [← Matrix.transpose_apply (G₂ u) i j, hG₂ u hu]
  rw [h1, h2]

private lemma integrableOn_exp_mul_of_mem {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_nn : ∀ u ∈ s, 0 ≤ u) {g : ℝ → ℝ} (hg : IntegrableOn g s) (r : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u * r ^ 2) * g u) s := by
  refine hg.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hs_meas] with u hu
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [hs_nn u hu, sq_nonneg r]))

private lemma continuous_setIntegral_exp_mul {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_nn : ∀ u ∈ s, 0 ≤ u) {g : ℝ → ℝ} (hg : IntegrableOn g s) :
    Continuous (fun r : ℝ ↦ ∫ u in s, Real.exp (-u * r ^ 2) * g u) := by
  refine continuous_of_dominated (bound := fun u ↦ ‖g u‖) ?_ ?_ hg.norm ?_
  · exact fun r ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable
  · intro r
    filter_upwards [ae_restrict_mem hs_meas] with u hu
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hs_nn u hu, sq_nonneg r]))
  · exact Eventually.of_forall fun u ↦ by fun_prop

open scoped Matrix.Norms.Frobenius in
/-- Bochner matrix-integral identification for `hybridMatrixProfile` under the Frobenius norm. -/
theorem hybridMatrixProfile_eq_bochnerIntegral {p : ℕ} (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (hξ₂ : 0 ≤ ξ₂) (G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (hint₁ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₁ u i j) (Ioc 0 ξ₁))
    (hint₂ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₂ u i j) (Ioi ξ₂)) (r : ℝ) :
    hybridMatrixProfile ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ r =
      ω₁ • (∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) • G₁ u) +
        ω₂ • (∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) • G₂ u) := by
  let _ : ENormedAddCommMonoid (Matrix (Fin p) (Fin p) ℝ) :=
    @NormedAddCommGroup.toENormedAddCommMonoid (Matrix (Fin p) (Fin p) ℝ)
      Matrix.frobeniusNormedAddCommGroup
  have h_int : ∀ {s : Set ℝ} (hs_meas : MeasurableSet s) (hs_nn : ∀ u ∈ s, 0 ≤ u)
      {G : ℝ → Matrix (Fin p) (Fin p) ℝ},
      (∀ i j : Fin p, IntegrableOn (fun u ↦ G u i j) s) →
      IntegrableOn (fun u ↦ Real.exp (-u * r ^ 2) • G u) s := by
    intro s hs_meas hs_nn G hG
    have hcomp : ∀ i j : Fin p,
        IntegrableOn (fun u ↦ (Real.exp (-u * r ^ 2) * G u i j) • Matrix.single i j (1 : ℝ)) s :=
      fun i j ↦
        ((integrableOn_exp_mul_of_mem hs_meas hs_nn (hG i j) r).smul_const
          (Matrix.single i j (1 : ℝ)))
    have hsum_int : IntegrableOn
        (fun u ↦ ∑ i : Fin p, ∑ j : Fin p,
          (Real.exp (-u * r ^ 2) * G u i j) • Matrix.single i j (1 : ℝ)) s :=
      MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hcomp i j
    refine hsum_int.congr_fun (fun u _ ↦ ?_) hs_meas
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a (fun c _ hc ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hc])
      (fun h ↦ absurd (Finset.mem_univ a) h)]
    rw [Finset.sum_eq_single b (fun d _ hd ↦ by simp [hd])
      (fun h ↦ absurd (Finset.mem_univ b) h)]
    simp
  have h_eval : ∀ {s : Set ℝ} {f : ℝ → Matrix (Fin p) (Fin p) ℝ} (hf : IntegrableOn f s)
      (i j : Fin p), (∫ u in s, f u) i j = ∫ u in s, f u i j := by
    intro s f hf i j
    let L : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1 fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j
    exact (L.integral_comp_comm hf).symm
  have h1 := h_int measurableSet_Ioc (fun _ hu ↦ hu.1.le) hint₁
  have h2 := h_int measurableSet_Ioi (fun _ hu ↦ hξ₂.trans hu.le) hint₂
  ext i j
  simp only [hybridMatrixProfile_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h_eval h1 i j, h_eval h2 i j]
  rfl

/-- Isotropic multivariate hybrid covariance kernel `Φ̃(‖h‖)` on any normed group `E`. -/
def hybridMatrixKernel {E : Type*} [NormedAddCommGroup E] {p : ℕ} (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ) (h : E) : Matrix (Fin p) (Fin p) ℝ :=
  hybridMatrixProfile ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ ‖h‖

/-- Unfolding lemma for `hybridMatrixKernel`. -/
theorem hybridMatrixKernel_def {E : Type*} [NormedAddCommGroup E] {p : ℕ} (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ) (h : E) :
    hybridMatrixKernel ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ h =
      hybridMatrixProfile ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ ‖h‖ := by rfl

/-- Identification of `hybridMatrixKernel` with `hybridMatrixProfile` evaluated at `‖h‖`. -/
@[simp, grind =]
theorem hybridMatrixKernel_eq_profile {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ) (h : E) :
    hybridMatrixKernel ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ h =
      hybridMatrixProfile ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ ‖h‖ := by rfl

/-- Sign symmetry of `hybridMatrixKernel`. -/
theorem hybridMatrixKernel_neg {E : Type*} [NormedAddCommGroup E] {p : ℕ} (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ) (h : E) :
    hybridMatrixKernel ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ (-h) =
      hybridMatrixKernel ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ h := by
  simp [norm_neg]

/-- Continuity of `hybridMatrixProfile` on `ℝ` under entrywise integrability of `G₁` on
`(0, ξ₁]` and `G₂` on `(ξ₂, ∞)`. -/
theorem continuous_hybridMatrixProfile {p : ℕ} (ω₁ ω₂ ξ₁ : ℝ) {ξ₂ : ℝ} (hξ₂ : 0 ≤ ξ₂)
    {G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hint₁ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₁ u i j) (Ioc 0 ξ₁))
    (hint₂ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₂ u i j) (Ioi ξ₂)) :
    Continuous (hybridMatrixProfile ω₁ ω₂ ξ₁ ξ₂ G₁ G₂) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [hybridMatrixProfile_apply]
  exact (continuous_const.mul
    (continuous_setIntegral_exp_mul measurableSet_Ioc (fun _ hu ↦ hu.1.le) (hint₁ i j))).add
    (continuous_const.mul
      (continuous_setIntegral_exp_mul measurableSet_Ioi (fun _ hu ↦ hξ₂.trans hu.le) (hint₂ i j)))

/-- Continuity of `hybridMatrixKernel` on any normed group `E`. -/
theorem continuous_hybridMatrixKernel {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (ω₁ ω₂ ξ₁ : ℝ) {ξ₂ : ℝ} (hξ₂ : 0 ≤ ξ₂) {G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hint₁ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₁ u i j) (Ioc 0 ξ₁))
    (hint₂ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₂ u i j) (Ioi ξ₂)) :
    Continuous (hybridMatrixKernel ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ : E → Matrix (Fin p) (Fin p) ℝ) :=
  (continuous_hybridMatrixProfile ω₁ ω₂ ξ₁ hξ₂ hint₁ hint₂).comp continuous_norm

/-- Single-component matrix Gaussian mixture validity (Porcu & Zastavnyi 2011):
if `s ⊆ [0, ∞)` is measurable, `G u` is positive semidefinite for `u ∈ s`, and each entry
`u ↦ G u i j` is integrable on `s`, then `h ↦ (∫ u in s, exp (-u * ‖h‖^2) * G u i j)_{i, j}`
is matrix positive semidefinite on any real inner-product space `E`. -/
theorem isCovarianceKernel_matrixGaussianMixture {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_nn : ∀ u ∈ s, 0 ≤ u) {G : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hG : ∀ u ∈ s, (G u).PosSemidef)
    (hint : ∀ i j : Fin p, IntegrableOn (fun u ↦ G u i j) s) :
    IsCovarianceKernel (fun a b : E × Fin p ↦
      ∫ u in s, Real.exp (-u * ‖a.1 - b.1‖ ^ 2) * G u a.2 b.2) := by
  rw [isCovarianceKernel_iff]
  intro I
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    refine setIntegral_congr_fun hs_meas fun u hu ↦ ?_
    rw [norm_sub_rev, ← (hG u hu).isHermitian.apply b.1.2 a.1.2]
    simp
  · have hterm_int : ∀ a b : I, IntegrableOn
        (fun u : ℝ ↦ v a * v b * (Real.exp (-u * ‖a.1.1 - b.1.1‖ ^ 2) * G u a.1.2 b.1.2)) s :=
      fun a b ↦ (integrableOn_exp_mul_of_mem hs_meas hs_nn (hint a.1.2 b.1.2)
        ‖a.1.1 - b.1.1‖).const_mul (v a * v b)
    have hsum_eq : star v ⬝ᵥ ((Matrix.of fun a b : I ↦
          ∫ u in s, Real.exp (-u * ‖a.1.1 - b.1.1‖ ^ 2) * G u a.1.2 b.1.2) *ᵥ v) =
        ∫ u in s, ∑ a : I, ∑ b : I,
          v a * v b * (Real.exp (-u * ‖a.1.1 - b.1.1‖ ^ 2) * G u a.1.2 b.1.2) := by
      have hdot : star v ⬝ᵥ ((Matrix.of fun a b : I ↦
            ∫ u in s, Real.exp (-u * ‖a.1.1 - b.1.1‖ ^ 2) * G u a.1.2 b.1.2) *ᵥ v) =
          ∑ a : I, ∑ b : I, v a * v b *
            (∫ u in s, Real.exp (-u * ‖a.1.1 - b.1.1‖ ^ 2) * G u a.1.2 b.1.2) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hdot]
      have hinner : ∀ a : I, (∑ b : I, v a * v b *
            (∫ u in s, Real.exp (-u * ‖a.1.1 - b.1.1‖ ^ 2) * G u a.1.2 b.1.2)) =
          ∫ u in s, ∑ b : I, v a * v b *
            (Real.exp (-u * ‖a.1.1 - b.1.1‖ ^ 2) * G u a.1.2 b.1.2) := fun a ↦ by
        rw [MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦ hterm_int a b]
        refine Finset.sum_congr rfl fun b _ ↦ (integral_const_mul _ _).symm
      simp_rw [hinner]
      exact (MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦ hterm_int a b).symm
    rw [hsum_eq]
    refine setIntegral_nonneg hs_meas fun u hu ↦ ?_
    have hgauss : Matrix.PosSemidef (fun x y : E ↦ Real.exp (-u * ‖x - y‖ ^ 2)) := by
      have hraw := TauCeti.posSemidef_real_exp_neg_mul_norm_sub_rpow
        (V := E) (β := 2) zero_lt_two le_rfl (hs_nn u hu)
      simpa only [Real.rpow_two, neg_mul] using hraw
    have hA : (Matrix.of fun a b : I ↦ Real.exp (-u * ‖a.1.1 - b.1.1‖ ^ 2)).PosSemidef :=
      hgauss.submatrix (fun a : I ↦ a.1.1)
    have hB : (Matrix.of fun a b : I ↦ G u a.1.2 b.1.2).PosSemidef :=
      (hG u hu).submatrix (fun a : I ↦ a.1.2)
    have hdot := (hA.hadamard hB).dotProduct_mulVec_nonneg v
    refine hdot.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Matrix.of_apply, Pi.star_apply,
      star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Multivariate Hybrid Gaussian Mixture Validity** (Proposition 4 of Porcu & Zastavnyi 2011):
if `ω₁, ω₂ ≥ 0`, `ξ₂ ≥ 0`, `G₁ u` is positive semidefinite on `(0, ξ₁]`, `G₂ u` is positive
semidefinite on `(ξ₂, ∞)`, and entries are integrable on their respective domains, then
`hybridMatrixKernel ω₁ ω₂ ξ₁ ξ₂ G₁ G₂` induces a valid `IsCovarianceKernel` on `E × Fin p`
for every real inner-product space `E`. -/
theorem isCovarianceKernel_hybridMatrixKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (ξ₁ : ℝ) {ξ₂ : ℝ} (hξ₂ : 0 ≤ ξ₂) {G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hG₁ : ∀ u ∈ Ioc 0 ξ₁, (G₁ u).PosSemidef)
    (hG₂ : ∀ u ∈ Ioi ξ₂, (G₂ u).PosSemidef)
    (hint₁ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₁ u i j) (Ioc 0 ξ₁))
    (hint₂ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₂ u i j) (Ioi ξ₂)) :
    IsCovarianceKernel (fun a b : E × Fin p ↦
      hybridMatrixKernel ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ (a.1 - b.1) a.2 b.2) := by
  have h1 := (isCovarianceKernel_matrixGaussianMixture (E := E) measurableSet_Ioc
    (fun _ hu ↦ hu.1.le) hG₁ hint₁).smul hω₁
  have h2 := (isCovarianceKernel_matrixGaussianMixture (E := E) measurableSet_Ioi
    (fun _ hu ↦ hξ₂.trans hu.le) hG₂ hint₂).smul hω₂
  simpa [hybridMatrixKernel_eq_profile, hybridMatrixProfile_apply] using h1.add h2

/-- `IsMatrixPositiveDefiniteSub` formulation of multivariate hybrid covariance validity. -/
theorem isMatrixPositiveDefiniteSub_hybridMatrixKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (ξ₁ : ℝ) {ξ₂ : ℝ} (hξ₂ : 0 ≤ ξ₂) {G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hG₁ : ∀ u ∈ Ioc 0 ξ₁, (G₁ u).PosSemidef)
    (hG₂ : ∀ u ∈ Ioi ξ₂, (G₂ u).PosSemidef)
    (hint₁ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₁ u i j) (Ioc 0 ξ₁))
    (hint₂ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₂ u i j) (Ioi ξ₂)) :
    IsMatrixPositiveDefiniteSub
      (hybridMatrixKernel ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ : E → Matrix (Fin p) (Fin p) ℝ) :=
  isCovarianceKernel_hybridMatrixKernel hω₁ hω₂ ξ₁ hξ₂ hG₁ hG₂ hint₁ hint₂

/-- Scalar specialization (`p = 1`): `hybridMatrixProfile` reduces entrywise to
`gaussianMixtureProfile` for a piecewise mixing function when `ξ₁ = ξ₂ = ξ ≥ 0`. -/
theorem hybridMatrixProfile_finOne_eq_gaussianMixtureProfile {ω₁ ω₂ ξ : ℝ} (hξ : 0 ≤ ξ)
    (g₁ g₂ : ℝ → ℝ) (hg₁ : IntegrableOn g₁ (Ioc 0 ξ)) (hg₂ : IntegrableOn g₂ (Ioi ξ)) (r : ℝ) :
    hybridMatrixProfile ω₁ ω₂ ξ ξ (fun u ↦ Matrix.of fun (_ _ : Fin 1) ↦ g₁ u)
        (fun u ↦ Matrix.of fun (_ _ : Fin 1) ↦ g₂ u) r 0 0 =
      gaussianMixtureProfile
        (fun u ↦ (if u ≤ ξ then ω₁ * g₁ u else 0) + (if ξ < u then ω₂ * g₂ u else 0)) r := by
  have hint_left : IntegrableOn (fun u : ℝ ↦ Real.exp (-u * r ^ 2) * (ω₁ * g₁ u)) (Ioc 0 ξ) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_mul_of_mem measurableSet_Ioc (fun _ hu ↦ hu.1.le) hg₁ r).const_mul ω₁)
      (fun u _ ↦ by simp; ring) measurableSet_Ioc
  have hint_right : IntegrableOn (fun u : ℝ ↦ Real.exp (-u * r ^ 2) * (ω₂ * g₂ u)) (Ioi ξ) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_mul_of_mem measurableSet_Ioi (fun _ hu ↦ hξ.trans hu.le) hg₂ r).const_mul
        ω₂)
      (fun u _ ↦ by simp; ring) measurableSet_Ioi
  have hzero1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u * r ^ 2) * (if u ≤ ξ then ω₁ * g₁ u else 0))
      (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hξ]
    refine IntegrableOn.union ?_ ?_
    · exact hint_left.congr_fun (fun u hu ↦ by simp [hu.2]) measurableSet_Ioc
    · exact integrableOn_zero.congr_fun (fun u (hu : ξ < u) ↦ by
        simp [not_le.mpr hu]) measurableSet_Ioi
  have hzero2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u * r ^ 2) * (if ξ < u then ω₂ * g₂ u else 0))
      (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hξ]
    refine IntegrableOn.union ?_ ?_
    · exact integrableOn_zero.congr_fun (fun u hu ↦ by
        simp [not_lt.mpr hu.2]) measurableSet_Ioc
    · exact hint_right.congr_fun (fun u (hu : ξ < u) ↦ by simp [hu]) measurableSet_Ioi
  rw [hybridMatrixProfile_apply, gaussianMixtureProfile_def]
  have heq : (fun u : ℝ ↦ Real.exp (-u * r ^ 2) *
        ((if u ≤ ξ then ω₁ * g₁ u else 0) + (if ξ < u then ω₂ * g₂ u else 0))) =
      fun u ↦ Real.exp (-u * r ^ 2) * (if u ≤ ξ then ω₁ * g₁ u else 0) +
        Real.exp (-u * r ^ 2) * (if ξ < u then ω₂ * g₂ u else 0) :=
    funext fun u ↦ by ring
  rw [heq, MeasureTheory.integral_add hzero1 hzero2]
  have hleft : ∫ u in Ioi (0 : ℝ), Real.exp (-u * r ^ 2) * (if u ≤ ξ then ω₁ * g₁ u else 0) =
      ω₁ * ∫ u in Ioc 0 ξ, Real.exp (-u * r ^ 2) * g₁ u := by
    rw [← Ioc_union_Ioi_eq_Ioi hξ, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hzero1.mono_set Ioc_subset_Ioi_self) (hzero1.mono_set (Ioi_subset_Ioi hξ))]
    have h1 : ∫ u in Ioc 0 ξ, Real.exp (-u * r ^ 2) * (if u ≤ ξ then ω₁ * g₁ u else 0) =
        ω₁ * ∫ u in Ioc 0 ξ, Real.exp (-u * r ^ 2) * g₁ u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      simp [hu.2]; ring
    have h2 : ∫ u in Ioi ξ, Real.exp (-u * r ^ 2) * (if u ≤ ξ then ω₁ * g₁ u else 0) = 0 := by
      rw [setIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioi
        fun u (hu : ξ < u) ↦ by simp [not_le.mpr hu], integral_zero]
    rw [h1, h2, add_zero]
  have hright : ∫ u in Ioi (0 : ℝ), Real.exp (-u * r ^ 2) * (if ξ < u then ω₂ * g₂ u else 0) =
      ω₂ * ∫ u in Ioi ξ, Real.exp (-u * r ^ 2) * g₂ u := by
    rw [← Ioc_union_Ioi_eq_Ioi hξ, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hzero2.mono_set Ioc_subset_Ioi_self) (hzero2.mono_set (Ioi_subset_Ioi hξ))]
    have h1 : ∫ u in Ioc 0 ξ, Real.exp (-u * r ^ 2) * (if ξ < u then ω₂ * g₂ u else 0) = 0 := by
      rw [setIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioc
        fun u hu ↦ by simp [not_lt.mpr hu.2], integral_zero]
    have h2 : ∫ u in Ioi ξ, Real.exp (-u * r ^ 2) * (if ξ < u then ω₂ * g₂ u else 0) =
        ω₂ * ∫ u in Ioi ξ, Real.exp (-u * r ^ 2) * g₂ u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : ξ < u) ↦ ?_
      simp [hu]; ring
    rw [h1, h2, zero_add]
  simp only [Matrix.of_apply]
  rw [hleft, hright]

/-- Canonical probability measure for a centered multivariate Gaussian random field on `E × Fin p`
with hybrid covariance `hybridMatrixKernel ω₁ ω₂ ξ₁ ξ₂ G₁ G₂`. -/
def hybridMatrixGaussianLaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℕ}
    (m : E → Fin p → ℝ) {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (ξ₁ : ℝ) {ξ₂ : ℝ} (hξ₂ : 0 ≤ ξ₂) {G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hG₁ : ∀ u ∈ Ioc 0 ξ₁, (G₁ u).PosSemidef)
    (hG₂ : ∀ u ∈ Ioi ξ₂, (G₂ u).PosSemidef)
    (hint₁ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₁ u i j) (Ioc 0 ξ₁))
    (hint₂ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₂ u i j) (Ioi ξ₂)) :
    Measure ((E × Fin p) → ℝ) :=
  gaussianProcessLaw (Function.uncurry m)
    (fun a b : E × Fin p ↦ hybridMatrixKernel ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ (a.1 - b.1) a.2 b.2)
    (isCovarianceKernel_hybridMatrixKernel hω₁ hω₂ ξ₁ hξ₂ hG₁ hG₂ hint₁ hint₂)

/-- Unfolding lemma for `hybridMatrixGaussianLaw`. -/
theorem hybridMatrixGaussianLaw_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} (m : E → Fin p → ℝ) {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (ξ₁ : ℝ) {ξ₂ : ℝ} (hξ₂ : 0 ≤ ξ₂) {G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hG₁ : ∀ u ∈ Ioc 0 ξ₁, (G₁ u).PosSemidef)
    (hG₂ : ∀ u ∈ Ioi ξ₂, (G₂ u).PosSemidef)
    (hint₁ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₁ u i j) (Ioc 0 ξ₁))
    (hint₂ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₂ u i j) (Ioi ξ₂)) :
    hybridMatrixGaussianLaw m hω₁ hω₂ ξ₁ hξ₂ hG₁ hG₂ hint₁ hint₂ =
      gaussianProcessLaw (Function.uncurry m)
        (fun a b : E × Fin p ↦ hybridMatrixKernel ω₁ ω₂ ξ₁ ξ₂ G₁ G₂ (a.1 - b.1) a.2 b.2)
        (isCovarianceKernel_hybridMatrixKernel hω₁ hω₂ ξ₁ hξ₂ hG₁ hG₂ hint₁ hint₂) := by rfl

/-- `hybridMatrixGaussianLaw` is a probability measure. -/
instance instIsProbabilityMeasureHybridMatrixGaussianLaw {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} (m : E → Fin p → ℝ) {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁)
    (hω₂ : 0 ≤ ω₂) (ξ₁ : ℝ) {ξ₂ : ℝ} (hξ₂ : 0 ≤ ξ₂) {G₁ G₂ : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hG₁ : ∀ u ∈ Ioc 0 ξ₁, (G₁ u).PosSemidef)
    (hG₂ : ∀ u ∈ Ioi ξ₂, (G₂ u).PosSemidef)
    (hint₁ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₁ u i j) (Ioc 0 ξ₁))
    (hint₂ : ∀ i j : Fin p, IntegrableOn (fun u ↦ G₂ u i j) (Ioi ξ₂)) :
    IsProbabilityMeasure
      (hybridMatrixGaussianLaw m hω₁ hω₂ ξ₁ hξ₂ hG₁ hG₂ hint₁ hint₂) := by
  rw [hybridMatrixGaussianLaw_def]
  infer_instance

/-- Concrete positive-semidefinite `2 × 2` matrix density `G₁` with off-diagonal coupling `1 / 2`.
-/
def bivariateWitnessG₁ (_ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]

/-- Unfolding lemma for `bivariateWitnessG₁`. -/
theorem bivariateWitnessG₁_def (u : ℝ) :
    bivariateWitnessG₁ u = Matrix.of ![![1, 1 / 2], ![1 / 2, 1]] := by rfl

/-- Concrete exponentially damped `2 × 2` positive-semidefinite matrix density `G₂`. -/
def bivariateWitnessG₂ (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp (-u) • Matrix.of ![![2, -1], ![-1, 2]]

/-- Unfolding lemma for `bivariateWitnessG₂`. -/
theorem bivariateWitnessG₂_def (u : ℝ) :
    bivariateWitnessG₂ u = Real.exp (-u) • Matrix.of ![![2, -1], ![-1, 2]] := by rfl

/-- **Non-vacuity witness (`p = 2`)**: on `EuclideanSpace ℝ (Fin 2)`, the bivariate hybrid kernel
built from `bivariateWitnessG₁` and `bivariateWitnessG₂` is continuous and valid, and realizes a
centered bivariate Gaussian process with strictly positive off-diagonal cross-covariance
`1 / 2 - exp (-1) > 0`. -/
theorem exists_bivariateHybridGaussianProcess :
    Continuous (hybridMatrixKernel (E := EuclideanSpace ℝ (Fin 2)) 1 1 1 1
      bivariateWitnessG₁ bivariateWitnessG₂) ∧
    IsCovarianceKernel (fun a b : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦
      hybridMatrixKernel 1 1 1 1 bivariateWitnessG₁ bivariateWitnessG₂ (a.1 - b.1) a.2 b.2) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : EuclideanSpace ℝ (Fin 2) × Fin 2 → Ω → ℝ),
      IsGaussianProcess Z P ∧ (∀ a, ∫ ω, Z a ω ∂P = 0) ∧
        (∀ a b, cov[Z a, Z b; P] =
          hybridMatrixKernel 1 1 1 1 bivariateWitnessG₁ bivariateWitnessG₂ (a.1 - b.1) a.2 b.2) ∧
        0 < cov[Z (0, 0), Z (0, 1); P] := by
  have hG₁_psd : ∀ u : ℝ, (bivariateWitnessG₁ u).PosSemidef := fun u ↦ by
    rw [bivariateWitnessG₁_def, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 1)]
  have hG₂_psd : ∀ u : ℝ, (bivariateWitnessG₂ u).PosSemidef := fun u ↦ by
    rw [bivariateWitnessG₂_def]
    refine Matrix.PosSemidef.smul ?_ (Real.exp_pos _).le
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hint₁ : ∀ i j : Fin 2, IntegrableOn (fun u ↦ bivariateWitnessG₁ u i j) (Ioc 0 1) := by
    intro i j
    simp only [bivariateWitnessG₁_def]
    exact integrableOn_const (by simp)
  have hexp_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 1) := by
    refine integrableOn_Ioi_deriv_of_nonneg'
      (g := fun u ↦ -Real.exp (-u)) (g' := fun u ↦ Real.exp (-u)) (a := 1) (l := 0)
      (fun u _ ↦ ((hasDerivAt_id u).neg.exp).neg.congr_deriv (by simp))
      (fun u _ ↦ (Real.exp_pos _).le) ?_
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  have hint₂ : ∀ i j : Fin 2, IntegrableOn (fun u ↦ bivariateWitnessG₂ u i j) (Ioi 1) := by
    intro i j
    simp only [bivariateWitnessG₂_def, Matrix.smul_apply, smul_eq_mul]
    exact hexp_int.mul_const _
  have hcont := continuous_hybridMatrixKernel (E := EuclideanSpace ℝ (Fin 2)) 1 1 1
    zero_le_one hint₁ hint₂
  have hcov := isCovarianceKernel_hybridMatrixKernel (E := EuclideanSpace ℝ (Fin 2))
    zero_le_one zero_le_one 1 zero_le_one (fun u _ ↦ hG₁_psd u) (fun u _ ↦ hG₂_psd u)
    hint₁ hint₂
  let P := hybridMatrixGaussianLaw (E := EuclideanSpace ℝ (Fin 2)) (fun _ _ ↦ 0)
    zero_le_one zero_le_one 1 zero_le_one (fun u _ ↦ hG₁_psd u) (fun u _ ↦ hG₂_psd u)
    hint₁ hint₂
  refine ⟨hcont, hcov, (EuclideanSpace ℝ (Fin 2) × Fin 2) → ℝ, inferInstance, P, inferInstance,
    fun a ω ↦ ω a, isGaussianProcess_eval_gaussianProcessLaw _ _ _,
    fun a ↦ integral_eval_gaussianProcessLaw _ _ _ a,
    fun a b ↦ covariance_eval_gaussianProcessLaw _ _ _ a b, ?_⟩
  dsimp only [P]
  rw [hybridMatrixGaussianLaw_def, covariance_eval_gaussianProcessLaw, sub_self,
    hybridMatrixKernel_eq_profile, norm_zero, hybridMatrixProfile_zero]
  simp only [Matrix.of_apply, one_mul, bivariateWitnessG₁_def, bivariateWitnessG₂_def,
    Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hi1 : ∫ _ in Ioc (0 : ℝ) 1, (1 / 2 : ℝ) = 1 / 2 := by
    simp [Real.volume_real_Ioc_of_le zero_le_one]
  have hi2 : ∫ u in Ioi (1 : ℝ), Real.exp (-u) * (-1) = -Real.exp (-1) := by
    rw [integral_mul_const]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun u ↦ -Real.exp (-u)) (f' := fun u ↦ Real.exp (-u))
      (fun u _ ↦ ((hasDerivAt_id u).neg.exp).neg.congr_deriv (by simp))
      hexp_int (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg)
    rw [hftc]
    ring
  rw [hi1, hi2]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  linarith

end MultivariateHybrid

/-! ### 3. Hybrid Covariance Models on Spheres (`\widetilde{β}_ℓ`) -/

section SphericalHybrid

/-- Geodesic distance on the unit sphere `Metric.sphere (0 : E) 1`: `θ = arccos ⟪x, y⟫_ℝ`. -/
def geodesicDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Metric.sphere (0 : E) 1) : ℝ :=
  Real.arccos ⟪x.1, y.1⟫_ℝ

/-- Unfolding lemma for `geodesicDist`. -/
theorem geodesicDist_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Metric.sphere (0 : E) 1) :
    geodesicDist x y = Real.arccos ⟪x.1, y.1⟫_ℝ := by rfl

/-- Unit norm on `Metric.sphere (0 : E) 1`. -/
theorem norm_coe_eq_one_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    (x : Metric.sphere (0 : E) 1) : ‖x.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.2

/-- Self-inner product on `Metric.sphere (0 : E) 1` equals `1`. -/
@[grind =]
theorem inner_self_eq_one_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : Metric.sphere (0 : E) 1) : ⟪x.1, x.1⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_coe_eq_one_of_mem_sphere x, one_pow]

private lemma abs_inner_le_one_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : Metric.sphere (0 : E) 1) : |⟪x.1, y.1⟫_ℝ| ≤ 1 := by
  simpa [norm_coe_eq_one_of_mem_sphere] using abs_real_inner_le_norm x.1 y.1

/-- Nonnegativity of `geodesicDist`. -/
theorem geodesicDist_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Metric.sphere (0 : E) 1) : 0 ≤ geodesicDist x y :=
  Real.arccos_nonneg _

/-- Upper bound `geodesicDist x y ≤ π`. -/
theorem geodesicDist_le_pi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Metric.sphere (0 : E) 1) : geodesicDist x y ≤ Real.pi :=
  Real.arccos_le_pi _

/-- Self-distance vanishes: `geodesicDist x x = 0`. -/
@[simp, grind =]
theorem geodesicDist_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Metric.sphere (0 : E) 1) : geodesicDist x x = 0 := by
  rw [geodesicDist_def, inner_self_eq_one_of_mem_sphere, Real.arccos_one]

/-- Symmetry of `geodesicDist`. -/
theorem geodesicDist_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Metric.sphere (0 : E) 1) : geodesicDist x y = geodesicDist y x := by
  rw [geodesicDist_def, geodesicDist_def, real_inner_comm]

/-- Cosine of the spherical geodesic distance equals the inner product `⟪x, y⟫_ℝ`. -/
@[simp, grind =]
theorem cos_geodesicDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Metric.sphere (0 : E) 1) : Real.cos (geodesicDist x y) = ⟪x.1, y.1⟫_ℝ := by
  have h := abs_le.mp (abs_inner_le_one_of_mem_sphere x y)
  exact Real.cos_arccos h.1 h.2

/-- Joint continuity of `geodesicDist` on `Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1`. -/
theorem continuous_geodesicDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Continuous (fun p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
      geodesicDist p.1 p.2) :=
  Real.continuous_arccos.comp
    (continuous_inner.comp (continuous_subtype_val.prodMap continuous_subtype_val))

/-- Schoenberg's spherical power-series profile `ψ(θ) = ∑' ℓ, β ℓ * (cos θ)^ℓ`. -/
def sphericalPowerProfile (β : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑' l : ℕ, β l * Real.cos θ ^ l

/-- Unfolding lemma for `sphericalPowerProfile`. -/
theorem sphericalPowerProfile_def (β : ℕ → ℝ) (θ : ℝ) :
    sphericalPowerProfile β θ = ∑' l : ℕ, β l * Real.cos θ ^ l := by rfl

/-- Even symmetry of `sphericalPowerProfile`. -/
@[simp, grind =]
theorem sphericalPowerProfile_neg (β : ℕ → ℝ) (θ : ℝ) :
    sphericalPowerProfile β (-θ) = sphericalPowerProfile β θ := by
  simp [sphericalPowerProfile_def, Real.cos_neg]

/-- Continuity of `sphericalPowerProfile β` when `β` is nonnegative and summable. -/
theorem continuous_sphericalPowerProfile {β : ℕ → ℝ} (hβ_nn : ∀ l, 0 ≤ β l)
    (hβ_sum : Summable β) : Continuous (sphericalPowerProfile β) := by
  refine continuous_tsum (fun l ↦ continuous_const.mul (Real.continuous_cos.pow l)) hβ_sum
    fun l θ ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (hβ_nn l), norm_pow]
  exact mul_le_of_le_one_right (hβ_nn l)
    (pow_le_one₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one θ))

/-- Spherical Schoenberg power-series kernel on `Metric.sphere (0 : E) 1`. -/
def sphericalPowerKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℕ → ℝ) (x y : Metric.sphere (0 : E) 1) : ℝ :=
  sphericalPowerProfile β (geodesicDist x y)

/-- Unfolding lemma for `sphericalPowerKernel`. -/
theorem sphericalPowerKernel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℕ → ℝ) (x y : Metric.sphere (0 : E) 1) :
    sphericalPowerKernel β x y = ∑' l : ℕ, β l * Real.cos (geodesicDist x y) ^ l := by rfl

/-- Identification of `sphericalPowerKernel` with `sphericalPowerProfile` composed with
`geodesicDist`. -/
@[simp, grind =]
theorem sphericalPowerKernel_eq_profile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (β : ℕ → ℝ) (x y : Metric.sphere (0 : E) 1) :
    sphericalPowerKernel β x y = sphericalPowerProfile β (geodesicDist x y) := by rfl

/-- Identification of `sphericalPowerKernel β` with `TauCeti.powerSeriesKernel β` applied to the
inner-product kernel `(x, y) ↦ ⟪x.1, y.1⟫_ℝ`. -/
theorem sphericalPowerKernel_eq_powerSeriesKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (β : ℕ → ℝ) (x y : Metric.sphere (0 : E) 1) :
    sphericalPowerKernel β x y =
      TauCeti.powerSeriesKernel β (fun a b : Metric.sphere (0 : E) 1 ↦ ⟪a.1, b.1⟫_ℝ) x y := by
  rw [sphericalPowerKernel_def, TauCeti.powerSeriesKernel_def]
  simp [cos_geodesicDist]

/-- **Schoenberg's Spherical Sufficiency (continuity and positive semidefiniteness)**:
for any nonnegative summable sequence `β : ℕ → ℝ`, `sphericalPowerKernel β` is jointly
continuous and positive semidefinite on `Metric.sphere (0 : E) 1` for every real inner-product
space `E`. -/
theorem continuous_and_posSemidef_sphericalPowerKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℕ → ℝ} (hβ_nn : ∀ l, 0 ≤ β l) (hβ_sum : Summable β) :
    Continuous (Function.uncurry (sphericalPowerKernel β :
        Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 → ℝ)) ∧
      Matrix.PosSemidef (sphericalPowerKernel β :
        Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 → ℝ) := by
  let K : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 → ℝ := fun x y ↦ ⟪x.1, y.1⟫_ℝ
  have hK_cont : Continuous (Function.uncurry K) :=
    continuous_inner.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  have hK_psd : Matrix.PosSemidef K :=
    isCovarianceKernel_iff_posSemidef.mp
      (isCovarianceKernel_inner (fun x : Metric.sphere (0 : E) 1 ↦ x.1))
  have hdiag : ∀ x : Metric.sphere (0 : E) 1, RCLike.re (K x x) ≤ 1 := fun x ↦ by
    simp [K]
  have hRsum : Summable fun l : ℕ ↦ β l * (1 : ℝ) ^ l := by simpa using hβ_sum
  have hres := TauCeti.continuous_and_posSemidef_powerSeriesKernel hβ_nn hK_cont hK_psd hdiag hRsum
  have heq : (sphericalPowerKernel β :
      Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 → ℝ) =
      TauCeti.powerSeriesKernel β K := by
    ext x y
    exact sphericalPowerKernel_eq_powerSeriesKernel β x y
  simpa [heq] using hres

/-- Joint continuity of `sphericalPowerKernel β` on `Metric.sphere (0 : E) 1`. -/
theorem continuous_sphericalPowerKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℕ → ℝ} (hβ_nn : ∀ l, 0 ≤ β l) (hβ_sum : Summable β) :
    Continuous (Function.uncurry (sphericalPowerKernel β :
      Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 → ℝ)) :=
  (continuous_and_posSemidef_sphericalPowerKernel hβ_nn hβ_sum).1

/-- Positive semidefiniteness of `sphericalPowerKernel β` on `Metric.sphere (0 : E) 1`. -/
theorem posSemidef_sphericalPowerKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℕ → ℝ} (hβ_nn : ∀ l, 0 ≤ β l) (hβ_sum : Summable β) :
    Matrix.PosSemidef (sphericalPowerKernel β :
      Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 → ℝ) :=
  (continuous_and_posSemidef_sphericalPowerKernel hβ_nn hβ_sum).2

/-- Covariance-kernel validity of `sphericalPowerKernel β` on `Metric.sphere (0 : E) 1` in any
dimension (via `IsCovarianceKernel`). -/
theorem isCovarianceKernel_sphericalPowerKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℕ → ℝ} (hβ_nn : ∀ l, 0 ≤ β l) (hβ_sum : Summable β) :
    IsCovarianceKernel (sphericalPowerKernel β :
      Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 → ℝ) :=
  isCovarianceKernel_iff_posSemidef.mpr (posSemidef_sphericalPowerKernel hβ_nn hβ_sum)

/-- Piecewise hybrid spherical Schoenberg coefficient sequence:
`β̃_l = ω₁ β₁(l) 1_{[0, ⌊ξ₁⌋)}(l) + ω₂ β₂(l) 1_{[⌊ξ₂⌋, ∞)}(l)`. -/
def hybridSphericalCoeff (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (β₁ β₂ : ℕ → ℝ) (l : ℕ) : ℝ :=
  (if l < Nat.floor ξ₁ then ω₁ * β₁ l else 0) +
    (if Nat.floor ξ₂ ≤ l then ω₂ * β₂ l else 0)

/-- Unfolding lemma for `hybridSphericalCoeff`. -/
theorem hybridSphericalCoeff_def (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (β₁ β₂ : ℕ → ℝ) (l : ℕ) :
    hybridSphericalCoeff ω₁ ω₂ ξ₁ ξ₂ β₁ β₂ l =
      (if l < Nat.floor ξ₁ then ω₁ * β₁ l else 0) +
        (if Nat.floor ξ₂ ≤ l then ω₂ * β₂ l else 0) := by rfl

private lemma nat_floor_cast_eq_int_floor {ξ : ℝ} (hξ : 0 ≤ ξ) : (Nat.floor ξ : ℤ) = ⌊ξ⌋ := by
  apply le_antisymm
  · rw [Int.le_floor]
    exact Nat.floor_le hξ
  · have h0 : 0 ≤ ⌊ξ⌋ := Int.floor_nonneg.mpr hξ
    have hnat : ⌊ξ⌋.toNat ≤ Nat.floor ξ := by
      rw [Nat.le_floor_iff hξ]
      have hcast : ((⌊ξ⌋.toNat : ℕ) : ℝ) = (⌊ξ⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h0
      rw [hcast]
      exact Int.floor_le ξ
    have hcast : (⌊ξ⌋.toNat : ℤ) = ⌊ξ⌋ := Int.toNat_of_nonneg h0
    rw [← hcast]
    exact Int.ofNat_le.mpr hnat

/-- Identification of `hybridSphericalCoeff` with `Int.floor` half-open/closed interval indicators
when `⌊ξ₁⌋ ≥ 0` and `⌊ξ₂⌋ ≥ 0`. -/
theorem hybridSphericalCoeff_eq_intFloor_indicator (ω₁ ω₂ : ℝ) {ξ₁ ξ₂ : ℝ}
    (hξ₁ : 0 ≤ ⌊ξ₁⌋) (hξ₂ : 0 ≤ ⌊ξ₂⌋) (β₁ β₂ : ℕ → ℝ) (l : ℕ) :
    hybridSphericalCoeff ω₁ ω₂ ξ₁ ξ₂ β₁ β₂ l =
      (if (l : ℤ) ∈ Ico 0 ⌊ξ₁⌋ then ω₁ * β₁ l else 0) +
        (if (l : ℤ) ∈ Ici ⌊ξ₂⌋ then ω₂ * β₂ l else 0) := by
  have hf1 : (Nat.floor ξ₁ : ℤ) = ⌊ξ₁⌋ := nat_floor_cast_eq_int_floor (Int.floor_nonneg.mp hξ₁)
  have hf2 : (Nat.floor ξ₂ : ℤ) = ⌊ξ₂⌋ := nat_floor_cast_eq_int_floor (Int.floor_nonneg.mp hξ₂)
  have h1 : (l < Nat.floor ξ₁) ↔ (l : ℤ) ∈ Ico 0 ⌊ξ₁⌋ := by
    rw [mem_Ico, ← hf1]
    omega
  have h2 : (Nat.floor ξ₂ ≤ l) ↔ (l : ℤ) ∈ Ici ⌊ξ₂⌋ := by
    rw [mem_Ici, ← hf2]
    omega
  simp only [hybridSphericalCoeff_def, h1, h2]

/-- Nonnegativity of `hybridSphericalCoeff` when `ω₁, ω₂ ≥ 0` and `β₁, β₂ ≥ 0`. -/
theorem hybridSphericalCoeff_nonneg {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (ξ₁ ξ₂ : ℝ) {β₁ β₂ : ℕ → ℝ} (hβ₁ : ∀ l, 0 ≤ β₁ l) (hβ₂ : ∀ l, 0 ≤ β₂ l) (l : ℕ) :
    0 ≤ hybridSphericalCoeff ω₁ ω₂ ξ₁ ξ₂ β₁ β₂ l := by
  have h1 := hβ₁ l
  have h2 := hβ₂ l
  rw [hybridSphericalCoeff_def]
  refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity

/-- Pointwise domination `hybridSphericalCoeff ≤ ω₁ * β₁ + ω₂ * β₂`. -/
theorem hybridSphericalCoeff_le {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (ξ₁ ξ₂ : ℝ) {β₁ β₂ : ℕ → ℝ} (hβ₁ : ∀ l, 0 ≤ β₁ l) (hβ₂ : ∀ l, 0 ≤ β₂ l) (l : ℕ) :
    hybridSphericalCoeff ω₁ ω₂ ξ₁ ξ₂ β₁ β₂ l ≤ ω₁ * β₁ l + ω₂ * β₂ l := by
  rw [hybridSphericalCoeff_def]
  refine add_le_add ?_ ?_ <;> split_ifs <;> simp [mul_nonneg, *]

/-- Summability of `hybridSphericalCoeff` when `ω₁, ω₂ ≥ 0` and `β₁, β₂` are nonnegative and
summable. -/
theorem summable_hybridSphericalCoeff {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (ξ₁ ξ₂ : ℝ) {β₁ β₂ : ℕ → ℝ} (hβ₁_nn : ∀ l, 0 ≤ β₁ l) (hβ₂_nn : ∀ l, 0 ≤ β₂ l)
    (hβ₁_sum : Summable β₁) (hβ₂_sum : Summable β₂) :
    Summable (hybridSphericalCoeff ω₁ ω₂ ξ₁ ξ₂ β₁ β₂) :=
  Summable.of_nonneg_of_le
    (hybridSphericalCoeff_nonneg hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn)
    (hybridSphericalCoeff_le hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn)
    ((hβ₁_sum.mul_left ω₁).add (hβ₂_sum.mul_left ω₂))

/-- Spherical hybrid covariance profile `ψ̃(θ)` associated with `hybridSphericalCoeff`. -/
def hybridSphericalProfile (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (β₁ β₂ : ℕ → ℝ) (θ : ℝ) : ℝ :=
  sphericalPowerProfile (hybridSphericalCoeff ω₁ ω₂ ξ₁ ξ₂ β₁ β₂) θ

/-- Unfolding lemma for `hybridSphericalProfile`. -/
theorem hybridSphericalProfile_def (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (β₁ β₂ : ℕ → ℝ) (θ : ℝ) :
    hybridSphericalProfile ω₁ ω₂ ξ₁ ξ₂ β₁ β₂ θ =
      sphericalPowerProfile (hybridSphericalCoeff ω₁ ω₂ ξ₁ ξ₂ β₁ β₂) θ := by rfl

/-- Spherical hybrid covariance kernel on `Metric.sphere (0 : E) 1`. -/
def hybridSphericalKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (β₁ β₂ : ℕ → ℝ) (x y : Metric.sphere (0 : E) 1) : ℝ :=
  sphericalPowerKernel (hybridSphericalCoeff ω₁ ω₂ ξ₁ ξ₂ β₁ β₂) x y

/-- Unfolding lemma for `hybridSphericalKernel`. -/
theorem hybridSphericalKernel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (β₁ β₂ : ℕ → ℝ) (x y : Metric.sphere (0 : E) 1) :
    hybridSphericalKernel ω₁ ω₂ ξ₁ ξ₂ β₁ β₂ x y =
      sphericalPowerKernel (hybridSphericalCoeff ω₁ ω₂ ξ₁ ξ₂ β₁ β₂) x y := by rfl

/-- Identification of `hybridSphericalKernel` with `hybridSphericalProfile` evaluated at
`geodesicDist x y`. -/
@[simp, grind =]
theorem hybridSphericalKernel_eq_profile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (β₁ β₂ : ℕ → ℝ)
    (x y : Metric.sphere (0 : E) 1) :
    hybridSphericalKernel ω₁ ω₂ ξ₁ ξ₂ β₁ β₂ x y =
      hybridSphericalProfile ω₁ ω₂ ξ₁ ξ₂ β₁ β₂ (geodesicDist x y) := by rfl

/-- Decomposition of `hybridSphericalKernel` into a finite polynomial head of degree `< ⌊ξ₁⌋` and
a convergent tail starting at `⌊ξ₂⌋`. -/
theorem hybridSphericalKernel_eq_sum_add_tsum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (ξ₁ ξ₂ : ℝ)
    {β₁ β₂ : ℕ → ℝ} (hβ₁_nn : ∀ l, 0 ≤ β₁ l) (hβ₂_nn : ∀ l, 0 ≤ β₂ l)
    (hβ₁_sum : Summable β₁) (hβ₂_sum : Summable β₂) (x y : Metric.sphere (0 : E) 1) :
    hybridSphericalKernel ω₁ ω₂ ξ₁ ξ₂ β₁ β₂ x y =
      ω₁ * (∑ l ∈ Finset.range (Nat.floor ξ₁), β₁ l * ⟪x.1, y.1⟫_ℝ ^ l) +
        ω₂ * (∑' l : ℕ, if Nat.floor ξ₂ ≤ l then β₂ l * ⟪x.1, y.1⟫_ℝ ^ l else 0) := by
  have h1_sum : Summable fun l : ℕ ↦
      (if l < Nat.floor ξ₁ then ω₁ * β₁ l else 0) * ⟪x.1, y.1⟫_ℝ ^ l := by
    refine Summable.of_norm_bounded (g := fun l ↦ ω₁ * β₁ l) (hβ₁_sum.mul_left ω₁) fun l ↦ ?_
    rw [norm_mul, norm_pow]
    have hle : |⟪x.1, y.1⟫_ℝ| ≤ 1 := abs_inner_le_one_of_mem_sphere x y
    have hpow : ‖⟪x.1, y.1⟫_ℝ‖ ^ l ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hle)
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg hω₁ (hβ₁_nn l))]
      exact mul_le_of_le_one_right (mul_nonneg hω₁ (hβ₁_nn l)) hpow
    · simp [mul_nonneg hω₁ (hβ₁_nn l)]
  have h2_sum : Summable fun l : ℕ ↦
      (if Nat.floor ξ₂ ≤ l then ω₂ * β₂ l else 0) * ⟪x.1, y.1⟫_ℝ ^ l := by
    refine Summable.of_norm_bounded (g := fun l ↦ ω₂ * β₂ l) (hβ₂_sum.mul_left ω₂) fun l ↦ ?_
    rw [norm_mul, norm_pow]
    have hle : |⟪x.1, y.1⟫_ℝ| ≤ 1 := abs_inner_le_one_of_mem_sphere x y
    have hpow : ‖⟪x.1, y.1⟫_ℝ‖ ^ l ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hle)
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg hω₂ (hβ₂_nn l))]
      exact mul_le_of_le_one_right (mul_nonneg hω₂ (hβ₂_nn l)) hpow
    · simp [mul_nonneg hω₂ (hβ₂_nn l)]
  rw [hybridSphericalKernel_def, sphericalPowerKernel_def]
  simp_rw [cos_geodesicDist, hybridSphericalCoeff_def, add_mul]
  rw [Summable.tsum_add h1_sum h2_sum]
  congr 1
  · have hfin : (fun l : ℕ ↦ (if l < Nat.floor ξ₁ then ω₁ * β₁ l else 0) * ⟪x.1, y.1⟫_ℝ ^ l) =
        fun l : ℕ ↦ if l ∈ Finset.range (Nat.floor ξ₁) then ω₁ * (β₁ l * ⟪x.1, y.1⟫_ℝ ^ l)
          else 0 := by
      ext l
      simp only [Finset.mem_range]
      split_ifs <;> ring
    rw [hfin, tsum_eq_sum (s := Finset.range (Nat.floor ξ₁)) fun l hl ↦ by simp [hl]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ by simp [hl]
  · have htail : (fun l : ℕ ↦ (if Nat.floor ξ₂ ≤ l then ω₂ * β₂ l else 0) * ⟪x.1, y.1⟫_ℝ ^ l) =
        fun l : ℕ ↦ ω₂ * (if Nat.floor ξ₂ ≤ l then β₂ l * ⟪x.1, y.1⟫_ℝ ^ l else 0) := by
      ext l
      split_ifs <;> ring
    rw [htail, tsum_mul_left]

/-- Continuity of `hybridSphericalProfile` on `ℝ`. -/
theorem continuous_hybridSphericalProfile {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (ξ₁ ξ₂ : ℝ) {β₁ β₂ : ℕ → ℝ} (hβ₁_nn : ∀ l, 0 ≤ β₁ l) (hβ₂_nn : ∀ l, 0 ≤ β₂ l)
    (hβ₁_sum : Summable β₁) (hβ₂_sum : Summable β₂) :
    Continuous (hybridSphericalProfile ω₁ ω₂ ξ₁ ξ₂ β₁ β₂) :=
  continuous_sphericalPowerProfile
    (hybridSphericalCoeff_nonneg hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn)
    (summable_hybridSphericalCoeff hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn hβ₁_sum hβ₂_sum)

/-- Joint continuity of `hybridSphericalKernel` on `Metric.sphere (0 : E) 1`. -/
theorem continuous_hybridSphericalKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (ξ₁ ξ₂ : ℝ)
    {β₁ β₂ : ℕ → ℝ} (hβ₁_nn : ∀ l, 0 ≤ β₁ l) (hβ₂_nn : ∀ l, 0 ≤ β₂ l)
    (hβ₁_sum : Summable β₁) (hβ₂_sum : Summable β₂) :
    Continuous (Function.uncurry (hybridSphericalKernel (E := E) ω₁ ω₂ ξ₁ ξ₂ β₁ β₂)) :=
  continuous_sphericalPowerKernel
    (hybridSphericalCoeff_nonneg hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn)
    (summable_hybridSphericalCoeff hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn hβ₁_sum hβ₂_sum)

/-- Positive semidefiniteness of `hybridSphericalKernel` on `Metric.sphere (0 : E) 1`. -/
theorem posSemidef_hybridSphericalKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (ξ₁ ξ₂ : ℝ)
    {β₁ β₂ : ℕ → ℝ} (hβ₁_nn : ∀ l, 0 ≤ β₁ l) (hβ₂_nn : ∀ l, 0 ≤ β₂ l)
    (hβ₁_sum : Summable β₁) (hβ₂_sum : Summable β₂) :
    Matrix.PosSemidef (hybridSphericalKernel (E := E) ω₁ ω₂ ξ₁ ξ₂ β₁ β₂) :=
  posSemidef_sphericalPowerKernel
    (hybridSphericalCoeff_nonneg hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn)
    (summable_hybridSphericalCoeff hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn hβ₁_sum hβ₂_sum)

/-- **Spherical Hybrid Covariance-Kernel Validity**: if `ω₁, ω₂ ≥ 0` and `β₁, β₂` are
nonnegative and summable, then `hybridSphericalKernel ω₁ ω₂ ξ₁ ξ₂ β₁ β₂` is a valid
`IsCovarianceKernel` on `Metric.sphere (0 : E) 1` in every real inner-product space `E`. -/
theorem isCovarianceKernel_hybridSphericalKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (ξ₁ ξ₂ : ℝ)
    {β₁ β₂ : ℕ → ℝ} (hβ₁_nn : ∀ l, 0 ≤ β₁ l) (hβ₂_nn : ∀ l, 0 ≤ β₂ l)
    (hβ₁_sum : Summable β₁) (hβ₂_sum : Summable β₂) :
    IsCovarianceKernel (hybridSphericalKernel (E := E) ω₁ ω₂ ξ₁ ξ₂ β₁ β₂) :=
  isCovarianceKernel_sphericalPowerKernel
    (hybridSphericalCoeff_nonneg hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn)
    (summable_hybridSphericalCoeff hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn hβ₁_sum hβ₂_sum)

/-- Canonical probability measure for a centered Gaussian random field on `Metric.sphere (0 : E) 1`
with spherical hybrid covariance `hybridSphericalKernel ω₁ ω₂ ξ₁ ξ₂ β₁ β₂`. -/
def sphereHybridGaussianLaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Metric.sphere (0 : E) 1 → ℝ) {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (ξ₁ ξ₂ : ℝ)
    {β₁ β₂ : ℕ → ℝ} (hβ₁_nn : ∀ l, 0 ≤ β₁ l) (hβ₂_nn : ∀ l, 0 ≤ β₂ l)
    (hβ₁_sum : Summable β₁) (hβ₂_sum : Summable β₂) :
    Measure (Metric.sphere (0 : E) 1 → ℝ) :=
  gaussianProcessLaw m (hybridSphericalKernel ω₁ ω₂ ξ₁ ξ₂ β₁ β₂)
    (isCovarianceKernel_hybridSphericalKernel hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn hβ₁_sum hβ₂_sum)

/-- Unfolding lemma for `sphereHybridGaussianLaw`. -/
theorem sphereHybridGaussianLaw_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Metric.sphere (0 : E) 1 → ℝ) {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (ξ₁ ξ₂ : ℝ)
    {β₁ β₂ : ℕ → ℝ} (hβ₁_nn : ∀ l, 0 ≤ β₁ l) (hβ₂_nn : ∀ l, 0 ≤ β₂ l)
    (hβ₁_sum : Summable β₁) (hβ₂_sum : Summable β₂) :
    sphereHybridGaussianLaw m hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn hβ₁_sum hβ₂_sum =
      gaussianProcessLaw m (hybridSphericalKernel ω₁ ω₂ ξ₁ ξ₂ β₁ β₂)
        (isCovarianceKernel_hybridSphericalKernel hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn hβ₁_sum
          hβ₂_sum) := by rfl

/-- `sphereHybridGaussianLaw` is a probability measure. -/
instance instIsProbabilityMeasureSphereHybridGaussianLaw {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Metric.sphere (0 : E) 1 → ℝ) {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁)
    (hω₂ : 0 ≤ ω₂) (ξ₁ ξ₂ : ℝ) {β₁ β₂ : ℕ → ℝ} (hβ₁_nn : ∀ l, 0 ≤ β₁ l)
    (hβ₂_nn : ∀ l, 0 ≤ β₂ l) (hβ₁_sum : Summable β₁) (hβ₂_sum : Summable β₂) :
    IsProbabilityMeasure
      (sphereHybridGaussianLaw m hω₁ hω₂ ξ₁ ξ₂ hβ₁_nn hβ₂_nn hβ₁_sum hβ₂_sum) := by
  rw [sphereHybridGaussianLaw_def]
  infer_instance

/-- **Non-vacuity witness on `S²`**: on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, the
hybrid spherical kernel with `β₁ l = (2 : ℝ)⁻¹ ^ l`, `β₂ l = (3 : ℝ)⁻¹ ^ l`, `ω₁ = ω₂ = 1`, and
`ξ₁ = ξ₂ = 2` is jointly continuous, forms a valid `IsCovarianceKernel`, and realizes a centered
Gaussian field on `S²` with `cov[Z e₀, Z e₁; P] = 1` and strictly larger variance
`1 < Var[Z e₀; P]`. -/
theorem exists_sphereTwoHybridGaussianProcess :
    let β₁ : ℕ → ℝ := fun l ↦ (2 : ℝ)⁻¹ ^ l
    let β₂ : ℕ → ℝ := fun l ↦ (3 : ℝ)⁻¹ ^ l
    let K := hybridSphericalKernel (E := EuclideanSpace ℝ (Fin 3)) 1 1 2 2 β₁ β₂
    Continuous (Function.uncurry K) ∧ IsCovarianceKernel K ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Ω → ℝ)
        (e₀ e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        e₀ ≠ e₁ ∧ IsGaussianProcess Z P ∧ (∀ x, ∫ ω, Z x ω ∂P = 0) ∧
          (∀ x y, cov[Z x, Z y; P] = K x y) ∧
          cov[Z e₀, Z e₁; P] = 1 ∧ 1 < Var[Z e₀; P] := by
  intro β₁ β₂ K
  have hβ₁_nn : ∀ l, 0 ≤ β₁ l := fun l ↦ by dsimp [β₁]; positivity
  have hβ₂_nn : ∀ l, 0 ≤ β₂ l := fun l ↦ by dsimp [β₂]; positivity
  have hβ₁_sum : Summable β₁ :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hβ₂_sum : Summable β₂ :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hcont := continuous_hybridSphericalKernel (E := EuclideanSpace ℝ (Fin 3))
    zero_le_one zero_le_one 2 2 hβ₁_nn hβ₂_nn hβ₁_sum hβ₂_sum
  have hcov := isCovarianceKernel_hybridSphericalKernel (E := EuclideanSpace ℝ (Fin 3))
    zero_le_one zero_le_one 2 2 hβ₁_nn hβ₂_nn hβ₁_sum hβ₂_sum
  let P := sphereHybridGaussianLaw (E := EuclideanSpace ℝ (Fin 3)) (fun _ ↦ 0)
    zero_le_one zero_le_one 2 2 hβ₁_nn hβ₂_nn hβ₁_sum hβ₂_sum
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  let e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single (1 : Fin 3) (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  have hne : e₀ ≠ e₁ := by
    intro heq
    have h0 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1 0) heq
    simp [e₀, e₁] at h0
  have h_orth : ⟪e₀.1, e₁.1⟫_ℝ = 0 := by
    simp [e₀, e₁, PiLp.inner_apply]
  refine ⟨hcont, hcov, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ, inferInstance, P,
    inferInstance, fun x ω ↦ ω x, e₀, e₁, hne,
    isGaussianProcess_eval_gaussianProcessLaw _ _ _,
    fun x ↦ integral_eval_gaussianProcessLaw _ _ _ x,
    fun x y ↦ covariance_eval_gaussianProcessLaw _ _ _ x y, ?_, ?_⟩
  · dsimp only [P]
    rw [sphereHybridGaussianLaw_def, covariance_eval_gaussianProcessLaw]
    change K e₀ e₁ = 1
    dsimp [K]
    rw [hybridSphericalKernel_eq_sum_add_tsum zero_le_one zero_le_one 2 2
      hβ₁_nn hβ₂_nn hβ₁_sum hβ₂_sum, h_orth]
    have hfl2 : Nat.floor (2 : ℝ) = 2 := by norm_num
    rw [hfl2, Finset.sum_range_succ, Finset.sum_range_one]
    have htail : (∑' l : ℕ, if 2 ≤ l then β₂ l * (0 : ℝ) ^ l else 0) = 0 := by
      have hfn : (fun l : ℕ ↦ if 2 ≤ l then β₂ l * (0 : ℝ) ^ l else 0) = fun _ ↦ 0 := by
        ext l
        split_ifs with hl
        · rw [zero_pow (by omega), mul_zero]
        · rfl
      rw [hfn, tsum_zero]
    rw [htail]
    simp [β₁]
  · dsimp only [P]
    rw [sphereHybridGaussianLaw_def, variance_eval_gaussianProcessLaw]
    change 1 < K e₀ e₀
    dsimp [K]
    rw [hybridSphericalKernel_eq_sum_add_tsum zero_le_one zero_le_one 2 2
      hβ₁_nn hβ₂_nn hβ₁_sum hβ₂_sum, inner_self_eq_one_of_mem_sphere]
    have hfl2 : Nat.floor (2 : ℝ) = 2 := by norm_num
    rw [hfl2, Finset.sum_range_succ, Finset.sum_range_one]
    have htail_nn : 0 ≤ ∑' l : ℕ, if 2 ≤ l then β₂ l else 0 :=
      tsum_nonneg fun l ↦ by split_ifs <;> positivity
    simp only [one_pow, mul_one, β₁, pow_zero, pow_one]
    linarith

end SphericalHybrid

end Papers.arxiv_2301_05602

end
