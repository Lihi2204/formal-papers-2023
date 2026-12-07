module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piotr Bartman, Anna Ochal, and Mircea Sofonea, "Duality Arguments in the Analysis of a
Viscoelastic Contact Problem", arXiv:2309.04356 (v1, 2023-09-08),
https://arxiv.org/abs/2309.04356v1. Original paper copyright (c) 2023 Piotr Bartman, Anna Ochal,
and Mircea Sofonea, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
public import PaperLib.Optimization.Conic.SymmFrobenius

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Function Spaces, Symmetric Strain Isometry, and Fourth-Order Tensor Action

Hilbert and Banach function spaces, symmetric strain operator, boundary trace decompositions,
orthogonal left-inverse strain operator, and fourth-order symmetric tensor spaces for quasistatic
viscoelastic contact mechanics on connected bounded Lipschitz domains $\Omega \subset \mathbb{R}^d$.

## Main declarations

- `Papers.arxiv_2309_04356.StressSpace`, `inner_stressSpace_eq_setIntegral`,
  `norm_stressSpace_sq_eq_setIntegral`, `symmStrainQ`, `toMatrix_symmStrainQ_ae`,
  `norm_symmStrainQ`: Hilbert space $Q = L^2(\Omega; \mathbb{S}^d)$ and symmetric strain
  $\boldsymbol{\varepsilon} : H^1(\Omega)^d \to Q$.
- `Papers.arxiv_2309_04356.ClampedDisplacementSpace`, `equivMixedDirichlet`, `strainIsometry`,
  `strainOp`, `inner_eq_inner_strainOp`, `norm_strainOp`: clamped displacement Hilbert space $V$
  with strain inner product, proved complete via Korn's clamped inequality.
- `Papers.arxiv_2309_04356.displacementValueOp`, `boundaryTraceOp`, `partialTraceOp`,
  `exists_boundaryTraceOp_norm_le`, `domainOutwardNormal`, `normalTraceOp`, `tangentialTraceOp`,
  `norm_normalTraceOp_le_boundaryTraceOp`: interior value, full/partial boundary trace, Sobolev
  trace bound, outward normal, and normal and tangential boundary traces.
- `Papers.arxiv_2309_04356.strainLeftInverseOp`, `strainLeftInverseOp_strainOp`,
  `norm_strainLeftInverseOp_le`, `exists_strain_leftInverse`: continuous linear left inverse
  $G : Q \to V$ to $\boldsymbol{\varepsilon} : V \to Q$.
- `Papers.arxiv_2309_04356.fourthOrderTensorSubmodule`, `FourthOrderTensorSpace`,
  `fourthOrderEntry`, `norm_fourthOrderTensorSpace_eq_ciSup`, `norm_fourthOrderTensorSpace_eq_sup'`,
  `applyFourthOrderTensor`, `inner_applyFourthOrderTensor_symm`, `IsUniformlyEllipticTensor`,
  `mul_norm_sq_le_inner_applyFourthOrderTensor`, `scalarFourthOrderTensor`: Banach space
  $\mathbf{Q}_\infty$, symmetric action on $Q$, uniform ellipticity, and positive/negative
  benchmarks.

## Source correspondence

Formalizes `main.tex` (`arXiv:2309.04356v1`), Section 2 and `(3.8)`:
- Section 2 (unnumbered definition of $Q$ and symmetric strain $\boldsymbol{\varepsilon}$), `(2.4)`:
  `StressSpace`, `inner_stressSpace_eq_setIntegral`, `inner_stressSpace_eq_setIntegral_sum`,
  `norm_stressSpace_sq_eq_setIntegral`, `symmStrainQ`, `toMatrix_symmStrainQ_ae`,
  `norm_symmStrainQ`.
- Section 2 (unnumbered definition of $V$), `(2.4)`, `(2.5)`: `ClampedDisplacementSpace`,
  `equivMixedDirichlet`, `strainIsometry`, `strainOp`, `inner_eq_inner_strainOp`, `norm_strainOp`.
- Section 2, `(2.6)` (Sobolev trace inequality and boundary, normal, and tangential trace
  definitions): `displacementValueOp`, `boundaryTraceOp`, `partialTraceOp`,
  `exists_boundaryTraceOp_norm_le`, `domainOutwardNormal`, `normalTraceOp`, `tangentialTraceOp`,
  `norm_normalTraceOp_le_boundaryTraceOp`.
- Section 2, Lemma 2.5 (and its unnumbered left-inverse display): `strainLeftInverseOp`,
  `strainLeftInverseOp_strainOp`, `norm_strainLeftInverseOp_le`, `exists_strain_leftInverse`,
  `mem_range_strainOp_iff_forall_inner_eq_zero`.
- Section 2 (unnumbered definition and norm of $\mathbf{Q}_\infty$) and Section 3, `(3.8)`:
  `fourthOrderTensorSubmodule`, `FourthOrderTensorSpace`, `fourthOrderEntry`,
  `norm_fourthOrderTensorSpace_eq_ciSup`, `norm_fourthOrderTensorSpace_eq_sup'`,
  `applyFourthOrderTensor`, `inner_applyFourthOrderTensor_symm`, `IsUniformlyEllipticTensor`,
  `mul_norm_sq_le_inner_applyFourthOrderTensor`, `scalarFourthOrderTensor`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2309_04356

section PrivateHelpers

private def symmDelta {d : ℕ} (i j p q : Fin d) : ℝ :=
  (1 / 2 : ℝ) * ((if p = i ∧ q = j then (1 : ℝ) else 0) +
    (if p = j ∧ q = i then (1 : ℝ) else 0))

private lemma symmDelta_swap_right {d : ℕ} (i j p q : Fin d) :
    symmDelta i j p q = symmDelta i j q p := by
  simp only [symmDelta]; congr 1; rw [add_comm]
  congr 1 <;> exact ite_congr (propext and_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma symmDelta_swap_pair {d : ℕ} (i j p q : Fin d) :
    symmDelta i j p q = symmDelta p q i j := by
  simp only [symmDelta]; congr 2
  · exact ite_congr (propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · exact ite_congr (propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma sum_mul_symmDelta {d : ℕ} (M : Fin d → Fin d → ℝ) (p q : Fin d) :
    (∑ i : Fin d, ∑ j : Fin d, M i j * symmDelta i j p q) = (1 / 2 : ℝ) * (M p q + M q p) := by
  have h1 : (∑ i, ∑ j, M i j * (if p = i ∧ q = j then (1 : ℝ) else 0)) = M p q := by
    have hin (i : Fin d) : (∑ j, M i j * (if p = i ∧ q = j then (1 : ℝ) else 0)) =
        if p = i then M i q else 0 := by
      by_cases hpi : p = i
      · subst hpi; simp [Finset.sum_ite_eq]
      · simp [hpi]
    simp_rw [hin]; simp [Finset.sum_ite_eq]
  have h2 : (∑ i, ∑ j, M i j * (if p = j ∧ q = i then (1 : ℝ) else 0)) = M q p := by
    rw [Finset.sum_comm]
    have hin (j : Fin d) : (∑ i, M i j * (if p = j ∧ q = i then (1 : ℝ) else 0)) =
        if p = j then M q j else 0 := by
      by_cases hpj : p = j
      · subst hpj; simp [Finset.sum_ite_eq]
      · simp [hpj]
    simp_rw [hin]; simp [Finset.sum_ite_eq]
  simp_rw [symmDelta, ← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, mul_add,
    Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]

private lemma sum_symmDelta_mul {d : ℕ} (M : Fin d → Fin d → ℝ) (p q : Fin d) :
    (∑ k : Fin d, ∑ l : Fin d, symmDelta k l p q * M k l) = (1 / 2 : ℝ) * (M p q + M q p) := by
  rw [← sum_mul_symmDelta M p q]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

private def symmBasis {d : ℕ} (i j : Fin d) : Matrix.SymmFrobenius (Fin d) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.of (symmDelta i j))
    (Matrix.ext fun p q ↦ symmDelta_swap_right i j q p)

private lemma toMatrix_symmBasis_apply {d : ℕ} (i j p q : Fin d) :
    (symmBasis i j).toMatrix p q = symmDelta i j p q := rfl

private def symmCoordL {d : ℕ} (k l : Fin d) : Matrix.SymmFrobenius (Fin d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun τ ↦ τ.toMatrix k l, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }

@[simp] private lemma symmCoordL_apply {d : ℕ} (k l : Fin d) (τ : Matrix.SymmFrobenius (Fin d)) :
    symmCoordL k l τ = τ.toMatrix k l := rfl

private lemma lp_coeFn_finset_sum {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {μ : Measure α} (s : Finset ι) (f : ι → Lp E p μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero E p μ] with x hx; simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx hsum
    rw [Finset.sum_insert ha, hx, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def piLpMkL {d : ℕ} {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Fin d → (X →L[ℝ] Y)) : X →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ L i x)
      map_add' := fun x y ↦ PiLp.ext fun i ↦ map_add (L i) x y
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ map_smul (L i) c x }
    (∑ i : Fin d, ‖L i‖) fun x ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin d, ‖L i x‖ ^ 2
          ≤ ∑ i : Fin d, (‖L i‖ * ‖x‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((L i).le_opNorm x) 2
        _ ≤ (∑ i : Fin d, ‖L i‖ * ‖x‖) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ by positivity
        _ = ((∑ i : Fin d, ‖L i‖) * ‖x‖) ^ 2 := by rw [Finset.sum_mul])
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg x))

@[simp] private lemma piLpMkL_apply {d : ℕ} {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Fin d → (X →L[ℝ] Y)) (x : X) (i : Fin d) : piLpMkL L x i = L i x := rfl

end PrivateHelpers

/-! ### Section 1: Symmetric Tensor Hilbert Space `StressSpace Ω` ($Q$) -/

section StressSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The real Hilbert space $Q = L^2(\Omega; \mathbb{S}^d)$ of square-integrable second-order
symmetric tensor fields on $\Omega \subseteq \mathbb{R}^d$, endowed with the $L^2$ Frobenius inner
product $(\boldsymbol{\sigma}, \boldsymbol{\tau})_Q = \int_\Omega \boldsymbol{\sigma}(x) \cdot
\boldsymbol{\tau}(x)\,dx$. -/
abbrev StressSpace {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  MeasureTheory.Lp (Matrix.SymmFrobenius (Fin d)) 2
    (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Second-countability of `StressSpace Ω`. -/
instance instSecondCountableTopologyStressSpace : SecondCountableTopology (StressSpace Ω) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  infer_instance

/-- Integral representation of the inner product on `StressSpace Ω` over `Ω`. -/
theorem inner_stressSpace_eq_setIntegral (σ τ : StressSpace Ω) :
    ⟪σ, τ⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪σ x, τ x⟫_ℝ :=
  MeasureTheory.L2.inner_def σ τ

/-- Entrywise integral representation of the inner product on `StressSpace Ω`. -/
theorem inner_stressSpace_eq_setIntegral_sum (σ τ : StressSpace Ω) :
    ⟪σ, τ⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ i : Fin d, ∑ j : Fin d, (σ x).toMatrix i j * (τ x).toMatrix i j := by
  rw [inner_stressSpace_eq_setIntegral]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (σ x).inner_eq_sum (τ x))

/-- Integral representation of the squared norm on `StressSpace Ω` over `Ω`. -/
theorem norm_stressSpace_sq_eq_setIntegral (σ : StressSpace Ω) :
    ‖σ‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖σ x‖ ^ 2 :=
  (MeasureTheory.Lp.integral_norm_sq_eq_norm_sq σ).symm

/-- Entrywise integral representation of the squared norm on `StressSpace Ω`. -/
theorem norm_stressSpace_sq_eq_setIntegral_sum (σ : StressSpace Ω) :
    ‖σ‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ i : Fin d, ∑ j : Fin d, (σ x).toMatrix i j ^ 2 := by
  rw [norm_stressSpace_sq_eq_setIntegral]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (σ x).norm_sq_eq_sum_sq)

end StressSpace

/-! ### Section 2: Symmetric Strain Operator into `StressSpace Ω` (`symmStrainQ`) -/

section SymmStrainQ

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private def symmBasisLpL (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] StressSpace Ω :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (symmBasis i j)).compLpL 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Continuous linear symmetric strain operator $\boldsymbol{\varepsilon} : H^1(\Omega)^d \to Q$
valuing in `StressSpace Ω`, constructed from `TauCeti.PDE.sobolevSymmStrainL`. -/
def symmStrainQ : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] StressSpace Ω :=
  ∑ i : Fin d, ∑ j : Fin d, (symmBasisLpL Ω i j).comp
    ((PiLp.proj 2 _ j).comp ((PiLp.proj 2 _ i).comp TauCeti.PDE.sobolevSymmStrainL))

/-- Almost everywhere on `Ω`, `(symmStrainQ u x).toMatrix i j` agrees with
`TauCeti.PDE.sobolevSymmStrainL u i j x`. -/
theorem toMatrix_symmStrainQ_ae (u : TauCeti.PDE.SobolevH1Vec Ω) (i j : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (symmStrainQ u x).toMatrix i j = TauCeti.PDE.sobolevSymmStrainL u i j x := by
  let F (p q : Fin d) : StressSpace Ω := symmBasisLpL Ω p q (TauCeti.PDE.sobolevSymmStrainL u p q)
  have hdef : symmStrainQ u = ∑ p : Fin d, ∑ q : Fin d, F p q := by
    simp only [symmStrainQ, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, F]
  have h1 : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      symmStrainQ u x = ∑ p : Fin d, (∑ q : Fin d, F p q) x := by
    rw [hdef]; exact lp_coeFn_finset_sum Finset.univ _
  have h2 (p : Fin d) := lp_coeFn_finset_sum Finset.univ (fun q ↦ F p q)
  have h3 (p q : Fin d) := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (symmBasis p q)).coeFn_compLpL (TauCeti.PDE.sobolevSymmStrainL u p q)
  filter_upwards [h1, ae_all_iff.mpr h2, ae_all_iff.mpr fun p ↦ ae_all_iff.mpr (h3 p)]
    with x hx1 hx2 hx3
  have hsum_x : symmStrainQ u x = ∑ p : Fin d, ∑ q : Fin d,
      TauCeti.PDE.sobolevSymmStrainL u p q x • symmBasis p q := by
    rw [hx1]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hx2 p]; exact Finset.sum_congr rfl fun q _ ↦ hx3 p q
  rw [hsum_x]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    toMatrix_symmBasis_apply]
  rw [sum_mul_symmDelta, TauCeti.PDE.sobolevSymmStrainL_symm u j i]; ring

/-- `EventuallyEq` form of `toMatrix_symmStrainQ_ae`. -/
theorem toMatrix_symmStrainQ_ae_eq (u : TauCeti.PDE.SobolevH1Vec Ω) (i j : Fin d) :
    (fun x ↦ (symmStrainQ u x).toMatrix i j) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      TauCeti.PDE.sobolevSymmStrainL u i j :=
  toMatrix_symmStrainQ_ae u i j

/-- `symmStrainQ` preserves the $L^2$ Frobenius inner product of
`TauCeti.PDE.sobolevSymmStrainL`. -/
theorem inner_symmStrainQ (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    ⟪symmStrainQ u, symmStrainQ v⟫_ℝ =
      ⟪TauCeti.PDE.sobolevSymmStrainL u, TauCeti.PDE.sobolevSymmStrainL v⟫_ℝ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hreal (a b : ℝ) : inner ℝ a b = b * a := by rw [RCLike.inner_apply, conj_trivial]
  rw [inner_stressSpace_eq_setIntegral_sum]
  have hae : ∀ᵐ x ∂μ,
      (∑ i : Fin d, ∑ j : Fin d, (symmStrainQ u x).toMatrix i j * (symmStrainQ v x).toMatrix i j) =
        ∑ i : Fin d, ∑ j : Fin d,
          TauCeti.PDE.sobolevSymmStrainL u i j x * TauCeti.PDE.sobolevSymmStrainL v i j x := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (toMatrix_symmStrainQ_ae u i),
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (toMatrix_symmStrainQ_ae v i)] with x hxu hxv
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hxu i j, hxv i j]
  rw [integral_congr_ae hae]
  have hint (i j : Fin d) : Integrable
      (fun x ↦ TauCeti.PDE.sobolevSymmStrainL u i j x * TauCeti.PDE.sobolevSymmStrainL v i j x)
      μ :=
    (L2.integrable_inner (TauCeti.PDE.sobolevSymmStrainL v i j)
      (TauCeti.PDE.sobolevSymmStrainL u i j)).congr (Eventually.of_forall fun _ ↦ hreal _ _)
  rw [integral_finsetSum Finset.univ (fun i _ ↦
    integrable_finset_sum_real Finset.univ fun j _ ↦ hint i j), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hint i j), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ (mul_comm _ _).trans (hreal _ _).symm)

/-- Exact norm equality `‖symmStrainQ u‖ = ‖TauCeti.PDE.sobolevSymmStrainL u‖`. -/
@[simp, grind =] theorem norm_symmStrainQ (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖symmStrainQ u‖ = ‖TauCeti.PDE.sobolevSymmStrainL u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_symmStrainQ]

end SymmStrainQ

/-! ### Section 3: Clamped Displacement Hilbert Space `ClampedDisplacementSpace` ($V$) -/

/-- The clamped displacement Hilbert space $V = \{\mathbf{v} \in H^1(\Omega)^d : \gamma\mathbf{v} =
\mathbf{0} \text{ on } \Gamma_1\}$ on a connected bounded Lipschitz domain $\Omega \subset
\mathbb{R}^d$ ($d > 0$) with measurable clamping part $\Gamma_1 \subseteq \partial\Omega$ of
positive surface measure, endowed with the symmetric-strain inner product $(\mathbf{u},
\mathbf{v})_V = (\boldsymbol{\varepsilon}(\mathbf{u}), \boldsymbol{\varepsilon}(\mathbf{v}))_Q$. -/
@[ext]
structure ClampedDisplacementSpace {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁) :
    Type where
  /-- Underlying mixed-Dirichlet Sobolev vector field in `TauCeti.PDE.MixedDirichletH1Vec`. -/
  toMixed : TauCeti.PDE.MixedDirichletH1Vec hd hΩ Γ₁

section ClampedSpaceAPI

variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}

/-- `ClampedDisplacementSpace.toMixed` is injective. -/
theorem ClampedDisplacementSpace.toMixed_injective :
    Function.Injective (ClampedDisplacementSpace.toMixed (hd := hd) (hΩ := hΩ) (hconn := hconn)
      (hΓ₁_meas := hΓ₁_meas) (hΓ₁_sub := hΓ₁_sub) (hΓ₁_pos := hΓ₁_pos)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ClampedDisplacementSpace.mk h

/-- Zero displacement field in `ClampedDisplacementSpace`. -/
instance ClampedDisplacementSpace.instZero :
    Zero (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) := ⟨⟨0⟩⟩
/-- Addition of displacement fields in `ClampedDisplacementSpace`. -/
instance ClampedDisplacementSpace.instAdd :
    Add (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  ⟨fun u v ↦ ⟨u.toMixed + v.toMixed⟩⟩
/-- Negation of displacement fields in `ClampedDisplacementSpace`. -/
instance ClampedDisplacementSpace.instNeg :
    Neg (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) := ⟨fun u ↦ ⟨-u.toMixed⟩⟩
/-- Subtraction of displacement fields in `ClampedDisplacementSpace`. -/
instance ClampedDisplacementSpace.instSub :
    Sub (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  ⟨fun u v ↦ ⟨u.toMixed - v.toMixed⟩⟩
/-- Natural-number scalar multiplication on `ClampedDisplacementSpace`. -/
instance ClampedDisplacementSpace.instSMulNat :
    SMul ℕ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  ⟨fun n u ↦ ⟨n • u.toMixed⟩⟩
/-- Integer scalar multiplication on `ClampedDisplacementSpace`. -/
instance ClampedDisplacementSpace.instSMulInt :
    SMul ℤ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  ⟨fun n u ↦ ⟨n • u.toMixed⟩⟩
/-- Real scalar multiplication on `ClampedDisplacementSpace`. -/
instance ClampedDisplacementSpace.instSMulReal :
    SMul ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  ⟨fun c u ↦ ⟨c • u.toMixed⟩⟩

/-- Additive commutative group structure on `ClampedDisplacementSpace`. -/
instance ClampedDisplacementSpace.instAddCommGroup :
    AddCommGroup (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  Function.Injective.addCommGroup ClampedDisplacementSpace.toMixed
    ClampedDisplacementSpace.toMixed_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `ClampedDisplacementSpace`. -/
instance ClampedDisplacementSpace.instModuleReal :
    Module ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  Function.Injective.module ℝ ⟨⟨ClampedDisplacementSpace.toMixed, rfl⟩, fun _ _ ↦ rfl⟩
    ClampedDisplacementSpace.toMixed_injective fun _ _ ↦ rfl

@[simp, grind =] theorem ClampedDisplacementSpace.toMixed_zero :
    (0 : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos).toMixed = 0 := by rfl
@[simp, grind =] theorem ClampedDisplacementSpace.toMixed_add
    (u v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    (u + v).toMixed = u.toMixed + v.toMixed := by rfl
@[simp, grind =] theorem ClampedDisplacementSpace.toMixed_neg
    (u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    (-u).toMixed = -u.toMixed := by rfl
@[simp, grind =] theorem ClampedDisplacementSpace.toMixed_sub
    (u v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    (u - v).toMixed = u.toMixed - v.toMixed := by rfl
@[simp, grind =] theorem ClampedDisplacementSpace.toMixed_smul (c : ℝ)
    (u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    (c • u).toMixed = c • u.toMixed := by rfl

/-- Underlying `ℝ`-linear symmetric-strain map from `ClampedDisplacementSpace` into
`StressSpace Ω`. -/
@[expose] def ClampedDisplacementSpace.toStressLinear :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →ₗ[ℝ] StressSpace Ω where
  toFun u := symmStrainQ (u.toMixed : TauCeti.PDE.SobolevH1Vec Ω)
  map_add' _ _ := by simp [ClampedDisplacementSpace.toMixed_add]
  map_smul' _ _ := by simp [ClampedDisplacementSpace.toMixed_smul]

/-- `ClampedDisplacementSpace.toStressLinear` is injective by Korn's clamped first inequality. -/
theorem ClampedDisplacementSpace.toStressLinear_injective :
    Function.Injective (ClampedDisplacementSpace.toStressLinear (hd := hd) (hΩ := hΩ)
      (hconn := hconn) (hΓ₁_meas := hΓ₁_meas) (hΓ₁_sub := hΓ₁_sub) (hΓ₁_pos := hΓ₁_pos)) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu ↦ ?_
  obtain ⟨C, hC, hKorn⟩ :=
    TauCeti.PDE.korn_first_clamped_inequality hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
  have h0 : ‖TauCeti.PDE.sobolevSymmStrainL (u.toMixed : TauCeti.PDE.SobolevH1Vec Ω)‖ = 0 := by
    rw [← norm_symmStrainQ]; exact norm_eq_zero.mpr hu
  have hle := hKorn u.toMixed; rw [h0, zero_pow two_ne_zero] at hle
  have hsq : ‖u.toMixed‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hC) (sq_nonneg _))
  exact ClampedDisplacementSpace.ext (norm_eq_zero.mp hsq)

/-- Normed additive commutative group structure on `ClampedDisplacementSpace` with exact strain
norm `‖u‖ = ‖symmStrainQ (u.toMixed : SobolevH1Vec Ω)‖`. -/
instance ClampedDisplacementSpace.instNormedAddCommGroup :
    NormedAddCommGroup (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  NormedAddCommGroup.induced _ (StressSpace Ω) ClampedDisplacementSpace.toStressLinear
    ClampedDisplacementSpace.toStressLinear_injective

/-- Real inner product space structure on `ClampedDisplacementSpace` with strain inner product
`⟪u, v⟫_ℝ = ⟪symmStrainQ (u.toMixed : SobolevH1Vec Ω), symmStrainQ (v.toMixed : SobolevH1Vec Ω)⟫_ℝ`.
-/
instance ClampedDisplacementSpace.instInnerProductSpace :
    InnerProductSpace ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) where
  norm_smul_le r u := by
    change ‖(r • u).toStressLinear‖ ≤ ‖r‖ * ‖u.toStressLinear‖
    rw [map_smul]; exact norm_smul_le r u.toStressLinear
  inner u v := ⟪u.toStressLinear, v.toStressLinear⟫_ℝ
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner u.toStressLinear
  conj_inner_symm u v := InnerProductSpace.conj_inner_symm u.toStressLinear v.toStressLinear
  add_left u v w := by
    change ⟪(u + v).toStressLinear, w.toStressLinear⟫_ℝ = _
    rw [map_add]; exact InnerProductSpace.add_left _ _ _
  smul_left u v r := by
    change ⟪(r • u).toStressLinear, v.toStressLinear⟫_ℝ = _
    rw [map_smul]; exact InnerProductSpace.smul_left _ _ r

/-- Definitional formula for the strain inner product on `ClampedDisplacementSpace`. -/
theorem ClampedDisplacementSpace.inner_def
    (u v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ⟪u, v⟫_ℝ = ⟪symmStrainQ (u.toMixed : TauCeti.PDE.SobolevH1Vec Ω),
      symmStrainQ (v.toMixed : TauCeti.PDE.SobolevH1Vec Ω)⟫_ℝ := by rfl

/-- Definitional formula for the strain norm on `ClampedDisplacementSpace`. -/
theorem ClampedDisplacementSpace.norm_def
    (u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ‖u‖ = ‖symmStrainQ (u.toMixed : TauCeti.PDE.SobolevH1Vec Ω)‖ := by rfl

/-- The strain norm on `ClampedDisplacementSpace` is bounded by `‖u.toMixed‖`. -/
theorem ClampedDisplacementSpace.norm_le_norm_toMixed
    (u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ‖u‖ ≤ ‖u.toMixed‖ := by
  rw [ClampedDisplacementSpace.norm_def, norm_symmStrainQ]
  refine (TauCeti.PDE.norm_sobolevSymmStrainL_le_norm_sobolevGradL _).trans
    (le_of_sq_le_sq ?_ (norm_nonneg u.toMixed))
  rw [← Submodule.norm_coe u.toMixed, TauCeti.PDE.norm_sobolevH1Vec_sq_eq]
  linarith [sq_nonneg (‖TauCeti.PDE.sobolevH1VecValueL (u.toMixed : TauCeti.PDE.SobolevH1Vec Ω)‖)]

/-- Topological linear equivalence between `ClampedDisplacementSpace` and
`TauCeti.PDE.MixedDirichletH1Vec hd hΩ Γ₁` induced by Korn's clamped first inequality. -/
def equivMixedDirichlet :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos ≃L[ℝ]
      TauCeti.PDE.MixedDirichletH1Vec hd hΩ Γ₁ where
  toFun := ClampedDisplacementSpace.toMixed
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ClampedDisplacementSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    obtain ⟨C, hC, hKorn⟩ :=
      TauCeti.PDE.korn_first_clamped_inequality hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
    let fwd : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →ₗ[ℝ]
        TauCeti.PDE.MixedDirichletH1Vec hd hΩ Γ₁ :=
      ⟨⟨ClampedDisplacementSpace.toMixed, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    exact AddMonoidHomClass.continuous_of_bound fwd (1 / √C) fun u ↦ le_of_sq_le_sq (by
      change ‖u.toMixed‖ ^ 2 ≤ (1 / √C * ‖u‖) ^ 2
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hC.le, one_div_mul_eq_div,
        le_div_iff₀ hC, mul_comm]
      simpa only [ClampedDisplacementSpace.norm_def, norm_symmStrainQ] using hKorn u.toMixed)
      (by positivity)
  continuous_invFun := by
    let inv : TauCeti.PDE.MixedDirichletH1Vec hd hΩ Γ₁ →ₗ[ℝ]
        ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos :=
      ⟨⟨ClampedDisplacementSpace.mk, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    exact AddMonoidHomClass.continuous_of_bound inv 1 fun w ↦ by
      rw [one_mul]; exact ClampedDisplacementSpace.norm_le_norm_toMixed ⟨w⟩

@[simp, grind =] theorem equivMixedDirichlet_apply
    (u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    equivMixedDirichlet u = u.toMixed := by rfl

@[simp, grind =] theorem equivMixedDirichlet_symm_apply
    (w : TauCeti.PDE.MixedDirichletH1Vec hd hΩ Γ₁) :
    (equivMixedDirichlet (hd := hd) (hΩ := hΩ) (hconn := hconn)
      (hΓ₁_meas := hΓ₁_meas) (hΓ₁_sub := hΓ₁_sub) (hΓ₁_pos := hΓ₁_pos)).symm w = ⟨w⟩ := by rfl

/-- Completeness of `ClampedDisplacementSpace` under the strain norm. -/
instance ClampedDisplacementSpace.instCompleteSpace :
    CompleteSpace (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) := by
  let e : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos ≃L[ℝ]
      TauCeti.PDE.MixedDirichletH1Vec hd hΩ Γ₁ := equivMixedDirichlet
  let ue : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos ≃ᵤ
      TauCeti.PDE.MixedDirichletH1Vec hd hΩ Γ₁ :=
    ⟨e.toEquiv, e.toContinuousLinearMap.uniformContinuous,
      e.symm.toContinuousLinearMap.uniformContinuous⟩
  exact (completeSpace_congr ue.isUniformEmbedding).mpr inferInstance

/-- Linear isometry $\boldsymbol{\varepsilon} : V \hookrightarrow Q$ embedding
`ClampedDisplacementSpace` isometrically into `StressSpace Ω`. -/
def strainIsometry :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →ₗᵢ[ℝ] StressSpace Ω :=
  ⟨ClampedDisplacementSpace.toStressLinear, fun _ ↦ rfl⟩

/-- Definitional formula for `strainIsometry`. -/
theorem strainIsometry_def (u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    strainIsometry u = symmStrainQ (u.toMixed : TauCeti.PDE.SobolevH1Vec Ω) := by rfl

@[simp, grind =] theorem strainIsometry_apply
    (u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    strainIsometry u = symmStrainQ (u.toMixed : TauCeti.PDE.SobolevH1Vec Ω) := by rfl

/-- Second-countability of `ClampedDisplacementSpace`, induced via `strainIsometry`. -/
instance ClampedDisplacementSpace.instSecondCountableTopology :
    SecondCountableTopology (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  (strainIsometry (hd := hd) (hΩ := hΩ) (hconn := hconn) (hΓ₁_meas := hΓ₁_meas)
    (hΓ₁_sub := hΓ₁_sub) (hΓ₁_pos := hΓ₁_pos)).isometry.isEmbedding.secondCountableTopology

/-- Separability of `ClampedDisplacementSpace`. -/
instance ClampedDisplacementSpace.instSeparableSpace :
    SeparableSpace (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  inferInstance

/-- Continuous linear symmetric strain operator $\boldsymbol{\varepsilon} : V \to Q$. -/
def strainOp :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] StressSpace Ω :=
  strainIsometry.toContinuousLinearMap

/-- Definitional formula for `strainOp`. -/
theorem strainOp_def :
    (strainOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _) =
      strainIsometry.toContinuousLinearMap := by rfl

/-- Evaluation of `strainOp` via `symmStrainQ`. -/
theorem strainOp_apply (u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    strainOp u = symmStrainQ (u.toMixed : TauCeti.PDE.SobolevH1Vec Ω) := by rfl

/-- Strain inner product identity $(\mathbf{u}, \mathbf{v})_V =
(\boldsymbol{\varepsilon}(\mathbf{u}), \boldsymbol{\varepsilon}(\mathbf{v}))_Q$. -/
@[simp, grind =] theorem inner_eq_inner_strainOp
    (u v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ⟪u, v⟫_ℝ = ⟪strainOp u, strainOp v⟫_ℝ := by rfl

/-- Integral formula for the inner product on `ClampedDisplacementSpace`. -/
theorem inner_clampedDisplacementSpace_eq_setIntegral
    (u v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ⟪u, v⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪strainOp u x, strainOp v x⟫_ℝ :=
  inner_stressSpace_eq_setIntegral (strainOp u) (strainOp v)

/-- Strain norm identity $\|\boldsymbol{\varepsilon}(\mathbf{v})\|_Q = \|\mathbf{v}\|_V$. -/
@[simp, grind =] theorem norm_strainOp
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ‖strainOp v‖ = ‖v‖ := by rfl

/-- Symmetric form $\|\mathbf{v}\|_V = \|\boldsymbol{\varepsilon}(\mathbf{v})\|_Q$. -/
theorem norm_eq_norm_strainOp
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ‖v‖ = ‖strainOp v‖ := by rfl

/-- `strainOp` is injective on `ClampedDisplacementSpace`. -/
theorem strainOp_injective :
    Function.Injective (strainOp :
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] StressSpace Ω) :=
  ClampedDisplacementSpace.toStressLinear_injective

/-- Continuous linear inclusion `ClampedDisplacementSpace →L[ℝ] SobolevH1Vec Ω`. -/
def toSobolevOp :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
      TauCeti.PDE.SobolevH1Vec Ω :=
  (TauCeti.PDE.mixedDirichletSubmodule hd hΩ Γ₁).subtypeL.comp
    equivMixedDirichlet.toContinuousLinearMap

/-- Definitional formula for `toSobolevOp`. -/
theorem toSobolevOp_def :
    (toSobolevOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _) =
      (TauCeti.PDE.mixedDirichletSubmodule hd hΩ Γ₁).subtypeL.comp
        equivMixedDirichlet.toContinuousLinearMap := by rfl

@[simp, grind =] theorem toSobolevOp_apply
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    toSobolevOp v = (v.toMixed : TauCeti.PDE.SobolevH1Vec Ω) := by rfl

/-! ### Section 4: Interior Value, Boundary Traces, Outward Normal, and Trace Inequality -/

/-- Continuous linear interior $L^2(\Omega)^d$ value projection on `ClampedDisplacementSpace`. -/
def displacementValueOp :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  TauCeti.PDE.sobolevH1VecValueL.comp toSobolevOp

/-- Definitional formula for `displacementValueOp`. -/
theorem displacementValueOp_def :
    (displacementValueOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _) =
      TauCeti.PDE.sobolevH1VecValueL.comp toSobolevOp := by rfl

@[simp, grind =] theorem displacementValueOp_apply
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) (i : Fin d) :
    displacementValueOp v i = TauCeti.W1p.value ((v.toMixed : TauCeti.PDE.SobolevH1Vec Ω) i) :=
  TauCeti.PDE.sobolevH1VecValueL_apply (v.toMixed : TauCeti.PDE.SobolevH1Vec Ω) i

/-- Continuous linear full boundary trace operator $\gamma : V \to L^2(\partial\Omega)^d$. -/
def boundaryTraceOp :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  (TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ).comp toSobolevOp

/-- Definitional formula for `boundaryTraceOp`. -/
theorem boundaryTraceOp_def :
    (boundaryTraceOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _) =
      (TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ).comp toSobolevOp := by rfl

@[simp, grind =] theorem boundaryTraceOp_apply
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) (i : Fin d) :
    boundaryTraceOp v i =
      TauCeti.PDE.frontierTraceEuclidL hd hΩ ((v.toMixed : TauCeti.PDE.SobolevH1Vec Ω) i) :=
  TauCeti.PDE.vecFrontierTraceEuclidL_apply hd hΩ (v.toMixed : TauCeti.PDE.SobolevH1Vec Ω) i

/-- Every `v : ClampedDisplacementSpace` has vanishing partial boundary trace on `Γ₁`. -/
@[simp, grind =] theorem vecPartialBoundaryTraceL_toMixed_eq_zero
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    TauCeti.PDE.vecPartialBoundaryTraceL hd hΩ Γ₁ (v.toMixed : TauCeti.PDE.SobolevH1Vec Ω) = 0 :=
  (TauCeti.PDE.mem_mixedDirichletSubmodule_iff hd hΩ Γ₁ _).mp v.toMixed.property

/-- Componentwise a.e. vanishing of `boundaryTraceOp v` on the clamped part `Γ₁`. -/
theorem boundaryTraceOp_ae_zero_on_clamped
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) (i : Fin d) :
    ∀ᵐ x ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₁,
      boundaryTraceOp v i x = 0 := by
  have hi : TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ₁
      ((v.toMixed : TauCeti.PDE.SobolevH1Vec Ω) i) = 0 := by
    simpa only [TauCeti.PDE.vecPartialBoundaryTraceL_apply, PiLp.zero_apply] using
      congrArg (fun w ↦ w i) (vecPartialBoundaryTraceL_toMixed_eq_zero v)
  filter_upwards [(TauCeti.PDE.partialBoundaryTraceL_ae_eq hd hΩ Γ₁
      ((v.toMixed : TauCeti.PDE.SobolevH1Vec Ω) i)).symm,
    hi ▸ Lp.coeFn_zero ℝ 2 _] with x hx1 hx0
  rw [boundaryTraceOp_apply, hx1, hx0]; rfl

/-- Continuous linear partial boundary trace operator $\gamma_{\Gamma_{\mathrm{part}}} : V \to
L^2(\Gamma_{\mathrm{part}})^d$. -/
def partialTraceOp (Γ_part : Set (EuclideanSpace ℝ (Fin d))) :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2
        ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
          Γ_part)) :=
  (TauCeti.PDE.vecPartialBoundaryTraceL hd hΩ Γ_part).comp toSobolevOp

/-- Definitional formula for `partialTraceOp`. -/
theorem partialTraceOp_def (Γ_part : Set (EuclideanSpace ℝ (Fin d))) :
    (partialTraceOp Γ_part :
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _) =
      (TauCeti.PDE.vecPartialBoundaryTraceL hd hΩ Γ_part).comp toSobolevOp := by rfl

@[simp, grind =] theorem partialTraceOp_apply (Γ_part : Set (EuclideanSpace ℝ (Fin d)))
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) (i : Fin d) :
    partialTraceOp Γ_part v i =
      TauCeti.PDE.partialBoundaryTraceL hd hΩ Γ_part ((v.toMixed : TauCeti.PDE.SobolevH1Vec Ω) i) :=
  TauCeti.PDE.vecPartialBoundaryTraceL_apply hd hΩ Γ_part (v.toMixed : TauCeti.PDE.SobolevH1Vec Ω) i

/-- `partialTraceOp Γ₁` vanishes identically on `ClampedDisplacementSpace`. -/
@[simp, grind =] theorem partialTraceOp_clamped_apply
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    partialTraceOp Γ₁ v = 0 :=
  vecPartialBoundaryTraceL_toMixed_eq_zero v

/-- Almost everywhere on `Γ_part`, `partialTraceOp Γ_part v i` agrees with `boundaryTraceOp v i`. -/
theorem partialTraceOp_ae_eq_boundaryTraceOp (Γ_part : Set (EuclideanSpace ℝ (Fin d)))
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) (i : Fin d) :
    partialTraceOp Γ_part v i =ᵐ[
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_part]
      boundaryTraceOp v i := by
  rw [partialTraceOp_apply, boundaryTraceOp_apply]
  exact TauCeti.PDE.partialBoundaryTraceL_ae_eq hd hΩ Γ_part
    ((v.toMixed : TauCeti.PDE.SobolevH1Vec Ω) i)

/-- Restricting the boundary trace to `Γ_part` does not increase the $L^2$ norm. -/
theorem norm_partialTraceOp_le_boundaryTraceOp (Γ_part : Set (EuclideanSpace ℝ (Fin d)))
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ‖partialTraceOp Γ_part v‖ ≤ ‖boundaryTraceOp v‖ := by
  simpa only [partialTraceOp_def, boundaryTraceOp_def, ContinuousLinearMap.comp_apply,
    toSobolevOp_apply] using
    TauCeti.PDE.norm_vecPartialBoundaryTraceL_le hd hΩ Γ_part
      (v.toMixed : TauCeti.PDE.SobolevH1Vec Ω)

/-- **Sobolev trace inequality on `ClampedDisplacementSpace`**: there exists $c_0 > 0$ depending
only on $\Omega$ and $\Gamma_1$ such that $\|\gamma\mathbf{v}\|_{L^2(\Gamma)^d} \le
c_0 \|\mathbf{v}\|_V$ for all $\mathbf{v} \in V$. -/
theorem exists_boundaryTraceOp_norm_le {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      ‖boundaryTraceOp v‖ ≤ c₀ * ‖v‖ := by
  let γ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _ := boundaryTraceOp
  exact ⟨‖γ‖ + 1, add_pos_of_nonneg_of_pos (norm_nonneg γ) zero_lt_one,
    fun v ↦ (γ.le_opNorm v).trans (by nlinarith [norm_nonneg v])⟩

/-- Canonical global Borel-measurable outward normal vector field $\boldsymbol{\nu} : \mathbb{R}^d
\to \mathbb{R}^d$ of an open set $\Omega \subseteq \mathbb{R}^d$, equal to De Giorgi's unit outer
normal on $\partial^*\Omega$ and $\mathbf{0}$ outside $\partial^*\Omega$. -/
def domainOutwardNormal {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  TauCeti.outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional formula for `domainOutwardNormal`. -/
theorem domainOutwardNormal_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    domainOutwardNormal Ω = TauCeti.outerNormalBorel volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Ω : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- `domainOutwardNormal Ω` is Borel measurable on $\mathbb{R}^d$. -/
@[fun_prop] theorem measurable_domainOutwardNormal (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Measurable (domainOutwardNormal Ω) :=
  TauCeti.measurable_outerNormalBorel

/-- Pointwise norm bound `‖domainOutwardNormal Ω x‖ ≤ 1` for every `x ∈ ℝ^d`. -/
theorem norm_domainOutwardNormal_le_one (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ‖domainOutwardNormal Ω x‖ ≤ 1 := by
  by_cases hx : x ∈ TauCeti.reducedBoundary volume (⊤ : Opens _) (Ω : Set _)
  · rw [domainOutwardNormal_def, TauCeti.outerNormalBorel_of_mem hx, TauCeti.norm_outerNormal hx]
  · rw [domainOutwardNormal_def, TauCeti.outerNormalBorel_of_notMem hx, norm_zero]
    exact zero_le_one

private lemma domainOutwardNormal_pythagorean (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (x w : EuclideanSpace ℝ (Fin d)) :
    ‖w - ⟪w, domainOutwardNormal Ω x⟫_ℝ • domainOutwardNormal Ω x‖ ^ 2 +
      ⟪w, domainOutwardNormal Ω x⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
  by_cases hx : x ∈ TauCeti.reducedBoundary volume (⊤ : Opens _) (Ω : Set _)
  · have hν : ‖domainOutwardNormal Ω x‖ = 1 := by
      rw [domainOutwardNormal_def, TauCeti.outerNormalBorel_of_mem hx, TauCeti.norm_outerNormal hx]
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hν]; ring
  · have hν : domainOutwardNormal Ω x = 0 := by
      rw [domainOutwardNormal_def, TauCeti.outerNormalBorel_of_notMem hx]
    simp [hν]

private lemma memLp_normalCoord (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    MemLp (fun x ↦ (domainOutwardNormal Ω x).ofLp i) ⊤ μ :=
  MeasureTheory.memLp_top_of_bound
    (((EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_domainOutwardNormal Ω)).aestronglyMeasurable) 1
    (Eventually.of_forall fun x ↦ (PiLp.norm_apply_le (domainOutwardNormal Ω x) i).trans
      (norm_domainOutwardNormal_le_one Ω x))

private def normalCoordLp (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (i : Fin d) : Lp ℝ ⊤ μ :=
  (memLp_normalCoord Ω μ i).toLp (fun x ↦ (domainOutwardNormal Ω x).ofLp i)

private def mulNormalCoordL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (i : Fin d) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2 (normalCoordLp Ω μ i)

private lemma coeFn_mulNormalCoordL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (i : Fin d) (g : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, mulNormalCoordL Ω μ i g x = (domainOutwardNormal Ω x).ofLp i * g x := by
  have hν : (normalCoordLp Ω μ i : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
      fun x ↦ (domainOutwardNormal Ω x).ofLp i := (memLp_normalCoord Ω μ i).coeFn_toLp
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (normalCoordLp Ω μ i) g,
    hν] with x hx hνx
  rw [mulNormalCoordL, ContinuousLinearMap.holderL_apply_apply]; exact hx.trans (by simp [hνx])

/-- Continuous linear normal boundary trace operator $v_\nu = \gamma\mathbf{v} \cdot
\boldsymbol{\nu} \in L^2(\Gamma_{\mathrm{part}})$ on `ClampedDisplacementSpace`. -/
def normalTraceOp (Γ_part : Set (EuclideanSpace ℝ (Fin d))) :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
      Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
        Γ_part) :=
  let μ_Γ := (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _)).restrict Γ_part
  (∑ i : Fin d, (mulNormalCoordL Ω μ_Γ i).comp (PiLp.proj 2 _ i)).comp (partialTraceOp Γ_part)

/-- Almost everywhere on `Γ_part`, `normalTraceOp Γ_part v` equals
`⟪WithLp.toLp 2 (fun i ↦ partialTraceOp Γ_part v i x), domainOutwardNormal Ω x⟫_ℝ`. -/
theorem normalTraceOp_ae_eq (Γ_part : Set (EuclideanSpace ℝ (Fin d)))
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ∀ᵐ x ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
        Γ_part,
      normalTraceOp Γ_part v x =
        ⟪WithLp.toLp 2 (fun i : Fin d ↦ partialTraceOp Γ_part v i x),
          domainOutwardNormal Ω x⟫_ℝ := by
  let μ_Γ := (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _)).restrict Γ_part
  have hdef : normalTraceOp Γ_part v =
      ∑ i : Fin d, mulNormalCoordL Ω μ_Γ i (partialTraceOp Γ_part v i) := by
    rw [normalTraceOp, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply]; rfl
  have hsum : ∀ᵐ x ∂μ_Γ, normalTraceOp Γ_part v x =
      ∑ i : Fin d, mulNormalCoordL Ω μ_Γ i (partialTraceOp Γ_part v i) x := by
    rw [hdef]; exact lp_coeFn_finset_sum Finset.univ _
  filter_upwards [hsum, ae_all_iff.mpr fun i : Fin d ↦
    coeFn_mulNormalCoordL Ω μ_Γ i (partialTraceOp Γ_part v i)] with x hx hcoord
  rw [hx, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]; simp [RCLike.inner_apply]

/-- Continuous linear tangential boundary trace operator $\mathbf{v}_\tau = \gamma\mathbf{v} -
v_\nu \boldsymbol{\nu} \in L^2(\Gamma_{\mathrm{part}})^d$ on `ClampedDisplacementSpace`. -/
def tangentialTraceOp (Γ_part : Set (EuclideanSpace ℝ (Fin d))) :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2
        ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
          Γ_part)) :=
  let μ_Γ := (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _)).restrict Γ_part
  piLpMkL fun i : Fin d ↦
    (PiLp.proj 2 (fun _ : Fin d ↦ Lp ℝ 2 μ_Γ) i).comp (partialTraceOp Γ_part) -
      (mulNormalCoordL Ω μ_Γ i).comp (normalTraceOp Γ_part)

/-- Almost everywhere on `Γ_part`, component `i` of `tangentialTraceOp Γ_part v` equals
`partialTraceOp Γ_part v i x - normalTraceOp Γ_part v x * (domainOutwardNormal Ω x).ofLp i`. -/
theorem tangentialTraceOp_ae_eq (Γ_part : Set (EuclideanSpace ℝ (Fin d)))
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) (i : Fin d) :
    ∀ᵐ x ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
        Γ_part,
      tangentialTraceOp Γ_part v i x =
        partialTraceOp Γ_part v i x -
          normalTraceOp Γ_part v x * (domainOutwardNormal Ω x).ofLp i := by
  let μ_Γ := (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _)).restrict Γ_part
  have hdef : tangentialTraceOp Γ_part v i =
      partialTraceOp Γ_part v i - mulNormalCoordL Ω μ_Γ i (normalTraceOp Γ_part v) := by rfl
  filter_upwards [Lp.coeFn_sub (partialTraceOp Γ_part v i)
      (mulNormalCoordL Ω μ_Γ i (normalTraceOp Γ_part v)),
    coeFn_mulNormalCoordL Ω μ_Γ i (normalTraceOp Γ_part v)] with x hsub hmul
  rw [hdef, hsub, Pi.sub_apply, hmul, mul_comm]

/-- Orthogonal $L^2(\Gamma_{\mathrm{part}})$ decomposition
`‖tangentialTraceOp Γ_part v‖ ^ 2 + ‖normalTraceOp Γ_part v‖ ^ 2 = ‖partialTraceOp Γ_part v‖ ^ 2`.
-/
theorem norm_tangentialTraceOp_sq_add_norm_normalTraceOp_sq
    (Γ_part : Set (EuclideanSpace ℝ (Fin d)))
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ‖tangentialTraceOp Γ_part v‖ ^ 2 + ‖normalTraceOp Γ_part v‖ ^ 2 =
      ‖partialTraceOp Γ_part v‖ ^ 2 := by
  let μ_Γ := (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _)).restrict Γ_part
  have hsq (g : Lp ℝ 2 μ_Γ) : ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ_Γ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq g]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hint (g : Lp ℝ 2 μ_Γ) : Integrable (fun x ↦ (g x) ^ 2) μ_Γ :=
    ((Lp.memLp g).norm.integrable_sq).congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp_rw [hsq]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint (tangentialTraceOp Γ_part v i)),
    ← integral_finsetSum Finset.univ (fun i _ ↦ hint (partialTraceOp Γ_part v i)),
    ← integral_add (integrable_finset_sum_real Finset.univ fun i _ ↦
      hint (tangentialTraceOp Γ_part v i)) (hint (normalTraceOp Γ_part v))]
  refine integral_congr_ae ?_
  filter_upwards [normalTraceOp_ae_eq Γ_part v,
    ae_all_iff.mpr (tangentialTraceOp_ae_eq Γ_part v)] with x hnorm htan
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ partialTraceOp Γ_part v i x)
  have h1 : (∑ i : Fin d, (tangentialTraceOp Γ_part v i x) ^ 2) =
      ‖w - ⟪w, domainOutwardNormal Ω x⟫_ℝ • domainOutwardNormal Ω x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [htan i, hnorm, Real.norm_eq_abs, sq_abs]; simp [w, smul_eq_mul]
  have h2 : (∑ i : Fin d, (partialTraceOp Γ_part v i x) ^ 2) = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [w, Real.norm_eq_abs, sq_abs]
  rw [h1, hnorm, h2]; exact domainOutwardNormal_pythagorean Ω x w

/-- `‖normalTraceOp Γ_part v‖` is bounded by `‖partialTraceOp Γ_part v‖`. -/
theorem norm_normalTraceOp_le_partialTraceOp (Γ_part : Set (EuclideanSpace ℝ (Fin d)))
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ‖normalTraceOp Γ_part v‖ ≤ ‖partialTraceOp Γ_part v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [norm_tangentialTraceOp_sq_add_norm_normalTraceOp_sq Γ_part v,
    sq_nonneg ‖tangentialTraceOp Γ_part v‖]

/-- `‖normalTraceOp Γ_part v‖` is bounded by `‖boundaryTraceOp v‖`. -/
theorem norm_normalTraceOp_le_boundaryTraceOp (Γ_part : Set (EuclideanSpace ℝ (Fin d)))
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ‖normalTraceOp Γ_part v‖ ≤ ‖boundaryTraceOp v‖ :=
  (norm_normalTraceOp_le_partialTraceOp Γ_part v).trans
    (norm_partialTraceOp_le_boundaryTraceOp Γ_part v)

/-- `‖tangentialTraceOp Γ_part v‖` is bounded by `‖boundaryTraceOp v‖`. -/
theorem norm_tangentialTraceOp_le_boundaryTraceOp (Γ_part : Set (EuclideanSpace ℝ (Fin d)))
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ‖tangentialTraceOp Γ_part v‖ ≤ ‖boundaryTraceOp v‖ := by
  refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans (norm_partialTraceOp_le_boundaryTraceOp Γ_part v)
  linarith [norm_tangentialTraceOp_sq_add_norm_normalTraceOp_sq Γ_part v,
    sq_nonneg ‖normalTraceOp Γ_part v‖]

/-! ### Section 5: Continuous Linear Left Inverse to the Strain Operator -/

/-- The range of `strainIsometry` is a complete subspace of `StressSpace Ω`. -/
instance completeSpace_range_strainIsometry :
    CompleteSpace (strainIsometry (hd := hd) (hΩ := hΩ) (hconn := hconn)
      (hΓ₁_meas := hΓ₁_meas) (hΓ₁_sub := hΓ₁_sub) (hΓ₁_pos := hΓ₁_pos)).range := by
  let e := (strainIsometry (hd := hd) (hΩ := hΩ) (hconn := hconn)
    (hΓ₁_meas := hΓ₁_meas) (hΓ₁_sub := hΓ₁_sub) (hΓ₁_pos := hΓ₁_pos)).equivRange
  exact (e.isometry.isUniformInducing.completeSpace_congr e.surjective).mp inferInstance

/-- The range $\boldsymbol{\varepsilon}(V) \subseteq Q$ of `strainOp` is norm-closed in
`StressSpace Ω`. -/
theorem isClosed_range_strainOp :
    IsClosed (Set.range (strainOp :
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] StressSpace Ω)) := by
  let K := (strainIsometry :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →ₗᵢ[ℝ] StressSpace Ω).range
  have heq : Set.range (strainOp :
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] StressSpace Ω) =
      (K : Set (StressSpace Ω)) := by rfl
  rw [heq]; exact (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace K)).isClosed

/-- Continuous linear left-inverse operator $G : Q \to V$ to `strainOp`, defined via orthogonal
projection onto the closed range $\boldsymbol{\varepsilon}(V) \subseteq Q$. -/
def strainLeftInverseOp :
    StressSpace Ω →L[ℝ] ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos :=
  let ι : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →ₗᵢ[ℝ] StressSpace Ω :=
    strainIsometry
  ι.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ι.range.orthogonalProjectionOnto

/-- Definitional formula for `strainLeftInverseOp`. -/
theorem strainLeftInverseOp_def :
    (strainLeftInverseOp : StressSpace Ω →L[ℝ]
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) =
      (strainIsometry : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →ₗᵢ[ℝ]
        StressSpace Ω).equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (strainIsometry : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →ₗᵢ[ℝ]
          StressSpace Ω).range.orthogonalProjectionOnto := by rfl

/-- Applying `strainOp` after `strainLeftInverseOp` yields the orthogonal `starProjection` onto the
closed range $\boldsymbol{\varepsilon}(V) \subseteq Q$. -/
theorem strainOp_strainLeftInverseOp_eq_starProjection (ω : StressSpace Ω) :
    strainOp (strainLeftInverseOp (hd := hd) (hΩ := hΩ) (hconn := hconn)
      (hΓ₁_meas := hΓ₁_meas) (hΓ₁_sub := hΓ₁_sub) (hΓ₁_pos := hΓ₁_pos) ω) =
      (strainIsometry (hd := hd) (hΩ := hΩ) (hconn := hconn) (hΓ₁_meas := hΓ₁_meas)
        (hΓ₁_sub := hΓ₁_sub) (hΓ₁_pos := hΓ₁_pos)).range.starProjection ω := by
  let ι : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →ₗᵢ[ℝ] StressSpace Ω :=
    strainIsometry
  let y : ι.range := ι.range.orthogonalProjectionOnto ω
  have hy : ι (ι.equivRange.symm y) = (y : StressSpace Ω) := by
    rw [← ι.equivRange_apply_coe, LinearIsometryEquiv.apply_symm_apply]
  exact hy

/-- `strainLeftInverseOp` is a left inverse to `strainOp`: $G(\boldsymbol{\varepsilon}(\mathbf{u}))
= \mathbf{u}$ for every $\mathbf{u} \in V$. -/
@[simp, grind =] theorem strainLeftInverseOp_strainOp
    (u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    strainLeftInverseOp (strainOp u) = u := by
  apply strainOp_injective; rw [strainOp_strainLeftInverseOp_eq_starProjection]
  exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range.mpr ⟨u, rfl⟩)

/-- `strainLeftInverseOp` is nonexpansive: $\|G\boldsymbol{\omega}\|_V \le
\|\boldsymbol{\omega}\|_Q$ for all $\boldsymbol{\omega} \in Q$. -/
theorem norm_strainLeftInverseOp_le {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    (ω : StressSpace Ω) :
    ‖strainLeftInverseOp (hd := hd) (hΩ := hΩ) (hconn := hconn)
      (hΓ₁_meas := hΓ₁_meas) (hΓ₁_sub := hΓ₁_sub) (hΓ₁_pos := hΓ₁_pos) ω‖ ≤ ‖ω‖ := by
  rw [← norm_strainOp, strainOp_strainLeftInverseOp_eq_starProjection]
  exact Submodule.norm_starProjection_apply_le _ ω

/-- Orthogonal complement characterization of the closed strain range $\boldsymbol{\varepsilon}(V)
\subseteq Q$: $\boldsymbol{\omega} \in \boldsymbol{\varepsilon}(V)$ iff $\boldsymbol{\omega} \perp
\boldsymbol{\varepsilon}(V)^\perp$. -/
theorem mem_range_strainOp_iff_forall_inner_eq_zero {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    (ω : StressSpace Ω) :
    (∃ u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos, ω = strainOp u) ↔
      ∀ z : StressSpace Ω,
        (∀ v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
          ⟪z, strainOp v⟫_ℝ = 0) → ⟪ω, z⟫_ℝ = 0 := by
  let ι : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →ₗᵢ[ℝ] StressSpace Ω :=
    strainIsometry
  refine ⟨by rintro ⟨u, rfl⟩ z hz; rw [real_inner_comm]; exact hz u, fun horth ↦ ?_⟩
  have hmem : ω ∈ ι.rangeᗮᗮ := (Submodule.mem_orthogonal ι.rangeᗮ ω).mpr fun z hz ↦ by
    rw [real_inner_comm]; refine horth z fun v ↦ ?_
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal ι.range z).mp hz (strainOp v) (LinearMap.mem_range.mpr ⟨v, rfl⟩)
  rw [Submodule.orthogonal_orthogonal] at hmem
  rcases LinearMap.mem_range.mp hmem with ⟨u, hu⟩; exact ⟨u, hu.symm⟩

/-- **Existence of a continuous linear left inverse to the symmetric strain operator**: there exists
$G : Q \to V$ linear and continuous such that for all $\boldsymbol{\omega} \in Q$ and
$\mathbf{u} \in V$, $\boldsymbol{\omega} = \boldsymbol{\varepsilon}(\mathbf{u})$ implies
$\mathbf{u} = G\boldsymbol{\omega}$. -/
theorem exists_strain_leftInverse {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁) :
    ∃ G : StressSpace Ω →L[ℝ] ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      ∀ (ω : StressSpace Ω) (u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos),
        ω = strainOp u → u = G ω :=
  ⟨strainLeftInverseOp, fun _ u hω ↦ by rw [hω, strainLeftInverseOp_strainOp]⟩

end ClampedSpaceAPI

/-! ### Section 6: Fourth-Order Symmetric Tensor Space `FourthOrderTensorSpace` -/

section FourthOrderTensorSpace

/-- Ambient $L^\infty$ product space of fourth-order tensor component fields on $\Omega \subseteq
\mathbb{R}^d$. -/
abbrev FourthOrderCoeffSpace (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  PiLp ⊤ (fun _ : Fin d × Fin d × Fin d × Fin d ↦
    Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

/-- Closed $\mathbb{R}$-submodule of `FourthOrderCoeffSpace d Ω` obeying minor symmetry
$c_{ijkl} = c_{jikl}$ and major symmetry $c_{ijkl} = c_{klij}$ in $L^\infty(\Omega)$. -/
def fourthOrderTensorSubmodule (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (FourthOrderCoeffSpace d Ω) where
  carrier := {c | ∀ i j k l : Fin d,
    c (i, j, k, l) = c (j, i, k, l) ∧ c (i, j, k, l) = c (k, l, i, j)}
  zero_mem' := fun _ _ _ _ ↦ ⟨rfl, rfl⟩
  add_mem' := fun {a b} ha hb i j k l ↦ by
    simp only [PiLp.add_apply]
    exact ⟨by rw [(ha i j k l).1, (hb i j k l).1], by rw [(ha i j k l).2, (hb i j k l).2]⟩
  smul_mem' := fun r {a} ha i j k l ↦ by
    simp only [PiLp.smul_apply]; exact ⟨by rw [(ha i j k l).1], by rw [(ha i j k l).2]⟩

/-- The Banach space $\mathbf{Q}_\infty$ of essentially bounded fourth-order symmetric tensor fields
$\mathcal{C} = (c_{ijkl})$ on $\Omega \subseteq \mathbb{R}^d$ satisfying
$c_{ijkl} = c_{jikl} = c_{klij} \in L^\infty(\Omega)$, endowed with
$\|\mathcal{C}\|_{\mathbf{Q}_\infty} = \sup_{i,j,k,l} \|c_{ijkl}\|_{L^\infty(\Omega)}$. -/
abbrev FourthOrderTensorSpace (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  fourthOrderTensorSubmodule d Ω

@[simp, grind =] theorem mem_fourthOrderTensorSubmodule_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (c : FourthOrderCoeffSpace d Ω) :
    c ∈ fourthOrderTensorSubmodule d Ω ↔
      ∀ i j k l : Fin d, c (i, j, k, l) = c (j, i, k, l) ∧ c (i, j, k, l) = c (k, l, i, j) := by
  rfl

/-- `fourthOrderTensorSubmodule d Ω` is norm-closed in `FourthOrderCoeffSpace d Ω`. -/
theorem isClosed_fourthOrderTensorSubmodule (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsClosed (fourthOrderTensorSubmodule d Ω : Set (FourthOrderCoeffSpace d Ω)) := by
  have heq : (fourthOrderTensorSubmodule d Ω : Set (FourthOrderCoeffSpace d Ω)) =
      ⋂ (i : Fin d) (j : Fin d) (k : Fin d) (l : Fin d),
        {c | c (i, j, k, l) = c (j, i, k, l)} ∩ {c | c (i, j, k, l) = c (k, l, i, j)} := by
    ext c; simp [mem_fourthOrderTensorSubmodule_iff, Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
    isClosed_iInter fun l ↦
      (isClosed_eq (PiLp.continuous_apply ⊤ _ (i, j, k, l))
        (PiLp.continuous_apply ⊤ _ (j, i, k, l))).inter
      (isClosed_eq (PiLp.continuous_apply ⊤ _ (i, j, k, l))
        (PiLp.continuous_apply ⊤ _ (k, l, i, j)))

/-- `FourthOrderTensorSpace d Ω` is a complete Banach space over `ℝ`. -/
instance completeSpace_fourthOrderTensorSubmodule (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (FourthOrderTensorSpace d Ω) :=
  (isClosed_fourthOrderTensorSubmodule d Ω).completeSpace_coe

section FourthOrderAPI

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Component $c_{ijkl} \in L^\infty(\Omega)$ of $\mathcal{C} \in \mathbf{Q}_\infty$. -/
def fourthOrderEntry (𝒞 : FourthOrderTensorSpace d Ω) (i j k l : Fin d) :
    Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (𝒞 : FourthOrderCoeffSpace d Ω) (i, j, k, l)

/-- Definitional formula for `fourthOrderEntry`. -/
theorem fourthOrderEntry_def (𝒞 : FourthOrderTensorSpace d Ω) (i j k l : Fin d) :
    fourthOrderEntry 𝒞 i j k l = (𝒞 : FourthOrderCoeffSpace d Ω) (i, j, k, l) := by rfl

/-- Extensionality across all $(i, j, k, l)$ entries in $L^\infty(\Omega)$. -/
theorem fourthOrderTensorSpace_ext {𝒞₁ 𝒞₂ : FourthOrderTensorSpace d Ω}
    (h : ∀ i j k l : Fin d, fourthOrderEntry 𝒞₁ i j k l = fourthOrderEntry 𝒞₂ i j k l) :
    𝒞₁ = 𝒞₂ :=
  Subtype.ext <| PiLp.ext fun ⟨i, j, k, l⟩ ↦ h i j k l

@[simp, grind =] theorem fourthOrderEntry_zero (i j k l : Fin d) :
    fourthOrderEntry (0 : FourthOrderTensorSpace d Ω) i j k l = 0 := by rfl
@[simp, grind =] theorem fourthOrderEntry_add (𝒞₁ 𝒞₂ : FourthOrderTensorSpace d Ω)
    (i j k l : Fin d) :
    fourthOrderEntry (𝒞₁ + 𝒞₂) i j k l =
      fourthOrderEntry 𝒞₁ i j k l + fourthOrderEntry 𝒞₂ i j k l := by rfl
@[simp, grind =] theorem fourthOrderEntry_smul (r : ℝ) (𝒞 : FourthOrderTensorSpace d Ω)
    (i j k l : Fin d) :
    fourthOrderEntry (r • 𝒞) i j k l = r • fourthOrderEntry 𝒞 i j k l := by rfl

/-- Left minor symmetry $c_{ijkl} = c_{jikl}$ in $L^\infty(\Omega)$. -/
theorem fourthOrderEntry_symm_left (𝒞 : FourthOrderTensorSpace d Ω) (i j k l : Fin d) :
    fourthOrderEntry 𝒞 i j k l = fourthOrderEntry 𝒞 j i k l := (𝒞.property i j k l).1

/-- Major symmetry $c_{ijkl} = c_{klij}$ in $L^\infty(\Omega)$. -/
theorem fourthOrderEntry_symm_pair (𝒞 : FourthOrderTensorSpace d Ω) (i j k l : Fin d) :
    fourthOrderEntry 𝒞 i j k l = fourthOrderEntry 𝒞 k l i j := (𝒞.property i j k l).2

/-- Right minor symmetry $c_{ijkl} = c_{ijlk}$ in $L^\infty(\Omega)$. -/
theorem fourthOrderEntry_symm_right (𝒞 : FourthOrderTensorSpace d Ω) (i j k l : Fin d) :
    fourthOrderEntry 𝒞 i j k l = fourthOrderEntry 𝒞 i j l k := by
  rw [fourthOrderEntry_symm_pair 𝒞 i j k l, fourthOrderEntry_symm_left 𝒞 k l i j,
    fourthOrderEntry_symm_pair 𝒞 l k i j]

/-- Constructs an element of `FourthOrderTensorSpace d Ω` from an $L^\infty(\Omega)$ entry family
satisfying minor and major symmetries. -/
def mkFourthOrderTensor
    (c : Fin d → Fin d → Fin d → Fin d →
      Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hminor : ∀ i j k l : Fin d, c i j k l = c j i k l)
    (hmajor : ∀ i j k l : Fin d, c i j k l = c k l i j) : FourthOrderTensorSpace d Ω :=
  ⟨WithLp.toLp ⊤ (fun idx ↦ c idx.1 idx.2.1 idx.2.2.1 idx.2.2.2),
    fun i j k l ↦ ⟨hminor i j k l, hmajor i j k l⟩⟩

@[simp, grind =] theorem fourthOrderEntry_mkFourthOrderTensor
    (c : Fin d → Fin d → Fin d → Fin d →
      Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hminor : ∀ i j k l : Fin d, c i j k l = c j i k l)
    (hmajor : ∀ i j k l : Fin d, c i j k l = c k l i j) (i j k l : Fin d) :
    fourthOrderEntry (mkFourthOrderTensor c hminor hmajor) i j k l = c i j k l := by rfl

/-- Continuous linear map extracting component `(i, j, k, l)` of `FourthOrderTensorSpace d Ω`. -/
def fourthOrderEntryL (i j k l : Fin d) :
    FourthOrderTensorSpace d Ω →L[ℝ]
      Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (PiLp.proj ⊤ _ (i, j, k, l)).comp (fourthOrderTensorSubmodule d Ω).subtypeL

@[simp, grind =] theorem fourthOrderEntryL_apply (i j k l : Fin d)
    (𝒞 : FourthOrderTensorSpace d Ω) :
    fourthOrderEntryL i j k l 𝒞 = fourthOrderEntry 𝒞 i j k l := by rfl

/-- Every component norm `‖fourthOrderEntry 𝒞 i j k l‖` is bounded by `‖𝒞‖`. -/
theorem norm_fourthOrderEntry_le (𝒞 : FourthOrderTensorSpace d Ω) (i j k l : Fin d) :
    ‖fourthOrderEntry 𝒞 i j k l‖ ≤ ‖𝒞‖ := by
  rw [fourthOrderEntry_def, ← Submodule.norm_coe 𝒞]
  exact PiLp.norm_apply_le (𝒞 : FourthOrderCoeffSpace d Ω) (i, j, k, l)

/-- Supremum norm formula on `FourthOrderTensorSpace d Ω` via `⨆`. -/
theorem norm_fourthOrderTensorSpace_eq_ciSup (𝒞 : FourthOrderTensorSpace d Ω) :
    ‖𝒞‖ = ⨆ idx : Fin d × Fin d × Fin d × Fin d,
      ‖fourthOrderEntry 𝒞 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2‖ := by
  rw [← Submodule.norm_coe 𝒞, PiLp.norm_eq_ciSup]; rfl

/-- Exact finite-maximum norm formula $\|\mathcal{C}\|_{\mathbf{Q}_\infty} =
\max_{1 \le i,j,k,l \le d} \|c_{ijkl}\|_{L^\infty(\Omega)}$ when $d > 0$. -/
theorem norm_fourthOrderTensorSpace_eq_sup' (hd : 0 < d) (𝒞 : FourthOrderTensorSpace d Ω) :
    ‖𝒞‖ = Finset.univ.sup'
      (by have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd; exact Finset.univ_nonempty)
      (fun idx : Fin d × Fin d × Fin d × Fin d ↦
        ‖fourthOrderEntry 𝒞 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2‖) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [norm_fourthOrderTensorSpace_eq_ciSup, ← Finset.sup'_univ_eq_ciSup]

private def rankOneFourthL {d : ℕ} (i j k l : Fin d) :
    ℝ →L[ℝ] Matrix.SymmFrobenius (Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin d) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (ContinuousLinearMap.smulRight (symmCoordL k l) (symmBasis i j))

@[simp] private lemma rankOneFourthL_apply {d : ℕ} (i j k l : Fin d) (r : ℝ)
    (τ : Matrix.SymmFrobenius (Fin d)) :
    rankOneFourthL i j k l r τ = (r * τ.toMatrix k l) • symmBasis i j := by
  simp [rankOneFourthL, smul_smul]

/-- Continuous bilinear action $(\mathcal{C}, \boldsymbol{\tau}) \mapsto
\mathcal{C}\boldsymbol{\tau}$ of `FourthOrderTensorSpace d Ω` on `StressSpace Ω`, given almost
everywhere on $\Omega$ by $(\mathcal{C}\boldsymbol{\tau})_{ij}(x) =
\sum_{k,l=1}^d c_{ijkl}(x)\,\tau_{kl}(x)$. -/
def applyFourthOrderTensor :
    FourthOrderTensorSpace d Ω →L[ℝ] StressSpace Ω →L[ℝ] StressSpace Ω :=
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  ∑ idx : Fin d × Fin d × Fin d × Fin d,
    ((rankOneFourthL idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).holderL μ ⊤ 2 2).comp
      (fourthOrderEntryL idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)

/-- Almost everywhere on `Ω`, entry `(p, q)` of `(applyFourthOrderTensor 𝒞 τ x).toMatrix` equals
`∑ k : Fin d, ∑ l : Fin d, fourthOrderEntry 𝒞 p q k l x * (τ x).toMatrix k l`. -/
theorem toMatrix_applyFourthOrderTensor_ae (𝒞 : FourthOrderTensorSpace d Ω) (τ : StressSpace Ω)
    (p q : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (applyFourthOrderTensor 𝒞 τ x).toMatrix p q =
        ∑ k : Fin d, ∑ l : Fin d, fourthOrderEntry 𝒞 p q k l x * (τ x).toMatrix k l := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let H (idx : Fin d × Fin d × Fin d × Fin d) : StressSpace Ω :=
    ((rankOneFourthL idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).holderL μ ⊤ 2 2)
      (fourthOrderEntry 𝒞 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) τ
  have hdef : applyFourthOrderTensor 𝒞 τ = ∑ idx : Fin d × Fin d × Fin d × Fin d, H idx := by
    rw [applyFourthOrderTensor, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum,
      Finset.sum_apply]; rfl
  have h1 : ∀ᵐ x ∂μ, applyFourthOrderTensor 𝒞 τ x = ∑ idx, H idx x := by
    rw [hdef]; exact lp_coeFn_finset_sum Finset.univ H
  have h2 (idx : Fin d × Fin d × Fin d × Fin d) : ∀ᵐ x ∂μ,
      H idx x = (fourthOrderEntry 𝒞 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 x *
        (τ x).toMatrix idx.2.2.1 idx.2.2.2) • symmBasis idx.1 idx.2.1 := by
    filter_upwards [(rankOneFourthL idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).coeFn_holder (r := 2)
      (fourthOrderEntry 𝒞 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) τ] with x hx
    simpa [H] using hx
  filter_upwards [h1, ae_all_iff.mpr h2] with x hx1 hx2
  rw [hx1]
  have hmat : (∑ idx : Fin d × Fin d × Fin d × Fin d, H idx x).toMatrix p q =
      ∑ i : Fin d, ∑ j : Fin d,
        (∑ k : Fin d, ∑ l : Fin d, fourthOrderEntry 𝒞 i j k l x * (τ x).toMatrix k l) *
          symmDelta i j p q := by
    have hs : (∑ idx, H idx x) = ∑ idx : Fin d × Fin d × Fin d × Fin d,
        (fourthOrderEntry 𝒞 idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 x *
          (τ x).toMatrix idx.2.2.1 idx.2.2.2) • symmBasis idx.1 idx.2.1 :=
      Finset.sum_congr rfl fun idx _ ↦ hx2 idx
    rw [hs, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      toMatrix_symmBasis_apply, Finset.sum_mul]
  rw [hmat, sum_mul_symmDelta]
  have hsymm : (∑ k : Fin d, ∑ l : Fin d, fourthOrderEntry 𝒞 q p k l x * (τ x).toMatrix k l) =
      ∑ k : Fin d, ∑ l : Fin d, fourthOrderEntry 𝒞 p q k l x * (τ x).toMatrix k l :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [fourthOrderEntry_symm_left 𝒞 q p k l]
  rw [hsymm]; ring

/-- Pointwise a.e. Frobenius inner product of `applyFourthOrderTensor 𝒞 ω` against `τ`. -/
theorem inner_applyFourthOrderTensor_pointwise_ae (𝒞 : FourthOrderTensorSpace d Ω)
    (ω τ : StressSpace Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪applyFourthOrderTensor 𝒞 ω x, τ x⟫_ℝ =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          fourthOrderEntry 𝒞 i j k l x * (ω x).toMatrix k l * (τ x).toMatrix i j := by
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr
    (toMatrix_applyFourthOrderTensor_ae 𝒞 ω i)] with x hx
  rw [(applyFourthOrderTensor 𝒞 ω x).inner_eq_sum (τ x)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hx i j, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]

/-- Set-integral representation of `⟪applyFourthOrderTensor 𝒞 ω, τ⟫_ℝ` over `Ω`. -/
theorem inner_applyFourthOrderTensor_eq_setIntegral (𝒞 : FourthOrderTensorSpace d Ω)
    (ω τ : StressSpace Ω) :
    ⟪applyFourthOrderTensor 𝒞 ω, τ⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          fourthOrderEntry 𝒞 i j k l x * (ω x).toMatrix k l * (τ x).toMatrix i j := by
  rw [inner_stressSpace_eq_setIntegral]
  exact integral_congr_ae (inner_applyFourthOrderTensor_pointwise_ae 𝒞 ω τ)

/-- Self-adjointness (symmetry) of `applyFourthOrderTensor 𝒞` on `StressSpace Ω`:
`⟪applyFourthOrderTensor 𝒞 ω, τ⟫_ℝ = ⟪ω, applyFourthOrderTensor 𝒞 τ⟫_ℝ`. -/
theorem inner_applyFourthOrderTensor_symm (𝒞 : FourthOrderTensorSpace d Ω)
    (ω τ : StressSpace Ω) :
    ⟪applyFourthOrderTensor 𝒞 ω, τ⟫_ℝ = ⟪ω, applyFourthOrderTensor 𝒞 τ⟫_ℝ := by
  rw [real_inner_comm (applyFourthOrderTensor 𝒞 τ) ω,
    inner_applyFourthOrderTensor_eq_setIntegral, inner_applyFourthOrderTensor_eq_setIntegral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hswap (F : Fin d → Fin d → Fin d → Fin d → ℝ) :
      (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
    trans ∑ i, ∑ k, ∑ j, ∑ l, F i j k l
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    trans ∑ k, ∑ i, ∑ j, ∑ l, F i j k l
    · exact Finset.sum_comm
    trans ∑ k, ∑ i, ∑ l, ∑ j, F i j k l
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [fourthOrderEntry_symm_pair 𝒞 i j k l]; ring

/-- Uniform pointwise ellipticity predicate for $\mathcal{C} \in \mathbf{Q}_\infty$ with constant
$m > 0$: $\mathcal{C}(x, \boldsymbol{\tau}) \cdot \boldsymbol{\tau} \ge m \|\boldsymbol{\tau}\|^2$
for all $\boldsymbol{\tau} \in \mathbb{S}^d$ and almost every $x \in \Omega$. -/
def IsUniformlyEllipticTensor (m : ℝ) (𝒞 : FourthOrderTensorSpace d Ω) : Prop :=
  0 < m ∧ ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ∀ τ : Matrix.SymmFrobenius (Fin d),
      m * ‖τ‖ ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        fourthOrderEntry 𝒞 i j k l x * τ.toMatrix k l * τ.toMatrix i j

/-- Definitional formula for `IsUniformlyEllipticTensor`. -/
theorem isUniformlyEllipticTensor_def (m : ℝ) (𝒞 : FourthOrderTensorSpace d Ω) :
    IsUniformlyEllipticTensor m 𝒞 =
      (0 < m ∧ ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∀ τ : Matrix.SymmFrobenius (Fin d),
          m * ‖τ‖ ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            fourthOrderEntry 𝒞 i j k l x * τ.toMatrix k l * τ.toMatrix i j) := by rfl

@[simp, grind =] theorem isUniformlyEllipticTensor_iff (m : ℝ) (𝒞 : FourthOrderTensorSpace d Ω) :
    IsUniformlyEllipticTensor m 𝒞 ↔
      0 < m ∧ ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∀ τ : Matrix.SymmFrobenius (Fin d),
          m * ‖τ‖ ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            fourthOrderEntry 𝒞 i j k l x * τ.toMatrix k l * τ.toMatrix i j := by rfl

/-- Global $L^2(\Omega; \mathbb{S}^d)$ coercivity `m * ‖ω‖ ^ 2 ≤ ⟪applyFourthOrderTensor 𝒞 ω, ω⟫_ℝ`
deduced from `IsUniformlyEllipticTensor m 𝒞`. -/
theorem mul_norm_sq_le_inner_applyFourthOrderTensor {m : ℝ} {𝒞 : FourthOrderTensorSpace d Ω}
    (h𝒞 : IsUniformlyEllipticTensor m 𝒞) (ω : StressSpace Ω) :
    m * ‖ω‖ ^ 2 ≤ ⟪applyFourthOrderTensor 𝒞 ω, ω⟫_ℝ := by
  rw [norm_stressSpace_sq_eq_setIntegral, ← integral_const_mul, inner_stressSpace_eq_setIntegral]
  refine integral_mono_ae ((Lp.memLp ω).norm.integrable_sq.const_mul m)
    (L2.integrable_inner (applyFourthOrderTensor 𝒞 ω) ω) ?_
  filter_upwards [h𝒞.2, inner_applyFourthOrderTensor_pointwise_ae 𝒞 ω ω] with x hpt hinner
  rw [hinner]; exact hpt (ω x)

/-- Spatially constant isotropic scalar fourth-order symmetric tensor $m \mathcal{I} \in
\mathbf{Q}_\infty$ with entries $c_{ijkl} = \frac{m}{2}(\delta_{ik}\delta_{jl} +
\delta_{il}\delta_{jk})$ on $\Omega \subseteq \mathbb{R}^d$. -/
def scalarFourthOrderTensor (m : ℝ) : FourthOrderTensorSpace d Ω :=
  mkFourthOrderTensor
    (fun i j k l ↦ algebraMap ℝ
      (Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (m * symmDelta k l i j))
    (fun i j k l ↦ by rw [symmDelta_swap_right k l i j])
    (fun i j k l ↦ by rw [symmDelta_swap_pair k l i j])

private lemma fourthOrderEntry_scalarFourthOrderTensor_ae (m : ℝ) (i j k l : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      fourthOrderEntry (scalarFourthOrderTensor (d := d) (Ω := Ω) m) i j k l x =
        m * symmDelta k l i j := by
  rw [scalarFourthOrderTensor, fourthOrderEntry_mkFourthOrderTensor]
  filter_upwards [Lp.coeFn_algebraMap (R := ℝ)
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m * symmDelta k l i j)]
    with _ hx
  simpa using hx

/-- `scalarFourthOrderTensor m` acts on `StressSpace Ω` as scalar multiplication by `m`. -/
@[simp, grind =] theorem applyFourthOrderTensor_scalarFourthOrderTensor (m : ℝ)
    (ω : StressSpace Ω) :
    applyFourthOrderTensor (scalarFourthOrderTensor (d := d) (Ω := Ω) m) ω = m • ω := by
  refine Lp.ext ?_
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr
      (toMatrix_applyFourthOrderTensor_ae (scalarFourthOrderTensor m) ω i),
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦
      ae_all_iff.mpr (fourthOrderEntry_scalarFourthOrderTensor_ae (Ω := Ω) m i j k),
    Lp.coeFn_smul m ω] with x happ hce hsmul
  refine Matrix.SymmFrobenius.ext fun i j ↦ ?_
  rw [hsmul, Pi.smul_apply, map_smul, Matrix.smul_apply, smul_eq_mul, happ i j]
  have hsum : (∑ k : Fin d, ∑ l : Fin d,
      fourthOrderEntry (scalarFourthOrderTensor (d := d) (Ω := Ω) m) i j k l x *
        (ω x).toMatrix k l) =
      m * (∑ k : Fin d, ∑ l : Fin d, symmDelta k l i j * (ω x).toMatrix k l) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hce i j k l, mul_assoc]
  rw [hsum, sum_symmDelta_mul (fun k l ↦ (ω x).toMatrix k l) i j, (ω x).toMatrix_apply_comm j i]
  ring

/-- Positive benchmark: for `m > 0`, `scalarFourthOrderTensor m` is uniformly elliptic with
constant `m`. -/
theorem isUniformlyEllipticTensor_scalarFourthOrderTensor {m : ℝ} (hm : 0 < m) :
    IsUniformlyEllipticTensor m (scalarFourthOrderTensor (d := d) (Ω := Ω) m) := by
  refine ⟨hm, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦
    ae_all_iff.mpr (fourthOrderEntry_scalarFourthOrderTensor_ae (Ω := Ω) m i j k)] with x hce τ
  have hin (i j : Fin d) : (∑ k : Fin d, ∑ l : Fin d,
      fourthOrderEntry (scalarFourthOrderTensor (d := d) (Ω := Ω) m) i j k l x *
        τ.toMatrix k l * τ.toMatrix i j) = m * τ.toMatrix i j ^ 2 := by
    have hs : (∑ k : Fin d, ∑ l : Fin d,
        fourthOrderEntry (scalarFourthOrderTensor (d := d) (Ω := Ω) m) i j k l x *
          τ.toMatrix k l * τ.toMatrix i j) =
        m * (∑ k : Fin d, ∑ l : Fin d, symmDelta k l i j * τ.toMatrix k l) * τ.toMatrix i j := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hce i j k l]; ring
    rw [hs, sum_symmDelta_mul (fun k l ↦ τ.toMatrix k l) i j, τ.toMatrix_apply_comm j i]; ring
  have htot : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      fourthOrderEntry (scalarFourthOrderTensor (d := d) (Ω := Ω) m) i j k l x *
        τ.toMatrix k l * τ.toMatrix i j) = m * ‖τ‖ ^ 2 := by
    rw [τ.norm_sq_eq_sum_sq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hin i j
  rw [htot]

/-- Negative benchmark: on every nonempty open set $\Omega \subseteq \mathbb{R}^d$ ($d > 0$), the
zero fourth-order tensor is never uniformly elliptic. -/
theorem not_isUniformlyEllipticTensor_zero (hd : 0 < d)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (m : ℝ) :
    ¬ IsUniformlyEllipticTensor m (0 : FourthOrderTensorSpace d Ω) := by
  rintro ⟨hm, hae⟩
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let τ₀ : Matrix.SymmFrobenius (Fin d) := Matrix.SymmFrobenius.symmSingle ⟨0, hd⟩ ⟨0, hd⟩
  have hτ₀_pos : 0 < ‖τ₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (Matrix.SymmFrobenius.symmSingle_ne_zero _ _))
  have hzero (i j k l : Fin d) :
      ∀ᵐ x ∂μ, fourthOrderEntry (0 : FourthOrderTensorSpace d Ω) i j k l x = 0 := by
    rw [fourthOrderEntry_zero]; exact Lp.coeFn_zero ℝ ⊤ μ
  have hfalse : ∀ᵐ _x ∂μ, False := by
    filter_upwards [hae, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦
      ae_all_iff.mpr (hzero i j k)] with x hx hz
    have hle := hx τ₀; simp only [hz, zero_mul, Finset.sum_const_zero] at hle
    linarith [mul_pos hm hτ₀_pos]
  have hμ0 : μ univ = 0 := by simpa using ae_iff.mp hfalse
  rw [Measure.restrict_apply_univ] at hμ0
  exact (Ω.isOpen.measure_pos volume hne).ne' hμ0

end FourthOrderAPI

end FourthOrderTensorSpace

end Papers.arxiv_2309_04356

end
