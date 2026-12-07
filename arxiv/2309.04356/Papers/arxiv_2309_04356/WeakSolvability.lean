module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piotr Bartman, Anna Ochal, and Mircea Sofonea, "Duality Arguments in the Analysis of a
Viscoelastic Contact Problem", arXiv:2309.04356 (v1, 2023-09-08),
https://arxiv.org/abs/2309.04356v1. Original paper copyright (c) 2023 Piotr Bartman, Anna Ochal,
and Mircea Sofonea, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Variational.HistoryDependent.VariationalInequality
public import Papers.arxiv_2309_04356.VariationalFormulations

import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weak Solvability, Lipschitz Stability, Elastic Limit, and Pairwise Duality

Infinite-dimensional separable Hilbert isometry $V \simeq_{\ell^2} Q$, unique weak solvability of
the displacement, stress, and strain variational formulations $\mathcal{P}_1^V$, $\mathcal{P}_2^V$,
and $\mathcal{P}_3^V$ together with the weak contact problem $\mathcal{P}$, pairwise topological
duality across all six ordered pairs of variational formulations, quantitative Grönwall–Lipschitz
continuous dependence on $(F, \mathbf{f})$ and $(\mathbf{f}_0, \mathbf{f}_2)$, convergence to the
purely elastic contact limit as $\mathcal{B} \to 0$, direct independent solvability proofs on the
stress space $Q$, and a concrete unit-ball witness in dimension $d \ge 2$.

## Main declarations

- `Papers.arxiv_2309_04356.not_finiteDimensional_clampedDisplacementSpace`,
  `not_finiteDimensional_stressSpace`,
  `nonempty_clampedDisplacement_linearIsometryEquiv_stressSpace`: infinite-dimensionality of $V$ and
  $Q$ and separable Hilbert-space isometric equivalence $V \simeq_{\ell^2} Q$.
- `Papers.arxiv_2309_04356.existsUnique_isDisplacementSolution`, `displacementSolution`,
  `existsUnique_isStrainSolution`, `strainSolution`, `strainSolution_eq_strainTrajectory`,
  `strainLeftInverseTrajectory_strainSolution`, `existsUnique_isStressSolution`, `stressSolution`,
  `stressSolution_eq_stressConstitutiveMap`, `stressInverseConstitutiveMap_stressSolution`,
  `IsWeakContactSolution`, `existsUnique_isWeakContactSolution`, `weakContactSolution`.
- `Papers.arxiv_2309_04356.displacementSolutionSet`, `stressSolutionSet`, `strainSolutionSet`,
  `isProblemDualityOp_stressConstitutiveMap`, `isProblemDualityOp_stressInverseConstitutiveMap`,
  `strainRangeHomeomorph`, `isProblemDualityOp_strainRangeHomeomorph`,
  `areDualProblems_strain_stress`, `areDualProblems_stress_strain`,
  `areDualProblems_displacement_strain`, `areDualProblems_strain_displacement`,
  `areDualProblems_displacement_stress`, `areDualProblems_stress_displacement`,
  `pairwise_areDualProblems`.
- `Papers.arxiv_2309_04356.norm_sub_le_of_isDisplacementSolution`,
  `norm_displacementSolution_sub_le`, `norm_strainSolution_sub_le`, `norm_stressSolution_sub_le`,
  `exists_pos_lipschitz_displacementSolution`, `exists_pos_lipschitz_strainSolution`,
  `exists_pos_lipschitz_stressSolution`, `exists_pos_lipschitz_weakContactSolution`,
  `norm_displacementSolution_sub_zero_relaxation_le`,
  `tendsto_displacementSolution_zero_relaxation`, `tendsto_strainSolution_zero_relaxation`,
  `tendsto_stressSolution_zero_relaxation`.
- `Papers.arxiv_2309_04356.IsShiftedStressSolution`,
  `isStressSolution_add_strainTrajectory_iff_isShiftedStressSolution`,
  `existsUnique_isShiftedStressSolution`, `existsUnique_isStressSolution_direct`,
  `existsUnique_isStrainSolution_direct`, `unitBallDomain`, `unitBallClampedHemisphere`,
  `existsUnique_weakContactSolution_unitBall`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2309.04356v1`), Section 3 elastic limit
(lines 480–483), Section 4 Remarks 1 and 2, and Section 5:
- Infinite-dimensional separable Hilbert structure of $V$ and $Q$ supporting ambient topological
  duality: `not_finiteDimensional_clampedDisplacementSpace`, `not_finiteDimensional_stressSpace`,
  `nonempty_clampedDisplacement_linearIsometryEquiv_stressSpace`.
- Section 5, Theorem 5.1 (existence and uniqueness, lines 847–872, `(5.1)`):
  `existsUnique_isDisplacementSolution`, `displacementSolution`,
  `existsUnique_isStrainSolution`, `strainSolution`, `existsUnique_isStressSolution`,
  `stressSolution`.
- Section 4, Remark 2 (lines 825–839, `(4.33)`) and Section 5 weak solution triple
  (lines 958–960): `IsWeakContactSolution`, `existsUnique_isWeakContactSolution`,
  `weakContactSolution`, `kinematic_eq_of_isWeakContactSolution`,
  `constitutive_eq_of_isWeakContactSolution`, `integral_constitutive_of_isWeakContactSolution`,
  `inverse_constitutive_of_isWeakContactSolution`.
- Section 4, Remark 1 (lines 806–820): `displacementSolutionSet`, `stressSolutionSet`,
  `strainSolutionSet`, `isProblemDualityOp_stressConstitutiveMap`,
  `isProblemDualityOp_stressInverseConstitutiveMap`, `strainRangeHomeomorph`,
  `isProblemDualityOp_strainRangeHomeomorph`, `areDualProblems_strain_stress`,
  `areDualProblems_stress_strain`, `areDualProblems_displacement_strain`,
  `areDualProblems_strain_displacement`, `areDualProblems_displacement_stress`,
  `areDualProblems_stress_displacement`, `pairwise_areDualProblems`.
- Section 5, Theorem 5.1 (Lipschitz continuous dependence, lines 874–923, `(5.2)`, `(5.3)`):
  `norm_sub_le_of_isDisplacementSolution`, `norm_displacementSolution_sub_le`,
  `norm_strainSolution_sub_le`, `norm_stressSolution_sub_le`,
  `exists_pos_lipschitz_displacementSolution`, `exists_pos_lipschitz_strainSolution`,
  `exists_pos_lipschitz_stressSolution`, `exists_pos_lipschitz_weakContactSolution`,
  `exists_pos_lipschitz_weakContactSolution_forces`.
- Section 3 vanishing-memory elastic limit ($\mathcal{B} \to 0$, lines 480–483):
  `norm_displacementSolution_sub_zero_relaxation_le`,
  `tendsto_displacementSolution_zero_relaxation`, `tendsto_strainSolution_zero_relaxation`,
  `tendsto_stressSolution_zero_relaxation`.
- Section 5, Remark 3 (lines 927–939) and Remark 4 (lines 943–948):
  `IsShiftedStressSolution`, `isStressSolution_add_strainTrajectory_iff_isShiftedStressSolution`,
  `existsUnique_isShiftedStressSolution`, `existsUnique_isStressSolution_direct`,
  `existsUnique_isStrainSolution_direct`, `existsUnique_weakContactSolution_unitBall`.

## Formalization Notes

- **Remark 4 proof sketch (Section 5)**: For Problem $\mathcal{P}_3^V$ (`(4.13)`), Remark 4's
  brief sketch mentions $\widetilde{A}^{-1}, \widetilde{R}$ (a typographical slip from `(4.12)`),
  whereas `(4.13)` uses $\widetilde{A}$ and $\widetilde{\mathcal{S}}$.
  `existsUnique_isStrainSolution_direct` applies Theorem 2.4 directly to $\widetilde{A}$,
  $\widetilde{\mathcal{S}}$, and $\Sigma(t) = \Sigma_0 + \boldsymbol{\varepsilon}(\mathbf{f}(t))$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open PaperLib.VariationalAnalysis (AreDualProblems isProblemDualityOp_of_homeomorph)
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2309_04356

/-! ### Section 1: Infinite-Dimensional Separable Hilbert Isometry $V \simeq_{\ell^2} Q$ -/

section SeparableHilbertIsometry
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup

private lemma nontrivial_euclideanSpace_of_pos {d : ℕ} (hd : 0 < d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨0, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), fun h ↦ one_ne_zero (α := ℝ) (by
    simpa using (congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h).symm)⟩

private lemma not_finiteDimensional_of_denseRange {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F)
    (hdense : Dense (SetLike.coe (LinearMap.range L))) (hF : ¬ FiniteDimensional ℝ F) :
    ¬ FiniteDimensional ℝ E := fun _hE ↦ by
  have hclosed := (LinearMap.range L).isClosed_of_finiteDimensional
  have hsurj : Function.Surjective L := LinearMap.range_eq_top.mp
    (eq_top_iff.mpr fun x _ ↦ by
      have hx : x ∈ closure (SetLike.coe (LinearMap.range L)) := hdense x
      rwa [hclosed.closure_eq, SetLike.mem_coe] at hx)
  exact hF (Module.Finite.of_surjective L hsurj)

private lemma countable_of_hilbertBasis_separable {κ H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SeparableSpace H] (b : HilbertBasis κ ℝ H) : Countable κ :=
  Pairwise.countable_of_isOpen_disjoint (s := fun k : κ ↦ Metric.ball (b k) (1 / 2))
    (fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]; ring
      have hlt : ‖b i - b j‖ < 1 := by
        rw [← dist_eq_norm]
        linarith [dist_triangle_left (b i) (b j) x, Metric.mem_ball.mp hxi, Metric.mem_ball.mp hxj]
      nlinarith [norm_nonneg (b i - b j)])
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))

private lemma nonempty_linearIsometryEquiv_lp_nat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) : Nonempty (H ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℝ H
  have hc : Countable s := countable_of_hilbertBasis_separable b
  have hi : Infinite s := by
    rw [← not_finite_iff_infinite]; intro hfin
    cases @nonempty_fintype s hfin
    exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := s) (β := ℕ)
  let bNat : HilbertBasis ℕ ℝ H := HilbertBasis.mk (b.orthonormal.comp _ e.symm.injective) (by
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]; exact b.dense_span.ge)
  exact ⟨bNat.repr⟩

/-- On any nonempty open domain $\Omega \subseteq \mathbb{R}^d$ ($d > 0$), the symmetric stress
Hilbert space $Q = L^2(\Omega; \mathbb{S}^d)$ is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_stressSpace {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ¬ FiniteDimensional ℝ (StressSpace Ω) := by
  intro _hfin
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_pos hd
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let τ₀ : Matrix.SymmFrobenius (Fin d) := Matrix.SymmFrobenius.symmSingle ⟨0, hd⟩ ⟨0, hd⟩
  let L : ℝ →L[ℝ] Matrix.SymmFrobenius (Fin d) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) τ₀
  have hinj : Function.Injective (L.compLpL 2 μ).toLinearMap :=
    (injective_iff_map_eq_zero _).mpr fun f hf ↦ Lp.eq_zero_iff_ae_eq_zero.mpr <| by
      filter_upwards [L.coeFn_compLpL f, Lp.eq_zero_iff_ae_eq_zero.mp hf] with x hx h0
      exact (smul_eq_zero.mp (hx.symm.trans h0)).resolve_right
        (Matrix.SymmFrobenius.symmSingle_ne_zero _ _)
  exact MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen volume Ω.isOpen hne
    (FiniteDimensional.of_injective (L.compLpL 2 μ).toLinearMap hinj)

/-- The clamped displacement Hilbert space $V$ on a connected bounded Lipschitz domain
$\Omega \subset \mathbb{R}^d$ ($d > 0$) is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_clampedDisplacementSpace {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
    {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁} :
    ¬ FiniteDimensional ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) := by
  intro _hfin
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_pos hd
  let i₀ : Fin d := ⟨0, hd⟩
  let vecSingle : TauCeti.W1p0 volume Ω 2 →ₗ[ℝ] TauCeti.PDE.SobolevH10Vec Ω :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ↥(TauCeti.W1p0 volume Ω 2))).symm.toLinearMap.comp
      (LinearMap.single ℝ (fun _ : Fin d ↦ ↥(TauCeti.W1p0 volume Ω 2)) i₀)
  let inclMixed : TauCeti.PDE.SobolevH10Vec Ω →ₗ[ℝ] TauCeti.PDE.mixedDirichletSubmodule hd hΩ Γ₁ :=
    (TauCeti.PDE.sobolevH10VecInclL (Ω := Ω)).toLinearMap.codRestrict
      (TauCeti.PDE.mixedDirichletSubmodule hd hΩ Γ₁)
      (TauCeti.PDE.sobolevH10VecInclL_mem_mixedDirichletSubmodule hd hΩ Γ₁)
  let eMix := equivMixedDirichlet (hd := hd) (hΩ := hΩ) (hconn := hconn) (hΓ₁_meas := hΓ₁_meas)
    (hΓ₁_sub := hΓ₁_sub) (hΓ₁_pos := hΓ₁_pos)
  let toClamped : TauCeti.W1p0 volume Ω 2 →ₗ[ℝ]
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos :=
    eMix.symm.toLinearEquiv.toLinearMap.comp (inclMixed.comp vecSingle)
  have hinj : Function.Injective toClamped := (injective_iff_map_eq_zero _).mpr fun w hw ↦ by
    have hsub : inclMixed (vecSingle w) = 0 := eMix.symm.injective (by simpa [toClamped] using hw)
    have h1 : TauCeti.PDE.sobolevH10VecInclL (Ω := Ω) (vecSingle w) i₀ = 0 :=
      congrArg (fun v : TauCeti.PDE.SobolevH1Vec Ω ↦ v i₀) (congrArg Subtype.val hsub)
    rw [TauCeti.PDE.sobolevH10VecInclL_apply] at h1
    exact Subtype.ext (by simpa [vecSingle] using h1)
  let valL := TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  have hdense : Dense (SetLike.coe (LinearMap.range valL.toLinearMap)) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]; exact TauCeti.W1p0.denseRange_valueL_two
  exact not_finiteDimensional_of_denseRange valL.toLinearMap hdense
    (MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen volume Ω.isOpen hconn.nonempty)
    (FiniteDimensional.of_injective toClamped hinj)

/-- Separable infinite-dimensional Hilbert isometric equivalence $V \simeq_{\ell^2} Q$ between
`ClampedDisplacementSpace` and `StressSpace Ω`. -/
theorem nonempty_clampedDisplacement_linearIsometryEquiv_stressSpace {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
    {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁} :
    Nonempty (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos ≃ₗᵢ[ℝ]
      StressSpace Ω) := by
  obtain ⟨eV⟩ := nonempty_linearIsometryEquiv_lp_nat not_finiteDimensional_clampedDisplacementSpace
  obtain ⟨eQ⟩ :=
    nonempty_linearIsometryEquiv_lp_nat (not_finiteDimensional_stressSpace hd hconn.nonempty)
  exact ⟨eV.trans eQ.symm⟩
end SeparableHilbertIsometry

/-! ### Section 2: Unique Weak Solvability of $\mathcal{P}_1^V$, $\mathcal{P}_2^V$,
$\mathcal{P}_3^V$, and Weak Problem $\mathcal{P}$ -/
section UniqueWeakSolvability
variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
  {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
section ExistenceUniqueness
variable (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
  (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
  (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
include hT h𝒜 ℬ hF f
/-- **Unique Weak Solvability of Problem $\mathcal{P}_1^V$ (displacement variational inequality)**:
under uniform ellipticity of $\mathcal{A}$, continuous relaxation $\mathcal{B} \in C([0, T];
\mathbf{Q}_\infty)$, a.e. nonnegative yield limit $F \in L^2(\Gamma_3)$, and applied force
trajectory $\mathbf{f} \in C([0, T]; V)$, Problem $\mathcal{P}_1^V$ admits a unique solution
$\mathbf{u} \in C([0, T]; V)$. -/
theorem existsUnique_isDisplacementSolution :
    ∃! u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos),
      IsDisplacementSolution hT 𝒜 ℬ F f u := by
  let V := ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
  obtain ⟨u₀, hu₀, huniq⟩ := PaperLib.ContinuousMap.existsUnique_historyDependentVISol hT
    (Set.univ_nonempty : (Set.univ : Set V).Nonempty) isClosed_univ convex_univ
    ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1
    (mul_norm_sub_sq_le_inner_displacementElasticityOp h𝒜)
    (lipschitzWith_displacementElasticityOp 𝒜)
    (isHistoryDependent_displacementRelaxationOp hT ℬ)
    (convexOn_contactFunctional hF) (lowerSemicontinuous_contactFunctional F) f
  exact ⟨u₀, (isDisplacementSolution_iff hT ℬ F f u₀ 𝒜).mpr fun t v ↦ (hu₀ t).2 v trivial,
    fun u' hu' ↦ huniq u' fun t ↦ ⟨trivial, fun v _ ↦
      (isDisplacementSolution_iff hT ℬ F f u' 𝒜).mp hu' t v⟩⟩
/-- Unique displacement trajectory $\mathbf{u} \in C([0, T]; V)$ solving Problem
$\mathcal{P}_1^V$. -/
def displacementSolution :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  (existsUnique_isDisplacementSolution hT h𝒜 ℬ hF f).choose
theorem displacementSolution_def : displacementSolution hT h𝒜 ℬ hF f =
    (existsUnique_isDisplacementSolution hT h𝒜 ℬ hF f).choose := by rfl
/-- `displacementSolution` satisfies `IsDisplacementSolution` on $[0, T]$. -/
theorem isDisplacementSolution_displacementSolution :
    IsDisplacementSolution hT 𝒜 ℬ F f (displacementSolution hT h𝒜 ℬ hF f) :=
  (existsUnique_isDisplacementSolution hT h𝒜 ℬ hF f).choose_spec.1
/-- Uniqueness characterization of `displacementSolution`. -/
theorem displacementSolution_eq
    {u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)}
    (hu : IsDisplacementSolution hT 𝒜 ℬ F f u) : displacementSolution hT h𝒜 ℬ hF f = u :=
  ((existsUnique_isDisplacementSolution hT h𝒜 ℬ hF f).choose_spec.2 u hu).symm
/-- **Unique Weak Solvability of Problem $\mathcal{P}_3^V$ (strain normal-cone inclusion)**:
Problem $\mathcal{P}_3^V$ admits a unique strain trajectory $\boldsymbol{\omega} \in C([0, T]; Q)$,
obtained from $\mathbf{u}$ via $\boldsymbol{\omega} = \boldsymbol{\varepsilon}(\mathbf{u})$ and
proved unique via kinematic compatibility into Problem $\mathcal{P}_1^V$. -/
theorem existsUnique_isStrainSolution :
    ∃! ω : C(Icc (0 : ℝ) T, StressSpace Ω), IsStrainSolution hT 𝒜 ℬ F f ω := by
  let u₀ := displacementSolution hT h𝒜 ℬ hF f
  refine ⟨strainTrajectory u₀,
    (isStrainSolution_strainTrajectory_iff_isDisplacementSolution h𝒜 hF f u₀).mpr
      (isDisplacementSolution_displacementSolution hT h𝒜 ℬ hF f), fun ω' hω' ↦ ?_⟩
  obtain ⟨u', hu'_strain, hu'_sol⟩ := exists_isDisplacementSolution_of_isStrainSolution hF hω'
  have hu'_eq : u' = u₀ := (displacementSolution_eq hT h𝒜 ℬ hF f hu'_sol).symm
  exact ContinuousMap.ext fun t ↦ (hu'_strain t).trans (by rw [hu'_eq, strainTrajectory_apply])
/-- Unique strain trajectory $\boldsymbol{\omega} \in C([0, T]; Q)$ solving Problem
$\mathcal{P}_3^V$. -/
def strainSolution : C(Icc (0 : ℝ) T, StressSpace Ω) :=
  (existsUnique_isStrainSolution hT h𝒜 ℬ hF f).choose
theorem strainSolution_def :
    strainSolution hT h𝒜 ℬ hF f = (existsUnique_isStrainSolution hT h𝒜 ℬ hF f).choose := by rfl
/-- `strainSolution` satisfies `IsStrainSolution` on $[0, T]$. -/
theorem isStrainSolution_strainSolution :
    IsStrainSolution hT 𝒜 ℬ F f (strainSolution hT h𝒜 ℬ hF f) :=
  (existsUnique_isStrainSolution hT h𝒜 ℬ hF f).choose_spec.1
/-- Uniqueness characterization of `strainSolution`. -/
theorem strainSolution_eq {ω : C(Icc (0 : ℝ) T, StressSpace Ω)}
    (hω : IsStrainSolution hT 𝒜 ℬ F f ω) : strainSolution hT h𝒜 ℬ hF f = ω :=
  ((existsUnique_isStrainSolution hT h𝒜 ℬ hF f).choose_spec.2 ω hω).symm
/-- Kinematic identity $\boldsymbol{\omega} = \boldsymbol{\varepsilon}(\mathbf{u})$ relating
`strainSolution` and `displacementSolution`. -/
@[simp, grind =] theorem strainSolution_eq_strainTrajectory :
    strainSolution hT h𝒜 ℬ hF f = strainTrajectory (displacementSolution hT h𝒜 ℬ hF f) :=
  strainSolution_eq hT h𝒜 ℬ hF f <|
    (isStrainSolution_strainTrajectory_iff_isDisplacementSolution h𝒜 hF f _).mpr
      (isDisplacementSolution_displacementSolution hT h𝒜 ℬ hF f)
/-- Applying `strainLeftInverseTrajectory` to `strainSolution` recovers `displacementSolution`. -/
@[grind =] theorem strainLeftInverseTrajectory_strainSolution :
    (strainLeftInverseTrajectory (strainSolution hT h𝒜 ℬ hF f) :
      C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) =
      displacementSolution hT h𝒜 ℬ hF f := by
  rw [strainSolution_eq_strainTrajectory, strainLeftInverseTrajectory_strainTrajectory]
/-- **Unique Weak Solvability of Problem $\mathcal{P}_2^V$ (stress variational inequality)**:
Problem $\mathcal{P}_2^V$ admits a unique stress trajectory $\boldsymbol{\sigma} \in C([0, T]; Q)$,
obtained via $\boldsymbol{\sigma} = (\widetilde{A} + \widetilde{\mathcal{S}})\boldsymbol{\omega}$
and proved unique by invertibility of $\widetilde{A}^{-1} + \widetilde{\mathcal{R}}$. -/
theorem existsUnique_isStressSolution :
    ∃! σ : C(Icc (0 : ℝ) T, StressSpace Ω), IsStressSolution hT h𝒜 ℬ F f σ := by
  let ω₀ := strainSolution hT h𝒜 ℬ hF f
  refine ⟨stressConstitutiveMap hT 𝒜 ℬ ω₀,
    (isStressSolution_stressConstitutiveMap_iff_isStrainSolution h𝒜 hF f ω₀).mpr
      (isStrainSolution_strainSolution hT h𝒜 ℬ hF f), fun σ' hσ' ↦ ?_⟩
  have hinv_eq : stressInverseConstitutiveMap hT h𝒜 ℬ σ' = ω₀ :=
    (strainSolution_eq hT h𝒜 ℬ hF f (isStrainSolution_of_isStressSolution h𝒜 hσ')).symm
  calc σ' = stressConstitutiveMap hT 𝒜 ℬ (stressInverseConstitutiveMap hT h𝒜 ℬ σ') :=
        (stressConstitutiveMap_stressInverseConstitutiveMap hT h𝒜 ℬ σ').symm
    _ = stressConstitutiveMap hT 𝒜 ℬ ω₀ := by rw [hinv_eq]
/-- Unique stress trajectory $\boldsymbol{\sigma} \in C([0, T]; Q)$ solving Problem
$\mathcal{P}_2^V$. -/
def stressSolution : C(Icc (0 : ℝ) T, StressSpace Ω) :=
  (existsUnique_isStressSolution hT h𝒜 ℬ hF f).choose
theorem stressSolution_def :
    stressSolution hT h𝒜 ℬ hF f = (existsUnique_isStressSolution hT h𝒜 ℬ hF f).choose := by rfl
/-- `stressSolution` satisfies `IsStressSolution` on $[0, T]$. -/
theorem isStressSolution_stressSolution :
    IsStressSolution hT h𝒜 ℬ F f (stressSolution hT h𝒜 ℬ hF f) :=
  (existsUnique_isStressSolution hT h𝒜 ℬ hF f).choose_spec.1
/-- Uniqueness characterization of `stressSolution`. -/
theorem stressSolution_eq {σ : C(Icc (0 : ℝ) T, StressSpace Ω)}
    (hσ : IsStressSolution hT h𝒜 ℬ F f σ) : stressSolution hT h𝒜 ℬ hF f = σ :=
  ((existsUnique_isStressSolution hT h𝒜 ℬ hF f).choose_spec.2 σ hσ).symm
/-- Viscoelastic constitutive relation $\boldsymbol{\sigma} = (\widetilde{A} +
\widetilde{\mathcal{S}})\boldsymbol{\omega}$ between `stressSolution` and `strainSolution`. -/
@[simp, grind =] theorem stressSolution_eq_stressConstitutiveMap :
    stressSolution hT h𝒜 ℬ hF f = stressConstitutiveMap hT 𝒜 ℬ (strainSolution hT h𝒜 ℬ hF f) :=
  stressSolution_eq hT h𝒜 ℬ hF f <|
    (isStressSolution_stressConstitutiveMap_iff_isStrainSolution h𝒜 hF f _).mpr
      (isStrainSolution_strainSolution hT h𝒜 ℬ hF f)
/-- Inverse viscoelastic constitutive relation $(\widetilde{A}^{-1} + \widetilde{\mathcal{R}})
\boldsymbol{\sigma} = \boldsymbol{\omega}$ recovering `strainSolution` from `stressSolution`. -/
@[grind =] theorem stressInverseConstitutiveMap_stressSolution :
    stressInverseConstitutiveMap hT h𝒜 ℬ (stressSolution hT h𝒜 ℬ hF f) =
      strainSolution hT h𝒜 ℬ hF f := by
  rw [stressSolution_eq_stressConstitutiveMap, stressInverseConstitutiveMap_stressConstitutiveMap,
    strainSolution_eq_strainTrajectory]
end ExistenceUniqueness
/-- **Weak Solution Triple of Contact Problem $\mathcal{P}$**: a trajectory triple
$(\mathbf{u}, \boldsymbol{\sigma}, \boldsymbol{\omega}) \in C([0, T]; V) \times C([0, T]; Q) \times
C([0, T]; Q)$ whose components solve Problems $\mathcal{P}_1^V$, $\mathcal{P}_2^V$, and
$\mathcal{P}_3^V$. -/
def IsWeakContactSolution (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
    (sol : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) ×
      C(Icc (0 : ℝ) T, StressSpace Ω) × C(Icc (0 : ℝ) T, StressSpace Ω)) : Prop :=
  IsDisplacementSolution hT 𝒜 ℬ F f sol.1 ∧ IsStressSolution hT h𝒜 ℬ F f sol.2.1 ∧
    IsStrainSolution hT 𝒜 ℬ F f sol.2.2
section WeakContactAPI
variable (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
  (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (sol : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) ×
    C(Icc (0 : ℝ) T, StressSpace Ω) × C(Icc (0 : ℝ) T, StressSpace Ω))
theorem isWeakContactSolution_def : IsWeakContactSolution hT h𝒜 ℬ F f sol =
    (IsDisplacementSolution hT 𝒜 ℬ F f sol.1 ∧ IsStressSolution hT h𝒜 ℬ F f sol.2.1 ∧
      IsStrainSolution hT 𝒜 ℬ F f sol.2.2) := by rfl
@[simp, grind =] theorem isWeakContactSolution_iff :
    IsWeakContactSolution hT h𝒜 ℬ F f sol ↔
      IsDisplacementSolution hT 𝒜 ℬ F f sol.1 ∧ IsStressSolution hT h𝒜 ℬ F f sol.2.1 ∧
        IsStrainSolution hT 𝒜 ℬ F f sol.2.2 := by rfl
end WeakContactAPI
section WeakContactSolvabilityAndRecovery
variable (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
  (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
  (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
include hT h𝒜 ℬ hF f
/-- **Unique Weak Solvability of Contact Problem $\mathcal{P}$**: there exists a unique weak
solution triple $(\mathbf{u}, \boldsymbol{\sigma}, \boldsymbol{\omega}) \in C([0, T]; V) \times
C([0, T]; Q) \times C([0, T]; Q)$ satisfying `IsWeakContactSolution`. -/
theorem existsUnique_isWeakContactSolution :
    ∃! sol : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) ×
      C(Icc (0 : ℝ) T, StressSpace Ω) × C(Icc (0 : ℝ) T, StressSpace Ω),
      IsWeakContactSolution hT h𝒜 ℬ F f sol := by
  refine ⟨(displacementSolution hT h𝒜 ℬ hF f,
    stressSolution hT h𝒜 ℬ hF f, strainSolution hT h𝒜 ℬ hF f),
    ⟨isDisplacementSolution_displacementSolution hT h𝒜 ℬ hF f,
      isStressSolution_stressSolution hT h𝒜 ℬ hF f,
      isStrainSolution_strainSolution hT h𝒜 ℬ hF f⟩, fun sol hsol ↦ ?_⟩
  obtain ⟨hu, hσ, hω⟩ := (isWeakContactSolution_iff hT h𝒜 ℬ F f sol).mp hsol
  exact Prod.ext (displacementSolution_eq hT h𝒜 ℬ hF f hu).symm
    (Prod.ext (stressSolution_eq hT h𝒜 ℬ hF f hσ).symm
      (strainSolution_eq hT h𝒜 ℬ hF f hω).symm)
/-- Unique weak contact solution triple $(\mathbf{u}, \boldsymbol{\sigma}, \boldsymbol{\omega})$ of
Problem $\mathcal{P}$. -/
def weakContactSolution :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) ×
      C(Icc (0 : ℝ) T, StressSpace Ω) × C(Icc (0 : ℝ) T, StressSpace Ω) :=
  (existsUnique_isWeakContactSolution hT h𝒜 ℬ hF f).choose
theorem weakContactSolution_def : weakContactSolution hT h𝒜 ℬ hF f =
    (existsUnique_isWeakContactSolution hT h𝒜 ℬ hF f).choose := by rfl
/-- `weakContactSolution` satisfies `IsWeakContactSolution`. -/
theorem isWeakContactSolution_weakContactSolution :
    IsWeakContactSolution hT h𝒜 ℬ F f (weakContactSolution hT h𝒜 ℬ hF f) :=
  (existsUnique_isWeakContactSolution hT h𝒜 ℬ hF f).choose_spec.1
/-- Uniqueness characterization of `weakContactSolution`. -/
theorem weakContactSolution_eq
    {sol : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) ×
      C(Icc (0 : ℝ) T, StressSpace Ω) × C(Icc (0 : ℝ) T, StressSpace Ω)}
    (hsol : IsWeakContactSolution hT h𝒜 ℬ F f sol) : weakContactSolution hT h𝒜 ℬ hF f = sol :=
  ((existsUnique_isWeakContactSolution hT h𝒜 ℬ hF f).choose_spec.2 sol hsol).symm
/-- Explicit triple decomposition of `weakContactSolution`. -/
theorem weakContactSolution_eq_triple : weakContactSolution hT h𝒜 ℬ hF f =
    (displacementSolution hT h𝒜 ℬ hF f, stressSolution hT h𝒜 ℬ hF f,
      strainSolution hT h𝒜 ℬ hF f) :=
  weakContactSolution_eq hT h𝒜 ℬ hF f
    ⟨isDisplacementSolution_displacementSolution hT h𝒜 ℬ hF f,
      isStressSolution_stressSolution hT h𝒜 ℬ hF f,
      isStrainSolution_strainSolution hT h𝒜 ℬ hF f⟩
@[simp, grind =] theorem weakContactSolution_fst :
    (weakContactSolution hT h𝒜 ℬ hF f).1 = displacementSolution hT h𝒜 ℬ hF f :=
  congrArg Prod.fst (weakContactSolution_eq_triple hT h𝒜 ℬ hF f)
@[simp, grind =] theorem weakContactSolution_snd_fst :
    (weakContactSolution hT h𝒜 ℬ hF f).2.1 = stressSolution hT h𝒜 ℬ hF f :=
  congrArg (fun p ↦ p.2.1) (weakContactSolution_eq_triple hT h𝒜 ℬ hF f)
@[simp, grind =] theorem weakContactSolution_snd_snd :
    (weakContactSolution hT h𝒜 ℬ hF f).2.2 =
      strainTrajectory (displacementSolution hT h𝒜 ℬ hF f) := by
  rw [congrArg (fun p ↦ p.2.2) (weakContactSolution_eq_triple hT h𝒜 ℬ hF f),
    strainSolution_eq_strainTrajectory]
/-- **Kinematic Compatibility Recovery**: every weak contact solution triple $(\mathbf{u},
\boldsymbol{\sigma}, \boldsymbol{\omega})$ automatically satisfies $\boldsymbol{\omega} =
\boldsymbol{\varepsilon}(\mathbf{u})$. -/
theorem kinematic_eq_of_isWeakContactSolution
    {sol : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) ×
      C(Icc (0 : ℝ) T, StressSpace Ω) × C(Icc (0 : ℝ) T, StressSpace Ω)}
    (hsol : IsWeakContactSolution hT h𝒜 ℬ F f sol) : sol.2.2 = strainTrajectory sol.1 := by
  obtain ⟨hu, -, hω⟩ := (isWeakContactSolution_iff hT h𝒜 ℬ F f sol).mp hsol
  rw [← strainSolution_eq hT h𝒜 ℬ hF f hω, ← displacementSolution_eq hT h𝒜 ℬ hF f hu,
    strainSolution_eq_strainTrajectory]
/-- **Operator Constitutive Recovery**: every weak contact solution triple $(\mathbf{u},
\boldsymbol{\sigma}, \boldsymbol{\omega})$ automatically satisfies $\boldsymbol{\sigma} =
(\widetilde{A} + \widetilde{\mathcal{S}})\boldsymbol{\omega}$. -/
theorem constitutive_eq_of_isWeakContactSolution
    {sol : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) ×
      C(Icc (0 : ℝ) T, StressSpace Ω) × C(Icc (0 : ℝ) T, StressSpace Ω)}
    (hsol : IsWeakContactSolution hT h𝒜 ℬ F f sol) :
    sol.2.1 = stressConstitutiveMap hT 𝒜 ℬ sol.2.2 := by
  obtain ⟨-, hσ, hω⟩ := (isWeakContactSolution_iff hT h𝒜 ℬ F f sol).mp hsol
  rw [← stressSolution_eq hT h𝒜 ℬ hF f hσ, ← strainSolution_eq hT h𝒜 ℬ hF f hω,
    stressSolution_eq_stressConstitutiveMap]
/-- **Volterra-Integral Constitutive Law Recovery**: every weak contact solution triple
$(\mathbf{u}, \boldsymbol{\sigma}, \boldsymbol{\omega})$ satisfies $\boldsymbol{\sigma}(t) =
\mathcal{A}\boldsymbol{\varepsilon}(\mathbf{u}(t)) + \int_0^t \mathcal{B}(t - s)
\boldsymbol{\varepsilon}(\mathbf{u}(s))\,ds$ for all $t \in [0, T]$. -/
theorem integral_constitutive_of_isWeakContactSolution
    {sol : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) ×
      C(Icc (0 : ℝ) T, StressSpace Ω) × C(Icc (0 : ℝ) T, StressSpace Ω)}
    (hsol : IsWeakContactSolution hT h𝒜 ℬ F f sol) (t : Icc (0 : ℝ) T) :
    sol.2.1 t = applyFourthOrderTensor 𝒜 (strainOp (sol.1 t)) +
      ∫ s in (0 : ℝ)..(t : ℝ),
        applyFourthOrderTensor (ℬ (projIcc 0 T hT ((t : ℝ) - s)))
          (strainOp (sol.1 (projIcc 0 T hT s))) := by
  refine (forall_stress_eq_constitutive_strain_iff_integral hT 𝒜 ℬ sol.1 sol.2.1).mp (fun s ↦ ?_) t
  rw [constitutive_eq_of_isWeakContactSolution hT h𝒜 ℬ hF f hsol,
    kinematic_eq_of_isWeakContactSolution hT h𝒜 ℬ hF f hsol,
    stressConstitutiveMap_apply, strainTrajectory_apply]
/-- **Inverse Constitutive Recovery**: every weak contact solution triple $(\mathbf{u},
\boldsymbol{\sigma}, \boldsymbol{\omega})$ satisfies $\boldsymbol{\omega} = (\widetilde{A}^{-1} +
\widetilde{\mathcal{R}})\boldsymbol{\sigma}$. -/
theorem inverse_constitutive_of_isWeakContactSolution
    {sol : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) ×
      C(Icc (0 : ℝ) T, StressSpace Ω) × C(Icc (0 : ℝ) T, StressSpace Ω)}
    (hsol : IsWeakContactSolution hT h𝒜 ℬ F f sol) :
    sol.2.2 = stressInverseConstitutiveMap hT h𝒜 ℬ sol.2.1 := by
  rw [constitutive_eq_of_isWeakContactSolution hT h𝒜 ℬ hF f hsol,
    stressInverseConstitutiveMap_stressConstitutiveMap]
end WeakContactSolvabilityAndRecovery
end UniqueWeakSolvability

/-! ### Section 3: Pairwise Topological Problem Duality -/

section PairwiseTopologicalDuality
variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
  {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
/-- Solution set of Problem $\mathcal{P}_1^V$ in $C([0, T]; V)$. -/
def displacementSolutionSet (hT : 0 ≤ T) (𝒜 : FourthOrderTensorSpace d Ω)
    (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) :
    Set C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  {u | IsDisplacementSolution hT 𝒜 ℬ F f u}
/-- Solution set of Problem $\mathcal{P}_2^V$ in $C([0, T]; Q)$. -/
def stressSolutionSet (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) :
    Set C(Icc (0 : ℝ) T, StressSpace Ω) :=
  {σ | IsStressSolution hT h𝒜 ℬ F f σ}
/-- Solution set of Problem $\mathcal{P}_3^V$ in $C([0, T]; Q)$. -/
def strainSolutionSet (hT : 0 ≤ T) (𝒜 : FourthOrderTensorSpace d Ω)
    (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) :
    Set C(Icc (0 : ℝ) T, StressSpace Ω) :=
  {ω | IsStrainSolution hT 𝒜 ℬ F f ω}
section SolutionSetAPI
variable (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
  (f u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (σ ω : C(Icc (0 : ℝ) T, StressSpace Ω))
theorem displacementSolutionSet_def (𝒜' : FourthOrderTensorSpace d Ω) :
    displacementSolutionSet hT 𝒜' ℬ F f = {u' | IsDisplacementSolution hT 𝒜' ℬ F f u'} := by rfl
@[simp, grind =] theorem mem_displacementSolutionSet_iff (𝒜' : FourthOrderTensorSpace d Ω) :
    u ∈ displacementSolutionSet hT 𝒜' ℬ F f ↔ IsDisplacementSolution hT 𝒜' ℬ F f u := by rfl
theorem stressSolutionSet_def :
    stressSolutionSet hT h𝒜 ℬ F f = {σ' | IsStressSolution hT h𝒜 ℬ F f σ'} := by rfl
@[simp, grind =] theorem mem_stressSolutionSet_iff :
    σ ∈ stressSolutionSet hT h𝒜 ℬ F f ↔ IsStressSolution hT h𝒜 ℬ F f σ := by rfl
theorem strainSolutionSet_def (𝒜' : FourthOrderTensorSpace d Ω) :
    strainSolutionSet hT 𝒜' ℬ F f = {ω' | IsStrainSolution hT 𝒜' ℬ F f ω'} := by rfl
@[simp, grind =] theorem mem_strainSolutionSet_iff (𝒜' : FourthOrderTensorSpace d Ω) :
    ω ∈ strainSolutionSet hT 𝒜' ℬ F f ↔ IsStrainSolution hT 𝒜' ℬ F f ω := by rfl
end SolutionSetAPI
/-- Constructive kinematic homeomorphism $C([0, T]; V) \simeq_t C([0, T];
\mathrm{range}(\boldsymbol{\varepsilon}))$ induced by `strainOp` and `strainLeftInverseOp`. -/
def strainRangeHomeomorph :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) ≃ₜ
      C(Icc (0 : ℝ) T, LinearMap.range
        (strainOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
          StressSpace Ω).toLinearMap) where
  toFun := (ContinuousMap.mk
    (fun v ↦ ⟨strainOp v, LinearMap.mem_range_self _ v⟩)
    (strainOp.continuous.subtype_mk _)).comp
  invFun := (ContinuousMap.mk
    (strainLeftInverseOp.comp (LinearMap.range
      (strainOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
        StressSpace Ω).toLinearMap).subtypeL)
    (strainLeftInverseOp.comp _).continuous).comp
  left_inv u := ContinuousMap.ext fun t ↦ strainLeftInverseOp_strainOp (u t)
  right_inv ω := ContinuousMap.ext fun t ↦ Subtype.ext <| by
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp (ω t).2
    change strainOp (strainLeftInverseOp (ω t).1) = (ω t).1
    rw [← hv, ContinuousLinearMap.coe_coe, strainLeftInverseOp_strainOp]
  continuous_toFun := ContinuousMap.continuous_postcomp _
  continuous_invFun := ContinuousMap.continuous_postcomp _
@[simp, grind =] theorem coe_strainRangeHomeomorph_apply
    (u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
    (t : Icc (0 : ℝ) T) :
    ((strainRangeHomeomorph u t : LinearMap.range
      (strainOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
        StressSpace Ω).toLinearMap) : StressSpace Ω) = strainOp (u t) := by rfl
@[simp, grind =] theorem strainRangeHomeomorph_symm_apply
    (ω : C(Icc (0 : ℝ) T, LinearMap.range
      (strainOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
        StressSpace Ω).toLinearMap)) :
    strainRangeHomeomorph.symm ω = strainLeftInverseTrajectory
      ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp ω) :=
  ContinuousMap.ext fun t ↦ (strainLeftInverseTrajectory_apply
    ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp ω) t).symm
private def liftLinearIsometryEquivTrajectory {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) :
    C(Icc (0 : ℝ) T, X) ≃ₜ C(Icc (0 : ℝ) T, Y) where
  toFun := (ContinuousMap.mk e e.continuous).comp
  invFun := (ContinuousMap.mk e.symm e.symm.continuous).comp
  left_inv u := ContinuousMap.ext fun t ↦ e.symm_apply_apply (u t)
  right_inv ω := ContinuousMap.ext fun t ↦ e.apply_symm_apply (ω t)
  continuous_toFun := ContinuousMap.continuous_postcomp _
  continuous_invFun := ContinuousMap.continuous_postcomp _
section DualityTheorems
variable (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
  (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
  (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
include hT h𝒜 ℬ hF f
/-- **Constructive Kinematic-Subspace Duality ($\mathcal{P}_1^V \leftrightarrow
\mathcal{P}_3^V|_{\mathrm{range}(\boldsymbol{\varepsilon})}$)**: `strainRangeHomeomorph` is a
problem-duality operator from Problem $\mathcal{P}_1^V$ to Problem $\mathcal{P}_3^V$ restricted to
kinematically compatible trajectories $C([0, T]; \mathrm{range}(\boldsymbol{\varepsilon}))$. -/
theorem isProblemDualityOp_strainRangeHomeomorph :
    PaperLib.VariationalAnalysis.IsProblemDualityOp (displacementSolutionSet hT 𝒜 ℬ F f)
      {ω : C(Icc (0 : ℝ) T, LinearMap.range
          (strainOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
            StressSpace Ω).toLinearMap) |
        IsStrainSolution hT 𝒜 ℬ F f
          ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp ω)}
      strainRangeHomeomorph := by
  refine isProblemDualityOp_of_homeomorph strainRangeHomeomorph fun u ↦ ?_
  have hcomp : (ContinuousMap.mk Subtype.val continuous_subtype_val).comp
      (strainRangeHomeomorph u) = strainTrajectory u :=
    ContinuousMap.ext fun t ↦ (strainTrajectory_apply u t).symm
  rw [mem_displacementSolutionSet_iff, Set.mem_ofPred_eq, hcomp]
  exact (isStrainSolution_strainTrajectory_iff_isDisplacementSolution h𝒜 hF f u).symm
/-- **Constructive Constitutive Duality ($\mathcal{P}_3^V \to \mathcal{P}_2^V$)**: the forward
viscoelastic constitutive map $\widetilde{A} + \widetilde{\mathcal{S}}$ is a problem-duality
operator on $C([0, T]; Q)$ from Problem $\mathcal{P}_3^V$ to Problem $\mathcal{P}_2^V$. -/
theorem isProblemDualityOp_stressConstitutiveMap :
    PaperLib.VariationalAnalysis.IsProblemDualityOp (strainSolutionSet hT 𝒜 ℬ F f)
      (stressSolutionSet hT h𝒜 ℬ F f) (stressConstitutiveMap hT 𝒜 ℬ) := by
  have heq : ⇑(stressConstitutiveHomeomorph hT h𝒜 ℬ) = stressConstitutiveMap hT 𝒜 ℬ :=
    funext (stressConstitutiveHomeomorph_apply hT h𝒜 ℬ)
  rw [← heq]
  refine isProblemDualityOp_of_homeomorph (stressConstitutiveHomeomorph hT h𝒜 ℬ) fun ω ↦ ?_
  rw [mem_strainSolutionSet_iff, mem_stressSolutionSet_iff, stressConstitutiveHomeomorph_apply]
  exact (isStressSolution_stressConstitutiveMap_iff_isStrainSolution h𝒜 hF f ω).symm
/-- **Constructive Inverse Constitutive Duality ($\mathcal{P}_2^V \to \mathcal{P}_3^V$)**: the
inverse viscoelastic constitutive map $\widetilde{A}^{-1} + \widetilde{\mathcal{R}}$ is a
problem-duality operator on $C([0, T]; Q)$ from Problem $\mathcal{P}_2^V$ to Problem
$\mathcal{P}_3^V$. -/
theorem isProblemDualityOp_stressInverseConstitutiveMap :
    PaperLib.VariationalAnalysis.IsProblemDualityOp (stressSolutionSet hT h𝒜 ℬ F f)
      (strainSolutionSet hT 𝒜 ℬ F f) (stressInverseConstitutiveMap hT h𝒜 ℬ) :=
  (isProblemDualityOp_stressConstitutiveMap hT h𝒜 ℬ hF f).symm_of_inverse
    (stressInverseConstitutiveMap_stressConstitutiveMap hT h𝒜 ℬ)
    (stressConstitutiveMap_stressInverseConstitutiveMap hT h𝒜 ℬ)
    (by
      have heq : ⇑(stressConstitutiveHomeomorph hT h𝒜 ℬ).symm =
          stressInverseConstitutiveMap hT h𝒜 ℬ :=
        funext (stressConstitutiveHomeomorph_symm_apply hT h𝒜 ℬ)
      rw [← heq]; exact (stressConstitutiveHomeomorph hT h𝒜 ℬ).continuous_symm)
/-- Problem $\mathcal{P}_3^V$ and Problem $\mathcal{P}_2^V$ are dual problems on $C([0, T]; Q)$. -/
theorem areDualProblems_strain_stress :
    AreDualProblems (strainSolutionSet hT 𝒜 ℬ F f)
      (stressSolutionSet hT h𝒜 ℬ F f) :=
  PaperLib.VariationalAnalysis.areDualProblems_iff.mpr
    ⟨stressConstitutiveMap hT 𝒜 ℬ, isProblemDualityOp_stressConstitutiveMap hT h𝒜 ℬ hF f⟩
/-- Problem $\mathcal{P}_2^V$ and Problem $\mathcal{P}_3^V$ are dual problems on $C([0, T]; Q)$. -/
theorem areDualProblems_stress_strain :
    AreDualProblems (stressSolutionSet hT h𝒜 ℬ F f)
      (strainSolutionSet hT 𝒜 ℬ F f) :=
  PaperLib.VariationalAnalysis.areDualProblems_iff.mpr
    ⟨stressInverseConstitutiveMap hT h𝒜 ℬ,
      isProblemDualityOp_stressInverseConstitutiveMap hT h𝒜 ℬ hF f⟩
/-- Ambient-space topological duality from Problem $\mathcal{P}_1^V$ on $C([0, T]; V)$ to Problem
$\mathcal{P}_3^V$ on $C([0, T]; Q)$. -/
theorem areDualProblems_displacement_strain :
    AreDualProblems (displacementSolutionSet hT 𝒜 ℬ F f)
      (strainSolutionSet hT 𝒜 ℬ F f) := by
  obtain ⟨eVQ⟩ := nonempty_clampedDisplacement_linearIsometryEquiv_stressSpace
    (hd := hd) (hΩ := hΩ) (hconn := hconn) (hΓ₁_meas := hΓ₁_meas) (hΓ₁_sub := hΓ₁_sub)
    (hΓ₁_pos := hΓ₁_pos)
  let E := liftLinearIsometryEquivTrajectory (T := T) eVQ
  let u₀ := displacementSolution hT h𝒜 ℬ hF f
  let ω₀ := strainSolution hT h𝒜 ℬ hF f
  let D := E.trans (Homeomorph.addRight (ω₀ - E u₀))
  refine PaperLib.VariationalAnalysis.areDualProblems_iff_exists_homeomorph.mpr ⟨D, fun u ↦ ?_⟩
  have hu_iff : u ∈ displacementSolutionSet hT 𝒜 ℬ F f ↔ u = u₀ := by
    rw [mem_displacementSolutionSet_iff]
    exact ⟨fun hu ↦ (displacementSolution_eq hT h𝒜 ℬ hF f hu).symm,
      fun hEq ↦ hEq ▸ isDisplacementSolution_displacementSolution hT h𝒜 ℬ hF f⟩
  have hω_iff : D u ∈ strainSolutionSet hT 𝒜 ℬ F f ↔ D u = ω₀ := by
    rw [mem_strainSolutionSet_iff]
    exact ⟨fun hω ↦ (strainSolution_eq hT h𝒜 ℬ hF f hω).symm,
      fun hD ↦ hD ▸ isStrainSolution_strainSolution hT h𝒜 ℬ hF f⟩
  rw [hu_iff, hω_iff]
  change u = u₀ ↔ E u + (ω₀ - E u₀) = ω₀
  refine ⟨by rintro rfl; exact add_sub_cancel (E u₀) ω₀, fun hEq ↦ E.injective ?_⟩
  calc E u = (E u + (ω₀ - E u₀)) - (ω₀ - E u₀) := (add_sub_cancel_right _ _).symm
    _ = ω₀ - (ω₀ - E u₀) := by rw [hEq]
    _ = E u₀ := sub_sub_self ω₀ (E u₀)
/-- Ambient-space topological duality from Problem $\mathcal{P}_3^V$ on $C([0, T]; Q)$ to Problem
$\mathcal{P}_1^V$ on $C([0, T]; V)$. -/
theorem areDualProblems_strain_displacement :
    AreDualProblems (strainSolutionSet hT 𝒜 ℬ F f)
      (displacementSolutionSet hT 𝒜 ℬ F f) :=
  (areDualProblems_displacement_strain hT h𝒜 ℬ hF f).symm
/-- Ambient-space topological duality from Problem $\mathcal{P}_1^V$ on $C([0, T]; V)$ to Problem
$\mathcal{P}_2^V$ on $C([0, T]; Q)$. -/
theorem areDualProblems_displacement_stress :
    AreDualProblems (displacementSolutionSet hT 𝒜 ℬ F f)
      (stressSolutionSet hT h𝒜 ℬ F f) :=
  (areDualProblems_displacement_strain hT h𝒜 ℬ hF f).trans
    (areDualProblems_strain_stress hT h𝒜 ℬ hF f)
/-- Ambient-space topological duality from Problem $\mathcal{P}_2^V$ on $C([0, T]; Q)$ to Problem
$\mathcal{P}_1^V$ on $C([0, T]; V)$. -/
theorem areDualProblems_stress_displacement :
    AreDualProblems (stressSolutionSet hT h𝒜 ℬ F f)
      (displacementSolutionSet hT 𝒜 ℬ F f) :=
  (areDualProblems_displacement_stress hT h𝒜 ℬ hF f).symm
/-- **Pairwise Topological Duality of Problems $\mathcal{P}_1^V$, $\mathcal{P}_2^V$, and
$\mathcal{P}_3^V$**: all six ordered pairs among `displacementSolutionSet`, `stressSolutionSet`, and
`strainSolutionSet` satisfy `AreDualProblems` on their ambient spaces
$C([0, T]; V)$ and $C([0, T]; Q)$. -/
theorem pairwise_areDualProblems :
    let P₁ := displacementSolutionSet hT 𝒜 ℬ F f
    let P₂ := stressSolutionSet hT h𝒜 ℬ F f
    let P₃ := strainSolutionSet hT 𝒜 ℬ F f
    AreDualProblems P₁ P₂ ∧ AreDualProblems P₂ P₁ ∧
      AreDualProblems P₁ P₃ ∧ AreDualProblems P₃ P₁ ∧
      AreDualProblems P₂ P₃ ∧ AreDualProblems P₃ P₂ :=
  ⟨areDualProblems_displacement_stress hT h𝒜 ℬ hF f,
    areDualProblems_stress_displacement hT h𝒜 ℬ hF f,
    areDualProblems_displacement_strain hT h𝒜 ℬ hF f,
    areDualProblems_strain_displacement hT h𝒜 ℬ hF f,
    areDualProblems_stress_strain hT h𝒜 ℬ hF f,
    areDualProblems_strain_stress hT h𝒜 ℬ hF f⟩
end DualityTheorems
end PairwiseTopologicalDuality

/-! ### Section 4: Quantitative Grönwall–Lipschitz Data Dependence and Vanishing-Relaxation
Purely Elastic Limit -/
section GronwallStabilityAndElasticLimit
variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
  {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
private lemma norm_stressConstitutiveMap_sub_le (hT : 0 ≤ T) (𝒜 : FourthOrderTensorSpace d Ω)
    (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (ω₁ ω₂ : C(Icc (0 : ℝ) T, StressSpace Ω)) :
    ‖stressConstitutiveMap hT 𝒜 ℬ ω₁ - stressConstitutiveMap hT 𝒜 ℬ ω₂‖ ≤
      (‖stressElasticityOp 𝒜‖ + ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T) *
        ‖ω₁ - ω₂‖ := by
  have hS : ‖stressRelaxationOp hT ℬ ω₁ - stressRelaxationOp hT ℬ ω₂‖ ≤
      (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T) * ‖ω₁ - ω₂‖ :=
    (isHistoryDependentWith_stressRelaxationOp hT ℬ).norm_sub_le (by positivity) ω₁ ω₂
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have hsub : (stressConstitutiveMap hT 𝒜 ℬ ω₁ - stressConstitutiveMap hT 𝒜 ℬ ω₂) t =
      stressElasticityOp 𝒜 ((ω₁ - ω₂) t) +
        (stressRelaxationOp hT ℬ ω₁ - stressRelaxationOp hT ℬ ω₂) t := by
    change stressConstitutiveMap hT 𝒜 ℬ ω₁ t - stressConstitutiveMap hT 𝒜 ℬ ω₂ t =
      stressElasticityOp 𝒜 (ω₁ t - ω₂ t) +
        (stressRelaxationOp hT ℬ ω₁ t - stressRelaxationOp hT ℬ ω₂ t)
    rw [stressConstitutiveMap_apply, stressConstitutiveMap_apply, map_sub]; abel
  rw [hsub]
  calc ‖stressElasticityOp 𝒜 ((ω₁ - ω₂) t) +
        (stressRelaxationOp hT ℬ ω₁ - stressRelaxationOp hT ℬ ω₂) t‖
    _ ≤ ‖stressElasticityOp 𝒜 ((ω₁ - ω₂) t)‖ +
          ‖(stressRelaxationOp hT ℬ ω₁ - stressRelaxationOp hT ℬ ω₂) t‖ := norm_add_le _ _
    _ ≤ ‖stressElasticityOp 𝒜‖ * ‖ω₁ - ω₂‖ +
          (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T) * ‖ω₁ - ω₂‖ :=
        add_le_add
          (((stressElasticityOp 𝒜).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((ω₁ - ω₂).norm_coe_le_norm t) (norm_nonneg _)))
          (((stressRelaxationOp hT ℬ ω₁ - stressRelaxationOp hT ℬ ω₂).norm_coe_le_norm t).trans hS)
    _ = (‖stressElasticityOp 𝒜‖ + ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T) *
          ‖ω₁ - ω₂‖ := (add_mul _ _ _).symm
/-- **Joint Grönwall Perturbation Estimate for Problem $\mathcal{P}_1^V$**: for any two solutions
$\mathbf{u}_1, \mathbf{u}_2 \in C([0, T]; V)$ corresponding to data $(\mathcal{B}_1, F_1,
\mathbf{f}_1)$ and $(\mathcal{B}_2, F_2, \mathbf{f}_2)$ under uniform ellipticity of
$\mathcal{A}$, $\|\mathbf{u}_1 - \mathbf{u}_2\|_{C([0, T]; V)}$ is bounded linearly in
$\|F_1 - F_2\|_{L^2(\Gamma_3)}$, $\|\mathbf{f}_1 - \mathbf{f}_2\|_{C([0, T]; V)}$, and
$\|\mathcal{B}_1 - \mathcal{B}_2\|_{C([0, T]; \mathbf{Q}_\infty)} \|\mathbf{u}_2\|_{C([0, T]; V)}$.
-/
theorem norm_sub_le_of_isDisplacementSolution (hT : 0 ≤ T) {m_𝒜 : ℝ}
    {𝒜 : FourthOrderTensorSpace d Ω} (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
    {ℬ₁ ℬ₂ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω)}
    {F₁ F₂ : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
    {f₁ f₂ u₁ u₂ : C(Icc (0 : ℝ) T,
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)}
    (hu₁ : IsDisplacementSolution hT 𝒜 ℬ₁ F₁ f₁ u₁)
    (hu₂ : IsDisplacementSolution hT 𝒜 ℬ₂ F₂ f₂ u₂) :
    ‖u₁ - u₂‖ ≤
      m_𝒜⁻¹ * Real.exp (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ₁‖ * T / m_𝒜) *
        (‖(boundaryTraceOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
            _)‖ * ‖F₁ - F₂‖ + ‖f₁ - f₂‖ +
          ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * T * ‖ℬ₁ - ℬ₂‖ * ‖u₂‖) := by
  have hm : 0 < m_𝒜 := ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1
  let γ := (boundaryTraceOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)
  let L₁ := ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ₁‖
  let K := L₁ / m_𝒜
  let δ := ‖γ‖ * ‖F₁ - F₂‖ + ‖f₁ - f₂‖ +
    ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * T * ‖ℬ₁ - ℬ₂‖ * ‖u₂‖
  let c := m_𝒜⁻¹ * δ
  have hK : 0 ≤ K := by positivity
  have hc : 0 ≤ c := by positivity
  have hpt (t : Icc (0 : ℝ) T) :
      ‖u₁ t - u₂ t‖ ≤ c + K * ∫ s in (0 : ℝ)..(t : ℝ),
        ‖u₁ (projIcc 0 T hT s) - u₂ (projIcc 0 T hT s)‖ := by
    by_cases hzero : ‖u₁ t - u₂ t‖ = 0
    · rw [hzero]
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ),
          ‖u₁ (projIcc 0 T hT s) - u₂ (projIcc 0 T hT s)‖ :=
        intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ norm_nonneg _
      exact add_nonneg hc (mul_nonneg hK hint_nn)
    · have hpos : 0 < ‖u₁ t - u₂ t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hv₁ := (isDisplacementSolution_iff hT ℬ₁ F₁ f₁ u₁ 𝒜).mp hu₁ t (u₂ t)
      have hv₂ := (isDisplacementSolution_iff hT ℬ₂ F₂ f₂ u₂ 𝒜).mp hu₂ t (u₁ t)
      have hneg : u₂ t - u₁ t = -(u₁ t - u₂ t) := by abel
      rw [hneg, inner_neg_right, inner_neg_right, inner_neg_right] at hv₁
      have hsum : ⟪displacementElasticityOp 𝒜 (u₁ t) - displacementElasticityOp 𝒜 (u₂ t),
          u₁ t - u₂ t⟫_ℝ ≤
          ⟪displacementRelaxationOp hT ℬ₁ u₁ t - displacementRelaxationOp hT ℬ₂ u₂ t,
            u₂ t - u₁ t⟫_ℝ +
          ((contactFunctional F₁ (u₂ t) - contactFunctional F₁ (u₁ t)) -
            (contactFunctional F₂ (u₂ t) - contactFunctional F₂ (u₁ t))) +
          ⟪f₁ t - f₂ t, u₁ t - u₂ t⟫_ℝ := by
        rw [inner_sub_left, hneg, inner_neg_right, inner_sub_left, inner_sub_left]; linarith
      have hmono := mul_norm_sub_sq_le_inner_displacementElasticityOp h𝒜 (u₁ t) (u₂ t)
      have hS_in : ⟪displacementRelaxationOp hT ℬ₁ u₁ t - displacementRelaxationOp hT ℬ₂ u₂ t,
          u₂ t - u₁ t⟫_ℝ ≤
          ‖displacementRelaxationOp hT ℬ₁ u₁ t - displacementRelaxationOp hT ℬ₂ u₂ t‖ *
            ‖u₁ t - u₂ t‖ :=
        (real_inner_le_norm _ _).trans_eq (by rw [norm_sub_rev (u₂ t) (u₁ t)])
      have hj_in : (contactFunctional F₁ (u₂ t) - contactFunctional F₁ (u₁ t)) -
          (contactFunctional F₂ (u₂ t) - contactFunctional F₂ (u₁ t)) ≤
          (‖γ‖ * ‖F₁ - F₂‖) * ‖u₁ t - u₂ t‖ := by
        refine (le_abs_self _).trans
          ((abs_contactFunctional_sub_left_le F₁ F₂ (u₁ t) (u₂ t)).trans ?_)
        calc ‖F₁ - F₂‖ * ‖γ (u₂ t - u₁ t)‖
          _ ≤ ‖F₁ - F₂‖ * (‖γ‖ * ‖u₂ t - u₁ t‖) :=
              mul_le_mul_of_nonneg_left (γ.le_opNorm _) (norm_nonneg _)
          _ = (‖γ‖ * ‖F₁ - F₂‖) * ‖u₁ t - u₂ t‖ := by rw [norm_sub_rev (u₂ t) (u₁ t)]; ring
      have hf_in : ⟪f₁ t - f₂ t, u₁ t - u₂ t⟫_ℝ ≤ ‖f₁ - f₂‖ * ‖u₁ t - u₂ t‖ :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((f₁ - f₂).norm_coe_le_norm t) (norm_nonneg _))
      have hquad : (m_𝒜 * ‖u₁ t - u₂ t‖) * ‖u₁ t - u₂ t‖ ≤
          (‖displacementRelaxationOp hT ℬ₁ u₁ t - displacementRelaxationOp hT ℬ₂ u₂ t‖ +
            ‖γ‖ * ‖F₁ - F₂‖ + ‖f₁ - f₂‖) * ‖u₁ t - u₂ t‖ := by
        calc (m_𝒜 * ‖u₁ t - u₂ t‖) * ‖u₁ t - u₂ t‖ = m_𝒜 * ‖u₁ t - u₂ t‖ ^ 2 := by ring
          _ ≤ _ := hmono.trans (hsum.trans (by linarith))
      have hlin := le_of_mul_le_mul_right hquad hpos
      have hS_split : ‖displacementRelaxationOp hT ℬ₁ u₁ t -
          displacementRelaxationOp hT ℬ₂ u₂ t‖ ≤
          L₁ * (∫ s in (0 : ℝ)..(t : ℝ), ‖u₁ (projIcc 0 T hT s) - u₂ (projIcc 0 T hT s)‖) +
            ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * T * ‖ℬ₁ - ℬ₂‖ * ‖u₂‖ := by
        calc ‖displacementRelaxationOp hT ℬ₁ u₁ t - displacementRelaxationOp hT ℬ₂ u₂ t‖
          _ = ‖(displacementRelaxationOp hT ℬ₁ u₁ t - displacementRelaxationOp hT ℬ₁ u₂ t) +
                (displacementRelaxationOp hT ℬ₁ u₂ t - displacementRelaxationOp hT ℬ₂ u₂ t)‖ := by
              congr 1; abel
          _ ≤ ‖displacementRelaxationOp hT ℬ₁ u₁ t - displacementRelaxationOp hT ℬ₁ u₂ t‖ +
                ‖displacementRelaxationOp hT ℬ₁ u₂ t - displacementRelaxationOp hT ℬ₂ u₂ t‖ :=
              norm_add_le _ _
          _ ≤ _ := add_le_add
              ((PaperLib.ContinuousMap.isHistoryDependentWith_iff hT L₁ _).mp
                (isHistoryDependentWith_displacementRelaxationOp hT ℬ₁) u₁ u₂ t)
              (((displacementRelaxationOp hT ℬ₁ u₂ -
                displacementRelaxationOp hT ℬ₂ u₂).norm_coe_le_norm t).trans
                  (norm_displacementRelaxationOp_sub_left_le hT ℬ₁ ℬ₂ u₂))
      have hdiv : ‖u₁ t - u₂ t‖ ≤ m_𝒜⁻¹ * (L₁ *
          (∫ s in (0 : ℝ)..(t : ℝ), ‖u₁ (projIcc 0 T hT s) - u₂ (projIcc 0 T hT s)‖) + δ) :=
        (le_inv_mul_iff₀ hm).mpr (by dsimp only [δ]; linarith)
      calc ‖u₁ t - u₂ t‖ ≤ _ := hdiv
        _ = c + K * ∫ s in (0 : ℝ)..(t : ℝ), ‖u₁ (projIcc 0 T hT s) - u₂ (projIcc 0 T hT s)‖ := by
            dsimp only [c, K]; ring
  let φ : ℝ → ℝ := fun s ↦ ‖u₁ (projIcc 0 T hT s) - u₂ (projIcc 0 T hT s)‖
  have hφ : ContinuousOn φ (Icc 0 T) := (by fun_prop : Continuous φ).continuousOn
  have hstep : ∀ s ∈ Icc (0 : ℝ) T, φ s ≤ c + K * ∫ τ in (0 : ℝ)..s, φ τ := fun s hs ↦ by
    simpa only [φ, projIcc_of_mem hT hs] using hpt ⟨s, hs⟩
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ hK hstep (t : ℝ) t.2
  simp only [φ, projIcc_val hT t, sub_zero] at hgron
  calc ‖(u₁ - u₂) t‖
    _ ≤ c * Real.exp (K * (t : ℝ)) := hgron
    _ ≤ c * Real.exp (K * T) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hK)) hc
    _ = m_𝒜⁻¹ * Real.exp (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ₁‖ * T / m_𝒜) * δ := by
        dsimp only [c, K, L₁]; rw [div_mul_eq_mul_div]; ring
section LipschitzAndElasticLimit
variable (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
include hT h𝒜 ℬ
/-- Quantitative Lipschitz estimate for `displacementSolution` with respect to $(F, \mathbf{f}) \in
L^2(\Gamma_3) \times C([0, T]; V)$. -/
theorem norm_displacementSolution_sub_le
    {F₁ F₂ : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
    (hF₁ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₁)
    (hF₂ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₂)
    (f₁ f₂ : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) :
    ‖displacementSolution hT h𝒜 ℬ hF₁ f₁ - displacementSolution hT h𝒜 ℬ hF₂ f₂‖ ≤
      m_𝒜⁻¹ * Real.exp (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T / m_𝒜) *
        (‖(boundaryTraceOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
            _)‖ * ‖F₁ - F₂‖ + ‖f₁ - f₂‖) := by
  have h := norm_sub_le_of_isDisplacementSolution hT h𝒜
    (isDisplacementSolution_displacementSolution hT h𝒜 ℬ hF₁ f₁)
    (isDisplacementSolution_displacementSolution hT h𝒜 ℬ hF₂ f₂)
  simpa only [sub_self, norm_zero, mul_zero, zero_mul, add_zero] using h
/-- Quantitative Lipschitz estimate for `strainSolution` with respect to $(F, \mathbf{f})$. -/
theorem norm_strainSolution_sub_le
    {F₁ F₂ : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
    (hF₁ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₁)
    (hF₂ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₂)
    (f₁ f₂ : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) :
    ‖strainSolution hT h𝒜 ℬ hF₁ f₁ - strainSolution hT h𝒜 ℬ hF₂ f₂‖ ≤
      m_𝒜⁻¹ * Real.exp (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T / m_𝒜) *
        (‖(boundaryTraceOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
            _)‖ * ‖F₁ - F₂‖ + ‖f₁ - f₂‖) := by
  rw [strainSolution_eq_strainTrajectory, strainSolution_eq_strainTrajectory,
    ← strainTrajectory_sub, norm_strainTrajectory]
  exact norm_displacementSolution_sub_le hT h𝒜 ℬ hF₁ hF₂ f₁ f₂
/-- Quantitative Lipschitz estimate for `stressSolution` with respect to $(F, \mathbf{f})$. -/
theorem norm_stressSolution_sub_le
    {F₁ F₂ : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
    (hF₁ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₁)
    (hF₂ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₂)
    (f₁ f₂ : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) :
    ‖stressSolution hT h𝒜 ℬ hF₁ f₁ - stressSolution hT h𝒜 ℬ hF₂ f₂‖ ≤
      (‖stressElasticityOp 𝒜‖ + ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T) *
        (m_𝒜⁻¹ * Real.exp (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T / m_𝒜) *
          (‖(boundaryTraceOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
              _)‖ * ‖F₁ - F₂‖ + ‖f₁ - f₂‖)) := by
  rw [stressSolution_eq_stressConstitutiveMap, stressSolution_eq_stressConstitutiveMap]
  exact (norm_stressConstitutiveMap_sub_le hT 𝒜 ℬ _ _).trans
    (mul_le_mul_of_nonneg_left (norm_strainSolution_sub_le hT h𝒜 ℬ hF₁ hF₂ f₁ f₂) (by positivity))
end LipschitzAndElasticLimit
section UniformLipschitzConstants
variable (hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos Γ₃) (hT : 0 ≤ T) {m_𝒜 : ℝ}
  {𝒜 : FourthOrderTensorSpace d Ω} (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
  (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
include hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos Γ₃ hT h𝒜 ℬ
/-- **Lipschitz Continuous Data Dependence of `displacementSolution`**: there exists $C > 0$
independent of $(F_i, \mathbf{f}^i)$ such that $\|\mathbf{u}_1 - \mathbf{u}_2\|_{C([0, T]; V)} \le
C (\|F_1 - F_2\|_{L^2(\Gamma_3)} + \|\mathbf{f}^1 - \mathbf{f}^2\|_{C([0, T]; V)})$. -/
theorem exists_pos_lipschitz_displacementSolution :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F₁ F₂ : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
        (hF₁ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₁)
        (hF₂ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₂)
        (f₁ f₂ : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)),
        ‖displacementSolution hT h𝒜 ℬ hF₁ f₁ - displacementSolution hT h𝒜 ℬ hF₂ f₂‖ ≤
          C * (‖F₁ - F₂‖ + ‖f₁ - f₂‖) := by
  have hm : 0 < m_𝒜 := ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1
  let γ := (boundaryTraceOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)
  let K₀ := m_𝒜⁻¹ * Real.exp (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T / m_𝒜)
  let M := max ‖γ‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK₀_nn : 0 ≤ K₀ := by positivity
  refine ⟨K₀ * M, by positivity, fun {F₁ F₂} hF₁ hF₂ f₁ f₂ ↦
    (norm_displacementSolution_sub_le hT h𝒜 ℬ hF₁ hF₂ f₁ f₂).trans ?_⟩
  have hinner : ‖γ‖ * ‖F₁ - F₂‖ + ‖f₁ - f₂‖ ≤ M * (‖F₁ - F₂‖ + ‖f₁ - f₂‖) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      ((one_mul ‖f₁ - f₂‖).symm.le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_left hinner hK₀_nn).trans_eq (mul_assoc K₀ M _).symm
/-- **Lipschitz Continuous Data Dependence of `strainSolution`**: there exists $C > 0$ independent
of $(F_i, \mathbf{f}^i)$ bounding $\|\boldsymbol{\omega}_1 - \boldsymbol{\omega}_2\|_{C([0, T]; Q)}$
by $C (\|F_1 - F_2\|_{L^2(\Gamma_3)} + \|\mathbf{f}^1 - \mathbf{f}^2\|_{C([0, T]; V)})$. -/
theorem exists_pos_lipschitz_strainSolution :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F₁ F₂ : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
        (hF₁ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₁)
        (hF₂ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₂)
        (f₁ f₂ : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)),
        ‖strainSolution hT h𝒜 ℬ hF₁ f₁ - strainSolution hT h𝒜 ℬ hF₂ f₂‖ ≤
          C * (‖F₁ - F₂‖ + ‖f₁ - f₂‖) := by
  obtain ⟨C, hC, hlip⟩ := exists_pos_lipschitz_displacementSolution
    hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos Γ₃ hT h𝒜 ℬ
  refine ⟨C, hC, fun hF₁ hF₂ f₁ f₂ ↦ ?_⟩
  rw [strainSolution_eq_strainTrajectory, strainSolution_eq_strainTrajectory,
    ← strainTrajectory_sub, norm_strainTrajectory]
  exact hlip hF₁ hF₂ f₁ f₂
/-- **Lipschitz Continuous Data Dependence of `stressSolution`**: there exists $C > 0$ independent
of $(F_i, \mathbf{f}^i)$ bounding $\|\boldsymbol{\sigma}_1 - \boldsymbol{\sigma}_2\|_{C([0, T]; Q)}$
by $C (\|F_1 - F_2\|_{L^2(\Gamma_3)} + \|\mathbf{f}^1 - \mathbf{f}^2\|_{C([0, T]; V)})$. -/
theorem exists_pos_lipschitz_stressSolution :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F₁ F₂ : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
        (hF₁ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₁)
        (hF₂ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₂)
        (f₁ f₂ : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)),
        ‖stressSolution hT h𝒜 ℬ hF₁ f₁ - stressSolution hT h𝒜 ℬ hF₂ f₂‖ ≤
          C * (‖F₁ - F₂‖ + ‖f₁ - f₂‖) := by
  obtain ⟨C₀, hC₀, hlip⟩ := exists_pos_lipschitz_strainSolution
    hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos Γ₃ hT h𝒜 ℬ
  let L_const := ‖stressElasticityOp 𝒜‖ + ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T + 1
  have hL_pos : 0 < L_const := by positivity
  refine ⟨L_const * C₀, mul_pos hL_pos hC₀, fun hF₁ hF₂ f₁ f₂ ↦ ?_⟩
  rw [stressSolution_eq_stressConstitutiveMap, stressSolution_eq_stressConstitutiveMap, mul_assoc]
  exact ((norm_stressConstitutiveMap_sub_le hT 𝒜 ℬ _ _).trans
    (mul_le_mul_of_nonneg_right (by dsimp only [L_const]; linarith) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hlip hF₁ hF₂ f₁ f₂) hL_pos.le)
/-- **Lipschitz Continuous Data Dependence of `weakContactSolution`**: there exists $C > 0$
independent of $(F_i, \mathbf{f}^i)$ bounding the product trajectory norm of
`weakContactSolution` by $C (\|F_1 - F_2\|_{L^2(\Gamma_3)} +
\|\mathbf{f}^1 - \mathbf{f}^2\|_{C([0, T]; V)})$. -/
theorem exists_pos_lipschitz_weakContactSolution :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F₁ F₂ : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
        (hF₁ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₁)
        (hF₂ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₂)
        (f₁ f₂ : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)),
        ‖weakContactSolution hT h𝒜 ℬ hF₁ f₁ - weakContactSolution hT h𝒜 ℬ hF₂ f₂‖ ≤
          C * (‖F₁ - F₂‖ + ‖f₁ - f₂‖) := by
  obtain ⟨Cu, hCu, hlip_u⟩ := exists_pos_lipschitz_displacementSolution
    hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos Γ₃ hT h𝒜 ℬ
  obtain ⟨Cσ, hCσ, hlip_σ⟩ := exists_pos_lipschitz_stressSolution
    hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos Γ₃ hT h𝒜 ℬ
  obtain ⟨Cω, _, hlip_ω⟩ := exists_pos_lipschitz_strainSolution
    hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos Γ₃ hT h𝒜 ℬ
  let C := max Cu (max Cσ Cω)
  refine ⟨C, lt_of_lt_of_le hCu (le_max_left _ _), fun {F₁ F₂} hF₁ hF₂ f₁ f₂ ↦ ?_⟩
  have hdata_nn : 0 ≤ ‖F₁ - F₂‖ + ‖f₁ - f₂‖ := by positivity
  rw [weakContactSolution_eq_triple, weakContactSolution_eq_triple, Prod.norm_def, Prod.fst_sub,
    Prod.snd_sub, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (hlip_u hF₁ hF₂ f₁ f₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdata_nn)
  · exact (hlip_σ hF₁ hF₂ f₁ f₂).trans (mul_le_mul_of_nonneg_right
      ((le_max_left Cσ Cω).trans (le_max_right Cu _)) hdata_nn)
  · exact (hlip_ω hF₁ hF₂ f₁ f₂).trans (mul_le_mul_of_nonneg_right
      ((le_max_right Cσ Cω).trans (le_max_right Cu _)) hdata_nn)
/-- **Lipschitz Stability in $(F, \mathbf{f}_0, \mathbf{f}_2)$ via `forceTrajectory`**: there exists
$C > 0$ independent of the yield limits and applied body/traction force densities such that
`weakContactSolution` along `forceTrajectory f₀ f₂` depends $C$-Lipschitz continuously on
$(F, \mathbf{f}_0, \mathbf{f}_2)$. -/
theorem exists_pos_lipschitz_weakContactSolution_forces (Γ₂ : Set (EuclideanSpace ℝ (Fin d))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F₁ F₂ : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
        (hF₁ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₁)
        (hF₂ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₂)
        (f₀ g₀ : C(Icc (0 : ℝ) T, PiLp 2 (fun _ : Fin d ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))))
        (f₂ g₂ : C(Icc (0 : ℝ) T, PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2
          ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
            Γ₂)))),
        ‖weakContactSolution hT h𝒜 ℬ hF₁ (forceTrajectory f₀ f₂ :
            C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) -
          weakContactSolution hT h𝒜 ℬ hF₂ (forceTrajectory g₀ g₂ :
            C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))‖ ≤
          C * (‖F₁ - F₂‖ + ‖f₀ - g₀‖ + ‖f₂ - g₂‖) := by
  obtain ⟨C₀, hC₀, hlip⟩ := exists_pos_lipschitz_weakContactSolution
    hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos Γ₃ hT h𝒜 ℬ
  let K_val := ‖(displacementValueOp :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖
  let K_tr := ‖(partialTraceOp Γ₂ :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖
  let M := max 1 (max K_val K_tr)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₀ * M, mul_pos hC₀ hM_pos, fun {F₁ F₂} hF₁ hF₂ f₀ g₀ f₂ g₂ ↦ ?_⟩
  refine (hlip hF₁ hF₂ (forceTrajectory f₀ f₂) (forceTrajectory g₀ g₂)).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC₀.le
  have hforce := norm_forceTrajectory_sub_le (hd := hd) (hΩ := hΩ) (hconn := hconn)
    (hΓ₁_meas := hΓ₁_meas) (hΓ₁_sub := hΓ₁_sub) (hΓ₁_pos := hΓ₁_pos) f₀ g₀ f₂ g₂
  have h1 : ‖F₁ - F₂‖ ≤ M * ‖F₁ - F₂‖ :=
    (one_mul ‖F₁ - F₂‖).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h2 : K_val * ‖f₀ - g₀‖ ≤ M * ‖f₀ - g₀‖ :=
    mul_le_mul_of_nonneg_right ((le_max_left K_val K_tr).trans (le_max_right 1 _)) (norm_nonneg _)
  have h3 : K_tr * ‖f₂ - g₂‖ ≤ M * ‖f₂ - g₂‖ :=
    mul_le_mul_of_nonneg_right ((le_max_right K_val K_tr).trans (le_max_right 1 _)) (norm_nonneg _)
  dsimp only [K_val, K_tr] at h2 h3; linarith
end UniformLipschitzConstants
section VanishingRelaxationLimit
variable (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
  {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
  (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
  (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
include hT h𝒜 hF f
/-- **Quantitative $O(\|\mathcal{B}\|)$ Viscoelastic-to-Elastic Error Bound**: the uniform distance
between the viscoelastic displacement solution for relaxation tensor $\mathcal{B}$ and the purely
elastic solution ($\mathcal{B} = 0$) is bounded linearly in $\|\mathcal{B}\|$. -/
theorem norm_displacementSolution_sub_zero_relaxation_le
    (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω)) :
    ‖displacementSolution hT h𝒜 ℬ hF f - displacementSolution hT h𝒜 0 hF f‖ ≤
      m_𝒜⁻¹ * Real.exp (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T / m_𝒜) *
        (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * T *
          ‖displacementSolution hT h𝒜 0 hF f‖) * ‖ℬ‖ := by
  have h := norm_sub_le_of_isDisplacementSolution hT h𝒜
    (isDisplacementSolution_displacementSolution hT h𝒜 ℬ hF f)
    (isDisplacementSolution_displacementSolution hT h𝒜 0 hF f)
  simp only [sub_self, norm_zero, mul_zero, zero_add, sub_zero] at h
  exact h.trans_eq (by ring)
/-- **Purely Elastic Limit of Displacement (`displacementSolution`)**: as $\mathcal{B} \to 0$ in
$C([0, T]; \mathbf{Q}_\infty)$, the viscoelastic displacement trajectory converges uniformly to the
purely elastic displacement trajectory ($\mathcal{B} = 0$). -/
theorem tendsto_displacementSolution_zero_relaxation :
    Tendsto (fun ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω) ↦
        displacementSolution hT h𝒜 ℬ hF f)
      (𝓝 0) (𝓝 (displacementSolution hT h𝒜 0 hF f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω) → ℝ := fun ℬ ↦
    m_𝒜⁻¹ * Real.exp (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T / m_𝒜) *
      (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * T *
        ‖displacementSolution hT h𝒜 0 hF f‖) * ‖ℬ‖
  have hg_cont : Continuous g := by fun_prop
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_lim : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [hg_zero] using (hg_cont.continuousAt (x := 0)).tendsto
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun ℬ ↦ norm_displacementSolution_sub_zero_relaxation_le hT h𝒜 hF f ℬ) hg_lim
/-- **Purely Elastic Limit of Strain (`strainSolution`)**: as $\mathcal{B} \to 0$ in
$C([0, T]; \mathbf{Q}_\infty)$, `strainSolution` converges uniformly in $C([0, T]; Q)$ to the
purely elastic strain trajectory ($\mathcal{B} = 0$). -/
theorem tendsto_strainSolution_zero_relaxation :
    Tendsto (fun ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω) ↦
        strainSolution hT h𝒜 ℬ hF f)
      (𝓝 0) (𝓝 (strainSolution hT h𝒜 0 hF f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : (fun ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω) ↦
      ‖strainSolution hT h𝒜 ℬ hF f - strainSolution hT h𝒜 0 hF f‖) =
      fun ℬ ↦ ‖displacementSolution hT h𝒜 ℬ hF f - displacementSolution hT h𝒜 0 hF f‖ := by
    ext ℬ
    rw [strainSolution_eq_strainTrajectory, strainSolution_eq_strainTrajectory,
      ← strainTrajectory_sub, norm_strainTrajectory]
  rw [hnorm_eq]
  exact tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_displacementSolution_zero_relaxation hT h𝒜 hF f)
/-- **Purely Elastic Limit of Stress (`stressSolution`)**: as $\mathcal{B} \to 0$ in
$C([0, T]; \mathbf{Q}_\infty)$, `stressSolution` converges uniformly in $C([0, T]; Q)$ to the
purely elastic stress trajectory ($\mathcal{B} = 0$). -/
theorem tendsto_stressSolution_zero_relaxation :
    Tendsto (fun ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω) ↦
        stressSolution hT h𝒜 ℬ hF f)
      (𝓝 0) (𝓝 (stressSolution hT h𝒜 0 hF f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let ω₀ := strainSolution hT h𝒜 0 hF f
  let bound : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω) → ℝ := fun ℬ ↦
    (‖stressElasticityOp 𝒜‖ + ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T) *
      ‖strainSolution hT h𝒜 ℬ hF f - ω₀‖ +
      ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * T * ‖ℬ‖ * ‖ω₀‖
  have hω_lim : Tendsto (fun ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω) ↦
      ‖strainSolution hT h𝒜 ℬ hF f - ω₀‖) (𝓝 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_strainSolution_zero_relaxation hT h𝒜 hF f)
  have hbound_lim : Tendsto bound (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω) ↦
        ‖stressElasticityOp 𝒜‖ + ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖ * T)
        (𝓝 0) (𝓝 (‖stressElasticityOp 𝒜‖ +
          ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖(0 : C(Icc (0 : ℝ) T,
            FourthOrderTensorSpace d Ω))‖ * T)) :=
      (by fun_prop : Continuous _).continuousAt.tendsto
    let g₂ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω) → ℝ := fun ℬ ↦
      ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * T * ‖ℬ‖ * ‖ω₀‖
    have h2 : Tendsto g₂ (𝓝 0) (𝓝 0) := by
      simpa [g₂] using ((by fun_prop : Continuous g₂).continuousAt (x := 0)).tendsto
    simpa [bound, g₂] using (h1.mul hω_lim).add h2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ℬ ↦ ?_) hbound_lim
  rw [stressSolution_eq_stressConstitutiveMap, stressSolution_eq_stressConstitutiveMap]
  have hsplit : stressConstitutiveMap hT 𝒜 ℬ (strainSolution hT h𝒜 ℬ hF f) -
      stressConstitutiveMap hT 𝒜 0 ω₀ =
      (stressConstitutiveMap hT 𝒜 ℬ (strainSolution hT h𝒜 ℬ hF f) -
        stressConstitutiveMap hT 𝒜 ℬ ω₀) +
      (stressConstitutiveMap hT 𝒜 ℬ ω₀ - stressConstitutiveMap hT 𝒜 0 ω₀) := by abel
  have hker_eq : stressConstitutiveMap hT 𝒜 ℬ ω₀ - stressConstitutiveMap hT 𝒜 0 ω₀ =
      stressRelaxationOp hT ℬ ω₀ - stressRelaxationOp hT 0 ω₀ :=
    ContinuousMap.ext fun t ↦ by
      change stressConstitutiveMap hT 𝒜 ℬ ω₀ t - stressConstitutiveMap hT 𝒜 0 ω₀ t =
        stressRelaxationOp hT ℬ ω₀ t - stressRelaxationOp hT 0 ω₀ t
      rw [stressConstitutiveMap_apply, stressConstitutiveMap_apply]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (norm_stressConstitutiveMap_sub_le hT 𝒜 ℬ _ _) ?_)
  rw [hker_eq]
  simpa only [sub_zero] using norm_stressRelaxationOp_sub_left_le hT ℬ 0 ω₀
end VanishingRelaxationLimit
end GronwallStabilityAndElasticLimit

/-! ### Section 5: Direct Stress-Space Solvability Proofs and Concrete Unit-Ball Witness -/

section DirectStressAndStrainSolvability
variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
  {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
/-- **Shifted Auxiliary Stress Variational Inequality on $\Sigma_0$**:
$\overline{\boldsymbol{\sigma}} \in C([0, T]; Q)$ satisfies $\overline{\boldsymbol{\sigma}}(t) \in
\Sigma_0$ and $(\widetilde{A}^{-1}\overline{\boldsymbol{\sigma}}(t) + \widetilde{\mathcal{R}}
(\overline{\boldsymbol{\sigma}} + \boldsymbol{\varepsilon}(\mathbf{f}))(t) +
\widetilde{A}^{-1}\boldsymbol{\varepsilon}(\mathbf{f}(t)), \boldsymbol{\tau}_0 -
\overline{\boldsymbol{\sigma}}(t))_Q \ge 0$ for all $t \in [0, T]$ and $\boldsymbol{\tau}_0 \in
\Sigma_0$. -/
def IsShiftedStressSolution (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
    (σ_bar : C(Icc (0 : ℝ) T, StressSpace Ω)) : Prop :=
  ∀ t : Icc (0 : ℝ) T,
    σ_bar t ∈ admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F ∧
      ∀ τ₀ ∈ admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F,
        ⟪-stressComplianceEquiv h𝒜 (strainOp (f t)), τ₀ - σ_bar t⟫_ℝ ≤
          ⟪stressComplianceEquiv h𝒜 (σ_bar t), τ₀ - σ_bar t⟫_ℝ +
            ⟪stressRelaxationResolvent hT h𝒜 ℬ (σ_bar + strainTrajectory f) t, τ₀ - σ_bar t⟫_ℝ
section ShiftedStressAPI
variable (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
  (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (σ_bar : C(Icc (0 : ℝ) T, StressSpace Ω))
theorem isShiftedStressSolution_def : IsShiftedStressSolution hT h𝒜 ℬ F f σ_bar =
    (∀ t : Icc (0 : ℝ) T,
      σ_bar t ∈ admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F ∧
        ∀ τ₀ ∈ admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F,
          ⟪-stressComplianceEquiv h𝒜 (strainOp (f t)), τ₀ - σ_bar t⟫_ℝ ≤
            ⟪stressComplianceEquiv h𝒜 (σ_bar t), τ₀ - σ_bar t⟫_ℝ +
              ⟪stressRelaxationResolvent hT h𝒜 ℬ (σ_bar + strainTrajectory f) t,
                τ₀ - σ_bar t⟫_ℝ) := by rfl
@[simp, grind =] theorem isShiftedStressSolution_iff :
    IsShiftedStressSolution hT h𝒜 ℬ F f σ_bar ↔
      ∀ t : Icc (0 : ℝ) T,
        σ_bar t ∈ admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F ∧
          ∀ τ₀ ∈ admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F,
            ⟪-stressComplianceEquiv h𝒜 (strainOp (f t)), τ₀ - σ_bar t⟫_ℝ ≤
              ⟪stressComplianceEquiv h𝒜 (σ_bar t), τ₀ - σ_bar t⟫_ℝ +
                ⟪stressRelaxationResolvent hT h𝒜 ℬ (σ_bar + strainTrajectory f) t,
                  τ₀ - σ_bar t⟫_ℝ := by rfl
/-- **Change-of-Unknown Equivalence ($\boldsymbol{\sigma} = \overline{\boldsymbol{\sigma}} +
\boldsymbol{\varepsilon}(\mathbf{f})$)**: $\overline{\boldsymbol{\sigma}} +
\boldsymbol{\varepsilon}(\mathbf{f})$ solves Problem $\mathcal{P}_2^V$ on $\Sigma(t)$ if and only if
$\overline{\boldsymbol{\sigma}}$ solves `IsShiftedStressSolution` on $\Sigma_0$. -/
theorem isStressSolution_add_strainTrajectory_iff_isShiftedStressSolution :
    IsStressSolution hT h𝒜 ℬ F f (σ_bar + strainTrajectory f) ↔
      IsShiftedStressSolution hT h𝒜 ℬ F f σ_bar := by
  rw [isStressSolution_iff, isShiftedStressSolution_iff]
  refine forall_congr' fun t ↦ ?_
  have hmem : (σ_bar + strainTrajectory f) t ∈ admissibleStressSet F f t ↔
      σ_bar t ∈ admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F := by
    rw [ContinuousMap.add_apply, strainTrajectory_apply, admissibleStressSet_eq_image_add]
    exact ⟨fun ⟨τ₀, hτ₀, hEq⟩ ↦ (add_right_cancel hEq) ▸ hτ₀, fun h ↦ ⟨σ_bar t, h, rfl⟩⟩
  refine and_congr hmem ⟨fun hvi τ₀ hτ₀ ↦ ?_, fun hvi τ hτ ↦ ?_⟩
  · have hτ : τ₀ + strainOp (f t) ∈ admissibleStressSet F f t := by
      rw [admissibleStressSet_eq_image_add]; exact ⟨τ₀, hτ₀, rfl⟩
    have h1 := hvi (τ₀ + strainOp (f t)) hτ
    rw [ContinuousMap.add_apply, strainTrajectory_apply, add_sub_add_right_eq_sub, map_add,
      inner_add_left] at h1
    rw [inner_neg_left]; linarith
  · rw [admissibleStressSet_eq_image_add] at hτ
    rcases hτ with ⟨τ₀, hτ₀, rfl⟩
    dsimp only
    rw [ContinuousMap.add_apply, strainTrajectory_apply, add_sub_add_right_eq_sub, map_add,
      inner_add_left]
    have h1 := hvi τ₀ hτ₀; rw [inner_neg_left] at h1; linarith
end ShiftedStressAPI
section DirectSolvabilityTheorems
variable (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
  (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
  (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
include hT h𝒜 ℬ hF f
/-- **Direct Unique Solvability of `IsShiftedStressSolution` on $\Sigma_0$**: proved directly on
$X = Q$ with $K = \Sigma_0$ and $j = 0$ via
`PaperLib.ContinuousMap.existsUnique_historyDependentVISol`. -/
theorem existsUnique_isShiftedStressSolution :
    ∃! σ_bar : C(Icc (0 : ℝ) T, StressSpace Ω), IsShiftedStressSolution hT h𝒜 ℬ F f σ_bar := by
  have hm : 0 < m_𝒜 := ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1
  have hM : 0 < max ‖stressElasticityOp 𝒜‖ m_𝒜 := lt_of_lt_of_le hm (le_max_right _ _)
  let S_shift : C(Icc (0 : ℝ) T, StressSpace Ω) → C(Icc (0 : ℝ) T, StressSpace Ω) :=
    fun σ_bar ↦ stressRelaxationResolvent hT h𝒜 ℬ (σ_bar + strainTrajectory f)
  have hS_shift : PaperLib.ContinuousMap.IsHistoryDependent hT S_shift := by
    obtain ⟨L, hL, hSL⟩ := (PaperLib.ContinuousMap.isHistoryDependent_iff hT _).mp
      (isHistoryDependent_stressRelaxationResolvent hT h𝒜 ℬ)
    refine (PaperLib.ContinuousMap.isHistoryDependent_iff hT S_shift).mpr
      ⟨L, hL, (PaperLib.ContinuousMap.isHistoryDependentWith_iff hT L S_shift).mpr fun σ₁ σ₂ t ↦ ?_⟩
    have hbound := (PaperLib.ContinuousMap.isHistoryDependentWith_iff hT L _).mp hSL
      (σ₁ + strainTrajectory f) (σ₂ + strainTrajectory f) t
    refine hbound.trans_eq (congrArg (L * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_))
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, add_sub_add_right_eq_sub]
  let g_f : C(Icc (0 : ℝ) T, StressSpace Ω) :=
    -((ContinuousMap.mk (stressComplianceEquiv h𝒜) (stressComplianceEquiv h𝒜).continuous).comp
      (strainTrajectory f))
  obtain ⟨σ₀, hσ₀, huniq⟩ := PaperLib.ContinuousMap.existsUnique_historyDependentVISol hT
    (nonempty_admissibleStressSetZero (hd := hd) (hΩ := hΩ) (hconn := hconn)
      (hΓ₁_meas := hΓ₁_meas) (hΓ₁_sub := hΓ₁_sub) (hΓ₁_pos := hΓ₁_pos) hF)
    (isClosed_admissibleStressSetZero F) (convex_admissibleStressSetZero F)
    (by positivity : 0 < m_𝒜 / max ‖stressElasticityOp 𝒜‖ m_𝒜 ^ 2)
    (le_inner_stressComplianceEquiv_sub h𝒜) (lipschitzWith_stressComplianceEquiv h𝒜)
    hS_shift (convexOn_const 0 convex_univ) lowerSemicontinuous_const g_f
  have hiff (σ_bar : C(Icc (0 : ℝ) T, StressSpace Ω)) :
      (∀ t : Icc (0 : ℝ) T,
        σ_bar t ∈ admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F ∧
          ∀ τ₀ ∈ admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F,
            ⟪g_f t, τ₀ - σ_bar t⟫_ℝ ≤
              ⟪stressComplianceEquiv h𝒜 (σ_bar t), τ₀ - σ_bar t⟫_ℝ +
                ⟪S_shift σ_bar t, τ₀ - σ_bar t⟫_ℝ + (0 : ℝ) - 0) ↔
        IsShiftedStressSolution hT h𝒜 ℬ F f σ_bar := by
    rw [isShiftedStressSolution_iff]
    refine forall_congr' fun t ↦ and_congr_right' <| forall₂_congr fun _ _ ↦ ?_
    have hg_t : g_f t = -stressComplianceEquiv h𝒜 (strainOp (f t)) := by
      dsimp only [g_f]
      rw [ContinuousMap.neg_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        strainTrajectory_apply]
    simp only [hg_t, add_zero, sub_zero]; rfl
  exact ⟨σ₀, (hiff σ₀).mp hσ₀, fun σ' hσ' ↦ huniq σ' ((hiff σ').mpr hσ')⟩
/-- **Direct Independent Unique Solvability of Problem $\mathcal{P}_2^V$**: proved directly on
$X = Q$ via the auxiliary stress shift $\boldsymbol{\sigma} = \overline{\boldsymbol{\sigma}} +
\boldsymbol{\varepsilon}(\mathbf{f})$ without invoking Problem $\mathcal{P}_1^V$ or Problem
$\mathcal{P}_3^V$. -/
theorem existsUnique_isStressSolution_direct :
    ∃! σ : C(Icc (0 : ℝ) T, StressSpace Ω), IsStressSolution hT h𝒜 ℬ F f σ := by
  obtain ⟨σ_bar, hσ_bar, huniq⟩ := existsUnique_isShiftedStressSolution hT h𝒜 ℬ hF f
  refine ⟨σ_bar + strainTrajectory f,
    (isStressSolution_add_strainTrajectory_iff_isShiftedStressSolution hT h𝒜 ℬ F f σ_bar).mpr
      hσ_bar, fun σ' hσ' ↦ ?_⟩
  have hsub : IsShiftedStressSolution hT h𝒜 ℬ F f (σ' - strainTrajectory f) :=
    (isStressSolution_add_strainTrajectory_iff_isShiftedStressSolution hT h𝒜 ℬ F f _).mp
      (by rwa [sub_add_cancel])
  rw [← huniq (σ' - strainTrajectory f) hsub, sub_add_cancel]
/-- **Direct Independent Unique Solvability of Problem $\mathcal{P}_3^V$**: proved directly on
$X = Q$ via `PaperLib.ContinuousMap.existsUnique_historyDependent_normalConeInclusion` applied to
$\widetilde{A}$, $\widetilde{\mathcal{S}}$, $\Sigma_0$, and $\boldsymbol{\varepsilon}(\mathbf{f})$,
without invoking Problem $\mathcal{P}_1^V$ or Problem $\mathcal{P}_2^V$. -/
theorem existsUnique_isStrainSolution_direct :
    ∃! ω : C(Icc (0 : ℝ) T, StressSpace Ω), IsStrainSolution hT 𝒜 ℬ F f ω := by
  obtain ⟨ω₀, hω₀, huniq⟩ :=
    PaperLib.ContinuousMap.existsUnique_historyDependent_normalConeInclusion hT
    ⟨m_𝒜, ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1,
      mul_norm_sub_sq_le_inner_stressElasticityOp h𝒜⟩
    ⟨‖stressElasticityOp 𝒜‖₊, lipschitzWith_stressElasticityOp 𝒜⟩
    (isHistoryDependent_stressRelaxationOp hT ℬ)
    (C_set := admissibleStressSet F f)
    ⟨admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F, strainTrajectory f,
      nonempty_admissibleStressSetZero hF, isClosed_admissibleStressSetZero F,
      convex_admissibleStressSetZero F, fun t ↦ by
        rw [strainTrajectory_apply]; exact admissibleStressSet_eq_image_add F f t⟩
  exact ⟨ω₀, (isStrainSolution_iff hT ℬ F f ω₀ 𝒜).mpr hω₀,
    fun ω' hω' ↦ huniq ω' ((isStrainSolution_iff hT ℬ F f ω' 𝒜).mp hω')⟩
end DirectSolvabilityTheorems
end DirectStressAndStrainSolvability
section UnitBallWitness
/-- Open unit ball $\Omega = B(\mathbf{0}, 1) \subset \mathbb{R}^d$ as an `Opens` domain. -/
def unitBallDomain (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩
theorem unitBallDomain_def (d : ℕ) :
    (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by rfl
/-- For $d \ge 2$, `unitBallDomain d` is a bounded Lipschitz domain in $\mathbb{R}^d$. -/
theorem isBoundedLipschitzDomain_unitBallDomain {d : ℕ} (hd2 : 2 ≤ d) :
    MeasureTheory.IsBoundedLipschitzDomain
      (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d))) :=
  (TauCeti.PDE.isBoundedCkHolderDomain_ball hd2 le_rfl le_rfl zero_le_one one_pos
    0).isBoundedLipschitzDomain
/-- `unitBallDomain d` is connected in $\mathbb{R}^d$. -/
theorem isConnected_unitBallDomain (d : ℕ) :
    IsConnected (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨⟨0, Metric.mem_ball_self one_pos⟩,
    (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1).isPreconnected⟩
/-- Lower closed hemisphere $\Gamma_1 = \{x \in \partial B(\mathbf{0}, 1) : x_0 \le 0\} \subset
\partial\Omega$ used as a concrete clamping boundary in dimension $d > 0$. -/
def unitBallClampedHemisphere {d : ℕ} (hd : 0 < d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ frontier (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d))) | x ⟨0, hd⟩ ≤ 0}
theorem measurableSet_unitBallClampedHemisphere {d : ℕ} (hd : 0 < d) :
    MeasurableSet (unitBallClampedHemisphere hd) := by
  change MeasurableSet (frontier (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d))) ∩
    (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) ⁻¹' Iic 0)
  exact isClosed_frontier.measurableSet.inter
    (measurableSet_Iic.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨0, hd⟩).measurable)
theorem unitBallClampedHemisphere_subset_frontier {d : ℕ} (hd : 0 < d) :
    unitBallClampedHemisphere hd ⊆
      frontier (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d))) := fun _ hx ↦ hx.1
/-- For $d \ge 2$, the lower hemisphere `unitBallClampedHemisphere` has strictly positive
$(d - 1)$-dimensional Euclidean surface measure on $\partial B(\mathbf{0}, 1)$. -/
theorem surfaceMeasure_unitBallClampedHemisphere_pos {d : ℕ} (hd2 : 2 ≤ d) :
    0 < TauCeti.PDE.euclideanSurfaceMeasure
      (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d)))
      (unitBallClampedHemisphere (Nat.lt_of_lt_of_le zero_lt_two hd2)) := by
  let hd : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd2
  let Γ₁ := unitBallClampedHemisphere hd
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ (measurableSet_unitBallClampedHemisphere hd),
    inter_eq_self_of_subset_left (unitBallClampedHemisphere_subset_frontier hd), pos_iff_ne_zero]
  intro hzero
  have hneg_eq : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ((- ·) '' Γ₁) =
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) Γ₁ :=
    isometry_neg.euclideanHausdorffMeasure_image Γ₁
  have hcov : frontier (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Γ₁ ∪ ((- ·) '' Γ₁) := fun x hx ↦ by
    rcases le_total (x ⟨0, hd⟩) 0 with hx0 | hx0
    · exact Or.inl ⟨hx, hx0⟩
    · refine Or.inr ⟨-x, ⟨?_, by simp [hx0]⟩, neg_neg x⟩
      rw [unitBallDomain_def, frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hx ⊢
      rwa [norm_neg]
  have hfr_zero : TauCeti.PDE.euclideanSurfaceMeasure
      (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d)))
      (frontier (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
    exact le_antisymm
      ((measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [hneg_eq, hzero, add_zero])))
      zero_le
  exact (TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    (isBoundedLipschitzDomain_unitBallDomain hd2) ⟨0, Metric.mem_ball_self one_pos⟩).ne' hfr_zero
/-- **Concrete Non-Vacuity Witness on the $d$-Dimensional Unit Ball ($d \ge 2$)**: on
`unitBallDomain d` ($d \ge 2$) with lower-hemisphere clamping boundary `unitBallClampedHemisphere`
and isotropic unit elasticity `scalarFourthOrderTensor 1`, for every $T \ge 0$, relaxation tensor
$\mathcal{B}$, contact boundary $\Gamma_3$, a.e. nonnegative yield limit $F$, and applied force
trajectory $\mathbf{f}$, Problem $\mathcal{P}$ admits a unique weak solution triple, all six pairs
of variational problems $\mathcal{P}_1^V, \mathcal{P}_2^V, \mathcal{P}_3^V$ are topologically dual,
and `weakContactSolution` satisfies a uniform positive Lipschitz data-dependence estimate. -/
theorem existsUnique_weakContactSolution_unitBall {d : ℕ} (hd2 : 2 ≤ d) {T : ℝ} (hT : 0 ≤ T)
    (Γ₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d (unitBallDomain d))) :
    let hd : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd2
    let hΩ := isBoundedLipschitzDomain_unitBallDomain hd2
    let hconn := isConnected_unitBallDomain d
    let hΓ₁_meas := measurableSet_unitBallClampedHemisphere hd
    let hΓ₁_sub := unitBallClampedHemisphere_subset_frontier hd
    let hΓ₁_pos := surfaceMeasure_unitBallClampedHemisphere_pos hd2
    let V_ball := ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
    let h𝒜 := isUniformlyEllipticTensor_scalarFourthOrderTensor (d := d) (Ω := unitBallDomain d)
      one_pos
    (∀ {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
          (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
        (_hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
          (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
        (f : C(Icc (0 : ℝ) T, V_ball)),
        let P₁ := displacementSolutionSet hT (scalarFourthOrderTensor 1) ℬ F f
        let P₂ := stressSolutionSet hT h𝒜 ℬ F f
        let P₃ := strainSolutionSet hT (scalarFourthOrderTensor 1) ℬ F f
        (∃! sol : C(Icc (0 : ℝ) T, V_ball) × C(Icc (0 : ℝ) T, StressSpace (unitBallDomain d)) ×
            C(Icc (0 : ℝ) T, StressSpace (unitBallDomain d)),
          IsWeakContactSolution hT h𝒜 ℬ F f sol) ∧
        (AreDualProblems P₁ P₂ ∧ AreDualProblems P₂ P₁ ∧
          AreDualProblems P₁ P₃ ∧ AreDualProblems P₃ P₁ ∧
          AreDualProblems P₂ P₃ ∧ AreDualProblems P₃ P₂)) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ {F₁ F₂ : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
            (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
          (hF₁ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
            (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₁)
          (hF₂ : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
            (unitBallDomain d : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F₂)
          (f₁ f₂ : C(Icc (0 : ℝ) T, V_ball)),
          ‖weakContactSolution hT h𝒜 ℬ hF₁ f₁ - weakContactSolution hT h𝒜 ℬ hF₂ f₂‖ ≤
            C * (‖F₁ - F₂‖ + ‖f₁ - f₂‖) :=
  ⟨fun {_} hF f ↦ ⟨existsUnique_isWeakContactSolution hT _ ℬ hF f,
      pairwise_areDualProblems hT _ ℬ hF f⟩,
    exists_pos_lipschitz_weakContactSolution
      (Nat.lt_of_lt_of_le zero_lt_two hd2) (isBoundedLipschitzDomain_unitBallDomain hd2)
      (isConnected_unitBallDomain d)
      (measurableSet_unitBallClampedHemisphere (Nat.lt_of_lt_of_le zero_lt_two hd2))
      (unitBallClampedHemisphere_subset_frontier (Nat.lt_of_lt_of_le zero_lt_two hd2))
      (surfaceMeasure_unitBallClampedHemisphere_pos hd2) Γ₃ hT _ ℬ⟩
end UnitBallWitness

end Papers.arxiv_2309_04356
end
