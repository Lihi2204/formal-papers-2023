module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zlatko Drmač, Igor Mezić, "A Data Driven
   Koopman–Schur Decomposition for Computational Analysis of Nonlinear Dynamics",
   arXiv:2312.15837, https://arxiv.org/abs/2312.15837, DOI: https://doi.org/10.1137/24m1672584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.SpectralOperator.RogersTriangular
public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import Papers.arxiv_2312_15837.ExtendedDMD
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Koopman Operator, Modulated Fock Space, and Infinite-Dimensional Schur Form

This module formalizes Section 2 ("Koopman operator and its Schur form") of Zlatko Drmač and
Igor Mezić, *A Data Driven Koopman–Schur Decomposition for Computational Analysis of Nonlinear
Dynamics* (`arXiv:2312.15837`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15837.koopmanLinearMap`, `Papers.arxiv_2312_15837.koopmanAlgHom`,
  `Papers.arxiv_2312_15837.IsKoopmanSubmoduleInvariant`,
  `Papers.arxiv_2312_15837.koopmanSubmoduleRestrict`:
  linear and multiplicative Koopman composition operators on observable spaces and restrictions to
  invariant observable submodules $\mathbb{U}(\mathcal{F}) \subseteq \mathcal{F}$.
- `Papers.arxiv_2312_15837.isQuasinilpotent_iff_tendsto_norm_pow_rpow`,
  `Papers.arxiv_2312_15837.isSpectralOperator_iff_exists_resolution_integral_add_quasinilpotent`,
  `Papers.arxiv_2312_15837.rogers_schur_decomposition`,
  `Papers.arxiv_2312_15837.rogers_schur_decomposition_explicit`,
  `Papers.arxiv_2312_15837.normal_schur_decomposition_zero_quasinilpotent`:
  Dunford spectral operators with Gelfand root-test quasinilpotence, Rogers's Schur
  triangularization along a countable separating projection nest, and the normal/unitary $Q_1 = 0$
  case.
- `Papers.arxiv_2312_15837.koopmanL2Equiv`, `Papers.arxiv_2312_15837.koopmanL2CLM`,
  `Papers.arxiv_2312_15837.koopmanL2CLM_mem_unitary`,
  `Papers.arxiv_2312_15837.flowKoopmanL2CLM`, `Papers.arxiv_2312_15837.flowKoopmanL2Unitary`,
  `Papers.arxiv_2312_15837.IsMuOrthogonalToL2`,
  `Papers.arxiv_2312_15837.muOrthogonalContinuousSubmodule`,
  `Papers.arxiv_2312_15837.koopman_mem_muOrthogonalContinuous`,
  `Papers.arxiv_2312_15837.muOrthogonalAdjoinOneSubmodule`,
  `Papers.arxiv_2312_15837.leavesProjectionInvariant_right_of_hilbertTensor_mapL`:
  unitary $L^2(\mu)$ attractor Koopman groups, $\mathbb{Z}\Delta t$ time discretization,
  $\mu$-orthogonal continuous off-attractor observables, and Koopman invariance of
  $\tilde{\mathcal{H}}_{\mathcal{B}}$ and $\mathcal{H}_{\mathcal{B}}$.
- `Papers.arxiv_2312_15837.OffAttractorFockSpace`, `Papers.arxiv_2312_15837.fockVacuum`,
  `Papers.arxiv_2312_15837.reducedOffAttractorFockSubspace`,
  `Papers.arxiv_2312_15837.ModulatedFockSpace`,
  `Papers.arxiv_2312_15837.koopman_schur_hilbertTensor`,
  `Papers.arxiv_2312_15837.koopman_schur_modulatedFockSpace`,
  `Papers.arxiv_2312_15837.flow_koopman_schur_modulatedFockSpace`,
  `Papers.arxiv_2312_15837.modulatedFockSpace_nonnormal_schur_witness`:
  the Modulated Fock Space $\mathcal{H} = L^2(\mu) \mathbin{\widehat{\otimes}}
  \mathcal{H}_{\mathcal{B}}$, Koopman–Schur decomposition $U = N + Q_1$, and an
  infinite-dimensional non-normal witness on $\mathbb{T}^1 \times [-1, 1]$.

## Source correspondence

- Section 2, observable spaces (`\label{S=Koopman=Schur-operator}`, `KSD.tex:188–194` in
  `arXiv:2312.15837`): `koopmanLinearMap`, `koopmanAlgHom`, `IsKoopmanSubmoduleInvariant`,
  `koopmanSubmoduleRestrict`.
- Section 2, Definition 2.1 & Theorem 2.2 (`\label{ther:Rodg}`, `KSD.tex:196–223` in
  `arXiv:2312.15837`): `isQuasinilpotent_iff_tendsto_norm_pow_rpow`,
  `isSpectralOperator_iff_exists_resolution_integral_add_quasinilpotent`,
  `rogers_schur_decomposition`, `rogers_schur_decomposition_explicit`,
  `normal_schur_decomposition_zero_quasinilpotent`,
  `unitary_schur_decomposition_zero_quasinilpotent`.
- Section 2, continuous-time flows, Equation (2.3) & Lemma 2.3 (`\label{eq:ort}`,
  `KSD.tex:225–238` in `arXiv:2312.15837`): `koopmanL2Equiv`, `koopmanL2CLM`,
  `koopmanL2CLM_mem_unitary`, `isStarNormal_koopmanL2CLM`, `isScalarTypeSpectral_koopmanL2CLM`,
  `flowKoopmanL2CLM`, `flowKoopmanL2CLM_add`, `flowKoopmanL2CLM_add_zsmul`,
  `flowKoopmanL2Unitary`, `coe_flowKoopmanL2Unitary_zpow`, `IsMuOrthogonalToL2`,
  `integrable_mul_lp_of_continuousMap`, `isMuOrthogonalToL2_iff_ae_eq_zero`,
  `muOrthogonalContinuousSubmodule`, `koopman_mem_muOrthogonalContinuous`,
  `muOrthogonalAdjoinOneSubmodule`, `koopman_mem_muOrthogonalAdjoinOne`,
  `one_notMem_muOrthogonalContinuousSubmodule`, `disjoint_muOrthogonalContinuousSubmodule_span_one`,
  `leavesProjectionInvariant_right_of_hilbertTensor_mapL`.
- Section 2, Modulated Fock Space & Theorem 2.4 (`KSD.tex:239–249` in `arXiv:2312.15837`):
  `OffAttractorFockSpace`, `fockVacuum`, `reducedOffAttractorFockSubspace`,
  `isCompl_reducedOffAttractorFockSubspace_span_vacuum`, `ModulatedFockSpace`,
  `isSpectralOperator_hilbertTensor_koopmanL2CLM`, `koopman_schur_hilbertTensor`,
  `koopman_schur_modulatedFockSpace`, `flow_koopman_schur_modulatedFockSpace`,
  `flow_koopman_schur_eq_normal_add_quasinilpotent`, `defectiveFockOp`,
  `isSpectralOperator_defectiveFockOp`, `not_isScalarTypeSpectral_defectiveFockOp`,
  `modulatedFockSpace_nonnormal_schur_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_15837

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace lp Matrix

/-! ### 1. Koopman operator on observable spaces -/

section ObservableSpaces

variable {M β A : Type*}

/-- Linear Koopman composition endomorphism $\mathbb{U}_T f = f \circ T$ on $M \to \beta$. -/
def koopmanLinearMap (R : Type*) [Semiring R] (T : M → M) [AddCommMonoid β] [Module R β] :
    (M → β) →ₗ[R] (M → β) where
  toFun := koopmanOp T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem koopmanLinearMap_def (R : Type*) [Semiring R] (T : M → M) [AddCommMonoid β] [Module R β] :
    ⇑(koopmanLinearMap R T (β := β)) = koopmanOp T := rfl

@[simp, grind =]
theorem koopmanLinearMap_apply (R : Type*) [Semiring R] (T : M → M) [AddCommMonoid β] [Module R β]
    (f : M → β) : koopmanLinearMap R T f = koopmanOp T f := rfl

@[simp]
theorem koopmanLinearMap_id (R : Type*) [Semiring R] [AddCommMonoid β] [Module R β] :
    koopmanLinearMap R (id : M → M) = LinearMap.id (R := R) (M := M → β) := by
  ext f x; rfl

/-- Contravariant composition law $\mathbb{U}_{S \circ T} = \mathbb{U}_T \circ \mathbb{U}_S$. -/
theorem koopmanLinearMap_comp (R : Type*) [Semiring R] (T S : M → M) [AddCommMonoid β]
    [Module R β] :
    koopmanLinearMap R (S ∘ T) (β := β) = (koopmanLinearMap R T).comp (koopmanLinearMap R S) := by
  ext f x; rfl

@[simp, grind =]
theorem koopmanOp_one [One A] (T : M → M) : koopmanOp T (1 : M → A) = 1 := rfl

@[simp, grind =]
theorem koopmanOp_mul [Mul A] (T : M → M) (f g : M → A) :
    koopmanOp T (f * g) = koopmanOp T f * koopmanOp T g := rfl

/-- Unital algebra endomorphism $\mathbb{U}_T : (M \to A) \to_{\mathrm{Alg}} (M \to A)$ induced by
composition with $T : M \to M$ (specializing at $R = A = \mathbb{C}$ to scalar observables). -/
def koopmanAlgHom (R : Type*) [CommSemiring R] (T : M → M) [Semiring A] [Algebra R A] :
    (M → A) →ₐ[R] (M → A) where
  toFun := koopmanOp T
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp, grind =]
theorem koopmanAlgHom_apply (R : Type*) [CommSemiring R] (T : M → M) [Semiring A] [Algebra R A]
    (f : M → A) : koopmanAlgHom R T f = koopmanOp T f := rfl

/-- Forward invariance $\mathbb{U}_T(\mathcal{F}) \subseteq \mathcal{F}$ of an observable submodule
$\mathcal{F} \le (M \to \beta)$. -/
def IsKoopmanSubmoduleInvariant {R : Type*} [Semiring R] [AddCommMonoid β] [Module R β]
    (T : M → M) (ℱ : Submodule R (M → β)) : Prop :=
  ∀ f ∈ ℱ, koopmanOp T f ∈ ℱ

theorem isKoopmanSubmoduleInvariant_def {R : Type*} [Semiring R] [AddCommMonoid β] [Module R β]
    (T : M → M) (ℱ : Submodule R (M → β)) :
    IsKoopmanSubmoduleInvariant T ℱ = (∀ f ∈ ℱ, koopmanOp T f ∈ ℱ) := rfl

@[simp, grind =]
theorem isKoopmanSubmoduleInvariant_iff {R : Type*} [Semiring R] [AddCommMonoid β] [Module R β]
    {T : M → M} {ℱ : Submodule R (M → β)} :
    IsKoopmanSubmoduleInvariant T ℱ ↔ ∀ f ∈ ℱ, koopmanOp T f ∈ ℱ := Iff.rfl

/-- `IsKoopmanSubmoduleInvariant` coincides with `Module.End.invtSubmodule` for
`koopmanLinearMap R T`. -/
theorem isKoopmanSubmoduleInvariant_iff_mem_invtSubmodule {R : Type*} [Semiring R]
    [AddCommMonoid β] [Module R β] (T : M → M) (ℱ : Submodule R (M → β)) :
    IsKoopmanSubmoduleInvariant T ℱ ↔ ℱ ∈ Module.End.invtSubmodule (koopmanLinearMap R T) := by
  rw [Module.End.mem_invtSubmodule, isKoopmanSubmoduleInvariant_iff]
  exact ⟨fun h f hf ↦ h f hf, fun h f hf ↦ h hf⟩

/-- Restriction $\mathbb{U}_T|_{\mathcal{F}} : \mathcal{F} \to \mathcal{F}$ to an invariant
observable submodule $\mathcal{F}$. -/
def koopmanSubmoduleRestrict {R : Type*} [Semiring R] [AddCommMonoid β] [Module R β]
    (T : M → M) (ℱ : Submodule R (M → β)) (hℱ : IsKoopmanSubmoduleInvariant T ℱ) : ℱ →ₗ[R] ℱ :=
  (koopmanLinearMap R T).restrict hℱ

@[simp, grind =]
theorem coe_koopmanSubmoduleRestrict_apply {R : Type*} [Semiring R] [AddCommMonoid β] [Module R β]
    (T : M → M) (ℱ : Submodule R (M → β)) (hℱ : IsKoopmanSubmoduleInvariant T ℱ) (f : ℱ) :
    ((koopmanSubmoduleRestrict T ℱ hℱ f : ℱ) : M → β) = koopmanOp T f := rfl

end ObservableSpaces

/-! ### 2. Dunford spectral operators and Rogers's Schur form -/

section RogersSchurForm

/-- Gelfand root-test characterization of quasinilpotent bounded linear operators:
$\lim_{n \to \infty} \|Q_0^n\|^{1/n} = 0$. -/
theorem isQuasinilpotent_iff_tendsto_norm_pow_rpow {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {Q₀ : H →L[ℂ] H} :
    IsQuasinilpotent Q₀ ↔ Tendsto (fun n : ℕ ↦ ‖Q₀ ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
  simp_rw [one_div]; exact _root_.isQuasinilpotent_iff_tendsto_norm_pow_rpow

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Full Dunford integral and Gelfand root-limit characterization of spectral operators
$U = \int_{\mathbb{C}} \lambda \, dP_\lambda + Q_0$ with commuting scalar and quasinilpotent
parts. -/
theorem isSpectralOperator_iff_exists_resolution_integral_add_quasinilpotent {U : H →L[ℂ] H} :
    U.IsSpectralOperator ↔
      ∃ (E : ContinuousLinearMap.ResolutionOfIdentity ℂ H) (R : ℝ) (Q₀ : H →L[ℂ] H),
        0 ≤ R ∧
        E.proj {z : ℂ | R < ‖z‖} (isOpen_lt continuous_const continuous_norm).measurableSet = 0 ∧
        Commute (E.integral (ContinuousLinearMap.boundedCoordBorel R)) Q₀ ∧
        Tendsto (fun n : ℕ ↦ ‖Q₀ ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
        U = E.integral (ContinuousLinearMap.boundedCoordBorel R) + Q₀ := by
  constructor
  · rintro ⟨S, Q₀, ⟨E, R, hR, hsupp, rfl⟩, hQ₀, hcomm, rfl⟩
    exact ⟨E, R, Q₀, hR, hsupp, hcomm, isQuasinilpotent_iff_tendsto_norm_pow_rpow.mp hQ₀, rfl⟩
  · rintro ⟨E, R, Q₀, hR, hsupp, hcomm, hQ₀, rfl⟩
    exact ⟨E.integral (ContinuousLinearMap.boundedCoordBorel R), Q₀, ⟨E, R, hR, hsupp, rfl⟩,
      isQuasinilpotent_iff_tendsto_norm_pow_rpow.mpr hQ₀, hcomm, rfl⟩

/-- **Rogers's Infinite-Dimensional Schur Triangularization**: every Dunford spectral operator $U$
on a complex Hilbert space admits a triangularization `U.IsRogersTriangularization N Q₁ 𝒩`. -/
theorem rogers_schur_decomposition {U : H →L[ℂ] H} (hU : U.IsSpectralOperator) :
    ∃ (N Q₁ : H →L[ℂ] H) (𝒩 : Set (H →L[ℂ] H)), U.IsRogersTriangularization N Q₁ 𝒩 :=
  ContinuousLinearMap.rogers_spectral_triangularization hU

/-- Unpacked form of Rogers's Schur decomposition: $U = N + Q_1$ with $N$ normal, $Q_1$
quasinilpotent, $\sigma(N) = \sigma(U)$, $Q_1 N$, $N Q_1$, and $N Q_1 - Q_1 N$ quasinilpotent, and
a countable separating projection nest $\mathcal{N}$ reducing $N$, leaving $Q_1$ and $U$ invariant,
with $N \in C^*(\mathcal{N})$. -/
theorem rogers_schur_decomposition_explicit {U : H →L[ℂ] H} (hU : U.IsSpectralOperator) :
    ∃ (N Q₁ : H →L[ℂ] H) (𝒩 : Set (H →L[ℂ] H)),
      U = N + Q₁ ∧ IsStarNormal N ∧ IsQuasinilpotent Q₁ ∧ spectrum ℂ N = spectrum ℂ U ∧
      IsQuasinilpotent (Q₁ * N) ∧ IsQuasinilpotent (N * Q₁) ∧
      IsQuasinilpotent (N * Q₁ - Q₁ * N) ∧ 𝒩.Countable ∧ ContinuousLinearMap.IsProjectionNest 𝒩 ∧
      (∀ P ∈ 𝒩, P.ReducesOperator N ∧ P.LeavesProjectionInvariant Q₁ ∧
        P.LeavesProjectionInvariant U) ∧
      N ∈ ContinuousLinearMap.cstarAlgebraGenerated 𝒩 ∧
      (∀ z w : ℂ, z ∈ spectrum ℂ U → w ∈ spectrum ℂ U → z ≠ w →
        ∃ P ∈ 𝒩, ∃ hP : P.IsOrthogonalProjection, ∃ hinv : P.LeavesProjectionInvariant U,
          Xor (z ∈ spectrum ℂ (ContinuousLinearMap.restrictToProjectionRange P U hP hinv))
            (w ∈ spectrum ℂ (ContinuousLinearMap.restrictToProjectionRange P U hP hinv))) := by
  obtain ⟨N, Q₁, 𝒩, rfl, hN, hQ₁, hspec, hQN, hNQ, hcomm, hcnt, hnest, hred, hcstar, hsep⟩ :=
    rogers_schur_decomposition hU
  exact ⟨N, Q₁, 𝒩, rfl, hN, hQ₁, hspec, hQN, hNQ, hcomm, hcnt, hnest, fun P hP ↦ ⟨(hred P hP).1,
    (hred P hP).2, ContinuousLinearMap.reduces_add_leavesProjectionInvariant (hnest.1 P hP)
      (hred P hP).1 (hred P hP).2⟩, hcstar, hsep⟩

/-- Every bounded normal operator $N$ is scalar-type spectral and already in Schur form $N = N + 0$
with zero quasinilpotent part. -/
theorem normal_schur_decomposition_zero_quasinilpotent (N : H →L[ℂ] H) [hN : IsStarNormal N] :
    N.IsScalarTypeSpectral ∧ N.IsSpectralOperator ∧
      N = N + 0 ∧ IsStarNormal N ∧ IsQuasinilpotent (0 : H →L[ℂ] H) :=
  let hS := ContinuousLinearMap.isScalarTypeSpectral_of_isStarNormal N
  ⟨hS, hS.isSpectralOperator, (add_zero N).symm, hN, isQuasinilpotent_zero⟩

/-- Every unitary operator $U$ is normal, scalar-type spectral, and satisfies $U = U + 0$ with zero
quasinilpotent part. -/
theorem unitary_schur_decomposition_zero_quasinilpotent {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) :
    IsStarNormal U ∧ U.IsScalarTypeSpectral ∧ U.IsSpectralOperator ∧
      U = U + 0 ∧ IsQuasinilpotent (0 : H →L[ℂ] H) :=
  let hS := ContinuousLinearMap.isScalarTypeSpectral_of_mem_unitary hU
  ⟨isStarNormal_of_mem_unitary hU, hS, hS.isSpectralOperator, (add_zero U).symm,
    isQuasinilpotent_zero⟩

end HilbertSpace

end RogersSchurForm

/-! ### 3. Continuous-time flows, unitary attractor action, and $\mu$-orthogonal observables -/

section UnitaryAttractorKoopman

variable {M : Type*} [MeasurableSpace M] {μ : Measure M}

/-- Linear isometric equivalence on $\mathcal{H}_{\mathcal{A}} = L^2(\mu; \mathbb{C})$ induced by
an almost-everywhere invertible $\mu$-preserving map $T : M \to M$. -/
noncomputable def koopmanL2Equiv {T T_inv : M → M} (hT : MeasurePreserving T μ μ)
    (hT_inv : MeasurePreserving T_inv μ μ) (h_inv : T ∘ T_inv =ᵐ[μ] id) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ hT hT_inv h_inv

theorem koopmanL2Equiv_def {T T_inv : M → M} (hT : MeasurePreserving T μ μ)
    (hT_inv : MeasurePreserving T_inv μ μ) (h_inv : T ∘ T_inv =ᵐ[μ] id) :
    koopmanL2Equiv hT hT_inv h_inv =
      MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ hT hT_inv h_inv := rfl

@[simp]
theorem koopmanL2Equiv_apply {T T_inv : M → M} (hT : MeasurePreserving T μ μ)
    (hT_inv : MeasurePreserving T_inv μ μ) (h_inv : T ∘ T_inv =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    koopmanL2Equiv hT hT_inv h_inv φ = MeasureTheory.Lp.compMeasurePreserving T hT φ := by
  simp [koopmanL2Equiv]

@[simp]
theorem koopmanL2Equiv_symm_apply {T T_inv : M → M} (hT : MeasurePreserving T μ μ)
    (hT_inv : MeasurePreserving T_inv μ μ) (h_inv : T ∘ T_inv =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    (koopmanL2Equiv hT hT_inv h_inv).symm φ =
      MeasureTheory.Lp.compMeasurePreserving T_inv hT_inv φ := by
  simp [koopmanL2Equiv]

/-- Bounded linear Koopman operator $U|_{\mathcal{H}_{\mathcal{A}}} : L^2(\mu) \to L^2(\mu)$ of an
almost-everywhere invertible $\mu$-preserving transformation $T$. -/
noncomputable def koopmanL2CLM {T T_inv : M → M} (hT : MeasurePreserving T μ μ)
    (hT_inv : MeasurePreserving T_inv μ μ) (h_inv : T ∘ T_inv =ᵐ[μ] id) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (koopmanL2Equiv hT hT_inv h_inv : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)

theorem koopmanL2CLM_def {T T_inv : M → M} (hT : MeasurePreserving T μ μ)
    (hT_inv : MeasurePreserving T_inv μ μ) (h_inv : T ∘ T_inv =ᵐ[μ] id) :
    koopmanL2CLM hT hT_inv h_inv =
      (koopmanL2Equiv hT hT_inv h_inv : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := rfl

@[simp]
theorem koopmanL2CLM_apply {T T_inv : M → M} (hT : MeasurePreserving T μ μ)
    (hT_inv : MeasurePreserving T_inv μ μ) (h_inv : T ∘ T_inv =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    koopmanL2CLM hT hT_inv h_inv φ = MeasureTheory.Lp.compMeasurePreserving T hT φ := by
  simp [koopmanL2CLM]

/-- Almost everywhere, `koopmanL2CLM` acts on representatives by `koopmanOp T`. -/
theorem coeFn_koopmanL2CLM {T T_inv : M → M} (hT : MeasurePreserving T μ μ)
    (hT_inv : MeasurePreserving T_inv μ μ) (h_inv : T ∘ T_inv =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    ⇑(koopmanL2CLM hT hT_inv h_inv φ) =ᵐ[μ] koopmanOp T φ := by
  rw [koopmanL2CLM_apply, koopmanOp_def]; exact MeasureTheory.Lp.coeFn_compMeasurePreserving φ hT

/-- The $L^2(\mu)$ Koopman operator of an invertible $\mu$-preserving map is unitary. -/
theorem koopmanL2CLM_mem_unitary {T T_inv : M → M} (hT : MeasurePreserving T μ μ)
    (hT_inv : MeasurePreserving T_inv μ μ) (h_inv : T ∘ T_inv =ᵐ[μ] id) :
    koopmanL2CLM hT hT_inv h_inv ∈ unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  rw [koopmanL2CLM_def, Unitary.mem_iff, LinearIsometryEquiv.star_eq_symm]
  exact ⟨ContinuousLinearMap.ext fun φ ↦ (koopmanL2Equiv hT hT_inv h_inv).symm_apply_apply φ,
    ContinuousLinearMap.ext fun φ ↦ (koopmanL2Equiv hT hT_inv h_inv).apply_symm_apply φ⟩

/-- The $L^2(\mu)$ Koopman operator of an invertible $\mu$-preserving map is normal. -/
theorem isStarNormal_koopmanL2CLM {T T_inv : M → M} (hT : MeasurePreserving T μ μ)
    (hT_inv : MeasurePreserving T_inv μ μ) (h_inv : T ∘ T_inv =ᵐ[μ] id) :
    IsStarNormal (koopmanL2CLM hT hT_inv h_inv) :=
  isStarNormal_of_mem_unitary (koopmanL2CLM_mem_unitary hT hT_inv h_inv)

/-- The $L^2(\mu)$ Koopman operator of an invertible $\mu$-preserving map is scalar-type
spectral. -/
theorem isScalarTypeSpectral_koopmanL2CLM {T T_inv : M → M} (hT : MeasurePreserving T μ μ)
    (hT_inv : MeasurePreserving T_inv μ μ) (h_inv : T ∘ T_inv =ᵐ[μ] id) :
    (koopmanL2CLM hT hT_inv h_inv).IsScalarTypeSpectral :=
  ContinuousLinearMap.isScalarTypeSpectral_of_mem_unitary (koopmanL2CLM_mem_unitary hT hT_inv h_inv)

/-- Continuous-time Koopman operator family $U^t|_{\mathcal{H}_{\mathcal{A}}}$ on $L^2(\mu)$
generated by a $\mu$-preserving additive group flow $\mathbf{S} : \mathbb{R} \to M \to M$. -/
noncomputable def flowKoopmanL2CLM (S : ℝ → M → M) (hS0 : S 0 = id)
    (hS_add : ∀ s t, S (s + t) = S s ∘ S t) (hS_mp : ∀ t, MeasurePreserving (S t) μ μ)
    (t : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  koopmanL2CLM (hS_mp t) (hS_mp (-t)) (by rw [← hS_add, add_neg_cancel, hS0])

@[simp]
theorem flowKoopmanL2CLM_zero (S : ℝ → M → M) (hS0 : S 0 = id)
    (hS_add : ∀ s t, S (s + t) = S s ∘ S t) (hS_mp : ∀ t, MeasurePreserving (S t) μ μ) :
    flowKoopmanL2CLM S hS0 hS_add hS_mp 0 = 1 := by
  ext φ : 1
  simp only [flowKoopmanL2CLM, koopmanL2CLM_apply, one_apply_eq_self]
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreserving φ (hS_mp 0)] with x hx
  exact hx.trans (by simp [hS0])

/-- One-parameter group law $U^{s + t} = U^s U^t$ for `flowKoopmanL2CLM` on $L^2(\mu)$. -/
theorem flowKoopmanL2CLM_add (S : ℝ → M → M) (hS0 : S 0 = id)
    (hS_add : ∀ s t, S (s + t) = S s ∘ S t) (hS_mp : ∀ t, MeasurePreserving (S t) μ μ)
    (s t : ℝ) :
    flowKoopmanL2CLM S hS0 hS_add hS_mp (s + t) =
      flowKoopmanL2CLM S hS0 hS_add hS_mp s * flowKoopmanL2CLM S hS0 hS_add hS_mp t := by
  ext φ : 1
  simp only [flowKoopmanL2CLM, mul_apply_eq_comp, koopmanL2CLM_apply]
  rw [← MeasureTheory.Lp.compMeasurePreserving_comp_apply φ (hS_mp t) (hS_mp s)]
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreserving φ (hS_mp (s + t)),
    MeasureTheory.Lp.coeFn_compMeasurePreserving φ ((hS_mp t).comp (hS_mp s))] with x hx₁ hx₂
  rw [hx₁, hx₂, ← hS_add t s, add_comm t s]

/-- Discrete-time integer sampling composition law $U^{(m + n)\Delta t} = U^{m\Delta t}
U^{n\Delta t}$ for $m, n \in \mathbb{Z}$. -/
theorem flowKoopmanL2CLM_add_zsmul (S : ℝ → M → M) (hS0 : S 0 = id)
    (hS_add : ∀ s t, S (s + t) = S s ∘ S t) (hS_mp : ∀ t, MeasurePreserving (S t) μ μ)
    (Δt : ℝ) (m n : ℤ) :
    flowKoopmanL2CLM S hS0 hS_add hS_mp ((m + n) • Δt) =
      flowKoopmanL2CLM S hS0 hS_add hS_mp (m • Δt) *
        flowKoopmanL2CLM S hS0 hS_add hS_mp (n • Δt) := by
  rw [add_zsmul, flowKoopmanL2CLM_add]

/-- Bundled unitary group element $U^t \in \mathcal{U}(L^2(\mu))$ for a $\mu$-preserving flow. -/
noncomputable def flowKoopmanL2Unitary (S : ℝ → M → M) (hS0 : S 0 = id)
    (hS_add : ∀ s t, S (s + t) = S s ∘ S t) (hS_mp : ∀ t, MeasurePreserving (S t) μ μ)
    (t : ℝ) : unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  ⟨flowKoopmanL2CLM S hS0 hS_add hS_mp t, koopmanL2CLM_mem_unitary _ _ _⟩

@[simp]
theorem coe_flowKoopmanL2Unitary (S : ℝ → M → M) (hS0 : S 0 = id)
    (hS_add : ∀ s t, S (s + t) = S s ∘ S t) (hS_mp : ∀ t, MeasurePreserving (S t) μ μ)
    (t : ℝ) :
    (flowKoopmanL2Unitary S hS0 hS_add hS_mp t : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
      flowKoopmanL2CLM S hS0 hS_add hS_mp t := rfl

/-- Sampling $U^t$ at discrete times $n \Delta t$ ($n \in \mathbb{Z}$) coincides with the $n$-th
integer unitary power $(U^{\Delta t})^n$ of the single-step discretization $U^{\Delta t}$. -/
theorem coe_flowKoopmanL2Unitary_zpow (S : ℝ → M → M) (hS0 : S 0 = id)
    (hS_add : ∀ s t, S (s + t) = S s ∘ S t) (hS_mp : ∀ t, MeasurePreserving (S t) μ μ)
    (Δt : ℝ) (n : ℤ) :
    (((flowKoopmanL2Unitary S hS0 hS_add hS_mp Δt ^ n :
      unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) =
      flowKoopmanL2CLM S hS0 hS_add hS_mp (n • Δt) := by
  let hom : Multiplicative ℝ →* unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    { toFun := fun t ↦ flowKoopmanL2Unitary S hS0 hS_add hS_mp (Multiplicative.toAdd t)
      map_one' := Subtype.ext (flowKoopmanL2CLM_zero S hS0 hS_add hS_mp)
      map_mul' := fun s t ↦ Subtype.ext (flowKoopmanL2CLM_add S hS0 hS_add hS_mp _ _) }
  simpa [hom] using congrArg Subtype.val (hom.map_zpow (Multiplicative.ofAdd Δt) n).symm

end UnitaryAttractorKoopman

section MuOrthogonalObservables

/-- Orthogonality of a continuous observable $f \in C(\mathcal{D}, \mathbb{C})$ to
$\mathcal{H}_{\mathcal{A}} = L^2(\mu)$: $\int_{\mathcal{D}} f(x)\,\phi(x)\,d\mu(x) = 0$ for all
$\phi \in L^2(\mu)$. -/
def IsMuOrthogonalToL2 {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    (μ : Measure D) (f : C(D, ℂ)) : Prop :=
  ∀ φ : Lp ℂ 2 μ, ∫ x, f x * φ x ∂μ = 0

theorem isMuOrthogonalToL2_def {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    (μ : Measure D) (f : C(D, ℂ)) :
    IsMuOrthogonalToL2 μ f = (∀ φ : Lp ℂ 2 μ, ∫ x, f x * φ x ∂μ = 0) := rfl

@[simp, grind =]
theorem isMuOrthogonalToL2_iff {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    {μ : Measure D} {f : C(D, ℂ)} :
    IsMuOrthogonalToL2 μ f ↔ ∀ φ : Lp ℂ 2 μ, ∫ x, f x * φ x ∂μ = 0 := Iff.rfl

section CompactBasin

variable {D : Type*} [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D]
  [OpensMeasurableSpace D]

private lemma memLp_continuousMap_two {μ : Measure D} [IsFiniteMeasure μ] (f : C(D, ℂ)) :
    MemLp (fun x ↦ f x) 2 μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  exact MemLp.of_bound f.continuous.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))

/-- Every product $x \mapsto f(x)\,\phi(x)$ of $f \in C(\mathcal{D}, \mathbb{C})$ and
$\phi \in L^2(\mu)$ on a compact space with finite measure is $\mu$-integrable. -/
theorem integrable_mul_lp_of_continuousMap {μ : Measure D} [IsFiniteMeasure μ]
    (f : C(D, ℂ)) (φ : Lp ℂ 2 μ) : Integrable (fun x ↦ f x * φ x) μ := by
  let ψ : Lp ℂ 2 μ := (memLp_continuousMap_two (μ := μ) (star f)).toLp _
  refine (MeasureTheory.L2.integrable_inner ψ φ).congr ?_
  filter_upwards [(memLp_continuousMap_two (μ := μ) (star f)).coeFn_toLp] with x hx
  rw [RCLike.inner_apply, hx]; simp [mul_comm]

/-- A continuous observable $f \in C(\mathcal{D}, \mathbb{C})$ on a compact domain with finite
measure is $\mu$-orthogonal to $L^2(\mu)$ if and only if $f = 0$ $\mu$-almost everywhere. -/
theorem isMuOrthogonalToL2_iff_ae_eq_zero {μ : Measure D} [IsFiniteMeasure μ] {f : C(D, ℂ)} :
    IsMuOrthogonalToL2 μ f ↔ (f : D → ℂ) =ᵐ[μ] 0 := by
  constructor
  · intro horth
    let ψ : Lp ℂ 2 μ := (memLp_continuousMap_two (μ := μ) (star f)).toLp _
    have h0 : ∫ x, f x * ψ x ∂μ = 0 := horth ψ
    have hnorm_eq : (fun x ↦ f x * ψ x) =ᵐ[μ] fun x ↦ RCLike.ofReal (‖f x‖ ^ 2) := by
      filter_upwards [(memLp_continuousMap_two (μ := μ) (star f)).coeFn_toLp] with x hx
      rw [hx, ContinuousMap.star_apply, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      rfl
    rw [integral_congr_ae hnorm_eq, integral_ofReal, RCLike.ofReal_eq_zero] at h0
    have hint_sq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp
        (memLp_continuousMap_two f)
    have hae_sq : (fun x ↦ ‖f x‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp h0
    filter_upwards [hae_sq] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro hae φ
    rw [integral_congr_ae (g := fun _ : D ↦ (0 : ℂ)) (hae.mono fun _ hx ↦ by simp [hx])]
    exact integral_zero D ℂ

/-- The $\mathbb{C}$-submodule $\tilde{\mathcal{H}}_{\mathcal{B}} \le C(\mathcal{D}, \mathbb{C})$ of
continuous observables $\mu$-orthogonal to $L^2(\mu)$. -/
def muOrthogonalContinuousSubmodule (μ : Measure D) [IsFiniteMeasure μ] : Submodule ℂ C(D, ℂ) where
  carrier := {f : C(D, ℂ) | IsMuOrthogonalToL2 μ f}
  zero_mem' φ := by simp
  add_mem' {f g} hf hg φ := by
    simp only [ContinuousMap.add_apply, add_mul]
    rw [integral_add (integrable_mul_lp_of_continuousMap f φ)
      (integrable_mul_lp_of_continuousMap g φ), hf φ, hg φ, add_zero]
  smul_mem' c {f} hf φ := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, hf φ, mul_zero]

@[simp, grind =]
theorem mem_muOrthogonalContinuousSubmodule_iff {μ : Measure D} [IsFiniteMeasure μ]
    {f : C(D, ℂ)} : f ∈ muOrthogonalContinuousSubmodule μ ↔ IsMuOrthogonalToL2 μ f := Iff.rfl

/-- Membership in `muOrthogonalContinuousSubmodule μ` is equivalent to vanishing $\mu$-a.e. -/
theorem mem_muOrthogonalContinuousSubmodule_iff_ae_eq_zero {μ : Measure D} [IsFiniteMeasure μ]
    {f : C(D, ℂ)} : f ∈ muOrthogonalContinuousSubmodule μ ↔ (f : D → ℂ) =ᵐ[μ] 0 :=
  isMuOrthogonalToL2_iff_ae_eq_zero

/-- **Koopman invariance of $\tilde{\mathcal{H}}_{\mathcal{B}}$ (Pointwise Form)**: composition with
any continuous $\mu$-preserving map $T : \mathcal{D} \to \mathcal{D}$ preserves
`muOrthogonalContinuousSubmodule μ`. -/
theorem koopman_mem_muOrthogonalContinuous {μ : Measure D} [IsFiniteMeasure μ] {T : C(D, D)}
    (hT : MeasurePreserving T μ μ) {f : C(D, ℂ)} (hf : f ∈ muOrthogonalContinuousSubmodule μ) :
    f.comp T ∈ muOrthogonalContinuousSubmodule μ := by
  rw [mem_muOrthogonalContinuousSubmodule_iff_ae_eq_zero] at hf ⊢
  exact hT.quasiMeasurePreserving.ae_eq_comp hf

/-- Unit-adjoined off-attractor observable subspace $\mathcal{H}_{\mathcal{B}} =
\tilde{\mathcal{H}}_{\mathcal{B}} + \mathbb{C}\mathbf{1}$. -/
noncomputable def muOrthogonalAdjoinOneSubmodule (μ : Measure D) [IsFiniteMeasure μ] :
    Submodule ℂ C(D, ℂ) :=
  muOrthogonalContinuousSubmodule μ ⊔ Submodule.span ℂ {(1 : C(D, ℂ))}

/-- Forward Koopman invariance of $\mathcal{H}_{\mathcal{B}} = \tilde{\mathcal{H}}_{\mathcal{B}} +
\mathbb{C}\mathbf{1}$ under any continuous $\mu$-preserving map $T : \mathcal{D} \to
\mathcal{D}$. -/
theorem koopman_mem_muOrthogonalAdjoinOne {μ : Measure D} [IsFiniteMeasure μ] {T : C(D, D)}
    (hT : MeasurePreserving T μ μ) {f : C(D, ℂ)} (hf : f ∈ muOrthogonalAdjoinOneSubmodule μ) :
    f.comp T ∈ muOrthogonalAdjoinOneSubmodule μ := by
  rcases Submodule.mem_sup.mp hf with ⟨g, hg, h, hh, rfl⟩
  rcases Submodule.mem_span_singleton.mp hh with ⟨c, rfl⟩
  have hcomp : (g + c • (1 : C(D, ℂ))).comp T = g.comp T + c • (1 : C(D, ℂ)) := by ext x; simp
  rw [hcomp]
  exact Submodule.add_mem_sup (koopman_mem_muOrthogonalContinuous hT hg)
    (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)))

/-- For any nonzero finite measure $\mu$, $\mathbf{1} \notin \tilde{\mathcal{H}}_{\mathcal{B}}$. -/
theorem one_notMem_muOrthogonalContinuousSubmodule {μ : Measure D} [IsFiniteMeasure μ]
    [NeZero μ] : (1 : C(D, ℂ)) ∉ muOrthogonalContinuousSubmodule μ := by
  rw [mem_muOrthogonalContinuousSubmodule_iff_ae_eq_zero]
  intro hae
  have hfalse : ∀ᵐ _ ∂μ, False := hae.mono fun _ hx ↦ one_ne_zero hx
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hfalse))

/-- Direct-sum disjointness $\tilde{\mathcal{H}}_{\mathcal{B}} \cap \mathbb{C}\mathbf{1} = \{0\}$
whenever $\mu \ne 0$. -/
theorem disjoint_muOrthogonalContinuousSubmodule_span_one {μ : Measure D} [IsFiniteMeasure μ]
    [NeZero μ] :
    Disjoint (muOrthogonalContinuousSubmodule μ) (Submodule.span ℂ {(1 : C(D, ℂ))}) := by
  rw [Submodule.disjoint_def]
  intro f hf hspan
  rcases Submodule.mem_span_singleton.mp hspan with ⟨c, rfl⟩
  by_cases hc : c = 0
  · simp [hc]
  · have h1 : (1 : C(D, ℂ)) ∈ muOrthogonalContinuousSubmodule μ := by
      convert (muOrthogonalContinuousSubmodule μ).smul_mem c⁻¹ hf using 1
      ext x; simp [hc]
    exact (one_notMem_muOrthogonalContinuousSubmodule h1).elim

end CompactBasin

end MuOrthogonalObservables

section TensorSubspaceInvariance

variable {H_A H_B : Type*} [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]

/-- Tensoring `1` on `H_A` with an orthogonal projection `P_B` yields an orthogonal projection. -/
theorem isOrthogonalProjection_hilbertTensor_mapL_one [CompleteSpace H_A] [CompleteSpace H_B]
    {P_B : H_B →L[ℂ] H_B} (hPB : P_B.IsOrthogonalProjection) :
    (HilbertTensor.mapL (1 : H_A →L[ℂ] H_A) P_B).IsOrthogonalProjection :=
  ⟨by rw [IsIdempotentElem, ← HilbertTensor.mapL_mul, mul_one, hPB.1.eq],
   by rw [IsSelfAdjoint, HilbertTensor.star_mapL, star_one, hPB.2.star_eq]⟩

/-- **Koopman invariance of $\tilde{\mathcal{H}}_{\mathcal{B}}$ (Hilbert Tensor Form)**: if
$U_{\mathcal{A}} \ne 0$ and $U_{\mathcal{A}} \mathbin{\widehat{\otimes}} U_{\mathcal{B}}$ leaves
$\mathrm{id}_{\mathcal{H}_{\mathcal{A}}} \mathbin{\widehat{\otimes}} P_{\mathcal{B}}$ invariant,
then $U_{\mathcal{B}}$ leaves $P_{\mathcal{B}}$ invariant. -/
theorem leavesProjectionInvariant_right_of_hilbertTensor_mapL
    {U_A : H_A →L[ℂ] H_A} {U_B P_B : H_B →L[ℂ] H_B} (hUA : U_A ≠ 0)
    (hinv : (HilbertTensor.mapL (1 : H_A →L[ℂ] H_A) P_B).LeavesProjectionInvariant
      (HilbertTensor.mapL U_A U_B)) :
    P_B.LeavesProjectionInvariant U_B := by
  have hx_ex : ∃ x : H_A, U_A x ≠ 0 := by
    by_contra! hall; exact hUA (ContinuousLinearMap.ext hall)
  obtain ⟨x, hx⟩ := hx_ex
  rw [ContinuousLinearMap.leavesProjectionInvariant_iff] at hinv ⊢
  rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
    mul_one, one_mul, mul_one] at hinv
  ext y : 1
  have hxy := congrArg (fun L ↦ L (HilbertTensor.tmul ℂ x y)) hinv
  simp only [HilbertTensor.mapL_tmul] at hxy
  have hsub : HilbertTensor.tmul ℂ (U_A x) ((U_B * P_B) y - (P_B * U_B * P_B) y) = 0 := by
    rw [sub_eq_add_neg, HilbertTensor.tmul_add, HilbertTensor.tmul_neg, hxy, add_neg_cancel]
  have hnorm : ‖U_A x‖ * ‖(U_B * P_B) y - (P_B * U_B * P_B) y‖ = 0 := by
    simpa [HilbertTensor.norm_tmul] using congrArg norm hsub
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_left
    (norm_ne_zero_iff.mpr hx)))

end TensorSubspaceInvariance

/-! ### 4. Modulated Fock Space and the Koopman–Schur decomposition -/

section ModulatedFockSpace

/-- Multi-index bosonic Fock space $\ell^2(\mathbb{N}^d, \mathbb{C})$ of off-attractor observable
power series in $d$ principal modes. -/
abbrev OffAttractorFockSpace (d : ℕ) : Type :=
  lp (fun _ : Fin d → ℕ ↦ ℂ) 2

/-- Vacuum vector $e_0 \in \mathrm{OffAttractorFockSpace}\,d$ supported at multi-index $0$,
representing the constant unit observable $\mathbf{1}$. -/
noncomputable def fockVacuum (d : ℕ) : OffAttractorFockSpace d :=
  lp.single 2 (0 : Fin d → ℕ) (1 : ℂ)

theorem fockVacuum_def (d : ℕ) : fockVacuum d = lp.single 2 (0 : Fin d → ℕ) (1 : ℂ) := rfl

@[simp]
theorem fockVacuum_apply_zero (d : ℕ) : fockVacuum d 0 = 1 := by simp [fockVacuum]

/-- `fockVacuum d` vanishes at every nonzero multi-index. -/
theorem fockVacuum_apply_of_ne_zero {d : ℕ} {α : Fin d → ℕ} (hα : α ≠ 0) :
    fockVacuum d α = 0 := by simp [fockVacuum, Pi.single_eq_of_ne hα]

@[simp]
theorem norm_fockVacuum (d : ℕ) : ‖fockVacuum d‖ = 1 := by
  simp [fockVacuum, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

/-- `fockVacuum d` is nonzero for every $d$. -/
theorem fockVacuum_ne_zero (d : ℕ) : fockVacuum d ≠ 0 := by
  intro h; have hnorm := norm_fockVacuum d; simp [h] at hnorm

/-- Reduced off-attractor Fock subspace $\tilde{\mathcal{H}}_{\mathcal{B}} = \{c \mid c(0) = 0\}$
of zero-constant-term observable power series. -/
def reducedOffAttractorFockSubspace (d : ℕ) : Submodule ℂ (OffAttractorFockSpace d) where
  carrier := {c : OffAttractorFockSpace d | c 0 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by change a 0 + b 0 = 0; rw [ha, hb, add_zero]
  smul_mem' r {a} ha := by change r * a 0 = 0; rw [ha, mul_zero]

@[simp, grind =]
theorem mem_reducedOffAttractorFockSubspace_iff {d : ℕ} {c : OffAttractorFockSpace d} :
    c ∈ reducedOffAttractorFockSubspace d ↔ c 0 = 0 := Iff.rfl

/-- `reducedOffAttractorFockSubspace d` is the orthogonal complement of `fockVacuum d`. -/
theorem reducedOffAttractorFockSubspace_eq_orthogonal_vacuum (d : ℕ) :
    reducedOffAttractorFockSubspace d = (Submodule.span ℂ {fockVacuum d})ᗮ := by
  ext c
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, fockVacuum_def, lp.inner_single_left]
  simp

/-- Direct-sum decomposition $\mathcal{H}_{\mathcal{B}} = \tilde{\mathcal{H}}_{\mathcal{B}} \oplus
\mathbb{C} e_0$ of `OffAttractorFockSpace d`. -/
theorem isCompl_reducedOffAttractorFockSubspace_span_vacuum (d : ℕ) :
    IsCompl (reducedOffAttractorFockSubspace d) (Submodule.span ℂ {fockVacuum d}) := by
  refine ⟨Submodule.disjoint_def.mpr fun c hc0 hspan ↦ ?_, codisjoint_iff_le_sup.mpr fun c _ ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp hspan with ⟨z, rfl⟩
    have hz : z = 0 := by simpa using hc0
    simp [hz]
  · have hmem : c - c 0 • fockVacuum d ∈ reducedOffAttractorFockSubspace d := by
      rw [mem_reducedOffAttractorFockSubspace_iff]
      change c 0 - c 0 * fockVacuum d 0 = 0; simp
    simpa using Submodule.add_mem_sup hmem
      (Submodule.smul_mem _ (c 0) (Submodule.subset_span (Set.mem_singleton (fockVacuum d))))

/-- The **Modulated Fock Space** $\mathcal{H} = L^2(\mu) \mathbin{\widehat{\otimes}}
\mathrm{OffAttractorFockSpace}\,d$. -/
abbrev ModulatedFockSpace {M : Type*} [MeasurableSpace M] (μ : Measure M) (d : ℕ) : Type _ :=
  HilbertTensor ℂ (Lp ℂ 2 μ) (OffAttractorFockSpace d)

section KoopmanSchurTheorem

variable {M : Type*} [MeasurableSpace M] {μ : Measure M}

/-- Tensoring the unitary attractor Koopman operator `koopmanL2CLM` on $L^2(\mu)$ with a Dunford
spectral operator $U_{\mathcal{B}}$ yields a Dunford spectral operator. -/
theorem isSpectralOperator_hilbertTensor_koopmanL2CLM {H_B : Type*} [NormedAddCommGroup H_B]
    [InnerProductSpace ℂ H_B] [CompleteSpace H_B] {T T_inv : M → M}
    (hT : MeasurePreserving T μ μ) (hT_inv : MeasurePreserving T_inv μ μ)
    (h_inv : T ∘ T_inv =ᵐ[μ] id) {U_B : H_B →L[ℂ] H_B} (hUB : U_B.IsSpectralOperator) :
    (HilbertTensor.mapL (koopmanL2CLM hT hT_inv h_inv) U_B).IsSpectralOperator :=
  hUB.hilbertTensor_mapL_of_mem_unitary (koopmanL2CLM_mem_unitary hT hT_inv h_inv)

/-- **Koopman–Schur Decomposition on General Hilbert Tensor Products**: for any invertible
$\mu$-preserving map $T$ and spectral operator $U_{\mathcal{B}}$ on $H_{\mathcal{B}}$,
$U_{\mathcal{A}} \mathbin{\widehat{\otimes}} U_{\mathcal{B}}$ admits Rogers's Schur
triangularization. -/
theorem koopman_schur_hilbertTensor {H_B : Type*} [NormedAddCommGroup H_B]
    [InnerProductSpace ℂ H_B] [CompleteSpace H_B] {T T_inv : M → M}
    (hT : MeasurePreserving T μ μ) (hT_inv : MeasurePreserving T_inv μ μ)
    (h_inv : T ∘ T_inv =ᵐ[μ] id) {U_B : H_B →L[ℂ] H_B} (hUB : U_B.IsSpectralOperator) :
    ∃ (N Q₁ : HilbertTensor ℂ (Lp ℂ 2 μ) H_B →L[ℂ] HilbertTensor ℂ (Lp ℂ 2 μ) H_B)
      (𝒩 : Set (HilbertTensor ℂ (Lp ℂ 2 μ) H_B →L[ℂ] HilbertTensor ℂ (Lp ℂ 2 μ) H_B)),
      (HilbertTensor.mapL (koopmanL2CLM hT hT_inv h_inv) U_B).IsRogersTriangularization N Q₁ 𝒩 :=
  rogers_schur_decomposition (isSpectralOperator_hilbertTensor_koopmanL2CLM hT hT_inv h_inv hUB)

/-- **Koopman–Schur Decomposition on the Modulated Fock Space** for an invertible $\mu$-preserving
discretization $T$ and spectral Fock operator $U_{\mathcal{B}}$. -/
theorem koopman_schur_modulatedFockSpace {d : ℕ} {T T_inv : M → M}
    (hT : MeasurePreserving T μ μ) (hT_inv : MeasurePreserving T_inv μ μ)
    (h_inv : T ∘ T_inv =ᵐ[μ] id) {U_B : OffAttractorFockSpace d →L[ℂ] OffAttractorFockSpace d}
    (hUB : U_B.IsSpectralOperator) :
    ∃ (N Q₁ : ModulatedFockSpace μ d →L[ℂ] ModulatedFockSpace μ d)
      (𝒩 : Set (ModulatedFockSpace μ d →L[ℂ] ModulatedFockSpace μ d)),
      (HilbertTensor.mapL (koopmanL2CLM hT hT_inv h_inv) U_B).IsRogersTriangularization N Q₁ 𝒩 :=
  koopman_schur_hilbertTensor hT hT_inv h_inv hUB

/-- **Koopman–Schur Decomposition for Discretized Continuous-Time Flows on the Modulated Fock
Space**. -/
theorem flow_koopman_schur_modulatedFockSpace {d : ℕ} (S : ℝ → M → M) (hS0 : S 0 = id)
    (hS_add : ∀ s t, S (s + t) = S s ∘ S t) (hS_mp : ∀ t, MeasurePreserving (S t) μ μ)
    (Δt : ℝ) {U_B : OffAttractorFockSpace d →L[ℂ] OffAttractorFockSpace d}
    (hUB : U_B.IsSpectralOperator) :
    ∃ (N Q₁ : ModulatedFockSpace μ d →L[ℂ] ModulatedFockSpace μ d)
      (𝒩 : Set (ModulatedFockSpace μ d →L[ℂ] ModulatedFockSpace μ d)),
      (HilbertTensor.mapL (flowKoopmanL2CLM S hS0 hS_add hS_mp Δt) U_B).IsRogersTriangularization
        N Q₁ 𝒩 :=
  koopman_schur_modulatedFockSpace _ _ _ hUB

/-- Additive Koopman–Schur form $U = N + Q_1$ with $N$ normal, $Q_1$ quasinilpotent, and
$\sigma(N) = \sigma(U)$. -/
theorem flow_koopman_schur_eq_normal_add_quasinilpotent {d : ℕ} (S : ℝ → M → M) (hS0 : S 0 = id)
    (hS_add : ∀ s t, S (s + t) = S s ∘ S t) (hS_mp : ∀ t, MeasurePreserving (S t) μ μ)
    (Δt : ℝ) {U_B : OffAttractorFockSpace d →L[ℂ] OffAttractorFockSpace d}
    (hUB : U_B.IsSpectralOperator) :
    ∃ N Q₁ : ModulatedFockSpace μ d →L[ℂ] ModulatedFockSpace μ d,
      HilbertTensor.mapL (flowKoopmanL2CLM S hS0 hS_add hS_mp Δt) U_B = N + Q₁ ∧
      IsStarNormal N ∧ IsQuasinilpotent Q₁ ∧
      spectrum ℂ N =
        spectrum ℂ (HilbertTensor.mapL (flowKoopmanL2CLM S hS0 hS_add hS_mp Δt) U_B) := by
  obtain ⟨N, Q₁, _, hU, hN, hQ₁, hspec, -⟩ :=
    flow_koopman_schur_modulatedFockSpace S hS0 hS_add hS_mp Δt hUB
  exact ⟨N, Q₁, hU, hN, hQ₁, hspec⟩

end KoopmanSchurTheorem

end ModulatedFockSpace

/-! ### 5. Infinite-dimensional non-normal attractor-basin witness -/

section IntendedDomainWitness

local instance instFactZeroLtOneKos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Continuous-time rotation flow $\mathbf{S}^t(\theta) = t\omega + \theta$ on $\mathbb{T}^1$. -/
def circleRotationFlow (ω : ℝ) (t : ℝ) (θ : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  ((t * ω : ℝ) : AddCircle (1 : ℝ)) + θ

/-- At $t = 0$, `circleRotationFlow ω` is the identity map. -/
theorem circleRotationFlow_zero (ω : ℝ) : circleRotationFlow ω 0 = id := by
  ext θ; simp [circleRotationFlow]

/-- Additive one-parameter group law for `circleRotationFlow ω`. -/
theorem circleRotationFlow_add (ω s t : ℝ) :
    circleRotationFlow ω (s + t) = circleRotationFlow ω s ∘ circleRotationFlow ω t := by
  ext θ
  simp only [circleRotationFlow, Function.comp_apply, add_mul, QuotientAddGroup.mk_add, add_assoc]

/-- For every $t \in \mathbb{R}$, `circleRotationFlow ω t` preserves `AddCircle.haarAddCircle`. -/
theorem measurePreserving_circleRotationFlow (ω t : ℝ) :
    MeasurePreserving (circleRotationFlow ω t) AddCircle.haarAddCircle AddCircle.haarAddCircle :=
  measurePreserving_add_left AddCircle.haarAddCircle ((t * ω : ℝ) : AddCircle (1 : ℝ))

/-- $L^2(\mathbb{T}^1, \mathrm{haar})$ is genuinely infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_lp_haarAddCircle :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))) :=
  fun _ ↦ not_lt_of_ge (orthonormal_fourier (T := 1)).linearIndependent.aleph0_le_rank
    (Module.rank_lt_aleph0 ℂ _)

/-- Compact cylinder basin $\mathcal{D} = \mathbb{T}^1 \times [-1, 1]$. -/
abbrev CylinderBasin : Type := AddCircle (1 : ℝ) × Set.Icc (-1 : ℝ) 1

/-- Continuous embedding $\theta \mapsto (\theta, 0)$ of the circle attractor into
`CylinderBasin`. -/
def cylinderAttractorEmbed : C(AddCircle (1 : ℝ), CylinderBasin) :=
  ⟨fun θ ↦ (θ, ⟨0, by norm_num⟩), continuous_id.prodMk continuous_const⟩

/-- Physical probability measure on `CylinderBasin` supported on $\mathbb{T}^1 \times \{0\}$. -/
noncomputable def cylinderAttractorMeasure : Measure CylinderBasin :=
  Measure.map cylinderAttractorEmbed AddCircle.haarAddCircle

/-- `cylinderAttractorMeasure` is a probability measure on `CylinderBasin`. -/
instance instIsProbabilityMeasureCylinderAttractor :
    IsProbabilityMeasure cylinderAttractorMeasure :=
  ⟨by rw [cylinderAttractorMeasure,
    Measure.map_apply cylinderAttractorEmbed.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- The attractor $\mathbb{T}^1 \times \{0\}$ carries full physical measure $\mu(\mathcal{A})=1$. -/
theorem cylinderAttractorMeasure_range_eq_one :
    cylinderAttractorMeasure (Set.range cylinderAttractorEmbed) = 1 := by
  have hclosed := (isCompact_range cylinderAttractorEmbed.continuous).isClosed
  have hpre : cylinderAttractorEmbed ⁻¹' Set.range cylinderAttractorEmbed = Set.univ :=
    Set.eq_univ_of_forall fun θ ↦ ⟨θ, rfl⟩
  rw [cylinderAttractorMeasure, Measure.map_apply cylinderAttractorEmbed.continuous.measurable
    hclosed.measurableSet, hpre, measure_univ]

/-- Dissipative basin map $(\theta, r) \mapsto (\omega + \theta, r / 2)$ on `CylinderBasin`. -/
noncomputable def cylinderBasinMap (ω : AddCircle (1 : ℝ)) : C(CylinderBasin, CylinderBasin) where
  toFun p := (ω + p.1, ⟨(p.2 : ℝ) / 2, by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)
  continuous_toFun := (continuous_const.add continuous_fst).prodMk
    (((continuous_subtype_val.comp continuous_snd).div_const 2).subtype_mk _)

/-- `cylinderBasinMap ω` preserves `cylinderAttractorMeasure`. -/
theorem measurePreserving_cylinderBasinMap (ω : AddCircle (1 : ℝ)) :
    MeasurePreserving (cylinderBasinMap ω) cylinderAttractorMeasure cylinderAttractorMeasure := by
  refine ⟨(cylinderBasinMap ω).continuous.measurable, ?_⟩
  dsimp [cylinderAttractorMeasure]
  rw [Measure.map_map (cylinderBasinMap ω).continuous.measurable
    cylinderAttractorEmbed.continuous.measurable]
  have hcomp : cylinderBasinMap ω ∘ cylinderAttractorEmbed = cylinderAttractorEmbed ∘ (ω + ·) := by
    ext θ <;> simp [cylinderBasinMap, cylinderAttractorEmbed]
  rw [hcomp, ← Measure.map_map cylinderAttractorEmbed.continuous.measurable
    (measurable_const_add ω), (measurePreserving_add_left AddCircle.haarAddCircle ω).map_eq]

/-- Nonzero transverse continuous observable $(\theta, r) \mapsto r$ on `CylinderBasin`. -/
def cylinderTransverseObs : C(CylinderBasin, ℂ) :=
  ⟨fun p ↦ ((p.2 : ℝ) : ℂ), Complex.continuous_ofReal.comp
    (continuous_subtype_val.comp continuous_snd)⟩

/-- `cylinderTransverseObs` is nonzero in `muOrthogonalContinuousSubmodule`, invariant under
`cylinderBasinMap`, while $\mathbf{1} \notin \tilde{\mathcal{H}}_{\mathcal{B}}$. -/
theorem cylinderBasin_muOrthogonal_witness (ω : AddCircle (1 : ℝ)) :
    cylinderTransverseObs ≠ 0 ∧
      cylinderTransverseObs ∈ muOrthogonalContinuousSubmodule cylinderAttractorMeasure ∧
      cylinderTransverseObs.comp (cylinderBasinMap ω) ∈
        muOrthogonalContinuousSubmodule cylinderAttractorMeasure ∧
      (1 : C(CylinderBasin, ℂ)) ∉ muOrthogonalContinuousSubmodule cylinderAttractorMeasure := by
  have hne : cylinderTransverseObs ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f : C(CylinderBasin, ℂ) ↦ f (0, ⟨1, by norm_num⟩)) h0
    simp [cylinderTransverseObs] at h1
  have hmem : cylinderTransverseObs ∈ muOrthogonalContinuousSubmodule cylinderAttractorMeasure := by
    rw [mem_muOrthogonalContinuousSubmodule_iff_ae_eq_zero]
    have hm : MeasurableSet {p : CylinderBasin | cylinderTransverseObs p = 0} :=
      measurableSet_eq_fun cylinderTransverseObs.continuous.measurable measurable_const
    change ∀ᵐ p ∂Measure.map cylinderAttractorEmbed AddCircle.haarAddCircle,
      cylinderTransverseObs p = 0
    rw [ae_map_iff cylinderAttractorEmbed.continuous.aemeasurable hm]
    exact Eventually.of_forall fun _ ↦ by simp [cylinderTransverseObs, cylinderAttractorEmbed]
  exact ⟨hne, hmem, koopman_mem_muOrthogonalContinuous (measurePreserving_cylinderBasinMap ω) hmem,
    one_notMem_muOrthogonalContinuousSubmodule⟩

private lemma mode10_ne_zero : (![1, 0] : Fin 2 → ℕ) ≠ 0 :=
  fun h ↦ by have := congrFun h 0; simp at this

private lemma mode01_ne_zero : (![0, 1] : Fin 2 → ℕ) ≠ 0 :=
  fun h ↦ by have := congrFun h 1; simp at this

/-- Embedding of `EuclideanSpace ℂ (Fin 2)` onto degree-1 Fock modes `![1, 0]` and `![0, 1]`. -/
noncomputable def embedDegreeOneFin2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] OffAttractorFockSpace 2 :=
  (lp.singleContinuousLinearMap ℂ (fun _ : Fin 2 → ℕ ↦ ℂ) 2 ![1, 0]).comp (EuclideanSpace.proj 0) +
    (lp.singleContinuousLinearMap ℂ (fun _ : Fin 2 → ℕ ↦ ℂ) 2 ![0, 1]).comp (EuclideanSpace.proj 1)

/-- Coordinate projection of `OffAttractorFockSpace 2` onto modes `![1, 0]` and `![0, 1]`. -/
noncomputable def projDegreeOneFin2 :
    OffAttractorFockSpace 2 →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ContinuousLinearMap.smulRight (innerSL ℂ (lp.single 2 (![1, 0] : Fin 2 → ℕ) (1 : ℂ)))
      (EuclideanSpace.single 0 (1 : ℂ)) +
    ContinuousLinearMap.smulRight (innerSL ℂ (lp.single 2 (![0, 1] : Fin 2 → ℕ) (1 : ℂ)))
      (EuclideanSpace.single 1 (1 : ℂ))

private lemma projDegreeOneFin2_apply (c : OffAttractorFockSpace 2) (i : Fin 2) :
    projDegreeOneFin2 c i = if i = 0 then c ![1, 0] else c ![0, 1] := by
  fin_cases i <;> simp [projDegreeOneFin2, lp.inner_single_left, EuclideanSpace.single]

private lemma projDegreeOneFin2_comp_embed :
    projDegreeOneFin2 ∘L embedDegreeOneFin2 = .id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  ext v i; fin_cases i <;> simp [projDegreeOneFin2_apply, embedDegreeOneFin2]

/-- Defective off-attractor Fock operator on `OffAttractorFockSpace 2` fixing `fockVacuum 2`,
preserving `reducedOffAttractorFockSubspace 2`, embedding `ContinuousLinearMap.jordanOneOpFin2` on
modes `![1, 0]` and `![0, 1]`, and acting as the identity on all other modes. -/
noncomputable def defectiveFockOp : OffAttractorFockSpace 2 →L[ℂ] OffAttractorFockSpace 2 :=
  1 + embedDegreeOneFin2 ∘L (ContinuousLinearMap.jordanOneOpFin2 - 1) ∘L projDegreeOneFin2

/-- `defectiveFockOp` intertwines `ContinuousLinearMap.jordanOneOpFin2` on the degree-1 modes
`![1, 0]` and `![0, 1]`. -/
theorem defectiveFockOp_comp_embedDegreeOneFin2 :
    defectiveFockOp ∘L embedDegreeOneFin2 =
      embedDegreeOneFin2 ∘L ContinuousLinearMap.jordanOneOpFin2 := by
  dsimp [defectiveFockOp]
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, projDegreeOneFin2_comp_embed,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id]
  abel

@[simp]
theorem defectiveFockOp_vacuum : defectiveFockOp (fockVacuum 2) = fockVacuum 2 := by
  have hp : projDegreeOneFin2 (fockVacuum 2) = 0 := by
    ext i; fin_cases i
    · simp [projDegreeOneFin2_apply, fockVacuum_apply_of_ne_zero mode10_ne_zero]
    · simp [projDegreeOneFin2_apply, fockVacuum_apply_of_ne_zero mode01_ne_zero]
  simp [defectiveFockOp, hp]

/-- `defectiveFockOp` leaves `reducedOffAttractorFockSubspace 2` invariant. -/
theorem defectiveFockOp_mem_reduced {c : OffAttractorFockSpace 2}
    (hc : c ∈ reducedOffAttractorFockSubspace 2) :
    defectiveFockOp c ∈ reducedOffAttractorFockSubspace 2 := by
  rw [mem_reducedOffAttractorFockSubspace_iff] at hc ⊢
  have he : ∀ v : EuclideanSpace ℂ (Fin 2), embedDegreeOneFin2 v 0 = 0 := fun v ↦ by
    simp [embedDegreeOneFin2]
  change c 0 + embedDegreeOneFin2 _ 0 = 0
  rw [hc, he, add_zero]

private lemma isQuasinilpotent_defectiveFockOp_sub_one :
    IsQuasinilpotent (defectiveFockOp - 1) := by
  refine IsNilpotent.isQuasinilpotent ⟨2, ?_⟩
  have hsub : defectiveFockOp - 1 =
      embedDegreeOneFin2 ∘L (ContinuousLinearMap.jordanOneOpFin2 - 1) ∘L projDegreeOneFin2 := by
    simp [defectiveFockOp]
  have hjord2 : (ContinuousLinearMap.jordanOneOpFin2 - 1) ∘L
      (ContinuousLinearMap.jordanOneOpFin2 - 1) = 0 := by ext x i; fin_cases i <;> simp
  rw [hsub, sq, ContinuousLinearMap.mul_def]
  calc (embedDegreeOneFin2 ∘L (ContinuousLinearMap.jordanOneOpFin2 - 1) ∘L projDegreeOneFin2) ∘L
        (embedDegreeOneFin2 ∘L (ContinuousLinearMap.jordanOneOpFin2 - 1) ∘L projDegreeOneFin2)
      = embedDegreeOneFin2 ∘L ((ContinuousLinearMap.jordanOneOpFin2 - 1) ∘L
          ((projDegreeOneFin2 ∘L embedDegreeOneFin2) ∘L
            (ContinuousLinearMap.jordanOneOpFin2 - 1))) ∘L projDegreeOneFin2 := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = 0 := by
        rw [projDegreeOneFin2_comp_embed, ContinuousLinearMap.id_comp, hjord2,
          ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- `defectiveFockOp` is a Dunford spectral operator on `OffAttractorFockSpace 2`. -/
theorem isSpectralOperator_defectiveFockOp : defectiveFockOp.IsSpectralOperator :=
  ⟨1, defectiveFockOp - 1, ContinuousLinearMap.isScalarTypeSpectral_of_isStarNormal
    (1 : OffAttractorFockSpace 2 →L[ℂ] OffAttractorFockSpace 2),
    isQuasinilpotent_defectiveFockOp_sub_one, Commute.one_left _, by abel⟩

private lemma defectiveFockOp_ne_one : defectiveFockOp ≠ 1 := by
  intro h1
  have hbad := congrArg (fun A : OffAttractorFockSpace 2 →L[ℂ] OffAttractorFockSpace 2 ↦
    A (embedDegreeOneFin2 (EuclideanSpace.single 1 (1 : ℂ))) ![1, 0]) h1
  have hlhs : defectiveFockOp (embedDegreeOneFin2 (EuclideanSpace.single 1 (1 : ℂ))) =
      embedDegreeOneFin2
        (ContinuousLinearMap.jordanOneOpFin2 (EuclideanSpace.single 1 (1 : ℂ))) :=
    congrArg (fun A ↦ A (EuclideanSpace.single 1 (1 : ℂ))) defectiveFockOp_comp_embedDegreeOneFin2
  rw [hlhs] at hbad
  change (embedDegreeOneFin2 (ContinuousLinearMap.jordanOneOpFin2
    (EuclideanSpace.single 1 (1 : ℂ)))) ![1, 0] =
    (embedDegreeOneFin2 (EuclideanSpace.single 1 (1 : ℂ))) ![1, 0] at hbad
  simp [embedDegreeOneFin2, EuclideanSpace.single] at hbad

/-- `defectiveFockOp` is defective: it is not scalar-type spectral (and hence not normal). -/
theorem not_isScalarTypeSpectral_defectiveFockOp : ¬ defectiveFockOp.IsScalarTypeSpectral := by
  intro hS
  obtain ⟨L, N₀, _, hconj⟩ :=
    (ContinuousLinearMap.isScalarTypeSpectral_iff_exists_equiv_conj_isStarNormal
      defectiveFockOp).mp hS
  have hspec_def : spectrum ℂ defectiveFockOp =
      spectrum ℂ (1 : OffAttractorFockSpace 2 →L[ℂ] OffAttractorFockSpace 2) := by
    rw [show defectiveFockOp = 1 + (defectiveFockOp - 1) by abel]
    exact ContinuousLinearMap.spectrum_add_eq_left_of_isQuasinilpotent (Commute.one_left _)
      isQuasinilpotent_defectiveFockOp_sub_one
  have hspec_one :
      spectrum ℂ (1 : OffAttractorFockSpace 2 →L[ℂ] OffAttractorFockSpace 2) ⊆ {1} := by
    intro z hz; by_contra hz1; apply hz; rw [resolventSet, Set.mem_ofPred_eq]
    have hsub : algebraMap ℂ (OffAttractorFockSpace 2 →L[ℂ] OffAttractorFockSpace 2) z - 1 =
        algebraMap ℂ (OffAttractorFockSpace 2 →L[ℂ] OffAttractorFockSpace 2) (z - 1) := by simp
    exact hsub ▸ (Units.mk0 (z - 1) (sub_ne_zero.mpr hz1)).isUnit.map (algebraMap ℂ _)
  have hconj' : defectiveFockOp = L.conjContinuousAlgEquiv N₀ := by rw [hconj]; ext c; simp
  have hspec_N₀ : spectrum ℂ N₀ ⊆ {1} := by
    rw [← AlgEquiv.spectrum_eq L.conjContinuousAlgEquiv.toAlgEquiv N₀]
    change spectrum ℂ (L.conjContinuousAlgEquiv N₀) ⊆ {1}
    rw [← hconj', hspec_def]; exact hspec_one
  have hN₀_eq : N₀ = 1 := by
    have hcoord : (ContinuousMap.id ℂ).restrict (spectrum ℂ N₀) = 1 := by
      ext ⟨z, hz⟩; exact hspec_N₀ hz
    rw [← N₀.borelCalculus_restrict_id, hcoord, map_one, map_one]
  rw [hN₀_eq, mul_one] at hconj
  exact defectiveFockOp_ne_one (by rw [hconj]; ext c; simp)

private lemma not_isStarNormal_defectiveFockOp : ¬ IsStarNormal defectiveFockOp := fun hN ↦
  not_isScalarTypeSpectral_defectiveFockOp
    (@ContinuousLinearMap.isScalarTypeSpectral_of_isStarNormal _ _ _ _ defectiveFockOp hN)

/-- **Joint Infinite-Dimensional Non-Normal Koopman–Schur Witness**: for any frequency $\omega$ and
step $\Delta t$, the discretized Koopman operator
$U = U^{\Delta t}|_{L^2(\mathbb{T}^1)} \mathbin{\widehat{\otimes}} U_{\mathcal{B}}$ on
`ModulatedFockSpace haarAddCircle 2` acts over an infinite-dimensional attractor space, is a
Dunford spectral operator, is genuinely non-normal, and admits Rogers's Koopman–Schur
triangularization $U = N + Q_1$ with $Q_1 \ne 0$. -/
theorem modulatedFockSpace_nonnormal_schur_witness (ω Δt : ℝ) :
    let U_A := flowKoopmanL2CLM (circleRotationFlow ω) (circleRotationFlow_zero ω)
      (circleRotationFlow_add ω) (measurePreserving_circleRotationFlow ω) Δt
    let U := HilbertTensor.mapL U_A defectiveFockOp
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))) ∧
      U.IsSpectralOperator ∧ ¬ IsStarNormal U ∧
      ∃ (N Q₁ : ModulatedFockSpace (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) 2 →L[ℂ]
          ModulatedFockSpace (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) 2)
        (𝒩 : Set (ModulatedFockSpace (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
          2 →L[ℂ] ModulatedFockSpace (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) 2)),
        U.IsRogersTriangularization N Q₁ 𝒩 ∧ Q₁ ≠ 0 := by
  intro U_A U
  have hUA_unit : U_A ∈ unitary _ := koopmanL2CLM_mem_unitary _ _ _
  have hU_spec : U.IsSpectralOperator :=
    isSpectralOperator_defectiveFockOp.hilbertTensor_mapL_of_mem_unitary hUA_unit
  have hU_not_norm : ¬ IsStarNormal U := by
    intro hnorm; apply not_isStarNormal_defectiveFockOp; refine ⟨?_⟩
    rw [Commute, SemiconjBy]
    have hcomm := hnorm.star_comm_self.eq; dsimp [U] at hcomm
    rw [HilbertTensor.star_mapL, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
      Unitary.star_mul_self_of_mem hUA_unit, Unitary.mul_star_self_of_mem hUA_unit] at hcomm
    ext c : 1
    let e₀ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) := fourierLp 2 0
    have he₀ : e₀ ≠ 0 := fun h0 ↦ by
      have hn : ‖e₀‖ = 1 := (orthonormal_fourier (T := 1)).1 0; simp [h0] at hn
    have hpt := congrArg (fun L ↦ L (HilbertTensor.tmul ℂ e₀ c)) hcomm
    simp only [HilbertTensor.mapL_tmul, one_apply_eq_self] at hpt
    have hsub : HilbertTensor.tmul ℂ e₀
        ((star defectiveFockOp * defectiveFockOp) c -
          (defectiveFockOp * star defectiveFockOp) c) = 0 := by
      rw [sub_eq_add_neg, HilbertTensor.tmul_add, HilbertTensor.tmul_neg, hpt, add_neg_cancel]
    have hnorm0 : ‖e₀‖ * ‖(star defectiveFockOp * defectiveFockOp) c -
        (defectiveFockOp * star defectiveFockOp) c‖ = 0 := by
      simpa [HilbertTensor.norm_tmul] using congrArg norm hsub
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hnorm0).resolve_left
      (norm_ne_zero_iff.mpr he₀)))
  obtain ⟨N, Q₁, 𝒩, hrog⟩ :=
    flow_koopman_schur_modulatedFockSpace (circleRotationFlow ω) (circleRotationFlow_zero ω)
      (circleRotationFlow_add ω) (measurePreserving_circleRotationFlow ω) Δt
      isSpectralOperator_defectiveFockOp
  refine ⟨not_finiteDimensional_lp_haarAddCircle, hU_spec, hU_not_norm, N, Q₁, 𝒩, hrog, ?_⟩
  intro hQ0; have hUN : U = N := by simpa [hQ0] using hrog.1
  exact hU_not_norm (hUN ▸ hrog.2.1)

end IntendedDomainWitness

end Papers.arxiv_2312_15837
