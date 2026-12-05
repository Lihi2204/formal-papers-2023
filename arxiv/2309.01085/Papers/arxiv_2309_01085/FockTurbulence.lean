/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The quantum vortices
   dynamics: spatio-temporal scale hierarchy and origin of turbulence", arXiv:2309.01085,
   https://arxiv.org/abs/2309.01085, DOI: https://doi.org/10.1088/1402-4896/ad8d90. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.Bimodule
public import PaperLib.Analysis.SymmetricFock.Weyl
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2309_01085.VortexBasis
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.Topology.Circle.AddCircle

/-!
# Many-Vortex Bosonic Fock Dynamics, Reconnection Series, and Poisson Density Operator

Formalizes Section 5 ("The creation and annihilation of the quantized vortices", lines 708–845)
of S. V. Talalov, *The quantum vortices dynamics: spatio-temporal scale hierarchy and origin of
turbulence* (`arXiv:2309.01085`, `Talalov_oct24.tex`) under
standard Lean axioms, including a formal disproof and repair for **Erratum 10**:

* **Part 1 (`lines 723–735, 818–819`)**: `ManyVortexFockSpace`, `ConfinedVortexFockSpace`,
  `freeVortexHamiltonian` (`Ĥ₀ = dΓ(ĥ₁)`), `freeVortexHamiltonian_vacuum` (`Ĥ₀ |0⟩ = 0`),
  `freeVortexEvolution` (`e^{(i / ℏ) Ĥ₀ t}`), and non-zero `confinedModeHamiltonian`.
* **Part 2 (`\label{hat_U}`, `lines 735–766`)**: `sectorTransitionCLM`, `reconnectionTermCLM`,
  norm-convergent `reconnectionHamiltonian`, `reconnectionHamiltonian_vacuum`,
  `isSelfAdjoint_reconnectionHamiltonian`, and `reconnectionTerm_one_to_two_not_isSelfAdjoint`.
* **Part 3 (`lines 794–832`)**: `IsUnitCircleProfile`, `torusPhaseProfile`, `randomSourceVec`,
  `randomCreationHamiltonian`, `hasDerivAt_weyl_randomCreationHamiltonian`,
  `vortexInteractionState`, and **Erratum 10**
  (`vortexInteractionState_ne_paperInteractionState` vs `paperInteractionState`).
* **Part 4 (`lines 790–792, 828–837`)**: `meanVortexNumber`, `ProbabilityTheory.poissonMeasure`
  sector distribution, non-zero scale overlaps, multi-mode `(S¹)^ι` Haar-integrated trace-class
  `uniformPhaseDensityOp` with self-adjointness, positivity, unit trace, sector block
  diagonality, 1-vortex inter-scale decoherence (`inner_oneVortexScale_uniformPhaseDensityOp`),
  strict mixedness, and direct instantiation `confinedVortexTurbulence_nonvacuous` on
  `confinedVortexBasisKet`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2309_01085

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Submodule SymmetricFock TauCeti
open PaperLib.OperatorIdeal PaperLib.SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

/-! ## Part 1: Many-Vortex Bosonic Fock Space and Free Hamiltonian `Ĥ₀ = dΓ(ĥ₁)` -/
/-- Bosonic symmetric Fock space `𝔉` over `SingleVortexSpace Hpq M` (`lines 723–727`). -/
abbrev ManyVortexFockSpace (Hpq : Type*) [NormedAddCommGroup Hpq] [InnerProductSpace ℂ Hpq]
    (M : ℕ) : Type _ := SymFock (SingleVortexSpace Hpq M)
/-- Confined cylindrical many-vortex Fock space over `PositionSpace R₀ R₁` (`lines 584, 723`). -/
abbrev ConfinedVortexFockSpace (R₀ R₁ : ℝ) (M : ℕ) : Type :=
  ManyVortexFockSpace (PositionSpace R₀ R₁) M

section FreeDynamics
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
/-- Differential second-quantized free Hamiltonian `Ĥ₀ = dΓ(ĥ₁)` (`lines 729–734`). -/
def freeVortexHamiltonian (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) :
    SymFock H₁ →ₗ.[ℂ] SymFock H₁ := dGamma h₁ hsa
/-- Self-adjointness of `freeVortexHamiltonian h₁ hsa`. -/
theorem isSelfAdjoint_freeVortexHamiltonian (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) :
    IsSelfAdjoint (freeVortexHamiltonian h₁ hsa) := isSelfAdjoint_dGamma h₁ hsa

private lemma vacuum_coord_mem_dGammaSectorOp (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) :
    ∀ n : ℕ, ∃ hn : (vacuum : SymFock H₁) n ∈ (dGammaSectorOp h₁ hsa n).domain,
      dGammaSectorOp h₁ hsa n ⟨(vacuum : SymFock H₁) n, hn⟩ = 0
  | 0 => by
    obtain ⟨hdom, heq⟩ := symPow_mem_dGammaSectorOp hsa h₁.domain.zero_mem 0
    exact ⟨by simpa only [vacuum_zero] using hdom, (congrArg _ (Subtype.ext vacuum_zero)).trans
      (heq.trans (by ext; simp [TensorPow.dirDerivPurePow_zero]))⟩
  | m + 1 =>
    ⟨by rw [vacuum_succ]; exact (dGammaSectorOp h₁ hsa (m + 1)).domain.zero_mem,
      (congrArg _ (Subtype.ext (vacuum_succ m))).trans (dGammaSectorOp h₁ hsa (m + 1)).map_zero⟩

/-- The Fock vacuum `|0⟩` lies in `(freeVortexHamiltonian h₁ hsa).domain`. -/
theorem vacuum_mem_freeVortexHamiltonian_domain (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) :
    (vacuum : SymFock H₁) ∈ (freeVortexHamiltonian h₁ hsa).domain := by
  rw [freeVortexHamiltonian, dGamma_def, mem_lpDirectSum_domain_iff]
  exact ⟨fun n ↦ (vacuum_coord_mem_dGammaSectorOp h₁ hsa n).1,
    by simp [(vacuum_coord_mem_dGammaSectorOp h₁ hsa _).2]⟩
/-- Exact vacuum annihilation `Ĥ₀ |0⟩ = 0` (`Talalov_oct24.tex`, line 819). -/
@[simp, grind =] theorem freeVortexHamiltonian_vacuum (h₁ : H₁ →ₗ.[ℂ] H₁)
    (hsa : IsSelfAdjoint h₁) : freeVortexHamiltonian h₁ hsa
      ⟨vacuum, vacuum_mem_freeVortexHamiltonian_domain h₁ hsa⟩ = 0 :=
  lp.ext (funext fun n ↦ (lpDirectSum_apply (fun m ↦ dGammaSectorOp h₁ hsa m) _ n
    (vacuum_coord_mem_dGammaSectorOp h₁ hsa n).1).trans
    (vacuum_coord_mem_dGammaSectorOp h₁ hsa n).2)

/-- Unitary free evolution `U₀(t) = e^{(i / ℏ) Ĥ₀ t} = Γ(e^{(i / ℏ) ĥ₁ t})` (`lines 818, 823`). -/
def freeVortexEvolution (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) (ℏ t : ℝ) :
    SymFock H₁ ≃ₗᵢ[ℂ] SymFock H₁ := secondQuantUnitary (pvmUnitaryEquiv h₁ hsa (t / ℏ))
/-- Identification of `freeVortexEvolution` with the spectral unitary group of `Ĥ₀`. -/
theorem freeVortexEvolution_eq_pvmUnitaryGroup (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ t : ℝ) (Ψ : SymFock H₁) : freeVortexEvolution h₁ hsa ℏ t Ψ = SymmetricFock.pvmUnitaryGroup
      ((freeVortexHamiltonian h₁ hsa).spectralPVM (isSelfAdjoint_freeVortexHamiltonian h₁ hsa))
      (t / ℏ) Ψ := (pvmUnitaryGroup_dGamma_eq_secondQuantUnitary h₁ hsa (t / ℏ) Ψ).symm
@[simp, grind =] theorem freeVortexEvolution_zero (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ : ℝ) : freeVortexEvolution h₁ hsa ℏ 0 = LinearIsometryEquiv.refl ℂ (SymFock H₁) :=
  LinearIsometryEquiv.ext fun Ψ ↦ by rw [freeVortexEvolution_eq_pvmUnitaryGroup, zero_div]; simp
/-- Inverse unitary `U₀(t)⁻¹ = U₀(-t) = e^{-(i / ℏ) Ĥ₀ t}` (`line 818`). -/
theorem freeVortexEvolution_symm (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) (ℏ t : ℝ) :
    (freeVortexEvolution h₁ hsa ℏ t).symm = freeVortexEvolution h₁ hsa ℏ (-t) := by
  have hpvm : pvmUnitaryEquiv h₁ hsa (-t / ℏ) = (pvmUnitaryEquiv h₁ hsa (t / ℏ)).symm :=
    LinearIsometryEquiv.ext fun x ↦ (pvmUnitaryEquiv h₁ hsa (t / ℏ)).injective <| by
      rw [LinearIsometryEquiv.apply_symm_apply]; exact DFunLike.congr_fun (by
        rw [← ContinuousLinearMap.mul_def, ← map_mul, ← SymmetricFock.expISymbol_add,
          show t / ℏ + -t / ℏ = 0 by ring, SymmetricFock.expISymbol_zero, map_one,
          ContinuousLinearMap.one_def] :
        ((h₁.spectralPVM hsa).integral (SymmetricFock.expISymbol (t / ℏ))).comp
          ((h₁.spectralPVM hsa).integral (SymmetricFock.expISymbol (-t / ℏ))) = .id ℂ H₁) x
  rw [freeVortexEvolution, freeVortexEvolution, hpvm, secondQuantUnitary_symm]
@[simp, grind =] theorem freeVortexEvolution_vacuum (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ t : ℝ) : freeVortexEvolution h₁ hsa ℏ t vacuum = vacuum := secondQuantUnitary_vacuum _
@[simp, grind =] theorem freeVortexEvolution_expVec (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ t : ℝ) (f : H₁) : freeVortexEvolution h₁ hsa ℏ t (expVec f) =
      expVec (pvmUnitaryEquiv h₁ hsa (t / ℏ) f) := secondQuantUnitary_expVec _ f
@[simp, grind =] theorem freeVortexEvolution_coherentState (h₁ : H₁ →ₗ.[ℂ] H₁)
    (hsa : IsSelfAdjoint h₁) (ℏ t : ℝ) (f : H₁) :
    freeVortexEvolution h₁ hsa ℏ t (coherentState f) =
      coherentState (pvmUnitaryEquiv h₁ hsa (t / ℏ) f) := by
  rw [coherentState_def, coherentState_def, map_smul, freeVortexEvolution_expVec,
    LinearIsometryEquiv.norm_map]
/-- Free evolution of an `n`-vortex symmetric tensor power `sectorIncl n (symPow n f)`. -/
theorem freeVortexEvolution_sectorIncl_symPow (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ t : ℝ) (n : ℕ) (f : H₁) : freeVortexEvolution h₁ hsa ℏ t (sectorIncl n (symPow n f)) =
      sectorIncl n (symPow n (pvmUnitaryEquiv h₁ hsa (t / ℏ) f)) :=
  lp.ext (funext fun m ↦ by
    rw [freeVortexEvolution, secondQuantUnitary_apply]
    by_cases hmn : m = n
    · subst hmn; rw [sectorIncl_apply_same, sectorIncl_apply_same, symEquiv_symPow]
    · rw [sectorIncl_apply_of_ne hmn, sectorIncl_apply_of_ne hmn, map_zero])

/-- Single-mode spectral Hamiltonian `E_{m, ℓ, k} |v⟩⟨v| / ‖v‖²` on confined vortex space. -/
def confinedModeHamiltonian (R₀ R₁ : ℝ) (m ℓ k s M : ℕ) :
    SingleVortexSpace (PositionSpace R₀ R₁) M →ₗ.[ℂ] SingleVortexSpace (PositionSpace R₀ R₁) M :=
  let v := vortexPureState (cylindricalDirichletModeLp R₀ R₁ m ℓ k) (oscillatorKet s)
    (kelvinVacuum M)
  ((((cylindricalEigenSq R₀ R₁ m ℓ k / ‖v‖ ^ 2 : ℝ) : ℂ) •
    rankOne ℂ v v : _ →L[ℂ] _) : _ →ₗ[ℂ] _).toPMap ⊤
/-- Self-adjointness of `confinedModeHamiltonian R₀ R₁ m ℓ k s M`. -/
theorem isSelfAdjoint_confinedModeHamiltonian (R₀ R₁ : ℝ) (m ℓ k s M : ℕ) :
    IsSelfAdjoint (confinedModeHamiltonian R₀ R₁ m ℓ k s M) :=
  LinearPMap.isSelfAdjoint_toPMap_top <| ContinuousLinearMap.isSelfAdjoint_iff'.mpr <|
    ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ by
      simp only [ContinuousLinearMap.adjoint_inner_left, smul_apply, rankOne_apply,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]; rw [inner_conj_symm x]; ring
/-- Non-triviality `confinedModeHamiltonian ≠ 0` for `0 < R₀, R₁` and `1 ≤ m, k`. -/
theorem confinedModeHamiltonian_ne_zero {R₀ R₁ : ℝ} {m ℓ k : ℕ} (s M : ℕ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    confinedModeHamiltonian R₀ R₁ m ℓ k s M ≠ 0 := fun h0 ↦ by
  let v := vortexPureState (cylindricalDirichletModeLp R₀ R₁ m ℓ k) (oscillatorKet s)
    (kelvinVacuum M)
  have hv : v ≠ 0 := vortexPureState_cylindricalDirichletModeLp_ne_zero s M hR₀ hR₁ hm hk
  have hmem : (v, confinedModeHamiltonian R₀ R₁ m ℓ k s M ⟨v, Submodule.mem_top⟩) ∈
      (0 : SingleVortexSpace (PositionSpace R₀ R₁) M →ₗ.[ℂ] _).graph :=
    h0 ▸ (confinedModeHamiltonian R₀ R₁ m ℓ k s M).mem_graph ⟨v, Submodule.mem_top⟩
  obtain ⟨u, _, hu⟩ :=
    (LinearPMap.mem_graph_iff (0 : SingleVortexSpace (PositionSpace R₀ R₁) M →ₗ.[ℂ] _)).mp hmem
  have happ : (((cylindricalEigenSq R₀ R₁ m ℓ k / ‖v‖ ^ 2 : ℝ) : ℂ) • rankOne ℂ v v) v = 0 :=
    hu.symm.trans (LinearPMap.zero_apply u)
  rw [smul_apply, rankOne_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    smul_smul, show ((cylindricalEigenSq R₀ R₁ m ℓ k / ‖v‖ ^ 2 : ℝ) : ℂ) * ((‖v‖ : ℂ) ^ 2) =
      (cylindricalEigenSq R₀ R₁ m ℓ k : ℂ) by
      push_cast; exact div_mul_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr hv))), smul_eq_zero] at happ
  exact hv (happ.resolve_left
    (Complex.ofReal_ne_zero.mpr (cylindricalEigenSq_pos R₁ m ℓ hR₀ hk).ne'))
end FreeDynamics

/-! ## Part 2: Many-Body Reconnection Hamiltonian Series `\label{hat_U}` -/
section ReconnectionSeries
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
/-- Bounded coordinate projection `Ψ ↦ Ψ n` from `SymFock H₁` onto `SymSector H₁ n`. -/
def sectorProjCLM (n : ℕ) : SymFock H₁ →L[ℂ] SymSector H₁ n :=
  LinearMap.mkContinuous { toFun Ψ := Ψ n, map_add' _ _ := rfl, map_smul' _ _ := rfl } 1
    fun Ψ ↦ by change ‖Ψ n‖ ≤ 1 * ‖Ψ‖; rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) Ψ n
@[simp, grind =] theorem sectorProjCLM_apply (n : ℕ) (Ψ : SymFock H₁) :
    sectorProjCLM n Ψ = Ψ n := rfl
/-- Bounded sector-transition operator `n → m` (`Ψ ↦ sectorIncl m (T (Ψ n))`, `line 743`). -/
def sectorTransitionCLM (m n : ℕ) (T : SymSector H₁ n →L[ℂ] SymSector H₁ m) :
    SymFock H₁ →L[ℂ] SymFock H₁ :=
  (sectorIncl m).toContinuousLinearMap.comp (T.comp (sectorProjCLM n))
@[simp, grind =] theorem sectorTransitionCLM_apply (m n : ℕ)
    (T : SymSector H₁ n →L[ℂ] SymSector H₁ m) (Ψ : SymFock H₁) :
    sectorTransitionCLM m n T Ψ = sectorIncl m (T (Ψ n)) := rfl
@[simp, grind =] theorem norm_sectorTransitionCLM (m n : ℕ)
    (T : SymSector H₁ n →L[ℂ] SymSector H₁ m) : ‖sectorTransitionCLM m n T‖ = ‖T‖ :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun Ψ ↦ by
      rw [sectorTransitionCLM_apply, norm_sectorIncl]; exact (T.le_opNorm (Ψ n)).trans
        (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) Ψ n) (norm_nonneg T)))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ by
      simpa only [sectorTransitionCLM_apply, sectorIncl_apply_same, norm_sectorIncl] using
        (sectorTransitionCLM m n T).le_opNorm (sectorIncl n φ))
/-- Hilbert-space adjoint `(sectorTransitionCLM m n T)† = sectorTransitionCLM n m T†`. -/
theorem sectorTransitionCLM_adjoint (m n : ℕ) (T : SymSector H₁ n →L[ℂ] SymSector H₁ m) :
    (sectorTransitionCLM m n T).adjoint = sectorTransitionCLM n m T.adjoint :=
  ContinuousLinearMap.ext fun Ψ ↦ ext_inner_left ℂ fun Φ ↦ by
    simp only [ContinuousLinearMap.adjoint_inner_right, sectorTransitionCLM_apply,
      inner_sectorIncl_left, inner_sectorIncl_right]
/-- Any sector transition from `n ≥ 1` annihilates `vacuum`. -/
theorem sectorTransitionCLM_vacuum_of_pos (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (T : SymSector H₁ n →L[ℂ] SymSector H₁ m) : sectorTransitionCLM m n T vacuum = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [sectorTransitionCLM_apply, vacuum_succ, map_zero, map_zero]

/-- Bidirectional `m ↔ n` vortex reconnection term (`\label{hat_U}`, `lines 738, 742–743`). -/
def reconnectionTermCLM (m n : ℕ) (T_mn : SymSector H₁ n →L[ℂ] SymSector H₁ m)
    (T_nm : SymSector H₁ m →L[ℂ] SymSector H₁ n) : SymFock H₁ →L[ℂ] SymFock H₁ :=
  sectorTransitionCLM m n T_mn + sectorTransitionCLM n m T_nm
@[simp, grind =] theorem reconnectionTermCLM_apply (m n : ℕ)
    (T_mn : SymSector H₁ n →L[ℂ] SymSector H₁ m) (T_nm : SymSector H₁ m →L[ℂ] SymSector H₁ n)
    (Ψ : SymFock H₁) : reconnectionTermCLM m n T_mn T_nm Ψ =
      sectorIncl m (T_mn (Ψ n)) + sectorIncl n (T_nm (Ψ m)) := rfl
/-- Every `1 ≤ m, 1 ≤ n` reconnection term annihilates `|0⟩` (`lines 754–755`). -/
theorem reconnectionTermCLM_vacuum {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (T_mn : SymSector H₁ n →L[ℂ] SymSector H₁ m) (T_nm : SymSector H₁ m →L[ℂ] SymSector H₁ n) :
    reconnectionTermCLM m n T_mn T_nm vacuum = 0 := by
  rw [reconnectionTermCLM, add_apply, sectorTransitionCLM_vacuum_of_pos m hn T_mn,
    sectorTransitionCLM_vacuum_of_pos n hm T_nm, add_zero]
/-- Adjoint of `reconnectionTermCLM m n T_mn T_nm`. -/
theorem reconnectionTermCLM_adjoint (m n : ℕ)
    (T_mn : SymSector H₁ n →L[ℂ] SymSector H₁ m) (T_nm : SymSector H₁ m →L[ℂ] SymSector H₁ n) :
    (reconnectionTermCLM m n T_mn T_nm).adjoint =
      reconnectionTermCLM m n T_nm.adjoint T_mn.adjoint := by
  rw [reconnectionTermCLM, reconnectionTermCLM, map_add, sectorTransitionCLM_adjoint,
    sectorTransitionCLM_adjoint, add_comm]
/-- Symmetric `m ↔ n` reconnection `T_mn + T_mn†` is self-adjoint (`line 747`). -/
theorem isSelfAdjoint_reconnectionTermCLM_self (m n : ℕ)
    (T_mn : SymSector H₁ n →L[ℂ] SymSector H₁ m) :
    IsSelfAdjoint (reconnectionTermCLM m n T_mn T_mn.adjoint) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', reconnectionTermCLM_adjoint,
    ContinuousLinearMap.adjoint_adjoint]

/-- Many-body reconnection Hamiltonian `Û = ∑_{m, n = 1}^∞ ε_{m n} Û_{m ↔ n}` (`line 738`). -/
def reconnectionHamiltonian (ε : ℕ × ℕ → ℂ) (U : ℕ × ℕ → (SymFock H₁ →L[ℂ] SymFock H₁)) :
    SymFock H₁ →L[ℂ] SymFock H₁ := ∑' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2}, ε p.1 • U p.1
/-- Absolute operator-norm convergence of `\label{hat_U}` in `SymFock H₁ →L[ℂ] SymFock H₁`. -/
theorem summable_reconnectionHamiltonian {ε : ℕ × ℕ → ℂ}
    {U : ℕ × ℕ → (SymFock H₁ →L[ℂ] SymFock H₁)} (hsum : Summable (fun p ↦ ‖ε p‖ * ‖U p‖)) :
    Summable (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2} ↦ ε p.1 • U p.1) :=
  Summable.of_norm ((hsum.comp_injective Subtype.val_injective).congr fun p ↦
    (norm_smul (ε p.1) (U p.1)).symm)
/-- Operator-norm bound on `reconnectionHamiltonian ε U`. -/
theorem norm_reconnectionHamiltonian_le {ε : ℕ × ℕ → ℂ}
    {U : ℕ × ℕ → (SymFock H₁ →L[ℂ] SymFock H₁)} (hsum : Summable (fun p ↦ ‖ε p‖ * ‖U p‖)) :
    ‖reconnectionHamiltonian ε U‖ ≤
      ∑' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2}, ‖ε p.1‖ * ‖U p.1‖ :=
  (norm_tsum_le_tsum_norm ((hsum.comp_injective Subtype.val_injective).congr fun p ↦
    (norm_smul (ε p.1) (U p.1)).symm)).trans_eq (tsum_congr fun _ ↦ norm_smul _ _)
/-- Every standard `1 ≤ m, 1 ≤ n` reconnection series annihilates `|0⟩` (`lines 754–755`). -/
theorem reconnectionHamiltonian_vacuum {ε : ℕ × ℕ → ℂ}
    {U : ℕ × ℕ → (SymFock H₁ →L[ℂ] SymFock H₁)} (hsum : Summable (fun p ↦ ‖ε p‖ * ‖U p‖))
    (hvac : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → U (m, n) vacuum = 0) :
    reconnectionHamiltonian ε U vacuum = 0 := by
  have happ := ((ContinuousLinearMap.apply ℂ (SymFock H₁) vacuum).hasSum
    (summable_reconnectionHamiltonian hsum).hasSum).tsum_eq.symm
  change (ContinuousLinearMap.apply ℂ (SymFock H₁) vacuum) (reconnectionHamiltonian ε U) = 0
  rw [reconnectionHamiltonian, happ]
  simp_rw [show ∀ p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2}, (ContinuousLinearMap.apply ℂ (SymFock H₁)
    vacuum) (ε p.1 • U p.1) = 0 from fun p ↦ by simp [hvac p.1.1 p.1.2 p.2.1 p.2.2], tsum_zero]
/-- Standard `reconnectionTermCLM` series cannot create vortices from `|0⟩` (`lines 754–755`). -/
theorem reconnectionHamiltonian_reconnectionTermCLM_vacuum {ε : ℕ × ℕ → ℂ}
    (T_mn : ∀ m n : ℕ, SymSector H₁ n →L[ℂ] SymSector H₁ m)
    (T_nm : ∀ m n : ℕ, SymSector H₁ m →L[ℂ] SymSector H₁ n)
    (hsum : Summable (fun p : ℕ × ℕ ↦
      ‖ε p‖ * ‖reconnectionTermCLM p.1 p.2 (T_mn p.1 p.2) (T_nm p.1 p.2)‖)) :
    reconnectionHamiltonian ε (fun p ↦ reconnectionTermCLM p.1 p.2 (T_mn p.1 p.2) (T_nm p.1 p.2))
      vacuum = 0 :=
  reconnectionHamiltonian_vacuum hsum fun _ _ hm hn ↦ reconnectionTermCLM_vacuum hm hn _ _
/-- Hermiticity criterion for `\label{hat_U}` under `(m, n) ↔ (n, m)` adjoint symmetry. -/
theorem isSelfAdjoint_reconnectionHamiltonian {ε : ℕ × ℕ → ℂ}
    {U : ℕ × ℕ → (SymFock H₁ →L[ℂ] SymFock H₁)} (hsum : Summable (fun p ↦ ‖ε p‖ * ‖U p‖))
    (hε : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → star (ε (m, n)) = ε (n, m))
    (hU : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (U (m, n)).adjoint = U (n, m)) :
    IsSelfAdjoint (reconnectionHamiltonian ε U) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', reconnectionHamiltonian]
  have hadj : HasSum (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2} ↦ (ε p.1 • U p.1).adjoint)
      (∑' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2}, ε p.1 • U p.1).adjoint :=
    (summable_reconnectionHamiltonian hsum).hasSum.map
      ContinuousLinearMap.adjoint.toAddMonoidHom ContinuousLinearMap.adjoint.continuous
  let swapEquiv : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2} ≃ {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2} :=
    { toFun p := ⟨(p.1.2, p.1.1), ⟨p.2.2, p.2.1⟩⟩, invFun p := ⟨(p.1.2, p.1.1), ⟨p.2.2, p.2.1⟩⟩
      left_inv p := by ext <;> rfl, right_inv p := by ext <;> rfl }
  rw [← hadj.tsum_eq, ← swapEquiv.tsum_eq]; exact tsum_congr fun p ↦ by
    rw [ContinuousLinearMap.adjoint.map_smulₛₗ, ← RCLike.star_def,
      show (swapEquiv p).1 = (p.1.2, p.1.1) from rfl,
      hε p.1.2 p.1.1 p.2.2 p.2.1, hU p.1.2 p.1.1 p.2.2 p.2.1]
/-- Irreversible non-Hermitian `1 → 2` vortex-splitting witness `ε Û_{1 → 2}` (`line 748`). -/
theorem reconnectionTerm_one_to_two_not_isSelfAdjoint {ε : ℂ} (hε : ε ≠ 0) {v : H₁} (hv : v ≠ 0) :
    ¬ IsSelfAdjoint (ε • reconnectionTermCLM 2 1 (createSector 1 v) 0) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']; intro hsa
  have h1 := congrArg (fun A : SymFock H₁ →L[ℂ] SymFock H₁ ↦ A (sectorIncl 1 (symPow 1 v)) 2) hsa
  have hlhs : ((ε • reconnectionTermCLM 2 1 (createSector 1 v) 0).adjoint
      (sectorIncl 1 (symPow 1 v))) 2 = 0 := by
    rw [ContinuousLinearMap.adjoint.map_smulₛₗ, reconnectionTermCLM_adjoint, smul_apply,
      reconnectionTermCLM_apply]; simp [sectorIncl_apply_of_ne (by decide : (2 : ℕ) ≠ 1)]
  have hrhs : ((ε • reconnectionTermCLM 2 1 (createSector 1 v) 0)
      (sectorIncl 1 (symPow 1 v))) 2 = (ε * ((Real.sqrt 2 : ℝ) : ℂ)) • symPow 2 v := by
    rw [smul_apply, reconnectionTermCLM_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add,
      Pi.add_apply, zero_apply, map_zero, lp.coeFn_zero, Pi.zero_apply, add_zero,
      sectorIncl_apply_same, sectorIncl_apply_same, createSector_symPow_self, smul_smul]
    congr 2; norm_num
  rw [hlhs, hrhs] at h1; have hnorm := congrArg (‖·‖) h1.symm
  rw [norm_zero, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    norm_symPow] at hnorm
  linarith [mul_pos (mul_pos (norm_pos_iff.mpr hε) (by positivity : 0 < Real.sqrt 2))
    (pow_pos (norm_pos_iff.mpr hv) 2)]
end ReconnectionSeries

/-! ## Part 3: Random `0 ↔ 1` Hamiltonian, Interaction Evolution, and Erratum 10 -/
/-- Unit-circle constraint `|α_{⟨w⟩}| = 1` on random mode amplitudes (`lines 808–809`). -/
def IsUnitCircleProfile {ι : Type*} (α : ι → ℂ) : Prop := ∀ w : ι, ‖α w‖ = 1
@[simp, grind =] theorem isUnitCircleProfile_iff {ι : Type*} {α : ι → ℂ} :
    IsUnitCircleProfile α ↔ ∀ w : ι, ‖α w‖ = 1 := Iff.rfl
/-- Uniform phase rotation preserves `IsUnitCircleProfile`. -/
theorem IsUnitCircleProfile.phaseShift {ι : Type*} {α : ι → ℂ} (hα : IsUnitCircleProfile α)
    (θ : ℝ) : IsUnitCircleProfile (fun w ↦ Complex.exp (Complex.I * (θ : ℂ)) * α w) := fun w ↦ by
  rw [norm_mul, Complex.norm_exp, show (Complex.I * (θ : ℂ)).re = 0 by simp, Real.exp_zero,
    one_mul, hα w]

/-- Coordinatewise unit-circle phase profile `θ ↦ (e^{2π i θ_w})_{w : ι}` on `UnitAddTorus ι`
(`Talalov_oct24.tex`, lines 808–809, 833–837). -/
def torusPhaseProfile {ι : Type*} (θ : UnitAddTorus ι) : ι → ℂ :=
  fun w ↦ (AddCircle.toCircle (θ w) : ℂ)
/-- Unfolding formula for `torusPhaseProfile`. -/
lemma torusPhaseProfile_def {ι : Type*} (θ : UnitAddTorus ι) :
    torusPhaseProfile θ = fun w ↦ (AddCircle.toCircle (θ w) : ℂ) := rfl
@[simp, grind =] theorem torusPhaseProfile_apply {ι : Type*} (θ : UnitAddTorus ι) (w : ι) :
    torusPhaseProfile θ w = (AddCircle.toCircle (θ w) : ℂ) := rfl
/-- Every multi-mode torus phase profile satisfies `IsUnitCircleProfile`. -/
theorem isUnitCircleProfile_torusPhaseProfile {ι : Type*} (θ : UnitAddTorus ι) :
    IsUnitCircleProfile (torusPhaseProfile θ) := fun w ↦
  Circle.norm_coe (AddCircle.toCircle (θ w))

section ModeOperators
variable {ι H₁ : Type*} [Fintype ι] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
/-- Single-vortex source superposition `∑_w ᾱ_w e_w ∈ H₁` driving `\label{U_random}`. -/
def randomSourceVec (e : ι → H₁) (α : ι → ℂ) : H₁ := ∑ w : ι, star (α w) • e w
/-- Unfolding formula for `randomSourceVec`. -/
lemma randomSourceVec_def (e : ι → H₁) (α : ι → ℂ) :
    randomSourceVec e α = ∑ w : ι, star (α w) • e w := rfl
/-- Uniform phase shift `α_w ↦ e^{i θ} α_w` rotates `randomSourceVec` by `e^{-i θ}`. -/
theorem randomSourceVec_phaseShift (e : ι → H₁) (α : ι → ℂ) (θ : ℝ) :
    randomSourceVec e (fun w ↦ Complex.exp (Complex.I * (θ : ℂ)) * α w) =
      Complex.exp (-Complex.I * (θ : ℂ)) • randomSourceVec e α := by
  rw [randomSourceVec, randomSourceVec, Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by
    rw [star_mul', RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, mul_smul]
/-- Random `0 ↔ 1` creation-annihilation Hamiltonian `U_{0 ↔ 1} = (i ε) A(∑_w ᾱ_w e_w)`
(`\label{U_random}`, `Talalov_oct24.tex`, line 797). -/
def randomCreationHamiltonian (ε : ℝ) (e : ι → H₁) (α : ι → ℂ) :
    SymFock H₁ →ₗ.[ℂ] SymFock H₁ := (Complex.I * (ε : ℂ)) • antiFieldOp (randomSourceVec e α)
/-- Unfolding formula for `randomCreationHamiltonian`. -/
lemma randomCreationHamiltonian_def (ε : ℝ) (e : ι → H₁) (α : ι → ℂ) :
    randomCreationHamiltonian ε e α =
      (Complex.I * (ε : ℂ)) • antiFieldOp (randomSourceVec e α) := rfl
@[simp, grind =] theorem randomCreationHamiltonian_domain (ε : ℝ) (e : ι → H₁) (α : ι → ℂ) :
    (randomCreationHamiltonian ε e α).domain = (numberOpSqrt (H := H₁)).domain := rfl

private lemma field_vec_maps (Ψ : (numberOpSqrt (H := H₁)).domain) :
    (∃ L : H₁ →ₗ[ℂ] SymFock H₁, ∀ f : H₁, L f = createOp f Ψ) ∧
    (∃ L : H₁ →ₗ⋆[ℂ] SymFock H₁, ∀ f : H₁, L f = annihilOp f Ψ) :=
  ⟨⟨{ toFun f := createOp f Ψ
      map_add' _ _ := lp.ext (funext fun | 0 => by simp | _ + 1 => by simp [createSector_add_vec])
      map_smul' _ _ := lp.ext (funext fun
        | 0 => by simp | _ + 1 => by simp [createSector_smul_vec]) }, fun _ ↦ rfl⟩,
   ⟨{ toFun f := annihilOp f Ψ
      map_add' _ _ := lp.ext (funext fun _ ↦ by simp [annihilSector_add_vec])
      map_smul' _ _ := lp.ext (funext fun _ ↦ by simp [annihilSector_smul_vec]) }, fun _ ↦ rfl⟩⟩

/-- Mode expansion `U_{0 ↔ 1} Ψ = (i ε) • ∑_w (ᾱ_w a⁺(e_w) Ψ - α_w a(e_w) Ψ)` (`line 797`). -/
theorem randomCreationHamiltonian_apply (ε : ℝ) (e : ι → H₁) (α : ι → ℂ)
    (Ψ : (numberOpSqrt (H := H₁)).domain) :
    randomCreationHamiltonian ε e α Ψ = (Complex.I * (ε : ℂ)) •
      ∑ w : ι, (star (α w) • createOp (e w) Ψ - α w • annihilOp (e w) Ψ) := by
  obtain ⟨⟨Lcr, hLcr⟩, ⟨Lan, hLan⟩⟩ := field_vec_maps (H₁ := H₁) Ψ
  change (Complex.I * (ε : ℂ)) • antiFieldOp (randomSourceVec e α) Ψ = _
  rw [antiFieldOp_apply, ← hLcr, ← hLan, randomSourceVec, map_sum, map_sum,
    ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun w _ ↦ by
    rw [map_smul, hLcr, Lan.map_smulₛₗ, ← RCLike.star_def, star_star, hLan])
/-- Formal symmetry of `randomCreationHamiltonian` on `numberOpSqrt.domain`. -/
theorem randomCreationHamiltonian_isSymmetric (ε : ℝ) (e : ι → H₁) (α : ι → ℂ) :
    (randomCreationHamiltonian ε e α).IsFormalAdjoint (randomCreationHamiltonian ε e α) := by
  intro Ψ Φ; let Ψ' : (numberOpSqrt (H := H₁)).domain := Ψ
  let Φ' : (numberOpSqrt (H := H₁)).domain := Φ
  change ⟪(Complex.I * (ε : ℂ)) • antiFieldOp (randomSourceVec e α) Ψ', (Φ' : SymFock H₁)⟫_ℂ =
    ⟪(Ψ' : SymFock H₁), (Complex.I * (ε : ℂ)) • antiFieldOp (randomSourceVec e α) Φ'⟫_ℂ
  rw [inner_smul_left, inner_smul_right, inner_antiFieldOp_left (randomSourceVec e α) Ψ' Φ']
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
/-- Strong Weyl ODE derivative for the unitary group generated by `randomCreationHamiltonian`. -/
theorem hasDerivAt_weyl_randomCreationHamiltonian {ℏ : ℝ} (hℏ : ℏ ≠ 0) (ε : ℝ) (e : ι → H₁)
    (α : ι → ℂ) (Ψ : (numberOpSqrt (H := H₁)).domain) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ weylOp ((-(ε * t / ℏ) : ℂ) • randomSourceVec e α) (Ψ : SymFock H₁))
      ((Complex.I / (ℏ : ℂ)) • weylOp ((-(ε * t₀ / ℏ) : ℂ) • randomSourceVec e α)
        (randomCreationHamiltonian ε e α Ψ)) t₀ := by
  obtain ⟨⟨Lcr, hLcr⟩, ⟨Lan, hLan⟩⟩ := field_vec_maps (H₁ := H₁) Ψ
  let r : ℝ := -(ε / ℏ); let g : H₁ := (r : ℂ) • randomSourceVec e α
  have hlin : ∀ t : ℝ, ((t : ℂ) • g) = ((-(ε * t / ℏ) : ℂ) • randomSourceVec e α) := fun t ↦ by
    dsimp only [g, r]; rw [smul_smul]; congr 1; push_cast; ring
  have hd := hasDerivAt_weylOp_line g Ψ t₀; simp_rw [hlin] at hd; refine hd.congr_deriv ?_
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hgen : antiFieldOp g Ψ = (Complex.I / (ℏ : ℂ)) • randomCreationHamiltonian ε e α Ψ := by
    change antiFieldOp g Ψ =
      (Complex.I / (ℏ : ℂ)) • ((Complex.I * (ε : ℂ)) • antiFieldOp (randomSourceVec e α) Ψ)
    rw [antiFieldOp_apply, ← hLcr, ← hLan, map_smul, Lan.map_smulₛₗ, Complex.conj_ofReal, hLcr,
      hLan, ← smul_sub, ← antiFieldOp_apply, smul_smul]
    congr 1; dsimp only [r]; push_cast; field_simp [hℏC]; rw [Complex.I_sq]; ring
  rw [hgen, map_smul]
end ModeOperators

/-! ## Part 4: Interaction Evolution, Erratum 10, Poisson Law, and Density Operator `ρ̂(t)` -/
section EvolutionAndDensity
variable {ι H₁ : Type*} [Fintype ι] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁]
/-- Interaction-picture unitary displacement propagator `U₀(t) W(-(ε t / ℏ) f) U₀(t)⁻¹`
(`\label{evol_1}`, `Talalov_oct24.tex`, lines 815–818). -/
def interactionDisplacementUnitary (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (α : ι → ℂ) (t : ℝ) : SymFock H₁ ≃ₗᵢ[ℂ] SymFock H₁ :=
  (freeVortexEvolution h₁ hsa ℏ t).symm.trans
    ((weylOp ((-(ε * t / ℏ) : ℂ) • randomSourceVec e α)).trans (freeVortexEvolution h₁ hsa ℏ t))
@[simp, grind =] theorem interactionDisplacementUnitary_apply (h₁ : H₁ →ₗ.[ℂ] H₁)
    (hsa : IsSelfAdjoint h₁) (ℏ ε : ℝ) (e : ι → H₁) (α : ι → ℂ) (t : ℝ) (Ψ : SymFock H₁) :
    interactionDisplacementUnitary h₁ hsa ℏ ε e α t Ψ = freeVortexEvolution h₁ hsa ℏ t
      (weylOp ((-(ε * t / ℏ) : ℂ) • randomSourceVec e α)
        ((freeVortexEvolution h₁ hsa ℏ t).symm Ψ)) := rfl
/-- Exact interaction-picture state `|Ψ(t)⟩ = e^{(i / ℏ) V_{01} t} |0⟩`. -/
def vortexInteractionState (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (α : ι → ℂ) (t : ℝ) : SymFock H₁ :=
  interactionDisplacementUnitary h₁ hsa ℏ ε e α t vacuum
/-- Unfolding formula for `vortexInteractionState`. -/
lemma vortexInteractionState_def (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (α : ι → ℂ) (t : ℝ) :
    vortexInteractionState h₁ hsa ℏ ε e α t =
      interactionDisplacementUnitary h₁ hsa ℏ ε e α t vacuum := rfl
/-- Coherent-state reduction `|Ψ(t)⟩ = U₀(t) |-(ε t / ℏ) ∑_w ᾱ_w e_w⟩` using `Ĥ₀ |0⟩ = 0`. -/
theorem vortexInteractionState_eq_freeVortexEvolution_coherentState
    (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) (ℏ ε : ℝ) (e : ι → H₁) (α : ι → ℂ) (t : ℝ) :
    vortexInteractionState h₁ hsa ℏ ε e α t = freeVortexEvolution h₁ hsa ℏ t
      (coherentState ((-(ε * t / ℏ) : ℂ) • randomSourceVec e α)) := by
  rw [vortexInteractionState, interactionDisplacementUnitary_apply,
    freeVortexEvolution_symm, freeVortexEvolution_vacuum, weylOp_vacuum_eq_coherentState]
/-- Single-coherent-state form `|Ψ(t)⟩ = |e^{(i / ℏ) ĥ₁ t} (-(ε t / ℏ) ∑_w ᾱ_w e_w)⟩`. -/
theorem vortexInteractionState_eq_coherentState (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (α : ι → ℂ) (t : ℝ) :
    vortexInteractionState h₁ hsa ℏ ε e α t = coherentState
      (pvmUnitaryEquiv h₁ hsa (t / ℏ) ((-(ε * t / ℏ) : ℂ) • randomSourceVec e α)) := by
  rw [vortexInteractionState_eq_freeVortexEvolution_coherentState,
    freeVortexEvolution_coherentState]
@[simp, grind =] theorem vortexInteractionState_zero (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (α : ι → ℂ) : vortexInteractionState h₁ hsa ℏ ε e α 0 = vacuum := by
  rw [vortexInteractionState_eq_freeVortexEvolution_coherentState]; simp
@[simp, grind =] theorem norm_vortexInteractionState (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (α : ι → ℂ) (t : ℝ) :
    ‖vortexInteractionState h₁ hsa ℏ ε e α t‖ = 1 := by
  rw [vortexInteractionState_eq_coherentState, norm_coherentState]

/-- Paper's literal coherent state `e^{(i / ℏ) H₀ t} |t ∑_w α_w e_w⟩` (`\label{pure_st}`,
line 823), omitting `-(ε / ℏ)` and complex conjugation of `α_w`. -/
def paperInteractionState (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ : ℝ) (e : ι → H₁) (α : ι → ℂ) (t : ℝ) : SymFock H₁ :=
  freeVortexEvolution h₁ hsa ℏ t (coherentState ((t : ℂ) • ∑ w : ι, α w • e w))
/-- Unfolding formula for `paperInteractionState`. -/
lemma paperInteractionState_def (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ : ℝ) (e : ι → H₁) (α : ι → ℂ) (t : ℝ) :
    paperInteractionState h₁ hsa ℏ e α t =
      freeVortexEvolution h₁ hsa ℏ t (coherentState ((t : ℂ) • ∑ w : ι, α w • e w)) := rfl

omit [CompleteSpace H₁] in
private lemma norm_sq_sum_smul_orthonormal {e : ι → H₁} (he : Orthonormal ℂ e) (c : ι → ℂ) :
    ‖∑ w : ι, c w • e w‖ ^ 2 = ∑ w : ι, ‖c w‖ ^ 2 := by
  classical
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ w : ι, c w • e w)
  rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, inner_sum] at h
  refine Complex.ofReal_injective (h.symm.trans ?_)
  push_cast; refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [sum_inner, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Complex.mul_conj']

omit [CompleteSpace H₁] in
/-- Phase-independent squared norm `‖randomSourceVec e α‖² = |ι|` for orthonormal `e`. -/
theorem norm_sq_randomSourceVec {e : ι → H₁} (he : Orthonormal ℂ e)
    {α : ι → ℂ} (hα : IsUnitCircleProfile α) :
    ‖randomSourceVec e α‖ ^ 2 = (Fintype.card ι : ℝ) := by
  rw [randomSourceVec, norm_sq_sum_smul_orthonormal he]; simp [hα _]

/-- **Erratum 10 (`\label{pure_st}` line 823 vs `\label{U_random}` line 797 & `\label{evol_1}`
line 815)**: for non-empty orthonormal `e`, unit-circle `α`, `t ≠ 0`, `ℏ ≠ 0`, and `|ε / ℏ| ≠ 1`,
`vortexInteractionState` differs from `paperInteractionState`. -/
theorem vortexInteractionState_ne_paperInteractionState [Nonempty ι]
    (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    {ℏ ε t : ℝ} (ht : t ≠ 0) (hℏ : ℏ ≠ 0) (hεℏ : |ε / ℏ| ≠ 1)
    {e : ι → H₁} (he : Orthonormal ℂ e) {α : ι → ℂ} (hα : IsUnitCircleProfile α) :
    vortexInteractionState h₁ hsa ℏ ε e α t ≠ paperInteractionState h₁ hsa ℏ e α t := by
  intro heq; have hinn := congrArg (fun Ψ ↦ (⟪vacuum, Ψ⟫_ℂ).re) heq
  have hvac : ∀ v : H₁, (⟪vacuum, freeVortexEvolution h₁ hsa ℏ t (coherentState v)⟫_ℂ).re =
      Real.exp (-‖v‖ ^ 2 / 2) := fun v ↦ by
    conv_lhs => rw [← freeVortexEvolution_vacuum h₁ hsa ℏ t]
    rw [LinearIsometryEquiv.inner_map_map, ← coherentState_zero, inner_coherentState,
      norm_zero, inner_zero_left, add_zero,
      show (-((0 ^ 2 + ‖v‖ ^ 2 : ℝ) : ℂ) / 2 : ℂ) = ((-‖v‖ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_ofReal_re]
  rw [vortexInteractionState_eq_freeVortexEvolution_coherentState, paperInteractionState,
    hvac, hvac] at hinn
  have hsq := Real.exp_injective hinn
  have hn1 : ‖(-(ε * t / ℏ) : ℂ) • randomSourceVec e α‖ ^ 2 =
      ((ε / ℏ) * t) ^ 2 * (Fintype.card ι : ℝ) := by
    rw [show (-(↑ε * ↑t / ↑ℏ) : ℂ) = ((-((ε / ℏ) * t) : ℝ) : ℂ) by push_cast; field_simp [hℏ],
      norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg, sq_abs,
      norm_sq_randomSourceVec he hα]
  have hn2 : ‖(t : ℂ) • ∑ w : ι, α w • e w‖ ^ 2 = t ^ 2 * (Fintype.card ι : ℝ) := by
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_sq_sum_smul_orthonormal he]; simp [hα _]
  rw [hn1, hn2] at hsq
  have hprod : ((ε / ℏ) ^ 2 - 1) * (t ^ 2 * (Fintype.card ι : ℝ)) = 0 := by
    linear_combination -2 * hsq
  have hne_rhs : t ^ 2 * (Fintype.card ι : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ht) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hratio : (ε / ℏ) ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne_rhs)
  have habs_ne : |ε / ℏ| ≠ -1 := fun h ↦ by
    have h0 := abs_nonneg (ε / ℏ); rw [h] at h0; norm_num at h0
  exact hεℏ ((sq_eq_one_iff.mp (by rwa [← sq_abs] at hratio)).resolve_right habs_ne)

/-- Mean vortex occupation number `μ(t) = N (ε t / ℏ)²` across Fock sectors. -/
def meanVortexNumber (N : ℕ) (ε t ℏ : ℝ) : ℝ := (N : ℝ) * (ε * t / ℏ) ^ 2
/-- Unfolding formula for `meanVortexNumber`. -/
lemma meanVortexNumber_def (N : ℕ) (ε t ℏ : ℝ) :
    meanVortexNumber N ε t ℏ = (N : ℝ) * (ε * t / ℏ) ^ 2 := rfl
/-- Non-negativity of `meanVortexNumber N ε t ℏ`. -/
theorem meanVortexNumber_nonneg (N : ℕ) (ε t ℏ : ℝ) : 0 ≤ meanVortexNumber N ε t ℏ := by
  rw [meanVortexNumber]; positivity
/-- Strict positivity `0 < meanVortexNumber N ε t ℏ` for `0 < N` and `ε, t, ℏ ≠ 0`. -/
theorem meanVortexNumber_pos {N : ℕ} (hN : 0 < N) {ε t ℏ : ℝ}
    (hε : ε ≠ 0) (ht : t ≠ 0) (hℏ : ℏ ≠ 0) : 0 < meanVortexNumber N ε t ℏ := by
  rw [meanVortexNumber]; exact mul_pos (Nat.cast_pos.mpr hN)
    ((pow_pos (abs_pos.mpr (div_ne_zero (mul_ne_zero hε ht) hℏ)) 2).trans_eq (sq_abs _))

omit [CompleteSpace H₁] in
private lemma norm_sq_scaled_randomSourceVec (ℏ ε t : ℝ) {e : ι → H₁} (he : Orthonormal ℂ e)
    {α : ι → ℂ} (hα : IsUnitCircleProfile α) :
    ‖(-(ε * t / ℏ) : ℂ) • randomSourceVec e α‖ ^ 2 =
      meanVortexNumber (Fintype.card ι) ε t ℏ := by
  rw [show (-(↑ε * ↑t / ↑ℏ) : ℂ) = ((-(ε * t / ℏ) : ℝ) : ℂ) by push_cast; ring, norm_smul,
    mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg, sq_abs,
    norm_sq_randomSourceVec he hα, meanVortexNumber, mul_comm]

/-- Exact Poisson `n`-vortex sector occupation probability (`lines 825–832`). -/
theorem norm_sq_vortexInteractionState_sector (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε t : ℝ) {e : ι → H₁} (he : Orthonormal ℂ e)
    {α : ι → ℂ} (hα : IsUnitCircleProfile α) (n : ℕ) :
    ‖vortexInteractionState h₁ hsa ℏ ε e α t n‖ ^ 2 =
      Real.exp (-meanVortexNumber (Fintype.card ι) ε t ℏ) *
        meanVortexNumber (Fintype.card ι) ε t ℏ ^ n / (n.factorial : ℝ) := by
  have hcoh : ∀ u : H₁, ‖coherentState u n‖ ^ 2 =
      Real.exp (-‖u‖ ^ 2) * (‖u‖ ^ 2) ^ n / (n.factorial : ℝ) := fun u ↦ by
    rw [coherentState_def, lp.coeFn_smul, Pi.smul_apply, expVec_apply, norm_smul, norm_smul,
      mul_pow, mul_pow, norm_symPow, Complex.norm_exp,
      show (-((‖u‖ ^ 2 : ℝ) : ℂ) / 2 : ℂ) = ((-‖u‖ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re, show Real.exp (-‖u‖ ^ 2 / 2) ^ 2 = Real.exp (-‖u‖ ^ 2) by
        rw [sq, ← Real.exp_add]; ring_nf,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _),
      show (‖u‖ ^ n) ^ 2 = (‖u‖ ^ 2) ^ n by rw [← pow_mul, mul_comm, pow_mul]]; ring
  rw [vortexInteractionState_eq_coherentState, hcoh, LinearIsometryEquiv.norm_map,
    norm_sq_scaled_randomSourceVec ℏ ε t he hα]
/-- Sector occupation probability equals `(ProbabilityTheory.poissonMeasure ...).real {n}`. -/
theorem norm_sq_vortexInteractionState_sector_eq_poissonMeasure
    (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) (ℏ ε t : ℝ) {e : ι → H₁} (he : Orthonormal ℂ e)
    {α : ι → ℂ} (hα : IsUnitCircleProfile α) (n : ℕ) :
    ‖vortexInteractionState h₁ hsa ℏ ε e α t n‖ ^ 2 =
      (poissonMeasure (Real.toNNReal (meanVortexNumber (Fintype.card ι) ε t ℏ))).real {n} := by
  rw [norm_sq_vortexInteractionState_sector h₁ hsa ℏ ε t he hα n, poissonMeasure_real_singleton,
    Real.coe_toNNReal _ (meanVortexNumber_nonneg (Fintype.card ι) ε t ℏ)]
/-- Exact overlap onto every single-vortex spatio-temporal scale state (`lines 828–832`). -/
theorem inner_sectorIncl_one_vortexInteractionState
    (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) (ℏ ε t : ℝ) {e : ι → H₁} (he : Orthonormal ℂ e)
    {α : ι → ℂ} (hα : IsUnitCircleProfile α) (w : ι) :
    ⟪sectorIncl 1 (symPow 1 (pvmUnitaryEquiv h₁ hsa (t / ℏ) (e w))),
      vortexInteractionState h₁ hsa ℏ ε e α t⟫_ℂ =
      ((Real.exp (-meanVortexNumber (Fintype.card ι) ε t ℏ / 2) : ℝ) : ℂ) *
        (-(ε * t / ℏ) : ℂ) * star (α w) := by
  classical
  rw [← freeVortexEvolution_sectorIncl_symPow,
    vortexInteractionState_eq_freeVortexEvolution_coherentState,
    LinearIsometryEquiv.inner_map_map, inner_sectorIncl_left, coherentState_def,
    lp.coeFn_smul, Pi.smul_apply, expVec_apply, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
    inv_one, Complex.ofReal_one, one_smul, inner_smul_right, inner_symPow, pow_one,
    norm_sq_scaled_randomSourceVec ℏ ε t he hα,
    show (-((meanVortexNumber (Fintype.card ι) ε t ℏ : ℝ) : ℂ) / 2 : ℂ) =
      ((-meanVortexNumber (Fintype.card ι) ε t ℏ / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_exp, inner_smul_right, randomSourceVec, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp he, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]
/-- Non-zero projection onto every single-vortex scale state for `ε, t, ℏ ≠ 0` (`line 832`). -/
theorem inner_sectorIncl_one_vortexInteractionState_ne_zero
    (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    {ℏ ε t : ℝ} (hε : ε ≠ 0) (ht : t ≠ 0) (hℏ : ℏ ≠ 0)
    {e : ι → H₁} (he : Orthonormal ℂ e) {α : ι → ℂ} (hα : IsUnitCircleProfile α) (w : ι) :
    ⟪sectorIncl 1 (symPow 1 (pvmUnitaryEquiv h₁ hsa (t / ℏ) (e w))),
      vortexInteractionState h₁ hsa ℏ ε e α t⟫_ℂ ≠ 0 := by
  rw [inner_sectorIncl_one_vortexInteractionState h₁ hsa ℏ ε t he hα w,
    show (-(↑ε * ↑t / ↑ℏ) : ℂ) = ((-(ε * t / ℏ) : ℝ) : ℂ) by push_cast; ring]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hε ht) hℏ))))
    (star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hα w]; exact one_ne_zero)))

private lemma continuous_torusVortexState (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (t : ℝ) :
    Continuous (fun θ : UnitAddTorus ι ↦
      vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t) := by
  have hcoh : Continuous (coherentState (H := H₁)) := by
    rw [show (coherentState : H₁ → SymFock H₁) =
      fun f ↦ Complex.exp (-((‖f‖ ^ 2 : ℝ) : ℂ) / 2) • expVec f from funext coherentState_def]
    exact (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).neg).div_const (2 : ℂ))).smul
      (continuous_expVec (H := H₁))
  have htoCircle : Continuous (AddCircle.toCircle : UnitAddCircle → Circle) :=
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).continuous.congr
      fun x ↦ AddCircle.homeomorphCircle_apply one_ne_zero x
  have hsrc : Continuous (fun θ : UnitAddTorus ι ↦ randomSourceVec e (torusPhaseProfile θ)) := by
    classical
    have hsum : ∀ s : Finset ι, Continuous (fun θ : UnitAddTorus ι ↦
        ∑ w ∈ s, star (torusPhaseProfile θ w) • e w) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert w s hw ih =>
        simp_rw [Finset.sum_insert hw]
        exact (((continuous_star.comp (continuous_subtype_val.comp
          (htoCircle.comp (continuous_apply w)))).smul continuous_const).add ih)
    exact hsum Finset.univ
  have heq : (fun θ : UnitAddTorus ι ↦
        vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t) =
      fun θ ↦ coherentState (pvmUnitaryEquiv h₁ hsa (t / ℏ)
        ((-(ε * t / ℏ) : ℂ) • randomSourceVec e (torusPhaseProfile θ))) :=
    funext fun θ ↦ vortexInteractionState_eq_coherentState h₁ hsa ℏ ε e (torusPhaseProfile θ) t
  rw [heq]
  exact hcoh.comp ((pvmUnitaryEquiv h₁ hsa (t / ℏ)).continuous.comp (continuous_const.smul hsrc))

private lemma continuous_torusPhaseRankOne (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (t : ℝ) :
    Continuous (fun θ : UnitAddTorus ι ↦ traceClassRankOne
      (vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t)
      (vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t)) := by
  let Ψ : UnitAddTorus ι → SymFock H₁ :=
    fun θ ↦ vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t
  have hΨ : Continuous Ψ := continuous_torusVortexState h₁ hsa ℏ ε e t
  refine continuous_iff_continuousAt.mpr fun θ₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h0 : Tendsto (fun θ : UnitAddTorus ι ↦ 2 * ‖Ψ θ - Ψ θ₀‖) (𝓝 θ₀) (𝓝 0) := by
    simpa [sub_self] using
      (((hΨ.tendsto θ₀).sub (tendsto_const_nhds (x := Ψ θ₀))).norm).const_mul (2 : ℝ)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun θ ↦ ?_) h0
  have hsub : traceClassRankOne (Ψ θ) (Ψ θ) - traceClassRankOne (Ψ θ₀) (Ψ θ₀) =
      traceClassRankOne (Ψ θ - Ψ θ₀) (Ψ θ) + traceClassRankOne (Ψ θ₀) (Ψ θ - Ψ θ₀) :=
    OperatorGauge.Carrier.ext (ContinuousLinearMap.ext fun x ↦ by
      rw [OperatorGauge.Carrier.toContinuousLinearMap_sub,
        OperatorGauge.Carrier.toContinuousLinearMap_add]
      simp only [sub_apply, add_apply, toContinuousLinearMap_traceClassRankOne, rankOne_apply,
        inner_sub_left, sub_smul, smul_sub]; abel)
  change ‖traceClassRankOne (Ψ θ) (Ψ θ) - traceClassRankOne (Ψ θ₀) (Ψ θ₀)‖ ≤ _
  rw [hsub]; refine (norm_add_le _ _).trans ?_
  simp only [norm_traceClassRankOne, Ψ, norm_vortexInteractionState]; linarith

/-- Bochner integrability of `θ ↦ |Ψ(t; torusPhaseProfile θ)⟩⟨Ψ(t; torusPhaseProfile θ)|`
with respect to the Haar probability measure on `UnitAddTorus ι`. -/
theorem integrable_torusPhaseRankOne (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (t : ℝ) :
    Integrable (fun θ : UnitAddTorus ι ↦ traceClassRankOne
      (vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t)
      (vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t)) volume :=
  (continuous_torusPhaseRankOne h₁ hsa ℏ ε e t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Multi-mode `(S¹)^ι` Haar-averaged trace-class density operator
`ρ̂(t) = ∫_{θ ∈ (S¹)^ι} |Ψ(t; α(θ))⟩⟨Ψ(t; α(θ))| dθ` (`lines 808–809, 833–837`). -/
def uniformPhaseDensityOp (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (t : ℝ) : TraceClassEnd (SymFock H₁) :=
  ∫ θ : UnitAddTorus ι, traceClassRankOne
    (vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t)
    (vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t)
/-- Unfolding formula for `uniformPhaseDensityOp`. -/
lemma uniformPhaseDensityOp_def (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (t : ℝ) :
    uniformPhaseDensityOp h₁ hsa ℏ ε e t =
      ∫ θ : UnitAddTorus ι, traceClassRankOne
        (vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t)
        (vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t) := rfl

/-- Matrix-element integral representation of `uniformPhaseDensityOp` over `UnitAddTorus ι`. -/
theorem inner_uniformPhaseDensityOp (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (t : ℝ) (Φ Χ : SymFock H₁) :
    ⟪Φ, (uniformPhaseDensityOp h₁ hsa ℏ ε e t).toContinuousLinearMap Χ⟫_ℂ =
      ∫ θ : UnitAddTorus ι,
        ⟪Φ, vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t⟫_ℂ *
          ⟪vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t, Χ⟫_ℂ := by
  let f : UnitAddTorus ι → TraceClassEnd (SymFock H₁) := fun θ ↦ traceClassRankOne
    (vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t)
    (vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t)
  have hf : Integrable f volume := integrable_torusPhaseRankOne h₁ hsa ℏ ε e t
  let toCLM : TraceClassEnd (SymFock H₁) →L[ℝ] (SymFock H₁ →L[ℂ] SymFock H₁) :=
    (OperatorGauge.Carrier.toContinuousLinearMapL _).restrictScalars ℝ
  let evalΦΧ : (SymFock H₁ →L[ℂ] SymFock H₁) →L[ℝ] ℂ :=
    ((innerSL ℂ Φ).restrictScalars ℝ).comp
      ((ContinuousLinearMap.apply ℂ (SymFock H₁) Χ).restrictScalars ℝ)
  have hstep : ⟪Φ, (∫ θ : UnitAddTorus ι, f θ).toContinuousLinearMap Χ⟫_ℂ =
      ∫ θ : UnitAddTorus ι, ⟪Φ, (f θ).toContinuousLinearMap Χ⟫_ℂ := by
    have hraw := (congrArg evalΦΧ (toCLM.integral_comp_comm hf).symm).trans
      (evalΦΧ.integral_comp_comm (toCLM.integrable_comp hf)).symm
    simpa [evalΦΧ, toCLM, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using hraw
  rw [uniformPhaseDensityOp_def]
  refine hstep.trans (integral_congr_ae (Eventually.of_forall fun θ ↦ ?_))
  simp only [f, toContinuousLinearMap_traceClassRankOne, rankOne_apply, inner_smul_right,
    mul_comm]

/-- Self-adjointness `(ρ̂(t))† = ρ̂(t)` in `TraceClassEnd (SymFock H₁)`. -/
@[simp, grind =] theorem traceClassAdjointLIE_uniformPhaseDensityOp
    (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) (ℏ ε : ℝ) (e : ι → H₁) (t : ℝ) :
    traceClassAdjointLIE (uniformPhaseDensityOp h₁ hsa ℏ ε e t) =
      uniformPhaseDensityOp h₁ hsa ℏ ε e t :=
  OperatorGauge.Carrier.ext <| ContinuousLinearMap.ext fun Χ ↦ ext_inner_left ℂ fun Φ ↦ by
    rw [toContinuousLinearMap_traceClassAdjointLIE, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm _ Χ, inner_uniformPhaseDensityOp, inner_uniformPhaseDensityOp]
    have hΨ := continuous_torusVortexState h₁ hsa ℏ ε e t
    have hint : Integrable (fun θ : UnitAddTorus ι ↦
        ⟪Χ, vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t⟫_ℂ *
          ⟪vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t, Φ⟫_ℂ) volume :=
      ((continuous_const.inner hΨ).mul
        (hΨ.inner continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hconj := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint).symm
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj
    rw [hconj]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      simp only [map_mul, inner_conj_symm, mul_comm])

/-- Positivity `0 ≤ Re ⟪Φ, ρ̂(t) Φ⟫_ℂ` of `uniformPhaseDensityOp`. -/
theorem re_inner_uniformPhaseDensityOp_nonneg (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) (t : ℝ) (Φ : SymFock H₁) :
    0 ≤ (⟪Φ, (uniformPhaseDensityOp h₁ hsa ℏ ε e t).toContinuousLinearMap Φ⟫_ℂ).re := by
  rw [inner_uniformPhaseDensityOp]
  let g : UnitAddTorus ι → ℝ := fun θ ↦
    ‖⟪Φ, vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t⟫_ℂ‖ ^ 2
  have hg : Integrable g volume :=
    (((continuous_const.inner (continuous_torusVortexState h₁ hsa ℏ ε e t)).norm).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_eq : (∫ θ : UnitAddTorus ι,
        ⟪Φ, vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t⟫_ℂ *
          ⟪vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t, Φ⟫_ℂ) =
      ((∫ θ : UnitAddTorus ι, g θ : ℝ) : ℂ) :=
    (integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only [Complex.ofRealCLM_apply, g]
      rw [← inner_conj_symm _ Φ, Complex.mul_conj', Complex.ofReal_pow])).trans
      (Complex.ofRealCLM.integral_comp_comm hg)
  rw [hg_eq, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Unit trace normalization `tr(ρ̂(t)) = 1` of `uniformPhaseDensityOp`. -/
@[grind =] theorem traceClassTraceCLM_uniformPhaseDensityOp
    (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) (ℏ ε : ℝ) (e : ι → H₁) (t : ℝ) :
    traceClassTraceCLM ℂ (SymFock H₁) (uniformPhaseDensityOp h₁ hsa ℏ ε e t) = 1 := by
  have hint := ((traceClassTraceCLM ℂ (SymFock H₁)).restrictScalars ℝ).integral_comp_comm
    (integrable_torusPhaseRankOne h₁ hsa ℏ ε e t)
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hint
  rw [uniformPhaseDensityOp_def, ← hint]
  have h1 : ∀ θ : UnitAddTorus ι, traceClassTraceCLM ℂ (SymFock H₁) (traceClassRankOne
      (vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t)
      (vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t)) = 1 := fun θ ↦ by
    rw [traceClassTraceCLM_traceClassRankOne, inner_self_eq_norm_sq_to_K,
      norm_vortexInteractionState]; simp
  simp_rw [h1]
  simp [integral_const]

/-- Operator trace `(ρ̂(t)).toContinuousLinearMap.operatorTrace = 1` (`simp`-normal form). -/
@[simp, grind =] theorem operatorTrace_uniformPhaseDensityOp
    (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) (ℏ ε : ℝ) (e : ι → H₁) (t : ℝ) :
    (uniformPhaseDensityOp h₁ hsa ℏ ε e t).toContinuousLinearMap.operatorTrace = 1 := by
  simpa only [traceClassTraceCLM_apply] using
    traceClassTraceCLM_uniformPhaseDensityOp h₁ hsa ℏ ε e t

/-- At `t = 0`, `uniformPhaseDensityOp` is the pure vacuum projector `|0⟩⟨0|`. -/
@[simp, grind =] theorem uniformPhaseDensityOp_zero (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε : ℝ) (e : ι → H₁) :
    uniformPhaseDensityOp h₁ hsa ℏ ε e 0 = traceClassRankOne vacuum vacuum := by
  rw [uniformPhaseDensityOp_def]
  simp [vortexInteractionState_zero, integral_const]

/-- Multi-mode phase averaging kills off-diagonal Fock-number coherences (`m ≠ n`,
`Talalov_oct24.tex`, lines 834–836). -/
theorem inner_sectorIncl_uniformPhaseDensityOp_of_ne
    (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) (ℏ ε : ℝ) (e : ι → H₁) (t : ℝ)
    {m n : ℕ} (hmn : m ≠ n) (φ : SymSector H₁ m) (ψ : SymSector H₁ n) :
    ⟪sectorIncl m φ,
      (uniformPhaseDensityOp h₁ hsa ℏ ε e t).toContinuousLinearMap (sectorIncl n ψ)⟫_ℂ = 0 := by
  rw [inner_uniformPhaseDensityOp]
  let d : ℤ := (n : ℤ) - (m : ℤ)
  have hd : d ≠ 0 := by dsimp only [d]; omega
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  let r₀ : ℝ := 1 / (2 * (d : ℝ)); let φ₀ : UnitAddCircle := (r₀ : UnitAddCircle)
  let δ : UnitAddTorus ι := fun _ ↦ φ₀; let ζ : Circle := AddCircle.toCircle φ₀
  have hζ_star : ∀ c : Circle, star (c : ℂ) = ((c⁻¹ : Circle) : ℂ) := fun c ↦ by
    rw [RCLike.star_def, Circle.coe_inv_eq_conj]
  let g : UnitAddTorus ι → ℂ := fun θ ↦
    ⟪sectorIncl m φ, vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t⟫_ℂ *
      ⟪vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t, sectorIncl n ψ⟫_ℂ
  have hζ_pow : ζ ^ d = -1 := by
    rw [← AddCircle.toCircle_zsmul]
    have hzsmul : d • φ₀ = (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) := by
      have hmk := (map_zsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) d r₀).symm
      exact hmk.trans (congrArg _ (by dsimp only [r₀]; rw [zsmul_eq_mul]; field_simp [hdR]))
    rw [hzsmul, AddCircle.toCircle_half_period one_ne_zero]
  have hg_shift : ∀ θ : UnitAddTorus ι, g (θ + δ) = -g θ := fun θ ↦ by
    have hsrc : randomSourceVec e (torusPhaseProfile (θ + δ)) =
        ((ζ⁻¹ : Circle) : ℂ) • randomSourceVec e (torusPhaseProfile θ) := by
      rw [randomSourceVec_def, randomSourceVec_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [torusPhaseProfile_apply, torusPhaseProfile_apply, Pi.add_apply,
        AddCircle.toCircle_add, Circle.coe_mul, star_mul', hζ_star ζ, mul_comm, mul_smul]
    let u : UnitAddTorus ι → H₁ := fun τ ↦
      pvmUnitaryEquiv h₁ hsa (t / ℏ)
        ((-(ε * t / ℏ) : ℂ) • randomSourceVec e (torusPhaseProfile τ))
    have hu : u (θ + δ) = ((ζ⁻¹ : Circle) : ℂ) • u θ := by
      dsimp only [u]; rw [hsrc, smul_comm (-(ε * t / ℏ) : ℂ), map_smul]
    have hsec : ∀ k : ℕ, coherentState (u (θ + δ)) k =
        (((ζ ^ (-(k : ℤ)) : Circle) : ℂ)) • coherentState (u θ) k := fun k ↦ by
      have hpow : (((ζ⁻¹ : Circle) : ℂ) ^ k) = (((ζ ^ (-(k : ℤ)) : Circle) : ℂ)) := by
        rw [← Circle.coe_pow]
        exact congrArg (fun c : Circle ↦ (c : ℂ)) (by rw [inv_pow, ← zpow_natCast, ← zpow_neg])
      rw [hu, coherentState_def, coherentState_def,
        show ‖((ζ⁻¹ : Circle) : ℂ) • u θ‖ = ‖u θ‖ by rw [norm_smul, Circle.norm_coe, one_mul],
        lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, expVec_apply, expVec_apply,
        symPow_smul, hpow]
      simp only [smul_smul]; congr 1; ring
    dsimp only [g]
    simp only [vortexInteractionState_eq_coherentState, inner_sectorIncl_left,
      inner_sectorIncl_right]
    change ⟪φ, coherentState (u (θ + δ)) m⟫_ℂ * ⟪coherentState (u (θ + δ)) n, ψ⟫_ℂ =
      -(⟪φ, coherentState (u θ) m⟫_ℂ * ⟪coherentState (u θ) n, ψ⟫_ℂ)
    rw [hsec m, hsec n, inner_smul_right, inner_smul_left, ← RCLike.star_def, hζ_star]
    have hmul :
        (((ζ ^ (-(m : ℤ)) : Circle) : ℂ)) * ((((ζ ^ (-(n : ℤ)))⁻¹ : Circle) : ℂ)) = -1 := by
      rw [← Circle.coe_mul, ← Circle.coe_one, ← Circle.coe_neg]
      refine congrArg (fun c : Circle ↦ (c : ℂ)) ?_
      rw [← zpow_neg, neg_neg, ← zpow_add,
        show -(m : ℤ) + (n : ℤ) = d by dsimp only [d]; omega, hζ_pow]
    linear_combination (⟪φ, coherentState (u θ) m⟫_ℂ * ⟪coherentState (u θ) n, ψ⟫_ℂ) * hmul
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus ι))) g δ
  simp_rw [hg_shift] at hshift; rw [integral_neg] at hshift
  have htwo : (2 : ℂ) * ∫ θ : UnitAddTorus ι, g θ = 0 := by linear_combination -hshift
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Inter-scale decoherence and Poisson diagonal weights in the 1-vortex sector: independent
torus phase averaging annihilates all `w₁ ≠ w₂` coherences while giving each mode `w` positive
weight `e^{-μ(t)} (ε t / ℏ)²` (`Talalov_oct24.tex`, lines 828–836). -/
theorem inner_oneVortexScale_uniformPhaseDensityOp [DecidableEq ι]
    (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) (ℏ ε t : ℝ)
    {e : ι → H₁} (he : Orthonormal ℂ e) (w₁ w₂ : ι) :
    ⟪sectorIncl 1 (symPow 1 (pvmUnitaryEquiv h₁ hsa (t / ℏ) (e w₁))),
      (uniformPhaseDensityOp h₁ hsa ℏ ε e t).toContinuousLinearMap
        (sectorIncl 1 (symPow 1 (pvmUnitaryEquiv h₁ hsa (t / ℏ) (e w₂))))⟫_ℂ =
      if w₁ = w₂ then
        ((Real.exp (-meanVortexNumber (Fintype.card ι) ε t ℏ) *
          (ε * t / ℏ) ^ 2 : ℝ) : ℂ)
      else 0 := by
  rw [inner_uniformPhaseDensityOp]
  let μ := meanVortexNumber (Fintype.card ι) ε t ℏ
  let cR : ℝ := Real.exp (-μ) * (ε * t / ℏ) ^ 2
  let g : UnitAddTorus ι → ℂ := fun θ ↦
    (cR : ℂ) * (star (torusPhaseProfile θ w₁) * torusPhaseProfile θ w₂)
  have hcongr : ∀ θ : UnitAddTorus ι,
      ⟪sectorIncl 1 (symPow 1 (pvmUnitaryEquiv h₁ hsa (t / ℏ) (e w₁))),
        vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t⟫_ℂ *
      ⟪vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t,
        sectorIncl 1 (symPow 1 (pvmUnitaryEquiv h₁ hsa (t / ℏ) (e w₂)))⟫_ℂ = g θ := fun θ ↦ by
    rw [← inner_conj_symm _ (sectorIncl 1 _),
      inner_sectorIncl_one_vortexInteractionState h₁ hsa ℏ ε t he
        (isUnitCircleProfile_torusPhaseProfile θ) w₁,
      inner_sectorIncl_one_vortexInteractionState h₁ hsa ℏ ε t he
        (isUnitCircleProfile_torusPhaseProfile θ) w₂]
    simp only [map_mul, map_neg, map_div₀, Complex.conj_ofReal, ← RCLike.star_def, star_star]
    dsimp only [g, cR]
    have hsc : ((Real.exp (-μ / 2) : ℝ) : ℂ) * (-(ε * t / ℏ) : ℂ) *
        (((Real.exp (-μ / 2) : ℝ) : ℂ) * (-(ε * t / ℏ) : ℂ)) =
        ((Real.exp (-μ) * (ε * t / ℏ) ^ 2 : ℝ) : ℂ) := by
      have hexp : Real.exp (-μ / 2) * Real.exp (-μ / 2) = Real.exp (-μ) := by
        rw [← Real.exp_add]; ring_nf
      calc ((Real.exp (-μ / 2) : ℝ) : ℂ) * (-(ε * t / ℏ) : ℂ) *
            (((Real.exp (-μ / 2) : ℝ) : ℂ) * (-(ε * t / ℏ) : ℂ))
          = (((Real.exp (-μ / 2) * Real.exp (-μ / 2)) * (ε * t / ℏ) ^ 2 : ℝ) : ℂ) := by
              push_cast; ring
        _ = ((Real.exp (-μ) * (ε * t / ℏ) ^ 2 : ℝ) : ℂ) := by rw [hexp]
    linear_combination (star (torusPhaseProfile θ w₁) * torusPhaseProfile θ w₂) * hsc
  simp_rw [hcongr]
  split_ifs with hw
  · subst hw
    have hg1 : ∀ θ : UnitAddTorus ι, g θ = (cR : ℂ) := fun θ ↦ by
      dsimp only [g]
      rw [RCLike.star_def, mul_comm (conj _), Complex.mul_conj',
        isUnitCircleProfile_torusPhaseProfile θ w₁, Complex.ofReal_one, one_pow, mul_one]
    simp_rw [hg1]
    simp [integral_const, cR, μ]
  · let δ : UnitAddTorus ι := Pi.single w₁ (((1 : ℝ) / 2 : ℝ) : UnitAddCircle)
    have hg_neg : ∀ θ : UnitAddTorus ι, g (θ + δ) = -g θ := fun θ ↦ by
      dsimp only [g]
      have hw₁ : torusPhaseProfile (θ + δ) w₁ = -torusPhaseProfile θ w₁ := by
        rw [torusPhaseProfile_apply, torusPhaseProfile_apply]
        have hc : AddCircle.toCircle ((θ + δ) w₁) = -AddCircle.toCircle (θ w₁) := by
          dsimp only [δ]
          rw [Pi.add_apply, Pi.single_eq_same, AddCircle.toCircle_add,
            AddCircle.toCircle_half_period one_ne_zero, mul_neg, mul_one]
        rw [hc, Circle.coe_neg]
      have hw₂ : torusPhaseProfile (θ + δ) w₂ = torusPhaseProfile θ w₂ := by
        rw [torusPhaseProfile_apply, torusPhaseProfile_apply]
        dsimp only [δ]
        rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hw), add_zero]
      rw [hw₁, hw₂, star_neg]; ring
    have hshift := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus ι))) g δ
    simp_rw [hg_neg] at hshift; rw [integral_neg] at hshift
    have htwo : (2 : ℂ) * ∫ θ : UnitAddTorus ι, g θ = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Vacuum eigenstate equation `ρ̂(t) |0⟩ = e^{-μ(t)} |0⟩` with Poisson `0`-vortex weight. -/
theorem uniformPhaseDensityOp_vacuum (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁)
    (ℏ ε t : ℝ) {e : ι → H₁} (he : Orthonormal ℂ e) :
    (uniformPhaseDensityOp h₁ hsa ℏ ε e t).toContinuousLinearMap vacuum =
      ((Real.exp (-meanVortexNumber (Fintype.card ι) ε t ℏ) : ℝ) : ℂ) • vacuum := by
  let μ := meanVortexNumber (Fintype.card ι) ε t ℏ
  refine lp.ext (funext fun m ↦ ext_inner_left ℂ fun φ ↦ ?_)
  rw [← inner_sectorIncl_left]
  by_cases hm : m = 0
  · subst hm
    rw [vacuum_def, inner_uniformPhaseDensityOp]
    have h0 : ∀ θ : UnitAddTorus ι,
        vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t 0 =
          ((Real.exp (-μ / 2) : ℝ) : ℂ) • symPow 0 (0 : H₁) := fun θ ↦ by
      rw [vortexInteractionState_eq_coherentState, coherentState_def, lp.coeFn_smul,
        Pi.smul_apply, expVec_apply, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, inv_one,
        Complex.ofReal_one, one_smul, LinearIsometryEquiv.norm_map,
        norm_sq_scaled_randomSourceVec ℏ ε t he (isUnitCircleProfile_torusPhaseProfile θ),
        symPow_zero_eq_const _ (0 : H₁),
        show (-((μ : ℝ) : ℂ) / 2 : ℂ) = ((-μ / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
    have hconst : ∀ θ : UnitAddTorus ι,
        ⟪sectorIncl 0 φ, vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t⟫_ℂ *
        ⟪vortexInteractionState h₁ hsa ℏ ε e (torusPhaseProfile θ) t,
          sectorIncl 0 (symPow 0 (0 : H₁))⟫_ℂ =
        ((Real.exp (-μ) : ℝ) : ℂ) * ⟪φ, symPow 0 (0 : H₁)⟫_ℂ := fun θ ↦ by
      rw [inner_sectorIncl_left, inner_sectorIncl_right, h0 θ, inner_smul_right,
        inner_smul_left, Complex.conj_ofReal, inner_symPow, pow_zero, mul_one, mul_comm,
        ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3; ring
    simp_rw [hconst]
    rw [lp.coeFn_smul, Pi.smul_apply, sectorIncl_apply_same, inner_smul_right]
    simp [integral_const, μ]
  · rw [vacuum_def, inner_sectorIncl_uniformPhaseDensityOp_of_ne h₁ hsa ℏ ε e t hm,
      lp.coeFn_smul, Pi.smul_apply, sectorIncl_apply_of_ne hm, smul_zero, inner_zero_right]

/-- Strict mixedness `‖ρ̂(t) |0⟩‖ < 1` for `ε, t, ℏ ≠ 0` and non-empty orthonormal modes. -/
theorem norm_uniformPhaseDensityOp_vacuum_lt_one [Nonempty ι]
    (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) {ℏ ε t : ℝ} (hε : ε ≠ 0) (ht : t ≠ 0)
    (hℏ : ℏ ≠ 0) {e : ι → H₁} (he : Orthonormal ℂ e) :
    ‖(uniformPhaseDensityOp h₁ hsa ℏ ε e t).toContinuousLinearMap vacuum‖ < 1 := by
  rw [uniformPhaseDensityOp_vacuum h₁ hsa ℏ ε t he, norm_smul, norm_vacuum, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (meanVortexNumber_pos (Fintype.card_pos (α := ι)) hε ht hℏ))

/-- Strict mixedness `ρ̂(t)² ≠ ρ̂(t)` for `ε, t, ℏ ≠ 0` and non-empty orthonormal modes. -/
theorem uniformPhaseDensityOp_sq_ne_self [Nonempty ι]
    (h₁ : H₁ →ₗ.[ℂ] H₁) (hsa : IsSelfAdjoint h₁) {ℏ ε t : ℝ} (hε : ε ≠ 0) (ht : t ≠ 0)
    (hℏ : ℏ ≠ 0) {e : ι → H₁} (he : Orthonormal ℂ e) :
    (uniformPhaseDensityOp h₁ hsa ℏ ε e t).toContinuousLinearMap ^ 2 ≠
      (uniformPhaseDensityOp h₁ hsa ℏ ε e t).toContinuousLinearMap := fun hidemp ↦ by
  have happ := congrArg (fun A : SymFock H₁ →L[ℂ] SymFock H₁ ↦ ‖A vacuum‖) hidemp
  rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    uniformPhaseDensityOp_vacuum h₁ hsa ℏ ε t he, map_smul,
    uniformPhaseDensityOp_vacuum h₁ hsa ℏ ε t he, smul_smul, norm_smul, norm_smul,
    norm_vacuum, mul_one, mul_one, ← Complex.ofReal_mul, ← Real.exp_add, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le] at happ
  linarith [meanVortexNumber_pos (Fintype.card_pos (α := ι)) hε ht hℏ, Real.exp_injective happ]

end EvolutionAndDensity

/-- Direct confined-cylinder instantiation on `confinedVortexBasisKet R₀ R₁ K M` in
`ConfinedVortexFockSpace R₀ R₁ M` jointly establishing non-zero `confinedModeHamiltonian`,
orthonormality of the composite single-vortex cutoff basis, **Erratum 10** and Poisson sector
statistics for every unit-circle profile `α`, unit-trace strictly mixed `(S¹)^ι`-averaged density
operator `uniformPhaseDensityOp`, and inter-scale decoherence with positive diagonal weight. -/
theorem confinedVortexTurbulence_nonvacuous {R₀ R₁ ℏ ε t : ℝ} {K : ℕ} (hK : 1 ≤ K) (M : ℕ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hℏ : ℏ ≠ 0) (hε : ε ≠ 0) (ht : t ≠ 0) (hεℏ : |ε / ℏ| ≠ 1) :
    let h₁ := confinedModeHamiltonian R₀ R₁ 1 0 1 0 M
    let hsa := isSelfAdjoint_confinedModeHamiltonian R₀ R₁ 1 0 1 0 M
    let e := confinedVortexBasisKet R₀ R₁ K M
    let ρ := uniformPhaseDensityOp h₁ hsa ℏ ε e t
    let u : VortexModeCutoff K M → ConfinedVortexFockSpace R₀ R₁ M := fun w ↦
      sectorIncl 1 (symPow 1 (pvmUnitaryEquiv h₁ hsa (t / ℏ) (e w)))
    h₁ ≠ 0 ∧
    Orthonormal ℂ e ∧
    (∀ α : VortexModeCutoff K M → ℂ, IsUnitCircleProfile α →
      vortexInteractionState h₁ hsa ℏ ε e α t ≠ paperInteractionState h₁ hsa ℏ e α t ∧
      ∀ n : ℕ, ‖vortexInteractionState h₁ hsa ℏ ε e α t n‖ ^ 2 =
        (poissonMeasure (Real.toNNReal
          (meanVortexNumber (Fintype.card (VortexModeCutoff K M)) ε t ℏ))).real {n}) ∧
    traceClassTraceCLM ℂ (ConfinedVortexFockSpace R₀ R₁ M) ρ = 1 ∧
    ρ.toContinuousLinearMap ^ 2 ≠ ρ.toContinuousLinearMap ∧
    ∃ w₁ w₂ : VortexModeCutoff K M, w₁ ≠ w₂ ∧
      ⟪u w₁, ρ.toContinuousLinearMap (u w₂)⟫_ℂ = 0 ∧
      0 < (⟪u w₁, ρ.toContinuousLinearMap (u w₁)⟫_ℂ).re := by
  intro h₁ hsa e ρ u
  have hne_idx : Nonempty (VortexModeCutoff K M) := nonempty_vortexModeCutoff hK M
  have he : Orthonormal ℂ e := orthonormal_confinedVortexBasisKet K M hR₀ hR₁
  obtain ⟨w₁, w₂, hw₁₂⟩ := Fintype.one_lt_card_iff.mp (two_le_card_vortexModeCutoff hK M)
  refine ⟨confinedModeHamiltonian_ne_zero 0 M hR₀ hR₁ le_rfl le_rfl, he,
    fun α hα ↦ ⟨@vortexInteractionState_ne_paperInteractionState _ _ _ _ _ _ hne_idx
      h₁ hsa _ _ _ ht hℏ hεℏ _ he _ hα,
      norm_sq_vortexInteractionState_sector_eq_poissonMeasure h₁ hsa ℏ ε t he hα⟩,
    traceClassTraceCLM_uniformPhaseDensityOp h₁ hsa ℏ ε e t,
    @uniformPhaseDensityOp_sq_ne_self _ _ _ _ _ _ hne_idx h₁ hsa _ _ _ hε ht hℏ _ he,
    w₁, w₂, hw₁₂, ?_, ?_⟩
  · dsimp only [u, ρ]
    rw [inner_oneVortexScale_uniformPhaseDensityOp h₁ hsa ℏ ε t he w₁ w₂]
    simp [hw₁₂]
  · dsimp only [u, ρ]
    rw [inner_oneVortexScale_uniformPhaseDensityOp h₁ hsa ℏ ε t he w₁ w₁]
    simp only [↓reduceIte, Complex.ofReal_re]
    exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero hε ht) hℏ))

end Papers.arxiv_2309_01085
end
