module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, "Theory of Compression Channels
   for Postselected Quantum Metrology", arXiv:2311.06679 (v1), https://arxiv.org/abs/2311.06679,
   DOI: https://doi.org/10.1103/PhysRevLett.132.250802. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Compression Channels in Postselected Quantum Metrology

Core Hilbert-space definitions for pure-state postselected quantum metrology from Jing Yang,
*Theory of Compression Channels for Postselected Quantum Metrology* (`arXiv:2311.06679v1`).

## Main declarations

- Pure-state geometry: `pureDensity`, `orthDeriv`, `normOrthDeriv`, `orthProj`,
  `fubiniStudyMetric`, `pureQFI`.
- Measurements and Kraus channels: `IsOperatorPOVM`, `IsKrausFamily`, `krausPOVM`, `sqrtKraus`,
  and the finite-dimensional bridge `matrixPOVM_isOperatorPOVM`.
- Postselected and classical Fisher informations: `outcomeProb`, `outcomeProbDeriv`, `outcomeQFI`,
  `clOutcomeFI`, `clOutcomeQFI`, `postState`, `postStateDeriv`, `postStateQFI`,
  `jointOutcomeQFI`.
- Compression channel figures of merit: `compressionLoss`, `compressionCapacity`,
  `compressionGain`, `IsEfficientLCC`, `IsMinRetainedEfficientLCC`.

## Source correspondence

Formalizes the definitions in `LCC-main-v3.tex` (`L111-L253`,
`L538-L652`, `L705-L714`, `L765-L775`).

## Formalization notes

See `Papers/arxiv-2311.06679/README.md` (`## Formalization Notes`) for verified source-statement
discrepancies; no discrepancies affect the core definitions below.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_06679

open Complex InnerProductSpace
open scoped ComplexOrder

section PureStateGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pure-state rank-one density operator `|ψ⟩⟨ψ|` on a complex inner product space. -/
def pureDensity (ψ : H) : H →L[ℂ] H :=
  rankOne ℂ ψ ψ

/-- Definitional expansion of `pureDensity`. -/
theorem pureDensity_def (ψ : H) :
    pureDensity ψ = rankOne ℂ ψ ψ := by rfl

@[simp]
theorem pureDensity_apply (ψ x : H) :
    pureDensity ψ x = ⟪ψ, x⟫_ℂ • ψ := by rfl

/-- Orthogonal component `|∂_x^⊥ ψ⟩ = |∂_x ψ⟩ - ⟨ψ | ∂_x ψ⟩ |ψ⟩` of the state derivative. -/
def orthDeriv (ψ ψ' : H) : H :=
  ψ' - ⟪ψ, ψ'⟫_ℂ • ψ

/-- Definitional expansion of `orthDeriv`. -/
theorem orthDeriv_def (ψ ψ' : H) :
    orthDeriv ψ ψ' = ψ' - ⟪ψ, ψ'⟫_ℂ • ψ := by rfl

/-- Normalized orthogonal derivative vector `|ψ^⊥⟩ = |∂_x^⊥ ψ⟩ / ‖∂_x^⊥ ψ‖`. -/
def normOrthDeriv (ψ ψ' : H) : H :=
  (‖orthDeriv ψ ψ'‖ : ℂ)⁻¹ • orthDeriv ψ ψ'

/-- Definitional expansion of `normOrthDeriv`. -/
theorem normOrthDeriv_def (ψ ψ' : H) :
    normOrthDeriv ψ ψ' = (‖orthDeriv ψ ψ'‖ : ℂ)⁻¹ • orthDeriv ψ ψ' := by rfl

/-- Projector `ρ^⊥ = |ψ^⊥⟩⟨ψ^⊥|` onto the orthogonal derivative direction. -/
def orthProj (ψ ψ' : H) : H →L[ℂ] H :=
  pureDensity (normOrthDeriv ψ ψ')

/-- Definitional expansion of `orthProj`. -/
theorem orthProj_def (ψ ψ' : H) :
    orthProj ψ ψ' = pureDensity (normOrthDeriv ψ ψ') := by rfl

@[simp]
theorem orthProj_apply (ψ ψ' x : H) :
    orthProj ψ ψ' x = ⟪normOrthDeriv ψ ψ', x⟫_ℂ • normOrthDeriv ψ ψ' := by rfl

/-- Fubini–Study quantum metric component `g(ρ_x) = ⟨∂_x^⊥ ψ | ∂_x^⊥ ψ⟩ = ‖∂_x^⊥ ψ‖^2`. -/
def fubiniStudyMetric (ψ ψ' : H) : ℝ :=
  ‖orthDeriv ψ ψ'‖ ^ 2

/-- Definitional expansion of `fubiniStudyMetric`. -/
theorem fubiniStudyMetric_def (ψ ψ' : H) :
    fubiniStudyMetric ψ ψ' = ‖orthDeriv ψ ψ'‖ ^ 2 := by rfl

/-- Pure-state quantum Fisher information `I(ρ_x) = 4 g(ρ_x)`. -/
def pureQFI (ψ ψ' : H) : ℝ :=
  4 * fubiniStudyMetric ψ ψ'

/-- Definitional expansion of `pureQFI`. -/
theorem pureQFI_def (ψ ψ' : H) :
    pureQFI ψ ψ' = 4 * fubiniStudyMetric ψ ψ' := by rfl

@[simp]
theorem pureDensity_zero : pureDensity (0 : H) = 0 := by
  ext x; simp

theorem pureDensity_isPositive (ψ : H) : (pureDensity ψ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h : ⟪pureDensity ψ x, x⟫_ℂ = ((‖⟪ψ, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [pureDensity_apply, inner_smul_left, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [h]
  exact ⟨rfl, sq_nonneg _⟩

theorem pureDensity_nonneg (ψ : H) : 0 ≤ pureDensity ψ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (pureDensity_isPositive ψ)

theorem pureDensity_mul_pureDensity (ψ φ : H) :
    pureDensity ψ * pureDensity φ = ⟪ψ, φ⟫_ℂ • rankOne ℂ ψ φ := by
  rw [pureDensity_def, pureDensity_def, ContinuousLinearMap.mul_def]
  exact rankOne_comp_rankOne ψ ψ φ φ

theorem pureDensity_mul_self {ψ : H} (hψ : ‖ψ‖ = 1) :
    pureDensity ψ * pureDensity ψ = pureDensity ψ := by
  rw [pureDensity_mul_pureDensity, inner_self_eq_norm_sq_to_K, hψ, pureDensity_def]
  simp

theorem inner_pureDensity_self {ψ : H} (hψ : ‖ψ‖ = 1) (A : H →L[ℂ] H) :
    ⟪ψ, (pureDensity ψ * A) ψ⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := by
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, pureDensity_apply,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp

theorem inner_left_orthDeriv {ψ ψ' : H} (hψ : ‖ψ‖ = 1) :
    ⟪ψ, orthDeriv ψ ψ'⟫_ℂ = 0 := by
  simp only [orthDeriv_def, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp

theorem inner_right_orthDeriv {ψ ψ' : H} (hψ : ‖ψ‖ = 1) :
    ⟪orthDeriv ψ ψ', ψ⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_left_orthDeriv hψ, map_zero]

theorem norm_orthDeriv_sq {ψ ψ' : H} (hψ : ‖ψ‖ = 1) :
    ‖orthDeriv ψ ψ'‖ ^ 2 = ‖ψ'‖ ^ 2 - ‖⟪ψ, ψ'⟫_ℂ‖ ^ 2 := by
  have horth : ⟪orthDeriv ψ ψ', ⟪ψ, ψ'⟫_ℂ • ψ⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_right_orthDeriv hψ, mul_zero]
  have hsum : ψ' = orthDeriv ψ ψ' + ⟪ψ, ψ'⟫_ℂ • ψ := by
    simp [orthDeriv_def]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← sq, ← sq, ← sq, ← hsum, norm_smul, hψ, mul_one] at hpyth
  linarith

theorem fubiniStudyMetric_nonneg (ψ ψ' : H) : 0 ≤ fubiniStudyMetric ψ ψ' :=
  sq_nonneg _

theorem fubiniStudyMetric_pos_iff (ψ ψ' : H) :
    0 < fubiniStudyMetric ψ ψ' ↔ orthDeriv ψ ψ' ≠ 0 := by
  simp [fubiniStudyMetric_def, sq_pos_iff]

theorem pureQFI_nonneg (ψ ψ' : H) : 0 ≤ pureQFI ψ ψ' := by
  rw [pureQFI_def]
  exact mul_nonneg (by norm_num) (fubiniStudyMetric_nonneg ψ ψ')

theorem pureQFI_pos_iff (ψ ψ' : H) :
    0 < pureQFI ψ ψ' ↔ orthDeriv ψ ψ' ≠ 0 := by
  rw [pureQFI_def, mul_pos_iff_of_pos_left (by norm_num), fubiniStudyMetric_pos_iff]

theorem norm_normOrthDeriv {ψ ψ' : H} (h : orthDeriv ψ ψ' ≠ 0) :
    ‖normOrthDeriv ψ ψ'‖ = 1 := by
  rw [normOrthDeriv_def, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem orthDeriv_eq_smul_normOrthDeriv (ψ ψ' : H) :
    orthDeriv ψ ψ' = (√(fubiniStudyMetric ψ ψ') : ℂ) • normOrthDeriv ψ ψ' := by
  by_cases h : orthDeriv ψ ψ' = 0
  · simp [h, fubiniStudyMetric_def]
  · rw [fubiniStudyMetric_def, Real.sqrt_sq (norm_nonneg _), normOrthDeriv_def, smul_smul]
    have hn : (‖orthDeriv ψ ψ'‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr h
    rw [mul_inv_cancel₀ hn, one_smul]

theorem inner_left_normOrthDeriv {ψ ψ' : H} (hψ : ‖ψ‖ = 1) :
    ⟪ψ, normOrthDeriv ψ ψ'⟫_ℂ = 0 := by
  rw [normOrthDeriv_def, inner_smul_right, inner_left_orthDeriv hψ, mul_zero]

theorem inner_right_normOrthDeriv {ψ ψ' : H} (hψ : ‖ψ‖ = 1) :
    ⟪normOrthDeriv ψ ψ', ψ⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_left_normOrthDeriv hψ, map_zero]

theorem orthProj_isPositive (ψ ψ' : H) : (orthProj ψ ψ').IsPositive :=
  pureDensity_isPositive _

theorem orthProj_nonneg (ψ ψ' : H) : 0 ≤ orthProj ψ ψ' :=
  pureDensity_nonneg _

theorem orthProj_mul_self {ψ ψ' : H} (h : orthDeriv ψ ψ' ≠ 0) :
    orthProj ψ ψ' * orthProj ψ ψ' = orthProj ψ ψ' :=
  pureDensity_mul_self (norm_normOrthDeriv h)

theorem orthProj_comp_pureDensity {ψ ψ' : H} (hψ : ‖ψ‖ = 1) :
    orthProj ψ ψ' * pureDensity ψ = 0 := by
  rw [orthProj_def, pureDensity_mul_pureDensity, inner_right_normOrthDeriv hψ, zero_smul]

theorem pureDensity_comp_orthProj {ψ ψ' : H} (hψ : ‖ψ‖ = 1) :
    pureDensity ψ * orthProj ψ ψ' = 0 := by
  rw [orthProj_def, pureDensity_mul_pureDensity, inner_left_normOrthDeriv hψ, zero_smul]

theorem orthProj_apply_self {ψ ψ' : H} (h : orthDeriv ψ ψ' ≠ 0) :
    orthProj ψ ψ' (normOrthDeriv ψ ψ') = normOrthDeriv ψ ψ' := by
  rw [orthProj_apply, inner_self_eq_norm_sq_to_K, norm_normOrthDeriv h]
  simp

theorem orthProj_apply_state {ψ ψ' : H} (hψ : ‖ψ‖ = 1) :
    orthProj ψ ψ' ψ = 0 := by
  rw [orthProj_apply, inner_right_normOrthDeriv hψ, zero_smul]

theorem pureDensity_apply_normOrthDeriv {ψ ψ' : H} (hψ : ‖ψ‖ = 1) :
    pureDensity ψ (normOrthDeriv ψ ψ') = 0 := by
  rw [pureDensity_apply, inner_left_normOrthDeriv hψ, zero_smul]

theorem orthProj_eq_inv_metric_smul_rankOne {ψ ψ' : H} (h : orthDeriv ψ ψ' ≠ 0) :
    orthProj ψ ψ' =
      ((fubiniStudyMetric ψ ψ' : ℂ)⁻¹) • rankOne ℂ (orthDeriv ψ ψ') (orthDeriv ψ ψ') := by
  ext x
  simp only [orthProj_apply, normOrthDeriv_def, FunLike.coe_smul, Pi.smul_apply,
    rankOne_apply, inner_smul_left, map_inv₀, Complex.conj_ofReal, smul_smul, fubiniStudyMetric_def]
  congr 1
  have hn : (‖orthDeriv ψ ψ'‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  push_cast
  field_simp

end PureStateGeometry

section Measurements

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section FinitePOVM

variable [Fintype Ω]

/-- A finite family of continuous linear operators `E : Ω → (H →L[ℂ] H)` is a **POVM** if each
`E ω` is positive (`0 ≤ E ω` in the Loewner order) and `∑ ω, E ω = 1`. -/
def IsOperatorPOVM (E : Ω → (H →L[ℂ] H)) : Prop :=
  (∀ ω, 0 ≤ E ω) ∧ ∑ ω, E ω = 1

/-- Definitional expansion of `IsOperatorPOVM`. -/
theorem isOperatorPOVM_def (E : Ω → (H →L[ℂ] H)) :
    IsOperatorPOVM E = ((∀ ω, 0 ≤ E ω) ∧ ∑ ω, E ω = 1) := by rfl

@[simp]
theorem isOperatorPOVM_iff {E : Ω → (H →L[ℂ] H)} :
    IsOperatorPOVM E ↔ (∀ ω, 0 ≤ E ω) ∧ ∑ ω, E ω = 1 := by rfl

theorem IsOperatorPOVM.nonneg {E : Ω → (H →L[ℂ] H)} (hE : IsOperatorPOVM E) (ω : Ω) :
    0 ≤ E ω := hE.1 ω

theorem IsOperatorPOVM.isPositive {E : Ω → (H →L[ℂ] H)} (hE : IsOperatorPOVM E) (ω : Ω) :
    (E ω).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (hE.1 ω)

theorem IsOperatorPOVM.isSelfAdjoint [CompleteSpace H] {E : Ω → (H →L[ℂ] H)}
    (hE : IsOperatorPOVM E) (ω : Ω) : IsSelfAdjoint (E ω) :=
  (hE.isPositive ω).isSelfAdjoint

theorem IsOperatorPOVM.sum_eq_one {E : Ω → (H →L[ℂ] H)} (hE : IsOperatorPOVM E) :
    ∑ ω, E ω = 1 := hE.2

theorem IsOperatorPOVM.le_one {E : Ω → (H →L[ℂ] H)} (hE : IsOperatorPOVM E) (ω : Ω) :
    E ω ≤ 1 := by
  classical
  have hsum : 1 - E ω = ∑ ω' ∈ Finset.univ.erase ω, E ω' := by
    have hsplit := Finset.add_sum_erase Finset.univ E (Finset.mem_univ ω)
    rw [hE.2] at hsplit
    exact (eq_sub_of_add_eq' hsplit).symm
  rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive, hsum]
  exact Finset.sum_nonneg fun ω' _ ↦ hE.1 ω'

/-- A finite family of Kraus operators `K : Ω → (H →L[ℂ] H)` satisfying `∑ ω, K ω† * K ω = 1`. -/
def IsKrausFamily [CompleteSpace H] (K : Ω → (H →L[ℂ] H)) : Prop :=
  ∑ ω, (K ω).adjoint * K ω = 1

/-- Definitional expansion of `IsKrausFamily`. -/
theorem isKrausFamily_def [CompleteSpace H] (K : Ω → (H →L[ℂ] H)) :
    IsKrausFamily K = (∑ ω, (K ω).adjoint * K ω = 1) := by rfl

@[simp]
theorem isKrausFamily_iff [CompleteSpace H] {K : Ω → (H →L[ℂ] H)} :
    IsKrausFamily K ↔ ∑ ω, (K ω).adjoint * K ω = 1 := by rfl

end FinitePOVM

/-- POVM associated with a family of Kraus operators: `E_ω = K_ω† K_ω`. -/
def krausPOVM [CompleteSpace H] (K : Ω → (H →L[ℂ] H)) (ω : Ω) : H →L[ℂ] H :=
  (K ω).adjoint * K ω

/-- Definitional expansion of `krausPOVM`. -/
theorem krausPOVM_def [CompleteSpace H] (K : Ω → (H →L[ℂ] H)) (ω : Ω) :
    krausPOVM K ω = (K ω).adjoint * K ω := by rfl

@[simp]
theorem krausPOVM_apply [CompleteSpace H] (K : Ω → (H →L[ℂ] H)) (ω : Ω) (x : H) :
    krausPOVM K ω x = (K ω).adjoint (K ω x) := by rfl

theorem krausPOVM_nonneg [CompleteSpace H] (K : Ω → (H →L[ℂ] H)) (ω : Ω) :
    0 ≤ krausPOVM K ω := by
  rw [krausPOVM_def, ContinuousLinearMap.nonneg_iff_isPositive]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self (K ω)

theorem IsKrausFamily.isOperatorPOVM [CompleteSpace H] [Fintype Ω] {K : Ω → (H →L[ℂ] H)}
    (hK : IsKrausFamily K) : IsOperatorPOVM (krausPOVM K) :=
  ⟨krausPOVM_nonneg K, hK⟩

/-- Canonical positive square-root Kraus realization `K_ω = √E_ω` of a POVM. -/
def sqrtKraus [CompleteSpace H] (E : Ω → (H →L[ℂ] H)) (ω : Ω) : H →L[ℂ] H :=
  CFC.sqrt (E ω)

/-- Definitional expansion of `sqrtKraus`. -/
theorem sqrtKraus_def [CompleteSpace H] (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    sqrtKraus E ω = CFC.sqrt (E ω) := by rfl

theorem sqrtKraus_nonneg [CompleteSpace H] (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    0 ≤ sqrtKraus E ω := by
  rw [sqrtKraus_def]
  exact CFC.sqrt_nonneg (E ω)

theorem sqrtKraus_adjoint [CompleteSpace H] (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    (sqrtKraus E ω).adjoint = sqrtKraus E ω := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sqrtKraus_nonneg E ω)).isSelfAdjoint.star_eq

theorem krausPOVM_sqrtKraus [CompleteSpace H] {E : Ω → (H →L[ℂ] H)} (hE : ∀ ω, 0 ≤ E ω) :
    krausPOVM (sqrtKraus E) = E := by
  funext ω
  rw [krausPOVM_def, sqrtKraus_adjoint, sqrtKraus_def]
  exact CFC.sqrt_mul_sqrt_self (E ω) (hE ω)

theorem IsOperatorPOVM.isKrausFamily_sqrtKraus [CompleteSpace H] [Fintype Ω]
    {E : Ω → (H →L[ℂ] H)} (hE : IsOperatorPOVM E) :
    IsKrausFamily (sqrtKraus E) := by
  rw [isKrausFamily_iff]
  have hsum : (∑ ω, (sqrtKraus E ω).adjoint * sqrtKraus E ω) = ∑ ω, E ω := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← krausPOVM_def, krausPOVM_sqrtKraus hE.1]
  exact hsum.trans hE.2

end Measurements

section MatrixBridge

variable {m Ω : Type*} [Fintype m] [DecidableEq m] [Fintype Ω]

/-- Equivalence between `Matrix.IsPOVM` on `Matrix m m ℂ` and `IsOperatorPOVM` on
`EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m` via `Matrix.toEuclideanCLM`. -/
theorem matrixPOVM_isOperatorPOVM {P : Ω → Matrix m m ℂ} :
    Matrix.IsPOVM P ↔ IsOperatorPOVM (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (P ω)) := by
  rw [Matrix.isPOVM_iff, isOperatorPOVM_iff]
  have hpos : (∀ ω, (P ω).PosSemidef) ↔
      ∀ ω, 0 ≤ Matrix.toEuclideanCLM (𝕜 := ℂ) (P ω) := by
    refine forall_congr' fun ω ↦ ?_
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ← ContinuousLinearMap.isPositive_toLinearMap_iff]
    have hlin : ((Matrix.toEuclideanCLM (𝕜 := ℂ) (P ω) :
        EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) :
        EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m) =
        Matrix.toEuclideanLin (P ω) := by
      ext1 x; exact Matrix.toEuclideanCLM_apply (𝕜 := ℂ) (P ω) x
    rw [hlin, Matrix.isPositive_toEuclideanLin_iff (𝕜 := ℂ)]
  have hsum : ∑ ω, P ω = 1 ↔ ∑ ω, Matrix.toEuclideanCLM (𝕜 := ℂ) (P ω) = 1 := by
    rw [← map_sum]
    constructor
    · intro h
      rw [h]
      ext1 v
      simp
    · intro h
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix m m ℂ) = 1 := by
        ext1 v; simp
      rw [← h1] at h
      exact Matrix.toEuclideanCLM.injective h
  exact and_congr hpos hsum

end MatrixBridge

section FisherQuantities

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Born-rule outcome probability `p(ω | x) = ⟨ψ_x | E_ω | ψ_x⟩`. -/
def outcomeProb (ψ : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) : ℝ :=
  (⟪ψ, E ω ψ⟫_ℂ).re

/-- Definitional expansion of `outcomeProb`. -/
theorem outcomeProb_def (ψ : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    outcomeProb ψ E ω = (⟪ψ, E ω ψ⟫_ℂ).re := by rfl

/-- Derivative `∂_x p(ω | x) = 2 Re ⟨∂_x ψ_x | E_ω | ψ_x⟩` of the outcome probability. -/
def outcomeProbDeriv (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) : ℝ :=
  2 * (⟪ψ', E ω ψ⟫_ℂ).re

/-- Definitional expansion of `outcomeProbDeriv`. -/
theorem outcomeProbDeriv_def (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    outcomeProbDeriv ψ ψ' E ω = 2 * (⟪ψ', E ω ψ⟫_ℂ).re := by rfl

/-- Per-outcome quantum Fisher information `I_ω(ρ_x) = 4 ⟨∂_x^⊥ ψ_x | E_ω | ∂_x^⊥ ψ_x⟩`. -/
def outcomeQFI (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) : ℝ :=
  4 * (⟪orthDeriv ψ ψ', E ω (orthDeriv ψ ψ')⟫_ℂ).re

/-- Definitional expansion of `outcomeQFI`. -/
theorem outcomeQFI_def (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    outcomeQFI ψ ψ' E ω = 4 * (⟪orthDeriv ψ ψ', E ω (orthDeriv ψ ψ')⟫_ℂ).re := by rfl

/-- Classical Fisher information term `(∂_x p)^2 / p` for probability `p` and derivative `p'`.
Callers should guard `0 < p` against division by zero. -/
def clOutcomeFI (p p' : ℝ) : ℝ :=
  p' ^ 2 / p

/-- Definitional expansion of `clOutcomeFI`. -/
theorem clOutcomeFI_def (p p' : ℝ) :
    clOutcomeFI p p' = p' ^ 2 / p := by rfl

/-- Classical outcome Fisher information `I_ω^{cl}(p(ω | x)) = (∂_x p(ω | x))^2 / p(ω | x)`. -/
def clOutcomeQFI (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) : ℝ :=
  clOutcomeFI (outcomeProb ψ E ω) (outcomeProbDeriv ψ ψ' E ω)

/-- Definitional expansion of `clOutcomeQFI`. -/
theorem clOutcomeQFI_def (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    clOutcomeQFI ψ ψ' E ω =
      clOutcomeFI (outcomeProb ψ E ω) (outcomeProbDeriv ψ ψ' E ω) := by rfl

/-- Normalized post-measurement state `|ψ_{x|ω}⟩ = K_ω |ψ_x⟩ / ‖K_ω |ψ_x⟩‖`. -/
def postState (ψ : H) (K : Ω → (H →L[ℂ] H)) (ω : Ω) : H :=
  (‖K ω ψ‖ : ℂ)⁻¹ • K ω ψ

/-- Definitional expansion of `postState`. -/
theorem postState_def (ψ : H) (K : Ω → (H →L[ℂ] H)) (ω : Ω) :
    postState ψ K ω = (‖K ω ψ‖ : ℂ)⁻¹ • K ω ψ := by rfl

/-- Derivative `∂_x |ψ_{x|ω}⟩` of the normalized post-measurement state. -/
def postStateDeriv [CompleteSpace H] (ψ ψ' : H) (K : Ω → (H →L[ℂ] H)) (ω : Ω) : H :=
  (‖K ω ψ‖ : ℂ)⁻¹ • K ω ψ' -
    ((⟪ψ', (K ω).adjoint (K ω ψ)⟫_ℂ).re / ‖K ω ψ‖ ^ 3 : ℂ) • K ω ψ

/-- Definitional expansion of `postStateDeriv`. -/
theorem postStateDeriv_def [CompleteSpace H] (ψ ψ' : H) (K : Ω → (H →L[ℂ] H)) (ω : Ω) :
    postStateDeriv ψ ψ' K ω =
      (‖K ω ψ‖ : ℂ)⁻¹ • K ω ψ' -
        ((⟪ψ', (K ω).adjoint (K ω ψ)⟫_ℂ).re / ‖K ω ψ‖ ^ 3 : ℂ) • K ω ψ := by rfl

/-- Post-measurement state quantum Fisher information `I(σ_{x|ω})`. -/
def postStateQFI (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) : ℝ :=
  4 * (⟪orthDeriv ψ ψ', E ω (orthDeriv ψ ψ')⟫_ℂ).re / outcomeProb ψ E ω -
    4 * ‖⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ‖ ^ 2 / outcomeProb ψ E ω ^ 2

/-- Definitional expansion of `postStateQFI`. -/
theorem postStateQFI_def (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    postStateQFI ψ ψ' E ω =
      4 * (⟪orthDeriv ψ ψ', E ω (orthDeriv ψ ψ')⟫_ℂ).re / outcomeProb ψ E ω -
        4 * ‖⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ‖ ^ 2 / outcomeProb ψ E ω ^ 2 := by rfl

/-- Joint system-ancilla outcome QFI `I_ω(σ_x^{SA}) = I_ω^{cl} + p(ω|x) I(σ_{x|ω})`. -/
def jointOutcomeQFI (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) : ℝ :=
  clOutcomeQFI ψ ψ' E ω + outcomeProb ψ E ω * postStateQFI ψ ψ' E ω

/-- Definitional expansion of `jointOutcomeQFI`. -/
theorem jointOutcomeQFI_def (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (ω : Ω) :
    jointOutcomeQFI ψ ψ' E ω =
      clOutcomeQFI ψ ψ' E ω + outcomeProb ψ E ω * postStateQFI ψ ψ' E ω := by rfl

theorem inner_self_apply_of_nonneg (x : H) {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    ⟪x, T x⟫_ℂ = ((⟪x, T x⟫_ℂ).re : ℂ) := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  have him : (⟪T x, x⟫_ℂ).im = 0 := by
    have hc := (ContinuousLinearMap.isPositive_iff_complex T).mp hpos x
    exact congrArg Complex.im hc.1.symm
  have him2 : (⟪x, T x⟫_ℂ).im = 0 := by
    rw [← inner_conj_symm, Complex.conj_im, him, neg_zero]
  exact Complex.ext rfl him2

theorem sum_outcomeProb {Ω : Type*} [Fintype Ω] {ψ : H} (hψ : ‖ψ‖ = 1)
    {E : Ω → (H →L[ℂ] H)} (hE : IsOperatorPOVM E) :
    ∑ ω, outcomeProb ψ E ω = 1 := by
  have h : ∑ ω, outcomeProb ψ E ω = (⟪ψ, (∑ ω, E ω) ψ⟫_ℂ).re := by
    simp [outcomeProb_def, inner_sum]
  rw [h, hE.2]
  simp [inner_self_eq_norm_sq_to_K, hψ]

theorem outcomeProbDeriv_eq_orthDeriv {ψ ψ' : H} (hre : (⟪ψ, ψ'⟫_ℂ).re = 0)
    {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    outcomeProbDeriv ψ ψ' E ω = 2 * (⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ).re := by
  rw [outcomeProbDeriv_def, orthDeriv_def, inner_sub_left, inner_smul_left, Complex.sub_re]
  have him : ⟪ψ, ψ'⟫_ℂ = Complex.I * ((⟪ψ, ψ'⟫_ℂ).im : ℂ) := by
    apply Complex.ext
    · simpa using hre
    · simp
  have hreal : ⟪ψ, E ω ψ⟫_ℂ = ((⟪ψ, E ω ψ⟫_ℂ).re : ℂ) := inner_self_apply_of_nonneg ψ hE
  have hzero : ((starRingEnd ℂ) ⟪ψ, ψ'⟫_ℂ * ⟪ψ, E ω ψ⟫_ℂ).re = 0 := by
    rw [him, hreal]
    simp
  rw [hzero, sub_zero]

theorem sum_outcomeQFI {Ω : Type*} [Fintype Ω] (ψ ψ' : H)
    {E : Ω → (H →L[ℂ] H)} (hE : IsOperatorPOVM E) :
    ∑ ω, outcomeQFI ψ ψ' E ω = pureQFI ψ ψ' := by
  have h : ∑ ω, outcomeQFI ψ ψ' E ω =
      4 * (⟪orthDeriv ψ ψ', (∑ ω, E ω) (orthDeriv ψ ψ')⟫_ℂ).re := by
    simp [outcomeQFI_def, ← Finset.mul_sum, inner_sum]
  rw [h, hE.2, one_apply_eq_self, inner_self_eq_norm_sq_to_K, pureQFI_def,
    fubiniStudyMetric_def]
  norm_cast

section CompleteHilbert

variable [CompleteSpace H]

theorem outcomeProb_eq_norm_sqrt_sq (ψ : H) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    outcomeProb ψ E ω = ‖CFC.sqrt (E ω) ψ‖ ^ 2 := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (E ω))
  have hsq : CFC.sqrt (E ω) * CFC.sqrt (E ω) = E ω := CFC.sqrt_mul_sqrt_self (E ω) hE
  rw [outcomeProb_def]
  nth_rw 1 [← hsq]
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ← hpos.inner_left_eq_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem outcomeProb_nonneg (ψ : H) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    0 ≤ outcomeProb ψ E ω := by
  rw [outcomeProb_eq_norm_sqrt_sq ψ ω hE]
  exact sq_nonneg _

theorem outcomeProb_pos_iff (ψ : H) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    0 < outcomeProb ψ E ω ↔ CFC.sqrt (E ω) ψ ≠ 0 := by
  rw [outcomeProb_eq_norm_sqrt_sq ψ ω hE, sq_pos_iff, norm_ne_zero_iff]

theorem outcomeProb_eq_zero_iff (ψ : H) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    outcomeProb ψ E ω = 0 ↔ CFC.sqrt (E ω) ψ = 0 := by
  rw [outcomeProb_eq_norm_sqrt_sq ψ ω hE, sq_eq_zero_iff, norm_eq_zero]

theorem outcomeProb_krausPOVM (ψ : H) (K : Ω → (H →L[ℂ] H)) (ω : Ω) :
    outcomeProb ψ (krausPOVM K) ω = ‖K ω ψ‖ ^ 2 := by
  rw [outcomeProb_def, krausPOVM_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  norm_cast

theorem inner_sqrt_apply_eq {E : H →L[ℂ] H} (hE : 0 ≤ E) (x y : H) :
    ⟪CFC.sqrt E x, CFC.sqrt E y⟫_ℂ = ⟪x, E y⟫_ℂ := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg E)
  rw [hpos.inner_left_eq_inner_right, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, CFC.sqrt_mul_sqrt_self E hE]

theorem outcomeQFI_eq_norm_sqrt_sq (ψ ψ' : H) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    outcomeQFI ψ ψ' E ω = 4 * ‖CFC.sqrt (E ω) (orthDeriv ψ ψ')‖ ^ 2 := by
  rw [outcomeQFI_def, ← outcomeProb_def, outcomeProb_eq_norm_sqrt_sq _ ω hE]

theorem outcomeQFI_nonneg (ψ ψ' : H) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    0 ≤ outcomeQFI ψ ψ' E ω := by
  rw [outcomeQFI_eq_norm_sqrt_sq ψ ψ' ω hE]
  positivity

theorem outcomeQFI_pos_iff (ψ ψ' : H) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    0 < outcomeQFI ψ ψ' E ω ↔ CFC.sqrt (E ω) (orthDeriv ψ ψ') ≠ 0 := by
  rw [outcomeQFI_eq_norm_sqrt_sq ψ ψ' ω hE, mul_pos_iff_of_pos_left (by norm_num), sq_pos_iff,
    norm_ne_zero_iff]

theorem postStateQFI_nonneg (ψ ψ' : H) {E : Ω → (H →L[ℂ] H)} (ω : Ω) (hE : 0 ≤ E ω) :
    0 ≤ postStateQFI ψ ψ' E ω := by
  by_cases hp : outcomeProb ψ E ω = 0
  · simp [postStateQFI_def, hp]
  · have hp_pos : 0 < outcomeProb ψ E ω :=
      lt_of_le_of_ne (outcomeProb_nonneg ψ ω hE) (Ne.symm hp)
    rw [postStateQFI_def]
    have hcs : ‖⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ‖ ^ 2 ≤
        (⟪orthDeriv ψ ψ', E ω (orthDeriv ψ ψ')⟫_ℂ).re * outcomeProb ψ E ω := by
      have h1 : ⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ =
          ⟪CFC.sqrt (E ω) (orthDeriv ψ ψ'), CFC.sqrt (E ω) ψ⟫_ℂ :=
        (inner_sqrt_apply_eq hE _ _).symm
      rw [h1, outcomeProb_eq_norm_sqrt_sq ψ ω hE]
      have hre : (⟪orthDeriv ψ ψ', E ω (orthDeriv ψ ψ')⟫_ℂ).re =
          ‖CFC.sqrt (E ω) (orthDeriv ψ ψ')‖ ^ 2 :=
        outcomeProb_eq_norm_sqrt_sq (orthDeriv ψ ψ') ω hE
      rw [hre]
      have hbound := norm_inner_le_norm (𝕜 := ℂ)
        (CFC.sqrt (E ω) (orthDeriv ψ ψ')) (CFC.sqrt (E ω) ψ)
      calc
        ‖⟪CFC.sqrt (E ω) (orthDeriv ψ ψ'), CFC.sqrt (E ω) ψ⟫_ℂ‖ ^ 2
            ≤ (‖CFC.sqrt (E ω) (orthDeriv ψ ψ')‖ * ‖CFC.sqrt (E ω) ψ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbound 2
        _ = ‖CFC.sqrt (E ω) (orthDeriv ψ ψ')‖ ^ 2 * ‖CFC.sqrt (E ω) ψ‖ ^ 2 := by ring
    have hnum : 0 ≤ 4 * (⟪orthDeriv ψ ψ', E ω (orthDeriv ψ ψ')⟫_ℂ).re * outcomeProb ψ E ω -
        4 * ‖⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ‖ ^ 2 := by
      linarith
    have heq : 4 * (⟪orthDeriv ψ ψ', E ω (orthDeriv ψ ψ')⟫_ℂ).re / outcomeProb ψ E ω -
        4 * ‖⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ‖ ^ 2 / outcomeProb ψ E ω ^ 2 =
        (4 * (⟪orthDeriv ψ ψ', E ω (orthDeriv ψ ψ')⟫_ℂ).re * outcomeProb ψ E ω -
          4 * ‖⟪orthDeriv ψ ψ', E ω ψ⟫_ℂ‖ ^ 2) / outcomeProb ψ E ω ^ 2 := by
      field_simp
    rw [heq]
    exact div_nonneg hnum (sq_nonneg _)

end CompleteHilbert

theorem norm_postState {ψ : H} {K : Ω → (H →L[ℂ] H)} {ω : Ω} (hK : K ω ψ ≠ 0) :
    ‖postState ψ K ω‖ = 1 := by
  rw [postState_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hK)]

theorem clOutcomeFI_nonneg {p : ℝ} (hp : 0 ≤ p) (p' : ℝ) : 0 ≤ clOutcomeFI p p' :=
  div_nonneg (sq_nonneg _) hp

theorem clOutcomeQFI_nonneg [CompleteSpace H] (ψ ψ' : H) {E : Ω → (H →L[ℂ] H)} (ω : Ω)
    (hE : 0 ≤ E ω) : 0 ≤ clOutcomeQFI ψ ψ' E ω :=
  clOutcomeFI_nonneg (outcomeProb_nonneg ψ ω hE) _

end FisherQuantities

section CompressionMetrics

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- QFI loss `γ = 1 - (∑_{ω ∈ ✓} p(ω|x) I(σ_{x|ω})) / I(ρ_x)` of a postselection channel. -/
def compressionLoss (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (S : Finset Ω) : ℝ :=
  1 - (∑ ω ∈ S, outcomeProb ψ E ω * postStateQFI ψ ψ' E ω) / pureQFI ψ ψ'

/-- Definitional expansion of `compressionLoss`. -/
theorem compressionLoss_def (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (S : Finset Ω) :
    compressionLoss ψ ψ' E S =
      1 - (∑ ω ∈ S, outcomeProb ψ E ω * postStateQFI ψ ψ' E ω) / pureQFI ψ ψ' := by rfl

/-- Compression capacity `c = (∑_{ω ∈ ✓} p(ω|x))⁻¹` of a postselection channel. -/
def compressionCapacity (ψ : H) (E : Ω → (H →L[ℂ] H)) (S : Finset Ω) : ℝ :=
  (∑ ω ∈ S, outcomeProb ψ E ω)⁻¹

/-- Definitional expansion of `compressionCapacity`. -/
theorem compressionCapacity_def (ψ : H) (E : Ω → (H →L[ℂ] H)) (S : Finset Ω) :
    compressionCapacity ψ E S = (∑ ω ∈ S, outcomeProb ψ E ω)⁻¹ := by rfl

/-- Compression gain `η = (∑_{ω ∈ ✓} I(σ_{x|ω})) / I(ρ_x)` per detected sample. -/
def compressionGain (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (S : Finset Ω) : ℝ :=
  (∑ ω ∈ S, postStateQFI ψ ψ' E ω) / pureQFI ψ ψ'

/-- Definitional expansion of `compressionGain`. -/
theorem compressionGain_def (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (S : Finset Ω) :
    compressionGain ψ ψ' E S = (∑ ω ∈ S, postStateQFI ψ ψ' E ω) / pureQFI ψ ψ' := by rfl

/-- An **efficient lossless compression channel (LCC)** on retained outcomes `S`: `E` is a POVM,
`I(ρ_x) > 0`, every retained outcome `ω ∈ S` is regular (`p(ω|x) > 0`), the QFI loss `γ = 0`,
and the compression capacity satisfies `1 < c` (i.e. `∑_{ω ∈ S} p(ω|x) < 1`). -/
def IsEfficientLCC [Fintype Ω] (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (S : Finset Ω) : Prop :=
  IsOperatorPOVM E ∧ 0 < pureQFI ψ ψ' ∧ (∀ ω ∈ S, 0 < outcomeProb ψ E ω) ∧
    compressionLoss ψ ψ' E S = 0 ∧ 1 < compressionCapacity ψ E S

/-- Definitional expansion of `IsEfficientLCC`. -/
theorem isEfficientLCC_def [Fintype Ω] (ψ ψ' : H) (E : Ω → (H →L[ℂ] H)) (S : Finset Ω) :
    IsEfficientLCC ψ ψ' E S =
      (IsOperatorPOVM E ∧ 0 < pureQFI ψ ψ' ∧ (∀ ω ∈ S, 0 < outcomeProb ψ E ω) ∧
        compressionLoss ψ ψ' E S = 0 ∧ 1 < compressionCapacity ψ E S) := by rfl

@[simp]
theorem isEfficientLCC_iff [Fintype Ω] {ψ ψ' : H} {E : Ω → (H →L[ℂ] H)} {S : Finset Ω} :
    IsEfficientLCC ψ ψ' E S ↔
      IsOperatorPOVM E ∧ 0 < pureQFI ψ ψ' ∧ (∀ ω ∈ S, 0 < outcomeProb ψ E ω) ∧
        compressionLoss ψ ψ' E S = 0 ∧ 1 < compressionCapacity ψ E S := by rfl

/-- Minimum-retained efficient LCC, additionally excluding zero-QFI outcomes
(`√E_ω |∂_x^⊥ ψ_x⟩ ≠ 0` for all `ω ∈ S`) as in the structure theorem of the paper. -/
def IsMinRetainedEfficientLCC [CompleteSpace H] [Fintype Ω] (ψ ψ' : H) (E : Ω → (H →L[ℂ] H))
    (S : Finset Ω) : Prop :=
  IsEfficientLCC ψ ψ' E S ∧ ∀ ω ∈ S, CFC.sqrt (E ω) (orthDeriv ψ ψ') ≠ 0

/-- Definitional expansion of `IsMinRetainedEfficientLCC`. -/
theorem isMinRetainedEfficientLCC_def [CompleteSpace H] [Fintype Ω] (ψ ψ' : H)
    (E : Ω → (H →L[ℂ] H)) (S : Finset Ω) :
    IsMinRetainedEfficientLCC ψ ψ' E S =
      (IsEfficientLCC ψ ψ' E S ∧ ∀ ω ∈ S, CFC.sqrt (E ω) (orthDeriv ψ ψ') ≠ 0) := by rfl

@[simp]
theorem isMinRetainedEfficientLCC_iff [CompleteSpace H] [Fintype Ω] {ψ ψ' : H}
    {E : Ω → (H →L[ℂ] H)} {S : Finset Ω} :
    IsMinRetainedEfficientLCC ψ ψ' E S ↔
      IsEfficientLCC ψ ψ' E S ∧ ∀ ω ∈ S, CFC.sqrt (E ω) (orthDeriv ψ ψ') ≠ 0 := by rfl

theorem IsEfficientLCC.nonempty_retained [Fintype Ω] {ψ ψ' : H} {E : Ω → (H →L[ℂ] H)}
    {S : Finset Ω} (h : IsEfficientLCC ψ ψ' E S) : S.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hcap := h.2.2.2.2
  rw [compressionCapacity_def, hne, Finset.sum_empty, inv_zero] at hcap
  norm_num at hcap

theorem IsEfficientLCC.sum_prob_pos [Fintype Ω] {ψ ψ' : H}
    {E : Ω → (H →L[ℂ] H)} {S : Finset Ω} (h : IsEfficientLCC ψ ψ' E S) :
    0 < ∑ ω ∈ S, outcomeProb ψ E ω := by
  obtain ⟨ω₀, hω₀⟩ := h.nonempty_retained
  exact Finset.sum_pos' (fun ω hω ↦ (h.2.2.1 ω hω).le) ⟨ω₀, hω₀, h.2.2.1 ω₀ hω₀⟩

theorem IsEfficientLCC.sum_prob_lt_one [Fintype Ω] {ψ ψ' : H}
    {E : Ω → (H →L[ℂ] H)} {S : Finset Ω} (h : IsEfficientLCC ψ ψ' E S) :
    ∑ ω ∈ S, outcomeProb ψ E ω < 1 := by
  have hpos := h.sum_prob_pos
  have hcap := h.2.2.2.2
  rw [compressionCapacity_def, one_lt_inv₀ hpos] at hcap
  exact hcap

end CompressionMetrics

end Papers.arxiv_2311_06679
