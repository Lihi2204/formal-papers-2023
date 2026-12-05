module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Gereon Koßmann, Timo
   Ziegler, René Schwonnek, "Elementary Proof of QAOA Convergence", arXiv:2302.04968,
   https://arxiv.org/abs/2302.04968, DOI: https://doi.org/10.1088/1367-2630/ad59bb. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Core Definitions for Elementary Proof of QAOA Convergence

This module defines the mathematical objects from Sections II–IV of
Binkowski, Koßmann, Ziegler, and Schwonnek, *Elementary Proof of QAOA Convergence*
(`arXiv:2302.04968`), on canonical Mathlib and TauCeti carriers:

- Combinatorial optimization problems (COPs) over bit strings `Z(N) = Fin N → Bool`
  (`CombinatorialOptProblem`), feasible and optimal solution spaces (`solutionSpace`,
  `optimalSpace`), and objective Hamiltonians (`objectiveHamiltonian`).
- Linearly interpolating Hamiltonians (`linearInterpHamiltonian`) and the quasi-adiabatic time
  evolution (`quasiAdiabaticEvolution`) built via `TauCeti.dysonSeriesLeft`.
- Phase separator Hamiltonians and gates (`IsPhaseSeparatorHamiltonian`, `phaseSeparatorGate`,
  Definition 1 / `\label{definition:PhaseSeparator}`).
- Matrix irreducibility via coordinate subspaces (`IsCoordIrreducible`, Definition 3 /
  `\label{definition:Irreducibility}`) and entrywise non-negativity for complex matrices
  (`IsEntrywiseNonnegComplex`).
- Mixer Hamiltonians (`IsMixerHamiltonian`, Definition 5 / `\label{definition:Mixer}`), mixing
  families (`IsMixingFamily`, Definition 8 / `\label{definition:MixingFamily}`), and simultaneous
  and sequential QAOA mixers (`simultaneousMixer`, `sequentialMixer`, Definition 10 /
  `\label{definition:Mixer2}`).
- Standard QAOA building blocks (`uniformSuperposition`, `pauliXAt`, `standardQAOAMixer`,
  `qaoaCircuit`, `qaoaState`, `qaoaExpectation`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix
open Complex

namespace Papers.arxiv_2302_04968

/-! ### Bit strings and `N`-qubit Hilbert space -/

/-- Bit strings of length `N`, denoted `Z(N) = {0, 1}^N` in Section II.1. -/
abbrev BitString (N : ℕ) : Type := Fin N → Bool

/-- The `N`-qubit Hilbert space `ℋ := ℂ^{2^N}` modeled as `EuclideanSpace ℂ (BitString N)`. -/
abbrev QubitSpace (N : ℕ) : Type := EuclideanSpace ℂ (BitString N)

/-- The computational orthonormal basis `{|z⟩ : z ∈ Z(N)}` of `QubitSpace N`. -/
def compBasis (N : ℕ) : OrthonormalBasis (BitString N) ℂ (QubitSpace N) :=
  EuclideanSpace.basisFun (BitString N) ℂ

/-- The computational basis state `|z⟩` for a bit string `z : BitString N`. -/
def ket {N : ℕ} (z : BitString N) : QubitSpace N :=
  compBasis N z

@[simp]
theorem ket_apply {N : ℕ} (z w : BitString N) :
    ket z w = if w = z then 1 else 0 := by
  simp [ket, compBasis, EuclideanSpace.basisFun_apply, PiLp.single_apply]

@[simp]
theorem inner_ket_left {N : ℕ} (z : BitString N) (ψ : QubitSpace N) :
    ⟪ket z, ψ⟫_ℂ = ψ z := by
  have h := (compBasis N).repr_apply_apply ψ z
  simpa [ket, compBasis] using h.symm

theorem inner_ket_ket {N : ℕ} (z w : BitString N) :
    ⟪ket z, ket w⟫_ℂ = if z = w then 1 else 0 := by
  rw [inner_ket_left, ket_apply, eq_comm]

theorem norm_ket {N : ℕ} (z : BitString N) : ‖ket z‖ = 1 :=
  (compBasis N).orthonormal.1 z

theorem ket_ne_zero {N : ℕ} (z : BitString N) : ket z ≠ 0 := by
  intro h
  have := norm_ket z
  simp [h] at this

theorem sum_inner_ket_smul {N : ℕ} (ψ : QubitSpace N) :
    ∑ z : BitString N, (ψ z) • ket z = ψ := by
  have h := (compBasis N).sum_repr' ψ
  refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans h
  rw [← inner_ket_left z ψ, ket]

/-! ### Combinatorial optimization problems and quantum encoding -/

/-- A combinatorial optimization problem (COP) of size `N` (Section II.1): maximize an objective
function `f : Z(N) → ℝ` over a nonempty feasible set `S ⊆ Z(N)`. -/
@[ext]
structure CombinatorialOptProblem (N : ℕ) where
  /-- Classical objective function `f : Z(N) → ℝ`. -/
  objective : BitString N → ℝ
  /-- Set `S ⊆ Z(N)` of feasible bit strings. -/
  feasible : Set (BitString N)
  /-- Nonemptiness of the feasible set `S`, required for `max_{z ∈ S} f(z)` to be defined. -/
  nonempty_feasible : feasible.Nonempty

/-- The set `S_max ⊆ S` of feasible bit strings maximizing `P.objective`. -/
def optimalSet {N : ℕ} (P : CombinatorialOptProblem N) : Set (BitString N) :=
  {z ∈ P.feasible | ∀ w ∈ P.feasible, P.objective w ≤ P.objective z}

theorem mem_optimalSet_iff {N : ℕ} {P : CombinatorialOptProblem N} {z : BitString N} :
    z ∈ optimalSet P ↔ z ∈ P.feasible ∧ ∀ w ∈ P.feasible, P.objective w ≤ P.objective z :=
  Iff.rfl

theorem optimalSet_subset_feasible {N : ℕ} (P : CombinatorialOptProblem N) :
    optimalSet P ⊆ P.feasible :=
  fun _ hz ↦ hz.1

theorem optimalSet_nonempty {N : ℕ} (P : CombinatorialOptProblem N) :
    (optimalSet P).Nonempty := by
  have hfin : P.feasible.Finite := Set.toFinite P.feasible
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr P.nonempty_feasible
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image hfin.toFinset P.objective hne
  exact ⟨z, hfin.mem_toFinset.mp hz, fun w hw ↦ hmax w (hfin.mem_toFinset.mpr hw)⟩

/-- The feasible solution space `𝒮 := span{|z⟩ : z ∈ S} ⊆ ℋ` (Equation (3)). -/
def solutionSpace {N : ℕ} (P : CombinatorialOptProblem N) : Submodule ℂ (QubitSpace N) :=
  Submodule.span ℂ (ket '' P.feasible)

/-- The optimal solution space `𝒮_max := span{|z⟩ : z ∈ S_max} ⊆ 𝒮` (Equation (3)). -/
def optimalSpace {N : ℕ} (P : CombinatorialOptProblem N) : Submodule ℂ (QubitSpace N) :=
  Submodule.span ℂ (ket '' optimalSet P)

theorem optimalSpace_le_solutionSpace {N : ℕ} (P : CombinatorialOptProblem N) :
    optimalSpace P ≤ solutionSpace P :=
  Submodule.span_mono (Set.image_mono (optimalSet_subset_feasible P))

theorem ket_mem_solutionSpace {N : ℕ} {P : CombinatorialOptProblem N} {z : BitString N}
    (hz : z ∈ P.feasible) : ket z ∈ solutionSpace P :=
  Submodule.subset_span ⟨z, hz, rfl⟩

theorem ket_mem_optimalSpace {N : ℕ} {P : CombinatorialOptProblem N} {z : BitString N}
    (hz : z ∈ optimalSet P) : ket z ∈ optimalSpace P :=
  Submodule.subset_span ⟨z, hz, rfl⟩

theorem mem_span_ket_iff {N : ℕ} (A : Set (BitString N)) (ψ : QubitSpace N) :
    ψ ∈ Submodule.span ℂ (ket '' A) ↔ ∀ z, z ∉ A → ψ z = 0 := by
  classical
  constructor
  · intro hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨w, hw, rfl⟩ z hz
      have hzw : z ≠ w := fun h ↦ hz (h ▸ hw)
      simp [hzw]
    · intro z _
      simp
    · intro x y _ _ hx hy z hz
      simp [hx z hz, hy z hz]
    · intro c x _ hx z hz
      simp [hx z hz]
  · intro hψ
    rw [← sum_inner_ket_smul ψ]
    refine Submodule.sum_mem _ fun z _ ↦ ?_
    by_cases hz : z ∈ A
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hz, rfl⟩)
    · simp [hψ z hz]

theorem mem_solutionSpace_iff {N : ℕ} (P : CombinatorialOptProblem N) (ψ : QubitSpace N) :
    ψ ∈ solutionSpace P ↔ ∀ z, z ∉ P.feasible → ψ z = 0 :=
  mem_span_ket_iff P.feasible ψ

theorem mem_optimalSpace_iff {N : ℕ} (P : CombinatorialOptProblem N) (ψ : QubitSpace N) :
    ψ ∈ optimalSpace P ↔ ∀ z, z ∉ optimalSet P → ψ z = 0 :=
  mem_span_ket_iff (optimalSet P) ψ

theorem solutionSpace_ne_bot {N : ℕ} (P : CombinatorialOptProblem N) :
    solutionSpace P ≠ ⊥ := by
  obtain ⟨z, hz⟩ := P.nonempty_feasible
  intro h
  have hmem := ket_mem_solutionSpace hz
  rw [h, Submodule.mem_bot] at hmem
  exact ket_ne_zero z hmem

/-- A coordinate subspace of `solutionSpace P` spanned by `{|z⟩ : z ∈ J}` for `J ⊆ P.feasible`. -/
def feasibleCoordSubspace {N : ℕ} (P : CombinatorialOptProblem N)
    (J : Set P.feasible) : Submodule ℂ (QubitSpace N) :=
  Submodule.span ℂ ((fun z : P.feasible ↦ ket z.1) '' J)

theorem feasibleCoordSubspace_le_solutionSpace {N : ℕ} (P : CombinatorialOptProblem N)
    (J : Set P.feasible) : feasibleCoordSubspace P J ≤ solutionSpace P := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨z, _, rfl⟩
  exact ket_mem_solutionSpace z.2

theorem mem_feasibleCoordSubspace_iff {N : ℕ} (P : CombinatorialOptProblem N)
    (J : Set P.feasible) (ψ : QubitSpace N) :
    ψ ∈ feasibleCoordSubspace P J ↔
      (∀ z, z ∉ P.feasible → ψ z = 0) ∧ (∀ z : P.feasible, z ∉ J → ψ z.1 = 0) := by
  have hset : (fun z : P.feasible ↦ ket z.1) '' J = ket '' (Subtype.val '' J) := by
    ext x
    simp
  rw [feasibleCoordSubspace, hset, mem_span_ket_iff]
  constructor
  · intro h
    refine ⟨fun z hz ↦ h z ?_, fun z hz ↦ h z.1 ?_⟩
    · rintro ⟨w, _, rfl⟩
      exact hz w.2
    · rintro ⟨w, hw, hEq⟩
      exact hz (Subtype.ext hEq ▸ hw)
  · rintro ⟨h1, h2⟩ z hz
    by_cases hzf : z ∈ P.feasible
    · exact h2 ⟨z, hzf⟩ fun hmem ↦ hz ⟨⟨z, hzf⟩, hmem, rfl⟩
    · exact h1 z hzf

theorem feasibleCoordSubspace_eq_bot_iff {N : ℕ} (P : CombinatorialOptProblem N)
    (J : Set P.feasible) : feasibleCoordSubspace P J = ⊥ ↔ J = ∅ := by
  constructor
  · intro h
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    have hmem : ket z.1 ∈ feasibleCoordSubspace P J := Submodule.subset_span ⟨z, hz, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact ket_ne_zero z.1 hmem
  · rintro rfl
    simp [feasibleCoordSubspace]

theorem feasibleCoordSubspace_eq_solutionSpace_iff {N : ℕ} (P : CombinatorialOptProblem N)
    (J : Set P.feasible) : feasibleCoordSubspace P J = solutionSpace P ↔ J = Set.univ := by
  constructor
  · intro h
    ext z
    simp only [Set.mem_univ, iff_true]
    have hmem : ket z.1 ∈ feasibleCoordSubspace P J := h ▸ ket_mem_solutionSpace z.2
    by_contra hz
    have h0 := ((mem_feasibleCoordSubspace_iff P J (ket z.1)).mp hmem).2 z hz
    simp at h0
  · rintro rfl
    simp only [feasibleCoordSubspace, solutionSpace]
    congr 1
    ext x
    simp

/-! ### Diagonal operators, objective Hamiltonian, and largest eigenvalues -/

/-- The classical diagonal Hamiltonian `∑_z d(z) |z⟩⟨z|` on `QubitSpace N` for `d : Z(N) → ℝ`. -/
def diagHamiltonian {N : ℕ} (d : BitString N → ℝ) : QubitSpace N →L[ℂ] QubitSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun z ↦ (d z : ℂ) * ψ z)
      map_add' := fun ψ φ ↦ by
        ext z
        simp [mul_add]
      map_smul' := fun c ψ ↦ by
        ext z
        simp [mul_left_comm] }

@[simp]
theorem diagHamiltonian_apply {N : ℕ} (d : BitString N → ℝ) (ψ : QubitSpace N) (z : BitString N) :
    diagHamiltonian d ψ z = (d z : ℂ) * ψ z := by
  simp [diagHamiltonian]

theorem diagHamiltonian_ket {N : ℕ} (d : BitString N → ℝ) (z : BitString N) :
    diagHamiltonian d (ket z) = (d z : ℂ) • ket z := by
  ext w
  by_cases h : w = z <;> simp [h]

theorem isSelfAdjoint_diagHamiltonian {N : ℕ} (d : BitString N → ℝ) :
    IsSelfAdjoint (diagHamiltonian d) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change φ z * star ((diagHamiltonian d ψ) z) = (diagHamiltonian d φ) z * star (ψ z)
  rw [diagHamiltonian_apply, diagHamiltonian_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- The objective Hamiltonian `C := ∑_{z ∈ Z(N)} f(z) |z⟩⟨z|` (Equation (2)). -/
def objectiveHamiltonian {N : ℕ} (f : BitString N → ℝ) : QubitSpace N →L[ℂ] QubitSpace N :=
  diagHamiltonian f

theorem objectiveHamiltonian_apply {N : ℕ} (f : BitString N → ℝ) (ψ : QubitSpace N)
    (z : BitString N) : objectiveHamiltonian f ψ z = (f z : ℂ) * ψ z :=
  diagHamiltonian_apply f ψ z

theorem isSelfAdjoint_objectiveHamiltonian {N : ℕ} (f : BitString N → ℝ) :
    IsSelfAdjoint (objectiveHamiltonian f) :=
  isSelfAdjoint_diagHamiltonian f

/-- Predicate that a bounded operator `H` on `QubitSpace N` is diagonal in the computational
basis: `⟨z | H | w⟩ = 0` for all `z ≠ w`. -/
def IsDiagonalInCompBasis {N : ℕ} (H : QubitSpace N →L[ℂ] QubitSpace N) : Prop :=
  ∀ z w : BitString N, z ≠ w → ⟪ket z, H (ket w)⟫_ℂ = 0

theorem isDiagonalInCompBasis_diagHamiltonian {N : ℕ} (d : BitString N → ℝ) :
    IsDiagonalInCompBasis (diagHamiltonian d) := by
  intro z w hzw
  simp [diagHamiltonian_ket, hzw]

theorem isDiagonalInCompBasis_iff_exists_diag {N : ℕ} {H : QubitSpace N →L[ℂ] QubitSpace N}
    (hsa : IsSelfAdjoint H) :
    IsDiagonalInCompBasis H ↔ ∃ d : BitString N → ℝ, H = diagHamiltonian d := by
  constructor
  · intro hdiag
    set d : BitString N → ℝ := fun z ↦ (⟪ket z, H (ket z)⟫_ℂ).re
    refine ⟨d, ?_⟩
    ext ψ z
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
    have hreal : ∀ w, (⟪ket w, H (ket w)⟫_ℂ).im = 0 := fun w ↦ by
      have hconj := hsym.conj_inner_sym (ket w) (ket w)
      have hsym' : ⟪(H : QubitSpace N →ₗ[ℂ] QubitSpace N) (ket w), ket w⟫_ℂ =
          ⟪ket w, H (ket w)⟫_ℂ := hsym (ket w) (ket w)
      rw [hsym'] at hconj
      have := congrArg Complex.im hconj
      simp only [Complex.conj_im] at this
      linarith
    have hket : ∀ w, H (ket w) = (d w : ℂ) • ket w := fun w ↦ by
      ext u
      rw [← inner_ket_left]
      by_cases huw : u = w
      · subst huw
        simp only [PiLp.smul_apply, ket_apply, ↓reduceIte, smul_eq_mul, mul_one]
        exact Complex.ext rfl (hreal u)
      · rw [hdiag u w huw]
        change (0 : ℂ) = (d w : ℂ) * ket w u
        rw [ket_apply, ite_eq_right_iff.mpr fun h ↦ (huw h).elim, mul_zero]
    rw [← inner_ket_left z (H ψ)]
    conv_lhs => rw [← sum_inner_ket_smul ψ]
    rw [map_sum, inner_sum, diagHamiltonian_apply]
    simp only [map_smul, hket, inner_smul_right, inner_ket_ket, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  · rintro ⟨d, rfl⟩
    exact isDiagonalInCompBasis_diagHamiltonian d

theorem preserves_solutionSpace_of_isDiagonal {N : ℕ} (P : CombinatorialOptProblem N)
    {H : QubitSpace N →L[ℂ] QubitSpace N} (hsa : IsSelfAdjoint H)
    (hdiag : IsDiagonalInCompBasis H) :
    ∀ ψ ∈ solutionSpace P, H ψ ∈ solutionSpace P := by
  obtain ⟨d, rfl⟩ := (isDiagonalInCompBasis_iff_exists_diag hsa).mp hdiag
  intro ψ hψ
  rw [mem_solutionSpace_iff] at hψ ⊢
  intro z hz
  simp [hψ z hz]

/-! ### Eigenvalues and highest energy states on a subspace -/

/-- `μ : ℝ` is a real eigenvalue of `H` restricted to a subspace `U`. -/
def HasRealEigenvalueOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →L[ℂ] E) (U : Submodule ℂ E) (μ : ℝ) : Prop :=
  ∃ v ∈ U, v ≠ 0 ∧ H v = (μ : ℂ) • v

theorem hasRealEigenvalueOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : E →L[ℂ] E} {U : Submodule ℂ E} {μ : ℝ} :
    HasRealEigenvalueOn H U μ ↔ ∃ v ∈ U, v ≠ 0 ∧ H v = (μ : ℂ) • v :=
  Iff.rfl

/-- `μ : ℝ` is the largest real eigenvalue of `H` restricted to `U`. -/
structure IsLargestEigenvalueOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →L[ℂ] E) (U : Submodule ℂ E) (μ : ℝ) : Prop where
  /-- `μ` is a real eigenvalue of `H` on `U`. -/
  hasEigenvalue : HasRealEigenvalueOn H U μ
  /-- Every real eigenvalue `ν` of `H` on `U` satisfies `ν ≤ μ`. -/
  le_largest : ∀ ν : ℝ, HasRealEigenvalueOn H U ν → ν ≤ μ

theorem IsLargestEigenvalueOn.unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : E →L[ℂ] E} {U : Submodule ℂ E} {μ₁ μ₂ : ℝ}
    (h₁ : IsLargestEigenvalueOn H U μ₁) (h₂ : IsLargestEigenvalueOn H U μ₂) :
    μ₁ = μ₂ :=
  le_antisymm (h₂.le_largest μ₁ h₁.hasEigenvalue) (h₁.le_largest μ₂ h₂.hasEigenvalue)

/-- The `μ`-eigenspace of `H` inside a subspace `U`: `{v ∈ U | H v = μ • v}`. -/
def eigenspaceOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →L[ℂ] E) (U : Submodule ℂ E) (μ : ℝ) : Submodule ℂ E :=
  U ⊓ LinearMap.ker (H.toLinearMap - (μ : ℂ) • LinearMap.id)

theorem mem_eigenspaceOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : E →L[ℂ] E} {U : Submodule ℂ E} {μ : ℝ} {v : E} :
    v ∈ eigenspaceOn H U μ ↔ v ∈ U ∧ H v = (μ : ℂ) • v := by
  simp [eigenspaceOn, sub_eq_zero]

/-- `ψ` is a highest energy state of `H` restricted to `U`: it belongs to the eigenspace
corresponding to the largest real eigenvalue of `H|_U`. -/
def IsHighestEnergyStateOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →L[ℂ] E) (U : Submodule ℂ E) (ψ : E) : Prop :=
  ∃ μ : ℝ, IsLargestEigenvalueOn H U μ ∧ ψ ∈ eigenspaceOn H U μ

theorem isHighestEnergyStateOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : E →L[ℂ] E} {U : Submodule ℂ E} {ψ : E} :
    IsHighestEnergyStateOn H U ψ ↔
      ∃ μ : ℝ, IsLargestEigenvalueOn H U μ ∧ ψ ∈ eigenspaceOn H U μ :=
  Iff.rfl

theorem exists_isLargestEigenvalueOn_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    {H : E →L[ℂ] E} (hsa : IsSelfAdjoint H)
    {U : Submodule ℂ E} (hU_ne : U ≠ ⊥) (hU_inv : ∀ v ∈ U, H v ∈ U) :
    ∃ μ : ℝ, IsLargestEigenvalueOn H U μ := by
  let T : Module.End ℂ U := H.toLinearMap.restrict hU_inv
  have hTsym : T.IsSymmetric := fun x y ↦
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa x.1 y.1
  have hpos : 0 < Module.finrank ℂ U := by
    have hnt : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU_ne
    exact Module.finrank_pos
  let n := Module.finrank ℂ U
  have hn : Module.finrank ℂ U = n := rfl
  have _ : NeZero n := ⟨hpos.ne'⟩
  let μ₀ : ℝ := hTsym.eigenvalues hn ⟨0, hpos⟩
  refine ⟨μ₀, ?_, ?_⟩
  · have heig := hTsym.hasEigenvector_eigenvectorBasis hn ⟨0, hpos⟩
    refine ⟨(hTsym.eigenvectorBasis hn ⟨0, hpos⟩ : U).1, (hTsym.eigenvectorBasis hn ⟨0, hpos⟩).2,
      ?_, ?_⟩
    · intro h0
      exact heig.2 (Subtype.ext h0)
    · exact congrArg Subtype.val (hTsym.apply_eigenvectorBasis hn ⟨0, hpos⟩)
  · intro ν ⟨v, hvU, hv0, hHv⟩
    have hhas : Module.End.HasEigenvalue T (ν : ℂ) := by
      refine Module.End.hasEigenvalue_iff.mpr ?_
      intro hbot
      have hmem : (⟨v, hvU⟩ : U) ∈ Module.End.eigenspace T (ν : ℂ) := by
        rw [Module.End.mem_eigenspace_iff]
        exact Subtype.ext hHv
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv0 (congrArg Subtype.val hmem)
    obtain ⟨i, hi⟩ := hTsym.exists_eigenvalues_eq hn hhas
    have hνeq : hTsym.eigenvalues hn i = ν := Complex.ofReal_injective hi
    rw [← hνeq]
    exact hTsym.eigenvalues_antitone hn (Fin.zero_le i)

/-! ### Phase separator Hamiltonian (Definition 1) -/

/-- A self-adjoint operator `H` is a *phase separator Hamiltonian* for a COP `P`
(Definition 1):
1. `H` is diagonal in the computational basis;
2. the eigenspace of `H|_𝒮` corresponding to its largest eigenvalue is `𝒮_max`. -/
structure IsPhaseSeparatorHamiltonian {N : ℕ} (P : CombinatorialOptProblem N)
    (H : QubitSpace N →L[ℂ] QubitSpace N) : Prop where
  /-- `H` is a self-adjoint Hamiltonian. -/
  isSelfAdjoint : IsSelfAdjoint H
  /-- `H` is diagonal in the computational basis. -/
  isDiagonal : IsDiagonalInCompBasis H
  /-- The eigenspace of `H|_𝒮` for its largest real eigenvalue equals `𝒮_max`. -/
  exists_largest_eigenspace : ∃ μ : ℝ, IsLargestEigenvalueOn H (solutionSpace P) μ ∧
    eigenspaceOn H (solutionSpace P) μ = optimalSpace P

/-- The parametrized phase separator gate `U_P(H, γ) := exp(-i γ H)` (Equation (10)). -/
def phaseSeparatorGate {N : ℕ} (H : QubitSpace N →L[ℂ] QubitSpace N) (γ : ℝ) :
    QubitSpace N →L[ℂ] QubitSpace N :=
  NormedSpace.exp ((-Complex.I * (γ : ℂ)) • H)

theorem phaseSeparatorGate_eq {N : ℕ} (H : QubitSpace N →L[ℂ] QubitSpace N) (γ : ℝ) :
    phaseSeparatorGate H γ = NormedSpace.exp ((-Complex.I * (γ : ℂ)) • H) := by
  rfl

theorem objectiveHamiltonian_isPhaseSeparator {N : ℕ} (P : CombinatorialOptProblem N) :
    IsPhaseSeparatorHamiltonian P (objectiveHamiltonian P.objective) := by
  refine ⟨isSelfAdjoint_objectiveHamiltonian P.objective,
    isDiagonalInCompBasis_diagHamiltonian P.objective, ?_⟩
  obtain ⟨z₀, hz₀⟩ := optimalSet_nonempty P
  refine ⟨P.objective z₀, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨ket z₀, ket_mem_solutionSpace hz₀.1, ket_ne_zero z₀,
      diagHamiltonian_ket P.objective z₀⟩
  · rintro ν ⟨v, hvS, hv0, hHv⟩
    have hnz : ∃ z, v z ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (by ext z; exact h z)
    obtain ⟨z, hz⟩ := hnz
    have hzf : z ∈ P.feasible := by
      by_contra hnot
      exact hz ((mem_solutionSpace_iff P v).mp hvS z hnot)
    have hval := congrArg (fun ψ : QubitSpace N ↦ ψ z) hHv
    simp only [objectiveHamiltonian, diagHamiltonian_apply, PiLp.smul_apply, smul_eq_mul] at hval
    have heq : (P.objective z : ℂ) = (ν : ℂ) := mul_right_cancel₀ hz hval
    rw [← Complex.ofReal_injective heq]
    exact hz₀.2 z hzf
  · ext ψ
    rw [mem_eigenspaceOn_iff, mem_solutionSpace_iff, mem_optimalSpace_iff]
    constructor
    · rintro ⟨hψS, hHv⟩ z hzopt
      by_cases hzf : z ∈ P.feasible
      · have hval := congrArg (fun φ : QubitSpace N ↦ φ z) hHv
        simp only [objectiveHamiltonian, diagHamiltonian_apply, PiLp.smul_apply,
          smul_eq_mul] at hval
        by_contra hψz
        have heq : P.objective z = P.objective z₀ :=
          Complex.ofReal_injective (mul_right_cancel₀ hψz hval)
        exact hzopt ⟨hzf, fun w hw ↦ heq ▸ hz₀.2 w hw⟩
      · exact hψS z hzf
    · intro hψ
      refine ⟨fun z hzf ↦ hψ z fun hopt ↦ hzf hopt.1, ?_⟩
      ext z
      simp only [objectiveHamiltonian, diagHamiltonian_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hzopt : z ∈ optimalSet P
      · have heq : P.objective z = P.objective z₀ :=
          le_antisymm (hz₀.2 z hzopt.1) (hzopt.2 z₀ hz₀.1)
        rw [heq]
      · simp [hψ z hzopt]

/-! ### Coordinate subspaces, matrix irreducibility (Definition 3), and entrywise non-negativity -/

/-- The coordinate subspace of `ι → ℂ` spanned by `{e_j : j ∈ J}`. -/
def coordSubspace {ι : Type*} [DecidableEq ι] (J : Set ι) : Submodule ℂ (ι → ℂ) :=
  Submodule.span ℂ ((fun j : ι ↦ Pi.single j (1 : ℂ)) '' J)

theorem mem_coordSubspace_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    (J : Set ι) (v : ι → ℂ) :
    v ∈ coordSubspace J ↔ ∀ i, i ∉ J → v i = 0 := by
  have _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, hj, rfl⟩ i hi
      simp [show i ≠ j from fun h ↦ hi (h ▸ hj)]
    · intro i _
      simp
    · intro x y _ _ hx hy i hi
      simp [hx i hi, hy i hi]
    · intro c x _ hx i hi
      simp [hx i hi]
  · intro hv
    have hvsum : v = ∑ j : ι, v j • Pi.single j (1 : ℂ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hvsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j ∈ J
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · simp [hv j hj]

/-- A complex matrix `A ∈ ℂ^{ι × ι}` is *irreducible* (Definition 3) iff the only `A`-invariant
coordinate subspaces of `ι → ℂ` are `{0}` and `⊤`. -/
def IsCoordIrreducible {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  ∀ J : Set ι, (∀ v ∈ coordSubspace J, A *ᵥ v ∈ coordSubspace J) →
    coordSubspace J = ⊥ ∨ coordSubspace J = ⊤

theorem isCoordIrreducible_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    IsCoordIrreducible A ↔
      ∀ J : Set ι, J.Nonempty → J ≠ Set.univ → ∃ j ∈ J, ∃ i ∉ J, A i j ≠ 0 := by
  have hbot : ∀ J : Set ι, coordSubspace J = ⊥ ↔ J = ∅ := fun J ↦ by
    constructor
    · intro h
      ext j
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hj
      have hmem : Pi.single j (1 : ℂ) ∈ coordSubspace J := Submodule.subset_span ⟨j, hj, rfl⟩
      rw [h, Submodule.mem_bot] at hmem
      have := congrFun hmem j
      simp at this
    · rintro rfl
      simp [coordSubspace]
  have htop : ∀ J : Set ι, coordSubspace J = ⊤ ↔ J = Set.univ := fun J ↦ by
    constructor
    · intro h
      ext j
      simp only [Set.mem_univ, iff_true]
      have hmem : Pi.single j (1 : ℂ) ∈ coordSubspace J := h ▸ Submodule.mem_top
      by_contra hj
      have := (mem_coordSubspace_iff J _).mp hmem j hj
      simp at this
    · rintro rfl
      rw [Submodule.eq_top_iff']
      intro v
      rw [mem_coordSubspace_iff]
      intro i hi
      exact (hi (Set.mem_univ i)).elim
  have hinv : ∀ J : Set ι,
      (∀ v ∈ coordSubspace J, A *ᵥ v ∈ coordSubspace J) ↔
        ∀ j ∈ J, ∀ i ∉ J, A i j = 0 := fun J ↦ by
    constructor
    · intro h j hj i hi
      have hmem := h (Pi.single j 1) (Submodule.subset_span ⟨j, hj, rfl⟩)
      have h0 := (mem_coordSubspace_iff J _).mp hmem i hi
      simpa [Matrix.mulVec_single] using h0
    · intro h v hv
      rw [mem_coordSubspace_iff] at hv ⊢
      intro i hi
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j ∈ J
      · simp [h j hj i hi]
      · simp [hv j hj]
  constructor
  · intro hirr J hne hnu
    by_contra hno
    push Not at hno
    rcases hirr J ((hinv J).mpr hno) with hb | ht
    · exact hne.ne_empty ((hbot J).mp hb)
    · exact hnu ((htop J).mp ht)
  · intro h J hJ
    by_cases hne : J.Nonempty
    · by_cases hnu : J = Set.univ
      · exact Or.inr ((htop J).mpr hnu)
      · obtain ⟨j, hj, i, hi, hij⟩ := h J hne hnu
        exact (hij ((hinv J).mp hJ j hj i hi)).elim
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact Or.inl ((hbot J).mpr hne)

/-- A complex matrix `A ∈ ℂ^{ι × ι}` is component-wise non-negative iff every entry is a
non-negative real number. -/
def IsEntrywiseNonnegComplex {ι : Type*} (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j : ι, (A i j).im = 0 ∧ 0 ≤ (A i j).re

theorem isEntrywiseNonnegComplex_iff {ι : Type*} {A : Matrix ι ι ℂ} :
    IsEntrywiseNonnegComplex A ↔ ∀ i j : ι, (A i j).im = 0 ∧ 0 ≤ (A i j).re :=
  Iff.rfl

/-- The real matrix obtained by taking real parts of a complex matrix. -/
def realPartMatrix {ι : Type*} (A : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  A.map Complex.re

@[simp]
theorem realPartMatrix_apply {ι : Type*} (A : Matrix ι ι ℂ) (i j : ι) :
    realPartMatrix A i j = (A i j).re := by
  simp [realPartMatrix]

theorem map_ofReal_realPartMatrix {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : IsEntrywiseNonnegComplex A) :
    (realPartMatrix A).map Complex.ofReal = A := by
  ext i j
  exact Complex.ext rfl (hA i j).1.symm

theorem realPartMatrix_nonneg {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : IsEntrywiseNonnegComplex A) (i j : ι) :
    0 ≤ realPartMatrix A i j :=
  (hA i j).2

/-! ### Matrix representation on `solutionSpace P`, mixer Hamiltonians, and mixing families -/

/-- The matrix representation of an operator `H` restricted to `solutionSpace P` in the
computational basis `{|z⟩ : z ∈ S}`: `(feasibleMatrix P H) z w = ⟨z | H | w⟩`. -/
def feasibleMatrix {N : ℕ} (P : CombinatorialOptProblem N)
    (H : QubitSpace N →L[ℂ] QubitSpace N) : Matrix P.feasible P.feasible ℂ :=
  Matrix.of fun z w ↦ ⟪ket z.1, H (ket w.1)⟫_ℂ

@[simp]
theorem feasibleMatrix_apply {N : ℕ} (P : CombinatorialOptProblem N)
    (H : QubitSpace N →L[ℂ] QubitSpace N) (z w : P.feasible) :
    feasibleMatrix P H z w = ⟪ket z.1, H (ket w.1)⟫_ℂ := by
  simp [feasibleMatrix]

@[simp]
theorem feasibleMatrix_add {N : ℕ} (P : CombinatorialOptProblem N)
    (H₁ H₂ : QubitSpace N →L[ℂ] QubitSpace N) :
    feasibleMatrix P (H₁ + H₂) = feasibleMatrix P H₁ + feasibleMatrix P H₂ := by
  ext z w
  simp [inner_add_right]

@[simp]
theorem feasibleMatrix_smul {N : ℕ} (P : CombinatorialOptProblem N) (c : ℂ)
    (H : QubitSpace N →L[ℂ] QubitSpace N) :
    feasibleMatrix P (c • H) = c • feasibleMatrix P H := by
  ext z w
  simp [inner_smul_right]

@[simp]
theorem feasibleMatrix_sum {N : ℕ} (P : CombinatorialOptProblem N) {ι : Type*} (s : Finset ι)
    (B : ι → QubitSpace N →L[ℂ] QubitSpace N) :
    feasibleMatrix P (∑ i ∈ s, B i) = ∑ i ∈ s, feasibleMatrix P (B i) := by
  ext z w
  simp [Matrix.sum_apply, inner_sum]

theorem feasibleMatrix_isHermitian {N : ℕ} (P : CombinatorialOptProblem N)
    {H : QubitSpace N →L[ℂ] QubitSpace N} (hsa : IsSelfAdjoint H) :
    (feasibleMatrix P H).IsHermitian := by
  ext z w
  simp only [Matrix.conjTranspose_apply, feasibleMatrix_apply, star_def]
  rw [inner_conj_symm]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa (ket z.1) (ket w.1)

/-- A self-adjoint operator `B` is a *mixer Hamiltonian* for a COP `P` (Definition 5) iff
`B(𝒮) ⊆ 𝒮` and `B|_𝒮` is component-wise non-negative and irreducible in the computational
basis. -/
structure IsMixerHamiltonian {N : ℕ} (P : CombinatorialOptProblem N)
    (B : QubitSpace N →L[ℂ] QubitSpace N) : Prop where
  /-- `B` is a self-adjoint Hamiltonian. -/
  isSelfAdjoint : IsSelfAdjoint B
  /-- `B` preserves the feasible solution space `𝒮`. -/
  preserves_solutionSpace : ∀ ψ ∈ solutionSpace P, B ψ ∈ solutionSpace P
  /-- `B|_𝒮` is component-wise non-negative in the computational basis. -/
  entrywise_nonneg : IsEntrywiseNonnegComplex (feasibleMatrix P B)
  /-- `B|_𝒮` is irreducible in the computational basis. -/
  irreducible :
    let _ : Fintype P.feasible := Fintype.ofFinite P.feasible
    IsCoordIrreducible (feasibleMatrix P B)

/-- A finite family of self-adjoint operators `{B_i}_{i : Fin k}` is a *mixing family* for a COP `P`
(Definition 8) iff each `B_i` preserves `𝒮`, each `B_i|_𝒮` is
component-wise non-negative in the computational basis, and any coordinate subspace of `𝒮` left
invariant by every `B_i` is trivial (`⊥` or `𝒮`). -/
structure IsMixingFamily {N k : ℕ} (P : CombinatorialOptProblem N)
    (B : Fin k → QubitSpace N →L[ℂ] QubitSpace N) : Prop where
  /-- Every `B_i` is self-adjoint. -/
  isSelfAdjoint : ∀ i, IsSelfAdjoint (B i)
  /-- Every `B_i` preserves `𝒮`. -/
  preserves_solutionSpace : ∀ i, ∀ ψ ∈ solutionSpace P, B i ψ ∈ solutionSpace P
  /-- Every `B_i|_𝒮` is component-wise non-negative in the computational basis. -/
  entrywise_nonneg : ∀ i, IsEntrywiseNonnegComplex (feasibleMatrix P (B i))
  /-- Any coordinate subspace of `𝒮` invariant under all `B_i` is trivial. -/
  trivial_invariant_coordSubspace : ∀ J : Set P.feasible,
    (∀ i, ∀ ψ ∈ feasibleCoordSubspace P J, B i ψ ∈ feasibleCoordSubspace P J) →
    feasibleCoordSubspace P J = ⊥ ∨ feasibleCoordSubspace P J = solutionSpace P

/-- The parametrized *simultaneous mixer* `U_{M, 0}(H, β) := exp(-i β ∑_i H_i)`
(Definition 10, Equation (16)). -/
def simultaneousMixer {N k : ℕ} (B : Fin k → QubitSpace N →L[ℂ] QubitSpace N) (β : ℝ) :
    QubitSpace N →L[ℂ] QubitSpace N :=
  NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ i : Fin k, B i)

theorem simultaneousMixer_eq {N k : ℕ} (B : Fin k → QubitSpace N →L[ℂ] QubitSpace N) (β : ℝ) :
    simultaneousMixer B β = NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ i : Fin k, B i) := by
  rfl

/-- The parametrized *sequential mixer* `U_{M, σ}(H, β) := ∏_{j} exp(-i β H_{σ(j)})`
(Definition 10, Equation (17)). -/
def sequentialMixer {N k : ℕ} (B : Fin k → QubitSpace N →L[ℂ] QubitSpace N)
    (σ : Equiv.Perm (Fin k)) (β : ℝ) : QubitSpace N →L[ℂ] QubitSpace N :=
  (List.ofFn fun j : Fin k ↦ NormedSpace.exp ((-Complex.I * (β : ℂ)) • B (σ j))).prod

theorem sequentialMixer_eq {N k : ℕ} (B : Fin k → QubitSpace N →L[ℂ] QubitSpace N)
    (σ : Equiv.Perm (Fin k)) (β : ℝ) :
    sequentialMixer B σ β =
      (List.ofFn fun j : Fin k ↦ NormedSpace.exp ((-Complex.I * (β : ℂ)) • B (σ j))).prod := by
  rfl

/-! ### QAOA circuits, trial states, and standard QAOA operators -/

/-- A depth-`p` QAOA circuit `V(β, γ) := ∏_{q=1}^p U_M(β_q) U_P(γ_q)` (Equation (8), (19)). -/
def qaoaCircuit {N p : ℕ} (UM UP : ℝ → QubitSpace N →L[ℂ] QubitSpace N)
    (β γ : Fin p → ℝ) : QubitSpace N →L[ℂ] QubitSpace N :=
  (List.ofFn fun q : Fin p ↦ UM (β q) * UP (γ q)).prod

theorem qaoaCircuit_eq {N p : ℕ} (UM UP : ℝ → QubitSpace N →L[ℂ] QubitSpace N)
    (β γ : Fin p → ℝ) :
    qaoaCircuit UM UP β γ = (List.ofFn fun q : Fin p ↦ UM (β q) * UP (γ q)).prod := by
  rfl

/-- The QAOA trial state `|β, γ⟩ := V(β, γ) |ι⟩` (Equation (8), (19)). -/
def qaoaState {N p : ℕ} (UM UP : ℝ → QubitSpace N →L[ℂ] QubitSpace N)
    (β γ : Fin p → ℝ) (ι : QubitSpace N) : QubitSpace N :=
  qaoaCircuit UM UP β γ ι

theorem qaoaState_eq {N p : ℕ} (UM UP : ℝ → QubitSpace N →L[ℂ] QubitSpace N)
    (β γ : Fin p → ℝ) (ι : QubitSpace N) :
    qaoaState UM UP β γ ι = qaoaCircuit UM UP β γ ι := by
  rfl

/-- The QAOA expectation value `F_p(β, γ) := ⟨β, γ | C | β, γ⟩` (Equation (9)). -/
def qaoaExpectation {N p : ℕ} (UM UP : ℝ → QubitSpace N →L[ℂ] QubitSpace N)
    (C : QubitSpace N →L[ℂ] QubitSpace N) (β γ : Fin p → ℝ) (ι : QubitSpace N) : ℂ :=
  ⟪qaoaState UM UP β γ ι, C (qaoaState UM UP β γ ι)⟫_ℂ

/-- The uniform superposition state `|+⟩ := (1 / √(2^N)) ∑_{z ∈ Z(N)} |z⟩` (Equation (5)). -/
def uniformSuperposition (N : ℕ) : QubitSpace N :=
  ((Real.sqrt (2 ^ N : ℝ))⁻¹ : ℂ) • ∑ z : BitString N, ket z

theorem uniformSuperposition_eq (N : ℕ) :
    uniformSuperposition N = ((Real.sqrt (2 ^ N : ℝ))⁻¹ : ℂ) • ∑ z : BitString N, ket z := by
  rfl

/-- The single-qubit Pauli-`X` operator `σ_x^{(n)}` acting on qubit `n : Fin N` by flipping the
`n`-th bit. -/
def pauliXAt (N : ℕ) (n : Fin N) : QubitSpace N →L[ℂ] QubitSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun z ↦ ψ (Function.update z n (!z n)))
      map_add' := fun ψ φ ↦ by ext z; simp
      map_smul' := fun c ψ ↦ by ext z; simp }

/-- The original QAOA mixer Hamiltonian `B := ∑_{n=1}^N σ_x^{(n)}` (Equation (6)). -/
def standardQAOAMixer (N : ℕ) : QubitSpace N →L[ℂ] QubitSpace N :=
  ∑ n : Fin N, pauliXAt N n

theorem standardQAOAMixer_eq (N : ℕ) :
    standardQAOAMixer N = ∑ n : Fin N, pauliXAt N n := by
  rfl

@[simp]
theorem pauliXAt_apply (N : ℕ) (n : Fin N) (ψ : QubitSpace N) (z : BitString N) :
    pauliXAt N n ψ z = ψ (Function.update z n (!z n)) := by
  simp [pauliXAt]

theorem pauliXAt_ket (N : ℕ) (n : Fin N) (z : BitString N) :
    pauliXAt N n (ket z) = ket (Function.update z n (!z n)) := by
  ext w
  rw [pauliXAt_apply, ket_apply, ket_apply]
  have hiff : Function.update w n (!w n) = z ↔ w = Function.update z n (!z n) := by
    constructor <;> intro h <;> subst h <;> ext m
    · by_cases hmn : m = n
      · subst hmn; simp
      · simp [hmn]
    · by_cases hmn : m = n
      · subst hmn; simp
      · simp [hmn]
  simp [hiff]

theorem isSelfAdjoint_pauliXAt (N : ℕ) (n : Fin N) : IsSelfAdjoint (pauliXAt N n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  let f : BitString N → BitString N := fun z ↦ Function.update z n (!z n)
  have hf_inv : Function.Involutive f := fun z ↦ by
    ext m
    by_cases hmn : m = n
    · subst hmn; simp [f]
    · simp [f, hmn]
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  change ∑ z : BitString N, φ z * star ((pauliXAt N n ψ) z) =
    ∑ z : BitString N, (pauliXAt N n φ) z * star (ψ z)
  simp only [pauliXAt_apply]
  exact Fintype.sum_equiv hf_inv.toPerm _ _ fun z ↦ by simp [f]

theorem isSelfAdjoint_standardQAOAMixer (N : ℕ) : IsSelfAdjoint (standardQAOAMixer N) := by
  rw [standardQAOAMixer, isSelfAdjoint_iff, star_sum]
  exact Finset.sum_congr rfl fun n _ ↦ (isSelfAdjoint_pauliXAt N n).star_eq

/-! ### Linear interpolation and quasi-adiabatic evolution -/

/-- The linearly interpolating Hamiltonian `H_{lin(H₁, H₂)}(t) := (1 - t) H₁ + t H₂`
(Equation (4)). -/
def linearInterpHamiltonian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H₁ H₂ : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  ((1 - t : ℝ) : ℂ) • H₁ + (t : ℂ) • H₂

theorem linearInterpHamiltonian_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H₁ H₂ : E →L[ℂ] E) (t : ℝ) :
    linearInterpHamiltonian H₁ H₂ t = ((1 - t : ℝ) : ℂ) • H₁ + (t : ℂ) • H₂ := by
  rfl

theorem isSelfAdjoint_linearInterpHamiltonian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H₁ H₂ : E →L[ℂ] E}
    (h₁ : IsSelfAdjoint H₁) (h₂ : IsSelfAdjoint H₂) (t : ℝ) :
    IsSelfAdjoint (linearInterpHamiltonian H₁ H₂ t) := by
  rw [linearInterpHamiltonian]
  have hc : ∀ (r : ℝ) {A : E →L[ℂ] E}, IsSelfAdjoint A → IsSelfAdjoint ((r : ℂ) • A) := by
    intro r A hA
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hA.star_eq]
  exact (hc (1 - t) h₁).add (hc t h₂)

/-- Clamp a real parameter to `[0, 1]` for global continuous extension of `[0, 1]`-defined
Hamiltonians. -/
def clampUnit (t : ℝ) : ℝ := max 0 (min 1 t)

@[fun_prop]
theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clampUnit_eq_self {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clampUnit t = t := by
  simp [clampUnit, min_eq_right ht.2, max_eq_right ht.1]

/-- The unrescaled time-evolution operator `Ũ_T(s)` solving
`(d/ds) Ũ_T(s) = -i H(s / T) Ũ_T(s)`, `Ũ_T(0) = 1` (Equation (11)), constructed globally via
`TauCeti.dysonSeriesLeft` on the clamped Hamiltonian. -/
def unrescaledEvolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : ℝ → E →L[ℂ] E) (T s : ℝ) : E →L[ℂ] E :=
  TauCeti.dysonSeriesLeft (fun r ↦ (-Complex.I) • H (clampUnit (r / T))) s

theorem unrescaledEvolution_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : ℝ → E →L[ℂ] E) (T s : ℝ) :
    unrescaledEvolution H T s =
      TauCeti.dysonSeriesLeft (fun r ↦ (-Complex.I) • H (clampUnit (r / T))) s := by
  rfl

/-- The rescaled quasi-adiabatic evolution operator `U_T(t) := Ũ_T(t T)` (Equation (11)). -/
def quasiAdiabaticEvolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : ℝ → E →L[ℂ] E) (T t : ℝ) : E →L[ℂ] E :=
  unrescaledEvolution H T (t * T)

theorem quasiAdiabaticEvolution_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : ℝ → E →L[ℂ] E) (T t : ℝ) :
    quasiAdiabaticEvolution H T t = unrescaledEvolution H T (t * T) := by
  rfl

@[simp]
theorem quasiAdiabaticEvolution_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : ℝ → E →L[ℂ] E) (T : ℝ) :
    quasiAdiabaticEvolution H T 0 = 1 := by
  simp [quasiAdiabaticEvolution, unrescaledEvolution, TauCeti.dysonSeriesLeft_zero]

/-- Unitary exponential `exp(-i γ H)` of a self-adjoint operator is unitary. -/
theorem exp_neg_I_smul_mem_unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H : E →L[ℂ] E} (hsa : IsSelfAdjoint H) (γ : ℝ) :
    NormedSpace.exp ((-Complex.I * (γ : ℂ)) • H) ∈ unitary (E →L[ℂ] E) := by
  set X : E →L[ℂ] E := (-Complex.I * (γ : ℂ)) • H
  have hskew : star X = -X := by
    simp only [X, star_smul, Complex.star_def, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, hsa.star_eq]
    simp
  rw [Unitary.mem_iff, NormedSpace.star_exp, hskew]
  have hrad : ∀ Y : E →L[ℂ] E, Y ∈ Metric.eball (0 : E →L[ℂ] E)
      (NormedSpace.expSeries ℂ (E →L[ℂ] E)).radius := fun Y ↦ by
    rw [NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)]
    exact edist_lt_top _ _
  have h1 : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.neg_left rfl)
      (hrad (-X)) (hrad X), neg_add_cancel, NormedSpace.exp_zero]
  have h2 : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.neg_right rfl)
      (hrad X) (hrad (-X)), add_neg_cancel, NormedSpace.exp_zero]
  exact ⟨h1, h2⟩

/-- If `H` leaves a closed subspace `U` invariant, then `exp(c • H)` also leaves `U` invariant. -/
theorem exp_smul_mem_of_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {H : E →L[ℂ] E} {U : Submodule ℂ E} (hU : IsClosed (U : Set E))
    (hinv : ∀ v ∈ U, H v ∈ U) (c : ℂ) {v : E} (hv : v ∈ U) :
    NormedSpace.exp (c • H) v ∈ U := by
  have hpow : ∀ n : ℕ, ((c • H) ^ n) v ∈ U := by
    intro n
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, smul_apply]
      exact Submodule.smul_mem U c (hinv _ ih)
  have hrad : c • H ∈ Metric.eball (0 : E →L[ℂ] E)
      (NormedSpace.expSeries ℂ (E →L[ℂ] E)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)]
    exact edist_lt_top _ _
  have hts : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (c • H) ^ n)
      (NormedSpace.exp (c • H)) := by
    have h0 := (NormedSpace.hasFPowerSeriesOnBall_exp_of_radius_pos
      (NormedSpace.expSeries_radius_pos ℂ (E →L[ℂ] E))).hasSum (by simpa using hrad)
    simpa only [zero_add, NormedSpace.expSeries_apply_eq] using h0
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • ((c • H) ^ n) v)
      (NormedSpace.exp (c • H) v) := by
    have happ := hts.map (ContinuousLinearMap.apply ℂ E v) (ContinuousLinearMap.continuous _)
    exact happ.congr_fun fun n ↦ by
      simp [Function.comp_apply, ContinuousLinearMap.apply_apply]
  refine hU.mem_of_tendsto hsum.tendsto_sum_nat (Filter.Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem U fun n _ ↦ Submodule.smul_mem U _ (hpow n)

/-- Phase separator gates preserve the feasible solution space `𝒮`. -/
theorem phaseSeparatorGate_mem_solutionSpace {N : ℕ} {P : CombinatorialOptProblem N}
    {H : QubitSpace N →L[ℂ] QubitSpace N} (hH : IsPhaseSeparatorHamiltonian P H) (γ : ℝ)
    {ψ : QubitSpace N} (hψ : ψ ∈ solutionSpace P) :
    phaseSeparatorGate H γ ψ ∈ solutionSpace P :=
  exp_smul_mem_of_invariant (solutionSpace P).isClosed_of_finiteDimensional
    (preserves_solutionSpace_of_isDiagonal P hH.isSelfAdjoint hH.isDiagonal) _ hψ

/-- Simultaneous mixers preserve the feasible solution space `𝒮`. -/
theorem simultaneousMixer_mem_solutionSpace {N k : ℕ} {P : CombinatorialOptProblem N}
    {B : Fin k → QubitSpace N →L[ℂ] QubitSpace N} (hB : IsMixingFamily P B) (β : ℝ)
    {ψ : QubitSpace N} (hψ : ψ ∈ solutionSpace P) :
    simultaneousMixer B β ψ ∈ solutionSpace P := by
  refine exp_smul_mem_of_invariant (solutionSpace P).isClosed_of_finiteDimensional ?_ _ hψ
  intro v hv
  rw [sum_apply]
  exact Submodule.sum_mem _ fun i _ ↦ hB.preserves_solutionSpace i v hv

/-- Sequential mixers preserve the feasible solution space `𝒮`. -/
theorem sequentialMixer_mem_solutionSpace {N k : ℕ} {P : CombinatorialOptProblem N}
    {B : Fin k → QubitSpace N →L[ℂ] QubitSpace N} (hB : IsMixingFamily P B)
    (σ : Equiv.Perm (Fin k)) (β : ℝ) {ψ : QubitSpace N} (hψ : ψ ∈ solutionSpace P) :
    sequentialMixer B σ β ψ ∈ solutionSpace P := by
  rw [sequentialMixer]
  have hprod : ∀ (L : List (QubitSpace N →L[ℂ] QubitSpace N)),
      (∀ U ∈ L, ∀ v ∈ solutionSpace P, U v ∈ solutionSpace P) →
      ∀ v ∈ solutionSpace P, L.prod v ∈ solutionSpace P := by
    intro L
    induction L with
    | nil => intro _ v hv; simpa using hv
    | cons U L ih =>
      intro hL v hv
      rw [List.prod_cons, mul_apply_eq_comp]
      exact hL U List.mem_cons_self _ (ih (fun W hW ↦ hL W (List.mem_cons_of_mem U hW)) v hv)
  refine hprod _ ?_ ψ hψ
  intro U hU v hv
  rw [List.mem_ofFn] at hU
  obtain ⟨j, rfl⟩ := hU
  exact exp_smul_mem_of_invariant (solutionSpace P).isClosed_of_finiteDimensional
    (hB.preserves_solutionSpace (σ j)) _ hv

end Papers.arxiv_2302_04968
