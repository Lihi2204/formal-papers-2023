module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, "On the shape of correlation
   matrices for unitaries", arXiv:2308.03345, https://arxiv.org/abs/2308.03345, DOI:
   https://doi.org/10.7146/math.scand.a-142800. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.VonNeumannAlgebra.SemifiniteTrace
public import TauCeti.Data.ENat.LeastBound

import PaperLib.Analysis.VonNeumannAlgebra.TracialApprox
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-!
# Correlation Matrices for Unitaries and Projections in Von Neumann Algebras

This module defines the correlation matrix sets and dimension thresholds studied by M. Mori
(*On the shape of correlation matrices for unitaries*, `arXiv:2308.03345`):
* `Papers.arxiv_2308_03345.unitaryCorrelationMatrix` and
  `Papers.arxiv_2308_03345.projCorrelationMatrix`: the $n \times n$ matrices with entries
  $\tau(U_j^* U_i)$ and $\tau(P_i P_j)$.
* `Papers.arxiv_2308_03345.unitaryCorrelationMatricesFin` ($\mathcal{F}_{\mathrm{fin}}(n)$) and
  `Papers.arxiv_2308_03345.unitaryCorrelationMatrices` ($\mathcal{G}(n)$): sets of unitary
  correlation matrices realized by finite-dimensional and finite concrete von Neumann algebras with
  tracial states.
* `Papers.arxiv_2308_03345.projCorrelationMatricesFin` ($\mathcal{D}_{\mathrm{fin}}(n)$) and
  `Papers.arxiv_2308_03345.projCorrelationMatrices` ($\mathcal{D}(n)$): sets of projection
  correlation matrices realized with faithful tracial states.
* `Papers.arxiv_2308_03345.minNonCompactProjDim` ($n_1$),
  `Papers.arxiv_2308_03345.minNonDenseProjDim` ($n_2$),
  `Papers.arxiv_2308_03345.minNonCompactUnitaryDim` ($n_3$), and
  `Papers.arxiv_2308_03345.minNonDenseUnitaryDim` ($n_4$): the threshold dimensions in
  $\mathbb{N}_\infty$ for Problems 1.1–1.4.
* `Papers.arxiv_2308_03345.mem_unitaryCorrelationMatricesFin_iff_faithful`: equivalence between
  general tracial states and faithful tracial states on nontrivial finite-dimensional concrete von
  Neumann algebras in the definition of $\mathcal{F}_{\mathrm{fin}}(n)$.

## Main declarations

* `Papers.arxiv_2308_03345.unitaryCorrelationMatrix`,
  `Papers.arxiv_2308_03345.unitaryCorrelationMatricesFin`,
  `Papers.arxiv_2308_03345.unitaryCorrelationMatrices`,
  `Papers.arxiv_2308_03345.projCorrelationMatrix`,
  `Papers.arxiv_2308_03345.projCorrelationMatricesFin`,
  `Papers.arxiv_2308_03345.projCorrelationMatrices`.
* `Papers.arxiv_2308_03345.minNonCompactProjDim`,
  `Papers.arxiv_2308_03345.minNonDenseProjDim`,
  `Papers.arxiv_2308_03345.minNonCompactUnitaryDim`,
  `Papers.arxiv_2308_03345.minNonDenseUnitaryDim`.
* `Papers.arxiv_2308_03345.isProjectionFinite_of_finiteDimensional`,
  `Papers.arxiv_2308_03345.unitaryCorrelationMatricesFin_subset_unitaryCorrelationMatrices`,
  `Papers.arxiv_2308_03345.mem_unitaryCorrelationMatricesFin_iff_faithful`,
  `Papers.arxiv_2308_03345.norm_unitaryCorrelationMatrix_entry_le_one`,
  `Papers.arxiv_2308_03345.norm_projCorrelationMatrix_entry_le_one`,
  `Papers.arxiv_2308_03345.isCompact_unitaryCorrelationMatricesFin_iff_isClosed`,
  `Papers.arxiv_2308_03345.isCompact_projCorrelationMatricesFin_iff_isClosed`,
  `Papers.arxiv_2308_03345.allOnes_mem_unitaryCorrelationMatricesFin`.

## Source correspondence

* `main.tex`:
  * Abstract and Section 1 ($\mathcal{D}(n)$, $\mathcal{D}_{\mathrm{fin}}(n)$, $\mathcal{G}(n)$,
    $\mathcal{F}_{\mathrm{fin}}(n)$, boundedness, Problems 1.1–1.4 $n_1, n_2, n_3, n_4$):
    `Papers.arxiv_2308_03345.projCorrelationMatrices`,
    `Papers.arxiv_2308_03345.projCorrelationMatricesFin`,
    `Papers.arxiv_2308_03345.unitaryCorrelationMatrices`,
    `Papers.arxiv_2308_03345.unitaryCorrelationMatricesFin`,
    `Papers.arxiv_2308_03345.isCompact_unitaryCorrelationMatricesFin_iff_isClosed`,
    `Papers.arxiv_2308_03345.isCompact_projCorrelationMatricesFin_iff_isClosed`,
    `Papers.arxiv_2308_03345.minNonCompactProjDim`,
    `Papers.arxiv_2308_03345.minNonDenseProjDim`,
    `Papers.arxiv_2308_03345.minNonCompactUnitaryDim`,
    `Papers.arxiv_2308_03345.minNonDenseUnitaryDim`.
  * Section 2 (faithful tracial reduction for $\mathcal{F}_{\mathrm{fin}}(n)$):
    `Papers.arxiv_2308_03345.mem_unitaryCorrelationMatricesFin_iff_faithful`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_03345

open scoped ComplexOrder InnerProductSpace Matrix
open VonNeumannAlgebra

section CorrelationMatrices

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The $n \times n$ unitary correlation matrix with $(i, j)$-entry $\tau(U_j^* U_i)$. -/
noncomputable def unitaryCorrelationMatrix {M : VonNeumannAlgebra H} {n : ℕ} (τ : M →ₚ[ℂ] ℂ)
    (U : Fin n → unitary M) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ τ (star (U j : M) * (U i : M))

/-- Definitional unfolding of `unitaryCorrelationMatrix`. -/
lemma unitaryCorrelationMatrix_def {M : VonNeumannAlgebra H} {n : ℕ} (τ : M →ₚ[ℂ] ℂ)
    (U : Fin n → unitary M) :
    unitaryCorrelationMatrix τ U = Matrix.of fun i j ↦ τ (star (U j : M) * (U i : M)) := rfl

/-- Entrywise evaluation of `unitaryCorrelationMatrix`. -/
@[simp, grind =]
lemma unitaryCorrelationMatrix_apply {M : VonNeumannAlgebra H} {n : ℕ} (τ : M →ₚ[ℂ] ℂ)
    (U : Fin n → unitary M) (i j : Fin n) :
    unitaryCorrelationMatrix τ U i j = τ (star (U j : M) * (U i : M)) := rfl

/-- Diagonal entries of a unitary correlation matrix with respect to a tracial state equal `1`. -/
lemma unitaryCorrelationMatrix_diag {M : VonNeumannAlgebra H} {n : ℕ} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (U : Fin n → unitary M) (i : Fin n) :
    unitaryCorrelationMatrix τ U i i = 1 := by
  rw [unitaryCorrelationMatrix_apply, (Unitary.mem_iff.mp (SetLike.coe_mem (U i))).1, hτ.map_one]

/-- Every entry of a unitary correlation matrix with respect to a state has norm at most `1`. -/
theorem norm_unitaryCorrelationMatrix_entry_le_one {M : VonNeumannAlgebra H} {n : ℕ}
    {τ : M →ₚ[ℂ] ℂ} (hτ1 : τ 1 = 1) (U : Fin n → unitary M) (i j : Fin n) :
    ‖unitaryCorrelationMatrix τ U i j‖ ≤ 1 := by
  rw [unitaryCorrelationMatrix_apply]
  have h1 : ‖τ (star (U j : M) * (U i : M))‖ ≤ 1 := by
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le τ (U j : M) (U i : M)
    have hj : τ (star (U j : M) * (U j : M)) = 1 := by
      rw [(Unitary.mem_iff.mp (SetLike.coe_mem (U j))).1, hτ1]
    have hi : τ (star (U i : M) * (U i : M)) = 1 := by
      rw [(Unitary.mem_iff.mp (SetLike.coe_mem (U i))).1, hτ1]
    rw [hj, hi] at hcs
    have hsq : ‖τ (star (U j : M) * (U i : M))‖ ^ 2 ≤ 1 := by simpa using hcs
    nlinarith [norm_nonneg (τ (star (U j : M) * (U i : M)))]
  exact h1

/-- The $n \times n$ projection correlation matrix with $(i, j)$-entry $\tau(P_i P_j)$. -/
def projCorrelationMatrix {M : VonNeumannAlgebra H} {n : ℕ} (τ : M →ₚ[ℂ] ℂ) (P : Fin n → M) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ τ (P i * P j)

/-- Definitional unfolding of `projCorrelationMatrix`. -/
lemma projCorrelationMatrix_def {M : VonNeumannAlgebra H} {n : ℕ} (τ : M →ₚ[ℂ] ℂ)
    (P : Fin n → M) :
    projCorrelationMatrix τ P = Matrix.of fun i j ↦ τ (P i * P j) := rfl

/-- Entrywise evaluation of `projCorrelationMatrix`. -/
@[simp, grind =]
lemma projCorrelationMatrix_apply {M : VonNeumannAlgebra H} {n : ℕ} (τ : M →ₚ[ℂ] ℂ)
    (P : Fin n → M) (i j : Fin n) :
    projCorrelationMatrix τ P i j = τ (P i * P j) := rfl

/-- Every entry of a projection correlation matrix with respect to a state (`τ 1 = 1`) has norm
at most `1`. -/
theorem norm_projCorrelationMatrix_entry_le_one {M : VonNeumannAlgebra H} {n : ℕ}
    {τ : M →ₚ[ℂ] ℂ} (hτ1 : τ 1 = 1) {P : Fin n → M}
    (hP : ∀ i, IsStarProjection (P i)) (i j : Fin n) :
    ‖projCorrelationMatrix τ P i j‖ ≤ 1 := by
  rw [projCorrelationMatrix_apply]
  have hnorm_le : ∀ k : Fin n, ‖τ (star (P k) * P k)‖ ≤ 1 := fun k ↦ by
    have hpk : star (P k) * P k = P k := by
      rw [(hP k).isSelfAdjoint.star_eq, (hP k).isIdempotentElem.eq]
    rw [hpk]
    have h0 : 0 ≤ τ (P k) := map_nonneg τ (hP k).nonneg
    have h1 : τ (P k) ≤ 1 := by
      rw [← hτ1]
      exact OrderHomClass.mono τ (sub_nonneg.mp (hP k).one_sub.nonneg)
    obtain ⟨hre0, him0⟩ := Complex.nonneg_iff.mp h0
    have hre1 : (τ (P k)).re ≤ 1 := by simpa using (Complex.le_def.mp h1).1
    have hceq : τ (P k) = ((τ (P k)).re : ℂ) := Complex.ext rfl him0.symm
    rw [hceq, Complex.norm_real, Real.norm_of_nonneg hre0]
    exact hre1
  have hcs := PositiveLinearMap.norm_map_star_mul_sq_le τ (P i) (P j)
  have hlhs : star (P i) * P j = P i * P j := by rw [(hP i).isSelfAdjoint.star_eq]
  rw [hlhs] at hcs
  nlinarith [hcs, hnorm_le i, hnorm_le j, norm_nonneg (τ (P i * P j)),
    norm_nonneg (τ (star (P i) * P i)), norm_nonneg (τ (star (P j) * P j))]

end CorrelationMatrices

section CorrelationSets

/-- The collection $\mathcal{F}_{\mathrm{fin}}(n)$ of $n \times n$ correlation matrices
$(\tau(U_j^* U_i))$ formed from $n$-tuples of unitaries in finite-dimensional concrete von
Neumann algebras equipped with a tracial state $\tau$. -/
def unitaryCorrelationMatricesFin (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H) (_ : FiniteDimensional ℂ M) (τ : M →ₚ[ℂ] ℂ)
      (U : Fin n → unitary M), τ.IsTracialState ∧ A = unitaryCorrelationMatrix τ U}

/-- Definitional unfolding of `unitaryCorrelationMatricesFin`. -/
lemma unitaryCorrelationMatricesFin_def (n : ℕ) :
    unitaryCorrelationMatricesFin n =
      {A | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
          (M : VonNeumannAlgebra H) (_ : FiniteDimensional ℂ M) (τ : M →ₚ[ℂ] ℂ)
          (U : Fin n → unitary M), τ.IsTracialState ∧ A = unitaryCorrelationMatrix τ U} := rfl

/-- Membership characterization for `unitaryCorrelationMatricesFin`. -/
@[grind =]
lemma mem_unitaryCorrelationMatricesFin_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ unitaryCorrelationMatricesFin n ↔
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (M : VonNeumannAlgebra H) (_ : FiniteDimensional ℂ M) (τ : M →ₚ[ℂ] ℂ)
        (U : Fin n → unitary M), τ.IsTracialState ∧ A = unitaryCorrelationMatrix τ U := Iff.rfl

/-- The collection $\mathcal{G}(n)$ of $n \times n$ correlation matrices $(\tau(U_j^* U_i))$
formed from $n$-tuples of unitaries in finite concrete von Neumann algebras equipped with a tracial
state $\tau$. -/
def unitaryCorrelationMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (U : Fin n → unitary M),
      StarProjection.IsProjectionFinite M ∧ τ.IsTracialState ∧ A = unitaryCorrelationMatrix τ U}

/-- Definitional unfolding of `unitaryCorrelationMatrices`. -/
lemma unitaryCorrelationMatrices_def (n : ℕ) :
    unitaryCorrelationMatrices n =
      {A | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
          (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (U : Fin n → unitary M),
          StarProjection.IsProjectionFinite M ∧ τ.IsTracialState ∧
            A = unitaryCorrelationMatrix τ U} := rfl

/-- Membership characterization for `unitaryCorrelationMatrices`. -/
@[grind =]
lemma mem_unitaryCorrelationMatrices_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ unitaryCorrelationMatrices n ↔
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (U : Fin n → unitary M),
        StarProjection.IsProjectionFinite M ∧ τ.IsTracialState ∧
          A = unitaryCorrelationMatrix τ U := Iff.rfl

/-- The collection $\mathcal{D}_{\mathrm{fin}}(n)$ of $n \times n$ projection correlation
matrices $(\tau(P_i P_j))$ coming from projections in finite-dimensional concrete von Neumann
algebras with faithful tracial states. -/
def projCorrelationMatricesFin (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H) (_ : FiniteDimensional ℂ M) (τ : M →ₚ[ℂ] ℂ) (P : Fin n → M),
      (∀ i, IsStarProjection (P i)) ∧ τ.IsTracialState ∧ τ.IsFaithful ∧
        A = projCorrelationMatrix τ P}

/-- Definitional unfolding of `projCorrelationMatricesFin`. -/
lemma projCorrelationMatricesFin_def (n : ℕ) :
    projCorrelationMatricesFin n =
      {A | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
          (M : VonNeumannAlgebra H) (_ : FiniteDimensional ℂ M) (τ : M →ₚ[ℂ] ℂ) (P : Fin n → M),
          (∀ i, IsStarProjection (P i)) ∧ τ.IsTracialState ∧ τ.IsFaithful ∧
            A = projCorrelationMatrix τ P} := rfl

/-- Membership characterization for `projCorrelationMatricesFin`. -/
@[grind =]
lemma mem_projCorrelationMatricesFin_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ projCorrelationMatricesFin n ↔
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (M : VonNeumannAlgebra H) (_ : FiniteDimensional ℂ M) (τ : M →ₚ[ℂ] ℂ) (P : Fin n → M),
        (∀ i, IsStarProjection (P i)) ∧ τ.IsTracialState ∧ τ.IsFaithful ∧
          A = projCorrelationMatrix τ P := Iff.rfl

/-- The collection $\mathcal{D}(n)$ of $n \times n$ projection correlation matrices
$(\tau(P_i P_j))$ coming from projections in finite concrete von Neumann algebras with normal
faithful tracial states. -/
def projCorrelationMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (P : Fin n → M),
      StarProjection.IsProjectionFinite M ∧ (∀ i, IsStarProjection (P i)) ∧
        τ.IsTracialState ∧ τ.IsFaithful ∧
        IsNormalFaithfulSemifiniteTrace M (fun x ↦ ENNReal.ofReal (τ x).re) ∧
        A = projCorrelationMatrix τ P}

/-- Definitional unfolding of `projCorrelationMatrices`. -/
lemma projCorrelationMatrices_def (n : ℕ) :
    projCorrelationMatrices n =
      {A | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
          (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (P : Fin n → M),
          StarProjection.IsProjectionFinite M ∧ (∀ i, IsStarProjection (P i)) ∧
            τ.IsTracialState ∧ τ.IsFaithful ∧
            IsNormalFaithfulSemifiniteTrace M (fun x ↦ ENNReal.ofReal (τ x).re) ∧
            A = projCorrelationMatrix τ P} := rfl

/-- Membership characterization for `projCorrelationMatrices`. -/
@[grind =]
lemma mem_projCorrelationMatrices_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ projCorrelationMatrices n ↔
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (P : Fin n → M),
        StarProjection.IsProjectionFinite M ∧ (∀ i, IsStarProjection (P i)) ∧
          τ.IsTracialState ∧ τ.IsFaithful ∧
          IsNormalFaithfulSemifiniteTrace M (fun x ↦ ENNReal.ofReal (τ x).re) ∧
          A = projCorrelationMatrix τ P := Iff.rfl

/-- Every finite-dimensional concrete von Neumann algebra is projection-finite. -/
theorem isProjectionFinite_of_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    [FiniteDimensional ℂ M] :
    StarProjection.IsProjectionFinite M := by
  rw [StarProjection.isProjectionFinite_iff, StarProjection.isFiniteProjection_iff]
  refine ⟨⟨mul_one 1, star_one M⟩, fun q hq hq1 heqv ↦ ?_⟩
  obtain ⟨v, hv1, hv2⟩ := heqv
  let L : M →ₗ[ℂ] M := LinearMap.mulLeft ℂ v
  have hL_inj : Function.Injective L := fun x y hxy ↦ by
    have h := congrArg (star v * ·) hxy
    change (star v * (v * x)) = (star v * (v * y)) at h
    rwa [← mul_assoc, hv1, one_mul, ← mul_assoc, hv1, one_mul] at h
  have hL_surj : Function.Surjective L := LinearMap.surjective_of_injective hL_inj
  obtain ⟨w, hw⟩ := hL_surj 1
  change v * w = 1 at hw
  calc q = v * star v := hv2.symm
    _ = (v * star v) * (v * w) := by rw [hw, mul_one]
    _ = v * (star v * v) * w := by simp only [mul_assoc]
    _ = 1 := by rw [hv1, mul_one, hw]

/-- Inclusion $\mathcal{F}_{\mathrm{fin}}(n) \subseteq \mathcal{G}(n)$. -/
theorem unitaryCorrelationMatricesFin_subset_unitaryCorrelationMatrices (n : ℕ) :
    unitaryCorrelationMatricesFin n ⊆ unitaryCorrelationMatrices n := by
  rintro A ⟨H, _, _, _, M, _, τ, U, hτ, rfl⟩
  exact ⟨H, inferInstance, inferInstance, inferInstance, M, τ, U,
    isProjectionFinite_of_finiteDimensional M, hτ, rfl⟩

/-- Every matrix in $\mathcal{F}_{\mathrm{fin}}(n)$ is realized by a faithful tracial state on
a nontrivial finite-dimensional concrete von Neumann algebra, and conversely. -/
theorem mem_unitaryCorrelationMatricesFin_iff_faithful {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ unitaryCorrelationMatricesFin n ↔
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (M : VonNeumannAlgebra H) (_ : FiniteDimensional ℂ M) (_ : Nontrivial M)
        (τ : M →ₚ[ℂ] ℂ) (U : Fin n → unitary M),
        τ.IsTracialState ∧ τ.IsFaithful ∧ A = unitaryCorrelationMatrix τ U := by
  constructor
  · rintro ⟨H, _, _, _, M, _, τ, U, hτ, rfl⟩
    obtain ⟨H', _, _, _, M', _, _, τ', π, hτ'_tr, hτ'_faith, hπ⟩ :=
      exists_faithful_tracialCorner_of_finiteDimensional M hτ
    let V : Fin n → unitary M' := fun i ↦ ⟨π (U i : M), by
      rw [Unitary.mem_iff]
      exact ⟨by rw [← map_star π, ← map_mul π, (Unitary.mem_iff.mp (SetLike.coe_mem (U i))).1,
          map_one π],
        by rw [← map_star π, ← map_mul π, (Unitary.mem_iff.mp (SetLike.coe_mem (U i))).2,
          map_one π]⟩⟩
    refine ⟨H', inferInstance, inferInstance, inferInstance, M', inferInstance, inferInstance,
      τ', V, hτ'_tr, hτ'_faith, ?_⟩
    ext i j
    simp only [unitaryCorrelationMatrix_apply, V]
    rw [← map_star π, ← map_mul π, hπ]
  · rintro ⟨H, _, _, _, M, _, _, τ, U, hτ, _, rfl⟩
    exact ⟨H, inferInstance, inferInstance, inferInstance, M, inferInstance, τ, U, hτ, rfl⟩

/-- Every matrix in $\mathcal{G}(n)$ (in particular in $\mathcal{F}_{\mathrm{fin}}(n)$) has all
entries bounded in absolute value by `1`. -/
theorem norm_entry_le_one_of_mem_unitaryCorrelationMatrices {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ unitaryCorrelationMatrices n) (i j : Fin n) :
    ‖A i j‖ ≤ 1 := by
  obtain ⟨_, _, _, _, _, τ, U, _, hτ, rfl⟩ := hA
  exact norm_unitaryCorrelationMatrix_entry_le_one hτ.map_one U i j

/-- Every matrix in $\mathcal{D}_{\mathrm{fin}}(n)$ has all entries bounded in absolute value
by `1`. -/
theorem norm_entry_le_one_of_mem_projCorrelationMatricesFin {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ projCorrelationMatricesFin n) (i j : Fin n) :
    ‖A i j‖ ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, τ, P, hP, hτ, _, rfl⟩ := hA
  exact norm_projCorrelationMatrix_entry_le_one hτ.map_one hP i j

/-- Every matrix in $\mathcal{D}(n)$ has all entries bounded in absolute value by `1`. -/
theorem norm_entry_le_one_of_mem_projCorrelationMatrices {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ projCorrelationMatrices n) (i j : Fin n) :
    ‖A i j‖ ≤ 1 := by
  obtain ⟨_, _, _, _, _, τ, P, _, hP, hτ, _, _, rfl⟩ := hA
  exact norm_projCorrelationMatrix_entry_le_one hτ.map_one hP i j

private lemma isCompact_of_isClosed_of_norm_entry_le_one {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) ℂ)} (hcl : IsClosed S)
    (hbdd : ∀ A ∈ S, ∀ i j : Fin n, ‖A i j‖ ≤ 1) : IsCompact S := by
  let K : Set (Fin n → Fin n → ℂ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  exact hK.of_isClosed_subset hcl fun A hA i _ j _ ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hbdd A hA i j

/-- Because $\mathcal{F}_{\mathrm{fin}}(n)$ is entrywise bounded by `1` in $M_n(\mathbb{C})$, it is
compact if and only if it is closed. -/
theorem isCompact_unitaryCorrelationMatricesFin_iff_isClosed (n : ℕ) :
    IsCompact (unitaryCorrelationMatricesFin n) ↔ IsClosed (unitaryCorrelationMatricesFin n) :=
  ⟨IsCompact.isClosed, fun hcl ↦ isCompact_of_isClosed_of_norm_entry_le_one hcl fun _ hA ↦
    norm_entry_le_one_of_mem_unitaryCorrelationMatrices
      (unitaryCorrelationMatricesFin_subset_unitaryCorrelationMatrices n hA)⟩

/-- Because $\mathcal{D}_{\mathrm{fin}}(n)$ is entrywise bounded by `1` in $M_n(\mathbb{C})$, it is
compact if and only if it is closed. -/
theorem isCompact_projCorrelationMatricesFin_iff_isClosed (n : ℕ) :
    IsCompact (projCorrelationMatricesFin n) ↔ IsClosed (projCorrelationMatricesFin n) :=
  ⟨IsCompact.isClosed, fun hcl ↦ isCompact_of_isClosed_of_norm_entry_le_one hcl fun _ hA ↦
    norm_entry_le_one_of_mem_projCorrelationMatricesFin hA⟩

/-- Problem 1.1 threshold $n_1 \in \mathbb{N}_\infty$: the smallest positive integer $n$ such that
$\mathcal{D}_{\mathrm{fin}}(n)$ is not compact (or $\top$ if none exists). -/
noncomputable def minNonCompactProjDim : ℕ∞ :=
  TauCeti.leastENatBound fun n ↦ 0 < n ∧ ¬ IsCompact (projCorrelationMatricesFin n)

/-- Definitional unfolding of `minNonCompactProjDim`. -/
lemma minNonCompactProjDim_def :
    minNonCompactProjDim =
      TauCeti.leastENatBound fun n ↦ 0 < n ∧ ¬ IsCompact (projCorrelationMatricesFin n) := rfl

/-- Problem 1.2 threshold $n_2 \in \mathbb{N}_\infty$: the smallest positive integer $n$ such that
$\mathcal{D}_{\mathrm{fin}}(n)$ is not dense in $\mathcal{D}(n)$ (or $\top$ if none exists). -/
noncomputable def minNonDenseProjDim : ℕ∞ :=
  TauCeti.leastENatBound fun n ↦
    0 < n ∧ ¬ projCorrelationMatrices n ⊆ closure (projCorrelationMatricesFin n)

/-- Definitional unfolding of `minNonDenseProjDim`. -/
lemma minNonDenseProjDim_def :
    minNonDenseProjDim =
      TauCeti.leastENatBound fun n ↦
        0 < n ∧ ¬ projCorrelationMatrices n ⊆ closure (projCorrelationMatricesFin n) := rfl

/-- Problem 1.3 threshold $n_3 \in \mathbb{N}_\infty$: the smallest positive integer $n$ such that
$\mathcal{F}_{\mathrm{fin}}(n)$ is not compact (or $\top$ if none exists). -/
noncomputable def minNonCompactUnitaryDim : ℕ∞ :=
  TauCeti.leastENatBound fun n ↦ 0 < n ∧ ¬ IsCompact (unitaryCorrelationMatricesFin n)

/-- Definitional unfolding of `minNonCompactUnitaryDim`. -/
lemma minNonCompactUnitaryDim_def :
    minNonCompactUnitaryDim =
      TauCeti.leastENatBound fun n ↦ 0 < n ∧ ¬ IsCompact (unitaryCorrelationMatricesFin n) := rfl

/-- Problem 1.4 threshold $n_4 \in \mathbb{N}_\infty$: the smallest positive integer $n$ such that
$\mathcal{F}_{\mathrm{fin}}(n)$ is not dense in $\mathcal{G}(n)$ (or $\top$ if none exists). -/
noncomputable def minNonDenseUnitaryDim : ℕ∞ :=
  TauCeti.leastENatBound fun n ↦
    0 < n ∧ ¬ unitaryCorrelationMatrices n ⊆ closure (unitaryCorrelationMatricesFin n)

/-- Definitional unfolding of `minNonDenseUnitaryDim`. -/
lemma minNonDenseUnitaryDim_def :
    minNonDenseUnitaryDim =
      TauCeti.leastENatBound fun n ↦
        0 < n ∧ ¬ unitaryCorrelationMatrices n ⊆ closure (unitaryCorrelationMatricesFin n) := rfl

/-- Concrete non-vacuity witness: the all-ones matrix lies in $\mathcal{F}_{\mathrm{fin}}(n)$,
realized on $\mathbb{C}$ with trivial unitaries $U_i = 1$. -/
theorem allOnes_mem_unitaryCorrelationMatricesFin (n : ℕ) :
    (Matrix.of fun _ _ : Fin n ↦ (1 : ℂ)) ∈ unitaryCorrelationMatricesFin n := by
  let M : VonNeumannAlgebra ℂ := ⊤
  have _ : FiniteDimensional ℂ M := by
    have : FiniteDimensional ℂ (ℂ →L[ℂ] ℂ) :=
      Module.Finite.of_injective (ContinuousLinearMap.coeLM ℂ) ContinuousLinearMap.coe_injective
    exact Module.Finite.of_injective M.toStarSubalgebra.toSubmodule.subtype Subtype.val_injective
  let τ : M →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      { toFun := fun x ↦ ⟪(1 : ℂ), x.1 (1 : ℂ)⟫_ℂ
        map_add' := fun x y ↦ by
          change ⟪(1 : ℂ), (x.1 + y.1) 1⟫_ℂ = _
          rw [add_apply, inner_add_right]
        map_smul' := fun c x ↦ by
          change ⟪(1 : ℂ), (c • x.1) 1⟫_ℂ = c * _; rw [smul_apply, inner_smul_right] }
      fun _ hx ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr hx)).inner_nonneg_right (1 : ℂ)
  have hτ_tr : τ.IsTracialState := by
    refine ⟨by change ⟪(1 : ℂ), (1 : ℂ →L[ℂ] ℂ) 1⟫_ℂ = 1; simp, fun x y ↦ ?_⟩
    change ⟪(1 : ℂ), x.1 (y.1 1)⟫_ℂ = ⟪(1 : ℂ), y.1 (x.1 1)⟫_ℂ
    have hact : ∀ (a : ℂ →L[ℂ] ℂ) (z : ℂ), a z = z * a 1 := fun a z ↦ by
      simpa [smul_eq_mul] using a.map_smul z (1 : ℂ)
    rw [hact x.1 (y.1 1), hact y.1 (x.1 1), mul_comm]
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, M, inferInstance, τ, fun _ ↦ 1, hτ_tr,
    ?_⟩
  ext i j
  simp [unitaryCorrelationMatrix_apply, hτ_tr.map_one]

end CorrelationSets

end Papers.arxiv_2308_03345
