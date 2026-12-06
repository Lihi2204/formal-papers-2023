module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Shehab, Abdullateef Almohamad,
   Mohamed Elsayed, Ahmed Badawy, Tamer Khattab, Nizar Zorba, Mazen Hasna, Daniele Trinchero,
   "Terahertz Multiple Access: A Deep Reinforcement Learning Controlled Multihop IRS Topology",
   arXiv:2303.09476 (v1), https://arxiv.org/abs/2303.09476v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2303_09476.Defs
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bipartite Phase-Alignment Linear System, Pseudoinverse Repair, and Block Reduction

Formalization of the Section III-C sub-optimal phase-control methods under standard Lean axioms:
the bipartite $(M \times N) \times (M + N)$ phase-alignment linear system, its exact kernel,
rank, consistency criterion, and over-determined inconsistency; the singularity disproof for
the normal matrix inverse $(\mathbf{A}^T \mathbf{A})^{-1} \mathbf{A}^T$ together with
its unique minimum-norm least-squares Moore–Penrose pseudoinverse repair; and the block-solution
collapse and Algorithm 1 (`Alg:Block`) framework.

## Main declarations

* Bipartite phase-alignment linear system: `phaseSystemMatrix`, `phaseSystemRHS`,
  `phaseSystem_eq_rhs_iff_aligned`, `phaseSystemFlatMatrix`, `phaseSystemFlatMatrix_mulVec`.
* Kernel, rank, consistency, and inconsistency: `gaugeShiftVector`,
  `mem_ker_phaseSystemMatrix_iff`, `finrank_ker_phaseSystemMatrix`,
  `finrank_range_phaseSystemMatrix`, `mem_range_phaseSystemMatrix_iff`,
  `exists_aligned_phases_iff`, `phaseSystemMatrix_not_surjective`.
* Normal-matrix singularity disproof and Moore–Penrose repair:
  `normalMatrix_mulVec_gaugeShiftVector`, `normalMatrix_not_isUnit`, `normalMatrix_det_eq_zero`,
  `normalMatrix_inv_eq_zero`, `phaseSystemCLM`, `isClosed_range_phaseSystemCLM`,
  `phaseSystemPseudoInverse`, `isMoorePenroseInverse_phaseSystemPseudoInverse`,
  `phaseSystemPseudoInverse_eq_linearMap_moorePenroseInverse`,
  `phaseSystemLeastSquares_isUniqueMinNorm`.
* Block reduction and Algorithm 1: `blockPhaseVec`, `blockPhaseMatrix`,
  `phaseSystem_block_align_iff`, `receivedPowerPolar_block_collapse`, `blockSolvedPhases`,
  `blockFrameworkCondition`, `blockFrameworkPhases`.

## Source correspondence

* `main.tex` (`arXiv:2303.09476v1`), Section III-C:
  * Phase-alignment system (`main.tex:538-540`) and matrix display (`main.tex:544-603, 630-634`):
    `phaseSystemMatrix`, `phaseSystemRHS`, `phaseSystem_eq_rhs_iff_aligned`,
    `phaseSystemFlatMatrix`, `mem_ker_phaseSystemMatrix_iff`, `finrank_ker_phaseSystemMatrix`,
    `finrank_range_phaseSystemMatrix`, `mem_range_phaseSystemMatrix_iff`,
    `phaseSystemMatrix_not_surjective`.
  * Normal-matrix pseudoinverse formula (`main.tex:638, 642`): `normalMatrix_not_isUnit`,
    `normalMatrix_det_eq_zero`, `normalMatrix_inv_eq_zero` (disproving invertibility of
    `Aᵀ * A` for all `1 ≤ M ∨ 1 ≤ N`), repaired via `phaseSystemPseudoInverse` and
    `phaseSystemLeastSquares_isUniqueMinNorm`.
  * Block solution (`main.tex:645-656`, block-solution received power display) and Algorithm 1
    (`main.tex:658-679`): `blockPhaseVec`, `receivedPowerPolar_block_collapse`,
    `blockSolvedPhases`, `blockFrameworkCondition`, `blockFrameworkPhases`.

## Formalization Notes

* `main.tex:638` writes $\mathbf{A}^+ = (\mathbf{A}^T \mathbf{A})^{-1} \mathbf{A}^T$, but for
  all $M \ge 1$ or $N \ge 1$ the normal matrix $\mathbf{A}^T \mathbf{A}$ has nontrivial kernel
  vector $(+1,\dots,+1,-1,\dots,-1)$ (`normalMatrix_not_isUnit`, `normalMatrix_det_eq_zero`), so
  $(\mathbf{A}^T \mathbf{A})^{-1}$ does not exist (and totalizes to `0` in
  `normalMatrix_inv_eq_zero`). We repair this via the Hilbert-space Moore–Penrose pseudoinverse
  `phaseSystemPseudoInverse` minimizing `‖phaseSystemCLM M N θ - c‖`.
* The block-solution received power display (`main.tex:652-654`) sums over $V \times W$ block
  representatives without displaying the block-multiplicity factor $(b_1 b_2)^2$;
  `receivedPowerPolar_block_collapse` proves the exact identity with factor `(b₁ * b₂ : ℝ) ^ 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09476

open scoped Matrix

/-! ### 1. Bipartite Phase-Alignment Linear System -/

section LinearSystem

/-- Bipartite incidence matrix `A` of size `(M × N) × (M + N)` representing the phase-alignment
equations `η m + ψ n = c (m, n)` across the `M` elements of `IRS₁` and `N` elements of `IRS₂`. -/
@[nolint defsWithUnderscore]
def phaseSystemMatrix (M N : ℕ) : Matrix (Fin M × Fin N) (Fin M ⊕ Fin N) ℝ :=
  Matrix.of fun ⟨m, n⟩ j ↦
    match j with
    | .inl m' => if m = m' then 1 else 0
    | .inr n' => if n = n' then 1 else 0

/-- Definitional expansion of `phaseSystemMatrix`. -/
theorem phaseSystemMatrix_def (M N : ℕ) :
    phaseSystemMatrix M N =
      Matrix.of fun ⟨m, n⟩ j ↦
        match j with
        | .inl m' => if m = m' then 1 else 0
        | .inr n' => if n = n' then 1 else 0 := by
  rfl

/-- Left-block entry evaluation of `phaseSystemMatrix`. -/
@[simp]
theorem phaseSystemMatrix_apply_inl (M N : ℕ) (m m' : Fin M) (n : Fin N) :
    phaseSystemMatrix M N (m, n) (.inl m') = if m = m' then 1 else 0 := by
  rfl

/-- Right-block entry evaluation of `phaseSystemMatrix`. -/
@[simp]
theorem phaseSystemMatrix_apply_inr (M N : ℕ) (m : Fin M) (n n' : Fin N) :
    phaseSystemMatrix M N (m, n) (.inr n') = if n = n' then 1 else 0 := by
  rfl

/-- Entrywise action of `phaseSystemMatrix M N *ᵥ θ`: row `(m, n)` evaluates to
`θ (.inl m) + θ (.inr n)`. -/
@[simp]
theorem phaseSystemMatrix_mulVec_apply (M N : ℕ) (θ : Fin M ⊕ Fin N → ℝ) (m : Fin M) (n : Fin N) :
    (phaseSystemMatrix M N *ᵥ θ) (m, n) = θ (.inl m) + θ (.inr n) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, phaseSystemMatrix_apply_inl,
    phaseSystemMatrix_apply_inr]

/-- Entrywise action of `phaseSystemMatrix M N` on `Sum.elim η ψ`. -/
theorem phaseSystemMatrix_mulVec_sumElim (M N : ℕ) (η : Fin M → ℝ) (ψ : Fin N → ℝ)
    (m : Fin M) (n : Fin N) :
    (phaseSystemMatrix M N *ᵥ Sum.elim η ψ) (m, n) = η m + ψ n := by
  simp

/-- Target right-hand side vector `C` for the phase-alignment system with total phase target `ν`,
channel phases `φt, φH, φr`, and link phase shifts `Ωk, Ω3`. -/
@[nolint defsWithUnderscore]
def phaseSystemRHS {M N : ℕ} (ν Ωk Ω3 : ℝ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ) : Fin M × Fin N → ℝ :=
  fun ⟨m, n⟩ ↦ ν - φt m - φH m n - φr n - Ωk - Ω3

/-- Definitional expansion of `phaseSystemRHS`. -/
theorem phaseSystemRHS_def {M N : ℕ} (ν Ωk Ω3 : ℝ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ) :
    phaseSystemRHS ν Ωk Ω3 φt φH φr =
      fun ⟨m, n⟩ ↦ ν - φt m - φH m n - φr n - Ωk - Ω3 := by
  rfl

/-- Coordinate evaluation of `phaseSystemRHS`. -/
@[simp]
theorem phaseSystemRHS_apply {M N : ℕ} (ν Ωk Ω3 : ℝ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    phaseSystemRHS ν Ωk Ω3 φt φH φr (m, n) = ν - φt m - φH m n - φr n - Ωk - Ω3 := by
  rfl

/-- Solving `phaseSystemMatrix M N *ᵥ Sum.elim η ψ = phaseSystemRHS ν Ωk Ω3 φt φH φr` is
equivalent to aligning every propagation path `(m, n)` to the common total phase `ν`. -/
theorem phaseSystem_eq_rhs_iff_aligned {M N : ℕ} (ν Ωk Ω3 : ℝ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ)
    (η : Fin M → ℝ) (ψ : Fin N → ℝ) :
    phaseSystemMatrix M N *ᵥ Sum.elim η ψ = phaseSystemRHS ν Ωk Ω3 φt φH φr ↔
      ∀ (m : Fin M) (n : Fin N), φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 = ν := by
  rw [funext_iff, Prod.forall]
  refine forall₂_congr fun m n ↦ ?_
  rw [phaseSystemMatrix_mulVec_sumElim, phaseSystemRHS_apply]
  constructor <;> intro h <;> linarith

/-- Flattened `(M * N) × (M + N)` representation of `phaseSystemMatrix M N` via `finProdFinEquiv`
and `finSumFinEquiv`. -/
@[nolint defsWithUnderscore]
def phaseSystemFlatMatrix (M N : ℕ) : Matrix (Fin (M * N)) (Fin (M + N)) ℝ :=
  Matrix.reindex finProdFinEquiv finSumFinEquiv (phaseSystemMatrix M N)

/-- Definitional expansion of `phaseSystemFlatMatrix`. -/
theorem phaseSystemFlatMatrix_def (M N : ℕ) :
    phaseSystemFlatMatrix M N =
      Matrix.reindex finProdFinEquiv finSumFinEquiv (phaseSystemMatrix M N) := by
  rfl

/-- Entrywise evaluation of `phaseSystemFlatMatrix`. -/
@[simp]
theorem phaseSystemFlatMatrix_apply (M N : ℕ) (i : Fin (M * N)) (j : Fin (M + N)) :
    phaseSystemFlatMatrix M N i j =
      phaseSystemMatrix M N (finProdFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  rfl

/-- Matrix-vector multiplication by `phaseSystemFlatMatrix` coincides with `phaseSystemMatrix` up to
reindexing by `finProdFinEquiv` and `finSumFinEquiv`. -/
theorem phaseSystemFlatMatrix_mulVec (M N : ℕ) (θ : Fin (M + N) → ℝ) :
    phaseSystemFlatMatrix M N *ᵥ θ =
      (phaseSystemMatrix M N *ᵥ (θ ∘ finSumFinEquiv)) ∘ finProdFinEquiv.symm := by
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, phaseSystemFlatMatrix_apply]
  simpa using Equiv.sum_comp finSumFinEquiv.symm fun j ↦
    phaseSystemMatrix M N (finProdFinEquiv.symm i) j * θ (finSumFinEquiv j)

/-- Equivalence between solving the flattened system `phaseSystemFlatMatrix M N *ᵥ θ = c ∘ e⁻¹` and
solving `phaseSystemMatrix M N *ᵥ (θ ∘ finSumFinEquiv) = c`. -/
theorem phaseSystemFlatMatrix_eq_iff (M N : ℕ) (θ : Fin (M + N) → ℝ)
    (c : Fin M × Fin N → ℝ) :
    phaseSystemFlatMatrix M N *ᵥ θ = c ∘ finProdFinEquiv.symm ↔
      phaseSystemMatrix M N *ᵥ (θ ∘ finSumFinEquiv) = c := by
  rw [phaseSystemFlatMatrix_mulVec]
  constructor
  · intro h
    ext p
    have hp := congr_fun h (finProdFinEquiv p)
    simpa [Function.comp_apply] using hp
  · intro h
    rw [h]

end LinearSystem

/-! ### 2. Kernel, Rank, Consistency, and Over-Determined Inconsistency -/

section KernelAndRank

/-- Constant gauge-shift vector `(+1, ..., +1, -1, ..., -1)` on `Fin M ⊕ Fin N`, shifting all
`IRS₁` phases by `+1` and all `IRS₂` phases by `-1`. -/
@[nolint defsWithUnderscore]
def gaugeShiftVector (M N : ℕ) : Fin M ⊕ Fin N → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

/-- Definitional expansion of `gaugeShiftVector`. -/
theorem gaugeShiftVector_def (M N : ℕ) :
    gaugeShiftVector M N = Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) := by
  rfl

/-- Evaluation of `gaugeShiftVector` on the left block `Fin M`. -/
@[simp]
theorem gaugeShiftVector_inl (M N : ℕ) (m : Fin M) :
    gaugeShiftVector M N (.inl m) = 1 := by
  rfl

/-- Evaluation of `gaugeShiftVector` on the right block `Fin N`. -/
@[simp]
theorem gaugeShiftVector_inr (M N : ℕ) (n : Fin N) :
    gaugeShiftVector M N (.inr n) = -1 := by
  rfl

/-- When `0 < M ∨ 0 < N`, `gaugeShiftVector M N` is nonzero. -/
theorem gaugeShiftVector_ne_zero {M N : ℕ} (hMN : 0 < M ∨ 0 < N) :
    gaugeShiftVector M N ≠ 0 := by
  intro h
  rcases hMN with hM | hN
  · have hval := congr_fun h (.inl ⟨0, hM⟩)
    simp at hval
  · have hval := congr_fun h (.inr ⟨0, hN⟩)
    simp at hval

/-- `gaugeShiftVector M N` lies in the kernel of `phaseSystemMatrix M N`. -/
theorem phaseSystemMatrix_mulVec_gaugeShiftVector (M N : ℕ) :
    phaseSystemMatrix M N *ᵥ gaugeShiftVector M N = 0 := by
  ext ⟨m, n⟩
  rw [phaseSystemMatrix_mulVec_apply]
  simp

/-- When `0 < M` and `0 < N`, the kernel of `(phaseSystemMatrix M N).mulVecLin` is the
1-dimensional span of `gaugeShiftVector M N`. -/
theorem mem_ker_phaseSystemMatrix_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (θ : Fin M ⊕ Fin N → ℝ) :
    (phaseSystemMatrix M N).mulVecLin θ = 0 ↔ ∃ c : ℝ, θ = c • gaugeShiftVector M N := by
  constructor
  · intro hθ
    let m₀ : Fin M := ⟨0, hM⟩
    let n₀ : Fin N := ⟨0, hN⟩
    refine ⟨θ (.inl m₀), ?_⟩
    have hrow : ∀ (m : Fin M) (n : Fin N), θ (.inl m) + θ (.inr n) = 0 := fun m n ↦ by
      have hmn := congr_fun hθ (m, n)
      simpa [Matrix.mulVecLin_apply, phaseSystemMatrix_mulVec_apply] using hmn
    ext j
    rcases j with m | n
    · have h0 : θ (.inl m₀) + θ (.inr n₀) = 0 := hrow m₀ n₀
      have hm : θ (.inl m) + θ (.inr n₀) = 0 := hrow m n₀
      simp only [Pi.smul_apply, smul_eq_mul, gaugeShiftVector_inl, mul_one]
      linarith
    · have hm0 : θ (.inl m₀) + θ (.inr n) = 0 := hrow m₀ n
      simp only [Pi.smul_apply, smul_eq_mul, gaugeShiftVector_inr, mul_neg, mul_one]
      linarith
  · rintro ⟨c, rfl⟩
    rw [map_smul, Matrix.mulVecLin_apply, phaseSystemMatrix_mulVec_gaugeShiftVector, smul_zero]

/-- For `0 < M` and `0 < N`, the kernel of `(phaseSystemMatrix M N).mulVecLin` has dimension `1`. -/
theorem finrank_ker_phaseSystemMatrix {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    Module.finrank ℝ (LinearMap.ker (phaseSystemMatrix M N).mulVecLin) = 1 := by
  have hker : LinearMap.ker (phaseSystemMatrix M N).mulVecLin =
      Submodule.span ℝ {gaugeShiftVector M N} := by
    ext θ
    rw [LinearMap.mem_ker, mem_ker_phaseSystemMatrix_iff hM hN, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, rfl⟩
  rw [hker, finrank_span_singleton (gaugeShiftVector_ne_zero (Or.inl hM))]

/-- By rank-nullity, for `0 < M` and `0 < N`, the range of `(phaseSystemMatrix M N).mulVecLin`
has dimension `M + N - 1`. -/
theorem finrank_range_phaseSystemMatrix {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    Module.finrank ℝ (LinearMap.range (phaseSystemMatrix M N).mulVecLin) = M + N - 1 := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (phaseSystemMatrix M N).mulVecLin
  rw [finrank_ker_phaseSystemMatrix hM hN, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin] at hrank
  omega

/-- Consistency criterion for `0 < M` and `0 < N`: a target vector `c : Fin M × Fin N → ℝ` lies
in the range of `(phaseSystemMatrix M N).mulVecLin` if and only if every `2 × 2` alternating sum
`c (m₁, n₁) - c (m₂, n₁) - c (m₁, n₂) + c (m₂, n₂)` vanishes. -/
theorem mem_range_phaseSystemMatrix_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (c : Fin M × Fin N → ℝ) :
    c ∈ LinearMap.range (phaseSystemMatrix M N).mulVecLin ↔
      ∀ m₁ m₂ : Fin M, ∀ n₁ n₂ : Fin N,
        c (m₁, n₁) - c (m₂, n₁) - c (m₁, n₂) + c (m₂, n₂) = 0 := by
  constructor
  · rintro ⟨θ, rfl⟩ m₁ m₂ n₁ n₂
    simp only [Matrix.mulVecLin_apply, phaseSystemMatrix_mulVec_apply]
    ring
  · intro hc
    let m₀ : Fin M := ⟨0, hM⟩
    let n₀ : Fin N := ⟨0, hN⟩
    refine ⟨Sum.elim (fun m ↦ c (m, n₀) - c (m₀, n₀)) (fun n ↦ c (m₀, n)), ?_⟩
    ext ⟨m, n⟩
    simp only [Matrix.mulVecLin_apply, phaseSystemMatrix_mulVec_sumElim]
    linarith [hc m m₀ n n₀]

/-- Exact solvability of the phase-alignment system is equivalent to rank-1 separability of the
inter-IRS channel phases `φH`. -/
theorem exists_aligned_phases_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (ν Ωk Ω3 : ℝ)
    (φt : Fin M → ℝ) (φH : Fin M → Fin N → ℝ) (φr : Fin N → ℝ) :
    (∃ (η : Fin M → ℝ) (ψ : Fin N → ℝ),
        phaseSystemMatrix M N *ᵥ Sum.elim η ψ = phaseSystemRHS ν Ωk Ω3 φt φH φr) ↔
      ∀ m₁ m₂ : Fin M, ∀ n₁ n₂ : Fin N,
        φH m₁ n₁ - φH m₂ n₁ - φH m₁ n₂ + φH m₂ n₂ = 0 := by
  have hrange : (∃ (η : Fin M → ℝ) (ψ : Fin N → ℝ),
        phaseSystemMatrix M N *ᵥ Sum.elim η ψ = phaseSystemRHS ν Ωk Ω3 φt φH φr) ↔
      phaseSystemRHS ν Ωk Ω3 φt φH φr ∈ LinearMap.range (phaseSystemMatrix M N).mulVecLin := by
    constructor
    · rintro ⟨η, ψ, h⟩
      exact ⟨Sum.elim η ψ, h⟩
    · rintro ⟨θ, h⟩
      refine ⟨fun m ↦ θ (.inl m), fun n ↦ θ (.inr n), ?_⟩
      rwa [show Sum.elim (fun m ↦ θ (.inl m)) (fun n ↦ θ (.inr n)) = θ from by
        ext (m | n) <;> rfl]
  rw [hrange, mem_range_phaseSystemMatrix_iff hM hN]
  refine forall₄_congr fun m₁ m₂ n₁ n₂ ↦ ?_
  simp only [phaseSystemRHS_apply]
  constructor <;> intro h <;> linarith

/-- Explicit inconsistent right-hand side witness for `2 ≤ M` and `2 ≤ N`. -/
theorem unitCorner_not_mem_range_phaseSystemMatrix {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    (fun p : Fin M × Fin N ↦ if (p.1 : ℕ) = 0 ∧ (p.2 : ℕ) = 0 then (1 : ℝ) else 0) ∉
      LinearMap.range (phaseSystemMatrix M N).mulVecLin := by
  rw [mem_range_phaseSystemMatrix_iff (by omega) (by omega)]
  push Not
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  norm_num

/-- For `2 ≤ M` and `2 ≤ N`, the rank `M + N - 1` is strictly less than the number of equations
`M * N`, so `(phaseSystemMatrix M N).mulVecLin` is not surjective. -/
theorem phaseSystemMatrix_not_surjective {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    M + N - 1 < M * N ∧ ¬ Function.Surjective (phaseSystemMatrix M N).mulVecLin := by
  have hlt : M + N - 1 < M * N := by
    have hprod : 1 ≤ (M - 1) * (N - 1) :=
      Nat.mul_pos (Nat.sub_pos_of_lt hM) (Nat.sub_pos_of_lt hN)
    zify [show 1 ≤ M by omega, show 1 ≤ N by omega,
      show 1 ≤ M + N by omega, show 1 ≤ M * N by nlinarith] at hprod ⊢
    nlinarith
  refine ⟨hlt, fun hsurj ↦ ?_⟩
  let c : Fin M × Fin N → ℝ := fun p ↦ if (p.1 : ℕ) = 0 ∧ (p.2 : ℕ) = 0 then 1 else 0
  obtain ⟨θ, hθ⟩ := hsurj c
  exact unitCorner_not_mem_range_phaseSystemMatrix hM hN ⟨θ, hθ⟩

end KernelAndRank

/-! ### 3. Normal-Matrix Singularity Disproof and Moore–Penrose Pseudoinverse Repair -/

section PseudoInverseRepair

/-- `gaugeShiftVector M N` lies in the kernel of the normal matrix `(Aᵀ * A)`. -/
theorem normalMatrix_mulVec_gaugeShiftVector (M N : ℕ) :
    ((phaseSystemMatrix M N)ᵀ * phaseSystemMatrix M N) *ᵥ gaugeShiftVector M N = 0 := by
  rw [← Matrix.mulVec_mulVec, phaseSystemMatrix_mulVec_gaugeShiftVector, Matrix.mulVec_zero]

/-- For all `1 ≤ M ∨ 1 ≤ N`, the normal matrix `Aᵀ * A` is not invertible
(`¬ IsUnit (Aᵀ * A)`). -/
theorem normalMatrix_not_isUnit {M N : ℕ} (hMN : 1 ≤ M ∨ 1 ≤ N) :
    ¬ IsUnit ((phaseSystemMatrix M N)ᵀ * phaseSystemMatrix M N) := by
  rintro ⟨u, hu⟩
  have hmul : (u : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℝ) *ᵥ gaugeShiftVector M N = 0 := by
    rw [hu]
    exact normalMatrix_mulVec_gaugeShiftVector M N
  have hinv : gaugeShiftVector M N = 0 := by
    calc
      gaugeShiftVector M N = (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℝ) *ᵥ
          gaugeShiftVector M N := by
        simp
      _ = ((u⁻¹ : (Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℝ)ˣ) :
            Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℝ) *ᵥ
          ((u : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℝ) *ᵥ gaugeShiftVector M N) := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact gaugeShiftVector_ne_zero hMN hinv

/-- For all `1 ≤ M ∨ 1 ≤ N`, the normal matrix satisfies `Matrix.det (Aᵀ * A) = 0`. -/
theorem normalMatrix_det_eq_zero {M N : ℕ} (hMN : 1 ≤ M ∨ 1 ≤ N) :
    Matrix.det ((phaseSystemMatrix M N)ᵀ * phaseSystemMatrix M N) = 0 := by
  by_contra hdet
  have hu : IsUnit ((phaseSystemMatrix M N)ᵀ * phaseSystemMatrix M N) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
  exact normalMatrix_not_isUnit hMN hu

/-- Because `Matrix.det (Aᵀ * A) = 0`, the totalized matrix inverse `(Aᵀ * A)⁻¹` collapses to `0`
for all `1 ≤ M ∨ 1 ≤ N`. -/
theorem normalMatrix_inv_eq_zero {M N : ℕ} (hMN : 1 ≤ M ∨ 1 ≤ N) :
    ((phaseSystemMatrix M N)ᵀ * phaseSystemMatrix M N)⁻¹ = 0 := by
  rw [Matrix.inv_def, normalMatrix_det_eq_zero hMN, Ring.inverse_zero, zero_smul]

/-- Continuous linear operator on Euclidean spaces induced by `phaseSystemMatrix M N`. -/
@[nolint defsWithUnderscore]
def phaseSystemCLM (M N : ℕ) :
    EuclideanSpace ℝ (Fin M ⊕ Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M × Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ WithLp.toLp 2 ((phaseSystemMatrix M N).mulVecLin θ.ofLp)
      map_add' := fun x y ↦ by
        ext p
        simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by
        ext p
        simp }

/-- Coordinate evaluation of `phaseSystemCLM M N`. -/
@[simp]
theorem phaseSystemCLM_apply (M N : ℕ) (θ : EuclideanSpace ℝ (Fin M ⊕ Fin N))
    (m : Fin M) (n : Fin N) :
    phaseSystemCLM M N θ (m, n) = θ (.inl m) + θ (.inr n) := by
  change ((phaseSystemMatrix M N).mulVecLin θ.ofLp) (m, n) = _
  rw [Matrix.mulVecLin_apply, phaseSystemMatrix_mulVec_apply]

/-- Compatibility of `phaseSystemCLM M N` with `Matrix.toEuclideanLin`. -/
theorem phaseSystemCLM_toLinearMap_eq_toEuclideanLin (M N : ℕ) :
    (phaseSystemCLM M N :
        EuclideanSpace ℝ (Fin M ⊕ Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin M × Fin N)) =
      (phaseSystemMatrix M N).toEuclideanLin := by
  ext θ ⟨m, n⟩
  simp only [ContinuousLinearMap.coe_coe, phaseSystemCLM_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, phaseSystemMatrix_mulVec_apply]

/-- The range of `phaseSystemCLM M N` is closed in `EuclideanSpace ℝ (Fin M × Fin N)`. -/
theorem isClosed_range_phaseSystemCLM (M N : ℕ) :
    IsClosed ((phaseSystemCLM M N).range : Set (EuclideanSpace ℝ (Fin M × Fin N))) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Repaired Moore–Penrose pseudoinverse operator `A⁺` on `EuclideanSpace` via
`ContinuousLinearMap.moorePenrose`. -/
@[nolint defsWithUnderscore]
def phaseSystemPseudoInverse (M N : ℕ) :
    EuclideanSpace ℝ (Fin M × Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin N) :=
  (phaseSystemCLM M N).moorePenrose (isClosed_range_phaseSystemCLM M N)

/-- Definitional expansion of `phaseSystemPseudoInverse`. -/
theorem phaseSystemPseudoInverse_def (M N : ℕ) :
    phaseSystemPseudoInverse M N =
      (phaseSystemCLM M N).moorePenrose (isClosed_range_phaseSystemCLM M N) := by
  rfl

/-- `phaseSystemPseudoInverse M N` satisfies all four Penrose equations in
`LinearMap.IsMoorePenroseInverse`. -/
theorem isMoorePenroseInverse_phaseSystemPseudoInverse (M N : ℕ) :
    LinearMap.IsMoorePenroseInverse
      (phaseSystemCLM M N :
        EuclideanSpace ℝ (Fin M ⊕ Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin M × Fin N))
      (phaseSystemPseudoInverse M N :
        EuclideanSpace ℝ (Fin M × Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin N)) :=
  (phaseSystemCLM M N).isMoorePenroseInverse_moorePenrose (isClosed_range_phaseSystemCLM M N)

/-- On finite-dimensional Euclidean spaces, `phaseSystemPseudoInverse M N` coincides with
`LinearMap.moorePenroseInverse`. -/
theorem phaseSystemPseudoInverse_eq_linearMap_moorePenroseInverse (M N : ℕ) :
    (phaseSystemPseudoInverse M N :
        EuclideanSpace ℝ (Fin M × Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin N)) =
      (phaseSystemCLM M N :
        EuclideanSpace ℝ (Fin M ⊕ Fin N) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin M × Fin N)).moorePenroseInverse :=
  (phaseSystemCLM M N).moorePenrose_eq_linearMap_moorePenroseInverse
    (isClosed_range_phaseSystemCLM M N)

/-- For every consistent right-hand side `c` in the range of `phaseSystemCLM M N`,
`phaseSystemPseudoInverse M N c` gives an exact solution. -/
theorem phaseSystemCLM_apply_pseudoInverse_of_mem_range (M N : ℕ)
    {c : EuclideanSpace ℝ (Fin M × Fin N)} (hc : c ∈ (phaseSystemCLM M N).range) :
    phaseSystemCLM M N (phaseSystemPseudoInverse M N c) = c :=
  (phaseSystemCLM M N).apply_moorePenrose_of_mem_range (isClosed_range_phaseSystemCLM M N) hc

/-- Least-squares optimality: `phaseSystemPseudoInverse M N c` minimizes the residual norm
`‖phaseSystemCLM M N θ - c‖`. -/
theorem phaseSystemPseudoInverse_isLeastSquares (M N : ℕ)
    (c : EuclideanSpace ℝ (Fin M × Fin N)) (θ : EuclideanSpace ℝ (Fin M ⊕ Fin N)) :
    ‖phaseSystemCLM M N (phaseSystemPseudoInverse M N c) - c‖ ≤ ‖phaseSystemCLM M N θ - c‖ :=
  (phaseSystemCLM M N).moorePenrose_isLeastSquares (isClosed_range_phaseSystemCLM M N) c θ

/-- Uniqueness and minimum-norm optimality: `phaseSystemPseudoInverse M N c` is the unique
minimum-norm least-squares solution minimizing `‖phaseSystemCLM M N θ - c‖`. -/
theorem phaseSystemLeastSquares_isUniqueMinNorm (M N : ℕ)
    (c : EuclideanSpace ℝ (Fin M × Fin N)) :
    ∃! θ : EuclideanSpace ℝ (Fin M ⊕ Fin N),
      (∀ θ' : EuclideanSpace ℝ (Fin M ⊕ Fin N),
        ‖phaseSystemCLM M N θ - c‖ ≤ ‖phaseSystemCLM M N θ' - c‖) ∧
      ∀ θ' : EuclideanSpace ℝ (Fin M ⊕ Fin N),
        (∀ z : EuclideanSpace ℝ (Fin M ⊕ Fin N),
          ‖phaseSystemCLM M N θ' - c‖ ≤ ‖phaseSystemCLM M N z - c‖) →
        ‖θ‖ ≤ ‖θ'‖ :=
  (phaseSystemCLM M N).existsUnique_minNorm_leastSquares (isClosed_range_phaseSystemCLM M N) c

/-- Explicit identification of the unique minimum-norm least-squares solution with
`phaseSystemPseudoInverse M N c`. -/
theorem eq_phaseSystemPseudoInverse_of_isLeastSquares_of_norm_le (M N : ℕ)
    {c : EuclideanSpace ℝ (Fin M × Fin N)} {θ : EuclideanSpace ℝ (Fin M ⊕ Fin N)}
    (hmin : ∀ θ' : EuclideanSpace ℝ (Fin M ⊕ Fin N),
      ‖phaseSystemCLM M N θ - c‖ ≤ ‖phaseSystemCLM M N θ' - c‖)
    (hnorm : ‖θ‖ ≤ ‖phaseSystemPseudoInverse M N c‖) :
    θ = phaseSystemPseudoInverse M N c :=
  (phaseSystemCLM M N).eq_moorePenrose_of_isLeastSquares_of_norm_le
    (isClosed_range_phaseSystemCLM M N) hmin hnorm

/-- Witness distinguishing the repaired Moore–Penrose pseudoinverse from the collapsed zero
totalization: for all `1 ≤ M` and `1 ≤ N`, `phaseSystemPseudoInverse M N ≠ 0`. -/
theorem phaseSystemPseudoInverse_ne_zero {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    phaseSystemPseudoInverse M N ≠ 0 := by
  intro hzero
  let θ₀ : EuclideanSpace ℝ (Fin M ⊕ Fin N) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0))
  let c : EuclideanSpace ℝ (Fin M × Fin N) := phaseSystemCLM M N θ₀
  have hc : c ∈ (phaseSystemCLM M N).range := ⟨θ₀, rfl⟩
  have hsol : phaseSystemCLM M N (phaseSystemPseudoInverse M N c) = c :=
    phaseSystemCLM_apply_pseudoInverse_of_mem_range M N hc
  rw [hzero, zero_apply, map_zero] at hsol
  have hval := congrArg (fun v : EuclideanSpace ℝ (Fin M × Fin N) ↦ v (⟨0, hM⟩, ⟨0, hN⟩)) hsol
  have hcval : c (⟨0, hM⟩, ⟨0, hN⟩) = 1 := by
    simp [c, θ₀]
  rw [hcval] at hval
  simp at hval

end PseudoInverseRepair

/-! ### 4. Block Solution Reduction and Algorithm 1 -/

section BlockSolution

/-- Replicate a block-level phase vector `θ : Fin V → ℝ` across `b` identical elements per block,
yielding a vector in `Fin (V * b) → ℝ`. -/
@[nolint defsWithUnderscore]
def blockPhaseVec {V b : ℕ} (θ : Fin V → ℝ) : Fin (V * b) → ℝ :=
  fun i ↦ θ (finProdFinEquiv.symm i).1

/-- Definitional expansion of `blockPhaseVec`. -/
theorem blockPhaseVec_def {V b : ℕ} (θ : Fin V → ℝ) :
    blockPhaseVec (b := b) θ = fun i ↦ θ (finProdFinEquiv.symm i).1 := by
  rfl

/-- Evaluation of `blockPhaseVec`. -/
@[simp]
theorem blockPhaseVec_apply {V b : ℕ} (θ : Fin V → ℝ) (i : Fin (V * b)) :
    blockPhaseVec θ i = θ (finProdFinEquiv.symm i).1 := by
  rfl

/-- Evaluation of `blockPhaseVec` on a paired index `finProdFinEquiv (v, p)`. -/
theorem blockPhaseVec_finProdFinEquiv {V b : ℕ} (θ : Fin V → ℝ) (v : Fin V) (p : Fin b) :
    blockPhaseVec θ (finProdFinEquiv (v, p)) = θ v := by
  simp

/-- Replicate a block-level channel phase matrix `φ : Fin V → Fin W → ℝ` across blocks of sizes
`b₁` and `b₂`. -/
@[nolint defsWithUnderscore]
def blockPhaseMatrix {V b₁ W b₂ : ℕ} (φ : Fin V → Fin W → ℝ) :
    Fin (V * b₁) → Fin (W * b₂) → ℝ :=
  fun i j ↦ φ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1

/-- Definitional expansion of `blockPhaseMatrix`. -/
theorem blockPhaseMatrix_def {V b₁ W b₂ : ℕ} (φ : Fin V → Fin W → ℝ) :
    blockPhaseMatrix (b₁ := b₁) (b₂ := b₂) φ =
      fun i j ↦ φ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 := by
  rfl

/-- Evaluation of `blockPhaseMatrix`. -/
@[simp]
theorem blockPhaseMatrix_apply {V b₁ W b₂ : ℕ} (φ : Fin V → Fin W → ℝ)
    (i : Fin (V * b₁)) (j : Fin (W * b₂)) :
    blockPhaseMatrix (b₁ := b₁) (b₂ := b₂) φ i j =
      φ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 := by
  rfl

/-- Block-level phase alignment is equivalent to full `(V * b₁) × (W * b₂)` phase alignment when
`0 < b₁`, `0 < b₂`, and all channels and phase vectors are constant on each block. -/
theorem phaseSystem_block_align_iff {V b₁ W b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (ν Ωk Ω3 : ℝ) (φtBlock : Fin V → ℝ) (φHBlock : Fin V → Fin W → ℝ) (φrBlock : Fin W → ℝ)
    (ηBlock : Fin V → ℝ) (ψBlock : Fin W → ℝ) :
    phaseSystemMatrix (V * b₁) (W * b₂) *ᵥ
        Sum.elim (blockPhaseVec ηBlock) (blockPhaseVec ψBlock) =
      phaseSystemRHS ν Ωk Ω3 (blockPhaseVec φtBlock)
        (blockPhaseMatrix (b₁ := b₁) (b₂ := b₂) φHBlock) (blockPhaseVec φrBlock) ↔
      phaseSystemMatrix V W *ᵥ Sum.elim ηBlock ψBlock =
        phaseSystemRHS ν Ωk Ω3 φtBlock φHBlock φrBlock := by
  rw [phaseSystem_eq_rhs_iff_aligned, phaseSystem_eq_rhs_iff_aligned]
  constructor
  · intro h v w
    simpa [blockPhaseVec_apply, blockPhaseMatrix_apply] using
      h (finProdFinEquiv (v, ⟨0, hb₁⟩)) (finProdFinEquiv (w, ⟨0, hb₂⟩))
  · intro h m n
    simpa [blockPhaseVec_apply, blockPhaseMatrix_apply] using
      h (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm n).1

/-- When channels and phases are constant on blocks of sizes `b₁` and `b₂`, the polar received
power `receivedPowerPolar` collapses to `(b₁ * b₂ : ℝ) ^ 2` times the block-representative
`receivedPowerPolar` over `Fin V` and `Fin W`. -/
theorem receivedPowerPolar_block_collapse {V b₁ W b₂ : ℕ} (L Pt Ωk Ω3 : ℝ)
    (ht : Matrix (Fin 1) (Fin (V * b₁)) ℂ)
    (H : Matrix (Fin (V * b₁)) (Fin (W * b₂)) ℂ)
    (hr : Matrix (Fin (W * b₂)) (Fin 1) ℂ)
    (htBlock : Matrix (Fin 1) (Fin V) ℂ)
    (HBlock : Matrix (Fin V) (Fin W) ℂ)
    (hrBlock : Matrix (Fin W) (Fin 1) ℂ)
    (φt : Fin (V * b₁) → ℝ) (φH : Fin (V * b₁) → Fin (W * b₂) → ℝ)
    (φr : Fin (W * b₂) → ℝ) (η : Fin (V * b₁) → ℝ) (ψ : Fin (W * b₂) → ℝ)
    (φtBlock : Fin V → ℝ) (φHBlock : Fin V → Fin W → ℝ) (φrBlock : Fin W → ℝ)
    (ηBlock : Fin V → ℝ) (ψBlock : Fin W → ℝ)
    (hht : ∀ m : Fin (V * b₁), ht 0 m = htBlock 0 (finProdFinEquiv.symm m).1)
    (hH : ∀ (m : Fin (V * b₁)) (n : Fin (W * b₂)),
      H m n = HBlock (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm n).1)
    (hhr : ∀ n : Fin (W * b₂), hr n 0 = hrBlock (finProdFinEquiv.symm n).1 0)
    (hφt : φt = blockPhaseVec φtBlock)
    (hφH : φH = blockPhaseMatrix φHBlock)
    (hφr : φr = blockPhaseVec φrBlock)
    (hη : η = blockPhaseVec ηBlock)
    (hψ : ψ = blockPhaseVec ψBlock) :
    receivedPowerPolar L Pt Ωk Ω3 ht H hr φt φH φr η ψ =
      (b₁ * b₂ : ℝ) ^ 2 *
        receivedPowerPolar L Pt Ωk Ω3 htBlock HBlock hrBlock
          φtBlock φHBlock φrBlock ηBlock ψBlock := by
  rw [receivedPowerPolar_def, receivedPowerPolar_def]
  let term : Fin V → Fin W → ℂ := fun v w ↦
    ((‖htBlock 0 v‖ * ‖HBlock v w‖ * ‖hrBlock w 0‖ : ℝ) : ℂ) *
      Complex.exp (-Complex.I *
        ((φtBlock v + ηBlock v + φHBlock v w + ψBlock w + φrBlock w + Ωk + Ω3 : ℝ) : ℂ))
  have hsum :
      (∑ m : Fin (V * b₁), ∑ n : Fin (W * b₂),
        ((‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
          Complex.exp (-Complex.I *
            ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ))) =
        ((b₁ * b₂ : ℝ) : ℂ) * ∑ v : Fin V, ∑ w : Fin W, term v w := by
    have hrew : ∀ (m : Fin (V * b₁)) (n : Fin (W * b₂)),
        ((‖ht 0 m‖ * ‖H m n‖ * ‖hr n 0‖ : ℝ) : ℂ) *
          Complex.exp (-Complex.I *
            ((φt m + η m + φH m n + ψ n + φr n + Ωk + Ω3 : ℝ) : ℂ)) =
          term (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm n).1 := by
      intro m n
      rw [hht m, hH m n, hhr n, hφt, hφH, hφr, hη, hψ]
      rfl
    simp_rw [hrew]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp_rw [← Equiv.sum_comp (finProdFinEquiv (m := W) (n := b₂))]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    calc
      ∑ v : Fin V, (b₁ : ℂ) * ∑ w : Fin W, (b₂ : ℂ) * term v w
          = (b₁ : ℂ) * ∑ v : Fin V, ∑ w : Fin W, (b₂ : ℂ) * term v w := by
        rw [← Finset.mul_sum]
      _ = (b₁ : ℂ) * ((b₂ : ℂ) * ∑ v : Fin V, ∑ w : Fin W, term v w) := by
        congr 1
        simp_rw [← Finset.mul_sum]
      _ = ((b₁ * b₂ : ℝ) : ℂ) * ∑ v : Fin V, ∑ w : Fin W, term v w := by
        push_cast
        ring
  rw [hsum]
  have hmul :
      (Real.sqrt L : ℂ) * (((b₁ * b₂ : ℝ) : ℂ) * ∑ v : Fin V, ∑ w : Fin W, term v w) =
        ((b₁ * b₂ : ℝ) : ℂ) * ((Real.sqrt L : ℂ) * ∑ v : Fin V, ∑ w : Fin W, term v w) := by
    ring
  rw [hmul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- Solvability condition in the block-solution framework: the system is over-determined
(`M + N ≤ M * N`) and the block count `Nblk` satisfies `Nblk ≤ M + N`. -/
@[nolint defsWithUnderscore]
def blockFrameworkCondition (M N Nblk : ℕ) : Prop :=
  M + N ≤ M * N ∧ Nblk ≤ M + N

/-- Definitional expansion of `blockFrameworkCondition`. -/
theorem blockFrameworkCondition_def (M N Nblk : ℕ) :
    blockFrameworkCondition M N Nblk ↔ M + N ≤ M * N ∧ Nblk ≤ M + N := by
  rfl

/-- For `2 ≤ M` and `2 ≤ N`, the over-determined guard `M + N ≤ M * N` always holds. -/
theorem two_le_imp_add_le_mul {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) : M + N ≤ M * N := by
  have hprod : 1 ≤ (M - 1) * (N - 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hM) (Nat.sub_pos_of_lt hN)
  zify [show 1 ≤ M by omega, show 1 ≤ N by omega] at hprod ⊢
  nlinarith

/-- For `2 ≤ M` and `2 ≤ N`, `blockFrameworkCondition M N Nblk` simplifies to `Nblk ≤ M + N`. -/
theorem blockFrameworkCondition_iff_of_two_le {M N Nblk : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    blockFrameworkCondition M N Nblk ↔ Nblk ≤ M + N := by
  rw [blockFrameworkCondition_def]
  exact and_iff_right (two_le_imp_add_le_mul hM hN)

/-- Block-reduced phase vector on `Fin (V * b₁) ⊕ Fin (W * b₂)` obtained by solving the
`V × W` reduced phase-alignment system via `phaseSystemPseudoInverse V W` and replicating the
block representatives across blocks of sizes `b₁` and `b₂`. -/
@[nolint defsWithUnderscore]
def blockSolvedPhases (V b₁ W b₂ : ℕ)
    (cBlock : EuclideanSpace ℝ (Fin V × Fin W)) : Fin (V * b₁) ⊕ Fin (W * b₂) → ℝ :=
  Sum.elim
    (blockPhaseVec (b := b₁) fun v ↦ (phaseSystemPseudoInverse V W cBlock).ofLp (.inl v))
    (blockPhaseVec (b := b₂) fun w ↦ (phaseSystemPseudoInverse V W cBlock).ofLp (.inr w))

/-- Definitional expansion of `blockSolvedPhases`. -/
theorem blockSolvedPhases_def (V b₁ W b₂ : ℕ)
    (cBlock : EuclideanSpace ℝ (Fin V × Fin W)) :
    blockSolvedPhases V b₁ W b₂ cBlock =
      Sum.elim
        (blockPhaseVec (b := b₁) fun v ↦ (phaseSystemPseudoInverse V W cBlock).ofLp (.inl v))
        (blockPhaseVec (b := b₂) fun w ↦ (phaseSystemPseudoInverse V W cBlock).ofLp (.inr w)) := by
  rfl

/-- When `0 < b₁`, `0 < b₂`, and the block-level target vector lies in `(phaseSystemCLM V W).range`,
`blockSolvedPhases` exactly solves the full `(V * b₁) × (W * b₂)` block-constant phase-alignment
system. -/
theorem phaseSystem_blockSolvedPhases_eq_rhs_of_mem_range {V b₁ W b₂ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (ν Ωk Ω3 : ℝ)
    (φtBlock : Fin V → ℝ) (φHBlock : Fin V → Fin W → ℝ) (φrBlock : Fin W → ℝ)
    (hc : WithLp.toLp 2 (phaseSystemRHS ν Ωk Ω3 φtBlock φHBlock φrBlock) ∈
      (phaseSystemCLM V W).range) :
    phaseSystemMatrix (V * b₁) (W * b₂) *ᵥ
        blockSolvedPhases V b₁ W b₂
          (WithLp.toLp 2 (phaseSystemRHS ν Ωk Ω3 φtBlock φHBlock φrBlock)) =
      phaseSystemRHS ν Ωk Ω3 (blockPhaseVec φtBlock)
        (blockPhaseMatrix (b₁ := b₁) (b₂ := b₂) φHBlock)
        (blockPhaseVec φrBlock) := by
  rw [blockSolvedPhases_def, phaseSystem_block_align_iff hb₁ hb₂]
  have hsol := phaseSystemCLM_apply_pseudoInverse_of_mem_range V W hc
  ext ⟨v, w⟩
  have hvw := congrArg (fun u : EuclideanSpace ℝ (Fin V × Fin W) ↦ u (v, w)) hsol
  simpa [phaseSystemMatrix_mulVec_sumElim, phaseSystemCLM_apply] using hvw

/-- Under block-constant channels and channel phases, evaluating `receivedPowerPolar` at
`blockSolvedPhases V b₁ W b₂ cBlock` collapses to `(b₁ * b₂ : ℝ) ^ 2` times the block-level
`receivedPowerPolar` evaluated at `phaseSystemPseudoInverse V W cBlock`. -/
theorem receivedPowerPolar_blockSolvedPhases_collapse {V b₁ W b₂ : ℕ} (L Pt Ωk Ω3 : ℝ)
    (ht : Matrix (Fin 1) (Fin (V * b₁)) ℂ)
    (H : Matrix (Fin (V * b₁)) (Fin (W * b₂)) ℂ)
    (hr : Matrix (Fin (W * b₂)) (Fin 1) ℂ)
    (htBlock : Matrix (Fin 1) (Fin V) ℂ)
    (HBlock : Matrix (Fin V) (Fin W) ℂ)
    (hrBlock : Matrix (Fin W) (Fin 1) ℂ)
    (φtBlock : Fin V → ℝ) (φHBlock : Fin V → Fin W → ℝ) (φrBlock : Fin W → ℝ)
    (cBlock : EuclideanSpace ℝ (Fin V × Fin W))
    (hht : ∀ m : Fin (V * b₁), ht 0 m = htBlock 0 (finProdFinEquiv.symm m).1)
    (hH : ∀ (m : Fin (V * b₁)) (n : Fin (W * b₂)),
      H m n = HBlock (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm n).1)
    (hhr : ∀ n : Fin (W * b₂), hr n 0 = hrBlock (finProdFinEquiv.symm n).1 0) :
    receivedPowerPolar L Pt Ωk Ω3 ht H hr
        (blockPhaseVec φtBlock) (blockPhaseMatrix φHBlock) (blockPhaseVec φrBlock)
        (fun m ↦ blockSolvedPhases V b₁ W b₂ cBlock (.inl m))
        (fun n ↦ blockSolvedPhases V b₁ W b₂ cBlock (.inr n)) =
      (b₁ * b₂ : ℝ) ^ 2 *
        receivedPowerPolar L Pt Ωk Ω3 htBlock HBlock hrBlock φtBlock φHBlock φrBlock
          (fun v ↦ (phaseSystemPseudoInverse V W cBlock).ofLp (.inl v))
          (fun w ↦ (phaseSystemPseudoInverse V W cBlock).ofLp (.inr w)) :=
  receivedPowerPolar_block_collapse L Pt Ωk Ω3 ht H hr htBlock HBlock hrBlock
    (blockPhaseVec φtBlock) (blockPhaseMatrix φHBlock) (blockPhaseVec φrBlock)
    (fun m ↦ blockSolvedPhases V b₁ W b₂ cBlock (.inl m))
    (fun n ↦ blockSolvedPhases V b₁ W b₂ cBlock (.inr n))
    φtBlock φHBlock φrBlock
    (fun v ↦ (phaseSystemPseudoInverse V W cBlock).ofLp (.inl v))
    (fun w ↦ (phaseSystemPseudoInverse V W cBlock).ofLp (.inr w))
    hht hH hhr rfl rfl rfl rfl rfl

/-- Phase vector produced by Algorithm 1 (`main.tex:658-679`): if the full `(V * b₁) × (W * b₂)`
system satisfies `M + N ≤ M * N`, returns `some` using `blockSolvedPhases V b₁ W b₂ cBlock` when
`Nblk ≤ M + N` and `phaseSystemPseudoInverse` on `cFull` when `M + N < Nblk`; returns `none` when
`M * N < M + N`. -/
@[nolint defsWithUnderscore]
def blockFrameworkPhases (V b₁ W b₂ Nblk : ℕ)
    (cBlock : EuclideanSpace ℝ (Fin V × Fin W))
    (cFull : EuclideanSpace ℝ (Fin (V * b₁) × Fin (W * b₂))) :
    Option (Fin (V * b₁) ⊕ Fin (W * b₂) → ℝ) :=
  if V * b₁ + W * b₂ ≤ (V * b₁) * (W * b₂) then
    some (if Nblk ≤ V * b₁ + W * b₂ then
      blockSolvedPhases V b₁ W b₂ cBlock
    else
      (phaseSystemPseudoInverse (V * b₁) (W * b₂) cFull).ofLp)
  else
    none

/-- On the block-solution branch (`blockFrameworkCondition (V * b₁) (W * b₂) Nblk`),
`blockFrameworkPhases` returns `some (blockSolvedPhases V b₁ W b₂ cBlock)`. -/
theorem blockFrameworkPhases_eq_some_block_of_condition {V b₁ W b₂ Nblk : ℕ}
    (hcond : blockFrameworkCondition (V * b₁) (W * b₂) Nblk)
    (cBlock : EuclideanSpace ℝ (Fin V × Fin W))
    (cFull : EuclideanSpace ℝ (Fin (V * b₁) × Fin (W * b₂))) :
    blockFrameworkPhases V b₁ W b₂ Nblk cBlock cFull =
      some (blockSolvedPhases V b₁ W b₂ cBlock) := by
  rw [blockFrameworkCondition_def] at hcond
  simp [blockFrameworkPhases, hcond.1, hcond.2]

/-- On the pseudoinverse fallback branch (`M + N ≤ M * N` and `M + N < Nblk`),
`blockFrameworkPhases` returns `some (phaseSystemPseudoInverse (V * b₁) (W * b₂) cFull).ofLp`. -/
theorem blockFrameworkPhases_eq_some_pseudoInverse_of_fallback {V b₁ W b₂ Nblk : ℕ}
    (h1 : V * b₁ + W * b₂ ≤ (V * b₁) * (W * b₂))
    (h2 : V * b₁ + W * b₂ < Nblk)
    (cBlock : EuclideanSpace ℝ (Fin V × Fin W))
    (cFull : EuclideanSpace ℝ (Fin (V * b₁) × Fin (W * b₂))) :
    blockFrameworkPhases V b₁ W b₂ Nblk cBlock cFull =
      some (phaseSystemPseudoInverse (V * b₁) (W * b₂) cFull).ofLp := by
  simp [blockFrameworkPhases, h1, Nat.not_le_of_lt h2]

/-- When the system is not over-determined (`M * N < M + N`), Algorithm 1 does not execute either
branch and `blockFrameworkPhases` returns `none`. -/
theorem blockFrameworkPhases_eq_none_of_not_overdetermined {V b₁ W b₂ Nblk : ℕ}
    (h : (V * b₁) * (W * b₂) < V * b₁ + W * b₂)
    (cBlock : EuclideanSpace ℝ (Fin V × Fin W))
    (cFull : EuclideanSpace ℝ (Fin (V * b₁) × Fin (W * b₂))) :
    blockFrameworkPhases V b₁ W b₂ Nblk cBlock cFull = none := by
  simp [blockFrameworkPhases, Nat.not_le_of_lt h]

end BlockSolution

end Papers.arxiv_2303_09476
