module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Dmytryshyn, "Versal deformations: A
   tool of linear algebra", arXiv:2312.14910 (v1), https://arxiv.org/abs/2312.14910v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14910.BundleCodim

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Companion Linearizations, Minimum-Norm Sylvester Solvers, and Structured Versality

Block companion linearization `C_P` of a monic matrix polynomial
`P(λ) = λ^d I_n + A_{d-1} λ^{d-1} + ⋯ + A_0`, equivalence between the eigenvalues of `C_P` and the
singular values `det P(λ) = 0` (`¬ IsUnit (P(λ))`), orthogonal Frobenius decomposition
`M = M^s + M^u` into structured (top block row) and unstructured (lower block rows) parts, both the
explicit downward-recursive right-inverse and the unique minimum Frobenius-norm least-squares
solution to the projected Sylvester equation `((X (C_P + M^s) - (C_P + M^s) X))^u = -R^u`,
versality (and non-miniversality for `n ≥ 2`) of the `d * n ^ 2`-parameter structured perturbation
deformation `F ↦ C_{P + F}`, and universal local holomorphic reduction `(S E)⁻¹ * (C_P + E) * S E =
C_{P + F E}` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_14910.blockEntry`, `ofBlock`, `companionLinearization`,
  `evalMonicMatrixPoly`, `mem_distinctEigenvalues_companionLinearization_iff`: block matrix
  extraction/assembly, block companion linearization `C_P`, monic matrix polynomial evaluation
  `P(λ)`, and spectral equivalence `λ ∈ C_P.distinctEigenvalues ↔ ¬ IsUnit (P(λ))`.
* `structuredPart`, `unstructuredPart`, `structuredPart_add_unstructuredPart`,
  `companionLinearization_add_structuredPart`,
  `norm_structuredPart_sq_add_norm_unstructuredPart_sq`, `norm_structuredPart_le`,
  `norm_unstructuredPart_le`: structured/unstructured perturbation split and Frobenius norm bounds.
* `sylvesterUnstructuredSolve`, `unstructuredPart_sylvester_sylvesterUnstructuredSolve`,
  `projectedSylvesterLM`, `sylvesterMinNormSolve`, `projectedSylvesterLM_sylvesterMinNormSolve`,
  `unstructuredPart_sylvester_sylvesterMinNormSolve`,
  `norm_sylvesterMinNormSolve_le_of_leastSquares`, `norm_sylvesterMinNormSolve_lt_of_ne`,
  `norm_eq_norm_sylvesterMinNormSolve_iff`,
  `norm_sylvesterMinNormSolve_le_sylvesterUnstructuredSolve`,
  `exists_sylvesterMinNormSolve_bound`: explicit right-inverse and unique minimum Frobenius-norm
  least-squares solver for the projected Sylvester equation.
* `structuredSubmodule`, `orbitTangentSpace_sup_structuredSubmodule_eq_top`,
  `companionStructuredDeformation`, `isVersal_companionStructuredDeformation`,
  `exists_not_isMiniversal_companionStructuredDeformation`,
  `exists_analytic_companionStructuredReduction`: versality, non-miniversality for `d ≥ 1` and
  `n ≥ 2`, and universal local holomorphic similarity reduction to structured perturbations.

## Source correspondence

In `MinDef_Andrii.tex` (`arXiv:2312.14910v1`):

* Section 5, Equation (5.1) (`\eqref{comp1}`, lines 1099–1116):
  `companionLinearization`, `blockEntry_companionLinearization`, `evalMonicMatrixPoly`,
  `mem_distinctEigenvalues_companionLinearization_iff`.
* Section 5, lines 1117–1177: `structuredPart`, `unstructuredPart`,
  `structuredPart_add_unstructuredPart`, `companionLinearization_add_structuredPart`,
  `norm_structuredPart_sq_add_norm_unstructuredPart_sq`, `norm_structuredPart_le`,
  `norm_unstructuredPart_le`.
* Section 5, Algorithm 5.1 (`\label{alg}`, lines 1204–1206): `projectedSylvesterLM`,
  `sylvesterUnstructuredSolve`, `sylvesterMinNormSolve`,
  `projectedSylvesterLM_sylvesterMinNormSolve`,
  `unstructuredPart_sylvester_sylvesterMinNormSolve`,
  `norm_sylvesterMinNormSolve_le_of_leastSquares`, `norm_sylvesterMinNormSolve_lt_of_ne`,
  `exists_sylvesterMinNormSolve_bound`.
* Section 5, lines 1094 and 1128–1139: `structuredSubmodule`,
  `orbitTangentSpace_sup_structuredSubmodule_eq_top`, `companionStructuredDeformation`,
  `isVersal_companionStructuredDeformation`,
  `exists_not_isMiniversal_companionStructuredDeformation`,
  `exists_analytic_companionStructuredReduction`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_14910

/-! ### Block Matrix Operations, Companion Linearization, and Spectral Equivalence -/

section CompanionLinearization

/-- Extract the `(i, j)` block of size `n × n` from a `(d * n) × (d * n)` complex matrix. -/
def blockEntry {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (i j : Fin d) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun u v ↦ M (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v))

/-- Definitional unfolding of `blockEntry`. -/
theorem blockEntry_def {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (i j : Fin d) :
    blockEntry M i j = Matrix.of fun u v ↦ M (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) := by
  rw [blockEntry]

@[simp, grind =] theorem blockEntry_apply {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (i j : Fin d) (u v : Fin n) :
    blockEntry M i j u v = M (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) := by
  rw [blockEntry]; rfl

/-- Assemble a `(d * n) × (d * n)` complex matrix from its `d × d` grid of `n × n` blocks. -/
def ofBlock {d n : ℕ} (B : Fin d → Fin d → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (d * n)) (Fin (d * n)) ℂ :=
  Matrix.of fun r c ↦
    let p := finProdFinEquiv.symm r; let q := finProdFinEquiv.symm c; B p.1 q.1 p.2 q.2

/-- Definitional unfolding of `ofBlock`. -/
theorem ofBlock_def {d n : ℕ} (B : Fin d → Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ofBlock B = Matrix.of fun r c ↦
      let p := finProdFinEquiv.symm r; let q := finProdFinEquiv.symm c; B p.1 q.1 p.2 q.2 := by
  rw [ofBlock]

@[simp, grind =] theorem blockEntry_ofBlock {d n : ℕ}
    (B : Fin d → Fin d → Matrix (Fin n) (Fin n) ℂ) (i j : Fin d) :
    blockEntry (ofBlock B) i j = B i j := by
  ext u v; simp only [blockEntry, ofBlock, Matrix.of_apply, Equiv.symm_apply_apply]

@[simp, grind =] theorem ofBlock_blockEntry {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) : ofBlock (blockEntry M) = M := by
  ext r c; simp only [blockEntry, ofBlock, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

@[simp] theorem blockEntry_zero {d n : ℕ} (i j : Fin d) :
    blockEntry (0 : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) i j = 0 := by
  ext u v; simp only [blockEntry_apply, Matrix.zero_apply]

@[simp] theorem blockEntry_add {d n : ℕ} (M N : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (i j : Fin d) : blockEntry (M + N) i j = blockEntry M i j + blockEntry N i j := by
  ext u v; simp only [blockEntry_apply, Matrix.add_apply]

@[simp] theorem blockEntry_sub {d n : ℕ} (M N : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (i j : Fin d) : blockEntry (M - N) i j = blockEntry M i j - blockEntry N i j := by
  ext u v; simp only [blockEntry_apply, Matrix.sub_apply]

@[simp] theorem blockEntry_neg {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (i j : Fin d) : blockEntry (-M) i j = -blockEntry M i j := by
  ext u v; simp only [blockEntry_apply, Matrix.neg_apply]

@[simp] theorem blockEntry_smul {d n : ℕ} (c : ℂ) (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (i j : Fin d) : blockEntry (c • M) i j = c • blockEntry M i j := by
  ext u v; simp only [blockEntry_apply, Matrix.smul_apply]

/-- Block formula for matrix multiplication. -/
theorem blockEntry_mul {d n : ℕ} (M N : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (i j : Fin d) :
    blockEntry (M * N) i j = ∑ k : Fin d, blockEntry M i k * blockEntry N k j := by
  ext u v; simp only [blockEntry_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

/-- Frobenius norm bound `‖blockEntry M i j‖ ≤ ‖M‖` for each `n × n` block. -/
theorem norm_blockEntry_le {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (i j : Fin d) :
    ‖blockEntry M i j‖ ≤ ‖M‖ := by
  have hsq : ‖blockEntry M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i))
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Complex.normSq_nonneg _) (Finset.mem_univ j))
    exact Finset.sum_le_sum fun v _ ↦ by simp only [blockEntry_apply, le_refl]
  nlinarith [norm_nonneg (blockEntry M i j), norm_nonneg M]

/-- Block companion linearization `C_P` of a monic matrix polynomial
`P(λ) = λ^d I_n + A_{d-1} λ^{d-1} + ⋯ + A_0`, where `A k` corresponds to `A_{d - 1 - k}`:
block `(0, j)` is `-A j`, block `(i + 1, i)` is `1`, and all other blocks are `0`. -/
def companionLinearization {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (d * n)) (Fin (d * n)) ℂ :=
  Matrix.of fun r c ↦
    let p := finProdFinEquiv.symm r; let q := finProdFinEquiv.symm c
    if p.1.val = 0 then -(A q.1 p.2 q.2)
    else if p.1.val = q.1.val + 1 then (1 : Matrix (Fin n) (Fin n) ℂ) p.2 q.2 else 0

/-- Definitional unfolding of `companionLinearization`. -/
theorem companionLinearization_def {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    companionLinearization A = Matrix.of fun r c ↦
      let p := finProdFinEquiv.symm r; let q := finProdFinEquiv.symm c
      if p.1.val = 0 then -(A q.1 p.2 q.2)
      else if p.1.val = q.1.val + 1 then (1 : Matrix (Fin n) (Fin n) ℂ) p.2 q.2 else 0 := by
  rw [companionLinearization]

@[simp, grind =] theorem companionLinearization_apply {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (r c : Fin (d * n)) :
    companionLinearization A r c =
      let p := finProdFinEquiv.symm r; let q := finProdFinEquiv.symm c
      if p.1.val = 0 then -(A q.1 p.2 q.2)
      else if p.1.val = q.1.val + 1 then (1 : Matrix (Fin n) (Fin n) ℂ) p.2 q.2 else 0 := by
  rw [companionLinearization]; rfl

@[simp, grind =] theorem blockEntry_companionLinearization {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (i j : Fin d) :
    blockEntry (companionLinearization A) i j =
      if i.val = 0 then -A j else if i.val = j.val + 1 then 1 else 0 := by
  ext u v; simp only [blockEntry_apply, companionLinearization_apply, Equiv.symm_apply_apply]
  split_ifs with h0 h1
  · simp only [Matrix.neg_apply]
  · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · simp only [Matrix.zero_apply]

/-- Evaluation `P(lam) = lam ^ d • 1 + ∑ k : Fin d, lam ^ (d - 1 - k.val) • A k` of a monic
`n × n` matrix polynomial of degree `d` at `lam : ℂ`, indexed to match `companionLinearization`
(`A k` is the coefficient of `lam ^ (d - 1 - k.val)`). -/
def evalMonicMatrixPoly {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  lam ^ d • 1 + ∑ k : Fin d, lam ^ (d - 1 - k.val) • A k

/-- Definitional unfolding of `evalMonicMatrixPoly`. -/
theorem evalMonicMatrixPoly_def {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    evalMonicMatrixPoly A lam = lam ^ d • 1 + ∑ k : Fin d, lam ^ (d - 1 - k.val) • A k := by
  rw [evalMonicMatrixPoly]

@[simp, grind =] theorem evalMonicMatrixPoly_apply {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (u v : Fin n) :
    evalMonicMatrixPoly A lam u v =
      lam ^ d * (1 : Matrix (Fin n) (Fin n) ℂ) u v +
        ∑ k : Fin d, lam ^ (d - 1 - k.val) * A k u v := by
  simp [evalMonicMatrixPoly, Matrix.sum_apply]

private lemma mulVec_blockEntry_sum {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (v : Fin (d * n) → ℂ) (i : Fin d) :
    (fun u : Fin n ↦ (M *ᵥ v) (finProdFinEquiv (i, u))) =
      ∑ j : Fin d, blockEntry M i j *ᵥ fun u' ↦ v (finProdFinEquiv (j, u')) := by
  ext u
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, blockEntry_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

private lemma mulVec_evalMonicMatrixPoly {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (w : Fin n → ℂ) :
    evalMonicMatrixPoly A lam *ᵥ w =
      lam ^ d • w + ∑ k : Fin d, lam ^ (d - 1 - k.val) • (A k *ᵥ w) := by
  ext u
  simp only [Matrix.mulVec, dotProduct, evalMonicMatrixPoly_apply, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [Ne.symm hvu]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- **Spectral equivalence of companion linearization.** For degree `d ≥ 1`, a scalar `lam : ℂ` is
an eigenvalue of `companionLinearization A` if and only if `evalMonicMatrixPoly A lam` is not a
unit in `Matrix (Fin n) (Fin n) ℂ` (equivalently `det P(lam) = 0`). -/
theorem mem_distinctEigenvalues_companionLinearization_iff {d n : ℕ} (hd : 1 ≤ d)
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    lam ∈ (companionLinearization A).distinctEigenvalues ↔
      ¬ IsUnit (evalMonicMatrixPoly A lam) := by
  rw [Matrix.mem_distinctEigenvalues_iff_exists_eigenvector, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  let C := companionLinearization A
  let idxLast : Fin d := ⟨d - 1, by omega⟩
  let idxZero : Fin d := ⟨0, by omega⟩
  constructor
  · rintro ⟨v, hv_ne, hv_eig⟩
    let vB : Fin d → Fin n → ℂ := fun i u ↦ v (finProdFinEquiv (i, u))
    have hrow_pos : ∀ (i : Fin d), i.val ≠ 0 →
        vB ⟨i.val - 1, by omega⟩ = lam • vB i := by
      intro i hi0
      have hblk := mulVec_blockEntry_sum C v i
      have hlam : (fun u ↦ (C *ᵥ v) (finProdFinEquiv (i, u))) = lam • vB i := by
        ext u; exact congr_fun hv_eig (finProdFinEquiv (i, u))
      rw [hlam] at hblk
      let iprev : Fin d := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single iprev] at hblk
      · have hi_eq : i.val = iprev.val + 1 := by simp [iprev]; omega
        simp only [C, blockEntry_companionLinearization, hi_eq, Nat.succ_ne_zero, ↓reduceIte,
          Matrix.one_mulVec] at hblk
        exact hblk.symm
      · intro j _ hj
        have hij : i.val ≠ j.val + 1 := fun h1 ↦ hj (by ext; simp [iprev]; omega)
        simp only [C, blockEntry_companionLinearization, hi0, hij, ↓reduceIte, Matrix.zero_mulVec]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hvB_pow : ∀ m : ℕ, (hm : m < d) →
        vB ⟨d - 1 - m, by omega⟩ = lam ^ m • vB idxLast := by
      intro m
      induction m with
      | zero => intro _; simp [idxLast]
      | succ m ih =>
        intro hm
        let i_succ : Fin d := ⟨d - 1 - m, by omega⟩
        have hi0 : i_succ.val ≠ 0 := by simp [i_succ]; omega
        have hprev : (⟨i_succ.val - 1, by omega⟩ : Fin d) = ⟨d - 1 - (m + 1), by omega⟩ := by
          ext; simp [i_succ]; omega
        rw [← hprev, hrow_pos i_succ hi0, ih (by omega), pow_succ', mul_smul]
    have hvB_all : ∀ k : Fin d, vB k = lam ^ (d - 1 - k.val) • vB idxLast := by
      intro k
      have hk := hvB_pow (d - 1 - k.val) (by omega)
      have hkeq : (⟨d - 1 - (d - 1 - k.val), by omega⟩ : Fin d) = k := by ext; simp; omega
      simpa [hkeq] using hk
    refine ⟨vB idxLast, ?_, ?_⟩
    · intro hw0
      apply hv_ne
      ext r
      rcases finProdFinEquiv.surjective r with ⟨⟨k, u⟩, rfl⟩
      change vB k u = 0
      rw [hvB_all k, hw0, smul_zero, Pi.zero_apply]
    · have hblk0 := mulVec_blockEntry_sum C v idxZero
      have hlam0 : (fun u ↦ (C *ᵥ v) (finProdFinEquiv (idxZero, u))) = lam • vB idxZero := by
        ext u; exact congr_fun hv_eig (finProdFinEquiv (idxZero, u))
      rw [hlam0] at hblk0
      have hsum0 : (∑ j : Fin d, blockEntry C idxZero j *ᵥ vB j) =
          -∑ j : Fin d, lam ^ (d - 1 - j.val) • (A j *ᵥ vB idxLast) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [C, blockEntry_companionLinearization, idxZero, ↓reduceIte, hvB_all j,
          Matrix.mulVec_smul, Matrix.neg_mulVec, smul_neg]
      have hd_pow : lam • vB idxZero = lam ^ d • vB idxLast := by
        rw [hvB_all idxZero]
        have hexp : d - 1 - idxZero.val = d - 1 := by simp [idxZero]
        have hd1 : (d - 1) + 1 = d := by omega
        rw [hexp, ← mul_smul, ← pow_succ', hd1]
      rw [mulVec_evalMonicMatrixPoly, ← hd_pow, hblk0, hsum0, neg_add_cancel]
  · rintro ⟨w, hw_ne, hw_zero⟩
    let v : Fin (d * n) → ℂ := fun r ↦
      let p := finProdFinEquiv.symm r
      (lam ^ (d - 1 - p.1.val) • w) p.2
    have hvB : ∀ (j : Fin d), (fun u ↦ v (finProdFinEquiv (j, u))) =
        lam ^ (d - 1 - j.val) • w := by
      intro j; ext u; simp only [v, Equiv.symm_apply_apply]
    refine ⟨v, ?_, ?_⟩
    · intro hv0
      apply hw_ne
      ext u
      have hlast := congr_fun (hvB idxLast) u
      have hexp : d - 1 - idxLast.val = 0 := by simp [idxLast]
      rw [hv0, hexp, pow_zero, one_smul] at hlast
      exact hlast.symm
    · ext r
      rcases finProdFinEquiv.surjective r with ⟨⟨i, u⟩, rfl⟩
      have hblk := congr_fun (mulVec_blockEntry_sum C v i) u
      rw [Pi.smul_apply, hblk]
      by_cases hi0 : i.val = 0
      · have hi_eq : i = idxZero := Fin.ext hi0
        subst hi_eq
        have hsum0 : (∑ j : Fin d, blockEntry C idxZero j *ᵥ
            fun u' ↦ v (finProdFinEquiv (j, u'))) =
            -∑ j : Fin d, lam ^ (d - 1 - j.val) • (A j *ᵥ w) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [C, blockEntry_companionLinearization, idxZero, ↓reduceIte, hvB j,
            Matrix.mulVec_smul, Matrix.neg_mulVec, smul_neg]
        have hpoly := eq_neg_of_add_eq_zero_right
          ((mulVec_evalMonicMatrixPoly A lam w).symm.trans hw_zero)
        have hrhs : lam • v (finProdFinEquiv (idxZero, u)) = (lam ^ d • w) u := by
          have h0 := congr_fun (hvB idxZero) u
          have hexp : d - 1 - idxZero.val = d - 1 := by simp [idxZero]
          have hd1 : (d - 1) + 1 = d := by omega
          rw [h0, hexp]
          simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_succ', hd1]
        rw [hsum0, hpoly, neg_neg, ← hrhs]
      · let iprev : Fin d := ⟨i.val - 1, by omega⟩
        have hsum_i : (∑ j : Fin d, blockEntry C i j *ᵥ
            fun u' ↦ v (finProdFinEquiv (j, u'))) = lam ^ (d - 1 - iprev.val) • w := by
          rw [Finset.sum_eq_single iprev]
          · have hik : i.val = iprev.val + 1 := by simp [iprev]; omega
            simp only [C, blockEntry_companionLinearization, hik, Nat.succ_ne_zero, ↓reduceIte,
              Matrix.one_mulVec, hvB iprev]
          · intro j _ hj
            have hij : i.val ≠ j.val + 1 := fun h1 ↦ hj (by ext; simp [iprev]; omega)
            simp only [C, blockEntry_companionLinearization, hi0, hij, ↓reduceIte,
              Matrix.zero_mulVec]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hexp : d - 1 - iprev.val = (d - 1 - i.val) + 1 := by simp [iprev]; omega
        have hi_v := congr_fun (hvB i) u
        rw [hsum_i, hexp, pow_succ', mul_smul, Pi.smul_apply, ← hi_v, smul_eq_mul]

end CompanionLinearization

/-! ### Structured and Unstructured Perturbation Split -/

section StructuredSplit

/-- Structured part `M^s` of a `(d * n) × (d * n)` matrix `M`, retaining block row `0` and zeroing
block rows `≥ 1`. -/
def structuredPart {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    Matrix (Fin (d * n)) (Fin (d * n)) ℂ :=
  Matrix.of fun r c ↦ if (finProdFinEquiv.symm r).1.val = 0 then M r c else 0

/-- Unstructured part `M^u` of a `(d * n) × (d * n)` matrix `M`, zeroing block row `0` and
retaining block rows `≥ 1`. -/
def unstructuredPart {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    Matrix (Fin (d * n)) (Fin (d * n)) ℂ :=
  Matrix.of fun r c ↦ if (finProdFinEquiv.symm r).1.val = 0 then 0 else M r c

/-- Definitional unfolding of `structuredPart`. -/
theorem structuredPart_def {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    structuredPart M =
      Matrix.of fun r c ↦ if (finProdFinEquiv.symm r).1.val = 0 then M r c else 0 := by
  rw [structuredPart]

/-- Definitional unfolding of `unstructuredPart`. -/
theorem unstructuredPart_def {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    unstructuredPart M =
      Matrix.of fun r c ↦ if (finProdFinEquiv.symm r).1.val = 0 then 0 else M r c := by
  rw [unstructuredPart]

@[simp, grind =] theorem structuredPart_apply {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (r c : Fin (d * n)) :
    structuredPart M r c = if (finProdFinEquiv.symm r).1.val = 0 then M r c else 0 := by
  rw [structuredPart]; rfl

@[simp, grind =] theorem unstructuredPart_apply {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (r c : Fin (d * n)) :
    unstructuredPart M r c = if (finProdFinEquiv.symm r).1.val = 0 then 0 else M r c := by
  rw [unstructuredPart]; rfl

@[simp] theorem blockEntry_structuredPart {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (i j : Fin d) :
    blockEntry (structuredPart M) i j = if i.val = 0 then blockEntry M i j else 0 := by
  ext u v; simp only [blockEntry_apply, structuredPart_apply, Equiv.symm_apply_apply]
  split_ifs <;> simp

@[simp] theorem blockEntry_unstructuredPart {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (i j : Fin d) :
    blockEntry (unstructuredPart M) i j = if i.val = 0 then 0 else blockEntry M i j := by
  ext u v; simp only [blockEntry_apply, unstructuredPart_apply, Equiv.symm_apply_apply]
  split_ifs <;> simp

/-- Decomposition `M = M^s + M^u` into structured and unstructured parts. -/
@[simp] theorem structuredPart_add_unstructuredPart {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) : structuredPart M + unstructuredPart M = M := by
  ext r c; simp only [Matrix.add_apply, structuredPart_apply, unstructuredPart_apply]
  split_ifs <;> ring

/-- Idempotence of `structuredPart`. -/
@[simp] theorem structuredPart_structuredPart {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    structuredPart (structuredPart M) = structuredPart M := by
  ext r c; simp only [structuredPart_apply]; split_ifs <;> rfl

/-- Idempotence of `unstructuredPart`. -/
@[simp] theorem unstructuredPart_unstructuredPart {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    unstructuredPart (unstructuredPart M) = unstructuredPart M := by
  ext r c; simp only [unstructuredPart_apply]; split_ifs <;> rfl

/-- Mutual annihilation `(M^u)^s = 0`. -/
@[simp] theorem structuredPart_unstructuredPart {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) : structuredPart (unstructuredPart M) = 0 := by
  ext r c; simp only [structuredPart_apply, unstructuredPart_apply, Matrix.zero_apply]
  split_ifs <;> rfl

/-- Mutual annihilation `(M^s)^u = 0`. -/
@[simp] theorem unstructuredPart_structuredPart {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) : unstructuredPart (structuredPart M) = 0 := by
  ext r c; simp only [structuredPart_apply, unstructuredPart_apply, Matrix.zero_apply]
  split_ifs <;> rfl

@[simp] theorem structuredPart_zero {d n : ℕ} :
    structuredPart (0 : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) = 0 := by
  ext r c; simp only [structuredPart_apply, Matrix.zero_apply, ite_self]

@[simp] theorem structuredPart_add {d n : ℕ} (M N : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    structuredPart (M + N) = structuredPart M + structuredPart N := by
  ext r c; simp only [structuredPart_apply, Matrix.add_apply]; split_ifs <;> ring

@[simp] theorem structuredPart_sub {d n : ℕ} (M N : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    structuredPart (M - N) = structuredPart M - structuredPart N := by
  ext r c; simp only [structuredPart_apply, Matrix.sub_apply]; split_ifs <;> ring

@[simp] theorem structuredPart_neg {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    structuredPart (-M) = -structuredPart M := by
  ext r c; simp only [structuredPart_apply, Matrix.neg_apply]; split_ifs <;> ring

@[simp] theorem structuredPart_smul {d n : ℕ} (c : ℂ) (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    structuredPart (c • M) = c • structuredPart M := by
  ext r c'; simp only [structuredPart_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp] theorem unstructuredPart_zero {d n : ℕ} :
    unstructuredPart (0 : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) = 0 := by
  ext r c; simp only [unstructuredPart_apply, Matrix.zero_apply, ite_self]

@[simp] theorem unstructuredPart_add {d n : ℕ} (M N : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    unstructuredPart (M + N) = unstructuredPart M + unstructuredPart N := by
  ext r c; simp only [unstructuredPart_apply, Matrix.add_apply]; split_ifs <;> ring

@[simp] theorem unstructuredPart_sub {d n : ℕ} (M N : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    unstructuredPart (M - N) = unstructuredPart M - unstructuredPart N := by
  ext r c; simp only [unstructuredPart_apply, Matrix.sub_apply]; split_ifs <;> ring

@[simp] theorem unstructuredPart_neg {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    unstructuredPart (-M) = -unstructuredPart M := by
  ext r c; simp only [unstructuredPart_apply, Matrix.neg_apply]; split_ifs <;> ring

@[simp] theorem unstructuredPart_smul {d n : ℕ} (c : ℂ) (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    unstructuredPart (c • M) = c • unstructuredPart M := by
  ext r c'; simp only [unstructuredPart_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- `ℂ`-linear projection `M ↦ M^s`. -/
def structuredPartLM (d n : ℕ) :
    Matrix (Fin (d * n)) (Fin (d * n)) ℂ →ₗ[ℂ] Matrix (Fin (d * n)) (Fin (d * n)) ℂ where
  toFun := structuredPart
  map_add' := structuredPart_add
  map_smul' := structuredPart_smul

/-- `ℂ`-linear projection `M ↦ M^u`. -/
def unstructuredPartLM (d n : ℕ) :
    Matrix (Fin (d * n)) (Fin (d * n)) ℂ →ₗ[ℂ] Matrix (Fin (d * n)) (Fin (d * n)) ℂ where
  toFun := unstructuredPart
  map_add' := unstructuredPart_add
  map_smul' := unstructuredPart_smul

@[simp, grind =] theorem structuredPartLM_apply {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    structuredPartLM d n M = structuredPart M := by rw [structuredPartLM]; rfl

@[simp, grind =] theorem unstructuredPartLM_apply {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    unstructuredPartLM d n M = unstructuredPart M := by rw [unstructuredPartLM]; rfl

/-- Adding a structured matrix `M^s` to `C_P` produces the companion linearization `C_{P + F}` with
explicit coefficient perturbation `F j = -M_{0, j}`. -/
theorem companionLinearization_add_structuredPart_eq {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    companionLinearization A + structuredPart M =
      companionLinearization (A + fun j : Fin d ↦
        -blockEntry M ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j) := by
  ext r c
  rcases finProdFinEquiv.surjective r with ⟨⟨i, u⟩, rfl⟩
  rcases finProdFinEquiv.surjective c with ⟨⟨j, v⟩, rfl⟩
  simp only [Matrix.add_apply, companionLinearization_apply, structuredPart_apply,
    Equiv.symm_apply_apply, Pi.add_apply]
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, Nat.zero_lt_of_lt j.isLt⟩ := Fin.ext hi
    subst hi0
    simp only [↓reduceIte, Matrix.neg_apply, blockEntry_apply]
    ring
  · simp only [hi, ↓reduceIte, add_zero]

/-- Adding any structured matrix `M^s` to `C_P` yields `C_{P + F}` for some coefficient
perturbation `F`. -/
theorem companionLinearization_add_structuredPart {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    ∃ F : Fin d → Matrix (Fin n) (Fin n) ℂ,
      companionLinearization A + structuredPart M = companionLinearization (A + F) :=
  ⟨fun j ↦ -blockEntry M ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j,
    companionLinearization_add_structuredPart_eq A M⟩

/-- Orthogonal Pythagoras identity `‖M^s‖^2 + ‖M^u‖^2 = ‖M‖^2` in the Frobenius norm. -/
theorem norm_structuredPart_sq_add_norm_unstructuredPart_sq {d n : ℕ}
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    ‖structuredPart M‖ ^ 2 + ‖unstructuredPart M‖ ^ 2 = ‖M‖ ^ 2 := by
  simp only [Matrix.frobenius_norm_sq_eq_sum_normSq, ← Finset.sum_add_distrib,
    structuredPart_apply, unstructuredPart_apply]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp

/-- Frobenius norm contraction `‖M^s‖ ≤ ‖M‖`. -/
theorem norm_structuredPart_le {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    ‖structuredPart M‖ ≤ ‖M‖ := by
  have h := norm_structuredPart_sq_add_norm_unstructuredPart_sq M
  nlinarith [norm_nonneg (structuredPart M), norm_nonneg (unstructuredPart M), norm_nonneg M]

/-- Frobenius norm contraction `‖M^u‖ ≤ ‖M‖`. -/
theorem norm_unstructuredPart_le {d n : ℕ} (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    ‖unstructuredPart M‖ ≤ ‖M‖ := by
  have h := norm_structuredPart_sq_add_norm_unstructuredPart_sq M
  nlinarith [norm_nonneg (structuredPart M), norm_nonneg (unstructuredPart M), norm_nonneg M]

end StructuredSplit

/-! ### Explicit and Minimum Frobenius-Norm Projected Sylvester Solvers -/

section SylvesterAndMinNorm

/-- Structural downward recursion helper computing the `(row, col)` block of the projected
Sylvester solution after `m` steps upward from the bottom block row. -/
def sylvesterBlockAux {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    ℕ → Fin d → Fin d → Matrix (Fin n) (Fin n) ℂ
  | 0, _, _ => 0
  | m + 1, row, col =>
    if h : row.val + 1 < d then
      let row' : Fin d := ⟨row.val + 1, h⟩
      blockEntry R row' col +
        sylvesterBlockAux A M R m row' ⟨0, Nat.zero_lt_of_lt h⟩ *
          (-A col + blockEntry M ⟨0, Nat.zero_lt_of_lt h⟩ col) +
        (if hc : col.val + 1 < d then sylvesterBlockAux A M R m row' ⟨col.val + 1, hc⟩ else 0)
    else 0

/-- `(row, col)` block of the explicit projected Sylvester right-inverse, defined by downward
recursion from `row = d - 1` (`X_{d-1, •} = 0`) down to `row = 0`. -/
def sylvesterBlock {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (row col : Fin d) :
    Matrix (Fin n) (Fin n) ℂ :=
  sylvesterBlockAux A M R (d - 1 - row.val) row col

/-- Explicit `ℂ`-linear right-inverse `X = sylvesterUnstructuredSolve A M R` satisfying
`unstructuredPart (X * (C_P + M^s) - (C_P + M^s) * X) = -unstructuredPart R`. -/
def sylvesterUnstructuredSolve {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    Matrix (Fin (d * n)) (Fin (d * n)) ℂ :=
  ofBlock (sylvesterBlock A M R)

/-- Definitional unfolding of `sylvesterUnstructuredSolve`. -/
theorem sylvesterUnstructuredSolve_def {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    sylvesterUnstructuredSolve A M R = ofBlock (sylvesterBlock A M R) := by
  rw [sylvesterUnstructuredSolve]

private theorem sylvesterBlock_step {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) {row : Fin d} (h : row.val + 1 < d)
    (col : Fin d) :
    sylvesterBlock A M R row col =
      blockEntry R ⟨row.val + 1, h⟩ col +
        sylvesterBlock A M R ⟨row.val + 1, h⟩ ⟨0, Nat.zero_lt_of_lt h⟩ *
          (-A col + blockEntry M ⟨0, Nat.zero_lt_of_lt h⟩ col) +
        (if hc : col.val + 1 < d then
          sylvesterBlock A M R ⟨row.val + 1, h⟩ ⟨col.val + 1, hc⟩ else 0) := by
  have hm : d - 1 - row.val = (d - 1 - (row.val + 1)) + 1 := by omega
  simp only [sylvesterBlock, hm, sylvesterBlockAux]
  split_ifs <;> rfl

private theorem sylvesterBlockAux_add {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M R₁ R₂ : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (m : ℕ) (row col : Fin d) :
    sylvesterBlockAux A M (R₁ + R₂) m row col =
      sylvesterBlockAux A M R₁ m row col + sylvesterBlockAux A M R₂ m row col := by
  induction m generalizing row col with
  | zero => simp [sylvesterBlockAux]
  | succ m ih =>
    simp only [sylvesterBlockAux]
    split_ifs <;> simp only [blockEntry_add, ih, add_mul, add_zero] <;> abel

private theorem sylvesterBlockAux_smul {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (c : ℂ) (m : ℕ) (row col : Fin d) :
    sylvesterBlockAux A M (c • R) m row col = c • sylvesterBlockAux A M R m row col := by
  induction m generalizing row col with
  | zero => simp [sylvesterBlockAux]
  | succ m ih =>
    simp only [sylvesterBlockAux]
    split_ifs <;> simp only [blockEntry_smul, ih, smul_add, smul_mul_assoc, smul_zero]

private theorem sylvesterBlockAux_unstructuredPart {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (m : ℕ) (row col : Fin d) :
    sylvesterBlockAux A M (unstructuredPart R) m row col =
      sylvesterBlockAux A M R m row col := by
  induction m generalizing row col with
  | zero => simp [sylvesterBlockAux]
  | succ m ih =>
    simp only [sylvesterBlockAux]
    by_cases h : row.val + 1 < d
    · have hne : row.val + 1 ≠ 0 := by omega
      simp only [h, ↓reduceDIte, blockEntry_unstructuredPart, hne, ↓reduceIte, ih]
    · simp only [h, ↓reduceDIte]

/-- `ℂ`-linear map `R ↦ sylvesterUnstructuredSolve A M R`. -/
def sylvesterUnstructuredSolveLM {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    Matrix (Fin (d * n)) (Fin (d * n)) ℂ →ₗ[ℂ] Matrix (Fin (d * n)) (Fin (d * n)) ℂ where
  toFun R := sylvesterUnstructuredSolve A M R
  map_add' R₁ R₂ := by
    ext r c; simp only [sylvesterUnstructuredSolve, ofBlock, Matrix.of_apply, Matrix.add_apply,
      sylvesterBlock, sylvesterBlockAux_add]
  map_smul' c R := by
    ext r c'; simp only [sylvesterUnstructuredSolve, ofBlock, Matrix.of_apply, RingHom.id_apply,
      Matrix.smul_apply, sylvesterBlock, sylvesterBlockAux_smul]

/-- `sylvesterUnstructuredSolve` depends on `R` only through `unstructuredPart R`. -/
theorem sylvesterUnstructuredSolve_unstructuredPart {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    sylvesterUnstructuredSolve A M (unstructuredPart R) = sylvesterUnstructuredSolve A M R := by
  ext r c; simp only [sylvesterUnstructuredSolve, ofBlock, Matrix.of_apply, sylvesterBlock,
    sylvesterBlockAux_unstructuredPart]

/-- Exact right-inverse property of `sylvesterUnstructuredSolve`: for any `A`, `M`, `R`,
`X = sylvesterUnstructuredSolve A M R` solves
`((X (C_P + M^s) - (C_P + M^s) X))^u = -R^u`. -/
theorem unstructuredPart_sylvester_sylvesterUnstructuredSolve {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    unstructuredPart
      (sylvesterUnstructuredSolve A M R * (companionLinearization A + structuredPart M) -
        (companionLinearization A + structuredPart M) * sylvesterUnstructuredSolve A M R) =
      -unstructuredPart R := by
  let X := sylvesterUnstructuredSolve A M R
  let C := companionLinearization A + structuredPart M
  ext r c
  rcases finProdFinEquiv.surjective r with ⟨⟨i, u⟩, rfl⟩
  rcases finProdFinEquiv.surjective c with ⟨⟨j, v⟩, rfl⟩
  simp only [unstructuredPart_apply, Matrix.neg_apply, Equiv.symm_apply_apply]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, neg_zero]
  · simp only [hi, ↓reduceIte]
    have hi_pos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    have hblock : blockEntry (X * C - C * X) i j = -blockEntry R i j := by
      rw [blockEntry_sub, blockEntry_mul, blockEntry_mul]
      have hXC : blockEntry X i ⟨0, hd⟩ * (-A j + blockEntry M ⟨0, hd⟩ j) +
          (if hc : j.val + 1 < d then blockEntry X i ⟨j.val + 1, hc⟩ else 0) =
          ∑ k : Fin d, blockEntry X i k * blockEntry C k j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
        congr 1
        · simp [C]
        · split_ifs with hc
          · have hmem : (⟨j.val + 1, hc⟩ : Fin d) ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d) := by
              simp [Fin.ext_iff]
            rw [Finset.sum_eq_single (⟨j.val + 1, hc⟩ : Fin d)]
            · simp [C]
            · intro k hk hne
              have hk0 : k.val ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hk) (Fin.ext h0)
              have hkj : k.val ≠ j.val + 1 := fun h1 ↦ hne (Fin.ext h1)
              simp [C, hk0, hkj]
            · intro hnot; exact absurd hmem hnot
          · symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk0 : k.val ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hk) (Fin.ext h0)
            have hkj : k.val ≠ j.val + 1 := by omega
            simp [C, hk0, hkj]
      let iprev : Fin d := ⟨i.val - 1, by omega⟩
      have hCX : ∑ k : Fin d, blockEntry C i k * blockEntry X k j = blockEntry X iprev j := by
        rw [Finset.sum_eq_single iprev]
        · have hik : i.val = iprev.val + 1 := by simp [iprev]; omega
          simp [C, hik]
        · intro k _ hne
          have hik : i.val ≠ k.val + 1 := fun h1 ↦ hne (by ext; simp [iprev]; omega)
          simp [C, hi, hik]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [← hXC, hCX]
      have hiprev_lt : iprev.val + 1 < d := by simp [iprev]; omega
      have hrec := sylvesterBlock_step A M R (row := iprev) hiprev_lt j
      have hid : (⟨iprev.val + 1, hiprev_lt⟩ : Fin d) = i := by ext; simp [iprev]; omega
      rw [hid] at hrec
      have hX_prev : blockEntry X iprev j = sylvesterBlock A M R iprev j :=
        blockEntry_ofBlock _ iprev j
      have hX_0 : blockEntry X i ⟨0, hd⟩ = sylvesterBlock A M R i ⟨0, hd⟩ :=
        blockEntry_ofBlock _ i ⟨0, hd⟩
      have hX_next : (if hc : j.val + 1 < d then blockEntry X i ⟨j.val + 1, hc⟩ else 0) =
          (if hc : j.val + 1 < d then sylvesterBlock A M R i ⟨j.val + 1, hc⟩ else 0) := by
        split_ifs with hc
        · exact blockEntry_ofBlock _ i ⟨j.val + 1, hc⟩
        · rfl
      rw [hX_prev, hX_0, hX_next, hrec]; abel
    simpa only [blockEntry_apply, Matrix.neg_apply] using congr_fun (congr_fun hblock u) v

private theorem exists_sylvesterBlockAux_bound {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) (row col : Fin d),
      ‖M‖ ≤ 1 → ‖sylvesterBlockAux A M R m row col‖ ≤ C * ‖unstructuredPart R‖ := by
  induction m with
  | zero => exact ⟨0, le_refl 0, fun _ _ _ _ _ ↦ by simp [sylvesterBlockAux]⟩
  | succ m ih =>
    obtain ⟨Cₘ, hCₘ, hbound⟩ := ih
    let Cₐ : ℝ := ∑ col : Fin d, ‖A col‖
    have hCₐ : 0 ≤ Cₐ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine ⟨1 + Cₘ * (Cₐ + 1) + Cₘ, by positivity, fun M R row col hM ↦ ?_⟩
    simp only [sylvesterBlockAux]
    by_cases h : row.val + 1 < d
    · simp only [h, ↓reduceDIte]
      set row' : Fin d := ⟨row.val + 1, h⟩
      have hne : row'.val ≠ 0 := by simp [row']
      set t1 := blockEntry R row' col
      set t2 := sylvesterBlockAux A M R m row' ⟨0, Nat.zero_lt_of_lt h⟩ *
        (-A col + blockEntry M ⟨0, Nat.zero_lt_of_lt h⟩ col)
      set t3 := if hc : col.val + 1 < d then
        sylvesterBlockAux A M R m row' ⟨col.val + 1, hc⟩ else 0
      have hR_le : ‖t1‖ ≤ ‖unstructuredPart R‖ := by
        dsimp only [t1]
        rw [show blockEntry R row' col = blockEntry (unstructuredPart R) row' col by
          simp [blockEntry_unstructuredPart, hne]]
        exact norm_blockEntry_le _ _ _
      have hA_le : ‖-A col + blockEntry M ⟨0, Nat.zero_lt_of_lt h⟩ col‖ ≤ Cₐ + 1 :=
        (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le
          (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ col)))
          ((norm_blockEntry_le M _ _).trans hM))
      have hmul_le : ‖t2‖ ≤ Cₘ * (Cₐ + 1) * ‖unstructuredPart R‖ :=
        (Matrix.frobenius_norm_mul _ _).trans ((mul_le_mul (hbound M R row' _ hM) hA_le
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have h3_le : ‖t3‖ ≤ Cₘ * ‖unstructuredPart R‖ := by
        dsimp only [t3]; split_ifs with hc
        · exact hbound M R row' _ hM
        · simp only [norm_zero]; exact mul_nonneg hCₘ (norm_nonneg _)
      have htri : ‖t1 + t2 + t3‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ :=
        (norm_add_le (t1 + t2) t3).trans (add_le_add_left (norm_add_le t1 t2) ‖t3‖)
      nlinarith
    · simp only [h, ↓reduceDIte, norm_zero]; positivity

/-- Uniform Frobenius norm bound on `sylvesterUnstructuredSolve A M R` over `‖M‖ ≤ 1`. -/
theorem exists_sylvesterUnstructuredSolve_bound {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ),
      ‖M‖ ≤ 1 → ‖sylvesterUnstructuredSolve A M R‖ ≤ C * ‖unstructuredPart R‖ := by
  choose Cₘ hCₘ_nonneg hCₘ using exists_sylvesterBlockAux_bound A
  let C_tot : ℝ := 1 + ∑ row : Fin d, ∑ col : Fin d, Cₘ (d - 1 - row.val)
  have hC_sum : 0 ≤ ∑ row : Fin d, ∑ col : Fin d, Cₘ (d - 1 - row.val) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCₘ_nonneg _
  have hCtot_ge : 1 ≤ C_tot := by dsimp only [C_tot]; linarith
  refine ⟨C_tot, hCtot_ge, fun M R hM ↦ ?_⟩
  have hsq : ‖sylvesterUnstructuredSolve A M R‖ ^ 2 ≤ (C_tot * ‖unstructuredPart R‖) ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hinner : ∑ row : Fin d, ∑ u : Fin n, ∑ col : Fin d, ∑ v : Fin n,
        Complex.normSq (sylvesterUnstructuredSolve A M R
          (finProdFinEquiv (row, u)) (finProdFinEquiv (col, v))) =
        ∑ row : Fin d, ∑ col : Fin d, ‖sylvesterBlock A M R row col‖ ^ 2 := by
      refine Finset.sum_congr rfl fun row _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [sylvesterUnstructuredSolve, ofBlock, Matrix.of_apply, Equiv.symm_apply_apply]
    have hprod_sum : ∀ r : Fin (d * n),
        ∑ c : Fin (d * n), Complex.normSq (sylvesterUnstructuredSolve A M R r c) =
        ∑ col : Fin d, ∑ v : Fin n,
          Complex.normSq (sylvesterUnstructuredSolve A M R r (finProdFinEquiv (col, v))) := by
      intro r; rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [hprod_sum, hinner]
    calc
      ∑ row : Fin d, ∑ col : Fin d, ‖sylvesterBlock A M R row col‖ ^ 2
          ≤ ∑ row : Fin d, ∑ col : Fin d,
              (Cₘ (d - 1 - row.val) * ‖unstructuredPart R‖) ^ 2 := by
            refine Finset.sum_le_sum fun row _ ↦ Finset.sum_le_sum fun col _ ↦ ?_
            have hb : ‖sylvesterBlock A M R row col‖ ≤
                Cₘ (d - 1 - row.val) * ‖unstructuredPart R‖ :=
              hCₘ (d - 1 - row.val) M R row col hM
            nlinarith [norm_nonneg (sylvesterBlock A M R row col), hCₘ_nonneg (d - 1 - row.val),
              norm_nonneg (unstructuredPart R)]
      _ = (∑ row : Fin d, ∑ col : Fin d, Cₘ (d - 1 - row.val) ^ 2) * ‖unstructuredPart R‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.sum_mul]
      _ ≤ (∑ row : Fin d, ∑ col : Fin d, Cₘ (d - 1 - row.val)) ^ 2 * ‖unstructuredPart R‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact (Finset.sum_le_sum fun row _ ↦
              Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ hCₘ_nonneg _).trans
              (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCₘ_nonneg _)
      _ ≤ C_tot ^ 2 * ‖unstructuredPart R‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _); nlinarith
      _ = (C_tot * ‖unstructuredPart R‖) ^ 2 := (mul_pow _ _ _).symm
  have hprod_nn : 0 ≤ C_tot * ‖unstructuredPart R‖ := by positivity
  nlinarith [norm_nonneg (sylvesterUnstructuredSolve A M R)]

/-- `ℂ`-linear projected Sylvester operator
`X ↦ unstructuredPart (X * (C_P + M^s) - (C_P + M^s) * X)` on `(d * n) × (d * n)` complex
matrices. -/
def projectedSylvesterLM {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    Matrix (Fin (d * n)) (Fin (d * n)) ℂ →ₗ[ℂ] Matrix (Fin (d * n)) (Fin (d * n)) ℂ :=
  (unstructuredPartLM d n).comp (adCommutator (companionLinearization A + structuredPart M))

/-- Definitional unfolding of `projectedSylvesterLM`. -/
theorem projectedSylvesterLM_def {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    projectedSylvesterLM A M =
      (unstructuredPartLM d n).comp
        (adCommutator (companionLinearization A + structuredPart M)) := by
  rw [projectedSylvesterLM]

@[simp, grind =] theorem projectedSylvesterLM_apply {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M X : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    projectedSylvesterLM A M X =
      unstructuredPart (X * (companionLinearization A + structuredPart M) -
        (companionLinearization A + structuredPart M) * X) := by
  simp [projectedSylvesterLM]

/-- `sylvesterUnstructuredSolve A M R` maps under `projectedSylvesterLM A M` to
`-unstructuredPart R`. -/
theorem projectedSylvesterLM_sylvesterUnstructuredSolve {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    projectedSylvesterLM A M (sylvesterUnstructuredSolve A M R) = -unstructuredPart R := by
  rw [projectedSylvesterLM_apply]
  exact unstructuredPart_sylvester_sylvesterUnstructuredSolve A M R

private lemma frob_smul_eq {N : ℕ} (c : ℂ) (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.smul c X = c • X := by
  refine ext_inner_right ℂ fun Y ↦ ?_
  rw [Matrix.frobenius_inner_smul_left]
  exact @inner_smul_left ℂ (Matrix (Fin N) (Fin N) ℂ) _
    Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace X Y c

private def toFrobSubmodule {N : ℕ} (S : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)) :
    @Submodule ℂ (Matrix (Fin N) (Fin N) ℂ) _ _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule :=
  @Submodule.mk ℂ (Matrix (Fin N) (Fin N) ℂ) _ _
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    { carrier := (S : Set (Matrix (Fin N) (Fin N) ℂ))
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem }
    fun c {X} hX ↦ by
      change Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.smul c X ∈
        (S : Set (Matrix (Fin N) (Fin N) ℂ))
      rw [frob_smul_eq]
      exact S.smul_mem c hX

private theorem mem_toFrobSubmodule_iff {N : ℕ} (S : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ))
    (X : Matrix (Fin N) (Fin N) ℂ) : X ∈ toFrobSubmodule S ↔ X ∈ S := Iff.rfl

private theorem hasOrthogonalProjection_toFrobSubmodule_ker {N : ℕ}
    (f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    (toFrobSubmodule (LinearMap.ker f)).HasOrthogonalProjection := by
  have hclosed : IsClosed
      (toFrobSubmodule (LinearMap.ker f) : Set (Matrix (Fin N) (Fin N) ℂ)) :=
    isClosed_singleton.preimage f.continuous_of_finiteDimensional
  exact @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ (Matrix (Fin N) (Fin N) ℂ) _ _ _
    (toFrobSubmodule (LinearMap.ker f)) hclosed.completeSpace_coe

attribute [local instance] hasOrthogonalProjection_toFrobSubmodule_ker

/-- Minimum Frobenius-norm least-squares solution `X_*` to the projected Sylvester equation
`((X (C_P + M^s) - (C_P + M^s) X))^u = -R^u`, constructed by subtracting from
`X₀ = sylvesterUnstructuredSolve A M R` its Frobenius orthogonal projection onto
`ker (projectedSylvesterLM A M)`. -/
def sylvesterMinNormSolve {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    Matrix (Fin (d * n)) (Fin (d * n)) ℂ :=
  let X₀ := sylvesterUnstructuredSolve A M R
  X₀ - (toFrobSubmodule (LinearMap.ker (projectedSylvesterLM A M))).starProjection X₀

/-- `sylvesterMinNormSolve A M R` solves `projectedSylvesterLM A M X = -unstructuredPart R`
exactly (attaining global least-squares residual `0`). -/
theorem projectedSylvesterLM_sylvesterMinNormSolve {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    projectedSylvesterLM A M (sylvesterMinNormSolve A M R) = -unstructuredPart R := by
  let K := toFrobSubmodule (LinearMap.ker (projectedSylvesterLM A M))
  let X₀ := sylvesterUnstructuredSolve A M R
  have hmem : K.starProjection X₀ ∈ LinearMap.ker (projectedSylvesterLM A M) :=
    (mem_toFrobSubmodule_iff _ _).mp (Submodule.starProjection_apply_mem K X₀)
  rw [sylvesterMinNormSolve, map_sub, projectedSylvesterLM_sylvesterUnstructuredSolve,
    LinearMap.mem_ker.mp hmem, sub_zero]

/-- Explicit commutator form of `projectedSylvesterLM_sylvesterMinNormSolve`:
`((X_* (C_P + M^s) - (C_P + M^s) X_*))^u = -R^u` for `X_* = sylvesterMinNormSolve A M R`. -/
theorem unstructuredPart_sylvester_sylvesterMinNormSolve {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    unstructuredPart
      (sylvesterMinNormSolve A M R * (companionLinearization A + structuredPart M) -
        (companionLinearization A + structuredPart M) * sylvesterMinNormSolve A M R) =
      -unstructuredPart R := by
  rw [← projectedSylvesterLM_apply]
  exact projectedSylvesterLM_sylvesterMinNormSolve A M R

/-- `sylvesterMinNormSolve A M R` is Frobenius-orthogonal to `ker (projectedSylvesterLM A M)`. -/
theorem inner_sylvesterMinNormSolve_eq_zero {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R W : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (hW : W ∈ LinearMap.ker (projectedSylvesterLM A M)) :
    ⟪sylvesterMinNormSolve A M R, W⟫_ℂ = 0 :=
  Submodule.starProjection_inner_eq_zero (sylvesterUnstructuredSolve A M R) W hW

/-- Because `projectedSylvesterLM A M` is surjective onto unstructured matrices, a matrix `Y`
minimizes the Frobenius least-squares residual `‖projectedSylvesterLM A M Y + R^u‖` if and only if
`projectedSylvesterLM A M Y = -R^u`. -/
theorem isLeastSquares_projectedSylvester_iff {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R Y : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    (∀ Z : Matrix (Fin (d * n)) (Fin (d * n)) ℂ,
        ‖projectedSylvesterLM A M Y + unstructuredPart R‖ ≤
          ‖projectedSylvesterLM A M Z + unstructuredPart R‖) ↔
      projectedSylvesterLM A M Y = -unstructuredPart R := by
  constructor
  · intro hmin
    have h0 := hmin (sylvesterMinNormSolve A M R)
    rw [projectedSylvesterLM_sylvesterMinNormSolve, neg_add_cancel, norm_zero] at h0
    have heq0 : projectedSylvesterLM A M Y + unstructuredPart R = 0 :=
      norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    exact eq_neg_of_add_eq_zero_left heq0
  · intro hY Z
    rw [hY, neg_add_cancel, norm_zero]
    exact norm_nonneg _

/-- `sylvesterMinNormSolve A M R` is a global Frobenius least-squares minimizer of
`Z ↦ ‖projectedSylvesterLM A M Z + R^u‖`. -/
theorem isLeastSquares_sylvesterMinNormSolve {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R Z : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    ‖projectedSylvesterLM A M (sylvesterMinNormSolve A M R) + unstructuredPart R‖ ≤
      ‖projectedSylvesterLM A M Z + unstructuredPart R‖ :=
  (isLeastSquares_projectedSylvester_iff A M R _).mpr
    (projectedSylvesterLM_sylvesterMinNormSolve A M R) Z

/-- Pythagoras identity for the projected Sylvester solution space: for every exact solution `Y` of
`projectedSylvesterLM A M Y = -R^u`, `‖Y‖^2 = ‖X_*‖^2 + ‖Y - X_*‖^2`. -/
theorem norm_sylvesterMinNormSolve_sq_add_norm_sub_sq {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R Y : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (hY : projectedSylvesterLM A M Y = -unstructuredPart R) :
    ‖sylvesterMinNormSolve A M R‖ ^ 2 + ‖Y - sylvesterMinNormSolve A M R‖ ^ 2 = ‖Y‖ ^ 2 := by
  let Xstar := sylvesterMinNormSolve A M R
  have hker : Y - Xstar ∈ LinearMap.ker (projectedSylvesterLM A M) := by
    rw [LinearMap.mem_ker, map_sub, hY, projectedSylvesterLM_sylvesterMinNormSolve, sub_self]
  have horth : ⟪Xstar, Y - Xstar⟫_ℂ = 0 :=
    inner_sylvesterMinNormSolve_eq_zero A M R (Y - Xstar) hker
  have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero Xstar (Y - Xstar) horth
  rw [add_sub_cancel] at hadd
  linarith

/-- `sylvesterMinNormSolve A M R` has minimal Frobenius norm among all exact solutions `Y` of
`projectedSylvesterLM A M Y = -R^u`. -/
theorem norm_sylvesterMinNormSolve_le_of_eq {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R Y : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (hY : projectedSylvesterLM A M Y = -unstructuredPart R) :
    ‖sylvesterMinNormSolve A M R‖ ≤ ‖Y‖ := by
  have hsq := norm_sylvesterMinNormSolve_sq_add_norm_sub_sq A M R Y hY
  nlinarith [norm_nonneg (sylvesterMinNormSolve A M R), norm_nonneg Y,
    sq_nonneg ‖Y - sylvesterMinNormSolve A M R‖]

/-- **Minimum Frobenius-norm optimality.** For every least-squares minimizer `Y` of
`Z ↦ ‖projectedSylvesterLM A M Z + R^u‖`, `‖sylvesterMinNormSolve A M R‖ ≤ ‖Y‖`. -/
theorem norm_sylvesterMinNormSolve_le_of_leastSquares {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R Y : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (hY : ∀ Z : Matrix (Fin (d * n)) (Fin (d * n)) ℂ,
      ‖projectedSylvesterLM A M Y + unstructuredPart R‖ ≤
        ‖projectedSylvesterLM A M Z + unstructuredPart R‖) :
    ‖sylvesterMinNormSolve A M R‖ ≤ ‖Y‖ :=
  norm_sylvesterMinNormSolve_le_of_eq A M R Y
    ((isLeastSquares_projectedSylvester_iff A M R Y).mp hY)

/-- **Strict uniqueness of the minimum-norm least-squares Sylvester solution.** Every least-squares
minimizer `Y ≠ sylvesterMinNormSolve A M R` has strictly larger Frobenius norm
`‖sylvesterMinNormSolve A M R‖ < ‖Y‖`. -/
theorem norm_sylvesterMinNormSolve_lt_of_ne {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R Y : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (hY : ∀ Z : Matrix (Fin (d * n)) (Fin (d * n)) ℂ,
      ‖projectedSylvesterLM A M Y + unstructuredPart R‖ ≤
        ‖projectedSylvesterLM A M Z + unstructuredPart R‖)
    (hne : Y ≠ sylvesterMinNormSolve A M R) :
    ‖sylvesterMinNormSolve A M R‖ < ‖Y‖ := by
  have hsq := norm_sylvesterMinNormSolve_sq_add_norm_sub_sq A M R Y
    ((isLeastSquares_projectedSylvester_iff A M R Y).mp hY)
  have hpos : 0 < ‖Y - sylvesterMinNormSolve A M R‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith [norm_nonneg (sylvesterMinNormSolve A M R), norm_nonneg Y, sq_pos_of_pos hpos]

/-- Among least-squares minimizers `Y` of `Z ↦ ‖projectedSylvesterLM A M Z + R^u‖`, equality
`‖Y‖ = ‖sylvesterMinNormSolve A M R‖` holds if and only if `Y = sylvesterMinNormSolve A M R`. -/
theorem norm_eq_norm_sylvesterMinNormSolve_iff {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R Y : Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
    (hY : ∀ Z : Matrix (Fin (d * n)) (Fin (d * n)) ℂ,
      ‖projectedSylvesterLM A M Y + unstructuredPart R‖ ≤
        ‖projectedSylvesterLM A M Z + unstructuredPart R‖) :
    ‖Y‖ = ‖sylvesterMinNormSolve A M R‖ ↔ Y = sylvesterMinNormSolve A M R := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ congrArg norm h⟩
  by_contra hne
  exact (norm_sylvesterMinNormSolve_lt_of_ne A M R Y hY hne).ne hnorm.symm

/-- `sylvesterMinNormSolve A M R` has Frobenius norm bounded by that of the downward-recursive
right-inverse `sylvesterUnstructuredSolve A M R`. -/
theorem norm_sylvesterMinNormSolve_le_sylvesterUnstructuredSolve {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :
    ‖sylvesterMinNormSolve A M R‖ ≤ ‖sylvesterUnstructuredSolve A M R‖ :=
  norm_sylvesterMinNormSolve_le_of_eq A M R (sylvesterUnstructuredSolve A M R)
    (projectedSylvesterLM_sylvesterUnstructuredSolve A M R)

/-- Uniform Frobenius norm bound on `sylvesterMinNormSolve A M R` over `‖M‖ ≤ 1`: there exists
`C ≥ 1` such that `‖sylvesterMinNormSolve A M R‖ ≤ C * ‖R^u‖` whenever `‖M‖ ≤ 1`. -/
theorem exists_sylvesterMinNormSolve_bound {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M R : Matrix (Fin (d * n)) (Fin (d * n)) ℂ),
      ‖M‖ ≤ 1 → ‖sylvesterMinNormSolve A M R‖ ≤ C * ‖unstructuredPart R‖ := by
  obtain ⟨C, hC1, hC⟩ := exists_sylvesterUnstructuredSolve_bound A
  exact ⟨C, hC1, fun M R hM ↦
    (norm_sylvesterMinNormSolve_le_sylvesterUnstructuredSolve A M R).trans (hC M R hM)⟩

end SylvesterAndMinNorm

/-! ### Versality and Non-Miniversality of Structured Companion Perturbations -/

section StructuredVersality

/-- Submodule of structured `(d * n) × (d * n)` matrices (supported on block row `0`). -/
def structuredSubmodule (d n : ℕ) :
    Submodule ℂ (Matrix (Fin (d * n)) (Fin (d * n)) ℂ) :=
  LinearMap.range (structuredPartLM d n)

/-- Definitional unfolding of `structuredSubmodule`. -/
theorem structuredSubmodule_def (d n : ℕ) :
    structuredSubmodule d n = LinearMap.range (structuredPartLM d n) := by
  rw [structuredSubmodule]

/-- The similarity orbit tangent space of `C_P` and `structuredSubmodule d n` span the entire
ambient matrix space `ℂ^{dn × dn}`. -/
theorem orbitTangentSpace_sup_structuredSubmodule_eq_top {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    orbitTangentSpace (companionLinearization A) ⊔ structuredSubmodule d n = ⊤ := by
  rw [Submodule.eq_top_iff']; intro M
  let X := sylvesterUnstructuredSolve A 0 M
  have hsol := unstructuredPart_sylvester_sylvesterUnstructuredSolve A 0 M
  rw [structuredPart_zero, add_zero] at hsol
  have hu : unstructuredPart
      (M + (X * companionLinearization A - companionLinearization A * X)) = 0 := by
    rw [unstructuredPart_add, hsol, add_neg_cancel]
  have hs_mem : M + (X * companionLinearization A - companionLinearization A * X) ∈
      structuredSubmodule d n := by
    refine ⟨M + (X * companionLinearization A - companionLinearization A * X), ?_⟩
    rw [structuredPartLM_apply, ← add_zero (structuredPart _), ← hu,
      structuredPart_add_unstructuredPart]
  have ht_mem : (-X) * companionLinearization A - companionLinearization A * (-X) ∈
      orbitTangentSpace (companionLinearization A) :=
    mem_orbitTangentSpace_iff.mpr ⟨-X, rfl⟩
  have hdecomp : M = ((-X) * companionLinearization A - companionLinearization A * (-X)) +
      (M + (X * companionLinearization A - companionLinearization A * X)) := by
    simp only [neg_mul, mul_neg]; abel
  rw [hdecomp]; exact Submodule.add_mem_sup ht_mem hs_mem

/-- Canonical `ℂ`-linear equivalence between parameter vectors `Fin (d * n ^ 2) → ℂ` and
polynomial coefficient tuples `Fin d → Matrix (Fin n) (Fin n) ℂ`. -/
def polyParamEquiv (d n : ℕ) :
    (Fin (d * n ^ 2) → ℂ) ≃ₗ[ℂ] (Fin d → Matrix (Fin n) (Fin n) ℂ) where
  toFun δ j := Matrix.of fun u v ↦
    δ (finProdFinEquiv (j, (finProdFinEquiv (u, v)).cast (sq n).symm))
  invFun F idx :=
    let p := finProdFinEquiv.symm idx
    let q := finProdFinEquiv.symm ((p.2).cast (sq n))
    F p.1 q.1 q.2
  left_inv δ := by
    ext idx; simp only [Matrix.of_apply]
    have hq :
        (finProdFinEquiv (finProdFinEquiv.symm ((finProdFinEquiv.symm idx).2.cast (sq n)))).cast
          (sq n).symm = (finProdFinEquiv.symm idx).2 := by
      rw [Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
    rw [hq, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv F := by
    ext j u v
    simp only [Matrix.of_apply, Equiv.symm_apply_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
  map_add' _ _ := by ext j u v; simp only [Pi.add_apply, Matrix.of_apply, Matrix.add_apply]
  map_smul' _ _ := by
    ext j u v; simp only [Pi.smul_apply, Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply]

private def companionPerturbLM (d n : ℕ) :
    (Fin d → Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ] Matrix (Fin (d * n)) (Fin (d * n)) ℂ where
  toFun F := Matrix.of fun r c ↦
    let p := finProdFinEquiv.symm r
    let q := finProdFinEquiv.symm c
    if p.1.val = 0 then -(F q.1 p.2 q.2) else 0
  map_add' _ _ := by
    ext r c; simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext r c
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

private theorem companionLinearization_add_eq {d n : ℕ}
    (A F : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    companionLinearization (A + F) = companionLinearization A + companionPerturbLM d n F := by
  ext r c
  simp only [companionLinearization, companionPerturbLM, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> ring

private theorem range_companionPerturbLM (d n : ℕ) :
    LinearMap.range (companionPerturbLM d n) = structuredSubmodule d n := by
  apply le_antisymm
  · rintro _ ⟨F, rfl⟩
    refine ⟨companionPerturbLM d n F, ?_⟩
    ext r c; simp only [structuredPartLM_apply, structuredPart_apply, companionPerturbLM,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]; split_ifs <;> rfl
  · rintro _ ⟨M, rfl⟩
    refine ⟨fun j ↦ -blockEntry M ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j, ?_⟩
    ext r c
    rcases finProdFinEquiv.surjective r with ⟨⟨i, u⟩, rfl⟩
    rcases finProdFinEquiv.surjective c with ⟨⟨j, v⟩, rfl⟩
    simp only [companionPerturbLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      structuredPartLM_apply, structuredPart_apply, Equiv.symm_apply_apply, Matrix.neg_apply,
      blockEntry_apply]
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, Nat.zero_lt_of_lt j.isLt⟩ := Fin.ext hi
      subst hi0; simp only [↓reduceIte, neg_neg]
    · simp only [hi, ↓reduceIte]

/-- The `d * n ^ 2`-parameter structured perturbation deformation
`δ ↦ C_{P + polyParamEquiv d n δ}` of `C_P`. -/
def companionStructuredDeformation {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    Deformation (companionLinearization A) (d * n ^ 2) :=
  Deformation.linear (companionLinearization A)
    ((companionPerturbLM d n).comp (polyParamEquiv d n).toLinearMap)

@[simp] theorem companionStructuredDeformation_apply {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) (δ : Fin (d * n ^ 2) → ℂ) :
    companionStructuredDeformation A δ =
      companionLinearization (A + polyParamEquiv d n δ) := by
  simp [companionStructuredDeformation, companionLinearization_add_eq]

/-- **Versality of structured companion perturbations.** The structured perturbation
`F ↦ C_{P + F}` (`d * n ^ 2` parameters) is a versal deformation of `C_P`. -/
theorem isVersal_companionStructuredDeformation {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    (companionStructuredDeformation A).IsVersal := by
  rw [companionStructuredDeformation, isVersal_linear_iff, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, range_companionPerturbLM]
  exact orbitTangentSpace_sup_structuredSubmodule_eq_top A

/-- **Structured companion perturbations are versal without being miniversal for `n ≥ 2`.** For
every degree `d ≥ 1` and matrix size `n ≥ 2`, there exists a monic matrix polynomial `A` whose
structured companion deformation `companionStructuredDeformation A` is versal yet not miniversal
(its parameter count `d * n ^ 2` strictly exceeds `dim_ℂ Z(C_P)`). -/
theorem exists_not_isMiniversal_companionStructuredDeformation {d n : ℕ} (hd : 1 ≤ d)
    (hn : 2 ≤ n) :
    ∃ A : Fin d → Matrix (Fin n) (Fin n) ℂ,
      (companionStructuredDeformation A).IsVersal ∧
      ¬ (companionStructuredDeformation A).IsMiniversal := by
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun u : Fin n ↦ (u.val : ℂ)
  let A : Fin d → Matrix (Fin n) (Fin n) ℂ := fun j ↦ if j.val = d - 1 then -D else 0
  refine ⟨A, isVersal_companionStructuredDeformation A, fun hmini ↦ ?_⟩
  let C_P := companionLinearization A
  let idxLast : Fin d := ⟨d - 1, by omega⟩
  let idxZero : Fin d := ⟨0, by omega⟩
  have hdim_comm : Module.finrank ℂ (commutantSubmodule C_P) = d * n ^ 2 := by
    rw [← orbitCodim_eq_finrank_commutantSubmodule]
    exact orbitCodim_eq_miniversal_params hmini
  let π : commutantSubmodule C_P →ₗ[ℂ] (Fin d → Matrix (Fin n) (Fin n) ℂ) :=
    { toFun X := fun j ↦ blockEntry X.1 idxLast j
      map_add' X Y := by ext j u v; simp
      map_smul' c X := by ext j u v; simp }
  have hπ_inj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro X hX
    have hlast : ∀ j : Fin d, blockEntry X.1 idxLast j = 0 := fun j ↦
      congr_fun (LinearMap.mem_ker.mp hX) j
    have hcomm : C_P * X.1 = X.1 * C_P := (mem_commutantSubmodule_iff.mp X.2).symm
    have hrow : ∀ m : ℕ, (hm : m < d) → ∀ j : Fin d,
        blockEntry X.1 ⟨d - 1 - m, by omega⟩ j = 0 := by
      intro m
      induction m with
      | zero => intro _ j; exact hlast j
      | succ m ih =>
        intro hm j
        let i' : Fin d := ⟨d - 1 - m, by omega⟩
        let i₀ : Fin d := ⟨d - 1 - (m + 1), by omega⟩
        have hi'0 : i'.val ≠ 0 := by simp [i']; omega
        have hlhs : blockEntry (C_P * X.1) i' j = blockEntry X.1 i₀ j := by
          rw [blockEntry_mul, Finset.sum_eq_single i₀]
          · have hik : i'.val = i₀.val + 1 := by simp [i', i₀]; omega
            simp [C_P, hik]
          · intro q _ hq
            have hiq : i'.val ≠ q.val + 1 := fun h1 ↦ hq (by ext; simp [i', i₀] at h1 ⊢; omega)
            simp [C_P, hi'0, hiq]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hrhs : blockEntry (X.1 * C_P) i' j = 0 := by
          rw [blockEntry_mul]
          exact Finset.sum_eq_zero fun q _ ↦ by rw [ih (by omega) q, zero_mul]
        rw [← hlhs, hcomm, hrhs]
    apply Subtype.ext
    ext r c
    rcases finProdFinEquiv.surjective r with ⟨⟨i, u⟩, rfl⟩
    rcases finProdFinEquiv.surjective c with ⟨⟨j, v⟩, rfl⟩
    have hm := hrow (d - 1 - i.val) (by omega) j
    have hieq : (⟨d - 1 - (d - 1 - i.val), by omega⟩ : Fin d) = i := by ext; simp; omega
    rw [hieq] at hm
    simpa only [blockEntry_apply, ZeroMemClass.coe_zero, Matrix.zero_apply] using
      congr_fun (congr_fun hm u) v
  have hfin_cod : Module.finrank ℂ (Fin d → Matrix (Fin n) (Fin n) ℂ) = d * n ^ 2 := by
    rw [← (polyParamEquiv d n).finrank_eq, Module.finrank_fin_fun]
  have hπ_surj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrr := LinearMap.finrank_range_add_finrank_ker π
    have hker0 : Module.finrank ℂ (LinearMap.ker π) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hπ_inj, finrank_bot]
    rw [hdim_comm, hker0, add_zero] at hrr
    rw [hrr, hfin_cod]
  have hdiag_comm : ∀ X : commutantSubmodule C_P, D * π X idxLast = π X idxLast * D := by
    intro X
    have hcomm : C_P * X.1 = X.1 * C_P := (mem_commutantSubmodule_iff.mp X.2).symm
    have hstep : ∀ k : ℕ, (hk : k + 1 < d) →
        blockEntry X.1 ⟨k, by omega⟩ ⟨k, by omega⟩ =
          blockEntry X.1 ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ := by
      intro k hk
      let ik : Fin d := ⟨k, by omega⟩
      let ik1 : Fin d := ⟨k + 1, hk⟩
      have hik1_0 : ik1.val ≠ 0 := by simp [ik1]
      have hlhs : blockEntry (C_P * X.1) ik1 ik = blockEntry X.1 ik ik := by
        rw [blockEntry_mul, Finset.sum_eq_single ik]
        · simp [C_P, ik1, ik]
        · intro q _ hq
          have h1 : ik1.val ≠ q.val + 1 := fun h ↦ hq (by ext; simp [ik1, ik] at h ⊢; omega)
          simp [C_P, hik1_0, h1]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hrhs : blockEntry (X.1 * C_P) ik1 ik = blockEntry X.1 ik1 ik1 := by
        rw [blockEntry_mul, Finset.sum_eq_single ik1]
        · simp [C_P, ik1, ik]
        · intro q _ hq
          by_cases hq0 : q.val = 0
          · have hk_ne : ik.val ≠ d - 1 := by simp [ik]; omega
            simp [C_P, A, hq0, hk_ne]
          · have h1 : q.val ≠ ik.val + 1 := fun h ↦ hq (by ext; simp [ik1, ik] at h ⊢; omega)
            simp [C_P, hq0, h1]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [← hlhs, hcomm, hrhs]
    have h0_eq_last : blockEntry X.1 idxZero idxZero = blockEntry X.1 idxLast idxLast := by
      have hchain : ∀ m : ℕ, (hm : m < d) →
          blockEntry X.1 idxZero idxZero = blockEntry X.1 ⟨m, hm⟩ ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih => intro hm; exact (ih (by omega)).trans (hstep m hm)
      exact hchain (d - 1) (by omega)
    have hlhs0 : blockEntry (C_P * X.1) idxZero idxLast = D * blockEntry X.1 idxLast idxLast := by
      rw [blockEntry_mul, Finset.sum_eq_single idxLast]
      · simp [C_P, A, idxZero, idxLast]
      · intro q _ hq
        have hqd : q.val ≠ d - 1 := fun h ↦ hq (by ext; simp [idxLast, h])
        simp [C_P, A, idxZero, hqd]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hrhs0 : blockEntry (X.1 * C_P) idxZero idxLast = blockEntry X.1 idxZero idxZero * D := by
      rw [blockEntry_mul, Finset.sum_eq_single idxZero]
      · simp [C_P, A, idxZero, idxLast]
      · intro q _ hq
        have hq0 : q.val ≠ 0 := fun h ↦ hq (by ext; simp [idxZero, h])
        have h1 : q.val ≠ idxLast.val + 1 := by simp [idxLast]; omega
        simp [C_P, hq0, h1]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    change D * blockEntry X.1 idxLast idxLast = blockEntry X.1 idxLast idxLast * D
    rw [← hlhs0, hcomm, hrhs0, h0_eq_last]
  let u0 : Fin n := ⟨0, by omega⟩
  let u1 : Fin n := ⟨1, by omega⟩
  obtain ⟨X, hX⟩ := hπ_surj (fun _ ↦ Matrix.single u0 u1 (1 : ℂ))
  have hcomm_entry := congr_fun (congr_fun (hdiag_comm X) u0) u1
  rw [hX] at hcomm_entry
  have hl : (D * Matrix.single u0 u1 (1 : ℂ)) u0 u1 = 0 := by simp [D, u0]
  have hr : (Matrix.single u0 u1 (1 : ℂ) * D) u0 u1 = 1 := by simp [D, u0, u1]
  rw [hl, hr] at hcomm_entry
  exact zero_ne_one hcomm_entry

/-- **Universal analytic reduction to structured perturbations.** For every perturbation `E` of
`C_P` in a neighborhood of `0`, there exist complex-analytic maps `S(E)` (`S(0) = 1`) and `F(E)`
(`F(0) = 0`) such that `(S E)⁻¹ * (C_P + E) * S E = C_{P + F E}`. -/
theorem exists_analytic_companionStructuredReduction {d n : ℕ}
    (A : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ∃ (S : Matrix (Fin (d * n)) (Fin (d * n)) ℂ → Matrix (Fin (d * n)) (Fin (d * n)) ℂ)
      (F : Matrix (Fin (d * n)) (Fin (d * n)) ℂ → (Fin d → Matrix (Fin n) (Fin n) ℂ)),
      AnalyticAt ℂ S 0 ∧ AnalyticAt ℂ F 0 ∧ S 0 = 1 ∧ F 0 = 0 ∧
      ∀ᶠ E in 𝓝 (0 : Matrix (Fin (d * n)) (Fin (d * n)) ℂ),
        IsUnit (S E) ∧
        (S E)⁻¹ * (companionLinearization A + E) * S E = companionLinearization (A + F E) := by
  obtain ⟨S, ψ, hS_an, hψ_an, hS0, hψ0, hev⟩ :=
    (isVersal_companionStructuredDeformation A).exists_analytic_similarity_reduction
  let eCLM := (polyParamEquiv d n).toLinearMap.toContinuousLinearMap
  let F : Matrix (Fin (d * n)) (Fin (d * n)) ℂ → (Fin d → Matrix (Fin n) (Fin n) ℂ) :=
    fun E ↦ polyParamEquiv d n (ψ E)
  refine ⟨S, F, hS_an, (eCLM.analyticAt (ψ 0)).comp hψ_an, hS0, by simp [F, hψ0], ?_⟩
  filter_upwards [hev] with E ⟨_, hu, hred⟩
  exact ⟨hu, by rw [hred, companionStructuredDeformation_apply]⟩

end StructuredVersality

end Papers.arxiv_2312_14910
