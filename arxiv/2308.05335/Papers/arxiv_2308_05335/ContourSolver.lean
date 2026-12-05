module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, Alessandro Borghi,
   "Match-based solution of general parametric eigenvalue problems", arXiv:2308.05335,
   https://arxiv.org/abs/2308.05335, DOI: https://doi.org/10.1016/j.jcp.2024.113384. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Keldysh
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2308_05335.EigenvalueMatching

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Non-Parametric Contour-Integration Eigenvalue Solvers

Formalization of Section 2 and the parametric nonlinear eigenvalue
formulation from Davide Pradovera and Alessandro Borghi, *"Match-based
solution of general parametric eigenvalue problems"* (`arXiv:2308.05335`,
`ex_article.tex`).

All definitions and theorems are established in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations (in `Papers.arxiv_2308_05335`)

- **Nonlinear and parametric eigenvalue problems**: `IsNonlinearEigenvalue`,
  `isNonlinearEigenvalue_iff_det_eq_zero`, `IsParametricEigenvalue`,
  `isParametricEigenvalue_iff_det_eq_zero`, `IsHolomorphicMatrixOn`, `IsParametricHolomorphicOn`.
- **Keldysh's theorem**: `IsJordanUpperBidiagonal`, `isJordanUpperBidiagonal_jordanMatrix`,
  `keldysh_theorem`, `keldysh_theorem_closure`, `finite_det_eq_zero_ball`,
  `keldysh_theorem_ball`, `IsKeldyshJordanForm`.
- **Contour integral filter identity**: `contourFilterIntegral`,
  `contourFilterIntegral_eq_principalPart`, `contourFilterIntegral_one_upperTriangular_resolvent`,
  `contourFilterIntegral_upperTriangular_poly`, `contourFilterIntegral_jordanResolvent_poly`,
  `contourFilterIntegral_keldysh_poly`.
- **Beyn's moments, Hankel factorization, SVD similarity, and trapezoidal quadrature**:
  `beynMoment`, `beynHankel`, `beynHankel_block_symm`, `beynMoment_eq_keldysh`,
  `beynObservability`, `beynControllability`, `beynHankel_beynMoment_eq`,
  `beyn_svd_similarity`, `beynTrapezoidalNode`, `beynTrapezoidalApprox`,
  `beynTrapezoidal_inv_sub_exact`, `beynTrapezoidal_sub_pow_eq_zero`.

## Source correspondence

Corresponds to `ex_article.tex`:
- `\label{eq:pevp}`, `\label{rem:localanalytic}`:
  `IsNonlinearEigenvalue`, `isNonlinearEigenvalue_iff_det_eq_zero`, `IsParametricEigenvalue`,
  `isParametricEigenvalue_iff_det_eq_zero`, `IsHolomorphicMatrixOn`, `IsParametricHolomorphicOn`,
  `isParametricHolomorphicOn_slice`.
- `\label{th:keldysh}`: `IsJordanUpperBidiagonal`, `isJordanUpperBidiagonal_jordanMatrix`,
  `keldysh_theorem`, `keldysh_theorem_closure`, `finite_det_eq_zero_ball`,
  `keldysh_theorem_ball`, `IsKeldyshJordanForm`.
- `ex_article.tex:91-96`: `contourFilterIntegral`, `contourFilterIntegral_smul_const`,
  `contourFilterIntegral_eq_principalPart`, `contourFilterIntegral_mul_left_right`,
  `inv_sub_upperTriangular_eq_sum`, `continuousOn_inv_sub_upperTriangular_sphere`,
  `circleIntegral_prod_inv_sub_eq_zero`, `contourFilterIntegral_one_upperTriangular_resolvent`,
  `polynomial_eval_smul_sub_aeval_eq`, `contourFilterIntegral_upperTriangular_poly`,
  `contourFilterIntegral_jordanResolvent_poly`, `contourFilterIntegral_keldysh_poly_of_decomp`,
  `contourFilterIntegral_keldysh_poly`.
- `\label{eq:beyn}`: `beynMoment`, `beynHankel`, `beynHankel_block_apply`, `beynHankel_block_symm`,
  `beynHankel_shift`, `beynHankel_transpose_of_symmetric`, `beynMoment_eq_keldysh_of_decomp`,
  `beynMoment_eq_keldysh`, `beynObservability`, `beynControllability`, `beynHankel_mul_pow_eq`,
  `beynHankel_beynMoment_eq`, `beyn_svd_similarity`.
- `\label{eq:beyn_quad}`: `beynTrapezoidalNode`, `beynTrapezoidalApprox`,
  `beynTrapezoidal_inv_sub_exact`, `beynTrapezoidal_sub_pow_eq_zero_of_not_dvd`,
  `beynTrapezoidal_sub_pow_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_05335

open scoped Matrix Matrix.Norms.Elementwise

/-! ### Nonlinear and parametric eigenvalue problems -/

/-- A complex scalar `lam : ℂ` is a nonlinear eigenvalue of `F : ℂ → Matrix (Fin n) (Fin n) ℂ`
if there exists a nonzero eigenvector `x : Fin n → ℂ` satisfying `F lam *ᵥ x = 0`. -/
def IsNonlinearEigenvalue {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) : Prop :=
  ∃ x : Fin n → ℂ, x ≠ 0 ∧ F lam *ᵥ x = 0

lemma isNonlinearEigenvalue_def {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    IsNonlinearEigenvalue F lam ↔ ∃ x : Fin n → ℂ, x ≠ 0 ∧ F lam *ᵥ x = 0 := Iff.rfl

@[simp, grind =]
lemma isNonlinearEigenvalue_iff {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    IsNonlinearEigenvalue F lam ↔ ∃ x : Fin n → ℂ, x ≠ 0 ∧ F lam *ᵥ x = 0 := Iff.rfl

/-- Characterization of nonlinear eigenvalues via vanishing of the determinant `(F lam).det = 0`. -/
theorem isNonlinearEigenvalue_iff_det_eq_zero {n : ℕ}
    (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    IsNonlinearEigenvalue F lam ↔ (F lam).det = 0 := by
  rw [isNonlinearEigenvalue_iff, Matrix.exists_mulVec_eq_zero_iff]

/-- A complex scalar `lam : ℂ` is a parametric nonlinear eigenvalue of
`L : ℂ → P → Matrix (Fin n) (Fin n) ℂ` at parameter `p : P` if `lam` is a nonlinear eigenvalue
of `fun z ↦ L z p`, i.e., `∃ x ≠ 0, L lam p *ᵥ x = 0`. -/
def IsParametricEigenvalue {P : Type*} {n : ℕ}
    (L : ℂ → P → Matrix (Fin n) (Fin n) ℂ) (p : P) (lam : ℂ) : Prop :=
  IsNonlinearEigenvalue (fun z ↦ L z p) lam

lemma isParametricEigenvalue_def {P : Type*} {n : ℕ}
    (L : ℂ → P → Matrix (Fin n) (Fin n) ℂ) (p : P) (lam : ℂ) :
    IsParametricEigenvalue L p lam ↔ IsNonlinearEigenvalue (fun z ↦ L z p) lam := Iff.rfl

@[simp, grind =]
lemma isParametricEigenvalue_iff {P : Type*} {n : ℕ}
    (L : ℂ → P → Matrix (Fin n) (Fin n) ℂ) (p : P) (lam : ℂ) :
    IsParametricEigenvalue L p lam ↔ ∃ x : Fin n → ℂ, x ≠ 0 ∧ L lam p *ᵥ x = 0 := Iff.rfl

/-- Characterization of parametric nonlinear eigenvalues at parameter `p` via
`(L lam p).det = 0`. -/
theorem isParametricEigenvalue_iff_det_eq_zero {P : Type*} {n : ℕ}
    (L : ℂ → P → Matrix (Fin n) (Fin n) ℂ) (p : P) (lam : ℂ) :
    IsParametricEigenvalue L p lam ↔ (L lam p).det = 0 :=
  isNonlinearEigenvalue_iff_det_eq_zero (fun z ↦ L z p) lam

/-- Local entrywise holomorphy of a matrix-valued function `F : ℂ → Matrix (Fin n) (Fin n) ℂ` on a
complex domain `D ⊆ ℂ`. -/
def IsHolomorphicMatrixOn {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Set ℂ) : Prop :=
  ∀ i j, DifferentiableOn ℂ (fun z ↦ F z i j) D

lemma isHolomorphicMatrixOn_def {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Set ℂ) :
    IsHolomorphicMatrixOn F D ↔ ∀ i j, DifferentiableOn ℂ (fun z ↦ F z i j) D := Iff.rfl

@[simp, grind =]
lemma isHolomorphicMatrixOn_iff {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Set ℂ) :
    IsHolomorphicMatrixOn F D ↔ ∀ i j, DifferentiableOn ℂ (fun z ↦ F z i j) D := Iff.rfl

/-- Local holomorphy in the spectral variable over `D × Pset` for a parametric matrix-valued
function `L : ℂ → P → Matrix (Fin n) (Fin n) ℂ`. -/
def IsParametricHolomorphicOn {P : Type*} {n : ℕ}
    (L : ℂ → P → Matrix (Fin n) (Fin n) ℂ) (D : Set ℂ) (Pset : Set P) : Prop :=
  ∀ p ∈ Pset, IsHolomorphicMatrixOn (fun z ↦ L z p) D

lemma isParametricHolomorphicOn_def {P : Type*} {n : ℕ}
    (L : ℂ → P → Matrix (Fin n) (Fin n) ℂ) (D : Set ℂ) (Pset : Set P) :
    IsParametricHolomorphicOn L D Pset ↔ ∀ p ∈ Pset, IsHolomorphicMatrixOn (fun z ↦ L z p) D :=
  Iff.rfl

@[simp, grind =]
lemma isParametricHolomorphicOn_iff {P : Type*} {n : ℕ}
    (L : ℂ → P → Matrix (Fin n) (Fin n) ℂ) (D : Set ℂ) (Pset : Set P) :
    IsParametricHolomorphicOn L D Pset ↔
      ∀ p ∈ Pset, ∀ i j, DifferentiableOn ℂ (fun z ↦ L z p i j) D := Iff.rfl

/-- Fixing `p ∈ Pset` in a locally holomorphic parametric problem yields a locally holomorphic
non-parametric matrix function on `D`. -/
theorem isParametricHolomorphicOn_slice {P : Type*} {n : ℕ}
    {L : ℂ → P → Matrix (Fin n) (Fin n) ℂ} {D : Set ℂ} {Pset : Set P}
    (hL : IsParametricHolomorphicOn L D Pset) {p : P} (hp : p ∈ Pset) :
    IsHolomorphicMatrixOn (fun z ↦ L z p) D :=
  hL p hp

/-! ### Keldysh's theorem -/

/-- An `N × N` complex matrix `J` is in upper-bidiagonal Jordan form with diagonal `lam` if
`J i i = lam i`, every first-superdiagonal entry `J i j` (`i.1 + 1 = j.1`) is `0` or `1`,
any `1`-entry on the first superdiagonal couples equal eigenvalues `lam i = lam j`, and all
remaining entries vanish. -/
def IsJordanUpperBidiagonal {N : ℕ} (lam : Fin N → ℂ) (J : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ i : Fin N, J i i = lam i) ∧
    (∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 0 ∨ J i j = 1) ∧
    (∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 1 → lam i = lam j) ∧
    (∀ i j : Fin N, i ≠ j → i.1 + 1 ≠ j.1 → J i j = 0)

lemma isJordanUpperBidiagonal_def {N : ℕ} (lam : Fin N → ℂ) (J : Matrix (Fin N) (Fin N) ℂ) :
    IsJordanUpperBidiagonal lam J ↔
      (∀ i : Fin N, J i i = lam i) ∧
        (∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 0 ∨ J i j = 1) ∧
        (∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 1 → lam i = lam j) ∧
        (∀ i j : Fin N, i ≠ j → i.1 + 1 ≠ j.1 → J i j = 0) := Iff.rfl

@[simp, grind =]
lemma isJordanUpperBidiagonal_iff {N : ℕ} (lam : Fin N → ℂ) (J : Matrix (Fin N) (Fin N) ℂ) :
    IsJordanUpperBidiagonal lam J ↔
      (∀ i : Fin N, J i i = lam i) ∧
        (∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 0 ∨ J i j = 1) ∧
        (∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 1 → lam i = lam j) ∧
        (∀ i j : Fin N, i ≠ j → i.1 + 1 ≠ j.1 → J i j = 0) := Iff.rfl

lemma isJordanUpperBidiagonal_diag {N : ℕ} {lam : Fin N → ℂ} {J : Matrix (Fin N) (Fin N) ℂ}
    (h : IsJordanUpperBidiagonal lam J) (i : Fin N) : J i i = lam i :=
  h.1 i

lemma isJordanUpperBidiagonal_superdiag {N : ℕ} {lam : Fin N → ℂ} {J : Matrix (Fin N) (Fin N) ℂ}
    (h : IsJordanUpperBidiagonal lam J) {i j : Fin N} (hij : i.1 + 1 = j.1) :
    J i j = 0 ∨ J i j = 1 :=
  h.2.1 i j hij

lemma isJordanUpperBidiagonal_eq_of_superdiag_eq_one {N : ℕ} {lam : Fin N → ℂ}
    {J : Matrix (Fin N) (Fin N) ℂ} (h : IsJordanUpperBidiagonal lam J) {i j : Fin N}
    (hij : i.1 + 1 = j.1) (h1 : J i j = 1) : lam i = lam j :=
  h.2.2.1 i j hij h1

lemma isJordanUpperBidiagonal_of_ne {N : ℕ} {lam : Fin N → ℂ} {J : Matrix (Fin N) (Fin N) ℂ}
    (h : IsJordanUpperBidiagonal lam J) {i j : Fin N} (h1 : i ≠ j) (h2 : i.1 + 1 ≠ j.1) :
    J i j = 0 :=
  h.2.2.2 i j h1 h2

lemma isJordanUpperBidiagonal_upperTriangular {N : ℕ} {lam : Fin N → ℂ}
    {J : Matrix (Fin N) (Fin N) ℂ} (h : IsJordanUpperBidiagonal lam J) {i j : Fin N}
    (hji : j.1 < i.1) : J i j = 0 :=
  isJordanUpperBidiagonal_of_ne h (Fin.ne_of_gt hji) (by omega)

/-- Reindexing a block-diagonal Jordan matrix `Matrix.jordanMatrix μ s finSigmaFinEquiv` via the
lexicographic equivalence `finSigmaFinEquiv` produces an upper-bidiagonal Jordan matrix with
diagonal entries `fun i ↦ μ (finSigmaFinEquiv.symm i).1`. -/
theorem isJordanUpperBidiagonal_jordanMatrix {r : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ) :
    IsJordanUpperBidiagonal (fun i ↦ μ (finSigmaFinEquiv.symm i).1)
      (Matrix.jordanMatrix μ s finSigmaFinEquiv) := by
  refine ⟨fun i ↦ by simp, fun i j hij ↦ ?_, fun i j _ h1 ↦ ?_, fun i j hne hsup ↦ ?_⟩
  · obtain ⟨⟨b₁, p₁⟩, rfl⟩ := finSigmaFinEquiv.surjective i
    obtain ⟨⟨b₂, p₂⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    by_cases hb : b₁ = b₂
    · subst hb; rw [Matrix.jordanMatrix_apply_equiv, Matrix.jordanBlock_apply]
      split_ifs with hp hp'
      · subst hp; omega
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [Matrix.jordanMatrix_apply_equiv_of_ne μ s _ hb]; exact Or.inl rfl
  · simp only [Matrix.jordanMatrix_apply] at h1
    split_ifs at h1 with hb
    · exact congrArg μ hb
    · exact (zero_ne_one h1).elim
  · obtain ⟨⟨b₁, p₁⟩, rfl⟩ := finSigmaFinEquiv.surjective i
    obtain ⟨⟨b₂, p₂⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    by_cases hb : b₁ = b₂
    · subst hb; rw [Matrix.jordanMatrix_apply_equiv]
      refine Matrix.jordanBlock_apply_of_ne _ _ (fun h ↦ hne (by subst h; rfl)) fun h ↦ hsup ?_
      simp only [finSigmaFinEquiv_apply]; omega
    · exact Matrix.jordanMatrix_apply_equiv_of_ne μ s _ hb p₁ p₂

private lemma keldysh_reindexed_witness {n N r : ℕ} {D : Set ℂ}
    {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin N)
    (U W : Matrix (Fin n) (Fin N) ℂ)
    (hμs : ∀ b, μ b ∈ {z ∈ D | (F z).det = 0} ∧ 1 ≤ s b)
    (hmult : ∀ lam ∈ {z ∈ D | (F z).det = 0},
      ∑ b ∈ Finset.univ.filter (fun b ↦ μ b = lam), s b =
        (analyticOrderAt (fun z ↦ (F z).det) lam).toNat ∧
      (Finset.univ.filter (fun b ↦ μ b = lam)).card =
        Module.finrank ℂ (LinearMap.ker (F lam).mulVecLin) ∧
      LinearMap.ker (F lam).mulVecLin = Submodule.span ℂ
        {v | ∃ (b : Fin r) (p : Fin (s b)), μ b = lam ∧ p.1 = 0 ∧
          v = fun a ↦ U a (e ⟨b, p⟩)}) :
    ∃ (lam : Fin N → ℂ) (X Y : Matrix (Fin n) (Fin N) ℂ) (J : Matrix (Fin N) (Fin N) ℂ),
      IsExactEigenvalueSample (fun z ↦ (F z).det) D lam ∧
      IsJordanUpperBidiagonal lam J ∧
      (∀ z : ℂ, z ∉ {w ∈ D | (F w).det = 0} →
        U * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.jordanMatrix μ s e)⁻¹ * Wᴴ =
          X * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Yᴴ) ∧
      (∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 1 →
        Module.finrank ℂ (LinearMap.ker (F (lam i)).mulVecLin) <
          analyticOrderNatAt (fun w ↦ (F w).det) (lam i)) := by
  have hsum_s : ∑ b : Fin r, s b = N := by simpa using Fintype.card_congr e
  let e₀ : (Σ b : Fin r, Fin (s b)) ≃ Fin N := finSigmaFinEquiv.trans (finCongr hsum_s)
  let σ : Fin N ≃ Fin N := e.symm.trans e₀
  let lam : Fin N → ℂ := fun i ↦ μ (e₀.symm i).1
  let J : Matrix (Fin N) (Fin N) ℂ := Matrix.jordanMatrix μ s e₀
  let X : Matrix (Fin n) (Fin N) ℂ := Matrix.of fun a i ↦ U a (σ.symm i)
  let Y : Matrix (Fin n) (Fin N) ℂ := Matrix.of fun a i ↦ W a (σ.symm i)
  have hJ_bidiag : IsJordanUpperBidiagonal lam J := by
    have hbase := isJordanUpperBidiagonal_jordanMatrix μ s
    let g := (finCongr hsum_s).symm
    have hidx (i : Fin N) : (e₀.symm i).1 = (finSigmaFinEquiv.symm (g i)).1 := rfl
    have hgv (k : Fin N) : (g k).1 = k.1 := rfl
    have hent (i j : Fin N) :
        J i j = Matrix.jordanMatrix μ s finSigmaFinEquiv (g i) (g j) := rfl
    refine ⟨fun i ↦ by rw [hent, hbase.1]; simp [lam, hidx],
      fun i j hij ↦ hent i j ▸ hbase.2.1 _ _ (by simpa [hgv] using hij),
      fun i j hij h1 ↦ by
        rw [hent] at h1
        simpa only [lam, hidx] using hbase.2.2.1 _ _ (by simpa [hgv] using hij) h1,
      fun i j hne hsup ↦
        hent i j ▸ hbase.2.2.2 _ _ (fun h ↦ hne (g.injective h)) (by simpa [hgv] using hsup)⟩
  refine ⟨lam, X, Y, J, ?_, hJ_bidiag, ?_, ?_⟩
  · refine ⟨fun i ↦ (hμs (e₀.symm i).1).1, fun z hzD hz0 ↦ ?_⟩
    have hcard : (Finset.univ.filter (fun i : Fin N ↦ lam i = z)).card =
        (Finset.univ.filter (fun x : Σ b : Fin r, Fin (s b) ↦ μ x.1 = z)).card :=
      Finset.card_bij (fun i _ ↦ e₀.symm i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ e₀.symm.injective h)
        (fun x hx ↦ ⟨e₀ x, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [lam, e₀] using (Finset.mem_filter.mp hx).2⟩,
          e₀.symm_apply_apply x⟩)
    rw [hcard, Finset.card_filter, Fintype.sum_sigma]
    have hblk (b : Fin r) :
        (∑ p : Fin (s b), if μ b = z then 1 else 0) = if μ b = z then s b else 0 := by
      split_ifs <;> simp
    simp_rw [hblk, ← Finset.sum_filter]
    exact (hmult z ⟨hzD, hz0⟩).1
  · intro z hz
    have hz_not_μ : z ∉ Set.range μ := fun ⟨b, hb⟩ ↦ hz (hb ▸ (hμs b).1)
    rw [Matrix.inv_sub_jordanMatrix μ s e hz_not_μ, Matrix.inv_sub_jordanMatrix μ s e₀ hz_not_μ]
    ext a c; symm
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, X, Y, Matrix.of_apply]
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← σ.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hres : Matrix.jordanMatrixResolvent μ s e₀ z (σ j) (σ i) =
        Matrix.jordanMatrixResolvent μ s e z j i := by
      obtain ⟨⟨b₁, p₁⟩, rfl⟩ := e.surjective j
      obtain ⟨⟨b₂, p₂⟩, rfl⟩ := e.surjective i
      simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
      by_cases hb : b₁ = b₂
      · subst hb
        rw [Matrix.jordanMatrixResolvent_apply_equiv, Matrix.jordanMatrixResolvent_apply_equiv]
      · simp only [Matrix.jordanMatrixResolvent_apply, e₀.symm_apply_apply, e.symm_apply_apply]
        split_ifs; rfl
    rw [σ.symm_apply_apply, σ.symm_apply_apply, hres]
  · intro i j hij h1
    obtain ⟨⟨b₁, p₁⟩, rfl⟩ := e₀.surjective i
    obtain ⟨⟨b₂, p₂⟩, rfl⟩ := e₀.surjective j
    dsimp only [J] at h1
    by_cases hb : b₁ = b₂
    · subst hb
      rw [Matrix.jordanMatrix_apply_equiv, Matrix.jordanBlock_apply] at h1
      split_ifs at h1 with heq hsucc
      · subst heq; omega
      · have hs_ge2 : 2 ≤ s b₁ := by have := p₂.isLt; omega
        have hb₁_mem : b₁ ∈ Finset.univ.filter (fun b : Fin r ↦ μ b = lam (e₀ ⟨b₁, p₁⟩)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [lam]⟩
        have hord := hmult (lam (e₀ ⟨b₁, p₁⟩)) (by simp [lam, (hμs b₁).1])
        rw [← hord.2.1, analyticOrderNatAt, ← hord.1]
        change (Finset.univ.filter _).card < _
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_lt_sum (fun b _ ↦ (hμs b).2) ⟨b₁, hb₁_mem, by omega⟩
      · exact (zero_ne_one h1).elim
    · rw [Matrix.jordanMatrix_apply_equiv_of_ne μ s e₀ hb] at h1
      exact (zero_ne_one h1).elim

/-- **Keldysh's theorem**: for a matrix-valued function `F` holomorphic on
an open neighborhood `Ω` of a compact closure `closure D` of a preconnected domain `D` with
`det F` not identically zero on `D`, let `Λ = {z ∈ D | (F z).det = 0}` and let `N` be the sum
of algebraic multiplicities of the eigenvalues in `Λ`. Then there exist an exact eigenvalue
sample `lam : Fin N → ℂ` on `D`, matrices `X, Y : Matrix (Fin n) (Fin N) ℂ`, an upper-bidiagonal
Jordan matrix `J : Matrix (Fin N) (Fin N) ℂ` with diagonal `lam` where every `1`-entry on the
superdiagonal signals a strictly smaller geometric multiplicity than algebraic multiplicity, and
a matrix-valued function `H : ℂ → Matrix (Fin n) (Fin n) ℂ` holomorphic on `D` such that on
`D \ Λ`, `(F z)⁻¹ = X * (z • 1 - J)⁻¹ * Yᴴ + H z`. -/
theorem keldysh_theorem {n : ℕ} {Ω D : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΩ : IsOpen Ω) (hD_conn : IsPreconnected D) (hD_comp : IsCompact (closure D))
    (hD_sub : closure D ⊆ Ω) (hF : IsHolomorphicMatrixOn F Ω)
    (hreg : ∃ ξ₀ ∈ D, (F ξ₀).det ≠ 0) :
    let Λ := {z ∈ D | (F z).det = 0}
    let hΛ : Λ.Finite :=
      Matrix.finite_det_eq_zero_of_differentiableOn hΩ hD_conn hD_comp hD_sub hF hreg
    let N := ∑ z ∈ hΛ.toFinset, (analyticOrderAt (fun w ↦ (F w).det) z).toNat
    ∃ (lam : Fin N → ℂ) (X Y : Matrix (Fin n) (Fin N) ℂ)
      (J : Matrix (Fin N) (Fin N) ℂ) (H : ℂ → Matrix (Fin n) (Fin n) ℂ),
      IsExactEigenvalueSample (fun z ↦ (F z).det) D lam ∧
      IsJordanUpperBidiagonal lam J ∧
      IsHolomorphicMatrixOn H D ∧
      (∀ z ∈ D \ Λ, (F z)⁻¹ = X * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Yᴴ + H z) ∧
      (∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 1 →
        Module.finrank ℂ (LinearMap.ker (F (lam i)).mulVecLin) <
          analyticOrderNatAt (fun w ↦ (F w).det) (lam i)) := by
  intro Λ hΛ N
  obtain ⟨r, μ, s, e, U, W, H, hμs, hmult, _, _, hH, hdecomp⟩ :=
    Matrix.keldysh_decomposition hΩ hD_conn hD_comp hD_sub hF hreg
  obtain ⟨lam, X, Y, J, hsamp, hJ, hrew, hdef⟩ :=
    keldysh_reindexed_witness μ s e U W hμs hmult
  refine ⟨lam, X, Y, J, H, hsamp, hJ, hH, fun z hz ↦ ?_, hdef⟩
  rw [hdecomp z hz, hrew z hz.2]

/-- **Keldysh's theorem (closure form)**: under the hypotheses of `keldysh_theorem` for an open
domain `D` whose frontier avoids all eigenvalues (`∀ ξ ∈ frontier D, (F ξ).det ≠ 0`), the
holomorphic remainder `H` extends to an open neighborhood `Ω'` of `closure D` and the Keldysh
resolvent identity holds throughout `closure D \ Λ`. -/
theorem keldysh_theorem_closure {n : ℕ} {Ω D : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΩ : IsOpen Ω) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (hD_comp : IsCompact (closure D)) (hD_sub : closure D ⊆ Ω)
    (hF : IsHolomorphicMatrixOn F Ω) (hreg : ∃ ξ₀ ∈ D, (F ξ₀).det ≠ 0)
    (hfr : ∀ ξ ∈ frontier D, (F ξ).det ≠ 0) :
    let Λ := {z ∈ D | (F z).det = 0}
    let hΛ : Λ.Finite :=
      Matrix.finite_det_eq_zero_of_differentiableOn hΩ hD_conn hD_comp hD_sub hF hreg
    let N := ∑ z ∈ hΛ.toFinset, (analyticOrderAt (fun w ↦ (F w).det) z).toNat
    ∃ (lam : Fin N → ℂ) (X Y : Matrix (Fin n) (Fin N) ℂ)
      (J : Matrix (Fin N) (Fin N) ℂ) (H : ℂ → Matrix (Fin n) (Fin n) ℂ),
      IsExactEigenvalueSample (fun z ↦ (F z).det) D lam ∧
      IsJordanUpperBidiagonal lam J ∧
      (∃ Ω', IsOpen Ω' ∧ closure D ⊆ Ω' ∧ IsHolomorphicMatrixOn H Ω') ∧
      (∀ z ∈ closure D \ Λ,
        (F z)⁻¹ = X * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Yᴴ + H z) ∧
      (∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 1 →
        Module.finrank ℂ (LinearMap.ker (F (lam i)).mulVecLin) <
          analyticOrderNatAt (fun w ↦ (F w).det) (lam i)) := by
  intro Λ hΛ N
  obtain ⟨r, μ, s, e, U, W, H, hμs, hmult, _, _, hH, hdecomp⟩ :=
    Matrix.keldysh_decomposition_closure hΩ hD_open hD_conn hD_comp hD_sub hF hreg hfr
  obtain ⟨lam, X, Y, J, hsamp, hJ, hrew, hdef⟩ :=
    keldysh_reindexed_witness μ s e U W hμs hmult
  refine ⟨lam, X, Y, J, H, hsamp, hJ, hH, fun z hz ↦ ?_, hdef⟩
  rw [hdecomp z hz, hrew z hz.2]

private lemma exists_det_ne_zero_ball_of_sphere {n : ℕ} {Ω : Set ℂ}
    {F : ℂ → Matrix (Fin n) (Fin n) ℂ} {c : ℂ} {r : ℝ}
    (hΩ : IsOpen Ω) (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ Ω)
    (hF : IsHolomorphicMatrixOn F Ω) (hfr : ∀ z ∈ Metric.sphere c r, (F z).det ≠ 0) :
    ∃ ξ₀ ∈ Metric.ball c r, (F ξ₀).det ≠ 0 := by
  let z₀ : ℂ := c + (r : ℂ)
  have hz₀_sp : z₀ ∈ Metric.sphere c r := by simp [z₀, abs_of_pos hr]
  have hF_cont : ContinuousOn F Ω :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (hF i j).continuousOn
  have hdet_at : ContinuousAt (fun z ↦ (F z).det) z₀ :=
    ((Continuous.matrix_det continuous_id).comp_continuousOn hF_cont).continuousAt
      (hΩ.mem_nhds (hsub (Metric.sphere_subset_closedBall hz₀_sp)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hdet_at.eventually_ne (hfr z₀ hz₀_sp))
  let δ : ℝ := min (ε / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hr)
  refine ⟨c + ((r - δ : ℝ) : ℂ), ?_, hball ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)))]
    linarith
  · have hdiff : c + ((r - δ : ℝ) : ℂ) - z₀ = ((-δ : ℝ) : ℂ) := by
      dsimp only [z₀]; push_cast; ring
    rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

/-- Finiteness of the eigenvalue set `{z ∈ Metric.ball c r | (F z).det = 0}` on an open disk
whose bounding circle avoids all eigenvalues. -/
theorem finite_det_eq_zero_ball {n : ℕ} {Ω : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {c : ℂ} {r : ℝ} (hΩ : IsOpen Ω) (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ Ω)
    (hF : IsHolomorphicMatrixOn F Ω) (hfr : ∀ z ∈ Metric.sphere c r, (F z).det ≠ 0) :
    ({z ∈ Metric.ball c r | (F z).det = 0}).Finite :=
  Matrix.finite_det_eq_zero_of_differentiableOn hΩ (convex_ball c r).isPreconnected
    (by rw [closure_ball c hr.ne']; exact isCompact_closedBall c r)
    (by rw [closure_ball c hr.ne']; exact hsub) hF
    (exists_det_ne_zero_ball_of_sphere hΩ hr hsub hF hfr)

/-- **Keldysh's theorem on an open disk**: for `0 < r` and `F` holomorphic on
an open neighborhood `Ω` of `Metric.closedBall c r` with `(F z).det ≠ 0` on `Metric.sphere c r`,
the Keldysh decomposition holds with an entrywise `DiffContOnCl` remainder `H` on
`Metric.ball c r` and exact resolvent identity throughout `Metric.sphere c r`. -/
theorem keldysh_theorem_ball {n : ℕ} {Ω : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {c : ℂ} {r : ℝ} (hΩ : IsOpen Ω) (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ Ω)
    (hF : IsHolomorphicMatrixOn F Ω) (hfr : ∀ z ∈ Metric.sphere c r, (F z).det ≠ 0) :
    let Λ := {z ∈ Metric.ball c r | (F z).det = 0}
    let hΛ : Λ.Finite := finite_det_eq_zero_ball hΩ hr hsub hF hfr
    let N := ∑ z ∈ hΛ.toFinset, (analyticOrderAt (fun w ↦ (F w).det) z).toNat
    ∃ (lam : Fin N → ℂ) (X Y : Matrix (Fin n) (Fin N) ℂ)
      (J : Matrix (Fin N) (Fin N) ℂ) (H : ℂ → Matrix (Fin n) (Fin n) ℂ),
      IsExactEigenvalueSample (fun z ↦ (F z).det) (Metric.ball c r) lam ∧
      IsJordanUpperBidiagonal lam J ∧
      (∀ i j, DiffContOnCl ℂ (fun z ↦ H z i j) (Metric.ball c r)) ∧
      (∀ z ∈ Metric.sphere c r,
        (F z)⁻¹ = X * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Yᴴ + H z) ∧
      (∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 1 →
        Module.finrank ℂ (LinearMap.ker (F (lam i)).mulVecLin) <
          analyticOrderNatAt (fun w ↦ (F w).det) (lam i)) := by
  intro Λ hΛ N
  have hcl : closure (Metric.ball c r) = Metric.closedBall c r := closure_ball c hr.ne'
  obtain ⟨lam, X, Y, J, H, hsamp, hJ, ⟨Ω', _, hΩ'_sub, hH⟩, hdecomp, hdef⟩ :=
    keldysh_theorem_closure hΩ Metric.isOpen_ball (convex_ball c r).isPreconnected
      (by rw [hcl]; exact isCompact_closedBall c r) (by rw [hcl]; exact hsub) hF
      (exists_det_ne_zero_ball_of_sphere hΩ hr hsub hF hfr)
      (by rw [frontier_ball c hr.ne']; exact hfr)
  refine ⟨lam, X, Y, J, H, hsamp, hJ,
    fun i j ↦ ⟨(hH i j).mono (subset_closure.trans hΩ'_sub), (hH i j).continuousOn.mono hΩ'_sub⟩,
    fun z hz ↦ hdecomp z ⟨hcl ▸ Metric.sphere_subset_closedBall hz, fun hzΛ ↦
      (Metric.mem_ball.mp hzΛ.1).ne (Metric.mem_sphere.mp hz)⟩, hdef⟩

/-- A pair `(lam, J)` satisfies `IsKeldyshJordanForm F D lam J` if `lam` is an exact eigenvalue
sample of `det F` on `D`, `J` is upper-bidiagonal Jordan with diagonal `lam`, and every
superdiagonal `1`-entry of `J` witnesses strict defectiveness (`finrank ker < analyticOrderNatAt`).
-/
def IsKeldyshJordanForm {n N : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Set ℂ)
    (lam : Fin N → ℂ) (J : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsExactEigenvalueSample (fun z ↦ (F z).det) D lam ∧
    IsJordanUpperBidiagonal lam J ∧
    ∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 1 →
      Module.finrank ℂ (LinearMap.ker (F (lam i)).mulVecLin) <
        analyticOrderNatAt (fun w ↦ (F w).det) (lam i)

lemma isKeldyshJordanForm_def {n N : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Set ℂ)
    (lam : Fin N → ℂ) (J : Matrix (Fin N) (Fin N) ℂ) :
    IsKeldyshJordanForm F D lam J ↔
      IsExactEigenvalueSample (fun z ↦ (F z).det) D lam ∧
        IsJordanUpperBidiagonal lam J ∧
        ∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 1 →
          Module.finrank ℂ (LinearMap.ker (F (lam i)).mulVecLin) <
            analyticOrderNatAt (fun w ↦ (F w).det) (lam i) := Iff.rfl

@[simp, grind =]
lemma isKeldyshJordanForm_iff {n N : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : Set ℂ)
    (lam : Fin N → ℂ) (J : Matrix (Fin N) (Fin N) ℂ) :
    IsKeldyshJordanForm F D lam J ↔
      IsExactEigenvalueSample (fun z ↦ (F z).det) D lam ∧
        IsJordanUpperBidiagonal lam J ∧
        ∀ i j : Fin N, i.1 + 1 = j.1 → J i j = 1 →
          Module.finrank ℂ (LinearMap.ker (F (lam i)).mulVecLin) <
            analyticOrderNatAt (fun w ↦ (F w).det) (lam i) := Iff.rfl

/-! ### Contour integral filter identity -/

/-- Normalized contour integral `(2 * π * I)⁻¹ • ∮ z in C(c, r), f z • M z` over the circle
centered at `c` of radius `r` (`ex_article.tex:93`). -/
def contourFilterIntegral {n m : ℕ} (f : ℂ → ℂ)
    (M : ℂ → Matrix (Fin n) (Fin m) ℂ) (c : ℂ) (r : ℝ) : Matrix (Fin n) (Fin m) ℂ :=
  ((2 * Real.pi * Complex.I : ℂ)⁻¹) • ∮ z in C(c, r), f z • M z

lemma contourFilterIntegral_def {n m : ℕ} (f : ℂ → ℂ)
    (M : ℂ → Matrix (Fin n) (Fin m) ℂ) (c : ℂ) (r : ℝ) :
    contourFilterIntegral f M c r =
      ((2 * Real.pi * Complex.I : ℂ)⁻¹) • ∮ z in C(c, r), f z • M z := rfl

@[simp, grind =]
lemma contourFilterIntegral_apply {n m : ℕ} (f : ℂ → ℂ)
    (M : ℂ → Matrix (Fin n) (Fin m) ℂ) (c : ℂ) (r : ℝ) :
    contourFilterIntegral f M c r =
      ((2 * Real.pi * Complex.I : ℂ)⁻¹) • ∮ z in C(c, r), f z • M z := rfl

/-- Evaluation of `contourFilterIntegral` on a constant matrix `fun _ ↦ C`. -/
theorem contourFilterIntegral_smul_const {n m : ℕ} (f : ℂ → ℂ)
    (C : Matrix (Fin n) (Fin m) ℂ) (c : ℂ) (r : ℝ) :
    contourFilterIntegral f (fun _ ↦ C) c r =
      (((2 * Real.pi * Complex.I : ℂ)⁻¹) * ∮ z in C(c, r), f z) • C := by
  rw [contourFilterIntegral_apply, circleIntegral.integral_smul_const, smul_smul]

/-- **Contour integral filter identity** (`ex_article.tex:91-96`): when `0 ≤ r`, the filter
function `f` and remainder `H` are holomorphic on `Metric.closedBall c r` (via `DiffContOnCl` on
`Metric.ball c r`), the rational resolvent principal part `G z = X * (z • 1 - J)⁻¹ * Yᴴ` is
continuous on `Metric.sphere c r`, and `(F z)⁻¹ = G z + H z` on `Metric.sphere c r`, the
holomorphic part integrates to zero by Cauchy's integral theorem and
`contourFilterIntegral f (fun z ↦ (F z)⁻¹) c r = contourFilterIntegral f G c r`. -/
theorem contourFilterIntegral_eq_principalPart {n N : ℕ}
    {F H : ℂ → Matrix (Fin n) (Fin n) ℂ} {X Y : Matrix (Fin n) (Fin N) ℂ}
    {J : Matrix (Fin N) (Fin N) ℂ} {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r)
    (hf : DiffContOnCl ℂ f (Metric.ball c r))
    (hH : ∀ i j, DiffContOnCl ℂ (fun z ↦ H z i j) (Metric.ball c r))
    (hG_cont : ContinuousOn
      (fun z ↦ X * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Yᴴ) (Metric.sphere c r))
    (hdecomp : ∀ z ∈ Metric.sphere c r,
      (F z)⁻¹ = X * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Yᴴ + H z) :
    contourFilterIntegral f (fun z ↦ (F z)⁻¹) c r =
      contourFilterIntegral f
        (fun z ↦ X * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Yᴴ) c r := by
  let G : ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun z ↦ X * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Yᴴ
  have hH_cl : DiffContOnCl ℂ H (Metric.ball c r) :=
    ⟨differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr fun j ↦ (hH i j).differentiableOn,
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (hH i j).continuousOn⟩
  have hfH_cl : DiffContOnCl ℂ (fun z ↦ f z • H z) (Metric.ball c r) := hf.smul hH_cl
  have hfG_int : CircleIntegrable (fun z ↦ f z • G z) c r :=
    (hf.continuousOn_ball.mono Metric.sphere_subset_closedBall |>.smul hG_cont).circleIntegrable hr
  have hfH_int : CircleIntegrable (fun z ↦ f z • H z) c r :=
    (hfH_cl.continuousOn_ball.mono Metric.sphere_subset_closedBall).circleIntegrable hr
  have hcongr : Set.EqOn (fun z ↦ f z • (F z)⁻¹) (fun z ↦ f z • G z + f z • H z)
      (Metric.sphere c r) := fun z hz ↦ by dsimp only [G]; rw [hdecomp z hz, smul_add]
  simp only [contourFilterIntegral_apply]
  rw [circleIntegral.integral_congr hr hcongr, circleIntegral.integral_add hfG_int hfH_int,
    hfH_cl.circleIntegral_eq_zero hr, add_zero]

private def matrixLeftRightMulCLM {n₁ n₂ m₁ m₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) ℂ) (B : Matrix (Fin m₁) (Fin m₂) ℂ) :
    Matrix (Fin n₂) (Fin m₁) ℂ →L[ℂ] Matrix (Fin n₁) (Fin m₂) ℂ :=
  ⟨⟨⟨fun M ↦ A * M * B, fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]⟩,
    fun c M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul]⟩,
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const⟩

private def matrixEntryCLM {n m : ℕ} (i : Fin n) (j : Fin m) :
    Matrix (Fin n) (Fin m) ℂ →L[ℂ] ℂ :=
  ⟨⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    (continuous_apply j).comp (continuous_apply i)⟩

private lemma circleIntegral_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {g : ℂ → E} {c : ℂ} {r : ℝ} (hg : CircleIntegrable g c r) :
    (∮ z in C(c, r), L (g z)) = L (∮ z in C(c, r), g z) := by
  simpa only [circleIntegral, map_smul] using L.intervalIntegral_comp_comm hg.out

private lemma circleIntegral_matrix_apply {n m : ℕ} {M : ℂ → Matrix (Fin n) (Fin m) ℂ}
    {c : ℂ} {r : ℝ} (hM : CircleIntegrable M c r) (i : Fin n) (j : Fin m) :
    (∮ z in C(c, r), M z) i j = ∮ z in C(c, r), M z i j :=
  (circleIntegral_comp_clm (matrixEntryCLM i j) hM).symm

private lemma circleIntegral_finset_sum_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ι : Type*} (s : Finset ι) (f : ι → ℂ → E) (c : ℂ) (r : ℝ)
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c r) :
    (∮ z in C(c, r), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, r), f i z ∧
      CircleIntegrable (fun z ↦ ∑ i ∈ s, f i z) c r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [circleIntegral], intervalIntegrable_const⟩
  | insert a s ha ih =>
    have hs := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha_int : CircleIntegrable (f a) c r := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨by rw [circleIntegral.integral_add ha_int hs.2, hs.1], ha_int.add hs.2⟩

/-- Continuous linearity of `contourFilterIntegral` with respect to constant left and right
matrix multiplication. -/
theorem contourFilterIntegral_mul_left_right {n₁ n₂ m₁ m₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) ℂ) (B : Matrix (Fin m₁) (Fin m₂) ℂ)
    {f : ℂ → ℂ} {M : ℂ → Matrix (Fin n₂) (Fin m₁) ℂ} {c : ℂ} {r : ℝ}
    (hfM : CircleIntegrable (fun z ↦ f z • M z) c r) :
    contourFilterIntegral f (fun z ↦ A * M z * B) c r =
      A * contourFilterIntegral f M c r * B := by
  have h : (∮ z in C(c, r), A * (f z • M z) * B) = A * (∮ z in C(c, r), f z • M z) * B :=
    circleIntegral_comp_clm (matrixLeftRightMulCLM A B) hfM
  rw [contourFilterIntegral_apply, contourFilterIntegral_apply]
  simp only [Matrix.mul_smul, Matrix.smul_mul] at h ⊢
  rw [h]

private lemma mem_sphere_ne_mem_ball {c a z : ℂ} {r : ℝ}
    (ha : a ∈ Metric.ball c r) (hz : z ∈ Metric.sphere c r) : z ≠ a := by
  intro h; subst h; exact (Metric.mem_ball.mp ha).ne (Metric.mem_sphere.mp hz)

private lemma continuousOn_inv_sub_sphere {c a : ℂ} {r : ℝ} (ha : a ∈ Metric.ball c r) :
    ContinuousOn (fun z ↦ (z - a)⁻¹) (Metric.sphere c r) :=
  ContinuousOn.inv₀ (f := fun z ↦ z - a) (by fun_prop) fun z hz ↦
    sub_ne_zero.mpr (mem_sphere_ne_mem_ball ha hz)

private lemma continuousOn_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {t : Set ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun z ↦ ∏ i ∈ s, f i z) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]; exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_matrix_mul {n m p : ℕ} {t : Set ℂ}
    {A : ℂ → Matrix (Fin n) (Fin m) ℂ} {B : ℂ → Matrix (Fin m) (Fin p) ℂ}
    (hA : ContinuousOn A t) (hB : ContinuousOn B t) :
    ContinuousOn (fun z ↦ A z * B z) t :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hA).matrix_mul
      (continuousOn_iff_continuous_domRestrict.mp hB))

private lemma continuousOn_matrix_finset_sum {n m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → Matrix (Fin n) (Fin m) ℂ) (t : Set ℂ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_diagonal_inv_sub_sphere {N : ℕ} (lam : Fin N → ℂ)
    {c : ℂ} {r : ℝ} (hlam : ∀ i, lam i ∈ Metric.ball c r) :
    ContinuousOn (fun z ↦ Matrix.diagonal (fun i ↦ (z - lam i)⁻¹)) (Metric.sphere c r) := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst hij; simpa only [Matrix.diagonal_apply_eq] using continuousOn_inv_sub_sphere (hlam i)
  · simpa only [Matrix.diagonal_apply_ne _ hij] using continuousOn_const

private lemma continuousOn_nilpotent_term {N : ℕ} (J : Matrix (Fin N) (Fin N) ℂ)
    {c : ℂ} {r : ℝ} (hJ_diag : ∀ i, J i i ∈ Metric.ball c r) (k : ℕ) :
    ContinuousOn (fun z ↦
      (Matrix.diagonal (fun l ↦ (z - J l l)⁻¹) * (J - Matrix.diagonal (fun l ↦ J l l))) ^ k *
        Matrix.diagonal (fun l ↦ (z - J l l)⁻¹)) (Metric.sphere c r) :=
  let hD := continuousOn_diagonal_inv_sub_sphere (fun l ↦ J l l) hJ_diag
  continuousOn_matrix_mul ((continuousOn_matrix_mul hD continuousOn_const).pow k) hD

private lemma strictlyUpperTriangular_pow_apply_eq_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : ∀ i j : Fin N, j.1 ≤ i.1 → A i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin N, j.1 < i.1 + k → (A ^ k) i j = 0 := by
  intro k
  induction k with
  | zero => intro i j hij; rw [pow_zero]; exact Matrix.one_apply_ne (Fin.ne_of_gt hij)
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m.1 < i.1 + k
    · rw [ih i m hm, zero_mul]
    · rw [hA m j (by omega), mul_zero]

private lemma strictlyUpperTriangular_pow_self_eq_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : ∀ i j : Fin N, j.1 ≤ i.1 → A i j = 0) :
    A ^ N = 0 := by
  ext i j
  exact strictlyUpperTriangular_pow_apply_eq_zero hA N i j (by omega)

private lemma sub_upperTriangular_mul_sum_eq_one {N : ℕ} {J : Matrix (Fin N) (Fin N) ℂ}
    (hJ_tri : ∀ i j : Fin N, j.1 < i.1 → J i j = 0) {z : ℂ} (hz : ∀ i : Fin N, z ≠ J i i) :
    let D₀ : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i ↦ (z - J i i)⁻¹)
    let U : Matrix (Fin N) (Fin N) ℂ := J - Matrix.diagonal (fun i ↦ J i i)
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J) *
      ((∑ k ∈ Finset.range N, (D₀ * U) ^ k) * D₀) = 1 := by
  intro D₀ U
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i ↦ z - J i i)
  have hD_mul : D * D₀ = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D, D₀, mul_inv_cancel₀ (sub_ne_zero.mpr (hz i))]
    · simp [D, D₀, hij]
  have hDU_strict : ∀ i j : Fin N, j.1 ≤ i.1 → (D₀ * U) i j = 0 := by
    intro i j hij; rw [Matrix.diagonal_mul]
    have hU : U i j = 0 := by
      dsimp only [U]; rw [Matrix.sub_apply]
      by_cases hlt : j.1 < i.1
      · rw [hJ_tri i j hlt, Matrix.diagonal_apply_ne _ (Fin.ne_of_gt hlt), sub_zero]
      · have heq : i = j := Fin.ext (by omega); subst heq; simp
    rw [hU, mul_zero]
  have hgeom : (1 - D₀ * U) * ∑ k ∈ Finset.range N, (D₀ * U) ^ k = 1 := by
    rw [sub_mul, one_mul, Finset.mul_sum]; simp_rw [← pow_succ']
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k ↦ (D₀ * U) ^ k) N,
      pow_zero, strictlyUpperTriangular_pow_self_eq_zero hDU_strict, sub_zero]
  have hsplit : z • (1 : Matrix (Fin N) (Fin N) ℂ) - J = D * (1 - D₀ * U) := by
    have hDU_eq : D - U = z • (1 : Matrix (Fin N) (Fin N) ℂ) - J := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [D, U]
      · simp [D, U, hij]
    rw [← hDU_eq, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hD_mul, Matrix.one_mul]
  calc (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J) *
      ((∑ k ∈ Finset.range N, (D₀ * U) ^ k) * D₀)
      = D * ((1 - D₀ * U) * ∑ k ∈ Finset.range N, (D₀ * U) ^ k) * D₀ := by
          rw [hsplit]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hgeom, Matrix.mul_one, hD_mul]

/-- Nilpotent Neumann-series expansion of `(z • 1 - J)⁻¹` for any upper-triangular matrix `J`
whenever `z` avoids the diagonal entries of `J`. -/
theorem inv_sub_upperTriangular_eq_sum {N : ℕ} {J : Matrix (Fin N) (Fin N) ℂ}
    (hJ_tri : ∀ i j : Fin N, j.1 < i.1 → J i j = 0) {z : ℂ} (hz : ∀ i : Fin N, z ≠ J i i) :
    let D₀ : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i ↦ (z - J i i)⁻¹)
    let U : Matrix (Fin N) (Fin N) ℂ := J - Matrix.diagonal (fun i ↦ J i i)
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ =
      (∑ k ∈ Finset.range N, (D₀ * U) ^ k) * D₀ :=
  Matrix.inv_eq_right_inv (sub_upperTriangular_mul_sum_eq_one hJ_tri hz)

/-- Continuity of the upper-triangular resolvent `z ↦ (z • 1 - J)⁻¹` on `Metric.sphere c r`
when every diagonal entry `J i i` lies inside `Metric.ball c r`. -/
theorem continuousOn_inv_sub_upperTriangular_sphere {N : ℕ} {J : Matrix (Fin N) (Fin N) ℂ}
    (hJ_tri : ∀ i j : Fin N, j.1 < i.1 → J i j = 0)
    {c : ℂ} {r : ℝ} (hJ_diag : ∀ i : Fin N, J i i ∈ Metric.ball c r) :
    ContinuousOn (fun z ↦ (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹) (Metric.sphere c r) := by
  have hD := continuousOn_diagonal_inv_sub_sphere (fun i ↦ J i i) hJ_diag
  have hsum := continuousOn_matrix_mul
    (continuousOn_matrix_finset_sum (Finset.range N)
      (fun k z ↦ (Matrix.diagonal (fun i ↦ (z - J i i)⁻¹) *
        (J - Matrix.diagonal (fun i ↦ J i i))) ^ k) (Metric.sphere c r) fun k _ ↦
      (continuousOn_matrix_mul hD continuousOn_const).pow k) hD
  exact hsum.congr fun z hz ↦
    inv_sub_upperTriangular_eq_sum hJ_tri fun i ↦ mem_sphere_ne_mem_ball (hJ_diag i) hz

/-- Vanishing of the circle integral of a product of `m + 2` factors `(z - a t)⁻¹` whose poles
all lie in `Metric.ball c r`. -/
theorem circleIntegral_prod_inv_sub_eq_zero {c : ℂ} {r : ℝ} :
    ∀ (m : ℕ) (a : Fin (m + 2) → ℂ), (∀ t, a t ∈ Metric.ball c r) →
      (∮ z in C(c, r), ∏ t : Fin (m + 2), (z - a t)⁻¹) = 0 := by
  have hprod_cont : ∀ (k : ℕ) (b : Fin k → ℂ), (∀ t, b t ∈ Metric.ball c r) →
      ContinuousOn (fun z ↦ ∏ t : Fin k, (z - b t)⁻¹) (Metric.sphere c r) :=
    fun k b hb ↦ continuousOn_finset_prod Finset.univ fun t _ ↦ continuousOn_inv_sub_sphere (hb t)
  intro m; induction m with
  | zero =>
    intro a ha; have hr : 0 < r := Metric.pos_of_mem_ball (ha 0)
    by_cases h01 : a 0 = a 1
    · rw [show (fun z ↦ ∏ t : Fin 2, (z - a t)⁻¹) = fun z ↦ (z - a 0) ^ (-2 : ℤ) from by
        ext z; rw [Fin.prod_univ_two, ← h01, ← sq, inv_pow,
          show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]]
      exact circleIntegral.integral_sub_zpow_of_ne (by decide) c (a 0) r
    · have ha01 : a 0 - a 1 ≠ 0 := sub_ne_zero.mpr h01
      have hcongr : Set.EqOn (fun z ↦ ∏ t : Fin 2, (z - a t)⁻¹)
          (fun z ↦ (a 0 - a 1)⁻¹ • ((z - a 0)⁻¹ - (z - a 1)⁻¹)) (Metric.sphere c r) := fun z hz ↦ by
        have h0 : z - a 0 ≠ 0 := sub_ne_zero.mpr (mem_sphere_ne_mem_ball (ha 0) hz)
        have h1 : z - a 1 ≠ 0 := sub_ne_zero.mpr (mem_sphere_ne_mem_ball (ha 1) hz)
        dsimp only; rw [Fin.prod_univ_two, smul_eq_mul]; field_simp [h0, h1, ha01]; ring
      rw [circleIntegral.integral_congr hr.le hcongr, circleIntegral.integral_smul,
        circleIntegral.integral_sub ((continuousOn_inv_sub_sphere (ha 0)).circleIntegrable hr.le)
          ((continuousOn_inv_sub_sphere (ha 1)).circleIntegrable hr.le),
        circleIntegral.integral_sub_inv_of_mem_ball (ha 0),
        circleIntegral.integral_sub_inv_of_mem_ball (ha 1), sub_self, smul_zero]
  | succ k ih =>
    intro a ha; have hr : 0 < r := Metric.pos_of_mem_ball (ha 0)
    by_cases hall : ∀ t : Fin (k + 3), a t = a 0
    · rw [show (fun z ↦ ∏ t : Fin (k + 3), (z - a t)⁻¹) =
          fun z ↦ (z - a 0) ^ (-((k + 3 : ℕ) : ℤ)) from by
        ext z; have hp : ∏ t : Fin (k + 3), (z - a t)⁻¹ = ∏ _ : Fin (k + 3), (z - a 0)⁻¹ :=
          Finset.prod_congr rfl fun t _ ↦ by rw [hall t]
        rw [hp, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          inv_pow, zpow_neg, zpow_natCast]]
      exact circleIntegral.integral_sub_zpow_of_ne (by omega) c (a 0) r
    · push Not at hall; obtain ⟨t₀, ht₀⟩ := hall
      have ha0t₀ : a 0 - a t₀ ≠ 0 := sub_ne_zero.mpr ht₀.symm
      have hcongr : Set.EqOn (fun z ↦ ∏ t : Fin (k + 3), (z - a t)⁻¹)
          (fun z ↦ (a 0 - a t₀)⁻¹ •
            ((∏ s : Fin (k + 2), (z - a (t₀.succAbove s))⁻¹) -
              (∏ s : Fin (k + 2), (z - a ((0 : Fin (k + 3)).succAbove s))⁻¹)))
          (Metric.sphere c r) := fun z hz ↦ by
        let g : Fin (k + 3) → ℂ := fun t ↦ (z - a t)⁻¹
        have htz : z - a t₀ ≠ 0 := sub_ne_zero.mpr (mem_sphere_ne_mem_ball (ha t₀) hz)
        have h0z : z - a 0 ≠ 0 := sub_ne_zero.mpr (mem_sphere_ne_mem_ball (ha 0) hz)
        let P₁ := ∏ s : Fin (k + 2), g (t₀.succAbove s)
        let P₂ := ∏ s : Fin (k + 2), g ((0 : Fin (k + 3)).succAbove s)
        have h1 : (z - a t₀) * ∏ t, g t = P₁ := by
          rw [Fin.prod_univ_succAbove g t₀, ← mul_assoc]; simp [g, mul_inv_cancel₀ htz, P₁]
        have h2 : (z - a 0) * ∏ t, g t = P₂ := by
          rw [Fin.prod_univ_succAbove g 0, ← mul_assoc]; simp [g, mul_inv_cancel₀ h0z, P₂]
        have hdiff : (a 0 - a t₀) * ∏ t, g t = P₁ - P₂ := by linear_combination h1 - h2
        change ∏ t, g t = (a 0 - a t₀)⁻¹ • (P₁ - P₂)
        rw [smul_eq_mul, ← hdiff, ← mul_assoc, inv_mul_cancel₀ ha0t₀, one_mul]
      have hc1 := hprod_cont (k + 2) _ fun s ↦ ha (t₀.succAbove s)
      have hc2 := hprod_cont (k + 2) _ fun s ↦ ha ((0 : Fin (k + 3)).succAbove s)
      rw [circleIntegral.integral_congr hr.le hcongr, circleIntegral.integral_smul,
        circleIntegral.integral_sub (hc1.circleIntegrable hr.le) (hc2.circleIntegrable hr.le),
        ih _ (fun s ↦ ha _), ih _ (fun s ↦ ha _), sub_self, smul_zero]

private lemma circleIntegral_prod_mul_nilpotent_resolvent_entry {N : ℕ}
    {J : Matrix (Fin N) (Fin N) ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hJ_diag : ∀ i : Fin N, J i i ∈ Metric.ball c r) :
    ∀ (k m : ℕ), 1 ≤ k + m → ∀ (b : Fin m → ℂ), (∀ s, b s ∈ Metric.ball c r) →
      ∀ i j : Fin N,
        (∮ z in C(c, r),
          (∏ s : Fin m, (z - b s)⁻¹) *
            (((Matrix.diagonal (fun l ↦ (z - J l l)⁻¹) *
                (J - Matrix.diagonal (fun l ↦ J l l))) ^ k *
              Matrix.diagonal (fun l ↦ (z - J l l)⁻¹)) i j)) = 0 := by
  let D₀ : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z ↦ Matrix.diagonal (fun l ↦ (z - J l l)⁻¹)
  let U : Matrix (Fin N) (Fin N) ℂ := J - Matrix.diagonal (fun l ↦ J l l)
  intro k; induction k with
  | zero =>
    intro m hm b hb i j
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    by_cases hij : i = j
    · subst hij
      rw [show (fun z ↦ (∏ s : Fin (m' + 1), (z - b s)⁻¹) * (((D₀ z * U) ^ 0 * D₀ z) i i)) =
          fun z ↦ ∏ t : Fin (m' + 2), (z - Fin.snoc (α := fun _ ↦ ℂ) b (J i i) t)⁻¹ from by
        ext z; simp only [pow_zero, Matrix.one_mul, D₀, Matrix.diagonal_apply_eq]
        symm; rw [Fin.prod_univ_castSucc (n := m' + 1)]; simp]
      refine circleIntegral_prod_inv_sub_eq_zero m' _ fun t ↦ ?_
      cases t using Fin.lastCases with
      | last => simpa using hJ_diag i
      | cast s => simpa using hb s
    · simp only [pow_zero, Matrix.one_mul, Matrix.diagonal_apply_ne _ hij, mul_zero,
        circleIntegral, smul_zero, intervalIntegral.integral_zero]
  | succ k ih =>
    intro m _ b hb i j
    have hsnoc : ∀ s : Fin (m + 1), Fin.snoc (α := fun _ ↦ ℂ) b (J i i) s ∈ Metric.ball c r :=
      fun s ↦ by cases s using Fin.lastCases with
        | last => simpa using hJ_diag i
        | cast t => simpa using hb t
    have hrew : (fun z ↦ (∏ s : Fin m, (z - b s)⁻¹) * (((D₀ z * U) ^ (k + 1) * D₀ z) i j)) =
        fun z ↦ ∑ p : Fin N, U i p •
          ((∏ s : Fin (m + 1), (z - Fin.snoc (α := fun _ ↦ ℂ) b (J i i) s)⁻¹) *
            (((D₀ z * U) ^ k * D₀ z) p j)) := by
      ext z; rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, D₀, Finset.mul_sum, smul_eq_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fin.prod_univ_castSucc (n := m)]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring
    have hterm_cont (p : Fin N) : ContinuousOn (fun z ↦ U i p •
        ((∏ s : Fin (m + 1), (z - Fin.snoc (α := fun _ ↦ ℂ) b (J i i) s)⁻¹) *
          (((D₀ z * U) ^ k * D₀ z) p j))) (Metric.sphere c r) :=
      (continuousOn_const (c := U i p)).smul
        ((continuousOn_finset_prod Finset.univ
            fun s _ ↦ continuousOn_inv_sub_sphere (hsnoc s)).mul
          ((continuousOn_pi.mp ((continuousOn_pi.mp
            (continuousOn_nilpotent_term J hJ_diag k)) p)) j))
    rw [hrew, (circleIntegral_finset_sum_aux Finset.univ _ c r fun p _ ↦
      (hterm_cont p).circleIntegrable hr.le).1]
    exact Finset.sum_eq_zero fun p _ ↦ by
      rw [circleIntegral.integral_smul, ih (m + 1) (by omega) _ hsnoc p j, smul_zero]

/-- Normalized contour integral of the resolvent `(z • 1 - J)⁻¹` over `C(c, r)` equals `1`
for any upper-triangular matrix `J` whose eigenvalues all lie inside `Metric.ball c r`. -/
theorem contourFilterIntegral_one_upperTriangular_resolvent {N : ℕ}
    {J : Matrix (Fin N) (Fin N) ℂ} (hJ_tri : ∀ i j : Fin N, j.1 < i.1 → J i j = 0)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hJ_diag : ∀ i : Fin N, J i i ∈ Metric.ball c r) :
    contourFilterIntegral (fun _ ↦ 1)
      (fun z ↦ (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹) c r = 1 := by
  cases N with
  | zero => ext i; exact i.elim0
  | succ N' =>
    let D₀ : ℂ → Matrix (Fin (N' + 1)) (Fin (N' + 1)) ℂ :=
      fun z ↦ Matrix.diagonal (fun l ↦ (z - J l l)⁻¹)
    let U : Matrix (Fin (N' + 1)) (Fin (N' + 1)) ℂ := J - Matrix.diagonal (fun l ↦ J l l)
    have hcont := continuousOn_inv_sub_upperTriangular_sphere hJ_tri hJ_diag
    have hD₀_cont := continuousOn_diagonal_inv_sub_sphere (fun l ↦ J l l) hJ_diag
    ext i j; simp only [contourFilterIntegral_apply, one_smul, Matrix.smul_apply, smul_eq_mul]
    rw [circleIntegral_matrix_apply (hcont.circleIntegrable hr.le) i j]
    have hcongr : Set.EqOn
        (fun z ↦ (z • (1 : Matrix (Fin (N' + 1)) (Fin (N' + 1)) ℂ) - J)⁻¹ i j)
        (fun z ↦ D₀ z i j + ∑ k ∈ Finset.range N', ((D₀ z * U) ^ (k + 1) * D₀ z) i j)
        (Metric.sphere c r) := fun z hz ↦ by
      have hinv := inv_sub_upperTriangular_eq_sum hJ_tri fun l ↦
        mem_sphere_ne_mem_ball (hJ_diag l) hz
      dsimp only at hinv ⊢
      rw [hinv, Finset.sum_range_succ', pow_zero, Matrix.add_mul,
        Matrix.one_mul, Matrix.add_apply, add_comm]
      simp only [Finset.sum_mul, Matrix.sum_apply]; rfl
    have hterm_int (k : ℕ) : CircleIntegrable (fun z ↦ ((D₀ z * U) ^ (k + 1) * D₀ z) i j) c r :=
      ((continuousOn_pi.mp ((continuousOn_pi.mp
        (continuousOn_nilpotent_term J hJ_diag (k + 1))) i)) j).circleIntegrable hr.le
    have hsum_int : CircleIntegrable
        (fun z ↦ ∑ k ∈ Finset.range N', ((D₀ z * U) ^ (k + 1) * D₀ z) i j) c r :=
      (circleIntegral_finset_sum_aux (Finset.range N')
        (fun k z ↦ ((D₀ z * U) ^ (k + 1) * D₀ z) i j) c r fun k _ ↦ hterm_int k).2
    have hD₀_int : CircleIntegrable (fun z ↦ D₀ z i j) c r :=
      ((continuousOn_pi.mp ((continuousOn_pi.mp hD₀_cont) i)) j).circleIntegrable hr.le
    rw [circleIntegral.integral_congr hr.le hcongr, circleIntegral.integral_add hD₀_int hsum_int,
      (circleIntegral_finset_sum_aux (Finset.range N') _ c r fun k _ ↦ hterm_int k).1]
    have hnil_zero : ∑ k ∈ Finset.range N',
        (∮ z in C(c, r), ((D₀ z * U) ^ (k + 1) * D₀ z) i j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have h := circleIntegral_prod_mul_nilpotent_resolvent_entry hr hJ_diag (k + 1) 0
          (by omega) Fin.elim0 (fun s ↦ s.elim0) i j
        simpa only [Fin.prod_univ_zero, one_mul] using h
    rw [hnil_zero, add_zero]
    by_cases hij : i = j
    · subst hij; simp only [D₀, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [circleIntegral.integral_sub_inv_of_mem_ball (hJ_diag i)]
      exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    · simp only [D₀, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, circleIntegral,
        smul_zero, intervalIntegral.integral_zero, mul_zero]

/-- Matrix polynomial remainder identity: for any polynomial `P : Polynomial ℂ` and matrix `J`,
there exists an entire matrix-valued quotient `Q` satisfying
`P.eval z • 1 - Polynomial.aeval J P = (z • 1 - J) * Q z`. -/
theorem polynomial_eval_smul_sub_aeval_eq {N : ℕ} (J : Matrix (Fin N) (Fin N) ℂ)
    (c : ℂ) (r : ℝ) (P : Polynomial ℂ) :
    ∃ Q : ℂ → Matrix (Fin N) (Fin N) ℂ,
      Continuous Q ∧
      DiffContOnCl ℂ Q (Metric.ball c r) ∧
      ∀ z : ℂ, P.eval z • (1 : Matrix (Fin N) (Fin N) ℂ) - Polynomial.aeval J P =
        (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J) * Q z := by
  have hdiff : ∃ Q : ℂ → Matrix (Fin N) (Fin N) ℂ, Differentiable ℂ Q ∧
      ∀ z : ℂ, P.eval z • (1 : Matrix (Fin N) (Fin N) ℂ) - Polynomial.aeval J P =
        (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J) * Q z := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨Qp, hQp, hQpe⟩ := hp; obtain ⟨Qq, hQq, hQqe⟩ := hq
      refine ⟨fun z ↦ Qp z + Qq z, hQp.add hQq, fun z ↦ ?_⟩
      rw [Polynomial.eval_add, add_smul, map_add, Matrix.mul_add, ← hQpe z, ← hQqe z]; abel
    | monomial d a =>
      refine ⟨fun z ↦ a • ∑ k ∈ Finset.range d, (z ^ k) • J ^ (d - 1 - k),
        (Differentiable.fun_sum fun k _ ↦
          (differentiable_id.pow k).smul_const (J ^ (d - 1 - k))).const_smul a, fun z ↦ ?_⟩
      have hgeom := (Commute.smul_left (Commute.one_left J) z).mul_geom_sum₂ d
      have hsum_eq : ∑ k ∈ Finset.range d,
          (z • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ k * J ^ (d - 1 - k) =
          ∑ k ∈ Finset.range d, (z ^ k) • J ^ (d - 1 - k) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul]
      rw [hsum_eq, smul_pow, one_pow] at hgeom
      rw [Polynomial.eval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hgeom, smul_sub, ← mul_smul]
  obtain ⟨Q, hQ_diff, hQ_eq⟩ := hdiff
  exact ⟨Q, hQ_diff.continuous, hQ_diff.diffContOnCl, hQ_eq⟩

/-- Evaluation of `contourFilterIntegral` for a polynomial filter `P.eval` against the resolvent
`(z • 1 - J)⁻¹` of an upper-triangular matrix `J` whose diagonal entries lie in
`Metric.ball c r`. -/
theorem contourFilterIntegral_upperTriangular_poly {N : ℕ}
    {J : Matrix (Fin N) (Fin N) ℂ} (hJ_tri : ∀ i j : Fin N, j.1 < i.1 → J i j = 0)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hJ_diag : ∀ i : Fin N, J i i ∈ Metric.ball c r)
    (P : Polynomial ℂ) :
    contourFilterIntegral (fun z ↦ P.eval z)
      (fun z ↦ (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹) c r = Polynomial.aeval J P := by
  obtain ⟨Q, hQ_cont, hQ_diff, hQ_eq⟩ := polynomial_eval_smul_sub_aeval_eq J c r P
  have hres_cont := continuousOn_inv_sub_upperTriangular_sphere hJ_tri hJ_diag
  have hres_int : CircleIntegrable
      (fun z ↦ (1 : ℂ) • (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹) c r := by
    simpa only [one_smul] using hres_cont.circleIntegrable hr.le
  have hcongr : Set.EqOn
      (fun z ↦ P.eval z • (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹)
      (fun z ↦ (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Polynomial.aeval J P + Q z)
      (Metric.sphere c r) := fun z hz ↦ by
    have h1 := sub_upperTriangular_mul_sum_eq_one hJ_tri fun i ↦
      mem_sphere_ne_mem_ball (hJ_diag i) hz
    have h2 := inv_sub_upperTriangular_eq_sum hJ_tri fun i ↦ mem_sphere_ne_mem_ball (hJ_diag i) hz
    dsimp only at h1 h2
    have hinv_l : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ *
        (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J) = 1 :=
      mul_eq_one_comm.mp (by rwa [← h2] at h1)
    have hcalc := congrArg ((z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * ·) (hQ_eq z)
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hinv_l,
      Matrix.one_mul] at hcalc
    exact (eq_add_of_sub_eq hcalc).trans (add_comm _ _)
  have hmul_cont :=
    continuousOn_matrix_mul hres_cont (continuousOn_const (c := Polynomial.aeval J P))
  have hstep : contourFilterIntegral (fun z ↦ P.eval z)
      (fun z ↦ (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹) c r =
      contourFilterIntegral (fun _ ↦ 1)
        (fun z ↦ 1 * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Polynomial.aeval J P)
        c r := by
    simp only [contourFilterIntegral_apply, Matrix.one_mul, one_smul]
    rw [circleIntegral.integral_congr hr.le hcongr,
      circleIntegral.integral_add (hmul_cont.circleIntegrable hr.le)
        (hQ_cont.continuousOn.circleIntegrable hr.le),
      hQ_diff.circleIntegral_eq_zero hr.le, add_zero]
  rw [hstep, contourFilterIntegral_mul_left_right 1 (Polynomial.aeval J P) hres_int,
    contourFilterIntegral_one_upperTriangular_resolvent hJ_tri hr hJ_diag,
    Matrix.one_mul, Matrix.one_mul]

private lemma differentiable_polynomial_eval (P : Polynomial ℂ) :
    Differentiable ℂ (fun z ↦ P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [Polynomial.eval_add]; exact hp.add hq
  | monomial k a => simp_rw [Polynomial.eval_monomial]; fun_prop

/-- **Cauchy-Keldysh polynomial filter identity on the rational principal part**:
`contourFilterIntegral (fun z ↦ P.eval z) (fun z ↦ X * (z • 1 - J)⁻¹ * Yᴴ) c r = X * aeval J P * Yᴴ`
for any upper-triangular `J` with diagonal entries in `Metric.ball c r`. -/
theorem contourFilterIntegral_jordanResolvent_poly {n N : ℕ}
    (X Y : Matrix (Fin n) (Fin N) ℂ) {J : Matrix (Fin N) (Fin N) ℂ}
    (hJ_tri : ∀ i j : Fin N, j.1 < i.1 → J i j = 0)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hJ_diag : ∀ i : Fin N, J i i ∈ Metric.ball c r)
    (P : Polynomial ℂ) :
    contourFilterIntegral (fun z ↦ P.eval z)
      (fun z ↦ X * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Yᴴ) c r =
      X * Polynomial.aeval J P * Yᴴ := by
  have hcont : ContinuousOn
      (fun z ↦ P.eval z • (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹) (Metric.sphere c r) :=
    (differentiable_polynomial_eval P).continuous.continuousOn.smul
      (continuousOn_inv_sub_upperTriangular_sphere hJ_tri hJ_diag)
  rw [contourFilterIntegral_mul_left_right X Yᴴ (hcont.circleIntegrable hr.le),
    contourFilterIntegral_upperTriangular_poly hJ_tri hr hJ_diag P]

/-- Polynomial filter contour identity from an explicit Keldysh decomposition on
`Metric.ball c r`. -/
theorem contourFilterIntegral_keldysh_poly_of_decomp {n N : ℕ}
    {F H : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : Fin N → ℂ}
    {X Y : Matrix (Fin n) (Fin N) ℂ} {J : Matrix (Fin N) (Fin N) ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hlam : ∀ i : Fin N, lam i ∈ Metric.ball c r)
    (hJ : IsJordanUpperBidiagonal lam J)
    (hH : ∀ i j, DiffContOnCl ℂ (fun z ↦ H z i j) (Metric.ball c r))
    (hdecomp : ∀ z ∈ Metric.sphere c r,
      (F z)⁻¹ = X * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Yᴴ + H z)
    (P : Polynomial ℂ) :
    contourFilterIntegral (fun z ↦ P.eval z) (fun z ↦ (F z)⁻¹) c r =
      X * Polynomial.aeval J P * Yᴴ := by
  have hJ_tri : ∀ i j : Fin N, j.1 < i.1 → J i j = 0 :=
    fun i j hji ↦ isJordanUpperBidiagonal_upperTriangular hJ hji
  have hJ_diag : ∀ i : Fin N, J i i ∈ Metric.ball c r := fun i ↦ by
    rw [isJordanUpperBidiagonal_diag hJ i]; exact hlam i
  have hG_cont := continuousOn_matrix_mul
    (continuousOn_matrix_mul (continuousOn_const (c := X))
      (continuousOn_inv_sub_upperTriangular_sphere hJ_tri hJ_diag))
    (continuousOn_const (c := Yᴴ))
  rw [contourFilterIntegral_eq_principalPart hr.le
    (differentiable_polynomial_eval P).diffContOnCl hH hG_cont hdecomp]
  exact contourFilterIntegral_jordanResolvent_poly X Y hJ_tri hr hJ_diag P

/-- **Cauchy-Keldysh polynomial filter identity** (`ex_article.tex:91-96`): on any disk
`Metric.ball c r` whose boundary avoids `det F = 0`, integrating `P.eval z • (F z)⁻¹` around
`C(c, r)` yields `X * Polynomial.aeval J P * Yᴴ` for the Keldysh tuple `(lam, X, Y, J)`. -/
theorem contourFilterIntegral_keldysh_poly {n : ℕ} {Ω : Set ℂ}
    {F : ℂ → Matrix (Fin n) (Fin n) ℂ} {c : ℂ} {r : ℝ}
    (hΩ : IsOpen Ω) (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ Ω)
    (hF : IsHolomorphicMatrixOn F Ω) (hfr : ∀ z ∈ Metric.sphere c r, (F z).det ≠ 0) :
    let hΛ := finite_det_eq_zero_ball hΩ hr hsub hF hfr
    let N := ∑ z ∈ hΛ.toFinset, (analyticOrderAt (fun w ↦ (F w).det) z).toNat
    ∃ (lam : Fin N → ℂ) (X Y : Matrix (Fin n) (Fin N) ℂ) (J : Matrix (Fin N) (Fin N) ℂ),
      IsKeldyshJordanForm F (Metric.ball c r) lam J ∧
      ∀ P : Polynomial ℂ,
        contourFilterIntegral (fun z ↦ P.eval z) (fun z ↦ (F z)⁻¹) c r =
          X * Polynomial.aeval J P * Yᴴ := by
  intro hΛ N
  obtain ⟨lam, X, Y, J, H, hsamp, hJ, hH, hdecomp, hdef⟩ :=
    keldysh_theorem_ball hΩ hr hsub hF hfr
  exact ⟨lam, X, Y, J, ⟨hsamp, hJ, hdef⟩, fun P ↦
    contourFilterIntegral_keldysh_poly_of_decomp hr (fun i ↦ (hsamp.1 i).1) hJ hH hdecomp P⟩

/-! ### Beyn's contour moments, block-Hankel matrices, and trapezoidal quadrature -/

/-- The `k`-th Beyn contour moment
`A_k = (2 * π * I)⁻¹ • ∮ z in C(c, r), z ^ k • ((F z)⁻¹ * R)` of size `n × m`. -/
def beynMoment {n m : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin m) ℂ) (c : ℂ) (r : ℝ) (k : ℕ) : Matrix (Fin n) (Fin m) ℂ :=
  contourFilterIntegral (fun z ↦ z ^ k) (fun z ↦ (F z)⁻¹ * R) c r

lemma beynMoment_def {n m : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin m) ℂ) (c : ℂ) (r : ℝ) (k : ℕ) :
    beynMoment F R c r k =
      contourFilterIntegral (fun z ↦ z ^ k) (fun z ↦ (F z)⁻¹ * R) c r := rfl

@[simp, grind =]
lemma beynMoment_apply {n m : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin m) ℂ) (c : ℂ) (r : ℝ) (k : ℕ) :
    beynMoment F R c r k =
      ((2 * Real.pi * Complex.I : ℂ)⁻¹) • ∮ z in C(c, r), (z ^ k) • ((F z)⁻¹ * R) := rfl

/-- The `(K * n) × (K * m)` block-Hankel matrix `B_k` formed from a sequence of `n × m` moment
matrices `A : ℕ → Matrix (Fin n) (Fin m) ℂ`, with `(p, q)` block `A (k + p + q)`. -/
def beynHankel {n m : ℕ} (A : ℕ → Matrix (Fin n) (Fin m) ℂ) (K k : ℕ) :
    Matrix (Fin (K * n)) (Fin (K * m)) ℂ :=
  Matrix.of fun i j ↦
    A (k + (finProdFinEquiv.symm i).1.1 + (finProdFinEquiv.symm j).1.1)
      (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

lemma beynHankel_def {n m : ℕ} (A : ℕ → Matrix (Fin n) (Fin m) ℂ) (K k : ℕ) :
    beynHankel A K k = Matrix.of fun i j ↦
      A (k + (finProdFinEquiv.symm i).1.1 + (finProdFinEquiv.symm j).1.1)
        (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

@[simp, grind =]
lemma beynHankel_apply {n m : ℕ} (A : ℕ → Matrix (Fin n) (Fin m) ℂ) (K k : ℕ)
    (i : Fin (K * n)) (j : Fin (K * m)) :
    beynHankel A K k i j =
      A (k + (finProdFinEquiv.symm i).1.1 + (finProdFinEquiv.symm j).1.1)
        (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

/-- Block-coordinate evaluation of `beynHankel` at block `(p, q)` and intra-block entry `(a, b)`. -/
@[grind =]
theorem beynHankel_block_apply {n m : ℕ} (A : ℕ → Matrix (Fin n) (Fin m) ℂ) (K k : ℕ)
    (p q : Fin K) (a : Fin n) (b : Fin m) :
    beynHankel A K k (finProdFinEquiv (p, a)) (finProdFinEquiv (q, b)) =
      A (k + p.1 + q.1) a b := by
  simp

/-- Block-Hankel symmetry: swapping block row `p` and block column `q` preserves the `(a, b)`
entry of `beynHankel A K k`. -/
theorem beynHankel_block_symm {n m : ℕ} (A : ℕ → Matrix (Fin n) (Fin m) ℂ) (K k : ℕ)
    (p q : Fin K) (a : Fin n) (b : Fin m) :
    beynHankel A K k (finProdFinEquiv (p, a)) (finProdFinEquiv (q, b)) =
      beynHankel A K k (finProdFinEquiv (q, a)) (finProdFinEquiv (p, b)) := by
  simp only [beynHankel_block_apply]; congr 1; omega

/-- Index-shift identity relating `B_{k+1}` to `B_k` applied to shifted moments. -/
theorem beynHankel_shift {n m : ℕ} (A : ℕ → Matrix (Fin n) (Fin m) ℂ) (K k : ℕ) :
    beynHankel A K (k + 1) = beynHankel (fun d ↦ A (d + 1)) K k := by
  ext i j
  simp only [beynHankel_apply]
  rw [show k + 1 + (finProdFinEquiv.symm i).1.1 + (finProdFinEquiv.symm j).1.1 =
    k + (finProdFinEquiv.symm i).1.1 + (finProdFinEquiv.symm j).1.1 + 1 by ac_rfl]

/-- If every moment matrix `A d` is symmetric, then the square block-Hankel matrix
`beynHankel A K k` is symmetric. -/
theorem beynHankel_transpose_of_symmetric {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ d, (A d)ᵀ = A d) (K k : ℕ) :
    (beynHankel A K k)ᵀ = beynHankel A K k := by
  ext i j
  simp only [Matrix.transpose_apply, beynHankel_apply]
  rw [← hA (k + (finProdFinEquiv.symm i).1.1 + (finProdFinEquiv.symm j).1.1),
    Matrix.transpose_apply]
  congr 1; omega

/-- Evaluation of `beynMoment F R c r k` from an explicit Keldysh decomposition on
`Metric.ball c r`. -/
theorem beynMoment_eq_keldysh_of_decomp {n N m : ℕ}
    {F H : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : Fin N → ℂ}
    {X Y : Matrix (Fin n) (Fin N) ℂ} {J : Matrix (Fin N) (Fin N) ℂ}
    (R : Matrix (Fin n) (Fin m) ℂ) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hlam : ∀ i : Fin N, lam i ∈ Metric.ball c r)
    (hJ : IsJordanUpperBidiagonal lam J)
    (hH : ∀ i j, DiffContOnCl ℂ (fun z ↦ H z i j) (Metric.ball c r))
    (hdecomp : ∀ z ∈ Metric.sphere c r,
      (F z)⁻¹ = X * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - J)⁻¹ * Yᴴ + H z)
    (k : ℕ) :
    beynMoment F R c r k = X * J ^ k * Yᴴ * R := by
  have hJ_tri : ∀ i j : Fin N, j.1 < i.1 → J i j = 0 :=
    fun i j hji ↦ isJordanUpperBidiagonal_upperTriangular hJ hji
  have hJ_diag : ∀ i : Fin N, J i i ∈ Metric.ball c r := fun i ↦ by
    rw [isJordanUpperBidiagonal_diag hJ i]; exact hlam i
  have hG_cont := continuousOn_matrix_mul
    (continuousOn_matrix_mul (continuousOn_const (c := X))
      (continuousOn_inv_sub_upperTriangular_sphere hJ_tri hJ_diag))
    (continuousOn_const (c := Yᴴ))
  have hH_cont : ContinuousOn H (Metric.sphere c r) :=
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (hH i j).continuousOn).mono
        (by rw [closure_ball c hr.ne']; exact Metric.sphere_subset_closedBall)
  have hFinv_cont : ContinuousOn (fun z ↦ (F z)⁻¹) (Metric.sphere c r) :=
    (hG_cont.add hH_cont).congr hdecomp
  have hFinv_int : CircleIntegrable (fun z ↦ (z ^ k) • (F z)⁻¹) c r :=
    ((continuous_id.pow k).continuousOn.smul hFinv_cont).circleIntegrable hr.le
  have h1 := contourFilterIntegral_mul_left_right (1 : Matrix (Fin n) (Fin n) ℂ) R hFinv_int
  simp only [Matrix.one_mul] at h1
  have hpoly : (fun z : ℂ ↦ z ^ k) = fun z ↦ (Polynomial.X ^ k : Polynomial ℂ).eval z := by
    ext z; simp
  rw [beynMoment_def, h1, hpoly,
    contourFilterIntegral_keldysh_poly_of_decomp hr hlam hJ hH hdecomp, map_pow, Polynomial.aeval_X]

/-- **Keldysh representation of Beyn moments**: on any disk
`Metric.ball c r` whose boundary avoids `det F = 0`, the `k`-th Beyn moment equals
`X * J ^ k * Yᴴ * R` for the Keldysh tuple `(lam, X, Y, J)`. -/
theorem beynMoment_eq_keldysh {n m : ℕ} {Ω : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (R : Matrix (Fin n) (Fin m) ℂ) {c : ℂ} {r : ℝ}
    (hΩ : IsOpen Ω) (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ Ω)
    (hF : IsHolomorphicMatrixOn F Ω) (hfr : ∀ z ∈ Metric.sphere c r, (F z).det ≠ 0) :
    let hΛ := finite_det_eq_zero_ball hΩ hr hsub hF hfr
    let N := ∑ z ∈ hΛ.toFinset, (analyticOrderAt (fun w ↦ (F w).det) z).toNat
    ∃ (lam : Fin N → ℂ) (X Y : Matrix (Fin n) (Fin N) ℂ) (J : Matrix (Fin N) (Fin N) ℂ),
      IsKeldyshJordanForm F (Metric.ball c r) lam J ∧
      ∀ k : ℕ, beynMoment F R c r k = X * J ^ k * Yᴴ * R := by
  intro hΛ N
  obtain ⟨lam, X, Y, J, H, hsamp, hJ, hH, hdecomp, hdef⟩ :=
    keldysh_theorem_ball hΩ hr hsub hF hfr
  exact ⟨lam, X, Y, J, ⟨hsamp, hJ, hdef⟩, fun k ↦
    beynMoment_eq_keldysh_of_decomp R hr (fun i ↦ (hsamp.1 i).1) hJ hH hdecomp k⟩

/-- The `(K * n) × N` observability matrix `[X; X * J; ...; X * J ^ (K - 1)]` in Beyn's
block-Hankel factorization. -/
def beynObservability {n N : ℕ} (X : Matrix (Fin n) (Fin N) ℂ) (J : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) : Matrix (Fin (K * n)) (Fin N) ℂ :=
  Matrix.of fun i u ↦ (X * J ^ (finProdFinEquiv.symm i).1.1) (finProdFinEquiv.symm i).2 u

lemma beynObservability_def {n N : ℕ} (X : Matrix (Fin n) (Fin N) ℂ)
    (J : Matrix (Fin N) (Fin N) ℂ) (K : ℕ) :
    beynObservability X J K = Matrix.of fun i u ↦
      (X * J ^ (finProdFinEquiv.symm i).1.1) (finProdFinEquiv.symm i).2 u := rfl

@[simp, grind =]
lemma beynObservability_apply {n N : ℕ} (X : Matrix (Fin n) (Fin N) ℂ)
    (J : Matrix (Fin N) (Fin N) ℂ) (K : ℕ) (i : Fin (K * n)) (u : Fin N) :
    beynObservability X J K i u =
      (X * J ^ (finProdFinEquiv.symm i).1.1) (finProdFinEquiv.symm i).2 u := rfl

@[grind =]
theorem beynObservability_block_apply {n N : ℕ} (X : Matrix (Fin n) (Fin N) ℂ)
    (J : Matrix (Fin N) (Fin N) ℂ) (K : ℕ) (p : Fin K) (a : Fin n) (u : Fin N) :
    beynObservability X J K (finProdFinEquiv (p, a)) u = (X * J ^ p.1) a u := by
  simp

/-- The `N × (K * m)` controllability matrix `[Yᴴ * R, J * Yᴴ * R, ..., J ^ (K - 1) * Yᴴ * R]`
in Beyn's block-Hankel factorization. -/
def beynControllability {N n m : ℕ} (J : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin n) (Fin N) ℂ) (R : Matrix (Fin n) (Fin m) ℂ) (K : ℕ) :
    Matrix (Fin N) (Fin (K * m)) ℂ :=
  Matrix.of fun v j ↦ (J ^ (finProdFinEquiv.symm j).1.1 * Yᴴ * R) v (finProdFinEquiv.symm j).2

lemma beynControllability_def {N n m : ℕ} (J : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin n) (Fin N) ℂ) (R : Matrix (Fin n) (Fin m) ℂ) (K : ℕ) :
    beynControllability J Y R K = Matrix.of fun v j ↦
      (J ^ (finProdFinEquiv.symm j).1.1 * Yᴴ * R) v (finProdFinEquiv.symm j).2 := rfl

@[simp, grind =]
lemma beynControllability_apply {N n m : ℕ} (J : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin n) (Fin N) ℂ) (R : Matrix (Fin n) (Fin m) ℂ) (K : ℕ)
    (v : Fin N) (j : Fin (K * m)) :
    beynControllability J Y R K v j =
      (J ^ (finProdFinEquiv.symm j).1.1 * Yᴴ * R) v (finProdFinEquiv.symm j).2 := rfl

@[grind =]
theorem beynControllability_block_apply {N n m : ℕ} (J : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin n) (Fin N) ℂ) (R : Matrix (Fin n) (Fin m) ℂ) (K : ℕ)
    (v : Fin N) (q : Fin K) (b : Fin m) :
    beynControllability J Y R K v (finProdFinEquiv (q, b)) = (J ^ q.1 * Yᴴ * R) v b := by
  simp

/-- Factorization of the block-Hankel matrix built from Keldysh-type moments
`fun d ↦ X * J ^ d * Yᴴ * R` into `beynObservability X J K * J ^ k * beynControllability J Y R K`.
-/
theorem beynHankel_mul_pow_eq {n N m : ℕ} (X Y : Matrix (Fin n) (Fin N) ℂ)
    (J : Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin n) (Fin m) ℂ) (K k : ℕ) :
    beynHankel (fun d ↦ X * J ^ d * Yᴴ * R) K k =
      beynObservability X J K * J ^ k * beynControllability J Y R K := by
  ext i j
  have hpow : J ^ (finProdFinEquiv.symm i).1.1 * J ^ k * J ^ (finProdFinEquiv.symm j).1.1 =
      J ^ (k + (finProdFinEquiv.symm i).1.1 + (finProdFinEquiv.symm j).1.1) := by
    simp only [← pow_add]; congr 1; omega
  have hprod : (X * J ^ (finProdFinEquiv.symm i).1.1) * J ^ k *
      (J ^ (finProdFinEquiv.symm j).1.1 * Yᴴ * R) =
      X * J ^ (k + (finProdFinEquiv.symm i).1.1 + (finProdFinEquiv.symm j).1.1) * Yᴴ * R := by
    calc (X * J ^ (finProdFinEquiv.symm i).1.1) * J ^ k *
          (J ^ (finProdFinEquiv.symm j).1.1 * Yᴴ * R)
        = X * (J ^ (finProdFinEquiv.symm i).1.1 * J ^ k *
            J ^ (finProdFinEquiv.symm j).1.1) * Yᴴ * R := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hpow]
  rw [beynHankel_apply, ← congrFun (congrFun hprod (finProdFinEquiv.symm i).2)
    (finProdFinEquiv.symm j).2]
  simp only [Matrix.mul_apply, beynObservability_apply, beynControllability_apply]

/-- **Block-Hankel factorization of Beyn moments**: on any disk
`Metric.ball c r` whose boundary avoids `det F = 0`, the block-Hankel matrix
`beynHankel (beynMoment F R c r) K k` factors as
`beynObservability X J K * J ^ k * beynControllability J Y R K` for the Keldysh tuple
`(lam, X, Y, J)`. -/
theorem beynHankel_beynMoment_eq {n m : ℕ} {Ω : Set ℂ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (R : Matrix (Fin n) (Fin m) ℂ) {c : ℂ} {r : ℝ}
    (hΩ : IsOpen Ω) (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ Ω)
    (hF : IsHolomorphicMatrixOn F Ω) (hfr : ∀ z ∈ Metric.sphere c r, (F z).det ≠ 0) :
    let hΛ := finite_det_eq_zero_ball hΩ hr hsub hF hfr
    let N := ∑ z ∈ hΛ.toFinset, (analyticOrderAt (fun w ↦ (F w).det) z).toNat
    ∃ (lam : Fin N → ℂ) (X Y : Matrix (Fin n) (Fin N) ℂ) (J : Matrix (Fin N) (Fin N) ℂ),
      IsKeldyshJordanForm F (Metric.ball c r) lam J ∧
      ∀ K k : ℕ, beynHankel (beynMoment F R c r) K k =
        beynObservability X J K * J ^ k * beynControllability J Y R K := by
  intro hΛ N
  obtain ⟨lam, X, Y, J, hKJ, hmom⟩ := beynMoment_eq_keldysh R hΩ hr hsub hF hfr
  refine ⟨lam, X, Y, J, hKJ, fun K k ↦ ?_⟩
  rw [show beynMoment F R c r = fun d ↦ X * J ^ d * Yᴴ * R from funext hmom, beynHankel_mul_pow_eq]

/-- **Beyn SVD eigenvalue similarity**: if `B₀ = O_K * C_K` and
`B₁ = O_K * J * C_K` admit a thin SVD `B₀ = U * S * Vᴴ` with `Uᴴ * U = 1`, `Vᴴ * V = 1`, and
nonsingular `IsUnit S.det`, then `Uᴴ * O_K` is nonsingular and
`Uᴴ * B₁ * V * S⁻¹ = (Uᴴ * O_K) * J * (Uᴴ * O_K)⁻¹`. -/
theorem beyn_svd_similarity {M N P : ℕ}
    {B₀ B₁ : Matrix (Fin M) (Fin P) ℂ}
    {O_K : Matrix (Fin M) (Fin N) ℂ} {C_K : Matrix (Fin N) (Fin P) ℂ}
    {J S : Matrix (Fin N) (Fin N) ℂ}
    {U : Matrix (Fin M) (Fin N) ℂ} {V : Matrix (Fin P) (Fin N) ℂ}
    (hB₀ : B₀ = O_K * C_K) (hB₁ : B₁ = O_K * J * C_K) (hsvd : B₀ = U * S * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hS : IsUnit S.det) :
    IsUnit (Uᴴ * O_K).det ∧ Uᴴ * B₁ * V * S⁻¹ = (Uᴴ * O_K) * J * (Uᴴ * O_K)⁻¹ := by
  have hfac : (Uᴴ * O_K) * (C_K * V) = S := by
    calc (Uᴴ * O_K) * (C_K * V)
        = Uᴴ * (O_K * C_K) * V := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * U) * S * (Vᴴ * V) := by rw [← hB₀, hsvd]; simp only [Matrix.mul_assoc]
      _ = S := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  have hdet : (Uᴴ * O_K).det * (C_K * V).det = S.det := by rw [← Matrix.det_mul, hfac]
  have hinv : (Uᴴ * O_K)⁻¹ = (C_K * V) * S⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc, hfac, Matrix.mul_nonsing_inv S hS])
  refine ⟨isUnit_of_mul_isUnit_left (hdet.symm ▸ hS), ?_⟩
  rw [hB₁, hinv]; simp only [Matrix.mul_assoc]

/-- The `j`-th uniformly spaced trapezoidal quadrature node
`z_j = z₀ + r * exp (2 * π * I * j / Nz)` on the circle centered at `z₀` of radius `r`. -/
def beynTrapezoidalNode (z₀ : ℂ) (r : ℝ) (Nz : ℕ) (j : Fin Nz) : ℂ :=
  z₀ + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (Nz : ℂ))

lemma beynTrapezoidalNode_def (z₀ : ℂ) (r : ℝ) (Nz : ℕ) (j : Fin Nz) :
    beynTrapezoidalNode z₀ r Nz j =
      z₀ + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (Nz : ℂ)) := rfl

@[simp, grind =]
lemma beynTrapezoidalNode_apply (z₀ : ℂ) (r : ℝ) (Nz : ℕ) (j : Fin Nz) :
    beynTrapezoidalNode z₀ r Nz j =
      z₀ + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (Nz : ℂ)) := rfl

/-- Offset of the `j`-th trapezoidal node from the center `z₀` expressed as a power of the
primitive root `exp (2 * π * I / Nz)`. -/
theorem beynTrapezoidalNode_sub_center_eq_pow (z₀ : ℂ) (r : ℝ) (Nz : ℕ) (j : Fin Nz) :
    beynTrapezoidalNode z₀ r Nz j - z₀ =
      (r : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / (Nz : ℂ))) ^ j.1 := by
  rw [beynTrapezoidalNode_apply, add_sub_cancel_left, ← Complex.exp_nat_mul]
  congr 2; ring

/-- Every trapezoidal node lies on the circle centered at `z₀` of radius `|r|`. -/
theorem beynTrapezoidalNode_mem_sphere (z₀ : ℂ) (r : ℝ) (Nz : ℕ) (j : Fin Nz) :
    beynTrapezoidalNode z₀ r Nz j ∈ Metric.sphere z₀ |r| := by
  rw [Metric.mem_sphere, dist_eq_norm, beynTrapezoidalNode_apply, add_sub_cancel_left,
    norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show 2 * Real.pi * Complex.I * (j.1 : ℂ) / (Nz : ℂ) =
      ((2 * Real.pi * (j.1 : ℝ) / (Nz : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Trapezoidal quadrature approximation
`(Nz : ℂ)⁻¹ • ∑ j : Fin Nz, ((z_j - z₀) * f z_j) • M z_j` to `contourFilterIntegral f M z₀ r`
on the circle `C(z₀, r)`. -/
def beynTrapezoidalApprox {n m : ℕ} (f : ℂ → ℂ)
    (M : ℂ → Matrix (Fin n) (Fin m) ℂ) (z₀ : ℂ) (r : ℝ) (Nz : ℕ) :
    Matrix (Fin n) (Fin m) ℂ :=
  ((Nz : ℂ)⁻¹) • ∑ j : Fin Nz,
    ((beynTrapezoidalNode z₀ r Nz j - z₀) * f (beynTrapezoidalNode z₀ r Nz j)) •
      M (beynTrapezoidalNode z₀ r Nz j)

lemma beynTrapezoidalApprox_def {n m : ℕ} (f : ℂ → ℂ)
    (M : ℂ → Matrix (Fin n) (Fin m) ℂ) (z₀ : ℂ) (r : ℝ) (Nz : ℕ) :
    beynTrapezoidalApprox f M z₀ r Nz = ((Nz : ℂ)⁻¹) • ∑ j : Fin Nz,
      ((beynTrapezoidalNode z₀ r Nz j - z₀) * f (beynTrapezoidalNode z₀ r Nz j)) •
        M (beynTrapezoidalNode z₀ r Nz j) := rfl

@[simp, grind =]
lemma beynTrapezoidalApprox_apply {n m : ℕ} (f : ℂ → ℂ)
    (M : ℂ → Matrix (Fin n) (Fin m) ℂ) (z₀ : ℂ) (r : ℝ) (Nz : ℕ) :
    beynTrapezoidalApprox f M z₀ r Nz = ((Nz : ℂ)⁻¹) • ∑ j : Fin Nz,
      ((beynTrapezoidalNode z₀ r Nz j - z₀) * f (beynTrapezoidalNode z₀ r Nz j)) •
        M (beynTrapezoidalNode z₀ r Nz j) := rfl

/-- Evaluation of `beynTrapezoidalApprox` on a constant matrix `fun _ ↦ C`. -/
theorem beynTrapezoidalApprox_smul_const {n m : ℕ} (f : ℂ → ℂ)
    (C : Matrix (Fin n) (Fin m) ℂ) (z₀ : ℂ) (r : ℝ) (Nz : ℕ) :
    beynTrapezoidalApprox f (fun _ ↦ C) z₀ r Nz =
      (((Nz : ℂ)⁻¹) * ∑ j : Fin Nz,
        (beynTrapezoidalNode z₀ r Nz j - z₀) * f (beynTrapezoidalNode z₀ r Nz j)) • C := by
  rw [beynTrapezoidalApprox_apply, ← Finset.sum_smul, smul_smul]

/-- **Exactness of the trapezoidal quadrature rule on `(z - z₀)⁻¹` (scalar form)**: for `0 < Nz`
and `r ≠ 0`, the `Nz`-point trapezoidal rule integrates `(z - z₀)⁻¹` around `C(z₀, r)` to `1`. -/
theorem beynTrapezoidal_inv_sub_scalar_exact {Nz : ℕ} (hNz : 0 < Nz) (z₀ : ℂ) {r : ℝ} (hr : r ≠ 0) :
    ((Nz : ℂ)⁻¹) * ∑ j : Fin Nz,
      (beynTrapezoidalNode z₀ r Nz j - z₀) * (beynTrapezoidalNode z₀ r Nz j - z₀)⁻¹ = 1 := by
  have hterm (j : Fin Nz) :
      (beynTrapezoidalNode z₀ r Nz j - z₀) * (beynTrapezoidalNode z₀ r Nz j - z₀)⁻¹ = 1 := by
    rw [beynTrapezoidalNode_apply, add_sub_cancel_left]
    exact mul_inv_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (Complex.exp_ne_zero _))
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hNz.ne')

/-- **Exactness of the trapezoidal quadrature rule on `(z - z₀)⁻¹` (matrix form)**: for `0 < Nz`
and `0 < r`, `beynTrapezoidalApprox` on `(z - z₀)⁻¹`
equals `C` and coincides identically with `contourFilterIntegral`. -/
theorem beynTrapezoidal_inv_sub_exact {n m : ℕ} {Nz : ℕ} (hNz : 0 < Nz)
    (C : Matrix (Fin n) (Fin m) ℂ) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    beynTrapezoidalApprox (fun z ↦ (z - z₀)⁻¹) (fun _ ↦ C) z₀ r Nz = C ∧
      beynTrapezoidalApprox (fun z ↦ (z - z₀)⁻¹) (fun _ ↦ C) z₀ r Nz =
        contourFilterIntegral (fun z ↦ (z - z₀)⁻¹) (fun _ ↦ C) z₀ r := by
  have hquad : beynTrapezoidalApprox (fun z ↦ (z - z₀)⁻¹) (fun _ ↦ C) z₀ r Nz = C := by
    rw [beynTrapezoidalApprox_smul_const, beynTrapezoidal_inv_sub_scalar_exact hNz z₀ hr.ne',
      one_smul]
  have hcont : contourFilterIntegral (fun z ↦ (z - z₀)⁻¹) (fun _ ↦ C) z₀ r = C := by
    rw [contourFilterIntegral_smul_const,
      circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr),
      inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero), one_smul]
  exact ⟨hquad, hquad.trans hcont.symm⟩

/-- **Vanishing of the trapezoidal quadrature rule on `(z - z₀) ^ d` for non-aliasing exponents
`¬ (Nz ∣ d + 1)`**: for `0 < Nz` and `¬ (Nz ∣ d + 1)`, both the
trapezoidal quadrature rule and the contour filter integral of `(z - z₀) ^ d` vanish. -/
theorem beynTrapezoidal_sub_pow_eq_zero_of_not_dvd {n m : ℕ} {Nz d : ℕ}
    (hNz : 0 < Nz) (hd : ¬ Nz ∣ d + 1)
    (C : Matrix (Fin n) (Fin m) ℂ) (z₀ : ℂ) (r : ℝ) :
    beynTrapezoidalApprox (fun z ↦ (z - z₀) ^ d) (fun _ ↦ C) z₀ r Nz = 0 ∧
      beynTrapezoidalApprox (fun z ↦ (z - z₀) ^ d) (fun _ ↦ C) z₀ r Nz =
        contourFilterIntegral (fun z ↦ (z - z₀) ^ d) (fun _ ↦ C) z₀ r := by
  have hNzC : (Nz : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNz.ne'
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Nz : ℂ))
  let ζ : ℂ := ω ^ (d + 1)
  have hζ_pow : ζ ^ Nz = 1 := by
    dsimp only [ζ, ω]
    rw [← pow_mul, mul_comm (d + 1) Nz, pow_mul, ← Complex.exp_nat_mul,
      mul_div_cancel₀ _ hNzC, Complex.exp_two_pi_mul_I, one_pow]
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((d + 1 : ℕ) : ℂ) / (Nz : ℂ)) = 1 := by
      dsimp only [ζ, ω] at h1
      rwa [← Complex.exp_nat_mul,
        show ((d + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (Nz : ℂ)) =
          2 * Real.pi * Complex.I * ((d + 1 : ℕ) : ℂ) / (Nz : ℂ) by ring] at h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [div_eq_iff hNzC] at hk
    have hk' : ((d + 1 : ℕ) : ℂ) = (k : ℂ) * (Nz : ℂ) :=
      mul_left_cancel₀ h2pi (by linear_combination hk)
    exact hd (Int.natCast_dvd.mp ⟨k, by exact_mod_cast hk'.trans (mul_comm _ _)⟩)
  have hgeom : ∑ j : Fin Nz, ζ ^ j.1 = 0 := by
    have hmul := geom_sum_mul ζ Nz
    rw [hζ_pow, sub_self, ← Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j)] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
  have hsum : ∑ j : Fin Nz,
      (beynTrapezoidalNode z₀ r Nz j - z₀) * (beynTrapezoidalNode z₀ r Nz j - z₀) ^ d = 0 := by
    have hterm (j : Fin Nz) :
        (beynTrapezoidalNode z₀ r Nz j - z₀) * (beynTrapezoidalNode z₀ r Nz j - z₀) ^ d =
          (r : ℂ) ^ (d + 1) * ζ ^ j.1 := by
      rw [beynTrapezoidalNode_sub_center_eq_pow, ← pow_succ', mul_pow]
      dsimp only [ζ, ω]; rw [← pow_mul, mul_comm j.1, pow_mul]
    simp_rw [hterm, ← Finset.mul_sum, hgeom, mul_zero]
  have hquad : beynTrapezoidalApprox (fun z ↦ (z - z₀) ^ d) (fun _ ↦ C) z₀ r Nz = 0 := by
    rw [beynTrapezoidalApprox_smul_const, hsum, mul_zero, zero_smul]
  have hcont : contourFilterIntegral (fun z ↦ (z - z₀) ^ d) (fun _ ↦ C) z₀ r = 0 := by
    rw [contourFilterIntegral_smul_const,
      show (∮ z in C(z₀, r), (z - z₀) ^ d) = 0 by
        simpa using circleIntegral.integral_sub_zpow_of_ne (by omega : (d : ℤ) ≠ -1) z₀ z₀ r,
      mul_zero, zero_smul]
  exact ⟨hquad, hquad.trans hcont.symm⟩

/-- **Exact vanishing of the trapezoidal rule on monomials `(z - z₀) ^ d` for `d + 1 < Nz`**
(in particular for all `0 < d` with `d + 1 < Nz`). -/
theorem beynTrapezoidal_sub_pow_eq_zero {n m : ℕ} {Nz d : ℕ}
    (hd : d + 1 < Nz) (C : Matrix (Fin n) (Fin m) ℂ) (z₀ : ℂ) (r : ℝ) :
    beynTrapezoidalApprox (fun z ↦ (z - z₀) ^ d) (fun _ ↦ C) z₀ r Nz = 0 ∧
      beynTrapezoidalApprox (fun z ↦ (z - z₀) ^ d) (fun _ ↦ C) z₀ r Nz =
        contourFilterIntegral (fun z ↦ (z - z₀) ^ d) (fun _ ↦ C) z₀ r :=
  beynTrapezoidal_sub_pow_eq_zero_of_not_dvd (by omega)
    (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos d) hd) C z₀ r

end Papers.arxiv_2308_05335
