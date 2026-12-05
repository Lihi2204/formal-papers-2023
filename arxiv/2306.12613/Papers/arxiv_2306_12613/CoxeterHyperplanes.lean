module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kate Howell, Rongwei Yang, "The
   characteristic polynomial of projections", arXiv:2306.12613,
   https://arxiv.org/abs/2306.12613, DOI: https://doi.org/10.1016/j.laa.2023.10.003. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SymmetricPrincipalMinor
public import PaperLib.LinearAlgebra.Matrix.VanishingPrincipalMinor
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2306_12613.Preliminaries

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.GroupTheory.Coxeter.Geometric.Basic

/-!
# Coxeter Systems, the Tits Representation, and Hyperplane Projections

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of Section 4.1 and
Section 4.2 of Kate Howell and Rongwei Yang, *The Characteristic Polynomial of Projections*
(`main.tex`, lines 341–402), together with disproofs of the
missing factor `4` in Equation (4.1) and the complex failure modes of literal Theorem 4.2 and
literal Corollary 4.3, and their sharp repaired versions for real symmetric orthogonal projections.

## Main declarations

* **Tits representation & $B$-unitarity**: `titsAlpha`, `titsAlpha_def`,
  `titsAlpha_eq_cos_pi_div`, `titsMatrix`, `titsFormMatrix`, `titsMatrix_sq`,
  `trace_titsMatrix`, `trace_titsMatrix_mul`,
  `titsMatrix_conjTranspose_mul_titsFormMatrix_mul_titsMatrix`, `titsRepresentation`,
  `titsRepresentation_preserves_titsFormMatrix`.
* **Equation (4.1) & Theorem 4.1**: `jointCharpolyCoeff_one_titsMatrix`,
  `jointCharpolyCoeff_two_titsMatrix`, `coeff_jointCharpolyCoeff_two_titsMatrix`,
  `exists_coxeterMatrix_jointCharpolyCoeff_two_ne_paper_eq31`,
  `jointCharpoly_titsMatrix_eq_iff`, `exists_rename_jointCharpoly_titsMatrix_eq_iff`,
  `eq_and_mulEquiv_of_jointCharpoly_nat_eq`.
* **Hyperplane projections, counterexamples & real rigidity**: `titsHyperplaneProj`,
  `titsHyperplaneProj_sq`, `titsFormMatrix_titsHyperplaneProj`,
  `titsHyperplaneProj_mulVec_eq_self_iff`, `IsHyperplaneProjection`,
  `isHyperplaneProjection_iff_one_sub_rank_eq_one`,
  `exists_hyperplaneProjections_jointCharpoly_eq_not_areUnitarilySimilarFamily`,
  `exists_rankOneProjections_jointCharpoly_eq_not_areUnitarilySimilarFamily`,
  `areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_rank_one_isSymm_general`,
  `areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_rank_one_isSymm`,
  `areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_isHyperplaneProjection_isSymm_general`,
  `areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_isHyperplaneProjection_isSymm`.
* **Non-vacuity witnesses**: `realHyperplaneProjWitness`, `coxeterA3Witness`.

## Source correspondence

* Section 4.1 (`lines 341–384`): Tits representation and $B$-unitarity (`lines 350–370`),
  Equation (4.1) (`\label{q2}`, `lines 374–376`), Theorem 4.1 (`\label{cox}`, `lines 378–383`).
* Section 4.2 (`lines 385–402`): Tits hyperplane projections (`line 386`), Theorem 4.2
  (`\label{hyper}`, `lines 387–396`), Corollary 4.3 (`lines 398–401`).

## Formalization notes

* **Reflection matrix display & Equation (4.1)** (`line 357` and `\label{q2}`, `line 375`):
  `line 357` displays row $i$ of $\rho(g_i)$ with entries $\alpha_{i1}, \dots, \alpha_{in}$ instead
  of $2\alpha_{ij}$ for $j \ne i$ (the root cause of the missing factor `4` in Equation (4.1)),
  and `line 375` writes $n^2 - 5n + 8 - \alpha_{ij}^2$ instead of
  $n^2 - 5n + 8 - 4\alpha_{ij}^2$ (disproved on $A_2$, where true coefficient is `1` vs `7/4`;
  Theorem 4.1 itself remains unconditionally true).
* **Theorem 4.2** (`\label{hyper}`, `lines 387–396`) & **Corollary 4.3** (`lines 398–400`):
  both literal statements are false over $\mathbb{C}^n$ for $n \ge 3$ (answering Problem 5.1(c) on
  `line 414` negatively) via entrywise transposition of complex projections with nonzero Bargmann
  invariant $\mathrm{Im}\,\mathrm{tr}(q_0 q_1 q_2) \ne 0$, disproved explicitly on `Fin 3` with
  Gaussian-rational unit vectors. Adding real entry symmetry `(·).IsSymm` yields the sharp repaired
  completeness theorems.
-/

@[expose] public section

namespace Papers.arxiv_2306_12613

open Matrix
open scoped Matrix ComplexConjugate InnerProductSpace

/-! ### 1. Section 4.1: Tits cosines, reflection matrices, and `B`-unitarity -/

section TitsAlpha
variable {B : Type*}

/-- The Tits cosine $\alpha_{ij} = \cos(\pi / M_{ij})$ associated to a Coxeter matrix `M`,
explicitly guarded at `M i j = 0` (Mathlib's convention for $\infty$, where $\alpha_{ij} = 1$). -/
noncomputable def titsAlpha (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if M i j = 0 then 1 else Real.cos (Real.pi / (M i j : ℝ))

/-- Definitional expansion of `titsAlpha`. -/
theorem titsAlpha_def (M : CoxeterMatrix B) (i j : B) :
    titsAlpha M i j = if M i j = 0 then 1 else Real.cos (Real.pi / (M i j : ℝ)) := rfl

/-- Unconditional trigonometric identity `titsAlpha M i j = Real.cos (Real.pi / (M i j : ℝ))`
valid for all entries, including `M i j = 0` via `Real.cos 0 = 1`. -/
theorem titsAlpha_eq_cos_pi_div (M : CoxeterMatrix B) (i j : B) :
    titsAlpha M i j = Real.cos (Real.pi / (M i j : ℝ)) := by
  by_cases h : M i j = 0 <;> simp [titsAlpha, h]

@[simp, grind =]
theorem titsAlpha_self (M : CoxeterMatrix B) (i : B) : titsAlpha M i i = -1 := by simp [titsAlpha]

/-- Symmetry of the Tits cosine matrix: `titsAlpha M i j = titsAlpha M j i`. -/
theorem titsAlpha_symm (M : CoxeterMatrix B) (i j : B) : titsAlpha M i j = titsAlpha M j i := by
  simp [titsAlpha, M.symmetric i j]

/-- For distinct indices `i ≠ j`, the Tits cosine satisfies `0 ≤ titsAlpha M i j`. -/
theorem titsAlpha_nonneg_of_ne (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) :
    0 ≤ titsAlpha M i j := by
  rw [titsAlpha_eq_cos_pi_div]
  have hne1 : M i j ≠ 1 := M.off_diagonal i j hij
  rcases eq_or_ne (M i j) 0 with h0 | hpos
  · simp [h0]
  · have h2r : (2 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (by omega : 2 ≤ M i j)
    refine Real.cos_nonneg_of_mem_Icc
      ⟨?_, div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2r⟩
    have : 0 ≤ Real.pi / (M i j : ℝ) := div_nonneg Real.pi_pos.le (by positivity)
    linarith [Real.pi_pos]

/-- When `M i j = 0` (representing $\infty$), `titsAlpha M i j = 1`. -/
theorem titsAlpha_of_eq_zero (M : CoxeterMatrix B) {i j : B} (h : M i j = 0) :
    titsAlpha M i j = 1 := by simp [titsAlpha_def, h]

private lemma pi_div_mem_Icc_of_ne {B : Type*} (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) :
    Real.pi / (M i j : ℝ) ∈ Set.Icc 0 Real.pi := by
  have hne1 : M i j ≠ 1 := M.off_diagonal i j hij
  rcases eq_or_ne (M i j) 0 with h0 | hpos
  · simp [h0, Real.pi_pos.le]
  · have h2r : (2 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (by omega : 2 ≤ M i j)
    exact ⟨div_nonneg Real.pi_pos.le (by positivity), div_le_self Real.pi_pos.le (by linarith)⟩

/-- For off-diagonal pairs `i ≠ j` and `i' ≠ j'`, equality of Tits cosines is equivalent to
equality of Coxeter matrix entries. -/
theorem titsAlpha_eq_iff {B₁ B₂ : Type*} (M₁ : CoxeterMatrix B₁) (M₂ : CoxeterMatrix B₂)
    {i j : B₁} {i' j' : B₂} (hij : i ≠ j) (hij' : i' ≠ j') :
    titsAlpha M₁ i j = titsAlpha M₂ i' j' ↔ M₁ i j = M₂ i' j' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [titsAlpha_def, h]⟩
  rw [titsAlpha_eq_cos_pi_div, titsAlpha_eq_cos_pi_div] at h
  have hdiv : Real.pi / (M₁ i j : ℝ) = Real.pi / (M₂ i' j' : ℝ) :=
    Real.strictAntiOn_cos.injOn (pi_div_mem_Icc_of_ne M₁ hij) (pi_div_mem_Icc_of_ne M₂ hij') h
  have hne1 : M₁ i j ≠ 1 := M₁.off_diagonal i j hij
  have hne2 : M₂ i' j' ≠ 1 := M₂.off_diagonal i' j' hij'
  rcases eq_or_ne (M₁ i j) 0 with h0 | hm1 <;> rcases eq_or_ne (M₂ i' j') 0 with h0' | hm2
  · rw [h0, h0']
  · rw [h0, Nat.cast_zero, div_zero] at hdiv
    linarith [div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega : 0 < M₂ i' j'))]
  · rw [h0', Nat.cast_zero, div_zero] at hdiv
    linarith [div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega : 0 < M₁ i j))]
  · have hinv' : (M₁ i j : ℝ)⁻¹ = (M₂ i' j' : ℝ)⁻¹ := by
      simpa [div_eq_mul_inv, mul_comm Real.pi, mul_assoc, Real.pi_ne_zero] using
        congrArg (· / Real.pi) hdiv
    exact Nat.cast_injective (inv_injective hinv')

end TitsAlpha

section TitsMatrix
variable {B : Type*}

/-- The complex Tits reflection matrix $\rho(g_i)$ in the standard basis $\{e_j : j \in B\}$,
defined by $\rho(g_i)(e_j) = e_j + 2 \alpha_{ij} e_i$. -/
noncomputable def titsMatrix (M : CoxeterMatrix B) [DecidableEq B] (i : B) : Matrix B B ℂ :=
  Matrix.of fun r c ↦ (if r = c then 1 else 0) + if r = i then (2 * titsAlpha M i c : ℂ) else 0

/-- Definitional expansion of `titsMatrix`. -/
theorem titsMatrix_def (M : CoxeterMatrix B) [DecidableEq B] (i : B) :
    titsMatrix M i = Matrix.of fun r c ↦
      (if r = c then 1 else 0) + if r = i then (2 * titsAlpha M i c : ℂ) else 0 := rfl

@[simp, grind =]
theorem titsMatrix_apply (M : CoxeterMatrix B) [DecidableEq B] (i r c : B) :
    titsMatrix M i r c =
      (if r = c then 1 else 0) + if r = i then (2 * titsAlpha M i c : ℂ) else 0 := rfl

private lemma titsMatrix_eq_one_add [DecidableEq B] (M : CoxeterMatrix B) (i : B) :
    titsMatrix M i =
      1 + Matrix.vecMulVec (Pi.single i (1 : ℂ)) (fun c ↦ (2 * titsAlpha M i c : ℂ)) := by
  ext r c; rw [titsMatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
  by_cases hri : r = i <;> simp [hri]

/-- Action of `titsMatrix M i` on a standard basis vector `Pi.single j 1`:
`(titsMatrix M i) *ᵥ Pi.single j 1 = Pi.single j 1 + (2 * (titsAlpha M i j : ℂ)) • Pi.single i 1`.
-/
theorem titsMatrix_mulVec_single [Fintype B] (M : CoxeterMatrix B) [DecidableEq B] (i j : B) :
    (titsMatrix M i) *ᵥ Pi.single j (1 : ℂ) =
      Pi.single j 1 + (2 * (titsAlpha M i j : ℂ)) • Pi.single i 1 := by
  ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    titsMatrix_apply]
  by_cases hri : r = i <;> by_cases hrj : r = j <;> simp_all [mul_comm]

/-- Each Tits reflection matrix is an involution: `titsMatrix M i ^ 2 = 1`. -/
theorem titsMatrix_sq [Fintype B] (M : CoxeterMatrix B) [DecidableEq B] (i : B) :
    titsMatrix M i ^ 2 = 1 := by
  rw [sq, titsMatrix_eq_one_add, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one]
  ext r c
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    titsAlpha_self M i]
  by_cases hri : r = i
  · subst hri; simp; ring
  · simp [hri]

/-- Trace of a single Tits reflection matrix `titsMatrix M i` for `i : B`:
`(titsMatrix M i).trace = (Fintype.card B : ℂ) - 2`. -/
theorem trace_titsMatrix [Fintype B] (M : CoxeterMatrix B) [DecidableEq B] (i : B) :
    (titsMatrix M i).trace = (Fintype.card B : ℂ) - 2 := by
  rw [titsMatrix_eq_one_add, Matrix.trace_add, Matrix.trace_one, Matrix.trace]
  simp [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.single_apply]; ring

/-- Trace of the product of two Tits reflection matrices `titsMatrix M i * titsMatrix M j`:
`(titsMatrix M i * titsMatrix M j).trace =
  (Fintype.card B : ℂ) - 4 + 4 * (titsAlpha M i j : ℂ) ^ 2`. -/
theorem trace_titsMatrix_mul [Fintype B] (M : CoxeterMatrix B) [DecidableEq B] (i j : B) :
    (titsMatrix M i * titsMatrix M j).trace =
      (Fintype.card B : ℂ) - 4 + 4 * (titsAlpha M i j : ℂ) ^ 2 := by
  have htr_uv (u v : B → ℂ) : (Matrix.vecMulVec u v).trace = ∑ k, u k * v k := rfl
  have htr_prod (k l : B) :
      (Matrix.vecMulVec (Pi.single k (1 : ℂ)) (fun c ↦ (2 * titsAlpha M k c : ℂ)) *
        Matrix.vecMulVec (Pi.single l (1 : ℂ)) (fun c ↦ (2 * titsAlpha M l c : ℂ))).trace =
        4 * (titsAlpha M k l : ℂ) ^ 2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, titsAlpha_symm M l k]
    ring
  rw [titsMatrix_eq_one_add M i, titsMatrix_eq_one_add M j, add_mul, mul_add, mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_one, htr_uv, htr_uv, htr_prod]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, titsAlpha_self M]
  norm_num; ring

/-- Matrix of the canonical Tits sesquilinear form $B(e_i, e_j) = -\alpha_{ij}$ on
$\mathbb{C}^B$. -/
noncomputable def titsFormMatrix (M : CoxeterMatrix B) : Matrix B B ℂ :=
  Matrix.of fun i j ↦ -(titsAlpha M i j : ℂ)

/-- Definitional expansion of `titsFormMatrix`. -/
theorem titsFormMatrix_def (M : CoxeterMatrix B) :
    titsFormMatrix M = Matrix.of fun i j ↦ -(titsAlpha M i j : ℂ) := rfl

@[simp, grind =]
theorem titsFormMatrix_apply (M : CoxeterMatrix B) (i j : B) :
    titsFormMatrix M i j = -(titsAlpha M i j : ℂ) := rfl

/-- Symmetry of `titsFormMatrix`. -/
theorem isSymm_titsFormMatrix (M : CoxeterMatrix B) : (titsFormMatrix M).IsSymm :=
  Matrix.ext fun i j ↦ by simp [titsFormMatrix_apply, titsAlpha_symm M]

/-- Self-adjointness of `titsFormMatrix`. -/
theorem isHermitian_titsFormMatrix (M : CoxeterMatrix B) : (titsFormMatrix M).IsHermitian :=
  Matrix.ext fun i j ↦ by simp [titsFormMatrix_apply, titsAlpha_symm M]

/-- **Sesquilinear invariance (`B`-unitarity) of the Tits reflection matrices**:
`(titsMatrix M k)ᴴ * titsFormMatrix M * titsMatrix M k = titsFormMatrix M` for every `k : B`. -/
theorem titsMatrix_conjTranspose_mul_titsFormMatrix_mul_titsMatrix [Fintype B]
    (M : CoxeterMatrix B) [DecidableEq B] (k : B) :
    (titsMatrix M k)ᴴ * titsFormMatrix M * titsMatrix M k = titsFormMatrix M := by
  let R : Matrix B B ℂ :=
    Matrix.vecMulVec (Pi.single k (1 : ℂ)) (fun c ↦ (2 * titsAlpha M k c : ℂ))
  have h1 : Rᴴ * titsFormMatrix M =
      Matrix.of fun i j ↦ -2 * (titsAlpha M k i : ℂ) * (titsAlpha M k j : ℂ) := by
    ext i j; rw [Matrix.mul_apply,
      Finset.sum_eq_single k _ (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    · simp [R, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, titsFormMatrix_apply]
    · intro x _ hxk; simp [R, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, hxk]
  have h2 : titsFormMatrix M * R =
      Matrix.of fun i j ↦ -2 * (titsAlpha M k i : ℂ) * (titsAlpha M k j : ℂ) := by
    ext i j; rw [Matrix.mul_apply,
      Finset.sum_eq_single k _ (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    · simp [R, Matrix.vecMulVec_apply, titsFormMatrix_apply, titsAlpha_symm M i k]; ring
    · intro x _ hxk; simp [R, Matrix.vecMulVec_apply, hxk]
  have h3 : Rᴴ * titsFormMatrix M * R =
      Matrix.of fun i j ↦ 4 * (titsAlpha M k i : ℂ) * (titsAlpha M k j : ℂ) := by
    rw [h1]; ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single k _ (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    · simp [R, Matrix.vecMulVec_apply]; ring
    · intro x _ hxk; simp [R, Matrix.vecMulVec_apply, hxk]
  rw [titsMatrix_eq_one_add, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
  calc (1 + Rᴴ) * titsFormMatrix M * (1 + R)
      = titsFormMatrix M + Rᴴ * titsFormMatrix M + titsFormMatrix M * R +
          Rᴴ * titsFormMatrix M * R := by
        simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, add_assoc]
    _ = titsFormMatrix M := by
        rw [h3, h1, h2]; ext i j; simp [Matrix.add_apply, Matrix.of_apply]; ring

/-- The Tits reflection matrices satisfy the Coxeter relations `M.IsLiftable (titsMatrix M)`,
obtained by transferring `CoxeterMatrix.isLiftable_geometricReflection` from `Module.End ℝ (B →₀ ℝ)`
to `Matrix B B ℂ`. -/
theorem isLiftable_titsMatrix [Fintype B] (M : CoxeterMatrix B) [DecidableEq B] :
    M.IsLiftable (titsMatrix M) := by
  let b := Finsupp.basisSingleOne (ι := B) (R := ℝ)
  let φ : Module.End ℝ (B →₀ ℝ) →* Matrix B B ℂ :=
    (Complex.ofRealHom.mapMatrix : Matrix B B ℝ →+* Matrix B B ℂ).toMonoidHom.comp
      (LinearMap.toMatrixAlgEquiv b).toMonoidHom
  have hcompat (i : B) : φ (M.geometricReflection i) = titsMatrix M i := by
    have hm : (LinearMap.toMatrixAlgEquiv b) (M.geometricReflection i) =
        Matrix.of fun r c ↦ (if r = c then 1 else 0) +
          if r = i then 2 * titsAlpha M i c else 0 := by
      ext r c
      rw [LinearMap.toMatrixAlgEquiv_apply, show b c = Finsupp.single c 1 from rfl,
        M.geometricReflection_apply, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
        show b.repr (Finsupp.single c 1) = Finsupp.single c 1 from b.repr_self c,
        show b.repr (Finsupp.single i 1) = Finsupp.single i 1 from b.repr_self i,
        Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul,
        M.geometricForm_single_single, one_mul, one_mul, Matrix.of_apply]
      by_cases hrc : r = c <;> by_cases hri : r = i
      · subst hrc; subst hri; simp; ring
      · subst hrc; simp [hri, Ne.symm hri]
      · subst hri; simp [hrc, Ne.symm hrc, titsAlpha_eq_cos_pi_div]
      · simp [hrc, Ne.symm hrc, hri, Ne.symm hri]
    ext r c
    change Complex.ofReal (((LinearMap.toMatrixAlgEquiv b) (M.geometricReflection i)) r c) =
      titsMatrix M i r c
    rw [hm, Matrix.of_apply, titsMatrix_apply]; split_ifs <;> simp
  intro i i'
  have h := congrArg φ (M.isLiftable_geometricReflection i i')
  rwa [map_pow, map_mul, map_one, hcompat, hcompat] at h

end TitsMatrix


/-- **The complex Tits reflection representation of a Coxeter system**: the group homomorphism
`W →* Matrix B B ℂ` sending each simple reflection `cs.simple i` to `titsMatrix M i`. -/
noncomputable def titsRepresentation {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [Fintype B] [DecidableEq B] : W →* Matrix B B ℂ :=
  cs.lift ⟨titsMatrix M, isLiftable_titsMatrix M⟩

@[simp]
theorem titsRepresentation_simple {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [Fintype B] [DecidableEq B] (i : B) :
    titsRepresentation cs (cs.simple i) = titsMatrix M i :=
  cs.lift_apply_simple (isLiftable_titsMatrix M) i

/-- **Sesquilinear invariance (`B`-unitarity) of the Tits representation**:
`(titsRepresentation cs w)ᴴ * titsFormMatrix M * titsRepresentation cs w = titsFormMatrix M` for
every `w : W`. -/
theorem titsRepresentation_preserves_titsFormMatrix {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [Fintype B] [DecidableEq B] (w : W) :
    (titsRepresentation cs w)ᴴ * titsFormMatrix M * titsRepresentation cs w = titsFormMatrix M := by
  induction w using cs.simple_induction with
  | simple i =>
    rw [titsRepresentation_simple cs]
    exact titsMatrix_conjTranspose_mul_titsFormMatrix_mul_titsMatrix M i
  | one => simp
  | mul w₁ w₂ hw₁ hw₂ =>
    rw [map_mul, Matrix.conjTranspose_mul]
    calc (titsRepresentation cs w₂)ᴴ * (titsRepresentation cs w₁)ᴴ * titsFormMatrix M *
          (titsRepresentation cs w₁ * titsRepresentation cs w₂)
        = (titsRepresentation cs w₂)ᴴ * ((titsRepresentation cs w₁)ᴴ * titsFormMatrix M *
            titsRepresentation cs w₁) * titsRepresentation cs w₂ := by simp only [Matrix.mul_assoc]
      _ = titsFormMatrix M := by rw [hw₁, hw₂]

/-! ### 2. Equation (4.1), its discrepancy disproof, and Theorem 4.1 -/

section Equation31

/-- The first homogeneous coefficient polynomial of the Tits representation pencil:
$q_1(X) = \sum_{i \in B} (|B| - 2) X_i$. -/
theorem jointCharpolyCoeff_one_titsMatrix {B : Type*} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) :
    jointCharpolyCoeff (titsMatrix M) 1 =
      ∑ i : B, ((Fintype.card B : ℂ) - 2) • MvPolynomial.X i := by
  rw [jointCharpolyCoeff_one]; exact Finset.sum_congr rfl fun i _ ↦ by rw [trace_titsMatrix M i]

/-- Direct off-diagonal coefficient extraction for $q_2(X)$ of the Tits representation (without
requiring a linear order on `B`): for `i ≠ j`, the coefficient of $X_i X_j$ in
`jointCharpolyCoeff (titsMatrix M) 2` is $|B|^2 - 5|B| + 8 - 4 \alpha_{ij}^2$. -/
theorem coeff_jointCharpolyCoeff_two_titsMatrix {B : Type*} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) :
    (jointCharpolyCoeff (titsMatrix M) 2).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
      (Fintype.card B : ℂ) ^ 2 - 5 * (Fintype.card B : ℂ) + 8 - 4 * (titsAlpha M i j : ℂ) ^ 2 := by
  rw [coeff_single_add_single_jointCharpolyCoeff_two (titsMatrix M) hij,
    trace_titsMatrix M i, trace_titsMatrix M j, trace_titsMatrix_mul M i j]; ring

/-- **Corrected Equation (4.1)**: for `[LinearOrder B]`, the second homogeneous coefficient
polynomial of the Tits representation is
$q_2(X) = \frac{1}{2}(|B|-1)(|B|-4) \sum_i X_i^2 +
  \sum_{i < j} (|B|^2 - 5|B| + 8 - 4 \alpha_{ij}^2) X_i X_j$,
correcting the missing factor `4` before $\alpha_{ij}^2$ in the source formula. -/
theorem jointCharpolyCoeff_two_titsMatrix {B : Type*} [Fintype B] [DecidableEq B] [LinearOrder B]
    (M : CoxeterMatrix B) :
    jointCharpolyCoeff (titsMatrix M) 2 =
      ((2 : ℂ)⁻¹ * ((Fintype.card B : ℂ) - 1) * ((Fintype.card B : ℂ) - 4)) •
          (∑ i : B, MvPolynomial.X i ^ 2) +
        ∑ p ∈ Finset.univ.filter (fun p : B × B ↦ p.1 < p.2),
          ((Fintype.card B : ℂ) ^ 2 - 5 * (Fintype.card B : ℂ) + 8 -
            4 * (titsAlpha M p.1 p.2 : ℂ) ^ 2) •
            (MvPolynomial.X p.1 * MvPolynomial.X p.2) := by
  rw [jointCharpolyCoeff_two]
  let g : B → B → MvPolynomial B ℂ := fun i j ↦
    ((titsMatrix M i).trace * (titsMatrix M j).trace - (titsMatrix M i * titsMatrix M j).trace) •
      (MvPolynomial.X i * MvPolynomial.X j)
  have hgsymm : ∀ i j, g i j = g j i := fun i j ↦ by
    simp only [g, mul_comm (titsMatrix M i).trace, Matrix.trace_mul_comm (titsMatrix M i),
      mul_comm (MvPolynomial.X i)]
  change (2 : ℚ)⁻¹ • ∑ i, ∑ j, g i j = _
  rw [TauCeti.sum_symmetric_pairs g hgsymm, smul_add, two_nsmul, ← two_smul ℚ]
  have hcancel (p : MvPolynomial B ℂ) : (2 : ℚ)⁻¹ • (2 : ℚ) • p = p := by rw [smul_smul]; norm_num
  have hq : (2 : ℚ)⁻¹ • ∑ i : B, g i i =
      ((2 : ℂ)⁻¹ * ((Fintype.card B : ℂ) - 1) * ((Fintype.card B : ℂ) - 4)) •
        ∑ i : B, MvPolynomial.X i ^ 2 := by
    rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : titsMatrix M i * titsMatrix M i = 1 := by rw [← sq, titsMatrix_sq M i]
    have hgi : g i i =
        (((Fintype.card B : ℂ) - 1) * ((Fintype.card B : ℂ) - 4)) • MvPolynomial.X i ^ 2 := by
      simp only [g, trace_titsMatrix M i, hsq, Matrix.trace_one, ← sq]; congr 1; ring
    rw [hgi, ← Rat.cast_smul_eq_qsmul ℂ, smul_smul]; congr 1; push_cast; ring
  rw [hq, hcancel]
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : B × B ↦ p.1 < p.2))
    (fun _ ↦ by simp) (fun p ↦ g p.1 p.2)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [g, trace_titsMatrix M p.1, trace_titsMatrix M p.2, trace_titsMatrix_mul M p.1 p.2]
  congr 1; ring

/-- **Disproof of literal Equation (4.1)**: on the rank-`2` Coxeter matrix $A_2$ (`M 0 1 = 3`,
$\alpha_{01} = 1/2$), `jointCharpolyCoeff (titsMatrix M) 2` does not equal the source formula
that replaces $4\alpha_{ij}^2$ by $\alpha_{ij}^2$. -/
theorem exists_coxeterMatrix_jointCharpolyCoeff_two_ne_paper_eq31 :
    ∃ M : CoxeterMatrix (Fin 2),
      jointCharpolyCoeff (titsMatrix M) 2 ≠
        ((2 : ℂ)⁻¹ * ((Fintype.card (Fin 2) : ℂ) - 1) * ((Fintype.card (Fin 2) : ℂ) - 4)) •
            (∑ i : Fin 2, MvPolynomial.X i ^ 2) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2),
            ((Fintype.card (Fin 2) : ℂ) ^ 2 - 5 * (Fintype.card (Fin 2) : ℂ) + 8 -
              (titsAlpha M p.1 p.2 : ℂ) ^ 2) •
              (MvPolynomial.X p.1 * MvPolynomial.X p.2) := by
  refine ⟨CoxeterMatrix.A 2, fun heq ↦ ?_⟩
  let m01 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff m01) heq
  rw [coeff_jointCharpolyCoeff_two_titsMatrix _ (by decide : (0 : Fin 2) ≠ 1)] at hc
  have hA01 : CoxeterMatrix.A 2 0 1 = 3 := by decide
  have hα : titsAlpha (CoxeterMatrix.A 2) 0 1 = 2⁻¹ := by
    rw [titsAlpha_eq_cos_pi_div, hA01]; norm_num [Real.cos_pi_div_three]
  have hfilter : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  rw [hfilter, Finset.sum_singleton] at hc
  have hdiag (k : Fin 2) : (MvPolynomial.X k ^ 2 : MvPolynomial (Fin 2) ℂ).coeff m01 = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    fin_cases k <;> simp [m01, Finsupp.ext_iff, Fin.forall_fin_two]
  have hadd (p q : MvPolynomial (Fin 2) ℂ) : (p + q).coeff m01 = p.coeff m01 + q.coeff m01 := by
    rw [AddMonoidAlgebra.coeff_add]; rfl
  rw [hadd, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum, Fin.sum_univ_two, hdiag 0, hdiag 1,
    add_zero, smul_zero, zero_add] at hc
  simp only [m01, MvPolynomial.coeff_smul, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.coeff_monomial, ↓reduceIte, smul_eq_mul, mul_one, Fintype.card_fin, hα] at hc
  norm_num at hc

end Equation31

section Theorem31

/-- **Theorem 4.1 (same index set)**: two Coxeter matrices on the same finite index set `B` have
equal Tits multivariable characteristic polynomials if and only if they are identical. -/
theorem jointCharpoly_titsMatrix_eq_iff {B : Type*} [Fintype B] [DecidableEq B]
    (M₁ M₂ : CoxeterMatrix B) :
    jointCharpoly (titsMatrix M₁) = jointCharpoly (titsMatrix M₂) ↔ M₁ = M₂ := by
  refine ⟨fun hQ ↦ ?_, fun h ↦ by rw [h]⟩
  ext i j
  by_cases hij : i = j
  · subst hij; rw [M₁.diagonal, M₂.diagonal]
  · have hq2 := jointCharpolyCoeff_eq_of_jointCharpoly_eq hQ 2
    have hc := congrArg (fun p ↦ p.coeff (Finsupp.single i 1 + Finsupp.single j 1)) hq2
    rw [coeff_jointCharpolyCoeff_two_titsMatrix M₁ hij,
      coeff_jointCharpolyCoeff_two_titsMatrix M₂ hij] at hc
    have hsq : (titsAlpha M₁ i j : ℂ) ^ 2 = (titsAlpha M₂ i j : ℂ) ^ 2 :=
      mul_left_cancel₀ (by norm_num) (sub_right_inj.mp hc)
    have hsq_re : titsAlpha M₁ i j ^ 2 = titsAlpha M₂ i j ^ 2 := by exact_mod_cast hsq
    have hnn1 : 0 ≤ titsAlpha M₁ i j := titsAlpha_nonneg_of_ne M₁ hij
    have hnn2 : 0 ≤ titsAlpha M₂ i j := titsAlpha_nonneg_of_ne M₂ hij
    exact (titsAlpha_eq_iff M₁ M₂ hij hij).mp (by nlinarith)

end Theorem31


private lemma titsMatrix_reindex {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂]
    (M : CoxeterMatrix B₁) (σ : B₁ ≃ B₂) (i : B₂) :
    titsMatrix (M.reindex σ) i = (titsMatrix M (σ.symm i)).reindex σ σ := by
  ext r c; simp [titsMatrix_apply, Matrix.reindex_apply, titsAlpha_eq_cos_pi_div, M.reindex_apply]

private noncomputable def mulEquivOfSameMatrix {B W₁ W₂ : Type*} [Group W₁] [Group W₂]
    {M : CoxeterMatrix B} (cs₁ : CoxeterSystem M W₁) (cs₂ : CoxeterSystem M W₂) :
    {φ : W₁ ≃* W₂ // ∀ i : B, φ (cs₁.simple i) = cs₂.simple i} := by
  have h₁ : M.IsLiftable cs₂.simple := fun i j ↦ cs₂.simple_mul_simple_pow i j
  have h₂ : M.IsLiftable cs₁.simple := fun i j ↦ cs₁.simple_mul_simple_pow i j
  let φ₁ : W₁ →* W₂ := cs₁.lift ⟨cs₂.simple, h₁⟩
  let φ₂ : W₂ →* W₁ := cs₂.lift ⟨cs₁.simple, h₂⟩
  have hc₁ : φ₂.comp φ₁ = MonoidHom.id W₁ := cs₁.ext_simple fun i ↦ by simp [φ₁, φ₂]
  have hc₂ : φ₁.comp φ₂ = MonoidHom.id W₂ := cs₂.ext_simple fun i ↦ by simp [φ₁, φ₂]
  exact ⟨⟨⟨φ₁, φ₂, fun x ↦ DFunLike.congr_fun hc₁ x, fun y ↦ DFunLike.congr_fun hc₂ y⟩,
    map_mul φ₁⟩, fun i ↦ cs₁.lift_apply_simple h₁ i⟩

/-- **Theorem 4.1 (arbitrary finite index sets, isomorphism characterization)**: for two finite
Coxeter systems `(W₁, cs₁)` and `(W₂, cs₂)`, their Tits multivariable characteristic polynomials
coincide up to a variable permutation `Option.map σ` if and only if `σ` lifts to a Coxeter
system isomorphism `φ : W₁ ≃* W₂` satisfying `∀ i, φ (cs₁.simple i) = cs₂.simple (σ i)`. -/
theorem exists_rename_jointCharpoly_titsMatrix_eq_iff {B₁ B₂ W₁ W₂ : Type*}
    [Fintype B₁] [Fintype B₂] [DecidableEq B₁] [DecidableEq B₂] [Group W₁] [Group W₂]
    {M₁ : CoxeterMatrix B₁} {M₂ : CoxeterMatrix B₂}
    (cs₁ : CoxeterSystem M₁ W₁) (cs₂ : CoxeterSystem M₂ W₂) :
    (∃ σ : B₁ ≃ B₂,
        MvPolynomial.rename (Option.map σ) (jointCharpoly (titsMatrix M₁)) =
          jointCharpoly (titsMatrix M₂)) ↔
      ∃ (σ : B₁ ≃ B₂) (φ : W₁ ≃* W₂), ∀ i : B₁, φ (cs₁.simple i) = cs₂.simple (σ i) := by
  constructor
  · rintro ⟨σ, hQ⟩
    have hM_eq : M₁.reindex σ = M₂ := by
      refine (jointCharpoly_titsMatrix_eq_iff (M₁.reindex σ) M₂).mp ?_
      have h1 : jointCharpoly (titsMatrix (M₁.reindex σ)) =
          jointCharpoly (fun i ↦ (titsMatrix M₁ (σ.symm i)).reindex σ σ) := by
        congr 1; funext i; exact titsMatrix_reindex M₁ σ i
      rw [h1, jointCharpoly_reindex (fun i ↦ titsMatrix M₁ (σ.symm i)) σ,
        show (fun i ↦ titsMatrix M₁ (σ.symm i)) = (titsMatrix M₁) ∘ σ.symm from rfl,
        ← rename_option_map_jointCharpoly (titsMatrix M₁) σ, hQ]
    subst hM_eq
    obtain ⟨φ, hφ⟩ := mulEquivOfSameMatrix (cs₁.reindex σ) cs₂
    exact ⟨σ, φ, fun i ↦ by simpa using hφ (σ i)⟩
  · rintro ⟨σ, φ, hφ⟩
    have hM_entries : ∀ i j : B₁, M₁ i j = M₂ (σ i) (σ j) := fun i j ↦ by
      rw [← cs₁.orderOf_simple_mul_simple i j, ← cs₂.orderOf_simple_mul_simple (σ i) (σ j),
        ← hφ i, ← hφ j, ← map_mul, φ.orderOf_eq]
    have hM_eq : M₁.reindex σ = M₂ := by
      ext i j; rw [CoxeterMatrix.reindex_apply, hM_entries (σ.symm i) (σ.symm j),
        σ.apply_symm_apply, σ.apply_symm_apply]
    refine ⟨σ, ?_⟩
    rw [rename_option_map_jointCharpoly]
    change jointCharpoly (fun i ↦ titsMatrix M₁ (σ.symm i)) = _
    rw [← jointCharpoly_reindex (fun i ↦ titsMatrix M₁ (σ.symm i)) σ]
    exact congrArg jointCharpoly (funext fun i ↦ by rw [← titsMatrix_reindex M₁ σ i, hM_eq])

/-- **Theorem 4.1 (graded `MvPolynomial ℕ ℂ` embedding across possibly different ranks)**:
if two Coxeter systems indexed by `Fin n` and `Fin k` have identical characteristic polynomials
when embedded into `MvPolynomial ℕ ℂ` via `Option.elim' 0 (fun i ↦ (i : ℕ) + 1)`, then
`n = k`, `M₁` and `M₂` agree under the rank cast, and `(W₁, cs₁) ≃* (W₂, cs₂)`. -/
theorem eq_and_mulEquiv_of_jointCharpoly_nat_eq {n k : ℕ} {W₁ W₂ : Type*}
    [Group W₁] [Group W₂] {M₁ : CoxeterMatrix (Fin n)} {M₂ : CoxeterMatrix (Fin k)}
    (cs₁ : CoxeterSystem M₁ W₁) (cs₂ : CoxeterSystem M₂ W₂)
    (hQ : MvPolynomial.rename (Option.elim' 0 (fun i : Fin n ↦ (i : ℕ) + 1))
        (jointCharpoly (titsMatrix M₁)) =
      MvPolynomial.rename (Option.elim' 0 (fun i : Fin k ↦ (i : ℕ) + 1))
        (jointCharpoly (titsMatrix M₂))) :
    ∃ (h : n = k) (φ : W₁ ≃* W₂),
      h ▸ M₁ = M₂ ∧ ∀ i : Fin n, φ (cs₁.simple i) = cs₂.simple (i.cast h) := by
  have hinj (m : ℕ) : Function.Injective (Option.elim' 0 (fun i : Fin m ↦ (i : ℕ) + 1)) := by
    rintro (_ | i) (_ | j) h <;> simp only [Option.elim'_none, Option.elim'_some] at h
    · rfl
    · omega
    · omega
    · exact congrArg some (Fin.ext (by omega))
  have hdeg (m : ℕ) (M : CoxeterMatrix (Fin m)) :
      (MvPolynomial.rename (Option.elim' 0 (fun i : Fin m ↦ (i : ℕ) + 1))
        (jointCharpoly (titsMatrix M))).degreeOf 0 = m := by
    simpa [Fintype.card_fin] using
      (MvPolynomial.degreeOf_rename_of_injective (hinj m) (p := jointCharpoly (titsMatrix M))
        none).trans (degreeOf_none_jointCharpoly (titsMatrix M))
  have hnk : n = k := by rw [← hdeg n M₁, ← hdeg k M₂, hQ]
  subst hnk
  have hM : M₁ = M₂ :=
    (jointCharpoly_titsMatrix_eq_iff M₁ M₂).mp (MvPolynomial.rename_injective _ (hinj n) hQ)
  subst hM
  obtain ⟨φ, hφ⟩ := mulEquivOfSameMatrix cs₁ cs₂
  exact ⟨rfl, φ, rfl, hφ⟩

/-! ### 3. Section 4.2: Tits hyperplane projections and complex vs. real hyperplane rigidity -/

section TitsHyperplaneProj
variable {B : Type*}

/-- The Tits hyperplane projection $p_i = \frac{1}{2}(I + \rho(g_i))$ onto the hyperplane
$\{v \in \mathbb{C}^B \mid B(e_i, v) = 0\}$. -/
noncomputable def titsHyperplaneProj (M : CoxeterMatrix B) [DecidableEq B] (i : B) :
    Matrix B B ℂ :=
  (2 : ℂ)⁻¹ • (1 + titsMatrix M i)

/-- Definitional expansion of `titsHyperplaneProj`. -/
theorem titsHyperplaneProj_def (M : CoxeterMatrix B) [DecidableEq B] (i : B) :
    titsHyperplaneProj M i = (2 : ℂ)⁻¹ • (1 + titsMatrix M i) := rfl

/-- Each Tits hyperplane projection is idempotent:
`(titsHyperplaneProj M i) ^ 2 = titsHyperplaneProj M i`. -/
theorem titsHyperplaneProj_sq [Fintype B] (M : CoxeterMatrix B) [DecidableEq B] (i : B) :
    titsHyperplaneProj M i ^ 2 = titsHyperplaneProj M i := by
  have hsq : titsMatrix M i * titsMatrix M i = 1 := by rw [← sq, titsMatrix_sq M i]
  rw [titsHyperplaneProj_def, sq, smul_mul_smul, add_mul, mul_add, mul_add,
    Matrix.one_mul, Matrix.mul_one, hsq]
  rw [show (1 : Matrix B B ℂ) + 1 * titsMatrix M i + (titsMatrix M i + 1) =
    (2 : ℂ) • (1 + titsMatrix M i) by rw [Matrix.one_mul, two_smul]; abel, smul_smul]
  norm_num

/-- The `i`-th simple root `Pi.single i 1` lies in the kernel of `titsHyperplaneProj M i`. -/
theorem titsHyperplaneProj_mulVec_single_self [Fintype B] (M : CoxeterMatrix B) [DecidableEq B]
    (i : B) :
    (titsHyperplaneProj M i) *ᵥ Pi.single i (1 : ℂ) = 0 := by
  rw [titsHyperplaneProj_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    titsMatrix_mulVec_single M, titsAlpha_self M i]
  ext r; simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_one]; ring

/-- `titsHyperplaneProj M i` is self-adjoint with respect to the canonical form `titsFormMatrix M`:
`(titsHyperplaneProj M i)ᴴ * titsFormMatrix M = titsFormMatrix M * titsHyperplaneProj M i`. -/
theorem titsFormMatrix_titsHyperplaneProj [Fintype B] (M : CoxeterMatrix B) [DecidableEq B]
    (i : B) :
    (titsHyperplaneProj M i)ᴴ * titsFormMatrix M =
      titsFormMatrix M * titsHyperplaneProj M i := by
  have hinv : (titsMatrix M i)ᴴ * titsFormMatrix M = titsFormMatrix M * titsMatrix M i := by
    calc (titsMatrix M i)ᴴ * titsFormMatrix M
        = ((titsMatrix M i)ᴴ * titsFormMatrix M * titsMatrix M i) * titsMatrix M i := by
          simp only [Matrix.mul_assoc, ← sq, titsMatrix_sq M i, Matrix.mul_one]
      _ = titsFormMatrix M * titsMatrix M i := by
          rw [titsMatrix_conjTranspose_mul_titsFormMatrix_mul_titsMatrix M i]
  have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num
  rw [titsHyperplaneProj_def, Matrix.conjTranspose_smul, h2, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, hinv]

/-- A vector `v : B → ℂ` is fixed by `titsHyperplaneProj M i` if and only if it is orthogonal to
the `i`-th simple root with respect to `titsFormMatrix M`, i.e.,
`(titsFormMatrix M *ᵥ v) i = 0`. -/
theorem titsHyperplaneProj_mulVec_eq_self_iff [Fintype B] (M : CoxeterMatrix B) [DecidableEq B]
    (i : B) (v : B → ℂ) :
    (titsHyperplaneProj M i) *ᵥ v = v ↔ (titsFormMatrix M *ᵥ v) i = 0 := by
  have hdiff (r : B) :
      ((titsMatrix M i) *ᵥ v - v) r = if r = i then -2 * (titsFormMatrix M *ᵥ v) i else 0 := by
    rw [titsMatrix_eq_one_add, Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply,
      titsFormMatrix_apply, ite_mul, one_mul, zero_mul]
    by_cases hri : r = i
    · subst hri; simp only [↓reduceIte,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
    · simp [hri]
  have hproj : (titsHyperplaneProj M i) *ᵥ v = v ↔ (titsMatrix M i) *ᵥ v = v := by
    rw [titsHyperplaneProj_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
    constructor <;> intro h
    · have h2 := congrArg ((2 : ℂ) • ·) h
      rw [smul_smul, show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul] at h2
      rw [eq_sub_of_add_eq' h2, two_smul, add_sub_cancel_right]
    · rw [h, ← two_smul ℂ v, smul_smul, show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul]
  rw [hproj, ← sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by ext r; rw [Pi.zero_apply, hdiff r]; split_ifs <;> simp [h]⟩
  have hi := congrFun h i
  rw [Pi.zero_apply, hdiff i] at hi; simp only [↓reduceIte] at hi
  exact (mul_eq_zero.mp hi).resolve_left (by norm_num)

end TitsHyperplaneProj

section HyperplaneProjection

private lemma trace_eq_rank_of_isIdempotentElem {m K : Type*} [Fintype m] [Field K]
    {P : Matrix m m K} (hP : IsIdempotentElem P) : P.trace = (P.rank : K) := by
  classical
  have hlin : IsIdempotentElem P.mulVecLin := by
    rw [← Matrix.toLin'_apply']
    exact hP.map (Matrix.toLinAlgEquiv' : Matrix m m K ≃ₐ[K] Module.End K (m → K))
  have htr : LinearMap.trace K (m → K) P.mulVecLin = P.trace := by
    rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
  rw [← htr, Matrix.rank]; exact (LinearMap.IsIdempotentElem.isProj_range P.mulVecLin hlin).trace

/-- An orthogonal projection onto a hyperplane in $\mathbb{C}^m$: `P` is a star-projection
(`IsStarProjection P`) whose range in `EuclideanSpace ℂ m` is a coatom of the submodule
lattice. -/
def IsHyperplaneProjection {m : Type*} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ) : Prop :=
  IsStarProjection P ∧ IsCoatom (LinearMap.range P.toEuclideanLin)

/-- Definitional expansion of `IsHyperplaneProjection`. -/
theorem isHyperplaneProjection_def {m : Type*} [Fintype m] [DecidableEq m] (P : Matrix m m ℂ) :
    IsHyperplaneProjection P ↔ IsStarProjection P ∧ IsCoatom (LinearMap.range P.toEuclideanLin) :=
  Iff.rfl

private lemma isCoatom_iff_finrank_add_one {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (S : Submodule K V) :
    IsCoatom S ↔ Module.finrank K S + 1 = Module.finrank K V := by
  constructor
  · intro hS
    obtain ⟨x, hx⟩ : ∃ x : V, x ∉ S := by
      by_contra h; push Not at h; exact hS.1 (eq_top_iff.mpr fun v _ ↦ h v)
    have hsum := Submodule.finrank_add_eq_of_isCompl
      (Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hS hx)
    have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ S.zero_mem)
    rw [finrank_span_singleton hx0] at hsum; exact hsum
  · intro hdim
    refine ⟨fun htop ↦ by rw [htop, finrank_top] at hdim; omega, fun T hST ↦ ?_⟩
    have hle : Module.finrank K T ≤ Module.finrank K V := Submodule.finrank_le T
    have hlt : Module.finrank K S < Module.finrank K T := Submodule.finrank_lt_finrank_of_lt hST
    exact Submodule.eq_top_of_finrank_eq (by omega)

/-- A matrix `P` is a hyperplane orthogonal projection if and only if `P` is an orthogonal
projection (`IsStarProjection P`) and `P.rank + 1 = Fintype.card m`. -/
theorem isHyperplaneProjection_iff_rank_add_one {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix m m ℂ) :
    IsHyperplaneProjection P ↔ IsStarProjection P ∧ P.rank + 1 = Fintype.card m := by
  rw [isHyperplaneProjection_def, isCoatom_iff_finrank_add_one,
    ← rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace]

private lemma rank_add_rank_one_sub_of_isIdempotentElem {m K : Type*} [Fintype m] [DecidableEq m]
    [Field K] [CharZero K] {P : Matrix m m K} (hP : IsIdempotentElem P) :
    P.rank + (1 - P).rank = Fintype.card m := by
  have htr : P.trace + (1 - P).trace = (Fintype.card m : K) := by
    simp [Matrix.trace_sub, Matrix.trace_one]
  rw [trace_eq_rank_of_isIdempotentElem hP, trace_eq_rank_of_isIdempotentElem hP.one_sub,
    ← Nat.cast_add] at htr
  exact Nat.cast_injective htr

/-- A matrix `P` is a hyperplane orthogonal projection if and only if `P` is an orthogonal
projection (`IsStarProjection P`) and its complement `1 - P` has rank `1`. -/
@[simp]
theorem isHyperplaneProjection_iff_one_sub_rank_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix m m ℂ) :
    IsHyperplaneProjection P ↔ IsStarProjection P ∧ (1 - P).rank = 1 := by
  rw [isHyperplaneProjection_iff_rank_add_one]
  refine and_congr_right fun hP ↦ ?_
  have hsum := rank_add_rank_one_sub_of_isIdempotentElem hP.isIdempotentElem; omega

end HyperplaneProjection

/-! ### 4. Literal Theorem 4.2 & Corollary 4.3 Counterexamples on `Fin 3` -/

section Counterexamples

private noncomputable def bargmannVec (i r : Fin 3) : ℂ :=
  if i = 0 then (if r = 0 then 1 else 0)
  else if i = 1 then (if r = 0 then 3 / 5 else if r = 1 then 4 / 5 else 0)
  else (if r = 0 then 3 / 5 else if r = 1 then (12 / 25 : ℂ) * Complex.I else 16 / 25)

private noncomputable def bargmannProjQ : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun i ↦ Matrix.vecMulVec (bargmannVec i) (star (bargmannVec i))

private lemma isStarProjection_vecMulVec_unit {m : Type*} [Fintype m]
    (e : m → ℂ) (he : (∑ r, star (e r) * e r) = 1) :
    IsStarProjection (Matrix.vecMulVec e (star e)) := by
  rw [isStarProjection_iff']
  refine ⟨?_, funext fun a ↦ funext fun b ↦ by
    simp [Matrix.star_apply, Matrix.vecMulVec_apply, mul_comm]⟩
  ext a b; rw [Matrix.mul_apply]; simp only [Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def]
  calc (∑ k : m, e a * starRingEnd ℂ (e k) * (e k * starRingEnd ℂ (e b)))
      = e a * (∑ k : m, starRingEnd ℂ (e k) * e k) * starRingEnd ℂ (e b) := by
        simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = e a * starRingEnd ℂ (e b) := by
        have he' : (∑ k : m, starRingEnd ℂ (e k) * e k) = 1 := he; rw [he', mul_one]

private lemma rank_vecMulVec_unit {m : Type*} [Fintype m]
    (e : m → ℂ) (he : (∑ r, star (e r) * e r) = 1) :
    (Matrix.vecMulVec e (star e)).rank = 1 := by
  have hp := isStarProjection_vecMulVec_unit e he
  have htr : (Matrix.vecMulVec e (star e)).trace = 1 := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    simpa [mul_comm] using he
  simpa using (trace_eq_rank_of_isIdempotentElem hp.isIdempotentElem).symm.trans htr

private lemma bargmannVec_norm_sq (i : Fin 3) :
    (∑ r : Fin 3, star (bargmannVec i r) * bargmannVec i r) = 1 := by
  rw [Fin.sum_univ_three]; fin_cases i
  · norm_num [bargmannVec]
  · norm_num [bargmannVec]
  · simp [bargmannVec, Complex.conj_I]; ring_nf; norm_num [Complex.I_sq]

private lemma bargmannProjQ_linearIndependent : LinearIndependent ℂ bargmannProjQ := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 2) hg
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) hg
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) hg
  simp [Fin.sum_univ_three, bargmannProjQ, Matrix.vecMulVec_apply, bargmannVec,
    Complex.conj_I] at h02 h01 h00
  simp [h02] at h01 h00; simp [h01] at h00; intro i; fin_cases i <;> assumption

private lemma linearIndependent_transpose {ι m R : Type*} [CommRing R]
    {f : ι → Matrix m m R} (hf : LinearIndependent R f) :
    LinearIndependent R (fun i ↦ (f i)ᵀ) :=
  hf.map' (Matrix.transposeLinearEquiv m m R R).toLinearMap
    (Matrix.transposeLinearEquiv m m R R).ker

private lemma linearIndependent_one_sub_of_fin_three
    {q : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ} (hq : LinearIndependent ℂ q)
    (hq_rank : ∀ i, (q i).rank = 1) (hq_id : ∀ i, IsIdempotentElem (q i)) :
    LinearIndependent ℂ (fun i ↦ 1 - q i) := by
  rw [Fintype.linearIndependent_iff] at hq ⊢; intro g hg
  have htr : (∑ i : Fin 3, g i • (1 - q i)).trace = 0 := by rw [hg, Matrix.trace_zero]
  have hqtr (i : Fin 3) : (q i).trace = 1 := by
    rw [trace_eq_rank_of_isIdempotentElem (hq_id i), hq_rank i, Nat.cast_one]
  rw [Matrix.trace_sum] at htr
  simp_rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hqtr,
    smul_eq_mul] at htr
  have hsum_g : ∑ i : Fin 3, g i = 0 := by
    have h2 : (2 : ℂ) * ∑ i : Fin 3, g i = 0 := by
      simpa [Finset.mul_sum, show (3 : ℂ) - 1 = 2 by norm_num, mul_comm] using htr
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcomb : ∑ i : Fin 3, g i • q i = 0 := by
    have h1 : (∑ i : Fin 3, g i) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - ∑ i : Fin 3, g i • q i = 0 := by
      simpa [Finset.sum_smul, smul_sub, Finset.sum_sub_distrib] using hg
    rw [hsum_g, zero_smul, zero_sub, neg_eq_zero] at h1; exact h1
  exact hq g hcomb

private lemma bargmann_trace_ne_transpose :
    (bargmannProjQ 0 * bargmannProjQ 1 * bargmannProjQ 2).trace ≠
      ((bargmannProjQ 0)ᵀ * (bargmannProjQ 1)ᵀ * (bargmannProjQ 2)ᵀ).trace := by
  have hL : (bargmannProjQ 0 * bargmannProjQ 1 * bargmannProjQ 2).trace =
      (81 / 625 : ℂ) + (432 / 3125 : ℂ) * Complex.I := by
    rw [Matrix.trace, Fin.sum_univ_three]
    simp [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, bargmannProjQ,
      Matrix.vecMulVec_apply, bargmannVec, Complex.conj_I, map_ofNat]; ring
  have hR : ((bargmannProjQ 0)ᵀ * (bargmannProjQ 1)ᵀ * (bargmannProjQ 2)ᵀ).trace =
      (81 / 625 : ℂ) - (432 / 3125 : ℂ) * Complex.I := by
    have htr : ((bargmannProjQ 0)ᵀ * (bargmannProjQ 1)ᵀ * (bargmannProjQ 2)ᵀ).trace =
        ((bargmannProjQ 2 * bargmannProjQ 1 * bargmannProjQ 0)ᵀ).trace := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [htr, Matrix.trace_transpose]
    have hsa (i : Fin 3) : (bargmannProjQ i)ᴴ = bargmannProjQ i :=
      (isStarProjection_vecMulVec_unit _ (bargmannVec_norm_sq i)).isSelfAdjoint.star_eq
    have hconj : (bargmannProjQ 2 * bargmannProjQ 1 * bargmannProjQ 0).trace =
        star (bargmannProjQ 0 * bargmannProjQ 1 * bargmannProjQ 2).trace := by
      calc (bargmannProjQ 2 * bargmannProjQ 1 * bargmannProjQ 0).trace
          = ((bargmannProjQ 0 * bargmannProjQ 1 * bargmannProjQ 2)ᴴ).trace := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
              hsa 0, hsa 1, hsa 2]
        _ = star (bargmannProjQ 0 * bargmannProjQ 1 * bargmannProjQ 2).trace := by
            rw [Matrix.trace_conjTranspose, Complex.star_def]
    rw [hconj, hL]
    simp only [Complex.star_def, map_add, map_mul, map_div₀, map_ofNat, Complex.conj_I]; ring
  rw [hL, hR]; intro heq; exact absurd (congrArg Complex.im heq) (by norm_num)

private lemma vecMulVec_unit_mulVec_self {m : Type*} [Fintype m]
    (e : m → ℂ) (he : (∑ r, star (e r) * e r) = 1) :
    Matrix.vecMulVec e (star e) *ᵥ e = e := by
  ext a; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
  calc ∑ j : m, e a * star (e j) * e j
      = e a * ∑ j : m, star (e j) * e j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = e a := by rw [he, mul_one]

private lemma bargmannVec_toLp_linearIndependent :
    LinearIndependent ℂ (fun i : Fin 3 ↦ WithLp.toLp 2 (bargmannVec i)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h2 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x.ofLp 2) hg
  have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x.ofLp 1) hg
  have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x.ofLp 0) hg
  simp [Fin.sum_univ_three, bargmannVec] at h2 h1 h0
  simp [h2] at h1 h0; simp [h1] at h0; intro i; fin_cases i <;> assumption

private lemma star_bargmannVec_toLp_linearIndependent :
    LinearIndependent ℂ (fun i : Fin 3 ↦ WithLp.toLp 2 (star (bargmannVec i))) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 := Fintype.linearIndependent_iff.mp bargmannVec_toLp_linearIndependent
    (fun i ↦ star (g i)) (by
      ext r; have hr := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ star (x.ofLp r)) hg
      simpa [Fin.sum_univ_three] using hr)
  intro i; exact star_eq_zero.mp (h0 i)

private lemma iSup_range_toEuclideanLin_eq_top {Q : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    {v : Fin 3 → Fin 3 → ℂ} (hv_li : LinearIndependent ℂ (fun i ↦ WithLp.toLp 2 (v i)))
    (hv_fix : ∀ i, Q i *ᵥ v i = v i) :
    (⨆ i, LinearMap.range (Q i).toEuclideanLin) = ⊤ := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := ⨆ i, LinearMap.range (Q i).toEuclideanLin
  have hle : Submodule.span ℂ (Set.range fun i ↦ WithLp.toLp 2 (v i)) ≤ S :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ Submodule.mem_iSup_of_mem i
      ⟨WithLp.toLp 2 (v i), by
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        exact congrArg (WithLp.toLp 2) (hv_fix i)⟩)
  have hfin : Module.finrank ℂ S = Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) :=
    le_antisymm (Submodule.finrank_le S) (by
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hv_li, Fintype.card_fin] at h1
      simpa [finrank_euclideanSpace] using h1)
  exact Submodule.eq_top_of_finrank_eq hfin

private lemma range_one_sub_toEuclideanLin_eq_orthogonal {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℂ} (hQ : IsStarProjection Q) :
    LinearMap.range (1 - Q).toEuclideanLin = (LinearMap.range Q.toEuclideanLin)ᗮ := by
  have hQa : Qᴴ = Q := by rw [← Matrix.star_eq_conjTranspose, hQ.isSelfAdjoint.star_eq]
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  ext x; simp only [LinearMap.mem_range, Submodule.mem_orthogonal]
  refine ⟨?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩ _ ⟨w, rfl⟩
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hQa]
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      mul_sub, mul_one, hQQ, sub_self, map_zero, LinearMap.zero_apply, inner_zero_right]
  · have hxQ : ⟪Q.toEuclideanLin (Q.toEuclideanLin x), x⟫_ℂ = 0 := hx _ ⟨Q.toEuclideanLin x, rfl⟩
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hQa] at hxQ
    simp [Matrix.toEuclideanLin, map_sub, inner_self_eq_zero.mp hxQ]

private lemma iInf_orthogonal_eq_bot_of_iSup_eq_top {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {S : ι → Submodule ℂ E} (hsup : (⨆ i, S i) = ⊤) :
    (⨅ i, (S i)ᗮ) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  have hx' : x ∈ (⨆ i, S i)ᗮ := (Submodule.mem_orthogonal _ x).mpr fun u hu ↦ by
    induction hu using Submodule.iSup_induction' with
    | mem i y hy =>
      exact (Submodule.mem_orthogonal (S i) x).mp ((Submodule.mem_iInf _).mp hx i) y hy
    | zero => simp
    | add y z _ _ hy hz => simp [inner_add_left, hy, hz]
  rw [hsup] at hx'; exact (Submodule.mem_orthogonal ⊤ x).mp hx' x Submodule.mem_top

/-- **Disproof of literal Corollary 4.3 (and negative answer to Problem 5.1(c))**:
there exist linearly independent families `q, q' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ` of rank-`1`
orthogonal projections whose ranges span $\mathbb{C}^3$ (`⨆ i, range (q i) = ⊤` and
`⨆ i, range (q' i) = ⊤`, i.e., linearly independent unit range vectors) with
`jointCharpoly q = jointCharpoly q'` that are not simultaneously unitarily similar. -/
theorem exists_rankOneProjections_jointCharpoly_eq_not_areUnitarilySimilarFamily :
    ∃ q q' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i, IsStarProjection (q i) ∧ (q i).rank = 1) ∧
      (∀ i, IsStarProjection (q' i) ∧ (q' i).rank = 1) ∧
      LinearIndependent ℂ q ∧ LinearIndependent ℂ q' ∧
      (⨆ i, LinearMap.range (q i).toEuclideanLin) = ⊤ ∧
      (⨆ i, LinearMap.range (q' i).toEuclideanLin) = ⊤ ∧
      jointCharpoly q = jointCharpoly q' ∧ ¬ AreUnitarilySimilarFamily q q' := by
  let q : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := bargmannProjQ
  let q' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun i ↦ (q i)ᵀ
  have hq : ∀ i, IsStarProjection (q i) ∧ (q i).rank = 1 := fun i ↦
    ⟨isStarProjection_vecMulVec_unit _ (bargmannVec_norm_sq i),
      rank_vecMulVec_unit _ (bargmannVec_norm_sq i)⟩
  have hq' : ∀ i, IsStarProjection (q' i) ∧ (q' i).rank = 1 := by
    intro i; have hsp := (hq i).1
    refine ⟨(isStarProjection_iff').mpr ⟨?_, ?_⟩, ?_⟩
    · rw [← Matrix.transpose_mul, hsp.isIdempotentElem.eq]
    · ext a b
      have hba := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M b a) hsp.isSelfAdjoint.star_eq
      simpa [q', Matrix.star_apply, Matrix.transpose_apply] using hba
    · rw [Matrix.rank_transpose, (hq i).2]
  have hli : LinearIndependent ℂ q := bargmannProjQ_linearIndependent
  have hli' : LinearIndependent ℂ q' := linearIndependent_transpose hli
  have hsup : (⨆ i, LinearMap.range (q i).toEuclideanLin) = ⊤ :=
    iSup_range_toEuclideanLin_eq_top bargmannVec_toLp_linearIndependent
      fun i ↦ vecMulVec_unit_mulVec_self (bargmannVec i) (bargmannVec_norm_sq i)
  have hsup' : (⨆ i, LinearMap.range (q' i).toEuclideanLin) = ⊤ := by
    refine iSup_range_toEuclideanLin_eq_top star_bargmannVec_toLp_linearIndependent fun i ↦ ?_
    have hq'i : q' i = Matrix.vecMulVec (star (bargmannVec i)) (star (star (bargmannVec i))) := by
      dsimp [q', q, bargmannProjQ]; ext a b
      simp [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
    have hni : (∑ r : Fin 3, star (star (bargmannVec i r)) * star (bargmannVec i r)) = 1 := by
      simpa [mul_comm] using bargmannVec_norm_sq i
    rw [hq'i]; exact vecMulVec_unit_mulVec_self (star (bargmannVec i)) hni
  have hQ : jointCharpoly q = jointCharpoly q' := (jointCharpoly_transpose q).symm
  have hnot : ¬ AreUnitarilySimilarFamily q q' := by
    intro hsim; obtain ⟨U, hU, hUq⟩ := (areUnitarilySimilarFamily_def q q').mp hsim
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
    have htr : (q' 0 * q' 1 * q' 2).trace = (q 0 * q 1 * q 2).trace := by
      rw [← hUq 0, ← hUq 1, ← hUq 2]
      have h1 : (U * q 0 * Uᴴ) * (U * q 1 * Uᴴ) * (U * q 2 * Uᴴ) = U * (q 0 * q 1 * q 2) * Uᴴ := by
        calc _ = U * q 0 * (Uᴴ * U) * q 1 * (Uᴴ * U) * q 2 * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (q 0 * q 1 * q 2) * Uᴴ := by simp only [hUU, Matrix.mul_one, Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    exact bargmann_trace_ne_transpose htr.symm
  exact ⟨q, q', hq, hq', hli, hli', hsup, hsup', hQ, hnot⟩

/-- **Disproof of literal Theorem 4.2**: there exist linearly independent families
`p, p' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ` of hyperplane orthogonal projections with
trivial range intersection (`⨅ i, range (p i) = ⊥` and `⨅ i, range (p' i) = ⊥`, i.e., linearly
independent unit normal vectors) and `jointCharpoly p = jointCharpoly p'` that are not
simultaneously unitarily similar. -/
theorem exists_hyperplaneProjections_jointCharpoly_eq_not_areUnitarilySimilarFamily :
    ∃ p p' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i, IsHyperplaneProjection (p i)) ∧
      (∀ i, IsHyperplaneProjection (p' i)) ∧
      LinearIndependent ℂ p ∧ LinearIndependent ℂ p' ∧
      (⨅ i, LinearMap.range (p i).toEuclideanLin) = ⊥ ∧
      (⨅ i, LinearMap.range (p' i).toEuclideanLin) = ⊥ ∧
      jointCharpoly p = jointCharpoly p' ∧ ¬ AreUnitarilySimilarFamily p p' := by
  obtain ⟨q, q', hq, hq', hli, hli', hsup, hsup', hQ, hnot⟩ :=
    exists_rankOneProjections_jointCharpoly_eq_not_areUnitarilySimilarFamily
  let p : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun i ↦ 1 - q i
  let p' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun i ↦ 1 - q' i
  have hp : ∀ i, IsHyperplaneProjection (p i) := fun i ↦
    (isHyperplaneProjection_iff_one_sub_rank_eq_one (p i)).mpr
      ⟨(hq i).1.one_sub, by simpa [p] using (hq i).2⟩
  have hp' : ∀ i, IsHyperplaneProjection (p' i) := fun i ↦
    (isHyperplaneProjection_iff_one_sub_rank_eq_one (p' i)).mpr
      ⟨(hq' i).1.one_sub, by simpa [p'] using (hq' i).2⟩
  have hlip : LinearIndependent ℂ p := linearIndependent_one_sub_of_fin_three
    hli (fun i ↦ (hq i).2) (fun i ↦ (hq i).1.isIdempotentElem)
  have hlip' : LinearIndependent ℂ p' := linearIndependent_one_sub_of_fin_three
    hli' (fun i ↦ (hq' i).2) (fun i ↦ (hq' i).1.isIdempotentElem)
  have hinfp : (⨅ i, LinearMap.range (p i).toEuclideanLin) = ⊥ := by
    simpa only [p, range_one_sub_toEuclideanLin_eq_orthogonal (hq _).1] using
      iInf_orthogonal_eq_bot_of_iSup_eq_top hsup
  have hinfp' : (⨅ i, LinearMap.range (p' i).toEuclideanLin) = ⊥ := by
    simpa only [p', range_one_sub_toEuclideanLin_eq_orthogonal (hq' _).1] using
      iInf_orthogonal_eq_bot_of_iSup_eq_top hsup'
  have hQp : jointCharpoly p = jointCharpoly p' := (jointCharpoly_one_sub_eq_iff q q').mpr hQ
  have hnotp : ¬ AreUnitarilySimilarFamily p p' := by
    intro hsim; obtain ⟨U, hU, hUp⟩ := (areUnitarilySimilarFamily_def p p').mp hsim
    have hUU : U * (1 : Matrix (Fin 3) (Fin 3) ℂ) * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
    refine hnot ((areUnitarilySimilarFamily_def q q').mpr ⟨U, hU, fun i ↦ ?_⟩)
    have hi := hUp i; dsimp [p, p'] at hi
    rw [Matrix.mul_sub, Matrix.sub_mul, hUU] at hi; exact sub_right_inj.mp hi
  exact ⟨p, p', hp, hp', hlip, hlip', hinfp, hinfp', hQp, hnotp⟩

end Counterexamples

/-! ### 5. Sharp Repaired Theorem 4.2 & Corollary 4.3 for Real Symmetric Projections -/

section RealRigidity

private lemma real_entries_of_isStarProjection_isSymm {m : Type*} [Fintype m]
    {Q : Matrix m m ℂ} (hQ : IsStarProjection Q) (hQs : Q.IsSymm) (r c : m) :
    Q r c = ((Q r c).re : ℂ) := by
  have hconj : star (Q r c) = Q r c := by
    calc star (Q r c) = Qᴴ c r := rfl
      _ = Q c r := by rw [← Matrix.star_eq_conjTranspose, hQ.isSelfAdjoint.star_eq]
      _ = Q r c := hQs.apply r c
  have him := congrArg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at him
  exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)

private lemma exists_unit_real_vec_of_rank_one_isSymm {m : Type*} [Fintype m]
    {Q : Matrix m m ℂ} (hQ : IsStarProjection Q) (hQr : Q.rank = 1) (hQs : Q.IsSymm) :
    ∃ v : m → ℝ, (∑ r, (v r) ^ 2) = 1 ∧ Q = Matrix.vecMulVec (fun r ↦ (v r : ℂ))
      (fun c ↦ (v c : ℂ)) := by
  have htr : Q.trace = 1 := by
    rw [trace_eq_rank_of_isIdempotentElem hQ.isIdempotentElem, hQr, Nat.cast_one]
  have hdiag_nonneg (r : m) : 0 ≤ (Q r r).re := by
    have hrr : Q r r = ∑ k : m, (Complex.normSq (Q k r) : ℂ) := by
      have hmul : Q = Qᴴ * Q := by
        rw [← Matrix.star_eq_conjTranspose, hQ.isSelfAdjoint.star_eq, hQ.isIdempotentElem.eq]
      conv_lhs => rw [hmul]; rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hrr, Complex.re_sum]; simp only [Complex.ofReal_re]
    exact Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _
  have htr_re : (∑ r : m, (Q r r).re) = 1 := by
    simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re htr
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : m, 0 < (Q c₀ c₀).re := by
    by_contra h; push Not at h
    have hzero : ∀ r : m, (Q r r).re = 0 := fun r ↦ le_antisymm (h r) (hdiag_nonneg r)
    simp [hzero] at htr_re
  have hQc₀_ne : Q c₀ c₀ ≠ 0 := fun h0 ↦ by simp [h0] at hc₀
  let col0 : m → ℂ := fun r ↦ Q r c₀
  have hcol_mem (c : m) : (fun r ↦ Q r c) ∈ LinearMap.range Q.mulVecLin := by
    classical
    refine ⟨Pi.single c 1, ?_⟩
    ext r; rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  have hspan : LinearMap.range Q.mulVecLin = Submodule.span ℂ {col0} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hQr (hcol_mem c₀) (fun h0 ↦ hQc₀_ne (congrFun h0 c₀))
  have hfactor (r c : m) : Q r c * Q c₀ c₀ = Q r c₀ * Q c₀ c := by
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hcol_mem c)
    have hr := congrFun hμ r; have hc0 := congrFun hμ c₀
    simp only [Pi.smul_apply, smul_eq_mul, col0] at hr hc0
    calc Q r c * Q c₀ c₀ = (μ * Q r c₀) * Q c₀ c₀ := by rw [hr]
      _ = Q r c₀ * (μ * Q c₀ c₀) := by ring
      _ = Q r c₀ * Q c₀ c := by rw [hc0]
  let d : ℝ := Real.sqrt (Q c₀ c₀).re
  have hd_sq : d ^ 2 = (Q c₀ c₀).re := Real.sq_sqrt hc₀.le
  let v : m → ℝ := fun r ↦ (Q r c₀).re / d
  have hval (r c : m) : (Q r c).re = v r * v c := by
    have hf := congrArg Complex.re (hfactor r c)
    have hre := real_entries_of_isStarProjection_isSymm hQ hQs
    rw [hre r c, hre c₀ c₀, hre r c₀, hre c₀ c] at hf
    have hsym : (Q c₀ c).re = (Q c c₀).re := by rw [hQs.apply c c₀]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re, hsym] at hf
    rw [show v r * v c = (Q r c₀).re * (Q c c₀).re / (Q c₀ c₀).re by
      dsimp [v]; rw [div_mul_div_comm, ← sq, hd_sq]]
    exact (eq_div_iff hc₀.ne').mpr hf
  refine ⟨v, (Finset.sum_congr rfl fun r _ ↦ by rw [sq, ← hval r r]).trans htr_re, ?_⟩
  ext r c; rw [Matrix.vecMulVec_apply, real_entries_of_isStarProjection_isSymm hQ hQs r c,
    hval r c, Complex.ofReal_mul]

private lemma linearPencilHomog_eq_mul_diagonal_mul_transpose {ι m : Type*}
    [Fintype ι] [DecidableEq ι] (v : ι → m → ℝ) (z' : ι → ℂ) :
    linearPencilHomog (fun i ↦ Matrix.vecMulVec (fun r ↦ (v i r : ℂ))
        (fun c ↦ (v i c : ℂ))) z' =
      (Matrix.of fun r i ↦ (v i r : ℂ)) * Matrix.diagonal z' *
        (Matrix.of fun r i ↦ (v i r : ℂ))ᵀ := by
  ext r c; rw [linearPencilHomog_apply, Matrix.mul_apply]
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma gram_principalMinor_eq_of_jointCharpoly_eq {ι m : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (v v' : ι → m → ℝ)
    (hQ : jointCharpoly (fun i ↦ Matrix.vecMulVec (fun r ↦ (v i r : ℂ)) (fun c ↦ (v i c : ℂ))) =
      jointCharpoly (fun i ↦ Matrix.vecMulVec (fun r ↦ (v' i r : ℂ))
        (fun c ↦ (v' i c : ℂ)))) :
    let V : Matrix m ι ℂ := Matrix.of fun r i ↦ (v i r : ℂ)
    let V' : Matrix m ι ℂ := Matrix.of fun r i ↦ (v' i r : ℂ)
    ∀ S : Finset ι, (Vᵀ * V).principalMinor S = (V'ᵀ * V').principalMinor S := by
  intro V V'
  let G : Matrix ι ι ℂ := Vᵀ * V
  let G' : Matrix ι ι ℂ := V'ᵀ * V'
  have hdet_r (r : ι → ℂ) (hr : ∀ i, r i = 1 ∨ r i = 2) :
      (Matrix.diagonal r + G).det = (Matrix.diagonal r + G').det := by
    have hr_ne (i : ι) : r i ≠ 0 := by rcases hr i with h | h <;> rw [h] <;> norm_num
    let z' : ι → ℂ := fun i ↦ (r i)⁻¹
    have hdiag_mul (M : Matrix ι ι ℂ) :
        Matrix.diagonal r + M = Matrix.diagonal r * (1 + Matrix.diagonal z' * M) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      have hid : Matrix.diagonal (fun i ↦ r i * z' i) = 1 := by
        ext a b; by_cases hab : a = b
        · subst hab; simp [z', hr_ne]
        · simp [hab]
      rw [hid, Matrix.one_mul]
    have hq_eval := congrArg (MvPolynomial.eval (Option.elim' (1 : ℂ) z')) hQ
    simp only [eval_jointCharpoly, one_smul] at hq_eval
    have hwa (u : ι → m → ℝ) :
        (1 + linearPencilHomog (fun i ↦ Matrix.vecMulVec (fun r ↦ (u i r : ℂ))
          (fun c ↦ (u i c : ℂ))) z').det =
        (1 + Matrix.diagonal z' *
          ((Matrix.of fun r i ↦ (u i r : ℂ))ᵀ * Matrix.of fun r i ↦ (u i r : ℂ))).det := by
      rw [linearPencilHomog_eq_mul_diagonal_mul_transpose u z', Matrix.mul_assoc,
        Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc]
    rw [hdiag_mul G, hdiag_mul G', Matrix.det_mul, Matrix.det_mul, ← hwa v, ← hwa v', hq_eval]
  have hsum_zero : ∀ r : ι → ℂ, (∀ i, r i = 1 ∨ r i = 2) →
      ∑ s : Finset ι, (∏ i ∈ s, r i) * (G.principalMinor sᶜ - G'.principalMinor sᶜ) = 0 := by
    intro r hr; have h1 := hdet_r r hr
    rw [Matrix.det_diagonal_add, Matrix.det_diagonal_add] at h1
    have hsub := sub_eq_zero.mpr h1; rw [← Finset.sum_sub_distrib] at hsub
    convert hsub using 2 with s _; ring
  have hab : ∀ _ : ι, IsRegular ((2 : ℂ) - 1) := fun _ ↦ by norm_num; exact isRegular_one
  have hcoeff := Matrix.forall_coeff_eq_zero_of_sum_prod_eq_zero hab hsum_zero
  intro S; have hc := hcoeff Sᶜ; rw [compl_compl] at hc; exact sub_eq_zero.mp hc

private lemma exists_unitary_conj_of_gram_sign_conj {ι m : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (v v' : ι → m → ℝ) (ε : ι → ℂ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hG : (Matrix.of fun r i ↦ (v' i r : ℂ))ᵀ * (Matrix.of fun r i ↦ (v' i r : ℂ)) =
      Matrix.diagonal ε *
        ((Matrix.of fun r i ↦ (v i r : ℂ))ᵀ * (Matrix.of fun r i ↦ (v i r : ℂ))) *
        Matrix.diagonal ε) :
    ∃ U ∈ unitaryGroup m ℂ, ∀ i,
      U * Matrix.vecMulVec (fun r ↦ (v i r : ℂ)) (fun c ↦ (v i c : ℂ)) * Uᴴ =
        Matrix.vecMulVec (fun r ↦ (v' i r : ℂ)) (fun c ↦ (v' i c : ℂ)) := by
  let w : ι → EuclideanSpace ℂ m := fun i ↦ WithLp.toLp 2 (fun r ↦ ε i * (v i r : ℂ))
  let w' : ι → EuclideanSpace ℂ m := fun i ↦ WithLp.toLp 2 (fun r ↦ (v' i r : ℂ))
  have hε_conj (i : ι) : star (ε i) = ε i := by rcases hε i with h | h <;> rw [h] <;> simp
  have hinner (i j : ι) : ⟪w i, w j⟫_ℂ = ⟪w' i, w' j⟫_ℂ := by
    have hentry' : (∑ r : m, (v' i r : ℂ) * (v' j r : ℂ)) =
        ε i * (∑ r : m, (v i r : ℂ) * (v j r : ℂ)) * ε j := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply,
        Finset.sum_mul, Finset.mul_sum, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.sum_ite_eq, Finset.mem_univ] using congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hG
    simp only [w, w', EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply, star_mul, hε_conj,
      Complex.star_def, Complex.conj_ofReal]
    rw [show (∑ r : m, (v' j r : ℂ) * (v' i r : ℂ)) = ∑ r : m, (v' i r : ℂ) * (v' j r : ℂ) from
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _, hentry', Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  let S := Submodule.span ℂ (Set.range w)
  let S' := Submodule.span ℂ (Set.range w')
  have hnorm_lincomb (f : ι →₀ ℂ) :
      ‖Finsupp.linearCombination ℂ w f‖ ^ 2 = ‖Finsupp.linearCombination ℂ w' f‖ ^ 2 := by
    have h1 : ⟪Finsupp.linearCombination ℂ w f, Finsupp.linearCombination ℂ w f⟫_ℂ =
        ⟪Finsupp.linearCombination ℂ w' f, Finsupp.linearCombination ℂ w' f⟫_ℂ := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg _ <|
        Finset.sum_congr rfl fun j _ ↦ by rw [hinner j i]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg RCLike.re h1
  have hlin_zero (f : ι →₀ ℂ) :
      Finsupp.linearCombination ℂ w f = 0 ↔ Finsupp.linearCombination ℂ w' f = 0 := by
    simpa [sq_eq_zero_iff, norm_eq_zero] using
      (show ‖Finsupp.linearCombination ℂ w f‖ ^ 2 = 0 ↔
        ‖Finsupp.linearCombination ℂ w' f‖ ^ 2 = 0 by rw [hnorm_lincomb])
  have huniq (f₁ f₂ : ι →₀ ℂ)
      (hf : Finsupp.linearCombination ℂ w f₁ = Finsupp.linearCombination ℂ w f₂) :
      Finsupp.linearCombination ℂ w' f₁ = Finsupp.linearCombination ℂ w' f₂ := by
    rw [← sub_eq_zero, ← map_sub] at hf ⊢; exact (hlin_zero (f₁ - f₂)).mp hf
  let rep (x : S) : ι →₀ ℂ := (Finsupp.mem_span_range_iff_exists_finsupp.mp x.2).choose
  have hrep (x : S) : Finsupp.linearCombination ℂ w (rep x) = x :=
    (Finsupp.mem_span_range_iff_exists_finsupp.mp x.2).choose_spec
  let rep' (y : S') : ι →₀ ℂ := (Finsupp.mem_span_range_iff_exists_finsupp.mp y.2).choose
  have hrep' (y : S') : Finsupp.linearCombination ℂ w' (rep' y) = y :=
    (Finsupp.mem_span_range_iff_exists_finsupp.mp y.2).choose_spec
  let toS' (x : S) : S' :=
    ⟨Finsupp.linearCombination ℂ w' (rep x), Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨_, rfl⟩⟩
  let toS (y : S') : S :=
    ⟨Finsupp.linearCombination ℂ w (rep' y), Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨_, rfl⟩⟩
  let e_lin : S ≃ₗ[ℂ] S' :=
    { toFun := toS', invFun := toS
      left_inv := fun x ↦ Subtype.ext <| by
        have h := (hlin_zero (rep' (toS' x) - rep x)).mpr (by rw [map_sub, hrep', sub_self])
        rw [map_sub, sub_eq_zero] at h; exact h.trans (hrep x)
      right_inv := fun y ↦ Subtype.ext <|
        (huniq (rep (toS y)) (rep' y) (hrep (toS y))).trans (hrep' y)
      map_add' := fun x₁ x₂ ↦ Subtype.ext <| by
        simpa [toS', map_add] using
          huniq (rep (x₁ + x₂)) (rep x₁ + rep x₂) (by rw [map_add, hrep, hrep, hrep]; rfl)
      map_smul' := fun c x ↦ Subtype.ext <| by
        simpa [toS', map_smul] using
          huniq (rep (c • x)) (c • rep x) (by rw [map_smul, hrep, hrep]; rfl) }
  have he_norm (x : S) : ‖e_lin x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖Finsupp.linearCombination ℂ w' (rep x)‖ ^ 2 = ‖(x : EuclideanSpace ℂ m)‖ ^ 2
    rw [← hrep x]; exact (hnorm_lincomb (rep x)).symm
  let e_iso : S ≃ₗᵢ[ℂ] S' := { e_lin with norm_map' := he_norm }
  have he_apply (i : ι) :
      (e_iso ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ : EuclideanSpace ℂ m) = w' i := by
    change Finsupp.linearCombination ℂ w' (rep ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩) = w' i
    simpa [Finsupp.linearCombination_single] using huniq _ (Finsupp.single i 1)
      (by rw [Finsupp.linearCombination_single, one_smul, hrep])
  let L : S →ₗᵢ[ℂ] EuclideanSpace ℂ m := S'.subtypeₗᵢ.comp e_iso.toLinearIsometry
  let U_iso : EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ m :=
    LinearIsometryEquiv.ofSurjective L.extend (LinearMap.surjective_of_injective L.extend.injective)
  obtain ⟨U, hU⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective U_iso
  refine ⟨U.val, U.2, fun i ↦ ?_⟩
  have hUw : U_iso (w i) = w' i :=
    (LinearIsometry.extend_apply L ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩).trans (he_apply i)
  have hcol : (U.val *ᵥ fun r ↦ (v i r : ℂ)) = fun r ↦ ε i * (v' i r : ℂ) := by
    have hlin : U_iso (WithLp.toLp 2 (fun r ↦ (v i r : ℂ))) = ε i • w' i := by
      have hUwi' : ε i • U_iso (WithLp.toLp 2 (fun r ↦ (v i r : ℂ))) = w' i := by
        rw [← map_smul]; exact hUw
      rw [← hUwi', smul_smul]; rcases hε i with h | h <;> simp [h]
    ext r; rw [show (U.val *ᵥ fun r ↦ (v i r : ℂ)) = (U_iso (WithLp.toLp 2 _)).ofLp by
      rw [← hU, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply], hlin]; rfl
  have hrow (c : m) : (∑ k : m, (v i k : ℂ) * U.valᴴ k c) = ε i * (v' i c : ℂ) := by
    have hconj := congrArg star (congrFun hcol c)
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Complex.star_def,
      Complex.conj_ofReal, hε_conj] at hconj
    calc (∑ k : m, (v i k : ℂ) * U.valᴴ k c)
        = ∑ k : m, (v i k : ℂ) * starRingEnd ℂ (U.val c k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.conjTranspose_apply, Complex.star_def]
      _ = ε i * (v' i c : ℂ) := by rw [hconj, mul_comm]
  ext a b; rw [Matrix.mul_apply]
  have hinner_sum (x : m) : (U.val * Matrix.vecMulVec (fun r ↦ (v i r : ℂ))
      (fun c ↦ (v i c : ℂ))) a x = (ε i * (v' i a : ℂ)) * (v i x : ℂ) := by
    rw [Matrix.mul_apply]; have hc := congrFun hcol a
    simp only [Matrix.mulVec, dotProduct] at hc; rw [← hc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.vecMulVec_apply]; ring
  simp_rw [hinner_sum]
  calc ∑ x : m, (ε i * (v' i a : ℂ)) * (v i x : ℂ) * U.valᴴ x b
      = (ε i * (v' i a : ℂ)) * ∑ x : m, (v i x : ℂ) * U.valᴴ x b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (ε i * ε i) * ((v' i a : ℂ) * (v' i b : ℂ)) := by rw [hrow b]; ring
    _ = (v' i a : ℂ) * (v' i b : ℂ) := by rcases hε i with h | h <;> simp [h]

/-- **General sharp repaired Corollary 4.3**: any two families `q, q' : ι → Matrix m m ℂ` of
real symmetric rank-`1` orthogonal projections (`IsStarProjection (q i)`, `(q i).rank = 1`,
`(q i).IsSymm`, without needing `LinearIndependent` or `ι = Fin n`) are simultaneously unitarily
similar if and only if `jointCharpoly q = jointCharpoly q'`. -/
theorem areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_rank_one_isSymm_general
    {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m] {q q' : ι → Matrix m m ℂ}
    (hq : ∀ i, IsStarProjection (q i) ∧ (q i).rank = 1 ∧ (q i).IsSymm)
    (hq' : ∀ i, IsStarProjection (q' i) ∧ (q' i).rank = 1 ∧ (q' i).IsSymm) :
    AreUnitarilySimilarFamily q q' ↔ jointCharpoly q = jointCharpoly q' := by
  classical
  refine ⟨jointCharpoly_eq_of_areUnitarilySimilarFamily, fun hQ ↦ ?_⟩
  choose v _ hv_eq using fun i ↦
    exists_unit_real_vec_of_rank_one_isSymm (hq i).1 (hq i).2.1 (hq i).2.2
  choose v' _ hv'_eq using fun i ↦
    exists_unit_real_vec_of_rank_one_isSymm (hq' i).1 (hq' i).2.1 (hq' i).2.2
  have hq_fun : q = fun i ↦ Matrix.vecMulVec (fun r ↦ (v i r : ℂ)) (fun c ↦ (v i c : ℂ)) :=
    funext hv_eq
  have hq'_fun : q' = fun i ↦ Matrix.vecMulVec (fun r ↦ (v' i r : ℂ)) (fun c ↦ (v' i c : ℂ)) :=
    funext hv'_eq
  rw [hq_fun, hq'_fun] at hQ ⊢
  let G : Matrix ι ι ℂ := (Matrix.of fun r i ↦ (v i r : ℂ))ᵀ * Matrix.of fun r i ↦ (v i r : ℂ)
  let G' : Matrix ι ι ℂ :=
    (Matrix.of fun r i ↦ (v' i r : ℂ))ᵀ * Matrix.of fun r i ↦ (v' i r : ℂ)
  have hG_symm : G.IsSymm := Matrix.ext fun i j ↦ by simp [G, Matrix.mul_apply, mul_comm]
  have hG'_symm : G'.IsSymm := Matrix.ext fun i j ↦ by simp [G', Matrix.mul_apply, mul_comm]
  obtain ⟨ε, hε, hG_conj⟩ := hG_symm.exists_diagonal_sign_conj_of_principalMinor_eq hG'_symm
    (gram_principalMinor_eq_of_jointCharpoly_eq v v' hQ)
  exact (areUnitarilySimilarFamily_def _ _).mpr
    (exists_unitary_conj_of_gram_sign_conj v v' ε hε hG_conj)

/-- **Repaired Corollary 4.3**: two families `q, q' : Fin n → Matrix (Fin n) (Fin n) ℂ` of
real symmetric rank-`1` orthogonal projections are simultaneously unitarily similar if and only
if `jointCharpoly q = jointCharpoly q'`. -/
theorem areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_rank_one_isSymm {n : ℕ}
    {q q' : Fin n → Matrix (Fin n) (Fin n) ℂ}
    (hq : ∀ i, IsStarProjection (q i) ∧ (q i).rank = 1)
    (hq' : ∀ i, IsStarProjection (q' i) ∧ (q' i).rank = 1)
    (hqs : ∀ i, (q i).IsSymm) (hq's : ∀ i, (q' i).IsSymm) :
    AreUnitarilySimilarFamily q q' ↔ jointCharpoly q = jointCharpoly q' :=
  areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_rank_one_isSymm_general
    (fun i ↦ ⟨(hq i).1, (hq i).2, hqs i⟩) (fun i ↦ ⟨(hq' i).1, (hq' i).2, hq's i⟩)

/-- **General sharp repaired Theorem 4.2**: any two families `p, p' : ι → Matrix m m ℂ` of
real symmetric hyperplane orthogonal projections (`IsHyperplaneProjection (p i)`, `(p i).IsSymm`)
are simultaneously unitarily similar if and only if `jointCharpoly p = jointCharpoly p'`. -/
theorem areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_isHyperplaneProjection_isSymm_general
    {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m] {p p' : ι → Matrix m m ℂ}
    (hp : ∀ i, IsHyperplaneProjection (p i) ∧ (p i).IsSymm)
    (hp' : ∀ i, IsHyperplaneProjection (p' i) ∧ (p' i).IsSymm) :
    AreUnitarilySimilarFamily p p' ↔ jointCharpoly p = jointCharpoly p' := by
  let q : ι → Matrix m m ℂ := fun i ↦ 1 - p i
  let q' : ι → Matrix m m ℂ := fun i ↦ 1 - p' i
  have hq : ∀ i, IsStarProjection (q i) ∧ (q i).rank = 1 ∧ (q i).IsSymm := fun i ↦ by
    have h := (isHyperplaneProjection_iff_one_sub_rank_eq_one (p i)).mp (hp i).1
    exact ⟨h.1.one_sub, h.2, (isSymm_one (n := m) (α := ℂ)).sub (hp i).2⟩
  have hq' : ∀ i, IsStarProjection (q' i) ∧ (q' i).rank = 1 ∧ (q' i).IsSymm := fun i ↦ by
    have h := (isHyperplaneProjection_iff_one_sub_rank_eq_one (p' i)).mp (hp' i).1
    exact ⟨h.1.one_sub, h.2, (isSymm_one (n := m) (α := ℂ)).sub (hp' i).2⟩
  have hsim_iff : AreUnitarilySimilarFamily p p' ↔ AreUnitarilySimilarFamily q q' := by
    have hUU {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) : U * (1 : Matrix m m ℂ) * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
    rw [areUnitarilySimilarFamily_def, areUnitarilySimilarFamily_def]
    refine ⟨fun ⟨U, hU, hUp⟩ ↦ ⟨U, hU, fun i ↦ ?_⟩, fun ⟨U, hU, hUq⟩ ↦ ⟨U, hU, fun i ↦ ?_⟩⟩
    · dsimp [q, q']; rw [Matrix.mul_sub, Matrix.sub_mul, hUU hU, hUp i]
    · have hi := hUq i; dsimp [q, q'] at hi
      rw [Matrix.mul_sub, Matrix.sub_mul, hUU hU] at hi; exact sub_right_inj.mp hi
  rw [hsim_iff, (jointCharpoly_one_sub_eq_iff p p').symm]
  exact areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_rank_one_isSymm_general hq hq'

/-- **Repaired Theorem 4.2**: two families `p, p' : Fin n → Matrix (Fin n) (Fin n) ℂ` of real
symmetric hyperplane orthogonal projections are simultaneously unitarily similar if and only if
`jointCharpoly p = jointCharpoly p'`. -/
theorem areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_isHyperplaneProjection_isSymm {n : ℕ}
    {p p' : Fin n → Matrix (Fin n) (Fin n) ℂ}
    (hp : ∀ i, IsHyperplaneProjection (p i)) (hp' : ∀ i, IsHyperplaneProjection (p' i))
    (hps : ∀ i, (p i).IsSymm) (hp's : ∀ i, (p' i).IsSymm) :
    AreUnitarilySimilarFamily p p' ↔ jointCharpoly p = jointCharpoly p' :=
  areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_isHyperplaneProjection_isSymm_general
    (fun i ↦ ⟨hp i, hps i⟩) (fun i ↦ ⟨hp' i, hp's i⟩)

end RealRigidity

/-! ### 6. Intended-domain joint non-vacuity witnesses (`Fin 3`) -/

section Witness

private noncomputable def realUnitVecWitness (i r : Fin 3) : ℂ :=
  if i = 0 then (if r = 0 then 1 else 0)
  else if i = 1 then (if r = 0 then 3 / 5 else if r = 1 then 4 / 5 else 0)
  else (if r = 0 then 0 else if r = 1 then 3 / 5 else 4 / 5)

private noncomputable def realRankOneProjWitness : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun i ↦ Matrix.vecMulVec (realUnitVecWitness i) (star (realUnitVecWitness i))

private noncomputable def realHyperplaneProjP : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun i ↦ 1 - realRankOneProjWitness i

private noncomputable def realWitnessU : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a b : Fin 3 ↦
    if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1 else 0

private lemma realUnitVecWitness_norm_sq (i : Fin 3) :
    (∑ r : Fin 3, star (realUnitVecWitness i r) * realUnitVecWitness i r) = 1 := by
  rw [Fin.sum_univ_three]; fin_cases i <;> norm_num [realUnitVecWitness]

private lemma realRankOneProjWitness_linearIndependent :
    LinearIndependent ℂ realRankOneProjWitness := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) hg
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) hg
  have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 2) hg
  simp [Fin.sum_univ_three, realRankOneProjWitness, Matrix.vecMulVec_apply,
    realUnitVecWitness] at h00 h01 h12
  simp [h01] at h00; intro i; fin_cases i <;> assumption

/-- **Intended-domain joint non-vacuity witness for repaired Theorem 4.2 and repaired Corollary
4.3** on `Fin 3`: there exist three linearly independent, pairwise non-commuting real symmetric
rank-`1` projections `q` and hyperplane projections `p = 1 - q`, together with a nontrivial
unitary `U ∉ {1, -1}` conjugating `p` to a distinct family `p'` satisfying all hypotheses of
repaired Theorem 4.2 and repaired Corollary 4.3 simultaneously. -/
theorem realHyperplaneProjWitness :
    ∃ (q q' p p' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (U : Matrix (Fin 3) (Fin 3) ℂ),
      (∀ i, IsStarProjection (q i) ∧ (q i).rank = 1 ∧ (q i).IsSymm) ∧
      (∀ i, IsStarProjection (q' i) ∧ (q' i).rank = 1 ∧ (q' i).IsSymm) ∧
      (∀ i, IsHyperplaneProjection (p i) ∧ (p i).IsSymm) ∧
      (∀ i, IsHyperplaneProjection (p' i) ∧ (p' i).IsSymm) ∧
      LinearIndependent ℂ q ∧ LinearIndependent ℂ p ∧
      p 0 * p 1 ≠ p 1 * p 0 ∧ p 1 * p 2 ≠ p 2 * p 1 ∧ p ≠ p' ∧
      U ∈ unitaryGroup (Fin 3) ℂ ∧ U ≠ 1 ∧ U ≠ -1 ∧
      AreUnitarilySimilarFamily p p' ∧ jointCharpoly p = jointCharpoly p' ∧
      AreUnitarilySimilarFamily q q' ∧ jointCharpoly q = jointCharpoly q' := by
  let q := realRankOneProjWitness
  let p := realHyperplaneProjP
  let U := realWitnessU
  let p' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun i ↦ U * p i * Uᴴ
  let q' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun i ↦ 1 - p' i
  have hU_mem : U ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff]; ext a b : 1; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [U, Matrix.star_apply, realWitnessU]
  have hUU : U * (1 : Matrix (Fin 3) (Fin 3) ℂ) * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU_mem
  have hU_mul : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU_mem
  have hq : ∀ i, IsStarProjection (q i) ∧ (q i).rank = 1 ∧ (q i).IsSymm := fun i ↦ by
    refine ⟨isStarProjection_vecMulVec_unit (realUnitVecWitness i) (realUnitVecWitness_norm_sq i),
      rank_vecMulVec_unit (realUnitVecWitness i) (realUnitVecWitness_norm_sq i), ?_⟩
    ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [q, realRankOneProjWitness, Matrix.vecMulVec_apply, realUnitVecWitness, mul_comm]
  have hp : ∀ i, IsHyperplaneProjection (p i) ∧ (p i).IsSymm := fun i ↦
    ⟨(isHyperplaneProjection_iff_one_sub_rank_eq_one (p i)).mpr
      ⟨(hq i).1.one_sub, by simpa [p, realHyperplaneProjP] using (hq i).2.1⟩,
      (isSymm_one (n := Fin 3) (α := ℂ)).sub (hq i).2.2⟩
  have hq'_conj (i : Fin 3) : q' i = U * q i * Uᴴ := by
    dsimp [q', p', p, realHyperplaneProjP, q]; rw [Matrix.mul_sub, Matrix.sub_mul, hUU]; abel
  have hU_real (a b : Fin 3) : starRingEnd ℂ (U a b) = U a b := by
    fin_cases a <;> fin_cases b <;> simp [U, realWitnessU]
  have hp' : ∀ i, IsHyperplaneProjection (p' i) ∧ (p' i).IsSymm := fun i ↦ by
    have hsp := (hp i).1.1
    have hsp' : IsStarProjection (p' i) := (isStarProjection_iff').mpr ⟨by
      calc (U * p i * Uᴴ) * (U * p i * Uᴴ)
          = U * (p i * (Uᴴ * U) * p i) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * p i * Uᴴ := by rw [hU_mul, Matrix.mul_one, hsp.isIdempotentElem.eq], by
      change (U * p i * Uᴴ)ᴴ = U * p i * Uᴴ
      simp [← Matrix.star_eq_conjTranspose, hsp.isSelfAdjoint.star_eq, Matrix.mul_assoc]⟩
    have hrk' : (p' i).rank + 1 = Fintype.card (Fin 3) := by
      rw [show p' i = U * p i * Uᴴ from rfl,
        rank_mul_eq_left_of_isUnit_det Uᴴ (U * p i)
          (isUnit_iff_exists_inv.mpr ⟨_, (det_of_mem_unitary (Unitary.star_mem hU_mem)).2⟩),
        rank_mul_eq_right_of_isUnit_det U (p i)
          (isUnit_iff_exists_inv.mpr ⟨_, (det_of_mem_unitary hU_mem).2⟩)]
      exact ((isHyperplaneProjection_iff_rank_add_one (p i)).mp (hp i).1).2
    have hsym' : (p' i).IsSymm := by
      ext a b; rw [Matrix.transpose_apply]; change (U * p i * Uᴴ) b a = (U * p i * Uᴴ) a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [hU_real a l, hU_real b k, (hp i).2.apply l k]; ring
    exact ⟨(isHyperplaneProjection_iff_rank_add_one (p' i)).mpr ⟨hsp', hrk'⟩, hsym'⟩
  have hq' : ∀ i, IsStarProjection (q' i) ∧ (q' i).rank = 1 ∧ (q' i).IsSymm := fun i ↦ by
    have h := (isHyperplaneProjection_iff_one_sub_rank_eq_one (p' i)).mp (hp' i).1
    exact ⟨h.1.one_sub, h.2, (isSymm_one (n := Fin 3) (α := ℂ)).sub (hp' i).2⟩
  have hli_p : LinearIndependent ℂ p := linearIndependent_one_sub_of_fin_three
    realRankOneProjWitness_linearIndependent (fun i ↦ (hq i).2.1)
      (fun i ↦ (hq i).1.isIdempotentElem)
  have hnc (i j r c : Fin 3) (h : p i * p j = p j * p i) : (q i * q j) r c = (q j * q i) r c := by
    have hrc := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M r c) h
    simp only [p, realHyperplaneProjP, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.sub_apply] at hrc; linear_combination hrc
  have hnc01 : p 0 * p 1 ≠ p 1 * p 0 := fun h ↦ by
    have h01 := hnc 0 1 0 1 h
    simp [Matrix.mul_apply, Fin.sum_univ_three, q, realRankOneProjWitness,
      Matrix.vecMulVec_apply, realUnitVecWitness] at h01
  have hnc12 : p 1 * p 2 ≠ p 2 * p 1 := fun h ↦ by
    have h02 := hnc 1 2 0 2 h
    simp [Matrix.mul_apply, Fin.sum_univ_three, q, realRankOneProjWitness,
      Matrix.vecMulVec_apply, realUnitVecWitness] at h02
  have hpp'_ne : p ≠ p' := fun h ↦ by
    have h00 := congrArg (fun f : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ ↦ f 0 0 0) h
    simp [p', U, p, realHyperplaneProjP, Matrix.mul_apply, realWitnessU,
      realRankOneProjWitness, Matrix.vecMulVec_apply, realUnitVecWitness] at h00
  have hsim_p : AreUnitarilySimilarFamily p p' :=
    (areUnitarilySimilarFamily_def p p').mpr ⟨U, hU_mem, fun _ ↦ rfl⟩
  have hsim_q : AreUnitarilySimilarFamily q q' :=
    (areUnitarilySimilarFamily_def q q').mpr ⟨U, hU_mem, fun i ↦ (hq'_conj i).symm⟩
  exact ⟨q, q', p, p', U, hq, hq', hp, hp', realRankOneProjWitness_linearIndependent, hli_p,
    hnc01, hnc12, hpp'_ne, hU_mem,
    (fun h ↦ by
      have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
      simp [U, realWitnessU] at h00),
    (fun h ↦ by
      have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
      simp [U, realWitnessU] at h00),
    hsim_p, (areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_isHyperplaneProjection_isSymm
      (fun i ↦ (hp i).1) (fun i ↦ (hp' i).1) (fun i ↦ (hp i).2) (fun i ↦ (hp' i).2)).mp hsim_p,
    hsim_q, (areUnitarilySimilarFamily_iff_jointCharpoly_eq_of_rank_one_isSymm
      (fun i ↦ ⟨(hq i).1, (hq i).2.1⟩) (fun i ↦ ⟨(hq' i).1, (hq' i).2.1⟩)
      (fun i ↦ (hq i).2.2) (fun i ↦ (hq' i).2.2)).mp hsim_q⟩

/-- **Intended-domain Coxeter witness (`A₃` on `Fin 3`)**: the canonical $A_3$ Coxeter system
`cs := (CoxeterMatrix.A 3).toCoxeterSystem` and its permutation reindexing along `Equiv.swap 0 2`
satisfy Tits reflection involutions, `B`-unitarity, corrected Equation (4.1) for `q_2`, and the
isomorphism recovery theorem. -/
theorem coxeterA3Witness :
    let M : CoxeterMatrix (Fin 3) := CoxeterMatrix.A 3
    let cs : CoxeterSystem M M.Group := M.toCoxeterSystem
    let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
    let M' : CoxeterMatrix (Fin 3) := M.reindex σ
    let cs' : CoxeterSystem M' M'.Group := M'.toCoxeterSystem
    (∀ i, titsRepresentation cs (cs.simple i) = titsMatrix M i) ∧
      (∀ w : M.Group, (titsRepresentation cs w)ᴴ * titsFormMatrix M * titsRepresentation cs w =
        titsFormMatrix M) ∧
      (∀ i, titsHyperplaneProj M i ^ 2 = titsHyperplaneProj M i) ∧
      (jointCharpolyCoeff (titsMatrix M) 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 ∧
      (jointCharpolyCoeff (titsMatrix M) 2).coeff (Finsupp.single 0 1 + Finsupp.single 2 1) = 2 ∧
      (∃ φ : M.Group ≃* M'.Group, ∀ i : Fin 3, φ (cs.simple i) = cs'.simple (σ i)) ∧
      MvPolynomial.rename (Option.map σ) (jointCharpoly (titsMatrix M)) =
        jointCharpoly (titsMatrix M') := by
  intro M cs σ M' cs'
  refine ⟨titsRepresentation_simple cs, titsRepresentation_preserves_titsFormMatrix cs,
    titsHyperplaneProj_sq M, ?_, ?_,
    ⟨(M.reindexGroupEquiv σ).symm, fun i ↦ M.reindexGroupEquiv_symm_apply_simple σ i⟩, ?_⟩
  · rw [coeff_jointCharpolyCoeff_two_titsMatrix M (by decide), Fintype.card_fin,
      titsAlpha_eq_cos_pi_div, show M 0 1 = 3 by decide]; norm_num [Real.cos_pi_div_three]
  · rw [coeff_jointCharpolyCoeff_two_titsMatrix M (by decide), Fintype.card_fin,
      titsAlpha_eq_cos_pi_div, show M 0 2 = 2 by decide]; norm_num [Real.cos_pi_div_two]
  · rw [show titsMatrix M' = fun i ↦ (titsMatrix M (σ.symm i)).reindex σ σ from
        funext fun i ↦ titsMatrix_reindex M σ i,
      jointCharpoly_reindex (fun i ↦ titsMatrix M (σ.symm i)) σ,
      show (fun i ↦ titsMatrix M (σ.symm i)) = (titsMatrix M) ∘ σ.symm from rfl,
      rename_option_map_jointCharpoly]

end Witness

end Papers.arxiv_2306_12613
