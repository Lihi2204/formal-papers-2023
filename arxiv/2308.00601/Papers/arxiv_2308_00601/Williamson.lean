module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Kamat, "On Simultaneous Symplectic
   Diagonalization in the sense of Williamson's Theorem", arXiv:2308.00601,
   https://arxiv.org/abs/2308.00601v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Papers.arxiv_2308_00601.Defs
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Geometry.Symplectic.Darboux.Basis
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.Geometry.Symplectic.Hamiltonian.Quadratic
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Symplectic Preliminaries and Positive-Definite Williamson's Theorem (`arXiv:2308.00601` §1–§2)

Formalization of Section 1, the symplectic linear-algebra preliminaries of Section 2, and the
positive-definite case of Williamson's theorem (`arXiv:2308.00601`, L15–196).

## Main declarations

* `Papers.arxiv_2308_00601.matrixSymplecticForm_apply_eq_sum`,
  `Papers.arxiv_2308_00601.matrixSymplecticForm_eq_dotProduct_stdComplexStructure`,
  `Papers.arxiv_2308_00601.complexModule_smul_eq`: standard coordinates on `ℝ^{2n}` and the
  complex module structure induced by an almost complex structure.
* `Papers.arxiv_2308_00601.symplectic_finrank_add_orthogonal`,
  `Papers.arxiv_2308_00601.even_finrank_of_symplectic`,
  `Papers.arxiv_2308_00601.isSymplectic_iff_forall_ne_zero_exists`,
  `Papers.arxiv_2308_00601.isSymplectic_iff_exists_darboux_basis`: symplectic dimension theorem,
  even dimensionality, and symplectic subspace characterizations.
* `Papers.arxiv_2308_00601.re1_matrix_sign_discrepancy`: counterexample witnessing the sign
  difference between `skewEnd` (`-J_{2n} M_A`) and Remark `re1` (`J_{2n} M_A`).
* `Papers.arxiv_2308_00601.complexSymplecticBasis`,
  `Papers.arxiv_2308_00601.isDarboux_complexSymplecticBasis`: complexified symplectic basis on
  `ℂ ⊗[ℝ] V`.
* `Papers.arxiv_2308_00601.complexSkewEnd_eq_baseChange`,
  `Papers.arxiv_2308_00601.complexSymplectic_eq_zero_of_mem_eigenspace`,
  `Papers.arxiv_2308_00601.eigenspace_complexSkewEnd_nonzero_purelyImaginary`,
  `Papers.arxiv_2308_00601.eigenspace_purelyImaginary_real_imag_parts`: `baseChange` bridge
  and Lemmas `lem1`–`lem3`.
* `Papers.arxiv_2308_00601.will_sign_discrepancy`,
  `Papers.arxiv_2308_00601.williamson_posDef`,
  `Papers.arxiv_2308_00601.williamson_posDef_hamEnd`,
  `Papers.arxiv_2308_00601.williamson_posDef_matrix`: positive-definite Williamson theorem with
  sign discrepancy witness, `skewEnd`/`hamEnd` forms, and matrix congruence.
* `Papers.arxiv_2308_00601.williamson_eigenspace_directSum`,
  `Papers.arxiv_2308_00601.hamiltonian_flow_mem_symplecticGroup`: symplectic eigenspace direct
  sum decomposition and quadratic Hamiltonian flow in `Sp(ℝ^{2n})`.

## Source correspondence

* Section 1 (`re1` L21–30, complex structure L41–42) and Section 2 (`back`, L58–196).

## Formalization notes

* `re1_matrix_sign_discrepancy`: Remark `re1` writes `J_{2n} M_A` for the matrix of `F`, whereas
  `A(v, w) = ω(v, F w)` yields `-J_{2n} M_A` (while `J_{2n} M_A` is `hamEnd`).
* `will_sign_discrepancy`: Theorem `will` writes `F x_j = -μ_j y_j`, `F y_j = μ_j x_j` together
  with `ω(x_j, y_j) = 1` and `f(v) = ∑ μ_j (s_j^2 + t_j^2)` (`μ_j > 0`); under
  `A(v, w) = ω(v, F w)`, positivity requires `F x_j = μ_j y_j` and `F y_j = -μ_j x_j` (while
  `-F = hamEnd ω f` satisfies `-F x_j = -μ_j y_j` and `-F y_j = μ_j x_j`).
-/

public section

noncomputable section

open Module TauCeti TauCeti.SymplecticForm
open scoped BigOperators InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2308_00601

/-! ### 1. Standard `ℝ^{2n}` Coordinates, Complex Structures, and Subspace Basics -/

section Basics

/-- Explicit sum formula `∑ i, (x_i y_{n+i} - x_{n+i} y_i)` for `matrixSymplecticForm n`. -/
theorem matrixSymplecticForm_apply_eq_sum (n : ℕ) (x y : Fin n ⊕ Fin n → ℝ) :
    matrixSymplecticForm n x y =
      ∑ i : Fin n, (x (Sum.inl i) * y (Sum.inr i) - x (Sum.inr i) * y (Sum.inl i)) := by
  rw [matrixSymplecticForm_apply, dotProduct, Fintype.sum_sum_type, Matrix.symplecticJ_def]
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
    zero_add, add_zero, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib, Function.comp_apply]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]

/-- Expression of `matrixSymplecticForm n` in terms of the dot product and `stdComplexStructure`. -/
theorem matrixSymplecticForm_eq_dotProduct_stdComplexStructure (n : ℕ)
    (x y : Fin n ⊕ Fin n → ℝ) :
    matrixSymplecticForm n x y = x ⬝ᵥ stdComplexStructure n y := by
  rw [matrixSymplecticForm_apply, stdComplexStructure_apply]

/-- Scalar multiplication by `a + b i` in the complex vector space induced by an almost complex
structure `J` equals `a • v + b • J v`. -/
theorem complexModule_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : AlmostComplexStructure V) (a b : ℝ) (v : V) :
    let _ := J.complexModule
    ((a : ℂ) + (b : ℂ) * Complex.I) • v = a • v + b • J v :=
  (J.complexModule_smul_def ((a : ℂ) + (b : ℂ) * Complex.I) v).trans (by simp)

/-- Action of `a + b i` under the complex module structure induced by `stdComplexStructure n`. -/
theorem stdComplexStructure_complexModule_smul (n : ℕ) (a b : ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    let _ := (stdComplexStructure n).complexModule
    ((a : ℂ) + (b : ℂ) * Complex.I) • v = a • v + b • (Matrix.symplecticJ n *ᵥ v) :=
  (complexModule_smul_eq (stdComplexStructure n) a b v).trans (by simp [stdComplexStructure_apply])

/-- Symplectic dimension theorem: `dim W + dim W^ω = dim V`. -/
theorem symplectic_finrank_add_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (W : Submodule ℝ V) :
    Module.finrank ℝ W + Module.finrank ℝ (ω.orthogonal W) = Module.finrank ℝ V :=
  ω.finrank_add_finrank_orthogonal W

/-- Every finite-dimensional symplectic vector space has even dimension. -/
theorem even_finrank_of_symplectic {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) : Even (Module.finrank ℝ V) := by
  obtain ⟨n, b, -⟩ := ω.exists_isDarbouxBasis
  rw [Module.finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact ⟨n, by ring⟩

/-- A subspace `W` is symplectic iff every nonzero vector in `W` pairs non-trivially with some
vector in `W`. -/
theorem isSymplectic_iff_forall_ne_zero_exists {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : SymplecticForm V) (W : Submodule ℝ V) :
    ω.IsSymplectic W ↔ ∀ x ∈ W, x ≠ 0 → ∃ y ∈ W, ω x y ≠ 0 := by
  rw [ω.isSymplectic_iff_disjoint, Submodule.disjoint_def]
  constructor
  · intro h x hx hx0
    by_contra hnone; push Not at hnone
    exact hx0 (h x hx ((ω.mem_orthogonal_iff').2 hnone))
  · intro h x hx hxorth
    by_contra hx0
    obtain ⟨y, hy, hxy⟩ := h x hx hx0
    exact hxy ((ω.mem_orthogonal_iff').1 hxorth y hy)

/-- A subspace of a finite-dimensional symplectic space is symplectic iff it admits a Darboux
basis for `ω`. -/
theorem isSymplectic_iff_exists_darboux_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (W : Submodule ℝ V) :
    ω.IsSymplectic W ↔
      ∃ (m : ℕ) (b : Basis (Fin m × Fin 2) ℝ W),
        (∀ i j, ω (b (i, 0) : V) (b (j, 0) : V) = 0) ∧
        (∀ i j, ω (b (i, 1) : V) (b (j, 1) : V) = 0) ∧
        (∀ i j, ω (b (i, 0) : V) (b (j, 1) : V) = if i = j then 1 else 0) := by
  constructor
  · intro hW
    obtain ⟨m, b, hb⟩ := (ω.restrict W hW.nondegenerate_restrict).exists_isDarbouxBasis
    exact ⟨m, b, fun i j ↦ hb.apply_fst_fst i j, fun i j ↦ hb.apply_snd_snd i j,
      fun i j ↦ hb.apply_fst_snd i j⟩
  · rintro ⟨m, b, h00, h11, h01⟩
    rw [isSymplectic_iff_forall_ne_zero_exists]
    intro x hx hx0
    have h10 : ∀ i j : Fin m, ω (b (i, 1) : V) (b (j, 0) : V) = if i = j then -1 else 0 := by
      intro i j; rw [← ω.neg_eq, h01 j i]
      split_ifs with h1 h2 h2 <;> [rfl; exact absurd h1.symm h2; exact absurd h2.symm h1; simp]
    let xW : W := ⟨x, hx⟩
    have hcoeff : ∃ p : Fin m × Fin 2, b.repr xW p ≠ 0 := by
      by_contra hzero; push Not at hzero
      have hb0 : b.repr xW = 0 := Finsupp.ext fun p ↦ by simpa using hzero p
      exact hx0 (congrArg Subtype.val (b.repr.injective (hb0.trans (map_zero b.repr).symm)))
    obtain ⟨⟨i, a⟩, hia⟩ := hcoeff
    have hsum : x = ∑ p : Fin m × Fin 2, b.repr xW p • (b p : V) := by
      have h' := congrArg Subtype.val (b.sum_repr xW).symm
      simp only [xW, Submodule.coe_sum, SetLike.val_smul] at h'
      exact h'
    have hpair (z : V) : ω x z = ∑ k : Fin m, (b.repr xW (k, 0) * ω (b (k, 0) : V) z +
        b.repr xW (k, 1) * ω (b (k, 1) : V) z) := by
      conv_lhs => rw [hsum]
      change (ω.toBilinForm (∑ p : Fin m × Fin 2, b.repr xW p • (b p : V))) z = _
      rw [map_sum, LinearMap.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_two, map_smul, map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    fin_cases a <;> dsimp at hia
    · refine ⟨(b (i, 1) : V), (b (i, 1)).2, ?_⟩
      rw [hpair, Finset.sum_eq_single i]
      · have h1 := h01 i i; have h2 := h11 i i; beta_reduce at h1 h2; simp [h1, h2, hia]
      · intro k _ hki
        have h1 := h01 k i; have h2 := h11 k i; beta_reduce at h1 h2
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hki)] at h1
        beta_reduce; rw [h1, h2, mul_zero, mul_zero, add_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    · refine ⟨(b (i, 0) : V), (b (i, 0)).2, ?_⟩
      rw [hpair, Finset.sum_eq_single i]
      · have h1 := h00 i i; have h2 := h10 i i; beta_reduce at h1 h2
        simp [h1, h2, neg_ne_zero.2 hia]
      · intro k _ hki
        have h1 := h00 k i; have h2 := h10 k i; beta_reduce at h1 h2
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hki)] at h2
        beta_reduce; rw [h1, h2, mul_zero, mul_zero, add_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Equivalence between `ω.IsSymplectic W` and existence of an `IsDarbouxBasis` on
`ω.restrict W`. -/
theorem isSymplectic_iff_exists_isDarbouxBasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (W : Submodule ℝ V) :
    ω.IsSymplectic W ↔
      ∃ (m : ℕ) (b : Basis (Fin m × Fin 2) ℝ W)
        (hnd : (ω.toBilinForm.restrict W).Nondegenerate),
        (ω.restrict W hnd).IsDarbouxBasis b := by
  constructor
  · intro hW
    obtain ⟨m, b, hb⟩ := (ω.restrict W hW.nondegenerate_restrict).exists_isDarbouxBasis
    exact ⟨m, b, hW.nondegenerate_restrict, hb⟩
  · rintro ⟨m, b, hnd, _⟩
    exact ω.isSymplectic_iff_nondegenerate_restrict.2 hnd

/-- Remark `re1` sign discrepancy: at `n = 1, M = 1`, `(symplecticJ 1 * 1).mulVecLin` differs from
`skewEnd (matrixSymplecticForm 1) (1 : Matrix _ _ ℝ).toBilin'.toQuadraticMap` (which is
`-(symplecticJ 1 * 1).mulVecLin`). -/
theorem re1_matrix_sign_discrepancy :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    (Matrix.symplecticJ 1 * M).mulVecLin ≠
      skewEnd (matrixSymplecticForm 1) M.toBilin'.toQuadraticMap := by
  intro M h
  have h1 := congr_arg (fun T : Module.End ℝ (Fin 1 ⊕ Fin 1 → ℝ) ↦
    T (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0)) (Sum.inr 0)) h
  rw [skewEnd_toMatrix_eq 1 Matrix.isSymm_one] at h1
  simp only [M, Matrix.mul_one, Matrix.mulVecLin_apply, Matrix.neg_mulVec, Pi.neg_apply,
    Matrix.symplecticJ_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
    zero_add, add_zero, Sum.elim_inr] at h1
  norm_num at h1

/-- Normalized complexified Darboux basis `(u_j, v_j)` of `ℂ ⊗[ℝ] V` induced by a real Darboux
basis `(a_j, b_j)` of `(V, ω)`, where `c = (1 + i) / 2`, `u_j = c • (1 ⊗ a_j + i ⊗ b_j)`, and
`v_j = c • (1 ⊗ a_j - i ⊗ b_j)`. -/
def complexSymplecticBasis {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Basis (Fin n × Fin 2) ℝ V) : Basis (Fin n × Fin 2) ℂ (ℂ ⊗[ℝ] V) :=
  let c : ℂ := (1 + Complex.I) / 2
  let vec : Fin n × Fin 2 → ℂ ⊗[ℝ] V := fun p ↦
    match p.2 with
    | 0 => c • (1 ⊗ₜ[ℝ] b (p.1, 0) + Complex.I ⊗ₜ[ℝ] b (p.1, 1))
    | 1 => c • (1 ⊗ₜ[ℝ] b (p.1, 0) - Complex.I ⊗ₜ[ℝ] b (p.1, 1))
  have hc : c ≠ 0 := fun h ↦ by simpa [c] using congrArg Complex.re h
  Basis.mk (v := vec)
    (by
      rw [linearIndependent_iff]; intro g hg; ext ⟨i, a⟩
      let hbC := b.baseChange ℂ
      have hsum : (Finsupp.linearCombination ℂ vec) g =
          ∑ j : Fin n, ((c * (g (j, 0) + g (j, 1))) • hbC (j, 0) +
            (c * Complex.I * (g (j, 0) - g (j, 1))) • hbC (j, 1)) := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.sum_univ_two]
        have hj0 : hbC (j, 0) = 1 ⊗ₜ[ℝ] b (j, 0) := b.baseChange_apply ℂ (j, 0)
        have hj1 : hbC (j, 1) = 1 ⊗ₜ[ℝ] b (j, 1) := b.baseChange_apply ℂ (j, 1)
        have hI : Complex.I ⊗ₜ[ℝ] b (j, 1) = Complex.I • (1 ⊗ₜ[ℝ] b (j, 1)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        simp only [vec, Fin.isValue, hI, hj0, hj1]; module
      rw [hg] at hsum
      have hlin := Fintype.linearIndependent_iff.1 hbC.linearIndependent
        (fun p : Fin n × Fin 2 ↦ if p.2 = 0 then c * (g (p.1, 0) + g (p.1, 1))
          else c * Complex.I * (g (p.1, 0) - g (p.1, 1)))
        (by rw [Fintype.sum_prod_type]; simpa [Fin.sum_univ_two] using hsum.symm)
      have hA : g (i, 0) + g (i, 1) = 0 :=
        (mul_eq_zero.1 (by simpa using hlin (i, 0))).resolve_left hc
      have hB : g (i, 0) - g (i, 1) = 0 := (mul_eq_zero.1
        (by simpa using hlin (i, 1))).resolve_left (mul_ne_zero hc Complex.I_ne_zero)
      have hg0 : g (i, 0) = 0 :=
        (mul_eq_zero.1 (by linear_combination hA + hB : (2 : ℂ) * g (i, 0) = 0)).resolve_left
          (by norm_num)
      have hg1 : g (i, 1) = 0 := by linear_combination hA - hg0
      fin_cases a <;> simp [hg0, hg1])
    (by
      intro x _
      suffices htop : (⊤ : Submodule ℂ (ℂ ⊗[ℝ] V)) ≤ Submodule.span ℂ (Set.range vec) from
        htop Submodule.mem_top
      rw [← (b.baseChange ℂ).span_eq, Submodule.span_le]
      rintro _ ⟨⟨j, a⟩, rfl⟩
      have hv0 : vec (j, 0) ∈ Submodule.span ℂ (Set.range vec) :=
        Submodule.subset_span ⟨(j, 0), rfl⟩
      have hv1 : vec (j, 1) ∈ Submodule.span ℂ (Set.range vec) :=
        Submodule.subset_span ⟨(j, 1), rfl⟩
      have h0_rhs : vec (j, 0) + vec (j, 1) = (2 * c) • (b.baseChange ℂ) (j, 0) := by
        apply TauCeti.complexification_ext <;> simp [vec, Basis.baseChange_apply, c] <;> module
      have h1_rhs : vec (j, 0) - vec (j, 1) = (2 * c * Complex.I) • (b.baseChange ℂ) (j, 1) := by
        apply TauCeti.complexification_ext <;> simp [vec, Basis.baseChange_apply, c] <;> module
      have h0_eq : (b.baseChange ℂ) (j, 0) = (2 * c)⁻¹ • (vec (j, 0) + vec (j, 1)) := by
        rw [h0_rhs, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc), one_smul]
      have h1_eq : (b.baseChange ℂ) (j, 1) =
          (2 * c * Complex.I)⁻¹ • (vec (j, 0) - vec (j, 1)) := by
        have h2cI : 2 * c * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hc) Complex.I_ne_zero
        rw [h1_rhs, smul_smul, inv_mul_cancel₀ h2cI, one_smul]
      fin_cases a
      · exact h0_eq ▸ Submodule.smul_mem _ _ (Submodule.add_mem _ hv0 hv1)
      · exact h1_eq ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ hv0 hv1))

@[simp]
theorem complexSymplecticBasis_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Basis (Fin n × Fin 2) ℝ V) (i : Fin n) :
    complexSymplecticBasis b (i, 0) =
      ((1 + Complex.I) / 2 : ℂ) • (1 ⊗ₜ[ℝ] b (i, 0) + Complex.I ⊗ₜ[ℝ] b (i, 1)) := by
  rw [complexSymplecticBasis, Basis.coe_mk]

@[simp]
theorem complexSymplecticBasis_one {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Basis (Fin n × Fin 2) ℝ V) (i : Fin n) :
    complexSymplecticBasis b (i, 1) =
      ((1 + Complex.I) / 2 : ℂ) • (1 ⊗ₜ[ℝ] b (i, 0) - Complex.I ⊗ₜ[ℝ] b (i, 1)) := by
  rw [complexSymplecticBasis, Basis.coe_mk]

/-- The complexified Darboux basis satisfies the complex symplectic orthogonality and
normalization relations `ω_ℂ(u_i, u_j) = 0`, `ω_ℂ(v_i, v_j) = 0`, and `ω_ℂ(u_i, v_j) = δ_{ij}`. -/
theorem isDarboux_complexSymplecticBasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : SymplecticForm V} {n : ℕ} {b : Basis (Fin n × Fin 2) ℝ V} (hb : ω.IsDarbouxBasis b) :
    (∀ i j, complexSymplectic ω (complexSymplecticBasis b (i, 0))
        (complexSymplecticBasis b (j, 0)) = 0) ∧
      (∀ i j, complexSymplectic ω (complexSymplecticBasis b (i, 1))
        (complexSymplecticBasis b (j, 1)) = 0) ∧
      (∀ i j, complexSymplectic ω (complexSymplecticBasis b (i, 0))
        (complexSymplecticBasis b (j, 1)) = if i = j then 1 else 0) := by
  have h10 : ∀ i j, ω (b (i, 1)) (b (j, 0)) = if i = j then -1 else 0 := hb.apply_snd_fst
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [complexSymplecticBasis_zero, map_smul, LinearMap.smul_apply, smul_eq_mul,
      map_add, LinearMap.add_apply, complexSymplectic_tmul, hb.apply_fst_fst, hb.apply_snd_snd,
      hb.apply_fst_snd, h10]; split_ifs <;> simp
  · simp only [complexSymplecticBasis_one, map_smul, LinearMap.smul_apply, smul_eq_mul,
      map_sub, LinearMap.sub_apply, complexSymplectic_tmul, hb.apply_fst_fst, hb.apply_snd_snd,
      hb.apply_fst_snd, h10]; split_ifs <;> simp
  · simp only [complexSymplecticBasis_zero, complexSymplecticBasis_one, map_smul,
      LinearMap.smul_apply, smul_eq_mul, map_add, map_sub, LinearMap.add_apply,
      complexSymplectic_tmul, hb.apply_fst_fst, hb.apply_snd_snd, hb.apply_fst_snd, h10]
    split_ifs
    · simp only [Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_zero]
      ring_nf; simp [Complex.I_sq]
    · simp

/-- Reindexing a Darboux basis by a permutation of pair indices preserves Darboux property. -/
theorem isDarbouxBasis_reindex_perm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : SymplecticForm V} {m n : ℕ} {b : Basis (Fin m × Fin 2) ℝ V}
    (hb : ω.IsDarbouxBasis b) (σ : Fin m ≃ Fin n) :
    ω.IsDarbouxBasis (b.reindex (σ.prodCongr (Equiv.refl (Fin 2)))) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp [Basis.reindex_apply, hb.apply_fst_fst, hb.apply_snd_snd, hb.apply_fst_snd]

/-- Every Darboux basis of `(Fin n ⊕ Fin n → ℝ, matrixSymplecticForm n)` arises as the columns
of a symplectic matrix `S ∈ Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem exists_symplecticGroup_of_isDarbouxBasis (n : ℕ)
    {b : Basis (Fin n × Fin 2) ℝ (Fin n ⊕ Fin n → ℝ)}
    (hb : (matrixSymplecticForm n).IsDarbouxBasis b) :
    ∃ S ∈ Matrix.symplecticGroup (Fin n) ℝ,
      ∀ q p : Fin n → ℝ,
        S *ᵥ Sum.elim q p = (∑ j, q j • b (j, 0)) + ∑ j, p j • b (j, 1) := by
  let bSum : Basis (Fin n ⊕ Fin n) ℝ (Fin n ⊕ Fin n → ℝ) := b.reindex (darbouxSumEquiv n).symm
  let stdB := Pi.basisFun ℝ (Fin n ⊕ Fin n)
  let e : (Fin n ⊕ Fin n → ℝ) ≃ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) := stdB.equiv bSum (Equiv.refl _)
  let S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := LinearMap.toMatrix stdB stdB e.toLinearMap
  let T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    LinearMap.toMatrix stdB stdB e.symm.toLinearMap
  have hS : IsUnit S := ⟨⟨S, T,
    by rw [← LinearMap.toMatrix_comp stdB stdB stdB,
        show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id by ext x; simp,
        LinearMap.toMatrix_id],
    by rw [← LinearMap.toMatrix_comp stdB stdB stdB,
        show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id by ext x; simp,
        LinearMap.toMatrix_id]⟩, rfl⟩
  have heq : ∀ x, matrixLinearEquiv S hS x = e x := fun x ↦ by
    rw [matrixLinearEquiv_apply]
    change S.mulVecLin x = e.toLinearMap x
    refine LinearMap.congr_fun (stdB.ext fun j ↦ ?_) x; ext i
    rw [Matrix.mulVecLin_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
    change S i j = (e (Pi.single j 1)) i; dsimp [S]; rw [LinearMap.toMatrix_apply]; simp [stdB]
  have hbEq : ((stdB.map (matrixLinearEquiv S hS)).reindex (darbouxSumEquiv n)) = b := by
    apply Basis.eq_of_apply_eq; rintro ⟨j, a⟩
    rw [Basis.reindex_apply, Basis.map_apply, heq]
    fin_cases a <;> simp [e, bSum, Basis.reindex_apply]
  refine ⟨S, (mem_symplecticGroup_iff_isDarbouxBasis_cols n S hS).2 (hbEq ▸ hb), fun q p ↦ ?_⟩
  have hdecomp : Sum.elim q p =
      (∑ j, q j • stdB (Sum.inl j)) + ∑ j, p j • stdB (Sum.inr j) := by
    ext (i | i) <;> simp [stdB, Pi.basisFun_apply, Pi.single_apply, Finset.sum_apply]
  rw [← matrixLinearEquiv_apply S hS, heq, hdecomp, map_add, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> simp [e, bSum, Basis.reindex_apply]

/-- Two symmetric matrices whose quadratic forms agree everywhere are equal. -/
theorem eq_of_symm_toQuadraticMap_eq {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hQ : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  classical
  have hQ' : A.toBilin'.toQuadraticMap = B.toBilin'.toQuadraticMap := by
    ext x; simpa [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply'] using hQ x
  have hsymm : ∀ (M : Matrix ι ι ℝ), M.IsSymm → ∀ x y : ι → ℝ,
      assocForm M.toBilin'.toQuadraticMap x y = x ⬝ᵥ (M *ᵥ y) := fun M hM x y ↦ by
    have hMs : M.toBilin'.IsSymm := LinearMap.BilinForm.isSymm_def.2 fun u v ↦ by
      rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct_comm, hM.eq]
    rw [assocForm_apply, show M.toBilin'.toQuadraticMap (x + y) =
        M.toBilin' x x + M.toBilin' x y + M.toBilin' y x + M.toBilin' y y by
      simp [LinearMap.BilinMap.toQuadraticMap_apply]; ring, hMs.eq y x]
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']; ring
  ext i j
  have hij := congrArg (fun F : LinearMap.BilinForm ℝ (ι → ℝ) ↦
    F (Pi.single i 1) (Pi.single j 1)) (congrArg assocForm hQ')
  rw [hsymm A hA, hsymm B hB] at hij
  simpa [Matrix.mulVec_single_one, dotProduct_single_one] using hij

end Basics

/-! ### 2. Positive-Definite Williamson's Theorem (`lem1`–`lem3`, `will`, Eq. 1, Flows) -/

section PositiveDefinite

/-- Bridge identifying `complexSkewEnd ω f` with `(skewEnd ω f).baseChange ℂ`. -/
theorem complexSkewEnd_eq_baseChange {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V) :
    complexSkewEnd ω f = (skewEnd ω f).baseChange ℂ := by
  refine LinearMap.ext fun v ↦ ?_
  induction v using TensorProduct.inductionOn with
  | tmul c x => simp [complexSkewEnd_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma realPart_complexSkewEnd {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (v : ℂ ⊗[ℝ] V) :
    TauCeti.realPart V (complexSkewEnd ω f v) = skewEnd ω f (TauCeti.realPart V v) := by
  rw [complexSkewEnd_eq_baseChange, TauCeti.realPart_baseChange]

private lemma imaginaryPart_complexSkewEnd {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (v : ℂ ⊗[ℝ] V) :
    TauCeti.imaginaryPart V (complexSkewEnd ω f v) =
      skewEnd ω f (TauCeti.imaginaryPart V v) := by
  rw [complexSkewEnd_eq_baseChange, TauCeti.imaginaryPart_baseChange]

/-- Lemma `lem1`: eigenvectors of `complexSkewEnd ω f` for eigenvalues `μ, ν` with `μ + ν ≠ 0`
are `ω_ℂ`-orthogonal. -/
theorem complexSymplectic_eq_zero_of_mem_eigenspace {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ω : SymplecticForm V} {f : QuadraticForm ℝ V} {μ ν : ℂ}
    {v w : ℂ ⊗[ℝ] V} (hv : v ∈ Module.End.eigenspace (complexSkewEnd ω f) μ)
    (hw : w ∈ Module.End.eigenspace (complexSkewEnd ω f) ν) (hsum : μ + ν ≠ 0) :
    complexSymplectic ω v w = 0 := by
  rw [Module.End.mem_eigenspace_iff] at hv hw
  have h0 : (μ + ν) * complexSymplectic ω v w = 0 := by
    calc (μ + ν) * complexSymplectic ω v w
        = complexSymplectic ω (μ • v) w + complexSymplectic ω v (ν • w) := by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      _ = complexSymplectic ω (complexSkewEnd ω f v) w +
            complexSymplectic ω v (complexSkewEnd ω f w) := by rw [hv, hw]
      _ = 0 := by rw [complexSymplectic_complexSkewEnd_left, neg_add_cancel]
  exact (mul_eq_zero.1 h0).resolve_left hsum

/-- Lemma `lem2`: when `f` is positive-definite, every eigenvalue of `complexSkewEnd ω f` is
nonzero and purely imaginary. -/
theorem eigenspace_complexSkewEnd_nonzero_purelyImaginary {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V} {f : QuadraticForm ℝ V}
    (hf : f.PosDef) {μ : ℂ} {v : ℂ ⊗[ℝ] V} (hv0 : v ≠ 0)
    (hv : v ∈ Module.End.eigenspace (complexSkewEnd ω f) μ) : μ ≠ 0 ∧ μ.re = 0 := by
  have hμ0 : μ ≠ 0 := by
    intro h0; subst h0
    rw [Module.End.mem_eigenspace_iff, zero_smul] at hv
    have hre : skewEnd ω f (TauCeti.realPart V v) = 0 := by
      rw [← realPart_complexSkewEnd ω f, hv, map_zero]
    have him : skewEnd ω f (TauCeti.imaginaryPart V v) = 0 := by
      rw [← imaginaryPart_complexSkewEnd ω f, hv, map_zero]
    have hker : LinearMap.ker (skewEnd ω f) = ⊥ := by
      rw [ker_skewEnd]; exact QuadraticMap.Anisotropic.radical_eq_bot hf.anisotropic
    have hx0 : TauCeti.realPart V v = 0 :=
      (Submodule.mem_bot ℝ).1 (hker ▸ LinearMap.mem_ker.2 hre)
    have hy0 : TauCeti.imaginaryPart V v = 0 :=
      (Submodule.mem_bot ℝ).1 (hker ▸ LinearMap.mem_ker.2 him)
    exact hv0 (TauCeti.complexification_ext (hx0.trans (map_zero _).symm)
      (hy0.trans (map_zero _).symm))
  refine ⟨hμ0, ?_⟩
  by_contra hre
  have hconj : TauCeti.tmulConj V v ∈ Module.End.eigenspace (complexSkewEnd ω f) (star μ) := by
    rw [complexSkewEnd_eq_baseChange] at hv ⊢
    exact tmulConj_mem_eigenspace (skewEnd ω f) hv
  have hsum : star μ + μ ≠ 0 := by
    intro h; apply hre
    have h1 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at h1
    linarith
  have horth := complexSymplectic_eq_zero_of_mem_eigenspace hconj hv hsum
  have hFv : complexSkewEnd ω f v = μ • v := (Module.End.mem_eigenspace_iff).1 hv
  have hA : complexAssoc f (TauCeti.tmulConj V v) v = 0 := by
    rw [← complexSymplectic_apply_complexSkewEnd, hFv, map_smul, smul_eq_mul, horth, mul_zero]
  let x := TauCeti.realPart V v
  let y := TauCeti.imaginaryPart V v
  have hA' : complexAssoc f (1 ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] y)
      (1 ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) = 0 := by
    rw [← TauCeti.tmulConj_eq_one_tmul_sub_I_tmul,
      TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart]
    exact hA
  rw [complexAssoc_one_tmul_sub_I_tmul] at hA'
  have hfx0 : f x + f y = 0 := Complex.ofReal_eq_zero.1 hA'
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hv0 (TauCeti.complexification_ext (hboth.1.trans (map_zero _).symm)
      (hboth.2.trans (map_zero _).symm))
  rcases hxy with hx0 | hy0
  · linarith [hf x hx0, hf.nonneg y]
  · linarith [hf.nonneg x, hf y hy0]

/-- Lemma `lem3`: for an eigenvector `v = 1 ⊗ x + i ⊗ y` of `complexSkewEnd ω f` with
eigenvalue `i μ` (`μ > 0`), `skewEnd ω f x = -μ • y`, `skewEnd ω f y = μ • x`,
`f x + f y = -2 μ ω(x, y)`, and if `f` is positive-definite then `ω(x, y) < 0`. -/
theorem eigenspace_purelyImaginary_real_imag_parts {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ω : SymplecticForm V} {f : QuadraticForm ℝ V} {μ : ℝ}
    {v : ℂ ⊗[ℝ] V} (hv : v ∈ Module.End.eigenspace (complexSkewEnd ω f) (Complex.I * (μ : ℂ))) :
    let x := TauCeti.realPart V v
    let y := TauCeti.imaginaryPart V v
    skewEnd ω f x = -μ • y ∧ skewEnd ω f y = μ • x ∧
      f x + f y = -2 * μ * ω x y ∧
      (f.PosDef → 0 < μ → v ≠ 0 → ω x y < 0) := by
  intro x y
  have hFv : complexSkewEnd ω f v = (Complex.I * (μ : ℂ)) • v :=
    (Module.End.mem_eigenspace_iff).1 hv
  have hx : skewEnd ω f x = -μ • y := by
    have hre := congrArg (TauCeti.realPart V) hFv
    rw [realPart_complexSkewEnd, TauCeti.realPart_smul] at hre
    simpa [x, y] using hre
  have hy : skewEnd ω f y = μ • x := by
    have him := congrArg (TauCeti.imaginaryPart V) hFv
    rw [imaginaryPart_complexSkewEnd, TauCeti.imaginaryPart_smul] at him
    simpa [x, y] using him
  have hsum : f x + f y = -2 * μ * ω x y := by
    have hL : complexAssoc f (1 ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] y)
        (1 ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) = ((f x + f y : ℝ) : ℂ) :=
      complexAssoc_one_tmul_sub_I_tmul f x y
    have hv' : 1 ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y = v :=
      TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart V v
    have hR : complexAssoc f (1 ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] y)
        (1 ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) = ((-2 * μ * ω x y : ℝ) : ℂ) := by
      rw [hv', ← complexSymplectic_apply_complexSkewEnd, hFv, map_smul, smul_eq_mul, ← hv',
        complexSymplectic_one_tmul_sub_I_tmul]
      push_cast
      linear_combination (2 * (μ : ℂ) * (ω x y : ℂ)) * Complex.I_sq
    exact Complex.ofReal_injective (hL.symm.trans hR)
  refine ⟨hx, hy, hsum, fun hf hμ hv0 ↦ ?_⟩
  have hpos : 0 < f x + f y := by
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := fun h ↦ hv0 (TauCeti.complexification_ext
        (hx0.trans (map_zero _).symm) (h.trans (map_zero _).symm))
      linarith [hf.nonneg x, hf y hy0]
    · linarith [hf x hx0, hf.nonneg y]
  nlinarith

/-- Sign discrepancy for Theorem `will`: on `n = 1` with `matrixSymplecticForm 1`, there is no
Darboux basis `b` and `μ > 0` satisfying both `skewEnd ω f (b (0, 0)) = -μ • b (0, 1)` and
`f (b (0, 0)) = μ`. -/
theorem will_sign_discrepancy :
    let ω := matrixSymplecticForm 1
    let f : QuadraticForm ℝ (Fin 1 ⊕ Fin 1 → ℝ) :=
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).toBilin'.toQuadraticMap
    ¬ ∃ (b : Basis (Fin 1 × Fin 2) ℝ (Fin 1 ⊕ Fin 1 → ℝ)) (μ : ℝ),
        ω.IsDarbouxBasis b ∧ 0 < μ ∧
          skewEnd ω f (b (0, 0)) = -μ • b (0, 1) ∧ f (b (0, 0)) = μ := by
  intro ω f ⟨b, μ, hb, hμ, hF, hf⟩
  have h1 : f (b (0, 0)) = -μ := by
    calc f (b (0, 0)) = assocForm f (b (0, 0)) (b (0, 0)) := (assocForm_self f _).symm
      _ = ω (b (0, 0)) (skewEnd ω f (b (0, 0))) := (apply_skewEnd ω f _ _).symm
      _ = ω (b (0, 0)) (-μ • b (0, 1)) := by rw [hF]
      _ = -μ * ω (b (0, 0)) (b (0, 1)) := by
          change ω.toBilinForm (b (0, 0)) (-μ • b (0, 1)) = _; simp
      _ = -μ := by rw [hb.apply_fst_snd 0 0]; simp
  linarith

private lemma williamson_posDef_aux : ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V},
    Module.finrank ℝ V = d → f.PosDef →
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (μ : Fin n → ℝ),
      ω.IsDarbouxBasis b ∧ (∀ j, 0 < μ j) ∧
      (∀ j, skewEnd ω f (b (j, 0)) = μ j • b (j, 1) ∧
        skewEnd ω f (b (j, 1)) = -(μ j) • b (j, 0)) ∧
      (∀ v, f v = ∑ j, μ j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ω f hd hf
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · have : Subsingleton V := (Module.finrank_zero_iff).1 hd
      refine ⟨0, Basis.empty V, Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
        fun j ↦ j.elim0, fun j ↦ j.elim0, fun v ↦ by simp [Subsingleton.elim v 0]⟩
    · have : Nontrivial V := Module.finrank_pos_iff.1 (hd ▸ hdpos)
      have : Nontrivial (ℂ ⊗[ℝ] V) := by
        obtain ⟨x, hx⟩ := exists_ne (0 : V)
        exact ⟨⟨1 ⊗ₜ[ℝ] x, 0, fun h ↦ hx (by simpa using congrArg (TauCeti.realPart V) h)⟩⟩
      obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (complexSkewEnd ω f)
      obtain ⟨v, hvmem, hv0⟩ := hlam.exists_hasEigenvector
      obtain ⟨hlam0, hre⟩ := eigenspace_complexSkewEnd_nonzero_purelyImaginary hf hv0 hvmem
      have him0 : lam.im ≠ 0 := fun him ↦ hlam0 (Complex.ext hre him)
      have hex : ∃ (μ₁ : ℝ) (w : ℂ ⊗[ℝ] V), 0 < μ₁ ∧ w ≠ 0 ∧
          w ∈ Module.End.eigenspace (complexSkewEnd ω f) (Complex.I * (μ₁ : ℂ)) := by
        rcases lt_or_gt_of_ne him0 with him | him
        · refine ⟨-lam.im, TauCeti.tmulConj V v, neg_pos.2 him, ?_, ?_⟩
          · intro h0
            have := congrArg (TauCeti.tmulConj V) h0
            rw [TauCeti.tmulConj_tmulConj, map_zero] at this; exact hv0 this
          · have hstar : star lam = Complex.I * ((-lam.im : ℝ) : ℂ) := by
              apply Complex.ext <;> simp [hre]
            rw [complexSkewEnd_eq_baseChange] at hvmem ⊢
            exact hstar ▸ tmulConj_mem_eigenspace (skewEnd ω f) hvmem
        · have hlam_eq : lam = Complex.I * (lam.im : ℂ) := by apply Complex.ext <;> simp [hre]
          exact ⟨lam.im, v, him, hv0, hlam_eq ▸ hvmem⟩
      obtain ⟨μ₁, w, hμ₁, hw0, hwmem⟩ := hex
      obtain ⟨hxF, hyF, _, hωxy⟩ := eigenspace_purelyImaginary_real_imag_parts hwmem
      have hωlt := hωxy hf hμ₁ hw0
      let x := TauCeti.realPart V w
      let y := TauCeti.imaginaryPart V w
      let c : ℝ := Real.sqrt (-ω x y)⁻¹
      have hcsq : c * c * (-ω x y) = 1 := by
        rw [Real.mul_self_sqrt (inv_nonneg.2 (neg_nonneg.2 hωlt.le))]
        exact inv_mul_cancel₀ (neg_ne_zero.2 hωlt.ne)
      let x₁ : V := c • y
      let y₁ : V := c • x
      have hx₁y₁ : ω x₁ y₁ = 1 := by
        have hneg : ω y x = -ω x y := (ω.neg_eq x y).symm
        have hbil : ω (c • y) (c • x) = c * c * ω y x := by
          change ω.toBilinForm (c • y) (c • x) = _; simp [mul_assoc]
        rw [show x₁ = c • y from rfl, show y₁ = c • x from rfl, hbil, hneg, hcsq]
      have hx₁F : skewEnd ω f x₁ = μ₁ • y₁ := by
        change skewEnd ω f (c • y) = μ₁ • (c • x)
        rw [map_smul, hyF, smul_smul, smul_smul, mul_comm]
      have hy₁F : skewEnd ω f y₁ = -μ₁ • x₁ := by
        change skewEnd ω f (c • x) = -μ₁ • (c • y)
        rw [map_smul, hxF, smul_smul, smul_smul, mul_comm]
      let W : Submodule ℝ V := Submodule.span ℝ ({x₁, y₁} : Set V)
      have hW : ω.IsSymplectic W := isSymplectic_span_pair ω (by simp [hx₁y₁])
      have hW_inv : ∀ z ∈ W, skewEnd ω f z ∈ W := by
        intro z hz; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
        rw [map_add, LinearMap.map_smul _ a x₁, LinearMap.map_smul _ b y₁, hx₁F, hy₁F]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      have hO_inv : ∀ z ∈ ω.orthogonal W, skewEnd ω f z ∈ ω.orthogonal W :=
        mapsTo_orthogonal_of_skewAdjoint ω (skewEnd_mem_skewAdjoint ω f) hW_inv
      have hOdim : Module.finrank ℝ (ω.orthogonal W) = d - 2 := by
        have hWdim : Module.finrank ℝ W = 2 := by
          rw [Module.finrank_eq_card_basis (darbouxBasisSpanPair ω hx₁y₁),
            Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        have := ω.finrank_add_finrank_orthogonal W; omega
      have hfO : (f.restrict (ω.orthogonal W)).PosDef :=
        fun z hz ↦ hf (z : V) (fun h ↦ hz (Subtype.ext h))
      have hndO : (ω.toBilinForm.restrict (ω.orthogonal W)).Nondegenerate :=
        ω.nondegenerate_restrict_orthogonal_of_isCompl hW.isCompl
      obtain ⟨k, bO, μO, hbO, hμO_pos, hFO, hfO_eq⟩ :=
        ih (d - 2) (by omega) (ω.restrict (ω.orthogonal W) hndO) hOdim hfO
      let bW := darbouxBasisSpanPair ω hx₁y₁
      let b := joinDarbouxBasis ω hW bW bO
      let μ : Fin (1 + k) → ℝ := Fin.addCases (fun _ ↦ μ₁) μO
      refine ⟨1 + k, b, μ, isDarbouxBasis_joinDarbouxBasis ω hW
          (isDarbouxBasis_darbouxBasisSpanPair ω hx₁y₁) hbO, ?_, ?_, fun v ↦ ?_⟩
      · refine Fin.addCases (fun _ ↦ by simpa [μ] using hμ₁) (fun j ↦ by simpa [μ] using hμO_pos j)
      · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
        · obtain rfl : i = 0 := Fin.eq_zero i
          have hj0 : b (Fin.castAdd k 0, 0) = x₁ := by
            dsimp [b, bW]; rw [joinDarbouxBasis_castAdd, darbouxBasisSpanPair_zero]
          have hj1 : b (Fin.castAdd k 0, 1) = y₁ := by
            dsimp [b, bW]; rw [joinDarbouxBasis_castAdd, darbouxBasisSpanPair_one]
          rw [hj0, hj1]; exact ⟨hx₁F, hy₁F⟩
        · simp only [b, joinDarbouxBasis_natAdd, μ, Fin.addCases_right]
          have h0 := congrArg Subtype.val (hFO j).1
          have h1 := congrArg Subtype.val (hFO j).2
          rw [skewEnd_restrict_apply ω f hndO hO_inv] at h0 h1; exact ⟨h0, h1⟩
      · let w' : V := b.repr v (Fin.castAdd k 0, 0) • x₁ + b.repr v (Fin.castAdd k 0, 1) • y₁
        let zO : ω.orthogonal W := ∑ j : Fin k,
          (b.repr v (Fin.natAdd 1 j, 0) • bO (j, 0) + b.repr v (Fin.natAdd 1 j, 1) • bO (j, 1))
        have hw_mem : w' ∈ W := Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        have hv_eq : v = w' + (zO : V) := by
          conv_lhs => rw [(b.sum_repr v).symm]
          rw [Fintype.sum_prod_type, Fin.sum_univ_add, Fin.sum_univ_one]
          simp only [Fin.sum_univ_two, Fin.isValue, b, joinDarbouxBasis_castAdd,
            joinDarbouxBasis_natAdd, bW, zO, Submodule.coe_sum, Submodule.coe_add,
            SetLike.val_smul]
          rw [darbouxBasisSpanPair_zero, darbouxBasisSpanPair_one]
        have hfw : f w' = μ₁ * (b.repr v (Fin.castAdd k 0, 0) ^ 2 +
            b.repr v (Fin.castAdd k 0, 1) ^ 2) := by
          have hFw : skewEnd ω f w' = (b.repr v (Fin.castAdd k 0, 0) * μ₁) • y₁ -
              (b.repr v (Fin.castAdd k 0, 1) * μ₁) • x₁ := by
            simp only [w', map_add, map_smul]; rw [hx₁F, hy₁F]; module
          have hyx : ω y₁ x₁ = -1 := by rw [← ω.neg_eq, hx₁y₁]
          have hxx' : ω.toBilinForm x₁ x₁ = 0 := ω.self_eq_zero x₁
          have hyy' : ω.toBilinForm y₁ y₁ = 0 := ω.self_eq_zero y₁
          have hxy' : ω.toBilinForm x₁ y₁ = 1 := hx₁y₁
          have hyx' : ω.toBilinForm y₁ x₁ = -1 := hyx
          rw [← assocForm_self f w', ← apply_skewEnd ω f, hFw]
          change ω.toBilinForm (b.repr v (Fin.castAdd k 0, 0) • x₁ +
              b.repr v (Fin.castAdd k 0, 1) • y₁) ((b.repr v (Fin.castAdd k 0, 0) * μ₁) • y₁ -
              (b.repr v (Fin.castAdd k 0, 1) * μ₁) • x₁) = _
          simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
            LinearMap.smul_apply, smul_eq_mul, hxx', hyy', hxy', hyx']; ring
        have hz_repr : ∀ j a, bO.repr zO (j, a) = b.repr v (Fin.natAdd 1 j, a) := by
          intro j a
          rw [← Basis.equivFun_apply, map_sum, Finset.sum_apply]
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply]
          rw [Finset.sum_eq_single j]
          · fin_cases a <;> simp
          · intro k' _ hk'; fin_cases a <;> simp [hk']
          · exact fun hj ↦ absurd (Finset.mem_univ j) hj
        have hfz : f (zO : V) = ∑ j : Fin k, μO j * (b.repr v (Fin.natAdd 1 j, 0) ^ 2 +
            b.repr v (Fin.natAdd 1 j, 1) ^ 2) := by
          simpa [QuadraticMap.restrict_apply, hz_repr] using hfO_eq zO
        conv_lhs => rw [hv_eq, apply_add_of_mem_orthogonal ω f hW_inv hw_mem zO.2, hfw, hfz]
        rw [Fin.sum_univ_add, Fin.sum_univ_one]; simp [μ]

/-- Positive-definite Williamson theorem (repaired `skewEnd` sign convention): for a positive
definite quadratic form `f` on a finite-dimensional symplectic space `(V, ω)`, there exists a
Darboux basis `b` and positive symplectic eigenvalues `μ` such that `F (b (j, 0)) = μ_j b (j, 1)`,
`F (b (j, 1)) = -μ_j b (j, 0)`, and `f v = ∑ j, μ_j (s_j^2 + t_j^2)`. -/
theorem williamson_posDef {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {f : QuadraticForm ℝ V} (hf : f.PosDef) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (μ : Fin n → ℝ),
      ω.IsDarbouxBasis b ∧ (∀ j, 0 < μ j) ∧
      (∀ j, skewEnd ω f (b (j, 0)) = μ j • b (j, 1) ∧
        skewEnd ω f (b (j, 1)) = -(μ j) • b (j, 0)) ∧
      (∀ v, f v = ∑ j, μ j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) :=
  williamson_posDef_aux (Module.finrank ℝ V) ω rfl hf

/-- Positive-definite Williamson theorem in the `hamEnd = -skewEnd` convention (`F x_j = -μ_j y_j`,
`F y_j = μ_j x_j`), matching Remark `re1` and Theorem `will`. -/
theorem williamson_posDef_hamEnd {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {f : QuadraticForm ℝ V} (hf : f.PosDef) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (μ : Fin n → ℝ),
      ω.IsDarbouxBasis b ∧ (∀ j, 0 < μ j) ∧
      (∀ j, hamEnd ω f (b (j, 0)) = -(μ j) • b (j, 1) ∧
        hamEnd ω f (b (j, 1)) = μ j • b (j, 0)) ∧
      (∀ v, f v = ∑ j, μ j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2)) := by
  obtain ⟨n, b, μ, hb, hμ, hF, hf_eq⟩ := williamson_posDef ω hf
  refine ⟨n, b, μ, hb, hμ, fun j ↦ ?_, hf_eq⟩
  rw [hamEnd_eq_neg_skewEnd]; simp [hF j]

/-- Matrix congruence form of positive-definite Williamson's theorem: for any positive-definite
real `2n × 2n` matrix `M`, there exist `S ∈ Sp(ℝ^{2n})` and `μ : Fin n → ℝ` (`μ > 0`) such that
`Sᵀ * M * S = williamsonDiag μ`. -/
theorem williamson_posDef_matrix (n : ℕ) {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) :
    ∃ S ∈ Matrix.symplecticGroup (Fin n) ℝ, ∃ μ : Fin n → ℝ,
      (∀ j, 0 < μ j) ∧ Sᵀ * M * S = Matrix.williamsonDiag μ := by
  let f : QuadraticForm ℝ (Fin n ⊕ Fin n → ℝ) := M.toBilin'.toQuadraticMap
  have hf : f.PosDef := fun x hx ↦ by
    change M.toBilin' x x > 0; rw [Matrix.toBilin'_apply']; exact hM.dotProduct_mulVec_pos hx
  obtain ⟨m, b₀, μ₀, hb₀, hμ₀, _, hf_eq₀⟩ := williamson_posDef (matrixSymplecticForm n) hf
  have hm : m = n := by
    have hcard := Module.finrank_eq_card_basis b₀
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hcard; omega
  let σ : Fin m ≃ Fin n := finCongr hm
  let b := b₀.reindex (σ.prodCongr (Equiv.refl (Fin 2)))
  let μ' : Fin n → ℝ := μ₀ ∘ σ.symm
  have hf_eq : ∀ v, f v = ∑ j, μ' j * (b.repr v (j, 0) ^ 2 + b.repr v (j, 1) ^ 2) := fun v ↦ by
    rw [hf_eq₀ v, ← Equiv.sum_comp σ.symm
      (fun i ↦ μ₀ i * (b₀.repr v (i, 0) ^ 2 + b₀.repr v (i, 1) ^ 2))]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [b, μ']
  have hb : (matrixSymplecticForm n).IsDarbouxBasis b := isDarbouxBasis_reindex_perm hb₀ σ
  obtain ⟨S, hS, hS_eq⟩ := exists_symplecticGroup_of_isDarbouxBasis n hb
  refine ⟨S, hS, μ', fun j ↦ hμ₀ (σ.symm j), ?_⟩
  have hsymm_lhs : (Sᵀ * M * S).IsSymm := by
    change (Sᵀ * M * S)ᵀ = Sᵀ * M * S
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hM.isHermitian.isSymm.eq, Matrix.mul_assoc]
  refine eq_of_symm_toQuadraticMap_eq hsymm_lhs (by
    change (Matrix.williamsonDiag μ')ᵀ = Matrix.williamsonDiag μ'; simp [Matrix.williamsonDiag_def])
    fun x ↦ ?_
  let q : Fin n → ℝ := fun i ↦ x (Sum.inl i)
  let p : Fin n → ℝ := fun i ↦ x (Sum.inr i)
  have hx_eq : x = Sum.elim q p := by ext (i | i) <;> rfl
  have hlhs : x ⬝ᵥ ((Sᵀ * M * S) *ᵥ x) = f (S *ᵥ x) := by
    calc x ⬝ᵥ ((Sᵀ * M * S) *ᵥ x)
        = x ⬝ᵥ (Sᵀ *ᵥ (M *ᵥ (S *ᵥ x))) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (S *ᵥ x) ⬝ᵥ (M *ᵥ (S *ᵥ x)) := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = f (S *ᵥ x) := by simp [f, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']
  have hSx : S *ᵥ x = ∑ p' : Fin n × Fin 2, (if p'.2 = 0 then q p'.1 else p p'.1) • b p' := by
    rw [hx_eq, hS_eq, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Finset.sum_add_distrib]
  have hrepr : ∀ (j : Fin n) (a : Fin 2), b.repr (S *ᵥ x) (j, a) = if a = 0 then q j else p j :=
    fun j a ↦ by
      rw [← Basis.equivFun_apply, hSx, map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply, Basis.repr_self,
        Finsupp.single_apply]
      rw [Finset.sum_eq_single (j, a)]
      · simp
      · rintro ⟨k, a'⟩ _ hka; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hka), mul_zero]
      · exact fun hj ↦ absurd (Finset.mem_univ (j, a)) hj
  have hrhs : x ⬝ᵥ (Matrix.williamsonDiag μ' *ᵥ x) = ∑ j, μ' j * (q j ^ 2 + p j ^ 2) := by
    rw [hx_eq, Matrix.williamsonDiag_def, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.mulVec_diagonal, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, hrhs, hf_eq (S *ᵥ x)]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [hrepr j 0, hrepr j 1]; simp

/-- The symplectic eigenspace `B_{iμ} = E_{iμ}(F_ℂ) ⊔ E_{-iμ}(F_ℂ)` for frequency `μ : ℝ`. -/
def symplecticEigenspace {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (μ : ℝ) : Submodule ℂ (ℂ ⊗[ℝ] V) :=
  Module.End.eigenspace (complexSkewEnd ω f) (Complex.I * (μ : ℂ)) ⊔
    Module.End.eigenspace (complexSkewEnd ω f) (-(Complex.I * (μ : ℂ)))

theorem symplecticEigenspace_def {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (μ : ℝ) :
    symplecticEigenspace ω f μ =
      Module.End.eigenspace (complexSkewEnd ω f) (Complex.I * (μ : ℂ)) ⊔
        Module.End.eigenspace (complexSkewEnd ω f) (-(Complex.I * (μ : ℂ))) := by
  rw [symplecticEigenspace]

/-- The set of distinct positive symplectic eigenvalues of `skewEnd ω f`. -/
def symplecticEigenvalueSet {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) (f : QuadraticForm ℝ V) : Set ℝ :=
  {μ : ℝ | 0 < μ ∧ Module.End.HasEigenvalue (complexSkewEnd ω f) (Complex.I * (μ : ℂ))}

@[simp]
theorem mem_symplecticEigenvalueSet_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (μ : ℝ) :
    μ ∈ symplecticEigenvalueSet ω f ↔
      0 < μ ∧ Module.End.HasEigenvalue (complexSkewEnd ω f) (Complex.I * (μ : ℂ)) := by
  rw [symplecticEigenvalueSet]; rfl

/-- Equation (1): for a positive-definite quadratic form `f`, `V^ℂ` decomposes as the internal
direct sum of the symplectic eigenspaces `B_{iμ}` over the distinct positive symplectic
eigenvalues `μ`, and `complexSymplectic ω` restricts nondegenerately to each `B_{iμ}`. -/
theorem williamson_eigenspace_directSum {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V} (hf : f.PosDef) :
    DirectSum.IsInternal
        (fun μ : symplecticEigenvalueSet ω f ↦ symplecticEigenspace ω f μ.1) ∧
      ∀ μ : symplecticEigenvalueSet ω f,
        ((complexSymplectic ω).restrict (symplecticEigenspace ω f μ.1)).Nondegenerate := by
  have hpos_sum_ne : ∀ (a b : ℝ) (σ₁ σ₂ : ℂ), 0 < a → 0 < b → a ≠ b →
      (σ₁ = Complex.I * (a : ℂ) ∨ σ₁ = -(Complex.I * (a : ℂ))) →
      (σ₂ = Complex.I * (b : ℂ) ∨ σ₂ = -(Complex.I * (b : ℂ))) → σ₁ + σ₂ ≠ 0 := by
    intro a b σ₁ σ₂ ha hb hab h1 h2 hadd
    have him := congrArg Complex.im hadd
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp at him <;>
      exact hab (by linarith)
  have hindep :
      iSupIndep (fun μ : symplecticEigenvalueSet ω f ↦ symplecticEigenspace ω f μ.1) := by
    let fPair : symplecticEigenvalueSet ω f → Set ℂ := fun μ ↦
      {Complex.I * (μ.1 : ℂ), -(Complex.I * (μ.1 : ℂ))}
    have hdisj : Set.PairwiseDisjoint Set.univ fPair := by
      intro μ _ ν _ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz hw
      simp only [fPair, Set.mem_insert_iff, Set.mem_singleton_iff] at hz hw
      have hw' : -z = Complex.I * (ν.1 : ℂ) ∨ -z = -(Complex.I * (ν.1 : ℂ)) := by
        rcases hw with rfl | rfl <;> simp
      exact hpos_sum_ne μ.1 ν.1 z (-z) μ.2.1 ν.2.1 (fun h ↦ hne (Subtype.ext h)) hz hw'
        (add_neg_cancel z)
    intro μ
    have hdisj_union : Disjoint (fPair μ)
        (⋃ ν : symplecticEigenvalueSet ω f, ⋃ (_ : ν ≠ μ), fPair ν) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun ν hν ↦ hdisj (Set.mem_univ μ) (Set.mem_univ ν) hν.symm
    have hbi := (Module.End.eigenspaces_iSupIndep (complexSkewEnd ω f)).disjoint_biSup_biSup
      hdisj_union
    have hleft : symplecticEigenspace ω f μ.1 ≤
        ⨆ σ ∈ fPair μ, Module.End.eigenspace (complexSkewEnd ω f) σ := by
      rw [symplecticEigenspace_def]
      exact sup_le (le_biSup _ (Set.mem_insert _ _))
        (le_biSup _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hright : (⨆ ν, ⨆ (_ : ν ≠ μ), symplecticEigenspace ω f ν.1) ≤
        ⨆ σ ∈ (⋃ ν, ⋃ (_ : ν ≠ μ), fPair ν), Module.End.eigenspace (complexSkewEnd ω f) σ := by
      refine iSup_le fun ν ↦ iSup_le fun hν ↦ ?_; rw [symplecticEigenspace_def]
      exact sup_le (le_biSup _ (Set.mem_iUnion₂.2 ⟨ν, hν, Set.mem_insert _ _⟩))
        (le_biSup _ (Set.mem_iUnion₂.2 ⟨ν, hν, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩))
    exact hbi.mono hleft hright
  obtain ⟨n, b, μ, _, hμpos, hF, _⟩ := williamson_posDef ω hf
  have hbasis_mem : ∀ j : Fin n, (μ j) ∈ symplecticEigenvalueSet ω f ∧
      (1 ⊗ₜ[ℝ] b (j, 0) : ℂ ⊗[ℝ] V) ∈ symplecticEigenspace ω f (μ j) ∧
      (1 ⊗ₜ[ℝ] b (j, 1) : ℂ ⊗[ℝ] V) ∈ symplecticEigenspace ω f (μ j) := fun j ↦ by
    let uminus : ℂ ⊗[ℝ] V := 1 ⊗ₜ[ℝ] b (j, 0) - Complex.I ⊗ₜ[ℝ] b (j, 1)
    let uplus : ℂ ⊗[ℝ] V := 1 ⊗ₜ[ℝ] b (j, 0) + Complex.I ⊗ₜ[ℝ] b (j, 1)
    have hminus_ne : uminus ≠ 0 := fun h0 ↦ b.ne_zero (j, 0) <| by
      simpa [uminus] using congrArg (TauCeti.realPart V) h0
    have hminus_mem : uminus ∈ Module.End.eigenspace (complexSkewEnd ω f)
        (Complex.I * ((μ j : ℝ) : ℂ)) := by
      rw [Module.End.mem_eigenspace_iff]
      apply TauCeti.complexification_ext <;> simp [uminus, hF j]
    have hplus_mem : uplus ∈ Module.End.eigenspace (complexSkewEnd ω f)
        (-(Complex.I * ((μ j : ℝ) : ℂ))) := by
      rw [Module.End.mem_eigenspace_iff]
      apply TauCeti.complexification_ext <;> simp [uplus, hF j]
    have hu_in : uminus ∈ symplecticEigenspace ω f (μ j) :=
      symplecticEigenspace_def ω f (μ j) ▸ Submodule.mem_sup_left hminus_mem
    have hv_in : uplus ∈ symplecticEigenspace ω f (μ j) :=
      symplecticEigenspace_def ω f (μ j) ▸ Submodule.mem_sup_right hplus_mem
    have hb0 : (1 : ℂ) ⊗ₜ[ℝ] b (j, 0) = (2⁻¹ : ℂ) • (uplus + uminus) := by
      apply TauCeti.complexification_ext <;> simp [uplus, uminus]; module
    have hb1 : (1 : ℂ) ⊗ₜ[ℝ] b (j, 1) = (2 * Complex.I)⁻¹ • (uplus - uminus) := by
      have hdiff : uplus - uminus = (2 * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] b (j, 1)) := by
        apply TauCeti.complexification_ext
        · simp [uplus, uminus]
        · simp [uplus, uminus, two_smul]
      rw [hdiff, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero),
        one_smul]
    exact ⟨⟨hμpos j, (Submodule.ne_bot_iff _).2 ⟨uminus, hminus_mem, hminus_ne⟩⟩,
      hb0 ▸ Submodule.smul_mem _ _ (Submodule.add_mem _ hv_in hu_in),
      hb1 ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ hv_in hu_in)⟩
  have htop : (⨆ μ' : symplecticEigenvalueSet ω f, symplecticEigenspace ω f μ'.1) = ⊤ := by
    rw [eq_top_iff, ← (b.baseChange ℂ).span_eq, Submodule.span_le]
    rintro _ ⟨⟨j, a⟩, rfl⟩; rw [Basis.baseChange_apply]
    fin_cases a
    · exact Submodule.mem_iSup_of_mem ⟨μ j, (hbasis_mem j).1⟩ (hbasis_mem j).2.1
    · exact Submodule.mem_iSup_of_mem ⟨μ j, (hbasis_mem j).1⟩ (hbasis_mem j).2.2
  refine ⟨(DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨hindep, htop⟩, ?_⟩
  rintro ⟨μ₀, hμ₀, _⟩
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨x, hx⟩ hker; rw [LinearMap.mem_ker] at hker; suffices x = 0 from Subtype.ext this
  refine (complexSymplectic_nondegenerate ω).1 x fun y ↦ ?_
  obtain ⟨m, hm, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp
    (htop.symm ▸ Submodule.mem_top : y ∈ ⨆ ν : symplecticEigenvalueSet ω f,
      symplecticEigenspace ω f ν.1)
  rw [Finsupp.sum, map_sum]; refine Finset.sum_eq_zero fun ν _ ↦ ?_
  by_cases hν : ν.1 = μ₀
  · exact LinearMap.congr_fun hker ⟨m ν, hν ▸ hm ν⟩
  · rw [symplecticEigenspace_def] at hx; have hz := hm ν; rw [symplecticEigenspace_def] at hz
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨z₁, hz₁, z₂, hz₂, hz_eq⟩ := Submodule.mem_sup.1 hz
    rw [← hz_eq]; simp only [map_add, LinearMap.add_apply]
    rw [complexSymplectic_eq_zero_of_mem_eigenspace hx₁ hz₁
        (hpos_sum_ne μ₀ ν.1 _ _ hμ₀ ν.2.1 (Ne.symm hν) (.inl rfl) (.inl rfl)),
      complexSymplectic_eq_zero_of_mem_eigenspace hx₁ hz₂
        (hpos_sum_ne μ₀ ν.1 _ _ hμ₀ ν.2.1 (Ne.symm hν) (.inl rfl) (.inr rfl)),
      complexSymplectic_eq_zero_of_mem_eigenspace hx₂ hz₁
        (hpos_sum_ne μ₀ ν.1 _ _ hμ₀ ν.2.1 (Ne.symm hν) (.inr rfl) (.inl rfl)),
      complexSymplectic_eq_zero_of_mem_eigenspace hx₂ hz₂
        (hpos_sum_ne μ₀ ν.1 _ _ hμ₀ ν.2.1 (Ne.symm hν) (.inr rfl) (.inr rfl))]
    ring

/-- Quadratic Hamiltonian flows lie in `Sp(ℝ^{2n})`: for any symmetric `2n × 2n` real matrix `M`
and `t : ℝ`, both `exp (t • (-(symplecticJ n * M)))` and `exp (t • (symplecticJ n * M))` belong
to `Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem hamiltonian_flow_mem_symplecticGroup (n : ℕ)
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.IsSymm) (t : ℝ) :
    NormedSpace.exp (t • (-(Matrix.symplecticJ n * M))) ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
      NormedSpace.exp (t • (Matrix.symplecticJ n * M)) ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  have hflow : ∀ (s : ℝ),
      NormedSpace.exp (s • (Matrix.symplecticJ n * M)) ∈ Matrix.symplecticGroup (Fin n) ℝ := by
    intro s
    let A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := s • (Matrix.symplecticJ n * M)
    have hYX : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
      rw [← Matrix.exp_add_of_commute (-A) A (Commute.neg_left rfl), neg_add_cancel,
        NormedSpace.exp_zero]
    refine SymplecticGroup.mem_of_J_conj_eq_transpose hYX ?_
    let J₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.J (Fin n) ℝ
    let uJ : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ˣ := (Matrix.isUnit_J (Fin n) ℝ).unit
    have hconj : J₀ * NormedSpace.exp A * J₀⁻¹ = NormedSpace.exp (J₀ * A * J₀⁻¹) := by
      rw [← show (uJ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = J₀ from rfl,
        ← Matrix.coe_units_inv uJ, ← Matrix.exp_units_conj uJ A]
    have hJeq : J₀ = -Matrix.symplecticJ n := by rw [Matrix.symplecticJ_eq_neg_J, neg_neg]
    have hJinv : J₀⁻¹ = Matrix.symplecticJ n := Matrix.inv_eq_right_inv
      (by rw [hJeq, Matrix.neg_mul, Matrix.symplecticJ_mul_symplecticJ, neg_neg])
    have hJ_conj : J₀ * A * J₀⁻¹ = (-A)ᵀ := by
      rw [hJinv, hJeq]
      calc (-Matrix.symplecticJ n) * A * Matrix.symplecticJ n
          = s • (-(Matrix.symplecticJ n * Matrix.symplecticJ n * M *
              Matrix.symplecticJ n)) := by
            simp only [A, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg,
              Matrix.mul_assoc]
        _ = s • (M * Matrix.symplecticJ n) := by
            rw [Matrix.symplecticJ_mul_symplecticJ, Matrix.neg_mul, Matrix.one_mul,
              Matrix.neg_mul, neg_neg]
        _ = (-A)ᵀ := by
            rw [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_mul,
              Matrix.symplecticJ_transpose, hM.eq, Matrix.mul_neg, smul_neg, neg_neg]
    rw [hconj, hJ_conj, Matrix.exp_transpose]
  exact ⟨by simpa [smul_neg, neg_smul] using hflow (-t), hflow t⟩

end PositiveDefinite

end Papers.arxiv_2308_00601
