module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocco Mora, "On the matrix code of
   quadratic relationships for a Goppa code", arXiv:2310.20497 (v1),
   https://arxiv.org/abs/2310.20497. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AlternantGoppa
public import PaperLib.InformationTheory.Coding.QuadraticRelationships

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Section 2 Preliminaries, Canonical Basis, and Block Structure

This module formalizes the Section 2 coding-theoretic preliminaries, the canonical
monomial-Frobenius generating family $\mathcal{A}$ (`canonicalBasisWord`) of
$(\mathscr{A}_r(\mathbf{x}, \mathbf{y})^\perp)_E$,
the $m \times m$ block decomposition (`blockRowIndex`, `matrixBlock`) of $mr \times mr$ relationship
matrices, the row-basis matrix $\mathbf{H}_{\mathcal{V}}$ (`basisMatrix`), and the symmetric and
alternating MinRank problem predicates from `arXiv:2310.20497v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20497.dual_grs_nodal_derivative`,
  `Papers.arxiv_2310_20497.binary_goppa_sq_eq_alternant`,
  `Papers.arxiv_2310_20497.dual_alternant_extendScalars_eq_sum_grs`,
  `Papers.arxiv_2310_20497.quadraticRelMatrixCode_congruence_basisMatrix`,
  `Papers.arxiv_2310_20497.finrank_cmat_eq_choose_sub_finrank_sq`: Section 2 propositions on GRS
  duality, Patterson squaring, Bardet–Mora–Tillich dual decomposition, congruence invariance, and
  matrix-code dimension.
* `Papers.arxiv_2310_20497.IsSymmMinRankSolution`,
  `Papers.arxiv_2310_20497.IsAlternatingMinRankSolution`: symmetric and skew-symmetric MinRank
  problem solution predicates.
* `Papers.arxiv_2310_20497.blockRowIndex`, `Papers.arxiv_2310_20497.blockIndexEquiv`,
  `Papers.arxiv_2310_20497.matrixBlock`, `Papers.arxiv_2310_20497.basisMatrix`: block indexing
  of `Fin (m * r)` into `m` blocks of size `r` and row-basis matrix $\mathbf{H}_{\mathcal{V}}$.
* `Papers.arxiv_2310_20497.canonicalBasisWord`,
  `Papers.arxiv_2310_20497.span_canonicalBasisWord`,
  `Papers.arxiv_2310_20497.linearIndependent_canonicalBasisWord_iff`,
  `Papers.arxiv_2310_20497.canonicalBasisWord_quadratic_identity`: canonical family $\mathcal{A}$
  of $(\mathscr{A}_r(\mathbf{x}, \mathbf{y})^\perp)_E$, basis criterion for $[n, n - rm]$ alternant
  and Goppa codes, and monomial Schur-product identities.
* `Papers.arxiv_2310_20497.three_le_finrank_of_binary_deg_two_pos_dim`: automatic extension-degree
  bound $m \ge 3$ for any positive-dimension binary $[n, n - 2m]$ code with injective support.

## Source correspondence

* `main.tex` (`arXiv:2310.20497v1`, Section 2):
  `\label{def:GRS}`, Lemma 2.10 (L418–429),
  MinRank Problem (L521–523), and `\label{eq: Hm}`.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2310_20497

open TauCeti InformationTheory

/-! ### Block-row indexing and basis matrices -/

section BlockIndexing

/-- Flattened row/column index `l * r + a` in `Fin (m * r)` for block `l : Fin m` and intra-block
offset `a : Fin r`. -/
def blockRowIndex {m r : ℕ} (l : Fin m) (a : Fin r) : Fin (m * r) :=
  ⟨l.1 * r + a.1, by
    have hl : l.1 + 1 ≤ m := Nat.succ_le_of_lt l.2
    have ha : a.1 < r := a.2
    calc l.1 * r + a.1 < l.1 * r + r := Nat.add_lt_add_left ha _
      _ = (l.1 + 1) * r := by ring
      _ ≤ m * r := Nat.mul_le_mul_right r hl⟩

/-- Underlying natural-number value of `blockRowIndex l a`. -/
@[simp, grind =]
theorem val_blockRowIndex {m r : ℕ} (l : Fin m) (a : Fin r) :
    (blockRowIndex l a : ℕ) = l.1 * r + a.1 := (rfl)

/-- `blockRowIndex` is jointly injective in `(l, a)`. -/
theorem blockRowIndex_injective {m r : ℕ} :
    Function.Injective2 (blockRowIndex (m := m) (r := r)) := by
  intro l₁ l₂ a₁ a₂ h
  have hval : l₁.1 * r + a₁.1 = l₂.1 * r + a₂.1 := by
    simpa only [val_blockRowIndex] using congrArg Fin.val h
  have hr_pos : 0 < r := Nat.zero_lt_of_lt a₁.2
  have hl : l₁.1 = l₂.1 := by
    have h1 : (l₁.1 * r + a₁.1) / r = l₁.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt a₁.2, add_zero]
    have h2 : (l₂.1 * r + a₂.1) / r = l₂.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt a₂.2, add_zero]
    calc l₁.1 = (l₁.1 * r + a₁.1) / r := h1.symm
      _ = (l₂.1 * r + a₂.1) / r := by rw [hval]
      _ = l₂.1 := h2
  have ha : a₁.1 = a₂.1 := by
    rw [hl] at hval
    exact Nat.add_left_cancel hval
  exact ⟨Fin.ext hl, Fin.ext ha⟩

/-- Equivalence `Fin m × Fin r ≃ Fin (m * r)` given by `(l, a) ↦ blockRowIndex l a`. -/
def blockIndexEquiv (m r : ℕ) : Fin m × Fin r ≃ Fin (m * r) where
  toFun p := blockRowIndex p.1 p.2
  invFun k :=
    have hr : 0 < r := by
      by_contra h
      have hr0 : r = 0 := by omega
      exact Fin.elim0 (Fin.cast (by simp [hr0]) k)
    (⟨k.1 / r, (Nat.div_lt_iff_lt_mul hr).2 k.2⟩, ⟨k.1 % r, Nat.mod_lt k.1 hr⟩)
  left_inv := by
    rintro ⟨l, a⟩
    have hr : 0 < r := Nat.zero_lt_of_lt a.2
    ext <;> dsimp only [blockRowIndex]
    · rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt a.2, add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
  right_inv := by
    intro k
    have hr : 0 < r := by
      by_contra h
      have hr0 : r = 0 := by omega
      exact Fin.elim0 (Fin.cast (by simp [hr0]) k)
    ext
    dsimp only [blockRowIndex]
    have hdiv := Nat.div_add_mod k.1 r
    linarith

/-- Forward evaluation of `blockIndexEquiv`. -/
@[simp]
theorem blockIndexEquiv_apply {m r : ℕ} (p : Fin m × Fin r) :
    blockIndexEquiv m r p = blockRowIndex p.1 p.2 := (rfl)

/-- Inverse evaluation of `blockIndexEquiv` on `blockRowIndex l a`. -/
@[simp]
theorem blockIndexEquiv_symm_blockRowIndex {m r : ℕ} (l : Fin m) (a : Fin r) :
    (blockIndexEquiv m r).symm (blockRowIndex l a) = (l, a) :=
  (blockIndexEquiv m r).symm_apply_apply (l, a)

/-- The `(u, l)` block $\mathbf{A}_{u, l} \in R^{r \times r}$ of an $mr \times mr$ matrix
$\mathbf{A}$. -/
def matrixBlock {R : Type*} {m r : ℕ}
    (A : Matrix (Fin (m * r)) (Fin (m * r)) R) (u l : Fin m) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun b a ↦ A (blockRowIndex u b) (blockRowIndex l a)

/-- Entry formula for `matrixBlock A u l`. -/
@[simp, grind =]
theorem matrixBlock_apply {R : Type*} {m r : ℕ}
    (A : Matrix (Fin (m * r)) (Fin (m * r)) R) (u l : Fin m) (b a : Fin r) :
    matrixBlock A u l b a = A (blockRowIndex u b) (blockRowIndex l a) := (rfl)

/-- For a symmetric matrix `A`, the upper-triangular `(l, u)` block equals
`(matrixBlock A u l)ᵀ`. -/
theorem matrixBlock_symm_transpose {R : Type*} {m r : ℕ}
    {A : Matrix (Fin (m * r)) (Fin (m * r)) R} (hA : A.IsSymm) (u l : Fin m) :
    matrixBlock A l u = (matrixBlock A u l)ᵀ := by
  ext a b
  simpa [matrixBlock_apply, Matrix.transpose_apply] using
    congrFun (congrFun hA (blockRowIndex u b)) (blockRowIndex l a)

/-- Two `mr × mr` matrices are equal if and only if all of their `r × r` blocks `matrixBlock · u l`
coincide. -/
theorem matrix_ext_iff_matrixBlock {R : Type*} {m r : ℕ}
    {A B : Matrix (Fin (m * r)) (Fin (m * r)) R} :
    A = B ↔ ∀ u l : Fin m, matrixBlock A u l = matrixBlock B u l := by
  refine ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext i j
  obtain ⟨⟨u, b⟩, rfl⟩ := (blockIndexEquiv m r).surjective i
  obtain ⟨⟨l, a⟩, rfl⟩ := (blockIndexEquiv m r).surjective j
  exact congrFun (congrFun (h u l) b) a

/-- The $k \times n$ **row-basis matrix** $\mathbf{H}_{\mathcal{V}}$ whose rows are the indexed
words `v 0, …, v (k - 1)`. -/
def basisMatrix {R ι : Type*} {k : ℕ} (v : Fin k → ι → R) : Matrix (Fin k) ι R :=
  Matrix.of v

/-- Defining equation for `basisMatrix`. -/
theorem basisMatrix_def {R ι : Type*} {k : ℕ} (v : Fin k → ι → R) :
    basisMatrix v = Matrix.of v := (rfl)

/-- Entry evaluation of `basisMatrix v`. -/
@[simp, grind =]
theorem basisMatrix_apply {R ι : Type*} {k : ℕ} (v : Fin k → ι → R) (j : Fin k) (i : ι) :
    basisMatrix v j i = v j i := (rfl)

/-- Row evaluation of `basisMatrix v`. -/
@[simp]
theorem basisMatrix_row {R ι : Type*} {k : ℕ} (v : Fin k → ι → R) :
    (basisMatrix v).row = v := (rfl)

end BlockIndexing

/-! ### Section 2 propositions and MinRank problem predicates -/

section Section2Bridges

/-- Euclidean dual of an length-`n` Generalized Reed–Solomon code expressed via the formal
derivative of the nodal polynomial $\pi_{\mathbf{x}}(z) = \prod_j (z - x_j)$. -/
theorem dual_grs_nodal_derivative {E ι : Type*} [Field E] [Fintype ι]
    {r : ℕ} {x : ι → E} (hx : Function.Injective x) (y : ι → Eˣ) (hr : r ≤ Fintype.card ι) :
    (grsCode x y r).euclideanDual = grsCode x (grsDualMultiplier hx y) (Fintype.card ι - r) ∧
      ∀ i : ι, (grsDualMultiplier hx y i : E) =
        ((Polynomial.derivative (∏ j : ι, (Polynomial.X - Polynomial.C (x j)))).eval (x i) *
          (y i : E))⁻¹ := by
  refine ⟨euclideanDual_grsCode hx y hr, fun i ↦ ?_⟩
  rw [coe_grsDualMultiplier, coe_grsNodalUnit_eq_eval_derivative_nodalPoly_inv hx i,
    Units.val_inv_eq_inv_val, mul_inv_rev, mul_comm]

/-- Patterson's squaring identity presenting a binary square-free Goppa code of degree `r` both as
$\mathscr{G}(\mathbf{x}, \Gamma^2)$ and as the degree-`2r` alternant code
$\mathscr{A}_{2r}(\mathbf{x}, \Gamma(\mathbf{x})^{-2})$. -/
theorem binary_goppa_sq_eq_alternant (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    (x : ι → E) {Γ : E[X]} (hsq : Squarefree Γ) (hΓ : ∀ i, Γ.eval (x i) ≠ 0) :
    goppaCode F x Γ hΓ =
        goppaCode F x (Γ ^ 2) (fun i ↦ by simpa using pow_ne_zero 2 (hΓ i)) ∧
      goppaCode F x Γ hΓ =
        alternantCode F (2 * Γ.natDegree) x (fun i ↦ goppaUnit x Γ hΓ i ^ 2) := by
  have h1 := goppaCode_sq_eq_self_of_binary_squarefree F hF x hsq hΓ
  refine ⟨h1, ?_⟩
  rw [h1, goppaCode_def]
  have hdeg : (Γ ^ 2).natDegree = 2 * Γ.natDegree := by
    rw [sq, Polynomial.natDegree_mul hsq.ne_zero hsq.ne_zero, two_mul]
  have hunit : goppaUnit x (Γ ^ 2) (fun i ↦ by simpa using pow_ne_zero 2 (hΓ i)) =
      fun i ↦ goppaUnit x Γ hΓ i ^ 2 := by
    ext i
    simp [coe_goppaUnit, inv_pow]
  rw [hdeg, hunit]

/-- Scalar extension of the dual of an alternant code equals both the sum of Frobenius images
$\sum_{j=0}^{m-1} \mathbf{GRS}_r(\mathbf{x}, \mathbf{y})^{(q^j)}$ and
$\sum_{j=0}^{m-1} \mathbf{GRS}_r(\mathbf{x}^{q^j}, \mathbf{y}^{q^j})$. -/
theorem dual_alternant_extendScalars_eq_sum_grs (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    (r : ℕ) (x : ι → E) (y : ι → Eˣ) :
    LinearCode.extendScalars E (alternantCode F r x y).euclideanDual =
        (⨆ j : Fin (Module.finrank F E), LinearCode.frobeniusImage F j.1 (grsCode x y r)) ∧
      LinearCode.extendScalars E (alternantCode F r x y).euclideanDual =
        ⨆ j : Fin (Module.finrank F E),
          grsCode (fun i ↦ x i ^ Fintype.card F ^ j.1)
            (fun i ↦ y i ^ Fintype.card F ^ j.1) r :=
  ⟨extendScalars_euclideanDual_alternantCode F r x y,
    extendScalars_euclideanDual_alternantCode_eq_iSup_grsCode F r x y⟩

/-- Scalar extension preserves generator matrices, parity-check matrices, and Euclidean duals
(first three items of Lemma 2.10). -/
theorem extendScalars_generator_parityCheck_dual (F E : Type*) [Field F] [Field E] [Algebra F E]
    {ι ρ₁ ρ₂ : Type*} [Fintype ι] [Fintype ρ₁] [Finite ρ₂]
    (C : LinearCode F ι) {G : Matrix ρ₁ ι F} {H : Matrix ρ₂ ι F}
    (hG : C.IsGeneratorMatrix G) (hH : C.IsParityCheckMatrix H) :
    (LinearCode.extendScalars E C).IsGeneratorMatrix (G.map (algebraMap F E)) ∧
      (LinearCode.extendScalars E C).IsParityCheckMatrix (H.map (algebraMap F E)) ∧
      LinearCode.extendScalars E C.euclideanDual = (LinearCode.extendScalars E C).euclideanDual :=
  ⟨LinearCode.isGeneratorMatrix_extendScalars E hG,
    LinearCode.isParityCheckMatrix_extendScalars E hH,
    LinearCode.extendScalars_euclideanDual E C⟩

/-- Scalar extension reflects and preserves inclusion and commutes with code sum, code intersection,
and Schur product (remaining four items of Lemma 2.10). -/
theorem extendScalars_order_lattice_schurMul (F E : Type*) [Field F] [Field E] [Algebra F E]
    {ι : Type*} [Finite ι] (C C' : LinearCode F ι) :
    (C ≤ C' ↔ LinearCode.extendScalars E C ≤ LinearCode.extendScalars E C') ∧
      LinearCode.extendScalars E (C ⊔ C') =
        LinearCode.extendScalars E C ⊔ LinearCode.extendScalars E C' ∧
      LinearCode.extendScalars E (C ⊓ C') =
        LinearCode.extendScalars E C ⊓ LinearCode.extendScalars E C' ∧
      LinearCode.extendScalars E (LinearCode.schurMul C C') =
        LinearCode.schurMul (LinearCode.extendScalars E C) (LinearCode.extendScalars E C') :=
  ⟨(LinearCode.extendScalars_le_iff E).symm,
    LinearCode.extendScalars_sup E C C',
    LinearCode.extendScalars_inf E C C',
    LinearCode.extendScalars_schurMul E C C'⟩

/-- Congruence invariance of $\mathscr{C}_{\mathrm{mat}}$ phrased directly in terms of the row-basis
matrix relation $\mathbf{H}_{\mathcal{B}} = \mathbf{P} \mathbf{H}_{\mathcal{A}}$. -/
theorem quadraticRelMatrixCode_congruence_basisMatrix (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    (cA cB : Fin k → ι → F) (P : Matrix.GeneralLinearGroup (Fin k) F)
    (hB : basisMatrix cB = (P : Matrix (Fin k) (Fin k) F) * basisMatrix cA) :
    (quadraticRelMatrixCode F cB).map (congruenceLinearMap F P) = quadraticRelMatrixCode F cA :=
  quadraticRelMatrixCode_congruence F cA cB P hB

/-- Any two ordered bases `cA, cB` of the same linear code `C` are related by an invertible
change-of-basis matrix `P ∈ GL_k(F)` satisfying `H_B = P * H_A` and
`Pᵀ * C_mat(B) * P = C_mat(A)` (Proposition 2.13). -/
theorem exists_congruence_quadraticRelMatrixCode_of_same_span (F : Type*) [Field F]
    {ι : Type*} {k : ℕ} {C : LinearCode F ι} {cA cB : Fin k → ι → F}
    (hA_li : LinearIndependent F cA) (hA_span : Submodule.span F (Set.range cA) = C)
    (hB_li : LinearIndependent F cB) (hB_span : Submodule.span F (Set.range cB) = C) :
    ∃ P : Matrix.GeneralLinearGroup (Fin k) F,
      basisMatrix cB = (P : Matrix (Fin k) (Fin k) F) * basisMatrix cA ∧
        (quadraticRelMatrixCode F cB).map (congruenceLinearMap F P) =
          quadraticRelMatrixCode F cA := by
  let bA : Module.Basis (Fin k) F C :=
    (Module.Basis.span hA_li).map (LinearEquiv.ofEq _ C hA_span)
  let bB : Module.Basis (Fin k) F C :=
    (Module.Basis.span hB_li).map (LinearEquiv.ofEq _ C hB_span)
  have hbA : ∀ i, ((bA i : C) : ι → F) = cA i := fun i ↦ by
    simp [bA, Module.Basis.span_apply]
  have hbB : ∀ i, ((bB i : C) : ι → F) = cB i := fun i ↦ by
    simp [bB, Module.Basis.span_apply]
  let fEquiv := Finsupp.linearEquivFunOnFinite F F (Fin k)
  let e : (Fin k → F) ≃ₗ[F] (Fin k → F) :=
    fEquiv.symm.trans (bB.repr.symm.trans (bA.repr.trans fEquiv))
  let M : Matrix (Fin k) (Fin k) F := LinearMap.toMatrix' e.toLinearMap
  let Minv : Matrix (Fin k) (Fin k) F := LinearMap.toMatrix' e.symm.toLinearMap
  have hMMinv : M * Minv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hMinvM : Minv * M = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  let P : Matrix.GeneralLinearGroup (Fin k) F := ⟨Mᵀ, Minvᵀ, by
    rw [← Matrix.transpose_mul, hMinvM, Matrix.transpose_one], by
    rw [← Matrix.transpose_mul, hMMinv, Matrix.transpose_one]⟩
  have hBM : basisMatrix cB = (P : Matrix (Fin k) (Fin k) F) * basisMatrix cA := by
    ext j s
    have hrepr := congrArg C.subtype (bA.sum_repr (bB j))
    rw [map_sum] at hrepr
    have hval := congrArg (fun u : ι → F ↦ u s) hrepr
    simp only [Finset.sum_apply, C.coe_subtype, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, hbA, hbB] at hval
    rw [basisMatrix_apply, Matrix.mul_apply, ← hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he : M i j = bA.repr (bB j) i := by
      simp [M, e, fEquiv, LinearMap.toMatrix'_apply]
    simp [P, Matrix.transpose_apply, he, basisMatrix_apply]
  exact ⟨P, hBM, quadraticRelMatrixCode_congruence_basisMatrix F cA cB P hBM⟩

/-- Dimension identity $\dim \mathscr{C}_{\mathrm{mat}}(\mathcal{V}) =
\dim \mathscr{C}_{\mathrm{rel}}(\mathcal{V}) = \binom{k+1}{2} - \dim \mathscr{C}^{\star 2}$
for an ordered basis $\mathcal{V}$ of a linear code $\mathscr{C}$. -/
theorem finrank_cmat_eq_choose_sub_finrank_sq (F : Type*) [Field F] {ι : Type*} [Finite ι]
    {k : ℕ} {C : LinearCode F ι} {v : Fin k → ι → F}
    (hv_li : LinearIndependent F v) (hv_span : Submodule.span F (Set.range v) = C) :
    Module.finrank F (quadraticRelMatrixCode F v) = Module.finrank F (quadraticRelCode F v) ∧
      Module.finrank F (quadraticRelCode F v) =
        Nat.choose (k + 1) 2 - Module.finrank F (LinearCode.schurSquare C) := by
  refine ⟨finrank_quadraticRelMatrixCode_eq_finrank_quadraticRelCode F hv_li, ?_⟩
  rw [finrank_quadraticRelCode, hv_span]

/-- Solution predicate for the **Symmetric MinRank problem** of target rank `r`: given symmetric
matrices `M₁, …, M_K ∈ F^{N × N}`, find `M` in their `F`-linear span of rank `r`. -/
def IsSymmMinRankSolution {F : Type*} [Field F] {K N : ℕ}
    (M : Fin K → Matrix (Fin N) (Fin N) F) (r : ℕ) (X : Matrix (Fin N) (Fin N) F) : Prop :=
  (∀ i, (M i).IsSymm) ∧ X ∈ Submodule.span F (Set.range M) ∧ X.rank = r

/-- Unfolding characterization of `IsSymmMinRankSolution`. -/
@[simp, grind =]
theorem isSymmMinRankSolution_iff {F : Type*} [Field F] {K N : ℕ}
    {M : Fin K → Matrix (Fin N) (Fin N) F} {r : ℕ} {X : Matrix (Fin N) (Fin N) F} :
    IsSymmMinRankSolution M r X ↔
      (∀ i, (M i).IsSymm) ∧ X ∈ Submodule.span F (Set.range M) ∧ X.rank = r :=
  Iff.rfl

/-- Solution predicate for the **Skew-Symmetric (Alternating) MinRank problem** of target rank `r`:
given alternating matrices `M₁, …, M_K ∈ F^{N × N}`, find `M` in their `F`-linear span of
rank `r`. -/
def IsAlternatingMinRankSolution {F : Type*} [Field F] {K N : ℕ}
    (M : Fin K → Matrix (Fin N) (Fin N) F) (r : ℕ) (X : Matrix (Fin N) (Fin N) F) : Prop :=
  (∀ i, (M i).IsAlternating) ∧ X ∈ Submodule.span F (Set.range M) ∧ X.rank = r

/-- Unfolding characterization of `IsAlternatingMinRankSolution`. -/
@[simp, grind =]
theorem isAlternatingMinRankSolution_iff {F : Type*} [Field F] {K N : ℕ}
    {M : Fin K → Matrix (Fin N) (Fin N) F} {r : ℕ} {X : Matrix (Fin N) (Fin N) F} :
    IsAlternatingMinRankSolution M r X ↔
      (∀ i, (M i).IsAlternating) ∧ X ∈ Submodule.span F (Set.range M) ∧ X.rank = r :=
  Iff.rfl

end Section2Bridges

/-! ### Canonical monomial-Frobenius family $\mathcal{A}$ -/

section CanonicalBasis

/-- The **canonical generating family** $\mathcal{A}$ of
$(\mathscr{A}_r(\mathbf{x}, \mathbf{y})^\perp)_E$, indexed by `Fin (m * r)` so that block
`l : Fin m` and offset `a : Fin r` carries the codeword
$((\mathbf{x}^a \mathbf{y})^{q^l})_i = (x_i^a y_i)^{q^l}$ where $q = |F|$. -/
def canonicalBasisWord (F : Type*) [Fintype F] {E ι : Type*} [Field E]
    (m r : ℕ) (x : ι → E) (y : ι → Eˣ) (k : Fin (m * r)) : ι → E :=
  let p := (blockIndexEquiv m r).symm k
  fun i ↦ (x i ^ p.2.1 * (y i : E)) ^ (Fintype.card F ^ p.1.1)

/-- Defining equation for `canonicalBasisWord`. -/
theorem canonicalBasisWord_def (F : Type*) [Fintype F] {E ι : Type*} [Field E]
    (m r : ℕ) (x : ι → E) (y : ι → Eˣ) (k : Fin (m * r)) :
    canonicalBasisWord F m r x y k =
      let p := (blockIndexEquiv m r).symm k
      fun i ↦ (x i ^ p.2.1 * (y i : E)) ^ (Fintype.card F ^ p.1.1) := (rfl)

/-- Value of `canonicalBasisWord` at `blockRowIndex l a`. -/
@[simp, grind =]
theorem canonicalBasisWord_blockRowIndex (F : Type*) [Fintype F] {E ι : Type*} [Field E]
    (m r : ℕ) (x : ι → E) (y : ι → Eˣ) (l : Fin m) (a : Fin r) :
    canonicalBasisWord F m r x y (blockRowIndex l a) =
      fun i ↦ (x i ^ a.1 * (y i : E)) ^ (Fintype.card F ^ l.1) := by
  simp [canonicalBasisWord_def]

/-- Pointwise evaluation of `canonicalBasisWord` at `blockRowIndex l a` and coordinate `i`. -/
@[simp]
theorem canonicalBasisWord_blockRowIndex_apply (F : Type*) [Fintype F] {E ι : Type*} [Field E]
    (m r : ℕ) (x : ι → E) (y : ι → Eˣ) (l : Fin m) (a : Fin r) (i : ι) :
    canonicalBasisWord F m r x y (blockRowIndex l a) i =
      (x i ^ a.1 * (y i : E)) ^ (Fintype.card F ^ l.1) := by
  simp [canonicalBasisWord_def]

/-- Monomial quadratic identity
$(\mathbf{x}^a \mathbf{y})^{q^l} \star (\mathbf{x}^b \mathbf{y})^{q^l} =
(\mathbf{x}^c \mathbf{y})^{q^l} \star (\mathbf{x}^d \mathbf{y})^{q^l}$
whenever $a + b = c + d$. -/
theorem canonicalBasisWord_quadratic_identity (F : Type*) [Fintype F] {E ι : Type*} [Field E]
    (m r : ℕ) (x : ι → E) (y : ι → Eˣ) (l : Fin m) {a b c d : Fin r}
    (habcd : a.1 + b.1 = c.1 + d.1) :
    canonicalBasisWord F m r x y (blockRowIndex l a) *
        canonicalBasisWord F m r x y (blockRowIndex l b) =
      canonicalBasisWord F m r x y (blockRowIndex l c) *
        canonicalBasisWord F m r x y (blockRowIndex l d) := by
  ext i
  simp only [Pi.mul_apply, canonicalBasisWord_blockRowIndex_apply, ← mul_pow]
  congr 1
  calc x i ^ a.1 * (y i : E) * (x i ^ b.1 * (y i : E))
      = x i ^ (a.1 + b.1) * ((y i : E) * (y i : E)) := by rw [pow_add]; ring
    _ = x i ^ (c.1 + d.1) * ((y i : E) * (y i : E)) := by rw [habcd]
    _ = x i ^ c.1 * (y i : E) * (x i ^ d.1 * (y i : E)) := by rw [pow_add]; ring

/-- For each block `l : Fin m`, the `r` words `canonicalBasisWord F m r x y (blockRowIndex l ·)`
span $\mathbf{GRS}_r(\mathbf{x}^{q^l}, \mathbf{y}^{q^l})$. -/
theorem span_canonicalBasisWord_block (F : Type*) [Fintype F] {E ι : Type*} [Field E]
    (m r : ℕ) (x : ι → E) (y : ι → Eˣ) (l : Fin m) :
    Submodule.span E (Set.range fun a : Fin r ↦
        canonicalBasisWord F m r x y (blockRowIndex l a)) =
      grsCode (fun i ↦ x i ^ Fintype.card F ^ l.1)
        (fun i ↦ y i ^ Fintype.card F ^ l.1) r := by
  let q := Fintype.card F ^ l.1
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, mem_grsCode]
    refine ⟨Polynomial.X ^ a.1, Polynomial.mem_degreeLT.2 ?_, fun i ↦ ?_⟩
    · rw [Polynomial.degree_X_pow]
      exact Nat.cast_lt.2 a.2
    · simp only [Units.val_pow_eq_pow_val, Polynomial.eval_pow, Polynomial.eval_X,
        canonicalBasisWord_blockRowIndex_apply]
      rw [← pow_mul, mul_comm q a.1, pow_mul, mul_pow, mul_comm]
  · intro w hw
    obtain ⟨P, hP, hPw⟩ := mem_grsCode.1 hw
    rw [Polynomial.mem_degreeLT] at hP
    have hw_eq : w = ∑ a : Fin r, P.coeff a.1 •
        canonicalBasisWord F m r x y (blockRowIndex l a) := by
      ext i
      have hP_eval : P.eval (x i ^ q) = ∑ k ∈ Finset.range r, P.coeff k * (x i ^ q) ^ k := by
        by_cases hP0 : P = 0
        · subst hP0; simp
        · exact Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hP0).2 hP) _
      rw [← hPw i, hP_eval, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Units.val_pow_eq_pow_val, Pi.smul_apply, smul_eq_mul,
        canonicalBasisWord_blockRowIndex_apply]
      change (y i : E) ^ q * (P.coeff a.1 * (x i ^ q) ^ a.1) =
        P.coeff a.1 * (x i ^ a.1 * (y i : E)) ^ q
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q a.1]
      ring
    rw [hw_eq]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- For `m = Module.finrank F E`, the canonical family `canonicalBasisWord F m r x y` spans
$(\mathscr{A}_r(\mathbf{x}, \mathbf{y})^\perp)_E$. -/
theorem span_canonicalBasisWord (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {m : ℕ} (hm : m = Module.finrank F E) (r : ℕ) (x : ι → E) (y : ι → Eˣ) :
    Submodule.span E (Set.range (canonicalBasisWord F m r x y)) =
      LinearCode.extendScalars E (alternantCode F r x y).euclideanDual := by
  subst hm
  rw [extendScalars_euclideanDual_alternantCode_eq_iSup_grsCode]
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun l ↦ ?_)
  · rintro _ ⟨k, rfl⟩
    obtain ⟨⟨l, a⟩, rfl⟩ := (blockIndexEquiv (Module.finrank F E) r).surjective k
    refine le_iSup (fun j : Fin (Module.finrank F E) ↦
      grsCode (fun i ↦ x i ^ Fintype.card F ^ j.1)
        (fun i ↦ y i ^ Fintype.card F ^ j.1) r) l ?_
    rw [← span_canonicalBasisWord_block]
    exact Submodule.subset_span ⟨a, rfl⟩
  · rw [← span_canonicalBasisWord_block F (Module.finrank F E) r x y l]
    exact Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨blockRowIndex l a, rfl⟩)

/-- The canonical family $\mathcal{A}$ of length `m * r` (`m = Module.finrank F E`,
`r * m ≤ Fintype.card ι`) is $E$-linearly independent (hence an ordered basis of
$(\mathscr{A}_r(\mathbf{x}, \mathbf{y})^\perp)_E$) if and only if
$\mathscr{A}_r(\mathbf{x}, \mathbf{y})$ has exact dimension `Fintype.card ι - r * m` over `F`. -/
theorem linearIndependent_canonicalBasisWord_iff (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {m : ℕ} (hm : m = Module.finrank F E) {r : ℕ} (x : ι → E) (y : ι → Eˣ)
    (hrm : r * m ≤ Fintype.card ι) :
    LinearIndependent E (canonicalBasisWord F m r x y) ↔
      Module.finrank F (alternantCode F r x y) = Fintype.card ι - r * m := by
  have hdual := Submodule.finrank_add_finrank_euclideanDual (alternantCode F r x y)
  have hext := LinearCode.finrank_extendScalars (F := F) E (alternantCode F r x y).euclideanDual
  have hspan := span_canonicalBasisWord F hm r x y
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  change m * r = Module.finrank E (Submodule.span E (Set.range (canonicalBasisWord F m r x y))) ↔ _
  rw [hspan, hext, Nat.mul_comm m r]
  omega

/-- Any binary code support `x : ι → E` with `x` injective and `2 * m < Fintype.card ι`
(`m = Module.finrank F E`, i.e., positive target dimension $n - 2m \ge 1$) automatically satisfies
$3 \le m$. -/
theorem three_le_finrank_of_binary_deg_two_pos_dim (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {x : ι → E} (hx : Function.Injective x)
    (hn : 2 * Module.finrank F E < Fintype.card ι) :
    3 ≤ Module.finrank F E := by
  let _ : Fintype E := Fintype.ofFinite E
  have hm_pos : 0 < Module.finrank F E := Module.finrank_pos
  have hle : Fintype.card ι ≤ Fintype.card E := Fintype.card_le_of_injective x hx
  have hcardE : Fintype.card E = 2 ^ Module.finrank F E := by
    have h := Module.card_eq_pow_finrank (K := F) (V := E)
    simpa only [Nat.card_eq_fintype_card, hF] using h
  rw [hcardE] at hle
  have hbound : 2 * Module.finrank F E < 2 ^ Module.finrank F E := lt_of_lt_of_le hn hle
  by_contra hlt
  have hm_lt : Module.finrank F E < 3 := not_le.1 hlt
  interval_cases (Module.finrank F E) <;> norm_num at hbound

private theorem sq_sum_eq_sum_sq_charP_two {R α : Type*} [CommSemiring R] [CharP R 2]
    (s : Finset α) (f : α → R) :
    (∑ a ∈ s, f a) ^ 2 = ∑ a ∈ s, (f a) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq', ih]
      simp [CharTwo.two_eq_zero]

/-- In characteristic `2`, any strictly upper-triangular coefficient vector `c₀` whose off-diagonal
Schur-product combination equals `w * w` for some codeword `w` in the span of `v` defines an
alternating matrix `Matrix.ofStrictUpper c₀ ∈ quadraticRelMatrixCode E v` ([CMT23, Prop. 9]). -/
theorem ofStrictUpper_mem_quadraticRelMatrixCode_of_sum_eq_sq (E : Type*) [Field E] [CharP E 2]
    {ι : Type*} {k : ℕ} (v : Fin k → ι → E) (c₀ : StrictUpperIndex k → E)
    {w : ι → E} (hw : w ∈ Submodule.span E (Set.range v))
    (hsum : ∑ p : StrictUpperIndex k, c₀ p • (v p.1.1 * v p.1.2) = w * w) :
    Matrix.ofStrictUpper c₀ ∈ quadraticRelMatrixCode E v := by
  obtain ⟨α, rfl⟩ := Submodule.mem_span_range_iff_exists_fun E |>.1 hw
  let c : UpperTriIndex k → E := fun p ↦
    if hlt : p.1.1 < p.1.2 then c₀ ⟨p.1, hlt⟩ else (α p.1.1) ^ 2
  have hc : c ∈ quadraticRelCode E v := by
    rw [mem_quadraticRelCode_iff]
    have hsplit : (∑ p : UpperTriIndex k, c p • (v p.1.1 * v p.1.2)) =
        (∑ p ∈ Finset.univ.filter (fun p : UpperTriIndex k ↦ p.1.1 < p.1.2),
          c p • (v p.1.1 * v p.1.2)) +
        (∑ p ∈ Finset.univ.filter (fun p : UpperTriIndex k ↦ ¬ p.1.1 < p.1.2),
          c p • (v p.1.1 * v p.1.2)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : UpperTriIndex k ↦ p.1.1 < p.1.2) _).symm
    have hoff : (∑ p ∈ Finset.univ.filter (fun p : UpperTriIndex k ↦ p.1.1 < p.1.2),
          c p • (v p.1.1 * v p.1.2)) =
        ∑ q : StrictUpperIndex k, c₀ q • (v q.1.1 * v q.1.2) := by
      refine Finset.sum_bij
        (fun p hp ↦ (⟨p.1, (Finset.mem_filter.1 hp).2⟩ : StrictUpperIndex k))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ _ p₂ _ h ↦ Subtype.ext (congrArg (fun q : StrictUpperIndex k ↦ q.1) h))
        (fun q _ ↦ ⟨⟨q.1, q.2.le⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, q.2⟩, rfl⟩) ?_
      intro p hp
      have hlt : p.1.1 < p.1.2 := (Finset.mem_filter.1 hp).2
      simp [c, hlt]
    have hdiag : (∑ p ∈ Finset.univ.filter (fun p : UpperTriIndex k ↦ ¬ p.1.1 < p.1.2),
          c p • (v p.1.1 * v p.1.2)) =
        ∑ j : Fin k, (α j) ^ 2 • (v j * v j) := by
      refine (Finset.sum_bij (fun (j : Fin k) _ ↦ (⟨(j, j), le_rfl⟩ : UpperTriIndex k))
        (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_irrefl j⟩)
        (fun j₁ _ j₂ _ h ↦ congrArg (fun p : UpperTriIndex k ↦ p.1.1) h)
        (fun p hp ↦ ?_) (fun j _ ↦ by simp [c])).symm
      have heq : p.1.1 = p.1.2 := le_antisymm p.2 (not_lt.1 (Finset.mem_filter.1 hp).2)
      refine ⟨p.1.1, Finset.mem_univ _, Subtype.ext (Prod.ext rfl heq)⟩
    have hsq : (∑ j : Fin k, α j • v j) * (∑ j : Fin k, α j • v j) =
        ∑ j : Fin k, (α j) ^ 2 • (v j * v j) := by
      ext s
      simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sq, Pi.pow_apply]
      rw [sq_sum_eq_sum_sq_charP_two]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hoff, hdiag, hsum, ← hsq]
    ext s
    simp [CharTwo.add_self_eq_zero]
  rw [mem_quadraticRelMatrixCode_iff]
  refine ⟨c, hc, ?_⟩
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [relMatrix_apply_of_lt E c hij]
    simp [Matrix.ofStrictUpper_apply, c, hij]
  · rw [relMatrix_diag_eq_zero_of_charP_two]
    simp
  · rw [relMatrix_apply_of_gt E c hji]
    simp [Matrix.ofStrictUpper_apply, not_lt.mpr hji.le, c, hji, CharTwo.neg_eq]

/-- For a binary square-free Goppa code of degree `r` over an extension `E / F` of degree `m`,
every word `i ↦ (x i ^ w * (y i) ^ 2) ^ (2 ^ e)` with `w < 2 * r` and arbitrary `e : ℕ` lies in the
`E`-span of `canonicalBasisWord F m r x y`. -/
theorem goppaDual_pow_mem_span_canonicalBasisWord (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Finite ι]
    {m : ℕ} (hm : m = Module.finrank F E) {r : ℕ} (x : ι → E) {Γ : E[X]}
    (hsq : Squarefree Γ) (hr : Γ.natDegree = r) (hΓ : ∀ i, Γ.eval (x i) ≠ 0)
    {w : ℕ} (hw : w < 2 * r) (e : ℕ) :
    (fun i ↦ (x i ^ w * (goppaUnit x Γ hΓ i : E) ^ 2) ^ (2 ^ e)) ∈
      Submodule.span E (Set.range (canonicalBasisWord F m r x (goppaUnit x Γ hΓ))) := by
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype ι := Fintype.ofFinite ι
  have hm_pos : 0 < Module.finrank F E := Module.finrank_pos
  have hcardE : Fintype.card E = 2 ^ Module.finrank F E := by
    simpa only [Nat.card_eq_fintype_card, hF] using Module.card_eq_pow_finrank (K := F) (V := E)
  have hpow_mod : ∀ z : E, z ^ (2 ^ e) = z ^ (2 ^ (e % Module.finrank F E)) := by
    intro z
    have hdiv : (2 ^ Module.finrank F E) ^ (e / Module.finrank F E) *
        2 ^ (e % Module.finrank F E) = 2 ^ e := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [← hdiv, pow_mul]
    have hz_iter : ∀ t : ℕ, z ^ ((2 ^ Module.finrank F E) ^ t) = z := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, pow_mul, ih, ← hcardE, FiniteField.pow_card]
    rw [hz_iter]
  rw [span_canonicalBasisWord F hm r x (goppaUnit x Γ hΓ)]
  have hcode : alternantCode F r x (goppaUnit x Γ hΓ) =
      alternantCode F (2 * r) x (fun i ↦ goppaUnit x Γ hΓ i ^ 2) := by
    rw [← hr, ← goppaCode_def]
    exact (binary_goppa_sq_eq_alternant F hF x hsq hΓ).2
  rw [hcode, extendScalars_euclideanDual_alternantCode_eq_iSup_grsCode]
  let j : Fin (Module.finrank F E) := ⟨e % Module.finrank F E, Nat.mod_lt e hm_pos⟩
  refine le_iSup (fun j : Fin (Module.finrank F E) ↦
    grsCode (fun i ↦ x i ^ Fintype.card F ^ j.1)
      (fun i ↦ (goppaUnit x Γ hΓ i ^ 2) ^ Fintype.card F ^ j.1) (2 * r)) j ?_
  rw [mem_grsCode]
  refine ⟨Polynomial.X ^ w, Polynomial.mem_degreeLT.2 ?_, fun i ↦ ?_⟩
  · rw [Polynomial.degree_X_pow]
    exact Nat.cast_lt.2 hw
  · simp only [Units.val_pow_eq_pow_val, Polynomial.eval_pow, Polynomial.eval_X, hF]
    rw [hpow_mod (x i ^ w * (goppaUnit x Γ hΓ i : E) ^ 2)]
    change ((goppaUnit x Γ hΓ i : E) ^ 2) ^ (2 ^ j.1) * (x i ^ (2 ^ j.1)) ^ w =
      (x i ^ w * (goppaUnit x Γ hΓ i : E) ^ 2) ^ (2 ^ j.1)
    rw [mul_pow, ← pow_mul (x i) (2 ^ j.1) w, mul_comm (2 ^ j.1) w, pow_mul, mul_comm]

end CanonicalBasis

end Papers.arxiv_2310_20497
