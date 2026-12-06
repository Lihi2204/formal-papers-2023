module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Aymeric Dieuleveut,
   Adrien Taylor, "On Fundamental Proof Structures in First-Order Optimization",
   arXiv:2310.02015, https://arxiv.org/abs/2310.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Performance Estimation Problems: Gram Lifting, Primal–Dual Formulations, and Weak Duality

Formalization of SDP lifting (Section 2.2), the primal Performance Estimation Problem
(Eq. `(PEP-primal)`, Section 3), the dual PEP (Eq. `(PEP-dual)`, Section 4.1), and generic
proof certificates (Eq. `(Generic proof)`, Section 4.1) from Baptiste Goujaud, Aymeric
Dieuleveut, and Adrien Taylor, *On Fundamental Proof Structures in First-Order Optimization*
(`arXiv:2310.02015`, `arxiv_version.tex`).

## Main declarations

- `Papers.arxiv_2310_02015.gramSymm`, `Papers.arxiv_2310_02015.gramSymm_mem_psdCone`,
  `Papers.arxiv_2310_02015.inner_gramSymm_eq_sum`,
  `Papers.arxiv_2310_02015.inner_gramSymm_outerSelf`,
  `Papers.arxiv_2310_02015.mem_psdCone_iff_exists_gramSymm`,
  `Papers.arxiv_2310_02015.explicit_fom_norm_sq_eq_inner_gramSymm`,
  `Papers.arxiv_2310_02015.posDef_toMatrix_gramSymm_iff_linearIndependent`,
  `Papers.arxiv_2310_02015.gramSymm_mem_interior_psdCone_iff_linearIndependent`:
  Gram-matrix SDP lifting, rank-one quadratic evaluation, exact realizability, and linear
  independence characterization of positive definiteness.
- `Papers.arxiv_2310_02015.pepEval`, `Papers.arxiv_2310_02015.pepPrimalFeasible`,
  `Papers.arxiv_2310_02015.pepDualFeasible`, `Papers.arxiv_2310_02015.pepLagrangian`,
  `Papers.arxiv_2310_02015.pepLagrangian_eq_rearranged`,
  `Papers.arxiv_2310_02015.pepPrimalOptVal`, `Papers.arxiv_2310_02015.pepDualOptVal`,
  `Papers.arxiv_2310_02015.pep_residual_identity`,
  `Papers.arxiv_2310_02015.pep_generic_proof_le`,
  `Papers.arxiv_2310_02015.pep_generic_proof_nonpos_of_feasible`,
  `Papers.arxiv_2310_02015.pep_weak_duality`,
  `Papers.arxiv_2310_02015.pepPrimalOptVal_le_pepDualOptVal`:
  primal and dual PEP formulations, residual decomposition, generic proof inequality, and weak
  duality in `EReal`.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2310.02015`):

- Section 2.2 (SDP lifting, lines 202–249): `gramSymm`, `gramSymm_mem_psdCone`,
  `inner_gramSymm_eq_sum`, `inner_gramSymm_outerSelf`, `mem_psdCone_iff_exists_gramSymm`,
  `explicit_fom_norm_sq_eq_inner_gramSymm`.
- Section 3 and Eq. `(PEP-primal)`: `pepEval`, `pepPrimalFeasible`, `pepPrimalOptVal`.
- Section 4.1, and Eq. `(Generic proof)`: `pepDualFeasible`,
  `pepLagrangian`, `pepLagrangian_eq_rearranged`, `pepDualOptVal`, `pep_residual_identity`,
  `pep_generic_proof_le`, `pep_generic_proof_nonpos_of_feasible`, `pep_weak_duality`,
  `pepPrimalOptVal_le_pepDualOptVal`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2310_02015

/-! ### Gram-matrix SDP lifting -/

section GramLifting

/-- Symmetric Gram matrix `G ∈ Matrix.SymmFrobenius n` of a family `v : n → E` in a real
inner product space, with entries `G i j = ⟪v i, v j⟫_ℝ`. -/
@[nolint defsWithUnderscore]
def gramSymm {n E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : n → E) : Matrix.SymmFrobenius n :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.gram ℝ v)
    (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_gram ℝ v))

/-- Definitional formula for `gramSymm`. -/
lemma gramSymm_def {n E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : n → E) :
    gramSymm v = Matrix.SymmFrobenius.ofIsSymm (Matrix.gram ℝ v)
      (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_gram ℝ v)) := by
  unfold gramSymm
  rfl

/-- The underlying matrix of `gramSymm v` is `Matrix.gram ℝ v`. -/
@[simp, grind =] lemma toMatrix_gramSymm {n E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : n → E) :
    (gramSymm v).toMatrix = Matrix.gram ℝ v := by
  unfold gramSymm
  rfl

/-- Every symmetric Gram matrix `gramSymm v` lies in the positive semidefinite cone
`ProperCone.psdCone n`. -/
theorem gramSymm_mem_psdCone {n E : Type*} [Fintype n] [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : n → E) :
    gramSymm v ∈ ProperCone.psdCone n :=
  ProperCone.mem_psdCone_iff.mpr (Matrix.posSemidef_gram ℝ v)

/-- Frobenius inner product of `gramSymm v` with a symmetric matrix `M` expands as the double
sum of `M i j * ⟪v i, v j⟫`. -/
theorem inner_gramSymm_eq_sum {n E : Type*} [Fintype n] [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : n → E) (M : Matrix.SymmFrobenius n) :
    inner ℝ (gramSymm v) M = ∑ i, ∑ j, M.toMatrix i j * ⟪v i, v j⟫ := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toMatrix_gramSymm, Matrix.gram_apply, mul_comm]

/-- Pairing `gramSymm v` with the rank-one outer product `outerSelf c` evaluates the squared
norm `‖∑ i, c i • v i‖ ^ 2` of the corresponding linear combination. -/
theorem inner_gramSymm_outerSelf {n E : Type*} [Fintype n] [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : n → E) (c : EuclideanSpace ℝ n) :
    inner ℝ (gramSymm v) (Matrix.SymmFrobenius.outerSelf c) = ‖∑ i, c.ofLp i • v i‖ ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_outerSelf_right, toMatrix_gramSymm]
  have h := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) v c.ofLp c.ofLp
  simpa only [star_trivial, real_inner_self_eq_norm_sq] using h

/-- Explicit first-order algorithm Gram-matrix representation (Section 2.2, lines 237–238):
if `x T = x 0 - ∑ s < T, γ s • g s`, then `‖x T - xStar‖ ^ 2` equals the Frobenius pairing of the
reduced Gram matrix `gramSymm (Sum.elim (fun _ ↦ x 0 - xStar) g)` with the rank-one matrix
`outerSelf c` where `c` has `1` on the `x 0 - xStar` coordinate and `-γ s` on `g s`. -/
theorem explicit_fom_norm_sq_eq_inner_gramSymm {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℕ} {xStar x0 xT : E} {g : Fin T → E} {γ : Fin T → ℝ}
    (hx : xT = x0 - ∑ s : Fin T, γ s • g s) :
    let v : Unit ⊕ Fin T → E := Sum.elim (fun _ ↦ x0 - xStar) g
    let c : EuclideanSpace ℝ (Unit ⊕ Fin T) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ 1) (fun s ↦ -γ s))
    ‖xT - xStar‖ ^ 2 = inner ℝ (gramSymm v) (Matrix.SymmFrobenius.outerSelf c) := by
  intro v c
  rw [inner_gramSymm_outerSelf, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton]
  have hsum : ∑ s : Fin T, c.ofLp (.inr s) • v (.inr s) = -∑ s : Fin T, γ s • g s := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [c, v, neg_smul]
  have hdiff : xT - xStar = (x0 - xStar) - ∑ s : Fin T, γ s • g s := by
    rw [hx]
    abel
  simp only [c, v, Sum.elim_inl, one_smul] at hsum ⊢
  rw [hsum, ← sub_eq_add_neg, ← hdiff]

/-- **Gram realizability (exactness of SDP lifting)**: a symmetric matrix `G` belongs to
`ProperCone.psdCone n` if and only if `G = gramSymm v` for some family of vectors
`v : n → EuclideanSpace ℝ n`. -/
theorem mem_psdCone_iff_exists_gramSymm {n : Type*} [Fintype n] {G : Matrix.SymmFrobenius n} :
    G ∈ ProperCone.psdCone n ↔ ∃ v : n → EuclideanSpace ℝ n, gramSymm v = G := by
  refine ⟨fun hG ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ gramSymm_mem_psdCone v⟩
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp
    (ProperCone.mem_psdCone_iff.mp hG)
  refine ⟨fun i ↦ WithLp.toLp 2 fun k ↦ A k i, ?_⟩
  ext i j
  rw [toMatrix_gramSymm, Matrix.gram_apply, hA, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.conjTranspose_apply, star_trivial, mul_comm]

/-- Positive definiteness of a Gram matrix `gramSymm v` is equivalent to linear independence of
the underlying family `v : n → E`. -/
theorem posDef_toMatrix_gramSymm_iff_linearIndependent {n E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : n → E} :
    (gramSymm v).toMatrix.PosDef ↔ LinearIndependent ℝ v := by
  rw [toMatrix_gramSymm, Matrix.posDef_gram_iff_linearIndependent]

/-- Membership of `gramSymm v` in the topological interior of `ProperCone.psdCone n` is
equivalent to linear independence of `v : n → E`. -/
theorem gramSymm_mem_interior_psdCone_iff_linearIndependent {n E : Type*} [Fintype n]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : n → E} :
    gramSymm v ∈ interior (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) ↔
      LinearIndependent ℝ v := by
  rw [ProperCone.mem_interior_psdCone_iff, posDef_toMatrix_gramSymm_iff_linearIndependent]

end GramLifting

/-! ### Primal and dual PEP, Lagrangian, and generic proof certificates -/

section PepEval

variable {p n : Type*} [Fintype p] [Fintype n]

/-- Linear pairing `⟨F, v⟩ + ⟨G, M⟩` evaluating a PEP objective or constraint `(v, M)` at
function-value vector `F` and symmetric Gram matrix `G`. -/
@[nolint defsWithUnderscore]
noncomputable def pepEval (v : EuclideanSpace ℝ p) (M : Matrix.SymmFrobenius n)
    (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n) : ℝ :=
  inner ℝ F v + inner ℝ G M

/-- Definitional formula for `pepEval`. -/
lemma pepEval_def (v : EuclideanSpace ℝ p) (M : Matrix.SymmFrobenius n)
    (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n) :
    pepEval v M F G = inner ℝ F v + inner ℝ G M := by
  unfold pepEval
  rfl

/-- Evaluation of `pepEval` at `(0, 0)` vanishes. -/
@[simp] lemma pepEval_zero_right (v : EuclideanSpace ℝ p) (M : Matrix.SymmFrobenius n) :
    pepEval v M 0 0 = 0 := by
  simp [pepEval_def]

/-- Additivity of `pepEval` in the primal pair `(F, G)`. -/
lemma pepEval_add_right (v : EuclideanSpace ℝ p) (M : Matrix.SymmFrobenius n)
    (F₁ F₂ : EuclideanSpace ℝ p) (G₁ G₂ : Matrix.SymmFrobenius n) :
    pepEval v M (F₁ + F₂) (G₁ + G₂) = pepEval v M F₁ G₁ + pepEval v M F₂ G₂ := by
  simp only [pepEval_def, inner_add_left]
  ring

/-- Scalar homogeneity of `pepEval` in the primal pair `(F, G)`. -/
lemma pepEval_smul_right (v : EuclideanSpace ℝ p) (M : Matrix.SymmFrobenius n) (r : ℝ)
    (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n) :
    pepEval v M (r • F) (r • G) = r * pepEval v M F G := by
  simp only [pepEval_def, inner_smul_left, RCLike.conj_to_real]
  ring

end PepEval

section PrimalAPI

variable {p n κ ι : Type*} [Fintype p] [Fintype n]

/-- Primal feasibility of `(F, G)` for a PEP with initialization `(vI, MI, Rsq)`, class
constraints `(vF, MF)`, and algorithm constraints `(vA, MA)`. -/
@[nolint defsWithUnderscore]
def pepPrimalFeasible
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n) : Prop :=
  G ∈ ProperCone.psdCone n ∧ pepEval vI MI F G ≤ Rsq ∧
    (∀ k, pepEval (vF k) (MF k) F G ≤ 0) ∧ (∀ l, pepEval (vA l) (MA l) F G ≤ 0)

/-- Definitional equality for `pepPrimalFeasible`. -/
lemma pepPrimalFeasible_def
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n) :
    pepPrimalFeasible vI MI vF MF vA MA Rsq F G =
      (G ∈ ProperCone.psdCone n ∧ pepEval vI MI F G ≤ Rsq ∧
        (∀ k, pepEval (vF k) (MF k) F G ≤ 0) ∧ (∀ l, pepEval (vA l) (MA l) F G ≤ 0)) := by
  unfold pepPrimalFeasible
  rfl

/-- Characterization of `pepPrimalFeasible`. -/
@[grind =] lemma pepPrimalFeasible_iff
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} {F : EuclideanSpace ℝ p} {G : Matrix.SymmFrobenius n} :
    pepPrimalFeasible vI MI vF MF vA MA Rsq F G ↔
      G ∈ ProperCone.psdCone n ∧ pepEval vI MI F G ≤ Rsq ∧
        (∀ k, pepEval (vF k) (MF k) F G ≤ 0) ∧ (∀ l, pepEval (vA l) (MA l) F G ≤ 0) := by
  unfold pepPrimalFeasible
  rfl

/-- Primal optimal value `sup {⟨F, vP⟩ + ⟨G, MP⟩}` over primal feasible `(F, G)` in `EReal`
(`⊥` when the primal feasible set is empty). -/
@[nolint defsWithUnderscore]
noncomputable def pepPrimalOptVal
    (vP : EuclideanSpace ℝ p) (MP : Matrix.SymmFrobenius n)
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) : EReal :=
  sSup {r : EReal | ∃ F G,
    pepPrimalFeasible vI MI vF MF vA MA Rsq F G ∧ r = (pepEval vP MP F G : EReal)}

/-- Definitional `sSup` formula for `pepPrimalOptVal`. -/
lemma pepPrimalOptVal_def
    (vP : EuclideanSpace ℝ p) (MP : Matrix.SymmFrobenius n)
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) :
    pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq =
      sSup {r : EReal | ∃ F G,
        pepPrimalFeasible vI MI vF MF vA MA Rsq F G ∧ r = (pepEval vP MP F G : EReal)} := by
  unfold pepPrimalOptVal
  rfl

/-- Every primal feasible point `(F, G)` lower-bounds `pepPrimalOptVal`. -/
theorem le_pepPrimalOptVal_of_feasible
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} {F : EuclideanSpace ℝ p} {G : Matrix.SymmFrobenius n}
    (hFG : pepPrimalFeasible vI MI vF MF vA MA Rsq F G) :
    (pepEval vP MP F G : EReal) ≤ pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq :=
  le_sSup ⟨F, G, hFG, rfl⟩

/-- Universal upper-bound characterization of `pepPrimalOptVal` in `EReal`. -/
theorem pepPrimalOptVal_le_iff
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} {u : EReal} :
    pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq ≤ u ↔
      ∀ F G, pepPrimalFeasible vI MI vF MF vA MA Rsq F G →
        (pepEval vP MP F G : EReal) ≤ u := by
  rw [pepPrimalOptVal_def, sSup_le_iff]
  refine ⟨fun h F G hFG ↦ h _ ⟨F, G, hFG, rfl⟩, ?_⟩
  rintro h _ ⟨F, G, hFG, rfl⟩
  exact h F G hFG

end PrimalAPI

section DualAPI

variable {p n κ ι : Type*} [Fintype n] [Fintype κ] [Fintype ι]

/-- Dual feasibility of multipliers `(τ, lamF, lamA)` for a PEP: nonnegativity of all
multipliers, vanishing of the combined function-value vector, and negative semidefiniteness of
the combined symmetric matrix. -/
@[nolint defsWithUnderscore]
def pepDualFeasible
    (vP : EuclideanSpace ℝ p) (MP : Matrix.SymmFrobenius n)
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (τ : ℝ) (lamF : κ → ℝ) (lamA : ι → ℝ) : Prop :=
  0 ≤ τ ∧ (∀ k, 0 ≤ lamF k) ∧ (∀ l, 0 ≤ lamA l) ∧
    vP - τ • vI - ∑ k, lamF k • vF k - ∑ l, lamA l • vA l = 0 ∧
    -(MP - τ • MI - ∑ k, lamF k • MF k - ∑ l, lamA l • MA l) ∈ ProperCone.psdCone n

/-- Definitional equality for `pepDualFeasible`. -/
lemma pepDualFeasible_def
    (vP : EuclideanSpace ℝ p) (MP : Matrix.SymmFrobenius n)
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (τ : ℝ) (lamF : κ → ℝ) (lamA : ι → ℝ) :
    pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA =
      (0 ≤ τ ∧ (∀ k, 0 ≤ lamF k) ∧ (∀ l, 0 ≤ lamA l) ∧
        vP - τ • vI - ∑ k, lamF k • vF k - ∑ l, lamA l • vA l = 0 ∧
        -(MP - τ • MI - ∑ k, lamF k • MF k - ∑ l, lamA l • MA l) ∈ ProperCone.psdCone n) := by
  unfold pepDualFeasible
  rfl

/-- Characterization of `pepDualFeasible`. -/
@[grind =] lemma pepDualFeasible_iff
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {τ : ℝ} {lamF : κ → ℝ} {lamA : ι → ℝ} :
    pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA ↔
      0 ≤ τ ∧ (∀ k, 0 ≤ lamF k) ∧ (∀ l, 0 ≤ lamA l) ∧
        vP - τ • vI - ∑ k, lamF k • vF k - ∑ l, lamA l • vA l = 0 ∧
        -(MP - τ • MI - ∑ k, lamF k • MF k - ∑ l, lamA l • MA l) ∈ ProperCone.psdCone n := by
  unfold pepDualFeasible
  rfl

/-- Dual optimal value `inf {τ * Rsq}` over dual feasible `(τ, lamF, lamA)` in `EReal` (`⊤` when
the dual feasible set is empty). -/
@[nolint defsWithUnderscore]
noncomputable def pepDualOptVal
    (vP : EuclideanSpace ℝ p) (MP : Matrix.SymmFrobenius n)
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) : EReal :=
  sInf {r : EReal | ∃ τ lamF lamA,
    pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA ∧ r = (τ * Rsq : EReal)}

/-- Definitional `sInf` formula for `pepDualOptVal`. -/
lemma pepDualOptVal_def
    (vP : EuclideanSpace ℝ p) (MP : Matrix.SymmFrobenius n)
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) :
    pepDualOptVal vP MP vI MI vF MF vA MA Rsq =
      sInf {r : EReal | ∃ τ lamF lamA,
        pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA ∧ r = (τ * Rsq : EReal)} := by
  unfold pepDualOptVal
  rfl

/-- Every dual feasible triple `(τ, lamF, lamA)` upper-bounds `pepDualOptVal`. -/
theorem pepDualOptVal_le_of_feasible
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq τ : ℝ} {lamF : κ → ℝ} {lamA : ι → ℝ}
    (hdual : pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA) :
    pepDualOptVal vP MP vI MI vF MF vA MA Rsq ≤ (τ * Rsq : EReal) :=
  sInf_le ⟨τ, lamF, lamA, hdual, rfl⟩

/-- Universal lower-bound characterization of `pepDualOptVal` in `EReal`. -/
theorem le_pepDualOptVal_iff
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} {u : EReal} :
    u ≤ pepDualOptVal vP MP vI MI vF MF vA MA Rsq ↔
      ∀ τ lamF lamA, pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA →
        u ≤ (τ * Rsq : EReal) := by
  rw [pepDualOptVal_def, le_sInf_iff]
  refine ⟨fun h τ lamF lamA hd ↦ h _ ⟨τ, lamF, lamA, hd, rfl⟩, ?_⟩
  rintro h _ ⟨τ, lamF, lamA, hd, rfl⟩
  exact h τ lamF lamA hd

end DualAPI

section WeakDuality

variable {p n κ ι : Type*} [Fintype p] [Fintype n] [Fintype κ] [Fintype ι]

/-- Lagrangian functional associated with a primal PEP and dual multipliers `(τ, lamF, lamA)`. -/
@[nolint defsWithUnderscore]
noncomputable def pepLagrangian
    (vP : EuclideanSpace ℝ p) (MP : Matrix.SymmFrobenius n)
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n)
    (τ : ℝ) (lamF : κ → ℝ) (lamA : ι → ℝ) : ℝ :=
  pepEval vP MP F G - τ * (pepEval vI MI F G - Rsq) -
    ∑ k, lamF k * pepEval (vF k) (MF k) F G -
    ∑ l, lamA l * pepEval (vA l) (MA l) F G

/-- Definitional formula for `pepLagrangian`. -/
lemma pepLagrangian_def
    (vP : EuclideanSpace ℝ p) (MP : Matrix.SymmFrobenius n)
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n)
    (τ : ℝ) (lamF : κ → ℝ) (lamA : ι → ℝ) :
    pepLagrangian vP MP vI MI vF MF vA MA Rsq F G τ lamF lamA =
      pepEval vP MP F G - τ * (pepEval vI MI F G - Rsq) -
        ∑ k, lamF k * pepEval (vF k) (MF k) F G -
        ∑ l, lamA l * pepEval (vA l) (MA l) F G := by
  unfold pepLagrangian
  rfl

/-- Exact algebraic rearrangement of `pepLagrangian` grouping terms linearly in `F` and `G`. -/
theorem pepLagrangian_eq_rearranged
    (vP : EuclideanSpace ℝ p) (MP : Matrix.SymmFrobenius n)
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n)
    (τ : ℝ) (lamF : κ → ℝ) (lamA : ι → ℝ) :
    pepLagrangian vP MP vI MI vF MF vA MA Rsq F G τ lamF lamA =
      τ * Rsq +
        inner ℝ F (vP - τ • vI - ∑ k, lamF k • vF k - ∑ l, lamA l • vA l) +
        inner ℝ G (MP - τ • MI - ∑ k, lamF k • MF k - ∑ l, lamA l • MA l) := by
  simp only [pepLagrangian_def, pepEval_def, inner_sub_right, inner_smul_right, inner_sum,
    mul_add, Finset.sum_add_distrib]
  ring

/-- **PEP residual decomposition identity**: for any dual feasible `(τ, lamF, lamA)` and any
`(F, G)`, the difference between the performance metric and `τ` times the initialization
functional equals the dual-weighted sum of class and algorithm constraints minus the Frobenius
pairing of `G` with the positive semidefinite dual residual matrix. -/
theorem pep_residual_identity
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {τ : ℝ} {lamF : κ → ℝ} {lamA : ι → ℝ}
    (hdual : pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA)
    (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n) :
    pepEval vP MP F G - τ * pepEval vI MI F G =
      (∑ k, lamF k * pepEval (vF k) (MF k) F G + ∑ l, lamA l * pepEval (vA l) (MA l) F G) -
        inner ℝ G (-(MP - τ • MI - ∑ k, lamF k • MF k - ∑ l, lamA l • MA l)) := by
  have hL := pepLagrangian_eq_rearranged vP MP vI MI vF MF vA MA 0 F G τ lamF lamA
  rw [pepLagrangian_def, sub_zero, mul_zero, zero_add, hdual.2.2.2.1, inner_zero_right,
    zero_add] at hL
  rw [inner_neg_right]
  linarith

/-- **Generic PEP proof inequality**: for any dual feasible `(τ, lamF, lamA)`, any `F`, and any
`G ∈ ProperCone.psdCone n`, discarding the nonpositive residual `-⟨G, S⟩` bounds
`pepEval vP MP F G - τ * pepEval vI MI F G` by the dual-weighted combination of class and
algorithm constraints. -/
theorem pep_generic_proof_le
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {τ : ℝ} {lamF : κ → ℝ} {lamA : ι → ℝ}
    (hdual : pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA)
    (F : EuclideanSpace ℝ p) {G : Matrix.SymmFrobenius n} (hG : G ∈ ProperCone.psdCone n) :
    pepEval vP MP F G - τ * pepEval vI MI F G ≤
      ∑ k, lamF k * pepEval (vF k) (MF k) F G + ∑ l, lamA l * pepEval (vA l) (MA l) F G := by
  rw [pep_residual_identity hdual F G]
  have hS : 0 ≤ inner ℝ G (-(MP - τ • MI - ∑ k, lamF k • MF k - ∑ l, lamA l • MA l)) :=
    ProperCone.inner_nonneg_of_mem_psdCone hG hdual.2.2.2.2
  linarith

/-- For any primal feasible `(F, G)` and dual feasible `(τ, lamF, lamA)`, the performance
metric is bounded by `τ` times the initialization functional. -/
theorem pep_generic_proof_nonpos_of_feasible
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} {F : EuclideanSpace ℝ p} {G : Matrix.SymmFrobenius n}
    {τ : ℝ} {lamF : κ → ℝ} {lamA : ι → ℝ}
    (hprimal : pepPrimalFeasible vI MI vF MF vA MA Rsq F G)
    (hdual : pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA) :
    pepEval vP MP F G - τ * pepEval vI MI F G ≤ 0 := by
  have hgen := pep_generic_proof_le hdual F hprimal.1
  have hF : ∑ k, lamF k * pepEval (vF k) (MF k) F G ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hdual.2.1 k) (hprimal.2.2.1 k)
  have hA : ∑ l, lamA l * pepEval (vA l) (MA l) F G ≤ 0 :=
    Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hdual.2.2.1 l) (hprimal.2.2.2 l)
  linarith

/-- Pointwise weak duality for PEPs: every primal feasible `(F, G)` and dual feasible
`(τ, lamF, lamA)` satisfy `pepEval vP MP F G ≤ τ * Rsq`. -/
theorem pep_weak_duality
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} {F : EuclideanSpace ℝ p} {G : Matrix.SymmFrobenius n}
    {τ : ℝ} {lamF : κ → ℝ} {lamA : ι → ℝ}
    (hprimal : pepPrimalFeasible vI MI vF MF vA MA Rsq F G)
    (hdual : pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA) :
    pepEval vP MP F G ≤ τ * Rsq := by
  have h1 := pep_generic_proof_nonpos_of_feasible hprimal hdual
  have h2 : τ * pepEval vI MI F G ≤ τ * Rsq := mul_le_mul_of_nonneg_left hprimal.2.1 hdual.1
  linarith

/-- Unconditional weak duality in `EReal`: `pepPrimalOptVal ≤ pepDualOptVal`. -/
theorem pepPrimalOptVal_le_pepDualOptVal
    (vP : EuclideanSpace ℝ p) (MP : Matrix.SymmFrobenius n)
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) :
    pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq ≤
      pepDualOptVal vP MP vI MI vF MF vA MA Rsq :=
  le_pepDualOptVal_iff.mpr fun _ _ _ hdual ↦
    pepPrimalOptVal_le_iff.mpr fun _ _ hprimal ↦
      EReal.coe_le_coe_iff.mpr (pep_weak_duality hprimal hdual)

end WeakDuality

end Papers.arxiv_2310_02015
