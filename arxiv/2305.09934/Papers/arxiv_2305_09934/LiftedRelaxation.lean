module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingzhe Xu, Cheng Lu, Zhibin Deng, Ya-Feng
   Liu, "New semidefinite relaxations for a class of complex quadratic programming problems",
   arXiv:2305.09934, https://arxiv.org/abs/2305.09934, DOI:
   https://doi.org/10.1007/s10898-023-01290-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09934.BilinearHull
public import Papers.arxiv_2305_09934.PhaseHull
public import Papers.arxiv_2305_09934.MatrixHelpers
import Mathlib.Analysis.Matrix.Order

/-!
# Lifted Semidefinite Relaxations for Complex Quadratic Programming

This module formalizes the lifted matrix formulations and enhanced semidefinite relaxations for
nonconvex complex quadratic programming problems with modulus and pairwise phase-difference
constraints, together with the rank-one equivalence between `(CQP)` and `(CQP2)`, the relaxation
inclusion chain `(CQP) → (CQP3) → (ECSDP1) → (CSDP)`, and a non-degenerate joint feasibility
witness.

## Main declarations

- **Original problem `(CQP)`**:
  `Papers.arxiv_2305_09934.IsCQPFeasible`, `Papers.arxiv_2305_09934.isCQPFeasible_def`,
  `Papers.arxiv_2305_09934.isCQPFeasible_iff`, `Papers.arxiv_2305_09934.cqpFeasibleSet`,
  `Papers.arxiv_2305_09934.cqpFeasibleSet_def`,
  `Papers.arxiv_2305_09934.mem_cqpFeasibleSet_iff`,
  `Papers.arxiv_2305_09934.cqpObjValues`, `Papers.arxiv_2305_09934.cqpObjValues_def`,
  `Papers.arxiv_2305_09934.mem_cqpObjValues_iff`.
- **Rank-one lifted formulation `(CQP2)` and equivalence**:
  `Papers.arxiv_2305_09934.IsCQP2Feasible`, `Papers.arxiv_2305_09934.isCQP2Feasible_def`,
  `Papers.arxiv_2305_09934.isCQP2Feasible_iff`, `Papers.arxiv_2305_09934.cqp2FeasibleSet`,
  `Papers.arxiv_2305_09934.cqp2FeasibleSet_def`,
  `Papers.arxiv_2305_09934.mem_cqp2FeasibleSet_iff`, `Papers.arxiv_2305_09934.cqp2ObjValues`,
  `Papers.arxiv_2305_09934.cqp2ObjValues_def`, `Papers.arxiv_2305_09934.mem_cqp2ObjValues_iff`,
  `Papers.arxiv_2305_09934.isCQP2Feasible_vecMulVec_of_isCQPFeasible`,
  `Papers.arxiv_2305_09934.exists_isCQPFeasible_of_isCQP2Feasible`,
  `Papers.arxiv_2305_09934.cqpObjValues_eq_cqp2ObjValues`.
- **Classical semidefinite relaxation `(CSDP)`**:
  `Papers.arxiv_2305_09934.IsCSDPFeasible`, `Papers.arxiv_2305_09934.isCSDPFeasible_def`,
  `Papers.arxiv_2305_09934.isCSDPFeasible_iff`, `Papers.arxiv_2305_09934.csdpFeasibleSet`,
  `Papers.arxiv_2305_09934.csdpFeasibleSet_def`,
  `Papers.arxiv_2305_09934.mem_csdpFeasibleSet_iff`, `Papers.arxiv_2305_09934.csdpObjValues`,
  `Papers.arxiv_2305_09934.csdpObjValues_def`, `Papers.arxiv_2305_09934.mem_csdpObjValues_iff`.
- **Polar-lifted formulation `(CQP3)` and enhanced relaxation `(ECSDP1)`**:
  `Papers.arxiv_2305_09934.IsCQP3Feasible`, `Papers.arxiv_2305_09934.isCQP3Feasible_def`,
  `Papers.arxiv_2305_09934.isCQP3Feasible_iff`, `Papers.arxiv_2305_09934.IsECSDP1Feasible`,
  `Papers.arxiv_2305_09934.isECSDP1Feasible_def`,
  `Papers.arxiv_2305_09934.isECSDP1Feasible_iff`,
  `Papers.arxiv_2305_09934.ecsdp1FeasibleSet`,
  `Papers.arxiv_2305_09934.ecsdp1FeasibleSet_def`,
  `Papers.arxiv_2305_09934.mem_ecsdp1FeasibleSet_iff`,
  `Papers.arxiv_2305_09934.ecsdp1ObjValues`, `Papers.arxiv_2305_09934.ecsdp1ObjValues_def`,
  `Papers.arxiv_2305_09934.mem_ecsdp1ObjValues_iff`.
- **Relaxation hierarchy and non-vacuity witness**:
  `Papers.arxiv_2305_09934.isCQP3Feasible_of_isCQPFeasible`,
  `Papers.arxiv_2305_09934.isECSDP1Feasible_of_isCQP3Feasible`,
  `Papers.arxiv_2305_09934.isCSDPFeasible_of_isECSDP1Feasible`,
  `Papers.arxiv_2305_09934.cqpObjValues_subset_ecsdp1ObjValues`,
  `Papers.arxiv_2305_09934.ecsdp1ObjValues_subset_csdpObjValues`,
  `Papers.arxiv_2305_09934.liftedRelaxation_nonempty_witness`.

## Source correspondence

Anchored to `CSDR.tex` (`arXiv:2305.09934v1`):

- `\label{CQP}` (Section 1, lines 117–128):
  `Papers.arxiv_2305_09934.IsCQPFeasible`, `Papers.arxiv_2305_09934.cqpFeasibleSet`,
  `Papers.arxiv_2305_09934.cqpObjValues`.
- `\label{CQP2}` (Section 2, lines 158–166): `Papers.arxiv_2305_09934.IsCQP2Feasible`,
  `Papers.arxiv_2305_09934.cqp2FeasibleSet`, `Papers.arxiv_2305_09934.cqp2ObjValues`,
  `Papers.arxiv_2305_09934.isCQP2Feasible_vecMulVec_of_isCQPFeasible`,
  `Papers.arxiv_2305_09934.exists_isCQPFeasible_of_isCQP2Feasible`,
  `Papers.arxiv_2305_09934.cqpObjValues_eq_cqp2ObjValues`.
- `\label{CSDP}` (Section 2, lines 169–176): `Papers.arxiv_2305_09934.IsCSDPFeasible`,
  `Papers.arxiv_2305_09934.csdpFeasibleSet`, `Papers.arxiv_2305_09934.csdpObjValues`.
- `\label{CQP3}` (Section 2, lines 192–200): `Papers.arxiv_2305_09934.IsCQP3Feasible`,
  `Papers.arxiv_2305_09934.isCQP3Feasible_of_isCQPFeasible`.
- `\label{ECSDP}` (Section 2, lines 272–281): `Papers.arxiv_2305_09934.IsECSDP1Feasible`,
  `Papers.arxiv_2305_09934.ecsdp1FeasibleSet`, `Papers.arxiv_2305_09934.ecsdp1ObjValues`,
  `Papers.arxiv_2305_09934.isECSDP1Feasible_of_isCQP3Feasible`,
  `Papers.arxiv_2305_09934.isCSDPFeasible_of_isECSDP1Feasible`,
  `Papers.arxiv_2305_09934.cqpObjValues_subset_ecsdp1ObjValues`,
  `Papers.arxiv_2305_09934.ecsdp1ObjValues_subset_csdpObjValues`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_09934

open Matrix
open scoped ComplexOrder

/-! ### Problem formulations `(CQP)` and `(CQP2)` -/

section CQPAndCQP2

/-- Feasibility predicate for the complex quadratic program `(CQP)` with quadratic constraints
`quadForm (Q k) x ≤ b k`, modulus bounds `l i ≤ ‖x i‖ ≤ u i`, and guarded pairwise phase-difference
constraints `phaseMem (x i * star (x j)) (A i j)` on `E`. -/
def IsCQPFeasible {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ)
    (x : Fin n → ℂ) : Prop :=
  (∀ k, quadForm (Q k) x ≤ b k) ∧
    (∀ i, l i ≤ ‖x i‖ ∧ ‖x i‖ ≤ u i) ∧
    (∀ p ∈ E, phaseMem (x p.1 * star (x p.2)) (A p.1 p.2))

/-- Definitional equality for `Papers.arxiv_2305_09934.IsCQPFeasible`. -/
lemma isCQPFeasible_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ)
    (x : Fin n → ℂ) :
    IsCQPFeasible Q b l u E A x =
      ((∀ k, quadForm (Q k) x ≤ b k) ∧
        (∀ i, l i ≤ ‖x i‖ ∧ ‖x i‖ ≤ u i) ∧
        (∀ p ∈ E, phaseMem (x p.1 * star (x p.2)) (A p.1 p.2))) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsCQPFeasible`. -/
@[simp, grind =]
lemma isCQPFeasible_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {x : Fin n → ℂ} :
    IsCQPFeasible Q b l u E A x ↔
      (∀ k, quadForm (Q k) x ≤ b k) ∧
        (∀ i, l i ≤ ‖x i‖ ∧ ‖x i‖ ≤ u i) ∧
        (∀ p ∈ E, phaseMem (x p.1 * star (x p.2)) (A p.1 p.2)) :=
  Iff.rfl

/-- Feasible set of the complex quadratic program `(CQP)`. -/
def cqpFeasibleSet {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    Set (Fin n → ℂ) :=
  {x | IsCQPFeasible Q b l u E A x}

/-- Definitional equality for `Papers.arxiv_2305_09934.cqpFeasibleSet`. -/
lemma cqpFeasibleSet_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    cqpFeasibleSet Q b l u E A = {x | IsCQPFeasible Q b l u E A x} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.cqpFeasibleSet`. -/
@[simp, grind =]
lemma mem_cqpFeasibleSet_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {x : Fin n → ℂ} :
    x ∈ cqpFeasibleSet Q b l u E A ↔ IsCQPFeasible Q b l u E A x :=
  Iff.rfl

/-- Set of objective values of `(CQP)` with objective matrix `Q₀`. -/
noncomputable def cqpObjValues {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) : Set ℝ :=
  quadForm Q₀ '' cqpFeasibleSet Q b l u E A

/-- Definitional equality for `Papers.arxiv_2305_09934.cqpObjValues`. -/
lemma cqpObjValues_def {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    cqpObjValues Q₀ Q b l u E A = quadForm Q₀ '' cqpFeasibleSet Q b l u E A := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.cqpObjValues`. -/
@[simp, grind =]
lemma mem_cqpObjValues_iff {n m : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ} {v : ℝ} :
    v ∈ cqpObjValues Q₀ Q b l u E A ↔
      ∃ x ∈ cqpFeasibleSet Q b l u E A, quadForm Q₀ x = v :=
  Iff.rfl

/-- Feasibility predicate for the rank-one lifted matrix formulation `(CQP2)`. -/
def IsCQP2Feasible {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.IsHermitian ∧
    (∀ k, frobInner (Q k) X ≤ b k) ∧
    (∀ i, (l i) ^ 2 ≤ (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
    (∀ p ∈ E, phaseMem (X p.1 p.2) (A p.1 p.2)) ∧
    X.rank = 1

/-- Definitional equality for `Papers.arxiv_2305_09934.IsCQP2Feasible`. -/
lemma isCQP2Feasible_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    IsCQP2Feasible Q b l u E A X =
      (X.IsHermitian ∧
        (∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        (∀ p ∈ E, phaseMem (X p.1 p.2) (A p.1 p.2)) ∧
        X.rank = 1) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsCQP2Feasible`. -/
@[simp, grind =]
lemma isCQP2Feasible_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} :
    IsCQP2Feasible Q b l u E A X ↔
      X.IsHermitian ∧
        (∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        (∀ p ∈ E, phaseMem (X p.1 p.2) (A p.1 p.2)) ∧
        X.rank = 1 :=
  Iff.rfl

/-- Feasible set of the rank-one lifted matrix formulation `(CQP2)`. -/
def cqp2FeasibleSet {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | IsCQP2Feasible Q b l u E A X}

/-- Definitional equality for `Papers.arxiv_2305_09934.cqp2FeasibleSet`. -/
lemma cqp2FeasibleSet_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    cqp2FeasibleSet Q b l u E A = {X | IsCQP2Feasible Q b l u E A X} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.cqp2FeasibleSet`. -/
@[simp, grind =]
lemma mem_cqp2FeasibleSet_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ cqp2FeasibleSet Q b l u E A ↔ IsCQP2Feasible Q b l u E A X :=
  Iff.rfl

/-- Set of objective values of `(CQP2)` with objective matrix `Q₀`. -/
noncomputable def cqp2ObjValues {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) : Set ℝ :=
  frobInner Q₀ '' cqp2FeasibleSet Q b l u E A

/-- Definitional equality for `Papers.arxiv_2305_09934.cqp2ObjValues`. -/
lemma cqp2ObjValues_def {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    cqp2ObjValues Q₀ Q b l u E A = frobInner Q₀ '' cqp2FeasibleSet Q b l u E A := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.cqp2ObjValues`. -/
@[simp, grind =]
lemma mem_cqp2ObjValues_iff {n m : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ} {v : ℝ} :
    v ∈ cqp2ObjValues Q₀ Q b l u E A ↔
      ∃ X ∈ cqp2FeasibleSet Q b l u E A, frobInner Q₀ X = v :=
  Iff.rfl

/-- Lifting any nonzero feasible vector `x` of `(CQP)` to `X = x xᴴ` produces a feasible matrix
for `(CQP2)` whenever the constraint matrices `Q k` are Hermitian and `0 ≤ l i`. -/
theorem isCQP2Feasible_vecMulVec_of_isCQPFeasible {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ} {x : Fin n → ℂ}
    (hQ : ∀ k, (Q k).IsHermitian) (hl : ∀ i, 0 ≤ l i) (hx0 : x ≠ 0)
    (hx : IsCQPFeasible Q b l u E A x) :
    IsCQP2Feasible Q b l u E A (Matrix.vecMulVec x (star x)) := by
  rcases hx with ⟨hquad, hmod, hphase⟩
  refine ⟨isHermitian_vecMulVec_star x, ?_, ?_, ?_, rank_vecMulVec_star_eq_one hx0⟩
  · intro k
    rw [frobInner_vecMulVec_star (hQ k) x]
    exact hquad k
  · intro i
    rw [re_vecMulVec_star_diag]
    obtain ⟨hli, hui⟩ := hmod i
    exact ⟨(sq_le_sq₀ (hl i) (norm_nonneg (x i))).mpr hli,
      (sq_le_sq₀ (norm_nonneg (x i)) ((norm_nonneg (x i)).trans hui)).mpr hui⟩
  · intro p hp
    simpa [Matrix.vecMulVec_apply] using hphase p hp

/-- Every feasible matrix `X` of `(CQP2)` with Hermitian constraint matrices `Q k` and bounds
`0 ≤ l i ≤ u i` factors as `X = x xᴴ` for a nonzero feasible vector `x` of `(CQP)`. -/
theorem exists_isCQPFeasible_of_isCQP2Feasible {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hQ : ∀ k, (Q k).IsHermitian) (hl : ∀ i, 0 ≤ l i) (hlu : ∀ i, l i ≤ u i)
    (hX : IsCQP2Feasible Q b l u E A X) :
    ∃ x : Fin n → ℂ, x ≠ 0 ∧ X = Matrix.vecMulVec x (star x) ∧ IsCQPFeasible Q b l u E A x := by
  rcases hX with ⟨hHerm, hquad, hdiag, hphase, hrank⟩
  have hcard : Fintype.card {i : Fin n // hHerm.eigenvalues i ≠ 0} = 1 := by
    rw [← hHerm.rank_eq_card_non_zero_eigs, hrank]
  obtain ⟨⟨i₀, hi₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hcard
  have heig_zero : ∀ j : Fin n, j ≠ i₀ → hHerm.eigenvalues j = 0 := by
    intro j hj
    by_contra hne
    exact hj (congrArg Subtype.val (huniq ⟨j, hne⟩))
  let U : Matrix (Fin n) (Fin n) ℂ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let v : Fin n → ℂ := fun i ↦ U i i₀
  have hv_ne : v ≠ 0 := by
    have hbasis_ne := hHerm.eigenvectorBasis.orthonormal.ne_zero i₀
    intro hv0
    apply hbasis_ne
    ext i
    exact congrFun hv0 i
  have hspec_entry : ∀ i j : Fin n,
      X i j = (hHerm.eigenvalues i₀ : ℂ) * v i * star (v j) := by
    intro i j
    have hspec : X = U * Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hHerm.spectral_theorem
    have hij := congrFun₂ hspec i j
    rw [Matrix.mul_apply] at hij
    simp only [Matrix.mul_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Matrix.conjTranspose_apply] at hij
    rw [hij, Finset.sum_eq_single i₀]
    · dsimp [v]
      ring
    · intro k _ hk
      rw [heig_zero k hk]
      simp
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i₀))
  have hv_ex : ∃ i₁ : Fin n, v i₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_ne (funext h)
  obtain ⟨i₁, hvi₁⟩ := hv_ex
  have hlambda_pos : 0 < hHerm.eigenvalues i₀ := by
    have hdiag_i₁ : 0 ≤ (X i₁ i₁).re := (sq_nonneg (l i₁)).trans (hdiag i₁).1
    have hre_eq : (X i₁ i₁).re = hHerm.eigenvalues i₀ * ‖v i₁‖ ^ 2 := by
      rw [hspec_entry i₁ i₁, mul_assoc, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_eq] at hdiag_i₁
    have hnorm_pos : 0 < ‖v i₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvi₁)
    have hlambda_nonneg : 0 ≤ hHerm.eigenvalues i₀ :=
      nonneg_of_mul_nonneg_left hdiag_i₁ hnorm_pos
    exact lt_of_le_of_ne hlambda_nonneg hi₀.symm
  let s : ℝ := Real.sqrt (hHerm.eigenvalues i₀)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hlambda_pos
  let x : Fin n → ℂ := fun i ↦ (s : ℂ) * v i
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hxi₁ : (s : ℂ) * v i₁ = 0 := congrFun hx0 i₁
    rcases mul_eq_zero.mp hxi₁ with hs0 | hv0
    · exact hs_pos.ne' (Complex.ofReal_eq_zero.mp hs0)
    · exact hvi₁ hv0
  have hX_eq : X = Matrix.vecMulVec x (star x) := by
    ext i j
    rw [hspec_entry i j, Matrix.vecMulVec_apply, Pi.star_apply]
    change (hHerm.eigenvalues i₀ : ℂ) * v i * star (v j) =
      ((s : ℂ) * v i) * star ((s : ℂ) * v j)
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hs_sq : ((s : ℂ) * (s : ℂ)) = (hHerm.eigenvalues i₀ : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hlambda_pos.le]
    calc
      (hHerm.eigenvalues i₀ : ℂ) * v i * (starRingEnd ℂ) (v j)
          = ((s : ℂ) * (s : ℂ)) * v i * (starRingEnd ℂ) (v j) := by rw [hs_sq]
      _ = (s : ℂ) * v i * ((s : ℂ) * (starRingEnd ℂ) (v j)) := by ring
  refine ⟨x, hx_ne, hX_eq, ?_, ?_, ?_⟩
  · intro k
    rw [← frobInner_vecMulVec_star (hQ k) x, ← hX_eq]
    exact hquad k
  · intro i
    have hre : (X i i).re = ‖x i‖ ^ 2 := by
      rw [hX_eq, re_vecMulVec_star_diag]
    obtain ⟨hli, hui⟩ := hdiag i
    rw [hre] at hli hui
    exact ⟨(sq_le_sq₀ (hl i) (norm_nonneg (x i))).mp hli,
      (sq_le_sq₀ (norm_nonneg (x i)) ((hl i).trans (hlu i))).mp hui⟩
  · intro p hp
    have hentry : x p.1 * star (x p.2) = X p.1 p.2 := by
      rw [hX_eq, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [hentry]
    exact hphase p hp

/-- When `Q₀` and every `Q k` are Hermitian, `0 ≤ l i ≤ u i` for all `i`, and at least one lower
modulus bound is strictly positive, `(CQP)` and `(CQP2)` have identical sets of objective values. -/
theorem cqpObjValues_eq_cqp2ObjValues {n m : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℂ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    (hQ₀ : Q₀.IsHermitian) (hQ : ∀ k, (Q k).IsHermitian)
    (hlu : ∀ i, 0 ≤ l i ∧ l i ≤ u i) (hl_pos : ∃ i, 0 < l i) :
    cqpObjValues Q₀ Q b l u E A = cqp2ObjValues Q₀ Q b l u E A := by
  ext v
  simp only [mem_cqpObjValues_iff, mem_cqp2ObjValues_iff, mem_cqpFeasibleSet_iff,
    mem_cqp2FeasibleSet_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i₀, hi₀⟩ := hl_pos
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hnorm : ‖x i₀‖ = 0 := by simp [hx0]
      linarith [(hx.2.1 i₀).1]
    refine ⟨Matrix.vecMulVec x (star x),
      isCQP2Feasible_vecMulVec_of_isCQPFeasible hQ (fun i ↦ (hlu i).1) hx_ne hx,
      frobInner_vecMulVec_star hQ₀ x⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨x, _, rfl, hx⟩ := exists_isCQPFeasible_of_isCQP2Feasible hQ
      (fun i ↦ (hlu i).1) (fun i ↦ (hlu i).2) hX
    exact ⟨x, hx, (frobInner_vecMulVec_star hQ₀ x).symm⟩

end CQPAndCQP2

/-! ### Semidefinite relaxations `(CSDP)`, `(CQP3)`, and `(ECSDP1)` -/

section Relaxations

/-- Feasibility predicate for the classical semidefinite relaxation `(CSDP)`. -/
def IsCSDPFeasible {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ k, frobInner (Q k) X ≤ b k) ∧
    (∀ i, (l i) ^ 2 ≤ (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
    X.PosSemidef

/-- Definitional equality for `Papers.arxiv_2305_09934.IsCSDPFeasible`. -/
lemma isCSDPFeasible_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    IsCSDPFeasible Q b l u X =
      ((∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        X.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsCSDPFeasible`. -/
@[simp, grind =]
lemma isCSDPFeasible_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℂ} :
    IsCSDPFeasible Q b l u X ↔
      (∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        X.PosSemidef :=
  Iff.rfl

/-- Feasible set of the classical semidefinite relaxation `(CSDP)`. -/
def csdpFeasibleSet {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | IsCSDPFeasible Q b l u X}

/-- Definitional equality for `Papers.arxiv_2305_09934.csdpFeasibleSet`. -/
lemma csdpFeasibleSet_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) :
    csdpFeasibleSet Q b l u = {X | IsCSDPFeasible Q b l u X} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.csdpFeasibleSet`. -/
@[simp, grind =]
lemma mem_csdpFeasibleSet_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ csdpFeasibleSet Q b l u ↔ IsCSDPFeasible Q b l u X :=
  Iff.rfl

/-- Set of objective values of `(CSDP)` with objective matrix `Q₀`. -/
noncomputable def csdpObjValues {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ) : Set ℝ :=
  frobInner Q₀ '' csdpFeasibleSet Q b l u

/-- Definitional equality for `Papers.arxiv_2305_09934.csdpObjValues`. -/
lemma csdpObjValues_def {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ) :
    csdpObjValues Q₀ Q b l u = frobInner Q₀ '' csdpFeasibleSet Q b l u := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.csdpObjValues`. -/
@[simp, grind =]
lemma mem_csdpObjValues_iff {n m : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ} {v : ℝ} :
    v ∈ csdpObjValues Q₀ Q b l u ↔
      ∃ X ∈ csdpFeasibleSet Q b l u, frobInner Q₀ X = v :=
  Iff.rfl

/-- Feasibility predicate for the nonconvex polar-lifted problem `(CQP3)` coupling the complex
positive-semidefinite matrix `X` with the real modulus-product matrix `R`. -/
def IsCQP3Feasible {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ k, frobInner (Q k) X ≤ b k) ∧
    (∀ i, (l i) ^ 2 ≤ (X i i).re ∧ (X i i).re = R i i ∧ R i i ≤ (u i) ^ 2) ∧
    (∀ p ∈ E, phaseMem (X p.1 p.2) (A p.1 p.2) ∧ ‖X p.1 p.2‖ = R p.1 p.2 ∧
      (R p.1 p.2) ^ 2 = R p.1 p.1 * R p.2 p.2) ∧
    X.PosSemidef

/-- Definitional equality for `Papers.arxiv_2305_09934.IsCQP3Feasible`. -/
lemma isCQP3Feasible_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) :
    IsCQP3Feasible Q b l u E A X R =
      ((∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ (X i i).re ∧ (X i i).re = R i i ∧ R i i ≤ (u i) ^ 2) ∧
        (∀ p ∈ E, phaseMem (X p.1 p.2) (A p.1 p.2) ∧ ‖X p.1 p.2‖ = R p.1 p.2 ∧
          (R p.1 p.2) ^ 2 = R p.1 p.1 * R p.2 p.2) ∧
        X.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsCQP3Feasible`. -/
@[simp, grind =]
lemma isCQP3Feasible_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ} :
    IsCQP3Feasible Q b l u E A X R ↔
      (∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ (X i i).re ∧ (X i i).re = R i i ∧ R i i ≤ (u i) ^ 2) ∧
        (∀ p ∈ E, phaseMem (X p.1 p.2) (A p.1 p.2) ∧ ‖X p.1 p.2‖ = R p.1 p.2 ∧
          (R p.1 p.2) ^ 2 = R p.1 p.1 * R p.2 p.2) ∧
        X.PosSemidef :=
  Iff.rfl

/-- Feasibility predicate for the enhanced semidefinite relaxation `(ECSDP1)` relaxing the pairwise
polar constraints via `convexHull ℝ (gSet ...)` and `convexHull ℝ (hSet ...)`. -/
def IsECSDP1Feasible {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ k, frobInner (Q k) X ≤ b k) ∧
    (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
    (∀ p ∈ E, X p.1 p.2 ∈ convexHull ℝ (gSet (A p.1 p.2) (R p.1 p.2))) ∧
    (∀ p ∈ E, (R p.1 p.1, R p.2 p.2, R p.1 p.2) ∈
      convexHull ℝ (hSet (l p.1) (u p.1) (l p.2) (u p.2))) ∧
    X.PosSemidef

/-- Definitional equality for `Papers.arxiv_2305_09934.IsECSDP1Feasible`. -/
lemma isECSDP1Feasible_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) :
    IsECSDP1Feasible Q b l u E A X R =
      ((∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        (∀ p ∈ E, X p.1 p.2 ∈ convexHull ℝ (gSet (A p.1 p.2) (R p.1 p.2))) ∧
        (∀ p ∈ E, (R p.1 p.1, R p.2 p.2, R p.1 p.2) ∈
          convexHull ℝ (hSet (l p.1) (u p.1) (l p.2) (u p.2))) ∧
        X.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsECSDP1Feasible`. -/
@[simp, grind =]
lemma isECSDP1Feasible_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ} :
    IsECSDP1Feasible Q b l u E A X R ↔
      (∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        (∀ p ∈ E, X p.1 p.2 ∈ convexHull ℝ (gSet (A p.1 p.2) (R p.1 p.2))) ∧
        (∀ p ∈ E, (R p.1 p.1, R p.2 p.2, R p.1 p.2) ∈
          convexHull ℝ (hSet (l p.1) (u p.1) (l p.2) (u p.2))) ∧
        X.PosSemidef :=
  Iff.rfl

/-- Feasible set of the enhanced semidefinite relaxation `(ECSDP1)`. -/
def ecsdp1FeasibleSet {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ) :=
  {XR | IsECSDP1Feasible Q b l u E A XR.1 XR.2}

/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdp1FeasibleSet`. -/
lemma ecsdp1FeasibleSet_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    ecsdp1FeasibleSet Q b l u E A = {XR | IsECSDP1Feasible Q b l u E A XR.1 XR.2} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.ecsdp1FeasibleSet`. -/
@[simp, grind =]
lemma mem_ecsdp1FeasibleSet_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {XR : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ} :
    XR ∈ ecsdp1FeasibleSet Q b l u E A ↔ IsECSDP1Feasible Q b l u E A XR.1 XR.2 :=
  Iff.rfl

/-- Set of objective values of `(ECSDP1)` with objective matrix `Q₀`. -/
noncomputable def ecsdp1ObjValues {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) : Set ℝ :=
  (fun XR ↦ frobInner Q₀ XR.1) '' ecsdp1FeasibleSet Q b l u E A

/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdp1ObjValues`. -/
lemma ecsdp1ObjValues_def {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    ecsdp1ObjValues Q₀ Q b l u E A =
      (fun XR ↦ frobInner Q₀ XR.1) '' ecsdp1FeasibleSet Q b l u E A := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.ecsdp1ObjValues`. -/
@[simp, grind =]
lemma mem_ecsdp1ObjValues_iff {n m : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ} {v : ℝ} :
    v ∈ ecsdp1ObjValues Q₀ Q b l u E A ↔
      ∃ XR ∈ ecsdp1FeasibleSet Q b l u E A, frobInner Q₀ XR.1 = v :=
  Iff.rfl

private lemma mem_gSet_of_norm_eq_of_phaseMem {A : Set ℝ} {z : ℂ} {r : ℝ}
    (hnorm : ‖z‖ = r) (hph : phaseMem z A) : z ∈ gSet A r := by
  have hr : 0 ≤ r := hnorm ▸ norm_nonneg z
  rcases hr.eq_or_lt with rfl | hrpos
  · have hz0 : z = 0 := norm_eq_zero.mp hnorm
    rw [hz0, gSet_zero]
    exact Set.mem_singleton 0
  · have hz : z ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hrpos)
    rw [mem_gSet_of_pos hrpos]
    exact ⟨hnorm, (phaseMem_of_ne_zero hz).mp hph⟩

/-- Lifting any feasible vector `x` of `(CQP)` to `X = x xᴴ` and `R = r rᵀ` with `r i = ‖x i‖`
produces a feasible pair `(X, R)` for `(CQP3)` when `Q k` are Hermitian and `0 ≤ l i`. -/
theorem isCQP3Feasible_of_isCQPFeasible {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ} {x : Fin n → ℂ}
    (hQ : ∀ k, (Q k).IsHermitian) (hl : ∀ i, 0 ≤ l i)
    (hx : IsCQPFeasible Q b l u E A x) :
    IsCQP3Feasible Q b l u E A
      (Matrix.vecMulVec x (star x)) (Matrix.vecMulVec (fun i ↦ ‖x i‖) (fun i ↦ ‖x i‖)) := by
  rcases hx with ⟨hquad, hmod, hphase⟩
  refine ⟨?_, ?_, ?_, posSemidef_vecMulVec_star x⟩
  · intro k
    rw [frobInner_vecMulVec_star (hQ k) x]
    exact hquad k
  · intro i
    rw [re_vecMulVec_star_diag, Matrix.vecMulVec_apply, ← sq]
    obtain ⟨hli, hui⟩ := hmod i
    exact ⟨(sq_le_sq₀ (hl i) (norm_nonneg (x i))).mpr hli, rfl,
      (sq_le_sq₀ (norm_nonneg (x i)) ((norm_nonneg (x i)).trans hui)).mpr hui⟩
  · intro p hp
    refine ⟨by simpa [Matrix.vecMulVec_apply] using hphase p hp, ?_, ?_⟩
    · simp [Matrix.vecMulVec_apply]
    · simp only [Matrix.vecMulVec_apply]
      ring

/-- Every feasible solution `(X, R)` of `(CQP3)` is feasible for the convexified relaxation
`(ECSDP1)`. -/
theorem isECSDP1Feasible_of_isCQP3Feasible {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ}
    (h : IsCQP3Feasible Q b l u E A X R) :
    IsECSDP1Feasible Q b l u E A X R := by
  rcases h with ⟨hquad, hdiag, hpair, hpsd⟩
  refine ⟨hquad, ?_, ?_, ?_, hpsd⟩
  · intro i
    obtain ⟨hli, heq, hui⟩ := hdiag i
    exact ⟨heq ▸ hli, heq.symm, heq.symm ▸ hui⟩
  · intro p hp
    obtain ⟨hph, hnorm, _⟩ := hpair p hp
    exact subset_convexHull ℝ _ (mem_gSet_of_norm_eq_of_phaseMem hnorm hph)
  · intro p hp
    obtain ⟨_, hnorm, hsq⟩ := hpair p hp
    obtain ⟨hli1, heq1, hui1⟩ := hdiag p.1
    obtain ⟨hli2, heq2, hui2⟩ := hdiag p.2
    refine subset_convexHull ℝ _ (mem_hSet_iff.mpr ?_)
    exact ⟨heq1 ▸ hli1, hui1, heq2 ▸ hli2, hui2, hnorm ▸ norm_nonneg (X p.1 p.2), hsq⟩

/-- Projecting any feasible pair `(X, R)` of `(ECSDP1)` onto `X` yields a feasible solution of
the classical semidefinite relaxation `(CSDP)`. -/
theorem isCSDPFeasible_of_isECSDP1Feasible {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ}
    (h : IsECSDP1Feasible Q b l u E A X R) :
    IsCSDPFeasible Q b l u X := by
  rcases h with ⟨hquad, hdiag, _, _, hpsd⟩
  refine ⟨hquad, fun i ↦ ?_, hpsd⟩
  obtain ⟨hli, heq, hui⟩ := hdiag i
  exact ⟨heq ▸ hli, hui⟩

/-- When `Q₀` and all `Q k` are Hermitian and `0 ≤ l i`, the objective values of `(CQP)` are
contained in the objective values of `(ECSDP1)`. -/
theorem cqpObjValues_subset_ecsdp1ObjValues {n m : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℂ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    (hQ₀ : Q₀.IsHermitian) (hQ : ∀ k, (Q k).IsHermitian) (hl : ∀ i, 0 ≤ l i) :
    cqpObjValues Q₀ Q b l u E A ⊆ ecsdp1ObjValues Q₀ Q b l u E A := by
  rintro v ⟨x, hx, rfl⟩
  refine ⟨(Matrix.vecMulVec x (star x), Matrix.vecMulVec (fun i ↦ ‖x i‖) (fun i ↦ ‖x i‖)),
    isECSDP1Feasible_of_isCQP3Feasible (isCQP3Feasible_of_isCQPFeasible hQ hl hx),
    frobInner_vecMulVec_star hQ₀ x⟩

/-- The objective values of `(ECSDP1)` are contained in the objective values of `(CSDP)`. -/
theorem ecsdp1ObjValues_subset_csdpObjValues {n m : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) (Q : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (b : Fin m → ℝ) (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    ecsdp1ObjValues Q₀ Q b l u E A ⊆ csdpObjValues Q₀ Q b l u := by
  rintro v ⟨⟨X, R⟩, hXR, rfl⟩
  exact ⟨X, isCSDPFeasible_of_isECSDP1Feasible hXR, rfl⟩

/-- Non-degenerate joint feasibility witness on `Fin 2` with strictly positive distinct modulus
bounds `0 < l i < u i`, non-diagonal complex Hermitian objective and constraint matrices, a
non-real feasible vector `x`, and simultaneous feasibility across `(CQP)`, `(CQP2)`, `(CQP3)`,
`(ECSDP1)`, and `(CSDP)`. -/
theorem liftedRelaxation_nonempty_witness :
    ∃ (Q₀ : Matrix (Fin 2) (Fin 2) ℂ) (Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (b : Fin 1 → ℝ) (l u : Fin 2 → ℝ) (E : Set (Fin 2 × Fin 2))
      (A : Fin 2 → Fin 2 → Set ℝ) (x : Fin 2 → ℂ)
      (X : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      Q₀.IsHermitian ∧ Q₀ 0 1 ≠ 0 ∧
      (∀ k, (Q k).IsHermitian) ∧ Q 0 0 1 ≠ 0 ∧
      (∀ i, 0 < l i ∧ l i < u i) ∧
      E.Nonempty ∧ (∀ p ∈ E, (A p.1 p.2).Nonempty) ∧
      (x 0).im ≠ 0 ∧
      IsCQPFeasible Q b l u E A x ∧
      IsCQP2Feasible Q b l u E A X ∧
      IsCQP3Feasible Q b l u E A X R ∧
      IsECSDP1Feasible Q b l u E A X R ∧
      IsCSDPFeasible Q b l u X ∧
      (cqpObjValues Q₀ Q b l u E A).Nonempty := by
  let Q₀ : Matrix (Fin 2) (Fin 2) ℂ := !![2, Complex.I; -Complex.I, 2]
  let Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Q₀
  let b : Fin 1 → ℝ := fun _ ↦ 10
  let l : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let u : Fin 2 → ℝ := fun _ ↦ 2
  let E : Set (Fin 2 × Fin 2) := {(0, 1)}
  let A : Fin 2 → Fin 2 → Set ℝ := fun _ _ ↦ Set.Icc 0 Real.pi
  let x : Fin 2 → ℂ := ![Complex.I, 1]
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec x (star x)
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec (fun i ↦ ‖x i‖) (fun i ↦ ‖x i‖)
  have hQ₀_herm : Q₀.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q₀]
  have hQ₀_off : Q₀ 0 1 ≠ 0 := by simp [Q₀]
  have hl_pos : ∀ i, 0 ≤ l i := fun _ ↦ by norm_num [l]
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h1 : x 1 = 0 := congrFun hx0 1
    simp [x] at h1
  have hquad_x : quadForm Q₀ x ≤ 10 := by
    rw [quadForm_def]
    simp only [Q₀, x, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, Complex.star_def, Complex.conj_I]
    norm_num [Complex.I_mul_I]
  have hx_cqp : IsCQPFeasible Q b l u E A x := by
    refine ⟨fun _ ↦ hquad_x, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [l, u, x] <;> norm_num
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      rw [phaseMem_def, argMem_iff]
      right
      refine ⟨0, ?_⟩
      have hprod : x 0 * star (x 1) = Complex.I := by simp [x]
      rw [hprod, Complex.arg_I]
      simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, A, Set.mem_Icc]
      exact ⟨by positivity, half_le_self Real.pi_pos.le⟩
  have hX_cqp2 : IsCQP2Feasible Q b l u E A X :=
    isCQP2Feasible_vecMulVec_of_isCQPFeasible (fun _ ↦ hQ₀_herm) hl_pos hx_ne hx_cqp
  have hXR_cqp3 : IsCQP3Feasible Q b l u E A X R :=
    isCQP3Feasible_of_isCQPFeasible (fun _ ↦ hQ₀_herm) hl_pos hx_cqp
  have hXR_ecsdp1 : IsECSDP1Feasible Q b l u E A X R :=
    isECSDP1Feasible_of_isCQP3Feasible hXR_cqp3
  have hX_csdp : IsCSDPFeasible Q b l u X :=
    isCSDPFeasible_of_isECSDP1Feasible hXR_ecsdp1
  refine ⟨Q₀, Q, b, l, u, E, A, x, X, R, hQ₀_herm, hQ₀_off, fun _ ↦ hQ₀_herm, hQ₀_off,
    fun _ ↦ by norm_num [l, u], ⟨(0, 1), rfl⟩, fun _ _ ↦ ⟨0, by simp [A, Real.pi_pos.le]⟩,
    by simp [x], hx_cqp, hX_cqp2, hXR_cqp3, hXR_ecsdp1, hX_csdp,
    ⟨quadForm Q₀ x, ⟨x, hx_cqp, rfl⟩⟩⟩

end Relaxations

end Papers.arxiv_2305_09934
