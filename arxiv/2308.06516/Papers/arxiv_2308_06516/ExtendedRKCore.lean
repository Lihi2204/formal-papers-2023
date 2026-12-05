module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert I McLachlan, "Runge--Kutta methods
   determined from extended phase space methods for Hamiltonian systems", arXiv:2308.06516,
   https://arxiv.org/abs/2308.06516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Monoimplicit

/-!
# Extended Runge–Kutta Tableaus, Auxiliary-Slope Elimination, and Affine Equivariance

Formalization of Section 3 (Definition 1, auxiliary-slope elimination to standard
`ButcherTableau s`, Banach-space smooth local step solvability, and Proposition 2 on Munthe-Kaas
affine equivariance) of Robert I McLachlan, *"Runge--Kutta methods determined from extended phase
space methods for Hamiltonian systems"*, `arXiv:2308.06516v1`.

## Main declarations

- `Papers.arxiv_2308_06516.ExtendedRKTableau`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.HasFullRankConstraints`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.hasFullRankConstraints_iff_rank`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.stageEval`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.stepOut`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.IsStageSlopeSolution`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.IsExtendedStep`: Definition 1 parameter tableau
  `(A, b, d)`, full-rank constraint condition, and stage-slope semantics over real modules.
- `Papers.arxiv_2308_06516.ExtendedRKTableau.auxIndex`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.stageMatrixBlock`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.auxMatrixBlock`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.stageConstraintBlock`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.auxConstraintBlock`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.stageWeights`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.auxWeights`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.hasFullRankConstraints_of_isUnit_auxConstraintBlock`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.toButcherTableau`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.isStageSlopeSolution_iff_butcherTableau`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.isExtendedStep_iff_butcherTableau`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.exists_contDiffAt_localExtendedStep`: exact
  elimination of the `m - s` auxiliary slopes to a standard `s`-stage `ButcherTableau s` and
  Banach-space smooth local step solvability.
- `Papers.arxiv_2308_06516.ExtendedRKTableau.stageEval_map_affine`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.stepOut_map_affine`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.IsStageSlopeSolution.map_affine`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.IsExtendedStep.map_affine`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.isExtendedStep_affineEquiv_iff`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.toButcherTableau_rkStep_map_affine`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.toButcherTableau_rkStep_map_continuousAffine`:
  Proposition 2 relational and contraction-step Munthe-Kaas affine equivariance.

## Source correspondence

- `arXiv:2308.06516v1` (`extendedrk.tex`, Section 3):
  - Definition 1 (lines 206–215): `ExtendedRKTableau`, `ExtendedRKTableau.HasFullRankConstraints`,
    `ExtendedRKTableau.hasFullRankConstraints_iff_rank`, `ExtendedRKTableau.stageEval`,
    `ExtendedRKTableau.stepOut`, `ExtendedRKTableau.IsStageSlopeSolution`,
    `ExtendedRKTableau.IsExtendedStep`.
  - Auxiliary-slope elimination (lines 299–315): `ExtendedRKTableau.stageConstraintBlock`,
    `ExtendedRKTableau.auxConstraintBlock`,
    `ExtendedRKTableau.hasFullRankConstraints_of_isUnit_auxConstraintBlock`,
    `ExtendedRKTableau.toButcherTableau`, `ExtendedRKTableau.isExtendedStep_iff_butcherTableau`,
    `ExtendedRKTableau.exists_contDiffAt_localExtendedStep`.
  - Proposition 2 (lines 217–225): `ExtendedRKTableau.IsStageSlopeSolution.map_affine`,
    `ExtendedRKTableau.IsExtendedStep.map_affine`,
    `ExtendedRKTableau.isExtendedStep_affineEquiv_iff`,
    `ExtendedRKTableau.toButcherTableau_rkStep_map_affine`,
    `ExtendedRKTableau.toButcherTableau_rkStep_map_continuousAffine`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff Topology Matrix

namespace Papers.arxiv_2308_06516

/-! ### Definition 1: Extended Runge–Kutta Tableaus and Stage-Slope Equations -/

/-- Parameter tableau `(A, b, d)` of an `(s, m)`-stage extended Runge–Kutta method with `s`
vector-field evaluation stages, `m` slope vectors, stage coefficient matrix
`A : Matrix (Fin s) (Fin m) ℝ`, quadrature weights `b : Fin m → ℝ`, and linear slope constraints
`d : Matrix (Fin (m - s)) (Fin m) ℝ`. -/
@[ext]
structure ExtendedRKTableau (s m : ℕ) where
  /-- The `s × m` stage coefficient matrix `A = (a_{ij})`. -/
  matrix : Matrix (Fin s) (Fin m) ℝ
  /-- The `m`-component quadrature weight vector `b = (b_i)`. -/
  weights : Fin m → ℝ
  /-- The `(m - s) × m` linear slope constraint matrix `d = (d_{rj})`. -/
  constraints : Matrix (Fin (m - s)) (Fin m) ℝ

namespace ExtendedRKTableau

section BasicDefs
variable {s m : ℕ}

/-- An `(s, m)`-stage extended Runge–Kutta tableau has full-rank constraints if `s ≤ m` and its
`(m - s) × m` constraint matrix `T.constraints` induces a surjective linear map on `ℝ^(m - s)`. -/
def HasFullRankConstraints (T : ExtendedRKTableau s m) : Prop :=
  s ≤ m ∧ Function.Surjective T.constraints.mulVecLin

/-- Definitional equality unfolding `ExtendedRKTableau.HasFullRankConstraints`. -/
lemma hasFullRankConstraints_def (T : ExtendedRKTableau s m) :
    T.HasFullRankConstraints = (s ≤ m ∧ Function.Surjective T.constraints.mulVecLin) := rfl

/-- Characterization of `ExtendedRKTableau.HasFullRankConstraints` via `s ≤ m` and surjectivity of
`T.constraints.mulVecLin`. -/
@[simp, grind =] lemma hasFullRankConstraints_iff {T : ExtendedRKTableau s m} :
    T.HasFullRankConstraints ↔ s ≤ m ∧ Function.Surjective T.constraints.mulVecLin := Iff.rfl

/-- Matrix-rank characterization of `ExtendedRKTableau.HasFullRankConstraints`: `T` has full-rank
constraints if and only if `s ≤ m` and `T.constraints.rank = m - s`. -/
theorem hasFullRankConstraints_iff_rank (T : ExtendedRKTableau s m) :
    T.HasFullRankConstraints ↔ s ≤ m ∧ T.constraints.rank = m - s := by
  rw [hasFullRankConstraints_iff, Matrix.coe_mulVecLin,
    Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]

section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Internal stage evaluation `Z_i = z₀ + h • ∑_{j=1}^m a_{ij} • k_j` for stage `i : Fin s` of an
extended Runge–Kutta tableau `T`. -/
def stageEval (T : ExtendedRKTableau s m) (h : ℝ) (z₀ : E) (k : Fin m → E) (i : Fin s) : E :=
  z₀ + h • ∑ j : Fin m, T.matrix i j • k j

/-- Definitional unfolding of `ExtendedRKTableau.stageEval`. -/
lemma stageEval_def (T : ExtendedRKTableau s m) (h : ℝ) (z₀ : E) (k : Fin m → E) :
    T.stageEval h z₀ k = fun i ↦ z₀ + h • ∑ j : Fin m, T.matrix i j • k j := rfl

/-- Componentwise evaluation of `ExtendedRKTableau.stageEval` at stage `i : Fin s`. -/
@[simp, grind =] lemma stageEval_apply (T : ExtendedRKTableau s m) (h : ℝ) (z₀ : E)
    (k : Fin m → E) (i : Fin s) :
    T.stageEval h z₀ k i = z₀ + h • ∑ j : Fin m, T.matrix i j • k j := rfl

/-- At zero step size `h = 0`, every stage of `ExtendedRKTableau.stageEval` equals `z₀`. -/
@[grind =] lemma stageEval_zero_step (T : ExtendedRKTableau s m) (z₀ : E)
    (k : Fin m → E) (i : Fin s) :
    T.stageEval 0 z₀ k i = z₀ := by simp [stageEval_apply]

/-- Extended Runge–Kutta step readout `z₁ = z₀ + h • ∑_{i=1}^m b_i • k_i`. -/
def stepOut (T : ExtendedRKTableau s m) (h : ℝ) (z₀ : E) (k : Fin m → E) : E :=
  z₀ + h • ∑ i : Fin m, T.weights i • k i

/-- Definitional unfolding of `ExtendedRKTableau.stepOut`. -/
lemma stepOut_def (T : ExtendedRKTableau s m) (h : ℝ) (z₀ : E) (k : Fin m → E) :
    T.stepOut h z₀ k = z₀ + h • ∑ i : Fin m, T.weights i • k i := rfl

/-- Evaluation formula for `ExtendedRKTableau.stepOut`. -/
@[simp, grind =] lemma stepOut_apply (T : ExtendedRKTableau s m) (h : ℝ) (z₀ : E)
    (k : Fin m → E) :
    T.stepOut h z₀ k = z₀ + h • ∑ i : Fin m, T.weights i • k i := rfl

/-- At zero step size `h = 0`, `ExtendedRKTableau.stepOut` returns `z₀`. -/
@[grind =] lemma stepOut_zero_step (T : ExtendedRKTableau s m) (z₀ : E)
    (k : Fin m → E) :
    T.stepOut 0 z₀ k = z₀ := by simp [stepOut_apply]

/-- Stage-and-slope tuple `(Z, k)` solving the extended Runge–Kutta system of `T` for vector field
`f : E → E` at step size `h : ℝ` and initial state `z₀ : E`:
`Z_i = z₀ + h ∑_j a_{ij} k_j`, `k_i = f(Z_i)` for `i < s` (with `i < m`), and
`∑_j d_{rj} k_j = 0` for all `r : Fin (m - s)`. -/
def IsStageSlopeSolution (T : ExtendedRKTableau s m) (f : E → E) (h : ℝ) (z₀ : E)
    (Z : Fin s → E) (k : Fin m → E) : Prop :=
  (∀ i : Fin s, Z i = T.stageEval h z₀ k i) ∧
  (∀ (i : Fin s) (hi : i.1 < m), k ⟨i.1, hi⟩ = f (Z i)) ∧
  (∀ r : Fin (m - s), ∑ j : Fin m, T.constraints r j • k j = 0)

/-- Definitional equality unfolding `ExtendedRKTableau.IsStageSlopeSolution`. -/
lemma isStageSlopeSolution_def (T : ExtendedRKTableau s m) (f : E → E) (h : ℝ) (z₀ : E)
    (Z : Fin s → E) (k : Fin m → E) :
    T.IsStageSlopeSolution f h z₀ Z k =
      ((∀ i : Fin s, Z i = T.stageEval h z₀ k i) ∧
        (∀ (i : Fin s) (hi : i.1 < m), k ⟨i.1, hi⟩ = f (Z i)) ∧
        (∀ r : Fin (m - s), ∑ j : Fin m, T.constraints r j • k j = 0)) := rfl

/-- Characterization of `ExtendedRKTableau.IsStageSlopeSolution` via stage evaluation, leading slope
evaluation, and linear slope constraints. -/
@[simp, grind =] lemma isStageSlopeSolution_iff {T : ExtendedRKTableau s m} {f : E → E} {h : ℝ}
    {z₀ : E} {Z : Fin s → E} {k : Fin m → E} :
    T.IsStageSlopeSolution f h z₀ Z k ↔
      (∀ i : Fin s, Z i = T.stageEval h z₀ k i) ∧
      (∀ (i : Fin s) (hi : i.1 < m), k ⟨i.1, hi⟩ = f (Z i)) ∧
      (∀ r : Fin (m - s), ∑ j : Fin m, T.constraints r j • k j = 0) := Iff.rfl

/-- Characterization of `ExtendedRKTableau.IsStageSlopeSolution` when `hs : s ≤ m`, indexing the
first `s` slopes via `Fin.castLE hs`. -/
theorem isStageSlopeSolution_iff_of_le {T : ExtendedRKTableau s m} (hs : s ≤ m) {f : E → E}
    {h : ℝ} {z₀ : E} {Z : Fin s → E} {k : Fin m → E} :
    T.IsStageSlopeSolution f h z₀ Z k ↔
      (∀ i : Fin s, Z i = T.stageEval h z₀ k i) ∧
      (∀ i : Fin s, k (Fin.castLE hs i) = f (Z i)) ∧
      (∀ r : Fin (m - s), ∑ j : Fin m, T.constraints r j • k j = 0) := by
  rw [isStageSlopeSolution_iff]
  refine and_congr_right' (and_congr_left fun _ ↦ ?_)
  exact ⟨fun hk i ↦ hk i (lt_of_lt_of_le i.2 hs), fun hk i _ ↦ hk i⟩

/-- Relational one-step transition `z₀ ↦ z₁` defined by an extended Runge–Kutta tableau `T`:
there exist stages `Z : Fin s → E` and slopes `k : Fin m → E` solving the stage-slope equations
such that `z₁ = T.stepOut h z₀ k`. -/
def IsExtendedStep (T : ExtendedRKTableau s m) (f : E → E) (h : ℝ) (z₀ z₁ : E) : Prop :=
  ∃ (Z : Fin s → E) (k : Fin m → E),
    T.IsStageSlopeSolution f h z₀ Z k ∧ z₁ = T.stepOut h z₀ k

/-- Definitional equality unfolding `ExtendedRKTableau.IsExtendedStep`. -/
lemma isExtendedStep_def (T : ExtendedRKTableau s m) (f : E → E) (h : ℝ) (z₀ z₁ : E) :
    T.IsExtendedStep f h z₀ z₁ =
      ∃ (Z : Fin s → E) (k : Fin m → E),
        T.IsStageSlopeSolution f h z₀ Z k ∧ z₁ = T.stepOut h z₀ k := rfl

/-- Existential characterization of `ExtendedRKTableau.IsExtendedStep`. -/
@[simp, grind =] lemma isExtendedStep_iff {T : ExtendedRKTableau s m} {f : E → E} {h : ℝ}
    {z₀ z₁ : E} :
    T.IsExtendedStep f h z₀ z₁ ↔
      ∃ (Z : Fin s → E) (k : Fin m → E),
        T.IsStageSlopeSolution f h z₀ Z k ∧ z₁ = T.stepOut h z₀ k := Iff.rfl

end Module
end BasicDefs

/-! ### Auxiliary-Block Elimination to Standard `ButcherTableau` -/

section BlockElimination
variable {s m : ℕ}

/-- Embedding `Fin (m - s) → Fin m` mapping auxiliary index `l` to `s + l` when `s ≤ m`. -/
def auxIndex (hs : s ≤ m) (l : Fin (m - s)) : Fin m := ⟨s + l.1, by omega⟩

/-- Definitional unfolding of `ExtendedRKTableau.auxIndex`. -/
lemma auxIndex_def (hs : s ≤ m) (l : Fin (m - s)) :
    auxIndex hs l = ⟨s + l.1, by omega⟩ := rfl

/-- Value of `ExtendedRKTableau.auxIndex hs l` in `ℕ`. -/
@[simp, grind =] lemma val_auxIndex (hs : s ≤ m) (l : Fin (m - s)) :
    (auxIndex hs l).1 = s + l.1 := rfl

private def splitFinEquiv (hs : s ≤ m) : Fin s ⊕ Fin (m - s) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))

private lemma splitFinEquiv_inl (hs : s ≤ m) (i : Fin s) :
    splitFinEquiv hs (Sum.inl i) = Fin.castLE hs i := by ext; simp [splitFinEquiv]

private lemma splitFinEquiv_inr (hs : s ≤ m) (l : Fin (m - s)) :
    splitFinEquiv hs (Sum.inr l) = auxIndex hs l := by ext; simp [splitFinEquiv]

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] (hs : s ≤ m) (g : Fin m → M) :
    (∑ j : Fin m, g j) =
      (∑ i : Fin s, g (Fin.castLE hs i)) + ∑ l : Fin (m - s), g (auxIndex hs l) := by
  rw [← Equiv.sum_comp (splitFinEquiv hs), Fintype.sum_sum_type]
  simp [splitFinEquiv_inl, splitFinEquiv_inr]

/-- Leading `s × s` stage block `A_{i, j}` (`j < s`) of `T.matrix` when `s ≤ m`. -/
def stageMatrixBlock (T : ExtendedRKTableau s m) (hs : s ≤ m) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ T.matrix i (Fin.castLE hs j)

/-- Definitional unfolding of `ExtendedRKTableau.stageMatrixBlock`. -/
lemma stageMatrixBlock_def (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    T.stageMatrixBlock hs = Matrix.of fun i j ↦ T.matrix i (Fin.castLE hs j) := rfl

/-- Entrywise evaluation of `ExtendedRKTableau.stageMatrixBlock`. -/
@[simp, grind =] lemma stageMatrixBlock_apply (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (i j : Fin s) :
    T.stageMatrixBlock hs i j = T.matrix i (Fin.castLE hs j) := rfl

/-- Trailing `s × (m - s)` auxiliary block `A_{i, s + l}` of `T.matrix` when `s ≤ m`. -/
def auxMatrixBlock (T : ExtendedRKTableau s m) (hs : s ≤ m) : Matrix (Fin s) (Fin (m - s)) ℝ :=
  Matrix.of fun i l ↦ T.matrix i (auxIndex hs l)

/-- Definitional unfolding of `ExtendedRKTableau.auxMatrixBlock`. -/
lemma auxMatrixBlock_def (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    T.auxMatrixBlock hs = Matrix.of fun i l ↦ T.matrix i (auxIndex hs l) := rfl

/-- Entrywise evaluation of `ExtendedRKTableau.auxMatrixBlock`. -/
@[simp, grind =] lemma auxMatrixBlock_apply (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (i : Fin s) (l : Fin (m - s)) :
    T.auxMatrixBlock hs i l = T.matrix i (auxIndex hs l) := rfl

/-- Leading `(m - s) × s` stage block `d_{r, j}` (`j < s`) of `T.constraints` when `s ≤ m`. -/
def stageConstraintBlock (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    Matrix (Fin (m - s)) (Fin s) ℝ :=
  Matrix.of fun r j ↦ T.constraints r (Fin.castLE hs j)

/-- Definitional unfolding of `ExtendedRKTableau.stageConstraintBlock`. -/
lemma stageConstraintBlock_def (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    T.stageConstraintBlock hs = Matrix.of fun r j ↦ T.constraints r (Fin.castLE hs j) := rfl

/-- Entrywise evaluation of `ExtendedRKTableau.stageConstraintBlock`. -/
@[simp, grind =] lemma stageConstraintBlock_apply (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (r : Fin (m - s)) (j : Fin s) :
    T.stageConstraintBlock hs r j = T.constraints r (Fin.castLE hs j) := rfl

/-- Trailing `(m - s) × (m - s)` auxiliary block `d_{r, s + l}` of `T.constraints` when `s ≤ m`. -/
def auxConstraintBlock (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    Matrix (Fin (m - s)) (Fin (m - s)) ℝ :=
  Matrix.of fun r l ↦ T.constraints r (auxIndex hs l)

/-- Definitional unfolding of `ExtendedRKTableau.auxConstraintBlock`. -/
lemma auxConstraintBlock_def (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    T.auxConstraintBlock hs = Matrix.of fun r l ↦ T.constraints r (auxIndex hs l) := rfl

/-- Entrywise evaluation of `ExtendedRKTableau.auxConstraintBlock`. -/
@[simp, grind =] lemma auxConstraintBlock_apply (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (r l : Fin (m - s)) :
    T.auxConstraintBlock hs r l = T.constraints r (auxIndex hs l) := rfl

/-- Leading `s`-component stage quadrature weights `b_i` (`i < s`) when `s ≤ m`. -/
def stageWeights (T : ExtendedRKTableau s m) (hs : s ≤ m) : Fin s → ℝ :=
  fun i ↦ T.weights (Fin.castLE hs i)

/-- Definitional unfolding of `ExtendedRKTableau.stageWeights`. -/
lemma stageWeights_def (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    T.stageWeights hs = fun i ↦ T.weights (Fin.castLE hs i) := rfl

/-- Componentwise evaluation of `ExtendedRKTableau.stageWeights`. -/
@[simp, grind =] lemma stageWeights_apply (T : ExtendedRKTableau s m) (hs : s ≤ m) (i : Fin s) :
    T.stageWeights hs i = T.weights (Fin.castLE hs i) := rfl

/-- Trailing `(m - s)`-component auxiliary quadrature weights `b_{s + l}` when `s ≤ m`. -/
def auxWeights (T : ExtendedRKTableau s m) (hs : s ≤ m) : Fin (m - s) → ℝ :=
  fun l ↦ T.weights (auxIndex hs l)

/-- Definitional unfolding of `ExtendedRKTableau.auxWeights`. -/
lemma auxWeights_def (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    T.auxWeights hs = fun l ↦ T.weights (auxIndex hs l) := rfl

/-- Componentwise evaluation of `ExtendedRKTableau.auxWeights`. -/
@[simp, grind =] lemma auxWeights_apply (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (l : Fin (m - s)) :
    T.auxWeights hs l = T.weights (auxIndex hs l) := rfl

/-- Nonsingularity of the trailing `(m - s) × (m - s)` auxiliary constraint block implies
`ExtendedRKTableau.HasFullRankConstraints`. -/
theorem hasFullRankConstraints_of_isUnit_auxConstraintBlock {T : ExtendedRKTableau s m}
    (hs : s ≤ m) (haux : IsUnit (T.auxConstraintBlock hs).det) :
    T.HasFullRankConstraints := by
  refine ⟨hs, fun y ↦ ?_⟩
  let w : Fin (m - s) → ℝ := (T.auxConstraintBlock hs)⁻¹ *ᵥ y
  let x : Fin m → ℝ := fun j ↦ if hj : j.1 < s then 0 else w ⟨j.1 - s, by omega⟩
  refine ⟨x, ?_⟩
  ext r
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, sum_fin_split hs]
  have hleft : (∑ i : Fin s, T.constraints r (Fin.castLE hs i) * x (Fin.castLE hs i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [x, i.2]
  have hright : (∑ l : Fin (m - s), T.constraints r (auxIndex hs l) * x (auxIndex hs l)) =
      (T.auxConstraintBlock hs *ᵥ w) r := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [x]
  rw [hleft, zero_add, hright]
  dsimp only [w]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ haux, Matrix.one_mulVec]

/-- Standard `s`-stage Runge–Kutta Butcher tableau obtained by eliminating the `m - s` auxiliary
slopes via `k_{aux} = -(d_{aux})⁻¹ d_{stage} k_{stage}`, with node vector set to the row sums of
the reduced coefficient matrix. -/
noncomputable def toButcherTableau (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    ButcherTableau s :=
  let M := T.stageMatrixBlock hs -
    T.auxMatrixBlock hs * (T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs
  { matrix := M
    weights := T.stageWeights hs -
      ((T.stageConstraintBlock hs)ᵀ * ((T.auxConstraintBlock hs)⁻¹)ᵀ) *ᵥ T.auxWeights hs
    nodes := fun i ↦ ∑ j : Fin s, M i j }

/-- Definitional unfolding of `ExtendedRKTableau.toButcherTableau`. -/
lemma toButcherTableau_def (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    T.toButcherTableau hs =
      let M := T.stageMatrixBlock hs -
        T.auxMatrixBlock hs * (T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs
      { matrix := M
        weights := T.stageWeights hs -
          ((T.stageConstraintBlock hs)ᵀ * ((T.auxConstraintBlock hs)⁻¹)ᵀ) *ᵥ T.auxWeights hs
        nodes := fun i ↦ ∑ j : Fin s, M i j } := rfl

/-- Reduced `s × s` coefficient matrix of `ExtendedRKTableau.toButcherTableau`. -/
@[simp, grind =] lemma toButcherTableau_matrix (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    (T.toButcherTableau hs).matrix =
      T.stageMatrixBlock hs -
        T.auxMatrixBlock hs * (T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs := rfl

/-- Reduced `s`-component quadrature weight vector of `ExtendedRKTableau.toButcherTableau`. -/
@[simp, grind =] lemma toButcherTableau_weights (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    (T.toButcherTableau hs).weights =
      T.stageWeights hs -
        ((T.stageConstraintBlock hs)ᵀ * ((T.auxConstraintBlock hs)⁻¹)ᵀ) *ᵥ T.auxWeights hs := rfl

/-- Reduced node vector of `ExtendedRKTableau.toButcherTableau`. -/
@[simp, grind =] lemma toButcherTableau_nodes (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (i : Fin s) :
    (T.toButcherTableau hs).nodes i = ∑ j : Fin s, (T.toButcherTableau hs).matrix i j := rfl

/-- `ExtendedRKTableau.toButcherTableau` is always node-consistent. -/
theorem toButcherTableau_isNodeConsistent (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    (T.toButcherTableau hs).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro _
  rfl

/-- When all auxiliary quadrature weights vanish (`b_i = 0` for `i ≥ s`), the quadrature weights of
`T.toButcherTableau hs` agree directly with the leading `s` weights of `T`. -/
theorem toButcherTableau_weights_of_aux_zero (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (hb : ∀ i : Fin m, s ≤ i.1 → T.weights i = 0) :
    (T.toButcherTableau hs).weights = T.stageWeights hs := by
  have haux0 : T.auxWeights hs = 0 := funext fun l ↦ hb (auxIndex hs l) (by simp)
  rw [toButcherTableau_weights, haux0, Matrix.mulVec_zero, sub_zero]

section EliminationEquiv
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private noncomputable def eliminatedSlopes (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (K : Fin s → E) : Fin m → E :=
  let W : Matrix (Fin (m - s)) (Fin s) ℝ :=
    -((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)
  fun j ↦
    if hj : j.1 < s then K ⟨j.1, hj⟩
    else ∑ p : Fin s, W ⟨j.1 - s, by omega⟩ p • K p

private lemma eliminatedSlopes_castLE (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (K : Fin s → E) (i : Fin s) :
    T.eliminatedSlopes hs K (Fin.castLE hs i) = K i := by
  simp [eliminatedSlopes, i.2]

private lemma eliminatedSlopes_auxIndex (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (K : Fin s → E) (l : Fin (m - s)) :
    T.eliminatedSlopes hs K (auxIndex hs l) =
      ∑ p : Fin s, (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) l p • K p := by
  simp [eliminatedSlopes]

private lemma vec_eq_eliminatedSlopes_of_constraints {T : ExtendedRKTableau s m} (hs : s ≤ m)
    (haux : IsUnit (T.auxConstraintBlock hs).det) {k : Fin m → E}
    (hcon : ∀ r : Fin (m - s), ∑ j : Fin m, T.constraints r j • k j = 0) :
    k = T.eliminatedSlopes hs (fun i ↦ k (Fin.castLE hs i)) := by
  let K : Fin s → E := fun i ↦ k (Fin.castLE hs i)
  let kAux : Fin (m - s) → E := fun l ↦ k (auxIndex hs l)
  have hrel : ∀ r : Fin (m - s),
      (∑ l : Fin (m - s), T.auxConstraintBlock hs r l • kAux l) =
        -(∑ p : Fin s, T.stageConstraintBlock hs r p • K p) := fun r ↦ by
    have hr := hcon r
    rw [sum_fin_split hs] at hr
    exact eq_neg_of_add_eq_zero_right hr
  have hkAux : ∀ l : Fin (m - s),
      kAux l =
        ∑ p : Fin s,
          (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) l p • K p := fun l ↦ by
    have hinv_mul : (T.auxConstraintBlock hs)⁻¹ * T.auxConstraintBlock hs = 1 :=
      Matrix.nonsing_inv_mul _ haux
    calc
      kAux l = ∑ q : Fin (m - s), (1 : Matrix (Fin (m - s)) (Fin (m - s)) ℝ) l q • kAux q := by
        simp [Matrix.one_apply]
      _ = ∑ q : Fin (m - s),
            ((T.auxConstraintBlock hs)⁻¹ * T.auxConstraintBlock hs) l q • kAux q := by
        rw [hinv_mul]
      _ = ∑ r : Fin (m - s), (T.auxConstraintBlock hs)⁻¹ l r •
            ∑ q : Fin (m - s), T.auxConstraintBlock hs r q • kAux q := by
        simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
      _ = ∑ r : Fin (m - s), (T.auxConstraintBlock hs)⁻¹ l r •
            (-(∑ p : Fin s, T.stageConstraintBlock hs r p • K p)) := by simp_rw [hrel]
      _ = ∑ p : Fin s,
            (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) l p • K p := by
        simp_rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp_rw [← neg_smul, ← Finset.sum_smul, Matrix.neg_apply, Matrix.mul_apply,
          Finset.sum_neg_distrib]
  ext j
  by_cases hj : j.1 < s
  · simp [eliminatedSlopes, hj]
  · let l : Fin (m - s) := ⟨j.1 - s, by omega⟩
    have haux_j : auxIndex hs l = j := by ext; simp [l]; omega
    calc
      k j = kAux l := by simp [kAux, haux_j]
      _ = ∑ p : Fin s,
            (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) l p • K p := hkAux l
      _ = T.eliminatedSlopes hs K j := by simp [eliminatedSlopes, hj, l, K]

private lemma constraints_eliminatedSlopes {T : ExtendedRKTableau s m} (hs : s ≤ m)
    (haux : IsUnit (T.auxConstraintBlock hs).det) (K : Fin s → E) (r : Fin (m - s)) :
    ∑ j : Fin m, T.constraints r j • T.eliminatedSlopes hs K j = 0 := by
  rw [sum_fin_split hs]
  simp_rw [T.eliminatedSlopes_castLE hs K, T.eliminatedSlopes_auxIndex hs K]
  have hmul :
      T.auxConstraintBlock hs *
        (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) =
        -T.stageConstraintBlock hs := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ haux, Matrix.one_mul]
  have haux_sum :
      (∑ l : Fin (m - s), T.constraints r (auxIndex hs l) •
        ∑ p : Fin s, (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) l p • K p) =
      ∑ p : Fin s, (-T.stageConstraintBlock hs) r p • K p := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_smul]
    exact congrArg (· • K p) (congrFun (congrFun hmul r) p)
  rw [haux_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun p _ ↦ by simp [stageConstraintBlock_apply]

private lemma stageEval_eliminatedSlopes (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (f : E → E) (h : ℝ) (z₀ : E) (Z : Fin s → E) (i : Fin s) :
    T.stageEval h z₀ (T.eliminatedSlopes hs (fun p ↦ f (Z p))) i =
      (T.toButcherTableau hs).stageMap f h z₀ Z i := by
  rw [stageEval_apply, ButcherTableau.stageMap_apply, sum_fin_split hs]
  simp_rw [T.eliminatedSlopes_castLE hs, T.eliminatedSlopes_auxIndex hs]
  congr 2
  have haux_sum :
      (∑ l : Fin (m - s), T.matrix i (auxIndex hs l) •
        ∑ p : Fin s,
          (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) l p • f (Z p)) =
      ∑ p : Fin s,
        (-(T.auxMatrixBlock hs * (T.auxConstraintBlock hs)⁻¹ *
          T.stageConstraintBlock hs)) i p • f (Z p) := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1; rw [Matrix.mul_assoc]; simp [Matrix.mul_apply]
  rw [haux_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← add_smul]; simp [sub_eq_add_neg]

private lemma stepOut_eliminatedSlopes (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (f : E → E) (h : ℝ) (z₀ : E) (Z : Fin s → E) :
    T.stepOut h z₀ (T.eliminatedSlopes hs (fun p ↦ f (Z p))) =
      (T.toButcherTableau hs).stageOut f h z₀ Z := by
  rw [stepOut_apply, ButcherTableau.stageOut_apply, sum_fin_split hs]
  simp_rw [T.eliminatedSlopes_castLE hs, T.eliminatedSlopes_auxIndex hs]
  congr 2
  have haux_sum :
      (∑ l : Fin (m - s), T.weights (auxIndex hs l) •
        ∑ p : Fin s,
          (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) l p • f (Z p)) =
      ∑ p : Fin s,
        (-(((T.stageConstraintBlock hs)ᵀ * ((T.auxConstraintBlock hs)⁻¹)ᵀ) *ᵥ
          T.auxWeights hs) p) • f (Z p) := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.neg_apply, auxWeights_apply, mul_neg, Finset.sum_neg_distrib]
    congr 1
    have h_lhs :
        (∑ l : Fin (m - s), T.weights (auxIndex hs l) *
          ∑ r : Fin (m - s), (T.auxConstraintBlock hs)⁻¹ l r * T.stageConstraintBlock hs r p) =
        ∑ l : Fin (m - s), ∑ r : Fin (m - s),
          T.weights (auxIndex hs l) * (T.auxConstraintBlock hs)⁻¹ l r *
            T.stageConstraintBlock hs r p := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have h_rhs :
        (∑ l : Fin (m - s),
          (∑ r : Fin (m - s), T.stageConstraintBlock hs r p * (T.auxConstraintBlock hs)⁻¹ l r) *
            T.weights (auxIndex hs l)) =
        ∑ l : Fin (m - s), ∑ r : Fin (m - s),
          T.weights (auxIndex hs l) * (T.auxConstraintBlock hs)⁻¹ l r *
            T.stageConstraintBlock hs r p := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h_lhs, h_rhs]
  rw [haux_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← add_smul]; simp [sub_eq_add_neg]

/-- **Exact Stage-Slope Elimination Equivalence**: when `s ≤ m` and `T.auxConstraintBlock hs` has
unit determinant, `(Z, k)` solves `T.IsStageSlopeSolution f h z₀ Z k` if and only if `Z` solves the
reduced `s`-stage Runge–Kutta equation `(T.toButcherTableau hs).IsStageSolution f h z₀ Z` and `k` is
uniquely determined by eliminating the auxiliary slopes from `f ∘ Z`. -/
theorem isStageSlopeSolution_iff_butcherTableau {T : ExtendedRKTableau s m} (hs : s ≤ m)
    (haux : IsUnit (T.auxConstraintBlock hs).det) (f : E → E) (h : ℝ) (z₀ : E)
    (Z : Fin s → E) (k : Fin m → E) :
    T.IsStageSlopeSolution f h z₀ Z k ↔
      (T.toButcherTableau hs).IsStageSolution f h z₀ Z ∧
        k = fun j ↦
          if hj : j.1 < s then f (Z ⟨j.1, hj⟩)
          else ∑ p : Fin s,
            (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs))
              ⟨j.1 - s, by omega⟩ p • f (Z p) := by
  have hk_def :
      (fun j : Fin m ↦
        if hj : j.1 < s then f (Z ⟨j.1, hj⟩)
        else ∑ p : Fin s,
          (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs))
            ⟨j.1 - s, by omega⟩ p • f (Z p)) =
      T.eliminatedSlopes hs (fun p ↦ f (Z p)) := rfl
  rw [hk_def, isStageSlopeSolution_iff_of_le hs, ButcherTableau.isStageSolution_iff_forall]
  refine ⟨fun ⟨hZ, hk_lead, hcon⟩ ↦ ?_, fun ⟨hZ_rk, hk_eq⟩ ↦ ?_⟩
  · have hk_elim : k = T.eliminatedSlopes hs (fun p ↦ f (Z p)) := by
      have h1 := T.vec_eq_eliminatedSlopes_of_constraints hs haux hcon
      have hlead_eq : (fun i : Fin s ↦ k (Fin.castLE hs i)) = fun p ↦ f (Z p) := funext hk_lead
      rwa [hlead_eq] at h1
    refine ⟨fun i ↦ ?_, hk_elim⟩
    have hi := hZ i
    rw [hk_elim, T.stageEval_eliminatedSlopes hs f h z₀ Z i,
      ButcherTableau.stageMap_apply] at hi
    exact hi.symm
  · subst hk_eq
    refine ⟨fun i ↦ ?_, fun i ↦ T.eliminatedSlopes_castLE hs _ i,
      T.constraints_eliminatedSlopes hs haux _⟩
    rw [T.stageEval_eliminatedSlopes hs f h z₀ Z i, ButcherTableau.stageMap_apply]
    exact (hZ_rk i).symm

/-- **Exact Extended Step Elimination Theorem**: when `s ≤ m` and `T.auxConstraintBlock hs` has unit
determinant, `T.IsExtendedStep f h z₀ z₁` holds if and only if `z₁` is the output of a stage
solution of the reduced `s`-stage Butcher tableau `T.toButcherTableau hs`. -/
theorem isExtendedStep_iff_butcherTableau {T : ExtendedRKTableau s m} (hs : s ≤ m)
    (haux : IsUnit (T.auxConstraintBlock hs).det) (f : E → E) (h : ℝ) (z₀ z₁ : E) :
    T.IsExtendedStep f h z₀ z₁ ↔
      ∃ Y : Fin s → E,
        (T.toButcherTableau hs).IsStageSolution f h z₀ Y ∧
          z₁ = (T.toButcherTableau hs).stageOut f h z₀ Y := by
  rw [isExtendedStep_iff]
  refine ⟨fun ⟨Z, k, hsol, hz₁⟩ ↦ ?_, fun ⟨Y, hY, hz₁⟩ ↦ ?_⟩
  · obtain ⟨hZ_rk, hk_eq⟩ :=
      (T.isStageSlopeSolution_iff_butcherTableau hs haux f h z₀ Z k).mp hsol
    refine ⟨Z, hZ_rk, ?_⟩
    have hk_elim : k = T.eliminatedSlopes hs (fun p ↦ f (Z p)) := hk_eq
    rw [hz₁, hk_elim, T.stepOut_eliminatedSlopes hs f h z₀ Z]
  · refine ⟨Y, T.eliminatedSlopes hs (fun p ↦ f (Y p)), ?_, ?_⟩
    · rw [T.isStageSlopeSolution_iff_butcherTableau hs haux]
      exact ⟨hY, rfl⟩
    · rw [hz₁, T.stepOut_eliminatedSlopes hs f h z₀ Y]

end EliminationEquiv

section SmoothLocalExtendedStep
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Smooth Local Solvability of Extended Runge–Kutta Steps on Banach Spaces**: when `s ≤ m` and
`T.auxConstraintBlock hs` is invertible, for any smooth vector field `f : F → F`
(`ContDiff ℝ ∞ f`) on a real Banach space `F` and any base state `z₀ : F`, there exists a local step
map `Φloc : ℝ × F → F` that is $C^\infty$ at `(0, z₀)`, satisfies `Φloc (0, z₀) = z₀`, and realizes
`T.IsExtendedStep f p.1 p.2 (Φloc p)` for all `p = (h, z)` in a neighborhood of `(0, z₀)`. -/
theorem exists_contDiffAt_localExtendedStep {T : ExtendedRKTableau s m} (hs : s ≤ m)
    (haux : IsUnit (T.auxConstraintBlock hs).det) {f : F → F} (hf : ContDiff ℝ ∞ f) (z₀ : F) :
    ∃ Φloc : ℝ × F → F,
      ContDiffAt ℝ ∞ Φloc (0, z₀) ∧
      Φloc (0, z₀) = z₀ ∧
      ∀ᶠ p in 𝓝 (0, z₀), T.IsExtendedStep f p.1 p.2 (Φloc p) := by
  obtain ⟨Yloc, hY_cd, _, hY_sol, -⟩ :=
    PaperLib.ButcherTableau.exists_contDiffAt_localStages (T.toButcherTableau hs) hf z₀
  let Φloc : ℝ × F → F := fun p ↦ (T.toButcherTableau hs).stageOut f p.1 p.2 (Yloc p)
  have hΦ_cd : ContDiffAt ℝ ∞ Φloc (0, z₀) := by
    dsimp only [Φloc, ButcherTableau.stageOut_apply]
    have hsum : ContDiffAt ℝ ∞
        (fun p : ℝ × F ↦
          ∑ i : Fin s, (T.toButcherTableau hs).weights i • f (Yloc p i)) (0, z₀) :=
      ContDiffAt.sum fun i _ ↦ contDiffAt_const.smul
        (hf.contDiffAt.comp (0, z₀)
          ((contDiff_apply ℝ (fun _ : Fin s ↦ F) i).contDiffAt.comp (0, z₀) hY_cd))
    exact contDiffAt_snd.add (contDiffAt_fst.smul hsum)
  refine ⟨Φloc, hΦ_cd, by simp [Φloc, ButcherTableau.stageOut_apply], ?_⟩
  refine hY_sol.mono fun p hp ↦ ?_
  rw [T.isExtendedStep_iff_butcherTableau hs haux]
  exact ⟨Yloc p, hp, rfl⟩

end SmoothLocalExtendedStep
end BlockElimination

/-! ### Proposition 2: Affine Equivariance of Extended Runge–Kutta Methods -/

section AffineEquivariance
variable {s m : ℕ}

section ModuleAffine
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Any real affine map `α : E →ᵃ[ℝ] F` intertwines `ExtendedRKTableau.stageEval`:
`α (T.stageEval h z₀ k i) = T.stageEval h (α z₀) (α.linear ∘ k) i`. -/
theorem stageEval_map_affine (T : ExtendedRKTableau s m) (α : E →ᵃ[ℝ] F) (h : ℝ) (z₀ : E)
    (k : Fin m → E) (i : Fin s) :
    α (T.stageEval h z₀ k i) = T.stageEval h (α z₀) (α.linear ∘ k) i := by
  have hvadd : ∀ (p : E) (v : E), α (p + v) = α p + α.linear v := fun p v ↦ by
    simpa [vadd_eq_add, add_comm] using α.map_vadd p v
  rw [stageEval_apply, stageEval_apply, hvadd, map_smul, map_sum]
  simp

/-- Any real affine map `α : E →ᵃ[ℝ] F` intertwines `ExtendedRKTableau.stepOut`:
`α (T.stepOut h z₀ k) = T.stepOut h (α z₀) (α.linear ∘ k)`. -/
theorem stepOut_map_affine (T : ExtendedRKTableau s m) (α : E →ᵃ[ℝ] F) (h : ℝ) (z₀ : E)
    (k : Fin m → E) :
    α (T.stepOut h z₀ k) = T.stepOut h (α z₀) (α.linear ∘ k) := by
  have hvadd : ∀ (p : E) (v : E), α (p + v) = α p + α.linear v := fun p v ↦ by
    simpa [vadd_eq_add, add_comm] using α.map_vadd p v
  rw [stepOut_apply, stepOut_apply, hvadd, map_smul, map_sum]
  simp

/-- **Proposition 2 (Stage-Slope Affine Equivariance)**: if `α : E →ᵃ[ℝ] F` intertwines vector
fields `f : E → E` and `g : F → F` via `g (α x) = α.linear (f x)`, then `α` maps every stage-slope
solution `(Z, k)` for `f` at `(h, z₀)` to a stage-slope solution `(α ∘ Z, α.linear ∘ k)` for `g`
at `(h, α z₀)`. -/
theorem IsStageSlopeSolution.map_affine {T : ExtendedRKTableau s m} {f : E → E} {g : F → F}
    (α : E →ᵃ[ℝ] F) (hfg : ∀ x : E, g (α x) = α.linear (f x)) {h : ℝ} {z₀ : E}
    {Z : Fin s → E} {k : Fin m → E} (hsol : T.IsStageSlopeSolution f h z₀ Z k) :
    T.IsStageSlopeSolution g h (α z₀) (α ∘ Z) (α.linear ∘ k) := by
  obtain ⟨hZ, hk, hcon⟩ := isStageSlopeSolution_iff.mp hsol
  rw [isStageSlopeSolution_iff]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun r ↦ ?_⟩
  · change α (Z i) = T.stageEval h (α z₀) (α.linear ∘ k) i
    rw [hZ i, T.stageEval_map_affine α h z₀ k i]
  · change α.linear (k ⟨i.1, hi⟩) = g (α (Z i))
    rw [hk i hi, hfg (Z i)]
  · have hr := congrArg α.linear (hcon r)
    simpa [map_sum, map_smul, Function.comp_def] using hr

/-- **Proposition 2 (Relational Step Affine Equivariance)**: if `α : E →ᵃ[ℝ] F` intertwines vector
fields `f : E → E` and `g : F → F` via `g (α x) = α.linear (f x)`, then `T.IsExtendedStep` is
preserved: `T.IsExtendedStep f h z₀ z₁ → T.IsExtendedStep g h (α z₀) (α z₁)`. -/
theorem IsExtendedStep.map_affine {T : ExtendedRKTableau s m} {f : E → E} {g : F → F}
    (α : E →ᵃ[ℝ] F) (hfg : ∀ x : E, g (α x) = α.linear (f x)) {h : ℝ} {z₀ z₁ : E}
    (hstep : T.IsExtendedStep f h z₀ z₁) :
    T.IsExtendedStep g h (α z₀) (α z₁) := by
  obtain ⟨Z, k, hsol, rfl⟩ := isExtendedStep_iff.mp hstep
  exact ⟨α ∘ Z, α.linear ∘ k, hsol.map_affine α hfg, T.stepOut_map_affine α h z₀ k⟩

/-- **Affine-Equivalence Invariance of Extended Runge–Kutta Steps**: for any real affine
equivalence `α : E ≃ᵃ[ℝ] F` intertwining `f` and `g` via `g (α x) = α.linear (f x)`,
`T.IsExtendedStep g h (α z₀) (α z₁) ↔ T.IsExtendedStep f h z₀ z₁`. -/
theorem isExtendedStep_affineEquiv_iff (T : ExtendedRKTableau s m) {f : E → E} {g : F → F}
    (α : E ≃ᵃ[ℝ] F) (hfg : ∀ x : E, g (α x) = α.linear (f x)) (h : ℝ) (z₀ z₁ : E) :
    T.IsExtendedStep g h (α z₀) (α z₁) ↔ T.IsExtendedStep f h z₀ z₁ := by
  refine ⟨fun hstep ↦ ?_, fun hstep ↦ hstep.map_affine (α : E →ᵃ[ℝ] F) hfg⟩
  have hgf : ∀ y : F, f (α.symm y) = α.symm.linear (g y) := fun y ↦ by
    apply α.linear.injective
    have hy := hfg (α.symm y)
    simp only [AffineEquiv.apply_symm_apply, AffineEquiv.linear_symm,
      LinearEquiv.apply_symm_apply] at hy ⊢
    exact hy.symm
  simpa using hstep.map_affine (α.symm : F →ᵃ[ℝ] E) hgf

end ModuleAffine

section BanachContractionAffine
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Proposition 2 (Functional Munthe-Kaas Affine Equivariance)**: on real Banach spaces `E` and
`F`, for any affine map `α : E →ᵃ[ℝ] F` intertwining Lipschitz vector fields `f : E → E` and
`g : F → F` via `g (α x) = α.linear (f x)`, the unique contraction Runge–Kutta step map of
`T.toButcherTableau hs` satisfies
`α ((T.toButcherTableau hs).rkStep hf ... z₀) = (T.toButcherTableau hs).rkStep hg ... (α z₀)`. -/
theorem toButcherTableau_rkStep_map_affine (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (α : E →ᵃ[ℝ] F) {f : E → E} {g : F → F} (hfg : ∀ x : E, g (α x) = α.linear (f x))
    {Lf Lg θf θg h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ Lf * ‖u - v‖) (hLf : 0 ≤ Lf)
    (hθf : θf ∈ Set.Ico (0 : ℝ) 1)
    (hhf : |h| * (T.toButcherTableau hs).rowSumNorm * Lf ≤ θf)
    (hg : ∀ u v : F, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hLg : 0 ≤ Lg)
    (hθg : θg ∈ Set.Ico (0 : ℝ) 1)
    (hhg : |h| * (T.toButcherTableau hs).rowSumNorm * Lg ≤ θg)
    (z₀ : E) :
    α ((T.toButcherTableau hs).rkStep hf hLf hθf hhf z₀) =
      (T.toButcherTableau hs).rkStep hg hLg hθg hhg (α z₀) := by
  let B := T.toButcherTableau hs
  let Y := B.stages hf hLf hθf hhf z₀
  have hvadd : ∀ (p : E) (v : E), α (p + v) = α p + α.linear v := fun p v ↦ by
    simpa [vadd_eq_add, add_comm] using α.map_vadd p v
  have hY_sol : B.IsStageSolution g h (α z₀) (α ∘ Y) := by
    rw [ButcherTableau.isStageSolution_iff_forall]
    intro i
    have hαi := congrArg α (B.stages_apply_eq hf hLf hθf hhf z₀ i)
    rw [hvadd, map_smul, map_sum] at hαi
    simp only [Function.comp_def, map_smul, ← hfg] at hαi ⊢
    exact hαi.symm
  have hY_eq : α ∘ Y = B.stages hg hLg hθg hhg (α z₀) :=
    B.eq_stages_of_isStageSolution hg hLg hθg hhg hY_sol
  rw [ButcherTableau.rkStep_apply, ButcherTableau.rkStep_apply, hvadd, map_smul, map_sum]
  simp only [map_smul, ← hfg]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← congrFun hY_eq i]; rfl

/-- Specialization of `ExtendedRKTableau.toButcherTableau_rkStep_map_affine` to continuous affine
maps `α : E →ᴬ[ℝ] F` between real Banach spaces. -/
theorem toButcherTableau_rkStep_map_continuousAffine (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (α : E →ᴬ[ℝ] F) {f : E → E} {g : F → F}
    (hfg : ∀ x : E, g (α x) = (α : E →ᵃ[ℝ] F).linear (f x))
    {Lf Lg θf θg h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ Lf * ‖u - v‖) (hLf : 0 ≤ Lf)
    (hθf : θf ∈ Set.Ico (0 : ℝ) 1)
    (hhf : |h| * (T.toButcherTableau hs).rowSumNorm * Lf ≤ θf)
    (hg : ∀ u v : F, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hLg : 0 ≤ Lg)
    (hθg : θg ∈ Set.Ico (0 : ℝ) 1)
    (hhg : |h| * (T.toButcherTableau hs).rowSumNorm * Lg ≤ θg)
    (z₀ : E) :
    α ((T.toButcherTableau hs).rkStep hf hLf hθf hhf z₀) =
      (T.toButcherTableau hs).rkStep hg hLg hθg hhg (α z₀) :=
  T.toButcherTableau_rkStep_map_affine hs (α : E →ᵃ[ℝ] F) hfg hf hLf hθf hhf hg hLg hθg hhg z₀

end BanachContractionAffine
end AffineEquivariance

end ExtendedRKTableau
end Papers.arxiv_2308_06516
