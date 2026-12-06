module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Viktor Linders, Mark Carpenter, and
Jan Nordström, "A superconvergent stencil-adaptive SBP-SAT finite difference scheme",
arXiv:2307.14034 (v1), https://arxiv.org/abs/2307.14034. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Sequential Euclidean Least Squares

Formalization of sequential (lexicographic) Euclidean least-squares optimization over finite
lists of linear stages `[(A₁, b₁), ..., (Aₖ, bₖ)]`, together with the constructive
nullspace-projected Moore–Penrose solver, affine coset structure, uniqueness and consistency
transfers, minimum-norm tie-breaking, coordinate `mulVec` bridges, and a rank-deficient `Fin 2`
separation benchmark.

## Main declarations

- `Papers.arxiv_2307_14034`:
  - `leastSquaresOn`, `leastSquaresOn_def`, `mem_leastSquaresOn_iff`,
    `mem_leastSquaresOn_univ_iff`, `leastSquaresOn_subset`: constrained Euclidean
    least-squares minimization on a subset.
  - `seqLeastSquaresSet`, `seqLeastSquaresSet_def`, `seqLeastSquaresSet_nil`,
    `seqLeastSquaresSet_append_singleton`, `seqLeastSquaresSet_singleton`,
    `mem_seqLeastSquaresSet_three_iff`: sequential (lexicographic) least-squares solution set
    and three-stage variational characterization.
  - `seqLeastSquaresStep`, `seqLeastSquaresState`, `seqLeastSquaresVec`,
    `seqLeastSquaresProj`, `seqLeastSquaresProj_mul_self`,
    `mem_range_seqLeastSquaresProj_iff`: constructive nullspace-projected Moore–Penrose
    solver and idempotent joint-nullspace projector characterization.
  - `mem_seqLeastSquaresSet_iff`, `seqLeastSquaresVec_mem`,
    `existsUnique_mem_seqLeastSquaresSet_iff`, `eq_seqLeastSquaresVec_of_mem`,
    `mem_seqLeastSquaresSet_of_forall_toEuclideanLin_eq`,
    `toEuclideanLin_eq_of_mem_seqLeastSquaresSet`,
    `mem_seqLeastSquaresSet_iff_forall_toEuclideanLin_eq`: affine coset structure, universal
    existence, exact uniqueness criterion, and exactness transfer for mutually consistent stages.
  - `seqLeastSquaresMinNorm`, `seqLeastSquaresMinNorm_def`,
    `seqLeastSquaresMinNorm_mem`, `norm_seqLeastSquaresMinNorm_le`,
    `existsUnique_mem_seqLeastSquaresSet_and_norm_le`,
    `seqLeastSquaresMinNorm_eq_vec_of_ker_trivial`: minimum-norm tie-breaker on the
    sequential least-squares solution set.
  - `toEuclideanLin_toLp_eq_zero_iff`, `toEuclideanLin_toLp_eq_toLp_iff`: coordinate
    `mulVec` bridge lemmas.
  - `seqLeastSquaresSet_fin_two_benchmark`: concrete non-exact rank-deficient two-stage
    uniqueness benchmark on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2307.14034v1`):
  - **Section 3 (lines 183–208)**: sequential rank-deficient least-squares problems for stencil
    optimization (`leastSquaresOn`, `seqLeastSquaresSet`, `mem_seqLeastSquaresSet_three_iff`),
    exact three-stage conventional accuracy transfer
    (`mem_seqLeastSquaresSet_of_forall_toEuclideanLin_eq`,
    `toEuclideanLin_eq_of_mem_seqLeastSquaresSet`), constructive nullspace-projected Moore–Penrose
    solver (`seqLeastSquaresState`, `seqLeastSquaresVec`, `seqLeastSquaresProj`,
    `seqLeastSquaresVec_mem`, `mem_seqLeastSquaresSet_iff`), unique determination under trivial
    joint kernel (`existsUnique_mem_seqLeastSquaresSet_iff`, `eq_seqLeastSquaresVec_of_mem`),
    minimum-norm selection (`seqLeastSquaresMinNorm`), and non-exact adaptive least-squares
    separation (`seqLeastSquaresSet_fin_two_benchmark`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_14034

open Matrix
open scoped ComplexOrder

/-! ### Constrained and sequential Euclidean least-squares sets -/

section ConstrainedAndSequential

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The set of Euclidean least-squares minimizers of `A.toEuclideanLin w - b` constrained to a
subset `S : Set (EuclideanSpace 𝕜 n)`. -/
@[nolint defsWithUnderscore]
def leastSquaresOn (A : Matrix m n 𝕜) (S : Set (EuclideanSpace 𝕜 n))
    (b : EuclideanSpace 𝕜 m) : Set (EuclideanSpace 𝕜 n) :=
  {w ∈ S | ∀ y ∈ S, ‖A.toEuclideanLin w - b‖ ≤ ‖A.toEuclideanLin y - b‖}

/-- Definitional formula for `leastSquaresOn`. -/
theorem leastSquaresOn_def (A : Matrix m n 𝕜) (S : Set (EuclideanSpace 𝕜 n))
    (b : EuclideanSpace 𝕜 m) :
    leastSquaresOn A S b =
      {w ∈ S | ∀ y ∈ S, ‖A.toEuclideanLin w - b‖ ≤ ‖A.toEuclideanLin y - b‖} := by rfl

/-- Membership characterization for `leastSquaresOn`. -/
@[simp, grind =]
theorem mem_leastSquaresOn_iff {A : Matrix m n 𝕜} {S : Set (EuclideanSpace 𝕜 n)}
    {b : EuclideanSpace 𝕜 m} {w : EuclideanSpace 𝕜 n} :
    w ∈ leastSquaresOn A S b ↔
      w ∈ S ∧ ∀ y ∈ S, ‖A.toEuclideanLin w - b‖ ≤ ‖A.toEuclideanLin y - b‖ := Iff.rfl

/-- Unconstrained least-squares minimization on `Set.univ` coincides with
`Matrix.IsLeastSquaresSol`. -/
theorem mem_leastSquaresOn_univ_iff {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m}
    {w : EuclideanSpace 𝕜 n} :
    w ∈ leastSquaresOn A Set.univ b ↔ A.IsLeastSquaresSol b w := by
  simp

/-- Every constrained least-squares minimizer on `S` lies in `S`. -/
theorem leastSquaresOn_subset {A : Matrix m n 𝕜} {S : Set (EuclideanSpace 𝕜 n)}
    {b : EuclideanSpace 𝕜 m} :
    leastSquaresOn A S b ⊆ S :=
  fun _ hw ↦ hw.1

/-- The sequential (lexicographic) Euclidean least-squares solution set obtained by folding
`leastSquaresOn` along a list `stages` starting from `Set.univ`. -/
@[nolint defsWithUnderscore]
def seqLeastSquaresSet (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    Set (EuclideanSpace 𝕜 n) :=
  stages.foldl (fun S stage ↦ leastSquaresOn stage.1 S stage.2) Set.univ

/-- Definitional formula for `seqLeastSquaresSet`. -/
theorem seqLeastSquaresSet_def (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    seqLeastSquaresSet stages =
      stages.foldl (fun S stage ↦ leastSquaresOn stage.1 S stage.2) Set.univ := by rfl

/-- The empty list of least-squares stages leaves all of `EuclideanSpace 𝕜 n` admissible. -/
@[simp, grind =]
theorem seqLeastSquaresSet_nil :
    seqLeastSquaresSet ([] : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) = Set.univ := by rfl

/-- Appending one stage `(A, b)` restricts the sequential least-squares solution set via
`leastSquaresOn`. -/
@[simp, grind =]
theorem seqLeastSquaresSet_append_singleton
    (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m))
    (stage : Matrix m n 𝕜 × EuclideanSpace 𝕜 m) :
    seqLeastSquaresSet (stages ++ [stage]) =
      leastSquaresOn stage.1 (seqLeastSquaresSet stages) stage.2 := by
  simp [seqLeastSquaresSet]

/-- A single-stage sequential least-squares set equals `leastSquaresOn stage.1 Set.univ stage.2`.
-/
theorem seqLeastSquaresSet_singleton (stage : Matrix m n 𝕜 × EuclideanSpace 𝕜 m) :
    seqLeastSquaresSet [stage] = leastSquaresOn stage.1 Set.univ stage.2 := by rfl

/-- Explicit variational characterization of membership in a three-stage sequential least-squares
problem `[s₁, s₂, s₃]`: `w` minimizes `s₁` globally, minimizes `s₂` among `s₁`-minimizers, and
minimizes `s₃` among `(s₁, s₂)`-minimizers. -/
theorem mem_seqLeastSquaresSet_three_iff
    (s₁ s₂ s₃ : Matrix m n 𝕜 × EuclideanSpace 𝕜 m) (w : EuclideanSpace 𝕜 n) :
    w ∈ seqLeastSquaresSet [s₁, s₂, s₃] ↔
      s₁.1.IsLeastSquaresSol s₁.2 w ∧
      (∀ y, s₁.1.IsLeastSquaresSol s₁.2 y →
        ‖s₂.1.toEuclideanLin w - s₂.2‖ ≤ ‖s₂.1.toEuclideanLin y - s₂.2‖) ∧
      (∀ y, s₁.1.IsLeastSquaresSol s₁.2 y →
        (∀ z, s₁.1.IsLeastSquaresSol s₁.2 z →
          ‖s₂.1.toEuclideanLin y - s₂.2‖ ≤ ‖s₂.1.toEuclideanLin z - s₂.2‖) →
        ‖s₃.1.toEuclideanLin w - s₃.2‖ ≤ ‖s₃.1.toEuclideanLin y - s₃.2‖) := by
  have h12 (y : EuclideanSpace 𝕜 n) : y ∈ seqLeastSquaresSet [s₁, s₂] ↔
      s₁.1.IsLeastSquaresSol s₁.2 y ∧
      ∀ z, s₁.1.IsLeastSquaresSol s₁.2 z →
        ‖s₂.1.toEuclideanLin y - s₂.2‖ ≤ ‖s₂.1.toEuclideanLin z - s₂.2‖ := by
    rw [show [s₁, s₂] = [s₁] ++ [s₂] from rfl, seqLeastSquaresSet_append_singleton,
      mem_leastSquaresOn_iff, seqLeastSquaresSet_singleton, mem_leastSquaresOn_univ_iff]
    simp only [mem_leastSquaresOn_univ_iff]
  rw [show [s₁, s₂, s₃] = [s₁, s₂] ++ [s₃] from rfl, seqLeastSquaresSet_append_singleton,
    mem_leastSquaresOn_iff]
  simp only [h12, and_imp, and_assoc]

/-- If `w₀` satisfies every stage in `stages` with zero residual, then `w₀` lies in
`Matrix.seqLeastSquaresSet stages`. -/
theorem mem_seqLeastSquaresSet_of_forall_toEuclideanLin_eq
    {stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)} {w₀ : EuclideanSpace 𝕜 n}
    (hw₀ : ∀ s ∈ stages, s.1.toEuclideanLin w₀ = s.2) :
    w₀ ∈ seqLeastSquaresSet stages := by
  induction stages using List.reverseRecOn with
  | nil => simp
  | append_singleton stages stage ih =>
    rw [seqLeastSquaresSet_append_singleton, mem_leastSquaresOn_iff]
    have hprev : w₀ ∈ seqLeastSquaresSet stages :=
      ih fun s hs ↦ hw₀ s (List.mem_append_left _ hs)
    have hcur : stage.1.toEuclideanLin w₀ = stage.2 :=
      hw₀ stage (List.mem_append_right _ (List.mem_singleton_self _))
    refine ⟨hprev, fun y _ ↦ ?_⟩
    rw [hcur, sub_self, norm_zero]
    exact norm_nonneg _

/-- Exactness transfer for mutually consistent stages: if there exists `w₀` solving every stage
in `stages` with zero residual, then every `w ∈ Matrix.seqLeastSquaresSet stages` also solves
every stage in `stages` with zero residual. -/
theorem toEuclideanLin_eq_of_mem_seqLeastSquaresSet
    {stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)}
    (hex : ∃ w₀ : EuclideanSpace 𝕜 n, ∀ s ∈ stages, s.1.toEuclideanLin w₀ = s.2)
    {w : EuclideanSpace 𝕜 n} (hw : w ∈ seqLeastSquaresSet stages)
    {s : Matrix m n 𝕜 × EuclideanSpace 𝕜 m} (hs : s ∈ stages) :
    s.1.toEuclideanLin w = s.2 := by
  induction stages using List.reverseRecOn with
  | nil => simp at hs
  | append_singleton stages stage ih =>
    obtain ⟨w₀, hw₀⟩ := hex
    have hw₀_prev : ∃ w₁ : EuclideanSpace 𝕜 n,
        ∀ s' ∈ stages, s'.1.toEuclideanLin w₁ = s'.2 :=
      ⟨w₀, fun s' hs' ↦ hw₀ s' (List.mem_append_left _ hs')⟩
    rw [seqLeastSquaresSet_append_singleton, mem_leastSquaresOn_iff] at hw
    rw [List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact ih hw₀_prev hw.1 hs
    · have hw₀_mem : w₀ ∈ seqLeastSquaresSet stages :=
        mem_seqLeastSquaresSet_of_forall_toEuclideanLin_eq fun s' hs' ↦
          hw₀ s' (List.mem_append_left _ hs')
      have hcur : s.1.toEuclideanLin w₀ = s.2 :=
        hw₀ s (List.mem_append_right _ (List.mem_singleton_self _))
      have hle := hw.2 w₀ hw₀_mem
      rw [hcur, sub_self, norm_zero] at hle
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- When a list of stages is mutually consistent, `Matrix.seqLeastSquaresSet stages` coincides
with the set of exact solutions of all stages. -/
theorem mem_seqLeastSquaresSet_iff_forall_toEuclideanLin_eq
    {stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)}
    (hex : ∃ w₀ : EuclideanSpace 𝕜 n, ∀ s ∈ stages, s.1.toEuclideanLin w₀ = s.2)
    {w : EuclideanSpace 𝕜 n} :
    w ∈ seqLeastSquaresSet stages ↔ ∀ s ∈ stages, s.1.toEuclideanLin w = s.2 :=
  ⟨fun hw _ hs ↦ toEuclideanLin_eq_of_mem_seqLeastSquaresSet hex hw hs,
    mem_seqLeastSquaresSet_of_forall_toEuclideanLin_eq⟩

end ConstrainedAndSequential

/-! ### Constructive nullspace-projected Moore–Penrose solver -/

section SeqSolver

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Single-stage update of the constructive nullspace-projected Moore–Penrose sequential
least-squares solver on `(w, P)` for `stage = (A, b)`, forming `M = A * P` and updating
`w ↦ w + P (M⁺ (b - A w))` and `P ↦ P * (1 - M⁺ * M)`. -/
@[nolint defsWithUnderscore]
noncomputable def seqLeastSquaresStep (state : EuclideanSpace 𝕜 n × Matrix n n 𝕜)
    (stage : Matrix m n 𝕜 × EuclideanSpace 𝕜 m) :
    EuclideanSpace 𝕜 n × Matrix n n 𝕜 :=
  let M := stage.1 * state.2
  (state.1 + state.2.toEuclideanLin
      (M.pinv.toEuclideanLin (stage.2 - stage.1.toEuclideanLin state.1)),
    state.2 * (1 - M.pinv * M))

/-- Definitional formula for `Matrix.seqLeastSquaresStep`. -/
theorem seqLeastSquaresStep_def (state : EuclideanSpace 𝕜 n × Matrix n n 𝕜)
    (stage : Matrix m n 𝕜 × EuclideanSpace 𝕜 m) :
    seqLeastSquaresStep state stage =
      let M := stage.1 * state.2
      (state.1 + state.2.toEuclideanLin
          (M.pinv.toEuclideanLin (stage.2 - stage.1.toEuclideanLin state.1)),
        state.2 * (1 - M.pinv * M)) := by rfl

/-- Constructive pair `(w, P)` produced by folding `Matrix.seqLeastSquaresStep` along `stages`
from initial state `(0, 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def seqLeastSquaresState (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    EuclideanSpace 𝕜 n × Matrix n n 𝕜 :=
  stages.foldl seqLeastSquaresStep (0, (1 : Matrix n n 𝕜))

/-- Definitional formula for `Matrix.seqLeastSquaresState`. -/
theorem seqLeastSquaresState_def (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    seqLeastSquaresState stages =
      stages.foldl seqLeastSquaresStep (0, (1 : Matrix n n 𝕜)) := by rfl

/-- The empty list of stages yields the initial state `(0, 1)`. -/
@[simp, grind =]
theorem seqLeastSquaresState_nil :
    seqLeastSquaresState ([] : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) =
      (0, (1 : Matrix n n 𝕜)) := by rfl

/-- Appending one stage updates `Matrix.seqLeastSquaresState` by one application of
`Matrix.seqLeastSquaresStep`. -/
@[simp, grind =]
theorem seqLeastSquaresState_append_singleton
    (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m))
    (stage : Matrix m n 𝕜 × EuclideanSpace 𝕜 m) :
    seqLeastSquaresState (stages ++ [stage]) =
      seqLeastSquaresStep (seqLeastSquaresState stages) stage := by
  simp [seqLeastSquaresState]

/-- The joint-nullspace projector matrix produced by the constructive sequential least-squares
solver along `stages`. -/
@[nolint defsWithUnderscore]
noncomputable def seqLeastSquaresProj (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    Matrix n n 𝕜 :=
  (seqLeastSquaresState stages).2

/-- Definitional formula for `Matrix.seqLeastSquaresProj`. -/
theorem seqLeastSquaresProj_def (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    seqLeastSquaresProj stages = (seqLeastSquaresState stages).2 := by rfl

/-- The empty list of stages yields the identity projector `1`. -/
@[simp, grind =]
theorem seqLeastSquaresProj_nil :
    seqLeastSquaresProj ([] : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) = 1 := by rfl

/-- Appending one stage `(A, b)` updates `Matrix.seqLeastSquaresProj` to
`P * (1 - (A * P).pinv * (A * P))`. -/
theorem seqLeastSquaresProj_append_singleton
    (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m))
    (stage : Matrix m n 𝕜 × EuclideanSpace 𝕜 m) :
    seqLeastSquaresProj (stages ++ [stage]) =
      seqLeastSquaresProj stages *
        (1 - (stage.1 * seqLeastSquaresProj stages).pinv *
          (stage.1 * seqLeastSquaresProj stages)) := by
  simp [seqLeastSquaresProj, seqLeastSquaresStep]

/-- The constructive sequential least-squares solution vector produced by the nullspace-projected
Moore–Penrose solver along `stages`. -/
@[nolint defsWithUnderscore]
noncomputable def seqLeastSquaresVec (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    EuclideanSpace 𝕜 n :=
  (seqLeastSquaresState stages).1

/-- Definitional formula for `Matrix.seqLeastSquaresVec`. -/
theorem seqLeastSquaresVec_def (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    seqLeastSquaresVec stages = (seqLeastSquaresState stages).1 := by rfl

/-- The empty list of stages produces the zero vector `0`. -/
@[simp, grind =]
theorem seqLeastSquaresVec_nil :
    seqLeastSquaresVec ([] : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) = 0 := by rfl

/-- Appending one stage `(A, b)` updates `Matrix.seqLeastSquaresVec` via the nullspace projector
`P` and `(A * P).pinv`. -/
theorem seqLeastSquaresVec_append_singleton
    (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m))
    (stage : Matrix m n 𝕜 × EuclideanSpace 𝕜 m) :
    seqLeastSquaresVec (stages ++ [stage]) =
      seqLeastSquaresVec stages +
        (seqLeastSquaresProj stages).toEuclideanLin
          ((stage.1 * seqLeastSquaresProj stages).pinv.toEuclideanLin
            (stage.2 - stage.1.toEuclideanLin (seqLeastSquaresVec stages))) := by
  simp [seqLeastSquaresVec, seqLeastSquaresProj, seqLeastSquaresStep]

private lemma seqLeastSquaresProj_invariant
    (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    (∀ u : EuclideanSpace 𝕜 n, ∀ s ∈ stages,
      s.1.toEuclideanLin ((seqLeastSquaresProj stages).toEuclideanLin u) = 0) ∧
    (∀ z : EuclideanSpace 𝕜 n, (∀ s ∈ stages, s.1.toEuclideanLin z = 0) →
      (seqLeastSquaresProj stages).toEuclideanLin z = z) := by
  induction stages using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, fun z _ ↦ ?_⟩
    simp [toEuclideanLin, toLpLin_one]
  | append_singleton stages stage ih =>
    rcases ih with ⟨ihAnn, ihFix⟩
    rcases stage with ⟨A, b⟩
    set P := seqLeastSquaresProj stages
    set M := A * P
    set P' := P * (1 - M.pinv * M)
    have hP' : seqLeastSquaresProj (stages ++ [(A, b)]) = P' :=
      seqLeastSquaresProj_append_singleton stages (A, b)
    rw [hP']
    have hP'_apply (u : EuclideanSpace 𝕜 n) :
        P'.toEuclideanLin u = P.toEuclideanLin ((1 - M.pinv * M).toEuclideanLin u) := by
      simp [P', toEuclideanLin, toLpLin_mul_same]
    refine ⟨fun u s hs ↦ ?_, fun z hz ↦ ?_⟩
    · rw [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · rw [hP'_apply]
        exact ihAnn _ s hs
      · have hMP : A * P' = 0 := by
          calc A * P'
              = (A * P) * (1 - M.pinv * M) := by simp [P', Matrix.mul_assoc]
            _ = M - M * M.pinv * M := by
                simp only [M, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
            _ = 0 := by rw [mul_pinv_mul_self, sub_self]
        calc A.toEuclideanLin (P'.toEuclideanLin u)
            = (A * P').toEuclideanLin u := by simp [toEuclideanLin, toLpLin_mul_same]
          _ = 0 := by rw [hMP, map_zero, LinearMap.zero_apply]
    · have hz_prev : ∀ s ∈ stages, s.1.toEuclideanLin z = 0 :=
        fun s hs ↦ hz s (List.mem_append_left _ hs)
      have hz_cur : A.toEuclideanLin z = 0 :=
        hz (A, b) (List.mem_append_right _ (List.mem_singleton_self _))
      have hPz : P.toEuclideanLin z = z := ihFix z hz_prev
      have hMz : M.toEuclideanLin z = 0 := by
        calc M.toEuclideanLin z
            = A.toEuclideanLin (P.toEuclideanLin z) := by simp [M, toEuclideanLin, toLpLin_mul_same]
          _ = A.toEuclideanLin z := by rw [hPz]
          _ = 0 := hz_cur
      rw [hP'_apply]
      have hfix : (1 - M.pinv * M).toEuclideanLin z = z := by
        rw [map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
          toLpLin_mul_same, LinearMap.comp_apply]
        change z - M.pinv.toEuclideanLin (M.toEuclideanLin z) = z
        rw [hMz, map_zero, sub_zero]
      rw [hfix, hPz]

/-- The matrix `Matrix.seqLeastSquaresProj stages` is idempotent. -/
theorem seqLeastSquaresProj_mul_self (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    seqLeastSquaresProj stages * seqLeastSquaresProj stages = seqLeastSquaresProj stages := by
  refine toEuclideanLin.injective (LinearMap.ext fun u ↦ ?_)
  rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  exact (seqLeastSquaresProj_invariant stages).2 _ fun s hs ↦
    (seqLeastSquaresProj_invariant stages).1 u s hs

/-- The range of `(Matrix.seqLeastSquaresProj stages).toEuclideanLin` equals the joint kernel
`⋂ s ∈ stages, ker s.1.toEuclideanLin`. -/
theorem mem_range_seqLeastSquaresProj_iff (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m))
    (z : EuclideanSpace 𝕜 n) :
    z ∈ LinearMap.range (seqLeastSquaresProj stages).toEuclideanLin ↔
      ∀ s ∈ stages, s.1.toEuclideanLin z = 0 := by
  refine ⟨?_, fun hz ↦ ⟨z, (seqLeastSquaresProj_invariant stages).2 z hz⟩⟩
  rintro ⟨u, rfl⟩ s hs
  exact (seqLeastSquaresProj_invariant stages).1 u s hs

private lemma seqLeastSquaresVec_invariant
    (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    seqLeastSquaresVec stages ∈ seqLeastSquaresSet stages ∧
      ∀ w : EuclideanSpace 𝕜 n, w ∈ seqLeastSquaresSet stages ↔
        ∀ s ∈ stages, s.1.toEuclideanLin (w - seqLeastSquaresVec stages) = 0 := by
  induction stages using List.reverseRecOn with
  | nil => simp
  | append_singleton stages stage ih =>
    rcases ih with ⟨hw_mem, hS_iff⟩
    rcases stage with ⟨A, b⟩
    set w := seqLeastSquaresVec stages
    set P := seqLeastSquaresProj stages
    set S := seqLeastSquaresSet stages
    set M := A * P
    set r := b - A.toEuclideanLin w
    set u₀ := M.pinv.toEuclideanLin r
    set w' := w + P.toEuclideanLin u₀
    have hw' : seqLeastSquaresVec (stages ++ [(A, b)]) = w' :=
      seqLeastSquaresVec_append_singleton stages (A, b)
    rw [hw', seqLeastSquaresSet_append_singleton]
    have hadd_mem (u : EuclideanSpace 𝕜 n) : w + P.toEuclideanLin u ∈ S := by
      rw [hS_iff, add_sub_cancel_left]
      exact fun s hs ↦ (seqLeastSquaresProj_invariant stages).1 u s hs
    have hres (u : EuclideanSpace 𝕜 n) :
        A.toEuclideanLin (w + P.toEuclideanLin u) - b = M.toEuclideanLin u - r := by
      rw [map_add, show A.toEuclideanLin (P.toEuclideanLin u) = M.toEuclideanLin u by
        simp [M, toEuclideanLin, toLpLin_mul_same]]
      dsimp [r]
      abel
    have hP_sub {y : EuclideanSpace 𝕜 n} (hy : y ∈ S) : P.toEuclideanLin (y - w) = y - w :=
      (seqLeastSquaresProj_invariant stages).2 (y - w) ((hS_iff y).mp hy)
    have hw'_mem : w' ∈ leastSquaresOn A S b := by
      refine mem_leastSquaresOn_iff.2 ⟨hadd_mem u₀, fun y hy ↦ ?_⟩
      have hy_eq : y = w + P.toEuclideanLin (y - w) := by rw [hP_sub hy, add_sub_cancel]
      calc ‖A.toEuclideanLin w' - b‖
          = ‖M.toEuclideanLin u₀ - r‖ := by rw [hres u₀]
        _ ≤ ‖M.toEuclideanLin (y - w) - r‖ := isLeastSquaresSol_pinv M r (y - w)
        _ = ‖A.toEuclideanLin y - b‖ := by
            conv_rhs => rw [hy_eq]
            rw [hres (y - w)]
    refine ⟨hw'_mem, fun z ↦ ⟨fun hz s hs ↦ ?_, fun hz ↦ ?_⟩⟩
    · rw [List.mem_append, List.mem_singleton] at hs
      have hzS : z ∈ S := leastSquaresOn_subset hz
      have hw'S : w' ∈ S := leastSquaresOn_subset hw'_mem
      rcases hs with hs | rfl
      · have h1 := (hS_iff z).mp hzS s hs
        have h2 := (hS_iff w').mp hw'S s hs
        have hsplit : z - w' = (z - w) - (w' - w) := by abel
        rw [hsplit, map_sub, h1, h2, sub_zero]
      · have hM_ls : M.IsLeastSquaresSol r (z - w) := by
          intro v
          have hz_eq : z = w + P.toEuclideanLin (z - w) := by rw [hP_sub hzS, add_sub_cancel]
          have hle := (mem_leastSquaresOn_iff.mp hz).2 (w + P.toEuclideanLin v) (hadd_mem v)
          change ‖A.toEuclideanLin z - b‖ ≤ ‖A.toEuclideanLin (w + P.toEuclideanLin v) - b‖ at hle
          rw [hres v, hz_eq, hres (z - w)] at hle
          exact hle
        have hMu : M.toEuclideanLin (z - w) = M.toEuclideanLin u₀ := by
          rw [isLeastSquaresSol_iff_toEuclideanLin_eq.mp hM_ls]
          simp [u₀, toEuclideanLin, toLpLin_mul_same]
        have hAz : A.toEuclideanLin z = A.toEuclideanLin w' := by
          have hz_eq : z = w + P.toEuclideanLin (z - w) := by rw [hP_sub hzS, add_sub_cancel]
          calc A.toEuclideanLin z
              = A.toEuclideanLin (w + P.toEuclideanLin (z - w)) := congrArg _ hz_eq
            _ = A.toEuclideanLin w + M.toEuclideanLin (z - w) := by
                rw [map_add]; simp [M, toEuclideanLin, toLpLin_mul_same]
            _ = A.toEuclideanLin w + M.toEuclideanLin u₀ := by rw [hMu]
            _ = A.toEuclideanLin w' := by
                dsimp [w']; rw [map_add]; simp [M, toEuclideanLin, toLpLin_mul_same]
        rw [map_sub, hAz, sub_self]
    · have hw'S : w' ∈ S := leastSquaresOn_subset hw'_mem
      have hzS : z ∈ S := by
        rw [hS_iff]
        intro s hs
        have h1 := hz s (List.mem_append_left _ hs)
        have h2 := (hS_iff w').mp hw'S s hs
        have hsplit : z - w = (z - w') + (w' - w) := by abel
        rw [hsplit, map_add, h1, h2, add_zero]
      have hAz : A.toEuclideanLin z = A.toEuclideanLin w' := by
        have h0 := hz (A, b) (List.mem_append_right _ (List.mem_singleton_self _))
        rwa [map_sub, sub_eq_zero] at h0
      refine mem_leastSquaresOn_iff.mpr ⟨hzS, fun y hy ↦ ?_⟩
      rw [hAz]
      exact (mem_leastSquaresOn_iff.mp hw'_mem).2 y hy

/-- **Affine coset structure of sequential least squares.** A vector `w` lies in
`Matrix.seqLeastSquaresSet stages` if and only if `w - Matrix.seqLeastSquaresVec stages` lies in
the joint kernel of all stage matrices in `stages`. -/
theorem mem_seqLeastSquaresSet_iff (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m))
    (w : EuclideanSpace 𝕜 n) :
    w ∈ seqLeastSquaresSet stages ↔
      ∀ s ∈ stages, s.1.toEuclideanLin (w - seqLeastSquaresVec stages) = 0 :=
  (seqLeastSquaresVec_invariant stages).2 w

/-- **Universal existence.** For every list `stages`, `Matrix.seqLeastSquaresVec stages` belongs
to `Matrix.seqLeastSquaresSet stages`. -/
theorem seqLeastSquaresVec_mem (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    seqLeastSquaresVec stages ∈ seqLeastSquaresSet stages :=
  (seqLeastSquaresVec_invariant stages).1

/-- Under trivial joint kernel of `stages`, every element of `Matrix.seqLeastSquaresSet stages`
equals `Matrix.seqLeastSquaresVec stages`. -/
theorem eq_seqLeastSquaresVec_of_mem {stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)}
    (hker : ∀ z : EuclideanSpace 𝕜 n, (∀ s ∈ stages, s.1.toEuclideanLin z = 0) → z = 0)
    {w : EuclideanSpace 𝕜 n} (hw : w ∈ seqLeastSquaresSet stages) :
    w = seqLeastSquaresVec stages :=
  sub_eq_zero.mp (hker _ ((mem_seqLeastSquaresSet_iff stages w).mp hw))

/-- The minimum-Euclidean-norm representative in `Matrix.seqLeastSquaresSet stages`, obtained by
projecting `Matrix.seqLeastSquaresVec stages` orthogonally off the range of
`Matrix.seqLeastSquaresProj stages`. -/
@[nolint defsWithUnderscore]
noncomputable def seqLeastSquaresMinNorm (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    EuclideanSpace 𝕜 n :=
  let st := seqLeastSquaresState stages
  st.1 - st.2.toEuclideanLin (st.2.pinv.toEuclideanLin st.1)

/-- Definitional formula for `Matrix.seqLeastSquaresMinNorm`. -/
theorem seqLeastSquaresMinNorm_def (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    seqLeastSquaresMinNorm stages =
      seqLeastSquaresVec stages -
        (seqLeastSquaresProj stages).toEuclideanLin
          ((seqLeastSquaresProj stages).pinv.toEuclideanLin (seqLeastSquaresVec stages)) := by rfl

/-- `Matrix.seqLeastSquaresMinNorm stages` belongs to `Matrix.seqLeastSquaresSet stages`. -/
theorem seqLeastSquaresMinNorm_mem (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    seqLeastSquaresMinNorm stages ∈ seqLeastSquaresSet stages := by
  rw [mem_seqLeastSquaresSet_iff, seqLeastSquaresMinNorm_def, sub_sub_cancel_left]
  intro s hs
  rw [map_neg, neg_eq_zero]
  exact (seqLeastSquaresProj_invariant stages).1 _ s hs

/-- `Matrix.seqLeastSquaresMinNorm stages` has minimal Euclidean norm among all elements of
`Matrix.seqLeastSquaresSet stages`. -/
theorem norm_seqLeastSquaresMinNorm_le (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m))
    {w : EuclideanSpace 𝕜 n} (hw : w ∈ seqLeastSquaresSet stages) :
    ‖seqLeastSquaresMinNorm stages‖ ≤ ‖w‖ := by
  set w₀ := seqLeastSquaresVec stages
  set P := seqLeastSquaresProj stages
  have hPw : P.toEuclideanLin (w - w₀) = w - w₀ :=
    (seqLeastSquaresProj_invariant stages).2 (w - w₀) ((mem_seqLeastSquaresSet_iff stages w).mp hw)
  have hmin : seqLeastSquaresMinNorm stages =
      P.toEuclideanLin (P.pinv.toEuclideanLin (-w₀)) - (-w₀) := by
    rw [seqLeastSquaresMinNorm_def, map_neg, map_neg, sub_neg_eq_add]
    abel
  have hw_eq : w = P.toEuclideanLin (w - w₀) - (-w₀) := by
    rw [hPw, sub_neg_eq_add, sub_add_cancel]
  rw [hmin]
  conv_rhs => rw [hw_eq]
  exact isLeastSquaresSol_pinv P (-w₀) (w - w₀)

/-- Under trivial joint kernel of `stages`, `Matrix.seqLeastSquaresMinNorm stages` coincides with
`Matrix.seqLeastSquaresVec stages`. -/
theorem seqLeastSquaresMinNorm_eq_vec_of_ker_trivial
    {stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)}
    (hker : ∀ z : EuclideanSpace 𝕜 n, (∀ s ∈ stages, s.1.toEuclideanLin z = 0) → z = 0) :
    seqLeastSquaresMinNorm stages = seqLeastSquaresVec stages :=
  eq_seqLeastSquaresVec_of_mem hker (seqLeastSquaresMinNorm_mem stages)

end SeqSolver

/-! ### Uniqueness criteria without row-equality decidability -/

section Uniqueness

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Exact uniqueness criterion.** `Matrix.seqLeastSquaresSet stages` is a singleton if and only
if the joint kernel of the stage matrices in `stages` is trivial. -/
theorem existsUnique_mem_seqLeastSquaresSet_iff
    (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    (∃! w : EuclideanSpace 𝕜 n, w ∈ seqLeastSquaresSet stages) ↔
      ∀ z : EuclideanSpace 𝕜 n, (∀ s ∈ stages, s.1.toEuclideanLin z = 0) → z = 0 := by
  classical
  refine ⟨fun ⟨wStar, _, hw_uniq⟩ z hz ↦ ?_, fun hker ↦ ?_⟩
  · set w₀ := seqLeastSquaresVec stages
    have hw₀ : w₀ ∈ seqLeastSquaresSet stages := seqLeastSquaresVec_mem stages
    have hwz : w₀ + z ∈ seqLeastSquaresSet stages := by
      rw [mem_seqLeastSquaresSet_iff, add_sub_cancel_left]
      exact hz
    have h1 : w₀ = wStar := hw_uniq w₀ hw₀
    have h2 : w₀ + z = wStar := hw_uniq (w₀ + z) hwz
    have hadd : w₀ + z = w₀ := h2.trans h1.symm
    exact add_eq_left.mp hadd
  · exact ⟨seqLeastSquaresVec stages, seqLeastSquaresVec_mem stages,
      fun _ hw ↦ eq_seqLeastSquaresVec_of_mem hker hw⟩

/-- **Unique minimum-norm sequential least-squares solution.** Every sequential least-squares
solution set admits a unique element of minimum Euclidean norm. -/
theorem existsUnique_mem_seqLeastSquaresSet_and_norm_le
    (stages : List (Matrix m n 𝕜 × EuclideanSpace 𝕜 m)) :
    ∃! w : EuclideanSpace 𝕜 n,
      w ∈ seqLeastSquaresSet stages ∧ ∀ y ∈ seqLeastSquaresSet stages, ‖w‖ ≤ ‖y‖ := by
  classical
  set w₀ := seqLeastSquaresVec stages
  set P := seqLeastSquaresProj stages
  set wMin := seqLeastSquaresMinNorm stages
  refine ⟨wMin, ⟨seqLeastSquaresMinNorm_mem stages, fun y hy ↦
    norm_seqLeastSquaresMinNorm_le stages hy⟩, ?_⟩
  rintro w ⟨hw, hmin⟩
  have hPw : P.toEuclideanLin (w - w₀) = w - w₀ :=
    (seqLeastSquaresProj_invariant stages).2 (w - w₀) ((mem_seqLeastSquaresSet_iff stages w).mp hw)
  have hls : P.IsLeastSquaresSol (-w₀) (w - w₀) := by
    intro u
    have hu_mem : w₀ + P.toEuclideanLin u ∈ seqLeastSquaresSet stages := by
      rw [mem_seqLeastSquaresSet_iff, add_sub_cancel_left]
      exact fun s hs ↦ (seqLeastSquaresProj_invariant stages).1 u s hs
    have hle := hmin (w₀ + P.toEuclideanLin u) hu_mem
    have hw_eq : w = P.toEuclideanLin (w - w₀) - (-w₀) := by
      rw [hPw, sub_neg_eq_add, sub_add_cancel]
    have hu_eq : w₀ + P.toEuclideanLin u = P.toEuclideanLin u - (-w₀) := by
      rw [sub_neg_eq_add, add_comm]
    rwa [← hw_eq, ← hu_eq]
  have hPeq := isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls
  have hPpinv : P.toEuclideanLin (w - w₀) =
      -(P.toEuclideanLin (P.pinv.toEuclideanLin w₀)) := by
    rw [hPeq]
    simp [toEuclideanLin, toLpLin_mul_same]
  rw [hPw] at hPpinv
  calc w = w₀ + (w - w₀) := (add_sub_cancel w₀ w).symm
    _ = w₀ - P.toEuclideanLin (P.pinv.toEuclideanLin w₀) := by rw [hPpinv, sub_eq_add_neg]
    _ = wMin := rfl

end Uniqueness

/-! ### Coordinate `mulVec` bridges -/

section CoordinateBridge

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Coordinate bridge for homogeneous equations: `A.toEuclideanLin (WithLp.toLp 2 z) = 0` if
and only if `A *ᵥ z = 0`. -/
theorem toEuclideanLin_toLp_eq_zero_iff (A : Matrix m n 𝕜) (z : n → 𝕜) :
    A.toEuclideanLin (WithLp.toLp 2 z) = 0 ↔ A *ᵥ z = 0 := by
  rw [toEuclideanLin, toLpLin_toLp, ← WithLp.toLp_zero (p := 2) (V := m → 𝕜),
    (WithLp.toLp_injective 2).eq_iff, toLin'_apply]

/-- Coordinate bridge for linear equations: `A.toEuclideanLin (WithLp.toLp 2 z) = WithLp.toLp 2 b`
if and only if `A *ᵥ z = b`. -/
theorem toEuclideanLin_toLp_eq_toLp_iff (A : Matrix m n 𝕜) (z : n → 𝕜) (b : m → 𝕜) :
    A.toEuclideanLin (WithLp.toLp 2 z) = WithLp.toLp 2 b ↔ A *ᵥ z = b := by
  rw [toEuclideanLin, toLpLin_toLp, (WithLp.toLp_injective 2).eq_iff, toLin'_apply]

end CoordinateBridge

/-! ### Concrete rank-deficient two-stage benchmark on `Fin 2` -/

section Benchmark

/-- Concrete non-vacuity and separation benchmark on `EuclideanSpace ℝ (Fin 2)`: two nonzero
rank-deficient stages `A₁ = diag(1, 0), b₁ = ![2, 3]` and `A₂ = diag(0, 1), b₂ = ![5, 7]` yield
the singleton sequential least-squares solution `{WithLp.toLp 2 ![2, 7]}` (attained by both
`Matrix.seqLeastSquaresVec` and `Matrix.seqLeastSquaresMinNorm`), even though neither stage can be
solved with zero residual. -/
theorem seqLeastSquaresSet_fin_two_benchmark :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let b₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
    let b₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 7]
    let wStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 7]
    A₁ ≠ 0 ∧ A₂ ≠ 0 ∧
      (∃ z₁ ≠ 0, A₁.toEuclideanLin z₁ = 0) ∧
      (∃ z₂ ≠ 0, A₂.toEuclideanLin z₂ = 0) ∧
      seqLeastSquaresSet [(A₁, b₁), (A₂, b₂)] = {wStar} ∧
      A₁.toEuclideanLin wStar ≠ b₁ ∧
      A₂.toEuclideanLin wStar ≠ b₂ ∧
      seqLeastSquaresVec [(A₁, b₁), (A₂, b₂)] = wStar ∧
      seqLeastSquaresMinNorm [(A₁, b₁), (A₂, b₂)] = wStar := by
  intro A₁ b₁ A₂ b₂ wStar
  have hA₁ : A₁ ≠ 0 := fun h ↦ by simpa [A₁] using congrArg (fun M ↦ M 0 0) h
  have hA₂ : A₂ ≠ 0 := fun h ↦ by simpa [A₂] using congrArg (fun M ↦ M 1 1) h
  have hker₁ : ∃ z₁ ≠ 0, A₁.toEuclideanLin z₁ = 0 := by
    refine ⟨WithLp.toLp 2 ![0, 1], fun h ↦ ?_, ?_⟩
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    · ext i; fin_cases i <;> simp [A₁, toLpLin_apply]
  have hker₂ : ∃ z₂ ≠ 0, A₂.toEuclideanLin z₂ = 0 := by
    refine ⟨WithLp.toLp 2 ![1, 0], fun h ↦ ?_, ?_⟩
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    · ext i; fin_cases i <;> simp [A₂, toLpLin_apply]
  have hnorm1 (y : EuclideanSpace ℝ (Fin 2)) :
      ‖A₁.toEuclideanLin y - b₁‖ ^ 2 = (y 0 - 2) ^ 2 + 9 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
      A₁, b₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hnorm2 (y : EuclideanSpace ℝ (Fin 2)) :
      ‖A₂.toEuclideanLin y - b₂‖ ^ 2 = 25 + (y 1 - 7) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
      A₂, b₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hStage1 (y : EuclideanSpace ℝ (Fin 2)) :
      y ∈ leastSquaresOn A₁ Set.univ b₁ ↔ y 0 = 2 := by
    simp only [mem_leastSquaresOn_iff, Set.mem_univ, true_and]
    refine ⟨fun hy ↦ ?_, fun hy0 u _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
    · have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (hy (WithLp.toLp 2 ![2, 0]) trivial)
      rw [hnorm1 y, hnorm1 (WithLp.toLp 2 ![2, 0])] at hle
      have hz : (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 2 := rfl
      rw [hz] at hle
      nlinarith [sq_nonneg (y 0 - 2)]
    · rw [hnorm1 y, hnorm1 u, hy0]
      nlinarith [sq_nonneg (u 0 - 2)]
  have hSet : seqLeastSquaresSet [(A₁, b₁), (A₂, b₂)] = {wStar} := by
    have h2 : seqLeastSquaresSet [(A₁, b₁), (A₂, b₂)] =
        leastSquaresOn A₂ (seqLeastSquaresSet [(A₁, b₁)]) b₂ :=
      seqLeastSquaresSet_append_singleton [(A₁, b₁)] (A₂, b₂)
    ext w
    rw [h2, mem_leastSquaresOn_iff, seqLeastSquaresSet_singleton, hStage1, Set.mem_singleton_iff]
    refine ⟨fun ⟨hw0, hw_min⟩ ↦ ?_, ?_⟩
    · have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (hw_min wStar ((hStage1 wStar).mpr rfl))
      rw [hnorm2 w, hnorm2 wStar] at hle
      have hw1 : w 1 = 7 := by
        have hws : wStar 1 = 7 := rfl
        rw [hws] at hle
        nlinarith [sq_nonneg (w 1 - 7)]
      ext i
      fin_cases i
      · exact hw0
      · exact hw1
    · rintro rfl
      refine ⟨rfl, fun y _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
      rw [hnorm2 wStar, hnorm2 y]
      have hws : wStar 1 = 7 := rfl
      rw [hws]
      nlinarith [sq_nonneg (y 1 - 7)]
  have hNot1 : A₁.toEuclideanLin wStar ≠ b₁ := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [A₁, b₁, wStar, toLpLin_apply] at h1
  have hNot2 : A₂.toEuclideanLin wStar ≠ b₂ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [A₂, b₂, wStar, toLpLin_apply] at h0
  have hVec : seqLeastSquaresVec [(A₁, b₁), (A₂, b₂)] = wStar := by
    have hmem : seqLeastSquaresVec [(A₁, b₁), (A₂, b₂)] ∈ seqLeastSquaresSet [(A₁, b₁), (A₂, b₂)] :=
      seqLeastSquaresVec_mem _
    rwa [hSet, Set.mem_singleton_iff] at hmem
  have hMin : seqLeastSquaresMinNorm [(A₁, b₁), (A₂, b₂)] = wStar := by
    have hmem :
        seqLeastSquaresMinNorm [(A₁, b₁), (A₂, b₂)] ∈ seqLeastSquaresSet [(A₁, b₁), (A₂, b₂)] :=
      seqLeastSquaresMinNorm_mem _
    rwa [hSet, Set.mem_singleton_iff] at hmem
  exact ⟨hA₁, hA₂, hker₁, hker₂, hSet, hNot1, hNot2, hVec, hMin⟩

end Benchmark

end Papers.arxiv_2307_14034
