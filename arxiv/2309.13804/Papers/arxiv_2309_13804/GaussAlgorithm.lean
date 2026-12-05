module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, "Symmetric Functions over
   Finite Fields", arXiv:2309.13804 (v1), https://arxiv.org/abs/2309.13804, DOI:
   https://doi.org/10.4204/EPTCS.389.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Deterministic Gauss' Algorithm and Row-Permutation Invariance

This module formalizes the deterministic Gauss' Algorithm from Sections 4 and 5 of Mihai Prunescu,
*Symmetric Functions over Finite Fields* (`arXiv:2309.13804v1`):

- **Deterministic Gauss operations** (`GaussOp`, `GaussOp.apply`, `gaussStep`, `gaussTrace`,
  `gaussColPerm`, `gaussColSplit`): the elementary operations $A(i, j)$, $L(i, j)$, and $C(i, j)$,
  accumulated column permutation $\pi \in S_u$, and pivot/free column decomposition.
- **Correctness and back-substitution** (`isUnit_det_pivotMinor_of_rank_eq`, `gaussBackSub`,
  `gaussBackSubSolution_eq_gaussParamSolution`): proof that whenever an $e \times u$ matrix $M$
  over a field has full row rank $e$ (with $e + k = u$), deterministic Gauss elimination produces an
  upper-triangular left $e \times e$ block with nonzero diagonal, so the pivot minor $A$ is
  invertible and back-substitution agrees with $-A^{-1} \vec c_{j_s}$.
- **Parallel execution and Lemma 5.2** (`GaussWorksInParallel`, `lemma_5_2_permutsys`,
  `claim2_gaussWorksInParallel_map`): row-permutation invariance (`permutsys`) and Claim 2 under
  field automorphisms.
-/

namespace Papers.arxiv_2309_13804

open Finset Matrix

@[expose] public section

/-! ### Deterministic Gauss' Algorithm (Section 4, Steps 2–3; Section 5, lines 465–482) -/

/-- Symbolic elementary operations $A(i, j)$, $L(i, j)$, and $C(i, j)$ of the deterministic Gauss
Algorithm on an $e \times u$ system (Section 5, lines 465–472). -/
inductive GaussOp (e u : ℕ)
  | addRow (i j : Fin e)
  | swapRow (i j : Fin e)
  | swapCol (i j : Fin u)
  deriving DecidableEq

/-- Action of an elementary Gauss operation on a pair `(M, π)` consisting of the current matrix
and the accumulated column permutation $\pi \in S_u$ (Section 5, lines 465–477). -/
def GaussOp.apply {K : Type*} [Field K] {e u : ℕ} (op : GaussOp e u)
    (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) :
    Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u) :=
  let M := state.1
  let π := state.2
  match op with
  | .addRow i j =>
    if h : i.1 < u then
      let c₀ : Fin u := ⟨i.1, h⟩
      (Matrix.of fun r c ↦ if r = j then M j c - (M j c₀ / M i c₀) * M i c else M r c, π)
    else (M, π)
  | .swapRow i j => (M.submatrix (Equiv.swap i j) id, π)
  | .swapCol i j => (M.submatrix id (Equiv.swap i j), π * Equiv.swap i j)

/-- First sub-step of Gauss step `i`: if $a_{i, i} = 0$ and row $i$ is zero, find the first $j > i$
with a nonzero entry and emit $L(i, j)$ (Section 5, lines 475–476). -/
def gaussRowSwapOps {K : Type*} [Zero K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (i : Fin e) (c₀ : Fin u) : List (GaussOp e u) :=
  if M i c₀ = 0 ∧ ∀ c : Fin u, M i c = 0 then
    match ((List.finRange e).filter fun j ↦ decide (i < j ∧ ∃ c : Fin u, M j c ≠ 0)).head? with
    | some j => [GaussOp.swapRow i j]
    | none => []
  else []

/-- Second sub-step of Gauss step `i`: if $a_{i, i} = 0$, find the first $k > i$ with
$a_{i, k} \neq 0$ and emit $C(i, k)$ (Section 5, lines 476–477). -/
def gaussColSwapOps {K : Type*} [Zero K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (i : Fin e) (c₀ : Fin u) : List (GaussOp e u) :=
  if M i c₀ = 0 then
    match ((List.finRange u).filter fun k ↦ decide (c₀ < k ∧ M i k ≠ 0)).head? with
    | some k => [GaussOp.swapCol c₀ k]
    | none => []
  else []

/-- Third sub-step of Gauss step `i`: for each $r > i$ with $a_{r, i} \neq 0$, emit $A(i, r)$
(Section 5, line 477). -/
def gaussElimOps {K : Type*} [Zero K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (i : Fin e) (c₀ : Fin u) : List (GaussOp e u) :=
  ((List.finRange e).filter fun r ↦ decide (i < r ∧ M r c₀ ≠ 0)).map (GaussOp.addRow i)

/-- Apply a list of elementary Gauss operations sequentially to `(M, π)`. -/
def applyGaussOps {K : Type*} [Field K] {e u : ℕ} (ops : List (GaussOp e u))
    (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) :
    Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u) :=
  ops.foldl (fun st op ↦ op.apply st) state

/-- Step `i : Fin e` of the deterministic Gauss Algorithm, returning the emitted list of elementary
operations and the updated `(matrix, column_permutation)` state (Section 5, lines 474–477). -/
def gaussStep {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) (i : Fin e) :
    List (GaussOp e u) × (Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) :=
  if h : i.1 < u then
    let c₀ : Fin u := ⟨i.1, h⟩
    let ops₁ := gaussRowSwapOps state.1 i c₀
    let state₁ := applyGaussOps ops₁ state
    let ops₂ := gaussColSwapOps state₁.1 i c₀
    let state₂ := applyGaussOps ops₂ state₁
    let ops₃ := gaussElimOps state₂.1 i c₀
    let state₃ := applyGaussOps ops₃ state₂
    (ops₁ ++ ops₂ ++ ops₃, state₃)
  else ([], state)

/-- The sequence of operations emitted at step `i : Fin e` of the deterministic Gauss Algorithm. -/
def gaussStepOps {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) (i : Fin e) : List (GaussOp e u) :=
  (gaussStep state i).1

/-- Run the deterministic Gauss Algorithm across a list of steps `steps : List (Fin e)`. -/
def gaussRunSteps {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (steps : List (Fin e)) (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) :
    List (GaussOp e u) × (Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) :=
  steps.foldl (fun acc i ↦ (acc.1 ++ (gaussStep acc.2 i).1, (gaussStep acc.2 i).2)) ([], state)

/-- The complete sequence of elementary operations $O_1, O_2, \dots, O_s$ produced by the
deterministic Gauss Algorithm on $M$ (Section 5, lines 479–482). -/
def gaussTrace {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) : List (GaussOp e u) :=
  (gaussRunSteps (List.finRange e) (M, Equiv.refl (Fin u))).1

/-- The accumulated column permutation $\pi \in S_u$ produced by the deterministic Gauss Algorithm
on $M$. -/
def gaussColPerm {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) : Equiv.Perm (Fin u) :=
  (gaussRunSteps (List.finRange e) (M, Equiv.refl (Fin u))).2.2

/-- The canonical decomposition `(Fin e ⊕ Fin k) ≃ Fin u` of columns into $e$ pivot columns and $k$
free parameter columns induced by $\pi$ when $e + k = u$ (Lemma 5.2 proof, lines 499–500). -/
def gaussColSplit {K : Type*} [Field K] [DecidableEq K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (hu : e + k = u) : (Fin e ⊕ Fin k) ≃ Fin u :=
  finSumFinEquiv.trans ((finCongr hu).trans (gaussColPerm M))

/-- Column-permutation update for a single symbolic Gauss operation. -/
def GaussOp.colPermStep {e u : ℕ} (π : Equiv.Perm (Fin u)) : GaussOp e u → Equiv.Perm (Fin u)
  | .addRow _ _ => π
  | .swapRow _ _ => π
  | .swapCol i j => π * Equiv.swap i j

/-- Extracting the column permutation accumulated by a list of elementary Gauss operations. -/
def colPermOfOps {e u : ℕ} (ops : List (GaussOp e u)) : Equiv.Perm (Fin u) :=
  ops.foldl GaussOp.colPermStep (Equiv.refl (Fin u))

/-- Step 3 back-substitution loop computing the pivot coordinates from bottom row to top row on a
row-reduced matrix $U$ with $e + k = u$ and free parameters $t : \mathrm{Fin}\, k \to K$
(Section 4, Step 3, lines 369–371). -/
def gaussBackSubAux {K : Type*} [Field K] {e u k : ℕ}
    (U : Matrix (Fin e) (Fin u) K) (hu : e + k = u) (t : Fin k → K) : ℕ → Fin e → K
  | 0 => fun _ ↦ 0
  | rem + 1 =>
    let prev := gaussBackSubAux U hu t rem
    if hi : e - (rem + 1) < e then
      let i := e - (rem + 1)
      let row : Fin e := ⟨i, hi⟩
      let diag : Fin u := ⟨i, by omega⟩
      let freeSum : K := ∑ s : Fin k, U row ⟨e + s.1, by omega⟩ * t s
      let upperSum : K :=
        ∑ j : Fin e, if i < j.1 then U row ⟨j.1, by omega⟩ * prev j else 0
      Function.update prev row ((-(freeSum + upperSum)) / U row diag)
    else prev

/-- Pivot-variable values produced by Section 4 Step 3 back-substitution on the Gauss-reduced
matrix $U$ (lines 369–371). -/
def gaussBackSub {K : Type*} [Field K] {e u k : ℕ}
    (U : Matrix (Fin e) (Fin u) K) (hu : e + k = u) (t : Fin k → K) : Fin e → K :=
  gaussBackSubAux U hu t e

/-- Full parametric solution vector $Y(\vec t) : \mathrm{Fin}\, u \to K$ assembled from Step 3
back-substitution on pivot columns and $\vec t$ on free columns under $\pi$ (lines 369–373). -/
def gaussBackSubSolution {K : Type*} [Field K] {e u k : ℕ}
    (U : Matrix (Fin e) (Fin u) K) (hu : e + k = u) (π : Equiv.Perm (Fin u))
    (t : Fin k → K) : Fin u → K :=
  fun c ↦
    let c₀ := (finCongr hu).symm (π.symm c)
    if hc : c₀.1 < e then gaussBackSub U hu t ⟨c₀.1, hc⟩
    else t ⟨c₀.1 - e, by omega⟩

end

public section

noncomputable section

theorem GaussOp.apply_addRow {K : Type*} [Field K] {e u : ℕ} (i j : Fin e)
    (h : i.1 < u) (M : Matrix (Fin e) (Fin u) K) (π : Equiv.Perm (Fin u)) :
    (GaussOp.addRow i j).apply (M, π) =
      (Matrix.of fun r c ↦
        if r = j then M j c - (M j ⟨i.1, h⟩ / M i ⟨i.1, h⟩) * M i c else M r c, π) := by
  dsimp [GaussOp.apply]
  exact dite_eq_left h

theorem gaussRowSwapOps_of_ne_zero {K : Type*} [Zero K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) {i : Fin e} {c₀ : Fin u} (h : M i c₀ ≠ 0) :
    gaussRowSwapOps M i c₀ = [] := by
  dsimp [gaussRowSwapOps]
  exact ite_eq_right (not_and.mpr fun hc _ ↦ h hc)

theorem gaussColSwapOps_of_ne_zero {K : Type*} [Zero K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) {i : Fin e} {c₀ : Fin u} (h : M i c₀ ≠ 0) :
    gaussColSwapOps M i c₀ = [] := by
  dsimp [gaussColSwapOps]
  exact ite_eq_right h

theorem gaussElimOps_def {K : Type*} [Zero K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (i : Fin e) (c₀ : Fin u) :
    gaussElimOps M i c₀ =
      ((List.finRange e).filter fun r ↦ decide (i < r ∧ M r c₀ ≠ 0)).map (GaussOp.addRow i) :=
  rfl

@[simp]
theorem applyGaussOps_nil {K : Type*} [Field K] {e u : ℕ}
    (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) :
    applyGaussOps ([] : List (GaussOp e u)) state = state := rfl

@[simp]
theorem applyGaussOps_cons {K : Type*} [Field K] {e u : ℕ}
    (op : GaussOp e u) (ops : List (GaussOp e u))
    (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) :
    applyGaussOps (op :: ops) state = applyGaussOps ops (op.apply state) := rfl

theorem gaussStep_of_lt {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) (i : Fin e) (h : i.1 < u) :
    let c₀ : Fin u := ⟨i.1, h⟩
    let ops₁ := gaussRowSwapOps state.1 i c₀
    let state₁ := applyGaussOps ops₁ state
    let ops₂ := gaussColSwapOps state₁.1 i c₀
    let state₂ := applyGaussOps ops₂ state₁
    let ops₃ := gaussElimOps state₂.1 i c₀
    let state₃ := applyGaussOps ops₃ state₂
    gaussStep state i = (ops₁ ++ ops₂ ++ ops₃, state₃) := by
  dsimp [gaussStep]
  exact dite_eq_left h

theorem gaussRunSteps_eq_foldl {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (steps : List (Fin e)) (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) :
    gaussRunSteps steps state =
      steps.foldl (fun acc i ↦ (acc.1 ++ (gaussStep acc.2 i).1, (gaussStep acc.2 i).2))
        ([], state) := rfl

/-- Definition (Section 5, lines 479–482): Gauss' Algorithm works in parallel for systems $S$ and
$S'$ with matrices $M$ and $M'$ if it produces the same sequence of operations. -/
def GaussWorksInParallel {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (M M' : Matrix (Fin e) (Fin u) K) : Prop :=
  gaussTrace M = gaussTrace M'

/-! ### Field automorphism equivariance of Gauss' Algorithm and Claim 2 -/

theorem GaussOp.apply_map {K : Type*} [Field K] {e u : ℕ} (φ : K ≃+* K)
    (op : GaussOp e u) (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) :
    op.apply (state.1.map φ, state.2) = ((op.apply state).1.map φ, (op.apply state).2) := by
  cases op with
  | addRow i j =>
    dsimp [GaussOp.apply]
    split_ifs with h
    · apply Prod.ext
      · ext r c
        simp only [Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp
      · rfl
    · rfl
  | swapRow i j => ext r c <;> rfl
  | swapCol i j => ext r c <;> rfl

theorem applyGaussOps_map {K : Type*} [Field K] {e u : ℕ} (φ : K ≃+* K)
    (ops : List (GaussOp e u)) (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) :
    applyGaussOps ops (state.1.map φ, state.2) =
      ((applyGaussOps ops state).1.map φ, (applyGaussOps ops state).2) := by
  induction ops generalizing state with
  | nil => rfl
  | cons op rest ih =>
    simp only [applyGaussOps, List.foldl_cons, GaussOp.apply_map]
    exact ih (op.apply state)

private lemma gaussRowSwapOps_map {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (φ : K ≃+* K) (i : Fin e) (c₀ : Fin u) :
    gaussRowSwapOps (M.map φ) i c₀ = gaussRowSwapOps M i c₀ := by
  simp only [gaussRowSwapOps, Matrix.map_apply, ne_eq, RingEquiv.map_eq_zero_iff]

private lemma gaussColSwapOps_map {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (φ : K ≃+* K) (i : Fin e) (c₀ : Fin u) :
    gaussColSwapOps (M.map φ) i c₀ = gaussColSwapOps M i c₀ := by
  simp only [gaussColSwapOps, Matrix.map_apply, ne_eq, RingEquiv.map_eq_zero_iff]

private lemma gaussElimOps_map {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (φ : K ≃+* K) (i : Fin e) (c₀ : Fin u) :
    gaussElimOps (M.map φ) i c₀ = gaussElimOps M i c₀ := by
  simp only [gaussElimOps, Matrix.map_apply, ne_eq, RingEquiv.map_eq_zero_iff]

theorem gaussStep_map {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) (φ : K ≃+* K) (i : Fin e) :
    gaussStep (state.1.map φ, state.2) i =
      ((gaussStep state i).1, ((gaussStep state i).2.1.map φ, (gaussStep state i).2.2)) := by
  unfold gaussStep
  split_ifs with h
  · simp only [gaussRowSwapOps_map, applyGaussOps_map, gaussColSwapOps_map, gaussElimOps_map]
  · rfl

/-- **Claim 2** (Section 5, lines 529–536): for any matrix $M$ and any field automorphism
$\varphi : K \simeq+* K$, Gauss' Algorithm works in parallel over $M$ and $\varphi(M)$. -/
theorem claim2_gaussWorksInParallel_map {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (φ : K ≃+* K) : GaussWorksInParallel M (M.map φ) := by
  dsimp [GaussWorksInParallel, gaussTrace, gaussRunSteps]
  generalize List.finRange e = steps
  suffices ∀ (ops : List (GaussOp e u))
      (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)),
      (steps.foldl (fun acc i ↦ (acc.1 ++ (gaussStep acc.2 i).1, (gaussStep acc.2 i).2))
        (ops, state)).1 =
      (steps.foldl (fun acc i ↦ (acc.1 ++ (gaussStep acc.2 i).1, (gaussStep acc.2 i).2))
        (ops, (state.1.map φ, state.2))).1 from
    this [] (M, Equiv.refl (Fin u))
  induction steps with
  | nil => intro _ _; rfl
  | cons i rest ih =>
    intro ops state
    simp only [List.foldl_cons, gaussStep_map]
    exact ih (ops ++ (gaussStep state i).1) (gaussStep state i).2

/-! ### Column permutation recovery from the Gauss trace -/

private lemma applyGaussOps_snd {K : Type*} [Field K] {e u : ℕ} (ops : List (GaussOp e u))
    (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) :
    (applyGaussOps ops state).2 = ops.foldl GaussOp.colPermStep state.2 := by
  induction ops generalizing state with
  | nil => rfl
  | cons op rest ih =>
    change (applyGaussOps rest (op.apply state)).2 = _
    rw [ih (op.apply state), List.foldl_cons]
    congr 1
    cases op with
    | addRow i j => dsimp [GaussOp.apply, GaussOp.colPermStep]; split_ifs <;> rfl
    | swapRow i j => rfl
    | swapCol i j => rfl

private lemma gaussStep_snd {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) (i : Fin e) :
    (gaussStep state i).2.2 = (gaussStep state i).1.foldl GaussOp.colPermStep state.2 := by
  dsimp [gaussStep]
  split_ifs with h
  · simp only [List.foldl_append, applyGaussOps_snd]
  · rfl

theorem gaussColPerm_eq_colPermOfOps {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) : gaussColPerm M = colPermOfOps (gaussTrace M) := by
  dsimp [gaussColPerm, gaussTrace, colPermOfOps, gaussRunSteps]
  generalize List.finRange e = steps
  suffices ∀ (acc : List (GaussOp e u) × (Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u))),
      acc.2.2 = acc.1.foldl GaussOp.colPermStep (Equiv.refl (Fin u)) →
      (steps.foldl (fun a i ↦ (a.1 ++ (gaussStep a.2 i).1, (gaussStep a.2 i).2)) acc).2.2 =
        (steps.foldl (fun a i ↦ (a.1 ++ (gaussStep a.2 i).1, (gaussStep a.2 i).2)) acc).1.foldl
          GaussOp.colPermStep (Equiv.refl (Fin u)) from
    this ([], (M, Equiv.refl (Fin u))) rfl
  induction steps with
  | nil => intro acc hacc; exact hacc
  | cons i rest ih =>
    intro acc hacc
    apply ih
    simp only [List.foldl_append, gaussStep_snd, ← hacc]

theorem gaussColPerm_eq_of_gaussWorksInParallel {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    {M M' : Matrix (Fin e) (Fin u) K} (h : GaussWorksInParallel M M') :
    gaussColPerm M = gaussColPerm M' := by
  rw [gaussColPerm_eq_colPermOfOps, gaussColPerm_eq_colPermOfOps, h]

theorem gaussColSplit_eq_of_gaussWorksInParallel {K : Type*} [Field K] [DecidableEq K] {e u k : ℕ}
    {M M' : Matrix (Fin e) (Fin u) K} (hu : e + k = u) (h : GaussWorksInParallel M M') :
    gaussColSplit M hu = gaussColSplit M' hu := by
  dsimp [gaussColSplit]
  rw [gaussColPerm_eq_of_gaussWorksInParallel h]

/-! ### Correctness of Gauss' Algorithm and non-singularity of the pivot minor -/

/-- Partial upper-triangularity after completing the first $k \le e$ steps of Gauss elimination on
an $e \times u$ matrix ($e \le u$). -/
private def IsPartialUpperTriangular {K : Type*} [Zero K] {e u : ℕ} (k : ℕ) (h_eu : e ≤ u)
    (A : Matrix (Fin e) (Fin u) K) : Prop :=
  (∀ j : Fin e, j.1 < k → A j ⟨j.1, lt_of_lt_of_le j.2 h_eu⟩ ≠ 0) ∧
    (∀ r : Fin e, ∀ c : Fin u, c.1 < k → c.1 < r.1 → A r c = 0)

/-- Matrix equivalence with $M$: the current state $(A, \pi)$ satisfies $A = (L M)_{-, \pi}$ for
an invertible matrix $L \in \mathrm{GL}_e(K)$. -/
private def IsLeftEquiv {K : Type*} [Field K] {e u : ℕ} (M : Matrix (Fin e) (Fin u) K)
    (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)) : Prop :=
  ∃ L : Matrix (Fin e) (Fin e) K, IsUnit L.det ∧ state.1 = (L * M).submatrix id state.2

private lemma isLeftEquiv_refl {K : Type*} [Field K] {e u : ℕ} (M : Matrix (Fin e) (Fin u) K) :
    IsLeftEquiv M (M, Equiv.refl (Fin u)) :=
  ⟨1, by simp, by ext r c; simp⟩

private lemma rank_eq_of_isLeftEquiv {K : Type*} [Field K] {e u : ℕ}
    {M : Matrix (Fin e) (Fin u) K} {state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)}
    (h : IsLeftEquiv M state) : state.1.rank = M.rank := by
  rcases h with ⟨L, hL, hA⟩
  rw [hA]
  change ((L * M).submatrix (Equiv.refl (Fin e)) state.2).rank = M.rank
  rw [Matrix.rank_submatrix]
  apply le_antisymm (Matrix.rank_mul_le_right L M)
  have hM : M = L⁻¹ * (L * M) := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul L hL, Matrix.one_mul]
  conv_lhs => rw [hM]
  exact Matrix.rank_mul_le_right L⁻¹ (L * M)

private lemma exists_ne_zero_in_row_of_rank_eq {K : Type*} [Field K] {e u : ℕ}
    {A : Matrix (Fin e) (Fin u) K} (hrank : A.rank = e) (i : Fin e) :
    ∃ c : Fin u, A i c ≠ 0 := by
  by_contra! hzero
  have hsupp : Function.support A.row ⊆ ↑(Finset.univ.erase i) := by
    intro r hr
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun hri ↦ by subst hri; exact hr (funext hzero), Finset.mem_univ _⟩
  have hle := Matrix.rank_le_card_of_support_subset A (Finset.univ.erase i) hsupp
  rw [hrank, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] at hle
  have hi : 0 < e := Fin.pos i
  omega

private lemma isLeftEquiv_swapCol {K : Type*} [Field K] {e u : ℕ}
    {M : Matrix (Fin e) (Fin u) K} {A : Matrix (Fin e) (Fin u) K} {π : Equiv.Perm (Fin u)}
    (h : IsLeftEquiv M (A, π)) (c₁ c₂ : Fin u) :
    IsLeftEquiv M (GaussOp.swapCol c₁ c₂ |>.apply (A, π)) := by
  rcases h with ⟨L, hL, hA⟩
  refine ⟨L, hL, ?_⟩
  ext r c
  change (A, π).1 r (Equiv.swap c₁ c₂ c) = (L * M) r ((π * Equiv.swap c₁ c₂) c)
  rw [Equiv.Perm.mul_apply, hA]
  rfl

private lemma isLeftEquiv_addRow {K : Type*} [Field K] {e u : ℕ}
    {M : Matrix (Fin e) (Fin u) K} {state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u)}
    (h : IsLeftEquiv M state) {i j : Fin e} (hij : i ≠ j) :
    IsLeftEquiv M ((GaussOp.addRow i j).apply state) := by
  rcases h with ⟨L, hL, hA⟩
  dsimp [GaussOp.apply]
  split_ifs with hi
  · let c₀ : Fin u := ⟨i.1, hi⟩
    let α : K := -(state.1 j c₀ / state.1 i c₀)
    refine ⟨L.updateRow j (L j + α • L i), ?_, ?_⟩
    · rw [Matrix.det_updateRow_add_smul_self L hij.symm α]
      exact hL
    · ext r c
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
      rcases eq_or_ne r j with rfl | hr
      · have h1 : (L * M) r (state.2 c) = state.1 r c := by rw [hA]; rfl
        have h2 : (L * M) i (state.2 c) = state.1 i c := by rw [hA]; rfl
        simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, α]
        have h3 : (∑ x : Fin e, (-(state.1 r c₀ / state.1 i c₀)) * L i x * M x (state.2 c)) =
            (-(state.1 r c₀ / state.1 i c₀)) * (L * M) i (state.2 c) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
        change state.1 r c - state.1 r c₀ / state.1 i c₀ * state.1 i c =
          (L * M) r (state.2 c) +
            ∑ x : Fin e, (-(state.1 r c₀ / state.1 i c₀)) * L i x * M x (state.2 c)
        rw [h3, h1, h2]
        ring
      · simp only [ite_eq_right hr, Matrix.updateRow_ne hr]
        rw [hA]
        rfl
  · exact ⟨L, hL, hA⟩

private lemma gaussStep_runState_take_add_one {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (k : ℕ) (hk : k < e) :
    (gaussRunSteps ((List.finRange e).take (k + 1)) (M, Equiv.refl (Fin u))).2 =
      (gaussStep (gaussRunSteps ((List.finRange e).take k) (M, Equiv.refl (Fin u))).2
        ⟨k, hk⟩).2 := by
  dsimp [gaussRunSteps]
  have hstep : ∀ (steps : List (Fin e))
      (acc : List (GaussOp e u) × (Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u))),
      (steps.foldl (fun a i ↦ (a.1 ++ (gaussStep a.2 i).1, (gaussStep a.2 i).2)) acc).2 =
        steps.foldl (fun st i ↦ (gaussStep st i).2) acc.2 := by
    intro steps
    induction steps with
    | nil => intro acc; rfl
    | cons i rest ih =>
      intro acc
      simp only [List.foldl_cons]
      exact ih _
  rw [hstep, hstep, List.take_add_one]
  have hget : (List.finRange e)[k]? = some ⟨k, hk⟩ := by simp [hk]
  rw [hget, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma applyGaussOps_addRow_loop {K : Type*} [Field K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) {k : ℕ} (hk : k < e) (h_eu : e ≤ u)
    (targets : List (Fin e)) (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u))
    (h_targets : ∀ r ∈ targets, (⟨k, hk⟩ : Fin e) < r)
    (h_equiv : IsLeftEquiv M state)
    (h_piv : state.1 ⟨k, hk⟩ ⟨k, lt_of_lt_of_le hk h_eu⟩ ≠ 0)
    (h_row : ∀ c : Fin u, c.1 < k → state.1 ⟨k, hk⟩ c = 0)
    (h_part : IsPartialUpperTriangular k h_eu state.1) :
    let out := applyGaussOps (targets.map (GaussOp.addRow ⟨k, hk⟩)) state
    IsLeftEquiv M out ∧
      out.1 ⟨k, hk⟩ ⟨k, lt_of_lt_of_le hk h_eu⟩ ≠ 0 ∧
      (∀ c : Fin u, c.1 < k → out.1 ⟨k, hk⟩ c = 0) ∧
      IsPartialUpperTriangular k h_eu out.1 ∧
      (∀ r : Fin e, (⟨k, hk⟩ : Fin e) < r →
        (r ∈ targets ∨ state.1 r ⟨k, lt_of_lt_of_le hk h_eu⟩ = 0) →
        out.1 r ⟨k, lt_of_lt_of_le hk h_eu⟩ = 0) := by
  let i : Fin e := ⟨k, hk⟩
  let c₀ : Fin u := ⟨k, lt_of_lt_of_le hk h_eu⟩
  induction targets generalizing state with
  | nil =>
    refine ⟨h_equiv, h_piv, h_row, h_part, fun r _ hr ↦ ?_⟩
    rcases hr with hmem | hz
    · cases hmem
    · exact hz
  | cons r₀ rest ih =>
    have hir₀ : i < r₀ := h_targets r₀ List.mem_cons_self
    have hne : i ≠ r₀ := hir₀.ne
    let state' := (GaussOp.addRow i r₀).apply state
    have h_equiv' : IsLeftEquiv M state' := isLeftEquiv_addRow h_equiv hne
    have h_add : ∀ r c, state'.1 r c =
        if r = r₀ then state.1 r₀ c - (state.1 r₀ c₀ / state.1 i c₀) * state.1 i c
        else state.1 r c := by
      intro r c
      dsimp [state', GaussOp.apply]
      rw [dite_eq_left (lt_of_lt_of_le hk h_eu)]
      rfl
    have h_piv' : state'.1 i c₀ ≠ 0 := by
      rw [h_add i c₀, ite_eq_right hne]
      exact h_piv
    have h_row' : ∀ c : Fin u, c.1 < k → state'.1 i c = 0 := by
      intro c hc
      rw [h_add i c, ite_eq_right hne]
      exact h_row c hc
    have h_part' : IsPartialUpperTriangular k h_eu state'.1 := by
      refine ⟨fun j hj ↦ ?_, fun r c hc hcr ↦ ?_⟩
      · have hjne : j ≠ r₀ := Fin.ne_of_lt (lt_trans hj hir₀)
        rw [h_add j _, ite_eq_right hjne]
        exact h_part.1 j hj
      · rw [h_add r c]
        rcases eq_or_ne r r₀ with rfl | hrr₀
        · rw [ite_eq_left rfl, h_part.2 r c hc hcr, h_row c hc, mul_zero, sub_zero]
        · rw [ite_eq_right hrr₀]; exact h_part.2 r c hc hcr
    have hr₀_zero : state'.1 r₀ c₀ = 0 := by
      rw [h_add r₀ c₀, ite_eq_left rfl, div_mul_cancel₀ _ h_piv, sub_self]
    have h_res := ih state' (fun r hr ↦ h_targets r (List.mem_cons_of_mem r₀ hr))
      h_equiv' h_piv' h_row' h_part'
    refine ⟨h_res.1, h_res.2.1, h_res.2.2.1, h_res.2.2.2.1, fun r hr hmem ↦ ?_⟩
    apply h_res.2.2.2.2 r hr
    by_cases hrr₀ : r = r₀
    · subst hrr₀; right; exact hr₀_zero
    · rcases hmem with hcons | hz
      · rcases List.mem_cons.mp hcons with rfl | hrest
        · exact False.elim (hrr₀ rfl)
        · left; exact hrest
      · right; rw [h_add r c₀, ite_eq_right hrr₀]; exact hz

private lemma isLeftEquiv_and_partial_step {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (hrank : M.rank = e) (h_eu : e ≤ u) (k : ℕ) (hk : k < e)
    (state : Matrix (Fin e) (Fin u) K × Equiv.Perm (Fin u))
    (h_equiv : IsLeftEquiv M state) (h_part : IsPartialUpperTriangular k h_eu state.1) :
    let st' := (gaussStep state ⟨k, hk⟩).2
    IsLeftEquiv M st' ∧ IsPartialUpperTriangular (k + 1) h_eu st'.1 := by
  let i : Fin e := ⟨k, hk⟩
  let c₀ : Fin u := ⟨k, lt_of_lt_of_le hk h_eu⟩
  have hku : i.1 < u := lt_of_lt_of_le hk h_eu
  have hrankA : state.1.rank = e := (rank_eq_of_isLeftEquiv h_equiv).trans hrank
  obtain ⟨c_nz, hc_nz⟩ := exists_ne_zero_in_row_of_rank_eq hrankA i
  have hrow1 : gaussRowSwapOps state.1 i c₀ = [] := by
    dsimp [gaussRowSwapOps]
    rw [ite_eq_right (not_and.mpr fun _ hall ↦ hc_nz (hall c_nz))]
  have hrow_lt : ∀ c : Fin u, c.1 < k → state.1 i c = 0 :=
    fun c hc ↦ h_part.2 i c hc hc
  have h_ge : k ≤ c_nz.1 := by
    by_contra! hlt
    exact hc_nz (hrow_lt c_nz hlt)
  have h_st2 : IsLeftEquiv M
      (applyGaussOps (gaussColSwapOps state.1 i c₀) state) ∧
      (applyGaussOps (gaussColSwapOps state.1 i c₀) state).1 i c₀ ≠ 0 ∧
      (∀ c : Fin u, c.1 < k →
        (applyGaussOps (gaussColSwapOps state.1 i c₀) state).1 i c = 0) ∧
      IsPartialUpperTriangular k h_eu
        (applyGaussOps (gaussColSwapOps state.1 i c₀) state).1 := by
    by_cases hz : state.1 i c₀ = 0
    · have hc_gt : c₀ < c_nz := by
        change k < c_nz.1
        have hne : c_nz ≠ c₀ := fun heq ↦ by subst heq; exact hc_nz hz
        have hne_val : c_nz.1 ≠ k := fun heq ↦ hne (Fin.ext heq)
        omega
      let lcol := (List.finRange u).filter fun c ↦ decide (c₀ < c ∧ state.1 i c ≠ 0)
      have hne_lcol : lcol ≠ [] := by
        intro hemp
        have hmem : c_nz ∈ lcol :=
          List.mem_filter.mpr ⟨List.mem_finRange c_nz, decide_eq_true ⟨hc_gt, hc_nz⟩⟩
        rw [hemp] at hmem
        cases hmem
      obtain ⟨colPiv, hhead⟩ :=
        Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hne_lcol)
      have hmem_piv : colPiv ∈ lcol := by
        obtain ⟨_, heq⟩ := List.head?_eq_some_iff.mp hhead
        rw [heq]
        exact List.mem_cons_self
      have hpiv_prop : c₀ < colPiv ∧ state.1 i colPiv ≠ 0 :=
        of_decide_eq_true (List.mem_filter.mp hmem_piv).2
      have hcol_ops : gaussColSwapOps state.1 i c₀ = [GaussOp.swapCol c₀ colPiv] := by
        dsimp [gaussColSwapOps]
        rw [ite_eq_left hz]
        change (match lcol.head? with | some col => [GaussOp.swapCol c₀ col] | none => []) = _
        rw [hhead]
      rw [hcol_ops]
      change IsLeftEquiv M ((GaussOp.swapCol c₀ colPiv).apply state) ∧ _
      have hswap_lt : ∀ c : Fin u, c.1 < k → Equiv.swap c₀ colPiv c = c := by
        intro c hc
        have hc0 : c ≠ c₀ := Fin.ne_of_lt hc
        have hcp : c ≠ colPiv := Fin.ne_of_lt (lt_trans hc hpiv_prop.1)
        exact Equiv.swap_apply_of_ne_of_ne hc0 hcp
      refine ⟨isLeftEquiv_swapCol h_equiv c₀ colPiv, ?_, ?_, ?_⟩
      · change state.1 i (Equiv.swap c₀ colPiv c₀) ≠ 0
        rw [Equiv.swap_apply_left]
        exact hpiv_prop.2
      · intro c hc
        change state.1 i (Equiv.swap c₀ colPiv c) = 0
        rw [hswap_lt c hc]
        exact hrow_lt c hc
      · refine ⟨fun j hj ↦ ?_, fun r c hc hcr ↦ ?_⟩
        · change state.1 j (Equiv.swap c₀ colPiv ⟨j.1, lt_of_lt_of_le j.2 h_eu⟩) ≠ 0
          rw [hswap_lt _ hj]
          exact h_part.1 j hj
        · change state.1 r (Equiv.swap c₀ colPiv c) = 0
          rw [hswap_lt c hc]
          exact h_part.2 r c hc hcr
    · have hcol_ops : gaussColSwapOps state.1 i c₀ = [] := by
        dsimp [gaussColSwapOps]
        rw [ite_eq_right hz]
      rw [hcol_ops]
      exact ⟨h_equiv, hz, hrow_lt, h_part⟩
  dsimp [gaussStep]
  rw [dite_eq_left hku, hrow1]
  change let st₂ := applyGaussOps (gaussColSwapOps state.1 i c₀) state
    let targets := (List.finRange e).filter fun r ↦ decide (i < r ∧ st₂.1 r c₀ ≠ 0)
    let st₃ := applyGaussOps (targets.map (GaussOp.addRow i)) st₂
    IsLeftEquiv M st₃ ∧ IsPartialUpperTriangular (k + 1) h_eu st₃.1
  let st₂ := applyGaussOps (gaussColSwapOps state.1 i c₀) state
  let targets := (List.finRange e).filter fun r ↦ decide (i < r ∧ st₂.1 r c₀ ≠ 0)
  have htargets : ∀ r ∈ targets, i < r := fun r hr ↦
    (of_decide_eq_true (List.mem_filter.mp hr).2).1
  have hloop := applyGaussOps_addRow_loop M hk h_eu targets st₂ htargets
    h_st2.1 h_st2.2.1 h_st2.2.2.1 h_st2.2.2.2
  refine ⟨hloop.1, ?_⟩
  refine ⟨fun j hj ↦ ?_, fun r c hc hcr ↦ ?_⟩
  · by_cases hjk : j.1 < k
    · exact hloop.2.2.2.1.1 j hjk
    · have hjeq : j = i := Fin.ext (by dsimp [i]; omega)
      subst hjeq
      exact hloop.2.1
  · by_cases hck : c.1 < k
    · exact hloop.2.2.2.1.2 r c hck hcr
    · have hceq : c = c₀ := Fin.ext (by dsimp [c₀]; omega)
      subst hceq
      have hir : i < r := hcr
      apply hloop.2.2.2.2 r hir
      by_cases hz2 : st₂.1 r c₀ = 0
      · right; exact hz2
      · left; exact List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true ⟨hir, hz2⟩⟩

private lemma gaussRunSteps_invariant {K : Type*} [Field K] [DecidableEq K] {e u : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (hrank : M.rank = e) (h_eu : e ≤ u) :
    ∀ k ≤ e,
      let st := (gaussRunSteps ((List.finRange e).take k) (M, Equiv.refl (Fin u))).2
      IsLeftEquiv M st ∧ IsPartialUpperTriangular k h_eu st.1 := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨isLeftEquiv_refl M, ⟨fun j hj ↦ ?_, fun r c hc _ ↦ ?_⟩⟩
    · exact False.elim (Nat.not_lt_zero _ hj)
    · exact False.elim (Nat.not_lt_zero _ hc)
  | succ k ih =>
    have hstep := isLeftEquiv_and_partial_step M hrank h_eu k hk _ (ih (Nat.le_of_succ_le hk)).1
      (ih (Nat.le_of_succ_le hk)).2
    rwa [← gaussStep_runState_take_add_one M k hk] at hstep

/-- The $e \times e$ pivot minor $A$ formed by the pivot columns $i_1, \dots, i_e$ (line 499). -/
@[expose] def pivotMinor {K : Type*} {e u k : ℕ} (M : Matrix (Fin e) (Fin u) K)
    (split : (Fin e ⊕ Fin k) ≃ Fin u) : Matrix (Fin e) (Fin e) K :=
  fun r i ↦ M r (split (Sum.inl i))

/-- **Section 5 / Section 4 Gauss Correctness**: if an $e \times u$ matrix $M$ over a field $K$ has
full row rank $e$ and $e + k = u$, then running the deterministic Gauss Algorithm produces a final
upper-triangular $e \times e$ left block $U_{\mathrm{left}}$ with nonzero diagonal and
$U_{\mathrm{left}} = L \cdot \mathrm{pivotMinor}(M, \mathrm{gaussColSplit}(M, hu))$ for an
invertible $L \in \mathrm{GL}_e(K)$. -/
theorem gauss_final_left_block_eq {K : Type*} [Field K] [DecidableEq K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (hu : e + k = u) (hrank : M.rank = e) :
    let U := (gaussRunSteps (List.finRange e) (M, Equiv.refl (Fin u))).2.1
    let Uleft : Matrix (Fin e) (Fin e) K := fun r j ↦ U r ⟨j.1, by omega⟩
    ∃ L : Matrix (Fin e) (Fin e) K,
      IsUnit L.det ∧
      Uleft.IsUpperTriangular ∧
      (∀ j : Fin e, Uleft.diag j ≠ 0) ∧
      Uleft = L * pivotMinor M (gaussColSplit M hu) := by
  have h_eu : e ≤ u := by omega
  have hinv := gaussRunSteps_invariant M hrank h_eu e le_rfl
  have htake : (List.finRange e).take e = List.finRange e := by simp
  rw [htake] at hinv
  rcases hinv with ⟨⟨L, hL, hU⟩, hpart⟩
  refine ⟨L, hL, ?_, ?_, ?_⟩
  · intro r j hjr
    exact hpart.2 r ⟨j.1, by omega⟩ j.2 hjr
  · intro j
    exact hpart.1 j j.2
  · ext r j
    change (gaussRunSteps (List.finRange e) (M, Equiv.refl (Fin u))).2.1 r ⟨j.1, by omega⟩ =
      ∑ c : Fin e, L r c * M c (gaussColSplit M hu (Sum.inl j))
    rw [hU]
    have hsplit : gaussColSplit M hu (Sum.inl j) = gaussColPerm M ⟨j.1, by omega⟩ := by
      dsimp [gaussColSplit, gaussColPerm]
      congr 1
    rw [hsplit]
    rfl

/-! ### Minor-based parametric solution, back-substitution equivalence, and Lemma 5.2 -/

/-- **Theorem (Gauss pivot-minor invertibility)**: if $M$ is an $e \times u$ matrix over a field $K$
with $\mathrm{rank}\, M = e$ and $e + k = u$, then the $e \times e$ pivot minor $A$ selected by the
deterministic Gauss Algorithm is invertible: `IsUnit (pivotMinor M (gaussColSplit M hu)).det`. -/
theorem isUnit_det_pivotMinor_of_rank_eq {K : Type*} [Field K] [DecidableEq K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (hu : e + k = u) (hrank : M.rank = e) :
    IsUnit (pivotMinor M (gaussColSplit M hu)).det := by
  obtain ⟨L, hL, htri, hdiag, hprod⟩ := gauss_final_left_block_eq M hu hrank
  let U := (gaussRunSteps (List.finRange e) (M, Equiv.refl (Fin u))).2.1
  let Uleft : Matrix (Fin e) (Fin e) K := fun r j ↦ U r ⟨j.1, by omega⟩
  have hUdet : Uleft.det ≠ 0 := htri.det_ne_zero_iff.mpr hdiag
  have hprod' : Uleft = L * pivotMinor M (gaussColSplit M hu) := hprod
  rw [hprod', Matrix.det_mul, mul_ne_zero_iff] at hUdet
  exact hUdet.2.isUnit

/-- The $s$-th non-pivot column vector $\vec c_{j_s}$ of $M$ outside $A$ (lines 503–504). -/
@[expose] def freeColumn {K : Type*} {e u k : ℕ} (M : Matrix (Fin e) (Fin u) K)
    (split : (Fin e ⊕ Fin k) ≃ Fin u) (s : Fin k) : Fin e → K :=
  fun r ↦ M r (split (Sum.inr s))

/-- The column vector $\vec d_{j_s} = -A^{-1} \vec c_{j_s}$ solving $A \vec d_{j_s} = -\vec c_{j_s}$
(Section 5, Lemma 5.2 proof, lines 505–507). -/
@[expose] def pivotCoeffVec {K : Type*} [CommRing K] {e u k : ℕ} (M : Matrix (Fin e) (Fin u) K)
    (split : (Fin e ⊕ Fin k) ≃ Fin u) (s : Fin k) : Fin e → K :=
  - (pivotMinor M split)⁻¹.mulVec (freeColumn M split s)

/-- When the pivot minor $A$ is nonsingular, $\vec d_{j_s}$ is the unique solution of the linear
system $A \vec d = -\vec c_{j_s}$ (Section 5, Lemma 5.2 proof, lines 506–507). -/
theorem eq_pivotCoeffVec_iff {K : Type*} [CommRing K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (split : (Fin e ⊕ Fin k) ≃ Fin u)
    (hA : IsUnit (pivotMinor M split).det) (s : Fin k) (d : Fin e → K) :
    d = pivotCoeffVec M split s ↔ (pivotMinor M split).mulVec d = - freeColumn M split s := by
  constructor
  · rintro rfl
    rw [pivotCoeffVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  · intro hd
    have hmul := congr_arg (pivotMinor M split)⁻¹.mulVec hd
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec,
      Matrix.mulVec_neg] at hmul
    exact hmul

/-- The parametric solution $Y(\vec t) : \mathrm{Fin}\, u \to K$ associated to a pivot/free column
split: $Y_{j_s}(\vec t) = t_s$ on free columns and $\sum_s \vec d_{j_s} t_s$ on pivot columns. -/
@[expose] def gaussParamSolution {K : Type*} [CommRing K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (split : (Fin e ⊕ Fin k) ≃ Fin u) (t : Fin k → K) : Fin u → K :=
  fun c ↦ match split.symm c with
  | Sum.inl i => ∑ s : Fin k, pivotCoeffVec M split s i * t s
  | Sum.inr s => t s

@[simp] theorem gaussParamSolution_split_inl {K : Type*} [CommRing K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (split : (Fin e ⊕ Fin k) ≃ Fin u) (t : Fin k → K) (i : Fin e) :
    gaussParamSolution M split t (split (Sum.inl i)) =
      ∑ s : Fin k, pivotCoeffVec M split s i * t s := by
  simp [gaussParamSolution]

@[simp] theorem gaussParamSolution_split_inr {K : Type*} [CommRing K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (split : (Fin e ⊕ Fin k) ≃ Fin u) (t : Fin k → K) (s : Fin k) :
    gaussParamSolution M split t (split (Sum.inr s)) = t s := by
  simp [gaussParamSolution]

/-- Every vector $Y(\vec t)$ produced by `gaussParamSolution` satisfies $M Y(\vec t) = 0$ when the
pivot minor $A$ is nonsingular (Section 5, Lemma 5.2 proof, lines 502–507). -/
theorem mulVec_gaussParamSolution {K : Type*} [CommRing K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (split : (Fin e ⊕ Fin k) ≃ Fin u)
    (hA : IsUnit (pivotMinor M split).det) (t : Fin k → K) :
    M.mulVec (gaussParamSolution M split t) = 0 := by
  ext r
  change ∑ c : Fin u, M r c * gaussParamSolution M split t c = 0
  rw [← split.sum_comp, Fintype.sum_sum_type]
  simp only [gaussParamSolution_split_inl, gaussParamSolution_split_inr]
  have hpiv : ∑ i : Fin e, M r (split (Sum.inl i)) *
        (∑ s : Fin k, pivotCoeffVec M split s i * t s) =
      - ∑ s : Fin k, freeColumn M split s r * t s := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hterm : ∀ s : Fin k,
        ∑ i : Fin e, M r (split (Sum.inl i)) * pivotCoeffVec M split s i * t s =
          - (freeColumn M split s r * t s) := by
      intro s
      rw [← Finset.sum_mul]
      have hd := congr_fun ((eq_pivotCoeffVec_iff M split hA s (pivotCoeffVec M split s)).mp rfl) r
      change ((pivotMinor M split).mulVec (pivotCoeffVec M split s)) r * t s = _
      rw [hd, Pi.neg_apply, neg_mul]
    simp_rw [hterm, Finset.sum_neg_distrib]
  rw [hpiv]
  exact neg_add_cancel (∑ s : Fin k, freeColumn M split s r * t s)

/-- When the pivot minor $A$ is nonsingular, `gaussParamSolution M split` defines an explicit linear
isomorphism $(\mathrm{Fin}\, k \to K) \simeq_K \ker M$ (Section 4, Step 3 & Lemma 5.2). -/
@[expose] def gaussParamEquivKer {K : Type*} [CommRing K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (split : (Fin e ⊕ Fin k) ≃ Fin u)
    (hA : IsUnit (pivotMinor M split).det) :
    (Fin k → K) ≃ₗ[K] LinearMap.ker (Matrix.mulVecLin M) where
  toFun t := ⟨gaussParamSolution M split t, mulVec_gaussParamSolution M split hA t⟩
  invFun y s := y.1 (split (Sum.inr s))
  left_inv t := funext fun s ↦ gaussParamSolution_split_inr M split t s
  right_inv y := Subtype.ext <| by
    let t : Fin k → K := fun s ↦ y.1 (split (Sum.inr s))
    have hy0 : M.mulVec y.1 = 0 := y.2
    have h_eq_piv : (fun i : Fin e ↦ y.1 (split (Sum.inl i))) =
        (fun i : Fin e ↦ gaussParamSolution M split t (split (Sum.inl i))) := by
      have hmul_y : (pivotMinor M split).mulVec (fun i ↦ y.1 (split (Sum.inl i))) =
          - fun r ↦ ∑ s : Fin k, freeColumn M split s r * t s := by
        ext r
        have hr := congr_fun hy0 r
        change ∑ c : Fin u, M r c * y.1 c = 0 at hr
        rw [← split.sum_comp, Fintype.sum_sum_type] at hr
        exact eq_neg_of_add_eq_zero_left hr
      have hmul_g : (pivotMinor M split).mulVec
          (fun i ↦ gaussParamSolution M split t (split (Sum.inl i))) =
          - fun r ↦ ∑ s : Fin k, freeColumn M split s r * t s := by
        ext r
        have hr := congr_fun (mulVec_gaussParamSolution M split hA t) r
        change ∑ c : Fin u, M r c * gaussParamSolution M split t c = 0 at hr
        rw [← split.sum_comp, Fintype.sum_sum_type] at hr
        simp only [gaussParamSolution_split_inr] at hr
        exact eq_neg_of_add_eq_zero_left hr
      have hinv := congr_arg (pivotMinor M split)⁻¹.mulVec (hmul_y.trans hmul_g.symm)
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA] using hinv
    ext c
    obtain ⟨x, rfl⟩ := split.surjective c
    cases x with
    | inl i => exact (congr_fun h_eq_piv i).symm
    | inr s => exact gaussParamSolution_split_inr M split t s
  map_add' t₁ t₂ := Subtype.ext <| funext fun c ↦ by
    dsimp [gaussParamSolution]
    cases split.symm c with
    | inl i => simp [mul_add, Finset.sum_add_distrib]
    | inr s => rfl
  map_smul' a t := Subtype.ext <| funext fun c ↦ by
    dsimp [gaussParamSolution]
    cases split.symm c with
    | inl i =>
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change pivotCoeffVec M split s i * (a * t s) = a * (pivotCoeffVec M split s i * t s)
      ring
    | inr s => rfl

@[simp]
theorem gaussParamEquivKer_coe_apply {K : Type*} [CommRing K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (split : (Fin e ⊕ Fin k) ≃ Fin u)
    (hA : IsUnit (pivotMinor M split).det) (t : Fin k → K) :
    (gaussParamEquivKer M split hA t).1 = gaussParamSolution M split t := rfl

private lemma gaussBackSubAux_stable {K : Type*} [Field K] {e u k : ℕ}
    (U : Matrix (Fin e) (Fin u) K) (hu : e + k = u) (t : Fin k → K)
    {rem m : ℕ} (hrem : rem ≤ e) (hrm : m ≤ rem) (r : Fin e) (hr : e - m ≤ r.1) :
    gaussBackSubAux U hu t rem r = gaussBackSubAux U hu t m r := by
  induction rem with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ rem ih =>
    by_cases hme : m = rem + 1
    · subst hme; rfl
    · have hle : m ≤ rem := by omega
      dsimp [gaussBackSubAux]
      split_ifs with hlt
      · have hr_ne : r ≠ ⟨e - (rem + 1), hlt⟩ := fun heq ↦ by
          have : r.1 = e - (rem + 1) := congr_arg Fin.val heq
          omega
        rw [Function.update_of_ne hr_ne]
        exact ih (by omega) hle
      · exact ih (by omega) hle

/-- Back-substitution correctness (Section 4, Step 3): on any full-rank $e \times u$ matrix $M$,
the back-substitution solution `gaussBackSubSolution` on the Gauss-reduced matrix $U$ coincides
with the minor-based parametric solution `gaussParamSolution`. -/
theorem gaussBackSubSolution_eq_gaussParamSolution {K : Type*} [Field K] [DecidableEq K]
    {e u k : ℕ} (M : Matrix (Fin e) (Fin u) K) (hu : e + k = u) (hrank : M.rank = e)
    (t : Fin k → K) :
    let final := (gaussRunSteps (List.finRange e) (M, Equiv.refl (Fin u))).2
    gaussBackSubSolution final.1 hu final.2 t =
      gaussParamSolution M (gaussColSplit M hu) t := by
  have h_eu : e ≤ u := by omega
  have htake : (List.finRange e).take e = List.finRange e := by simp
  have hinv := gaussRunSteps_invariant M hrank h_eu e le_rfl
  rw [htake] at hinv
  rcases hinv with ⟨⟨L, hL, hU⟩, hpart⟩
  let final := (gaussRunSteps (List.finRange e) (M, Equiv.refl (Fin u))).2
  let U := final.1
  let π : Equiv.Perm (Fin u) := final.2
  have hπ : π = gaussColPerm M := rfl
  let split := gaussColSplit M hu
  let y := gaussBackSub U hu t
  have hy_row : ∀ r : Fin e,
      ∑ j : Fin e, U r ⟨j.1, by omega⟩ * y j =
        - ∑ s : Fin k, U r ⟨e + s.1, by omega⟩ * t s := by
    intro r
    have hdiag : U r ⟨r.1, by omega⟩ ≠ 0 := hpart.1 r r.2
    have hm : r.1 < e := r.2
    let m := e - r.1
    have hmsucc : m = (e - r.1 - 1) + 1 := by omega
    have hr_eq : y r =
        (-(∑ s : Fin k, U r ⟨e + s.1, by omega⟩ * t s +
          ∑ j : Fin e, if r.1 < j.1 then U r ⟨j.1, by omega⟩ * y j else 0)) /
          U r ⟨r.1, by omega⟩ := by
      have hst := gaussBackSubAux_stable U hu t le_rfl (show m ≤ e by omega) r (by omega)
      change y r = _
      dsimp [y, gaussBackSub]
      rw [hst]
      conv_lhs => rw [hmsucc]; dsimp [gaussBackSubAux]
      have hidx : e - (e - r.1 - 1 + 1) = r.1 := by omega
      rw [dite_eq_left (by omega)]
      have hfin : (⟨e - (e - r.1 - 1 + 1), by omega⟩ : Fin e) = r := Fin.ext hidx
      have hfin_u : (⟨e - (e - r.1 - 1 + 1), by omega⟩ : Fin u) = ⟨r.1, by omega⟩ :=
        Fin.ext hidx
      simp only [hfin, hfin_u, Function.update_self]
      congr 2
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hidx]
      split_ifs with hlt
      · congr 1
        exact (gaussBackSubAux_stable U hu t le_rfl
          (show e - r.1 - 1 ≤ e by omega) j (by omega)).symm
      · rfl
    have hsplit_sum :
        ∑ j : Fin e, U r ⟨j.1, by omega⟩ * y j =
          U r ⟨r.1, by omega⟩ * y r +
            ∑ j : Fin e, if r.1 < j.1 then U r ⟨j.1, by omega⟩ * y j else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      congr 1
      have h_erase :
          ∑ j : Fin e, (if r.1 < j.1 then U r ⟨j.1, by omega⟩ * y j else 0) =
            ∑ j ∈ Finset.univ.erase r,
              (if r.1 < j.1 then U r ⟨j.1, by omega⟩ * y j else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        simp
      rw [h_erase]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : j ≠ r := (Finset.mem_erase.mp hj).1
      rcases Nat.lt_trichotomy r.1 j.1 with hgt | heq | hlt
      · rw [ite_eq_left hgt]
      · exact False.elim (hjne (Fin.ext heq.symm))
      · rw [ite_eq_right (not_lt.mpr (le_of_lt hlt))]
        change (gaussRunSteps (List.finRange e) (M, Equiv.refl (Fin u))).2.1
          r ⟨j.1, by omega⟩ * y j = 0
        rw [hpart.2 r ⟨j.1, by omega⟩ j.2 hlt, zero_mul]
    rw [hsplit_sum, hr_eq, mul_div_cancel₀ _ hdiag]
    ring
  have hmul_piv :
      (pivotMinor M split).mulVec y = - fun r ↦ ∑ s : Fin k, freeColumn M split s r * t s := by
    have hL_eq : L.mulVec ((pivotMinor M split).mulVec y) =
        L.mulVec (- fun r ↦ ∑ s : Fin k, freeColumn M split s r * t s) := by
      ext r
      have hr := hy_row r
      have hL1 : (L.mulVec ((pivotMinor M split).mulVec y)) r =
          ∑ j : Fin e, U r ⟨j.1, by omega⟩ * y j := by
        rw [Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        have hs : split (Sum.inl j) = π ⟨j.1, by omega⟩ := by
          dsimp [split, gaussColSplit]
          rw [← hπ]
          congr 1
        change ∑ c : Fin e, L r c * M c (split (Sum.inl j)) =
          (gaussRunSteps (List.finRange e) (M, Equiv.refl (Fin u))).2.1 r ⟨j.1, by omega⟩
        rw [hs, hU]
        rfl
      have hL2 : (L.mulVec (- fun r' ↦ ∑ s : Fin k, freeColumn M split s r' * t s)) r =
          - ∑ s : Fin k, U r ⟨e + s.1, by omega⟩ * t s := by
        rw [Matrix.mulVec_neg, Pi.neg_apply]
        congr 1
        change ∑ c : Fin e, L r c * ∑ s : Fin k, M c (split (Sum.inr s)) * t s = _
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        congr 1
        have hs : split (Sum.inr s) = π ⟨e + s.1, by omega⟩ := by
          dsimp [split, gaussColSplit]
          rw [← hπ]
          congr 1
        change ∑ c : Fin e, L r c * M c (split (Sum.inr s)) =
          (gaussRunSteps (List.finRange e) (M, Equiv.refl (Fin u))).2.1 r ⟨e + s.1, by omega⟩
        rw [hs, hU]
        rfl
      rw [hL1, hL2, hr]
    have hinvL := congr_arg L⁻¹.mulVec hL_eq
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL,
      Matrix.one_mulVec] using hinvL
  have hA : IsUnit (pivotMinor M split).det := isUnit_det_pivotMinor_of_rank_eq M hu hrank
  have hy_param : y = fun i ↦ gaussParamSolution M split t (split (Sum.inl i)) := by
    have hmul_g :
        (pivotMinor M split).mulVec (fun i ↦ gaussParamSolution M split t (split (Sum.inl i))) =
          - fun r ↦ ∑ s : Fin k, freeColumn M split s r * t s := by
      ext r
      have hr := congr_fun (mulVec_gaussParamSolution M split hA t) r
      change ∑ c : Fin u, M r c * gaussParamSolution M split t c = 0 at hr
      rw [← split.sum_comp, Fintype.sum_sum_type] at hr
      simp only [gaussParamSolution_split_inr] at hr
      exact eq_neg_of_add_eq_zero_left hr
    have hinvA := congr_arg (pivotMinor M split)⁻¹.mulVec (hmul_piv.trans hmul_g.symm)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec, Matrix.one_mulVec] at hinvA
    exact hinvA
  ext c
  obtain ⟨x, rfl⟩ := split.surjective c
  have hc0 : (finCongr hu).symm (π.symm (split x)) = finSumFinEquiv x := by
    dsimp [split, gaussColSplit]
    rw [← hπ]
    simp
  unfold gaussBackSubSolution
  cases x with
  | inl i =>
    have hlt : ((finCongr hu).symm ((gaussRunSteps (List.finRange e)
        (M, Equiv.refl (Fin u))).2.2.symm (split (Sum.inl i)))).1 < e := by
      change ((finCongr hu).symm (π.symm (split (Sum.inl i)))).1 < e
      rw [hc0]; simp
    rw [dite_eq_left hlt]
    have hfin : (⟨((finCongr hu).symm ((gaussRunSteps (List.finRange e)
        (M, Equiv.refl (Fin u))).2.2.symm (split (Sum.inl i)))).1, hlt⟩ : Fin e) = i := by
      apply Fin.ext
      change ((finCongr hu).symm (π.symm (split (Sum.inl i)))).1 = i.1
      rw [hc0]; simp
    change y ⟨_, hlt⟩ = gaussParamSolution M split t (split (Sum.inl i))
    rw [hfin, hy_param]
  | inr s =>
    have hnlt : ¬ ((finCongr hu).symm ((gaussRunSteps (List.finRange e)
        (M, Equiv.refl (Fin u))).2.2.symm (split (Sum.inr s)))).1 < e := by
      change ¬ ((finCongr hu).symm (π.symm (split (Sum.inr s)))).1 < e
      rw [hc0]; simp
    rw [dite_eq_right hnlt, gaussParamSolution_split_inr]
    congr 1
    apply Fin.ext
    change ((finCongr hu).symm (π.symm (split (Sum.inr s)))).1 - e = s.1
    rw [hc0]
    simp

/-- Permuting the rows of $M$ by $\sigma \in S_e$ leaves every vector $\vec d_{j_s}$ unchanged
(Section 5, Lemma 5.2 proof, lines 509–514). -/
theorem pivotCoeffVec_submatrix_rowPerm {K : Type*} [CommRing K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (split : (Fin e ⊕ Fin k) ≃ Fin u)
    (hA : IsUnit (pivotMinor M split).det) (σ : Equiv.Perm (Fin e)) (s : Fin k) :
    pivotCoeffVec (M.submatrix σ id) split s = pivotCoeffVec M split s := by
  have hA' : IsUnit (pivotMinor (M.submatrix σ id) split).det := by
    change IsUnit ((pivotMinor M split).submatrix σ id).det
    rw [Matrix.det_permute]
    exact ((Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign σ)).isUnit).mul hA
  symm
  rw [eq_pivotCoeffVec_iff (M.submatrix σ id) split hA' s]
  ext r
  exact congr_fun ((eq_pivotCoeffVec_iff M split hA s (pivotCoeffVec M split s)).mp rfl) (σ r)

/-- **Lemma 5.2** (`\label{permutsys}`, Section 5, lines 484–514):
If $M' = M.\mathrm{submatrix}\, \sigma\, \mathrm{id}$ is obtained from $M$ by a row permutation
$\sigma$, $\mathrm{rank}\, M = e$, and Gauss' Algorithm works in parallel over $M$ and $M'$,
then Gauss' Algorithm computes the same parametrization of the common solution space:
$\forall i,\, Y_i(\vec t) = Y'_i(\vec t)$. -/
theorem lemma_5_2_permutsys {K : Type*} [Field K] [DecidableEq K] {e u k : ℕ}
    (M : Matrix (Fin e) (Fin u) K) (σ : Equiv.Perm (Fin e)) (hu : e + k = u)
    (hrank : M.rank = e) (hpar : GaussWorksInParallel M (M.submatrix σ id))
    (t : Fin k → K) (i : Fin u) :
    gaussParamSolution (M.submatrix σ id) (gaussColSplit (M.submatrix σ id) hu) t i =
      gaussParamSolution M (gaussColSplit M hu) t i := by
  have hA : IsUnit (pivotMinor M (gaussColSplit M hu)).det :=
    isUnit_det_pivotMinor_of_rank_eq M hu hrank
  rw [← gaussColSplit_eq_of_gaussWorksInParallel hu hpar]
  dsimp [gaussParamSolution]
  cases (gaussColSplit M hu).symm i with
  | inl r =>
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [pivotCoeffVec_submatrix_rowPerm M (gaussColSplit M hu) hA σ s]
  | inr s => rfl

end

end

end Papers.arxiv_2309_13804
